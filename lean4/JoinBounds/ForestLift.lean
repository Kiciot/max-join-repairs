import JoinBounds.Repair

/-! The descendant policy and its lifting step in Proposition 3.1. The forest
is the part of an outward condensation tree strictly below the source. Each
entry has its label supplied by a source-group preimage. -/
namespace JoinBounds.ForestLift

structure Forest (V : Type) where
  parent : V → Option V
  rank : V → Nat
  lower : ∀ {child parentNode}, parent child = some parentNode → rank parentNode < rank child

abbrev Child {V} (F : Forest V) (u : V) := {v : V // F.parent v = some u}
abbrev Entry {V} (F : Forest V) := {v : V // F.parent v = none}
abbrev Rule {V} (F : Forest V) (K : Type) := (u : V) → K → (Child F u → K) → Prop

/-- Bottom-up viability: one local tuple and viable values at all its children. -/
inductive Viable {V K} {F : Forest V} (ok : Rule F K) : V → K → Prop where
  | node {u k} (next : Child F u → K) (fits : ok u k next)
      (below : ∀ c, Viable ok c.val (next c)) : Viable ok u k

abbrev State {V K} {F : Forest V} (ok : Rule F K) (u : V) := {k : K // Viable ok u k}

theorem viable_iff {V K} {F : Forest V} (ok : Rule F K) {u k} :
    Viable ok u k ↔ ∃ next, ok u k next ∧ ∀ c, Viable ok c.val (next c) := by
  constructor
  · rintro ⟨next, fits, below⟩
    exact ⟨next, fits, below⟩
  · rintro ⟨next, fits, below⟩
    exact .node next fits below

noncomputable def policy {V K} {F : Forest V} (ok : Rule F K) {u}
    (s : State ok u) : Child F u → K :=
  Classical.choose ((viable_iff ok).mp s.property)

theorem policy_spec {V K} {F : Forest V} (ok : Rule F K) {u} (s : State ok u) :
    ok u s.val (policy ok s) ∧ ∀ c, Viable ok c.val (policy ok s c) :=
  Classical.choose_spec ((viable_iff ok).mp s.property)

/-- Run the saved policy from the chosen entry labels. Recursing towards an entry
decreases the rank. Running this function for another path reuses the same policy. -/
noncomputable def assemble {V K} {F : Forest V} (ok : Rule F K)
    (seed : (e : Entry F) → State ok e.val) (v : V) : State ok v :=
  match h : F.parent v with
  | none => seed ⟨v,h⟩
  | some u =>
    let s := assemble ok seed u
    let c : Child F u := ⟨v, h⟩
    ⟨policy ok s c, (policy_spec ok s).2 c⟩
termination_by F.rank v
decreasing_by exact F.lower h

theorem assemble_entry {V K} {F : Forest V} (ok : Rule F K)
    (seed : (e : Entry F) → State ok e.val) (e : Entry F) :
    (assemble ok seed e.val).val = (seed e).val := by
  rw [assemble]
  split
  next => rfl
  next u h => exact False.elim (by have bad := h.symm.trans e.property; cases bad)

theorem assemble_child {V K} {F : Forest V} (ok : Rule F K)
    (seed : (e : Entry F) → State ok e.val) {u} (c : Child F u) :
    (assemble ok seed c.val).val = policy ok (assemble ok seed u) c := by
  rw [assemble]
  split
  next h => exact False.elim (by have bad := h.symm.trans c.property; cases bad)
  next w h =>
    have hw : w = u := Option.some.inj (h.symm.trans c.property)
    subst w
    rfl

theorem children_agree {V K} {F : Forest V} (ok : Rule F K)
    (s t : (e : Entry F) → State ok e.val) {u}
    (same : (assemble ok s u).val = (assemble ok t u).val) (c : Child F u) :
    (assemble ok s c.val).val = (assemble ok t c.val).val := by
  have eqState : assemble ok s u = assemble ok t u := Subtype.ext same
  rw [assemble_child ok s c, assemble_child ok t c, eqState]

/-- Source atoms read source variables and forest entries. An atom keyed at
a descendant can repeat its key or read its direct children. List positions
preserve repeated arguments. Each descendant may key several distinct atoms. -/
structure Layout (A R V : Type) (F : Forest V) where
  dAtom : V → Type
  sourceKey : A → R
  sourceArgs : A → List (R ⊕ Entry F)
  descArgs : (v : V) → dAtom v → List (Option (Child F v))

variable {A R V K : Type} {F : Forest V}

abbrev Atom (L : Layout A R V F) := A ⊕ Sigma L.dAtom

def sourceVar (col : R ⊕ Entry F) : R ⊕ V :=
  col.elim Sum.inl (fun e => Sum.inr e.val)

def descVar (v : V) (col : Option (Child F v)) : R ⊕ V :=
  .inr (col.elim v Subtype.val)

def query (L : Layout A R V F) : Query (Atom L) (R ⊕ V) where
  key := fun a => match a with
    | .inl r => .inl (L.sourceKey r)
    | .inr ⟨v,_⟩ => .inr v
  columns := fun a => match a with
    | .inl r => (L.sourceArgs r).map sourceVar
    | .inr ⟨v,d⟩ => (L.descArgs v d).map (descVar v)

def localRule (L : Layout A R V F) (I : Database (Atom L) K) : Rule F K :=
  fun v key next => ∀ d, I (.inr ⟨v,d⟩) key ((L.descArgs v d).map (fun c => c.elim key next))

/-- A source assignment and local preimages give only the root facts and the
viability of their chosen forest entries. No choices deeper in the forest and
no repair are supplied. -/
structure Supported (L : Layout A R V F) (I : Database (Atom L) K) where
  root : R → K
  entry : (e : Entry F) → State (localRule L I) e.val
  facts : ∀ a, I (.inl a) (root (L.sourceKey a))
    ((L.sourceArgs a).map (Sum.elim root fun e => (entry e).val))

noncomputable def assignment {L : Layout A R V F} {I : Database (Atom L) K}
    (p : Supported L I) : R ⊕ V → K :=
  Sum.elim p.root (fun v => (assemble (localRule L I) p.entry v).val)

theorem rootPayload {L : Layout A R V F} {I : Database (Atom L) K}
    (p : Supported L I) (a : A) :
    ((query L).columns (.inl a)).map (assignment p) =
      (L.sourceArgs a).map (Sum.elim p.root fun e => (p.entry e).val) := by
  change ((L.sourceArgs a).map sourceVar).map (assignment p) = _
  rw [List.map_map]
  apply congrArg (fun f => (L.sourceArgs a).map f)
  funext col
  cases col with
  | inl r => rfl
  | inr e => exact assemble_entry (localRule L I) p.entry e

theorem descPayload {L : Layout A R V F} {I : Database (Atom L) K}
    (p : Supported L I) (v : V) (d : L.dAtom v) :
    ((query L).columns (.inr ⟨v,d⟩)).map (assignment p) =
      let s := assemble (localRule L I) p.entry v
      (L.descArgs v d).map (fun c => c.elim s.val (policy (localRule L I) s)) := by
  change ((L.descArgs v d).map (descVar v)).map (assignment p) = _
  rw [List.map_map]
  apply congrArg (fun f => (L.descArgs v d).map f)
  funext col
  cases col with
  | none => rfl
  | some c => exact assemble_child (localRule L I) p.entry c

theorem assignment_is_witness {L : Layout A R V F} {I : Database (Atom L) K}
    (p : Supported L I) : Witness (query L) I (assignment p) := by
  intro a
  cases a with
  | inl a => rw [rootPayload]; exact p.facts a
  | inr a =>
    obtain ⟨v,d⟩ := a
    rw [descPayload]
    exact (policy_spec (localRule L I) (assemble (localRule L I) p.entry v)).1 d

/-- Lifting direction of Proposition 3.1. Arbitrarily many supported paths
sharing descendant keys extend simultaneously. Only their source-key values
have to be disjoint. -/
theorem liftSupportedPaths {P : Type} {L : Layout A R V F} {I : Database (Atom L) K}
    (paths : P → Supported L I)
    (disjoint : ∀ p t a, (paths p).root (L.sourceKey a) = (paths t).root (L.sourceKey a) → p = t) :
    ∃ J : Repair I, ∀ p, Witness (query L) J.keeps (assignment (paths p)) := by
  apply (simultaneousWitnesses (fun p => assignment (paths p))
    (fun p => assignment_is_witness (paths p))).2
  intro p t a same
  cases a with
  | inl a =>
    have eq := disjoint p t a same
    cases eq
    rfl
  | inr a =>
    obtain ⟨v,d⟩ := a
    have eqState : assemble (localRule L I) (paths p).entry v =
        assemble (localRule L I) (paths t).entry v := Subtype.ext same
    rw [descPayload, descPayload, eqState]

end JoinBounds.ForestLift
