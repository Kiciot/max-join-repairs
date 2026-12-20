import JoinBounds.ForestLift

/-! Relating the abstract path and view certificates to full joins on records.
The layout comes from a source with singleton descendants and an outward tree.
This module works at every finite depth and every number of root-group scopes. -/
namespace JoinBounds.ForestLift

variable {A R V K : Type} {F : Forest V}

/-- A finite query admits a height function decreasing down every forest edge. -/
structure Height {V} (F : Forest V) where
  value : V → Nat
  smaller : ∀ {v u}, F.parent v = some u → value v < value u

theorem rawSourcePayload (L : Layout A R V F) (f : R ⊕ V → K) (a : A) :
    ((query L).columns (.inl a)).map f =
      (L.sourceArgs a).map (Sum.elim (fun r => f (.inl r)) (fun e => f (.inr e.val))) := by
  change ((L.sourceArgs a).map sourceVar).map f = _
  rw [List.map_map]
  apply congrArg (fun g => (L.sourceArgs a).map g)
  funext col
  cases col <;> rfl

theorem rawDescPayload (L : Layout A R V F) (f : R ⊕ V → K) (v : V) (d : L.dAtom v) :
    ((query L).columns (.inr ⟨v,d⟩)).map f =
      (L.descArgs v d).map (fun col => col.elim (f (.inr v)) (fun c => f (.inr c.val))) := by
  change ((L.descArgs v d).map (descVar v)).map f = _
  rw [List.map_map]
  apply congrArg (fun g => (L.descArgs v d).map g)
  funext col
  cases col <;> rfl

theorem viableOfWitness {L : Layout A R V F} {I : Database (Atom L) K}
    (H : Height F) (f : R ⊕ V → K) (hf : Witness (query L) I f) (v : V) :
    Viable (localRule L I) v (f (.inr v)) := by
  refine .node (fun c => f (.inr c.val)) ?_ ?_
  · intro d
    have h := hf (.inr ⟨v,d⟩)
    rw [rawDescPayload] at h
    exact h
  · intro c
    exact viableOfWitness H f hf c.val
termination_by H.value v
decreasing_by exact H.smaller c.property

def supportedOfWitness {L : Layout A R V F} {I : Database (Atom L) K}
    (H : Height F) (f : R ⊕ V → K) (hf : Witness (query L) I f) : Supported L I where
  root r := f (.inl r)
  entry e := ⟨f (.inr e.val), viableOfWitness H f hf e.val⟩
  facts a := by
    have h := hf (.inl a)
    rw [rawSourcePayload] at h
    exact h

/-- Exact threshold formulation of the packing/lifting statement: distinct
full witnesses in one repair, versus locally supported source tuples disjoint
in every role. The graph-to-flow implementation and cut duality are separate. -/
theorem threshold_iff_sourcePacking {L : Layout A R V F} {I : Database (Atom L) K}
    (H : Height F) (r₀ : R)
    (sourceReaches : ∀ r y, Reaches (query L) (.inl r) y) (k : Nat) :
    (∃ J : Repair I, ∃ f : Fin k → (R ⊕ V → K), Function.Injective f ∧
      ∀ i, Witness (query L) J.keeps (f i)) ↔
    (∃ ps : Fin k → Supported L I, ∀ r : R, Function.Injective (fun i => (ps i).root r)) := by
  constructor
  · rintro ⟨J, f, inj, live⟩
    have input (i : Fin k) : Witness (query L) I (f i) :=
      fun a => J.sound a _ _ (live i a)
    refine ⟨fun i => supportedOfWitness H (f i) (input i), ?_⟩
    intro r i j h
    exact inj (witnessDeterminedAtSource J (live i) (live j) (.inl r) (sourceReaches r) h)
  · rintro ⟨ps, separate⟩
    obtain ⟨J, live⟩ := liftSupportedPaths ps (fun _ _ a h => separate (L.sourceKey a) h)
    refine ⟨J, fun i => assignment (ps i), ?_, live⟩
    intro i j h
    exact separate r₀ (congrFun h (.inl r₀))

/-- An atom and every forest entry it reads belong to the same group. -/
structure Grouping (L : Layout A R V F) (Group : Type) where
  atomGroup : A → Group
  entryGroup : Entry F → Group
  shared : ∀ a e, Sum.inr e ∈ L.sourceArgs a → entryGroup e = atomGroup a

def inScope {L : Layout A R V F} {Group} (G : Grouping L Group) (g : Group) (r : R) : Prop :=
  ∃ a, G.atomGroup a = g ∧ (L.sourceKey a = r ∨ Sum.inl r ∈ L.sourceArgs a)

/-- The projected root relation of the unrepaired full join. -/
def RootRelation (L : Layout A R V F) (I : Database (Atom L) K) (r : R → K) : Prop :=
  ∃ f : R ⊕ V → K, Witness (query L) I f ∧ ∀ x, f (.inl x) = r x

def Projects {K R} (T : (R → K) → Prop) (scope : R → Prop) (r : R → K) : Prop :=
  ∃ t, T t ∧ ∀ x, scope x → t x = r x

/-- Reconstruct the root relation by joining its group projections. Each group
may initially come from a different witness. Entry ownership glues the chosen
preimages; the descendant policy then constructs one global witness. -/
theorem rootJoinDependency {L : Layout A R V F} {Group} (G : Grouping L Group)
    (H : Height F) (I : Database (Atom L) K) (r : R → K) :
    RootRelation L I r ↔ ∀ g, Projects (RootRelation L I) (inScope G g) r := by
  constructor
  · intro hr g
    exact ⟨r, hr, fun _ _ => rfl⟩
  · intro h
    classical
    have localWitness (g : Group) : ∃ p : Supported L I,
        ∀ x, inScope G g x → p.root x = r x := by
      obtain ⟨t, ⟨f, hf, agrees⟩, proj⟩ := h g
      exact ⟨supportedOfWitness H f hf, fun x hx => (agrees x).trans (proj x hx)⟩
    let p (g : Group) := Classical.choose (localWitness g)
    have agree g x (hx : inScope G g x) : (p g).root x = r x :=
      Classical.choose_spec (localWitness g) x hx
    let entries (e : Entry F) := (p (G.entryGroup e)).entry e
    have facts (a : A) : I (.inl a) (r (L.sourceKey a))
        ((L.sourceArgs a).map (Sum.elim r fun e => (entries e).val)) := by
      let g := G.atomGroup a
      have hk := agree g (L.sourceKey a) ⟨a, rfl, Or.inl rfl⟩
      have hm : (L.sourceArgs a).map (Sum.elim (p g).root (fun e => ((p g).entry e).val)) =
          (L.sourceArgs a).map (Sum.elim r (fun e => (entries e).val)) := by
        apply List.map_congr_left
        intro col mem
        cases col with
        | inl x => exact agree g x ⟨a, rfl, Or.inr mem⟩
        | inr e =>
          have he : G.entryGroup e = g := G.shared a e mem
          simp [entries, he]
      exact hk ▸ hm ▸ (p g).facts a
    let s : Supported L I := ⟨r, entries, facts⟩
    exact ⟨assignment s, assignment_is_witness s, fun _ => rfl⟩

/-- Every group contained in a released set is visible in that projection.
Consequently equal labeled releases determine the same full root relation on
the tree layout; individual relations outside the source may still differ. -/
theorem rootDeterminedByViews {L : Layout A R V F} {Group View} (G : Grouping L Group)
    (H : Height F) (views : View → R → Prop)
    (covers : ∀ g, ∃ v, ∀ x, inScope G g x → views v x)
    (I J : Database (Atom L) K)
    (same : ∀ v r, Projects (RootRelation L I) (views v) r ↔
                   Projects (RootRelation L J) (views v) r) :
    ∀ r, RootRelation L I r ↔ RootRelation L J r := by
  have transport (I J : Database (Atom L) K)
      (hs : ∀ v r, Projects (RootRelation L I) (views v) r →
                    Projects (RootRelation L J) (views v) r)
      (r) (hr : RootRelation L I r) : RootRelation L J r := by
    apply (rootJoinDependency G H J r).2
    intro g
    obtain ⟨v, inc⟩ := covers g
    obtain ⟨t, ht, hagree⟩ := hs v r ⟨r, hr, fun _ _ => rfl⟩
    exact ⟨t, ht, fun x hx => hagree x (inc x hx)⟩
  exact fun r => ⟨transport I J (fun v t => (same v t).1) r,
    transport J I (fun v t => (same v t).2) r⟩

/-- Equal released projections covering all groups preserve every threshold
on the number of distinct full witnesses that can coexist in a repair. -/
theorem thresholdDeterminedByViews {L : Layout A R V F} {Group View} (G : Grouping L Group)
    (H : Height F) (r₀ : R) (sourceReaches : ∀ r y, Reaches (query L) (.inl r) y)
    (views : View → R → Prop) (covers : ∀ g, ∃ v, ∀ x, inScope G g x → views v x)
    (I J : Database (Atom L) K)
    (same : ∀ v r, Projects (RootRelation L I) (views v) r ↔
                   Projects (RootRelation L J) (views v) r) (k : Nat) :
    (∃ T : Repair I, ∃ f : Fin k → (R ⊕ V → K), Function.Injective f ∧
      ∀ i, Witness (query L) T.keeps (f i)) ↔
    (∃ T : Repair J, ∃ f : Fin k → (R ⊕ V → K), Function.Injective f ∧
      ∀ i, Witness (query L) T.keeps (f i)) := by
  rw [threshold_iff_sourcePacking H r₀ sourceReaches, threshold_iff_sourcePacking H r₀ sourceReaches]
  have sameRoot := rootDeterminedByViews G H views covers I J same
  have transfer (I J : Database (Atom L) K)
      (included : ∀ r, RootRelation L I r → RootRelation L J r)
      (ps : Fin k → Supported L I)
      (apart : ∀ r, Function.Injective (fun i => (ps i).root r)) :
      ∃ qs : Fin k → Supported L J, ∀ r, Function.Injective (fun i => (qs i).root r) := by
    classical
    have existsMatch (i : Fin k) : ∃ s : Supported L J, s.root = (ps i).root := by
      have present : RootRelation L I (ps i).root :=
        ⟨assignment (ps i), assignment_is_witness (ps i), fun _ => rfl⟩
      obtain ⟨f, hf, agrees⟩ := included _ present
      exact ⟨supportedOfWitness H f hf, funext agrees⟩
    let qs (i : Fin k) := Classical.choose (existsMatch i)
    have eqRoot (i : Fin k) : (qs i).root = (ps i).root := Classical.choose_spec (existsMatch i)
    refine ⟨qs, ?_⟩
    intro r i j heq
    exact apart r ((congrFun (eqRoot i) r).symm.trans (heq.trans (congrFun (eqRoot j) r)))
  constructor
  · rintro ⟨ps, hp⟩
    exact transfer I J (fun r => (sameRoot r).1) ps hp
  · rintro ⟨qs, hq⟩
    exact transfer J I (fun r => (sameRoot r).2) qs hq

end JoinBounds.ForestLift
