import Std

/-! Simultaneous witnesses under single-attribute repair keys.
Rows consist of their key and the remaining ordered columns; a repeated query
variable, including a repeated occurrence of the key, keeps its position. -/

namespace JoinBounds

universe u v w

/-- The relation name identifies an atom, as the query is self-join-free. -/
structure Query (Atom : Type u) (Var : Type v) where
  key : Atom → Var
  columns : Atom → List Var

/-- A relation, key value, and ordered payload identify an input fact. -/
abbrev Database (Atom : Type u) (Val : Type w) := Atom → Val → List Val → Prop

def Witness {Atom Var Val} (q : Query Atom Var) (I : Database Atom Val)
    (assignment : Var → Val) : Prop :=
  ∀ a, I a (assignment (q.key a)) ((q.columns a).map assignment)

structure Repair {Atom Val} (I : Database Atom Val) where
  keeps : Database Atom Val
  sound : ∀ a k xs, keeps a k xs → I a k xs
  unique : ∀ a k xs ys, keeps a k xs → keeps a k ys → xs = ys
  total : ∀ a k, (∃ xs, I a k xs) → ∃ xs, keeps a k xs

/-- Complete a compatible choice of facts by filling every remaining nonempty block. -/
theorem extendPartial {Atom Val} {I D : Database Atom Val}
    (inside : ∀ a k xs, D a k xs → I a k xs)
    (one : ∀ a k xs ys, D a k xs → D a k ys → xs = ys) :
    ∃ J : Repair I, ∀ a k xs, D a k xs → J.keeps a k xs := by
  classical
  let pick (a : Atom) (k : Val) (h : ∃ xs, I a k xs) : List Val :=
    if used : ∃ xs, D a k xs then Classical.choose used else Classical.choose h
  have valid a k (h : ∃ xs, I a k xs) : I a k (pick a k h) := by
    by_cases used : ∃ xs, D a k xs
    · simpa only [pick, dite_eq_left used] using inside a k _ (Classical.choose_spec used)
    · simpa only [pick, dite_eq_right used] using Classical.choose_spec h
  let J : Repair I := {
    keeps := fun a k xs => ∃ h : ∃ ys, I a k ys, pick a k h = xs
    sound := by
      rintro a k _ ⟨h, rfl⟩
      exact valid a k h
    unique := by
      rintro a k _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
      rfl
    total := by
      intro a k h
      exact ⟨pick a k h, h, rfl⟩ }
  refine ⟨J, ?_⟩
  intro a k xs hx
  have used : ∃ ys, D a k ys := ⟨xs, hx⟩
  refine ⟨⟨xs, inside a k xs hx⟩, ?_⟩
  simpa only [pick, dite_eq_left used] using one a k _ xs (Classical.choose_spec used) hx

/-- First part of Lemma 2.2. The witness family may have any index type. -/
theorem simultaneousWitnesses {Atom Var Val P} {q : Query Atom Var} {I : Database Atom Val}
    (row : P → Var → Val) (valid : ∀ p, Witness q I (row p)) :
    (∃ J : Repair I, ∀ p, Witness q J.keeps (row p)) ↔
      ∀ p t a, row p (q.key a) = row t (q.key a) →
        (q.columns a).map (row p) = (q.columns a).map (row t) := by
  constructor
  · rintro ⟨J, live⟩ p t a same
    exact J.unique a _ _ _ (live p a) (same ▸ live t a)
  · intro agree
    let D : Database Atom Val := fun a k xs =>
      ∃ p, row p (q.key a) = k ∧ (q.columns a).map (row p) = xs
    have inside : ∀ a k xs, D a k xs → I a k xs := by
      rintro a _ _ ⟨p, rfl, rfl⟩
      exact valid p a
    have one : ∀ a k xs ys, D a k xs → D a k ys → xs = ys := by
      rintro a _ _ _ ⟨p, hp, rfl⟩ ⟨t, ht, rfl⟩
      exact agree p t a (hp.trans ht.symm)
    obtain ⟨J, keepDemand⟩ := extendPartial inside one
    exact ⟨J, fun p a => keepDemand a _ _ ⟨p, rfl, rfl⟩⟩

/-- Count distinct assignments by an injection from a finite index set. -/
def AtLeast {X : Type u} (rows : X → Prop) (k : Nat) : Prop :=
  ∃ f : Fin k → X, Function.Injective f ∧ ∀ i, rows (f i)

/-- The FDs on a witness table require agreement on every column of an atom
when two assignments agree on that atom's key. -/
def FDConsistent {Atom Var Val} (q : Query Atom Var) (rows : (Var → Val) → Prop) : Prop :=
  ∀ f, rows f → ∀ g, rows g → ∀ a, f (q.key a) = g (q.key a) →
    (q.columns a).map f = (q.columns a).map g

/-- The witness-table formulation following Lemma 2.2, at every threshold.
A consistent subtable embeds in a repair whose join can contain further rows. -/
theorem thresholdIffFDSubset {Atom Var Val} (q : Query Atom Var) (I : Database Atom Val)
    (k : Nat) :
    (∃ J : Repair I, AtLeast (Witness q J.keeps) k) ↔
      ∃ rows : (Var → Val) → Prop, (∀ f, rows f → Witness q I f) ∧
        FDConsistent q rows ∧ AtLeast rows k := by
  constructor
  · rintro ⟨J, enough⟩
    refine ⟨Witness q J.keeps, fun f hf a => J.sound a _ _ (hf a), ?_, enough⟩
    intro f hf g hg a same
    exact J.unique a _ _ _ (hf a) (same ▸ hg a)
  · rintro ⟨rows, inside, consistent, f, distinct, mem⟩
    obtain ⟨J, live⟩ := (simultaneousWitnesses f (fun i => inside _ (mem i))).2
      (fun i j => consistent _ (mem i) _ (mem j))
    exact ⟨J, f, distinct, live⟩

/-- Directed reachability in the key graph, with arcs from a key to a column. -/
inductive Reaches {Atom Var} (q : Query Atom Var) : Var → Var → Prop where
  | refl (x) : Reaches q x x
  | step {x y z} (path : Reaches q x y) (a : Atom)
      (key : q.key a = y) (occurs : z ∈ q.columns a) : Reaches q x z

private theorem mapEqAt {α β} {xs : List α} {x : α} {f g : α → β}
    (occurs : x ∈ xs) (same : xs.map f = xs.map g) : f x = g x := by
  induction xs with
  | nil => simp at occurs
  | cons a xs ih =>
    obtain ⟨head, tail⟩ := List.cons.inj same
    rcases List.mem_cons.mp occurs with rfl | mem
    · exact head
    · exact ih mem tail

theorem agreeAlongKeys {Atom Var Val} {q : Query Atom Var} {I : Database Atom Val}
    (J : Repair I) {f g : Var → Val} (hf : Witness q J.keeps f) (hg : Witness q J.keeps g)
    {x y : Var} (path : Reaches q x y) (same : f x = g x) : f y = g y := by
  induction path with
  | refl => exact same
  | step _ a hkey occurs ih =>
    have hk : f (q.key a) = g (q.key a) := by simpa only [hkey] using ih
    exact mapEqAt occurs (J.unique a _ _ _ (hf a) (hk ▸ hg a))

/-- Second part of Lemma 2.2 for a source variable reaching the component. -/
theorem witnessDeterminedAtSource {Atom Var Val} {q : Query Atom Var} {I : Database Atom Val}
    (J : Repair I) {f g : Var → Val} (hf : Witness q J.keeps f) (hg : Witness q J.keeps g)
    (root : Var) (reaches : ∀ x, Reaches q root x) (same : f root = g root) : f = g :=
  funext fun x => agreeAlongKeys J hf hg (reaches x) same

end JoinBounds
