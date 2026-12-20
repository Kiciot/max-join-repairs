import JoinBounds.SourceViews
import JoinBounds.Relabel

/-! The missing-scope construction in Theorem 6.1, at the level of the
relation on that scope. The number of roles and the number of labels vary
independently. Each released scope may omit a different coordinate. -/
namespace JoinBounds.MissingScope

abbrev Tuple (d n : Nat) := Fin d → Option (Fin n)
abbrev Table (d n : Nat) := Tuple d n → Prop

def diagonal {d n} (label : Fin n) : Tuple d n := fun _ => some label

def puncture {d n} (label : Fin n) (hole : Fin d) : Tuple d n :=
  fun x => if x = hole then none else some label

def base (d n : Nat) : Table d n := fun t => ∃ label hole, t = puncture label hole

def enlarged (d n : Nat) : Table d n := fun t => base d n t ∨ ∃ label, t = diagonal label

def Packs (T : Table d n) (k : Nat) : Prop :=
  ∃ rows : Fin k → Tuple d n, (∀ i, T (rows i)) ∧
    ∀ x, Function.Injective (fun i => rows i x)

theorem sameProjection {d n} (scope : Fin d → Prop) (omits : ∃ x, ¬ scope x) (t : Tuple d n) :
    ForestLift.Projects (base d n) scope t ↔ ForestLift.Projects (enlarged d n) scope t := by
  constructor
  · rintro ⟨u, hu, eq⟩
    exact ⟨u, Or.inl hu, eq⟩
  · rintro ⟨u, hu, eq⟩
    rcases hu with present | ⟨label, rfl⟩
    · exact ⟨u, present, eq⟩
    · obtain ⟨hole, missing⟩ := omits
      refine ⟨puncture label hole, ⟨label, hole, rfl⟩, ?_⟩
      intro x hx
      have different : x ≠ hole := fun e => missing (e ▸ hx)
      simpa only [puncture, ite_eq_right different, diagonal] using eq x hx

/-- Assign each packed row its zero coordinate; coordinate-disjoint rows
must receive distinct coordinates. -/
theorem basePackingBound {d n k} (packed : Packs (base d n) k) : k ≤ d := by
  classical
  obtain ⟨rows, hr, disjoint⟩ := packed
  have zero (i : Fin k) : ∃ x, rows i x = none := by
    obtain ⟨label, hole, eq⟩ := hr i
    exact ⟨hole, by simp [eq, puncture]⟩
  let hole (i : Fin k) := Classical.choose (zero i)
  have hzero (i : Fin k) : rows i (hole i) = none := Classical.choose_spec (zero i)
  apply Relabel.fin_le_of_injective hole
  intro i j eq
  apply disjoint (hole i)
  exact (hzero i).trans ((eq.symm ▸ hzero j).symm)

theorem enlargedPacksDiagonals (d n : Nat) : Packs (enlarged d n) n := by
  refine ⟨diagonal, fun i => Or.inr ⟨i, rfl⟩, ?_⟩
  intro x i j eq
  exact Option.some.inj eq

/-- A positive base case and an arbitrary multiplicative separation. For
each factor choose n above factor·d; every proper projected support agrees. -/
theorem arbitraryGap (d factor : Nat) (hd : 0 < d) :
    ∃ n, (∀ scope : Fin d → Prop, (∃ x, ¬ scope x) → ∀ t,
      ForestLift.Projects (base d n) scope t ↔ ForestLift.Projects (enlarged d n) scope t) ∧
      Packs (base d n) 1 ∧ (∀ k, Packs (base d n) k → k ≤ d) ∧
      Packs (enlarged d n) n ∧ factor * d < n := by
  let n := factor * d + 1
  have hn : 0 < n := Nat.zero_lt_succ _
  let x : Fin d := ⟨0, hd⟩
  let a : Fin n := ⟨0, hn⟩
  refine ⟨n, fun s omitted t => sameProjection s omitted t, ?_,
    fun _ h => basePackingBound h, enlargedPacksDiagonals d n, Nat.lt_succ_self _⟩
  exact ⟨fun _ => puncture a x, fun _ => ⟨a, x, rfl⟩, fun _ _ _ _ => Subsingleton.elim _ _⟩

end JoinBounds.MissingScope
