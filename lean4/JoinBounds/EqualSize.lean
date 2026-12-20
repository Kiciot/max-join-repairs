import JoinBounds.SourceViews
import JoinBounds.Relabel

/-! Equal-size relations on a missing scope in Theorem 6.1.
The argument uses two distinct roles. The anchor carries the star in the
smaller packing. The probe remembers the row index during the exchange. -/
namespace JoinBounds.EqualSize

abbrev Value (n : Nat) := Option (Option (Fin n))
abbrev Row (d n : Nat) := Fin d → Value n
abbrev Relation (d n : Nat) := Row d n → Prop

variable {d n : Nat}

-- none is the common zero. some none is the star.
def added (anchor : Fin d) (high : Bool) (i : Fin n) : Row d n :=
  fun x => if x = anchor ∧ high = false then some none else some (some i)

def mask (t : Row d n) (hole : Fin d) : Row d n :=
  fun x => if x = hole then none else t x

def common (anchor : Fin d) : Relation d n :=
  fun t => ∃ mode i hole, t = mask (added anchor mode i) hole

def table (anchor : Fin d) (high : Bool) : Relation d n :=
  fun t => common anchor t ∨ ∃ i, t = added anchor high i

def Packs (T : Relation d n) (k : Nat) : Prop :=
  ∃ rows : Fin k → Row d n, (∀ i, T (rows i)) ∧
    ∀ x, Function.Injective (fun i => rows i x)

theorem sameProjection (a : Fin d) (scope : Fin d → Prop)
    (omits : ∃ x, ¬ scope x) (t : Row d n) :
    ForestLift.Projects (table a false) scope t ↔
      ForestLift.Projects (table a true) scope t := by
  have forward (s u : Bool) (h : ForestLift.Projects (table a s) scope t) :
      ForestLift.Projects (table a u) scope t := by
    obtain ⟨v, hv, agrees⟩ := h
    rcases hv with shared | ⟨i, rfl⟩
    · exact ⟨v, Or.inl shared, agrees⟩
    · obtain ⟨hole, absent⟩ := omits
      refine ⟨mask (added a s i) hole, Or.inl ⟨s, i, hole, rfl⟩, ?_⟩
      intro x hx
      have different : x ≠ hole := fun e => absent (e ▸ hx)
      simpa only [mask, ite_eq_right different] using agrees x hx
  exact ⟨forward false true, forward true false⟩

-- The same map, in either direction, fixes every common row and exchanges
-- the two possible extra rows with a given index.
noncomputable def exchange (a p : Fin d) (t : Row d n) : Row d n := by
  classical
  exact if (∃ x, t x = none) then t else
    fun x => if x = a then (if t a = some none then t p else some none) else t x

private theorem exchange_added (a p : Fin d) (different : p ≠ a) (s : Bool) (i : Fin n) :
    exchange a p (added a s i) = added a (!s) i := by
  have full : ¬ ∃ x, added a s i x = none := by
    rintro ⟨x, hx⟩
    unfold added at hx
    split at hx <;> contradiction
  unfold exchange
  rw [ite_eq_right full]
  funext x
  by_cases e : x = a
  · subst x
    cases s <;> simp [added, different]
  · simp [added, e]

theorem rowBijection (a p : Fin d) (different : p ≠ a) :
    ∃ f : Row d n → Row d n, ∀ s t, table a s t →
      table a (!s) (f t) ∧ f (f t) = t := by
  refine ⟨exchange a p, ?_⟩
  intro s t ht
  rcases ht with h | ⟨i, rfl⟩
  · have hasZero : ∃ x, t x = none := by
      obtain ⟨mode, i, hole, eq⟩ := h
      exact ⟨hole, by simp [eq, mask]⟩
    have fixed : exchange a p t = t := by simp [exchange, hasZero]
    rw [fixed, fixed]
    exact ⟨Or.inl h, rfl⟩
  · rw [exchange_added a p different, exchange_added a p different, Bool.not_not]
    exact ⟨Or.inr ⟨i, rfl⟩, rfl⟩

def coverRole (a : Fin d) (j : Fin (d+1)) : Fin d :=
  if h : j.val < d then ⟨j.val, h⟩ else a

def coverValue (j : Fin (d+1)) : Value n :=
  if j.val < d then none else some none

theorem lowBound (a : Fin d) {k : Nat} (h : Packs (table (n := n) a false) k) :
    k ≤ d + 1 := by
  classical
  obtain ⟨rows, mem, inj⟩ := h
  have hit (i : Fin k) : ∃ j : Fin (d+1), rows i (coverRole a j) = coverValue j := by
    rcases mem i with ⟨mode, label, hole, eq⟩ | ⟨label, eq⟩
    · refine ⟨hole.castSucc, ?_⟩
      simp [eq, coverRole, coverValue, hole.isLt, mask]
    · refine ⟨Fin.last d, ?_⟩
      simp [eq, coverRole, coverValue, added]
  let idx (i : Fin k) := Classical.choose (hit i)
  have eq (i : Fin k) : rows i (coverRole a (idx i)) = coverValue (idx i) :=
    Classical.choose_spec (hit i)
  apply Relabel.fin_le_of_injective idx
  intro i j e
  apply inj (coverRole a (idx i))
  exact (eq i).trans ((e.symm ▸ eq j).symm)

theorem highPacking (a : Fin d) (n : Nat) : Packs (table (n := n) a true) n := by
  refine ⟨added a true, fun i => Or.inr ⟨i, rfl⟩, ?_⟩
  intro x i j h
  simpa [added] using h

/-- The size-preserving exchange and separation hold for every n, in particular
for any n larger than an arbitrary prescribed factor times (d+1). -/
theorem separation (a p : Fin d) (different : p ≠ a) (n : Nat) (hn : 0 < n) :
    (∃ f : Row d n → Row d n, ∀ s t, table a s t →
      table a (!s) (f t) ∧ f (f t) = t) ∧
    (∀ scope : Fin d → Prop, (∃ x, ¬ scope x) → ∀ t : Row d n,
      ForestLift.Projects (table a false) scope t ↔
      ForestLift.Projects (table a true) scope t) ∧
    Packs (table (n := n) a false) 1 ∧
    (∀ k, Packs (table (n := n) a false) k → k ≤ d+1) ∧
    Packs (table (n := n) a true) n := by
  let first : Fin n := ⟨0, hn⟩
  refine ⟨rowBijection a p different, sameProjection a, ?_,
    fun _ h => lowBound a h, highPacking a n⟩
  exact ⟨fun _ => added a false first, fun _ => Or.inr ⟨first, rfl⟩,
    fun _ _ _ _ => Subsingleton.elim _ _⟩

end JoinBounds.EqualSize
