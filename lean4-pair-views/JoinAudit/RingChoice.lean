import Std

namespace JoinAudit.RingChoice

universe u

/-- The successor slot on a ring of size `n`, including the wrap to zero. -/
def nextSlot {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The index of the Y resource used by slot `i`. False goes straight and true shifts. -/
def chosenY {n : Nat} (shift : Fin n → Bool) (i : Fin n) : Fin n :=
  if shift i = true then nextSlot i else i

/-- A shifted slot followed by a straight slot would use the same Y resource twice. -/
theorem shifted_forces_next {n : Nat} (shift : Fin n → Bool)
    (hinj : Function.Injective (chosenY shift)) (i : Fin n) (hi : shift i = true) :
    shift (nextSlot i) = true := by
  cases hnext : shift (nextSlot i) with
  | false =>
    have collision : chosenY shift i = chosenY shift (nextSlot i) := by
      simp [chosenY, hi, hnext]
    have incompatible := (congrArg shift (hinj collision)).trans hnext
    simp [hi] at incompatible
  | true => rfl

/-- A successor-closed property holding at one slot holds throughout the finite ring. -/
private theorem reaches_every_slot {n : Nat} {P : Fin n → Prop}
    (step : ∀ i, P i → P (nextSlot i)) (start : Fin n) (hs : P start)
    (goal : Fin n) : P goal := by
  have hn : 0 < n := Nat.zero_lt_of_lt start.isLt
  let slot (k : Nat) : Fin n := ⟨(start.val + k) % n, Nat.mod_lt _ hn⟩
  have initial : slot 0 = start := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt start.isLt
  have advance (k : Nat) : nextSlot (slot k) = slot (k + 1) := by
    apply Fin.ext
    change ((start.val + k) % n + 1) % n = (start.val + (k + 1)) % n
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have reached (k : Nat) : P (slot k) := by
    induction k with
    | zero => simpa only [initial] using hs
    | succ k ih => exact (advance k) ▸ (step (slot k) ih)
  have landing : slot ((n - start.val) + goal.val) = goal := by
    apply Fin.ext
    change (start.val + ((n - start.val) + goal.val)) % n = goal.val
    rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt start.isLt),
      Nat.add_mod_left, Nat.mod_eq_of_lt goal.isLt]
  exact landing ▸ reached ((n - start.val) + goal.val)

/-- An X-saturating choice on the ring with pairwise distinct Y indices is uniform. -/
theorem ring_uniform_from_injective {n : Nat} (shift : Fin n → Bool)
    (hinj : Function.Injective (chosenY shift)) :
    (∀ i, shift i = false) ∨ (∀ i, shift i = true) := by
  cases n with
  | zero => exact Or.inl (fun i => Fin.elim0 i)
  | succ k =>
    have step := shifted_forces_next shift hinj
    cases hzero : shift 0 with
    | false =>
      left
      intro i
      cases hi : shift i with
      | false => rfl
      | true =>
        have impossible := reaches_every_slot step i hi 0
        simp [hzero] at impossible
    | true =>
      exact Or.inr (reaches_every_slot step 0 hzero)

/-- In a matching the actual Y labels chosen by distinct X slots are distinct. -/
theorem ring_uniform_from_distinct_labels {n : Nat} {Y : Type u}
    (label : Fin n → Y) (shift : Fin n → Bool)
    (distinct : Function.Injective (fun i => label (chosenY shift i))) :
    (∀ i, shift i = false) ∨ (∀ i, shift i = true) := by
  apply ring_uniform_from_injective shift
  intro i j same
  exact distinct (congrArg label same)

end JoinAudit.RingChoice

#check JoinAudit.RingChoice.ring_uniform_from_injective
#print axioms JoinAudit.RingChoice.ring_uniform_from_injective
