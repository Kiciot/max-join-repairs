import JoinAudit.Joint
import JoinAudit.Split

/-! All three Leipzig outer graphs have a matching of size at least three. -/
namespace JoinAudit

variable {X Z Y : Type} {G : X → Z → Prop}

/-- Each outer edge meets at most two members of a three-edge matching. -/
theorem disjoint_from_one_of_three (m : Fin 3 → Edge G)
    (matching : ∀ i j, i ≠ j → Apart (m i) (m j)) (e : Edge G) :
    ∃ i, Apart (m i) e := by
  classical
  apply Classical.byContradiction
  intro none
  let side (i : Fin 3) : Fin 2 := if (m i).val.1 = e.val.1 then 0 else 1
  have right (i : Fin 3) (hx : (m i).val.1 ≠ e.val.1) : (m i).val.2 = e.val.2 := by
    apply Classical.byContradiction
    intro hz
    exact none ⟨i,hx,hz⟩
  have inj (i j : Fin 3) (eq : side i = side j) : i = j := by
    apply Classical.byContradiction
    intro ij
    have d := matching i j ij
    by_cases hi : (m i).val.1 = e.val.1 <;> by_cases hj : (m j).val.1 = e.val.1
    · exact d.1 (hi.trans hj.symm)
    · simp [side, hi, hj] at eq
    · simp [side, hi, hj] at eq
    · exact d.2 ((right i hi).trans (right j hj).symm)
  have := fin_injection_bound side inj
  omega

theorem joint_two_of_three_edges (a b : Y) (ab : a ≠ b) (m : Fin 3 → Edge G)
    (matching : ∀ i j, i ≠ j → Apart (m i) (m j)) : Sharp G Y 2 := by
  apply ((joint_sharp_guarantee (m 0) a).2).mpr
  intro condition
  rcases condition with ⟨e,isolated⟩ | ⟨rep,sep⟩
  · obtain ⟨i,h⟩ := disjoint_from_one_of_three m matching e
    exact isolated _ (apart_symm h)
  · obtain ⟨i,hi⟩ := disjoint_from_one_of_three m matching (rep a)
    obtain ⟨j,hj⟩ := disjoint_from_one_of_three m matching (rep b)
    have start : Reach (rep a) (m i) := .step .refl (apart_symm hi)
    have mid : Reach (m i) (m j) := by
      by_cases ij : i = j
      · subst j
        exact .refl
      · exact .step .refl (matching i j ij)
    exact ab (sep a b (.step (reach_trans start mid) hj))

end JoinAudit
