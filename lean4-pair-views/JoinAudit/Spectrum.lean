import JoinAudit.Joint
import JoinAudit.Interval

namespace JoinAudit

variable {X Z Y : Type} {G : X → Z → Prop}

theorem restrict_packing {W : Table G Y} {m n : Nat} (le : m ≤ n)
    (h : HasPacking W n) : HasPacking W m := by
  obtain ⟨p⟩ := h
  let index (i : Fin m) : Fin n := ⟨i.val,by omega⟩
  refine ⟨⟨fun i => p.edge (index i), fun i => p.label (index i), fun i => p.present (index i), ?_⟩⟩
  intro i j ne
  exact p.disjoint _ _ (fun eq => ne (Fin.ext (congrArg (fun t : Fin n => t.val) eq)))

/-- A complete size-by-size characterization of the joint spectrum.
For finite domains the last two conditions say n ≤ μ(G) and n ≤ k. -/
theorem exact_joint_spectrum (e₀ : Edge G) (y₀ : Y) (n : Nat) :
    (∃ W : Table G Y, Compatible W ∧ HasPacking W n ∧ ¬HasPacking W (n+1)) ↔
      ((OneCondition G Y ∧ 1 ≤ n) ∨ 2 ≤ n) ∧
      (∃ f : Fin n → Edge G, ∀ i j, i ≠ j → Apart (f i) (f j)) ∧
      (∃ g : Fin n → Y, ∀ i j, i ≠ j → g i ≠ g j) := by
  classical
  constructor
  · rintro ⟨W,c,pack,upper⟩
    refine ⟨?_,projects_to_matching pack⟩
    by_cases two : 2 ≤ n
    · exact .inr two
    · have nonzero : n ≠ 0 := by
        rintro rfl
        obtain ⟨y,hy⟩ := c.edges e₀
        exact upper (has_one hy)
      have one : n = 1 := by omega
      subst n
      exact .inl ⟨(one_table_iff y₀).mp ⟨W,c,upper⟩,by decide⟩
  · rintro ⟨lo,⟨f,matching⟩,⟨g,labels⟩⟩
    rcases lo with ⟨cond,lower⟩ | lower
    · obtain ⟨W,c,small⟩ := (one_table_iff y₀).mpr cond
      exact joint_interval c (fun big => small (restrict_packing (by omega) big)) f g matching labels
    · exact joint_interval (concentrated_compatible e₀ y₀)
        (fun big => concentrated_no_three e₀ y₀ (restrict_packing (by omega) big)) f g matching labels

end JoinAudit
