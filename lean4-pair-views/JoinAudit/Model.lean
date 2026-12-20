import Std

/-! Outer-pair releases in Section 6.1. The edge subtype has exactly the
released pairs. The label type contains exactly the released active labels. -/
namespace JoinAudit

variable {X Z Y : Type} {G : X → Z → Prop}

abbrev Edge (G : X → Z → Prop) := { p : X × Z // G p.1 p.2 }
abbrev Table (G : X → Z → Prop) (Y : Type) := Edge G → Y → Prop

def Apart (e f : Edge G) : Prop := e.val.1 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2

theorem apart_symm {e f : Edge G} (h : Apart e f) : Apart f e :=
  ⟨Ne.symm h.1, Ne.symm h.2⟩

structure Compatible (W : Table G Y) : Prop where
  edges : ∀ e, ∃ y, W e y
  labels : ∀ y, ∃ e, W e y

structure Packing (W : Table G Y) (n : Nat) where
  edge : Fin n → Edge G
  label : Fin n → Y
  present : ∀ i, W (edge i) (label i)
  disjoint : ∀ i j, i ≠ j → Apart (edge i) (edge j) ∧ label i ≠ label j

abbrev HasPacking (W : Table G Y) (n : Nat) : Prop := Nonempty (Packing W n)

def Sharp (G : X → Z → Prop) (Y : Type) (n : Nat) : Prop :=
  (∀ W : Table G Y, Compatible W → HasPacking W n) ∧
  ∃ W : Table G Y, Compatible W ∧ ¬HasPacking W (n+1)

theorem has_one {W : Table G Y} {e : Edge G} {y : Y} (h : W e y) : HasPacking W 1 := by
  refine ⟨⟨fun _ => e, fun _ => y, fun _ => h, ?_⟩⟩
  intro i j hij
  exact (hij (Fin.ext (by omega))).elim

theorem has_two_iff (W : Table G Y) :
    HasPacking W 2 ↔ ∃ e f a b, W e a ∧ W f b ∧ Apart e f ∧ a ≠ b := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.edge 0, p.edge 1, p.label 0, p.label 1, p.present 0, p.present 1,
      p.disjoint 0 1 (by decide)⟩
  · rintro ⟨e, f, a, b, he, hf, hap, hab⟩
    refine ⟨⟨fun i => if i = 0 then e else f, fun i => if i = 0 then a else b, ?_, ?_⟩⟩
    · intro i
      by_cases h : i = 0 <;> simp [h, he, hf]
    · intro i j hij
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact (hij (hi.trans hj.symm)).elim
      · simpa [hi, hj] using And.intro hap hab
      · simpa [hi, hj] using And.intro (apart_symm hap) (Ne.symm hab)
      · exfalso
        apply hij
        apply Fin.ext
        have vi : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have vj : j.val ≠ 0 := fun h => hj (Fin.ext h)
        omega

def EqualLabelsOnApart (W : Table G Y) : Prop :=
  ∀ e f a b, W e a → W f b → Apart e f → a = b

theorem no_two_iff (W : Table G Y) : ¬HasPacking W 2 ↔ EqualLabelsOnApart W := by
  classical
  rw [has_two_iff]
  constructor
  · intro h e f a b ha hb hef
    apply Classical.byContradiction
    intro hne
    exact h ⟨e,f,a,b,ha,hb,hef,hne⟩
  · rintro h ⟨e,f,a,b,ha,hb,hef,hne⟩
    exact hne (h e f a b ha hb hef)

theorem packing_mono {U W : Table G Y} {n : Nat}
    (incl : ∀ e y, U e y → W e y) (h : HasPacking U n) : HasPacking W n := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.edge, p.label, fun i => incl _ _ (p.present i), p.disjoint⟩⟩

theorem compatible_mono {U W : Table G Y} (incl : ∀ e y, U e y → W e y)
    (c : Compatible U) : Compatible W := by
  constructor
  · intro e
    obtain ⟨y, h⟩ := c.edges e
    exact ⟨y, incl _ _ h⟩
  · intro y
    obtain ⟨e, h⟩ := c.labels y
    exact ⟨e, incl _ _ h⟩

def skipIndex {n : Nat} (removed : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  ⟨if i.val < removed.val then i.val else i.val+1, by split <;> omega⟩

theorem skipIndex_ne {n : Nat} (removed : Fin (n+1)) (i : Fin n) : skipIndex removed i ≠ removed := by
  intro h
  have a := congrArg Fin.val h
  simp only [skipIndex] at a
  split at a <;> omega

theorem skipIndex_inj {n : Nat} (removed : Fin (n+1)) (i j : Fin n)
    (h : skipIndex removed i = skipIndex removed j) : i = j := by
  have a := congrArg Fin.val h
  simp only [skipIndex] at a
  apply Fin.ext
  split at a <;> split at a <;> omega

theorem skipIndex_surj {n : Nat} (removed j : Fin (n+1)) (hne : j ≠ removed) :
    ∃ i : Fin n, skipIndex removed i = j := by
  have diff : j.val ≠ removed.val := fun eq => hne (Fin.ext eq)
  by_cases less : j.val < removed.val
  · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
    simp [skipIndex, less]
  · refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
    simp only [skipIndex]
    split <;> omega

end JoinAudit
