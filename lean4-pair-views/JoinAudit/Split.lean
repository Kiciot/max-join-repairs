import JoinAudit.Model

/-! Split tables are binary factors on either side of each active label.
Packing and cover certificates give sharp numerical endpoints without
asking a reviewer to trust the algorithm that discovered them. -/
namespace JoinAudit

variable {X Z Y : Type} {G : X → Z → Prop}

structure Split (G : X → Z → Prop) (Y : Type) where
  left : Y → X → Prop
  right : Y → Z → Prop
  release : ∀ x z, G x z ↔ ∃ y, left y x ∧ right y z
  active : ∀ y, (∃ x, left y x) ∧ ∃ z, right y z

def Split.table (s : Split G Y) : Table G Y :=
  fun e y => s.left y e.val.1 ∧ s.right y e.val.2

theorem Split.compatible (s : Split G Y) : Compatible s.table := by
  constructor
  · intro e
    exact (s.release _ _).mp e.property
  · intro y
    obtain ⟨⟨x,hx⟩,⟨z,hz⟩⟩ := s.active y
    exact ⟨⟨(x,z), (s.release x z).mpr ⟨y,hx,hz⟩⟩, hx, hz⟩

def Incompatible (e f : Edge G) : Prop := ¬(G e.val.1 f.val.2 ∧ G f.val.1 e.val.2)

theorem incompatible_apart {e f : Edge G} (h : Incompatible e f) : Apart e f := by
  constructor
  · intro eq
    exact h ⟨eq.symm ▸ f.property, eq ▸ e.property⟩
  · intro eq
    exact h ⟨eq ▸ e.property, eq.symm ▸ f.property⟩

/-- Every incompatible-edge witness lifts to a packing in every split
realization of the released graph, irrespective of the hidden factors. -/
theorem incompatible_lifts {q : Nat} (w : Fin q → Edge G)
    (apart : ∀ i j, i ≠ j → Incompatible (w i) (w j)) (s : Split G Y) :
    HasPacking s.table q := by
  classical
  let y (i : Fin q) := Classical.choose (s.compatible.edges (w i))
  have h (i : Fin q) : s.table (w i) (y i) :=
    Classical.choose_spec (s.compatible.edges (w i))
  refine ⟨⟨w,y,h,?_⟩⟩
  intro i j ij
  have clash := apart i j ij
  refine ⟨incompatible_apart clash, ?_⟩
  intro same
  have hi := h i
  have hj := h j
  exact clash ⟨(s.release _ _).mpr ⟨y i,hi.1,same.symm ▸ hj.2⟩,
    (s.release _ _).mpr ⟨y j,hj.1,same ▸ hi.2⟩⟩

inductive Role (X Y Z : Type) where
  | left (x : X) | middle (y : Y) | right (z : Z)

def Hits (v : Role X Y Z) (e : Edge G) (y : Y) : Prop :=
  match v with
  | .left x => e.val.1 = x
  | .middle b => y = b
  | .right z => e.val.2 = z

def Cuts {k : Nat} (W : Table G Y) (cut : Fin k → Role X Y Z) : Prop :=
  ∀ e y, W e y → ∃ i, Hits (cut i) e y

theorem fin_injection_bound {n k : Nat} (f : Fin n → Fin k)
    (inj : ∀ i j, f i = f j → i = j) : n ≤ k := by
  have nd : ((List.finRange n).map f).Nodup :=
    (List.nodup_finRange n).map f (fun i j h eq => h (inj i j eq))
  have subset : (List.finRange n).map f ⊆ List.finRange k := fun a _ => List.mem_finRange a
  simpa using nd.length_le_of_subset subset

theorem packing_le_cut {W : Table G Y} {n k : Nat} {cut : Fin k → Role X Y Z}
    (p : Packing W n) (cover : Cuts W cut) : n ≤ k := by
  classical
  let slot (i : Fin n) := Classical.choose (cover _ _ (p.present i))
  have hit (i : Fin n) : Hits (cut (slot i)) (p.edge i) (p.label i) :=
    Classical.choose_spec (cover _ _ (p.present i))
  apply fin_injection_bound slot
  intro i j eq
  apply Classical.byContradiction
  intro ij
  have di := p.disjoint i j ij
  have hi := hit i
  have hj := hit j
  rw [←eq] at hj
  cases hv : cut (slot i) with
  | left x =>
    rw [hv] at hi hj
    exact di.1.1 (hi.trans hj.symm)
  | middle y =>
    rw [hv] at hi hj
    exact di.2 (hi.trans hj.symm)
  | right z =>
    rw [hv] at hi hj
    exact di.1.2 (hi.trans hj.symm)

/-- The same outer cut applies to every table with this release. -/
def OuterCuts {u : Nat} (G : X → Z → Prop) (cut : Fin u → Sum X Z) : Prop :=
  ∀ e : Edge G, ∃ i, match cut i with
    | .inl x => e.val.1 = x
    | .inr z => e.val.2 = z

theorem packing_le_outer_cut {n u : Nat} {W : Table G Y} (p : Packing W n)
    {cut : Fin u → Sum X Z} (cover : OuterCuts G cut) : n ≤ u := by
  let lifted (i : Fin u) : Role X Y Z := (cut i).elim Role.left Role.right
  apply packing_le_cut (cut := lifted) p
  intro e y _
  obtain ⟨i, h⟩ := cover e
  refine ⟨i, ?_⟩
  cases eq : cut i <;> simpa [lifted, eq, Hits] using h

/-- Certificate specification for Table 5. An incompatible family and a cut
on a low realization establish the sharp minimum. An outer cover and a
packing on a high realization establish the sharp maximum. -/
theorem split_endpoints_from_certificates {q u : Nat} (w : Fin q → Edge G)
    (independent : ∀ i j, i ≠ j → Incompatible (w i) (w j))
    (low high : Split G Y) (lowCut : Fin q → Role X Y Z) (lowCuts : Cuts low.table lowCut)
    (outer : Fin u → Sum X Z) (outerCuts : OuterCuts G outer) (highPacking : HasPacking high.table u) :
    (∀ s : Split G Y, HasPacking s.table q) ∧
    (HasPacking low.table q ∧ ¬HasPacking low.table (q+1)) ∧
    (∀ s : Split G Y, ¬HasPacking s.table (u+1)) ∧ HasPacking high.table u := by
  refine ⟨incompatible_lifts w independent, ⟨incompatible_lifts w independent low, ?_⟩, ?_, highPacking⟩
  · rintro ⟨p⟩
    have := packing_le_cut p lowCuts
    omega
  · rintro s ⟨p⟩
    have := packing_le_outer_cut p outerCuts
    omega

end JoinAudit
