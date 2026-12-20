import JoinAudit.Split

/-! The starred biclique-cover argument of Theorem 6.2. This module proves
an exact cut characterization. Its final packing corollary names the
separate, concrete path/cut duality from Proposition 3.1 as a hypothesis. -/
namespace JoinAudit

variable {X Z : Type} {G : X → Z → Prop}

structure Rectangle (X Z : Type) where
  l : X → Prop
  r : Z → Prop

def Rectangle.In (s : Rectangle X Z) (x : X) (z : Z) := s.l x ∧ s.r z
def Rectangle.Live (s : Rectangle X Z) := ∃ x z, s.In x z

/-- Empty slots allow a cover by at most n rectangles. -/
structure Cover (G : X → Z → Prop) (n : Nat) where
  rect : Fin n → Rectangle X Z
  exactUnion : ∀ x z, G x z ↔ ∃ i, (rect i).In x z

def atCentre (v : Sum X Z) (x : X) (z : Z) : Prop :=
  match v with | .inl a => x = a | .inr b => z = b

def deleteVertex (G : X → Z → Prop) (v : Sum X Z) (x : X) (z : Z) :=
  G x z ∧ ¬atCentre v x z

def outerRole {Y : Type} (v : Sum X Z) : Role X Y Z := v.elim Role.left Role.right

theorem hits_outer {Y : Type} (v : Sum X Z) (e : Edge G) (y : Y) :
    Hits (outerRole v) e y ↔ atCentre v e.val.1 e.val.2 := by
  cases v <;> rfl

def star (G : X → Z → Prop) : Sum X Z → Rectangle X Z
  | .inl a => ⟨(· = a), G a⟩
  | .inr b => ⟨(G · b), (· = b)⟩

theorem star_iff (v : Sum X Z) (x : X) (z : Z) :
    (star G v).In x z ↔ G x z ∧ atCentre v x z := by
  cases v with
  | inl a =>
    change (x = a ∧ G a z) ↔ G x z ∧ x = a
    exact ⟨fun ⟨eq,h⟩ => ⟨eq.symm ▸ h,eq⟩, fun ⟨h,eq⟩ => ⟨eq,eq ▸ h⟩⟩
  | inr b =>
    change (G x b ∧ z = b) ↔ G x z ∧ z = b
    exact ⟨fun ⟨h,eq⟩ => ⟨eq.symm ▸ h,eq⟩, fun ⟨h,eq⟩ => ⟨eq ▸ h,eq⟩⟩

def trim (s : Rectangle X Z) : Sum X Z → Rectangle X Z
  | .inl a => ⟨fun x => s.l x ∧ x ≠ a, s.r⟩
  | .inr b => ⟨s.l, fun z => s.r z ∧ z ≠ b⟩

theorem trim_iff (s : Rectangle X Z) (v : Sum X Z) (x : X) (z : Z) :
    (trim s v).In x z ↔ s.In x z ∧ ¬atCentre v x z := by
  cases v <;> simp only [trim, Rectangle.In, atCentre] <;> grind only

def cutRect {Y : Type} (s : Split G Y) : Role X Y Z → Rectangle X Z
  | .left a => star G (.inl a)
  | .right b => star G (.inr b)
  | .middle y => ⟨s.left y,s.right y⟩

theorem cutRect_subset {Y : Type} (s : Split G Y) (v : Role X Y Z) (x : X) (z : Z)
    (h : (cutRect s v).In x z) : G x z := by
  cases v with
  | left a => exact ((star_iff (.inl a) x z).mp h).1
  | right b => exact ((star_iff (.inr b) x z).mp h).1
  | middle y => exact (s.release _ _).mpr ⟨y,h⟩

theorem inside_cutRect {Y : Type} (s : Split G Y) (v : Role X Y Z) (e : Edge G) (y : Y)
    (row : s.table e y) (hit : Hits v e y) : (cutRect s v).In e.val.1 e.val.2 := by
  cases v with
  | left a => exact (star_iff (.inl a) _ _).mpr ⟨e.property,hit⟩
  | right b => exact (star_iff (.inr b) _ _).mpr ⟨e.property,hit⟩
  | middle b =>
    change y = b at hit
    subst b
    exact row

/-- Fewer cut slots than active middle labels require a used outer vertex. -/
theorem outer_in_small_cut {k t : Nat} (s : Split G (Fin k)) (cut : Fin t → Role X (Fin k) Z)
    (cover : Cuts s.table cut) (short : t < k) :
    ∃ i v, ∃ e : Edge G, cut i = outerRole v ∧ atCentre v e.val.1 e.val.2 := by
  classical
  apply Classical.byContradiction
  intro none
  have middle (y : Fin k) : ∃ i, cut i = .middle y := by
    obtain ⟨e,row⟩ := s.compatible.labels y
    obtain ⟨i,hi⟩ := cover _ _ row
    cases eq : cut i with
    | left x =>
      rw [eq] at hi
      exact (none ⟨i,.inl x,e,eq,hi⟩).elim
    | right z =>
      rw [eq] at hi
      exact (none ⟨i,.inr z,e,eq,hi⟩).elim
    | middle b =>
      rw [eq] at hi
      change y = b at hi
      exact ⟨i,hi.symm ▸ eq⟩
  let slot (y : Fin k) := Classical.choose (middle y)
  have h (y : Fin k) : cut (slot y) = .middle y := Classical.choose_spec (middle y)
  have bound := fin_injection_bound slot (fun i j eq =>
    Role.middle.inj ((h i).symm.trans ((congrArg cut eq).trans (h j))))
  omega

/-- Delete one outer cut vertex. Every remaining cut slot supplies a
rectangle, restricted to the surviving graph. -/
theorem delete_cover_of_cut {k n : Nat} (s : Split G (Fin k))
    (cut : Fin (n+1) → Role X (Fin k) Z) (cover : Cuts s.table cut)
    (short : n+1 < k) :
    ∃ v, ∃ anchor : Edge G, atCentre v anchor.val.1 anchor.val.2 ∧ Nonempty (Cover (deleteVertex G v) n) := by
  obtain ⟨i,v,anchor,eq,incident⟩ := outer_in_small_cut s cut cover short
  refine ⟨v,anchor,incident,⟨⟨fun j => trim (cutRect s (cut (skipIndex i j))) v,?_⟩⟩⟩
  intro x z
  constructor
  · rintro ⟨edge,survives⟩
    let e : Edge G := ⟨(x,z),edge⟩
    obtain ⟨y,row⟩ := s.compatible.edges e
    obtain ⟨j,hit⟩ := cover e y row
    have ne : j ≠ i := by
      intro same
      rw [same,eq] at hit
      exact survives ((hits_outer v e y).mp hit)
    obtain ⟨a,ha⟩ := skipIndex_surj i j ne
    refine ⟨a,(trim_iff _ _ _ _).mpr ⟨?_,survives⟩⟩
    rw [ha]
    exact inside_cutRect s _ e y row hit
  · rintro ⟨i,hi⟩
    have h := (trim_iff _ _ _ _).mp hi
    exact ⟨cutRect_subset s _ _ _ h.1,h.2⟩

def singletonRect (e : Edge G) : Rectangle X Z := ⟨(· = e.val.1),(· = e.val.2)⟩

/-- Empty residual-cover slots can be filled using an existing edge. -/
noncomputable def fillRect (r : Rectangle X Z) (e : Edge G) : Rectangle X Z := by
  classical
  exact if r.Live then r else singletonRect e

theorem fill_live (r : Rectangle X Z) (e : Edge G) : (fillRect r e).Live := by
  classical
  by_cases h : r.Live
  · simp [fillRect,h]
  · exact ⟨e.val.1,e.val.2,by simp [fillRect,h,singletonRect,Rectangle.In]⟩

theorem fill_subset (r : Rectangle X Z) (e : Edge G) (old : ∀ x z, r.In x z → G x z)
    (x : X) (z : Z) (h : (fillRect r e).In x z) : G x z := by
  classical
  by_cases live : r.Live
  · exact old _ _ (by simpa [fillRect,live] using h)
  · have pair : x = e.val.1 ∧ z = e.val.2 := by simpa [fillRect,live,singletonRect,Rectangle.In] using h
    exact pair.1.symm ▸ pair.2.symm ▸ e.property

/-- Retain n residual rectangles and give every spare label the full star.
Its center plus the n assigned labels meets every path. -/
theorem cut_of_delete_cover {k n : Nat} (short : n < k) (v : Sum X Z) (e : Edge G)
    (incident : atCentre v e.val.1 e.val.2) (C : Cover (deleteVertex G v) n) :
    ∃ (s : Split G (Fin k)) (cut : Fin (n+1) → Role X (Fin k) Z), Cuts s.table cut := by
  classical
  let R (y : Fin k) := if h : y.val < n then fillRect (C.rect ⟨y.val,h⟩) e else star G v
  have live (y : Fin k) : (R y).Live := by
    dsimp only [R]
    split
    · exact fill_live _ _
    · exact ⟨e.val.1,e.val.2,(star_iff _ _ _).mpr ⟨e.property,incident⟩⟩
  have release (x : X) (z : Z) : G x z ↔ ∃ y, (R y).In x z := by
    constructor
    · intro edge
      by_cases hit : atCentre v x z
      · refine ⟨⟨n,short⟩,?_⟩
        simpa [R] using (star_iff v x z).mpr ⟨edge,hit⟩
      · obtain ⟨i,hi⟩ := (C.exactUnion x z).mp ⟨edge,hit⟩
        refine ⟨⟨i.val,by omega⟩,?_⟩
        have good : (C.rect i).Live := ⟨x,z,hi⟩
        simpa [R,i.isLt,fillRect,good] using hi
    · rintro ⟨y,hy⟩
      dsimp only [R] at hy
      split at hy
      · apply fill_subset _ e _ x z hy
        intro a b hab
        exact ((C.exactUnion a b).mpr ⟨_,hab⟩).1
      · exact ((star_iff _ _ _).mp hy).1
  let s : Split G (Fin k) := {
    left := fun y => (R y).l
    right := fun y => (R y).r
    release := release
    active := fun y => by
      obtain ⟨x,z,hx,hz⟩ := live y
      exact ⟨⟨x,hx⟩,z,hz⟩ }
  let cut (i : Fin (n+1)) : Role X (Fin k) Z :=
    if i.val < n then .middle ⟨i.val,by omega⟩ else outerRole v
  refine ⟨s,cut,?_⟩
  intro f y hy
  by_cases h : y.val < n
  · exact ⟨⟨y.val,by omega⟩,by simp [cut,h,Hits]⟩
  · refine ⟨⟨n,by omega⟩,?_⟩
    have inR : (R y).In f.val.1 f.val.2 := hy
    have inStar : (star G v).In f.val.1 f.val.2 := by simpa [R,h] using inR
    simpa [cut] using (hits_outer v f y).mpr ((star_iff _ _ _).mp inStar).2

def DeleteBound (G : X → Z → Prop) (n : Nat) : Prop :=
  ∃ v, ∃ e : Edge G, atCentre v e.val.1 e.val.2 ∧ Nonempty (Cover (deleteVertex G v) n)

/-- Exactly when a feasible split release has a realization cut by n+1 vertices. -/
theorem split_small_cut_iff {k n : Nat} (positive : 0 < k) (feasible : Split G (Fin k)) :
    (∃ (s : Split G (Fin k)) (cut : Fin (n+1) → Role X (Fin k) Z), Cuts s.table cut) ↔
      k ≤ n+1 ∨ DeleteBound G n := by
  classical
  constructor
  · rintro ⟨s,cut,h⟩
    by_cases hk : k ≤ n+1
    · exact .inl hk
    · exact .inr (delete_cover_of_cut s cut h (by omega))
  · intro h
    by_cases small : k ≤ n+1
    · let defaultRole : Role X (Fin k) Z := .middle ⟨0,positive⟩
      let cut (i : Fin (n+1)) : Role X (Fin k) Z :=
        if hh : i.val < k then .middle ⟨i.val,hh⟩ else defaultRole
      refine ⟨feasible,cut,?_⟩
      intro e y _
      exact ⟨⟨y.val,by omega⟩,by simp [cut,y.isLt,Hits]⟩
    · obtain ⟨v,e,hit,⟨C⟩⟩ := h.resolve_left small
      exact cut_of_delete_cover (by omega) v e hit C

/-- Feasibility is exactly a cover by at most k bicliques. A spare label
in an empty slot receives one existing edge. -/
theorem split_feasible_iff_cover {k : Nat} (e : Edge G) :
    Nonempty (Split G (Fin k)) ↔ Nonempty (Cover G k) := by
  classical
  constructor
  · rintro ⟨s⟩
    exact ⟨⟨fun y => ⟨s.left y,s.right y⟩,s.release⟩⟩
  · rintro ⟨C⟩
    let r (i : Fin k) := fillRect (C.rect i) e
    refine ⟨⟨fun i => (r i).l,fun i => (r i).r,?_,?_⟩⟩
    · intro x z
      constructor
      · intro edge
        obtain ⟨i,hi⟩ := (C.exactUnion _ _).mp edge
        have live : (C.rect i).Live := ⟨x,z,hi⟩
        exact ⟨i,by simpa [r,fillRect,live,Rectangle.In] using hi⟩
      · rintro ⟨i,hit⟩
        exact fill_subset (C.rect i) e (fun a b h => (C.exactUnion _ _).mpr ⟨i,h⟩) x z hit
    · intro i
      obtain ⟨x,z,hx,hz⟩ := fill_live (C.rect i) e
      exact ⟨⟨x,hx⟩,z,hz⟩

/-- Isolated outer-domain values never improve the deletion bound. Thus
minimizing over incident star centers agrees with minimizing over X ∪ Z. -/
theorem deleteBound_iff {n : Nat} (anchor : Edge G) :
    DeleteBound G n ↔ ∃ v, Nonempty (Cover (deleteVertex G v) n) := by
  classical
  constructor
  · rintro ⟨v,_,_,C⟩
    exact ⟨v,C⟩
  · rintro ⟨v,⟨C⟩⟩
    by_cases active : ∃ e : Edge G, atCentre v e.val.1 e.val.2
    · obtain ⟨e,h⟩ := active
      exact ⟨v,e,h,⟨C⟩⟩
    · let a : Sum X Z := .inl anchor.val.1
      refine ⟨a,anchor,rfl,⟨⟨fun i => trim (C.rect i) a,?_⟩⟩⟩
      intro x z
      constructor
      · rintro ⟨edge,survives⟩
        have hv : ¬atCentre v x z := fun hit =>
          active ⟨⟨(x,z),edge⟩,hit⟩
        obtain ⟨i,hi⟩ := (C.exactUnion _ _).mp ⟨edge,hv⟩
        exact ⟨i,(trim_iff _ _ _ _).mpr ⟨hi,survives⟩⟩
      · rintro ⟨i,hi⟩
        have h := (trim_iff _ _ _ _).mp hi
        exact ⟨((C.exactUnion x z).mpr ⟨i,h.1⟩).1,h.2⟩

/-- Ordinary path/cut duality for one concrete three-layer network, at the
threshold under consideration. The proof of Proposition 3.1 supplies this
hypothesis in the paper. All implications about releases below are proved. -/
def ConcreteDualityAt (G : X → Z → Prop) (k n : Nat) : Prop :=
  ∀ s : Split G (Fin k), ¬HasPacking s.table (n+2) →
    ∃ cut : Fin (n+1) → Role X (Fin k) Z, Cuts s.table cut

/-- Threshold form of L_split = min(k, 1 + min_v beta(G - v)).
The right side describes precisely the failure to guarantee n+2. -/
theorem split_threshold_from_duality {k n : Nat} (positive : 0 < k)
    (feasible : Split G (Fin k)) (duality : ConcreteDualityAt G k n) :
    (∃ s : Split G (Fin k), ¬HasPacking s.table (n+2)) ↔
      k ≤ n+1 ∨ ∃ v, Nonempty (Cover (deleteVertex G v) n) := by
  obtain ⟨anchor,_⟩ := feasible.compatible.labels ⟨0,positive⟩
  rw [← deleteBound_iff anchor]
  have cuts := split_small_cut_iff (n := n) positive feasible
  constructor
  · rintro ⟨s,small⟩
    obtain ⟨cut,h⟩ := duality s small
    exact cuts.mp ⟨s,cut,h⟩
  · intro h
    obtain ⟨s,cut,cover⟩ := cuts.mpr h
    refine ⟨s,?_⟩
    rintro ⟨p⟩
    have bound := packing_le_cut p cover
    omega

end JoinAudit
