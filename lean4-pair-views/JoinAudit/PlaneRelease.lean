import JoinAudit.Split

/-! The incidence-plane witness for the direct certificate in Section 7.
The finite geometry enters through its usual incidence, intersection, and
degree properties. All table and packing statements below are proved here.
Line, label, and point values belong to distinct roles. -/
namespace JoinAudit

theorem footprint_sum_bound {α β : Type} (xs : List α) (f : α → List β)
    (d : Nat) (deg : ∀ x, (f x).length ≤ d) :
    (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa [List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (deg a) ih

namespace PlaneRelease

variable {Line Point : Type} {G : Line → Point → Prop} {w : Nat}

/-- The three types of published pairs in the full-label incidence release. -/
inductive Pair (G : Line → Point → Prop) (w : Nat) where
  | lineLabel (line : Line) (label : Fin w)
  | labelPoint (label : Fin w) (point : Point)
  | linePoint (edge : Edge G)

/-- Role values appearing in extensions of each of the three types of pair. -/
def Contains : Pair G w → Role Line (Fin w) Point → Prop
  | .lineLabel l _, .left l' => l' = l
  | .lineLabel _ i, .middle j => j = i
  | .lineLabel l _, .right p => G l p
  | .labelPoint _ p, .left l => G l p
  | .labelPoint i _, .middle j => j = i
  | .labelPoint _ p, .right p' => p' = p
  | .linePoint e, .left l => l = e.val.1
  | .linePoint _, .middle _ => True
  | .linePoint e, .right p => p = e.val.2

def Extends : Pair G w → Edge G → Fin w → Prop
  | .lineLabel l a, e, b => e.val.1 = l ∧ b = a
  | .labelPoint a p, e, b => b = a ∧ e.val.2 = p
  | .linePoint f, e, _ => e = f

/-- The footprint formulas agree with the union of the role values in all
candidate rows extending the published pair. -/
theorem footprint_semantics (anyLabel : Fin w)
    (lineLive : ∀ l, ∃ p, G l p) (pointLive : ∀ p, ∃ l, G l p)
    (pair : Pair G w) (v : Role Line (Fin w) Point) :
    Contains pair v ↔ ∃ e y, Extends pair e y ∧ Hits v e y := by
  cases pair with
  | lineLabel l a =>
    obtain ⟨p,inc⟩ := lineLive l
    cases v with
    | left x =>
      constructor
      · intro h
        exact ⟨⟨(l,p),inc⟩,a,⟨rfl,rfl⟩,(show x = l from h).symm⟩
      · rintro ⟨e,y,⟨hl,_⟩,hx⟩
        exact (show e.val.1 = x from hx).symm.trans hl
    | middle b =>
      constructor
      · intro h
        exact ⟨⟨(l,p),inc⟩,a,⟨rfl,rfl⟩,(show b = a from h).symm⟩
      · rintro ⟨e,y,⟨_,hy⟩,hb⟩
        exact (show y = b from hb).symm.trans hy
    | right z =>
      constructor
      · intro h
        exact ⟨⟨(l,z),h⟩,a,⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨e,y,⟨hl,_⟩,hz⟩
        change G l z
        rw [←hl, ←(show e.val.2 = z from hz)]
        exact e.property
  | labelPoint a p =>
    obtain ⟨l,inc⟩ := pointLive p
    cases v with
    | left x =>
      constructor
      · intro h
        exact ⟨⟨(x,p),h⟩,a,⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨e,y,⟨_,hp⟩,hx⟩
        change G x p
        rw [←hp, ←(show e.val.1 = x from hx)]
        exact e.property
    | middle b =>
      constructor
      · intro h
        exact ⟨⟨(l,p),inc⟩,a,⟨rfl,rfl⟩,(show b = a from h).symm⟩
      · rintro ⟨e,y,⟨hy,_⟩,hb⟩
        exact (show y = b from hb).symm.trans hy
    | right z =>
      constructor
      · intro h
        exact ⟨⟨(l,p),inc⟩,a,⟨rfl,rfl⟩,(show z = p from h).symm⟩
      · rintro ⟨e,y,⟨_,hp⟩,hz⟩
        exact (show e.val.2 = z from hz).symm.trans hp
  | linePoint f =>
    cases v with
    | left x =>
      constructor
      · intro h
        exact ⟨f,anyLabel,rfl,(show x = f.val.1 from h).symm⟩
      · rintro ⟨e,y,he,hx⟩
        change e = f at he
        subst e
        exact (show f.val.1 = x from hx).symm
    | middle b =>
      constructor
      · intro _
        exact ⟨f,b,rfl,rfl⟩
      · intro _
        exact True.intro
    | right z =>
      constructor
      · intro h
        exact ⟨f,anyLabel,rfl,(show z = f.val.2 from h).symm⟩
      · rintro ⟨e,y,he,hz⟩
        change e = f at he
        subst e
        exact (show f.val.2 = z from hz).symm

def Separate (a b : Pair G w) := ∀ v, Contains a v → Contains b v → False

private def slot : Pair G w → Fin 2
  | .lineLabel .. => 0
  | .labelPoint .. => 1
  | .linePoint .. => 0

private theorem intersect_slot
    (y : Fin w)
    (meet : ∀ a b : Line, ∃ p, G a p ∧ G b p)
    (joinPts : ∀ a b : Point, ∃ l, G l a ∧ G l b)
    (a b : Pair G w) (eq : slot a = slot b) :
    ∃ v, Contains a v ∧ Contains b v := by
  cases a with
  | lineLabel l i =>
    cases b with
    | lineLabel m j =>
      obtain ⟨p,h,k⟩ := meet l m
      exact ⟨.right p,h,k⟩
    | labelPoint _ _ => simp [slot] at eq
    | linePoint e => exact ⟨.middle i,rfl,True.intro⟩
  | labelPoint i p =>
    cases b with
    | lineLabel _ _ => simp [slot] at eq
    | labelPoint j q =>
      obtain ⟨l,h,k⟩ := joinPts p q
      exact ⟨.left l,h,k⟩
    | linePoint _ => simp [slot] at eq
  | linePoint e =>
    cases b with
    | lineLabel _ i => exact ⟨.middle i,True.intro,rfl⟩
    | labelPoint _ _ => simp [slot] at eq
    | linePoint _ => exact ⟨.middle y,True.intro,True.intro⟩

/-- There is a disjoint pair of footprints and every disjoint family has size at most two. -/
theorem direct_two (a b : Fin w) (ab : a ≠ b)
    (l : Line) (p : Point) (off : ¬G l p)
    (meet : ∀ x y : Line, ∃ z, G x z ∧ G y z)
    (joinPts : ∀ x y : Point, ∃ z, G z x ∧ G z y) :
    (∃ e f : Pair G w, Separate e f) ∧
    ∀ k (f : Fin k → Pair G w),
      (∀ i j, i ≠ j → Separate (f i) (f j)) → k ≤ 2 := by
  constructor
  · refine ⟨.lineLabel l a,.labelPoint b p,?_⟩
    intro v h g
    cases v with
    | left x => exact off ((show x = l from h) ▸ g)
    | middle y => exact ab ((show y = a from h).symm.trans g)
    | right z => exact off ((show z = p from g) ▸ h)
  · intro k f sep
    apply fin_injection_bound (fun i => slot (f i))
    intro i j eq
    apply Classical.byContradiction
    intro ij
    obtain ⟨v,h,g⟩ := intersect_slot a meet joinPts (f i) (f j) eq
    exact sep i j ij v h g

private theorem outside_list {n : Nat} (xs : List (Fin n)) (short : xs.length < n) :
    ∃ x, x ∉ xs := by
  classical
  apply Classical.byContradiction
  intro none
  have sub : List.finRange n ⊆ xs := by
    intro x _
    exact Classical.byContradiction (fun absent => none ⟨x,absent⟩)
  have bound := (List.nodup_finRange n).length_le_of_subset sub
  simp at bound
  omega

private def extend {T : Table G (Fin w)} {k : Nat} (old : Packing T k)
    (e : Edge G) (y : Fin w) (present : T e y)
    (fresh : ∀ i, Apart e (old.edge i) ∧ y ≠ old.label i) : Packing T (k+1) := by
  refine ⟨Fin.cases e old.edge,Fin.cases y old.label,?_,?_⟩
  · intro i
    exact Fin.cases present (fun j => old.present j) i
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · intro h
      exact (h rfl).elim
    · intro _
      exact fresh b
    · intro _
      exact ⟨apart_symm (fresh a).1, Ne.symm (fresh a).2⟩
    · intro h
      exact old.disjoint a b (fun eq => h (congrArg Fin.succ eq))

/-- A table realizing each line-label pair packs all labels. The finite line
count and bound on lines through a point are explicit incidence parameters. -/
theorem full_matching {q : Nat} {Point : Type}
    {G : Fin (q*(q+1)+1) → Point → Prop}
    (pencil : Point → List (Fin (q*(q+1)+1)))
    (degree : ∀ p, (pencil p).length ≤ q+1)
    (incident : ∀ l p, G l p → l ∈ pencil p)
    (T : Table G (Fin (q+1)))
    (release : ∀ l y, ∃ (p : Point) (h : G l p), T ⟨(l,p),h⟩ y) :
    HasPacking T (q+1) ∧ ∀ k, HasPacking T k → k ≤ q+1 := by
  constructor
  · have build : ∀ k, k ≤ q+1 → HasPacking T k := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
      | succ k ih =>
        intro le
        have small : k ≤ q := by omega
        obtain ⟨old⟩ := ih (by omega)
        let points := (List.finRange k).map (fun i => (old.edge i).val.2)
        have count := footprint_sum_bound points pencil (q+1) degree
        have size : points.length = k := by simp [points]
        rw [size] at count
        have bound := Nat.mul_le_mul_right (q+1) small
        obtain ⟨l,avoid⟩ := outside_list (points.flatMap pencil) (by omega)
        have miss (i : Fin k) : ¬ G l (old.edge i).val.2 := by
          intro h
          apply avoid
          apply List.mem_flatMap_of_mem
          · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
          · exact incident _ _ h
        let labels := (List.finRange k).map old.label
        have short : labels.length < q+1 := by simpa [labels] using (show k < q+1 by omega)
        obtain ⟨y,unused⟩ := outside_list labels short
        obtain ⟨p,h,present⟩ := release l y
        refine ⟨extend old ⟨(l,p),h⟩ y present ?_⟩
        intro i
        constructor
        · constructor
          · intro eq
            exact miss i ((show l = (old.edge i).val.1 from eq).symm ▸ (old.edge i).property)
          · intro eq
            exact miss i ((show p = (old.edge i).val.2 from eq) ▸ h)
        · intro eq
          apply unused
          exact List.mem_map.mpr ⟨i,List.mem_finRange i,eq.symm⟩
    exact build (q+1) (Nat.le_refl _)
  · rintro k ⟨p⟩
    apply fin_injection_bound p.label
    intro i j eq
    exact Classical.byContradiction (fun ne => (p.disjoint i j ne).2 eq)

end PlaneRelease

namespace DirectPacking

variable {F X Y Z : Type} {G : X → Z → Prop}

def DisjointFamily {R : Type} {n : Nat} (foot : F → List R) (sel : Fin n → F) :=
  ∀ i j, i ≠ j → ∀ v, v ∈ foot (sel i) → v ∈ foot (sel j) → False

/-- A maximum family of rank-r footprints gives a compatible table whose
every packing has size at most P*r. Instantiate F with the released pairs,
candidate with their natural join, and r with the fiber width plus two. -/
theorem rank_upper {P r : Nat} (candidate : Table G Y)
    (realizes : F → Edge G → Y → Prop) (foot : F → List (Role X Y Z))
    (semantics : ∀ f v, v ∈ foot f ↔
      ∃ e y, candidate e y ∧ realizes f e y ∧ Hits v e y)
    (rank : ∀ f, (foot f).length ≤ r)
    (sel : Fin P → F) (disj : DisjointFamily foot sel)
    (maximal : ∀ g : Fin (P+1) → F, ¬DisjointFamily foot g) :
    ∃ T : Table G Y, (∀ e y, T e y → candidate e y) ∧
      (∀ f, ∃ e y, T e y ∧ realizes f e y) ∧
      ∀ k, HasPacking T k → k ≤ P*r := by
  classical
  let chosen := (List.finRange P).map sel
  let cover := chosen.flatMap foot
  have inside (i : Fin P) (v) (h : v ∈ foot (sel i)) : v ∈ cover :=
    List.mem_flatMap.mpr ⟨sel i,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,h⟩
  have every (f : F) : ∃ v, v ∈ foot f ∧ v ∈ cover := by
    apply Classical.byContradiction
    intro none
    apply maximal (Fin.cases f sel)
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · intro h
      exact (h rfl).elim
    · intro _ v h bmem
      exact none ⟨v,h,inside b v bmem⟩
    · intro _ v amem h
      exact none ⟨v,h,inside a v amem⟩
    · intro h
      exact disj a b (fun eq => h (congrArg Fin.succ eq))
  let T : Table G Y := fun e y => candidate e y ∧ ∃ v, v ∈ cover ∧ Hits v e y
  refine ⟨T,fun _ _ h => h.1,?_,?_⟩
  · intro f
    obtain ⟨v,hf,hcover⟩ := every f
    obtain ⟨e,y,hc,hr,hv⟩ := (semantics f v).mp hf
    exact ⟨e,y,⟨hc,v,hcover,hv⟩,hr⟩
  · rintro k ⟨packing⟩
    have cut : Cuts T cover.get := by
      intro e y h
      obtain ⟨v,member,hit⟩ := h.2
      obtain ⟨i,eq⟩ := List.mem_iff_get.mp member
      exact ⟨i,eq.symm ▸ hit⟩
    have size := footprint_sum_bound chosen foot r rank
    have len : chosen.length = P := by simp [chosen]
    rw [len] at size
    exact Nat.le_trans (packing_le_cut packing cut) size

end DirectPacking
end JoinAudit
