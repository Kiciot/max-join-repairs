import Std

/-!
# Restoring the published labels in Theorem 6.2

For the split schema, every middle label carries a rectangle of outer pairs.
The intermediate-value proof first works in a temporary system with extra labels.
Given an equally large packing and cut there, this module constructs a system on the
published labels, proves it has exactly the original outer projection, and proves
that its packing maximum is unchanged. Endpoint and temporary-label types are arbitrary.
-/

namespace JoinBounds.Relabel

universe u v w v'

private def Injects {A : Type u} {B : Type v} (f : A → B) : Prop :=
  ∀ ⦃a b⦄, f a = f b → a = b

/-! Counting tools for the finite indices, independent of a graph library. -/

private def skip (pivot a : Fin (m + 1)) (different : a.val ≠ pivot.val) : Fin m :=
  if h : a.val < pivot.val then
    ⟨a.val, by have := pivot.isLt; omega⟩
  else
    ⟨a.val - 1, by have := a.isLt; omega⟩

private theorem skip_injective {pivot a b : Fin (m + 1)}
    {ha : a.val ≠ pivot.val} {hb : b.val ≠ pivot.val}
    (h : skip pivot a ha = skip pivot b hb) : a = b := by
  apply Fin.ext
  have eq := congrArg Fin.val h
  by_cases al : a.val < pivot.val <;> by_cases bl : b.val < pivot.val <;>
    simp [skip, al, bl] at eq <;> omega

private theorem finite_bound (m : Nat) :
    ∀ {n : Nat} (f : Fin n → Fin m), Injects f → n ≤ m := by
  induction m with
  | zero =>
    intro n f _
    cases n with
    | zero => exact Nat.le_refl 0
    | succ n => exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ m ih =>
    intro n f hf
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      let last : Fin (n + 1) := ⟨n, by omega⟩
      let keep (i : Fin n) : Fin (n + 1) := ⟨i.val, by have := i.isLt; omega⟩
      have avoids (i : Fin n) : (f (keep i)).val ≠ (f last).val := by
        intro h
        have e : keep i = last := hf (Fin.ext h)
        have bad : i.val = n := congrArg Fin.val e
        exact (Nat.ne_of_lt i.isLt) bad
      let g (i : Fin n) : Fin m := skip (f last) (f (keep i)) (avoids i)
      have hg : Injects g := by
        intro i j h
        have eq : f (keep i) = f (keep j) := skip_injective h
        exact Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) (hf eq))
      exact Nat.succ_le_succ (ih g hg)

/-- An injection between finite index sets bounds their sizes. -/
theorem fin_le_of_injective {n m : Nat} (f : Fin n → Fin m)
    (h : Function.Injective f) : n ≤ m :=
  finite_bound m f h

private theorem finite_onto {n : Nat} (f : Fin n → Fin n) (hf : Injects f)
    (a : Fin n) : ∃ b, f b = a := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    apply Classical.byContradiction
    intro missing
    have avoids (i : Fin (n + 1)) : (f i).val ≠ a.val :=
      fun h => missing ⟨i, Fin.ext h⟩
    let g (i : Fin (n + 1)) : Fin n := skip a (f i) (avoids i)
    have hg : Injects g := by
      intro a b h
      exact hf (skip_injective h)
    have bad := finite_bound n g hg
    omega

structure Rectangle (X : Type u) (Z : Type w) where
  leftSet : X → Prop
  rightSet : Z → Prop

def Rectangle.contains (r : Rectangle X Z) (x : X) (z : Z) : Prop :=
  r.leftSet x ∧ r.rightSet z

abbrev Network (X : Type u) (Y : Type v) (Z : Type w) := Y → Rectangle X Z

variable {X : Type u} {Y : Type v} {Z : Type w}

def Edge (S : Network X Y Z) (x : X) (z : Z) : Prop :=
  ∃ y, (S y).contains x z

def Active (S : Network X Y Z) (y : Y) : Prop :=
  ∃ edge : X × Z, (S y).contains edge.1 edge.2

structure Path (X : Type u) (Y : Type v) (Z : Type w) where
  x : X
  y : Y
  z : Z

def Supported (S : Network X Y Z) (p : Path X Y Z) : Prop :=
  (S p.y).contains p.x p.z

structure Packing (S : Network X Y Z) (size : Nat) where
  path : Fin size → Path X Y Z
  supported : ∀ i, Supported S (path i)
  distinctLeft : ∀ ⦃i j⦄, (path i).x = (path j).x → i = j
  distinctMiddle : ∀ ⦃i j⦄, (path i).y = (path j).y → i = j
  distinctRight : ∀ ⦃i j⦄, (path i).z = (path j).z → i = j

inductive Vertex (X : Type u) (Y : Type v) (Z : Type w)
  | left (x : X)
  | middle (y : Y)
  | right (z : Z)

def Vertex.hits (vtx : Vertex X Y Z) (p : Path X Y Z) : Prop :=
  match vtx with
  | .left x => p.x = x
  | .middle y => p.y = y
  | .right z => p.z = z

def Vertex.outer (vtx : Vertex X Y Z) : Prop :=
  match vtx with
  | .left _ | .right _ => True
  | .middle _ => False

structure Cut (S : Network X Y Z) (size : Nat) where
  vertex : Fin size → Vertex X Y Z
  hitsAll : ∀ p, Supported S p → ∃ i, (vertex i).hits p

private theorem at_most_one_path {S : Network X Y Z} (p : Packing S n)
    (vtx : Vertex X Y Z) {i j : Fin n}
    (hi : vtx.hits (p.path i)) (hj : vtx.hits (p.path j)) : i = j := by
  cases vtx with
  | left _ => exact p.distinctLeft (hi.trans hj.symm)
  | middle _ => exact p.distinctMiddle (hi.trans hj.symm)
  | right _ => exact p.distinctRight (hi.trans hj.symm)

private noncomputable def owner {S : Network X Y Z} (p : Packing S n)
    (c : Cut S m) (i : Fin n) : Fin m :=
  Classical.choose (c.hitsAll _ (p.supported i))

private theorem owner_hits {S : Network X Y Z} (p : Packing S n)
    (c : Cut S m) (i : Fin n) : (c.vertex (owner p c i)).hits (p.path i) :=
  Classical.choose_spec (c.hitsAll _ (p.supported i))

private theorem owners_injective {S : Network X Y Z} (p : Packing S n)
    (c : Cut S m) : Injects (owner p c) := by
  intro i j eq
  have hi := owner_hits p c i
  rw [eq] at hi
  exact at_most_one_path p _ hi (owner_hits p c j)

theorem packing_le_cut {S : Network X Y Z} (p : Packing S n) (c : Cut S m) :
    n ≤ m :=
  finite_bound m (owner p c) (owners_injective p c)

private theorem middle_hits_same_label {vtx : Vertex X Y Z} {a b : Path X Y Z}
    (noOuter : ¬ vtx.outer) (ha : vtx.hits a) (hb : vtx.hits b) : a.y = b.y := by
  cases vtx with
  | left _ => exact False.elim (noOuter True.intro)
  | middle _ => exact ha.trans hb.symm
  | right _ => exact False.elim (noOuter True.intro)

/-- A cut with fewer vertices than the number of active labels must use an endpoint. -/
theorem smaller_cut_has_outer {S : Network X Y Z} (c : Cut S j)
    (original : Fin k → Y) (distinct : ∀ ⦃a b⦄, original a = original b → a = b)
    (active : ∀ i, Active S (original i)) (fewer : j < k) :
    ∃ a, (c.vertex a).outer := by
  apply Classical.byContradiction
  intro none
  let edge (i : Fin k) : X × Z := Classical.choose (active i)
  let path (i : Fin k) : Path X Y Z := ⟨(edge i).1, original i, (edge i).2⟩
  have supported (i : Fin k) : Supported S (path i) := Classical.choose_spec (active i)
  let pick (i : Fin k) : Fin j := Classical.choose (c.hitsAll _ (supported i))
  have hit (i : Fin k) : (c.vertex (pick i)).hits (path i) :=
    Classical.choose_spec (c.hitsAll _ (supported i))
  have inj : Injects pick := by
    intro a b eq
    have ha := hit a
    rw [eq] at ha
    exact distinct (middle_hits_same_label (fun h => none ⟨pick b, h⟩) ha (hit b))
  have bound := finite_bound j pick inj
  omega

/-! Rectangles from a cut. At an outer vertex we use its full star in the release. -/

private def fromVertex (S : Network X Y Z) : Vertex X Y Z → Rectangle X Z
  | .left x => ⟨fun a => a = x, fun b => Edge S x b⟩
  | .middle y => S y
  | .right z => ⟨fun a => Edge S a z, fun b => b = z⟩

private theorem projects {S : Network X Y Z} (vtx : Vertex X Y Z) {x : X} {z : Z}
    (h : (fromVertex S vtx).contains x z) : Edge S x z := by
  cases vtx with
  | left a =>
    obtain ⟨hx, hz⟩ := h
    change x = a at hx
    subst a
    exact hz
  | middle y => exact ⟨y, h⟩
  | right b =>
    obtain ⟨hx, hz⟩ := h
    change z = b at hz
    subst b
    exact hx

private theorem hit_in_rectangle {S : Network X Y Z} (vtx : Vertex X Y Z)
    (p : Path X Y Z) (hs : Supported S p) (hit : vtx.hits p) :
    (fromVertex S vtx).contains p.x p.z := by
  cases vtx with
  | left a =>
    change p.x = a at hit
    subst a
    exact ⟨rfl, p.y, hs⟩
  | middle y =>
    change p.y = y at hit
    subst y
    exact hs
  | right b =>
    change p.z = b at hit
    subst b
    exact ⟨⟨p.y, hs⟩, rfl⟩

private def singletonRect (x : X) (z : Z) : Rectangle X Z :=
  ⟨fun a => a = x, fun b => b = z⟩

private def translated {Y' : Type v'} (vtx : Vertex X Y Z) (label : Y') :
    Vertex X Y' Z :=
  match vtx with
  | .left a => .left a
  | .middle _ => .middle label
  | .right b => .right b

private theorem translated_hits_base {S : Network X Y Z} {Y' : Type v'}
    (vtx : Vertex X Y Z) (label : Y') (x : X) (z : Z)
    (h : (fromVertex S vtx).contains x z) :
    (translated vtx label).hits ⟨x, label, z⟩ := by
  cases vtx with
  | left _ => exact h.1
  | middle _ => rfl
  | right _ => exact h.2

private theorem translated_hits_spare {Y' : Type v'} (vtx : Vertex X Y Z)
    (outer : vtx.outer) (old : Path X Y Z) (hit : vtx.hits old)
    (baseLabel extra : Y') (x : X) (z : Z)
    (h : (singletonRect old.x old.z).contains x z) :
    (translated vtx baseLabel).hits ⟨x, extra, z⟩ := by
  cases vtx with
  | left _ => exact h.1.trans hit
  | right _ => exact h.2.trans hit
  | middle _ => exact False.elim outer

private def keepLabel (le : j ≤ k) (i : Fin j) : Fin k :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩

private theorem has_spare (b : Fin k) (h : ¬ b.val < j) : j < k := by
  have := b.isLt
  omega

private def publishedRectangles {S : Network X Y Z} (p : Packing S j)
    (vtx : Fin j → Vertex X Y Z) (anchor : j < k → Fin j)
    (b : Fin k) : Rectangle X Z :=
  if hb : b.val < j then
    fromVertex S (vtx ⟨b.val, hb⟩)
  else
    let a := anchor (has_spare b hb)
    singletonRect (p.path a).x (p.path a).z

/--
Temporary labels may include all the labels added in the interpolation argument.
The `original` map identifies the distinct active labels that were present before those
additions. The output uses exactly `Fin k`, preserves the outer pairs, contains a packing
of size `j`, and admits an equal-size cut. Every packing in it has size at most `j`.
-/
theorem restore_published_labels {S : Network X Y Z} (p : Packing S j) (c : Cut S j)
    (le : j ≤ k) (original : Fin k → Y)
    (distinct : ∀ ⦃a b⦄, original a = original b → a = b)
    (active : ∀ i, Active S (original i)) :
    ∃ R : Network X (Fin k) Z,
      (∀ x z, Edge R x z ↔ Edge S x z) ∧
      (∀ b, Active R b) ∧ Nonempty (Packing R j) ∧ Nonempty (Cut R j) ∧
      (∀ n, Packing R n → n ≤ j) := by
  classical
  let vtx (i : Fin j) := c.vertex (owner p c i)
  have paired (i : Fin j) : (vtx i).hits (p.path i) := owner_hits p c i
  have allUsed (a : Fin j) : ∃ i, owner p c i = a :=
    finite_onto _ (owners_injective p c) a
  have outerAvailable (h : j < k) : ∃ i, (vtx i).outer := by
    obtain ⟨a, ha⟩ := smaller_cut_has_outer c original distinct active h
    obtain ⟨i, hi⟩ := allUsed a
    exact ⟨i, by simpa [vtx, hi] using ha⟩
  let anchor (h : j < k) : Fin j := Classical.choose (outerAvailable h)
  have outerAnchor (h : j < k) : (vtx (anchor h)).outer :=
    Classical.choose_spec (outerAvailable h)
  let R : Network X (Fin k) Z := publishedRectangles p vtx anchor
  have base (i : Fin j) : R (keepLabel le i) = fromVertex S (vtx i) := by
    simp [R, publishedRectangles, keepLabel, i.isLt]
  have spare (b : Fin k) (hb : ¬ b.val < j) :
      R b = singletonRect (p.path (anchor (has_spare b hb))).x
                          (p.path (anchor (has_spare b hb))).z := by
    simp [R, publishedRectangles, hb]
  have keptPath (i : Fin j) :
      (R (keepLabel le i)).contains (p.path i).x (p.path i).z := by
    rw [base]
    exact hit_in_rectangle _ _ (p.supported i) (paired i)
  let packed : Packing R j := {
    path := fun i => ⟨(p.path i).x, keepLabel le i, (p.path i).z⟩
    supported := keptPath
    distinctLeft := p.distinctLeft
    distinctMiddle := by
      intro a b h
      exact Fin.ext (congrArg (fun y : Fin k => y.val) h)
    distinctRight := p.distinctRight
  }
  have same (x : X) (z : Z) : Edge R x z ↔ Edge S x z := by
    constructor
    · rintro ⟨b, mem⟩
      by_cases hb : b.val < j
      · let i : Fin j := ⟨b.val, hb⟩
        have rb : R b = fromVertex S (vtx i) := base i
        rw [rb] at mem
        exact projects _ mem
      · rw [spare b hb] at mem
        let i := anchor (has_spare b hb)
        obtain ⟨hx, hz⟩ := mem
        change x = (p.path i).x at hx
        change z = (p.path i).z at hz
        rw [hx, hz]
        exact ⟨(p.path i).y, p.supported i⟩
    · rintro ⟨b, supported⟩
      let route : Path X Y Z := ⟨x, b, z⟩
      obtain ⟨a, hit⟩ := c.hitsAll route supported
      obtain ⟨i, hi⟩ := allUsed a
      have hit' : (vtx i).hits route := by simpa [vtx, hi] using hit
      refine ⟨keepLabel le i, ?_⟩
      rw [base]
      exact hit_in_rectangle _ route supported hit'
  have every (b : Fin k) : Active R b := by
    by_cases hb : b.val < j
    · let i : Fin j := ⟨b.val, hb⟩
      exact ⟨((p.path i).x, (p.path i).z), keptPath i⟩
    · let i := anchor (has_spare b hb)
      refine ⟨((p.path i).x, (p.path i).z), ?_⟩
      rw [spare b hb]
      exact ⟨rfl, rfl⟩
  let separator : Cut R j := {
    vertex := fun i => translated (vtx i) (keepLabel le i)
    hitsAll := by
      rintro ⟨x, b, z⟩ supported
      change (R b).contains x z at supported
      by_cases hb : b.val < j
      · let i : Fin j := ⟨b.val, hb⟩
        have rb : R b = fromVertex S (vtx i) := base i
        rw [rb] at supported
        exact ⟨i, translated_hits_base (vtx i) b x z supported⟩
      · let h := has_spare b hb
        let i := anchor h
        rw [spare b hb] at supported
        exact ⟨i, translated_hits_spare (vtx i) (outerAnchor h) _ (paired i)
                    (keepLabel le i) b x z supported⟩
  }
  exact ⟨R, same, every, ⟨packed⟩, ⟨separator⟩, fun _ q => packing_le_cut q separator⟩


/-! Interpolation from a starting cover up to a chosen matching of the outer graph. -/

/-- One edge per index, with no endpoint reused on either side. -/
structure OuterMatching (S : Network X Y Z) (size : Nat) where
  x : Fin size → X
  z : Fin size → Z
  edge : ∀ i, Edge S (x i) (z i)
  distinctLeft : ∀ ⦃i j⦄, x i = x j → i = j
  distinctRight : ∀ ⦃i j⦄, z i = z j → i = j

/--
After `t` additions, the first `t` matching edges have fresh singleton labels.
Unused temporary labels carry empty rectangles. Old labels retain all their edges.
-/
def prefixNetwork {S : Network X Y Z} (m : OuterMatching S r) (t : Nat) :
    Network X (Sum Y (Fin r)) Z
  | .inl y => S y
  | .inr i =>
    if i.val < t then singletonRect (m.x i) (m.z i)
    else ⟨fun _ => False, fun _ => False⟩

private theorem prefix_projection {S : Network X Y Z} (m : OuterMatching S r)
    (t : Nat) (x : X) (z : Z) : Edge (prefixNetwork m t) x z ↔ Edge S x z := by
  constructor
  · rintro ⟨y, hy⟩
    cases y with
    | inl y => exact ⟨y, hy⟩
    | inr i =>
      by_cases used : i.val < t
      · have coords : x = m.x i ∧ z = m.z i := by
          simpa [prefixNetwork, used, Rectangle.contains, singletonRect] using hy
        rw [coords.1, coords.2]
        exact m.edge i
      · simp [prefixNetwork, used, Rectangle.contains] at hy
  · rintro ⟨y, hy⟩
    exact ⟨.inl y, hy⟩

private def finalPacking {S : Network X Y Z} (m : OuterMatching S r) :
    Packing (prefixNetwork m r) r where
  path i := ⟨m.x i, .inr i, m.z i⟩
  supported := by
    intro i
    simp [Supported, prefixNetwork, i.isLt, singletonRect, Rectangle.contains]
  distinctLeft := m.distinctLeft
  distinctMiddle := by
    intro a b h
    exact Sum.inr.inj h
  distinctRight := m.distinctRight

private def liftOriginal {r : Nat} : Vertex X Y Z → Vertex X (Sum Y (Fin r)) Z
  | .left a => .left a
  | .middle b => .middle (.inl b)
  | .right d => .right d

private theorem original_hits (vtx : Vertex X Y Z) (x : X) (y : Y) (z : Z)
    (h : vtx.hits ⟨x, y, z⟩) : (liftOriginal (r := r) vtx).hits ⟨x, .inl y, z⟩ := by
  cases vtx with
  | left _ => exact h
  | middle _ => exact congrArg Sum.inl h
  | right _ => exact h

private def firstCut {S : Network X Y Z} (m : OuterMatching S r) (c : Cut S n) :
    Cut (prefixNetwork m 0) n where
  vertex i := liftOriginal (c.vertex i)
  hitsAll := by
    rintro ⟨x, y, z⟩ supported
    cases y with
    | inl y =>
      obtain ⟨i, hi⟩ := c.hitsAll ⟨x, y, z⟩ supported
      exact ⟨i, original_hits _ _ _ _ hi⟩
    | inr i => simp [Supported, prefixNetwork, Rectangle.contains] at supported

/-- If the only newly supported paths use one given label, that label extends the old cut. -/
def cut_after_one_label {before after : Network X Y Z} (pivot : Y) (old : Cut before n)
    (unchanged : ∀ p : Path X Y Z, p.y ≠ pivot → Supported after p → Supported before p) :
    Cut after (n + 1) where
  vertex a := if h : a.val < n then old.vertex ⟨a.val, h⟩ else .middle pivot
  hitsAll := by
    intro p supported
    by_cases fresh : p.y = pivot
    · refine ⟨⟨n, by omega⟩, ?_⟩
      simpa [Vertex.hits] using fresh
    · obtain ⟨i, hi⟩ := old.hitsAll p (unchanged p fresh supported)
      refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
      simpa [i.isLt] using hi

private theorem old_path {S : Network X Y Z} (m : OuterMatching S r) {t : Nat}
    (more : t < r) (p : Path X (Sum Y (Fin r)) Z)
    (other : p.y ≠ .inr ⟨t, more⟩) (h : Supported (prefixNetwork m (t + 1)) p) :
    Supported (prefixNetwork m t) p := by
  obtain ⟨x, b, z⟩ := p
  cases b with
  | inl _ => exact h
  | inr i =>
    have ne : i.val ≠ t := by
      intro equal
      exact other (congrArg Sum.inr (Fin.ext equal))
    have same : (i.val < t + 1) ↔ (i.val < t) := by omega
    simpa [Supported, prefixNetwork, same] using h

private def Reaches (S : Network X Y Z) (r : Nat) : Prop :=
  ∃ n, r ≤ n ∧ Nonempty (Packing S n)

private theorem tight_at_crossing {S : Network X Y Z} (c : Cut S n) (bound : n ≤ r)
    (crossed : Reaches S r) : Nonempty (Packing S r) ∧ Nonempty (Cut S r) := by
  obtain ⟨s, lower, ⟨p⟩⟩ := crossed
  have upper := packing_le_cut p c
  have es : s = r := by omega
  have en : n = r := by omega
  subst s
  subst n
  exact ⟨⟨p⟩, ⟨c⟩⟩

/--
Hidden-center interpolation. A starting realization on the `k` active labels has
a cut of size at most `r`. Suppose the outer graph has a matching of size `r ≤ k`.
There is a realization on exactly those labels with the same outer edges and
maximum packing size exactly `r`.

The sole graph-optimization premise `duality` is the tight packing/cut existence
from Proposition 3.1 for the successive *temporary* networks. Neither the crossing
index nor a fixed-label realization at the target size is supplied.
-/
theorem realize_intermediate {S : Network X (Fin k) Z} (active : ∀ y, Active S y)
    (m : OuterMatching S r) (room : r ≤ k) (initial : Cut S lower) (start : lower ≤ r)
    (duality : ∀ t, t < r → ∃ n, Nonempty (Packing (prefixNetwork m t) n) ∧
                                   Nonempty (Cut (prefixNetwork m t) n)) :
    ∃ R : Network X (Fin k) Z,
      (∀ x z, Edge R x z ↔ Edge S x z) ∧ (∀ y, Active R y) ∧
      Nonempty (Packing R r) ∧ Nonempty (Cut R r) ∧ (∀ n, Packing R n → n ≤ r) := by
  classical
  have crossing : ∀ t, t ≤ r → Reaches (prefixNetwork m t) r →
      ∃ s, s ≤ t ∧ Nonempty (Packing (prefixNetwork m s) r) ∧
                     Nonempty (Cut (prefixNetwork m s) r) := by
    intro t
    induction t with
    | zero =>
      intro _ hit
      exact ⟨0, Nat.le_refl _, tight_at_crossing (firstCut m initial) start hit⟩
    | succ t prev =>
      intro inside hit
      by_cases already : Reaches (prefixNetwork m t) r
      · obtain ⟨s, hs, pc⟩ := prev (by omega) already
        exact ⟨s, by omega, pc⟩
      · have step : t < r := by omega
        obtain ⟨n, ⟨p⟩, ⟨c⟩⟩ := duality t step
        have below : n < r := by
          by_cases h : r ≤ n
          · exact False.elim (already ⟨n, h, ⟨p⟩⟩)
          · omega
        let next := cut_after_one_label (.inr ⟨t, step⟩) c (old_path m step)
        exact ⟨t + 1, Nat.le_refl _, tight_at_crossing next (by omega) hit⟩
  have last : Reaches (prefixNetwork m r) r := ⟨r, Nat.le_refl _, ⟨finalPacking m⟩⟩
  obtain ⟨t, _, ⟨p⟩, ⟨c⟩⟩ := crossing r (Nat.le_refl _) last
  have retained (y : Fin k) : Active (prefixNetwork m t) (.inl y) := active y
  obtain ⟨R, same, rest⟩ :=
    restore_published_labels p c room Sum.inl (by intro a b h; exact Sum.inl.inj h) retained
  exact ⟨R, fun x z => (same x z).trans (prefix_projection m t x z), rest⟩

end JoinBounds.Relabel
