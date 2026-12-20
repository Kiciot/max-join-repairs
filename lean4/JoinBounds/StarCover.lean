import JoinBounds.Relabel

/-!
# The hidden-center lower endpoint in Theorem 6.2

For an outer graph `G`, the least size of a rectangle cover containing a full
vertex star is one plus the fewest rectangles needed after deleting one endpoint.
Cuts and explicit assignments of the published labels turn this graph quantity
into the sharp lower endpoint for the split schema.
-/

namespace JoinBounds.StarCover

open JoinBounds.Relabel

universe u v w
variable {X : Type u} {Z : Type w}

abbrev Graph (X : Type u) (Z : Type w) := X → Z → Prop
abbrev Endpoint (X : Type u) (Z : Type w) := Sum X Z

variable {G : Graph X Z}

def Incident : Endpoint X Z → X → Z → Prop
  | .inl a, x, _ => x = a
  | .inr b, _, z => z = b

def Deleted (G : Graph X Z) (v : Endpoint X Z) : Graph X Z :=
  fun x z => G x z ∧ ¬Incident v x z

def star (G : Graph X Z) : Endpoint X Z → Rectangle X Z
  | .inl a => ⟨fun x => x = a, fun z => G a z⟩
  | .inr b => ⟨fun x => G x b, fun z => z = b⟩

theorem star_contains {G : Graph X Z} {v : Endpoint X Z} {x : X} {z : Z} :
    (star G v).contains x z ↔ G x z ∧ Incident v x z := by
  cases v with
  | inl a =>
    change (x = a ∧ G a z) ↔ (G x z ∧ x = a)
    constructor <;> rintro ⟨h, e⟩
    · exact ⟨h ▸ e, h⟩
    · exact ⟨e, e ▸ h⟩
  | inr b =>
    change (G x b ∧ z = b) ↔ (G x z ∧ z = b)
    constructor <;> rintro ⟨h, e⟩ <;> subst b <;> exact ⟨h, rfl⟩

/-- A deletion restricts only the side of a rectangle containing the center. -/
def trim (r : Rectangle X Z) : Endpoint X Z → Rectangle X Z
  | .inl a => ⟨fun x => r.leftSet x ∧ x ≠ a, r.rightSet⟩
  | .inr b => ⟨r.leftSet, fun z => r.rightSet z ∧ z ≠ b⟩

theorem trim_contains {r : Rectangle X Z} {v : Endpoint X Z} {x : X} {z : Z} :
    (trim r v).contains x z ↔ r.contains x z ∧ ¬Incident v x z := by
  cases v <;> simp [trim, Rectangle.contains, Incident, and_assoc, and_left_comm, and_comm]

/-- Cover size is the length of the rectangle list. Empty entries and repetitions
can pad the list without changing its minimum possible length. -/
structure Cover (G : Graph X Z) (n : Nat) where
  rect : Network X (Fin n) Z
  projects : ∀ x z, Edge rect x z ↔ G x z

/-- The released label set is exactly `Fin k` and every published label is active. -/
structure Realization (G : Graph X Z) (k : Nat) extends Cover G k where
  active : ∀ y, Active rect y

structure CoverWithStar (G : Graph X Z) (n : Nat) extends Cover G n where
  center : Endpoint X Z
  slot : Fin n
  isStar : ∀ x z, (rect slot).contains x z ↔ G x z ∧ Incident center x z

/-- The minimum of the biclique cover numbers after deleting one outer endpoint. -/
def LeastResidual (G : Graph X Z) (d : Nat) : Prop :=
  (∃ v : Endpoint X Z, Nonempty (Cover (Deleted G v) d)) ∧
    ∀ n (v : Endpoint X Z), Cover (Deleted G v) n → d ≤ n

private theorem leastNat {P : Nat → Prop} (existsWitness : ∃ n, P n) :
    ∃ d, P d ∧ ∀ n, P n → d ≤ n := by
  classical
  have chooseLeast : ∀ n, P n → ∃ d, P d ∧ ∀ j, P j → d ≤ j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pn
      by_cases lower : ∃ c, c < n ∧ P c
      · obtain ⟨c, hc, pc⟩ := lower
        exact ih c hc pc
      · refine ⟨n, pn, ?_⟩
        intro j pj
        have hj : ¬j < n := fun h => lower ⟨j, h, pj⟩
        omega
  obtain ⟨n, pn⟩ := existsWitness
  exact chooseLeast n pn

def restrictCover (C : Cover G n) (v : Endpoint X Z) : Cover (Deleted G v) n where
  rect := fun i => trim (C.rect i) v
  projects := by
    intro x z
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨inside, outside⟩ := trim_contains.mp h
      exact ⟨(C.projects x z).mp ⟨i, inside⟩, outside⟩
    · rintro ⟨edge, outside⟩
      obtain ⟨i, inside⟩ := (C.projects x z).mpr edge
      exact ⟨i, trim_contains.mpr ⟨inside, outside⟩⟩

theorem least_residual_exists (C : Cover G n) (v : Endpoint X Z) :
    ∃ d, LeastResidual G d := by
  let P (j : Nat) := ∃ w : Endpoint X Z, Nonempty (Cover (Deleted G w) j)
  obtain ⟨d, witness, least⟩ := leastNat (P := P) ⟨n, v, ⟨restrictCover C v⟩⟩
  exact ⟨d, witness, fun j w c => least j ⟨w, ⟨c⟩⟩⟩

/-- Reinsert the deleted vertex by appending its full star. -/
def appendStar (v : Endpoint X Z) (C : Cover (Deleted G v) n) : CoverWithStar G (n + 1) where
  rect := fun i => if h : i.val < n then C.rect ⟨i.val, h⟩ else star G v
  projects := by
    intro x z
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i.val < n
      · exact ((C.projects x z).mp ⟨⟨i.val, h⟩, by simpa [h] using hi⟩).1
      · exact (star_contains.mp (by simpa [h] using hi : (star G v).contains x z)).1
    · intro e
      by_cases h : Incident v x z
      · refine ⟨Fin.last n, ?_⟩
        simpa using (star_contains.mpr ⟨e, h⟩ : (star G v).contains x z)
      · obtain ⟨i, hi⟩ := (C.projects x z).mpr ⟨e, h⟩
        refine ⟨i.castSucc, ?_⟩
        simpa [i.isLt] using hi
  center := v
  slot := Fin.last n
  isStar := by intro x z; simpa using (star_contains (G := G) (v := v) (x := x) (z := z))

/-- Remove one slot by moving the final entry into its place. -/
private def skipSlot (pivot : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val = pivot.val then Fin.last n else i.castSucc

private theorem covered_by_skipSlot (pivot j : Fin (n + 1)) (different : j ≠ pivot) :
    ∃ i : Fin n, skipSlot pivot i = j := by
  have nd : j.val ≠ pivot.val := fun h => different (Fin.ext h)
  by_cases small : j.val < n
  · refine ⟨⟨j.val, small⟩, ?_⟩
    apply Fin.ext
    simp [skipSlot, nd]
  · have jp := j.isLt
    have pp := pivot.isLt
    have hs : pivot.val < n := by omega
    refine ⟨⟨pivot.val, hs⟩, ?_⟩
    apply Fin.ext
    simp [skipSlot]
    omega

/-- Removing the star from an `n+1`-cover and trimming the other rectangles
produces an `n`-cover of the deletion. -/
def removeStar (C : CoverWithStar G (n + 1)) : Cover (Deleted G C.center) n where
  rect := fun i => trim (C.rect (skipSlot C.slot i)) C.center
  projects := by
    intro x z
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨inside, outside⟩ := trim_contains.mp hi
      exact ⟨(C.projects x z).mp ⟨skipSlot C.slot i, inside⟩, outside⟩
    · rintro ⟨edge, outside⟩
      obtain ⟨j, inside⟩ := (C.projects x z).mpr edge
      have different : j ≠ C.slot := by
        intro e
        subst j
        exact outside ((C.isStar x z).mp inside).2
      obtain ⟨i, same⟩ := covered_by_skipSlot C.slot j different
      exact ⟨i, trim_contains.mpr ⟨same ▸ inside, outside⟩⟩

theorem star_cover_minimum (least : LeastResidual G d) :
    Nonempty (CoverWithStar G (d + 1)) ∧
    ∀ n, CoverWithStar G n → d + 1 ≤ n := by
  obtain ⟨⟨v, ⟨c⟩⟩, bound⟩ := least
  refine ⟨⟨appendStar v c⟩, ?_⟩
  intro n c
  cases n with
  | zero => exact Fin.elim0 c.slot
  | succ n => exact Nat.succ_le_succ (bound n c.center (removeStar c))

/-! A published-label cut smaller than the number of active labels contains an
outer vertex. Each cut vertex supplies a rectangle; an outer vertex supplies
its entire star. -/

private def vertexRect (S : Realization G k) : Vertex X (Fin k) Z → Rectangle X Z
  | .left x => star G (.inl x)
  | .middle y => S.rect y
  | .right z => star G (.inr z)

private theorem cut_rect_edge (S : Realization G k) (v : Vertex X (Fin k) Z)
    (inside : (vertexRect S v).contains x z) : G x z := by
  cases v with
  | left a => exact ((star_contains (G := G) (v := .inl a)).mp inside).1
  | middle y => exact (S.projects x z).mp ⟨y, inside⟩
  | right b => exact ((star_contains (G := G) (v := .inr b)).mp inside).1

private theorem cut_hit_inside (S : Realization G k) (v : Vertex X (Fin k) Z)
    (p : Path X (Fin k) Z) (support : Supported S.rect p) (hit : v.hits p) :
    (vertexRect S v).contains p.x p.z := by
  have e := (S.projects p.x p.z).mp ⟨p.y, support⟩
  cases v with
  | left a => exact (star_contains (G := G) (v := .inl a)).mpr ⟨e, hit⟩
  | middle y =>
    change p.y = y at hit
    subst y
    exact support
  | right b => exact (star_contains (G := G) (v := .inr b)).mpr ⟨e, hit⟩

private def coverOfCut (S : Realization G k) (c : Cut S.rect j) : Cover G j where
  rect := fun i => vertexRect S (c.vertex i)
  projects := by
    intro x z
    constructor
    · rintro ⟨i, inside⟩
      exact cut_rect_edge S _ inside
    · intro edge
      obtain ⟨y, inside⟩ := (S.projects x z).mpr edge
      let p : Path X (Fin k) Z := ⟨x, y, z⟩
      obtain ⟨i, hit⟩ := c.hitsAll p inside
      exact ⟨i, cut_hit_inside S _ p inside hit⟩

theorem star_cover_of_small_cut (S : Realization G k) (c : Cut S.rect j) (small : j < k) :
    Nonempty (CoverWithStar G j) := by
  obtain ⟨i, outer⟩ := smaller_cut_has_outer c id (fun ⦃_ _⦄ h => h) S.active small
  let A := coverOfCut S c
  cases eq : c.vertex i with
  | left x =>
    refine ⟨{ toCover := A, center := .inl x, slot := i, isStar := ?_ }⟩
    intro a b
    change (vertexRect S (c.vertex i)).contains a b ↔ _
    rw [eq]
    exact star_contains (G := G) (v := .inl x)
  | middle y => rw [eq] at outer; exact False.elim outer
  | right z =>
    refine ⟨{ toCover := A, center := .inr z, slot := i, isStar := ?_ }⟩
    intro a b
    change (vertexRect S (c.vertex i)).contains a b ↔ _
    rw [eq]
    exact star_contains (G := G) (v := .inr z)

/-- Every cut of every realization has at least the claimed lower endpoint. -/
theorem lower_bound_on_cuts (least : LeastResidual G d) (S : Realization G k) (c : Cut S.rect j) :
    min k (d + 1) ≤ j := by
  by_cases small : j < k
  · obtain ⟨cover⟩ := star_cover_of_small_cut S c small
    exact Nat.le_trans (Nat.min_le_right _ _) ((star_cover_minimum least).2 j cover)
  · have h : k ≤ j := by omega
    exact Nat.le_trans (Nat.min_le_left _ _) h

/-! Assign the cover rectangles to the first published labels. Empty rectangles
and spare labels receive a singleton edge incident to the chosen star center. -/

private def point (a : X) (b : Z) : Rectangle X Z := ⟨fun x => x = a, fun z => z = b⟩

private def InhabitedRect (r : Rectangle X Z) : Prop := ∃ e : X × Z, r.contains e.1 e.2

private noncomputable def activate (r : Rectangle X Z) (a : X) (b : Z) : Rectangle X Z := by
  classical
  exact if InhabitedRect r then r else point a b

private theorem activate_has_edge (r : Rectangle X Z) (a : X) (b : Z) :
    InhabitedRect (activate r a b) := by
  classical
  by_cases h : InhabitedRect r
  · simp [activate, h]
  · simp only [activate, ite_eq_right h]
    exact ⟨(a, b), rfl, rfl⟩

private theorem activate_keeps {r : Rectangle X Z} (inside : r.contains x z) (a : X) (b : Z) :
    (activate r a b).contains x z := by
  classical
  have h : InhabitedRect r := ⟨(x,z), inside⟩
  simpa [activate, h] using inside

private theorem activate_cases {r : Rectangle X Z} {a x : X} {b z : Z}
    (inside : (activate r a b).contains x z) : r.contains x z ∨ (x = a ∧ z = b) := by
  classical
  by_cases h : InhabitedRect r
  · exact Or.inl (by simpa [activate, h] using inside)
  · exact Or.inr (by simpa [activate, h, point, Rectangle.contains] using inside)

private noncomputable def assign (C : Cover G m) (k : Nat) (a : X) (b : Z) :
    Network X (Fin k) Z :=
  fun y => if small : y.val < m then activate (C.rect ⟨y.val, small⟩) a b else point a b

private def keep (within : m ≤ k) (i : Fin m) : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt within⟩

private theorem assign_keeps (C : Cover G m) (within : m ≤ k) (a : X) (b : Z)
    (i : Fin m) : assign C k a b (keep within i) = activate (C.rect i) a b := by
  simp [assign, keep, i.isLt]

private theorem assign_active (C : Cover G m) (y : Fin k) (a : X) (b : Z) :
    Active (assign C k a b) y := by
  by_cases hy : y.val < m
  · simpa [Active, assign, hy, InhabitedRect] using activate_has_edge (C.rect ⟨y.val, hy⟩) a b
  · exact ⟨(a, b), by simp [assign, hy, point, Rectangle.contains]⟩

private noncomputable def realizeCover (C : Cover G m) (within : m ≤ k) {a : X} {b : Z} (e : G a b) :
    Realization G k where
  rect := assign C k a b
  active := fun y => assign_active C y a b
  projects := by
    intro x z
    constructor
    · rintro ⟨y, inside⟩
      by_cases hy : y.val < m
      · have h : (activate (C.rect ⟨y.val, hy⟩) a b).contains x z := by simpa [assign, hy] using inside
        rcases activate_cases h with hi | ⟨rfl, rfl⟩
        · exact (C.projects x z).mp ⟨⟨y.val, hy⟩, hi⟩
        · exact e
      · have h : x = a ∧ z = b := by simpa [assign, hy, point, Rectangle.contains] using inside
        obtain ⟨rfl, rfl⟩ := h
        exact e
    · intro edge
      obtain ⟨i, hi⟩ := (C.projects x z).mpr edge
      refine ⟨keep within i, ?_⟩
      rw [assign_keeps]
      exact activate_keeps hi a b

private def outerVertex : Endpoint X Z → Vertex X (Fin k) Z
  | .inl x => .left x
  | .inr z => .right z

private theorem outer_hits (v : Endpoint X Z) (p : Path X (Fin k) Z) :
    (outerVertex v).hits p ↔ Incident v p.x p.z := by cases v <;> rfl

private def starCut (C : CoverWithStar G m) (within : m ≤ k) {a : X} {b : Z}
    (incident : Incident C.center a b) : Cut (assign C.toCover k a b) m where
  vertex := fun i => if i = C.slot then outerVertex C.center else .middle (keep within i)
  hitsAll := by
    intro p supported
    have starHit (h : Incident C.center p.x p.z) :
        (outerVertex C.center).hits p := (outer_hits _ _).mpr h
    by_cases hy : p.y.val < m
    · let i : Fin m := ⟨p.y.val, hy⟩
      by_cases isCenter : i = C.slot
      · have hi : (activate (C.rect i) a b).contains p.x p.z := by
          simpa [Supported, assign, hy, i] using supported
        have ih : Incident C.center p.x p.z := by
          rcases activate_cases hi with original | ⟨hx, hz⟩
          · rw [isCenter] at original
            exact ((C.isStar p.x p.z).mp original).2
          · rw [hx, hz]; exact incident
        exact ⟨i, by simpa [isCenter] using starHit ih⟩
      · refine ⟨i, ?_⟩
        simp only [ite_eq_right isCenter, Vertex.hits]
        exact Fin.ext rfl
    · have h : p.x = a ∧ p.z = b := by
        simpa [Supported, assign, hy, point, Rectangle.contains] using supported
      have ih : Incident C.center p.x p.z := by rw [h.1, h.2]; exact incident
      exact ⟨C.slot, by simpa using starHit ih⟩

/-- Every star-containing cover that fits inside the release yields a realization
on exactly the published labels and a cut of the cover's size. -/
theorem realize_star_cover (C : CoverWithStar G m) (within : m ≤ k)
    (activeCenter : ∃ a b, G a b ∧ Incident C.center a b) :
    ∃ S : Realization G k, Nonempty (Cut S.rect m) := by
  obtain ⟨a, b, edge, incident⟩ := activeCenter
  exact ⟨realizeCover C.toCover within edge, ⟨starCut C within incident⟩⟩

/-- Minimum number of rectangles whose union is the edge relation. -/
def LeastCover (G : Graph X Z) (beta : Nat) : Prop :=
  Nonempty (Cover G beta) ∧ ∀ j, Cover G j → beta ≤ j

theorem least_cover_exists (C : Cover G n) : ∃ beta, LeastCover G beta := by
  obtain ⟨d, c, least⟩ := leastNat (P := fun j => Nonempty (Cover G j)) ⟨n, ⟨C⟩⟩
  exact ⟨d, c, fun j t => least j ⟨t⟩⟩

/-- Feasibility on exactly `k` active published labels is equivalent to
`β(G) ≤ k` on a nonempty released outer graph. -/
theorem realizable_iff_cover_number (least : LeastCover G beta) (nonempty : ∃ a b, G a b) :
    Nonempty (Realization G k) ↔ beta ≤ k := by
  constructor
  · rintro ⟨s⟩
    exact least.2 k s.toCover
  · intro fits
    obtain ⟨a, b, edge⟩ := nonempty
    obtain ⟨c⟩ := least.1
    exact ⟨realizeCover c fits edge⟩

private theorem someEdge (S : Realization G k) (positive : 0 < k) : ∃ a b, G a b := by
  let i : Fin k := ⟨0, positive⟩
  obtain ⟨⟨a, b⟩, inside⟩ := S.active i
  exact ⟨a, b, (S.projects a b).mp ⟨i, inside⟩⟩

/-- A nonempty graph has a minimum star cover centered at an active endpoint,
even if the ambient vertex types include isolated values. -/
theorem active_minimum_star_cover (least : LeastResidual G d) (nonempty : ∃ a b, G a b) :
    ∃ C : CoverWithStar G (d + 1), ∃ a b, G a b ∧ Incident C.center a b := by
  obtain ⟨⟨v, ⟨c⟩⟩, _⟩ := least
  by_cases active : ∃ a b, G a b ∧ Incident v a b
  · exact ⟨appendStar v c, active⟩
  · obtain ⟨a, b, edge⟩ := nonempty
    let whole : Cover G d := {
      rect := c.rect
      projects := by
        intro x z
        constructor
        · intro e
          exact ((c.projects x z).mp e).1
        · intro e
          exact (c.projects x z).mpr ⟨e, fun inc => active ⟨x, z, e, inc⟩⟩ }
    let center : Endpoint X Z := .inl a
    exact ⟨appendStar center (restrictCover whole center), a, b, edge, rfl⟩

private def middleCut (S : Realization G k) : Cut S.rect k where
  vertex := fun i => .middle i
  hitsAll := fun p _ => ⟨p.y, rfl⟩

/-- Exact minimum across all cuts on all compatible assignments of the `k`
published labels. The two bounds here are independent of max-flow/min-cut. -/
theorem sharp_lower_cut (least : LeastResidual G d) (start : Realization G k) :
    (∀ (S : Realization G k) j, Cut S.rect j → min k (d + 1) ≤ j) ∧
    ∃ S : Realization G k, Nonempty (Cut S.rect (min k (d + 1))) := by
  refine ⟨fun S _ c => lower_bound_on_cuts least S c, ?_⟩
  by_cases few : k ≤ d + 1
  · rw [Nat.min_eq_left few]
    exact ⟨start, ⟨middleCut start⟩⟩
  · have kpos : 0 < k := by omega
    have fits : d + 1 ≤ k := by omega
    obtain ⟨c, active⟩ := active_minimum_star_cover least (someEdge start kpos)
    simpa [Nat.min_eq_right fits] using realize_star_cover c fits active

/-- The only optimization interface for the packing interpretation is ordinary
packing/vertex-cut duality for each layered rectangle network (Proposition 3.1).
The outer release and the proposed numerical lower endpoint do not occur in it. -/
def TightFor {Y : Type v} (S : Network X Y Z) : Prop :=
  ∃ n, Nonempty (Packing S n) ∧ Nonempty (Cut S n)

/-- Each compatible realization packs at least the lower endpoint. Some
realization has a packing and an equal cut there, certifying its exact optimum. -/
theorem sharp_lower_packing (least : LeastResidual G d) (start : Realization G k)
    (duality : ∀ S : Realization G k, TightFor S.rect) :
    (∀ S : Realization G k, ∃ n, min k (d + 1) ≤ n ∧ Nonempty (Packing S.rect n)) ∧
    ∃ S : Realization G k, Nonempty (Packing S.rect (min k (d + 1))) ∧
      Nonempty (Cut S.rect (min k (d + 1))) ∧
      ∀ j, Packing S.rect j → j ≤ min k (d + 1) := by
  obtain ⟨bound, ⟨S, ⟨cut⟩⟩⟩ := sharp_lower_cut least start
  constructor
  · intro T
    obtain ⟨n, packing, ⟨otherCut⟩⟩ := duality T
    exact ⟨n, bound T n otherCut, packing⟩
  · obtain ⟨n, ⟨packing⟩, ⟨otherCut⟩⟩ := duality S
    have low := bound S n otherCut
    have high := packing_le_cut packing cut
    have eq : n = min k (d + 1) := Nat.le_antisymm high low
    exact ⟨S, eq ▸ ⟨packing⟩, ⟨cut⟩, fun _ p => packing_le_cut p cut⟩

/-- An attained value is the packing maximum of one active-label realization. -/
def Attained (G : Graph X Z) (k r : Nat) : Prop :=
  ∃ S : Realization G k, Nonempty (Packing S.rect r) ∧
    ∀ j, Packing S.rect j → j ≤ r

private def matchingFromPacking (S T : Realization G k) (P : Packing S.rect r) :
    OuterMatching T.rect r where
  x := fun i => (P.path i).x
  z := fun i => (P.path i).z
  edge := fun i => (T.projects _ _).mpr ((S.projects _ _).mp ⟨(P.path i).y, P.supported i⟩)
  distinctLeft := P.distinctLeft
  distinctRight := P.distinctRight

private def takeMatching (S T : Realization G k) (M : OuterMatching S.rect mu) (within : r ≤ mu) :
    OuterMatching T.rect r where
  x := fun i => M.x (keep within i)
  z := fun i => M.z (keep within i)
  edge := fun i => (T.projects _ _).mpr ((S.projects _ _).mp (M.edge (keep within i)))
  distinctLeft := fun ⦃_ _⦄ e => Fin.ext (congrArg (fun i : Fin mu => i.val) (M.distinctLeft e))
  distinctRight := fun ⦃_ _⦄ e => Fin.ext (congrArg (fun i : Fin mu => i.val) (M.distinctRight e))

/-- The full integer interval in the hidden-center row of Theorem 6.2. The outer
matching parameter `mu` is characterized by one actual matching and an upper
bound on all outer matchings. The two duality premises are ordinary network
packing/cut duality on published-label networks and on temporary prefix networks. -/
theorem hidden_center_interval (least : LeastResidual G d) (start : Realization G k)
    (maximum : OuterMatching start.rect mu)
    (upper : ∀ j, OuterMatching start.rect j → j ≤ mu)
    (publishedDuality : ∀ S : Realization G k, TightFor S.rect)
    (prefixDuality : ∀ (S : Realization G k) n (m : OuterMatching S.rect n) t,
      t < n → TightFor (prefixNetwork m t)) :
    Attained G k r ↔ min k (d + 1) ≤ r ∧ r ≤ min k mu := by
  constructor
  · rintro ⟨S, ⟨packing⟩, maximal⟩
    obtain ⟨n, ⟨p⟩, ⟨c⟩⟩ := publishedDuality S
    have low := Nat.le_trans (lower_bound_on_cuts least S c) (maximal n p)
    have room := packing_le_cut packing (middleCut S)
    have matchBound := upper r (matchingFromPacking S start packing)
    exact ⟨low, Nat.le_min.mpr ⟨room, matchBound⟩⟩
  · rintro ⟨low, high⟩
    obtain ⟨room, enough⟩ := Nat.le_min.mp high
    obtain ⟨S, ⟨cut⟩⟩ := (sharp_lower_cut least start).2
    let m := takeMatching start S maximum enough
    obtain ⟨R, edges, active, packing, _, optimal⟩ :=
      realize_intermediate S.active m room cut low (prefixDuality S r m)
    let T : Realization G k := {
      rect := R
      projects := fun x z => (edges x z).trans (S.projects x z)
      active := active }
    exact ⟨T, packing, optimal⟩

end JoinBounds.StarCover
