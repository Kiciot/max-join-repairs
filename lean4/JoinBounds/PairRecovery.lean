import Std

/-!
# Pair-support recovery for the edge-name construction

The three coordinate domains may differ. Tables are predicates on complete
rows and projections use set semantics. Section one checks the reconstruction
argument in Theorem 6.6. Section two constructs the twice-subdivided, properly
colored graph and its edge-name rows from locally numbered incident edges,
as in Lemma 4.2. The source graph may have arbitrarily many vertices and edges.
-/

namespace JoinBounds.PairRecovery

inductive Role where
  | x | y | z
  deriving DecidableEq

universe u v

abbrev Row (D : Role → Type u) := (i : Role) → D i
abbrev Table (D : Role → Type u) := Row D → Prop

section Supports

variable {D : Role → Type u}

def SharesCoordinate (a b : Row D) : Prop := ∃ i, a i = b i

/-- Distinct rows are adjacent when values agree in at least one role. -/
def Conflict (a b : Row D) : Prop := a ≠ b ∧ SharesCoordinate a b

def TriangleFree (T : Table D) : Prop :=
  ∀ a b c, T a → T b → T c →
    Conflict a b → Conflict b c → Conflict c a → False

/-- A positive pair has a unique supplier. Equivalently, distinct rows agree
in at most one role. -/
def PairKeyed (T : Table D) : Prop :=
  ∀ a b, T a → T b → ∀ i j, i ≠ j → a i = b i → a j = b j → a = b

def PairSupport (T : Table D) (i j : Role) (r : Row D) : Prop :=
  ∃ s, T s ∧ s i = r i ∧ s j = r j

def PairJoin (T : Table D) (r : Row D) : Prop :=
  PairSupport T .x .y r ∧ PairSupport T .x .z r ∧ PairSupport T .y .z r

/-- The three labeled positive supports printed by a ternary release. -/
def SamePairSupports (T U : Table D) : Prop :=
  (∀ r, PairSupport T .x .y r ↔ PairSupport U .x .y r) ∧
  (∀ r, PairSupport T .x .z r ↔ PairSupport U .x .z r) ∧
  (∀ r, PairSupport T .y .z r ↔ PairSupport U .y .z r)

/-- On a pair-keyed set-valued table a positive pair is supplied exactly once,
which makes its finite histogram entry one. -/
theorem uniquePairSupplier {T : Table D} (hk : PairKeyed T) {i j : Role} (hij : i ≠ j)
    (r : Row D) (hp : PairSupport T i j r) :
    ∃ s, T s ∧ s i = r i ∧ s j = r j ∧
      ∀ t, T t → t i = r i → t j = r j → t = s := by
  obtain ⟨s, hs, si, sj⟩ := hp
  exact ⟨s, hs, si, sj, fun t ht ti tj =>
    hk t s ht hs i j hij (ti.trans si.symm) (tj.trans sj.symm)⟩

private theorem row_ext {a b : Row D}
    (hx : a .x = b .x) (hy : a .y = b .y) (hz : a .z = b .z) : a = b := by
  funext i
  cases i with
  | x => exact hx
  | y => exact hy
  | z => exact hz

/-- If a candidate cell were missing, its three pair suppliers would be
distinct and would close a triangle in the row-conflict graph. -/
theorem pairJoin_iff {T : Table D} (hT : TriangleFree T) (r : Row D) :
    PairJoin T r ↔ T r := by
  constructor
  · rintro ⟨⟨a, ha, ax, ay⟩, ⟨b, hb, bx, bz⟩, ⟨c, hc, cy, cz⟩⟩
    apply Classical.byContradiction
    intro hn
    have hab : a ≠ b := by
      intro h
      subst b
      exact hn (row_ext ax ay bz ▸ ha)
    have hbc : b ≠ c := by
      intro h
      subst c
      exact hn (row_ext bx cy bz ▸ hb)
    have hca : c ≠ a := by
      intro h
      subst c
      exact hn (row_ext ax ay cz ▸ ha)
    exact hT a b c ha hb hc
      ⟨hab, .intro .x (ax.trans bx.symm)⟩
      ⟨hbc, .intro .z (bz.trans cz.symm)⟩
      ⟨hca, .intro .y (cy.trans ay.symm)⟩
  · intro hr
    exact ⟨⟨r, hr, rfl, rfl⟩, ⟨r, hr, rfl, rfl⟩, ⟨r, hr, rfl, rfl⟩⟩

/-- Pair supports alone determine this table among *all* compatible tables.
The candidate completion has no structural hypothesis. -/
theorem uniquelyDetermined {T U : Table D} (hT : TriangleFree T)
    (hk : PairKeyed T) (hs : SamePairSupports T U) : U = T := by
  have sub (r : Row D) (hr : U r) : T r := by
    apply (pairJoin_iff hT r).mp
    exact ⟨(hs.1 r).mpr ⟨r, hr, rfl, rfl⟩,
      (hs.2.1 r).mpr ⟨r, hr, rfl, rfl⟩,
      (hs.2.2 r).mpr ⟨r, hr, rfl, rfl⟩⟩
  funext r
  apply propext
  refine ⟨sub r, ?_⟩
  intro hr
  obtain ⟨s, hu, hx, hy⟩ :=
    (hs.1 r).mp ⟨r, hr, rfl, rfl⟩
  exact hk s r (sub s hu) hr .x .y (by decide) hx hy ▸ hu

def OccursAtMostTwice (T : Table D) : Prop :=
  ∀ r s t, T r → T s → T t → ∀ i, r i = s i → s i = t i →
    r = s ∨ s = t ∨ t = r

/-- A packing of k rows uses each value at most once in each coordinate. -/
def Packing (T : Table D) (k : Nat) : Prop :=
  ∃ f : Fin k → Row D, (∀ i, T (f i)) ∧
    ∀ i j, i ≠ j → ∀ c, f i c ≠ f j c

end Supports

namespace ThreeRowExample

private def single (i : Role) : Row (fun _ => Bool) := fun j => decide (i = j)
private def zeroRow : Row (fun _ => Bool) := fun _ => false
private def table : Table (fun _ => Bool) := fun r => ∃ i, single i = r

/-- The companion's three-row control. The table is 001, 010, 100.
Every pair has at most one supplier and every role value occurs at most
twice, but the supports admit the additional cell 000. -/
theorem spuriousCell :
    ∃ T : Table (fun _ => Bool), PairKeyed T ∧ OccursAtMostTwice T ∧
      ∃ r, PairJoin T r ∧ ¬ T r := by
  refine ⟨table, ?_, ?_, zeroRow, ?_, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ i j hij hi hj
    cases a <;> cases b <;> cases i <;> cases j <;> simp_all [single]
  · rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ i ha hb
    cases a <;> cases b <;> cases c <;> cases i <;> simp_all [single]
  · exact ⟨⟨single .z, ⟨.z, rfl⟩, rfl, rfl⟩,
      ⟨single .y, ⟨.y, rfl⟩, rfl, rfl⟩, ⟨single .x, ⟨.x, rfl⟩, rfl, rfl⟩⟩
  · rintro ⟨i, h⟩
    have e := congrFun h i
    simp [single, zeroRow] at e

end ThreeRowExample

namespace Subdivision

/-- The two incidences of an oriented input edge. The orientation only
distinguishes the ends; adjacency below is undirected. -/
inductive EdgeEnd (E : Type v) where
  | first (e : E)
  | last (e : E)

def EdgeEnd.edge {E : Type v} : EdgeEnd E → E
  | .first e | .last e => e

/-- A locally numbered incidence representation of a subcubic graph.
At each vertex, the incident ends have distinct ports from the three roles.
There is no restriction relating the ports assigned at opposite ends. -/
structure PortGraph (V : Type u) (E : Type v) where
  endpoint : EdgeEnd E → V
  noLoop : ∀ e, endpoint (.first e) ≠ endpoint (.last e)
  port : EdgeEnd E → Role
  localPorts : ∀ h k, endpoint h = endpoint k → port h = port k → h = k

/-- At most three incident ends per vertex, expressed without a preassigned coloring:
three optional slots suffice to list the incidences at that one vertex. -/
def DegreeAtMostThree {V : Type u} {E : Type v} (endpoint : EdgeEnd E → V) : Prop :=
  ∀ v, ∃ slots : Role → Option (EdgeEnd E),
    ∀ h, endpoint h = v → ∃ i, slots i = some h

/-- A local ordering of each incidence set supplies arm ports. This step has
no graph edge-colorability assumption. -/
noncomputable def PortGraph.ofSubcubic {V : Type u} {E : Type v}
    (endpoint : EdgeEnd E → V)
    (noLoop : ∀ e, endpoint (.first e) ≠ endpoint (.last e))
    (degree : DegreeAtMostThree endpoint) : PortGraph V E := by
  classical
  let slots (v : V) := Classical.choose (degree v)
  have cover (h : EdgeEnd E) : ∃ i, slots (endpoint h) i = some h :=
    Classical.choose_spec (degree (endpoint h)) h rfl
  let tag (h : EdgeEnd E) : Role := Classical.choose (cover h)
  have tag_spec (h : EdgeEnd E) : slots (endpoint h) (tag h) = some h :=
    Classical.choose_spec (cover h)
  refine ⟨endpoint, noLoop, tag, ?_⟩
  intro h k hv hc
  have hh := tag_spec h
  rw [hv, hc] at hh
  exact Option.some.inj (hh.symm.trans (tag_spec k))

/-- Every original edge becomes old--inner(first)--inner(last)--old. -/
inductive Vertex (V : Type u) (E : Type v) where
  | original (a : V)
  | inner (h : EdgeEnd E)

inductive Segment (E : Type v) where
  | arm (h : EdgeEnd E)
  | middle (e : E)

inductive Name (V : Type u) (E : Type v) where
  | edge (s : Segment E)
  | privateVertex (a : Vertex V E)

/-- A middle color unused at either incident arm. -/
private def spare : Role → Role → Role
  | .x, .x => .y
  | .x, .y => .z
  | .x, .z => .y
  | .y, .x => .z
  | .y, .y => .x
  | .y, .z => .x
  | .z, .x => .y
  | .z, .y => .x
  | .z, .z => .x

private theorem spare_ne_first (i j : Role) : spare i j ≠ i := by
  cases i <;> cases j <;> decide

private theorem spare_ne_last (i j : Role) : spare i j ≠ j := by
  cases i <;> cases j <;> decide

/-- Adjacency in the twice-subdivision is defined from the original edge endpoints
alone, independently of local ports or edge names. -/
def SubdivAdjacent {V : Type u} {E : Type v} (endpoint : EdgeEnd E → V) :
    Vertex V E → Vertex V E → Prop
  | .original _, .original _ => False
  | .original v, .inner h | .inner h, .original v => endpoint h = v
  | .inner h, .inner k => h ≠ k ∧ h.edge = k.edge

namespace PortGraph

variable {V : Type u} {E : Type v} (g : PortGraph V E)

def color : Segment E → Role
  | .arm h => g.port h
  | .middle e => spare (g.port (.first e)) (g.port (.last e))

def onSegment : Segment E → Vertex V E → Prop
  | .arm h, .original v => g.endpoint h = v
  | .arm h, .inner k => h = k
  | .middle _, .original _ => False
  | .middle e, .inner h => h.edge = e

abbrev adjacent := SubdivAdjacent g.endpoint

private theorem same_edge_same_endpoint {h k : EdgeEnd E}
    (he : h.edge = k.edge) (hv : g.endpoint h = g.endpoint k) : h = k := by
  cases h with
  | first e =>
    cases k with
    | first f => exact congrArg EdgeEnd.first he
    | last f =>
      change e = f at he
      subst f
      exact False.elim (g.noLoop e hv)
  | last e =>
    cases k with
    | last f => exact congrArg EdgeEnd.last he
    | first f =>
      change e = f at he
      subst f
      exact False.elim (g.noLoop e hv.symm)

private theorem only_two_ends {a b c : EdgeEnd E}
    (hab : a.edge = b.edge) (hbc : b.edge = c.edge) : a = b ∨ b = c ∨ c = a := by
  cases a <;> cases b <;> cases c <;> simp_all [EdgeEnd.edge]

/-- A loop-free graph has a triangle-free twice-subdivision. -/
theorem noTriangle {a b c : Vertex V E}
    (hab : g.adjacent a b) (hbc : g.adjacent b c) (hca : g.adjacent c a) : False := by
  cases a with
  | original x =>
    cases b with
    | original _ => exact hab
    | inner j =>
      cases c with
      | original _ => exact hca
      | inner k => exact hbc.1 (g.same_edge_same_endpoint hbc.2 (hab.trans hca.symm))
  | inner i =>
    cases b with
    | original y =>
      cases c with
      | original _ => exact hbc
      | inner k => exact hca.1 (g.same_edge_same_endpoint hca.2 (hbc.trans hab.symm))
    | inner j =>
      cases c with
      | original _ => exact hab.1 (g.same_edge_same_endpoint hab.2 (hca.trans hbc.symm))
      | inner k =>
        rcases only_two_ends hab.2 hbc.2 with h | h | h
        · exact hab.1 h
        · exact hbc.1 h
        · exact hca.1 h

private theorem mid_ne_arm (h : EdgeEnd E) : g.color (.middle h.edge) ≠ g.port h := by
  cases h with
  | first e => exact spare_ne_first _ _
  | last e => exact spare_ne_last _ _

/-- The arm ports and the chosen middle colors form a proper edge coloring. -/
theorem uniqueColorAt {a : Vertex V E} {s t : Segment E}
    (hs : g.onSegment s a) (ht : g.onSegment t a) (hc : g.color s = g.color t) : s = t := by
  cases a with
  | original x =>
    cases s with
    | middle _ => exact False.elim hs
    | arm h =>
      cases t with
      | middle _ => exact False.elim ht
      | arm k => exact congrArg Segment.arm (g.localPorts h k (hs.trans ht.symm) hc)
  | inner k =>
    cases s with
    | arm h =>
      cases t with
      | arm j => exact congrArg Segment.arm (hs.trans ht.symm)
      | middle e =>
        change h = k at hs
        change k.edge = e at ht
        subst h
        subst e
        exact False.elim (g.mid_ne_arm k hc.symm)
    | middle e =>
      cases t with
      | arm h =>
        change h = k at ht
        change k.edge = e at hs
        subst h
        subst e
        exact False.elim (g.mid_ne_arm k hc)
      | middle f => exact congrArg Segment.middle (hs.symm.trans ht)

private theorem adjacent_of_segment {s : Segment E} {a b : Vertex V E} (hne : a ≠ b)
    (ha : g.onSegment s a) (hb : g.onSegment s b) : g.adjacent a b := by
  cases s <;> cases a <;> cases b <;> simp_all [onSegment, adjacent, SubdivAdjacent]

private theorem segment_of_adjacent {a b : Vertex V E} (hab : g.adjacent a b) :
    ∃ s, g.onSegment s a ∧ g.onSegment s b := by
  cases a with
  | original x =>
    cases b with
    | original _ => exact False.elim hab
    | inner k => exact ⟨.arm k, hab, rfl⟩
  | inner h =>
    cases b with
    | original _ => exact ⟨.arm h, rfl, hab⟩
    | inner k => exact ⟨.middle h.edge, rfl, hab.2.symm⟩

private theorem adjacent_distinct {a b : Vertex V E} (hab : g.adjacent a b) : a ≠ b := by
  intro eq
  subst b
  cases a with
  | original _ => exact hab
  | inner h => exact hab.1 rfl

/-- Two distinct vertices belong together to at most one segment. -/
theorem uniqueBetween {s t : Segment E} {a b : Vertex V E} (hne : a ≠ b)
    (sa : g.onSegment s a) (sb : g.onSegment s b)
    (ta : g.onSegment t a) (tb : g.onSegment t b) : s = t := by
  cases a <;> cases b <;> cases s <;> cases t <;> simp_all [onSegment]

private theorem two_endpoints {s : Segment E} {a b c : Vertex V E}
    (ha : g.onSegment s a) (hb : g.onSegment s b) (hc : g.onSegment s c) :
    a = b ∨ b = c ∨ c = a := by
  cases s with
  | arm h => cases a <;> cases b <;> cases c <;> simp_all [onSegment]
  | middle e =>
    cases a with
    | original _ => exact False.elim ha
    | inner i =>
      cases b with
      | original _ => exact False.elim hb
      | inner j =>
        cases c with
        | original _ => exact False.elim hc
        | inner k =>
          rcases only_two_ends (ha.trans hb.symm) (hb.trans hc.symm) with h | h | h
          · exact Or.inl (congrArg Vertex.inner h)
          · exact Or.inr (Or.inl (congrArg Vertex.inner h))
          · exact Or.inr (Or.inr (congrArg Vertex.inner h))

/-- A row contains one edge name in each occupied color and a vertex-private
name in each vacant coordinate. Edge uniqueness above makes the choice independent
of the witness picked by `Classical.choose`. -/
noncomputable def encode (a : Vertex V E) (i : Role) : Name V E := by
  classical
  exact if h : ∃ s, g.onSegment s a ∧ g.color s = i then
    .edge (Classical.choose h)
  else .privateVertex a

private theorem encode_edge_iff {a : Vertex V E} {i : Role} {s : Segment E} :
    g.encode a i = .edge s ↔ g.onSegment s a ∧ g.color s = i := by
  classical
  unfold encode
  split
  next h =>
    constructor
    · intro eq
      have e : Classical.choose h = s := Name.edge.inj eq
      exact e ▸ Classical.choose_spec h
    · intro hs
      exact congrArg Name.edge (g.uniqueColorAt (Classical.choose_spec h).1 hs.1
        ((Classical.choose_spec h).2.trans hs.2.symm))
  next h =>
    constructor
    · intro eq
      cases eq
    · intro hs
      exact False.elim (h ⟨s, hs⟩)

private theorem private_owner {a b : Vertex V E} {i : Role}
    (h : g.encode a i = .privateVertex b) : a = b := by
  classical
  unfold encode at h
  split at h
  · cases h
  · exact Name.privateVertex.inj h

private theorem shared_iff_segment {a b : Vertex V E} (hne : a ≠ b) (i : Role) :
    g.encode a i = g.encode b i ↔ ∃ s, g.onSegment s a ∧ g.onSegment s b ∧ g.color s = i := by
  constructor
  · intro h
    cases eq : g.encode a i with
    | edge s =>
      have ha := (g.encode_edge_iff).mp eq
      have hb := (g.encode_edge_iff).mp (h.symm.trans eq)
      exact ⟨s, ha.1, hb.1, ha.2⟩
    | privateVertex k =>
      exact False.elim (hne ((g.private_owner eq).trans (g.private_owner (h.symm.trans eq)).symm))
  · rintro ⟨s, ha, hb, hcol⟩
    exact ((g.encode_edge_iff).mpr ⟨ha, hcol⟩).trans ((g.encode_edge_iff).mpr ⟨hb, hcol⟩).symm

private theorem two_roles_pin_vertex {a b : Vertex V E} {i j : Role} (hne : i ≠ j)
    (hi : g.encode a i = g.encode b i) (hj : g.encode a j = g.encode b j) : a = b := by
  apply Classical.byContradiction
  intro h
  obtain ⟨s, sa, sb, si⟩ := (g.shared_iff_segment h i).mp hi
  obtain ⟨t, ta, tb, tj⟩ := (g.shared_iff_segment h j).mp hj
  have st := g.uniqueBetween h sa sb ta tb
  subst t
  exact hne (si.symm.trans tj)

theorem encode_injective {a b : Vertex V E} (hab : g.encode a = g.encode b) : a = b :=
  g.two_roles_pin_vertex (i := .x) (j := .y) (by decide) (congrFun hab .x) (congrFun hab .y)

/-- Every segment contributes exactly its conflict between distinct vertices. -/
theorem conflict_iff_adjacent (a b : Vertex V E) : Conflict (g.encode a) (g.encode b) ↔ g.adjacent a b := by
  constructor
  · rintro ⟨hne, i, hi⟩
    have hv : a ≠ b := fun h => hne (congrArg g.encode h)
    obtain ⟨s, sa, sb, _⟩ := (g.shared_iff_segment hv i).mp hi
    exact g.adjacent_of_segment hv sa sb
  · intro hab
    have hv := g.adjacent_distinct hab
    obtain ⟨s, sa, sb⟩ := g.segment_of_adjacent hab
    exact ⟨fun h => hv (g.encode_injective h),
      ⟨g.color s, (g.shared_iff_segment hv _).mpr ⟨s, sa, sb, rfl⟩⟩⟩

def rows : Table (fun _ => Name V E) := fun r => ∃ a, g.encode a = r

theorem rows_triangleFree : TriangleFree g.rows := by
  rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ab bc ca
  exact g.noTriangle ((g.conflict_iff_adjacent a b).mp ab)
    ((g.conflict_iff_adjacent b c).mp bc) ((g.conflict_iff_adjacent c a).mp ca)

theorem rows_pairKeyed : PairKeyed g.rows := by
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ i j hij hi hj
  exact congrArg g.encode (g.two_roles_pin_vertex hij hi hj)

/-- A given role value occurs in at most two rows of the edge-name table,
including private values and graphs with isolated original vertices. -/
theorem occurrenceTwo (r s t : Row (fun _ => Name V E))
    (hr : g.rows r) (hs : g.rows s) (ht : g.rows t) (i : Role)
    (rs : r i = s i) (st : s i = t i) : r = s ∨ s = t ∨ t = r := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  obtain ⟨c, rfl⟩ := ht
  cases eq : g.encode a i with
  | privateVertex k =>
    exact Or.inl (congrArg g.encode ((g.private_owner eq).trans (g.private_owner (rs.symm.trans eq)).symm))
  | edge e =>
    have ea := (g.encode_edge_iff.mp eq).1
    have eb := (g.encode_edge_iff.mp (rs.symm.trans eq)).1
    have ec := (g.encode_edge_iff.mp ((rs.trans st).symm.trans eq)).1
    rcases g.two_endpoints ea eb ec with h | h | h
    · exact Or.inl (congrArg g.encode h)
    · exact Or.inr (Or.inl (congrArg g.encode h))
    · exact Or.inr (Or.inr (congrArg g.encode h))

/-- The specialized join-recovery statement used by the hardness reduction. -/
theorem rows_exactJoin (r : Row (fun _ => Name V E)) : PairJoin g.rows r ↔ g.rows r :=
  pairJoin_iff g.rows_triangleFree r

/-- Any set-valued completion of the positive labeled pair supports of the
reduction instance is literally the original table. -/
theorem rows_uniqueCompletion (U : Table (fun _ => Name V E))
    (hs : SamePairSupports g.rows U) : U = g.rows :=
  uniquelyDetermined g.rows_triangleFree g.rows_pairKeyed hs

/-- An independent family has distinct vertices and no adjacency between them. -/
def independent {I : Type} (f : I → Vertex V E) : Prop :=
  ∀ i j, i ≠ j → f i ≠ f j ∧ ¬ g.adjacent (f i) (f j)

theorem disjoint_iff_independent {I : Type} (f : I → Vertex V E) :
    (∀ i j, i ≠ j → ∀ c, g.encode (f i) c ≠ g.encode (f j) c) ↔ g.independent f := by
  constructor
  · intro hd i j hij
    constructor
    · intro he
      exact hd i j hij .x (congrArg (fun v => g.encode v .x) he)
    · intro adj
      obtain ⟨_, c, hc⟩ := (g.conflict_iff_adjacent _ _).mpr adj
      exact hd i j hij c hc
  · intro h i j hij c hc
    obtain ⟨hne, hna⟩ := h i j hij
    exact hna ((g.conflict_iff_adjacent _ _).mp
      ⟨fun he => hne (g.encode_injective he), c, hc⟩)

/-- The coordinate-packing threshold of the constructed rows equals the
independent-set threshold of the twice-subdivided graph, for every k. -/
theorem packing_iff_independent (k : Nat) :
    Packing g.rows k ↔ ∃ f : Fin k → Vertex V E, g.independent f := by
  classical
  constructor
  · rintro ⟨r, hr, hd⟩
    let f (i : Fin k) : Vertex V E := Classical.choose (hr i)
    have eq (i : Fin k) : g.encode (f i) = r i := Classical.choose_spec (hr i)
    refine ⟨f, (g.disjoint_iff_independent f).mp ?_⟩
    intro i j hij c
    simpa only [eq] using hd i j hij c
  · rintro ⟨f, hf⟩
    exact ⟨fun i => g.encode (f i), fun i => ⟨f i, rfl⟩,
      (g.disjoint_iff_independent f).mpr hf⟩

/-- The threshold question over *some compatible table* is exactly
independent-set feasibility on the twice-subdivision. -/
theorem completionPacking_iff_independent (k : Nat) :
    (∃ U, SamePairSupports g.rows U ∧ Packing U k) ↔
      ∃ f : Fin k → Vertex V E, g.independent f := by
  constructor
  · rintro ⟨U, hU, hpack⟩
    exact (g.packing_iff_independent k).mp (g.rows_uniqueCompletion U hU ▸ hpack)
  · intro h
    exact ⟨g.rows, ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
      (g.packing_iff_independent k).mpr h⟩

end PortGraph

/-- From every loop-free subcubic input, construct a ternary table with binary
pair histograms and at most two occurrences of each role value. Its supports
identify the table, and a compatible completion has a k-packing exactly when
the twice-subdivided input graph has an independent family of size k. -/
theorem subcubicReduction {V : Type u} {E : Type v} (endpoint : EdgeEnd E → V)
    (noLoop : ∀ e, endpoint (.first e) ≠ endpoint (.last e))
    (degree : DegreeAtMostThree endpoint) :
    ∃ T : Table (fun _ => Name V E),
      PairKeyed T ∧ TriangleFree T ∧ OccursAtMostTwice T ∧
      (∀ U, SamePairSupports T U → U = T) ∧
      ∀ k, (∃ U, SamePairSupports T U ∧ Packing U k) ↔
        ∃ f : Fin k → Vertex V E, ∀ i j, i ≠ j →
          f i ≠ f j ∧ ¬ SubdivAdjacent endpoint (f i) (f j) := by
  let g := PortGraph.ofSubcubic endpoint noLoop degree
  exact ⟨g.rows, g.rows_pairKeyed, g.rows_triangleFree, g.occurrenceTwo,
    g.rows_uniqueCompletion, g.completionPacking_iff_independent⟩

end Subdivision
end JoinBounds.PairRecovery
