import JoinBounds.Repair

/-!
# The nonlocal root-group reduction (article §4, companion §1)

A root path is partitioned into three nonempty intervals. The two interval boundaries test
the first two edges of a triangle. A nonlocal group tests the closing edge in one atom or
transmits its ordered pair through a chain of shared children. We instantiate **every**
atom with restrictions of actual triangles. The statements below use the query and
repair semantics from `JoinBounds.Repair` and allow arbitrary numbers and arities of atoms.
-/

namespace JoinBounds.Nonlocal

structure Triple (A B C : Type) where
  left : A
  middle : B
  right : C

structure Graph (A B C : Type) where
  ab : A → B → Prop
  bc : B → C → Prop
  ac : A → C → Prop

def Triangle {A B C} (g : Graph A B C) (t : Triple A B C) : Prop :=
  g.ab t.left t.middle ∧ g.bc t.middle t.right ∧ g.ac t.left t.right

/-- Each other descendant has a fixed value indexed by its label. -/
inductive Role (F : Type) where
  | left | middle | right | token | fixed (label : F)

inductive Value (A B C F : Type) where
  | left (a : A)
  | middle (b : B)
  | right (c : C)
  | token (a : A) (c : C)
  | fixed (label : F)

def atRole {A B C F} (t : Triple A B C) : Role F → Value A B C F
  | .left => .left t.left
  | .middle => .middle t.middle
  | .right => .right t.right
  | .token => .token t.left t.right
  | .fixed label => .fixed label

def assignment {Var A B C F} (role : Var → Role F) (t : Triple A B C)
    (v : Var) : Value A B C F := atRole t (role v)

/-- The key and the entire tuple of any individual fact come from one source triangle. -/
def projectedDB {Atom Var A B C F} (q : Query Atom Var) (role : Var → Role F)
    (g : Graph A B C) : Database Atom (Value A B C F) :=
  fun a k xs => ∃ t, Triangle g t ∧ k = assignment role t (q.key a) ∧
    xs = (q.columns a).map (assignment role t)

def Occurs {Atom Var} (q : Query Atom Var) (a : Atom) (v : Var) : Prop :=
  v = q.key a ∨ v ∈ q.columns a

theorem triangleWitness {Atom Var A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} {t : Triple A B C} (ht : Triangle g t) :
    Witness q (projectedDB q role g) (assignment role t) :=
  fun _ => ⟨t, ht, rfl, rfl⟩

private theorem atomOrigin {Atom Var A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} {f : Var → Value A B C F}
    (hf : Witness q (projectedDB q role g) f) (a : Atom) :
    ∃ t, Triangle g t ∧ ∀ v, Occurs q a v → f v = assignment role t v := by
  obtain ⟨t, ht, hk, hxs⟩ := hf a
  refine ⟨t, ht, ?_⟩
  intro v hv
  rcases hv with h | h
  · simpa only [h] using hk
  · exact List.map_inj_left.mp hxs v h

/-- A path can pass through any sequence of overlapping atoms along variables of one role. -/
inductive SameRolePath {Atom Var F} (q : Query Atom Var) (role : Var → Role F) :
    Var → Var → Prop where
  | refl (v) : SameRolePath q role v v
  | step {u v w} (path : SameRolePath q role u v) (a : Atom)
      (first : Occurs q a v) (second : Occurs q a w) (same : role v = role w) :
      SameRolePath q role u w

theorem alongSharedCoordinates {Atom Var A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} {f : Var → Value A B C F}
    (hf : Witness q (projectedDB q role g) f) {u v}
    (path : SameRolePath q role u v) : f u = f v := by
  induction path with
  | refl => rfl
  | step _ a first second same ih =>
    obtain ⟨t, _, origin⟩ := atomOrigin hf a
    exact ih.trans ((origin _ first).trans ((congrArg (atRole t) same).trans (origin _ second).symm))

/-- One atom tests a boundary by mentioning a variable on each side. -/
structure Border {Atom Var F} (q : Query Atom Var) (role : Var → Role F) (l r : Role F) where
  atom : Atom
  first : Var
  second : Var
  inFirst : Occurs q atom first
  inSecond : Occurs q atom second
  kindFirst : role first = l
  kindSecond : role second = r

/-- A child-free group directly tests the outer pair; a group with children carries one token. -/
inductive Closing {Atom Var F} (q : Query Atom Var) (role : Var → Role F) where
  | direct (outer : Border q role .left .right) (noChildren : ∀ v, role v ≠ .token)
  | relayed (anchor : Var) (kind : role anchor = .token)
      (connected : ∀ v, role v = .token → SameRolePath q role anchor v)
      (leftEnd : Border q role .left .token) (rightEnd : Border q role .right .token)

/-- Syntactic data supplied by the three root intervals and the selected nonlocal group. -/
structure Geometry {Atom Var F} (q : Query Atom Var) (role : Var → Role F) where
  leftRoot : Var
  middleRoot : Var
  rightRoot : Var
  leftKind : role leftRoot = .left
  middleKind : role middleRoot = .middle
  rightKind : role rightRoot = .right
  covered : ∀ v, ∃ a, Occurs q a v
  leftConnected : ∀ v, role v = .left → SameRolePath q role leftRoot v
  middleConnected : ∀ v, role v = .middle → SameRolePath q role middleRoot v
  rightConnected : ∀ v, role v = .right → SameRolePath q role rightRoot v
  ab : Border q role .left .middle
  bc : Border q role .middle .right
  closing : Closing q role

private theorem borderOrigin {Atom Var A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} {f : Var → Value A B C F} {l r : Role F}
    (hf : Witness q (projectedDB q role g) f) (b : Border q role l r) :
    ∃ t, Triangle g t ∧ f b.first = atRole t l ∧ f b.second = atRole t r := by
  obtain ⟨t, ht, h⟩ := atomOrigin hf b.atom
  exact ⟨t, ht, (h _ b.inFirst).trans (congrArg (atRole t) b.kindFirst),
    (h _ b.inSecond).trans (congrArg (atRole t) b.kindSecond)⟩

private theorem valueAt {Atom Var A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} {f : Var → Value A B C F}
    (hf : Witness q (projectedDB q role g) f) (geo : Geometry q role) (v : Var) :
    ∃ t, f v = assignment role t v := by
  obtain ⟨a, h⟩ := geo.covered v
  obtain ⟨t, _, origin⟩ := atomOrigin hf a
  exact ⟨t, origin _ h⟩

/-- The outer-edge test and the exact value on every designated child, for either group shape. -/
private theorem closingEdge {Atom Var A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} {f : Var → Value A B C F}
    (hf : Witness q (projectedDB q role g) f) (closing : Closing q role) (a : A) (c : C)
    (left : ∀ v, role v = .left → f v = .left a)
    (right : ∀ v, role v = .right → f v = .right c) :
    g.ac a c ∧ ∀ v, role v = .token → f v = .token a c := by
  cases closing with
  | direct border noChildren =>
    obtain ⟨t, ht, h₁, h₂⟩ := borderOrigin hf border
    have ha := Value.left.inj (h₁.symm.trans (left _ border.kindFirst))
    have hc := Value.right.inj (h₂.symm.trans (right _ border.kindSecond))
    exact ⟨ha ▸ hc ▸ ht.2.2, fun v hv => False.elim (noChildren v hv)⟩
  | relayed anchor _ connected first last =>
    obtain ⟨t, ht, h₁, h₂⟩ := borderOrigin hf first
    obtain ⟨s, _, h₃, h₄⟩ := borderOrigin hf last
    have ha := Value.left.inj (h₁.symm.trans (left _ first.kindFirst))
    have hc := Value.right.inj (h₃.symm.trans (right _ last.kindFirst))
    have firstToken := alongSharedCoordinates hf (connected first.second first.kindSecond)
    have lastToken := alongSharedCoordinates hf (connected last.second last.kindSecond)
    have eqTokens : (Value.token t.left t.right : Value A B C F) = .token s.left s.right :=
      h₂.symm.trans (firstToken.symm.trans (lastToken.trans h₄))
    have htc := (Value.token.inj eqTokens).2.trans hc
    refine ⟨ha ▸ htc ▸ ht.2.2, ?_⟩
    intro v hv
    have hvToken := alongSharedCoordinates hf (connected v hv)
    exact hvToken.symm.trans (firstToken.trans (h₂.trans (by simp only [atRole, ha, htc])))

/-- Joining all atom projections recovers exactly the triangle assignments. A row of each
atom may come from a different triangle. No such mixture introduces a new assignment. -/
theorem witnessIffTriangle {Atom Var A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} (geo : Geometry q role) (f : Var → Value A B C F) :
    Witness q (projectedDB q role g) f ↔ ∃ t, Triangle g t ∧ f = assignment role t := by
  constructor
  · intro hf
    obtain ⟨ta, ha⟩ := valueAt hf geo geo.leftRoot
    obtain ⟨tb, hb⟩ := valueAt hf geo geo.middleRoot
    obtain ⟨tc, hc⟩ := valueAt hf geo geo.rightRoot
    let t : Triple A B C := ⟨ta.left, tb.middle, tc.right⟩
    have left : ∀ v, role v = .left → f v = .left t.left := by
      intro v h
      exact (alongSharedCoordinates hf (geo.leftConnected v h)).symm.trans
        (by simpa only [assignment, geo.leftKind, atRole, t] using ha)
    have middle : ∀ v, role v = .middle → f v = .middle t.middle := by
      intro v h
      exact (alongSharedCoordinates hf (geo.middleConnected v h)).symm.trans
        (by simpa only [assignment, geo.middleKind, atRole, t] using hb)
    have right : ∀ v, role v = .right → f v = .right t.right := by
      intro v h
      exact (alongSharedCoordinates hf (geo.rightConnected v h)).symm.trans
        (by simpa only [assignment, geo.rightKind, atRole, t] using hc)
    obtain ⟨ab, hab, h₁, h₂⟩ := borderOrigin hf geo.ab
    have a₁ := Value.left.inj (h₁.symm.trans (left _ geo.ab.kindFirst))
    have b₁ := Value.middle.inj (h₂.symm.trans (middle _ geo.ab.kindSecond))
    obtain ⟨bc, hbc, h₃, h₄⟩ := borderOrigin hf geo.bc
    have b₂ := Value.middle.inj (h₃.symm.trans (middle _ geo.bc.kindFirst))
    have c₂ := Value.right.inj (h₄.symm.trans (right _ geo.bc.kindSecond))
    obtain ⟨ac, token⟩ := closingEdge hf geo.closing t.left t.right left right
    refine ⟨t, ⟨a₁ ▸ b₁ ▸ hab.1, b₂ ▸ c₂ ▸ hbc.2.1, ac⟩, ?_⟩
    funext v
    cases h : role v with
    | left => simpa only [assignment, h, atRole] using left v h
    | middle => simpa only [assignment, h, atRole] using middle v h
    | right => simpa only [assignment, h, atRole] using right v h
    | token => simpa only [assignment, h, atRole] using token v h
    | fixed label =>
      obtain ⟨s, hs⟩ := valueAt hf geo v
      simpa only [assignment, h, atRole] using hs
  · rintro ⟨t, ht, rfl⟩
    exact triangleWitness ht

/-- Distinct packed triangles use different vertices separately on each of the three shores. -/
structure Disjoint {P A B C} (rows : P → Triple A B C) : Prop where
  left : ∀ i j, (rows i).left = (rows j).left → i = j
  middle : ∀ i j, (rows i).middle = (rows j).middle → i = j
  right : ∀ i j, (rows i).right = (rows j).right → i = j

/-- At an atom keyed by a fixed descendant, the other coordinates are fixed as well. -/
def FixedChildren {Atom Var F} (q : Query Atom Var) (role : Var → Role F) : Prop :=
  ∀ a label, role (q.key a) = .fixed label →
    ∀ v, v ∈ q.columns a → ∃ label', role v = .fixed label'

/-- All members of a packing survive in one repair, including all their extra atom facts. -/
theorem liftDisjoint {Atom Var P A B C F} {q : Query Atom Var} {role : Var → Role F}
    {g : Graph A B C} (fixedKeys : FixedChildren q role) (rows : P → Triple A B C)
    (triangles : ∀ i, Triangle g (rows i)) (disjoint : Disjoint rows) :
    ∃ J : Repair (projectedDB q role g), ∀ i, Witness q J.keeps (assignment role (rows i)) := by
  apply (simultaneousWitnesses _ (fun i => triangleWitness (q := q) (role := role) (triangles i))).mpr
  intro i j a same
  have sameRow (h : i = j) :
      (q.columns a).map (assignment role (rows i)) =
      (q.columns a).map (assignment role (rows j)) := by cases h; rfl
  cases hk : role (q.key a) with
  | left =>
    apply sameRow
    apply disjoint.left
    exact Value.left.inj (by simpa only [assignment, hk, atRole] using same)
  | middle =>
    apply sameRow
    apply disjoint.middle
    exact Value.middle.inj (by simpa only [assignment, hk, atRole] using same)
  | right =>
    apply sameRow
    apply disjoint.right
    exact Value.right.inj (by simpa only [assignment, hk, atRole] using same)
  | token =>
    apply sameRow
    apply disjoint.left
    exact (Value.token.inj (by simpa only [assignment, hk, atRole] using same)).1
  | fixed label =>
    apply List.map_congr_left
    intro v hv
    obtain ⟨label', h⟩ := fixedKeys a label hk v hv
    simp only [assignment, h, atRole]

/-- The three anchor variables lie in the source component and reach every variable
in the component modeled by the query. -/
structure AnchorReach {Atom Var F} {q : Query Atom Var} {role : Var → Role F}
    (geo : Geometry q role) : Prop where
  left : ∀ v, Reaches q geo.leftRoot v
  middle : ∀ v, Reaches q geo.middleRoot v
  right : ∀ v, Reaches q geo.rightRoot v

/-- The repair optimum and tripartite vertex-disjoint triangle packing have the same
attainable thresholds. This statement quantifies over all families, hence all finite sizes. -/
theorem reduction {Atom Var P A B C F} {q : Query Atom Var} {role : Var → Role F}
    (g : Graph A B C) (geo : Geometry q role) (roots : AnchorReach geo)
    (fixedKeys : FixedChildren q role) :
    (∃ (J : Repair (projectedDB q role g)) (rows : P → Var → Value A B C F),
      (∀ i, Witness q J.keeps (rows i)) ∧ ∀ i j, rows i = rows j → i = j) ↔
    ∃ triangles : P → Triple A B C, (∀ i, Triangle g (triangles i)) ∧ Disjoint triangles := by
  constructor
  · rintro ⟨J, rows, live, unique⟩
    have decoded (i : P) : ∃ t, Triangle g t ∧ rows i = assignment role t := by
      apply (witnessIffTriangle geo (rows i)).mp
      exact fun a => J.sound a _ _ (live i a)
    let ts (i : P) := Classical.choose (decoded i)
    have triangle (i : P) := (Classical.choose_spec (decoded i)).1
    have atKey (i : P) (v : Var) : rows i v = assignment role (ts i) v :=
      congrFun (Classical.choose_spec (decoded i)).2 v
    have injectAt (root : Var) (reach : ∀ v, Reaches q root v) (i j : P)
        (same : rows i root = rows j root) : i = j :=
      unique i j (witnessDeterminedAtSource J (live i) (live j) root reach same)
    refine ⟨ts, triangle, ?_⟩
    constructor
    · intro i j h
      apply injectAt geo.leftRoot roots.left
      rw [atKey i, atKey j]
      simp only [assignment, geo.leftKind, atRole, h]
    · intro i j h
      apply injectAt geo.middleRoot roots.middle
      rw [atKey i, atKey j]
      simp only [assignment, geo.middleKind, atRole, h]
    · intro i j h
      apply injectAt geo.rightRoot roots.right
      rw [atKey i, atKey j]
      simp only [assignment, geo.rightKind, atRole, h]
  · rintro ⟨ts, triangles, disjoint⟩
    obtain ⟨J, keep⟩ := liftDisjoint fixedKeys ts triangles disjoint
    refine ⟨J, fun i => assignment role (ts i), keep, ?_⟩
    intro i j eq
    apply disjoint.left
    have hk := congrFun eq geo.leftRoot
    exact Value.left.inj (by simpa only [assignment, geo.leftKind, atRole] using hk)


/-! ## Four-root schema of article Figure 2 -/

namespace FigureTwo

inductive Var where
  | x | y | y' | z | u | v | w
  deriving DecidableEq

inductive Atom where
  | xy | yx | yy' | y'y | y'z | zy' | p | q | r | s
  deriving DecidableEq

/-- Six reciprocal binary path atoms and the four child-sharing atoms in Figure 2.
The key is represented separately from the list of remaining arguments. -/
def query : Query Atom Var where
  key
    | .xy | .p => .x
    | .yx | .yy' | .q => .y
    | .y'y | .y'z | .r => .y'
    | .zy' | .s => .z
  columns
    | .xy | .y'y => [.y]
    | .yx => [.x]
    | .yy' | .zy' => [.y']
    | .y'z => [.z]
    | .p => [.u]
    | .q => [.u, .v]
    | .r => [.v, .w]
    | .s => [.w]

def role : Var → Role Unit
  | .x => .left
  | .y | .y' => .middle
  | .z => .right
  | .u | .v | .w => .token

private theorem single {first last : Var} (a : Atom) (iv : Occurs query a first)
    (iw : Occurs query a last) (eq : role first = role last) : SameRolePath query role first last :=
  .step (.refl _) a iv iw eq

private theorem midPath : SameRolePath query role .y .y' :=
  single .yy' (Or.inl rfl) (by simp [Occurs, query]) rfl

private theorem uv : SameRolePath query role .u .v :=
  single .q (by simp [Occurs, query]) (by simp [Occurs, query]) rfl

private theorem uw : SameRolePath query role .u .w :=
  .step uv .r (by simp [Occurs, query]) (by simp [Occurs, query]) rfl

def geometry : Geometry query role where
  leftRoot := .x
  middleRoot := .y
  rightRoot := .z
  leftKind := rfl
  middleKind := rfl
  rightKind := rfl
  covered := by
    intro pos
    cases pos with
    | x => exact ⟨.xy, Or.inl rfl⟩
    | y => exact ⟨.yx, Or.inl rfl⟩
    | y' => exact ⟨.y'y, Or.inl rfl⟩
    | z => exact ⟨.zy', Or.inl rfl⟩
    | u => exact ⟨.p, by simp [Occurs, query]⟩
    | v => exact ⟨.q, by simp [Occurs, query]⟩
    | w => exact ⟨.s, by simp [Occurs, query]⟩
  leftConnected := by
    intro pos h
    cases pos <;> first | exact .refl _ | simp [role] at h
  middleConnected := by
    intro pos h
    cases pos <;> first | exact .refl _ | exact midPath | simp [role] at h
  rightConnected := by
    intro pos h
    cases pos <;> first | exact .refl _ | simp [role] at h
  ab := ⟨.xy, .x, .y, Or.inl rfl, by simp [Occurs, query], rfl, rfl⟩
  bc := ⟨.y'z, .y', .z, Or.inl rfl, by simp [Occurs, query], rfl, rfl⟩
  closing := .relayed .u rfl (by
    intro pos h
    cases pos <;> first | exact .refl _ | exact uv | exact uw | simp [role] at h)
    ⟨.p, .x, .u, Or.inl rfl, by simp [Occurs, query], rfl, rfl⟩
    ⟨.s, .z, .w, Or.inl rfl, by simp [Occurs, query], rfl, rfl⟩

private theorem trans {start mid finish : Var} (xy : Reaches query start mid) (yz : Reaches query mid finish) :
    Reaches query start finish := by
  induction yz with
  | refl => exact xy
  | step _ a hk col ih => exact .step ih a hk col

private theorem allFromX (pos : Var) : Reaches query .x pos := by
  have xy : Reaches query .x .y := .step (.refl _) .xy rfl (by simp [query])
  have xy' : Reaches query .x .y' := .step xy .yy' rfl (by simp [query])
  cases pos with
  | x => exact .refl _
  | y => exact xy
  | y' => exact xy'
  | z => exact .step xy' .y'z rfl (by simp [query])
  | u => exact .step (.refl _) .p rfl (by simp [query])
  | v => exact .step xy .q rfl (by simp [query])
  | w => exact .step xy' .r rfl (by simp [query])

private theorem roots : AnchorReach geometry := by
  have yx : Reaches query .y .x := .step (.refl _) .yx rfl (by simp [query])
  have zy' : Reaches query .z .y' := .step (.refl _) .zy' rfl (by simp [query])
  have zy : Reaches query .z .y := .step zy' .y'y rfl (by simp [query])
  exact ⟨allFromX, fun pos => trans yx (allFromX pos),
    fun pos => trans (trans zy yx) (allFromX pos)⟩

private theorem fixedKeys : FixedChildren query role := by
  intro a d h
  cases a <;> simp [query, role] at h

/-- Complete instantiation of the arbitrary-query reduction on Figure 2.
Both the schema conditions and the source reachability proofs are discharged here. -/
theorem projectedReduction {A B C P} (g : Graph A B C) :
    (∃ (J : Repair (projectedDB query role g)) (rows : P → Var → Value A B C Unit),
      (∀ i, Witness query J.keeps (rows i)) ∧ ∀ i j, rows i = rows j → i = j) ↔
    ∃ ts : P → Triple A B C, (∀ i, Triangle g (ts i)) ∧ Disjoint ts :=
  reduction g geometry roots fixedKeys


/-- The companion's edge-by-edge instance. In the middle child atoms every middle
vertex is paired with every closing edge, including pairs appearing in no triangle. -/
def edgeDB {A B C} (g : Graph A B C) : Database Atom (Value A B C Unit) :=
  fun atom key cols => match atom with
    | .xy => ∃ a b, key = .left a ∧ cols = [.middle b] ∧ g.ab a b
    | .yx => ∃ a b, key = .middle b ∧ cols = [.left a] ∧ g.ab a b
    | .yy' | .y'y => ∃ b, key = .middle b ∧ cols = [.middle b]
    | .y'z => ∃ b c, key = .middle b ∧ cols = [.right c] ∧ g.bc b c
    | .zy' => ∃ b c, key = .right c ∧ cols = [.middle b] ∧ g.bc b c
    | .p => ∃ a c, key = .left a ∧ cols = [.token a c] ∧ g.ac a c
    | .q | .r => ∃ b a c, key = .middle b ∧ cols = [.token a c, .token a c] ∧ g.ac a c
    | .s => ∃ a c, key = .right c ∧ cols = [.token a c] ∧ g.ac a c

private theorem edgeWitness {A B C} {g : Graph A B C} {t : Triple A B C} (ht : Triangle g t) :
    Witness query (edgeDB g) (assignment role t) := by
  intro atom
  cases atom with
  | xy | yx => exact ⟨t.left, t.middle, rfl, rfl, ht.1⟩
  | yy' | y'y => exact ⟨t.middle, rfl, rfl⟩
  | y'z | zy' => exact ⟨t.middle, t.right, rfl, rfl, ht.2.1⟩
  | p | s => exact ⟨t.left, t.right, rfl, rfl, ht.2.2⟩
  | q | r => exact ⟨t.middle, t.left, t.right, rfl, rfl, ht.2.2⟩

private theorem equalCoordinates {Val} {first last token : Val}
    (h : [first,last] = [token,token]) : first = last :=
  (List.cons.inj h).1.trans (List.cons.inj (List.cons.inj h).2).1.symm

/-- The extra middle facts in the companion permit exactly the same assignments as
the projection-only data of §4, for arbitrary tripartite graphs. -/
theorem edgeWitnessIffTriangle {A B C} (g : Graph A B C) (f : Var → Value A B C Unit) :
    Witness query (edgeDB g) f ↔ ∃ t, Triangle g t ∧ f = assignment role t := by
  constructor
  · intro hf
    obtain ⟨a, b, hx, hys, hab⟩ := hf .xy
    have hy : f .y = .middle b := (List.cons.inj hys).1
    obtain ⟨mid, ky, hy's⟩ := hf .yy'
    have sameMid : mid = b := Value.middle.inj (ky.symm.trans hy)
    have hy' : f .y' = .middle b := sameMid ▸ (List.cons.inj hy's).1
    obtain ⟨mid', c, ky', hzs, hbc⟩ := hf .y'z
    have sameBoundary : mid' = b := Value.middle.inj (ky'.symm.trans hy')
    have hz : f .z = .right c := (List.cons.inj hzs).1
    obtain ⟨ap, cp, kx, hus, hac⟩ := hf .p
    have ha : ap = a := Value.left.inj (kx.symm.trans hx)
    have hu : f .u = .token ap cp := (List.cons.inj hus).1
    obtain ⟨_, _, _, _, hquv, _⟩ := hf .q
    obtain ⟨_, _, _, _, hrvw, _⟩ := hf .r
    have huv : f .u = f .v := equalCoordinates hquv
    have hvw : f .v = f .w := equalCoordinates hrvw
    obtain ⟨as', cs, kz, hws, _⟩ := hf .s
    have hc : cs = c := Value.right.inj (kz.symm.trans hz)
    have shared : (Value.token ap cp : Value A B C Unit) = .token as' cs :=
      hu.symm.trans (huv.trans (hvw.trans (List.cons.inj hws).1))
    have sameRight := (Value.token.inj shared).2.trans hc
    have edge : f .u = .token a c := ha ▸ sameRight ▸ hu
    refine ⟨⟨a,b,c⟩, ⟨hab, sameBoundary ▸ hbc, ha ▸ sameRight ▸ hac⟩, ?_⟩
    funext pos
    cases pos with
    | x => exact hx
    | y => exact hy
    | y' => exact hy'
    | z => exact hz
    | u => exact edge
    | v => exact huv.symm.trans edge
    | w => exact hvw.symm.trans (huv.symm.trans edge)
  · rintro ⟨t, ht, rfl⟩
    exact edgeWitness ht

private theorem transportRepair {At V Val P} {q : Query At V} {I K : Database At Val}
    {rows : P → V → Val} (h : ∀ f, Witness q I f → Witness q K f)
    (J : Repair I) (live : ∀ i, Witness q J.keeps (rows i)) :
    ∃ J' : Repair K, ∀ i, Witness q J'.keeps (rows i) := by
  have valid (i : P) : Witness q I (rows i) := fun a => J.sound a _ _ (live i a)
  apply (simultaneousWitnesses rows (fun i => h _ (valid i))).mpr
  exact (simultaneousWitnesses rows valid).mp ⟨J, live⟩

/-- The companion's edge-by-edge Figure 2 tables have the same optimum as the graph. -/
theorem edgeReduction {A B C P} (g : Graph A B C) :
    (∃ (J : Repair (edgeDB g)) (rows : P → Var → Value A B C Unit),
      (∀ i, Witness query J.keeps (rows i)) ∧ ∀ i j, rows i = rows j → i = j) ↔
    ∃ ts : P → Triple A B C, (∀ i, Triangle g (ts i)) ∧ Disjoint ts := by
  have same (f : Var → Value A B C Unit) :
      Witness query (edgeDB g) f ↔ Witness query (projectedDB query role g) f :=
    (edgeWitnessIffTriangle g f).trans (witnessIffTriangle geometry f).symm
  refine Iff.trans ?_ (projectedReduction g)
  constructor
  · rintro ⟨J, rs, live, unique⟩
    obtain ⟨J', live'⟩ := transportRepair (fun f => (same f).mp) J live
    exact ⟨J', rs, live', unique⟩
  · rintro ⟨J, rs, live, unique⟩
    obtain ⟨J', live'⟩ := transportRepair (fun f => (same f).mpr) J live
    exact ⟨J', rs, live', unique⟩

/-- In the printed instance `false` is shore vertex 1 and `true` is shore vertex 2. -/
def printedGraph : Graph Bool Bool Bool where
  ab := fun a b => a = false ∨ b = true
  bc := fun b c => b = true ∨ c = false
  ac := fun a c => a = c

/-- On the companion's displayed data two witnesses coexist and three never coexist. -/
theorem printedOptimum :
    (∃ (J : Repair (edgeDB printedGraph)) (rows : Bool → Var → Value Bool Bool Bool Unit),
      (∀ i, Witness query J.keeps (rows i)) ∧ ∀ i j, rows i = rows j → i = j) ∧
    ¬ (∃ (J : Repair (edgeDB printedGraph)) (rows : Fin 3 → Var → Value Bool Bool Bool Unit),
      (∀ i, Witness query J.keeps (rows i)) ∧ ∀ i j, rows i = rows j → i = j) := by
  constructor
  · apply (edgeReduction printedGraph).mpr
    refine ⟨fun i => ⟨i,i,i⟩, ?_, ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩⟩
    intro i
    cases i <;> simp [Triangle, printedGraph]
  · intro three
    obtain ⟨ts, _, packed⟩ := (edgeReduction printedGraph).mp three
    have h01 : (ts 0).left ≠ (ts 1).left := fun eq => by
      have := packed.left 0 1 eq
      omega
    have h02 : (ts 0).left ≠ (ts 2).left := fun eq => by
      have := packed.left 0 2 eq
      omega
    have h12 : (ts 1).left ≠ (ts 2).left := fun eq => by
      have := packed.left 1 2 eq
      omega
    cases h₀ : (ts 0).left <;> cases h₁ : (ts 1).left <;>
      cases h₂ : (ts 2).left <;> simp_all

end FigureTwo

end JoinBounds.Nonlocal
