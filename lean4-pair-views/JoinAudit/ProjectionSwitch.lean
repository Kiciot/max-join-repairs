import Std

/-!
# The ten-row projection switch

Tables are arbitrary predicates on the full product of three role types. Public
supports are existential projections of the ten listed rows. Table size and
pair frequencies are unrestricted.

The last section proves a composition rule for disjoint X/Y roles and shared Z
values. In the construction each of the two distinct pivots occurs in exactly
one row of the ring's neutral slot. Clause occurrences use other slots. All
switch X/Y values and the four gamma/delta values are fresh. The proof covers
the local tables, pair widths and the projection interface to an external table.
-/

namespace JoinAudit.ProjectionSwitch

abbrev Triple (A B C : Type) := A × B × C
abbrev Table (A B C : Type) := Triple A B C → Prop

def xy {A B C : Type} (T : Table A B C) (x : A) (y : B) : Prop :=
  ∃ z, T (x, y, z)

def xz {A B C : Type} (T : Table A B C) (x : A) (z : C) : Prop :=
  ∃ y, T (x, y, z)

def yz {A B C : Type} (T : Table A B C) (y : B) (z : C) : Prop :=
  ∃ x, T (x, y, z)

def naturalJoin {A B C : Type} (T : Table A B C) : Table A B C :=
  fun r => xy T r.1 r.2.1 ∧ xz T r.1 r.2.2 ∧ yz T r.2.1 r.2.2

def sameSupports {A B C : Type} (T U : Table A B C) : Prop :=
  (∀ x y, xy T x y ↔ xy U x y) ∧
  (∀ x z, xz T x z ↔ xz U x z) ∧
  (∀ y z, yz T y z ↔ yz U y z)

inductive X where
  | s
  | g (b : Bool)
  | u (b : Bool)
  deriving DecidableEq, Repr

inductive Y where
  | d
  | h (b : Bool)
  | e (b : Bool)
  deriving DecidableEq, Repr

inductive Z where
  | pivot (b : Bool)
  | gamma (b : Bool)
  | delta (b : Bool)
  deriving DecidableEq, Repr

abbrev Row := Triple X Y Z
abbrev LocalTable := Table X Y Z

def center (b : Bool) : Row := (.s, .d, .pivot b)
def leftBackup (b : Bool) : Row := (.s, .h b, .pivot b)
def rightBackup (b : Bool) : Row := (.u b, .d, .pivot b)
def guardRow (b : Bool) : Row := (.g b, .h b, .gamma b)
def escapeRow (b : Bool) : Row := (.u b, .e b, .delta b)

def fixedRows : List Row :=
  [leftBackup false, rightBackup false, guardRow false, escapeRow false,
   leftBackup true,  rightBackup true,  guardRow true,  escapeRow true]

def rows : List Row := center false :: center true :: fixedRows

abbrev inRows (rs : List Row) : LocalTable := fun r => r ∈ rs
abbrev listed : LocalTable := inRows rows
abbrev fixed : LocalTable := inRows fixedRows
abbrev compatible (T : LocalTable) := sameSupports T listed

theorem ten_distinct_rows : rows.length = 10 ∧ rows.Nodup := by decide

-- Complete, duplicate-free coordinate lists for the finite kernel computations.
def xs : List X := [.s, .g false, .g true, .u false, .u true]
def ys : List Y := [.d, .h false, .h true, .e false, .e true]
def zs : List Z := [.pivot false, .pivot true, .gamma false, .gamma true,
                    .delta false, .delta true]

private theorem allX (x : X) : x ∈ xs := by
  cases x with
  | s => decide
  | g b | u b => cases b <;> decide

private theorem allY (y : Y) : y ∈ ys := by
  cases y with
  | d => decide
  | h b | e b => cases b <;> decide

private theorem allZ (z : Z) : z ∈ zs := by
  cases z with
  | pivot b | gamma b | delta b => cases b <;> decide

theorem coordinate_lists_nodup : xs.Nodup ∧ ys.Nodup ∧ zs.Nodup := by decide

private def decAll {A : Type} (values : List A) (complete : ∀ a, a ∈ values)
    (p : A → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a ∈ values, p a)
    ⟨fun h a => h a (complete a), fun h a _ => h a⟩

private def decEx {A : Type} (values : List A) (complete : ∀ a, a ∈ values)
    (p : A → Prop) [DecidablePred p] : Decidable (∃ a, p a) :=
  decidable_of_iff (∃ a ∈ values, p a)
    ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, complete a, ha⟩⟩

private instance (p : X → Prop) [DecidablePred p] : Decidable (∀ a, p a) := decAll xs allX p
private instance (p : Y → Prop) [DecidablePred p] : Decidable (∀ a, p a) := decAll ys allY p
private instance (p : Z → Prop) [DecidablePred p] : Decidable (∀ a, p a) := decAll zs allZ p
private instance (p : X → Prop) [DecidablePred p] : Decidable (∃ a, p a) := decEx xs allX p
private instance (p : Y → Prop) [DecidablePred p] : Decidable (∃ a, p a) := decEx ys allY p
private instance (p : Z → Prop) [DecidablePred p] : Decidable (∃ a, p a) := decEx zs allZ p

private theorem joinAtCoordinates :
    ∀ (x : X) (y : Y) (z : Z), naturalJoin listed (x, y, z) ↔ listed (x, y, z) := by
  unfold naturalJoin xy xz yz
  decide

/-- The existential projections, joined over the full product, give exactly the ten rows. -/
theorem naturalJoin_eq_listed (r : Row) : naturalJoin listed r ↔ listed r := by
  obtain ⟨x, y, z⟩ := r
  exact joinAtCoordinates x y z

private theorem fixedUniqueXY :
    ∀ (x : X) (y : Y) (z : Z), fixed (x, y, z) →
      listed (x, y, z) ∧ ∀ z', listed (x, y, z') → z' = z := by decide

private theorem centerFiber :
    ∀ z, listed (.s, .d, z) ↔ ∃ b, z = .pivot b := by decide

theorem subset_listed {T : LocalTable} (h : compatible T) (r : Row) (hr : T r) :
    listed r := by
  obtain ⟨x, y, z⟩ := r
  apply (naturalJoin_eq_listed (x, y, z)).mp
  exact ⟨(h.1 x y).mp ⟨z, hr⟩, (h.2.1 x z).mp ⟨y, hr⟩, (h.2.2 y z).mp ⟨x, hr⟩⟩

theorem contains_fixed {T : LocalTable} (h : compatible T) (r : Row) (hr : fixed r) :
    T r := by
  obtain ⟨x, y, z⟩ := r
  obtain ⟨member, unique⟩ := fixedUniqueXY x y z hr
  obtain ⟨z', h'⟩ := (h.1 x y).mpr ⟨z, member⟩
  have eq := unique z' (subset_listed h (x, y, z') h')
  simpa [eq] using h'

theorem contains_center {T : LocalTable} (h : compatible T) : ∃ b, T (center b) := by
  have member : listed (center false) := by decide
  obtain ⟨z, h'⟩ := (h.1 .s .d).mpr ⟨.pivot false, member⟩
  obtain ⟨b, rfl⟩ := (centerFiber z).mp (subset_listed h (.s, .d, z) h')
  exact ⟨b, h'⟩

/-- Either single center, together with all eight fixed rows, realizes all three projections. -/
theorem single_center_compatible (b : Bool) : compatible (inRows (center b :: fixedRows)) := by
  cases b <;> unfold compatible sameSupports xy xz yz <;> decide

theorem both_centers_compatible : compatible listed :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

private theorem supports_between {A B C : Type} {T U H : Table A B C}
    (same : sameSupports U H) (lo : ∀ r, U r → T r) (hi : ∀ r, T r → H r) :
    sameSupports T H := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x z => ⟨?_, ?_⟩, fun y z => ⟨?_, ?_⟩⟩
  · exact fun ⟨z, hz⟩ => ⟨z, hi _ hz⟩
  · intro h; obtain ⟨z, hz⟩ := (same.1 x y).mpr h; exact ⟨z, lo _ hz⟩
  · exact fun ⟨y, hy⟩ => ⟨y, hi _ hy⟩
  · intro h; obtain ⟨y, hy⟩ := (same.2.1 x z).mpr h; exact ⟨y, lo _ hy⟩
  · exact fun ⟨x, hx⟩ => ⟨x, hi _ hx⟩
  · intro h; obtain ⟨x, hx⟩ := (same.2.2 y z).mpr h; exact ⟨x, lo _ hx⟩

/-- Complete characterization for an arbitrary predicate on X × Y × Z. -/
theorem compatible_iff (T : LocalTable) :
    compatible T ↔
      (∀ r, T r → listed r) ∧ (∀ r, fixed r → T r) ∧ (∃ b, T (center b)) := by
  constructor
  · intro h
    exact ⟨subset_listed h, contains_fixed h, contains_center h⟩
  · rintro ⟨hi, forced, b, hb⟩
    apply supports_between (single_center_compatible b) _ hi
    intro r hr
    rcases List.mem_cons.mp hr with h | h
    · simpa [h] using hb
    · exact forced r h

/-- The three compatible predicates on the full product, up to equality of tables. -/
theorem compatible_exactly_three (T : LocalTable) :
    compatible T ↔
      T = inRows (center false :: fixedRows) ∨
      T = inRows (center true :: fixedRows) ∨ T = listed := by
  constructor
  · intro h
    have form (r : Row) : T r ↔ (r = center false ∧ T (center false)) ∨
        (r = center true ∧ T (center true)) ∨ fixed r := by
      constructor
      · intro hr
        have mem := subset_listed h r hr
        change r ∈ center false :: center true :: fixedRows at mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact Or.inl ⟨rfl, hr⟩
        rcases List.mem_cons.mp rest with rfl | hf
        · exact Or.inr (Or.inl ⟨rfl, hr⟩)
        · exact Or.inr (Or.inr hf)
      · rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩ | hf)
        · exact hb
        · exact hb
        · exact contains_fixed h r hf
    by_cases h0 : T (center false)
    · by_cases h1 : T (center true)
      · right; right
        funext r
        apply propext
        simpa [h0, h1, listed, rows, fixed, inRows] using form r
      · left
        funext r
        apply propext
        simpa [h0, h1, fixed, inRows] using form r
    · have h1 : T (center true) := by
        obtain ⟨b, hb⟩ := contains_center h
        cases b with
        | false => exact (h0 hb).elim
        | true => exact hb
      right; left
      funext r
      apply propext
      simpa [h0, h1, fixed, inRows] using form r
  · rintro (rfl | rfl | rfl)
    · exact single_center_compatible false
    · exact single_center_compatible true
    · exact both_centers_compatible

/-- Fiber counts use the extensions in the natural join, via naturalJoin_eq_listed. -/
def xyFiber (x : X) (y : Y) := zs.filter fun z => decide (listed (x, y, z))
def xzFiber (x : X) (z : Z) := ys.filter fun y => decide (listed (x, y, z))
def yzFiber (y : Y) (z : Z) := xs.filter fun x => decide (listed (x, y, z))

theorem fiber_semantics (x : X) (y : Y) (z : Z) :
    (z ∈ xyFiber x y ↔ naturalJoin listed (x, y, z)) ∧
    (y ∈ xzFiber x z ↔ naturalJoin listed (x, y, z)) ∧
    (x ∈ yzFiber y z ↔ naturalJoin listed (x, y, z)) := by
  rw [naturalJoin_eq_listed]
  simp [xyFiber, xzFiber, yzFiber, allX, allY, allZ]

theorem max_pair_width_two :
    (∀ x y, (xyFiber x y).length ≤ 2) ∧
    (∀ x z, (xzFiber x z).length ≤ 2) ∧
    (∀ y z, (yzFiber y z).length ≤ 2) ∧
    xyFiber .s .d = [.pivot false, .pivot true] := by decide

/-! ## Disjoint left roles with common right ports -/

/-- Extend the Z domain along a map, preserving the actual triples. -/
def renameZ {A B C D : Type} (f : C → D) (T : Table A B C) : Table A B D :=
  fun r => ∃ c, f c = r.2.2 ∧ T (r.1, r.2.1, c)

theorem join_renameZ {A B C D : Type} (f : C → D)
    (inj : ∀ a b, f a = f b → a = b) (T : Table A B C) (r : Triple A B D) :
    naturalJoin (renameZ f T) r ↔ renameZ f (naturalJoin T) r := by
  obtain ⟨x, y, z⟩ := r
  constructor
  · rintro ⟨⟨_, c, _, hxy⟩, ⟨y', c₁, e₁, hxz⟩, ⟨x', c₂, e₂, hyz⟩⟩
    have eq : c₂ = c₁ := inj _ _ (e₂.trans e₁.symm)
    subst c₂
    exact ⟨c₁, e₁, ⟨c, hxy⟩, ⟨y', hxz⟩, ⟨x', hyz⟩⟩
  · rintro ⟨c, eq, ⟨z', hxy⟩, ⟨y', hxz⟩, ⟨x', hyz⟩⟩
    exact ⟨⟨f z', z', rfl, hxy⟩, ⟨y', c, eq, hxz⟩, ⟨x', c, eq, hyz⟩⟩

/-- An external table can share Z values, while both its X and Y roles are disjoint. -/
def glue {A B A' B' C : Type} (left : Table A B C) (right : Table A' B' C) :
    Table (Sum A A') (Sum B B') C
  | (.inl x, .inl y, z) => left (x, y, z)
  | (.inr x, .inr y, z) => right (x, y, z)
  | _ => False

private theorem exists_sum_iff {A B : Type} (p : Sum A B → Prop) :
    (∃ v, p v) ↔ (∃ a, p (.inl a)) ∨ (∃ b, p (.inr b)) := by
  constructor
  · rintro ⟨a | b, h⟩
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨b, h⟩
  · rintro (⟨a, h⟩ | ⟨b, h⟩)
    · exact ⟨.inl a, h⟩
    · exact ⟨.inr b, h⟩

private theorem forall_sum_iff {A B : Type} (p : Sum A B → Prop) :
    (∀ v, p v) ↔ (∀ a, p (.inl a)) ∧ (∀ b, p (.inr b)) := by
  constructor
  · exact fun h => ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨hl, hr⟩ (a | b)
    · exact hl a
    · exact hr b

/-- With both X and Y disjoint, a witness in one module cannot discharge a
positive pair in the other module, even when their Z values coincide. -/
theorem sameSupports_glue_iff {A B A' B' C : Type} (L L' : Table A B C)
    (R R' : Table A' B' C) :
    sameSupports (glue L R) (glue L' R') ↔ sameSupports L L' ∧ sameSupports R R' := by
  simp [sameSupports, xy, xz, yz, glue, forall_sum_iff, exists_sum_iff]
  constructor
  · rintro ⟨⟨xyL, xyR⟩, ⟨xzL, xzR⟩, yzL, yzR⟩
    exact ⟨⟨xyL, xzL, yzL⟩, xyR, xzR, yzR⟩
  · rintro ⟨⟨xyL, xzL, yzL⟩, xyR, xzR, yzR⟩
    exact ⟨⟨xyL, xyR⟩, ⟨xzL, xzR⟩, yzL, yzR⟩

theorem join_glue {A B A' B' C : Type} (left : Table A B C)
    (right : Table A' B' C) (r : Triple (Sum A A') (Sum B B') C) :
    naturalJoin (glue left right) r ↔ glue (naturalJoin left) (naturalJoin right) r := by
  obtain ⟨x, y, z⟩ := r
  cases x <;> cases y <;>
    simp [naturalJoin, xy, xz, yz, glue, exists_sum_iff]

/-- Specialization: putting the switch next to an arbitrary ring adds no mixed
candidate or new switch row, even in a larger common Z domain. -/
theorem switch_join_external {A B D : Type} (embed : Z → D)
    (inj : ∀ a b, embed a = embed b → a = b) (outside : Table A B D)
    (r : Triple (Sum X A) (Sum Y B) D) :
    naturalJoin (glue (renameZ embed listed) outside) r ↔
      glue (renameZ embed listed) (naturalJoin outside) r := by
  rw [join_glue]
  have eq : naturalJoin (renameZ embed listed) = renameZ embed listed := by
    funext row
    apply propext
    rw [join_renameZ embed inj]
    obtain ⟨x, y, z⟩ := row
    simp only [renameZ, naturalJoin_eq_listed]
  rw [eq]

end JoinAudit.ProjectionSwitch

