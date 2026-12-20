import JoinAudit.Model

/-! Exact sharp lower endpoint for arbitrary joint tables. Reachability is
in the graph on released edges whose adjacency means disjoint endpoints. -/
namespace JoinAudit

variable {X Z Y : Type} {G : X → Z → Prop}

inductive Reach (start : Edge G) : Edge G → Prop where
  | refl : Reach start start
  | step {u v} : Reach start u → Apart u v → Reach start v

theorem reach_trans {a b c : Edge G} (h : Reach a b) (k : Reach b c) : Reach a c := by
  induction k with
  | refl => exact h
  | step _ adj ih => exact .step ih adj

theorem reach_symm {a b : Edge G} (h : Reach a b) : Reach b a := by
  induction h with
  | refl => exact .refl
  | step _ adj ih => exact reach_trans (.step .refl (apart_symm adj)) ih

def Isolated (e : Edge G) : Prop := ∀ f, ¬Apart e f

/-- Picking a representative per label in pairwise distinct components
says exactly that there are at least as many components as active labels. -/
def SeparatedReps (G : X → Z → Prop) (Y : Type) : Prop :=
  ∃ r : Y → Edge G, ∀ a b, Reach (r a) (r b) → a = b

def OneCondition (G : X → Z → Prop) (Y : Type) : Prop :=
  (∃ e : Edge G, Isolated e) ∨ SeparatedReps G Y

def concentrated (e₀ : Edge G) (y₀ : Y) : Table G Y :=
  fun e y => y = y₀ ∨ e = e₀

theorem concentrated_compatible (e₀ : Edge G) (y₀ : Y) :
    Compatible (concentrated e₀ y₀) :=
  ⟨fun _ => ⟨y₀, Or.inl rfl⟩, fun _ => ⟨e₀, Or.inr rfl⟩⟩

theorem concentrated_no_three (e₀ : Edge G) (y₀ : Y) :
    ¬HasPacking (concentrated e₀ y₀) 3 := by
  rintro ⟨p⟩
  have clash (i j : Fin 3) (ij : i ≠ j) :
      (p.label i = y₀ → p.label j = y₀ → False) ∧
      (p.edge i = e₀ → p.edge j = e₀ → False) := by
    have d := p.disjoint i j ij
    exact ⟨fun hi hj => d.2 (hi.trans hj.symm), fun hi hj =>
      d.1.1 (congrArg (fun e : Edge G => e.val.1) (hi.trans hj.symm))⟩
  have h01 := clash 0 1 (by decide)
  have h12 := clash 1 2 (by decide)
  have h02 := clash 0 2 (by decide)
  rcases p.present 0 with a | a
  · rcases p.present 1 with b | b
    · exact h01.1 a b
    · rcases p.present 2 with c | c
      · exact h02.1 a c
      · exact h12.2 b c
  · rcases p.present 1 with b | b
    · rcases p.present 2 with c | c
      · exact h12.1 b c
      · exact h02.2 a c
    · exact h01.2 a b

theorem isolated_no_two {e₀ : Edge G} (y₀ : Y) (iso : Isolated e₀) :
    ¬HasPacking (concentrated e₀ y₀) 2 := by
  apply (no_two_iff _).mpr
  intro e f a b ha hb apart
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact ha.trans hb.symm
    · exact (iso e (apart_symm apart)).elim
  · exact (iso f apart).elim

/-- With no isolated edge, a table with maximum one assigns a unique label
to every edge. Any adjacent edges must carry that same label. -/
theorem reps_of_no_two {W : Table G Y} (c : Compatible W) (one : ¬HasPacking W 2)
    (noIso : ¬∃ e : Edge G, Isolated e) : SeparatedReps G Y := by
  classical
  have near (e : Edge G) : ∃ f, Apart e f := by
    apply Classical.byContradiction
    intro h
    exact noIso ⟨e, fun f adj => h ⟨f,adj⟩⟩
  have same := (no_two_iff W).mp one
  let colour (e : Edge G) := Classical.choose (c.edges e)
  have present (e : Edge G) : W e (colour e) := Classical.choose_spec (c.edges e)
  have unique (e : Edge G) (a : Y) (ha : W e a) : a = colour e := by
    obtain ⟨f, adj⟩ := near e
    exact (same e f a (colour f) ha (present f) adj).trans
      (same e f (colour e) (colour f) (present e) (present f) adj).symm
  have constant {e f : Edge G} (h : Reach e f) : colour e = colour f := by
    induction h with
    | refl => rfl
    | step _ adj ih => exact ih.trans (same _ _ _ _ (present _) (present _) adj)
  let rep (a : Y) := Classical.choose (c.labels a)
  have atRep (a : Y) : a = colour (rep a) :=
    unique _ _ (Classical.choose_spec (c.labels a))
  exact ⟨rep, fun a b h => (atRep a).trans ((constant h).trans (atRep b).symm)⟩

/-- Unrepresented components use the default label. -/
noncomputable def componentColour (rep : Y → Edge G) (base : Y) (e : Edge G) : Y := by
  classical
  exact if h : ∃ a, Reach (rep a) e then Classical.choose h else base

theorem componentColour_of_reach {rep : Y → Edge G} (base : Y)
    (sep : ∀ a b, Reach (rep a) (rep b) → a = b)
    {a : Y} {e : Edge G} (h : Reach (rep a) e) :
    componentColour rep base e = a := by
  classical
  have found : ∃ b, Reach (rep b) e := ⟨a,h⟩
  simp only [componentColour, dite_eq_left found]
  exact sep _ _ (reach_trans (Classical.choose_spec found) (reach_symm h))

theorem table_of_reps (base : Y) (reps : SeparatedReps G Y) :
    ∃ W : Table G Y, Compatible W ∧ ¬HasPacking W 2 := by
  classical
  obtain ⟨rep, sep⟩ := reps
  let col := componentColour rep base
  have along {e f : Edge G} (h : Apart e f) : col e = col f := by
    by_cases hit : ∃ a, Reach (rep a) e
    · obtain ⟨a, ha⟩ := hit
      exact (componentColour_of_reach base sep ha).trans
        (componentColour_of_reach base sep (.step ha h)).symm
    · have miss : ¬∃ a, Reach (rep a) f := by
        rintro ⟨a, ha⟩
        exact hit ⟨a, .step ha (apart_symm h)⟩
      simp [col, componentColour, hit, miss]
  refine ⟨fun e y => col e = y, ⟨fun e => ⟨col e, rfl⟩, ?_⟩, ?_⟩
  · intro a
    exact ⟨rep a, componentColour_of_reach base sep .refl⟩
  · apply (no_two_iff _).mpr
    intro e f a b ha hb adj
    exact ha.symm.trans ((along adj).trans hb)

theorem one_table_iff (y₀ : Y) :
    (∃ W : Table G Y, Compatible W ∧ ¬HasPacking W 2) ↔ OneCondition G Y := by
  classical
  constructor
  · rintro ⟨W,c,h⟩
    by_cases iso : ∃ e : Edge G, Isolated e
    · exact .inl iso
    · exact .inr (reps_of_no_two c h iso)
  · rintro (⟨e,iso⟩ | reps)
    · exact ⟨_, concentrated_compatible e y₀, isolated_no_two y₀ iso⟩
    · exact table_of_reps y₀ reps

/-- The one-versus-two formula of Theorem 6.2, with both attainable
extremal tables and lower bounds quantified over every compatible table. -/
theorem joint_sharp_guarantee (e₀ : Edge G) (y₀ : Y) :
    (Sharp G Y 1 ↔ OneCondition G Y) ∧ (Sharp G Y 2 ↔ ¬OneCondition G Y) := by
  classical
  have one := one_table_iff (G := G) y₀
  constructor
  · constructor
    · intro h
      exact one.mp h.2
    · intro cond
      refine ⟨?_, one.mpr cond⟩
      intro W c
      obtain ⟨y, hy⟩ := c.edges e₀
      exact has_one hy
  · constructor
    · intro h cond
      obtain ⟨W,c,small⟩ := one.mpr cond
      exact small (h.1 W c)
    · intro h
      refine ⟨?_, _, concentrated_compatible e₀ y₀, concentrated_no_three e₀ y₀⟩
      intro W c
      apply Classical.byContradiction
      intro small
      exact h (one.mp ⟨W,c,small⟩)

end JoinAudit
