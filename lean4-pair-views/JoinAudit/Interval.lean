import JoinAudit.Model

/-! Interpolation for the joint schema. The proof inserts the finitely many
rows used by a target packing. It does not enumerate possible tables. -/
namespace JoinAudit

variable {X Z Y : Type} {G : X → Z → Prop}

def insertRow (row : Edge G × Y) (W : Table G Y) : Table G Y :=
  fun e y => W e y ∨ (e = row.1 ∧ y = row.2)

/-- Adding one triple improves a packing number by at most one. -/
theorem packing_before_insert {n : Nat} {row : Edge G × Y} {W : Table G Y}
    (big : HasPacking (insertRow row W) (n+1)) : HasPacking W n := by
  classical
  obtain ⟨p⟩ := big
  have remove (removed : Fin (n+1))
      (h : ∀ j, j ≠ removed → W (p.edge j) (p.label j)) : HasPacking W n := by
    refine ⟨⟨fun i => p.edge (skipIndex removed i), fun i => p.label (skipIndex removed i),
      fun i => h _ (skipIndex_ne removed i), ?_⟩⟩
    intro i j hij
    exact p.disjoint _ _ (fun eq => hij (skipIndex_inj _ _ _ eq))
  by_cases bad : ∃ i, ¬W (p.edge i) (p.label i)
  · obtain ⟨i, missing⟩ := bad
    have newi := (p.present i).resolve_left missing
    apply remove i
    intro j hji
    rcases p.present j with old | newj
    · exact old
    · exact ((p.disjoint j i hji).2 (newj.2.trans newi.2.symm)).elim
  · exact remove ⟨0, by omega⟩ (fun j _ => Classical.byContradiction (fun h => bad ⟨j,h⟩))

def addRows (W : Table G Y) : List (Edge G × Y) → Table G Y
  | [] => W
  | row :: rest => addRows (insertRow row W) rest

private theorem survives {W : Table G Y} {e : Edge G} {y : Y} (h : W e y)
    (rows : List (Edge G × Y)) : addRows W rows e y := by
  induction rows generalizing W with
  | nil => exact h
  | cons row rest ih => exact ih (W := insertRow row W) (.inl h)

private theorem added {rows : List (Edge G × Y)} {e : Edge G} {y : Y}
    (h : (e,y) ∈ rows) (W : Table G Y) : addRows W rows e y := by
  induction rows generalizing W with
  | nil => simp at h
  | cons head tail ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst head
      exact survives (W := insertRow (e,y) W) (.inr ⟨rfl,rfl⟩) tail
    · exact ih mem (insertRow head W)

private theorem first_hit {n : Nat} (rows : List (Edge G × Y)) (W : Table G Y)
    (c : Compatible W) (small : ¬HasPacking W (n+1)) (final : HasPacking (addRows W rows) n) :
    ∃ V : Table G Y, Compatible V ∧ HasPacking V n ∧ ¬HasPacking V (n+1) := by
  classical
  induction rows generalizing W with
  | nil => exact ⟨W,c,final,small⟩
  | cons row tail ih =>
    by_cases hit : HasPacking W n
    · exact ⟨W,c,hit,small⟩
    · apply ih (insertRow row W) (compatible_mono (fun _ _ h => Or.inl h) c) _ final
      exact fun big => hit (packing_before_insert big)

/-- A size n matching of outer edges and n distinct active labels are the
upper-end conditions. Any earlier compatible table of maximum at most n
suffices to attain exactly n. These hypotheses describe the entire interval. -/
theorem joint_interval {n : Nat} {W : Table G Y} (c : Compatible W)
    (small : ¬HasPacking W (n+1)) (edge : Fin n → Edge G) (label : Fin n → Y)
    (matching : ∀ i j, i ≠ j → Apart (edge i) (edge j))
    (distinctLabels : ∀ i j, i ≠ j → label i ≠ label j) :
    ∃ V : Table G Y, Compatible V ∧ HasPacking V n ∧ ¬HasPacking V (n+1) := by
  let rows := List.ofFn (fun i : Fin n => (edge i, label i))
  apply first_hit rows W c small
  refine ⟨⟨edge, label, ?_, fun i j h => ⟨matching i j h, distinctLabels i j h⟩⟩⟩
  intro i
  exact added (rows := rows) (List.mem_ofFn.mpr ⟨i,rfl⟩) W

theorem projects_to_matching {W : Table G Y} {n : Nat} (h : HasPacking W n) :
    (∃ edge : Fin n → Edge G, ∀ i j, i ≠ j → Apart (edge i) (edge j)) ∧
    (∃ label : Fin n → Y, ∀ i j, i ≠ j → label i ≠ label j) := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.edge, fun i j h => (p.disjoint i j h).1⟩,
    ⟨p.label, fun i j h => (p.disjoint i j h).2⟩⟩

end JoinAudit
