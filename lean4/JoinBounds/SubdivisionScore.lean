import JoinBounds.PairRecovery

/-!
# Exact independent-set score of the twice-subdivision

This module uses the vertices and undirected adjacency from the edge-name encoding
in article Lemma 4.2. It counts solutions on exhaustive duplicate-free finite listings.
The upper bound decodes any subdivided solution into an original solution. Processing
an original edge can delete one vertex only if neither of its two inner vertices was used.
-/

namespace JoinBounds.PairRecovery.Subdivision.Score

/-- An explicit enumeration that counts each element exactly once. -/
structure Listing (X : Type) where
  items : List X
  distinct : items.Nodup
  covers : ∀ x, x ∈ items

def BaseIndependent {V E} (ep : EdgeEnd E → V) (s : V → Bool) : Prop :=
  ∀ e, s (ep (.first e)) → s (ep (.last e)) → False

def SubIndependent {V E} (ep : EdgeEnd E → V) (s : Vertex V E → Bool) : Prop :=
  ∀ x y, s x → s y → ¬ SubdivAdjacent ep x y

def innerCount {V E} (s : Vertex V E → Bool) (e : E) : Nat :=
  (if s (.inner (.first e)) then 1 else 0) + (if s (.inner (.last e)) then 1 else 0)

def edgeSum {V E} (s : Vertex V E → Bool) : List E → Nat
  | [] => 0
  | e :: es => innerCount s e + edgeSum s es

def subSize {V E} (vs : Listing V) (es : Listing E) (s : Vertex V E → Bool) : Nat :=
  vs.items.countP (fun v => s (.original v)) + edgeSum s es.items

/-- Retain the old selection. Pick the first inner vertex if its old endpoint is free,
and the second inner vertex otherwise. -/
def extend {V E} (ep : EdgeEnd E → V) (s : V → Bool) : Vertex V E → Bool
  | .original v => s v
  | .inner (.first e) => !(s (ep (.first e)))
  | .inner (.last e) => s (ep (.first e))

private theorem armBlocked {V E} {ep : EdgeEnd E → V} {s : V → Bool}
    (hs : BaseIndependent ep s) (h : EdgeEnd E) (old : s (ep h))
    (inside : extend ep s (.inner h)) : False := by
  cases h with
  | first e => simp [extend, old] at inside
  | last e => exact hs e inside old

theorem extendIndependent {V E} {ep : EdgeEnd E → V} {s : V → Bool}
    (hs : BaseIndependent ep s) : SubIndependent ep (extend ep s) := by
  intro x y hx hy adj
  cases x with
  | original v =>
    cases y with
    | original => exact adj
    | inner k => exact armBlocked hs k (adj ▸ hx) hy
  | inner h =>
    cases y with
    | original v => exact armBlocked hs h (adj ▸ hy) hx
    | inner k =>
      obtain ⟨diff, edge⟩ := adj
      cases h with
      | first e =>
        cases k with
        | first f => exact diff (congrArg EdgeEnd.first edge)
        | last f =>
          change e = f at edge
          subst f
          change s (ep (.first e)) = true at hy
          simp [extend, hy] at hx
      | last e =>
        cases k with
        | last f => exact diff (congrArg EdgeEnd.last edge)
        | first f =>
          change e = f at edge
          subst f
          change s (ep (.first e)) = true at hx
          simp [extend, hx] at hy

theorem extendSize {V E} (ep : EdgeEnd E → V) (s : V → Bool) (vs : Listing V) (es : Listing E) :
    subSize vs es (extend ep s) = vs.items.countP s + es.items.length := by
  have one (e : E) : innerCount (extend ep s) e = 1 := by
    cases h : s (ep (.first e)) <;> simp [innerCount, extend, h]
  have sum (ls : List E) : edgeSum (extend ep s) ls = ls.length := by
    induction ls with
    | nil => rfl
    | cons e ls ih => simp [edgeSum, one, ih, Nat.add_comm]
  exact congrArg (vs.items.countP s + ·) (sum es.items)

private theorem innerBound {V E} {ep : EdgeEnd E → V} {s : Vertex V E → Bool}
    (hs : SubIndependent ep s) (e : E) : innerCount s e ≤ 1 := by
  cases h : s (.inner (.first e)) <;> cases k : s (.inner (.last e)) <;>
    simp [innerCount, h, k]
  apply hs _ _ h k
  constructor
  · intro eq; cases eq
  · rfl

private theorem noInner {V E} {ep : EdgeEnd E → V} {s : Vertex V E → Bool}
    (hs : SubIndependent ep s) (e : E)
    (first : s (.original (ep (.first e)))) (last : s (.original (ep (.last e)))) :
    innerCount s e = 0 := by
  have h₁ : ¬s (.inner (.first e)) := fun h => hs _ _ first h rfl
  have h₂ : ¬s (.inner (.last e)) := fun h => hs _ _ last h rfl
  simp [innerCount, h₁, h₂]

private def without {V} [DecidableEq V] (s : V → Bool) (v x : V) : Bool :=
  if x = v then false else s x

private theorem withoutSubset {V} [DecidableEq V] (s : V → Bool) (v x : V)
    (h : without s v x) : s x := by
  by_cases eq : x = v <;> simp_all [without]

private theorem removeAtMostOne {V} [DecidableEq V] (ls : List V) (s : V → Bool)
    (v : V) (unique : ls.Nodup) : ls.countP s ≤ ls.countP (without s v) + 1 := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    by_cases same : x = v
    · subst x
      have rest : xs.countP s = xs.countP (without s v) := by
        apply List.countP_congr
        intro y mem
        have diff : y ≠ v := fun eq => fresh (eq ▸ mem)
        simp [without, diff]
      rw [List.countP_cons, List.countP_cons, rest]
      cases s v <;> simp [without]
    · have unchanged : without s v x = s x := by simp [without, same]
      have bound := ih tail
      simp only [List.countP_cons, unchanged]
      omega

private theorem prune {V E} {ep : EdgeEnd E → V} {s : Vertex V E → Bool}
    (hs : SubIndependent ep s) (vs : Listing V) (edges : List E) :
    ∃ keep : V → Bool,
      (∀ v, keep v → s (.original v)) ∧
      (∀ e ∈ edges, keep (ep (.first e)) → keep (ep (.last e)) → False) ∧
      vs.items.countP (fun v => s (.original v)) + edgeSum s edges ≤
        vs.items.countP keep + edges.length := by
  classical
  induction edges with
  | nil => exact ⟨fun v => s (.original v), fun _ h => h, by simp, by simp [edgeSum]⟩
  | cons e es ih =>
    obtain ⟨keep, inside, safe, weight⟩ := ih
    by_cases clash : keep (ep (.first e)) ∧ keep (ep (.last e))
    · let newSet := without keep (ep (.first e))
      have subset (v : V) : newSet v → keep v := withoutSubset _ _ v
      have cost := removeAtMostOne vs.items keep (ep (.first e)) vs.distinct
      have zero := noInner hs e (inside _ clash.1) (inside _ clash.2)
      refine ⟨newSet, fun v h => inside v (subset v h), ?_, ?_⟩
      · intro f mem l r
        rcases List.mem_cons.mp mem with eq | seen
        · subst f
          simp [newSet, without] at l
        · exact safe f seen (subset _ l) (subset _ r)
      · dsimp only [newSet]
        simp only [edgeSum, zero, Nat.zero_add, List.length_cons]
        omega
    · refine ⟨keep, inside, ?_, ?_⟩
      · intro f mem l r
        rcases List.mem_cons.mp mem with rfl | seen
        · exact clash ⟨l,r⟩
        · exact safe f seen l r
      · have bound := innerBound hs e
        simp only [edgeSum, List.length_cons]
        omega

/-- Decoding an arbitrary independent set loses at most one point per original edge. -/
theorem decode {V E} {ep : EdgeEnd E → V} {s : Vertex V E → Bool}
    (hs : SubIndependent ep s) (vs : Listing V) (es : Listing E) :
    ∃ keep : V → Bool, BaseIndependent ep keep ∧
      (∀ v, keep v → s (.original v)) ∧ subSize vs es s ≤ vs.items.countP keep + es.items.length := by
  obtain ⟨keep, sub, safe, bound⟩ := prune hs vs es.items
  exact ⟨keep, fun e => safe e (es.covers e), sub, bound⟩

def BaseAtLeast {V E} (ep : EdgeEnd E → V) (vs : Listing V) (k : Nat) : Prop :=
  ∃ s : V → Bool, BaseIndependent ep s ∧ k ≤ vs.items.countP s

def SubAtLeast {V E} (ep : EdgeEnd E → V) (vs : Listing V) (es : Listing E) (k : Nat) : Prop :=
  ∃ s : Vertex V E → Bool, SubIndependent ep s ∧ k ≤ subSize vs es s

/-- Every threshold shifts by precisely the number of edges. -/
theorem thresholdShift {V E} (ep : EdgeEnd E → V) (vs : Listing V) (es : Listing E) (k : Nat) :
    SubAtLeast ep vs es (es.items.length + k) ↔ BaseAtLeast ep vs k := by
  constructor
  · rintro ⟨s, hs, bound⟩
    obtain ⟨keep, safe, _, cost⟩ := decode hs vs es
    exact ⟨keep, safe, by omega⟩
  · rintro ⟨s, hs, bound⟩
    exact ⟨extend ep s, extendIndependent hs, by rw [extendSize]; omega⟩

/-- The largest feasible nonnegative integer up to a given finite bound. -/
private noncomputable def best (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => @ite Nat (p (n+1)) (Classical.propDecidable _) (n+1) (best p n)

private theorem bestSpec {p : Nat → Prop} (pzero : p 0) (n : Nat) :
    p (best p n) ∧ best p n ≤ n ∧ ∀ j, j ≤ n → p j → j ≤ best p n := by
  classical
  induction n with
  | zero => exact ⟨pzero, Nat.le_refl _, fun _ h _ => h⟩
  | succ n ih =>
    by_cases hit : p (n+1)
    · simp only [best, hit, ite_true]
      exact ⟨True.intro, Nat.le_refl _, fun _ h _ => h⟩
    · simp only [best, hit, ite_false]
      refine ⟨ih.1, by omega, ?_⟩
      intro j bound hj
      apply ih.2.2 j _ hj
      have neq : j ≠ n+1 := fun eq => hit (eq ▸ hj)
      omega

noncomputable def baseAlpha {V E} (ep : EdgeEnd E → V) (vs : Listing V) : Nat :=
  best (BaseAtLeast ep vs) vs.items.length

noncomputable def subAlpha {V E} (ep : EdgeEnd E → V) (vs : Listing V) (es : Listing E) : Nat :=
  best (SubAtLeast ep vs es) (vs.items.length + es.items.length)

private theorem baseSpec {V E} (ep : EdgeEnd E → V) (vs : Listing V) :
    BaseAtLeast ep vs (baseAlpha ep vs) ∧ ∀ k, BaseAtLeast ep vs k → k ≤ baseAlpha ep vs := by
  have hz : BaseAtLeast ep vs 0 := ⟨fun _ => false, fun _ h _ => by contradiction, Nat.zero_le _⟩
  obtain ⟨feasible, _, max⟩ := bestSpec hz vs.items.length
  refine ⟨feasible, fun k h => max k ?_ h⟩
  obtain ⟨s, _, bound⟩ := h
  exact Nat.le_trans bound List.countP_le_length

private theorem subSpec {V E} (ep : EdgeEnd E → V) (vs : Listing V) (es : Listing E) :
    SubAtLeast ep vs es (subAlpha ep vs es) ∧
    ∀ k, SubAtLeast ep vs es k → k ≤ subAlpha ep vs es := by
  have hz : SubAtLeast ep vs es 0 :=
    ⟨fun _ => false, fun _ _ h _ _ => by contradiction, Nat.zero_le _⟩
  obtain ⟨feasible, _, max⟩ := bestSpec hz (vs.items.length + es.items.length)
  refine ⟨feasible, fun k h => max k ?_ h⟩
  obtain ⟨s, hs, bound⟩ := h
  obtain ⟨keep, _, _, cost⟩ := decode hs vs es
  have count : vs.items.countP keep ≤ vs.items.length := List.countP_le_length
  omega

/-- For every finite graph, α of its twice-subdivision is |E| + α of the original graph. -/
theorem alphaShift {V E} (ep : EdgeEnd E → V) (vs : Listing V) (es : Listing E) :
    subAlpha ep vs es = es.items.length + baseAlpha ep vs := by
  obtain ⟨baseFeasible, baseMax⟩ := baseSpec ep vs
  obtain ⟨subFeasible, subMax⟩ := subSpec ep vs es
  have lower := subMax _ ((thresholdShift ep vs es _).mpr baseFeasible)
  obtain ⟨s, hs, bound⟩ := subFeasible
  obtain ⟨keep, safe, _, cost⟩ := decode hs vs es
  have upper := baseMax (vs.items.countP keep) ⟨keep, safe, Nat.le_refl _⟩
  omega

/-- Decoding preserves the additive error bound with factor one, as required by the
second inequality in the article's L-reduction. -/
theorem decodeAdditiveError {V E} {ep : EdgeEnd E → V} {s : Vertex V E → Bool}
    (hs : SubIndependent ep s) (vs : Listing V) (es : Listing E) :
    ∃ keep : V → Bool, BaseIndependent ep keep ∧ (∀ v, keep v → s (.original v)) ∧
      baseAlpha ep vs - vs.items.countP keep ≤ subAlpha ep vs es - subSize vs es s := by
  obtain ⟨keep, safe, subset, bound⟩ := decode hs vs es
  refine ⟨keep, safe, subset, ?_⟩
  rw [alphaShift]
  omega


/-- The subdivision vertex list consists of the old vertices followed by the two
disjoint lists of inner vertices. -/
def subdivisionListing {V E} (vs : Listing V) (es : Listing E) : Listing (Vertex V E) where
  items := vs.items.map .original ++
    (es.items.map (fun e => .inner (.first e)) ++ es.items.map (fun e => .inner (.last e)))
  distinct := by
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (Vertex.original.inj eq)) vs.distinct, ?_, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (EdgeEnd.first.inj (Vertex.inner.inj eq))) es.distinct,
        List.Pairwise.map _ (fun _ _ ne eq => ne (EdgeEnd.last.inj (Vertex.inner.inj eq))) es.distinct, ?_⟩
      intro x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      intro eq; cases eq
    · intro x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hf | hl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
        intro eq; cases eq
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
        intro eq; cases eq
  covers := by
    intro x
    cases x with
    | original v => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v, vs.covers v, rfl⟩))
    | inner h =>
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_append.mpr
      cases h with
      | first e => exact Or.inl (List.mem_map.mpr ⟨e, es.covers e, rfl⟩)
      | last e => exact Or.inr (List.mem_map.mpr ⟨e, es.covers e, rfl⟩)

theorem subSizeCountsVertices {V E} (vs : Listing V) (es : Listing E) (s : Vertex V E → Bool) :
    subSize vs es s = (subdivisionListing vs es).items.countP s := by
  have sum (edges : List E) : edgeSum s edges =
      edges.countP (fun e => s (.inner (.first e))) + edges.countP (fun e => s (.inner (.last e))) := by
    induction edges with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeSum, ih, innerCount, List.countP_cons]
      omega
  simp only [subSize, sum, subdivisionListing, List.countP_append, List.countP_map, Function.comp_def]

/-- On a finite listing, a set of cardinality at least k gives a distinct independent
family indexed by Fin k, and such a family gives a set of at least that size. -/
private theorem listedFamilies {X} (xs : Listing X) (adj : X → X → Prop)
    (irref : ∀ x, ¬ adj x x) (k : Nat) :
    (∃ s : X → Bool, (∀ x y, s x → s y → ¬ adj x y) ∧ k ≤ xs.items.countP s) ↔
    ∃ f : Fin k → X, ∀ i j, i ≠ j → f i ≠ f j ∧ ¬ adj (f i) (f j) := by
  classical
  constructor
  · rintro ⟨s, independent, count⟩
    let available := xs.items.filter s
    have bound : k ≤ available.length := by simpa only [List.countP_eq_length_filter] using count
    have unique : available.Nodup := List.Pairwise.filter _ xs.distinct
    have inBounds (i : Fin k) : i.val < available.length := Nat.lt_of_lt_of_le i.isLt bound
    let f (i : Fin k) := available[i.val]'(inBounds i)
    have chosen (i : Fin k) : s (f i) := (List.mem_filter.mp (List.getElem_mem (inBounds i))).2
    refine ⟨f, fun i j ne => ⟨?_, independent _ _ (chosen i) (chosen j)⟩⟩
    intro eq
    exact ne (Fin.ext (unique.eq_of_getElem_eq (inBounds i) (inBounds j) eq))
  · rintro ⟨f, family⟩
    let s : X → Bool := fun x => decide (∃ i, f i = x)
    have chosen (x : X) : s x ↔ ∃ i, f i = x := by simp [s]
    refine ⟨s, ?_, ?_⟩
    · intro x y hx hy
      obtain ⟨i, rfl⟩ := (chosen x).mp hx
      obtain ⟨j, rfl⟩ := (chosen y).mp hy
      by_cases same : i = j
      · subst j
        exact irref _
      · exact (family i j same).2
    · have unique : (List.ofFn f).Nodup := by
        apply List.nodup_iff_eq_of_getElem_eq.mpr
        intro i j hi hj eq
        have ib : i < k := by simpa only [List.length_ofFn] using hi
        have jb : j < k := by simpa only [List.length_ofFn] using hj
        have equal : f ⟨i,ib⟩ = f ⟨j,jb⟩ := by simpa only [List.getElem_ofFn] using eq
        by_cases same : i = j
        · exact same
        · have different : (⟨i,ib⟩ : Fin k) ≠ ⟨j,jb⟩ := fun h => same (congrArg Fin.val h)
          exact False.elim ((family _ _ different).1 equal)
      have sub : List.ofFn f ⊆ xs.items.filter s := by
        intro x hx
        exact List.mem_filter.mpr ⟨xs.covers x, (chosen x).mpr (List.mem_ofFn.mp hx)⟩
      simpa only [List.length_ofFn, List.countP_eq_length_filter] using unique.length_le_of_subset sub

theorem subFamilies {V E} (ep : EdgeEnd E → V) (vs : Listing V) (es : Listing E) (k : Nat) :
    SubAtLeast ep vs es k ↔ ∃ f : Fin k → Vertex V E, ∀ i j, i ≠ j →
      f i ≠ f j ∧ ¬ SubdivAdjacent ep (f i) (f j) := by
  have noLoop (x : Vertex V E) : ¬ SubdivAdjacent ep x x := by
    cases x <;> simp [SubdivAdjacent]
  simpa only [SubAtLeast, SubIndependent, subSizeCountsVertices] using
    listedFamilies (subdivisionListing vs es) (SubdivAdjacent ep) noLoop k

/-- End to end: a compatible table has a packing of |E| + k rows exactly when the
original graph has an independent set of at least k vertices. -/
theorem subcubicSourceReduction {V E} (ep : EdgeEnd E → V)
    (noLoop : ∀ e, ep (.first e) ≠ ep (.last e)) (degree : DegreeAtMostThree ep)
    (vs : Listing V) (es : Listing E) :
    ∃ T : Table (fun _ => Name V E),
      PairKeyed T ∧ TriangleFree T ∧ OccursAtMostTwice T ∧
      (∀ U, SamePairSupports T U → U = T) ∧
      ∀ k, (∃ U, SamePairSupports T U ∧ Packing U (es.items.length + k)) ↔ BaseAtLeast ep vs k := by
  obtain ⟨T, pairs, triangles, twice, completion, bridge⟩ := subcubicReduction ep noLoop degree
  exact ⟨T, pairs, triangles, twice, completion, fun k =>
    (bridge _).trans ((subFamilies ep vs es _).symm.trans (thresholdShift ep vs es k))⟩

end JoinBounds.PairRecovery.Subdivision.Score
