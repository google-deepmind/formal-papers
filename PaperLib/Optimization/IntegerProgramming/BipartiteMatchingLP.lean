module

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Matching Linear Program and Egerváry Integrality

Develops vertex-edge incidence matrices, total unimodularity, primal–dual linear programming,
integer-hull exactness, and primal/dual integrality (Egerváry's theorem) for maximum-weight
bipartite matching on `G : SimpleGraph (U ⊕ V)` under standard Lean axioms.

## Main declarations

- `Optimization.BipartiteEdge`, `Optimization.leftIncidentSum`, `Optimization.rightIncidentSum`,
  `Optimization.matchingWeight`, `Optimization.dualCoverObj`, `Optimization.matchingIndicator`,
  `Optimization.matchingSubgraphOfIndicator`, `Optimization.bipartiteIncidenceMatrix`.
- `Optimization.isTotallyUnimodular_bipartiteIncidenceMatrix`,
  `Optimization.isTotallyUnimodular_bipartiteIncidenceMatrix_map`.
- `Optimization.IsBipartiteMatchingLPFeasible`, `Optimization.IsBipartiteMatchingLPPrimalOptimal`,
  `Optimization.IsBipartiteMatchingLPDualFeasible`,
  `Optimization.IsBipartiteMatchingLPDualOptimal`.
- `Optimization.bipartiteMatchingLP_weak_duality`,
  `Optimization.bipartiteMatchingLP_complementary_slackness_iff`,
  `Optimization.matchingSubgraphEquivBinaryFeasible`,
  `Optimization.integerHull_bipartiteMatchingLP_eq`,
  `Optimization.exists_isBipartiteMatchingLPPrimalOptimal_and_dualOptimal`,
  `Optimization.exists_isBipartiteMatchingLPPrimalOptimal_indicator`,
  `Optimization.exists_int_isBipartiteMatchingLPDualOptimal`,
  `Optimization.exists_matching_and_int_dualOptimal`.
- `Optimization.bipartiteWitnessComplete2`, `Optimization.bipartiteWitnessComplete2_primal_dual`,
  `Optimization.bipartiteWitnessComplete2_fractional_not_indicator`.

## References

* Yuga Kanaya, Kenjiro Takazawa, *On the Equivalence of the Graph-Structural and
  Optimization-Based Characterizations of Popular Matchings*, arXiv:2508.00349 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization

/-! ### 1. Bipartite Edges, Incident Sums, Indicators, and Total Unimodularity -/

section CarriersAndSums
variable {U V : Type*}

/-- Directed bipartite edge subtype for `G : SimpleGraph (U ⊕ V)`. -/
abbrev BipartiteEdge (G : SimpleGraph (U ⊕ V)) : Type _ :=
  {e : U × V // G.Adj (.inl e.1) (.inr e.2)}

/-- Sum of edge values `x e` over bipartite edges incident to a left vertex `u : U`. -/
noncomputable def leftIncidentSum [Fintype V]
    (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) (u : U) : ℝ :=
  let _ := Classical.propDecidable
  ∑ v : V, if h : G.Adj (.inl u) (.inr v) then x ⟨(u, v), h⟩ else 0

lemma leftIncidentSum_def [Fintype V] (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ)
    (u : U) : leftIncidentSum G x u = @Finset.sum V ℝ _ Finset.univ fun v ↦
      @dite ℝ (G.Adj (.inl u) (.inr v)) (Classical.propDecidable _)
        (fun h ↦ x ⟨(u, v), h⟩) (fun _ ↦ 0) := by rw [leftIncidentSum]

/-- Sum of edge values `x e` over bipartite edges incident to a right vertex `v : V`. -/
noncomputable def rightIncidentSum [Fintype U]
    (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) (v : V) : ℝ :=
  let _ := Classical.propDecidable
  ∑ u : U, if h : G.Adj (.inl u) (.inr v) then x ⟨(u, v), h⟩ else 0

lemma rightIncidentSum_def [Fintype U] (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ)
    (v : V) : rightIncidentSum G x v = @Finset.sum U ℝ _ Finset.univ fun u ↦
      @dite ℝ (G.Adj (.inl u) (.inr v)) (Classical.propDecidable _)
        (fun h ↦ x ⟨(u, v), h⟩) (fun _ ↦ 0) := by rw [rightIncidentSum]

/-- Total edge weight `∑ e, w e * x e` summed across all bipartite edges of `G`. -/
noncomputable def matchingWeight {G : SimpleGraph (U ⊕ V)} [Fintype U] [Fintype V]
    (w x : BipartiteEdge G → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  ∑ u : U, ∑ v : V, if h : G.Adj (.inl u) (.inr v) then
    w ⟨(u, v), h⟩ * x ⟨(u, v), h⟩ else 0

lemma matchingWeight_def {G : SimpleGraph (U ⊕ V)} [Fintype U] [Fintype V]
    (w x : BipartiteEdge G → ℝ) : matchingWeight w x =
      @Finset.sum U ℝ _ Finset.univ fun u ↦ @Finset.sum V ℝ _ Finset.univ fun v ↦
        @dite ℝ (G.Adj (.inl u) (.inr v)) (Classical.propDecidable _)
          (fun h ↦ w ⟨(u, v), h⟩ * x ⟨(u, v), h⟩) (fun _ ↦ 0) := by rw [matchingWeight]

/-- Dual objective `∑ u, yU u + ∑ v, yV v` for bipartite vertex potentials `(yU, yV)`. -/
def dualCoverObj [Fintype U] [Fintype V] (yU : U → ℝ) (yV : V → ℝ) : ℝ :=
  ∑ u : U, yU u + ∑ v : V, yV v

lemma dualCoverObj_def [Fintype U] [Fintype V] (yU : U → ℝ) (yV : V → ℝ) :
    dualCoverObj yU yV = ∑ u : U, yU u + ∑ v : V, yV v := by rw [dualCoverObj]

@[simp, grind =] lemma matchingWeight_zero_right {G : SimpleGraph (U ⊕ V)} [Fintype U]
    [Fintype V] (w : BipartiteEdge G → ℝ) : matchingWeight w 0 = 0 := by simp [matchingWeight]

@[simp, grind =] lemma leftIncidentSum_zero [Fintype V] (G : SimpleGraph (U ⊕ V)) (u : U) :
    leftIncidentSum G 0 u = 0 := by simp [leftIncidentSum]

@[simp, grind =] lemma rightIncidentSum_zero [Fintype U] (G : SimpleGraph (U ⊕ V)) (v : V) :
    rightIncidentSum G 0 v = 0 := by simp [rightIncidentSum]

lemma leftIncidentSum_nonneg [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {x : BipartiteEdge G → ℝ} (hx : ∀ e, 0 ≤ x e) (u : U) : 0 ≤ leftIncidentSum G x u := by
  classical
  exact Finset.sum_nonneg fun v _ ↦ by split_ifs with h <;> [exact hx ⟨(u, v), h⟩; exact le_rfl]

lemma rightIncidentSum_nonneg [Fintype U] {G : SimpleGraph (U ⊕ V)}
    {x : BipartiteEdge G → ℝ} (hx : ∀ e, 0 ≤ x e) (v : V) : 0 ≤ rightIncidentSum G x v := by
  classical
  exact Finset.sum_nonneg fun u _ ↦ by split_ifs with h <;> [exact hx ⟨(u, v), h⟩; exact le_rfl]

lemma apply_le_leftIncidentSum [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {x : BipartiteEdge G → ℝ} (hx : ∀ e, 0 ≤ x e) (e : BipartiteEdge G) :
    x e ≤ leftIncidentSum G x e.val.1 := by
  classical
  rw [leftIncidentSum_def]
  refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ by
    split_ifs with h <;> [exact hx _; exact le_rfl]) (Finset.mem_univ e.val.2))
  split_ifs with h <;> [exact le_rfl; exact absurd e.property h]

lemma apply_le_rightIncidentSum [Fintype U] {G : SimpleGraph (U ⊕ V)}
    {x : BipartiteEdge G → ℝ} (hx : ∀ e, 0 ≤ x e) (e : BipartiteEdge G) :
    x e ≤ rightIncidentSum G x e.val.2 := by
  classical
  rw [rightIncidentSum_def]
  refine le_trans ?_ (Finset.single_le_sum (fun u _ ↦ by
    split_ifs with h <;> [exact hx _; exact le_rfl]) (Finset.mem_univ e.val.1))
  split_ifs with h <;> [exact le_rfl; exact absurd e.property h]

private lemma sum_filter_dite_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : ∀ a, p a → ℝ) :
    (∑ a : α, if h : p a then f a h else 0) =
      ∑ a ∈ Finset.univ.filter p, if h : p a then f a h else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have hz : ∑ a ∈ Finset.univ.filter (fun x ↦ ¬ p x),
      (if h : p a then f a h else 0) = 0 := Finset.sum_eq_zero fun a ha ↦ by
    split_ifs with h <;> [exact absurd h (Finset.mem_filter.mp ha).2; rfl]
  rw [hz, add_zero]

lemma leftIncidentSum_eq_sum [Fintype V] {G : SimpleGraph (U ⊕ V)} [Fintype (BipartiteEdge G)]
    [DecidableEq U] (x : BipartiteEdge G → ℝ) (u : U) :
    leftIncidentSum G x u = ∑ e : BipartiteEdge G, if e.val.1 = u then x e else 0 := by
  classical
  rw [leftIncidentSum_def, sum_filter_dite_eq (fun v ↦ G.Adj (.inl u) (.inr v)),
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun v hv ↦ ⟨(u, v), (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg (fun z : BipartiteEdge G ↦ z.val.2) h)
    (fun e he ↦ ⟨e.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he).2 ▸ e.property⟩,
      Subtype.ext (Prod.ext (Finset.mem_filter.mp he).2.symm rfl)⟩)
    (fun v hv ↦ by simp [dite_eq_left (Finset.mem_filter.mp hv).2])

lemma rightIncidentSum_eq_sum [Fintype U] {G : SimpleGraph (U ⊕ V)} [Fintype (BipartiteEdge G)]
    [DecidableEq V] (x : BipartiteEdge G → ℝ) (v : V) :
    rightIncidentSum G x v = ∑ e : BipartiteEdge G, if e.val.2 = v then x e else 0 := by
  classical
  rw [rightIncidentSum_def, sum_filter_dite_eq (fun u ↦ G.Adj (.inl u) (.inr v)),
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun u hu ↦ ⟨(u, v), (Finset.mem_filter.mp hu).2⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg (fun z : BipartiteEdge G ↦ z.val.1) h)
    (fun e he ↦ ⟨e.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he).2 ▸ e.property⟩,
      Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp he).2.symm)⟩)
    (fun u hu ↦ by simp [dite_eq_left (Finset.mem_filter.mp hu).2])

lemma matchingWeight_eq_sum {G : SimpleGraph (U ⊕ V)} [Fintype U] [Fintype V]
    [Fintype (BipartiteEdge G)] (w x : BipartiteEdge G → ℝ) :
    matchingWeight w x = ∑ e : BipartiteEdge G, w e * x e := by
  classical
  rw [matchingWeight_def, ← Fintype.sum_prod_type',
    sum_filter_dite_eq (fun p : U × V ↦ G.Adj (.inl p.1) (.inr p.2))]
  refine (Finset.sum_bij (fun (e : BipartiteEdge G) _ ↦ e.val)
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    fun e _ ↦ by split_ifs with h <;> [rfl; exact absurd e.property h]).symm

lemma matchingWeight_eq_dotProduct {G : SimpleGraph (U ⊕ V)} [Fintype U] [Fintype V]
    [Fintype (BipartiteEdge G)] (w x : BipartiteEdge G → ℝ) : matchingWeight w x = w ⬝ᵥ x :=
  matchingWeight_eq_sum w x

lemma dualCoverObj_eq_dotProduct [Fintype U] [Fintype V] (yU : U → ℝ) (yV : V → ℝ) :
    dualCoverObj yU yV = (1 : U ⊕ V → ℝ) ⬝ᵥ Sum.elim yU yV := by
  rw [dualCoverObj_def, dotProduct, Fintype.sum_sum_type]; simp

lemma sum_leftIncidentSum_eq_sum_rightIncidentSum [Fintype U] [Fintype V]
    (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) :
    ∑ u : U, leftIncidentSum G x u = ∑ v : V, rightIncidentSum G x v := by
  simp_rw [leftIncidentSum_def, rightIncidentSum_def]; exact Finset.sum_comm

/-- Exact dual-to-primal sum-exchange identity. -/
theorem matchingWeight_add_eq {G : SimpleGraph (U ⊕ V)} [Fintype U] [Fintype V]
    (yU : U → ℝ) (yV : V → ℝ) (x : BipartiteEdge G → ℝ) :
    matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2) x =
      ∑ u : U, leftIncidentSum G x u * yU u + ∑ v : V, rightIncidentSum G x v * yV v := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  rw [matchingWeight_eq_sum]
  have h1 : ∑ e : BipartiteEdge G, (yU e.val.1 + yV e.val.2) * x e =
      (∑ e : BipartiteEdge G, x e * yU e.val.1) + ∑ e : BipartiteEdge G, x e * yV e.val.2 := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hL : ∑ e : BipartiteEdge G, x e * yU e.val.1 = ∑ u : U, leftIncidentSum G x u * yU u := by
    simp_rw [leftIncidentSum_eq_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hR : ∑ e : BipartiteEdge G, x e * yV e.val.2 = ∑ v : V, rightIncidentSum G x v * yV v := by
    simp_rw [rightIncidentSum_eq_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, hL, hR]

/-! ### Matching indicators and bipartite subgraph reconstruction -/

/-- Indicator vector `BipartiteEdge G → ℝ` of a subgraph `M : G.Subgraph`. -/
noncomputable def matchingIndicator (G : SimpleGraph (U ⊕ V))
    (M : G.Subgraph) : BipartiteEdge G → ℝ :=
  let _ := Classical.propDecidable
  fun e ↦ if M.Adj (.inl e.val.1) (.inr e.val.2) then 1 else 0

lemma matchingIndicator_def (G : SimpleGraph (U ⊕ V)) (M : G.Subgraph) (e : BipartiteEdge G) :
    matchingIndicator G M e =
      @ite ℝ (M.Adj (.inl e.val.1) (.inr e.val.2)) (Classical.propDecidable _) 1 0 := by
  rw [matchingIndicator]

@[simp, grind =] lemma matchingIndicator_eq_one_iff {G : SimpleGraph (U ⊕ V)}
    {M : G.Subgraph} {e : BipartiteEdge G} :
    matchingIndicator G M e = 1 ↔ M.Adj (.inl e.val.1) (.inr e.val.2) := by
  rw [matchingIndicator_def]; split_ifs with h <;> simp [h]

@[simp, grind =] lemma matchingIndicator_eq_zero_iff {G : SimpleGraph (U ⊕ V)}
    {M : G.Subgraph} {e : BipartiteEdge G} :
    matchingIndicator G M e = 0 ↔ ¬ M.Adj (.inl e.val.1) (.inr e.val.2) := by
  rw [matchingIndicator_def]; split_ifs with h <;> simp [h]

lemma matchingIndicator_zero_or_one (G : SimpleGraph (U ⊕ V)) (M : G.Subgraph)
    (e : BipartiteEdge G) : matchingIndicator G M e = 0 ∨ matchingIndicator G M e = 1 := by
  rw [matchingIndicator_def]; split_ifs <;> simp

lemma matchingIndicator_nonneg (G : SimpleGraph (U ⊕ V)) (M : G.Subgraph)
    (e : BipartiteEdge G) : 0 ≤ matchingIndicator G M e := by
  rcases matchingIndicator_zero_or_one G M e with h | h <;> simp [h]

lemma matchingIndicator_le_one (G : SimpleGraph (U ⊕ V)) (M : G.Subgraph)
    (e : BipartiteEdge G) : matchingIndicator G M e ≤ 1 := by
  rcases matchingIndicator_zero_or_one G M e with h | h <;> simp [h]

@[simp] lemma matchingIndicator_bot (G : SimpleGraph (U ⊕ V)) :
    matchingIndicator G (⊥ : G.Subgraph) = 0 := by ext e; simp

private def indicatorEdgeRel (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) :
    U ⊕ V → U ⊕ V → Prop
  | .inl u, .inr v | .inr v, .inl u => ∃ h : G.Adj (.inl u) (.inr v), x ⟨(u, v), h⟩ = 1
  | _, _ => False

/-- Reconstructs a bipartite subgraph of `G` from `x : BipartiteEdge G → ℝ` using `{e | x e = 1}`.
-/
def matchingSubgraphOfIndicator (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) :
    G.Subgraph where
  verts := {a | ∃ b, indicatorEdgeRel G x a b}
  Adj := indicatorEdgeRel G x
  adj_sub := by rintro (u | v) (u' | v') h <;> [cases h; exact h.1; exact h.1.symm; cases h]
  edge_vert h := ⟨_, h⟩
  symm.symm := by rintro (u | v) (u' | v') h <;> exact h

section MatchingSubgraphAPI
variable {G : SimpleGraph (U ⊕ V)} (x : BipartiteEdge G → ℝ)

@[simp, grind =] lemma matchingSubgraphOfIndicator_adj_inl_inr_iff (u : U) (v : V) :
    (matchingSubgraphOfIndicator G x).Adj (.inl u) (.inr v) ↔
      ∃ h : G.Adj (.inl u) (.inr v), x ⟨(u, v), h⟩ = 1 := Iff.rfl

@[simp, grind =] lemma matchingSubgraphOfIndicator_adj_inr_inl_iff (v : V) (u : U) :
    (matchingSubgraphOfIndicator G x).Adj (.inr v) (.inl u) ↔
      ∃ h : G.Adj (.inl u) (.inr v), x ⟨(u, v), h⟩ = 1 := Iff.rfl

@[simp] lemma matchingSubgraphOfIndicator_adj_inl_inl (u u' : U) :
    ¬ (matchingSubgraphOfIndicator G x).Adj (.inl u) (.inl u') := fun h ↦ by cases h

@[simp] lemma matchingSubgraphOfIndicator_adj_inr_inr (v v' : V) :
    ¬ (matchingSubgraphOfIndicator G x).Adj (.inr v) (.inr v') := fun h ↦ by cases h

@[simp, grind =] lemma mem_verts_matchingSubgraphOfIndicator_inl_iff (u : U) :
    Sum.inl u ∈ (matchingSubgraphOfIndicator G x).verts ↔
      ∃ (v : V) (h : G.Adj (.inl u) (.inr v)), x ⟨(u, v), h⟩ = 1 := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨v, h, hx⟩ ↦ ⟨.inr v, h, hx⟩⟩
  cases b with | inl => cases hb | inr v => exact ⟨v, hb⟩

@[simp, grind =] lemma mem_verts_matchingSubgraphOfIndicator_inr_iff (v : V) :
    Sum.inr v ∈ (matchingSubgraphOfIndicator G x).verts ↔
      ∃ (u : U) (h : G.Adj (.inl u) (.inr v)), x ⟨(u, v), h⟩ = 1 := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨u, h, hx⟩ ↦ ⟨.inl u, h, hx⟩⟩
  cases b with | inl u => exact ⟨u, hb⟩ | inr => cases hb

end MatchingSubgraphAPI

lemma matchingIndicator_matchingSubgraphOfIndicator {G : SimpleGraph (U ⊕ V)}
    {x : BipartiteEdge G → ℝ} (hbin : ∀ e, x e = 0 ∨ x e = 1) :
    matchingIndicator G (matchingSubgraphOfIndicator G x) = x := by
  ext e; rcases hbin e with h0 | h1
  · rw [h0]; refine matchingIndicator_eq_zero_iff.mpr fun hadj ↦ ?_
    obtain ⟨h, hx1⟩ := (matchingSubgraphOfIndicator_adj_inl_inr_iff _ _ _).mp hadj
    have heq : (⟨(e.val.1, e.val.2), h⟩ : BipartiteEdge G) = e := Subtype.ext (Prod.ext rfl rfl)
    rw [heq, h0] at hx1; norm_num at hx1
  · rw [h1]; exact matchingIndicator_eq_one_iff.mpr
      ((matchingSubgraphOfIndicator_adj_inl_inr_iff _ _ _).mpr ⟨e.property, h1⟩)

lemma matchingSubgraphOfIndicator_matchingIndicator {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {M : G.Subgraph} (hM : M.IsMatching) :
    matchingSubgraphOfIndicator G (matchingIndicator G M) = M := by
  ext v w
  · refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases v with u | v
      · obtain ⟨_, _, hx⟩ := (mem_verts_matchingSubgraphOfIndicator_inl_iff _ u).mp hv
        exact M.edge_vert (matchingIndicator_eq_one_iff.mp hx)
      · obtain ⟨_, _, hx⟩ := (mem_verts_matchingSubgraphOfIndicator_inr_iff _ v).mp hv
        exact M.edge_vert (matchingIndicator_eq_one_iff.mp hx).symm
    · obtain ⟨w', hw', _⟩ := hM hv; have hadj := M.adj_sub hw'
      rcases hG.mem_of_adj hadj with ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩ | ⟨⟨v', rfl⟩, ⟨u, rfl⟩⟩
      · exact (mem_verts_matchingSubgraphOfIndicator_inl_iff _ u).mpr
          ⟨v', hadj, matchingIndicator_eq_one_iff.mpr hw'⟩
      · exact (mem_verts_matchingSubgraphOfIndicator_inr_iff _ v').mpr
          ⟨u, hadj.symm, matchingIndicator_eq_one_iff.mpr hw'.symm⟩
  · refine ⟨fun hadj ↦ ?_, fun hvw ↦ ?_⟩
    · rcases v with u | v <;> rcases w with u' | v'
      · exact absurd hadj (matchingSubgraphOfIndicator_adj_inl_inl _ _ _)
      · exact matchingIndicator_eq_one_iff.mp
          ((matchingSubgraphOfIndicator_adj_inl_inr_iff _ u v').mp hadj).2
      · exact (matchingIndicator_eq_one_iff.mp
          ((matchingSubgraphOfIndicator_adj_inr_inl_iff _ v u').mp hadj).2).symm
      · exact absurd hadj (matchingSubgraphOfIndicator_adj_inr_inr _ _ _)
    · have hadj := M.adj_sub hvw
      rcases hG.mem_of_adj hadj with ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩ | ⟨⟨v', rfl⟩, ⟨u, rfl⟩⟩
      · exact (matchingSubgraphOfIndicator_adj_inl_inr_iff _ u v').mpr
          ⟨hadj, matchingIndicator_eq_one_iff.mpr hvw⟩
      · exact (matchingSubgraphOfIndicator_adj_inr_inl_iff _ v' u).mpr
          ⟨hadj.symm, matchingIndicator_eq_one_iff.mpr hvw.symm⟩

/-! ### Bipartite incidence matrix and total unimodularity -/

/-- Vertex-edge incidence matrix `Matrix (U ⊕ V) (BipartiteEdge G) ℤ`. -/
noncomputable def bipartiteIncidenceMatrix (G : SimpleGraph (U ⊕ V)) :
    Matrix (U ⊕ V) (BipartiteEdge G) ℤ :=
  let _ := Classical.decEq U; let _ := Classical.decEq V
  Matrix.of fun r e ↦
    match r with
    | .inl u => if e.val.1 = u then 1 else 0
    | .inr v => if e.val.2 = v then 1 else 0

lemma bipartiteIncidenceMatrix_def (G : SimpleGraph (U ⊕ V))
    (r : U ⊕ V) (e : BipartiteEdge G) :
    bipartiteIncidenceMatrix G r e =
      match r with
      | .inl u => @ite ℤ (e.val.1 = u) (Classical.decEq U _ _) 1 0
      | .inr v => @ite ℤ (e.val.2 = v) (Classical.decEq V _ _) 1 0 := by
  rw [bipartiteIncidenceMatrix, Matrix.of_apply]; cases r <;> rfl

section IncidenceAPI
variable {G : SimpleGraph (U ⊕ V)}

lemma bipartiteIncidenceMatrix_apply_inl [DecidableEq U] (u : U) (e : BipartiteEdge G) :
    bipartiteIncidenceMatrix G (.inl u) e = if e.val.1 = u then 1 else 0 := by
  rw [bipartiteIncidenceMatrix_def]; dsimp; by_cases h : e.val.1 = u <;> simp [h]

lemma bipartiteIncidenceMatrix_apply_inr [DecidableEq V] (v : V) (e : BipartiteEdge G) :
    bipartiteIncidenceMatrix G (.inr v) e = if e.val.2 = v then 1 else 0 := by
  rw [bipartiteIncidenceMatrix_def]; dsimp; by_cases h : e.val.2 = v <;> simp [h]

@[simp, grind =] lemma bipartiteIncidenceMatrix_inl_of_eq {u : U} {e : BipartiteEdge G}
    (h : e.val.1 = u) : bipartiteIncidenceMatrix G (.inl u) e = 1 := by
  classical
  rw [bipartiteIncidenceMatrix_apply_inl, ite_eq_left h]

@[simp, grind =] lemma bipartiteIncidenceMatrix_inl_of_ne {u : U} {e : BipartiteEdge G}
    (h : e.val.1 ≠ u) : bipartiteIncidenceMatrix G (.inl u) e = 0 := by
  classical
  rw [bipartiteIncidenceMatrix_apply_inl, ite_eq_right h]

@[simp, grind =] lemma bipartiteIncidenceMatrix_inr_of_eq {v : V} {e : BipartiteEdge G}
    (h : e.val.2 = v) : bipartiteIncidenceMatrix G (.inr v) e = 1 := by
  classical
  rw [bipartiteIncidenceMatrix_apply_inr, ite_eq_left h]

@[simp, grind =] lemma bipartiteIncidenceMatrix_inr_of_ne {v : V} {e : BipartiteEdge G}
    (h : e.val.2 ≠ v) : bipartiteIncidenceMatrix G (.inr v) e = 0 := by
  classical
  rw [bipartiteIncidenceMatrix_apply_inr, ite_eq_right h]

lemma bipartiteIncidenceMatrix_map_mulVec_inl [Fintype V] [Fintype (BipartiteEdge G)]
    (x : BipartiteEdge G → ℝ) (u : U) :
    ((bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ x) (.inl u) =
      leftIncidentSum G x u := by
  classical
  rw [leftIncidentSum_eq_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, bipartiteIncidenceMatrix_apply_inl]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

lemma bipartiteIncidenceMatrix_map_mulVec_inr [Fintype U] [Fintype (BipartiteEdge G)]
    (x : BipartiteEdge G → ℝ) (v : V) :
    ((bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ x) (.inr v) =
      rightIncidentSum G x v := by
  classical
  rw [rightIncidentSum_eq_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, bipartiteIncidenceMatrix_apply_inr]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

lemma bipartiteIncidenceMatrix_map_transpose_mulVec [Fintype U] [Fintype V]
    (yU : U → ℝ) (yV : V → ℝ) (e : BipartiteEdge G) :
    (((bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ Sum.elim yU yV) e =
      yU e.val.1 + yV e.val.2 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Fintype.sum_sum_type, bipartiteIncidenceMatrix_apply_inl, bipartiteIncidenceMatrix_apply_inr,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [Finset.sum_eq_single e.val.1 (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · rw [Finset.sum_eq_single e.val.2 (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

end IncidenceAPI

/-- **Total unimodularity of `bipartiteIncidenceMatrix G`** via `SignType` column flipping on
`Sum.inr` and `Matrix.isTotallyUnimodular_of_differenceOrUnitRows`. -/
theorem isTotallyUnimodular_bipartiteIncidenceMatrix (G : SimpleGraph (U ⊕ V)) :
    (bipartiteIncidenceMatrix G).IsTotallyUnimodular := by
  classical
  let s : U ⊕ V → SignType := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let B : Matrix (BipartiteEdge G) (U ⊕ V) ℤ :=
    Matrix.of fun e r ↦ (bipartiteIncidenceMatrix G)ᵀ e r * (s r : ℤ)
  have hB_tu : B.IsTotallyUnimodular := by
    refine Matrix.isTotallyUnimodular_of_differenceOrUnitRows fun e ↦
      ⟨some (.inl e.val.1), some (.inr e.val.2), funext fun r ↦ ?_⟩
    cases r with
    | inl u =>
      simp only [B, Matrix.of_apply, Matrix.transpose_apply, bipartiteIncidenceMatrix_apply_inl,
        s, Sum.elim_inl, SignType.coe_one, mul_one, Pi.sub_apply, Matrix.optionSingle_some,
        Pi.single_apply]
      by_cases h : u = e.val.1
      · subst h; simp
      · have h' : e.val.1 ≠ u := fun h1 ↦ h h1.symm; simp [h, h']
    | inr v =>
      simp only [B, Matrix.of_apply, Matrix.transpose_apply, bipartiteIncidenceMatrix_apply_inr,
        s, Sum.elim_inr, SignType.coe_neg, SignType.coe_one, mul_neg, mul_one, Pi.sub_apply,
        Matrix.optionSingle_some, Pi.single_apply]
      by_cases h : v = e.val.2
      · subst h; simp
      · have h' : e.val.2 ≠ v := fun h1 ↦ h h1.symm; simp [h, h']
  have hT : (bipartiteIncidenceMatrix G)ᵀ = Matrix.of fun e r ↦ B e r * (s r : ℤ) := by
    ext e r; cases r <;> simp [B, s]
  rw [← Matrix.transpose_isTotallyUnimodular_iff, hT]
  exact hB_tu.mul_col_sign s

/-- Over any commutative ring `R`, the cast bipartite incidence matrix is totally unimodular. -/
theorem isTotallyUnimodular_bipartiteIncidenceMatrix_map {R : Type*} [CommRing R]
    (G : SimpleGraph (U ⊕ V)) :
    ((bipartiteIncidenceMatrix G).map (Int.castRingHom R)).IsTotallyUnimodular :=
  (isTotallyUnimodular_bipartiteIncidenceMatrix G).map (Int.castRingHom R)

private lemma sum_ite_matchingIndicator_le_one {G : SimpleGraph (U ⊕ V)}
    [Fintype (BipartiteEdge G)] (M : G.Subgraph) (p : BipartiteEdge G → Prop) [DecidablePred p]
    (huniq : ∀ e₁ e₂ : BipartiteEdge G, p e₁ → p e₂ →
      matchingIndicator G M e₁ = 1 → matchingIndicator G M e₂ = 1 → e₁ = e₂) :
    (∑ e : BipartiteEdge G, if p e then matchingIndicator G M e else 0) ≤ 1 := by
  by_cases hex : ∃ e : BipartiteEdge G, p e ∧ matchingIndicator G M e = 1
  · obtain ⟨e₀, hp₀, he₀⟩ := hex
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by
      split_ifs with hp
      · exact (matchingIndicator_zero_or_one G M e).elim id
          fun h1 ↦ absurd (huniq e e₀ hp hp₀ h1 he₀) hne
      · rfl) (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left hp₀, he₀]
  · push Not at hex
    rw [Finset.sum_eq_zero fun e _ ↦ by
      split_ifs with hp
      · exact (matchingIndicator_zero_or_one G M e).elim id fun h1 ↦ absurd h1 (hex e hp)
      · rfl]
    exact zero_le_one

private lemma exists_mem_inter_intPoints_dotProduct_le {n : Type*} [Fintype n]
    {P : Set (n → ℝ)} {c x : n → ℝ} (hx : x ∈ convexHull ℝ (P ∩ intPoints n)) :
    ∃ z ∈ P ∩ intPoints n, c ⬝ᵥ z ≤ c ⬝ᵥ x := by
  by_contra hno; push Not at hno
  let H : Set (n → ℝ) := {z | c ⬝ᵥ x < c ⬝ᵥ z}
  have hH_conv : Convex ℝ H := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    simp only [H, Set.mem_ofPred_eq, smul_eq_mul, dotProduct_add, dotProduct_smul] at hy₁ hy₂ ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy₂
    · have h1 := mul_lt_mul_of_pos_left hy₁ ha_pos
      have h2 := mul_le_mul_of_nonneg_left hy₂.le hb
      have hcx : c ⬝ᵥ x = a * (c ⬝ᵥ x) + b * (c ⬝ᵥ x) := by rw [← add_mul, hab, one_mul]
      linarith
  exact lt_irrefl (c ⬝ᵥ x) (convexHull_min (fun z hz ↦ hno z hz) hH_conv hx)

/-- Any integer-hull-exact `[0, 1]`-bounded bipartite edge polytope attains its maximum edge
weight on a `{0, 1}`-valued feasible vector. -/
theorem exists_binary_optimal_of_integerHull {G : SimpleGraph (U ⊕ V)}
    [Fintype U] [Fintype V] {P : Set (BipartiteEdge G → ℝ)} (hHull : integerHull P = P)
    (hBnd : ∀ x ∈ P, ∀ e, 0 ≤ x e ∧ x e ≤ 1) {w x₀ : BipartiteEdge G → ℝ} (hx₀ : x₀ ∈ P)
    (hx₀_opt : ∀ x' ∈ P, matchingWeight w x' ≤ matchingWeight w x₀) :
    ∃ z ∈ P, (∀ e, z e = 0 ∨ z e = 1) ∧ ∀ x' ∈ P, matchingWeight w x' ≤ matchingWeight w z := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have hx₀_hull : x₀ ∈ convexHull ℝ (P ∩ intPoints (BipartiteEdge G)) := by
    rw [← integerHull_def, hHull]; exact hx₀
  obtain ⟨z, ⟨hzP, hzZ⟩, hle⟩ :=
    exists_mem_inter_intPoints_dotProduct_le (c := -w) hx₀_hull
  simp only [neg_dotProduct, neg_le_neg_iff] at hle
  refine ⟨z, hzP, fun e ↦ ?_, fun x' hx' ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_intPoints_iff.mp hzZ e
    have hk0 : 0 ≤ k := by exact_mod_cast (hk.symm ▸ (hBnd z hzP e).1)
    have hk1 : k ≤ 1 := by exact_mod_cast (hk.symm ▸ (hBnd z hzP e).2)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [← hk]
  · rw [matchingWeight_eq_dotProduct, matchingWeight_eq_dotProduct]
    have h1 : w ⬝ᵥ x' ≤ w ⬝ᵥ x₀ := by simpa [matchingWeight_eq_dotProduct] using hx₀_opt x' hx'
    exact h1.trans hle

end CarriersAndSums

/-! ### 2. General Bipartite Matching LP, Strong Duality, and Dual Integrality -/

section GeneralBipartiteMatchingLP

section GeneralDefs
variable {U V : Type*}

/-- Dual feasibility for the general bipartite matching LP (`0 ≤ yU`, `0 ≤ yV`, edge cover). -/
def IsBipartiteMatchingLPDualFeasible (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  (∀ u, 0 ≤ yU u) ∧ (∀ v, 0 ≤ yV v) ∧ ∀ e : BipartiteEdge G, w e ≤ yU e.val.1 + yV e.val.2

section
variable {G : SimpleGraph (U ⊕ V)} {w : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}

lemma isBipartiteMatchingLPDualFeasible_def (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) :
    IsBipartiteMatchingLPDualFeasible G w yU yV =
      ((∀ u, 0 ≤ yU u) ∧ (∀ v, 0 ≤ yV v) ∧
          ∀ e : BipartiteEdge G, w e ≤ yU e.val.1 + yV e.val.2) := by
  rw [IsBipartiteMatchingLPDualFeasible]

@[simp, grind =] lemma isBipartiteMatchingLPDualFeasible_iff :
    IsBipartiteMatchingLPDualFeasible G w yU yV ↔
      (∀ u, 0 ≤ yU u) ∧ (∀ v, 0 ≤ yV v) ∧ ∀ e : BipartiteEdge G, w e ≤ yU e.val.1 + yV e.val.2 := by
  rw [isBipartiteMatchingLPDualFeasible_def]

lemma IsBipartiteMatchingLPDualFeasible.nonneg_left
    (hy : IsBipartiteMatchingLPDualFeasible G w yU yV) (u : U) : 0 ≤ yU u := hy.1 u

lemma IsBipartiteMatchingLPDualFeasible.nonneg_right
    (hy : IsBipartiteMatchingLPDualFeasible G w yU yV) (v : V) : 0 ≤ yV v := hy.2.1 v

lemma IsBipartiteMatchingLPDualFeasible.le_add
    (hy : IsBipartiteMatchingLPDualFeasible G w yU yV) (e : BipartiteEdge G) :
    w e ≤ yU e.val.1 + yV e.val.2 := hy.2.2 e
end

end GeneralDefs

section GeneralFinite
variable {U V : Type*} [Fintype U] [Fintype V]

/-- Primal feasibility for the general bipartite matching LP (`0 ≤ x`, vertex sums `≤ 1`). -/
def IsBipartiteMatchingLPFeasible (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ u, leftIncidentSum G x u ≤ 1) ∧ (∀ v, rightIncidentSum G x v ≤ 1)

/-- Primal optimality for the general bipartite matching LP. -/
def IsBipartiteMatchingLPPrimalOptimal (G : SimpleGraph (U ⊕ V))
    (w x : BipartiteEdge G → ℝ) : Prop :=
  IsBipartiteMatchingLPFeasible G x ∧
    ∀ x', IsBipartiteMatchingLPFeasible G x' → matchingWeight w x' ≤ matchingWeight w x

/-- Dual optimality for the general bipartite matching LP. -/
def IsBipartiteMatchingLPDualOptimal (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  IsBipartiteMatchingLPDualFeasible G w yU yV ∧
    ∀ yU' yV', IsBipartiteMatchingLPDualFeasible G w yU' yV' →
      dualCoverObj yU yV ≤ dualCoverObj yU' yV'

section
variable {G : SimpleGraph (U ⊕ V)} {w x x' : BipartiteEdge G → ℝ} {yU yU' : U → ℝ} {yV yV' : V → ℝ}

lemma isBipartiteMatchingLPFeasible_def (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) :
    IsBipartiteMatchingLPFeasible G x =
      ((∀ e, 0 ≤ x e) ∧ (∀ u, leftIncidentSum G x u ≤ 1) ∧
        (∀ v, rightIncidentSum G x v ≤ 1)) := by rw [IsBipartiteMatchingLPFeasible]

@[simp, grind =] lemma isBipartiteMatchingLPFeasible_iff :
    IsBipartiteMatchingLPFeasible G x ↔
      (∀ e, 0 ≤ x e) ∧ (∀ u, leftIncidentSum G x u ≤ 1) ∧
        (∀ v, rightIncidentSum G x v ≤ 1) := by rw [isBipartiteMatchingLPFeasible_def]

lemma IsBipartiteMatchingLPFeasible.nonneg (hx : IsBipartiteMatchingLPFeasible G x)
    (e : BipartiteEdge G) : 0 ≤ x e := hx.1 e

lemma IsBipartiteMatchingLPFeasible.sum_left_le (hx : IsBipartiteMatchingLPFeasible G x)
    (u : U) : leftIncidentSum G x u ≤ 1 := hx.2.1 u

lemma IsBipartiteMatchingLPFeasible.sum_right_le (hx : IsBipartiteMatchingLPFeasible G x)
    (v : V) : rightIncidentSum G x v ≤ 1 := hx.2.2 v

lemma IsBipartiteMatchingLPFeasible.le_one (hx : IsBipartiteMatchingLPFeasible G x)
    (e : BipartiteEdge G) : x e ≤ 1 :=
  (apply_le_leftIncidentSum hx.nonneg e).trans (hx.sum_left_le e.val.1)

lemma isBipartiteMatchingLPFeasible_zero (G : SimpleGraph (U ⊕ V)) :
    IsBipartiteMatchingLPFeasible G 0 :=
  isBipartiteMatchingLPFeasible_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

lemma isBipartiteMatchingLPFeasible_iff_sum_edge [Fintype (BipartiteEdge G)]
    [DecidableEq U] [DecidableEq V] :
    IsBipartiteMatchingLPFeasible G x ↔
      (∀ e, 0 ≤ x e) ∧ (∀ u, (∑ e : BipartiteEdge G, if e.val.1 = u then x e else 0) ≤ 1) ∧
        (∀ v, (∑ e : BipartiteEdge G, if e.val.2 = v then x e else 0) ≤ 1) := by
  simp only [isBipartiteMatchingLPFeasible_iff, leftIncidentSum_eq_sum, rightIncidentSum_eq_sum]

lemma isBipartiteMatchingLPPrimalOptimal_def (G : SimpleGraph (U ⊕ V))
    (w x : BipartiteEdge G → ℝ) :
    IsBipartiteMatchingLPPrimalOptimal G w x =
      (IsBipartiteMatchingLPFeasible G x ∧
        ∀ x', IsBipartiteMatchingLPFeasible G x' → matchingWeight w x' ≤ matchingWeight w x) := by
  rw [IsBipartiteMatchingLPPrimalOptimal]

@[simp, grind =] lemma isBipartiteMatchingLPPrimalOptimal_iff :
    IsBipartiteMatchingLPPrimalOptimal G w x ↔
      IsBipartiteMatchingLPFeasible G x ∧
        ∀ x', IsBipartiteMatchingLPFeasible G x' → matchingWeight w x' ≤ matchingWeight w x := by
  rw [isBipartiteMatchingLPPrimalOptimal_def]

lemma IsBipartiteMatchingLPPrimalOptimal.feasible
    (hx : IsBipartiteMatchingLPPrimalOptimal G w x) : IsBipartiteMatchingLPFeasible G x := hx.1

lemma IsBipartiteMatchingLPPrimalOptimal.weight_le
    (hx : IsBipartiteMatchingLPPrimalOptimal G w x) (hx' : IsBipartiteMatchingLPFeasible G x') :
    matchingWeight w x' ≤ matchingWeight w x := hx.2 x' hx'

lemma isBipartiteMatchingLPDualOptimal_def (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) :
    IsBipartiteMatchingLPDualOptimal G w yU yV =
      (IsBipartiteMatchingLPDualFeasible G w yU yV ∧
        ∀ yU' yV', IsBipartiteMatchingLPDualFeasible G w yU' yV' →
          dualCoverObj yU yV ≤ dualCoverObj yU' yV') := by
  rw [IsBipartiteMatchingLPDualOptimal]

@[simp, grind =] lemma isBipartiteMatchingLPDualOptimal_iff :
    IsBipartiteMatchingLPDualOptimal G w yU yV ↔
      IsBipartiteMatchingLPDualFeasible G w yU yV ∧
        ∀ yU' yV', IsBipartiteMatchingLPDualFeasible G w yU' yV' →
          dualCoverObj yU yV ≤ dualCoverObj yU' yV' := by
  rw [isBipartiteMatchingLPDualOptimal_def]

lemma IsBipartiteMatchingLPDualOptimal.feasible
    (hy : IsBipartiteMatchingLPDualOptimal G w yU yV) :
    IsBipartiteMatchingLPDualFeasible G w yU yV := hy.1

lemma IsBipartiteMatchingLPDualOptimal.le_obj
    (hy : IsBipartiteMatchingLPDualOptimal G w yU yV)
    (hy' : IsBipartiteMatchingLPDualFeasible G w yU' yV') :
    dualCoverObj yU yV ≤ dualCoverObj yU' yV' := hy.2 yU' yV' hy'
end

/-- Exact primal–dual objective gap identity for the general bipartite matching LP. -/
theorem bipartiteMatchingLP_dualObj_sub_primalObj_eq {G : SimpleGraph (U ⊕ V)}
    (w x : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) :
    dualCoverObj yU yV - matchingWeight w x =
      matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2 - w e) x +
        (∑ u : U, (1 - leftIncidentSum G x u) * yU u +
          ∑ v : V, (1 - rightIncidentSum G x v) * yV v) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have h1 : matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2 - w e) x =
      matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2) x - matchingWeight w x := by
    simp only [matchingWeight_eq_sum, sub_mul, Finset.sum_sub_distrib]
  have h2 := matchingWeight_add_eq yU yV x
  have hL : ∑ u : U, (1 - leftIncidentSum G x u) * yU u =
      ∑ u : U, yU u - ∑ u : U, leftIncidentSum G x u * yU u := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  have hR : ∑ v : V, (1 - rightIncidentSum G x v) * yV v =
      ∑ v : V, yV v - ∑ v : V, rightIncidentSum G x v * yV v := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [dualCoverObj_def, h1, h2, hL, hR]; ring

/-- **Weak LP duality for general bipartite matching**. -/
theorem bipartiteMatchingLP_weak_duality {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ}
    {yU : U → ℝ} {yV : V → ℝ} (hx : IsBipartiteMatchingLPFeasible G x)
    (hy : IsBipartiteMatchingLPDualFeasible G w yU yV) :
    matchingWeight w x ≤ dualCoverObj yU yV := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have hgap := bipartiteMatchingLP_dualObj_sub_primalObj_eq w x yU yV
  have ht1 : 0 ≤ matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2 - w e) x := by
    rw [matchingWeight_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.mpr (hy.le_add e)) (hx.nonneg e)
  have ht2 : 0 ≤ ∑ u : U, (1 - leftIncidentSum G x u) * yU u :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (sub_nonneg.mpr (hx.sum_left_le u)) (hy.nonneg_left u)
  have ht3 : 0 ≤ ∑ v : V, (1 - rightIncidentSum G x v) * yV v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sub_nonneg.mpr (hx.sum_right_le v)) (hy.nonneg_right v)
  linarith

/-- **Complementary slackness for general bipartite matching**. -/
theorem bipartiteMatchingLP_complementary_slackness_iff {G : SimpleGraph (U ⊕ V)}
    {w x : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hx : IsBipartiteMatchingLPFeasible G x)
    (hy : IsBipartiteMatchingLPDualFeasible G w yU yV) :
    matchingWeight w x = dualCoverObj yU yV ↔
      (∀ e : BipartiteEdge G, (yU e.val.1 + yV e.val.2 - w e) * x e = 0) ∧
        (∀ u, (1 - leftIncidentSum G x u) * yU u = 0) ∧
        (∀ v, (1 - rightIncidentSum G x v) * yV v = 0) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have ht1 : 0 ≤ matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2 - w e) x := by
    rw [matchingWeight_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.mpr (hy.le_add e)) (hx.nonneg e)
  have ht2 : 0 ≤ ∑ u : U, (1 - leftIncidentSum G x u) * yU u :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (sub_nonneg.mpr (hx.sum_left_le u)) (hy.nonneg_left u)
  have ht3 : 0 ≤ ∑ v : V, (1 - rightIncidentSum G x v) * yV v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sub_nonneg.mpr (hx.sum_right_le v)) (hy.nonneg_right v)
  rw [eq_comm, ← sub_eq_zero, bipartiteMatchingLP_dualObj_sub_primalObj_eq,
    add_eq_zero_iff_of_nonneg ht1 (add_nonneg ht2 ht3),
    add_eq_zero_iff_of_nonneg ht2 ht3, matchingWeight_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (sub_nonneg.mpr (hy.le_add e)) (hx.nonneg e),
    Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      mul_nonneg (sub_nonneg.mpr (hx.sum_left_le u)) (hy.nonneg_left u),
    Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      mul_nonneg (sub_nonneg.mpr (hx.sum_right_le v)) (hy.nonneg_right v)]
  simp

/-- Primal feasibility, dual feasibility, and zero duality gap imply primal optimality. -/
theorem isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness
    {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hx : IsBipartiteMatchingLPFeasible G x) (hy : IsBipartiteMatchingLPDualFeasible G w yU yV)
    (heq : matchingWeight w x = dualCoverObj yU yV) : IsBipartiteMatchingLPPrimalOptimal G w x :=
  isBipartiteMatchingLPPrimalOptimal_iff.mpr
    ⟨hx, fun _ hx' ↦ (bipartiteMatchingLP_weak_duality hx' hy).trans_eq heq.symm⟩

/-- Primal feasibility, dual feasibility, and zero duality gap imply dual optimality. -/
theorem isBipartiteMatchingLPDualOptimal_of_complementary_slackness
    {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hx : IsBipartiteMatchingLPFeasible G x) (hy : IsBipartiteMatchingLPDualFeasible G w yU yV)
    (heq : matchingWeight w x = dualCoverObj yU yV) : IsBipartiteMatchingLPDualOptimal G w yU yV :=
  isBipartiteMatchingLPDualOptimal_iff.mpr
    ⟨hy, fun _ _ hy' ↦ heq.symm.trans_le (bipartiteMatchingLP_weak_duality hx hy')⟩

/-- The indicator vector of any matching subgraph is feasible for the bipartite matching LP. -/
theorem isBipartiteMatchingLPFeasible_matchingIndicator {G : SimpleGraph (U ⊕ V)}
    {M : G.Subgraph} (hM : M.IsMatching) :
    IsBipartiteMatchingLPFeasible G (matchingIndicator G M) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  rw [isBipartiteMatchingLPFeasible_iff_sum_edge]
  refine ⟨matchingIndicator_nonneg G M, fun u ↦ ?_, fun v ↦ ?_⟩
  · refine sum_ite_matchingIndicator_le_one M (fun e ↦ e.val.1 = u) fun e₁ e₂ h1 h2 m1 m2 ↦ ?_
    have heqv := hM.eq_of_adj_left (h1 ▸ matchingIndicator_eq_one_iff.mp m1)
      (h2 ▸ matchingIndicator_eq_one_iff.mp m2)
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) (Sum.inr.inj heqv))
  · refine sum_ite_matchingIndicator_le_one M (fun e ↦ e.val.2 = v) fun e₁ e₂ h1 h2 m1 m2 ↦ ?_
    have hequ := hM.eq_of_adj_right (h1 ▸ matchingIndicator_eq_one_iff.mp m1)
      (h2 ▸ matchingIndicator_eq_one_iff.mp m2)
    exact Subtype.ext (Prod.ext (Sum.inl.inj hequ) (h1.trans h2.symm))

/-- Any feasible vector `x` reconstructs a valid matching subgraph on `{e | x e = 1}`. -/
theorem isMatching_matchingSubgraphOfIndicator {G : SimpleGraph (U ⊕ V)}
    {x : BipartiteEdge G → ℝ} (hx : IsBipartiteMatchingLPFeasible G x) :
    (matchingSubgraphOfIndicator G x).IsMatching := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  rintro (u | v) ha
  · obtain ⟨v, hv, hxv⟩ := (mem_verts_matchingSubgraphOfIndicator_inl_iff x u).mp ha
    refine ⟨.inr v, (matchingSubgraphOfIndicator_adj_inl_inr_iff x u v).mpr ⟨hv, hxv⟩, ?_⟩
    rintro (u' | v') hadj
    · exact absurd hadj (matchingSubgraphOfIndicator_adj_inl_inl _ _ _)
    · obtain ⟨hv', hxv'⟩ := (matchingSubgraphOfIndicator_adj_inl_inr_iff x u v').mp hadj
      congr 1; by_contra hne
      have hne_e : (⟨(u, v), hv⟩ : BipartiteEdge G) ≠ ⟨(u, v'), hv'⟩ :=
        fun h ↦ hne (congrArg (fun z : BipartiteEdge G ↦ z.val.2) h).symm
      have hpair : ∑ e ∈ ({⟨(u, v), hv⟩, ⟨(u, v'), hv'⟩} : Finset (BipartiteEdge G)),
          (if e.val.1 = u then x e else 0) ≤ leftIncidentSum G x u := by
        rw [leftIncidentSum_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ by
          split_ifs <;> [exact hx.nonneg e; exact le_rfl]
      rw [Finset.sum_pair hne_e, ite_eq_left rfl, ite_eq_left rfl, hxv, hxv'] at hpair
      linarith [hx.sum_left_le u]
  · obtain ⟨u, hu, hxu⟩ := (mem_verts_matchingSubgraphOfIndicator_inr_iff x v).mp ha
    refine ⟨.inl u, (matchingSubgraphOfIndicator_adj_inr_inl_iff x v u).mpr ⟨hu, hxu⟩, ?_⟩
    rintro (u' | v') hadj
    · obtain ⟨hu', hxu'⟩ := (matchingSubgraphOfIndicator_adj_inr_inl_iff x v u').mp hadj
      congr 1; by_contra hne
      have hne_e : (⟨(u, v), hu⟩ : BipartiteEdge G) ≠ ⟨(u', v), hu'⟩ :=
        fun h ↦ hne (congrArg (fun z : BipartiteEdge G ↦ z.val.1) h).symm
      have hpair : ∑ e ∈ ({⟨(u, v), hu⟩, ⟨(u', v), hu'⟩} : Finset (BipartiteEdge G)),
          (if e.val.2 = v then x e else 0) ≤ rightIncidentSum G x v := by
        rw [rightIncidentSum_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ by
          split_ifs <;> [exact hx.nonneg e; exact le_rfl]
      rw [Finset.sum_pair hne_e, ite_eq_left rfl, ite_eq_left rfl, hxu, hxu'] at hpair
      linarith [hx.sum_right_le v]
    · exact absurd hadj (matchingSubgraphOfIndicator_adj_inr_inr _ _ _)

/-- Binary feasible vectors of the bipartite matching LP are matching indicator vectors. -/
theorem isBipartiteMatchingLPFeasible_binary_iff_exists_matchingIndicator
    {G : SimpleGraph (U ⊕ V)} {x : BipartiteEdge G → ℝ} :
    (IsBipartiteMatchingLPFeasible G x ∧ ∀ e, x e = 0 ∨ x e = 1) ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ matchingIndicator G M = x := by
  refine ⟨fun ⟨hx, hbin⟩ ↦ ⟨matchingSubgraphOfIndicator G x,
      isMatching_matchingSubgraphOfIndicator hx,
      matchingIndicator_matchingSubgraphOfIndicator hbin⟩, ?_⟩
  rintro ⟨M, hM, rfl⟩
  exact ⟨isBipartiteMatchingLPFeasible_matchingIndicator hM, matchingIndicator_zero_or_one G M⟩

/-- Equivalence between matching subgraphs of `G` and `{0, 1}` feasible primal points. -/
noncomputable def matchingSubgraphEquivBinaryFeasible {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    {M : G.Subgraph // M.IsMatching} ≃
      {x : BipartiteEdge G → ℝ // IsBipartiteMatchingLPFeasible G x ∧ ∀ e, x e = 0 ∨ x e = 1} where
  toFun M := ⟨matchingIndicator G M.val,
    isBipartiteMatchingLPFeasible_matchingIndicator M.property, matchingIndicator_zero_or_one G
        M.val⟩
  invFun x := ⟨matchingSubgraphOfIndicator G x.val, isMatching_matchingSubgraphOfIndicator
      x.property.1⟩
  left_inv M := Subtype.ext (matchingSubgraphOfIndicator_matchingIndicator hG M.property)
  right_inv x := Subtype.ext (matchingIndicator_matchingSubgraphOfIndicator x.property.2)

@[simp] lemma matchingSubgraphEquivBinaryFeasible_apply {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (M : {M : G.Subgraph // M.IsMatching}) :
    (matchingSubgraphEquivBinaryFeasible hG M).val = matchingIndicator G M.val := by
  rw [matchingSubgraphEquivBinaryFeasible]; rfl

@[simp] lemma matchingSubgraphEquivBinaryFeasible_symm_apply {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (x : {x : BipartiteEdge G → ℝ //
      IsBipartiteMatchingLPFeasible G x ∧ ∀ e, x e = 0 ∨ x e = 1}) :
    ((matchingSubgraphEquivBinaryFeasible hG).symm x).val =
      matchingSubgraphOfIndicator G x.val := by rw [matchingSubgraphEquivBinaryFeasible]; rfl

private lemma generalMatchingFeasible_eq_box_inter
    (G : SimpleGraph (U ⊕ V)) [Fintype (BipartiteEdge G)] :
    {x : BipartiteEdge G → ℝ | IsBipartiteMatchingLPFeasible G x} =
      {x : BipartiteEdge G → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤
          (bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        (bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
          (fun _ ↦ ((1 : ℤ) : ℝ))} := by
  ext x
  simp only [Set.mem_ofPred_eq, isBipartiteMatchingLPFeasible_iff, Pi.le_def, Int.cast_zero,
    Int.cast_one, Sum.forall, bipartiteIncidenceMatrix_map_mulVec_inl,
    bipartiteIncidenceMatrix_map_mulVec_inr]
  refine ⟨fun ⟨hnn, hL, hR⟩ ↦
      ⟨hnn, fun e ↦ (apply_le_leftIncidentSum hnn e).trans (hL e.val.1),
        ⟨fun u ↦ leftIncidentSum_nonneg hnn u, fun v ↦ rightIncidentSum_nonneg hnn v⟩, hL, hR⟩,
    fun ⟨hnn, _, ⟨_, _⟩, hL, hR⟩ ↦ ⟨hnn, hL, hR⟩⟩

/-- **Integer-hull exactness for the general bipartite matching polytope.** -/
theorem integerHull_bipartiteMatchingLP_eq (G : SimpleGraph (U ⊕ V)) :
    integerHull {x : BipartiteEdge G → ℝ | IsBipartiteMatchingLPFeasible G x} =
      {x : BipartiteEdge G → ℝ | IsBipartiteMatchingLPFeasible G x} := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  rw [generalMatchingFeasible_eq_box_inter]
  exact (isTotallyUnimodular_bipartiteIncidenceMatrix G).integerHull_box_inter_eq 0 1 0 1

private noncomputable def generalDualMatrix (G : SimpleGraph (U ⊕ V)) :
    Matrix (BipartiteEdge G) (U ⊕ V) ℝ :=
  ((bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ))ᵀ

private lemma generalDual_isIneqPrimalFeasible_iff {G : SimpleGraph (U ⊕ V)}
    {w : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible (generalDualMatrix G) w (Sum.elim yU yV) ↔
      IsBipartiteMatchingLPDualFeasible G w yU yV := by
  simp only [LinearProgramming.isIneqPrimalFeasible_iff, isBipartiteMatchingLPDualFeasible_iff,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, generalDualMatrix,
    bipartiteIncidenceMatrix_map_transpose_mulVec]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma generalPrimal_isIneqDualFeasible_iff {G : SimpleGraph (U ⊕ V)}
    [Fintype (BipartiteEdge G)] {x : BipartiteEdge G → ℝ} :
    LinearProgramming.IsIneqDualFeasible (generalDualMatrix G) (1 : U ⊕ V → ℝ) x ↔
      IsBipartiteMatchingLPFeasible G x := by
  simp only [LinearProgramming.isIneqDualFeasible_iff, isBipartiteMatchingLPFeasible_iff,
    generalDualMatrix, Matrix.transpose_transpose, Sum.forall,
    bipartiteIncidenceMatrix_map_mulVec_inl, bipartiteIncidenceMatrix_map_mulVec_inr, Pi.one_apply]
  exact ⟨fun ⟨⟨hL, hR⟩, hnn⟩ ↦ ⟨hnn, hL, hR⟩, fun ⟨hnn, hL, hR⟩ ↦ ⟨⟨hL, hR⟩, hnn⟩⟩

/-- **Strong LP duality for general bipartite matching**. -/
theorem exists_isBipartiteMatchingLPPrimalOptimal_and_dualOptimal
    (G : SimpleGraph (U ⊕ V)) (w : BipartiteEdge G → ℝ) :
    ∃ (x : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ),
      IsBipartiteMatchingLPPrimalOptimal G w x ∧ IsBipartiteMatchingLPDualOptimal G w yU yV ∧
      matchingWeight w x = dualCoverObj yU yV := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let W : ℝ := ∑ e : BipartiteEdge G, max (w e) 0
  have hP_feas : ∃ z : U ⊕ V → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (generalDualMatrix G) w z := by
    refine ⟨Sum.elim (fun _ ↦ W) 0, fun e ↦ ?_, Sum.rec (fun _ ↦ ?_) (fun _ ↦ le_rfl)⟩
    · rw [generalDualMatrix, bipartiteIncidenceMatrix_map_transpose_mulVec, Pi.zero_apply,
        add_zero]
      exact (le_max_left (w e) 0).trans
        (Finset.single_le_sum (fun _ _ ↦ le_max_right _ 0) (Finset.mem_univ e))
    · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
  have hD_feas : ∃ x : BipartiteEdge G → ℝ,
      LinearProgramming.IsIneqDualFeasible (generalDualMatrix G) (1 : U ⊕ V → ℝ) x :=
    ⟨0, generalPrimal_isIneqDualFeasible_iff.mpr (isBipartiteMatchingLPFeasible_zero G)⟩
  obtain ⟨z, x, hz, hx, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP_feas hD_feas
  let yU : U → ℝ := fun u ↦ z (.inl u); let yV : V → ℝ := fun v ↦ z (.inr v)
  have hz_eq : Sum.elim yU yV = z := Sum.elim_comp_inl_inr z
  rw [← hz_eq] at hz hEq
  have hx_feas := generalPrimal_isIneqDualFeasible_iff.mp hx.isIneqDualFeasible
  have hy_feas := generalDual_isIneqPrimalFeasible_iff.mp hz.isIneqPrimalFeasible
  have hobj : matchingWeight w x = dualCoverObj yU yV := by
    rw [matchingWeight_eq_dotProduct, dualCoverObj_eq_dotProduct, hEq]
  exact ⟨x, yU, yV,
    isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness hx_feas hy_feas hobj,
    isBipartiteMatchingLPDualOptimal_of_complementary_slackness hx_feas hy_feas hobj, hobj⟩

/-- Every dual optimal solution admits a primal optimal solution with equal objective value. -/
theorem exists_isBipartiteMatchingLPPrimalOptimal_of_dualOptimal
    {G : SimpleGraph (U ⊕ V)} {w : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hy : IsBipartiteMatchingLPDualOptimal G w yU yV) :
    ∃ x : BipartiteEdge G → ℝ,
      IsBipartiteMatchingLPPrimalOptimal G w x ∧ matchingWeight w x = dualCoverObj yU yV := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have hz : LinearProgramming.IsIneqPrimalOptimal
      (generalDualMatrix G) w (1 : U ⊕ V → ℝ) (Sum.elim yU yV) := by
    refine ⟨generalDual_isIneqPrimalFeasible_iff.mpr hy.feasible, fun z' hz' ↦ ?_⟩
    have hz'_eq : Sum.elim (z' ∘ Sum.inl) (z' ∘ Sum.inr) = z' := Sum.elim_comp_inl_inr z'
    rw [← hz'_eq] at hz' ⊢; rw [← dualCoverObj_eq_dotProduct, ← dualCoverObj_eq_dotProduct]
    exact hy.le_obj (generalDual_isIneqPrimalFeasible_iff.mp hz')
  obtain ⟨x, hx, hEq⟩ := LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hz
  have hx_feas := generalPrimal_isIneqDualFeasible_iff.mp hx.isIneqDualFeasible
  have hobj : matchingWeight w x = dualCoverObj yU yV := by
    rw [matchingWeight_eq_dotProduct, dualCoverObj_eq_dotProduct, hEq]
  exact ⟨x, isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness
    hx_feas hy.feasible hobj, hobj⟩

/-- Every primal optimal solution admits a dual optimal solution with equal objective value. -/
theorem exists_isBipartiteMatchingLPDualOptimal_of_primalOptimal
    {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ}
    (hx : IsBipartiteMatchingLPPrimalOptimal G w x) :
    ∃ (yU : U → ℝ) (yV : V → ℝ),
      IsBipartiteMatchingLPDualOptimal G w yU yV ∧ matchingWeight w x = dualCoverObj yU yV := by
  obtain ⟨x₀, yU, yV, hx₀, hy, hEq⟩ :=
    exists_isBipartiteMatchingLPPrimalOptimal_and_dualOptimal G w
  exact ⟨yU, yV, hy,
    (le_antisymm (hx₀.weight_le hx.feasible) (hx.weight_le hx₀.feasible)).trans hEq⟩

/-- **Primal integrality and matching attainment for the general bipartite matching LP.** -/
theorem exists_isBipartiteMatchingLPPrimalOptimal_indicator
    (G : SimpleGraph (U ⊕ V)) (w : BipartiteEdge G → ℝ) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      IsBipartiteMatchingLPPrimalOptimal G w (matchingIndicator G M) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  obtain ⟨x₀, _, _, hx₀, _, _⟩ := exists_isBipartiteMatchingLPPrimalOptimal_and_dualOptimal G w
  obtain ⟨z, hz_feas, hbin, hopt⟩ := exists_binary_optimal_of_integerHull
    (integerHull_bipartiteMatchingLP_eq G) (fun x hx e ↦ ⟨hx.nonneg e, hx.le_one e⟩)
    hx₀.feasible hx₀.2
  obtain ⟨M, hM, hMeq⟩ :=
    isBipartiteMatchingLPFeasible_binary_iff_exists_matchingIndicator.mp ⟨hz_feas, hbin⟩
  exact ⟨M, hM, isBipartiteMatchingLPPrimalOptimal_iff.mpr ⟨hMeq ▸ hz_feas, hMeq ▸ hopt⟩⟩

/-- Any bounded real dual cover `(yU, yV)` for integer edge weights `wZ` dominates an integer
dual cover `(yUZ, yVZ)` obeying the same integer box bounds. -/
theorem exists_int_bipartiteDual_of_bounded {G : SimpleGraph (U ⊕ V)}
    (wZ : BipartiteEdge G → ℤ) (ℓU uU : U → ℤ) (ℓV uV : V → ℤ) {yU : U → ℝ} {yV : V → ℝ}
    (hbU : ∀ u, (ℓU u : ℝ) ≤ yU u ∧ yU u ≤ (uU u : ℝ))
    (hbV : ∀ v, (ℓV v : ℝ) ≤ yV v ∧ yV v ≤ (uV v : ℝ))
    (hcov : ∀ e : BipartiteEdge G, (wZ e : ℝ) ≤ yU e.val.1 + yV e.val.2) :
    ∃ (yUZ : U → ℤ) (yVZ : V → ℤ),
      (∀ u, ℓU u ≤ yUZ u ∧ yUZ u ≤ uU u) ∧ (∀ v, ℓV v ≤ yVZ v ∧ yVZ v ≤ uV v) ∧
      (∀ e : BipartiteEdge G, wZ e ≤ yUZ e.val.1 + yVZ e.val.2) ∧
      dualCoverObj (fun u ↦ (yUZ u : ℝ)) (fun v ↦ (yVZ v : ℝ)) ≤ dualCoverObj yU yV := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let pos : BipartiteEdge G → Option (U ⊕ V) := fun e ↦ some (.inr e.val.2)
  let neg : BipartiteEdge G → Option (U ⊕ V) := fun e ↦ some (.inl e.val.1)
  let c : BipartiteEdge G → ℤ := fun e ↦ -wZ e
  let ℓ : U ⊕ V → ℤ := Sum.elim ℓU (-uV); let uB : U ⊕ V → ℤ := Sum.elim uU (-ℓV)
  let P : Set (U ⊕ V → ℝ) := Matrix.differencePolyhedron pos neg (fun e ↦ (c e : ℝ))
    (fun r ↦ (ℓ r : ℝ)) (fun r ↦ (uB r : ℝ))
  let z : U ⊕ V → ℝ := Sum.elim yU (-yV)
  have hz_mem : z ∈ P := by
    rw [Matrix.mem_differencePolyhedron_iff]
    refine ⟨Sum.rec (fun u ↦ by simpa [z, ℓ, uB] using hbU u)
      (fun v ↦ by
        simp only [z, ℓ, uB, Sum.elim_inr, Pi.neg_apply, Int.cast_neg, neg_le_neg_iff]
        exact ⟨(hbV v).2, (hbV v).1⟩), fun e ↦ ?_⟩
    simp only [pos, neg, z, c, Matrix.evalOption_some, Sum.elim_inr, Sum.elim_inl,
      Pi.neg_apply, Int.cast_neg]; linarith [hcov e]
  let objVec : U ⊕ V → ℝ := Sum.elim 1 (-1)
  have hobj_eq (z' : U ⊕ V → ℝ) :
      objVec ⬝ᵥ z' = dualCoverObj (fun u ↦ z' (.inl u)) (fun v ↦ -z' (.inr v)) := by
    simp only [objVec, dualCoverObj_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.one_apply, Pi.neg_apply, one_mul, neg_mul, Finset.sum_neg_distrib]
  obtain ⟨zInt, ⟨hzInt_P, hzInt_Z⟩, hle⟩ := exists_mem_inter_intPoints_dotProduct_le
    (c := objVec) (Matrix.mem_convexHull_int_differencePolyhedron hz_mem)
  choose ζ hζ using mem_intPoints_iff.mp hzInt_Z
  rw [Matrix.mem_differencePolyhedron_iff] at hzInt_P
  let yUZ : U → ℤ := fun u ↦ ζ (.inl u); let yVZ : V → ℤ := fun v ↦ -ζ (.inr v)
  refine ⟨yUZ, yVZ, fun u ↦ ?_, fun v ↦ ?_, fun e ↦ ?_, ?_⟩
  · have hu := hzInt_P.1 (.inl u)
    simp only [ℓ, uB, Sum.elim_inl, ← hζ (.inl u), Int.cast_le] at hu; exact hu
  · have hv := hzInt_P.1 (.inr v)
    simp only [ℓ, uB, Sum.elim_inr, Pi.neg_apply, Int.cast_neg, ← hζ (.inr v)] at hv
    have hvZ : -uV v ≤ ζ (.inr v) ∧ ζ (.inr v) ≤ -ℓV v := by exact_mod_cast hv
    exact ⟨by dsimp [yVZ]; omega, by dsimp [yVZ]; omega⟩
  · have he := hzInt_P.2 e
    simp only [pos, neg, c, Matrix.evalOption_some, ← hζ (.inl e.val.1),
      ← hζ (.inr e.val.2), Int.cast_neg] at he
    have heZ : ζ (.inr e.val.2) - ζ (.inl e.val.1) ≤ -wZ e := by exact_mod_cast he
    dsimp [yUZ, yVZ]; omega
  · have h1 : dualCoverObj (fun u ↦ (yUZ u : ℝ)) (fun v ↦ (yVZ v : ℝ)) = objVec ⬝ᵥ zInt := by
      rw [hobj_eq]; congr 1 <;> ext r <;> [exact hζ (.inl r); simp [yVZ, hζ (.inr r)]]
    have h2 : objVec ⬝ᵥ z = dualCoverObj yU yV := by rw [hobj_eq]; simp [z]
    rw [h1]; exact hle.trans_eq h2

/-- **Dual integrality for the general bipartite matching LP (integer weights).** -/
theorem exists_int_isBipartiteMatchingLPDualOptimal
    (G : SimpleGraph (U ⊕ V)) (wZ : BipartiteEdge G → ℤ) :
    ∃ (yU : U → ℤ) (yV : V → ℤ),
      IsBipartiteMatchingLPDualOptimal G (fun e ↦ (wZ e : ℝ))
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let w : BipartiteEdge G → ℝ := fun e ↦ (wZ e : ℝ)
  obtain ⟨_, yU₀, yV₀, _, hy₀, _⟩ := exists_isBipartiteMatchingLPPrimalOptimal_and_dualOptimal G w
  let Wmax : ℤ := (Finset.univ.sup (fun e : BipartiteEdge G ↦ (wZ e).natAbs) : ℕ)
  have hWmax_nonneg : (0 : ℝ) ≤ (Wmax : ℝ) := by exact_mod_cast Nat.cast_nonneg _
  have hWmax_ge : ∀ e : BipartiteEdge G, w e ≤ (Wmax : ℝ) := fun e ↦ by
    have h1 := Finset.le_sup (f := fun e : BipartiteEdge G ↦ (wZ e).natAbs) (Finset.mem_univ e)
    dsimp [w, Wmax]; exact_mod_cast Int.le_natAbs.trans (Int.ofNat_le.mpr h1)
  let yU₁ : U → ℝ := fun u ↦ min (yU₀ u) (Wmax : ℝ)
  let yV₁ : V → ℝ := fun v ↦ min (yV₀ v) (Wmax : ℝ)
  have hy₁_feas : IsBipartiteMatchingLPDualFeasible G w yU₁ yV₁ := by
    refine ⟨fun u ↦ le_min (hy₀.feasible.nonneg_left u) hWmax_nonneg,
      fun v ↦ le_min (hy₀.feasible.nonneg_right v) hWmax_nonneg, fun e ↦ ?_⟩
    have hW := hWmax_ge e
    have h0U := hy₀.feasible.nonneg_left e.val.1; have h0V := hy₀.feasible.nonneg_right e.val.2
    have hle := hy₀.feasible.le_add e
    rcases min_cases (yU₀ e.val.1) (Wmax : ℝ) with ⟨hU, _⟩ | ⟨hU, _⟩ <;>
      rcases min_cases (yV₀ e.val.2) (Wmax : ℝ) with ⟨hV, _⟩ | ⟨hV, _⟩ <;>
      dsimp [yU₁, yV₁] <;> rw [hU, hV] <;> linarith
  have hy₁_opt : IsBipartiteMatchingLPDualOptimal G w yU₁ yV₁ := by
    refine ⟨hy₁_feas, fun yU' yV' hy' ↦ ?_⟩
    have hle_obj : dualCoverObj yU₁ yV₁ ≤ dualCoverObj yU₀ yV₀ := by
      simp only [dualCoverObj_def]
      exact add_le_add (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
        (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
    exact hle_obj.trans (hy₀.le_obj hy')
  obtain ⟨yUZ, yVZ, hbU, hbV, hcov, hobj⟩ := exists_int_bipartiteDual_of_bounded wZ
    (fun _ ↦ 0) (fun _ ↦ Wmax) (fun _ ↦ 0) (fun _ ↦ Wmax)
    (fun u ↦ ⟨by rw [Int.cast_zero]; exact hy₁_feas.nonneg_left u, min_le_right _ _⟩)
    (fun v ↦ ⟨by rw [Int.cast_zero]; exact hy₁_feas.nonneg_right v, min_le_right _ _⟩)
    hy₁_feas.le_add
  refine ⟨yUZ, yVZ, ⟨fun u ↦ by dsimp; exact_mod_cast (hbU u).1,
    fun v ↦ by dsimp; exact_mod_cast (hbV v).1, fun e ↦ by dsimp; exact_mod_cast hcov e⟩,
    fun yU' yV' hy' ↦ hobj.trans (hy₁_opt.le_obj hy')⟩

/-- **Weighted König–Egerváry theorem (general bipartite matching).** -/
theorem exists_matching_and_int_dualOptimal (G : SimpleGraph (U ⊕ V))
    (wZ : BipartiteEdge G → ℤ) :
    ∃ (M : G.Subgraph) (yU : U → ℤ) (yV : V → ℤ),
      M.IsMatching ∧
      IsBipartiteMatchingLPPrimalOptimal G (fun e ↦ (wZ e : ℝ)) (matchingIndicator G M) ∧
      IsBipartiteMatchingLPDualOptimal G (fun e ↦ (wZ e : ℝ))
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) ∧
      matchingWeight (fun e ↦ (wZ e : ℝ)) (matchingIndicator G M) =
        dualCoverObj (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := by
  obtain ⟨M, hM, hP⟩ := exists_isBipartiteMatchingLPPrimalOptimal_indicator G (fun e ↦ (wZ e : ℝ))
  obtain ⟨yU, yV, hD⟩ := exists_int_isBipartiteMatchingLPDualOptimal G wZ
  obtain ⟨x₀, yU₀, yV₀, hx₀, hy₀, hEq⟩ :=
    exists_isBipartiteMatchingLPPrimalOptimal_and_dualOptimal G (fun e ↦ (wZ e : ℝ))
  have hPeq := le_antisymm (hx₀.weight_le hP.feasible) (hP.weight_le hx₀.feasible)
  have hDeq := le_antisymm (hD.le_obj hy₀.feasible) (hy₀.le_obj hD.feasible)
  exact ⟨M, yU, yV, hM, hP, hD, hPeq.trans (hEq.trans hDeq.symm)⟩

end GeneralFinite
end GeneralBipartiteMatchingLP

/-! ### 3. Concrete Witnesses on Complete Bipartite `K_{2, 2}` -/

section GeneralWitnesses

private def complete2Bool : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Bool
  | .inl _, .inr _ | .inr _, .inl _ => true
  | _, _ => false

private def diag2Bool : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Bool
  | .inl 0, .inr 0 | .inr 0, .inl 0 | .inl 1, .inr 1 | .inr 1, .inl 1 => true
  | _, _ => false

/-- Complete bipartite graph `K_{2, 2}` on `Fin 2 ⊕ Fin 2`. -/
def bipartiteWitnessComplete2 : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  SimpleGraph.fromRel (fun a b ↦ complete2Bool a b = true)

/-- Diagonal matching `{(0, 0), (1, 1)}` on `bipartiteWitnessComplete2`. -/
def bipartiteWitnessComplete2DiagMatching : bipartiteWitnessComplete2.Subgraph where
  verts := Set.univ
  Adj a b := diag2Bool a b = true
  adj_sub := by
    have h1 : ∀ a b : Fin 2 ⊕ Fin 2, diag2Bool a b = true → a ≠ b := by decide
    have h2 : ∀ a b : Fin 2 ⊕ Fin 2, diag2Bool a b = true →
        complete2Bool a b = true ∨ complete2Bool b a = true := by decide
    exact fun {a b} h ↦ ⟨h1 a b h, h2 a b h⟩
  edge_vert _ := Set.mem_univ _
  symm.symm := by
    have hs : ∀ a b : Fin 2 ⊕ Fin 2, diag2Bool a b = diag2Bool b a := by decide
    exact fun {a b} h ↦ (hs a b).symm ▸ h

private lemma diag2Matching_isMatching : bipartiteWitnessComplete2DiagMatching.IsMatching := by
  intro a _
  have huniq : ∀ a b c : Fin 2 ⊕ Fin 2,
      diag2Bool a b = true → diag2Bool a c = true → b = c := by decide
  rcases a with u | v <;> [fin_cases u; fin_cases v]
  · exact ⟨.inr 0, by simp [bipartiteWitnessComplete2DiagMatching, diag2Bool],
      fun b hb ↦ huniq (.inl 0) b (.inr 0) hb (by decide)⟩
  · exact ⟨.inr 1, by simp [bipartiteWitnessComplete2DiagMatching, diag2Bool],
      fun b hb ↦ huniq (.inl 1) b (.inr 1) hb (by decide)⟩
  · exact ⟨.inl 0, by simp [bipartiteWitnessComplete2DiagMatching, diag2Bool],
      fun b hb ↦ huniq (.inr 0) b (.inl 0) hb (by decide)⟩
  · exact ⟨.inl 1, by simp [bipartiteWitnessComplete2DiagMatching, diag2Bool],
      fun b hb ↦ huniq (.inr 1) b (.inl 1) hb (by decide)⟩

/-- Positive-weight Egerváry witness on `K_{2, 2}`: diagonal matching of weight `7` and integer
dual cover `yU = (3, 3), yV = (0, 1)`. -/
theorem bipartiteWitnessComplete2_primal_dual :
    let w : BipartiteEdge bipartiteWitnessComplete2 → ℝ :=
      fun e ↦ if e.val.1 = e.val.2 then (if e.val.1 = 0 then 3 else 4) else 2
    let x := matchingIndicator bipartiteWitnessComplete2 bipartiteWitnessComplete2DiagMatching
    let yU : Fin 2 → ℤ := ![3, 3]
    let yV : Fin 2 → ℤ := ![0, 1]
    IsBipartiteMatchingLPPrimalOptimal bipartiteWitnessComplete2 w x ∧
      IsBipartiteMatchingLPDualOptimal bipartiteWitnessComplete2 w
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) ∧
      matchingWeight w x = 7 := by
  intro w x yU yV
  have hx := isBipartiteMatchingLPFeasible_matchingIndicator diag2Matching_isMatching
  have hy : IsBipartiteMatchingLPDualFeasible bipartiteWitnessComplete2 w
      (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := by
    refine ⟨fun u ↦ by fin_cases u <;> norm_num [yU],
      fun v ↦ by fin_cases v <;> norm_num [yV], fun ⟨⟨u, v⟩, _⟩ ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [w, yU, yV] <;> norm_num
  have hwx : matchingWeight w x = 7 := by
    rw [matchingWeight_def]
    simp [w, x, matchingIndicator_def, bipartiteWitnessComplete2DiagMatching, diag2Bool,
      bipartiteWitnessComplete2, complete2Bool]; norm_num
  have hwy : dualCoverObj (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) = 7 := by
    simp [dualCoverObj_def, yU, yV]; norm_num
  have heq := hwx.trans hwy.symm
  exact ⟨isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness hx hy heq,
    isBipartiteMatchingLPDualOptimal_of_complementary_slackness hx hy heq, hwx⟩

/-- Fractional feasible point `(1/2, 1/2, 1/2, 1/2)` on `K_{2, 2}` strictly inside the matching
polytope and distinct from every matching indicator. -/
theorem bipartiteWitnessComplete2_fractional_not_indicator :
    let x : BipartiteEdge bipartiteWitnessComplete2 → ℝ := fun _ ↦ 1 / 2
    IsBipartiteMatchingLPFeasible bipartiteWitnessComplete2 x ∧
      ∀ M : bipartiteWitnessComplete2.Subgraph,
        matchingIndicator bipartiteWitnessComplete2 M ≠ x := by
  intro x
  refine ⟨⟨fun _ ↦ by norm_num [x], fun u ↦ ?_, fun v ↦ ?_⟩, fun M hMeq ↦ ?_⟩
  · fin_cases u <;> simp [leftIncidentSum_def, bipartiteWitnessComplete2, complete2Bool, x]
  · fin_cases v <;> simp [rightIncidentSum_def, bipartiteWitnessComplete2, complete2Bool, x]
  · have hadj : bipartiteWitnessComplete2.Adj (.inl 0) (.inr 0) := by
      simp [bipartiteWitnessComplete2, complete2Bool]
    have hval := congrFun hMeq ⟨(0, 0), hadj⟩
    rcases matchingIndicator_zero_or_one bipartiteWitnessComplete2 M ⟨(0, 0), hadj⟩ with h0 | h1 <;>
      simp [x] at hval <;> linarith

end GeneralWitnesses

end Optimization
