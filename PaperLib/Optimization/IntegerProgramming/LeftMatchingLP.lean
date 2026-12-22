module

public import PaperLib.Optimization.IntegerProgramming.BipartiteMatchingLP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Left-Perfect Bipartite Matching Linear Program and Dual Integrality

Develops primal–dual linear programming, complementary slackness, integer-hull exactness,
tight-edge dual slice bounds, and primal/dual integrality for maximum-weight left-perfect
(`U`-perfect) bipartite matching on `G : SimpleGraph (U ⊕ V)` under standard Lean axioms.

## Main declarations

- `Optimization.IsLeftPerfectMatching`, `Optimization.IsLeftPerfectMatchingLPFeasible`,
  `Optimization.IsLeftPerfectMatchingLPPrimalOptimal`,
  `Optimization.IsLeftPerfectMatchingLPDualFeasible`,
  `Optimization.IsLeftPerfectMatchingLPDualOptimal`.
- `Optimization.leftPerfectMatchingLP_weak_duality`,
  `Optimization.leftPerfectMatchingLP_complementary_slackness_iff`,
  `Optimization.leftPerfectMatchingSubgraphEquivBinaryFeasible`,
  `Optimization.integerHull_leftPerfectMatchingLP_eq`,
  `Optimization.exists_isLeftPerfectMatchingLPPrimalOptimal_and_dualOptimal`,
  `Optimization.exists_isLeftPerfectMatchingLPPrimalOptimal_indicator`.
- `Optimization.exists_bounded_isLeftPerfectMatchingLPDualOptimal`,
  `Optimization.exists_int_isLeftPerfectMatchingLPDualOptimal`,
  `Optimization.exists_leftPerfectMatching_and_int_dualOptimal`.
- `Optimization.witnessBipartiteGraph`, `Optimization.witnessNegWeights_leftPerfect_dual_witness`,
  `Optimization.witnessNegWeights_general_vs_leftPerfect_separation`,
  `Optimization.witnessPosWeights_primal_dual_witness`,
  `Optimization.witnessHalfFeasible_not_indicator`,
  `Optimization.not_exists_isLeftPerfectMatchingLPFeasible_fin3_fin2`,
  `Optimization.unboundedBelow_leftPerfectDual_fin3_fin2`.

## References

* Yuga Kanaya, Kenjiro Takazawa, *On the Equivalence of the Graph-Structural and
  Optimization-Based Characterizations of Popular Matchings*, arXiv:2508.00349 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization

/-! ### 1. Left-Perfect (`U`-Perfect) Bipartite Matching LP and Dual Integrality -/

section LeftPerfectBipartiteMatchingLP

section LeftPerfectDefs
variable {U V : Type*}

/-- A subgraph `M : G.Subgraph` is left-perfect (`U`-perfect) if `M.IsMatching` and every left
vertex `Sum.inl u` belongs to `M.verts`. -/
def IsLeftPerfectMatching (G : SimpleGraph (U ⊕ V)) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M.verts

/-- Dual feasibility for the left-perfect bipartite matching LP (`yU` free, `0 ≤ yV`, cover). -/
def IsLeftPerfectMatchingLPDualFeasible (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  (∀ v, 0 ≤ yV v) ∧ ∀ e : BipartiteEdge G, w e ≤ yU e.val.1 + yV e.val.2

section
variable {G : SimpleGraph (U ⊕ V)} {M : G.Subgraph} {w : BipartiteEdge G → ℝ}
  {yU : U → ℝ} {yV : V → ℝ}

lemma isLeftPerfectMatching_def (G : SimpleGraph (U ⊕ V)) (M : G.Subgraph) :
    IsLeftPerfectMatching G M = (M.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M.verts) := by
  rw [IsLeftPerfectMatching]

lemma isLeftPerfectMatching_iff :
    IsLeftPerfectMatching G M ↔ M.IsMatching ∧ ∀ u : U, Sum.inl u ∈ M.verts := by
  rw [isLeftPerfectMatching_def]

lemma IsLeftPerfectMatching.isMatching (hM : IsLeftPerfectMatching G M) : M.IsMatching := hM.1

lemma IsLeftPerfectMatching.inl_mem_verts (hM : IsLeftPerfectMatching G M) (u : U) :
    Sum.inl u ∈ M.verts := hM.2 u

lemma isLeftPerfectMatchingLPDualFeasible_def (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) :
    IsLeftPerfectMatchingLPDualFeasible G w yU yV =
      ((∀ v, 0 ≤ yV v) ∧ ∀ e : BipartiteEdge G, w e ≤ yU e.val.1 + yV e.val.2) := by
  rw [IsLeftPerfectMatchingLPDualFeasible]

lemma isLeftPerfectMatchingLPDualFeasible_iff :
    IsLeftPerfectMatchingLPDualFeasible G w yU yV ↔
      (∀ v, 0 ≤ yV v) ∧ ∀ e : BipartiteEdge G, w e ≤ yU e.val.1 + yV e.val.2 := by
  rw [isLeftPerfectMatchingLPDualFeasible_def]

lemma IsLeftPerfectMatchingLPDualFeasible.nonneg_right
    (hy : IsLeftPerfectMatchingLPDualFeasible G w yU yV) (v : V) : 0 ≤ yV v := hy.1 v

lemma IsLeftPerfectMatchingLPDualFeasible.le_add
    (hy : IsLeftPerfectMatchingLPDualFeasible G w yU yV) (e : BipartiteEdge G) :
    w e ≤ yU e.val.1 + yV e.val.2 := hy.2 e
end

end LeftPerfectDefs

section LeftPerfectFinite
variable {U V : Type*} [Fintype U] [Fintype V]

/-- Primal feasibility for the left-perfect bipartite matching LP (`0 ≤ x`, left sums `= 1`,
right sums `≤ 1`). -/
def IsLeftPerfectMatchingLPFeasible (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ u, leftIncidentSum G x u = 1) ∧ (∀ v, rightIncidentSum G x v ≤ 1)

/-- Primal optimality for the left-perfect bipartite matching LP. -/
def IsLeftPerfectMatchingLPPrimalOptimal (G : SimpleGraph (U ⊕ V))
    (w x : BipartiteEdge G → ℝ) : Prop :=
  IsLeftPerfectMatchingLPFeasible G x ∧
    ∀ x', IsLeftPerfectMatchingLPFeasible G x' → matchingWeight w x' ≤ matchingWeight w x

/-- Dual optimality for the left-perfect bipartite matching LP. -/
def IsLeftPerfectMatchingLPDualOptimal (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  IsLeftPerfectMatchingLPDualFeasible G w yU yV ∧
    ∀ yU' yV', IsLeftPerfectMatchingLPDualFeasible G w yU' yV' →
      dualCoverObj yU yV ≤ dualCoverObj yU' yV'

section
variable {G : SimpleGraph (U ⊕ V)} {w x x' : BipartiteEdge G → ℝ} {yU yU' : U → ℝ} {yV yV' : V → ℝ}

lemma isLeftPerfectMatchingLPFeasible_def (G : SimpleGraph (U ⊕ V)) (x : BipartiteEdge G → ℝ) :
    IsLeftPerfectMatchingLPFeasible G x =
      ((∀ e, 0 ≤ x e) ∧ (∀ u, leftIncidentSum G x u = 1) ∧
        (∀ v, rightIncidentSum G x v ≤ 1)) := by rw [IsLeftPerfectMatchingLPFeasible]

lemma isLeftPerfectMatchingLPFeasible_iff :
    IsLeftPerfectMatchingLPFeasible G x ↔
      (∀ e, 0 ≤ x e) ∧ (∀ u, leftIncidentSum G x u = 1) ∧
        (∀ v, rightIncidentSum G x v ≤ 1) := by rw [isLeftPerfectMatchingLPFeasible_def]

lemma IsLeftPerfectMatchingLPFeasible.nonneg (hx : IsLeftPerfectMatchingLPFeasible G x)
    (e : BipartiteEdge G) : 0 ≤ x e := hx.1 e

lemma IsLeftPerfectMatchingLPFeasible.sum_left_eq (hx : IsLeftPerfectMatchingLPFeasible G x)
    (u : U) : leftIncidentSum G x u = 1 := hx.2.1 u

lemma IsLeftPerfectMatchingLPFeasible.sum_right_le (hx : IsLeftPerfectMatchingLPFeasible G x)
    (v : V) : rightIncidentSum G x v ≤ 1 := hx.2.2 v

lemma IsLeftPerfectMatchingLPFeasible.to_isBipartiteMatchingLPFeasible
    (hx : IsLeftPerfectMatchingLPFeasible G x) : IsBipartiteMatchingLPFeasible G x :=
  isBipartiteMatchingLPFeasible_iff.mpr
    ⟨hx.nonneg, fun u ↦ (hx.sum_left_eq u).le, hx.sum_right_le⟩

lemma IsLeftPerfectMatchingLPFeasible.le_one (hx : IsLeftPerfectMatchingLPFeasible G x)
    (e : BipartiteEdge G) : x e ≤ 1 := hx.to_isBipartiteMatchingLPFeasible.le_one e

/-- Feasibility of the left-perfect bipartite matching LP forces `|U| ≤ |V|`. -/
theorem card_le_card_of_isLeftPerfectMatchingLPFeasible
    (hx : IsLeftPerfectMatchingLPFeasible G x) : Fintype.card U ≤ Fintype.card V := by
  have hle : (Fintype.card U : ℝ) ≤ (Fintype.card V : ℝ) := by
    calc (Fintype.card U : ℝ) = ∑ u : U, (1 : ℝ) := by simp
      _ = ∑ u : U, leftIncidentSum G x u := Finset.sum_congr rfl fun u _ ↦ (hx.sum_left_eq u).symm
      _ = ∑ v : V, rightIncidentSum G x v := sum_leftIncidentSum_eq_sum_rightIncidentSum G x
      _ ≤ ∑ v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hx.sum_right_le v
      _ = (Fintype.card V : ℝ) := by simp
  exact_mod_cast hle

lemma isLeftPerfectMatchingLPFeasible_iff_sum_edge [Fintype (BipartiteEdge G)]
    [DecidableEq U] [DecidableEq V] :
    IsLeftPerfectMatchingLPFeasible G x ↔
      (∀ e, 0 ≤ x e) ∧ (∀ u, (∑ e : BipartiteEdge G, if e.val.1 = u then x e else 0) = 1) ∧
        (∀ v, (∑ e : BipartiteEdge G, if e.val.2 = v then x e else 0) ≤ 1) := by
  simp only [isLeftPerfectMatchingLPFeasible_iff, leftIncidentSum_eq_sum, rightIncidentSum_eq_sum]

lemma isLeftPerfectMatchingLPPrimalOptimal_def (G : SimpleGraph (U ⊕ V))
    (w x : BipartiteEdge G → ℝ) :
    IsLeftPerfectMatchingLPPrimalOptimal G w x =
      (IsLeftPerfectMatchingLPFeasible G x ∧
        ∀ x', IsLeftPerfectMatchingLPFeasible G x' → matchingWeight w x' ≤ matchingWeight w x) := by
  rw [IsLeftPerfectMatchingLPPrimalOptimal]

lemma isLeftPerfectMatchingLPPrimalOptimal_iff :
    IsLeftPerfectMatchingLPPrimalOptimal G w x ↔
      IsLeftPerfectMatchingLPFeasible G x ∧
        ∀ x', IsLeftPerfectMatchingLPFeasible G x' → matchingWeight w x' ≤ matchingWeight w x := by
  rw [isLeftPerfectMatchingLPPrimalOptimal_def]

lemma IsLeftPerfectMatchingLPPrimalOptimal.feasible
    (hx : IsLeftPerfectMatchingLPPrimalOptimal G w x) : IsLeftPerfectMatchingLPFeasible G x := hx.1

lemma IsLeftPerfectMatchingLPPrimalOptimal.weight_le
    (hx : IsLeftPerfectMatchingLPPrimalOptimal G w x)
    (hx' : IsLeftPerfectMatchingLPFeasible G x') : matchingWeight w x' ≤ matchingWeight w x :=
  hx.2 x' hx'

lemma isLeftPerfectMatchingLPDualOptimal_def (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) :
    IsLeftPerfectMatchingLPDualOptimal G w yU yV =
      (IsLeftPerfectMatchingLPDualFeasible G w yU yV ∧
        ∀ yU' yV', IsLeftPerfectMatchingLPDualFeasible G w yU' yV' →
          dualCoverObj yU yV ≤ dualCoverObj yU' yV') := by
  rw [IsLeftPerfectMatchingLPDualOptimal]

lemma isLeftPerfectMatchingLPDualOptimal_iff :
    IsLeftPerfectMatchingLPDualOptimal G w yU yV ↔
      IsLeftPerfectMatchingLPDualFeasible G w yU yV ∧
        ∀ yU' yV', IsLeftPerfectMatchingLPDualFeasible G w yU' yV' →
          dualCoverObj yU yV ≤ dualCoverObj yU' yV' := by
  rw [isLeftPerfectMatchingLPDualOptimal_def]

lemma IsLeftPerfectMatchingLPDualOptimal.feasible
    (hy : IsLeftPerfectMatchingLPDualOptimal G w yU yV) :
    IsLeftPerfectMatchingLPDualFeasible G w yU yV := hy.1

lemma IsLeftPerfectMatchingLPDualOptimal.le_obj
    (hy : IsLeftPerfectMatchingLPDualOptimal G w yU yV)
    (hy' : IsLeftPerfectMatchingLPDualFeasible G w yU' yV') :
    dualCoverObj yU yV ≤ dualCoverObj yU' yV' := hy.2 yU' yV' hy'
end

/-- Exact primal–dual objective gap identity for the left-perfect bipartite matching LP. -/
theorem leftPerfectMatchingLP_dualObj_sub_primalObj_eq {G : SimpleGraph (U ⊕ V)}
    (w : BipartiteEdge G → ℝ) {x : BipartiteEdge G → ℝ} (hx : ∀ u, leftIncidentSum G x u = 1)
    (yU : U → ℝ) (yV : V → ℝ) :
    dualCoverObj yU yV - matchingWeight w x =
      matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2 - w e) x +
        ∑ v : V, (1 - rightIncidentSum G x v) * yV v := by
  have hgap := bipartiteMatchingLP_dualObj_sub_primalObj_eq w x yU yV
  have hL : ∑ u : U, (1 - leftIncidentSum G x u) * yU u = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by simp [hx u]
  rw [hgap, hL, zero_add]

/-- **Weak LP duality for left-perfect bipartite matching**. -/
theorem leftPerfectMatchingLP_weak_duality {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ}
    {yU : U → ℝ} {yV : V → ℝ} (hx : IsLeftPerfectMatchingLPFeasible G x)
    (hy : IsLeftPerfectMatchingLPDualFeasible G w yU yV) :
    matchingWeight w x ≤ dualCoverObj yU yV := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have hgap := leftPerfectMatchingLP_dualObj_sub_primalObj_eq w hx.sum_left_eq yU yV
  have ht1 : 0 ≤ matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2 - w e) x := by
    rw [matchingWeight_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.mpr (hy.le_add e)) (hx.nonneg e)
  have ht2 : 0 ≤ ∑ v : V, (1 - rightIncidentSum G x v) * yV v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sub_nonneg.mpr (hx.sum_right_le v)) (hy.nonneg_right v)
  linarith

/-- **Complementary slackness for left-perfect bipartite matching**. -/
theorem leftPerfectMatchingLP_complementary_slackness_iff {G : SimpleGraph (U ⊕ V)}
    {w x : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hx : IsLeftPerfectMatchingLPFeasible G x)
    (hy : IsLeftPerfectMatchingLPDualFeasible G w yU yV) :
    matchingWeight w x = dualCoverObj yU yV ↔
      (∀ e : BipartiteEdge G, (yU e.val.1 + yV e.val.2 - w e) * x e = 0) ∧
        (∀ v, (1 - rightIncidentSum G x v) * yV v = 0) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have ht1 : 0 ≤ matchingWeight (fun e ↦ yU e.val.1 + yV e.val.2 - w e) x := by
    rw [matchingWeight_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.mpr (hy.le_add e)) (hx.nonneg e)
  have ht2 : 0 ≤ ∑ v : V, (1 - rightIncidentSum G x v) * yV v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sub_nonneg.mpr (hx.sum_right_le v)) (hy.nonneg_right v)
  rw [eq_comm, ← sub_eq_zero, leftPerfectMatchingLP_dualObj_sub_primalObj_eq w hx.sum_left_eq,
    add_eq_zero_iff_of_nonneg ht1 ht2, matchingWeight_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (sub_nonneg.mpr (hy.le_add e)) (hx.nonneg e),
    Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      mul_nonneg (sub_nonneg.mpr (hx.sum_right_le v)) (hy.nonneg_right v)]
  simp

/-- Equal primal and dual objectives certify primal optimality for left-perfect matching. -/
theorem isLeftPerfectMatchingLPPrimalOptimal_of_complementary_slackness
    {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hx : IsLeftPerfectMatchingLPFeasible G x)
    (hy : IsLeftPerfectMatchingLPDualFeasible G w yU yV)
    (heq : matchingWeight w x = dualCoverObj yU yV) : IsLeftPerfectMatchingLPPrimalOptimal G w x :=
  isLeftPerfectMatchingLPPrimalOptimal_iff.mpr
    ⟨hx, fun _ hx' ↦ (leftPerfectMatchingLP_weak_duality hx' hy).trans_eq heq.symm⟩

/-- Equal primal and dual objectives certify dual optimality for left-perfect matching. -/
theorem isLeftPerfectMatchingLPDualOptimal_of_complementary_slackness
    {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hx : IsLeftPerfectMatchingLPFeasible G x)
    (hy : IsLeftPerfectMatchingLPDualFeasible G w yU yV)
    (heq : matchingWeight w x = dualCoverObj yU yV) :
    IsLeftPerfectMatchingLPDualOptimal G w yU yV :=
  isLeftPerfectMatchingLPDualOptimal_iff.mpr
    ⟨hy, fun _ _ hy' ↦ heq.symm.trans_le (leftPerfectMatchingLP_weak_duality hx hy')⟩

/-- The indicator vector of a left-perfect matching is feasible for the left-perfect LP. -/
theorem isLeftPerfectMatchingLPFeasible_matchingIndicator {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {M : G.Subgraph} (hM : IsLeftPerfectMatching G M) :
    IsLeftPerfectMatchingLPFeasible G (matchingIndicator G M) := by
  classical
  have hgen := isBipartiteMatchingLPFeasible_matchingIndicator hM.isMatching
  refine ⟨hgen.nonneg, fun u ↦ le_antisymm (hgen.sum_left_le u) ?_, hgen.sum_right_le⟩
  obtain ⟨w', hw', _⟩ := hM.isMatching (hM.inl_mem_verts u)
  rcases hG.mem_of_adj (M.adj_sub hw') with ⟨⟨u', hu'⟩, ⟨v, rfl⟩⟩ | ⟨⟨v, hv⟩, _⟩
  · cases Sum.inl.inj hu'
    have he1 : matchingIndicator G M ⟨(u, v), M.adj_sub hw'⟩ = 1 :=
      matchingIndicator_eq_one_iff.mpr hw'
    exact he1 ▸ apply_le_leftIncidentSum hgen.nonneg ⟨(u, v), M.adj_sub hw'⟩
  · cases hv

/-- A `{0, 1}` feasible vector of the left-perfect LP reconstructs a left-perfect matching. -/
theorem isLeftPerfectMatching_matchingSubgraphOfIndicator {G : SimpleGraph (U ⊕ V)}
    {x : BipartiteEdge G → ℝ} (hx : IsLeftPerfectMatchingLPFeasible G x)
    (hbin : ∀ e, x e = 0 ∨ x e = 1) :
    IsLeftPerfectMatching G (matchingSubgraphOfIndicator G x) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  refine ⟨isMatching_matchingSubgraphOfIndicator hx.to_isBipartiteMatchingLPFeasible, fun u ↦ ?_⟩
  by_contra hnot
  have h0 : leftIncidentSum G x u = 0 := by
    rw [leftIncidentSum_eq_sum]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with hu
    · refine (hbin e).elim id fun h1 ↦ False.elim (hnot
        ((mem_verts_matchingSubgraphOfIndicator_inl_iff x u).mpr ⟨e.val.2, hu ▸ e.property, ?_⟩))
      have he : (⟨(u, e.val.2), hu ▸ e.property⟩ : BipartiteEdge G) = e :=
        Subtype.ext (Prod.ext hu.symm rfl)
      rwa [he]
    · rfl
  linarith [hx.sum_left_eq u]

/-- Binary feasible vectors of the left-perfect LP are left-perfect matching indicators. -/
theorem isLeftPerfectMatchingLPFeasible_binary_iff_exists_matchingIndicator
    {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {x : BipartiteEdge G → ℝ} :
    (IsLeftPerfectMatchingLPFeasible G x ∧ ∀ e, x e = 0 ∨ x e = 1) ↔
      ∃ M : G.Subgraph, IsLeftPerfectMatching G M ∧ matchingIndicator G M = x := by
  refine ⟨fun ⟨hx, hbin⟩ ↦ ⟨matchingSubgraphOfIndicator G x,
      isLeftPerfectMatching_matchingSubgraphOfIndicator hx hbin,
      matchingIndicator_matchingSubgraphOfIndicator hbin⟩, ?_⟩
  rintro ⟨M, hM, rfl⟩
  exact ⟨isLeftPerfectMatchingLPFeasible_matchingIndicator hG hM, matchingIndicator_zero_or_one G M⟩

/-- Equivalence between left-perfect matching subgraphs and `{0, 1}` feasible points. -/
noncomputable def leftPerfectMatchingSubgraphEquivBinaryFeasible {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    {M : G.Subgraph // IsLeftPerfectMatching G M} ≃
      {x : BipartiteEdge G → ℝ //
        IsLeftPerfectMatchingLPFeasible G x ∧ ∀ e, x e = 0 ∨ x e = 1} where
  toFun M := ⟨matchingIndicator G M.val,
    isLeftPerfectMatchingLPFeasible_matchingIndicator hG M.property, matchingIndicator_zero_or_one
        G M.val⟩
  invFun x := ⟨matchingSubgraphOfIndicator G x.val,
    isLeftPerfectMatching_matchingSubgraphOfIndicator x.property.1 x.property.2⟩
  left_inv M := Subtype.ext (matchingSubgraphOfIndicator_matchingIndicator hG M.property.isMatching)
  right_inv x := Subtype.ext (matchingIndicator_matchingSubgraphOfIndicator x.property.2)

@[simp] lemma leftPerfectMatchingSubgraphEquivBinaryFeasible_apply {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (M : {M : G.Subgraph // IsLeftPerfectMatching G M}) :
    (leftPerfectMatchingSubgraphEquivBinaryFeasible hG M).val = matchingIndicator G M.val := by
  rw [leftPerfectMatchingSubgraphEquivBinaryFeasible]; rfl

@[simp] lemma leftPerfectMatchingSubgraphEquivBinaryFeasible_symm_apply
    {G : SimpleGraph (U ⊕ V)} (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (x : {x : BipartiteEdge G → ℝ //
      IsLeftPerfectMatchingLPFeasible G x ∧ ∀ e, x e = 0 ∨ x e = 1}) :
    ((leftPerfectMatchingSubgraphEquivBinaryFeasible hG).symm x).val =
      matchingSubgraphOfIndicator G x.val := by
  rw [leftPerfectMatchingSubgraphEquivBinaryFeasible]; rfl

private lemma leftPerfectMatchingFeasible_eq_box_inter
    (G : SimpleGraph (U ⊕ V)) [Fintype (BipartiteEdge G)] :
    {x : BipartiteEdge G → ℝ | IsLeftPerfectMatchingLPFeasible G x} =
      {x : BipartiteEdge G → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun r ↦ ((Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ (0 : ℤ)) r : ℤ) : ℝ)) ≤
          (bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        (bipartiteIncidenceMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
          (fun _ ↦ ((1 : ℤ) : ℝ))} := by
  ext x
  simp only [Set.mem_ofPred_eq, isLeftPerfectMatchingLPFeasible_iff, Pi.le_def, Int.cast_zero,
    Int.cast_one, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    bipartiteIncidenceMatrix_map_mulVec_inl, bipartiteIncidenceMatrix_map_mulVec_inr]
  refine ⟨fun ⟨hnn, hL, hR⟩ ↦
      ⟨hnn, fun e ↦ (apply_le_leftIncidentSum hnn e).trans (hL e.val.1).le,
        ⟨fun u ↦ (hL u).ge, fun v ↦ rightIncidentSum_nonneg hnn v⟩, fun u ↦ (hL u).le, hR⟩,
    fun ⟨hnn, _, ⟨hLge, _⟩, hLle, hR⟩ ↦ ⟨hnn, fun u ↦ le_antisymm (hLle u) (hLge u), hR⟩⟩

/-- **Integer-hull exactness for the left-perfect bipartite matching polytope.** -/
theorem integerHull_leftPerfectMatchingLP_eq (G : SimpleGraph (U ⊕ V)) :
    integerHull {x : BipartiteEdge G → ℝ | IsLeftPerfectMatchingLPFeasible G x} =
      {x : BipartiteEdge G → ℝ | IsLeftPerfectMatchingLPFeasible G x} := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  rw [leftPerfectMatchingFeasible_eq_box_inter]
  exact (isTotallyUnimodular_bipartiteIncidenceMatrix G).integerHull_box_inter_eq
    0 1 (Sum.elim 1 0) 1

private noncomputable def leftPerfectDualMatrix (G : SimpleGraph (U ⊕ V)) :
    Matrix (BipartiteEdge G) ((U ⊕ U) ⊕ V) ℝ :=
  let _ := Classical.decEq U; let _ := Classical.decEq V
  Matrix.of fun e r ↦
    match r with
    | .inl (.inl u) => if e.val.1 = u then 1 else 0
    | .inl (.inr u) => if e.val.1 = u then -1 else 0
    | .inr v => if e.val.2 = v then 1 else 0

private def leftPerfectDualCost (U V : Type*) : (U ⊕ U) ⊕ V → ℝ :=
  Sum.elim (Sum.elim 1 (-1)) 1

private lemma leftPerfectDualMatrix_mulVec (G : SimpleGraph (U ⊕ V))
    (z : (U ⊕ U) ⊕ V → ℝ) (e : BipartiteEdge G) :
    (leftPerfectDualMatrix G *ᵥ z) e =
      (z (.inl (.inl e.val.1)) - z (.inl (.inr e.val.1))) + z (.inr e.val.2) := by
  classical
  simp only [leftPerfectDualMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type]
  have h1 : (∑ u : U, (if e.val.1 = u then (1 : ℝ) else 0) * z (.inl (.inl u))) =
      z (.inl (.inl e.val.1)) := by
    rw [Finset.sum_eq_single e.val.1] <;> simp (config := { contextual := true }) [eq_comm]
  have h2 : (∑ u : U, (if e.val.1 = u then (-1 : ℝ) else 0) * z (.inl (.inr u))) =
      -z (.inl (.inr e.val.1)) := by
    rw [Finset.sum_eq_single e.val.1] <;> simp (config := { contextual := true }) [eq_comm]
  have h3 : (∑ v : V, (if e.val.2 = v then (1 : ℝ) else 0) * z (.inr v)) = z (.inr e.val.2) := by
    rw [Finset.sum_eq_single e.val.2] <;> simp (config := { contextual := true }) [eq_comm]
  rw [h1, h2, h3]; ring

private lemma leftPerfectDualCost_dotProduct (z : (U ⊕ U) ⊕ V → ℝ) :
    leftPerfectDualCost U V ⬝ᵥ z =
      dualCoverObj (fun u ↦ z (.inl (.inl u)) - z (.inl (.inr u))) (fun v ↦ z (.inr v)) := by
  simp only [leftPerfectDualCost, dualCoverObj_def, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply, one_mul, neg_mul,
    sub_eq_add_neg, Finset.sum_add_distrib]

private lemma leftPerfectPrimal_isIneqDualFeasible_iff {G : SimpleGraph (U ⊕ V)}
    [Fintype (BipartiteEdge G)] {x : BipartiteEdge G → ℝ} :
    LinearProgramming.IsIneqDualFeasible (leftPerfectDualMatrix G) (leftPerfectDualCost U V) x ↔
      IsLeftPerfectMatchingLPFeasible G x := by
  classical
  simp only [LinearProgramming.isIneqDualFeasible_iff, isLeftPerfectMatchingLPFeasible_iff,
    Sum.forall, leftPerfectDualCost, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, leftPerfectDualMatrix, Matrix.of_apply,
    leftIncidentSum_eq_sum, rightIncidentSum_eq_sum]
  constructor
  · rintro ⟨⟨⟨hUle, hUge⟩, hR⟩, hnn⟩
    refine ⟨hnn, fun u ↦ le_antisymm ?_ ?_, fun v ↦ ?_⟩
    · exact le_trans (Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp) (hUle u)
    · have h := neg_le_neg (hUge u); simp only [neg_neg, ← Finset.sum_neg_distrib] at h
      exact h.trans (Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp)
    · exact le_trans (Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp) (hR v)
  · rintro ⟨hnn, hL, hR⟩
    refine ⟨⟨⟨fun u ↦ (Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp).trans (hL u).le,
      fun u ↦ ?_⟩, fun v ↦ (Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp).trans (hR v)⟩,
      hnn⟩
    have h := neg_le_neg (hL u).ge; rw [← Finset.sum_neg_distrib] at h
    exact (Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp).trans h

/-- **Strong LP duality for left-perfect bipartite matching**. -/
theorem exists_isLeftPerfectMatchingLPPrimalOptimal_and_dualOptimal
    (G : SimpleGraph (U ⊕ V)) (w : BipartiteEdge G → ℝ)
    (hfeas : ∃ x, IsLeftPerfectMatchingLPFeasible G x) :
    ∃ (x : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ),
      IsLeftPerfectMatchingLPPrimalOptimal G w x ∧ IsLeftPerfectMatchingLPDualOptimal G w yU yV ∧
      matchingWeight w x = dualCoverObj yU yV := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let W : ℝ := ∑ e : BipartiteEdge G, max (w e) 0
  have hP_feas : ∃ z : (U ⊕ U) ⊕ V → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (leftPerfectDualMatrix G) w z := by
    refine ⟨Sum.elim (Sum.elim (fun _ ↦ W) 0) 0, fun e ↦ ?_,
      Sum.rec (Sum.rec (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)
        (fun _ ↦ le_rfl)) (fun _ ↦ le_rfl)⟩
    rw [leftPerfectDualMatrix_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero, add_zero]
    exact (le_max_left (w e) 0).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_right _ 0) (Finset.mem_univ e))
  obtain ⟨x₀, hx₀_feas⟩ := hfeas
  have hD_feas : ∃ x : BipartiteEdge G → ℝ,
      LinearProgramming.IsIneqDualFeasible
        (leftPerfectDualMatrix G) (leftPerfectDualCost U V) x :=
    ⟨x₀, leftPerfectPrimal_isIneqDualFeasible_iff.mpr hx₀_feas⟩
  obtain ⟨z, x, hz, hx, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP_feas hD_feas
  let yU : U → ℝ := fun u ↦ z (.inl (.inl u)) - z (.inl (.inr u))
  let yV : V → ℝ := fun v ↦ z (.inr v)
  have hx_feas := leftPerfectPrimal_isIneqDualFeasible_iff.mp hx.isIneqDualFeasible
  have hy_feas : IsLeftPerfectMatchingLPDualFeasible G w yU yV :=
    ⟨fun v ↦ hz.isIneqPrimalFeasible.nonneg (.inr v), fun e ↦ by
      have he := hz.isIneqPrimalFeasible.le_mulVec e; rwa [leftPerfectDualMatrix_mulVec] at he⟩
  have hobj : matchingWeight w x = dualCoverObj yU yV := by
    rw [matchingWeight_eq_dotProduct, ← hEq, leftPerfectDualCost_dotProduct]
  exact ⟨x, yU, yV,
    isLeftPerfectMatchingLPPrimalOptimal_of_complementary_slackness hx_feas hy_feas hobj,
    isLeftPerfectMatchingLPDualOptimal_of_complementary_slackness hx_feas hy_feas hobj, hobj⟩

/-- Every left-perfect dual optimal solution admits a zero-gap primal optimal solution. -/
theorem exists_isLeftPerfectMatchingLPPrimalOptimal_of_dualOptimal
    {G : SimpleGraph (U ⊕ V)} {w : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ}
    (hy : IsLeftPerfectMatchingLPDualOptimal G w yU yV) :
    ∃ x : BipartiteEdge G → ℝ,
      IsLeftPerfectMatchingLPPrimalOptimal G w x ∧ matchingWeight w x = dualCoverObj yU yV := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let z : (U ⊕ U) ⊕ V → ℝ := Sum.elim (Sum.elim (fun u ↦ max (yU u) 0) (fun u ↦ max (-yU u) 0)) yV
  have hz_split (u : U) : z (.inl (.inl u)) - z (.inl (.inr u)) = yU u := by
    simp only [z, Sum.elim_inl, Sum.elim_inr, max_def]; split_ifs <;> linarith
  have hz_splitR (v : V) : z (.inr v) = yV v := rfl
  have hz : LinearProgramming.IsIneqPrimalOptimal
      (leftPerfectDualMatrix G) w (leftPerfectDualCost U V) z := by
    refine ⟨⟨fun e ↦ ?_, Sum.rec (Sum.rec (fun _ ↦ le_max_right _ _)
        (fun _ ↦ le_max_right _ _)) hy.feasible.nonneg_right⟩, fun z' hz' ↦ ?_⟩
    · rw [leftPerfectDualMatrix_mulVec, hz_split]; exact hy.feasible.le_add e
    · rw [leftPerfectDualCost_dotProduct, leftPerfectDualCost_dotProduct]
      have hz'_feas : IsLeftPerfectMatchingLPDualFeasible G w
          (fun u ↦ z' (.inl (.inl u)) - z' (.inl (.inr u))) (fun v ↦ z' (.inr v)) :=
        ⟨fun v ↦ hz'.nonneg (.inr v), fun e ↦ by
          have he := hz'.le_mulVec e; rwa [leftPerfectDualMatrix_mulVec] at he⟩
      simpa only [hz_split, hz_splitR] using hy.le_obj hz'_feas
  obtain ⟨x, hx, hEq⟩ := LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hz
  have hx_feas := leftPerfectPrimal_isIneqDualFeasible_iff.mp hx.isIneqDualFeasible
  have hobj : matchingWeight w x = dualCoverObj yU yV := by
    rw [matchingWeight_eq_dotProduct, hEq, leftPerfectDualCost_dotProduct]
    simp only [hz_split, hz_splitR]
  exact ⟨x, isLeftPerfectMatchingLPPrimalOptimal_of_complementary_slackness
    hx_feas hy.feasible hobj, hobj⟩

/-- Every left-perfect primal optimal solution admits a zero-gap dual optimal solution. -/
theorem exists_isLeftPerfectMatchingLPDualOptimal_of_primalOptimal
    {G : SimpleGraph (U ⊕ V)} {w x : BipartiteEdge G → ℝ}
    (hx : IsLeftPerfectMatchingLPPrimalOptimal G w x) :
    ∃ (yU : U → ℝ) (yV : V → ℝ),
      IsLeftPerfectMatchingLPDualOptimal G w yU yV ∧ matchingWeight w x = dualCoverObj yU yV := by
  obtain ⟨x₀, yU, yV, hx₀, hy, hEq⟩ :=
    exists_isLeftPerfectMatchingLPPrimalOptimal_and_dualOptimal G w ⟨x, hx.feasible⟩
  exact ⟨yU, yV, hy,
    (le_antisymm (hx₀.weight_le hx.feasible) (hx.weight_le hx₀.feasible)).trans hEq⟩

/-- **Primal integrality and left-perfect matching attainment.** -/
theorem exists_isLeftPerfectMatchingLPPrimalOptimal_indicator
    (G : SimpleGraph (U ⊕ V)) (w : BipartiteEdge G → ℝ)
    (hfeas : ∃ x, IsLeftPerfectMatchingLPFeasible G x) :
    ∃ M : G.Subgraph, IsLeftPerfectMatching G M ∧
      IsLeftPerfectMatchingLPPrimalOptimal G w (matchingIndicator G M) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  obtain ⟨x₀, _, _, hx₀, _, _⟩ :=
    exists_isLeftPerfectMatchingLPPrimalOptimal_and_dualOptimal G w hfeas
  obtain ⟨z, hz_feas, hbin, hopt⟩ := exists_binary_optimal_of_integerHull
    (integerHull_leftPerfectMatchingLP_eq G) (fun x hx e ↦ ⟨hx.nonneg e, hx.le_one e⟩)
    hx₀.feasible hx₀.2
  let M := matchingSubgraphOfIndicator G z
  have hM := isLeftPerfectMatching_matchingSubgraphOfIndicator hz_feas hbin
  have hMeq : matchingIndicator G M = z := matchingIndicator_matchingSubgraphOfIndicator hbin
  exact ⟨M, hM, isLeftPerfectMatchingLPPrimalOptimal_iff.mpr ⟨hMeq ▸ hz_feas, hMeq ▸ hopt⟩⟩

/-- Left-perfect LP feasibility is equivalent to existence of a left-perfect matching. -/
theorem exists_isLeftPerfectMatchingLPFeasible_iff_exists_isLeftPerfectMatching
    {G : SimpleGraph (U ⊕ V)} (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (∃ x, IsLeftPerfectMatchingLPFeasible G x) ↔ ∃ M : G.Subgraph, IsLeftPerfectMatching G M :=
  ⟨fun hfeas ↦ let ⟨M, hM, _⟩ := exists_isLeftPerfectMatchingLPPrimalOptimal_indicator G 0 hfeas
      ⟨M, hM⟩,
    fun ⟨M, hM⟩ ↦ ⟨matchingIndicator G M, isLeftPerfectMatchingLPFeasible_matchingIndicator hG hM⟩⟩

/-! ### Bounded dual optimal slice, tight-edge reachability, and left-perfect dual integrality -/

private inductive RPath {V' : Type*} (R : V' → V' → Prop) : V' → V' → List V' → Prop
  | nil (a : V') : RPath R a a [a]
  | cons {a b c : V'} {l : List V'} : R a b → RPath R b c l → RPath R a c (a :: l)

private lemma exists_nodup_rPath_of_reflTransGen {V' : Type*} {R : V' → V' → Prop} {a b : V'}
    (h : Relation.ReflTransGen R a b) : ∃ l, RPath R a b l ∧ l.Nodup := by
  classical
  have hsnoc : ∀ {x y z : V'} {l : List V'}, RPath R x y l → R y z → ∃ l', RPath R x z l' := by
    intro x y z l hp hyz; induction hp with
    | nil a => exact ⟨[a, z], RPath.cons hyz (RPath.nil z)⟩
    | cons h1 _ ih => obtain ⟨l', hl'⟩ := ih hyz; exact ⟨_ :: l', RPath.cons h1 hl'⟩
  have hrp : ∃ l, RPath R a b l := by
    induction h with
    | refl => exact ⟨[a], RPath.nil a⟩
    | tail _ hbc ih => obtain ⟨l, hl⟩ := ih; exact hsnoc hl hbc
  have hsuf : ∀ {x y z : V'} {l : List V'},
      RPath R y z l → x ∈ l → ∃ l', RPath R x z l' ∧ l'.Sublist l := by
    intro x y z l hp hx; induction hp with
    | nil => simp only [List.mem_singleton] at hx; subst hx; exact ⟨[x], RPath.nil x, .refl _⟩
    | @cons u v z l' huv hvz ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x :: l', RPath.cons huv hvz, .refl _⟩
      · obtain ⟨l'', hl'', hsub⟩ := ih hx'; exact ⟨l'', hl'', .cons u hsub⟩
  clear h; obtain ⟨l, hl⟩ := hrp
  induction hl with
  | nil x => exact ⟨[x], RPath.nil x, List.nodup_singleton x⟩
  | @cons x y z l' hxy _ ih =>
    obtain ⟨l'', hl'', hnd⟩ := ih
    by_cases hx : x ∈ l''
    · obtain ⟨l₃, hl₃, hsub⟩ := hsuf hl'' hx; exact ⟨l₃, hl₃, hsub.nodup hnd⟩
    · exact ⟨x :: l'', RPath.cons hxy hl'', List.nodup_cons.mpr ⟨hx, hnd⟩⟩

private lemma sum_filter_eq_sum_edges {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : β → α) (x : β → ℝ) :
    (∑ a ∈ Finset.univ.filter P, ∑ e : β, if f e = a then x e else 0) =
      ∑ e : β, if P (f e) then x e else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : P (f e)
  · rw [ite_eq_left h, Finset.sum_eq_single (f e)
      (fun a _ ha ↦ ite_eq_right (fun he ↦ absurd he.symm ha))
      (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hm), ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a ha ↦
      ite_eq_right fun he ↦ absurd (he ▸ (Finset.mem_filter.mp ha).2) h

private lemma sum_ite_add_const {α : Type*} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)]
    (f : α → ℝ) (c : ℝ) :
    (∑ a : α, if a ∈ S then f a + c else f a) =
      ∑ a : α, f a + ((Finset.univ.filter (· ∈ S)).card : ℝ) * c := by
  have hw : (fun a : α ↦ if a ∈ S then f a + c else f a) =
      fun a ↦ f a + if a ∈ S then c else 0 := by ext a; split_ifs <;> ring
  rw [hw, Finset.sum_add_distrib]; congr 1
  rw [← Finset.sum_filter]; simp [Finset.sum_const, nsmul_eq_mul]

private lemma exists_bounded_dual_slice_minimizer
    (G : SimpleGraph (U ⊕ V)) (w : BipartiteEdge G → ℝ) (x : BipartiteEdge G → ℝ)
    (hx : IsLeftPerfectMatchingLPFeasible G x)
    (yU₀ : U → ℝ) (yV₀ : V → ℝ) (hy₀ : IsLeftPerfectMatchingLPDualOptimal G w yU₀ yV₀)
    (optVal : ℝ) (hopt : optVal = dualCoverObj yU₀ yV₀) :
    ∃ (yU : U → ℝ) (yV : V → ℝ),
      IsLeftPerfectMatchingLPDualOptimal G w yU yV ∧
      ∀ yU' yV', IsLeftPerfectMatchingLPDualOptimal G w yU' yV' →
        (∀ v, yV' v ≤ yV v) → ∑ v : V, yV v ≤ ∑ v : V, yV' v := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let C : ℝ := (Finset.univ.sup (fun e : BipartiteEdge G ↦ ⌈|w e|⌉₊) : ℕ)
  have hC_ge : ∀ e : BipartiteEdge G, |w e| ≤ C := fun e ↦ (Nat.le_ceil _).trans (by
    dsimp [C]; exact_mod_cast Finset.le_sup (f := fun e : BipartiteEdge G ↦ ⌈|w e|⌉₊)
      (Finset.mem_univ e))
  let L : ℝ := -C - ∑ v : V, yV₀ v
  let Ubnd : ℝ := optVal + (Fintype.card U : ℝ) * max (-L) 0
  let S : Set ((U → ℝ) × (V → ℝ)) :=
    {p | IsLeftPerfectMatchingLPDualFeasible G w p.1 p.2 ∧
      dualCoverObj p.1 p.2 ≤ optVal ∧ ∀ v, p.2 v ≤ yV₀ v}
  have hS_closed : IsClosed S := by
    have hS_eq : S = {p : (U → ℝ) × (V → ℝ) | ∀ v, 0 ≤ p.2 v} ∩
        {p : (U → ℝ) × (V → ℝ) | ∀ e : BipartiteEdge G, w e ≤ p.1 e.val.1 + p.2 e.val.2} ∩
        {p : (U → ℝ) × (V → ℝ) | dualCoverObj p.1 p.2 ≤ optVal} ∩
        {p : (U → ℝ) × (V → ℝ) | ∀ v, p.2 v ≤ yV₀ v} := by
      ext ⟨yU, yV⟩; simp [S, isLeftPerfectMatchingLPDualFeasible_iff, and_assoc]
    rw [hS_eq]
    have h1 : IsClosed {p : (U → ℝ) × (V → ℝ) | ∀ v, 0 ≤ p.2 v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {p : (U → ℝ) × (V → ℝ) |
        ∀ e : BipartiteEdge G, w e ≤ p.1 e.val.1 + p.2 e.val.2} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e ↦ isClosed_le continuous_const (by fun_prop)
    have h3 : IsClosed {p : (U → ℝ) × (V → ℝ) | dualCoverObj p.1 p.2 ≤ optVal} :=
      isClosed_le (by simp only [dualCoverObj_def]; fun_prop) continuous_const
    have h4 : IsClosed {p : (U → ℝ) × (V → ℝ) | ∀ v, p.2 v ≤ yV₀ v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_le (by fun_prop) continuous_const
    exact ((h1.inter h2).inter h3).inter h4
  have hS_sub : S ⊆ (Set.pi Set.univ fun _ : U ↦ Set.Icc L Ubnd) ×ˢ
      (Set.pi Set.univ fun v : V ↦ Set.Icc 0 (yV₀ v)) := by
    rintro ⟨yU, yV⟩ ⟨hy_feas, hy_obj, hy_le⟩
    have hL_all : ∀ u' : U, L ≤ yU u' := fun u' ↦ by
      have hex_e : ∃ e : BipartiteEdge G, e.val.1 = u' := by
        by_contra hno; push Not at hno
        have h0 : leftIncidentSum G x u' = 0 := by
          rw [leftIncidentSum_eq_sum]
          exact Finset.sum_eq_zero fun e _ ↦ ite_eq_right (hno e)
        linarith [hx.sum_left_eq u']
      obtain ⟨e, heu⟩ := hex_e
      have hwe := hy_feas.le_add e; rw [heu] at hwe
      have hCw : -C ≤ w e := neg_le_of_abs_le (hC_ge e)
      have hv_sum : yV e.val.2 ≤ ∑ v : V, yV₀ v := (hy_le e.val.2).trans
        (Finset.single_le_sum (fun v _ ↦ hy₀.feasible.nonneg_right v) (Finset.mem_univ _))
      linarith
    refine ⟨fun u _ ↦ ⟨hL_all u, ?_⟩, fun v _ ↦ ⟨hy_feas.nonneg_right v, hy_le v⟩⟩
    have hVnn : 0 ≤ ∑ v : V, yV v := Finset.sum_nonneg fun v _ ↦ hy_feas.nonneg_right v
    have hsumU : ∑ u' : U, yU u' ≤ optVal := by rw [dualCoverObj_def] at hy_obj; linarith
    have hsplit := Finset.add_sum_erase Finset.univ yU (Finset.mem_univ u)
    have hneg : -∑ u' ∈ Finset.univ.erase u, yU u' ≤ (Fintype.card U : ℝ) * max (-L) 0 := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ u' ∈ Finset.univ.erase u, -yU u'
          ≤ ∑ _u' ∈ Finset.univ.erase u, max (-L) 0 :=
            Finset.sum_le_sum fun u' _ ↦ (neg_le_neg (hL_all u')).trans (le_max_left _ _)
        _ ≤ ∑ _u' : U, max (-L) 0 := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) fun _ _ _ ↦ le_max_right _ _
        _ = (Fintype.card U : ℝ) * max (-L) 0 := by simp
    linarith
  have hS_comp : IsCompact S := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset hS_closed hS_sub
  obtain ⟨⟨yU, yV⟩, hy_mem, hy_min⟩ := hS_comp.exists_isMinOn
    ⟨(yU₀, yV₀), hy₀.feasible, hopt.symm.le, fun _ ↦ le_rfl⟩
    (by fun_prop : Continuous fun p : (U → ℝ) × (V → ℝ) ↦ ∑ v : V, p.2 v).continuousOn
  exact ⟨yU, yV, ⟨hy_mem.1, fun yU' yV' hy' ↦ hy_mem.2.1.trans (hopt ▸ hy₀.le_obj hy')⟩,
    fun yU' yV' hy' hle ↦ hy_min (a := (yU', yV')) ⟨hy'.feasible,
      (hy'.le_obj hy₀.feasible).trans_eq hopt.symm, fun v ↦ (hle v).trans (hy_mem.2.2 v)⟩⟩

/-- **Bounded integer-weight dual optimal potentials for left-perfect bipartite matching**. -/
theorem exists_bounded_isLeftPerfectMatchingLPDualOptimal
    (G : SimpleGraph (U ⊕ V)) (wZ : BipartiteEdge G → ℤ)
    (hfeas : ∃ x, IsLeftPerfectMatchingLPFeasible G x) :
    ∃ (yU : U → ℝ) (yV : V → ℝ) (C : ℤ),
      0 ≤ C ∧ (∀ e, |wZ e| ≤ C) ∧
      IsLeftPerfectMatchingLPDualOptimal G (fun e ↦ (wZ e : ℝ)) yU yV ∧
      (∀ u, -((2 * (Fintype.card V : ℤ) + 1) * C : ℝ) ≤ yU u ∧ yU u ≤ (C : ℝ)) ∧
      (∀ v, 0 ≤ yV v ∧ yV v ≤ (2 * (Fintype.card V : ℤ) * C : ℝ)) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let C : ℤ := (Finset.univ.sup (fun e : BipartiteEdge G ↦ (wZ e).natAbs) : ℕ)
  have hC_nn : 0 ≤ C := Nat.cast_nonneg _
  have hC_geZ : ∀ e : BipartiteEdge G, |wZ e| ≤ C := fun e ↦ by
    have h := Finset.le_sup (f := fun e : BipartiteEdge G ↦ (wZ e).natAbs) (Finset.mem_univ e)
    dsimp [C]; rw [← Int.natCast_natAbs (wZ e)]; exact Int.ofNat_le.mpr h
  have hC_ge : ∀ e : BipartiteEdge G, |(wZ e : ℝ)| ≤ (C : ℝ) := fun e ↦ by exact_mod_cast hC_geZ e
  let w : BipartiteEdge G → ℝ := fun e ↦ (wZ e : ℝ)
  obtain ⟨x, yU₀, yV₀, hx, hy₀, hEq⟩ :=
    exists_isLeftPerfectMatchingLPPrimalOptimal_and_dualOptimal G w hfeas
  obtain ⟨yU, yV, hy, hy_min⟩ :=
    exists_bounded_dual_slice_minimizer G w x hx.feasible yU₀ yV₀ hy₀ (matchingWeight w x) hEq
  have hEq' : matchingWeight w x = dualCoverObj yU yV :=
    le_antisymm (leftPerfectMatchingLP_weak_duality hx.feasible hy.feasible)
      ((hy.le_obj hy₀.feasible).trans_eq hEq.symm)
  have hcs := (leftPerfectMatchingLP_complementary_slackness_iff hx.feasible hy.feasible).mp hEq'
  let Step : V → V → Prop := fun v₁ v₂ ↦
    ∃ (u : U) (h₁ : G.Adj (.inl u) (.inr v₁)) (h₂ : G.Adj (.inl u) (.inr v₂)),
      w ⟨(u, v₁), h₁⟩ = yU u + yV v₁ ∧ 0 < x ⟨(u, v₂), h₂⟩
  have hStep_diff : ∀ {v₁ v₂ : V}, Step v₁ v₂ → yV v₁ - yV v₂ ≤ 2 * (C : ℝ) := by
    rintro v₁ v₂ ⟨u, h₁, h₂, htight, _⟩
    have hcov := hy.feasible.le_add ⟨(u, v₂), h₂⟩
    linarith [(le_abs_self _).trans (hC_ge ⟨(u, v₁), h₁⟩),
      neg_le_of_abs_le (hC_ge ⟨(u, v₂), h₂⟩)]
  have hreach_zero : ∀ v₀ : V, 0 < yV v₀ →
      ∃ v_end : V, Relation.ReflTransGen Step v₀ v_end ∧ yV v_end = 0 := by
    intro v₀ hv₀; by_contra hno; push Not at hno
    let B : Set V := {v | Relation.ReflTransGen Step v₀ v}
    let A : Set U := {u | ∃ v ∈ B, ∃ h : G.Adj (.inl u) (.inr v), w ⟨(u, v), h⟩ = yU u + yV v}
    have hB_pos : ∀ v ∈ B, 0 < yV v := fun v hv ↦
      lt_of_le_of_ne (hy.feasible.nonneg_right v) (Ne.symm (hno v hv))
    let F_B : Finset V := Finset.univ.filter (· ∈ B)
    let F_E : Finset (BipartiteEdge G) := Finset.univ.filter (fun e ↦ e.val.1 ∉ A ∧ e.val.2 ∈ B)
    have hFB_ne : F_B.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩⟩
    let ε₁ : ℝ := F_B.inf' hFB_ne yV
    let ε : ℝ := if hE : F_E.Nonempty then
      min ε₁ (F_E.inf' hE (fun e ↦ yU e.val.1 + yV e.val.2 - w e)) else ε₁
    have hε₁_pos : 0 < ε₁ := by
      obtain ⟨v₁, hv₁, hv₁_eq⟩ := Finset.exists_mem_eq_inf' hFB_ne yV
      dsimp [ε₁]; rw [hv₁_eq]; exact hB_pos v₁ (Finset.mem_filter.mp hv₁).2
    have hε_pos : 0 < ε := by
      dsimp [ε]; split_ifs with hE
      · refine lt_min hε₁_pos ?_
        obtain ⟨e₁, he₁, he₁_eq⟩ :=
            Finset.exists_mem_eq_inf' hE (fun e ↦ yU e.val.1 + yV e.val.2 - w e)
        rw [he₁_eq]; have he₁_m := (Finset.mem_filter.mp he₁).2
        refine lt_of_le_of_ne (sub_nonneg.mpr (hy.feasible.le_add e₁)) fun h0 ↦ he₁_m.1 ?_
        exact ⟨e₁.val.2, he₁_m.2, e₁.property, by linarith⟩
      · exact hε₁_pos
    have hε_le_yV : ∀ v ∈ B, ε ≤ yV v := fun v hv ↦ by
      have hle₁ : ε₁ ≤ yV v := Finset.inf'_le yV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      dsimp [ε]; split_ifs <;> [exact (min_le_left _ _).trans hle₁; exact hle₁]
    have hε_le_slack : ∀ e : BipartiteEdge G, e.val.1 ∉ A → e.val.2 ∈ B →
        ε ≤ yU e.val.1 + yV e.val.2 - w e := fun e hu hv ↦ by
      have he_f : e ∈ F_E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩
      dsimp [ε]; rw [dite_eq_left ⟨e, he_f⟩]
      exact (min_le_right _ _).trans (Finset.inf'_le (fun e ↦ yU e.val.1 + yV e.val.2 - w e) he_f)
    let yU' : U → ℝ := fun u ↦ if u ∈ A then yU u + ε else yU u
    let yV' : V → ℝ := fun v ↦ if v ∈ B then yV v - ε else yV v
    have hy'_feas : IsLeftPerfectMatchingLPDualFeasible G w yU' yV' := by
      refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
      · dsimp [yV']; split_ifs with hv
        · exact sub_nonneg.mpr (hε_le_yV v hv)
        · exact hy.feasible.nonneg_right v
      · by_cases hu : e.val.1 ∈ A <;> by_cases hv : e.val.2 ∈ B <;>
          simp only [yU', yV', hu, hv, ↓reduceIte]
        · linarith [hy.feasible.le_add e]
        · linarith [hy.feasible.le_add e]
        · linarith [hε_le_slack e hu hv]
        · exact hy.feasible.le_add e
    let F_A : Finset U := Finset.univ.filter (· ∈ A)
    have hcard_le : F_A.card ≤ F_B.card := by
      have hA_eq : (F_A.card : ℝ) = ∑ u ∈ F_A, leftIncidentSum G x u := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [hx.feasible.sum_left_eq u]
      have hB_eq : (F_B.card : ℝ) = ∑ v ∈ F_B, rightIncidentSum G x v := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv_pos := hB_pos v (Finset.mem_filter.mp hv).2
        have hv_cs := hcs.2 v; simp only [Nat.cast_one]; nlinarith
      have hAB : ∑ u ∈ F_A, leftIncidentSum G x u ≤ ∑ v ∈ F_B, rightIncidentSum G x v := by
        simp_rw [leftIncidentSum_eq_sum, rightIncidentSum_eq_sum]
        rw [sum_filter_eq_sum_edges (· ∈ A) (fun e : BipartiteEdge G ↦ e.val.1),
          sum_filter_eq_sum_edges (· ∈ B) (fun e : BipartiteEdge G ↦ e.val.2)]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        by_cases heA : e.val.1 ∈ A <;> by_cases heB : e.val.2 ∈ B <;> simp only [heA, heB,
            ↓reduceIte]
        · exact le_rfl
        · rcases (hx.feasible.nonneg e).eq_or_lt with hx0 | hxpos
          · rw [← hx0]
          · obtain ⟨v₁, hv₁B, h₁, htight⟩ := heA
            exact absurd (Relation.ReflTransGen.tail hv₁B ⟨e.val.1, h₁, e.property, htight,
                hxpos⟩) heB
        · exact hx.feasible.nonneg e
        · exact le_rfl
      exact_mod_cast (by linarith : (F_A.card : ℝ) ≤ F_B.card)
    have hUsum' : ∑ u : U, yU' u = ∑ u : U, yU u + (F_A.card : ℝ) * ε :=
      sum_ite_add_const A yU ε
    have hVsum' : ∑ v : V, yV' v = ∑ v : V, yV v - (F_B.card : ℝ) * ε := by
      simpa [sub_eq_add_neg, F_B, yV'] using sum_ite_add_const B yV (-ε)
    have hobj_diff : dualCoverObj yU' yV' =
        dualCoverObj yU yV + ((F_A.card : ℝ) - (F_B.card : ℝ)) * ε := by
      simp only [dualCoverObj_def, hUsum', hVsum']; ring
    have hle_obj := hy.le_obj hy'_feas
    have hFA_le_FB : (F_A.card : ℝ) ≤ F_B.card := by exact_mod_cast hcard_le
    have hFA_eq_FB : (F_A.card : ℝ) = F_B.card := by
      by_contra hne
      have hlt : (F_A.card : ℝ) < F_B.card := lt_of_le_of_ne hFA_le_FB hne
      nlinarith
    have hy'_opt : IsLeftPerfectMatchingLPDualOptimal G w yU' yV' :=
      ⟨hy'_feas, fun yU'' yV'' hy'' ↦ by
        rw [hobj_diff, hFA_eq_FB, sub_self, zero_mul, add_zero]; exact hy.le_obj hy''⟩
    have hsumV_le := hy_min yU' yV' hy'_opt fun v ↦ by dsimp [yV']; split_ifs <;> linarith
    have hFB_pos : (0 : ℝ) < F_B.card := by exact_mod_cast hFB_ne.card_pos
    nlinarith
  have hyV_bnd : ∀ v, 0 ≤ yV v ∧ yV v ≤ (2 * (Fintype.card V : ℤ) * C : ℝ) := by
    intro v; refine ⟨hy.feasible.nonneg_right v, ?_⟩
    rcases (hy.feasible.nonneg_right v).eq_or_lt with h0 | hv_pos
    · rw [← h0]; exact_mod_cast (by positivity : (0 : ℤ) ≤ 2 * (Fintype.card V : ℤ) * C)
    · obtain ⟨v_end, hreach, hv_end⟩ := hreach_zero v hv_pos
      obtain ⟨l', hl', hnd⟩ := exists_nodup_rPath_of_reflTransGen hreach
      have hsub_le : ∀ {a b : V} {p : List V}, RPath Step a b p →
          yV a - yV b ≤ (p.length : ℝ) * (2 * (C : ℝ)) := by
        intro a b p hp; induction hp with
        | nil =>
          simp only [sub_self, List.length_singleton, Nat.cast_one, one_mul]
          exact_mod_cast (by positivity : (0 : ℤ) ≤ 2 * C)
        | @cons x y z p' hxy _ ih =>
          have h1 := hStep_diff hxy
          have h2 : (p'.length : ℝ) * (2 * (C : ℝ)) + 2 * (C : ℝ) =
              ((x :: p').length : ℝ) * (2 * (C : ℝ)) := by simp; ring
          linarith
      have hlen : (l'.length : ℝ) ≤ Fintype.card V := by exact_mod_cast hnd.length_le_card
      have hle_top := (hsub_le hl').trans
        (mul_le_mul_of_nonneg_right hlen (by exact_mod_cast (by positivity : (0 : ℤ) ≤ 2 * C)))
      rw [hv_end, sub_zero] at hle_top
      exact hle_top.trans_eq (by push_cast; ring)
  refine ⟨yU, yV, C, hC_nn, hC_geZ, hy, fun u ↦ ?_, hyV_bnd⟩
  have hex_pos : ∃ e : BipartiteEdge G, e.val.1 = u ∧ 0 < x e := by
    by_contra hno; push Not at hno
    have h0 : leftIncidentSum G x u = 0 := by
      rw [leftIncidentSum_eq_sum]; refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs with hu <;> [exact le_antisymm (hno e hu) (hx.feasible.nonneg e); rfl]
    linarith [hx.feasible.sum_left_eq u]
  obtain ⟨e, rfl, hxpos⟩ := hex_pos
  have hweq : w e = yU e.val.1 + yV e.val.2 := by
    rcases mul_eq_zero.mp (hcs.1 e) with h0 | h0 <;> linarith
  have hw_lo : -(C : ℝ) ≤ w e := neg_le_of_abs_le (hC_ge e)
  have hw_hi : w e ≤ (C : ℝ) := (le_abs_self _).trans (hC_ge e)
  have hv1 : 0 ≤ yV e.val.2 := (hyV_bnd e.val.2).1
  have hv2 : yV e.val.2 ≤ 2 * (Fintype.card V : ℝ) * (C : ℝ) := by simpa using (hyV_bnd e.val.2).2
  refine ⟨?_, by linarith⟩
  push_cast; linarith

/-- **Dual integrality for the left-perfect bipartite matching LP (integer weights).** -/
theorem exists_int_isLeftPerfectMatchingLPDualOptimal
    (G : SimpleGraph (U ⊕ V)) (wZ : BipartiteEdge G → ℤ)
    (hfeas : ∃ x, IsLeftPerfectMatchingLPFeasible G x) :
    ∃ (yU : U → ℤ) (yV : V → ℤ),
      IsLeftPerfectMatchingLPDualOptimal G (fun e ↦ (wZ e : ℝ))
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := by
  obtain ⟨yU, yV, C, _, _, hy, hbU, hbV⟩ :=
    exists_bounded_isLeftPerfectMatchingLPDualOptimal G wZ hfeas
  obtain ⟨yUZ, yVZ, _, hbV_Z, hcov, hobj⟩ := exists_int_bipartiteDual_of_bounded wZ
    (fun _ ↦ -((2 * (Fintype.card V : ℤ) + 1) * C)) (fun _ ↦ C)
    (fun _ ↦ 0) (fun _ ↦ 2 * (Fintype.card V : ℤ) * C)
    (fun u ↦ by simpa using hbU u) (fun v ↦ by simpa using hbV v) hy.feasible.le_add
  refine ⟨yUZ, yVZ, ⟨fun v ↦ by dsimp; exact_mod_cast (hbV_Z v).1,
    fun e ↦ by dsimp; exact_mod_cast hcov e⟩, fun yU' yV' hy' ↦ hobj.trans (hy.le_obj hy')⟩

/-- **Weighted König–Egerváry theorem (left-perfect bipartite matching).** -/
theorem exists_leftPerfectMatching_and_int_dualOptimal
    (G : SimpleGraph (U ⊕ V)) (wZ : BipartiteEdge G → ℤ)
    (hfeas : ∃ x, IsLeftPerfectMatchingLPFeasible G x) :
    ∃ (M : G.Subgraph) (yU : U → ℤ) (yV : V → ℤ),
      IsLeftPerfectMatching G M ∧
      IsLeftPerfectMatchingLPPrimalOptimal G (fun e ↦ (wZ e : ℝ)) (matchingIndicator G M) ∧
      IsLeftPerfectMatchingLPDualOptimal G (fun e ↦ (wZ e : ℝ))
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) ∧
      matchingWeight (fun e ↦ (wZ e : ℝ)) (matchingIndicator G M) =
        dualCoverObj (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := by
  obtain ⟨M, hM, hP⟩ :=
    exists_isLeftPerfectMatchingLPPrimalOptimal_indicator G (fun e ↦ (wZ e : ℝ)) hfeas
  obtain ⟨yU, yV, hD⟩ := exists_int_isLeftPerfectMatchingLPDualOptimal G wZ hfeas
  obtain ⟨x₀, yU₀, yV₀, hx₀, hy₀, hEq⟩ :=
    exists_isLeftPerfectMatchingLPPrimalOptimal_and_dualOptimal G (fun e ↦ (wZ e : ℝ)) hfeas
  have hPeq := le_antisymm (hx₀.weight_le hP.feasible) (hP.weight_le hx₀.feasible)
  have hDeq := le_antisymm (hD.le_obj hy₀.feasible) (hy₀.le_obj hD.feasible)
  exact ⟨M, yU, yV, hM, hP, hD, hPeq.trans (hEq.trans hDeq.symm)⟩

end LeftPerfectFinite
end LeftPerfectBipartiteMatchingLP

/-! ### 2. Non-Vacuity and Sharpness Witnesses on `Fin 2 × Fin 3` and `Fin 3 × Fin 2` -/

section Witnesses

private def witnessAdjBool : Fin 2 ⊕ Fin 3 → Fin 2 ⊕ Fin 3 → Bool
  | .inl 0, .inr 0 | .inl 0, .inr 1 | .inl 1, .inr _ => true
  | _, _ => false

private def witnessTwoEdgeBool : Fin 2 ⊕ Fin 3 → Fin 2 ⊕ Fin 3 → Bool
  | .inl 0, .inr 0 | .inr 0, .inl 0 | .inl 1, .inr 1 | .inr 1, .inl 1 => true
  | _, _ => false

/-- Sparse bipartite graph on `Fin 2 ⊕ Fin 3` omitting the single cross-edge `(0, 2)`. -/
def witnessBipartiteGraph : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  SimpleGraph.fromRel (fun a b ↦ witnessAdjBool a b = true)

theorem witnessBipartiteGraph_isBipartiteWith :
    witnessBipartiteGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_iff.mpr ?_, fun a b hab ↦ ?_⟩
  · rintro _ ⟨⟨u, rfl⟩, ⟨v, h⟩⟩; cases h
  · rcases a with u | v <;> rcases b with u' | v'
    · exfalso; rcases hab with ⟨_, h | h⟩ <;> simp [witnessAdjBool] at h
    · exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exfalso; rcases hab with ⟨_, h | h⟩ <;> simp [witnessAdjBool] at h

/-- Negative integer edge weights on `witnessBipartiteGraph`. -/
def witnessNegWeights : BipartiteEdge witnessBipartiteGraph → ℤ := fun e ↦
  match e.val.1, e.val.2 with
  | 0, 0 => -1 | 0, 1 => -5 | 1, 0 => -1 | 1, 1 => -2 | _, _ => -10

/-- Positive integer edge weights on `witnessBipartiteGraph`. -/
def witnessPosWeights : BipartiteEdge witnessBipartiteGraph → ℤ := fun e ↦
  match e.val.1, e.val.2 with
  | 0, 0 => 8 | 0, 1 => 9 | 1, 0 => 6 | 1, 1 => 10 | _, _ => 1

/-- Left-perfect matching `{(0, 0), (1, 1)}` on `witnessBipartiteGraph`. -/
def witnessTwoEdgeMatching : witnessBipartiteGraph.Subgraph where
  verts := {.inl 0, .inl 1, .inr 0, .inr 1}
  Adj a b := witnessTwoEdgeBool a b = true
  adj_sub := by
    have hsub : ∀ a b : Fin 2 ⊕ Fin 3, witnessTwoEdgeBool a b = true →
        witnessAdjBool a b = true ∨ witnessAdjBool b a = true := by decide
    have hne : ∀ a b : Fin 2 ⊕ Fin 3, witnessTwoEdgeBool a b = true → a ≠ b := by decide
    intro a b hab; exact ⟨hne a b hab, hsub a b hab⟩
  edge_vert := by
    have hv : ∀ a b : Fin 2 ⊕ Fin 3, witnessTwoEdgeBool a b = true →
        a ∈ ({.inl 0, .inl 1, .inr 0, .inr 1} : Set (Fin 2 ⊕ Fin 3)) := by decide
    exact fun {a b} hab ↦ hv a b hab
  symm.symm := by
    have hs : ∀ a b : Fin 2 ⊕ Fin 3, witnessTwoEdgeBool a b = witnessTwoEdgeBool b a := by decide
    exact fun {a b} hab ↦ (hs a b).symm ▸ hab

private lemma witnessTwoEdgeMatching_isLeftPerfect :
    IsLeftPerfectMatching witnessBipartiteGraph witnessTwoEdgeMatching := by
  refine ⟨fun a ha ↦ ?_, fun u ↦ by fin_cases u <;> simp [witnessTwoEdgeMatching]⟩
  have h1 : ∀ a b c : Fin 2 ⊕ Fin 3,
      witnessTwoEdgeBool a b = true → witnessTwoEdgeBool a c = true → b = c := by decide
  rcases a with u | v <;> [fin_cases u; fin_cases v] <;> simp [witnessTwoEdgeMatching] at ha
  · exact ⟨.inr 0, by simp [witnessTwoEdgeMatching, witnessTwoEdgeBool],
      fun b hb ↦ h1 (.inl 0) b (.inr 0) hb (by decide)⟩
  · exact ⟨.inr 1, by simp [witnessTwoEdgeMatching, witnessTwoEdgeBool],
      fun b hb ↦ h1 (.inl 1) b (.inr 1) hb (by decide)⟩
  · exact ⟨.inl 0, by simp [witnessTwoEdgeMatching, witnessTwoEdgeBool],
      fun b hb ↦ h1 (.inr 0) b (.inl 0) hb (by decide)⟩
  · exact ⟨.inl 1, by simp [witnessTwoEdgeMatching, witnessTwoEdgeBool],
      fun b hb ↦ h1 (.inr 1) b (.inl 1) hb (by decide)⟩

/-- Negative-weight witness on `Fin 2 × Fin 3`: the left-perfect matching LP attains `-3` with
integer dual optimum `yU = (-2, -2) < 0` and `yV = (1, 0, 0)` (`0 < yV 0`). -/
theorem witnessNegWeights_leftPerfect_dual_witness :
    let w : BipartiteEdge witnessBipartiteGraph → ℝ := fun e ↦ (witnessNegWeights e : ℝ)
    let x := matchingIndicator witnessBipartiteGraph witnessTwoEdgeMatching
    let yU : Fin 2 → ℤ := fun _ ↦ -2
    let yV : Fin 3 → ℤ := ![1, 0, 0]
    IsLeftPerfectMatchingLPPrimalOptimal witnessBipartiteGraph w x ∧
      IsLeftPerfectMatchingLPDualOptimal witnessBipartiteGraph w
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) ∧
      matchingWeight w x = -3 ∧
      dualCoverObj (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) = -3 ∧
      (∀ u, yU u < 0) ∧ 0 < yV 0 := by
  intro w x yU yV
  have hx := isLeftPerfectMatchingLPFeasible_matchingIndicator
    witnessBipartiteGraph_isBipartiteWith witnessTwoEdgeMatching_isLeftPerfect
  have hy : IsLeftPerfectMatchingLPDualFeasible witnessBipartiteGraph w
      (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := by
    refine ⟨fun v ↦ by fin_cases v <;> norm_num [yV], fun ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
    fin_cases u <;> fin_cases v <;>
      simp [w, witnessNegWeights, yU, yV, witnessBipartiteGraph, witnessAdjBool] at hadj ⊢ <;>
      norm_num
  have hwx : matchingWeight w x = -3 := by
    rw [matchingWeight_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, w, x, witnessNegWeights, matchingIndicator_def,
      witnessTwoEdgeMatching, witnessTwoEdgeBool, witnessBipartiteGraph, witnessAdjBool]; norm_num
  have hwy : dualCoverObj (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) = -3 := by
    simp [dualCoverObj_def, Fin.sum_univ_three, yU, yV]; norm_num
  have heq := hwx.trans hwy.symm
  exact ⟨isLeftPerfectMatchingLPPrimalOptimal_of_complementary_slackness hx hy heq,
    isLeftPerfectMatchingLPDualOptimal_of_complementary_slackness hx hy heq,
    hwx, hwy, fun u ↦ by norm_num [yU], by norm_num [yV]⟩

/-- Separation witness on `witnessNegWeights`: the general bipartite matching LP attains `0` at
`⊥` (`0`), strictly exceeding the left-perfect optimum `-3`. -/
theorem witnessNegWeights_general_vs_leftPerfect_separation :
    let w : BipartiteEdge witnessBipartiteGraph → ℝ := fun e ↦ (witnessNegWeights e : ℝ)
    IsBipartiteMatchingLPPrimalOptimal witnessBipartiteGraph w 0 ∧
      IsBipartiteMatchingLPDualOptimal witnessBipartiteGraph w 0 0 ∧
      matchingWeight w 0 = 0 := by
  intro w
  have hx := isBipartiteMatchingLPFeasible_zero witnessBipartiteGraph
  have hy : IsBipartiteMatchingLPDualFeasible witnessBipartiteGraph w 0 0 := by
    refine isBipartiteMatchingLPDualFeasible_iff.mpr
      ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
    fin_cases u <;> fin_cases v <;>
      simp [w, witnessNegWeights, witnessBipartiteGraph, witnessAdjBool] at hadj ⊢
  have heq : matchingWeight w 0 = dualCoverObj (0 : Fin 2 → ℝ) (0 : Fin 3 → ℝ) := by
    simp [dualCoverObj_def]
  exact ⟨isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness hx hy heq,
    isBipartiteMatchingLPDualOptimal_of_complementary_slackness hx hy heq,
    matchingWeight_zero_right w⟩

/-- Positive-weight witness on `Fin 2 × Fin 3`: matching `{(0,0), (1,1)}` and integer dual
`yU = (8, 9), yV = (0, 1, 0)` jointly attain `18` for both general and left-perfect LPs. -/
theorem witnessPosWeights_primal_dual_witness :
    let w : BipartiteEdge witnessBipartiteGraph → ℝ := fun e ↦ (witnessPosWeights e : ℝ)
    let x := matchingIndicator witnessBipartiteGraph witnessTwoEdgeMatching
    let yU : Fin 2 → ℤ := ![8, 9]
    let yV : Fin 3 → ℤ := ![0, 1, 0]
    IsBipartiteMatchingLPPrimalOptimal witnessBipartiteGraph w x ∧
      IsBipartiteMatchingLPDualOptimal witnessBipartiteGraph w
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) ∧
      IsLeftPerfectMatchingLPPrimalOptimal witnessBipartiteGraph w x ∧
      IsLeftPerfectMatchingLPDualOptimal witnessBipartiteGraph w
        (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) ∧
      matchingWeight w x = 18 := by
  intro w x yU yV
  have hx_lp := isLeftPerfectMatchingLPFeasible_matchingIndicator
    witnessBipartiteGraph_isBipartiteWith witnessTwoEdgeMatching_isLeftPerfect
  have hx_gen := hx_lp.to_isBipartiteMatchingLPFeasible
  have hy_gen : IsBipartiteMatchingLPDualFeasible witnessBipartiteGraph w
      (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := by
    refine isBipartiteMatchingLPDualFeasible_iff.mpr ⟨fun u ↦ by fin_cases u <;> norm_num [yU],
      fun v ↦ by fin_cases v <;> norm_num [yV], fun ⟨⟨u, v⟩, hadj⟩ ↦ ?_⟩
    fin_cases u <;> fin_cases v <;>
      simp [w, witnessPosWeights, yU, yV, witnessBipartiteGraph, witnessAdjBool] at hadj ⊢ <;>
      norm_num
  have hy_lp : IsLeftPerfectMatchingLPDualFeasible witnessBipartiteGraph w
      (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) := ⟨hy_gen.nonneg_right, hy_gen.le_add⟩
  have hwx : matchingWeight w x = 18 := by
    rw [matchingWeight_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, w, x, witnessPosWeights, matchingIndicator_def,
      witnessTwoEdgeMatching, witnessTwoEdgeBool, witnessBipartiteGraph, witnessAdjBool]; norm_num
  have hwy : dualCoverObj (fun u ↦ (yU u : ℝ)) (fun v ↦ (yV v : ℝ)) = 18 := by
    simp [dualCoverObj_def, Fin.sum_univ_three, yU, yV]; norm_num
  have heq := hwx.trans hwy.symm
  exact ⟨isBipartiteMatchingLPPrimalOptimal_of_complementary_slackness hx_gen hy_gen heq,
    isBipartiteMatchingLPDualOptimal_of_complementary_slackness hx_gen hy_gen heq,
    isLeftPerfectMatchingLPPrimalOptimal_of_complementary_slackness hx_lp hy_lp heq,
    isLeftPerfectMatchingLPDualOptimal_of_complementary_slackness hx_lp hy_lp heq, hwx⟩

/-- Fractional feasible point on `witnessBipartiteGraph` not equal to any matching indicator. -/
theorem witnessHalfFeasible_not_indicator :
    let x : BipartiteEdge witnessBipartiteGraph → ℝ := fun e ↦ if e.val.2 = 2 then 0 else 1 / 2
    IsLeftPerfectMatchingLPFeasible witnessBipartiteGraph x ∧
      IsBipartiteMatchingLPFeasible witnessBipartiteGraph x ∧
      ∀ M : witnessBipartiteGraph.Subgraph, matchingIndicator witnessBipartiteGraph M ≠ x := by
  intro x
  have hx_lp : IsLeftPerfectMatchingLPFeasible witnessBipartiteGraph x := by
    refine ⟨fun e ↦ by dsimp [x]; split_ifs <;> norm_num, fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u <;>
        simp [leftIncidentSum_def, Fin.sum_univ_three, witnessBipartiteGraph, witnessAdjBool, x] <;>
        norm_num
    · fin_cases v <;>
        simp [rightIncidentSum_def, Fin.sum_univ_two, witnessBipartiteGraph, witnessAdjBool, x] <;>
        norm_num
  refine ⟨hx_lp, hx_lp.to_isBipartiteMatchingLPFeasible, fun M hMeq ↦ ?_⟩
  have hadj : witnessBipartiteGraph.Adj (.inl 0) (.inr 0) := by
    simp [witnessBipartiteGraph, witnessAdjBool]
  have hval := congrFun hMeq ⟨(0, 0), hadj⟩
  rcases matchingIndicator_zero_or_one witnessBipartiteGraph M ⟨(0, 0), hadj⟩ with h0 | h1 <;>
    simp [x] at hval <;> linarith

/-- Left-perfect infeasibility whenever `|V| < |U|` (witnessed on `Fin 3 × Fin 2`). -/
theorem not_exists_isLeftPerfectMatchingLPFeasible_fin3_fin2
    (G : SimpleGraph (Fin 3 ⊕ Fin 2)) : ¬ ∃ x, IsLeftPerfectMatchingLPFeasible G x := by
  rintro ⟨x, hx⟩; have h := card_le_card_of_isLeftPerfectMatchingLPFeasible hx; simp at h

/-- Dual unboundedness below whenever `|V| < |U|` (witnessed on `Fin 3 × Fin 2`). -/
theorem unboundedBelow_leftPerfectDual_fin3_fin2
    (G : SimpleGraph (Fin 3 ⊕ Fin 2)) (w : BipartiteEdge G → ℝ) (B : ℝ) :
    ∃ (yU : Fin 3 → ℝ) (yV : Fin 2 → ℝ),
      IsLeftPerfectMatchingLPDualFeasible G w yU yV ∧ dualCoverObj yU yV < B := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  let C : ℝ := (Finset.univ.sup (fun e : BipartiteEdge G ↦ ⌈max (w e) 0⌉₊) : ℕ)
  have hC_nn : 0 ≤ C := Nat.cast_nonneg _
  have hCw : ∀ e : BipartiteEdge G, w e ≤ C := fun e ↦ (le_max_left _ 0).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun e : BipartiteEdge G ↦ ⌈max (w e) 0⌉₊) (Finset.mem_univ e))))
  let t : ℝ := max 0 (2 * C - B + 1)
  have ht_nn : 0 ≤ t := le_max_left _ _
  refine ⟨fun _ ↦ -t, fun _ ↦ t + C,
    ⟨fun _ ↦ by linarith, fun e ↦ by linarith [hCw e]⟩, ?_⟩
  simp only [dualCoverObj_def, Fin.sum_univ_three, Fin.sum_univ_two]
  linarith [le_max_right 0 (2 * C - B + 1)]

end Witnesses

end Optimization
