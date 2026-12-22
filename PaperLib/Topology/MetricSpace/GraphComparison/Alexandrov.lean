module

public import PaperLib.Topology.MetricSpace.GraphComparison.Basic
public import PaperLib.Topology.MetricSpace.MengerConvex
public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Topology.MetricSpace.CBBZero

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg

/-!
# Four-Cycle, Tripod, and Complete Bipartite Graph Comparisons

This module specializes metric graph comparison to the four-cycle $C_4$, the tripod
$T_3 = K_{1,3}$, and finite complete bipartite graphs $K_{m,n}$, establishing their metric
quadratic inequalities, links to synthetic curvature bounds $\mathrm{CAT}(0)$ and
$\mathrm{CBB}(0)$, and Schoenberg Hilbert-space embeddings:

1. **Special graphs, quadratic inequalities, and planar $\ell_\infty$ counterexamples
   (`SimpleGraph.starGraphFourIsoCompleteBipartite`,
   `SimpleGraph.cycleGraphFourIsoCompleteBipartite`,
   `SimpleGraph.dist_sq_diag_le_of_meetsComparison_cycleGraph_four`,
   `SimpleGraph.dist_sq_leaves_le_of_meetsComparison_starGraph_four`,
   `SimpleGraph.not_meetsComparison_cycleGraph_four_real_prod`,
   `SimpleGraph.not_meetsComparison_starGraph_four_real_prod`,
   `SimpleGraph.not_forall_meetsComparison_cycleGraph_four`,
   `SimpleGraph.not_forall_meetsComparison_starGraph_four`)**: canonical bipartite graph
   isomorphisms $T_3 \simeq_g K_{1,3}$ and $C_4 \simeq_g K_{2,2}$; Reshetnyak's four-point
   quadrilateral inequality under $C_4$-comparison and the three-leaf tripod quadratic inequality
   under $T_3$-comparison; refutation of both comparisons on $(\mathbb{R} \times \mathbb{R},
   \lVert\cdot\rVert_\infty)$ and universe-polymorphic non-triviality across all universes.
2. **Alexandrov $\mathrm{CAT}(0)$, $\mathrm{CBB}(0)$, and geodesic completeness bridges
   (`SimpleGraph.dist_sq_le_of_dist_eq_half_of_meetsComparison_cycleGraph_four`,
   `SimpleGraph.isCATZeroSpace_of_meetsComparison_cycleGraph_four`,
   `SimpleGraph.le_dist_sq_of_dist_eq_half_of_meetsComparison_starGraph_four`,
   `SimpleGraph.isCBBZeroSpace_of_meetsComparison_starGraph_four`,
   `SimpleGraph.existsUnique_midpoint_of_complete_length_meetsComparison_cycleGraph_four`,
   `SimpleGraph.isMengerConvex_of_complete_length_meetsComparison_cycleGraph_four`,
   `SimpleGraph.isGeodesicSpace_of_complete_length_meetsComparison_cycleGraph_four`,
   `SimpleGraph.isCATZeroSpace_of_complete_length_meetsComparison_cycleGraph_four`)**: the
   Bruhat--Tits $\mathrm{CAT}(0)$ midpoint inequality from $C_4$-comparison, the reverse Alexandrov
   $\mathrm{CBB}(0)$ midpoint inequality from $T_3$-comparison, and existence of unique exact
   metric midpoints, Menger convexity, and geodesic $\mathrm{CAT}(0)$ structure on complete length
   metric spaces meeting $C_4$-comparison.
3. **Complete bipartite comparisons, Schoenberg embedding, and flat Alexandrov spaces
   (`SimpleGraph.isPNegativeType_two_of_forall_completeBipartiteGraph`,
   `SimpleGraph.exists_hilbert_isometry_of_forall_completeBipartiteGraph`,
   `SimpleGraph.isPNegativeType_two_of_forall_finite_graph`,
   `SimpleGraph.exists_hilbert_isometry_of_forall_finite_graph`,
   `SimpleGraph.exists_barycenter_dist_sq_eq_of_isCATZeroSpace_of_isCBBZeroSpace`,
   `SimpleGraph.isPNegativeType_two_of_isCATZeroSpace_of_isCBBZeroSpace`,
   `SimpleGraph.isPNegativeType_two_of_meetsComparison_cycle_and_star`,
   `SimpleGraph.exists_closed_convex_hilbert_isometry_of_meetsComparison_cycle_and_star`)**:
   $K_{m,n}$-comparison for all $m, n \in \mathbb{N}$ implies $2$-negative type and a
   distance-preserving map into a real Hilbert space; every complete length metric space meeting
   both $C_4$- and $T_3$-comparison is simultaneously $\mathrm{CAT}(0)$ and $\mathrm{CBB}(0)$, has
   $2$-negative type via geodesic barycenters, and is isometrically equivalent to a closed convex
   subset of a real Hilbert space.

## Main declarations

* `SimpleGraph.starGraphFourIsoCompleteBipartite`,
  `SimpleGraph.cycleGraphFourIsoCompleteBipartite`.
* `SimpleGraph.dist_sq_diag_le_of_meetsComparison_cycleGraph_four`,
  `SimpleGraph.dist_sq_leaves_le_of_meetsComparison_starGraph_four`,
  `SimpleGraph.not_meetsComparison_cycleGraph_four_real_prod`,
  `SimpleGraph.not_meetsComparison_starGraph_four_real_prod`,
  `SimpleGraph.not_forall_meetsComparison_cycleGraph_four`,
  `SimpleGraph.not_forall_meetsComparison_starGraph_four`.
* `SimpleGraph.dist_sq_le_of_dist_eq_half_of_meetsComparison_cycleGraph_four`,
  `SimpleGraph.isCATZeroSpace_of_meetsComparison_cycleGraph_four`,
  `SimpleGraph.le_dist_sq_of_dist_eq_half_of_meetsComparison_starGraph_four`,
  `SimpleGraph.isCBBZeroSpace_of_meetsComparison_starGraph_four`,
  `SimpleGraph.existsUnique_midpoint_of_complete_length_meetsComparison_cycleGraph_four`,
  `SimpleGraph.isMengerConvex_of_complete_length_meetsComparison_cycleGraph_four`,
  `SimpleGraph.isGeodesicSpace_of_complete_length_meetsComparison_cycleGraph_four`,
  `SimpleGraph.isCATZeroSpace_of_complete_length_meetsComparison_cycleGraph_four`.
* `SimpleGraph.isPNegativeType_two_of_forall_completeBipartiteGraph`,
  `SimpleGraph.exists_hilbert_isometry_of_forall_completeBipartiteGraph`,
  `SimpleGraph.isPNegativeType_two_of_forall_finite_graph`,
  `SimpleGraph.exists_hilbert_isometry_of_forall_finite_graph`,
  `SimpleGraph.exists_barycenter_dist_sq_eq_of_isCATZeroSpace_of_isCBBZeroSpace`,
  `SimpleGraph.isPNegativeType_two_of_isCATZeroSpace_of_isCBBZeroSpace`,
  `SimpleGraph.isPNegativeType_two_of_meetsComparison_cycle_and_star`,
  `SimpleGraph.exists_closed_convex_hilbert_isometry_of_meetsComparison_cycle_and_star`.

## References

* Nina Lebedeva, Anton Petrunin, *Graph comparison meets Alexandrov*, arXiv:2212.08016 (2022)
  (source licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace SimpleGraph

universe u

/-! ### Special Graphs, Quadratic Inequalities, and Planar $\ell_\infty$ Counterexamples -/

/-- Canonical graph isomorphism between the tripod `starGraph (0 : Fin 4)` centered at `0` and the
complete bipartite graph `completeBipartiteGraph Unit (Fin 3)`, sending the center `0` to
`Sum.inl ()` and the leaves `j.succ` (`j : Fin 3`) to `Sum.inr j`. -/
def starGraphFourIsoCompleteBipartite :
    starGraph (0 : Fin 4) ≃g completeBipartiteGraph Unit (Fin 3) where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ ↦ rfl) i
  right_inv s := match s with
    | Sum.inl () => rfl
    | Sum.inr j => Fin.cases_succ j
  map_rel_iff' {a b} := by
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
      simp [starGraph_adj, completeBipartiteGraph_adj, Fin.succ_ne_zero,
        (Fin.succ_ne_zero _).symm, Fin.succ_inj]

@[simp, grind =] theorem starGraphFourIsoCompleteBipartite_zero :
    starGraphFourIsoCompleteBipartite 0 = Sum.inl () := by rfl

@[simp, grind =] theorem starGraphFourIsoCompleteBipartite_succ (j : Fin 3) :
    starGraphFourIsoCompleteBipartite j.succ = Sum.inr j := by rfl

@[simp, grind =] theorem starGraphFourIsoCompleteBipartite_symm_inl (u : Unit) :
    starGraphFourIsoCompleteBipartite.symm (Sum.inl u) = 0 := by rfl

@[simp, grind =] theorem starGraphFourIsoCompleteBipartite_symm_inr (j : Fin 3) :
    starGraphFourIsoCompleteBipartite.symm (Sum.inr j) = j.succ := by rfl

/-- Canonical graph isomorphism between the four-cycle `cycleGraph 4` and the complete bipartite
graph `completeBipartiteGraph (Fin 2) (Fin 2)`, sending even vertices `0, 2` to `Sum.inl 0,
Sum.inl 1` and odd vertices `1, 3` to `Sum.inr 0, Sum.inr 1`. -/
def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  invFun | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inr 0 => 1 | Sum.inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by rcases s with i | i <;> fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp only [completeBipartiteGraph_adj, Equiv.coe_fn_mk] <;> decide

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_zero :
    cycleGraphFourIsoCompleteBipartite 0 = Sum.inl 0 := by rfl

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_one :
    cycleGraphFourIsoCompleteBipartite 1 = Sum.inr 0 := by rfl

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_two :
    cycleGraphFourIsoCompleteBipartite 2 = Sum.inl 1 := by rfl

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_three :
    cycleGraphFourIsoCompleteBipartite 3 = Sum.inr 1 := by rfl

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_symm_inl_zero :
    cycleGraphFourIsoCompleteBipartite.symm (Sum.inl 0) = 0 := by rfl

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_symm_inl_one :
    cycleGraphFourIsoCompleteBipartite.symm (Sum.inl 1) = 2 := by rfl

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_symm_inr_zero :
    cycleGraphFourIsoCompleteBipartite.symm (Sum.inr 0) = 1 := by rfl

@[simp, grind =] theorem cycleGraphFourIsoCompleteBipartite_symm_inr_one :
    cycleGraphFourIsoCompleteBipartite.symm (Sum.inr 1) = 3 := by rfl

private lemma cycleGraph_four_adj_01 : (cycleGraph 4).Adj 0 1 := by decide

private lemma cycleGraph_four_adj_12 : (cycleGraph 4).Adj 1 2 := by decide

private lemma cycleGraph_four_adj_23 : (cycleGraph 4).Adj 2 3 := by decide

private lemma cycleGraph_four_adj_30 : (cycleGraph 4).Adj 3 0 := by decide

private lemma cycleGraph_four_not_adj_02 : ¬ (cycleGraph 4).Adj 0 2 := by decide

private lemma cycleGraph_four_not_adj_13 : ¬ (cycleGraph 4).Adj 1 3 := by decide

private lemma starGraph_four_adj_01 : (starGraph (0 : Fin 4)).Adj 0 1 := by decide

private lemma starGraph_four_adj_02 : (starGraph (0 : Fin 4)).Adj 0 2 := by decide

private lemma starGraph_four_adj_03 : (starGraph (0 : Fin 4)).Adj 0 3 := by decide

private lemma starGraph_four_not_adj_12 : ¬ (starGraph (0 : Fin 4)).Adj 1 2 := by decide

private lemma starGraph_four_not_adj_23 : ¬ (starGraph (0 : Fin 4)).Adj 2 3 := by decide

private lemma starGraph_four_not_adj_31 : ¬ (starGraph (0 : Fin 4)).Adj 3 1 := by decide

private lemma euler_four_point_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y₀ y₁ y₂ y₃ : E) :
    ‖y₀ - y₂‖ ^ 2 + ‖y₁ - y₃‖ ^ 2 + ‖(y₀ - y₁) + (y₂ - y₃)‖ ^ 2 =
      ‖y₀ - y₁‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 + ‖y₂ - y₃‖ ^ 2 + ‖y₃ - y₀‖ ^ 2 := by
  let u : E := y₀ - y₁
  let v : E := y₁ - y₂
  let w : E := y₂ - y₃
  have h02 : y₀ - y₂ = u + v := (sub_add_sub_cancel y₀ y₁ y₂).symm
  have h13 : y₁ - y₃ = v + w := (sub_add_sub_cancel y₁ y₂ y₃).symm
  have h03 : y₀ - y₃ = (u + v) + w := by dsimp only [u, v, w]; abel
  rw [norm_sub_rev y₃ y₀, h02, h13, h03]
  change ‖u + v‖ ^ 2 + ‖v + w‖ ^ 2 + ‖u + w‖ ^ 2 =
    ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 + ‖(u + v) + w‖ ^ 2
  have huv := norm_add_sq_real u v
  have hvw := norm_add_sq_real v w
  have huw := norm_add_sq_real u w
  have huvw := norm_add_sq_real (u + v) w
  rw [inner_add_left] at huvw
  linarith

/-- **Euler--Reshetnyak quadrilateral inequality under $C_4$-comparison.** If a pseudometric space
$X$ meets `(cycleGraph 4)`-comparison, then every quadruple $x_0, x_1, x_2, x_3 \in X$ satisfies
$\mathrm{dist}(x_0, x_2)^2 + \mathrm{dist}(x_1, x_3)^2 \le \mathrm{dist}(x_0, x_1)^2 +
\mathrm{dist}(x_1, x_2)^2 + \mathrm{dist}(x_2, x_3)^2 + \mathrm{dist}(x_3, x_0)^2$. -/
theorem dist_sq_diag_le_of_meetsComparison_cycleGraph_four {X : Type*} [PseudoMetricSpace X]
    (h : (cycleGraph 4).MeetsComparison X) (x₀ x₁ x₂ x₃ : X) :
    Dist.dist x₀ x₂ ^ 2 + Dist.dist x₁ x₃ ^ 2 ≤
      Dist.dist x₀ x₁ ^ 2 + Dist.dist x₁ x₂ ^ 2 + Dist.dist x₂ x₃ ^ 2 + Dist.dist x₃ x₀ ^ 2 := by
  obtain ⟨y, hy⟩ := meetsComparison_iff.mp h ![x₀, x₁, x₂, x₃]
  have h01 : ‖y 0 - y 1‖ ^ 2 ≤ Dist.dist x₀ x₁ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_adj cycleGraph_four_adj_01) 2
  have h12 : ‖y 1 - y 2‖ ^ 2 ≤ Dist.dist x₁ x₂ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_adj cycleGraph_four_adj_12) 2
  have h23 : ‖y 2 - y 3‖ ^ 2 ≤ Dist.dist x₂ x₃ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_adj cycleGraph_four_adj_23) 2
  have h30 : ‖y 3 - y 0‖ ^ 2 ≤ Dist.dist x₃ x₀ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_adj cycleGraph_four_adj_30) 2
  have h02 : Dist.dist x₀ x₂ ^ 2 ≤ ‖y 0 - y 2‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_not_adj cycleGraph_four_not_adj_02) 2
  have h13 : Dist.dist x₁ x₃ ^ 2 ≤ ‖y 1 - y 3‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_not_adj cycleGraph_four_not_adj_13) 2
  have heuler := euler_four_point_norm_sq (y 0) (y 1) (y 2) (y 3)
  have hnn : 0 ≤ ‖(y 0 - y 1) + (y 2 - y 3)‖ ^ 2 := sq_nonneg _
  linarith

private lemma star_four_point_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y₀ y₁ y₂ y₃ : E) :
    ‖y₁ - y₂‖ ^ 2 + ‖y₂ - y₃‖ ^ 2 + ‖y₃ - y₁‖ ^ 2 +
        ‖(y₁ - y₀) + (y₂ - y₀) + (y₃ - y₀)‖ ^ 2 =
      3 * (‖y₁ - y₀‖ ^ 2 + ‖y₂ - y₀‖ ^ 2 + ‖y₃ - y₀‖ ^ 2) := by
  let u₁ : E := y₁ - y₀
  let u₂ : E := y₂ - y₀
  let u₃ : E := y₃ - y₀
  have h12 : y₁ - y₂ = u₁ - u₂ := by dsimp only [u₁, u₂]; abel
  have h23 : y₂ - y₃ = u₂ - u₃ := by dsimp only [u₂, u₃]; abel
  have h31 : y₃ - y₁ = u₃ - u₁ := by dsimp only [u₃, u₁]; abel
  rw [h12, h23, h31]
  change ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₃‖ ^ 2 + ‖u₃ - u₁‖ ^ 2 + ‖(u₁ + u₂) + u₃‖ ^ 2 =
    3 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2)
  have s12 := norm_sub_sq_real u₁ u₂
  have s23 := norm_sub_sq_real u₂ u₃
  have s31 := norm_sub_sq_real u₃ u₁
  have a12 := norm_add_sq_real u₁ u₂
  have a123 := norm_add_sq_real (u₁ + u₂) u₃
  rw [inner_add_left] at a123
  rw [real_inner_comm u₁ u₃] at s31
  linarith

/-- **Tripod quadratic inequality under $T_3$-comparison.** If a pseudometric space $X$ meets
`(starGraph (0 : Fin 4))`-comparison, then every center $c \in X$ and triple of leaves
$a_1, a_2, a_3 \in X$ satisfy
$\mathrm{dist}(a_1, a_2)^2 + \mathrm{dist}(a_2, a_3)^2 + \mathrm{dist}(a_3, a_1)^2 \le
3 (\mathrm{dist}(c, a_1)^2 + \mathrm{dist}(c, a_2)^2 + \mathrm{dist}(c, a_3)^2)$. -/
theorem dist_sq_leaves_le_of_meetsComparison_starGraph_four {X : Type*} [PseudoMetricSpace X]
    (h : (starGraph (0 : Fin 4)).MeetsComparison X) (c a₁ a₂ a₃ : X) :
    Dist.dist a₁ a₂ ^ 2 + Dist.dist a₂ a₃ ^ 2 + Dist.dist a₃ a₁ ^ 2 ≤
      3 * (Dist.dist c a₁ ^ 2 + Dist.dist c a₂ ^ 2 + Dist.dist c a₃ ^ 2) := by
  obtain ⟨y, hy⟩ := meetsComparison_iff.mp h ![c, a₁, a₂, a₃]
  have h01 : ‖y 1 - y 0‖ ^ 2 ≤ Dist.dist c a₁ ^ 2 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_adj starGraph_four_adj_01) 2
  have h02 : ‖y 2 - y 0‖ ^ 2 ≤ Dist.dist c a₂ ^ 2 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_adj starGraph_four_adj_02) 2
  have h03 : ‖y 3 - y 0‖ ^ 2 ≤ Dist.dist c a₃ ^ 2 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_adj starGraph_four_adj_03) 2
  have h12 : Dist.dist a₁ a₂ ^ 2 ≤ ‖y 1 - y 2‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_not_adj starGraph_four_not_adj_12) 2
  have h23 : Dist.dist a₂ a₃ ^ 2 ≤ ‖y 2 - y 3‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_not_adj starGraph_four_not_adj_23) 2
  have h31 : Dist.dist a₃ a₁ ^ 2 ≤ ‖y 3 - y 1‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy.dist_le_of_not_adj starGraph_four_not_adj_31) 2
  have hstar := star_four_point_norm_sq (y 0) (y 1) (y 2) (y 3)
  have hnn : 0 ≤ ‖(y 1 - y 0) + (y 2 - y 0) + (y 3 - y 0)‖ ^ 2 := sq_nonneg _
  linarith

/-- The plane `ℝ × ℝ` equipped with its supremum metric fails `(cycleGraph 4)`-comparison. -/
theorem not_meetsComparison_cycleGraph_four_real_prod :
    ¬ (cycleGraph 4).MeetsComparison (ℝ × ℝ) := by
  intro h
  have hineq := dist_sq_diag_le_of_meetsComparison_cycleGraph_four h
    ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (-1 : ℝ)) ((-1 : ℝ), (0 : ℝ))
  norm_num [Prod.dist_eq, Real.dist_eq] at hineq

/-- The plane `ℝ × ℝ` equipped with its supremum metric fails `(starGraph (0 : Fin 4))`-comparison.
-/
theorem not_meetsComparison_starGraph_four_real_prod :
    ¬ (starGraph (0 : Fin 4)).MeetsComparison (ℝ × ℝ) := by
  intro h
  have hineq := dist_sq_leaves_le_of_meetsComparison_starGraph_four h
    ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) ((-1 : ℝ), (0 : ℝ))
  norm_num [Prod.dist_eq, Real.dist_eq] at hineq

/-- In every universe `u`, not all metric spaces meet `(cycleGraph 4)`-comparison. -/
theorem not_forall_meetsComparison_cycleGraph_four :
    ¬ (∀ (X : Type u) [MetricSpace X], (cycleGraph 4).MeetsComparison X) := by
  intro h
  let ms : MetricSpace (ULift.{u} (ℝ × ℝ)) :=
    MetricSpace.induced ULift.down ULift.down_injective inferInstance
  have hisom : @Isometry (ℝ × ℝ) (ULift.{u} (ℝ × ℝ)) inferInstance ms.toPseudoEMetricSpace
      ULift.up :=
    @Isometry.of_dist_eq (ℝ × ℝ) (ULift.{u} (ℝ × ℝ)) inferInstance ms.toPseudoMetricSpace
      ULift.up fun _ _ ↦ rfl
  exact not_meetsComparison_cycleGraph_four_real_prod
    (@MeetsComparison.of_isometry _ (ℝ × ℝ) (ULift.{u} (ℝ × ℝ)) inferInstance
      ms.toPseudoMetricSpace (cycleGraph 4) ULift.up hisom (@h (ULift.{u} (ℝ × ℝ)) ms))

/-- In every universe `u`, not all metric spaces meet `(starGraph (0 : Fin 4))`-comparison. -/
theorem not_forall_meetsComparison_starGraph_four :
    ¬ (∀ (X : Type u) [MetricSpace X], (starGraph (0 : Fin 4)).MeetsComparison X) := by
  intro h
  let ms : MetricSpace (ULift.{u} (ℝ × ℝ)) :=
    MetricSpace.induced ULift.down ULift.down_injective inferInstance
  have hisom : @Isometry (ℝ × ℝ) (ULift.{u} (ℝ × ℝ)) inferInstance ms.toPseudoEMetricSpace
      ULift.up :=
    @Isometry.of_dist_eq (ℝ × ℝ) (ULift.{u} (ℝ × ℝ)) inferInstance ms.toPseudoMetricSpace
      ULift.up fun _ _ ↦ rfl
  exact not_meetsComparison_starGraph_four_real_prod
    (@MeetsComparison.of_isometry _ (ℝ × ℝ) (ULift.{u} (ℝ × ℝ)) inferInstance
      ms.toPseudoMetricSpace (starGraph (0 : Fin 4)) ULift.up hisom (@h (ULift.{u} (ℝ × ℝ)) ms))

/-! ### Alexandrov $\mathrm{CAT}(0)$, $\mathrm{CBB}(0)$, and Geodesic Completeness Bridges -/

private lemma midpoint_rigidity_lp {m₀ p₁ p₂ : lp (fun _ : ℕ ↦ ℝ) 2} {L : ℝ}
    (h1 : Dist.dist m₀ p₁ ≤ L / 2) (h2 : Dist.dist m₀ p₂ ≤ L / 2) (h12 : L ≤ Dist.dist p₁ p₂) :
    m₀ = midpoint ℝ p₁ p₂ ∧ Dist.dist p₁ p₂ = L := by
  have htri : Dist.dist p₁ p₂ ≤ Dist.dist p₁ m₀ + Dist.dist m₀ p₂ := dist_triangle p₁ m₀ p₂
  rw [_root_.dist_comm p₁ m₀] at htri
  have heq : Dist.dist p₁ p₂ = L := by linarith
  have hapoll :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq m₀ p₁ p₂
  have h1_sq : Dist.dist m₀ p₁ ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  have h2_sq : Dist.dist m₀ p₂ ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  rw [heq] at hapoll
  have hmid_sq : Dist.dist m₀ (midpoint ℝ p₁ p₂) ^ 2 ≤ 0 := by linarith
  have hmid_zero : Dist.dist m₀ (midpoint ℝ p₁ p₂) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hmid_sq (sq_nonneg _))
  exact ⟨dist_eq_zero.mp hmid_zero, heq⟩

/-- **Bruhat--Tits midpoint inequality under $C_4$-comparison.** In any pseudometric space $X$
meeting `(cycleGraph 4)`-comparison, every exact metric midpoint $m$ of $x, y \in X$ and every
$z \in X$ satisfy
$\mathrm{dist}(z, m)^2 \le \frac{1}{2}(\mathrm{dist}(z, x)^2 + \mathrm{dist}(z, y)^2) -
\frac{1}{4}\mathrm{dist}(x, y)^2$. -/
theorem dist_sq_le_of_dist_eq_half_of_meetsComparison_cycleGraph_four {X : Type*}
    [PseudoMetricSpace X] (h : (cycleGraph 4).MeetsComparison X) {x y m : X}
    (hx : Dist.dist x m = Dist.dist x y / 2) (hy : Dist.dist m y = Dist.dist x y / 2) (z : X) :
    Dist.dist z m ^ 2 ≤ (Dist.dist z x ^ 2 + Dist.dist z y ^ 2) / 2 - Dist.dist x y ^ 2 / 4 := by
  obtain ⟨q, hq⟩ := meetsComparison_iff.mp h ![x, m, y, z]
  have h01 : Dist.dist (q 1) (q 0) ≤ Dist.dist x y / 2 := by
    rw [_root_.dist_comm]
    exact (hq.dist_le_of_adj cycleGraph_four_adj_01).trans_eq hx
  have h12 : Dist.dist (q 1) (q 2) ≤ Dist.dist x y / 2 :=
    (hq.dist_le_of_adj cycleGraph_four_adj_12).trans_eq hy
  have h02 : Dist.dist x y ≤ Dist.dist (q 0) (q 2) :=
    hq.dist_le_of_not_adj cycleGraph_four_not_adj_02
  obtain ⟨hq1_mid, hq02_eq⟩ := midpoint_rigidity_lp h01 h12 h02
  have hzm : Dist.dist z m ^ 2 ≤ Dist.dist (q 3) (q 1) ^ 2 := by
    rw [_root_.dist_comm z m, _root_.dist_comm (q 3) (q 1)]
    exact pow_le_pow_left₀ dist_nonneg (hq.dist_le_of_not_adj cycleGraph_four_not_adj_13) 2
  have h30 : Dist.dist (q 3) (q 0) ^ 2 ≤ Dist.dist z x ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hq.dist_le_of_adj cycleGraph_four_adj_30) 2
  have h32 : Dist.dist (q 3) (q 2) ^ 2 ≤ Dist.dist z y ^ 2 := by
    rw [_root_.dist_comm (q 3) (q 2), _root_.dist_comm z y]
    exact pow_le_pow_left₀ dist_nonneg (hq.dist_le_of_adj cycleGraph_four_adj_23) 2
  have hapoll :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (q 3) (q 0) (q 2)
  rw [← hq1_mid, hq02_eq] at hapoll
  linarith

/-- Every geodesic pseudometric space meeting `(cycleGraph 4)`-comparison is a $\mathrm{CAT}(0)$
space. -/
theorem isCATZeroSpace_of_meetsComparison_cycleGraph_four {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (h : (cycleGraph 4).MeetsComparison X) :
    TauCeti.IsCATZeroSpace X where
  toIsGeodesicSpace := ‹_›
  dist_sq_le_of_dist_eq_half hx hy z :=
    dist_sq_le_of_dist_eq_half_of_meetsComparison_cycleGraph_four h hx hy z

/-- **Reverse Alexandrov midpoint inequality under $T_3$-comparison.** In any pseudometric space
$X$ meeting `(starGraph (0 : Fin 4))`-comparison, every exact metric midpoint $m$ of $x, y \in X$
and every $z \in X$ satisfy
$\frac{1}{2}(\mathrm{dist}(z, x)^2 + \mathrm{dist}(z, y)^2) - \frac{1}{4}\mathrm{dist}(x, y)^2 \le
\mathrm{dist}(z, m)^2$. -/
theorem le_dist_sq_of_dist_eq_half_of_meetsComparison_starGraph_four {X : Type*}
    [PseudoMetricSpace X] (h : (starGraph (0 : Fin 4)).MeetsComparison X) {x y m : X}
    (hx : Dist.dist x m = Dist.dist x y / 2) (hy : Dist.dist m y = Dist.dist x y / 2) (z : X) :
    (Dist.dist z x ^ 2 + Dist.dist z y ^ 2) / 2 - Dist.dist x y ^ 2 / 4 ≤ Dist.dist z m ^ 2 := by
  obtain ⟨q, hq⟩ := meetsComparison_iff.mp h ![m, x, y, z]
  have h01 : Dist.dist (q 0) (q 1) ≤ Dist.dist x y / 2 := by
    refine (hq.dist_le_of_adj starGraph_four_adj_01).trans_eq ?_
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, _root_.dist_comm m x] using hx
  have h02 : Dist.dist (q 0) (q 2) ≤ Dist.dist x y / 2 :=
    (hq.dist_le_of_adj starGraph_four_adj_02).trans_eq hy
  have h12 : Dist.dist x y ≤ Dist.dist (q 1) (q 2) :=
    hq.dist_le_of_not_adj starGraph_four_not_adj_12
  obtain ⟨hq0_mid, hq12_eq⟩ := midpoint_rigidity_lp h01 h02 h12
  have h03 : Dist.dist (q 3) (q 0) ^ 2 ≤ Dist.dist z m ^ 2 := by
    rw [_root_.dist_comm (q 3) (q 0), _root_.dist_comm z m]
    exact pow_le_pow_left₀ dist_nonneg (hq.dist_le_of_adj starGraph_four_adj_03) 2
  have h31 : Dist.dist z x ^ 2 ≤ Dist.dist (q 3) (q 1) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hq.dist_le_of_not_adj starGraph_four_not_adj_31) 2
  have h32 : Dist.dist z y ^ 2 ≤ Dist.dist (q 3) (q 2) ^ 2 := by
    rw [_root_.dist_comm z y, _root_.dist_comm (q 3) (q 2)]
    exact pow_le_pow_left₀ dist_nonneg (hq.dist_le_of_not_adj starGraph_four_not_adj_23) 2
  have hapoll :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (q 3) (q 1) (q 2)
  rw [← hq0_mid, hq12_eq] at hapoll
  linarith

/-- Every geodesic pseudometric space meeting `(starGraph (0 : Fin 4))`-comparison is a
$\mathrm{CBB}(0)$ space. -/
theorem isCBBZeroSpace_of_meetsComparison_starGraph_four {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (h : (starGraph (0 : Fin 4)).MeetsComparison X) :
    TauCeti.IsCBBZeroSpace X where
  toIsGeodesicSpace := ‹_›
  le_dist_sq_of_dist_eq_half hx hy z :=
    le_dist_sq_of_dist_eq_half_of_meetsComparison_starGraph_four h hx hy z

private lemma exists_approx_midpoint_of_isLengthSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsLengthSpace X] (p q : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : X, Dist.dist p m = Dist.dist p q / 2 ∧ Dist.dist m q ≤ Dist.dist p q / 2 + ε := by
  let L : ℝ := Dist.dist p q
  have hL_nonneg : 0 ≤ L := dist_nonneg
  obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
    (x := p) (y := q) (r := L + ε) (by linarith)
  have hcont : ContinuousOn (fun t : ℝ ↦ Dist.dist p (γ t)) (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hivt : L / 2 ∈ Icc (Dist.dist p (γ 0)) (Dist.dist p (γ 1)) := by
    rw [hγ.source, hγ.target, _root_.dist_self]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc zero_le_one hcont hivt
  refine ⟨γ t, hpt, ?_⟩
  have hsplit := eVariationOn.Icc_add_Icc γ (s := Set.univ) ht.1 ht.2 (Set.mem_univ t)
  simp only [Set.univ_inter] at hsplit
  have he1 : EDist.edist p (γ t) ≤ eVariationOn γ (Icc 0 t) := by
    simpa only [hγ.source] using
      eVariationOn.edist_le γ (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  have he2 : EDist.edist (γ t) q ≤ eVariationOn γ (Icc t 1) := by
    simpa only [hγ.target] using
      eVariationOn.edist_le γ (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
  have he_lt : EDist.edist p (γ t) + EDist.edist (γ t) q < ENNReal.ofReal (L + ε) :=
    (add_le_add he1 he2).trans_lt (hsplit.trans_lt hlen)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at he_lt
  have hsum_lt : Dist.dist p (γ t) + Dist.dist (γ t) q < L + ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp he_lt
  linarith

/-- In a complete metric space that is a length space and meets `(cycleGraph 4)`-comparison, every
pair of points `x, y : X` admits a unique exact metric midpoint. -/
theorem existsUnique_midpoint_of_complete_length_meetsComparison_cycleGraph_four {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (h : (cycleGraph 4).MeetsComparison X) (x y : X) :
    ∃! m : X, Dist.dist x m = Dist.dist x y / 2 ∧ Dist.dist m y = Dist.dist x y / 2 := by
  let L : ℝ := Dist.dist x y
  have hL_nonneg : 0 ≤ L := dist_nonneg
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ one_div_pos.mpr (by positivity)
  choose m hm_left hm_right using
    fun n : ℕ ↦ exists_approx_midpoint_of_isLengthSpace x y (hε_pos n)
  have hpair_sq : ∀ n k : ℕ,
      Dist.dist (m n) (m k) ^ 2 ≤ (L * ε n + ε n ^ 2) + (L * ε k + ε k ^ 2) := fun n k ↦ by
    have hquad := dist_sq_diag_le_of_meetsComparison_cycleGraph_four h x (m n) y (m k)
    have hmn_x : Dist.dist x (m n) ^ 2 = (L / 2) ^ 2 := by rw [hm_left n]
    have hmk_x : Dist.dist (m k) x ^ 2 = (L / 2) ^ 2 := by rw [_root_.dist_comm, hm_left k]
    have hmn_y : Dist.dist (m n) y ^ 2 ≤ (L / 2 + ε n) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hm_right n) 2
    have hmk_y : Dist.dist y (m k) ^ 2 ≤ (L / 2 + ε k) ^ 2 := by
      rw [_root_.dist_comm]
      exact pow_le_pow_left₀ dist_nonneg (hm_right k) 2
    change L ^ 2 + Dist.dist (m n) (m k) ^ 2 ≤ _ at hquad
    linarith
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have herr_tendsto : Tendsto (fun n : ℕ ↦ L * ε n + ε n ^ 2) atTop (𝓝 0) := by
    simpa using (hε_tendsto.const_mul L).add (hε_tendsto.pow 2)
  have hcauchy : CauchySeq m := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hδ_sq_half : 0 < δ ^ 2 / 2 := half_pos (sq_pos_of_pos hδ)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (herr_tendsto.eventually (gt_mem_nhds hδ_sq_half))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hsq_lt : Dist.dist (m n) (m k) ^ 2 < δ ^ 2 := by
      linarith [hpair_sq n k, hN n hn, hN k hk]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq_lt
  obtain ⟨m₀, hm₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hleft₀ : Dist.dist x m₀ = L / 2 := by
    have htend1 : Tendsto (fun n ↦ Dist.dist x (m n)) atTop (𝓝 (Dist.dist x m₀)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hm₀
    have htend2 : Tendsto (fun n : ℕ ↦ Dist.dist x (m n)) atTop (𝓝 (L / 2)) := by
      simpa only [hm_left] using tendsto_const_nhds
    exact tendsto_nhds_unique htend1 htend2
  have hright₀ : Dist.dist m₀ y = L / 2 := by
    have htend1 : Tendsto (fun n ↦ Dist.dist (m n) y) atTop (𝓝 (Dist.dist m₀ y)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hm₀
    have hlower : ∀ n : ℕ, L / 2 ≤ Dist.dist (m n) y := fun n ↦ by
      have htri := dist_triangle x (m n) y
      have hmn := hm_left n
      change L ≤ _ at htri
      linarith
    have hupper_tendsto : Tendsto (fun n : ℕ ↦ L / 2 + ε n) atTop (𝓝 (L / 2)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have htend2 : Tendsto (fun n ↦ Dist.dist (m n) y) atTop (𝓝 (L / 2)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto hlower hm_right
    exact tendsto_nhds_unique htend1 htend2
  refine ⟨m₀, ⟨hleft₀, hright₀⟩, fun m' ⟨hm'_left, hm'_right⟩ ↦ ?_⟩
  have hquad := dist_sq_diag_le_of_meetsComparison_cycleGraph_four h x m₀ y m'
  rw [hleft₀, hright₀, _root_.dist_comm y m', hm'_right, _root_.dist_comm m' x, hm'_left] at hquad
  change L ^ 2 + Dist.dist m₀ m' ^ 2 ≤ _ at hquad
  have hsq_le : Dist.dist m₀ m' ^ 2 ≤ 0 := by linarith
  have hdist_zero : Dist.dist m₀ m' = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq_le (sq_nonneg _))
  exact (dist_eq_zero.mp hdist_zero).symm

/-- Every complete length metric space meeting `(cycleGraph 4)`-comparison is Menger-convex. -/
theorem isMengerConvex_of_complete_length_meetsComparison_cycleGraph_four {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (h : (cycleGraph 4).MeetsComparison X) :
    Metric.IsMengerConvex X where
  exists_strict_between x y hxy := by
    obtain ⟨m, ⟨hxm, hmy⟩, -⟩ :=
      existsUnique_midpoint_of_complete_length_meetsComparison_cycleGraph_four h x y
    have hpos : 0 < Dist.dist x y := dist_pos.mpr hxy
    refine ⟨m, ?_, ?_, by linarith⟩
    · intro hmx
      rw [hmx, _root_.dist_self] at hxm
      linarith
    · intro hmy_eq
      rw [hmy_eq, _root_.dist_self] at hmy
      linarith

/-- Every complete length metric space meeting `(cycleGraph 4)`-comparison is a geodesic space. -/
theorem isGeodesicSpace_of_complete_length_meetsComparison_cycleGraph_four {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (h : (cycleGraph 4).MeetsComparison X) :
    TauCeti.IsGeodesicSpace X :=
  @Metric.menger_isGeodesicSpace X _ _
    (isMengerConvex_of_complete_length_meetsComparison_cycleGraph_four h)

/-- Every complete length metric space meeting `(cycleGraph 4)`-comparison is a $\mathrm{CAT}(0)$
space. -/
theorem isCATZeroSpace_of_complete_length_meetsComparison_cycleGraph_four {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (h : (cycleGraph 4).MeetsComparison X) :
    TauCeti.IsCATZeroSpace X :=
  @isCATZeroSpace_of_meetsComparison_cycleGraph_four X _
    (isGeodesicSpace_of_complete_length_meetsComparison_cycleGraph_four h) h

/-! ### Complete Bipartite Comparisons, Schoenberg Embedding, and Flat Alexandrov Spaces -/

/-- **Complete bipartite comparison implies $2$-negative type.** If a pseudometric space $X$ meets
`(completeBipartiteGraph (Fin m) (Fin n))`-comparison for all $m, n \in \mathbb{N}$, then $X$ has
$2$-negative type. -/
theorem isPNegativeType_two_of_forall_completeBipartiteGraph {X : Type*} [PseudoMetricSpace X]
    (h : ∀ m n : ℕ, (completeBipartiteGraph (Fin m) (Fin n)).MeetsComparison X) :
    Metric.IsPNegativeType 2 X := by
  have hpow : ∀ a b : X, Metric.distPow 2 a b = Dist.dist a b ^ 2 := fun a b ↦ by
    rw [Metric.distPow_of_pos two_pos, ← Real.rpow_natCast, Nat.cast_ofNat]
  rw [Metric.isPNegativeType_iff_isConditionallyNegDef]
  refine (TauCeti.isConditionallyNegDef_iff.mpr ⟨fun a b ↦ by simp [_root_.dist_comm], ?_⟩).congr
    fun a b ↦ (hpow a b).symm
  intro N v c hc
  classical
  let Spos := {i : Fin N // 0 ≤ c i}
  let Sneg := {i : Fin N // ¬ 0 ≤ c i}
  let m : ℕ := Fintype.card Spos
  let n : ℕ := Fintype.card Sneg
  let iso : completeBipartiteGraph Spos Sneg ≃g completeBipartiteGraph (Fin m) (Fin n) :=
    completeBipartiteGraphCongr (Fintype.equivFin Spos) (Fintype.equivFin Sneg)
  have hbip : (completeBipartiteGraph Spos Sneg).MeetsComparison X :=
    MeetsComparison.of_iso iso (h m n)
  let φ : Spos ⊕ Sneg ≃ Fin N := Equiv.sumCompl (fun i : Fin N ↦ 0 ≤ c i)
  obtain ⟨y₀, hy₀⟩ := meetsComparison_iff.mp hbip (v ∘ φ)
  let y : Fin N → lp (fun _ : ℕ ↦ ℝ) 2 := y₀ ∘ φ.symm
  have hterm : ∀ i j : Fin N,
      c i * c j * Dist.dist (v i) (v j) ^ 2 ≤ c i * c j * ‖y i - y j‖ ^ 2 := fun i j ↦ by
    let s : Spos ⊕ Sneg := φ.symm i
    let t : Spos ⊕ Sneg := φ.symm j
    have hs : φ s = i := φ.apply_symm_apply i
    have ht : φ t = j := φ.apply_symm_apply j
    have hyi : y i = y₀ s := rfl
    have hyj : y j = y₀ t := rfl
    rw [hyi, hyj, ← hs, ← ht, ← dist_eq_norm]
    rcases s with a | a <;> rcases t with b | b
    · have hprod : 0 ≤ c (φ (Sum.inl a)) * c (φ (Sum.inl b)) := mul_nonneg a.property b.property
      have hnadj : ¬ (completeBipartiteGraph Spos Sneg).Adj (Sum.inl a) (Sum.inl b) := by
        simp [completeBipartiteGraph_adj]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (hy₀.dist_le_of_not_adj hnadj) 2) hprod
    · have hprod : c (φ (Sum.inl a)) * c (φ (Sum.inr b)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos a.property (not_le.mp b.property).le
      have hadj : (completeBipartiteGraph Spos Sneg).Adj (Sum.inl a) (Sum.inr b) := by
        simp [completeBipartiteGraph_adj]
      exact mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ dist_nonneg (hy₀.dist_le_of_adj hadj) 2) hprod
    · have hprod : c (φ (Sum.inr a)) * c (φ (Sum.inl b)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_le.mp a.property).le b.property
      have hadj : (completeBipartiteGraph Spos Sneg).Adj (Sum.inr a) (Sum.inl b) := by
        simp [completeBipartiteGraph_adj]
      exact mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ dist_nonneg (hy₀.dist_le_of_adj hadj) 2) hprod
    · have hprod : 0 ≤ c (φ (Sum.inr a)) * c (φ (Sum.inr b)) :=
        mul_nonneg_of_nonpos_of_nonpos (not_le.mp a.property).le (not_le.mp b.property).le
      have hnadj : ¬ (completeBipartiteGraph Spos Sneg).Adj (Sum.inr a) (Sum.inr b) := by
        simp [completeBipartiteGraph_adj]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (hy₀.dist_le_of_not_adj hnadj) 2) hprod
  have hsum_le : (∑ i : Fin N, ∑ j : Fin N, c i * c j * Dist.dist (v i) (v j) ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * ‖y i - y j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  exact hsum_le.trans (TauCeti.isConditionallyNegDef_norm_sub_sq.fin_sum_nonpos y hc)

/-- **Schoenberg Hilbert-space embedding from complete bipartite comparisons.** Every pseudometric
space $X$ meeting `(completeBipartiteGraph (Fin m) (Fin n))`-comparison for all $m, n \in
\mathbb{N}$ admits a distance-preserving map into a real Hilbert space in the same universe. -/
theorem exists_hilbert_isometry_of_forall_completeBipartiteGraph {X : Type u} [PseudoMetricSpace X]
    (h : ∀ m n : ℕ, (completeBipartiteGraph (Fin m) (Fin n)).MeetsComparison X) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : X → H), Isometry Φ :=
  Metric.isPNegativeType_two_iff_exists_hilbert_isometry.mp
    (isPNegativeType_two_of_forall_completeBipartiteGraph h)

/-- If a pseudometric space $X$ meets $G$-comparison for every finite simple graph
`G : SimpleGraph (Fin n)` (`n : ℕ`), then $X$ has $2$-negative type. -/
theorem isPNegativeType_two_of_forall_finite_graph {X : Type*} [PseudoMetricSpace X]
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.MeetsComparison X) :
    Metric.IsPNegativeType 2 X := by
  refine isPNegativeType_two_of_forall_completeBipartiteGraph fun m n ↦ ?_
  have hc : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  exact ((completeBipartiteGraph (Fin m) (Fin n)).overFinIso hc).meetsComparison_iff.mpr
    (h (m + n) ((completeBipartiteGraph (Fin m) (Fin n)).overFin hc))

/-- If a pseudometric space $X$ meets $G$-comparison for every finite simple graph
`G : SimpleGraph (Fin n)` (`n : ℕ`), then $X$ admits a distance-preserving map into a real Hilbert
space in the same universe. -/
theorem exists_hilbert_isometry_of_forall_finite_graph {X : Type u} [PseudoMetricSpace X]
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.MeetsComparison X) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : X → H), Isometry Φ :=
  Metric.isPNegativeType_two_iff_exists_hilbert_isometry.mp
    (isPNegativeType_two_of_forall_finite_graph h)

private lemma scaled_barycenter_identity {X ι : Type*} [PseudoMetricSpace X] {s : Finset ι}
    (p : ι → X) {u : ι → ℝ} {S : ℝ} (hS : S ≠ 0) {b : X}
    (hb : ∀ z : X, Dist.dist z b ^ 2 = (∑ i ∈ s, (u i / S) * Dist.dist z (p i) ^ 2) -
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (u i / S) * (u j / S) * Dist.dist (p i) (p j) ^ 2)
    (z : X) :
    S ^ 2 * Dist.dist z b ^ 2 =
      S * (∑ i ∈ s, u i * Dist.dist z (p i) ^ 2) -
        (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, u i * u j * Dist.dist (p i) (p j) ^ 2 := by
  have h1 : S * (∑ i ∈ s, (u i / S) * Dist.dist z (p i) ^ 2) =
      ∑ i ∈ s, u i * Dist.dist z (p i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hS]
  have h2 : S ^ 2 * (∑ i ∈ s, ∑ j ∈ s, (u i / S) * (u j / S) * Dist.dist (p i) (p j) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, u i * u j * Dist.dist (p i) (p j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : S ^ 2 * (u i / S * (u j / S)) = u i * u j := by field_simp [hS]
    rw [← mul_assoc, hmul]
  calc S ^ 2 * Dist.dist z b ^ 2
      = S * (S * ∑ i ∈ s, (u i / S) * Dist.dist z (p i) ^ 2) -
          (1 / 2 : ℝ) *
            (S ^ 2 * ∑ i ∈ s, ∑ j ∈ s, (u i / S) * (u j / S) * Dist.dist (p i) (p j) ^ 2) := by
        rw [hb z]; ring
    _ = _ := by rw [h1, h2]

/-- **Geodesic barycenter identity in flat Alexandrov spaces.** In any pseudometric space $X$ that
is simultaneously $\mathrm{CAT}(0)$ and $\mathrm{CBB}(0)$, every nonempty finite family of points
`p : ι → X` (`s : Finset ι`, `s.Nonempty`) with nonnegative weights `w : ι → ℝ` summing to `1` on
`s` admits a barycenter `b : X` such that
$\mathrm{dist}(z, b)^2 = \sum_{i \in s} w_i\, \mathrm{dist}(z, p_i)^2 -
\frac{1}{2} \sum_{i \in s} \sum_{j \in s} w_i w_j\, \mathrm{dist}(p_i, p_j)^2$ for every $z \in X$.
-/
theorem exists_barycenter_dist_sq_eq_of_isCATZeroSpace_of_isCBBZeroSpace {X ι : Type*}
    [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X] [TauCeti.IsCBBZeroSpace X] {s : Finset ι}
    (hs : s.Nonempty) (p : ι → X) {w : ι → ℝ} (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) :
    ∃ b : X, ∀ z : X,
      Dist.dist z b ^ 2 =
        (∑ i ∈ s, w i * Dist.dist z (p i) ^ 2) -
          (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * Dist.dist (p i) (p j) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction generalizing w with
  | singleton a =>
    have hwa : w a = 1 := by simpa using hw₁
    exact ⟨p a, fun z ↦ by simp [hwa, _root_.dist_self]⟩
  | cons a t hat ht ih =>
    rw [Finset.sum_cons] at hw₁
    have hwa : 0 ≤ w a := hw₀ a (Finset.mem_cons_self a t)
    have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ hw₀ i (Finset.mem_cons.mpr (Or.inr hi))
    let S : ℝ := ∑ i ∈ t, w i
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hwt
    have hwa_add : w a + S = 1 := hw₁
    rcases hS_nonneg.eq_or_lt with hS_zero | hS_pos
    · have hwt_zero : ∀ i ∈ t, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hwt).mp hS_zero.symm
      have hwa_one : w a = 1 := by linarith
      refine ⟨p a, fun z ↦ ?_⟩
      have hsum1 : ∑ i ∈ t, w i * Dist.dist z (p i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwt_zero i hi]
      have hsum2 : ∑ j ∈ t, w a * w j * Dist.dist (p a) (p j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hwt_zero j hj]
      have hsum3 :
          ∑ i ∈ t, ∑ j ∈ Finset.cons a t hat, w i * w j * Dist.dist (p i) (p j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          Finset.sum_eq_zero fun j _ ↦ by simp [hwt_zero i hi]
      rw [Finset.sum_cons, hsum1, Finset.sum_cons, hsum3, add_zero, Finset.sum_cons, hsum2,
        hwa_one, _root_.dist_self]
      ring
    · obtain ⟨b', hb'⟩ := ih (w := fun i ↦ w i / S)
        (fun i hi ↦ div_nonneg (hwt i hi) hS_pos.le)
        (by rw [← Finset.sum_div]; exact div_self hS_pos.ne')
      let A : X → ℝ := fun z ↦ ∑ i ∈ t, w i * Dist.dist z (p i) ^ 2
      let B : ℝ := ∑ i ∈ t, ∑ j ∈ t, w i * w j * Dist.dist (p i) (p j) ^ 2
      have hb'_scaled : ∀ z : X, S ^ 2 * Dist.dist z b' ^ 2 = S * A z - (1 / 2 : ℝ) * B :=
        fun z ↦ scaled_barycenter_identity p hS_pos.ne' hb' z
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment b' (p a)
      have hwa_Icc : w a ∈ Icc (0 : ℝ) 1 := ⟨hwa, by linarith⟩
      refine ⟨γ (w a), fun z ↦ ?_⟩
      have hflat := hγ.dist_sq_eq z hwa_Icc
      have h1_sub : 1 - w a = S := by linarith
      have hwa_eq : w a = 1 - S := by linarith
      rw [h1_sub, _root_.dist_comm b' (p a)] at hflat
      have hS_lhs : S * Dist.dist z (γ (w a)) ^ 2 =
          S * ((w a * Dist.dist z (p a) ^ 2 + A z) -
            (1 / 2 : ℝ) * (2 * w a * A (p a) + B)) := by
        calc S * Dist.dist z (γ (w a)) ^ 2
            = (S ^ 2 * Dist.dist z b' ^ 2) + S * w a * Dist.dist z (p a) ^ 2 -
                w a * (S ^ 2 * Dist.dist (p a) b' ^ 2) := by
              rw [hflat]; ring
          _ = (S * A z - (1 / 2 : ℝ) * B) + S * w a * Dist.dist z (p a) ^ 2 -
                w a * (S * A (p a) - (1 / 2 : ℝ) * B) := by
              rw [hb'_scaled z, hb'_scaled (p a)]
          _ = S * ((w a * Dist.dist z (p a) ^ 2 + A z) -
                (1 / 2 : ℝ) * (2 * w a * A (p a) + B)) := by
              rw [hwa_eq]; ring
      have hzb := mul_left_cancel₀ hS_pos.ne' hS_lhs
      have hdouble :
          (∑ i ∈ Finset.cons a t hat, ∑ j ∈ Finset.cons a t hat,
            w i * w j * Dist.dist (p i) (p j) ^ 2) = 2 * w a * A (p a) + B := by
        simp only [Finset.sum_cons, _root_.dist_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, zero_add, Finset.sum_add_distrib]
        have hrow : (∑ j ∈ t, w a * w j * Dist.dist (p a) (p j) ^ 2) = w a * A (p a) := by
          dsimp only [A]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hcol : (∑ i ∈ t, w i * w a * Dist.dist (p i) (p a) ^ 2) = w a * A (p a) := by
          dsimp only [A]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.dist_comm (p i) (p a)]; ring
        rw [hrow, hcol]
        dsimp only [B]
        ring
      rw [hzb, Finset.sum_cons, hdouble]

/-- Every pseudometric space that is simultaneously $\mathrm{CAT}(0)$ and $\mathrm{CBB}(0)$ has
$2$-negative type. -/
theorem isPNegativeType_two_of_isCATZeroSpace_of_isCBBZeroSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] [TauCeti.IsCBBZeroSpace X] :
    Metric.IsPNegativeType 2 X := by
  have hpow : ∀ a b : X, Metric.distPow 2 a b = Dist.dist a b ^ 2 := fun a b ↦ by
    rw [Metric.distPow_of_pos two_pos, ← Real.rpow_natCast, Nat.cast_ofNat]
  rw [Metric.isPNegativeType_iff_isConditionallyNegDef]
  refine (TauCeti.isConditionallyNegDef_iff.mpr ⟨fun a b ↦ by simp [_root_.dist_comm], ?_⟩).congr
    fun a b ↦ (hpow a b).symm
  intro N v c hc
  by_cases hall : ∀ k : Fin N, c k = 0
  · simp [hall]
  · push Not at hall
    let Ipos : Finset (Fin N) := Finset.univ.filter fun k ↦ 0 < c k
    let Ineg : Finset (Fin N) := Finset.univ.filter fun k ↦ c k < 0
    have hdisj : Disjoint Ipos Ineg :=
      Finset.disjoint_filter.mpr fun _ _ hp hn ↦ (hp.trans hn).false
    have hsupp : ∀ k : Fin N, k ∉ Ipos ∪ Ineg → c k = 0 := fun k hk ↦ by
      simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hk
      exact le_antisymm hk.1 hk.2
    have hsum_split : (∑ i ∈ Ipos, c i) + (∑ j ∈ Ineg, c j) = 0 := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hsupp k hk).trans hc
    let Λ : ℝ := ∑ i ∈ Ipos, c i
    have hsum_neg : ∑ j ∈ Ineg, (-c j) = Λ := by
      rw [Finset.sum_neg_distrib]
      dsimp only [Λ]
      linarith
    obtain ⟨k₀, hk₀⟩ := hall
    have hΛ_pos : 0 < Λ := by
      rcases lt_or_gt_of_ne hk₀ with hlt | hgt
      · have hk₀_mem : k₀ ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hlt⟩
        have hle : -c k₀ ≤ ∑ j ∈ Ineg, (-c j) :=
          Finset.single_le_sum (f := fun j ↦ -c j)
            (fun j hj ↦ by linarith [(Finset.mem_filter.mp hj).2]) hk₀_mem
        linarith
      · have hk₀_mem : k₀ ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hgt⟩
        have hle : c k₀ ≤ Λ :=
          Finset.single_le_sum (f := c) (fun i hi ↦ (Finset.mem_filter.mp hi).2.le) hk₀_mem
        linarith
    have hIpos_ne : Ipos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : Λ = 0 := by simp [Λ, hempty]
      linarith
    have hIneg_ne : Ineg.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_neg
      linarith
    obtain ⟨bPos, hbPos⟩ := exists_barycenter_dist_sq_eq_of_isCATZeroSpace_of_isCBBZeroSpace
      hIpos_ne v (w := fun i ↦ c i / Λ)
      (fun i hi ↦ div_nonneg (Finset.mem_filter.mp hi).2.le hΛ_pos.le)
      (by rw [← Finset.sum_div]; exact div_self hΛ_pos.ne')
    obtain ⟨bNeg, hbNeg⟩ := exists_barycenter_dist_sq_eq_of_isCATZeroSpace_of_isCBBZeroSpace
      hIneg_ne v (w := fun j ↦ -c j / Λ)
      (fun j hj ↦ div_nonneg (by linarith [(Finset.mem_filter.mp hj).2]) hΛ_pos.le)
      (by rw [← Finset.sum_div, hsum_neg]; exact div_self hΛ_pos.ne')
    have hbPos_scaled : ∀ z : X,
        Λ ^ 2 * Dist.dist z bPos ^ 2 =
          Λ * (∑ i ∈ Ipos, c i * Dist.dist z (v i) ^ 2) -
            (1 / 2 : ℝ) * ∑ i ∈ Ipos, ∑ i' ∈ Ipos, c i * c i' * Dist.dist (v i) (v i') ^ 2 :=
      fun z ↦ scaled_barycenter_identity v hΛ_pos.ne' hbPos z
    have hbNeg_scaled : ∀ z : X,
        Λ ^ 2 * Dist.dist z bNeg ^ 2 =
          Λ * (∑ j ∈ Ineg, (-c j) * Dist.dist z (v j) ^ 2) -
            (1 / 2 : ℝ) * ∑ j ∈ Ineg, ∑ j' ∈ Ineg, c j * c j' * Dist.dist (v j) (v j') ^ 2 :=
      fun z ↦ by
        refine (scaled_barycenter_identity v (u := fun j ↦ -c j) hΛ_pos.ne' hbNeg z).trans ?_
        simp only [neg_mul_neg]
    let Qpp : ℝ := ∑ i ∈ Ipos, ∑ i' ∈ Ipos, c i * c i' * Dist.dist (v i) (v i') ^ 2
    let Qnn : ℝ := ∑ j ∈ Ineg, ∑ j' ∈ Ineg, c j * c j' * Dist.dist (v j) (v j') ^ 2
    let Qpn : ℝ := ∑ i ∈ Ipos, ∑ j ∈ Ineg, c i * c j * Dist.dist (v i) (v j) ^ 2
    have hcross : Λ * (∑ i ∈ Ipos, c i * (Λ ^ 2 * Dist.dist bNeg (v i) ^ 2)) =
        Λ ^ 2 * (-Qpn) - (Λ ^ 2 / 2) * Qnn := by
      have hinner : (∑ i ∈ Ipos, c i * (Λ ^ 2 * Dist.dist bNeg (v i) ^ 2)) =
          Λ * (-Qpn) - (1 / 2 : ℝ) * Λ * Qnn := by
        have hcongr : (∑ i ∈ Ipos, c i * (Λ ^ 2 * Dist.dist bNeg (v i) ^ 2)) =
            ∑ i ∈ Ipos,
              (Λ * ∑ j ∈ Ineg, (-c i * c j) * Dist.dist (v i) (v j) ^ 2 -
                (1 / 2 : ℝ) * Qnn * c i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [_root_.dist_comm bNeg (v i), hbNeg_scaled (v i)]
          change c i * (Λ * (∑ j ∈ Ineg, -c j * Dist.dist (v i) (v j) ^ 2) -
            (1 / 2 : ℝ) * Qnn) = _
          have hmul_in : c i * ∑ j ∈ Ineg, -c j * Dist.dist (v i) (v j) ^ 2 =
              ∑ j ∈ Ineg, (-c i * c j) * Dist.dist (v i) (v j) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          calc c i * (Λ * (∑ j ∈ Ineg, -c j * Dist.dist (v i) (v j) ^ 2) - (1 / 2 : ℝ) * Qnn)
              = Λ * (c i * ∑ j ∈ Ineg, -c j * Dist.dist (v i) (v j) ^ 2) -
                  (1 / 2 : ℝ) * Qnn * c i := by ring
            _ = _ := by rw [hmul_in]
        rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hpn_eq :
            (∑ i ∈ Ipos, ∑ j ∈ Ineg, (-c i * c j) * Dist.dist (v i) (v j) ^ 2) = -Qpn := by
          dsimp only [Qpn]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpn_eq]
        dsimp only [Λ]
        ring
      rw [hinner]
      ring
    have htotal_eq :
        (∑ a : Fin N, ∑ b : Fin N, c a * c b * Dist.dist (v a) (v b) ^ 2) =
          Qpp + 2 * Qpn + Qnn := by
      let U : Finset (Fin N) := Ipos ∪ Ineg
      have hsub1 : (∑ a ∈ U, ∑ b : Fin N, c a * c b * Dist.dist (v a) (v b) ^ 2) =
          ∑ a : Fin N, ∑ b : Fin N, c a * c b * Dist.dist (v a) (v b) ^ 2 :=
        Finset.sum_subset (Finset.subset_univ U) fun a _ ha ↦ by simp [hsupp a ha]
      rw [← hsub1]
      have hsub2 : ∀ a ∈ U, (∑ b ∈ U, c a * c b * Dist.dist (v a) (v b) ^ 2) =
          ∑ b : Fin N, c a * c b * Dist.dist (v a) (v b) ^ 2 := fun a _ ↦
        Finset.sum_subset (Finset.subset_univ U) fun b _ hb ↦ by simp [hsupp b hb]
      rw [← Finset.sum_congr rfl hsub2]
      simp only [U, Finset.sum_union hdisj, Finset.sum_add_distrib]
      have hsymm_np : (∑ j ∈ Ineg, ∑ i ∈ Ipos, c j * c i * Dist.dist (v j) (v i) ^ 2) = Qpn := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [_root_.dist_comm (v j) (v i)]; ring
      rw [hsymm_np]
      dsimp only [Qpp, Qpn, Qnn]
      ring
    have hdist_eq : Λ ^ 4 * Dist.dist bNeg bPos ^ 2 = -(Λ ^ 2 / 2) * (Qpp + 2 * Qpn + Qnn) := by
      have h1 := congrArg (fun r ↦ Λ ^ 2 * r) (hbPos_scaled bNeg)
      have h2 : Λ ^ 2 * (Λ * ∑ i ∈ Ipos, c i * Dist.dist bNeg (v i) ^ 2) =
          Λ * ∑ i ∈ Ipos, c i * (Λ ^ 2 * Dist.dist bNeg (v i) ^ 2) := by
        rw [← mul_assoc, mul_comm (Λ ^ 2) Λ, mul_assoc, Finset.mul_sum]
        exact congrArg (Λ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      calc Λ ^ 4 * Dist.dist bNeg bPos ^ 2
          = Λ ^ 2 * (Λ ^ 2 * Dist.dist bNeg bPos ^ 2) := by ring
        _ = Λ ^ 2 * (Λ * ∑ i ∈ Ipos, c i * Dist.dist bNeg (v i) ^ 2) - (Λ ^ 2 / 2) * Qpp := by
            rw [h1]; dsimp only [Qpp]; ring
        _ = (Λ ^ 2 * (-Qpn) - (Λ ^ 2 / 2) * Qnn) - (Λ ^ 2 / 2) * Qpp := by rw [h2, hcross]
        _ = -(Λ ^ 2 / 2) * (Qpp + 2 * Qpn + Qnn) := by ring
    have hnonneg : 0 ≤ Λ ^ 4 * Dist.dist bNeg bPos ^ 2 := by positivity
    have hhalf_pos : 0 < Λ ^ 2 / 2 := by positivity
    rw [htotal_eq]
    nlinarith

/-- Every complete length metric space meeting both `(cycleGraph 4)`-comparison and
`(starGraph (0 : Fin 4))`-comparison has $2$-negative type. -/
theorem isPNegativeType_two_of_meetsComparison_cycle_and_star {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsLengthSpace X] (hC₄ : (cycleGraph 4).MeetsComparison X)
    (hT₃ : (starGraph (0 : Fin 4)).MeetsComparison X) :
    Metric.IsPNegativeType 2 X := by
  have hgeo : TauCeti.IsGeodesicSpace X :=
    isGeodesicSpace_of_complete_length_meetsComparison_cycleGraph_four hC₄
  have hcat : TauCeti.IsCATZeroSpace X :=
    @isCATZeroSpace_of_meetsComparison_cycleGraph_four X _ hgeo hC₄
  have hcbb : TauCeti.IsCBBZeroSpace X :=
    @isCBBZeroSpace_of_meetsComparison_starGraph_four X _ hgeo hT₃
  exact @isPNegativeType_two_of_isCATZeroSpace_of_isCBBZeroSpace X _ hcat hcbb

/-- **Characterization of complete length spaces meeting both $C_4$- and $T_3$-comparison.** If a
complete length metric space $X$ meets both `(cycleGraph 4)`-comparison and
`(starGraph (0 : Fin 4))`-comparison, then $X$ is simultaneously $\mathrm{CAT}(0)$ and
$\mathrm{CBB}(0)$, and there exist a real Hilbert space $H$ (in the same universe as $X$), a closed
convex subset $C \subseteq H$, and an isometric equivalence `X ≃ᵢ C`. -/
theorem exists_closed_convex_hilbert_isometry_of_meetsComparison_cycle_and_star {X : Type u}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (hC₄ : (cycleGraph 4).MeetsComparison X) (hT₃ : (starGraph (0 : Fin 4)).MeetsComparison X) :
    (TauCeti.IsCATZeroSpace X ∧ TauCeti.IsCBBZeroSpace X) ∧
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (C : Set H), IsClosed C ∧ Convex ℝ C ∧ Nonempty (X ≃ᵢ C) := by
  have hgeo : TauCeti.IsGeodesicSpace X :=
    isGeodesicSpace_of_complete_length_meetsComparison_cycleGraph_four hC₄
  have hcat : TauCeti.IsCATZeroSpace X :=
    @isCATZeroSpace_of_meetsComparison_cycleGraph_four X _ hgeo hC₄
  have hcbb : TauCeti.IsCBBZeroSpace X :=
    @isCBBZeroSpace_of_meetsComparison_starGraph_four X _ hgeo hT₃
  have hneg2 : Metric.IsPNegativeType 2 X :=
    @isPNegativeType_two_of_isCATZeroSpace_of_isCBBZeroSpace X _ hcat hcbb
  obtain ⟨H, instNACG, instIPS, instComp, Φ, hΦ⟩ :=
    Metric.isPNegativeType_two_iff_exists_hilbert_isometry.mp hneg2
  refine ⟨⟨hcat, hcbb⟩, H, instNACG, instIPS, instComp, Set.range Φ, ?_, ?_,
    ⟨hΦ.isometryEquivOnRange⟩⟩
  · exact hΦ.isUniformInducing.isComplete_range.isClosed
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    obtain ⟨γ, hγ⟩ := hgeo.exists_isGeodesicSegment x y
    have hΦγ : TauCeti.IsGeodesicSegment (Φ ∘ γ) (Φ x) (Φ y) := hγ.comp_isometry hΦ
    have hb_Icc : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hline := hΦγ.eq_lineMap hb_Icc
    rw [Function.comp_apply, AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at hline
    exact ⟨γ b, hline⟩

end SimpleGraph
