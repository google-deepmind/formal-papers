module

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mordukhovich Coderivative Criterion for the Aubin Property

This module develops Hilbert-space and finite-dimensional coderivative characterizations of the
Aubin (Lipschitz-like) property for set-valued maps `F : H₁ → Set H₂`:

1. **`WithLp 2` normal-cone / coderivative bridges and graph locality**: identification of
   `innerRegularCoderivative` and `innerLimitingCoderivative` with `innerFrechetNormalCone` and
   `innerLimitingNormalCone` of `WithLp.ofLp ⁻¹' SetValuedMap.graph F`, inverse coderivative
   symmetry along `SetValuedMap.inv`, neighborhood-graph congruence for coderivatives and
   `HasAubinPropertyAt`, and single-valued local Lipschitz / `C¹` sufficiency for the Aubin
   property.
2. **Coderivative norm bounds and necessity of Mordukhovich's criterion**: quantitative Aubin norm
   bounds `‖u‖ ≤ L * ‖d‖` for regular and limiting coderivatives, necessity of the Mordukhovich
   kernel condition `innerLimitingCoderivative F xBar yBar 0 = {0}`, and the regular-coderivative
   failure test.
3. **Mordukhovich criterion in finite dimensions**: sufficiency and full equivalence
   `HasAubinPropertyAt F xBar yBar ↔ innerLimitingCoderivative F xBar yBar 0 = {0}` for locally
   closed graphs around `(xBar, yBar) ∈ SetValuedMap.graph F` in finite-dimensional real inner
   product spaces, proved via compact penalized minimization, smooth Fermat optimality, and
   unit-sphere compactness.
4. **Non-vacuity and sharpness witnesses**: the two-branch Lipschitz map `w ↦ {x | |x| = |w|}` at
   `(0, 0)` (satisfying both the Aubin property and the Mordukhovich criterion) and the cuspidal
   map `w ↦ {x | x ^ 3 = w ^ 2}` at `(0, 0)` (failing both).

## Main declarations

- `VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph`,
  `VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph`,
  `VariationalAnalysis.mem_innerRegularCoderivative_inv_iff`,
  `VariationalAnalysis.mem_innerLimitingCoderivative_inv_iff`,
  `VariationalAnalysis.innerRegularCoderivative_congr_graph_nhds`,
  `VariationalAnalysis.innerLimitingCoderivative_congr_graph_nhds`,
  `VariationalAnalysis.hasAubinPropertyAt_congr_graph_nhds`,
  `VariationalAnalysis.hasAubinPropertyAt_of_single_valued_locallyLipschitzAt`,
  `VariationalAnalysis.hasAubinPropertyAt_of_single_valued_contDiffAt`.
- `VariationalAnalysis.norm_le_of_mem_innerRegularCoderivative_of_aubin`,
  `VariationalAnalysis.norm_le_of_mem_innerLimitingCoderivative_of_aubin`,
  `VariationalAnalysis.innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt`,
  `VariationalAnalysis.not_hasAubinPropertyAt_of_exists_ne_zero_mem_innerRegularCoderivative_zero`.
- `VariationalAnalysis.hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero`,
  `VariationalAnalysis.hasAubinPropertyAt_iff_innerLimitingCoderivative_zero_eq_singleton_zero`.
- `VariationalAnalysis.hasAubinPropertyAt_abs_branch_real`,
  `VariationalAnalysis.not_hasAubinPropertyAt_cube_sq_real`.

## References

* Duong Thi Kim Huyen, Jen-Chih Yao, Nguyen Dong Yen, *Sensitivity Analysis of a Stationary
  Point Set Map under Total Perturbations. Part 1: Lipschitzian Stability*, arXiv:1811.05144
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma innerSL_prodLp_comp_symm {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (u : H₁) (d : H₂) :
    (innerSL ℝ (WithLp.toLp 2 (u, -d))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm : (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)) =
      (innerSL ℝ u).comp (.fst ℝ H₁ H₂) - (innerSL ℝ d).comp (.snd ℝ H₁ H₂) := by
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
  simp [WithLp.prod_inner_apply, sub_eq_add_neg]

private lemma frechetNormalCone_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ W : Set E} {x : E} (hW : W ∈ 𝓝 x) (hEq : S₁ ∩ W = S₂ ∩ W) :
    frechetNormalCone S₁ x = frechetNormalCone S₂ x := by
  have hx_iff : x ∈ S₁ ↔ x ∈ S₂ := by
    simpa [mem_inter_iff, mem_of_mem_nhds hW] using congrArg (x ∈ ·) hEq
  have hnhds : 𝓝[S₁] x = 𝓝[S₂] x := by
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hW), hEq,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hW)]
  ext ξ; simp only [mem_frechetNormalCone_iff, hx_iff, hnhds]

private lemma limitingNormalCone_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ W : Set E} {x : E} (hW : W ∈ 𝓝 x) (hEq : S₁ ∩ W = S₂ ∩ W) :
    limitingNormalCone S₁ x = limitingNormalCone S₂ x := by
  suffices hsub : ∀ {A B : Set E}, A ∩ W = B ∩ W →
      limitingNormalCone A x ⊆ limitingNormalCone B x from
    Subset.antisymm (hsub hEq) (hsub hEq.symm)
  intro A B hAB ξ ⟨u, η, hmem, hu, hη⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (interior_mem_nhds.2 hW))
  refine ⟨fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), hη.comp (tendsto_add_atTop_nat N)⟩
  rw [← frechetNormalCone_congr_nhds (Filter.mem_of_superset
    (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N n))) interior_subset) hAB]
  exact hmem (n + N)

private lemma hasFDerivAt_norm_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {z : H} (hz : z ≠ 0) :
    HasFDerivAt (fun x : H ↦ ‖x‖) (innerSL ℝ (‖z‖⁻¹ • z)) z := by
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz)
  have hsq : HasFDerivAt (fun x : H ↦ ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hcomp : HasFDerivAt (fun x : H ↦ Real.sqrt (‖x‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hsq
  have heq : (fun x : H ↦ Real.sqrt (‖x‖ ^ 2)) = fun x : H ↦ ‖x‖ := by
    ext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [heq, Real.sqrt_sq (norm_nonneg z)] at hcomp
  convert hcomp using 1
  ext v
  simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, inner_smul_left,
    RCLike.conj_to_real]
  field_simp [norm_ne_zero_iff.2 hz]
  ring

/-! ### Part 1: `WithLp 2` Bridges, Inverse Symmetry, and Graph Locality -/

section BridgesAndLocality

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Identification of the Hilbert-space regular coderivative with the primal Fréchet normal cone
to the graph in `WithLp 2 (H₁ × H₂)`. -/
theorem mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph {F : H₁ → Set H₂}
    {x u : H₁} {y d : H₂} :
    u ∈ innerRegularCoderivative F x y d ↔
      WithLp.toLp 2 (u, -d) ∈
        innerFrechetNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph F) (WithLp.toLp 2 (x, y)) := by
  rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff, mem_innerFrechetNormalCone_iff]
  change _ ↔ innerSL ℝ (WithLp.toLp 2 (u, -d)) ∈
    frechetNormalCone ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂) ⁻¹' SetValuedMap.graph F)
      (WithLp.toLp 2 (x, y))
  rw [mem_frechetNormalCone_preimage_iff (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂),
    innerSL_prodLp_comp_symm]
  rfl

/-- Identification of the Hilbert-space limiting coderivative with the primal limiting normal cone
to the graph in `WithLp 2 (H₁ × H₂)`. -/
theorem mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph {F : H₁ → Set H₂}
    {x u : H₁} {y d : H₂} :
    u ∈ innerLimitingCoderivative F x y d ↔
      WithLp.toLp 2 (u, -d) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' SetValuedMap.graph F) (WithLp.toLp 2 (x, y)) := by
  rw [mem_innerLimitingCoderivative_iff, mem_limitingCoderivative_iff,
    mem_innerLimitingNormalCone_iff]
  change _ ↔ innerSL ℝ (WithLp.toLp 2 (u, -d)) ∈
    limitingNormalCone ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂) ⁻¹' SetValuedMap.graph F)
      (WithLp.toLp 2 (x, y))
  rw [mem_limitingNormalCone_preimage_iff (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂),
    innerSL_prodLp_comp_symm]
  rfl

/-- Inverse symmetry of `innerRegularCoderivative` under `SetValuedMap.inv`. -/
theorem mem_innerRegularCoderivative_inv_iff {F : H₁ → Set H₂} {x d : H₁} {y u : H₂} :
    u ∈ innerRegularCoderivative (SetValuedMap.inv F) y x d ↔
      -d ∈ innerRegularCoderivative F x y (-u) := by
  let e : (H₂ × H₁) ≃L[ℝ] (H₁ × H₂) := ContinuousLinearEquiv.prodComm ℝ H₂ H₁
  have hpre : SetValuedMap.graph (SetValuedMap.inv F) = e ⁻¹' SetValuedMap.graph F := by
    ext ⟨b, a⟩; rfl
  have hcomp : ((innerSL ℝ u).comp (.fst ℝ H₂ H₁) - (innerSL ℝ d).comp (.snd ℝ H₂ H₁)).comp
      (e.symm : (H₁ × H₂) →L[ℝ] (H₂ × H₁)) =
      (innerSL ℝ (-d)).comp (.fst ℝ H₁ H₂) - (innerSL ℝ (-u)).comp (.snd ℝ H₁ H₂) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    simp [e, sub_eq_add_neg, add_comm]
  rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff, hpre,
    mem_frechetNormalCone_preimage_iff e, hcomp]
  rfl

/-- Inverse symmetry of `innerLimitingCoderivative` under `SetValuedMap.inv`. -/
theorem mem_innerLimitingCoderivative_inv_iff {F : H₁ → Set H₂} {x d : H₁} {y u : H₂} :
    u ∈ innerLimitingCoderivative (SetValuedMap.inv F) y x d ↔
      -d ∈ innerLimitingCoderivative F x y (-u) := by
  let e : (H₂ × H₁) ≃L[ℝ] (H₁ × H₂) := ContinuousLinearEquiv.prodComm ℝ H₂ H₁
  have hpre : SetValuedMap.graph (SetValuedMap.inv F) = e ⁻¹' SetValuedMap.graph F := by
    ext ⟨b, a⟩; rfl
  have hcomp : ((innerSL ℝ u).comp (.fst ℝ H₂ H₁) - (innerSL ℝ d).comp (.snd ℝ H₂ H₁)).comp
      (e.symm : (H₁ × H₂) →L[ℝ] (H₂ × H₁)) =
      (innerSL ℝ (-d)).comp (.fst ℝ H₁ H₂) - (innerSL ℝ (-u)).comp (.snd ℝ H₁ H₂) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    simp [e, sub_eq_add_neg, add_comm]
  rw [mem_innerLimitingCoderivative_iff, mem_limitingCoderivative_iff, hpre,
    mem_limitingNormalCone_preimage_iff e, hcomp]
  rfl

/-- Graph-neighborhood locality of `innerRegularCoderivative`: maps whose graphs agree on a
neighborhood `W ∈ 𝓝 (x, y)` have identical regular coderivatives at `(x, y)`. -/
theorem innerRegularCoderivative_congr_graph_nhds {F₁ F₂ : H₁ → Set H₂} {x : H₁} {y : H₂}
    {W : Set (H₁ × H₂)} (hW : W ∈ 𝓝 (x, y))
    (hEq : SetValuedMap.graph F₁ ∩ W = SetValuedMap.graph F₂ ∩ W) (d : H₂) :
    innerRegularCoderivative F₁ x y d = innerRegularCoderivative F₂ x y d := by
  ext u
  simp [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
    frechetNormalCone_congr_nhds hW hEq]

/-- Graph-neighborhood locality of `innerLimitingCoderivative`: maps whose graphs agree on a
neighborhood `W ∈ 𝓝 (x, y)` have identical limiting coderivatives at `(x, y)`. -/
theorem innerLimitingCoderivative_congr_graph_nhds {F₁ F₂ : H₁ → Set H₂} {x : H₁} {y : H₂}
    {W : Set (H₁ × H₂)} (hW : W ∈ 𝓝 (x, y))
    (hEq : SetValuedMap.graph F₁ ∩ W = SetValuedMap.graph F₂ ∩ W) (d : H₂) :
    innerLimitingCoderivative F₁ x y d = innerLimitingCoderivative F₂ x y d := by
  ext u
  simp [mem_innerLimitingCoderivative_iff, mem_limitingCoderivative_iff,
    limitingNormalCone_congr_nhds hW hEq]

end BridgesAndLocality

section AubinLocalityAndSingleValued

private lemma hasAubinPropertyAt_of_graph_nhds_eq {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {F₁ F₂ : X → Set Y} {x : X} {y : Y} {W : Set (X × Y)}
    (hW : W ∈ 𝓝 (x, y)) (hEq : SetValuedMap.graph F₁ ∩ W = SetValuedMap.graph F₂ ∩ W)
    (hA : HasAubinPropertyAt F₁ x y) : HasAubinPropertyAt F₂ x y := by
  rcases hA with ⟨hxy, ⟨W₁, hW₁, hcl₁⟩, U, hU, V, hV, L, hL, hLip⟩
  have hmem_iff : ∀ {p : X × Y}, p ∈ W → (p ∈ SetValuedMap.graph F₁ ↔ p ∈ SetValuedMap.graph F₂) :=
    fun {p} hp ↦ by simpa [mem_inter_iff, hp] using congrArg (p ∈ ·) hEq
  have hxy₂ : (x, y) ∈ SetValuedMap.graph F₂ := (hmem_iff (mem_of_mem_nhds hW)).1 hxy
  rw [nhds_prod_eq] at hW hW₁
  rcases mem_nhds_prod_iff.1 (by rwa [← nhds_prod_eq] at hW) with ⟨Uw, hUw, Vw, hVw, hUVw⟩
  rcases Metric.mem_nhds_iff.1 (Filter.inter_mem hU hUw) with ⟨r₁, hr₁, hball₁⟩
  rcases Metric.mem_nhds_iff.1 (Filter.inter_mem hV hVw) with ⟨r₂, hr₂, hball₂⟩
  have hW_cl : ∃ W₂ ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F₂ ∩ W₂) := by
    have hball_W : Metric.closedBall (x, y) (min (r₁ / 2) (r₂ / 2)) ⊆ W := by
      intro p hp
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
      have hp1 : p.1 ∈ Metric.ball x r₁ :=
        Metric.mem_ball.2 ((hp.1.trans (min_le_left _ _)).trans_lt (half_lt_self hr₁))
      have hp2 : p.2 ∈ Metric.ball y r₂ :=
        Metric.mem_ball.2 ((hp.2.trans (min_le_right _ _)).trans_lt (half_lt_self hr₂))
      exact hUVw ⟨(hball₁ hp1).2, (hball₂ hp2).2⟩
    let W₂ : Set (X × Y) := W₁ ∩ Metric.closedBall (x, y) (min (r₁ / 2) (r₂ / 2))
    refine ⟨W₂, Filter.inter_mem (by rwa [nhds_prod_eq])
      (Metric.closedBall_mem_nhds (x, y) (lt_min (half_pos hr₁) (half_pos hr₂))), ?_⟩
    have hEq₂ : SetValuedMap.graph F₂ ∩ W₂ =
        (SetValuedMap.graph F₁ ∩ W₁) ∩ Metric.closedBall (x, y) (min (r₁ / 2) (r₂ / 2)) := by
      ext p
      simp only [W₂, mem_inter_iff]
      constructor
      · rintro ⟨hp₂, hpW₁, hpB⟩
        exact ⟨⟨(hmem_iff (hball_W hpB)).2 hp₂, hpW₁⟩, hpB⟩
      · rintro ⟨⟨hp₁, hpW₁⟩, hpB⟩
        exact ⟨(hmem_iff (hball_W hpB)).1 hp₁, hpW₁, hpB⟩
    rw [hEq₂]
    exact hcl₁.inter Metric.isClosed_closedBall
  refine ⟨hxy₂, hW_cl, ?_⟩
  let δ : ℝ := min (r₁ / 2) (r₂ / (4 * (L + 1)))
  have hδ : 0 < δ := lt_min (half_pos hr₁) (div_pos hr₂ (by positivity))
  refine ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ,
    Metric.ball y (r₂ / 2), Metric.ball_mem_nhds y (half_pos hr₂), L, hL,
    fun x₁ hx₁ x₂ hx₂ y₁ ⟨hy₁F₂, hy₁V⟩ ↦ ?_⟩
  have hx₁_r₁ : x₁ ∈ Metric.ball x r₁ := Metric.mem_ball.2 <|
    ((Metric.mem_ball.1 hx₁).trans_le (min_le_left _ _)).trans (half_lt_self hr₁)
  have hx₂_r₁ : x₂ ∈ Metric.ball x r₁ := Metric.mem_ball.2 <|
    ((Metric.mem_ball.1 hx₂).trans_le (min_le_left _ _)).trans (half_lt_self hr₁)
  have hy₁_r₂ : y₁ ∈ Metric.ball y r₂ := Metric.mem_ball.2 <|
    (Metric.mem_ball.1 hy₁V).trans (half_lt_self hr₂)
  have hy₁F₁ : y₁ ∈ F₁ x₁ :=
    SetValuedMap.mem_graph_iff.1 <|
      (hmem_iff (p := (x₁, y₁)) (hUVw ⟨(hball₁ hx₁_r₁).2, (hball₂ hy₁_r₂).2⟩)).2 hy₁F₂
  obtain ⟨y₂, hy₂F₁, hdist⟩ :=
    hLip x₁ (hball₁ hx₁_r₁).1 x₂ (hball₁ hx₂_r₁).1 y₁ ⟨hy₁F₁, (hball₂ hy₁_r₂).1⟩
  have hdx : ‖x₁ - x₂‖ < 2 * δ := by
    have h1 : ‖x₁ - x‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx₁
    have h2 : ‖x₂ - x‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx₂
    calc ‖x₁ - x₂‖ = ‖(x₁ - x) - (x₂ - x)‖ := by abel_nf
      _ ≤ ‖x₁ - x‖ + ‖x₂ - x‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add h1 h2
      _ = 2 * δ := by ring
  have hLdx : L * ‖x₁ - x₂‖ < r₂ / 2 := by
    have hδ_le : δ ≤ r₂ / (4 * (L + 1)) := min_le_right _ _
    have hL1 : 0 < L + 1 := by positivity
    calc L * ‖x₁ - x₂‖ ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left hdx.le hL
      _ ≤ L * (2 * (r₂ / (4 * (L + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le zero_le_two) hL
      _ = (L / (L + 1)) * (r₂ / 2) := by field_simp [hL1.ne']; ring
      _ < 1 * (r₂ / 2) := mul_lt_mul_of_pos_right ((div_lt_one hL1).2 (by linarith)) (half_pos hr₂)
      _ = r₂ / 2 := one_mul _
  have hy₂_r₂ : y₂ ∈ Metric.ball y r₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hy₁_norm : ‖y₁ - y‖ < r₂ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy₁V
    calc ‖y₂ - y‖ = ‖(y₁ - y) - (y₁ - y₂)‖ := by abel_nf
      _ ≤ ‖y₁ - y‖ + ‖y₁ - y₂‖ := norm_sub_le _ _
      _ < r₂ / 2 + r₂ / 2 := add_lt_add hy₁_norm (hdist.trans_lt hLdx)
      _ = r₂ := add_halves r₂
  exact ⟨y₂, SetValuedMap.mem_graph_iff.1 <|
    (hmem_iff (p := (x₂, y₂)) (hUVw ⟨(hball₁ hx₂_r₁).2, (hball₂ hy₂_r₂).2⟩)).1 hy₂F₁, hdist⟩

/-- Graph-neighborhood locality of `HasAubinPropertyAt`: set-valued maps whose graphs agree on a
neighborhood `W ∈ 𝓝 (x, y)` share the Aubin property at `(x, y)`. -/
theorem hasAubinPropertyAt_congr_graph_nhds {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {F₁ F₂ : X → Set Y} {x : X} {y : Y} {W : Set (X × Y)}
    (hW : W ∈ 𝓝 (x, y)) (hEq : SetValuedMap.graph F₁ ∩ W = SetValuedMap.graph F₂ ∩ W) :
    HasAubinPropertyAt F₁ x y ↔ HasAubinPropertyAt F₂ x y :=
  ⟨hasAubinPropertyAt_of_graph_nhds_eq hW hEq, hasAubinPropertyAt_of_graph_nhds_eq hW hEq.symm⟩

/-- Single-valued locally Lipschitz localization implies the Aubin property: if `F` agrees on
`U ×ˢ V` with the graph of a locally Lipschitz map `s` with `s xBar = yBar`, then
`HasAubinPropertyAt F xBar yBar`. -/
theorem hasAubinPropertyAt_of_single_valued_locallyLipschitzAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {F : H₁ → Set H₂} {xBar : H₁} {yBar : H₂}
    {U : Set H₁} {V : Set H₂} {s : H₁ → H₂} (hU : U ∈ 𝓝 xBar) (hV : V ∈ 𝓝 yBar)
    (hsx : s xBar = yBar) (hLip : LocallyLipschitzAt s xBar) (hFV : ∀ x ∈ U, F x ∩ V = {s x}) :
    HasAubinPropertyAt F xBar yBar := by
  obtain ⟨K, U_lip, hU_lip, hK⟩ := hLip
  have hcont : ContinuousAt s xBar := hK.continuousOn.continuousAt hU_lip
  have hpreV : s ⁻¹' V ∈ 𝓝 xBar := hcont (hsx ▸ hV)
  have hU₀ : U ∩ U_lip ∩ s ⁻¹' V ∈ 𝓝 xBar :=
    Filter.inter_mem (Filter.inter_mem hU hU_lip) hpreV
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hV
  have hmem_graph : (xBar, yBar) ∈ SetValuedMap.graph F := by
    have hmem : s xBar ∈ F xBar ∩ V := by
      rw [hFV xBar (mem_of_mem_nhds hU)]; exact mem_singleton _
    exact hsx ▸ hmem.1
  have hclosed : ∃ W ∈ 𝓝 (xBar, yBar), IsClosed (SetValuedMap.graph F ∩ W) := by
    let W : Set (H₁ × H₂) := Metric.closedBall xBar (r₁ / 2) ×ˢ Metric.closedBall yBar (r₂ / 2)
    have hW_nhds : W ∈ 𝓝 (xBar, yBar) := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (Metric.closedBall_mem_nhds xBar (half_pos hr₁))
        (Metric.closedBall_mem_nhds yBar (half_pos hr₂))
    refine ⟨W, hW_nhds, ?_⟩
    have hsub₁ : Metric.closedBall xBar (r₁ / 2) ⊆ U ∩ U_lip ∩ s ⁻¹' V :=
      (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hball₁
    have hsub₂ : Metric.closedBall yBar (r₂ / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hball₂
    have hEqW : SetValuedMap.graph F ∩ W = {p : H₁ × H₂ | p ∈ W ∧ p.2 = s p.1} := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hyF, hpW⟩
        have hyFV : y ∈ F x ∩ V := ⟨hyF, hsub₂ hpW.2⟩
        rw [hFV x (hsub₁ hpW.1).1.1, mem_singleton_iff] at hyFV
        exact ⟨hpW, hyFV⟩
      · rintro ⟨hpW, rfl⟩
        have hsF : s x ∈ F x ∩ V := by
          rw [hFV x (hsub₁ hpW.1).1.1]; exact mem_singleton _
        exact ⟨hsF.1, hpW⟩
    rw [hEqW]
    have hW_closed : IsClosed W := Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    have hcont_s : ContinuousOn (fun p : H₁ × H₂ ↦ s p.1) W :=
      (hK.continuousOn.mono fun x hx ↦ (hsub₁ hx).1.2).comp continuousOn_fst fun p hp ↦ hp.1
    rw [show {p : H₁ × H₂ | p ∈ W ∧ p.2 = s p.1} =
        W ∩ (fun p : H₁ × H₂ ↦ (p.2, s p.1)) ⁻¹' Set.diagonal H₂ by rfl]
    exact (continuousOn_snd.prodMk hcont_s).preimage_isClosed_of_isClosed hW_closed
      isClosed_diagonal
  refine ⟨hmem_graph, hclosed, Metric.ball xBar r₁, Metric.ball_mem_nhds xBar hr₁,
    V, hV, (K : ℝ), K.coe_nonneg, fun x₁ hx₁ x₂ hx₂ y₁ ⟨hy₁F, hy₁V⟩ ↦ ?_⟩
  have h1 := hball₁ hx₁
  have h2 := hball₁ hx₂
  have hy₁_eq : y₁ = s x₁ := by
    have : y₁ ∈ F x₁ ∩ V := ⟨hy₁F, hy₁V⟩
    rwa [hFV x₁ h1.1.1, mem_singleton_iff] at this
  have hsx₂ : s x₂ ∈ F x₂ := by
    have : s x₂ ∈ F x₂ ∩ V := by rw [hFV x₂ h2.1.1]; exact mem_singleton _
    exact this.1
  refine ⟨s x₂, hsx₂, ?_⟩
  rw [hy₁_eq]
  simpa [dist_eq_norm] using hK.dist_le_mul x₁ h1.1.2 x₂ h2.1.2

/-- Specialization of `hasAubinPropertyAt_of_single_valued_locallyLipschitzAt` for a `C¹`
single-valued local selection `s`. -/
theorem hasAubinPropertyAt_of_single_valued_contDiffAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {F : H₁ → Set H₂} {xBar : H₁} {yBar : H₂} {U : Set H₁} {V : Set H₂} {s : H₁ → H₂}
    (hU : U ∈ 𝓝 xBar) (hV : V ∈ 𝓝 yBar) (hsx : s xBar = yBar) (hs : ContDiffAt ℝ 1 s xBar)
    (hFV : ∀ x ∈ U, F x ∩ V = {s x}) :
    HasAubinPropertyAt F xBar yBar :=
  hasAubinPropertyAt_of_single_valued_locallyLipschitzAt hU hV hsx hs.locallyLipschitzAt hFV

end AubinLocalityAndSingleValued

/-! ### Part 2: Coderivative Norm Bounds and Necessity of Mordukhovich's Criterion -/

section Necessity

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Quantitative Aubin norm bound on `innerRegularCoderivative`: if `F` satisfies the local Aubin
inequality with constant `L ≥ 0` on `U ×ˢ V` around `(x, y)`, then every
`u ∈ innerRegularCoderivative F x y d` obeys `‖u‖ ≤ L * ‖d‖`. -/
theorem norm_le_of_mem_innerRegularCoderivative_of_aubin {F : H₁ → Set H₂} {U : Set H₁}
    {V : Set H₂} {x u : H₁} {y d : H₂} {L : ℝ} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 y) (hL : 0 ≤ L)
    (hLip : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∃ y₂ ∈ F x₂, ‖y₁ - y₂‖ ≤ L * ‖x₁ - x₂‖)
    (hu : u ∈ innerRegularCoderivative F x y d) :
    ‖u‖ ≤ L * ‖d‖ := by
  by_cases hu0 : u = 0
  · subst hu0; rw [norm_zero]; exact mul_nonneg hL (norm_nonneg d)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
    mem_frechetNormalCone_iff_exists_pos] at hu
  rcases hu with ⟨hyFx, hreg⟩
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.1 hU
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M : ℝ := max 1 L
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 L)
  have hε' : 0 < ε / M := div_pos hε hM
  obtain ⟨δ, hδ, hball⟩ := hreg (ε / M) hε'
  let t : ℝ := min (rU / (2 * ‖u‖)) (δ / (2 * M * ‖u‖))
  have ht_pos : 0 < t := lt_min (div_pos hrU (by positivity)) (div_pos hδ (by positivity))
  let x' : H₁ := x + t • u
  have hxx' : ‖x' - x‖ = t * ‖u‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hx'U : x' ∈ U := hballU <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, hxx']
    calc t * ‖u‖ ≤ (rU / (2 * ‖u‖)) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hu_pos.le
      _ = rU / 2 := by field_simp [hu_pos.ne']
      _ < rU := half_lt_self hrU
  obtain ⟨y', hy'F, hdy⟩ :=
    hLip x (mem_of_mem_nhds hU) x' hx'U y ⟨hyFx, mem_of_mem_nhds hV⟩
  have hdy' : ‖y' - y‖ ≤ L * ‖x' - x‖ := by rwa [norm_sub_rev, norm_sub_rev x']
  have hprod_le : ‖(x', y') - (x, y)‖ ≤ M * ‖x' - x‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ (hdy'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) (norm_nonneg _)))
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 L)
  have hprod_lt : ‖(x', y') - (x, y)‖ < δ := hprod_le.trans_lt <| by
    rw [hxx']
    calc M * (t * ‖u‖) ≤ M * ((δ / (2 * M * ‖u‖)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hu_pos.le) hM.le
      _ = δ / 2 := by field_simp [hM.ne', hu_pos.ne']
      _ < δ := half_lt_self hδ
  have hcs := hball (x', y') hy'F hprod_lt
  have heval : ((innerSL ℝ u).comp (.fst ℝ H₁ H₂) - (innerSL ℝ d).comp (.snd ℝ H₁ H₂))
      ((x', y') - (x, y)) = t * ‖u‖ ^ 2 - ⟪d, y' - y⟫ := by
    change ⟪u, x' - x⟫ - ⟪d, y' - y⟫ = t * ‖u‖ ^ 2 - ⟪d, y' - y⟫
    rw [show x' - x = t • u from add_sub_cancel_left x (t • u), inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [heval] at hcs
  have hcs_d : ⟪d, y' - y⟫ ≤ L * ‖d‖ * (t * ‖u‖) := by
    calc ⟪d, y' - y⟫ ≤ ‖d‖ * ‖y' - y‖ := real_inner_le_norm d (y' - y)
      _ ≤ ‖d‖ * (L * ‖x' - x‖) := mul_le_mul_of_nonneg_left hdy' (norm_nonneg d)
      _ = L * ‖d‖ * (t * ‖u‖) := by rw [hxx']; ring
  have hε_bd : (ε / M) * ‖(x', y') - (x, y)‖ ≤ ε * (t * ‖u‖) := by
    calc (ε / M) * ‖(x', y') - (x, y)‖ ≤ (ε / M) * (M * ‖x' - x‖) :=
          mul_le_mul_of_nonneg_left hprod_le hε'.le
      _ = ε * (t * ‖u‖) := by rw [hxx']; field_simp [hM.ne']
  have htu : t * ‖u‖ * ‖u‖ ≤ (L * ‖d‖ + ε) * (t * ‖u‖) := by nlinarith
  have htu_pos : 0 < t * ‖u‖ := mul_pos ht_pos hu_pos
  nlinarith

/-- Quantitative Aubin norm bound on `innerLimitingCoderivative` in real Hilbert spaces: if `F`
satisfies the local Aubin inequality with constant `L ≥ 0` on `U ×ˢ V` around `(xBar, yBar)`, then
every `u ∈ innerLimitingCoderivative F xBar yBar d` obeys `‖u‖ ≤ L * ‖d‖`. -/
theorem norm_le_of_mem_innerLimitingCoderivative_of_aubin [CompleteSpace H₁] [CompleteSpace H₂]
    {F : H₁ → Set H₂} {U : Set H₁} {V : Set H₂} {xBar u : H₁} {yBar d : H₂} {L : ℝ}
    (hU : U ∈ 𝓝 xBar) (hV : V ∈ 𝓝 yBar) (hL : 0 ≤ L)
    (hLip : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∃ y₂ ∈ F x₂, ‖y₁ - y₂‖ ≤ L * ‖x₁ - x₂‖)
    (hu : u ∈ innerLimitingCoderivative F xBar yBar d) :
    ‖u‖ ≤ L * ‖d‖ := by
  obtain ⟨xn, un, yn, dn, hmem, hx, hy, hd, hun⟩ :=
    mem_innerLimitingCoderivative_iff_exists_seq.1 hu
  have hevU : ∀ᶠ n in atTop, xn n ∈ interior U := hx.eventually (interior_mem_nhds.2 hU)
  have hevV : ∀ᶠ n in atTop, yn n ∈ interior V := hy.eventually (interior_mem_nhds.2 hV)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hevU.and hevV)
  refine le_of_tendsto_of_tendsto' (hun.comp (tendsto_add_atTop_nat N)).norm
    ((hd.comp (tendsto_add_atTop_nat N)).norm.const_mul L) fun n ↦ ?_
  have hN' := hN (n + N) (Nat.le_add_left N n)
  exact norm_le_of_mem_innerRegularCoderivative_of_aubin
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hN'.1) interior_subset)
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hN'.2) interior_subset)
    hL hLip (hmem (n + N))

/-- Necessity of Mordukhovich's criterion in real Hilbert spaces: the Aubin property at
`(xBar, yBar)` implies `innerLimitingCoderivative F xBar yBar 0 = {0}`. -/
theorem innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt
    [CompleteSpace H₁] [CompleteSpace H₂] {F : H₁ → Set H₂} {xBar : H₁} {yBar : H₂}
    (hA : HasAubinPropertyAt F xBar yBar) :
    innerLimitingCoderivative F xBar yBar 0 = {0} := by
  rcases hA with ⟨hxy, -, U, hU, V, hV, L, hL, hLip⟩
  refine Subset.antisymm (fun u hu ↦ ?_) ?_
  · rw [mem_singleton_iff]
    have hbd := norm_le_of_mem_innerLimitingCoderivative_of_aubin hU hV hL hLip hu
    rw [norm_zero, mul_zero] at hbd
    exact norm_le_zero_iff.1 hbd
  · rw [singleton_subset_iff]
    exact innerRegularCoderivative_subset_innerLimitingCoderivative F xBar yBar 0 <| by
      rw [mem_innerRegularCoderivative_iff, map_zero, map_zero,
        zero_mem_regularCoderivative_zero_iff]
      exact hxy

/-- Regular-coderivative obstruction to the Aubin property: any nonzero vector in
`innerRegularCoderivative F xBar yBar 0` precludes `HasAubinPropertyAt F xBar yBar`. -/
theorem not_hasAubinPropertyAt_of_exists_ne_zero_mem_innerRegularCoderivative_zero
    [CompleteSpace H₁] [CompleteSpace H₂] {F : H₁ → Set H₂} {xBar : H₁} {yBar : H₂}
    (h : ∃ u ≠ 0, u ∈ innerRegularCoderivative F xBar yBar 0) :
    ¬ HasAubinPropertyAt F xBar yBar := by
  intro hA
  rcases h with ⟨u, hu0, hu⟩
  have hlim : u ∈ innerLimitingCoderivative F xBar yBar 0 :=
    innerRegularCoderivative_subset_innerLimitingCoderivative F xBar yBar 0 hu
  rw [innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt hA,
    mem_singleton_iff] at hlim
  exact hu0 hlim

end Necessity

/-! ### Part 3: Mordukhovich Criterion in Finite Dimensions -/

section MordukhovichFiniteDim

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [FiniteDimensional ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [FiniteDimensional ℝ H₂]

/-- **Mordukhovich Criterion (sufficiency)**: in finite-dimensional real inner product spaces, if
`(xBar, yBar) ∈ SetValuedMap.graph F`, the graph of `F` is locally closed around `(xBar, yBar)`,
and `innerLimitingCoderivative F xBar yBar 0 = {0}`, then `HasAubinPropertyAt F xBar yBar`. -/
theorem hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero {F : H₁ → Set H₂}
    {xBar : H₁} {yBar : H₂} (hxy : (xBar, yBar) ∈ SetValuedMap.graph F)
    (hclosed : ∃ W ∈ 𝓝 (xBar, yBar), IsClosed (SetValuedMap.graph F ∩ W))
    (hker : innerLimitingCoderivative F xBar yBar 0 = {0}) :
    HasAubinPropertyAt F xBar yBar := by
  by_contra hnot
  rcases hclosed with ⟨W, hW, hWclosed⟩
  obtain ⟨UW, hUW, VW, hVW, hUVW⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hUW
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hVW
  let r₀ : ℝ := min r₁ r₂ / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hr₁ hr₂)
  let B : Set (H₁ × H₂) := Metric.closedBall xBar r₀ ×ˢ Metric.closedBall yBar r₀
  have hBW : B ⊆ W := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦
    hUVW ⟨hball₁ (Metric.closedBall_subset_ball
        ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)) hx),
      hball₂ (Metric.closedBall_subset_ball
        ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)) hy)⟩
  let S : Set (H₁ × H₂) := SetValuedMap.graph F ∩ B
  have hS_closed : IsClosed S := by
    have hEqS : S = (SetValuedMap.graph F ∩ W) ∩ B := by
      ext p; simp only [S, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hBW h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hEqS]
    exact hWclosed.inter (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  have hB_compact : IsCompact B :=
    (isCompact_closedBall xBar r₀).prod (isCompact_closedBall yBar r₀)
  have hS_compact : IsCompact S := hB_compact.of_isClosed_subset hS_closed inter_subset_right
  have hS_nonempty : S.Nonempty :=
    ⟨(xBar, yBar), hxy, Metric.mem_closedBall_self hr₀.le, Metric.mem_closedBall_self hr₀.le⟩
  have hfail : ∀ k : ℕ, ∃ x x' : H₁, ∃ y : H₂,
      x ∈ Metric.ball xBar (min (r₀ / 4) (1 / ((k : ℝ) + 1) ^ 2)) ∧
      x' ∈ Metric.ball xBar (min (r₀ / 4) (1 / ((k : ℝ) + 1) ^ 2)) ∧
      y ∈ F x ∩ Metric.ball yBar (min (r₀ / 4) (1 / ((k : ℝ) + 1) ^ 2)) ∧
      ∀ y' ∈ F x', ((k : ℝ) + 1) * ‖x - x'‖ < ‖y - y'‖ := by
    intro k
    let ρ : ℝ := min (r₀ / 4) (1 / ((k : ℝ) + 1) ^ 2)
    have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
    by_contra hall
    push Not at hall
    exact hnot ⟨hxy, ⟨W, hW, hWclosed⟩,
      Metric.ball xBar ρ, Metric.ball_mem_nhds xBar hρ,
      Metric.ball yBar ρ, Metric.ball_mem_nhds yBar hρ,
      (k : ℝ) + 1, by positivity, fun x₁ hx₁ x₂ hx₂ y₁ hy₁ ↦ hall x₁ x₂ y₁ hx₁ hx₂ hy₁⟩
  choose xSeq x'Seq ySeq hxSeq hx'Seq hySeq hgap using hfail
  let n : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hn_pos : ∀ k, 0 < n k := fun k ↦ by positivity
  let ε : ℕ → ℝ := fun k ↦ ‖xSeq k - x'Seq k‖
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by
    have hne : xSeq k ≠ x'Seq k := by
      intro heq
      have hlt := hgap k (ySeq k) (heq ▸ (hySeq k).1)
      rw [heq, sub_self, norm_zero, mul_zero, sub_self, norm_zero] at hlt
      exact lt_irrefl 0 hlt
    exact norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hε_lt : ∀ k, ε k < 2 / (n k) ^ 2 := fun k ↦ by
    have h1 : ‖xSeq k - xBar‖ < 1 / (n k) ^ 2 :=
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 (hxSeq k) :
        ‖xSeq k - xBar‖ < _).trans_le (min_le_right _ _)
    have h2 : ‖x'Seq k - xBar‖ < 1 / (n k) ^ 2 :=
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 (hx'Seq k) :
        ‖x'Seq k - xBar‖ < _).trans_le (min_le_right _ _)
    calc ε k = ‖(xSeq k - xBar) - (x'Seq k - xBar)‖ := by dsimp [ε]; abel_nf
      _ ≤ ‖xSeq k - xBar‖ + ‖x'Seq k - xBar‖ := norm_sub_le _ _
      _ < 1 / (n k) ^ 2 + 1 / (n k) ^ 2 := add_lt_add h1 h2
      _ = 2 / (n k) ^ 2 := by ring
  let c : ℕ → ℝ := fun k ↦ 2 / ((n k) ^ 2 * ε k)
  have hc_pos : ∀ k, 0 < c k := fun k ↦
    div_pos two_pos (mul_pos (sq_pos_of_pos (hn_pos k)) (hε_pos k))
  let Ψ : ℕ → H₁ × H₂ → ℝ := fun k p ↦ ‖p.1 - x'Seq k‖ + c k * ‖p.2 - ySeq k‖ ^ 2
  have hmin_ex : ∀ k, ∃ p ∈ S, IsMinOn (Ψ k) S p := fun k ↦ by
    have hcont : Continuous (Ψ k) :=
      ((continuous_fst.sub continuous_const).norm).add
        (continuous_const.mul (((continuous_snd.sub continuous_const).norm).pow 2))
    exact hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
  choose pSeq hpS hpMin using hmin_ex
  let tx : ℕ → H₁ := fun k ↦ (pSeq k).1
  let ty : ℕ → H₂ := fun k ↦ (pSeq k).2
  have hxy_mem_S : ∀ k, (xSeq k, ySeq k) ∈ S := fun k ↦ by
    refine ⟨(hySeq k).1, Metric.mem_closedBall.2 ?_, Metric.mem_closedBall.2 ?_⟩
    · exact ((Metric.mem_ball.1 (hxSeq k)).trans_le (min_le_left _ _)).le.trans (by linarith)
    · exact ((Metric.mem_ball.1 (hySeq k).2).trans_le (min_le_left _ _)).le.trans (by linarith)
  have hΨ_le : ∀ k, Ψ k (pSeq k) ≤ ε k := fun k ↦ by
    have hle := hpMin k (hxy_mem_S k)
    have hval : Ψ k (xSeq k, ySeq k) = ε k := by simp [Ψ, ε]
    exact hval ▸ hle
  have htx_dist : ∀ k, ‖tx k - x'Seq k‖ ≤ ε k := fun k ↦ by
    have hnonneg : 0 ≤ c k * ‖ty k - ySeq k‖ ^ 2 :=
      mul_nonneg (hc_pos k).le (sq_nonneg _)
    linarith [hΨ_le k]
  have hty_sq : ∀ k, ‖ty k - ySeq k‖ ^ 2 ≤ ((n k) * ε k) ^ 2 / 2 := fun k ↦ by
    have h1 : c k * ‖ty k - ySeq k‖ ^ 2 ≤ ε k := by
      linarith [hΨ_le k, norm_nonneg (tx k - x'Seq k)]
    have hden : 0 < (n k) ^ 2 * ε k := mul_pos (sq_pos_of_pos (hn_pos k)) (hε_pos k)
    have h2 : 2 * ‖ty k - ySeq k‖ ^ 2 ≤ (n k) ^ 2 * ε k * ε k := by
      dsimp [c] at h1
      rwa [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm (ε k)] at h1
    nlinarith
  have hty_dist : ∀ k, ‖ty k - ySeq k‖ < n k * ε k := fun k ↦ by
    have hpos : 0 < n k * ε k := mul_pos (hn_pos k) (hε_pos k)
    have hsq_lt : ‖ty k - ySeq k‖ ^ 2 < (n k * ε k) ^ 2 := by
      have hsq_pos : 0 < (n k * ε k) ^ 2 := sq_pos_of_pos hpos
      linarith [hty_sq k]
    nlinarith [norm_nonneg (ty k - ySeq k)]
  have htx_ne : ∀ k, tx k ≠ x'Seq k := fun k heq ↦ by
    have htyF : ty k ∈ F (x'Seq k) := heq ▸ (hpS k).1
    have hgt := hgap k (ty k) htyF
    rw [norm_sub_rev (ySeq k) (ty k)] at hgt
    exact hgt.not_ge (hty_dist k).le
  have hne_lim : Tendsto (fun k ↦ n k * ε k) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun k ↦ (mul_pos (hn_pos k) (hε_pos k)).le) (fun k ↦ ?_)
      (show Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    have h1 : n k * ε k ≤ n k * (2 / (n k) ^ 2) :=
      mul_le_mul_of_nonneg_left (hε_lt k).le (hn_pos k).le
    refine h1.trans_eq ?_
    dsimp [n]
    field_simp [(hn_pos k).ne']
  have htx_lim : Tendsto tx atTop (𝓝 xBar) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (show Tendsto (fun k : ℕ ↦ 3 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)))
    have h1 : ‖x'Seq k - xBar‖ < 1 / (n k) ^ 2 :=
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 (hx'Seq k) :
        ‖x'Seq k - xBar‖ < _).trans_le (min_le_right _ _)
    have hsq_ge : n k ≤ (n k) ^ 2 := by
      have hn1 : 1 ≤ n k := by dsimp [n]; linarith
      nlinarith
    have hinv : 1 / (n k) ^ 2 ≤ 1 / n k := one_div_le_one_div_of_le (hn_pos k) hsq_ge
    calc ‖tx k - xBar‖ = ‖(tx k - x'Seq k) + (x'Seq k - xBar)‖ := by abel_nf
      _ ≤ ‖tx k - x'Seq k‖ + ‖x'Seq k - xBar‖ := norm_add_le _ _
      _ ≤ ε k + 1 / (n k) ^ 2 := add_le_add (htx_dist k) h1.le
      _ ≤ 2 / (n k) ^ 2 + 1 / (n k) ^ 2 := add_le_add (hε_lt k).le le_rfl
      _ = 3 * (1 / (n k) ^ 2) := by ring
      _ ≤ 3 * (1 / n k) := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hty_lim : Tendsto ty atTop (𝓝 yBar) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (show Tendsto (fun k : ℕ ↦ n k * ε k + 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) by
        simpa using hne_lim.add tendsto_one_div_add_atTop_nhds_zero_nat))
    have h1 : ‖ySeq k - yBar‖ < 1 / (n k) ^ 2 :=
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 (hySeq k).2 :
        ‖ySeq k - yBar‖ < _).trans_le (min_le_right _ _)
    have hsq_ge : n k ≤ (n k) ^ 2 := by
      have hn1 : 1 ≤ n k := by dsimp [n]; linarith
      nlinarith
    have hinv : 1 / (n k) ^ 2 ≤ 1 / n k := one_div_le_one_div_of_le (hn_pos k) hsq_ge
    calc ‖ty k - yBar‖ = ‖(ty k - ySeq k) + (ySeq k - yBar)‖ := by abel_nf
      _ ≤ ‖ty k - ySeq k‖ + ‖ySeq k - yBar‖ := norm_add_le _ _
      _ ≤ n k * ε k + 1 / n k := add_le_add (hty_dist k).le (h1.le.trans hinv)
  let uSeq : ℕ → H₁ := fun k ↦ -(‖tx k - x'Seq k‖⁻¹ • (tx k - x'Seq k))
  let vSeq : ℕ → H₂ := fun k ↦ (2 * c k) • (ty k - ySeq k)
  have hu_norm : ∀ k, ‖uSeq k‖ = 1 := fun k ↦ by
    have hne : tx k - x'Seq k ≠ 0 := sub_ne_zero.2 (htx_ne k)
    have hpos : 0 < ‖tx k - x'Seq k‖ := norm_pos_iff.2 hne
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  have hv_le : ∀ k, ‖vSeq k‖ ≤ 4 / n k := fun k ↦ by
    have h2c : 0 ≤ 2 * c k := by positivity
    rw [norm_smul, Real.norm_of_nonneg h2c]
    calc 2 * c k * ‖ty k - ySeq k‖ ≤ 2 * c k * (n k * ε k) :=
          mul_le_mul_of_nonneg_left (hty_dist k).le h2c
      _ = 4 / n k := by dsimp [c]; field_simp [(hn_pos k).ne', (hε_pos k).ne']; norm_num
  have hv_lim : Tendsto vSeq atTop (𝓝 (0 : H₂)) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hv_le
      (show Tendsto (fun k : ℕ ↦ 4 / n k) atTop (𝓝 (0 : ℝ)) by
        have h4 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
        rw [mul_zero] at h4
        exact h4.congr fun k ↦ by dsimp [n]; ring)
  have hB_int : ∀ᶠ k in atTop, pSeq k ∈ Metric.ball xBar r₀ ×ˢ Metric.ball yBar r₀ :=
    (htx_lim.eventually (Metric.ball_mem_nhds xBar hr₀)).and
      (hty_lim.eventually (Metric.ball_mem_nhds yBar hr₀))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB_int
  have hcoderiv : ∀ m : ℕ, uSeq (m + N) ∈
      innerRegularCoderivative F (tx (m + N)) (ty (m + N)) (vSeq (m + N)) := by
    intro m
    set k := m + N
    have hkB : pSeq k ∈ Metric.ball xBar r₀ ×ˢ Metric.ball yBar r₀ := hN k (Nat.le_add_left N m)
    have hB_nhds : B ∈ 𝓝 (pSeq k) := by
      have hopen : IsOpen (Metric.ball xBar r₀ ×ˢ Metric.ball yBar r₀) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      exact Filter.mem_of_superset (hopen.mem_nhds hkB)
        (prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
    have hlocMin : IsLocalMinOn (Ψ k) (SetValuedMap.graph F) (pSeq k) := by
      rw [IsLocalMinOn, IsMinFilter]
      filter_upwards [nhdsWithin_le_nhds hB_nhds, self_mem_nhdsWithin] with q hqB hqG
      exact hpMin k ⟨hqG, hqB⟩
    have hf₁ : HasFDerivAt (fun p : H₁ × H₂ ↦ ‖p.1 - x'Seq k‖)
        ((innerSL ℝ (‖tx k - x'Seq k‖⁻¹ • (tx k - x'Seq k))).comp (.fst ℝ H₁ H₂)) (pSeq k) := by
      have hsub : HasFDerivAt (fun p : H₁ × H₂ ↦ p.1 - x'Seq k)
          (ContinuousLinearMap.fst ℝ H₁ H₂) (pSeq k) := by
        simpa using (ContinuousLinearMap.fst ℝ H₁ H₂).hasFDerivAt.sub_const (x'Seq k)
      exact (hasFDerivAt_norm_of_ne_zero (sub_ne_zero.2 (htx_ne k))).comp (pSeq k) hsub
    have hf₂ : HasFDerivAt (fun p : H₁ × H₂ ↦ c k * ‖p.2 - ySeq k‖ ^ 2)
        ((innerSL ℝ (vSeq k)).comp (.snd ℝ H₁ H₂)) (pSeq k) := by
      have hsub : HasFDerivAt (fun p : H₁ × H₂ ↦ p.2 - ySeq k)
          (ContinuousLinearMap.snd ℝ H₁ H₂) (pSeq k) := by
        simpa using (ContinuousLinearMap.snd ℝ H₁ H₂).hasFDerivAt.sub_const (ySeq k)
      have hsq := hsub.norm_sq.const_mul (c k)
      convert hsq using 1
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
      simp [vSeq]
      ring
    have hf : HasFDerivAt (Ψ k)
        ((innerSL ℝ (‖tx k - x'Seq k‖⁻¹ • (tx k - x'Seq k))).comp (.fst ℝ H₁ H₂) +
          (innerSL ℝ (vSeq k)).comp (.snd ℝ H₁ H₂)) (pSeq k) := hf₁.add hf₂
    have hnormCone := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hpS k).1 hlocMin hf
    rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff]
    convert hnormCone using 1
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    simp [uSeq, sub_eq_add_neg]
    ring
  have hu_mem_sphere : ∀ m, uSeq (m + N) ∈ Metric.sphere (0 : H₁) 1 := fun m ↦ by
    rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm (m + N)
  obtain ⟨u, hu_sph, φ, hφ, hu_lim⟩ :=
    (isCompact_sphere (0 : H₁) 1).isSeqCompact hu_mem_sphere
  have hshift : Tendsto (fun m ↦ φ m + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hu_mem : u ∈ innerLimitingCoderivative F xBar yBar 0 :=
    mem_innerLimitingCoderivative_iff_exists_seq.2
      ⟨fun m ↦ tx (φ m + N), fun m ↦ uSeq (φ m + N), fun m ↦ ty (φ m + N), fun m ↦ vSeq (φ m + N),
        fun m ↦ hcoderiv (φ m), htx_lim.comp hshift, hty_lim.comp hshift, hv_lim.comp hshift,
        hu_lim⟩
  rw [hker, mem_singleton_iff] at hu_mem
  rw [Metric.mem_sphere, dist_zero_right, hu_mem, norm_zero] at hu_sph
  exact zero_ne_one hu_sph

/-- **Mordukhovich Criterion**: in finite-dimensional real inner product spaces, if
`(xBar, yBar) ∈ SetValuedMap.graph F` and the graph of `F` is locally closed around `(xBar, yBar)`,
then `F` has the Aubin property at `(xBar, yBar)` if and only if
`innerLimitingCoderivative F xBar yBar 0 = {0}`. -/
theorem hasAubinPropertyAt_iff_innerLimitingCoderivative_zero_eq_singleton_zero {F : H₁ → Set H₂}
    {xBar : H₁} {yBar : H₂} (hxy : (xBar, yBar) ∈ SetValuedMap.graph F)
    (hclosed : ∃ W ∈ 𝓝 (xBar, yBar), IsClosed (SetValuedMap.graph F ∩ W)) :
    HasAubinPropertyAt F xBar yBar ↔ innerLimitingCoderivative F xBar yBar 0 = {0} :=
  ⟨innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt,
    hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero hxy hclosed⟩

end MordukhovichFiniteDim

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the two-branch map `w ↦ {x : ℝ | |x| = |w|}` has the Aubin property at
`(0, 0)` and satisfies the Mordukhovich criterion `D*F(0, 0)(0) = {0}`. -/
theorem hasAubinPropertyAt_abs_branch_real :
    HasAubinPropertyAt (fun w : ℝ ↦ {x : ℝ | |x| = |w|}) 0 0 ∧
      innerLimitingCoderivative (fun w : ℝ ↦ {x : ℝ | |x| = |w|}) 0 0 0 = {0} := by
  let F : ℝ → Set ℝ := fun w ↦ {x : ℝ | |x| = |w|}
  have hA : HasAubinPropertyAt F 0 0 := by
    have hxy : ((0 : ℝ), (0 : ℝ)) ∈ SetValuedMap.graph F := by simp [F]
    have hcl : IsClosed (SetValuedMap.graph F ∩ Set.univ) := by
      rw [inter_univ]
      exact isClosed_eq (continuous_abs.comp continuous_snd) (continuous_abs.comp continuous_fst)
    refine ⟨hxy, ⟨Set.univ, Filter.univ_mem, hcl⟩,
      Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, 1, zero_le_one,
      fun x₁ _ x₂ _ y₁ ⟨hy₁F, _⟩ ↦ ?_⟩
    have hy₁_abs : |y₁| = |x₁| := hy₁F
    rcases le_or_gt 0 y₁ with hy₁ | hy₁
    · refine ⟨|x₂|, by simp [F], ?_⟩
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_of_nonneg hy₁, hy₁_abs]
      exact abs_abs_sub_abs_le_abs_sub x₁ x₂
    · refine ⟨-|x₂|, by simp [F], ?_⟩
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hy₁_eq : y₁ = -|x₁| := by
        have := abs_of_neg hy₁
        linarith
      rw [hy₁_eq, show -|x₁| - -|x₂| = -(|x₁| - |x₂|) by ring, abs_neg]
      exact abs_abs_sub_abs_le_abs_sub x₁ x₂
  exact ⟨hA, innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt hA⟩

/-- Negative sharpness witness: the cuspidal map `w ↦ {x : ℝ | x ^ 3 = w ^ 2}` fails the Aubin
property at `(0, 0)` and violates the Mordukhovich kernel condition `D*F(0, 0)(0) = {0}`. -/
theorem not_hasAubinPropertyAt_cube_sq_real :
    ¬ HasAubinPropertyAt (fun w : ℝ ↦ {x : ℝ | x ^ 3 = w ^ 2}) 0 0 ∧
      innerLimitingCoderivative (fun w : ℝ ↦ {x : ℝ | x ^ 3 = w ^ 2}) 0 0 0 ≠ {0} := by
  let F : ℝ → Set ℝ := fun w ↦ {x : ℝ | x ^ 3 = w ^ 2}
  have hxy : ((0 : ℝ), (0 : ℝ)) ∈ SetValuedMap.graph F := by simp [F]
  have hcl : ∃ W ∈ 𝓝 ((0 : ℝ), (0 : ℝ)), IsClosed (SetValuedMap.graph F ∩ W) :=
    ⟨Set.univ, Filter.univ_mem, by
      rw [inter_univ]
      exact isClosed_eq ((continuous_snd.pow 3)) ((continuous_fst.pow 2))⟩
  have hnotA : ¬ HasAubinPropertyAt F 0 0 := by
    rintro ⟨-, -, U, hU, V, hV, L, hL, hLip⟩
    obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨rV, hrV, hballV⟩ := Metric.mem_nhds_iff.1 hV
    let t : ℝ := min (min (rU / 2) (1 / (L + 2))) (1 / 2)
    have ht_pos : 0 < t := lt_min (lt_min (half_pos hrU) (by positivity)) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ht3_lt : t ^ 3 < rU := by
      have ht_le : t ≤ rU / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith
      have ht3_le : t ^ 3 ≤ t := by nlinarith
      linarith
    have hx₂U : t ^ 3 ∈ U := hballU (Metric.mem_ball.2 <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos ht_pos 3)]; exact ht3_lt)
    obtain ⟨y₂, hy₂F, hdist⟩ :=
      hLip 0 (mem_of_mem_nhds hU) (t ^ 3) hx₂U 0 ⟨by simp [F], mem_of_mem_nhds hV⟩
    have hy₂_eq : y₂ = t ^ 2 := by
      have hcube : y₂ ^ 3 = (t ^ 2) ^ 3 := by
        calc y₂ ^ 3 = (t ^ 3) ^ 2 := hy₂F
          _ = (t ^ 2) ^ 3 := by ring
      have hsub : (y₂ - t ^ 2) * ((y₂ + t ^ 2 / 2) ^ 2 + 3 / 4 * (t ^ 2) ^ 2) = 0 := by
        linarith
      rcases mul_eq_zero.1 hsub with h0 | hpos
      · linarith
      · exfalso
        have : 0 < (y₂ + t ^ 2 / 2) ^ 2 + 3 / 4 * (t ^ 2) ^ 2 := by positivity
        linarith
    rw [hy₂_eq, zero_sub, norm_neg, zero_sub, norm_neg,
      Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg (pow_nonneg ht_pos.le 3)] at hdist
    have ht_inv : t ≤ 1 / (L + 2) := (min_le_left _ _).trans (min_le_right _ _)
    have hLt : L * t < 1 := by
      have hL2 : 0 < L + 2 := by positivity
      calc L * t ≤ L * (1 / (L + 2)) := mul_le_mul_of_nonneg_left ht_inv hL
        _ = L / (L + 2) := by ring
        _ < 1 := (div_lt_one hL2).2 (by linarith)
    have hmul : L * t ^ 3 < t ^ 2 := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      calc L * t ^ 3 = (L * t) * t ^ 2 := by ring
        _ < 1 * t ^ 2 := mul_lt_mul_of_pos_right hLt ht2
        _ = t ^ 2 := one_mul _
    exact hmul.not_ge hdist
  have hnotKer : innerLimitingCoderivative F 0 0 0 ≠ {0} := fun hker ↦
    hnotA (hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero hxy hcl hker)
  exact ⟨hnotA, hnotKer⟩

end Witnesses

end VariationalAnalysis
