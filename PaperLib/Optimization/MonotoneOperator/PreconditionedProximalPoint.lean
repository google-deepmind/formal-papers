module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preconditioned Proximal Point Algorithms and Proximal ALM

Preconditioned inexact proximal point theory for maximally monotone operators on real Hilbert
spaces (Li–Sun–Toh 2020) and the convex composite proximal augmented Lagrangian (`proxALM`)
saddle-operator bridge.

## Main declarations

- Metric operators & weighted geometry: `IsMetricOperator`, `prodMetricOp`, `metricNorm`,
  `metricInfDist`, `abs_inner_metric_le`, `metricNorm_add_le`, `metricNorm_sub_sq`,
  `sqrt_lower_mul_norm_le_metricNorm`, `metricNorm_le_sqrt_upper_mul_norm`,
  `norm_apply_le_sqrt_upper_mul_metricNorm`, `metricInfDist_triangle`,
  `sqrt_lower_mul_infDist_le_metricInfDist`, `metricInfDist_le_sqrt_upper_mul_infDist`.
- Resolvent & projection: `precondResolvent`, `precondResolvent_smul_id_one_eq_resolvent`,
  `precondResolvent_id_one_eq_resolvent_one`, `IsMaximalMonotone.precondResolvent_mem`,
  `IsMaximalMonotone.existsUnique_precondResolvent_mem_of_coercive`,
  `IsMaximalMonotone.precondResolvent_mem_of_coercive`,
  `IsMaximalMonotone.eq_precondResolvent_iff_of_coercive`,
  `IsMaximalMonotone.norm_precondResolvent_sub_le_of_coercive`,
  `IsMaximalMonotone.existsUnique_precondResolvent_mem`, `metricProj`, `existsUnique_metricProj`,
  `IsMaximalMonotone.precondResolvent_firm_nonexpansive`,
  `IsMaximalMonotone.metricNorm_sub_precondResolvent_le`.
- Inexact `pPPA`: `pppa_metricInfDist_le`, `pppa_isBounded_range`, `pppa_tendsto_zeroSet`,
  `pPPAContractionRate`, `pppa_linear_contraction`, `pppa_linear_contraction_of_euc_subregular`,
  `pppa_linear_contraction_of_euc_subregular_ball`, `pppa_linear_contraction_of_global_subregular`,
  `metricInfDist_le_sqrt_upper_mul_of_euc_subregular`, `tendsto_pPPAContractionRate_nhds`,
  `pPPAContractionRate_limit_lt_one`, `tendsto_pPPAContractionRate_atTop`.
- Composite `proxALM`: `CompositeState`, `compositeMetricOp`, `compositePrimalObj`,
  `compositeDualObj`, `compositeKKTOp`, `isMaximalMonotone_compositeKKTOp`,
  `isMinOn_compositePrimalObj_of_mem_zeroSet`, `isMinOn_compositeDualObj_of_mem_zeroSet`,
  `compositeAugLag`, `proxALMSubproblem`, `proxALMDualUpdate`, `hasGradientAt_proxALMSubproblem`,
  `mem_compositeKKTOp_of_proxALM_step`, `metricNorm_sub_precondResolvent_compositeKKTOp_le`.
- Witnesses: `exists_metricInfDist_le_and_lt_infDist_of_lower_lt_one`.

## References

* R. T. Rockafellar, *Monotone Operators and the Proximal Point Algorithm*, SIAM J. Control Optim.
  (1976), doi:10.1137/0314056.
* R. T. Rockafellar, *Augmented Lagrangians and Applications of the Proximal Point Algorithm in
  Convex Programming*, Math. Oper. Res. (1976), doi:10.1287/moor.1.2.97.
* P. L. Combettes and B. C. Vũ, *Variable metric quasi-Fejér monotonicity*, Nonlinear Anal.
  (2012), doi:10.1016/j.na.2012.09.008.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
* E. K. Ryu and W. Yin, *Large-Scale Convex Optimization*, Cambridge Univ. Press, 2022,
  doi:10.1017/9781009160865; R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*,
  Springer, 1998, doi:10.1007/978-3-642-02431-3.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Self-Adjoint Positive-Definite Metric Operators and Weighted Distances -/

section MetricOperator
variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- A continuous linear operator $M : H \to_L H$ is a *metric operator* with spectral bounds
$(l_{\min}, l_{\max})$ if $M$ is symmetric, $l_{\min} > 0$, and
$l_{\min}\|x\|^2 \le \langle x, M x\rangle \le l_{\max}\|x\|^2$ for all $x \in H$. -/
structure IsMetricOperator (M : H →L[ℝ] H) (lMin lMax : ℝ) : Prop where
  isSymmetric : M.toLinearMap.IsSymmetric
  pos_lower : 0 < lMin
  lower_le : ∀ x : H, lMin * ‖x‖ ^ 2 ≤ ⟪x, M x⟫_ℝ
  le_upper : ∀ x : H, ⟪x, M x⟫_ℝ ≤ lMax * ‖x‖ ^ 2

theorem isMetricOperator_iff {M : H →L[ℝ] H} {lMin lMax : ℝ} :
    IsMetricOperator M lMin lMax ↔ M.toLinearMap.IsSymmetric ∧ 0 < lMin ∧
      (∀ x : H, lMin * ‖x‖ ^ 2 ≤ ⟪x, M x⟫_ℝ) ∧ (∀ x : H, ⟪x, M x⟫_ℝ ≤ lMax * ‖x‖ ^ 2) :=
  ⟨fun h ↦ ⟨h.isSymmetric, h.pos_lower, h.lower_le, h.le_upper⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2,
      h3, h4⟩⟩

section MetricOpHelpers
variable {M : H →L[ℝ] H} {lMin lMax : ℝ}
theorem IsMetricOperator.inner_nonneg (h : IsMetricOperator M lMin lMax) (x : H) :
    0 ≤ ⟪x, M x⟫_ℝ := (mul_nonneg h.pos_lower.le (sq_nonneg ‖x‖)).trans (h.lower_le x)
theorem IsMetricOperator.inner_symm (h : IsMetricOperator M lMin lMax) (x y : H) :
    ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ := h.isSymmetric x y
theorem IsMetricOperator.inner_comm (h : IsMetricOperator M lMin lMax) (x y : H) :
    ⟪y, M x⟫_ℝ = ⟪x, M y⟫_ℝ := by rw [real_inner_comm, h.inner_symm]
private lemma IsMetricOperator.upper_pos (h : IsMetricOperator M lMin lMax) {v : H} (hv : v ≠ 0) :
    0 < lMax :=
  pos_of_mul_pos_left ((mul_pos h.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
    ((h.lower_le v).trans (h.le_upper v))) (sq_nonneg _)
end MetricOpHelpers

/-- The identity operator on any real inner product space is a metric operator with bounds `(1, 1)`.
-/
theorem isMetricOperator_id : IsMetricOperator (ContinuousLinearMap.id ℝ H) 1 1 :=
  ⟨fun _ _ ↦ rfl, zero_lt_one, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Block-diagonal product of two continuous linear operators on `WithLp 2 (H₁ × H₂)`. -/
@[expose] def prodMetricOp (M₁ : H₁ →L[ℝ] H₁) (M₂ : H₂ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp <|
    (M₁.prodMap M₂).comp (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap
@[simp, grind =] theorem prodMetricOp_apply (M₁ : H₁ →L[ℝ] H₁) (M₂ : H₂ →L[ℝ] H₂)
    (x : WithLp 2 (H₁ × H₂)) : prodMetricOp M₁ M₂ x = WithLp.toLp 2 (M₁ x.ofLp.1, M₂ x.ofLp.2) :=
  rfl

/-- The block-diagonal product of two metric operators is a metric operator. -/
theorem IsMetricOperator.prod {M₁ : H₁ →L[ℝ] H₁} {M₂ : H₂ →L[ℝ] H₂} {l₁ u₁ l₂ u₂ : ℝ}
    (h₁ : IsMetricOperator M₁ l₁ u₁) (h₂ : IsMetricOperator M₂ l₂ u₂) :
    IsMetricOperator (prodMetricOp M₁ M₂) (min l₁ l₂) (max u₁ u₂) := by
  refine ⟨fun _ _ ↦ by simp [WithLp.prod_inner_apply, h₁.inner_symm, h₂.inner_symm],
    lt_min h₁.pos_lower h₂.pos_lower, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply, prodMetricOp_apply, mul_add]
  · exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (h₁.lower_le _)) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (h₂.lower_le _))
  · exact add_le_add ((h₁.le_upper _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _))) ((h₂.le_upper _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sq_nonneg _)))

/-- The $M$-weighted norm $\|x\|_M := \sqrt{\langle x, M x \rangle}$. -/
@[expose] noncomputable def metricNorm (M : H →L[ℝ] H) (x : H) : ℝ := Real.sqrt ⟪x, M x⟫_ℝ
theorem metricNorm_def (M : H →L[ℝ] H) (x : H) : metricNorm M x = Real.sqrt ⟪x, M x⟫_ℝ := rfl
@[simp] theorem metricNorm_zero (M : H →L[ℝ] H) : metricNorm M 0 = 0 := by simp [metricNorm_def]
theorem metricNorm_nonneg (M : H →L[ℝ] H) (x : H) : 0 ≤ metricNorm M x := Real.sqrt_nonneg _
@[simp] theorem metricNorm_neg (M : H →L[ℝ] H) (x : H) : metricNorm M (-x) = metricNorm M x := by
  simp [metricNorm_def]
theorem metricNorm_smul (M : H →L[ℝ] H) (c : ℝ) (x : H) :
    metricNorm M (c • x) = |c| * metricNorm M x := by
  rw [metricNorm_def, metricNorm_def, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem continuous_metricNorm (M : H →L[ℝ] H) : Continuous (metricNorm M) :=
  Real.continuous_sqrt.comp (continuous_id.inner M.continuous)

/-- The $M$-weighted infimal distance $\mathrm{dist}_M(x, S) := \inf_{y \in S} \|x - y\|_M$. -/
@[expose] noncomputable def metricInfDist (M : H →L[ℝ] H) (x : H) (S : Set H) : ℝ :=
  sInf (metricNorm M '' ((x - ·) '' S))
theorem metricInfDist_def (M : H →L[ℝ] H) (x : H) (S : Set H) :
    metricInfDist M x S = sInf (metricNorm M '' ((x - ·) '' S)) := rfl
theorem metricInfDist_nonneg (M : H →L[ℝ] H) (x : H) (S : Set H) : 0 ≤ metricInfDist M x S :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ metricNorm_nonneg M _
theorem metricInfDist_le_metricNorm (M : H →L[ℝ] H) {x y : H} {S : Set H} (hy : y ∈ S) :
    metricInfDist M x S ≤ metricNorm M (x - y) :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ metricNorm_nonneg M _⟩ ⟨x - y, ⟨y, hy, rfl⟩, rfl⟩
theorem le_metricInfDist (M : H →L[ℝ] H) {x : H} {S : Set H} {c : ℝ} (hS : S.Nonempty)
    (hc : ∀ y ∈ S, c ≤ metricNorm M (x - y)) : c ≤ metricInfDist M x S :=
  le_csInf ((hS.image _).image _) fun _ ⟨_, ⟨y, hy, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ hc y hy
theorem metricInfDist_of_mem (M : H →L[ℝ] H) {x : H} {S : Set H} (hx : x ∈ S) :
    metricInfDist M x S = 0 :=
  le_antisymm ((metricInfDist_le_metricNorm M (x := x) hx).trans_eq (by simp))
    (metricInfDist_nonneg M x S)

section MetricNormProperties
variable {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
include hM
theorem metricNorm_sq (x : H) : metricNorm M x ^ 2 = ⟪x, M x⟫_ℝ := Real.sq_sqrt (hM.inner_nonneg x)
theorem metricNorm_eq_zero_iff {x : H} : metricNorm M x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right
    ((hM.lower_le x).trans_eq (by rw [← metricNorm_sq hM x, h0, sq, mul_zero])) hM.pos_lower)
    (sq_nonneg _))), fun h0 ↦ by simp [h0]⟩

/-- Polarization identities for `metricNorm M (a ± b) ^ 2`. -/
theorem metricNorm_sub_sq (a b : H) :
    metricNorm M (a - b) ^ 2 = metricNorm M a ^ 2 - 2 * ⟪a, M b⟫_ℝ + metricNorm M b ^ 2 := by
  rw [metricNorm_sq hM, metricNorm_sq hM, metricNorm_sq hM, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, hM.inner_comm a b]; ring
theorem metricNorm_add_sq (a b : H) :
    metricNorm M (a + b) ^ 2 = metricNorm M a ^ 2 + 2 * ⟪a, M b⟫_ℝ + metricNorm M b ^ 2 := by
  rw [metricNorm_sq hM, metricNorm_sq hM, metricNorm_sq hM, map_add, inner_add_left,
    inner_add_right, inner_add_right, hM.inner_comm a b]; ring

/-- Cauchy–Schwarz inequality: $|\langle x, M y \rangle| \le \|x\|_M \|y\|_M$. -/
theorem abs_inner_metric_le (x y : H) : |⟪x, M y⟫_ℝ| ≤ metricNorm M x * metricNorm M y := by
  have hdisc : ⟪x, M y⟫_ℝ ^ 2 ≤ metricNorm M x ^ 2 * metricNorm M y ^ 2 := by
    by_cases hy : metricNorm M y = 0
    · simp [(metricNorm_eq_zero_iff hM).mp hy]
    · have hy2 : 0 < metricNorm M y ^ 2 := sq_pos_of_ne_zero hy
      set t : ℝ := -⟪x, M y⟫_ℝ / metricNorm M y ^ 2
      have h0 := hM.inner_nonneg (x + t • y)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hM.inner_comm x y, ← metricNorm_sq hM x, ← metricNorm_sq hM y] at h0
      have hmul := mul_nonneg h0 hy2.le
      have hsimp : (metricNorm M x ^ 2 + t * ⟪x, M y⟫_ℝ +
          (t * ⟪x, M y⟫_ℝ + t * (t * metricNorm M y ^ 2))) * metricNorm M y ^ 2 =
          metricNorm M x ^ 2 * metricNorm M y ^ 2 - ⟪x, M y⟫_ℝ ^ 2 := by
        dsimp only [t]; field_simp [hy2.ne']; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (metricNorm_nonneg M x)
    (metricNorm_nonneg M y)), mul_pow]; exact Real.sqrt_le_sqrt hdisc

/-- Triangle inequality for the $M$-weighted norm. -/
theorem metricNorm_add_le (x y : H) : metricNorm M (x + y) ≤ metricNorm M x + metricNorm M y := by
  have hsq : metricNorm M (x + y) ^ 2 ≤ (metricNorm M x + metricNorm M y) ^ 2 := by
    rw [metricNorm_add_sq hM x y]; linarith [(le_abs_self _).trans (abs_inner_metric_le hM x y)]
  nlinarith [metricNorm_nonneg M (x + y), metricNorm_nonneg M x, metricNorm_nonneg M y]

/-- Lower spectral comparison: $\sqrt{l_{\min}} \|x\| \le \|x\|_M$. -/
theorem sqrt_lower_mul_norm_le_metricNorm (x : H) : Real.sqrt lMin * ‖x‖ ≤ metricNorm M x := by
  rw [metricNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hM.pos_lower.le]
  exact Real.sqrt_le_sqrt (hM.lower_le x)

/-- Upper spectral comparison: $\|x\|_M \le \sqrt{l_{\max}} \|x\|$. -/
theorem metricNorm_le_sqrt_upper_mul_norm (x : H) : metricNorm M x ≤ Real.sqrt lMax * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [metricNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (hM.upper_pos hx).le]
    exact Real.sqrt_le_sqrt (hM.le_upper x)

/-- Operator bound in the $M$-metric: $\|M x\| \le \sqrt{l_{\max}} \|x\|_M$. -/
theorem norm_apply_le_sqrt_upper_mul_metricNorm (x : H) :
    ‖M x‖ ≤ Real.sqrt lMax * metricNorm M x := by
  by_cases hMx : M x = 0
  · simp [hMx, mul_nonneg (Real.sqrt_nonneg _) (metricNorm_nonneg _ _)]
  · have h1 : ‖M x‖ ^ 2 ≤ (Real.sqrt lMax * ‖M x‖) * metricNorm M x :=
      ((by rw [← real_inner_self_eq_norm_sq]
           exact (le_abs_self _).trans (abs_inner_metric_le hM (M x) x)) :
        ‖M x‖ ^ 2 ≤ metricNorm M (M x) * metricNorm M x).trans
        (mul_le_mul_of_nonneg_right (metricNorm_le_sqrt_upper_mul_norm hM (M x))
          (metricNorm_nonneg _ _))
    exact le_of_mul_le_mul_left (by nlinarith) (norm_pos_iff.mpr hMx)

/-- Triangle inequality for `metricInfDist M` on nonempty sets. -/
theorem metricInfDist_triangle {S : Set H} (hS : S.Nonempty) (x y : H) :
    metricInfDist M x S ≤ metricNorm M (x - y) + metricInfDist M y S := by
  have hle : metricInfDist M x S - metricNorm M (x - y) ≤ metricInfDist M y S :=
    le_metricInfDist M hS fun z hz ↦ by
      have h2 : metricNorm M (x - z) ≤ metricNorm M (x - y) + metricNorm M (y - z) := by
        simpa [sub_add_sub_cancel] using metricNorm_add_le hM (x - y) (y - z)
      linarith [metricInfDist_le_metricNorm M (x := x) hz]
  linarith

/-- Lower spectral comparison: $\sqrt{l_{\min}}\,\mathrm{dist}(x, S) \le \mathrm{dist}_M(x, S)$. -/
theorem sqrt_lower_mul_infDist_le_metricInfDist {S : Set H} (hS : S.Nonempty) (x : H) :
    Real.sqrt lMin * Metric.infDist x S ≤ metricInfDist M x S :=
  le_metricInfDist M hS fun y hy ↦ ((mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy)
    (Real.sqrt_nonneg _)).trans_eq (by rw [dist_eq_norm])).trans
    (sqrt_lower_mul_norm_le_metricNorm hM (x - y))

/-- Upper spectral comparison: $\mathrm{dist}_M(x, S) \le \sqrt{l_{\max}}\,\mathrm{dist}(x, S)$. -/
theorem metricInfDist_le_sqrt_upper_mul_infDist {S : Set H} (hS : S.Nonempty) (x : H) :
    metricInfDist M x S ≤ Real.sqrt lMax * Metric.infDist x S := by
  by_cases hsub : ∀ v : H, v = 0
  · obtain ⟨y, hy⟩ := hS; rw [show x = y by rw [hsub x, hsub y], metricInfDist_of_mem M hy]
    exact mul_nonneg (Real.sqrt_nonneg _) Metric.infDist_nonneg
  · push Not at hsub; obtain ⟨v, hv⟩ := hsub
    have hsp : 0 < Real.sqrt lMax := Real.sqrt_pos.mpr (hM.upper_pos hv)
    rw [← div_le_iff₀' hsp]; refine (Metric.le_infDist hS).mpr fun y hy ↦ ?_
    rw [div_le_iff₀' hsp, dist_eq_norm]
    exact (metricInfDist_le_metricNorm M hy).trans (metricNorm_le_sqrt_upper_mul_norm hM (x - y))

/-- Metric-to-Euclidean ball conversion:
$\mathrm{dist}_M(x, S) \le r \implies \mathrm{dist}(x, S) \le r / \sqrt{l_{\min}}$. -/
theorem infDist_le_div_sqrt_lower_of_metricInfDist_le {S : Set H} (hS : S.Nonempty) {x : H} {r : ℝ}
    (hr : metricInfDist M x S ≤ r) : Metric.infDist x S ≤ r / Real.sqrt lMin :=
  (le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)).mpr
    ((sqrt_lower_mul_infDist_le_metricInfDist hM hS x).trans hr)
end MetricNormProperties
end MetricOperator

/-! ### Preconditioned Resolvent and $M$-Metric Projection -/

section PrecondResolvent
section PrecondDefs
variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
/-- The $M$-preconditioned resolvent $P_{\sigma T}^M(z) = (M + \sigma T)^{-1}(M z)$, returning a
solution $w$ to $\sigma^{-1} M(z - w) \in T(w)$ when one exists and `0` otherwise. -/
@[expose] noncomputable def precondResolvent (M : H →L[ℝ] H) (T : H → Set H) (σ : ℝ) (z : H) :
    H := by
  classical exact if h : ∃ w : H, (1 / σ) • M (z - w) ∈ T w then Classical.choose h else 0
theorem precondResolvent_def (M : H →L[ℝ] H) (T : H → Set H) (σ : ℝ) (z : H) :
    precondResolvent M T σ z =
      (by classical
        exact if h : ∃ w : H, (1 / σ) • M (z - w) ∈ T w then Classical.choose h else 0) := rfl
theorem precondResolvent_eq_zero_of_not_exists {M : H →L[ℝ] H} {T : H → Set H} {σ : ℝ} {z : H}
    (h : ¬ ∃ w : H, (1 / σ) • M (z - w) ∈ T w) : precondResolvent M T σ z = 0 := by
  classical rw [precondResolvent_def, dite_eq_right_of_eq_false (eq_false h)]
theorem precondResolvent_spec_of_exists {M : H →L[ℝ] H} {T : H → Set H} {σ : ℝ} {z : H}
    (h : ∃ w : H, (1 / σ) • M (z - w) ∈ T w) :
    (1 / σ) • M (z - precondResolvent M T σ z) ∈ T (precondResolvent M T σ z) := by
  classical
  exact (show precondResolvent M T σ z = Classical.choose h by
    simp only [precondResolvent_def, h, ↓reduceDIte]) ▸ Classical.choose_spec h
end PrecondDefs

/-- For $M = \gamma \mathrm{Id}_H$ ($\gamma \ne 0$) and $\sigma = 1$, `precondResolvent` reduces
to `resolvent (opSmul γ⁻¹ A) 1`. -/
theorem precondResolvent_smul_id_one_eq_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ} (hγ : γ ≠ 0) (A : H → Set H) (z : H) :
    precondResolvent (γ • ContinuousLinearMap.id ℝ H) A 1 z = resolvent (opSmul γ⁻¹ A) 1 z := by
  classical
  have heqv : ∀ w : H, (1 / 1 : ℝ) • (γ • ContinuousLinearMap.id ℝ H) (z - w) ∈ A w ↔
      ∃ u ∈ opSmul γ⁻¹ A w, w + (1 : ℝ) • u = z := fun w ↦ by
    simp only [one_div, inv_one, one_smul, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, mem_opSmul_iff]
    refine ⟨fun hw ↦ ⟨z - w, ⟨γ • (z - w), hw, inv_smul_smul₀ hγ _⟩, add_sub_cancel w z⟩, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, hsum⟩
    exact (show γ • (z - w) = u by rw [← eq_sub_of_add_eq' hsum, smul_inv_smul₀ hγ]) ▸ hu
  by_cases h : ∃ w : H, (1 / 1 : ℝ) • (γ • ContinuousLinearMap.id ℝ H) (z - w) ∈ A w
  · have h' : ∃ w : H, ∃ u ∈ opSmul γ⁻¹ A w, w + (1 : ℝ) • u = z :=
      let ⟨w, hw⟩ := h; ⟨w, (heqv w).mp hw⟩
    simp only [precondResolvent_def, resolvent_def, h', ↓reduceDIte,
      funext fun w ↦ propext (heqv w)]
  · rw [precondResolvent_eq_zero_of_not_exists h,
      resolvent_eq_zero_of_not_exists fun ⟨w, hw⟩ ↦ h ⟨w, (heqv w).mpr hw⟩]

/-- For $M = \mathrm{Id}_H$ and $\sigma = 1$, `precondResolvent` coincides with `resolvent A 1`. -/
theorem precondResolvent_id_one_eq_resolvent_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H → Set H) :
    precondResolvent (ContinuousLinearMap.id ℝ H) A 1 = resolvent A 1 := by
  funext z; simpa [opSmul_one] using precondResolvent_smul_id_one_eq_resolvent one_ne_zero A z

/-- The $M$-metric projection onto $\Lambda$, defined as the unit-step $M$-preconditioned resolvent
of the convex normal cone $N_\Lambda$. -/
@[expose] noncomputable def metricProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (Λ : Set H) (z : H) : H :=
  precondResolvent M (VariationalAnalysis.convexNormalCone Λ) 1 z
theorem metricProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (Λ : Set H) (z : H) :
    metricProj M Λ z = precondResolvent M (VariationalAnalysis.convexNormalCone Λ) 1 z := rfl

section PrecondResolventHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {T : H → Set H} {σ : ℝ}

/-- Unique existence of the preconditioned resolvent for any coercive bounded linear operator $E$
($\langle y, E y \rangle \ge c \|y\|^2$, $c > 0$). -/
theorem IsMaximalMonotone.existsUnique_precondResolvent_mem_of_coercive {E : H →L[ℝ] H} {c : ℝ}
    (hc : 0 < c) (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) (hT : IsMaximalMonotone T)
    (hσ : 0 < σ) (z : H) : ∃! w : H, (1 / σ) • E (z - w) ∈ T w := by
  let S : H →L[ℝ] H := (1 / σ) • (E - c • ContinuousLinearMap.id ℝ H)
  have hS : ∀ x : H, 0 ≤ ⟪x, S x⟫_ℝ := fun x ↦ by
    change 0 ≤ ⟪x, (1 / σ) • (E x - c • x)⟫_ℝ
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_nonneg (one_div_nonneg.mpr hσ.le) (sub_nonneg.mpr (hE x))
  obtain ⟨w, ⟨_, ⟨v, hv, _, rfl, rfl⟩, hw_eq⟩, _⟩ :=
    (hT.add_continuousLinearMap hS).existsUnique_resolvent_eq (div_pos hσ hc) ((1 / c) • E z)
  have hv_eq : v = (1 / σ) • E (z - w) := by
    have hS_eval : (σ / c) • S w = (1 / c) • E w - w := by
      change (σ / c) • ((1 / σ) • (E w - c • w)) = (1 / c) • E w - w
      rw [smul_smul, smul_sub, smul_smul, show σ / c * (1 / σ) = 1 / c by field_simp,
        show 1 / c * c = 1 by field_simp, one_smul]
    have h1 : (σ / c) • v = (1 / c) • (E z - E w) := by
      rw [smul_add, hS_eval] at hw_eq; rw [smul_sub, ← hw_eq]; abel
    have h2 := congrArg (fun x : H ↦ (c / σ) • x) h1
    simpa only [smul_smul, show c / σ * (σ / c) = 1 by field_simp,
      show c / σ * (1 / c) = 1 / σ by field_simp, one_smul, ← map_sub] using h2
  have hw_mem : (1 / σ) • E (z - w) ∈ T w := hv_eq ▸ hv
  refine ⟨w, hw_mem, fun w' hw' ↦ ?_⟩
  have hmono := hT.isSetMonotone hw' hw_mem
  rw [show (1 / σ) • E (z - w') - (1 / σ) • E (z - w) = -(1 / σ) • E (w' - w) by
    rw [← smul_sub, ← map_sub, neg_smul, ← smul_neg, ← map_neg]; congr 2; abel,
    real_inner_smul_right] at hmono
  have hle : c * ‖w' - w‖ ^ 2 ≤ 0 := (hE (w' - w)).trans (by nlinarith [one_div_pos.mpr hσ])
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _))))

/-- Unique existence of the $M$-preconditioned resolvent via Minty's theorem on
$T + \sigma^{-1}(M - l_{\min} I)$. -/
theorem IsMaximalMonotone.existsUnique_precondResolvent_mem (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : 0 < σ) (z : H) : ∃! w : H, (1 / σ) • M (z - w) ∈ T w :=
  hT.existsUnique_precondResolvent_mem_of_coercive hM.pos_lower hM.lower_le hσ z
theorem IsMaximalMonotone.precondResolvent_mem_of_coercive {E : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) (hT : IsMaximalMonotone T) (hσ : 0 < σ) (z : H) :
    (1 / σ) • E (z - precondResolvent E T σ z) ∈ T (precondResolvent E T σ z) :=
  precondResolvent_spec_of_exists
    (hT.existsUnique_precondResolvent_mem_of_coercive hc hE hσ z).exists
theorem IsMaximalMonotone.precondResolvent_mem (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : 0 < σ) (z : H) :
    (1 / σ) • M (z - precondResolvent M T σ z) ∈ T (precondResolvent M T σ z) :=
  hT.precondResolvent_mem_of_coercive hM.pos_lower hM.lower_le hσ z
theorem IsMaximalMonotone.eq_precondResolvent_iff_of_coercive {E : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) (hT : IsMaximalMonotone T) (hσ : 0 < σ) {w z : H} :
    w = precondResolvent E T σ z ↔ (1 / σ) • E (z - w) ∈ T w :=
  ⟨fun h ↦ h ▸ hT.precondResolvent_mem_of_coercive hc hE hσ z, fun hw ↦
    let ⟨_, _, hu⟩ := hT.existsUnique_precondResolvent_mem_of_coercive hc hE hσ z
    (hu w hw).trans (hu _ (hT.precondResolvent_mem_of_coercive hc hE hσ z)).symm⟩
theorem IsMaximalMonotone.eq_precondResolvent_iff (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : 0 < σ) {w z : H} :
    w = precondResolvent M T σ z ↔ (1 / σ) • M (z - w) ∈ T w :=
  hT.eq_precondResolvent_iff_of_coercive hM.pos_lower hM.lower_le hσ
theorem IsMaximalMonotone.norm_precondResolvent_sub_le_of_coercive {E : H →L[ℝ] H} {c : ℝ}
    (hc : 0 < c) (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) (hT : IsMaximalMonotone T)
    (hσ : 0 < σ) (z₁ z₂ : H) :
    ‖precondResolvent E T σ z₁ - precondResolvent E T σ z₂‖ ≤ c⁻¹ * ‖E z₁ - E z₂‖ := by
  set p₁ := precondResolvent E T σ z₁; set p₂ := precondResolvent E T σ z₂
  have hmono := mul_nonneg hσ.le (hT.isSetMonotone
    (hT.precondResolvent_mem_of_coercive hc hE hσ z₁)
    (hT.precondResolvent_mem_of_coercive hc hE hσ z₂))
  rw [← real_inner_smul_right, smul_sub, smul_smul, mul_one_div_cancel hσ.ne', smul_smul,
    mul_one_div_cancel hσ.ne', one_smul, one_smul, ← map_sub,
    show (z₁ - p₁) - (z₂ - p₂) = (z₁ - z₂) - (p₁ - p₂) by abel, map_sub,
    inner_sub_right, map_sub] at hmono
  have hcs := (by linarith [hE (p₁ - p₂)] : c * ‖p₁ - p₂‖ ^ 2 ≤ ⟪p₁ - p₂, E z₁ - E z₂⟫_ℝ).trans
    ((le_abs_self _).trans (abs_real_inner_le_norm (p₁ - p₂) _))
  by_cases hp : p₁ = p₂
  · rw [hp, sub_self, norm_zero]; positivity
  · exact (le_inv_mul_iff₀ hc).mpr (by nlinarith [norm_sub_pos_iff.mpr hp])

theorem IsMaximalMonotone.precondResolvent_eq_self_iff (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : 0 < σ) {z : H} :
    precondResolvent M T σ z = z ↔ z ∈ zeroSet T := by
  rw [eq_comm, hT.eq_precondResolvent_iff hM hσ]; simp

/-- $M$-firm nonexpansiveness of the preconditioned resolvent. -/
theorem IsMaximalMonotone.precondResolvent_firm_nonexpansive (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : 0 < σ) (z₁ z₂ : H) :
    metricNorm M (precondResolvent M T σ z₁ - precondResolvent M T σ z₂) ^ 2 +
      metricNorm M ((z₁ - precondResolvent M T σ z₁) - (z₂ - precondResolvent M T σ z₂)) ^ 2 ≤
      metricNorm M (z₁ - z₂) ^ 2 := by
  set p₁ := precondResolvent M T σ z₁; set p₂ := precondResolvent M T σ z₂
  have hmono := hT.isSetMonotone (hT.precondResolvent_mem hM hσ z₁)
    (hT.precondResolvent_mem hM hσ z₂)
  rw [← smul_sub, ← map_sub, real_inner_smul_right] at hmono
  have hnn := nonneg_of_mul_nonneg_right hmono (one_div_pos.mpr hσ)
  have hpol := metricNorm_add_sq hM (p₁ - p₂) ((z₁ - p₁) - (z₂ - p₂))
  rw [show (p₁ - p₂) + ((z₁ - p₁) - (z₂ - p₂)) = z₁ - z₂ by abel] at hpol; linarith

theorem IsMaximalMonotone.precondResolvent_firm_nonexpansive_zero
    (hM : IsMetricOperator M lMin lMax) (hT : IsMaximalMonotone T) (hσ : 0 < σ) {z zStar : H}
    (hzStar : zStar ∈ zeroSet T) :
    metricNorm M (precondResolvent M T σ z - zStar) ^ 2 +
      metricNorm M (z - precondResolvent M T σ z) ^ 2 ≤ metricNorm M (z - zStar) ^ 2 := by
  simpa [(hT.precondResolvent_eq_self_iff hM hσ).mpr hzStar] using
    hT.precondResolvent_firm_nonexpansive hM hσ z zStar

/-- Residual error bound: if $w \in T(z_+)$, then
$\|z_+ - P_{\sigma T}^M(z)\|_M \le l_{\min}^{-1/2} \|M(z_+ - z) + \sigma w\|$. -/
theorem IsMaximalMonotone.metricNorm_sub_precondResolvent_le (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : 0 < σ) {z zNext w : H} (hw : w ∈ T zNext) :
    metricNorm M (zNext - precondResolvent M T σ z) ≤
      (1 / Real.sqrt lMin) * ‖M (zNext - z) + σ • w‖ := by
  set p := precondResolvent M T σ z; have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  have hmul : 0 ≤ σ * ⟪zNext - p, w - (1 / σ) • M (z - p)⟫_ℝ :=
    mul_nonneg hσ.le (hT.isSetMonotone hw (hT.precondResolvent_mem hM hσ z))
  rw [← real_inner_smul_right, smul_sub, smul_smul, mul_one_div_cancel hσ.ne', one_smul,
    show σ • w - M (z - p) = (M (zNext - z) + σ • w) - M (zNext - p) by
      rw [map_sub, map_sub, map_sub]; abel,
    inner_sub_right, ← metricNorm_sq hM (zNext - p)] at hmul
  have hsq : metricNorm M (zNext - p) ^ 2 ≤
      metricNorm M (zNext - p) * ((1 / Real.sqrt lMin) * ‖M (zNext - z) + σ • w‖) :=
    calc metricNorm M (zNext - p) ^ 2 ≤ ‖zNext - p‖ * ‖M (zNext - z) + σ • w‖ := by
          linarith [real_inner_le_norm (zNext - p) (M (zNext - z) + σ • w)]
      _ ≤ (metricNorm M (zNext - p) / Real.sqrt lMin) * ‖M (zNext - z) + σ • w‖ :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀' hsp).mpr
            (sqrt_lower_mul_norm_le_metricNorm hM (zNext - p))) (norm_nonneg _)
      _ = metricNorm M (zNext - p) * ((1 / Real.sqrt lMin) * ‖M (zNext - z) + σ • w‖) := by ring
  by_cases h0 : metricNorm M (zNext - p) = 0
  · rw [h0]; exact mul_nonneg (one_div_nonneg.mpr hsp.le) (norm_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (metricNorm_nonneg M _) (Ne.symm h0))

theorem metricProj_spec (hM : IsMetricOperator M lMin lMax) {Λ : Set H}
    (hΛ_ne : Λ.Nonempty) (hΛ_closed : IsClosed Λ) (hΛ_conv : Convex ℝ Λ) (z : H) :
    metricProj M Λ z ∈ Λ ∧ ∀ y ∈ Λ, ⟪M (z - metricProj M Λ z), y - metricProj M Λ z⟫_ℝ ≤ 0 := by
  simpa [metricProj_def, VariationalAnalysis.mem_convexNormalCone_iff] using
    (isMaximalMonotone_convexNormalCone hΛ_ne hΛ_closed hΛ_conv).precondResolvent_mem hM
      zero_lt_one z

theorem metricProj_mem (hM : IsMetricOperator M lMin lMax) {Λ : Set H}
    (hΛ_ne : Λ.Nonempty) (hΛ_closed : IsClosed Λ) (hΛ_conv : Convex ℝ Λ) (z : H) :
    metricProj M Λ z ∈ Λ := (metricProj_spec hM hΛ_ne hΛ_closed hΛ_conv z).1

theorem metricNorm_sub_metricProj_eq_metricInfDist (hM : IsMetricOperator M lMin lMax) {Λ : Set H}
    (hΛ_ne : Λ.Nonempty) (hΛ_closed : IsClosed Λ) (hΛ_conv : Convex ℝ Λ) (z : H) :
    metricNorm M (z - metricProj M Λ z) = metricInfDist M z Λ := by
  obtain ⟨hp_mem, hp_vi⟩ := metricProj_spec hM hΛ_ne hΛ_closed hΛ_conv z
  refine le_antisymm (le_metricInfDist M hΛ_ne fun y hy ↦ ?_) (metricInfDist_le_metricNorm M hp_mem)
  have hpol := metricNorm_sub_sq hM (z - metricProj M Λ z) (y - metricProj M Λ z)
  rw [show (z - metricProj M Λ z) - (y - metricProj M Λ z) = z - y by abel,
    hM.inner_comm (y - metricProj M Λ z) (z - metricProj M Λ z), real_inner_comm] at hpol
  nlinarith [hp_vi y hy, sq_nonneg (metricNorm M (y - metricProj M Λ z)),
    metricNorm_nonneg M (z - metricProj M Λ z), metricNorm_nonneg M (z - y)]

/-- Unique existence of the $M$-metric projection onto any nonempty closed convex set. -/
theorem existsUnique_metricProj (hM : IsMetricOperator M lMin lMax) {Λ : Set H}
    (hΛ_ne : Λ.Nonempty) (hΛ_closed : IsClosed Λ) (hΛ_conv : Convex ℝ Λ) (z : H) :
    ∃! p : H, p ∈ Λ ∧ metricNorm M (z - p) = metricInfDist M z Λ := by
  obtain ⟨hp_mem, hp_vi⟩ := metricProj_spec hM hΛ_ne hΛ_closed hΛ_conv z
  have hp_eq := metricNorm_sub_metricProj_eq_metricInfDist hM hΛ_ne hΛ_closed hΛ_conv z
  refine ⟨metricProj M Λ z, ⟨hp_mem, hp_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hpol := metricNorm_sub_sq hM (z - metricProj M Λ z) (y - metricProj M Λ z)
  rw [show (z - metricProj M Λ z) - (y - metricProj M Λ z) = z - y by abel,
    hM.inner_comm (y - metricProj M Λ z) (z - metricProj M Λ z), real_inner_comm,
    hy_eq, hp_eq] at hpol
  exact sub_eq_zero.mp ((metricNorm_eq_zero_iff hM).mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [hp_vi y hy_mem]) (sq_nonneg _))))

theorem IsMaximalMonotone.metricInfDist_precondResolvent_le (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hΛ : (zeroSet T).Nonempty) (hσ : 0 < σ) (z : H) :
    metricInfDist M (precondResolvent M T σ z) (zeroSet T) ≤ metricInfDist M z (zeroSet T) := by
  set p := metricProj M (zeroSet T) z
  have hp_mem := metricProj_mem hM hΛ hT.isClosed_zeroSet hT.convex_zeroSet z
  have hfirm := hT.precondResolvent_firm_nonexpansive_zero hM hσ hp_mem (z := z)
  have hle : metricNorm M (precondResolvent M T σ z - p) ≤ metricNorm M (z - p) := by
    nlinarith [sq_nonneg (metricNorm M (z - precondResolvent M T σ z)),
      metricNorm_nonneg M (precondResolvent M T σ z - p), metricNorm_nonneg M (z - p)]
  exact (metricInfDist_le_metricNorm M hp_mem).trans (hle.trans_eq
    (metricNorm_sub_metricProj_eq_metricInfDist hM hΛ hT.isClosed_zeroSet hT.convex_zeroSet z))
end PrecondResolventHilbert
end PrecondResolvent

/-! ### Preconditioned Inexact Proximal Point Algorithm (`pPPA`, Li–Sun–Toh 2020) -/

section PreconditionedPPA
section GlobalConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {T : H → Set H} {z : ℕ → H} {σ ε : ℕ → ℝ}

private lemma pppa_norm_step_le [CompleteSpace H] (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : ∀ k, 0 < σ k)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k)
    {zStar : H} (hzStar : zStar ∈ zeroSet T) (k : ℕ) :
    metricNorm M (z (k + 1) - zStar) ≤ metricNorm M (z k - zStar) + ε k := by
  set p := precondResolvent M T (σ k) (z k)
  have htri : metricNorm M (z (k + 1) - zStar) ≤
      metricNorm M (z (k + 1) - p) + metricNorm M (p - zStar) := by
    simpa [sub_add_sub_cancel] using metricNorm_add_le hM (z (k + 1) - p) (p - zStar)
  have hfirm := hT.precondResolvent_firm_nonexpansive_zero hM (hσ k) hzStar (z := z k)
  nlinarith [hA k, sq_nonneg (metricNorm M (z k - p)), metricNorm_nonneg M (p - zStar),
    metricNorm_nonneg M (z k - zStar)]

private lemma pppa_norm_le_tsum [CompleteSpace H] (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : ∀ k, 0 < σ k) (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k)
    {zStar : H} (hzStar : zStar ∈ zeroSet T) (k : ℕ) :
    metricNorm M (z k - zStar) ≤ (∑' j, ε j) + metricNorm M (z 0 - zStar) := by
  have hrec : ∀ n, metricNorm M (z n - zStar) ≤
      (∑ j ∈ Finset.range n, ε j) + metricNorm M (z 0 - zStar) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [pppa_norm_step_le hM hT hσ hA hzStar n]
  linarith [hrec k, hε_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hε_nn j]

/-- Under Criterion `(A)`, every iterate stays within $\sum_j \varepsilon_j +
\mathrm{dist}_M(z^0, \mathrm{zer}(T))$ of $\mathrm{zer}(T)$. -/
theorem pppa_metricInfDist_le [CompleteSpace H] (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hΛ : (zeroSet T).Nonempty) (hσ : ∀ k, 0 < σ k)
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k) (k : ℕ) :
    metricInfDist M (z k) (zeroSet T) ≤ (∑' j, ε j) + metricInfDist M (z 0) (zeroSet T) := by
  have hp0 := metricProj_mem hM hΛ hT.isClosed_zeroSet hT.convex_zeroSet (z 0)
  exact (metricInfDist_le_metricNorm M hp0).trans
    ((pppa_norm_le_tsum hM hT hσ hε_nn hε_sum hA hp0 k).trans_eq <| by
      rw [metricNorm_sub_metricProj_eq_metricInfDist hM hΛ hT.isClosed_zeroSet
        hT.convex_zeroSet (z 0)])

/-- Under Criterion `(A)`, the iterate sequence is bounded in $H$. -/
theorem pppa_isBounded_range [CompleteSpace H] (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hΛ : (zeroSet T).Nonempty) (hσ : ∀ k, 0 < σ k)
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k) :
    Bornology.IsBounded (Set.range z) := by
  obtain ⟨zStar, hzStar⟩ := hΛ; rw [isBounded_iff_forall_norm_le]
  refine ⟨((∑' j, ε j) + metricNorm M (z 0 - zStar)) / Real.sqrt lMin + ‖zStar‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := (le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)).mpr
    ((sqrt_lower_mul_norm_le_metricNorm hM (z k - zStar)).trans
      (pppa_norm_le_tsum hM hT hσ hε_nn hε_sum hA hzStar k))
  have h2 := norm_add_le (z k - zStar) zStar; rw [sub_add_cancel] at h2; linarith

private lemma pppa_tendsto_metricNorm_sub [CompleteSpace H] (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hσ : ∀ k, 0 < σ k) (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k)
    {zStar : H} (hzStar : zStar ∈ zeroSet T) :
    ∃ L : ℝ, Tendsto (fun k ↦ metricNorm M (z k - zStar)) atTop (𝓝 L) := by
  let tail : ℕ → ℝ := fun k ↦ ∑' j, ε (j + k)
  let a : ℕ → ℝ := fun k ↦ metricNorm M (z k - zStar) + tail k
  have htail_step (k : ℕ) : tail k = ε k + tail (k + 1) := by
    simpa [tail, Nat.add_assoc, Nat.add_comm 1] using
      ((summable_nat_add_iff k).mpr hε_sum).tsum_eq_zero_add
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [a]; linarith [pppa_norm_step_le hM hT hσ hA hzStar k, htail_step k]
  have ha_bdd : BddBelow (Set.range a) := ⟨0, fun _ ⟨k, hk⟩ ↦
    hk ▸ add_nonneg (metricNorm_nonneg M _) (tsum_nonneg fun j ↦ hε_nn (j + k))⟩
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := ∑' j, ε j) |>.sub hε_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub; exact hsub.congr fun k ↦ by linarith [hε_sum.sum_add_tsum_nat_add k]
  refine ⟨⨅ k, a k, ?_⟩
  have hsub := (tendsto_atTop_ciInf ha_anti ha_bdd).sub htail_zero
  rw [sub_zero] at hsub; exact hsub.congr fun k ↦ by simp [a]

/-- Global convergence of the preconditioned proximal point algorithm under summable inexactness:
in a finite-dimensional real inner product space, every sequence satisfying Criterion `(A)` with
$\sigma_k \ge \sigma_0 > 0$ converges to some $z^* \in \mathrm{zer}(T)$. -/
theorem pppa_tendsto_zeroSet [FiniteDimensional ℝ H] (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hΛ : (zeroSet T).Nonempty) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ_ge : ∀ k, σ₀ ≤ σ k) (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k) :
    ∃ zStar ∈ zeroSet T, Tendsto z atTop (𝓝 zStar) := by
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ hσ₀.trans_le (hσ_ge k)
  obtain ⟨z₀, hz₀⟩ := hΛ
  obtain ⟨L, hL⟩ := pppa_tendsto_metricNorm_sub hM hT hσ_pos hε_nn hε_sum hA hz₀
  let p : ℕ → H := fun k ↦ precondResolvent M T (σ k) (z k)
  have hp_tendsto : Tendsto (fun k ↦ metricNorm M (p k - z₀)) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (hL.comp (tendsto_add_atTop_nat 1)).sub hε_sum.tendsto_atTop_zero) hL
      (fun k ↦ by
        have htri := metricNorm_add_le hM (z (k + 1) - p k) (p k - z₀)
        rw [sub_add_sub_cancel] at htri; linarith [hA k])
      (fun k ↦ by
        have := hT.precondResolvent_firm_nonexpansive_zero hM (hσ_pos k) hz₀ (z := z k)
        nlinarith [sq_nonneg (metricNorm M (z k - p k)), metricNorm_nonneg M (p k - z₀),
          metricNorm_nonneg M (z k - z₀)])
  have hdiff_zero : Tendsto (fun k ↦ ‖z k - p k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ metricNorm M (z k - p k) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (g := fun k ↦ metricNorm M (z k - z₀) ^ 2 - metricNorm M (p k - z₀) ^ 2)
        (fun _ ↦ sq_nonneg _) (fun k ↦ by
          have := hT.precondResolvent_firm_nonexpansive_zero hM (hσ_pos k) hz₀ (z := z k); linarith)
        (by simpa using (hL.pow 2).sub (hp_tendsto.pow 2))
    have h1 : Tendsto (fun k ↦ metricNorm M (z k - p k)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
        (fun k ↦ Real.sqrt_sq (metricNorm_nonneg M _))
    exact squeeze_zero (g := fun k ↦ metricNorm M (z k - p k) / Real.sqrt lMin)
      (fun _ ↦ norm_nonneg _) (fun k ↦ (le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)).mpr
        (sqrt_lower_mul_norm_le_metricNorm hM (z k - p k)))
      (by simpa using h1.div_const (Real.sqrt lMin))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (pppa_isBounded_range hM hT ⟨z₀, hz₀⟩ hσ_pos hε_nn hε_sum hA)
  obtain ⟨zStar, _, φ, hφ_mono, hφ_tendsto⟩ := (isCompact_closedBall (0 : H) R).tendsto_subseq
    fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR (z k) (mem_range_self k)
  have hp_sub : Tendsto (fun n ↦ p (φ n)) atTop (𝓝 zStar) := by
    have ht := hφ_tendsto.sub (tendsto_zero_iff_norm_tendsto_zero.mpr
      (hdiff_zero.comp hφ_mono.tendsto_atTop))
    rw [sub_zero] at ht
    exact ht.congr fun n ↦ by change z (φ n) - (z (φ n) - p (φ n)) = p (φ n); abel
  have hw_zero : Tendsto (fun n ↦ (1 / σ (φ n)) • M (z (φ n) - p (φ n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun n ↦ (1 / σ₀) * (‖M‖ * ‖z (φ n) - p (φ n)‖))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using ((hdiff_zero.comp hφ_mono.tendsto_atTop).const_mul ‖M‖).const_mul (1 / σ₀)))
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hσ_pos (φ n)).le)]
    exact mul_le_mul (one_div_le_one_div_of_le hσ₀ (hσ_ge (φ n))) (M.le_opNorm _)
      (norm_nonneg _) (one_div_nonneg.mpr hσ₀.le)
  have hzStar_mem : zStar ∈ zeroSet T := hT.mem_of_monotone fun y v hv ↦
    ge_of_tendsto ((hp_sub.sub tendsto_const_nhds).inner (hw_zero.sub tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ hT.isSetMonotone (hT.precondResolvent_mem hM (hσ_pos _) _) hv)
  obtain ⟨L', hL'⟩ := pppa_tendsto_metricNorm_sub hM hT hσ_pos hε_nn hε_sum hA hzStar_mem
  have hL'_sub : Tendsto (fun n ↦ metricNorm M (z (φ n) - zStar)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_metricNorm M).tendsto 0).comp (by simpa using hφ_tendsto.sub_const zStar)
  rw [tendsto_nhds_unique (hL'.comp hφ_mono.tendsto_atTop) hL'_sub] at hL'
  exact ⟨zStar, hzStar_mem, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (g := fun k ↦ metricNorm M (z k - zStar) / Real.sqrt lMin)
      (fun _ ↦ norm_nonneg _) (fun k ↦ (le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)).mpr
        (sqrt_lower_mul_norm_le_metricNorm hM (z k - zStar)))
      (by simpa using hL'.div_const (Real.sqrt lMin))⟩
end GlobalConvergence

section LinearConvergence
/-- The Li–Sun–Toh contraction rate factor:
$\mu_k = \frac{1}{1 - \delta_k}\bigl(\delta_k + (1 + \delta_k) \frac{\kappa l_{\max}}
{\sqrt{\sigma_k^2 + \kappa^2 l_{\max}^2}}\bigr)$. -/
@[expose] noncomputable def pPPAContractionRate (κ lMax σ_k δ_k : ℝ) : ℝ :=
  (1 / (1 - δ_k)) * (δ_k + (1 + δ_k) * κ * lMax / Real.sqrt (σ_k ^ 2 + κ ^ 2 * lMax ^ 2))
theorem pPPAContractionRate_def (κ lMax σ_k δ_k : ℝ) : pPPAContractionRate κ lMax σ_k δ_k =
    (1 / (1 - δ_k)) * (δ_k + (1 + δ_k) * κ * lMax / Real.sqrt (σ_k ^ 2 + κ ^ 2 * lMax ^ 2)) := rfl

/-- Limit of `pPPAContractionRate` when $\sigma_k \to \sigma_\infty > 0$ and $\delta_k \to 0$. -/
theorem tendsto_pPPAContractionRate_nhds {κ lMax σInf : ℝ} {σ δ : ℕ → ℝ}
    (hσInf : 0 < σInf) (hσ : Tendsto σ atTop (𝓝 σInf)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ pPPAContractionRate κ lMax (σ k) (δ k)) atTop
      (𝓝 (κ * lMax / Real.sqrt (σInf ^ 2 + κ ^ 2 * lMax ^ 2))) := by
  have hd : 0 < Real.sqrt (σInf ^ 2 + κ ^ 2 * lMax ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσInf) (by positivity))
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ)
    (by norm_num)
  have h2 := (Real.continuous_sqrt.tendsto _).comp
    ((hσ.pow 2).add (tendsto_const_nhds (x := κ ^ 2 * lMax ^ 2)))
  simpa [pPPAContractionRate_def] using h1.mul (hδ.add
    (((((tendsto_const_nhds (x := (1 : ℝ))).add hδ).mul_const κ).mul_const lMax).div h2 hd.ne'))

/-- The asymptotic contraction rate is strictly less than $1$ whenever $\sigma_\infty > 0$. -/
theorem pPPAContractionRate_limit_lt_one {κ lMax σInf : ℝ} (hσInf : 0 < σInf) :
    κ * lMax / Real.sqrt (σInf ^ 2 + κ ^ 2 * lMax ^ 2) < 1 := by
  rw [div_lt_one
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσInf) (by positivity)))]
  calc κ * lMax ≤ |κ * lMax| := le_abs_self _
    _ = Real.sqrt ((κ * lMax) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ < Real.sqrt (σInf ^ 2 + κ ^ 2 * lMax ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [mul_pow]; linarith [sq_pos_of_pos hσInf])

/-- Asymptotic Q-superlinear convergence: when $\sigma_k \to +\infty$ and $\delta_k \to 0$,
`pPPAContractionRate` converges to $0$. -/
theorem tendsto_pPPAContractionRate_atTop {κ lMax : ℝ} {σ δ : ℕ → ℝ}
    (hσ : Tendsto σ atTop atTop) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ pPPAContractionRate κ lMax (σ k) (δ k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ 1 / (1 - δ k)) atTop (𝓝 1) := by
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).inv₀ (by norm_num)
  have hd : Tendsto (fun k ↦ Real.sqrt (σ k ^ 2 + κ ^ 2 * lMax ^ 2)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_abs_self (σ k)).trans <|
      (Real.sqrt_sq_eq_abs (σ k)).symm.trans_le <|
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))) hσ
  have hnum := (((tendsto_const_nhds (x := (1 : ℝ))).add hδ).mul_const κ).mul_const lMax
  have hfrac : Tendsto (fun k ↦ (1 + δ k) * κ * lMax / Real.sqrt (σ k ^ 2 + κ ^ 2 * lMax ^ 2))
      atTop (𝓝 0) := by simpa [div_eq_mul_inv] using hnum.mul (tendsto_inv_atTop_zero.comp hd)
  simpa [pPPAContractionRate_def] using h1.mul (hδ.add hfrac)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {T : H → Set H} {z : ℕ → H} {σ ε δ : ℕ → ℝ}

private lemma pppa_linear_contraction_aux (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hΛ : (zeroSet T).Nonempty) {κ : ℝ}
    (hσ : ∀ k, 0 < σ k) (hκ : 0 < κ) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_lt : ∀ k, δ k < 1)
    (hB : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤
      δ k * metricNorm M (z (k + 1) - z k)) {k : ℕ}
    (hstep : ∀ y ∈ T (precondResolvent M T (σ k) (z k)),
      metricInfDist M (precondResolvent M T (σ k) (z k)) (zeroSet T) ≤
        Real.sqrt lMax * (κ * ‖y‖)) :
    metricInfDist M (z (k + 1)) (zeroSet T) ≤
      pPPAContractionRate κ lMax (σ k) (δ k) * metricInfDist M (z k) (zeroSet T) := by
  by_cases hsub : ∀ v : H, v = 0
  · obtain ⟨zStar, hzStar⟩ := hΛ
    rw [show z (k + 1) = zStar by rw [hsub (z (k + 1)), hsub zStar],
      show z k = zStar by rw [hsub (z k), hsub zStar], metricInfDist_of_mem M hzStar, mul_zero]
  · push Not at hsub; obtain ⟨v₀, hv₀⟩ := hsub; have hmax_pos : 0 < lMax := hM.upper_pos hv₀
    set p := precondResolvent M T (σ k) (z k); set zStar := metricProj M (zeroSet T) (z k)
    have hzStar := metricProj_mem hM hΛ hT.isClosed_zeroSet hT.convex_zeroSet (z k)
    have hdk_eq := metricNorm_sub_metricProj_eq_metricInfDist hM hΛ hT.isClosed_zeroSet
      hT.convex_zeroSet (z k)
    have hdp_le_step : metricInfDist M p (zeroSet T) ≤
        (κ * lMax / σ k) * metricNorm M (z k - p) := by
      have h1 := mul_le_mul_of_nonneg_left (norm_apply_le_sqrt_upper_mul_metricNorm hM (z k - p))
        (one_div_nonneg.mpr (hσ k).le)
      calc metricInfDist M p (zeroSet T)
          ≤ Real.sqrt lMax * (κ * ‖(1 / σ k) • M (z k - p)‖) :=
            hstep _ (hT.precondResolvent_mem hM (hσ k) (z k))
        _ = Real.sqrt lMax * (κ * ((1 / σ k) * ‖M (z k - p)‖)) := by
            rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hσ k).le)]
        _ ≤ Real.sqrt lMax * (κ * ((1 / σ k) * (Real.sqrt lMax * metricNorm M (z k - p)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hκ.le) (Real.sqrt_nonneg _)
        _ = (κ * (Real.sqrt lMax * Real.sqrt lMax) / σ k) * metricNorm M (z k - p) := by ring
        _ = (κ * lMax / σ k) * metricNorm M (z k - p) := by rw [Real.mul_self_sqrt hmax_pos.le]
    have hfirm := hT.precondResolvent_firm_nonexpansive_zero hM (hσ k) hzStar (z := z k)
    have hfirm_d : metricInfDist M p (zeroSet T) ^ 2 + metricNorm M (z k - p) ^ 2 ≤
        metricInfDist M (z k) (zeroSet T) ^ 2 := by
      rw [← hdk_eq]; nlinarith [metricInfDist_le_metricNorm M (x := p) hzStar,
        metricInfDist_nonneg M p (zeroSet T), metricNorm_nonneg M (p - zStar)]
    set θ := κ * lMax / Real.sqrt (σ k ^ 2 + κ ^ 2 * lMax ^ 2)
    have hθ_nn : 0 ≤ θ := div_nonneg (mul_nonneg hκ.le hmax_pos.le) (Real.sqrt_nonneg _)
    have hdp_contr : metricInfDist M p (zeroSet T) ≤ θ * metricInfDist M (z k) (zeroSet T) := by
      have hdenom_pos : 0 < σ k ^ 2 + κ ^ 2 * lMax ^ 2 := by positivity
      have hmul : σ k * metricInfDist M p (zeroSet T) ≤ κ * lMax * metricNorm M (z k - p) := by
        have h := mul_le_mul_of_nonneg_left hdp_le_step (hσ k).le
        rwa [show σ k * (κ * lMax / σ k * metricNorm M (z k - p)) =
          κ * lMax * metricNorm M (z k - p) by field_simp [(hσ k).ne']] at h
      have hstep_sq : σ k ^ 2 * metricInfDist M p (zeroSet T) ^ 2 ≤
          (κ * lMax) ^ 2 * metricNorm M (z k - p) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀
          (mul_nonneg (hσ k).le (metricInfDist_nonneg M p _)) hmul 2
      have hdiv : metricInfDist M p (zeroSet T) ^ 2 ≤ (θ * metricInfDist M (z k) (zeroSet T)) ^ 2 :=
        by
        rw [mul_pow, div_pow, Real.sq_sqrt hdenom_pos.le, div_mul_eq_mul_div,
          le_div_iff₀ hdenom_pos, mul_comm]
        have hm := mul_le_mul_of_nonneg_left hfirm_d (sq_nonneg (κ * lMax)); rw [mul_pow]; linarith
      nlinarith [metricInfDist_nonneg M p (zeroSet T),
        mul_nonneg hθ_nn (metricInfDist_nonneg M (z k) (zeroSet T))]
    have hzk_p_le : metricNorm M (p - z k) ≤ metricInfDist M (z k) (zeroSet T) := by
      rw [show metricNorm M (p - z k) = metricNorm M (z k - p) by rw [← metricNorm_neg, neg_sub]]
      nlinarith [sq_nonneg (metricInfDist M p (zeroSet T)),
        metricNorm_nonneg M (z k - p), metricInfDist_nonneg M (z k) (zeroSet T)]
    have htri : metricNorm M (z (k + 1) - z k) ≤
        metricNorm M (z (k + 1) - p) + metricNorm M (p - z k) := by
      simpa [sub_add_sub_cancel] using metricNorm_add_le hM (z (k + 1) - p) (p - z k)
    have h1md : 0 < 1 - δ k := sub_pos.mpr (hδ_lt k)
    have herr_bd : metricNorm M (z (k + 1) - p) ≤
        (δ k / (1 - δ k)) * metricInfDist M (z k) (zeroSet T) := by
      calc metricNorm M (z (k + 1) - p) ≤ δ k * metricNorm M (z (k + 1) - z k) := hB k
        _ ≤ δ k * (metricInfDist M (z k) (zeroSet T) / (1 - δ k)) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀' h1md).mpr (by linarith [hB k])) (hδ_nn k)
        _ = (δ k / (1 - δ k)) * metricInfDist M (z k) (zeroSet T) := by ring
    have hrate : δ k / (1 - δ k) + θ ≤ pPPAContractionRate κ lMax (σ k) (δ k) := by
      rw [pPPAContractionRate_def, show δ k / (1 - δ k) + θ = (1 / (1 - δ k)) *
          (δ k + (1 - δ k) * θ) by field_simp [h1md.ne'], show (1 / (1 - δ k)) *
          (δ k + (1 + δ k) * κ * lMax / Real.sqrt (σ k ^ 2 + κ ^ 2 * lMax ^ 2)) =
          (1 / (1 - δ k)) * (δ k + (1 + δ k) * θ) by dsimp only [θ]; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hδ_nn k, hθ_nn]) (one_div_nonneg.mpr h1md.le)
    calc metricInfDist M (z (k + 1)) (zeroSet T)
        ≤ metricNorm M (z (k + 1) - p) + metricInfDist M p (zeroSet T) :=
          metricInfDist_triangle hM hΛ (z (k + 1)) p
      _ ≤ (δ k / (1 - δ k) + θ) * metricInfDist M (z k) (zeroSet T) := by linarith
      _ ≤ pPPAContractionRate κ lMax (σ k) (δ k) * metricInfDist M (z k) (zeroSet T) :=
          mul_le_mul_of_nonneg_right hrate (metricInfDist_nonneg M _ _)

/-- Linear and asymptotically superlinear contraction of `pPPA` under relative stopping error
$\|z^{k+1} - P_{\sigma_k T}^M(z^k)\|_M \le \delta_k \|z^{k+1} - z^k\|_M$ and metric subregularity
on $\{w \mid \mathrm{dist}_M(w, \Lambda) \le r\}$. -/
theorem pppa_linear_contraction (hM : IsMetricOperator M lMin lMax) (hT : IsMaximalMonotone T)
    (hΛ : (zeroSet T).Nonempty) {r κ : ℝ} (hσ : ∀ k, 0 < σ k) (hκ : 0 < κ)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_lt : ∀ k, δ k < 1)
    (hB : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤
      δ k * metricNorm M (z (k + 1) - z k))
    {k : ℕ} (hstay : metricInfDist M (z k) (zeroSet T) ≤ r)
    (hsubreg : ∀ w : H, metricInfDist M w (zeroSet T) ≤ r →
      ∀ y ∈ T w, Metric.infDist w (zeroSet T) ≤ κ * ‖y‖) :
    metricInfDist M (z (k + 1)) (zeroSet T) ≤
      pPPAContractionRate κ lMax (σ k) (δ k) * metricInfDist M (z k) (zeroSet T) :=
  pppa_linear_contraction_aux hM hT hΛ hσ hκ hδ_nn hδ_lt hB fun y hy ↦
    (metricInfDist_le_sqrt_upper_mul_infDist hM hΛ _).trans
      (mul_le_mul_of_nonneg_left
        (hsubreg _ ((hT.metricInfDist_precondResolvent_le hM hΛ (hσ k) (z k)).trans hstay) y hy)
        (Real.sqrt_nonneg _))

/-- Corollary under Euclidean metric subregularity on the converted radius $r / \sqrt{l_{\min}}$. -/
theorem pppa_linear_contraction_of_euc_subregular (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hΛ : (zeroSet T).Nonempty) {κ : ℝ}
    (hσ : ∀ k, 0 < σ k) (hκ : 0 < κ) (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_lt : ∀ k, δ k < 1)
    (hB : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤
      δ k * metricNorm M (z (k + 1) - z k))
    (hsubreg : ∀ w : H,
      Metric.infDist w (zeroSet T) ≤
        ((∑' j, ε j) + metricInfDist M (z 0) (zeroSet T)) / Real.sqrt lMin →
      ∀ y ∈ T w, Metric.infDist w (zeroSet T) ≤ κ * ‖y‖) (k : ℕ) :
    metricInfDist M (z (k + 1)) (zeroSet T) ≤
      pPPAContractionRate κ lMax (σ k) (δ k) * metricInfDist M (z k) (zeroSet T) :=
  pppa_linear_contraction hM hT hΛ hσ hκ hδ_nn hδ_lt hB
    (pppa_metricInfDist_le hM hT hΛ hσ hε_nn hε_sum hA k)
    (fun w hw ↦ hsubreg w (infDist_le_div_sqrt_lower_of_metricInfDist_le hM hΛ hw))

/-- On a finite-dimensional real Hilbert space with $l_{\max} \ge 1$, Euclidean metric
subregularity on $\{w \mid \mathrm{dist}(w, \Lambda) \le r\}$ yields
$\mathrm{dist}_M(p, \Lambda) \le \kappa\sqrt{l_{\max}}\,\|y\|$ for all $p$ with
$\mathrm{dist}_M(p, \Lambda) \le r$ and $y \in T(p)$ via the Euclidean resolvent curve. -/
theorem metricInfDist_le_sqrt_upper_mul_of_euc_subregular [FiniteDimensional ℝ H]
    (hM : IsMetricOperator M lMin lMax) (hT : IsMaximalMonotone T)
    (hΛ : (zeroSet T).Nonempty) {r κ : ℝ} (hκ : 0 < κ) (hlMax : 1 ≤ lMax)
    (hsubreg : ∀ w : H, Metric.infDist w (zeroSet T) ≤ r →
      ∀ v ∈ T w, Metric.infDist w (zeroSet T) ≤ κ * ‖v‖)
    {p y : H} (hp : metricInfDist M p (zeroSet T) ≤ r) (hy : y ∈ T p) :
    metricInfDist M p (zeroSet T) ≤ Real.sqrt lMax * (κ * ‖y‖) := by
  by_cases hle : Metric.infDist p (zeroSet T) ≤ r
  · exact (metricInfDist_le_sqrt_upper_mul_infDist hM hΛ p).trans
      (mul_le_mul_of_nonneg_left (hsubreg p hle y hy) (Real.sqrt_nonneg _))
  · push Not at hle
    have hr_pos : 0 < r := by
      by_contra hr_le; push Not at hr_le
      have hmp0 : metricInfDist M p (zeroSet T) = 0 :=
        le_antisymm (hp.trans hr_le) (metricInfDist_nonneg M p _)
      have hsq_pos : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
      have h := sqrt_lower_mul_infDist_le_metricInfDist hM hΛ p; rw [hmp0] at h
      nlinarith [Metric.infDist_nonneg (x := p) (s := zeroSet T)]
    let idM : IsMetricOperator (ContinuousLinearMap.id ℝ H) 1 1 := isMetricOperator_id
    let w : ℝ → H := fun s ↦
      if 0 < s then precondResolvent (ContinuousLinearMap.id ℝ H) T s p else p
    let v : ℝ → H := fun s ↦ (1 / s) • (p - w s)
    have hv_mem : ∀ {s : ℝ}, 0 < s → v s ∈ T (w s) := fun {s} hs ↦ by
      simpa [w, v, hs] using hT.precondResolvent_mem idM hs p
    have hv_norm : ∀ {s : ℝ}, 0 < s → ‖v s‖ ≤ ‖y‖ := fun {s} hs ↦ by
      have hmono := hT.isSetMonotone hy (hv_mem hs)
      rw [show p - w s = s • v s by simp only [v, smul_smul, mul_one_div_cancel hs.ne', one_smul],
        real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at hmono
      have hsub_nn := nonneg_of_mul_nonneg_right hmono hs
      nlinarith [real_inner_le_norm (v s) y, norm_nonneg (v s), norm_nonneg y]
    have hw_sub : ∀ {s : ℝ}, 0 < s → ‖p - w s‖ ≤ s * ‖y‖ := fun {s} hs ↦ by
      rw [show p - w s = s • v s by simp only [v, smul_smul, mul_one_div_cancel hs.ne', one_smul],
        norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left (hv_norm hs) hs.le
    have hw_lip : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), ‖w s - w t‖ ≤ ‖y‖ * |s - t| :=
      fun s hs t ht ↦ by
      rcases lt_or_eq_of_le hs with hs_pos | rfl
      · rcases lt_or_eq_of_le ht with ht_pos | rfl
        · have hscaled :=
            mul_nonneg (mul_pos hs_pos ht_pos).le (hT.isSetMonotone (hv_mem hs_pos) (hv_mem ht_pos))
          have hvec : (s * t) • (v s - v t) = (t - s) • (p - w s) - s • (w s - w t) := by
            simp only [v, smul_sub, smul_smul, show s * t * (1 / s) = t by field_simp [hs_pos.ne'],
              show s * t * (1 / t) = s by field_simp [ht_pos.ne'], sub_smul]; abel
          rw [← real_inner_smul_right, hvec, inner_sub_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq] at hscaled
          have hcs : (t - s) * ⟪w s - w t, p - w s⟫_ℝ ≤ |s - t| * ‖w s - w t‖ * ‖p - w s‖ := by
            calc (t - s) * ⟪w s - w t, p - w s⟫_ℝ
                ≤ |t - s| * |⟪w s - w t, p - w s⟫_ℝ| := by rw [← abs_mul]; exact le_abs_self _
              _ ≤ |s - t| * (‖w s - w t‖ * ‖p - w s‖) := by
                  rw [abs_sub_comm]
                  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
              _ = |s - t| * ‖w s - w t‖ * ‖p - w s‖ := by ring
          have hprod : ‖w s - w t‖ * ‖w s - w t‖ ≤ (‖y‖ * |s - t|) * ‖w s - w t‖ := by
            refine le_of_mul_le_mul_left ?_ hs_pos
            have := mul_le_mul_of_nonneg_left (hw_sub hs_pos)
              (mul_nonneg (abs_nonneg (s - t)) (norm_nonneg (w s - w t)))
            nlinarith [sq (‖w s - w t‖)]
          by_cases h0 : ‖w s - w t‖ = 0
          · rw [h0]; positivity
          · exact le_of_mul_le_mul_right hprod (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
        · simp only [w, lt_irrefl, ↓reduceIte, sub_zero, abs_of_nonneg hs_pos.le]
          rw [norm_sub_rev]; simpa [w, hs_pos, mul_comm] using hw_sub hs_pos
      · rcases lt_or_eq_of_le ht with ht_pos | rfl
        · simp only [w, lt_irrefl, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg ht_pos.le]
          simpa [w, ht_pos, mul_comm] using hw_sub ht_pos
        · simp
    have hw_cont : ContinuousOn w (Set.Ici 0) :=
      Metric.continuousOn_iff.mpr fun s hs ε hε ↦ ⟨ε / (‖y‖ + 1), div_pos hε (by positivity),
        fun t ht hdist ↦ by
          rw [dist_eq_norm] at hdist ⊢
          calc ‖w t - w s‖ ≤ ‖y‖ * |t - s| := hw_lip t ht s hs
            _ ≤ (‖y‖ + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (‖y‖ + 1) * (ε / (‖y‖ + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
            _ = ε := by field_simp [show ‖y‖ + 1 ≠ 0 by positivity]⟩
    obtain ⟨zStar, hzStar⟩ := hΛ; let sn : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have hsn_pos : ∀ k : ℕ, 0 < sn k := fun k ↦ by positivity
    have hfirm (k : ℕ) : ‖w (sn k) - zStar‖ ^ 2 + ‖p - w (sn k)‖ ^ 2 ≤ ‖p - zStar‖ ^ 2 := by
      simpa [w, hsn_pos k, metricNorm_sq idM, real_inner_self_eq_norm_sq] using
        hT.precondResolvent_firm_nonexpansive_zero idM (hsn_pos k) hzStar (z := p)
    have hmem_ball (k : ℕ) : w (sn k) ∈ Metric.closedBall zStar ‖p - zStar‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      nlinarith [hfirm k, sq_nonneg ‖p - w (sn k)‖, norm_nonneg (w (sn k) - zStar),
        norm_nonneg (p - zStar)]
    obtain ⟨uBar, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall zStar ‖p - zStar‖).tendsto_subseq hmem_ball
    have hv_zero : Tendsto (fun k ↦ v (sn (φ k))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
        (g := fun k ↦ ‖p - zStar‖ / ((φ k : ℝ) + 1)) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
      · rw [show v (sn (φ k)) = (1 / sn (φ k)) • (p - w (sn (φ k))) from rfl,
          norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hsn_pos _).le), one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (hsn_pos _).le
        nlinarith [hfirm (φ k), sq_nonneg ‖w (sn (φ k)) - zStar‖,
          norm_nonneg (p - w (sn (φ k))), norm_nonneg (p - zStar)]
      · have hsn_top : Tendsto (fun k ↦ ((φ k : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsn_top).const_mul ‖p - zStar‖
    have huBar_mem : uBar ∈ zeroSet T := hT.mem_of_monotone fun x q hq ↦
      ge_of_tendsto ((hφ_tend.sub tendsto_const_nhds).inner (hv_zero.sub tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ hT.isSetMonotone (hv_mem (hsn_pos (φ k))) hq)
    have hinf_zero : Tendsto (fun k ↦ Metric.infDist (w (sn (φ k))) (zeroSet T)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
        (fun k ↦ (Metric.infDist_le_dist_of_mem huBar_mem).trans_eq (dist_eq_norm _ _))
        (tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend)
    obtain ⟨k₁, hk₁⟩ := (hinf_zero.eventually (gt_mem_nhds hr_pos)).exists
    obtain ⟨s, hs_mem, hfs⟩ := intermediate_value_Icc' (hsn_pos (φ k₁)).le
      ((Metric.continuous_infDist_pt (zeroSet T)).comp_continuousOn (hw_cont.mono fun _ h ↦ h.1))
      ⟨hk₁.le, by simpa [w] using hle.le⟩
    have hs_pos : 0 < s := by
      rcases lt_or_eq_of_le hs_mem.1 with h | rfl
      · exact h
      · simp only [Function.comp_apply, w, lt_irrefl, ↓reduceIte] at hfs; linarith
    have hr_le : r ≤ κ * ‖y‖ :=
      hfs.symm.trans_le ((hsubreg (w s) hfs.le (v s) (hv_mem hs_pos)).trans
        (mul_le_mul_of_nonneg_left (hv_norm hs_pos) hκ.le))
    have hsqrt_ge : 1 ≤ Real.sqrt lMax := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlMax
    calc metricInfDist M p (zeroSet T) ≤ r := hp
      _ ≤ 1 * (κ * ‖y‖) := by linarith
      _ ≤ Real.sqrt lMax * (κ * ‖y‖) :=
          mul_le_mul_of_nonneg_right hsqrt_ge (mul_nonneg hκ.le (norm_nonneg y))

/-- Linear and asymptotically superlinear contraction of `pPPA` on a finite-dimensional real
Hilbert space under Euclidean metric subregularity on the exact ball
$\{w \mid \mathrm{dist}(w, \Lambda) \le \sum_{j=0}^\infty \varepsilon_j +
\mathrm{dist}_M(z^0, \Lambda)\}$ whenever $l_{\max} \ge 1$. -/
theorem pppa_linear_contraction_of_euc_subregular_ball [FiniteDimensional ℝ H]
    (hM : IsMetricOperator M lMin lMax) (hT : IsMaximalMonotone T)
    (hΛ : (zeroSet T).Nonempty) {κ : ℝ} (hσ : ∀ k, 0 < σ k) (hκ : 0 < κ) (hlMax : 1 ≤ lMax)
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hA : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤ ε k)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_lt : ∀ k, δ k < 1)
    (hB : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤
      δ k * metricNorm M (z (k + 1) - z k))
    (hsubreg : ∀ w : H,
      Metric.infDist w (zeroSet T) ≤ (∑' j, ε j) + metricInfDist M (z 0) (zeroSet T) →
      ∀ y ∈ T w, Metric.infDist w (zeroSet T) ≤ κ * ‖y‖) (k : ℕ) :
    metricInfDist M (z (k + 1)) (zeroSet T) ≤
      pPPAContractionRate κ lMax (σ k) (δ k) * metricInfDist M (z k) (zeroSet T) :=
  pppa_linear_contraction_aux hM hT hΛ hσ hκ hδ_nn hδ_lt hB fun _ hy ↦
    metricInfDist_le_sqrt_upper_mul_of_euc_subregular hM hT hΛ hκ hlMax hsubreg
      ((hT.metricInfDist_precondResolvent_le hM hΛ (hσ k) (z k)).trans
        (pppa_metricInfDist_le hM hT hΛ hσ hε_nn hε_sum hA k)) hy

/-- Corollary under global metric subregularity on $H$. -/
theorem pppa_linear_contraction_of_global_subregular (hM : IsMetricOperator M lMin lMax)
    (hT : IsMaximalMonotone T) (hΛ : (zeroSet T).Nonempty) {κ : ℝ}
    (hσ : ∀ k, 0 < σ k) (hκ : 0 < κ) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_lt : ∀ k, δ k < 1)
    (hB : ∀ k, metricNorm M (z (k + 1) - precondResolvent M T (σ k) (z k)) ≤
      δ k * metricNorm M (z (k + 1) - z k))
    (hsubreg : ∀ w : H, ∀ y ∈ T w, Metric.infDist w (zeroSet T) ≤ κ * ‖y‖) (k : ℕ) :
    metricInfDist M (z (k + 1)) (zeroSet T) ≤
      pPPAContractionRate κ lMax (σ k) (δ k) * metricInfDist M (z k) (zeroSet T) :=
  pppa_linear_contraction hM hT hΛ hσ hκ hδ_nn hδ_lt hB le_rfl (fun w _ ↦ hsubreg w)
end LinearConvergence
end PreconditionedPPA

/-! ### Convex Composite Proximal ALM Saddle-Operator Bridge -/

section CompositeProxALM
/-- The primal-dual Hilbert product space $(X_1 \times X_2) \times (W \times X_2)$ with the $L^2$
inner product. -/
abbrev CompositeState (X₁ X₂ W : Type*) := WithLp 2 (WithLp 2 (X₁ × X₂) × WithLp 2 (W × X₂))

section CompositeDefs
variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Block-diagonal metric operator $\mathrm{Diag}(H_1, H_2, I_W, I_{X_2})$ on `CompositeState`. -/
@[expose] noncomputable def compositeMetricOp (H₁ : X₁ →L[ℝ] X₁) (H₂ : X₂ →L[ℝ] X₂) :
    CompositeState X₁ X₂ W →L[ℝ] CompositeState X₁ X₂ W :=
  prodMetricOp (prodMetricOp H₁ H₂)
    (prodMetricOp (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.id ℝ X₂))
@[simp] theorem compositeMetricOp_apply (H₁ : X₁ →L[ℝ] X₁) (H₂ : X₂ →L[ℝ] X₂)
    (z : CompositeState X₁ X₂ W) : compositeMetricOp H₁ H₂ z =
      WithLp.toLp 2 (WithLp.toLp 2 (H₁ z.ofLp.1.ofLp.1, H₂ z.ofLp.1.ofLp.2),
        WithLp.toLp 2 (z.ofLp.2.ofLp.1, z.ofLp.2.ofLp.2)) := rfl

theorem isMetricOperator_compositeMetricOp {H₁ : X₁ →L[ℝ] X₁} {H₂ : X₂ →L[ℝ] X₂}
    {l₁ u₁ l₂ u₂ : ℝ} (hH₁ : IsMetricOperator H₁ l₁ u₁) (hH₂ : IsMetricOperator H₂ l₂ u₂) :
    IsMetricOperator (compositeMetricOp (W := W) H₁ H₂)
      (min (min l₁ l₂) 1) (max (max u₁ u₂) 1) := by
  simpa only [compositeMetricOp, min_self, max_self] using
    (hH₁.prod hH₂).prod (isMetricOperator_id.prod isMetricOperator_id)

/-- Primal objective $f(x_1) + p(x_2) + q(A x_1 + B x_2)$ of the convex composite problem. -/
@[expose] noncomputable def compositePrimalObj (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (x : WithLp 2 (X₁ × X₂)) : EReal :=
  (f x.ofLp.1 : EReal) + p x.ofLp.2 + q (A x.ofLp.1 + B x.ofLp.2)
theorem compositePrimalObj_def (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal) (A : X₁ →L[ℝ] W)
    (B : X₂ →L[ℝ] W) (x : WithLp 2 (X₁ × X₂)) : compositePrimalObj f p q A B x =
      (f x.ofLp.1 : EReal) + p x.ofLp.2 + q (A x.ofLp.1 + B x.ofLp.2) := rfl

/-- The augmented Lagrangian $\mathcal{L}_\sigma(x; y)$ at penalty parameter $\sigma > 0$. -/
@[expose] noncomputable def compositeAugLag (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (σ : ℝ)
    (x : WithLp 2 (X₁ × X₂)) (y : WithLp 2 (W × X₂)) : ℝ :=
  f x.ofLp.1 + (TauCeti.moreauYosida p (Real.toNNReal σ⁻¹) (x.ofLp.2 - σ⁻¹ • y.ofLp.2)).toReal +
    (TauCeti.moreauYosida q (Real.toNNReal σ⁻¹)
      (A x.ofLp.1 + B x.ofLp.2 - σ⁻¹ • y.ofLp.1)).toReal -
    (1 / (2 * σ)) * ‖y.ofLp.1‖ ^ 2 - (1 / (2 * σ)) * ‖y.ofLp.2‖ ^ 2
theorem compositeAugLag_def (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal) (A : X₁ →L[ℝ] W)
    (B : X₂ →L[ℝ] W) (σ : ℝ) (x : WithLp 2 (X₁ × X₂)) (y : WithLp 2 (W × X₂)) :
    compositeAugLag f p q A B σ x y = f x.ofLp.1 +
      (TauCeti.moreauYosida p (Real.toNNReal σ⁻¹) (x.ofLp.2 - σ⁻¹ • y.ofLp.2)).toReal +
      (TauCeti.moreauYosida q (Real.toNNReal σ⁻¹)
        (A x.ofLp.1 + B x.ofLp.2 - σ⁻¹ • y.ofLp.1)).toReal -
      (1 / (2 * σ)) * ‖y.ofLp.1‖ ^ 2 - (1 / (2 * σ)) * ‖y.ofLp.2‖ ^ 2 := rfl

/-- The proximal ALM subproblem objective
$\Phi(x) = \mathcal{L}_\sigma(x; y^k) + \frac{1}{2\sigma}\|x_1 - x_1^k\|_{H_1}^2
+ \frac{1}{2\sigma}\|x_2 - x_2^k\|_{H_2}^2$. -/
@[expose] noncomputable def proxALMSubproblem (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (H₁ : X₁ →L[ℝ] X₁) (H₂ : X₂ →L[ℝ] X₂)
    (σ : ℝ) (zk : CompositeState X₁ X₂ W) (x : WithLp 2 (X₁ × X₂)) : ℝ :=
  compositeAugLag f p q A B σ x zk.ofLp.2 +
    (1 / (2 * σ)) * ⟪x.ofLp.1 - zk.ofLp.1.ofLp.1, H₁ (x.ofLp.1 - zk.ofLp.1.ofLp.1)⟫_ℝ +
    (1 / (2 * σ)) * ⟪x.ofLp.2 - zk.ofLp.1.ofLp.2, H₂ (x.ofLp.2 - zk.ofLp.1.ofLp.2)⟫_ℝ
theorem proxALMSubproblem_def (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal) (A : X₁ →L[ℝ] W)
    (B : X₂ →L[ℝ] W) (H₁ : X₁ →L[ℝ] X₁) (H₂ : X₂ →L[ℝ] X₂) (σ : ℝ) (zk : CompositeState X₁ X₂ W)
    (x : WithLp 2 (X₁ × X₂)) : proxALMSubproblem f p q A B H₁ H₂ σ zk x =
      compositeAugLag f p q A B σ x zk.ofLp.2 +
      (1 / (2 * σ)) * ⟪x.ofLp.1 - zk.ofLp.1.ofLp.1, H₁ (x.ofLp.1 - zk.ofLp.1.ofLp.1)⟫_ℝ +
      (1 / (2 * σ)) * ⟪x.ofLp.2 - zk.ofLp.1.ofLp.2, H₂ (x.ofLp.2 - zk.ofLp.1.ofLp.2)⟫_ℝ := rfl

/-- Step 2 proximal dual update $(u^{k+1}, v^{k+1})$ of `proxALM`. -/
@[expose] noncomputable def proxALMDualUpdate (p : X₂ → EReal) (q : W → EReal) (A : X₁ →L[ℝ] W)
    (B : X₂ →L[ℝ] W) (σ : ℝ) (zk : CompositeState X₁ X₂ W) (xNext : WithLp 2 (X₁ × X₂)) :
    WithLp 2 (W × X₂) :=
  let yq := A xNext.ofLp.1 + B xNext.ofLp.2 - σ⁻¹ • zk.ofLp.2.ofLp.1
  let yp := xNext.ofLp.2 - σ⁻¹ • zk.ofLp.2.ofLp.2
  WithLp.toLp 2 (-σ • (yq - VariationalAnalysis.proximalOp q (Real.toNNReal σ⁻¹) yq),
    -σ • (yp - VariationalAnalysis.proximalOp p (Real.toNNReal σ⁻¹) yp))
theorem proxALMDualUpdate_def (p : X₂ → EReal) (q : W → EReal) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W)
    (σ : ℝ) (zk : CompositeState X₁ X₂ W) (xNext : WithLp 2 (X₁ × X₂)) :
    proxALMDualUpdate p q A B σ zk xNext =
      let yq := A xNext.ofLp.1 + B xNext.ofLp.2 - σ⁻¹ • zk.ofLp.2.ofLp.1
      let yp := xNext.ofLp.2 - σ⁻¹ • zk.ofLp.2.ofLp.2
      WithLp.toLp 2 (-σ • (yq - VariationalAnalysis.proximalOp q (Real.toNNReal σ⁻¹) yq),
        -σ • (yp - VariationalAnalysis.proximalOp p (Real.toNNReal σ⁻¹) yp)) := rfl
end CompositeDefs

section CompositeHilbert
variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {f : X₁ → ℝ} {grad_f : X₁ → X₁} {p : X₂ → EReal} {q : W → EReal}
  {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {H₁ : X₁ →L[ℝ] X₁} {H₂ : X₂ →L[ℝ] X₂}

/-- Dual minimization objective $f^\star(A^* u) + p^\star(-v) + q^\star(-u)$ (whose negation is
maximized over $B^* u + v = 0$). -/
@[expose] noncomputable def compositeDualObj (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal)
    (A : X₁ →L[ℝ] W) (y : WithLp 2 (W × X₂)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ X₁) (fun x ↦ (f x : EReal)) (A.adjoint y.ofLp.1) +
    TauCeti.fenchelConjugate (innerₗ X₂) p (-y.ofLp.2) +
    TauCeti.fenchelConjugate (innerₗ W) q (-y.ofLp.1)
omit [CompleteSpace X₂] in
theorem compositeDualObj_def (f : X₁ → ℝ) (p : X₂ → EReal) (q : W → EReal)
    (A : X₁ →L[ℝ] W) (y : WithLp 2 (W × X₂)) : compositeDualObj f p q A y =
      TauCeti.fenchelConjugate (innerₗ X₁) (fun x ↦ (f x : EReal)) (A.adjoint y.ofLp.1) +
        TauCeti.fenchelConjugate (innerₗ X₂) p (-y.ofLp.2) +
        TauCeti.fenchelConjugate (innerₗ W) q (-y.ofLp.1) := rfl

/-- The saddle KKT monotone operator $\mathcal{T}_l$ for the convex composite problem. -/
@[expose] def compositeKKTOp (grad_f : X₁ → X₁) (p : X₂ → EReal) (q : W → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W)
    (z : CompositeState X₁ X₂ W) : Set (CompositeState X₁ X₂ W) :=
  {z' | z'.ofLp.1.ofLp.1 = grad_f z.ofLp.1.ofLp.1 - A.adjoint z.ofLp.2.ofLp.1 ∧
    z'.ofLp.1.ofLp.2 = -(B.adjoint z.ofLp.2.ofLp.1 + z.ofLp.2.ofLp.2) ∧
    -z.ofLp.2.ofLp.1 ∈ TauCeti.subdifferential (innerₗ W) q
      (A z.ofLp.1.ofLp.1 + B z.ofLp.1.ofLp.2 - z'.ofLp.2.ofLp.1) ∧
    -z.ofLp.2.ofLp.2 ∈ TauCeti.subdifferential (innerₗ X₂) p (z.ofLp.1.ofLp.2 - z'.ofLp.2.ofLp.2)}
@[simp, grind =] theorem mem_compositeKKTOp_iff {z z' : CompositeState X₁ X₂ W} :
    z' ∈ compositeKKTOp grad_f p q A B z ↔
      z'.ofLp.1.ofLp.1 = grad_f z.ofLp.1.ofLp.1 - A.adjoint z.ofLp.2.ofLp.1 ∧
      z'.ofLp.1.ofLp.2 = -(B.adjoint z.ofLp.2.ofLp.1 + z.ofLp.2.ofLp.2) ∧
      -z.ofLp.2.ofLp.1 ∈ TauCeti.subdifferential (innerₗ W) q
        (A z.ofLp.1.ofLp.1 + B z.ofLp.1.ofLp.2 - z'.ofLp.2.ofLp.1) ∧
      -z.ofLp.2.ofLp.2 ∈ TauCeti.subdifferential (innerₗ X₂) p
        (z.ofLp.1.ofLp.2 - z'.ofLp.2.ofLp.2) := Iff.rfl

/-- Characterization of `zeroSet (compositeKKTOp grad_f p q A B)` as the exact KKT system. -/
theorem mem_zeroSet_compositeKKTOp_iff {z : CompositeState X₁ X₂ W} :
    z ∈ zeroSet (compositeKKTOp grad_f p q A B) ↔
      grad_f z.ofLp.1.ofLp.1 - A.adjoint z.ofLp.2.ofLp.1 = 0 ∧
      B.adjoint z.ofLp.2.ofLp.1 + z.ofLp.2.ofLp.2 = 0 ∧
      -z.ofLp.2.ofLp.1 ∈ TauCeti.subdifferential (innerₗ W) q
        (A z.ofLp.1.ofLp.1 + B z.ofLp.1.ofLp.2) ∧
      -z.ofLp.2.ofLp.2 ∈ TauCeti.subdifferential (innerₗ X₂) p z.ofLp.1.ofLp.2 := by
  simp only [mem_zeroSet_iff, mem_compositeKKTOp_iff, WithLp.ofLp_zero, Prod.fst_zero,
    Prod.snd_zero, sub_zero, eq_comm (a := (0 : X₁)), eq_comm (a := (0 : X₂)), neg_eq_zero]

private def prodSetOp {E₁ E₂ : Type*} (A₁ : E₁ → Set E₁) (A₂ : E₂ → Set E₂)
    (x : WithLp 2 (E₁ × E₂)) : Set (WithLp 2 (E₁ × E₂)) :=
  {u | u.ofLp.1 ∈ A₁ x.ofLp.1 ∧ u.ofLp.2 ∈ A₂ x.ofLp.2}

private lemma isMaximalMonotone_prodSetOp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {A₁ : E₁ → Set E₁} {A₂ : E₂ → Set E₂} (h₁ : IsMaximalMonotone A₁) (h₂ : IsMaximalMonotone A₂) :
    IsMaximalMonotone (prodSetOp A₁ A₂) := by
  rw [isMaximalMonotone_iff_surjective_id_add]; refine ⟨fun x y u v hu hv ↦ ?_, fun y ↦ ?_⟩
  · simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    exact add_nonneg (h₁.isSetMonotone hu.1 hv.1) (h₂.isSetMonotone hu.2 hv.2)
  · obtain ⟨x₁, hx₁⟩ := h₁.surjective_id_add y.ofLp.1
    obtain ⟨x₂, hx₂⟩ := h₂.surjective_id_add y.ofLp.2; exact ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩

private lemma isMaximalMonotone_negConj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {M : E → Set E} (hM : IsMaximalMonotone M) :
    IsMaximalMonotone (fun u : E ↦ {w | -u ∈ M (-w)}) := by
  rw [isMaximalMonotone_iff_surjective_id_add]; refine ⟨fun u₁ u₂ w₁ w₂ h₁ h₂ ↦ ?_, fun y ↦ ?_⟩
  · have h := hM.isSetMonotone h₁ h₂
    rw [show -w₁ - -w₂ = -(w₁ - w₂) by abel, show -u₁ - -u₂ = -(u₁ - u₂) by abel,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_comm] at h; exact h
  · obtain ⟨x, hx⟩ := hM.surjective_id_add (-y)
    exact ⟨y + x, show -(y + x) ∈ M (-(y - (y + x))) by
      rwa [show -(y - (y + x)) = x by abel, show -(y + x) = -y - x by abel]⟩

/-- Maximal monotonicity of `compositeKKTOp`: a block-diagonal maximally monotone operator plus a
skew-symmetric continuous linear coupling. -/
theorem isMaximalMonotone_compositeKKTOp (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W)
    (hf_mono : IsMonotoneOperator grad_f) (hf_cont : Continuous grad_f)
    (hp : VariationalAnalysis.IsProperPotential p)
    (hp_conv : Convex ℝ {r : X₂ × ℝ | p r.1 ≤ r.2}) (hp_lsc : LowerSemicontinuous p)
    (hq : VariationalAnalysis.IsProperPotential q)
    (hq_conv : Convex ℝ {r : W × ℝ | q r.1 ≤ r.2}) (hq_lsc : LowerSemicontinuous q) :
    IsMaximalMonotone (compositeKKTOp grad_f p q A B) := by
  let D := prodSetOp (prodSetOp (ofFun grad_f) (ofFun (0 : X₂ → X₂)))
    (prodSetOp (fun u : W ↦ {s | -u ∈ TauCeti.subdifferential (innerₗ W) q (-s)})
               (fun v : X₂ ↦ {t | -v ∈ TauCeti.subdifferential (innerₗ X₂) p (-t)}))
  have hD : IsMaximalMonotone D := isMaximalMonotone_prodSetOp
    (isMaximalMonotone_prodSetOp (isMaximalMonotone_ofFun_of_continuous hf_mono hf_cont)
      isMaximalMonotone_zero)
    (isMaximalMonotone_prodSetOp
      (isMaximalMonotone_negConj (isMaximalMonotone_subdifferential hq hq_conv hq_lsc))
      (isMaximalMonotone_negConj (isMaximalMonotone_subdifferential hp hp_conv hp_lsc)))
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X₁ × X₂)) (WithLp 2 (W × X₂))
  let e₁ := WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ W X₂
  let p₁ : CompositeState X₁ X₂ W →L[ℝ] WithLp 2 (X₁ × X₂) :=
    (ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap
  let p₂ : CompositeState X₁ X₂ W →L[ℝ] WithLp 2 (W × X₂) :=
    (ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
  let S : CompositeState X₁ X₂ W →L[ℝ] CompositeState X₁ X₂ W :=
    { toFun := fun z ↦ WithLp.toLp 2
        (WithLp.toLp 2 (-A.adjoint z.ofLp.2.ofLp.1, -(B.adjoint z.ofLp.2.ofLp.1 + z.ofLp.2.ofLp.2)),
         WithLp.toLp 2 (A z.ofLp.1.ofLp.1 + B z.ofLp.1.ofLp.2, z.ofLp.1.ofLp.2))
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;>
          (apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_add] <;> abel)
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;>
          (apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_smul])
      cont := by
        have hc1 := continuous_fst.comp (e₁.continuous.comp p₁.continuous)
        have hc2 := continuous_snd.comp (e₁.continuous.comp p₁.continuous)
        have hc3 := continuous_fst.comp (e₂.continuous.comp p₂.continuous)
        have hc4 := continuous_snd.comp (e₂.continuous.comp p₂.continuous)
        exact e.symm.continuous.comp <|
          (e₁.symm.continuous.comp <| (A.adjoint.continuous.comp hc3).neg.prodMk
            ((B.adjoint.continuous.comp hc3).add hc4).neg).prodMk
          (e₂.symm.continuous.comp <|
            ((A.continuous.comp hc1).add (B.continuous.comp hc2)).prodMk hc2) }
  have hS_apply (z : CompositeState X₁ X₂ W) : S z = WithLp.toLp 2
      (WithLp.toLp 2 (-A.adjoint z.ofLp.2.ofLp.1, -(B.adjoint z.ofLp.2.ofLp.1 + z.ofLp.2.ofLp.2)),
       WithLp.toLp 2 (A z.ofLp.1.ofLp.1 + B z.ofLp.1.ofLp.2, z.ofLp.1.ofLp.2)) := rfl
  have hS : ∀ z : CompositeState X₁ X₂ W, 0 ≤ ⟪z, S z⟫_ℝ := fun z ↦ by
    have h0 : ⟪z, S z⟫_ℝ = 0 := by
      simp only [hS_apply, WithLp.prod_inner_apply, inner_neg_right, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right]
      linarith [real_inner_comm (A z.ofLp.1.ofLp.1) z.ofLp.2.ofLp.1,
        real_inner_comm (B z.ofLp.1.ofLp.2) z.ofLp.2.ofLp.1,
        real_inner_comm z.ofLp.1.ofLp.2 z.ofLp.2.ofLp.2]
    linarith
  have heq : compositeKKTOp grad_f p q A B = opAdd D (ofFun S) := by
    funext z; ext z'; simp only [mem_compositeKKTOp_iff, mem_opAdd_iff, mem_ofFun_iff]; constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨z' - S z, ⟨⟨?_, ?_⟩, ?_, ?_⟩, S z, rfl, sub_add_cancel z' (S z)⟩
      · simp only [mem_ofFun_iff, WithLp.ofLp_sub, Prod.fst_sub, hS_apply, h1]; abel
      · simp only [mem_ofFun_iff, Pi.zero_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
          hS_apply, h2]; abel
      · change -z.ofLp.2.ofLp.1 ∈ TauCeti.subdifferential (innerₗ W) q (-(z' - S z).ofLp.2.ofLp.1)
        exact (show -(z' - S z).ofLp.2.ofLp.1 = A z.ofLp.1.ofLp.1 + B z.ofLp.1.ofLp.2 -
          z'.ofLp.2.ofLp.1 by simp [hS_apply]) ▸ h3
      · change -z.ofLp.2.ofLp.2 ∈ TauCeti.subdifferential (innerₗ X₂) p (-(z' - S z).ofLp.2.ofLp.2)
        exact (show -(z' - S z).ofLp.2.ofLp.2 = z.ofLp.1.ofLp.2 - z'.ofLp.2.ofLp.2 by
          simp [hS_apply]) ▸ h4
    · rintro ⟨w, ⟨⟨hw1, hw2⟩, hw3, hw4⟩, _, rfl, rfl⟩
      simp only [mem_ofFun_iff, Pi.zero_apply] at hw1 hw2; refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [WithLp.ofLp_add, Prod.fst_add, hS_apply, hw1]; abel
      · simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, hS_apply, hw2, zero_add]
      · exact (show A z.ofLp.1.ofLp.1 + B z.ofLp.1.ofLp.2 - (w + S z).ofLp.2.ofLp.1 =
          -w.ofLp.2.ofLp.1 by simp [hS_apply]) ▸ hw3
      · exact (show z.ofLp.1.ofLp.2 - (w + S z).ofLp.2.ofLp.2 = -w.ofLp.2.ofLp.2 by
          simp [hS_apply]) ▸ hw4
  rw [heq]; exact hD.add_continuousLinearMap hS

private lemma ereal_add_three_cancel {a b c : EReal} {r₁ r₂ r₃ : ℝ}
    (ha₁ : a ≠ ⊤) (ha₂ : a ≠ ⊥) (hb₁ : b ≠ ⊤) (hb₂ : b ≠ ⊥) (hc₁ : c ≠ ⊤) (hc₂ : c ≠ ⊥)
    (h0 : r₁ + r₂ + r₃ = 0) : (a + r₁) + (b + r₂) + (c + r₃) = a + b + c := by
  rw [← EReal.coe_toReal ha₁ ha₂, ← EReal.coe_toReal hb₁ hb₂, ← EReal.coe_toReal hc₁ hc₂]
  simp only [← EReal.coe_add]; congr 1; linarith

/-- Every KKT point $z^* = (x^*, y^*) \in \mathrm{zer}(\mathcal{T}_l)$ yields a global minimizer
$x^*$ of `compositePrimalObj f p q A B`. -/
theorem isMinOn_compositePrimalObj_of_mem_zeroSet
    (hf_sub : ∀ x₁ x₁', f x₁ + ⟪grad_f x₁, x₁' - x₁⟫_ℝ ≤ f x₁')
    {zStar : CompositeState X₁ X₂ W} (hzStar : zStar ∈ zeroSet (compositeKKTOp grad_f p q A B)) :
    IsMinOn (compositePrimalObj f p q A B) Set.univ zStar.ofLp.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_zeroSet_compositeKKTOp_iff.mp hzStar
  rw [isMinOn_univ_iff]; intro x
  set x₁s := zStar.ofLp.1.ofLp.1; set x₂s := zStar.ofLp.1.ofLp.2
  set us := zStar.ofLp.2.ofLp.1; set x₁ := x.ofLp.1; set x₂ := x.ofLp.2
  have hf_ineq : (f x₁s : EReal) + ((⟪us, A (x₁ - x₁s)⟫_ℝ : ℝ) : EReal) ≤ (f x₁ : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa [sub_eq_zero.mp h1, ContinuousLinearMap.adjoint_inner_left] using hf_sub x₁s x₁
  have hp_ineq : p x₂s + ((⟪x₂ - x₂s, B.adjoint us⟫_ℝ : ℝ) : EReal) ≤ p x₂ := by
    simpa only [innerₗ_apply_apply, (eq_neg_of_add_eq_zero_left h2).symm] using
      TauCeti.add_le_of_mem_subdifferential (innerₗ X₂) h4 x₂
  have hq_ineq : q (A x₁s + B x₂s) +
      ((⟪(A x₁ + B x₂) - (A x₁s + B x₂s), -us⟫_ℝ : ℝ) : EReal) ≤ q (A x₁ + B x₂) := by
    simpa only [innerₗ_apply_apply] using
      TauCeti.add_le_of_mem_subdifferential (innerₗ W) h3 (A x₁ + B x₂)
  have hcancel : ⟪us, A (x₁ - x₁s)⟫_ℝ + ⟪x₂ - x₂s, B.adjoint us⟫_ℝ +
      ⟪(A x₁ + B x₂) - (A x₁s + B x₂s), -us⟫_ℝ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, map_sub, inner_neg_right,
      show (A x₁ + B x₂) - (A x₁s + B x₂s) = (A x₁ - A x₁s) + (B x₂ - B x₂s) by abel,
      inner_add_left, map_sub, real_inner_comm us (A x₁ - A x₁s)]; ring
  rw [compositePrimalObj_def, compositePrimalObj_def]
  exact (ereal_add_three_cancel (EReal.coe_ne_top (f x₁s)) (EReal.coe_ne_bot (f x₁s))
    (TauCeti.ne_top_of_mem_subdifferential _ h4) (TauCeti.ne_bot_of_mem_subdifferential _ h4)
    (TauCeti.ne_top_of_mem_subdifferential _ h3) (TauCeti.ne_bot_of_mem_subdifferential _ h3)
    hcancel) ▸ add_le_add (add_le_add hf_ineq hp_ineq) hq_ineq

/-- Every KKT point $z^* = (x^*, y^*) \in \mathrm{zer}(\mathcal{T}_l)$ yields a global minimizer
$y^*$ of `compositeDualObj f p q A` over $\{y \mid B^* u + v = 0\}$. -/
theorem isMinOn_compositeDualObj_of_mem_zeroSet
    (hf_sub : ∀ x₁ x₁', f x₁ + ⟪grad_f x₁, x₁' - x₁⟫_ℝ ≤ f x₁')
    {zStar : CompositeState X₁ X₂ W} (hzStar : zStar ∈ zeroSet (compositeKKTOp grad_f p q A B)) :
    IsMinOn (compositeDualObj f p q A)
      {y : WithLp 2 (W × X₂) | B.adjoint y.ofLp.1 + y.ofLp.2 = 0} zStar.ofLp.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_zeroSet_compositeKKTOp_iff.mp hzStar
  set x₁s := zStar.ofLp.1.ofLp.1; set x₂s := zStar.ofLp.1.ofLp.2
  set us := zStar.ofLp.2.ofLp.1; set vs := zStar.ofLp.2.ofLp.2
  have hf_mem : A.adjoint us ∈ TauCeti.subdifferential (innerₗ X₁) (fun x ↦ (f x : EReal)) x₁s := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro x₁'
    rw [innerₗ_apply_apply, real_inner_comm, ← sub_eq_zero.mp h1]; exact hf_sub x₁s x₁'
  have hfs := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ X₁) hf_mem
  have hps := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ X₂) h4
  have hqs := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ W) h3
  rw [flip_innerₗ] at hfs hps hqs; intro y hy; set u := y.ofLp.1; set v := y.ofLp.2
  have hf_ineq := TauCeti.add_le_of_mem_subdifferential (innerₗ X₁) hfs (A.adjoint u)
  have hp_ineq := TauCeti.add_le_of_mem_subdifferential (innerₗ X₂) hps (-v)
  have hq_ineq := TauCeti.add_le_of_mem_subdifferential (innerₗ W) hqs (-u)
  simp only [innerₗ_apply_apply] at hf_ineq hp_ineq hq_ineq
  have hcancel : ⟪A.adjoint u - A.adjoint us, x₁s⟫_ℝ + ⟪-v - -vs, x₂s⟫_ℝ +
      ⟪-u - -us, A x₁s + B x₂s⟫_ℝ = 0 := by
    rw [(eq_neg_of_add_eq_zero_left hy).symm, (eq_neg_of_add_eq_zero_left h2).symm, ← map_sub,
      ← map_sub, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      show -u - -us = -(u - us) by abel, inner_neg_left, inner_add_right]; ring
  change compositeDualObj f p q A zStar.ofLp.2 ≤ compositeDualObj f p q A y
  rw [compositeDualObj_def, compositeDualObj_def]
  exact (ereal_add_three_cancel
    (TauCeti.ne_top_of_mem_subdifferential _ hfs) (TauCeti.ne_bot_of_mem_subdifferential _ hfs)
    (TauCeti.ne_top_of_mem_subdifferential _ hps) (TauCeti.ne_bot_of_mem_subdifferential _ hps)
    (TauCeti.ne_top_of_mem_subdifferential _ hqs) (TauCeti.ne_bot_of_mem_subdifferential _ hqs)
    hcancel) ▸ add_le_add (add_le_add hf_ineq hp_ineq) hq_ineq

private lemma hasFDerivAt_half_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E →L[ℝ] E} (hM : M.toLinearMap.IsSymmetric) (c : ℝ) (x₀ x : E) :
    HasFDerivAt (fun z : E ↦ c * ⟪z - x₀, M (z - x₀)⟫_ℝ) ((2 * c) • innerSL ℝ (M (x - x₀))) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hMsub : HasFDerivAt (fun z : E ↦ M (z - x₀)) M x := by
    simpa [Function.comp_def] using M.hasFDerivAt.comp x hsub
  convert (hsub.inner ℝ hMsub).const_mul c using 1
  ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, fderivInnerCLM_apply, smul_eq_mul]
  have hsym : ⟪x - x₀, M h⟫_ℝ = ⟪M (x - x₀), h⟫_ℝ := (hM (x - x₀) h).symm
  rw [hsym, real_inner_comm h (M (x - x₀))]; ring

/-- Exact Fréchet gradient of `proxALMSubproblem` at $x_+ = (x_1^+, x_2^+)$ in terms of
`proxALMDualUpdate`. -/
theorem hasGradientAt_proxALMSubproblem (hH₁ : H₁.toLinearMap.IsSymmetric)
    (hH₂ : H₂.toLinearMap.IsSymmetric) (hp : VariationalAnalysis.IsProperPotential p)
    (hp_conv : Convex ℝ {r : X₂ × ℝ | p r.1 ≤ r.2}) (hp_lsc : LowerSemicontinuous p)
    (hq : VariationalAnalysis.IsProperPotential q)
    (hq_conv : Convex ℝ {r : W × ℝ | q r.1 ≤ r.2}) (hq_lsc : LowerSemicontinuous q)
    {σ : ℝ} (hσ : 0 < σ) (zk : CompositeState X₁ X₂ W) (xNext : WithLp 2 (X₁ × X₂))
    (hf_grad : HasGradientAt f (grad_f xNext.ofLp.1) xNext.ofLp.1) :
    let yNext := proxALMDualUpdate p q A B σ zk xNext
    HasGradientAt (proxALMSubproblem f p q A B H₁ H₂ σ zk)
      (WithLp.toLp 2
        (grad_f xNext.ofLp.1 - A.adjoint yNext.ofLp.1 +
            (1 / σ) • H₁ (xNext.ofLp.1 - zk.ofLp.1.ofLp.1),
          -(B.adjoint yNext.ofLp.1 + yNext.ofLp.2) +
            (1 / σ) • H₂ (xNext.ofLp.2 - zk.ofLp.1.ofLp.2)))
      xNext := by
  intro yNext
  have hτ_pos : (0 : ℝ≥0) < Real.toNNReal σ⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hσ)
  have hτ_coe : (Real.toNNReal σ⁻¹ : ℝ) = σ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hσ.le)
  let e₁ := WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂
  let p₁ : WithLp 2 (X₁ × X₂) →L[ℝ] X₁ :=
    (ContinuousLinearMap.fst ℝ X₁ X₂).comp e₁.toContinuousLinearMap
  let p₂ : WithLp 2 (X₁ × X₂) →L[ℝ] X₂ :=
    (ContinuousLinearMap.snd ℝ X₁ X₂).comp e₁.toContinuousLinearMap
  let linQ : WithLp 2 (X₁ × X₂) →L[ℝ] W := A.comp p₁ + B.comp p₂
  let yq := A xNext.ofLp.1 + B xNext.ofLp.2 - σ⁻¹ • zk.ofLp.2.ofLp.1
  let yp := xNext.ofLp.2 - σ⁻¹ • zk.ofLp.2.ofLp.2
  have hd_f := hf_grad.hasFDerivAt.comp xNext p₁.hasFDerivAt
  have hd_p := (VariationalAnalysis.hasGradientAt_toReal_moreauYosida hp hp_conv hp_lsc hτ_pos
    yp).hasFDerivAt.comp xNext (p₂.hasFDerivAt.sub_const _)
  have hd_q := (VariationalAnalysis.hasGradientAt_toReal_moreauYosida hq hq_conv hq_lsc hτ_pos
    yq).hasFDerivAt.comp xNext (linQ.hasFDerivAt.sub_const _)
  have hd_q1 := (hasFDerivAt_half_quad hH₁ (1 / (2 * σ)) zk.ofLp.1.ofLp.1 (p₁ xNext)).comp
    xNext p₁.hasFDerivAt
  have hd_q2 := (hasFDerivAt_half_quad hH₂ (1 / (2 * σ)) zk.ofLp.1.ofLp.2 (p₂ xNext)).comp
    xNext p₂.hasFDerivAt
  have htot' : HasFDerivAt (proxALMSubproblem f p q A B H₁ H₂ σ zk) _ xNext :=
    ((((((hd_f.add hd_p).add hd_q).sub_const ((1 / (2 * σ)) * ‖zk.ofLp.2.ofLp.1‖ ^ 2)).sub_const
      ((1 / (2 * σ)) * ‖zk.ofLp.2.ofLp.2‖ ^ 2)).add hd_q1).add hd_q2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hasGradientAt_iff_hasFDerivAt]; convert htot' using 1; ext h
  have hu_eq : (Real.toNNReal σ⁻¹ : ℝ)⁻¹ •
      (yq - VariationalAnalysis.proximalOp q (Real.toNNReal σ⁻¹) yq) = -yNext.ofLp.1 := by
    simp only [yNext, proxALMDualUpdate_def, WithLp.ofLp_toLp, hτ_coe, inv_inv, neg_smul, neg_neg,
      yq]
  have hv_eq : (Real.toNNReal σ⁻¹ : ℝ)⁻¹ •
      (yp - VariationalAnalysis.proximalOp p (Real.toNNReal σ⁻¹) yp) = -yNext.ofLp.2 := by
    simp only [yNext, proxALMDualUpdate_def, WithLp.ofLp_toLp, hτ_coe, inv_inv, neg_smul, neg_neg,
      yp]
  change ⟪grad_f xNext.ofLp.1 - A.adjoint yNext.ofLp.1 +
        (1 / σ) • H₁ (xNext.ofLp.1 - zk.ofLp.1.ofLp.1), h.ofLp.1⟫_ℝ +
      ⟪-(B.adjoint yNext.ofLp.1 + yNext.ofLp.2) +
        (1 / σ) • H₂ (xNext.ofLp.2 - zk.ofLp.1.ofLp.2), h.ofLp.2⟫_ℝ = _
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
  change _ = ⟪grad_f xNext.ofLp.1, h.ofLp.1⟫_ℝ +
      ⟪(Real.toNNReal σ⁻¹ : ℝ)⁻¹ • (yp - VariationalAnalysis.proximalOp p (Real.toNNReal σ⁻¹) yp),
        h.ofLp.2⟫_ℝ +
      ⟪(Real.toNNReal σ⁻¹ : ℝ)⁻¹ • (yq - VariationalAnalysis.proximalOp q (Real.toNNReal σ⁻¹) yq),
        A h.ofLp.1 + B h.ofLp.2⟫_ℝ +
      2 * (1 / (2 * σ)) * ⟪H₁ (xNext.ofLp.1 - zk.ofLp.1.ofLp.1), h.ofLp.1⟫_ℝ +
      2 * (1 / (2 * σ)) * ⟪H₂ (xNext.ofLp.2 - zk.ofLp.1.ofLp.2), h.ofLp.2⟫_ℝ
  rw [hu_eq, hv_eq, inner_add_left, inner_sub_left, inner_add_left, inner_neg_left, inner_add_left,
    inner_neg_left, inner_neg_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    show 2 * (1 / (2 * σ)) = 1 / σ by field_simp [hσ.ne']]; ring

private lemma proxALM_dual_subdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → EReal} (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {r : E × ℝ | g r.1 ≤ r.2}) (hg_lsc : LowerSemicontinuous g)
    {σ : ℝ} (hσ : 0 < σ) (a b : E) :
    let y := a - σ⁻¹ • b
    let u := -σ • (y - VariationalAnalysis.proximalOp g (Real.toNNReal σ⁻¹) y)
    (-u) ∈ TauCeti.subdifferential (innerₗ E) g (a - (0 - (1 / σ) • (u - b))) := by
  intro y u
  have hτ_pos : (0 : ℝ≥0) < Real.toNNReal σ⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hσ)
  have hτ_coe : (Real.toNNReal σ⁻¹ : ℝ) = σ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hσ.le)
  have hu : -u = (Real.toNNReal σ⁻¹ : ℝ)⁻¹ •
      (y - VariationalAnalysis.proximalOp g (Real.toNNReal σ⁻¹) y) := by
    simp only [u, hτ_coe, inv_inv, neg_smul, neg_neg]
  have harg : a - (0 - (1 / σ) • (u - b)) =
      VariationalAnalysis.proximalOp g (Real.toNNReal σ⁻¹) y := by
    rw [zero_sub, sub_neg_eq_add, one_div, smul_sub]
    dsimp only [u, y]; rw [neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; abel
  rw [hu, harg]
  exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hg hg_conv hg_lsc hτ_pos y

/-- **Proximal ALM to `pPPA` inclusion bridge**:
$(d, 0) - \sigma^{-1} \Sigma(z^{k+1} - z^k) \in \mathcal{T}_l(z^{k+1})$. -/
theorem mem_compositeKKTOp_of_proxALM_step (hH₁ : H₁.toLinearMap.IsSymmetric)
    (hH₂ : H₂.toLinearMap.IsSymmetric) (hp : VariationalAnalysis.IsProperPotential p)
    (hp_conv : Convex ℝ {r : X₂ × ℝ | p r.1 ≤ r.2}) (hp_lsc : LowerSemicontinuous p)
    (hq : VariationalAnalysis.IsProperPotential q)
    (hq_conv : Convex ℝ {r : W × ℝ | q r.1 ≤ r.2}) (hq_lsc : LowerSemicontinuous q)
    {σ : ℝ} (hσ : 0 < σ) (zk : CompositeState X₁ X₂ W) (xNext d : WithLp 2 (X₁ × X₂))
    (hf_grad : HasGradientAt f (grad_f xNext.ofLp.1) xNext.ofLp.1)
    (hd : HasGradientAt (proxALMSubproblem f p q A B H₁ H₂ σ zk) d xNext) :
    let zNext : CompositeState X₁ X₂ W :=
      WithLp.toLp 2 (xNext, proxALMDualUpdate p q A B σ zk xNext)
    WithLp.toLp 2 (d, (0 : WithLp 2 (W × X₂))) -
      (1 / σ) • compositeMetricOp (W := W) H₁ H₂ (zNext - zk) ∈
      compositeKKTOp grad_f p q A B zNext := by
  intro zNext
  have hd_eq := hd.unique (hasGradientAt_proxALMSubproblem hH₁ hH₂ hp hp_conv hp_lsc hq hq_conv
    hq_lsc hσ zk xNext hf_grad)
  rw [mem_compositeKKTOp_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · change d.ofLp.1 - (1 / σ) • H₁ (xNext.ofLp.1 - zk.ofLp.1.ofLp.1) = _
    rw [congrArg (fun v : WithLp 2 (X₁ × X₂) ↦ v.ofLp.1) hd_eq]; dsimp only [zNext]; abel
  · change d.ofLp.2 - (1 / σ) • H₂ (xNext.ofLp.2 - zk.ofLp.1.ofLp.2) = _
    rw [congrArg (fun v : WithLp 2 (X₁ × X₂) ↦ v.ofLp.2) hd_eq]; dsimp only [zNext]; abel
  · exact proxALM_dual_subdiff hq hq_conv hq_lsc hσ (A xNext.ofLp.1 + B xNext.ofLp.2)
      zk.ofLp.2.ofLp.1
  · exact proxALM_dual_subdiff hp hp_conv hp_lsc hσ xNext.ofLp.2 zk.ofLp.2.ofLp.2

/-- **Gradient-to-resolvent error estimate for `proxALM`**:
$\|z^{k+1} - P_{\sigma \mathcal{T}_l}^\Sigma(z^k)\|_\Sigma \le
\frac{\sigma}{\sqrt{\lambda_{\min}}} \|\nabla \Phi_k(x^{k+1})\|$. -/
theorem metricNorm_sub_precondResolvent_compositeKKTOp_le {l₁ u₁ l₂ u₂ : ℝ}
    (hH₁ : IsMetricOperator H₁ l₁ u₁) (hH₂ : IsMetricOperator H₂ l₂ u₂)
    (hf_mono : IsMonotoneOperator grad_f) (hf_cont : Continuous grad_f)
    (hp : VariationalAnalysis.IsProperPotential p)
    (hp_conv : Convex ℝ {r : X₂ × ℝ | p r.1 ≤ r.2}) (hp_lsc : LowerSemicontinuous p)
    (hq : VariationalAnalysis.IsProperPotential q)
    (hq_conv : Convex ℝ {r : W × ℝ | q r.1 ≤ r.2}) (hq_lsc : LowerSemicontinuous q)
    {σ : ℝ} (hσ : 0 < σ) (zk : CompositeState X₁ X₂ W) (xNext d : WithLp 2 (X₁ × X₂))
    (hf_grad : HasGradientAt f (grad_f xNext.ofLp.1) xNext.ofLp.1)
    (hd : HasGradientAt (proxALMSubproblem f p q A B H₁ H₂ σ zk) d xNext) :
    let zNext : CompositeState X₁ X₂ W :=
      WithLp.toLp 2 (xNext, proxALMDualUpdate p q A B σ zk xNext)
    let M := compositeMetricOp (W := W) H₁ H₂
    metricNorm M (zNext - precondResolvent M (compositeKKTOp grad_f p q A B) σ zk) ≤
      (σ / Real.sqrt (min (min l₁ l₂) 1)) * ‖d‖ := by
  intro zNext M
  have hbd := (isMaximalMonotone_compositeKKTOp A B hf_mono hf_cont hp hp_conv hp_lsc hq hq_conv
    hq_lsc).metricNorm_sub_precondResolvent_le (isMetricOperator_compositeMetricOp (W := W) hH₁ hH₂)
    hσ (z := zk) (mem_compositeKKTOp_of_proxALM_step hH₁.isSymmetric hH₂.isSymmetric hp hp_conv
      hp_lsc hq hq_conv hq_lsc hσ zk xNext d hf_grad hd)
  have hcancel : M (zNext - zk) + σ • (WithLp.toLp 2 (d, (0 : WithLp 2 (W × X₂))) -
      (1 / σ) • M (zNext - zk)) = σ • WithLp.toLp 2 (d, (0 : WithLp 2 (W × X₂))) := by
    rw [smul_sub, smul_smul, mul_one_div_cancel hσ.ne', one_smul]; abel
  have hnorm : ‖σ • WithLp.toLp 2 (d, (0 : WithLp 2 (W × X₂)))‖ = σ * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]; congr 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
  rw [hcancel, hnorm] at hbd; linarith [show 1 / Real.sqrt (min (min l₁ l₂) 1) * (σ * ‖d‖) =
    σ / Real.sqrt (min (min l₁ l₂) 1) * ‖d‖ by ring]
end CompositeHilbert
end CompositeProxALM

/-! ### Domain-Authentic Nontrivial Sharpness Witnesses -/
section Witnesses
example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ M : H →L[ℝ] H, IsMetricOperator M 1 1) ∧
      (∃ M : H →L[ℝ] H, ∀ lMin lMax : ℝ, ¬ IsMetricOperator M lMin lMax) := by
  refine ⟨⟨ContinuousLinearMap.id ℝ H, isMetricOperator_id⟩, ⟨-ContinuousLinearMap.id ℝ H, ?_⟩⟩
  rintro _ _ h; obtain ⟨v, hv⟩ := exists_ne (0 : H); have hle := h.lower_le v
  simp only [neg_apply, ContinuousLinearMap.id_apply, inner_neg_right,
    real_inner_self_eq_norm_sq] at hle
  nlinarith [h.pos_lower, sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- Sharpness of metric-to-Euclidean radius conversion when $l_{\min} < 1$: $\mathrm{dist}_M(z,
\Lambda) \le 1$ does NOT imply $\mathrm{dist}(z, \Lambda) \le 1$. -/
theorem exists_metricInfDist_le_and_lt_infDist_of_lower_lt_one (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (M : H →L[ℝ] H) (lMin lMax : ℝ) (z : H), IsMetricOperator M lMin lMax ∧ lMin < 1 ∧
      metricInfDist M z ({0} : Set H) ≤ 1 ∧ 1 < Metric.infDist z ({0} : Set H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let M : H →L[ℝ] H := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ H; let z : H := (2 / ‖v‖) • v
  have hM : IsMetricOperator M (1 / 4) (1 / 4) :=
    ⟨fun _ _ ↦ by simp [M, real_inner_smul_left, real_inner_smul_right], by norm_num,
      fun _ ↦ by simp [M, real_inner_smul_right], fun _ ↦ by simp [M, real_inner_smul_right]⟩
  have hzn : ‖z‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ 2 (norm_ne_zero_iff.mpr hv)]
  refine ⟨M, 1 / 4, 1 / 4, z, hM, by norm_num, (metricInfDist_le_metricNorm M
    (Set.mem_singleton 0)).trans_eq (by rw [sub_zero, metricNorm_def, show ⟪z, M z⟫_ℝ = 1 by
      simp [M, real_inner_smul_right, hzn]; norm_num, Real.sqrt_one]),
    by rw [Metric.infDist_singleton, dist_zero_right, hzn]; norm_num⟩
end Witnesses
end MonotoneOperator
