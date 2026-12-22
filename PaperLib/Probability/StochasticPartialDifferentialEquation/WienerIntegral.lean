module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Hilbert-Space Covariance Regularity, $Q$-Wiener Processes, and the Elementary Itô Isometry

This module develops infinite-dimensional Gaussian stochastic calculus on real Hilbert spaces: the
Parseval–Tonelli covariance trace identity, filtered $Q$-Wiener processes, scalar/rank-one
pre-Brownian bridges, linear pushforwards, cylindrical white-noise obstructions, and the elementary
operator-valued Hilbert-space Itô stochastic integral with its Hilbert–Schmidt isometry.

## Main declarations

* `ProbabilityTheory.IsFilteredQWiener`, `ProbabilityTheory.elementaryStochasticIntegral`: filtered
  $Q$-Wiener process predicate and pathwise elementary operator-valued stochastic integral.
* `ProbabilityTheory.isFilteredQWiener_id_real_iff`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isFilteredQWiener_smul`: scalar pre-Brownian
  equivalence and rank-one Hilbert-space embedding.
* `ProbabilityTheory.hasSum_inner_covarianceOperator`,
  `ProbabilityTheory.summable_inner_covarianceOperator`,
  `ProbabilityTheory.tsum_inner_covarianceOperator`: Parseval–Tonelli covariance trace identity.
* `ProbabilityTheory.IsFilteredQWiener.integral_norm_sub_sq`,
  `ProbabilityTheory.IsFilteredQWiener.summable_inner_of_lt`,
  `ProbabilityTheory.not_exists_isFilteredQWiener_id_of_not_finiteDimensional`,
  `ProbabilityTheory.not_exists_isFilteredQWiener_id_lp_nat`: increment second-moment trace,
  finite-trace necessity, and cylindrical white-noise non-existence.
* `ProbabilityTheory.IsFilteredQWiener.comp_clm`,
  `ProbabilityTheory.IsFilteredQWiener.hilbertSchmidtEnergy_comp_ne_top`,
  `ProbabilityTheory.IsFilteredQWiener.integral_norm_comp_sub_sq`: linear pushforward and
  Hilbert–Schmidt increment identity.
* `ProbabilityTheory.IsSimplePredictableStep`,
  `ProbabilityTheory.IsFilteredQWiener.memLp_elementaryStochasticIntegral`,
  `ProbabilityTheory.IsFilteredQWiener.integral_elementaryStochasticIntegral_eq_zero`,
  `ProbabilityTheory.IsFilteredQWiener.integral_inner_step_sub_eq_zero`,
  `ProbabilityTheory.IsFilteredQWiener.integral_norm_elementaryStochasticIntegral_sq`: simple
  predictable steps, $L^2$ integrability, mean-zero orthogonality, and elementary Itô isometry.

## References

* Muhammad Awais Khan, Jérôme Droniou, Kim-Ngan Le, Iuliu Sorin Pop, *Efficient iterative
  linearised solvers for numerical approximations of stochastic Stefan problems*,
  arXiv:2508.06867 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace lp

namespace ProbabilityTheory

section QWienerAndElementary

variable {Ω U : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U]

/-- A $U$-valued process $W$ is a **filtered $Q$-Wiener process** relative to $\mathcal{F}$ under
$P$ if $Q$ is symmetric nonnegative, $W_0 = 0$ a.s., $W$ is strongly adapted, and each increment
$W_t - W_s$ ($s \le t$) is independent of $\mathcal{F}_s$, in $L^2$, with projections
$\mathcal{N}(0, (t - s)\langle Q u, u \rangle_U)$. -/
structure IsFilteredQWiener (ℱ : Filtration ℝ≥0 mΩ) (Q : U →L[ℝ] U)
    (W : ℝ≥0 → Ω → U) (P : Measure Ω := by volume_tac) : Prop where
  /-- Symmetry of $Q$: $\langle Q u, v \rangle_U = \langle u, Q v \rangle_U$. -/
  isSymmetric : (Q : U →ₗ[ℝ] U).IsSymmetric
  /-- Nonnegativity of the quadratic form $\langle Q u, u \rangle_U \ge 0$. -/
  inner_nonneg : ∀ u : U, 0 ≤ ⟪Q u, u⟫_ℝ
  /-- Initial condition $W_0 = 0$ $P$-almost surely. -/
  eval_zero_ae_eq_zero : W 0 =ᵐ[P] 0
  /-- Strong adaptedness of $W_t$ to $\mathcal{F}_t$ at every time $t \ge 0$. -/
  stronglyAdapted : StronglyAdapted ℱ W
  /-- Independence of each increment $W_t - W_s$ ($s \le t$) from $\mathcal{F}_s$ under $P$. -/
  indep_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (W t - W s) inferInstance) (ℱ s) P
  /-- Square-integrability $\mathbb{E}[\Vert W_t - W_s \Vert_U^2] < \infty$ for $s \le t$. -/
  memLp_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → MemLp (W t - W s) 2 P
  /-- Centered Gaussian law $\mathcal{N}(0, (t - s)\langle Q u, u \rangle_U)$ of projections. -/
  hasLaw_inner_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ u : U,
    HasLaw (fun ω ↦ ⟪u, W t ω - W s ω⟫_ℝ)
      (gaussianReal 0 (((t - s : ℝ≥0) : ℝ) * ⟪Q u, u⟫_ℝ).toNNReal) P

/-- Logical characterization of `ProbabilityTheory.IsFilteredQWiener`. -/
@[simp, grind =]
theorem isFilteredQWiener_iff {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} :
    IsFilteredQWiener ℱ Q W P ↔
      (Q : U →ₗ[ℝ] U).IsSymmetric ∧ (∀ u : U, 0 ≤ ⟪Q u, u⟫_ℝ) ∧ W 0 =ᵐ[P] 0 ∧
      StronglyAdapted ℱ W ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (.comap (W t - W s) inferInstance) (ℱ s) P) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → MemLp (W t - W s) 2 P) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ u : U,
        HasLaw (fun ω ↦ ⟪u, W t ω - W s ω⟫_ℝ)
          (gaussianReal 0 (((t - s : ℝ≥0) : ℝ) * ⟪Q u, u⟫_ℝ).toNNReal) P) :=
  ⟨fun h ↦ ⟨h.isSymmetric, h.inner_nonneg, h.eval_zero_ae_eq_zero, h.stronglyAdapted, h.indep_sub,
      h.memLp_sub, h.hasLaw_inner_sub⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

end QWienerAndElementary

section ElementaryIntegralDef

variable {Ω U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pathwise **elementary stochastic integral**
$I_\tau(\Phi, W)(\omega) = \sum_{k < n} \Phi_k(\omega)(W_{\tau_{k+1}}(\omega) - W_{\tau_k}(\omega))$
of $\Phi : \mathbb{N} \to \Omega \to (U \to_L H)$ against $W$ over a time grid $\tau$. -/
def elementaryStochasticIntegral (τ : ℕ → ℝ≥0) (n : ℕ) (Φ : ℕ → Ω → (U →L[ℝ] H))
    (W : ℝ≥0 → Ω → U) (ω : Ω) : H :=
  ∑ k ∈ range n, Φ k ω (W (τ (k + 1)) ω - W (τ k) ω)

/-- Function-level unfolding equation for `ProbabilityTheory.elementaryStochasticIntegral`. -/
theorem elementaryStochasticIntegral_def (τ : ℕ → ℝ≥0) (n : ℕ) (Φ : ℕ → Ω → (U →L[ℝ] H))
    (W : ℝ≥0 → Ω → U) :
    elementaryStochasticIntegral τ n Φ W =
      fun ω ↦ ∑ k ∈ range n, Φ k ω (W (τ (k + 1)) ω - W (τ k) ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.elementaryStochasticIntegral` at
$\omega \in \Omega$. -/
@[simp, grind =]
theorem elementaryStochasticIntegral_apply (τ : ℕ → ℝ≥0) (n : ℕ) (Φ : ℕ → Ω → (U →L[ℝ] H))
    (W : ℝ≥0 → Ω → U) (ω : Ω) :
    elementaryStochasticIntegral τ n Φ W ω =
      ∑ k ∈ range n, Φ k ω (W (τ (k + 1)) ω - W (τ k) ω) := rfl

/-- Over an empty grid ($n = 0$), `ProbabilityTheory.elementaryStochasticIntegral` vanishes. -/
@[simp]
theorem elementaryStochasticIntegral_zero (τ : ℕ → ℝ≥0) (Φ : ℕ → Ω → (U →L[ℝ] H))
    (W : ℝ≥0 → Ω → U) :
    elementaryStochasticIntegral τ 0 Φ W = 0 := by ext ω; simp

/-- One-step recurrence for `ProbabilityTheory.elementaryStochasticIntegral`. -/
theorem elementaryStochasticIntegral_succ (τ : ℕ → ℝ≥0) (n : ℕ) (Φ : ℕ → Ω → (U →L[ℝ] H))
    (W : ℝ≥0 → Ω → U) (ω : Ω) :
    elementaryStochasticIntegral τ (n + 1) Φ W ω =
      elementaryStochasticIntegral τ n Φ W ω + Φ n ω (W (τ (n + 1)) ω - W (τ n) ω) :=
  sum_range_succ _ n

/-- The elementary stochastic integral of the zero integrand vanishes identically. -/
@[simp]
theorem elementaryStochasticIntegral_zero_integrand (τ : ℕ → ℝ≥0) (n : ℕ) (W : ℝ≥0 → Ω → U) :
    elementaryStochasticIntegral τ n (0 : ℕ → Ω → (U →L[ℝ] H)) W = 0 := by ext ω; simp

/-- Pointwise additivity of the elementary stochastic integral in the operator integrand. -/
theorem elementaryStochasticIntegral_add (τ : ℕ → ℝ≥0) (n : ℕ) (Φ Ψ : ℕ → Ω → (U →L[ℝ] H))
    (W : ℝ≥0 → Ω → U) :
    elementaryStochasticIntegral τ n (Φ + Ψ) W =
      elementaryStochasticIntegral τ n Φ W + elementaryStochasticIntegral τ n Ψ W := by
  ext ω; simp [sum_add_distrib]

/-- Pointwise real scalar homogeneity of the elementary stochastic integral in the integrand. -/
theorem elementaryStochasticIntegral_smul (τ : ℕ → ℝ≥0) (n : ℕ) (c : ℝ) (Φ : ℕ → Ω → (U →L[ℝ] H))
    (W : ℝ≥0 → Ω → U) :
    elementaryStochasticIntegral τ n (c • Φ) W = c • elementaryStochasticIntegral τ n Φ W := by
  ext ω; simp only [elementaryStochasticIntegral_apply, Pi.smul_apply, smul_apply, smul_sum]

end ElementaryIntegralDef

namespace IsFilteredQWiener

section Basic

variable {Ω U : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U]
  {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U} {W : ℝ≥0 → Ω → U} {P : Measure Ω}

/-- The covariance operator $Q$ of a filtered $Q$-Wiener process is positive. -/
theorem isPositive (hW : IsFilteredQWiener ℱ Q W P) : Q.IsPositive :=
  ⟨hW.isSymmetric, fun u ↦ by simpa [ContinuousLinearMap.reApplyInnerSelf] using hW.inner_nonneg u⟩

/-- The underlying measure $P$ of any filtered $Q$-Wiener process is a probability measure. -/
theorem isProbabilityMeasure (hW : IsFilteredQWiener ℱ Q W P) : IsProbabilityMeasure P :=
  (hW.hasLaw_inner_sub (le_refl 0) 0).isProbabilityMeasure

/-- When $U$ carries its Borel $\sigma$-algebra, a filtered $Q$-Wiener process is adapted. -/
theorem adapted [BorelSpace U] (hW : IsFilteredQWiener ℱ Q W P) : Adapted ℱ W :=
  hW.stronglyAdapted.adapted

/-- At any two times $s, t$, the difference $W_t - W_s$ is strongly measurable on $\Omega$. -/
theorem stronglyMeasurable_sub (hW : IsFilteredQWiener ℱ Q W P) {s t : ℝ≥0} :
    StronglyMeasurable (W t - W s) :=
  hW.stronglyAdapted.stronglyMeasurable.sub hW.stronglyAdapted.stronglyMeasurable

/-- Every projected increment $\langle u, W_t - W_s \rangle_U$ ($s \le t$) has expectation zero. -/
theorem integral_inner_sub_eq_zero (hW : IsFilteredQWiener ℱ Q W P) {s t : ℝ≥0} (hst : s ≤ t)
    (u : U) : ∫ ω, ⟪u, W t ω - W s ω⟫_ℝ ∂P = 0 :=
  (hW.hasLaw_inner_sub hst u).integral_eq.trans integral_id_gaussianReal

/-- Every projected increment $\langle u, W_t - W_s \rangle_U$ ($s \le t$) has second moment
$(t - s)\langle Q u, u \rangle_U$. -/
theorem integral_sq_inner_sub (hW : IsFilteredQWiener ℱ Q W P) {s t : ℝ≥0} (hst : s ≤ t)
    (u : U) : ∫ ω, ⟪u, W t ω - W s ω⟫_ℝ ^ 2 ∂P = ((t : ℝ) - s) * ⟪Q u, u⟫_ℝ := by
  have hcomp := (hW.hasLaw_inner_sub hst u).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  have hnonneg : 0 ≤ ((t - s : ℝ≥0) : ℝ) * ⟪Q u, u⟫_ℝ :=
    mul_nonneg NNReal.zero_le_coe (hW.inner_nonneg u)
  rw [Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal,
    Real.coe_toNNReal _ hnonneg, NNReal.coe_sub hst] at hcomp
  simpa using hcomp

/-- Every increment $W_t - W_s$ ($s \le t$) in a complete real Hilbert space has mean zero. -/
theorem integral_sub_eq_zero [CompleteSpace U] (hW : IsFilteredQWiener ℱ Q W P) {s t : ℝ≥0}
    (hst : s ≤ t) : ∫ ω, (W t ω - W s ω) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hint : Integrable (fun ω ↦ W t ω - W s ω) P := (hW.memLp_sub hst).integrable one_le_two
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_zero_right, ← integral_inner hint u]
  exact hW.integral_inner_sub_eq_zero hst u

end Basic

end IsFilteredQWiener

/-- Every filtered $\mathrm{id}_{\mathbb{R}}$-Wiener process on $\mathbb{R}$ is a filtered real
pre-Brownian motion (`TauCeti.Probability.IsFilteredPreBrownianReal`). -/
theorem IsFilteredQWiener.isFilteredPreBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredQWiener ℱ (ContinuousLinearMap.id ℝ ℝ) B P) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P := by
  refine MeasureTheory.Adapted.isFilteredPreBrownianReal hB.adapted (fun t ↦ ?_) hB.indep_sub
  have hlaw := hB.hasLaw_inner_sub (s := 0) (t := t) zero_le 1
  have hfn : (fun ω ↦ ⟪(1 : ℝ), B t ω - B 0 ω⟫_ℝ) =ᵐ[P] B t := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    simp [hω]
  have hvar : (((t - 0 : ℝ≥0) : ℝ) * ⟪ContinuousLinearMap.id ℝ ℝ 1, (1 : ℝ)⟫_ℝ).toNNReal =
      t := by simp
  rw [hvar] at hlaw
  exact hlaw.congr hfn.symm

/-- Every filtered real pre-Brownian motion $B$ defines a filtered $(e \otimes e)$-Wiener process
$t \mapsto B_t e$ on any real Hilbert space $U$ for any vector $e \in U$. -/
theorem _root_.TauCeti.Probability.IsFilteredPreBrownianReal.isFilteredQWiener_smul
    {Ω U : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace U] [BorelSpace U] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P) (e : U) :
    IsFilteredQWiener ℱ ((innerSL ℝ e).smulRight e) (fun t ω ↦ B t ω • e) P where
  isSymmetric u v := by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm e u]; ring
  inner_nonneg u := by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
      starRingEnd_apply, star_trivial]
    exact mul_self_nonneg _
  eval_zero_ae_eq_zero := by filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω; simp [hω]
  stronglyAdapted t := (hB.adapted.stronglyAdapted t).smul stronglyMeasurable_const
  indep_sub s t hst := by
    have heq : ((fun ω ↦ B t ω • e) - (fun ω ↦ B s ω • e)) =
        (fun r : ℝ ↦ r • e) ∘ (B t - B s) := by ext ω; simp [sub_smul]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hB.indep_sub hst)
      (MeasurableSpace.comap_mono
        (Continuous.measurable (continuous_id.smul continuous_const)).comap_le)
  memLp_sub s t hst := by
    have hΔ : MemLp (B t - B s) 2 P := (hB.hasLaw_sub_of_le hst).memLp (memLp_id_gaussianReal 2)
    let L : ℝ →L[ℝ] U := (ContinuousLinearMap.id ℝ ℝ).smulRight e
    convert hΔ.continuousLinearMap_comp L using 1
    ext ω; simp [L, sub_smul]
  hasLaw_inner_sub s t hst u := by
    have hlaw := gaussianReal_mul_const (hB.hasLaw_sub_of_le hst) ⟪u, e⟫_ℝ
    have hfn : (fun ω ↦ ⟪u, B t ω • e - B s ω • e⟫_ℝ) = fun ω ↦ (B t - B s) ω * ⟪u, e⟫_ℝ := by
      ext ω; simp [← sub_smul, inner_smul_right]
    have hvar : gaussianReal (⟪u, e⟫_ℝ * 0) (NNReal.mk (⟪u, e⟫_ℝ ^ 2) (sq_nonneg _) * (t - s)) =
        gaussianReal 0 (((t - s : ℝ≥0) : ℝ) * ⟪((innerSL ℝ e).smulRight e) u, u⟫_ℝ).toNNReal := by
      rw [mul_zero]; congr 1; apply NNReal.eq
      simp only [NNReal.coe_mul, NNReal.coe_mk, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm u e]
      rw [Real.coe_toNNReal _ (mul_nonneg NNReal.zero_le_coe (mul_self_nonneg _))]; ring
    rwa [hfn, ← hvar]

/-- Every filtered real pre-Brownian motion is filtered $\mathrm{id}_{\mathbb{R}}$-Wiener. -/
theorem _root_.TauCeti.Probability.IsFilteredPreBrownianReal.isFilteredQWiener_id_real
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P) :
    IsFilteredQWiener ℱ (ContinuousLinearMap.id ℝ ℝ) B P := by
  have h1 := hB.isFilteredQWiener_smul (1 : ℝ)
  have hQ : (innerSL ℝ (1 : ℝ)).smulRight (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by ext; simp
  have hW : (fun t ω ↦ B t ω • (1 : ℝ)) = B := by ext t ω; simp
  rwa [hQ, hW] at h1

/-- Equivalence on $\mathbb{R}$ between filtered $\mathrm{id}_{\mathbb{R}}$-Wiener processes and
filtered real pre-Brownian motions. -/
theorem isFilteredQWiener_id_real_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsFilteredQWiener ℱ (ContinuousLinearMap.id ℝ ℝ) B P ↔
      TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P :=
  ⟨IsFilteredQWiener.isFilteredPreBrownianReal,
    TauCeti.Probability.IsFilteredPreBrownianReal.isFilteredQWiener_id_real⟩

/-- The zero process is a filtered $0$-Wiener process on any probability space. -/
theorem isFilteredQWiener_zero {Ω U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsFilteredQWiener ℱ (0 : U →L[ℝ] U) (0 : ℝ≥0 → Ω → U) P where
  isSymmetric := .zero
  inner_nonneg u := by simp
  eval_zero_ae_eq_zero := Filter.EventuallyEq.rfl
  stronglyAdapted := stronglyAdapted_zero U ℱ
  indep_sub s t _ := by
    have heq : (0 : ℝ≥0 → Ω → U) t - (0 : ℝ≥0 → Ω → U) s = fun _ ↦ (0 : U) := by ext ω; simp
    rw [heq, MeasurableSpace.comap_const]; exact indep_bot_left (ℱ s)
  memLp_sub _ _ _ := by simp
  hasLaw_inner_sub _ _ _ _ := by
    simp only [Pi.zero_apply, sub_self, inner_zero_right, zero_apply, inner_zero_left, mul_zero,
      Real.toNNReal_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl

/-- Positive witness for `IsFilteredQWiener` on $\mathbb{R}$ under $\mathcal{N}(0, 1)$. -/
theorem exists_isFilteredQWiener_real :
    ∃ (Q : ℝ →L[ℝ] ℝ) (W : ℝ≥0 → ℝ → ℝ),
      IsFilteredQWiener (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
        Q W (gaussianReal 0 1) := ⟨0, 0, isFilteredQWiener_zero _ (gaussianReal 0 1)⟩

/-- Negative witness on $\Omega = U = \mathbb{R}$ under $\mathcal{N}(0, 1)$: a constant nonzero
trajectory fails `IsFilteredQWiener` for every $Q$. -/
theorem exists_not_isFilteredQWiener_real :
    ∃ W : ℝ≥0 → ℝ → ℝ, ∀ Q : ℝ →L[ℝ] ℝ,
      ¬ IsFilteredQWiener (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
        Q W (gaussianReal 0 1) := by
  refine ⟨fun _ _ ↦ 1, fun Q hW ↦ ?_⟩
  have := hW.isProbabilityMeasure
  obtain ⟨ω, hω⟩ := hW.eval_zero_ae_eq_zero.exists
  exact one_ne_zero hω

private lemma hasSum_integral_norm_sq_inner {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {Z : Ω → U}
    (hZ : MemLp Z 2 μ) {ι : Type*} (b : HilbertBasis ι ℝ U) :
    HasSum (fun i ↦ ∫ ω, ‖⟪b i, Z ω⟫_ℝ‖ ^ 2 ∂μ) (∫ ω, ‖Z ω‖ ^ 2 ∂μ) := by
  let f : ι → Ω → ℝ := fun i ω ↦ ‖⟪b i, Z ω⟫_ℝ‖ ^ 2
  have hint_norm : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ
  obtain ⟨S, ⟨D, hD_cnt, hS_sub⟩, hS_ae⟩ := hZ.aestronglyMeasurable.isSeparable_ae_range
  let J : Set ι := ⋃ d ∈ D, Function.support fun i ↦ ‖⟪b i, d⟫_ℝ‖ ^ 2
  have : Countable J :=
    (hD_cnt.biUnion fun d _ ↦ (b.summable_norm_inner_sq d).countable_support).to_subtype
  have hz_out {z : U} (hz : z ∈ S) {i : ι} (hi : i ∉ J) : ‖⟪b i, z⟫_ℝ‖ ^ 2 = 0 := by
    have hclosed : IsClosed {y : U | ‖⟪b i, y⟫_ℝ‖ ^ 2 = 0} :=
      isClosed_eq (((innerSL ℝ (b i)).continuous.norm).pow 2) continuous_const
    have hsub : D ⊆ {y : U | ‖⟪b i, y⟫_ℝ‖ ^ 2 = 0} := fun d hd ↦ by
      by_contra hne; exact hi (Set.mem_biUnion hd hne)
    exact (closure_minimal hsub hclosed) (hS_sub hz)
  have hint_i (i : ι) : Integrable (f i) μ := by
    have hL := hZ.continuousLinearMap_comp (innerSL ℝ (b i))
    simpa only [f, Function.comp_def, innerSL_apply_apply] using
      (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
  have hzero_out {i : ι} (hi : i ∉ Set.range (Subtype.val : J → ι)) : ∫ ω, f i ω ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hS_ae] with ω hω using hz_out hω fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
  change HasSum (fun i ↦ ∫ ω, f i ω ∂μ) (∫ ω, ‖Z ω‖ ^ 2 ∂μ)
  rw [← (Subtype.val_injective (p := (· ∈ J))).hasSum_iff fun i hi ↦ hzero_out hi]
  have hae_sum : ∀ᵐ ω ∂μ, HasSum (fun j : J ↦ f j.val ω) (‖Z ω‖ ^ 2) := by
    filter_upwards [hS_ae] with ω hω
    exact ((Subtype.val_injective (p := (· ∈ J))).hasSum_iff (f := fun i ↦ f i ω)
      fun i hi ↦ hz_out hω (fun h ↦ hi ⟨⟨i, h⟩, rfl⟩)).2 (b.hasSum_norm_inner_sq (Z ω))
  have hdom : Summable fun j : J ↦ ∫ ω, ‖f j.val ω‖ ∂μ := by
    refine summable_of_sum_le (c := ∫ ω, ‖Z ω‖ ^ 2 ∂μ)
      (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rw [← integral_finsetSum s fun j _ ↦ (hint_i j.val).norm]
    refine integral_mono_ae (integrable_finsetSum s fun j _ ↦ (hint_i j.val).norm) hint_norm ?_
    filter_upwards [hae_sum] with ω hω
    simp_rw [show ∀ j : J, ‖f j.val ω‖ = f j.val ω from fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)]
    exact (hω.summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans_eq hω.tsum_eq
  have htsum_int := hasSum_integral_of_summable_integral_norm (fun j : J ↦ hint_i j.val) hdom
  have hint_congr : (∫ ω, ∑' j : J, f j.val ω ∂μ) = ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hae_sum.mono fun _ hω ↦ hω.tsum_eq)
  rwa [← hint_congr]

/-- **Parseval–Tonelli covariance trace identity** (`HasSum` form): for any square-integrable Borel
measure $\mu$ on $U$ and Hilbert basis $b$, $\langle R_\mu b_i, b_i \rangle_U$ sums to
$\int_U \Vert z \Vert_U^2\,\mathrm{d}\mu(z)$. -/
theorem hasSum_inner_covarianceOperator {U ι : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] {μ : Measure U} (hμ : MemLp id 2 μ)
    (b : HilbertBasis ι ℝ U) :
    HasSum (fun i ↦ ⟪covarianceOperator μ (b i), b i⟫_ℝ) (∫ z, ‖z‖ ^ 2 ∂μ) := by
  have hterm (i : ι) : ⟪covarianceOperator μ (b i), b i⟫_ℝ = ∫ z, ‖⟪b i, z⟫_ℝ‖ ^ 2 ∂μ := by
    rw [covarianceOperator_inner hμ]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
  simp_rw [hterm]; exact hasSum_integral_norm_sq_inner hμ b

/-- Diagonal summability of `covarianceOperator` for any square-integrable Borel measure $\mu$. -/
theorem summable_inner_covarianceOperator {U ι : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] {μ : Measure U} (hμ : MemLp id 2 μ)
    (b : HilbertBasis ι ℝ U) :
    Summable (fun i ↦ ⟪covarianceOperator μ (b i), b i⟫_ℝ) :=
  (hasSum_inner_covarianceOperator hμ b).summable

/-- **Parseval–Tonelli covariance trace identity** (`tsum` form). -/
theorem tsum_inner_covarianceOperator {U ι : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] {μ : Measure U} (hμ : MemLp id 2 μ)
    (b : HilbertBasis ι ℝ U) :
    (∑' i, ⟪covarianceOperator μ (b i), b i⟫_ℝ) = ∫ z, ‖z‖ ^ 2 ∂μ :=
  (hasSum_inner_covarianceOperator hμ b).tsum_eq

/-- Finite-trace necessity: for a filtered $Q$-Wiener process and $s < t$,
$i \mapsto \langle Q b_i, b_i \rangle_U$ is summable in every Hilbert basis $b$. -/
theorem IsFilteredQWiener.summable_inner_of_lt {Ω U ι : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U} {W : ℝ≥0 → Ω → U} {P : Measure Ω}
    (hW : IsFilteredQWiener ℱ Q W P) {s t : ℝ≥0} (hst : s < t) (b : HilbertBasis ι ℝ U) :
    Summable (fun i ↦ ⟪Q (b i), b i⟫_ℝ) := by
  have hsumZ := (hasSum_integral_norm_sq_inner (hW.memLp_sub hst.le) b).summable
  have hterm (i : ι) :
      ∫ ω, ‖⟪b i, (W t - W s) ω⟫_ℝ‖ ^ 2 ∂P = ((t : ℝ) - s) * ⟪Q (b i), b i⟫_ℝ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hW.integral_sq_inner_sub hst.le (b i)
  simp_rw [hterm] at hsumZ
  have hpos : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  simpa [inv_mul_cancel_left₀ hpos.ne'] using hsumZ.mul_left ((t : ℝ) - s)⁻¹

/-- **Increment second-moment trace identity**: for $s \le t$ and any Hilbert basis $b$ of $U$,
$\mathbb{E}[\Vert W_t - W_s \Vert_U^2] = (t - s) \sum_i \langle Q b_i, b_i \rangle_U$. -/
theorem IsFilteredQWiener.integral_norm_sub_sq {Ω U ι : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U} {W : ℝ≥0 → Ω → U} {P : Measure Ω}
    (hW : IsFilteredQWiener ℱ Q W P) {s t : ℝ≥0} (hst : s ≤ t) (b : HilbertBasis ι ℝ U) :
    ∫ ω, ‖W t ω - W s ω‖ ^ 2 ∂P = ((t : ℝ) - s) * ∑' i, ⟪Q (b i), b i⟫_ℝ := by
  rcases eq_or_lt_of_le hst with rfl | _
  · simp
  · have htsum := (hasSum_integral_norm_sq_inner (hW.memLp_sub hst) b).tsum_eq
    have hterm (i : ι) :
        ∫ ω, ‖⟪b i, (W t - W s) ω⟫_ℝ‖ ^ 2 ∂P = ((t : ℝ) - s) * ⟪Q (b i), b i⟫_ℝ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hW.integral_sq_inner_sub hst (b i)
    simp only [Pi.sub_apply] at htsum hterm
    rw [← htsum]; simp_rw [hterm, tsum_mul_left]

/-- On an infinite-dimensional real Hilbert space $U$, $\mathrm{id}_U$ has non-summable diagonal in
every Hilbert basis $b$. -/
theorem not_summable_inner_id_of_not_finiteDimensional {U ι : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (hU : ¬ FiniteDimensional ℝ U)
    (b : HilbertBasis ι ℝ U) :
    ¬ Summable (fun i ↦ ⟪ContinuousLinearMap.id ℝ U (b i), b i⟫_ℝ) := by
  have : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    cases nonempty_fintype ι
    exact hU (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  intro hsum
  have h0 := hsum.tendsto_cofinite_zero
  have hconst : (fun i ↦ ⟪ContinuousLinearMap.id ℝ U (b i), b i⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
    ext i; simp [b.orthonormal.1 i]
  rw [hconst] at h0
  exact one_ne_zero (tendsto_nhds_unique h0 tendsto_const_nhds).symm

/-- **Cylindrical white-noise obstruction**: on an infinite-dimensional complete real Hilbert space
$U$, no filtered $\mathrm{id}_U$-Wiener process exists under any measure $P$. -/
theorem not_exists_isFilteredQWiener_id_of_not_finiteDimensional {Ω U : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] (hU : ¬ FiniteDimensional ℝ U)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ¬ ∃ W : ℝ≥0 → Ω → U, IsFilteredQWiener ℱ (ContinuousLinearMap.id ℝ U) W P := by
  rintro ⟨W, hW⟩
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ U
  exact not_summable_inner_id_of_not_finiteDimensional hU b
    (hW.summable_inner_of_lt (zero_lt_one' ℝ≥0) b)

/-- Concrete cylindrical white-noise obstruction on $\ell^2(\mathbb{N}, \mathbb{R})$: no filtered
$\mathrm{id}_{\ell^2(\mathbb{N}, \mathbb{R})}$-Wiener process exists. -/
theorem not_exists_isFilteredQWiener_id_lp_nat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {mLp : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2)}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ¬ ∃ W : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2,
      @IsFilteredQWiener Ω (lp (fun _ : ℕ ↦ ℝ) 2) mΩ _ _ mLp
        ℱ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) W P := by
  refine @not_exists_isFilteredQWiener_id_of_not_finiteDimensional Ω (lp (fun _ : ℕ ↦ ℝ) 2)
    mΩ _ _ _ mLp (fun _ ↦ ?_) ℱ P
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  exact Infinite.not_finite b.orthonormal.linearIndependent.finite

namespace IsFilteredQWiener

private lemma inner_conj_adjoint_eq_norm_sq {U U₀ H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : U →L[ℝ] U} (B : U →L[ℝ] H) {G : U₀ →L[ℝ] U}
    (hG : ∀ u : U, ⟪Q u, u⟫_ℝ = ‖G.adjoint u‖ ^ 2) (y : H) :
    ⟪(B ∘L Q ∘L B.adjoint) y, y⟫_ℝ = ‖(B ∘L G).adjoint y‖ ^ 2 := by
  calc ⟪(B ∘L Q ∘L B.adjoint) y, y⟫_ℝ
    _ = ⟪Q (B.adjoint y), B.adjoint y⟫_ℝ := by
        simp only [ContinuousLinearMap.comp_apply]
        exact (ContinuousLinearMap.adjoint_inner_right B _ y).symm
    _ = ‖G.adjoint (B.adjoint y)‖ ^ 2 := hG (B.adjoint y)
    _ = ‖(B ∘L G).adjoint y‖ ^ 2 := by simp [ContinuousLinearMap.adjoint_comp]

section LinearPushforward

variable {Ω U U₀ H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Linear pushforward of a filtered $Q$-Wiener process**: if $W$ is a filtered $Q$-Wiener
process on $U$ and $B \in \mathcal{L}(U, H)$, then $B W = (B W_t)_{t \ge 0}$ is a filtered
$(B Q B^*)$-Wiener process on $H$. -/
theorem comp_clm [MeasurableSpace H] [BorelSpace H] {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P) (B : U →L[ℝ] H) :
    IsFilteredQWiener ℱ (B ∘L Q ∘L B.adjoint) (fun t ω ↦ B (W t ω)) P where
  isSymmetric h₁ h₂ := (hW.isPositive.conj_adjoint B).isSymmetric h₁ h₂
  inner_nonneg h := by
    simpa [ContinuousLinearMap.reApplyInnerSelf] using
      (hW.isPositive.conj_adjoint B).re_inner_nonneg_left h
  eval_zero_ae_eq_zero := by filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω; simp [hω]
  stronglyAdapted t := B.continuous.comp_stronglyMeasurable (hW.stronglyAdapted t)
  indep_sub s t hst := by
    have heq : ((fun ω ↦ B (W t ω)) - (fun ω ↦ B (W s ω))) = B ∘ (W t - W s) := by ext ω; simp
    rw [heq, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hW.indep_sub hst)
      (MeasurableSpace.comap_mono B.continuous.measurable.comap_le)
  memLp_sub s t hst := by
    convert (hW.memLp_sub hst).continuousLinearMap_comp B using 1; ext ω; simp
  hasLaw_inner_sub s t hst h := by
    have hlaw := hW.hasLaw_inner_sub hst (B.adjoint h)
    have hfn : (fun ω ↦ ⟪B.adjoint h, W t ω - W s ω⟫_ℝ) =
        fun ω ↦ ⟪h, B (W t ω) - B (W s ω)⟫_ℝ := by
      ext ω; rw [← map_sub, ContinuousLinearMap.adjoint_inner_left]
    have hquad : ⟪Q (B.adjoint h), B.adjoint h⟫_ℝ = ⟪(B ∘L Q ∘L B.adjoint) h, h⟫_ℝ := by
      simp only [ContinuousLinearMap.comp_apply]
      exact ContinuousLinearMap.adjoint_inner_right B (Q (B.adjoint h)) h
    rwa [hfn, hquad] at hlaw

/-- Under $\langle Q u, u \rangle_U = \Vert G^* u \Vert_{U_0}^2$ and $s < t$, $B G$ has finite
Hilbert–Schmidt energy in every Hilbert basis $g$ of $U_0$. -/
theorem hilbertSchmidtEnergy_comp_ne_top
    {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U} {W : ℝ≥0 → Ω → U} {P : Measure Ω}
    (hW : IsFilteredQWiener ℱ Q W P) (B : U →L[ℝ] H) {G : U₀ →L[ℝ] U}
    (hG : ∀ u : U, ⟪Q u, u⟫_ℝ = ‖G.adjoint u‖ ^ 2)
    {s t : ℝ≥0} (hst : s < t) {κ : Type*} (g : HilbertBasis κ ℝ U₀) :
    (B ∘L G).hilbertSchmidtEnergy g ≠ ∞ := by
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨_, f, -⟩ := exists_hilbertBasis ℝ H
  have hBW := (hW.comp_clm B).summable_inner_of_lt hst f
  simp_rw [inner_conj_adjoint_eq_norm_sq B hG] at hBW
  rw [← (B ∘L G).hilbertSchmidtEnergy_adjoint g f]
  exact (((B ∘L G).adjoint).hilbertSchmidtEnergy_ne_top_iff_summable f).2 hBW

/-- **Linear pushforward Hilbert–Schmidt increment identity**: under
$\langle Q u, u \rangle_U = \Vert G^* u \Vert_{U_0}^2$ and $s \le t$,
$\mathbb{E}[\Vert B(W_t - W_s) \Vert_H^2] = (t - s)\Vert B G \Vert_{\mathrm{HS}}^2$. -/
theorem integral_norm_comp_sub_sq {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    (B : U →L[ℝ] H) {G : U₀ →L[ℝ] U} (hG : ∀ u : U, ⟪Q u, u⟫_ℝ = ‖G.adjoint u‖ ^ 2)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖B (W t ω - W s ω)‖ ^ 2 ∂P = ((t : ℝ) - s) * (B ∘L G).hilbertSchmidtNorm ^ 2 := by
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · obtain ⟨_, f, -⟩ := exists_hilbertBasis ℝ H
    obtain ⟨_, g, -⟩ := exists_hilbertBasis ℝ U₀
    have htr := (hW.comp_clm B).integral_norm_sub_sq hst f
    simp_rw [map_sub B]; rw [htr]; congr 1
    simp_rw [inner_conj_adjoint_eq_norm_sq B hG]
    have hfin_adj : ((B ∘L G).adjoint).hilbertSchmidtEnergy f ≠ ∞ := by
      rw [(B ∘L G).hilbertSchmidtEnergy_adjoint g f]
      exact hW.hilbertSchmidtEnergy_comp_ne_top B hG hlt g
    have hsum_adj := (((B ∘L G).adjoint).hilbertSchmidtEnergy_ne_top_iff_summable f).1 hfin_adj
    rw [← (B ∘L G).hilbertSchmidtNorm_adjoint, ((B ∘L G).adjoint).sq_hilbertSchmidtNorm f]
    have henergy : ((B ∘L G).adjoint).hilbertSchmidtEnergy f =
        ENNReal.ofReal (∑' j, ‖(B ∘L G).adjoint (f j)‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_adj,
        ContinuousLinearMap.hilbertSchmidtEnergy_def]
      simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [henergy, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]

end LinearPushforward

end IsFilteredQWiener

/-- An operator-valued map $\Psi : \Omega \to (U \to_L H)$ is a **simple predictable step** at time
$t$ relative to $\mathcal{F}$ if $\Psi(\omega) = \sum_{a < n} \mathbf{1}_{E_a}(\omega) T_a$ for
pairwise disjoint $\mathcal{F}_t$-measurable events $E_a$ and operators $T_a$. -/
def IsSimplePredictableStep {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) (Ψ : Ω → (U →L[ℝ] H)) : Prop :=
  ∃ (n : ℕ) (E : Fin n → Set Ω) (T : Fin n → (U →L[ℝ] H)),
    (∀ a, MeasurableSet[ℱ t] (E a)) ∧ Pairwise (fun a b ↦ Disjoint (E a) (E b)) ∧
    ∀ ω, Ψ ω = ∑ a : Fin n, (E a).indicator (fun _ ↦ T a) ω

/-- Logical characterization of `ProbabilityTheory.IsSimplePredictableStep`. -/
@[simp, grind =]
theorem isSimplePredictableStep_iff {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {Ψ : Ω → (U →L[ℝ] H)} :
    IsSimplePredictableStep ℱ t Ψ ↔
      ∃ (n : ℕ) (E : Fin n → Set Ω) (T : Fin n → (U →L[ℝ] H)),
        (∀ a, MeasurableSet[ℱ t] (E a)) ∧ Pairwise (fun a b ↦ Disjoint (E a) (E b)) ∧
        ∀ ω, Ψ ω = ∑ a : Fin n, (E a).indicator (fun _ ↦ T a) ω := Iff.rfl

/-- Constructor for `ProbabilityTheory.IsSimplePredictableStep` from an arbitrary `Finset` of
pairwise disjoint $\mathcal{F}_t$-measurable events. -/
theorem IsSimplePredictableStep.of_finset {Ω U H α : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {s : Finset α} {E : α → Set Ω} {T : α → (U →L[ℝ] H)}
    (hE : ∀ a ∈ s, MeasurableSet[ℱ t] (E a)) (hdisj : (s : Set α).PairwiseDisjoint E) :
    IsSimplePredictableStep ℱ t (fun ω ↦ ∑ a ∈ s, (E a).indicator (fun _ ↦ T a) ω) := by
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun i ↦ E (e i).val, fun i ↦ T (e i).val, fun i ↦ hE _ (e i).property,
    fun i j hij ↦ hdisj (e i).property (e j).property (fun hval ↦ hij (e.injective
        (Subtype.ext hval))),
    fun ω ↦ ?_⟩
  dsimp only; rw [← s.sum_attach]
  exact (Equiv.sum_comp e fun x : s ↦ (E x.val).indicator (fun _ ↦ T x.val) ω).symm

/-- The zero integrand is a simple predictable step at every time $t$. -/
theorem IsSimplePredictableStep.zero {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    IsSimplePredictableStep ℱ t (0 : Ω → (U →L[ℝ] H)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun _ ↦ by simp⟩

/-- Every single-event indicator $\omega \mapsto \mathbf{1}_E(\omega) T$ with $E \in \mathcal{F}_t$
is a simple predictable step at time $t$. -/
theorem IsSimplePredictableStep.indicator_const {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {E : Set Ω} (hE : MeasurableSet[ℱ t] E)
    (T : U →L[ℝ] H) :
    IsSimplePredictableStep ℱ t (fun ω ↦ E.indicator (fun _ ↦ T) ω) :=
  ⟨1, fun _ ↦ E, fun _ ↦ T, fun _ ↦ hE,
    fun a b hab ↦ (hab (Subsingleton.elim a b)).elim, fun ω ↦ by simp⟩

/-- Every deterministic operator $T \in \mathcal{L}(U, H)$ defines a constant simple predictable
step at every time $t$. -/
theorem IsSimplePredictableStep.const {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) (T : U →L[ℝ] H) :
    IsSimplePredictableStep ℱ t (fun _ ↦ T) := by
  simpa using IsSimplePredictableStep.indicator_const (ℱ := ℱ) (t := t) MeasurableSet.univ T

/-- Monotonicity in time: a simple predictable step at time $s$ is also a simple predictable step
at any later time $t \ge s$. -/
theorem IsSimplePredictableStep.mono {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {s t : ℝ≥0} (hst : s ≤ t) {Ψ : Ω → (U →L[ℝ] H)}
    (hΨ : IsSimplePredictableStep ℱ s Ψ) : IsSimplePredictableStep ℱ t Ψ := by
  obtain ⟨n, E, T, hE, hdisj, hrep⟩ := hΨ
  exact ⟨n, E, T, fun a ↦ ℱ.mono hst _ (hE a), hdisj, hrep⟩

/-- Non-vacuity positive witness on $\Omega = U = H = \mathbb{R}$: the indicator of
$[0, \infty)$ times $\mathrm{id}_{\mathbb{R}}$ is a simple predictable step at every time
$t \ge 0$ for the top filtration. -/
theorem isSimplePredictableStep_indicator_Ici_id (t : ℝ≥0) :
    IsSimplePredictableStep (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ)) t
      (fun ω : ℝ ↦ (Set.Ici (0 : ℝ)).indicator (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) ω) :=
  IsSimplePredictableStep.indicator_const
    (show MeasurableSet (Set.Ici (0 : ℝ)) from measurableSet_Ici)
    (ContinuousLinearMap.id ℝ ℝ)

/-- Non-tautology negative witness on $\Omega = U = H = \mathbb{R}$: the unbounded operator map
$\omega \mapsto \omega\,\mathrm{id}_{\mathbb{R}}$ has infinite range and therefore fails
`ProbabilityTheory.IsSimplePredictableStep` for every filtration $\mathcal{F}$ and time
$t \ge 0$. -/
theorem not_isSimplePredictableStep_smul_id {mΩ : MeasurableSpace ℝ}
    (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    ¬ IsSimplePredictableStep ℱ t (fun ω : ℝ ↦ ω • ContinuousLinearMap.id ℝ ℝ) := by
  rintro ⟨n, E, T, _, hdisj, hrep⟩
  have hsub : (Set.univ : Set ℝ) ⊆ insert (0 : ℝ) (Set.range fun a : Fin n ↦ T a 1) := by
    intro ω _
    by_cases hex : ∃ a : Fin n, ω ∈ E a
    · obtain ⟨a₀, ha₀⟩ := hex
      have hval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hrep ω)
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
        sum_apply, sum_eq_single a₀] at hval
      · simp only [Set.indicator_of_mem ha₀] at hval
        exact Set.mem_insert_of_mem 0 ⟨a₀, hval.symm⟩
      · intro b _ hba
        simp [(hdisj hba.symm).notMem_of_mem_left ha₀]
      · simp
    · push Not at hex
      have hval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hrep ω)
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
        sum_apply, sum_eq_zero fun a _ ↦ by simp [hex a]] at hval
      rw [hval]
      exact Set.mem_insert 0 _
  have hfin : (Set.univ : Set ℝ).Finite :=
    ((Set.finite_range fun a : Fin n ↦ T a 1).insert 0).subset hsub
  exact Set.infinite_univ hfin

namespace IsFilteredQWiener

private lemma eq_of_mem_pairwise_disjoint {Ω U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {E : Fin m → Set Ω} (hdisj : Pairwise fun a b ↦ Disjoint (E a) (E b))
    {Ψ : Ω → (U →L[ℝ] H)} {T : Fin m → (U →L[ℝ] H)}
    (hrep : ∀ ω, Ψ ω = ∑ a : Fin m, (E a).indicator (fun _ ↦ T a) ω)
    {ω : Ω} {a₀ : Fin m} (ha₀ : ω ∈ E a₀) : Ψ ω = T a₀ := by
  rw [hrep ω, sum_eq_single a₀]
  · simp [ha₀]
  · exact fun b _ hba ↦ Set.indicator_of_notMem ((hdisj hba.symm).notMem_of_mem_left ha₀) _
  · simp

private lemma step_eval_of_pairwise_disjoint {Ω U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {E : Fin m → Set Ω} (hdisj : Pairwise fun a b ↦ Disjoint (E a) (E b))
    {Ψ : Ω → (U →L[ℝ] H)} {T : Fin m → (U →L[ℝ] H)}
    (hrep : ∀ ω, Ψ ω = ∑ a : Fin m, (E a).indicator (fun _ ↦ T a) ω)
    (F : (U →L[ℝ] H) → ℝ) (hF0 : F 0 = 0) (ω : Ω) :
    F (Ψ ω) = ∑ a : Fin m, (E a).indicator (1 : Ω → ℝ) ω * F (T a) := by
  by_cases hex : ∃ a : Fin m, ω ∈ E a
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [eq_of_mem_pairwise_disjoint hdisj hrep ha₀, sum_eq_single a₀]
    · simp [ha₀]
    · exact fun b _ hba ↦ by simp [(hdisj hba.symm).notMem_of_mem_left ha₀]
    · simp
  · push Not at hex
    have hΨ0 : Ψ ω = 0 := (hrep ω).trans (sum_eq_zero fun a _ ↦ by simp [hex a])
    simp [hΨ0, hF0, hex]

section StepMemLp

variable {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma memLp_indicator_clm_sub {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[ℱ s] E) (T : U →L[ℝ] H) :
    MemLp (fun ω ↦ (E.indicator (fun _ ↦ T) ω) (W t ω - W s ω)) 2 P := by
  have hTΔ : MemLp (fun ω ↦ T (W t ω - W s ω)) 2 P := by
    convert (hW.memLp_sub hst).continuousLinearMap_comp T using 1
  have heq : (fun ω ↦ (E.indicator (fun _ ↦ T) ω) (W t ω - W s ω)) =
      E.indicator (fun ω ↦ T (W t ω - W s ω)) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  rw [heq]; exact hTΔ.indicator (ℱ.le s E hE).nullMeasurableSet

private lemma memLp_step_sub {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {s t : ℝ≥0} (hst : s ≤ t) {Ψ : Ω → (U →L[ℝ] H)} (hΨ : IsSimplePredictableStep ℱ s Ψ) :
    MemLp (fun ω ↦ Ψ ω (W t ω - W s ω)) 2 P := by
  obtain ⟨m, E, T, hE, _, hrep⟩ := hΨ
  have heq : (fun ω ↦ Ψ ω (W t ω - W s ω)) =
      fun ω ↦ ∑ a : Fin m, ((E a).indicator (fun _ ↦ T a) ω) (W t ω - W s ω) := by
    ext ω; rw [hrep ω, sum_apply]
  rw [heq]; exact memLp_finsetSum univ fun a _ ↦ hW.memLp_indicator_clm_sub hst (hE a) (T a)

/-- **Square-integrability of the elementary stochastic integral**: for a filtered $Q$-Wiener
process $W$, a grid $\tau$ nondecreasing on $\{0, \dots, n\}$, and simple predictable step
integrands $\Phi_k$ at $\tau_k$ ($0 \le k < n$), $I_\tau(\Phi, W) \in L^2(\Omega, P; H)$. -/
theorem memLp_elementaryStochasticIntegral {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {Φ : ℕ → Ω → (U →L[ℝ] H)} (hΦ : ∀ k < n, IsSimplePredictableStep ℱ (τ k) (Φ k)) :
    MemLp (elementaryStochasticIntegral τ n Φ W) 2 P := by
  rw [elementaryStochasticIntegral_def]
  refine memLp_finsetSum (range n) fun k hk ↦ ?_
  have hk_lt : k < n := mem_range.mp hk
  exact hW.memLp_step_sub
    (hτ (Set.mem_Iic.mpr hk_lt.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hk_lt)) (Nat.le_succ k))
    (hΦ k hk_lt)

end StepMemLp

section StepOrthogonalityAndIsometry

variable {Ω U U₀ H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integral_indicator_clm_sub_eq_zero {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[ℱ s] E) (T : U →L[ℝ] H) :
    ∫ ω, (E.indicator (fun _ ↦ T) ω) (W t ω - W s ω) ∂P = 0 := by
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have := hW.isProbabilityMeasure
  have hEm : MeasurableSet E := ℱ.le s E hE
  have hpt (ω : Ω) : (E.indicator (fun _ ↦ T) ω) (W t ω - W s ω) =
      (E.indicator (1 : Ω → ℝ) ω) • T (W t ω - W s ω) := by by_cases hω : ω ∈ E <;> simp [hω]
  simp_rw [hpt]
  have hindT : IndepFun (E.indicator (1 : Ω → ℝ)) (fun ω ↦ T (W t ω - W s ω)) P :=
    ((hW.indep_sub hst).symm.indicator_indepFun 1 hE).comp measurable_id T.continuous.measurable
  rw [hindT.integral_fun_smul_eq_smul_integral
    ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hEm).aestronglyMeasurable
    (T.continuous.comp_stronglyMeasurable hW.stronglyMeasurable_sub).aestronglyMeasurable]
  have hint_sub : Integrable (fun ω ↦ W t ω - W s ω) P :=
    (hW.memLp_sub hst).integrable one_le_two
  rw [T.integral_comp_comm hint_sub, hW.integral_sub_eq_zero hst, map_zero, smul_zero]

private lemma integral_step_sub_eq_zero {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {s t : ℝ≥0} (hst : s ≤ t) {Ψ : Ω → (U →L[ℝ] H)} (hΨ : IsSimplePredictableStep ℱ s Ψ) :
    ∫ ω, Ψ ω (W t ω - W s ω) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  obtain ⟨m, E, T, hE, _, hrep⟩ := hΨ
  simp_rw [show ∀ ω, Ψ ω (W t ω - W s ω) =
    ∑ a : Fin m, ((E a).indicator (fun _ ↦ T a) ω) (W t ω - W s ω) from fun ω ↦ by
      rw [hrep ω, sum_apply]]
  rw [integral_finsetSum univ fun a _ ↦
    (hW.memLp_indicator_clm_sub hst (hE a) (T a)).integrable one_le_two]
  exact sum_eq_zero fun a _ ↦ hW.integral_indicator_clm_sub_eq_zero hst (hE a) (T a)

/-- **Mean-zero property of the elementary stochastic integral**: for a filtered $Q$-Wiener
process $W$, a grid $\tau$ nondecreasing on $\{0, \dots, n\}$, and simple predictable step
integrands $\Phi_k$ at $\tau_k$ ($0 \le k < n$), $\mathbb{E}[I_\tau(\Phi, W)] = 0$. -/
theorem integral_elementaryStochasticIntegral_eq_zero {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {Φ : ℕ → Ω → (U →L[ℝ] H)} (hΦ : ∀ k < n, IsSimplePredictableStep ℱ (τ k) (Φ k)) :
    ∫ ω, elementaryStochasticIntegral τ n Φ W ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hstep (k : ℕ) (hk : k < n) : τ k ≤ τ (k + 1) :=
    hτ (Set.mem_Iic.mpr hk.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hk)) (Nat.le_succ k)
  simp only [elementaryStochasticIntegral_apply]
  rw [integral_finsetSum (range n) fun k hk ↦
    (hW.memLp_step_sub (hstep k (mem_range.mp hk)) (hΦ k (mem_range.mp hk))).integrable one_le_two]
  exact sum_eq_zero fun k hk ↦
    hW.integral_step_sub_eq_zero (hstep k (mem_range.mp hk)) (hΦ k (mem_range.mp hk))

private lemma integral_inner_indicator_sub_eq_zero {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {u₁ u₂ s t : ℝ≥0} (hu : u₁ ≤ u₂) (hus : u₂ ≤ s) (hst : s ≤ t)
    {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[ℱ u₁] E₁) (hE₂ : MeasurableSet[ℱ s] E₂)
    (T₁ T₂ : U →L[ℝ] H) :
    ∫ ω, ⟪(E₁.indicator (fun _ ↦ T₁) ω) (W u₂ ω - W u₁ ω),
      (E₂.indicator (fun _ ↦ T₂) ω) (W t ω - W s ω)⟫_ℝ ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let Y : Ω → U := (E₁ ∩ E₂).indicator fun ω ↦ T₂.adjoint (T₁ (W u₂ ω - W u₁ ω))
  have hpt (ω : Ω) :
      ⟪(E₁.indicator (fun _ ↦ T₁) ω) (W u₂ ω - W u₁ ω),
        (E₂.indicator (fun _ ↦ T₂) ω) (W t ω - W s ω)⟫_ℝ = ⟪Y ω, W t ω - W s ω⟫_ℝ := by
    by_cases h1 : ω ∈ E₁ <;> by_cases h2 : ω ∈ E₂
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; dsimp only [Y]
      have h12 : ω ∈ E₁ ∩ E₂ := ⟨h1, h2⟩
      rw [Set.indicator_of_mem h12,
        ContinuousLinearMap.adjoint_inner_left T₂ (W t ω - W s ω) (T₁ (W u₂ ω - W u₁ ω))]
    · simp [Y, Set.indicator_of_notMem h2, Set.indicator_of_notMem (fun h : ω ∈ E₁ ∩ E₂ ↦ h2 h.2)]
    · simp [Y, Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h : ω ∈ E₁ ∩ E₂ ↦ h1 h.1)]
    · simp [Y, Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h : ω ∈ E₁ ∩ E₂ ↦ h1 h.1)]
  simp_rw [hpt]
  have hE12_s : MeasurableSet[ℱ s] (E₁ ∩ E₂) := (ℱ.mono (hu.trans hus) _ hE₁).inter hE₂
  have hY_sm_s : StronglyMeasurable[ℱ s] Y :=
    ((T₂.adjoint.comp T₁).continuous.comp_stronglyMeasurable
      ((hW.stronglyAdapted.stronglyMeasurable_le hus).sub
        (hW.stronglyAdapted.stronglyMeasurable_le (hu.trans hus)))).indicator hE12_s
  have hind : IndepFun Y (W t - W s) P :=
    (IndepFun_iff_Indep _ _ _).2
      (indep_of_indep_of_le_left (hW.indep_sub hst).symm hY_sm_s.measurable.comap_le)
  have hY_lp : MemLp Y 2 P := by
    have h1 : MemLp (fun ω ↦ (T₂.adjoint.comp T₁) (W u₂ ω - W u₁ ω)) 2 P := by
      convert (hW.memLp_sub hu).continuousLinearMap_comp (T₂.adjoint.comp T₁) using 1
    exact h1.indicator (ℱ.le s _ hE12_s).nullMeasurableSet
  have hbilin := hind.integral_bilin (hY_lp.integrable one_le_two)
    ((hW.memLp_sub hst).integrable one_le_two) (innerSL ℝ)
  change ∫ ω, ⟪Y ω, W t ω - W s ω⟫_ℝ ∂P = ⟪∫ ω, Y ω ∂P, ∫ ω, (W t ω - W s ω) ∂P⟫_ℝ at hbilin
  rw [hbilin, hW.integral_sub_eq_zero hst, inner_zero_right]

/-- **Pairwise $L^2(\Omega; H)$ cell orthogonality**: for a grid $\tau$ nondecreasing on
$\{0, \dots, n\}$ and simple predictable steps $\Phi_j, \Phi_k$ with $j < k < n$,
$\mathbb{E}[\langle \Phi_j \Delta W_j, \Phi_k \Delta W_k \rangle_H] = 0$. -/
theorem integral_inner_step_sub_eq_zero {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {Φ : ℕ → Ω → (U →L[ℝ] H)} {j k : ℕ} (hjk : j < k) (hk : k < n)
    (hΦj : IsSimplePredictableStep ℱ (τ j) (Φ j))
    (hΦk : IsSimplePredictableStep ℱ (τ k) (Φ k)) :
    ∫ ω, ⟪Φ j ω (W (τ (j + 1)) ω - W (τ j) ω),
      Φ k ω (W (τ (k + 1)) ω - W (τ k) ω)⟫_ℝ ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hj_step : τ j ≤ τ (j + 1) := hτ (Set.mem_Iic.mpr (hjk.trans hk).le)
    (Set.mem_Iic.mpr (Nat.succ_le_of_lt (hjk.trans hk))) (Nat.le_succ j)
  have hjk_ord : τ (j + 1) ≤ τ k := hτ (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hjk).trans hk.le))
    (Set.mem_Iic.mpr hk.le) (Nat.succ_le_of_lt hjk)
  have hk_step : τ k ≤ τ (k + 1) := hτ (Set.mem_Iic.mpr hk.le)
    (Set.mem_Iic.mpr (Nat.succ_le_of_lt hk)) (Nat.le_succ k)
  obtain ⟨mj, Ej, Tj, hEj, _, hrepj⟩ := hΦj
  obtain ⟨mk, Ek, Tk, hEk, _, hrepk⟩ := hΦk
  have hpt (ω : Ω) :
      ⟪Φ j ω (W (τ (j + 1)) ω - W (τ j) ω), Φ k ω (W (τ (k + 1)) ω - W (τ k) ω)⟫_ℝ =
        ∑ a : Fin mj, ∑ b : Fin mk,
          ⟪((Ej a).indicator (fun _ ↦ Tj a) ω) (W (τ (j + 1)) ω - W (τ j) ω),
            ((Ek b).indicator (fun _ ↦ Tk b) ω) (W (τ (k + 1)) ω - W (τ k) ω)⟫_ℝ := by
    rw [hrepj ω, hrepk ω, sum_apply, sum_apply, sum_inner]
    exact sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  simp_rw [hpt]
  have hint (a : Fin mj) (b : Fin mk) :
      Integrable (fun ω ↦
        ⟪((Ej a).indicator (fun _ ↦ Tj a) ω) (W (τ (j + 1)) ω - W (τ j) ω),
          ((Ek b).indicator (fun _ ↦ Tk b) ω) (W (τ (k + 1)) ω - W (τ k) ω)⟫_ℝ) P :=
    (hW.memLp_indicator_clm_sub hj_step (hEj a) (Tj a)).integrable_inner
      (hW.memLp_indicator_clm_sub hk_step (hEk b) (Tk b))
  rw [integral_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun b _ ↦ hint a b]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum univ fun b _ ↦ hint a b]
  exact sum_eq_zero fun b _ ↦
    hW.integral_inner_indicator_sub_eq_zero hj_step hjk_ord hk_step (hEj a) (hEk b) (Tj a) (Tk b)

/-- Under $\langle Q u, u \rangle_U = \Vert G^* u \Vert_{U_0}^2$ and $s < t$, every simple
predictable step integrand $\Psi$ at time $s$ has pointwise finite Hilbert–Schmidt energy
$\mathcal{E}_{\mathrm{HS}}(\Psi(\omega) G) < \infty$ for all $\omega \in \Omega$. -/
theorem hilbertSchmidtEnergy_step_comp_ne_top
    {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U} {W : ℝ≥0 → Ω → U} {P : Measure Ω}
    (hW : IsFilteredQWiener ℱ Q W P) {G : U₀ →L[ℝ] U}
    (hG : ∀ u : U, ⟪Q u, u⟫_ℝ = ‖G.adjoint u‖ ^ 2)
    {s t : ℝ≥0} (hst : s < t) {Ψ : Ω → (U →L[ℝ] H)} (hΨ : IsSimplePredictableStep ℱ s Ψ)
    {κ : Type*} (g : HilbertBasis κ ℝ U₀) (ω : Ω) :
    (Ψ ω ∘L G).hilbertSchmidtEnergy g ≠ ∞ := by
  obtain ⟨m, E, T, _, hdisj, hrep⟩ := hΨ
  by_cases hex : ∃ a : Fin m, ω ∈ E a
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [eq_of_mem_pairwise_disjoint hdisj hrep ha₀]
    exact hW.hilbertSchmidtEnergy_comp_ne_top (T a₀) hG hst g
  · push Not at hex
    have hΨ0 : Ψ ω = 0 := (hrep ω).trans (sum_eq_zero fun a _ ↦ by simp [hex a])
    simp [hΨ0]

private lemma integral_norm_step_sub_sq {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {G : U₀ →L[ℝ] U} (hG : ∀ u : U, ⟪Q u, u⟫_ℝ = ‖G.adjoint u‖ ^ 2)
    {s t : ℝ≥0} (hst : s ≤ t) {Ψ : Ω → (U →L[ℝ] H)} (hΨ : IsSimplePredictableStep ℱ s Ψ) :
    ∫ ω, ‖Ψ ω (W t ω - W s ω)‖ ^ 2 ∂P =
      ((t : ℝ) - s) * ∫ ω, (Ψ ω ∘L G).hilbertSchmidtNorm ^ 2 ∂P := by
  have := hW.isProbabilityMeasure
  obtain ⟨m, E, T, hE, hdisj, hrep⟩ := hΨ
  have hpt_val (ω : Ω) : ‖Ψ ω (W t ω - W s ω)‖ ^ 2 =
      ∑ a : Fin m, (E a).indicator (1 : Ω → ℝ) ω * ‖T a (W t ω - W s ω)‖ ^ 2 :=
    step_eval_of_pairwise_disjoint hdisj hrep
      (fun S : U →L[ℝ] H ↦ ‖S (W t ω - W s ω)‖ ^ 2) (by simp) ω
  have hpt_hs (ω : Ω) : (Ψ ω ∘L G).hilbertSchmidtNorm ^ 2 =
      ∑ a : Fin m, (E a).indicator (1 : Ω → ℝ) ω * (T a ∘L G).hilbertSchmidtNorm ^ 2 :=
    step_eval_of_pairwise_disjoint hdisj hrep
      (fun S : U →L[ℝ] H ↦ (S ∘L G).hilbertSchmidtNorm ^ 2) (by simp) ω
  simp_rw [hpt_val, hpt_hs]
  have hint_lhs (a : Fin m) :
      Integrable (fun ω ↦ (E a).indicator (1 : Ω → ℝ) ω * ‖T a (W t ω - W s ω)‖ ^ 2) P := by
    have hlp : MemLp (fun ω ↦ T a (W t ω - W s ω)) 2 P := by
      convert (hW.memLp_sub hst).continuousLinearMap_comp (T a) using 1
    have hTΔ := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
    have heq : (fun ω ↦ (E a).indicator (1 : Ω → ℝ) ω * ‖T a (W t ω - W s ω)‖ ^ 2) =
        (E a).indicator (fun ω ↦ ‖T a (W t ω - W s ω)‖ ^ 2) := by
      ext ω; by_cases hω : ω ∈ E a <;> simp [hω]
    rw [heq]; exact hTΔ.indicator (ℱ.le s _ (hE a))
  have hint_rhs (a : Fin m) :
      Integrable (fun ω ↦ (E a).indicator (1 : Ω → ℝ) ω * (T a ∘L G).hilbertSchmidtNorm ^ 2) P :=
    ((integrable_const (1 : ℝ)).indicator (ℱ.le s _ (hE a))).mul_const _
  rw [integral_finsetSum univ fun a _ ↦ hint_lhs a,
    integral_finsetSum univ fun a _ ↦ hint_rhs a, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  have hEm : MeasurableSet (E a) := ℱ.le s _ (hE a)
  have hind_sq :
      IndepFun ((E a).indicator (1 : Ω → ℝ)) (fun ω ↦ ‖T a (W t ω - W s ω)‖ ^ 2) P :=
    ((hW.indep_sub hst).symm.indicator_indepFun 1 (hE a)).comp
      measurable_id (((T a).continuous.norm.pow 2).measurable)
  have hsm_sq : StronglyMeasurable (fun ω ↦ ‖T a (W t ω - W s ω)‖ ^ 2) :=
    ((T a).continuous.norm.pow 2).comp_stronglyMeasurable hW.stronglyMeasurable_sub
  rw [hind_sq.integral_fun_mul_eq_mul_integral
    ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hEm).aestronglyMeasurable
    hsm_sq.aestronglyMeasurable,
    hW.integral_norm_comp_sub_sq (T a) hG hst, integral_mul_const]
  ring

/-- **Elementary Hilbert-space Itô isometry**: under
$\langle Q u, u \rangle_U = \Vert G^* u \Vert_{U_0}^2$, for a nondecreasing grid $\tau$ and
simple predictable steps $\Phi_k$ at $\tau_k$,
$\mathbb{E}[\Vert I_\tau(\Phi, W) \Vert_H^2] =
\sum_{k=0}^{n-1} (\tau_{k+1} - \tau_k)\,\mathbb{E}[\Vert \Phi_k G \Vert_{\mathrm{HS}}^2]$. -/
theorem integral_norm_elementaryStochasticIntegral_sq {ℱ : Filtration ℝ≥0 mΩ} {Q : U →L[ℝ] U}
    {W : ℝ≥0 → Ω → U} {P : Measure Ω} (hW : IsFilteredQWiener ℱ Q W P)
    {G : U₀ →L[ℝ] U} (hG : ∀ u : U, ⟪Q u, u⟫_ℝ = ‖G.adjoint u‖ ^ 2)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    {Φ : ℕ → Ω → (U →L[ℝ] H)} (hΦ : ∀ k < n, IsSimplePredictableStep ℱ (τ k) (Φ k)) :
    ∫ ω, ‖elementaryStochasticIntegral τ n Φ W ω‖ ^ 2 ∂P =
      ∑ k ∈ range n, ((τ (k + 1) : ℝ) - τ k) * ∫ ω, (Φ k ω ∘L G).hilbertSchmidtNorm ^ 2 ∂P := by
  let Z : ℕ → Ω → H := fun k ω ↦ Φ k ω (W (τ (k + 1)) ω - W (τ k) ω)
  have hstep (k : ℕ) (hk : k < n) : τ k ≤ τ (k + 1) :=
    hτ (Set.mem_Iic.mpr hk.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hk)) (Nat.le_succ k)
  have hZ_lp (k : ℕ) (hk : k < n) : MemLp (Z k) 2 P := hW.memLp_step_sub (hstep k hk) (hΦ k hk)
  have hint_pair (j : ℕ) (hj : j ∈ range n) (k : ℕ) (hk : k ∈ range n) :
      Integrable (fun ω ↦ ⟪Z j ω, Z k ω⟫_ℝ) P :=
    (hZ_lp j (mem_range.mp hj)).integrable_inner (hZ_lp k (mem_range.mp hk))
  have horth : Set.Pairwise (range n : Set ℕ) fun j k ↦ ∫ ω, ⟪Z j ω, Z k ω⟫_ℝ ∂P = 0 := by
    intro j hj k hk hjk
    have hj_lt : j < n := mem_range.mp hj
    have hk_lt : k < n := mem_range.mp hk
    rcases hjk.lt_or_gt with hlt | hgt
    · exact hW.integral_inner_step_sub_eq_zero hτ hlt hk_lt (hΦ j hj_lt) (hΦ k hk_lt)
    · simp_rw [real_inner_comm (Z k _)]
      exact hW.integral_inner_step_sub_eq_zero hτ hgt hj_lt (hΦ k hk_lt) (hΦ j hj_lt)
  simp only [elementaryStochasticIntegral_apply]
  change ∫ ω, ‖∑ k ∈ range n, Z k ω‖ ^ 2 ∂P = _
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hint_pair horth]
  exact sum_congr rfl fun k hk ↦
    hW.integral_norm_step_sub_sq hG (hstep k (mem_range.mp hk)) (hΦ k (mem_range.mp hk))

end StepOrthogonalityAndIsometry

end IsFilteredQWiener

end ProbabilityTheory
