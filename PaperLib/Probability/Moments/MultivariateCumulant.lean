/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Multivariate Exponential Laplace Transforms, Cumulant Derivatives, and Tilting

Multivariate exponential Laplace transform `expLaplace` over the canonical exponential-integrability
domain `ProbabilityTheory.mvIntegrableExpSet`, non-degenerate cumulant domain `cumulantDomain`,
interior real analyticity ($C^\infty$) and moment/cumulant differentiation through third order for
`ProbabilityTheory.mvCgf` and `ProbabilityTheory.mvTilt`, Hölder convexity of `mvCgf`,
positive-definite Hessian equivalence under exponential-family identifiability, and planar
Rademacher positive and singular witnesses on `EuclideanSpace ℝ (Fin D)`.

## Main declarations

- `ProbabilityTheory.expLaplaceLIntegral`,
  `ProbabilityTheory.mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top`,
  `ProbabilityTheory.expLaplace`, `ProbabilityTheory.mvIntegrableExpSet_eq_univ_of_ae_norm_le`,
  `ProbabilityTheory.integrable_prod_exp_of_mem_interior_mvIntegrableExpSet`,
  `ProbabilityTheory.contDiffOn_expLaplace_interior`,
  `ProbabilityTheory.iteratedFDeriv_expLaplace_eq_integral`,
  `ProbabilityTheory.fderiv_expLaplace_eq_integral`,
  `ProbabilityTheory.coordinateDeriv_expLaplace_eq_integral`.
- `ProbabilityTheory.cumulantDomain`, `ProbabilityTheory.mvCgf_eq_log_expLaplace`,
  `ProbabilityTheory.mvTilt_eq_withDensity`,
  `ProbabilityTheory.isProbabilityMeasure_mvTilt_of_mem_cumulantDomain`,
  `ProbabilityTheory.convex_cumulantDomain`, `ProbabilityTheory.convexOn_mvCgf`,
  `ProbabilityTheory.contDiffOn_mvCgf_interior`, `ProbabilityTheory.fderiv_mvCgf_eq_integral`,
  `ProbabilityTheory.hasGradientAt_mvCgf`, `ProbabilityTheory.fderiv_two_mvCgf_eq_cov`,
  `ProbabilityTheory.coordinateDeriv_three_mvCgf_eq_centralMoment`.
- `ProbabilityTheory.posDef_hessian_mvCgf_of_injective`,
  `ProbabilityTheory.posDef_hessianMatrix_mvCgf_of_injective`,
  `ProbabilityTheory.injOn_mvTilt_interior_iff_posDef_hessian`.
- `ProbabilityTheory.rademacherSquareMeasure`, `ProbabilityTheory.diagonalRademacherMeasure`.

## References

* Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized
  posteriors*, arXiv:1907.09611 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Nat NNReal ProbabilityTheory
  RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Multivariate exponential Laplace transform and natural domain -/

section ExpLaplaceBasic

variable {D : ℕ}

/-- Extended-nonnegative multivariate exponential Laplace transform
$\widetilde{G}_\mu(\theta) = \int_{\mathbb{R}^D} \exp\langle \theta, x \rangle\,\mathrm{d}\mu(x)$.
-/
noncomputable def expLaplaceLIntegral (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.expLaplaceLIntegral`. -/
theorem expLaplaceLIntegral_def (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ : EuclideanSpace ℝ (Fin D)) :
    expLaplaceLIntegral μ θ = ∫⁻ x, ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) ∂μ := rfl

@[simp, grind =]
theorem expLaplaceLIntegral_zero_measure (θ : EuclideanSpace ℝ (Fin D)) :
    expLaplaceLIntegral (0 : Measure (EuclideanSpace ℝ (Fin D))) θ = 0 := by
  simp [expLaplaceLIntegral]

@[simp, grind =]
theorem expLaplaceLIntegral_zero_right (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    expLaplaceLIntegral μ 0 = μ Set.univ := by simp [expLaplaceLIntegral]

/-- `expLaplaceLIntegral μ θ = 0` holds if and only if $\mu = 0$. -/
@[simp, grind =]
theorem expLaplaceLIntegral_eq_zero_iff {μ : Measure (EuclideanSpace ℝ (Fin D))}
    {θ : EuclideanSpace ℝ (Fin D)} : expLaplaceLIntegral μ θ = 0 ↔ μ = 0 := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin D) ↦ ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) := by
    fun_prop
  rw [expLaplaceLIntegral, lintegral_eq_zero_iff hm]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [Filter.EventuallyEq]⟩
  have huniv : μ {x : EuclideanSpace ℝ (Fin D) |
      ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) ≠ 0} = 0 := h
  have hset : {x : EuclideanSpace ℝ (Fin D) |
      ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rwa [hset, Measure.measure_univ_eq_zero] at huniv

/-- Membership $\theta \in \mathrm{mvIntegrableExpSet}\,\mu$ iff
`expLaplaceLIntegral μ θ ≠ ⊤`. -/
theorem mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top
    {μ : Measure (EuclideanSpace ℝ (Fin D))} {θ : EuclideanSpace ℝ (Fin D)} :
    θ ∈ mvIntegrableExpSet μ ↔ expLaplaceLIntegral μ θ ≠ ⊤ := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦ Real.exp ⟪θ, x⟫_ℝ := by fun_prop
  rw [mem_mvIntegrableExpSet_iff, expLaplaceLIntegral, Integrable,
    and_iff_right hcont.aestronglyMeasurable, HasFiniteIntegral, lt_top_iff_ne_top]
  have heq : (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖Real.exp ⟪θ, x⟫_ℝ‖ₑ) =
      fun x ↦ ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) := by
    ext x; rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [heq]

/-- Real-valued multivariate exponential Laplace transform
$G_\mu(\theta) = (\widetilde{G}_\mu(\theta)).\mathrm{toReal}$. -/
noncomputable def expLaplace (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ := (expLaplaceLIntegral μ θ).toReal

/-- Definitional unfolding of `ProbabilityTheory.expLaplace`. -/
theorem expLaplace_def (μ : Measure (EuclideanSpace ℝ (Fin D))) (θ : EuclideanSpace ℝ (Fin D)) :
    expLaplace μ θ = (expLaplaceLIntegral μ θ).toReal := rfl

@[simp, grind =]
theorem expLaplace_zero_measure (θ : EuclideanSpace ℝ (Fin D)) :
    expLaplace (0 : Measure (EuclideanSpace ℝ (Fin D))) θ = 0 := by simp [expLaplace]

@[simp, grind =]
theorem expLaplace_zero_right (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    expLaplace μ 0 = μ.real Set.univ := by simp [expLaplace, Measure.real]

theorem expLaplace_nonneg (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ : EuclideanSpace ℝ (Fin D)) : 0 ≤ expLaplace μ θ := ENNReal.toReal_nonneg

/-- `expLaplace μ θ` coincides everywhere with $\int \exp\langle \theta, x \rangle\,\mathrm{d}\mu$.
-/
theorem expLaplace_eq_integral (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ : EuclideanSpace ℝ (Fin D)) : expLaplace μ θ = ∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ := by
  by_cases hθ : θ ∈ mvIntegrableExpSet μ
  · have hint := mem_mvIntegrableExpSet_iff.mp hθ
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hint.aestronglyMeasurable, ← expLaplaceLIntegral_def, ← expLaplace_def]
  · have hnot : ¬ Integrable (fun x ↦ Real.exp ⟪θ, x⟫_ℝ) μ := mt mem_mvIntegrableExpSet_iff.mpr hθ
    have htop : expLaplaceLIntegral μ θ = ⊤ :=
      not_not.mp (mt mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top.mpr hθ)
    rw [expLaplace_def, htop, ENNReal.toReal_top, integral_undef hnot]

/-- On `mvIntegrableExpSet μ`, `ENNReal.ofReal (expLaplace μ θ) = expLaplaceLIntegral μ θ`. -/
theorem ofReal_expLaplace {μ : Measure (EuclideanSpace ℝ (Fin D))}
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ∈ mvIntegrableExpSet μ) :
    ENNReal.ofReal (expLaplace μ θ) = expLaplaceLIntegral μ θ :=
  ENNReal.ofReal_toReal (mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top.mp hθ)

/-- For $\mu \neq 0$ and $\theta \in \mathrm{mvIntegrableExpSet}\,\mu$, `0 < expLaplace μ θ`. -/
theorem expLaplace_pos {μ : Measure (EuclideanSpace ℝ (Fin D))} (hμ : μ ≠ 0)
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ∈ mvIntegrableExpSet μ) : 0 < expLaplace μ θ :=
  ENNReal.toReal_pos (expLaplaceLIntegral_eq_zero_iff.not.mpr hμ)
    (mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top.mp hθ)

/-- Every finite measure supported almost everywhere inside $\|x\| \le M$ has
`mvIntegrableExpSet μ = Set.univ`. -/
theorem mvIntegrableExpSet_eq_univ_of_ae_norm_le {μ : Measure (EuclideanSpace ℝ (Fin D))}
    [IsFiniteMeasure μ] {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖x‖ ≤ M) : mvIntegrableExpSet μ = Set.univ := by
  ext θ; simp only [Set.mem_univ, iff_true, mem_mvIntegrableExpSet_iff]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦ Real.exp ⟪θ, x⟫_ℝ := by fun_prop
  refine (integrable_const (Real.exp (‖θ‖ * max M 0))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hM] with x hx; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((real_inner_le_norm θ x).trans
    (mul_le_mul_of_nonneg_left (hx.trans (le_max_left M 0)) (norm_nonneg θ)))

end ExpLaplaceBasic

/-! ### Interior polynomial-exponential integrability and analytic differentiation -/

section ExpLaplaceSmooth

variable {D : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin D))} {θ θ₀ : EuclideanSpace ℝ (Fin D)}

private lemma norm_le_sum_abs_euclidean (x : EuclideanSpace ℝ (Fin D)) :
    ‖x‖ ≤ ∑ r : Fin D, |x r| := by
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_; rw [sq, Finset.sum_mul]
  calc ∑ r : Fin D, ‖x r‖ ^ 2
      = ∑ r : Fin D, |x r| * |x r| := Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq]
    _ ≤ ∑ r : Fin D, |x r| * ∑ s : Fin D, |x s| :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun s ↦ |x s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r))
          (abs_nonneg _)

/-- At any $\theta_0 \in \mathrm{int}(\mathcal{S}_\mu)$, there exists $\delta > 0$ with
$B(\theta_0, \delta) \subseteq \mathrm{int}(\mathcal{S}_\mu)$ and
$\exp(\langle \theta_0, x \rangle + \delta \|x\|) \in L^1(\mu)$. -/
theorem exists_pos_integrable_exp_add_norm_of_mem_interior
    (hθ₀ : θ₀ ∈ interior (mvIntegrableExpSet μ)) :
    ∃ δ > 0, Metric.ball θ₀ δ ⊆ interior (mvIntegrableExpSet μ) ∧
      Integrable (fun x ↦ Real.exp (⟪θ₀, x⟫_ℝ + δ * ‖x‖)) μ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀
  let δ : ℝ := ε / (2 * (Real.sqrt D + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, (Metric.ball_subset_ball (div_lt_self hε
    (by have := Real.sqrt_nonneg D; linarith)).le).trans hball, ?_⟩
  let u : (Fin D → Bool) → EuclideanSpace ℝ (Fin D) :=
    fun σ ↦ WithLp.toLp 2 (fun r ↦ if σ r then (1 : ℝ) else -1)
  have hu_norm : ∀ σ : Fin D → Bool, ‖u σ‖ = Real.sqrt D := fun σ ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∀ r : Fin D, ‖u σ r‖ ^ 2 = 1 := fun r ↦ by dsimp [u]; cases σ r <;> norm_num
    simp_rw [Real.norm_eq_abs, sq_abs] at hsq; simp [hsq]
  have hu_int : ∀ σ : Fin D → Bool,
      Integrable (fun x ↦ Real.exp ⟪θ₀ + δ • u σ, x⟫_ℝ) μ := fun σ ↦ by
    apply mem_mvIntegrableExpSet_iff.mp (interior_subset (hball ?_))
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ.le, hu_norm]
    calc δ * Real.sqrt D ≤ δ * (Real.sqrt D + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp
      _ < ε := half_lt_self hε
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦ Real.exp (⟪θ₀, x⟫_ℝ + δ * ‖x‖) := by
    fun_prop
  refine (integrable_finsetSum Finset.univ fun σ _ ↦ hu_int σ).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  let σx : Fin D → Bool := fun r ↦ decide (0 ≤ x r)
  have hinner_σx : ⟪u σx, x⟫_ℝ = ∑ r : Fin D, |x r| := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [u, σx]
    rcases le_total 0 (x r) with hxr | hxr
    · simp [hxr, abs_of_nonneg hxr]
    · rcases eq_or_lt_of_le hxr with h0 | hneg
      · simp [h0]
      · simp [not_le.mpr hneg, abs_of_neg hneg]
  calc Real.exp (⟪θ₀, x⟫_ℝ + δ * ‖x‖)
      ≤ Real.exp (⟪θ₀, x⟫_ℝ + δ * ∑ r : Fin D, |x r|) := Real.exp_le_exp.mpr (add_le_add_right
          (mul_le_mul_of_nonneg_left (norm_le_sum_abs_euclidean x) hδ.le) _)
    _ = Real.exp ⟪θ₀ + δ • u σx, x⟫_ℝ := by
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_σx]
    _ ≤ ∑ σ : Fin D → Bool, Real.exp ⟪θ₀ + δ • u σ, x⟫_ℝ :=
        Finset.single_le_sum (f := fun σ ↦ Real.exp ⟪θ₀ + δ • u σ, x⟫_ℝ)
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σx)

/-- At $\theta \in \mathrm{int}(\mathcal{S}_\mu)$, $\|x\|^k \exp\langle \theta, x \rangle \in
L^1(\mu)$ for every $k \in \mathbb{N}$. -/
theorem integrable_norm_pow_mul_exp_of_mem_interior_mvIntegrableExpSet
    (hθ : θ ∈ interior (mvIntegrableExpSet μ)) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * Real.exp ⟪θ, x⟫_ℝ) μ := by
  obtain ⟨δ, hδ, -, hint⟩ := exists_pos_integrable_exp_add_norm_of_mem_interior hθ
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ k * Real.exp ⟪θ, x⟫_ℝ := by
    fun_prop
  refine (hint.const_mul ((k ! : ℝ) * δ⁻¹ ^ k)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le)]
  have hpow := Real.pow_div_factorial_le_exp (x := δ * ‖x‖) (mul_nonneg hδ.le (norm_nonneg x)) k
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
  have hle : ‖x‖ ^ k ≤ (k ! : ℝ) * δ⁻¹ ^ k * Real.exp (δ * ‖x‖) := by
    calc ‖x‖ ^ k = δ⁻¹ ^ k * (δ ^ k * ‖x‖ ^ k) := by
          rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k hδ.ne')]
      _ ≤ δ⁻¹ ^ k * (Real.exp (δ * ‖x‖) * (k ! : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (k ! : ℝ) * δ⁻¹ ^ k * Real.exp (δ * ‖x‖) := by ring
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq (by rw [Real.exp_add]; ring)

private lemma abs_prod_inner_le {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    |∏ r : Fin n, ⟪v r, x⟫_ℝ| ≤ (∏ r : Fin n, ‖v r‖) * ‖x‖ ^ n := by
  rw [Finset.abs_prod]
  calc ∏ r : Fin n, |⟪v r, x⟫_ℝ|
      ≤ ∏ r : Fin n, (‖v r‖ * ‖x‖) := by gcongr with r; exact abs_real_inner_le_norm (v r) x
    _ = (∏ r : Fin n, ‖v r‖) * ‖x‖ ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_prod_inner_mul_exp (hθ : θ ∈ interior (mvIntegrableExpSet μ)) {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin D)) :
    Integrable (fun x ↦ (∏ r : Fin n, ⟪v r, x⟫_ℝ) * Real.exp ⟪θ, x⟫_ℝ) μ := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦
      (∏ r : Fin n, ⟪v r, x⟫_ℝ) * Real.exp ⟪θ, x⟫_ℝ := by fun_prop
  refine ((integrable_norm_pow_mul_exp_of_mem_interior_mvIntegrableExpSet hθ n).const_mul
    (∏ r : Fin n, ‖v r‖)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (abs_prod_inner_le v x) (Real.exp_pos _).le).trans_eq
    (mul_assoc _ _ _)

/-- At every $\theta \in \mathrm{int}(\mathcal{S}_\mu)$ and for every coordinate word
`js : List (Fin D)`, $x \mapsto \bigl(\prod_r x_{j_r}\bigr)\exp\langle \theta, x \rangle \in
L^1(\mu)$. -/
theorem integrable_prod_exp_of_mem_interior_mvIntegrableExpSet
    (hθ : θ ∈ interior (mvIntegrableExpSet μ)) (js : List (Fin D)) :
    Integrable (fun x ↦ (∏ r : Fin js.length, x (js.get r)) * Real.exp ⟪θ, x⟫_ℝ) μ := by
  simpa [EuclideanSpace.inner_single_left] using
    integrable_prod_inner_mul_exp hθ (fun r : Fin js.length ↦ EuclideanSpace.single (js.get r) 1)

private noncomputable def expLaplaceSeriesTerm
    (hθ₀ : θ₀ ∈ interior (mvIntegrableExpSet μ)) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin D)) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ (n ! : ℝ)⁻¹ * ∫ x, (∏ r : Fin n, ⟪v r, x⟫_ℝ) * Real.exp ⟪θ₀, x⟫_ℝ ∂μ
      map_update_add' := fun {hdec} m i a b ↦ by
        rw [← mul_add, ← integral_add (integrable_prod_inner_mul_exp hθ₀ (Function.update m i a))
          (integrable_prod_inner_mul_exp hθ₀ (Function.update m i b))]
        congr 1; congr 1 with x; rw [← add_mul]; congr 1
        let M := (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap
          fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D)) x).toLinearMap
        have hM : ∀ w : Fin n → EuclideanSpace ℝ (Fin D), M w = ∏ r : Fin n, ⟪w r, x⟫_ℝ :=
          fun w ↦ by simp [M, real_inner_comm]
        rw [← hM, ← hM, ← hM, M.map_update_add]
      map_update_smul' := fun {hdec} m i c a ↦ by
        simp only [smul_eq_mul]
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]; congr 1 with x
        let M := (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap
          fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D)) x).toLinearMap
        have hM : ∀ w : Fin n → EuclideanSpace ℝ (Fin D), M w = ∏ r : Fin n, ⟪w r, x⟫_ℝ :=
          fun w ↦ by simp [M, real_inner_comm]
        rw [← hM, ← hM, M.map_update_smul, smul_eq_mul]; ring }
    ((n ! : ℝ)⁻¹ * ∫ x, ‖x‖ ^ n * Real.exp ⟪θ₀, x⟫_ℝ ∂μ)
    (fun v ↦ by
      change |(n ! : ℝ)⁻¹ * ∫ x, (∏ r : Fin n, ⟪v r, x⟫_ℝ) * Real.exp ⟪θ₀, x⟫_ℝ ∂μ| ≤ _
      rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
        (integrable_prod_inner_mul_exp hθ₀ v).norm
        ((integrable_norm_pow_mul_exp_of_mem_interior_mvIntegrableExpSet hθ₀ n).const_mul _)
        (ae_of_all _ fun x ↦ ?_)).trans_eq (by rw [integral_const_mul, mul_comm]))
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_prod_inner_le v x) (Real.exp_pos _).le)

private theorem hasFPowerSeriesAt_expLaplace_of_mem_interior
    (hθ₀ : θ₀ ∈ interior (mvIntegrableExpSet μ)) :
    HasFPowerSeriesAt (expLaplace μ) (fun n ↦ expLaplaceSeriesTerm hθ₀ n) θ₀ := by
  obtain ⟨δ, hδ, -, hint⟩ := exists_pos_integrable_exp_add_norm_of_mem_interior hθ₀
  let rnn : ℝ≥0 := ⟨δ, hδ.le⟩
  refine ⟨(rnn : ℝ≥0∞), ⟨?_, ENNReal.coe_pos.mpr hδ, ?_⟩⟩
  · refine FormalMultilinearSeries.le_radius_of_bound (p := fun n ↦ expLaplaceSeriesTerm hθ₀ n)
      (∫ x, Real.exp (⟪θ₀, x⟫_ℝ + δ * ‖x‖) ∂μ) (r := rnn) fun n ↦ ?_
    have hC_nn : 0 ≤ (n ! : ℝ)⁻¹ * ∫ x, ‖x‖ ^ n * Real.exp ⟪θ₀, x⟫_ℝ ∂μ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg x) n) (Real.exp_pos _).le)
    calc ‖expLaplaceSeriesTerm hθ₀ n‖ * (rnn : ℝ) ^ n
        ≤ ((n ! : ℝ)⁻¹ * ∫ x, ‖x‖ ^ n * Real.exp ⟪θ₀, x⟫_ℝ ∂μ) * δ ^ n :=
          mul_le_mul_of_nonneg_right (MultilinearMap.mkContinuous_norm_le _ hC_nn _)
            (pow_nonneg hδ.le n)
      _ = ∫ x, ((δ * ‖x‖) ^ n / (n ! : ℝ)) * Real.exp ⟪θ₀, x⟫_ℝ ∂μ := by
          rw [← integral_const_mul, ← integral_mul_const]; congr 1 with x; rw [mul_pow]; ring
      _ ≤ ∫ x, Real.exp (⟪θ₀, x⟫_ℝ + δ * ‖x‖) ∂μ := by
          have h_eq : (fun x : EuclideanSpace ℝ (Fin D) ↦
              ((δ * ‖x‖) ^ n / (n ! : ℝ)) * Real.exp ⟪θ₀, x⟫_ℝ) =
              fun x ↦ (δ ^ n / (n ! : ℝ)) * (‖x‖ ^ n * Real.exp ⟪θ₀, x⟫_ℝ) := by
            ext x; rw [mul_pow]; ring
          refine integral_mono_ae (by rw [h_eq]; exact
            (integrable_norm_pow_mul_exp_of_mem_interior_mvIntegrableExpSet hθ₀ n).const_mul _)
            hint (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [Real.exp_add, mul_comm (Real.exp ⟪θ₀, x⟫_ℝ)]
          exact mul_le_mul_of_nonneg_right
            (Real.pow_div_factorial_le_exp (x := δ * ‖x‖) (mul_nonneg hδ.le (norm_nonneg x)) n)
            (Real.exp_pos _).le
  · intro y hy
    have hy_norm : ‖y‖ < δ := NNReal.coe_lt_coe.mp (by
      rwa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hy)
    rw [expLaplace_eq_integral]
    let F : ℕ → EuclideanSpace ℝ (Fin D) → ℝ :=
      fun n x ↦ (⟪y, x⟫_ℝ ^ n / (n ! : ℝ)) * Real.exp ⟪θ₀, x⟫_ℝ
    let bound : ℕ → EuclideanSpace ℝ (Fin D) → ℝ :=
      fun n x ↦ ((‖y‖ * ‖x‖) ^ n / (n ! : ℝ)) * Real.exp ⟪θ₀, x⟫_ℝ
    have hexp_sum (z : ℝ) : HasSum (fun n : ℕ ↦ z ^ n / (n ! : ℝ)) (Real.exp z) := by
      convert (NormedSpace.expSeries_div_summable z).hasSum
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hterm_eq : (fun n : ℕ ↦ expLaplaceSeriesTerm hθ₀ n fun _ : Fin n ↦ y) =
        fun n ↦ ∫ x, F n x ∂μ := by
      ext n; change (n ! : ℝ)⁻¹ * ∫ x, (∏ _ : Fin n, ⟪y, x⟫_ℝ) * Real.exp ⟪θ₀, x⟫_ℝ ∂μ = _
      rw [← integral_const_mul]; congr 1 with x
      simp [F, Finset.prod_const, div_eq_inv_mul, mul_assoc]
    rw [hterm_eq]
    refine hasSum_integral_of_dominated_convergence bound (fun n ↦ by fun_prop)
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ((hexp_sum (‖y‖ * ‖x‖)).mul_right (Real.exp ⟪θ₀, x⟫_ℝ)).summable) ?_
      (ae_of_all _ fun x ↦ ?_)
    · dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (a := (n ! : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos n)),
        abs_of_pos (Real.exp_pos _)]
      gcongr; exact abs_real_inner_le_norm y x
    · have htsum_eq : (fun x : EuclideanSpace ℝ (Fin D) ↦ ∑' n : ℕ, bound n x) =
          fun x ↦ Real.exp (⟪θ₀, x⟫_ℝ + ‖y‖ * ‖x‖) := by
        ext x; rw [((hexp_sum (‖y‖ * ‖x‖)).mul_right (Real.exp ⟪θ₀, x⟫_ℝ)).tsum_eq,
          ← Real.exp_add, add_comm]
      rw [htsum_eq]
      have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦
          Real.exp (⟪θ₀, x⟫_ℝ + ‖y‖ * ‖x‖) := by fun_prop
      refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        (add_le_add_right (mul_le_mul_of_nonneg_right hy_norm.le (norm_nonneg x)) _)
    · have h1 := (hexp_sum ⟪y, x⟫_ℝ).mul_right (Real.exp ⟪θ₀, x⟫_ℝ)
      rwa [← Real.exp_add, add_comm ⟪y, x⟫_ℝ, ← inner_add_left] at h1

/-- `expLaplace μ` is real analytic at every $\theta \in \mathrm{int}(\mathcal{S}_\mu)$. -/
theorem analyticAt_expLaplace_of_mem_interior (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    AnalyticAt ℝ (expLaplace μ) θ := (hasFPowerSeriesAt_expLaplace_of_mem_interior hθ).analyticAt

/-- `expLaplace μ` is real analytic on `interior (mvIntegrableExpSet μ)`. -/
theorem analyticOnNhd_expLaplace_interior (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    AnalyticOnNhd ℝ (expLaplace μ) (interior (mvIntegrableExpSet μ)) :=
  fun _ hθ ↦ analyticAt_expLaplace_of_mem_interior hθ

/-- `expLaplace μ` is smooth of order $k$ at every $\theta \in \mathrm{int}(\mathcal{S}_\mu)$. -/
theorem contDiffAt_expLaplace_of_mem_interior {k : WithTop ℕ∞}
    (hθ : θ ∈ interior (mvIntegrableExpSet μ)) : ContDiffAt ℝ k (expLaplace μ) θ :=
  (analyticAt_expLaplace_of_mem_interior hθ).contDiffAt

/-- On `interior (mvIntegrableExpSet μ)`, `expLaplace μ` is `ContDiffOn ℝ k` for every $k$. -/
theorem contDiffOn_expLaplace_interior (μ : Measure (EuclideanSpace ℝ (Fin D)))
    {k : WithTop ℕ∞} : ContDiffOn ℝ k (expLaplace μ) (interior (mvIntegrableExpSet μ)) :=
  (analyticOnNhd_expLaplace_interior μ).contDiffOn isOpen_interior.uniqueDiffOn

/-- Coordinate-free $n$-th Fréchet derivative of `expLaplace μ` on $\mathrm{int}(\mathcal{S}_\mu)$.
-/
theorem iteratedFDeriv_expLaplace_eq_integral (hθ : θ ∈ interior (mvIntegrableExpSet μ)) {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin D)) :
    iteratedFDeriv ℝ n (expLaplace μ) θ v =
      ∫ x, (∏ r : Fin n, ⟪v r, x⟫_ℝ) * Real.exp ⟪θ, x⟫_ℝ ∂μ := by
  obtain ⟨r, hr⟩ := hasFPowerSeriesAt_expLaplace_of_mem_interior hθ
  rw [hr.iteratedFDeriv_eq_sum_of_completeSpace v]
  have hperm : ∀ σ : Equiv.Perm (Fin n), expLaplaceSeriesTerm hθ n (fun i ↦ v (σ i)) =
      (n ! : ℝ)⁻¹ * ∫ x, (∏ r : Fin n, ⟪v r, x⟫_ℝ) * Real.exp ⟪θ, x⟫_ℝ ∂μ := fun σ ↦ by
    change (n ! : ℝ)⁻¹ * ∫ x, (∏ i : Fin n, ⟪v (σ i), x⟫_ℝ) * Real.exp ⟪θ, x⟫_ℝ ∂μ = _
    congr 1; congr 1 with x; rw [Equiv.prod_comp σ (fun r ↦ ⟪v r, x⟫_ℝ)]
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Coordinate-free first Fréchet derivative of `expLaplace μ` on $\mathrm{int}(\mathcal{S}_\mu)$.
-/
theorem fderiv_expLaplace_eq_integral (hθ : θ ∈ interior (mvIntegrableExpSet μ))
    (v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (expLaplace μ) θ v = ∫ x, ⟪v, x⟫_ℝ * Real.exp ⟪θ, x⟫_ℝ ∂μ := by
  simpa only [iteratedFDeriv_one_apply, Fin.prod_univ_one] using
    iteratedFDeriv_expLaplace_eq_integral hθ (fun _ : Fin 1 ↦ v)

private lemma coordinateDeriv_eq_iteratedFDeriv_of_analyticOnNhd
    {U : Set (EuclideanSpace ℝ (Fin D))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (js : List (Fin D)) (hθ : θ ∈ U) :
    TauCeti.coordinateDeriv js f θ =
      iteratedFDeriv ℝ js.length f θ (fun r ↦ EuclideanSpace.single (js.get r) 1) := by
  induction js generalizing θ with
  | nil => simp
  | cons j js ih =>
    have hev : TauCeti.coordinateDeriv js f =ᶠ[𝓝 θ]
        fun y ↦ iteratedFDeriv ℝ js.length f y (fun r ↦ EuclideanSpace.single (js.get r) 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hθ) fun y hy ↦ ih hy
    have hd := ((hf θ hθ).contDiffAt (n := (js.length + 1 : ℕ))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self _)
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hd]
    exact (iteratedFDeriv_succ_apply_left
      (fun r ↦ EuclideanSpace.single ((j :: js).get r) 1)).symm

/-- Iterated coordinate derivative under the integral sign for `expLaplace μ`. -/
theorem coordinateDeriv_expLaplace_eq_integral (hθ : θ ∈ interior (mvIntegrableExpSet μ))
    (js : List (Fin D)) : TauCeti.coordinateDeriv js (expLaplace μ) θ =
      ∫ x, (∏ r : Fin js.length, x (js.get r)) * Real.exp ⟪θ, x⟫_ℝ ∂μ := by
  rw [coordinateDeriv_eq_iteratedFDeriv_of_analyticOnNhd isOpen_interior
    (analyticOnNhd_expLaplace_interior μ) js hθ, iteratedFDeriv_expLaplace_eq_integral hθ]
  congr 1 with x; simp [EuclideanSpace.inner_single_left]

end ExpLaplaceSmooth

/-! ### Non-degenerate cumulant domain, Hölder convexity, and tilted cumulants -/

section CumulantAndTilted

variable {D : ℕ}

/-- Cumulant parameter domain $\Theta_\mu = \{\theta \in \mathbb{R}^D :
\mu \neq 0 \wedge \theta \in \mathrm{mvIntegrableExpSet}\,\mu\}$. -/
def cumulantDomain (μ : Measure (EuclideanSpace ℝ (Fin D))) : Set (EuclideanSpace ℝ (Fin D)) :=
  {θ | μ ≠ 0 ∧ θ ∈ mvIntegrableExpSet μ}

/-- Definitional unfolding of `ProbabilityTheory.cumulantDomain`. -/
theorem cumulantDomain_def (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    cumulantDomain μ = {θ | μ ≠ 0 ∧ θ ∈ mvIntegrableExpSet μ} := rfl

@[simp, grind =]
theorem mem_cumulantDomain_iff {μ : Measure (EuclideanSpace ℝ (Fin D))}
    {θ : EuclideanSpace ℝ (Fin D)} :
    θ ∈ cumulantDomain μ ↔ μ ≠ 0 ∧ θ ∈ mvIntegrableExpSet μ := Iff.rfl

/-- Characterization of `cumulantDomain μ` via extended-nonnegative `expLaplaceLIntegral`. -/
theorem mem_cumulantDomain_iff_expLaplaceLIntegral {μ : Measure (EuclideanSpace ℝ (Fin D))}
    {θ : EuclideanSpace ℝ (Fin D)} :
    θ ∈ cumulantDomain μ ↔ expLaplaceLIntegral μ θ ≠ 0 ∧ expLaplaceLIntegral μ θ ≠ ⊤ := by
  simp only [mem_cumulantDomain_iff, ne_eq, expLaplaceLIntegral_eq_zero_iff,
    mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top]

@[simp, grind =]
theorem cumulantDomain_zero_measure :
    cumulantDomain (0 : Measure (EuclideanSpace ℝ (Fin D))) = ∅ := by ext θ; simp

theorem ne_zero_of_mem_cumulantDomain {μ : Measure (EuclideanSpace ℝ (Fin D))}
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ∈ cumulantDomain μ) : μ ≠ 0 := hθ.1

theorem mem_mvIntegrableExpSet_of_mem_cumulantDomain {μ : Measure (EuclideanSpace ℝ (Fin D))}
    {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ∈ cumulantDomain μ) :
    θ ∈ mvIntegrableExpSet μ := hθ.2

theorem cumulantDomain_subset_mvIntegrableExpSet (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    cumulantDomain μ ⊆ mvIntegrableExpSet μ := fun _ hθ ↦ hθ.2

section CumulantImplicit

variable {μ : Measure (EuclideanSpace ℝ (Fin D))} {θ : EuclideanSpace ℝ (Fin D)}

/-- Whenever $\mu \neq 0$, `cumulantDomain μ = mvIntegrableExpSet μ`. -/
theorem cumulantDomain_eq_mvIntegrableExpSet_of_ne_zero (hμ : μ ≠ 0) :
    cumulantDomain μ = mvIntegrableExpSet μ := by ext; simp [hμ]

theorem cumulantDomain_eq_mvIntegrableExpSet (μ : Measure (EuclideanSpace ℝ (Fin D))) [NeZero μ] :
    cumulantDomain μ = mvIntegrableExpSet μ :=
  cumulantDomain_eq_mvIntegrableExpSet_of_ne_zero (NeZero.ne μ)

/-- For any finite measure $\mu$, `cumulantDomain μ = ∅ ↔ μ = 0`. -/
theorem cumulantDomain_eq_empty_iff [IsFiniteMeasure μ] : cumulantDomain μ = ∅ ↔ μ = 0 := by
  refine ⟨fun hemp ↦ ?_, fun h ↦ h ▸ cumulantDomain_zero_measure⟩
  by_contra hμ
  have h0 : (0 : EuclideanSpace ℝ (Fin D)) ∈ cumulantDomain μ := by
    rw [cumulantDomain_eq_mvIntegrableExpSet_of_ne_zero hμ]; exact zero_mem_mvIntegrableExpSet μ
  rwa [hemp] at h0

/-- Every nonzero finite measure supported almost everywhere inside $\|x\| \le M$ has
`cumulantDomain μ = Set.univ`. -/
theorem cumulantDomain_eq_univ_of_ae_norm_le [IsFiniteMeasure μ] (hμ : μ ≠ 0) {M : ℝ}
    (hM : ∀ᵐ x ∂μ, ‖x‖ ≤ M) : cumulantDomain μ = Set.univ := by
  rw [cumulantDomain_eq_mvIntegrableExpSet_of_ne_zero hμ]
  exact mvIntegrableExpSet_eq_univ_of_ae_norm_le hM

/-- Everywhere identity `mvCgf μ θ = Real.log (expLaplace μ θ)`. -/
theorem mvCgf_eq_log_expLaplace (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ : EuclideanSpace ℝ (Fin D)) : mvCgf μ θ = Real.log (expLaplace μ θ) := by
  rw [mvCgf_def, expLaplace_eq_integral]

theorem mvCgf_zero_measure (θ : EuclideanSpace ℝ (Fin D)) :
    mvCgf (0 : Measure (EuclideanSpace ℝ (Fin D))) θ = 0 := by simp [mvCgf_def]

theorem mvTilt_zero_measure (θ : EuclideanSpace ℝ (Fin D)) :
    mvTilt (0 : Measure (EuclideanSpace ℝ (Fin D))) θ = 0 := by simp [mvTilt_def]

end CumulantImplicit

section TiltedDomainProps

variable {μ : Measure (EuclideanSpace ℝ (Fin D))} {θ : EuclideanSpace ℝ (Fin D)}

/-- On `cumulantDomain μ`, `mvTilt μ θ` is `μ.withDensity (exp (⟪θ, x⟫ - mvCgf μ θ))`. -/
theorem mvTilt_eq_withDensity (hθ : θ ∈ cumulantDomain μ) :
    mvTilt μ θ = μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (⟪θ, x⟫_ℝ - mvCgf μ θ))) := by
  have : NeZero μ := ⟨ne_zero_of_mem_cumulantDomain hθ⟩
  rw [mvTilt_def, Measure.tilted]
  congr 1 with x
  rw [Real.exp_sub, exp_mvCgf hθ.2]

/-- Evaluation of `mvTilt μ θ` on a Borel measurable set $A \subseteq \mathbb{R}^D$ when
$\theta \in \Theta_\mu$. -/
theorem mvTilt_apply (hθ : θ ∈ cumulantDomain μ) {A : Set (EuclideanSpace ℝ (Fin D))}
    (hA : MeasurableSet A) : mvTilt μ θ A =
      ∫⁻ x in A, ENNReal.ofReal (Real.exp (⟪θ, x⟫_ℝ - mvCgf μ θ)) ∂μ := by
  rw [mvTilt_eq_withDensity hθ, withDensity_apply _ hA]

/-- Whenever $\theta \in \Theta_\mu$, `mvTilt μ θ` is a probability measure. -/
theorem isProbabilityMeasure_mvTilt_of_mem_cumulantDomain (hθ : θ ∈ cumulantDomain μ) :
    IsProbabilityMeasure (mvTilt μ θ) := by
  have : NeZero μ := ⟨ne_zero_of_mem_cumulantDomain hθ⟩
  exact isProbabilityMeasure_mvTilt hθ.2

/-- Everywhere on $\mathbb{R}^D$, $\int f\,\mathrm{d}P_\theta = (\int f(x)
\exp\langle \theta, x \rangle\,\mathrm{d}\mu(x)) / G_\mu(\theta)$. -/
theorem integral_mvTilt_eq_div (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    ∫ x, f x ∂(mvTilt μ θ) = (∫ x, f x * Real.exp ⟪θ, x⟫_ℝ ∂μ) / expLaplace μ θ := by
  rw [mvTilt_def, integral_tilted, ← expLaplace_eq_integral, ← integral_div]
  congr 1 with x
  rw [smul_eq_mul]; ring

/-- At $\theta \in \mathrm{int}(\Theta_\mu)$, `id` belongs to $L^2(P_\theta)$. -/
theorem memLp_id_two_mvTilt (hθ : θ ∈ interior (cumulantDomain μ)) :
    MemLp id 2 (mvTilt μ θ) := by
  have hθc : θ ∈ cumulantDomain μ := interior_subset hθ
  have hθS := interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hθ
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, mvTilt_def,
    integrable_tilted_iff (mem_mvIntegrableExpSet_iff.mp hθc.2)]
  dsimp only [id_eq]
  simpa only [smul_eq_mul, mul_comm (Real.exp ⟪θ, _⟫_ℝ)] using
    integrable_norm_pow_mul_exp_of_mem_interior_mvIntegrableExpSet hθS 2

/-- At $\theta \in \mathrm{int}(\Theta_\mu)$, `id` is Bochner integrable under $P_\theta$. -/
theorem integrable_id_mvTilt (hθ : θ ∈ interior (cumulantDomain μ)) :
    Integrable id (mvTilt μ θ) := by
  have : IsProbabilityMeasure (mvTilt μ θ) :=
    isProbabilityMeasure_mvTilt_of_mem_cumulantDomain (interior_subset hθ)
  exact (memLp_id_two_mvTilt hθ).integrable one_le_two

private lemma integrable_prod_inner_mvTilt (hθ : θ ∈ interior (cumulantDomain μ)) {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin D)) :
    Integrable (fun x ↦ ∏ r : Fin n, ⟪v r, x⟫_ℝ) (mvTilt μ θ) := by
  have hθc : θ ∈ cumulantDomain μ := interior_subset hθ
  have hθS := interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hθ
  rw [mvTilt_def, integrable_tilted_iff (mem_mvIntegrableExpSet_iff.mp hθc.2)]
  simpa only [smul_eq_mul, mul_comm (Real.exp ⟪θ, _⟫_ℝ)] using
    integrable_prod_inner_mul_exp hθS v

end TiltedDomainProps

/-- **Hölder log-convexity of the extended Laplace transform**. -/
theorem expLaplaceLIntegral_combo_le (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin D)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    expLaplaceLIntegral μ (a • θ₁ + b • θ₂) ≤
      expLaplaceLIntegral μ θ₁ ^ a * expLaplaceLIntegral μ θ₂ ^ b := by
  let p : ℝ := a⁻¹; let q : ℝ := b⁻¹
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨one_lt_inv_iff₀.mpr ⟨ha, by linarith⟩, by simp [p, q, hab]⟩
  let f : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (a * ⟪θ₁, x⟫_ℝ))
  let g : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (b * ⟪θ₂, x⟫_ℝ))
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hfg : (fun x ↦ ENNReal.ofReal (Real.exp ⟪a • θ₁ + b • θ₂, x⟫_ℝ)) = f * g := by
    ext x; dsimp only [f, g, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_add_left,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  have hfp : (fun x ↦ f x ^ p) = fun x ↦ ENNReal.ofReal (Real.exp ⟪θ₁, x⟫_ℝ) := by
    ext x; dsimp only [f, p]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm a,
      mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  have hgq : (fun x ↦ g x ^ q) = fun x ↦ ENNReal.ofReal (Real.exp ⟪θ₂, x⟫_ℝ) := by
    ext x; dsimp only [g, q]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm b,
      mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  simpa only [expLaplaceLIntegral_def, hfg, hfp, hgq, p, q, one_div, inv_inv] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aemeasurable hg.aemeasurable

/-- `cumulantDomain μ` is convex in $\mathbb{R}^D$. -/
theorem convex_cumulantDomain (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    Convex ℝ (cumulantDomain μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [convex_empty]
  · rw [cumulantDomain_eq_mvIntegrableExpSet_of_ne_zero hμ]; exact convex_mvIntegrableExpSet μ

/-- `mvCgf μ` is convex on `cumulantDomain μ`. -/
theorem convexOn_mvCgf (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    ConvexOn ℝ (cumulantDomain μ) (mvCgf μ) := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_cumulantDomain μ, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  have hμ : μ ≠ 0 := ne_zero_of_mem_cumulantDomain hθ₁
  have hcombo := (convex_cumulantDomain μ) hθ₁ hθ₂ ha.le hb.le hab
  have hpos₁ := expLaplace_pos hμ hθ₁.2; have hpos₂ := expLaplace_pos hμ hθ₂.2
  have hposc := expLaplace_pos hμ hcombo.2
  have hrhs_lt : expLaplaceLIntegral μ θ₁ ^ a * expLaplaceLIntegral μ θ₂ ^ b < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ha.le
        (mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top.mp hθ₁.2))
      (ENNReal.rpow_lt_top_of_nonneg hb.le
        (mem_mvIntegrableExpSet_iff_expLaplaceLIntegral_ne_top.mp hθ₂.2))
  have hle_real : expLaplace μ (a • θ₁ + b • θ₂) ≤ expLaplace μ θ₁ ^ a * expLaplace μ θ₂ ^ b := by
    have htr := ENNReal.toReal_mono hrhs_lt.ne (expLaplaceLIntegral_combo_le μ θ₁ θ₂ ha hb hab)
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← expLaplace_def, ← expLaplace_def, ← expLaplace_def] at htr
  simp only [smul_eq_mul, mvCgf_eq_log_expLaplace]
  calc Real.log (expLaplace μ (a • θ₁ + b • θ₂))
      ≤ Real.log (expLaplace μ θ₁ ^ a * expLaplace μ θ₂ ^ b) := Real.log_le_log hposc hle_real
    _ = a * Real.log (expLaplace μ θ₁) + b * Real.log (expLaplace μ θ₂) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hpos₁ a).ne' (Real.rpow_pos_of_pos hpos₂ b).ne',
          Real.log_rpow hpos₁, Real.log_rpow hpos₂]

section CumulantDerivatives

variable {μ : Measure (EuclideanSpace ℝ (Fin D))} {θ : EuclideanSpace ℝ (Fin D)}

/-- `mvCgf μ` is real analytic at every $\theta \in \mathrm{int}(\Theta_\mu)$. -/
theorem analyticAt_mvCgf_of_mem_interior (hθ : θ ∈ interior (cumulantDomain μ)) :
    AnalyticAt ℝ (mvCgf μ) θ := by
  have hfn : mvCgf μ = fun z ↦ Real.log (expLaplace μ z) := funext (mvCgf_eq_log_expLaplace μ)
  rw [hfn]
  exact (analyticAt_log (expLaplace_pos (ne_zero_of_mem_cumulantDomain (interior_subset hθ))
    (interior_subset hθ).2)).comp (analyticAt_expLaplace_of_mem_interior
      (interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hθ))

/-- `mvCgf μ` is real analytic on `interior (cumulantDomain μ)`. -/
theorem analyticOnNhd_mvCgf_interior (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    AnalyticOnNhd ℝ (mvCgf μ) (interior (cumulantDomain μ)) :=
  fun _ hθ ↦ analyticAt_mvCgf_of_mem_interior hθ

/-- `mvCgf μ` is smooth of order $k$ at every $\theta \in \mathrm{int}(\Theta_\mu)$. -/
theorem contDiffAt_mvCgf_of_mem_interior {k : WithTop ℕ∞}
    (hθ : θ ∈ interior (cumulantDomain μ)) : ContDiffAt ℝ k (mvCgf μ) θ :=
  (analyticAt_mvCgf_of_mem_interior hθ).contDiffAt

/-- On `interior (cumulantDomain μ)`, `mvCgf μ` is `ContDiffOn ℝ k` for every $k$. -/
theorem contDiffOn_mvCgf_interior (μ : Measure (EuclideanSpace ℝ (Fin D)))
    {k : WithTop ℕ∞} : ContDiffOn ℝ k (mvCgf μ) (interior (cumulantDomain μ)) :=
  (analyticOnNhd_mvCgf_interior μ).contDiffOn isOpen_interior.uniqueDiffOn

private lemma differentiableAt_iteratedFDeriv_apply {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : AnalyticAt ℝ f θ) {k : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin D)) :
    DifferentiableAt ℝ (fun η ↦ iteratedFDeriv ℝ k f η m) θ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) ℝ m)
    |>.differentiableAt.comp θ ((hf.contDiffAt (n := (k + 1 : ℕ))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k))

private lemma fderiv_iteratedFDeriv_apply {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : AnalyticAt ℝ f θ) {k : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin D))
    (v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (fun η ↦ iteratedFDeriv ℝ k f η m) θ v =
      iteratedFDeriv ℝ (k + 1) f θ (Fin.cons v m) := by
  rw [fderiv_continuousMultilinear_apply_const_apply
    ((hf.contDiffAt (n := (k + 1 : ℕ))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k))]
  simpa using (iteratedFDeriv_succ_apply_left (Fin.cons v m)).symm

/-- **First Fréchet derivative of `mvCgf μ`**. -/
theorem fderiv_mvCgf_eq_integral (hθ : θ ∈ interior (cumulantDomain μ))
    (v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (mvCgf μ) θ v = ∫ x, ⟪v, x⟫_ℝ ∂(mvTilt μ θ) := by
  have hθc : θ ∈ cumulantDomain μ := interior_subset hθ
  have hθS := interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hθ
  have hGpos := (expLaplace_pos (ne_zero_of_mem_cumulantDomain hθc) hθc.2).ne'
  rw [show mvCgf μ = fun z ↦ Real.log (expLaplace μ z) from funext (mvCgf_eq_log_expLaplace μ),
    (((analyticAt_expLaplace_of_mem_interior hθS).differentiableAt.hasFDerivAt.log hGpos)).fderiv,
    smul_apply, smul_eq_mul, fderiv_expLaplace_eq_integral hθS,
    integral_mvTilt_eq_div, div_eq_inv_mul]

/-- **Gradient of `mvCgf μ`**. -/
theorem hasGradientAt_mvCgf (hθ : θ ∈ interior (cumulantDomain μ)) :
    HasGradientAt (mvCgf μ) (∫ x, x ∂(mvTilt μ θ)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (analyticAt_mvCgf_of_mem_interior hθ).differentiableAt.hasFDerivAt.congr_fderiv ?_
  ext v; have hint : Integrable (fun x ↦ x) (mvTilt μ θ) := integrable_id_mvTilt hθ
  have hlin := ((innerSL ℝ v).integral_comp_comm hint).symm
  simp only [innerSL_apply_apply] at hlin
  rw [fderiv_mvCgf_eq_integral hθ v, InnerProductSpace.toDual_apply_apply,
    real_inner_comm v, hlin]

/-- At $\theta \in \mathrm{int}(\Theta_\mu)$, $\nabla \kappa_\mu(\theta) =
\int x\,\mathrm{d}P_\theta(x)$. -/
theorem gradient_mvCgf_eq_integral (hθ : θ ∈ interior (cumulantDomain μ)) :
    ∇ (mvCgf μ) θ = ∫ x, x ∂(mvTilt μ θ) :=
  (hasGradientAt_mvCgf hθ).gradient

/-- **First coordinate derivative of `mvCgf μ`**. -/
theorem coordinateDeriv_one_mvCgf_eq_integral (hθ : θ ∈ interior (cumulantDomain μ))
    (i : Fin D) :
    TauCeti.coordinateDeriv [i] (mvCgf μ) θ = ∫ x, x i ∂(mvTilt μ θ) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_mvCgf_eq_integral hθ]
  congr 1 with x; simp [EuclideanSpace.inner_single_left]

/-- **Second Fréchet derivative of `mvCgf μ` as tilted covariance**. -/
theorem fderiv_two_mvCgf_eq_cov (hθ : θ ∈ interior (cumulantDomain μ))
    (v w : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (fderiv ℝ (mvCgf μ)) θ v w =
      cov[fun x ↦ ⟪v, x⟫_ℝ, fun x ↦ ⟪w, x⟫_ℝ; mvTilt μ θ] := by
  have hθc : θ ∈ cumulantDomain μ := interior_subset hθ
  have hθS := interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hθ
  have hprob := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hθc
  have hGpos := (expLaplace_pos (ne_zero_of_mem_cumulantDomain hθc) hθc.2).ne'
  have hev : (fun η ↦ expLaplace μ η * iteratedFDeriv ℝ 1 (mvCgf μ) η (fun _ ↦ w)) =ᶠ[𝓝 θ]
      fun η ↦ iteratedFDeriv ℝ 1 (expLaplace μ) η (fun _ ↦ w) := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with η hη
    have hηc : η ∈ cumulantDomain μ := interior_subset hη
    have hηS := interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hη
    have hGη := (expLaplace_pos (ne_zero_of_mem_cumulantDomain hηc) hηc.2).ne'
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_mvCgf_eq_integral hη,
      fderiv_expLaplace_eq_integral hηS, integral_mvTilt_eq_div,
      mul_div_cancel₀ _ hGη]
  have hdG := (analyticAt_expLaplace_of_mem_interior hθS).differentiableAt.hasFDerivAt
  have hdK1 := (differentiableAt_iteratedFDeriv_apply
    (analyticAt_mvCgf_of_mem_interior hθ) (fun _ : Fin 1 ↦ w)).hasFDerivAt
  have hlhs := congr_arg (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L v)
    (hev.fderiv_eq.symm.trans (hdG.mul hdK1).fderiv)
  simp only [add_apply, smul_apply, smul_eq_mul] at hlhs
  rw [fderiv_iteratedFDeriv_apply (analyticAt_expLaplace_of_mem_interior hθS) (fun _ ↦ w) v,
    fderiv_iteratedFDeriv_apply (analyticAt_mvCgf_of_mem_interior hθ) (fun _ ↦ w) v,
    iteratedFDeriv_one_apply, iteratedFDeriv_two_apply (mvCgf μ), Fin.cons_zero] at hlhs
  have hcons1 : (Fin.cons v (fun _ : Fin 1 ↦ w) : Fin 2 → EuclideanSpace ℝ (Fin D)) 1 = w := rfl
  rw [hcons1, iteratedFDeriv_expLaplace_eq_integral hθS] at hlhs
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.cons_zero, Fin.cons_succ] at hlhs
  rw [fderiv_expLaplace_eq_integral hθS, fderiv_mvCgf_eq_integral hθ] at hlhs
  have hLp_id := memLp_id_two_mvTilt hθ
  have hLp_v : MemLp (fun x ↦ ⟪v, x⟫_ℝ) 2 (mvTilt μ θ) := by
    simpa [real_inner_comm] using (innerSL ℝ v).comp_memLp' hLp_id
  have hLp_w : MemLp (fun x ↦ ⟪w, x⟫_ℝ) 2 (mvTilt μ θ) := by
    simpa [real_inner_comm] using (innerSL ℝ w).comp_memLp' hLp_id
  rw [covariance_eq_sub hLp_v hLp_w]
  change _ = (∫ x, ⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ ∂(mvTilt μ θ)) -
    (∫ x, ⟪v, x⟫_ℝ ∂(mvTilt μ θ)) * ∫ x, ⟪w, x⟫_ℝ ∂(mvTilt μ θ)
  rw [integral_mvTilt_eq_div μ θ (fun x ↦ ⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ),
    integral_mvTilt_eq_div μ θ (fun x ↦ ⟪v, x⟫_ℝ),
    integral_mvTilt_eq_div μ θ (fun x ↦ ⟪w, x⟫_ℝ)]
  rw [integral_mvTilt_eq_div μ θ (fun x ↦ ⟪w, x⟫_ℝ)] at hlhs
  field_simp [hGpos] at hlhs ⊢; linarith

/-- Iterated Fréchet form of `ProbabilityTheory.fderiv_two_mvCgf_eq_cov`. -/
theorem iteratedFDeriv_two_mvCgf_eq_cov (hθ : θ ∈ interior (cumulantDomain μ))
    (v : Fin 2 → EuclideanSpace ℝ (Fin D)) :
    iteratedFDeriv ℝ 2 (mvCgf μ) θ v =
      cov[fun x ↦ ⟪v 0, x⟫_ℝ, fun x ↦ ⟪v 1, x⟫_ℝ; mvTilt μ θ] := by
  rw [iteratedFDeriv_two_apply, fderiv_two_mvCgf_eq_cov hθ]

/-- **Second coordinate derivative of `mvCgf μ` as tilted covariance**. -/
theorem coordinateDeriv_two_mvCgf_eq_cov (hθ : θ ∈ interior (cumulantDomain μ)) (i j : Fin D) :
    TauCeti.coordinateDeriv [i, j] (mvCgf μ) θ = cov[fun x ↦ x i, fun x ↦ x j; mvTilt μ θ] := by
  rw [coordinateDeriv_eq_iteratedFDeriv_of_analyticOnNhd isOpen_interior
    (analyticOnNhd_mvCgf_interior μ) [i, j] hθ]
  change iteratedFDeriv ℝ 2 (mvCgf μ) θ _ = _
  rw [iteratedFDeriv_two_mvCgf_eq_cov hθ]; simp [EuclideanSpace.inner_single_left]

/-- Matrix identity between the coordinate Hessian of `mvCgf μ` and `TauCeti.covMatrix`. -/
theorem coordinateDeriv_two_mvCgf_eq_covMatrix (hθ : θ ∈ interior (cumulantDomain μ)) :
    Matrix.of (fun i j : Fin D ↦ TauCeti.coordinateDeriv [i, j] (mvCgf μ) θ) =
      TauCeti.covMatrix (mvTilt μ θ) := by
  ext i j; simp only [Matrix.of_apply, TauCeti.covMatrix_apply]
  exact coordinateDeriv_two_mvCgf_eq_cov hθ i j

private lemma integral_centered_cubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℝ} (hA : Integrable A P) (hB : Integrable B P)
    (hC : Integrable C P) (hAB : Integrable (fun x ↦ A x * B x) P)
    (hAC : Integrable (fun x ↦ A x * C x) P) (hBC : Integrable (fun x ↦ B x * C x) P)
    (hABC : Integrable (fun x ↦ A x * B x * C x) P) :
    ∫ x, (A x - ∫ y, A y ∂P) * (B x - ∫ y, B y ∂P) * (C x - ∫ y, C y ∂P) ∂P =
      (∫ x, A x * B x * C x ∂P) - (∫ y, A y ∂P) * (∫ x, B x * C x ∂P) -
        (∫ y, B y ∂P) * (∫ x, A x * C x ∂P) - (∫ y, C y ∂P) * (∫ x, A x * B x ∂P) +
        2 * (∫ y, A y ∂P) * (∫ y, B y ∂P) * ∫ y, C y ∂P := by
  set a := ∫ y, A y ∂P; set b := ∫ y, B y ∂P; set c := ∫ y, C y ∂P
  let u1 : Ω → ℝ := fun x ↦ A x * B x * C x - a * (B x * C x)
  let u2 : Ω → ℝ := fun x ↦ b * (A x * C x) + c * (A x * B x)
  let u3 : Ω → ℝ := fun x ↦ (b * c) * A x + (a * c) * B x
  let u4 : Ω → ℝ := fun x ↦ (a * b) * C x - a * b * c
  have hu1 : Integrable u1 P := hABC.sub (hBC.const_mul a)
  have hu2 : Integrable u2 P := (hAC.const_mul b).add (hAB.const_mul c)
  have hu3 : Integrable u3 P := (hA.const_mul (b * c)).add (hB.const_mul (a * c))
  have hu4 : Integrable u4 P := (hC.const_mul (a * b)).sub (integrable_const _)
  have hu12 : Integrable (fun x ↦ u1 x - u2 x) P := hu1.sub hu2
  have hu34 : Integrable (fun x ↦ u3 x + u4 x) P := hu3.add hu4
  have hpt : ∀ x, (A x - a) * (B x - b) * (C x - c) = (u1 x - u2 x) + (u3 x + u4 x) := fun x ↦ by
    dsimp [u1, u2, u3, u4]; ring
  simp_rw [hpt]
  rw [integral_add hu12 hu34, integral_sub hu1 hu2, integral_add hu3 hu4]
  dsimp [u1, u2, u3, u4]
  rw [integral_sub hABC (hBC.const_mul a), integral_add (hAC.const_mul b) (hAB.const_mul c),
    integral_add (hA.const_mul (b * c)) (hB.const_mul (a * c)),
    integral_sub (hC.const_mul (a * b)) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  change _ - _ - (_ + _) + ((_ * a + _ * b) + (_ * c - _)) = _; ring

/-- **Coordinate-free third Fréchet derivative of `mvCgf μ`**. -/
theorem iteratedFDeriv_three_mvCgf_eq_centralMoment
    (hθ : θ ∈ interior (cumulantDomain μ)) (v : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    iteratedFDeriv ℝ 3 (mvCgf μ) θ v =
      ∫ x, (⟪v 0, x⟫_ℝ - ∫ y, ⟪v 0, y⟫_ℝ ∂(mvTilt μ θ)) *
        (⟪v 1, x⟫_ℝ - ∫ y, ⟪v 1, y⟫_ℝ ∂(mvTilt μ θ)) *
        (⟪v 2, x⟫_ℝ - ∫ y, ⟪v 2, y⟫_ℝ ∂(mvTilt μ θ)) ∂(mvTilt μ θ) := by
  set P := mvTilt μ θ
  have hθc : θ ∈ cumulantDomain μ := interior_subset hθ
  have hθS := interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hθ
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hθc
  have hGpos := (expLaplace_pos (ne_zero_of_mem_cumulantDomain hθc) hθc.2).ne'
  let m12 : Fin 2 → EuclideanSpace ℝ (Fin D) := ![v 1, v 2]
  have hev : (fun η ↦ expLaplace μ η * iteratedFDeriv ℝ 2 (mvCgf μ) η m12 +
      iteratedFDeriv ℝ 1 (expLaplace μ) η (fun _ ↦ v 1) *
        iteratedFDeriv ℝ 1 (mvCgf μ) η (fun _ ↦ v 2)) =ᶠ[𝓝 θ]
      fun η ↦ iteratedFDeriv ℝ 2 (expLaplace μ) η m12 := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with η hη
    have hηc : η ∈ cumulantDomain μ := interior_subset hη
    have hηS := interior_mono (cumulantDomain_subset_mvIntegrableExpSet μ) hη
    have hprobη := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hηc
    have hGη := (expLaplace_pos (ne_zero_of_mem_cumulantDomain hηc) hηc.2).ne'
    have hLp_η := memLp_id_two_mvTilt hη
    have hLp1 : MemLp (fun x ↦ ⟪v 1, x⟫_ℝ) 2 (mvTilt μ η) := by
      simpa [real_inner_comm] using (innerSL ℝ (v 1)).comp_memLp' hLp_η
    have hLp2 : MemLp (fun x ↦ ⟪v 2, x⟫_ℝ) 2 (mvTilt μ η) := by
      simpa [real_inner_comm] using (innerSL ℝ (v 2)).comp_memLp' hLp_η
    rw [iteratedFDeriv_two_mvCgf_eq_cov hη, iteratedFDeriv_one_apply,
      iteratedFDeriv_one_apply, fderiv_expLaplace_eq_integral hηS,
      fderiv_mvCgf_eq_integral hη, iteratedFDeriv_expLaplace_eq_integral hηS]
    simp_rw [Fin.prod_univ_two]; simp only [m12, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [covariance_eq_sub hLp1 hLp2]
    change expLaplace μ η * ((∫ x, ⟪v 1, x⟫_ℝ * ⟪v 2, x⟫_ℝ ∂(mvTilt μ η)) - _) + _ = _
    rw [integral_mvTilt_eq_div μ η (fun x ↦ ⟪v 1, x⟫_ℝ * ⟪v 2, x⟫_ℝ),
      integral_mvTilt_eq_div μ η (fun x ↦ ⟪v 1, x⟫_ℝ),
      integral_mvTilt_eq_div μ η (fun x ↦ ⟪v 2, x⟫_ℝ)]
    field_simp [hGη]; ring
  have hdG0 := (analyticAt_expLaplace_of_mem_interior hθS).differentiableAt.hasFDerivAt
  have hdK2 := (differentiableAt_iteratedFDeriv_apply
    (analyticAt_mvCgf_of_mem_interior hθ) m12).hasFDerivAt
  have hdG1 := (differentiableAt_iteratedFDeriv_apply
    (analyticAt_expLaplace_of_mem_interior hθS) (fun _ : Fin 1 ↦ v 1)).hasFDerivAt
  have hdK1 := (differentiableAt_iteratedFDeriv_apply
    (analyticAt_mvCgf_of_mem_interior hθ) (fun _ : Fin 1 ↦ v 2)).hasFDerivAt
  have hdiff := congr_arg (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L (v 0))
    (hev.fderiv_eq.symm.trans ((hdG0.mul hdK2).add (hdG1.mul hdK1)).fderiv)
  simp only [add_apply, smul_apply, smul_eq_mul] at hdiff
  rw [fderiv_iteratedFDeriv_apply (analyticAt_expLaplace_of_mem_interior hθS) m12 (v 0),
    fderiv_iteratedFDeriv_apply (analyticAt_mvCgf_of_mem_interior hθ) m12 (v 0),
    fderiv_iteratedFDeriv_apply (analyticAt_expLaplace_of_mem_interior hθS) _ (v 0),
    fderiv_iteratedFDeriv_apply (analyticAt_mvCgf_of_mem_interior hθ) _ (v 0),
    iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at hdiff
  have hv_eq : Fin.cons (v 0) m12 = v := by ext r; fin_cases r <;> rfl
  rw [hv_eq, iteratedFDeriv_expLaplace_eq_integral hθS, iteratedFDeriv_expLaplace_eq_integral hθS,
    iteratedFDeriv_two_mvCgf_eq_cov hθ, iteratedFDeriv_two_mvCgf_eq_cov hθ,
    fderiv_expLaplace_eq_integral hθS, fderiv_expLaplace_eq_integral hθS,
    fderiv_mvCgf_eq_integral hθ] at hdiff
  have hc1 : ∀ w : EuclideanSpace ℝ (Fin D),
      (Fin.cons (v 0) (fun _ : Fin 1 ↦ w) : Fin 2 → EuclideanSpace ℝ (Fin D)) 1 = w := fun _ ↦ rfl
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.cons_zero, Fin.cons_succ, hc1, m12, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← mul_assoc] at hdiff
  have hLp (r : Fin 3) : MemLp (fun x ↦ ⟪v r, x⟫_ℝ) 2 P := by
    simpa [real_inner_comm] using (innerSL ℝ (v r)).comp_memLp' (memLp_id_two_mvTilt hθ)
  rw [covariance_eq_sub (hLp 1) (hLp 2), covariance_eq_sub (hLp 0) (hLp 2)] at hdiff
  change ∫ x, ⟪v 0, x⟫_ℝ * ⟪v 1, x⟫_ℝ * ⟪v 2, x⟫_ℝ * Real.exp ⟪θ, x⟫_ℝ ∂μ =
    expLaplace μ θ * iteratedFDeriv ℝ 3 (mvCgf μ) θ v +
      ((∫ x, ⟪v 1, x⟫_ℝ * ⟪v 2, x⟫_ℝ ∂P) - (∫ x, ⟪v 1, x⟫_ℝ ∂P) * ∫ x, ⟪v 2, x⟫_ℝ ∂P) *
        (∫ x, ⟪v 0, x⟫_ℝ * Real.exp ⟪θ, x⟫_ℝ ∂μ) +
      ((∫ x, ⟪v 1, x⟫_ℝ * Real.exp ⟪θ, x⟫_ℝ ∂μ) *
        ((∫ x, ⟪v 0, x⟫_ℝ * ⟪v 2, x⟫_ℝ ∂P) - (∫ x, ⟪v 0, x⟫_ℝ ∂P) * ∫ x, ⟪v 2, x⟫_ℝ ∂P) +
        (∫ x, ⟪v 2, x⟫_ℝ ∂P) * ∫ x, ⟪v 0, x⟫_ℝ * ⟪v 1, x⟫_ℝ * Real.exp ⟪θ, x⟫_ℝ ∂μ) at hdiff
  have hdiv (f : EuclideanSpace ℝ (Fin D) → ℝ) :
      ∫ x, f x * Real.exp ⟪θ, x⟫_ℝ ∂μ = expLaplace μ θ * ∫ x, f x ∂P := by
    rw [show P = mvTilt μ θ from rfl, integral_mvTilt_eq_div, mul_div_cancel₀ _ hGpos]
  rw [hdiv (fun x ↦ ⟪v 0, x⟫_ℝ), hdiv (fun x ↦ ⟪v 1, x⟫_ℝ),
    hdiv (fun x ↦ ⟪v 0, x⟫_ℝ * ⟪v 1, x⟫_ℝ),
    hdiv (fun x ↦ ⟪v 0, x⟫_ℝ * ⟪v 1, x⟫_ℝ * ⟪v 2, x⟫_ℝ)] at hdiff
  have hi012 : Integrable (fun x ↦ ⟪v 0, x⟫_ℝ * ⟪v 1, x⟫_ℝ * ⟪v 2, x⟫_ℝ) P := by
    simpa [Fin.prod_univ_three] using integrable_prod_inner_mvTilt hθ v
  rw [integral_centered_cubic ((hLp 0).integrable one_le_two) ((hLp 1).integrable one_le_two)
    ((hLp 2).integrable one_le_two) ((hLp 0).integrable_mul (hLp 1))
    ((hLp 0).integrable_mul (hLp 2)) ((hLp 1).integrable_mul (hLp 2)) hi012]
  apply mul_left_cancel₀ hGpos; linarith

/-- **Third coordinate derivative of `mvCgf μ` as tilted third central moment**. -/
theorem coordinateDeriv_three_mvCgf_eq_centralMoment
    (hθ : θ ∈ interior (cumulantDomain μ)) (i j k : Fin D) :
    TauCeti.coordinateDeriv [i, j, k] (mvCgf μ) θ =
      ∫ x, (x i - ∫ y, y i ∂(mvTilt μ θ)) * (x j - ∫ y, y j ∂(mvTilt μ θ)) *
        (x k - ∫ y, y k ∂(mvTilt μ θ)) ∂(mvTilt μ θ) := by
  rw [coordinateDeriv_eq_iteratedFDeriv_of_analyticOnNhd isOpen_interior
    (analyticOnNhd_mvCgf_interior μ) [i, j, k] hθ]
  change iteratedFDeriv ℝ 3 (mvCgf μ) θ _ = _
  rw [iteratedFDeriv_three_mvCgf_eq_centralMoment hθ]
  simp [EuclideanSpace.inner_single_left]

/-- Uniform $8 m^3$ bound on third coordinate derivatives of `mvCgf μ` when $|x_r| \le m$. -/
theorem abs_coordinateDeriv_three_mvCgf_le (hθ : θ ∈ interior (cumulantDomain μ)) {m : ℝ}
    (hm : 0 ≤ m) (hbdd : ∀ᵐ x ∂μ, ∀ r : Fin D, |x r| ≤ m) (i j k : Fin D) :
    |TauCeti.coordinateDeriv [i, j, k] (mvCgf μ) θ| ≤ 8 * m ^ 3 := by
  set P := mvTilt μ θ
  have hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_mvTilt_of_mem_cumulantDomain (interior_subset hθ)
  have hbddP : ∀ᵐ x ∂P, ∀ r : Fin D, |x r| ≤ m := by
    rw [ae_iff] at hbdd ⊢
    exact (tilted_absolutelyContinuous μ _) hbdd
  have hmean_le (r : Fin D) : |∫ y, y r ∂P| ≤ m := by
    have hir := (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp (integrable_id_mvTilt hθ)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hir.norm (integrable_const m)
      (hbddP.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hy r)).trans_eq (by simp))
  have hpt_le : ∀ᵐ x ∂P,
      ‖(x i - ∫ y, y i ∂P) * (x j - ∫ y, y j ∂P) * (x k - ∫ y, y k ∂P)‖ ≤ 8 * m ^ 3 := by
    filter_upwards [hbddP] with x hx; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hsub (r : Fin D) : |x r - ∫ y, y r ∂P| ≤ 2 * m :=
      (abs_sub _ _).trans (by linarith [hx r, hmean_le r])
    exact (mul_le_mul (mul_le_mul (hsub i) (hsub j) (abs_nonneg _) (by positivity))
      (hsub k) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦
      (x i - ∫ y, y i ∂P) * (x j - ∫ y, y j ∂P) * (x k - ∫ y, y k ∂P) := by fun_prop
  have hint_prod := (integrable_const (8 * m ^ 3)).mono' hcont.aestronglyMeasurable hpt_le
  rw [coordinateDeriv_three_mvCgf_eq_centralMoment hθ i j k, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hint_prod.norm (integrable_const _) hpt_le).trans_eq (by simp))

end CumulantDerivatives

end CumulantAndTilted

/-! ### Exponential-family identifiability and positive-definite Hessian -/

section HessianIdentifiability

variable {D : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin D))} {θ : EuclideanSpace ℝ (Fin D)}

/-- Quadratic form of $D^2\kappa_\mu(\theta)$ equals the tilted directional variance. -/
theorem fderiv_two_mvCgf_self_eq_variance (hθ : θ ∈ interior (cumulantDomain μ))
    (v : EuclideanSpace ℝ (Fin D)) : fderiv ℝ (fderiv ℝ (mvCgf μ)) θ v v =
      Var[fun x ↦ ⟪v, x⟫_ℝ; mvTilt μ θ] := by
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪v, x⟫_ℝ) (mvTilt μ θ) := by fun_prop
  rw [fderiv_two_mvCgf_eq_cov hθ v v, covariance_self hm]

/-- **Positive-definite Hessian under exponential-family identifiability**. -/
theorem posDef_hessian_mvCgf_of_injective (hθ : θ ∈ interior (cumulantDomain μ))
    (hinj : Set.InjOn (mvTilt μ) (interior (cumulantDomain μ)))
    {v : EuclideanSpace ℝ (Fin D)} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (mvCgf μ)) θ v v := by
  rw [fderiv_two_mvCgf_self_eq_variance hθ v]
  have hθc : θ ∈ cumulantDomain μ := interior_subset hθ
  have hμ : μ ≠ 0 := ne_zero_of_mem_cumulantDomain hθc
  have hprob := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hθc
  by_contra hnotpos
  have hvar0 := le_antisymm (not_lt.mp hnotpos) (variance_nonneg _ _)
  have hLp_v : MemLp (fun x ↦ ⟪v, x⟫_ℝ) 2 (mvTilt μ θ) := by
    simpa [real_inner_comm] using (innerSL ℝ v).comp_memLp' (memLp_id_two_mvTilt hθ)
  set c : ℝ := ∫ x, ⟪v, x⟫_ℝ ∂(mvTilt μ θ)
  have haeP := ae_eq_integral_of_variance_eq_zero hLp_v hvar0
  have haeμ : ∀ᵐ x ∂μ, ⟪v, x⟫_ℝ = c := by
    rw [ae_iff] at haeP ⊢
    exact absolutelyContinuous_tilted (mem_mvIntegrableExpSet_iff.mp hθc.2) haeP
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ hθ
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := r / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hr (mul_pos zero_lt_two hv_norm)
  let θ' : EuclideanSpace ℝ (Fin D) := θ + t • v
  have hθ'_mem : θ' ∈ interior (cumulantDomain μ) := hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
      show t * ‖v‖ = r / 2 by dsimp [t]; field_simp [hv_norm.ne']]
    exact half_lt_self hr)
  have hmG : Measurable fun x : EuclideanSpace ℝ (Fin D) ↦
      ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) := by fun_prop
  have hL_eq : expLaplaceLIntegral μ θ' =
      ENNReal.ofReal (Real.exp (t * c)) * expLaplaceLIntegral μ θ := by
    rw [expLaplaceLIntegral_def, expLaplaceLIntegral_def, ← lintegral_const_mul _ hmG]
    refine lintegral_congr_ae (haeμ.mono fun x hx ↦ ?_); dsimp only [θ']
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, hx, add_comm]
  have hlog_eq : mvCgf μ θ' = t * c + mvCgf μ θ := by
    rw [mvCgf_eq_log_expLaplace, mvCgf_eq_log_expLaplace, expLaplace_def, expLaplace_def, hL_eq,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← expLaplace_def,
      Real.log_mul (Real.exp_pos _).ne' (expLaplace_pos hμ hθc.2).ne', Real.log_exp]
  have hP_eq : mvTilt μ θ' = mvTilt μ θ := by
    rw [mvTilt_eq_withDensity (interior_subset hθ'_mem), mvTilt_eq_withDensity hθc]
    exact withDensity_congr_ae (haeμ.mono fun x hx ↦ by
      dsimp only [θ']; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hx, hlog_eq]
      ring_nf)
  exact (smul_ne_zero ht_pos.ne' hv) (by simpa [θ'] using sub_eq_zero.mpr (hinj hθ'_mem hθ hP_eq))

/-- Under injectivity on `interior (cumulantDomain μ)`, `TauCeti.covMatrix (mvTilt μ θ)` is PD. -/
theorem posDef_covMatrix_mvTilt_of_injective (hθ : θ ∈ interior (cumulantDomain μ))
    (hinj : Set.InjOn (mvTilt μ) (interior (cumulantDomain μ))) :
    (TauCeti.covMatrix (mvTilt μ θ)).PosDef := by
  have hprob := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain (interior_subset hθ)
  have hLp_id := memLp_id_two_mvTilt hθ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (TauCeti.isHermitian_covMatrix (mvTilt μ θ)) fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 x
  have hpos := posDef_hessian_mvCgf_of_injective hθ hinj
    (v := v) (fun hv0 ↦ hx (by simpa [v] using congr_arg WithLp.ofLp hv0))
  rw [fderiv_two_mvCgf_eq_cov hθ v v, ← covarianceBilin_apply_eq_cov hLp_id v v,
    TauCeti.covarianceBilin_eq_covMatrix (mvTilt μ θ) hLp_id v v] at hpos
  simpa [v, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using hpos

/-- **Matrix form of `ProbabilityTheory.posDef_hessian_mvCgf_of_injective`**. -/
theorem posDef_hessianMatrix_mvCgf_of_injective (hθ : θ ∈ interior (cumulantDomain μ))
    (hinj : Set.InjOn (mvTilt μ) (interior (cumulantDomain μ))) :
    (Matrix.of fun i j : Fin D ↦ TauCeti.coordinateDeriv [i, j] (mvCgf μ) θ).PosDef := by
  rw [coordinateDeriv_two_mvCgf_eq_covMatrix hθ]
  exact posDef_covMatrix_mvTilt_of_injective hθ hinj

/-- **Equivalence between tilted-family identifiability and positive-definite Hessian**. -/
theorem injOn_mvTilt_interior_iff_posDef_hessian
    (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    Set.InjOn (mvTilt μ) (interior (cumulantDomain μ)) ↔
      ∀ θ ∈ interior (cumulantDomain μ), ∀ v : EuclideanSpace ℝ (Fin D),
        v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (mvCgf μ)) θ v v := by
  refine ⟨fun hinj θ hθ v hv ↦ posDef_hessian_mvCgf_of_injective hθ hinj hv, fun hpos ↦ ?_⟩
  intro θ₁ hθ₁ θ₂ hθ₂ hPeq; by_contra hne
  let v : EuclideanSpace ℝ (Fin D) := θ₂ - θ₁
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₁ + t • v ∈ interior (cumulantDomain μ) := fun t ht ↦ by
    have hconv := (convex_cumulantDomain μ).interior hθ₁ hθ₂ (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    rwa [show (1 - t) • θ₁ + t • θ₂ = θ₁ + t • v by simp [v, sub_smul, smul_sub]; abel] at hconv
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ (mvCgf μ) (θ₁ + t • v) v
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ (fderiv ℝ (mvCgf μ)) (θ₁ + t • v) v v) t := fun t ht ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ θ₁ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add θ₁
    have hcomp := (differentiableAt_iteratedFDeriv_apply
      (analyticAt_mvCgf_of_mem_interior (hseg t ht)) (fun _ : Fin 1 ↦ v)).hasFDerivAt
      |>.comp_hasDerivAt t hγ
    rw [fderiv_iteratedFDeriv_apply (analyticAt_mvCgf_of_mem_interior (hseg t ht))
      (fun _ ↦ v) v, iteratedFDeriv_two_apply, Fin.cons_zero] at hcomp
    have hc1 : (Fin.cons v (fun _ : Fin 1 ↦ v) : Fin 2 → EuclideanSpace ℝ (Fin D)) 1 = v := rfl
    rw [hc1] at hcomp; simpa only [g, Function.comp_def, iteratedFDeriv_one_apply] using hcomp
  have hlt := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t ht ↦ (hgd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [(hgd t (interior_subset ht)).deriv]; exact hpos _ (hseg t (interior_subset ht)) v hv)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hg0 : g 0 = ∫ x, ⟪v, x⟫_ℝ ∂(mvTilt μ θ₁) := by
    dsimp [g]; rw [zero_smul, add_zero, fderiv_mvCgf_eq_integral hθ₁]
  have hg1 : g 1 = ∫ x, ⟪v, x⟫_ℝ ∂(mvTilt μ θ₂) := by
    dsimp [g]; rw [one_smul, add_sub_cancel, fderiv_mvCgf_eq_integral hθ₂]
  rw [hg0, hg1, hPeq] at hlt; exact lt_irrefl _ hlt

end HessianIdentifiability

/-! ### Planar positive and singular benchmark witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma inner_pair_eq (θ : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪θ, WithLp.toLp 2 ![a, b]⟫_ℝ = θ 0 * a + θ 1 * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma ae_nnreal_smul {α : Type*} [MeasurableSpace α] {ν : Measure α} {P : α → Prop}
    (c : ℝ≥0) (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂(c • ν), P x := by
  rw [ae_iff] at h ⊢; simp [h]

private lemma ae_dirac_of {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (p : α)
    {P : α → Prop} (hp : P p) : ∀ᵐ x ∂Measure.dirac p, P x := by
  rw [Filter.Eventually, ae_dirac_eq, Filter.mem_pure]; exact hp

private lemma ae_dirac_norm_le_sqrt_two {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    ∀ᵐ x ∂Measure.dirac (WithLp.toLp 2 ![a, b]), ‖x‖ ≤ Real.sqrt 2 :=
  ae_dirac_of _ (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ha, hb]
    norm_num)

private lemma tanh_injective : Function.Injective Real.tanh := fun s t hst ↦ by
  have h1 (u : ℝ) : Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, two_mul, Real.exp_add]
    field_simp [(Real.exp_pos u).ne']
  rw [h1 s, h1 t, div_eq_div_iff (by positivity) (by positivity)] at hst
  linarith [Real.exp_injective (show Real.exp (2 * s) = Real.exp (2 * t) by linarith)]

/-- Product Rademacher probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rademacherSquareMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0) •
    (Measure.dirac (WithLp.toLp 2 ![1, 1]) + Measure.dirac (WithLp.toLp 2 ![1, -1]) +
      Measure.dirac (WithLp.toLp 2 ![-1, 1]) + Measure.dirac (WithLp.toLp 2 ![-1, -1]))

/-- Definitional unfolding of `ProbabilityTheory.rademacherSquareMeasure`. -/
theorem rademacherSquareMeasure_def : rademacherSquareMeasure = (1 / 4 : ℝ≥0) •
    (Measure.dirac (WithLp.toLp 2 ![1, 1]) + Measure.dirac (WithLp.toLp 2 ![1, -1]) +
      Measure.dirac (WithLp.toLp 2 ![-1, 1]) + Measure.dirac (WithLp.toLp 2 ![-1, -1])) := rfl

instance instIsProbabilityMeasureRademacherSquareMeasure :
    IsProbabilityMeasure rademacherSquareMeasure := by
  constructor
  simp only [rademacherSquareMeasure, Measure.coe_nnreal_smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
  push_cast; rw [one_div, show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_rademacherSquareMeasure (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂rademacherSquareMeasure =
      (f (WithLp.toLp 2 ![1, 1]) + f (WithLp.toLp 2 ![1, -1]) +
        f (WithLp.toLp 2 ![-1, 1]) + f (WithLp.toLp 2 ![-1, -1])) / 4 := by
  have hd (p : EuclideanSpace ℝ (Fin 2)) : Integrable f (Measure.dirac p) :=
    integrable_dirac (by simp)
  have h12 := (hd (WithLp.toLp 2 ![1, 1])).add_measure (hd (WithLp.toLp 2 ![1, -1]))
  have h123 := h12.add_measure (hd (WithLp.toLp 2 ![-1, 1]))
  rw [rademacherSquareMeasure_def, integral_smul_nnreal_measure,
    integral_add_measure h123 (hd (WithLp.toLp 2 ![-1, -1])),
    integral_add_measure h12 (hd (WithLp.toLp 2 ![-1, 1])),
    integral_add_measure (hd (WithLp.toLp 2 ![1, 1])) (hd (WithLp.toLp 2 ![1, -1])),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]; ring

/-- The cumulant domain of `rademacherSquareMeasure` is all of $\mathbb{R}^2$. -/
@[simp]
theorem cumulantDomain_rademacherSquareMeasure :
    cumulantDomain rademacherSquareMeasure = Set.univ := by
  refine cumulantDomain_eq_univ_of_ae_norm_le
    (IsProbabilityMeasure.ne_zero rademacherSquareMeasure) (M := Real.sqrt 2) ?_
  rw [rademacherSquareMeasure_def]
  exact ae_nnreal_smul _ (ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr
    ⟨ae_add_measure_iff.mpr ⟨ae_dirac_norm_le_sqrt_two (by norm_num) (by norm_num),
      ae_dirac_norm_le_sqrt_two (by norm_num) (by norm_num)⟩,
      ae_dirac_norm_le_sqrt_two (by norm_num) (by norm_num)⟩,
      ae_dirac_norm_le_sqrt_two (by norm_num) (by norm_num)⟩)

/-- Closed-form exponential Laplace transform of `rademacherSquareMeasure`. -/
theorem expLaplace_rademacherSquareMeasure (θ : EuclideanSpace ℝ (Fin 2)) :
    expLaplace rademacherSquareMeasure θ = Real.cosh (θ 0) * Real.cosh (θ 1) := by
  rw [expLaplace_eq_integral, integral_rademacherSquareMeasure]
  simp only [inner_pair_eq, mul_one, mul_neg, Real.cosh_eq]
  rw [show θ 0 + -θ 1 = θ 0 - θ 1 by ring, show -θ 0 + -θ 1 = -θ 0 - θ 1 by ring]
  simp only [sub_eq_add_neg, Real.exp_add]; ring

/-- Closed-form cumulant generating function of `rademacherSquareMeasure`. -/
theorem mvCgf_rademacherSquareMeasure (θ : EuclideanSpace ℝ (Fin 2)) :
    mvCgf rademacherSquareMeasure θ =
      Real.log (Real.cosh (θ 0)) + Real.log (Real.cosh (θ 1)) := by
  rw [mvCgf_eq_log_expLaplace, expLaplace_rademacherSquareMeasure,
    Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']

/-- Exact first coordinate derivatives of `mvCgf rademacherSquareMeasure`. -/
theorem coordinateDeriv_one_rademacherSquareMeasure (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    TauCeti.coordinateDeriv [i] (mvCgf rademacherSquareMeasure) θ = Real.tanh (θ i) := by
  have hθ : θ ∈ interior (cumulantDomain rademacherSquareMeasure) := by simp
  rw [coordinateDeriv_one_mvCgf_eq_integral hθ i,
    integral_mvTilt_eq_div, expLaplace_rademacherSquareMeasure,
    integral_rademacherSquareMeasure]
  have hc0 := (Real.cosh_pos (θ 0)).ne'; have hc1 := (Real.cosh_pos (θ 1)).ne'
  have hcosh (t : ℝ) : Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by rw [Real.cosh_eq]; ring
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, inner_pair_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_neg, one_mul, neg_one_mul, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  · rw [show (Real.exp (θ 0 + θ 1) + Real.exp (θ 0 + -θ 1) + -Real.exp (-θ 0 + θ 1) +
        -Real.exp (-θ 0 + -θ 1)) / 4 = ((Real.exp (θ 0) - Real.exp (-θ 0)) / 2) *
          ((Real.exp (θ 1) + Real.exp (-θ 1)) / 2) by simp only [Real.exp_add]; ring, hcosh (θ 1)]
    field_simp [hc0, hc1]
  · rw [show (Real.exp (θ 0 + θ 1) + -Real.exp (θ 0 + -θ 1) + Real.exp (-θ 0 + θ 1) +
        -Real.exp (-θ 0 + -θ 1)) / 4 = ((Real.exp (θ 0) + Real.exp (-θ 0)) / 2) *
          ((Real.exp (θ 1) - Real.exp (-θ 1)) / 2) by simp only [Real.exp_add]; ring, hcosh (θ 0)]
    field_simp [hc0, hc1]

/-- Exact gradient of `mvCgf rademacherSquareMeasure`. -/
theorem hasGradientAt_mvCgf_rademacherSquareMeasure (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (mvCgf rademacherSquareMeasure)
      (WithLp.toLp 2 ![Real.tanh (θ 0), Real.tanh (θ 1)]) θ := by
  have hθ : θ ∈ interior (cumulantDomain rademacherSquareMeasure) := by simp
  suffices ∫ x, x ∂(mvTilt rademacherSquareMeasure θ) =
      WithLp.toLp 2 ![Real.tanh (θ 0), Real.tanh (θ 1)] by
    simpa only [this] using hasGradientAt_mvCgf hθ
  ext i
  have hint : Integrable (fun x ↦ x) (mvTilt rademacherSquareMeasure θ) :=
    integrable_id_mvTilt hθ
  have hproj : (∫ x, x ∂(mvTilt rademacherSquareMeasure θ)) i =
      ∫ x, x i ∂(mvTilt rademacherSquareMeasure θ) := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  rw [hproj, ← coordinateDeriv_one_mvCgf_eq_integral hθ i,
    coordinateDeriv_one_rademacherSquareMeasure θ i]
  fin_cases i <;> rfl

/-- `mvTilt rademacherSquareMeasure` is globally injective on $\mathbb{R}^2$. -/
theorem injective_mvTilt_rademacherSquareMeasure :
    Function.Injective (mvTilt rademacherSquareMeasure) := fun θ₁ θ₂ hP ↦ by
  ext i; apply tanh_injective
  rw [← coordinateDeriv_one_rademacherSquareMeasure θ₁ i,
    ← coordinateDeriv_one_rademacherSquareMeasure θ₂ i,
    coordinateDeriv_one_mvCgf_eq_integral (by simp) i,
    coordinateDeriv_one_mvCgf_eq_integral (by simp) i, hP]

/-- Positive definiteness of the Hessian matrix of `mvCgf rademacherSquareMeasure`. -/
theorem posDef_hessianMatrix_rademacherSquareMeasure (θ : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of fun i j : Fin 2 ↦
      TauCeti.coordinateDeriv [i, j] (mvCgf rademacherSquareMeasure) θ).PosDef :=
  posDef_hessianMatrix_mvCgf_of_injective (by simp)
    injective_mvTilt_rademacherSquareMeasure.injOn

/-- Exact third coordinate derivative $\partial_{\theta_0}^3 \kappa_{\rho_\square}(\theta) =
-2\tanh\theta_0\,(1 - \tanh^2\theta_0)$. -/
theorem coordinateDeriv_three_rademacherSquareMeasure_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.coordinateDeriv [0, 0, 0] (mvCgf rademacherSquareMeasure) θ =
      -2 * Real.tanh (θ 0) * (1 - Real.tanh (θ 0) ^ 2) := by
  have hθ : θ ∈ interior (cumulantDomain rademacherSquareMeasure) := by simp
  have hm0 : ∫ y, y 0 ∂(mvTilt rademacherSquareMeasure θ) = Real.tanh (θ 0) := by
    rw [← coordinateDeriv_one_mvCgf_eq_integral hθ 0, coordinateDeriv_one_rademacherSquareMeasure]
  rw [coordinateDeriv_three_mvCgf_eq_centralMoment hθ 0 0 0, hm0,
    integral_mvTilt_eq_div, expLaplace_rademacherSquareMeasure,
    integral_rademacherSquareMeasure]
  set t := Real.tanh (θ 0)
  have ht : t = (Real.exp (θ 0) - Real.exp (-θ 0)) / (2 * Real.cosh (θ 0)) := by
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]; ring
  have hc0 := (Real.cosh_pos (θ 0)).ne'; have hc1 := (Real.cosh_pos (θ 1)).ne'
  have hcosh (u : ℝ) : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by rw [Real.cosh_eq]; ring
  simp only [inner_pair_eq, Matrix.cons_val_zero, mul_one, mul_neg]
  rw [show ((1 - t) * (1 - t) * (1 - t) * Real.exp (θ 0 + θ 1) +
      (1 - t) * (1 - t) * (1 - t) * Real.exp (θ 0 + -θ 1) +
      (-1 - t) * (-1 - t) * (-1 - t) * Real.exp (-θ 0 + θ 1) +
      (-1 - t) * (-1 - t) * (-1 - t) * Real.exp (-θ 0 + -θ 1)) / 4 =
      (((1 - t) ^ 3 * Real.exp (θ 0) + (-1 - t) ^ 3 * Real.exp (-θ 0)) / 2) *
        ((Real.exp (θ 1) + Real.exp (-θ 1)) / 2) by simp only [Real.exp_add]; ring, hcosh (θ 1),
    show (1 - t) ^ 3 * Real.exp (θ 0) + (-1 - t) ^ 3 * Real.exp (-θ 0) =
      (1 + 3 * t ^ 2) * (Real.exp (θ 0) - Real.exp (-θ 0)) -
        (3 * t + t ^ 3) * (Real.exp (θ 0) + Real.exp (-θ 0)) by ring, hcosh (θ 0), ht]
  field_simp [hc0, hc1]; ring

/-- Diagonal Rademacher probability measure $\frac{1}{2}(\delta_{(1, 1)} + \delta_{(-1, -1)})$
supported on $\{x \in \mathbb{R}^2 : x_0 = x_1\}$. -/
noncomputable def diagonalRademacherMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0) •
    (Measure.dirac (WithLp.toLp 2 ![1, 1]) + Measure.dirac (WithLp.toLp 2 ![-1, -1]))

/-- Definitional unfolding of `ProbabilityTheory.diagonalRademacherMeasure`. -/
theorem diagonalRademacherMeasure_def : diagonalRademacherMeasure = (1 / 2 : ℝ≥0) •
    (Measure.dirac (WithLp.toLp 2 ![1, 1]) + Measure.dirac (WithLp.toLp 2 ![-1, -1])) := rfl

instance instIsProbabilityMeasureDiagonalRademacherMeasure :
    IsProbabilityMeasure diagonalRademacherMeasure := by
  constructor
  simp only [diagonalRademacherMeasure, Measure.coe_nnreal_smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
  push_cast; rw [one_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `diagonalRademacherMeasure` is concentrated on $\{x \in \mathbb{R}^2 : x_0 = x_1\}$. -/
theorem ae_diagonalRademacherMeasure_eq :
    ∀ᵐ x ∂diagonalRademacherMeasure, x 0 = x 1 := by
  rw [diagonalRademacherMeasure_def]
  exact ae_nnreal_smul _ (ae_add_measure_iff.mpr ⟨ae_dirac_of _ rfl, ae_dirac_of _ rfl⟩)

/-- The cumulant domain of `diagonalRademacherMeasure` is all of $\mathbb{R}^2$. -/
@[simp]
theorem cumulantDomain_diagonalRademacherMeasure :
    cumulantDomain diagonalRademacherMeasure = Set.univ := by
  refine cumulantDomain_eq_univ_of_ae_norm_le
    (IsProbabilityMeasure.ne_zero diagonalRademacherMeasure) (M := Real.sqrt 2) ?_
  rw [diagonalRademacherMeasure_def]
  exact ae_nnreal_smul _ (ae_add_measure_iff.mpr
    ⟨ae_dirac_norm_le_sqrt_two (by norm_num) (by norm_num),
      ae_dirac_norm_le_sqrt_two (by norm_num) (by norm_num)⟩)

private lemma ae_tilted_diagonalRademacherMeasure_eq (θ : EuclideanSpace ℝ (Fin 2)) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =ᵐ[mvTilt diagonalRademacherMeasure θ]
      fun x ↦ x 1 := by
  rw [Filter.EventuallyEq, ae_iff]
  exact (tilted_absolutelyContinuous diagonalRademacherMeasure _)
    (ae_iff.mp ae_diagonalRademacherMeasure_eq)

/-- Along $v = (1, -1)$, $D^2\kappa_{\rho_{\mathrm{diag}}}(\theta)(v, v) = 0$ everywhere. -/
theorem fderiv_two_diagonalRademacherMeasure_antiDiag_eq_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (mvCgf diagonalRademacherMeasure)) θ
      (WithLp.toLp 2 ![1, -1]) (WithLp.toLp 2 ![1, -1]) = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hθ : θ ∈ interior (cumulantDomain diagonalRademacherMeasure) := by simp
  change fderiv ℝ (fderiv ℝ (mvCgf diagonalRademacherMeasure)) θ v v = 0
  rw [fderiv_two_mvCgf_self_eq_variance hθ v]
  have haeP : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, x⟫_ℝ) =ᵐ[
      mvTilt diagonalRademacherMeasure θ] (fun _ ↦ (0 : ℝ)) :=
    (ae_tilted_diagonalRademacherMeasure_eq θ).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v, hx]
  have hm : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, x⟫_ℝ)
      (mvTilt diagonalRademacherMeasure θ) := by fun_prop
  rw [← covariance_self hm, TauCeti.covariance_congr_ae haeP haeP,
    covariance_self aemeasurable_const]
  exact variance_zero _

/-- Negative witness: `mvTilt diagonalRademacherMeasure` is not injective on
`interior (cumulantDomain diagonalRademacherMeasure)`. -/
theorem not_injOn_mvTilt_diagonalRademacherMeasure :
    ¬ Set.InjOn (mvTilt diagonalRademacherMeasure)
      (interior (cumulantDomain diagonalRademacherMeasure)) := by
  intro hinj
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv : v ≠ 0 := fun hv0 ↦ by
    simpa [v] using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hv0
  have hpos := posDef_hessian_mvCgf_of_injective (θ := 0) (by simp) hinj hv
  rw [fderiv_two_diagonalRademacherMeasure_antiDiag_eq_zero 0] at hpos
  exact lt_irrefl 0 hpos

/-- Negative witness (determinant form): the Hessian matrix of
`mvCgf diagonalRademacherMeasure` is singular ($\det = 0$) at every $\theta \in \mathbb{R}^2$. -/
theorem det_hessianMatrix_diagonalRademacherMeasure_eq_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of fun i j : Fin 2 ↦
      TauCeti.coordinateDeriv [i, j] (mvCgf diagonalRademacherMeasure) θ).det = 0 := by
  have hθ : θ ∈ interior (cumulantDomain diagonalRademacherMeasure) := by simp
  have hae := ae_tilted_diagonalRademacherMeasure_eq θ
  rw [coordinateDeriv_two_mvCgf_eq_covMatrix hθ, Matrix.det_fin_two]
  simp only [TauCeti.covMatrix_apply]
  rw [TauCeti.covariance_congr_ae hae hae, TauCeti.covariance_congr_ae hae .rfl,
    TauCeti.covariance_congr_ae .rfl hae, sub_self]

/-- Negative witness (matrix form): the Hessian matrix of `mvCgf diagonalRademacherMeasure`
is not positive definite at any $\theta \in \mathbb{R}^2$. -/
theorem not_posDef_hessianMatrix_diagonalRademacherMeasure (θ : EuclideanSpace ℝ (Fin 2)) :
    ¬ (Matrix.of fun i j : Fin 2 ↦
      TauCeti.coordinateDeriv [i, j] (mvCgf diagonalRademacherMeasure) θ).PosDef :=
  fun hpd ↦ hpd.det_pos.ne' (det_hessianMatrix_diagonalRademacherMeasure_eq_zero θ)

end PlanarWitnesses

end ProbabilityTheory
