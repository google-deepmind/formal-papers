module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Probability.Moments.SubPhiSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sub-Gaussian Parameter, Gaussian Quadratic-Exponential Integrals, and Binary Variance Proxies

Develops the optimal sub-Gaussian parameter via centered $B(\phi_2)$ seminorms, exact
quadratic-exponential integrals and $\psi_2$ norms of Gaussian laws, Buldygin–Kozachenko
Lemma 1.6 bounding $\mathbb{E}[\exp(t X^2)]$ under `HasSubgaussianMGF`, and the exact
Buldygin–Moskvichova variance-proxy formula for centered asymmetric binary distributions.

## Main declarations

* `ProbabilityTheory.subgaussianParam`, `ProbabilityTheory.rsubgaussianParam`,
  `ProbabilityTheory.subgaussianParam_le_iff`,
  `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_subgaussianParam_lt_top`,
  `ProbabilityTheory.integrable_of_subgaussianParam_lt_top`,
  `ProbabilityTheory.subgaussianParam_zero`, `ProbabilityTheory.rsubgaussianParam_zero`,
  `ProbabilityTheory.subgaussianParam_const`, `ProbabilityTheory.rsubgaussianParam_const`,
  `ProbabilityTheory.subgaussianParam_congr_ae`, `ProbabilityTheory.rsubgaussianParam_congr_ae`,
  `ProbabilityTheory.subgaussianParam_congr_identDistrib`,
  `ProbabilityTheory.rsubgaussianParam_congr_identDistrib`,
  `ProbabilityTheory.subgaussianParam_const_add`, `ProbabilityTheory.rsubgaussianParam_const_add`,
  `ProbabilityTheory.subgaussianParam_const_mul`, `ProbabilityTheory.rsubgaussianParam_const_mul`,
  `ProbabilityTheory.subgaussianParam_neg`, `ProbabilityTheory.rsubgaussianParam_neg`,
  `ProbabilityTheory.subgaussianParam_eq_zero_iff`.
* `ProbabilityTheory.eOrliczPsiNorm_two_le_coe_iff_lintegral`,
  `ProbabilityTheory.eOrliczPsiNorm_two_le_coe_iff_integral`,
  `ProbabilityTheory.lt_eOrliczPsiNorm_two_iff_lintegral`,
  `ProbabilityTheory.integral_exp_mul_sq_gaussianReal_zero`,
  `ProbabilityTheory.lintegral_exp_mul_sq_gaussianReal_zero_eq_top`,
  `ProbabilityTheory.eOrliczPsiNorm_two_id_gaussianReal_zero`,
  `ProbabilityTheory.eOrliczPsiNorm_two_id_gaussianReal_zero_one`,
  `ProbabilityTheory.psiOrliczNorm_two_id_gaussianReal_zero_one`,
  `ProbabilityTheory.subgaussianParam_id_gaussianReal`,
  `ProbabilityTheory.rsubgaussianParam_id_gaussianReal`,
  `ProbabilityTheory.subgaussianParam_id_rademacherMeasure`,
  `ProbabilityTheory.rsubgaussianParam_id_rademacherMeasure`.
* `ProbabilityTheory.lintegral_exp_mul_sq_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.integral_exp_mul_sq_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.eOrliczPsiNorm_two_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.eOrliczPsiNorm_two_sub_integral_le_subgaussianParam`.
* `ProbabilityTheory.binaryCenteredMeasure`, `ProbabilityTheory.binarySubgaussianCoeff`,
  `ProbabilityTheory.binarySubgaussianCoeff_pos`, `ProbabilityTheory.binaryCenteredMeasure_inv`,
  `ProbabilityTheory.binarySubgaussianCoeff_inv`, `ProbabilityTheory.mgf_id_binaryCenteredMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_binaryCenteredMeasure`,
  `ProbabilityTheory.integral_id_binaryCenteredMeasure`,
  `ProbabilityTheory.integrable_exp_mul_id_binaryCenteredMeasure`,
  `ProbabilityTheory.exp_mgf_binaryCentered_le`,
  `ProbabilityTheory.subgaussianParam_id_binaryCenteredMeasure`,
  `ProbabilityTheory.rsubgaussianParam_id_binaryCenteredMeasure`,
  `ProbabilityTheory.exists_nontrivial_subgaussianParam_witness`.

## References

* Lasse Leskelä, Matvei Zhukov, *Sharp constants relating the sub-Gaussian norm and the
  sub-Gaussian parameter*, arXiv:2507.05928 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Optimal sub-Gaussian parameter `subgaussianParam` and `rsubgaussianParam` -/

section SubgaussianParam

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **optimal extended sub-Gaussian parameter** $\tau(X) \in [0, \infty]$ of a real random
variable $X$ under $\mu$, defined as the centered $B(\phi_2)$ seminorm
$\|X - \mu[X]\|_{B(\phi_2)}$. -/
@[expose] def subgaussianParam (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  subPhiENorm subgaussianGen ⊤ (fun ω ↦ X ω - μ[X]) μ

/-- Definitional expansion of `ProbabilityTheory.subgaussianParam`. -/
lemma subgaussianParam_def (X : Ω → ℝ) (μ : Measure Ω) :
    subgaussianParam X μ = subPhiENorm subgaussianGen ⊤ (fun ω ↦ X ω - μ[X]) μ := rfl

/-- The **optimal real-valued sub-Gaussian parameter** $\tau(X).\mathrm{toReal} \in [0, \infty)$. -/
@[expose] def rsubgaussianParam (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (subgaussianParam X μ).toReal

/-- Definitional expansion of `ProbabilityTheory.rsubgaussianParam`. -/
lemma rsubgaussianParam_def (X : Ω → ℝ) (μ : Measure Ω) :
    rsubgaussianParam X μ = (subgaussianParam X μ).toReal := rfl

/-- Nonnegativity of `rsubgaussianParam`. -/
theorem rsubgaussianParam_nonneg (X : Ω → ℝ) (μ : Measure Ω) : 0 ≤ rsubgaussianParam X μ :=
  ENNReal.toReal_nonneg

/-- When `μ[X] = 0`, `subgaussianParam X μ` coincides with `subPhiENorm subgaussianGen ⊤ X μ`. -/
theorem subgaussianParam_eq_subPhiENorm_of_integral_eq_zero {X : Ω → ℝ} {μ : Measure Ω}
    (h : μ[X] = 0) : subgaussianParam X μ = subPhiENorm subgaussianGen ⊤ X μ := by
  rw [subgaussianParam_def]; simp_rw [h, sub_zero]

/-- Characterization of `subgaussianParam X μ ≤ τ` via Mathlib's `HasSubgaussianMGF` for the
centered variable `fun ω ↦ X ω - μ[X]`. -/
theorem subgaussianParam_le_iff {X : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω} :
    subgaussianParam X μ ≤ (τ : ℝ≥0∞) ↔ HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) (τ ^ 2) μ := by
  rw [subgaussianParam_def, subPhiENorm_subgaussianGen_le_iff]

/-- If `subgaussianParam X μ < ⊤`, then `fun ω ↦ X ω - μ[X]` achieves `HasSubgaussianMGF` at
the squared infimum parameter `(subgaussianParam X μ).toNNReal ^ 2`. -/
theorem hasSubgaussianMGF_sub_integral_of_subgaussianParam_lt_top {X : Ω → ℝ} {μ : Measure Ω}
    (hfin : subgaussianParam X μ < ⊤) :
    HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) ((subgaussianParam X μ).toNNReal ^ 2) μ :=
  subgaussianParam_le_iff.mp (ENNReal.coe_toNNReal hfin.ne).ge

/-- On a finite measure space, finite `subgaussianParam X μ` implies Bochner integrability
of `X`. -/
theorem integrable_of_subgaussianParam_lt_top {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hfin : subgaussianParam X μ < ⊤) : Integrable X μ := by
  have hsub := hasSubgaussianMGF_sub_integral_of_subgaussianParam_lt_top hfin
  have hint_sub : Integrable (fun ω ↦ X ω - μ[X]) μ := by
    refine ((hsub.integrable_exp_mul 1).add (hsub.integrable_exp_mul (-1))).mono'
      hsub.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, one_mul, neg_one_mul]
    have h1 := Real.add_one_le_exp (X ω - μ[X])
    have h2 := Real.add_one_le_exp (-(X ω - μ[X]))
    rcases abs_choice (X ω - μ[X]) with hpos | hneg
    · rw [hpos]; linarith [Real.exp_pos (-(X ω - μ[X]))]
    · rw [hneg]; linarith [Real.exp_pos (X ω - μ[X])]
  exact (hint_sub.add (integrable_const μ[X])).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)

/-- The zero random variable has `subgaussianParam` equal to `0`. -/
@[simp] theorem subgaussianParam_zero (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    subgaussianParam (0 : Ω → ℝ) μ = 0 := by
  rw [subgaussianParam_eq_subPhiENorm_of_integral_eq_zero (by simp), subPhiENorm_zero]

/-- The zero random variable has `rsubgaussianParam` equal to `0`. -/
@[simp] theorem rsubgaussianParam_zero (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    rsubgaussianParam (0 : Ω → ℝ) μ = 0 := by
  rw [rsubgaussianParam_def, subgaussianParam_zero, ENNReal.toReal_zero]

/-- Any constant function has `subgaussianParam` equal to `0`. -/
@[simp] theorem subgaussianParam_const (c : ℝ) (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    subgaussianParam (fun _ ↦ c) μ = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · exact le_antisymm (subgaussianParam_le_iff.mpr ⟨fun _ ↦ integrable_zero_measure, fun t ↦ by
      rw [mgf_zero_measure]; exact (Real.exp_pos _).le⟩) zero_le
  · rw [subgaussianParam_def, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [sub_self]; exact subPhiENorm_zero subgaussianGen ⊤ μ

/-- Any constant function has `rsubgaussianParam` equal to `0`. -/
@[simp] theorem rsubgaussianParam_const (c : ℝ) (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    rsubgaussianParam (fun _ ↦ c) μ = 0 := by
  rw [rsubgaussianParam_def, subgaussianParam_const, ENNReal.toReal_zero]

/-- Almost-everywhere congruence invariance of `subgaussianParam`. -/
theorem subgaussianParam_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    subgaussianParam X μ = subgaussianParam Y μ := by
  rw [subgaussianParam_def, subgaussianParam_def, integral_congr_ae hXY]
  exact subPhiENorm_congr (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])

/-- Almost-everywhere congruence invariance of `rsubgaussianParam`. -/
theorem rsubgaussianParam_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    rsubgaussianParam X μ = rsubgaussianParam Y μ := by
  rw [rsubgaussianParam_def, rsubgaussianParam_def, subgaussianParam_congr_ae hXY]

/-- Distributional invariance of `subgaussianParam`. -/
theorem subgaussianParam_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    {μ' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} (hXY : IdentDistrib X Y μ μ') :
    subgaussianParam X μ = subgaussianParam Y μ' := by
  rw [subgaussianParam_def, subgaussianParam_def, hXY.integral_eq]
  exact subPhiENorm_congr_identDistrib (hXY.comp (measurable_id.sub_const (∫ ω', Y ω' ∂μ')))

/-- Distributional invariance of `rsubgaussianParam`. -/
theorem rsubgaussianParam_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    {μ' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} (hXY : IdentDistrib X Y μ μ') :
    rsubgaussianParam X μ = rsubgaussianParam Y μ' := by
  rw [rsubgaussianParam_def, rsubgaussianParam_def, subgaussianParam_congr_identDistrib hXY]

/-- Translation invariance of `subgaussianParam` under additive constants. -/
theorem subgaussianParam_const_add {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] (c : ℝ)
    (X : Ω → ℝ) : subgaussianParam (fun ω ↦ c + X ω) μ = subgaussianParam X μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · have hz : ∀ Z : Ω → ℝ, subgaussianParam Z (0 : Measure Ω) = 0 := fun Z ↦ le_antisymm
      (subgaussianParam_le_iff.mpr ⟨fun _ ↦ integrable_zero_measure, fun t ↦ by
        rw [mgf_zero_measure]; exact (Real.exp_pos _).le⟩) zero_le
    rw [hz, hz]
  · by_cases hX : Integrable X μ
    · rw [subgaussianParam_def, subgaussianParam_def, integral_add (integrable_const c) hX,
        integral_const, probReal_univ, smul_eq_mul, one_mul]; congr 1; ext ω; ring
    · have hcX : ¬ Integrable (fun ω ↦ c + X ω) μ := fun hint ↦
        hX ((hint.sub (integrable_const c)).congr (ae_of_all _ fun ω ↦ add_sub_cancel_left c (X ω)))
      rw [show subgaussianParam (fun ω ↦ c + X ω) μ = ⊤ from by
          by_contra h; exact hcX (integrable_of_subgaussianParam_lt_top (lt_top_iff_ne_top.mpr h)),
        show subgaussianParam X μ = ⊤ from by
          by_contra h; exact hX (integrable_of_subgaussianParam_lt_top (lt_top_iff_ne_top.mpr h))]

/-- Translation invariance of `rsubgaussianParam` under additive constants. -/
theorem rsubgaussianParam_const_add {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] (c : ℝ)
    (X : Ω → ℝ) : rsubgaussianParam (fun ω ↦ c + X ω) μ = rsubgaussianParam X μ := by
  rw [rsubgaussianParam_def, rsubgaussianParam_def, subgaussianParam_const_add]

/-- Positive homogeneity of `subgaussianParam`. -/
theorem subgaussianParam_const_mul {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] (c : ℝ)
    (X : Ω → ℝ) :
    subgaussianParam (fun ω ↦ c * X ω) μ = ENNReal.ofReal |c| * subgaussianParam X μ := by
  rw [subgaussianParam_def, subgaussianParam_def,
    show (fun ω ↦ c * X ω - μ[fun ω' ↦ c * X ω']) = fun ω ↦ c * (X ω - μ[X]) from
      funext fun ω ↦ by rw [integral_const_mul]; ring]
  exact subPhiENorm_const_mul (fun x _ ↦ by simp [subgaussianGen_apply]) c

/-- Positive homogeneity of `rsubgaussianParam`. -/
theorem rsubgaussianParam_const_mul {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] (c : ℝ)
    (X : Ω → ℝ) : rsubgaussianParam (fun ω ↦ c * X ω) μ = |c| * rsubgaussianParam X μ := by
  rw [rsubgaussianParam_def, subgaussianParam_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), rsubgaussianParam_def]

/-- Negation invariance of `subgaussianParam`. -/
theorem subgaussianParam_neg (X : Ω → ℝ) (μ : Measure Ω) :
    subgaussianParam (-X) μ = subgaussianParam X μ := by
  rw [subgaussianParam_def, subgaussianParam_def,
    show (fun ω ↦ (-X) ω - μ[-X]) = -(fun ω ↦ X ω - μ[X]) from
      funext fun ω ↦ by simp only [Pi.neg_apply, integral_neg]; ring]
  exact subPhiENorm_neg (fun x _ ↦ by simp [subgaussianGen_apply])

/-- Negation invariance of `rsubgaussianParam`. -/
theorem rsubgaussianParam_neg (X : Ω → ℝ) (μ : Measure Ω) :
    rsubgaussianParam (-X) μ = rsubgaussianParam X μ := by
  rw [rsubgaussianParam_def, subgaussianParam_neg, rsubgaussianParam_def]

/-- On a probability space, `subgaussianParam X μ = 0` if and only if `X` is almost surely equal
to its expectation. -/
theorem subgaussianParam_eq_zero_iff {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] :
    subgaussianParam X μ = 0 ↔ X =ᵐ[μ] fun _ ↦ μ[X] := by
  rw [subgaussianParam_def, subPhiENorm_eq_zero_iff isSubPhiGen_subgaussianGen.1.lam₀_pos
    isSubPhiGen_subgaussianGen.1.map_zero isSubPhiGen_subgaussianGen.1.continuousOn]
  exact ⟨fun h ↦ h.mono fun _ hω ↦ sub_eq_zero.mp hω, fun h ↦ h.mono fun _ hω ↦ sub_eq_zero.mpr hω⟩

end SubgaussianParam

/-! ### $\psi_2$ characterization, Gaussian squared-exponential integrals, and Rademacher -/

section PsiTwoAndGaussian

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Sub-Gaussian $\psi_2$ threshold characterization (extended integral)**: on a probability
space, for an a.e.-strongly-measurable `X` and `c > 0`,
`eOrliczPsiNorm 2 X μ ≤ c` if and only if `∫⁻ ω, ENNReal.ofReal (exp ((X ω)^2 / c^2)) ∂μ ≤ 2`. -/
theorem eOrliczPsiNorm_two_le_coe_iff_lintegral {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {c : ℝ≥0} (hc : 0 < c) :
    eOrliczPsiNorm 2 X μ ≤ (c : ℝ≥0∞) ↔
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω) ^ 2 / (c : ℝ) ^ 2)) ∂μ ≤ 2 := by
  rw [eOrliczPsiNorm_le_coe_iff zero_lt_two hX hc]
  have hadd : ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω) ^ 2 / (c : ℝ) ^ 2)) ∂μ =
      (∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) ∂μ) + 1 := by
    simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp ((X ω) ^ 2 / (c : ℝ) ^ 2)) =
        ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) + 1 from fun ω ↦ by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
          (psiOrlicz_nonneg 2 (div_nonneg (abs_nonneg _) c.coe_nonneg)) zero_le_one,
        psiOrlicz_def, Real.rpow_two, div_pow, sq_abs, sub_add_cancel]]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rw [hadd, show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).symm

/-- **Sub-Gaussian $\psi_2$ threshold characterization (Bochner integral)**: when
`ω ↦ exp ((X ω)^2 / c^2)` is integrable, `eOrliczPsiNorm 2 X μ ≤ c` if and only if
`∫ ω, exp ((X ω)^2 / c^2) ∂μ ≤ 2`. -/
theorem eOrliczPsiNorm_two_le_coe_iff_integral {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {c : ℝ≥0} (hc : 0 < c)
    (hint : Integrable (fun ω ↦ Real.exp ((X ω) ^ 2 / (c : ℝ) ^ 2)) μ) :
    eOrliczPsiNorm 2 X μ ≤ (c : ℝ≥0∞) ↔ ∫ ω, Real.exp ((X ω) ^ 2 / (c : ℝ) ^ 2) ∂μ ≤ 2 := by
  rw [eOrliczPsiNorm_two_le_coe_iff_lintegral hX hc,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff zero_le_two]

/-- Strict $\psi_2$ lower-bound characterization via the extended quadratic-exponential integral. -/
theorem lt_eOrliczPsiNorm_two_iff_lintegral {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {c : ℝ≥0} (hc : 0 < c) :
    (c : ℝ≥0∞) < eOrliczPsiNorm 2 X μ ↔
      2 < ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω) ^ 2 / (c : ℝ) ^ 2)) ∂μ :=
  not_le.symm.trans ((not_congr (eOrliczPsiNorm_two_le_coe_iff_lintegral hX hc)).trans not_le)

/-- **Exact standard Gaussian quadratic-exponential integral**: for $t < 1 / 2$,
`x ↦ exp (t * x^2)` is integrable under `gaussianReal 0 1` with integral `(√(1 - 2 * t))⁻¹`. -/
theorem integral_exp_mul_sq_gaussianReal_zero {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  set b : ℝ := 1 / 2 - t
  have hb : 0 < b := sub_pos.mpr ht
  have hcomb : ∀ x : ℝ, Real.exp (t * x ^ 2) * gaussianPDFReal 0 1 x =
      (√(2 * Real.pi))⁻¹ * Real.exp (-b * x ^ 2) := fun x ↦ by
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [mul_comm (Real.exp (t * x ^ 2)), mul_assoc, ← Real.exp_add]; congr 2; dsimp [b]; ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    simpa only [toReal_gaussianPDF] using ((integrable_exp_neg_mul_sq hb).const_mul
      (√(2 * Real.pi))⁻¹).congr (ae_of_all _ fun x ↦ (hcomb x).symm)
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _), hcomb, integral_const_mul,
    integral_gaussian b]
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    show (2 * Real.pi)⁻¹ * (Real.pi / b) = (1 - 2 * t)⁻¹ by
      rw [show 1 - 2 * t = 2 * b by dsimp [b]; ring]; field_simp [Real.pi_pos.ne', hb.ne'],
    Real.sqrt_inv]

/-- **Blow-up of the standard Gaussian quadratic-exponential integral at $t \ge 1 / 2$**. -/
theorem lintegral_exp_mul_sq_gaussianReal_zero_eq_top {t : ℝ} (ht : 1 / 2 ≤ t) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2)) ∂(gaussianReal 0 1) = ⊤ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  set c : ℝ := (√(2 * Real.pi))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hpt : ∀ x : ℝ, ENNReal.ofReal c ≤
      gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (t * x ^ 2)) := fun x ↦ by
    rw [gaussianPDF_def, gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc.le (Real.one_le_exp (by
      rw [show -(x ^ 2) / 2 + t * x ^ 2 = (t - 1 / 2) * x ^ 2 by ring]
      exact mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg x))))
  refine top_unique (le_trans ?_ (lintegral_mono hpt))
  rw [lintegral_const, Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

private lemma eOrliczPsiNorm_id_map {Ω' : Type*} [MeasurableSpace Ω'] {α : ℝ} (hα : 0 < α)
    {μ : Measure Ω'} {f : Ω' → ℝ} (hf : AEMeasurable f μ) :
    eOrliczPsiNorm α (id : ℝ → ℝ) (μ.map f) = eOrliczPsiNorm α f μ := by
  rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]
  refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz α (|x| / (c : ℝ))) :=
    (ENNReal.continuous_ofReal.comp ((continuousOn_psiOrlicz hα).comp_continuous
      (continuous_abs.div_const (c : ℝ)) fun _ ↦ div_nonneg (abs_nonneg _) c.coe_nonneg)).measurable
  simp_rw [id_eq]; rw [lintegral_map' hm.aemeasurable hf]

/-- **Exact $\psi_2$ Orlicz norm of a centered Gaussian**: for every variance $v \ge 0$,
`eOrliczPsiNorm 2 id (gaussianReal 0 v) = ENNReal.ofReal (√((8 / 3) * v))`. -/
theorem eOrliczPsiNorm_two_id_gaussianReal_zero (v : ℝ≥0) :
    eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 v) =
      ENNReal.ofReal (√((8 / 3 : ℝ) * (v : ℝ))) := by
  have hstd : eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = ENNReal.ofReal (√(8 / 3 : ℝ)) := by
    have hiff : ∀ c : ℝ≥0, 0 < c →
        (eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) ≤ (c : ℝ≥0∞) ↔
          √(8 / 3 : ℝ) ≤ (c : ℝ)) := fun c hc ↦ by
      rw [eOrliczPsiNorm_two_le_coe_iff_lintegral aestronglyMeasurable_id hc]
      have hc2 : 0 < (c : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr hc)
      simp_rw [id_eq, show ∀ x : ℝ, x ^ 2 / (c : ℝ) ^ 2 = ((c : ℝ) ^ 2)⁻¹ * x ^ 2 from
        fun _ ↦ div_eq_inv_mul _ _]
      rcases lt_or_ge ((c : ℝ) ^ 2)⁻¹ (1 / 2 : ℝ) with hlt | hge
      · obtain ⟨hint, heq⟩ := integral_exp_mul_sq_gaussianReal_zero hlt
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          heq, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff zero_le_two]
        have hpos : 0 < 1 - 2 * ((c : ℝ) ^ 2)⁻¹ := by linarith
        rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hpos), mul_comm 2, ← div_le_iff₀ zero_lt_two,
          Real.le_sqrt (by norm_num) hpos.le, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
          show 1 / 4 ≤ 1 - 2 * ((c : ℝ) ^ 2)⁻¹ ↔ 2 * ((c : ℝ) ^ 2)⁻¹ ≤ 3 / 4 by
            constructor <;> intro h <;> linarith,
          mul_inv_le_iff₀ hc2, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
          ← div_le_iff₀' (by norm_num : (0 : ℝ) < 3), show (2 * 4 : ℝ) / 3 = 8 / 3 by norm_num]
        exact (Real.sqrt_le_left c.coe_nonneg).symm
      · rw [lintegral_exp_mul_sq_gaussianReal_zero_eq_top hge]
        refine ⟨fun htop ↦ absurd htop (by simp), fun hle ↦ ?_⟩
        have hsq : 8 / 3 ≤ (c : ℝ) ^ 2 := (Real.sqrt_le_left c.coe_nonneg).mp hle
        have hle2 : (c : ℝ) ^ 2 ≤ 2 :=
          ((le_inv_comm₀ hc2 (by norm_num : (0 : ℝ) < 1 / 2)).mpr hge).trans_eq (by norm_num)
        linarith
    set c₀ : ℝ≥0 := ⟨√(8 / 3 : ℝ), Real.sqrt_nonneg _⟩
    have hc₀ : 0 < c₀ := NNReal.coe_pos.mp (Real.sqrt_pos.mpr (by norm_num))
    refine le_antisymm ((hiff c₀ hc₀).mpr le_rfl |>.trans_eq ENNReal.ofReal_coe_nnreal.symm) ?_
    by_contra hlt; push Not at hlt
    have hfin : eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) < ⊤ :=
      lt_trans hlt ENNReal.ofReal_lt_top
    set d : ℝ≥0 := max (eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1)).toNNReal (c₀ / 2)
    have hlt' : eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) < (c₀ : ℝ≥0∞) := by
      rwa [← ENNReal.ofReal_coe_nnreal]
    have hto_lt : (eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1)).toNNReal < c₀ := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin.ne]; exact hlt'
    have hd_lt : (d : ℝ) < √(8 / 3 : ℝ) := by
      change (max _ _ : ℝ) < (c₀ : ℝ)
      rw [max_lt_iff]; exact ⟨by exact_mod_cast hto_lt, half_lt_self hc₀⟩
    linarith [(hiff d (lt_of_lt_of_le (half_pos hc₀) (le_max_right _ _))).mp
      (by rw [← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_le_coe]; exact le_max_left _ _), hd_lt]
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; exact NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg).symm
  rw [hmap, eOrliczPsiNorm_id_map zero_lt_two (by fun_prop),
    show (fun x : ℝ ↦ √(v : ℝ) * x) = fun x ↦ √(v : ℝ) * (id : ℝ → ℝ) x from rfl,
    eOrliczPsiNorm_const_mul zero_lt_two, hstd, abs_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul v.coe_nonneg, mul_comm (v : ℝ)]

/-- Exact extended $\psi_2$ Orlicz norm of the standard Gaussian:
`eOrliczPsiNorm 2 id (gaussianReal 0 1) = ENNReal.ofReal (√(8 / 3))`. -/
theorem eOrliczPsiNorm_two_id_gaussianReal_zero_one :
    eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = ENNReal.ofReal (√(8 / 3)) := by
  simpa using eOrliczPsiNorm_two_id_gaussianReal_zero 1

/-- Exact real-valued $\psi_2$ Orlicz norm of the standard Gaussian:
`psiOrliczNorm 2 id (gaussianReal 0 1) = √(8 / 3)`. -/
theorem psiOrliczNorm_two_id_gaussianReal_zero_one :
    psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = √(8 / 3) := by
  rw [psiOrliczNorm_def, eOrliczPsiNorm_two_id_gaussianReal_zero_one, ENNReal.toReal_ofReal (by
    positivity)]

/-- Exact `subgaussianParam` of a real Gaussian distribution `gaussianReal m v`: `√v`. -/
theorem subgaussianParam_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    subgaussianParam (id : ℝ → ℝ) (gaussianReal m v) = ENNReal.ofReal (√(v : ℝ)) := by
  rw [show subgaussianParam (id : ℝ → ℝ) (gaussianReal m v) =
      subPhiENorm subgaussianGen ⊤ id (gaussianReal 0 v) by
    rw [subgaussianParam_def, show ∫ x : ℝ, (id : ℝ → ℝ) x ∂(gaussianReal m v) = m from
      integral_id_gaussianReal]
    exact subPhiENorm_congr_identDistrib ⟨(measurable_id.sub_const m).aemeasurable,
      aemeasurable_id, by simpa [sub_self] using gaussianReal_map_sub_const (μ := m) (v := v) m⟩]
  set σ₀ : ℝ≥0 := ⟨√(v : ℝ), Real.sqrt_nonneg _⟩
  refine le_antisymm (by
    rw [show ENNReal.ofReal (√(v : ℝ)) = (σ₀ : ℝ≥0∞) by rw [← ENNReal.ofReal_coe_nnreal]; rfl,
      subPhiENorm_subgaussianGen_le_iff,
      show σ₀ ^ 2 = v from NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg)]
    exact ⟨integrable_exp_mul_gaussianReal, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩) (by
    rw [subPhiENorm_def]; refine le_iInf₂ fun τ hτ ↦ ?_
    rw [hasSubPhiMGF_subgaussianGen_iff] at hτ
    have hmgf := hτ.mgf_le 1; rw [mgf_id_gaussianReal] at hmgf
    simp only [zero_add, one_pow, mul_one, NNReal.coe_pow, Real.exp_le_exp] at hmgf
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨τ.coe_nonneg, by linarith⟩))

/-- Exact `rsubgaussianParam` of `gaussianReal m v`: `√v`. -/
theorem rsubgaussianParam_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    rsubgaussianParam (id : ℝ → ℝ) (gaussianReal m v) = √(v : ℝ) := by
  rw [rsubgaussianParam_def, subgaussianParam_id_gaussianReal,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Exact `subgaussianParam` of the Rademacher law: `1`. -/
theorem subgaussianParam_id_rademacherMeasure : subgaussianParam (id : ℝ → ℝ)
    TauCeti.Probability.rademacherMeasure = 1 := by
  rw [subgaussianParam_eq_subPhiENorm_of_integral_eq_zero (by
    simp [TauCeti.Probability.integral_id_rademacherMeasure]), subPhiENorm_id_rademacherMeasure]

/-- Exact `rsubgaussianParam` of the Rademacher law: `1`. -/
theorem rsubgaussianParam_id_rademacherMeasure : rsubgaussianParam (id : ℝ → ℝ)
    TauCeti.Probability.rademacherMeasure = 1 := by
  rw [rsubgaussianParam_def, subgaussianParam_id_rademacherMeasure, ENNReal.toReal_one]

end PsiTwoAndGaussian

/-! ### Buldygin–Kozachenko Lemma 1.6: quadratic-exponential integrability -/

section BuldyginKozachenko

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Buldygin–Kozachenko Lemma 1.6 (extended integral)**: if `HasSubgaussianMGF X (σ ^ 2) μ` on
a probability space and `0 ≤ t` satisfies `2 * t * σ ^ 2 < 1`, then
`∫⁻ ω, ENNReal.ofReal (exp (t * (X ω)^2)) ∂μ ≤ ENNReal.ofReal ((√(1 - 2 * t * σ^2))⁻¹)`. -/
theorem lintegral_exp_mul_sq_le_of_hasSubgaussianMGF {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ : ℝ≥0} (hX : HasSubgaussianMGF X (σ ^ 2) μ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 2 * t * (σ : ℝ) ^ 2 < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (X ω) ^ 2)) ∂μ ≤
      ENNReal.ofReal ((√(1 - 2 * t * (σ : ℝ) ^ 2))⁻¹) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hgau : ∀ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2)) =
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (√(2 * t) * u * x)) ∂γ := fun x ↦ by
    rw [show Real.exp (t * x ^ 2) = mgf id γ (√(2 * t) * x) by
      rw [mgf_id_gaussianReal]; simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
        Real.sq_sqrt (mul_nonneg zero_le_two ht0)]; congr 1; ring]
    change ENNReal.ofReal (∫ u : ℝ, Real.exp ((√(2 * t) * x) * u) ∂γ) = _
    rw [show (∫ u : ℝ, Real.exp ((√(2 * t) * x) * u) ∂γ) =
        ∫ u : ℝ, Real.exp (√(2 * t) * u * x) ∂γ from
      integral_congr_ae (ae_of_all _ fun u ↦ congrArg Real.exp (by ring))]
    exact ofReal_integral_eq_lintegral_ofReal ((integrable_exp_mul_gaussianReal
        (√(2 * t) * x)).congr (ae_of_all _ fun u ↦ congrArg Real.exp (by ring)))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hmeas : AEMeasurable
      (Function.uncurry fun ω (u : ℝ) ↦ ENNReal.ofReal (Real.exp (√(2 * t) * u * X ω)))
      (μ.prod γ) := by
    have hXfst : AEMeasurable (fun p : Ω × ℝ ↦ X p.1) (μ.prod γ) :=
      hX.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (((measurable_snd.aemeasurable.const_mul (√(2 * t))).mul hXfst).exp).ennreal_ofReal
  simp_rw [hgau]; rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ u : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (√(2 * t) * u * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((t * (σ : ℝ) ^ 2) * u ^ 2)) := fun u ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul (√(2 * t) * u))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((hX.mgf_le (√(2 * t) * u)).trans_eq ?_)
    simp only [NNReal.coe_pow, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two ht0)]; congr 1; ring
  obtain ⟨hint_g, heq_g⟩ :=
    integral_exp_mul_sq_gaussianReal_zero (t := t * (σ : ℝ) ^ 2) (by linarith)
  refine (lintegral_mono hinner).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    heq_g, show 1 - 2 * (t * (σ : ℝ) ^ 2) = 1 - 2 * t * (σ : ℝ) ^ 2 by ring]

/-- **Buldygin–Kozachenko Lemma 1.6 (Bochner integral)**: if `HasSubgaussianMGF X (σ ^ 2) μ` on a
probability space and `0 ≤ t` satisfies `2 * t * σ ^ 2 < 1`, then `ω ↦ exp (t * (X ω) ^ 2)` is
integrable with integral at most `(√(1 - 2 * t * σ ^ 2))⁻¹`. -/
theorem integral_exp_mul_sq_le_of_hasSubgaussianMGF {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ : ℝ≥0} (hX : HasSubgaussianMGF X (σ ^ 2) μ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 2 * t * (σ : ℝ) ^ 2 < 1) : Integrable (fun ω ↦ Real.exp (t * (X ω) ^ 2)) μ ∧
      ∫ ω, Real.exp (t * (X ω) ^ 2) ∂μ ≤ (√(1 - 2 * t * (σ : ℝ) ^ 2))⁻¹ := by
  have hint : Integrable (fun ω ↦ Real.exp (t * (X ω) ^ 2)) μ :=
    ⟨(Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).comp_aestronglyMeasurable
        hX.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr
        ((lintegral_exp_mul_sq_le_of_hasSubgaussianMGF hX ht0 ht).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lintegral_exp_mul_sq_le_of_hasSubgaussianMGF hX ht0 ht)

/-- On a probability space, `HasSubgaussianMGF X (σ ^ 2) μ` implies
`eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal (√(8 / 3) * σ)`. -/
theorem eOrliczPsiNorm_two_le_of_hasSubgaussianMGF {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ : ℝ≥0} (hX : HasSubgaussianMGF X (σ ^ 2) μ) :
    eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal (√(8 / 3 : ℝ) * (σ : ℝ)) := by
  rcases eq_or_lt_of_le (zero_le (a := σ)) with rfl | hσ
  · have hX0 : HasSubgaussianMGF X 0 μ := by simpa only [sq, mul_zero] using hX
    rw [eOrliczPsiNorm_congr_ae hX0.ae_eq_zero_of_hasSubgaussianMGF_zero,
      eOrliczPsiNorm_zero zero_lt_two]; exact zero_le
  · set c : ℝ≥0 := ⟨√(8 / 3 : ℝ) * (σ : ℝ), by positivity⟩
    have hc : 0 < c := NNReal.coe_pos.mp (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ)
    have hcsq : (c : ℝ) ^ 2 = (8 / 3 : ℝ) * (σ : ℝ) ^ 2 := by
      change (√(8 / 3 : ℝ) * (σ : ℝ)) ^ 2 = _; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have ht : 2 * ((c : ℝ) ^ 2)⁻¹ * (σ : ℝ) ^ 2 < 1 := by
      rw [hcsq]; field_simp [(NNReal.coe_pos.mpr hσ).ne']; norm_num
    have hval : (√(1 - 2 * ((c : ℝ) ^ 2)⁻¹ * (σ : ℝ) ^ 2))⁻¹ = 2 := by
      rw [hcsq, show 1 - 2 * ((8 / 3 : ℝ) * (σ : ℝ) ^ 2)⁻¹ * (σ : ℝ) ^ 2 = 1 / 4 by
          field_simp [(NNReal.coe_pos.mpr hσ).ne']; norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two, one_div, inv_inv]
    have hlint := lintegral_exp_mul_sq_le_of_hasSubgaussianMGF hX (by positivity) ht
    rw [hval, ENNReal.ofReal_ofNat] at hlint
    rw [show ENNReal.ofReal (√(8 / 3 : ℝ) * (σ : ℝ)) = (c : ℝ≥0∞) by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl]
    refine (eOrliczPsiNorm_two_le_coe_iff_lintegral hX.aestronglyMeasurable hc).mpr ?_
    simpa [div_eq_inv_mul] using hlint

/-- Sharp comparison between the centered $\psi_2$ Orlicz norm and `subgaussianParam`:
on a probability space,
`eOrliczPsiNorm 2 (fun ω ↦ X ω - μ[X]) μ ≤ ENNReal.ofReal (√(8 / 3)) * subgaussianParam X μ`. -/
theorem eOrliczPsiNorm_two_sub_integral_le_subgaussianParam (X : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    eOrliczPsiNorm 2 (fun ω ↦ X ω - μ[X]) μ ≤
      ENNReal.ofReal (√(8 / 3 : ℝ)) * subgaussianParam X μ := by
  by_cases hfin : subgaussianParam X μ < ⊤
  · refine (eOrliczPsiNorm_two_le_of_hasSubgaussianMGF
      (hasSubgaussianMGF_sub_integral_of_subgaussianParam_lt_top hfin)).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toNNReal hfin.ne]
  · rw [top_unique (not_lt.mp hfin),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).ne']
    exact le_top

end BuldyginKozachenko

/-! ### Buldygin–Moskvichova binary variance proxy and separation witnesses -/

section BinaryVarianceProxy

/-- The centered two-point measure supported on `a` (with weight `u / (1 + u)`) and `-(u * a)`
(with weight `1 / (1 + u)`). -/
@[expose] def binaryCenteredMeasure (u a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (u / (1 + u)) • Measure.dirac a +
    ENNReal.ofReal (1 / (1 + u)) • Measure.dirac (-(u * a))

/-- Definitional expansion of `ProbabilityTheory.binaryCenteredMeasure`. -/
lemma binaryCenteredMeasure_def (u a : ℝ) : binaryCenteredMeasure u a =
    ENNReal.ofReal (u / (1 + u)) • Measure.dirac a +
      ENNReal.ofReal (1 / (1 + u)) • Measure.dirac (-(u * a)) := rfl

/-- The Buldygin–Moskvichova sub-Gaussian coefficient $\tau(u)$ for a centered binary law with
asymmetry ratio $u > 0$: $\tau(1) = 1$ and $\tau(u) = \sqrt{(u^2 - 1) / (2 \log u)}$ for
$u \ne 1$. -/
@[expose] def binarySubgaussianCoeff (u : ℝ) : ℝ :=
  if u = 1 then 1 else √((u ^ 2 - 1) / (2 * Real.log u))

/-- Definitional expansion of `ProbabilityTheory.binarySubgaussianCoeff`. -/
lemma binarySubgaussianCoeff_def (u : ℝ) : binarySubgaussianCoeff u =
    if u = 1 then 1 else √((u ^ 2 - 1) / (2 * Real.log u)) := rfl

/-- Exact value of `binarySubgaussianCoeff` at the symmetric point `u = 1`. -/
@[simp] theorem binarySubgaussianCoeff_one : binarySubgaussianCoeff 1 = 1 := by
  rw [binarySubgaussianCoeff_def, ite_eq_left rfl]

/-- Strict positivity of `binarySubgaussianCoeff u` for every `u > 0`. -/
theorem binarySubgaussianCoeff_pos {u : ℝ} (hu : 0 < u) : 0 < binarySubgaussianCoeff u := by
  rw [binarySubgaussianCoeff_def]; split_ifs with h1
  · exact zero_lt_one
  · refine Real.sqrt_pos.mpr ?_
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (by nlinarith))
        (mul_neg_of_pos_of_neg zero_lt_two (Real.log_neg hu hlt))
    · exact div_pos (sub_pos.mpr (by nlinarith)) (mul_pos zero_lt_two (Real.log_pos hgt))

/-- Inversion symmetry of `binaryCenteredMeasure`: swapping `u ↦ u⁻¹` and `a ↦ -(u * a)`
preserves the measure. -/
theorem binaryCenteredMeasure_inv {u : ℝ} (hu : 0 < u) (a : ℝ) :
    binaryCenteredMeasure u⁻¹ (-(u * a)) = binaryCenteredMeasure u a := by
  have hu1 : 1 + u ≠ 0 := by linarith
  rw [binaryCenteredMeasure_def, binaryCenteredMeasure_def,
    show u⁻¹ / (1 + u⁻¹) = 1 / (1 + u) by field_simp [hu.ne', hu1]; ring,
    show 1 / (1 + u⁻¹) = u / (1 + u) by field_simp [hu.ne', hu1]; ring,
    show -(u⁻¹ * -(u * a)) = a by field_simp [hu.ne'], add_comm]

/-- Inversion symmetry of `binarySubgaussianCoeff`:
`binarySubgaussianCoeff u⁻¹ = binarySubgaussianCoeff u / u`. -/
theorem binarySubgaussianCoeff_inv {u : ℝ} (hu : 0 < u) :
    binarySubgaussianCoeff u⁻¹ = binarySubgaussianCoeff u / u := by
  rw [binarySubgaussianCoeff_def, binarySubgaussianCoeff_def]
  by_cases h1 : u = 1
  · subst h1; simp
  · rw [ite_eq_right (fun h ↦ h1 (inv_eq_one.mp h)), ite_eq_right h1, Real.log_inv,
      show ((u⁻¹) ^ 2 - 1) / (2 * -Real.log u) = ((u ^ 2 - 1) / (2 * Real.log u)) / u ^ 2 by
        field_simp [hu.ne']; ring, Real.sqrt_div' _ (sq_nonneg u), Real.sqrt_sq hu.le]

/-- For `u > 0`, `binaryCenteredMeasure u a` is a probability measure. -/
theorem isProbabilityMeasure_binaryCenteredMeasure {u : ℝ} (hu : 0 < u) (a : ℝ) :
    IsProbabilityMeasure (binaryCenteredMeasure u a) := by
  have hu1 : 0 < 1 + u := by linarith
  refine ⟨?_⟩
  simp only [binaryCenteredMeasure_def, add_apply, smul_apply, Measure.dirac_apply' _
    MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (div_nonneg hu.le hu1.le) (div_nonneg zero_le_one hu1.le),
    show u / (1 + u) + 1 / (1 + u) = 1 by field_simp [hu1.ne']; ring, ENNReal.ofReal_one]

private lemma integrable_binaryCenteredMeasure (u a : ℝ) (f : ℝ → ℝ) :
    Integrable f (binaryCenteredMeasure u a) := by
  rw [binaryCenteredMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_binaryCenteredMeasure {u : ℝ} (hu : 0 < u) (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(binaryCenteredMeasure u a) = (u / (1 + u)) * f a + (1 / (1 + u)) * f (-(u * a)) := by
  have hu1 : 0 < 1 + u := by linarith
  rw [binaryCenteredMeasure_def, integral_add_measure ((integrable_dirac
      (by simp)).smul_measure ENNReal.ofReal_ne_top) ((integrable_dirac
      (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (div_nonneg hu.le hu1.le),
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hu1.le)]
  simp only [smul_eq_mul]

/-- The binary measure `binaryCenteredMeasure u a` has mean zero for every `u > 0` and `a : ℝ`. -/
theorem integral_id_binaryCenteredMeasure {u : ℝ} (hu : 0 < u) (a : ℝ) :
    ∫ x : ℝ, x ∂(binaryCenteredMeasure u a) = 0 := by
  rw [integral_binaryCenteredMeasure hu]; field_simp [(by linarith : 1 + u ≠ 0)]; ring

/-- Every exponential `x ↦ exp (t * x)` is integrable against `binaryCenteredMeasure u a`. -/
theorem integrable_exp_mul_id_binaryCenteredMeasure (u a t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (binaryCenteredMeasure u a) :=
  integrable_binaryCenteredMeasure u a _

/-- Moment-generating function of `id` under `binaryCenteredMeasure u a` for `u > 0`. -/
theorem mgf_id_binaryCenteredMeasure {u : ℝ} (hu : 0 < u) (a t : ℝ) :
    mgf id (binaryCenteredMeasure u a) t =
      (u * Real.exp (a * t) + Real.exp (-(u * a * t))) / (1 + u) := by
  change ∫ x : ℝ, Real.exp (t * x) ∂(binaryCenteredMeasure u a) = _
  rw [integral_binaryCenteredMeasure hu]
  simp_rw [mul_comm t a, mul_neg, mul_comm t (u * a), mul_assoc u a t]
  field_simp [(by linarith : 1 + u ≠ 0)]

private lemma binarySubgaussianCoeff_sq_div_two_of_one_lt {u : ℝ} (hu : 1 < u) :
    binarySubgaussianCoeff u ^ 2 / 2 = (u ^ 2 - 1) / (4 * Real.log u) := by
  rw [binarySubgaussianCoeff_def, ite_eq_right hu.ne', Real.sq_sqrt
    (div_pos (sub_pos.mpr (by nlinarith)) (mul_pos zero_lt_two (Real.log_pos hu))).le]; ring

private lemma binary_k_at_anchor {u : ℝ} (hu : 1 < u) :
    let c : ℝ := (u ^ 2 - 1) / (4 * Real.log u); let t₀ : ℝ := -(2 * Real.log u) / (u + 1)
    Real.log ((u * Real.exp t₀ + Real.exp (-(u * t₀))) / (1 + u)) - c * t₀ ^ 2 = 0 ∧
      1 - (u + 1) / (u * Real.exp ((u + 1) * t₀) + 1) - 2 * c * t₀ = 0 := by
  intro c t₀
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlog : 0 < Real.log u := Real.log_pos hu
  have hu1 : 0 < u + 1 := by linarith
  have hexp_ut : Real.exp ((u + 1) * t₀) = (u ^ 2)⁻¹ := by
    rw [show (u + 1) * t₀ = -((2 : ℕ) * Real.log u) by dsimp [t₀]; field_simp [hu1.ne'],
      Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hu0 2)]
  have heq_t₀ : Real.exp (-(u * t₀)) = u * (u * Real.exp t₀) := by
    rw [show -(u * t₀) = Real.log u + Real.log u + t₀ by dsimp [t₀]; field_simp [hu1.ne']; ring,
      Real.exp_add, Real.exp_add, Real.exp_log hu0, mul_assoc]
  have hf_eq : (u * Real.exp t₀ + Real.exp (-(u * t₀))) / (1 + u) = Real.exp (c * t₀ ^ 2) := by
    rw [heq_t₀, show (u * Real.exp t₀ + u * (u * Real.exp t₀)) / (1 + u) = u * Real.exp t₀ by
        field_simp [(by linarith : 1 + u ≠ 0)],
      show c * t₀ ^ 2 = Real.log u + t₀ by dsimp [c, t₀]; field_simp [hlog.ne', hu1.ne']; ring,
      Real.exp_add, Real.exp_log hu0]
  have hk'_eq : 1 - (u + 1) / (u * Real.exp ((u + 1) * t₀) + 1) - 2 * c * t₀ = 0 := by
    rw [show u * Real.exp ((u + 1) * t₀) = u⁻¹ by rw [hexp_ut]; field_simp [hu0.ne'],
      show (u + 1) / (u⁻¹ + 1) = u by field_simp [hu0.ne']; ring,
      show 2 * c * t₀ = -(u - 1) by dsimp [c, t₀]; field_simp [hlog.ne', hu1.ne']; ring]; ring
  exact ⟨by rw [hf_eq, Real.log_exp, sub_self], hk'_eq⟩

private lemma exp_mgf_binaryCentered_le_of_one_lt {u : ℝ} (hu : 1 < u) (t : ℝ) :
    (u * Real.exp t + Real.exp (-(u * t))) / (1 + u) ≤
      Real.exp (binarySubgaussianCoeff u ^ 2 * t ^ 2 / 2) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlog : 0 < Real.log u := Real.log_pos hu; have hu1 : 0 < u + 1 := by linarith
  set c : ℝ := (u ^ 2 - 1) / (4 * Real.log u); set t₀ : ℝ := -(2 * Real.log u) / (u + 1)
  have hc : 0 < c := div_pos (sub_pos.mpr (by nlinarith)) (mul_pos zero_lt_four hlog)
  have ht₀ : t₀ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos zero_lt_two hlog)) hu1
  rw [show binarySubgaussianCoeff u ^ 2 * t ^ 2 / 2 = c * t ^ 2 by
    rw [mul_div_right_comm, binarySubgaussianCoeff_sq_div_two_of_one_lt hu]]
  let f : ℝ → ℝ := fun s ↦ (u * Real.exp s + Real.exp (-(u * s))) / (1 + u)
  have hf_pos : ∀ s : ℝ, 0 < f s := fun s ↦
    div_pos (add_pos (mul_pos hu0 (Real.exp_pos s)) (Real.exp_pos _)) (by linarith)
  let k : ℝ → ℝ := fun s ↦ Real.log (f s) - c * s ^ 2
  let k' : ℝ → ℝ := fun s ↦ 1 - (u + 1) / (u * Real.exp ((u + 1) * s) + 1) - 2 * c * s
  let k'' : ℝ → ℝ := fun s ↦
    u * (u + 1) ^ 2 * Real.exp ((u + 1) * s) / (u * Real.exp ((u + 1) * s) + 1) ^ 2 - 2 * c
  have hk_deriv : ∀ s : ℝ, HasDerivAt k (k' s) s := fun s ↦ by
    have hf_d : HasDerivAt f ((u * Real.exp s - u * Real.exp (-(u * s))) / (1 + u)) s := by
      have h1 := ((Real.hasDerivAt_exp s).const_mul u).add
        ((Real.hasDerivAt_exp (-u * s)).comp s ((hasDerivAt_id' s).const_mul (-u)))
      rw [show f = fun x : ℝ ↦ ((fun y ↦ u * Real.exp y) +
          (Real.exp ∘ fun y ↦ -u * y)) x / (1 + u) from funext fun x ↦ by simp [f, neg_mul]]
      refine (h1.div_const (1 + u)).congr_deriv ?_; simp only [neg_mul]; ring
    refine (((Real.hasDerivAt_log (hf_pos s).ne').comp s hf_d).sub
      ((hasDerivAt_pow 2 s).const_mul c)).congr_deriv ?_; dsimp only [f, k']
    rw [show Real.exp s = Real.exp ((u + 1) * s) * Real.exp (-(u * s)) by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [show u * Real.exp s + Real.exp (-(u * s)) ≠ 0 by positivity,
      show u * Real.exp ((u + 1) * s) + 1 ≠ 0 by positivity, (by linarith : 1 + u ≠ 0)]; ring
  have hk'_deriv : ∀ s : ℝ, HasDerivAt k' (k'' s) s := fun s ↦ by
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp ((u + 1) * x))
        ((u + 1) * Real.exp ((u + 1) * s)) s :=
      ((Real.hasDerivAt_exp ((u + 1) * s)).comp s
        ((hasDerivAt_id' s).const_mul (u + 1))).congr_deriv (by ring)
    have hz_d : HasDerivAt (fun x : ℝ ↦ u * Real.exp ((u + 1) * x) + 1)
        ((u + 1) * (u * Real.exp ((u + 1) * s))) s :=
      ((hexp_d.const_mul u).add_const 1).congr_deriv (by ring)
    have hinv_d := (hasDerivAt_inv (by positivity : u * Real.exp ((u + 1) * s) + 1 ≠ 0)).comp s hz_d
    refine (((hasDerivAt_const s (1 : ℝ)).sub (hinv_d.const_mul (u + 1))).sub
      ((hasDerivAt_id' s).const_mul (2 * c))).congr_deriv ?_; dsimp only [k'']; ring
  have hk_cont : Continuous k := by fun_prop (disch := intro s; exact (hf_pos s).ne')
  have hk'_cont : Continuous k' := by fun_prop (disch := intro s; positivity)
  have hk0 : k 0 = 0 := by
    simp [k, f, show (u + 1) / (1 + u) = 1 by field_simp [(by linarith : 1 + u ≠ 0)]; ring]
  have hk'0 : k' 0 = 0 := by simp [k', show (u + 1) / (u + 1) = 1 by field_simp [hu1.ne']]
  obtain ⟨hkt₀, hk't₀⟩ := binary_k_at_anchor hu
  obtain ⟨c₁, hc₁, hk'c₁⟩ := exists_hasDerivAt_eq_zero ht₀ hk_cont.continuousOn
    (hkt₀.trans hk0.symm) (fun s _ ↦ hk_deriv s)
  obtain ⟨η₁, hη₁, hk''η₁⟩ := exists_hasDerivAt_eq_zero hc₁.1 hk'_cont.continuousOn
    (hk't₀.trans hk'c₁.symm) (fun s _ ↦ hk'_deriv s)
  obtain ⟨η₂, hη₂, hk''η₂⟩ := exists_hasDerivAt_eq_zero hc₁.2 hk'_cont.continuousOn
    (hk'c₁.trans hk'0.symm) (fun s _ ↦ hk'_deriv s)
  have hη₁₂ : η₁ < η₂ := hη₁.2.trans hη₂.1
  let z : ℝ → ℝ := fun s ↦ u * Real.exp ((u + 1) * s)
  have hz_mono : StrictMono z := fun a b hab ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hu1)) hu0
  let Q : ℝ → ℝ := fun w ↦ 2 * c * (w + 1) ^ 2 - (u + 1) ^ 2 * w
  have hk''_eq : ∀ s : ℝ, k'' s = -Q (z s) / (z s + 1) ^ 2 := fun s ↦ by
    dsimp [k'', Q, z]; field_simp [show u * Real.exp ((u + 1) * s) + 1 ≠ 0 by positivity]; ring
  have hQ_zero : ∀ s : ℝ, k'' s = 0 → Q (z s) = 0 := fun s hs ↦ by
    have h1 := hk''_eq s; rw [hs] at h1
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp h1.symm).resolve_right (by dsimp [z]; positivity))
  have hQ_fac : ∀ w : ℝ, Q w = 2 * c * (w - z η₁) * (w - z η₂) := fun w ↦ by
    set p : ℝ := 4 * c - (u + 1) ^ 2 + 2 * c * (z η₁ + z η₂)
    set q : ℝ := 2 * c - 2 * c * z η₁ * z η₂
    have hlin : ∀ y : ℝ, Q y - 2 * c * (y - z η₁) * (y - z η₂) = p * y + q := fun y ↦ by
      dsimp [Q, p, q]; ring
    have hR1 : p * z η₁ + q = 0 := by rw [← hlin (z η₁), hQ_zero η₁ hk''η₁]; ring
    have hR2 : p * z η₂ + q = 0 := by rw [← hlin (z η₂), hQ_zero η₂ hk''η₂]; ring
    have hp0 : p = 0 := (mul_eq_zero.mp (by linarith : p * (z η₂ - z η₁) = 0)).resolve_right
      (sub_ne_zero.mpr (hz_mono hη₁₂).ne')
    have hq0 : q = 0 := by have := hR1; rw [hp0, zero_mul, zero_add] at this; exact this
    have hw := hlin w; rw [hp0, hq0, zero_mul, zero_add] at hw; linarith
  have hk''_le_left : ∀ s : ℝ, s ≤ η₁ → k'' s ≤ 0 := fun s hs ↦ by
    rw [hk''_eq, hQ_fac, mul_assoc]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hz_mono.monotone hs))
        (sub_nonpos.mpr (hz_mono.monotone (hs.trans hη₁₂.le)))))) (by dsimp [z]; positivity)
  have hk''_le_right : ∀ s : ℝ, η₂ ≤ s → k'' s ≤ 0 := fun s hs ↦ by
    rw [hk''_eq, hQ_fac]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (hz_mono.monotone (hη₁₂.le.trans hs))))
      (sub_nonneg.mpr (hz_mono.monotone hs)))) (by dsimp [z]; positivity)
  have hk''_ge_mid : ∀ s : ℝ, η₁ ≤ s → s ≤ η₂ → 0 ≤ k'' s := fun s hs1 hs2 ↦ by
    rw [hk''_eq, hQ_fac]
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity)
      (sub_nonneg.mpr (hz_mono.monotone hs1))) (sub_nonpos.mpr (hz_mono.monotone hs2))))
      (by dsimp [z]; positivity)
  have hk'_anti_left : AntitoneOn k' (Set.Iic η₁) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Iic η₁) hk'_cont.continuousOn (fun s _ ↦ (hk'_deriv s).hasDerivWithinAt)
    (fun s hs ↦ hk''_le_left s (by rw [interior_Iic] at hs; exact hs.le))
  have hk'_anti_right : AntitoneOn k' (Set.Ici η₂) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ici η₂) hk'_cont.continuousOn (fun s _ ↦ (hk'_deriv s).hasDerivWithinAt)
    (fun s hs ↦ hk''_le_right s (by rw [interior_Ici] at hs; exact hs.le))
  have hk_mid_left : ∀ s : ℝ, t₀ ≤ s → s ≤ η₁ → k s ≤ 0 := fun s hs1 hs2 ↦
    ((antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ η₁) hk_cont.continuousOn
      (fun x _ ↦ (hk_deriv x).hasDerivWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hk'_anti_left hη₁.1.le hx.2.le hx.1.le).trans_eq hk't₀)
      ⟨le_rfl, hη₁.1.le⟩ ⟨hs1, hs2⟩ hs1).trans_eq hkt₀
  have hk_mid_right : ∀ s : ℝ, η₂ ≤ s → s ≤ 0 → k s ≤ 0 := fun s hs1 hs2 ↦
    ((monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc η₂ 0) hk_cont.continuousOn
      (fun x _ ↦ (hk_deriv x).hasDerivWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx
        exact hk'0.symm.trans_le (hk'_anti_right hx.1.le hη₂.2.le hx.2.le))
      ⟨hs1, hs2⟩ ⟨hη₂.2.le, le_rfl⟩ hs2).trans_eq hk0
  have hk_le : k t ≤ 0 := by
    rcases le_or_gt t t₀ with ht1 | ht1
    · exact ((monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic t₀) hk_cont.continuousOn
        (fun x _ ↦ (hk_deriv x).hasDerivWithinAt) fun x hx ↦ by
          rw [interior_Iic] at hx
          exact hk't₀.symm.trans_le (hk'_anti_left (hx.le.trans hη₁.1.le) hη₁.1.le hx.le))
        ht1 le_rfl ht1).trans_eq hkt₀
    · rcases le_or_gt t η₁ with ht2 | ht2
      · exact hk_mid_left t ht1.le ht2
      · rcases le_or_gt t η₂ with ht3 | ht3
        · have hconv : ConvexOn ℝ (Set.Icc η₁ η₂) k := convexOn_of_hasDerivWithinAt2_nonneg
            (convex_Icc η₁ η₂) hk_cont.continuousOn (fun x _ ↦ (hk_deriv x).hasDerivWithinAt)
            (fun x _ ↦ (hk'_deriv x).hasDerivWithinAt)
            (fun x hx ↦ by rw [interior_Icc] at hx; exact hk''_ge_mid x hx.1.le hx.2.le)
          set a : ℝ := (η₂ - t) / (η₂ - η₁); set b : ℝ := (t - η₁) / (η₂ - η₁)
          have hden : 0 < η₂ - η₁ := sub_pos.mpr hη₁₂
          have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht3) hden.le
          have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht2.le) hden.le
          have hcx := hconv.2 ⟨le_rfl, hη₁₂.le⟩ ⟨hη₁₂.le, le_rfl⟩ ha hb
            (by dsimp [a, b]; field_simp [hden.ne']; ring)
          simp only [smul_eq_mul] at hcx
          rw [show a * η₁ + b * η₂ = t by dsimp [a, b]; field_simp [hden.ne']; ring] at hcx
          exact hcx.trans ((add_le_add (mul_nonpos_of_nonneg_of_nonpos ha
            (hk_mid_left η₁ hη₁.1.le le_rfl)) (mul_nonpos_of_nonneg_of_nonpos hb
              (hk_mid_right η₂ le_rfl hη₂.2.le))).trans_eq (zero_add 0))
        · rcases le_or_gt t 0 with ht4 | ht4
          · exact hk_mid_right t ht3.le ht4
          · exact ((antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hk_cont.continuousOn
              (fun x _ ↦ (hk_deriv x).hasDerivWithinAt) fun x hx ↦ by
                rw [interior_Ici] at hx
                exact (hk'_anti_right hη₂.2.le (hη₂.2.le.trans hx.le) hx.le).trans_eq hk'0)
              le_rfl ht4.le ht4.le).trans_eq hk0
  exact (Real.exp_le_exp.mpr (by dsimp [k] at hk_le; linarith)).trans_eq' (Real.exp_log (hf_pos t))

/-- **Buldygin–Moskvichova binary MGF inequality**: for every `u > 0` and `t : ℝ`,
`(u * exp t + exp (-(u * t))) / (1 + u) ≤ exp (binarySubgaussianCoeff u ^ 2 * t ^ 2 / 2)`. -/
theorem exp_mgf_binaryCentered_le {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (u * Real.exp t + Real.exp (-(u * t))) / (1 + u) ≤
      Real.exp (binarySubgaussianCoeff u ^ 2 * t ^ 2 / 2) := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have h := exp_mgf_binaryCentered_le_of_one_lt (one_lt_inv_iff₀.mpr ⟨hu, hlt⟩) (-(u * t))
    rw [binarySubgaussianCoeff_inv hu] at h
    have hlhs : (u⁻¹ * Real.exp (-(u * t)) + Real.exp (-(u⁻¹ * -(u * t)))) / (1 + u⁻¹) =
        (u * Real.exp t + Real.exp (-(u * t))) / (1 + u) := by
      rw [show -(u⁻¹ * -(u * t)) = t by field_simp [hu.ne']]
      field_simp [hu.ne', (by linarith : 1 + u ≠ 0)]; ring
    rwa [hlhs, show (binarySubgaussianCoeff u / u) ^ 2 * (-(u * t)) ^ 2 / 2 =
      binarySubgaussianCoeff u ^ 2 * t ^ 2 / 2 by field_simp [hu.ne']] at h
  · rw [binarySubgaussianCoeff_one, one_pow, one_mul, one_mul, one_mul,
      show (1 + 1 : ℝ) = 2 by norm_num, ← Real.cosh_eq]
    exact cosh_le_exp_half_sq t
  · exact exp_mgf_binaryCentered_le_of_one_lt hgt t

private lemma subgaussianParam_id_binaryCenteredMeasure_of_one_lt {u : ℝ} (hu : 1 < u) {a : ℝ}
    (ha : a ≠ 0) :
    subgaussianParam (id : ℝ → ℝ) (binaryCenteredMeasure u a) =
      ENNReal.ofReal (|a| * binarySubgaussianCoeff u) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hprob : IsProbabilityMeasure (binaryCenteredMeasure u a) :=
    isProbabilityMeasure_binaryCenteredMeasure hu0 a
  rw [subgaussianParam_eq_subPhiENorm_of_integral_eq_zero
    (by simpa using integral_id_binaryCenteredMeasure hu0 a)]
  set σ₀ : ℝ≥0 := ⟨|a| * binarySubgaussianCoeff u,
    mul_nonneg (abs_nonneg a) (binarySubgaussianCoeff_pos hu0).le⟩
  have hup : subPhiENorm subgaussianGen ⊤ id (binaryCenteredMeasure u a) ≤
      ENNReal.ofReal (|a| * binarySubgaussianCoeff u) := by
    rw [show ENNReal.ofReal (|a| * binarySubgaussianCoeff u) = (σ₀ : ℝ≥0∞) by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl, subPhiENorm_subgaussianGen_le_iff]
    refine ⟨integrable_exp_mul_id_binaryCenteredMeasure u a, fun t ↦ ?_⟩
    rw [mgf_id_binaryCenteredMeasure hu0, show u * a * t = u * (a * t) by ring]
    refine (exp_mgf_binaryCentered_le hu0 (a * t)).trans_eq ?_
    have hσ₀_coe : (σ₀ : ℝ) = |a| * binarySubgaussianCoeff u := rfl
    congr 1; rw [NNReal.coe_pow, hσ₀_coe]; simp only [mul_pow, sq_abs]; ring
  refine le_antisymm hup (by
    rw [subPhiENorm_def]; refine le_iInf₂ fun τ hτ ↦ ?_
    rw [hasSubPhiMGF_subgaussianGen_iff] at hτ
    set t₀ : ℝ := -(2 * Real.log u) / (u + 1)
    have ht₀_ne : t₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero
      (Real.log_pos hu).ne')) (by linarith)
    have hmgf := hτ.mgf_le (t₀ / a)
    rw [mgf_id_binaryCenteredMeasure hu0, show a * (t₀ / a) = t₀ by field_simp [ha],
      show u * a * (t₀ / a) = u * t₀ by field_simp [ha]] at hmgf
    have hlog_eq : Real.log ((u * Real.exp t₀ + Real.exp (-(u * t₀))) / (1 + u)) =
        binarySubgaussianCoeff u ^ 2 * t₀ ^ 2 / 2 := by
      rw [mul_div_right_comm, binarySubgaussianCoeff_sq_div_two_of_one_lt hu]
      exact sub_eq_zero.mp (binary_k_at_anchor hu).1
    rw [← Real.exp_log (div_pos (add_pos (mul_pos hu0 (Real.exp_pos _)) (Real.exp_pos _))
      (by linarith)), hlog_eq, Real.exp_le_exp, NNReal.coe_pow] at hmgf
    have h1 : binarySubgaussianCoeff u ^ 2 * t₀ ^ 2 ≤ ((τ : ℝ) ^ 2 / a ^ 2) * t₀ ^ 2 := by
      have hmul : (τ : ℝ) ^ 2 * (t₀ / a) ^ 2 = ((τ : ℝ) ^ 2 / a ^ 2) * t₀ ^ 2 := by ring
      linarith
    have hsq_le : (|a| * binarySubgaussianCoeff u) ^ 2 ≤ (τ : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs, mul_comm (a ^ 2)]
      exact (le_div_iff₀ (sq_pos_iff.mpr ha)).mp (le_of_mul_le_mul_right h1 (sq_pos_iff.mpr ht₀_ne))
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by
      nlinarith [mul_nonneg (abs_nonneg a) (binarySubgaussianCoeff_pos hu0).le, τ.coe_nonneg]))

/-- **Exact Buldygin–Moskvichova formula** for `subgaussianParam` of any centered binary
distribution: `subgaussianParam id (binaryCenteredMeasure u a)` equals
`ENNReal.ofReal (|a| * binarySubgaussianCoeff u)`. -/
theorem subgaussianParam_id_binaryCenteredMeasure {u : ℝ} (hu : 0 < u) (a : ℝ) :
    subgaussianParam (id : ℝ → ℝ) (binaryCenteredMeasure u a) =
      ENNReal.ofReal (|a| * binarySubgaussianCoeff u) := by
  by_cases ha : a = 0
  · subst ha; have hprob := isProbabilityMeasure_binaryCenteredMeasure hu 0
    rw [subgaussianParam_congr_ae (show (id : ℝ → ℝ) =ᵐ[binaryCenteredMeasure u 0] 0 by
        rw [Filter.EventuallyEq, ae_iff, binaryCenteredMeasure_def]
        simp only [mul_zero, neg_zero, add_apply, smul_apply]; simp),
      subgaussianParam_zero, abs_zero, zero_mul, ENNReal.ofReal_zero]
  · rcases lt_trichotomy u 1 with hlt | rfl | hgt
    · rw [← binaryCenteredMeasure_inv hu a, subgaussianParam_id_binaryCenteredMeasure_of_one_lt
          (one_lt_inv_iff₀.mpr ⟨hu, hlt⟩) (neg_ne_zero.mpr (mul_ne_zero hu.ne' ha)),
        binarySubgaussianCoeff_inv hu, abs_neg, abs_mul, abs_of_pos hu]
      congr 1; field_simp [hu.ne']
    · have hmap : TauCeti.Probability.rademacherMeasure.map (a * ·) =
          binaryCenteredMeasure 1 a := by
        rw [TauCeti.Probability.rademacherMeasure_eq, Measure.map_add _ _ (measurable_const_mul a),
          Measure.map_smul _ (measurable_const_mul a).aemeasurable,
          Measure.map_smul _ (measurable_const_mul a).aemeasurable,
          Measure.map_dirac' (measurable_const_mul a), Measure.map_dirac' (measurable_const_mul a),
          binaryCenteredMeasure_def]
        simp only [mul_neg, mul_one, one_mul]
        rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, show ENNReal.ofReal (1 / 2 : ℝ) =
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) by rw [← ENNReal.ofReal_coe_nnreal]; norm_num]
        exact add_comm (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-a))
          (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac a)
      rw [← subgaussianParam_congr_identDistrib (⟨(measurable_const_mul a).aemeasurable,
          aemeasurable_id, by simpa using hmap⟩ : IdentDistrib (fun x : ℝ ↦ a * x) id
          TauCeti.Probability.rademacherMeasure (binaryCenteredMeasure 1 a)),
        subgaussianParam_const_mul]
      change ENNReal.ofReal |a| * subgaussianParam (id : ℝ → ℝ)
          TauCeti.Probability.rademacherMeasure = _
      rw [subgaussianParam_id_rademacherMeasure, mul_one, binarySubgaussianCoeff_one, mul_one]
    · exact subgaussianParam_id_binaryCenteredMeasure_of_one_lt hgt ha

/-- Exact real-valued Buldygin–Moskvichova formula for `rsubgaussianParam` of a centered binary
distribution. -/
theorem rsubgaussianParam_id_binaryCenteredMeasure {u : ℝ} (hu : 0 < u) (a : ℝ) :
    rsubgaussianParam (id : ℝ → ℝ) (binaryCenteredMeasure u a) =
      |a| * binarySubgaussianCoeff u := by
  rw [rsubgaussianParam_def, subgaussianParam_id_binaryCenteredMeasure hu a,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg a) (binarySubgaussianCoeff_pos hu).le)]

/-- **Nontrivial separation witnesses** for `subgaussianParam` and `psiOrliczNorm 2`: both
`(ℝ, gaussianReal 0 1, id)` and `(ℝ, rademacherMeasure, id)` satisfy
`0 < rsubgaussianParam id μ < psiOrliczNorm 2 id μ < ∞`. -/
theorem exists_nontrivial_subgaussianParam_witness :
    (0 < rsubgaussianParam (id : ℝ → ℝ) (gaussianReal 0 1) ∧
      rsubgaussianParam (id : ℝ → ℝ) (gaussianReal 0 1) <
        psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) ∧
      subgaussianParam (id : ℝ → ℝ) (gaussianReal 0 1) < ⊤ ∧
      MemOrliczPsi 2 (id : ℝ → ℝ) (gaussianReal 0 1)) ∧
    (0 < rsubgaussianParam (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      rsubgaussianParam (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure <
        psiOrliczNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      subgaussianParam (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure < ⊤ ∧
      MemOrliczPsi 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure) := by
  have hg_lt : (1 : ℝ) < √(8 / 3 : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hrad := memOrliczPsi_id_rademacherMeasure zero_lt_two
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow_lt : (Real.log 2) ^ (1 / 2 : ℝ) < 1 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hlog2_pos.le (by
      linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)])
  exact ⟨⟨by rw [rsubgaussianParam_id_gaussianReal]; norm_num,
      by rw [rsubgaussianParam_id_gaussianReal, psiOrliczNorm_two_id_gaussianReal_zero_one]
         simpa using hg_lt,
      by rw [subgaussianParam_id_gaussianReal]; exact ENNReal.ofReal_lt_top,
      by rw [memOrliczPsi_iff_lt_top, eOrliczPsiNorm_two_id_gaussianReal_zero_one]
         exact ENNReal.ofReal_lt_top⟩,
    ⟨by rw [rsubgaussianParam_id_rademacherMeasure]; exact zero_lt_one,
      by rw [rsubgaussianParam_id_rademacherMeasure, hrad.2]
         exact (one_lt_div (Real.rpow_pos_of_pos hlog2_pos _)).mpr hrpow_lt,
      by rw [subgaussianParam_id_rademacherMeasure]; exact ENNReal.one_lt_top, hrad.1⟩⟩

end BinaryVarianceProxy
end ProbabilityTheory
end
