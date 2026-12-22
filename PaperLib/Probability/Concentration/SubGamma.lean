module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Moments.Bernstein.Freedman
import TauCeti.Probability.Moments.Bernstein.Maximal
import TauCeti.Probability.Moments.Bernstein.Moment

/-!
# Sub-Gamma Random Variables and Boucheron–Lugosi–Massart Cumulant Calculus

This module develops right-tail and two-sided sub-gamma random variables on general measure spaces
and probability spaces, following Boucheron, Lugosi, and Massart:

1. **Sub-gamma rate and MGF predicates**: `ProbabilityTheory.subGammaRate`
   (`h₁(u) = 1 + u - √(1 + 2u)`), `ProbabilityTheory.HasSubGammaMGF`, and
   `ProbabilityTheory.HasTwoSidedSubGammaMGF`.
2. **Convex duality and quantile inversion**: rational lower bound, strict monotonicity on
   `[0, ∞)`, exact inversion `h₁(r + √(2r)) = r`, Legendre optimizer `subGammaOptTilt`, and
   rational tilt `subGammaRatTilt`.
3. **Structural closure, moments, and canonical families**: congruence, zero laws, pushforwards,
   monotonicity, scaling, sub-Gaussian equivalence at `c = 0`, `AEMeasurable`/`MemLp`/zero-mean
   consequences, independent sum stability, and Bernstein, gamma, chi-squared, and Laplace bridges.
4. **Tail and quantile bounds**: sharp `h₁` Chernoff bound, `v = 0` boundary regimes, universal
   rational Bernstein bound, and exact strict/weak `√(2vs) + cs` quantile bounds.

## Main declarations

* `ProbabilityTheory.subGammaRate`, `ProbabilityTheory.HasSubGammaMGF`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF`
* `ProbabilityTheory.div_le_subGammaRate`, `ProbabilityTheory.subGammaRate_add_sqrt_two_mul`,
  `ProbabilityTheory.strictMonoOn_subGammaRate`, `ProbabilityTheory.subGammaOptTilt`,
  `ProbabilityTheory.subGammaOptTilt_legendre_eq`, `ProbabilityTheory.legendre_le_subGammaRate`,
  `ProbabilityTheory.subGammaRatTilt`, `ProbabilityTheory.subGammaRatTilt_legendre_eq`
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_zero_right_iff`,
  `ProbabilityTheory.HasSubGammaMGF.sum_of_iIndepFun`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF.sum_of_iIndepFun`
* `ProbabilityTheory.hasSubGammaMGF_of_memLp_of_ae_le`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_of_ae_abs_le`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_gammaMeasure`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_laplaceMeasure`,
  `ProbabilityTheory.not_hasSubgaussianMGF_sub_laplaceMeasure`,
  `ProbabilityTheory.exists_nontrivial_hasTwoSidedSubGammaMGF_and_not_hasSubgaussianMGF`,
  `ProbabilityTheory.exists_nontrivial_not_hasSubGammaMGF`,
  `ProbabilityTheory.exists_nontrivial_hasSubGammaMGF_and_not_hasTwoSidedSubGammaMGF`
* `ProbabilityTheory.HasSubGammaMGF.measureReal_ge_le_exp_subGammaRate`,
  `ProbabilityTheory.HasSubGammaMGF.measureReal_ge_le`,
  `ProbabilityTheory.HasSubGammaMGF.measureReal_gt_quantile_le`,
  `ProbabilityTheory.HasSubGammaMGF.measureReal_ge_quantile_le`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF.measureReal_abs_ge_le`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF.measureReal_abs_gt_quantile_le`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF.measureReal_abs_ge_quantile_le`

## References

* Cong Ma, Reese Pathak, Martin J. Wainwright, *Optimally tackling covariate shift in RKHS-based
  nonparametric regression*, arXiv:2205.02986 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sub-gamma rate function and MGF predicates -/

/-- The Boucheron–Lugosi–Massart sub-gamma dual rate function `h₁(u) = 1 + u - √(1 + 2u)`. -/
noncomputable def subGammaRate (u : ℝ) : ℝ := 1 + u - √(1 + 2 * u)

/-- Definitional unfolding of `subGammaRate`. -/
lemma subGammaRate_def (u : ℝ) : subGammaRate u = 1 + u - √(1 + 2 * u) := by rfl

/-- `subGammaRate` vanishes at `0`. -/
@[simp, grind =]
lemma subGammaRate_zero : subGammaRate 0 = 0 := by simp [subGammaRate]

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real random variable `X` has a right-tail sub-gamma moment-generating function with variance
factor `v` and scale parameter `c` under `μ` if for every `t ≥ 0` with `c * t < 1`, `exp (t * X)`
is `μ`-integrable and `mgf X μ t ≤ exp (v * t ^ 2 / (2 * (1 - c * t)))`. -/
def HasSubGammaMGF (X : Ω → ℝ) (v c : ℝ≥0) (μ : Measure Ω := by volume_tac) : Prop :=
  (∀ t : ℝ, 0 ≤ t → (c : ℝ) * t < 1 → Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
    ∀ t : ℝ, 0 ≤ t → (c : ℝ) * t < 1 →
      mgf X μ t ≤ Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)))

/-- Unfolding characterization of `HasSubGammaMGF`. -/
@[simp, grind =]
lemma hasSubGammaMGF_iff {X : Ω → ℝ} {v c : ℝ≥0} {μ : Measure Ω} :
    HasSubGammaMGF X v c μ ↔
      (∀ t : ℝ, 0 ≤ t → (c : ℝ) * t < 1 → Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
        ∀ t : ℝ, 0 ≤ t → (c : ℝ) * t < 1 →
          mgf X μ t ≤ Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by rfl

/-- A real random variable `X` has a two-sided sub-gamma moment-generating function with parameters
`(v, c)` under `μ` if both `X` and `-X` satisfy `HasSubGammaMGF` with `(v, c)` under `μ`. -/
def HasTwoSidedSubGammaMGF (X : Ω → ℝ) (v c : ℝ≥0) (μ : Measure Ω := by volume_tac) : Prop :=
  HasSubGammaMGF X v c μ ∧ HasSubGammaMGF (-X) v c μ

/-- Unfolding characterization of `HasTwoSidedSubGammaMGF`. -/
@[simp, grind =]
lemma hasTwoSidedSubGammaMGF_iff {X : Ω → ℝ} {v c : ℝ≥0} {μ : Measure Ω} :
    HasTwoSidedSubGammaMGF X v c μ ↔ HasSubGammaMGF X v c μ ∧ HasSubGammaMGF (-X) v c μ := by rfl

end Definitions

section BasicAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0}

/-- Exponential integrability for a right-tail sub-gamma variable on `0 ≤ t`, `c * t < 1`. -/
lemma HasSubGammaMGF.integrable_exp_mul (h : HasSubGammaMGF X v c μ) {t : ℝ} (ht : 0 ≤ t)
    (hct : (c : ℝ) * t < 1) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := h.1 t ht hct

/-- Moment-generating function upper bound for a right-tail sub-gamma variable on `0 ≤ t`,
`c * t < 1`. -/
lemma HasSubGammaMGF.mgf_le (h : HasSubGammaMGF X v c μ) {t : ℝ}
    (ht : 0 ≤ t) (hct : (c : ℝ) * t < 1) :
    mgf X μ t ≤ Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := h.2 t ht hct

/-- Cumulant-generating function bound for a sub-gamma variable on `0 ≤ t`, `c * t < 1`. -/
theorem HasSubGammaMGF.cgf_le (h : HasSubGammaMGF X v c μ) {t : ℝ}
    (ht : 0 ≤ t) (hct : (c : ℝ) * t < 1) :
    cgf X μ t ≤ (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)) := by
  have hden : 0 < 1 - (c : ℝ) * t := sub_pos.mpr hct
  by_cases hμ : μ = 0
  · simp only [hμ, cgf_zero_measure, Pi.zero_apply]; positivity
  · exact (Real.log_le_log (mgf_pos' hμ (h.integrable_exp_mul ht hct)) (h.mgf_le ht hct)).trans_eq
      (Real.log_exp _)

/-- Right-tail projection of `HasTwoSidedSubGammaMGF`. -/
lemma HasTwoSidedSubGammaMGF.right (h : HasTwoSidedSubGammaMGF X v c μ) :
    HasSubGammaMGF X v c μ := h.1

/-- Left-tail (negated right-tail) projection of `HasTwoSidedSubGammaMGF`. -/
lemma HasTwoSidedSubGammaMGF.neg_right (h : HasTwoSidedSubGammaMGF X v c μ) :
    HasSubGammaMGF (-X) v c μ := h.2

/-- Negation symmetry of `HasTwoSidedSubGammaMGF`. -/
theorem HasTwoSidedSubGammaMGF.symm (h : HasTwoSidedSubGammaMGF X v c μ) :
    HasTwoSidedSubGammaMGF (-X) v c μ := ⟨h.2, by simpa only [neg_neg] using h.1⟩

/-- Exponential integrability for a two-sided sub-gamma variable whenever `c * |t| < 1`. -/
theorem HasTwoSidedSubGammaMGF.integrable_exp_mul (h : HasTwoSidedSubGammaMGF X v c μ) {t : ℝ}
    (hct : (c : ℝ) * |t| < 1) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  rcases le_total 0 t with ht | ht
  · exact h.1.integrable_exp_mul ht (by rwa [abs_of_nonneg ht] at hct)
  · simpa only [Pi.neg_apply, mul_neg, neg_mul, neg_neg] using
      h.2.integrable_exp_mul (neg_nonneg.mpr ht) (by rwa [← abs_of_nonpos ht])

/-- Moment-generating function bound for a two-sided sub-gamma variable whenever `c * |t| < 1`. -/
theorem HasTwoSidedSubGammaMGF.mgf_le (h : HasTwoSidedSubGammaMGF X v c μ) {t : ℝ}
    (hct : (c : ℝ) * |t| < 1) :
    mgf X μ t ≤ Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))) := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using h.1.mgf_le ht (by rwa [abs_of_nonneg ht] at hct)
  · simpa only [mgf_neg, neg_neg, neg_sq, abs_of_nonpos ht] using
      h.2.mgf_le (neg_nonneg.mpr ht) (by rwa [← abs_of_nonpos ht])

/-- Cumulant-generating function bound for a two-sided sub-gamma variable whenever `c * |t| < 1`. -/
theorem HasTwoSidedSubGammaMGF.cgf_le (h : HasTwoSidedSubGammaMGF X v c μ) {t : ℝ}
    (hct : (c : ℝ) * |t| < 1) : cgf X μ t ≤ (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|)) := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using h.1.cgf_le ht (by rwa [abs_of_nonneg ht] at hct)
  · simpa only [cgf_neg, neg_neg, neg_sq, abs_of_nonpos ht] using
      h.2.cgf_le (neg_nonneg.mpr ht) (by rwa [← abs_of_nonpos ht])

/-- Equivalence between `HasTwoSidedSubGammaMGF` and the symmetric MGF condition `c * |t| < 1`. -/
theorem hasTwoSidedSubGammaMGF_iff_abs :
    HasTwoSidedSubGammaMGF X v c μ ↔
      (∀ t : ℝ, (c : ℝ) * |t| < 1 → Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
        ∀ t : ℝ, (c : ℝ) * |t| < 1 →
          mgf X μ t ≤ Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ h.integrable_exp_mul, fun _ ↦ h.mgf_le⟩, fun ⟨hint, hmgf⟩ ↦ ⟨?_, ?_⟩⟩
  · exact ⟨fun t ht hct ↦ hint t (by rwa [abs_of_nonneg ht]),
      fun t ht hct ↦ by simpa only [abs_of_nonneg ht] using hmgf t (by rwa [abs_of_nonneg ht])⟩
  · refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
    · simpa only [Pi.neg_apply, mul_neg, neg_mul] using
        hint (-t) (by rwa [abs_neg, abs_of_nonneg ht])
    · simpa only [mgf_neg, neg_sq, abs_neg, abs_of_nonneg ht] using
        hmgf (-t) (by rwa [abs_neg, abs_of_nonneg ht])

end BasicAPI

/-! ### 2. Convex duality and exact quantile inversion of `subGammaRate` -/

/-- Rational lower bound `u ^ 2 / (2 * (1 + u)) ≤ subGammaRate u` for `u ≥ 0`. -/
theorem div_le_subGammaRate {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / (2 * (1 + u)) ≤ subGammaRate u := by
  have hrhs : 0 ≤ 1 + u - u ^ 2 / (2 * (1 + u)) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  have hsq : √(1 + 2 * u) ≤ 1 + u - u ^ 2 / (2 * (1 + u)) := by
    rw [Real.sqrt_le_iff]; refine ⟨hrhs, ?_⟩; field_simp; nlinarith [pow_nonneg hu 4]
  rw [subGammaRate_def]; linarith

/-- Nonnegativity of `subGammaRate u` on `[0, ∞)`. -/
theorem subGammaRate_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ subGammaRate u :=
  (div_nonneg (sq_nonneg u) (by positivity)).trans (div_le_subGammaRate hu)

/-- Exact quantile inversion of the sub-gamma rate: `subGammaRate (r + √(2 * r)) = r` (`r ≥ 0`). -/
theorem subGammaRate_add_sqrt_two_mul {r : ℝ} (hr : 0 ≤ r) :
    subGammaRate (r + √(2 * r)) = r := by
  have hsq : 1 + 2 * (r + √(2 * r)) = (1 + √(2 * r)) ^ 2 := by
    calc 1 + 2 * (r + √(2 * r))
        = 1 + 2 * √(2 * r) + (√(2 * r)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
      _ = (1 + √(2 * r)) ^ 2 := by ring
  rw [subGammaRate_def, hsq, Real.sqrt_sq (by positivity)]; ring

/-- Strict monotonicity of `subGammaRate` on `[0, ∞)`. -/
theorem strictMonoOn_subGammaRate : StrictMonoOn subGammaRate (Ici 0) := by
  intro u₁ (hu₁ : 0 ≤ u₁) u₂ (hu₂ : 0 ≤ u₂) hlt
  have h1 : 1 ≤ √(1 + 2 * u₁) := by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
  have h2 : 1 < √(1 + 2 * u₂) := by rw [Real.lt_sqrt zero_le_one]; nlinarith
  have hdiff : (√(1 + 2 * u₂) - √(1 + 2 * u₁)) * (√(1 + 2 * u₂) + √(1 + 2 * u₁)) =
      2 * (u₂ - u₁) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * u₂),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * u₁)]
  rw [subGammaRate_def, subGammaRate_def]
  nlinarith [mul_lt_mul_of_pos_left (by linarith : 2 < √(1 + 2 * u₂) + √(1 + 2 * u₁))
    (sub_pos.mpr hlt)]

/-- The Legendre–Fenchel optimizer `(1 - 1 / √(1 + 2 * c * t / v)) / c` of the sub-gamma cumulant
bound when `v > 0` and `c > 0`. -/
noncomputable def subGammaOptTilt (v c : ℝ≥0) (t : ℝ) : ℝ :=
  ((1 : ℝ) - 1 / √(1 + 2 * (c : ℝ) * t / (v : ℝ))) / (c : ℝ)

/-- Definitional unfolding of `subGammaOptTilt`. -/
lemma subGammaOptTilt_def (v c : ℝ≥0) (t : ℝ) :
    subGammaOptTilt v c t = ((1 : ℝ) - 1 / √(1 + 2 * (c : ℝ) * t / (v : ℝ))) / (c : ℝ) := by rfl

/-- At `t = 0`, `subGammaOptTilt v c 0` vanishes. -/
@[simp, grind =]
lemma subGammaOptTilt_zero_right (v c : ℝ≥0) : subGammaOptTilt v c 0 = 0 := by
  simp [subGammaOptTilt]

/-- Nonnegativity of `subGammaOptTilt v c t` for `v > 0`, `c > 0`, and `t ≥ 0`. -/
theorem subGammaOptTilt_nonneg {v c : ℝ≥0} {t : ℝ} (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ subGammaOptTilt v c t := by
  have hv' : (0 : ℝ) < v := hv; have hc' : (0 : ℝ) < c := hc
  have h1 : 1 ≤ √(1 + 2 * (c : ℝ) * t / (v : ℝ)) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    linarith [show 0 ≤ 2 * (c : ℝ) * t / (v : ℝ) by positivity]
  rw [subGammaOptTilt_def]
  exact div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h1 (by positivity))) hc'.le

/-- Admissibility `c * subGammaOptTilt v c t < 1` for `v > 0`, `c > 0`, and `t ≥ 0`. -/
theorem mul_subGammaOptTilt_lt_one {v c : ℝ≥0} {t : ℝ} (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    (c : ℝ) * subGammaOptTilt v c t < 1 := by
  have hv' : (0 : ℝ) < v := hv; have hc' : (0 : ℝ) < c := hc
  have hsqrt_pos : 0 < √(1 + 2 * (c : ℝ) * t / (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [subGammaOptTilt_def, mul_div_cancel₀ _ hc'.ne']
  linarith [show 0 < 1 / √(1 + 2 * (c : ℝ) * t / (v : ℝ)) by positivity]

/-- Evaluation of the Legendre–Fenchel objective at `subGammaOptTilt v c t` equals
`(v / c ^ 2) * subGammaRate (c * t / v)`. -/
theorem subGammaOptTilt_legendre_eq {v c : ℝ≥0} {t : ℝ} (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    subGammaOptTilt v c t * t -
        (v : ℝ) * subGammaOptTilt v c t ^ 2 / (2 * (1 - (c : ℝ) * subGammaOptTilt v c t)) =
      ((v : ℝ) / (c : ℝ) ^ 2) * subGammaRate ((c : ℝ) * t / (v : ℝ)) := by
  have hv' : (0 : ℝ) < v := hv; have hc' : (0 : ℝ) < c := hc
  let u : ℝ := (c : ℝ) * t / (v : ℝ); have hu : 0 ≤ u := by dsimp [u]; positivity
  let r : ℝ := √(1 + 2 * u); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  rw [subGammaOptTilt_def, subGammaRate_def,
    show 2 * (c : ℝ) * t / (v : ℝ) = 2 * u by dsimp [u]; ring]
  change ((1 - 1 / r) / (c : ℝ)) * t -
      (v : ℝ) * ((1 - 1 / r) / (c : ℝ)) ^ 2 / (2 * (1 - (c : ℝ) * ((1 - 1 / r) / (c : ℝ)))) =
    ((v : ℝ) / (c : ℝ) ^ 2) * (1 + u - r)
  rw [show 1 - (c : ℝ) * ((1 - 1 / r) / (c : ℝ)) = 1 / r by field_simp; ring,
    show t = (v : ℝ) * u / (c : ℝ) by dsimp [u]; field_simp]
  field_simp; linear_combination Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * u)

/-- Global Legendre–Fenchel upper bound: for `v > 0`, `c > 0`, `t ≥ 0`, and any `s` with
`c * s < 1`, `s * t - v * s ^ 2 / (2 * (1 - c * s)) ≤ (v / c ^ 2) * subGammaRate (c * t / v)`. -/
theorem legendre_le_subGammaRate {v c : ℝ≥0} {t s : ℝ} (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t)
    (hcs : (c : ℝ) * s < 1) :
    s * t - (v : ℝ) * s ^ 2 / (2 * (1 - (c : ℝ) * s)) ≤
      ((v : ℝ) / (c : ℝ) ^ 2) * subGammaRate ((c : ℝ) * t / (v : ℝ)) := by
  have hv' : (0 : ℝ) < v := hv; have hc' : (0 : ℝ) < c := hc
  have hw_pos : 0 < 1 - (c : ℝ) * s := sub_pos.mpr hcs
  let u : ℝ := (c : ℝ) * t / (v : ℝ); have hu : 0 ≤ u := by dsimp [u]; positivity
  let r : ℝ := √(1 + 2 * u)
  have hdiff : ((v : ℝ) / (c : ℝ) ^ 2) * subGammaRate ((c : ℝ) * t / (v : ℝ)) -
      (s * t - (v : ℝ) * s ^ 2 / (2 * (1 - (c : ℝ) * s))) =
      (v : ℝ) * ((1 - (c : ℝ) * s) * r - 1) ^ 2 / (2 * (c : ℝ) ^ 2 * (1 - (c : ℝ) * s)) := by
    rw [subGammaRate_def]
    change ((v : ℝ) / (c : ℝ) ^ 2) * (1 + u - r) -
        (s * t - (v : ℝ) * s ^ 2 / (2 * (1 - (c : ℝ) * s))) =
      (v : ℝ) * ((1 - (c : ℝ) * s) * r - 1) ^ 2 / (2 * (c : ℝ) ^ 2 * (1 - (c : ℝ) * s))
    rw [show t = (v : ℝ) * u / (c : ℝ) by dsimp [u]; field_simp]
    field_simp
    linear_combination -(1 - (c : ℝ) * s) ^ 2 * Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * u)
  linarith [show 0 ≤ (v : ℝ) * ((1 - (c : ℝ) * s) * r - 1) ^ 2 /
      (2 * (c : ℝ) ^ 2 * (1 - (c : ℝ) * s)) by positivity]

/-- The rational Bernstein lower bound `t ^ 2 / (2 * (v + c * t))` on the scaled sub-gamma rate
`(v / c ^ 2) * subGammaRate (c * t / v)` for `v > 0`, `c > 0`, and `t ≥ 0`. -/
theorem div_le_mul_subGammaRate {v c : ℝ≥0} {t : ℝ} (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    t ^ 2 / (2 * ((v : ℝ) + (c : ℝ) * t)) ≤
      ((v : ℝ) / (c : ℝ) ^ 2) * subGammaRate ((c : ℝ) * t / (v : ℝ)) := by
  have hv' : (0 : ℝ) < v := hv
  have hc' : (0 : ℝ) < c := hc
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left (div_le_subGammaRate (by positivity)) (by positivity))

/-- The rational tilt `t / (v + c * t)` achieving the Bernstein exponent for `v > 0`, `t ≥ 0`. -/
noncomputable def subGammaRatTilt (v c : ℝ≥0) (t : ℝ) : ℝ := t / ((v : ℝ) + (c : ℝ) * t)

/-- Definitional unfolding of `subGammaRatTilt`. -/
lemma subGammaRatTilt_def (v c : ℝ≥0) (t : ℝ) :
    subGammaRatTilt v c t = t / ((v : ℝ) + (c : ℝ) * t) := by rfl

/-- At `t = 0`, `subGammaRatTilt v c 0` vanishes. -/
@[simp, grind =]
lemma subGammaRatTilt_zero_right (v c : ℝ≥0) : subGammaRatTilt v c 0 = 0 := by
  simp [subGammaRatTilt]

/-- Nonnegativity of `subGammaRatTilt v c t` for `t ≥ 0`. -/
theorem subGammaRatTilt_nonneg (v c : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ subGammaRatTilt v c t := by rw [subGammaRatTilt_def]; positivity

/-- Admissibility `c * subGammaRatTilt v c t < 1` for `v > 0`, `c ≥ 0`, and `t ≥ 0`. -/
theorem mul_subGammaRatTilt_lt_one {v : ℝ≥0} (c : ℝ≥0) {t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    (c : ℝ) * subGammaRatTilt v c t < 1 := by
  have hv' : (0 : ℝ) < v := hv
  rw [subGammaRatTilt_def, mul_div_assoc', div_lt_one (by positivity)]; linarith

/-- Evaluation of the Legendre–Fenchel objective at `subGammaRatTilt v c t` equals
`t ^ 2 / (2 * (v + c * t))` for `v > 0` and `t ≥ 0`. -/
theorem subGammaRatTilt_legendre_eq {v : ℝ≥0} (c : ℝ≥0) {t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    subGammaRatTilt v c t * t -
        (v : ℝ) * subGammaRatTilt v c t ^ 2 / (2 * (1 - (c : ℝ) * subGammaRatTilt v c t)) =
      t ^ 2 / (2 * ((v : ℝ) + (c : ℝ) * t)) := by
  have hv' : (0 : ℝ) < v := hv
  have hden : 0 < (v : ℝ) + (c : ℝ) * t := by positivity
  rw [subGammaRatTilt_def, show 1 - (c : ℝ) * (t / ((v : ℝ) + (c : ℝ) * t)) =
      (v : ℝ) / ((v : ℝ) + (c : ℝ) * t) by field_simp; ring]
  field_simp; ring

/-- Exact quantile evaluation of the scaled sub-gamma rate at `t = √(2 * v * s) + c * s` when
`v > 0`, `c > 0`, and `s ≥ 0`. -/
theorem mul_subGammaRate_quantile_eq {v c : ℝ≥0} {s : ℝ} (hv : 0 < v) (hc : 0 < c) (hs : 0 ≤ s) :
    ((v : ℝ) / (c : ℝ) ^ 2) *
        subGammaRate ((c : ℝ) * (√(2 * (v : ℝ) * s) + (c : ℝ) * s) / (v : ℝ)) = s := by
  have hv' : (0 : ℝ) < v := hv; have hc' : (0 : ℝ) < c := hc
  let r : ℝ := (c : ℝ) ^ 2 * s / (v : ℝ); have hr : 0 ≤ r := by dsimp [r]; positivity
  have harg : (c : ℝ) * (√(2 * (v : ℝ) * s) + (c : ℝ) * s) / (v : ℝ) = r + √(2 * r) := by
    have hsqrt : (c : ℝ) * √(2 * (v : ℝ) * s) / (v : ℝ) = √(2 * r) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (c : ℝ) * √(2 * (v : ℝ) * s) / (v : ℝ))]
      congr 1; dsimp [r]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    dsimp [r]; rw [← hsqrt]; ring
  rw [harg, subGammaRate_add_sqrt_two_mul hr]; dsimp [r]; field_simp

/-! ### 3. Structural closure, moments, and independent sums -/

section Structural

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {v v' c c' : ℝ≥0}

/-- Almost-everywhere congruence for `HasSubGammaMGF`. -/
theorem HasSubGammaMGF.congr (h : HasSubGammaMGF X v c μ) (hXY : X =ᵐ[μ] Y) :
    HasSubGammaMGF Y v c μ :=
  ⟨fun _ ht hct ↦ (h.integrable_exp_mul ht hct).congr (hXY.mono fun _ hω ↦ by dsimp; rw [hω]),
    fun _ ht hct ↦ (mgf_congr hXY.symm).trans_le (h.mgf_le ht hct)⟩

/-- Almost-everywhere equivalence of `HasSubGammaMGF`. -/
lemma hasSubGammaMGF_congr (hXY : X =ᵐ[μ] Y) :
    HasSubGammaMGF X v c μ ↔ HasSubGammaMGF Y v c μ :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr hXY.symm⟩

/-- Almost-everywhere congruence for `HasTwoSidedSubGammaMGF`. -/
theorem HasTwoSidedSubGammaMGF.congr (h : HasTwoSidedSubGammaMGF X v c μ) (hXY : X =ᵐ[μ] Y) :
    HasTwoSidedSubGammaMGF Y v c μ := ⟨h.1.congr hXY, h.2.congr hXY.neg⟩

/-- Almost-everywhere equivalence of `HasTwoSidedSubGammaMGF`. -/
lemma hasTwoSidedSubGammaMGF_congr (hXY : X =ᵐ[μ] Y) :
    HasTwoSidedSubGammaMGF X v c μ ↔ HasTwoSidedSubGammaMGF Y v c μ :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr hXY.symm⟩

/-- The zero function is right-tail sub-gamma with `(0, 0)` under a zero or probability measure. -/
theorem HasSubGammaMGF.fun_zero [IsZeroOrProbabilityMeasure μ] :
    HasSubGammaMGF (fun _ ↦ 0) 0 0 μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _ <;>
    exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- `0 : Ω → ℝ` is right-tail sub-gamma with `(0, 0)` under any zero or probability measure. -/
theorem HasSubGammaMGF.zero [IsZeroOrProbabilityMeasure μ] :
    HasSubGammaMGF (0 : Ω → ℝ) 0 0 μ := HasSubGammaMGF.fun_zero

/-- Every function is right-tail sub-gamma under the zero measure. -/
theorem HasSubGammaMGF.zero_measure : HasSubGammaMGF X v c (0 : Measure Ω) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp [Real.exp_nonneg]⟩

/-- The zero function is two-sided sub-gamma with `(0, 0)` under a zero or probability measure. -/
theorem HasTwoSidedSubGammaMGF.fun_zero [IsZeroOrProbabilityMeasure μ] :
    HasTwoSidedSubGammaMGF (fun _ ↦ 0) 0 0 μ := by
  refine ⟨HasSubGammaMGF.fun_zero, ?_⟩
  rw [show -(fun _ : Ω ↦ (0 : ℝ)) = fun _ ↦ 0 by ext; simp]; exact HasSubGammaMGF.fun_zero

/-- `0 : Ω → ℝ` is two-sided sub-gamma with `(0, 0)` under any zero or probability measure. -/
theorem HasTwoSidedSubGammaMGF.zero [IsZeroOrProbabilityMeasure μ] :
    HasTwoSidedSubGammaMGF (0 : Ω → ℝ) 0 0 μ := HasTwoSidedSubGammaMGF.fun_zero

/-- Every function is two-sided sub-gamma under the zero measure. -/
theorem HasTwoSidedSubGammaMGF.zero_measure : HasTwoSidedSubGammaMGF X v c (0 : Measure Ω) :=
  ⟨HasSubGammaMGF.zero_measure, HasSubGammaMGF.zero_measure⟩

/-- Pullback of `HasSubGammaMGF` along an a.e.-measurable map. -/
theorem HasSubGammaMGF.of_map {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {T : Ω' → Ω} (hT : AEMeasurable T ν) (h : HasSubGammaMGF X v c (ν.map T)) :
    HasSubGammaMGF (X ∘ T) v c ν :=
  ⟨fun _ ht hct ↦ (integrable_map_measure
      (h.integrable_exp_mul ht hct).aestronglyMeasurable hT).mp (h.integrable_exp_mul ht hct),
    fun _ ht hct ↦ (mgf_map hT
      (h.integrable_exp_mul ht hct).aestronglyMeasurable).symm.trans_le (h.mgf_le ht hct)⟩

/-- Pushforward characterization of `HasSubGammaMGF` under `μ.map X`. -/
theorem HasSubGammaMGF.id_map_iff (hX : AEMeasurable X μ) :
    HasSubGammaMGF id v c (μ.map X) ↔ HasSubGammaMGF X v c μ :=
  ⟨fun h ↦ Function.id_comp X ▸ HasSubGammaMGF.of_map hX h,
    fun h ↦ ⟨fun _ ht hct ↦ (integrable_map_measure (by fun_prop) hX).mpr
      (h.integrable_exp_mul ht hct), fun t ht hct ↦ (mgf_id_map hX ▸ h.mgf_le ht hct)⟩⟩

/-- Pullback of `HasTwoSidedSubGammaMGF` along an a.e.-measurable map. -/
theorem HasTwoSidedSubGammaMGF.of_map {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {T : Ω' → Ω} (hT : AEMeasurable T ν) (h : HasTwoSidedSubGammaMGF X v c (ν.map T)) :
    HasTwoSidedSubGammaMGF (X ∘ T) v c ν :=
  ⟨HasSubGammaMGF.of_map hT h.1, HasSubGammaMGF.of_map (X := -X) hT h.2⟩

/-- Pushforward characterization of `HasTwoSidedSubGammaMGF` under `μ.map X`. -/
theorem HasTwoSidedSubGammaMGF.id_map_iff (hX : AEMeasurable X μ) :
    HasTwoSidedSubGammaMGF id v c (μ.map X) ↔ HasTwoSidedSubGammaMGF X v c μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs, hasTwoSidedSubGammaMGF_iff_abs]
  exact ⟨fun ⟨hint, hmgf⟩ ↦ ⟨fun t hct ↦
      (integrable_map_measure (hint t hct).aestronglyMeasurable hX).mp (hint t hct),
      fun t hct ↦ (mgf_id_map hX ▸ hmgf t hct)⟩,
    fun ⟨hint, hmgf⟩ ↦ ⟨fun t hct ↦ (integrable_map_measure (by fun_prop) hX).mpr (hint t hct),
      fun t hct ↦ (mgf_id_map hX ▸ hmgf t hct)⟩⟩

/-- Monotonicity of `HasSubGammaMGF` in the variance factor `v` and scale parameter `c`. -/
theorem HasSubGammaMGF.mono (h : HasSubGammaMGF X v c μ) (hv : v ≤ v') (hc : c ≤ c') :
    HasSubGammaMGF X v' c' μ := by
  have hv' : (v : ℝ) ≤ v' := hv
  have hc' : (c : ℝ) ≤ c' := hc
  refine ⟨fun t ht hct' ↦ h.integrable_exp_mul ht
      ((mul_le_mul_of_nonneg_right hc' ht).trans_lt hct'), fun t ht hct' ↦ ?_⟩
  have hct : (c : ℝ) * t < 1 := (mul_le_mul_of_nonneg_right hc' ht).trans_lt hct'
  refine (h.mgf_le ht hct).trans (Real.exp_le_exp.mpr ?_)
  calc (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))
      ≤ (v' : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)) := by gcongr
    _ ≤ (v' : ℝ) * t ^ 2 / (2 * (1 - (c' : ℝ) * t)) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)

/-- Monotonicity of `HasTwoSidedSubGammaMGF` in the variance factor `v` and scale parameter `c`. -/
theorem HasTwoSidedSubGammaMGF.mono (h : HasTwoSidedSubGammaMGF X v c μ) (hv : v ≤ v')
    (hc : c ≤ c') : HasTwoSidedSubGammaMGF X v' c' μ := ⟨h.1.mono hv hc, h.2.mono hv hc⟩

/-- Nonnegative scalar multiplication of a right-tail sub-gamma random variable scales `(v, c)` to
`(a ^ 2 * v, a * c)`. -/
theorem HasSubGammaMGF.const_mul_nonneg (h : HasSubGammaMGF X v c μ) (a : ℝ≥0) :
    HasSubGammaMGF (fun ω ↦ (a : ℝ) * X ω) (a ^ 2 * v) (a * c) μ := by
  refine ⟨fun t ht hact ↦ ?_, fun t ht hact ↦ ?_⟩
  · simpa only [mul_assoc, mul_left_comm t (a : ℝ)] using
      h.integrable_exp_mul (t := (a : ℝ) * t) (by positivity) (by push_cast at hact; linarith)
  · rw [mgf_const_mul]
    refine (h.mgf_le (t := (a : ℝ) * t) (by positivity)
      (by push_cast at hact; linarith)).trans_eq ?_
    congr 1; push_cast; ring

/-- Arbitrary real scalar multiplication of a two-sided sub-gamma random variable scales `(v, c)`
to `(‖a‖₊ ^ 2 * v, ‖a‖₊ * c)`. -/
theorem HasTwoSidedSubGammaMGF.const_mul (h : HasTwoSidedSubGammaMGF X v c μ) (a : ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ a * X ω) (‖a‖₊ ^ 2 * v) (‖a‖₊ * c) μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have ha_norm : (‖a‖₊ : ℝ) = |a| := by simp [coe_nnNorm, Real.norm_eq_abs]
  refine ⟨fun t hact ↦ ?_, fun t hact ↦ ?_⟩
  · simpa only [mul_assoc, mul_left_comm t a] using
      h.integrable_exp_mul (t := a * t) (by rw [abs_mul]; push_cast [ha_norm] at hact; linarith)
  · rw [mgf_const_mul]
    refine (h.mgf_le (t := a * t)
      (by rw [abs_mul]; push_cast [ha_norm] at hact; linarith)).trans_eq ?_
    congr 1; rw [abs_mul]; push_cast [ha_norm]; rw [sq_abs]; ring

/-- Every sub-Gaussian random variable with parameter `v` is two-sided sub-gamma with `(v, 0)`. -/
theorem HasSubgaussianMGF.hasTwoSidedSubGammaMGF (h : HasSubgaussianMGF X v μ) :
    HasTwoSidedSubGammaMGF X v 0 μ :=
  hasTwoSidedSubGammaMGF_iff_abs.mpr
    ⟨fun t _ ↦ h.integrable_exp_mul t, fun t _ ↦ by simpa using h.mgf_le t⟩

/-- Every sub-Gaussian random variable with parameter `v` is right-tail sub-gamma with `(v, 0)`. -/
theorem HasSubgaussianMGF.hasSubGammaMGF (h : HasSubgaussianMGF X v μ) :
    HasSubGammaMGF X v 0 μ := h.hasTwoSidedSubGammaMGF.right

/-- At scale parameter `c = 0`, two-sided sub-gamma MGF control is equivalent to sub-Gaussian MGF
control with the same variance factor `v`. -/
theorem hasTwoSidedSubGammaMGF_zero_right_iff :
    HasTwoSidedSubGammaMGF X v 0 μ ↔ HasSubgaussianMGF X v μ :=
  ⟨fun h ↦ ⟨fun _ ↦ h.integrable_exp_mul (by simp),
      fun t ↦ by simpa using h.mgf_le (t := t) (by simp)⟩,
    fun h ↦ h.hasTwoSidedSubGammaMGF⟩

/-- Any measure supporting a right-tail sub-gamma random variable is finite. -/
theorem HasSubGammaMGF.isFiniteMeasure (h : HasSubGammaMGF X v c μ) : IsFiniteMeasure μ :=
  TauCeti.zero_mem_integrableExpSet_iff.mp
    (h.integrable_exp_mul (t := 0) le_rfl (by simp))

/-- Any measure supporting a right-tail sub-gamma variable has total mass `μ Set.univ ≤ 1`. -/
theorem HasSubGammaMGF.measure_univ_le_one (h : HasSubGammaMGF X v c μ) : μ Set.univ ≤ 1 := by
  let _ := h.isFiniteMeasure
  have h0 := h.mgf_le (t := 0) le_rfl (by simp)
  simp only [mgf_zero', sq, mul_zero, zero_div, Real.exp_zero] at h0
  rwa [← ENNReal.ofReal_one, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) zero_le_one]

/-- Every right-tail sub-gamma random variable is `AEMeasurable`. -/
theorem HasSubGammaMGF.aemeasurable (h : HasSubGammaMGF X v c μ) : AEMeasurable X μ := by
  set t₀ : ℝ := ((c : ℝ) + 1)⁻¹
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have hct₀ : (c : ℝ) * t₀ < 1 := by dsimp [t₀]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  exact Real.aemeasurable_of_aemeasurable_exp_mul ht₀_pos.ne'
    (h.integrable_exp_mul ht₀_pos.le hct₀).aemeasurable

/-- Every right-tail sub-gamma random variable is `AEStronglyMeasurable`. -/
theorem HasSubGammaMGF.aestronglyMeasurable (h : HasSubGammaMGF X v c μ) :
    AEStronglyMeasurable X μ := h.aemeasurable.aestronglyMeasurable

/-- Zero belongs to the interior of `integrableExpSet X μ` for any two-sided sub-gamma variable. -/
theorem HasTwoSidedSubGammaMGF.zero_mem_interior_integrableExpSet
    (h : HasTwoSidedSubGammaMGF X v c μ) : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  set t₀ : ℝ := ((c : ℝ) + 1)⁻¹
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr ht₀_pos) ht₀_pos) fun t ht ↦ ?_
  exact h.integrable_exp_mul ((mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le c.coe_nonneg).trans_lt
    (by dsimp [t₀]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith))

/-- Every two-sided sub-gamma random variable belongs to `L^p(μ)` for every finite `p : ℝ≥0`. -/
theorem HasTwoSidedSubGammaMGF.memLp (h : HasTwoSidedSubGammaMGF X v c μ) (p : ℝ≥0) : MemLp X p μ :=
  memLp_of_mem_interior_integrableExpSet h.zero_mem_interior_integrableExpSet p

/-- Every two-sided sub-gamma random variable is `μ`-integrable. -/
theorem HasTwoSidedSubGammaMGF.integrable (h : HasTwoSidedSubGammaMGF X v c μ) : Integrable X μ :=
  integrable_of_mem_interior_integrableExpSet h.zero_mem_interior_integrableExpSet

/-- On a probability space, every integrable right-tail sub-gamma random variable has nonpositive
expectation `μ[X] ≤ 0`. -/
theorem HasSubGammaMGF.integral_nonpos [IsProbabilityMeasure μ]
    (h : HasSubGammaMGF X v c μ) (hX : Integrable X μ) : μ[X] ≤ 0 := by
  set t₀ : ℝ := ((c : ℝ) + 1)⁻¹
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have hbound : ∀ t ∈ Ioo 0 t₀, μ[X] ≤ (v : ℝ) * t / (2 * (1 - (c : ℝ) * t)) := by
    intro t ht
    have hct : (c : ℝ) * t < 1 :=
      (mul_le_mul_of_nonneg_left ht.2.le c.coe_nonneg).trans_lt
        (by dsimp [t₀]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith)
    have hjensen : Real.exp (t * μ[X]) ≤ mgf X μ t := by
      rw [mgf, ← integral_const_mul]
      exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (by simp)
        (hX.const_mul t) (h.integrable_exp_mul ht.1.le hct)
    have hle := Real.exp_le_exp.mp (hjensen.trans (h.mgf_le ht.1.le hct))
    exact le_of_mul_le_mul_left (by convert hle using 1; ring) ht.1
  have htend : Tendsto (fun t : ℝ ↦ (v : ℝ) * t / (2 * (1 - (c : ℝ) * t))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (v : ℝ) * t / (2 * (1 - (c : ℝ) * t))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀_pos) hbound)

/-- On a probability space, every two-sided sub-gamma random variable has mean zero (`μ[X] = 0`). -/
theorem HasTwoSidedSubGammaMGF.integral_eq_zero [IsProbabilityMeasure μ]
    (h : HasTwoSidedSubGammaMGF X v c μ) : μ[X] = 0 := by
  have h1 : μ[X] ≤ 0 := h.1.integral_nonpos h.integrable
  have h2 : μ[-X] ≤ 0 := h.2.integral_nonpos h.integrable.neg
  simp only [Pi.neg_apply, integral_neg] at h2; linarith

/-- Sum of two independent right-tail sub-gamma variables has parameters `(v + v', max c c')`. -/
theorem HasSubGammaMGF.add_of_indepFun
    (hX : HasSubGammaMGF X v c μ) (hY : HasSubGammaMGF Y v' c' μ) (hindep : X ⟂ᵢ[μ] Y) :
    HasSubGammaMGF (fun ω ↦ X ω + Y ω) (v + v') (max c c') μ := by
  have hX' := hX.mono le_rfl (le_max_left c c')
  have hY' := hY.mono le_rfl (le_max_right c c')
  refine ⟨fun _ ht hct ↦ hindep.integrable_exp_mul_add (hX'.integrable_exp_mul ht hct)
    (hY'.integrable_exp_mul ht hct), fun t ht hct ↦ ?_⟩
  change mgf (X + Y) μ t ≤ _
  rw [hindep.mgf_add (hX'.integrable_exp_mul ht hct).aestronglyMeasurable
    (hY'.integrable_exp_mul ht hct).aestronglyMeasurable]
  calc mgf X μ t * mgf Y μ t
      ≤ Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - ((max c c' : ℝ≥0) : ℝ) * t))) *
          Real.exp ((v' : ℝ) * t ^ 2 / (2 * (1 - ((max c c' : ℝ≥0) : ℝ) * t))) :=
        mul_le_mul (hX'.mgf_le ht hct) (hY'.mgf_le ht hct) mgf_nonneg (Real.exp_nonneg _)
    _ = Real.exp (((v + v' : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - ((max c c' : ℝ≥0) : ℝ) * t))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Sum of two independent two-sided sub-gamma variables has parameters `(v + v', max c c')`. -/
theorem HasTwoSidedSubGammaMGF.add_of_indepFun
    (hX : HasTwoSidedSubGammaMGF X v c μ) (hY : HasTwoSidedSubGammaMGF Y v' c' μ)
    (hindep : X ⟂ᵢ[μ] Y) : HasTwoSidedSubGammaMGF (fun ω ↦ X ω + Y ω) (v + v') (max c c') μ :=
  ⟨hX.1.add_of_indepFun hY.1 hindep,
    (hX.2.add_of_indepFun hY.2 (hindep.neg_left.neg_right)).congr
      (.of_forall fun _ ↦ by simp [Pi.neg_apply, neg_add_rev, add_comm])⟩

/-- Independent additive stability: if `(X i)` is mutually independent under `μ` and each `X i`
(`i ∈ s`) satisfies `HasSubGammaMGF (X i) (v i) (c i) μ`, then `∑ i ∈ s, X i` satisfies
`HasSubGammaMGF` with variance `∑ i ∈ s, v i` and scale `s.sup c`. -/
theorem HasSubGammaMGF.sum_of_iIndepFun [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {v c : ι → ℝ≥0} {s : Finset ι}
    (hX : ∀ i ∈ s, HasSubGammaMGF (X i) (v i) (c i) μ) :
    HasSubGammaMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) (s.sup c) μ := by
  set C : ℝ≥0 := s.sup c
  have hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ := fun i hi ↦ (hX i hi).aemeasurable
  have hX_mono : ∀ i ∈ s, HasSubGammaMGF (X i) (v i) C μ :=
    fun i hi ↦ (hX i hi).mono le_rfl (Finset.le_sup hi)
  refine ⟨fun _ ht hCt ↦ h_indep.integrable_exp_mul_fun_sum
      fun i hi ↦ (hX_mono i hi).integrable_exp_mul ht hCt, fun t ht hCt ↦ ?_⟩
  rw [h_indep.mgf_sum_of_aemeasurable hX_meas]
  calc ∏ i ∈ s, mgf (X i) μ t
      ≤ ∏ i ∈ s, Real.exp ((v i : ℝ) * t ^ 2 / (2 * (1 - (C : ℝ) * t))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦ (hX_mono i hi).mgf_le ht hCt
    _ = Real.exp (((∑ i ∈ s, v i : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - (C : ℝ) * t))) := by
        rw [← Real.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul, Finset.sum_div]

/-- Independent additive stability (two-sided): if `(X i)` is mutually independent under `μ` and
each `X i` (`i ∈ s`) satisfies `HasTwoSidedSubGammaMGF (X i) (v i) (c i) μ`, then `∑ i ∈ s, X i`
satisfies `HasTwoSidedSubGammaMGF` with variance `∑ i ∈ s, v i` and scale `s.sup c`. -/
theorem HasTwoSidedSubGammaMGF.sum_of_iIndepFun [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {v c : ι → ℝ≥0} {s : Finset ι}
    (hX : ∀ i ∈ s, HasTwoSidedSubGammaMGF (X i) (v i) (c i) μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) (s.sup c) μ :=
  ⟨HasSubGammaMGF.sum_of_iIndepFun h_indep fun i hi ↦ (hX i hi).1,
    (HasSubGammaMGF.sum_of_iIndepFun (h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
      fun i hi ↦ (hX i hi).2).congr (.of_forall fun _ ↦ by simp [Finset.sum_neg_distrib])⟩

end Structural

/-! ### 4. Canonical sub-gamma families and separation from sub-Gaussianity -/

section CanonicalFamilies

private lemma neg_log_one_add_add_le_sq_div_two {w : ℝ} (hw : 0 ≤ w) :
    -Real.log (1 + w) + w ≤ w ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + Real.log (1 + x) - x
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have hx1 : (0 : ℝ) < 1 + x := by linarith [show 0 ≤ x from hx]
    exact ((((hasDerivAt_id' x).pow 2).div_const 2).add
      (((hasDerivAt_id' x).const_add 1).log hx1.ne') |>.sub (hasDerivAt_id' x)).congr_deriv
      (by field_simp; ring)
  have hle : g 0 ≤ g w := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by have hx' : 0 ≤ x := interior_subset hx; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hw hw
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.log_one, sub_zero] at hle
  linarith

/-- **Bernstein bridge (one-sided)**: on a probability space, any centered `L²(μ)` random variable
`X` bounded above almost surely by `b : ℝ≥0` has a right-tail sub-gamma moment-generating function
with variance factor `Real.toNNReal (∫ ω, X ω ^ 2 ∂μ)` and scale parameter `b / 3`. -/
theorem hasSubGammaMGF_of_memLp_of_ae_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {b : ℝ≥0}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, X ω ≤ (b : ℝ)) :
    HasSubGammaMGF X (Real.toNNReal (∫ ω, X ω ^ 2 ∂μ)) (b / 3) μ := by
  refine ⟨fun t ht _ ↦ integrable_exp_mul_of_le t b ht hX.aestronglyMeasurable.aemeasurable hb,
    fun t ht hct ↦ ?_⟩
  rw [Real.coe_toNNReal _ (integral_nonneg fun ω ↦ sq_nonneg (X ω))]
  refine (hX.mgf_le_exp_of_ae_le hmean hb ht (by push_cast at hct; linarith)).trans_eq ?_
  congr 1; push_cast; ring

/-- **Bernstein bridge (two-sided)**: on a probability space, any a.e.-measurable centered random
variable `X` satisfying `|X| ≤ b` almost surely has a two-sided sub-gamma moment-generating
function with variance factor `Real.toNNReal (∫ ω, X ω ^ 2 ∂μ)` and scale parameter `b / 3`. -/
theorem hasTwoSidedSubGammaMGF_of_ae_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {b : ℝ≥0}
    (hX : AEMeasurable X μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ (b : ℝ)) :
    HasTwoSidedSubGammaMGF X (Real.toNNReal (∫ ω, X ω ^ 2 ∂μ)) (b / 3) μ := by
  have hL2 : MemLp X 2 μ :=
    MemLp.of_bound hX.aestronglyMeasurable b (hb.mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
  refine ⟨hasSubGammaMGF_of_memLp_of_ae_le hL2 hmean (hb.mono fun _ hω ↦ (le_abs_self _).trans hω),
    ?_⟩
  simpa only [Pi.neg_apply, neg_sq] using (hasSubGammaMGF_of_memLp_of_ae_le hL2.neg
    (by simp [integral_neg, hmean]) (hb.mono fun _ hω ↦ (neg_le_abs _).trans hω))

/-- **Gamma right-tail bridge**: under `gammaMeasure a r` (`a > 0`, `r > 0`), the centered variable
`x ↦ x - a / r` has a right-tail sub-gamma moment-generating function with variance factor
`a / r ^ 2` and scale parameter `1 / r`. -/
theorem hasSubGammaMGF_sub_gammaMeasure {a r : ℝ≥0} (ha : 0 < a) (hr : 0 < r) :
    HasSubGammaMGF (fun x : ℝ ↦ x - (a : ℝ) / (r : ℝ)) (a / r ^ 2) (1 / r) (gammaMeasure a r) := by
  have ha' : (0 : ℝ) < a := ha; have hr' : (0 : ℝ) < r := hr
  refine ⟨fun t _ hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · have htr : t < (r : ℝ) :=
      (div_lt_one hr').mp (by push_cast at hct; simpa [div_eq_inv_mul] using hct)
    rw [show (fun x : ℝ ↦ Real.exp (t * (x - (a : ℝ) / (r : ℝ)))) =
        fun x : ℝ ↦ Real.exp (-(t * ((a : ℝ) / (r : ℝ)))) * Real.exp (t * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha' hr' htr).const_mul _
  · have htr : t < (r : ℝ) :=
      (div_lt_one hr').mp (by push_cast at hct; simpa [div_eq_inv_mul] using hct)
    have h1_sub : 0 < 1 - t / (r : ℝ) := sub_pos.mpr ((div_lt_one hr').mpr htr)
    have hm : mgf (fun x : ℝ ↦ x - (a : ℝ) / (r : ℝ)) (gammaMeasure a r) t =
        Real.exp (-((a : ℝ) * Real.log (1 - t / (r : ℝ)) + (a : ℝ) * (t / (r : ℝ)))) := by
      rw [show (fun x : ℝ ↦ x - (a : ℝ) / (r : ℝ)) = fun x : ℝ ↦ id x + -((a : ℝ) / (r : ℝ))
          from funext fun x ↦ by simp [sub_eq_add_neg],
        mgf_add_const, TauCeti.Probability.mgf_id_gammaMeasure ha' hr' htr,
        Real.rpow_def_of_pos h1_sub, ← Real.exp_add]
      congr 1; ring
    rw [hm]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left
      (Real.neg_log_one_sub_sub_le (x := t / (r : ℝ)) (by positivity) ((div_lt_one hr').mpr htr))
      ha'.le
    exact (le_trans (by linarith) hmul).trans_eq (by push_cast; field_simp)

/-- **Gamma left-tail bridge**: under `gammaMeasure a r` (`a > 0`, `r > 0`), the negated centered
variable `x ↦ a / r - x` has a right-tail sub-gamma moment-generating function with variance factor
`a / r ^ 2` and scale parameter `0` (sub-Gaussian lower tail). -/
theorem hasSubGammaMGF_const_sub_gammaMeasure {a r : ℝ≥0} (ha : 0 < a) (hr : 0 < r) :
    HasSubGammaMGF (fun x : ℝ ↦ (a : ℝ) / (r : ℝ) - x) (a / r ^ 2) 0 (gammaMeasure a r) := by
  have ha' : (0 : ℝ) < a := ha; have hr' : (0 : ℝ) < r := hr
  refine ⟨fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · rw [show (fun x : ℝ ↦ Real.exp (t * ((a : ℝ) / (r : ℝ) - x))) =
        fun x : ℝ ↦ Real.exp (t * ((a : ℝ) / (r : ℝ))) * Real.exp ((-t) * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha' hr' (by linarith)).const_mul _
  · have hm : mgf (fun x : ℝ ↦ (a : ℝ) / (r : ℝ) - x) (gammaMeasure a r) t =
        Real.exp ((a : ℝ) * (-Real.log (1 + t / (r : ℝ)) + t / (r : ℝ))) := by
      rw [show (fun x : ℝ ↦ (a : ℝ) / (r : ℝ) - x) = fun x : ℝ ↦ (a : ℝ) / (r : ℝ) + (-id) x
          from funext fun x ↦ by simp [sub_eq_add_neg],
        mgf_const_add, mgf_neg, TauCeti.Probability.mgf_id_gammaMeasure ha' hr' (by linarith),
        show 1 - -t / (r : ℝ) = 1 + t / (r : ℝ) by ring,
        Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
      congr 1; ring
    rw [hm]; refine Real.exp_le_exp.mpr ?_
    exact (mul_le_mul_of_nonneg_left
      (neg_log_one_add_add_le_sq_div_two (w := t / (r : ℝ)) (by positivity)) ha'.le).trans_eq
      (by push_cast; field_simp; ring)

/-- **Gamma two-sided bridge**: under `gammaMeasure a r` (`a > 0`, `r > 0`), the centered variable
`x ↦ x - a / r` has a two-sided sub-gamma moment-generating function with variance factor
`a / r ^ 2` and scale parameter `1 / r`. -/
theorem hasTwoSidedSubGammaMGF_sub_gammaMeasure {a r : ℝ≥0} (ha : 0 < a) (hr : 0 < r) :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - (a : ℝ) / (r : ℝ)) (a / r ^ 2) (1 / r)
      (gammaMeasure a r) :=
  ⟨hasSubGammaMGF_sub_gammaMeasure ha hr,
    ((hasSubGammaMGF_const_sub_gammaMeasure ha hr).mono (c' := 1 / r) le_rfl (by positivity)).congr
      (.of_forall fun _ ↦ by simp [Pi.neg_apply, neg_sub])⟩

/-- **Chi-squared bridge**: for any degrees-of-freedom parameter `k : ℝ≥0`, under
`TauCeti.Probability.chiSquaredMeasure k`, the centered variable `x ↦ x - k` has a two-sided
sub-gamma moment-generating function with variance factor `2 * k` and scale parameter `2`. -/
theorem hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (k : ℝ≥0) :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - (k : ℝ)) (2 * k) 2
      (TauCeti.Probability.chiSquaredMeasure k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [NNReal.coe_zero, sub_zero, mul_zero, TauCeti.Probability.chiSquaredMeasure_zero]
    refine (HasTwoSidedSubGammaMGF.fun_zero.congr ?_).mono le_rfl (by positivity)
    rw [Filter.EventuallyEq, ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl
  · rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk0))]
    have hg := hasTwoSidedSubGammaMGF_sub_gammaMeasure
      (a := k / 2) (r := 1 / 2) (by positivity) (by norm_num)
    rw [show ((k / 2 : ℝ≥0) : ℝ) = (k : ℝ) / 2 by push_cast; ring,
      show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by push_cast; ring,
      show (k / 2) / (1 / 2 : ℝ≥0) ^ 2 = 2 * k by ext; push_cast; ring,
      show (1 : ℝ≥0) / (1 / 2 : ℝ≥0) = 2 by ext; push_cast; norm_num] at hg
    exact hg.congr (.of_forall fun _ ↦ by ring)

/-- **Laplace bridge**: for any location `m : ℝ` and positive scale `b : ℝ≥0` (`0 < b`), under
`TauCeti.Probability.laplaceMeasure m b`, the centered variable `x ↦ x - m` has a two-sided
sub-gamma moment-generating function with variance factor `2 * b ^ 2` and scale parameter `b`. -/
theorem hasTwoSidedSubGammaMGF_sub_laplaceMeasure (m : ℝ) {b : ℝ≥0} (hb : 0 < b) :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - m) (2 * b ^ 2) b
      (TauCeti.Probability.laplaceMeasure m b) := by
  have hb' : (0 : ℝ) < b := hb
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hmem_fn (t : ℝ) (hbt : (b : ℝ) * |t| < 1) : t ∈ Ioo (-(b : ℝ)⁻¹) (b : ℝ)⁻¹ :=
    abs_lt.mp (by rw [← one_div]; exact (lt_div_iff₀' hb').mpr hbt)
  refine ⟨fun t hbt ↦ ?_, fun t hbt ↦ ?_⟩
  · rw [show (fun x : ℝ ↦ Real.exp (t * (x - m))) =
        fun x : ℝ ↦ Real.exp (-(t * m)) * Real.exp (t * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact ((TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hb' m t).mpr
      (hmem_fn t hbt)).const_mul _
  · set u : ℝ := (b : ℝ) * |t|
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have h1u : 0 < 1 - u := sub_pos.mpr hbt
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hu_sq : (b : ℝ) ^ 2 * t ^ 2 = u ^ 2 := by dsimp [u]; rw [mul_pow, sq_abs]
    rw [show (fun x : ℝ ↦ x - m) = fun x : ℝ ↦ id x + -m from funext fun _ ↦ sub_eq_add_neg _ _,
      mgf_add_const, TauCeti.Probability.mgf_id_laplaceMeasure m (hmem_fn t hbt), hu_sq,
      show Real.exp (m * t) / (1 - u ^ 2) * Real.exp (t * -m) =
        (Real.exp (m * t) * Real.exp (t * -m)) / (1 - u ^ 2) by ring,
      ← Real.exp_add, show m * t + t * -m = 0 by ring, Real.exp_zero]
    calc 1 / (1 - u ^ 2) = 1 + u ^ 2 / (1 - u ^ 2) := by field_simp; ring
      _ ≤ Real.exp (u ^ 2 / (1 - u ^ 2)) := by linarith [Real.add_one_le_exp (u ^ 2 / (1 - u ^ 2))]
      _ ≤ Real.exp (u ^ 2 / (1 - u)) := Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_left (sq_nonneg u) h1u (by nlinarith))
      _ = Real.exp (((2 * b ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - (b : ℝ) * |t|))) := by
          congr 1; dsimp [u]; rw [← hu_sq]; field_simp

/-- **Strict separation from sub-Gaussianity**: for any location `m : ℝ` and positive scale
`b : ℝ≥0` (`0 < b`), the centered Laplace variable `x ↦ x - m` fails `HasSubgaussianMGF` for
every variance proxy `σ : ℝ≥0`. -/
theorem not_hasSubgaussianMGF_sub_laplaceMeasure (m : ℝ) {b : ℝ≥0} (hb : 0 < b) (σ : ℝ≥0) :
    ¬ HasSubgaussianMGF (fun x : ℝ ↦ x - m) σ (TauCeti.Probability.laplaceMeasure m b) := by
  intro hsub
  have hb' : (0 : ℝ) < b := hb
  have hint_id : Integrable (fun x : ℝ ↦ Real.exp ((b : ℝ)⁻¹ * x))
      (TauCeti.Probability.laplaceMeasure m b) := by
    rw [show (fun x : ℝ ↦ Real.exp ((b : ℝ)⁻¹ * x)) =
        fun x : ℝ ↦ Real.exp ((b : ℝ)⁻¹ * m) * Real.exp ((b : ℝ)⁻¹ * (x - m)) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (hsub.integrable_exp_mul (b : ℝ)⁻¹).const_mul _
  exact lt_irrefl _
    ((TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hb' m (b : ℝ)⁻¹).mp hint_id).2

/-- Non-vacuity and strict separation witness on the nontrivial measurable space `ℝ`: there exist a
probability measure `μ` on `ℝ` and a centered random variable `X : ℝ → ℝ` that satisfies
`HasTwoSidedSubGammaMGF X 2 1 μ` yet fails `HasSubgaussianMGF X σ μ` for every `σ : ℝ≥0`. -/
theorem exists_nontrivial_hasTwoSidedSubGammaMGF_and_not_hasSubgaussianMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω) (X : Ω → ℝ),
      IsProbabilityMeasure μ ∧ HasTwoSidedSubGammaMGF X 2 1 μ ∧
        ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF X σ μ :=
  ⟨ℝ, inferInstance, inferInstance, TauCeti.Probability.laplaceMeasure 0 1, fun x ↦ x,
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0,
    by simpa using hasTwoSidedSubGammaMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one,
    fun σ ↦ by simpa using not_hasSubgaussianMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one σ⟩

/-- Non-tautology witness on the nontrivial measurable space `ℝ`: there exist a probability measure
`μ` on `ℝ` and a measurable variable `X : ℝ → ℝ` failing `HasSubGammaMGF X v c μ` for all
parameters `(v, c) : ℝ≥0 × ℝ≥0` (witnessed by a positively shifted point mass `δ₁`). -/
theorem exists_nontrivial_not_hasSubGammaMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω) (X : Ω → ℝ),
      IsProbabilityMeasure μ ∧ Measurable X ∧ ∀ v c : ℝ≥0, ¬ HasSubGammaMGF X v c μ := by
  refine ⟨ℝ, inferInstance, inferInstance, Measure.dirac (1 : ℝ), id, inferInstance, measurable_id,
    fun v c hsg ↦ ?_⟩
  have hle := hsg.integral_nonpos (integrable_dirac (a := (1 : ℝ)) (f := (id : ℝ → ℝ)) (by simp))
  simp only [id_eq, integral_dirac] at hle; linarith

/-- Non-tautology and strict one-sided separation witness on the nontrivial measurable space `ℝ`:
under `δ_{-1}`, `id : ℝ → ℝ` satisfies `HasSubGammaMGF id 0 0` yet fails
`HasTwoSidedSubGammaMGF id v c` for every `(v, c) : ℝ≥0 × ℝ≥0`. -/
theorem exists_nontrivial_hasSubGammaMGF_and_not_hasTwoSidedSubGammaMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω) (X : Ω → ℝ),
      IsProbabilityMeasure μ ∧ Measurable X ∧ HasSubGammaMGF X 0 0 μ ∧
        ∀ v c : ℝ≥0, ¬ HasTwoSidedSubGammaMGF X v c μ := by
  refine ⟨ℝ, inferInstance, inferInstance, Measure.dirac (-1 : ℝ), id, inferInstance,
    measurable_id, ⟨fun t _ _ ↦ integrable_dirac (by simp), fun t ht _ ↦ ?_⟩, fun v c hsg ↦ ?_⟩
  · simp only [mgf, id_eq, integral_dirac, NNReal.coe_zero, zero_mul, zero_div, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hzero := hsg.integral_eq_zero
    simp only [id_eq, integral_dirac] at hzero
    linarith

end CanonicalFamilies

/-! ### 5. Boucheron–Lugosi–Massart sub-gamma tail and quantile bounds -/

section TailBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {v c : ℝ≥0}

private lemma measureReal_ge_le_exp_tilt (h : HasSubGammaMGF X v c μ) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hcr : (c : ℝ) * r < 1) :
    μ.real {ω | t ≤ X ω} ≤ Real.exp (-(r * t - (v : ℝ) * r ^ 2 / (2 * (1 - (c : ℝ) * r)))) := by
  let _ := h.isFiniteMeasure
  refine (measure_ge_le_exp_mul_mgf t hr (h.integrable_exp_mul hr hcr)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.mgf_le hr hcr) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

/-- **Sharp `h₁` Chernoff bound**: if `X` has a right-tail sub-gamma MGF with `v > 0` and `c > 0`,
then `μ.real {ω | t ≤ X ω} ≤ exp (-((v / c ^ 2) * subGammaRate (c * t / v)))` for every `t ≥ 0`. -/
theorem HasSubGammaMGF.measureReal_ge_le_exp_subGammaRate (h : HasSubGammaMGF X v c μ)
    (hv : 0 < v) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ X ω} ≤
      Real.exp (-(((v : ℝ) / (c : ℝ) ^ 2) * subGammaRate ((c : ℝ) * t / (v : ℝ)))) :=
  subGammaOptTilt_legendre_eq hv hc ht ▸ measureReal_ge_le_exp_tilt h t
    (subGammaOptTilt_nonneg hv hc ht) (mul_subGammaOptTilt_lt_one hv hc ht)

/-- **Boundary tail at `(v, c) = (0, 0)` (positive threshold)**: if `HasSubGammaMGF X 0 0 μ` and
`t > 0`, then `μ.real {ω | t ≤ X ω} = 0`. -/
theorem HasSubGammaMGF.measureReal_ge_eq_zero_of_zero_of_pos (h : HasSubGammaMGF X 0 0 μ)
    {t : ℝ} (ht : 0 < t) : μ.real {ω | t ≤ X ω} = 0 := by
  have hbound : ∀ r : ℝ, 0 ≤ r → μ.real {ω | t ≤ X ω} ≤ Real.exp (-(r * t)) := fun r hr ↦ by
    simpa using measureReal_ge_le_exp_tilt h t hr (by simp)
  have htend : Tendsto (fun r : ℝ ↦ Real.exp (-(r * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const ht tendsto_id)
  exact le_antisymm (ge_of_tendsto htend (eventually_atTop.mpr ⟨0, hbound⟩)) measureReal_nonneg

/-- **Boundary tail at `(v, c) = (0, 0)`**: if `HasSubGammaMGF X 0 0 μ`, then `X ≤ 0` `μ`-almost
everywhere, i.e. `μ {ω | 0 < X ω} = 0`. -/
theorem HasSubGammaMGF.measure_gt_zero_eq_zero (h : HasSubGammaMGF X 0 0 μ) :
    μ {ω | 0 < X ω} = 0 := by
  let _ := h.isFiniteMeasure
  have hs : {ω | 0 < X ω} = ⋃ q : {q : ℚ // 0 < q}, {ω | (q.val : ℝ) ≤ X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun hx ↦ let ⟨q, hq0, hqx⟩ := exists_rat_btwn hx; ⟨q, Rat.cast_pos.mp hq0, hqx.le⟩,
      fun ⟨q, hq, hqx⟩ ↦ (Rat.cast_pos.mpr hq).trans_le hqx⟩
  rw [hs, measure_iUnion_null_iff]; rintro ⟨q, hq⟩
  rw [← measureReal_eq_zero_iff, h.measureReal_ge_eq_zero_of_zero_of_pos (Rat.cast_pos.mpr hq)]

/-- **Boundary tail at `v = 0`, `c > 0`**: if `HasSubGammaMGF X 0 c μ` with `c > 0`, then for
every `t : ℝ` (in particular for `t ≥ 0`), `μ.real {ω | t ≤ X ω} ≤ exp (-t / c)`. -/
theorem HasSubGammaMGF.measureReal_ge_le_of_zero_left (h : HasSubGammaMGF X 0 c μ)
    (hc : 0 < c) {t : ℝ} : μ.real {ω | t ≤ X ω} ≤ Real.exp (-t / (c : ℝ)) := by
  have hc' : (0 : ℝ) < c := hc
  have hev : ∀ᶠ r in 𝓝[<] ((c : ℝ)⁻¹), μ.real {ω | t ≤ X ω} ≤ Real.exp (-(r * t)) := by
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.mpr hc')] with r hr
    have hcr : (c : ℝ) * r < 1 := (lt_div_iff₀' hc').mp (by simpa only [one_div] using hr.2)
    simpa using measureReal_ge_le_exp_tilt h t hr.1.le hcr
  have htend : Tendsto (fun r : ℝ ↦ Real.exp (-(r * t))) (𝓝[<] ((c : ℝ)⁻¹))
      (𝓝 (Real.exp (-(((c : ℝ)⁻¹) * t)))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  exact (ge_of_tendsto htend hev).trans_eq (by congr 1; ring)

/-- **Universal rational Bernstein tail bound**: for every right-tail sub-gamma random variable
with parameters `(v, c) : ℝ≥0 × ℝ≥0` and every `t ≥ 0`,
`μ.real {ω | t ≤ X ω} ≤ exp (-t ^ 2 / (2 * (v + c * t)))`. -/
theorem HasSubGammaMGF.measureReal_ge_le (h : HasSubGammaMGF X v c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * ((v : ℝ) + (c : ℝ) * t))) := by
  let _ := h.isFiniteMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (subset_univ _)).trans h.measure_univ_le_one)
  rcases eq_or_ne v 0 with rfl | hv0
  · rcases eq_or_ne c 0 with rfl | hc0
    · rw [h.measureReal_ge_eq_zero_of_zero_of_pos ht_pos]; positivity
    · have hc' : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
      refine (h.measureReal_ge_le_of_zero_left (pos_iff_ne_zero.mpr hc0)).trans
        (Real.exp_le_exp.mpr ?_)
      simp only [NNReal.coe_zero, zero_add]
      rw [show -t ^ 2 / (2 * ((c : ℝ) * t)) = -(t / (2 * (c : ℝ))) by field_simp,
        show -t / (c : ℝ) = -(t / (c : ℝ)) by ring, neg_le_neg_iff,
        div_le_div_iff₀ (by positivity) hc']; nlinarith
  · have hv_pos : 0 < v := pos_iff_ne_zero.mpr hv0
    simpa [neg_div, subGammaRatTilt_legendre_eq c hv_pos ht] using measureReal_ge_le_exp_tilt h t
      (subGammaRatTilt_nonneg v c ht) (mul_subGammaRatTilt_lt_one c hv_pos ht)

/-- **Weak quantile tail bound**: if `X` has a right-tail sub-gamma MGF with `0 < v ∨ 0 < c`,
then for every `s ≥ 0`, `μ.real {ω | √(2 * v * s) + c * s ≤ X ω} ≤ exp (-s)`. -/
theorem HasSubGammaMGF.measureReal_ge_quantile_le (h : HasSubGammaMGF X v c μ)
    (hvc : 0 < v ∨ 0 < c) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s ≤ X ω} ≤ Real.exp (-s) := by
  set t : ℝ := √(2 * (v : ℝ) * s) + (c : ℝ) * s
  have ht : 0 ≤ t := by dsimp [t]; positivity
  rcases eq_or_ne v 0 with rfl | hv0
  · have hc_pos : 0 < c := hvc.resolve_left (lt_irrefl 0)
    have hc' : (0 : ℝ) < c := hc_pos
    refine (h.measureReal_ge_le_of_zero_left hc_pos).trans_eq ?_
    rw [show t = (c : ℝ) * s by simp [t]]; congr 1; field_simp
  · have hv_pos : 0 < v := pos_iff_ne_zero.mpr hv0
    rcases eq_or_ne c 0 with rfl | hc0
    · have hv' : (0 : ℝ) < v := hv_pos
      refine (h.measureReal_ge_le ht).trans_eq ?_
      rw [show t = √(2 * (v : ℝ) * s) by simp [t]]; simp only [NNReal.coe_zero, zero_mul, add_zero]
      congr 1; rw [Real.sq_sqrt (by positivity)]; field_simp
    · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc0
      refine (h.measureReal_ge_le_exp_subGammaRate hv_pos hc_pos ht).trans_eq ?_
      dsimp [t]; rw [mul_subGammaRate_quantile_eq hv_pos hc_pos hs]

/-- **Strict quantile tail bound**: for *all* parameters `(v, c) : ℝ≥0 × ℝ≥0` (including `(0, 0)`)
and every `s ≥ 0`, `μ.real {ω | √(2 * v * s) + c * s < X ω} ≤ exp (-s)`. -/
theorem HasSubGammaMGF.measureReal_gt_quantile_le (h : HasSubGammaMGF X v c μ)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s < X ω} ≤ Real.exp (-s) := by
  let _ := h.isFiniteMeasure
  by_cases hvc : 0 < v ∨ 0 < c
  · have hsub : {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s < X ω} ⊆
        {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s ≤ X ω} :=
      fun _ (hω : √(2 * (v : ℝ) * s) + (c : ℝ) * s < X _) ↦ hω.le
    exact (measureReal_mono hsub).trans (h.measureReal_ge_quantile_le hvc hs)
  · push Not at hvc
    rcases eq_or_ne v 0 with rfl | hv0; swap; · exact absurd (pos_iff_ne_zero.mpr hv0) hvc.1.not_gt
    rcases eq_or_ne c 0 with rfl | hc0; swap; · exact absurd (pos_iff_ne_zero.mpr hc0) hvc.2.not_gt
    simp only [NNReal.coe_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
    rw [measureReal_def, h.measure_gt_zero_eq_zero, ENNReal.toReal_zero]; exact Real.exp_nonneg _

/-- **Two-sided rational Bernstein tail bound**: if `X` has a two-sided sub-gamma MGF with
parameters `(v, c)`, then for every `t ≥ 0`,
`μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t ^ 2 / (2 * (v + c * t)))`. -/
theorem HasTwoSidedSubGammaMGF.measureReal_abs_ge_le (h : HasTwoSidedSubGammaMGF X v c μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * ((v : ℝ) + (c : ℝ) * t))) :=
  (TauCeti.measureReal_le_abs_le_add).trans
    ((add_le_add (h.1.measureReal_ge_le ht) (h.2.measureReal_ge_le ht)).trans_eq (by ring))

/-- **Two-sided strict quantile bound**: if `X` has a two-sided sub-gamma MGF with parameters
`(v, c)`, then for every `s ≥ 0`, `μ.real {ω | √(2 * v * s) + c * s < |X ω|} ≤ 2 * exp (-s)`. -/
theorem HasTwoSidedSubGammaMGF.measureReal_abs_gt_quantile_le
    (h : HasTwoSidedSubGammaMGF X v c μ) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s < |X ω|} ≤ 2 * Real.exp (-s) := by
  set q : ℝ := √(2 * (v : ℝ) * s) + (c : ℝ) * s
  have hsub : {ω | q < |X ω|} ⊆ {ω | q < X ω} ∪ {ω | q < -X ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    exact (lt_abs.mp hω).elim Or.inl Or.inr
  let _ := h.1.isFiniteMeasure
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h.1.measureReal_gt_quantile_le hs) (h.2.measureReal_gt_quantile_le hs)).trans_eq
      (by ring)))

/-- **Two-sided weak quantile bound**: if `X` has a two-sided sub-gamma MGF with parameters
`(v, c)` satisfying `0 < v ∨ 0 < c`, then for every `s ≥ 0`,
`μ.real {ω | √(2 * v * s) + c * s ≤ |X ω|} ≤ 2 * exp (-s)`. -/
theorem HasTwoSidedSubGammaMGF.measureReal_abs_ge_quantile_le
    (h : HasTwoSidedSubGammaMGF X v c μ) (hvc : 0 < v ∨ 0 < c) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | √(2 * (v : ℝ) * s) + (c : ℝ) * s ≤ |X ω|} ≤ 2 * Real.exp (-s) :=
  (TauCeti.measureReal_le_abs_le_add).trans
    ((add_le_add (h.1.measureReal_ge_quantile_le hvc hs)
      (h.2.measureReal_ge_quantile_le hvc hs)).trans_eq (by ring))

end TailBounds

end ProbabilityTheory
