module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedMarcumQ
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Even-Degree Noncentral Chi-Squared Laws, Marcum Q CDFs, and Scaled Gaussian Norm-Squared Laws

This module connects even-degree noncentral chi-squared distributions to the generalized Marcum
Q-function `Real.marcumQ`, derives the pushforward laws and tail probabilities of sums of squares
of scaled independent real and proper complex Gaussian vectors, establishes the modified Bessel
density formula under quadratic scaling, and evaluates the Gamma-weighted expectation of the
scaled even-degree noncentral chi-squared complementary cumulative distribution function in terms
of Humbert's `Φ₁` and Kummer's `₁F₁` hypergeometric functions.

## Main declarations

* `ProbabilityTheory.cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ`,
  `ProbabilityTheory.cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ'`,
  `ProbabilityTheory.cdf_map_const_mul`,
  `ProbabilityTheory.cdf_gammaMeasure_nat_eq_one_sub_marcumQ_zero`: Marcum Q cumulative
  distribution function identities for even-degree noncentral chi-squared and integer-shape Gamma
  measures, together with positive scalar rescaling of cumulative distribution functions.
* `ProbabilityTheory.map_sum_sq_pi_gaussianReal_scaled`,
  `ProbabilityTheory.iIndepFun.hasLaw_sum_sq_gaussianReal_scaled`,
  `ProbabilityTheory.map_sum_sq_pi_gaussianReal_zero_even`,
  `ProbabilityTheory.cdf_hasLaw_sum_sq_gaussianReal_scaled_even`: scaled noncentral chi-squared
  and Gamma pushforward laws and Marcum Q tail evaluations for sums of squares of independent
  equal-variance real Gaussian variables.
* `ProbabilityTheory.map_sum_norm_sq_properComplexGaussianMeasure_isotropic`,
  `ProbabilityTheory.map_sum_norm_sq_properComplexGaussianMeasure_zero`,
  `ProbabilityTheory.hasLaw_sum_norm_sq_properComplexGaussianMeasure`,
  `ProbabilityTheory.measureReal_sum_norm_sq_le_properComplexGaussianMeasure`: scaled noncentral
  chi-squared and Gamma pushforward laws and Marcum Q sublevel probabilities for the squared
  Euclidean norm of isotropic proper complex Gaussian vectors.
* `ProbabilityTheory.noncentralChiSquaredPDFReal_scale_besselI`,
  `ProbabilityTheory.noncentralChiSquaredMeasure_map_const_mul_eq_withDensity`,
  `ProbabilityTheory.noncentralChiSquaredMeasure_map_scale_even_eq_withDensity`: modified Bessel
  density identity under quadratic rescaling and Lebesgue density representations for positively
  scaled noncentral chi-squared laws.
* `ProbabilityTheory.integral_cdf_noncentralChiSquared_mul_gammaPDFReal`,
  `ProbabilityTheory.integral_one_sub_cdf_noncentralChiSquared_mul_gammaPDFReal`: closed-form
  Gamma-weighted expectation of the scaled even-degree noncentral chi-squared survival function
  in terms of Humbert's `Φ₁` and Kummer's `₁F₁` series.

## References

* Ibrahim Al-Nahhal, Ertugrul Basar, Octavia A. Dobre, Salama Ikki, *Optimum Low-Complexity
  Decoder for Spatial Modulation*, arXiv:1905.09401 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Nat NNReal

namespace ProbabilityTheory

/-! ### 1. Marcum Q Cumulative Distribution Functions -/

/-- For positive integer `M` and nonnegative real parameters `a, b`, the cumulative distribution
function at `b ^ 2` of the noncentral chi-squared measure with `2 * M` degrees of freedom and
noncentrality `a ^ 2` equals `1 - Real.marcumQ M a b`. -/
theorem cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ {M : ℕ} (hM : 1 ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cdf (noncentralChiSquaredMeasure (2 * M) ⟨a ^ 2, sq_nonneg a⟩) (b ^ 2) =
      1 - Real.marcumQ M a b := by
  have _ := ha
  have _ := hb
  have hk : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  let l : ℝ≥0 := ⟨a ^ 2, sq_nonneg a⟩
  have hl : (l : ℝ) = a ^ 2 := rfl
  change cdf (noncentralChiSquaredMeasure (2 * (M : ℝ)) l) (b ^ 2) = 1 - Real.marcumQ M a b
  rw [cdf_noncentralChiSquaredMeasure_eq hk l (b ^ 2), Real.one_sub_marcumQ_eq_tsum M a b]
  refine tsum_congr fun n ↦ ?_
  have hdeg : ((2 * (M : ℝ) + 2 * (n : ℝ)) / 2) = ((M + n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hdeg, TauCeti.regularizedGamma_natCast (by omega : M + n ≠ 0) (by positivity : 0 ≤ b ^ 2 / 2),
    hl]
  have hexp : -(a ^ 2) / 2 = -(a ^ 2 / 2) := by ring
  rw [hexp]
  ring

/-- For positive integer `M`, noncentrality parameter `l : ℝ≥0`, and `0 ≤ x`, the cumulative
distribution function at `x` of `noncentralChiSquaredMeasure (2 * M) l` equals
`1 - Real.marcumQ M (Real.sqrt l) (Real.sqrt x)`. -/
theorem cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ' {M : ℕ} (hM : 1 ≤ M)
    (l : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    cdf (noncentralChiSquaredMeasure (2 * M) l) x =
      1 - Real.marcumQ M (Real.sqrt l) (Real.sqrt x) := by
  have hl : (⟨(Real.sqrt (l : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = l :=
    NNReal.eq (Real.sq_sqrt l.coe_nonneg)
  have hxsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have h := cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ hM
    (Real.sqrt_nonneg (l : ℝ)) (Real.sqrt_nonneg x)
  rwa [hl, hxsq] at h

/-- Scaling a real probability measure by a positive constant `c > 0` rescales the argument of its
cumulative distribution function by `c⁻¹`. -/
theorem cdf_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (x : ℝ) :
    cdf (μ.map (c * ·)) x = cdf μ (x / c) := by
  have hpre : (fun y : ℝ ↦ c * y) ⁻¹' Set.Iic x = Set.Iic (x / c) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀' hc]
  rw [Measure.cdf_map μ (c * ·) (by fun_prop), hpre, cdf_eq_real]

/-- For positive integer shape `N`, positive rate `r`, and `0 ≤ x`, the cumulative distribution
function of `gammaMeasure N r` at `x` equals `1 - Real.marcumQ N 0 (Real.sqrt (2 * r * x))`. -/
theorem cdf_gammaMeasure_nat_eq_one_sub_marcumQ_zero {N : ℕ} (hN : 1 ≤ N) {r x : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) :
    cdf (gammaMeasure N r) x = 1 - Real.marcumQ N 0 (Real.sqrt (2 * r * x)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [cdf_gammaMeasure_eq hN_pos hr x, TauCeti.regularizedGamma_natCast (by omega : N ≠ 0)
    (mul_nonneg hr.le hx), Real.marcumQ_zero_left]
  have hsq : (Real.sqrt (2 * r * x)) ^ 2 / 2 = r * x := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hsq]

/-! ### 2. Scaled Sums of Squares of Independent Real Gaussians -/

/-- The sum of squares of independent real Gaussian coordinates with means `m i` and common
positive variance `v` has the noncentral chi-squared law with `Fintype.card ι` degrees of freedom
and noncentrality `(∑ i, m i ^ 2) / v`, scaled by `v`. -/
theorem map_sum_sq_pi_gaussianReal_scaled {ι : Type*} [Fintype ι] (m : ι → ℝ)
    {v : ℝ≥0} (hv : 0 < v) :
    (Measure.pi fun i ↦ gaussianReal (m i) v).map (fun x ↦ ∑ i, x i ^ 2) =
      (noncentralChiSquaredMeasure (Fintype.card ι)
        ⟨(∑ i, m i ^ 2) / v, by positivity⟩).map ((v : ℝ) * ·) := by
  let s : ℝ := Real.sqrt (v : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv
  have hs_sq : s ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  let m₀ : ι → ℝ := fun i ↦ m i / s
  have hfac : ∀ i : ι, gaussianReal (m i) v = (gaussianReal (m₀ i) 1).map (s * ·) := by
    intro i
    rw [gaussianReal_map_const_mul, mul_one]
    congr 1
    · dsimp [m₀]
      exact (mul_div_cancel₀ (m i) hs_pos.ne').symm
    · exact NNReal.eq hs_sq.symm
  have hsf : ∀ i : ι, SigmaFinite ((gaussianReal (m₀ i) 1).map (s * ·)) := fun i ↦ by
    rw [← hfac i]
    infer_instance
  have hpi : (Measure.pi fun i ↦ gaussianReal (m i) v) =
      (Measure.pi fun i ↦ gaussianReal (m₀ i) 1).map (fun z i ↦ s * z i) := by
    simp_rw [hfac]
    exact (Measure.pi_map_pi fun _ ↦ (measurable_const_mul s).aemeasurable).symm
  have hcomp : (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) ∘ (fun (z : ι → ℝ) i ↦ s * z i) =
      ((v : ℝ) * ·) ∘ fun z : ι → ℝ ↦ ∑ i, z i ^ 2 := by
    funext z
    simp only [Function.comp_apply, mul_pow, hs_sq, Finset.mul_sum]
  have hnoncent : (∑ i : ι, ‖m₀ i‖₊ ^ 2) = ⟨(∑ i, m i ^ 2) / v, by positivity⟩ := by
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, m₀, div_pow,
      hs_sq, Finset.sum_div]
    rfl
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sum_sq_pi_gaussianReal_noncentral m₀, hnoncent]

/-- A finite independent family of real Gaussian random variables with means `m i` and common
positive variance `v` has a sum of squares distributed as `v` times the noncentral chi-squared
law with `Fintype.card ι` degrees of freedom and noncentrality `(∑ i, m i ^ 2) / v`. -/
theorem iIndepFun.hasLaw_sum_sq_gaussianReal_scaled {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) v) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω ^ 2)
      ((noncentralChiSquaredMeasure (Fintype.card ι)
        ⟨(∑ i, m i ^ 2) / v, by positivity⟩).map ((v : ℝ) * ·)) P := by
  have hmeas : Measurable (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) := by fun_prop
  exact (HasLaw.mk hmeas.aemeasurable (map_sum_sq_pi_gaussianReal_scaled m hv)).fun_comp
    (hindep.hasLaw_pi hlaw)

/-- For an even number `2 * N` (`1 ≤ N`) of independent centered real Gaussian coordinates of
common positive variance `v`, the sum of squares has the Gamma law with shape `N` and rate
`(2 * v)⁻¹`. -/
theorem map_sum_sq_pi_gaussianReal_zero_even {ι : Type*} [Fintype ι] {N : ℕ}
    (hcard : Fintype.card ι = 2 * N) (hN : 1 ≤ N) {v : ℝ≥0} (hv : 0 < v) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 v).map (fun x ↦ ∑ i, x i ^ 2) =
      gammaMeasure (N : ℝ) ((2 * (v : ℝ))⁻¹) := by
  have hl : (⟨(∑ _ : ι, (0 : ℝ) ^ 2) / (v : ℝ), by positivity⟩ : ℝ≥0) = (0 : ℝ≥0) := by
    apply NNReal.eq
    simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div]
    rfl
  have hdeg : ((2 * N : ℕ) : ℝ) / 2 = (N : ℝ) := by
    push_cast
    ring
  have hrate : (1 / 2 : ℝ) / (v : ℝ) = (2 * (v : ℝ))⁻¹ := by
    field_simp
  rw [map_sum_sq_pi_gaussianReal_scaled (fun _ : ι ↦ (0 : ℝ)) hv, hcard, hl,
    noncentralChiSquaredMeasure_zero_noncentrality,
    chiSquaredMeasure_eq_gammaMeasure (by positivity : (0 : ℝ) < ((2 * N : ℕ) : ℝ)),
    gammaMeasure_map_const_mul (c := (v : ℝ)) hv, hdeg, hrate]

/-- For an even number `2 * M` (`1 ≤ M`) of independent real Gaussian variables with means `m i`
and common positive variance `v`, the sublevel probability `P.real {ω | ∑ i, X i ω ^ 2 ≤ R}` at
`R ≥ 0` is given in terms of the Marcum Q-function of order `M`. -/
theorem cdf_hasLaw_sum_sq_gaussianReal_scaled_even {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {M : ℕ} (hM : 1 ≤ M) (hcard : Fintype.card ι = 2 * M)
    {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) v) P)
    {R : ℝ} (hR : 0 ≤ R) :
    P.real {ω | ∑ i, X i ω ^ 2 ≤ R} =
      1 - Real.marcumQ M (Real.sqrt (∑ i, m i ^ 2) / Real.sqrt v)
        (Real.sqrt R / Real.sqrt v) := by
  have hS := hindep.hasLaw_sum_sq_gaussianReal_scaled hv hlaw
  have hpre : {ω | ∑ i, X i ω ^ 2 ≤ R} = (fun ω ↦ ∑ i, X i ω ^ 2) ⁻¹' Set.Iic R := rfl
  let l : ℝ≥0 := ⟨(∑ i, m i ^ 2) / v, by positivity⟩
  have _ : IsProbabilityMeasure (noncentralChiSquaredMeasure ((2 * M : ℕ) : ℝ) l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by positivity) l
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hS.aemeasurable measurableSet_Iic,
    hS.map_eq, hcard]
  change ((noncentralChiSquaredMeasure ((2 * M : ℕ) : ℝ) l).map ((v : ℝ) * ·)).real
    (Set.Iic R) = _
  rw [← cdf_eq_real]
  refine (cdf_map_const_mul (noncentralChiSquaredMeasure ((2 * M : ℕ) : ℝ) l) hv R).trans ?_
  have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast]
  refine (cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ' hM l
    (div_nonneg hR v.coe_nonneg)).trans ?_
  have hl_coe : (l : ℝ) = (∑ i, m i ^ 2) / v := rfl
  rw [hl_coe, Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ sq_nonneg (m i)), Real.sqrt_div hR]

/-! ### 3. Scaled Proper Complex Gaussian Norm-Squared Laws -/

private lemma complexGaussianRealCovariance_smul_one {ι : Type*} [DecidableEq ι] (σ : ℝ) :
    complexGaussianRealCovariance ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  ext k l
  rcases k with i | i <;> rcases l with j | j
  · simp only [complexGaussianRealCovariance_inl_inl, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Sum.inl.injEq]
    split_ifs with hij <;> simp [sq]
  · simp only [complexGaussianRealCovariance_inl_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
    split_ifs with hij <;> simp [sq]
  · simp only [complexGaussianRealCovariance_inr_inl, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
    split_ifs with hij <;> simp [sq]
  · simp only [complexGaussianRealCovariance_inr_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Sum.inr.injEq]
    split_ifs with hij <;> simp [sq]

private lemma norm_sq_complexToRealEuclidean_symm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    ∑ i : ι, ‖(TauCeti.complexToRealEuclidean ι).symm x i‖ ^ 2 =
      ∑ k : ι ⊕ ι, x k ^ 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply,
    TauCeti.complexToRealEuclidean_symm_apply_re,
    TauCeti.complexToRealEuclidean_symm_apply_im]
  ring

private lemma sum_sq_complexToRealEuclidean {ι : Type*} [Fintype ι] (μ : ι → ℂ) :
    ∑ k : ι ⊕ ι, (TauCeti.complexToRealEuclidean ι μ k) ^ 2 = ∑ i : ι, ‖μ i‖ ^ 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The squared Euclidean norm of a proper complex Gaussian vector with mean `μ` and isotropic
covariance `σ ^ 2 • I` (`σ > 0`) is distributed as `σ ^ 2 / 2` times the noncentral chi-squared
law with `2 * Fintype.card ι` degrees of freedom and noncentrality
`2 * (∑ i, ‖μ i‖ ^ 2) / σ ^ 2`. -/
theorem map_sum_norm_sq_properComplexGaussianMeasure_isotropic {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (properComplexGaussianMeasure μ ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))).map
        (fun z ↦ ∑ i, ‖z i‖ ^ 2) =
      (noncentralChiSquaredMeasure (2 * Fintype.card ι)
        ⟨2 * (∑ i, ‖μ i‖ ^ 2) / σ ^ 2, by positivity⟩).map ((σ ^ 2 / 2) * ·) := by
  let m₀ : EuclideanSpace ℝ (ι ⊕ ι) := TauCeti.complexToRealEuclidean ι μ
  let c : ℝ := σ / Real.sqrt 2
  have hc_sq : c ^ 2 = σ ^ 2 / 2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let v : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
  have hv : 0 < v := by
    change 0 < σ ^ 2 / 2
    positivity
  have hv_coe : (v : ℝ) = σ ^ 2 / 2 := rfl
  have hmv : multivariateGaussian m₀ ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
        ((fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ m₀ + c • x) ∘ WithLp.toLp 2) := by
    have hsmul := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      (Matrix.PosSemidef.one (R := ℝ) (n := ι ⊕ ι)) m₀ c
    simp only [smul_zero, add_zero, hc_sq] at hsmul
    rw [← hsmul, multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (ι ⊕ ι)),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have haff_pi : (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
      (fun (y : ι ⊕ ι → ℝ) k ↦ m₀ k + c * y k) =
      Measure.pi fun k : ι ⊕ ι ↦ gaussianReal (m₀ k) v := by
    have hfac : ∀ k : ι ⊕ ι, (gaussianReal (0 : ℝ) 1).map (fun t : ℝ ↦ m₀ k + c * t) =
        gaussianReal (m₀ k) v := by
      intro k
      rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
      congr 1
      exact NNReal.eq hc_sq
    rw [Measure.pi_map_pi (f := fun k t ↦ m₀ k + c * t) fun _ ↦ by fun_prop]
    simp_rw [hfac]
  have hcomp_pi : ((fun z : ι → ℂ ↦ ∑ i, ‖z i‖ ^ 2) ∘
      (TauCeti.complexToRealEuclidean ι).symm) ∘
      ((fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ m₀ + c • x) ∘ WithLp.toLp 2) =
      (fun w : ι ⊕ ι → ℝ ↦ ∑ k, w k ^ 2) ∘ (fun (y : ι ⊕ ι → ℝ) k ↦ m₀ k + c * y k) := by
    funext y
    simp only [Function.comp_apply, norm_sq_complexToRealEuclidean_symm, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  rw [properComplexGaussianMeasure_def, complexGaussianRealCovariance_smul_one, hmv,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), hcomp_pi,
    ← Measure.map_map (by fun_prop) (by fun_prop), haff_pi,
    map_sum_sq_pi_gaussianReal_scaled (fun k ↦ m₀ k) hv]
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) = 2 * (Fintype.card ι : ℝ) := by
    simp only [Fintype.card_sum, Nat.cast_add]
    ring
  have hnc : (⟨(∑ k : ι ⊕ ι, m₀ k ^ 2) / (v : ℝ), by positivity⟩ : ℝ≥0) =
      ⟨2 * (∑ i, ‖μ i‖ ^ 2) / σ ^ 2, by positivity⟩ := by
    apply NNReal.eq
    simp only [m₀, sum_sq_complexToRealEuclidean, hv_coe]
    field_simp
  rw [hcard, hnc, hv_coe]

/-- For a nonempty finite index type `ι` and `σ > 0`, the squared Euclidean norm of a centered
proper complex Gaussian vector with isotropic covariance `σ ^ 2 • I` has the Gamma distribution
with shape `Fintype.card ι` and rate `(σ ^ 2)⁻¹`. -/
theorem map_sum_norm_sq_properComplexGaussianMeasure_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {σ : ℝ} (hσ : 0 < σ) :
    (properComplexGaussianMeasure (0 : ι → ℂ) ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))).map
        (fun z ↦ ∑ i, ‖z i‖ ^ 2) =
      gammaMeasure (Fintype.card ι : ℝ) (σ ^ 2)⁻¹ := by
  have hnc : (⟨2 * (∑ i : ι, ‖(0 : ι → ℂ) i‖ ^ 2) / σ ^ 2, by positivity⟩ : ℝ≥0) =
      (0 : ℝ≥0) := by
    apply NNReal.eq
    simp only [NNReal.coe_zero, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_div]
    rfl
  have hpos : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hdeg : (2 * (Fintype.card ι : ℝ)) / 2 = (Fintype.card ι : ℝ) := by ring
  have hrate : (1 / 2 : ℝ) / (σ ^ 2 / 2) = (σ ^ 2)⁻¹ := by field_simp
  rw [map_sum_norm_sq_properComplexGaussianMeasure_isotropic (0 : ι → ℂ) hσ, hnc,
    noncentralChiSquaredMeasure_zero_noncentrality, chiSquaredMeasure_eq_gammaMeasure hpos,
    gammaMeasure_map_const_mul (c := σ ^ 2 / 2) (by positivity), hdeg, hrate]

/-- A random vector `Z` with proper complex Gaussian law of mean `μ` and isotropic covariance
`σ ^ 2 • I` (`σ > 0`) has squared Euclidean norm distributed as `σ ^ 2 / 2` times the noncentral
chi-squared law with `2 * Fintype.card ι` degrees of freedom and noncentrality
`2 * (∑ i, ‖μ i‖ ^ 2) / σ ^ 2`. -/
theorem hasLaw_sum_norm_sq_properComplexGaussianMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {Z : Ω → ι → ℂ} {μ : ι → ℂ} {σ : ℝ}
    (hσ : 0 < σ)
    (hZ : HasLaw Z
      (properComplexGaussianMeasure μ ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) P) :
    HasLaw (fun ω ↦ ∑ i, ‖Z ω i‖ ^ 2)
      ((noncentralChiSquaredMeasure (2 * Fintype.card ι)
        ⟨2 * (∑ i, ‖μ i‖ ^ 2) / σ ^ 2, by positivity⟩).map ((σ ^ 2 / 2) * ·)) P := by
  have hmeas : Measurable (fun z : ι → ℂ ↦ ∑ i, ‖z i‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦
      (continuous_norm.comp (continuous_apply i)).measurable.pow_const 2
  exact (HasLaw.mk hmeas.aemeasurable
    (map_sum_norm_sq_properComplexGaussianMeasure_isotropic μ hσ)).fun_comp hZ

/-- For a nonempty finite index type `ι`, `σ > 0`, and `R ≥ 0`, the sublevel probability
`{z | ∑ i, ‖z i‖ ^ 2 ≤ R}` under the proper complex Gaussian law with mean `μ` and isotropic
covariance `σ ^ 2 • I` equals `1 - Real.marcumQ (Fintype.card ι) (√(∑ i, ‖μ i‖ ^ 2) / (σ / √2))
(√R / (σ / √2))`. -/
theorem measureReal_sum_norm_sq_le_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (μ : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) {R : ℝ} (hR : 0 ≤ R) :
    (properComplexGaussianMeasure μ ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))).real
        {z | ∑ i, ‖z i‖ ^ 2 ≤ R} =
      1 - Real.marcumQ (Fintype.card ι)
        (Real.sqrt (∑ i, ‖μ i‖ ^ 2) / (σ / Real.sqrt 2))
        (Real.sqrt R / (σ / Real.sqrt 2)) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpre : {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 ≤ R} = (fun z ↦ ∑ i, ‖z i‖ ^ 2) ⁻¹' Set.Iic R := rfl
  let l : ℝ≥0 := ⟨2 * (∑ i, ‖μ i‖ ^ 2) / σ ^ 2, by positivity⟩
  have hl_coe : (l : ℝ) = 2 * (∑ i, ‖μ i‖ ^ 2) / σ ^ 2 := rfl
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure (2 * Fintype.card ι) l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by positivity) l
  have hmeas : Measurable (fun z : ι → ℂ ↦ ∑ i, ‖z i‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦
      (continuous_norm.comp (continuous_apply i)).measurable.pow_const 2
  rw [hpre, ← map_measureReal_apply hmeas measurableSet_Iic, ← cdf_eq_real,
    map_sum_norm_sq_properComplexGaussianMeasure_isotropic μ hσ,
    cdf_map_const_mul _ (by positivity : 0 < σ ^ 2 / 2) R,
    cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ' hcard l (by positivity)]
  have hsqrt_scale : Real.sqrt (σ ^ 2 / 2) = σ / Real.sqrt 2 := by
    rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have ha : Real.sqrt (l : ℝ) = Real.sqrt (∑ i, ‖μ i‖ ^ 2) / (σ / Real.sqrt 2) := by
    have heq : (l : ℝ) = (∑ i, ‖μ i‖ ^ 2) / (σ ^ 2 / 2) := by
      rw [hl_coe]
      field_simp
    rw [heq, Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), hsqrt_scale]
  have hb : Real.sqrt (R / (σ ^ 2 / 2)) = Real.sqrt R / (σ / Real.sqrt 2) := by
    rw [Real.sqrt_div hR, hsqrt_scale]
  rw [ha, hb]

/-! ### 4. Scaled Noncentral Chi-Squared Bessel Density -/

/-- Under the scale factor `σ ^ 2 / 2`, the even-degree noncentral chi-squared density
`noncentralChiSquaredPDFReal (2 * M)` with noncentrality `l = 2 * γ ^ 2 / σ ^ 2` satisfies the
modified Bessel formula `(1 / σ ^ 2) * (d / γ ^ 2) ^ ((M - 1) / 2) * exp (-((γ ^ 2 + d) / σ ^ 2))
* I_{M - 1}(√(d * γ ^ 2) / (σ ^ 2 / 2))` for `1 ≤ M` and `σ, γ, d > 0`. -/
theorem noncentralChiSquaredPDFReal_scale_besselI {M : ℕ} (hM : 1 ≤ M)
    {σ γ d : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hd : 0 < d) :
    let l : ℝ≥0 := ⟨2 * γ ^ 2 / σ ^ 2, by positivity⟩
    (2 / σ ^ 2) * noncentralChiSquaredPDFReal (2 * M) l (2 * d / σ ^ 2) =
      (1 / σ ^ 2) * (d / γ ^ 2) ^ (((M : ℝ) - 1) / 2) *
        Real.exp (-((γ ^ 2 + d) / σ ^ 2)) *
        Real.besselI ((M : ℝ) - 1) (Real.sqrt (d * γ ^ 2) / (σ ^ 2 / 2)) := by
  dsimp only
  let l : ℝ≥0 := ⟨2 * γ ^ 2 / σ ^ 2, by positivity⟩
  have hl_coe : (l : ℝ) = 2 * γ ^ 2 / σ ^ 2 := rfl
  have hl_pos : 0 < l := by
    change 0 < 2 * γ ^ 2 / σ ^ 2
    positivity
  have hx_pos : 0 < 2 * d / σ ^ 2 := by positivity
  rw [noncentralChiSquaredPDFReal_eq_besselI (by positivity) hl_pos hx_pos]
  have hexp : -(2 * d / σ ^ 2 + (l : ℝ)) / 2 = -((γ ^ 2 + d) / σ ^ 2) := by
    rw [hl_coe]
    field_simp
    ring
  have hratio : (2 * d / σ ^ 2) / (l : ℝ) = d / γ ^ 2 := by
    rw [hl_coe]
    field_simp
  have hpow_exp : (2 * (M : ℝ)) / 4 - 1 / 2 = ((M : ℝ) - 1) / 2 := by ring
  have hord : (2 * (M : ℝ)) / 2 - 1 = (M : ℝ) - 1 := by ring
  have hbessel_arg : Real.sqrt ((l : ℝ) * (2 * d / σ ^ 2)) =
      Real.sqrt (d * γ ^ 2) / (σ ^ 2 / 2) := by
    have hprod : (l : ℝ) * (2 * d / σ ^ 2) = (d * γ ^ 2) / (σ ^ 2 / 2) ^ 2 := by
      rw [hl_coe]
      field_simp
    rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [hexp, hratio, hpow_exp, hord, hbessel_arg]
  ring

/-- Pushing forward a positive-degree noncentral chi-squared measure by a positive scalar `c > 0`
yields the Lebesgue density
`d ↦ ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * d))`. -/
theorem noncentralChiSquaredMeasure_map_const_mul_eq_withDensity {k : ℝ} (hk : 0 < k)
    (l : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    (noncentralChiSquaredMeasure k l).map (c * ·) =
      volume.withDensity fun d : ℝ ↦
        ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * d)) := by
  have hT : Measurable fun x : ℝ ↦ c * x := measurable_const_mul c
  have hmeas_rhs : Measurable fun d : ℝ ↦
      ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * d)) :=
    ((measurable_const.mul ((measurable_noncentralChiSquaredPDFReal k l).comp
      (measurable_const_mul c⁻¹)))).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hT hs, noncentralChiSquaredMeasure_eq_withDensity hk l,
    withDensity_apply _ (hT hs), withDensity_apply _ hs]
  have hpt : ∀ x : ℝ, noncentralChiSquaredPDF k l x =
      ENNReal.ofReal c *
        ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * (c * x))) := by
    intro x
    rw [noncentralChiSquaredPDF_eq_ofReal, ← ENNReal.ofReal_mul hc.le,
      inv_mul_cancel_left₀ hc.ne', ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  calc
    ∫⁻ x in (c * ·) ⁻¹' s, noncentralChiSquaredPDF k l x
        = ∫⁻ x in (c * ·) ⁻¹' s,
            ENNReal.ofReal c *
              ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * (c * x))) := by
          simp_rw [hpt]
    _ = ENNReal.ofReal c *
          ∫⁻ x in (c * ·) ⁻¹' s,
            ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * (c * x))) :=
          lintegral_const_mul _ (hmeas_rhs.comp hT)
    _ = ENNReal.ofReal c *
          ∫⁻ d in s, ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * d))
            ∂(volume.map (c * ·)) := by
          rw [setLIntegral_map hs hmeas_rhs hT]
    _ = ∫⁻ d in s, ENNReal.ofReal (c⁻¹ * noncentralChiSquaredPDFReal k l (c⁻¹ * d)) := by
          rw [Real.map_volume_mul_left hc.ne', setLIntegral_smul_measure, smul_eq_mul,
            ← mul_assoc, ← ENNReal.ofReal_mul hc.le, abs_of_pos (inv_pos.mpr hc),
            mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- For positive integer `M` and `σ, γ > 0`, scaling `noncentralChiSquaredMeasure (2 * M)
⟨2 * γ ^ 2 / σ ^ 2, _⟩` by `σ ^ 2 / 2` yields the Lebesgue density given on `(0, ∞)` by the
modified Bessel expression of `noncentralChiSquaredPDFReal_scale_besselI`. -/
theorem noncentralChiSquaredMeasure_map_scale_even_eq_withDensity {M : ℕ} (hM : 1 ≤ M)
    {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    let l : ℝ≥0 := ⟨2 * γ ^ 2 / σ ^ 2, by positivity⟩
    (noncentralChiSquaredMeasure (2 * M) l).map ((σ ^ 2 / 2) * ·) =
      volume.withDensity fun d : ℝ ↦
        ENNReal.ofReal (if 0 < d then
          (1 / σ ^ 2) * (d / γ ^ 2) ^ (((M : ℝ) - 1) / 2) *
            Real.exp (-((γ ^ 2 + d) / σ ^ 2)) *
            Real.besselI ((M : ℝ) - 1) (Real.sqrt (d * γ ^ 2) / (σ ^ 2 / 2))
        else 0) := by
  dsimp only
  let l : ℝ≥0 := ⟨2 * γ ^ 2 / σ ^ 2, by positivity⟩
  rw [noncentralChiSquaredMeasure_map_const_mul_eq_withDensity (by positivity) l
    (by positivity : 0 < σ ^ 2 / 2)]
  congr 1
  funext d
  congr 1
  have hinv : (σ ^ 2 / 2)⁻¹ = 2 / σ ^ 2 := by field_simp
  rw [hinv]
  split_ifs with hd
  · have hmul : (2 / σ ^ 2) * d = 2 * d / σ ^ 2 := by ring
    rw [hmul]
    exact noncentralChiSquaredPDFReal_scale_besselI hM hσ hγ hd
  · have hd_le : d ≤ 0 := not_lt.mp hd
    rw [noncentralChiSquaredPDFReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd_le), mul_zero]

/-! ### 5. Expected Noncentral-vs-Gamma CDF Integral -/

/-- Closed-form evaluation of the Gamma-weighted integral of
`1 - Q_M(γ / (σ₁ / √2), √r / (σ₁ / √2))` against the integer-shape Gamma density
`gammaPDFReal N (σ₂ ^ 2)⁻¹`, expressed in terms of Humbert's `Φ₁` and Kummer's `₁F₁` series with
`lam = γ ^ 2 / σ₁ ^ 2`, `x = σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)`, and
`y = γ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2))`. -/
theorem integral_cdf_noncentralChiSquared_mul_gammaPDFReal {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {γ σ₁ σ₂ : ℝ} (hγ : 0 ≤ γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let lam := γ ^ 2 / σ₁ ^ 2
    let x := σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
    let y := γ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2))
    ∫ r in Set.Ioi (0 : ℝ),
        (1 - Real.marcumQ M (γ / (σ₁ / Real.sqrt 2)) (Real.sqrt r / (σ₁ / Real.sqrt 2))) *
          gammaPDFReal N (σ₂ ^ 2)⁻¹ r =
      (σ₁ ^ (2 * N) / (σ₁ ^ 2 + σ₂ ^ 2) ^ N) * Real.exp (-lam) *
        (Real.humbertPhi1 N 1 1 x y -
          ∑ k ∈ Finset.range M, ((ascPochhammer ℝ k).eval (N : ℝ) / (k.factorial : ℝ)) *
            x ^ k * Real.kummer1F1 (N + k) (k + 1) y) := by
  dsimp only
  let α : ℝ := γ / (σ₁ / Real.sqrt 2)
  let β : ℝ := (σ₁ / Real.sqrt 2)⁻¹
  let θ : ℝ := σ₂ ^ 2
  have hα : 0 ≤ α := by positivity
  have hβ : 0 < β := by positivity
  have hθ : 0 < θ := by positivity
  have h := Real.integral_one_sub_marcumQ_mul_gammaPDFReal hM hN hα hβ hθ
  dsimp only at h
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlam : α ^ 2 / 2 = γ ^ 2 / σ₁ ^ 2 := by
    dsimp [α]
    rw [div_pow, div_pow, hsqrt2_sq]
    field_simp
  have hβ_sq : β ^ 2 = 2 / σ₁ ^ 2 := by
    dsimp [β]
    rw [inv_pow, div_pow, hsqrt2_sq]
    field_simp
  have hx : β ^ 2 * θ / (2 + β ^ 2 * θ) = σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
    rw [hβ_sq]
    dsimp [θ]
    field_simp
  have hy : (γ ^ 2 / σ₁ ^ 2) * (σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)) =
      γ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2)) := by
    field_simp
  have h1mx : (1 - σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)) ^ N =
      σ₁ ^ (2 * N) / (σ₁ ^ 2 + σ₂ ^ 2) ^ N := by
    have hsub : 1 - σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) = σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
      field_simp
      ring
    rw [hsub, div_pow, ← pow_mul]
  have harg : ∀ r : ℝ, β * Real.sqrt r = Real.sqrt r / (σ₁ / Real.sqrt 2) := fun r ↦ by
    dsimp [β]
    ring
  simp_rw [harg] at h
  rw [h, hlam, hx, hy, h1mx]

/-- Corollary expressing the Gamma-weighted integral of the survival function of the scaled
even-degree noncentral chi-squared measure `(noncentralChiSquaredMeasure (2 * M)
⟨2 * γ ^ 2 / σ₁ ^ 2, _⟩).map ((σ₁ ^ 2 / 2) * ·)` in closed form via `Real.humbertPhi1` and
`Real.kummer1F1`. -/
theorem integral_one_sub_cdf_noncentralChiSquared_mul_gammaPDFReal {M N : ℕ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) {γ σ₁ σ₂ : ℝ} (hγ : 0 ≤ γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let l : ℝ≥0 := ⟨2 * γ ^ 2 / σ₁ ^ 2, by positivity⟩
    let lam := γ ^ 2 / σ₁ ^ 2
    let x := σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
    let y := γ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2))
    ∫ r in Set.Ioi (0 : ℝ),
        (1 - cdf ((noncentralChiSquaredMeasure (2 * M) l).map ((σ₁ ^ 2 / 2) * ·)) r) *
          gammaPDFReal N (σ₂ ^ 2)⁻¹ r =
      1 - (σ₁ ^ (2 * N) / (σ₁ ^ 2 + σ₂ ^ 2) ^ N) * Real.exp (-lam) *
        (Real.humbertPhi1 N 1 1 x y -
          ∑ k ∈ Finset.range M, ((ascPochhammer ℝ k).eval (N : ℝ) / (k.factorial : ℝ)) *
            x ^ k * Real.kummer1F1 (N + k) (k + 1) y) := by
  dsimp only
  let l : ℝ≥0 := ⟨2 * γ ^ 2 / σ₁ ^ 2, by positivity⟩
  have hl_coe : (l : ℝ) = 2 * γ ^ 2 / σ₁ ^ 2 := rfl
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure (2 * M) l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by positivity) l
  have hcongr : Set.EqOn
      (fun r ↦ (1 - cdf ((noncentralChiSquaredMeasure (2 * M) l).map ((σ₁ ^ 2 / 2) * ·)) r) *
        gammaPDFReal N (σ₂ ^ 2)⁻¹ r)
      (fun r ↦
        Real.marcumQ M (γ / (σ₁ / Real.sqrt 2)) (Real.sqrt r / (σ₁ / Real.sqrt 2)) *
          gammaPDFReal N (σ₂ ^ 2)⁻¹ r)
      (Set.Ioi 0) := by
    intro r hr
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    dsimp only
    rw [cdf_map_const_mul _ (by positivity : 0 < σ₁ ^ 2 / 2) r,
      cdf_noncentralChiSquaredMeasure_even_eq_one_sub_marcumQ' hM l
        (div_nonneg hr_pos.le (by positivity))]
    have hsqrt_scale : Real.sqrt (σ₁ ^ 2 / 2) = σ₁ / Real.sqrt 2 := by
      rw [Real.sqrt_div (sq_nonneg σ₁), Real.sqrt_sq hσ₁.le]
    have ha : Real.sqrt (l : ℝ) = γ / (σ₁ / Real.sqrt 2) := by
      have heq : (l : ℝ) = γ ^ 2 / (σ₁ ^ 2 / 2) := by
        rw [hl_coe]
        field_simp
      rw [heq, Real.sqrt_div (sq_nonneg γ), Real.sqrt_sq hγ, hsqrt_scale]
    have hb : Real.sqrt (r / (σ₁ ^ 2 / 2)) = Real.sqrt r / (σ₁ / Real.sqrt 2) := by
      rw [Real.sqrt_div hr_pos.le, hsqrt_scale]
    rw [ha, hb, sub_sub_cancel]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  let α : ℝ := γ / (σ₁ / Real.sqrt 2)
  let β : ℝ := (σ₁ / Real.sqrt 2)⁻¹
  let θ : ℝ := σ₂ ^ 2
  have h := Real.integral_marcumQ_mul_gammaPDFReal hM hN
    (by positivity : 0 ≤ α) (by positivity : 0 < β) (by positivity : 0 < θ)
  dsimp only at h
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlam : α ^ 2 / 2 = γ ^ 2 / σ₁ ^ 2 := by
    dsimp [α]
    rw [div_pow, div_pow, hsqrt2_sq]
    field_simp
  have hβ_sq : β ^ 2 = 2 / σ₁ ^ 2 := by
    dsimp [β]
    rw [inv_pow, div_pow, hsqrt2_sq]
    field_simp
  have hx : β ^ 2 * θ / (2 + β ^ 2 * θ) = σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
    rw [hβ_sq]
    dsimp [θ]
    field_simp
  have hy : (γ ^ 2 / σ₁ ^ 2) * (σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)) =
      γ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2)) := by
    field_simp
  have h1mx : (1 - σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)) ^ N =
      σ₁ ^ (2 * N) / (σ₁ ^ 2 + σ₂ ^ 2) ^ N := by
    have hsub : 1 - σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) = σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
      field_simp
      ring
    rw [hsub, div_pow, ← pow_mul]
  have harg : ∀ r : ℝ, β * Real.sqrt r = Real.sqrt r / (σ₁ / Real.sqrt 2) := fun r ↦ by
    dsimp [β]
    ring
  simp_rw [harg] at h
  rw [h, hlam, hx, hy, h1mx]

end ProbabilityTheory

end
