module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Fourth-Moment Isserlis–Wick Identities and Quadratic Form Covariances for Proper Complex Gaussians

Four-point Isserlis–Wick identity for centered real Gaussian continuous linear functionals,
four-point Wick product formulas (mixed conjugated and non-conjugated) for centered proper complex
Gaussian vectors `properComplexGaussianMeasure 0 C`, expectations and covariances of complex
quadratic forms `star z ⬝ᵥ A *ᵥ z` and `(star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ B *ᵥ z)`, fourth
moments `‖star z ⬝ᵥ A *ᵥ z‖ ^ 2` for general and Hermitian matrices `A`, and a concrete
two-dimensional non-diagonal witness.

## Main declarations

* `ProbabilityTheory.IsGaussian.integral_mul_four_dual`: four-point Isserlis–Wick identity for
  centered continuous linear functionals under a real Gaussian measure.
* `ProbabilityTheory.integrable_conj_mul_conj_mul_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_conj_mul_conj_mul_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_mul_mul_mul_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_conj_mul_mul_mul_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_conj_mul_conj_mul_conj_properComplexGaussianMeasure`:
  integrability and four-point Wick identities for coordinate products under
  `properComplexGaussianMeasure 0 C`.
* `ProbabilityTheory.integrable_quadForm_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_quadForm_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_quadForm_mul_quadForm_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_quadForm_mul_quadForm_properComplexGaussianMeasure`:
  integrability, expectation `(C * A).trace`, and product expectation
  `(C * A * C * B).trace + (C * A).trace * (C * B).trace` of complex quadratic forms.
* `ProbabilityTheory.integral_normSq_quadForm_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_normSq_quadForm_isHermitian_properComplexGaussianMeasure`:
  fourth-moment expectations `‖star z ⬝ᵥ A *ᵥ z‖ ^ 2` for general and Hermitian `A`.
* `ProbabilityTheory.exists_fin_two_complexGaussianQuartic_witness`:
  concrete non-diagonal `Fin 2` witness verifying `C.PosSemidef`, `A.IsHermitian`, and the
  quartic trace identity.

## References

* E. Björnson, M. Matthaiou, and M. Debbah, *Massive MIMO with Non-Ideal Arbitrary Arrays:
  Hardware Scaling Laws and Circuit-Aware Design*, IEEE Trans. Wireless Commun. 14 (2015),
  4353–4368, Lemma 2.
* L. Isserlis, *On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables*, Biometrika 12 (1918), 134–139.
* Thien Duc Hua, Mohammadali Mohammadi, Hien Quoc Ngo, Michail Matthaiou, *Cell-Free Massive
  MIMO SWIPT with Beyond Diagonal Reconfigurable Intelligent Surfaces*, arXiv:2402.00646 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Four-Point Isserlis–Wick Theorem for Real Gaussian Functionals -/

section RealGaussianWick

private def boolSign : Bool → ℝ
  | false => -1
  | true => 1

private lemma integrable_mul_four_of_memLp_four {Ω 𝕜 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedField 𝕜] {f₀ f₁ f₂ f₃ : Ω → 𝕜}
    (h₀ : MemLp f₀ 4 μ) (h₁ : MemLp f₁ 4 μ) (h₂ : MemLp f₂ 4 μ) (h₃ : MemLp f₃ 4 μ) :
    Integrable (fun x ↦ f₀ x * f₁ x * f₂ x * f₃ x) μ := by
  have h44 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h01 : MemLp (fun x ↦ f₀ x * f₁ x) 2 μ := h₀.mul h₁ (hpqr := ⟨h44⟩)
  have h23 : MemLp (fun x ↦ f₂ x * f₃ x) 2 μ := h₂.mul h₃ (hpqr := ⟨h44⟩)
  have h22 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two, inv_one]
  have h0123 : MemLp (fun x ↦ (f₀ x * f₁ x) * (f₂ x * f₃ x)) 1 μ :=
    h01.mul h23 (hpqr := ⟨h22⟩)
  simpa only [Pi.mul_def, mul_assoc] using memLp_one_iff_integrable.mp h0123

private lemma integral_pow_four_dual_of_mean_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (L : StrongDual ℝ E) (hL : μ[L] = 0) :
    ∫ x, L x ^ 4 ∂μ = 3 * cov[L, L; μ] ^ 2 := by
  have hLaw : HasGaussianLaw L μ :=
    IsGaussian.hasGaussianLaw L.continuous.measurable.aemeasurable
  have hmap : μ.map L = gaussianReal 0 Var[L; μ].toNNReal := by
    simpa [hL] using hLaw.map_eq_gaussianReal
  calc
    ∫ x, L x ^ 4 ∂μ
      = ∫ y : ℝ, y ^ 4 ∂(μ.map L) :=
        (integral_map L.continuous.measurable.aemeasurable
          (by fun_prop : Continuous fun y : ℝ ↦ y ^ 4).aestronglyMeasurable).symm
    _ = ∫ y : ℝ, (y - 0) ^ 4 ∂gaussianReal 0 Var[L; μ].toNNReal := by
        simp [hmap]
    _ = 3 * (Var[L; μ].toNNReal : ℝ) ^ 2 :=
        TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 Var[L; μ].toNNReal
    _ = 3 * Var[L; μ] ^ 2 := by
        rw [Real.coe_toNNReal _ (variance_nonneg L μ)]
    _ = 3 * cov[L, L; μ] ^ 2 := by
        rw [covariance_self L.continuous.measurable.aemeasurable]

private lemma covariance_linComb_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (L₀ L₁ L₂ L₃ : StrongDual ℝ E) (s₁ s₂ s₃ : ℝ) :
    cov[⇑(L₀ + s₁ • L₁ + s₂ • L₂ + s₃ • L₃), ⇑(L₀ + s₁ • L₁ + s₂ • L₂ + s₃ • L₃); μ] =
      cov[L₀, L₀; μ] + s₁ ^ 2 * cov[L₁, L₁; μ] + s₂ ^ 2 * cov[L₂, L₂; μ] +
        s₃ ^ 2 * cov[L₃, L₃; μ] + 2 * s₁ * cov[L₀, L₁; μ] + 2 * s₂ * cov[L₀, L₂; μ] +
        2 * s₃ * cov[L₀, L₃; μ] + 2 * s₁ * s₂ * cov[L₁, L₂; μ] +
        2 * s₁ * s₃ * cov[L₁, L₃; μ] + 2 * s₂ * s₃ * cov[L₂, L₃; μ] := by
  have hm (T : StrongDual ℝ E) : MemLp T 2 μ := IsGaussian.memLp_dual μ T 2 (by simp)
  have h01 : MemLp (⇑L₀ + s₁ • ⇑L₁) 2 μ := (hm L₀).add ((hm L₁).const_smul s₁)
  have h012 : MemLp (⇑L₀ + s₁ • ⇑L₁ + s₂ • ⇑L₂) 2 μ := h01.add ((hm L₂).const_smul s₂)
  have h0123 : MemLp (⇑L₀ + s₁ • ⇑L₁ + s₂ • ⇑L₂ + s₃ • ⇑L₃) 2 μ :=
    h012.add ((hm L₃).const_smul s₃)
  have hL : (⇑(L₀ + s₁ • L₁ + s₂ • L₂ + s₃ • L₃) : E → ℝ) =
      ⇑L₀ + s₁ • ⇑L₁ + s₂ • ⇑L₂ + s₃ • ⇑L₃ := by
    ext x; simp
  rw [hL]
  simp only [covariance_add_left h012 ((hm L₃).const_smul s₃) h0123,
    covariance_add_left h01 ((hm L₂).const_smul s₂) h0123,
    covariance_add_left (hm L₀) ((hm L₁).const_smul s₁) h0123,
    covariance_add_right (hm L₀) h012 ((hm L₃).const_smul s₃),
    covariance_add_right (hm L₀) h01 ((hm L₂).const_smul s₂),
    covariance_add_right (hm L₀) (hm L₀) ((hm L₁).const_smul s₁),
    covariance_add_right ((hm L₁).const_smul s₁) h012 ((hm L₃).const_smul s₃),
    covariance_add_right ((hm L₁).const_smul s₁) h01 ((hm L₂).const_smul s₂),
    covariance_add_right ((hm L₁).const_smul s₁) (hm L₀) ((hm L₁).const_smul s₁),
    covariance_add_right ((hm L₂).const_smul s₂) h012 ((hm L₃).const_smul s₃),
    covariance_add_right ((hm L₂).const_smul s₂) h01 ((hm L₂).const_smul s₂),
    covariance_add_right ((hm L₂).const_smul s₂) (hm L₀) ((hm L₁).const_smul s₁),
    covariance_add_right ((hm L₃).const_smul s₃) h012 ((hm L₃).const_smul s₃),
    covariance_add_right ((hm L₃).const_smul s₃) h01 ((hm L₂).const_smul s₂),
    covariance_add_right ((hm L₃).const_smul s₃) (hm L₀) ((hm L₁).const_smul s₁),
    covariance_smul_left, covariance_smul_right,
    covariance_comm (⇑L₁) (⇑L₀), covariance_comm (⇑L₂) (⇑L₀),
    covariance_comm (⇑L₃) (⇑L₀), covariance_comm (⇑L₂) (⇑L₁),
    covariance_comm (⇑L₃) (⇑L₁), covariance_comm (⇑L₃) (⇑L₂)]
  ring

/-- **Four-Point Isserlis–Wick Theorem**: for any Gaussian measure `μ` on a real normed space `E`
and four centered continuous linear functionals `L₀, L₁, L₂, L₃ : StrongDual ℝ E`, the fourth
mixed moment equals the sum of products of pairwise covariances over the three pair partitions. -/
theorem IsGaussian.integral_mul_four_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (L₀ L₁ L₂ L₃ : StrongDual ℝ E)
    (h₀ : μ[L₀] = 0) (h₁ : μ[L₁] = 0) (h₂ : μ[L₂] = 0) (h₃ : μ[L₃] = 0) :
    ∫ x, L₀ x * L₁ x * L₂ x * L₃ x ∂μ =
      cov[L₀, L₁; μ] * cov[L₂, L₃; μ] +
      cov[L₀, L₂; μ] * cov[L₁, L₃; μ] +
      cov[L₀, L₃; μ] * cov[L₁, L₂; μ] := by
  let L : Bool → Bool → Bool → Bool → StrongDual ℝ E := fun b₁ b₂ b₃ _ ↦
    L₀ + boolSign b₁ • L₁ + boolSign b₂ • L₂ + boolSign b₃ • L₃
  have hmean (b₁ b₂ b₃ : Bool) : μ[L b₁ b₂ b₃ true] = 0 := by
    have hi (T : StrongDual ℝ E) : Integrable (fun x ↦ T x) μ := IsGaussian.integrable_dual μ T
    have h01 : Integrable (fun x ↦ L₀ x + boolSign b₁ * L₁ x) μ :=
      (hi L₀).add ((hi L₁).const_mul (boolSign b₁))
    have h012 : Integrable (fun x ↦ L₀ x + boolSign b₁ * L₁ x + boolSign b₂ * L₂ x) μ :=
      h01.add ((hi L₂).const_mul (boolSign b₂))
    have hfn : (⇑(L b₁ b₂ b₃ true) : E → ℝ) =
        fun x ↦ L₀ x + boolSign b₁ * L₁ x + boolSign b₂ * L₂ x + boolSign b₃ * L₃ x := by
      ext x; simp [L, smul_eq_mul]
    rw [hfn,
      integral_add h012 ((hi L₃).const_mul (boolSign b₃)),
      integral_add h01 ((hi L₂).const_mul (boolSign b₂)),
      integral_add (hi L₀) ((hi L₁).const_mul (boolSign b₁)),
      integral_const_mul, integral_const_mul, integral_const_mul, h₀, h₁, h₂, h₃]
    ring
  have hint (b₁ b₂ b₃ : Bool) : Integrable (fun x ↦ L b₁ b₂ b₃ true x ^ 4) μ := by
    have h4 : MemLp (L b₁ b₂ b₃ true) 4 μ := IsGaussian.memLp_dual μ _ 4 (by simp)
    have hpow : (fun x ↦ L b₁ b₂ b₃ true x ^ 4) =
        fun x ↦ L b₁ b₂ b₃ true x * L b₁ b₂ b₃ true x *
          L b₁ b₂ b₃ true x * L b₁ b₂ b₃ true x := by funext x; ring
    rw [hpow]; exact integrable_mul_four_of_memLp_four h4 h4 h4 h4
  have hint_mul (b₁ b₂ b₃ : Bool) :
      Integrable (fun x ↦ (boolSign b₁ * boolSign b₂ * boolSign b₃) * L b₁ b₂ b₃ true x ^ 4) μ :=
    (hint b₁ b₂ b₃).const_mul _
  have hpolar :
      192 * (∫ x, L₀ x * L₁ x * L₂ x * L₃ x ∂μ) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (boolSign b₁ * boolSign b₂ * boolSign b₃) * (∫ x, L b₁ b₂ b₃ true x ^ 4 ∂μ) := by
    calc
      192 * (∫ x, L₀ x * L₁ x * L₂ x * L₃ x ∂μ)
        = ∫ x, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
            (boolSign b₁ * boolSign b₂ * boolSign b₃) * L b₁ b₂ b₃ true x ^ 4 ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [L, Fintype.sum_bool, boolSign, add_apply, smul_apply, smul_eq_mul]
          ring
      _ = _ := by
          rw [integral_finsetSum _ fun b₁ _ ↦ integrable_finsetSum _ fun b₂ _ ↦
            integrable_finsetSum _ fun b₃ _ ↦ hint_mul b₁ b₂ b₃]
          simp_rw [integral_finsetSum _ fun b₂ _ ↦ integrable_finsetSum _ fun b₃ _ ↦
            hint_mul _ b₂ b₃, integral_finsetSum _ fun b₃ _ ↦ hint_mul _ _ b₃,
            integral_const_mul]
  have hrhs :
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (boolSign b₁ * boolSign b₂ * boolSign b₃) * (∫ x, L b₁ b₂ b₃ true x ^ 4 ∂μ)) =
        192 * (cov[L₀, L₁; μ] * cov[L₂, L₃; μ] +
          cov[L₀, L₂; μ] * cov[L₁, L₃; μ] +
          cov[L₀, L₃; μ] * cov[L₁, L₂; μ]) := by
    have hpow (b₁ b₂ b₃ : Bool) :
        ∫ x, L b₁ b₂ b₃ true x ^ 4 ∂μ = 3 * cov[L b₁ b₂ b₃ true, L b₁ b₂ b₃ true; μ] ^ 2 :=
      integral_pow_four_dual_of_mean_zero μ _ (hmean b₁ b₂ b₃)
    simp_rw [hpow, L, covariance_linComb_four μ L₀ L₁ L₂ L₃, Fintype.sum_bool, boolSign]
    ring
  linarith

end RealGaussianWick

/-! ### 2. Coordinate Real/Imaginary Covariances and 4-Point Proper Complex Wick Formulas -/

section ComplexGaussianWick

private def reDual {ι : Type*} (i : ι) : StrongDual ℝ (ι → ℂ) :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

private def imDual {ι : Type*} (i : ι) : StrongDual ℝ (ι → ℂ) :=
  Complex.imCLM.comp (ContinuousLinearMap.proj i)

private def partDual {ι : Type*} (i : ι) : Bool → StrongDual ℝ (ι → ℂ)
  | false => reDual i
  | true => imDual i

private def partCoeff (conj : Bool) : Bool → ℂ
  | false => 1
  | true => if conj then -Complex.I else Complex.I

private def conjOpt (conj : Bool) (w : ℂ) : ℂ :=
  if conj then star w else w

private lemma conjOpt_apply_eq_sum {ι : Type*} (conj : Bool) (i : ι) (z : ι → ℂ) :
    conjOpt conj (z i) = ∑ b : Bool, partCoeff conj b * (partDual i b z : ℂ) := by
  cases conj <;>
    · apply Complex.ext <;>
        simp [conjOpt, partCoeff, partDual, reDual, imDual]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integral_partDual_zero (C : Matrix ι ι ℂ) (i : ι) (b : Bool) :
    (properComplexGaussianMeasure (0 : ι → ℂ) C)[partDual i b] = 0 := by
  have h := (partDual i b).integral_comp_comm
    (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (0 : ι → ℂ) C))
  simpa [integral_id_properComplexGaussianMeasure] using h

private lemma integral_re_im_zero_cov {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    (∫ z : ι → ℂ, (z i).re * (z j).re ∂properComplexGaussianMeasure 0 C = (C i j).re / 2) ∧
    (∫ z : ι → ℂ, (z i).im * (z j).im ∂properComplexGaussianMeasure 0 C = (C i j).re / 2) ∧
    (∫ z : ι → ℂ, (z i).re * (z j).im ∂properComplexGaussianMeasure 0 C = -(C i j).im / 2) ∧
    (∫ z : ι → ℂ, (z i).im * (z j).re ∂properComplexGaussianMeasure 0 C = (C i j).im / 2) := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) C
  have hcov (a b : ι ⊕ ι) :
      ∫ z : ι → ℂ, complexToRealEuclidean ι z a * complexToRealEuclidean ι z b ∂μ =
        complexGaussianRealCovariance C a b := by
    have h := covarianceBilinDual_eq_covariance
      (μ := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (complexGaussianRealCovariance C))
      IsGaussian.memLp_two_id (EuclideanSpace.proj a) (EuclideanSpace.proj b)
    rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id,
      integral_id_multivariateGaussian'] at h
    simp only [sub_zero, EuclideanSpace.coe_proj] at h
    rw [covariance_eval_multivariateGaussian
      ((posSemidef_complexGaussianRealCovariance_iff C).2 hC)] at h
    have hmap : μ.map (complexToRealEuclidean ι) =
        multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
          (complexGaussianRealCovariance C) := by
      rw [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)] at h
    exact h
  have h1 := hcov (Sum.inl i) (Sum.inl j)
  have h2 := hcov (Sum.inr i) (Sum.inr j)
  have h3 := hcov (Sum.inl i) (Sum.inr j)
  have h4 := hcov (Sum.inr i) (Sum.inl j)
  simp only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
    complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr,
    complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma covariance_partDual {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (i j : ι) (u v : Bool) :
    cov[partDual i u, partDual j v; properComplexGaussianMeasure (0 : ι → ℂ) C] =
      complexGaussianRealCovariance C
        (Bool.rec (Sum.inl i) (Sum.inr i) u) (Bool.rec (Sum.inl j) (Sum.inr j) v) := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) C
  have hu0 : μ[partDual i u] = 0 := integral_partDual_zero C i u
  have hv0 : μ[partDual j v] = 0 := integral_partDual_zero C j v
  have hcov : cov[partDual i u, partDual j v; μ] = ∫ z, partDual i u z * partDual j v z ∂μ := by
    rw [covariance]
    simp [hu0, hv0]
  rw [hcov]
  obtain ⟨hrr, hii, hri, hir⟩ := integral_re_im_zero_cov hC i j
  cases u <;> cases v
  · simpa [partDual, reDual] using hrr
  · simpa [partDual, reDual, imDual] using hri
  · simpa [partDual, reDual, imDual] using hir
  · simpa [partDual, imDual] using hii

private def pairWickValue (C : Matrix ι ι ℂ) (s t : Bool) (i j : ι) : ℂ :=
  match s, t with
  | false, false => 0
  | true, true => 0
  | false, true => C i j
  | true, false => C j i

private lemma sum_partCoeff_cov_eq_pairWickValue {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (s t : Bool) (i j : ι) :
    (∑ u : Bool, ∑ v : Bool, partCoeff s u * partCoeff t v *
        (cov[partDual i u, partDual j v; properComplexGaussianMeasure (0 : ι → ℂ) C] : ℂ)) =
      pairWickValue C s t i j := by
  simp_rw [covariance_partDual hC]
  cases s <;> cases t <;>
    simp only [pairWickValue, partCoeff, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false,
      complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr,
      complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl]
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  · have hij : C i j = star (C j i) := by simpa using (hC.isHermitian.apply i j).symm
    rw [hij]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  · have hij : C j i = star (C i j) := by simpa using (hC.isHermitian.apply j i).symm
    rw [hij]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring

private lemma integrable_conjOpt_four (C : Matrix ι ι ℂ) (s₀ s₁ s₂ s₃ : Bool) (a b c d : ι) :
    Integrable (fun z : ι → ℂ ↦
        conjOpt s₀ (z a) * conjOpt s₁ (z b) * conjOpt s₂ (z c) * conjOpt s₃ (z d))
      (properComplexGaussianMeasure 0 C) := by
  have hz4 (i : ι) (s : Bool) :
      MemLp (fun z : ι → ℂ ↦ conjOpt s (z i)) 4 (properComplexGaussianMeasure 0 C) := by
    have h := memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) C i 4 (by simp)
    cases s
    · simpa [conjOpt] using h
    · simpa [conjOpt, Pi.star_def] using h.star
  exact integrable_mul_four_of_memLp_four (hz4 a s₀) (hz4 b s₁) (hz4 c s₂) (hz4 d s₃)

private lemma integral_conjOpt_four {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (s₀ s₁ s₂ s₃ : Bool) (a b c d : ι) :
    ∫ z : ι → ℂ, conjOpt s₀ (z a) * conjOpt s₁ (z b) * conjOpt s₂ (z c) * conjOpt s₃ (z d)
        ∂properComplexGaussianMeasure 0 C =
      pairWickValue C s₀ s₁ a b * pairWickValue C s₂ s₃ c d +
      pairWickValue C s₀ s₂ a c * pairWickValue C s₁ s₃ b d +
      pairWickValue C s₀ s₃ a d * pairWickValue C s₁ s₂ b c := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) C
  let T : Bool → Bool → Bool → Bool → (ι → ℂ) → ℂ := fun b₀ b₁ b₂ b₃ z ↦
    (partCoeff s₀ b₀ * partCoeff s₁ b₁ * partCoeff s₂ b₂ * partCoeff s₃ b₃) *
      ((partDual a b₀ z * partDual b b₁ z * partDual c b₂ z * partDual d b₃ z : ℝ) : ℂ)
  have hT_int (b₀ b₁ b₂ b₃ : Bool) : Integrable (T b₀ b₁ b₂ b₃) μ := by
    have h4 (i : ι) (u : Bool) : MemLp (partDual i u) 4 μ :=
      IsGaussian.memLp_dual μ _ 4 (by simp)
    have hr : Integrable (fun z ↦ partDual a b₀ z * partDual b b₁ z *
        partDual c b₂ z * partDual d b₃ z) μ :=
      integrable_mul_four_of_memLp_four (h4 a b₀) (h4 b b₁) (h4 c b₂) (h4 d b₃)
    exact (Complex.ofRealCLM.integrable_comp hr).const_mul _
  have hT_val (b₀ b₁ b₂ b₃ : Bool) :
      ∫ z, T b₀ b₁ b₂ b₃ z ∂μ =
        (partCoeff s₀ b₀ * partCoeff s₁ b₁ * partCoeff s₂ b₂ * partCoeff s₃ b₃) *
          (((cov[partDual a b₀, partDual b b₁; μ] * cov[partDual c b₂, partDual d b₃; μ] +
            cov[partDual a b₀, partDual c b₂; μ] * cov[partDual b b₁, partDual d b₃; μ] +
            cov[partDual a b₀, partDual d b₃; μ] * cov[partDual b b₁, partDual c b₂; μ] : ℝ) :
              ℂ)) := by
    have h4 (i : ι) (u : Bool) : MemLp (partDual i u) 4 μ :=
      IsGaussian.memLp_dual μ _ 4 (by simp)
    have hr : Integrable (fun z ↦ partDual a b₀ z * partDual b b₁ z *
        partDual c b₂ z * partDual d b₃ z) μ :=
      integrable_mul_four_of_memLp_four (h4 a b₀) (h4 b b₁) (h4 c b₂) (h4 d b₃)
    simp only [T, integral_const_mul]
    congr 1
    have hclm :
        (∫ z, ((partDual a b₀ z * partDual b b₁ z *
            partDual c b₂ z * partDual d b₃ z : ℝ) : ℂ) ∂μ) =
          ((∫ z, partDual a b₀ z * partDual b b₁ z *
            partDual c b₂ z * partDual d b₃ z ∂μ : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hr
    rw [hclm]
    congr 1
    exact IsGaussian.integral_mul_four_dual μ (partDual a b₀) (partDual b b₁)
      (partDual c b₂) (partDual d b₃) (integral_partDual_zero C a b₀)
      (integral_partDual_zero C b b₁) (integral_partDual_zero C c b₂)
      (integral_partDual_zero C d b₃)
  have hdecomp :
      (fun z : ι → ℂ ↦
          conjOpt s₀ (z a) * conjOpt s₁ (z b) * conjOpt s₂ (z c) * conjOpt s₃ (z d)) =
        fun z ↦ ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, T b₀ b₁ b₂ b₃ z := by
    funext z
    simp_rw [conjOpt_apply_eq_sum, Fintype.sum_bool, T, Complex.ofReal_mul]
    ring
  calc
    ∫ z : ι → ℂ, conjOpt s₀ (z a) * conjOpt s₁ (z b) * conjOpt s₂ (z c) * conjOpt s₃ (z d) ∂μ
      = ∫ z, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, T b₀ b₁ b₂ b₃ z ∂μ := by
          rw [hdecomp]
    _ = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∫ z, T b₀ b₁ b₂ b₃ z ∂μ := by
          rw [integral_finsetSum _ fun b₀ _ ↦ integrable_finsetSum _ fun b₁ _ ↦
            integrable_finsetSum _ fun b₂ _ ↦ integrable_finsetSum _ fun b₃ _ ↦
              hT_int b₀ b₁ b₂ b₃]
          simp_rw [integral_finsetSum _ fun b₁ _ ↦ integrable_finsetSum _ fun b₂ _ ↦
            integrable_finsetSum _ fun b₃ _ ↦ hT_int _ b₁ b₂ b₃,
            integral_finsetSum _ fun b₂ _ ↦ integrable_finsetSum _ fun b₃ _ ↦ hT_int _ _ b₂ b₃,
            integral_finsetSum _ fun b₃ _ ↦ hT_int _ _ _ b₃]
    _ = pairWickValue C s₀ s₁ a b * pairWickValue C s₂ s₃ c d +
        pairWickValue C s₀ s₂ a c * pairWickValue C s₁ s₃ b d +
        pairWickValue C s₀ s₃ a d * pairWickValue C s₁ s₂ b c := by
          simp_rw [hT_val, ← sum_partCoeff_cov_eq_pairWickValue hC, Fintype.sum_bool,
            Complex.ofReal_add, Complex.ofReal_mul]
          ring

/-- Fourth-order coordinate products `star (z a) * z b * star (z c) * z d` are integrable under
`properComplexGaussianMeasure 0 C` for any covariance matrix `C`. -/
theorem integrable_conj_mul_conj_mul_properComplexGaussianMeasure
    (C : Matrix ι ι ℂ) (a b c d : ι) :
    Integrable (fun z : ι → ℂ ↦ star (z a) * z b * star (z c) * z d)
      (properComplexGaussianMeasure 0 C) := by
  simpa [conjOpt] using integrable_conjOpt_four C true false true false a b c d

/-- **Four-Point Complex Isserlis–Wick Formula (Two Conjugated, Two Non-Conjugated)**:
for `C.PosSemidef`, the expectation of `star (z a) * z b * star (z c) * z d` under
`properComplexGaussianMeasure 0 C` equals `C b a * C d c + C d a * C b c`. -/
theorem integral_conj_mul_conj_mul_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (a b c d : ι) :
    ∫ z : ι → ℂ, star (z a) * z b * star (z c) * z d ∂properComplexGaussianMeasure 0 C =
      C b a * C d c + C d a * C b c := by
  simpa [conjOpt, pairWickValue] using
    integral_conjOpt_four hC true false true false a b c d

/-- **Four-Point Complex Isserlis–Wick Formula (All Non-Conjugated)**:
for `C.PosSemidef`, the expectation of `z a * z b * z c * z d` under
`properComplexGaussianMeasure 0 C` vanishes. -/
theorem integral_mul_mul_mul_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (a b c d : ι) :
    ∫ z : ι → ℂ, z a * z b * z c * z d ∂properComplexGaussianMeasure 0 C = 0 := by
  simpa [conjOpt, pairWickValue] using
    integral_conjOpt_four hC false false false false a b c d

/-- **Four-Point Complex Isserlis–Wick Formula (One Conjugated, Three Non-Conjugated)**:
for `C.PosSemidef`, the expectation of `star (z a) * z b * z c * z d` under
`properComplexGaussianMeasure 0 C` vanishes. -/
theorem integral_conj_mul_mul_mul_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (a b c d : ι) :
    ∫ z : ι → ℂ, star (z a) * z b * z c * z d ∂properComplexGaussianMeasure 0 C = 0 := by
  simpa [conjOpt, pairWickValue] using
    integral_conjOpt_four hC true false false false a b c d

/-- **Four-Point Complex Isserlis–Wick Formula (Three Conjugated, One Non-Conjugated)**:
for `C.PosSemidef`, the expectation of `star (z a) * star (z b) * star (z c) * z d` under
`properComplexGaussianMeasure 0 C` vanishes. -/
theorem integral_conj_mul_conj_mul_conj_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (a b c d : ι) :
    ∫ z : ι → ℂ, star (z a) * star (z b) * star (z c) * z d
      ∂properComplexGaussianMeasure 0 C = 0 := by
  simpa [conjOpt, pairWickValue] using
    integral_conjOpt_four hC true true true false a b c d

end ComplexGaussianWick

/-! ### 3. Quadratic Form Expectations and Covariances -/

section QuadraticForms

private lemma quadForm_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    star z ⬝ᵥ A *ᵥ z = ∑ a : ι, ∑ b : ι, A a b * (star (z a) * z b) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma quadForm_mul_quadForm_eq_sum {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (z : ι → ℂ) :
    (star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ B *ᵥ z) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (A a b * B c d) * (star (z a) * z b * star (z c) * z d) := by
  rw [quadForm_eq_sum A z, quadForm_eq_sum B z]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  ring

private lemma star_quadForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    star (star z ⬝ᵥ A *ᵥ z) = star z ⬝ᵥ Aᴴ *ᵥ z := by
  rw [quadForm_eq_sum A z, quadForm_eq_sum Aᴴ z, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [star_mul, star_star, Matrix.conjTranspose_apply]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex quadratic forms `star z ⬝ᵥ A *ᵥ z` are integrable under
`properComplexGaussianMeasure 0 C`. -/
theorem integrable_quadForm_properComplexGaussianMeasure (C A : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ star z ⬝ᵥ A *ᵥ z) (properComplexGaussianMeasure 0 C) := by
  simp_rw [quadForm_eq_sum]
  refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
  have h := integrable_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) C b a
  have h' : Integrable (fun z : ι → ℂ ↦ star (z a) * z b) (properComplexGaussianMeasure 0 C) := by
    simpa [sub_zero, mul_comm] using h
  exact h'.const_mul (A a b)

/-- **Expectation of a Complex Quadratic Form**: for `C.PosSemidef` and any matrix `A`,
`∫ z, star z ⬝ᵥ A *ᵥ z ∂properComplexGaussianMeasure 0 C = (C * A).trace`. -/
theorem integral_quadForm_properComplexGaussianMeasure {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (A : Matrix ι ι ℂ) :
    ∫ z : ι → ℂ, star z ⬝ᵥ A *ᵥ z ∂properComplexGaussianMeasure 0 C = (C * A).trace := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) C
  have hint (a b : ι) : Integrable (fun z : ι → ℂ ↦ A a b * (star (z a) * z b)) μ := by
    have h := integrable_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) C b a
    exact (by simpa [sub_zero, mul_comm] using h :
      Integrable (fun z : ι → ℂ ↦ star (z a) * z b) μ).const_mul (A a b)
  have hval (a b : ι) : ∫ z : ι → ℂ, star (z a) * z b ∂μ = C b a := by
    simpa [μ, sub_zero, mul_comm] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC b a
  simp_rw [quadForm_eq_sum]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  have hsum :
      (∑ a : ι, ∫ z : ι → ℂ, ∑ b : ι, A a b * (star (z a) * z b) ∂μ) =
        ∑ a : ι, ∑ b : ι, A a b * C b a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, hval a b]
  rw [hsum, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Products of two complex quadratic forms `(star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ B *ᵥ z)` are
integrable under `properComplexGaussianMeasure 0 C`. -/
theorem integrable_quadForm_mul_quadForm_properComplexGaussianMeasure (C A B : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ (star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ B *ᵥ z))
      (properComplexGaussianMeasure 0 C) := by
  simp_rw [quadForm_mul_quadForm_eq_sum]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
      (integrable_conj_mul_conj_mul_properComplexGaussianMeasure C a b c d).const_mul _

/-- **Expectation of a Product of Complex Quadratic Forms**: for `C.PosSemidef` and any matrices
`A, B`, the expectation of `(star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ B *ᵥ z)` under
`properComplexGaussianMeasure 0 C` equals `(C * A * C * B).trace + (C * A).trace * (C * B).trace`.
-/
theorem integral_quadForm_mul_quadForm_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (A B : Matrix ι ι ℂ) :
    ∫ z : ι → ℂ, (star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ B *ᵥ z)
        ∂properComplexGaussianMeasure 0 C =
      (C * A * C * B).trace + (C * A).trace * (C * B).trace := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) C
  let T : ι → ι → ι → ι → (ι → ℂ) → ℂ := fun a b c d z ↦
    (A a b * B c d) * (star (z a) * z b * star (z c) * z d)
  have hint (a b c d : ι) : Integrable (T a b c d) μ :=
    (integrable_conj_mul_conj_mul_properComplexGaussianMeasure C a b c d).const_mul _
  have hval (a b c d : ι) :
      ∫ z, T a b c d z ∂μ = (A a b * B c d) * (C b a * C d c + C d a * C b c) := by
    simp only [T]
    rw [integral_const_mul, integral_conj_mul_conj_mul_properComplexGaussianMeasure hC a b c d]
  have hsum_eq :
      (∫ z : ι → ℂ, (star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ B *ᵥ z) ∂μ) =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          (A a b * B c d) * (C b a * C d c + C d a * C b c) := by
    simp_rw [quadForm_mul_quadForm_eq_sum]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hint a b c d]
    simp_rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
      integrable_finsetSum _ fun d _ ↦ hint _ b c d,
      integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hint _ _ c d,
      integral_finsetSum _ fun d _ ↦ hint _ _ _ d, hval]
  rw [hsum_eq]
  have htr1 :
      (C * A * C * B).trace =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, A a b * B c d * (C d a * C b c) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    have s1 (d c : ι) :
        (∑ b : ι, ∑ a : ι, C d a * A a b * C b c * B c d) =
          ∑ a : ι, ∑ b : ι, C d a * A a b * C b c * B c d := Finset.sum_comm
    simp_rw [s1]
    have s2 (d : ι) :
        (∑ c : ι, ∑ a : ι, ∑ b : ι, C d a * A a b * C b c * B c d) =
          ∑ a : ι, ∑ c : ι, ∑ b : ι, C d a * A a b * C b c * B c d := Finset.sum_comm
    simp_rw [s2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have s3 (d : ι) :
        (∑ c : ι, ∑ b : ι, C d a * A a b * C b c * B c d) =
          ∑ b : ι, ∑ c : ι, C d a * A a b * C b c * B c d := Finset.sum_comm
    simp_rw [s3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have htr2 :
      (C * A).trace * (C * B).trace =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, A a b * B c d * (C b a * C d c) := by
    have h1 : (C * A).trace = ∑ a : ι, ∑ b : ι, A a b * C b a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    have h2 : (C * B).trace = ∑ c : ι, ∑ d : ι, B c d * C d c := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
    rw [h1, h2]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [htr1, htr2]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- **Fourth Moment of a Complex Quadratic Form**: for `C.PosSemidef` and any matrix `A`,
`∫ z, ‖star z ⬝ᵥ A *ᵥ z‖ ^ 2 ∂properComplexGaussianMeasure 0 C` equals
`((C * A * C * Aᴴ).trace + (C * A).trace * star (C * A).trace).re`. -/
theorem integral_normSq_quadForm_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (A : Matrix ι ι ℂ) :
    ∫ z : ι → ℂ, ‖star z ⬝ᵥ A *ᵥ z‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      ((C * A * C * Aᴴ).trace + (C * A).trace * star (C * A).trace).re := by
  have hpt : (fun z : ι → ℂ ↦ ‖star z ⬝ᵥ A *ᵥ z‖ ^ 2) =
      fun z ↦ ((star z ⬝ᵥ A *ᵥ z) * (star z ⬝ᵥ Aᴴ *ᵥ z)).re := by
    funext z
    rw [← star_quadForm A z]
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint := integrable_quadForm_mul_quadForm_properComplexGaussianMeasure C A Aᴴ
  rw [hpt, ← RCLike.re_eq_complex_re, integral_re hint, RCLike.re_eq_complex_re,
    integral_quadForm_mul_quadForm_properComplexGaussianMeasure hC A Aᴴ]
  have hconj : (C * Aᴴ).trace = star (C * A).trace := by
    rw [← Matrix.trace_conjTranspose (C * A), Matrix.conjTranspose_mul, hC.isHermitian.eq,
      Matrix.trace_mul_comm]
  rw [hconj]

/-- **Fourth Moment of a Hermitian Complex Quadratic Form**: for `C.PosSemidef` and Hermitian `A`,
`∫ z, ‖star z ⬝ᵥ A *ᵥ z‖ ^ 2 ∂properComplexGaussianMeasure 0 C` equals
`(C * A * C * A).trace.re + ((C * A).trace.re) ^ 2`. -/
theorem integral_normSq_quadForm_isHermitian_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∫ z : ι → ℂ, ‖star z ⬝ᵥ A *ᵥ z‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      (C * A * C * A).trace.re + ((C * A).trace.re) ^ 2 := by
  rw [integral_normSq_quadForm_properComplexGaussianMeasure hC A, hA.eq]
  have hstar : star (C * A).trace = (C * A).trace := by
    rw [← Matrix.trace_conjTranspose (C * A), Matrix.conjTranspose_mul, hC.isHermitian.eq,
      hA.eq, Matrix.trace_mul_comm]
  have him : (C * A).trace.im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  simp [Complex.add_re, Complex.mul_re, him, sq]

end QuadraticForms

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Concrete `2 × 2` non-vacuity witness with non-diagonal `C` and `A` verifying `C.PosSemidef`,
`A.IsHermitian`, and the exact fourth-moment formula. -/
theorem exists_fin_two_complexGaussianQuartic_witness :
    ∃ C A : Matrix (Fin 2) (Fin 2) ℂ,
      C.PosSemidef ∧ A.IsHermitian ∧ C 0 1 ≠ 0 ∧ A 0 1 ≠ 0 ∧
        (∫ z : Fin 2 → ℂ, ‖star z ⬝ᵥ A *ᵥ z‖ ^ 2 ∂properComplexGaussianMeasure 0 C) =
          (C * A * C * A).trace.re + ((C * A).trace.re) ^ 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else Complex.I) else (if j = 0 then 0 else 1)
  let C : Matrix (Fin 2) (Fin 2) ℂ := Bᴴ * B
  have hC : C.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hA : C.IsHermitian := hC.isHermitian
  have hC01 : C 0 1 ≠ 0 := by
    simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨C, C, hC, hA, hC01, hC01,
    integral_normSq_quadForm_isHermitian_properComplexGaussianMeasure hC hA⟩

end Witness

end ProbabilityTheory
