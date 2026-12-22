module

public import PaperLib.Analysis.Matrix.BTTBSymbol.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite Two-Dimensional BTTB Matrices: Quadratic Forms, Spectral Bounds, and Witnesses

Building on `PaperLib.Analysis.Matrix.BTTBSymbol.Basic`, this module develops bivariate
trigonometric polynomials `Matrix.trigPoly2D`, Parseval identities on `[-π, π] × [-π, π]`,
exact integral quadratic-form representations for complex and real 2D BTTB matrices, extreme
eigenvalue spectral enclosures, Loewner comparison, positive definiteness criteria for nonnegative
symbols, the Kronecker-sum factorization of the 2D discrete Laplacian, and concrete
`Fin 2 × Fin 2` non-separable sharpness witnesses.

## Main declarations

- `Matrix.trigPoly2D`, `Matrix.trigPoly2D_def`, `Matrix.trigPoly2D_apply`,
  `Matrix.trigPoly2D_zero`, `Matrix.trigPoly2D_add`, `Matrix.trigPoly2D_smul`,
  `Matrix.trigPoly2D_kronecker`, `Matrix.continuous_trigPoly2D_uncurry`,
  `Matrix.continuous_trigPoly2D`, `Matrix.norm_trigPoly2D_ofReal_neg`,
  `Matrix.norm_sq_trigPoly2D_ofReal`, `Matrix.parseval_trigPoly2D`,
  `Matrix.parseval_trigPoly2D_ofReal`, `Matrix.star_dotProduct_mulVec_bttbSymbol`,
  `Matrix.star_dotProduct_mulVec_bttbSymbol_of_continuous`,
  `Matrix.dotProduct_mulVec_realBTTBSymbol`,
  `Matrix.dotProduct_mulVec_realBTTBSymbol_of_continuous`.
- `Matrix.le_minEigenvalue_realBTTBSymbol`, `Matrix.le_minEigenvalue_realBTTBSymbol_of_continuous`,
  `Matrix.maxEigenvalue_realBTTBSymbol_le`, `Matrix.maxEigenvalue_realBTTBSymbol_le_of_continuous`,
  `Matrix.minEigenvalue_realBTTBSymbol_le_rayleigh`, `Matrix.posSemidef_realBTTBSymbol_of_nonneg`,
  `Matrix.posSemidef_realBTTBSymbol_of_nonneg_of_continuous`,
  `Matrix.dotProduct_mulVec_realBTTBSymbol_mono`, `Matrix.posSemidef_sub_realBTTBSymbol_of_le`,
  `Matrix.posDef_realBTTBSymbol_of_nonneg_of_pos_on_Ioo`,
  `Matrix.posDef_realBTTBSymbol_of_nonneg_of_continuous_pos`,
  `Matrix.posDef_realBTTBSymbol_of_nonneg_of_continuous_pos'`.
- `Matrix.realBTTBSymbol_two_sub_cos_sub_cos`, `Matrix.realBTTBSymbol_four_sub_two_cos_sub_two_cos`,
  `Matrix.posDef_realBTTBSymbol_two_sub_cos_sub_cos`,
  `Matrix.realBTTBSymbol_two_two_posDef_witness`,
  `Matrix.realBTTBSymbol_two_two_indefinite_witness`,
  `Matrix.realBTTBSymbol_two_two_const_witness`, `Matrix.realBTTBSymbol_two_two_laplacian_witness`.

## References

* Yang Hu, Juan Zhang, *Data-driven accelerated multigrid method for Riesz space fractional
  diffusion equations*, arXiv:2610.27017 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex ComplexConjugate MeasureTheory Set
open scoped BigOperators Kronecker Matrix Real

namespace Matrix

/-! ### 2D Trigonometric Polynomials, Parseval Identity, and Quadratic Forms -/

section QuadraticForms2D

private lemma four_pi_sq_ne_zero_real' : (4 * Real.pi ^ 2 : ℝ) ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)

private lemma intervalIntegral_cos_int_mul_neg_pi_pi'' (k : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos ((k : ℝ) * θ) =
      if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk; simp [two_mul]
  · rw [intervalIntegral.integral_comp_mul_left Real.cos (Int.cast_ne_zero.mpr hk), integral_cos,
      mul_neg, Real.sin_neg]
    simp [Real.sin_int_mul_pi k]

private lemma intervalIntegral_sin_int_mul_neg_pi_pi' (k : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.sin ((k : ℝ) * θ) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (f := fun θ ↦ Real.sin ((k : ℝ) * θ))
  rw [neg_neg, show (fun θ ↦ Real.sin ((k : ℝ) * -θ)) = fun θ ↦ -Real.sin ((k : ℝ) * θ) from
    funext fun θ ↦ by rw [mul_neg, Real.sin_neg], intervalIntegral.integral_neg] at hcomp
  linarith

private lemma intervalIntegral_cos_add_int_mul_neg_pi_pi' (m₁ m₂ : ℤ) :
    ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
      Real.cos ((m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂) =
        if m₁ = 0 ∧ m₂ = 0 then 4 * Real.pi ^ 2 else 0 := by
  have hinner : ∀ θ₁ : ℝ,
      ∫ θ₂ in -Real.pi..Real.pi, Real.cos ((m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂) =
        Real.cos ((m₁ : ℝ) * θ₁) * (if m₂ = 0 then 2 * Real.pi else 0) := fun θ₁ ↦ by
    have hc : IntervalIntegrable
        (fun θ₂ : ℝ ↦ Real.cos ((m₁ : ℝ) * θ₁) * Real.cos ((m₂ : ℝ) * θ₂))
        volume (-Real.pi) Real.pi :=
      ((by fun_prop : Continuous fun θ₂ : ℝ ↦ Real.cos ((m₂ : ℝ) * θ₂)).intervalIntegrable
        (-Real.pi) Real.pi).const_mul (Real.cos ((m₁ : ℝ) * θ₁))
    have hs : IntervalIntegrable
        (fun θ₂ : ℝ ↦ Real.sin ((m₁ : ℝ) * θ₁) * Real.sin ((m₂ : ℝ) * θ₂))
        volume (-Real.pi) Real.pi :=
      ((by fun_prop : Continuous fun θ₂ : ℝ ↦ Real.sin ((m₂ : ℝ) * θ₂)).intervalIntegrable
        (-Real.pi) Real.pi).const_mul (Real.sin ((m₁ : ℝ) * θ₁))
    have hsp : (fun θ₂ ↦ Real.cos ((m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂)) =
        fun θ₂ ↦ Real.cos ((m₁ : ℝ) * θ₁) * Real.cos ((m₂ : ℝ) * θ₂) -
          Real.sin ((m₁ : ℝ) * θ₁) * Real.sin ((m₂ : ℝ) * θ₂) :=
      funext fun θ₂ ↦ Real.cos_add _ _
    rw [hsp, intervalIntegral.integral_sub hc hs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral_cos_int_mul_neg_pi_pi'' m₂,
      intervalIntegral_sin_int_mul_neg_pi_pi' m₂, mul_zero, sub_zero]
  simp_rw [hinner, intervalIntegral.integral_mul_const,
    intervalIntegral_cos_int_mul_neg_pi_pi'' m₁]
  by_cases hm₁ : m₁ = 0 <;> by_cases hm₂ : m₂ = 0 <;> simp [hm₁, hm₂]
  ring

private lemma intervalIntegrable_inner_of_continuousOn' {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi) Real.pi) :
    IntervalIntegrable (F θ₁) volume (-Real.pi) Real.pi :=
  (hF.comp (Continuous.prodMk_right θ₁).continuousOn fun _ hθ₂ ↦
    ⟨hθ₁, hθ₂⟩).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])

private lemma intervalIntegrable_outer_of_continuousOn' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) :
    IntervalIntegrable (fun θ₁ ↦ ∫ θ₂ in -Real.pi..Real.pi, F θ₁ θ₂)
      volume (-Real.pi) Real.pi := by
  have hint_Ioc : IntegrableOn (Function.uncurry F)
      (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint_Ioc
  have hint_left := hint_Ioc.integral_prod_left
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp_rw [← intervalIntegral.integral_of_le hpi_le] at hint_left
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr hint_left

private lemma double_intervalIntegral_add' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hG : ContinuousOn (Function.uncurry G)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) :
    ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, (F θ₁ θ₂ + G θ₁ θ₂) =
      (∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, F θ₁ θ₂) +
        (∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, G θ₁ θ₂) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hinner : ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, (F θ₁ θ₂ + G θ₁ θ₂) =
      ∫ θ₁ in -Real.pi..Real.pi,
        ((∫ θ₂ in -Real.pi..Real.pi, F θ₁ θ₂) + ∫ θ₂ in -Real.pi..Real.pi, G θ₁ θ₂) := by
    refine intervalIntegral.integral_congr fun θ₁ hθ₁ ↦ ?_
    rw [Set.uIcc_of_le hpi_le] at hθ₁
    exact intervalIntegral.integral_add (intervalIntegrable_inner_of_continuousOn' hF hθ₁)
      (intervalIntegrable_inner_of_continuousOn' hG hθ₁)
  rw [hinner]
  exact intervalIntegral.integral_add
    (intervalIntegrable_outer_of_continuousOn' hF) (intervalIntegrable_outer_of_continuousOn' hG)

private lemma double_intervalIntegral_finsetSum' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {F : ι → ℝ → ℝ → E}
    (hF : ∀ i ∈ s, ContinuousOn (Function.uncurry (F i))
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) :
    ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, ∑ i ∈ s, F i θ₁ θ₂ =
      ∑ i ∈ s, ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, F i θ₁ θ₂ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hinner : ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, ∑ i ∈ s, F i θ₁ θ₂ =
      ∫ θ₁ in -Real.pi..Real.pi, ∑ i ∈ s, ∫ θ₂ in -Real.pi..Real.pi, F i θ₁ θ₂ := by
    refine intervalIntegral.integral_congr fun θ₁ hθ₁ ↦ ?_
    rw [Set.uIcc_of_le hpi_le] at hθ₁
    exact intervalIntegral.integral_finsetSum fun i hi ↦
      intervalIntegrable_inner_of_continuousOn' (hF i hi) hθ₁
  rw [hinner]
  exact intervalIntegral.integral_finsetSum fun i hi ↦
    intervalIntegrable_outer_of_continuousOn' (hF i hi)

private lemma double_intervalIntegral_mono_on' {F G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hG : ContinuousOn (Function.uncurry G)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hle : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      F θ₁ θ₂ ≤ G θ₁ θ₂) :
    ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, F θ₁ θ₂ ≤
      ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, G θ₁ θ₂ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  exact intervalIntegral.integral_mono_on hpi_le
    (intervalIntegrable_outer_of_continuousOn' hF) (intervalIntegrable_outer_of_continuousOn' hG)
    fun θ₁ hθ₁ ↦ intervalIntegral.integral_mono_on hpi_le
      (intervalIntegrable_inner_of_continuousOn' hF hθ₁)
      (intervalIntegrable_inner_of_continuousOn' hG hθ₁) (hle θ₁ hθ₁)

private noncomputable def bttbKernelC' (r₁ r₂ : ℂ) (θ₁ θ₂ : ℝ) : ℂ :=
  Complex.exp (-r₁ * Complex.I * θ₁ - r₂ * Complex.I * θ₂)

private noncomputable def bttbKernelR' (r₁ r₂ : ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  Real.cos (r₁ * θ₁ + r₂ * θ₂)

private lemma continuousOn_bttbKernelC' (r₁ r₂ : ℂ) :
    ContinuousOn (Function.uncurry (bttbKernelC' r₁ r₂))
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
  (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    Complex.exp (-r₁ * Complex.I * p.1 - r₂ * Complex.I * p.2)).continuousOn

private lemma continuousOn_bttbKernelR' (r₁ r₂ : ℝ) :
    ContinuousOn (Function.uncurry (bttbKernelR' r₁ r₂))
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
  (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    Real.cos (r₁ * p.1 + r₂ * p.2)).continuousOn

/-- Bivariate trigonometric polynomial
`(θ₁, θ₂) ↦ ∑ j : Fin N₁ × Fin N₂, w j * exp (I * (j.1 * θ₁ + j.2 * θ₂))` on `ℝ × ℝ`. -/
noncomputable def trigPoly2D {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℂ) (θ₁ θ₂ : ℝ) : ℂ :=
  ∑ j : Fin N₁ × Fin N₂, w j * Complex.exp (Complex.I * ((j.1 : ℂ) * θ₁ + (j.2 : ℂ) * θ₂))

/-- Definitional expansion of `Matrix.trigPoly2D`. -/
theorem trigPoly2D_def {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℂ) (θ₁ θ₂ : ℝ) :
    trigPoly2D w θ₁ θ₂ =
      ∑ j : Fin N₁ × Fin N₂, w j * Complex.exp (Complex.I * ((j.1 : ℂ) * θ₁ + (j.2 : ℂ) * θ₂)) :=
  rfl

/-- Evaluation formula for `Matrix.trigPoly2D`. -/
@[simp, grind =]
theorem trigPoly2D_apply {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℂ) (θ₁ θ₂ : ℝ) :
    trigPoly2D w θ₁ θ₂ =
      ∑ j : Fin N₁ × Fin N₂, w j * Complex.exp (Complex.I * ((j.1 : ℂ) * θ₁ + (j.2 : ℂ) * θ₂)) :=
  rfl

/-- The 2D trigonometric polynomial with zero coefficients vanishes identically. -/
theorem trigPoly2D_zero (N₁ N₂ : ℕ) (θ₁ θ₂ : ℝ) :
    trigPoly2D (0 : Fin N₁ × Fin N₂ → ℂ) θ₁ θ₂ = 0 := by simp [trigPoly2D]

/-- Pointwise linearity of `Matrix.trigPoly2D` under vector addition. -/
theorem trigPoly2D_add {N₁ N₂ : ℕ} (w₁ w₂ : Fin N₁ × Fin N₂ → ℂ) (θ₁ θ₂ : ℝ) :
    trigPoly2D (w₁ + w₂) θ₁ θ₂ = trigPoly2D w₁ θ₁ θ₂ + trigPoly2D w₂ θ₁ θ₂ := by
  simp [trigPoly2D, add_mul, Finset.sum_add_distrib]

/-- Scalar multiplication law for `Matrix.trigPoly2D`. -/
theorem trigPoly2D_smul {N₁ N₂ : ℕ} (c : ℂ) (w : Fin N₁ × Fin N₂ → ℂ) (θ₁ θ₂ : ℝ) :
    trigPoly2D (c • w) θ₁ θ₂ = c * trigPoly2D w θ₁ θ₂ := by
  simp [trigPoly2D, Finset.mul_sum, mul_assoc]

/-- Separable rank-one vectors factor `trigPoly2D` as the product of 1D trigonometric
polynomials. -/
theorem trigPoly2D_kronecker {N₁ N₂ : ℕ} (u : Fin N₁ → ℂ) (v : Fin N₂ → ℂ) (θ₁ θ₂ : ℝ) :
    trigPoly2D (fun j : Fin N₁ × Fin N₂ ↦ u j.1 * v j.2) θ₁ θ₂ =
      trigPoly u θ₁ * trigPoly v θ₂ := by
  rw [trigPoly2D_apply, Fintype.sum_prod_type, trigPoly_apply, trigPoly_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [mul_add, Complex.exp_add]
  ring_nf

/-- Every 2D trigonometric polynomial is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_trigPoly2D_uncurry {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℂ) :
    Continuous (Function.uncurry (trigPoly2D w)) := by
  change Continuous fun p : ℝ × ℝ ↦
    ∑ j : Fin N₁ × Fin N₂, w j * Complex.exp (Complex.I * ((j.1 : ℂ) * p.1 + (j.2 : ℂ) * p.2))
  fun_prop

/-- Every 2D trigonometric polynomial is continuous in each variable. -/
@[fun_prop]
theorem continuous_trigPoly2D {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℂ) (θ₁ : ℝ) :
    Continuous (trigPoly2D w θ₁) :=
  (continuous_trigPoly2D_uncurry w).comp (Continuous.prodMk_right θ₁)

/-- For real coefficients `w : Fin N₁ × Fin N₂ → ℝ`,
`‖trigPoly2D (w · : ℂ) (-θ₁) (-θ₂)‖ = ‖trigPoly2D (w · : ℂ) θ₁ θ₂‖`. -/
theorem norm_trigPoly2D_ofReal_neg {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℝ) (θ₁ θ₂ : ℝ) :
    ‖trigPoly2D (fun j ↦ (w j : ℂ)) (-θ₁) (-θ₂)‖ =
      ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ := by
  have hconj : trigPoly2D (fun j ↦ (w j : ℂ)) (-θ₁) (-θ₂) =
      conj (trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂) := by
    simp only [trigPoly2D_apply, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; simp; ring
  rw [hconj, Complex.norm_conj]

/-- Pointwise cosine-expansion formula for the squared modulus of a real-coefficient 2D
trigonometric polynomial. -/
theorem norm_sq_trigPoly2D_ofReal {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℝ) (θ₁ θ₂ : ℝ) :
    ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2 =
      ∑ i : Fin N₁ × Fin N₂, ∑ j : Fin N₁ × Fin N₂,
        w i * w j * Real.cos (((i.1 : ℝ) - (j.1 : ℝ)) * θ₁ + ((i.2 : ℝ) - (j.2 : ℝ)) * θ₂) := by
  set S : ℂ := trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂
  have hre : S.re = ∑ j : Fin N₁ × Fin N₂, w j * Real.cos ((j.1 : ℝ) * θ₁ + (j.2 : ℝ) * θ₂) := by
    simp only [S, trigPoly2D_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Complex.I * ((j.1 : ℂ) * θ₁ + (j.2 : ℂ) * θ₂) =
        (((j.1 : ℝ) * θ₁ + (j.2 : ℝ) * θ₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  have him : S.im = ∑ j : Fin N₁ × Fin N₂, w j * Real.sin ((j.1 : ℝ) * θ₁ + (j.2 : ℝ) * θ₂) := by
    simp only [S, trigPoly2D_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Complex.I * ((j.1 : ℂ) * θ₁ + (j.2 : ℂ) * θ₂) =
        (((j.1 : ℝ) * θ₁ + (j.2 : ℝ) * θ₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, Finset.sum_mul_sum,
    Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((i.1 : ℝ) - (j.1 : ℝ)) * θ₁ + ((i.2 : ℝ) - (j.2 : ℝ)) * θ₂ =
      ((i.1 : ℝ) * θ₁ + (i.2 : ℝ) * θ₂) - ((j.1 : ℝ) * θ₁ + (j.2 : ℝ) * θ₂) by ring,
    Real.cos_sub]; ring

/-- **Complex 2D BTTB quadratic form identity**:
`wᴴ T_{N₁, N₂}(b) w = (4π²)⁻¹ ∫_{-π}^π ∫_{-π}^π b(θ₁, θ₂) |P_w(θ₁, θ₂)|² dθ₂ dθ₁`
for every complex symbol `b` continuous on `[-π, π] × [-π, π]`. -/
theorem star_dotProduct_mulVec_bttbSymbol {N₁ N₂ : ℕ} {b : ℝ → ℝ → ℂ}
    (hb : ContinuousOn (Function.uncurry b)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (w : Fin N₁ × Fin N₂ → ℂ) :
    star w ⬝ᵥ (bttbSymbol N₁ N₂ b *ᵥ w) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          b θ₁ θ₂ * ((‖trigPoly2D w θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) := by
  let T : (Fin N₁ × Fin N₂) × (Fin N₁ × Fin N₂) → ℝ → ℝ → ℂ := fun pq θ₁ θ₂ ↦
    star (w pq.1) *
      (b θ₁ θ₂ * bttbKernelC' ((pq.1.1 : ℂ) - (pq.2.1 : ℂ)) ((pq.1.2 : ℂ) - (pq.2.2 : ℂ)) θ₁ θ₂) *
      w pq.2
  have hT_cont : ∀ pq ∈ Finset.univ, ContinuousOn (Function.uncurry (T pq))
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := fun pq _ ↦
    (continuousOn_const.mul (hb.mul (continuousOn_bttbKernelC' _ _))).mul continuousOn_const
  have hleft : star w ⬝ᵥ (bttbSymbol N₁ N₂ b *ᵥ w) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          ∑ pq : (Fin N₁ × Fin N₂) × (Fin N₁ × Fin N₂), T pq θ₁ θ₂ := by
    rw [double_intervalIntegral_finsetSum' Finset.univ hT_cont, Finset.mul_sum,
      Fintype.sum_prod_type]
    calc star w ⬝ᵥ (bttbSymbol N₁ N₂ b *ᵥ w)
        = ∑ i : Fin N₁ × Fin N₂, ∑ j : Fin N₁ × Fin N₂,
            star (w i) * bttbSymbol N₁ N₂ b i j * w j := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [bttbSymbol_apply]
          simp only [T, bttbKernelC', intervalIntegral.integral_mul_const,
            intervalIntegral.integral_const_mul]; ring
  rw [hleft]
  congr 1
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hnorm : ((‖trigPoly2D w θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      conj (trigPoly2D w θ₁ θ₂) * trigPoly2D w θ₁ θ₂ := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hnorm, trigPoly2D_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  have hconj_exp : conj (Complex.I * ((i.1 : ℂ) * θ₁ + (i.2 : ℂ) * θ₂)) =
      -Complex.I * ((i.1 : ℂ) * θ₁ + (i.2 : ℂ) * θ₂) := by simp
  have hexp_eq :
      bttbKernelC' ((i.1 : ℂ) - (j.1 : ℂ)) ((i.2 : ℂ) - (j.2 : ℂ)) θ₁ θ₂ =
      Complex.exp (-Complex.I * ((i.1 : ℂ) * θ₁ + (i.2 : ℂ) * θ₂)) *
        Complex.exp (Complex.I * ((j.1 : ℂ) * θ₁ + (j.2 : ℂ) * θ₂)) := by
    simp only [bttbKernelC', ← Complex.exp_add]; congr 1; ring
  change star (w i) * (b θ₁ θ₂ * bttbKernelC' ((i.1 : ℂ) - (j.1 : ℂ))
      ((i.2 : ℂ) - (j.2 : ℂ)) θ₁ θ₂) * w j = _
  rw [hconj_exp, hexp_eq, RCLike.star_def]; ring

/-- **Complex 2D BTTB quadratic form identity for globally continuous symbols**. -/
theorem star_dotProduct_mulVec_bttbSymbol_of_continuous {N₁ N₂ : ℕ} {b : ℝ → ℝ → ℂ}
    (hb : Continuous (Function.uncurry b)) (w : Fin N₁ × Fin N₂ → ℂ) :
    star w ⬝ᵥ (bttbSymbol N₁ N₂ b *ᵥ w) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          b θ₁ θ₂ * ((‖trigPoly2D w θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) :=
  star_dotProduct_mulVec_bttbSymbol hb.continuousOn w

/-- **Parseval identity for 2D complex trigonometric polynomials** on `[-π, π] × [-π, π]`. -/
theorem parseval_trigPoly2D {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℂ) :
    (4 * Real.pi ^ 2)⁻¹ *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi, ‖trigPoly2D w θ₁ θ₂‖ ^ 2 =
      ∑ j : Fin N₁ × Fin N₂, ‖w j‖ ^ 2 := by
  have hquad := star_dotProduct_mulVec_bttbSymbol (N₁ := N₁) (N₂ := N₂)
    (b := fun _ _ ↦ (1 : ℂ)) continuousOn_const w
  rw [bttbSymbol_const, one_smul, Matrix.one_mulVec] at hquad
  have hlhs : star w ⬝ᵥ w = ((∑ j : Fin N₁ × Fin N₂, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hrhs : ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
      ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
        (1 : ℂ) * ((‖trigPoly2D w θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
      (((4 * Real.pi ^ 2)⁻¹ *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          ‖trigPoly2D w θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [one_mul, intervalIntegral.integral_ofReal]; push_cast; rfl
  rw [hlhs, hrhs] at hquad
  exact Complex.ofReal_injective hquad.symm

/-- **Parseval identity for real-coefficient 2D trigonometric polynomials** on
`[-π, π] × [-π, π]`. -/
theorem parseval_trigPoly2D_ofReal {N₁ N₂ : ℕ} (w : Fin N₁ × Fin N₂ → ℝ) :
    (4 * Real.pi ^ 2)⁻¹ *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2 =
      w ⬝ᵥ w := by
  simpa [dotProduct, Complex.norm_real, Real.norm_eq_abs, sq] using
    parseval_trigPoly2D (fun j ↦ (w j : ℂ))

/-- **Real 2D BTTB quadratic form identity**:
`wᵀ T_{N₁, N₂}(f) w = (4π²)⁻¹ ∫_{-π}^π ∫_{-π}^π f(θ₁, θ₂) |P_w(θ₁, θ₂)|² dθ₂ dθ₁`
for every real symbol `f` continuous on `[-π, π] × [-π, π]`. -/
theorem dotProduct_mulVec_realBTTBSymbol (N₁ N₂ : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (w : Fin N₁ × Fin N₂ → ℝ) :
    w ⬝ᵥ (realBTTBSymbol N₁ N₂ f *ᵥ w) =
      (4 * Real.pi ^ 2)⁻¹ *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          f θ₁ θ₂ * ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2 := by
  let T : (Fin N₁ × Fin N₂) × (Fin N₁ × Fin N₂) → ℝ → ℝ → ℝ := fun pq θ₁ θ₂ ↦
    w pq.1 *
      (f θ₁ θ₂ * bttbKernelR' ((pq.1.1 : ℝ) - (pq.2.1 : ℝ)) ((pq.1.2 : ℝ) - (pq.2.2 : ℝ)) θ₁ θ₂) *
      w pq.2
  have hT_cont : ∀ pq ∈ Finset.univ, ContinuousOn (Function.uncurry (T pq))
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := fun pq _ ↦
    (continuousOn_const.mul (hf.mul (continuousOn_bttbKernelR' _ _))).mul continuousOn_const
  have hleft : w ⬝ᵥ (realBTTBSymbol N₁ N₂ f *ᵥ w) =
      (4 * Real.pi ^ 2)⁻¹ *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          ∑ pq : (Fin N₁ × Fin N₂) × (Fin N₁ × Fin N₂), T pq θ₁ θ₂ := by
    rw [double_intervalIntegral_finsetSum' Finset.univ hT_cont, Finset.mul_sum,
      Fintype.sum_prod_type]
    calc w ⬝ᵥ (realBTTBSymbol N₁ N₂ f *ᵥ w)
        = ∑ i : Fin N₁ × Fin N₂, ∑ j : Fin N₁ × Fin N₂,
            w i * realBTTBSymbol N₁ N₂ f i j * w j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [realBTTBSymbol_apply]
          simp only [T, bttbKernelR', intervalIntegral.integral_mul_const,
            intervalIntegral.integral_const_mul]; ring
  rw [hleft]
  congr 1
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
  rw [norm_sq_trigPoly2D_ofReal, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [T, bttbKernelR']; ring

/-- **Real 2D BTTB quadratic form identity for globally continuous symbols**. -/
theorem dotProduct_mulVec_realBTTBSymbol_of_continuous (N₁ N₂ : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (w : Fin N₁ × Fin N₂ → ℝ) :
    w ⬝ᵥ (realBTTBSymbol N₁ N₂ f *ᵥ w) =
      (4 * Real.pi ^ 2)⁻¹ *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          f θ₁ θ₂ * ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2 :=
  dotProduct_mulVec_realBTTBSymbol N₁ N₂ hf.continuousOn w

end QuadraticForms2D

/-! ### 2D Spectral Enclosures, Loewner Comparison, Positive Definiteness, and 2D Laplacian -/

section SpectralEnclosures2D

private lemma le_minEigenvalue_of_forall_mul_dotProduct_le' {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ w : n → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ A *ᵥ w) : c ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  set v : EuclideanSpace ℝ n := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq : ‖(WithLp.toLp 2 v.ofLp : EuclideanSpace ℝ n)‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    simpa [hv_norm] using hsq.symm
  have hv_eig : A *ᵥ v.ofLp = hA.minEigenvalue • v.ofLp := by
    simpa [hi, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have hq := hc v.ofLp
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one] at hq
  exact hq

private lemma maxEigenvalue_le_of_forall_dotProduct_le_mul' {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {C : ℝ}
    (hC : ∀ w : n → ℝ, w ⬝ᵥ A *ᵥ w ≤ C * (w ⬝ᵥ w)) : hA.maxEigenvalue ≤ C := by
  have hmin : -C ≤ hA.neg.minEigenvalue :=
    le_minEigenvalue_of_forall_mul_dotProduct_le' hA.neg fun w ↦ by
      have h := hC w; rw [neg_mulVec, dotProduct_neg]; linarith
  rw [hA.minEigenvalue_neg] at hmin
  linarith

/-- **Lower 2D spectral enclosure**: if `c ≤ f θ₁ θ₂` on `[-π, π] × [-π, π]` for a continuous
real symbol `f`, then `c ≤ λ_min(realBTTBSymbol N₁ N₂ f)`. -/
theorem le_minEigenvalue_realBTTBSymbol {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    {c : ℝ}
    (hc : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      c ≤ f θ₁ θ₂) :
    c ≤ (isHermitian_realBTTBSymbol N₁ N₂ f).minEigenvalue := by
  refine le_minEigenvalue_of_forall_mul_dotProduct_le' _ fun w ↦ ?_
  rw [dotProduct_mulVec_realBTTBSymbol N₁ N₂ hf w, ← parseval_trigPoly2D_ofReal w]
  have hc_cont : ContinuousOn
      (Function.uncurry fun θ₁ θ₂ ↦ c * ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      c * ‖trigPoly2D (fun j ↦ (w j : ℂ)) p.1 p.2‖ ^ 2).continuousOn
  have hf_cont : ContinuousOn
      (Function.uncurry fun θ₁ θ₂ ↦ f θ₁ θ₂ * ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    hf.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ‖trigPoly2D (fun j ↦ (w j : ℂ)) p.1 p.2‖ ^ 2).continuousOn
  have hmono := double_intervalIntegral_mono_on' hc_cont hf_cont fun θ₁ hθ₁ θ₂ hθ₂ ↦
    mul_le_mul_of_nonneg_right (hc θ₁ hθ₁ θ₂ hθ₂) (sq_nonneg _)
  simp_rw [intervalIntegral.integral_const_mul] at hmono
  have h4pi_nonneg : 0 ≤ (4 * Real.pi ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
  calc c * ((4 * Real.pi ^ 2)⁻¹ * ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2)
      = (4 * Real.pi ^ 2)⁻¹ * (c * ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2) := by ring
    _ ≤ (4 * Real.pi ^ 2)⁻¹ * ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          f θ₁ θ₂ * ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono h4pi_nonneg

/-- **Lower 2D spectral enclosure for globally continuous symbols**. -/
theorem le_minEigenvalue_realBTTBSymbol_of_continuous {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {c : ℝ}
    (hc : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      c ≤ f θ₁ θ₂) :
    c ≤ (isHermitian_realBTTBSymbol N₁ N₂ f).minEigenvalue :=
  le_minEigenvalue_realBTTBSymbol hf.continuousOn hc

/-- **Upper 2D spectral enclosure**: if `f θ₁ θ₂ ≤ C` on `[-π, π] × [-π, π]` for a continuous
real symbol `f`, then `λ_max(realBTTBSymbol N₁ N₂ f) ≤ C`. -/
theorem maxEigenvalue_realBTTBSymbol_le {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    {C : ℝ}
    (hC : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      f θ₁ θ₂ ≤ C) :
    (isHermitian_realBTTBSymbol N₁ N₂ f).maxEigenvalue ≤ C := by
  have hf_neg : ContinuousOn (Function.uncurry (-f))
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := hf.neg
  have hmin := le_minEigenvalue_realBTTBSymbol (N₁ := N₁) (N₂ := N₂) hf_neg (c := -C)
    fun θ₁ hθ₁ θ₂ hθ₂ ↦ neg_le_neg (hC θ₁ hθ₁ θ₂ hθ₂)
  have hcongr := (isHermitian_realBTTBSymbol N₁ N₂ (-f)).minEigenvalue_congr
    (realBTTBSymbol_neg N₁ N₂ f) (isHermitian_realBTTBSymbol N₁ N₂ f).neg
  rw [hcongr, (isHermitian_realBTTBSymbol N₁ N₂ f).minEigenvalue_neg] at hmin
  linarith

/-- **Upper 2D spectral enclosure for globally continuous symbols**. -/
theorem maxEigenvalue_realBTTBSymbol_le_of_continuous {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {C : ℝ}
    (hC : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      f θ₁ θ₂ ≤ C) :
    (isHermitian_realBTTBSymbol N₁ N₂ f).maxEigenvalue ≤ C :=
  maxEigenvalue_realBTTBSymbol_le hf.continuousOn hC

/-- **Rayleigh lower bound for real 2D BTTB symbols**: `λ_min(realBTTBSymbol N₁ N₂ f) * (w ⬝ᵥ w) ≤
(4π²)⁻¹ ∫_{-π}^π ∫_{-π}^π f(θ₁, θ₂) |P_w(θ₁, θ₂)|² dθ₂ dθ₁`. -/
theorem minEigenvalue_realBTTBSymbol_le_rayleigh {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (w : Fin N₁ × Fin N₂ → ℝ) :
    (isHermitian_realBTTBSymbol N₁ N₂ f).minEigenvalue * (w ⬝ᵥ w) ≤
      (4 * Real.pi ^ 2)⁻¹ *
        ∫ θ₁ in -Real.pi..Real.pi, ∫ θ₂ in -Real.pi..Real.pi,
          f θ₁ θ₂ * ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2 := by
  rw [← dotProduct_mulVec_realBTTBSymbol N₁ N₂ hf w]
  exact (isHermitian_realBTTBSymbol N₁ N₂ f).minEigenvalue_mul_dotProduct_le w

/-- Every nonnegative continuous real symbol on `[-π, π] × [-π, π]` generates a positive
semidefinite 2D BTTB matrix. -/
theorem posSemidef_realBTTBSymbol_of_nonneg {N₁ N₂ : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hnonneg : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ f θ₁ θ₂) :
    (realBTTBSymbol N₁ N₂ f).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_realBTTBSymbol N₁ N₂ f) fun w ↦ ?_
  rw [star_trivial, dotProduct_mulVec_realBTTBSymbol N₁ N₂ hf w]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  exact intervalIntegral.integral_nonneg hpi_le fun θ₁ hθ₁ ↦
    intervalIntegral.integral_nonneg hpi_le fun θ₂ hθ₂ ↦
      mul_nonneg (hnonneg θ₁ hθ₁ θ₂ hθ₂) (sq_nonneg _)

/-- Every globally continuous nonnegative real symbol on `[-π, π] × [-π, π]` generates a positive
semidefinite 2D BTTB matrix. -/
theorem posSemidef_realBTTBSymbol_of_nonneg_of_continuous {N₁ N₂ : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f))
    (hnonneg : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ f θ₁ θ₂) :
    (realBTTBSymbol N₁ N₂ f).PosSemidef :=
  posSemidef_realBTTBSymbol_of_nonneg hf.continuousOn hnonneg

/-- **Loewner monotonicity of 2D BTTB quadratic forms**: if `f₁ θ₁ θ₂ ≤ f₂ θ₁ θ₂` on
`[-π, π] × [-π, π]`, then
`w ⬝ᵥ (realBTTBSymbol N₁ N₂ f₁ *ᵥ w) ≤ w ⬝ᵥ (realBTTBSymbol N₁ N₂ f₂ *ᵥ w)`. -/
theorem dotProduct_mulVec_realBTTBSymbol_mono {N₁ N₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : ContinuousOn (Function.uncurry f₁)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hf₂ : ContinuousOn (Function.uncurry f₂)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hle : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      f₁ θ₁ θ₂ ≤ f₂ θ₁ θ₂)
    (w : Fin N₁ × Fin N₂ → ℝ) :
    w ⬝ᵥ (realBTTBSymbol N₁ N₂ f₁ *ᵥ w) ≤ w ⬝ᵥ (realBTTBSymbol N₁ N₂ f₂ *ᵥ w) := by
  rw [dotProduct_mulVec_realBTTBSymbol N₁ N₂ hf₁ w, dotProduct_mulVec_realBTTBSymbol N₁ N₂ hf₂ w]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  have hpoly : ContinuousOn (fun p : ℝ × ℝ ↦
      ‖trigPoly2D (fun j ↦ (w j : ℂ)) p.1 p.2‖ ^ 2)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ‖trigPoly2D (fun j ↦ (w j : ℂ)) p.1 p.2‖ ^ 2).continuousOn
  exact double_intervalIntegral_mono_on' (hf₁.mul hpoly) (hf₂.mul hpoly)
    fun θ₁ hθ₁ θ₂ hθ₂ ↦ mul_le_mul_of_nonneg_right (hle θ₁ hθ₁ θ₂ hθ₂) (sq_nonneg _)

/-- **Loewner comparison for 2D BTTB matrices**: if `f₁ θ₁ θ₂ ≤ f₂ θ₁ θ₂` on `[-π, π] × [-π, π]`,
then `realBTTBSymbol N₁ N₂ f₂ - realBTTBSymbol N₁ N₂ f₁` is positive semidefinite. -/
theorem posSemidef_sub_realBTTBSymbol_of_le {N₁ N₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : ContinuousOn (Function.uncurry f₁)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hf₂ : ContinuousOn (Function.uncurry f₂)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hle : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      f₁ θ₁ θ₂ ≤ f₂ θ₁ θ₂) :
    (realBTTBSymbol N₁ N₂ f₂ - realBTTBSymbol N₁ N₂ f₁).PosSemidef := by
  rw [← realBTTBSymbol_sub N₁ N₂ hf₂ hf₁]
  exact posSemidef_realBTTBSymbol_of_nonneg (hf₂.sub hf₁) fun θ₁ hθ₁ θ₂ hθ₂ ↦
    sub_nonneg.mpr (hle θ₁ hθ₁ θ₂ hθ₂)

private lemma exists_mem_Ioo_trigPoly_ne_zero_complex {N : ℕ} {w : Fin N → ℂ} (hw : w ≠ 0)
    {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    ∃ θ₀ ∈ Set.Ioo a b, trigPoly w θ₀ ≠ 0 := by
  let P : Polynomial ℂ := ∑ j : Fin N, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)
  have hP_ne : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
    simp only [Pi.zero_apply] at hj₀
    intro hP0
    have hcoeff : P.coeff (j₀ : ℕ) = w j₀ := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ ((Fin.val_inj.ne.mpr hne).symm heq).elim])
        fun hmem ↦ (hmem (Finset.mem_univ j₀)).elim]
      simp
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact hj₀ hcoeff.symm
  have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) (Set.Ioo a b) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hdiff : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      have h1 : (Complex.I * (θ₁ : ℂ)).im = θ₁ := by simp
      have h2 : (Complex.I * (θ₂ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
          θ₂ + (k : ℝ) * (2 * Real.pi) := by
        rw [show (2 * (Real.pi : ℂ) * Complex.I : ℂ) = (((2 * Real.pi : ℝ) : ℂ) * Complex.I) by
          push_cast; ring]
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]; ring
      rw [h1, h2] at him; linarith
    have hlt : |θ₁ - θ₂| < 2 * Real.pi := by
      rw [abs_sub_lt_iff]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, ha, hb]
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      have hge : 2 * Real.pi ≤ |θ₁ - θ₂| := by
        rw [hdiff, abs_mul, abs_of_pos h2pi_pos]
        calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
          _ ≤ |(k : ℝ)| * (2 * Real.pi) := mul_le_mul_of_nonneg_right hk1 h2pi_pos.le
      linarith
    rw [hk0, Int.cast_zero, zero_mul] at hdiff; linarith
  have him_inf : ((fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) '' Set.Ioo a b).Infinite :=
    (Set.Ioo_infinite hab).image hinj
  have hnot_sub : ¬ ((fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) '' Set.Ioo a b ⊆
      (P.roots.toFinset : Set ℂ)) := fun hsub ↦
    him_inf ((P.roots.toFinset.finite_toSet).subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨z, ⟨θ₀, hθ₀, rfl⟩, hz_not⟩ := hnot_sub
  refine ⟨θ₀, hθ₀, ?_⟩
  have hroot : P.eval (Complex.exp (Complex.I * θ₀)) ≠ 0 := fun h0 ↦
    hz_not (by rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]; exact h0)
  have heval : P.eval (Complex.exp (Complex.I * θ₀)) = trigPoly w θ₀ := by
    simp only [P, trigPoly_apply, Polynomial.eval, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← exp_natCast_mul]; congr 2; ring
  rwa [← heval]

private lemma exists_mem_Ioo_trigPoly2D_ne_zero {N₁ N₂ : ℕ} {w : Fin N₁ × Fin N₂ → ℂ}
    (hw : w ≠ 0) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : -Real.pi ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ Real.pi)
    (ha₂ : -Real.pi ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ Real.pi) :
    ∃ θ₁₀ ∈ Set.Ioo a₁ b₁, ∃ θ₂₀ ∈ Set.Ioo a₂ b₂, trigPoly2D w θ₁₀ θ₂₀ ≠ 0 := by
  obtain ⟨⟨j₁₀, j₂₀⟩, hj₀⟩ := Function.ne_iff.mp hw
  simp only [Pi.zero_apply] at hj₀
  have hu_ne : (fun j₂ : Fin N₂ ↦ w (j₁₀, j₂)) ≠ 0 := fun h ↦ hj₀ (congrFun h j₂₀)
  obtain ⟨θ₂₀, hθ₂₀, hpoly₂⟩ := exists_mem_Ioo_trigPoly_ne_zero_complex hu_ne ha₂ hab₂ hb₂
  let v : Fin N₁ → ℂ := fun j₁ ↦ trigPoly (fun j₂ ↦ w (j₁, j₂)) θ₂₀
  have hv_ne : v ≠ 0 := fun h ↦ hpoly₂ (congrFun h j₁₀)
  obtain ⟨θ₁₀, hθ₁₀, hpoly₁⟩ := exists_mem_Ioo_trigPoly_ne_zero_complex hv_ne ha₁ hab₁ hb₁
  refine ⟨θ₁₀, hθ₁₀, θ₂₀, hθ₂₀, ?_⟩
  have hfactor : trigPoly2D w θ₁₀ θ₂₀ = trigPoly v θ₁₀ := by
    rw [trigPoly2D_apply, Fintype.sum_prod_type, trigPoly_apply]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp only [v, trigPoly_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  rwa [hfactor]

/-- **Positive definiteness of nonnegative 2D BTTB symbols** that are strictly positive on a
nonempty open rectangle `(a₁, b₁) × (a₂, b₂) ⊆ [-π, π] × [-π, π]`. -/
theorem posDef_realBTTBSymbol_of_nonneg_of_pos_on_Ioo {N₁ N₂ : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hnonneg : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ f θ₁ θ₂)
    (hpos : ∃ a₁ b₁ a₂ b₂ : ℝ,
      -Real.pi ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ Real.pi ∧
      -Real.pi ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ Real.pi ∧
      ∀ θ₁ ∈ Set.Ioo a₁ b₁, ∀ θ₂ ∈ Set.Ioo a₂ b₂, 0 < f θ₁ θ₂) :
    (realBTTBSymbol N₁ N₂ f).PosDef := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, hfab⟩ := hpos
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_realBTTBSymbol N₁ N₂ f) fun w hw ↦ ?_
  rw [star_trivial, dotProduct_mulVec_realBTTBSymbol N₁ N₂ hf w]
  refine mul_pos (inv_pos.mpr (by positivity)) ?_
  have hwC : (fun j : Fin N₁ × Fin N₂ ↦ (w j : ℂ)) ≠ 0 :=
    fun h ↦ hw (funext fun j ↦ Complex.ofReal_eq_zero.mp (congrFun h j))
  obtain ⟨θ₁₀, hθ₁₀, θ₂₀, hθ₂₀, htrig₀⟩ :=
    exists_mem_Ioo_trigPoly2D_ne_zero hwC ha₁ hab₁ hb₁ ha₂ hab₂ hb₂
  have hnhds : ∀ᶠ p in nhds (θ₁₀, θ₂₀),
      trigPoly2D (fun j ↦ (w j : ℂ)) p.1 p.2 ≠ 0 :=
    (continuous_trigPoly2D_uncurry _).continuousAt.eventually_ne htrig₀
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hnhds
  set c₁ : ℝ := max a₁ (θ₁₀ - r); set d₁ : ℝ := min b₁ (θ₁₀ + r)
  set c₂ : ℝ := max a₂ (θ₂₀ - r); set d₂ : ℝ := min b₂ (θ₂₀ + r)
  have hcd₁ : c₁ < d₁ := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab₁, by linarith [hθ₁₀.1, hr0]⟩, ⟨by linarith [hθ₁₀.2, hr0], by linarith [hr0]⟩⟩
  have hcd₂ : c₂ < d₂ := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab₂, by linarith [hθ₂₀.1, hr0]⟩, ⟨by linarith [hθ₂₀.2, hr0], by linarith [hr0]⟩⟩
  have hc₁a : -Real.pi ≤ c₁ := ha₁.trans (le_max_left _ _)
  have hd₁b : d₁ ≤ Real.pi := (min_le_left _ _).trans hb₁
  have hc₂a : -Real.pi ≤ c₂ := ha₂.trans (le_max_left _ _)
  have hd₂b : d₂ ≤ Real.pi := (min_le_left _ _).trans hb₂
  let G : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦
    f θ₁ θ₂ * ‖trigPoly2D (fun j ↦ (w j : ℂ)) θ₁ θ₂‖ ^ 2
  have hG_cont : ContinuousOn (Function.uncurry G)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    hf.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ‖trigPoly2D (fun j ↦ (w j : ℂ)) p.1 p.2‖ ^ 2).continuousOn
  have hG_pos : ∀ θ₁ ∈ Set.Ioo c₁ d₁, ∀ θ₂ ∈ Set.Ioo c₂ d₂, 0 < G θ₁ θ₂ := fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
    have h1_ab : θ₁ ∈ Set.Ioo a₁ b₁ :=
      ⟨(le_max_left _ _).trans_lt hθ₁.1, hθ₁.2.trans_le (min_le_left _ _)⟩
    have h2_ab : θ₂ ∈ Set.Ioo a₂ b₂ :=
      ⟨(le_max_left _ _).trans_lt hθ₂.1, hθ₂.2.trans_le (min_le_left _ _)⟩
    have hball : (θ₁, θ₂) ∈ Metric.ball (θ₁₀, θ₂₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [(le_max_right a₁ (θ₁₀ - r)).trans_lt hθ₁.1],
        by linarith [hθ₁.2.trans_le (min_le_right b₁ (θ₁₀ + r))]⟩,
        ⟨by linarith [(le_max_right a₂ (θ₂₀ - r)).trans_lt hθ₂.1],
        by linarith [hθ₂.2.trans_le (min_le_right b₂ (θ₂₀ + r))]⟩⟩
    exact mul_pos (hfab θ₁ h1_ab θ₂ h2_ab) (sq_pos_of_pos (norm_pos_iff.mpr (hr hball)))
  have hinner_pos : ∀ θ₁ ∈ Set.Ioo c₁ d₁, 0 < ∫ θ₂ in -Real.pi..Real.pi, G θ₁ θ₂ := fun θ₁ hθ₁ ↦ by
    have hθ₁_Icc : θ₁ ∈ Set.Icc (-Real.pi) Real.pi := ⟨hc₁a.trans hθ₁.1.le, hθ₁.2.le.trans hd₁b⟩
    have hG₁_int := intervalIntegrable_inner_of_continuousOn' hG_cont hθ₁_Icc
    have hsub_uIcc : Set.uIcc c₂ d₂ ⊆ Set.uIcc (-Real.pi) Real.pi := by
      rw [Set.uIcc_of_le hcd₂.le, Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact Set.Icc_subset_Icc hc₂a hd₂b
    have hpos_cd₂ := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hG₁_int.mono_set hsub_uIcc) (hG_pos θ₁ hθ₁) hcd₂
    have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] G θ₁ := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun θ₂ hθ₂ ↦
        mul_nonneg (hnonneg θ₁ hθ₁_Icc θ₂ (Set.Ioc_subset_Icc_self hθ₂)) (sq_nonneg _)
    exact hpos_cd₂.trans_le
      (intervalIntegral.integral_mono_interval hc₂a hcd₂.le hd₂b hnonneg_ae hG₁_int)
  have houter_int := intervalIntegrable_outer_of_continuousOn' hG_cont
  have hsub_uIcc₁ : Set.uIcc c₁ d₁ ⊆ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le hcd₁.le, Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc hc₁a hd₁b
  have hpos_cd₁ := intervalIntegral.intervalIntegral_pos_of_pos_on
    (houter_int.mono_set hsub_uIcc₁) hinner_pos hcd₁
  have hnonneg_outer_ae :
      0 ≤ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
        fun θ₁ ↦ ∫ θ₂ in -Real.pi..Real.pi, G θ₁ θ₂ := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun θ₁ hθ₁ ↦
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ₂ hθ₂ ↦
        mul_nonneg (hnonneg θ₁ (Set.Ioc_subset_Icc_self hθ₁) θ₂ hθ₂) (sq_nonneg _)
  exact hpos_cd₁.trans_le
    (intervalIntegral.integral_mono_interval hc₁a hcd₁.le hd₁b hnonneg_outer_ae houter_int)

/-- **Positive definiteness of continuous nonnegative 2D BTTB symbols** that are strictly
positive at least at one point `(θ₁₀, θ₂₀) ∈ [-π, π] × [-π, π]`. -/
theorem posDef_realBTTBSymbol_of_nonneg_of_continuous_pos {N₁ N₂ : ℕ} {f : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hnonneg : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ f θ₁ θ₂)
    (hpos : ∃ θ₁₀ ∈ Set.Icc (-Real.pi) Real.pi, ∃ θ₂₀ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < f θ₁₀ θ₂₀) :
    (realBTTBSymbol N₁ N₂ f).PosDef := by
  obtain ⟨θ₁₀, hθ₁₀, θ₂₀, hθ₂₀, hf₀⟩ := hpos
  have hnhds : ∀ᶠ p in nhdsWithin (θ₁₀, θ₂₀)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi), 0 < Function.uncurry f p :=
    (hcont (θ₁₀, θ₂₀) ⟨hθ₁₀, hθ₂₀⟩).eventually (Ioi_mem_nhds hf₀)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  set a₁ : ℝ := max (-Real.pi) (θ₁₀ - r); set b₁ : ℝ := min Real.pi (θ₁₀ + r)
  set a₂ : ℝ := max (-Real.pi) (θ₂₀ - r); set b₂ : ℝ := min Real.pi (θ₂₀ + r)
  have hab₁ : a₁ < b₁ := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [hθ₁₀.1, hr0]⟩,
      ⟨by linarith [hθ₁₀.2, hr0], by linarith [hr0]⟩⟩
  have hab₂ : a₂ < b₂ := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [hθ₂₀.1, hr0]⟩,
      ⟨by linarith [hθ₂₀.2, hr0], by linarith [hr0]⟩⟩
  refine posDef_realBTTBSymbol_of_nonneg_of_pos_on_Ioo hcont hnonneg
    ⟨a₁, b₁, a₂, b₂, le_max_left _ _, hab₁, min_le_left _ _,
      le_max_left _ _, hab₂, min_le_left _ _, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  have hmem_ball : (θ₁, θ₂) ∈ Metric.ball (θ₁₀, θ₂₀) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [(le_max_right (-Real.pi) (θ₁₀ - r)).trans_lt hθ₁.1],
      by linarith [hθ₁.2.trans_le (min_le_right Real.pi (θ₁₀ + r))]⟩,
      ⟨by linarith [(le_max_right (-Real.pi) (θ₂₀ - r)).trans_lt hθ₂.1],
      by linarith [hθ₂.2.trans_le (min_le_right Real.pi (θ₂₀ + r))]⟩⟩
  have hmem_box : (θ₁, θ₂) ∈ Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi :=
    ⟨⟨(le_max_left _ _).trans hθ₁.1.le, hθ₁.2.le.trans (min_le_left _ _)⟩,
     ⟨(le_max_left _ _).trans hθ₂.1.le, hθ₂.2.le.trans (min_le_left _ _)⟩⟩
  exact hr ⟨hmem_ball, hmem_box⟩

/-- **Positive definiteness of globally continuous nonnegative 2D BTTB symbols** that are
strictly positive at least at one point of `[-π, π] × [-π, π]`. -/
theorem posDef_realBTTBSymbol_of_nonneg_of_continuous_pos' {N₁ N₂ : ℕ} {f : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry f))
    (hnonneg : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ f θ₁ θ₂)
    (hpos : ∃ θ₁₀ ∈ Set.Icc (-Real.pi) Real.pi, ∃ θ₂₀ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < f θ₁₀ θ₂₀) :
    (realBTTBSymbol N₁ N₂ f).PosDef :=
  posDef_realBTTBSymbol_of_nonneg_of_continuous_pos hcont.continuousOn hnonneg hpos

/-- **2D discrete Laplacian symbol identity**:
`realBTTBSymbol N₁ N₂ (fun θ₁ θ₂ ↦ 2 - cos θ₁ - cos θ₂)` equals
`(1 / 2) • (1 ⊗ₖ realToeplitzSymbol N₂ (4 sin²(·/2)) +
realToeplitzSymbol N₁ (4 sin²(·/2)) ⊗ₖ 1)`. -/
theorem realBTTBSymbol_two_sub_cos_sub_cos (N₁ N₂ : ℕ) :
    realBTTBSymbol N₁ N₂ (fun θ₁ θ₂ ↦ 2 - Real.cos θ₁ - Real.cos θ₂) =
      (1 / 2 : ℝ) •
        ((1 : Matrix (Fin N₁) (Fin N₁) ℝ) ⊗ₖ
          realToeplitzSymbol N₂ (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2) +
        realToeplitzSymbol N₁ (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2) ⊗ₖ
          (1 : Matrix (Fin N₂) (Fin N₂) ℝ)) := by
  let g₁ : ℝ → ℝ → ℝ := fun _ θ₂ ↦ 4 * Real.sin (θ₂ / 2) ^ 2
  let g₂ : ℝ → ℝ → ℝ := fun θ₁ _ ↦ 4 * Real.sin (θ₁ / 2) ^ 2
  have hfn : (fun θ₁ θ₂ : ℝ ↦ 2 - Real.cos θ₁ - Real.cos θ₂) = (1 / 2 : ℝ) • (g₁ + g₂) := by
    ext θ₁ θ₂
    have h1 := Real.sin_sq_eq_half_sub (θ₁ / 2)
    have h2 := Real.sin_sq_eq_half_sub (θ₂ / 2)
    rw [show 2 * (θ₁ / 2) = θ₁ by ring] at h1
    rw [show 2 * (θ₂ / 2) = θ₂ by ring] at h2
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, g₁, g₂]; linarith
  have hg₁_cont : Continuous (Function.uncurry g₁) := by
    change Continuous fun p : ℝ × ℝ ↦ 4 * Real.sin (p.2 / 2) ^ 2; fun_prop
  have hg₂_cont : Continuous (Function.uncurry g₂) := by
    change Continuous fun p : ℝ × ℝ ↦ 4 * Real.sin (p.1 / 2) ^ 2; fun_prop
  rw [hfn, realBTTBSymbol_smul, realBTTBSymbol_add_of_continuous N₁ N₂ hg₁_cont hg₂_cont,
    realBTTBSymbol_snd_eq_one_kronecker_of_continuous N₁ N₂ (by fun_prop),
    realBTTBSymbol_fst_eq_kronecker_one N₁ N₂ (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)]

/-- **Unscaled 2D discrete Laplacian symbol identity**:
`realBTTBSymbol N₁ N₂ (fun θ₁ θ₂ ↦ 4 - 2 cos θ₁ - 2 cos θ₂) = 1 ⊗ₖ L_{N₂} + L_{N₁} ⊗ₖ 1`,
where `L_N = realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)`. -/
theorem realBTTBSymbol_four_sub_two_cos_sub_two_cos (N₁ N₂ : ℕ) :
    realBTTBSymbol N₁ N₂ (fun θ₁ θ₂ ↦ 4 - 2 * Real.cos θ₁ - 2 * Real.cos θ₂) =
      (1 : Matrix (Fin N₁) (Fin N₁) ℝ) ⊗ₖ
        realToeplitzSymbol N₂ (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2) +
      realToeplitzSymbol N₁ (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2) ⊗ₖ
        (1 : Matrix (Fin N₂) (Fin N₂) ℝ) := by
  have hfn : (fun θ₁ θ₂ : ℝ ↦ 4 - 2 * Real.cos θ₁ - 2 * Real.cos θ₂) =
      (2 : ℝ) • fun θ₁ θ₂ ↦ 2 - Real.cos θ₁ - Real.cos θ₂ := by
    ext θ₁ θ₂; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, realBTTBSymbol_smul, realBTTBSymbol_two_sub_cos_sub_cos, smul_smul]; norm_num

/-- The 2D discrete Laplacian BTTB matrix `realBTTBSymbol N₁ N₂ (fun θ₁ θ₂ ↦ 2 - cos θ₁ - cos θ₂)`
is positive definite for all `N₁ N₂ : ℕ`. -/
theorem posDef_realBTTBSymbol_two_sub_cos_sub_cos (N₁ N₂ : ℕ) :
    (realBTTBSymbol N₁ N₂ (fun θ₁ θ₂ ↦ 2 - Real.cos θ₁ - Real.cos θ₂)).PosDef := by
  refine posDef_realBTTBSymbol_of_nonneg_of_continuous_pos' (by fun_prop) ?_ ?_
  · intro θ₁ _ θ₂ _; linarith [Real.cos_le_one θ₁, Real.cos_le_one θ₂]
  · refine ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩,
      Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
    simp [Real.cos_pi]; norm_num

end SpectralEnclosures2D

/-! ### Concrete Non-Separable `Fin 2 × Fin 2` Witnesses -/

section Witnesses2D

private lemma realBTTBSymbol_two_two_cos_add_props (c₀ c₁ : ℝ) (hc₁ : 0 ≤ c₁) :
    let f : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ c₀ + c₁ * Real.cos (θ₁ + θ₂)
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := realBTTBSymbol 2 2 f
    M (0, 0) (0, 0) = c₀ ∧ M (0, 0) (1, 1) = c₁ / 2 ∧ M (0, 1) (1, 0) = 0 ∧
      (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue = c₀ - c₁ / 2 ∧
      (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue = c₀ + c₁ / 2 := by
  dsimp only
  set f : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ c₀ + c₁ * Real.cos (θ₁ + θ₂)
  set M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := realBTTBSymbol 2 2 f
  have hentry : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      M (i₁, i₂) (j₁, j₂) =
        if i₁ = j₁ ∧ i₂ = j₂ then c₀
        else if ((i₁ : ℤ) - (j₁ : ℤ) = 1 ∧ (i₂ : ℤ) - (j₂ : ℤ) = 1) ∨
            ((i₁ : ℤ) - (j₁ : ℤ) = -1 ∧ (i₂ : ℤ) - (j₂ : ℤ) = -1) then c₁ / 2
        else 0 := by
    intro i₁ i₂ j₁ j₂
    simp only [M, f, realBTTBSymbol_apply]
    set k₁ : ℤ := (i₁ : ℤ) - (j₁ : ℤ); set k₂ : ℤ := (i₂ : ℤ) - (j₂ : ℤ)
    rw [show (i₁ : ℝ) - (j₁ : ℝ) = (k₁ : ℝ) by push_cast [k₁]; rfl,
      show (i₂ : ℝ) - (j₂ : ℝ) = (k₂ : ℝ) by push_cast [k₂]; rfl]
    let F₀ : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ c₀ * Real.cos ((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂)
    let F₁ : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦
      (c₁ / 2) * Real.cos (((k₁ + 1 : ℤ) : ℝ) * θ₁ + ((k₂ + 1 : ℤ) : ℝ) * θ₂)
    let F₂ : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦
      (c₁ / 2) * Real.cos (((k₁ - 1 : ℤ) : ℝ) * θ₁ + ((k₂ - 1 : ℤ) : ℝ) * θ₂)
    let F₀₁ : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ F₀ θ₁ θ₂ + F₁ θ₁ θ₂
    have htrig : ∀ θ₁ θ₂ : ℝ,
        (c₀ + c₁ * Real.cos (θ₁ + θ₂)) * Real.cos ((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂) =
          F₀₁ θ₁ θ₂ + F₂ θ₁ θ₂ := fun θ₁ θ₂ ↦ by
      have h4 := Real.cos_add (θ₁ + θ₂) ((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂)
      have h5 := Real.cos_sub (θ₁ + θ₂) ((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂)
      rw [show (θ₁ + θ₂) + ((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂) =
          ((k₁ + 1 : ℤ) : ℝ) * θ₁ + ((k₂ + 1 : ℤ) : ℝ) * θ₂ by push_cast; ring] at h4
      rw [show (θ₁ + θ₂) - ((k₁ : ℝ) * θ₁ + (k₂ : ℝ) * θ₂) =
          -(((k₁ - 1 : ℤ) : ℝ) * θ₁ + ((k₂ - 1 : ℤ) : ℝ) * θ₂) by push_cast; ring,
        Real.cos_neg] at h5
      simp only [F₀₁, F₀, F₁, F₂]
      nlinarith
    have hc0 : Continuous (Function.uncurry F₀) := by
      change Continuous fun p : ℝ × ℝ ↦ c₀ * Real.cos ((k₁ : ℝ) * p.1 + (k₂ : ℝ) * p.2); fun_prop
    have hc1 : Continuous (Function.uncurry F₁) := by
      change Continuous fun p : ℝ × ℝ ↦
        (c₁ / 2) * Real.cos (((k₁ + 1 : ℤ) : ℝ) * p.1 + ((k₂ + 1 : ℤ) : ℝ) * p.2); fun_prop
    have hc01 : Continuous (Function.uncurry F₀₁) := hc0.add hc1
    have hc2 : Continuous (Function.uncurry F₂) := by
      change Continuous fun p : ℝ × ℝ ↦
        (c₁ / 2) * Real.cos (((k₁ - 1 : ℤ) : ℝ) * p.1 + ((k₂ - 1 : ℤ) : ℝ) * p.2); fun_prop
    simp_rw [htrig]
    rw [double_intervalIntegral_add' hc01.continuousOn hc2.continuousOn,
      double_intervalIntegral_add' hc0.continuousOn hc1.continuousOn]
    simp only [F₀, F₁, F₂]
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_add_int_mul_neg_pi_pi']
    have h0_iff : (k₁ = 0 ∧ k₂ = 0) ↔ (i₁ = j₁ ∧ i₂ = j₂) := by
      simp [k₁, k₂, Fin.ext_iff]; omega
    simp only [h0_iff, show (k₁ + 1 = 0 ∧ k₂ + 1 = 0) ↔ (k₁ = -1 ∧ k₂ = -1) by omega,
      show (k₁ - 1 = 0 ∧ k₂ - 1 = 0) ↔ (k₁ = 1 ∧ k₂ = 1) by omega]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [k₁, k₂] <;> field_simp [Real.pi_ne_zero]
  have hquad : ∀ w : Fin 2 × Fin 2 → ℝ,
      w ⬝ᵥ (M *ᵥ w) =
        c₀ * (w (0, 0) ^ 2 + w (0, 1) ^ 2 + w (1, 0) ^ 2 + w (1, 1) ^ 2) +
          c₁ * (w (0, 0) * w (1, 1)) := fun w ↦ by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, hentry]
    norm_num; ring
  have hdot : ∀ w : Fin 2 × Fin 2 → ℝ,
      w ⬝ᵥ w = w (0, 0) ^ 2 + w (0, 1) ^ 2 + w (1, 0) ^ 2 + w (1, 1) ^ 2 := fun w ↦ by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]; ring
  have hmin_ge : c₀ - c₁ / 2 ≤ (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue :=
    le_minEigenvalue_of_forall_mul_dotProduct_le' _ fun w ↦ by
      rw [hquad w, hdot w]
      have hsq : 0 ≤ c₁ * (w (0, 0) + w (1, 1)) ^ 2 := mul_nonneg hc₁ (sq_nonneg _)
      nlinarith
  let v_min : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hmin_le : (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue ≤ c₀ - c₁ / 2 := by
    have hray := (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue_mul_dotProduct_le v_min
    have hd : v_min ⬝ᵥ v_min = 2 := by rw [hdot v_min]; simp only [v_min]; norm_num
    have hq : v_min ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_min) = 2 * (c₀ - c₁ / 2) := by
      change v_min ⬝ᵥ (M *ᵥ v_min) = _; rw [hquad v_min]; simp only [v_min]; norm_num; ring
    change (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue * (v_min ⬝ᵥ v_min) ≤
      v_min ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_min) at hray
    rw [hd, hq] at hray; linarith
  have hmax_le : (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue ≤ c₀ + c₁ / 2 :=
    maxEigenvalue_le_of_forall_dotProduct_le_mul' _ fun w ↦ by
      rw [hquad w, hdot w]
      have hsq : 0 ≤ c₁ * (w (0, 0) - w (1, 1)) ^ 2 := mul_nonneg hc₁ (sq_nonneg _)
      nlinarith
  let v_max : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then 1 else 0
  have hmax_ge : c₀ + c₁ / 2 ≤ (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue := by
    have hray := (isHermitian_realBTTBSymbol 2 2 f).dotProduct_le_maxEigenvalue_mul v_max
    have hd : v_max ⬝ᵥ v_max = 2 := by rw [hdot v_max]; simp only [v_max]; norm_num
    have hq : v_max ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_max) = 2 * (c₀ + c₁ / 2) := by
      change v_max ⬝ᵥ (M *ᵥ v_max) = _; rw [hquad v_max]; simp only [v_max]; norm_num; ring
    change v_max ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_max) ≤
      (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue * (v_max ⬝ᵥ v_max) at hray
    rw [hd, hq] at hray; linarith
  refine ⟨?_, ?_, ?_, le_antisymm hmin_le hmin_ge, le_antisymm hmax_le hmax_ge⟩
  · change M (0, 0) (0, 0) = c₀; rw [hentry 0 0 0 0]; simp
  · change M (0, 0) (1, 1) = c₁ / 2; rw [hentry 0 0 1 1]; simp
  · change M (0, 1) (1, 0) = 0; rw [hentry 0 1 1 0]; simp

/-- **Non-separable positive-definite 2D BTTB witness**: `f(θ₁, θ₂) = 1 + cos(θ₁ + θ₂)` is
nonnegative on `[-π, π] × [-π, π]` with a full line of zeros `θ₁ + θ₂ = ±π`, yet generates a
positive-definite `Fin 2 × Fin 2` BTTB matrix with `minEigenvalue = 1 / 2` and
`maxEigenvalue = 3 / 2`. -/
theorem realBTTBSymbol_two_two_posDef_witness :
    let f : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ 1 + Real.cos (θ₁ + θ₂)
    let A := realBTTBSymbol 2 2 f
    A.PosDef ∧
      A (0, 0) (0, 0) = 1 ∧
      A (0, 0) (1, 1) = 1 / 2 ∧
      A (0, 1) (1, 0) = 0 ∧
      (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue = 1 / 2 ∧
      (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue = 3 / 2 := by
  dsimp only
  obtain ⟨h00, h0011, h0110, hmin, hmax⟩ := realBTTBSymbol_two_two_cos_add_props 1 1 (by norm_num)
  have hmin' :
      (isHermitian_realBTTBSymbol 2 2 fun θ₁ θ₂ ↦ 1 + Real.cos (θ₁ + θ₂)).minEigenvalue =
        1 / 2 := by
    convert hmin using 2 <;> norm_num
  have hmax' :
      (isHermitian_realBTTBSymbol 2 2 fun θ₁ θ₂ ↦ 1 + Real.cos (θ₁ + θ₂)).maxEigenvalue =
        3 / 2 := by
    convert hmax using 2 <;> norm_num
  have hpd : (realBTTBSymbol 2 2 fun θ₁ θ₂ ↦ 1 + Real.cos (θ₁ + θ₂)).PosDef :=
    (isHermitian_realBTTBSymbol 2 2 _).posDef_iff_minEigenvalue_pos.mpr (by linarith [hmin'])
  exact ⟨hpd, by simpa using h00, by simpa using h0011, by simpa using h0110, hmin', hmax'⟩

/-- **Non-separable sign-indefinite 2D BTTB witness**: `f(θ₁, θ₂) = cos(θ₁ + θ₂)` changes sign on
`[-π, π] × [-π, π]` and generates an indefinite `Fin 2 × Fin 2` BTTB matrix with
`minEigenvalue = -1 / 2 < 0` and `¬ A.PosSemidef`. -/
theorem realBTTBSymbol_two_two_indefinite_witness :
    let f : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ Real.cos (θ₁ + θ₂)
    let A := realBTTBSymbol 2 2 f
    A (0, 0) (0, 0) = 0 ∧
      A (0, 0) (1, 1) = 1 / 2 ∧
      (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue = -1 / 2 ∧
      (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue = 1 / 2 ∧
      ¬ A.PosSemidef := by
  dsimp only
  obtain ⟨h00, h0011, -, hmin, hmax⟩ := realBTTBSymbol_two_two_cos_add_props 0 1 (by norm_num)
  have hmin' :
      (isHermitian_realBTTBSymbol 2 2 fun θ₁ θ₂ ↦ Real.cos (θ₁ + θ₂)).minEigenvalue = -1 / 2 := by
    convert hmin using 2 <;> norm_num
  have hmax' :
      (isHermitian_realBTTBSymbol 2 2 fun θ₁ θ₂ ↦ Real.cos (θ₁ + θ₂)).maxEigenvalue = 1 / 2 := by
    convert hmax using 2 <;> norm_num
  have hnot : ¬ (realBTTBSymbol 2 2 fun θ₁ θ₂ ↦ Real.cos (θ₁ + θ₂)).PosSemidef := by
    rw [(isHermitian_realBTTBSymbol 2 2 _).posSemidef_iff_minEigenvalue_nonneg, hmin']
    norm_num
  exact ⟨by simpa using h00, by simpa using h0011, hmin', hmax', hnot⟩

/-- **Constant-symbol 2D attainment witness**: `realBTTBSymbol 2 2 (fun _ _ ↦ 3) = 3 • 1` attains
equality in both 2D spectral enclosure bounds `minEigenvalue = 3 = maxEigenvalue`. -/
theorem realBTTBSymbol_two_two_const_witness :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 3
    let A := realBTTBSymbol 2 2 f
    A = (3 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) ∧
      (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue = 3 ∧
      (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue = 3 := by
  dsimp only
  have hA : realBTTBSymbol 2 2 (fun _ _ ↦ (3 : ℝ)) =
      (3 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :=
    realBTTBSymbol_const 2 2 3
  obtain ⟨-, -, -, hmin, hmax⟩ := realBTTBSymbol_two_two_cos_add_props 3 0 le_rfl
  exact ⟨hA,
    by convert hmin using 2 <;> norm_num,
    by convert hmax using 2 <;> norm_num⟩

/-- **2D discrete Laplacian `Fin 2 × Fin 2` witness**:
`realBTTBSymbol 2 2 (fun θ₁ θ₂ ↦ 2 - cos θ₁ - cos θ₂)` is positive definite with exact extreme
eigenvalues `minEigenvalue = 1` and `maxEigenvalue = 3`. -/
theorem realBTTBSymbol_two_two_laplacian_witness :
    let f : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ 2 - Real.cos θ₁ - Real.cos θ₂
    let A := realBTTBSymbol 2 2 f
    A.PosDef ∧
      (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue = 1 ∧
      (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue = 3 := by
  dsimp only
  set f : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ 2 - Real.cos θ₁ - Real.cos θ₂
  have hquad : ∀ w : Fin 2 × Fin 2 → ℝ,
      w ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ w) =
        2 * (w (0, 0) ^ 2 + w (0, 1) ^ 2 + w (1, 0) ^ 2 + w (1, 1) ^ 2) -
          w (0, 0) * w (0, 1) - w (1, 0) * w (1, 1) -
          w (0, 0) * w (1, 0) - w (0, 1) * w (1, 1) := fun w ↦ by
    rw [realBTTBSymbol_two_sub_cos_sub_cos 2 2]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.one_apply, realToeplitzSymbol_four_mul_sin_sq_half,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, smul_eq_mul]
    norm_num; ring
  have hdot : ∀ w : Fin 2 × Fin 2 → ℝ,
      w ⬝ᵥ w = w (0, 0) ^ 2 + w (0, 1) ^ 2 + w (1, 0) ^ 2 + w (1, 1) ^ 2 := fun w ↦ by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]; ring
  have hmin_ge : 1 ≤ (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue :=
    le_minEigenvalue_of_forall_mul_dotProduct_le' _ fun w ↦ by
      rw [hquad w, hdot w]
      have hsq : 0 ≤ (1 / 2 : ℝ) *
          ((w (0, 0) - w (0, 1)) ^ 2 + (w (1, 0) - w (1, 1)) ^ 2 +
            (w (0, 0) - w (1, 0)) ^ 2 + (w (0, 1) - w (1, 1)) ^ 2) := by positivity
      linarith
  let v_min : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  have hmin_le : (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue ≤ 1 := by
    have hray := (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue_mul_dotProduct_le v_min
    have hd : v_min ⬝ᵥ v_min = 4 := by rw [hdot v_min]; simp only [v_min]; norm_num
    have hq : v_min ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_min) = 4 := by
      rw [hquad v_min]; simp only [v_min]; norm_num
    change (isHermitian_realBTTBSymbol 2 2 f).minEigenvalue * (v_min ⬝ᵥ v_min) ≤
      v_min ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_min) at hray
    rw [hd, hq] at hray; linarith
  have hmax_le : (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue ≤ 3 :=
    maxEigenvalue_le_of_forall_dotProduct_le_mul' _ fun w ↦ by
      rw [hquad w, hdot w]
      have hsq : 0 ≤ (1 / 2 : ℝ) *
          ((w (0, 0) + w (0, 1)) ^ 2 + (w (1, 0) + w (1, 1)) ^ 2 +
            (w (0, 0) + w (1, 0)) ^ 2 + (w (0, 1) + w (1, 1)) ^ 2) := by positivity
      linarith
  let v_max : Fin 2 × Fin 2 → ℝ :=
    fun p ↦ if p = (0, 0) then 1 else if p = (0, 1) then -1 else if p = (1, 0) then -1 else 1
  have hmax_ge : 3 ≤ (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue := by
    have hray := (isHermitian_realBTTBSymbol 2 2 f).dotProduct_le_maxEigenvalue_mul v_max
    have hd : v_max ⬝ᵥ v_max = 4 := by rw [hdot v_max]; simp only [v_max]; norm_num
    have hq : v_max ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_max) = 12 := by
      rw [hquad v_max]; simp only [v_max]; norm_num
    change v_max ⬝ᵥ (realBTTBSymbol 2 2 f *ᵥ v_max) ≤
      (isHermitian_realBTTBSymbol 2 2 f).maxEigenvalue * (v_max ⬝ᵥ v_max) at hray
    rw [hd, hq] at hray; linarith
  exact ⟨posDef_realBTTBSymbol_two_sub_cos_sub_cos 2 2,
    le_antisymm hmin_le hmin_ge, le_antisymm hmax_le hmax_ge⟩

end Witnesses2D

end Matrix
