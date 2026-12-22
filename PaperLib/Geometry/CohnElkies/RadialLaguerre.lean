module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.Fourier.BesselHankel.Eigenfunctions
import PaperLib.Analysis.Fourier.RadialBessel
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Radial Laguerre–Gaussian Schwartz Functions and Fourier Eigenfunctions

Constructs radial polynomial–Gaussian Schwartz functions `SchwartzMap.radialPolyGaussian` on real
inner product spaces, proves the Cohn–Elkies Fourier eigenfunction theorem showing that for every
dimension `n ≥ 1` and degree `k : ℕ` the radial generalized Laguerre–Gaussian function
`x ↦ L_k^{(n / 2 - 1)}(2π ‖x‖²) exp (-π ‖x‖²)` on `EuclideanSpace ℝ (Fin n)` has Fourier transform
eigenvalue `(-1) ^ k`, and develops dual Laguerre polynomial combinations
(`Polynomial.laguerreCombo` and `Polynomial.laguerreDualCombo`) with their scale-`τ₀` Fourier pair.

## Main declarations

* **Dual generalized Laguerre combinations** (`namespace Polynomial`):
  `Polynomial.laguerreCombo`, `Polynomial.laguerreCombo_def`,
  `Polynomial.laguerreDualCombo`, `Polynomial.laguerreDualCombo_def`,
  `Polynomial.map_laguerreCombo`, `Polynomial.map_laguerreDualCombo`,
  `Polynomial.eval_laguerreCombo`, `Polynomial.eval_laguerreDualCombo`,
  `Polynomial.laguerreDualCombo_signed`.
* **Radial polynomial–Gaussian Schwartz functions** (`namespace SchwartzMap`):
  `SchwartzMap.radialPolyGaussian`, `SchwartzMap.radialPolyGaussian_def`,
  `SchwartzMap.radialPolyGaussian_apply`, `SchwartzMap.coe_radialPolyGaussian`,
  `SchwartzMap.radialPolyGaussian_zero`, `SchwartzMap.radialPolyGaussian_add`,
  `SchwartzMap.radialPolyGaussian_C_mul`, `SchwartzMap.radialPolyGaussian_sum`.
* **Laguerre–Gaussian Fourier eigenfunctions and scale-`τ₀` rescaling** (`namespace SchwartzMap`):
  `SchwartzMap.fourier_radialPolyGaussian_genLaguerre`,
  `SchwartzMap.fourier_radialPolyGaussian_laguerreCombo`,
  `SchwartzMap.fourier_radialPolyGaussian_laguerreCombo_rescaled`,
  `SchwartzMap.fourier_radialPolyGaussian_laguerreCombo_rescaled_zero`,
  `SchwartzMap.fourier_radialPolyGaussian_zero_deg`,
  `SchwartzMap.fourier_radialPolyGaussian_one_deg`.

## References

* Nina Zubrilina, *Improved lattice-packing bounds in small dimensions*, arXiv:2610.35830 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped FourierTransform Nat Polynomial Real RealInnerProductSpace SchwartzMap

/-! ### 1. Dual Generalized Laguerre Polynomial Combinations -/

namespace Polynomial

section Algebraic

variable (K : Type*) [Field K] [CharZero K]

/-- Finite linear combination `∑_{k=0}^M c_k L_k^{(α)}(X)` of generalized Laguerre polynomials over
a characteristic-zero field `K`. -/
def laguerreCombo (α : K) (M : ℕ) (c : Fin (M + 1) → K) : K[X] :=
  ∑ k : Fin (M + 1), C (c k) * genLaguerre K α k

/-- Definitional expansion of `Polynomial.laguerreCombo`. -/
theorem laguerreCombo_def (α : K) (M : ℕ) (c : Fin (M + 1) → K) :
    laguerreCombo K α M c = ∑ k : Fin (M + 1), C (c k) * genLaguerre K α k :=
  rfl

/-- Sign-twisted dual linear combination `∑_{k=0}^M (-1) ^ k c_k L_k^{(α)}(X)` of generalized
Laguerre polynomials over a characteristic-zero field `K`. -/
def laguerreDualCombo (α : K) (M : ℕ) (c : Fin (M + 1) → K) : K[X] :=
  ∑ k : Fin (M + 1), C ((-1 : K) ^ (k : ℕ) * c k) * genLaguerre K α k

/-- Definitional expansion of `Polynomial.laguerreDualCombo`. -/
theorem laguerreDualCombo_def (α : K) (M : ℕ) (c : Fin (M + 1) → K) :
    laguerreDualCombo K α M c =
      ∑ k : Fin (M + 1), C ((-1 : K) ^ (k : ℕ) * c k) * genLaguerre K α k :=
  rfl

/-- Pointwise evaluation of `Polynomial.laguerreCombo`. -/
@[simp, grind =]
theorem eval_laguerreCombo (α : K) (M : ℕ) (c : Fin (M + 1) → K) (x : K) :
    (laguerreCombo K α M c).eval x = ∑ k : Fin (M + 1), c k * (genLaguerre K α k).eval x := by
  simp [laguerreCombo_def, eval_finsetSum]

/-- Pointwise evaluation of `Polynomial.laguerreDualCombo`. -/
@[simp, grind =]
theorem eval_laguerreDualCombo (α : K) (M : ℕ) (c : Fin (M + 1) → K) (x : K) :
    (laguerreDualCombo K α M c).eval x =
      ∑ k : Fin (M + 1), (-1 : K) ^ (k : ℕ) * c k * (genLaguerre K α k).eval x := by
  simp [laguerreDualCombo_def, eval_finsetSum]

/-- Involution property of sign twisting: `laguerreDualCombo` applied to `k ↦ (-1) ^ k * c k`
recovers `laguerreCombo K α M c`. -/
@[simp]
theorem laguerreDualCombo_signed (α : K) (M : ℕ) (c : Fin (M + 1) → K) :
    laguerreDualCombo K α M (fun k ↦ (-1 : K) ^ (k : ℕ) * c k) = laguerreCombo K α M c := by
  rw [laguerreDualCombo_def, laguerreCombo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : (-1 : K) ^ (k : ℕ) * (-1 : K) ^ (k : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← mul_assoc, hsq, one_mul]

end Algebraic

/-- Functoriality of `Polynomial.laguerreCombo` under ring homomorphisms between characteristic-zero
fields. -/
@[simp]
theorem map_laguerreCombo {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α : K) (M : ℕ) (c : Fin (M + 1) → K) :
    (laguerreCombo K α M c).map f = laguerreCombo L (f α) M (fun k ↦ f (c k)) := by
  simp [laguerreCombo_def, Polynomial.map_sum]

/-- Functoriality of `Polynomial.laguerreDualCombo` under ring homomorphisms between
characteristic-zero fields. -/
@[simp]
theorem map_laguerreDualCombo {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α : K) (M : ℕ) (c : Fin (M + 1) → K) :
    (laguerreDualCombo K α M c).map f = laguerreDualCombo L (f α) M (fun k ↦ f (c k)) := by
  simp [laguerreDualCombo_def, Polynomial.map_sum]

end Polynomial

/-! ### 2. Radial Polynomial–Gaussian Schwartz Functions -/

namespace SchwartzMap

section RadialPolyGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasTemperateGrowth_eval_mul_norm_sq (p : ℝ[X]) (c : ℝ) :
    Function.HasTemperateGrowth (fun x : E ↦ p.eval (c * ‖x‖ ^ 2)) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro q r hq hr
    simp_rw [Polynomial.eval_add]
    exact hq.add hr
  · intro m b
    simp_rw [Polynomial.eval_monomial]
    exact (Function.HasTemperateGrowth.const b).mul
      (((Function.HasTemperateGrowth.const c).mul (Function.hasTemperateGrowth_norm_sq E)).pow m)

/-- The radial polynomial–Gaussian Schwartz function
`x ↦ p.eval (c * ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2)` on a real inner product space `E` for `0 < a`.
-/
def radialPolyGaussian (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) : 𝓢(E, ℝ) :=
  smulLeftCLM ℝ (fun x : E ↦ p.eval (c * ‖x‖ ^ 2))
    (postcompCLM Complex.reCLM (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)))

/-- Definitional expansion of `SchwartzMap.radialPolyGaussian`. -/
theorem radialPolyGaussian_def (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) p c ha =
      smulLeftCLM ℝ (fun x : E ↦ p.eval (c * ‖x‖ ^ 2))
        (postcompCLM Complex.reCLM (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha))) :=
  rfl

@[simp, grind =]
theorem radialPolyGaussian_apply (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) (x : E) :
    radialPolyGaussian p c ha x = p.eval (c * ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2) := by
  rw [radialPolyGaussian_def, smulLeftCLM_apply_apply (hasTemperateGrowth_eval_mul_norm_sq p c),
    postcompCLM_apply, gaussian_apply, Complex.reCLM_apply, smul_eq_mul]
  congr 1
  have hexp : -(a : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Underlying function of `SchwartzMap.radialPolyGaussian`. -/
theorem coe_radialPolyGaussian (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ((radialPolyGaussian p c ha : 𝓢(E, ℝ)) : E → ℝ) =
      fun x ↦ p.eval (c * ‖x‖ ^ 2) * Real.exp (-a * ‖x‖ ^ 2) :=
  funext (radialPolyGaussian_apply p c ha)

@[simp]
theorem radialPolyGaussian_zero (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) 0 c ha = 0 := by
  ext x
  simp

/-- Additivity of `SchwartzMap.radialPolyGaussian` in the polynomial argument. -/
theorem radialPolyGaussian_add (p q : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (p + q) c ha =
      radialPolyGaussian p c ha + radialPolyGaussian q c ha := by
  ext x
  simp [add_mul]

/-- Scalar linearity of `SchwartzMap.radialPolyGaussian` in the polynomial argument. -/
theorem radialPolyGaussian_C_mul (r : ℝ) (p : ℝ[X]) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    radialPolyGaussian (E := E) (Polynomial.C r * p) c ha = r • radialPolyGaussian p c ha := by
  ext x
  simp [mul_assoc]

/-- Finite-sum linearity of `SchwartzMap.radialPolyGaussian` in the polynomial argument. -/
theorem radialPolyGaussian_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (c : ℝ) {a : ℝ}
    (ha : 0 < a) :
    radialPolyGaussian (E := E) (∑ i ∈ s, f i) c ha =
      ∑ i ∈ s, radialPolyGaussian (f i) c ha := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, radialPolyGaussian_add, ih, Finset.sum_insert hi]

end RadialPolyGaussian

/-! ### 3. Laguerre–Gaussian Fourier Eigenfunction Theorem and Scale-`τ₀` Rescaling -/

section FourierEigenfunctions

private lemma integral_odd_eq_zero {u : ℝ → ℝ} (hu : ∀ t : ℝ, u (-t) = -u t) :
    ∫ t : ℝ, u t = 0 := by
  have h := integral_neg_eq_self u volume
  simp_rw [hu, integral_neg] at h
  linarith

private lemma integral_even_eq_two_mul_Ioi {u : ℝ → ℝ} (hu_int : Integrable u volume)
    (hu_even : ∀ t : ℝ, u (-t) = u t) :
    ∫ t : ℝ, u t = 2 * ∫ r in Ioi (0 : ℝ), u r := by
  have hsplit := integral_add_compl (s := Iio (0 : ℝ)) measurableSet_Iio hu_int
  have hcompl : (Iio (0 : ℝ))ᶜ = Ici (0 : ℝ) := compl_Iio
  have hneg : ∫ t in Iio (0 : ℝ), u t = ∫ r in Ioi (0 : ℝ), u r := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : 0 < r
    · have hnr : -r ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hr
      simp [hr, hnr, hu_even r]
    · have hnr : -r ∉ Iio (0 : ℝ) := fun h ↦ hr (neg_lt_zero.mp h)
      have hr' : r ∉ Ioi (0 : ℝ) := hr
      simp [hr', hnr]
  rw [← hsplit, hcompl, integral_Ici_eq_integral_Ioi, hneg, two_mul]

private lemma laguerreBesselFun_eval_sqrt_two_pi (r_param : ℝ) (k : ℕ) (u : ℝ) :
    MeasureTheory.laguerreBesselFun (2 * r_param - 1) k (Real.sqrt (2 * Real.pi) * u) =
      (Real.sqrt (2 / Real.Gamma r_param) *
        ((-1 : ℝ) ^ k / Real.sqrt (Ring.choose ((k : ℝ) + r_param - 1) k))) *
        ((Polynomial.genLaguerre ℝ (r_param - 1) k).eval (2 * Real.pi * u ^ 2) *
          Real.exp (-Real.pi * u ^ 2)) := by
  have hparam : (2 * r_param - 1 + 1) / 2 = r_param := by ring
  have hsq : (Real.sqrt (2 * Real.pi) * u) ^ 2 = 2 * Real.pi * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [MeasureTheory.laguerreBesselFun_def, hparam, Polynomial.orthonormalLaguerrePoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    one_mul, hsq, show -(2 * Real.pi * u ^ 2) / 2 = -Real.pi * u ^ 2 by ring]
  ring

private lemma laguerreBessel_norm_const_ne_zero {r_param : ℝ} (hr : 0 < r_param) (k : ℕ) :
    Real.sqrt (2 / Real.Gamma r_param) *
      ((-1 : ℝ) ^ k / Real.sqrt (Ring.choose ((k : ℝ) + r_param - 1) k)) ≠ 0 := by
  have hΓ : 0 < Real.Gamma r_param := Real.Gamma_pos_of_pos hr
  have hch : 0 < Ring.choose ((k : ℝ) + r_param - 1) k :=
    Polynomial.ring_choose_add_sub_one_pos hr k
  exact mul_ne_zero (Real.sqrt_pos.mpr (div_pos two_pos hΓ)).ne'
    (div_ne_zero (pow_ne_zero k (by norm_num)) (Real.sqrt_pos.mpr hch).ne')

private lemma fourier_radialPolyGaussian_genLaguerre_finOne (k : ℕ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.genLaguerre ℝ (((1 : ℕ) : ℝ) / 2 - 1) k)
          (2 * Real.pi) Real.pi_pos)) :
        EuclideanSpace ℝ (Fin 1) → ℂ) y =
      (((-1 : ℝ) ^ k *
        (Polynomial.genLaguerre ℝ (((1 : ℕ) : ℝ) / 2 - 1) k).eval (2 * Real.pi * ‖y‖ ^ 2) *
        Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  set L : ℝ[X] := Polynomial.genLaguerre ℝ ((1 : ℝ) / 2 - 1) k
  set g : ℝ → ℝ := fun t ↦ L.eval (2 * Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2)
  let A : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  set y₀ : ℝ := A.symm y
  have hy_eq : A y₀ = y := A.apply_symm_apply y
  have hy_norm : |y₀| = ‖y‖ := by
    rw [← Real.norm_eq_abs, A.symm.norm_map]
  set fS : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    postcompCLM Complex.ofRealCLM (radialPolyGaussian L (2 * Real.pi) Real.pi_pos)
  have hcomp_eq : (fS : EuclideanSpace ℝ (Fin 1) → ℂ) ∘ A = fun t : ℝ ↦ (g t : ℂ) := by
    ext t
    simp only [Function.comp_apply, fS, postcompCLM_apply, Complex.ofRealCLM_apply,
      radialPolyGaussian_apply, A.norm_map, Real.norm_eq_abs, sq_abs, g]
  have hf_fourier : 𝓕 (fS : EuclideanSpace ℝ (Fin 1) → ℂ) y = 𝓕 (fun t : ℝ ↦ (g t : ℂ)) y₀ := by
    rw [← hy_eq, ← Real.fourier_comp_linearIsometry A (fS : EuclideanSpace ℝ (Fin 1) → ℂ) y₀,
      hcomp_eq]
  have hg_int : Integrable g volume := by
    have hg_eq : g = ⇑(radialPolyGaussian (E := ℝ) L (2 * Real.pi) Real.pi_pos) := by
      ext t
      simp [g, Real.norm_eq_abs, sq_abs]
    rw [hg_eq]
    exact (radialPolyGaussian (E := ℝ) L (2 * Real.pi) Real.pi_pos).integrable
  have hcos_int : Integrable (fun t : ℝ ↦ g t * Real.cos (2 * Real.pi * t * y₀)) volume := by
    refine hg_int.norm.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun t : ℝ ↦ g t * Real.sin (2 * Real.pi * t * y₀)) volume := by
    refine hg_int.norm.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hf_real : 𝓕 (fun t : ℝ ↦ (g t : ℂ)) y₀ =
      ((2 * ∫ r in Ioi (0 : ℝ), g r * Real.cos (2 * Real.pi * r * |y₀|) : ℝ) : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * y₀) * Complex.I) • (g t : ℂ)) =
        fun t : ℝ ↦ ((g t * Real.cos (2 * Real.pi * t * y₀) : ℝ) : ℂ) -
          Complex.I * ((g t * Real.sin (2 * Real.pi * t * y₀) : ℝ) : ℂ) := by
      ext t
      rw [smul_eq_mul, Complex.exp_mul_I,
        show ((-2 * Real.pi * t * y₀ : ℝ) : ℂ) = -(2 * Real.pi * t * y₀ : ℝ) by push_cast; ring,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    have hcos_c : Integrable (fun t : ℝ ↦ ((g t * Real.cos (2 * Real.pi * t * y₀) : ℝ) : ℂ))
        volume := Complex.ofRealCLM.integrable_comp hcos_int
    have hsin_c : Integrable
        (fun t : ℝ ↦ Complex.I * ((g t * Real.sin (2 * Real.pi * t * y₀) : ℝ) : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp hsin_int).const_mul Complex.I
    rw [hsplit, integral_sub hcos_c hsin_c, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal]
    have hodd : ∫ t : ℝ, g t * Real.sin (2 * Real.pi * t * y₀) = 0 :=
      integral_odd_eq_zero fun t ↦ by
        dsimp [g]
        rw [even_two.neg_pow, show 2 * Real.pi * (-t) * y₀ = -(2 * Real.pi * t * y₀) by ring,
          Real.sin_neg]
        ring
    have heven : ∫ t : ℝ, g t * Real.cos (2 * Real.pi * t * y₀) =
        2 * ∫ r in Ioi (0 : ℝ), g r * Real.cos (2 * Real.pi * r * |y₀|) := by
      rw [integral_even_eq_two_mul_Ioi hcos_int fun t ↦ by
        dsimp [g]
        rw [even_two.neg_pow, show 2 * Real.pi * (-t) * y₀ = -(2 * Real.pi * t * y₀) by ring,
          Real.cos_neg]]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rcases le_total 0 y₀ with hy0 | hy0
      · rw [abs_of_nonneg hy0]
      · rw [abs_of_nonpos hy0, show 2 * Real.pi * r * (-y₀) = -(2 * Real.pi * r * y₀) by ring,
          Real.cos_neg]
    rw [hodd, Complex.ofReal_zero, mul_zero, sub_zero, heven]
  set s : ℝ := Real.sqrt (2 * Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set ξ : ℝ := s * |y₀|
  have hξ_nn : 0 ≤ ξ := mul_nonneg hs_pos.le (abs_nonneg y₀)
  have hhankel := MeasureTheory.integral_laguerreBesselFun_mul_hankelKernel1D
    (α := 0) (by norm_num) k hξ_nn
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun x : ℝ ↦ MeasureTheory.laguerreBesselFun 0 k x *
      MeasureTheory.hankelKernel1D 0 (x * ξ) * x ^ (0 : ℝ)) 0 hs_pos
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hsub
  rw [← hsub] at hhankel
  set C₀ : ℝ := Real.sqrt (2 / Real.Gamma ((1 : ℝ) / 2)) *
    ((-1 : ℝ) ^ k / Real.sqrt (Ring.choose ((k : ℝ) + (1 : ℝ) / 2 - 1) k))
  have hC₀_ne : C₀ ≠ 0 := laguerreBessel_norm_const_ne_zero (by norm_num) k
  have hlhs_hankel :
      ∫ r in Ioi (0 : ℝ),
          s * (MeasureTheory.laguerreBesselFun 0 k (s * r) *
            MeasureTheory.hankelKernel1D 0 (s * r * ξ) * (s * r) ^ (0 : ℝ)) =
        C₀ * (2 * ∫ r in Ioi (0 : ℝ), g r * Real.cos (2 * Real.pi * r * |y₀|)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hlb := laguerreBesselFun_eval_sqrt_two_pi ((1 : ℝ) / 2) k r
    rw [show 2 * ((1 : ℝ) / 2) - 1 = 0 by norm_num] at hlb
    have hprod : s * r * ξ = 2 * Real.pi * r * |y₀| := by
      dsimp [ξ, s]
      calc Real.sqrt (2 * Real.pi) * r * (Real.sqrt (2 * Real.pi) * |y₀|)
          = Real.sqrt (2 * Real.pi) ^ 2 * r * |y₀| := by ring
        _ = 2 * Real.pi * r * |y₀| := by rw [Real.sq_sqrt (by positivity)]
    have hker := MeasureTheory.hankelKernel1D_zero_param
      (z := 2 * Real.pi * r * |y₀|) (by positivity)
    have hs_mul : s * Real.sqrt (2 / Real.pi) = 2 := by
      dsimp [s]
      rw [← Real.sqrt_mul (by positivity),
        show 2 * Real.pi * (2 / Real.pi) = (2 : ℝ) ^ 2 by field_simp [Real.pi_ne_zero],
        Real.sqrt_sq zero_le_two]
    rw [hlb, hprod, hker, Real.rpow_zero, mul_one]
    dsimp [C₀, g, L]
    calc s * ((Real.sqrt (2 / Real.Gamma ((1 : ℝ) / 2)) *
            ((-1 : ℝ) ^ k / Real.sqrt (Ring.choose ((k : ℝ) + (1 : ℝ) / 2 - 1) k))) *
            ((Polynomial.genLaguerre ℝ ((1 : ℝ) / 2 - 1) k).eval (2 * Real.pi * r ^ 2) *
              Real.exp (-Real.pi * r ^ 2)) *
            (Real.sqrt (2 / Real.pi) * Real.cos (2 * Real.pi * r * |y₀|)))
        = (Real.sqrt (2 / Real.Gamma ((1 : ℝ) / 2)) *
            ((-1 : ℝ) ^ k / Real.sqrt (Ring.choose ((k : ℝ) + (1 : ℝ) / 2 - 1) k))) *
            ((s * Real.sqrt (2 / Real.pi)) *
              (((Polynomial.genLaguerre ℝ ((1 : ℝ) / 2 - 1) k).eval (2 * Real.pi * r ^ 2) *
                Real.exp (-Real.pi * r ^ 2)) * Real.cos (2 * Real.pi * r * |y₀|))) := by ring
      _ = _ := by rw [hs_mul]
  have hrhs_hankel : (-1 : ℝ) ^ k * MeasureTheory.laguerreBesselFun 0 k ξ =
      C₀ * ((-1 : ℝ) ^ k * L.eval (2 * Real.pi * ‖y‖ ^ 2) * Real.exp (-Real.pi * ‖y‖ ^ 2)) := by
    have hlb := laguerreBesselFun_eval_sqrt_two_pi ((1 : ℝ) / 2) k |y₀|
    rw [show 2 * ((1 : ℝ) / 2) - 1 = 0 by norm_num, hy_norm] at hlb
    dsimp [ξ, s, C₀, L] at hlb ⊢
    rw [hy_norm, hlb]
    ring
  rw [hlhs_hankel, hrhs_hankel] at hhankel
  have heval := mul_left_cancel₀ hC₀_ne hhankel
  simp only [Nat.cast_one]
  rw [hf_fourier, hf_real, heval]

private lemma fourier_radialPolyGaussian_genLaguerre_of_two_le_of_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.genLaguerre ℝ ((n : ℝ) / 2 - 1) k)
          (2 * Real.pi) Real.pi_pos)) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((-1 : ℝ) ^ k *
        (Polynomial.genLaguerre ℝ ((n : ℝ) / 2 - 1) k).eval (2 * Real.pi * ‖y‖ ^ 2) *
        Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set L : ℝ[X] := Polynomial.genLaguerre ℝ ((n : ℝ) / 2 - 1) k
  set g : ℝ → ℝ := fun r ↦ L.eval (2 * Real.pi * r ^ 2) * Real.exp (-Real.pi * r ^ 2)
  set fS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    postcompCLM Complex.ofRealCLM (radialPolyGaussian L (2 * Real.pi) Real.pi_pos)
  have hfS_eq : (fS : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (g ‖x‖ : ℂ) := by
    ext x
    simp [fS, g]
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (g ‖x‖ : ℂ)) volume := by
    rw [← hfS_eq]
    exact fS.integrable
  have hrad := MeasureTheory.fourier_radial (g := fun r : ℝ ↦ (g r : ℂ)) hn hg_int hy
  have hrad_real : 𝓕 (fS : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ((2 * Real.pi * ‖y‖ ^ (-(((n : ℝ) - 2) / 2)) *
        ∫ r in Ioi (0 : ℝ),
          g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * Real.pi * r * ‖y‖) *
            r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hfS_eq, hrad]
    have hcast : (fun r : ℝ ↦ (g r : ℂ) *
          (Real.besselJ (((n : ℝ) - 2) / 2) (2 * Real.pi * r * ‖y‖) : ℂ) *
          ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ)) =
        fun r : ℝ ↦ ((g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * Real.pi * r * ‖y‖) *
          r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      ext r; push_cast; ring
    rw [hcast, integral_complex_ofReal, ← Complex.ofReal_mul]
  set α_BH : ℝ := (n : ℝ) - 1
  have hα_BH : -1 < α_BH := by dsimp [α_BH]; linarith
  set s : ℝ := Real.sqrt (2 * Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set ξ : ℝ := s * ‖y‖
  have hξ_pos : 0 < ξ := mul_pos hs_pos hy_pos
  have hhankel := MeasureTheory.integral_laguerreBesselFun_mul_hankelKernel1D hα_BH k hξ_pos.le
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun x : ℝ ↦ MeasureTheory.laguerreBesselFun α_BH k x *
      MeasureTheory.hankelKernel1D α_BH (x * ξ) * x ^ α_BH) 0 hs_pos
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hsub
  rw [← hsub] at hhankel
  set C₀ : ℝ := Real.sqrt (2 / Real.Gamma ((n : ℝ) / 2)) *
    ((-1 : ℝ) ^ k / Real.sqrt (Ring.choose ((k : ℝ) + (n : ℝ) / 2 - 1) k))
  have hC₀_ne : C₀ ≠ 0 := laguerreBessel_norm_const_ne_zero (by linarith) k
  have hlhs_hankel :
      ∫ r in Ioi (0 : ℝ),
          s * (MeasureTheory.laguerreBesselFun α_BH k (s * r) *
            MeasureTheory.hankelKernel1D α_BH (s * r * ξ) * (s * r) ^ α_BH) =
        C₀ * (2 * Real.pi * ‖y‖ ^ (-(((n : ℝ) - 2) / 2)) *
          ∫ r in Ioi (0 : ℝ),
            g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * Real.pi * r * ‖y‖) *
              r ^ ((n : ℝ) / 2)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hlb := laguerreBesselFun_eval_sqrt_two_pi ((n : ℝ) / 2) k r
    rw [show 2 * ((n : ℝ) / 2) - 1 = α_BH by dsimp [α_BH]; ring] at hlb
    have hprod : s * r * ξ = 2 * Real.pi * r * ‖y‖ := by
      dsimp [ξ, s]
      calc Real.sqrt (2 * Real.pi) * r * (Real.sqrt (2 * Real.pi) * ‖y‖)
          = Real.sqrt (2 * Real.pi) ^ 2 * r * ‖y‖ := by ring
        _ = 2 * Real.pi * r * ‖y‖ := by rw [Real.sq_sqrt (by positivity)]
    have hprod_pos : 0 < 2 * Real.pi * r * ‖y‖ := by positivity
    have hker := MeasureTheory.hankelKernel1D_of_ne_zero α_BH hprod_pos.ne'
    have hord1 : -(α_BH - 1) / 2 = -(((n : ℝ) - 2) / 2) := by dsimp [α_BH]; ring
    have hord2 : (α_BH - 1) / 2 = ((n : ℝ) - 2) / 2 := by dsimp [α_BH]; ring
    rw [hord1, hord2] at hker
    have hpow :
        (2 * Real.pi * r * ‖y‖) ^ (-(((n : ℝ) - 2) / 2)) * (s * r) ^ α_BH * s =
          2 * Real.pi * ‖y‖ ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hs_rpow : s ^ α_BH * s = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
        nth_rw 2 [← Real.rpow_one s]
        rw [← Real.rpow_add hs_pos, show α_BH + 1 = (n : ℝ) by dsimp [α_BH]; ring]
        dsimp [s]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2pi_pos.le,
          show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
      rw [Real.mul_rpow (mul_pos h2pi_pos hr).le hy_pos.le,
        Real.mul_rpow h2pi_pos.le hr.le, Real.mul_rpow hs_pos.le hr.le]
      calc ((2 * Real.pi) ^ (-(((n : ℝ) - 2) / 2)) * r ^ (-(((n : ℝ) - 2) / 2)) *
              ‖y‖ ^ (-(((n : ℝ) - 2) / 2))) * (s ^ α_BH * r ^ α_BH) * s
          = ((2 * Real.pi) ^ (-(((n : ℝ) - 2) / 2)) * (s ^ α_BH * s)) *
              ‖y‖ ^ (-(((n : ℝ) - 2) / 2)) *
              (r ^ (-(((n : ℝ) - 2) / 2)) * r ^ α_BH) := by ring
        _ = 2 * Real.pi * ‖y‖ ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) := by
          rw [hs_rpow, ← Real.rpow_add h2pi_pos, ← Real.rpow_add hr,
            show -(((n : ℝ) - 2) / 2) + (n : ℝ) / 2 = 1 by ring, Real.rpow_one,
            show -(((n : ℝ) - 2) / 2) + α_BH = (n : ℝ) / 2 by dsimp [α_BH]; ring]
    rw [hlb, hprod, hker]
    dsimp [C₀, g, L]
    linear_combination C₀ * g r * Real.besselJ (((n : ℝ) - 2) / 2) (2 * Real.pi * r * ‖y‖) * hpow
  have hrhs_hankel : (-1 : ℝ) ^ k * MeasureTheory.laguerreBesselFun α_BH k ξ =
      C₀ * ((-1 : ℝ) ^ k * L.eval (2 * Real.pi * ‖y‖ ^ 2) * Real.exp (-Real.pi * ‖y‖ ^ 2)) := by
    have hlb := laguerreBesselFun_eval_sqrt_two_pi ((n : ℝ) / 2) k ‖y‖
    rw [show 2 * ((n : ℝ) / 2) - 1 = α_BH by dsimp [α_BH]; ring] at hlb
    dsimp [ξ, s, C₀, L] at hlb ⊢
    rw [hlb]
    ring
  rw [hlhs_hankel, hrhs_hankel] at hhankel
  have heval := mul_left_cancel₀ hC₀_ne hhankel
  rw [hrad_real, heval]

/-- **Cohn–Elkies Laguerre–Gaussian Fourier eigenfunction theorem**: for every dimension `n ≥ 1`,
degree `k : ℕ`, and frequency `y : EuclideanSpace ℝ (Fin n)`, the Fourier transform of the radial
generalized Laguerre–Gaussian Schwartz function
`x ↦ L_k^{(n / 2 - 1)}(2π ‖x‖²) * exp (-π ‖x‖²)` equals `(-1) ^ k` times its value at `y`. -/
theorem fourier_radialPolyGaussian_genLaguerre {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.genLaguerre ℝ ((n : ℝ) / 2 - 1) k)
          (2 * Real.pi) Real.pi_pos)) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((-1 : ℝ) ^ k *
        (Polynomial.genLaguerre ℝ ((n : ℝ) / 2 - 1) k).eval (2 * Real.pi * ‖y‖ ^ 2) *
        Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact fourier_radialPolyGaussian_genLaguerre_finOne k y
  · have hn2' : 2 ≤ n := hn2
    by_cases hy : y = 0
    · subst hy
      set L : ℝ[X] := Polynomial.genLaguerre ℝ ((n : ℝ) / 2 - 1) k
      set fS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
        postcompCLM Complex.ofRealCLM (radialPolyGaussian L (2 * Real.pi) Real.pi_pos)
      set rhs : EuclideanSpace ℝ (Fin n) → ℂ := fun z ↦
        (((-1 : ℝ) ^ k * L.eval (2 * Real.pi * ‖z‖ ^ 2) * Real.exp (-Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ)
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      have he₀_ne : e₀ ≠ 0 := by
        intro h0
        have h1 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
        simp [h0] at h1
      let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ ((m : ℝ) + 1)⁻¹ • e₀
      have hseq_ne (m : ℕ) : seq m ≠ 0 :=
        smul_ne_zero (inv_ne_zero (by positivity)) he₀_ne
      have hseq_tend : Tendsto seq atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div ((m : ℝ) + 1)
        simpa only [zero_smul] using hinv.smul_const e₀
      have hlhs_cont : Continuous (𝓕 (fS : EuclideanSpace ℝ (Fin n) → ℂ)) := by
        rw [← fourier_coe fS]
        exact (𝓕 fS).continuous
      have hrhs_cont : Continuous rhs := by
        refine Complex.continuous_ofReal.comp ?_
        exact (continuous_const.mul
          (L.continuous.comp (continuous_const.mul (continuous_norm.pow 2)))).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
      have hlim_lhs : Tendsto (fun m ↦ 𝓕 (fS : EuclideanSpace ℝ (Fin n) → ℂ) (seq m)) atTop
          (𝓝 (𝓕 (fS : EuclideanSpace ℝ (Fin n) → ℂ) 0)) :=
        (hlhs_cont.tendsto 0).comp hseq_tend
      have hlim_rhs : Tendsto (fun m ↦ rhs (seq m)) atTop (𝓝 (rhs 0)) :=
        (hrhs_cont.tendsto 0).comp hseq_tend
      have hcongr : (fun m ↦ 𝓕 (fS : EuclideanSpace ℝ (Fin n) → ℂ) (seq m)) =
          fun m ↦ rhs (seq m) :=
        funext fun m ↦
          fourier_radialPolyGaussian_genLaguerre_of_two_le_of_ne_zero hn2' k (hseq_ne m)
      exact tendsto_nhds_unique hlim_lhs (hcongr ▸ hlim_rhs)
    · exact fourier_radialPolyGaussian_genLaguerre_of_two_le_of_ne_zero hn2' k hy

/-- Canonical-scale (`2π`) Fourier transform of a radial `laguerreCombo` polynomial–Gaussian
Schwartz function on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), yielding the sign-twisted
`laguerreDualCombo` polynomial–Gaussian. -/
theorem fourier_radialPolyGaussian_laguerreCombo {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    (c : Fin (M + 1) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.laguerreCombo ℝ ((n : ℝ) / 2 - 1) M c)
          (2 * Real.pi) Real.pi_pos)) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((Polynomial.laguerreDualCombo ℝ ((n : ℝ) / 2 - 1) M c).eval (2 * Real.pi * ‖y‖ ^ 2) *
        Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  set α : ℝ := (n : ℝ) / 2 - 1
  let T : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (fourierTransformCLM ℝ).comp (postcompCLM Complex.ofRealCLM)
  have hsum_S :
      radialPolyGaussian (E := EuclideanSpace ℝ (Fin n)) (Polynomial.laguerreCombo ℝ α M c)
        (2 * Real.pi) Real.pi_pos =
        ∑ k : Fin (M + 1), c k • radialPolyGaussian (Polynomial.genLaguerre ℝ α k)
          (2 * Real.pi) Real.pi_pos := by
    rw [Polynomial.laguerreCombo_def, radialPolyGaussian_sum]
    refine Finset.sum_congr rfl fun k _ ↦ radialPolyGaussian_C_mul _ _ _ _
  have hT := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ g y) (map_sum T
    (fun k : Fin (M + 1) ↦ c k • radialPolyGaussian (Polynomial.genLaguerre ℝ α k)
      (2 * Real.pi) Real.pi_pos) Finset.univ)
  rw [← hsum_S] at hT
  have hlhs : T (radialPolyGaussian (Polynomial.laguerreCombo ℝ α M c)
      (2 * Real.pi) Real.pi_pos) y =
      𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.laguerreCombo ℝ α M c)
          (2 * Real.pi) Real.pi_pos)) :
        EuclideanSpace ℝ (Fin n) → ℂ) y := rfl
  rw [← hlhs, hT, sum_apply]
  have hterm (k : Fin (M + 1)) :
      T (c k • radialPolyGaussian (Polynomial.genLaguerre ℝ α k)
        (2 * Real.pi) Real.pi_pos) y =
        (((-1 : ℝ) ^ (k : ℕ) * c k *
          (Polynomial.genLaguerre ℝ α k).eval (2 * Real.pi * ‖y‖ ^ 2) *
          Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
    have hk : T (radialPolyGaussian (Polynomial.genLaguerre ℝ α k)
        (2 * Real.pi) Real.pi_pos) y =
        (((-1 : ℝ) ^ (k : ℕ) *
          (Polynomial.genLaguerre ℝ α k).eval (2 * Real.pi * ‖y‖ ^ 2) *
          Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) :=
      fourier_radialPolyGaussian_genLaguerre hn (k : ℕ) y
    rw [map_smul, smul_apply, Complex.real_smul, hk]
    push_cast
    ring
  simp_rw [hterm, ← Complex.ofReal_sum, Polynomial.eval_laguerreDualCombo, Finset.sum_mul]

/-- **Scale-`τ₀` rescaled radial Laguerre–Gaussian Fourier pair**: for `n ≥ 1`, `0 < τ₀`, and
coefficients `c : Fin (M + 1) → ℝ`, the radial Schwartz function
`h(x) = p(τ₀ ‖x‖²) exp (-τ₀ ‖x‖² / 2)` built from `p = laguerreCombo ℝ (n / 2 - 1) M c` has Fourier
transform `(2π / τ₀) ^ (n / 2) * q(4π² / τ₀ * ‖y‖²) * exp (-2π² / τ₀ * ‖y‖²)` where
`q = laguerreDualCombo ℝ (n / 2 - 1) M c`. -/
theorem fourier_radialPolyGaussian_laguerreCombo_rescaled {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    (c : Fin (M + 1) → ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.laguerreCombo ℝ ((n : ℝ) / 2 - 1) M c)
          τ₀ (half_pos hτ₀))) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((2 * Real.pi / τ₀) ^ ((n : ℝ) / 2) *
        (Polynomial.laguerreDualCombo ℝ ((n : ℝ) / 2 - 1) M c).eval
          (4 * Real.pi ^ 2 / τ₀ * ‖y‖ ^ 2) *
        Real.exp (-2 * Real.pi ^ 2 / τ₀ * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  set α : ℝ := (n : ℝ) / 2 - 1
  set p : ℝ[X] := Polynomial.laguerreCombo ℝ α M c
  set f_std : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    postcompCLM Complex.ofRealCLM (radialPolyGaussian p (2 * Real.pi) Real.pi_pos)
  set lam : ℝ := Real.sqrt (τ₀ / (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hτ₀ h2pi)
  have hlam_sq : lam ^ 2 = τ₀ / (2 * Real.pi) := Real.sq_sqrt (div_pos hτ₀ h2pi).le
  have hdil :
      ((postcompCLM Complex.ofRealCLM (radialPolyGaussian p τ₀ (half_pos hτ₀))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ (f_std : EuclideanSpace ℝ (Fin n) → ℂ) (lam • x) := by
    ext x
    simp only [f_std, postcompCLM_apply, Complex.ofRealCLM_apply, radialPolyGaussian_apply,
      norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow, hlam_sq]
    congr 1
    have h1 : 2 * Real.pi * (τ₀ / (2 * Real.pi) * ‖x‖ ^ 2) = τ₀ * ‖x‖ ^ 2 := by
      field_simp [h2pi.ne']
    have h2 : -Real.pi * (τ₀ / (2 * Real.pi) * ‖x‖ ^ 2) = -(τ₀ / 2) * ‖x‖ ^ 2 := by
      field_simp [Real.pi_ne_zero]
    rw [h1, h2]
  rw [hdil, TauCeti.fourier_comp_smul (f_std : EuclideanSpace ℝ (Fin n) → ℂ) lam y,
    finrank_euclideanSpace_fin, fourier_radialPolyGaussian_laguerreCombo hn M c (lam⁻¹ • y)]
  have hscale : |lam ^ n|⁻¹ = (2 * Real.pi / τ₀) ^ ((n : ℝ) / 2) := by
    rw [abs_of_pos (pow_pos hlam_pos n), ← inv_pow]
    have hinv_lam : lam⁻¹ = (2 * Real.pi / τ₀) ^ ((1 : ℝ) / 2) := by
      dsimp [lam]
      rw [Real.sqrt_div hτ₀.le, inv_div, ← Real.sqrt_div h2pi.le, Real.sqrt_eq_rpow]
    rw [hinv_lam, ← Real.rpow_natCast _ n, ← Real.rpow_mul (div_nonneg h2pi.le hτ₀.le),
      show ((1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) / 2 by ring]
  have hnorm_inv : ‖lam⁻¹ • y‖ ^ 2 = (2 * Real.pi / τ₀) * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), mul_pow, inv_pow, hlam_sq,
      inv_div]
  have harg1 : 2 * Real.pi * ‖lam⁻¹ • y‖ ^ 2 = 4 * Real.pi ^ 2 / τ₀ * ‖y‖ ^ 2 := by
    rw [hnorm_inv]
    ring
  have harg2 : -Real.pi * ‖lam⁻¹ • y‖ ^ 2 = -2 * Real.pi ^ 2 / τ₀ * ‖y‖ ^ 2 := by
    rw [hnorm_inv]
    ring
  rw [hscale, harg1, harg2, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  ring

/-- Evaluation at the origin `y = 0` of the scale-`τ₀` rescaled radial Laguerre–Gaussian Fourier
transform (`n ≥ 1`, `0 < τ₀`): `𝓕 h 0 = (2π / τ₀) ^ (n / 2) * q(0)`. -/
theorem fourier_radialPolyGaussian_laguerreCombo_rescaled_zero {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    (c : Fin (M + 1) → ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.laguerreCombo ℝ ((n : ℝ) / 2 - 1) M c)
          τ₀ (half_pos hτ₀))) :
        EuclideanSpace ℝ (Fin n) → ℂ) 0 =
      (((2 * Real.pi / τ₀) ^ ((n : ℝ) / 2) *
        (Polynomial.laguerreDualCombo ℝ ((n : ℝ) / 2 - 1) M c).eval 0 : ℝ) : ℂ) := by
  rw [fourier_radialPolyGaussian_laguerreCombo_rescaled hn M c hτ₀ 0]
  simp

/-- Degree-`0` benchmark of `fourier_radialPolyGaussian_genLaguerre`: the canonical Gaussian
`x ↦ exp (-π ‖x‖²)` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) is fixed (`eigenvalue = 1`) under the
Fourier transform. -/
theorem fourier_radialPolyGaussian_zero_deg {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian 1 (2 * Real.pi) Real.pi_pos)) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) := by
  have h := fourier_radialPolyGaussian_genLaguerre hn 0 y
  simpa using h

/-- Degree-`1` benchmark of `fourier_radialPolyGaussian_genLaguerre`: for `n ≥ 1`, the radial
Schwartz function `x ↦ (n / 2 - 2π ‖x‖²) * exp (-π ‖x‖²)` on `EuclideanSpace ℝ (Fin n)` has Fourier
transform eigenvalue `-1`, i.e., `y ↦ (2π ‖y‖² - n / 2) * exp (-π ‖y‖²)`. -/
theorem fourier_radialPolyGaussian_one_deg {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((postcompCLM Complex.ofRealCLM
        (radialPolyGaussian (Polynomial.C ((n : ℝ) / 2) - Polynomial.X)
          (2 * Real.pi) Real.pi_pos)) :
        EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((2 * Real.pi * ‖y‖ ^ 2 - (n : ℝ) / 2) * Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  have hL1 : Polynomial.genLaguerre ℝ ((n : ℝ) / 2 - 1) 1 =
      Polynomial.C ((n : ℝ) / 2) - Polynomial.X := by
    rw [Polynomial.genLaguerre_one, show (n : ℝ) / 2 - 1 + 1 = (n : ℝ) / 2 by ring]
  have h := fourier_radialPolyGaussian_genLaguerre hn 1 y
  rw [hL1] at h
  rw [h]
  simp only [pow_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  ring

end FourierEigenfunctions

end SchwartzMap

end
