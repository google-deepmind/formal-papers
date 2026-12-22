module

public import PaperLib.Probability.RandomMatrixUniversality.DysonContour
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Biorthogonality, Fredholm Expansion, and Gauge Invariance for the Johansson Kernel

Under standard Lean axioms, derivation of the biorthogonal identities, principal-minor Fredholm
expansion, and
exponential gauge invariance for the finite-`N` Johansson / Brézin--Hikami determinantal kernel
defined in `PaperLib.Probability.RandomMatrixUniversality.DysonContour`.

## Main declarations

* `ProbabilityTheory.integral_gaussianHeatKernel_mul_johanssonDualPoly`: biorthogonality of
  shifted Gaussian heat kernels and Lagrange dual polynomials.
* `ProbabilityTheory.det_indicator_Iic_div_vandermonde_eq_fredholm`: exact algebraic reduction
  from the `N × N` indicator-moment determinant ratio to the finite-`N` Fredholm expansion.
* `ProbabilityTheory.det_gauge_johanssonKernel`: exponential gauge invariance of every `k × k`
  determinant of `johanssonKernel`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace ProbabilityTheory

/-! ### Biorthogonality, Principal-Minor Fredholm Expansion, and Gauge Invariance -/

private lemma integrable_gaussianHeatKernel_mul_one_add_abs_pow {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : 0 < N) (m : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianHeatKernel t N x * (1 + |x|) ^ m) volume := by
  have hb : 0 < (N : ℝ) / (2 * t) := div_pos (Nat.cast_pos.mpr hN) (by positivity)
  have h := (integrable_one_add_abs_pow_mul_exp_neg_mul_sq hb m).const_mul
    (Real.sqrt (2 * Real.pi * t / N))⁻¹
  exact h.congr (ae_of_all _ fun x ↦ by dsimp only; rw [gaussianHeatKernel_def]; ring_nf)

private lemma integrable_gaussianHeatKernel_mul_poly {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (m : ℕ) (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ) (hC : ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x|) ^ m) :
    Integrable (fun x : ℝ ↦ (gaussianHeatKernel t N x : ℂ) * f x) volume := by
  refine ((integrable_gaussianHeatKernel_mul_one_add_abs_pow ht hN m).const_mul C).mono'
    ((Complex.continuous_ofReal.comp (continuous_gaussianHeatKernel t N)).mul
      hf).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianHeatKernel_nonneg t N x)]
  exact (mul_le_mul_of_nonneg_left (hC x) (gaussianHeatKernel_nonneg t N x)).trans_eq (by ring)

private lemma norm_add_I_pow_le (k : ℕ) (x y : ℝ) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ k‖ ≤ (1 + |x|) ^ k * (1 + |y|) ^ k := by
  have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ (1 + |x|) * (1 + |y|) := by
    calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp [Complex.norm_real]
      _ ≤ (1 + |x|) * (1 + |y|) := by nlinarith [abs_nonneg x, abs_nonneg y]
  rw [norm_pow, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm k

private lemma integrable_gaussianHeatKernel_prod_add_I_pow {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : 0 < N) (d : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ (gaussianHeatKernel t N p.1 : ℂ) *
        (gaussianHeatKernel t N p.2 : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ d)
      (volume.prod volume) := by
  refine ((integrable_gaussianHeatKernel_mul_one_add_abs_pow ht hN d).mul_prod
    (integrable_gaussianHeatKernel_mul_one_add_abs_pow ht hN d)).mono' ?_
    (ae_of_all _ fun p ↦ ?_)
  · exact ((((Complex.continuous_ofReal.comp (continuous_gaussianHeatKernel t N)).comp
      continuous_fst).mul ((Complex.continuous_ofReal.comp
      (continuous_gaussianHeatKernel t N)).comp continuous_snd)).mul
      (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (gaussianHeatKernel_nonneg t N p.1),
      Real.norm_of_nonneg (gaussianHeatKernel_nonneg t N p.2)]
    exact (mul_le_mul_of_nonneg_left (norm_add_I_pow_le d p.1 p.2)
      (mul_nonneg (gaussianHeatKernel_nonneg t N p.1)
        (gaussianHeatKernel_nonneg t N p.2))).trans_eq (by ring)

private lemma integral_gaussianHeatKernel_mul_add_I_pow {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (d : ℕ) :
    ∫ x : ℝ, (gaussianHeatKernel t N x : ℂ) *
        (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ d) =
      if d = 0 then 1 else 0 := by
  cases d with
  | zero =>
    have h1 : ∫ x : ℝ, (gaussianHeatKernel t N x : ℂ) = 1 := by
      rw [integral_complex_ofReal, integral_gaussianHeatKernel ht hN, Complex.ofReal_one]
    simp [h1]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    let g : ℂ → ℂ := fun z ↦
      (gaussianHeatKernel t N z.re : ℂ) * (gaussianHeatKernel t N z.im : ℂ) * z ^ (m + 1)
    have htoC : ∫ x : ℝ, (gaussianHeatKernel t N x : ℂ) *
          (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (m + 1)) =
        ∫ z : ℂ, g z := by
      have hprod :=
        (integral_prod _ (integrable_gaussianHeatKernel_prod_add_I_pow ht hN (m + 1))).symm
      rw [← Measure.volume_eq_prod] at hprod
      have hcomp := (Complex.volume_preserving_equiv_real_prod.integral_comp'
        (f := Complex.measurableEquivRealProd)
        (g := fun p : ℝ × ℝ ↦ (gaussianHeatKernel t N p.1 : ℂ) *
          (gaussianHeatKernel t N p.2 : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ (m + 1)))
      have hlhs : ∫ x : ℝ, (gaussianHeatKernel t N x : ℂ) *
            (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (m + 1)) =
          ∫ x : ℝ, ∫ y : ℝ, (gaussianHeatKernel t N x : ℂ) *
            (gaussianHeatKernel t N y : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (m + 1) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by ring))
      rw [hlhs, hprod, ← hcomp]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        simp [g, Complex.measurableEquivRealProd_apply, Complex.re_add_im])
    let rotW : ℂ := Complex.exp (Complex.I * ((Real.pi / (m + 1 : ℝ) : ℝ) : ℂ))
    have hω_norm : ‖rotW‖ = 1 := by
      dsimp only [rotW]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hω_pow : rotW ^ (m + 1) = -1 := by
      rw [← exp_natCast_mul]
      have harg : ((m + 1 : ℕ) : ℂ) * (Complex.I * ((Real.pi / (m + 1 : ℝ) : ℝ) : ℂ)) =
          (Real.pi : ℂ) * Complex.I := by
        have hm0 : ((m + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        push_cast; field_simp [hm0]
      rw [harg, Complex.exp_pi_mul_I]
    let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toLinearEquiv :=
          { toFun := fun z ↦ rotW * z
            invFun := fun z ↦ rotW⁻¹ * z
            map_add' := fun z w ↦ mul_add _ _ _
            map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring
            left_inv := fun z ↦ by
              have hne : rotW ≠ 0 := by rw [← norm_ne_zero_iff, hω_norm]; exact one_ne_zero
              simp [← mul_assoc, inv_mul_cancel₀ hne]
            right_inv := fun z ↦ by
              have hne : rotW ≠ 0 := by rw [← norm_ne_zero_iff, hω_norm]; exact one_ne_zero
              simp [← mul_assoc, mul_inv_cancel₀ hne] }
        norm_map' := fun z ↦ by simp [hω_norm] }
    have hrot : ∫ z : ℂ, g (rot z) = ∫ z : ℂ, g z :=
      rot.measurePreserving.integral_comp' (f := rot.toHomeomorph.toMeasurableEquiv) g
    have hneg : ∀ z : ℂ, g (rot z) = -g z := fun z ↦ by
      have hsq : (rotW * z).re ^ 2 + (rotW * z).im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        have h1 : Complex.normSq (rotW * z) = Complex.normSq z := by
          rw [map_mul, Complex.normSq_eq_norm_sq, hω_norm, one_pow, one_mul]
        simpa [Complex.normSq_apply, sq] using h1
      have hgauss : gaussianHeatKernel t N (rotW * z).re * gaussianHeatKernel t N (rotW * z).im =
          gaussianHeatKernel t N z.re * gaussianHeatKernel t N z.im := by
        simp only [gaussianHeatKernel_def]
        calc (Real.sqrt (2 * Real.pi * t / N))⁻¹ *
                Real.exp (-(N : ℝ) * (rotW * z).re ^ 2 / (2 * t)) *
              ((Real.sqrt (2 * Real.pi * t / N))⁻¹ *
                Real.exp (-(N : ℝ) * (rotW * z).im ^ 2 / (2 * t)))
            = (Real.sqrt (2 * Real.pi * t / N))⁻¹ ^ 2 *
                (Real.exp (-(N : ℝ) * (rotW * z).re ^ 2 / (2 * t)) *
                  Real.exp (-(N : ℝ) * (rotW * z).im ^ 2 / (2 * t))) := by ring
          _ = (Real.sqrt (2 * Real.pi * t / N))⁻¹ ^ 2 *
                (Real.exp (-(N : ℝ) * z.re ^ 2 / (2 * t)) *
                  Real.exp (-(N : ℝ) * z.im ^ 2 / (2 * t))) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2; linear_combination (-(N : ℝ) / (2 * t)) * hsq
          _ = _ := by ring
      change (gaussianHeatKernel t N (rotW * z).re : ℂ) *
          (gaussianHeatKernel t N (rotW * z).im : ℂ) * (rotW * z) ^ (m + 1) = -g z
      rw [← Complex.ofReal_mul, hgauss, Complex.ofReal_mul, mul_pow, hω_pow]; dsimp only [g]; ring
    simp_rw [hneg, integral_neg] at hrot
    rw [htoC]
    have h2 : (2 : ℂ) * ∫ z : ℂ, g z = 0 := by linear_combination -hrot
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Biorthogonality** of the shifted Gaussian heat kernels `p_t(x - a_k)` and the Lagrange dual
polynomials `q_j(x) = johanssonDualPoly t a j x`. -/
theorem integral_gaussianHeatKernel_mul_johanssonDualPoly {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {a : Fin N → ℝ} (ha : Function.Injective a) (k j : Fin N) :
    ∫ x : ℝ, gaussianHeatKernel t N (x - a k) * johanssonDualPoly t a j x =
      if k = j then 1 else 0 := by
  let P : Polynomial ℂ := ∏ m ∈ Finset.univ.erase j,
    Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (a m : ℂ))
  have hP (w : ℂ) : P.eval w =
      ∏ m ∈ Finset.univ.erase j, ((w - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) := by
    simp [P, Polynomial.eval_prod, div_eq_inv_mul]
  let Q : Polynomial ℂ := P.comp (Polynomial.C (a k : ℂ) + Polynomial.X)
  have hQ0 : Q.coeff 0 = if k = j then 1 else 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, add_zero, hP]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]
      exact Finset.prod_eq_one fun m hm ↦ div_self (sub_ne_zero.mpr
        (Complex.ofReal_injective.ne (ha.ne (Finset.ne_of_mem_erase hm).symm)))
    · simp only [hkj, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) (by simp)
  have hC_eq : ((∫ x : ℝ, gaussianHeatKernel t N (x - a k) * johanssonDualPoly t a j x : ℝ) : ℂ) =
      if k = j then 1 else 0 := by
    rw [← integral_complex_ofReal]
    have hshift :
        ∫ x : ℝ, ((gaussianHeatKernel t N (x - a k) * johanssonDualPoly t a j x : ℝ) : ℂ) =
        ∫ x : ℝ, (gaussianHeatKernel t N x : ℂ) *
          (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * Q.eval ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      have h0 := (integral_add_right_eq_self (μ := volume) (fun x : ℝ ↦
        ((gaussianHeatKernel t N (x - a k) * johanssonDualPoly t a j x : ℝ) : ℂ)) (a k)).symm
      refine h0.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only
      rw [Complex.ofReal_mul, add_sub_cancel_right,
        johanssonDualPoly_eq_complex ht hN a j (x + a k)]
      congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← hP, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      congr 2; push_cast; ring
    have hinner_int (d : ℕ) (x : ℝ) : Integrable (fun y : ℝ ↦
        (gaussianHeatKernel t N y : ℂ) *
          (Q.coeff d * ((x : ℂ) + (y : ℂ) * Complex.I) ^ d)) volume :=
      integrable_gaussianHeatKernel_mul_poly ht hN d _ (by fun_prop)
        (‖Q.coeff d‖ * (1 + |x|) ^ d) fun y ↦ by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (norm_add_I_pow_le d x y) (norm_nonneg _)).trans_eq
          (by ring)
    have houter_int (d : ℕ) : Integrable (fun x : ℝ ↦ (gaussianHeatKernel t N x : ℂ) *
        (Q.coeff d * ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
          ((x : ℂ) + (y : ℂ) * Complex.I) ^ d)) volume := by
      have h0 : Integrable (fun x : ℝ ↦ (gaussianHeatKernel t N x : ℂ) *
          ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
            ((x : ℂ) + (y : ℂ) * Complex.I) ^ d) volume := by
        simpa [integral_const_mul, mul_assoc] using
          (integrable_gaussianHeatKernel_prod_add_I_pow ht hN d).integral_prod_left
      exact (h0.const_mul (Q.coeff d)).congr (ae_of_all _ fun x ↦ by ring)
    rw [hshift]
    have hexpand (x : ℝ) :
        (gaussianHeatKernel t N x : ℂ) *
          (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * Q.eval ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∑ d ∈ Finset.range (Q.natDegree + 1), (gaussianHeatKernel t N x : ℂ) *
          (Q.coeff d * ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
            ((x : ℂ) + (y : ℂ) * Complex.I) ^ d) := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [integral_finsetSum _ fun d _ ↦ hinner_int d x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun d _ ↦ houter_int d]
    have hsum : ∑ d ∈ Finset.range (Q.natDegree + 1),
          ∫ x : ℝ, (gaussianHeatKernel t N x : ℂ) *
            (Q.coeff d * ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I) ^ d) =
        ∑ d ∈ Finset.range (Q.natDegree + 1), Q.coeff d * (if d = 0 then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← integral_gaussianHeatKernel_mul_add_I_pow ht hN d, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hsum, Finset.sum_eq_single 0 (fun d _ hd ↦ by simp [hd]) (by simp)]
    simp [hQ0]
  have hre := congr_arg Complex.re hC_eq
  rw [Complex.ofReal_re] at hre
  simpa only [apply_ite Complex.re, Complex.one_re, Complex.zero_re] using hre

private lemma johanssonDualPoly_eq_sum_pow {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    (a : Fin N → ℝ) :
    ∃ C : Matrix (Fin N) (Fin N) ℝ, ∀ j : Fin N, ∀ v : ℝ,
      johanssonDualPoly t a j v = ∑ m : Fin N, C j m * v ^ (m : ℕ) := by
  let P (j : Fin N) : Polynomial ℂ := ∏ m ∈ Finset.univ.erase j,
    Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (a m : ℂ))
  have hP (j : Fin N) (w : ℂ) : (P j).eval w =
      ∏ m ∈ Finset.univ.erase j, ((w - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) := by
    simp [P, Polynomial.eval_prod, div_eq_inv_mul]
  have hdeg (j : Fin N) : (P j).natDegree < N := by
    have hle : (P j).natDegree ≤ ∑ m ∈ Finset.univ.erase j,
        (Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) *
          (Polynomial.X - Polynomial.C (a m : ℂ))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h1 : ∀ m ∈ Finset.univ.erase j,
        (Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) *
          (Polynomial.X - Polynomial.C (a m : ℂ))).natDegree ≤ 1 := fun m _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
    have hcard : (Finset.univ.erase j).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hsum1 : ∑ m ∈ Finset.univ.erase j,
        (Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) *
          (Polynomial.X - Polynomial.C (a m : ℂ))).natDegree ≤ N - 1 :=
      (Finset.sum_le_sum h1).trans (by simp [hcard])
    have := hle.trans hsum1; omega
  let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j m ↦
    (∑ k : Fin N, (P j).coeff (k : ℕ) * (((k : ℕ).choose (m : ℕ) : ℕ) : ℂ) *
      ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * ((y : ℂ) * Complex.I) ^ ((k : ℕ) - (m : ℕ))).re
  refine ⟨C, fun j v ↦ ?_⟩
  have hC_eq : ((johanssonDualPoly t a j v : ℝ) : ℂ) =
      ∑ m : Fin N, (∑ k : Fin N, (P j).coeff (k : ℕ) * (((k : ℕ).choose (m : ℕ) : ℕ) : ℂ) *
        ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
          ((y : ℂ) * Complex.I) ^ ((k : ℕ) - (m : ℕ))) * (v : ℂ) ^ (m : ℕ) := by
    rw [johanssonDualPoly_eq_complex ht hN a j v]
    have hpoly (y : ℝ) :
        ∏ m ∈ Finset.univ.erase j,
          (((v : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) =
        ∑ k : Fin N, ∑ m : Fin N, (P j).coeff (k : ℕ) * (((k : ℕ).choose (m : ℕ) : ℕ) : ℂ) *
          ((y : ℂ) * Complex.I) ^ ((k : ℕ) - (m : ℕ)) * (v : ℂ) ^ (m : ℕ) := by
      rw [← hP j, Polynomial.eval_eq_sum_range' (hdeg j), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_pow, Finset.mul_sum]
      have hsub : ∑ x ∈ Finset.range ((k : ℕ) + 1), (P j).coeff (k : ℕ) *
            ((v : ℂ) ^ x * ((y : ℂ) * Complex.I) ^ ((k : ℕ) - x) *
              (((k : ℕ).choose x : ℕ) : ℂ)) =
          ∑ x ∈ Finset.range N, (P j).coeff (k : ℕ) *
            ((v : ℂ) ^ x * ((y : ℂ) * Complex.I) ^ ((k : ℕ) - x) *
              (((k : ℕ).choose x : ℕ) : ℂ)) := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.isLt)) fun x _ hx ↦ ?_
        rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hx
        simp [Nat.choose_eq_zero_of_lt hx]
      rw [hsub, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    have hint_km (k m : Fin N) : Integrable (fun y : ℝ ↦ (gaussianHeatKernel t N y : ℂ) *
        ((P j).coeff (k : ℕ) * (((k : ℕ).choose (m : ℕ) : ℕ) : ℂ) *
          ((y : ℂ) * Complex.I) ^ ((k : ℕ) - (m : ℕ)) * (v : ℂ) ^ (m : ℕ))) volume :=
      integrable_gaussianHeatKernel_mul_poly ht hN ((k : ℕ) - (m : ℕ)) _ (by fun_prop)
        (‖(P j).coeff (k : ℕ) * (((k : ℕ).choose (m : ℕ) : ℕ) : ℂ)‖ * ‖(v : ℂ) ^ (m : ℕ)‖)
        fun y ↦ by
          rw [norm_mul, norm_mul, norm_pow, norm_mul (y : ℂ) Complex.I, Complex.norm_real,
            Complex.norm_I, mul_one, Real.norm_eq_abs]
          have hy : |y| ^ ((k : ℕ) - (m : ℕ)) ≤ (1 + |y|) ^ ((k : ℕ) - (m : ℕ)) :=
            pow_le_pow_left₀ (abs_nonneg y) (by linarith) _
          calc _ ≤ ‖(P j).coeff (k : ℕ) * (((k : ℕ).choose (m : ℕ) : ℕ) : ℂ)‖ *
                (1 + |y|) ^ ((k : ℕ) - (m : ℕ)) * ‖(v : ℂ) ^ (m : ℕ)‖ := by gcongr
            _ = _ := by ring
    simp_rw [hpoly, Finset.mul_sum]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_km k m]
    simp_rw [integral_finsetSum _ fun m _ ↦ hint_km _ m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hre := congr_arg Complex.re hC_eq
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (v : ℂ) ^ (m : ℕ) = ((v ^ (m : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal]
  rfl

private lemma det_one_sub_eq_sum_principal_minors {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    (1 - B).det = ∑ S : Finset (Fin N),
      (-1 : ℝ) ^ S.card * (B.submatrix (Subtype.val : S → Fin N) Subtype.val).det := by
  rw [Matrix.det_apply]
  have hprod (σ : Equiv.Perm (Fin N)) :
      ∏ i : Fin N, (1 - B) (σ i) i =
        ∑ S : Finset (Fin N), (∏ i ∈ S, (-B (σ i) i)) *
          (∏ i ∈ Sᶜ, if σ i = i then (1 : ℝ) else 0) := by
    have h1 : (fun i : Fin N ↦ (1 - B) (σ i) i) =
        fun i : Fin N ↦ (-B (σ i) i) + (if σ i = i then (1 : ℝ) else 0) := by
      ext i; simp [Matrix.sub_apply, Matrix.one_apply]; ring
    rw [h1, Fintype.prod_add]
  simp_rw [hprod, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcond (σ : Equiv.Perm (Fin N)) :
      (∏ i ∈ Sᶜ, if σ i = i then (1 : ℝ) else 0) =
        if ∀ i, i ∉ S → σ i = i then 1 else 0 := by
    by_cases h : ∀ i, i ∉ S → σ i = i
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
      exact Finset.prod_eq_one fun i hi ↦ by simp [h i (Finset.mem_compl.mp hi)]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
      push Not at h; obtain ⟨i, hiS, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hiS) (by simp [hne])
  simp_rw [hcond, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [Matrix.det_apply, Finset.mul_sum]
  refine (Finset.sum_bij' (fun τ _ ↦ Equiv.Perm.ofSubtype (p := (· ∈ S)) τ)
    (fun σ hσ ↦ Equiv.Perm.subtypePerm σ fun i ↦ ⟨fun h ↦ by
        by_contra hni
        exact hni ((Finset.mem_filter.mp hσ).2 i hni ▸ h),
      fun hi ↦ by
        by_contra hni
        have hfix := σ.injective ((Finset.mem_filter.mp hσ).2 (σ i) hni)
        exact hni (hfix.symm ▸ hi)⟩)
    ?_ ?_ ?_ ?_ ?_).symm
  · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem τ hi⟩
  · intro σ _; exact Finset.mem_univ _
  · intro τ _; ext ⟨i, hi⟩; simp
  · intro σ hσ; ext i
    by_cases hi : i ∈ S
    · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, (Finset.mem_filter.mp hσ).2 i hi]
  · intro τ _
    rw [Equiv.Perm.sign_ofSubtype, Units.smul_def, zsmul_eq_mul]
    have hprod_neg : ∏ i ∈ S, (-B (Equiv.Perm.ofSubtype (p := (· ∈ S)) τ i) i) =
        (-1 : ℝ) ^ S.card * ∏ i : S, B (τ i : Fin N) (i : Fin N) := by
      have h1 : ∏ i ∈ S, (-B (Equiv.Perm.ofSubtype (p := (· ∈ S)) τ i) i) =
          ∏ i : S, (-1 : ℝ) * B (τ i : Fin N) (i : Fin N) := by
        rw [← Finset.prod_attach S, ← Finset.univ_eq_attach]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Equiv.Perm.ofSubtype_apply_of_mem τ i.property, neg_one_mul]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [hprod_neg]; simp only [Matrix.submatrix_apply]; ring

private lemma integral_indicator_mul_det_johanssonKernel {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    (a : Fin N → ℝ) (r : ℝ) (k : ℕ) :
    ∫ x : Fin k → ℝ,
        (∏ i : Fin k, (Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i)) *
        (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det =
      (Nat.factorial k : ℝ) *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          ((Matrix.of fun m n : Fin N ↦
            ∫ u in Set.Ioi r, gaussianHeatKernel t N (u - a n) *
              johanssonDualPoly t a m u).submatrix (Subtype.val : S → Fin N) Subtype.val).det := by
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun m n ↦
    ∫ u in Set.Ioi r, gaussianHeatKernel t N (u - a n) * johanssonDualPoly t a m u
  obtain ⟨C, hC⟩ := johanssonDualPoly_eq_sum_pow hN ht a
  have hint_1d (n m : Fin N) : Integrable (fun u : ℝ ↦
      (Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) u *
        (gaussianHeatKernel t N (u - a n) * johanssonDualPoly t a m u)) volume := by
    have hpoly : Integrable (fun u : ℝ ↦
        gaussianHeatKernel t N (u - a n) * johanssonDualPoly t a m u) volume := by
      have h0 : Integrable (fun u : ℝ ↦
          gaussianHeatKernel t N u * johanssonDualPoly t a m (u + a n)) volume := by
        simp_rw [hC m, Finset.mul_sum]
        refine integrable_finsetSum _ fun d _ ↦ ?_
        have h1 : Integrable (fun u : ℝ ↦
            gaussianHeatKernel t N u * (u + a n) ^ (d : ℕ)) volume := by
          refine ((integrable_gaussianHeatKernel_mul_one_add_abs_pow ht hN (d : ℕ)).const_mul
            ((1 + |a n|) ^ (d : ℕ))).mono'
            (((continuous_gaussianHeatKernel t N).mul
              (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianHeatKernel_nonneg t N u), abs_pow]
          have hu : |u + a n| ≤ (1 + |a n|) * (1 + |u|) := by
            calc |u + a n| ≤ |u| + |a n| := abs_add_le u (a n)
              _ ≤ (1 + |a n|) * (1 + |u|) := by nlinarith [abs_nonneg u, abs_nonneg (a n)]
          exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hu _).trans_eq
            (mul_pow _ _ _)) (gaussianHeatKernel_nonneg t N u)).trans_eq (by ring)
        exact (h1.const_mul (C m d)).congr (ae_of_all _ fun u ↦ by ring)
      simpa [sub_add_cancel] using h0.comp_sub_right (a n)
    refine hpoly.norm.mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · exact (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable.mul
        hpoly.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) u)
  have hexpand (x : Fin k → ℝ) :
      (∏ i : Fin k, (Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i)) *
        (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det =
      ∑ c : Fin k → Fin N, ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k,
          ((Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i) *
            (gaussianHeatKernel t N (x i - a (c (σ⁻¹ i))) *
              johanssonDualPoly t a (c i) (x i))) := by
    rw [Matrix.det_apply, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp_rw [Units.smul_def, zsmul_eq_mul, Matrix.of_apply, johanssonKernel_def,
      ← johanssonDualPoly_def, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hreidx : ∏ i : Fin k, gaussianHeatKernel t N (x (σ i) - a (c i)) =
        ∏ i : Fin k, gaussianHeatKernel t N (x i - a (c (σ⁻¹ i))) :=
      Fintype.prod_equiv σ _ _ fun i ↦ by simp
    rw [Finset.prod_mul_distrib, hreidx, ← Finset.prod_mul_distrib, mul_left_comm,
      ← Finset.prod_mul_distrib]
  have hterm_int (c : Fin k → Fin N) (σ : Equiv.Perm (Fin k)) :
      Integrable (fun x : Fin k → ℝ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k,
        ((Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i) *
          (gaussianHeatKernel t N (x i - a (c (σ⁻¹ i))) * johanssonDualPoly t a (c i) (x i))))
        volume :=
    (Integrable.fintype_prod fun i : Fin k ↦ hint_1d (c (σ⁻¹ i)) (c i)).const_mul _
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun σ _ ↦ hterm_int c σ]
  have hsum_c : ∑ c : Fin k → Fin N, ∫ x : Fin k → ℝ, ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k,
          ((Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i) *
            (gaussianHeatKernel t N (x i - a (c (σ⁻¹ i))) * johanssonDualPoly t a (c i) (x i))) =
      ∑ c : Fin k → Fin N, (B.submatrix c c).det := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum _ fun σ _ ↦ hterm_int c σ]
    have hprod_eval (σ : Equiv.Perm (Fin k)) :
        ∫ x : Fin k → ℝ, (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k,
            ((Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i) *
              (gaussianHeatKernel t N (x i - a (c (σ⁻¹ i))) * johanssonDualPoly t a (c i) (x i))) =
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, B (c i) (c (σ⁻¹ i)) := by
      rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
        (f := fun (i : Fin k) (u : ℝ) ↦ (Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) u *
          (gaussianHeatKernel t N (u - a (c (σ⁻¹ i))) * johanssonDualPoly t a (c i) u))]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [B, Matrix.of_apply]
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        by_cases hu : u ∈ Set.Ioi r
        · simp only [Set.indicator_of_mem hu, one_mul]
        · simp only [Set.indicator_of_notMem hu, zero_mul])
    simp_rw [hprod_eval]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, Equiv.inv_apply, Equiv.Perm.sign_inv,
      Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hsum_c]
  let injSet : Finset (Fin k → Fin N) := Finset.univ.filter Function.Injective
  have hnoninj : ∑ c : Fin k → Fin N, (B.submatrix c c).det =
      ∑ c ∈ injSet, (B.submatrix c c).det := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_
    simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective,
      not_forall] at hc
    obtain ⟨i, j, hij, hne⟩ := hc
    exact Matrix.det_zero_of_row_eq hne (funext fun m ↦ by simp [Matrix.submatrix_apply, hij])
  rw [hnoninj, ← Finset.sum_fiberwise_of_maps_to (g := fun c : Fin k → Fin N ↦ Finset.univ.image c)
    (t := Finset.powersetCard k (Finset.univ : Finset (Fin N))) (fun c hc ↦ by
      rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hc).2, Finset.card_univ,
        Fintype.card_fin])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hconst_val : ∀ c ∈ injSet.filter (fun c ↦ Finset.univ.image c = S),
      (B.submatrix c c).det = (B.submatrix (Subtype.val : S → Fin N) Subtype.val).det := by
    intro c hc
    have hci := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    have hcim := (Finset.mem_filter.mp hc).2
    let e : Fin k ≃ S := Equiv.ofBijective (fun i ↦ ⟨c i, hcim ▸ Finset.mem_image_of_mem c
      (Finset.mem_univ i)⟩) ⟨fun i j h ↦ hci (congr_arg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rw [← hcim, Finset.mem_image] at hy; obtain ⟨i, _, hi⟩ := hy; exact ⟨i, Subtype.ext hi⟩⟩
    exact Matrix.det_submatrix_equiv_self e (B.submatrix (Subtype.val : S → Fin N) Subtype.val)
  rw [Finset.sum_congr rfl hconst_val, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_fib : (injSet.filter (fun c : Fin k → Fin N ↦ Finset.univ.image c = S)).card =
      Nat.factorial k := by
    have hbij : Fintype.card (Fin k ≃ S) =
        (injSet.filter (fun c : Fin k → Fin N ↦ Finset.univ.image c = S)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun e : Fin k ≃ S ↦
        ⟨fun i ↦ (e i : Fin N), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Subtype.val_injective.comp e.injective⟩, by
            ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩⟩⟩)
        ⟨fun e₁ e₂ h ↦ by
            ext i; exact congr_arg Fin.val (congr_fun (congr_arg Subtype.val h) i),
          fun ⟨c, hc⟩ ↦ by
            have hci := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
            have hcim := (Finset.mem_filter.mp hc).2
            refine ⟨Equiv.ofBijective (fun i ↦ ⟨c i, hcim ▸ Finset.mem_image_of_mem c
              (Finset.mem_univ i)⟩) ⟨fun i j h ↦ hci (congr_arg Subtype.val h), fun ⟨y, hy⟩ ↦ by
                rw [← hcim, Finset.mem_image] at hy; obtain ⟨i, _, hi⟩ := hy
                exact ⟨i, Subtype.ext hi⟩⟩, Subtype.ext rfl⟩⟩
    rw [← hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
  exact_mod_cast hcard_fib

/-- Algebraic reduction from the `N × N` indicator-moment determinant ratio to the
finite-`N` Fredholm expansion in `johanssonKernel`. -/
theorem det_indicator_Iic_div_vandermonde_eq_fredholm {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : 0 < t) {a : Fin N → ℝ} (ha : Function.Injective a) (r : ℝ) :
    (Matrix.of fun k j : Fin N ↦
        ∫ x : ℝ, x ^ (k : ℕ) * (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x *
          gaussianHeatKernel t N (x - a j)).det /
      (Matrix.vandermonde a).det =
    ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) *
      ∫ x : Fin k → ℝ,
        (∏ i : Fin k, (Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i)) *
        (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det := by
  let M_inf : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦
    ∫ x : ℝ, x ^ (k : ℕ) * gaussianHeatKernel t N (x - a j)
  let M_r : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦
    ∫ x : ℝ, x ^ (k : ℕ) * (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x *
      gaussianHeatKernel t N (x - a j)
  let B_r : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    ∫ x in Set.Ioi r, gaussianHeatKernel t N (x - a j) * johanssonDualPoly t a i x
  obtain ⟨C, hC⟩ := johanssonDualPoly_eq_sum_pow hN ht a
  have hint_pow (k : ℕ) (j : Fin N) :
      Integrable (fun x : ℝ ↦ x ^ k * gaussianHeatKernel t N (x - a j)) volume := by
    have h0 : Integrable (fun y : ℝ ↦ (y + a j) ^ k * gaussianHeatKernel t N y) volume := by
      refine ((integrable_gaussianHeatKernel_mul_one_add_abs_pow ht hN k).const_mul
        ((1 + |a j|) ^ k)).mono'
        (((by fun_prop : Continuous fun y : ℝ ↦ (y + a j) ^ k).mul
          (continuous_gaussianHeatKernel t N)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianHeatKernel_nonneg t N y)]
      have hy : |y + a j| ≤ (1 + |a j|) * (1 + |y|) := by
        calc |y + a j| ≤ |y| + |a j| := abs_add_le y (a j)
          _ ≤ (1 + |a j|) * (1 + |y|) := by nlinarith [abs_nonneg y, abs_nonneg (a j)]
      exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) hy k).trans_eq
        (mul_pow _ _ _)) (gaussianHeatKernel_nonneg t N y)).trans_eq (by ring)
    simpa [sub_add_cancel] using h0.comp_sub_right (a j)
  have hMinf_det : M_inf.det = (Matrix.vandermonde a).det := by
    let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k m ↦
      if (m : ℕ) ≤ (k : ℕ) then
        ((k : ℕ).choose (m : ℕ) : ℝ) * ∫ y : ℝ, y ^ ((k : ℕ) - (m : ℕ)) * gaussianHeatKernel t N y
      else 0
    have hUM : M_inf = U * (Matrix.vandermonde a)ᵀ := by
      ext k j; simp only [M_inf, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply, U]
      have h0 := (integral_add_right_eq_self (μ := volume) (fun x : ℝ ↦
        x ^ (k : ℕ) * gaussianHeatKernel t N (x - a j)) (a j)).symm
      rw [h0]
      have hrew (y : ℝ) : (y + a j) ^ (k : ℕ) * gaussianHeatKernel t N (y + a j - a j) =
          ∑ m : Fin N, (if (m : ℕ) ≤ (k : ℕ) then
            ((k : ℕ).choose (m : ℕ) : ℝ) * (y ^ ((k : ℕ) - (m : ℕ)) * gaussianHeatKernel t N y) *
              a j ^ (m : ℕ) else 0) := by
        rw [add_sub_cancel_right, add_comm y (a j), add_pow, Finset.sum_mul]
        have hsub : ∑ m ∈ Finset.range ((k : ℕ) + 1),
              a j ^ m * y ^ ((k : ℕ) - m) * ((k : ℕ).choose m : ℝ) * gaussianHeatKernel t N y =
            ∑ m ∈ Finset.range N, if m ≤ (k : ℕ) then
              ((k : ℕ).choose m : ℝ) * (y ^ ((k : ℕ) - m) * gaussianHeatKernel t N y) *
                a j ^ m else 0 := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range N).filter (· ≤ (k : ℕ)) = Finset.range ((k : ℕ) + 1) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsub, ← Fin.sum_univ_eq_sum_range]
      simp_rw [hrew]
      rw [integral_finsetSum _ fun m _ ↦ by
        split_ifs
        · have hy_int : Integrable (fun y : ℝ ↦
              y ^ ((k : ℕ) - (m : ℕ)) * gaussianHeatKernel t N y) volume := by
            refine (integrable_gaussianHeatKernel_mul_one_add_abs_pow ht hN
              ((k : ℕ) - (m : ℕ))).mono'
              (((by fun_prop : Continuous fun y : ℝ ↦ y ^ ((k : ℕ) - (m : ℕ))).mul
                (continuous_gaussianHeatKernel t N)).aestronglyMeasurable)
              (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianHeatKernel_nonneg t N y),
              mul_comm]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (by linarith) _)
              (gaussianHeatKernel_nonneg t N y)
          exact (hy_int.const_mul _).mul_const _
        · exact integrable_zero _ _ _]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · rw [integral_mul_const, integral_const_mul]
      · simp
    have hU_low : U.IsLowerTriangular := fun k m hkm ↦ by
      have hlt : k < m := hkm
      simp [U, not_le.mpr hlt]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular U hU_low]
      exact Finset.prod_eq_one fun k _ ↦ by
        simp [U, Nat.choose_self, integral_gaussianHeatKernel ht hN]
    rw [hUM, Matrix.det_mul, hU_det, one_mul, Matrix.det_transpose]
  have hCM_inf : C * M_inf = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.one_apply, M_inf, Matrix.of_apply]
    have hsum : ∑ k : Fin N, C i k * ∫ x : ℝ, x ^ (k : ℕ) * gaussianHeatKernel t N (x - a j) =
        ∫ x : ℝ, gaussianHeatKernel t N (x - a j) * johanssonDualPoly t a i x := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun k : Fin N ↦ fun _ ↦ (hint_pow (k : ℕ) j).const_mul (C i k)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [hC i x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [hsum, integral_gaussianHeatKernel_mul_johanssonDualPoly hN ht ha j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hCM_r : C * M_r = 1 - B_r := by
    ext i j; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, M_r, B_r,
      Matrix.of_apply]
    have h1 : ∑ k : Fin N, C i k * ∫ x : ℝ, x ^ (k : ℕ) *
          (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x * gaussianHeatKernel t N (x - a j) =
        ∫ x in Set.Iic r, gaussianHeatKernel t N (x - a j) * johanssonDualPoly t a i x := by
      have hint_ind (k : Fin N) : Integrable (fun x : ℝ ↦ x ^ (k : ℕ) *
          (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x * gaussianHeatKernel t N (x - a j)) volume := by
        refine (hint_pow (k : ℕ) j).norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact ((by fun_prop : Continuous fun x : ℝ ↦ x ^ (k : ℕ)).aestronglyMeasurable.mul
            (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable).mul
            (((continuous_gaussianHeatKernel t N).comp
              (continuous_id.sub continuous_const)).aestronglyMeasurable)
        · rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs ((Set.Iic r).indicator _ x),
            abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
          have hle : (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 :=
            Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
          calc _ ≤ ‖x ^ (k : ℕ)‖ * 1 * ‖gaussianHeatKernel t N (x - a j)‖ := by gcongr
            _ = _ := by ring
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ ↦ (hint_ind k).const_mul (C i k),
        ← integral_indicator measurableSet_Iic]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Set.Iic r
        · simp only [Set.indicator_of_mem hx, mul_one, hC i x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        · simp [Set.indicator_of_notMem hx])
    have hint_pq : Integrable (fun x : ℝ ↦
        gaussianHeatKernel t N (x - a j) * johanssonDualPoly t a i x) volume := by
      have hrew : (fun x : ℝ ↦ gaussianHeatKernel t N (x - a j) * johanssonDualPoly t a i x) =
          fun x : ℝ ↦ ∑ k : Fin N, C i k * (x ^ (k : ℕ) * gaussianHeatKernel t N (x - a j)) := by
        ext x; rw [hC i x, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew]; exact integrable_finsetSum _ fun k _ ↦ (hint_pow (k : ℕ) j).const_mul (C i k)
    have hsplit : (∫ x in Set.Iic r, gaussianHeatKernel t N (x - a j) * johanssonDualPoly t a i x) +
        (∫ x in Set.Ioi r, gaussianHeatKernel t N (x - a j) * johanssonDualPoly t a i x) =
        if i = j then 1 else 0 := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_pq.integrableOn hint_pq.integrableOn, Set.Iic_union_Ioi, setIntegral_univ,
        integral_gaussianHeatKernel_mul_johanssonDualPoly hN ht ha j i]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [h1]; linarith
  have hdet_eq : M_r.det / (Matrix.vandermonde a).det = (1 - B_r).det := by
    have hCdet : C.det * (Matrix.vandermonde a).det = 1 := by
      rw [← hMinf_det, ← Matrix.det_mul, hCM_inf, Matrix.det_one]
    have hVne : (Matrix.vandermonde a).det ≠ 0 := right_ne_zero_of_mul_eq_one hCdet
    rw [div_eq_iff hVne]
    have : M_r.det = (C * M_r).det * (Matrix.vandermonde a).det := by
      rw [Matrix.det_mul]; linear_combination M_r.det * hCdet.symm
    rw [hCM_r] at this; exact this
  rw [hdet_eq, det_one_sub_eq_sum_principal_minors B_r]
  simp_rw [integral_indicator_mul_det_johanssonKernel hN ht a r]
  have hcancel : ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        ((Nat.factorial k : ℝ) * ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          (B_r.submatrix (Subtype.val : S → Fin N) Subtype.val).det) =
      ∑ k ∈ Finset.range (N + 1), ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
        (-1 : ℝ) ^ S.card * (B_r.submatrix (Subtype.val : S → Fin N) Subtype.val).det := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, div_mul_cancel₀ _ hfac, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hcancel]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (N + 1)) (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N))))]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [Finset.mem_powersetCard]

/-- **Exponential gauge invariance** of every `k × k` determinant of `johanssonKernel`. -/
theorem det_gauge_johanssonKernel {N k : ℕ} (t : ℝ) (a : Fin N → ℝ) (θ : ℝ) (x : Fin k → ℝ) :
    (Matrix.of fun i j : Fin k ↦
      Real.exp (θ * (x i - x j)) * johanssonKernel t a (x i) (x j)).det =
      (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det := by
  let K : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ johanssonKernel t a (x i) (x j)
  have hmat : (Matrix.of fun i j : Fin k ↦
        Real.exp (θ * (x i - x j)) * johanssonKernel t a (x i) (x j)) =
      Matrix.diagonal (fun i ↦ Real.exp (θ * x i)) * K *
        Matrix.diagonal (fun j ↦ Real.exp (-(θ * x j))) := by
    ext i j
    simp only [K, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod : (∏ i : Fin k, Real.exp (θ * x i)) * (∏ i : Fin k, Real.exp (-(θ * x i))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination K.det * hprod

end ProbabilityTheory
