module

public import PaperLib.Probability.RandomMatrixUniversality.HermiteBulkAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Plancherel--Rotach Bulk Asymptotic for Hermite Functions

Under standard Lean axioms, derivation of the uniform `O(N^{-5/4})` bulk Plancherel--Rotach
asymptotic for the
shifted Hermite functions `TauCeti.hermiteFunction (N - k) (√(2 N) cos θ)` on compact interior
intervals `θ ∈ [δ, π - δ]`, building on the contour-shift integral representation and outer
tail decay in `HermiteBulkAsymptotics`.

## Main declarations

* `ProbabilityTheory.exists_abs_hermiteFunction_sub_plancherelRotach_le`: uniform bulk
  Plancherel--Rotach asymptotic for `ψ_{N - k}(√(2 N) cos θ)` with `O(N^{-5/4})` absolute error.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Section 1: Local saddle-point expansion and bulk Plancherel--Rotach asymptotic -/

private lemma sin_ge_of_mem_Icc {δ θ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hθ : θ ∈ Icc δ (Real.pi - δ)) : Real.sin δ ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hhalf | hhalf
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2])
      (by linarith [hθ.2])

private lemma abs_one_sub_prod_sqrt_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (hk : k ≤ N) :
    |(∏ j ∈ Finset.range k, Real.sqrt (1 - (j : ℝ) / (N : ℝ))) - 1| ≤
      ((k : ℝ) ^ 2) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrec : ∀ m : ℕ, m ≤ N →
      0 ≤ 1 - ∏ j ∈ Finset.range m, Real.sqrt (1 - (j : ℝ) / (N : ℝ)) ∧
      1 - ∏ j ∈ Finset.range m, Real.sqrt (1 - (j : ℝ) / (N : ℝ)) ≤
        ((m : ℝ) ^ 2) / (N : ℝ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨h0, h1⟩ := ih (by omega)
      set P : ℝ := ∏ j ∈ Finset.range m, Real.sqrt (1 - (j : ℝ) / (N : ℝ))
      set a : ℝ := Real.sqrt (1 - (m : ℝ) / (N : ℝ))
      have hm_le : (m : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hNpos).mpr (by exact_mod_cast (by omega : m ≤ N))
      have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
      have ha_le1 : a ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith [div_nonneg (Nat.cast_nonneg m) hNpos.le])
      have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      have hP_le1 : P ≤ 1 := by linarith
      have ha_gap : 1 - a ≤ (m : ℝ) / (N : ℝ) := by
        have hsq : a ^ 2 = 1 - (m : ℝ) / (N : ℝ) := Real.sq_sqrt (by linarith)
        have h1a : 1 - a ^ 2 = (1 - a) * (1 + a) := by ring
        nlinarith
      rw [Finset.prod_range_succ]
      change 0 ≤ 1 - P * a ∧ 1 - P * a ≤ (((m + 1 : ℕ) : ℝ) ^ 2) / (N : ℝ)
      refine ⟨by nlinarith, ?_⟩
      have hsplit : 1 - P * a = (1 - P) + P * (1 - a) := by ring
      have hstep : 1 - P * a ≤ ((m : ℝ) ^ 2) / (N : ℝ) + (m : ℝ) / (N : ℝ) := by nlinarith
      have hsq_le :
          ((m : ℝ) ^ 2 + (m : ℝ)) / (N : ℝ) ≤ (((m + 1 : ℕ) : ℝ) ^ 2) / (N : ℝ) := by
        gcongr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      rw [← add_div] at hstep
      exact hstep.trans hsq_le
  obtain ⟨h0, h1⟩ := hrec k hk
  rw [abs_sub_comm, abs_of_nonneg h0]
  exact h1

private lemma integral_abs_pow_exp_neg_mul_sq (m : ℕ) {a : ℝ} (ha : 0 < a) {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ s : ℝ, |s| ^ m * Real.exp (-((N : ℝ) * a) * s ^ 2) =
      (N : ℝ) ^ (-(((m : ℝ) + 1) / 2)) * ∫ t : ℝ, |t| ^ m * Real.exp (-a * t ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let f : ℝ → ℝ := fun s ↦ |s| ^ m * Real.exp (-((N : ℝ) * a) * s ^ 2)
  have hcov := Measure.integral_comp_div f (Real.sqrt (N : ℝ))
  rw [abs_of_pos hsq, smul_eq_mul] at hcov
  have hpt : ∀ t : ℝ, f (t / Real.sqrt (N : ℝ)) =
      (Real.sqrt (N : ℝ))⁻¹ ^ m * (|t| ^ m * Real.exp (-a * t ^ 2)) := fun t ↦ by
    dsimp only [f]
    rw [abs_div, abs_of_pos hsq, div_pow, div_pow, Real.sq_sqrt hNpos.le, inv_pow]
    have hexp : -((N : ℝ) * a) * (t ^ 2 / (N : ℝ)) = -a * t ^ 2 := by
      field_simp [hNpos.ne']
    rw [hexp]; ring
  have hrew : ∫ t : ℝ, f (t / Real.sqrt (N : ℝ)) =
      (Real.sqrt (N : ℝ))⁻¹ ^ m * ∫ t : ℝ, |t| ^ m * Real.exp (-a * t ^ 2) := by
    simp_rw [hpt, integral_const_mul]
  rw [hrew] at hcov
  have hpow : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ ^ m =
      (N : ℝ) ^ (-(((m : ℝ) + 1) / 2)) := by
    rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hNpos.le]
    congr 1; push_cast; ring
  have hfinal := congrArg (fun x ↦ (Real.sqrt (N : ℝ))⁻¹ * x) hcov
  rw [← mul_assoc, hpow, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul] at hfinal
  exact hfinal.symm

private lemma setIntegral_comp_add_left_Icc (f : ℝ → ℂ) (c a b : ℝ) :
    ∫ u in Icc (c + a) (c + b), f u = ∫ s in Icc a b, f (c + s) := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_add_left_eq_self (fun u ↦ (Icc (c + a) (c + b)).indicator f u) c]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Icc a b
  · have hcs : c + s ∈ Icc (c + a) (c + b) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp [Set.indicator_of_mem hs, Set.indicator_of_mem hcs]
  · have hcs : c + s ∉ Icc (c + a) (c + b) :=
      fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hcs]

private lemma norm_exp_neg_nat_mul_sq_le {N : ℕ} {a : ℝ} {b : ℂ} (hab : a ≤ b.re)
    (s : ℝ) :
    ‖Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2)‖ ≤
      Real.exp (-((N : ℝ) * a) * s ^ 2) := by
  rw [Complex.norm_exp]
  have hre : (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2).re = -((N : ℝ) * b.re) * s ^ 2 := by
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_zero, zero_mul]
    ring
  rw [hre]
  have hnn : 0 ≤ (N : ℝ) * s ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg s)
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma bulkIntegrand_saddle_factor {N k : ℕ} (hk : k ≤ N) {θ s : ℝ}
    (hs : |s| ≤ 1 / 2) :
    let eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let b : ℂ := ((Real.sin θ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ))
    let P : ℂ := Complex.exp (Complex.I * ((((N : ℝ) / 2) * Real.sin (2 * θ) -
      ((N - k : ℕ) : ℝ) * θ : ℝ) : ℂ))
    let z : ℂ := -Complex.I * (s : ℂ) * eθ
    bulkIntegrand N k θ (Real.sin θ + s) =
      P * Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) *
        ((1 + z)⁻¹ ^ k * Complex.exp (((N : ℝ) : ℂ) *
          (z ^ 3 / 3 + (Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3))))) := by
  intro eθ b P z
  have heθ_norm : ‖eθ‖ = 1 := by
    simp [eθ, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hz_norm : ‖z‖ = |s| := by
    simp [z, heθ_norm, Complex.norm_real, Real.norm_eq_abs]
  have heθ_neg : Complex.exp (-(Complex.I * (θ : ℂ))) =
      ((Real.cos θ : ℝ) : ℂ) - Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have heθ_val : eθ = ((Real.cos θ : ℝ) : ℂ) + Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [show eθ = Complex.exp ((θ : ℂ) * Complex.I) by simp [eθ, mul_comm],
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have h1z_ne : 1 + z ≠ 0 := by
    intro h0
    have : (1 : ℝ) = ‖z‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖-z‖ := by rw [show (1 : ℂ) = -z by linear_combination h0]
        _ = ‖z‖ := norm_neg _
    rw [hz_norm] at this; linarith
  have hbase : ((Real.cos θ : ℝ) : ℂ) - Complex.I * ((Real.sin θ + s : ℝ) : ℂ) =
      Complex.exp (-(Complex.I * (θ : ℂ))) * (1 + z) := by
    rw [heθ_neg, Complex.ofReal_add]
    have hmul :
        (((Real.cos θ : ℝ) : ℂ) - Complex.I * ((Real.sin θ : ℝ) : ℂ)) * eθ = 1 := by
      rw [← heθ_neg, ← Complex.exp_add]; simp
    simp only [z]; linear_combination (Complex.I * (s : ℂ)) * hmul
  have hpow_eq : (1 + z) ^ (N - k) = (1 + z)⁻¹ ^ k * Complex.exp (((N : ℝ) : ℂ) *
      Complex.log (1 + z)) := by
    rw [Complex.ofReal_natCast, Complex.exp_natCast_mul, Complex.exp_log h1z_ne]
    have hNsplit : (1 + z) ^ N = (1 + z) ^ k * (1 + z) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hNsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1z_ne, one_pow, one_mul]
  have hphase : Complex.exp (-(Complex.I * (θ : ℂ))) ^ (N - k) *
      Complex.exp (((N : ℝ) : ℂ) *
        (Complex.I * ((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ))) = P := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    simp only [P]; congr 1
    push_cast; rw [Complex.sin_two_mul]; ring
  have hquad_id : -z ^ 2 / 2 - (s : ℂ) ^ 2 / 2 = -b * (s : ℂ) ^ 2 := by
    have h1 : Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ)) = -Complex.I * eθ := by
      rw [show Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_mul_I]
      simp [eθ, mul_comm]
    have h2 : 2 * b = 1 - eθ ^ 2 := by
      rw [show b = ((Real.sin θ : ℝ) : ℂ) * (-Complex.I * eθ) by simp only [b, h1], heθ_val]
      have hcs : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination hcs - (((Real.sin θ : ℝ) : ℂ) ^ 2) * Complex.I_sq
    have hz2 : z ^ 2 = -(s : ℂ) ^ 2 * eθ ^ 2 := by
      simp only [z]; linear_combination ((s : ℂ) ^ 2 * eθ ^ 2) * Complex.I_sq
    rw [hz2]; linear_combination ((s : ℂ) ^ 2 / 2) * h2
  have hlin_id : (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) * (s : ℂ) = -z := by
    simp only [z, heθ_val]
    linear_combination -(((Real.sin θ : ℝ) : ℂ) * (s : ℂ)) * Complex.I_sq
  have hexp_split :
      ((N : ℝ) : ℂ) *
        (-((Real.sin θ + s : ℝ) : ℂ) ^ 2 / 2 + ((Real.sin θ ^ 2 / 2 : ℝ) : ℂ) +
          Complex.I * ((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ + s : ℝ) : ℂ)) =
      ((N : ℝ) : ℂ) * (Complex.I * ((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) +
        ((N : ℝ) : ℂ) * (-z - (s : ℂ) ^ 2 / 2) := by
    rw [← hlin_id]; push_cast; ring
  have hcombine :
      Complex.exp (((N : ℝ) : ℂ) * Complex.log (1 + z)) *
        Complex.exp (((N : ℝ) : ℂ) * (-z - (s : ℂ) ^ 2 / 2)) =
      Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) *
        Complex.exp (((N : ℝ) : ℂ) *
          (z ^ 3 / 3 + (Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    linear_combination ((N : ℝ) : ℂ) * hquad_id
  rw [bulkIntegrand_def, hbase, mul_pow, hpow_eq, hexp_split, Complex.exp_add]
  calc Complex.exp (-(Complex.I * (θ : ℂ))) ^ (N - k) *
          ((1 + z)⁻¹ ^ k * Complex.exp (((N : ℝ) : ℂ) * Complex.log (1 + z))) *
          (Complex.exp (((N : ℝ) : ℂ) *
              (Complex.I * ((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ))) *
            Complex.exp (((N : ℝ) : ℂ) * (-z - (s : ℂ) ^ 2 / 2)))
      = (Complex.exp (-(Complex.I * (θ : ℂ))) ^ (N - k) *
          Complex.exp (((N : ℝ) : ℂ) *
            (Complex.I * ((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)))) *
          (1 + z)⁻¹ ^ k *
          (Complex.exp (((N : ℝ) : ℂ) * Complex.log (1 + z)) *
            Complex.exp (((N : ℝ) : ℂ) * (-z - (s : ℂ) ^ 2 / 2))) := by ring
    _ = P * (1 + z)⁻¹ ^ k *
          (Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) *
            Complex.exp (((N : ℝ) : ℂ) *
              (z ^ 3 / 3 + (Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3))))) := by
          rw [hphase, hcombine]
    _ = _ := by ring

private lemma bulk_model_integral_eq {N k : ℕ} (hN1 : 1 ≤ N) (hk : k ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    let eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let b : ℂ := ((Real.sin θ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ))
    let P : ℂ := Complex.exp (Complex.I * ((((N : ℝ) / 2) * Real.sin (2 * θ) -
      ((N - k : ℕ) : ℝ) * θ : ℝ) : ℂ))
    let z : ℝ → ℂ := fun s ↦ -Complex.I * (s : ℂ) * eθ
    let model : ℝ → ℂ := fun s ↦
      P * Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) *
        (1 + ((N : ℝ) : ℂ) * (z s) ^ 3 / 3 - (k : ℂ) * z s)
    Integrable model ∧
      ∫ s : ℝ, model s =
        (((N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((hermiteBulkPhase N θ + (k : ℝ) * θ : ℝ) : ℂ)) := by
  intro eθ b P z model
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hb_re : b.re = Real.sin θ ^ 2 := by
    simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I ((θ - Real.pi / 2 : ℝ) : ℂ), Complex.exp_ofReal_mul_I_re]
    rw [show θ - Real.pi / 2 = -(Real.pi / 2 - θ) by ring, Real.cos_neg,
      Real.cos_pi_div_two_sub, sq]
  have ha : 0 < Real.sin θ ^ 2 := by positivity
  have hP_norm : ‖P‖ = 1 := by
    simp only [P, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hz_norm : ∀ s : ℝ, ‖z s‖ = |s| := fun s ↦ by
    have heθ : ‖eθ‖ = 1 := by
      simp [eθ, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    simp [z, heθ, Complex.norm_real, Real.norm_eq_abs]
  let g0 : ℝ → ℂ := fun s ↦ P * Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2)
  let g1 : ℝ → ℂ := fun s ↦ P * Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) *
    (((N : ℝ) : ℂ) * (z s) ^ 3 / 3 - (k : ℂ) * z s)
  have hsplit : model = fun s ↦ g0 s + g1 s := funext fun s ↦ by
    dsimp only [model, g0, g1]; ring
  have hg0_int : Integrable g0 := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq (mul_pos hNpos ha))
      (by unfold g0; fun_prop : Continuous g0).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    dsimp only [g0]; rw [norm_mul, hP_norm, one_mul]
    exact norm_exp_neg_nat_mul_sq_le hb_re.ge s
  have hg1_int : Integrable g1 := by
    have hdom : Integrable (fun s : ℝ ↦
        (N : ℝ) * (|s| ^ 3 * Real.exp (-((N : ℝ) * Real.sin θ ^ 2) * s ^ 2)) +
        (k : ℝ) * (|s| ^ 1 * Real.exp (-((N : ℝ) * Real.sin θ ^ 2) * s ^ 2))) :=
      ((integrable_abs_pow_exp_neg_sq 3 (mul_pos hNpos ha)).const_mul (N : ℝ)).add
        ((integrable_abs_pow_exp_neg_sq 1 (mul_pos hNpos ha)).const_mul (k : ℝ))
    refine Integrable.mono' hdom (by unfold g1 z; fun_prop : Continuous g1).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    have hpoly : ‖((N : ℝ) : ℂ) * (z s) ^ 3 / 3 - (k : ℂ) * z s‖ ≤
        (N : ℝ) * |s| ^ 3 + (k : ℝ) * |s| ^ 1 := by
      calc ‖((N : ℝ) : ℂ) * (z s) ^ 3 / 3 - (k : ℂ) * z s‖
          ≤ ‖((N : ℝ) : ℂ) * (z s) ^ 3 / 3‖ + ‖(k : ℂ) * z s‖ := norm_sub_le _ _
        _ = (N : ℝ) * |s| ^ 3 / 3 + (k : ℝ) * |s| := by simp [norm_pow, hz_norm]
        _ ≤ (N : ℝ) * |s| ^ 3 + (k : ℝ) * |s| ^ 1 := by
            rw [pow_one]; linarith [mul_nonneg hNpos.le (pow_nonneg (abs_nonneg s) 3)]
    dsimp only [g1]; rw [norm_mul, norm_mul, hP_norm, one_mul]
    exact (mul_le_mul (norm_exp_neg_nat_mul_sq_le hb_re.ge s) hpoly (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (by ring)
  refine ⟨hsplit ▸ hg0_int.add hg1_int, ?_⟩
  have hg1_zero : ∫ s : ℝ, g1 s = 0 := integral_odd_eq_zero fun s ↦ by
    dsimp only [g1, z]; rw [Complex.ofReal_neg, neg_sq]; ring
  rw [hsplit, integral_add hg0_int hg1_int, hg1_zero, add_zero]
  dsimp only [g0]; rw [integral_const_mul]
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hcov := Measure.integral_comp_div
    (fun s : ℝ ↦ Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2)) (Real.sqrt (N : ℝ))
  rw [abs_of_pos hsqN, Complex.real_smul] at hcov
  have hpt0 : ∀ t : ℝ,
      Complex.exp (-((N : ℝ) : ℂ) * b * ((t / Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ 2) =
      Complex.exp (-b * (t : ℂ) ^ 2) := fun t ↦ by
    congr 1
    have hsqC : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ 2 = ((N : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hNpos.le]
    have hNC : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
    rw [Complex.ofReal_div, div_pow, hsqC]; field_simp [hNC]
  simp_rw [hpt0] at hcov
  have hint_g : ∫ s : ℝ, Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) =
      (((N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 - θ / 2 : ℝ) : ℂ)) := by
    have hne : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqN.ne'
    have h1 : ∫ s : ℝ, Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) =
        (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
          ∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2) := by
      rw [Complex.ofReal_inv, hcov]; field_simp [hne]
    rw [h1, show (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2)) =
        ((Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 4 - θ / 2 : ℝ) : ℂ)) from
        integral_gaussian_complex_bulk hθ0 hθpi,
      show (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ) ^ (-(1 : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le, neg_div]]
    push_cast; ring
  have hphase_add : P * Complex.exp (Complex.I * ((Real.pi / 4 - θ / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((hermiteBulkPhase N θ + (k : ℝ) * θ : ℝ) : ℂ)) := by
    simp only [P, ← Complex.exp_add]; congr 1
    rw [hermiteBulkPhase_def, Nat.cast_sub hk]; push_cast; ring
  rw [hint_g]
  calc P * ((((N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 4 - θ / 2 : ℝ) : ℂ)))
      = (((N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
          (P * Complex.exp (Complex.I * ((Real.pi / 4 - θ / 2 : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hphase_add]

private lemma norm_bulk_taylor_diff_le {N k : ℕ} (hN1 : 1 ≤ N) {z : ℂ} {s : ℝ}
    (hz_norm : ‖z‖ = |s|) (hs_half : |s| ≤ 1 / 2) (hNs3 : (N : ℝ) * |s| ^ 3 ≤ 1) :
    let R4 : ℂ := Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)
    let Ck : ℝ := (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2
    let Mk : ℝ := 3 * Ck + ((k : ℝ) + 1) + (k : ℝ)
    ‖(1 + z)⁻¹ ^ k * Complex.exp (((N : ℝ) : ℂ) * (z ^ 3 / 3 + R4)) -
      (1 + ((N : ℝ) : ℂ) * z ^ 3 / 3 - (k : ℂ) * z)‖ ≤
      Mk * (|s| ^ 2 + (N : ℝ) * |s| ^ 4 + (N : ℝ) ^ 2 * |s| ^ 6) := by
  intro R4 Ck Mk
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hz_half : ‖z‖ ≤ 1 / 2 := hz_norm ▸ hs_half
  have hR4 : ‖R4‖ ≤ |s| ^ 4 / 2 := by
    simpa [hz_norm] using norm_log_one_add_sub_cubic_le hz_half
  set w : ℂ := ((N : ℝ) : ℂ) * (z ^ 3 / 3 + R4)
  have hw_le : ‖w‖ ≤ (N : ℝ) * |s| ^ 3 := by
    have h1 : ‖z ^ 3 / 3 + R4‖ ≤ |s| ^ 3 / 3 + |s| ^ 4 / 2 :=
      (norm_add_le _ _).trans (by rw [norm_div, norm_pow, hz_norm, Complex.norm_ofNat]; linarith)
    have h2 : |s| ^ 3 / 3 + |s| ^ 4 / 2 ≤ |s| ^ 3 := by
      have h4 : |s| ^ 4 ≤ (1 / 2) * |s| ^ 3 := by
        rw [pow_succ]; nlinarith [pow_nonneg (abs_nonneg s) 3]
      nlinarith [pow_nonneg (abs_nonneg s) 3]
    calc ‖w‖ = (N : ℝ) * ‖z ^ 3 / 3 + R4‖ := by
          simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos]
      _ ≤ (N : ℝ) * |s| ^ 3 := mul_le_mul_of_nonneg_left (h1.trans h2) hNpos.le
  have hw1 : ‖w‖ ≤ 1 := hw_le.trans hNs3
  have hexp_w_sub : ‖Complex.exp w - (1 + ((N : ℝ) : ℂ) * z ^ 3 / 3)‖ ≤
      (N : ℝ) * |s| ^ 4 / 2 + (N : ℝ) ^ 2 * |s| ^ 6 := by
    have hsq := Complex.exp_bound_sq 0 w hw1
    simp only [zero_add, Complex.exp_zero, norm_one, one_mul, smul_eq_mul, mul_one] at hsq
    rw [show Complex.exp w - (1 + ((N : ℝ) : ℂ) * z ^ 3 / 3) =
      (Complex.exp w - 1 - w) + ((N : ℝ) : ℂ) * R4 by simp only [w]; ring]
    calc ‖(Complex.exp w - 1 - w) + ((N : ℝ) : ℂ) * R4‖
        ≤ ‖Complex.exp w - 1 - w‖ + ‖((N : ℝ) : ℂ) * R4‖ := norm_add_le _ _
      _ ≤ ‖w‖ ^ 2 + (N : ℝ) * (|s| ^ 4 / 2) := by
          refine add_le_add hsq ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos]
          exact mul_le_mul_of_nonneg_left hR4 hNpos.le
      _ ≤ ((N : ℝ) * |s| ^ 3) ^ 2 + (N : ℝ) * (|s| ^ 4 / 2) := by gcongr
      _ = (N : ℝ) * |s| ^ 4 / 2 + (N : ℝ) ^ 2 * |s| ^ 6 := by ring
  have hexp_w_norm : ‖Complex.exp w‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw1)).trans he3
  have hinv_sub : ‖(1 + z)⁻¹ ^ k - (1 - (k : ℂ) * z)‖ ≤ Ck * |s| ^ 2 := by
    simpa [Ck, hz_norm] using norm_inv_pow_sub_one_sub_linear_le k hz_half
  have h1kz_norm : ‖1 - (k : ℂ) * z‖ ≤ (k : ℝ) + 1 := by
    calc ‖1 - (k : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(k : ℂ) * z‖ := norm_sub_le _ _
      _ = 1 + (k : ℝ) * |s| := by simp [hz_norm]
      _ ≤ (k : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcross : ‖((k : ℂ) * z) * (((N : ℝ) : ℂ) * z ^ 3 / 3)‖ ≤
      (k : ℝ) * ((N : ℝ) * |s| ^ 4) := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hNpos, hz_norm, Complex.norm_ofNat]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (mul_nonneg hNpos.le (pow_nonneg (abs_nonneg s) 4))]
  rw [show (1 + z)⁻¹ ^ k * Complex.exp w - (1 + ((N : ℝ) : ℂ) * z ^ 3 / 3 - (k : ℂ) * z) =
    ((1 + z)⁻¹ ^ k - (1 - (k : ℂ) * z)) * Complex.exp w +
    (1 - (k : ℂ) * z) * (Complex.exp w - (1 + ((N : ℝ) : ℂ) * z ^ 3 / 3)) -
    ((k : ℂ) * z) * (((N : ℝ) : ℂ) * z ^ 3 / 3) by ring]
  calc ‖((1 + z)⁻¹ ^ k - (1 - (k : ℂ) * z)) * Complex.exp w +
          (1 - (k : ℂ) * z) * (Complex.exp w - (1 + ((N : ℝ) : ℂ) * z ^ 3 / 3)) -
          ((k : ℂ) * z) * (((N : ℝ) : ℂ) * z ^ 3 / 3)‖
      ≤ ‖((1 + z)⁻¹ ^ k - (1 - (k : ℂ) * z)) * Complex.exp w‖ +
        ‖(1 - (k : ℂ) * z) * (Complex.exp w - (1 + ((N : ℝ) : ℂ) * z ^ 3 / 3))‖ +
        ‖((k : ℂ) * z) * (((N : ℝ) : ℂ) * z ^ 3 / 3)‖ := by
          refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
    _ ≤ (Ck * |s| ^ 2) * 3 +
          ((k : ℝ) + 1) * ((N : ℝ) * |s| ^ 4 / 2 + (N : ℝ) ^ 2 * |s| ^ 6) +
        (k : ℝ) * ((N : ℝ) * |s| ^ 4) := by
          rw [norm_mul, norm_mul]
          exact add_le_add (add_le_add
            (mul_le_mul hinv_sub hexp_w_norm (norm_nonneg _) (by positivity))
            (mul_le_mul h1kz_norm hexp_w_sub (norm_nonneg _) (by positivity))) hcross
    _ ≤ Mk * (|s| ^ 2 + (N : ℝ) * |s| ^ 4 + (N : ℝ) ^ 2 * |s| ^ 6) := by
          simp only [Mk]
          have h1 : 0 ≤ Ck := by positivity
          have h2 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have h3 : 0 ≤ |s| ^ 2 := by positivity
          have h4 : 0 ≤ (N : ℝ) * |s| ^ 4 := by positivity
          have h5 : 0 ≤ (N : ℝ) ^ 2 * |s| ^ 6 := by positivity
          nlinarith

private lemma norm_inner_bulkIntegrand_sub_le {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (k : ℕ) :
    ∃ C_loc > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ θ ∈ Icc δ (Real.pi - δ),
        let rN : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 5)
        rN ≤ min (1 / 2) (Real.sin δ / 2) ∧
        ‖(∫ u in Icc (Real.sin θ - rN) (Real.sin θ + rN), bulkIntegrand N k θ u) -
          (((N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((hermiteBulkPhase N θ + (k : ℝ) * θ : ℝ) : ℂ))‖ ≤
          C_loc / (N : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  set a : ℝ := Real.sin δ ^ 2
  have ha : 0 < a := by positivity
  set Ck : ℝ := (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ 2
  set Mk : ℝ := 3 * Ck + ((k : ℝ) + 1) + (k : ℝ)
  set I2 : ℝ := ∫ t : ℝ, |t| ^ 2 * Real.exp (-a * t ^ 2)
  set I4 : ℝ := ∫ t : ℝ, |t| ^ 4 * Real.exp (-a * t ^ 2)
  set I6 : ℝ := ∫ t : ℝ, |t| ^ 6 * Real.exp (-a * t ^ 2)
  set J0 : ℝ := ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2)
  set J1 : ℝ := ∫ t : ℝ, |t| ^ 1 * Real.exp (-(a / 2) * t ^ 2)
  set J3 : ℝ := ∫ t : ℝ, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)
  set C_tail : ℝ := (24 / ((a / 2) / 2) ^ 4) ^ 2 * (J0 + (k : ℝ) * J1 + J3)
  set C_loc : ℝ := Mk * (I2 + I4 + I6) + C_tail + 1
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ by positivity
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ ↦ by positivity
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ ↦ by positivity
  have hJ0_nn : 0 ≤ J0 := integral_nonneg fun _ ↦ by positivity
  have hJ1_nn : 0 ≤ J1 := integral_nonneg fun _ ↦ by positivity
  have hJ3_nn : 0 ≤ J3 := integral_nonneg fun _ ↦ by positivity
  have hCloc_pos : 0 < C_loc := by
    have : 0 ≤ Mk * (I2 + I4 + I6) := by positivity
    have : 0 ≤ C_tail := by positivity
    linarith
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(2 : ℝ) / 5)) atTop (𝓝 0) := by
    simpa [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2
    (min (1 / 2) (Real.sin δ / 2)) (lt_min (by norm_num) (half_pos hsinδ)))
  refine ⟨C_loc, hCloc_pos, max (2 * k + 1) N₁, le_max_left _ _, fun N hN θ hθ ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hkN : k ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hθ0 : 0 < θ := lt_of_lt_of_le hδ0 hθ.1
  have hθpi : θ < Real.pi := lt_of_le_of_lt hθ.2 (by linarith)
  have hsin_ge : Real.sin δ ≤ Real.sin θ := sin_ge_of_mem_Icc hδ0 hδpi hθ
  set rN : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 5)
  have hrN_le : rN ≤ min (1 / 2) (Real.sin δ / 2) :=
    (hN₁ N (le_trans (le_max_right _ _) hN)).le
  refine ⟨hrN_le, ?_⟩
  have hrN_half : rN ≤ 1 / 2 := hrN_le.trans (min_le_left _ _)
  have hrN_pos : 0 < rN := Real.rpow_pos_of_pos hNpos _
  set eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set b : ℂ := ((Real.sin θ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ))
  set P : ℂ := Complex.exp (Complex.I * ((((N : ℝ) / 2) * Real.sin (2 * θ) -
    ((N - k : ℕ) : ℝ) * θ : ℝ) : ℂ))
  set z : ℝ → ℂ := fun s ↦ -Complex.I * (s : ℂ) * eθ
  let model : ℝ → ℂ := fun s ↦ P * Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2) *
    (1 + ((N : ℝ) : ℂ) * (z s) ^ 3 / 3 - (k : ℂ) * z s)
  have hP_norm : ‖P‖ = 1 := by simp only [P, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hz_norm : ∀ s : ℝ, ‖z s‖ = |s| := fun s ↦ by
    have heθ : ‖eθ‖ = 1 := by
      simp [eθ, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    simp [z, heθ, Complex.norm_real, Real.norm_eq_abs]
  have ha_le_b : a ≤ b.re := by
    have hb_re : b.re = Real.sin θ ^ 2 := by
      simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_comm Complex.I ((θ - Real.pi / 2 : ℝ) : ℂ), Complex.exp_ofReal_mul_I_re]
      rw [show θ - Real.pi / 2 = -(Real.pi / 2 - θ) by ring, Real.cos_neg,
        Real.cos_pi_div_two_sub, sq]
    rw [hb_re]; exact pow_le_pow_left₀ hsinδ.le hsin_ge 2
  obtain ⟨hmodel_integrable, hmodel_int⟩ := bulk_model_integral_eq hN1 hkN hθ0 hθpi
  have hshift : ∫ u in Icc (Real.sin θ - rN) (Real.sin θ + rN), bulkIntegrand N k θ u =
      ∫ s in Icc (-rN) rN, bulkIntegrand N k θ (Real.sin θ + s) := by
    simpa only [← sub_eq_add_neg] using
      setIntegral_comp_add_left_Icc (bulkIntegrand N k θ) (Real.sin θ) (-rN) rN
  have hmodel_split := integral_add_compl (measurableSet_Icc (a := -rN) (b := rN)) hmodel_integrable
  have hNr3 : (N : ℝ) * rN ^ 3 ≤ 1 := by
    have hr3 : (N : ℝ) * rN ^ 3 = (N : ℝ) ^ (-(1 : ℝ) / 5) := by
      simp only [rN]
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(2 : ℝ) / 5)), ← Real.rpow_mul hNpos.le]
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    rw [hr3]; exact Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
  have hinner_bd : ‖(∫ s in Icc (-rN) rN, bulkIntegrand N k θ (Real.sin θ + s)) -
      ∫ s in Icc (-rN) rN, model s‖ ≤ Mk * (I2 + I4 + I6) / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hbi_int : IntegrableOn (fun s ↦ bulkIntegrand N k θ (Real.sin θ + s)) (Icc (-rN) rN) :=
      ((integrable_bulkIntegrand hN1 θ).comp_add_left (Real.sin θ)).integrableOn
    rw [← integral_sub hbi_int hmodel_integrable.integrableOn]
    let dom : ℝ → ℝ := fun s ↦
      Mk * (|s| ^ 2 + (N : ℝ) * |s| ^ 4 + (N : ℝ) ^ 2 * |s| ^ 6) *
        Real.exp (-((N : ℝ) * a) * s ^ 2)
    have h2 := integrable_abs_pow_exp_neg_sq 2 (mul_pos hNpos ha)
    have h4 := (integrable_abs_pow_exp_neg_sq 4 (mul_pos hNpos ha)).const_mul (N : ℝ)
    have h6 := (integrable_abs_pow_exp_neg_sq 6 (mul_pos hNpos ha)).const_mul ((N : ℝ) ^ 2)
    have hdom_int : Integrable dom := by
      refine (((h2.add h4).add h6).const_mul Mk).congr (ae_of_all _ fun s ↦ ?_)
      simp only [dom, Pi.add_apply]; ring
    have hpt_diff : ∀ s ∈ Icc (-rN) rN,
        ‖bulkIntegrand N k θ (Real.sin θ + s) - model s‖ ≤ dom s := fun s hs ↦ by
      have hs_rN : |s| ≤ rN := abs_le.mpr hs
      have hs_half : |s| ≤ 1 / 2 := hs_rN.trans hrN_half
      have hNs3 : (N : ℝ) * |s| ^ 3 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_rN 3) hNpos.le).trans hNr3
      rw [bulkIntegrand_saddle_factor hkN hs_half]
      dsimp only [model, dom]
      rw [← mul_sub, norm_mul, norm_mul, hP_norm, one_mul]
      exact (mul_le_mul (norm_exp_neg_nat_mul_sq_le ha_le_b s)
        (norm_bulk_taylor_diff_le hN1 (hz_norm s) hs_half hNs3)
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hle1 : ‖∫ s in Icc (-rN) rN, (bulkIntegrand N k θ (Real.sin θ + s) - model s)‖ ≤
        ∫ s : ℝ, dom s :=
      (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on (hbi_int.sub hmodel_integrable.integrableOn).norm hdom_int.integrableOn
          measurableSet_Icc hpt_diff).trans <|
          setIntegral_le_integral hdom_int (ae_of_all _ fun s ↦ by dsimp only [dom]; positivity)
    have hdom_eval : ∫ s : ℝ, dom s = Mk * (I2 + I4 + I6) / (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have heq_f : dom = fun s ↦ Mk * ((|s| ^ 2 * Real.exp (-((N : ℝ) * a) * s ^ 2) +
          (N : ℝ) * (|s| ^ 4 * Real.exp (-((N : ℝ) * a) * s ^ 2))) +
          (N : ℝ) ^ 2 * (|s| ^ 6 * Real.exp (-((N : ℝ) * a) * s ^ 2))) :=
        funext fun s ↦ by dsimp only [dom]; ring
      rw [heq_f, integral_const_mul]
      rw [integral_add (f := fun s ↦ |s| ^ 2 * Real.exp (-((N : ℝ) * a) * s ^ 2) +
            (N : ℝ) * (|s| ^ 4 * Real.exp (-((N : ℝ) * a) * s ^ 2)))
          (g := fun s ↦ (N : ℝ) ^ 2 * (|s| ^ 6 * Real.exp (-((N : ℝ) * a) * s ^ 2)))
          (h2.add h4) h6,
        integral_add (f := fun s ↦ |s| ^ 2 * Real.exp (-((N : ℝ) * a) * s ^ 2))
          (g := fun s ↦ (N : ℝ) * (|s| ^ 4 * Real.exp (-((N : ℝ) * a) * s ^ 2))) h2 h4,
        integral_const_mul, integral_const_mul,
        integral_abs_pow_exp_neg_mul_sq 2 ha hN1,
        integral_abs_pow_exp_neg_mul_sq 4 ha hN1,
        integral_abs_pow_exp_neg_mul_sq 6 ha hN1]
      have hp2 : (N : ℝ) ^ (-(((2 : ℕ) : ℝ) + 1) / 2) =
          ((N : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hNpos.le]; congr 1; norm_num
      have hp4 : (N : ℝ) * (N : ℝ) ^ (-(((4 : ℕ) : ℝ) + 1) / 2) =
          ((N : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hNpos.le]; nth_rw 1 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      have hp6 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(((6 : ℕ) : ℝ) + 1) / 2) =
          ((N : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hNpos.le, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
        congr 1; norm_num
      rw [show -((((2 : ℕ) : ℝ) + 1) / 2) = -(((2 : ℕ) : ℝ) + 1) / 2 by ring,
        show -((((4 : ℕ) : ℝ) + 1) / 2) = -(((4 : ℕ) : ℝ) + 1) / 2 by ring,
        show -((((6 : ℕ) : ℝ) + 1) / 2) = -(((6 : ℕ) : ℝ) + 1) / 2 by ring,
        hp2, ← mul_assoc, hp4, ← mul_assoc, hp6, div_eq_mul_inv]
      simp only [I2, I4, I6]; ring
    exact hle1.trans_eq hdom_eval
  have htail_bd :
      ‖∫ s in (Icc (-rN) rN)ᶜ, model s‖ ≤ C_tail / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    let tdom : ℝ → ℝ := fun s ↦ Real.exp (-(a / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
      (1 + (k : ℝ) * |s| ^ 1 + (N : ℝ) * |s| ^ 3) * Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2)
    have ht0 := integrable_exp_neg_mul_sq (mul_pos hNpos (half_pos ha))
    have ht1 := (integrable_abs_pow_exp_neg_sq 1 (mul_pos hNpos (half_pos ha))).const_mul (k : ℝ)
    have ht3 := (integrable_abs_pow_exp_neg_sq 3 (mul_pos hNpos (half_pos ha))).const_mul (N : ℝ)
    have htdom_int : Integrable tdom := by
      refine (((ht0.add ht1).add ht3).const_mul
        (Real.exp (-(a / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)))).congr (ae_of_all _ fun s ↦ ?_)
      simp only [tdom, Pi.add_apply]; ring
    have hpt_tail : ∀ s ∈ (Icc (-rN) rN)ᶜ, ‖model s‖ ≤ tdom s := fun s hs ↦ by
      have hs_gt : rN < |s| := by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hrN2 : (N : ℝ) * rN ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 5) := by
        simp only [rN]
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-(2 : ℝ) / 5)), ← Real.rpow_mul hNpos.le]
        nth_rw 1 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; norm_num
      have hs2_ge : rN ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs s]; exact pow_le_pow_left₀ hrN_pos.le hs_gt.le 2
      have hexp_norm : ‖Complex.exp (-((N : ℝ) : ℂ) * b * (s : ℂ) ^ 2)‖ ≤
          Real.exp (-(a / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
            Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2) := by
        refine (norm_exp_neg_nat_mul_sq_le ha_le_b s).trans ?_
        rw [← Real.exp_add, ← hrN2]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hNpos.le (sub_nonneg.mpr hs2_ge)])
      have hpoly : ‖1 + ((N : ℝ) : ℂ) * (z s) ^ 3 / 3 - (k : ℂ) * z s‖ ≤
          1 + (k : ℝ) * |s| ^ 1 + (N : ℝ) * |s| ^ 3 := by
        calc ‖1 + ((N : ℝ) : ℂ) * (z s) ^ 3 / 3 - (k : ℂ) * z s‖
            ≤ ‖1 + ((N : ℝ) : ℂ) * (z s) ^ 3 / 3‖ + ‖(k : ℂ) * z s‖ :=
              norm_sub_le _ _
          _ ≤ ‖(1 : ℂ)‖ + ‖((N : ℝ) : ℂ) * (z s) ^ 3 / 3‖ +
                ‖(k : ℂ) * z s‖ := by
              gcongr; exact norm_add_le _ _
          _ = 1 + (N : ℝ) * |s| ^ 3 / 3 + (k : ℝ) * |s| := by simp [norm_pow, hz_norm]
          _ ≤ 1 + (k : ℝ) * |s| ^ 1 + (N : ℝ) * |s| ^ 3 := by
              rw [pow_one]; linarith [mul_nonneg hNpos.le (pow_nonneg (abs_nonneg s) 3)]
      dsimp only [model, tdom]; rw [norm_mul, norm_mul, hP_norm, one_mul]
      exact (mul_le_mul hexp_norm hpoly (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hle1 : ‖∫ s in (Icc (-rN) rN)ᶜ, model s‖ ≤ ∫ s : ℝ, tdom s :=
      (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on hmodel_integrable.norm.integrableOn htdom_int.integrableOn
          measurableSet_Icc.compl hpt_tail).trans <|
          setIntegral_le_integral htdom_int (ae_of_all _ fun s ↦ by dsimp only [tdom]; positivity)
    have htdom_le : ∫ s : ℝ, tdom s ≤
        Real.exp (-(a / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) * (J0 + (k : ℝ) * J1 + J3) := by
      have heq_t : tdom = fun s ↦ Real.exp (-(a / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) *
          ((Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2) +
            (k : ℝ) * (|s| ^ 1 * Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2))) +
            (N : ℝ) * (|s| ^ 3 * Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2))) :=
        funext fun s ↦ by dsimp only [tdom]; ring
      rw [heq_t, integral_const_mul]
      rw [integral_add (f := fun s ↦ Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2) +
            (k : ℝ) * (|s| ^ 1 * Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2)))
          (g := fun s ↦ (N : ℝ) * (|s| ^ 3 * Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2)))
          (ht0.add ht1) ht3,
        integral_add (f := fun s ↦ Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2))
          (g := fun s ↦ (k : ℝ) * (|s| ^ 1 * Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2)))
          ht0 ht1,
        integral_const_mul, integral_const_mul,
        show ∫ s : ℝ, Real.exp (-((N : ℝ) * (a / 2)) * s ^ 2) =
            (N : ℝ) ^ (-(1 : ℝ) / 2) * J0 by
          simpa [J0, neg_div] using integral_abs_pow_exp_neg_mul_sq 0 (half_pos ha) hN1,
        integral_abs_pow_exp_neg_mul_sq 1 (half_pos ha) hN1,
        integral_abs_pow_exp_neg_mul_sq 3 (half_pos ha) hN1]
      have hN_m12 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
      have hN_m1 : (N : ℝ) ^ (-((((1 : ℕ) : ℝ) + 1) / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
      have hN_m2 : (N : ℝ) * (N : ℝ) ^ (-((((3 : ℕ) : ℝ) + 1) / 2)) ≤ 1 := by
        have heq : (N : ℝ) * (N : ℝ) ^ (-((((3 : ℕ) : ℝ) + 1) / 2)) =
            (N : ℝ) ^ (-(1 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hNpos]; congr 1; norm_num
        rw [heq]; exact Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hc0 : (N : ℝ) ^ (-(1 : ℝ) / 2) * J0 ≤ J0 :=
        mul_le_of_le_one_left hJ0_nn hN_m12
      have hc1 : (k : ℝ) * ((N : ℝ) ^ (-((((1 : ℕ) : ℝ) + 1) / 2)) * J1) ≤
          (k : ℝ) * J1 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ1_nn hN_m1) (Nat.cast_nonneg k)
      have hc3 : (N : ℝ) * ((N : ℝ) ^ (-((((3 : ℕ) : ℝ) + 1) / 2)) * J3) ≤ J3 := by
        rw [← mul_assoc]; exact mul_le_of_le_one_left hJ3_nn hN_m2
      linarith
    have hJsum_nn : 0 ≤ J0 + (k : ℝ) * J1 + J3 :=
      add_nonneg (add_nonneg hJ0_nn (mul_nonneg (Nat.cast_nonneg k) hJ1_nn)) hJ3_nn
    calc ‖∫ s in (Icc (-rN) rN)ᶜ, model s‖
        ≤ Real.exp (-(a / 2) * (N : ℝ) ^ ((1 : ℝ) / 5)) * (J0 + (k : ℝ) * J1 + J3) :=
          hle1.trans htdom_le
      _ ≤ ((24 / ((a / 2) / 2) ^ 4) ^ 2 / (N : ℝ) ^ ((3 : ℝ) / 2)) *
            (J0 + (k : ℝ) * J1 + J3) :=
          mul_le_mul_of_nonneg_right (exp_neg_mul_rpow_le (half_pos ha) hN1) hJsum_nn
      _ = C_tail / (N : ℝ) ^ ((3 : ℝ) / 2) := by simp only [C_tail]; ring
  rw [hshift, ← hmodel_int, ← hmodel_split]
  rw [show (∫ s in Icc (-rN) rN, bulkIntegrand N k θ (Real.sin θ + s)) -
      ((∫ s in Icc (-rN) rN, model s) + ∫ s in (Icc (-rN) rN)ᶜ, model s) =
      ((∫ s in Icc (-rN) rN, bulkIntegrand N k θ (Real.sin θ + s)) -
        ∫ s in Icc (-rN) rN, model s) - ∫ s in (Icc (-rN) rN)ᶜ, model s by ring]
  calc ‖((∫ s in Icc (-rN) rN, bulkIntegrand N k θ (Real.sin θ + s)) -
          ∫ s in Icc (-rN) rN, model s) - ∫ s in (Icc (-rN) rN)ᶜ, model s‖
      ≤ ‖(∫ s in Icc (-rN) rN, bulkIntegrand N k θ (Real.sin θ + s)) -
          ∫ s in Icc (-rN) rN, model s‖ +
        ‖∫ s in (Icc (-rN) rN)ᶜ, model s‖ := norm_sub_le _ _
    _ ≤ Mk * (I2 + I4 + I6) / (N : ℝ) ^ ((3 : ℝ) / 2) +
        C_tail / (N : ℝ) ^ ((3 : ℝ) / 2) := add_le_add hinner_bd htail_bd
    _ ≤ C_loc / (N : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by simp only [C_loc]; linarith) (by positivity)

/-- **Uniform bulk Plancherel--Rotach asymptotic**: for `0 < δ < π / 2` and `k : ℕ`, there exist
`C > 0` and `N₀ ≥ 2 k + 1` such that for all `N ≥ N₀` and `θ ∈ [δ, π - δ]`,
`|ψ_{N - k}(√(2 N) cos θ) - √(2 / π) (2 N)^{-1/4} (sin θ)^{-1/2} cos(Φ_N(θ) + k θ)|`
is bounded by `C / N^{5/4}`. -/
theorem exists_abs_hermiteFunction_sub_plancherelRotach_le {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) (k : ℕ) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ θ ∈ Icc δ (Real.pi - δ),
        |TauCeti.hermiteFunction (N - k) (Real.sqrt (2 * (N : ℝ)) * Real.cos θ) -
          Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
            (Real.sin θ) ^ (-(1 : ℝ) / 2) *
            Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ)| ≤
          C / (N : ℝ) ^ ((5 : ℝ) / 4) := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  obtain ⟨C_out, hCout_pos, hCout⟩ := norm_outer_bulkIntegrand_integral_le hδ0 hδpi k
  obtain ⟨C_loc, hCloc_pos, N₀, hN₀_ge, hCloc⟩ :=
    norm_inner_bulkIntegrand_sub_le hδ0 hδpi k
  set C_st : ℝ := 1 / (24 * Real.pi ^ ((1 : ℝ) / 4))
  set B_pref : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) * 2
  set B_st : ℝ := Real.pi ^ (-(1 : ℝ) / 4) + C_st
  set B_int : ℝ := Real.sqrt (Real.pi / Real.sin δ)
  set C : ℝ := B_pref * B_st * (C_loc + C_out) +
    B_pref * B_int * (B_st * (k : ℝ) ^ 2 + C_st) + 1
  refine ⟨C, by positivity, N₀, hN₀_ge, fun N hN θ hθ ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hkN : k ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hsin_ge : Real.sin δ ≤ Real.sin θ := sin_ge_of_mem_Icc hδ0 hδpi hθ
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsinδ hsin_ge
  set rN : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 5)
  obtain ⟨hrN_le, hloc_bd⟩ := hCloc N hN θ hθ
  have hout_bd := hCout N (by omega) θ hθ
  set S_in : Set ℝ := Icc (Real.sin θ - rN) (Real.sin θ + rN)
  set S_out : Set ℝ := {u : ℝ | 0 < u ∧ rN < |u - Real.sin θ|}
  have hrN_sin : rN ≤ Real.sin δ / 2 := hrN_le.trans (min_le_right _ _)
  have hS_union : Ioi (0 : ℝ) = S_in ∪ S_out := by
    ext u; simp only [S_in, S_out, mem_Ioi, mem_union, mem_Icc, mem_ofPred_eq]
    constructor
    · intro hu
      rcases le_or_gt |u - Real.sin θ| rN with h | h
      · exact Or.inl ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
      · exact Or.inr ⟨hu, h⟩
    · rintro (⟨h1, _⟩ | ⟨hu, _⟩)
      · linarith
      · exact hu
  have hS_disj : Disjoint S_in S_out :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
      have : |u - Real.sin θ| ≤ rN := abs_le.mpr ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
      linarith [hu2.2]
  have hS_out_meas : MeasurableSet S_out :=
    measurableSet_Ioi.inter
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hint_all := integrable_bulkIntegrand (k := k) hN1 θ
  have hsplit_Ioi : ∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u =
      (∫ u in S_in, bulkIntegrand N k θ u) + ∫ u in S_out, bulkIntegrand N k θ u := by
    rw [hS_union, setIntegral_union hS_disj hS_out_meas hint_all.integrableOn hint_all.integrableOn]
  set M_c : ℂ :=
    (((N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((hermiteBulkPhase N θ + (k : ℝ) * θ : ℝ) : ℂ))
  have hM_re : M_c.re = (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) *
      Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ) := by
    simp only [M_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hI_diff : |(∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re - M_c.re| ≤
      (C_loc + C_out) / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hsplit_Ioi, show (∫ u in S_in, bulkIntegrand N k θ u) +
        (∫ u in S_out, bulkIntegrand N k θ u) - M_c =
        ((∫ u in S_in, bulkIntegrand N k θ u) - M_c) +
          ∫ u in S_out, bulkIntegrand N k θ u by ring]
    exact (norm_add_le _ _).trans <|
      (add_le_add hloc_bd hout_bd).trans_eq (add_div _ _ _).symm
  set P_N : ℝ := ∏ j ∈ Finset.range k, Real.sqrt (1 - (j : ℝ) / (N : ℝ))
  set S_N : ℝ := (Stirling.stirlingSeq N) ^ (-(1 : ℝ) / 2)
  have hP_nonneg : 0 ≤ P_N := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hP_le1 : P_N ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ ?_
    exact Real.sqrt_le_one.mpr (by linarith [div_nonneg (Nat.cast_nonneg j) hNpos.le])
  have hP_gap : |P_N - 1| ≤ (k : ℝ) ^ 2 / (N : ℝ) := abs_one_sub_prod_sqrt_le hN1 k hkN
  have hS_gap : |S_N - Real.pi ^ (-(1 : ℝ) / 4)| ≤ C_st / (N : ℝ) :=
    abs_inv_sqrt_stirlingSeq_sub_le hN1
  have hS_nn : 0 ≤ S_N := by
    refine Real.rpow_nonneg ?_ _
    cases N with | zero => omega | succ m => exact (Stirling.stirlingSeq'_pos m).le
  have hS_le : S_N ≤ B_st := by
    have h1 : S_N - Real.pi ^ (-(1 : ℝ) / 4) ≤ C_st / (N : ℝ) := (abs_le.mp hS_gap).2
    have h2 : C_st / (N : ℝ) ≤ C_st := div_le_self (by positivity) hNge1
    simp only [B_st]; linarith
  have hSP_gap : |S_N * P_N - Real.pi ^ (-(1 : ℝ) / 4)| ≤
      (B_st * (k : ℝ) ^ 2 + C_st) / (N : ℝ) := by
    rw [show S_N * P_N - Real.pi ^ (-(1 : ℝ) / 4) =
      S_N * (P_N - 1) + (S_N - Real.pi ^ (-(1 : ℝ) / 4)) by ring]
    calc |S_N * (P_N - 1) + (S_N - Real.pi ^ (-(1 : ℝ) / 4))|
        ≤ |S_N * (P_N - 1)| + |S_N - Real.pi ^ (-(1 : ℝ) / 4)| := abs_add_le _ _
      _ = S_N * |P_N - 1| + |S_N - Real.pi ^ (-(1 : ℝ) / 4)| := by
          rw [abs_mul, abs_of_nonneg hS_nn]
      _ ≤ B_st * ((k : ℝ) ^ 2 / (N : ℝ)) + C_st / (N : ℝ) :=
          add_le_add (mul_le_mul hS_le hP_gap (abs_nonneg _) (by positivity)) hS_gap
      _ = (B_st * (k : ℝ) ^ 2 + C_st) / (N : ℝ) := by ring
  have hM_re_le : |M_c.re| ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) * B_int := by
    rw [hM_re, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (Real.pi / Real.sin θ) ≤ B_int :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hsinδ hsin_ge)
    calc (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / Real.sin θ) *
            |Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ)|
        ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) * B_int * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.abs_cos_le_one _)
            (abs_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) / 2) * B_int := mul_one _
  have hmain_eq : (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * Real.pi ^ (-(1 : ℝ) / 4) * M_c.re =
      Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
        (Real.sin θ) ^ (-(1 : ℝ) / 2) * Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ) := by
    rw [hM_re]
    have h2pos : (0 : ℝ) < 2 := two_pos
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2) =
        (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h2 : (2 : ℝ) ^ (-(3 : ℝ) / 4) * 2 = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
      nth_rw 2 [← Real.rpow_one (2 : ℝ)]; rw [← Real.rpow_add h2pos]; norm_num
    have h3 : Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(1 : ℝ) / 4) * Real.sqrt Real.pi =
        Real.pi ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi_pos, ← Real.rpow_add hpi_pos]; norm_num
    have h4 : Real.sqrt (Real.pi / Real.sin θ) =
        Real.sqrt Real.pi * (Real.sin θ) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_div hpi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow (Real.sin θ),
        ← Real.rpow_neg hsin_pos.le, neg_div]
    have h5 : Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) =
        (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.pi ^ (-(1 : ℝ) / 2) *
          (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_div h2pos.le, Real.mul_rpow h2pos.le hNpos.le, div_eq_mul_inv,
        Real.sqrt_eq_rpow 2, Real.sqrt_eq_rpow Real.pi, ← Real.rpow_neg hpi_pos.le,
        show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by norm_num]
      calc (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) *
              ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 4))
          = ((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) *
              Real.pi ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by ring
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.pi ^ (-(1 : ℝ) / 2) *
              (N : ℝ) ^ (-(1 : ℝ) / 4) := by
            rw [← Real.rpow_add h2pos]; norm_num
    rw [h4, h5]; simp only [B_pref]
    calc (N : ℝ) ^ ((1 : ℝ) / 4) *
            ((2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) * 2) *
            Real.pi ^ (-(1 : ℝ) / 4) *
            ((N : ℝ) ^ (-(1 : ℝ) / 2) * (Real.sqrt Real.pi * (Real.sin θ) ^ (-(1 : ℝ) / 2)) *
              Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ))
        = ((2 : ℝ) ^ (-(3 : ℝ) / 4) * 2) *
            (Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(1 : ℝ) / 4) * Real.sqrt Real.pi) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2)) *
            (Real.sin θ) ^ (-(1 : ℝ) / 2) *
            Real.cos (hermiteBulkPhase N θ + (k : ℝ) * θ) := by ring
      _ = _ := by rw [h1, h2, h3]
  rw [hermiteFunction_bulk_shifted_eq hN1 hkN θ, ← hmain_eq]
  have hlhs : (N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) *
      Real.pi ^ (-(3 : ℝ) / 4) * S_N * P_N * 2 *
      (∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re =
      (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N) *
        (∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re := by simp only [B_pref]; ring
  change |(N : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) *
      S_N * P_N * 2 * (∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re -
      (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * Real.pi ^ (-(1 : ℝ) / 4) * M_c.re| ≤ _
  rw [hlhs, show (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N) *
      (∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re -
      (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * Real.pi ^ (-(1 : ℝ) / 4) * M_c.re =
      (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N) *
        ((∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re - M_c.re) +
      (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref *
        (S_N * P_N - Real.pi ^ (-(1 : ℝ) / 4)) * M_c.re by ring]
  have hpow1 : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((3 : ℝ) / 2) =
      1 / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [div_eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hNpos _).ne',
      one_mul, ← Real.rpow_add hNpos]; congr 1; norm_num
  have hpow2 : (N : ℝ) ^ ((1 : ℝ) / 4) * (1 / (N : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2) =
      1 / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne', mul_assoc, mul_assoc,
      one_div (N : ℝ), ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    norm_num
  have hterm1 : |(N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N) *
      ((∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re - M_c.re)| ≤
      B_pref * B_st * (C_loc + C_out) / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [abs_mul, abs_of_nonneg
      (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N))]
    have hSP_le : S_N * P_N ≤ B_st := by nlinarith
    calc (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N) *
            |(∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re - M_c.re|
        ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * B_st *
            ((C_loc + C_out) / (N : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSP_le (by positivity)) hI_diff
            (abs_nonneg _) (by positivity)
      _ = B_pref * B_st * (C_loc + C_out) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ = B_pref * B_st * (C_loc + C_out) / (N : ℝ) ^ ((5 : ℝ) / 4) := by rw [hpow1]; ring
  have hterm2 : |(N : ℝ) ^ ((1 : ℝ) / 4) * B_pref *
      (S_N * P_N - Real.pi ^ (-(1 : ℝ) / 4)) * M_c.re| ≤
      B_pref * B_int * (B_st * (k : ℝ) ^ 2 + C_st) / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref)]
    calc (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * |S_N * P_N - Real.pi ^ (-(1 : ℝ) / 4)| * |M_c.re|
        ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * ((B_st * (k : ℝ) ^ 2 + C_st) / (N : ℝ)) *
            ((N : ℝ) ^ (-(1 : ℝ) / 2) * B_int) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSP_gap (by positivity)) hM_re_le
            (abs_nonneg _) (by positivity)
      _ = B_pref * B_int * (B_st * (k : ℝ) ^ 2 + C_st) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) * (1 / (N : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
          ring
      _ = B_pref * B_int * (B_st * (k : ℝ) ^ 2 + C_st) / (N : ℝ) ^ ((5 : ℝ) / 4) := by
          rw [hpow2]; ring
  calc |(N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N) *
          ((∫ u in Ioi (0 : ℝ), bulkIntegrand N k θ u).re - M_c.re) +
        (N : ℝ) ^ ((1 : ℝ) / 4) * B_pref * (S_N * P_N - Real.pi ^ (-(1 : ℝ) / 4)) * M_c.re|
      ≤ _ := abs_add_le _ _
    _ ≤ B_pref * B_st * (C_loc + C_out) / (N : ℝ) ^ ((5 : ℝ) / 4) +
        B_pref * B_int * (B_st * (k : ℝ) ^ 2 + C_st) / (N : ℝ) ^ ((5 : ℝ) / 4) :=
        add_le_add hterm1 hterm2
    _ ≤ C / (N : ℝ) ^ ((5 : ℝ) / 4) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by simp only [C]; linarith) (by positivity)

end ProbabilityTheory

end
