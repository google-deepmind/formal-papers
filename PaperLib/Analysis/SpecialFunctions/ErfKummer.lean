module

public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Error Functions, Incomplete Gamma at Half, and Kummer's Hypergeometric Function

This module establishes identities connecting `TauCeti.Real.erf`, `Complex.erf`, `Real.erfi`,
`Complex.erfi`, `TauCeti.lowerIncompleteGamma (1 / 2)`, Kummer's confluent hypergeometric
function `₁F₁ (1 / 2) (3 / 2)`, and the regularized Gaussian error factors
`Real.gaussianErfFactor` and `Complex.gaussianErfFactor`.

## Main declarations

* `SpecialFunctions.confluentHypergeometricCoefficient_half_three_halves`:
  `confluentHypergeometricCoefficient (1 / 2) (3 / 2) n = (n! * (2 * n + 1))⁻¹`.
* `Real.lowerIncompleteGamma_half_eq_sqrt_pi_mul_erf`: `γ(1 / 2, u) = √π * erf (√u)` for `0 ≤ u`.
* `Complex.confluentHypergeometric_half_three_halves_eq_integral`,
  `Real.confluentHypergeometric_half_three_halves_eq_integral`,
  `Real.confluentHypergeometric_half_three_halves_eq_half_integral`,
  `Real.confluentHypergeometric_half_three_halves_eq_sqrt_integral`: integral representations.
* `Complex.erf_eq_mul_confluentHypergeometric`, `Complex.erfi_eq_mul_confluentHypergeometric`,
  `Real.erf_eq_mul_confluentHypergeometric`, `Real.erfi_eq_mul_confluentHypergeometric`:
  Abramowitz--Stegun 7.1.21 / 13.6.19 links.
* `Real.gaussianErfFactor`, `Complex.gaussianErfFactor`, `Real.gaussianErfFactor_of_pos`,
  `Real.gaussianErfFactor_of_neg`, `Complex.gaussianErfFactor_eq_erf_div`,
  `Real.hasDerivAt_gaussianErfFactor`, `Real.contDiff_gaussianErfFactor`,
  `Real.ode_gaussianErfFactor`, `Real.strictAnti_gaussianErfFactor`,
  `Real.deriv_gaussianErfFactor_lt_zero`, `Real.gaussianErfFactor_sub_deriv_pos`,
  `Real.strictMonoOn_one_add_two_mul_exp_mul_gaussianErfFactor`,
  `Real.one_add_two_mul_exp_mul_gaussianErfFactor_pos`: Gaussian error factors, piecewise
  links, regularity, ODE, monotonicity, and weighted positivity.

## References

* Philip J. Morrison, Yoshifumi Kimura, *A Hamiltonian description of finite-time singularity in
  Euler's fluid equations*, arXiv:2011.10864 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace SpecialFunctions

/-- Simplification of the `(1 / 2, 3 / 2)` confluent hypergeometric series coefficients:
`((1/2)_n / (n! * (3/2)_n)) = (n! * (2n + 1))⁻¹`. -/
theorem confluentHypergeometricCoefficient_half_three_halves {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (n : ℕ) :
    confluentHypergeometricCoefficient (1 / 2 : 𝕂) (3 / 2 : 𝕂) n =
      (n ! : 𝕂)⁻¹ * (2 * (n : 𝕂) + 1)⁻¹ := by
  have hpoch : (ascPochhammer 𝕂 n).eval (3 / 2 : 𝕂) =
      (ascPochhammer 𝕂 n).eval (1 / 2 : 𝕂) * (2 * (n : 𝕂) + 1) := by
    induction n with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  have hne : (ascPochhammer 𝕂 n).eval (1 / 2 : 𝕂) ≠ 0 := by
    refine (ascPochhammer_eval_eq_zero_iff n (1 / 2 : 𝕂)).not.2 ?_
    push Not; intro k _ hk
    have hq : (((k : ℚ) + 1 / 2 : ℚ) : 𝕂) = ((0 : ℚ) : 𝕂) := by
      push_cast; linear_combination hk
    linarith [Rat.cast_injective hq]
  have hcoeff : confluentHypergeometricCoefficient (1 / 2 : 𝕂) (3 / 2 : 𝕂) n =
      (n !⁻¹ : 𝕂) * (ascPochhammer 𝕂 n).eval (1 / 2 : 𝕂) *
        ((ascPochhammer 𝕂 n).eval (3 / 2 : 𝕂))⁻¹ := rfl
  rw [hcoeff, hpoch, mul_inv]; field_simp [hne]

end SpecialFunctions

private lemma natCast_ne_neg_three_halves {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (kn : ℕ) :
    (kn : 𝕂) ≠ -(3 / 2 : 𝕂) := by
  intro h
  have hq : (((kn : ℚ) + 3 / 2 : ℚ) : 𝕂) = ((0 : ℚ) : 𝕂) := by push_cast; linear_combination h
  linarith [Rat.cast_injective hq]

private lemma ofReal_confluentHypergeometric_half_three_halves (x : ℝ) :
    ((SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) x : ℝ) : ℂ) =
      SpecialFunctions.confluentHypergeometric (1 / 2 : ℂ) (3 / 2 : ℂ) (x : ℂ) := by
  have hsumR := SpecialFunctions.summable_confluentHypergeometric (𝔸 := ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ)
    natCast_ne_neg_three_halves x
  have h := Complex.ofRealCLM.hasSum hsumR.hasSum
  rw [← show SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) x = _ from
    congrFun (SpecialFunctions.confluentHypergeometric_eq_tsum (1 / 2 : ℝ) (3 / 2 : ℝ)) x] at h
  have hsumC := SpecialFunctions.summable_confluentHypergeometric (𝔸 := ℂ) (1 / 2 : ℂ)
    (3 / 2 : ℂ) natCast_ne_neg_three_halves (x : ℂ)
  have hC : HasSum (fun n : ℕ ↦
      SpecialFunctions.confluentHypergeometricCoefficient (1 / 2 : ℂ) (3 / 2 : ℂ) n •
        (x : ℂ) ^ n)
      (SpecialFunctions.confluentHypergeometric (1 / 2 : ℂ) (3 / 2 : ℂ) (x : ℂ)) := by
    rw [SpecialFunctions.confluentHypergeometric_eq_tsum]; exact hsumC.hasSum
  refine h.unique (hC.congr_fun fun n ↦ ?_)
  rw [Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul,
    SpecialFunctions.confluentHypergeometricCoefficient_half_three_halves,
    SpecialFunctions.confluentHypergeometricCoefficient_half_three_halves]
  push_cast; rfl

namespace Complex

/-! ### Integral representation and Kummer links for complex `erf` and `erfi` -/

/-- Integral representation of Kummer's confluent hypergeometric function on `ℂ`:
`₁F₁ (1 / 2) (3 / 2) z = ∫ t in 0..1, exp (z * t ^ 2)`. -/
theorem confluentHypergeometric_half_three_halves_eq_integral (z : ℂ) :
    SpecialFunctions.confluentHypergeometric (1 / 2 : ℂ) (3 / 2 : ℂ) z =
      ∫ t in (0 : ℝ)..1, Complex.exp (z * (t : ℂ) ^ 2) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦ (z * (t : ℂ) ^ 2) ^ n / (n ! : ℂ)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    (by fun_prop : Continuous (F n)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF_eval : ∀ n : ℕ, ∫ t in Set.Ioc (0 : ℝ) 1, F n t =
      SpecialFunctions.confluentHypergeometricCoefficient (1 / 2 : ℂ) (3 / 2 : ℂ) n •
        z ^ n := by
    intro n; rw [← intervalIntegral.integral_of_le zero_le_one]
    have heq : (fun t : ℝ ↦ F n t) = fun t : ℝ ↦
        (z ^ n / (n ! : ℂ)) * ((t ^ (2 * n) : ℝ) : ℂ) := by
      ext t; dsimp only [F]; rw [mul_pow, ← pow_mul]; push_cast; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_pow]
    have hpow : (1 : ℝ) ^ (2 * n + 1) - (0 : ℝ) ^ (2 * n + 1) = 1 := by simp
    rw [hpow, smul_eq_mul, SpecialFunctions.confluentHypergeometricCoefficient_half_three_halves]
    push_cast; ring
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F n t‖ := by
    refine (Real.summable_pow_div_factorial ‖z‖).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F n t‖ ≤ ‖z‖ ^ n / (n ! : ℝ) := by
      intro t ht; dsimp only [F]
      rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      have ht1 : (t ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg t) (pow_le_one₀ ht.1.le ht.2)
      have hnum : (‖z‖ * t ^ 2) ^ n ≤ ‖z‖ ^ n := by
        rw [mul_pow]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) n) ht1
      exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    have hint_c : IntegrableOn (fun _ : ℝ ↦ ‖z‖ ^ n / (n ! : ℝ)) (Set.Ioc 0 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    simpa [Real.volume_real_Ioc_of_le zero_le_one] using
      setIntegral_mono_on (hF_int n).norm hint_c measurableSet_Ioc hle
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hnorm_sum
  have hexp : (fun t : ℝ ↦ ∑' n : ℕ, F n t) = fun t : ℝ ↦ Complex.exp (z * (t : ℂ) ^ 2) := by
    ext t; dsimp only [F]; rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [SpecialFunctions.confluentHypergeometric_eq_tsum]
  simp_rw [← hF_eval]
  rw [htsum, hexp, ← intervalIntegral.integral_of_le zero_le_one]

/-- Abramowitz--Stegun 7.1.21 / 13.6.19 representation of the complex error function:
`Complex.erf z = (2 * z / √π) * ₁F₁ (1 / 2) (3 / 2) (-z ^ 2)`. -/
theorem erf_eq_mul_confluentHypergeometric (z : ℂ) :
    erf z = (2 * z / Real.sqrt Real.pi : ℂ) *
      SpecialFunctions.confluentHypergeometric (1 / 2 : ℂ) (3 / 2 : ℂ) (-z ^ 2) := by
  have hsum := (SpecialFunctions.summable_confluentHypergeometric (𝔸 := ℂ) (1 / 2 : ℂ) (3 / 2 : ℂ)
    natCast_ne_neg_three_halves (-z ^ 2)).hasSum.mul_left (2 * z / Real.sqrt Real.pi : ℂ)
  rw [← show SpecialFunctions.confluentHypergeometric (1 / 2 : ℂ) (3 / 2 : ℂ) (-z ^ 2) = _ from
    congrFun (SpecialFunctions.confluentHypergeometric_eq_tsum (1 / 2 : ℂ) (3 / 2 : ℂ))
      (-z ^ 2)] at hsum
  refine (hasSum_erf z).unique (hsum.congr_fun fun n ↦ ?_)
  rw [smul_eq_mul, SpecialFunctions.confluentHypergeometricCoefficient_half_three_halves,
    show (-z ^ 2) ^ n = (-1 : ℂ) ^ n * z ^ (2 * n) by
      rw [show -z ^ 2 = (-1 : ℂ) * z ^ 2 by ring, mul_pow, ← pow_mul], pow_succ]
  have hfn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n1 : (2 * (n : ℂ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  field_simp [hfn, h2n1]

/-- Confluent hypergeometric representation of the complex imaginary error function:
`Complex.erfi z = (2 * z / √π) * ₁F₁ (1 / 2) (3 / 2) (z ^ 2)`. -/
theorem erfi_eq_mul_confluentHypergeometric (z : ℂ) :
    erfi z = (2 * z / Real.sqrt Real.pi : ℂ) *
      SpecialFunctions.confluentHypergeometric (1 / 2 : ℂ) (3 / 2 : ℂ) (z ^ 2) := by
  have h := erf_eq_mul_confluentHypergeometric (I * z)
  rw [erf_I_mul, show -(I * z) ^ 2 = z ^ 2 by rw [mul_pow, I_sq]; ring] at h
  have hmul := congrArg (fun w : ℂ ↦ -I * w) h
  rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at hmul
  rw [hmul, ← mul_assoc, show -I * (2 * (I * z) / (Real.sqrt Real.pi : ℂ)) =
    (2 * z / Real.sqrt Real.pi : ℂ) by
      calc -I * (2 * (I * z) / (Real.sqrt Real.pi : ℂ))
          = -(I * I) * (2 * z / (Real.sqrt Real.pi : ℂ)) := by ring
        _ = (2 * z / Real.sqrt Real.pi : ℂ) := by rw [I_mul_I]; ring]

end Complex

namespace Real

/-! ### Incomplete gamma link, real integral forms, and Kummer representations -/

/-- Incomplete gamma function at shape `1 / 2` in terms of `TauCeti.Real.erf`:
for `0 ≤ u`, `γ(1 / 2, u) = √π * erf (√u)`. -/
theorem lowerIncompleteGamma_half_eq_sqrt_pi_mul_erf {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.lowerIncompleteGamma (1 / 2) u =
      Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt u) := by
  have h := TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg u)
  rw [Real.sq_sqrt hu, TauCeti.regularizedGamma_eq_div, Real.Gamma_one_half_eq] at h
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h]; field_simp [hpi]

/-- Integral representation of Kummer's confluent hypergeometric function on `ℝ`:
`₁F₁ (1 / 2) (3 / 2) x = ∫ t in 0..1, exp (x * t ^ 2)`. -/
theorem confluentHypergeometric_half_three_halves_eq_integral (x : ℝ) :
    SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) x =
      ∫ t in (0 : ℝ)..1, Real.exp (x * t ^ 2) := by
  have h := Complex.confluentHypergeometric_half_three_halves_eq_integral (x : ℂ)
  rw [← ofReal_confluentHypergeometric_half_three_halves x] at h
  have hint : ∫ t in (0 : ℝ)..1, Complex.exp ((x : ℂ) * (t : ℂ) ^ 2) =
      ((∫ t in (0 : ℝ)..1, Real.exp (x * t ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; rfl
  rw [hint, Complex.ofReal_inj] at h; exact h

/-- Quadratic substitution form of Kummer's integral on `[0, 1]`:
`₁F₁ (1 / 2) (3 / 2) x = (1 / 2) * ∫ t in 0..1, exp (x * t) / √t`. -/
theorem confluentHypergeometric_half_three_halves_eq_half_integral (x : ℝ) :
    SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) x =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.exp (x * t) / Real.sqrt t := by
  rw [confluentHypergeometric_half_three_halves_eq_integral]
  let g : ℝ → ℝ := fun t ↦ Real.exp (x * t) / Real.sqrt t
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (x * t))
        volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 2)).mul_continuousOn
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (x * t)).continuousOn)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hrpow).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only [g]
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.1.le]
    ring
  let F : ℝ → ℝ := fun s ↦ ∫ t in s..1, Real.exp (x * t ^ 2)
  let G : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ t in (s ^ 2)..1, g t
  have hF_cont : Continuous F := by
    have heq : F = fun s ↦ -∫ t in (1 : ℝ)..s, Real.exp (x * t ^ 2) := by
      ext s; dsimp only [F]; rw [intervalIntegral.integral_symm]
    rw [heq]
    exact (intervalIntegral.continuous_primitive (fun a b ↦
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (x * t ^ 2)).intervalIntegrable a b) 1).neg
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    let P : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, g t
    have hP_cont : ContinuousOn P (Set.Icc 0 1) := by
      have hg_icc : IntegrableOn g (Set.uIcc 0 1) volume := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hg_int
      have hprim := intervalIntegral.continuousOn_primitive_interval hg_icc
      rwa [Set.uIcc_of_le zero_le_one] at hprim
    have hsq_maps : Set.MapsTo (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs ↦
      ⟨sq_nonneg s, pow_le_one₀ hs.1 hs.2⟩
    have hG_eq : Set.EqOn G (fun s ↦ (1 / 2 : ℝ) * (P 1 - P (s ^ 2))) (Set.Icc 0 1) := by
      intro s hs; dsimp only [G, P]
      rw [intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := 1) (c := s ^ 2)
        hg_int (hg_int.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (sq_nonneg s)]
          exact Set.Icc_subset_Icc_right (pow_le_one₀ hs.1 hs.2)))]
    exact (continuousOn_const.mul (continuousOn_const.sub
      (hP_cont.comp (continuous_pow 2).continuousOn hsq_maps))).congr hG_eq
  have hg_cont : ContinuousOn g (Set.Ioi 0) := fun t ht ↦
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (x * u)).continuousAt.div
      Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr ht).ne').continuousWithinAt
  let D : ℝ → ℝ := fun s ↦ F s - G s
  have hD_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt D 0 s := fun s hs ↦ by
    have hF_d : HasDerivAt F (-Real.exp (x * s ^ 2)) s :=
      intervalIntegral.integral_hasDerivAt_left
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (x * t ^ 2)).intervalIntegrable s 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (x * t ^ 2)).stronglyMeasurableAtFilter
          volume (𝓝 s))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (x * t ^ 2)).continuousAt)
    have hG_d : HasDerivAt G (-Real.exp (x * s ^ 2)) s := by
      have hs2 : s ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
      have hg_int_s2 : IntervalIntegrable g volume (s ^ 2) 1 := hg_int.mono_set (by
        rw [Set.uIcc_of_le hs2.2.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left hs2.1.le)
      have hP_s2 : HasDerivAt (fun u : ℝ ↦ ∫ t in u..1, g t) (-g (s ^ 2)) (s ^ 2) :=
        intervalIntegral.integral_hasDerivAt_left hg_int_s2
          (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi (s ^ 2) hs2.1)
          (hg_cont.continuousAt (isOpen_Ioi.mem_nhds hs2.1))
      have hcomp : HasDerivAt (fun t : ℝ ↦ ∫ u in (t ^ 2)..1, g u) (-g (s ^ 2) * (2 * s)) s :=
        ((hP_s2.comp_of_eq s (hasDerivAt_pow 2 s) rfl).congr_deriv (by simp))
      refine (hcomp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      dsimp only [g]; rw [Real.sqrt_sq hs.1.le]; field_simp [hs.1.ne']
    exact (hF_d.fun_sub hG_d).congr_deriv (sub_self _)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hD_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hD_deriv s hs).deriv)
  have hD_cont : ContinuousOn D (Set.Icc 0 1) := hF_cont.continuousOn.sub hG_cont
  have _ := left_nhdsWithin_Ioo_neBot (zero_lt_one : (0 : ℝ) < 1)
  have _ := right_nhdsWithin_Ioo_neBot (zero_lt_one : (0 : ℝ) < 1)
  have hlim : ∀ b ∈ Set.Icc (0 : ℝ) 1,
      (nhdsWithin b (Set.Ioo 0 1)).NeBot → D b = c := fun b hb _ ↦
    tendsto_nhds_unique ((hD_cont b hb).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
        (hc s hs).symm))
  have hc0 := hlim 0 ⟨le_rfl, zero_le_one⟩ inferInstance
  have hc1 := hlim 1 ⟨zero_le_one, le_rfl⟩ inferInstance
  have hD1 : D 1 = 0 := by simp [D, F, G]
  exact sub_eq_zero.mp (by simpa [D, F, G] using hc0.trans (hc1.symm.trans hD1))

/-- Rescaled integral form of Kummer's function for positive real arguments `0 < x`:
`₁F₁ (1 / 2) (3 / 2) x = (1 / (2 * √x)) * ∫ u in 0..x, exp u / √u`. -/
theorem confluentHypergeometric_half_three_halves_eq_sqrt_integral {x : ℝ} (hx : 0 < x) :
    SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) x =
      (1 / (2 * Real.sqrt x)) * ∫ u in (0 : ℝ)..x, Real.exp u / Real.sqrt u := by
  rw [confluentHypergeometric_half_three_halves_eq_half_integral]
  have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := x)
    (f := fun u ↦ Real.exp u / Real.sqrt u)
  rw [mul_zero, mul_one] at hcomp
  have hsqrt : (fun t : ℝ ↦ Real.exp (x * t) / Real.sqrt (x * t)) =
      fun t : ℝ ↦ (Real.sqrt x)⁻¹ * (Real.exp (x * t) / Real.sqrt t) := by
    ext t; rw [Real.sqrt_mul hx.le t]; ring
  rw [hsqrt, intervalIntegral.integral_const_mul] at hcomp
  rw [← hcomp]
  have hx_ne : x ≠ 0 := hx.ne'
  have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  field_simp [hx_ne, hsx_ne]; rw [hsq]; ring

/-- Abramowitz--Stegun 7.1.21 representation of `TauCeti.Real.erf`:
`TauCeti.Real.erf x = (2 * x / √π) * ₁F₁ (1 / 2) (3 / 2) (-x ^ 2)`. -/
theorem erf_eq_mul_confluentHypergeometric (x : ℝ) :
    TauCeti.Real.erf x = (2 * x / Real.sqrt Real.pi) *
      SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) (-x ^ 2) := by
  have h := Complex.erf_eq_mul_confluentHypergeometric (x : ℂ)
  rw [Complex.erf_ofReal, show -(x : ℂ) ^ 2 = ((-x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_confluentHypergeometric_half_three_halves (-x ^ 2)] at h
  exact Complex.ofReal_inj.mp (by push_cast at h ⊢; exact h)

/-- Abramowitz--Stegun representation of `Real.erfi`:
`Real.erfi x = (2 * x / √π) * ₁F₁ (1 / 2) (3 / 2) (x ^ 2)`. -/
theorem erfi_eq_mul_confluentHypergeometric (x : ℝ) :
    erfi x = (2 * x / Real.sqrt Real.pi) *
      SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) (x ^ 2) := by
  have h := Complex.erfi_eq_mul_confluentHypergeometric (x : ℂ)
  rw [Complex.erfi_ofReal, show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_confluentHypergeometric_half_three_halves (x ^ 2)] at h
  exact Complex.ofReal_inj.mp (by push_cast at h ⊢; exact h)

/-! ### Regularized Gaussian error factor on `ℝ` -/

/-- The regularized real Gaussian error factor `φ(y) = ∫ t in 0..1, exp (-y * t ^ 2)`. -/
def gaussianErfFactor (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-y * t ^ 2)

/-- Defining integral formula for `Real.gaussianErfFactor`. -/
theorem gaussianErfFactor_def (y : ℝ) :
    gaussianErfFactor y = ∫ t in (0 : ℝ)..1, Real.exp (-y * t ^ 2) := by rw [gaussianErfFactor]

/-- Value of `Real.gaussianErfFactor` at the origin: `φ(0) = 1`. -/
@[simp, grind =]
theorem gaussianErfFactor_zero : gaussianErfFactor 0 = 1 := by simp [gaussianErfFactor_def]

/-- `Real.gaussianErfFactor` is strictly positive on all of `ℝ`. -/
theorem gaussianErfFactor_pos (y : ℝ) : 0 < gaussianErfFactor y := by
  rw [gaussianErfFactor_def]
  exact intervalIntegral.integral_pos zero_lt_one
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-y * t ^ 2)).continuousOn
    (fun t _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

/-- `Real.gaussianErfFactor` is nonnegative on all of `ℝ`. -/
theorem gaussianErfFactor_nonneg (y : ℝ) : 0 ≤ gaussianErfFactor y := (gaussianErfFactor_pos y).le

/-- Confluent hypergeometric identification of `Real.gaussianErfFactor`:
`gaussianErfFactor y = ₁F₁ (1 / 2) (3 / 2) (-y)`. -/
theorem gaussianErfFactor_eq_confluentHypergeometric (y : ℝ) :
    gaussianErfFactor y =
      SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) (-y) := by
  rw [gaussianErfFactor_def, confluentHypergeometric_half_three_halves_eq_integral]

/-- Factorization of `TauCeti.Real.erf` via `Real.gaussianErfFactor`:
`erf x = (2 * x / √π) * gaussianErfFactor (x ^ 2)`. -/
theorem erf_eq_mul_gaussianErfFactor_sq (x : ℝ) :
    TauCeti.Real.erf x = (2 * x / Real.sqrt Real.pi) * gaussianErfFactor (x ^ 2) := by
  rw [erf_eq_mul_confluentHypergeometric, gaussianErfFactor_eq_confluentHypergeometric]

/-- Factorization of `Real.erfi` via `Real.gaussianErfFactor`:
`erfi x = (2 * x / √π) * gaussianErfFactor (-x ^ 2)`. -/
theorem erfi_eq_mul_gaussianErfFactor_neg_sq (x : ℝ) :
    erfi x = (2 * x / Real.sqrt Real.pi) * gaussianErfFactor (-x ^ 2) := by
  rw [erfi_eq_mul_confluentHypergeometric, gaussianErfFactor_eq_confluentHypergeometric, neg_neg]

/-- Positive-argument piecewise formula for `Real.gaussianErfFactor`:
for `0 < y`, `gaussianErfFactor y = √π / (2 * √y) * TauCeti.Real.erf (√y)`. -/
theorem gaussianErfFactor_of_pos {y : ℝ} (hy : 0 < y) :
    gaussianErfFactor y =
      Real.sqrt Real.pi / (2 * Real.sqrt y) * TauCeti.Real.erf (Real.sqrt y) := by
  have h := erf_eq_mul_gaussianErfFactor_sq (Real.sqrt y)
  rw [Real.sq_sqrt hy.le] at h
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [h]; field_simp [hpi, hy_ne]

/-- Negative-argument piecewise formula for `Real.gaussianErfFactor`:
for `y < 0`, `gaussianErfFactor y = √π / (2 * √(-y)) * Real.erfi (√(-y))`. -/
theorem gaussianErfFactor_of_neg {y : ℝ} (hy : y < 0) :
    gaussianErfFactor y = Real.sqrt Real.pi / (2 * Real.sqrt (-y)) * erfi (Real.sqrt (-y)) := by
  have hy' : 0 < -y := neg_pos.mpr hy
  have h := erfi_eq_mul_gaussianErfFactor_neg_sq (Real.sqrt (-y))
  rw [Real.sq_sqrt hy'.le, neg_neg] at h
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hy_ne : Real.sqrt (-y) ≠ 0 := (Real.sqrt_pos.mpr hy').ne'
  rw [h]; field_simp [hpi, hy_ne]

/-- Derivative of `Real.gaussianErfFactor` by differentiation under the integral sign:
`φ'(y) = -∫ t in 0..1, t ^ 2 * exp (-y * t ^ 2)`. -/
theorem hasDerivAt_gaussianErfFactor (y : ℝ) :
    HasDerivAt gaussianErfFactor (-∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-y * t ^ 2)) y := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun u t ↦ Real.exp (-u * t ^ 2)
  let F' : ℝ → ℝ → ℝ := fun u t ↦ -(t ^ 2 * Real.exp (-u * t ^ 2))
  let B : ℝ → ℝ := fun _ ↦ Real.exp (|y| + 1)
  have hF_meas : ∀ᶠ u in 𝓝 y, AEStronglyMeasurable (F u) μ := Filter.Eventually.of_forall fun u ↦
    (by fun_prop : Continuous fun t : ℝ ↦ F u t).aestronglyMeasurable
  have hF_int : Integrable (F y) μ :=
    ((by fun_prop : Continuous fun t : ℝ ↦ F y t).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  have hF'_meas : AEStronglyMeasurable (F' y) μ :=
    (by fun_prop : Continuous fun t : ℝ ↦ F' y t).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball y 1, ‖F' u t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht u hu
    have hu_abs : |u| ≤ |y| + 1 := by
      have := abs_sub_abs_le_abs_sub u y; rw [Metric.mem_ball, Real.dist_eq] at hu; linarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_le : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hexp_le : -u * t ^ 2 ≤ |y| + 1 := by
      have h1 : -u * t ^ 2 ≤ |u| * t ^ 2 := mul_le_mul_of_nonneg_right (neg_le_abs u) ht2
      have h2 : |u| * t ^ 2 ≤ (|y| + 1) * t ^ 2 := mul_le_mul_of_nonneg_right hu_abs ht2
      have h3 : (|y| + 1) * t ^ 2 ≤ |y| + 1 := by
        simpa using mul_le_mul_of_nonneg_left ht2_le (by positivity : 0 ≤ |y| + 1)
      linarith
    dsimp only [F', B]
    rw [Real.norm_of_nonpos (neg_nonpos.mpr (mul_nonneg ht2 (Real.exp_pos _).le)), neg_neg]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le ht2_le).trans (Real.exp_le_exp.mpr hexp_le)
  have hderiv : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball y 1, HasDerivAt (fun v ↦ F v t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦
      (((hasDerivAt_neg u).mul_const (t ^ 2)).exp).congr_deriv (by ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y one_pos)
    hF_meas hF_int hF'_meas hbound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hderiv).2
  have hφ_eq : gaussianErfFactor = fun u ↦ ∫ t : ℝ, F u t ∂μ := by
    ext u; rw [gaussianErfFactor_def, intervalIntegral.integral_of_le zero_le_one]
  have hI_eq : (∫ t : ℝ, F' y t ∂μ) = -∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-y * t ^ 2) := by
    dsimp only [F']
    rw [MeasureTheory.integral_neg, ← intervalIntegral.integral_of_le zero_le_one]
  rw [← hφ_eq, hI_eq] at hmain; exact hmain

/-- `deriv` form of the derivative of `Real.gaussianErfFactor`. -/
@[simp]
theorem deriv_gaussianErfFactor :
    deriv gaussianErfFactor = fun y : ℝ ↦ -∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-y * t ^ 2) :=
  funext fun y ↦ (hasDerivAt_gaussianErfFactor y).deriv

/-- `Real.gaussianErfFactor` is differentiable on `ℝ`. -/
theorem differentiable_gaussianErfFactor : Differentiable ℝ gaussianErfFactor :=
  fun y ↦ (hasDerivAt_gaussianErfFactor y).differentiableAt

/-- `Real.gaussianErfFactor` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_gaussianErfFactor : Continuous gaussianErfFactor :=
  differentiable_gaussianErfFactor.continuous

/-- `Real.gaussianErfFactor` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_gaussianErfFactor : ContDiff ℝ ∞ gaussianErfFactor := by
  have heq : gaussianErfFactor =
      fun y : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-y * t ^ 2) := by
    ext y; rw [gaussianErfFactor_def, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  exact ContDiff.parametric_integral (μ := volume) (f := fun y t : ℝ ↦ Real.exp (-y * t ^ 2))
    isCompact_Icc Set.Ioc_subset_Icc_self (by simp)
    (by fun_prop : ContDiff ℝ (↑(⊤ : ℕ∞)) fun p : ℝ × ℝ ↦ Real.exp (-p.1 * p.2 ^ 2))

/-- First-order linear ODE satisfied by `Real.gaussianErfFactor`:
`y * φ'(y) + (1 / 2) * φ(y) = (1 / 2) * exp (-y)`. -/
theorem ode_gaussianErfFactor (y : ℝ) :
    y * deriv gaussianErfFactor y + (1 / 2 : ℝ) * gaussianErfFactor y =
      (1 / 2 : ℝ) * Real.exp (-y) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.exp (-y * t ^ 2)
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-y * t ^ 2) - 2 * y * t ^ 2 * Real.exp (-y * t ^ 2)
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-y * s ^ 2))
        ((-y * (2 * t)) * Real.exp (-y * t ^ 2)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -y * s ^ 2) (-y * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (-y)
      exact harg.exp.congr_deriv (by ring)
    exact ((hasDerivAt_id t).fun_mul hexp).congr_deriv (by
      dsimp only [g']; simp only [id_eq]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    ((by fun_prop : Continuous g').intervalIntegrable 0 1)
  have hsub : g' = fun t : ℝ ↦
      Real.exp (-y * t ^ 2) - 2 * y * (t ^ 2 * Real.exp (-y * t ^ 2)) :=
    funext fun t ↦ by dsimp only [g']; ring
  rw [hsub, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-y * t ^ 2)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ ↦
      2 * y * (t ^ 2 * Real.exp (-y * t ^ 2))).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hftc
  have hg_diff : g 1 - g 0 = Real.exp (-y) := by simp [g]
  rw [hg_diff, ← gaussianErfFactor_def] at hftc
  rw [deriv_gaussianErfFactor]; linarith

/-- The derivative of `Real.gaussianErfFactor` is strictly negative everywhere on `ℝ`. -/
theorem deriv_gaussianErfFactor_lt_zero (y : ℝ) : deriv gaussianErfFactor y < 0 := by
  rw [deriv_gaussianErfFactor, neg_lt_zero]
  exact intervalIntegral.integral_pos zero_lt_one
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-y * t ^ 2)).continuousOn
    (fun t _ ↦ mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩

/-- `Real.gaussianErfFactor` is strictly decreasing on `ℝ`. -/
theorem strictAnti_gaussianErfFactor : StrictAnti gaussianErfFactor :=
  strictAnti_of_deriv_neg deriv_gaussianErfFactor_lt_zero

/-- Positivity of `φ(y) - φ'(y)` for all `y : ℝ`. -/
theorem gaussianErfFactor_sub_deriv_pos (y : ℝ) :
    0 < gaussianErfFactor y - deriv gaussianErfFactor y := by
  linarith [gaussianErfFactor_pos y, deriv_gaussianErfFactor_lt_zero y]

/-- For `y ≥ -1 / 2`, the weighted function `y ↦ 1 + 2 * y * exp y * φ(y)` is strictly
increasing on `[-1 / 2, ∞)`. -/
theorem strictMonoOn_one_add_two_mul_exp_mul_gaussianErfFactor :
    StrictMonoOn (fun y : ℝ ↦ 1 + 2 * y * Real.exp y * gaussianErfFactor y)
      (Set.Ici (-1 / 2 : ℝ)) := by
  let H : ℝ → ℝ := fun y ↦ 1 + 2 * y * Real.exp y * gaussianErfFactor y
  have hH_deriv : ∀ y : ℝ,
      HasDerivAt H (1 + (2 * y + 1) * Real.exp y * gaussianErfFactor y) y := fun y ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u * Real.exp u) ((2 + 2 * y) * Real.exp y) y := by
      have hl : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
      exact (hl.mul (Real.hasDerivAt_exp y)).congr_deriv (by ring)
    have h2 := (h1.fun_mul (differentiable_gaussianErfFactor y).hasDerivAt).const_add 1
    refine h2.congr_deriv ?_
    have hexp_cancel : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination 2 * Real.exp y * ode_gaussianErfFactor y + hexp_cancel
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1 / 2 : ℝ))
    (Differentiable.continuous (fun y ↦ (hH_deriv y).differentiableAt)).continuousOn
    fun y hy ↦ ?_
  rw [interior_Ici] at hy; rw [(hH_deriv y).deriv]
  have hprod : 0 ≤ (2 * y + 1) * Real.exp y * gaussianErfFactor y :=
    mul_nonneg (mul_nonneg (by linarith [Set.mem_Ioi.mp hy]) (Real.exp_pos y).le)
      (gaussianErfFactor_nonneg y)
  linarith

/-- Strict positivity of `1 + 2 * y * exp y * φ(y)` on `[-1 / 2, ∞)`. -/
theorem one_add_two_mul_exp_mul_gaussianErfFactor_pos {y : ℝ} (hy : -1 / 2 ≤ y) :
    0 < 1 + 2 * y * Real.exp y * gaussianErfFactor y := by
  have hbase : 0 < 1 + 2 * (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) *
      gaussianErfFactor (-1 / 2 : ℝ) := by
    have hlt : gaussianErfFactor (-1 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      rw [gaussianErfFactor_def,
        show Real.exp (1 / 2 : ℝ) = ∫ _ in (0 : ℝ)..1, Real.exp (1 / 2) by simp]
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(-1 / 2 : ℝ) * t ^ 2)).continuousOn
        continuousOn_const (fun t ht ↦ Real.exp_le_exp.mpr (by
          have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2; linarith))
        ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_lt_exp.mpr (by norm_num)⟩
    have hmul : Real.exp (-1 / 2 : ℝ) * gaussianErfFactor (-1 / 2 : ℝ) < 1 := by
      have h := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-1 / 2 : ℝ))
      rwa [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.exp_zero] at h
    linarith
  rcases eq_or_lt_of_le hy with rfl | hgt
  · exact hbase
  · exact hbase.trans (strictMonoOn_one_add_two_mul_exp_mul_gaussianErfFactor
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hgt)

end Real

namespace Complex

/-! ### Regularized Gaussian error factor on `ℂ` -/

/-- The regularized complex Gaussian error factor `φ(z) = ∫ t in 0..1, exp (-z * t ^ 2)`. -/
def gaussianErfFactor (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, Complex.exp (-z * (t : ℂ) ^ 2)

/-- Defining integral formula for `Complex.gaussianErfFactor`. -/
theorem gaussianErfFactor_def (z : ℂ) :
    gaussianErfFactor z = ∫ t in (0 : ℝ)..1, Complex.exp (-z * (t : ℂ) ^ 2) := by
  rw [gaussianErfFactor]

/-- Value of `Complex.gaussianErfFactor` at the origin: `φ(0) = 1`. -/
@[simp, grind =]
theorem gaussianErfFactor_zero : gaussianErfFactor 0 = 1 := by simp [gaussianErfFactor_def]

/-- Confluent hypergeometric identification of `Complex.gaussianErfFactor`:
`gaussianErfFactor z = ₁F₁ (1 / 2) (3 / 2) (-z)`. -/
theorem gaussianErfFactor_eq_confluentHypergeometric (z : ℂ) :
    gaussianErfFactor z =
      SpecialFunctions.confluentHypergeometric (1 / 2 : ℂ) (3 / 2 : ℂ) (-z) := by
  rw [gaussianErfFactor_def, confluentHypergeometric_half_three_halves_eq_integral]

/-- Compatibility of `Complex.gaussianErfFactor` with `Real.gaussianErfFactor` on `ℝ`. -/
@[simp, grind =]
theorem gaussianErfFactor_ofReal (y : ℝ) :
    gaussianErfFactor (y : ℂ) = (Real.gaussianErfFactor y : ℂ) := by
  rw [gaussianErfFactor_def, Real.gaussianErfFactor_def, ← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; rfl

/-- Factorization of `Complex.erf` via `Complex.gaussianErfFactor`:
`erf z = (2 * z / √π) * gaussianErfFactor (z ^ 2)`. -/
theorem erf_eq_mul_gaussianErfFactor_sq (z : ℂ) :
    erf z = (2 * z / Real.sqrt Real.pi : ℂ) * gaussianErfFactor (z ^ 2) := by
  rw [erf_eq_mul_confluentHypergeometric, gaussianErfFactor_eq_confluentHypergeometric]

/-- Factorization of `Complex.erfi` via `Complex.gaussianErfFactor`:
`erfi z = (2 * z / √π) * gaussianErfFactor (-z ^ 2)`. -/
theorem erfi_eq_mul_gaussianErfFactor_neg_sq (z : ℂ) :
    erfi z = (2 * z / Real.sqrt Real.pi : ℂ) * gaussianErfFactor (-z ^ 2) := by
  rw [erfi_eq_mul_confluentHypergeometric, gaussianErfFactor_eq_confluentHypergeometric, neg_neg]

/-- Expression of `Complex.gaussianErfFactor (w ^ 2)` in terms of `Complex.erf w`
for nonzero `w : ℂ`: `gaussianErfFactor (w ^ 2) = √π * erf w / (2 * w)`. -/
theorem gaussianErfFactor_eq_erf_div {w : ℂ} (hw : w ≠ 0) :
    gaussianErfFactor (w ^ 2) = (Real.sqrt Real.pi : ℂ) * erf w / (2 * w) := by
  have h := erf_eq_mul_gaussianErfFactor_sq w
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h]; field_simp [hw, hpi]

end Complex

end
