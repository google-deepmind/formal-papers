module

public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Watson's Exact Hankel Asymptotic Remainder Bound for Bessel Functions

This module proves **Watson's exact quantitative remainder bound** for the large-argument Hankel
asymptotic expansion of `Real.besselJ ν x` (Watson, *A Treatise on the Theory of Bessel Functions*,
2nd ed., Cambridge University Press, 1944, §7.32, p. 206) under standard Lean axioms.

Whereas `PaperLib.Analysis.SpecialFunctions.HankelLargeArg` establishes the existence of an
unspecified constant `C ≥ 0` on `x ≥ 1`, this module proves that whenever `-1 / 2 < ν` and the
truncation order exceeds `ν - 1 / 2`, the remainder on **all** `x > 0` is bounded in magnitude by
the **first omitted term** of the asymptotic series:

1. **Generalized binomial Taylor remainder on the imaginary half-line**
   (`Complex.norm_one_add_I_mul_cpow_sub_sum_choose_le`): for `γ ≤ (M : ℝ)` and `0 ≤ s`,
   `‖(1 + i s)^γ - ∑_{k < M} (Ring.choose γ k) (i s)^k‖ ≤ |Ring.choose γ M| s^M`.
2. **Exact Gamma–binomial formula for `Real.hankelCoeff`**
   (`Real.ring_choose_mul_gamma_eq_hankelCoeff`):
   `Ring.choose (ν - 1 / 2) k * (1 / 2)^k * Γ(ν + 1 / 2 + k) / Γ(ν + 1 / 2) = hankelCoeff ν k`.
3. **Complex Hankel amplitude remainder bound** (`Complex.norm_hankelAmplitude_sub_sum_le`):
   for `-1 / 2 < ν`, `ν - 1 / 2 ≤ (M : ℝ)`, and `0 < x`,
   `‖A_ν(x) - ∑_{k < M} i^k a_k(ν) x^{-k}‖ ≤ |a_M(ν)| x^{-M}`.
4. **Trigonometric Hankel cosine approximation error bound**
   (`Real.abs_besselJ_sub_hankelCosApprox_le`) and concrete sharpness checks at `ν = 1 / 2`
   (exact vanishing at `N = 1`) and `ν = 0, N = 1` (`≤ √(2 / (π x)) * (9 / 128) / x^2`).

## Main declarations

* `Complex.norm_one_add_I_mul_cpow_sub_sum_choose_le`.
* `Real.ring_choose_mul_gamma_eq_hankelCoeff`.
* `Complex.norm_hankelAmplitude_sub_sum_le`.
* `Real.abs_besselJ_sub_hankelCosApprox_le`.
* `Real.abs_besselJ_one_half_sub_hankelCosApprox_one_eq_zero`,
  `Real.abs_besselJ_zero_sub_hankelCosApprox_one_le`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real Interval

/-! ### Generalized binomial identities on `ℝ` -/

private lemma ring_choose_succ_mul (γ : ℝ) (k : ℕ) :
    Ring.choose γ (k + 1) * ((k : ℝ) + 1) = γ * Ring.choose (γ - 1) k := by
  have h := Ring.choose_smul_choose γ (Nat.succ_pos k) (k := 1)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.succ_sub_one,
    Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, mul_comm] at h
  exact h

private lemma ring_choose_succ_right (γ : ℝ) (k : ℕ) :
    Ring.choose γ (k + 1) = Ring.choose γ k * (γ - (k : ℝ)) / ((k : ℝ) + 1) := by
  have h := Ring.choose_smul_choose γ (Nat.le_succ k) (k := k)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel_left,
    Ring.choose_one_right, Nat.cast_add, Nat.cast_one, mul_comm] at h
  exact (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr h

namespace Complex

/-! ### Generalized binomial Taylor remainder along the imaginary half-line -/

private lemma ofReal_ring_choose (γ : ℝ) (k : ℕ) :
    ((Ring.choose γ k : ℝ) : ℂ) = Ring.choose (γ : ℂ) k :=
  Ring.map_choose (Complex.ofRealHom : ℝ →+* ℂ) γ k

private def choosePoly (γ : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range M, (Ring.choose γ k : ℂ) * (I * (t : ℂ)) ^ k

private lemma hasDerivAt_chooseRem (γ : ℝ) (M : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (γ : ℂ) - choosePoly γ M t)
      (I * (γ : ℂ) * ((1 + I * (y : ℂ)) ^ (((γ - 1 : ℝ) : ℂ)) - choosePoly (γ - 1) (M - 1) y))
      y := by
  have hslit : 1 + I * (y : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp))
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (γ : ℂ))
      (I * (γ : ℂ) * (1 + I * (y : ℂ)) ^ (((γ - 1 : ℝ) : ℂ))) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + I * (t : ℂ)) I y :=
      ((hasDerivAt_const y (1 : ℂ)).add ((ofRealCLM.hasDerivAt (x := y)).const_mul I)
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    have hcp := ((hasDerivAt_id (1 + I * (y : ℂ))).cpow_const (c := (γ : ℂ)) hslit).comp y hlin
    exact hcp.congr_deriv (by rw [id_eq]; push_cast; ring)
  cases M with
  | zero =>
    simpa [choosePoly] using h1
  | succ m =>
    have h2 : HasDerivAt (fun t : ℝ ↦ choosePoly γ (m + 1) t)
        (I * (γ : ℂ) * choosePoly (γ - 1) m y) y := by
      have hpoly : (fun t : ℝ ↦ choosePoly γ (m + 1) t) = fun t : ℝ ↦
          1 + ∑ j ∈ Finset.range m, (Ring.choose γ (j + 1) : ℂ) * (I * (t : ℂ)) ^ (j + 1) := by
        ext t
        rw [choosePoly, Finset.sum_range_succ']
        simp only [Ring.choose_zero_right, pow_zero, mul_one, add_comm]
      rw [hpoly]
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
          (Ring.choose γ (j + 1) : ℂ) * (I * (t : ℂ)) ^ (j + 1))
          (∑ j ∈ Finset.range m, (Ring.choose γ (j + 1) : ℂ) *
            (((j : ℂ) + 1) * (I * (y : ℂ)) ^ j * I)) y := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hlin : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
          simpa using (ofRealCLM.hasDerivAt (x := y)).const_mul I
        exact ((hlin.pow (j + 1)).const_mul _).congr_deriv (by push_cast; ring)
      refine (((hasDerivAt_const y (1 : ℂ)).add hsum).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [zero_add, choosePoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : (Ring.choose γ (j + 1) : ℂ) * ((j : ℂ) + 1) =
          (γ : ℂ) * (Ring.choose (γ - 1) j : ℂ) := by
        have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (ring_choose_succ_mul γ j)
        change ((Ring.choose γ (j + 1) * ((j : ℝ) + 1) : ℝ) : ℂ) =
          ((γ * Ring.choose (γ - 1) j : ℝ) : ℂ) at h
        rw [ofReal_mul, ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one,
          ofReal_ring_choose, ofReal_ring_choose, ofReal_sub, ofReal_one] at h
        exact h
      calc (Ring.choose γ (j + 1) : ℂ) * (((j : ℂ) + 1) * (I * (y : ℂ)) ^ j * I)
          = I * (I * (y : ℂ)) ^ j * ((Ring.choose γ (j + 1) : ℂ) * ((j : ℂ) + 1)) := by ring
        _ = I * (I * (y : ℂ)) ^ j * ((γ : ℂ) * (Ring.choose (γ - 1) j : ℂ)) := by rw [hc]
        _ = I * (γ : ℂ) * ((Ring.choose (γ - 1) j : ℂ) * (I * (y : ℂ)) ^ j) := by ring
        _ = I * (γ : ℂ) * (Ring.choose (((γ - 1 : ℝ) : ℂ)) j * (I * (y : ℂ)) ^ j) := by
            rw [show ((γ : ℂ) - 1) = (((γ - 1 : ℝ) : ℂ)) by push_cast; ring]
    exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [mul_sub])

private lemma continuous_chooseRem (γ : ℝ) (M : ℕ) :
    Continuous (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (γ : ℂ) - choosePoly γ M t) := by
  have h1 : Continuous (fun t : ℝ ↦ (1 + I * (t : ℂ)) ^ (γ : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.cpow
      (by fun_prop : Continuous fun u : ℝ ↦ 1 + I * (u : ℂ)).continuousAt continuousAt_const
      (mem_slitPlane_iff.mpr (Or.inl (by simp)))
  have h2 : Continuous (choosePoly γ M) := by unfold choosePoly; fun_prop
  exact h1.sub h2

/-- **Generalized binomial Taylor remainder bound on the imaginary half-line**:
for `γ ≤ (M : ℝ)` and `0 ≤ s`,
`‖(1 + I * s)^γ - ∑_{k < M} (Ring.choose γ k) * (I * s)^k‖ ≤ |Ring.choose γ M| * s^M`. -/
theorem norm_one_add_I_mul_cpow_sub_sum_choose_le {γ : ℝ} {M : ℕ} (hγ : γ ≤ (M : ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 + I * (s : ℂ)) ^ (γ : ℂ) -
        ∑ k ∈ Finset.range M, (Ring.choose γ k : ℂ) * (I * (s : ℂ)) ^ k‖ ≤
      |Ring.choose γ M| * s ^ M := by
  change ‖(1 + I * (s : ℂ)) ^ (γ : ℂ) - choosePoly γ M s‖ ≤ |Ring.choose γ M| * s ^ M
  induction M generalizing γ s with
  | zero =>
    rw [Nat.cast_zero] at hγ
    simp only [choosePoly, Finset.range_zero, Finset.sum_empty, sub_zero, Ring.choose_zero_right,
      abs_one, pow_zero, mul_one, norm_cpow_real]
    have h1 : 1 ≤ ‖1 + I * (s : ℂ)‖ := by simpa using abs_re_le_norm (1 + I * (s : ℂ))
    exact (Real.rpow_le_rpow_of_exponent_le h1 hγ).trans_eq (Real.rpow_zero _)
  | succ m ih =>
    have hγ' : γ - 1 ≤ (m : ℝ) := by push_cast at hγ; linarith
    let f : ℝ → ℂ := fun t ↦ (1 + I * (t : ℂ)) ^ (γ : ℂ) - choosePoly γ (m + 1) t
    let f' : ℝ → ℂ := fun t ↦
      I * (γ : ℂ) * ((1 + I * (t : ℂ)) ^ (((γ - 1 : ℝ) : ℂ)) - choosePoly (γ - 1) m t)
    have hf0 : f 0 = 0 := by
      simp [f, choosePoly, Finset.sum_range_succ']
    have hf'_cont : Continuous f' := continuous_const.mul (continuous_chooseRem (γ - 1) m)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_chooseRem γ (m + 1) t) (hf'_cont.intervalIntegrable 0 s)
    change ∫ y in (0 : ℝ)..s, f' y = f s - f 0 at hftc
    rw [hf0, sub_zero] at hftc
    have hbd : ∀ t ∈ Ioc (0 : ℝ) s, ‖f' t‖ ≤ |γ| * |Ring.choose (γ - 1) m| * t ^ m :=
      fun t ht ↦ by
        dsimp only [f']
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih hγ' ht.1.le) (abs_nonneg γ)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hs (μ := volume)
      (ae_of_all volume hbd) ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 s)
    rw [hftc, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
      sub_zero] at hnorm
    have hchoose : |γ| * |Ring.choose (γ - 1) m| / ((m : ℝ) + 1) = |Ring.choose γ (m + 1)| := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [← abs_mul, ← ring_choose_succ_mul γ m, abs_mul, abs_of_pos hm1,
        mul_div_cancel_right₀ _ hm1.ne']
    exact hnorm.trans_eq (by rw [mul_div_assoc', ← div_mul_eq_mul_div, hchoose])

end Complex

namespace Real

/-! ### Exact Gamma–binomial identification of `Real.hankelCoeff` -/

/-- Exact relation between `Ring.choose (ν - 1 / 2) k`, `Real.Gamma`, and `Real.hankelCoeff`:
`Ring.choose (ν - 1 / 2) k * (1 / 2)^k * Γ(ν + 1 / 2 + k) / Γ(ν + 1 / 2) = hankelCoeff ν k`. -/
theorem ring_choose_mul_gamma_eq_hankelCoeff {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) :
    Ring.choose (ν - 1 / 2) k * (1 / 2 : ℝ) ^ k *
      Gamma (ν + 1 / 2 + (k : ℝ)) / Gamma (ν + 1 / 2) = hankelCoeff ν k := by
  have hGne : Gamma (ν + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  induction k with
  | zero =>
    rw [Ring.choose_zero_right, Nat.cast_zero, add_zero, pow_zero, mul_one, one_mul, div_self hGne,
      hankelCoeff_zero]
  | succ k ih =>
    have hpos : 0 < ν + 1 / 2 + (k : ℝ) := by linarith [k.cast_nonneg (α := ℝ)]
    rw [show ν + 1 / 2 + ((k + 1 : ℕ) : ℝ) = (ν + 1 / 2 + (k : ℝ)) + 1 by push_cast; ring,
      Gamma_add_one hpos.ne', ring_choose_succ_right, pow_succ, hankelCoeff_succ, ← ih]
    field_simp [hGne, (show (k : ℝ) + 1 ≠ 0 by positivity)]
    ring

end Real

namespace Complex

/-! ### Watson's exact remainder bound for `Complex.hankelAmplitude` -/

private lemma integrableOn_exp_neg_mul_rpow' {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (s := s + 1) (by linarith)).congr_fun (fun u _ ↦ ?_)
    measurableSet_Ioi
  simp [add_sub_cancel_right]

/-- **Watson's exact complex Hankel amplitude remainder bound**:
for `-1 / 2 < ν`, `ν - 1 / 2 ≤ (M : ℝ)`, and `0 < x`,
`‖hankelAmplitude ν x - ∑_{k < M} I^k * hankelCoeff ν k * x^{-k}‖ ≤ |hankelCoeff ν M| * x^{-M}`. -/
theorem norm_hankelAmplitude_sub_sum_le {ν : ℝ} (hν : -1 / 2 < ν) {M : ℕ}
    (hM : ν - 1 / 2 ≤ (M : ℝ)) {x : ℝ} (hx : 0 < x) :
    ‖hankelAmplitude ν x -
        ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ))‖ ≤
      |Real.hankelCoeff ν M| * x ^ (-(M : ℝ)) := by
  have hGpos : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG_real : Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
  have hA := hankelAmplitudeIntegrable_of_pos hν hx
  rw [hankelAmplitudeIntegrable_def] at hA
  have hpoly_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      choosePoly (ν - 1 / 2) M (u / (2 * x))) (Ioi 0) := by
    have hsum : IntegrableOn (fun u : ℝ ↦ ∑ k ∈ Finset.range M,
        (Ring.choose (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
          ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) * (u : ℂ) ^ k)) (Ioi 0) :=
      integrable_finsetSum _ fun k _ ↦ by
        have hR := integrableOn_exp_neg_mul_rpow' (s := ν - 1 / 2 + (k : ℝ))
          (by linarith [k.cast_nonneg (α := ℝ)])
        refine IntegrableOn.congr_fun
          ((hR.ofReal (𝕜 := ℂ)).const_mul
            ((Ring.choose (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k))
          (fun u (hu : 0 < u) ↦ by
            change (Ring.choose (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
                ((Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) =
              (Ring.choose (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
                ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) * (u : ℂ) ^ k)
            rw [Real.rpow_add hu, Real.rpow_natCast, ofReal_mul, ofReal_mul, ofReal_pow,
              ofReal_cpow hu.le, show ((ν - 1 / 2 : ℝ) : ℂ) = (ν : ℂ) - 1 / 2 by push_cast; ring]
            ring)
          measurableSet_Ioi
    refine hsum.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    rw [choosePoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show I * ((u / (2 * x) : ℝ) : ℂ) = (I / (2 * (x : ℂ))) * (u : ℂ) by push_cast; ring,
      mul_pow, show ((ν - 1 / 2 : ℝ) : ℂ) = (ν : ℂ) - 1 / 2 by push_cast; ring]
    ring
  have hsum_eq : (Gamma ((ν : ℂ) + 1 / 2))⁻¹ *
      (∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        choosePoly (ν - 1 / 2) M (u / (2 * x))) =
      ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ)) := by
    have hcongr : ∀ u ∈ Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
        choosePoly (ν - 1 / 2) M (u / (2 * x)) =
        ∑ k ∈ Finset.range M, (Ring.choose (ν - 1 / 2) k : ℂ) * (I / (2 * (x : ℂ))) ^ k *
          ((Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) : ℝ) : ℂ) := fun u (hu : 0 < u) ↦ by
      rw [choosePoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show I * ((u / (2 * x) : ℝ) : ℂ) = (I / (2 * (x : ℂ))) * (u : ℂ) by push_cast; ring,
        mul_pow, show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow hu.le, Real.rpow_add hu, Real.rpow_natCast, ofReal_mul, ofReal_mul,
        ofReal_pow]
      ring
    have hint_k : ∀ k : ℕ, IntegrableOn (fun u : ℝ ↦ (Ring.choose (ν - 1 / 2) k : ℂ) *
        (I / (2 * (x : ℂ))) ^ k *
          ((Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) : ℝ) : ℂ)) (Ioi 0) := fun k ↦
      ((integrableOn_exp_neg_mul_rpow' (by linarith [k.cast_nonneg (α := ℝ)])).ofReal
        (𝕜 := ℂ)).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_finsetSum _ fun k _ ↦ hint_k k,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal]
    have hG_int : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (ν - 1 / 2 + (k : ℝ)) =
        Real.Gamma (ν + 1 / 2 + (k : ℝ)) := by
      rw [Real.Gamma_eq_integral (s := ν + 1 / 2 + (k : ℝ)) (by linarith [k.cast_nonneg (α := ℝ)])]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 2; ring
    have hcoeff : (Real.hankelCoeff ν k : ℂ) = (Ring.choose (ν - 1 / 2) k : ℂ) *
        (1 / 2 : ℂ) ^ k * (Real.Gamma (ν + 1 / 2 + (k : ℝ)) : ℂ) /
          (Real.Gamma (ν + 1 / 2) : ℂ) := by
      have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (Real.ring_choose_mul_gamma_eq_hankelCoeff hν k)
      change ((Ring.choose (ν - 1 / 2) k * (1 / 2 : ℝ) ^ k *
          Real.Gamma (ν + 1 / 2 + (k : ℝ)) / Real.Gamma (ν + 1 / 2) : ℝ) : ℂ) =
        (Real.hankelCoeff ν k : ℂ) at h
      rw [ofReal_div, ofReal_mul, ofReal_mul, ofReal_pow, ofReal_div, ofReal_one, ofReal_ofNat,
        ofReal_ring_choose, show ((ν - 1 / 2 : ℝ) : ℂ) = (ν : ℂ) - 1 / 2 by push_cast; ring] at h
      exact h.symm
    have hGneC : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hGpos.ne'
    have hxneC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [hG_int, hG_real, hcoeff, zpow_neg, zpow_natCast, div_pow, mul_pow, div_pow, one_pow]
    field_simp [hGneC, pow_ne_zero k hxneC]
  have hdiff : hankelAmplitude ν x -
      ∑ k ∈ Finset.range M, I ^ k * (Real.hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ)) =
      (Gamma ((ν : ℂ) + 1 / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
          ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) -
            choosePoly (ν - 1 / 2) M (u / (2 * x))) := by
    rw [hankelAmplitude_def, ← hsum_eq, ← mul_sub, ← integral_sub hA hpoly_int]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (mul_sub _ _ _).symm
  rw [hdiff, norm_mul, hG_real, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hGpos]
  let dom : ℝ → ℝ := fun u ↦ (|Ring.choose (ν - 1 / 2) M| / (2 * x) ^ M) *
    (Real.exp (-u) * u ^ (ν - 1 / 2 + (M : ℝ)))
  have hdom_int : IntegrableOn dom (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow' (by linarith [M.cast_nonneg (α := ℝ)])).const_mul _
  have hint_le : ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((ν : ℂ) - 1 / 2)) *
      ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ ((ν : ℂ) - 1 / 2) -
        choosePoly (ν - 1 / 2) M (u / (2 * x)))‖ ≤ ∫ u in Ioi (0 : ℝ), dom u := by
    refine norm_integral_le_of_norm_le hdom_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show ((ν : ℂ) - 1 / 2) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hu.le, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _),
      show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by push_cast; ring]
    have hrem := norm_one_add_I_mul_cpow_sub_sum_choose_le hM (s := u / (2 * x))
      (div_pos hu (mul_pos zero_lt_two hx)).le
    change ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (((ν - 1 / 2 : ℝ) : ℂ)) -
      choosePoly (ν - 1 / 2) M (u / (2 * x))‖ ≤
        |Ring.choose (ν - 1 / 2) M| * (u / (2 * x)) ^ M at hrem
    calc Real.exp (-u) * u ^ (ν - 1 / 2) *
          ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (((ν - 1 / 2 : ℝ) : ℂ)) -
            choosePoly (ν - 1 / 2) M (u / (2 * x))‖
        ≤ Real.exp (-u) * u ^ (ν - 1 / 2) *
            (|Ring.choose (ν - 1 / 2) M| * (u / (2 * x)) ^ M) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = dom u := by
          dsimp only [dom]; rw [div_pow, Real.rpow_add hu, Real.rpow_natCast]; ring
  have hdom_eval : (Real.Gamma (ν + 1 / 2))⁻¹ * ∫ u in Ioi (0 : ℝ), dom u =
      |Real.hankelCoeff ν M| * x ^ (-(M : ℝ)) := by
    dsimp only [dom]
    rw [integral_const_mul]
    have hG_M : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (ν - 1 / 2 + (M : ℝ)) =
        Real.Gamma (ν + 1 / 2 + (M : ℝ)) := by
      rw [Real.Gamma_eq_integral (s := ν + 1 / 2 + (M : ℝ)) (by linarith [M.cast_nonneg (α := ℝ)])]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 2; ring
    have hGM_pos : 0 < Real.Gamma (ν + 1 / 2 + (M : ℝ)) :=
      Real.Gamma_pos_of_pos (by linarith [M.cast_nonneg (α := ℝ)])
    have habs_coeff : |Real.hankelCoeff ν M| =
        |Ring.choose (ν - 1 / 2) M| * (1 / 2 : ℝ) ^ M *
          Real.Gamma (ν + 1 / 2 + (M : ℝ)) / Real.Gamma (ν + 1 / 2) := by
      rw [← Real.ring_choose_mul_gamma_eq_hankelCoeff hν M, abs_div, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ M), abs_of_pos hGM_pos, abs_of_pos hGpos]
    rw [hG_M, habs_coeff, Real.rpow_neg hx.le, Real.rpow_natCast, mul_pow, one_div, inv_pow]
    field_simp [hGpos.ne', pow_ne_zero M hx.ne', pow_ne_zero M (two_ne_zero (α := ℝ))]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hGpos.le)).trans_eq hdom_eval

end Complex

namespace Real

/-! ### Watson's trigonometric Hankel remainder bound for `Real.besselJ` and base cases -/

private lemma sum_hankelCoeff_two_mul_eq' (ν : ℝ) (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (2 * N),
        Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ)) =
      (hankelEvenPoly ν N x : ℂ) + Complex.I * (hankelOddPoly ν N x : ℂ) := by
  induction N with
  | zero => simp [hankelEvenPoly_zero, hankelOddPoly_zero]
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, hankelEvenPoly_succ, hankelOddPoly_succ,
      show Complex.I ^ (2 * N) = (-1 : ℂ) ^ N by rw [pow_mul, Complex.I_sq],
      show Complex.I ^ (2 * N + 1) = Complex.I * (-1 : ℂ) ^ N by
        rw [pow_succ, pow_mul, Complex.I_sq, mul_comm],
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    push_cast; ring

/-- **Watson's exact Hankel cosine approximation error bound for `Real.besselJ ν x`**:
for `-1 / 2 < ν`, `ν - 1 / 2 ≤ (2 * N : ℝ)`, and `0 < x`,
`|besselJ ν x - hankelCosApprox ν N x| ≤ √(2 / (π * x)) * |hankelCoeff ν (2 * N)| * x^(-2 * N)`. -/
theorem abs_besselJ_sub_hankelCosApprox_le {ν : ℝ} (hν : -1 / 2 < ν) {N : ℕ}
    (hN : ν - 1 / 2 ≤ (2 * N : ℝ)) {x : ℝ} (hx : 0 < x) :
    |besselJ ν x - hankelCosApprox ν N x| ≤
      sqrt (2 / (π * x)) * |hankelCoeff ν (2 * N)| * x ^ (-((2 * N : ℕ) : ℝ)) := by
  have hcos : hankelCosApprox ν N x = sqrt (2 / (π * x)) *
      (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
        ∑ k ∈ Finset.range (2 * N),
          Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ))).re := by
    rw [sum_hankelCoeff_two_mul_eq', hankelCosApprox_def]; congr 1
    rw [show Complex.I * (hankelPhase ν x : ℂ) = (hankelPhase ν x : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im]
  rw [besselJ_eq_sqrt_mul_re_hankelAmplitude hν hx, hcos, ← mul_sub, ← Complex.sub_re,
    ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  have hN' : ν - 1 / 2 ≤ ((2 * N : ℕ) : ℝ) := by push_cast; exact hN
  calc |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _).re|
      ≤ ‖Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _‖ := Complex.abs_re_le_norm _
    _ = ‖Complex.hankelAmplitude ν x - ∑ k ∈ Finset.range (2 * N),
          Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ))‖ := by
        rw [norm_mul, Complex.norm_exp, show (Complex.I * (hankelPhase ν x : ℂ)).re = 0 by simp,
          exp_zero, one_mul]
    _ ≤ |hankelCoeff ν (2 * N)| * x ^ (-((2 * N : ℕ) : ℝ)) :=
        Complex.norm_hankelAmplitude_sub_sum_le hν hN' hx

/-- Sharpness witness at half-integer order `ν = 1 / 2, N = 1`: Watson's remainder bound vanishes
identically (`hankelCoeff (1 / 2) 2 = 0`), recovering
`besselJ (1 / 2) x = hankelCosApprox (1 / 2) 1 x`. -/
theorem abs_besselJ_one_half_sub_hankelCosApprox_one_eq_zero {x : ℝ} (hx : 0 < x) :
    |besselJ (1 / 2) x - hankelCosApprox (1 / 2) 1 x| = 0 := by
  have h := abs_besselJ_sub_hankelCosApprox_le (ν := 1 / 2) (N := 1) (by norm_num) (by norm_num) hx
  rw [show (2 * 1 : ℕ) = 1 + 1 from rfl, hankelCoeff_one_half 1, abs_zero, mul_zero, zero_mul] at h
  exact le_antisymm h (abs_nonneg _)

/-- Concrete explicit bound at order `ν = 0, N = 1`: for every `0 < x`,
`|besselJ 0 x - hankelCosApprox 0 1 x| ≤ √(2 / (π * x)) * (9 / 128) / x ^ 2`. -/
theorem abs_besselJ_zero_sub_hankelCosApprox_one_le {x : ℝ} (hx : 0 < x) :
    |besselJ 0 x - hankelCosApprox 0 1 x| ≤ sqrt (2 / (π * x)) * (9 / 128 : ℝ) / x ^ 2 := by
  have h := abs_besselJ_sub_hankelCosApprox_le (ν := 0) (N := 1) (by norm_num) (by norm_num) hx
  have hc2 : |hankelCoeff 0 (2 * 1)| = 9 / 128 := by
    rw [show (2 * 1 : ℕ) = 1 + 1 from rfl, hankelCoeff_succ, hankelCoeff_one]; norm_num
  have hpow : x ^ (-((2 * 1 : ℕ) : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one, rpow_neg hx.le, ← rpow_natCast]
    norm_num
  exact h.trans_eq (by rw [hc2, hpow, ← div_eq_mul_inv])

end Real

end
