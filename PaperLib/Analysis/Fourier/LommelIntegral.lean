module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.BesselZero
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter

/-!
# Lommel $L^2$ Integrals, 2D Jacobi–Anger Series, and Bessel-Product Independence

This module develops the radial and planar analysis of integer-order Bessel functions of the first
kind `Real.besselJ` needed for polar orthonormal decompositions and Fourier–Bessel integral
operators on Euclidean disks:

1. **Uniform factorial upper bound**: explicit summable majorant
   `exp ((R / 2)^2) * ((R / 2)^|m| / |m|!)` dominating `|J_m(x)|` uniformly on `|x| ≤ R` across all
   `m : ℤ`, together with product summability on `ℤ × ℤ`.
2. **Integer-order Lommel $L^2$ recurrence identity, 2D ball integrals, and Neumann–Lommel sums**:
   DLMF 10.22.5 primitive `∫_0^a x J_m(x)^2 dx = (a^2 / 2) (J_m(a)^2 - J_{m-1}(a) J_{m+1}(a))`,
   radial integration and rescaling over `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r`, and exact
   infinite sums over `ℤ` and `ℕ`.
3. **2D plane-wave Jacobi–Anger expansions**: cosine-shifted Jacobi–Anger expansion and bivariate
   angular Fourier expansion of `exp (-i κ ⟪xhat - d, y⟫_ℝ)` for unit vectors
   `xhat, d : EuclideanSpace ℝ (Fin 2)`.
4. **Symmetry, Neumann's Bessel-product integral, linear independence, and origin asymptotics**:
   reflection `J_{-m} J_{-(m-j)} = (-1)^j J_m J_{m-j}`, Neumann's integral representation of
   `J_m(z) J_{m-p}(z)`, unconditional linear independence of `(r ↦ J_m(α r) J_{m-j}(α r))_{m ≥ j/2}`
   on `Set.Ioo a b` for `α ≠ 0` and `a < b`, quadratic origin limits for `j = 2` at `m = 1, 2`, and
   sharpness counterexamples when `α = 0` or without `j / 2 ≤ m`.

## Main declarations

* `Real.besselJUpperBound`, `Real.besselJUpperBound_def`, `Real.besselJUpperBound_neg`,
  `Real.besselJUpperBound_natCast`, `Real.besselJUpperBound_nonneg`,
  `Real.summable_besselJUpperBound`, `Real.summable_besselJUpperBound_mul`,
  `Real.abs_besselJ_int_le_besselJUpperBound`.
* `Real.integral_mul_besselJ_int_sq`, `Real.setIntegral_ball_besselJ_int_sq`,
  `Real.mul_sq_setIntegral_ball_besselJ_int_sq`, `Real.hasSum_besselJ_sub_one_mul_add_one`,
  `Real.hasSum_besselJ_sq_sub_mul`, `Real.hasSum_nat_besselJ_sq_sub_mul`.
* `Complex.hasSum_exp_neg_I_mul_cos_sub`, `Complex.hasSum_planeWave_diff_jacobiAnger`.
* `Real.besselJ_neg_mul_besselJ_neg_sub`, `Complex.besselJ_mul_besselJ_sub_eq_integral`,
  `Complex.linearIndependent_besselJ_mul_besselJ_sub_Ioo`,
  `Real.linearIndependent_besselJ_mul_besselJ_sub_Ioo`,
  `Real.tendsto_besselJ_mul_besselJ_div_sq_two_one`,
  `Real.tendsto_besselJ_mul_besselJ_div_sq_two_two`,
  `Real.not_linearIndependent_besselJ_mul_besselJ_sub_zero`,
  `Complex.not_linearIndependent_besselJ_mul_besselJ_sub_zero`,
  `Real.not_linearIndependent_int_besselJ_mul_besselJ_sub`,
  `Complex.not_linearIndependent_int_besselJ_mul_besselJ_sub`.

## References

* Nuutti Hyvönen, Lisa Schätzle, *Direct reconstruction for acoustic inverse Born scattering*,
  arXiv:2606.05977 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real Polynomial InnerProductSpace

/-! ### 1. Uniform factorial upper bound for integer-order Bessel functions -/

namespace Real

/-- Explicit factorial upper-bound sequence `exp ((R / 2)^2) * ((R / 2)^|m| / |m|!)` dominating
`|J_m(x)|` uniformly for `|x| ≤ R` across all integer orders `m : ℤ`. -/
def besselJUpperBound (R : ℝ) (m : ℤ) : ℝ :=
  exp ((R / 2) ^ 2) * ((R / 2) ^ m.natAbs / (m.natAbs.factorial : ℝ))

/-- Unfolding formula for `Real.besselJUpperBound`. -/
lemma besselJUpperBound_def (R : ℝ) (m : ℤ) :
    besselJUpperBound R m =
      exp ((R / 2) ^ 2) * ((R / 2) ^ m.natAbs / (m.natAbs.factorial : ℝ)) := by
  rfl

/-- Symmetry `besselJUpperBound R (-m) = besselJUpperBound R m` for all `R : ℝ` and `m : ℤ`. -/
@[simp, grind =]
theorem besselJUpperBound_neg (R : ℝ) (m : ℤ) :
    besselJUpperBound R (-m) = besselJUpperBound R m := by
  simp [besselJUpperBound_def]

/-- Natural-order formula `besselJUpperBound R (n : ℤ) = exp ((R / 2)^2) * ((R / 2)^n / n!)`. -/
@[simp, grind =]
theorem besselJUpperBound_natCast (R : ℝ) (n : ℕ) :
    besselJUpperBound R (n : ℤ) = exp ((R / 2) ^ 2) * ((R / 2) ^ n / (n.factorial : ℝ)) := by
  simp [besselJUpperBound_def]

/-- Nonnegativity of `Real.besselJUpperBound R m` for `0 ≤ R` and `m : ℤ`. -/
theorem besselJUpperBound_nonneg {R : ℝ} (hR : 0 ≤ R) (m : ℤ) :
    0 ≤ besselJUpperBound R m := by
  rw [besselJUpperBound_def]; positivity

/-- Summability of `m ↦ Real.besselJUpperBound R m` over `ℤ` for every `R : ℝ`. -/
theorem summable_besselJUpperBound (R : ℝ) : Summable (besselJUpperBound R) := by
  have hnat : Summable fun n : ℕ ↦ besselJUpperBound R (n : ℤ) := by
    simpa [besselJUpperBound_natCast] using
      (summable_pow_div_factorial (R / 2)).mul_left (exp ((R / 2) ^ 2))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun n ↦ (besselJUpperBound_neg R n).symm⟩

private lemma norm_besselJUpperBound (R : ℝ) (m : ℤ) :
    ‖besselJUpperBound R m‖ = besselJUpperBound |R| m := by
  simp only [besselJUpperBound_def, norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_pow,
    Nat.abs_cast, show |(2 : ℝ)| = 2 by norm_num]
  rw [div_pow R 2 2, div_pow |R| 2 2, sq_abs, div_pow |R| 2 m.natAbs]

/-- Product summability of `(p.1, p.2) ↦ besselJUpperBound R₁ p.1 * besselJUpperBound R₂ p.2`
over `ℤ × ℤ` for all `R₁, R₂ : ℝ`. -/
theorem summable_besselJUpperBound_mul (R₁ R₂ : ℝ) :
    Summable fun p : ℤ × ℤ ↦ besselJUpperBound R₁ p.1 * besselJUpperBound R₂ p.2 :=
  summable_mul_of_summable_norm
    ((summable_besselJUpperBound |R₁|).congr fun m ↦ (norm_besselJUpperBound R₁ m).symm)
    ((summable_besselJUpperBound |R₂|).congr fun n ↦ (norm_besselJUpperBound R₂ n).symm)

/-- Uniform factorial upper bound `|J_m(x)| ≤ besselJUpperBound R m` for `|x| ≤ R` and `m : ℤ`. -/
theorem abs_besselJ_int_le_besselJUpperBound {R x : ℝ} (hx : |x| ≤ R) (m : ℤ) :
    |besselJ (m : ℝ) x| ≤ besselJUpperBound R m := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hnat (n : ℕ) : |besselJ (n : ℝ) x| ≤ besselJUpperBound R (n : ℤ) := by
    set C : ℝ := exp ((R / 2) ^ 2)
    have hterm_le (j : ℕ) :
        ‖(-1 : ℝ) ^ j * (x / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * (j + n).factorial)‖ ≤
          (((R / 2) ^ 2) ^ j / (j.factorial : ℝ)) * ((R / 2) ^ n / (n.factorial : ℝ)) := by
      rw [norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_mul, Nat.abs_cast, Nat.abs_cast, pow_add,
        pow_mul]
      have hx2 : |x| / 2 ≤ R / 2 := by linarith
      have hfac : (n.factorial : ℝ) ≤ ((j + n).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left n j))
      calc ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ n / ((j.factorial : ℝ) * (j + n).factorial)
          ≤ ((R / 2) ^ 2) ^ j * (R / 2) ^ n / ((j.factorial : ℝ) * (j + n).factorial) := by gcongr
        _ ≤ ((R / 2) ^ 2) ^ j * (R / 2) ^ n / ((j.factorial : ℝ) * n.factorial) := by gcongr
        _ = (((R / 2) ^ 2) ^ j / (j.factorial : ℝ)) * ((R / 2) ^ n / (n.factorial : ℝ)) := by ring
    have hsum_dom : HasSum (fun j : ℕ ↦
        (((R / 2) ^ 2) ^ j / (j.factorial : ℝ)) * ((R / 2) ^ n / (n.factorial : ℝ)))
        (C * ((R / 2) ^ n / (n.factorial : ℝ))) :=
      (by simpa [C, exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp ((R / 2) ^ 2) : HasSum _ C).mul_right _
    have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [besselJUpperBound_natCast, ← (hasSum_besselJ_natCast n x).tsum_eq, ← norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsub_sum).trans
      ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact hnat n
  · rw [besselJ_neg_int, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      besselJUpperBound_neg]
    exact hnat n

/-! ### 2. Integer-order Lommel $L^2$ recurrence identity and 2D ball integrals -/

/-- **Lommel $L^2$ recurrence integral identity** (DLMF 10.22.5): for every `m : ℤ` and `a : ℝ`,
`∫ x in 0..a, x * J_m(x)^2 = (a^2 / 2) * (J_m(a)^2 - J_{m - 1}(a) * J_{m + 1}(a))`. -/
theorem integral_mul_besselJ_int_sq (m : ℤ) (a : ℝ) :
    ∫ x in (0 : ℝ)..a, x * (besselJ (m : ℝ) x) ^ 2 =
      a ^ 2 / 2 * ((besselJ (m : ℝ) a) ^ 2 -
        besselJ ((m - 1 : ℤ) : ℝ) a * besselJ ((m + 1 : ℤ) : ℝ) a) := by
  let F : ℝ → ℝ := fun x ↦
    x ^ 2 / 2 * ((besselJ (m : ℝ) x) ^ 2 -
      besselJ ((m - 1 : ℤ) : ℝ) x * besselJ ((m + 1 : ℤ) : ℝ) x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt F (x * (besselJ (m : ℝ) x) ^ 2) x := fun x _ ↦ by
    have hd0 := hasDerivAt_besselJ_int m x
    have hdm := hasDerivAt_besselJ_int (m - 1) x
    have hdp := hasDerivAt_besselJ_int (m + 1) x
    rw [show (m : ℝ) - 1 = ((m - 1 : ℤ) : ℝ) by push_cast; ring,
      show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring] at hd0
    rw [show ((m - 1 : ℤ) : ℝ) - 1 = ((m - 2 : ℤ) : ℝ) by push_cast; ring,
      show ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by push_cast; ring] at hdm
    rw [show ((m + 1 : ℤ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      show ((m + 1 : ℤ) : ℝ) + 1 = ((m + 2 : ℤ) : ℝ) by push_cast; ring] at hdp
    have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    refine (hx2.fun_mul ((hd0.pow 2).fun_sub (hdm.fun_mul hdp))).congr_deriv ?_
    have r_m := two_mul_self_mul_besselJ ((m - 1 : ℤ) : ℝ) x
    have r_p := two_mul_self_mul_besselJ ((m + 1 : ℤ) : ℝ) x
    rw [show ((m - 1 : ℤ) : ℝ) - 1 = ((m - 2 : ℤ) : ℝ) by push_cast; ring,
      show ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by push_cast; ring] at r_m
    rw [show ((m + 1 : ℤ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      show ((m + 1 : ℤ) : ℝ) + 1 = ((m + 2 : ℤ) : ℝ) by push_cast; ring] at r_p
    have hc : ((m + 1 : ℤ) : ℝ) - ((m - 1 : ℤ) : ℝ) = 2 := by push_cast; ring
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    linear_combination
      (x / 4) * besselJ ((m + 1 : ℤ) : ℝ) x * r_m -
      (x / 4) * besselJ ((m - 1 : ℤ) : ℝ) x * r_p +
      (x / 2) * besselJ ((m - 1 : ℤ) : ℝ) x * besselJ ((m + 1 : ℤ) : ℝ) x * hc
  have hcont : Continuous fun x : ℝ ↦ x * (besselJ (m : ℝ) x) ^ 2 :=
    continuous_id.mul ((continuous_besselJ_int m).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)]
  simp [F]

private lemma setIntegral_ball_fin_two_norm (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g ‖y‖ =
      2 * π * ∫ ρ in (0 : ℝ)..r, ρ * g ρ := by
  have hball : ∀ y : EuclideanSpace ℝ (Fin 2),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r).indicator (fun z ↦ g ‖z‖) y =
        (Iio r).indicator g ‖y‖ := fun y ↦ by
    by_cases hy : ‖y‖ < r <;> simp [Metric.mem_ball, dist_zero_right, hy]
  rw [← integral_indicator measurableSet_ball]
  simp_rw [hball]
  rw [integral_fun_norm_addHaar volume ((Iio r).indicator g)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal pi_pos.le]
  rw [hdim, hvol]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← mul_assoc]
  congr 1
  have hind : ∀ ρ ∈ Ioi (0 : ℝ),
      ρ * (Iio r).indicator g ρ = (Iio r).indicator (fun t ↦ t * g t) ρ := fun ρ _ ↦ by
    by_cases hρ : ρ < r <;> simp [hρ]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]

/-- **2D ball Bessel $L^2$ integral identity**: for `m : ℤ`, `κ : ℝ`, and `0 ≤ r`,
`∫_{B_r(0)} J_m(κ ‖y‖)^2 dy = π r^2 (J_m(κ r)^2 - J_{m - 1}(κ r) J_{m + 1}(κ r))`. -/
theorem setIntegral_ball_besselJ_int_sq (m : ℤ) (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, (besselJ (m : ℝ) (κ * ‖y‖)) ^ 2 =
      π * r ^ 2 * ((besselJ (m : ℝ) (κ * r)) ^ 2 -
        besselJ ((m - 1 : ℤ) : ℝ) (κ * r) * besselJ ((m + 1 : ℤ) : ℝ) (κ * r)) := by
  rw [setIntegral_ball_fin_two_norm (fun t ↦ (besselJ (m : ℝ) (κ * t)) ^ 2) hr]
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp only [zero_mul]
    have hprod : besselJ ((m - 1 : ℤ) : ℝ) 0 * besselJ ((m + 1 : ℤ) : ℝ) 0 = 0 := by
      rw [besselJ_zero, besselJ_zero]
      split_ifs with h1 h2
      · have hm1 : m - 1 = 0 := Int.cast_eq_zero.mp h1
        have hm2 : m + 1 = 0 := Int.cast_eq_zero.mp h2
        omega
      all_goals simp
    have hint : ∫ ρ in (0 : ℝ)..r, ρ * (besselJ (m : ℝ) 0) ^ 2 =
        r ^ 2 / 2 * (besselJ (m : ℝ) 0) ^ 2 := by
      simp_rw [mul_comm _ ((besselJ (m : ℝ) 0) ^ 2)]
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hint, hprod, sub_zero]; ring
  · have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ ↦ x * (besselJ (m : ℝ) x) ^ 2) (a := (0 : ℝ)) (b := r) hκ
    rw [mul_zero, smul_eq_mul, integral_mul_besselJ_int_sq m (κ * r)] at hsub
    have hscale : ∫ ρ in (0 : ℝ)..r, (κ * ρ) * (besselJ (m : ℝ) (κ * ρ)) ^ 2 =
        κ * ∫ ρ in (0 : ℝ)..r, ρ * (besselJ (m : ℝ) (κ * ρ)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun ρ _ ↦ by ring
    rw [hscale] at hsub
    have hrad : ∫ ρ in (0 : ℝ)..r, ρ * (besselJ (m : ℝ) (κ * ρ)) ^ 2 =
        κ⁻¹ * (κ⁻¹ * ((κ * r) ^ 2 / 2 * ((besselJ (m : ℝ) (κ * r)) ^ 2 -
          besselJ ((m - 1 : ℤ) : ℝ) (κ * r) * besselJ ((m + 1 : ℤ) : ℝ) (κ * r)))) := by
      have h := congrArg (κ⁻¹ * ·) hsub
      rwa [← mul_assoc, inv_mul_cancel₀ hκ, one_mul] at h
    rw [hrad]; field_simp [hκ]

/-- Rescaling identity `κ^2 ∫_{B_r(0)} J_m(κ ‖y‖)^2 dy = ∫_{B_{κ r}(0)} J_m(‖z‖)^2 dz` for
`0 < κ` and `0 ≤ r`. -/
theorem mul_sq_setIntegral_ball_besselJ_int_sq (m : ℤ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) :
    κ ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        (besselJ (m : ℝ) (κ * ‖y‖)) ^ 2 =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (κ * r), (besselJ (m : ℝ) ‖z‖) ^ 2 := by
  rw [setIntegral_ball_besselJ_int_sq m κ hr]
  have h1 := setIntegral_ball_besselJ_int_sq m 1 (mul_nonneg hκ.le hr)
  simp only [one_mul] at h1
  rw [h1]; ring

end Real

/-! ### 3. Two-dimensional plane-wave Jacobi–Anger expansions -/

namespace Complex

/-- **Cosine-shifted Jacobi–Anger expansion**: for all `r, θ, φ : ℝ`,
`∑_{m ∈ ℤ} (-i)^m J_m(r) exp (i m (θ - φ)) = exp (-i r cos (θ - φ))`. -/
theorem hasSum_exp_neg_I_mul_cos_sub (r θ φ : ℝ) :
    HasSum (fun m : ℤ ↦ (-I) ^ m * (Real.besselJ (m : ℝ) r : ℂ) *
      exp (I * (m : ℂ) * ((θ - φ : ℝ) : ℂ)))
      (exp (-I * (r : ℂ) * (Real.cos (θ - φ) : ℂ))) := by
  have h := hasSum_jacobiAnger (r : ℂ) (θ - φ - Real.pi / 2)
  have hrhs : exp (I * (r : ℂ) * (Real.sin (θ - φ - Real.pi / 2) : ℂ)) =
      exp (-I * (r : ℂ) * (Real.cos (θ - φ) : ℂ)) := by
    rw [Real.sin_sub_pi_div_two, ofReal_neg]; congr 1; ring
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  have hnegI : exp (-(Real.pi / 2 : ℂ) * I) = -I := by
    rw [show -(Real.pi / 2 : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp : exp (I * (m : ℂ) * ((θ - φ - Real.pi / 2 : ℝ) : ℂ)) =
      (-I) ^ m * exp (I * (m : ℂ) * ((θ - φ : ℝ) : ℂ)) := by
    rw [show I * (m : ℂ) * ((θ - φ - Real.pi / 2 : ℝ) : ℂ) =
      (m : ℂ) * (-(Real.pi / 2 : ℂ) * I) + I * (m : ℂ) * ((θ - φ : ℝ) : ℂ) by push_cast; ring,
      exp_add, exp_intCast_mul, hnegI]
  rw [← Real.ofReal_besselJ_intCast, hexp]; ring

private lemma toComplex_eq_exp_arg_of_norm_one {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    (v 0 : ℂ) + I * (v 1 : ℂ) = exp (I * (arg ((v 0 : ℂ) + I * (v 1 : ℂ)) : ℂ)) := by
  set z : ℂ := (v 0 : ℂ) + I * (v 1 : ℂ)
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply, show z.re = v 0 by simp [z],
      show z.im = v 1 by simp [z], ← sq, ← sq,
      ← show ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp,
      hv, one_pow]
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have harg := norm_mul_exp_arg_mul_I z
  rw [hnorm, ofReal_one, one_mul, mul_comm _ I] at harg
  exact harg.symm

private lemma inner_unit_eq_norm_mul_cos_sub {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, y⟫_ℝ = ‖y‖ * Real.cos (arg ((v 0 : ℂ) + I * (v 1 : ℂ)) -
      arg ((y 0 : ℂ) + I * (y 1 : ℂ))) := by
  set zv : ℂ := (v 0 : ℂ) + I * (v 1 : ℂ)
  set zy : ℂ := (y 0 : ℂ) + I * (y 1 : ℂ)
  have hv_exp := toComplex_eq_exp_arg_of_norm_one hv
  have hv0 : v 0 = Real.cos (arg zv) := by
    simpa [zv, mul_comm I, exp_ofReal_mul_I_re] using congrArg re hv_exp
  have hv1 : v 1 = Real.sin (arg zv) := by
    simpa [zv, mul_comm I, exp_ofReal_mul_I_im] using congrArg im hv_exp
  have hzy_norm : ‖zy‖ = ‖y‖ := by
    have hsq : ‖zy‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply, show zy.re = y 0 by simp [zy],
        show zy.im = y 1 by simp [zy], ← sq, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg zy, norm_nonneg y]
  have hy_polar := norm_mul_exp_arg_mul_I zy
  rw [hzy_norm] at hy_polar
  have hy0 : y 0 = ‖y‖ * Real.cos (arg zy) := by
    simpa [zy, re_ofReal_mul, exp_ofReal_mul_I_re] using (congrArg re hy_polar).symm
  have hy1 : y 1 = ‖y‖ * Real.sin (arg zy) := by
    simpa [zy, im_ofReal_mul, exp_ofReal_mul_I_im] using (congrArg im hy_polar).symm
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hv0, hv1, hy0, hy1, Real.cos_sub]; ring

/-- **Two-dimensional plane-wave difference Jacobi–Anger expansion**: for `κ : ℝ`, unit vectors
`xhat, d : EuclideanSpace ℝ (Fin 2)` (`‖xhat‖ = 1`, `‖d‖ = 1`), and `y : EuclideanSpace ℝ (Fin 2)`,
with `φ = arg (y 0 + I * y 1)`, `zx = xhat 0 + I * xhat 1`, and `zd = d 0 + I * d 1`, the bivariate
series over `p : ℤ × ℤ` of
`I^(p.2 - p.1) exp (I (p.2 - p.1) φ) J_{p.1}(κ ‖y‖) J_{p.2}(κ ‖y‖) zx^p.1 (star zd)^p.2` sums to
`exp (-I κ ⟪xhat - d, y⟫_ℝ)`. -/
theorem hasSum_planeWave_diff_jacobiAnger (κ : ℝ) {xhat d : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖xhat‖ = 1) (hd : ‖d‖ = 1) (y : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun p : ℤ × ℤ ↦
      I ^ (p.2 - p.1) *
        exp (I * ((p.2 - p.1 : ℤ) : ℂ) * (arg ((y 0 : ℂ) + I * (y 1 : ℂ)) : ℂ)) *
        (Real.besselJ (p.1 : ℝ) (κ * ‖y‖) : ℂ) *
        (Real.besselJ (p.2 : ℝ) (κ * ‖y‖) : ℂ) *
        ((xhat 0 : ℂ) + I * (xhat 1 : ℂ)) ^ p.1 *
        (star ((d 0 : ℂ) + I * (d 1 : ℂ))) ^ p.2)
      (exp (-I * (κ : ℂ) * (⟪xhat - d, y⟫_ℝ : ℂ))) := by
  set φ : ℝ := arg ((y 0 : ℂ) + I * (y 1 : ℂ))
  set zx : ℂ := (xhat 0 : ℂ) + I * (xhat 1 : ℂ)
  set zd : ℂ := (d 0 : ℂ) + I * (d 1 : ℂ)
  set θx : ℝ := arg zx
  set θd : ℝ := arg zd
  have hzx : zx = exp (I * (θx : ℂ)) := toComplex_eq_exp_arg_of_norm_one hx
  have hzd : star zd = exp (-I * (θd : ℂ)) := by
    have h := congrArg star (toComplex_eq_exp_arg_of_norm_one hd)
    change star zd = star (exp (I * (θd : ℂ))) at h
    rw [h, star_def, ← exp_conj]; congr 1; simp
  have h1 := hasSum_exp_neg_I_mul_cos_sub (κ * ‖y‖) θx φ
  have h2_raw := conjCLE.toContinuousLinearMap.hasSum
    (hasSum_exp_neg_I_mul_cos_sub (κ * ‖y‖) θd φ)
  have h2 : HasSum (fun n : ℤ ↦ I ^ n * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) *
        exp (-I * (n : ℂ) * ((θd - φ : ℝ) : ℂ)))
      (exp (I * ((κ * ‖y‖ : ℝ) : ℂ) * (Real.cos (θd - φ) : ℂ))) := by
    convert h2_raw using 1
    · ext n
      simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul, map_zpow₀, map_neg, conj_I,
        neg_neg, conj_ofReal, ← exp_conj, map_intCast]
    · simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, ← exp_conj, map_mul, map_neg,
        conj_I, neg_neg, conj_ofReal]
  have hnorm1 : Summable fun m : ℤ ↦
      ‖(-I) ^ m * (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) *
        exp (I * (m : ℂ) * ((θx - φ : ℝ) : ℂ))‖ :=
    (Real.summable_besselJUpperBound |κ * ‖y‖|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_I, one_zpow, one_mul, norm_real,
        Real.norm_eq_abs, show I * (m : ℂ) * ((θx - φ : ℝ) : ℂ) =
          (((m : ℝ) * (θx - φ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact Real.abs_besselJ_int_le_besselJUpperBound le_rfl m
  have hnorm2 : Summable fun n : ℤ ↦
      ‖I ^ n * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) *
        exp (-I * (n : ℂ) * ((θd - φ : ℝ) : ℂ))‖ :=
    (Real.summable_besselJUpperBound |κ * ‖y‖|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, norm_mul, norm_zpow, norm_I, one_zpow, one_mul, norm_real, Real.norm_eq_abs,
        show -I * (n : ℂ) * ((θd - φ : ℝ) : ℂ) =
          ((-(n : ℝ) * (θd - φ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact Real.abs_besselJ_int_le_besselJUpperBound le_rfl n
  have hprod := h1.mul h2 (summable_mul_of_summable_norm hnorm1 hnorm2)
  have hrhs : exp (-I * ((κ * ‖y‖ : ℝ) : ℂ) * (Real.cos (θx - φ) : ℂ)) *
        exp (I * ((κ * ‖y‖ : ℝ) : ℂ) * (Real.cos (θd - φ) : ℂ)) =
      exp (-I * (κ : ℂ) * (⟪xhat - d, y⟫_ℝ : ℂ)) := by
    rw [← exp_add, inner_sub_left, inner_unit_eq_norm_mul_cos_sub hx y,
      inner_unit_eq_norm_mul_cos_sub hd y]
    congr 1; push_cast; ring
  rw [hrhs] at hprod
  refine hprod.congr_fun fun ⟨m, n⟩ ↦ ?_
  have hIpow : (-I) ^ m * I ^ n = I ^ (n - m) := by
    rw [← inv_I, inv_zpow, ← zpow_neg, ← zpow_add₀ I_ne_zero]; congr 1; omega
  have hexp_split : exp (I * (m : ℂ) * ((θx - φ : ℝ) : ℂ)) *
        exp (-I * (n : ℂ) * ((θd - φ : ℝ) : ℂ)) =
      exp (I * ((n - m : ℤ) : ℂ) * (φ : ℂ)) * zx ^ m * (star zd) ^ n := by
    rw [hzx, hzd, ← exp_intCast_mul, ← exp_intCast_mul, ← exp_add, ← exp_add, ← exp_add]
    congr 1; push_cast; ring
  exact (calc
    ((-I) ^ m * (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) *
          exp (I * (m : ℂ) * ((θx - φ : ℝ) : ℂ))) *
        (I ^ n * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) *
          exp (-I * (n : ℂ) * ((θd - φ : ℝ) : ℂ)))
      = ((-I) ^ m * I ^ n) * (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) *
          (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) *
          (exp (I * (m : ℂ) * ((θx - φ : ℝ) : ℂ)) *
            exp (-I * (n : ℂ) * ((θd - φ : ℝ) : ℂ))) := by ring
    _ = I ^ (n - m) * exp (I * ((n - m : ℤ) : ℂ) * (φ : ℂ)) *
          (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) *
          (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) * zx ^ m * (star zd) ^ n := by
        rw [hIpow, hexp_split]; ring).symm

end Complex

/-! ### 4. Neumann's Bessel-product integral, Neumann–Lommel series, and linear independence -/

namespace Real

/-- Reflection symmetry `J_{-m}(x) J_{-(m - j)}(x) = (-1)^j J_m(x) J_{m - j}(x)` for `m, j : ℤ`. -/
theorem besselJ_neg_mul_besselJ_neg_sub (m j : ℤ) (x : ℝ) :
    besselJ ((-m : ℤ) : ℝ) x * besselJ ((-(m - j) : ℤ) : ℝ) x =
      (-1 : ℝ) ^ j * (besselJ (m : ℝ) x * besselJ ((m - j : ℤ) : ℝ) x) := by
  rw [besselJ_neg_int m x, besselJ_neg_int (m - j) x]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ j := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show m + (m - j) = 2 * (m - j) + j by omega,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, one_mul]
  linear_combination besselJ (m : ℝ) x * besselJ ((m - j : ℤ) : ℝ) x * hsign

end Real

namespace Complex

private lemma hasSum_besselJ_mul_besselJ_sub_fourier (p : ℕ) (z β : ℝ) :
    HasSum (fun k : ℤ ↦
      ((Real.besselJ (k : ℝ) z * Real.besselJ ((k - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ) *
        exp (I * ((2 * k - (p : ℤ) : ℤ) : ℂ) * (β : ℂ)))
      (I ^ p * (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ)) := by
  have hint_bessel : 2 * (Real.pi : ℂ) * (I ^ p * (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ)) =
      ∫ ψ in (-Real.pi)..Real.pi,
        exp (-I * (p : ℂ) * (ψ : ℂ)) *
          exp (I * ((2 * z * Real.sin β : ℝ) : ℂ) * (Real.cos ψ : ℂ)) := by
    have h0 := Real.integral_jacobiAnger_neg_pi_to_pi p (2 * z * Real.sin β)
    have hneg : ∫ ψ in (-Real.pi)..Real.pi,
          exp (I * (p : ℂ) * ((-ψ : ℝ) : ℂ)) *
            exp (I * ((2 * z * Real.sin β : ℝ) : ℂ) * (Real.cos (-ψ) : ℂ)) =
        ∫ θ in (-Real.pi)..Real.pi,
          exp (I * (p : ℂ) * (θ : ℂ)) *
            exp (I * ((2 * z * Real.sin β : ℝ) : ℂ) * (Real.cos θ : ℂ)) := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun θ : ℝ ↦ exp (I * (p : ℂ) * (θ : ℂ)) *
          exp (I * ((2 * z * Real.sin β : ℝ) : ℂ) * (Real.cos θ : ℂ)))
    rw [← mul_assoc, ← h0, ← hneg]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [Real.cos_neg, ofReal_neg]; congr 2; ring
  have hsn : Summable fun m : ℤ ↦ ‖besselJ (m : ℂ) (z : ℂ)‖ := by
    refine (Real.summable_besselJUpperBound |z|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [← Real.ofReal_besselJ_intCast, norm_real, Real.norm_eq_abs]
    exact Real.abs_besselJ_int_le_besselJUpperBound le_rfl m
  have hsn2 : Summable fun q : ℤ × ℤ ↦
      ‖besselJ (q.1 : ℂ) (z : ℂ)‖ * ‖besselJ (q.2 : ℂ) (z : ℂ)‖ :=
    Summable.mul_of_nonneg hsn hsn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hdom : HasSum (fun q : ℤ × ℤ ↦ ∫ ψ in (-Real.pi)..Real.pi,
        (besselJ (q.1 : ℂ) (z : ℂ) * besselJ (q.2 : ℂ) (z : ℂ) *
          exp (I * ((q.1 + q.2 : ℤ) : ℂ) * (β : ℂ))) *
          exp (((q.1 - q.2 - (p : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I))
      (∫ ψ in (-Real.pi)..Real.pi,
        exp (-I * (p : ℂ) * (ψ : ℂ)) *
          exp (I * ((2 * z * Real.sin β : ℝ) : ℂ) * (Real.cos ψ : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun q _ ↦ ‖besselJ (q.1 : ℂ) (z : ℂ)‖ * ‖besselJ (q.2 : ℂ) (z : ℂ)‖)
      (fun q ↦ by fun_prop) (fun q ↦ ae_of_all _ fun ψ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hsn2) intervalIntegrable_const (ae_of_all _ fun ψ _ ↦ ?_)
    · rw [norm_mul, norm_mul, norm_mul,
        show I * ((q.1 + q.2 : ℤ) : ℂ) * (β : ℂ) =
          ((((q.1 + q.2 : ℤ) : ℝ) * β : ℝ) : ℂ) * I by push_cast; ring,
        show ((q.1 - q.2 - (p : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I =
          ((((q.1 - q.2 - (p : ℤ) : ℤ) : ℝ) * ψ : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, mul_one]
    · have h1 := hasSum_jacobiAnger (z : ℂ) (ψ + β)
      have h2 := hasSum_jacobiAnger (z : ℂ) (-(ψ - β))
      have hnorm1 : Summable fun m : ℤ ↦
          ‖besselJ (m : ℂ) (z : ℂ) * exp (I * (m : ℂ) * ((ψ + β : ℝ) : ℂ))‖ :=
        hsn.congr fun m ↦ by
          rw [norm_mul, show I * (m : ℂ) * ((ψ + β : ℝ) : ℂ) =
            (((m : ℝ) * (ψ + β) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one]
      have hnorm2 : Summable fun l : ℤ ↦
          ‖besselJ (l : ℂ) (z : ℂ) * exp (I * (l : ℂ) * ((-(ψ - β) : ℝ) : ℂ))‖ :=
        hsn.congr fun l ↦ by
          rw [norm_mul, show I * (l : ℂ) * ((-(ψ - β) : ℝ) : ℂ) =
            (((l : ℝ) * -(ψ - β) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one]
      have hprod := (h1.mul h2 (summable_mul_of_summable_norm hnorm1 hnorm2)).mul_right
        (exp (-I * (p : ℂ) * (ψ : ℂ)))
      have htrig : Real.sin (ψ + β) + Real.sin (-(ψ - β)) = 2 * Real.sin β * Real.cos ψ := by
        rw [Real.sin_neg, Real.sin_add, Real.sin_sub]; ring
      have hrhs_ψ : exp (I * (z : ℂ) * (Real.sin (ψ + β) : ℂ)) *
            exp (I * (z : ℂ) * (Real.sin (-(ψ - β)) : ℂ)) *
            exp (-I * (p : ℂ) * (ψ : ℂ)) =
          exp (-I * (p : ℂ) * (ψ : ℂ)) *
            exp (I * ((2 * z * Real.sin β : ℝ) : ℂ) * (Real.cos ψ : ℂ)) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        congr 1
        have htc : (Real.sin (ψ + β) : ℂ) + (Real.sin (-(ψ - β)) : ℂ) =
            2 * (Real.sin β : ℂ) * (Real.cos ψ : ℂ) := by exact_mod_cast htrig
        rw [ofReal_mul, ofReal_mul, ofReal_ofNat]
        linear_combination I * (z : ℂ) * htc
      rw [hrhs_ψ] at hprod
      refine hprod.congr_fun fun ⟨k, l⟩ ↦ ?_
      have hexp : exp (I * (k : ℂ) * ((ψ + β : ℝ) : ℂ)) *
            exp (I * (l : ℂ) * ((-(ψ - β) : ℝ) : ℂ)) *
            exp (-I * (p : ℂ) * (ψ : ℂ)) =
          exp (I * ((k + l : ℤ) : ℂ) * (β : ℂ)) *
            exp (((k - l - (p : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I) := by
        rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
      calc (besselJ (k : ℂ) (z : ℂ) * besselJ (l : ℂ) (z : ℂ) *
              exp (I * ((k + l : ℤ) : ℂ) * (β : ℂ))) *
            exp (((k - l - (p : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I)
          = (besselJ (k : ℂ) (z : ℂ) * besselJ (l : ℂ) (z : ℂ)) *
              (exp (I * ((k + l : ℤ) : ℂ) * (β : ℂ)) *
                exp (((k - l - (p : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I)) := by ring
        _ = (besselJ (k : ℂ) (z : ℂ) * exp (I * (k : ℂ) * ((ψ + β : ℝ) : ℂ))) *
              (besselJ (l : ℂ) (z : ℂ) * exp (I * (l : ℂ) * ((-(ψ - β) : ℝ) : ℂ))) *
              exp (-I * (p : ℂ) * (ψ : ℂ)) := by rw [← hexp]; ring
  rw [← hint_bessel] at hdom
  let g : ℤ → ℤ × ℤ := fun k ↦ (k, k - (p : ℤ))
  have hinj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).1
  have hz_off : ∀ q : ℤ × ℤ, q ∉ range g →
      (∫ ψ in (-Real.pi)..Real.pi,
        (besselJ (q.1 : ℂ) (z : ℂ) * besselJ (q.2 : ℂ) (z : ℂ) *
          exp (I * ((q.1 + q.2 : ℤ) : ℂ) * (β : ℂ))) *
          exp (((q.1 - q.2 - (p : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I)) = 0 := by
    rintro ⟨k, l⟩ hkl
    have hne : k - l - (p : ℤ) ≠ 0 := fun h ↦
      hkl ⟨k, Prod.ext rfl (show k - (p : ℤ) = l by omega)⟩
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
  rw [← hinj.hasSum_iff hz_off] at hdom
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  convert hdom.mul_left (2 * (Real.pi : ℂ))⁻¹ using 1
  · ext k
    dsimp [Function.comp_def, g]
    have h0 : k - (k - (p : ℤ)) - (p : ℤ) = 0 := by omega
    have hsum_k : k + (k - (p : ℤ)) = 2 * k - (p : ℤ) := by omega
    rw [h0, hsum_k, intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ← Real.ofReal_besselJ_intCast,
      ← Real.ofReal_besselJ_intCast]
    push_cast; field_simp [hpi]
  · rw [inv_mul_cancel_left₀ hpi]

/-- **Neumann's Bessel-product integral representation**: for all `p : ℕ`, `m : ℤ`, and `z : ℝ`,
`J_m(z) J_{m - p}(z) = (i^p / (2 π)) ∫_{-π}^π J_p(2 z sin β) exp (-i (2 m - p) β) dβ`. -/
theorem besselJ_mul_besselJ_sub_eq_integral (p : ℕ) (m : ℤ) (z : ℝ) :
    ((Real.besselJ (m : ℝ) z * Real.besselJ ((m - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ) =
      I ^ p / (2 * Real.pi) *
        ∫ β in (-Real.pi)..Real.pi,
          (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) *
            exp (-I * ((2 * m - (p : ℤ) : ℤ) : ℂ) * (β : ℂ)) := by
  have hdom : HasSum (fun k : ℤ ↦ ∫ β in (-Real.pi)..Real.pi,
        ((Real.besselJ (k : ℝ) z * Real.besselJ ((k - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ) *
          exp (((2 * (k - m) : ℤ) : ℂ) * (β : ℂ) * I))
      (∫ β in (-Real.pi)..Real.pi,
        I ^ p * ((Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) *
          exp (-I * ((2 * m - (p : ℤ) : ℤ) : ℂ) * (β : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ Real.besselJUpperBound |z| k)
      (fun k ↦ by fun_prop) (fun k ↦ ae_of_all _ fun β _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ Real.summable_besselJUpperBound |z|)
      intervalIntegrable_const (ae_of_all _ fun β _ ↦ ?_)
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul,
        show ((2 * (k - m) : ℤ) : ℂ) * (β : ℂ) * I =
          ((((2 * (k - m) : ℤ) : ℝ) * β : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_besselJ_int_le_one (k - (p : ℤ)) z)).trans
        (Real.abs_besselJ_int_le_besselJUpperBound le_rfl k)
    · convert (hasSum_besselJ_mul_besselJ_sub_fourier p z β).mul_right
        (exp (-I * ((2 * m - (p : ℤ) : ℤ) : ℂ) * (β : ℂ))) using 1
      · ext k; symm; rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
      · ring
  have heval (k : ℤ) : (∫ β in (-Real.pi)..Real.pi,
      ((Real.besselJ (k : ℝ) z * Real.besselJ ((k - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ) *
        exp (((2 * (k - m) : ℤ) : ℂ) * (β : ℂ) * I)) =
      if k = m then
        2 * (Real.pi : ℂ) *
          ((Real.besselJ (m : ℝ) z * Real.besselJ ((m - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ)
      else 0 := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
    by_cases hkm : k = m
    · subst hkm; simp [mul_comm]
    · have hne : 2 * (k - m) ≠ 0 := by omega
      simp [hkm, hne]
  simp_rw [heval] at hdom
  have hsingle := (hasSum_ite_eq m
    (2 * (Real.pi : ℂ) *
      ((Real.besselJ (m : ℝ) z * Real.besselJ ((m - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ))).unique hdom
  rw [intervalIntegral.integral_const_mul] at hsingle
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc ((Real.besselJ (m : ℝ) z * Real.besselJ ((m - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ)
      = (2 * (Real.pi : ℂ))⁻¹ *
          (2 * (Real.pi : ℂ) *
            ((Real.besselJ (m : ℝ) z * Real.besselJ ((m - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ)) := by
        rw [inv_mul_cancel_left₀ hpi]
    _ = I ^ p / (2 * Real.pi) *
          ∫ β in (-Real.pi)..Real.pi,
            (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) *
              exp (-I * ((2 * m - (p : ℤ) : ℤ) : ℂ) * (β : ℂ)) := by
        rw [hsingle]; ring

end Complex

namespace Real

/-- Shifted Neumann cancellation identity `∑_{m ∈ ℤ} J_{m - 1}(x) J_{m + 1}(x) = 0` for `x : ℝ`. -/
theorem hasSum_besselJ_sub_one_mul_add_one (x : ℝ) :
    HasSum (fun m : ℤ ↦ besselJ ((m - 1 : ℤ) : ℝ) x * besselJ ((m + 1 : ℤ) : ℝ) x) 0 := by
  have hc := Complex.hasSum_re
    ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (Complex.hasSum_besselJ_mul_besselJ_sub_fourier 2 x 0))
  simp only [sin_zero, mul_zero, Nat.cast_ofNat, besselJ_zero,
    show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte, Complex.ofReal_zero, Complex.zero_re] at hc
  refine hc.congr_fun fun m ↦ ?_
  dsimp [Function.comp_def]
  have hsub : m + 1 - 2 = m - 1 := by omega
  rw [hsub, Complex.exp_zero, mul_one, Complex.ofReal_re, mul_comm]

/-- **Neumann–Lommel full-integer series identity**: for every `x : ℝ`,
`∑_{m ∈ ℤ} (J_m(x)^2 - J_{m - 1}(x) J_{m + 1}(x)) = 1`. -/
theorem hasSum_besselJ_sq_sub_mul (x : ℝ) :
    HasSum (fun m : ℤ ↦ (besselJ (m : ℝ) x) ^ 2 -
      besselJ ((m - 1 : ℤ) : ℝ) x * besselJ ((m + 1 : ℤ) : ℝ) x) 1 := by
  simpa using (hasSum_besselJ_sq x).sub (hasSum_besselJ_sub_one_mul_add_one x)

/-- **Neumann–Lommel nonnegative-integer series identity**: for every `x : ℝ`,
`∑_{k ∈ ℕ} (J_k(x)^2 - J_{k - 1}(x) J_{k + 1}(x)) = (1 + J_0(x)^2 + J_1(x)^2) / 2`. -/
theorem hasSum_nat_besselJ_sq_sub_mul (x : ℝ) :
    HasSum (fun k : ℕ ↦ (besselJ (k : ℝ) x) ^ 2 -
      besselJ (((k : ℤ) - 1 : ℤ) : ℝ) x * besselJ (((k : ℤ) + 1 : ℤ) : ℝ) x)
      ((1 + (besselJ 0 x) ^ 2 + (besselJ 1 x) ^ 2) / 2) := by
  let f : ℤ → ℝ := fun m ↦
    (besselJ (m : ℝ) x) ^ 2 - besselJ ((m - 1 : ℤ) : ℝ) x * besselJ ((m + 1 : ℤ) : ℝ) x
  have hf_even (k : ℕ) : f (-(k : ℤ)) = f (k : ℤ) := by
    dsimp only [f]
    have hsq : (besselJ ((-(k : ℤ) : ℤ) : ℝ) x) ^ 2 = (besselJ (k : ℝ) x) ^ 2 := by
      rw [besselJ_neg_int, mul_pow, zpow_natCast, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq,
        one_pow, one_mul, Int.cast_natCast]
    have hprod : besselJ ((-(k : ℤ) - 1 : ℤ) : ℝ) x * besselJ ((-(k : ℤ) + 1 : ℤ) : ℝ) x =
        besselJ (((k : ℤ) - 1 : ℤ) : ℝ) x * besselJ (((k : ℤ) + 1 : ℤ) : ℝ) x := by
      rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by omega,
        show -(k : ℤ) + 1 = -((k : ℤ) - 1) by omega,
        besselJ_neg_int ((k : ℤ) + 1) x, besselJ_neg_int ((k : ℤ) - 1) x]
      have hsign : (-1 : ℝ) ^ ((k : ℤ) + 1) * (-1 : ℝ) ^ ((k : ℤ) - 1) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
          show ((k : ℤ) + 1) + ((k : ℤ) - 1) = 2 * (k : ℤ) by omega,
          zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      linear_combination besselJ (((k : ℤ) - 1 : ℤ) : ℝ) x *
        besselJ (((k : ℤ) + 1 : ℤ) : ℝ) x * hsign
    rw [hsq, Int.cast_natCast, hprod]
  have hf_sum : HasSum f 1 := hasSum_besselJ_sq_sub_mul x
  have hf_nat : Summable fun k : ℕ ↦ f (k : ℤ) :=
    (summable_int_iff_summable_nat_and_neg.mp hf_sum.summable).1
  have h1 : HasSum (fun k : ℕ ↦ f (k : ℤ)) (∑' k : ℕ, f (k : ℤ)) := hf_nat.hasSum
  have h2 : HasSum (fun k : ℕ ↦ f (-(k : ℤ))) (∑' k : ℕ, f (k : ℤ)) := h1.congr_fun hf_even
  have heq := (h1.of_nat_of_neg h2).unique hf_sum
  have hf0 : f 0 = (besselJ 0 x) ^ 2 + (besselJ 1 x) ^ 2 := by
    dsimp only [f]
    rw [Int.cast_zero, show (0 - 1 : ℤ) = -(1 : ℤ) by omega, show (0 + 1 : ℤ) = 1 by omega,
      besselJ_neg_int 1 x]
    simp only [zpow_one, Int.cast_one]; ring
  have hval : ∑' k : ℕ, f (k : ℤ) = (1 + (besselJ 0 x) ^ 2 + (besselJ 1 x) ^ 2) / 2 := by linarith
  rwa [← hval]

end Real

namespace Complex

private lemma coeff_eq_zero_of_hasSum_pow_zero {d : ℕ → ℂ} (hsum : Summable fun k ↦ ‖d k‖)
    (hzero : ∀ t : ℝ, 0 < t → HasSum (fun k : ℕ ↦ d k * (t : ℂ) ^ k) 0) (n : ℕ) :
    d n = 0 := by
  refine Nat.strong_induction_on n fun m ih ↦ ?_
  by_contra hdm
  have hdm_pos : 0 < ‖d m‖ := norm_pos_iff.mpr hdm
  have htail_sum : Summable fun j : ℕ ↦ ‖d (j + (m + 1))‖ :=
    (summable_nat_add_iff (m + 1)).mpr hsum
  set B : ℝ := ∑' j : ℕ, ‖d (j + (m + 1))‖
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  let t : ℝ := min 1 (‖d m‖ / (2 * (B + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_bound : t ≤ ‖d m‖ / (2 * (B + 1)) := min_le_right _ _
  have hshift := (hasSum_nat_add_iff' (m + 1)).mpr (hzero t ht_pos)
  have hrange : ∑ k ∈ Finset.range (m + 1), d k * (t : ℂ) ^ k = d m * (t : ℂ) ^ m := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add]
  rw [hrange, zero_sub] at hshift
  have htsum_eq := hshift.tsum_eq
  have hfactor : (∑' j : ℕ, d (j + (m + 1)) * (t : ℂ) ^ (j + (m + 1))) =
      (t : ℂ) ^ m * ((t : ℂ) * ∑' j : ℕ, d (j + (m + 1)) * (t : ℂ) ^ j) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_add, pow_succ]; ring
  rw [hfactor] at htsum_eq
  have ht_ne : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m (ofReal_ne_zero.mpr ht_pos.ne')
  have hdm_eq : -d m = (t : ℂ) * ∑' j : ℕ, d (j + (m + 1)) * (t : ℂ) ^ j :=
    mul_left_cancel₀ ht_ne (by linear_combination -htsum_eq)
  have hsub_t : Summable fun j : ℕ ↦ ‖d (j + (m + 1)) * (t : ℂ) ^ j‖ :=
    htail_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht_pos.le ht_le_one)
  have hnorm_le : ‖d m‖ ≤ t * B := by
    have h1 := congrArg (‖·‖) hdm_eq
    rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg ht_pos.le] at h1
    rw [h1]
    gcongr
    exact (norm_tsum_le_tsum_norm hsub_t).trans
      (Summable.tsum_le_tsum (fun j ↦ by
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht_pos.le]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht_pos.le ht_le_one))
        hsub_t htail_sum)
  have hlt : t * B < ‖d m‖ := calc
    t * B ≤ (‖d m‖ / (2 * (B + 1))) * B := by gcongr
    _ < (‖d m‖ / (2 * (B + 1))) * (2 * (B + 1)) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ‖d m‖ := div_mul_cancel₀ _ (by positivity)
  linarith

private lemma exists_poly_sin_sq_near {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], ∀ β ∈ Icc (0 : ℝ) (Real.pi / 2), |P.eval (Real.sin β ^ 2) - f β| < ε := by
  let K := Icc (0 : ℝ) (Real.pi / 2)
  let s0 : C(K, ℝ) := ⟨fun x ↦ Real.sin x.val ^ 2, by fun_prop⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ {s0}
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨s0, ⟨s0, Algebra.self_mem_adjoin_singleton ℝ s0, rfl⟩, fun heq ↦ hxy ?_⟩
    ext
    have hsin_x : 0 ≤ Real.sin x.val :=
      Real.sin_nonneg_of_nonneg_of_le_pi x.property.1 (by linarith [x.property.2, Real.pi_pos])
    have hsin_y : 0 ≤ Real.sin y.val :=
      Real.sin_nonneg_of_nonneg_of_le_pi y.property.1 (by linarith [y.property.2, Real.pi_pos])
    have hs : Real.sin x.val = Real.sin y.val := by
      have hsq : Real.sin x.val ^ 2 = Real.sin y.val ^ 2 := heq
      nlinarith
    exact Real.injOn_sin ⟨by linarith [x.property.1, Real.pi_pos], x.property.2⟩
      ⟨by linarith [y.property.1, Real.pi_pos], y.property.2⟩ hs
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (fun x : K ↦ f x.val) (hf.comp continuous_subtypeVal) ε hε
  have hmem : g.val ∈ (Polynomial.aeval (R := ℝ) s0).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact g.property
  obtain ⟨P, hP⟩ := hmem
  refine ⟨P, fun β hβ ↦ ?_⟩
  have hval : (g : K → ℝ) ⟨β, hβ⟩ = P.eval (Real.sin β ^ 2) := by
    rw [← hP]; simp [Polynomial.aeval_continuousMap_apply, s0]
  simpa [Real.norm_eq_abs, hval] using hg ⟨β, hβ⟩

private lemma eq_zero_on_Icc_of_sin_moments_zero (p : ℕ) {Ψ : ℝ → ℂ} (hΨ : Continuous Ψ)
    (hmom : ∀ n : ℕ, ∫ β in (0 : ℝ)..(Real.pi / 2),
      (Real.sin β : ℂ) ^ p * ((Real.sin β : ℂ) ^ 2) ^ n * Ψ β = 0) :
    ∀ β ∈ Icc (0 : ℝ) (Real.pi / 2), Ψ β = 0 := by
  have hpoly (P : ℝ[X]) : ∫ β in (0 : ℝ)..(Real.pi / 2),
      (Real.sin β : ℂ) ^ p * ((P.eval (Real.sin β ^ 2) : ℝ) : ℂ) * Ψ β = 0 := by
    have hexp (β : ℝ) : (Real.sin β : ℂ) ^ p * ((P.eval (Real.sin β ^ 2) : ℝ) : ℂ) * Ψ β =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          (P.coeff n : ℂ) * ((Real.sin β : ℂ) ^ p * ((Real.sin β : ℂ) ^ 2) ^ n * Ψ β) := by
      rw [Polynomial.eval_eq_sum_range, ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      push_cast; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      (by fun_prop : Continuous fun β : ℝ ↦
        (P.coeff n : ℂ) *
          ((Real.sin β : ℂ) ^ p * ((Real.sin β : ℂ) ^ 2) ^ n * Ψ β)).intervalIntegrable _ _]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hmom n, mul_zero]
  have hK : IsCompact (Icc (0 : ℝ) (Real.pi / 2)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΨ.continuousOn
  set C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by positivity
  have hΨ_le (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) (Real.pi / 2)) : ‖Ψ β‖ ≤ C :=
    (hM β hβ).trans (by linarith [le_max_left M 0])
  have hint_norm_zero :
      ∫ β in (0 : ℝ)..(Real.pi / 2), (Real.sin β : ℂ) ^ p * star (Ψ β) * Ψ β = 0 := by
    by_contra hne
    set δ : ℝ := ‖∫ β in (0 : ℝ)..(Real.pi / 2), (Real.sin β : ℂ) ^ p * star (Ψ β) * Ψ β‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr hne
    let ε : ℝ := δ / (4 * Real.pi * C)
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    obtain ⟨P₁, hP₁⟩ := exists_poly_sin_sq_near
      (continuous_re.comp (continuous_star.comp hΨ)) hε_pos
    obtain ⟨P₂, hP₂⟩ := exists_poly_sin_sq_near
      (continuous_im.comp (continuous_star.comp hΨ)) hε_pos
    let Q : ℝ → ℂ := fun β ↦
      ((P₁.eval (Real.sin β ^ 2) : ℝ) : ℂ) + I * ((P₂.eval (Real.sin β ^ 2) : ℝ) : ℂ)
    have hQ_cont : Continuous Q := by
      dsimp only [Q]
      exact (continuous_ofReal.comp (P₁.continuous.comp (Real.continuous_sin.pow 2))).add
        (continuous_const.mul
          (continuous_ofReal.comp (P₂.continuous.comp (Real.continuous_sin.pow 2))))
    have hQ_int : ∫ β in (0 : ℝ)..(Real.pi / 2), (Real.sin β : ℂ) ^ p * Q β * Ψ β = 0 := by
      have hsplit : (fun β : ℝ ↦ (Real.sin β : ℂ) ^ p * Q β * Ψ β) = fun β ↦
          ((Real.sin β : ℂ) ^ p * ((P₁.eval (Real.sin β ^ 2) : ℝ) : ℂ) * Ψ β) +
            I * ((Real.sin β : ℂ) ^ p * ((P₂.eval (Real.sin β ^ 2) : ℝ) : ℂ) * Ψ β) := by
        ext β; dsimp [Q]; ring
      have hc1 : Continuous fun β : ℝ ↦
          (Real.sin β : ℂ) ^ p * ((P₁.eval (Real.sin β ^ 2) : ℝ) : ℂ) * Ψ β :=
        ((continuous_ofReal.comp Real.continuous_sin).pow p).mul
          (continuous_ofReal.comp (P₁.continuous.comp (Real.continuous_sin.pow 2))) |>.mul hΨ
      have hc2 : Continuous fun β : ℝ ↦
          I * ((Real.sin β : ℂ) ^ p * ((P₂.eval (Real.sin β ^ 2) : ℝ) : ℂ) * Ψ β) :=
        continuous_const.mul
          (((continuous_ofReal.comp Real.continuous_sin).pow p).mul
            (continuous_ofReal.comp (P₂.continuous.comp (Real.continuous_sin.pow 2))) |>.mul hΨ)
      simp_rw [hsplit]
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hpoly P₁, hpoly P₂, mul_zero, add_zero]
    have hdiff : (∫ β in (0 : ℝ)..(Real.pi / 2), (Real.sin β : ℂ) ^ p * star (Ψ β) * Ψ β) =
        ∫ β in (0 : ℝ)..(Real.pi / 2), (Real.sin β : ℂ) ^ p * (star (Ψ β) - Q β) * Ψ β := by
      have hint1 : IntervalIntegrable
          (fun β : ℝ ↦ (Real.sin β : ℂ) ^ p * star (Ψ β) * Ψ β) volume 0 (Real.pi / 2) :=
        ((by fun_prop : Continuous fun β : ℝ ↦
          (Real.sin β : ℂ) ^ p * star (Ψ β) * Ψ β)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable
          (fun β : ℝ ↦ (Real.sin β : ℂ) ^ p * Q β * Ψ β) volume 0 (Real.pi / 2) :=
        ((((continuous_ofReal.comp Real.continuous_sin).pow p).fun_mul hQ_cont).fun_mul
          hΨ).intervalIntegrable _ _
      rw [← sub_zero (∫ β in (0 : ℝ)..(Real.pi / 2), _), ← hQ_int,
        ← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun β _ ↦ by ring
    have hbound : δ ≤ (2 * ε * C) * |Real.pi / 2 - 0| := by
      dsimp only [δ]; rw [hdiff]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ ↦ ?_
      rw [uIoc_of_le (by positivity)] at hβ
      have hβ' : β ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hβ.1.le, hβ.2⟩
      have hsin_le : ‖(Real.sin β : ℂ) ^ p‖ ≤ 1 := by
        rw [norm_pow, norm_real, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one β)
      have hQ_near : ‖star (Ψ β) - Q β‖ ≤ 2 * ε := by
        have hdecomp : star (Ψ β) - Q β =
            (((star (Ψ β)).re - P₁.eval (Real.sin β ^ 2) : ℝ) : ℂ) +
              I * (((star (Ψ β)).im - P₂.eval (Real.sin β ^ 2) : ℝ) : ℂ) := by
          dsimp [Q]; apply Complex.ext <;> simp
        rw [hdecomp]
        calc ‖(((star (Ψ β)).re - P₁.eval (Real.sin β ^ 2) : ℝ) : ℂ) +
                I * (((star (Ψ β)).im - P₂.eval (Real.sin β ^ 2) : ℝ) : ℂ)‖
            ≤ ‖(((star (Ψ β)).re - P₁.eval (Real.sin β ^ 2) : ℝ) : ℂ)‖ +
                ‖I * (((star (Ψ β)).im - P₂.eval (Real.sin β ^ 2) : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |P₁.eval (Real.sin β ^ 2) - (star (Ψ β)).re| +
                |P₂.eval (Real.sin β ^ 2) - (star (Ψ β)).im| := by
              rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_sub_comm, abs_sub_comm (star (Ψ β)).im]
          _ ≤ ε + ε := add_le_add (hP₁ β hβ').le (hP₂ β hβ').le
          _ = 2 * ε := by ring
      rw [norm_mul, norm_mul]
      calc ‖(Real.sin β : ℂ) ^ p‖ * ‖star (Ψ β) - Q β‖ * ‖Ψ β‖
          ≤ 1 * (2 * ε) * C := by gcongr; exact hΨ_le β hβ'
        _ = 2 * ε * C := by ring
    rw [sub_zero, abs_of_pos (by positivity)] at hbound
    have hcalc : (2 * ε * C) * (Real.pi / 2) = δ / 4 := by
      dsimp only [ε]; field_simp [Real.pi_ne_zero, hC_pos.ne']
    linarith
  have hreal_int : ∫ β in (0 : ℝ)..(Real.pi / 2), Real.sin β ^ p * ‖Ψ β‖ ^ 2 = 0 := by
    have hre := congrArg re hint_norm_zero
    rw [zero_re, ← RCLike.re_to_complex,
      ← intervalIntegral.intervalIntegral_re
        (((by fun_prop : Continuous fun β : ℝ ↦
          (Real.sin β : ℂ) ^ p * star (Ψ β) * Ψ β)).intervalIntegrable _ _)] at hre
    refine (intervalIntegral.integral_congr fun β _ ↦ ?_).trans hre
    have heq : (Real.sin β : ℂ) ^ p * star (Ψ β) * Ψ β =
        ((Real.sin β ^ p * ‖Ψ β‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, star_def, conj_mul']; push_cast; rfl
    rw [RCLike.re_to_complex, heq, ofReal_re]
  have hzero_Ioo : ∀ β ∈ Ioo (0 : ℝ) (Real.pi / 2), Ψ β = 0 := fun β₀ hβ₀ ↦ by
    by_contra hne0
    have hint_pos : 0 < ∫ β in (0 : ℝ)..(Real.pi / 2), Real.sin β ^ p * ‖Ψ β‖ ^ 2 := by
      refine intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun β hβ ↦ ?_)
        ⟨β₀, Ioo_subset_Icc_self hβ₀, ?_⟩
      · have hs : 0 ≤ Real.sin β :=
          Real.sin_nonneg_of_nonneg_of_le_pi hβ.1.le (by linarith [hβ.2, Real.pi_pos])
        positivity
      · have hs : 0 < Real.sin β₀ :=
          Real.sin_pos_of_pos_of_lt_pi hβ₀.1 (by linarith [hβ₀.2, Real.pi_pos])
        have hn : 0 < ‖Ψ β₀‖ := norm_pos_iff.mpr hne0
        positivity
    linarith
  have hclos : closure (Ioo (0 : ℝ) (Real.pi / 2)) ⊆ {β : ℝ | Ψ β = 0} :=
    (isClosed_eq hΨ continuous_const).closure_subset_iff.mpr hzero_Ioo
  rwa [closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 2)] at hclos

private lemma linearIndependent_besselJ_mul_besselJ_sub_natCast_Ioo {α a b : ℝ} (hα : α ≠ 0)
    (hab : a < b) (p : ℕ) :
    LinearIndependent ℂ (fun (m : {m : ℤ // ((p : ℤ) : ℝ) / 2 ≤ (m : ℝ)}) (r : Set.Ioo a b) ↦
      (Real.besselJ (m.val : ℝ) (α * r.val) *
        Real.besselJ ((m.val - (p : ℤ) : ℤ) : ℝ) (α * r.val) : ℂ)) := by
  rw [linearIndependent_iff']
  intro s c hc m₀ hm₀
  let g : ℝ → ℂ := fun z ↦ ∑ m ∈ s,
    c m * ((Real.besselJ (m.val : ℝ) z * Real.besselJ ((m.val - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ)
  have hg_an : AnalyticOnNhd ℝ (fun r : ℝ ↦ g (α * r)) univ := by
    intro r _
    have hsum_an : ∀ u : Finset {m : ℤ // ((p : ℤ) : ℝ) / 2 ≤ (m : ℝ)},
        AnalyticAt ℝ (fun t : ℝ ↦ ∑ m ∈ u,
          c m * ((Real.besselJ (m.val : ℝ) (α * t) *
            Real.besselJ ((m.val - (p : ℤ) : ℤ) : ℝ) (α * t) : ℝ) : ℂ)) r := fun u ↦ by
      induction u using Finset.cons_induction with
      | empty => simpa using analyticAt_const
      | cons m u hmu ih =>
        let L : ℝ →L[ℝ] ℂ := α • ofRealCLM
        have h1 : AnalyticAt ℝ (fun t : ℝ ↦ besselJ (m.val : ℂ) (L t)) r :=
          ((analyticAt_besselJ_int m.val (L r)).restrictScalars).comp (L.analyticAt r)
        have h2 : AnalyticAt ℝ (fun t : ℝ ↦ besselJ ((m.val - (p : ℤ) : ℤ) : ℂ) (L t)) r :=
          ((analyticAt_besselJ_int (m.val - (p : ℤ)) (L r)).restrictScalars).comp (L.analyticAt r)
        have hm_an : AnalyticAt ℝ (fun t : ℝ ↦ c m *
            ((Real.besselJ (m.val : ℝ) (α * t) *
              Real.besselJ ((m.val - (p : ℤ) : ℤ) : ℝ) (α * t) : ℝ) : ℂ)) r := by
          refine ((analyticAt_const (v := c m)).fun_mul (h1.fun_mul h2)).congr
            (Filter.Eventually.of_forall fun t ↦ ?_)
          simp only [L, smul_apply, ofRealCLM_apply, real_smul, ← ofReal_mul,
            ← Real.ofReal_besselJ_intCast]
        simpa only [Finset.sum_cons] using hm_an.fun_add ih
    exact hsum_an s
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hev0 : (fun r : ℝ ↦ g (α * r)) =ᶠ[𝓝 r₀] 0 := by
    filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
    simpa [g, smul_eq_mul] using congrFun hc ⟨r, hr⟩
  have hg_all (z : ℝ) : g z = 0 := by
    have hall := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial hev0
    have hz := hall (mem_univ (α⁻¹ * z))
    dsimp at hz
    rwa [mul_inv_cancel_left₀ hα] at hz
  let Φ : ℝ → ℂ := fun β ↦ ∑ m ∈ s, c m * exp (-I * ((2 * m.val - (p : ℤ) : ℤ) : ℂ) * (β : ℂ))
  let Ψ : ℝ → ℂ := fun β ↦ Φ β + (-1 : ℂ) ^ p * Φ (-β)
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  have hΨ_cont : Continuous Ψ := by dsimp only [Ψ]; fun_prop
  have hint_Φ (z : ℝ) :
      ∫ β in (-Real.pi)..Real.pi, (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ β = 0 := by
    have hz := hg_all z
    dsimp only [g] at hz
    have hfactor : ∑ m ∈ s, c m *
        ((Real.besselJ (m.val : ℝ) z * Real.besselJ ((m.val - (p : ℤ) : ℤ) : ℝ) z : ℝ) : ℂ) =
        (I ^ p / (2 * (Real.pi : ℂ))) * ∑ m ∈ s, c m *
          ∫ β in (-Real.pi)..Real.pi,
            (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) *
              exp (-I * ((2 * m.val - (p : ℤ) : ℤ) : ℂ) * (β : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [besselJ_mul_besselJ_sub_eq_integral p m.val z]; ring
    rw [hfactor] at hz
    have hpref : I ^ p / (2 * (Real.pi : ℂ)) ≠ 0 :=
      div_ne_zero (pow_ne_zero p I_ne_zero)
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hsum_zero := (mul_eq_zero.mp hz).resolve_left hpref
    rw [← hsum_zero]
    dsimp only [Φ]
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      ((by fun_prop : Continuous fun β : ℝ ↦
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) *
          (c m * exp (-I * ((2 * m.val - (p : ℤ) : ℤ) : ℂ) * (β : ℂ)))).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun β _ ↦ by ring
  have hΨ_pi_sub (β : ℝ) : Ψ (Real.pi - β) = Ψ β := by
    dsimp only [Ψ, Φ]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    set k : ℤ := 2 * m.val - (p : ℤ)
    have hexp_pi : exp (I * (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ p := by
      have hk : k = 2 * (m.val - (p : ℤ)) + (p : ℤ) := by dsimp [k]; omega
      rw [show I * (k : ℂ) * (Real.pi : ℂ) = (k : ℂ) * ((Real.pi : ℂ) * I) by ring,
        exp_intCast_mul, exp_pi_mul_I, hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_natCast]
    have hexp_neg_pi : exp (-I * (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ p := by
      rw [show -I * (k : ℂ) * (Real.pi : ℂ) = -(I * (k : ℂ) * (Real.pi : ℂ)) by ring,
        exp_neg, hexp_pi, ← inv_pow, inv_neg, inv_one]
    have h1 : exp (-I * (k : ℂ) * ((Real.pi - β : ℝ) : ℂ)) =
        (-1 : ℂ) ^ p * exp (-I * (k : ℂ) * ((-β : ℝ) : ℂ)) := by
      rw [show -I * (k : ℂ) * ((Real.pi - β : ℝ) : ℂ) =
        (-I * (k : ℂ) * (Real.pi : ℂ)) + (-I * (k : ℂ) * ((-β : ℝ) : ℂ)) by push_cast; ring,
        exp_add, hexp_neg_pi]
    have h2 : (-1 : ℂ) ^ p * exp (-I * (k : ℂ) * ((-(Real.pi - β) : ℝ) : ℂ)) =
        exp (-I * (k : ℂ) * (β : ℂ)) := by
      rw [show -I * (k : ℂ) * ((-(Real.pi - β) : ℝ) : ℂ) =
        (I * (k : ℂ) * (Real.pi : ℂ)) + (-I * (k : ℂ) * (β : ℂ)) by push_cast; ring,
        exp_add, hexp_pi, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    linear_combination c m * h1 + c m * h2
  have hΨ_neg (β : ℝ) : Ψ (-β) = (-1 : ℂ) ^ p * Ψ β := by
    dsimp only [Ψ]
    rw [neg_neg, mul_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      add_comm]
  have hint_Ψ_half (z : ℝ) :
      ∫ β in (0 : ℝ)..(Real.pi / 2),
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β = 0 := by
    have hsplit_pi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := -Real.pi) (b := 0) (c := Real.pi)
      ((by fun_prop : Continuous fun β : ℝ ↦
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ β).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun β : ℝ ↦
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ β).intervalIntegrable _ _)
    rw [hint_Φ z] at hsplit_pi
    have hneg_part : (∫ β in (-Real.pi)..0,
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ β) =
        ∫ β in (0 : ℝ)..Real.pi,
          (-1 : ℂ) ^ p * (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ (-β) := by
      have hc_neg := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (fun β : ℝ ↦ (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ β)).symm
      rw [neg_zero] at hc_neg; rw [hc_neg]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      rw [Real.sin_neg, show 2 * z * -Real.sin β = -(2 * z * Real.sin β) by ring,
        Real.besselJ_natCast_neg]
      push_cast; ring
    have hint_Ψ_pi : ∫ β in (0 : ℝ)..Real.pi,
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β = 0 := by
      rw [hneg_part, ← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun β : ℝ ↦ (-1 : ℂ) ^ p *
          (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ (-β)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun β : ℝ ↦
          (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Φ β).intervalIntegrable _ _)]
        at hsplit_pi
      refine (intervalIntegral.integral_congr fun β _ ↦ ?_).trans hsplit_pi
      dsimp only [Ψ]; ring
    have hsplit_half := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := Real.pi / 2) (c := Real.pi)
      ((by fun_prop : Continuous fun β : ℝ ↦
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun β : ℝ ↦
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β).intervalIntegrable _ _)
    rw [hint_Ψ_pi] at hsplit_half
    have hright_half : (∫ β in (Real.pi / 2)..Real.pi,
        (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β) =
        ∫ β in (0 : ℝ)..(Real.pi / 2),
          (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun β : ℝ ↦ (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β) Real.pi
        (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
      rw [← hsub]
      exact intervalIntegral.integral_congr fun β _ ↦ by rw [Real.sin_pi_sub, hΨ_pi_sub]
    rw [hright_half, ← two_smul ℂ] at hsplit_half
    exact (smul_eq_zero.mp hsplit_half).resolve_left two_ne_zero
  have hKΨ : IsCompact (Icc (0 : ℝ) (Real.pi / 2)) := isCompact_Icc
  obtain ⟨MΨ, hMΨ⟩ := hKΨ.exists_bound_of_continuousOn hΨ_cont.continuousOn
  set CΨ : ℝ := max MΨ 0
  have hCΨ_nn : 0 ≤ CΨ := le_max_right _ _
  have hΨ_bound (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) (Real.pi / 2)) : ‖Ψ β‖ ≤ CΨ :=
    (hMΨ β hβ).trans (le_max_left _ _)
  let d : ℕ → ℂ := fun k ↦
    ((-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k + p).factorial : ℂ))) *
      ∫ β in (0 : ℝ)..(Real.pi / 2),
        (Real.sin β : ℂ) ^ p * ((Real.sin β : ℂ) ^ 2) ^ k * Ψ β
  have hd_sum : Summable fun k : ℕ ↦ ‖d k‖ := by
    refine ((Real.summable_pow_div_factorial 1).mul_left (CΨ * (Real.pi / 2))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [d]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_natCast,
      norm_natCast]
    have hint_le : ‖∫ β in (0 : ℝ)..(Real.pi / 2),
        (Real.sin β : ℂ) ^ p * ((Real.sin β : ℂ) ^ 2) ^ k * Ψ β‖ ≤ CΨ * |Real.pi / 2 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ ↦ ?_
      rw [uIoc_of_le (by positivity)] at hβ
      have hβ' : β ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hβ.1.le, hβ.2⟩
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_real, Real.norm_eq_abs]
      have hs1 : |Real.sin β| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one β)
      have hs2 : (|Real.sin β| ^ 2) ^ k ≤ 1 := by
        rw [← pow_mul]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one β)
      calc |Real.sin β| ^ p * (|Real.sin β| ^ 2) ^ k * ‖Ψ β‖
          ≤ 1 * 1 * CΨ := by gcongr; exact hΨ_bound β hβ'
        _ = CΨ := by ring
    rw [sub_zero, abs_of_pos (by positivity)] at hint_le
    have hfac : (1 : ℝ) ≤ ((k + p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + p)
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hdiv_le : 1 / ((k.factorial : ℝ) * ((k + p).factorial : ℝ)) ≤
        1 / ((k.factorial : ℝ) * 1) := by gcongr
    have hle := calc
      1 / ((k.factorial : ℝ) * ((k + p).factorial : ℝ)) *
          ‖∫ β in (0 : ℝ)..(Real.pi / 2),
            (Real.sin β : ℂ) ^ p * ((Real.sin β : ℂ) ^ 2) ^ k * Ψ β‖
        ≤ (1 / ((k.factorial : ℝ) * 1)) * (CΨ * (Real.pi / 2)) :=
          mul_le_mul hdiv_le hint_le (norm_nonneg _) (by positivity)
      _ = CΨ * (Real.pi / 2) * (1 / (k.factorial : ℝ)) := by ring
    simpa only [one_pow] using hle
  have hd_zero : ∀ t : ℝ, 0 < t → HasSum (fun k : ℕ ↦ d k * (t : ℂ) ^ k) 0 := fun t ht ↦ by
    let z : ℝ := √t
    have hz_pos : 0 < z := Real.sqrt_pos.mpr ht
    have hz_sq : z ^ 2 = t := Real.sq_sqrt ht.le
    have hdom_t : HasSum (fun k : ℕ ↦ ∫ β in (0 : ℝ)..(Real.pi / 2),
          ((-1 : ℂ) ^ k * ((z : ℂ) * (Real.sin β : ℂ)) ^ (2 * k + p) /
            ((k.factorial : ℂ) * ((k + p).factorial : ℂ))) * Ψ β)
        (∫ β in (0 : ℝ)..(Real.pi / 2),
          (Real.besselJ (p : ℝ) (2 * z * Real.sin β) : ℂ) * Ψ β) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ ↦ z ^ p * CΨ * (t ^ k / (k.factorial : ℝ)))
        (fun k ↦ by fun_prop) (fun k ↦ ae_of_all _ fun β hβ ↦ ?_)
        (ae_of_all _ fun _ _ ↦ (Real.summable_pow_div_factorial t).mul_left (z ^ p * CΨ))
        intervalIntegrable_const (ae_of_all _ fun β _ ↦ ?_)
      · rw [uIoc_of_le (by positivity)] at hβ
        have hβ' : β ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hβ.1.le, hβ.2⟩
        rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_pow, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hz_pos.le,
          Real.norm_eq_abs, norm_mul, norm_natCast, norm_natCast, mul_pow, pow_add, pow_mul, hz_sq]
        have hs_le : |Real.sin β| ^ (2 * k + p) ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one β)
        have hfac : (1 : ℝ) ≤ ((k + p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + p)
        have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        calc t ^ k * z ^ p * |Real.sin β| ^ (2 * k + p) /
              ((k.factorial : ℝ) * ((k + p).factorial : ℝ)) * ‖Ψ β‖
            ≤ t ^ k * z ^ p * 1 / ((k.factorial : ℝ) * 1) * CΨ := by gcongr; exact hΨ_bound β hβ'
          _ = z ^ p * CΨ * (t ^ k / (k.factorial : ℝ)) := by ring
      · refine ((hasSum_ofReal.mpr (Real.hasSum_besselJ_natCast p (2 * z * Real.sin β))).mul_right
          (Ψ β)).congr_fun fun k ↦ ?_
        rw [show (2 * z * Real.sin β) / 2 = z * Real.sin β by ring]
        congr 1; push_cast; rfl
    rw [hint_Ψ_half z] at hdom_t
    have hz_ne : (z : ℂ) ^ p ≠ 0 := pow_ne_zero p (ofReal_ne_zero.mpr hz_pos.ne')
    have hmul := hdom_t.mul_left ((z : ℂ) ^ p)⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    have hrewrite : (∫ β in (0 : ℝ)..(Real.pi / 2),
        ((-1 : ℂ) ^ k * ((z : ℂ) * (Real.sin β : ℂ)) ^ (2 * k + p) /
          ((k.factorial : ℂ) * ((k + p).factorial : ℂ))) * Ψ β) =
        (z : ℂ) ^ p * (d k * (t : ℂ) ^ k) := by
      dsimp only [d]
      rw [mul_right_comm _ _ ((t : ℂ) ^ k), ← mul_assoc, ← mul_assoc,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      have hzt : ((z : ℂ) ^ 2) ^ k = (t : ℂ) ^ k := by exact_mod_cast congrArg (· ^ k) hz_sq
      rw [mul_pow, pow_add, pow_mul, pow_add, pow_mul, hzt]; ring
    rw [hrewrite, inv_mul_cancel_left₀ hz_ne]
  have hmom (n : ℕ) : ∫ β in (0 : ℝ)..(Real.pi / 2),
      (Real.sin β : ℂ) ^ p * ((Real.sin β : ℂ) ^ 2) ^ n * Ψ β = 0 := by
    have hdn := coeff_eq_zero_of_hasSum_pow_zero hd_sum hd_zero n
    dsimp only [d] at hdn
    have hcoef_ne : (-1 : ℂ) ^ n / ((n.factorial : ℂ) * ((n + p).factorial : ℂ)) ≠ 0 :=
      div_ne_zero (pow_ne_zero n (by norm_num))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + p))))
    exact (mul_eq_zero.mp hdn).resolve_left hcoef_ne
  have hΨ_Icc_half := eq_zero_on_Icc_of_sin_moments_zero p hΨ_cont hmom
  have hΨ_Icc_pi (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) Real.pi) : Ψ β = 0 := by
    by_cases hle : β ≤ Real.pi / 2
    · exact hΨ_Icc_half β ⟨hβ.1, hle⟩
    · rw [← hΨ_pi_sub β]; exact hΨ_Icc_half (Real.pi - β) ⟨by linarith [hβ.2], by linarith⟩
  have hΨ_Icc_full (β : ℝ) (hβ : β ∈ Icc (-Real.pi) Real.pi) : Ψ β = 0 := by
    by_cases hnn : 0 ≤ β
    · exact hΨ_Icc_pi β ⟨hnn, hβ.2⟩
    · have h1 := hΨ_neg β
      rw [hΨ_Icc_pi (-β) ⟨by linarith, by linarith [hβ.1]⟩] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero p (by norm_num))
  set k₀ : ℤ := 2 * m₀.val - (p : ℤ)
  have hk₀_nn : 0 ≤ k₀ := by
    have hle : ((p : ℤ) : ℝ) ≤ 2 * (m₀.val : ℝ) := by linarith [m₀.property]
    have hle_z : (p : ℤ) ≤ 2 * m₀.val := by exact_mod_cast hle
    dsimp [k₀]; omega
  have hfour_zero : ∫ β in (-Real.pi)..Real.pi, Ψ β * exp (I * (k₀ : ℂ) * (β : ℂ)) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact setIntegral_eq_zero_of_forall_eq_zero fun β hβ ↦ by
      rw [hΨ_Icc_full β ⟨hβ.1.le, hβ.2⟩, zero_mul]
  have hfour_eval : (∫ β in (-Real.pi)..Real.pi, Ψ β * exp (I * (k₀ : ℂ) * (β : ℂ))) =
      c m₀ * (2 * (Real.pi : ℂ) * (1 + if k₀ = 0 then (-1 : ℂ) ^ p else 0)) := by
    have hexpand (β : ℝ) : Ψ β * exp (I * (k₀ : ℂ) * (β : ℂ)) =
        ∑ m ∈ s, c m *
          (exp (((k₀ - (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I) +
            (-1 : ℂ) ^ p * exp (((k₀ + (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I)) := by
      dsimp only [Ψ, Φ]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have he1 : exp (-I * ((2 * m.val - (p : ℤ) : ℤ) : ℂ) * (β : ℂ)) *
          exp (I * (k₀ : ℂ) * (β : ℂ)) =
          exp (((k₀ - (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      have he2 : exp (-I * ((2 * m.val - (p : ℤ) : ℤ) : ℂ) * ((-β : ℝ) : ℂ)) *
          exp (I * (k₀ : ℂ) * (β : ℂ)) =
          exp (((k₀ + (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      linear_combination c m * he1 + (-1 : ℂ) ^ p * c m * he2
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      ((by fun_prop : Continuous fun β : ℝ ↦ c m *
        (exp (((k₀ - (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I) +
          (-1 : ℂ) ^ p *
            exp (((k₀ + (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I))).intervalIntegrable _ _)]
    have hterm_m (m : {m : ℤ // ((p : ℤ) : ℝ) / 2 ≤ (m : ℝ)}) :
        (∫ β in (-Real.pi)..Real.pi, c m *
          (exp (((k₀ - (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I) +
            (-1 : ℂ) ^ p * exp (((k₀ + (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I))) =
        if m = m₀ then
          c m₀ * (2 * (Real.pi : ℂ) * (1 + if k₀ = 0 then (-1 : ℂ) ^ p else 0))
        else 0 := by
      have hkm_nn : 0 ≤ 2 * m.val - (p : ℤ) := by
        have hle : ((p : ℤ) : ℝ) ≤ 2 * (m.val : ℝ) := by linarith [m.property]
        have hle_z : (p : ℤ) ≤ 2 * m.val := by exact_mod_cast hle
        omega
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun β : ℝ ↦
            exp (((k₀ - (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun β : ℝ ↦ (-1 : ℂ) ^ p *
            exp (((k₀ + (2 * m.val - (p : ℤ)) : ℤ) : ℂ) * (β : ℂ) * I)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,
        TauCeti.integral_cexp_intCast_mul_mul_I, TauCeti.integral_cexp_intCast_mul_mul_I]
      by_cases hmm₀ : m = m₀
      · subst hmm₀
        have hdiff0 : k₀ - (2 * m.val - (p : ℤ)) = 0 := by dsimp [k₀]; omega
        have hsum_iff : k₀ + (2 * m.val - (p : ℤ)) = 0 ↔ k₀ = 0 := by dsimp [k₀]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h hdiff0).elim]
        by_cases hk0 : k₀ = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hsum_iff.mpr hk0)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hk0).elim]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ (hk0 (hsum_iff.mp h)).elim,
            ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]; ring
      · have hval_ne : m.val ≠ m₀.val := fun h ↦ hmm₀ (Subtype.ext h)
        have hdiff_ne : k₀ - (2 * m.val - (p : ℤ)) ≠ 0 := by dsimp [k₀]; omega
        have hsum_ne : k₀ + (2 * m.val - (p : ℤ)) ≠ 0 := by dsimp [k₀] at hk₀_nn ⊢; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hmm₀ h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hdiff_ne h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hsum_ne h).elim]; ring
    simp_rw [hterm_m]
    rw [Finset.sum_ite_eq' s m₀, ite_eq_left_iff.mpr fun h ↦ (h hm₀).elim]
  rw [hfour_eval] at hfour_zero
  have hpi_ne : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfac_ne : (1 : ℂ) + (if k₀ = 0 then (-1 : ℂ) ^ p else 0) ≠ 0 := by
    split_ifs with hk0
    · have hp_even : ∃ q : ℕ, p = 2 * q := by
        have hm0_nn : 0 ≤ m₀.val := by dsimp [k₀] at hk0; omega
        refine ⟨m₀.val.toNat, ?_⟩
        have hz : (p : ℤ) = 2 * (m₀.val.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hm0_nn]; dsimp [k₀] at hk0; omega
        exact_mod_cast hz
      obtain ⟨q, rfl⟩ := hp_even
      rw [pow_mul, neg_one_sq, one_pow]; norm_num
    · norm_num
  exact (mul_eq_zero.mp hfour_zero).resolve_right (mul_ne_zero hpi_ne hfac_ne)

/-- **Unconditional complex linear independence of Bessel products**: for `α ≠ 0`, `a < b`, and
`j : ℤ`, the family `(r ↦ J_m(α r) J_{m - j}(α r))_{m ≥ j / 2}` on `Set.Ioo a b` is linearly
independent over `ℂ`. -/
theorem linearIndependent_besselJ_mul_besselJ_sub_Ioo {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (j : ℤ) :
    LinearIndependent ℂ (fun (m : {m : ℤ // (j : ℝ) / 2 ≤ (m : ℝ)}) (r : Set.Ioo a b) ↦
      (Real.besselJ (m.val : ℝ) (α * r.val) * Real.besselJ ((m.val -
          j : ℤ) : ℝ) (α * r.val) : ℂ)) := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact linearIndependent_besselJ_mul_besselJ_sub_natCast_Ioo hα hab p
  · let e : {m : ℤ // ((-(p : ℤ) : ℤ) : ℝ) / 2 ≤ (m : ℝ)} ≃
        {m' : ℤ // ((p : ℤ) : ℝ) / 2 ≤ (m' : ℝ)} :=
      { toFun := fun m ↦
          ⟨m.val + (p : ℤ), by have hm := m.property; push_cast at hm ⊢; linarith⟩
        invFun := fun m' ↦
          ⟨m'.val - (p : ℤ), by have hm' := m'.property; push_cast at hm' ⊢; linarith⟩
        left_inv := fun m ↦ Subtype.ext (by dsimp; omega)
        right_inv := fun m' ↦ Subtype.ext (by dsimp; omega) }
    convert (linearIndependent_besselJ_mul_besselJ_sub_natCast_Ioo hα hab p).comp e
      e.injective using 1
    ext m r
    dsimp [Function.comp_def, e]
    rw [show m.val + (p : ℤ) - (p : ℤ) = m.val by omega,
      show m.val - -(p : ℤ) = m.val + (p : ℤ) by omega, mul_comm]

end Complex

private lemma linearIndependent_real_of_complex {ι α : Type*} (f : ι → α → ℝ) {g : ι → α → ℂ}
    (hfg : ∀ i x, g i x = (f i x : ℂ)) (h : LinearIndependent ℂ g) : LinearIndependent ℝ f := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hc_c : ∑ k ∈ s, (c k : ℂ) • g k = 0 := by
    ext x
    have hx := congrArg (fun y : ℝ ↦ (y : ℂ)) (congrFun hc x)
    simpa [Complex.ofReal_sum, smul_eq_mul, hfg] using hx
  exact Complex.ofReal_eq_zero.mp (linearIndependent_iff'.mp h s (fun k ↦ (c k : ℂ)) hc_c i hi)

namespace Real

/-- **Unconditional real linear independence of Bessel products**: for `α ≠ 0`, `a < b`, and
`j : ℤ`, the family `(r ↦ J_m(α r) J_{m - j}(α r))_{m ≥ j / 2}` on `Set.Ioo a b` is linearly
independent over `ℝ`. -/
theorem linearIndependent_besselJ_mul_besselJ_sub_Ioo {α a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (j : ℤ) :
    LinearIndependent ℝ (fun (m : {m : ℤ // (j : ℝ) / 2 ≤ (m : ℝ)}) (r : Set.Ioo a b) ↦
      besselJ (m.val : ℝ) (α * r.val) * besselJ ((m.val - j : ℤ) : ℝ) (α * r.val)) :=
  linearIndependent_real_of_complex _ (fun _ _ ↦ (Complex.ofReal_mul _ _).symm)
    (Complex.linearIndependent_besselJ_mul_besselJ_sub_Ioo hα hab j)

/-! ### 5. Origin-order asymptotics (`j = 2`, `m = 1` vs `m = 2`) and sharpness counterexamples -/

/-- Origin-order limit at `j = 2`, `m = 1`:
`lim_{r → 0, r ≠ 0} J_1(α r) J_{-1}(α r) / r^2 = -(α^2 / 4)` (quadratic rather than constant order
at the origin despite `2 m - j = 0`). -/
theorem tendsto_besselJ_mul_besselJ_div_sq_two_one (α : ℝ) :
    Tendsto (fun r : ℝ ↦ besselJ (1 : ℝ) (α * r) * besselJ (-1 : ℝ) (α * r) / r ^ 2)
      (𝓝[≠] 0) (𝓝 (-(α ^ 2 / 4))) := by
  let g : ℝ → ℝ := fun r ↦ -(α ^ 2 / 4) * (besselJReduced 1 ((α * r) ^ 2)) ^ 2
  have hg_cont : Continuous g :=
    continuous_const.mul
      (((contDiff_besselJReduced 1).continuous.comp
        ((continuous_const.mul continuous_id).pow 2)).pow 2)
  have hg0 : g 0 = -(α ^ 2 / 4) := by simp [g, besselJReduced_zero]
  have hev : (fun r : ℝ ↦ besselJ (1 : ℝ) (α * r) * besselJ (-1 : ℝ) (α * r) / r ^ 2) =ᶠ[𝓝[≠] 0]
      g := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    have hneg1 : besselJ (-1 : ℝ) (α * r) = -besselJ (1 : ℝ) (α * r) := by
      simpa using besselJ_neg_int 1 (α * r)
    have h1 : besselJ (1 : ℝ) (α * r) = (α * r / 2) * besselJReduced 1 ((α * r) ^ 2) := by
      simpa using besselJ_natCast_eq_pow_mul_besselJReduced 1 (α * r)
    rw [hneg1, h1]; dsimp only [g]; field_simp [hr]; ring
  rw [← hg0]
  exact (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Origin-order limit at `j = 2`, `m = 2`:
`lim_{r → 0, r ≠ 0} J_2(α r) J_0(α r) / r^2 = α^2 / 8` (sharing the same `r^2` vanishing order at
the origin as `m = 1`). -/
theorem tendsto_besselJ_mul_besselJ_div_sq_two_two (α : ℝ) :
    Tendsto (fun r : ℝ ↦ besselJ (2 : ℝ) (α * r) * besselJ (0 : ℝ) (α * r) / r ^ 2)
      (𝓝[≠] 0) (𝓝 (α ^ 2 / 8)) := by
  let g : ℝ → ℝ := fun r ↦ (α ^ 2 / 4) * besselJReduced 2 ((α * r) ^ 2) * besselJ (0 : ℝ) (α * r)
  have hg_cont : Continuous g :=
    (continuous_const.mul
      ((contDiff_besselJReduced 2).continuous.comp
        ((continuous_const.mul continuous_id).pow 2))).mul
      ((by simpa using continuous_besselJ_int 0 : Continuous (besselJ 0)).comp
        (continuous_const.mul continuous_id))
  have hg0 : g 0 = α ^ 2 / 8 := by
    dsimp only [g]
    rw [mul_zero, zero_pow two_ne_zero, besselJReduced_zero, besselJ_zero_zero, Nat.factorial_two]
    ring
  have hev : (fun r : ℝ ↦ besselJ (2 : ℝ) (α * r) * besselJ (0 : ℝ) (α * r) / r ^ 2) =ᶠ[𝓝[≠] 0]
      g := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    have h2 : besselJ (2 : ℝ) (α * r) = (α * r / 2) ^ 2 * besselJReduced 2 ((α * r) ^ 2) := by
      simpa using besselJ_natCast_eq_pow_mul_besselJReduced 2 (α * r)
    rw [h2]; dsimp only [g]; field_simp [hr]; ring
  rw [← hg0]
  exact (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- **Sharpness of `α ≠ 0` (real form)**: when `α = 0`, the Bessel-product family
`(r ↦ J_m(0 * r) J_{m - j}(0 * r))_{m ≥ j / 2}` is never linearly independent over `ℝ`. -/
theorem not_linearIndependent_besselJ_mul_besselJ_sub_zero (a b : ℝ) (j : ℤ) :
    ¬ LinearIndependent ℝ (fun (m : {m : ℤ // (j : ℝ) / 2 ≤ (m : ℝ)}) (r : Set.Ioo a b) ↦
      besselJ (m.val : ℝ) (0 * r.val) * besselJ ((m.val - j : ℤ) : ℝ) (0 * r.val)) := by
  intro hli
  let m₁ : {m : ℤ // (j : ℝ) / 2 ≤ (m : ℝ)} :=
    ⟨max j 0 + 1, by
      have hj0 : (0 : ℝ) ≤ (max j 0 : ℝ) := by exact_mod_cast le_max_right j 0
      have hjj : (j : ℝ) ≤ (max j 0 : ℝ) := by exact_mod_cast le_max_left j 0
      push_cast; linarith⟩
  have hm₁_pos : (0 : ℝ) < (m₁.val : ℝ) := by exact_mod_cast (show 0 < max j 0 + 1 by omega)
  refine hli.ne_zero m₁ ?_
  ext r; simp [zero_mul, besselJ_zero, hm₁_pos.ne']

/-- **Sharpness of `j / 2 ≤ m` (real form)**: without restricting to `j / 2 ≤ m`, the full integer
family `(r ↦ J_m(α r) J_{m - j}(α r))_{m : ℤ}` is linearly dependent over `ℝ` for all `α, a, b : ℝ`
and `j : ℤ`. -/
theorem not_linearIndependent_int_besselJ_mul_besselJ_sub (α a b : ℝ) (j : ℤ) :
    ¬ LinearIndependent ℝ (fun (m : ℤ) (r : Set.Ioo a b) ↦
      besselJ (m : ℝ) (α * r.val) * besselJ ((m - j : ℤ) : ℝ) (α * r.val)) := by
  classical
  intro hli
  let m₁ : ℤ := |j| + 1
  let m₂ : ℤ := j - m₁
  have hne : m₁ ≠ m₂ := by
    have hj0 : 0 ≤ |j| := abs_nonneg j
    have hj : j ≤ |j| := le_abs_self j
    dsimp [m₁, m₂]; omega
  let s : Finset ℤ := {m₁, m₂}
  let c : ℤ → ℝ := fun m ↦ if m = m₂ then 1 else -((-1 : ℝ) ^ j)
  have hsum : ∑ m ∈ s, c m • (fun r : Set.Ioo a b ↦
      besselJ (m : ℝ) (α * r.val) * besselJ ((m - j : ℤ) : ℝ) (α * r.val)) = 0 := by
    ext r
    simp only [s, Finset.sum_pair hne, c, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ↓reduceIte,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
    have hm₂_eq : besselJ (m₂ : ℝ) (α * r.val) * besselJ ((m₂ - j : ℤ) : ℝ) (α * r.val) =
        (-1 : ℝ) ^ j * (besselJ (m₁ : ℝ) (α * r.val) * besselJ ((m₁ - j : ℤ) : ℝ) (α * r.val)) := by
      have h1 : m₂ = -(m₁ - j) := by dsimp [m₂]; omega
      have h2 : m₂ - j = -m₁ := by dsimp [m₂]; omega
      rw [h2, h1, mul_comm, besselJ_neg_mul_besselJ_neg_sub m₁ j (α * r.val)]
    rw [hm₂_eq]; ring
  have hc_zero := linearIndependent_iff'.mp hli s c hsum m₂ (by simp [s])
  simp [c] at hc_zero

end Real

namespace Complex

/-- **Sharpness of `α ≠ 0` (complex form)**: when `α = 0`, the Bessel-product family
`(r ↦ J_m(0 * r) J_{m - j}(0 * r))_{m ≥ j / 2}` is never linearly independent over `ℂ`. -/
theorem not_linearIndependent_besselJ_mul_besselJ_sub_zero (a b : ℝ) (j : ℤ) :
    ¬ LinearIndependent ℂ (fun (m : {m : ℤ // (j : ℝ) / 2 ≤ (m : ℝ)}) (r : Set.Ioo a b) ↦
      (Real.besselJ (m.val : ℝ) (0 * r.val) * Real.besselJ ((m.val -
          j : ℤ) : ℝ) (0 * r.val) : ℂ)) :=
  fun h ↦ Real.not_linearIndependent_besselJ_mul_besselJ_sub_zero a b j
    (linearIndependent_real_of_complex _ (fun _ _ ↦ (ofReal_mul _ _).symm) h)

/-- **Sharpness of `j / 2 ≤ m` (complex form)**: without restricting to `j / 2 ≤ m`, the full
integer family `(r ↦ J_m(α r) J_{m - j}(α r))_{m : ℤ}` is linearly dependent over `ℂ` for all
`α, a, b : ℝ` and `j : ℤ`. -/
theorem not_linearIndependent_int_besselJ_mul_besselJ_sub (α a b : ℝ) (j : ℤ) :
    ¬ LinearIndependent ℂ (fun (m : ℤ) (r : Set.Ioo a b) ↦
      (Real.besselJ (m : ℝ) (α * r.val) * Real.besselJ ((m - j : ℤ) : ℝ) (α * r.val) : ℂ)) :=
  fun h ↦ Real.not_linearIndependent_int_besselJ_mul_besselJ_sub α a b j
    (linearIndependent_real_of_complex _ (fun _ _ ↦ (ofReal_mul _ _).symm) h)

end Complex

end
