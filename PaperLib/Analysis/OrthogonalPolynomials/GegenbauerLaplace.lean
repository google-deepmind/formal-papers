module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Laplace Integral Representation of Gegenbauer Polynomials

Establishes the Laplace integral representations of the classical Gegenbauer polynomials
`Polynomial.gegenbauerPoly`, the normalized spherical Gegenbauer polynomials
`Polynomial.sphericalGegenbauerPoly`, and the classical Legendre polynomials
`PaperLib.Polynomial.legendre`
on `[-1, 1]`, together with uniform `[-1, 1]` bounds for all ambient dimensions `2 ≤ d` and an
off-interval domain-sharpness witness.

## Main declarations

* `Polynomial.intervalIntegrable_laplaceGegenbauer`,
  `Polynomial.intervalIntegrable_re_laplaceGegenbauer`: interval integrability on `[-1, 1]` of the
  complex and real-part Laplace–Gegenbauer integrands for `0 < lam`.
* `Polynomial.eval_gegenbauerPoly_div_eval_one_eq_laplace_integral`,
  `Polynomial.eval_gegenbauerPoly_div_eval_one_eq_re_laplace_integral`,
  `Polynomial.eval_gegenbauerPoly_div_eval_one_eq_trig_laplace_integral`: `[-1, 1]` algebraic,
  real-part, and `[0, π]` trigonometric Laplace integral representations of
  `C_l^λ(x) / C_l^λ(1)` for `0 < lam` and `x ∈ [-1, 1]`.
* `Polynomial.eval_sphericalGegenbauerPoly_eq_roundSphereVolume_laplace_integral`,
  `Polynomial.eval_sphericalGegenbauerPoly_eq_roundSphereVolume_re_laplace_integral`: sphere-volume
  Laplace integral representations of `sphericalGegenbauerPoly ℝ d l` for `3 ≤ d` and `x ∈ [-1, 1]`
  in terms of `TauCeti.roundSphereVolume`.
* `Polynomial.sphericalGegenbauerPoly_three_dim_eq_map_legendre`,
  `Polynomial.aeval_legendre_eq_eval_sphericalGegenbauerPoly`,
  `Polynomial.eval_legendre_eq_laplace_integral`,
  `Polynomial.eval_legendre_eq_trig_laplace_integral`: three-dimensional bridge identifying
  `sphericalGegenbauerPoly K 3 l` with `legendre l` and Laplace's classical `[-1, 1]` and `[0, π]`
  integral representations of `legendre l`.
* `Polynomial.abs_eval_sphericalGegenbauerPoly_le_one`,
  `Polynomial.eval_sphericalGegenbauerPoly_three_two_two_ne_laplace`: uniform bound
  `|(sphericalGegenbauerPoly ℝ d l).eval x| ≤ 1` on `[-1, 1]` for all `2 ≤ d`, and off-interval
  sharpness at `d = 3`, `l = 2`, `x = 2`.

## References

* Shirong Chen, Yi C. Huang, Jian-Yang Zhang, *On a pointwise inequality for even Legendre
  polynomials in high dimensional spheres*, arXiv:2410.20209 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open MeasureTheory Set

namespace Polynomial

section GegenbauerLaplace

private lemma intervalIntegrable_one_sub_sq_rpow {lam : ℝ} (hlam : 0 < lam) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ (lam - 1)) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
    (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hlam)

private lemma integral_one_sub_sq_rpow {lam : ℝ} (hlam : 0 < lam) :
    ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (lam - 1) =
      Real.sqrt Real.pi * Real.Gamma lam / Real.Gamma (lam + 1 / 2) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    TauCeti.integral_Ioo_one_sub_sq_rpow hlam, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    add_comm (1 / 2 : ℝ) lam]

private lemma intervalIntegrable_ofReal {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s : ℝ ↦ (g s : ℂ)) volume a b :=
  intervalIntegrable_iff.mpr (Complex.ofRealCLM.integrable_comp (intervalIntegrable_iff.mp hg))

/-- For `0 < lam`, `x : ℝ`, and `l : ℕ`, the complex Laplace–Gegenbauer integrand
`s ↦ (x + I * s * √(1 - x²)) ^ l * (1 - s²) ^ (lam - 1)` is interval integrable on `[-1, 1]`. -/
theorem intervalIntegrable_laplaceGegenbauer {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (l : ℕ) :
    IntervalIntegrable
      (fun s : ℝ ↦
        ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l *
          (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ))
      MeasureTheory.volume (-1) 1 := by
  have hw : IntervalIntegrable (fun s : ℝ ↦ (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) volume (-1) 1 :=
    intervalIntegrable_ofReal (intervalIntegrable_one_sub_sq_rpow hlam)
  have hc : Continuous fun s : ℝ ↦
      ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l := by fun_prop
  exact hw.continuousOn_mul hc.continuousOn

/-- For `0 < lam`, `x : ℝ`, and `l : ℕ`, the real-part Laplace–Gegenbauer integrand
`s ↦ ((x + I * s * √(1 - x²)) ^ l).re * (1 - s²) ^ (lam - 1)` is interval integrable on
`[-1, 1]`. -/
theorem intervalIntegrable_re_laplaceGegenbauer {lam : ℝ} (hlam : 0 < lam) (x : ℝ) (l : ℕ) :
    IntervalIntegrable
      (fun s : ℝ ↦
        (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l).re *
          (1 - s ^ 2) ^ (lam - 1))
      MeasureTheory.volume (-1) 1 := by
  have hc : Continuous fun s : ℝ ↦
      (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l).re := by fun_prop
  exact (intervalIntegrable_one_sub_sq_rpow hlam).continuousOn_mul hc.continuousOn

private lemma integral_mul_one_sub_sq_rpow_eq_zero {lam : ℝ} :
    ∫ s in (-1 : ℝ)..1, s * (1 - s ^ 2) ^ (lam - 1) = 0 := by
  let f : ℝ → ℝ := fun s ↦ s * (1 - s ^ 2) ^ (lam - 1)
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg, f, neg_sq, neg_mul] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

private lemma normalized_gegenbauerPoly_recurrence {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 1 + 2 * lam) *
        ((gegenbauerPoly ℝ lam (k + 2)).eval x / (gegenbauerPoly ℝ lam (k + 2)).eval 1) =
      2 * ((k : ℝ) + 1 + lam) * x *
        ((gegenbauerPoly ℝ lam (k + 1)).eval x / (gegenbauerPoly ℝ lam (k + 1)).eval 1) -
      ((k : ℝ) + 1) *
        ((gegenbauerPoly ℝ lam k).eval x / (gegenbauerPoly ℝ lam k).eval 1) := by
  have hc_step (n : ℕ) :
      ((n : ℝ) + 1) * (gegenbauerPoly ℝ lam (n + 1)).eval 1 =
        ((n : ℝ) + 2 * lam) * (gegenbauerPoly ℝ lam n).eval 1 := by
    rw [eval_one_gegenbauerPoly, eval_one_gegenbauerPoly,
      show ((n + 1 : ℕ) : ℝ) + 2 * lam - 1 = (n : ℝ) + 2 * lam by push_cast; ring]
    simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
      Ring.choose_smul_choose ((n : ℝ) + 2 * lam) (show 1 ≤ n + 1 by omega)
  have hc0 : (gegenbauerPoly ℝ lam k).eval 1 ≠ 0 := (eval_one_gegenbauerPoly_pos hlam k).ne'
  have hc1 : (gegenbauerPoly ℝ lam (k + 1)).eval 1 ≠ 0 :=
    (eval_one_gegenbauerPoly_pos hlam (k + 1)).ne'
  have hc2 : (gegenbauerPoly ℝ lam (k + 2)).eval 1 ≠ 0 :=
    (eval_one_gegenbauerPoly_pos hlam (k + 2)).ne'
  have hs0 := hc_step k
  have hs1 := hc_step (k + 1)
  rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
    show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hs1
  have hrec := eval_gegenbauerPoly_recurrence ℝ lam k x
  apply mul_left_cancel₀ hc1
  have h1 : (gegenbauerPoly ℝ lam (k + 1)).eval 1 *
      (((k : ℝ) + 1 + 2 * lam) *
        ((gegenbauerPoly ℝ lam (k + 2)).eval x / (gegenbauerPoly ℝ lam (k + 2)).eval 1)) =
      ((k : ℝ) + 2) * (gegenbauerPoly ℝ lam (k + 2)).eval x := by
    field_simp [hc2]; linear_combination -(gegenbauerPoly ℝ lam (k + 2)).eval x * hs1
  have h2 : (gegenbauerPoly ℝ lam (k + 1)).eval 1 *
      (2 * ((k : ℝ) + 1 + lam) * x *
        ((gegenbauerPoly ℝ lam (k + 1)).eval x / (gegenbauerPoly ℝ lam (k + 1)).eval 1)) =
      2 * ((k : ℝ) + 1 + lam) * x * (gegenbauerPoly ℝ lam (k + 1)).eval x := by
    field_simp [hc1]
  have h3 : (gegenbauerPoly ℝ lam (k + 1)).eval 1 *
      (((k : ℝ) + 1) * ((gegenbauerPoly ℝ lam k).eval x / (gegenbauerPoly ℝ lam k).eval 1)) =
      ((k : ℝ) + 2 * lam) * (gegenbauerPoly ℝ lam k).eval x := by
    field_simp [hc0]; linear_combination (gegenbauerPoly ℝ lam k).eval x * hs0
  rw [mul_sub, h1, h2, h3]
  linear_combination -hrec

private lemma hasDerivAt_laplacePrimitive {lam : ℝ} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (k : ℕ)
    {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    let y : ℝ := Real.sqrt (1 - x ^ 2)
    let z : ℝ → ℂ := fun t ↦ (x : ℂ) + Complex.I * (t : ℂ) * (y : ℂ)
    HasDerivAt
      (fun t : ℝ ↦ -Complex.I * (y : ℂ) * (((1 - t ^ 2) ^ lam : ℝ) : ℂ) * z t ^ (k + 1))
      ((((k : ℂ) + 1 + 2 * (lam : ℂ)) * z s ^ (k + 2) -
          2 * ((k : ℂ) + 1 + (lam : ℂ)) * (x : ℂ) * z s ^ (k + 1) +
          ((k : ℂ) + 1) * z s ^ k) *
        (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ))
      s := by
  intro y z
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hy2 : (y : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2])
  have h1s : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * s) s :=
    ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by ring)
  have hw_real : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ lam)
      (lam * (1 - s ^ 2) ^ (lam - 1) * (-2 * s)) s :=
    (h1s.rpow_const (p := lam) (Or.inl hs2.ne')).congr_deriv (by ring)
  let Z : ℂ → ℂ := fun w ↦ (x : ℂ) + Complex.I * w * (y : ℂ)
  have hZ : HasDerivAt Z (Complex.I * (y : ℂ)) (s : ℂ) :=
    ((((hasDerivAt_id (s : ℂ)).const_mul Complex.I).mul_const (y : ℂ)).const_add
      (x : ℂ)).congr_deriv (by ring)
  have hZpow : HasDerivAt (fun w : ℂ ↦ -Complex.I * (y : ℂ) * Z w ^ (k + 1))
      ((-Complex.I * (y : ℂ)) *
        ((((k + 1 : ℕ) : ℂ) * z s ^ k) * (Complex.I * (y : ℂ)))) (s : ℂ) := by
    simpa only [Z, z, Nat.add_sub_cancel] using! (hZ.pow (k + 1)).const_mul (-Complex.I * (y : ℂ))
  have hF : HasDerivAt (fun t : ℝ ↦ -Complex.I * (y : ℂ) * z t ^ (k + 1))
      ((-Complex.I * (y : ℂ)) *
        ((((k + 1 : ℕ) : ℂ) * z s ^ k) * (Complex.I * (y : ℂ)))) s :=
    hZpow.comp_ofReal
  have hsmul := hw_real.smul hF
  have hfun :
      ((fun t : ℝ ↦ (1 - t ^ 2) ^ lam) • fun t : ℝ ↦ -Complex.I * (y : ℂ) * z t ^ (k + 1)) =
      fun t : ℝ ↦ -Complex.I * (y : ℂ) * (((1 - t ^ 2) ^ lam : ℝ) : ℂ) * z t ^ (k + 1) := by
    ext t; change ((1 - t ^ 2) ^ lam) • (-Complex.I * (y : ℂ) * z t ^ (k + 1)) = _
    rw [Complex.real_smul]; ring
  rw [hfun] at hsmul
  refine hsmul.congr_deriv ?_
  have hrpow : (1 - s ^ 2) ^ lam = (1 - s ^ 2) * (1 - s ^ 2) ^ (lam - 1) := by
    conv_lhs => rw [show lam = 1 + (lam - 1) by ring, Real.rpow_add hs2, Real.rpow_one]
  rw [Complex.real_smul, Complex.real_smul, hrpow]
  push_cast
  have h1 : Complex.I * (s : ℂ) * (y : ℂ) = z s - (x : ℂ) := by dsimp only [z]; ring
  have h2 : (y : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2) = 1 - 2 * (x : ℂ) * z s + z s ^ 2 := by
    dsimp only [z]
    linear_combination hy2 - (y : ℂ) ^ 2 * (s : ℂ) ^ 2 * Complex.I_sq
  rw [show z s ^ (k + 2) = z s ^ k * z s ^ 2 by rw [pow_add], pow_succ (z s) k]
  linear_combination
    (z s ^ k * (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) *
      (((k : ℂ) + 1) * (h2 - (y : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2) * Complex.I_sq) +
        2 * (lam : ℂ) * z s * h1)

/-- **Laplace integral representation of Gegenbauer polynomials** (`[-1, 1]` algebraic form):
for `0 < lam`, `l : ℕ`, and `x ∈ [-1, 1]`, `C_l^λ(x) / C_l^λ(1)` equals
`(Γ(λ + 1/2) / (√π Γ(λ))) * ∫ s in -1..1, (x + I * s * √(1 - x²)) ^ l * (1 - s²) ^ (λ - 1)`. -/
theorem eval_gegenbauerPoly_div_eval_one_eq_laplace_integral {lam : ℝ} (hlam : 0 < lam) (l : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((gegenbauerPoly ℝ lam l).eval x / (gegenbauerPoly ℝ lam l).eval 1 : ℝ) : ℂ) =
      ((Real.Gamma (lam + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma lam) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l *
            (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ) := by
  let y : ℝ := Real.sqrt (1 - x ^ 2)
  let z : ℝ → ℂ := fun s ↦ (x : ℂ) + Complex.I * (s : ℂ) * (y : ℂ)
  let c : ℝ := Real.Gamma (lam + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma lam)
  let J : ℕ → ℂ := fun n ↦ ∫ s in (-1 : ℝ)..1, z s ^ n * (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)
  change (((gegenbauerPoly ℝ lam l).eval x / (gegenbauerPoly ℝ lam l).eval 1 : ℝ) : ℂ) =
    (c : ℂ) * J l
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hΓhalf : 0 < Real.Gamma (lam + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcJ0 : (c : ℂ) * J 0 = 1 := by
    have hJ0 : J 0 = ((Real.sqrt Real.pi * Real.Gamma lam / Real.Gamma (lam + 1 / 2) : ℝ) : ℂ) := by
      simp only [J, pow_zero, one_mul, intervalIntegral.integral_ofReal,
        integral_one_sub_sq_rpow hlam]
    rw [hJ0, ← Complex.ofReal_mul]
    exact_mod_cast (show c * (Real.sqrt Real.pi * Real.Gamma lam / Real.Gamma (lam + 1 / 2)) = 1 by
      dsimp only [c]; field_simp [hΓlam.ne', hΓhalf.ne', hpi.ne'])
  induction l using Nat.strongRecOn with
  | ind l ih =>
    match l with
    | 0 => simp [hcJ0]
    | 1 =>
      have hlhs : ((gegenbauerPoly ℝ lam 1).eval x / (gegenbauerPoly ℝ lam 1).eval 1 : ℝ) = x := by
        simp [hlam.ne']
      have hJ1 : J 1 = (x : ℂ) * J 0 := by
        have hsplit : (fun s : ℝ ↦ z s ^ 1 * (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) =
            fun s ↦ (x : ℂ) * (z s ^ 0 * (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) +
              (Complex.I * (y : ℂ)) * (((s * (1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) := by
          ext s; simp only [z, pow_one, pow_zero, one_mul, Complex.ofReal_mul]; ring
        have hint0 := (intervalIntegrable_laplaceGegenbauer hlam x 0).const_mul (x : ℂ)
        have hint1 : IntervalIntegrable
            (fun s : ℝ ↦ (Complex.I * (y : ℂ)) * (((s * (1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)))
            volume (-1) 1 :=
          (intervalIntegrable_ofReal
            ((intervalIntegrable_one_sub_sq_rpow hlam).continuousOn_mul
              continuousOn_id)).const_mul _
        dsimp only [J]
        rw [hsplit, intervalIntegral.integral_add hint0 hint1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, integral_mul_one_sub_sq_rpow_eq_zero,
          Complex.ofReal_zero, mul_zero, add_zero]
      rw [hlhs, hJ1, ← mul_assoc, mul_comm (c : ℂ) (x : ℂ), mul_assoc, hcJ0, mul_one]
    | k + 2 =>
      let H : ℝ → ℂ := fun s ↦ -Complex.I * (y : ℂ) * (((1 - s ^ 2) ^ lam : ℝ) : ℂ) * z s ^ (k + 1)
      let H' : ℝ → ℂ := fun s ↦
        (((k : ℂ) + 1 + 2 * (lam : ℂ)) * z s ^ (k + 2) -
            2 * ((k : ℂ) + 1 + (lam : ℂ)) * (x : ℂ) * z s ^ (k + 1) +
            ((k : ℂ) + 1) * z s ^ k) *
          (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)
      have hH_cont : ContinuousOn H (Icc (-1) 1) := by
        have hr : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ lam :=
          (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hlam.le
        have hH : Continuous H := by dsimp only [H, z]; fun_prop
        exact hH.continuousOn
      have hH_neg1 : H (-1) = 0 := by simp [H, Real.zero_rpow hlam.ne']
      have hH_pos1 : H 1 = 0 := by simp [H, Real.zero_rpow hlam.ne']
      have hint2 := (intervalIntegrable_laplaceGegenbauer hlam x (k + 2)).const_mul
        ((k : ℂ) + 1 + 2 * (lam : ℂ))
      have hint1 := (intervalIntegrable_laplaceGegenbauer hlam x (k + 1)).const_mul
        (2 * ((k : ℂ) + 1 + (lam : ℂ)) * (x : ℂ))
      have hint0 := (intervalIntegrable_laplaceGegenbauer hlam x k).const_mul ((k : ℂ) + 1)
      have hH'_eq : H' = fun s ↦
          ((k : ℂ) + 1 + 2 * (lam : ℂ)) * (z s ^ (k + 2) * (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) -
          (2 * ((k : ℂ) + 1 + (lam : ℂ)) * (x : ℂ)) *
            (z s ^ (k + 1) * (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) +
          ((k : ℂ) + 1) * (z s ^ k * (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)) := by
        ext s; dsimp only [H']; ring
      have hH'_int : IntervalIntegrable H' volume (-1) 1 := by
        rw [hH'_eq]; exact (hint2.sub hint1).add hint0
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := H) (f' := H') (by norm_num : (-1 : ℝ) ≤ 1) hH_cont
        (fun s hs ↦ hasDerivAt_laplacePrimitive hx k hs) hH'_int
      rw [hH_pos1, hH_neg1, sub_self, hH'_eq,
        intervalIntegral.integral_add (hint2.sub hint1) hint0,
        intervalIntegral.integral_sub hint2 hint1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hftc
      change ((k : ℂ) + 1 + 2 * (lam : ℂ)) * J (k + 2) -
          2 * ((k : ℂ) + 1 + (lam : ℂ)) * (x : ℂ) * J (k + 1) +
          ((k : ℂ) + 1) * J k = 0 at hftc
      have hrec_R := congrArg (fun r : ℝ ↦ (r : ℂ))
        (normalized_gegenbauerPoly_recurrence hlam k x)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one] at hrec_R
      rw [ih (k + 1) (by omega), ih k (by omega)] at hrec_R
      have hden_pos : 0 < (k : ℝ) + 1 + 2 * lam := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden : ((k : ℂ) + 1 + 2 * (lam : ℂ)) ≠ 0 := by exact_mod_cast hden_pos.ne'
      apply mul_left_cancel₀ hden
      linear_combination hrec_R - (c : ℂ) * hftc

/-- Real-part form of the Laplace integral representation of Gegenbauer polynomials on `[-1, 1]`
for `0 < lam`, `l : ℕ`, and `x ∈ [-1, 1]`. -/
theorem eval_gegenbauerPoly_div_eval_one_eq_re_laplace_integral {lam : ℝ} (hlam : 0 < lam) (l : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (gegenbauerPoly ℝ lam l).eval x / (gegenbauerPoly ℝ lam l).eval 1 =
      (Real.Gamma (lam + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma lam)) *
        ∫ s in (-1 : ℝ)..1,
          (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l).re *
            (1 - s ^ 2) ^ (lam - 1) := by
  have h := congrArg Complex.re (eval_gegenbauerPoly_div_eval_one_eq_laplace_integral hlam l hx)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  have hre := Complex.reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_laplaceGegenbauer hlam x l)
  simp only [Complex.reCLM_apply, Complex.re_mul_ofReal] at hre
  rw [h, ← hre]

/-- Trigonometric `[0, π]` form of the Laplace integral representation of Gegenbauer polynomials
for `0 < lam`, `l : ℕ`, and `x ∈ [-1, 1]`. -/
theorem eval_gegenbauerPoly_div_eval_one_eq_trig_laplace_integral {lam : ℝ} (hlam : 0 < lam)
    (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((gegenbauerPoly ℝ lam l).eval x / (gegenbauerPoly ℝ lam l).eval 1 : ℝ) : ℂ) =
      ((Real.Gamma (lam + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma lam) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..Real.pi,
          ((x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.cos φ : ℂ)) ^ l *
            (((Real.sin φ) ^ (2 * lam - 1) : ℝ) : ℂ) := by
  rw [eval_gegenbauerPoly_div_eval_one_eq_laplace_integral hlam l hx]
  congr 1
  let g : ℝ → ℂ := fun s ↦
    ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l *
      (((1 - s ^ 2) ^ (lam - 1) : ℝ) : ℂ)
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun φ ↦ -Real.sin φ) (g := g)
    Real.continuous_cos.continuousOn (fun φ _ ↦ Real.hasDerivAt_cos φ)
    (fun φ hφ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hφ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply, g] at hsub
  have hneg : ∫ φ in (0 : ℝ)..Real.pi,
        (-Real.sin φ) •
          (((x : ℂ) + Complex.I * (Real.cos φ : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l *
            (((1 - Real.cos φ ^ 2) ^ (lam - 1) : ℝ) : ℂ)) =
      -(∫ φ in (0 : ℝ)..Real.pi,
          ((x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.cos φ : ℂ)) ^ l *
            ((((1 - Real.cos φ ^ 2) ^ (lam - 1) * Real.sin φ : ℝ) : ℂ))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [hneg] at hsub
  rw [← neg_inj.mp hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ φ ∂volume, φ ≠ Real.pi by rw [ae_iff]; simp] with φ hφpi hφ
  rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_ne hφ.2 hφpi)
  have hrpow : (1 - Real.cos φ ^ 2) ^ (lam - 1) * Real.sin φ = (Real.sin φ) ^ (2 * lam - 1) := by
    rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
      ← Real.rpow_natCast (Real.sin φ) 2, ← Real.rpow_mul hsin.le,
      show (2 : ℕ) * (lam - 1) = 2 * lam - 2 by push_cast; ring]
    conv_lhs => rhs; rw [← Real.rpow_one (Real.sin φ)]
    rw [← Real.rpow_add hsin]
    congr 1; ring
  rw [hrpow]

end GegenbauerLaplace

section SphericalAndLegendreLaplace

private lemma roundSphereVolume_div_succ {d : ℕ} (hd : 3 ≤ d) :
    TauCeti.roundSphereVolume (d - 3) / TauCeti.roundSphereVolume (d - 2) =
      Real.Gamma (((d : ℝ) - 2) / 2 + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 2) / 2)) := by
  set lam : ℝ := ((d : ℝ) - 2) / 2
  have hlam : 0 < lam := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [lam]; linarith
  have h1 : (((d - 3 : ℕ) : ℝ) + 1) / 2 = lam := by
    rw [Nat.cast_sub hd]; dsimp only [lam]; norm_num; ring
  have h2 : (((d - 2 : ℕ) : ℝ) + 1) / 2 = lam + 1 / 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]; dsimp only [lam]; norm_num; ring
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, h1, h2,
    Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow]
  have hpi_pow : Real.pi ^ lam ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos lam).ne'
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  have hΓhalf : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hpi_pow, hsqrt_pi, hΓlam, hΓhalf]

/-- **Laplace integral representation of normalized spherical Gegenbauer polynomials**:
for `3 ≤ d`, `l : ℕ`, and `x ∈ [-1, 1]`, `P_l^{(d)}(x)` equals
`(|S^{d - 3}| / |S^{d - 2}|) * ∫ s in -1..1, (x + I * s * √(1 - x²)) ^ l * (1 - s²) ^ ((d - 4)/2)`.
-/
theorem eval_sphericalGegenbauerPoly_eq_roundSphereVolume_laplace_integral {d : ℕ} (hd : 3 ≤ d)
    (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((sphericalGegenbauerPoly ℝ d l).eval x : ℝ) : ℂ) =
      ((TauCeti.roundSphereVolume (d - 3) / TauCeti.roundSphereVolume (d - 2) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l *
            (((1 - s ^ 2) ^ (((d : ℝ) - 4) / 2) : ℝ) : ℂ) := by
  have hlam : 0 < ((d : ℝ) - 2) / 2 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hev : (sphericalGegenbauerPoly ℝ d l).eval x =
      (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) l).eval x /
        (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) l).eval 1 := by
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hd l, eval_mul, eval_C, inv_mul_eq_div]
  rw [hev, roundSphereVolume_div_succ hd,
    eval_gegenbauerPoly_div_eval_one_eq_laplace_integral hlam l hx,
    show ((d : ℝ) - 2) / 2 - 1 = ((d : ℝ) - 4) / 2 by ring]

/-- Real-part Laplace integral representation of `sphericalGegenbauerPoly ℝ d l` on `[-1, 1]` for
`3 ≤ d` in terms of `TauCeti.roundSphereVolume`. -/
theorem eval_sphericalGegenbauerPoly_eq_roundSphereVolume_re_laplace_integral {d : ℕ} (hd : 3 ≤ d)
    (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (sphericalGegenbauerPoly ℝ d l).eval x =
      (TauCeti.roundSphereVolume (d - 3) / TauCeti.roundSphereVolume (d - 2)) *
        ∫ s in (-1 : ℝ)..1,
          (((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l).re *
            (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2) := by
  have hlam : 0 < ((d : ℝ) - 2) / 2 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hev : (sphericalGegenbauerPoly ℝ d l).eval x =
      (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) l).eval x /
        (gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) l).eval 1 := by
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hd l, eval_mul, eval_C, inv_mul_eq_div]
  rw [hev, roundSphereVolume_div_succ hd,
    eval_gegenbauerPoly_div_eval_one_eq_re_laplace_integral hlam l hx,
    show ((d : ℝ) - 2) / 2 - 1 = ((d : ℝ) - 4) / 2 by ring]

/-- Three-dimensional bridge: over any characteristic-zero field `K`,
`sphericalGegenbauerPoly K 3 l = (legendre l).map (algebraMap ℚ K)`. -/
theorem sphericalGegenbauerPoly_three_dim_eq_map_legendre (K : Type*) [Field K] [CharZero K]
    (l : ℕ) :
    sphericalGegenbauerPoly K 3 l = (legendre l).map (algebraMap ℚ K) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    match l with
    | 0 | 1 => simp
    | k + 2 =>
      rw [sphericalGegenbauerPoly_add_two, ih (k + 1) (by omega), ih k (by omega),
        map_legendre_add_two_div]
      simp only [Nat.cast_ofNat, show (k : K) + 3 - 1 = (k : K) + 2 by ring]

/-- Real evaluation of `PaperLib.Polynomial.legendre l` agrees with `sphericalGegenbauerPoly ℝ 3 l`.
-/
theorem aeval_legendre_eq_eval_sphericalGegenbauerPoly (l : ℕ) (x : ℝ) :
    aeval x (legendre l) = (sphericalGegenbauerPoly ℝ 3 l).eval x := by
  rw [sphericalGegenbauerPoly_three_dim_eq_map_legendre ℝ l, eval_map, aeval_def]

/-- **Laplace's algebraic integral representation of classical Legendre polynomials**:
for `l : ℕ` and `x ∈ [-1, 1]`,
`P_l(x) = (1 / π) * ∫ s in -1..1, (x + I * s * √(1 - x²)) ^ l * (1 - s²) ^ (-1 / 2)`. -/
theorem eval_legendre_eq_laplace_integral (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((aeval x (legendre l) : ℝ) : ℂ) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          ((x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ l *
            (((1 - s ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hpre : TauCeti.roundSphereVolume (3 - 3) / TauCeti.roundSphereVolume (3 - 2) =
      1 / Real.pi := by
    rw [roundSphereVolume_div_succ (by omega : 3 ≤ 3),
      show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
      ← sq, Real.sq_sqrt Real.pi_pos.le]
  rw [aeval_legendre_eq_eval_sphericalGegenbauerPoly,
    eval_sphericalGegenbauerPoly_eq_roundSphereVolume_laplace_integral (by omega : 3 ≤ 3) l hx,
    hpre, show (((3 : ℕ) : ℝ) - 4) / 2 = -1 / 2 by norm_num]

/-- **Laplace's classical trigonometric integral representation of Legendre polynomials**:
for `l : ℕ` and `x ∈ [-1, 1]`,
`P_l(x) = (1 / π) * ∫ φ in 0..π, (x + I * √(1 - x²) * cos φ) ^ l`. -/
theorem eval_legendre_eq_trig_laplace_integral (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((aeval x (legendre l) : ℝ) : ℂ) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..Real.pi,
          ((x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.cos φ : ℂ)) ^ l := by
  have hev : aeval x (legendre l) =
      (gegenbauerPoly ℝ (1 / 2) l).eval x / (gegenbauerPoly ℝ (1 / 2) l).eval 1 := by
    rw [aeval_legendre_eq_eval_sphericalGegenbauerPoly,
      sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ (by omega : 3 ≤ 3) l,
      show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num, eval_mul, eval_C, inv_mul_eq_div]
  have hpre : Real.Gamma (1 / 2 + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (1 / 2)) =
      1 / Real.pi := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
      ← sq, Real.sq_sqrt Real.pi_pos.le]
  rw [hev, eval_gegenbauerPoly_div_eval_one_eq_trig_laplace_integral
    (by norm_num : (0 : ℝ) < 1 / 2) l hx, hpre]
  simp

/-- Uniform bound `|(sphericalGegenbauerPoly ℝ d l).eval x| ≤ 1` for all `2 ≤ d`, `l : ℕ`, and
`x ∈ [-1, 1]`. -/
theorem abs_eval_sphericalGegenbauerPoly_le_one {d : ℕ} (hd : 2 ≤ d) (l : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(sphericalGegenbauerPoly ℝ d l).eval x| ≤ 1 := by
  by_cases hd2 : d = 2
  · subst hd2
    rw [sphericalGegenbauerPoly_two_dim_eq_chebyshevT, ← Real.cos_arccos hx.1 hx.2,
      Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  · have hd3 : 3 ≤ d := by omega
    have hlam : 0 < ((d : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hexp : ((d : ℝ) - 4) / 2 = ((d : ℝ) - 2) / 2 - 1 := by ring
    let c : ℝ := TauCeti.roundSphereVolume (d - 3) / TauCeti.roundSphereVolume (d - 2)
    have hc_pos : 0 < c :=
      div_pos (TauCeti.roundSphereVolume_pos _) (TauCeti.roundSphereVolume_pos _)
    have h0 := eval_sphericalGegenbauerPoly_eq_roundSphereVolume_re_laplace_integral hd3 0 hx
    simp only [sphericalGegenbauerPoly_zero, eval_one, pow_zero, Complex.one_re, one_mul] at h0
    rw [eval_sphericalGegenbauerPoly_eq_roundSphereVolume_re_laplace_integral hd3 l hx,
      abs_mul, abs_of_pos hc_pos]
    conv_rhs => rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) ?_ ?_ fun s hs ↦ ?_
    · rw [hexp]; exact (intervalIntegrable_re_laplaceGegenbauer hlam x l).abs
    · rw [hexp]; exact intervalIntegrable_one_sub_sq_rpow hlam
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hw : 0 ≤ (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2) := Real.rpow_nonneg hs2 _
      set z : ℂ := (x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
      have hznorm_sq : ‖z‖ ^ 2 ≤ 1 := by
        have hnsq : Complex.normSq z = x ^ 2 + (s * Real.sqrt (1 - x ^ 2)) ^ 2 := by
          rw [show z = (x : ℂ) + ((s * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * Complex.I by
            dsimp only [z]; push_cast; ring]
          exact Complex.normSq_add_mul_I x (s * Real.sqrt (1 - x ^ 2))
        rw [← Complex.normSq_eq_norm_sq, hnsq, mul_pow, Real.sq_sqrt hx2]
        nlinarith [mul_nonneg hs2 hx2]
      have hznorm : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
      have hzre : |(z ^ l).re| ≤ 1 :=
        (Complex.abs_re_le_norm (z ^ l)).trans
          ((norm_pow z l).le.trans (pow_le_one₀ (norm_nonneg z) hznorm))
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_of_le_one_left hw hzre

/-- Domain-sharpness witness: at `d = 3`, `l = 2`, and `x = 2 ∉ [-1, 1]`, evaluating the literal
Laplace integral with the nonnegative real square root gives `4`, whereas
`(sphericalGegenbauerPoly ℝ 3 2).eval 2 = 11 / 2`. -/
theorem eval_sphericalGegenbauerPoly_three_two_two_ne_laplace :
    (((sphericalGegenbauerPoly ℝ 3 2).eval 2 : ℝ) : ℂ) ≠
      ((TauCeti.roundSphereVolume (3 - 3) / TauCeti.roundSphereVolume (3 - 2) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          (((2 : ℝ) : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - (2 : ℝ) ^ 2) : ℂ)) ^ 2 *
            (((1 - s ^ 2) ^ ((((3 : ℕ) : ℝ) - 4) / 2) : ℝ) : ℂ) := by
  have hlhs : (sphericalGegenbauerPoly ℝ 3 2).eval 2 = 11 / 2 := by
    rw [sphericalGegenbauerPoly_three_two]; norm_num
  have hsqrt : Real.sqrt (1 - (2 : ℝ) ^ 2) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have h0 := eval_sphericalGegenbauerPoly_eq_roundSphereVolume_laplace_integral
    (by omega : 3 ≤ 3) 0 (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  simp only [sphericalGegenbauerPoly_zero, eval_one, Complex.ofReal_one, pow_zero, one_mul] at h0
  rw [hlhs]
  simp_rw [hsqrt, Complex.ofReal_zero, mul_zero, add_zero]
  have hrhs : ((TauCeti.roundSphereVolume (3 - 3) / TauCeti.roundSphereVolume (3 - 2) : ℝ) : ℂ) *
        ∫ s in (-1 : ℝ)..1,
          ((2 : ℝ) : ℂ) ^ 2 * (((1 - s ^ 2) ^ ((((3 : ℕ) : ℝ) - 4) / 2) : ℝ) : ℂ) = 4 := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm _ (((2 : ℝ) : ℂ) ^ 2), mul_assoc, ← h0]
    norm_num
  rw [hrhs]
  norm_num

end SphericalAndLegendreLaplace

end Polynomial
