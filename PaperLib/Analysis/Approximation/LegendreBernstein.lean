module

public import PaperLib.Analysis.Approximation.LegendreProjection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Antonov--Kholshevnikov / Lorch Legendre--Bernstein Inequality

Establishes the sharpened Bernstein-type inequality for classical Legendre polynomials `P_n` on
`(-1, 1)` (Antonov and Kholshevnikov 1981; Lorch 1983) via the Sonine--Pólya Lyapunov energy and
Wallis' product, together with its trigonometric form on `(0, π)`, the uniform interior bound for
`L^2([0, 1])`-orthonormal shifted Legendre polynomials `Polynomial.shiftedLegendreOrthonormal` on
`(0, 1)`, together with boundary-divergence and midpoint-sharpness results.

## Main declarations

* `Polynomial.legendreSonineEnergy`, `Polynomial.legendreSonineEnergy_neg`,
  `Polynomial.hasDerivAt_legendreSonineEnergy`, `Polynomial.antitoneOn_legendreSonineEnergy`,
  `Polynomial.legendreSonineEnergy_zero_lt`.
* `Polynomial.sqrt_one_sub_sq_mul_legendre_eval_sq_lt`,
  `Polynomial.abs_legendre_eval_lt_antonovKholshevnikov`,
  `Polynomial.abs_legendre_eval_cos_lt_antonovKholshevnikov`.
* `Polynomial.shiftedLegendreOrthonormal_sq_lt`, `Polynomial.abs_shiftedLegendreOrthonormal_lt`.
* `Polynomial.tendsto_shiftedLegendreOrthonormal_one`,
  `Polynomial.tendsto_mul_legendre_even_zero_sq`,
  `Polynomial.tendsto_shiftedLegendreOrthonormal_even_one_half_sq`.

## References

* Stjepan Salatovic, Sebastian Krumscheid, Florian Wittemann, Luise Kärger, *Reliable
  Uncertainty Quantification for Fiber Orientation in Composite Molding Processes using
  Multilevel Polynomial Surrogates*, arXiv:2412.08459 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set
open scoped Real Topology

namespace Polynomial

-- ## Sonine--Pólya Lyapunov energy

/-- Sonine--Pólya Lyapunov energy associated with `Polynomial.legendre n` on `(-1, 1)`. -/
def legendreSonineEnergy (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 2) *
    (((legendre n).eval t) ^ 2 +
      (t * (legendre n).eval t - 2 * (1 - t ^ 2) * (derivative (legendre n)).eval t) ^ 2 /
        ((2 * (n : ℝ) + 1) ^ 2 * (1 - t ^ 2) + 1))

/-- Definitional unfolding of `Polynomial.legendreSonineEnergy`. -/
lemma legendreSonineEnergy_def (n : ℕ) :
    legendreSonineEnergy n = fun t ↦
      Real.sqrt (1 - t ^ 2) *
        (((legendre n).eval t) ^ 2 +
          (t * (legendre n).eval t - 2 * (1 - t ^ 2) * (derivative (legendre n)).eval t) ^ 2 /
            ((2 * (n : ℝ) + 1) ^ 2 * (1 - t ^ 2) + 1)) := by rfl

/-- Evaluation formula for `Polynomial.legendreSonineEnergy`. -/
lemma legendreSonineEnergy_apply (n : ℕ) (t : ℝ) :
    legendreSonineEnergy n t =
      Real.sqrt (1 - t ^ 2) *
        (((legendre n).eval t) ^ 2 +
          (t * (legendre n).eval t - 2 * (1 - t ^ 2) * (derivative (legendre n)).eval t) ^ 2 /
            ((2 * (n : ℝ) + 1) ^ 2 * (1 - t ^ 2) + 1)) := by rfl

private lemma derivative_legendre_eval_neg (n : ℕ) (t : ℝ) :
    (derivative (legendre n)).eval (-t) =
      -((-1 : ℝ) ^ n * (derivative (legendre n)).eval t) := by
  have h := congr_arg (eval t) (iterate_derivative_legendre_comp_neg n 1)
  simp only [Function.iterate_one, eval_comp, eval_neg, eval_X, eval_mul, eval_C] at h
  rw [h, pow_succ, mul_neg_one]; ring

/-- Evenness of `Polynomial.legendreSonineEnergy`. -/
theorem legendreSonineEnergy_neg (n : ℕ) (t : ℝ) :
    legendreSonineEnergy n (-t) = legendreSonineEnergy n t := by
  simp only [legendreSonineEnergy_apply, neg_sq, legendre_eval_neg, derivative_legendre_eval_neg]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : ((-1 : ℝ) ^ n * (legendre n).eval t) ^ 2 = ((legendre n).eval t) ^ 2 := by
    rw [mul_pow, hsq, one_mul]
  have h2 : (-t * ((-1 : ℝ) ^ n * (legendre n).eval t) -
      2 * (1 - t ^ 2) * -((-1 : ℝ) ^ n * (derivative (legendre n)).eval t)) ^ 2 =
      (t * (legendre n).eval t - 2 * (1 - t ^ 2) * (derivative (legendre n)).eval t) ^ 2 := by
    rw [show -t * ((-1 : ℝ) ^ n * (legendre n).eval t) -
        2 * (1 - t ^ 2) * -((-1 : ℝ) ^ n * (derivative (legendre n)).eval t) =
        -((-1 : ℝ) ^ n) *
          (t * (legendre n).eval t - 2 * (1 - t ^ 2) * (derivative (legendre n)).eval t) by ring,
      mul_pow, neg_sq, hsq, one_mul]
  rw [h1, h2]

private lemma one_sub_sq_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]

private lemma sonine_denom_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ 1 - t ^ 2) :
    0 < (2 * (n : ℝ) + 1) ^ 2 * (1 - t ^ 2) + 1 :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) ht) zero_lt_one

/-- Lower bound of the Sonine--Pólya energy by `√(1 - t^2) * P_n(t)^2` on `(-1, 1)`. -/
theorem sqrt_one_sub_sq_mul_legendre_eval_sq_le_legendreSonineEnergy (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.sqrt (1 - t ^ 2) * ((legendre n).eval t) ^ 2 ≤ legendreSonineEnergy n t := by
  rw [legendreSonineEnergy_apply]
  have hd := sonine_denom_pos n (one_sub_sq_pos_of_mem_Ioo ht).le
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hd.le))
    (Real.sqrt_nonneg _)

/-- Derivative of `Polynomial.legendreSonineEnergy n` on `(-1, 1)`. -/
theorem hasDerivAt_legendreSonineEnergy (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (legendreSonineEnergy n)
      (-2 * t * (t * (legendre n).eval t -
          2 * (1 - t ^ 2) * (derivative (legendre n)).eval t) ^ 2 /
        (Real.sqrt (1 - t ^ 2) * ((2 * (n : ℝ) + 1) ^ 2 * (1 - t ^ 2) + 1) ^ 2)) t := by
  let P := legendre n; let P' := derivative P; let P'' := derivative P'
  let s : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  let y : ℝ → ℝ := fun x ↦ P.eval x; let y' : ℝ → ℝ := fun x ↦ P'.eval x
  let A : ℝ := (2 * (n : ℝ) + 1) ^ 2; let D : ℝ → ℝ := fun x ↦ A * s x + 1
  let B : ℝ → ℝ := fun x ↦ x * y x - 2 * s x * y' x
  let Q : ℝ → ℝ := fun x ↦ (y x) ^ 2 + (B x) ^ 2 / D x
  have hs_pos : 0 < s t := one_sub_sq_pos_of_mem_Ioo ht
  have hsqrt_pos : 0 < Real.sqrt (s t) := Real.sqrt_pos.mpr hs_pos
  have hD_pos : 0 < D t := sonine_denom_pos n hs_pos.le
  have hs_d : HasDerivAt s (-2 * t) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv
      (show (0 : ℝ) - 2 * t ^ (2 - 1) = -2 * t by ring)
  have hy_d : HasDerivAt y (y' t) t := P.hasDerivAt t
  have hy'_d : HasDerivAt y' (P''.eval t) t := P'.hasDerivAt t
  have hsqrt_d : HasDerivAt (fun x ↦ Real.sqrt (s x)) (-t / Real.sqrt (s t)) t :=
    (hs_d.sqrt hs_pos.ne').congr_deriv (by field_simp [hsqrt_pos.ne'])
  have hD_d : HasDerivAt D (-2 * A * t) t :=
    ((hs_d.const_mul A).add (hasDerivAt_const t (1 : ℝ))).congr_deriv
      (show A * (-2 * t) + 0 = -2 * A * t by ring)
  have hB_deriv_val : HasDerivAt B (y t + 5 * t * y' t - 2 * s t * P''.eval t) t := by
    have h2 : HasDerivAt (fun x ↦ 2 * s x * y' x)
        (2 * (-2 * t) * y' t + 2 * s t * P''.eval t) t := by
      simpa only [mul_assoc] using (hs_d.const_mul (2 : ℝ)).fun_mul hy'_d
    exact (((hasDerivAt_id' t).fun_mul hy_d).fun_sub h2).congr_deriv (by ring)
  have hode : s t * P''.eval t = 2 * t * y' t - (n : ℝ) * ((n : ℝ) + 1) * y t := by
    have h := congr_arg (eval t) (legendre_ode n)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h
    dsimp only [s, y, y', P', P'', P]; linear_combination h
  let B' : ℝ := ((A + 1) / 2) * y t + t * y' t
  have hB_d : HasDerivAt B B' t := by
    refine hB_deriv_val.congr_deriv ?_; dsimp only [B']
    rw [show (A + 1) / 2 = 2 * (n : ℝ) * ((n : ℝ) + 1) + 1 by dsimp only [A]; ring]
    linear_combination -2 * hode
  have hQ_d : HasDerivAt Q
      (2 * y t * y' t + (2 * B t * B' * D t - (B t) ^ 2 * (-2 * A * t)) / (D t) ^ 2) t := by
    have hysq : HasDerivAt (fun x ↦ (y x) ^ 2) (2 * y t * y' t) t :=
      (hy_d.pow 2).congr_deriv (show (2 : ℕ) * (y t) ^ (2 - 1) * y' t = 2 * y t * y' t by ring)
    have hBsq : HasDerivAt (fun x ↦ (B x) ^ 2) (2 * B t * B') t :=
      (hB_d.pow 2).congr_deriv (show (2 : ℕ) * (B t) ^ (2 - 1) * B' = 2 * B t * B' by ring)
    exact hysq.add (hBsq.div hD_d hD_pos.ne')
  have hE_d : HasDerivAt (legendreSonineEnergy n)
      ((-t / Real.sqrt (s t)) * Q t +
        Real.sqrt (s t) *
          (2 * y t * y' t + (2 * B t * B' * D t - (B t) ^ 2 * (-2 * A * t)) / (D t) ^ 2)) t := by
    simpa only [show (fun x ↦ Real.sqrt (s x) * Q x) = legendreSonineEnergy n from rfl] using
      hsqrt_d.fun_mul hQ_d
  refine hE_d.congr_deriv ?_
  have hsqrt_sq : Real.sqrt (s t) * Real.sqrt (s t) = s t := Real.mul_self_sqrt hs_pos.le
  have h2sy' : 2 * s t * y' t = t * y t - B t := by dsimp only [B]; ring
  have h2sB' : 2 * s t * B' = D t * y t - t * B t := by
    have hs_t2 : s t + t ^ 2 = 1 := by dsimp only [s]; ring
    dsimp only [B', D]
    linear_combination y t * hs_t2 + t * h2sy'
  have hQ_mul : (D t) ^ 2 * Q t = (D t) ^ 2 * (y t) ^ 2 + D t * (B t) ^ 2 := by
    dsimp only [Q]; field_simp [hD_pos.ne']
  set R := 2 * y t * y' t + (2 * B t * B' * D t - (B t) ^ 2 * (-2 * A * t)) / (D t) ^ 2
  have hR : (D t) ^ 2 * R =
      2 * y t * y' t * (D t) ^ 2 + (2 * B t * B' * D t - (B t) ^ 2 * (-2 * A * t)) := by
    dsimp only [R]; field_simp [hD_pos.ne']
  have hnum : -t * ((D t) ^ 2 * Q t) + s t * ((D t) ^ 2 * R) = -2 * t * (B t) ^ 2 := by
    have hD_sub : A * s t - D t = -1 := by dsimp only [D]; ring
    rw [hQ_mul, hR]
    linear_combination (D t) ^ 2 * y t * h2sy' + B t * D t * h2sB' + 2 * t * (B t) ^ 2 * hD_sub
  have hclear : (Real.sqrt (s t) * (D t) ^ 2) *
      ((-t / Real.sqrt (s t)) * Q t + Real.sqrt (s t) * R) = -2 * t * (B t) ^ 2 := by
    have h1 : (Real.sqrt (s t) * (D t) ^ 2) * (-t / Real.sqrt (s t) * Q t) =
        -t * ((D t) ^ 2 * Q t) := by field_simp [hsqrt_pos.ne']
    rw [mul_add, h1, show (Real.sqrt (s t) * (D t) ^ 2) * (Real.sqrt (s t) * R) =
      (Real.sqrt (s t) * Real.sqrt (s t)) * ((D t) ^ 2 * R) by ring, hsqrt_sq, hnum]
  exact eq_div_iff (mul_ne_zero hsqrt_pos.ne' (pow_ne_zero 2 hD_pos.ne')) |>.mpr
    (by rw [mul_comm]; exact hclear)

private lemma continuousOn_legendreSonineEnergy (n : ℕ) :
    ContinuousOn (legendreSonineEnergy n) (Set.Ico (0 : ℝ) 1) := by
  rw [legendreSonineEnergy_def]
  have hp := Polynomial.continuous (p := legendre n)
  have hp' := Polynomial.continuous (p := derivative (legendre n))
  refine (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) _).mul
    ((hp.pow 2).continuousOn.add <| ContinuousOn.div
      ((((continuous_id.mul hp).sub ((continuous_const.mul
        (continuous_const.sub (continuous_id.pow 2))).mul hp')).pow 2).continuousOn)
      (by fun_prop) fun t ht ↦ (sonine_denom_pos n (by nlinarith [ht.1, ht.2])).ne')

/-- The Sonine--Pólya energy `legendreSonineEnergy n` is antitone on `[0, 1)`. -/
theorem antitoneOn_legendreSonineEnergy (n : ℕ) :
    AntitoneOn (legendreSonineEnergy n) (Set.Ico (0 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) (continuousOn_legendreSonineEnergy n)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ico] at ht
    exact (hasDerivAt_legendreSonineEnergy n ⟨by linarith [ht.1], ht.2⟩).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ico] at ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [(hasDerivAt_legendreSonineEnergy n ht').deriv]
    have hs : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo ht')
    have hd : 0 < ((2 * (n : ℝ) + 1) ^ 2 * (1 - t ^ 2) + 1) ^ 2 :=
      pow_pos (sonine_denom_pos n (one_sub_sq_pos_of_mem_Ioo ht').le) 2
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos hs hd).le
    have hsq : 0 ≤ (t * (legendre n).eval t -
        2 * (1 - t ^ 2) * (derivative (legendre n)).eval t) ^ 2 := sq_nonneg _
    nlinarith [ht.1]

/-- Global maximum principle on `(-1, 1)`:
`legendreSonineEnergy n t ≤ legendreSonineEnergy n 0`. -/
theorem legendreSonineEnergy_le_zero (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    legendreSonineEnergy n t ≤ legendreSonineEnergy n 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  rcases le_total 0 t with ht0 | ht0
  · exact (antitoneOn_legendreSonineEnergy n) h0 ⟨ht0, ht.2⟩ ht0
  · rw [← legendreSonineEnergy_neg n t]
    exact (antitoneOn_legendreSonineEnergy n) h0 ⟨by linarith, by linarith [ht.1]⟩ (by linarith)

-- ## Exact value at 0 and Wallis product bound

private lemma legendre_odd_zero (k : ℕ) : (legendre (2 * k + 1)).eval 0 = 0 := by
  have h := legendre_eval_neg (2 * k + 1) 0
  rw [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at h
  linarith

private lemma derivative_legendre_even_zero (k : ℕ) :
    (derivative (legendre (2 * k))).eval 0 = 0 := by
  have h := derivative_legendre_eval_neg (2 * k) 0
  rw [neg_zero, pow_mul, neg_one_sq, one_pow, one_mul] at h; linarith

private lemma iterate_derivative_two_legendre_zero (m : ℕ) :
    (derivative^[2] (legendre m)).eval 0 = -((m : ℝ) * ((m : ℝ) + 1)) * (legendre m).eval 0 := by
  have h := congr_arg (eval (0 : ℝ)) (legendre_ode m)
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C, eval_zero,
    sq, mul_zero, sub_zero, one_mul, zero_mul] at h
  linarith

private lemma derivative_legendre_succ_two_zero (m : ℕ) :
    (derivative (legendre (m + 2))).eval 0 - (derivative (legendre m)).eval 0 =
      (2 * (m : ℝ) + 3) * (legendre (m + 1)).eval 0 := by
  simpa only [eval_sub, eval_mul, eval_C] using
    congr_arg (eval (0 : ℝ)) (derivative_legendre_succ_two_sub m)

private lemma iterate_derivative_two_legendre_succ_two_zero (m : ℕ) :
    (derivative^[2] (legendre (m + 2))).eval 0 - (derivative^[2] (legendre m)).eval 0 =
      (2 * (m : ℝ) + 3) * (derivative (legendre (m + 1))).eval 0 := by
  have h := congr_arg (fun p ↦ (derivative p).eval (0 : ℝ)) (derivative_legendre_succ_two_sub m)
  simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at h
  rwa [Function.iterate_succ_apply' derivative 1, Function.iterate_one,
    Function.iterate_succ_apply' derivative 1, Function.iterate_one]

private lemma legendre_even_and_deriv_odd_zero (k : ℕ) :
    (derivative (legendre (2 * k + 1))).eval 0 = (2 * (k : ℝ) + 1) * (legendre (2 * k)).eval 0 ∧
      (2 * (k : ℝ) + 2) * (legendre (2 * k + 2)).eval 0 =
        -(2 * (k : ℝ) + 1) * (legendre (2 * k)).eval 0 := by
  induction k with
  | zero =>
    have h0 : (legendre 0).eval 0 = 1 := by simp
    have h2 : (legendre 2).eval 0 = -(1 / 2 : ℝ) := by rw [legendre_two]; simp
    refine ⟨by simp, ?_⟩
    rw [show 2 * 0 + 2 = 2 by rfl, show 2 * 0 = 0 by rfl, h0, h2]; norm_num
  | @succ k ih =>
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by ring
    have h2k3 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    have h2k4 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by ring
    have hd3 := derivative_legendre_succ_two_zero (2 * k + 1)
    rw [← h2k3, ← h2k2] at hd3
    have hd3' : (derivative (legendre (2 * (k + 1) + 1))).eval 0 =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (legendre (2 * (k + 1))).eval 0 := by
      rw [h2k2] at hd3 ⊢; push_cast at ih hd3 ⊢; linarith [ih.1, ih.2, hd3]
    refine ⟨hd3', ?_⟩
    have hd4 := iterate_derivative_two_legendre_succ_two_zero (2 * k + 2)
    rw [iterate_derivative_two_legendre_zero, iterate_derivative_two_legendre_zero, ← h2k4,
      show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, hd3'] at hd4
    rw [h2k2] at hd4 ⊢
    have hne : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
    push_cast at hd4 ⊢
    have hmul : (2 * (k : ℝ) + 5) *
        ((2 * ((k : ℝ) + 1) + 2) * (legendre (2 * k + 2 + 2)).eval 0 +
          (2 * ((k : ℝ) + 1) + 1) * (legendre (2 * k + 2)).eval 0) = 0 := by
      linear_combination -hd4
    rcases mul_eq_zero.mp hmul with h5 | heq <;> [exact absurd h5 hne; linarith]

private lemma legendre_even_succ_zero_sq (k : ℕ) :
    ((legendre (2 * (k + 1))).eval 0) ^ 2 =
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * ((legendre (2 * k)).eval 0) ^ 2 := by
  have h := (legendre_even_and_deriv_odd_zero k).2
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  rw [show (legendre (2 * k + 2)).eval 0 =
      -((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (legendre (2 * k)).eval 0 by
    field_simp [hne]; linarith, mul_pow, neg_sq]

private lemma wallis_mul_legendre_even_zero_sq (k : ℕ) :
    Real.Wallis.W k * ((2 * (k : ℝ) + 1) * ((legendre (2 * k)).eval 0) ^ 2) = 1 := by
  induction k with
  | zero => simp [Real.Wallis.W]
  | succ k ih =>
    rw [Real.Wallis.W_succ, legendre_even_succ_zero_sq]
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    refine Eq.trans ?_ ih
    push_cast; field_simp [h1, h2, h3]; ring

private lemma legendre_even_zero_sq_pos (k : ℕ) : 0 < ((legendre (2 * k)).eval 0) ^ 2 := by
  have h := wallis_mul_legendre_even_zero_sq k
  by_contra hle
  have hnn : ((legendre (2 * k)).eval 0) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
  rw [hnn, mul_zero, mul_zero] at h; norm_num at h

private def wallisEvenRatio (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1 / 2) * ((legendre (2 * k)).eval 0) ^ 2

private lemma strictMono_wallisEvenRatio : StrictMono wallisEvenRatio := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  dsimp only [wallisEvenRatio]; rw [legendre_even_succ_zero_sq]
  have hpos := legendre_even_zero_sq_pos k
  have h2 : (0 : ℝ) < 2 * (2 * (k : ℝ) + 2) ^ 2 := by positivity
  have hleft : (2 * (k : ℝ) + 1 / 2) * ((legendre (2 * k)).eval 0) ^ 2 =
      ((4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 * ((legendre (2 * k)).eval 0) ^ 2) /
        (2 * (2 * (k : ℝ) + 2) ^ 2) := by field_simp [h2.ne']; ring
  have hright : (2 * ((k + 1 : ℕ) : ℝ) + 1 / 2) *
        (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * ((legendre (2 * k)).eval 0) ^ 2) =
      ((4 * (k : ℝ) + 5) * (2 * (k : ℝ) + 1) ^ 2 * ((legendre (2 * k)).eval 0) ^ 2) /
        (2 * (2 * (k : ℝ) + 2) ^ 2) := by
    have h2' : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp [h2.ne', h2']; ring
  rw [hleft, hright, div_lt_div_iff_of_pos_right h2]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg (k : ℝ)]) hpos

private lemma tendsto_wallisEvenRatio :
    Tendsto wallisEvenRatio atTop (𝓝 (2 / Real.pi)) := by
  have hW : Tendsto (fun k ↦ (Real.Wallis.W k)⁻¹) atTop (𝓝 ((Real.pi / 2)⁻¹)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  have hlin : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      |>.atTop_add tendsto_const_nhds
  have hfrac : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) atTop (𝓝 1) := by
    rw [show (fun k : ℕ ↦ (2 * (k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) =
        fun k : ℕ ↦ 1 - (1 / 2 : ℝ) / (2 * (k : ℝ) + 1) by
      ext k; have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]; ring]
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlin)
  have hprod := hfrac.mul hW
  have hfun : (fun k : ℕ ↦
      ((2 * (k : ℝ) + 1 / 2) / (2 * (k : ℝ) + 1)) * (Real.Wallis.W k)⁻¹) = wallisEvenRatio := by
    ext k
    have h := wallis_mul_legendre_even_zero_sq k
    have hWpos : Real.Wallis.W k ≠ 0 := (Real.Wallis.W_pos k).ne'
    have hinv : (Real.Wallis.W k)⁻¹ = (2 * (k : ℝ) + 1) * ((legendre (2 * k)).eval 0) ^ 2 := by
      field_simp [hWpos]; linarith
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [hinv, wallisEvenRatio]; field_simp [hk]
  rwa [hfun, one_mul, inv_div] at hprod

private lemma wallisEvenRatio_lt_two_div_pi (k : ℕ) :
    wallisEvenRatio k < 2 / Real.pi :=
  (strictMono_wallisEvenRatio (Nat.lt_succ_self k)).trans_le <|
    ge_of_tendsto tendsto_wallisEvenRatio
      (eventually_ge_atTop (k + 1) |>.mono fun _ hm ↦ strictMono_wallisEvenRatio.monotone hm)

private lemma legendreSonineEnergy_even_zero (k : ℕ) :
    legendreSonineEnergy (2 * k) 0 = ((legendre (2 * k)).eval 0) ^ 2 := by
  rw [legendreSonineEnergy_apply, derivative_legendre_even_zero]; simp

private lemma legendreSonineEnergy_odd_zero (k : ℕ) :
    legendreSonineEnergy (2 * k + 1) 0 =
      4 * ((2 * (k : ℝ) + 1) * (legendre (2 * k)).eval 0) ^ 2 /
        ((4 * (k : ℝ) + 3) ^ 2 + 1) := by
  rw [legendreSonineEnergy_apply, legendre_odd_zero, (legendre_even_and_deriv_odd_zero k).1]
  push_cast
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
    zero_sub, neg_sq, zero_add, Real.sqrt_one, one_mul]
  ring_nf

/-- Sharp bound at `t = 0`: `legendreSonineEnergy n 0 < 2 / (π * (n + 1 / 2))`. -/
theorem legendreSonineEnergy_zero_lt (n : ℕ) :
    legendreSonineEnergy n 0 < 2 / (Real.pi * ((n : ℝ) + 1 / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  rw [lt_div_iff₀ (mul_pos Real.pi_pos hn_pos), mul_comm Real.pi, ← mul_assoc,
    ← lt_div_iff₀ Real.pi_pos]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [legendreSonineEnergy_even_zero]
    have hev := wallisEvenRatio_lt_two_div_pi k
    dsimp only [wallisEvenRatio] at hev; push_cast; linarith
  · rw [legendreSonineEnergy_odd_zero]
    have hlt_pi := wallisEvenRatio_lt_two_div_pi (k + 1)
    have hd1 : (0 : ℝ) < 8 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 5 := by positivity
    have hd2 : (0 : ℝ) < 8 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + 8 := by positivity
    have hsucc : wallisEvenRatio (k + 1) =
        ((4 * (k : ℝ) + 5) / (8 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + 8)) *
          ((2 * (k : ℝ) + 1) ^ 2 * ((legendre (2 * k)).eval 0) ^ 2) := by
      dsimp only [wallisEvenRatio]; rw [legendre_even_succ_zero_sq]
      have hd2' : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hd2.ne', hd2']; ring
    have hcmp : (4 * (k : ℝ) + 3) / (8 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 5) <
        (4 * (k : ℝ) + 5) / (8 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + 8) := by
      rw [div_lt_div_iff₀ hd1 hd2]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [sq_nonneg (k : ℝ)]
    have hleft : 4 * ((2 * (k : ℝ) + 1) * (legendre (2 * k)).eval 0) ^ 2 /
          ((4 * (k : ℝ) + 3) ^ 2 + 1) * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) =
        ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 5)) *
          ((2 * (k : ℝ) + 1) ^ 2 * ((legendre (2 * k)).eval 0) ^ 2) := by
      rw [show ((2 * k + 1 : ℕ) : ℝ) + 1 / 2 = (4 * (k : ℝ) + 3) / 2 by push_cast; ring]
      field_simp [hd1.ne']; ring
    have hpos : 0 < (2 * (k : ℝ) + 1) ^ 2 * ((legendre (2 * k)).eval 0) ^ 2 :=
      mul_pos (by positivity) (legendre_even_zero_sq_pos k)
    have hmid : 4 * ((2 * (k : ℝ) + 1) * (legendre (2 * k)).eval 0) ^ 2 /
          ((4 * (k : ℝ) + 3) ^ 2 + 1) * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) <
        wallisEvenRatio (k + 1) := by rw [hleft, hsucc]; exact mul_lt_mul_of_pos_right hcmp hpos
    exact lt_trans hmid hlt_pi

-- ## Antonov--Kholshevnikov / Lorch Legendre--Bernstein inequalities

/-- Antonov--Kholshevnikov / Lorch weighted square bound for `Polynomial.legendre n` on
`(-1, 1)`: `√(1 - t^2) * P_n(t)^2 < 2 / (π * (n + 1 / 2))`. -/
theorem sqrt_one_sub_sq_mul_legendre_eval_sq_lt (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.sqrt (1 - t ^ 2) * ((legendre n).eval t) ^ 2 < 2 / (Real.pi * ((n : ℝ) + 1 / 2)) :=
  (sqrt_one_sub_sq_mul_legendre_eval_sq_le_legendreSonineEnergy n ht).trans_lt
    ((legendreSonineEnergy_le_zero n ht).trans_lt (legendreSonineEnergy_zero_lt n))

/-- Antonov--Kholshevnikov / Lorch pointwise absolute-value bound for `Polynomial.legendre n`
on `(-1, 1)`. -/
theorem abs_legendre_eval_lt_antonovKholshevnikov (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    |(legendre n).eval t| <
      Real.sqrt (2 / (Real.pi * ((n : ℝ) + 1 / 2) * Real.sqrt (1 - t ^ 2))) := by
  have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo ht)
  have hsq : ((legendre n).eval t) ^ 2 <
      2 / (Real.pi * ((n : ℝ) + 1 / 2) * Real.sqrt (1 - t ^ 2)) := by
    rw [div_mul_eq_div_div, lt_div_iff₀ hs_pos, mul_comm]
    exact sqrt_one_sub_sq_mul_legendre_eval_sq_lt n ht
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Trigonometric form of the Antonov--Kholshevnikov / Lorch bound on `θ ∈ (0, π)`. -/
theorem abs_legendre_eval_cos_lt_antonovKholshevnikov (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    |(legendre n).eval (Real.cos θ)| <
      Real.sqrt (2 / (Real.pi * ((n : ℝ) + 1 / 2) * Real.sin θ)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hcos_mem : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hsq : Real.cos θ ^ 2 < 1 := by
      have hsq_id := Real.sin_sq_add_cos_sq θ; nlinarith [sq_pos_of_pos hsin_pos]
    exact ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩
  have hsqrt_sin : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = (Real.sin θ) ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq hsin_pos.le]
  simpa only [hsqrt_sin] using abs_legendre_eval_lt_antonovKholshevnikov n hcos_mem

/-- Uniform interior squared bound for `Polynomial.shiftedLegendreOrthonormal` on `(0, 1)`. -/
theorem shiftedLegendreOrthonormal_sq_lt (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (shiftedLegendreOrthonormal n x) ^ 2 < (2 / Real.pi) / Real.sqrt (x * (1 - x)) := by
  have ht : 2 * x - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlt := sqrt_one_sub_sq_mul_legendre_eval_sq_lt n ht
  have hx_pos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hsqrt_rel : Real.sqrt (1 - (2 * x - 1) ^ 2) = 2 * Real.sqrt (x * (1 - x)) := by
    rw [show 1 - (2 * x - 1) ^ 2 = 2 ^ 2 * (x * (1 - x)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [shiftedLegendreOrthonormal_apply, mul_pow, Real.sq_sqrt (by positivity),
    show 2 * (n : ℝ) + 1 = 2 * ((n : ℝ) + 1 / 2) by ring, lt_div_iff₀ hx_pos]
  rw [hsqrt_rel, lt_div_iff₀ (mul_pos Real.pi_pos hn_pos)] at hlt
  have hdiv' : 2 * (Real.sqrt (x * (1 - x)) * ((n : ℝ) + 1 / 2) *
      ((legendre n).eval (2 * x - 1)) ^ 2) < 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith
  linarith

/-- Uniform interior absolute-value bound for `Polynomial.shiftedLegendreOrthonormal` on
`(0, 1)`. -/
theorem abs_shiftedLegendreOrthonormal_lt (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |shiftedLegendreOrthonormal n x| <
      (2 / Real.pi * (1 / Real.sqrt (x * (1 - x)))) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow,
    show 2 / Real.pi * (1 / Real.sqrt (x * (1 - x))) =
      (2 / Real.pi) / Real.sqrt (x * (1 - x)) by ring]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (shiftedLegendreOrthonormal_sq_lt n hx)

-- ## Endpoint divergence and asymptotic sharpness witnesses

/-- Boundary divergence at `x = 1`: `shiftedLegendreOrthonormal n 1 → +∞`, showing that
restriction to the open interval `(0, 1)` is essential. -/
theorem tendsto_shiftedLegendreOrthonormal_one :
    Tendsto (fun n : ℕ ↦ shiftedLegendreOrthonormal n 1) atTop atTop := by
  simp_rw [shiftedLegendreOrthonormal_one]
  have hlin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  exact Real.tendsto_sqrt_atTop.comp hlin

/-- Asymptotic sharpness of the Antonov--Kholshevnikov constant `2 / π` at `t = 0`:
`(2k + 1 / 2) * P_{2k}(0)^2 → 2 / π`. -/
theorem tendsto_mul_legendre_even_zero_sq :
    Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1 / 2) * ((legendre (2 * k)).eval 0) ^ 2)
      atTop (𝓝 (2 / Real.pi)) :=
  tendsto_wallisEvenRatio

/-- Asymptotic sharpness of the shifted orthonormal constant `2 / π` at `x = 1 / 2`:
`φ_{2k}(1 / 2)^2 → 4 / π = (2 / π) / √((1 / 2) * (1 - 1 / 2))`. -/
theorem tendsto_shiftedLegendreOrthonormal_even_one_half_sq :
    Tendsto (fun k : ℕ ↦ (shiftedLegendreOrthonormal (2 * k) (1 / 2 : ℝ)) ^ 2)
      atTop (𝓝 (4 / Real.pi)) := by
  have heq : (fun k : ℕ ↦ (shiftedLegendreOrthonormal (2 * k) (1 / 2 : ℝ)) ^ 2) =
      fun k : ℕ ↦ 2 * ((2 * (k : ℝ) + 1 / 2) * ((legendre (2 * k)).eval 0) ^ 2) := by
    ext k
    rw [shiftedLegendreOrthonormal_apply, mul_pow, Real.sq_sqrt (by positivity),
      show (2 : ℝ) * (1 / 2 : ℝ) - 1 = 0 by ring]
    push_cast; ring
  rw [heq, show (4 : ℝ) / Real.pi = 2 * (2 / Real.pi) by ring]
  exact tendsto_mul_legendre_even_zero_sq.const_mul 2

end Polynomial
