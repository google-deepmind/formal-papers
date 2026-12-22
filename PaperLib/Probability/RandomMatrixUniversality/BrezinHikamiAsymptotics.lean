module

public import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiCurve
public import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiKernel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Brézin–Hikami Steepest-Descent Asymptotics and Bulk Sine-Kernel Universality for `A + √t GUE(N)`

This module completes the deterministic Brézin–Hikami steepest-descent analysis for deformed GUE
ensembles `A + √t GUE(N)`:

* `bhAsympErr`: explicit deterministic bulk kernel error bound;
* `abs_bhKernelConj_rescaled_sub_sineKernel_le`: uniform convergence of the gauge-conjugated
  rescaled Brézin–Hikami kernel to Dyson's sine kernel via steepest-descent bounds along the
  Biane outer and inner staircase contours;
* `abs_det_le_of_entry_bound` and `abs_det_sub_det_le_of_entry_bound`: elementary determinant
  bounds and perturbation inequalities;
* `abs_integral_empiricalCorrelationSum_add_gue_sub_sine_le`: bulk `k`-point correlation
  convergence for ANY Hermitian `A` (without distinct-eigenvalue assumption, via diagonal
  spectral perturbation and dominated convergence);
* `integral_empiricalCorrelationSum_add_gue_le_of_nonneg`: nonnegativity moment corollary.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Explicit deterministic Brézin–Hikami error functional -/

/-- Explicit deterministic error bound for the rescaled Brézin–Hikami correlation kernel
relative to Dyson's bulk sine kernel. -/
def bhAsympErr (N : ℕ) (E t η₀ R_a ε_s : ℝ) : ℝ :=
  ε_s / (Real.pi * stdSemicircleDensity E) +
    ((10 : ℝ) ^ 8 / stdSemicircleDensity E) *
      (1 / Real.sqrt ((N : ℝ) * t) + (R_a + |E| + 9) * t / ((N : ℝ) ^ 2 * η₀ ^ 4))

/-- Definitional expansion of `ProbabilityTheory.bhAsympErr`. -/
theorem bhAsympErr_def (N : ℕ) (E t η₀ R_a ε_s : ℝ) :
    bhAsympErr N E t η₀ R_a ε_s =
      ε_s / (Real.pi * stdSemicircleDensity E) +
        ((10 : ℝ) ^ 8 / stdSemicircleDensity E) *
          (1 / Real.sqrt ((N : ℝ) * t) + (R_a + |E| + 9) * t / ((N : ℝ) ^ 2 * η₀ ^ 4)) := by rfl

/-- Nonnegativity of `bhAsympErr` under nonnegativity of the parameters. -/
theorem bhAsympErr_nonneg {N : ℕ} {E t η₀ R_a ε_s : ℝ} (ht : 0 ≤ t) (hRa : 0 ≤ R_a)
    (hε_s : 0 ≤ ε_s) : 0 ≤ bhAsympErr N E t η₀ R_a ε_s := by
  rw [bhAsympErr_def]
  have hρ : 0 ≤ stdSemicircleDensity E := stdSemicircleDensity_nonneg E
  positivity

/-! ### Elementary integral, exponential, and sine-kernel comparison helpers -/

section AsymptoticHelpers

private lemma sum_intervalIntegral_adjacent_real {M : ℕ} (xGrid : Fin (M + 1) → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ m : Fin M, ∫ x in xGrid m.castSucc..xGrid m.succ, f x) =
      ∫ x in xGrid 0..xGrid (Fin.last M), f x := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [ih (fun i ↦ xGrid i.castSucc)]
    exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)

private lemma exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 2 / x ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at hsum
  have hsq : x ^ 2 / 2 ≤ Real.exp x := by linarith
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (sq_pos_of_pos hx)]
  linarith

private lemma integrable_exp_neg_abs_sub_sq {c : ℝ} (hc : 0 < c) (y₀ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * (|y| - y₀) ^ 2)) volume := by
  have h1 : Integrable (fun y : ℝ ↦ Real.exp (-c * (y - y₀) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).comp_sub_right y₀
  have h2 : Integrable (fun y : ℝ ↦ Real.exp (-c * (y + y₀) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).comp_add_right y₀
  refine (h1.add h2).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  dsimp only [Pi.add_apply]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-c * (y + y₀) ^ 2)]
  · rw [abs_of_nonpos hy, show (-y - y₀) ^ 2 = (y + y₀) ^ 2 by ring]
    linarith [Real.exp_pos (-c * (y - y₀) ^ 2)]

private lemma integral_exp_neg_abs_sub_sq_le {c : ℝ} (hc : 0 < c) (y₀ : ℝ) :
    ∫ y : ℝ, Real.exp (-c * (|y| - y₀) ^ 2) ≤ 2 * Real.sqrt (Real.pi / c) := by
  have h1 : Integrable (fun y : ℝ ↦ Real.exp (-c * (y - y₀) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).comp_sub_right y₀
  have h2 : Integrable (fun y : ℝ ↦ Real.exp (-c * (y + y₀) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).comp_add_right y₀
  have hle : ∫ y : ℝ, Real.exp (-c * (|y| - y₀) ^ 2) ≤
      ∫ y : ℝ, (Real.exp (-c * (y - y₀) ^ 2) + Real.exp (-c * (y + y₀) ^ 2)) := by
    refine integral_mono (integrable_exp_neg_abs_sub_sq hc y₀) (h1.add h2) fun y ↦ ?_
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-c * (y + y₀) ^ 2)]
    · rw [abs_of_nonpos hy, show (-y - y₀) ^ 2 = (y + y₀) ^ 2 by ring]
      linarith [Real.exp_pos (-c * (y - y₀) ^ 2)]
  refine hle.trans_eq ?_
  rw [integral_add h1 h2,
    integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) y₀,
    integral_add_right_eq_self (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) y₀,
    integral_gaussian c]; ring

private lemma abs_sine_main_sub_sineKernel_le {N : ℕ} (hN : 0 < N) {E t ρ y₀ ε_s : ℝ}
    (ht : 0 < t) (hρ : 0 < ρ) (hy₀_err : |y₀ / t - Real.pi * ρ| ≤ ε_s) (u v : ℝ) :
    let u' := E + u / ((N : ℝ) * ρ)
    let v' := E + v / ((N : ℝ) * ρ)
    |((N : ℝ) * ρ)⁻¹ *
        (if u' = v' then (N : ℝ) * y₀ / (Real.pi * t)
          else Real.sin ((N : ℝ) * y₀ / t * (u' - v')) / (Real.pi * (u' - v'))) -
      sineKernel u v| ≤ ε_s / (Real.pi * ρ) := by
  intro u' v'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNρ : 0 < (N : ℝ) * ρ := mul_pos hNpos hρ
  have hρ0 : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ
  have hθ_err : |y₀ / (t * (Real.pi * ρ)) - 1| ≤ ε_s / (Real.pi * ρ) := by
    have heq : y₀ / (t * (Real.pi * ρ)) - 1 = (y₀ / t - Real.pi * ρ) / (Real.pi * ρ) := by
      field_simp [ht.ne', hρ0.ne']
    rw [heq, abs_div, abs_of_pos hρ0]
    exact div_le_div_of_nonneg_right hy₀_err hρ0.le
  by_cases huv : u = v
  · subst huv
    have heq' : u' = v' := rfl
    simp only [heq', ↓reduceIte, sineKernel_self]
    have hval : ((N : ℝ) * ρ)⁻¹ * ((N : ℝ) * y₀ / (Real.pi * t)) = y₀ / (t * (Real.pi * ρ)) := by
      field_simp [hNpos.ne', hρ.ne', Real.pi_ne_zero, ht.ne']
    rw [hval]; exact hθ_err
  · have huv' : u' ≠ v' := fun h ↦ huv <| by
      have h1 : u / ((N : ℝ) * ρ) = v / ((N : ℝ) * ρ) := add_left_cancel h
      exact (div_left_inj₀ hNρ.ne').mp h1
    simp only [huv', ↓reduceIte, sineKernel_of_ne huv]
    have hdiff : u' - v' = (u - v) / ((N : ℝ) * ρ) := by
      simp only [u', v']; ring
    have harg : (N : ℝ) * y₀ / t * (u' - v') =
        (y₀ / (t * (Real.pi * ρ))) * (Real.pi * (u - v)) := by
      rw [hdiff]; field_simp [hNpos.ne', hρ.ne', Real.pi_ne_zero, ht.ne']
    have hden : ((N : ℝ) * ρ)⁻¹ *
        (Real.sin ((N : ℝ) * y₀ / t * (u' - v')) / (Real.pi * (u' - v'))) =
        Real.sin ((y₀ / (t * (Real.pi * ρ))) * (Real.pi * (u - v))) / (Real.pi * (u - v)) := by
      rw [harg, hdiff]; field_simp [hNpos.ne', hρ.ne', Real.pi_ne_zero, sub_ne_zero.mpr huv]
    have hd_ne : Real.pi * (u - v) ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr huv)
    rw [hden, ← sub_div, abs_div]
    refine ((div_le_div_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)).trans_eq
      ?_).trans hθ_err
    rw [show (y₀ / (t * (Real.pi * ρ))) * (Real.pi * (u - v)) - Real.pi * (u - v) =
        (y₀ / (t * (Real.pi * ρ)) - 1) * (Real.pi * (u - v)) by ring,
      abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hd_ne)]

end AsymptoticHelpers

/-! ### Steepest-descent staircase contour bound and kernel convergence -/

section SteepestDescent

private lemma exp_interior_avg_bound {N : ℕ} (hN : 0 < N) {t x₀ δ a b x : ℝ}
    (ht : 0 < t) (hab : a < b) (hwidth : b - a ≤ δ / 36)
    (hδ_sq : δ ^ 2 = t / (N : ℝ)) (hx : x ∈ Icc a b) :
    Real.exp (5 - ((N : ℝ) / (36 * t)) * (x - x₀) ^ 2) ≤
      Real.exp 6 * (b - a)⁻¹ *
        ∫ x' in a..b, Real.exp (-((N : ℝ) / (72 * t)) * (x' - x₀) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ x' ∈ uIcc a b,
      Real.exp (5 - ((N : ℝ) / (36 * t)) * (x - x₀) ^ 2) ≤
        Real.exp 6 * Real.exp (-((N : ℝ) / (72 * t)) * (x' - x₀) ^ 2) := fun x' hx' ↦ by
    rw [uIcc_of_le hab.le] at hx'
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hdx : |x - x'| ≤ δ / 36 :=
      (abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩).trans hwidth
    have hdx_sq : (x - x') ^ 2 ≤ δ ^ 2 / 1296 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hdx 2).trans_eq (by ring)
    have htri : (x' - x₀) ^ 2 ≤ 2 * (x - x₀) ^ 2 + 2 * (x - x') ^ 2 := by
      nlinarith [sq_nonneg ((x' - x) - (x - x₀))]
    have hscale : ((N : ℝ) / (36 * t)) * (x - x') ^ 2 ≤ 1 := by
      have h1 : ((N : ℝ) / (36 * t)) * (x - x') ^ 2 ≤ ((N : ℝ) / (36 * t)) * (δ ^ 2 / 1296) :=
        mul_le_mul_of_nonneg_left hdx_sq (by positivity)
      refine h1.trans ?_
      rw [hδ_sq]
      have h2 : (N : ℝ) / (36 * t) * (t / (N : ℝ) / 1296) = 1 / 46656 := by
        field_simp [hNpos.ne', ht.ne']; norm_num
      linarith
    have hdiv : ((N : ℝ) / (72 * t)) * (x' - x₀) ^ 2 ≤
        ((N : ℝ) / (36 * t)) * (x - x₀) ^ 2 + ((N : ℝ) / (36 * t)) * (x - x') ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (N : ℝ) / (72 * t))
      exact h1.trans_eq (by ring)
    linarith
  have hint := intervalIntegral.integral_mono_on hab.le
    (intervalIntegrable_const (μ := volume))
    ((by fun_prop : Continuous _).intervalIntegrable a b)
    (fun x' hx' ↦ hpt x' (by rwa [uIcc_of_le hab.le]))
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hlen.le)
  rw [← mul_assoc, inv_mul_cancel₀ hlen.ne', one_mul] at hmul
  exact hmul.trans_eq (by ring)

private lemma norm_staircase_bhIntegrand_le {N M : ℕ} (hN : 0 < N) (hM3 : 3 ≤ M)
    {a : Fin N → ℝ} {E t ρ_lo ρ_hi η₀ R_a R x₀ δ u' v' y : ℝ}
    (ht : 0 < t) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi) (hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo)
    (hρ_hi_le : ρ_hi ≤ 9 / 8) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1) (ht_small : t ≤ η₀ / 8)
    (hRa : 2 ≤ R_a) (ha_bd : ∀ j : Fin N, |a j| ≤ R_a) (hR_def : R = R_a + |E| + 4)
    (hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ s ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, s⟩).im ∧ (empStieltjes a ⟨x, s⟩).im ≤ ρ_hi)
    (hx₀ : x₀ ∈ Icc (E - η₀ / 4) (E + η₀ / 4))
    (hδ_pos : 0 < δ) (hδ_sq : δ ^ 2 = t / (N : ℝ))
    (hu'_sq : (N : ℝ) / t * (u' - E) ^ 2 ≤ 1 / 9)
    {xGrid : Fin (M + 1) → ℝ} (hstrict : StrictMono xGrid)
    (hx0 : xGrid 0 = -R) (hxM : xGrid (Fin.last M) = R)
    (hx1 : ∀ (h1 : 1 < M + 1), xGrid ⟨1, h1⟩ = E - η₀)
    (hxM1 : ∀ (hM1 : M - 1 < M + 1), xGrid ⟨M - 1, hM1⟩ = E + η₀)
    {h : Fin M → ℝ}
    (hh_bounds : ∀ m : Fin M, (ρ_lo / 2) * t ≤ h m ∧ h m ≤ 2 * ρ_hi * t)
    (hh_step0 : h ⟨1, by omega⟩ = h ⟨0, by omega⟩)
    (hh_width : ∀ m : Fin M, 1 ≤ m.val → m.val + 1 < M → xGrid m.succ - xGrid m.castSucc ≤ δ / 36)
    (hh_jump : ∀ m m' : Fin M, m'.val = m.val + 1 →
      |h m' - h m| ≤ 9 * (xGrid m.succ - xGrid m.castSucc))
    (hsep_slab : ∀ m : Fin M, ∀ z : ℂ, z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) →
      |z.im| = h m → δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖)
    (hsep_step : ∀ m m' : Fin M, m'.val = m.val + 1 → ∀ z : ℂ, z.re = xGrid m'.castSucc →
      |z.im| ∈ uIcc (h m) (h m') → δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖)
    (hsep_end : ∀ z : ℂ, |z.re| = R → |z.im| ≤ 2 * ρ_hi * t → δ / 36 ≤ ‖z - (⟨x₀, y⟩ : ℂ)‖)
    (hphase_int : ∀ m : Fin M, 1 ≤ m.val → m.val + 1 < M → ∀ z : ℂ,
      z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) → |z.im| = h m →
      (1 / (18 * t)) * (z.re - x₀) ^ 2 - (4 / t) * δ ^ 2 ≤
        bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩)
    (hphase_step : ∀ m m' : Fin M, m'.val = m.val + 1 → ∀ z : ℂ, z.re = xGrid m'.castSucc →
      |z.im| ∈ uIcc (h m) (h m') →
      (1 / (18 * t)) * (z.re - x₀) ^ 2 - (4 / t) * δ ^ 2 ≤
        bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩)
    (hphase_wing : ∀ m : Fin M, (m.val = 0 ∨ m.val = M - 1) → ∀ z : ℂ,
      z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) → |z.im| = h m →
      (z.re - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩)
    (hphase_end : ∀ z : ℂ, |z.re| = R → |z.im| ≤ 2 * ρ_hi * t →
      (z.re - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t z - bianeRePhi a E t ⟨x₀, bianeY a t x₀⟩) :
    ‖staircaseBoundaryIntegral xGrid h (fun w ↦ bhIntegrand a E t x₀ u' v' w ⟨x₀, y⟩)‖ ≤
      Real.exp (-((N : ℝ) / (576 * t)) * (|y| - bianeY a t x₀) ^ 2) * (36 / δ) *
        (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ +
          4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))) := by
  have hM : 0 < M := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx₀_icc : x₀ ∈ Icc (E - η₀) (E + η₀) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  set y₀ := bianeY a t x₀
  set Φ₀ := bianeRePhi a E t ⟨x₀, y₀⟩
  set py : ℝ := Real.exp (-((N : ℝ) / (576 * t)) * (|y| - y₀) ^ 2) * (36 / δ)
  have hpy_pos : 0 < py := by positivity
  let gx : ℝ → ℝ := fun x' ↦ Real.exp (-((N : ℝ) / (72 * t)) * (x' - x₀) ^ 2)
  have hgx_cont : Continuous gx := by fun_prop
  set Bw : ℝ := Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))
  have hBw_nn : 0 ≤ Bw := by positivity
  let Bh_base : Fin M → ℝ := fun m ↦
    if 1 ≤ m.val ∧ m.val + 1 < M then
      Real.exp 6 * (xGrid m.succ - xGrid m.castSucc)⁻¹ *
        ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x'
    else Bw
  let Bs_base : Fin (M - 1) → ℝ := fun j ↦
    if 1 ≤ j.val then Bh_base ⟨j.val, by omega⟩ else Real.exp 5
  have hint_norm (w : ℂ) (hwa : ∀ j : Fin N, w ≠ (a j : ℂ))
      (hsep : δ / 36 ≤ ‖w - (⟨x₀, y⟩ : ℂ)‖) :
      ‖bhIntegrand a E t x₀ u' v' w ⟨x₀, y⟩‖ ≤
        py * Real.exp (-(N : ℝ) * (bianeRePhi a E t w - Φ₀) +
          (N : ℝ) / t * |u' - E| * |w.re - x₀|) := by
    rw [norm_bhIntegrand_eq_div, norm_exp_mul_prod_eq_exp_bianeRePhi hN a E t hwa]
    have hnum := norm_vertical_phase_le hN a ht hρ_lo hρ_le hρ_ratio hm_im hx₀_icc y
    have hdiv_le :
        ‖Complex.exp ((N : ℂ) * ((⟨x₀, y⟩ : ℂ) - (E : ℂ)) ^ 2 / (2 * (t : ℂ))) *
            ∏ j : Fin N, ((⟨x₀, y⟩ : ℂ) - (a j : ℂ))‖ /
          Real.exp ((N : ℝ) * bianeRePhi a E t w) ≤
          Real.exp (-((N : ℝ) / (576 * t)) * (|y| - y₀) ^ 2) *
            Real.exp (-(N : ℝ) * (bianeRePhi a E t w - Φ₀)) := by
      refine (div_le_div_of_nonneg_right hnum (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    have hlin : Real.exp ((N : ℝ) / t * (u' - E) * (w.re - x₀)) ≤
        Real.exp ((N : ℝ) / t * |u' - E| * |w.re - x₀|) := by
      refine Real.exp_le_exp.mpr ?_
      have habs : (u' - E) * (w.re - x₀) ≤ |u' - E| * |w.re - x₀| := by
        rw [← abs_mul]; exact le_abs_self _
      have h1 := mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ (N : ℝ) / t)
      linarith
    have hinv : (‖w - (⟨x₀, y⟩ : ℂ)‖)⁻¹ ≤ 36 / δ := by
      have hpos : 0 < δ / 36 := by positivity
      rw [show 36 / δ = (δ / 36)⁻¹ by field_simp [hδ_pos.ne']]
      exact (inv_le_inv₀ (lt_of_lt_of_le hpos hsep) hpos).mpr hsep
    rw [div_eq_mul_inv]
    calc _ ≤ (Real.exp (-((N : ℝ) / (576 * t)) * (|y| - y₀) ^ 2) *
              Real.exp (-(N : ℝ) * (bianeRePhi a E t w - Φ₀))) *
              Real.exp ((N : ℝ) / t * |u' - E| * |w.re - x₀|) * (36 / δ) :=
            mul_le_mul (mul_le_mul hdiv_le hlin (Real.exp_pos _).le (by positivity))
              hinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = py * Real.exp (-(N : ℝ) * (bianeRePhi a E t w - Φ₀) +
            (N : ℝ) / t * |u' - E| * |w.re - x₀|) := by
            rw [Real.exp_add]; simp only [py]; ring
  have hint_exp_int (w : ℂ)
      (hph : (1 / (18 * t)) * (w.re - x₀) ^ 2 - (4 / t) * δ ^ 2 ≤ bianeRePhi a E t w - Φ₀) :
      -(N : ℝ) * (bianeRePhi a E t w - Φ₀) + (N : ℝ) / t * |u' - E| * |w.re - x₀| ≤
        5 - ((N : ℝ) / (36 * t)) * (w.re - x₀) ^ 2 := by
    have hamgm : |u' - E| * |w.re - x₀| ≤
        (1 / 36) * (w.re - x₀) ^ 2 + 9 * (u' - E) ^ 2 := by
      nlinarith [sq_nonneg (|w.re - x₀| / 6 - 3 * |u' - E|), sq_abs (w.re - x₀), sq_abs (u' - E)]
    have h1 := mul_le_mul_of_nonneg_left hph (Nat.cast_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left hamgm (by positivity : (0 : ℝ) ≤ (N : ℝ) / t)
    have hNδ : (N : ℝ) * ((4 / t) * δ ^ 2) = 4 := by
      rw [hδ_sq]; field_simp [hNpos.ne', ht.ne']
    have he1 : (N : ℝ) * (1 / (18 * t) * (w.re - x₀) ^ 2 - 4 / t * δ ^ 2) =
        2 * (((N : ℝ) / (36 * t)) * (w.re - x₀) ^ 2) - (N : ℝ) * ((4 / t) * δ ^ 2) := by ring
    have he2 : (N : ℝ) / t * (1 / 36 * (w.re - x₀) ^ 2 + 9 * (u' - E) ^ 2) =
        ((N : ℝ) / (36 * t)) * (w.re - x₀) ^ 2 + 9 * ((N : ℝ) / t * (u' - E) ^ 2) := by ring
    have he3 : (N : ℝ) / t * (|u' - E| * |w.re - x₀|) =
        (N : ℝ) / t * |u' - E| * |w.re - x₀| := by ring
    linarith
  have hint_exp_wing (w : ℂ) (hwE : η₀ ≤ |w.re - E|)
      (hph : (w.re - E) ^ 2 / (4 * t) ≤ bianeRePhi a E t w - Φ₀) :
      Real.exp (-(N : ℝ) * (bianeRePhi a E t w - Φ₀) +
        (N : ℝ) / t * |u' - E| * |w.re - x₀|) ≤ Bw := by
    have hx₀_q : |x₀ - E| ≤ η₀ / 4 := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    have hwx₀ : |w.re - x₀| ≤ (5 / 4) * |w.re - E| := by
      have htri := abs_add_le (w.re - E) (E - x₀)
      rw [sub_add_sub_cancel, abs_sub_comm E x₀] at htri; linarith
    have hamgm : |u' - E| * |w.re - x₀| ≤
        (1 / 8) * (w.re - E) ^ 2 + (25 / 8) * (u' - E) ^ 2 := by
      have h1 : |u' - E| * |w.re - x₀| ≤ |u' - E| * ((5 / 4) * |w.re - E|) :=
        mul_le_mul_of_nonneg_left hwx₀ (abs_nonneg _)
      nlinarith [sq_nonneg (|w.re - E| - 5 * |u' - E|), sq_abs (w.re - E), sq_abs (u' - E)]
    have h1 := mul_le_mul_of_nonneg_left hph (Nat.cast_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left hamgm (by positivity : (0 : ℝ) ≤ (N : ℝ) / t)
    have hη_sq : η₀ ^ 2 ≤ (w.re - E) ^ 2 := by
      rw [← sq_abs (w.re - E)]; exact pow_le_pow_left₀ hη₀.le hwE 2
    have h3 : ((N : ℝ) / (8 * t)) * η₀ ^ 2 ≤ ((N : ℝ) / (8 * t)) * (w.re - E) ^ 2 :=
      mul_le_mul_of_nonneg_left hη_sq (by positivity)
    have he1 : (N : ℝ) * ((w.re - E) ^ 2 / (4 * t)) =
        2 * (((N : ℝ) / (8 * t)) * (w.re - E) ^ 2) := by ring
    have he2 : (N : ℝ) / t * (1 / 8 * (w.re - E) ^ 2 + 25 / 8 * (u' - E) ^ 2) =
        ((N : ℝ) / (8 * t)) * (w.re - E) ^ 2 + (25 / 8) * ((N : ℝ) / t * (u' - E) ^ 2) := by ring
    have he3 : (N : ℝ) / t * (|u' - E| * |w.re - x₀|) =
        (N : ℝ) / t * |u' - E| * |w.re - x₀| := by ring
    have he4 : (N : ℝ) * η₀ ^ 2 / (8 * t) = ((N : ℝ) / (8 * t)) * η₀ ^ 2 := by ring
    have hexp : -(N : ℝ) * (bianeRePhi a E t w - Φ₀) + (N : ℝ) / t * |u' - E| * |w.re - x₀| ≤
        1 + -((N : ℝ) * η₀ ^ 2 / (8 * t)) := by linarith
    refine (Real.exp_le_exp.mpr hexp).trans ?_
    rw [Real.exp_add]
    refine (mul_le_mul_of_nonneg_left
      (exp_neg_le_two_div_sq (by positivity : 0 < (N : ℝ) * η₀ ^ 2 / (8 * t)))
      (Real.exp_pos 1).le).trans_eq ?_
    simp only [Bw]; field_simp [hNpos.ne', hη₀.ne', ht.ne']; ring
  have hne_of_im (w : ℂ) (him : (ρ_lo / 2) * t ≤ |w.im|) : ∀ j : Fin N, w ≠ (a j : ℂ) :=
    fun j hEq ↦ by
      have h0 : w.im = 0 := by rw [hEq]; simp
      rw [h0, abs_zero] at him; linarith [show 0 < (ρ_lo / 2) * t by positivity]
  have hmain := norm_staircaseBoundaryIntegral_le_sum hM hstrict
    (fun m ↦ le_trans (by positivity) (hh_bounds m).1)
    (fun w ↦ bhIntegrand a E t x₀ u' v' w ⟨x₀, y⟩)
    (Bh := fun m ↦ py * Bh_base m) (Bs := fun j ↦ py * Bs_base j) (Be := py * Bw)
    (fun m z hz hzim ↦ by
      refine (hint_norm z (hne_of_im z (hzim ▸ (hh_bounds m).1)) (hsep_slab m z hz hzim)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hpy_pos.le
      dsimp only [Bh_base]; split_ifs with hint
      · refine (Real.exp_le_exp.mpr (hint_exp_int z
          (hphase_int m hint.1 hint.2 z hz hzim))).trans ?_
        exact exp_interior_avg_bound hN ht (hstrict (Fin.castSucc_lt_succ (i := m)))
          (hh_width m hint.1 hint.2) hδ_sq hz
      · have hw_case : m.val = 0 ∨ m.val = M - 1 := by omega
        have hzE : η₀ ≤ |z.re - E| := by
          rcases hw_case with hm0 | hmM
          · have h2 := hz.2
            rw [show m.succ = ⟨1, by omega⟩ by ext; simp [hm0], hx1] at h2
            rw [abs_of_nonpos (by linarith)]; linarith
          · have h1 := hz.1
            rw [show m.castSucc = ⟨M - 1, by omega⟩ by ext; simp [hmM], hxM1] at h1
            rw [abs_of_nonneg (by linarith)]; linarith
        exact hint_exp_wing z hzE (hphase_wing m hw_case z hz hzim))
    (fun j z hzre hzim ↦ by
      let m : Fin M := ⟨j.val, by omega⟩
      let m' : Fin M := ⟨j.val + 1, by omega⟩
      have hmm' : m'.val = m.val + 1 := rfl
      have hlo_im : (ρ_lo / 2) * t ≤ |z.im| := by
        rw [mem_uIcc] at hzim
        rcases hzim with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact le_trans (hh_bounds m).1 h1
        · exact le_trans (hh_bounds m').1 h1
      refine (hint_norm z (hne_of_im z hlo_im) (hsep_step m m' hmm' z hzre hzim)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hpy_pos.le
      have hexp := hint_exp_int z (hphase_step m m' hmm' z hzre hzim)
      dsimp only [Bs_base]; split_ifs with hj1
      · have hint_j : 1 ≤ j.val ∧ j.val + 1 < M := ⟨hj1, by omega⟩
        have hz_mem : z.re ∈ Icc (xGrid m.castSucc) (xGrid m.succ) := by
          rw [hzre, show (⟨j.val + 1, by omega⟩ : Fin (M + 1)) = m.succ by ext; rfl]
          exact ⟨(hstrict (Fin.castSucc_lt_succ (i := m))).le, le_rfl⟩
        simp only [Bh_base, hint_j, and_self, ↓reduceIte]
        exact (Real.exp_le_exp.mpr hexp).trans (exp_interior_avg_bound hN ht
          (hstrict (Fin.castSucc_lt_succ (i := m))) (hh_width m hint_j.1 hint_j.2) hδ_sq hz_mem)
      · have hsq_nn : 0 ≤ ((N : ℝ) / (36 * t)) * (z.re - x₀) ^ 2 := by positivity
        exact Real.exp_le_exp.mpr (by linarith))
    (fun z hzre hzim ↦ by
      have hzR : |z.re| = R := by rw [hzre, hxM, abs_of_pos (by linarith [abs_nonneg E])]
      have hzim' : |z.im| ≤ 2 * ρ_hi * t := hzim.trans (hh_bounds _).2
      have hwa : ∀ j : Fin N, z ≠ (a j : ℂ) := fun j hEq ↦ by
        have hre := congrArg Complex.re hEq; simp only [Complex.ofReal_re] at hre
        linarith [(abs_le.mp (ha_bd j)).2, abs_nonneg E, hxM]
      exact (hint_norm z hwa (hsep_end z hzR hzim')).trans (mul_le_mul_of_nonneg_left
        (hint_exp_wing z (by linarith [abs_sub_abs_le_abs_sub z.re E, abs_nonneg E])
          (hphase_end z hzR hzim')) hpy_pos.le))
    (fun z hzre hzim ↦ by
      have hzR : |z.re| = R := by rw [hzre, hx0, abs_neg, abs_of_pos (by linarith [abs_nonneg E])]
      have hzim' : |z.im| ≤ 2 * ρ_hi * t := hzim.trans (hh_bounds _).2
      have hwa : ∀ j : Fin N, z ≠ (a j : ℂ) := fun j hEq ↦ by
        have hre := congrArg Complex.re hEq; simp only [Complex.ofReal_re] at hre
        linarith [(abs_le.mp (ha_bd j)).1, abs_nonneg E, hx0]
      exact (hint_norm z hwa (hsep_end z hzR hzim')).trans (mul_le_mul_of_nonneg_left
        (hint_exp_wing z (by linarith [abs_sub_abs_le_abs_sub z.re E, abs_nonneg E])
          (hphase_end z hzR hzim')) hpy_pos.le))
  have hgx_int_nn (m : Fin M) : 0 ≤ ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x' :=
    intervalIntegral.integral_nonneg (hstrict (Fin.castSucc_lt_succ (i := m))).le
      fun _ _ ↦ (Real.exp_pos _).le
  have hsum_gx_le : (∑ m : Fin M, ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x') ≤
      Real.sqrt (72 * Real.pi) * δ := by
    rw [sum_intervalIntegral_adjacent_real xGrid hgx_cont, hx0, hxM,
      intervalIntegral.integral_of_le (by linarith [abs_nonneg E] : -R ≤ R)]
    have hgx_int : Integrable gx volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / (72 * t))).comp_sub_right x₀
    refine (setIntegral_le_integral hgx_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
    rw [show ∫ x' : ℝ, gx x' = ∫ x' : ℝ, Real.exp (-((N : ℝ) / (72 * t)) * x' ^ 2) from
        integral_sub_right_eq_self (fun x' ↦ Real.exp (-((N : ℝ) / (72 * t)) * x' ^ 2)) x₀,
      integral_gaussian, show Real.pi / ((N : ℝ) / (72 * t)) = (72 * Real.pi) * (t / (N : ℝ)) by
        field_simp [hNpos.ne', ht.ne'],
      Real.sqrt_mul (by positivity), ← hδ_sq, Real.sqrt_sq hδ_pos.le]
  have hsum_Bh : (∑ m : Fin M, Bh_base m * (xGrid m.succ - xGrid m.castSucc)) ≤
      Real.exp 6 * (∑ m : Fin M, ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x') +
        2 * R * Bw := by
    let wingTerm : Fin M → ℝ := fun m ↦
      if m.val = 0 ∨ m.val = M - 1 then Bw * (xGrid m.succ - xGrid m.castSucc) else 0
    have hle_m (m : Fin M) : Bh_base m * (xGrid m.succ - xGrid m.castSucc) ≤
        Real.exp 6 * (∫ x' in xGrid m.castSucc..xGrid m.succ, gx x') + wingTerm m := by
      have hlen : 0 < xGrid m.succ - xGrid m.castSucc :=
        sub_pos.mpr (hstrict (Fin.castSucc_lt_succ (i := m)))
      have hcancel : Real.exp 6 * (xGrid m.succ - xGrid m.castSucc)⁻¹ *
            (∫ x' in xGrid m.castSucc..xGrid m.succ, gx x') *
            (xGrid m.succ - xGrid m.castSucc) =
          Real.exp 6 * ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x' := by
        field_simp [hlen.ne']
      dsimp only [Bh_base, wingTerm]; split_ifs with h1 h2 h3
      · rw [hcancel]; linarith [mul_nonneg hBw_nn hlen.le]
      · rw [hcancel, add_zero]
      · linarith [mul_nonneg (Real.exp_pos 6).le (hgx_int_nn m)]
      · omega
    have hwing_sum : (∑ m : Fin M, wingTerm m) ≤ 2 * R * Bw := by
      let m0 : Fin M := ⟨0, by omega⟩
      let mL : Fin M := ⟨M - 1, by omega⟩
      have hm0L : m0 ≠ mL := fun h ↦ by have := congrArg Fin.val h; dsimp [m0, mL] at this; omega
      rw [Finset.sum_eq_add m0 mL hm0L
        (fun m _ hm ↦ by
          dsimp only [wingTerm]; rw [ite_eq_right]; rintro (h0 | hL)
          · exact hm.1 (Fin.ext h0)
          · exact hm.2 (Fin.ext hL))
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hw0 : wingTerm m0 = Bw * ((E - η₀) - (-R)) := by
        simp only [wingTerm, m0, true_or, ↓reduceIte,
          show (⟨0, by omega⟩ : Fin M).succ = ⟨1, by omega⟩ by ext; rfl,
          show (⟨0, by omega⟩ : Fin M).castSucc = 0 by ext; rfl, hx1, hx0]
      have hwL : wingTerm mL = Bw * (R - (E + η₀)) := by
        simp only [wingTerm, mL, or_true, ↓reduceIte,
          show (⟨M - 1, by omega⟩ : Fin M).succ = Fin.last M by ext; simp; omega,
          show (⟨M - 1, by omega⟩ : Fin M).castSucc = ⟨M - 1, by omega⟩ by ext; rfl, hxM, hxM1]
      rw [hw0, hwL]
      have hlen_le : ((E - η₀) - (-R)) + (R - (E + η₀)) ≤ 2 * R := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlen_le hBw_nn
      linarith
    exact (Finset.sum_le_sum fun m _ ↦ hle_m m).trans (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith)
  have hsum_Bs : (∑ j : Fin (M - 1), Bs_base j *
        |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩|) ≤
      9 * Real.exp 6 * (∑ m : Fin M, ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x') := by
    let emb : Fin (M - 1) ↪ Fin M := Fin.castLEEmb (by omega)
    have h9e6 : 0 ≤ 9 * Real.exp 6 := by positivity
    let F : Fin M → ℝ := fun m ↦ 9 * Real.exp 6 * ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x'
    have hle_j (j : Fin (M - 1)) :
        Bs_base j * |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩| ≤ F (emb j) := by
      by_cases hj0 : j.val = 0
      · have hzero : h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩ = 0 := by
          rw [show (⟨j.val + 1, by omega⟩ : Fin M) = ⟨1, by omega⟩ by ext; simp [hj0],
            show (⟨j.val, by omega⟩ : Fin M) = ⟨0, by omega⟩ by ext; simp [hj0], hh_step0, sub_self]
        rw [hzero, abs_zero, mul_zero]; exact mul_nonneg h9e6 (hgx_int_nn _)
      · have hj1 : 1 ≤ j.val := by omega
        have hj_lt : j.val + 1 < M := by omega
        have hlen : 0 < xGrid (emb j).succ - xGrid (emb j).castSucc :=
          sub_pos.mpr (hstrict (Fin.castSucc_lt_succ (i := emb j)))
        have hBs_eq : Bs_base j =
            Real.exp 6 * (xGrid (emb j).succ - xGrid (emb j).castSucc)⁻¹ *
              ∫ x' in xGrid (emb j).castSucc..xGrid (emb j).succ, gx x' := by
          simp only [Bs_base, hj1, ↓reduceIte, Bh_base, hj_lt, and_self]; rfl
        have hBs_nn : 0 ≤ Bs_base j := by
          rw [hBs_eq]; exact mul_nonneg (by positivity) (hgx_int_nn _)
        have hjp := hh_jump (emb j) ⟨j.val + 1, by omega⟩ (by simp [emb])
        refine (mul_le_mul_of_nonneg_left hjp hBs_nn).trans_eq ?_
        rw [hBs_eq]; dsimp only [F]; field_simp [hlen.ne']
    have hmap : (∑ j : Fin (M - 1), F (emb j)) = ∑ m ∈ Finset.univ.map emb, F m :=
      (Finset.sum_map Finset.univ emb F).symm
    have hsub : (∑ m ∈ Finset.univ.map emb, F m) ≤ ∑ m : Fin M, F m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun m _ _ ↦ mul_nonneg h9e6 (hgx_int_nn m)
    exact (Finset.sum_le_sum fun j _ ↦ hle_j j).trans
      ((hmap.le.trans hsub).trans_eq (Finset.mul_sum _ _ _).symm)
  have hends : h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + h ⟨0, hM⟩ ≤ 1 := by
    have h1 := (hh_bounds ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).2
    have h2 := (hh_bounds ⟨0, hM⟩).2
    have hρt : ρ_hi * t ≤ (9 / 8) * (1 / 8) :=
      mul_le_mul hρ_hi_le (by linarith) ht.le (by norm_num)
    linarith
  have hfactor :
      2 * (∑ m : Fin M, py * Bh_base m * (xGrid m.succ - xGrid m.castSucc)) +
        2 * (py * Bw) * (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + h ⟨0, hM⟩) +
        2 * (∑ j : Fin (M - 1), py * Bs_base j *
          |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩|) =
      py * (2 * (∑ m : Fin M, Bh_base m * (xGrid m.succ - xGrid m.castSucc)) +
        2 * Bw * (h ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + h ⟨0, hM⟩) +
        2 * (∑ j : Fin (M - 1), Bs_base j *
          |h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩|)) := by
    simp_rw [mul_assoc py, ← Finset.mul_sum]; ring
  refine hmain.trans ?_
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ hpy_pos.le
  have h1 := mul_le_mul_of_nonneg_left hsum_gx_le (by positivity : 0 ≤ 20 * Real.exp 6)
  have hR_bound : 4 * R + 2 ≤ 4 * (R_a + |E| + 9) := by linarith
  have h2 := mul_le_mul_of_nonneg_right hR_bound hBw_nn
  have h3 := mul_le_mul_of_nonneg_left hends (by positivity : 0 ≤ 2 * Bw)
  have heq_g : 2 * (Real.exp 6 * (∑ m : Fin M, ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x')) +
      2 * (9 * Real.exp 6 * (∑ m : Fin M, ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x')) =
      20 * Real.exp 6 * (∑ m : Fin M, ∫ x' in xGrid m.castSucc..xGrid m.succ, gx x') := by ring
  have heq_w : 2 * (2 * R * Bw) + 2 * Bw * 1 = (4 * R + 2) * Bw := by ring
  have heq_rhs : 4 * (R_a + |E| + 9) * Bw =
      4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4)) := by
    simp only [Bw]; ring
  linarith

private lemma bh_rem_bound_le {N : ℕ} (hN : 0 < N) {E t ρ η₀ R_a δ s : ℝ}
    (ht : 0 < t) (hρ : 0 < ρ) (hη₀ : 0 < η₀) (hRa : 2 ≤ R_a)
    (hδ_pos : 0 < δ) (hδ_eq : δ = Real.sqrt (t / (N : ℝ)))
    (hs_le : s ≤ (48 * Real.sqrt Real.pi * δ) * ((36 / δ) *
      (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ +
        4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))))) :
    (1 / (4 * Real.pi ^ 2 * ρ * t)) * s ≤
      ((10 : ℝ) ^ 8 / ρ) *
        (1 / Real.sqrt ((N : ℝ) * t) + (R_a + |E| + 9) * t / ((N : ℝ) ^ 2 * η₀ ^ 4)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi_bd : 432 * Real.sqrt Real.pi / Real.pi ^ 2 ≤ 100 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hsq : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  have hstep1 : (1 / (4 * Real.pi ^ 2 * ρ * t)) * s ≤
      (100 / (ρ * t)) *
        (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ +
          4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))) := by
    refine (mul_le_mul_of_nonneg_left hs_le (by positivity)).trans ?_
    have hsimp : (1 / (4 * Real.pi ^ 2 * ρ * t)) *
        ((48 * Real.sqrt Real.pi * δ) * ((36 / δ) *
          (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ +
            4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))))) =
        (432 * Real.sqrt Real.pi / Real.pi ^ 2) / (ρ * t) *
          (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ +
            4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))) := by
      field_simp [Real.pi_ne_zero, hρ.ne', ht.ne', hδ_pos.ne']; ring
    rw [hsimp]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpi_bd (by positivity)) (by positivity)
  refine hstep1.trans ?_
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp6 : Real.exp 6 ≤ 729 := by
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h6]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le 6).trans_eq (by norm_num)
  have hsqrt72 : Real.sqrt (72 * Real.pi) ≤ 17 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc Real.sqrt (72 * Real.pi) ≤ Real.sqrt (17 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 17 := Real.sqrt_sq (by norm_num)
  have hc1 : 100 * (20 * Real.exp 6 * Real.sqrt (72 * Real.pi)) ≤ (10 : ℝ) ^ 8 := by
    nlinarith [Real.exp_pos 6, Real.sqrt_nonneg (72 * Real.pi)]
  have hc2 : 100 * (4 * 128 * Real.exp 1) ≤ (10 : ℝ) ^ 8 := by linarith
  have hδ_div_t : δ / t = 1 / Real.sqrt ((N : ℝ) * t) := by
    rw [hδ_eq, Real.sqrt_div ht.le, Real.sqrt_mul hNpos.le]
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    field_simp [hst.ne', hsN.ne', ht.ne']
    exact Real.sq_sqrt ht.le
  have hterm1 : (100 / (ρ * t)) * (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ) ≤
      ((10 : ℝ) ^ 8 / ρ) * (1 / Real.sqrt ((N : ℝ) * t)) := by
    rw [← hδ_div_t,
      show (100 / (ρ * t)) * (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ) =
        (100 * (20 * Real.exp 6 * Real.sqrt (72 * Real.pi))) * (δ / (ρ * t)) by ring,
      show ((10 : ℝ) ^ 8 / ρ) * (δ / t) = (10 : ℝ) ^ 8 * (δ / (ρ * t)) by ring]
    exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  have hterm2 : (100 / (ρ * t)) *
        (4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))) ≤
      ((10 : ℝ) ^ 8 / ρ) * ((R_a + |E| + 9) * t / ((N : ℝ) ^ 2 * η₀ ^ 4)) := by
    have hrew : (100 / (ρ * t)) *
          (4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4))) =
        (100 * (4 * 128 * Real.exp 1)) *
          (((R_a + |E| + 9) * t / ((N : ℝ) ^ 2 * η₀ ^ 4)) / ρ) := by
      field_simp [hρ.ne', ht.ne', hNpos.ne', hη₀.ne']
    have hrew2 : ((10 : ℝ) ^ 8 / ρ) * ((R_a + |E| + 9) * t / ((N : ℝ) ^ 2 * η₀ ^ 4)) =
        (10 : ℝ) ^ 8 * (((R_a + |E| + 9) * t / ((N : ℝ) ^ 2 * η₀ ^ 4)) / ρ) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right hc2 (by positivity)
  rw [mul_add, mul_add]; linarith

/-- **Uniform bulk Brézin–Hikami kernel convergence**: under the local semicircle law on the
Biane box and near the saddle, the gauge-conjugated rescaled Brézin–Hikami kernel converges
uniformly on `[-L, L]²` to Dyson's sine kernel with explicit error `bhAsympErr`. -/
theorem abs_bhKernelConj_rescaled_sub_sineKernel_le
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha_inj : Function.Injective a)
    {E t η₀ L ε_s R_a : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (ht : 0 < t) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (hL : 1 ≤ L) (hε_s : 0 < ε_s) (hRa : 2 ≤ R_a) (ha_bd : ∀ j : Fin N, |a j| ≤ R_a)
    (ht_small : t ≤ η₀ / 8)
    (hδ_le : Real.sqrt (t / (N : ℝ)) ≤
      ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 4) * t)
    (hLt : L ^ 2 / ((N : ℝ) * t * stdSemicircleDensity E ^ 2) ≤ 1 / 9)
    (ht_wing : 2 * t + 2 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) ^ 2 * t +
      |Real.log ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) * t / (2 * (R_a + 3)))| ≤
        η₀ ^ 2 / (4 * t))
    (hm_box : ∀ x ∈ Icc (E - η₀) (E + η₀),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes a ⟨x, y⟩ - (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤
        Real.pi * stdSemicircleDensity E / 8)
    (hm_saddle : ∀ x ∈ Icc (E - 2 * t) (E + 2 * t),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes a ⟨x, y⟩ - (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤ ε_s) :
    ∃ x₀ ∈ Icc (E - η₀ / 4) (E + η₀ / 4),
      ∀ u v : ℝ, |u| ≤ L → |v| ≤ L →
        |((N : ℝ) * stdSemicircleDensity E)⁻¹ *
            bhKernelConj a E t x₀
              (E + u / ((N : ℝ) * stdSemicircleDensity E))
              (E + v / ((N : ℝ) * stdSemicircleDensity E)) -
          sineKernel u v| ≤ bhAsympErr N E t η₀ R_a ε_s := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set ρ := stdSemicircleDensity E
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  set ρ₀ := Real.pi * ρ
  have hρ₀_pos : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hρ₀_le : ρ₀ ≤ 1 := by
    calc ρ₀ = Real.pi * stdSemicircleDensity E := rfl
      _ ≤ Real.pi * Real.pi⁻¹ := mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_inv_pi E)
          Real.pi_pos.le
      _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  set ρ_lo := (7 / 8 : ℝ) * ρ₀
  set ρ_hi := (9 / 8 : ℝ) * ρ₀
  have hρ_lo : 0 < ρ_lo := by positivity
  have hρ_le : ρ_lo ≤ ρ_hi := by dsimp only [ρ_lo, ρ_hi]; linarith
  have hρ_ratio : ρ_hi ≤ (3 / 2) * ρ_lo := by dsimp only [ρ_lo, ρ_hi]; linarith
  have hρ_hi_le : ρ_hi ≤ 9 / 8 := by dsimp only [ρ_hi]; linarith
  have hρlo_t : 0 < ρ_lo * t := by positivity
  have hρhi_t : 0 < ρ_hi * t := by positivity
  have hm_im : ∀ x ∈ Icc (E - η₀) (E + η₀), ∀ y ∈ Icc ((ρ_lo / 2) * t) (4 * ρ_hi * t),
      ρ_lo ≤ (empStieltjes a ⟨x, y⟩).im ∧ (empStieltjes a ⟨x, y⟩).im ≤ ρ_hi := fun x hx y hy ↦ by
    have him := (Complex.abs_im_le_norm _).trans (hm_box x hx y hy)
    simp only [Complex.sub_im] at him; dsimp only [ρ_lo, ρ_hi]
    exact ⟨by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2]⟩
  have hm_re : ∀ x ∈ Icc (E - η₀) (E + η₀),
      |(empStieltjes a ⟨x, bianeY a t x⟩).re| ≤ 2 := fun x hx ↦ by
    have hy_mem := (bianeY_spec hN a ht hρ_lo hρ_le hm_im hx).2.1
    have hre := (Complex.abs_re_le_norm _).trans
      (hm_box x hx (bianeY a t x) ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩)
    simp only [Complex.sub_re] at hre
    have hE_abs : |E| ≤ 2 := abs_le.mpr ⟨hE.1.le, hE.2.le⟩
    have htri := abs_sub_abs_le_abs_sub (empStieltjes a ⟨x, bianeY a t x⟩).re (-E / 2)
    have hneg : |(-E : ℝ) / 2| = |E| / 2 := by rw [neg_div, abs_neg, abs_div, abs_two]
    linarith
  obtain ⟨x₀, ⟨hx₀_icc, hsaddle, hx₀_E⟩, _⟩ := existsUnique_bianeSaddle hN a ht hρ_lo hρ_le
    hρ_ratio hη₀ (M_re := 2) (by norm_num) (by linarith) hm_im hm_re
  have hx₀_q : x₀ ∈ Icc (E - η₀ / 4) (E + η₀ / 4) :=
    ⟨by linarith [(abs_le.mp hx₀_E).1], by linarith [(abs_le.mp hx₀_E).2]⟩
  set y₀ := bianeY a t x₀
  obtain ⟨_, hy₀_mem, hy₀_im, _⟩ := bianeY_spec hN a ht hρ_lo hρ_le hm_im hx₀_icc
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (by positivity) hy₀_mem.1
  have hy₀_err : |y₀ / t - ρ₀| ≤ ε_s := by
    have hx₀_2t : x₀ ∈ Icc (E - 2 * t) (E + 2 * t) :=
      ⟨by linarith [(abs_le.mp hx₀_E).1], by linarith [(abs_le.mp hx₀_E).2]⟩
    have him := (Complex.abs_im_le_norm _).trans
      (hm_saddle x₀ hx₀_2t y₀ ⟨by linarith [hy₀_mem.1], by linarith [hy₀_mem.2]⟩)
    simp only [Complex.sub_im, y₀, hy₀_im] at him
    exact (him.trans (le_abs_self ε_s)).trans_eq (abs_of_pos hε_s)
  set R : ℝ := R_a + |E| + 4
  set δ : ℝ := Real.sqrt (t / (N : ℝ))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = t / (N : ℝ) := Real.sq_sqrt (by positivity)
  have hR_ge : max (|E| + 2) (R_a + 1) ≤ R := max_le (by linarith) (by linarith [abs_nonneg E])
  have ht_wing' : (2 : ℝ) ^ 2 * t / 2 + 2 * ρ_hi ^ 2 * t +
      |Real.log (ρ_lo * t / (2 * (R_a + 3)))| ≤ η₀ ^ 2 / (4 * t) := by
    simpa [show (2 : ℝ) ^ 2 * t / 2 = 2 * t by ring] using ht_wing
  obtain ⟨M, xGrid, hOut, hIn, hM3, hx0, hxM, hstrict, hx1, hxM1, hint_slab, hleft_wing,
    _, hpos_bounds, hjump, hsep_out_slab, hsep_out_step, hsep_end, hsep_in_slab,
    hsep_in_step, hphase_int_slab, hphase_int_step, hphase_wing, hphase_end⟩ :=
    exists_biane_staircase_grids hN a ht hρ_lo hρ_le hρ_ratio hη₀ hη₀_le hRa ha_bd hR_ge
      ht_wing' hm_im hx₀_q hx₀_E hsaddle hδ_pos hδ_le
  have hM : 0 < M := by omega
  have ha_in : ∀ j : Fin N, xGrid 0 < a j ∧ a j < xGrid (Fin.last M) := fun j ↦ by
    rw [hx0, hxM]
    exact ⟨by linarith [(abs_le.mp (ha_bd j)).1, abs_nonneg E],
      by linarith [(abs_le.mp (ha_bd j)).2, abs_nonneg E]⟩
  have hx₀_in : xGrid 0 < x₀ ∧ x₀ < xGrid (Fin.last M) := by
    rw [hx0, hxM]
    exact ⟨by linarith [hx₀_q.1, neg_abs_le E], by linarith [hx₀_q.2, le_abs_self E]⟩
  have hh_y₀ : ∀ m : Fin M, x₀ ∈ Icc (xGrid m.castSucc) (xGrid m.succ) →
      hIn m < y₀ ∧ y₀ < hOut m := fun m hm ↦ by
    have hm1 : 1 ≤ m.val := by
      by_contra h0; have hm0 : m.val = 0 := by omega
      have h2 := hm.2
      rw [show m.succ = ⟨1, by omega⟩ by ext; simp [hm0], hx1] at h2; linarith [hx₀_q.1]
    have hm2 : m.val + 1 < M := by
      by_contra hL'; have hmM : m.val = M - 1 := by omega
      have h1 := hm.1
      rw [show m.castSucc = ⟨M - 1, by omega⟩ by ext; simp [hmM], hxM1] at h1; linarith [hx₀_q.2]
    have hb := (hint_slab m hm1 hm2).2.2.2 x₀ hm
    exact ⟨by linarith [hb.2.2.2], by linarith [hb.1]⟩
  let m1 : Fin M := ⟨1, by omega⟩
  have hm1_val : m1.val = 1 := rfl
  have hm1_slab := hint_slab m1 (by rw [hm1_val]) (by rw [hm1_val]; omega)
  have hm0_wing := hleft_wing ⟨0, by omega⟩ rfl
  have hhOut_step0 : hOut ⟨1, by omega⟩ = hOut ⟨0, by omega⟩ := by
    rw [hm1_slab.2.1, hm0_wing.1, show m1.castSucc = ⟨1, by omega⟩ by ext; rfl, hx1]
  have hhIn_step0 : hIn ⟨1, by omega⟩ = hIn ⟨0, by omega⟩ := by
    rw [hm1_slab.2.2.1, hm0_wing.2, show m1.castSucc = ⟨1, by omega⟩ by ext; rfl, hx1]
  refine ⟨x₀, hx₀_q, fun u v hu _hv ↦ ?_⟩
  set u' := E + u / ((N : ℝ) * ρ)
  set v' := E + v / ((N : ℝ) * ρ)
  have hu'_sq : (N : ℝ) / t * (u' - E) ^ 2 ≤ 1 / 9 := by
    have hu_sq : u ^ 2 ≤ L ^ 2 := by
      rw [sq, sq, ← abs_mul_abs_self u]; exact mul_le_mul hu hu (abs_nonneg u) (by linarith)
    have h1 : (N : ℝ) / t * (u' - E) ^ 2 = u ^ 2 / ((N : ℝ) * t * ρ ^ 2) := by
      simp only [u']; field_simp [hNpos.ne', ht.ne', hρ.ne']; ring
    rw [h1]; exact (div_le_div_of_nonneg_right hu_sq (by positivity)).trans hLt
  set S_main : ℝ := if u' = v' then (N : ℝ) * y₀ / (Real.pi * t)
    else Real.sin ((N : ℝ) * y₀ / t * (u' - v')) / (Real.pi * (u' - v'))
  set I_out : ℂ := ∫ y in Icc (-y₀) y₀,
    staircaseBoundaryIntegral xGrid hOut (fun w ↦ bhIntegrand a E t x₀ u' v' w ⟨x₀, y⟩)
  set I_in : ℂ := ∫ y in (Icc (-y₀) y₀)ᶜ,
    staircaseBoundaryIntegral xGrid hIn (fun w ↦ bhIntegrand a E t x₀ u' v' w ⟨x₀, y⟩)
  have hrep := bhKernelConj_eq_sine_sub_staircase hN hM ha_inj ht E hy₀_pos hstrict ha_in
    hx₀_in (fun m ↦ ⟨lt_of_lt_of_le (by positivity) (hpos_bounds m).1, (hpos_bounds m).2.1⟩)
    hh_y₀ u' v'
  have hdiff_C : ((((N : ℝ) * ρ)⁻¹ * bhKernelConj a E t x₀ u' v' - sineKernel u v : ℝ) : ℂ) =
      ((((N : ℝ) * ρ)⁻¹ * S_main - sineKernel u v : ℝ) : ℂ) -
      ((((N : ℝ) * ρ)⁻¹ : ℝ) : ℂ) * ((N : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I)) *
        (I_out + I_in) := by
    have hS_cast : (S_main : ℂ) =
        if u' = v' then ((N : ℝ) : ℂ) * (y₀ : ℂ) / ((Real.pi : ℂ) * (t : ℂ))
        else (Real.sin ((N : ℝ) * y₀ / t * (u' - v')) : ℂ) /
          ((Real.pi : ℂ) * ((u' : ℂ) - (v' : ℂ))) := by
      simp only [S_main]; split_ifs <;> push_cast <;> rfl
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, hrep,
      ← hS_cast]
    ring
  have htri : |((N : ℝ) * ρ)⁻¹ * bhKernelConj a E t x₀ u' v' - sineKernel u v| ≤
      |((N : ℝ) * ρ)⁻¹ * S_main - sineKernel u v| +
        (1 / (4 * Real.pi ^ 2 * ρ * t)) * (‖I_out‖ + ‖I_in‖) := by
    have hnorm := congrArg norm hdiff_C
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((N : ℝ) * ρ)⁻¹), norm_div,
      Complex.norm_natCast, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, Complex.norm_I, mul_one]
    have hpref : ((N : ℝ) * ρ)⁻¹ * ((N : ℝ) / (4 * Real.pi ^ 2 * t)) =
        1 / (4 * Real.pi ^ 2 * ρ * t) := by
      field_simp [hNpos.ne', hρ.ne', Real.pi_ne_zero, ht.ne']
    rw [hpref]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le I_out I_in) (by positivity))
  set C_w : ℝ := (36 / δ) *
    (20 * Real.exp 6 * Real.sqrt (72 * Real.pi) * δ +
      4 * (R_a + |E| + 9) * Real.exp 1 * (128 * t ^ 2 / ((N : ℝ) ^ 2 * η₀ ^ 4)))
  have hCw_nn : 0 ≤ C_w := by positivity
  set cy : ℝ := (N : ℝ) / (576 * t)
  have hcy : 0 < cy := by positivity
  have hgy_int : Integrable (fun y : ℝ ↦ Real.exp (-cy * (|y| - y₀) ^ 2)) volume :=
    integrable_exp_neg_abs_sub_sq hcy y₀
  have hIout_le : ‖I_out‖ ≤ (∫ y in Icc (-y₀) y₀, Real.exp (-cy * (|y| - y₀) ^ 2)) * C_w := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hgy_int.integrableOn.mul_const C_w)
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ ?_)
    have hbd := norm_staircase_bhIntegrand_le hN hM3 (v' := v') ht hρ_lo hρ_le hρ_ratio hρ_hi_le
      hη₀ hη₀_le ht_small hRa ha_bd rfl hm_im hx₀_q hδ_pos hδ_sq hu'_sq hstrict hx0 hxM hx1 hxM1
      (h := hOut)
      (fun m ↦ ⟨le_trans (hpos_bounds m).1 (hpos_bounds m).2.1.le, (hpos_bounds m).2.2⟩)
      hhOut_step0 (fun m hm1 hm2 ↦ (hint_slab m hm1 hm2).1) (fun m m' hmm' ↦ (hjump m m' hmm').1)
      (fun m z hz hzim ↦ hsep_out_slab m z hz hzim y (abs_le.mpr hy))
      (fun m m' hmm' z hzre hzim ↦ hsep_out_step m m' hmm' z hzre hzim y (abs_le.mpr hy))
      (fun z hzR hzim ↦ hsep_end z hzR hzim y)
      (fun m hm1 hm2 z hz hzim ↦ hphase_int_slab m hm1 hm2 z hz (.inl hzim))
      (fun m m' hmm' z hzre hzim ↦ hphase_int_step m m' hmm' z hzre (.inl hzim))
      (fun m hm z hz hzim ↦ hphase_wing m hm z hz (.inl hzim)) hphase_end
    exact hbd.trans_eq (by simp only [C_w, cy, y₀]; ring)
  have hIin_le : ‖I_in‖ ≤ (∫ y in (Icc (-y₀) y₀)ᶜ, Real.exp (-cy * (|y| - y₀) ^ 2)) * C_w := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hgy_int.integrableOn.mul_const C_w)
      ((ae_restrict_mem measurableSet_Icc.compl).mono fun y hy ↦ ?_)
    have hy_ge : y₀ ≤ |y| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h
      · exact (by linarith : y₀ ≤ -y).trans (neg_le_abs y)
      · exact h.le.trans (le_abs_self y)
    have hbd := norm_staircase_bhIntegrand_le hN hM3 (v' := v') ht hρ_lo hρ_le hρ_ratio hρ_hi_le
      hη₀ hη₀_le ht_small hRa ha_bd rfl hm_im hx₀_q hδ_pos hδ_sq hu'_sq hstrict hx0 hxM hx1 hxM1
      (h := hIn)
      (fun m ↦ ⟨(hpos_bounds m).1, le_trans (hpos_bounds m).2.1.le (hpos_bounds m).2.2⟩)
      hhIn_step0 (fun m hm1 hm2 ↦ (hint_slab m hm1 hm2).1) (fun m m' hmm' ↦ (hjump m m' hmm').2)
      (fun m z hz hzim ↦ hsep_in_slab m z hz hzim y hy_ge)
      (fun m m' hmm' z hzre hzim ↦ hsep_in_step m m' hmm' z hzre hzim y hy_ge)
      (fun z hzR hzim ↦ hsep_end z hzR hzim y)
      (fun m hm1 hm2 z hz hzim ↦ hphase_int_slab m hm1 hm2 z hz (.inr hzim))
      (fun m m' hmm' z hzre hzim ↦ hphase_int_step m m' hmm' z hzre (.inr hzim))
      (fun m hm z hz hzim ↦ hphase_wing m hm z hz (.inr hzim)) hphase_end
    exact hbd.trans_eq (by simp only [C_w, cy, y₀]; ring)
  have hI_sum : ‖I_out‖ + ‖I_in‖ ≤ (48 * Real.sqrt Real.pi * δ) * C_w := by
    have hadd : (∫ y in Icc (-y₀) y₀, Real.exp (-cy * (|y| - y₀) ^ 2)) +
        (∫ y in (Icc (-y₀) y₀)ᶜ, Real.exp (-cy * (|y| - y₀) ^ 2)) =
        ∫ y : ℝ, Real.exp (-cy * (|y| - y₀) ^ 2) :=
      MeasureTheory.integral_add_compl measurableSet_Icc hgy_int
    have hgauss := integral_exp_neg_abs_sub_sq_le hcy y₀
    have hsqrt_cy : 2 * Real.sqrt (Real.pi / cy) = 48 * Real.sqrt Real.pi * δ := by
      rw [show Real.pi / cy = (24 ^ 2 * Real.pi) * (t / (N : ℝ)) by
          simp only [cy]; field_simp [hNpos.ne', ht.ne']; norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24), ← hδ_sq, Real.sqrt_sq hδ_pos.le]; ring
    calc ‖I_out‖ + ‖I_in‖
        ≤ ((∫ y in Icc (-y₀) y₀, Real.exp (-cy * (|y| - y₀) ^ 2)) +
            (∫ y in (Icc (-y₀) y₀)ᶜ, Real.exp (-cy * (|y| - y₀) ^ 2))) * C_w := by
          rw [add_mul]; exact add_le_add hIout_le hIin_le
      _ = (∫ y : ℝ, Real.exp (-cy * (|y| - y₀) ^ 2)) * C_w := by rw [hadd]
      _ ≤ (48 * Real.sqrt Real.pi * δ) * C_w :=
          mul_le_mul_of_nonneg_right (hgauss.trans_eq hsqrt_cy) hCw_nn
  have hrem_le := bh_rem_bound_le hN ht hρ hη₀ hRa hδ_pos rfl hI_sum
  have hsine_le := abs_sine_main_sub_sineKernel_le hN (E := E) ht hρ hy₀_err u v
  have hfinal := htri.trans (add_le_add hsine_le hrem_le)
  simpa only [bhAsympErr_def, ρ, S_main, u', v'] using hfinal

end SteepestDescent

/-! ### Determinant bounds and entrywise perturbation inequalities -/

section DeterminantBounds

/-- Determinant upper bound in terms of the maximum entry magnitude:
`|det A| ≤ k! * M^k` whenever `|A r s| ≤ M`. -/
theorem abs_det_le_of_entry_bound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ r s : Fin k, |A r s| ≤ M) :
    |A.det| ≤ (Nat.factorial k : ℝ) * M ^ k := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (σ : Equiv.Perm (Fin k)) :
      |(Equiv.Perm.sign σ : ℤˣ) • ∏ r : Fin k, A (σ r) r| ≤ M ^ k := by
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    calc (∏ r : Fin k, |A (σ r) r|) ≤ ∏ _r : Fin k, M := by
          gcongr with r _
          exact (hA (σ r) r).trans (by rw [← abs_of_nonneg hM])
      _ = M ^ k := by simp
  exact (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul])

private lemma abs_prod_sub_prod_le : ∀ {k : ℕ} (f g : Fin k → ℝ) {M ε : ℝ},
    1 ≤ M → 0 ≤ ε → (∀ r : Fin k, |f r| ≤ M) → (∀ r : Fin k, |g r| ≤ M) →
    (∀ r : Fin k, |f r - g r| ≤ ε) →
    |∏ r : Fin k, f r - ∏ r : Fin k, g r| ≤ (k : ℝ) * M ^ k * ε
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, f, g, M, ε, hM, hε, hf, hg, hfg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      show f 0 * (∏ r : Fin k, f r.succ) - g 0 * (∏ r : Fin k, g r.succ) =
        (f 0 - g 0) * (∏ r : Fin k, f r.succ) +
          g 0 * ((∏ r : Fin k, f r.succ) - (∏ r : Fin k, g r.succ)) by ring]
    have hM_nn : 0 ≤ M := by linarith
    have hpf : |∏ r : Fin k, f r.succ| ≤ M ^ k := by
      rw [Finset.abs_prod]
      calc (∏ r : Fin k, |f r.succ|) ≤ ∏ _r : Fin k, M := by gcongr with r _; exact hf r.succ
        _ = M ^ k := by simp
    have hih := abs_prod_sub_prod_le (fun r : Fin k ↦ f r.succ) (fun r : Fin k ↦ g r.succ)
      hM hε (fun r ↦ hf r.succ) (fun r ↦ hg r.succ) (fun r ↦ hfg r.succ)
    have h1 : |(f 0 - g 0) * ∏ r : Fin k, f r.succ| ≤ ε * M ^ k := by
      rw [abs_mul]; exact mul_le_mul (hfg 0) hpf (abs_nonneg _) hε
    have h2 : |g 0 * ((∏ r : Fin k, f r.succ) - (∏ r : Fin k, g r.succ))| ≤
        M * ((k : ℝ) * M ^ k * ε) := by
      rw [abs_mul]; exact mul_le_mul (hg 0) hih (abs_nonneg _) hM_nn
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hpow : M ^ k ≤ M ^ (k + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hM_nn k]
    push_cast; rw [pow_succ]
    nlinarith [pow_nonneg hM_nn k, mul_nonneg (pow_nonneg hM_nn k) hε]

/-- Entrywise determinant perturbation bound: if `|A r s|, |B r s| ≤ M` and `|A r s - B r s| ≤ ε`,
then `|det A - det B| ≤ k! * k * (max 1 M)^k * ε`. -/
theorem abs_det_sub_det_le_of_entry_bound {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hA : ∀ r s : Fin k, |A r s| ≤ M)
    (hB : ∀ r s : Fin k, |B r s| ≤ M) (hAB : ∀ r s : Fin k, |A r s - B r s| ≤ ε) :
    |A.det - B.det| ≤ (Nat.factorial k : ℝ) * (k : ℝ) * (max 1 M) ^ k * ε := by
  have hM1 : 1 ≤ max 1 M := le_max_left 1 M
  have hM_le : M ≤ max 1 M := (le_abs_self M).trans ((abs_of_nonneg hM).le.trans (le_max_right 1 M))
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (σ : Equiv.Perm (Fin k)) :
      |(Equiv.Perm.sign σ : ℤˣ) • (∏ r : Fin k, A (σ r) r) -
        (Equiv.Perm.sign σ : ℤˣ) • (∏ r : Fin k, B (σ r) r)| ≤
        (k : ℝ) * (max 1 M) ^ k * ε := by
    rw [← smul_sub, Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    exact abs_prod_sub_prod_le (fun r ↦ A (σ r) r) (fun r ↦ B (σ r) r) hM1 hε
      (fun r ↦ (hA (σ r) r).trans hM_le) (fun r ↦ (hB (σ r) r).trans hM_le)
      (fun r ↦ hAB (σ r) r)
  exact (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    ring)

end DeterminantBounds

/-! ### Diagonal perturbation and bulk correlation universality for `A + √t GUE(N)` -/

section BulkCorrelationAsymptotics

private lemma hasCompactSupport_of_vanish_outside_box {k : ℕ} {L : ℝ}
    {O : (Fin k → ℝ) → ℝ} (hO_supp : ∀ x : Fin k → ℝ, (∃ r, L < |x r|) → O x = 0) :
    HasCompactSupport O := by
  let K : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Icc (-L) L
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_comp.isClosed)
  intro x hx r _
  by_contra hnot
  have hgt : L < |x r| := by
    by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
  exact hx (hO_supp x ⟨r, hgt⟩)

private lemma eigenvalues₀_diagonal_of_strictAnti {N : ℕ} {b : Fin N → ℝ} (hb : StrictAnti b) :
    (fun j : Fin N ↦ (isHermitian_diag_ofReal b).eigenvalues₀
      (j.cast (Fintype.card_fin N).symm)) = b := by
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues₀_diagonal b
  have hanti : Antitone (b ∘ σ) := by
    rw [← hσ]
    intro i j hij
    exact (isHermitian_diag_ofReal b).eigenvalues₀_antitone hij
  have hmono : StrictMono σ := fun i j hij ↦ by
    have hle : σ i ≤ σ j := hb.le_iff_ge.mp (hanti hij.le)
    exact lt_of_le_of_ne hle (σ.injective.ne hij.ne)
  have hmono_inv : StrictMono σ.symm := fun i j hij ↦ by
    by_contra hle; push Not at hle
    have := hmono.monotone hle
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact (not_le_of_gt hij) this
  have hle_apply : ∀ (τ : Equiv.Perm (Fin N)), StrictMono τ → ∀ i : Fin N, i ≤ τ i :=
    fun τ hτ i ↦ by
      rcases i with ⟨n, hn⟩
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have h1 : n ≤ (τ ⟨n, by omega⟩).val := ih (by omega)
        have h2 : (τ ⟨n, by omega⟩).val < (τ ⟨n + 1, hn⟩).val := hτ (by simp [Fin.lt_def])
        change n + 1 ≤ (τ ⟨n + 1, hn⟩).val; omega
  have hσ_id : ∀ j : Fin N, σ j = j := fun j ↦
    le_antisymm (by simpa using hle_apply σ.symm hmono_inv (σ j))
      (hle_apply σ hmono j)
  rw [hσ]; ext j; exact congrArg b (hσ_id j)

private lemma tendsto_integral_empiricalCorrelationSum_perturb
    {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {t ρ L : ℝ} (E : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O)
    (hO_supp : ∀ x : Fin k → ℝ, (∃ r, L < |x r|) → O x = 0) :
    Tendsto
      (fun m : ℕ ↦
        ∫ x : Fin k → ℝ, O x *
          (Matrix.of fun r s : Fin k ↦
            ((N : ℝ) * ρ)⁻¹ *
              brezinHikamiKernel
                (fun j : Fin N ↦
                  hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - ((m : ℝ) + 1)⁻¹ * (j : ℝ))
                t (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ))).det)
      atTop
      (𝓝 (∫ g, empiricalCorrelationSum
            (A + (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
            (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
              (Complex.conj_ofReal (Real.sqrt t))))
            k E ρ O ∂gaussianMatrixMeasure N)) := by
  have hO_comp : HasCompactSupport O := hasCompactSupport_of_vanish_outside_box hO_supp
  obtain ⟨M_O, hM_O⟩ := hO_cont.bounded_above_of_compact_support hO_comp
  let a : Fin N → ℝ := fun j ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)
  let am : ℕ → Fin N → ℝ := fun m j ↦ a j - ((m : ℝ) + 1)⁻¹ * (j : ℝ)
  have ham_strictAnti (m : ℕ) : StrictAnti (am m) := fun i j hij ↦ by
    have ha_le : a j ≤ a i := hA.eigenvalues₀_antitone (by exact hij.le)
    have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    dsimp only [am]; nlinarith
  have hterm_eq :
      (fun m : ℕ ↦
        ∫ x : Fin k → ℝ, O x *
          (Matrix.of fun r s : Fin k ↦
            ((N : ℝ) * ρ)⁻¹ * brezinHikamiKernel (am m) t
              (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ))).det) =
      fun m : ℕ ↦
        ∫ g, empiricalCorrelationSum
          (Matrix.diagonal (fun j : Fin N ↦ (am m j : ℂ)) +
            (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
          ((isHermitian_diag_ofReal (am m)).add
            ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
          k E ρ O ∂gaussianMatrixMeasure N := by
    ext m
    have heig := eigenvalues₀_diagonal_of_strictAnti (ham_strictAnti m)
    have hinj : Function.Injective (fun j : Fin N ↦
        (isHermitian_diag_ofReal (am m)).eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) := by
      rw [heig]; exact (ham_strictAnti m).injective
    have hcor := integral_empiricalCorrelationSum_add_gue_of_hasCompactSupport hN
      (isHermitian_diag_ofReal (am m)) hinj hkN ht E hρ hO_cont hO_comp
    rw [heig] at hcor
    exact hcor.symm
  change Tendsto (fun m : ℕ ↦ ∫ x : Fin k → ℝ, O x *
      (Matrix.of fun r s : Fin k ↦ ((N : ℝ) * ρ)⁻¹ * brezinHikamiKernel (am m) t
        (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ))).det) atTop _
  rw [hterm_eq]
  have hdiag_lim :
      (∫ g, empiricalCorrelationSum
        (A + (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
        k E ρ O ∂gaussianMatrixMeasure N) =
      ∫ g, empiricalCorrelationSum
        (Matrix.diagonal (fun j : Fin N ↦ (a j : ℂ)) +
          (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
        ((isHermitian_diag_ofReal a).add
          ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
        k E ρ O ∂gaussianMatrixMeasure N := by
    let f : (Fin N → ℝ) → ℝ := fun lam ↦
      ∑ e : Fin k ↪ Fin N, O fun r ↦ (N : ℝ) * ρ * (lam (e r) - E)
    have h1 := integral_eigenvalues_add_gue_eq_diagonal hN hA (t := t) f
    simpa only [empiricalCorrelationSum_def, f, a] using h1
  rw [hdiag_lim]
  have hcont_ec : Continuous (fun B : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      empiricalCorrelationSum B.val B.property k E ρ O) := by
    simp_rw [empiricalCorrelationSum_def]; fun_prop
  have hcont_G : Continuous (fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 2 N g) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have h2 : (2 : ℕ) ≠ 1 := by decide
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt]; fun_prop
    · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i]; fun_prop
    · simp_rw [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hgt]; fun_prop
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ (Fintype.card (Fin k ↪ Fin N) : ℝ) * M_O) ?_ (integrable_const _) ?_ ?_
  · intro m
    have hmat_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦
        Matrix.diagonal (fun j : Fin N ↦ (am m j : ℂ)) +
          (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g) :=
      continuous_const.add (hcont_G.const_smul (Real.sqrt t : ℂ))
    exact (hcont_ec.comp (hmat_cont.subtype_mk fun g ↦
      (isHermitian_diag_ofReal (am m)).add
        ((isHermitian_gaussianEnsemble 2 N g).smul
          (Complex.conj_ofReal (Real.sqrt t))))).aestronglyMeasurable
  · intro m
    exact ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs]
      exact abs_empiricalCorrelationSum_le _ _ k E ρ fun x ↦ by
        simpa only [Real.norm_eq_abs] using hM_O x
  · refine ae_of_all _ fun g ↦ ?_
    have hmat_lim : Tendsto
        (fun m : ℕ ↦ Matrix.diagonal (fun j : Fin N ↦ (am m j : ℂ)) +
          (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
        atTop (𝓝 (Matrix.diagonal (fun j : Fin N ↦ (a j : ℂ)) +
          (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · have hseq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hreal : Tendsto (fun m : ℕ ↦ am m i) atTop (𝓝 (a i)) := by
          simpa only [am, zero_mul, sub_zero] using
            tendsto_const_nhds.sub (hseq.mul_const (i : ℝ))
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      · exact tendsto_const_nhds
    have hsub_lim : Tendsto
        (fun m : ℕ ↦ (⟨Matrix.diagonal (fun j : Fin N ↦ (am m j : ℂ)) +
            (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g, (isHermitian_diag_ofReal (am m)).add
              ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t)))⟩ :
          {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian}))
        atTop (𝓝 ⟨Matrix.diagonal (fun j : Fin N ↦ (a j : ℂ)) +
            (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g, (isHermitian_diag_ofReal a).add
              ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t)))⟩) :=
      tendsto_subtype_rng.mpr hmat_lim
    exact (hcont_ec.tendsto _).comp hsub_lim

private lemma eventually_bh_asymptotic_perturb
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E t η₀ L ε_s R_a : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (ht : 0 < t) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (hL : 1 ≤ L) (hε_s : 0 < ε_s) (hRa : 2 ≤ R_a)
    (ha_bd : ∀ j : Fin N, |hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)| ≤ R_a)
    (ht_small : t ≤ η₀ / 8)
    (hδ_le : Real.sqrt (t / (N : ℝ)) ≤
      ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 4) * t)
    (hLt : L ^ 2 / ((N : ℝ) * t * stdSemicircleDensity E ^ 2) ≤ 1 / 9)
    (ht_wing : 2 * t + 2 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) ^ 2 * t +
      |Real.log ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) * t / (2 * (R_a + 4)))| ≤
        η₀ ^ 2 / (4 * t))
    (hm_box : ∀ x ∈ Icc (E - η₀) (E + η₀),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
        (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤
        Real.pi * stdSemicircleDensity E / 16)
    (hm_saddle : ∀ x ∈ Icc (E - 2 * t) (E + 2 * t),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
        (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤ ε_s / 2) :
    ∀ᶠ m : ℕ in atTop,
      let am : Fin N → ℝ := fun j ↦
        hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - ((m : ℝ) + 1)⁻¹ * (j : ℝ)
      ∃ x₀ ∈ Icc (E - η₀ / 4) (E + η₀ / 4),
        ∀ u v : ℝ, |u| ≤ L → |v| ≤ L →
          |((N : ℝ) * stdSemicircleDensity E)⁻¹ *
              bhKernelConj am E t x₀
                (E + u / ((N : ℝ) * stdSemicircleDensity E))
                (E + v / ((N : ℝ) * stdSemicircleDensity E)) -
            sineKernel u v| ≤ bhAsympErr N E t η₀ (R_a + 1) ε_s := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set ρ := stdSemicircleDensity E
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  set η_min := ((7 / 8 : ℝ) * (Real.pi * ρ) / 2) * t
  have hη_min : 0 < η_min := by positivity
  set δ_tol : ℝ := min 1 (min (Real.pi * ρ / 16) (ε_s / 2) * η_min ^ 2)
  have hδ_tol : 0 < δ_tol := by positivity
  have hseq1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * (N : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hseq1.mul_const (N : ℝ)
  filter_upwards [hseq.eventually (Iio_mem_nhds hδ_tol)] with m hm
  let a : Fin N → ℝ := fun j ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)
  let am : Fin N → ℝ := fun j ↦ a j - ((m : ℝ) + 1)⁻¹ * (j : ℝ)
  have ham_inj : Function.Injective am := by
    have hstrict : StrictAnti am := fun i j hij ↦ by
      have ha_le : a j ≤ a i := hA.eigenvalues₀_antitone hij.le
      have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      dsimp only [am]; nlinarith
    exact hstrict.injective
  have hstep_le : ((m : ℝ) + 1)⁻¹ * (N : ℝ) ≤ δ_tol := (Set.mem_Iio.mp hm).le
  have hstep_le1 : ((m : ℝ) + 1)⁻¹ * (N : ℝ) ≤ 1 := hstep_le.trans (min_le_left _ _)
  have hstep_stieltjes : ((m : ℝ) + 1)⁻¹ * (N : ℝ) / η_min ^ 2 ≤
      min (Real.pi * ρ / 16) (ε_s / 2) :=
    (div_le_iff₀ (sq_pos_of_pos hη_min)).mpr (hstep_le.trans (min_le_right _ _))
  have ham_bd : ∀ j : Fin N, |am j| ≤ R_a + 1 := fun j ↦ by
    have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr j.isLt.le
    have hdiff : |((m : ℝ) + 1)⁻¹ * (j : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hj_le (by positivity)).trans hstep_le1
    have htri := abs_sub (a j) (((m : ℝ) + 1)⁻¹ * (j : ℝ))
    dsimp only [am]; linarith [ha_bd j]
  have hstieltjes_diff : ∀ z : ℂ, η_min ≤ z.im →
      ‖empStieltjes am z - empStieltjes a z‖ ≤ min (Real.pi * ρ / 16) (ε_s / 2) := fun z hz ↦ by
    rw [empStieltjes_def, empStieltjes_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
      norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    have hterm (j : Fin N) : ‖((am j : ℂ) - z)⁻¹ - ((a j : ℂ) - z)⁻¹‖ ≤
        ((m : ℝ) + 1)⁻¹ * (N : ℝ) / η_min ^ 2 := by
      have h1 : η_min ≤ ‖(am j : ℂ) - z‖ := by
        have him := Complex.abs_im_le_norm ((am j : ℂ) - z)
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at him
        exact hz.trans ((le_abs_self z.im).trans him)
      have h2 : η_min ≤ ‖(a j : ℂ) - z‖ := by
        have him := Complex.abs_im_le_norm ((a j : ℂ) - z)
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at him
        exact hz.trans ((le_abs_self z.im).trans him)
      have hne1 : (am j : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hη_min h1)
      have hne2 : (a j : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hη_min h2)
      rw [inv_sub_inv hne1 hne2, norm_div, norm_mul,
        show ((a j : ℂ) - z) - ((am j : ℂ) - z) = (((m : ℝ) + 1)⁻¹ * (j : ℝ) : ℝ) by
          simp only [am]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hnum : ((m : ℝ) + 1)⁻¹ * (j : ℝ) ≤ ((m : ℝ) + 1)⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le) (by positivity)
      have hden : η_min ^ 2 ≤ ‖(am j : ℂ) - z‖ * ‖(a j : ℂ) - z‖ := by
        rw [sq]; exact mul_le_mul h1 h2 hη_min.le (norm_nonneg _)
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hη_min) hden
    have hsum : (∑ j : Fin N, ‖((am j : ℂ) - z)⁻¹ - ((a j : ℂ) - z)⁻¹‖) ≤
        (N : ℝ) * (((m : ℝ) + 1)⁻¹ * (N : ℝ) / η_min ^ 2) :=
      (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    exact hstep_stieltjes
  have hwing' : 2 * t + 2 * ((9 / 8 : ℝ) * (Real.pi * ρ)) ^ 2 * t +
      |Real.log ((7 / 8 : ℝ) * (Real.pi * ρ) * t / (2 * ((R_a + 1) + 3)))| ≤
        η₀ ^ 2 / (4 * t) := by
    simpa only [show R_a + 1 + 3 = R_a + 4 by ring] using ht_wing
  exact abs_bhKernelConj_rescaled_sub_sineKernel_le hN ham_inj hE ht hη₀ hη₀_le hL hε_s
    (by linarith) ham_bd ht_small hδ_le hLt hwing'
    (fun x hx y hy ↦ by
      have h1 := (hstieltjes_diff ⟨x, y⟩ hy.1).trans (min_le_left _ _)
      have h2 := hm_box x hx y hy
      have htri := norm_add_le (empStieltjes am ⟨x, y⟩ - empStieltjes a ⟨x, y⟩)
        (empStieltjes a ⟨x, y⟩ - ⟨-E / 2, Real.pi * ρ⟩)
      rw [sub_add_sub_cancel] at htri; linarith)
    (fun x hx y hy ↦ by
      have h1 := (hstieltjes_diff ⟨x, y⟩ hy.1).trans (min_le_right _ _)
      have h2 := hm_saddle x hx y hy
      have htri := norm_add_le (empStieltjes am ⟨x, y⟩ - empStieltjes a ⟨x, y⟩)
        (empStieltjes a ⟨x, y⟩ - ⟨-E / 2, Real.pi * ρ⟩)
      rw [sub_add_sub_cancel] at htri; linarith)

private lemma integrable_mul_det_brezinHikamiKernel {N k : ℕ} (hN : 0 < N)
    (a : Fin N → ℝ) {t E ρ : ℝ} (ht : 0 < t)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_comp : HasCompactSupport O) :
    Integrable (fun x : Fin k → ℝ ↦ O x *
      (Matrix.of fun r s : Fin k ↦ ((N : ℝ) * ρ)⁻¹ *
        brezinHikamiKernel a t (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ))).det)
      volume := by
  have hcont_det : Continuous (fun x : Fin k → ℝ ↦
      (Matrix.of fun r s : Fin k ↦ ((N : ℝ) * ρ)⁻¹ *
        brezinHikamiKernel a t (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ))).det) :=
    (continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_const.mul <|
      (continuous_brezinHikamiKernel hN a ht).comp
        ((continuous_const.add ((continuous_apply r).div_const _)).prodMk
          (continuous_const.add ((continuous_apply s).div_const _)))).matrix_det
  exact (hO_cont.mul hcont_det).integrable_of_hasCompactSupport hO_comp.mul_right

/-- **Bulk `k`-point sine-kernel universality for `A + √t GUE(N)`** (no distinct-eigenvalue
assumption on `A`): for any Hermitian `A` satisfying the local semicircle law on the Biane box
and near the saddle, the expected empirical `k`-point correlation converges to the Dyson
sine-kernel correlation with explicit error bound. -/
theorem abs_integral_empiricalCorrelationSum_add_gue_sub_sine_le
    {N k : ℕ} (hN : 0 < N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E t η₀ L ε_s R_a : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (ht : 0 < t) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (hL : 1 ≤ L) (hε_s : 0 < ε_s) (hRa : 2 ≤ R_a)
    (ha_bd : ∀ j : Fin N, |hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)| ≤ R_a)
    (ht_small : t ≤ η₀ / 8)
    (hδ_le : Real.sqrt (t / (N : ℝ)) ≤
      ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 4) * t)
    (hLt : L ^ 2 / ((N : ℝ) * t * stdSemicircleDensity E ^ 2) ≤ 1 / 9)
    (ht_wing : 2 * t + 2 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) ^ 2 * t +
      |Real.log ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) * t / (2 * (R_a + 4)))| ≤
        η₀ ^ 2 / (4 * t))
    (hm_box : ∀ x ∈ Icc (E - η₀) (E + η₀),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
        (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤
        Real.pi * stdSemicircleDensity E / 16)
    (hm_saddle : ∀ x ∈ Icc (E - 2 * t) (E + 2 * t),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
        (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤ ε_s / 2)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O)
    (hO_supp : ∀ x : Fin k → ℝ, (∃ r, L < |x r|) → O x = 0) :
    |∫ g, empiricalCorrelationSum
        (A + (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
        k E (stdSemicircleDensity E) O ∂gaussianMatrixMeasure N -
      ∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x| ≤
      (∫ x : Fin k → ℝ, |O x|) *
        ((Nat.factorial k : ℝ) * (k : ℝ) *
          (1 + bhAsympErr N E t η₀ (R_a + 1) ε_s) ^ k *
          bhAsympErr N E t η₀ (R_a + 1) ε_s) := by
  set ρ := stdSemicircleDensity E
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  set err := bhAsympErr N E t η₀ (R_a + 1) ε_s
  have herr_nn : 0 ≤ err := bhAsympErr_nonneg ht.le (by linarith) hε_s.le
  have hO_comp : HasCompactSupport O := hasCompactSupport_of_vanish_outside_box hO_supp
  have hO_abs_int : Integrable (fun x : Fin k → ℝ ↦ |O x|) volume :=
    hO_cont.abs.integrable_of_hasCompactSupport hO_comp.norm
  have hsine_int : Integrable (fun x : Fin k → ℝ ↦ O x * sineKernelCorrelation k x) volume :=
    integrable_mul_sineKernelCorrelation hO_cont hO_comp
  have htend := tendsto_integral_empiricalCorrelationSum_perturb (lt_of_lt_of_le hk1 hkN) hkN hA E
    ht hρ hO_cont hO_supp
  have hev := eventually_bh_asymptotic_perturb hN hA hE ht hη₀ hη₀_le hL hε_s hRa ha_bd ht_small
    hδ_le hLt ht_wing hm_box hm_saddle
  refine le_of_tendsto ((htend.sub_const _).abs) ?_
  filter_upwards [hev] with m ⟨x₀, _, hker⟩
  let am : Fin N → ℝ := fun j ↦
    hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - ((m : ℝ) + 1)⁻¹ * (j : ℝ)
  have hdet_int := integrable_mul_det_brezinHikamiKernel hN am (E := E) (ρ := ρ) ht hO_cont hO_comp
  set C_err : ℝ := (Nat.factorial k : ℝ) * (k : ℝ) * (1 + err) ^ k * err
  rw [← Real.norm_eq_abs, ← integral_sub hdet_int hsine_int]
  refine (norm_integral_le_of_norm_le (hO_abs_int.mul_const C_err)
    (ae_of_all _ fun x ↦ ?_)).trans_eq (integral_mul_const C_err _)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  by_cases hbox : ∀ r : Fin k, |x r| ≤ L
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← det_bhKernelConj_eq am E t x₀ ((N : ℝ) * ρ)⁻¹ (fun r ↦ E + x r / ((N : ℝ) * ρ)),
      sineKernelCorrelation_def, sineKernelMatrix_def]
    have hpert := abs_det_sub_det_le_of_entry_bound
      (Matrix.of fun r s : Fin k ↦ ((N : ℝ) * ρ)⁻¹ *
        bhKernelConj am E t x₀ (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ)))
      (Matrix.of fun r s : Fin k ↦ sineKernel (x r) (x s))
      (M := 1 + err) (ε := err) (by linarith) herr_nn
      (fun r s ↦ by
        simp only [Matrix.of_apply]
        have h1 := hker (x r) (x s) (hbox r) (hbox s)
        have h2 := abs_sineKernel_le_one (x r) (x s)
        have htri := abs_add_le (((N : ℝ) * ρ)⁻¹ * bhKernelConj am E t x₀
          (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ)) - sineKernel (x r) (x s))
          (sineKernel (x r) (x s))
        rw [sub_add_cancel] at htri; dsimp only [ρ, am, err] at htri ⊢; linarith)
      (fun r s ↦ by
        simp only [Matrix.of_apply]; exact (abs_sineKernel_le_one _ _).trans (by linarith))
      (fun r s ↦ by simp only [Matrix.of_apply]; exact hker (x r) (x s) (hbox r) (hbox s))
    rwa [max_eq_right (by linarith : (1 : ℝ) ≤ 1 + err)] at hpert
  · push Not at hbox; rw [hO_supp x hbox, abs_zero, zero_mul, zero_mul]

/-- **Nonnegative correlation moment bound** for `A + √t GUE(N)`: when `O ≥ 0` and
`bhAsympErr N E t η₀ (R_a + 1) ε_s ≤ 1`, the expected empirical `k`-point correlation is bounded
by `k! * 2^k * ∫ O`. -/
theorem integral_empiricalCorrelationSum_add_gue_le_of_nonneg
    {N k : ℕ} (hN : 0 < N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E t η₀ L ε_s R_a : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (ht : 0 < t) (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (hL : 1 ≤ L) (hε_s : 0 < ε_s) (hRa : 2 ≤ R_a)
    (ha_bd : ∀ j : Fin N, |hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)| ≤ R_a)
    (ht_small : t ≤ η₀ / 8)
    (hδ_le : Real.sqrt (t / (N : ℝ)) ≤
      ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 4) * t)
    (hLt : L ^ 2 / ((N : ℝ) * t * stdSemicircleDensity E ^ 2) ≤ 1 / 9)
    (ht_wing : 2 * t + 2 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) ^ 2 * t +
      |Real.log ((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) * t / (2 * (R_a + 4)))| ≤
        η₀ ^ 2 / (4 * t))
    (hm_box : ∀ x ∈ Icc (E - η₀) (E + η₀),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
        (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤
        Real.pi * stdSemicircleDensity E / 16)
    (hm_saddle : ∀ x ∈ Icc (E - 2 * t) (E + 2 * t),
      ∀ y ∈ Icc (((7 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E) / 2) * t)
        (4 * ((9 / 8 : ℝ) * (Real.pi * stdSemicircleDensity E)) * t),
      ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
        (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤ ε_s / 2)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O)
    (hO_supp : ∀ x : Fin k → ℝ, (∃ r, L < |x r|) → O x = 0)
    (hO_nn : ∀ x : Fin k → ℝ, 0 ≤ O x)
    (herr_le : bhAsympErr N E t η₀ (R_a + 1) ε_s ≤ 1) :
    ∫ g, empiricalCorrelationSum
        (A + (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
        k E (stdSemicircleDensity E) O ∂gaussianMatrixMeasure N ≤
      (Nat.factorial k : ℝ) * 2 ^ k * ∫ x : Fin k → ℝ, O x := by
  set ρ := stdSemicircleDensity E
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hO_comp : HasCompactSupport O := hasCompactSupport_of_vanish_outside_box hO_supp
  have hO_int : Integrable O volume := hO_cont.integrable_of_hasCompactSupport hO_comp
  have htend := tendsto_integral_empiricalCorrelationSum_perturb (lt_of_lt_of_le hk1 hkN) hkN hA E
    ht hρ hO_cont hO_supp
  have hev := eventually_bh_asymptotic_perturb hN hA hE ht hη₀ hη₀_le hL hε_s hRa ha_bd ht_small
    hδ_le hLt ht_wing hm_box hm_saddle
  refine le_of_tendsto htend ?_
  filter_upwards [hev] with m ⟨x₀, _, hker⟩
  let am : Fin N → ℝ := fun j ↦
    hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - ((m : ℝ) + 1)⁻¹ * (j : ℝ)
  have hdet_int := integrable_mul_det_brezinHikamiKernel hN am (E := E) (ρ := ρ) ht hO_cont hO_comp
  rw [← integral_const_mul]
  refine integral_mono hdet_int (hO_int.const_mul _) fun x ↦ ?_
  by_cases hbox : ∀ r : Fin k, |x r| ≤ L
  · rw [mul_comm ((Nat.factorial k : ℝ) * 2 ^ k) (O x)]
    refine mul_le_mul_of_nonneg_left ?_ (hO_nn x)
    rw [← det_bhKernelConj_eq am E t x₀ ((N : ℝ) * ρ)⁻¹ (fun r ↦ E + x r / ((N : ℝ) * ρ))]
    refine (le_abs_self _).trans (abs_det_le_of_entry_bound _ (by norm_num) fun r s ↦ ?_)
    simp only [Matrix.of_apply]
    have h1 := (hker (x r) (x s) (hbox r) (hbox s)).trans herr_le
    have h2 := abs_sineKernel_le_one (x r) (x s)
    have htri := abs_add_le (((N : ℝ) * ρ)⁻¹ * bhKernelConj am E t x₀
      (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ)) - sineKernel (x r) (x s))
      (sineKernel (x r) (x s))
    rw [sub_add_cancel] at htri; dsimp only [ρ, am] at htri ⊢; linarith
  · push Not at hbox; rw [hO_supp x hbox, zero_mul, mul_zero]

end BulkCorrelationAsymptotics

end ProbabilityTheory
