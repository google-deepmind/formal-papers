module

public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Phase

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Prüfer Upper Bounds and Asymptotic Sharpness for Bessel Derivative Zeros

This module establishes the positive-order Liouville–Olver Prüfer upper bound and asymptotic
sharpness for the positive zeros `Real.besselJDerivNatZero n k` of `J_n'`:

* **Positive-order Prüfer upper bound** (`Real.besselPhase_besselJDerivNatZero_lt`):
  for every `n ≥ 1` and `k : ℕ`, `besselPhase n (besselJDerivNatZero n k) < (k + 1 / 4) * π`,
  proved via the Liouville–Olver Prüfer transformation on `(n, ∞)`.
* **Asymptotic sharpness** (`Real.tendsto_besselPhase_besselJDerivNatZero_sub`):
  for every `n ≥ 1`, `((k + 1 / 4) * π - besselPhase n (besselJDerivNatZero n k)) → 0` as
  `k → ∞`, matching the large-argument Hankel asymptotic phase `x - n * π / 2 - π / 4`.
* **Concrete non-vacuity witness**
  (`Real.besselPhase_one_besselJDerivNatZero_zero_lt_pi_div_four`):
  `besselPhase 1 (besselJDerivNatZero 1 0) < π / 4`.

## Main declarations

* `Real.besselPhase_besselJDerivNatZero_lt`
* `Real.tendsto_besselPhase_besselJDerivNatZero_sub`
* `Real.besselPhase_one_besselJDerivNatZero_zero_lt_pi_div_four`

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

private lemma hasDerivAt_sqrt_sq_sub {c x : ℝ} (h : c ^ 2 < x ^ 2) :
    HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - c ^ 2)) (x / √(x ^ 2 - c ^ 2)) x := by
  have hs : 0 < x ^ 2 - c ^ 2 := sub_pos.mpr h
  refine ((hasDerivAt_sqrt hs.ne').comp x (by simpa using (hasDerivAt_pow 2 x).sub_const (c ^ 2))
    ).congr_deriv ?_
  field_simp [(sqrt_pos.mpr hs).ne']

/-! ### Positive-order Liouville–Olver Prüfer phase and upper bound -/

private def pruferA (n : ℕ) (x : ℝ) : ℝ :=
  √(x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x +
    x ^ 3 * deriv (besselJ (n : ℝ)) x / (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3)

private def pruferB (n : ℕ) (x : ℝ) : ℝ := -x * deriv (besselJ (n : ℝ)) x

private def pruferR (n : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 * (3 * x ^ 2 + 4 * (n : ℝ) ^ 2) / (4 * (x ^ 2 - (n : ℝ) ^ 2) ^ 3)

private def pruferOmega (n : ℕ) (x : ℝ) : ℝ :=
  (√(x ^ 2 - (n : ℝ) ^ 2) / x) *
    (1 - pruferR n x * pruferB n x ^ 2 / (pruferA n x ^ 2 + pruferB n x ^ 2))

private def pruferEta (n : ℕ) (x : ℝ) : ℝ := ∫ t in besselJDerivNatZero n 0..x, pruferOmega n t

private lemma prufer_norm_sq_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    0 < pruferA n x ^ 2 + pruferB n x ^ 2 := by
  have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
  have hp : 0 < √(x ^ 2 - (n : ℝ) ^ 2) := sqrt_pos.mpr (by nlinarith)
  by_contra! hle
  have hA0 : pruferA n x = 0 := by nlinarith [sq_nonneg (pruferA n x), sq_nonneg (pruferB n x)]
  have hB0 : pruferB n x = 0 := by nlinarith [sq_nonneg (pruferA n x), sq_nonneg (pruferB n x)]
  have hd0 : deriv (besselJ (n : ℝ)) x = 0 :=
    (mul_eq_zero.mp hB0).resolve_left (neg_ne_zero.mpr hx0.ne')
  have hJ0 : besselJ (n : ℝ) x = 0 := by
    dsimp only [pruferA] at hA0; rw [hd0, mul_zero, zero_div, add_zero] at hA0
    exact (mul_eq_zero.mp hA0).resolve_left hp.ne'
  exact deriv_besselJ_natCast_ne_zero_of_eq_zero n hx0 hJ0 hd0

private def pruferDerivA (n : ℕ) (x : ℝ) : ℝ :=
  (x / (2 * √(x ^ 2 - (n : ℝ) ^ 2))) * besselJ (n : ℝ) x +
    (√(x ^ 2 - (n : ℝ) ^ 2) + x ^ 2 / √(x ^ 2 - (n : ℝ) ^ 2) ^ 3 -
      3 * x ^ 4 / (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 5)) * deriv (besselJ (n : ℝ)) x

private def pruferDerivB (n : ℕ) (x : ℝ) : ℝ := (x ^ 2 - (n : ℝ) ^ 2) / x * besselJ (n : ℝ) x

private lemma hasDerivAt_pruferA_pruferB {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    HasDerivAt (pruferA n) (pruferDerivA n x) x ∧
      HasDerivAt (pruferB n) (pruferDerivB n x) x := by
  have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
  have hs_pos : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
  set p : ℝ := √(x ^ 2 - (n : ℝ) ^ 2)
  have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
  have hp_sq : p ^ 2 = x ^ 2 - (n : ℝ) ^ 2 := sq_sqrt hs_pos.le
  have hJd : HasDerivAt (besselJ (n : ℝ)) (deriv (besselJ (n : ℝ)) x) x :=
    (analyticAt_besselJ_natCast n x).differentiableAt.hasDerivAt
  have hdJd : HasDerivAt (deriv (besselJ (n : ℝ))) (deriv (deriv (besselJ (n : ℝ))) x) x :=
    (analyticAt_besselJ_natCast n x).deriv.differentiableAt.hasDerivAt
  have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) x
  rw [Int.cast_natCast] at ho
  have hB : HasDerivAt (pruferB n) (pruferDerivB n x) x := by
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).neg
    refine (hneg.fun_mul hdJd).congr_deriv ?_
    change (-1) * deriv (besselJ (n : ℝ)) x + (-x) * deriv (deriv (besselJ (n : ℝ))) x =
      (x ^ 2 - (n : ℝ) ^ 2) / x * besselJ (n : ℝ) x
    field_simp [hx0.ne']; linear_combination -ho
  have hp_d : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - (n : ℝ) ^ 2)) (x / p) x :=
    hasDerivAt_sqrt_sq_sub (c := (n : ℝ)) (x := x) (by nlinarith)
  have hp3_d : HasDerivAt (fun y : ℝ ↦ 2 * √(y ^ 2 - (n : ℝ) ^ 2) ^ 3) (6 * p * x) x := by
    refine ((hp_d.pow 3).const_mul 2).congr_deriv ?_
    change 2 * (↑3 * p ^ (3 - 1) * (x / p)) = 6 * p * x; field_simp [hp_pos.ne']; ring
  have hnum_d : HasDerivAt (fun y : ℝ ↦ y ^ 3 * deriv (besselJ (n : ℝ)) y)
      (2 * x ^ 2 * deriv (besselJ (n : ℝ)) x -
        x * (x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x) x := by
    refine ((hasDerivAt_pow 3 x).fun_mul hdJd).congr_deriv ?_
    change ↑3 * x ^ (3 - 1) * deriv (besselJ (n : ℝ)) x +
      x ^ 3 * deriv (deriv (besselJ (n : ℝ))) x =
      2 * x ^ 2 * deriv (besselJ (n : ℝ)) x - x * (x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x
    linear_combination x * ho
  have hA : HasDerivAt (pruferA n) (pruferDerivA n x) x := by
    have hden_ne : 2 * p ^ 3 ≠ 0 := by positivity
    refine ((hp_d.fun_mul hJd).fun_add (hnum_d.fun_div hp3_d hden_ne)).congr_deriv ?_
    change (x / p * besselJ (n : ℝ) x + p * deriv (besselJ (n : ℝ)) x) +
        ((2 * x ^ 2 * deriv (besselJ (n : ℝ)) x -
            x * (x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x) * (2 * p ^ 3) -
          x ^ 3 * deriv (besselJ (n : ℝ)) x * (6 * p * x)) / (2 * p ^ 3) ^ 2 =
      (x / (2 * p)) * besselJ (n : ℝ) x +
        (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * deriv (besselJ (n : ℝ)) x
    have h1 : (2 * p ^ 5) * ((x / p * besselJ (n : ℝ) x + p * deriv (besselJ (n : ℝ)) x) +
        ((2 * x ^ 2 * deriv (besselJ (n : ℝ)) x -
            x * (x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x) * (2 * p ^ 3) -
          x ^ 3 * deriv (besselJ (n : ℝ)) x * (6 * p * x)) / (2 * p ^ 3) ^ 2) =
        (2 * p ^ 5) * ((x / (2 * p)) * besselJ (n : ℝ) x +
          (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * deriv (besselJ (n : ℝ)) x) := by
      field_simp [hp_pos.ne']
      linear_combination (2 * p ^ 2 * x * besselJ (n : ℝ) x) * hp_sq
    exact mul_left_cancel₀ (by positivity) h1
  exact ⟨hA, hB⟩

private lemma prufer_wronskian_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    (pruferA n x * pruferDerivB n x - pruferDerivA n x * pruferB n x) /
      (pruferA n x ^ 2 + pruferB n x ^ 2) = pruferOmega n x := by
  have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
  have hs_pos : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
  set p : ℝ := √(x ^ 2 - (n : ℝ) ^ 2)
  have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
  have hp_sq : p ^ 2 = x ^ 2 - (n : ℝ) ^ 2 := sq_sqrt hs_pos.le
  have hnorm_pos : 0 < pruferA n x ^ 2 + pruferB n x ^ 2 := prufer_norm_sq_pos hn hx
  set J := besselJ (n : ℝ) x; set dJ := deriv (besselJ (n : ℝ)) x
  have hnum : pruferA n x * pruferDerivB n x - pruferDerivA n x * pruferB n x =
      (p / x) * (pruferA n x ^ 2 + pruferB n x ^ 2 -
        (x ^ 2 * (3 * x ^ 2 + 4 * (n : ℝ) ^ 2) / (4 * p ^ 6)) * pruferB n x ^ 2) := by
    change (p * J + x ^ 3 * dJ / (2 * p ^ 3)) * ((x ^ 2 - (n : ℝ) ^ 2) / x * J) -
      (((x / (2 * p)) * J +
        (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * dJ) * (-x * dJ)) =
      (p / x) * ((p * J + x ^ 3 * dJ / (2 * p ^ 3)) ^ 2 + (-x * dJ) ^ 2 -
        (x ^ 2 * (3 * x ^ 2 + 4 * (n : ℝ) ^ 2) / (4 * p ^ 6)) * (-x * dJ) ^ 2)
    rw [← hp_sq]
    have hmul : (4 * x * p ^ 5) *
        ((p * J + x ^ 3 * dJ / (2 * p ^ 3)) * (p ^ 2 / x * J) -
          (((x / (2 * p)) * J +
            (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * dJ) * (-x * dJ))) =
        (4 * x * p ^ 5) *
          ((p / x) * ((p * J + x ^ 3 * dJ / (2 * p ^ 3)) ^ 2 + (-x * dJ) ^ 2 -
            (x ^ 2 * (3 * x ^ 2 + 4 * (n : ℝ) ^ 2) / (4 * p ^ 6)) * (-x * dJ) ^ 2)) := by
      field_simp [hx0.ne', hp_pos.ne']
      linear_combination (16 * x ^ 4 * dJ ^ 2) * hp_sq
    exact mul_left_cancel₀ (by positivity) hmul
  have hp6 : (x ^ 2 - (n : ℝ) ^ 2) ^ 3 = p ^ 6 := by rw [← hp_sq]; ring
  change _ = (p / x) * (1 - (x ^ 2 * (3 * x ^ 2 + 4 * (n : ℝ) ^ 2) /
    (4 * (x ^ 2 - (n : ℝ) ^ 2) ^ 3)) * pruferB n x ^ 2 / (pruferA n x ^ 2 + pruferB n x ^ 2))
  rw [hp6, hnum]; field_simp [hx0.ne', hnorm_pos.ne']

private lemma continuousOn_pruferOmega {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (pruferOmega n) (Ioi (n : ℝ)) := fun x (hx : (n : ℝ) < x) ↦ by
  have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
  have hs_pos : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
  have hcA := (hasDerivAt_pruferA_pruferB hn hx).1.continuousAt
  have hcB := (hasDerivAt_pruferA_pruferB hn hx).2.continuousAt
  have hcR : ContinuousAt (pruferR n) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hc1 : ContinuousAt (fun y : ℝ ↦ √(y ^ 2 - (n : ℝ) ^ 2) / y) x :=
    ContinuousAt.div ((continuous_sqrt.comp (by fun_prop)).continuousAt) continuousAt_id hx0.ne'
  exact (hc1.mul (continuousAt_const.sub ((hcR.mul (hcB.pow 2)).div
    ((hcA.pow 2).add (hcB.pow 2)) (prufer_norm_sq_pos hn hx).ne'))).continuousWithinAt

private lemma hasDerivAt_pruferEta {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    HasDerivAt (pruferEta n) (pruferOmega n x) x := by
  have hsub : uIcc (besselJDerivNatZero n 0) x ⊆ Ioi (n : ℝ) := fun t ht ↦
    lt_of_lt_of_le (lt_min (natCast_lt_besselJDerivNatZero hn 0) hx) ht.1
  exact intervalIntegral.integral_hasDerivAt_right
    (((continuousOn_pruferOmega hn).mono hsub).intervalIntegrable)
    ((continuousOn_pruferOmega hn).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((continuousOn_pruferOmega hn).continuousAt (isOpen_Ioi.mem_nhds hx))

private lemma prufer_polar_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    pruferA n x = √(pruferA n x ^ 2 + pruferB n x ^ 2) * cos (pruferEta n x) ∧
    pruferB n x = √(pruferA n x ^ 2 + pruferB n x ^ 2) * sin (pruferEta n x) := by
  let u : ℝ → ℝ := fun t ↦ pruferA n t / √(pruferA n t ^ 2 + pruferB n t ^ 2)
  let v : ℝ → ℝ := fun t ↦ pruferB n t / √(pruferA n t ^ 2 + pruferB n t ^ 2)
  let F : ℝ → ℝ := fun t ↦ (u t - cos (pruferEta n t)) ^ 2 + (v t - sin (pruferEta n t)) ^ 2
  have hF_deriv : ∀ t ∈ Ioi (n : ℝ), HasDerivAt F 0 t := fun t (ht : (n : ℝ) < t) ↦ by
    obtain ⟨hdA, hdB⟩ := hasDerivAt_pruferA_pruferB hn ht
    have hw := prufer_wronskian_eq hn ht
    set A := pruferA n t; set B := pruferB n t
    set dA := pruferDerivA n t; set dB := pruferDerivB n t
    set N : ℝ := A ^ 2 + B ^ 2
    have hN_pos : 0 < N := prufer_norm_sq_pos hn ht
    set r : ℝ := √N
    have hr_pos : 0 < r := sqrt_pos.mpr hN_pos
    have hr_sq : r ^ 2 = A ^ 2 + B ^ 2 := sq_sqrt hN_pos.le
    have hN_d := ((hdA.pow 2).fun_add (hdB.pow 2)).congr_deriv
      (show ↑2 * A ^ (2 - 1) * dA + ↑2 * B ^ (2 - 1) * dB = 2 * A * dA + 2 * B * dB by ring)
    have hr_d : HasDerivAt (fun y : ℝ ↦ √(pruferA n y ^ 2 + pruferB n y ^ 2))
        ((A * dA + B * dB) / r) t :=
      ((hasDerivAt_sqrt hN_pos.ne').comp t hN_d).congr_deriv (by field_simp [hr_pos.ne']; ring)
    have hu_d : HasDerivAt u ((-B * (A * dB - dA * B)) / (r * N)) t := by
      refine (hdA.fun_div hr_d hr_pos.ne').congr_deriv ?_
      change (dA * r - A * ((A * dA + B * dB) / r)) / r ^ 2 = (-B * (A * dB - dA * B)) / (r * N)
      field_simp [hr_pos.ne', hN_pos.ne']; dsimp only [N]; rw [hr_sq]; ring
    have hv_d : HasDerivAt v ((A * (A * dB - dA * B)) / (r * N)) t := by
      refine (hdB.fun_div hr_d hr_pos.ne').congr_deriv ?_
      change (dB * r - B * ((A * dA + B * dB) / r)) / r ^ 2 = (A * (A * dB - dA * B)) / (r * N)
      field_simp [hr_pos.ne', hN_pos.ne']; dsimp only [N]; rw [hr_sq]; ring
    have heta_d := hasDerivAt_pruferEta hn ht
    refine (((hu_d.fun_sub heta_d.cos).pow 2).fun_add
      ((hv_d.fun_sub heta_d.sin).pow 2)).congr_deriv ?_
    change ↑2 * (A / r - cos (pruferEta n t)) ^ (2 - 1) *
        ((-B * (A * dB - dA * B)) / (r * N) - -sin (pruferEta n t) * pruferOmega n t) +
      ↑2 * (B / r - sin (pruferEta n t)) ^ (2 - 1) *
        ((A * (A * dB - dA * B)) / (r * N) - cos (pruferEta n t) * pruferOmega n t) = 0
    rw [(div_eq_iff hN_pos.ne').mp hw]; field_simp [hr_pos.ne', hN_pos.ne']; ring
  have ha0 : (n : ℝ) < besselJDerivNatZero n 0 := natCast_lt_besselJDerivNatZero hn 0
  have hcont : ContinuousOn F (Ioi (n : ℝ)) :=
    fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn F (Ioi (n : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) hcont
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn F (Ioi (n : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) hcont
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hFx_eq : F x = F (besselJDerivNatZero n 0) := by
    rcases le_total x (besselJDerivNatZero n 0) with hle | hle
    · exact le_antisymm (hmono hx ha0 hle) (hanti hx ha0 hle)
    · exact le_antisymm (hanti ha0 hx hle) (hmono ha0 hx hle)
  have hFa0 : F (besselJDerivNatZero n 0) = 0 := by
    set a₀ := besselJDerivNatZero n 0
    have hd0 : deriv (besselJ (n : ℝ)) a₀ = 0 := deriv_besselJ_besselJDerivNatZero n 0
    have hJpos : 0 < besselJ (n : ℝ) a₀ := by
      have hne : besselJ (n : ℝ) a₀ ≠ 0 := fun h0 ↦
        deriv_besselJ_natCast_ne_zero_of_eq_zero n (besselJDerivNatZero_pos n 0) h0 hd0
      have hnn : 0 ≤ besselJ (n : ℝ) a₀ := by
        rw [← iSup_abs_besselJ_eq_first_deriv_zero hn]
        exact (abs_nonneg (besselJ (n : ℝ) 0)).trans (le_ciSup ⟨|besselJ (n : ℝ) a₀|,
          forall_mem_range.mpr (abs_besselJ_le_abs_besselJ_first_deriv_zero hn)⟩ 0)
      exact lt_of_le_of_ne hnn hne.symm
    have hAa0 : 0 < pruferA n a₀ := by
      dsimp only [pruferA]; rw [hd0, mul_zero, zero_div, add_zero]
      exact mul_pos (sqrt_pos.mpr (by nlinarith)) hJpos
    dsimp only [F, u, v]
    rw [show pruferEta n a₀ = 0 by rw [pruferEta, intervalIntegral.integral_same],
      cos_zero, sin_zero, show pruferB n a₀ = 0 by simp [pruferB, hd0],
      zero_pow two_ne_zero, add_zero, zero_div, sub_zero, sqrt_sq hAa0.le, div_self hAa0.ne',
      sub_self]
    norm_num
  have hFx : F x = 0 := hFx_eq.trans hFa0
  have hu_eq : u x = cos (pruferEta n x) := by
    nlinarith [sq_nonneg (u x - cos (pruferEta n x)), sq_nonneg (v x - sin (pruferEta n x))]
  have hv_eq : v x = sin (pruferEta n x) := by
    nlinarith [sq_nonneg (u x - cos (pruferEta n x)), sq_nonneg (v x - sin (pruferEta n x))]
  have hr_ne : √(pruferA n x ^ 2 + pruferB n x ^ 2) ≠ 0 :=
    (sqrt_pos.mpr (prufer_norm_sq_pos hn hx)).ne'
  dsimp only [u, v] at hu_eq hv_eq
  exact ⟨((div_eq_iff hr_ne).mp hu_eq).trans (mul_comm _ _),
    ((div_eq_iff hr_ne).mp hv_eq).trans (mul_comm _ _)⟩

private lemma prufer_deriv_zero_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    deriv (besselJ (n : ℝ)) x = 0 ↔ sin (pruferEta n x) = 0 := by
  have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
  have hr : 0 < √(pruferA n x ^ 2 + pruferB n x ^ 2) := sqrt_pos.mpr (prufer_norm_sq_pos hn hx)
  have hv := (prufer_polar_eq hn hx).2
  change -x * deriv (besselJ (n : ℝ)) x =
    √(pruferA n x ^ 2 + pruferB n x ^ 2) * sin (pruferEta n x) at hv
  exact ⟨fun hd ↦ (mul_eq_zero.mp (by rw [← hv, hd, mul_zero])).resolve_left hr.ne',
    fun hs ↦ (mul_eq_zero.mp (by rwa [hs, mul_zero] at hv)).resolve_left (neg_ne_zero.mpr hx0.ne')⟩

private lemma pruferEta_besselJDerivNatZero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    pruferEta n (besselJDerivNatZero n k) = (k : ℝ) * π ∧
      (∀ x ∈ Ioo (besselJDerivNatZero n k) (besselJDerivNatZero n (k + 1)),
        (k : ℝ) * π < pruferEta n x ∧ pruferEta n x < ((k : ℝ) + 1) * π) := by
  have hd_pos_at_root : ∀ x > (n : ℝ), deriv (besselJ (n : ℝ)) x = 0 → 0 < pruferOmega n x :=
    fun x hx hd ↦ by
      have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
      dsimp only [pruferOmega, pruferB]
      rw [hd, mul_zero, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, mul_one]
      exact div_pos (sqrt_pos.mpr (by nlinarith)) hx0
  have hstep : ∀ k : ℕ, pruferEta n (besselJDerivNatZero n k) = (k : ℝ) * π →
      (∀ x ∈ Ioo (besselJDerivNatZero n k) (besselJDerivNatZero n (k + 1)),
        (k : ℝ) * π < pruferEta n x ∧ pruferEta n x < ((k : ℝ) + 1) * π) ∧
      pruferEta n (besselJDerivNatZero n (k + 1)) = ((k + 1 : ℕ) : ℝ) * π := by
    intro k ih
    set a := besselJDerivNatZero n k; set b := besselJDerivNatZero n (k + 1)
    have ha_gt : (n : ℝ) < a := natCast_lt_besselJDerivNatZero hn k
    have hab : a < b := strictMono_besselJDerivNatZero n (Nat.lt_succ_self k)
    have hb_gt : (n : ℝ) < b := ha_gt.trans hab
    have hda : deriv (besselJ (n : ℝ)) a = 0 := deriv_besselJ_besselJDerivNatZero n k
    have hdb : deriv (besselJ (n : ℝ)) b = 0 := deriv_besselJ_besselJDerivNatZero n (k + 1)
    have hne : ∀ x ∈ Ioo a b, sin (pruferEta n x) ≠ 0 := fun x hx hs ↦ by
      have hd := (prufer_deriv_zero_iff hn (ha_gt.trans hx.1)).mpr hs
      have hle : b ≤ x := by
        dsimp only [b]; rw [besselJDerivNatZero_succ]
        exact csInf_le ⟨a, fun _ hy ↦ hy.1.le⟩ ⟨hx.1, hd⟩
      linarith [hx.2]
    have hcont_eta : ContinuousOn (pruferEta n) (Icc a b) :=
      fun x hx ↦ (hasDerivAt_pruferEta hn (ha_gt.trans_le hx.1)).continuousAt.continuousWithinAt
    have hgt_near : ∀ᶠ x in 𝓝[>] a, (k : ℝ) * π < pruferEta n x := by
      have hpos_a : 0 < pruferOmega n a := hd_pos_at_root a ha_gt hda
      have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
      have hslope :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_pruferEta hn ha_gt)).mono_left
          (nhdsWithin_mono 0 hsub)
      have hev := hslope.eventually (Ioi_mem_nhds (half_lt_self hpos_a))
      have hcont_sub : Continuous (fun x : ℝ ↦ x - a) := continuous_id.sub continuous_const
      have h0 : Tendsto (fun x : ℝ ↦ x - a) (𝓝[>] a) (𝓝 0) := by
        simpa [sub_self] using (hcont_sub.tendsto a).mono_left nhdsWithin_le_nhds
      have hshift : Tendsto (fun x : ℝ ↦ x - a) (𝓝[>] a) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨h0, by filter_upwards [self_mem_nhdsWithin] with x (hx : a < x) using sub_pos.mpr hx⟩
      filter_upwards [hshift.eventually hev, self_mem_nhdsWithin] with x hx (hax : a < x)
      dsimp only [smul_eq_mul] at hx; rw [show a + (x - a) = x by ring, ih] at hx
      have hpos_sub : 0 < x - a := sub_pos.mpr hax
      have hm := mul_lt_mul_of_pos_left hx hpos_sub
      rw [← mul_assoc, mul_inv_cancel₀ hpos_sub.ne', one_mul] at hm; nlinarith
    obtain ⟨x₀, hx₀_gt_kpi, hx₀_mem⟩ := (hgt_near.and (Ioo_mem_nhdsGT hab)).exists
    have hlt_all : ∀ x ∈ Ioo a b,
        (k : ℝ) * π < pruferEta n x ∧ pruferEta n x < ((k : ℝ) + 1) * π := by
      have hx₀_upper : pruferEta n x₀ < ((k : ℝ) + 1) * π := by
        by_contra! hge
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx₀_mem.1.le
          (hcont_eta.mono (Icc_subset_Icc_right hx₀_mem.2.le)) ⟨by rw [ih]; linarith [pi_pos], hge⟩
        have hc_gt : a < c := lt_of_le_of_ne hc.1 fun h ↦ by rw [← h, ih] at hce; linarith [pi_pos]
        exact hne c ⟨hc_gt, lt_of_le_of_lt hc.2 hx₀_mem.2⟩
          (by rw [hce, show ((k : ℝ) + 1) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring,
            sin_nat_mul_pi])
      intro x hx; constructor
      · by_contra! hle
        obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value hx hx₀_mem
          (hcont_eta.mono Ioo_subset_Icc_self) ⟨hle, hx₀_gt_kpi.le⟩
        exact hne c hc (by rw [hce, sin_nat_mul_pi])
      · by_contra! hge
        obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value hx₀_mem hx
          (hcont_eta.mono Ioo_subset_Icc_self) ⟨hx₀_upper.le, hge⟩
        exact hne c hc (by
          rw [hce, show ((k : ℝ) + 1) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring,
            sin_nat_mul_pi])
    refine ⟨hlt_all, ?_⟩
    have htend_b : Tendsto (pruferEta n) (𝓝[<] b) (𝓝 (pruferEta n b)) :=
      (hasDerivAt_pruferEta hn hb_gt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hb_ge : (k : ℝ) * π ≤ pruferEta n b := ge_of_tendsto htend_b
      (by filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hlt_all x hx).1.le)
    have hb_le : pruferEta n b ≤ ((k : ℝ) + 1) * π := le_of_tendsto htend_b
      (by filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hlt_all x hx).2.le)
    have hb_ne_low : pruferEta n b ≠ (k : ℝ) * π := fun heq ↦ by
      have hpos_b : 0 < pruferOmega n b := hd_pos_at_root b hb_gt hdb
      have hsub : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_lt ht
      have hslope :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_pruferEta hn hb_gt)).mono_left
          (nhdsWithin_mono 0 hsub)
      have hev := hslope.eventually (Ioi_mem_nhds (half_lt_self hpos_b))
      have hcont_sub : Continuous (fun x : ℝ ↦ x - b) := continuous_id.sub continuous_const
      have h0 : Tendsto (fun x : ℝ ↦ x - b) (𝓝[<] b) (𝓝 0) := by
        simpa [sub_self] using (hcont_sub.tendsto b).mono_left nhdsWithin_le_nhds
      have hshift : Tendsto (fun x : ℝ ↦ x - b) (𝓝[<] b) (𝓝[<] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨h0, by filter_upwards [self_mem_nhdsWithin] with x (hx : x < b) using sub_neg.mpr hx⟩
      obtain ⟨x, ⟨hx_sl, hxb⟩, hx_mem⟩ :=
        ((hshift.eventually hev).and (self_mem_nhdsWithin)).and (Ioo_mem_nhdsLT hab) |>.exists
      dsimp only [smul_eq_mul] at hx_sl; rw [show b + (x - b) = x by ring, heq] at hx_sl
      have hneg : x - b < 0 := sub_neg.mpr hxb
      have hm := mul_lt_mul_of_neg_left hx_sl hneg
      rw [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hm; nlinarith [(hlt_all x hx_mem).1]
    obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp ((prufer_deriv_zero_iff hn hb_gt).mp hdb)
    have hm_gt : (k : ℤ) < m := by
      by_contra! hle
      exact hb_ne_low (le_antisymm
        (hm ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hle) pi_pos.le) hb_ge)
    have hm_le : m ≤ (k : ℤ) + 1 := by
      by_contra! hgt
      linarith [pi_pos, hm,
        mul_le_mul_of_nonneg_right (show (k : ℝ) + 2 ≤ (m : ℝ) by exact_mod_cast hgt) pi_pos.le]
    have hm_eq : m = (k : ℤ) + 1 := by omega
    rw [← hm, hm_eq]; push_cast; ring
  have heq_all : ∀ k : ℕ, pruferEta n (besselJDerivNatZero n k) = (k : ℝ) * π := fun k ↦ by
    induction k with
    | zero => rw [pruferEta, intervalIntegral.integral_same]; simp
    | succ k ih => exact (hstep k ih).2
  exact ⟨heq_all k, (hstep k (heq_all k)).1⟩

private lemma strictAntiOn_pruferEta_sub_besselPhase {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x : ℝ ↦ pruferEta n x - besselPhase n x)
      (Ici (besselJDerivNatZero n 0)) := by
  set a₀ := besselJDerivNatZero n 0
  have ha₀ : (n : ℝ) < a₀ := natCast_lt_besselJDerivNatZero hn 0
  have hderiv : ∀ x ∈ Ici a₀,
      HasDerivAt (fun y : ℝ ↦ pruferEta n y - besselPhase n y)
        (-(√(x ^ 2 - (n : ℝ) ^ 2) / x * pruferR n x *
          (pruferB n x ^ 2 / (pruferA n x ^ 2 + pruferB n x ^ 2)))) x := fun x (hx : a₀ ≤ x) ↦ by
    have hxn : (n : ℝ) < x := ha₀.trans_le hx
    exact ((hasDerivAt_pruferEta hn hxn).fun_sub (hasDerivAt_besselPhase hn hxn)).congr_deriv
      (by dsimp only [pruferOmega]; ring)
  have hanti : AntitoneOn (fun x : ℝ ↦ pruferEta n x - besselPhase n x) (Ici a₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a₀)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ by
        have hxn : (n : ℝ) < x := ha₀.trans_le (interior_subset hx)
        have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hxn
        have hs_pos : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
        have hR : 0 ≤ pruferR n x := by dsimp only [pruferR]; positivity
        have hN : 0 < pruferA n x ^ 2 + pruferB n x ^ 2 := prufer_norm_sq_pos hn hxn
        linarith [show 0 ≤ √(x ^ 2 - (n : ℝ) ^ 2) / x * pruferR n x *
          (pruferB n x ^ 2 / (pruferA n x ^ 2 + pruferB n x ^ 2)) by positivity]
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hanti hx hy hxy.le) fun heq ↦ ?_
  have hc_mid : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
  have hconst_mid : ∀ t ∈ Icc x y,
      pruferEta n t - besselPhase n t = pruferEta n x - besselPhase n x := fun t ht ↦ by
    have h1 := hanti hx (hx.trans ht.1) ht.1; have h2 := hanti (hx.trans ht.1) hy ht.2
    have heq' : pruferEta n y - besselPhase n y = pruferEta n x - besselPhase n x := heq
    linarith
  have hdJ_zero : ∀ t ∈ Ioo x y, deriv (besselJ (n : ℝ)) t = 0 := fun t ht ↦ by
    have htn : (n : ℝ) < t := ha₀.trans_le (hx.trans ht.1.le)
    have ht0 : 0 < t := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans htn
    have hs_pos : 0 < t ^ 2 - (n : ℝ) ^ 2 := by nlinarith
    have hR_pos : 0 < pruferR n t := by dsimp only [pruferR]; positivity
    have hN_pos : 0 < pruferA n t ^ 2 + pruferB n t ^ 2 := prufer_norm_sq_pos hn htn
    have hev : (fun z : ℝ ↦ pruferEta n z - besselPhase n z) =ᶠ[𝓝 t]
        fun _ ↦ pruferEta n x - besselPhase n x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
      exact hconst_mid z (Ioo_subset_Icc_self hz)
    have hd1 := (hderiv t (hx.trans ht.1.le)).deriv
    rw [((hasDerivAt_const t _).congr_of_eventuallyEq hev).deriv] at hd1
    have hprod0 : (√(t ^ 2 - (n : ℝ) ^ 2) / t * pruferR n t) *
        (pruferB n t ^ 2 / (pruferA n t ^ 2 + pruferB n t ^ 2)) = 0 := by linarith
    have hB0 : pruferB n t = 0 := sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_left (by positivity))).resolve_right
        hN_pos.ne')
    exact (mul_eq_zero.mp hB0).resolve_left (neg_ne_zero.mpr ht0.ne')
  have han_d : AnalyticOnNhd ℝ (deriv (besselJ (n : ℝ))) univ :=
    fun z _ ↦ (analyticAt_besselJ_natCast n z).deriv
  exact deriv_besselJ_besselJNatZero_ne_zero n le_rfl
    (han_d.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial
      (by filter_upwards [Ioo_mem_nhds hc_mid.1 hc_mid.2] with z hz using hdJ_zero z hz)
      (mem_univ _))

private lemma tendsto_besselPhase_sub_hankelPhase {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ besselPhase n x - (x - (n : ℝ) * π / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ √(x ^ 2 - (n : ℝ) ^ 2) - x) atTop (𝓝 0) := by
    have hev : (fun x : ℝ ↦ √(x ^ 2 - (n : ℝ) ^ 2) - x) =ᶠ[atTop]
        fun x : ℝ ↦ -((n : ℝ) ^ 2) / (√(x ^ 2 - (n : ℝ) ^ 2) + x) := by
      filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
      have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
      rw [eq_div_iff (by positivity : √(x ^ 2 - (n : ℝ) ^ 2) + x ≠ 0)]
      linear_combination sq_sqrt (by nlinarith : 0 ≤ x ^ 2 - (n : ℝ) ^ 2)
    rw [tendsto_congr' hev]
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ (n : ℝ) ^ 2 / x) ?_
      (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
    have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
    rw [norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0 < √(x ^ 2 - (n : ℝ) ^ 2) + x)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hx0
      (by linarith [sqrt_nonneg (x ^ 2 - (n : ℝ) ^ 2)])
  have h2 : Tendsto (fun x : ℝ ↦ (n : ℝ) * arcsin ((n : ℝ) / x)) atTop (𝓝 0) := by
    simpa using ((continuous_arcsin.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id)).const_mul (n : ℝ)
  refine (by simpa using h1.add h2 : Tendsto (fun x : ℝ ↦ (√(x ^ 2 - (n : ℝ) ^ 2) - x) +
    (n : ℝ) * arcsin ((n : ℝ) / x)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
  rw [besselPhase_of_ge hx, arccos_eq_pi_div_two_sub_arcsin]; ring

private lemma tendsto_sqrt_mul_besselJ_sub_hankel (n : ℕ) :
    Tendsto (fun x : ℝ ↦ √x * besselJ (n : ℝ) x -
      √(2 / π) * cos (hankelPhase (n : ℝ) x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 / 2 : ℝ) < (n : ℝ)) 1
  let c₁ : ℝ := hankelCoeff (n : ℝ) 1
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ (√(2 / π) * |c₁| + C) * x⁻¹) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul (√(2 / π) * |c₁| + C))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have happrox : √x * hankelCosApprox (n : ℝ) 1 x =
      √(2 / π) * cos (hankelPhase (n : ℝ) x) -
        √(2 / π) * sin (hankelPhase (n : ℝ) x) * (c₁ * x⁻¹) := by
    rw [hankelCosApprox_def,
      show hankelEvenPoly (n : ℝ) 1 x = 1 by rw [hankelEvenPoly_succ, hankelEvenPoly_zero]; simp,
      show hankelOddPoly (n : ℝ) 1 x = c₁ * x⁻¹ by
        rw [hankelOddPoly_succ, hankelOddPoly_zero]; simp [c₁],
      mul_one, ← mul_assoc,
      show √x * √(2 / (π * x)) = √(2 / π) by
        rw [← sqrt_mul hx0.le]; congr 1; field_simp [hx0.ne']]
    ring
  have h1 : |√x * besselJ (n : ℝ) x - √x * hankelCosApprox (n : ℝ) 1 x| ≤ C * x ^ (-2 : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (sqrt_pos.mpr hx0)]
    calc √x * |besselJ (n : ℝ) x - hankelCosApprox (n : ℝ) 1 x|
        ≤ √x * (C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left (hbd x hx) (sqrt_nonneg x)
      _ = C * (x ^ (1 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) := by rw [sqrt_eq_rpow]; norm_num; ring
      _ = C * x ^ (-2 : ℝ) := by rw [← rpow_add hx0]; norm_num
  have hx2 : x ^ (-2 : ℝ) ≤ x⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hx0.le, rpow_natCast]
    exact inv_anti₀ hx0 (by nlinarith)
  have h2 : |√(2 / π) * sin (hankelPhase (n : ℝ) x) * (c₁ * x⁻¹)| ≤
      √(2 / π) * |c₁| * x⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos (inv_pos.mpr hx0)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (sqrt_nonneg _)) (by positivity)).trans_eq
      (by ring)
  rw [norm_eq_abs, show √x * besselJ (n : ℝ) x - √(2 / π) * cos (hankelPhase (n : ℝ) x) =
    (√x * besselJ (n : ℝ) x - √x * hankelCosApprox (n : ℝ) 1 x) -
      √(2 / π) * sin (hankelPhase (n : ℝ) x) * (c₁ * x⁻¹) by linarith [happrox]]
  exact (abs_sub _ _).trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left hx2 hC)) h2).trans_eq
    (by ring))

private lemma tendsto_sqrt_mul_deriv_besselJ_add_hankel {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ √x * deriv (besselJ (n : ℝ)) x +
      √(2 / π) * sin (hankelPhase (n : ℝ) x)) atTop (𝓝 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine (by simpa using ((tendsto_sqrt_mul_besselJ_sub_hankel m).sub
    (tendsto_sqrt_mul_besselJ_sub_hankel (m + 2))).div_const 2 :
    Tendsto (fun x : ℝ ↦ ((√x * besselJ (m : ℝ) x - √(2 / π) * cos (hankelPhase (m : ℝ) x)) -
      (√x * besselJ ((m + 2 : ℕ) : ℝ) x - √(2 / π) * cos (hankelPhase ((m + 2 : ℕ) : ℝ) x))) / 2)
      atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hd := deriv_besselJ_eq_sub_div ((m + 1 : ℕ) : ℝ) hx
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at hd
  rw [hd, show hankelPhase (m : ℝ) x = hankelPhase ((m + 1 : ℕ) : ℝ) x + π / 2 by
      rw [hankelPhase_def, hankelPhase_def]; push_cast; ring,
    show hankelPhase ((m + 2 : ℕ) : ℝ) x = hankelPhase ((m + 1 : ℕ) : ℝ) x - π / 2 by
      rw [hankelPhase_def, hankelPhase_def]; push_cast; ring,
    cos_add_pi_div_two, cos_sub_pi_div_two]
  ring

private lemma tendsto_mul_bdd_zero {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {M : ℝ} (hg : ∀ᶠ x in atTop, |g x| ≤ M) :
    Tendsto (fun x : ℝ ↦ f x * g x) atTop (𝓝 0) := by
  have hfn : Tendsto (fun x : ℝ ↦ |f x|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hf; rw [abs_zero] at h
    exact h.congr fun _ ↦ rfl
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ |f x| * max M 0) ?_
    (by simpa using hfn.mul_const (max M 0))
  filter_upwards [hg] with x hx
  rw [norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left M 0)) (abs_nonneg _)

private lemma tendsto_cos_sin_pruferEta_sub_besselPhase {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ cos (pruferEta n x - besselPhase n x)) atTop (𝓝 (cos (-π / 4))) ∧
    Tendsto (fun x : ℝ ↦ sin (pruferEta n x - besselPhase n x)) atTop (𝓝 (sin (-π / 4))) := by
  have hJ_lim := tendsto_sqrt_mul_besselJ_sub_hankel n
  have hdJ_lim := tendsto_sqrt_mul_deriv_besselJ_add_hankel hn
  have hph_lim := tendsto_besselPhase_sub_hankelPhase hn
  have hph_abs : Tendsto (fun x : ℝ ↦ |besselPhase n x - (x - (n : ℝ) * π / 2)|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hph_lim; rw [abs_zero] at h
    exact h.congr fun _ ↦ rfl
  have hpx : Tendsto (fun x : ℝ ↦ √(x ^ 2 - (n : ℝ) ^ 2) / x) atTop (𝓝 1) := by
    have hev : (fun x : ℝ ↦ √(x ^ 2 - (n : ℝ) ^ 2) / x) =ᶠ[atTop]
        fun x : ℝ ↦ √(1 - (n : ℝ) ^ 2 / x ^ 2) := by
      filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
      have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
      rw [show 1 - (n : ℝ) ^ 2 / x ^ 2 = (x ^ 2 - (n : ℝ) ^ 2) / x ^ 2 by field_simp [hx0.ne'],
        sqrt_div (by nlinarith), sqrt_sq hx0.le]
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - (n : ℝ) ^ 2 / x ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    have hs := (continuous_sqrt.tendsto 1).comp h1; rw [sqrt_one] at hs
    exact hs.congr fun _ ↦ rfl
  have hcoef2 : Tendsto (fun x : ℝ ↦ x ^ 2 / (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3))
      atTop (𝓝 0) := by
    have hev : (fun x : ℝ ↦ x ^ 2 / (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3)) =ᶠ[atTop]
        fun x : ℝ ↦ (1 / (2 * (√(x ^ 2 - (n : ℝ) ^ 2) / x) ^ 3)) * x⁻¹ := by
      filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
      have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
      have hp0 : √(x ^ 2 - (n : ℝ) ^ 2) ≠ 0 := (sqrt_pos.mpr (by nlinarith)).ne'
      field_simp [hx0.ne', hp0]
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (2 * (√(x ^ 2 - (n : ℝ) ^ 2) / x) ^ 3))
        atTop (𝓝 (1 / 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div (by simpa using (hpx.pow 3).const_mul 2) two_ne_zero
    simpa using h1.mul tendsto_inv_atTop_zero
  have hcos_shift : Tendsto (fun x : ℝ ↦
      cos (hankelPhase (n : ℝ) x) - cos (besselPhase n x - π / 4)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |besselPhase n x - (x - (n : ℝ) * π / 2)|) ?_
      hph_abs
    filter_upwards with x; rw [norm_eq_abs, hankelPhase_def]
    have hlip := Real.abs_cos_sub_cos_le (x - (n : ℝ) * π / 2 - π / 4) (besselPhase n x - π / 4)
    rwa [show |(x - (n : ℝ) * π / 2 - π / 4) - (besselPhase n x - π / 4)| =
      |besselPhase n x - (x - (n : ℝ) * π / 2)| by rw [← abs_neg]; congr 1; ring] at hlip
  have hsin_shift : Tendsto (fun x : ℝ ↦
      sin (hankelPhase (n : ℝ) x) - sin (besselPhase n x - π / 4)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |besselPhase n x - (x - (n : ℝ) * π / 2)|) ?_
      hph_abs
    filter_upwards with x; rw [norm_eq_abs, hankelPhase_def]
    have hlip := Real.abs_sin_sub_sin_le (x - (n : ℝ) * π / 2 - π / 4) (besselPhase n x - π / 4)
    rwa [show |(x - (n : ℝ) * π / 2 - π / 4) - (besselPhase n x - π / 4)| =
      |besselPhase n x - (x - (n : ℝ) * π / 2)| by rw [← abs_neg]; congr 1; ring] at hlip
  have hJ_bdd : ∀ᶠ x in atTop, |√x * besselJ (n : ℝ) x| ≤ √(2 / π) + 1 ∧
      |√x * deriv (besselJ (n : ℝ)) x| ≤ √(2 / π) + 1 := by
    filter_upwards [hJ_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      hdJ_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx1 hx2
    rw [Real.dist_eq, sub_zero] at hx1 hx2
    have hc1 : |√(2 / π) * cos (hankelPhase (n : ℝ) x)| ≤ √(2 / π) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
    have hs1 : |√(2 / π) * sin (hankelPhase (n : ℝ) x)| ≤ √(2 / π) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
    constructor
    · have h := abs_lt.mp hx1; have hc := abs_le.mp hc1; rw [abs_le]; constructor <;> linarith
    · have h := abs_lt.mp hx2; have hs := abs_le.mp hs1; rw [abs_le]; constructor <;> linarith
  have hA_scale : Tendsto (fun x : ℝ ↦ pruferA n x / √x -
      √(2 / π) * cos (besselPhase n x - π / 4)) atTop (𝓝 0) := by
    have ht1 := tendsto_mul_bdd_zero
      (by simpa using hpx.sub_const 1 :
        Tendsto (fun x : ℝ ↦ √(x ^ 2 - (n : ℝ) ^ 2) / x - 1) atTop (𝓝 0))
      (hJ_bdd.mono fun _ h ↦ h.1)
    have ht2 := tendsto_mul_bdd_zero hcoef2 (hJ_bdd.mono fun _ h ↦ h.2)
    have ht3 : Tendsto (fun x : ℝ ↦ √(2 / π) *
        (cos (hankelPhase (n : ℝ) x) - cos (besselPhase n x - π / 4))) atTop (𝓝 0) := by
      simpa using hcos_shift.const_mul (√(2 / π))
    have ht_all : Tendsto (fun x : ℝ ↦
        (√(x ^ 2 - (n : ℝ) ^ 2) / x - 1) * (√x * besselJ (n : ℝ) x) +
          (√x * besselJ (n : ℝ) x - √(2 / π) * cos (hankelPhase (n : ℝ) x)) +
          √(2 / π) * (cos (hankelPhase (n : ℝ) x) - cos (besselPhase n x - π / 4)) +
          (x ^ 2 / (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3)) * (√x * deriv (besselJ (n : ℝ)) x))
        atTop (𝓝 0) := by simpa using (((ht1.add hJ_lim).add ht3).add ht2)
    refine ht_all.congr' ?_
    filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
    have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hp0 : √(x ^ 2 - (n : ℝ) ^ 2) ≠ 0 := (sqrt_pos.mpr (by nlinarith)).ne'
    dsimp only [pruferA]
    have hmul : (x * √x) * (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3) *
        ((√(x ^ 2 - (n : ℝ) ^ 2) / x - 1) * (√x * besselJ (n : ℝ) x) +
          (√x * besselJ (n : ℝ) x - √(2 / π) * cos (hankelPhase (n : ℝ) x)) +
          √(2 / π) * (cos (hankelPhase (n : ℝ) x) - cos (besselPhase n x - π / 4)) +
          (x ^ 2 / (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3)) * (√x * deriv (besselJ (n : ℝ)) x)) =
        (x * √x) * (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3) *
          ((√(x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x +
            x ^ 3 * deriv (besselJ (n : ℝ)) x / (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3)) / √x -
            √(2 / π) * cos (besselPhase n x - π / 4)) := by
      field_simp [hx0.ne', hs0, hp0]
      linear_combination
        (2 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3 * √(x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x +
          x ^ 3 * deriv (besselJ (n : ℝ)) x) * sq_sqrt hx0.le
    exact mul_left_cancel₀ (by positivity) hmul
  have hB_scale : Tendsto (fun x : ℝ ↦ pruferB n x / √x -
      √(2 / π) * sin (besselPhase n x - π / 4)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ -(√x * deriv (besselJ (n : ℝ)) x +
        √(2 / π) * sin (hankelPhase (n : ℝ) x))) atTop (𝓝 0) := by simpa using hdJ_lim.neg
    have ht2 : Tendsto (fun x : ℝ ↦ √(2 / π) *
        (sin (hankelPhase (n : ℝ) x) - sin (besselPhase n x - π / 4))) atTop (𝓝 0) := by
      simpa using hsin_shift.const_mul (√(2 / π))
    have ht_all : Tendsto (fun x : ℝ ↦
        -(√x * deriv (besselJ (n : ℝ)) x + √(2 / π) * sin (hankelPhase (n : ℝ) x)) +
          √(2 / π) * (sin (hankelPhase (n : ℝ) x) - sin (besselPhase n x - π / 4)))
        atTop (𝓝 0) := by simpa using ht1.add ht2
    refine ht_all.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
    dsimp only [pruferB]
    have hmul : √x *
        (-(√x * deriv (besselJ (n : ℝ)) x + √(2 / π) * sin (hankelPhase (n : ℝ) x)) +
          √(2 / π) * (sin (hankelPhase (n : ℝ) x) - sin (besselPhase n x - π / 4))) =
        √x * (-x * deriv (besselJ (n : ℝ)) x / √x -
          √(2 / π) * sin (besselPhase n x - π / 4)) := by
      field_simp [hs0]
      linear_combination (-deriv (besselJ (n : ℝ)) x) * sq_sqrt hx.le
    exact mul_left_cancel₀ hs0 hmul
  have hr_scale : Tendsto (fun x : ℝ ↦ √(pruferA n x ^ 2 + pruferB n x ^ 2) / √x)
      atTop (𝓝 (√(2 / π))) := by
    have hpA := tendsto_mul_bdd_zero
      (g := fun x : ℝ ↦ 2 * (√(2 / π) * cos (besselPhase n x - π / 4)))
      (M := 2 * √(2 / π)) hA_scale (Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
    have hpB := tendsto_mul_bdd_zero
      (g := fun x : ℝ ↦ 2 * (√(2 / π) * sin (besselPhase n x - π / 4)))
      (M := 2 * √(2 / π)) hB_scale (Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
    have hsq : Tendsto (fun x : ℝ ↦ (pruferA n x / √x) ^ 2 +
        (pruferB n x / √x) ^ 2) atTop (𝓝 (2 / π)) := by
      have hz : Tendsto (fun x : ℝ ↦
          (pruferA n x / √x - √(2 / π) * cos (besselPhase n x - π / 4)) ^ 2 +
            (pruferA n x / √x - √(2 / π) * cos (besselPhase n x - π / 4)) *
              (2 * (√(2 / π) * cos (besselPhase n x - π / 4))) +
            (pruferB n x / √x - √(2 / π) * sin (besselPhase n x - π / 4)) ^ 2 +
            (pruferB n x / √x - √(2 / π) * sin (besselPhase n x - π / 4)) *
              (2 * (√(2 / π) * sin (besselPhase n x - π / 4))))
          atTop (𝓝 0) := by simpa using (((hA_scale.pow 2).add hpA).add (hB_scale.pow 2)).add hpB
      have hrem : Tendsto (fun x : ℝ ↦ 2 / π +
          ((pruferA n x / √x - √(2 / π) * cos (besselPhase n x - π / 4)) ^ 2 +
            (pruferA n x / √x - √(2 / π) * cos (besselPhase n x - π / 4)) *
              (2 * (√(2 / π) * cos (besselPhase n x - π / 4))) +
            (pruferB n x / √x - √(2 / π) * sin (besselPhase n x - π / 4)) ^ 2 +
            (pruferB n x / √x - √(2 / π) * sin (besselPhase n x - π / 4)) *
              (2 * (√(2 / π) * sin (besselPhase n x - π / 4)))))
          atTop (𝓝 (2 / π)) := by simpa using (tendsto_const_nhds (x := (2 / π : ℝ))).add hz
      refine hrem.congr' ?_
      filter_upwards with x
      have hsc : (√(2 / π) * cos (besselPhase n x - π / 4)) ^ 2 +
          (√(2 / π) * sin (besselPhase n x - π / 4)) ^ 2 = 2 / π := by
        rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt (by positivity)]
      linear_combination -hsc
    refine ((continuous_sqrt.tendsto (2 / π)).comp hsq).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    have hpos : 0 < √x := sqrt_pos.mpr hx
    rw [div_pow, div_pow, ← add_div, sqrt_div (by positivity), sqrt_sq hpos.le]
  have hc2pi : √(2 / π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hr_sub : Tendsto (fun x : ℝ ↦
      √(2 / π) - √(pruferA n x ^ 2 + pruferB n x ^ 2) / √x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := √(2 / π))).sub hr_scale
  have hcos_diff : Tendsto (fun x : ℝ ↦
      cos (pruferEta n x) - cos (besselPhase n x - π / 4)) atTop (𝓝 0) := by
    have hp := tendsto_mul_bdd_zero
      (g := fun x : ℝ ↦ cos (besselPhase n x - π / 4)) (M := 1) hr_sub
      (Eventually.of_forall fun x ↦ abs_cos_le_one _)
    have hdiv := (hA_scale.add hp).div hr_scale hc2pi; rw [add_zero, zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
    have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hr0 : √(pruferA n x ^ 2 + pruferB n x ^ 2) ≠ 0 :=
      (sqrt_pos.mpr (prufer_norm_sq_pos hn hx)).ne'
    dsimp only [Pi.div_apply]; field_simp [hs0, hr0]
    linear_combination (prufer_polar_eq hn hx).1
  have hsin_diff : Tendsto (fun x : ℝ ↦
      sin (pruferEta n x) - sin (besselPhase n x - π / 4)) atTop (𝓝 0) := by
    have hp := tendsto_mul_bdd_zero
      (g := fun x : ℝ ↦ sin (besselPhase n x - π / 4)) (M := 1) hr_sub
      (Eventually.of_forall fun x ↦ abs_sin_le_one _)
    have hdiv := (hB_scale.add hp).div hr_scale hc2pi; rw [add_zero, zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
    have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hr0 : √(pruferA n x ^ 2 + pruferB n x ^ 2) ≠ 0 :=
      (sqrt_pos.mpr (prufer_norm_sq_pos hn hx)).ne'
    dsimp only [Pi.div_apply]; field_simp [hs0, hr0]
    linear_combination (prufer_polar_eq hn hx).2
  constructor
  · have hp1 := tendsto_mul_bdd_zero (g := fun x : ℝ ↦ cos (besselPhase n x)) (M := 1)
      hcos_diff (Eventually.of_forall fun x ↦ abs_cos_le_one _)
    have hp2 := tendsto_mul_bdd_zero (g := fun x : ℝ ↦ sin (besselPhase n x)) (M := 1)
      hsin_diff (Eventually.of_forall fun x ↦ abs_sin_le_one _)
    have ht : Tendsto (fun x : ℝ ↦ cos (-π / 4) +
        (cos (pruferEta n x) - cos (besselPhase n x - π / 4)) * cos (besselPhase n x) +
        (sin (pruferEta n x) - sin (besselPhase n x - π / 4)) * sin (besselPhase n x))
        atTop (𝓝 (cos (-π / 4))) := by
      simpa using ((tendsto_const_nhds (x := cos (-π / 4))).add hp1).add hp2
    refine ht.congr' ?_; filter_upwards with x
    have h1 := cos_sub (pruferEta n x) (besselPhase n x)
    have h2 : cos (-π / 4) = cos (besselPhase n x - π / 4) * cos (besselPhase n x) +
        sin (besselPhase n x - π / 4) * sin (besselPhase n x) := by rw [← cos_sub]; congr 1; ring
    linear_combination -h1 + h2
  · have hp1 := tendsto_mul_bdd_zero (g := fun x : ℝ ↦ cos (besselPhase n x)) (M := 1)
      hsin_diff (Eventually.of_forall fun x ↦ abs_cos_le_one _)
    have hp2 := tendsto_mul_bdd_zero (g := fun x : ℝ ↦ sin (besselPhase n x)) (M := 1)
      hcos_diff (Eventually.of_forall fun x ↦ abs_sin_le_one _)
    have ht : Tendsto (fun x : ℝ ↦ sin (-π / 4) +
        (sin (pruferEta n x) - sin (besselPhase n x - π / 4)) * cos (besselPhase n x) -
        (cos (pruferEta n x) - cos (besselPhase n x - π / 4)) * sin (besselPhase n x))
        atTop (𝓝 (sin (-π / 4))) := by
      simpa using ((tendsto_const_nhds (x := sin (-π / 4))).add hp1).sub hp2
    refine ht.congr' ?_; filter_upwards with x
    have h1 := sin_sub (pruferEta n x) (besselPhase n x)
    have h2 : sin (-π / 4) = sin (besselPhase n x - π / 4) * cos (besselPhase n x) -
        cos (besselPhase n x - π / 4) * sin (besselPhase n x) := by rw [← sin_sub]; congr 1; ring
    linear_combination -h1 + h2

private lemma tendsto_pruferEta_sub_besselPhase {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ pruferEta n x - besselPhase n x) atTop (𝓝 (-π / 4)) := by
  let f : ℝ → ℝ := fun x ↦ pruferEta n x - besselPhase n x
  set a₀ := besselJDerivNatZero n 0
  have ha₀ : (n : ℝ) < a₀ := natCast_lt_besselJDerivNatZero hn 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hanti : AntitoneOn f (Ici a₀) := (strictAntiOn_pruferEta_sub_besselPhase hn).antitoneOn
  let Q : ℝ → ℝ := fun x ↦
    -(3 / (4 * √(x ^ 2 - (n : ℝ) ^ 2)) + 7 * (n : ℝ) ^ 2 / (12 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3))
  have hQ_deriv : ∀ x > (n : ℝ),
      HasDerivAt Q (√(x ^ 2 - (n : ℝ) ^ 2) / x * pruferR n x) x := fun x hx ↦ by
    have hx0 : 0 < x := hn_pos.trans hx
    have hs_pos : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
    set p : ℝ := √(x ^ 2 - (n : ℝ) ^ 2)
    have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
    have hp_sq : p ^ 2 = x ^ 2 - (n : ℝ) ^ 2 := sq_sqrt hs_pos.le
    have hp_d : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - (n : ℝ) ^ 2)) (x / p) x :=
      hasDerivAt_sqrt_sq_sub (c := (n : ℝ)) (x := x) (by nlinarith)
    have ht1 : HasDerivAt (fun y : ℝ ↦ 3 / (4 * √(y ^ 2 - (n : ℝ) ^ 2)))
        (-(3 * x / (4 * p ^ 3))) x := by
      have hden1 : 4 * p ≠ 0 := by positivity
      refine ((hasDerivAt_const x (3 : ℝ)).fun_div (hp_d.const_mul 4) hden1).congr_deriv ?_
      field_simp [hp_pos.ne']; ring
    have ht2 : HasDerivAt (fun y : ℝ ↦ 7 * (n : ℝ) ^ 2 / (12 * √(y ^ 2 - (n : ℝ) ^ 2) ^ 3))
        (-(7 * (n : ℝ) ^ 2 * x / (4 * p ^ 5))) x := by
      have hden2 : 12 * p ^ 3 ≠ 0 := by positivity
      refine ((hasDerivAt_const x (7 * (n : ℝ) ^ 2)).fun_div
        ((hp_d.pow 3).const_mul 12) hden2).congr_deriv ?_
      change (0 * (12 * p ^ 3) - 7 * (n : ℝ) ^ 2 * (12 * (↑3 * p ^ (3 - 1) * (x / p)))) /
        (12 * p ^ 3) ^ 2 = -(7 * (n : ℝ) ^ 2 * x / (4 * p ^ 5))
      field_simp [hp_pos.ne']; ring
    refine ((ht1.fun_add ht2).neg).congr_deriv ?_
    change -(-(3 * x / (4 * p ^ 3)) + -(7 * (n : ℝ) ^ 2 * x / (4 * p ^ 5))) =
      p / x * (x ^ 2 * (3 * x ^ 2 + 4 * (n : ℝ) ^ 2) / (4 * (x ^ 2 - (n : ℝ) ^ 2) ^ 3))
    rw [show (x ^ 2 - (n : ℝ) ^ 2) ^ 3 = p ^ 6 by rw [← hp_sq]; ring]
    have hmul : (4 * x * p ^ 5) *
        (-(-(3 * x / (4 * p ^ 3)) + -(7 * (n : ℝ) ^ 2 * x / (4 * p ^ 5)))) =
        (4 * x * p ^ 5) *
          (p / x * (x ^ 2 * (3 * x ^ 2 + 4 * (n : ℝ) ^ 2) / (4 * p ^ 6))) := by
      field_simp [hx0.ne', hp_pos.ne']
      linear_combination 3 * hp_sq
    exact mul_left_cancel₀ (by positivity) hmul
  have hf_add_Q_mono : MonotoneOn (fun x : ℝ ↦ f x + Q x) (Ioi (n : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun x hx ↦ (((hasDerivAt_pruferEta hn hx).fun_sub (hasDerivAt_besselPhase hn hx)).fun_add
        (hQ_deriv x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (((hasDerivAt_pruferEta hn (interior_subset hx)).fun_sub
        (hasDerivAt_besselPhase hn (interior_subset hx))).fun_add
        (hQ_deriv x (interior_subset hx))).hasDerivWithinAt) fun x hx ↦ ?_
    have hxn : (n : ℝ) < x := interior_subset hx
    have hx0 : 0 < x := hn_pos.trans hxn
    have hs_pos : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
    have hR : 0 ≤ pruferR n x := by dsimp only [pruferR]; positivity
    have hN : 0 < pruferA n x ^ 2 + pruferB n x ^ 2 := prufer_norm_sq_pos hn hxn
    rw [show pruferOmega n x - √(x ^ 2 - (n : ℝ) ^ 2) / x +
        √(x ^ 2 - (n : ℝ) ^ 2) / x * pruferR n x =
        (√(x ^ 2 - (n : ℝ) ^ 2) / x * pruferR n x) *
          (1 - pruferB n x ^ 2 / (pruferA n x ^ 2 + pruferB n x ^ 2)) by
      dsimp only [pruferOmega]; ring]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((div_le_one hN).mpr (by linarith [sq_nonneg (pruferA n x)])))
  set u₁ : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)
  have hu₁_pos : 0 < u₁ := rpow_pos_of_pos hn_pos _
  have hu₁_ge1 : 1 ≤ u₁ := one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hu₁_cube : u₁ ^ 3 = (n : ℝ) ^ 2 := by
    dsimp only [u₁]; rw [← rpow_natCast, ← rpow_mul hn_pos.le]; norm_num
  set x₁ : ℝ := √((n : ℝ) ^ 2 + u₁ ^ 2)
  have hx₁_gt : (n : ℝ) < x₁ := by
    calc (n : ℝ) = √((n : ℝ) ^ 2) := (sqrt_sq hn_pos.le).symm
      _ < √((n : ℝ) ^ 2 + u₁ ^ 2) :=
        sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hu₁_pos))
  have hp_x₁ : √(x₁ ^ 2 - (n : ℝ) ^ 2) = u₁ := by
    dsimp only [x₁]; rw [sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq hu₁_pos.le]
  have hQ_x₁ : -4 / 3 ≤ Q x₁ := by
    dsimp only [Q]; rw [hp_x₁, hu₁_cube,
      show 7 * (n : ℝ) ^ 2 / (12 * (n : ℝ) ^ 2) = 7 / 12 by field_simp [hn_pos.ne']]
    linarith [div_le_one_of_le₀ hu₁_ge1 hu₁_pos.le, show 3 / (4 * u₁) = (3 / 4) * (1 / u₁) by ring]
  have hth_x₁ : besselPhase n x₁ ≤ 1 / 3 := by
    let hfun : ℝ → ℝ := fun y ↦ √(y ^ 2 - (n : ℝ) ^ 2) ^ 3 / (3 * (n : ℝ) ^ 2) - besselPhase n y
    have hmn : MonotoneOn hfun (Ici (n : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (n : ℝ))
        (f' := fun y ↦ (↑3 * √(y ^ 2 - (n : ℝ) ^ 2) ^ (3 - 1) * (y / √(y ^ 2 - (n : ℝ) ^ 2))) /
          (3 * (n : ℝ) ^ 2) - √(y ^ 2 - (n : ℝ) ^ 2) / y)
        ((((continuous_sqrt.comp (by fun_prop)).pow 3).div_const _).continuousOn.sub
          (continuous_besselPhase n).continuousOn) ?_ ?_
      · intro y hy
        rw [interior_Ici] at hy
        have hyn : (n : ℝ) < y := hy
        have hsq_lt : (n : ℝ) ^ 2 < y ^ 2 := by nlinarith
        exact ((((hasDerivAt_sqrt_sq_sub hsq_lt).pow 3).div_const (3 * (n : ℝ) ^ 2)).fun_sub
          (hasDerivAt_besselPhase hn hyn)).hasDerivWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hyn : (n : ℝ) < y := hy
        have hy0 : 0 < y := hn_pos.trans hyn
        have hs_pos : 0 < y ^ 2 - (n : ℝ) ^ 2 := by nlinarith
        set p := √(y ^ 2 - (n : ℝ) ^ 2)
        have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
        have hp_sq : p ^ 2 = y ^ 2 - (n : ℝ) ^ 2 := sq_sqrt hs_pos.le
        suffices hgoal : (↑3 * p ^ (3 - 1) * (y / p)) / (3 * (n : ℝ) ^ 2) - p / y =
            p ^ 3 / (y * (n : ℝ) ^ 2) by
          change 0 ≤ (↑3 * p ^ (3 - 1) * (y / p)) / (3 * (n : ℝ) ^ 2) - p / y
          rw [hgoal]; positivity
        have hmul : (3 * y * p * (n : ℝ) ^ 2) *
            ((↑3 * p ^ (3 - 1) * (y / p)) / (3 * (n : ℝ) ^ 2) - p / y) =
            (3 * y * p * (n : ℝ) ^ 2) * (p ^ 3 / (y * (n : ℝ) ^ 2)) := by
          field_simp [hy0.ne', hn_pos.ne', hp_pos.ne']
          linear_combination (-p ^ 2) * hp_sq
        exact mul_left_cancel₀ (by positivity) hmul
    have hge := hmn le_rfl hx₁_gt.le hx₁_gt.le
    rw [show hfun (n : ℝ) = 0 by
      dsimp only [hfun]
      rw [besselPhase_of_le le_rfl, sub_self, sqrt_zero, zero_pow (by omega), zero_div,
        sub_zero]] at hge
    dsimp only [hfun] at hge
    linarith [show √(x₁ ^ 2 - (n : ℝ) ^ 2) ^ 3 / (3 * (n : ℝ) ^ 2) = 1 / 3 by
      rw [hp_x₁, hu₁_cube]; field_simp [hn_pos.ne']]
  have hQ_neg : ∀ x > (n : ℝ), Q x ≤ 0 := fun x hx ↦ by
    have hs : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
    dsimp only [Q]
    linarith [show 0 ≤ 3 / (4 * √(x ^ 2 - (n : ℝ) ^ 2)) +
      7 * (n : ℝ) ^ 2 / (12 * √(x ^ 2 - (n : ℝ) ^ 2) ^ 3) by positivity]
  have heta_x₁ : -(π / 2) ≤ pruferEta n x₁ := by
    rcases le_or_gt a₀ x₁ with hcase | hcase
    · rcases eq_or_lt_of_le hcase with heq | hgt
      · rw [← heq, pruferEta, intervalIntegral.integral_same]; linarith [pi_pos]
      · obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJDerivNatZero_atTop n)) (x₁ + 1)
        have hx_lt_am : x₁ < besselJDerivNatZero n (m + 1) :=
          by linarith [hm m le_rfl, (strictMono_besselJDerivNatZero n).monotone (Nat.le_succ m)]
        have hcover : ∃ k ≤ m,
            x₁ ∈ Ioc (besselJDerivNatZero n k) (besselJDerivNatZero n (k + 1)) := by
          clear hm; induction m with
          | zero => exact ⟨0, le_rfl, hgt, hx_lt_am.le⟩
          | succ m ih =>
            by_cases hxm : x₁ ≤ besselJDerivNatZero n (m + 1)
            · rcases eq_or_lt_of_le hxm with heq1 | hlt
              · exact ⟨m, Nat.le_succ m,
                  heq1.symm ▸ strictMono_besselJDerivNatZero n (Nat.lt_succ_self m), hxm⟩
              · obtain ⟨k, hk, hmem⟩ := ih hlt; exact ⟨k, hk.trans (Nat.le_succ m), hmem⟩
            · exact ⟨m + 1, le_rfl, not_le.mp hxm, hx_lt_am.le⟩
        obtain ⟨k, _, hmem⟩ := hcover
        have hnn : 0 ≤ pruferEta n x₁ := by
          rcases eq_or_lt_of_le hmem.2 with heq2 | hlt
          · rw [heq2, (pruferEta_besselJDerivNatZero hn (k + 1)).1]; positivity
          · exact (mul_nonneg (Nat.cast_nonneg k) pi_pos.le).trans
              ((pruferEta_besselJDerivNatZero hn k).2 x₁ ⟨hmem.1, hlt⟩).1.le
        linarith [pi_pos]
    · have hne : ∀ y ∈ Icc x₁ a₀, sin (pruferEta n y) ≠ -1 := fun y hy hs ↦ by
        have hyn : (n : ℝ) < y := hx₁_gt.trans_le hy.1
        have hy0 : 0 < y := hn_pos.trans hyn
        have hr_pos : 0 < √(pruferA n y ^ 2 + pruferB n y ^ 2) :=
          sqrt_pos.mpr (prufer_norm_sq_pos hn hyn)
        have hv := (prufer_polar_eq hn hyn).2
        change -y * deriv (besselJ (n : ℝ)) y =
          √(pruferA n y ^ 2 + pruferB n y ^ 2) * sin (pruferEta n y) at hv
        rw [hs, mul_neg_one] at hv
        have hd_pos : 0 < deriv (besselJ (n : ℝ)) y := by nlinarith
        have hJ_pos : 0 < besselJ (n : ℝ) y := by
          rw [besselJ_natCast_eq_pow_mul_besselJReduced]
          refine mul_pos (pow_pos (half_pos hy0) n) ?_
          by_contra! hle
          have h0 : 0 < besselJReduced n (0 ^ 2) := by
            rw [zero_pow two_ne_zero, besselJReduced_zero]; positivity
          have hcont_red : ContinuousOn (fun z : ℝ ↦ besselJReduced n (z ^ 2)) (Icc 0 y) :=
            ((contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).continuousOn
          obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hy0.le hcont_red ⟨hle, h0.le⟩
          have hfc' : besselJReduced n (c ^ 2) = 0 := hfc
          have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by
            rw [← h] at hfc'; exact h0.ne' hfc'
          have hJc : besselJ (n : ℝ) c = 0 := by
            rw [besselJ_natCast_eq_pow_mul_besselJReduced, hfc', mul_zero]
          have hc_ge : besselJNatZero n 1 ≤ c := by
            rw [besselJNatZero_succ, besselJNatZero_zero]
            exact csInf_le ⟨0, fun _ hz ↦ hz.1.le⟩ ⟨hc_pos, hJc⟩
          have ha₀_lt := besselJDerivNatZero_zero_lt_besselJNatZero_one hn
          linarith [hc.2, hy.2]
        have hA_pos : 0 < pruferA n y := by
          have hs_pos : 0 < y ^ 2 - (n : ℝ) ^ 2 := by nlinarith
          dsimp only [pruferA]; positivity
        have hu := (prufer_polar_eq hn hyn).1
        have hcos0 : cos (pruferEta n y) = 0 := by
          have hcs := cos_sq_add_sin_sq (pruferEta n y)
          rw [hs] at hcs; nlinarith [sq_nonneg (cos (pruferEta n y))]
        rw [hcos0, mul_zero] at hu; linarith
      by_contra! hlt
      have hcont_eta : ContinuousOn (pruferEta n) (Icc x₁ a₀) :=
        fun z hz ↦ (hasDerivAt_pruferEta hn (hx₁_gt.trans_le hz.1)).continuousAt.continuousWithinAt
      have heta_a₀ : pruferEta n a₀ = 0 := by rw [pruferEta, intervalIntegral.integral_same]
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hcase.le hcont_eta
        ⟨hlt.le, by rw [heta_a₀]; linarith [pi_pos]⟩
      exact hne c hc (by rw [hce, sin_neg, sin_pi_div_two])
  have hf_lower : ∀ x ≥ x₁, -(11 / 3 : ℝ) ≤ f x := fun x hx ↦ by
    have hxn : (n : ℝ) < x := hx₁_gt.trans_le hx
    have hfx₁ : -(π / 2 + 1 / 3) ≤ f x₁ := by dsimp only [f]; linarith
    have hmono_step := hf_add_Q_mono hx₁_gt hxn hx
    linarith [pi_lt_four, hQ_neg x hxn]
  have hbdd : BddBelow (f '' Ici a₀) := by
    refine ⟨-(11 / 3 : ℝ), ?_⟩
    rintro _ ⟨x, (hx : a₀ ≤ x), rfl⟩
    by_cases hmx : max a₀ x₁ ≤ x
    · exact hf_lower x ((le_max_right a₀ x₁).trans hmx)
    · exact (hf_lower (max a₀ x₁) (le_max_right a₀ x₁)).trans
        (hanti hx (le_max_left a₀ x₁) (not_le.mp hmx).le)
  let L : ℝ := sInf (f '' Ici a₀)
  have hlim_L : Tendsto f atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hne_set : (f '' Ici a₀).Nonempty := ⟨f a₀, ⟨a₀, le_rfl, rfl⟩⟩
    obtain ⟨_, ⟨X, hX, rfl⟩, hXL⟩ := exists_lt_of_csInf_lt hne_set (by linarith : L < L + ε)
    refine ⟨X, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hanti hX (hX.trans hx) hx, csInf_le hbdd ⟨x, hX.trans hx, rfl⟩]
  have hL_upper : L ≤ 0 := by
    have heta0 : pruferEta n a₀ = 0 := by rw [pruferEta, intervalIntegral.integral_same]
    exact (csInf_le hbdd ⟨a₀, le_rfl, rfl⟩).trans
      (by dsimp only [f]; linarith [besselPhase_nonneg n a₀])
  have hL_lower : -(11 / 3 : ℝ) ≤ L :=
    ge_of_tendsto hlim_L (by filter_upwards [eventually_ge_atTop x₁] with x hx using hf_lower x hx)
  obtain ⟨hcos_lim, hsin_lim⟩ := tendsto_cos_sin_pruferEta_sub_besselPhase hn
  have hcos_L : cos L = cos (-π / 4) :=
    tendsto_nhds_unique ((continuous_cos.tendsto L).comp hlim_L) hcos_lim
  have hsin_L : sin L = sin (-π / 4) :=
    tendsto_nhds_unique ((continuous_sin.tendsto L).comp hlim_L) hsin_lim
  have hcos_diff : cos (L + π / 4) = 1 := by
    rw [show L + π / 4 = L - (-π / 4) by ring, cos_sub, hcos_L, hsin_L, ← sq, ← sq,
      cos_sq_add_sin_sq]
  have hsin_half : sin ((L + π / 4) / 2) = 0 := by
    have hd := cos_two_mul ((L + π / 4) / 2)
    rw [show 2 * ((L + π / 4) / 2) = L + π / 4 by ring, hcos_diff] at hd
    nlinarith [cos_sq_add_sin_sq ((L + π / 4) / 2)]
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp hsin_half
  have hLm : L = -π / 4 + 2 * (m : ℝ) * π := by linarith
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
      linarith [pi_gt_three, show L ≤ -π / 4 - 2 * π by nlinarith [pi_pos]]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith [pi_gt_three, show 7 * π / 4 ≤ L by nlinarith [pi_pos]]
  rw [hm0, Int.cast_zero, mul_zero, zero_mul, add_zero] at hLm
  rwa [hLm] at hlim_L

/-- **Positive-order Prüfer upper bound for Bessel derivative zeros**:
for every natural order `n ≥ 1` and index `k : ℕ`,
`Real.besselPhase n (Real.besselJDerivNatZero n k) < (k + 1 / 4) * π`. -/
theorem besselPhase_besselJDerivNatZero_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    besselPhase n (besselJDerivNatZero n k) < ((k : ℝ) + 1 / 4) * π := by
  set a_k := besselJDerivNatZero n k
  have ha_k : besselJDerivNatZero n 0 ≤ a_k :=
    (strictMono_besselJDerivNatZero n).monotone (Nat.zero_le k)
  have hanti := strictAntiOn_pruferEta_sub_besselPhase hn
  have hge_lim : -π / 4 ≤ pruferEta n (a_k + 1) - besselPhase n (a_k + 1) :=
    le_of_tendsto (tendsto_pruferEta_sub_besselPhase hn) (by
      filter_upwards [eventually_ge_atTop (a_k + 1)] with z hz
      exact hanti.antitoneOn (ha_k.trans (by linarith)) (ha_k.trans (by linarith)) hz)
  have hgt : -π / 4 < pruferEta n a_k - besselPhase n a_k :=
    lt_of_le_of_lt hge_lim (hanti ha_k (ha_k.trans (by linarith)) (by linarith))
  rw [(pruferEta_besselJDerivNatZero hn k).1] at hgt
  linarith

/-- **Asymptotic sharpness of the Prüfer upper bound**: for every `n ≥ 1`,
`((k + 1 / 4) * π - besselPhase n (besselJDerivNatZero n k)) → 0` as `k → ∞`. -/
theorem tendsto_besselPhase_besselJDerivNatZero_sub {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1 / 4) * π - besselPhase n (besselJDerivNatZero n k))
      atTop (𝓝 0) := by
  have hcomp : Tendsto (fun k : ℕ ↦ pruferEta n (besselJDerivNatZero n k) -
      besselPhase n (besselJDerivNatZero n k)) atTop (𝓝 (-π / 4)) :=
    ((tendsto_pruferEta_sub_besselPhase hn).comp (tendsto_besselJDerivNatZero_atTop n)).congr
      fun _ ↦ rfl
  have hsub : Tendsto (fun k : ℕ ↦ (pruferEta n (besselJDerivNatZero n k) -
      besselPhase n (besselJDerivNatZero n k)) - (-π / 4)) atTop (𝓝 0) := by
    have h := hcomp.sub_const (-π / 4)
    rwa [sub_self] at h
  refine hsub.congr fun k ↦ ?_
  rw [(pruferEta_besselJDerivNatZero hn k).1]; ring

/-- Concrete non-vacuity witness at `n = 1`, `k = 0`:
`Real.besselPhase 1 (Real.besselJDerivNatZero 1 0) < π / 4`. -/
theorem besselPhase_one_besselJDerivNatZero_zero_lt_pi_div_four :
    besselPhase 1 (besselJDerivNatZero 1 0) < π / 4 := by
  have h := besselPhase_besselJDerivNatZero_lt (n := 1) le_rfl 0
  linarith

end Real

end
