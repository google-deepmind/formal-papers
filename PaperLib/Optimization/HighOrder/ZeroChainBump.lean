module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Bump and Gaussian CDF Building Blocks for High-Order Zero-Chains

Paper-independent analytic properties of the infinitely differentiable bump-type transition
function `Optimization.carmonZeroChainPsi` (`Ψ`) and Gaussian cumulative-integral building block
`Optimization.carmonZeroChainPhi` (`Φ`) used in the Carmon–Duchi–Hinder–Sidford (2020)
high-order zero-chain construction.

## Main declarations

- `Optimization.carmonZeroChainPsi`, `Optimization.carmonZeroChainPsi_def`: the `C^∞` cutoff
  function `Ψ(t) = 0` for `t ≤ 1 / 2` and `Ψ(t) = exp (1 - 1 / (2 * t - 1) ^ 2)` for `t > 1 / 2`.
- `Optimization.contDiff_carmonZeroChainPsi`, `Optimization.abs_deriv_carmonZeroChainPsi_le`,
  `Optimization.abs_iteratedDeriv_carmonZeroChainPsi_le`, and positivity, monotonicity,
  and orthogonality lemmas for `Ψ`.
- `Optimization.carmonZeroChainPhi`, `Optimization.carmonZeroChainPhi_def`: the `C^∞` Gaussian
  integral `Φ(t) = √e * ∫_{-∞}^t exp(-s^2 / 2) ds`.
- `Optimization.hasDerivAt_carmonZeroChainPhi`, `Optimization.contDiff_carmonZeroChainPhi`,
  `Optimization.carmonZeroChainPhi_zero`, `Optimization.carmonZeroChainPhi_le_five`,
  `Optimization.one_le_deriv_carmonZeroChainPhi`, `Optimization.one_lt_deriv_carmonZeroChainPhi`,
  `Optimization.abs_iteratedDeriv_succ_carmonZeroChainPhi_le`.
- Non-vacuity and sharpness witnesses (`Optimization.carmonZeroChainPsi_witness`,
  `Optimization.carmonZeroChainPhi_witness`).

## References

* Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin, *Second-order Optimization under
  Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits*, arXiv:2510.10690 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Polynomial Topology

namespace Optimization

section CarmonAux

private def psiBase (u : ℝ) : ℝ := if u ≤ 0 then 0 else Real.exp (-u⁻¹ ^ 2)

private lemma psiBase_of_nonpos {u : ℝ} (hu : u ≤ 0) : psiBase u = 0 := by simp [psiBase, hu]

private lemma psiBase_of_pos {u : ℝ} (hu : 0 < u) : psiBase u = Real.exp (-u⁻¹ ^ 2) := by
  simp [psiBase, not_le.mpr hu]

private lemma psiBase_nonneg (u : ℝ) : 0 ≤ psiBase u := by
  by_cases hu : u ≤ 0 <;> simp [psiBase, hu, (Real.exp_pos _).le]

private def psiPolyStep (p : ℝ[X]) : ℝ[X] :=
  2 * Polynomial.X ^ 3 * p - Polynomial.X ^ 2 * Polynomial.derivative p

private def psiPoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => psiPolyStep (psiPoly k)

private lemma psiPoly_eq_iterate (k : ℕ) : psiPoly k = psiPolyStep^[k] 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [psiPoly, ih, Function.iterate_succ_apply']

private lemma tendsto_psiBase_inv_mul_zero (p : ℝ[X]) :
    Tendsto (fun u ↦ p.eval u⁻¹ * psiBase u) (𝓝 0) (𝓝 0) := by
  simp only [psiBase, mul_ite, mul_zero]
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  have hexp : Tendsto (fun u : ℝ ↦ |p.eval u⁻¹ / Real.exp u⁻¹|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using
      (p.tendsto_div_exp_atTop.comp tendsto_inv_nhdsGT_zero).abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp).mono_right (by simp)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  have hsq_ge : u⁻¹ ≤ u⁻¹ ^ 2 := le_self_pow₀ (one_le_inv₀ hu.1 |>.mpr hu.2.le) two_ne_zero
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsq_ge)) (abs_nonneg _)

private lemma hasDerivAt_psiPoly_mul (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun u ↦ p.eval u⁻¹ * psiBase u) ((psiPolyStep p).eval x⁻¹ * psiBase x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [psiBase_of_nonpos hx.le, mul_zero]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with u hu
    rw [psiBase_of_nonpos hu.le, mul_zero]
  · rw [psiBase_of_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_psiBase_inv_mul_zero (p * Polynomial.X)).mono_left inf_le_left).congr
      fun u ↦ ?_
    simp [slope_def_field, div_eq_mul_inv, psiBase_of_nonpos le_rfl]; ring
  · have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have hp : HasDerivAt (fun u : ℝ ↦ p.eval u⁻¹)
        ((Polynomial.derivative p).eval x⁻¹ * -(x ^ 2)⁻¹) x :=
      (p.hasDerivAt x⁻¹).comp x hinv
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u⁻¹ ^ 2))
        (Real.exp (-x⁻¹ ^ 2) * (-(2 * x⁻¹ * -(x ^ 2)⁻¹))) x := by
      have harg : HasDerivAt (fun u : ℝ ↦ -u⁻¹ ^ 2) (-(2 * x⁻¹ * -(x ^ 2)⁻¹)) x := by
        convert (hinv.fun_pow 2).neg using 1
        norm_num
      exact harg.exp
    refine ((hp.fun_mul hexp).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with u hu; rw [psiBase_of_pos hu]
    · rw [psiBase_of_pos hx]
      simp only [psiPolyStep, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      field_simp [hx.ne']; ring

private lemma contDiff_psiPoly_mul (m : ℕ) (p : ℝ[X]) :
    ContDiff ℝ m (fun u ↦ p.eval u⁻¹ * psiBase u) := by
  induction m generalizing p with
  | zero =>
    exact contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_psiPoly_mul p x).continuousAt)
  | succ m ih =>
    have hderiv : deriv (fun u ↦ p.eval u⁻¹ * psiBase u) =
        fun u ↦ (psiPolyStep p).eval u⁻¹ * psiBase u :=
      funext fun u ↦ (hasDerivAt_psiPoly_mul p u).deriv
    exact contDiff_succ_iff_deriv.mpr
      ⟨fun x ↦ (hasDerivAt_psiPoly_mul p x).differentiableAt, by simp,
        hderiv ▸ ih (psiPolyStep p)⟩

private lemma iteratedDeriv_psiPoly_mul (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun u ↦ p.eval u⁻¹ * psiBase u) x =
      (psiPolyStep^[k] p).eval x⁻¹ * psiBase x := by
  induction k generalizing p x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun u ↦ p.eval u⁻¹ * psiBase u) =
        fun u ↦ (psiPolyStep p).eval u⁻¹ * psiBase u :=
      funext fun u ↦ (hasDerivAt_psiPoly_mul p u).deriv
    rw [hderiv, ih (psiPolyStep p) x]

private lemma contDiff_psiBase : ContDiff ℝ ∞ psiBase :=
  contDiff_infty.mpr fun m ↦ by simpa using contDiff_psiPoly_mul m 1

private lemma iteratedDeriv_psiBase (k : ℕ) (u : ℝ) :
    iteratedDeriv k psiBase u = (psiPoly k).eval u⁻¹ * psiBase u := by
  simpa [psiPoly_eq_iterate] using iteratedDeriv_psiPoly_mul k 1 u

/-- The smooth bump-type building block `Ψ` of Carmon et al. (2020): `Ψ(t) = 0` for `t ≤ 1 / 2`
and `Ψ(t) = exp (1 - 1 / (2 * t - 1) ^ 2)` for `t > 1 / 2`. -/
def carmonZeroChainPsi (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0 else Real.exp (1 - 1 / (2 * t - 1) ^ 2)

theorem carmonZeroChainPsi_def (t : ℝ) :
    carmonZeroChainPsi t = if t ≤ 1 / 2 then 0 else Real.exp (1 - 1 / (2 * t - 1) ^ 2) := by
  unfold carmonZeroChainPsi; rfl

private lemma carmonZeroChainPsi_eq_mul_psiBase (t : ℝ) :
    carmonZeroChainPsi t = Real.exp 1 * psiBase (2 * t - 1) := by
  rw [carmonZeroChainPsi_def]
  split_ifs with ht
  · rw [psiBase_of_nonpos (by linarith), mul_zero]
  · rw [psiBase_of_pos (by linarith), ← Real.exp_add]
    congr 1; rw [one_div, inv_pow]; ring

@[grind =]
theorem carmonZeroChainPsi_of_le {t : ℝ} (ht : t ≤ 1 / 2) : carmonZeroChainPsi t = 0 := by
  rw [carmonZeroChainPsi_def]; split_ifs; rfl

theorem carmonZeroChainPsi_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    carmonZeroChainPsi t = Real.exp (1 - 1 / (2 * t - 1) ^ 2) := by
  rw [carmonZeroChainPsi_def]; split_ifs <;> first | rfl | linarith

@[simp, grind =]
theorem carmonZeroChainPsi_one : carmonZeroChainPsi 1 = 1 := by
  rw [carmonZeroChainPsi_of_gt (by norm_num)]; norm_num

theorem carmonZeroChainPsi_nonneg (t : ℝ) : 0 ≤ carmonZeroChainPsi t := by
  rw [carmonZeroChainPsi_eq_mul_psiBase]
  exact mul_nonneg (Real.exp_pos _).le (psiBase_nonneg _)

theorem carmonZeroChainPsi_pos {t : ℝ} (ht : 1 / 2 < t) : 0 < carmonZeroChainPsi t := by
  rw [carmonZeroChainPsi_of_gt ht]; exact Real.exp_pos _

theorem carmonZeroChainPsi_le_exp_one (t : ℝ) : carmonZeroChainPsi t ≤ Real.exp 1 := by
  by_cases ht : t ≤ 1 / 2
  · rw [carmonZeroChainPsi_of_le ht]; exact (Real.exp_pos _).le
  · rw [carmonZeroChainPsi_of_gt (lt_of_not_ge ht), Real.exp_le_exp]
    have hsq : 0 ≤ 1 / (2 * t - 1) ^ 2 := by positivity
    linarith

theorem carmonZeroChainPsi_strictMonoOn :
    StrictMonoOn carmonZeroChainPsi (Set.Ici (1 / 2)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha'
  · rw [carmonZeroChainPsi_of_le le_rfl]; exact carmonZeroChainPsi_pos hab
  · have hb' : 1 / 2 < b := lt_trans ha' hab
    rw [carmonZeroChainPsi_of_gt ha', carmonZeroChainPsi_of_gt hb', Real.exp_lt_exp]
    have hinv : 1 / (2 * b - 1) ^ 2 < 1 / (2 * a - 1) ^ 2 :=
      one_div_lt_one_div_of_lt (pow_pos (by linarith) 2) (sq_lt_sq' (by linarith) (by linarith))
    linarith

theorem carmonZeroChainPsi_mono : Monotone carmonZeroChainPsi := by
  intro a b hab
  by_cases ha : a ≤ 1 / 2
  · rw [carmonZeroChainPsi_of_le ha]; exact carmonZeroChainPsi_nonneg b
  · have ha' : (1 / 2 : ℝ) ≤ a := le_of_not_ge ha
    exact carmonZeroChainPsi_strictMonoOn.monotoneOn ha' (ha'.trans hab) hab

theorem one_lt_carmonZeroChainPsi_of_one_lt {t : ℝ} (ht : 1 < t) :
    1 < carmonZeroChainPsi t := by
  simpa only [carmonZeroChainPsi_one] using
    carmonZeroChainPsi_strictMonoOn (by norm_num : (1 : ℝ) ∈ Set.Ici (1 / 2))
      (Set.mem_Ici.mpr (by linarith)) ht

theorem carmonZeroChainPsi_neg_mul_eq_zero (t : ℝ) :
    carmonZeroChainPsi (-t) * carmonZeroChainPsi t = 0 := by
  by_cases ht : t ≤ 1 / 2
  · simp [carmonZeroChainPsi_of_le ht]
  · simp [carmonZeroChainPsi_of_le (by linarith : -t ≤ 1 / 2)]

/-- Global `C^∞` regularity of `carmonZeroChainPsi`. -/
theorem contDiff_carmonZeroChainPsi : ContDiff ℝ ∞ carmonZeroChainPsi := by
  rw [show carmonZeroChainPsi = fun t ↦ Real.exp 1 * psiBase (2 * t - 1) from
    funext carmonZeroChainPsi_eq_mul_psiBase]
  exact contDiff_const.mul
    (contDiff_psiBase.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma iteratedDeriv_carmonZeroChainPsi (k : ℕ) (t : ℝ) :
    iteratedDeriv k carmonZeroChainPsi t =
      Real.exp 1 * 2 ^ k * ((psiPoly k).eval (2 * t - 1)⁻¹ * psiBase (2 * t - 1)) := by
  have hfun : carmonZeroChainPsi = fun s ↦ Real.exp 1 * psiBase (2 * s - 1) :=
    funext carmonZeroChainPsi_eq_mul_psiBase
  rw [hfun, iteratedDeriv_const_mul_field]
  change Real.exp 1 * iteratedDeriv k (fun s : ℝ ↦ (fun u ↦ psiBase (u - 1)) (2 * s)) t = _
  have hsub : ContDiff ℝ ∞ (fun u : ℝ ↦ psiBase (u - 1)) :=
    contDiff_psiBase.comp (contDiff_id.sub contDiff_const)
  rw [iteratedDeriv_comp_const_mul (hsub.of_le (by simp)) 2, iteratedDeriv_comp_sub_const]
  dsimp only
  rw [iteratedDeriv_psiBase]
  ring

theorem iteratedDeriv_carmonZeroChainPsi_of_le (k : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) :
    iteratedDeriv k carmonZeroChainPsi t = 0 := by
  rw [iteratedDeriv_carmonZeroChainPsi, psiBase_of_nonpos (by linarith), mul_zero, mul_zero]

theorem deriv_carmonZeroChainPsi_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    deriv carmonZeroChainPsi t =
      4 * Real.exp 1 * (2 * t - 1)⁻¹ ^ 3 * Real.exp (-(2 * t - 1)⁻¹ ^ 2) := by
  rw [← iteratedDeriv_one, iteratedDeriv_carmonZeroChainPsi, psiBase_of_pos (by linarith)]
  simp only [psiPoly, psiPolyStep, pow_one, Polynomial.derivative_one, mul_zero, sub_zero,
    mul_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem deriv_carmonZeroChainPsi_nonneg (t : ℝ) : 0 ≤ deriv carmonZeroChainPsi t := by
  by_cases ht : t ≤ 1 / 2
  · rw [← iteratedDeriv_one, iteratedDeriv_carmonZeroChainPsi_of_le 1 ht]
  · rw [deriv_carmonZeroChainPsi_of_gt (lt_of_not_ge ht)]
    have h2 : 0 < 2 * t - 1 := by linarith
    positivity

theorem deriv_carmonZeroChainPsi_one : deriv carmonZeroChainPsi 1 = 4 := by
  rw [deriv_carmonZeroChainPsi_of_gt (by norm_num)]
  norm_num; rw [mul_assoc, ← Real.exp_add]; norm_num

theorem deriv_carmonZeroChainPsi_neg_mul_eq_zero (t : ℝ) :
    deriv carmonZeroChainPsi (-t) * deriv carmonZeroChainPsi t = 0 := by
  by_cases ht : t ≤ 1 / 2
  · rw [← iteratedDeriv_one, iteratedDeriv_carmonZeroChainPsi_of_le 1 ht, mul_zero]
  · rw [← iteratedDeriv_one, iteratedDeriv_carmonZeroChainPsi_of_le 1 (by linarith : -t ≤ 1 / 2),
      zero_mul]

/-- Uniform first-derivative bound `|deriv carmonZeroChainPsi t| ≤ 3 * √(6 / e)`. -/
theorem abs_deriv_carmonZeroChainPsi_le (t : ℝ) :
    |deriv carmonZeroChainPsi t| ≤ 3 * Real.sqrt (6 / Real.exp 1) := by
  rw [abs_of_nonneg (deriv_carmonZeroChainPsi_nonneg t)]
  by_cases ht : t ≤ 1 / 2
  · rw [← iteratedDeriv_one, iteratedDeriv_carmonZeroChainPsi_of_le 1 ht]; positivity
  · rw [deriv_carmonZeroChainPsi_of_gt (lt_of_not_ge ht)]
    set z : ℝ := (2 * t - 1)⁻¹ ^ 2
    have h2pos : 0 < 2 * t - 1 := by linarith
    have hzpos : 0 < z := by positivity
    have hinv3 : (2 * t - 1)⁻¹ ^ 3 = z * Real.sqrt z := by
      rw [Real.sqrt_sq (inv_pos.mpr h2pos).le]; ring
    have hexp_bound : 2 * z / 3 ≤ Real.exp (2 * z / 3 - 1) := by
      linarith [Real.add_one_le_exp (2 * z / 3 - 1)]
    have hpow3 : (2 * z / 3) ^ 3 ≤ Real.exp (2 * z - 3) := by
      calc (2 * z / 3) ^ 3 ≤ (Real.exp (2 * z / 3 - 1)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hexp_bound 3
        _ = Real.exp (3 * (2 * z / 3 - 1)) := (Real.exp_natCast_mul 3 _).symm
        _ = Real.exp (2 * z - 3) := by ring_nf
    have hsq_bound :
        (4 * Real.exp 1 * (2 * t - 1)⁻¹ ^ 3 * Real.exp (-z)) ^ 2 ≤
          (3 * Real.sqrt (6 / Real.exp 1)) ^ 2 := by
      rw [hinv3]
      simp only [mul_pow, Real.sq_sqrt hzpos.le,
        Real.sq_sqrt (div_pos (by norm_num : (0 : ℝ) < 6) (Real.exp_pos 1)).le]
      have hexp2 : Real.exp (2 * z - 3) = Real.exp (2 * z) / Real.exp 1 ^ 3 := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← Real.exp_natCast_mul]; ring_nf
      rw [hexp2] at hpow3
      have hexp_neg2 : Real.exp (-z) ^ 2 * Real.exp (2 * z) = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf; simp
      have he3_pos : 0 < Real.exp 1 ^ 3 := pow_pos (Real.exp_pos 1) 3
      have h1 : 8 * z ^ 3 * Real.exp 1 ^ 3 ≤ 27 * Real.exp (2 * z) := by
        have := mul_le_mul_of_nonneg_right hpow3 he3_pos.le
        rw [div_mul_cancel₀ _ he3_pos.ne'] at this; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.exp_pos (-z)).le 2)
      rw [mul_assoc 27, mul_comm (Real.exp (2 * z)), hexp_neg2, mul_one] at h2
      rw [← mul_div_assoc, le_div_iff₀ (Real.exp_pos 1)]
      nlinarith
    exact le_of_sq_le_sq hsq_bound (by positivity)

private def polyL1Norm (P : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|

private lemma polyL1Norm_eq_sum {P : ℝ[X]} {N : ℕ} (hN : P.natDegree ≤ N) :
    polyL1Norm P = ∑ j ∈ Finset.range (N + 1), |P.coeff j| := by
  rw [polyL1Norm]
  have hsub : ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| =
      ∑ j ∈ Finset.range (N + 1), |P.coeff j| := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hj), abs_zero]
  exact hsub

private lemma polyL1Norm_nonneg (P : ℝ[X]) : 0 ≤ polyL1Norm P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma polyL1Norm_sub_le (P Q : ℝ[X]) :
    polyL1Norm (P - Q) ≤ polyL1Norm P + polyL1Norm Q := by
  set N := max P.natDegree Q.natDegree
  rw [polyL1Norm_eq_sum ((Polynomial.natDegree_sub_le P Q).trans le_rfl : (P - Q).natDegree ≤ N),
    polyL1Norm_eq_sum (le_max_left P.natDegree Q.natDegree),
    polyL1Norm_eq_sum (le_max_right P.natDegree Q.natDegree), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ by rw [Polynomial.coeff_sub]; exact abs_sub _ _

private lemma polyL1Norm_C_mul (a : ℝ) (P : ℝ[X]) :
    polyL1Norm (Polynomial.C a * P) ≤ |a| * polyL1Norm P := by
  rw [polyL1Norm_eq_sum (Polynomial.natDegree_C_mul_le a P), polyL1Norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, abs_mul]

private lemma polyL1Norm_X_pow_mul (m : ℕ) (P : ℝ[X]) :
    polyL1Norm (Polynomial.X ^ m * P) ≤ polyL1Norm P := by
  have hdeg : (Polynomial.X ^ m * P).natDegree ≤ m + P.natDegree :=
    Polynomial.natDegree_mul_le.trans (by simp)
  rw [polyL1Norm_eq_sum hdeg, show m + P.natDegree + 1 = m + (P.natDegree + 1) by omega,
    Finset.sum_range_add]
  have hhead : ∑ j ∈ Finset.range m, |(Polynomial.X ^ m * P).coeff j| = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [Polynomial.coeff_X_pow_mul', show ¬ m ≤ j by have := Finset.mem_range.mp hj; omega]
  rw [hhead, zero_add, polyL1Norm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp [Polynomial.coeff_X_pow_mul']

private lemma polyL1Norm_derivative_le (P : ℝ[X]) :
    polyL1Norm (Polynomial.derivative P) ≤ (P.natDegree : ℝ) * polyL1Norm P := by
  rw [polyL1Norm_eq_sum ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ 1)),
    Finset.sum_range_succ]
  have hlast : (Polynomial.derivative P).coeff P.natDegree = 0 := by
    rw [Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul]
  rw [hlast, abs_zero, add_zero]
  calc ∑ j ∈ Finset.range P.natDegree, |(Polynomial.derivative P).coeff j|
      = ∑ j ∈ Finset.range P.natDegree, ((j + 1 : ℕ) : ℝ) * |P.coeff (j + 1)| :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Polynomial.coeff_derivative, abs_mul, mul_comm, abs_of_nonneg (by positivity)]
          push_cast; ring
    _ ≤ ∑ j ∈ Finset.range P.natDegree, (P.natDegree : ℝ) * |P.coeff (j + 1)| :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.mem_range.mp hj) (abs_nonneg _)
    _ = (P.natDegree : ℝ) * ∑ j ∈ Finset.range P.natDegree, |P.coeff (j + 1)| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (P.natDegree : ℝ) * polyL1Norm P := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [polyL1Norm, Finset.sum_range_succ']
        linarith [abs_nonneg (P.coeff 0)]

private lemma psiPoly_natDegree_le (k : ℕ) : (psiPoly k).natDegree ≤ 3 * k := by
  induction k with
  | zero => simp [psiPoly]
  | succ k ih =>
    rw [psiPoly, psiPolyStep]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : (2 * Polynomial.X ^ 3 : ℝ[X]).natDegree ≤ 3 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · have h2 : (Polynomial.derivative (psiPoly k)).natDegree ≤ (psiPoly k).natDegree - 1 :=
        Polynomial.natDegree_derivative_le (psiPoly k)
      exact Polynomial.natDegree_mul_le.trans (by simp; omega)

private lemma polyL1Norm_psiPoly_le (k : ℕ) :
    polyL1Norm (psiPoly k) ≤ 3 ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp [psiPoly, polyL1Norm]
  | succ k ih =>
    rw [psiPoly, psiPolyStep]
    have h1 : polyL1Norm (2 * Polynomial.X ^ 3 * psiPoly k) ≤ 2 * polyL1Norm (psiPoly k) := by
      have hC : (2 * Polynomial.X ^ 3 * psiPoly k : ℝ[X]) =
          Polynomial.C 2 * (Polynomial.X ^ 3 * psiPoly k) := by
        rw [Polynomial.C_ofNat, mul_assoc]
      rw [hC]
      refine (polyL1Norm_C_mul 2 _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (polyL1Norm_X_pow_mul 3 _) (by norm_num)
    have h2 : polyL1Norm (Polynomial.X ^ 2 * Polynomial.derivative (psiPoly k)) ≤
        (3 * (k : ℝ)) * polyL1Norm (psiPoly k) := by
      refine (polyL1Norm_X_pow_mul 2 _).trans ((polyL1Norm_derivative_le _).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (polyL1Norm_nonneg _)
      exact (Nat.cast_le.mpr (psiPoly_natDegree_le k)).trans_eq (by push_cast; ring)
    calc polyL1Norm (2 * Polynomial.X ^ 3 * psiPoly k -
          Polynomial.X ^ 2 * Polynomial.derivative (psiPoly k))
        ≤ polyL1Norm (2 * Polynomial.X ^ 3 * psiPoly k) +
            polyL1Norm (Polynomial.X ^ 2 * Polynomial.derivative (psiPoly k)) :=
          polyL1Norm_sub_le _ _
      _ ≤ 2 * polyL1Norm (psiPoly k) + (3 * (k : ℝ)) * polyL1Norm (psiPoly k) := add_le_add h1 h2
      _ ≤ (3 * ((k : ℝ) + 1)) * polyL1Norm (psiPoly k) := by
          have hnn : 0 ≤ polyL1Norm (psiPoly k) := polyL1Norm_nonneg _
          linarith
      _ ≤ (3 * ((k : ℝ) + 1)) * (3 ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 3 ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; ring

private lemma abs_eval_mul_exp_neg_sq_mul_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (P : ℝ[X]) (v : ℝ) :
    |P.eval v * Real.exp (-c * v ^ 2)| ≤
      polyL1Norm P * (1 + c⁻¹ ^ ((P.natDegree + 1) / 2) *
        (((P.natDegree + 1) / 2).factorial : ℝ)) := by
  have hexp_pos : 0 < Real.exp (-c * v ^ 2) := Real.exp_pos _
  have hcinv : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.mpr hc1
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      |P.coeff j| * |v| ^ j * Real.exp (-c * v ^ 2) ≤
        |P.coeff j| * (1 + c⁻¹ ^ ((P.natDegree + 1) / 2) *
          (((P.natDegree + 1) / 2).factorial : ℝ)) := fun j hj ↦ by
    have hj_le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    set m : ℕ := (j + 1) / 2
    have hm_le : m ≤ (P.natDegree + 1) / 2 := Nat.div_le_div_right (Nat.succ_le_succ hj_le)
    have hpow_le : |v| ^ j ≤ 1 + (v ^ 2) ^ m := by
      by_cases hv : |v| ≤ 1
      · have h1 : |v| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
        linarith [pow_nonneg (sq_nonneg v) m]
      · calc |v| ^ j ≤ |v| ^ (2 * m) := pow_le_pow_right₀ (not_le.mp hv).le (by omega)
          _ = (v ^ 2) ^ m := by rw [pow_mul, sq_abs]
          _ ≤ 1 + (v ^ 2) ^ m := le_add_of_nonneg_left zero_le_one
    have hexp1 : Real.exp (-c * v ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg v))
    have hexp2 : (v ^ 2) ^ m * Real.exp (-c * v ^ 2) ≤ c⁻¹ ^ m * (m.factorial : ℝ) := by
      have hfac := Real.pow_div_factorial_le_exp (c * v ^ 2) (mul_nonneg hc.le (sq_nonneg v)) m
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))] at hfac
      have hexp_le : (c * v ^ 2) ^ m * Real.exp (-c * v ^ 2) ≤ (m.factorial : ℝ) := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        nlinarith
      conv_lhs =>
        lhs
        rw [show v ^ 2 = c⁻¹ * (c * v ^ 2) from by field_simp [hc.ne'], mul_pow]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hpow_cinv : c⁻¹ ^ m ≤ c⁻¹ ^ ((P.natDegree + 1) / 2) := pow_le_pow_right₀ hcinv hm_le
    have hm_fac : (m.factorial : ℝ) ≤ (((P.natDegree + 1) / 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hm_le
    have hprod : c⁻¹ ^ m * (m.factorial : ℝ) ≤
        c⁻¹ ^ ((P.natDegree + 1) / 2) * (((P.natDegree + 1) / 2).factorial : ℝ) :=
      mul_le_mul hpow_cinv hm_fac (by positivity) (by positivity)
    calc |P.coeff j| * |v| ^ j * Real.exp (-c * v ^ 2)
        ≤ |P.coeff j| * (1 + (v ^ 2) ^ m) * Real.exp (-c * v ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
            hexp_pos.le
      _ = |P.coeff j| * (Real.exp (-c * v ^ 2) + (v ^ 2) ^ m * Real.exp (-c * v ^ 2)) := by ring
      _ ≤ |P.coeff j| * (1 + c⁻¹ ^ ((P.natDegree + 1) / 2) *
            (((P.natDegree + 1) / 2).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [abs_mul, abs_of_pos hexp_pos, Polynomial.eval_eq_sum_range]
  calc |∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * v ^ j| * Real.exp (-c * v ^ 2)
      ≤ (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * v ^ j|) * Real.exp (-c * v ^ 2) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hexp_pos.le
    _ = ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * |v| ^ j * Real.exp (-c * v ^ 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
          |P.coeff j| * (1 + c⁻¹ ^ ((P.natDegree + 1) / 2) *
            (((P.natDegree + 1) / 2).factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = polyL1Norm P * (1 + c⁻¹ ^ ((P.natDegree + 1) / 2) *
          (((P.natDegree + 1) / 2).factorial : ℝ)) := by
        rw [← Finset.sum_mul, polyL1Norm]

/-- Uniform bound on `k`-th derivatives of `carmonZeroChainPsi`. -/
theorem abs_iteratedDeriv_carmonZeroChainPsi_le (k : ℕ) (t : ℝ) :
    |iteratedDeriv k carmonZeroChainPsi t| ≤
      Real.exp 1 * 6 ^ k * (k.factorial : ℝ) * (1 + (((3 * k + 1) / 2).factorial : ℝ)) := by
  by_cases ht : t ≤ 1 / 2
  · rw [iteratedDeriv_carmonZeroChainPsi_of_le k ht, abs_zero]; positivity
  · rw [iteratedDeriv_carmonZeroChainPsi, psiBase_of_pos (by linarith), abs_mul,
      abs_of_pos (by positivity : 0 < Real.exp 1 * 2 ^ k)]
    have heval := abs_eval_mul_exp_neg_sq_mul_le (c := 1) one_pos le_rfl (psiPoly k) (2 * t - 1)⁻¹
    simp only [neg_mul, one_mul, inv_one, one_pow] at heval
    have hfac : (((psiPoly k).natDegree + 1) / 2).factorial ≤ ((3 * k + 1) / 2).factorial :=
      Nat.factorial_le (Nat.div_le_div_right (Nat.succ_le_succ (psiPoly_natDegree_le k)))
    have hfacR : ((((psiPoly k).natDegree + 1) / 2).factorial : ℝ) ≤
        (((3 * k + 1) / 2).factorial : ℝ) := by exact_mod_cast hfac
    have hbound : |(psiPoly k).eval (2 * t - 1)⁻¹ * Real.exp (-(2 * t - 1)⁻¹ ^ 2)| ≤
        (3 ^ k * (k.factorial : ℝ)) * (1 + (((3 * k + 1) / 2).factorial : ℝ)) :=
      heval.trans
        (mul_le_mul (polyL1Norm_psiPoly_le k) (by linarith) (by positivity) (by positivity))
    calc Real.exp 1 * 2 ^ k * |(psiPoly k).eval (2 * t - 1)⁻¹ * Real.exp (-(2 * t - 1)⁻¹ ^ 2)|
        ≤ Real.exp 1 * 2 ^ k *
            ((3 ^ k * (k.factorial : ℝ)) * (1 + (((3 * k + 1) / 2).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = Real.exp 1 * 6 ^ k * (k.factorial : ℝ) * (1 + (((3 * k + 1) / 2).factorial : ℝ)) := by
          rw [show (6 : ℝ) ^ k = (2 : ℝ) ^ k * 3 ^ k from by rw [← mul_pow]; norm_num]; ring

/-- The smooth Gaussian CDF-type building block `Φ` of Carmon et al. (2020):
`Φ(t) = √e * ∫_{-∞}^t exp(-s^2 / 2) ds`. -/
def carmonZeroChainPhi (t : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1) * ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2)

theorem carmonZeroChainPhi_def (t : ℝ) :
    carmonZeroChainPhi t = Real.sqrt (Real.exp 1) * ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2) := by
  unfold carmonZeroChainPhi; rfl

private lemma integrable_gaussian_half : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) := by
  simpa only [show ∀ s : ℝ, -2⁻¹ * s ^ 2 = -s ^ 2 / 2 from fun s ↦ by ring] using
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹)

private lemma integral_gaussian_half :
    ∫ s : ℝ, Real.exp (-s ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  simpa only [neg_mul, one_div, div_inv_eq_mul, mul_comm Real.pi 2,
    show ∀ s : ℝ, -(2⁻¹ * s ^ 2) = -s ^ 2 / 2 from fun s ↦ by ring] using
    integral_gaussian (1 / 2 : ℝ)

/-- Smoothness and explicit derivative formula for `carmonZeroChainPhi`:
`(carmonZeroChainPhi)'(t) = √e * exp(-t^2 / 2)`. -/
theorem hasDerivAt_carmonZeroChainPhi (t : ℝ) :
    HasDerivAt carmonZeroChainPhi (Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2)) t := by
  have heq : ∀ u : ℝ, ∫ s in Set.Iic u, Real.exp (-s ^ 2 / 2) =
      (∫ s in Set.Iic 0, Real.exp (-s ^ 2 / 2)) +
        ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2 / 2) := fun u ↦ by
    linarith [intervalIntegral.integral_Iic_sub_Iic integrable_gaussian_half.integrableOn
      integrable_gaussian_half.integrableOn (a := 0) (b := u)]
  have hc0 : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) := by fun_prop
  have hd : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2 / 2))
      (Real.exp (-t ^ 2 / 2)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc0.intervalIntegrable 0 t)
      (hc0.stronglyMeasurableAtFilter _ _) hc0.continuousAt
  have hc : carmonZeroChainPhi = fun u ↦ Real.sqrt (Real.exp 1) *
      ((∫ s in Set.Iic 0, Real.exp (-s ^ 2 / 2)) +
        ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2 / 2)) :=
    funext fun u ↦ by rw [carmonZeroChainPhi_def, heq u]
  rw [hc]
  exact (hd.const_add _).const_mul _

theorem deriv_carmonZeroChainPhi (t : ℝ) :
    deriv carmonZeroChainPhi t = Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2) :=
  (hasDerivAt_carmonZeroChainPhi t).deriv

/-- Global `C^∞` regularity of `carmonZeroChainPhi`. -/
theorem contDiff_carmonZeroChainPhi : ContDiff ℝ ∞ carmonZeroChainPhi := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_carmonZeroChainPhi t).differentiableAt, ?_⟩
  rw [show deriv carmonZeroChainPhi = fun t ↦ Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2) from
    funext deriv_carmonZeroChainPhi]
  fun_prop

theorem carmonZeroChainPhi_pos (t : ℝ) : 0 < carmonZeroChainPhi t := by
  rw [carmonZeroChainPhi_def]
  refine mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) ?_
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) := by fun_prop
  have hpos_int : 0 < ∫ s in Set.Ioc (t - 1) t, Real.exp (-s ^ 2 / 2) := by
    rw [← intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t)]
    exact intervalIntegral.integral_pos (by linarith) hc.continuousOn
      (fun s _ ↦ (Real.exp_pos _).le) ⟨t, Set.mem_Icc.mpr ⟨by linarith, le_rfl⟩, Real.exp_pos _⟩
  exact lt_of_lt_of_le hpos_int (setIntegral_mono_set integrable_gaussian_half.integrableOn
    (ae_of_all _ fun s ↦ (Real.exp_pos _).le) Set.Ioc_subset_Iic_self.eventuallySubset)

theorem carmonZeroChainPhi_nonneg (t : ℝ) : 0 ≤ carmonZeroChainPhi t :=
  (carmonZeroChainPhi_pos t).le

/-- Exact value `carmonZeroChainPhi 0 = √(2 * π * e) / 2`. -/
theorem carmonZeroChainPhi_zero :
    carmonZeroChainPhi 0 = Real.sqrt (2 * Real.pi * Real.exp 1) / 2 := by
  rw [carmonZeroChainPhi_def]
  have hsymm : ∫ s in Set.Iic (0 : ℝ), Real.exp (-s ^ 2 / 2) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2) := by
    rw [show (0 : ℝ) = -0 from neg_zero.symm,
      ← integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))]
    simp only [neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp
  have htot : (∫ s in Set.Iic (0 : ℝ), Real.exp (-s ^ 2 / 2)) +
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2)) = ∫ s : ℝ, Real.exp (-s ^ 2 / 2) :=
    intervalIntegral.integral_Iic_add_Ioi integrable_gaussian_half.integrableOn
      integrable_gaussian_half.integrableOn
  rw [hsymm] at htot ⊢
  have hval : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
    linarith [integral_gaussian_half]
  rw [hval, ← mul_div_assoc, ← Real.sqrt_mul (Real.exp_pos 1).le, mul_comm (Real.exp 1)]

theorem carmonZeroChainPhi_le (t : ℝ) :
    carmonZeroChainPhi t ≤ Real.sqrt (2 * Real.pi * Real.exp 1) := by
  rw [carmonZeroChainPhi_def]
  have hle : ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2) ≤ ∫ s : ℝ, Real.exp (-s ^ 2 / 2) :=
    setIntegral_le_integral integrable_gaussian_half (ae_of_all _ fun s ↦ (Real.exp_pos _).le)
  rw [integral_gaussian_half] at hle
  calc Real.sqrt (Real.exp 1) * ∫ s in Set.Iic t, Real.exp (-s ^ 2 / 2)
      ≤ Real.sqrt (Real.exp 1) * Real.sqrt (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Real.pi * Real.exp 1) := by
        rw [← Real.sqrt_mul (Real.exp_pos 1).le, mul_comm (Real.exp 1)]

/-- Uniform upper bound `carmonZeroChainPhi t ≤ 5`. -/
theorem carmonZeroChainPhi_le_five (t : ℝ) : carmonZeroChainPhi t ≤ 5 := by
  refine (carmonZeroChainPhi_le t).trans ?_
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by nlinarith [Real.pi_pos, Real.exp_pos 1]⟩

theorem deriv_carmonZeroChainPhi_pos (t : ℝ) : 0 < deriv carmonZeroChainPhi t := by
  rw [deriv_carmonZeroChainPhi]; positivity

theorem deriv_carmonZeroChainPhi_le (t : ℝ) :
    deriv carmonZeroChainPhi t ≤ Real.sqrt (Real.exp 1) := by
  rw [deriv_carmonZeroChainPhi]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]

private lemma sqrt_exp_one_mul_exp_neg_half :
    Real.sqrt (Real.exp 1) * Real.exp (-1 / 2) = 1 := by
  have hsqrt : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    norm_num
  rw [hsqrt, ← Real.exp_add]; norm_num

/-- Lower bound `1 ≤ deriv carmonZeroChainPhi t` for `|t| ≤ 1`. -/
theorem one_le_deriv_carmonZeroChainPhi {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ deriv carmonZeroChainPhi t := by
  rw [deriv_carmonZeroChainPhi]
  have hsq : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hexp : Real.exp (-1 / 2) ≤ Real.exp (-t ^ 2 / 2) := by rw [Real.exp_le_exp]; linarith
  linarith [mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg (Real.exp 1)),
    sqrt_exp_one_mul_exp_neg_half]

/-- Strict lower bound `1 < deriv carmonZeroChainPhi t` for `|t| < 1`. -/
theorem one_lt_deriv_carmonZeroChainPhi {t : ℝ} (ht : |t| < 1) :
    1 < deriv carmonZeroChainPhi t := by
  rw [deriv_carmonZeroChainPhi]
  have hsq : t ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hexp : Real.exp (-1 / 2) < Real.exp (-t ^ 2 / 2) := by rw [Real.exp_lt_exp]; linarith
  linarith [mul_lt_mul_of_pos_left hexp (Real.sqrt_pos.mpr (Real.exp_pos 1)),
    sqrt_exp_one_mul_exp_neg_half]

private def phiPoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => Polynomial.derivative (phiPoly k) - Polynomial.X * phiPoly k

private lemma phiPoly_natDegree_le (k : ℕ) : (phiPoly k).natDegree ≤ k := by
  induction k with
  | zero => simp [phiPoly]
  | succ k ih =>
    rw [phiPoly]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_derivative_le (phiPoly k)).trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by simp; omega)

private lemma polyL1Norm_phiPoly_le (k : ℕ) : polyL1Norm (phiPoly k) ≤ (k.factorial : ℝ) := by
  induction k with
  | zero => simp [phiPoly, polyL1Norm]
  | succ k ih =>
    rw [phiPoly]
    have h1 : polyL1Norm (Polynomial.derivative (phiPoly k)) ≤
        (k : ℝ) * polyL1Norm (phiPoly k) := by
      refine (polyL1Norm_derivative_le _).trans ?_
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast phiPoly_natDegree_le k) (polyL1Norm_nonneg _)
    have h2 : polyL1Norm (Polynomial.X * phiPoly k) ≤ polyL1Norm (phiPoly k) := by
      simpa using polyL1Norm_X_pow_mul 1 (phiPoly k)
    calc polyL1Norm (Polynomial.derivative (phiPoly k) - Polynomial.X * phiPoly k)
        ≤ polyL1Norm (Polynomial.derivative (phiPoly k)) +
            polyL1Norm (Polynomial.X * phiPoly k) := polyL1Norm_sub_le _ _
      _ ≤ ((k : ℝ) + 1) * polyL1Norm (phiPoly k) := by linarith
      _ ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((k + 1).factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring

private lemma iteratedDeriv_exp_neg_sq_half (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) t =
      (phiPoly k).eval t * Real.exp (-t ^ 2 / 2) := by
  induction k generalizing t with
  | zero => simp [phiPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) =
        fun s : ℝ ↦ (phiPoly k).eval s * Real.exp (-s ^ 2 / 2) from funext ih]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t :=
      ((((hasDerivAt_id t).fun_pow 2).neg.div_const 2).congr_deriv (by dsimp; ring)).exp
    change deriv ((fun s ↦ (phiPoly k).eval s) * (fun s ↦ Real.exp (-s ^ 2 / 2))) t = _
    rw [(((phiPoly k).hasDerivAt t).mul hexp).deriv, phiPoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma iteratedDeriv_succ_carmonZeroChainPhi (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) carmonZeroChainPhi t =
      Real.sqrt (Real.exp 1) * (phiPoly m).eval t * Real.exp (-t ^ 2 / 2) := by
  rw [iteratedDeriv_succ', show deriv carmonZeroChainPhi =
      fun s : ℝ ↦ Real.sqrt (Real.exp 1) * Real.exp (-s ^ 2 / 2) from
    funext deriv_carmonZeroChainPhi, iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_sq_half]
  ring

/-- Uniform bound on `(m + 1)`-th derivatives of `carmonZeroChainPhi`. -/
theorem abs_iteratedDeriv_succ_carmonZeroChainPhi_le (m : ℕ) (t : ℝ) :
    |iteratedDeriv (m + 1) carmonZeroChainPhi t| ≤
      Real.sqrt (Real.exp 1) * (m.factorial : ℝ) *
        (1 + 2 ^ ((m + 1) / 2) * (((m + 1) / 2).factorial : ℝ)) := by
  rw [iteratedDeriv_succ_carmonZeroChainPhi, mul_assoc, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have heval := abs_eval_mul_exp_neg_sq_mul_le (c := 1 / 2) (by norm_num) (by norm_num)
    (phiPoly m) t
  simp only [one_div, inv_inv] at heval
  rw [show -t ^ 2 / 2 = -2⁻¹ * t ^ 2 from by ring]
  have hdeg : ((phiPoly m).natDegree + 1) / 2 ≤ (m + 1) / 2 :=
    Nat.div_le_div_right (Nat.succ_le_succ (phiPoly_natDegree_le m))
  have hpow : (2 : ℝ) ^ (((phiPoly m).natDegree + 1) / 2) ≤ 2 ^ ((m + 1) / 2) :=
    pow_le_pow_right₀ (by norm_num) hdeg
  have hfac : ((((phiPoly m).natDegree + 1) / 2).factorial : ℝ) ≤
      (((m + 1) / 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hdeg
  have hprod : 2 ^ (((phiPoly m).natDegree + 1) / 2) *
      ((((phiPoly m).natDegree + 1) / 2).factorial : ℝ) ≤
      2 ^ ((m + 1) / 2) * (((m + 1) / 2).factorial : ℝ) :=
    mul_le_mul hpow hfac (by positivity) (by positivity)
  have hadd : 1 + 2 ^ (((phiPoly m).natDegree + 1) / 2) *
      ((((phiPoly m).natDegree + 1) / 2).factorial : ℝ) ≤
      1 + 2 ^ ((m + 1) / 2) * (((m + 1) / 2).factorial : ℝ) := by linarith
  have hmid : |(phiPoly m).eval t * Real.exp (-2⁻¹ * t ^ 2)| ≤
      (m.factorial : ℝ) * (1 + 2 ^ ((m + 1) / 2) * (((m + 1) / 2).factorial : ℝ)) :=
    heval.trans (mul_le_mul (polyL1Norm_phiPoly_le m) hadd (by positivity) (by positivity))
  calc Real.sqrt (Real.exp 1) * |(phiPoly m).eval t * Real.exp (-2⁻¹ * t ^ 2)|
      ≤ Real.sqrt (Real.exp 1) *
          ((m.factorial : ℝ) * (1 + 2 ^ ((m + 1) / 2) * (((m + 1) / 2).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.exp 1) * (m.factorial : ℝ) *
          (1 + 2 ^ ((m + 1) / 2) * (((m + 1) / 2).factorial : ℝ)) := by ring

end CarmonAux

section Witnesses

/-- Nontrivial positive and negative value/derivative witnesses for `carmonZeroChainPsi`. -/
theorem carmonZeroChainPsi_witness :
    carmonZeroChainPsi 0 = 0 ∧ 0 < carmonZeroChainPsi (3 / 4) ∧
      ¬ 1 < carmonZeroChainPsi 1 ∧ deriv carmonZeroChainPsi 1 = 4 := by
  refine ⟨carmonZeroChainPsi_of_le (by norm_num), carmonZeroChainPsi_pos (by norm_num), ?_,
    deriv_carmonZeroChainPsi_one⟩
  rw [carmonZeroChainPsi_one]
  exact lt_irrefl 1

/-- Nontrivial positive and negative value/derivative witnesses for `carmonZeroChainPhi`. -/
theorem carmonZeroChainPhi_witness :
    0 < carmonZeroChainPhi 0 ∧ carmonZeroChainPhi 0 < 5 ∧
      1 < deriv carmonZeroChainPhi 0 ∧ ¬ 1 < deriv carmonZeroChainPhi 1 := by
  refine ⟨carmonZeroChainPhi_pos 0, ?_, one_lt_deriv_carmonZeroChainPhi (by norm_num), ?_⟩
  · rw [carmonZeroChainPhi_zero]
    have h5 : Real.sqrt (2 * Real.pi * Real.exp 1) ≤ 5 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith [Real.pi_pos, Real.exp_pos 1]⟩
    linarith
  · rw [deriv_carmonZeroChainPhi, show -(1 : ℝ) ^ 2 / 2 = -1 / 2 by norm_num,
      sqrt_exp_one_mul_exp_neg_half]
    exact lt_irrefl 1

end Witnesses

end Optimization

end
