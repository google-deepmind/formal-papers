/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DiscreteFractional.Equivalence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Fourier.WienerAlgebra
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Binomial

/-!
# Linearized Asymptotic Stability of Discrete Fractional Volterra Equations

Develops the linear and linearized asymptotic stability theory for discrete Caputo and Volterra
fractional difference equations of order $0 < \alpha \le 1$ under standard Lean axioms:

1. **Linear Volterra difference equations**: `DiscreteFractional.linearVolterraOrbit`,
   `DiscreteFractional.linearVolterraSol`, homogeneity in the initial value, and reduction to
   geometric powers $a^t x_0$ at $\alpha = 1$.
2. **Binomial characteristic kernels and disk zero-freeness**: properties of
   $b_k = \mathrm{multichoose}(-\alpha, k)$ and $c_k = \mathrm{volterraCharCoeff}(\alpha, a, k)$,
   partial-sum identity $\sum_{k=0}^N b_k = \mathrm{multichoose}(1 - \alpha, N) \to 0$, uniform
   power-series identity $\sum_{k=0}^\infty b_k z^k = (1 - z)^\alpha$ on $|z| \le 1$, and
   zero-freeness of $(1 - z)^\alpha - (a - 1)z$ on $|z| \le 1$ for $1 - 2^\alpha < a < 1$.
3. **Causal $\ell^1(\mathbb{N})$ resolvent via the Wiener algebra**: construction of
   `DiscreteFractional.volterraResolventCoeff` via Wiener's $1/f$ theorem on `AddLpOneAlgebra ℤ`
   and Cauchy power series on the open unit disk, causal convolution inversion
   `DiscreteFractional.sum_volterraChar_mul_resolvent`, and the fundamental solution
   `DiscreteFractional.linearVolterraFund` with uniform boundedness and decay to zero.
4. **Variation of constants and stability theorems**:
   `DiscreteFractional.volterra_variation_of_constants`, linear decay
   `DiscreteFractional.linearVolterraOrbit_tendsto_zero`, nonautonomous small-perturbation
   asymptotic stability `DiscreteFractional.nonautonomous_volterra_asymptotically_stable`,
   first-approximation asymptotic stability
   `DiscreteFractional.isAsymptoticallyStable_of_deriv_mem_Ioo`, boundedness for bounded maps
   `DiscreteFractional.volterraMapSol_bounded_of_map_bounded`, and boundary sharpness witnesses at
   $a = 1$ and $a = 1 - 2^1 = -1$.

## References

* Sachin Bhalekar, Janardhan Chevala, Prashant M. Gade, *Dynamical Analysis Of Fractional Order
  Generalized Logistic Map*, arXiv:2409.07174 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace DiscreteFractional

/-! ### Linear Volterra Equations -/

section LinearVolterra

/-- The unique trajectory $y : \mathbb{N} \to \mathbb{R}$ of the linear fractional Volterra
equation with multiplier $a \in \mathbb{R}$, order $\alpha \in \mathbb{R}$, and initial value
$x_0 \in \mathbb{R}$, corresponding to $f(u) = a u$. -/
noncomputable def linearVolterraOrbit (α a x₀ : ℝ) : ℕ → ℝ := volterraMapOrbit α (fun u ↦ a * u) x₀

/-- Definitional unfolding of `DiscreteFractional.linearVolterraOrbit`. -/
theorem linearVolterraOrbit_def (α a x₀ : ℝ) :
    linearVolterraOrbit α a x₀ = volterraMapOrbit α (fun u ↦ a * u) x₀ := rfl

/-- Zero-time value of `DiscreteFractional.linearVolterraOrbit`. -/
@[simp, grind =]
theorem linearVolterraOrbit_zero (α a x₀ : ℝ) : linearVolterraOrbit α a x₀ 0 = x₀ := by
  rw [linearVolterraOrbit_def, volterraMapOrbit_zero]

/-- Successor step of `DiscreteFractional.linearVolterraOrbit`. -/
theorem linearVolterraOrbit_succ (α a x₀ : ℝ) (t : ℕ) :
    linearVolterraOrbit α a x₀ (t + 1) = x₀ + ∑ j ∈ Finset.range (t + 1),
      fracKernel α (t - j) * ((a - 1) * linearVolterraOrbit α a x₀ j) := by
  rw [linearVolterraOrbit_def, volterraMapOrbit_succ]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← linearVolterraOrbit_def]; ring

/-- Linearity in the initial value:
`DiscreteFractional.linearVolterraOrbit α a x₀ t = x₀ * linearVolterraOrbit α a 1 t`. -/
theorem linearVolterraOrbit_eq_mul_self (α a x₀ : ℝ) (t : ℕ) :
    linearVolterraOrbit α a x₀ t = x₀ * linearVolterraOrbit α a 1 t := by
  induction t using Nat.strong_induction_on with
  | ind t ih => cases t with
    | zero => rw [linearVolterraOrbit_zero, linearVolterraOrbit_zero, mul_one]
    | succ t =>
      rw [linearVolterraOrbit_succ, linearVolterraOrbit_succ, mul_add, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [ih j (Finset.mem_range.mp hj)]; ring

/-- At integer order $\alpha = 1$,
`DiscreteFractional.linearVolterraOrbit 1 a x₀ t = a ^ t * x₀`. -/
theorem linearVolterraOrbit_one_eq_pow_mul (a x₀ : ℝ) (t : ℕ) :
    linearVolterraOrbit 1 a x₀ t = a ^ t * x₀ := by
  rw [linearVolterraOrbit_def, volterraMapOrbit_one_eq_iterate]
  induction t with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ t ih => rw [Function.iterate_succ_apply', ih, pow_succ']; ring

/-- Predicate stating that $y : \mathbb{N} \to \mathbb{R}$ solves the linear fractional Volterra
equation of order $\alpha$ and multiplier $a$. -/
def linearVolterraSol (α a : ℝ) (y : ℕ → ℝ) : Prop := volterraMapSol α (fun u ↦ a * u) y

/-- Definitional unfolding of `DiscreteFractional.linearVolterraSol`. -/
theorem linearVolterraSol_def (α a : ℝ) (y : ℕ → ℝ) :
    linearVolterraSol α a y = volterraMapSol α (fun u ↦ a * u) y := rfl

/-- Characterization of `DiscreteFractional.linearVolterraSol α a y` via
`DiscreteFractional.linearVolterraOrbit`. -/
@[simp, grind =]
theorem linearVolterraSol_iff_eq {α a : ℝ} {y : ℕ → ℝ} :
    linearVolterraSol α a y ↔ y = linearVolterraOrbit α a (y 0) :=
  volterraMapSol_iff_eq_volterraMapOrbit

/-- `DiscreteFractional.linearVolterraOrbit α a x₀` always satisfies
`DiscreteFractional.linearVolterraSol α a`. -/
theorem linearVolterraSol_linearVolterraOrbit (α a x₀ : ℝ) :
    linearVolterraSol α a (linearVolterraOrbit α a x₀) :=
  volterraMapSol_volterraMapOrbit α (fun u ↦ a * u) x₀

/-- Explicit Volterra summation characterization of `DiscreteFractional.linearVolterraSol`. -/
theorem linearVolterraSol_iff_forall_eq {α a : ℝ} {y : ℕ → ℝ} :
    linearVolterraSol α a y ↔ ∀ t : ℕ, y t = y 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * ((a - 1) * y (j - 1)) := by
  rw [linearVolterraSol_def, volterraMapSol_def]; refine forall_congr' fun t ↦ ?_
  have hsum : ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (a * y (j - 1) - y (j - 1)) =
      ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * ((a - 1) * y (j - 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]

end LinearVolterra

/-! ### Binomial Characteristic Kernels and Disk Zero-Freeness -/

section CharacteristicKernel

/-- The $m$-th characteristic coefficient $c_m$ of the linear discrete fractional Volterra
equation with order $\alpha$ and multiplier $a$, satisfying
$\sum_{m=0}^\infty c_m z^m = (1 - z)^\alpha - (a - 1) z$ on $|z| \le 1$. -/
noncomputable def volterraCharCoeff (α a : ℝ) (m : ℕ) : ℝ :=
  Ring.multichoose (-α) m - if m = 1 then a - 1 else 0

/-- Definitional unfolding of `DiscreteFractional.volterraCharCoeff`. -/
theorem volterraCharCoeff_def (α a : ℝ) (m : ℕ) :
    volterraCharCoeff α a m = Ring.multichoose (-α) m - if m = 1 then a - 1 else 0 := rfl

/-- At index $m = 0$, `DiscreteFractional.volterraCharCoeff α a 0 = 1`. -/
@[simp, grind =]
theorem volterraCharCoeff_zero (α a : ℝ) : volterraCharCoeff α a 0 = 1 := by
  simp [volterraCharCoeff_def]

/-- At index $m = 1$, `DiscreteFractional.volterraCharCoeff α a 1 = 1 - a - α`. -/
@[simp, grind =]
theorem volterraCharCoeff_one (α a : ℝ) : volterraCharCoeff α a 1 = 1 - a - α := by
  simp only [volterraCharCoeff_def, ↓reduceIte, Ring.multichoose_one_right]; ring

/-- For $m \ge 2$, `DiscreteFractional.volterraCharCoeff α a m = Ring.multichoose (-α) m`. -/
theorem volterraCharCoeff_of_two_le (α a : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    volterraCharCoeff α a m = Ring.multichoose (-α) m := by
  have hne : m ≠ 1 := by omega
  simp [volterraCharCoeff_def, hne]

/-- Recurrence step for real `Ring.multichoose`:
$\mathrm{multichoose}(r, k + 1) = \mathrm{multichoose}(r, k)\,\frac{r + k}{k + 1}$. -/
theorem multichoose_succ_right (r : ℝ) (k : ℕ) :
    Ring.multichoose r (k + 1) = Ring.multichoose r k * (r + (k : ℝ)) / ((k : ℝ) + 1) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (k + 1)
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
    ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, ← Polynomial.ascPochhammer_smeval_eq_eval,
    ← h0, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkfac : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ (mul_ne_zero hk1 hkfac)
  calc ((k : ℝ) + 1) * (Nat.factorial k : ℝ) * Ring.multichoose r (k + 1) =
        (Nat.factorial k : ℝ) * Ring.multichoose r k * (r + (k : ℝ)) := by linear_combination h1
    _ = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) *
          (Ring.multichoose r k * (r + (k : ℝ)) / ((k : ℝ) + 1)) := by field_simp

private lemma multichoose_zero_of_pos (n : ℕ) (hn : 1 ≤ n) : Ring.multichoose (0 : ℝ) n = 0 := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih => cases m with
    | zero => simp
    | succ m => rw [multichoose_succ_right, ih (Nat.succ_pos m), zero_mul, zero_div]

/-- For $0 < \alpha \le 1$ and $k \ge 1$, `Ring.multichoose (-α) k ≤ 0`. -/
theorem multichoose_neg_nonpos_of_pos {α : ℝ} (_ : 0 < α) (h1 : α ≤ 1) :
    ∀ k : ℕ, 1 ≤ k → Ring.multichoose (-α) k ≤ 0 := by
  intro k hk; induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih => cases m with
    | zero => rw [zero_add, Ring.multichoose_one_right]; linarith
    | succ m =>
      rw [multichoose_succ_right]
      have hfac : 0 ≤ -α + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (ih (Nat.succ_pos m)) hfac) (by positivity)

/-- For $0 < \alpha \le 1$ and all $k \in \mathbb{N}$, `0 ≤ Ring.multichoose (1 - α) k`. -/
theorem multichoose_one_sub_nonneg {α : ℝ} (_ : 0 < α) (h1 : α ≤ 1) (k : ℕ) :
    0 ≤ Ring.multichoose (1 - α) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multichoose_succ_right]; exact div_nonneg (mul_nonneg ih (by linarith)) (by positivity)

/-- For $0 < \alpha \le 1$ and all $k \in \mathbb{N}$, `Ring.multichoose (1 - α) k ≤ 1`. -/
theorem multichoose_one_sub_le_one {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (k : ℕ) :
    Ring.multichoose (1 - α) k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multichoose_succ_right]; have hnn := multichoose_one_sub_nonneg h0 h1 k
    have hnum : 1 - α + (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc Ring.multichoose (1 - α) k * (1 - α + (k : ℝ)) / ((k : ℝ) + 1) ≤
          1 * ((k : ℝ) + 1) / ((k : ℝ) + 1) := by gcongr
      _ = 1 := by field_simp

/-- Partial-sum identity for the negative-order binomial kernel:
$\sum_{k=0}^N \mathrm{multichoose}(-\alpha, k) = \mathrm{multichoose}(1 - \alpha, N)$. -/
theorem sum_multichoose_neg_eq (α : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), Ring.multichoose (-α) k = Ring.multichoose (1 - α) N := by
  have hconv := sum_multichoose_mul_multichoose (-α) 1 N
  have h1 : ∑ k ∈ Finset.range (N + 1),
      Ring.multichoose (-α) k * Ring.multichoose (1 : ℝ) (N - k) =
      ∑ k ∈ Finset.range (N + 1), Ring.multichoose (-α) k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Ring.multichoose_one, mul_one]
  rw [h1, show -α + 1 = 1 - α by ring] at hconv; exact hconv

/-- For $0 < \alpha \le 1$, $\mathrm{multichoose}(1 - \alpha, N) \to 0$ as $N \to \infty$. -/
theorem tendsto_multichoose_one_sub_zero {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ Ring.multichoose (1 - α) N) atTop (𝓝 0) := by
  have hle : ∀ N : ℕ, Ring.multichoose (1 - α) N ≤
      Real.exp (-α * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [multichoose_succ_right]
      have hfactor : (1 - α + (N : ℝ)) / ((N : ℝ) + 1) ≤
          Real.exp (-α * ((1 : ℝ) / ((N : ℝ) + 1))) := by
        have hEq : (1 - α + (N : ℝ)) / ((N : ℝ) + 1) = -α * ((1 : ℝ) / ((N : ℝ) + 1)) + 1 := by
          have hN : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [hEq]; exact Real.add_one_le_exp _
      have hnn : 0 ≤ (1 - α + (N : ℝ)) / ((N : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
      calc Ring.multichoose (1 - α) N * (1 - α + (N : ℝ)) / ((N : ℝ) + 1) =
            Ring.multichoose (1 - α) N * ((1 - α + (N : ℝ)) / ((N : ℝ) + 1)) := by ring
        _ ≤ Real.exp (-α * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) *
              Real.exp (-α * ((1 : ℝ) / ((N : ℝ) + 1))) :=
            mul_le_mul ih hfactor hnn (Real.exp_pos _).le
        _ = Real.exp (-α * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / ((k : ℝ) + 1)) := by
            rw [← Real.exp_add, Finset.sum_range_succ, mul_add]
  have hexp_lim : Tendsto (fun N : ℕ ↦
      Real.exp (-α * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr h0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
    (fun N ↦ multichoose_one_sub_nonneg h0 h1 N) hle

/-- Absolute summability of the negative-order binomial kernel $\mathrm{multichoose}(-\alpha, k)$
for $0 < \alpha \le 1$. -/
theorem summable_abs_multichoose_neg {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    Summable fun k : ℕ ↦ |Ring.multichoose (-α) k| := by
  refine summable_of_sum_range_le (c := 2) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
  cases N with
  | zero => simp
  | succ N =>
    have hneg_eq : ∑ k ∈ Finset.range N, |Ring.multichoose (-α) (k + 1)| =
        ∑ k ∈ Finset.range N, -Ring.multichoose (-α) (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦
        abs_of_nonpos (multichoose_neg_nonpos_of_pos h0 h1 (k + 1) (Nat.succ_pos k))
    have hpart : ∑ k ∈ Finset.range N, Ring.multichoose (-α) (k + 1) =
        Ring.multichoose (1 - α) N - 1 := by
      have hs := sum_multichoose_neg_eq α N
      rw [Finset.sum_range_succ', Ring.multichoose_zero_right] at hs; linarith
    rw [Finset.sum_range_succ', show |Ring.multichoose (-α) 0| = 1 by simp, hneg_eq,
      Finset.sum_neg_distrib, hpart]
    linarith [multichoose_one_sub_nonneg h0 h1 N]

/-- Absolute summability of `DiscreteFractional.volterraCharCoeff α a` for $0 < \alpha \le 1$. -/
theorem summable_abs_volterraCharCoeff {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a : ℝ) :
    Summable fun k : ℕ ↦ |volterraCharCoeff α a k| := by
  have hfin : Summable fun k : ℕ ↦ |(if k = 1 then a - 1 else 0 : ℝ)| :=
    summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by simp at hk; simp [hk]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    ((summable_abs_multichoose_neg h0 h1).add hfin)
  simpa [volterraCharCoeff_def] using abs_sub (Ring.multichoose (-α) k) (if k = 1 then a - 1 else 0)

private lemma one_sub_mem_slitPlane_of_norm_le_one_of_ne_one {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hne : z ≠ 1) : (1 - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hre : z.re < 1 := by
    by_contra hge; push Not at hge
    exact hne (Complex.ext (by simp only [Complex.one_re]; nlinarith [sq_nonneg z.im])
      (by simp only [Complex.one_im]; nlinarith))
  simp [sub_pos.mpr hre]

private lemma continuousOn_one_sub_cpow_closedBall {α : ℝ} (h0 : 0 < α) :
    ContinuousOn (fun z : ℂ ↦ (1 - z) ^ (α : ℂ)) (Metric.closedBall 0 1) := by
  intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hne : z = 1
  · subst hne
    rw [ContinuousWithinAt, sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr h0.ne'),
      tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun w : ℂ ↦ ‖(1 - w) ^ (α : ℂ)‖) = fun w : ℂ ↦ ‖1 - w‖ ^ α :=
      funext fun w ↦ Complex.norm_cpow_real (1 - w) α
    have hc : Continuous (fun w : ℂ ↦ ‖1 - w‖) := (continuous_const.sub continuous_id).norm
    have hbase : Tendsto (fun w : ℂ ↦ ‖1 - w‖) (𝓝[(Metric.closedBall (0 : ℂ) 1)] 1) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (1 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Metric.closedBall (0 : ℂ) 1))
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝 0) (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuousAt_rpow_const 0 α (Or.inr h0.le)).tendsto
    rw [Real.zero_rpow h0.ne'] at hrpow; rw [hnorm]; exact hrpow.comp hbase
  · have hslit := one_sub_mem_slitPlane_of_norm_le_one_of_ne_one hz hne
    exact ((Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt.differentiableAt.comp z
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)).continuousAt.continuousWithinAt

/-- Power-series identity on the entire closed unit disk: for $0 < \alpha \le 1$ and every
$z \in \mathbb{C}$ with $\|z\| \le 1$,
$\sum_{k=0}^\infty \mathrm{multichoose}(-\alpha, k)\,z^k = (1 - z)^\alpha$. -/
theorem hasSum_multichoose_neg_mul_zpow {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ ((Ring.multichoose (-α) k : ℝ) : ℂ) * z ^ k) ((1 - z) ^ (α : ℂ)) := by
  have hs : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      Summable fun k : ℕ ↦ ((Ring.multichoose (-α) k : ℝ) : ℂ) * w ^ k := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    refine Summable.of_norm_bounded (summable_abs_multichoose_neg h0 h1) fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  let S : ℂ → ℂ := fun w ↦ ∑' k : ℕ, ((Ring.multichoose (-α) k : ℝ) : ℂ) * w ^ k
  have hS_cont : ContinuousOn S (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
      (summable_abs_multichoose_neg h0 h1) fun k w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  have hS_lt : ∀ w : ℂ, ‖w‖ < 1 → S w = (1 - w) ^ (α : ℂ) := fun w hw ↦ by
    have hbin := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := (-α : ℂ)) hw
    rw [Complex.cpow_neg, one_div, inv_inv] at hbin
    have hcoef : (fun k : ℕ ↦ Ring.multichoose (-↑α) k * w ^ k) =
        fun k : ℕ ↦ ((Ring.multichoose (-α) k : ℝ) : ℂ) * w ^ k := by
      ext k; have hm := Ring.map_multichoose (algebraMap ℝ ℂ) (-α) k
      simp only [Complex.coe_algebraMap, Complex.ofReal_neg] at hm; rw [hm]
    rw [hcoef] at hbin; dsimp [S]; exact hbin.tsum_eq
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_bd : ∀ n : ℕ, 0 ≤ rseq n ∧ rseq n < 1 := fun n ↦ by
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact ⟨by dsimp [rseq]; linarith, by dsimp [rseq]; linarith⟩
  let seq : ℕ → ℂ := fun n ↦ (rseq n : ℂ) * z
  have hseq_lt : ∀ n : ℕ, ‖seq n‖ < 1 := fun n ↦ by
    obtain ⟨h0n, h1n⟩ := hr_bd n
    rw [show ‖seq n‖ = rseq n * ‖z‖ by simp [seq, Complex.norm_real, Real.norm_of_nonneg h0n]]
    exact lt_of_le_of_lt (mul_le_of_le_one_right h0n hz) h1n
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hseq_lt n).le
  have hseq_lim : Tendsto seq atTop (𝓝 z) := by
    have hr : Tendsto rseq atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rseq] using tendsto_const_nhds.sub hinv
    have hcr : Tendsto (fun n : ℕ ↦ (rseq n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).trans (by simp)
    simpa [seq] using hcr.mul tendsto_const_nhds
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [dist_zero_right] using hz
  have hseq_nhds : Tendsto seq atTop (𝓝[(Metric.closedBall (0 : ℂ) 1)] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
      (Filter.Eventually.of_forall hseq_mem)
  have hlimL : Tendsto (fun n : ℕ ↦ (1 - seq n) ^ (α : ℂ)) atTop (𝓝 (S z)) :=
    ((hS_cont z hz_mem).tendsto.comp hseq_nhds).congr fun n ↦ hS_lt (seq n) (hseq_lt n)
  have hlimR : Tendsto (fun n : ℕ ↦ (1 - seq n) ^ (α : ℂ)) atTop (𝓝 ((1 - z) ^ (α : ℂ))) :=
    (continuousOn_one_sub_cpow_closedBall h0 z hz_mem).tendsto.comp hseq_nhds
  rw [← tendsto_nhds_unique hlimL hlimR]; exact (hs z hz_mem).hasSum

/-- Power-series identity on $\|z\| \le 1$ for `DiscreteFractional.volterraCharCoeff`:
$\sum_{k=0}^\infty c_k z^k = (1 - z)^\alpha - (a - 1) z$. -/
theorem hasSum_volterraCharCoeff_mul_zpow {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ ((volterraCharCoeff α a k : ℝ) : ℂ) * z ^ k)
      ((1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z) := by
  have hbin := hasSum_multichoose_neg_mul_zpow h0 h1 hz
  have hlin : HasSum (fun k : ℕ ↦ ((if k = 1 then a - 1 else 0 : ℝ) : ℂ) * z ^ k)
      (((a - 1 : ℝ) : ℂ) * z) := by
    have hsingle : (fun k : ℕ ↦ ((if k = 1 then a - 1 else 0 : ℝ) : ℂ) * z ^ k) =
        fun k : ℕ ↦ if k = 1 then ((a - 1 : ℝ) : ℂ) * z else 0 := by
      ext k; split_ifs with hk <;> simp [hk]
    rw [hsingle]; exact hasSum_ite_eq 1 (((a - 1 : ℝ) : ℂ) * z)
  refine (hbin.sub hlin).congr_fun fun k ↦ ?_
  simp only [volterraCharCoeff_def, Complex.ofReal_sub, sub_mul]

private lemma arg_pos_and_lt_pi_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    0 < u.arg ∧ u.arg < Real.pi := by
  have hne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hsin : 0 < Real.sin u.arg := by rw [Complex.sin_arg]; exact div_pos hu (norm_pos_iff.mpr hne)
  have hpos : 0 < u.arg := by
    by_contra hle; push Not at hle
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
      (by linarith [Complex.neg_pi_lt_arg u])
    rw [Real.sin_neg] at hnn; linarith
  have hlt : u.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi u) fun heq ↦ by
    rw [heq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
  exact ⟨hpos, hlt⟩

/-- Zero-freeness of the characteristic symbol $(1 - z)^\alpha - (a - 1) z$ on the closed unit
disk $\{z \in \mathbb{C} \mid \|z\| \le 1\}$ whenever $0 < \alpha \le 1$ and
$1 - 2^\alpha < a < 1$. -/
theorem one_sub_cpow_sub_ne_zero_of_norm_le_one {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z ≠ 0 := by
  intro hzero; have heq : (1 - z) ^ (α : ℂ) = ((a - 1 : ℝ) : ℂ) * z := sub_eq_zero.mp hzero
  by_cases hz0 : z = 0; · subst hz0; simp at heq
  by_cases hz1 : z = 1
  · subst hz1; rw [sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr h0.ne'), mul_one] at heq
    have hreal : (a - 1 : ℝ) = 0 := Complex.ofReal_injective heq.symm; linarith
  by_cases him : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = (x : ℂ) := ⟨z.re, Complex.ext rfl (by simp [him])⟩
    have hxabs : |x| ≤ 1 := by simpa [Complex.norm_real] using hz
    have hx1 : x < 1 := lt_of_le_of_ne (abs_le.mp hxabs).2 fun h ↦ hz1 (by simp [h])
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hcp : (1 - (x : ℂ)) ^ (α : ℂ) = (((1 - x) ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow h1x.le]
    rw [hcp, ← Complex.ofReal_mul] at heq
    have hreal : (1 - x) ^ α = (a - 1) * x := Complex.ofReal_injective heq
    rcases lt_or_gt_of_ne (fun h : x = 0 ↦ hz0 (by simp [h])) with hxneg | hxpos
    · set r : ℝ := -x; have hr0 : 0 < r := neg_pos.mpr hxneg
      have hr1 : r ≤ 1 := by linarith [(abs_le.mp hxabs).1]
      rw [show 1 - x = 1 + r by simp [r, sub_eq_add_neg],
        show (a - 1) * x = (1 - a) * r by simp [r]; ring] at hreal
      have hu0 : 0 < (1 + r) / 2 := by positivity
      have hpow_le : (1 + r) / 2 ≤ ((1 + r) / 2) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) h1
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
      have hmul2 : (2 : ℝ) ^ α * r ≤ (1 + r) ^ α := by
        rw [show 1 + r = 2 * ((1 + r) / 2) by ring, Real.mul_rpow zero_le_two hu0.le]
        calc (2 : ℝ) ^ α * r ≤ (2 : ℝ) ^ α * ((1 + r) / 2) := by gcongr; linarith
          _ ≤ (2 : ℝ) ^ α * ((1 + r) / 2) ^ α := by gcongr
      have hlt2 : (1 - a) * r < (2 : ℝ) ^ α * r := by gcongr; linarith
      linarith
    · have hposL : 0 < (1 - x) ^ α := Real.rpow_pos_of_pos h1x α
      have hnegR : (a - 1) * x < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hhi) hxpos
      linarith
  · have hpos_case : ∀ u : ℂ, ‖u‖ ≤ 1 → 0 < u.im →
        (1 - u) ^ (α : ℂ) = ((a - 1 : ℝ) : ℂ) * u → False := by
      intro u hu huim hueq; set w : ℂ := 1 - u
      have hu_re_sq : u.re * u.re + u.im * u.im ≤ 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
      have hw_re_pos : 0 < w.re := by
        have : u.re < 1 := by by_contra hge; push Not at hge; nlinarith [sq_pos_iff.mpr huim.ne']
        simp [w, sub_pos.mpr this]
      have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re_pos
      have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at huim
      have hcw_im : 0 < (starRingEnd ℂ w).im := by simp [w, huim]
      obtain ⟨hθ0, _⟩ := arg_pos_and_lt_pi_of_im_pos huim
      obtain ⟨hθ₁0, _⟩ := arg_pos_and_lt_pi_of_im_pos hcw_im
      have hw_arg : w.arg = -(starRingEnd ℂ w).arg := by
        have hc := Complex.arg_conj w
        have hne_pi : w.arg ≠ Real.pi := fun h ↦ by
          have hcos := Complex.cos_arg hw_ne; rw [h, Real.cos_pi] at hcos
          have hpos : 0 < w.re / ‖w‖ := div_pos hw_re_pos (norm_pos_iff.mpr hw_ne); linarith
        simp only [hne_pi, ↓reduceIte] at hc; linarith
      have hucw_prod : u * starRingEnd ℂ w = ((‖u‖ * ‖w‖ : ℝ) : ℂ) *
          Complex.exp (((u.arg + (starRingEnd ℂ w).arg : ℝ) : ℂ) * Complex.I) := by
        have hu_p := (Complex.norm_mul_exp_arg_mul_I u).symm
        have hcw_p : starRingEnd ℂ w = ((‖w‖ : ℝ) : ℂ) *
            Complex.exp (((starRingEnd ℂ w).arg : ℂ) * Complex.I) := by
          simpa [Complex.norm_conj] using (Complex.norm_mul_exp_arg_mul_I (starRingEnd ℂ w)).symm
        conv_lhs => rw [hu_p, hcw_p]
        push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add]; ring_nf
      have hucw_im : (u * starRingEnd ℂ w).im =
          ‖u‖ * ‖w‖ * Real.sin (u.arg + (starRingEnd ℂ w).arg) := by
        rw [hucw_prod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
      have hucw_im_eq : (u * starRingEnd ℂ w).im = u.im := by
        have h1 : u * starRingEnd ℂ w = u - ((Complex.normSq u : ℝ) : ℂ) := by
          rw [show starRingEnd ℂ w = 1 - starRingEnd ℂ u by simp [w], mul_sub, mul_one,
            Complex.mul_conj]
        rw [h1]; simp
      have hsin_sum_pos : 0 < Real.sin (u.arg + (starRingEnd ℂ w).arg) := by
        have hp : 0 < ‖u‖ * ‖w‖ * Real.sin (u.arg + (starRingEnd ℂ w).arg) := by
          rw [← hucw_im, hucw_im_eq]; exact huim
        exact pos_of_mul_pos_right hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hθ₁_half : (starRingEnd ℂ w).arg < Real.pi / 2 :=
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa using hw_re_pos))
      have hsum_lt_pi : u.arg + (starRingEnd ℂ w).arg < Real.pi := by
        by_contra hge; push Not at hge
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge)
          (by linarith [arg_pos_and_lt_pi_of_im_pos huim |>.2])
        have hsin_neg : Real.sin (u.arg + (starRingEnd ℂ w).arg) =
            -Real.sin (u.arg + (starRingEnd ℂ w).arg - Real.pi) := by simp
        linarith
      have hsin_α_pos : 0 < Real.sin (u.arg + α * (starRingEnd ℂ w).arg) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by linarith [mul_le_of_le_one_left hθ₁0.le h1])
      have hw_cpow : w ^ (α : ℂ) = ((‖w‖ ^ α : ℝ) : ℂ) *
          Complex.exp (((-(α * (starRingEnd ℂ w).arg) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero hw_ne]
        have hlog : Complex.log w = ↑(Real.log ‖w‖) + ↑w.arg * Complex.I :=
          Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])
        rw [hlog, add_mul, Complex.exp_add, hw_arg,
          show Complex.exp (↑(Real.log ‖w‖) * (α : ℂ)) = ((‖w‖ ^ α : ℝ) : ℂ) by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,
              Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne)]]
        congr 2; push_cast; ring
      have hcu : starRingEnd ℂ u =
          ((‖u‖ : ℝ) : ℂ) * Complex.exp (((-u.arg : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I u).symm]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp
      have hLHS_im : (w ^ (α : ℂ) * starRingEnd ℂ u).im =
          -(‖w‖ ^ α * ‖u‖ * Real.sin (u.arg + α * (starRingEnd ℂ w).arg)) := by
        have hmul : w ^ (α : ℂ) * starRingEnd ℂ u = ((‖w‖ ^ α * ‖u‖ : ℝ) : ℂ) *
            Complex.exp (((-(u.arg + α * (starRingEnd ℂ w).arg) : ℝ) : ℂ) * Complex.I) := by
          rw [hw_cpow, hcu]; push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add]; ring_nf
        rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
      have hRHS_im : ((((a - 1 : ℝ) : ℂ) * u) * starRingEnd ℂ u).im = 0 := by
        rw [mul_assoc, Complex.mul_conj]; push_cast; simp
      have hcon := congrArg (fun q : ℂ ↦ (q * starRingEnd ℂ u).im) hueq
      rw [hLHS_im, hRHS_im] at hcon
      have hpos_prod : 0 < ‖w‖ ^ α * ‖u‖ * Real.sin (u.arg + α * (starRingEnd ℂ w).arg) :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_ne) α)
          (norm_pos_iff.mpr hu_ne)) hsin_α_pos
      linarith
    rcases lt_or_gt_of_ne him with him_neg | him_pos
    · have hz_slit := one_sub_mem_slitPlane_of_norm_le_one_of_ne_one hz hz1
      have hcp := congrArg (starRingEnd ℂ)
        (Complex.cpow_conj (1 - z) (α : ℂ) (Complex.mem_slitPlane_iff_arg.mp hz_slit).1)
      rw [starRingEnd_self_apply, Complex.conj_ofReal] at hcp
      have heq_conj := congrArg (starRingEnd ℂ) heq
      rw [hcp, map_sub, map_one, map_mul, Complex.conj_ofReal] at heq_conj
      exact hpos_case (starRingEnd ℂ z) (by simpa [Complex.norm_conj] using hz)
        (by simpa using neg_pos.mpr him_neg) heq_conj
    · exact hpos_case z hz him_pos heq

end CharacteristicKernel

/-! ### Causal $\ell^1(\mathbb{N})$ Resolvent via the Wiener Algebra -/

section Resolvent

private lemma norm_fourierCoeff_sub_le (f g : UnitAddCircle → ℂ) (hf : Continuous f)
    (hg : Continuous g) (n : ℤ) {ε : ℝ} (hε : ∀ x : UnitAddCircle, ‖f x - g x‖ ≤ ε) :
    ‖AddCircle.fourierCoeff f n - AddCircle.fourierCoeff g n‖ ≤ ε := by
  have h1 : MeasureTheory.Integrable f AddCircle.haarAddCircle :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : MeasureTheory.Integrable g AddCircle.haarAddCircle :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : AddCircle.fourierCoeff f n - AddCircle.fourierCoeff g n =
      AddCircle.fourierCoeff (fun x ↦ f x - g x) n := by
    rw [show (fun x : UnitAddCircle ↦ f x - g x) = f + -g from funext fun x ↦ sub_eq_add_neg _ _,
      congrFun (AddCircle.fourierCoeff_add h1 h2.neg) n, Pi.add_apply,
      show AddCircle.fourierCoeff (-g) n = -AddCircle.fourierCoeff g n by
        simpa using AddCircle.fourierCoeff_const_smul g (-1 : ℂ) n, sub_eq_add_neg]
  rw [hsub, AddCircle.fourierCoeff]
  have hbound : ∀ᵐ x ∂(AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle),
      ‖AddCircle.fourier (-n) x • (f x - g x)‖ ≤ ε := Filter.Eventually.of_forall fun x ↦ by
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact hε x
  exact (MeasureTheory.norm_integral_le_of_norm_le_const hbound).trans_eq (by simp)

private lemma hasSum_int_of_nat_of_neg_zero {f : ℤ → ℂ} {L : ℂ}
    (hpos : HasSum (fun m : ℕ ↦ f (m : ℤ)) L) (hneg : ∀ m : ℕ, f (-(m + 1 : ℤ)) = 0) :
    HasSum f L := by
  let e : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun n ↦ match n with | Int.ofNat m => Sum.inl m | Int.negSucc m => Sum.inr m
      invFun := fun s ↦ match s with | Sum.inl m => Int.ofNat m | Sum.inr m => Int.negSucc m
      left_inv := fun n ↦ by cases n <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  rw [← e.symm.hasSum_iff]
  have hzero : HasSum (fun m : ℕ ↦ f (e.symm (Sum.inr m))) 0 := by
    rw [show (fun m : ℕ ↦ f (e.symm (Sum.inr m))) = fun _ ↦ 0 from funext hneg]; exact hasSum_zero
  have hsum := HasSum.sum (f := fun s : ℕ ⊕ ℕ ↦ f (e.symm s)) hpos hzero; rwa [add_zero] at hsum

theorem exists_causal_resolvent {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) :
    ∃ r : ℕ → ℝ, Summable (fun k ↦ |r k|) ∧
      ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), volterraCharCoeff α a m * r (n - m) =
        if n = 0 then 1 else 0 := by
  let cSeq : ℤ → ℂ := fun n ↦
    match n with | Int.ofNat m => (volterraCharCoeff α a m : ℂ) | Int.negSucc _ => 0
  have hcMem : Memℓp cSeq 1 := by
    refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
    have hnat : Summable fun m : ℕ ↦ ‖cSeq (m : ℤ)‖ := by
      simpa [cSeq, Complex.norm_real, Real.norm_eq_abs] using summable_abs_volterraCharCoeff h0 h1 a
    have hneg : Summable fun m : ℕ ↦ ‖cSeq (-↑m)‖ := by
      rw [← summable_nat_add_iff 1, show (fun m : ℕ ↦ ‖cSeq (-↑(m + 1))‖) = fun _ ↦ 0 from
        funext fun m ↦ by change ‖cSeq (Int.negSucc m)‖ = 0; simp [cSeq]]
      exact summable_zero
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩
  let C : DiscreteConvolution.AddLpOneAlgebra ℤ :=
    DiscreteConvolution.AddLpOneAlgebra.toConv ⟨cSeq, hcMem⟩
  let g : ℂ → ℂ := fun z ↦ (1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z
  have hC_synth : ∀ x : UnitAddCircle,
      AddCircle.fourierSynthesis 1 C x = g (AddCircle.toCircle x : ℂ) := by
    intro x; rw [AddCircle.fourierSynthesis_apply]
    have hhas := hasSum_volterraCharCoeff_mul_zpow h0 h1 a
      (z := (AddCircle.toCircle x : ℂ)) (Circle.norm_coe _).le
    have hpos : HasSum (fun m : ℕ ↦ C.ofConv (m : ℤ) * AddCircle.fourier (T := 1) (m : ℤ) x)
        (g (AddCircle.toCircle x : ℂ)) := hhas.congr_fun fun m ↦ by
      rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast, Circle.coe_pow]; rfl
    exact (hasSum_int_of_nat_of_neg_zero hpos fun m ↦ by
      rw [show (-(m + 1 : ℤ)) = Int.negSucc m by omega, show C.ofConv (Int.negSucc m) = 0 from rfl,
        zero_mul]).tsum_eq
  obtain ⟨u, hu⟩ := (AddCircle.isUnit_iff_forall_fourierSynthesis_ne_zero 1 (a := C)).mpr fun x ↦ by
    rw [hC_synth x]
    exact one_sub_cpow_sub_ne_zero_of_norm_le_one h0 h1 hlo hhi (Circle.norm_coe _).le
  let R : DiscreteConvolution.AddLpOneAlgebra ℤ := ↑u⁻¹
  have hCR : C * R = 1 := by
    have hu1 : (u : DiscreteConvolution.AddLpOneAlgebra ℤ) * ↑u⁻¹ = 1 := Units.mul_inv u
    rwa [hu] at hu1
  have hR_real : ∀ n : ℤ, (R.ofConv n).im = 0 := by
    have hconj_mem : Memℓp (fun n : ℤ ↦ starRingEnd ℂ (R.ofConv n)) 1 := by
      refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one, Complex.norm_conj]
      simpa using R.summable_norm_ofConv
    let Rc : DiscreteConvolution.AddLpOneAlgebra ℤ :=
      DiscreteConvolution.AddLpOneAlgebra.toConv ⟨_, hconj_mem⟩
    have hCRc : C * Rc = 1 := by
      ext n
      have hCn : ∀ k : ℤ, starRingEnd ℂ (C.ofConv k) = C.ofConv k := fun k ↦ by
        cases k <;> simp [C, cSeq]
      have h1r : starRingEnd ℂ ((1 : DiscreteConvolution.AddLpOneAlgebra ℤ).ofConv n) =
          (1 : DiscreteConvolution.AddLpOneAlgebra ℤ).ofConv n := by
        by_cases hn : n = 0 <;> simp [hn]
      rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply]
      have hsum : (∑' k : ℤ, C.ofConv k * Rc.ofConv (n - k)) =
          starRingEnd ℂ (∑' k : ℤ, C.ofConv k * R.ofConv (n - k)) := by
        rw [Complex.conj_tsum]; refine tsum_congr fun k ↦ ?_; rw [map_mul, hCn k]; rfl
      rw [hsum, ← DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply, hCR, h1r]
    have hReq : R = Rc := by
      calc R = R * 1 := (mul_one R).symm
        _ = R * (C * Rc) := by rw [hCRc]
        _ = (C * R) * Rc := by rw [← mul_assoc, mul_comm R C]
        _ = Rc := by rw [hCR, one_mul]
    intro n
    have him : (R.ofConv n).im = -(R.ofConv n).im := by
      simpa [Rc] using congrArg Complex.im
        (congrArg (fun a : DiscreteConvolution.AddLpOneAlgebra ℤ ↦ a.ofConv n) hReq)
    linarith
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) :=
    (continuousOn_one_sub_cpow_closedBall h0).sub (continuous_const.mul continuous_id).continuousOn
  have hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0 := fun z hz ↦
    one_sub_cpow_sub_ne_zero_of_norm_le_one h0 h1 hlo hhi (by simpa [dist_zero_right] using hz)
  let h : ℂ → ℂ := fun z ↦ (g z)⁻¹
  have hh_cont : ContinuousOn h (Metric.closedBall (0 : ℂ) 1) := hg_cont.inv₀ hg_ne
  have hh_ucont : UniformContinuousOn h (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_closedBall (0 : ℂ) 1 |>.uniformContinuousOn_of_continuous hh_cont
  have hR_synth : ∀ x : UnitAddCircle,
      AddCircle.fourierSynthesis 1 R x = h (AddCircle.toCircle x : ℂ) := by
    intro x
    have hmul : AddCircle.fourierSynthesis 1 C x * AddCircle.fourierSynthesis 1 R x = 1 := by
      rw [← mul_apply, ← AddCircle.fourierSynthesis_mul, hCR,
        AddCircle.fourierSynthesis_one, one_apply]
    rw [hC_synth x] at hmul; exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hR_causal : ∀ n : ℤ, n < 0 → R.ofConv n = 0 := by
    intro n hn; rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨δ, _, hδ⟩ := Metric.uniformContinuousOn_iff.mp hh_ucont (ε / 2) (half_pos hε)
    obtain ⟨ρ, hρ0, hρ1, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - ρ < δ :=
      ⟨max (1 / 2) (1 - δ / 2), by positivity, max_lt (by norm_num) (by linarith),
        by linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]⟩
    let ρ' : ℝ := (1 + ρ) / 2; have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
    have hh_diff : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) ρ') := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hre_pos : 0 < (1 - z).re := by
        have := Complex.re_le_norm z; simp only [Complex.sub_re, Complex.one_re]; linarith
      have hcp := (Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))).hasDerivAt.differentiableAt.comp z
        ((differentiableAt_const _).sub differentiableAt_id)
      have hz1 : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.closedBall_subset_closedBall hρ'1.le
        (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz))
      exact ((hcp.sub ((differentiableAt_const _).mul differentiableAt_id)).inv
        (hg_ne z hz1)).differentiableWithinAt
    let Rnn : NNReal := ⟨ρ', by dsimp [ρ']; linarith⟩
    let r' : NNReal := ⟨(ρ + ρ') / 2, by dsimp [ρ']; linarith⟩
    have hr'R : (r' : ENNReal) < (Rnn : ENNReal) := ENNReal.coe_lt_coe.mpr
      (NNReal.coe_lt_coe.mpr (by change (ρ + ρ') / 2 < ρ'; dsimp [ρ']; linarith))
    have hRnn0 : (0 : NNReal) < Rnn := NNReal.coe_lt_coe.mpr
      (by change (0 : ℝ) < ρ'; dsimp [ρ']; linarith)
    have hunif := (hh_diff.hasFPowerSeriesOnBall hRnn0).tendstoUniformlyOn hr'R
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
    let p := cauchyPowerSeries h 0 Rnn
    let fρ : UnitAddCircle → ℂ := fun x ↦ h ((ρ : ℂ) * (AddCircle.toCircle x : ℂ))
    let fterm : ℕ → UnitAddCircle → ℂ :=
      fun k x ↦ (p.coeff k * (ρ : ℂ) ^ k) * AddCircle.fourier (T := 1) (k : ℤ) x
    let P : UnitAddCircle → ℂ := fun x ↦ ∑ k ∈ Finset.range N, fterm k x
    have hfρ_mem : ∀ x : UnitAddCircle,
        (ρ : ℂ) * (AddCircle.toCircle x : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun x ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]; exact hρ1.le
    have hfρ_cont : Continuous fρ := hh_cont.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) hfρ_mem
    have hP_cont : Continuous P := by
      have hM : ∀ M : ℕ, Continuous fun x : UnitAddCircle ↦ ∑ k ∈ Finset.range M, fterm k x := by
        intro M; induction M with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
        | succ M ih =>
          simp_rw [Finset.sum_range_succ]
          exact Continuous.add ih (continuous_const.mul (AddCircle.fourier (T :=
              1) (M : ℤ)).continuous)
      exact hM N
    have hfρ_P : ∀ x : UnitAddCircle, ‖fρ x - P x‖ ≤ ε / 2 := fun x ↦ by
      set w : ℂ := (ρ : ℂ) * (AddCircle.toCircle x : ℂ)
      have hw_ball : w ∈ Metric.ball (0 : ℂ) (r' : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]
        change ρ < (ρ + ρ') / 2; dsimp [ρ']; linarith
      have hsum_eq : p.partialSum N w = P x := by
        simp only [FormalMultilinearSeries.partialSum, P, fterm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmap : p k (fun _ : Fin k ↦ w) = (w ^ k) • p.coeff k := by
          have hm := (p k).map_smul_univ (fun _ : Fin k ↦ w) (fun _ : Fin k ↦ (1 : ℂ))
          simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin] at hm
          exact hm
        rw [hmap, smul_eq_mul, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast,
          Circle.coe_pow]
        dsimp [w]; rw [mul_pow]; ring
      have hdist := (hN N le_rfl w hw_ball).le
      rw [zero_add] at hdist; rw [← hsum_eq, ← dist_eq_norm]; exact hdist
    have hP_coeff : AddCircle.fourierCoeff P n = 0 := by
      have hint : ∀ k ∈ Finset.range N,
          MeasureTheory.Integrable (fterm k) AddCircle.haarAddCircle := fun k _ ↦
        (continuous_const.mul (AddCircle.fourier (T :=
            1) (k : ℤ)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hP_eq : P = ∑ k ∈ Finset.range N, fterm k := by ext x; simp [P]
      rw [hP_eq, congrFun (AddCircle.fourierCoeff_sum
          (Finset.range N) fterm hint) n, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hsm := AddCircle.fourierCoeff_const_smul
        (fun x : UnitAddCircle ↦ AddCircle.fourier (T := 1) (k : ℤ) x)
        (p.coeff k * (ρ : ℂ) ^ k) n
      rw [smul_eq_mul] at hsm
      rw [show fterm k = (p.coeff k * (ρ : ℂ) ^ k) • fun x : UnitAddCircle ↦
          AddCircle.fourier (T := 1) (k : ℤ) x from rfl, hsm,
        congrFun (AddCircle.fourierCoeff_fourier (T := 1) (k : ℤ)) n]
      have hne : (k : ℤ) ≠ n := by omega
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    have hfρ_coeff : ‖AddCircle.fourierCoeff fρ n‖ ≤ ε / 2 := by
      have hb := norm_fourierCoeff_sub_le fρ P hfρ_cont hP_cont n hfρ_P
      rwa [hP_coeff, sub_zero] at hb
    have hS_fρ : ∀ x : UnitAddCircle, ‖AddCircle.fourierSynthesis 1 R x - fρ x‖ ≤ ε / 2 := by
      intro x; rw [hR_synth x, ← dist_eq_norm]
      have hdist :
          dist ((AddCircle.toCircle x : ℂ)) ((ρ : ℂ) * (AddCircle.toCircle x : ℂ)) < δ := by
        rw [dist_eq_norm, show (AddCircle.toCircle x : ℂ) - (ρ : ℂ) * (AddCircle.toCircle x : ℂ) =
            ((1 - ρ : ℝ) : ℂ) * (AddCircle.toCircle x : ℂ) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hρ1).le, Circle.norm_coe,
          mul_one]
        exact hρδ
      exact (hδ _ (by simp) _ (hfρ_mem x) hdist).le
    have hb2 := norm_fourierCoeff_sub_le (AddCircle.fourierSynthesis 1 R) fρ
      (AddCircle.fourierSynthesis 1 R).continuous hfρ_cont n hS_fρ
    rw [AddCircle.fourierCoeff_fourierSynthesis R n] at hb2
    calc ‖R.ofConv n‖
        = ‖(R.ofConv n - AddCircle.fourierCoeff fρ n) + AddCircle.fourierCoeff fρ n‖ := by
          ring_nf
      _ ≤ ‖R.ofConv n - AddCircle.fourierCoeff fρ n‖ + ‖AddCircle.fourierCoeff fρ n‖ :=
          norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hb2 hfρ_coeff
      _ = ε := add_halves ε
  refine ⟨fun k ↦ (R.ofConv (k : ℤ)).re, ?_, fun n ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (R.summable_norm_ofConv.comp_injective Int.ofNat_injective)
    have hre : R.ofConv (k : ℤ) = (((R.ofConv (k : ℤ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hR_real (k : ℤ)])
    change |(R.ofConv (k : ℤ)).re| ≤ ‖R.ofConv (Int.ofNat k)‖
    conv_rhs => rw [show Int.ofNat k = (k : ℤ) from rfl, hre]
    simp [Complex.norm_real, Real.norm_eq_abs]
  · have hconv := congrArg Complex.re
      (congrArg (fun a : DiscreteConvolution.AddLpOneAlgebra ℤ ↦ a.ofConv (n : ℤ)) hCR)
    rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply] at hconv
    have hsupp : ∀ k : ℤ, k ∉ (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ) →
        C.ofConv k * R.ofConv ((n : ℤ) - k) = 0 := by
      intro k hk; simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk
      cases k with
      | ofNat m =>
        have hmn : n < m := by
          by_contra hle; push Not at hle; exact hk m (Nat.lt_succ_of_le hle) rfl
        change C.ofConv (m : ℤ) * R.ofConv ((n : ℤ) - (m : ℤ)) = 0
        rw [hR_causal ((n : ℤ) - (m : ℤ)) (by omega), mul_zero]
      | negSucc m => have hC0 : C.ofConv (Int.negSucc m) = 0 := rfl; rw [hC0, zero_mul]
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun x _ y _ h ↦ Nat.cast_injective h)] at hconv
    have hre_sum :
        (∑ m ∈ Finset.range (n + 1), C.ofConv (m : ℤ) * R.ofConv ((n : ℤ) - (m : ℤ))).re =
          ∑ m ∈ Finset.range (n + 1),
            volterraCharCoeff α a m * (R.ofConv ((n - m : ℕ) : ℤ)).re := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hRm : R.ofConv ((n - m : ℕ) : ℤ) = (((R.ofConv ((n - m : ℕ) : ℤ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simp [hR_real _])
      rw [show (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) by omega,
        show C.ofConv (m : ℤ) = (volterraCharCoeff α a m : ℂ) from rfl, hRm, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_re]
    rw [hre_sum] at hconv; rw [hconv]; by_cases hn : n = 0 <;> simp [hn]

/-- Causal $\ell^1(\mathbb{N})$ resolvent coefficients $r_k$ of the characteristic symbol
$(1 - z)^\alpha - (a - 1) z$ for $0 < \alpha \le 1$ and $1 - 2^\alpha < a < 1$, returning $0$
outside the stability parameter domain. -/
noncomputable def volterraResolventCoeff (α a : ℝ) : ℕ → ℝ :=
  if h : 0 < α ∧ α ≤ 1 ∧ 1 - (2 : ℝ) ^ α < a ∧ a < 1 then
    Classical.choose (exists_causal_resolvent h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Absolute $\ell^1(\mathbb{N})$ summability of `DiscreteFractional.volterraResolventCoeff`. -/
theorem summable_norm_volterraResolventCoeff (α a : ℝ) :
    Summable fun k : ℕ ↦ |volterraResolventCoeff α a k| := by
  simp only [volterraResolventCoeff]; split_ifs with h
  · exact (Classical.choose_spec (exists_causal_resolvent h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · simp [summable_zero]

/-- Finite causal convolution inversion identity: for $0 < \alpha \le 1$ and
$1 - 2^\alpha < a < 1$, $\sum_{m=0}^n c_m r_{n - m} = \mathbf{1}_{n = 0}$. -/
theorem sum_volterraChar_mul_resolvent {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), volterraCharCoeff α a m * volterraResolventCoeff α a (n - m) =
      if n = 0 then 1 else 0 := by
  have h : 0 < α ∧ α ≤ 1 ∧ 1 - (2 : ℝ) ^ α < a ∧ a < 1 := ⟨h0, h1, hlo, hhi⟩
  have hval : volterraResolventCoeff α a = (exists_causal_resolvent h0 h1 hlo hhi).choose := by
    ext k; simp only [volterraResolventCoeff]; split_ifs with hh; · rfl
    · exact absurd h hh
  rw [hval]; exact (Classical.choose_spec (exists_causal_resolvent h0 h1 hlo hhi)).2 n

/-- Initial resolvent coefficient: for $0 < \alpha \le 1$ and $1 - 2^\alpha < a < 1$,
`DiscreteFractional.volterraResolventCoeff α a 0 = 1`. -/
@[simp, grind =]
theorem volterraResolventCoeff_zero {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) : volterraResolventCoeff α a 0 = 1 := by
  simpa using sum_volterraChar_mul_resolvent h0 h1 hlo hhi 0

/-- Strict positivity of the $\ell^1(\mathbb{N})$ norm of the resolvent for $0 < \alpha \le 1$ and
$1 - 2^\alpha < a < 1$. -/
theorem tsum_norm_volterraResolventCoeff_pos {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) : 0 < ∑' k : ℕ, |volterraResolventCoeff α a k| := by
  have h1le : 1 ≤ ∑' k : ℕ, |volterraResolventCoeff α a k| := by
    simpa [volterraResolventCoeff_zero h0 h1 hlo hhi] using
      (summable_norm_volterraResolventCoeff α a).le_tsum 0 fun _ _ ↦ abs_nonneg _
  linarith

/-- The fundamental linear Volterra solution
$G(t) = \sum_{k=0}^t r_k\,\mathrm{multichoose}(1 - \alpha, t - k)$. -/
noncomputable def linearVolterraFund (α a : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), volterraResolventCoeff α a k * Ring.multichoose (1 - α) (t - k)

/-- Definitional unfolding of `DiscreteFractional.linearVolterraFund`. -/
theorem linearVolterraFund_def (α a : ℝ) (t : ℕ) : linearVolterraFund α a t =
    ∑ k ∈ Finset.range (t + 1), volterraResolventCoeff α a k * Ring.multichoose (1 - α) (t - k) :=
  rfl

/-- Initial value of the fundamental solution: `DiscreteFractional.linearVolterraFund α a 0 = 1`.
-/
@[simp, grind =]
theorem linearVolterraFund_zero {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) :
    linearVolterraFund α a 0 = 1 := by
  simp [linearVolterraFund_def, volterraResolventCoeff_zero h0 h1 hlo hhi]

/-- Uniform $\ell^1(\mathbb{N})$ bound on `DiscreteFractional.linearVolterraFund α a`:
$|G(t)| \le \sum_{k=0}^\infty |r_k|$. -/
theorem abs_linearVolterraFund_le {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a : ℝ) (t : ℕ) :
    |linearVolterraFund α a t| ≤ ∑' k : ℕ, |volterraResolventCoeff α a k| := by
  calc |linearVolterraFund α a t| ≤
        ∑ k ∈ Finset.range (t + 1),
          |volterraResolventCoeff α a k * Ring.multichoose (1 - α) (t - k)| := by
          rw [linearVolterraFund_def]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (t + 1), |volterraResolventCoeff α a k| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (multichoose_one_sub_nonneg h0 h1 (t - k))]
        exact mul_le_of_le_one_right (abs_nonneg _) (multichoose_one_sub_le_one h0 h1 (t - k))
    _ ≤ ∑' k : ℕ, |volterraResolventCoeff α a k| :=
        (summable_norm_volterraResolventCoeff α a).sum_le_tsum _ fun _ _ ↦ abs_nonneg _

private lemma abs_sum_mul_le_sum_abs_mul {ι : Type*} (s : Finset ι) (r g : ι → ℝ) {M : ℝ}
    (hM : ∀ j ∈ s, |g j| ≤ M) : |∑ j ∈ s, r j * g j| ≤ (∑ j ∈ s, |r j|) * M := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM j hj) (abs_nonneg _)

private lemma sum_Ico_abs_le_tsum_sub_range {r : ℕ → ℝ} (hr : Summable fun k ↦ |r k|)
    {K t : ℕ} (hKt : K ≤ t) :
    ∑ k ∈ Finset.Ico K t, |r k| ≤ (∑' k : ℕ, |r k|) - ∑ k ∈ Finset.range K, |r k| := by
  have hs := Finset.sum_range_add_sum_Ico (fun k ↦ |r k|) hKt
  linarith [hr.sum_le_tsum (Finset.range t) fun _ _ ↦ abs_nonneg _]

private lemma tendsto_conv_zero_of_summable_of_tendsto_zero {r u : ℕ → ℝ}
    (hr : Summable fun k ↦ |r k|) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range (t + 1), r k * u (t - k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢; obtain ⟨M, hM⟩ := hu 1 zero_lt_one
  let B : ℝ := 1 + ∑ m ∈ Finset.range M, |u m|
  have hBpos : 0 < B := by
    have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range M) ↦ abs_nonneg (u m); dsimp [B]; linarith
  have huB : ∀ m : ℕ, |u m| ≤ B := fun m ↦ by
    by_cases hm : m < M
    · have := Finset.single_le_sum (f := fun k ↦ |u k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hm); dsimp [B]; linarith
    · have h1 := hM m (Nat.le_of_not_lt hm); rw [Real.dist_eq, sub_zero] at h1
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range M) ↦ abs_nonneg (u k)
      dsimp [B]; linarith
  intro ε hε; let C : ℝ := ∑' k : ℕ, |r k|
  have hCnn : 0 ≤ C := tsum_nonneg fun _ ↦ abs_nonneg _
  have hsum_tend := hr.hasSum.tendsto_sum_nat; rw [Metric.tendsto_atTop] at hsum_tend
  obtain ⟨K, hK⟩ := hsum_tend (ε / (2 * B)) (div_pos hε (by positivity))
  have hCK : C - ∑ k ∈ Finset.range K, |r k| < ε / (2 * B) := by
    have hK' := hK K le_rfl; rw [Real.dist_eq, abs_sub_lt_iff] at hK'; exact hK'.2
  obtain ⟨N, hN⟩ := hu (ε / (2 * (C + 1))) (div_pos hε (by positivity))
  refine ⟨K + N, fun t ht ↦ ?_⟩; rw [Real.dist_eq, sub_zero]; have hKt : K ≤ t + 1 := by omega
  have habs : |∑ k ∈ Finset.range (t + 1), r k * u (t - k)| ≤
      |∑ k ∈ Finset.range K, r k * u (t - k)| + |∑ k ∈ Finset.Ico K (t + 1), r k * u (t - k)| := by
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ r k * u (t - k)) hKt]; exact abs_add_le _ _
  have hhead : |∑ k ∈ Finset.range K, r k * u (t - k)| < ε / 2 := by
    have hle1 := abs_sum_mul_le_sum_abs_mul (Finset.range K) r (fun k ↦ u (t - k))
      (M := ε / (2 * (C + 1))) fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        have hu_lt := hN (t - k) (by omega); rw [Real.dist_eq, sub_zero] at hu_lt; exact hu_lt.le
    have hle2 : (∑ k ∈ Finset.range K, |r k|) * (ε / (2 * (C + 1))) ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_right (hr.sum_le_tsum _ fun _ _ ↦ abs_nonneg _) (by positivity)
    have hlt3 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      have heq : C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) := by field_simp
      have hdiv : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [heq]; nlinarith
    linarith
  have htail : |∑ k ∈ Finset.Ico K (t + 1), r k * u (t - k)| < ε / 2 := by
    have hle1 := abs_sum_mul_le_sum_abs_mul (Finset.Ico K (t + 1)) r (fun k ↦ u (t - k))
      fun k _ ↦ huB (t - k)
    have hlt2 : (∑ k ∈ Finset.Ico K (t + 1), |r k|) * B < (ε / (2 * B)) * B :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt (sum_Ico_abs_le_tsum_sub_range hr hKt) hCK) hBpos
    have hEq : (ε / (2 * B)) * B = ε / 2 := by field_simp [hBpos.ne']
    linarith
  linarith

/-- Decay of the fundamental solution: for $0 < \alpha \le 1$,
`DiscreteFractional.linearVolterraFund α a t → 0` as $t \to \infty$. -/
theorem linearVolterraFund_tendsto_zero {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (a : ℝ) :
    Tendsto (linearVolterraFund α a) atTop (𝓝 0) :=
  tendsto_conv_zero_of_summable_of_tendsto_zero (summable_norm_volterraResolventCoeff α a)
    (tendsto_multichoose_one_sub_zero h0 h1)

end Resolvent

/-! ### Variation of Constants and Asymptotic Stability Theorems -/

section Stability

private lemma sum_range_triangle_swap_aux (n : ℕ) (h : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1), h j s =
      ∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc s n, h j s := by
  have h1 : (∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1), h j s) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.2 ≤ p.1),
        h p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]; congr 1; ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
  have h2 : (∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc s n, h j s) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.2 ≤ p.1),
        h p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product_right]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); rw [← Finset.sum_filter]; congr 1; ext j
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]; omega
  exact h1.trans h2.symm

private lemma sum_Icc_shift_aux (s n : ℕ) (h : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc s n, h (j - s) = ∑ k ∈ Finset.range (n + 1 - s), h k := by
  by_cases hsn : s ≤ n
  · refine Finset.sum_bij (fun j _ ↦ j - s)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun k hk ↦ ⟨s + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩) (fun _ _ ↦ rfl)
  · simp [Finset.Icc_eq_empty (by omega), show n + 1 - s = 0 by omega]

private lemma sum_Icc_one_eq_sum_range_aux (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 t, g j = ∑ j ∈ Finset.range t, g (j + 1) := by
  cases t with
  | zero => simp
  | succ t =>
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩) (fun j hj ↦ by have := Finset.mem_Icc.mp hj; congr 1; omega)

private lemma sum_reflect_le_Ico {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {a b K t : ℕ}
    (h1 : b ≤ t) (h2 : K ≤ t - b) :
    ∑ j ∈ Finset.Ico a b, r (t - 1 - j) ≤ ∑ k ∈ Finset.Ico K (t - a), r k := by
  have hinj : Set.InjOn (fun j ↦ t - 1 - j) (Finset.Ico a b) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    dsimp only at heq; have := (Finset.mem_Ico.mp hj₁).2; have := (Finset.mem_Ico.mp hj₂).2; omega
  have hsub : (Finset.Ico a b).image (fun j ↦ t - 1 - j) ⊆ Finset.Ico K (t - a) := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_image hinj]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hr _

/-- **Variation-of-constants formula** for forced linear fractional Volterra equations with
$0 < \alpha \le 1$ and $1 - 2^\alpha < a < 1$: if
$e(t) = e(0) + \sum_{j=1}^t K_\alpha(t - j)\,((a - 1) e(j - 1) + R(j - 1))$
for all $t \in \mathbb{N}$, then
$e(t) = G(t)\,e(0) + \sum_{j=0}^{t - 1} r_{t - 1 - j}\,R(j)$ for all $t \in \mathbb{N}$. -/
theorem volterra_variation_of_constants {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) (e R : ℕ → ℝ)
    (he : ∀ t : ℕ, e t = e 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * ((a - 1) * e (j - 1) + R (j - 1))) (t : ℕ) :
    e t = linearVolterraFund α a t * e 0 +
      ∑ j ∈ Finset.range t, volterraResolventCoeff α a (t - 1 - j) * R j := by
  have hchar_eq : ∀ s : ℕ,
      ∑ k ∈ Finset.range (s + 1), volterraCharCoeff α a (s - k) * e k =
        Ring.multichoose (1 - α) s * e 0 + if s = 0 then 0 else R (s - 1) := by
    intro s; cases s with
    | zero => simp
    | succ m =>
      have hsub : ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * e k =
          (∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * e 0) +
            ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) *
              ∑ j ∈ Finset.Icc 1 k, fracKernel α (k - j) * ((a - 1) * e (j - 1) + R (j - 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; conv_lhs => rw [he k, mul_add]
      have hpart0 : ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * e 0 =
          Ring.multichoose (1 - α) (m + 1) * e 0 := by
        rw [← Finset.sum_mul, ← sum_multichoose_neg_eq α (m + 1),
          ← Finset.sum_range_reflect (fun k ↦ Ring.multichoose (-α) k) (m + 2)]
        rfl
      have hpart1 : ∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) *
            ∑ j ∈ Finset.Icc 1 k, fracKernel α (k - j) * ((a - 1) * e (j - 1) + R (j - 1)) =
          (a - 1) * e m + R m := by
        rw [Finset.sum_range_succ']
        simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, mul_zero, add_zero]
        have hre : ∑ p ∈ Finset.range (m + 1), Ring.multichoose (-α) (m + 1 - (p + 1)) *
              ∑ j ∈ Finset.Icc 1 (p + 1),
                fracKernel α (p + 1 - j) * ((a - 1) * e (j - 1) + R (j - 1)) =
            ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (p + 1),
              Ring.multichoose (-α) (m - p) *
                (Ring.multichoose α (p - q) * ((a - 1) * e q + R q)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [show m + 1 - (p + 1) = m - p by omega, sum_Icc_one_eq_sum_range_aux, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel, fracKernel_eq_multichoose h0]
        rw [hre, sum_range_triangle_swap_aux]
        have hswap : ∑ q ∈ Finset.range (m + 1), ∑ p ∈ Finset.Icc q m,
              Ring.multichoose (-α) (m - p) *
                (Ring.multichoose α (p - q) * ((a - 1) * e q + R q)) =
            ∑ q ∈ Finset.range (m + 1), if q = m then (a - 1) * e q + R q else 0 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hfact : ∑ p ∈ Finset.Icc q m,
                Ring.multichoose (-α) (m - p) *
                  (Ring.multichoose α (p - q) * ((a - 1) * e q + R q)) =
              (∑ p ∈ Finset.Icc q m, Ring.multichoose (-α) (m - p) * Ring.multichoose α (p - q)) *
                ((a - 1) * e q + R q) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hcon :
              ∑ p ∈ Finset.Icc q m, Ring.multichoose (-α) (m - p) * Ring.multichoose α (p - q) =
                ∑ p ∈ Finset.Icc q m,
                  Ring.multichoose (-α) (m - q - (p - q)) * Ring.multichoose α (p - q) :=
            Finset.sum_congr rfl fun p hp ↦ by have := Finset.mem_Icc.mp hp; congr 2; omega
          have hker : ∑ u ∈ Finset.range (m - q + 1),
                Ring.multichoose (-α) (m - q - u) * Ring.multichoose α u =
              Ring.multichoose (0 : ℝ) (m - q) := by
            have hconv := sum_multichoose_mul_multichoose (-α) α (m - q)
            rw [neg_add_cancel] at hconv
            rw [← hconv, ← Finset.sum_range_reflect
              (fun u ↦ Ring.multichoose (-α) u * Ring.multichoose α (m - q - u)) (m - q + 1)]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have h1u : m - q + 1 - 1 - u = m - q - u := by omega
            have h2u : m - q - (m - q - u) = u := by omega
            rw [h1u, h2u, mul_comm]
          rw [hfact, hcon, sum_Icc_shift_aux q m
            (fun u ↦ Ring.multichoose (-α) (m - q - u) * Ring.multichoose α u),
            show m + 1 - q = m - q + 1 by omega, hker]
          by_cases hq_eq : q = m
          · subst hq_eq; simp
          · rw [multichoose_zero_of_pos (m - q) (by omega), zero_mul,
              ite_eq_right_iff.mpr fun h ↦ absurd h hq_eq]
        rw [hswap, Finset.sum_ite_eq' (Finset.range (m + 1)) m (fun q ↦ (a - 1) * e q + R q),
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h]
      have hdiff : ∑ k ∈ Finset.range (m + 2), volterraCharCoeff α a (m + 1 - k) * e k =
          (∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * e k) -
            (a - 1) * e m := by
        have hsub_term : ∑ k ∈ Finset.range (m + 2), volterraCharCoeff α a (m + 1 - k) * e k =
            (∑ k ∈ Finset.range (m + 2), Ring.multichoose (-α) (m + 1 - k) * e k) -
              ∑ k ∈ Finset.range (m + 2), if k = m then (a - 1) * e k else 0 := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have := Finset.mem_range.mp hk; rw [volterraCharCoeff_def, sub_mul]
          by_cases hkm : k = m
          · rw [show m + 1 - k = 1 by omega]; simp [hkm]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hkm),
              ite_eq_right_iff.mpr fun h ↦ absurd h hkm]; simp
        rw [hsub_term, Finset.sum_ite_eq' (Finset.range (m + 2)) m (fun k ↦ (a - 1) * e k),
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
      rw [hdiff, hsub, hpart0, hpart1]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hLHS : (∑ s ∈ Finset.range (t + 1), volterraResolventCoeff α a (t - s) *
      ∑ k ∈ Finset.range (s + 1), volterraCharCoeff α a (s - k) * e k) = e t := by
    have hmul : (∑ s ∈ Finset.range (t + 1), volterraResolventCoeff α a (t - s) *
          ∑ k ∈ Finset.range (s + 1), volterraCharCoeff α a (s - k) * e k) =
        ∑ s ∈ Finset.range (t + 1), ∑ k ∈ Finset.range (s + 1),
          volterraResolventCoeff α a (t - s) * (volterraCharCoeff α a (s - k) * e k) :=
      Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [hmul, sum_range_triangle_swap_aux]
    have hswap : ∑ k ∈ Finset.range (t + 1), ∑ s ∈ Finset.Icc k t,
          volterraResolventCoeff α a (t - s) * (volterraCharCoeff α a (s - k) * e k) =
        ∑ k ∈ Finset.range (t + 1), if k = t then e k else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfact : ∑ s ∈ Finset.Icc k t,
            volterraResolventCoeff α a (t - s) * (volterraCharCoeff α a (s - k) * e k) =
          (∑ s ∈ Finset.Icc k t,
            volterraCharCoeff α a (s - k) * volterraResolventCoeff α a (t - s)) * e k := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hcon : ∑ s ∈ Finset.Icc k t,
            volterraCharCoeff α a (s - k) * volterraResolventCoeff α a (t - s) =
          ∑ s ∈ Finset.Icc k t,
            volterraCharCoeff α a (s - k) * volterraResolventCoeff α a (t - k - (s - k)) :=
        Finset.sum_congr rfl fun s hs ↦ by have := Finset.mem_Icc.mp hs; congr 2; omega
      rw [hfact, hcon, sum_Icc_shift_aux k t
        (fun u ↦ volterraCharCoeff α a u * volterraResolventCoeff α a (t - k - u)),
        show t + 1 - k = t - k + 1 by omega, sum_volterraChar_mul_resolvent h0 h1 hlo hhi (t - k)]
      by_cases hkt_eq : k = t
      · subst hkt_eq; simp
      · simp [show t - k ≠ 0 by omega, hkt_eq]
    rw [hswap, Finset.sum_ite_eq' (Finset.range (t + 1)) t e,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) h]
  have hRHS : (∑ s ∈ Finset.range (t + 1), volterraResolventCoeff α a (t - s) *
        (Ring.multichoose (1 - α) s * e 0 + if s = 0 then 0 else R (s - 1))) =
      linearVolterraFund α a t * e 0 +
        ∑ j ∈ Finset.range t, volterraResolventCoeff α a (t - 1 - j) * R j := by
    have hsplit : (∑ s ∈ Finset.range (t + 1), volterraResolventCoeff α a (t - s) *
          (Ring.multichoose (1 - α) s * e 0 + if s = 0 then 0 else R (s - 1))) =
        (∑ s ∈ Finset.range (t + 1), volterraResolventCoeff α a (t - s) *
            Ring.multichoose (1 - α) s) * e 0 +
          ∑ s ∈ Finset.range (t + 1),
            volterraResolventCoeff α a (t - s) * (if s = 0 then 0 else R (s - 1)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfund : (∑ s ∈ Finset.range (t + 1),
          volterraResolventCoeff α a (t - s) * Ring.multichoose (1 - α) s) =
        linearVolterraFund α a t := by
      rw [linearVolterraFund_def, ← Finset.sum_range_reflect
        (fun k ↦ volterraResolventCoeff α a k * Ring.multichoose (1 - α) (t - k)) (t + 1)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact congrArg₂ (· * ·) (congrArg (volterraResolventCoeff α a) (by omega))
        (congrArg (Ring.multichoose (1 - α)) (by omega))
    have hrem : ∑ s ∈ Finset.range (t + 1),
          volterraResolventCoeff α a (t - s) * (if s = 0 then 0 else R (s - 1)) =
        ∑ j ∈ Finset.range t, volterraResolventCoeff α a (t - 1 - j) * R j := by
      rw [Finset.sum_range_succ']; simp only [↓reduceIte, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [show t - (j + 1) = t - 1 - j by omega]
    rw [hsplit, hfund, hrem]
  have heq_sums : (∑ s ∈ Finset.range (t + 1), volterraResolventCoeff α a (t - s) *
        ∑ k ∈ Finset.range (s + 1), volterraCharCoeff α a (s - k) * e k) =
      ∑ s ∈ Finset.range (t + 1), volterraResolventCoeff α a (t - s) *
        (Ring.multichoose (1 - α) s * e 0 + if s = 0 then 0 else R (s - 1)) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [hchar_eq s]
  rw [hLHS, hRHS] at heq_sums; exact heq_sums

/-- Identification of `DiscreteFractional.linearVolterraFund` with the unit-initial-value linear
orbit: for $0 < \alpha \le 1$ and $1 - 2^\alpha < a < 1$,
`DiscreteFractional.linearVolterraFund α a t = DiscreteFractional.linearVolterraOrbit α a 1 t`. -/
theorem linearVolterraFund_eq_linearVolterraOrbit_one {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) (t : ℕ) :
    linearVolterraFund α a t = linearVolterraOrbit α a 1 t := by
  have he : ∀ s : ℕ, linearVolterraOrbit α a 1 s = linearVolterraOrbit α a 1 0 +
      ∑ j ∈ Finset.Icc 1 s,
        fracKernel α (s - j) * ((a - 1) * linearVolterraOrbit α a 1 (j - 1) + 0) :=
    fun s ↦ by simpa [add_zero] using (linearVolterraSol_iff_forall_eq.mp
      (linearVolterraSol_linearVolterraOrbit α a 1)) s
  simpa [linearVolterraOrbit_zero] using (volterra_variation_of_constants h0 h1 hlo hhi
    (linearVolterraOrbit α a 1) 0 he t).symm

/-- **Linear asymptotic stability**: for $0 < \alpha \le 1$ and $1 - 2^\alpha < a < 1$, every
trajectory of the linear fractional Volterra equation satisfies
`DiscreteFractional.linearVolterraOrbit α a x₀ t → 0` as $t \to \infty$. -/
theorem linearVolterraOrbit_tendsto_zero {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) (x₀ : ℝ) :
    Tendsto (linearVolterraOrbit α a x₀) atTop (𝓝 0) := by
  rw [show linearVolterraOrbit α a x₀ = fun t ↦ x₀ * linearVolterraFund α a t from funext fun t ↦ by
    rw [linearVolterraOrbit_eq_mul_self,
      linearVolterraFund_eq_linearVolterraOrbit_one h0 h1 hlo hhi]]
  simpa only [mul_zero] using (linearVolterraFund_tendsto_zero h0 h1 a).const_mul x₀

/-- **Nonautonomous small-perturbation asymptotic stability**: for $0 < \alpha \le 1$,
$1 - 2^\alpha < a < 1$, and a perturbation $R : \mathbb{N} \times \mathbb{R} \to \mathbb{R}$
satisfying $|R_j(u)| \le \eta |u|$ on $|u| < \rho$ with
$\eta \sum_{k=0}^\infty |r_k| < 1$, both uniform Lyapunov trapping and convergence $e(t) \to 0$
hold across all solutions $e$ of the perturbed equation. -/
theorem nonautonomous_volterra_asymptotically_stable {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) (R : ℕ → ℝ → ℝ) {ρ η : ℝ} (hρ : 0 < ρ)
    (hη0 : 0 ≤ η) (hηC : η * (∑' k : ℕ, |volterraResolventCoeff α a k|) < 1)
    (hR : ∀ j : ℕ, ∀ u : ℝ, |u| < ρ → |R j u| ≤ η * |u|) :
    (∀ ε > 0, ∃ δ > 0, ∀ e : ℕ → ℝ,
      (∀ t : ℕ, e t = e 0 + ∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * ((a - 1) * e (j - 1) + R (j - 1) (e (j - 1)))) →
      |e 0| < δ → ∀ t : ℕ, |e t| < ε) ∧
    (∃ δ₀ > 0, ∀ e : ℕ → ℝ,
      (∀ t : ℕ, e t = e 0 + ∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * ((a - 1) * e (j - 1) + R (j - 1) (e (j - 1)))) →
      |e 0| < δ₀ → (∀ t : ℕ, |e t| < ρ) ∧ Tendsto e atTop (𝓝 0)) := by
  let C : ℝ := ∑' k : ℕ, |volterraResolventCoeff α a k|
  have hCpos : 0 < C := tsum_norm_volterraResolventCoeff_pos h0 h1 hlo hhi
  have hC1 : 1 ≤ C := by
    simpa [C, volterraResolventCoeff_zero h0 h1 hlo hhi] using
      (summable_norm_volterraResolventCoeff α a).le_tsum 0 fun _ _ ↦ abs_nonneg _
  let θ : ℝ := η * C; have hθ0 : 0 ≤ θ := mul_nonneg hη0 hCpos.le
  have h1θ : 0 < 1 - θ := sub_pos.mpr hηC
  have htrap : ∀ ε > 0, ∃ δ > 0, ∀ e : ℕ → ℝ,
      (∀ t : ℕ, e t = e 0 + ∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * ((a - 1) * e (j - 1) + R (j - 1) (e (j - 1)))) →
      |e 0| < δ → ∀ t : ℕ, |e t| < min ε ρ := by
    intro ε hε
    let ε' : ℝ := min ε ρ; have hε' : 0 < ε' := lt_min hε hρ
    let δ : ℝ := (1 - θ) * ε' / (C + 1); have hδpos : 0 < δ := by positivity
    let B : ℝ := C * δ / (1 - θ)
    have hB_lt : B < ε' := by
      have hBeq : B = ε' * (C / (C + 1)) := by dsimp [B, δ]; field_simp [h1θ.ne']
      have hCdiv : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [hBeq]; nlinarith
    refine ⟨δ, hδpos, fun e he h0e t ↦ ?_⟩
    have hltB : ∀ k : ℕ, |e k| < B := by
      intro k; induction k using Nat.strong_induction_on with
      | ind m ih =>
        cases m with
        | zero =>
          have hBeq : B = δ * (C / (1 - θ)) := by dsimp [B]; ring
          have hge1 : 1 ≤ C / (1 - θ) := (one_le_div h1θ).mpr (by linarith)
          linarith [le_mul_of_one_le_right hδpos.le hge1]
        | succ m =>
          have hvoc :=
            volterra_variation_of_constants h0 h1 hlo hhi e (fun k ↦ R k (e k)) he (m + 1)
          have hG : |linearVolterraFund α a (m + 1) * e 0| < C * δ := by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (abs_linearVolterraFund_le h0 h1 a (m + 1))
              (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h0e hCpos)
          have hsum_bd : |∑ j ∈ Finset.range (m + 1),
              volterraResolventCoeff α a (m - j) * R j (e j)| ≤ θ * B := by
            have hle1 := abs_sum_mul_le_sum_abs_mul (Finset.range (m + 1))
              (fun j ↦ volterraResolventCoeff α a (m - j)) (fun j ↦ R j (e j)) (M := η * B)
              fun j hj ↦ by
                have hejB := ih j (Finset.mem_range.mp hj)
                exact (hR j (e j) (lt_of_lt_of_le (lt_trans hejB hB_lt) (min_le_right ε ρ))).trans
                  (mul_le_mul_of_nonneg_left hejB.le hη0)
            have hleC : ∑ j ∈ Finset.range (m + 1), |volterraResolventCoeff α a (m - j)| ≤ C := by
              rw [Finset.range_eq_Ico]
              exact (sum_reflect_le_Ico (r := fun k ↦ |volterraResolventCoeff α a k|)
                (fun _ ↦ abs_nonneg _) (a := 0) (b := m + 1) (K := 0) (t := m + 1)
                le_rfl (by omega)).trans (by rw [← Finset.range_eq_Ico]; exact
                  (summable_norm_volterraResolventCoeff α a).sum_le_tsum _ fun _ _ ↦ abs_nonneg _)
            exact hle1.trans ((mul_le_mul_of_nonneg_right hleC (mul_nonneg hη0
              (div_nonneg (mul_nonneg hCpos.le hδpos.le) h1θ.le))).trans_eq (by dsimp [θ]; ring))
          have htri : |e (m + 1)| ≤ |linearVolterraFund α a (m + 1) * e 0| +
              |∑ j ∈ Finset.range (m + 1), volterraResolventCoeff α a (m - j) * R j (e j)| := by
            rw [hvoc, Nat.add_sub_cancel]; exact abs_add_le _ _
          have hB_eq : C * δ + θ * B = B := by dsimp [B]; field_simp [h1θ.ne']; ring
          linarith
    exact lt_trans (hltB t) hB_lt
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := htrap ε hε
    exact ⟨δ, hδ, fun e he h0e t ↦ lt_of_lt_of_le (h e he h0e t) (min_le_left ε ρ)⟩
  · obtain ⟨δ₀, hδ₀, hbd⟩ := htrap ρ hρ; refine ⟨δ₀, hδ₀, fun e he h0e ↦ ?_⟩
    have hρbd : ∀ t : ℕ, |e t| < ρ := fun t ↦ lt_of_lt_of_le (hbd e he h0e t) (min_le_right ρ ρ)
    refine ⟨hρbd, ?_⟩
    let θ' : ℝ := (θ + 1) / 2
    have hθθ' : θ < θ' := by dsimp [θ']; linarith
    have hθ'0 : 0 ≤ θ' := by dsimp [θ']; linarith
    have hθ'1 : θ' < 1 := by dsimp [θ']; linarith
    have hshrink : ∀ n : ℕ, ∃ T : ℕ, ∀ t ≥ T, |e t| ≤ θ' ^ n * ρ := by
      intro n; induction n with
      | zero => exact ⟨0, fun t _ ↦ by simpa using (hρbd t).le⟩
      | succ n ih =>
        obtain ⟨Tn, hTn⟩ := ih
        let gap : ℝ := (θ' - θ) * θ' ^ n * ρ
        have hgap : 0 < gap := mul_pos (mul_pos (sub_pos.mpr hθθ') (pow_pos (by linarith) n)) hρ
        have hGlim : Tendsto (fun t : ℕ ↦ linearVolterraFund α a t * e 0) atTop (𝓝 0) := by
          simpa using (linearVolterraFund_tendsto_zero h0 h1 a).mul_const (e 0)
        rw [Metric.tendsto_atTop] at hGlim; obtain ⟨T₁, hT₁⟩ := hGlim (gap / 2) (half_pos hgap)
        have hsum_tend := (summable_norm_volterraResolventCoeff α a).hasSum.tendsto_sum_nat
        rw [Metric.tendsto_atTop] at hsum_tend
        obtain ⟨K, hK⟩ := hsum_tend (gap / (2 * (η * ρ + 1))) (div_pos hgap (by positivity))
        have hCK : C - ∑ k ∈ Finset.range K, |volterraResolventCoeff α a k| <
            gap / (2 * (η * ρ + 1)) := by
          have hK' := hK K le_rfl; rw [Real.dist_eq, abs_sub_lt_iff] at hK'; exact hK'.2
        refine ⟨max T₁ (Tn + K), fun t ht ↦ ?_⟩
        have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
        have htK : Tn + K ≤ t := le_trans (le_max_right _ _) ht
        have hvoc := volterra_variation_of_constants h0 h1 hlo hhi e (fun k ↦ R k (e k)) he t
        have hGbd : |linearVolterraFund α a t * e 0| ≤ gap / 2 := by
          have h := hT₁ t ht1; rw [Real.dist_eq, sub_zero] at h; exact h.le
        have hsplit := (Finset.sum_range_add_sum_Ico
          (fun j ↦ volterraResolventCoeff α a (t - 1 - j) * R j (e j)) (by omega : Tn ≤ t)).symm
        have hhead : |∑ j ∈ Finset.range Tn, volterraResolventCoeff α a (t - 1 - j) * R j (e j)| ≤
            gap / 2 := by
          have hle1 := abs_sum_mul_le_sum_abs_mul (Finset.range Tn)
            (fun j ↦ volterraResolventCoeff α a (t - 1 - j)) (fun j ↦ R j (e j)) (M := η * ρ)
            fun j _ ↦ (hR j (e j) (hρbd j)).trans (mul_le_mul_of_nonneg_left (hρbd j).le hη0)
          have hsub_sum : ∑ j ∈ Finset.range Tn, |volterraResolventCoeff α a (t - 1 - j)| ≤
              ∑ k ∈ Finset.Ico K t, |volterraResolventCoeff α a k| := by
            rw [Finset.range_eq_Ico]
            exact sum_reflect_le_Ico (r := fun k ↦ |volterraResolventCoeff α a k|)
              (fun _ ↦ abs_nonneg _) (a := 0) (b := Tn) (K := K) (t := t) (by omega) (by omega)
          have hico := sum_Ico_abs_le_tsum_sub_range
            (summable_norm_volterraResolventCoeff α a) (by omega : K ≤ t)
          have hnn1 : 0 ≤ C - ∑ k ∈ Finset.range K, |volterraResolventCoeff α a k| := by
            linarith [(summable_norm_volterraResolventCoeff α a).sum_le_tsum (Finset.range K)
              fun _ _ ↦ abs_nonneg _]
          have hlt2 : (C - ∑ k ∈ Finset.range K, |volterraResolventCoeff α a k|) * (η * ρ) ≤
              gap / 2 := by
            have h1' : (C - ∑ k ∈ Finset.range K, |volterraResolventCoeff α a k|) * (η * ρ) ≤
                (gap / (2 * (η * ρ + 1))) * (η * ρ + 1) :=
              (mul_le_mul_of_nonneg_left (by linarith) hnn1).trans
                (mul_le_mul_of_nonneg_right hCK.le (by positivity))
            have h2' : (gap / (2 * (η * ρ + 1))) * (η * ρ + 1) = gap / 2 := by
              field_simp [show η * ρ + 1 ≠ 0 by positivity]
            linarith
          exact hle1.trans ((mul_le_mul_of_nonneg_right (hsub_sum.trans hico)
            (mul_nonneg hη0 hρ.le)).trans hlt2)
        have htail : |∑ j ∈ Finset.Ico Tn t, volterraResolventCoeff α a (t - 1 - j) * R j (e j)| ≤
            θ * (θ' ^ n * ρ) := by
          have hle1 := abs_sum_mul_le_sum_abs_mul (Finset.Ico Tn t)
            (fun j ↦ volterraResolventCoeff α a (t - 1 - j)) (fun j ↦ R j (e j))
            (M := η * (θ' ^ n * ρ)) fun j hj ↦ (hR j (e j) (hρbd j)).trans
              (mul_le_mul_of_nonneg_left (hTn j (Finset.mem_Ico.mp hj).1) hη0)
          have hleC : ∑ j ∈ Finset.Ico Tn t, |volterraResolventCoeff α a (t - 1 - j)| ≤ C := by
            have hsub := sum_reflect_le_Ico (r := fun k ↦ |volterraResolventCoeff α a k|)
              (fun _ ↦ abs_nonneg _) (a := Tn) (b := t) (K := 0) (t := t) le_rfl (by omega)
            rw [← Finset.range_eq_Ico] at hsub
            exact hsub.trans ((summable_norm_volterraResolventCoeff α a).sum_le_tsum _
              fun _ _ ↦ abs_nonneg _)
          exact hle1.trans ((mul_le_mul_of_nonneg_right hleC
            (mul_nonneg hη0 (mul_nonneg (pow_nonneg hθ'0 n) hρ.le))).trans_eq
            (by dsimp [θ]; ring))
        have htri : |e t| ≤ |linearVolterraFund α a t * e 0| +
            (|∑ j ∈ Finset.range Tn, volterraResolventCoeff α a (t - 1 - j) * R j (e j)| +
              |∑ j ∈ Finset.Ico Tn t, volterraResolventCoeff α a (t - 1 - j) * R j (e j)|) := by
          rw [hvoc, hsplit]; exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        have hstep_eq : gap / 2 + gap / 2 + θ * (θ' ^ n * ρ) = θ' ^ (n + 1) * ρ := by
          dsimp [gap]; rw [pow_succ']; ring
        linarith
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpow_lim : Tendsto (fun n : ℕ ↦ θ' ^ n * ρ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ'0 hθ'1).mul_const ρ
    rw [Metric.tendsto_atTop] at hpow_lim; obtain ⟨n, hn⟩ := hpow_lim ε hε
    have hn_lt : θ' ^ n * ρ < ε := by
      have h := hn n le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθ'0 n) hρ.le)] at h
    obtain ⟨T, hT⟩ := hshrink n
    exact ⟨T, fun t ht ↦ by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hT t ht) hn_lt⟩

/-- **First-approximation asymptotic stability theorem**: for $0 < \alpha \le 1$, if $x_*$ is an
equilibrium of $f : \mathbb{R} \to \mathbb{R}$ ($f(x_*) = x_*$) differentiable at $x_*$ with
derivative $f'(x_*) = a \in (1 - 2^\alpha, 1)$, then $x_*$ is asymptotically stable for the
fractional Volterra system of order $\alpha$. -/
theorem isAsymptoticallyStable_of_deriv_mem_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    {f : ℝ → ℝ} {a xStar : ℝ} (heq : IsEquilibrium f xStar) (hf : HasDerivAt f a xStar)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) :
    IsAsymptoticallyStable α f xStar := by
  let C : ℝ := ∑' k : ℕ, |volterraResolventCoeff α a k|
  have hCpos : 0 < C := tsum_norm_volterraResolventCoeff_pos h0 h1 hlo hhi
  let η : ℝ := (2 * C)⁻¹; have hηpos : 0 < η := inv_pos.mpr (by positivity)
  have hηC : η * C < 1 := by
    rw [show η * C = 1 / 2 by dsimp [η]; field_simp [hCpos.ne']]; norm_num
  have hbound := (hasDerivAt_iff_isLittleO_nhds_zero.mp hf).bound hηpos
  rw [Metric.eventually_nhds_iff] at hbound; obtain ⟨ρ, hρ, hR_bd⟩ := hbound
  let R : ℕ → ℝ → ℝ := fun _ u ↦ f (xStar + u) - f xStar - a * u
  have hR : ∀ j : ℕ, ∀ u : ℝ, |u| < ρ → |R j u| ≤ η * |u| := fun _ u hu ↦ by
    simpa [R, Real.norm_eq_abs, smul_eq_mul, mul_comm] using
      hR_bd (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  obtain ⟨hstab, δ₀, hδ₀, hconv⟩ := nonautonomous_volterra_asymptotically_stable
    h0 h1 hlo hhi R hρ hηpos.le hηC hR
  have horb_eq : ∀ x₀ : ℝ, ∀ t : ℕ,
      (volterraMapOrbit α f x₀ t - xStar) =
        (volterraMapOrbit α f x₀ 0 - xStar) + ∑ j ∈ Finset.Icc 1 t,
          fracKernel α (t - j) * ((a - 1) * (volterraMapOrbit α f x₀ (j - 1) - xStar) +
            R (j - 1) (volterraMapOrbit α f x₀ (j - 1) - xStar)) := by
    intro x₀ t; have hsol := volterraMapSol_volterraMapOrbit α f x₀ t
    rw [volterraMapOrbit_zero] at hsol ⊢; conv_lhs => rw [hsol]
    rw [show x₀ + (∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * (f (volterraMapOrbit α f x₀ (j - 1)) -
          volterraMapOrbit α f x₀ (j - 1))) - xStar =
        (x₀ - xStar) + ∑ j ∈ Finset.Icc 1 t,
          fracKernel α (t - j) * (f (volterraMapOrbit α f x₀ (j - 1)) -
            volterraMapOrbit α f x₀ (j - 1)) by ring]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    dsimp [R]; rw [isEquilibrium_iff.mp heq,
      show xStar + (volterraMapOrbit α f x₀ (j - 1) - xStar) =
        volterraMapOrbit α f x₀ (j - 1) by ring]; ring
  refine ⟨⟨heq, fun ε hε ↦ ?_⟩, δ₀, hδ₀, fun x₀ hx₀ ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_bd⟩ := hstab ε hε
    exact ⟨δ, hδ, fun x₀ hx₀ t _ ↦ hδ_bd (fun k ↦ volterraMapOrbit α f x₀ k - xStar)
      (horb_eq x₀) (by simpa [volterraMapOrbit_zero] using hx₀) t⟩
  · exact tendsto_sub_nhds_zero_iff.mp ((hconv (fun k ↦ volterraMapOrbit α f x₀ k - xStar)
      (horb_eq x₀) (by simpa [volterraMapOrbit_zero] using hx₀)).2)

/-- **Boundedness for bounded nonlinearities**: for $0 < \alpha \le 1$, any solution
$x : \mathbb{N} \to \mathbb{R}$ of `DiscreteFractional.volterraMapSol α f x` along which
$|f(x(j))| \le M$ for all $j \in \mathbb{N}$ is uniformly bounded on $\mathbb{N}$. -/
theorem volterraMapSol_bounded_of_map_bounded {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    {f : ℝ → ℝ} {x : ℕ → ℝ} (hsol : volterraMapSol α f x) {M : ℝ}
    (hb : ∀ j : ℕ, |f (x j)| ≤ M) :
    ∃ B : ℝ, ∀ t : ℕ, |x t| ≤ B := by
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h0
  have he : ∀ t : ℕ, x t = x 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * ((0 - 1) * x (j - 1) + f (x (j - 1))) := fun t ↦ by
    conv_lhs => rw [hsol t]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let C₀ : ℝ := ∑' k : ℕ, |volterraResolventCoeff α 0 k|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  refine ⟨C₀ * |x 0| + C₀ * M, fun t ↦ ?_⟩
  have hvoc := volterra_variation_of_constants h0 h1 (by linarith) zero_lt_one x
    (fun j ↦ f (x j)) he t
  have hG : |linearVolterraFund α 0 t * x 0| ≤ C₀ * |x 0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_linearVolterraFund_le h0 h1 0 t) (abs_nonneg _)
  have hsum :
      |∑ j ∈ Finset.range t, volterraResolventCoeff α 0 (t - 1 - j) * f (x j)| ≤ C₀ * M := by
    have hle1 := abs_sum_mul_le_sum_abs_mul (Finset.range t)
      (fun j ↦ volterraResolventCoeff α 0 (t - 1 - j)) (fun j ↦ f (x j)) fun j _ ↦ hb j
    have hsub : ∑ j ∈ Finset.range t, |volterraResolventCoeff α 0 (t - 1 - j)| ≤
        ∑ k ∈ Finset.range t, |volterraResolventCoeff α 0 k| := by
      rw [← Finset.sum_range_reflect (fun k ↦ |volterraResolventCoeff α 0 k|) t]
    have hleC : ∑ k ∈ Finset.range t, |volterraResolventCoeff α 0 k| ≤ C₀ :=
      (summable_norm_volterraResolventCoeff α 0).sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    exact hle1.trans (mul_le_mul_of_nonneg_right (hsub.trans hleC) hM0)
  rw [hvoc]; exact (abs_add_le _ _).trans (add_le_add hG hsum)

end Stability

/-! ### Boundary Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- For $f = \mathrm{id}$ ($f'(0) = 1$), the equilibrium $0$ is Lyapunov stable for every order
$\alpha \in \mathbb{R}$. -/
theorem isStable_id_zero (α : ℝ) : IsStable α id 0 := by
  refine ⟨rfl, fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t _ ↦ ?_⟩⟩
  rw [volterraMapOrbit_of_isEquilibrium (α := α) (f := id) (xStar := x₀) rfl t]; simpa using hx₀

/-- Boundary sharpness at $a = 1$: for $f = \mathrm{id}$ ($f'(0) = 1$), the equilibrium $0$ is
never asymptotically stable. -/
theorem not_isAsymptoticallyStable_id (α : ℝ) : ¬ IsAsymptoticallyStable α id 0 := by
  rintro ⟨_, δ, hδ, hlim⟩
  have horb : volterraMapOrbit α id (δ / 2) = fun _ ↦ δ / 2 :=
    funext fun t ↦ volterraMapOrbit_of_isEquilibrium (α := α) (f := id) (xStar := δ / 2) rfl t
  have hconv := hlim (δ / 2) (by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [horb] at hconv
  have heq : δ / 2 = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := δ / 2)) hconv; linarith

/-- At $\alpha = 1$ and $f(x) = -x$ ($f'(0) = -1 = 1 - 2^1$), the equilibrium $0$ is Lyapunov
stable. -/
theorem isStable_neg_id_one : IsStable 1 (fun x : ℝ ↦ -x) 0 := by
  refine ⟨by simp [isEquilibrium_iff], fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t _ ↦ ?_⟩⟩
  have heq : volterraMapOrbit 1 (fun x : ℝ ↦ -x) x₀ t = (-1 : ℝ) ^ t * x₀ := by
    simpa [linearVolterraOrbit_def] using linearVolterraOrbit_one_eq_pow_mul (-1) x₀ t
  rw [heq, sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; simpa using hx₀

/-- Boundary sharpness at $a = 1 - 2^\alpha$ for $\alpha = 1$: for $f(x) = -x$ ($f'(0) = -1$),
the equilibrium $0$ is not asymptotically stable since nonzero orbits oscillate as
$(-1)^t x_0$. -/
theorem not_isAsymptoticallyStable_neg_id_one : ¬ IsAsymptoticallyStable 1 (fun x : ℝ ↦ -x) 0 := by
  rintro ⟨_, δ, hδ, hlim⟩
  have hconv := hlim (δ / 2) (by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [Metric.tendsto_atTop] at hconv; obtain ⟨N, hN⟩ := hconv (δ / 4) (by positivity)
  have heven := hN (2 * N) (by omega)
  have hpow : volterraMapOrbit 1 (fun x : ℝ ↦ -x) (δ / 2) (2 * N) = δ / 2 := by
    have heq := linearVolterraOrbit_one_eq_pow_mul (-1) (δ / 2) (2 * N)
    rw [linearVolterraOrbit_def, show (fun u : ℝ ↦ (-1 : ℝ) * u) = fun u : ℝ ↦ -u from
      funext fun u ↦ by ring] at heq
    rw [heq, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)] at heven; linarith

/-- Non-vacuity witness for `DiscreteFractional.isAsymptoticallyStable_of_deriv_mem_Ioo`: for every
$0 < \alpha \le 1$, the nonlinear map $f(x) = x / 2 + x^2$ is asymptotically stable at $0$. -/
theorem isAsymptoticallyStable_half_add_sq {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    IsAsymptoticallyStable α (fun x : ℝ ↦ x / 2 + x ^ 2) 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hf : HasDerivAt (fun x : ℝ ↦ x / 2 + x ^ 2) (1 / 2) 0 := by simpa using hlin.fun_add hsq
  have h2pos : (1 : ℝ) < (2 : ℝ) ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h0
  exact isAsymptoticallyStable_of_deriv_mem_Ioo h0 h1 (by simp [isEquilibrium_iff]) hf
    (by linarith) (by norm_num)

end Witnesses
end DiscreteFractional
