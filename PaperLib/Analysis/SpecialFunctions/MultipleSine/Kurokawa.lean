/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Kurokawa Multiple Sine and Triple Cosine Functions

This module develops Kurokawa's multiple sine functions $\mathcal{S}_r(z)$ for orders $r \ge 1$
and the triple cosine function $\mathcal{C}_3(z)$ via Weierstrass canonical products,
establishing their product reductions, entireness for odd orders, duplication formula
$\mathcal{S}_3(2z) = \mathcal{S}_3(z)^4 \mathcal{C}_3(z)^4$, logarithmic derivatives
$\mathcal{S}_2'(z)/\mathcal{S}_2(z) = \pi z \cot(\pi z)$ and
$\mathcal{S}_3'(z)/\mathcal{S}_3(z) = \pi z^2 \cot(\pi z)$, and the global identification
$\mathcal{S}_2(z) = S_2(1 - z) = (2\pi)^z G(1 - z) / G(1 + z)$ with the normalized double sine
and Barnes $G$-function.

## Main declarations

* `Complex.kurokawaSine`, `Complex.kurokawaCosThree`: Kurokawa's multiple sine function
  $\mathcal{S}_r(z)$ and triple cosine function $\mathcal{C}_3(z)$.
* `Complex.kurokawaSine_eq_tprod_pred`, `Complex.kurokawaSine_two_eq_tprod`,
  `Complex.kurokawaSine_three_eq_tprod`: reduced product representations for $r \ge 2$, $r = 2$,
  and $r = 3$.
* `Complex.multipliable_kurokawaSine`, `Complex.multipliable_kurokawaCosThree`,
  `Complex.differentiable_kurokawaSine_of_odd`, `Complex.kurokawaSine_of_odd_eq_zero_iff`,
  `Complex.differentiable_kurokawaSine_three`, `Complex.kurokawaSine_three_eq_zero_iff`:
  unconditional convergence, entireness for odd orders, and zero loci.
* `Complex.kurokawaSine_three_two_mul`: triple-sine/cosine duplication identity
  $\mathcal{S}_3(2z) = \mathcal{S}_3(z)^4 \mathcal{C}_3(z)^4$.
* `Complex.logDeriv_kurokawaSine_two`, `Complex.kurokawaSine_two_eq_normSineTwo`,
  `Complex.kurokawaSine_two_eq_barnesG_ratio`, `Complex.kurokawaSine_two_neg`,
  `Complex.kurokawaSine_two_one_half`, `Complex.logDeriv_kurokawaSine_three`:
  logarithmic derivatives, Barnes $G$ ratio, reflection symmetry, and half-integer value.

## References

* J. -P. Allouche, *Hölder and Kurokawa meet Borwein--Dykshoorn and Adamchik*, arXiv:2205.09492
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace Complex

/-! ### Definitions -/

/-- Kurokawa's multiple sine function $\mathcal{S}_r(z)$ for order $r \ge 1$ (totalized to $0$
at $r = 0$): $\mathcal{S}_1(z) = 2\sin(\pi z)$, and for $r \ge 2$,
$\mathcal{S}_r(z) = \exp(z^{r-1}/(r-1)) \prod_{n \ge 1}
(E_r(z/n) E_r(-z/n)^{(-1)^{r-1}})^{n^{r-1}}$. -/
noncomputable def kurokawaSine (r : ℕ) (z : ℂ) : ℂ :=
  if r = 0 then 0
  else if r = 1 then 2 * Complex.sin (Real.pi * z)
  else Complex.exp (z ^ (r - 1) / ((r : ℂ) - 1)) *
    ∏' n : ℕ,
      (weierstrassFactor r (z / ((n : ℂ) + 1)) *
        weierstrassFactor r (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (r - 1))) ^
        ((n + 1) ^ (r - 1))

/-- Definitional unfolding of `Complex.kurokawaSine`. -/
theorem kurokawaSine_def (r : ℕ) (z : ℂ) :
    kurokawaSine r z =
      if r = 0 then 0
      else if r = 1 then 2 * Complex.sin (Real.pi * z)
      else Complex.exp (z ^ (r - 1) / ((r : ℂ) - 1)) *
        ∏' n : ℕ,
          (weierstrassFactor r (z / ((n : ℂ) + 1)) *
            weierstrassFactor r (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (r - 1))) ^
            ((n + 1) ^ (r - 1)) := by
  rfl

/-- Totalized value of `Complex.kurokawaSine` at order `0`. -/
@[simp, grind =]
theorem kurokawaSine_zero (z : ℂ) : kurokawaSine 0 z = 0 := by
  simp [kurokawaSine_def]

/-- Order-`1` Kurokawa sine evaluation $\mathcal{S}_1(z) = 2 \sin(\pi z)$. -/
@[simp, grind =]
theorem kurokawaSine_one (z : ℂ) : kurokawaSine 1 z = 2 * Complex.sin (Real.pi * z) := by
  simp [kurokawaSine_def]

/-- Coincidence $\mathcal{S}_1(z) = S_1(z)$ between Kurokawa's order-`1` sine and the normalized
order-`1` sine function. -/
theorem kurokawaSine_eq_normSineOne (z : ℂ) : kurokawaSine 1 z = normSineOne z := by
  rw [kurokawaSine_one, normSineOne_eq_two_mul_sin]

/-- Unfolding of `Complex.kurokawaSine r z` for $r \ge 2$. -/
theorem kurokawaSine_of_two_le {r : ℕ} (hr : 2 ≤ r) (z : ℂ) :
    kurokawaSine r z =
      Complex.exp (z ^ (r - 1) / ((r : ℂ) - 1)) *
        ∏' n : ℕ,
          (weierstrassFactor r (z / ((n : ℂ) + 1)) *
            weierstrassFactor r (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (r - 1))) ^
            ((n + 1) ^ (r - 1)) := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  simp [kurokawaSine_def, hr0, hr1]

/-- Kurokawa's triple cosine function $\mathcal{C}_3(z)$:
$\mathcal{C}_3(z) = \prod_{n \ge 1} \exp(z^2) (1 - 4z^2 / (2n - 1)^2)^{(2n - 1)^2 / 4}$. -/
noncomputable def kurokawaCosThree (z : ℂ) : ℂ :=
  ∏' n : ℕ,
    (Complex.exp (z ^ 2) *
      (1 - 4 * z ^ 2 / (2 * (n : ℂ) + 1) ^ 2) ^ (((2 * (n : ℂ) + 1) ^ 2) / 4))

/-- Definitional unfolding of `Complex.kurokawaCosThree`. -/
theorem kurokawaCosThree_def (z : ℂ) :
    kurokawaCosThree z =
      ∏' n : ℕ,
        (Complex.exp (z ^ 2) *
          (1 - 4 * z ^ 2 / (2 * (n : ℂ) + 1) ^ 2) ^ (((2 * (n : ℂ) + 1) ^ 2) / 4)) := by
  rfl

/-! ### Private auxiliary helpers for product reductions and convergence -/

private lemma mul_zpow_of_neg_one_pow (a b : ℂ) (m : ℕ) :
    (a * b) ^ ((-1 : ℤ) ^ m) = a ^ ((-1 : ℤ) ^ m) * b ^ ((-1 : ℤ) ^ m) := by
  rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h]
  · simp
  · simp [mul_comm]

private lemma exp_zpow_of_neg_one_pow (u : ℂ) (m : ℕ) :
    (Complex.exp u) ^ ((-1 : ℤ) ^ m) = Complex.exp ((((-1 : ℤ) ^ m : ℤ) : ℂ) * u) := by
  rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h]
  · simp
  · simp [Complex.exp_neg]

private lemma kurokawa_factor_pred_eq (m : ℕ) (w : ℂ) :
    weierstrassFactor (m + 1) w *
        weierstrassFactor (m + 1) (-w) ^ ((-1 : ℤ) ^ m) =
      weierstrassFactor m w *
        weierstrassFactor m (-w) ^ ((-1 : ℤ) ^ m) := by
  rw [weierstrassFactor_succ m w, weierstrassFactor_succ m (-w),
    mul_zpow_of_neg_one_pow, exp_zpow_of_neg_one_pow]
  have hexp_cancel :
      Complex.exp (w ^ (m + 1) / ((m : ℂ) + 1)) *
        Complex.exp ((((-1 : ℤ) ^ m : ℤ) : ℂ) * ((-w) ^ (m + 1) / ((m : ℂ) + 1))) = 1 := by
    rw [← Complex.exp_add]
    have hpow : (-w) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * w ^ (m + 1) := by
      rw [neg_eq_neg_one_mul w, mul_pow]
    have hsign : (((-1 : ℤ) ^ m : ℤ) : ℂ) * (-1 : ℂ) ^ (m + 1) = -1 := by
      push_cast
      rw [pow_succ (-1 : ℂ) m, ← mul_assoc, ← pow_add,
        show m + m = 2 * m by ring, pow_mul, neg_one_sq, one_pow, one_mul]
    have hzero :
        w ^ (m + 1) / ((m : ℂ) + 1) +
          ((((-1 : ℤ) ^ m : ℤ) : ℂ) * ((-w) ^ (m + 1) / ((m : ℂ) + 1))) = 0 := by
      rw [hpow, ← mul_div_assoc, ← mul_assoc, hsign, neg_one_mul, neg_div, add_neg_cancel]
    rw [hzero, Complex.exp_zero]
  calc weierstrassFactor m w * Complex.exp (w ^ (m + 1) / ((m : ℂ) + 1)) *
        (weierstrassFactor m (-w) ^ ((-1 : ℤ) ^ m) *
          Complex.exp ((((-1 : ℤ) ^ m : ℤ) : ℂ) * ((-w) ^ (m + 1) / ((m : ℂ) + 1))))
      = (weierstrassFactor m w *
          weierstrassFactor m (-w) ^ ((-1 : ℤ) ^ m)) *
          (Complex.exp (w ^ (m + 1) / ((m : ℂ) + 1)) *
            Complex.exp ((((-1 : ℤ) ^ m : ℤ) : ℂ) * ((-w) ^ (m + 1) / ((m : ℂ) + 1)))) := by
          ring
    _ = weierstrassFactor m w *
          weierstrassFactor m (-w) ^ ((-1 : ℤ) ^ m) := by
          rw [hexp_cancel, mul_one]

/-- Reduced product formula for $\mathcal{S}_r(z)$ using $E_{r-1}$ in place of $E_r$:
for $r \ge 2$ and every $z \in \mathbb{C}$,
$\mathcal{S}_r(z) = \exp(z^{r-1}/(r-1)) \prod_{n \ge 1}
(E_{r-1}(z/n) E_{r-1}(-z/n)^{(-1)^{r-1}})^{n^{r-1}}$. -/
theorem kurokawaSine_eq_tprod_pred {r : ℕ} (hr : 2 ≤ r) (z : ℂ) :
    kurokawaSine r z =
      Complex.exp (z ^ (r - 1) / ((r : ℂ) - 1)) *
        ∏' n : ℕ,
          (weierstrassFactor (r - 1) (z / ((n : ℂ) + 1)) *
            weierstrassFactor (r - 1) (-z / ((n : ℂ) + 1)) ^
              ((-1 : ℤ) ^ (r - 1))) ^
            ((n + 1) ^ (r - 1)) := by
  rw [kurokawaSine_of_two_le hr]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  congr 1
  refine tprod_congr fun n ↦ ?_
  have hneg : -z / ((n : ℂ) + 1) = -(z / ((n : ℂ) + 1)) := neg_div _ _
  rw [hneg, kurokawa_factor_pred_eq]

private noncomputable def sineTwoFactor (n : ℕ) (z : ℂ) : ℂ :=
  ((1 - z / ((n : ℂ) + 1)) / (1 + z / ((n : ℂ) + 1))) ^ (n + 1) * Complex.exp (2 * z)

private noncomputable def sineThreeFactor (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2)

private lemma sineTwoFactor_eq_weierstrass (n : ℕ) (z : ℂ) :
    sineTwoFactor n z =
      (weierstrassFactor 1 (z / ((n : ℂ) + 1)) *
        weierstrassFactor 1 (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (2 - 1))) ^
        ((n + 1) ^ (2 - 1)) := by
  simp only [sineTwoFactor, Nat.reduceSubDiff, pow_one, zpow_neg, zpow_one,
    weierstrassFactor_one_left]
  set w : ℂ := z / ((n : ℂ) + 1)
  have hneg : -z / ((n : ℂ) + 1) = -w := neg_div _ _
  rw [hneg, sub_neg_eq_add, mul_inv, ← Complex.exp_neg, neg_neg]
  have hfac : ((1 - w) / (1 + w)) * Complex.exp (2 * w) =
      (1 - w) * Complex.exp w * ((1 + w)⁻¹ * Complex.exp w) := by
    rw [div_eq_mul_inv, show 2 * w = w + w by ring, Complex.exp_add]
    ring
  rw [← hfac, mul_pow, ← exp_natCast_mul]
  congr 2
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  dsimp [w]
  push_cast
  field_simp [hn]

private lemma sineThreeFactor_eq_weierstrass (n : ℕ) (z : ℂ) :
    sineThreeFactor n z =
      (weierstrassFactor 3 (z / ((n : ℂ) + 1)) *
        weierstrassFactor 3 (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (3 - 1))) ^
        ((n + 1) ^ (3 - 1)) := by
  have heq : (3 : ℕ) - 1 = 2 := rfl
  have hsign : ((-1 : ℤ) ^ (2 : ℕ)) = 1 := by norm_num
  rw [heq, hsign, zpow_one]
  set w : ℂ := z / ((n : ℂ) + 1)
  have hneg : -z / ((n : ℂ) + 1) = -w := neg_div _ _
  rw [hneg, weierstrassFactor_eq_mul_exp_sum, weierstrassFactor_eq_mul_exp_sum]
  have hsum_w :
      ∑ k ∈ Finset.range 3, w ^ (k + 1) / ((k : ℂ) + 1) = w + w ^ 2 / 2 + w ^ 3 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    norm_num
  have hsum_neg :
      ∑ k ∈ Finset.range 3, (-w) ^ (k + 1) / ((k : ℂ) + 1) = -w + w ^ 2 / 2 - w ^ 3 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    norm_num
    ring
  rw [hsum_w, hsum_neg, sub_neg_eq_add]
  have hprod :
      (1 - w) * Complex.exp (w + w ^ 2 / 2 + w ^ 3 / 3) *
        ((1 + w) * Complex.exp (-w + w ^ 2 / 2 - w ^ 3 / 3)) =
        Complex.exp (w ^ 2) * (1 - w ^ 2) := by
    have he : Complex.exp (w + w ^ 2 / 2 + w ^ 3 / 3) *
        Complex.exp (-w + w ^ 2 / 2 - w ^ 3 / 3) = Complex.exp (w ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc (1 - w) * Complex.exp (w + w ^ 2 / 2 + w ^ 3 / 3) *
          ((1 + w) * Complex.exp (-w + w ^ 2 / 2 - w ^ 3 / 3))
        = (Complex.exp (w + w ^ 2 / 2 + w ^ 3 / 3) *
            Complex.exp (-w + w ^ 2 / 2 - w ^ 3 / 3)) * ((1 - w) * (1 + w)) := by ring
      _ = Complex.exp (w ^ 2) * (1 - w ^ 2) := by rw [he]; ring
  rw [hprod, mul_pow, ← exp_natCast_mul]
  have hw2 : w ^ 2 = z ^ 2 / ((n : ℂ) + 1) ^ 2 := div_pow z ((n : ℂ) + 1) 2
  have hexp_eq : (((n + 1) ^ 2 : ℕ) : ℂ) * w ^ 2 = z ^ 2 := by
    rw [hw2]
    have hn : ((n : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_add_one_ne_zero n)
    push_cast
    field_simp [hn]
  dsimp [sineThreeFactor]
  rw [hexp_eq, hw2]

/-- Explicit product formula for Kurokawa's double sine function:
$\mathcal{S}_2(z) = e^z \prod_{n \ge 1} (((1 - z/n)/(1 + z/n))^n e^{2z})$ for all
$z \in \mathbb{C}$. -/
theorem kurokawaSine_two_eq_tprod (z : ℂ) :
    kurokawaSine 2 z =
      Complex.exp z *
        ∏' n : ℕ,
          (((1 - z / ((n : ℂ) + 1)) / (1 + z / ((n : ℂ) + 1))) ^ (n + 1) *
            Complex.exp (2 * z)) := by
  rw [kurokawaSine_eq_tprod_pred le_rfl z]
  have hexp0 : Complex.exp (z ^ (2 - 1) / (((2 : ℕ) : ℂ) - 1)) = Complex.exp z := by
    norm_num
  rw [hexp0]
  congr 1
  exact tprod_congr fun n ↦ (sineTwoFactor_eq_weierstrass n z).symm

/-- Explicit product formula for Kurokawa's triple sine function:
$\mathcal{S}_3(z) = e^{z^2 / 2} \prod_{n \ge 1} (e^{z^2} (1 - z^2 / n^2)^{n^2})$
for all $z \in \mathbb{C}$. -/
theorem kurokawaSine_three_eq_tprod (z : ℂ) :
    kurokawaSine 3 z =
      Complex.exp (z ^ 2 / 2) *
        ∏' n : ℕ,
          (Complex.exp (z ^ 2) *
            (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2)) := by
  rw [kurokawaSine_of_two_le (by decide) z]
  have hexp0 : Complex.exp (z ^ (3 - 1) / (((3 : ℕ) : ℂ) - 1)) = Complex.exp (z ^ 2 / 2) := by
    norm_num
  rw [hexp0]
  congr 1
  exact tprod_congr fun n ↦ (sineThreeFactor_eq_weierstrass n z).symm

/-! ### Unconditional multipliability, entireness, and zero loci -/

private lemma logTaylor_succ_neg_eq_neg_sum (r : ℕ) (w : ℂ) :
    Complex.logTaylor (r + 1) (-w) = -∑ k ∈ Finset.range r, w ^ (k + 1) / ((k : ℂ) + 1) := by
  induction r with
  | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
  | succ m ih =>
    rw [Complex.logTaylor_succ, Pi.add_apply, ih, Finset.sum_range_succ,
      neg_add, ← sub_eq_add_neg]
    have hterm : (-1 : ℂ) ^ (m + 1 + 1) * (-w) ^ (m + 1) = -w ^ (m + 1) := by
      rw [pow_succ (-1 : ℂ) (m + 1), mul_neg_one, neg_mul, ← mul_pow]
      simp
    rw [hterm, neg_div]
    push_cast
    rfl

private noncomputable def weierstrassLogRem (r : ℕ) (w : ℂ) : ℂ :=
  Complex.log (1 - w) + ∑ k ∈ Finset.range r, w ^ (k + 1) / ((k : ℂ) + 1)

private lemma exp_weierstrassLogRem {r : ℕ} {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Complex.exp (weierstrassLogRem r w) = weierstrassFactor r w := by
  have h1w : 1 - w ≠ 0 := fun h ↦ by
    rw [(sub_eq_zero.mp h).symm, norm_one] at hw
    norm_num at hw
  rw [weierstrassLogRem, Complex.exp_add, Complex.exp_log h1w,
    weierstrassFactor_eq_mul_exp_sum]

private lemma norm_weierstrassLogRem_le {r : ℕ} {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖weierstrassLogRem r w‖ ≤ 2 * ‖w‖ ^ (r + 1) := by
  have hw_lt : ‖-w‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt hw (by norm_num)
  have hrew : weierstrassLogRem r w =
      Complex.log (1 + -w) - Complex.logTaylor (r + 1) (-w) := by
    rw [weierstrassLogRem, logTaylor_succ_neg_eq_neg_sum, sub_neg_eq_add, sub_eq_add_neg]
  rw [hrew]
  have hinv : (1 - ‖-w‖)⁻¹ ≤ 2 := by
    rw [norm_neg, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  exact (Complex.norm_log_sub_logTaylor_le r hw_lt).trans
    ((by gcongr : ‖-w‖ ^ (r + 1) * (1 - ‖-w‖)⁻¹ / ((r : ℝ) + 1) ≤
      ‖-w‖ ^ (r + 1) * 2 / 1).trans_eq (by rw [norm_neg, div_one, mul_comm]))

private noncomputable def kurokawaTerm (r : ℕ) (n : ℕ) (z : ℂ) : ℂ :=
  (weierstrassFactor r (z / ((n : ℂ) + 1)) *
    weierstrassFactor r (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (r - 1))) ^
    ((n + 1) ^ (r - 1))

private lemma kurokawaTerm_locally_summable {r : ℕ} (hr : 2 ≤ r) :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖kurokawaTerm r n z - 1‖ ≤ u n := by
  intro R hR
  refine ⟨fun n : ℕ ↦ 8 * R ^ (r + 1) / ((n : ℝ) + 1) ^ 2, ?_, ?_⟩
  · have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).mpr h1).mul_left (8 * R ^ (r + 1))
  · obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * R) (4 * R ^ (r + 1) + 1))
    rw [eventually_atTop]
    refine ⟨N, fun n hn z hz ↦ ?_⟩
    have hlt_n1 : max (2 * R) (4 * R ^ (r + 1) + 1) < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN ((Nat.cast_le.mpr hn).trans (lt_add_one _).le)
    have hn_gt1 : 2 * R < (n : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) hlt_n1
    have hn_gt2 : 4 * R ^ (r + 1) + 1 < (n : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) hlt_n1
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hden_norm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      push_cast; ring
    set w : ℂ := z / ((n : ℂ) + 1)
    have hw_norm : ‖w‖ ≤ R / ((n : ℝ) + 1) := by
      rw [norm_div, hden_norm]
      exact div_le_div_of_nonneg_right hzR hn_pos.le
    have hw_half : ‖w‖ ≤ 1 / 2 := by
      refine hw_norm.trans ?_
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    have hneg_half : ‖-w‖ ≤ 1 / 2 := by simpa [norm_neg] using hw_half
    have hneg_div : -z / ((n : ℂ) + 1) = -w := neg_div _ _
    set H : ℂ := (((n + 1) ^ (r - 1) : ℕ) : ℂ) *
      (weierstrassLogRem r w + (((-1 : ℤ) ^ (r - 1) : ℤ) : ℂ) * weierstrassLogRem r (-w))
    have hterm_eq : kurokawaTerm r n z = Complex.exp H := by
      rw [kurokawaTerm, hneg_div, ← exp_weierstrassLogRem hw_half,
        ← exp_weierstrassLogRem hneg_half, exp_zpow_of_neg_one_pow, ← Complex.exp_add,
        ← exp_natCast_mul]
    have hH_norm : ‖H‖ ≤ 4 * R ^ (r + 1) / ((n : ℝ) + 1) ^ 2 := by
      have hsign_norm : ‖(((-1 : ℤ) ^ (r - 1) : ℤ) : ℂ)‖ = 1 := by
        rcases neg_one_pow_eq_or ℤ (r - 1) with hs | hs <;> rw [hs] <;> simp
      have hrem1 : ‖weierstrassLogRem r w‖ ≤ 2 * (R / ((n : ℝ) + 1)) ^ (r + 1) :=
        (norm_weierstrassLogRem_le hw_half).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_norm _) (by norm_num))
      have hrem2 : ‖weierstrassLogRem r (-w)‖ ≤ 2 * (R / ((n : ℝ) + 1)) ^ (r + 1) := by
        rw [← norm_neg w] at hw_norm
        exact (norm_weierstrassLogRem_le hneg_half).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_norm _) (by norm_num))
      have hsum_norm :
          ‖weierstrassLogRem r w + (((-1 : ℤ) ^ (r - 1) : ℤ) : ℂ) * weierstrassLogRem r (-w)‖ ≤
            4 * (R / ((n : ℝ) + 1)) ^ (r + 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hsign_norm, one_mul]
        linarith
      dsimp only [H]
      rw [norm_mul, Complex.norm_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      calc ((n : ℝ) + 1) ^ (r - 1) *
            ‖weierstrassLogRem r w + (((-1 : ℤ) ^ (r - 1) : ℤ) : ℂ) * weierstrassLogRem r (-w)‖
          ≤ ((n : ℝ) + 1) ^ (r - 1) * (4 * (R / ((n : ℝ) + 1)) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left hsum_norm (by positivity)
        _ = 4 * R ^ (r + 1) / ((n : ℝ) + 1) ^ 2 := by
            rw [div_pow, show r + 1 = (r - 1) + 2 by omega, pow_add ((n : ℝ) + 1) (r - 1) 2]
            have hpow_ne : ((n : ℝ) + 1) ^ (r - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
            field_simp [hpow_ne]
    have hH_le_one : ‖H‖ ≤ 1 := by
      refine hH_norm.trans ?_
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      nlinarith
    rw [hterm_eq]
    refine (Complex.norm_exp_sub_one_le hH_le_one).trans ?_
    exact (mul_le_mul_of_nonneg_left hH_norm (by norm_num)).trans_eq (by ring)

/-- Unconditional multipliability of the infinite product in $\mathcal{S}_r(z)$ for all
$r \ge 2$ and $z \in \mathbb{C}$. -/
theorem multipliable_kurokawaSine {r : ℕ} (hr : 2 ≤ r) (z : ℂ) :
    Multipliable (fun n : ℕ ↦
      (weierstrassFactor r (z / ((n : ℂ) + 1)) *
        weierstrassFactor r (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (r - 1))) ^
        ((n + 1) ^ (r - 1))) :=
  AutomorphicForm.multipliable_of_locally_summable (kurokawaTerm_locally_summable hr) z

private lemma differentiable_kurokawaTerm_of_odd {r : ℕ} (hodd : Odd r) (n : ℕ) :
    Differentiable ℂ (kurokawaTerm r n) := by
  have heven : Even (r - 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
  have hneg1 : (-1 : ℤ) ^ (r - 1) = 1 := heven.neg_one_pow
  have h1 : Differentiable ℂ
      (fun z : ℂ ↦ weierstrassFactor r (z / ((n : ℂ) + 1))) :=
    (differentiable_weierstrassFactor r).comp (differentiable_id.div_const _)
  have h2 : Differentiable ℂ
      (fun z : ℂ ↦ weierstrassFactor r (-z / ((n : ℂ) + 1))) :=
    (differentiable_weierstrassFactor r).comp
      (differentiable_id.neg.div_const _)
  have heq : kurokawaTerm r n =
      fun z : ℂ ↦ (weierstrassFactor r (z / ((n : ℂ) + 1)) *
        weierstrassFactor r (-z / ((n : ℂ) + 1))) ^ ((n + 1) ^ (r - 1)) := by
    ext z
    simp [kurokawaTerm, hneg1]
  rw [heq]
  exact (h1.mul h2).pow _

/-- Entireness of $\mathcal{S}_r$ on $\mathbb{C}$ for every odd order $r \ge 2$. -/
theorem differentiable_kurokawaSine_of_odd {r : ℕ} (hr : 2 ≤ r) (hodd : Odd r) :
    Differentiable ℂ (kurokawaSine r) := by
  have heq : kurokawaSine r =
      fun z : ℂ ↦ Complex.exp (z ^ (r - 1) / ((r : ℂ) - 1)) * ∏' n : ℕ, kurokawaTerm r n z := by
    ext z
    exact kurokawaSine_of_two_le hr z
  rw [heq]
  exact (Complex.differentiable_exp.comp ((differentiable_id.pow _).div_const _)).mul
    (AutomorphicForm.differentiable_tprod_of_locally_summable
      (differentiable_kurokawaTerm_of_odd hodd) (kurokawaTerm_locally_summable hr))

/-- Zero characterization of $\mathcal{S}_r$ for odd orders $r \ge 2$:
$\mathcal{S}_r(z) = 0$ if and only if $z \in \mathbb{Z} \setminus \{0\}$. -/
theorem kurokawaSine_of_odd_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) (hodd : Odd r) (z : ℂ) :
    kurokawaSine r z = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ (z = n ∨ z = -n) := by
  have heven : Even (r - 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
  have hneg1 : (-1 : ℤ) ^ (r - 1) = 1 := heven.neg_one_pow
  rw [kurokawaSine_of_two_le hr, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  change (∏' n : ℕ, kurokawaTerm r n z) = 0 ↔ _
  rw [AutomorphicForm.tprod_eq_zero_iff_of_locally_summable (kurokawaTerm_locally_summable hr) z]
  constructor
  · rintro ⟨n, hn⟩
    have hn_pos : (n + 1) ^ (r - 1) ≠ 0 := pow_ne_zero _ (Nat.succ_ne_zero n)
    have hn_cast : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    simp only [kurokawaTerm, hneg1, zpow_one, pow_eq_zero_iff hn_pos,
      mul_eq_zero, weierstrassFactor_eq_zero_iff] at hn
    refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
    rcases hn with h1 | h2
    · left
      have := (div_eq_one_iff_eq hn_cast).mp h1
      push_cast
      exact this
    · right
      have := (div_eq_one_iff_eq hn_cast).mp h2
      push_cast
      linear_combination -this
  · rintro ⟨m, hm0, hmz⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    refine ⟨n, ?_⟩
    have hn_cast : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    simp only [kurokawaTerm, hneg1, zpow_one,
      pow_eq_zero_iff (pow_ne_zero _ (Nat.succ_ne_zero n)),
      mul_eq_zero, weierstrassFactor_eq_zero_iff]
    rcases hmz with rfl | rfl
    · left
      rw [div_eq_one_iff_eq hn_cast]
      push_cast
      rfl
    · right
      rw [div_eq_one_iff_eq hn_cast]
      push_cast
      ring

/-- Entireness of Kurokawa's triple sine function $\mathcal{S}_3$ on $\mathbb{C}$. -/
theorem differentiable_kurokawaSine_three : Differentiable ℂ (kurokawaSine 3) :=
  differentiable_kurokawaSine_of_odd (by decide) (by decide)

/-- Zero characterization of Kurokawa's triple sine function $\mathcal{S}_3$:
$\mathcal{S}_3(z) = 0$ if and only if $z \in \mathbb{Z} \setminus \{0\}$. -/
theorem kurokawaSine_three_eq_zero_iff (z : ℂ) :
    kurokawaSine 3 z = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ (z = n ∨ z = -n) :=
  kurokawaSine_of_odd_eq_zero_iff (by decide) (by decide) z

/-- Nonvanishing of $\mathcal{S}_3(z)$ away from nonzero integers. -/
theorem kurokawaSine_three_ne_zero {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k) :
    kurokawaSine 3 z ≠ 0 := by
  intro h0
  obtain ⟨n, hn0, rfl | rfl⟩ := (kurokawaSine_three_eq_zero_iff z).mp h0
  · exact hz n (Nat.cast_ne_zero.mpr hn0) (by simp)
  · exact hz (-n) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn0)) (by simp)

/-- Value at $z = 0$: $\mathcal{S}_3(0) = 1$. -/
@[simp, grind =]
theorem kurokawaSine_three_zero : kurokawaSine 3 0 = 1 := by
  rw [kurokawaSine_three_eq_tprod]
  simp

/-- Value at $z = 1$: $\mathcal{S}_3(1) = 0$. -/
@[simp, grind =]
theorem kurokawaSine_three_one : kurokawaSine 3 1 = 0 :=
  (kurokawaSine_three_eq_zero_iff 1).mpr ⟨1, one_ne_zero, Or.inl (by simp)⟩

/-! ### Triple cosine multipliability and duplication formula -/

private noncomputable def cosThreeFactor (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) *
    (1 - 4 * z ^ 2 / (2 * (n : ℂ) + 1) ^ 2) ^ (((2 * (n : ℂ) + 1) ^ 2) / 4)

private lemma cosThreeFactor_locally_summable :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖cosThreeFactor n z - 1‖ ≤ u n := by
  intro R hR
  refine ⟨fun n : ℕ ↦ 8 * R ^ 4 / ((n : ℝ) + 1) ^ 2, ?_, ?_⟩
  · have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).mpr h1).mul_left (8 * R ^ 4)
  · obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * R) (4 * R ^ 4 + 1))
    rw [eventually_atTop]
    refine ⟨N, fun n hn z hz ↦ ?_⟩
    have hn_gt1 : 4 * R < 2 * (n : ℝ) + 1 := by
      have h1 : max (4 * R) (4 * R ^ 4 + 1) < (n : ℝ) :=
        lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith [le_max_left (4 * R) (4 * R ^ 4 + 1)]
    have hn_gt2 : 4 * R ^ 4 + 1 < (n : ℝ) + 1 := by
      have h1 : max (4 * R) (4 * R ^ 4 + 1) < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN ((Nat.cast_le.mpr hn).trans (lt_add_one _).le)
      exact lt_of_le_of_lt (le_max_right _ _) h1
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hodd_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    set u : ℂ := 4 * z ^ 2 / (2 * (n : ℂ) + 1) ^ 2
    have hu_norm : ‖u‖ ≤ 4 * R ^ 2 / (2 * (n : ℝ) + 1) ^ 2 := by
      rw [norm_div, norm_mul, norm_ofNat, norm_pow, norm_pow]
      have hden : ‖2 * (n : ℂ) + 1‖ = 2 * (n : ℝ) + 1 := by
        have : 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg hodd_pos.le]
      rw [hden]
      gcongr
    have hu_half : ‖u‖ ≤ 1 / 2 := by
      refine hu_norm.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1u_ne : 1 - u ≠ 0 := fun h ↦ by
      rw [(sub_eq_zero.mp h).symm, norm_one] at hu_half
      norm_num at hu_half
    set q : ℂ := ((2 * (n : ℂ) + 1) ^ 2) / 4
    have hq_mul : q * u = z ^ 2 := by
      dsimp [q, u]
      have hodd_ne : 2 * (n : ℂ) + 1 ≠ 0 := by
        have : 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this]
        exact ofReal_ne_zero.mpr hodd_pos.ne'
      field_simp [hodd_ne]
    have hfac_eq : cosThreeFactor n z = Complex.exp (q * (Complex.log (1 - u) + u)) := by
      rw [cosThreeFactor]
      change Complex.exp (z ^ 2) * (1 - u) ^ q = _
      rw [Complex.cpow_def_of_ne_zero h1u_ne, ← Complex.exp_add]
      congr 1
      rw [mul_add, hq_mul]
      ring
    have hlog_le : ‖Complex.log (1 - u) + u‖ ≤ ‖u‖ ^ 2 := by
      have hu_lt : ‖-u‖ < 1 := by
        rw [norm_neg]
        exact lt_of_le_of_lt hu_half (by norm_num)
      have hlog_eq : Complex.log (1 - u) + u =
          Complex.log (1 + -u) - Complex.logTaylor 2 (-u) := by
        rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_zero]
        simp [sub_eq_add_neg]
      rw [hlog_eq]
      have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      refine (Complex.norm_log_sub_logTaylor_le 1 hu_lt).trans ?_
      rw [norm_neg]
      norm_num
      calc ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2
          ≤ ‖u‖ ^ 2 * 2 / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)) (by norm_num)
        _ = ‖u‖ ^ 2 := by ring
    have hq_norm : ‖q‖ = (2 * (n : ℝ) + 1) ^ 2 / 4 := by
      have : q = (((2 * (n : ℝ) + 1) ^ 2 / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_norm : ‖q * (Complex.log (1 - u) + u)‖ ≤ 4 * R ^ 4 / ((n : ℝ) + 1) ^ 2 := by
      rw [norm_mul, hq_norm]
      have hpow : ‖u‖ ^ 2 ≤ (4 * R ^ 2 / (2 * (n : ℝ) + 1) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
      have hstep :
          (2 * (n : ℝ) + 1) ^ 2 / 4 * ‖u‖ ^ 2 ≤ 4 * R ^ 4 / (2 * (n : ℝ) + 1) ^ 2 := by
        calc (2 * (n : ℝ) + 1) ^ 2 / 4 * ‖u‖ ^ 2
            ≤ (2 * (n : ℝ) + 1) ^ 2 / 4 * (4 * R ^ 2 / (2 * (n : ℝ) + 1) ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 4 * R ^ 4 / (2 * (n : ℝ) + 1) ^ 2 := by
              field_simp [hodd_pos.ne']
      refine (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans (hstep.trans ?_)
      have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hn1 2)
    have hexp_le_one : ‖q * (Complex.log (1 - u) + u)‖ ≤ 1 := by
      refine hexp_norm.trans ?_
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [sq_nonneg ((n : ℝ) + 1)]
    rw [hfac_eq]
    refine (Complex.norm_exp_sub_one_le hexp_le_one).trans ?_
    exact (mul_le_mul_of_nonneg_left hexp_norm (by norm_num)).trans_eq (by ring)

/-- Unconditional multipliability of the infinite product defining $\mathcal{C}_3(z)$ for all
$z \in \mathbb{C}$. -/
theorem multipliable_kurokawaCosThree (z : ℂ) :
    Multipliable (fun n : ℕ ↦
      Complex.exp (z ^ 2) *
        (1 - 4 * z ^ 2 / (2 * (n : ℂ) + 1) ^ 2) ^ (((2 * (n : ℂ) + 1) ^ 2) / 4)) :=
  AutomorphicForm.multipliable_of_locally_summable cosThreeFactor_locally_summable z

private lemma cpow_quarter_pow_four (w : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    (w ^ (((m : ℂ) ^ 2) / 4)) ^ 4 = w ^ (m ^ 2) := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hq : ((m : ℂ) ^ 2) / 4 ≠ 0 := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact div_ne_zero (pow_ne_zero 2 hm_ne) (by norm_num)
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    rw [Complex.zero_cpow hq, zero_pow (by decide), zero_pow hm2]
  · rw [Complex.cpow_def_of_ne_zero hw, ← exp_natCast_mul]
    have hmul : ((4 : ℕ) : ℂ) * (Complex.log w * (((m : ℂ) ^ 2) / 4)) =
        Complex.log w * ((m ^ 2 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [hmul, ← Complex.cpow_def_of_ne_zero hw, Complex.cpow_natCast]

private lemma multipliable_sineThreeFactor (z : ℂ) :
    Multipliable (fun n : ℕ ↦ sineThreeFactor n z) := by
  simpa only [sineThreeFactor_eq_weierstrass] using multipliable_kurokawaSine (by decide) z

private def natSumEvenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun n := if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    rcases x with m | m
    · simp
    · simp
      omega
  right_inv n := by
    by_cases h : Even n
    · simp [h, Nat.two_mul_div_two_of_even h]
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      rw [Nat.even_iff] at h
      omega

/-- Duplication identity for Kurokawa's triple sine and triple cosine functions:
$\mathcal{S}_3(2z) = \mathcal{S}_3(z)^4 \mathcal{C}_3(z)^4$ for every $z \in \mathbb{C}$. -/
theorem kurokawaSine_three_two_mul (z : ℂ) :
    kurokawaSine 3 (2 * z) = kurokawaSine 3 z ^ 4 * kurokawaCosThree z ^ 4 := by
  rw [kurokawaSine_three_eq_tprod (2 * z), kurokawaSine_three_eq_tprod z, kurokawaCosThree_def]
  let F : ℕ → ℂ := fun k ↦ sineThreeFactor k (2 * z)
  have hF_even : (fun m : ℕ ↦ F (2 * m)) = fun m : ℕ ↦ (cosThreeFactor m z) ^ 4 := by
    ext m
    dsimp [F, sineThreeFactor, cosThreeFactor]
    have h1 : (2 * z) ^ 2 = ((4 : ℕ) : ℂ) * z ^ 2 := by push_cast; ring
    have h2 : (((2 * m : ℕ) : ℂ) + 1) = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; rfl
    have h3 : (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [mul_pow (Complex.exp (z ^ 2)) _ 4, ← exp_natCast_mul, h1, h2, h3,
      cpow_quarter_pow_four _ (2 * m + 1) (by omega)]
    simp only [Nat.cast_ofNat]
  have hF_odd : (fun m : ℕ ↦ F (2 * m + 1)) = fun m : ℕ ↦ (sineThreeFactor m z) ^ 4 := by
    ext m
    dsimp [F, sineThreeFactor]
    have h1 : (2 * z) ^ 2 = ((4 : ℕ) : ℂ) * z ^ 2 := by push_cast; ring
    have h2 : (((4 : ℕ) : ℂ) * z ^ 2) / (((2 * m + 1 : ℕ) : ℂ) + 1) ^ 2 =
        z ^ 2 / ((m : ℂ) + 1) ^ 2 := by
      have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      have hden : (((2 * m + 1 : ℕ) : ℂ) + 1) ^ 2 = 4 * ((m : ℂ) + 1) ^ 2 := by
        push_cast; ring
      rw [hden]
      field_simp [hm]
      ring
    have h3 : ((2 * m + 1) + 1) ^ 2 = ((m + 1) ^ 2) * 4 := by ring
    rw [mul_pow (Complex.exp (z ^ 2)) _ 4, ← exp_natCast_mul, h1, h2, h3, pow_mul]
  have hm_cos : Multipliable (fun m : ℕ ↦ cosThreeFactor m z) :=
    multipliable_kurokawaCosThree z
  have hm_sin : Multipliable (fun m : ℕ ↦ sineThreeFactor m z) :=
    multipliable_sineThreeFactor z
  have hm_inl : Multipliable ((F ∘ natSumEvenOddEquiv) ∘ Sum.inl) := by
    change Multipliable (fun m : ℕ ↦ F (2 * m))
    rw [hF_even]
    exact hm_cos.pow 4
  have hm_inr : Multipliable ((F ∘ natSumEvenOddEquiv) ∘ Sum.inr) := by
    change Multipliable (fun m : ℕ ↦ F (2 * m + 1))
    rw [hF_odd]
    exact hm_sin.pow 4
  have hsplit : (∏' k : ℕ, F k) =
      (∏' m : ℕ, F (2 * m)) * (∏' m : ℕ, F (2 * m + 1)) := by
    rw [← natSumEvenOddEquiv.tprod_eq F]
    exact Multipliable.tprod_sum hm_inl hm_inr
  change Complex.exp ((2 * z) ^ 2 / 2) * (∏' k : ℕ, F k) =
    (Complex.exp (z ^ 2 / 2) * ∏' n : ℕ, sineThreeFactor n z) ^ 4 *
      (∏' n : ℕ, cosThreeFactor n z) ^ 4
  rw [hsplit, hF_even, hF_odd, hm_cos.tprod_pow 4, hm_sin.tprod_pow 4,
    mul_pow (Complex.exp (z ^ 2 / 2)) _ 4, ← exp_natCast_mul]
  have hexp_pref : Complex.exp ((2 * z) ^ 2 / 2) = Complex.exp (((4 : ℕ) : ℂ) * (z ^ 2 / 2)) := by
    congr 1
    push_cast
    ring
  rw [hexp_pref]
  ring

/-! ### Logarithmic derivatives and Barnes $G$-function identification -/

private lemma logDeriv_sineTwoFactor {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) (n : ℕ) :
    logDeriv (sineTwoFactor n) z = z * cotTerm z n := by
  have hn_cast : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hsub_ne : (n : ℂ) + 1 - z ≠ 0 := fun h ↦
    hz (n + 1) (by push_cast; linear_combination -h)
  have hadd_ne : (n : ℂ) + 1 + z ≠ 0 := fun h ↦
    hz (-(n + 1)) (by push_cast; linear_combination h)
  have hquot_eq : sineTwoFactor n =
      fun w : ℂ ↦ (((n : ℂ) + 1 - w) / ((n : ℂ) + 1 + w)) ^ (n + 1) * Complex.exp (2 * w) := by
    ext w
    dsimp [sineTwoFactor]
    congr 2
    field_simp [hn_cast]
  rw [hquot_eq]
  set q : ℂ → ℂ := fun w ↦ ((n : ℂ) + 1 - w) / ((n : ℂ) + 1 + w)
  have hq_diff : DifferentiableAt ℂ q z :=
    ((differentiableAt_const _).sub differentiableAt_id).div
      ((differentiableAt_const _).add differentiableAt_id) hadd_ne
  have hq_ne : q z ≠ 0 := div_ne_zero hsub_ne hadd_ne
  rw [logDeriv_fun_mul (f := fun w ↦ q w ^ (n + 1)) (g := fun w ↦ Complex.exp (2 * w))
    z (pow_ne_zero (n + 1) hq_ne) (Complex.exp_ne_zero _) (hq_diff.pow (n + 1))
    (by fun_prop), logDeriv_fun_pow hq_diff (n + 1)]
  have hlog_q : logDeriv q z = -1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1 + z) := by
    dsimp [q]
    rw [logDeriv_fun_div z hsub_ne hadd_ne
      ((differentiableAt_const _).sub differentiableAt_id)
      ((differentiableAt_const _).add differentiableAt_id)]
    have hd1 : deriv (fun w : ℂ ↦ (n : ℂ) + 1 - w) z = -1 := by simp
    have hd2 : deriv (fun w : ℂ ↦ (n : ℂ) + 1 + w) z = 1 := by simp
    rw [logDeriv_apply, logDeriv_apply, hd1, hd2]
  have hlog_exp : logDeriv (fun w : ℂ ↦ Complex.exp (2 * w)) z = 2 := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * w)) (Complex.exp (2 * z) * 2) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).cexp
    rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [hlog_q, hlog_exp, cotTerm]
  have hz_sub : z - ((n : ℂ) + 1) ≠ 0 := fun h ↦ hz (n + 1) (by push_cast; linear_combination h)
  have hz_add : z + ((n : ℂ) + 1) ≠ 0 := fun h ↦ hz (-(n + 1)) (by push_cast; linear_combination h)
  push_cast
  field_simp [hsub_ne, hadd_ne, hz_sub, hz_add]
  ring

private lemma sineTwoFactor_eq_kurokawaTerm (n : ℕ) (z : ℂ) :
    sineTwoFactor n z = kurokawaTerm 2 n z := by
  rw [sineTwoFactor_eq_weierstrass, kurokawaTerm]
  have h1 : (2 : ℕ) - 1 = 1 := rfl
  rw [h1, neg_div, ← kurokawa_factor_pred_eq 1 (z / ((n : ℂ) + 1))]

private lemma kurokawaSine_two_eq_tprod_sineTwoFactor (w : ℂ) :
    kurokawaSine 2 w = Complex.exp w * ∏' n : ℕ, sineTwoFactor n w :=
  kurokawaSine_two_eq_tprod w

private lemma multipliable_sineTwoFactor (z : ℂ) :
    Multipliable (fun n : ℕ ↦ sineTwoFactor n z) := by
  have h : (fun n : ℕ ↦ sineTwoFactor n z) =
      fun n : ℕ ↦ (weierstrassFactor 2 (z / ((n : ℂ) + 1)) *
        weierstrassFactor 2 (-z / ((n : ℂ) + 1)) ^ ((-1 : ℤ) ^ (2 - 1))) ^
        ((n + 1) ^ (2 - 1)) :=
    funext fun n ↦ sineTwoFactor_eq_kurokawaTerm n z
  rw [h]
  exact multipliable_kurokawaSine le_rfl z

private lemma differentiableAt_sineTwoFactor {z : ℂ} (n : ℕ)
    (hadd : 1 + z / ((n : ℂ) + 1) ≠ 0) :
    DifferentiableAt ℂ (sineTwoFactor n) z := by
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w / ((n : ℂ) + 1)) z :=
    (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const _)
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w / ((n : ℂ) + 1)) z :=
    (differentiableAt_const (1 : ℂ)).add (differentiableAt_id.div_const _)
  exact ((hnum.div hden hadd).pow (n + 1)).mul (by fun_prop)

private lemma sineTwoFactor_ne_zero {z : ℂ} (n : ℕ)
    (hsub : 1 - z / ((n : ℂ) + 1) ≠ 0) (hadd : 1 + z / ((n : ℂ) + 1) ≠ 0) :
    sineTwoFactor n z ≠ 0 := by
  unfold sineTwoFactor
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hsub hadd)) (Complex.exp_ne_zero _)

private lemma not_mem_integerComplement_iff {z : ℂ} :
    z ∈ integerComplement ↔ ∀ k : ℤ, z ≠ k := by
  simp [mem_integerComplement_iff, eq_comm]

private lemma sineTwoFactor_tail_on_ball {R : ℝ} (hR : 0 < R) :
    ∃ M : ℕ, ∃ u : ℕ → ℝ, Summable u ∧
      (∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖sineTwoFactor (n + M) w - 1‖ ≤ u n) ∧
      (∀ n : ℕ, DifferentiableOn ℂ (fun w ↦ sineTwoFactor (n + M) w) (Metric.ball (0 : ℂ) R)) ∧
      (∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, sineTwoFactor (n + M) w ≠ 0) ∧
      DifferentiableOn ℂ (fun w ↦ ∏' n : ℕ, sineTwoFactor (n + M) w) (Metric.ball (0 : ℂ) R) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R, (∏' n : ℕ, sineTwoFactor (n + M) w) ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R, Summable (fun n : ℕ ↦ logDeriv (sineTwoFactor (n + M)) w) →
        logDeriv (fun v ↦ ∏' n : ℕ, sineTwoFactor (n + M) v) w =
          ∑' n : ℕ, logDeriv (sineTwoFactor (n + M)) w) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  obtain ⟨u₀, hu₀, hbound⟩ := kurokawaTerm_locally_summable le_rfl R hR
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hbound
  set M : ℕ := max N M₀
  let U : Set ℂ := Metric.ball (0 : ℂ) R
  have hU : IsOpen U := Metric.isOpen_ball
  have htail_bound : ∀ n : ℕ, ∀ w ∈ U, ‖sineTwoFactor (n + M) w - 1‖ ≤ u₀ (n + M) := by
    intro n w hw
    rw [sineTwoFactor_eq_kurokawaTerm]
    exact hM₀ (n + M) (Nat.le_trans (le_max_right _ _) (Nat.le_add_left _ _)) w
      (Metric.ball_subset_closedBall hw)
  have hball_ne : ∀ n : ℕ, ∀ w ∈ U,
      1 - w / (((n + M : ℕ) : ℂ) + 1) ≠ 0 ∧ 1 + w / (((n + M : ℕ) : ℂ) + 1) ≠ 0 := by
    intro n w hw
    have hwR : ‖w‖ < R := by simpa [U, Metric.mem_ball, dist_zero_right] using hw
    have hge : R < ((n + M : ℕ) : ℝ) + 1 := by
      have : (N : ℝ) ≤ ((n + M : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.le_succ_of_le (Nat.le_trans (le_max_left _ _) (Nat.le_add_left _ _))
      linarith
    have hd : ((n + M : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    have hnorm_d : ‖((n + M : ℕ) : ℂ) + 1‖ = ((n + M : ℕ) : ℝ) + 1 := by
      have : ((n + M : ℕ) : ℂ) + 1 = (((n + M + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      push_cast; ring
    constructor
    · intro h0
      have heq : w = ((n + M : ℕ) : ℂ) + 1 := by
        have h1 : w / (((n + M : ℕ) : ℂ) + 1) = 1 := (sub_eq_zero.mp h0).symm
        calc w = 1 * (((n + M : ℕ) : ℂ) + 1) := (div_eq_iff hd).mp h1
          _ = ((n + M : ℕ) : ℂ) + 1 := one_mul _
      have hnorm := congrArg (‖·‖) heq
      rw [hnorm_d] at hnorm
      linarith
    · intro h0
      have heq : w = -(((n + M : ℕ) : ℂ) + 1) := by
        have h1 : w / (((n + M : ℕ) : ℂ) + 1) = -1 := by linear_combination h0
        calc w = -1 * (((n + M : ℕ) : ℂ) + 1) := (div_eq_iff hd).mp h1
          _ = -(((n + M : ℕ) : ℂ) + 1) := neg_one_mul _
      have hnorm := congrArg (‖·‖) heq
      rw [norm_neg, hnorm_d] at hnorm
      linarith
  have htail_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w ↦ sineTwoFactor (n + M) w) U :=
    fun n w hw ↦ (differentiableAt_sineTwoFactor (n + M) (hball_ne n w hw).2).differentiableWithinAt
  have htail_ne : ∀ n : ℕ, ∀ w ∈ U, sineTwoFactor (n + M) w ≠ 0 :=
    fun n w hw ↦ sineTwoFactor_ne_zero (n + M) (hball_ne n w hw).1 (hball_ne n w hw).2
  have hu_shift : Summable (fun n : ℕ ↦ u₀ (n + M)) := hu₀.comp_injective (add_left_injective M)
  have hprod : HasProdLocallyUniformlyOn (fun n w ↦ sineTwoFactor (n + M) w)
      (fun w ↦ ∏' n : ℕ, sineTwoFactor (n + M) w) U := by
    refine hasProdLocallyUniformlyOn_of_forall_compact hU fun K hKU hK ↦ ?_
    have hhp := Summable.hasProdUniformlyOn_nat_one_add
      (f := fun n w ↦ sineTwoFactor (n + M) w - 1) hK hu_shift
      (by filter_upwards with n w hw using htail_bound n w (hKU hw))
      (fun n ↦ ((htail_diff n).mono hKU).continuousOn.sub continuousOn_const)
    simpa only [add_sub_cancel] using hhp
  have hprod_diff : DifferentiableOn ℂ (fun w ↦ ∏' n : ℕ, sineTwoFactor (n + M) w) U :=
    hprod.differentiableOn (Eventually.of_forall fun F ↦
      DifferentiableOn.fun_finsetProd fun n _ ↦ htail_diff n) hU
  have hprod_ne : ∀ w ∈ U, (∏' n : ℕ, sineTwoFactor (n + M) w) ≠ 0 := by
    intro w hw h0
    have hsum_w : Summable (fun n : ℕ ↦ ‖sineTwoFactor (n + M) w - 1‖) :=
      Summable.of_norm_bounded (g := fun n ↦ u₀ (n + M)) hu_shift fun n ↦ by
        simpa only [Real.norm_eq_abs, abs_norm] using htail_bound n w hw
    have hnz := tprod_one_add_ne_zero_of_summable
      (fun n ↦ by simpa only [add_sub_cancel] using htail_ne n w hw) hsum_w
    simp only [add_sub_cancel] at hnz
    exact hnz h0
  refine ⟨M, fun n ↦ u₀ (n + M), hu_shift, htail_bound, htail_diff, htail_ne, hprod_diff,
    hprod_ne, fun w hw hlog ↦ logDeriv_tprod_eq_tsum hU hw (fun n ↦ htail_ne n w hw)
      htail_diff hlog ⟨_, hprod⟩ (hprod_ne w hw)⟩

private lemma sineTwoFactor_tprod_split (w : ℂ) (M : ℕ) :
    (∏' n : ℕ, sineTwoFactor n w) =
      (∏ n ∈ Finset.range M, sineTwoFactor n w) * (∏' n : ℕ, sineTwoFactor (n + M) w) := by
  obtain ⟨u, hu, hle⟩ := kurokawaTerm_locally_summable le_rfl (‖w‖ + 1) (by positivity)
  have hw : w ∈ Metric.closedBall (0 : ℂ) (‖w‖ + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith
  have hsum : Summable (fun n : ℕ ↦ ‖sineTwoFactor (n + M) w - 1‖) := by
    refine Summable.of_norm_bounded_eventually (g := fun n ↦ u (n + M))
      ((summable_nat_add_iff M).mpr hu) ?_
    rw [Nat.cofinite_eq_atTop]
    rw [eventually_atTop] at hle ⊢
    obtain ⟨N, hN⟩ := hle
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa only [Real.norm_eq_abs, abs_norm, sineTwoFactor_eq_kurokawaTerm] using
      hN (n + M) (by omega) w hw
  have hm : Multipliable (fun n : ℕ ↦ sineTwoFactor (n + M) w) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum
  exact (hm.prod_mul_tprod_nat_mul' (f := fun n ↦ sineTwoFactor n w) (k := M)).symm

private lemma differentiableAt_kurokawaSine_two_of_ne_nonzero_int {z : ℂ}
    (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k) :
    DifferentiableAt ℂ (kurokawaSine 2) z := by
  obtain ⟨M, _, _, _, _, _, hprod_diff, _, _⟩ :=
    sineTwoFactor_tail_on_ball (R := ‖z‖ + 1) (by positivity)
  have hzU : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp [Metric.mem_ball, dist_zero_right]
  have hfin_add : ∀ n : ℕ, 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro n h0
    have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h1 : z / ((n : ℂ) + 1) = -1 := by linear_combination h0
    exact hz (-(n + 1)) (by omega) (by push_cast; simpa [div_eq_iff hn] using h1)
  have hsplit : kurokawaSine 2 =
      fun w : ℂ ↦ Complex.exp w * ((∏ n ∈ Finset.range M, sineTwoFactor n w) *
        (∏' n : ℕ, sineTwoFactor (n + M) w)) := by
    ext w
    rw [kurokawaSine_two_eq_tprod_sineTwoFactor, sineTwoFactor_tprod_split w M]
  rw [hsplit]
  exact Complex.differentiableAt_exp.mul
    ((DifferentiableAt.fun_finsetProd fun n _ ↦ differentiableAt_sineTwoFactor n (hfin_add n)).mul
      ((hprod_diff z hzU).differentiableAt (Metric.isOpen_ball.mem_nhds hzU)))

private lemma differentiableAt_kurokawaSine_two {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    DifferentiableAt ℂ (kurokawaSine 2) z ∧ kurokawaSine 2 z ≠ 0 ∧
      logDeriv (kurokawaSine 2) z = Real.pi * z * Complex.cot (Real.pi * z) := by
  obtain ⟨M, _, _, _, _, _, hprod_diff, hprod_ne, hprod_log⟩ :=
    sineTwoFactor_tail_on_ball (R := ‖z‖ + 1) (by positivity)
  have hzU : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp [Metric.mem_ball, dist_zero_right]
  have hfin_ne : ∀ n : ℕ, 1 - z / ((n : ℂ) + 1) ≠ 0 ∧ 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro n
    have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    constructor
    · intro h0
      have h1 : z / ((n : ℂ) + 1) = 1 := (sub_eq_zero.mp h0).symm
      exact hz (n + 1) (by push_cast; simpa [div_eq_iff hn] using h1)
    · intro h0
      have h1 : z / ((n : ℂ) + 1) = -1 := by linear_combination h0
      exact hz (-(n + 1)) (by push_cast; simpa [div_eq_iff hn] using h1)
  have hpref_diff : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ n ∈ Finset.range M, sineTwoFactor n w) z :=
    DifferentiableAt.fun_finsetProd fun n _ ↦ differentiableAt_sineTwoFactor n (hfin_ne n).2
  have hpref_ne : (∏ n ∈ Finset.range M, sineTwoFactor n z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ ↦ sineTwoFactor_ne_zero n (hfin_ne n).1 (hfin_ne n).2
  have htail_diff : DifferentiableAt ℂ (fun w ↦ ∏' n : ℕ, sineTwoFactor (n + M) w) z :=
    (hprod_diff z hzU).differentiableAt (Metric.isOpen_ball.mem_nhds hzU)
  have htail_ne : (∏' n : ℕ, sineTwoFactor (n + M) z) ≠ 0 := hprod_ne z hzU
  have hsplit : kurokawaSine 2 =
      fun w : ℂ ↦ Complex.exp w * ((∏ n ∈ Finset.range M, sineTwoFactor n w) *
        (∏' n : ℕ, sineTwoFactor (n + M) w)) := by
    ext w
    rw [kurokawaSine_two_eq_tprod_sineTwoFactor, sineTwoFactor_tprod_split w M]
  refine ⟨differentiableAt_kurokawaSine_two_of_ne_nonzero_int fun k _ ↦ hz k, ?_, ?_⟩
  · rw [hsplit]
    exact mul_ne_zero (Complex.exp_ne_zero z) (mul_ne_zero hpref_ne htail_ne)
  · have hsum_cot : Summable (fun n : ℕ ↦ z * cotTerm z n) :=
      (summable_cotTerm (not_mem_integerComplement_iff.mpr hz)).mul_left z
    have hsum_tail : Summable (fun n : ℕ ↦ logDeriv (sineTwoFactor (n + M)) z) := by
      have h1 : Summable (fun n : ℕ ↦ z * cotTerm z (n + M)) :=
        (summable_nat_add_iff M).mpr hsum_cot
      simpa only [logDeriv_sineTwoFactor hz] using h1
    have hpref_log :
        logDeriv (fun w : ℂ ↦ ∏ n ∈ Finset.range M, sineTwoFactor n w) z =
          ∑ n ∈ Finset.range M, z * cotTerm z n := by
      rw [logDeriv_fun_prod (fun n _ ↦ sineTwoFactor_ne_zero n (hfin_ne n).1 (hfin_ne n).2)
        (fun n _ ↦ differentiableAt_sineTwoFactor n (hfin_ne n).2)]
      exact Finset.sum_congr rfl fun n _ ↦ logDeriv_sineTwoFactor hz n
    have hexp_log : logDeriv Complex.exp z = 1 := by
      rw [logDeriv_apply, Complex.deriv_exp, div_self (Complex.exp_ne_zero z)]
    rw [hsplit, logDeriv_fun_mul (f := Complex.exp)
      (g := fun w ↦ (∏ n ∈ Finset.range M, sineTwoFactor n w) *
        (∏' n : ℕ, sineTwoFactor (n + M) w))
      z (Complex.exp_ne_zero z) (mul_ne_zero hpref_ne htail_ne)
      Complex.differentiableAt_exp (hpref_diff.mul htail_diff),
      logDeriv_fun_mul (f := fun w ↦ ∏ n ∈ Finset.range M, sineTwoFactor n w)
      (g := fun w ↦ ∏' n : ℕ, sineTwoFactor (n + M) w)
      z hpref_ne htail_ne hpref_diff htail_diff,
      hexp_log, hpref_log, hprod_log z hzU hsum_tail]
    simp_rw [logDeriv_sineTwoFactor hz]
    rw [hsum_cot.sum_add_tsum_nat_add M, tsum_mul_left,
      ← cot_series_rep' (not_mem_integerComplement_iff.mpr hz)]
    have hz0 : z ≠ 0 := by simpa using hz 0
    field_simp [hz0]
    ring

/-- Logarithmic derivative of Kurokawa's double sine function:
$\mathcal{S}_2'(z) / \mathcal{S}_2(z) = \pi z \cot(\pi z)$ for $z \notin \mathbb{Z}$. -/
theorem logDeriv_kurokawaSine_two {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    logDeriv (kurokawaSine 2) z = Real.pi * z * Complex.cot (Real.pi * z) :=
  (differentiableAt_kurokawaSine_two hz).2.2

/-- Global identification of Kurokawa's double sine function $\mathcal{S}_2(z)$ with the
Koyama--Kurokawa normalized double sine $S_2(1 - z)$ for all $z \in \mathbb{C}$, including at
zeros and poles (where both sides vanish under Mathlib's totalized division). -/
theorem kurokawaSine_two_eq_normSineTwo (z : ℂ) :
    kurokawaSine 2 z = normSineTwo (1 - z) := by
  by_cases hz_int : ∃ k : ℤ, z = k
  · obtain ⟨k, rfl⟩ := hz_int
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Int.cast_zero, sub_zero, normSineTwo_one, kurokawaSine_two_eq_tprod]
      simp
    · have hnorm0 : normSineTwo (1 - (k : ℂ)) = 0 := by
        rw [normSineTwo_eq_barnesG_ratio, show (2 : ℂ) - (1 - (k : ℂ)) = 1 + (k : ℂ) by ring]
        rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℤ) + k = -(m : ℤ) := ⟨(-(1 + k)).toNat, by omega⟩
          have hm' : (1 : ℂ) + (k : ℂ) = -(m : ℂ) := by
            have := congrArg (Int.cast (R := ℂ)) hm; simpa using this
          rw [hm', (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m, rfl⟩, div_zero]
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℤ) - k = -(m : ℤ) := ⟨(-(1 - k)).toNat, by omega⟩
          have hm' : (1 : ℂ) - (k : ℂ) = -(m : ℂ) := by
            have := congrArg (Int.cast (R := ℂ)) hm; simpa using this
          rw [hm', (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m, rfl⟩, mul_zero, zero_div]
      rw [hnorm0, kurokawaSine_two_eq_tprod_sineTwoFactor, mul_eq_zero]
      right
      rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
        have hm' : (k : ℂ) = -((m : ℂ) + 1) := by
          have := congrArg (Int.cast (R := ℂ)) hm; simpa using this
        have hn : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
        have hfac : sineTwoFactor m k = 0 := by
          unfold sineTwoFactor
          rw [hm', neg_div, div_self hn, add_neg_cancel, div_zero,
            zero_pow (Nat.succ_ne_zero m), zero_mul]
        rw [sineTwoFactor_tprod_split k (m + 1),
          Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) hfac, zero_mul]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
        have hm' : (k : ℂ) = (m : ℂ) + 1 := by
          have := congrArg (Int.cast (R := ℂ)) hm; simpa using this
        have hn : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
        have hfac : sineTwoFactor m k = 0 := by
          unfold sineTwoFactor
          rw [hm', div_self hn, sub_self, zero_div, zero_pow (Nat.succ_ne_zero m), zero_mul]
        rw [sineTwoFactor_tprod_split k (m + 1),
          Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) hfac, zero_mul]
  · push Not at hz_int
    let S : Set ℂ := integerComplement
    have hS_open : IsOpen S := Complex.isClosed_range_intCast.isOpen_compl
    have hS_conn : IsPreconnected S := by
      have hcompl : S = (Set.range (Int.cast : ℤ → ℂ))ᶜ := by
        ext w; simp [S, not_mem_integerComplement_iff, Set.mem_range, eq_comm]
      rw [hcompl]
      exact (Set.countable_range _).isConnected_compl_of_one_lt_rank
        (by simp [Complex.rank_real_complex]) |>.isPreconnected
    have hlog_eq : EqOn (logDeriv (kurokawaSine 2))
        (logDeriv (fun v : ℂ ↦ normSineTwo (1 - v))) S := by
      intro w hw
      have hw_not_int : ∀ k : ℤ, w ≠ k := not_mem_integerComplement_iff.mp hw
      have h1w_not_int : ∀ k : ℤ, 1 - w ≠ k := fun k hk ↦
        hw_not_int (1 - k) (by push_cast; linear_combination -hk)
      rw [logDeriv_kurokawaSine_two hw_not_int,
        logDeriv_fun_comp (f := normSineTwo) (g := fun v : ℂ ↦ 1 - v)
          (differentiableAt_normSineTwo fun k ↦ Or.inl (h1w_not_int k))
          ((differentiableAt_const 1).sub differentiableAt_id),
        logDeriv_normSineTwo h1w_not_int]
      have hdsub : deriv (fun v : ℂ ↦ (1 : ℂ) - v) w = -1 := by simp
      have hcot : Complex.cot ((Real.pi : ℂ) * (1 - w)) = -Complex.cot ((Real.pi : ℂ) * w) := by
        rw [Complex.cot, Complex.cot,
          show (Real.pi : ℂ) * (1 - w) = (Real.pi : ℂ) - (Real.pi : ℂ) * w by ring,
          Complex.sin_pi_sub, Complex.cos_pi_sub, neg_div]
      rw [hdsub, hcot]
      ring
    obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff
      (fun w hw ↦ (differentiableAt_kurokawaSine_two (not_mem_integerComplement_iff.mp hw)).1
        |>.differentiableWithinAt)
      (fun w hw ↦ ((differentiableAt_normSineTwo fun k ↦ Or.inl fun hk ↦ by
          simp only [Pi.sub_apply, id_eq] at hk
          exact not_mem_integerComplement_iff.mp hw (1 - k)
            (by push_cast; linear_combination -hk)).comp w
        ((differentiableAt_const 1).sub differentiableAt_id)).differentiableWithinAt)
      hS_open hS_conn
      (fun w hw ↦ normSineTwo_ne_zero fun k ↦ Or.inl fun hk ↦ by
        simp only [Pi.sub_apply, id_eq] at hk
        exact not_mem_integerComplement_iff.mp hw (1 - k)
          (by push_cast; linear_combination -hk))
      (fun w hw ↦ (differentiableAt_kurokawaSine_two (not_mem_integerComplement_iff.mp hw)).2.1))
      |>.mp hlog_eq
    have hcont0 : ContinuousAt (fun v : ℂ ↦ kurokawaSine 2 v - c * normSineTwo (1 - v)) 0 := by
      have hd1 : DifferentiableAt ℂ (kurokawaSine 2) 0 :=
        differentiableAt_kurokawaSine_two_of_ne_nonzero_int fun k hk0 h0 ↦
          hk0 (Int.cast_eq_zero.mp h0.symm)
      have hd2 : DifferentiableAt ℂ (fun v : ℂ ↦ normSineTwo (1 - v)) 0 :=
        (differentiableAt_normSineTwo fun k ↦ by
          by_cases hk1 : k = 1
          · exact Or.inr hk1
          · left
            intro h
            have hre := congrArg Complex.re h
            simp only [sub_zero, one_re, intCast_re] at hre
            exact hk1 (by exact_mod_cast hre.symm)).comp 0
          ((differentiableAt_const 1).sub differentiableAt_id)
      exact (hd1.sub (hd2.const_mul c)).continuousAt
    have hseq : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp; ring
      rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.tendsto 0).comp ht
    have hseq_S : ∀ n : ℕ, (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) ∈ S := by
      intro n
      rw [not_mem_integerComplement_iff]
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [ofReal_re, intCast_re] at hre
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
      have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
    have hlim0 : Tendsto (fun n : ℕ ↦
        kurokawaSine 2 (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) -
          c * normSineTwo (1 - (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)))) atTop (𝓝 (1 - c)) := by
      have hval0 : kurokawaSine 2 0 - c * normSineTwo (1 - 0) = 1 - c := by
        rw [sub_zero, normSineTwo_one, mul_one, kurokawaSine_two_eq_tprod]
        simp
      rw [← hval0]
      exact hcont0.tendsto.comp hseq
    have hzero_seq : (fun n : ℕ ↦
        kurokawaSine 2 (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) -
          c * normSineTwo (1 - (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)))) = fun _ ↦ 0 := by
      ext n
      have h := hc (hseq_S n)
      simp only [Pi.smul_apply, smul_eq_mul] at h
      exact sub_eq_zero.mpr h
    rw [hzero_seq] at hlim0
    have hc1 : c = 1 := (sub_eq_zero.mp (tendsto_const_nhds_iff.mp hlim0).symm).symm
    have hz_eq := hc (not_mem_integerComplement_iff.mpr hz_int)
    simpa [hc1] using hz_eq

/-- Barnes $G$-function ratio for Kurokawa's double sine function:
$\mathcal{S}_2(z) = (2\pi)^z G(1 - z) / G(1 + z)$ for all $z \in \mathbb{C}$. -/
theorem kurokawaSine_two_eq_barnesG_ratio (z : ℂ) :
    kurokawaSine 2 z =
      (2 * (Real.pi : ℂ)) ^ z * AutomorphicForm.barnesG (1 - z) /
        AutomorphicForm.barnesG (1 + z) := by
  rw [kurokawaSine_two_eq_normSineTwo, normSineTwo_eq_barnesG_ratio,
    show (1 : ℂ) - (1 - z) = z by ring, show (2 : ℂ) - (1 - z) = 1 + z by ring]

/-- Inversion symmetry $\mathcal{S}_2(-z) = \mathcal{S}_2(z)^{-1}$ away from nonzero integers. -/
theorem kurokawaSine_two_neg {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k) :
    kurokawaSine 2 (-z) = (kurokawaSine 2 z)⁻¹ := by
  rw [kurokawaSine_two_eq_normSineTwo, kurokawaSine_two_eq_normSineTwo, sub_neg_eq_add]
  have hs : ∀ k : ℤ, 1 - z ≠ k ∨ k = 1 := by
    intro k
    by_cases hk1 : k = 1
    · exact Or.inr hk1
    · left
      intro h
      exact hz (1 - k) (sub_ne_zero.mpr (Ne.symm hk1)) (by push_cast; linear_combination -h)
  have hmul := normSineTwo_mul_two_sub hs
  rw [show (2 : ℂ) - (1 - z) = 1 + z by ring] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- Exact value $\mathcal{S}_2(1/2) = \sqrt{2}$. -/
theorem kurokawaSine_two_one_half : kurokawaSine 2 (1 / 2) = (Real.sqrt 2 : ℂ) := by
  rw [kurokawaSine_two_eq_normSineTwo, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    normSineTwo_half]

/-! ### Logarithmic derivative of $\mathcal{S}_3$ -/

/-- Logarithmic derivative of Kurokawa's triple sine function:
$\mathcal{S}_3'(z) / \mathcal{S}_3(z) = \pi z^2 \cot(\pi z)$ for $z \notin \mathbb{Z}$. -/
theorem logDeriv_kurokawaSine_three {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    logDeriv (kurokawaSine 3) z = Real.pi * z ^ 2 * Complex.cot (Real.pi * z) := by
  have heq : kurokawaSine 3 =
      fun w : ℂ ↦ Complex.exp (w ^ 2 / 2) * ∏' n : ℕ, sineThreeFactor n w := by
    ext w
    rw [kurokawaSine_three_eq_tprod w]
    rfl
  have hf_diff : ∀ n : ℕ, Differentiable ℂ (sineThreeFactor n) := by
    intro n
    rw [funext (sineThreeFactor_eq_weierstrass n)]
    exact differentiable_kurokawaTerm_of_odd (r := 3) (by decide) n
  have hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ n in atTop, ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖sineThreeFactor n w - 1‖ ≤ u n := by
    intro R hR
    obtain ⟨u, hu, hle⟩ := kurokawaTerm_locally_summable (r := 3) (by decide) R hR
    refine ⟨u, hu, ?_⟩
    filter_upwards [hle] with n hn w hw
    rw [sineThreeFactor_eq_weierstrass]
    exact hn w hw
  have hne : ∀ n : ℕ, sineThreeFactor n z ≠ 0 := by
    intro n
    dsimp [sineThreeFactor]
    refine mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ ?_)
    intro h0
    have hn : ((n : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_add_one_ne_zero n)
    have hsq : z ^ 2 = ((n : ℂ) + 1) ^ 2 := by
      have h1 : z ^ 2 / ((n : ℂ) + 1) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
      simpa [div_eq_iff hn] using h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · exact hz (n + 1) (by push_cast; exact h1)
    · exact hz (-(n + 1)) (by push_cast; linear_combination h2)
  have hnz_tprod : (∏' n : ℕ, sineThreeFactor n z) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (AutomorphicForm.tprod_eq_zero_iff_of_locally_summable hbound z).mp h0
    exact hne n hn
  have hlog_fac : ∀ n : ℕ, logDeriv (sineThreeFactor n) z = z ^ 2 * cotTerm z n := by
    intro n
    have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have hbase_ne : 1 - z ^ 2 / ((n : ℂ) + 1) ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 = ((n : ℂ) + 1) ^ 2 := by
        have h1 : z ^ 2 / ((n : ℂ) + 1) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        simpa [div_eq_iff (pow_ne_zero 2 hn)] using h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · exact hz (n + 1) (by push_cast; exact h1)
      · exact hz (-(n + 1)) (by push_cast; linear_combination h2)
    have hbase_diff : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w ^ 2 / ((n : ℂ) + 1) ^ 2) z :=
      (differentiableAt_const 1).sub ((differentiableAt_id.pow 2).div_const _)
    change logDeriv (fun w ↦ Complex.exp (w ^ 2) *
      (1 - w ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2)) z = _
    rw [logDeriv_fun_mul (f := fun w ↦ Complex.exp (w ^ 2))
      (g := fun w ↦ (1 - w ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2))
      z (Complex.exp_ne_zero _) (pow_ne_zero _ hbase_ne) (by fun_prop) (hbase_diff.pow _),
      logDeriv_fun_pow hbase_diff ((n + 1) ^ 2)]
    have h1 : logDeriv (fun w : ℂ ↦ Complex.exp (w ^ 2)) z = 2 * z := by
      rw [logDeriv_apply]
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2))
          (Complex.exp (z ^ 2) * (2 * z)) z := by
        simpa using ((hasDerivAt_pow 2 z).cexp)
      rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have h2 : logDeriv (fun w : ℂ ↦ 1 - w ^ 2 / ((n : ℂ) + 1) ^ 2) z =
        (-2 * z / ((n : ℂ) + 1) ^ 2) / (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) := by
      rw [logDeriv_apply]
      have hd_base : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2 / ((n : ℂ) + 1) ^ 2)
          (-2 * z / ((n : ℂ) + 1) ^ 2) z := by
        have h := ((hasDerivAt_const z (1 : ℂ)).sub
          ((hasDerivAt_pow 2 z).div_const (((n : ℂ) + 1) ^ 2)))
        convert h using 1
        ring
      rw [hd_base.deriv]
    rw [h1, h2, cotTerm]
    have hz_sub : z - ((n : ℂ) + 1) ≠ 0 := fun h ↦
      hz (n + 1) (by push_cast; linear_combination h)
    have hz_add : z + ((n : ℂ) + 1) ≠ 0 := fun h ↦
      hz (-(n + 1)) (by push_cast; linear_combination h)
    have hdiff_ne : ((n : ℂ) + 1) ^ 2 - z ^ 2 ≠ 0 := by
      intro h0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0).symm with h1' | h2'
      · exact hz_sub (sub_eq_zero.mpr h1')
      · exact hz_add (add_eq_zero_iff_eq_neg.mpr h2')
    push_cast
    field_simp [hn, hbase_ne, hz_sub, hz_add, hdiff_ne]
    ring
  have hsum_cot : Summable (fun n : ℕ ↦ z ^ 2 * cotTerm z n) :=
    (summable_cotTerm (not_mem_integerComplement_iff.mpr hz)).mul_left (z ^ 2)
  have hsum_log : Summable (fun n : ℕ ↦ logDeriv (sineThreeFactor n) z) := by
    simpa only [hlog_fac] using hsum_cot
  have hdiff_tprod : DifferentiableAt ℂ (fun w ↦ ∏' n : ℕ, sineThreeFactor n w) z :=
    (AutomorphicForm.differentiable_tprod_of_locally_summable hf_diff hbound) z
  have hpref_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (w ^ 2 / 2)) z := by fun_prop
  have hpref_log : logDeriv (fun w : ℂ ↦ Complex.exp (w ^ 2 / 2)) z = z := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 / 2))
        (Complex.exp (z ^ 2 / 2) * z) z := by
      have h := ((hasDerivAt_pow 2 z).div_const (2 : ℂ)).cexp
      convert h using 1
      ring
    rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [heq, logDeriv_fun_mul (f := fun w ↦ Complex.exp (w ^ 2 / 2))
    (g := fun w ↦ ∏' n : ℕ, sineThreeFactor n w)
    z (Complex.exp_ne_zero _) hnz_tprod hpref_diff hdiff_tprod,
    hpref_log, AutomorphicForm.logDeriv_tprod_of_locally_summable hf_diff hbound hne hsum_log]
  simp_rw [hlog_fac]
  rw [tsum_mul_left, ← cot_series_rep' (not_mem_integerComplement_iff.mpr hz)]
  have hz0 : z ≠ 0 := by simpa using hz 0
  field_simp [hz0]
  ring

end Complex
