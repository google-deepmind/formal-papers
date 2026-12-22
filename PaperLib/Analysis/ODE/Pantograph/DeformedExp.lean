module

public import PaperLib.Analysis.Complex.HadamardOrderTwo

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Mahler's Deformed Exponential Function

Formalizes Mahler's deformed exponential function (also known as the Tschakaloff function or
pantograph exponential) over `ℂ` and `ℝ`, establishing its absolute convergence for `‖p‖ ≤ 1`,
real-to-complex cast compatibility, boundary values at `z = 0` and `p ∈ {0, 1, -1}`, entirety,
$C^\infty$ smoothness, joint continuity in `(p, z)`, positivity and strict monotonicity on `[0, ∞)`,
the pantograph differential equation `f_p'(z) = f_p(p z)` and its scaled / arbitrary-order
iterated versions `d^n / dx^n f_a(b x) = a ^ n.choose 2 * b ^ n * f_a(a ^ n * b * x)`, growth
order `≤ 1` for `‖p‖ ≤ 1`, growth order `0` for `‖p‖ < 1`, Levin's Taylor-coefficient order
limit for `0 < p < 1`, and sharpness `growthOrder (f₁) = 1`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Pantograph.deformedExp`, `PaperLib.Pantograph.deformedExp_def`: Mahler's complex
  deformed exponential `∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j`.
* `PaperLib.Pantograph.realDeformedExp`, `PaperLib.Pantograph.realDeformedExp_def`: Mahler's real
  deformed exponential `∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j`.
* `PaperLib.Pantograph.deformedExpSeries`, `PaperLib.Pantograph.deformedExpSeries_def`: formal
  multilinear power series at the origin for `deformedExp p`.
* `PaperLib.Pantograph.realDeformedExpSeries`, `PaperLib.Pantograph.realDeformedExpSeries_def`:
  formal multilinear power series at the origin for `realDeformedExp p`.

## Main results

* `PaperLib.Pantograph.summable_norm_deformedExp_term`,
  `PaperLib.Pantograph.summable_deformedExp_term`, `PaperLib.Pantograph.hasSum_deformedExp_term`,
  `PaperLib.Pantograph.summable_abs_realDeformedExp_term`,
  `PaperLib.Pantograph.summable_norm_realDeformedExp_term`,
  `PaperLib.Pantograph.summable_realDeformedExp_term`,
  `PaperLib.Pantograph.hasSum_realDeformedExp_term`: absolute summability and `HasSum` lemmas.
* `PaperLib.Pantograph.ofReal_realDeformedExp`, `PaperLib.Pantograph.realDeformedExp_eq_re_complex`,
  `PaperLib.Pantograph.deformedExp_zero_right`, `PaperLib.Pantograph.realDeformedExp_zero_right`,
  `PaperLib.Pantograph.deformedExp_zero_left`, `PaperLib.Pantograph.realDeformedExp_zero_left`,
  `PaperLib.Pantograph.deformedExp_one_left`, `PaperLib.Pantograph.realDeformedExp_one_left`,
  `PaperLib.Pantograph.deformedExp_neg_one_left`,
  `PaperLib.Pantograph.realDeformedExp_neg_one_left`: real-complex compatibility and special
  values at `z = 0` and `p ∈ {0, 1, -1}`.
* `PaperLib.Pantograph.one_le_realDeformedExp`, `PaperLib.Pantograph.realDeformedExp_pos_of_nonneg`,
  `PaperLib.Pantograph.strictMonoOn_realDeformedExp_nonneg`: lower bound `1 ≤ realDeformedExp p x`,
  strict positivity, and strict monotonicity on `[0, ∞)` for `0 ≤ p ≤ 1`.
* `PaperLib.Pantograph.hasFPowerSeriesOnBall_deformedExp`,
  `PaperLib.Pantograph.hasFPowerSeriesAt_deformedExp`, `PaperLib.Pantograph.analyticAt_deformedExp`,
  `PaperLib.Pantograph.analyticOnNhd_deformedExp`, `PaperLib.Pantograph.differentiable_deformedExp`,
  `PaperLib.Pantograph.continuous_deformedExp`,
  `PaperLib.Pantograph.continuousOn_deformedExp_prod` (and real counterparts including
  `PaperLib.Pantograph.contDiff_realDeformedExp`): entirety, $C^\infty$ smoothness, and joint
  continuity.
* `PaperLib.Pantograph.hasDerivAt_deformedExp`, `PaperLib.Pantograph.deriv_deformedExp`,
  `PaperLib.Pantograph.hasDerivAt_deformedExp_mul`, `PaperLib.Pantograph.deriv_deformedExp_mul`,
  `PaperLib.Pantograph.iteratedDeriv_deformedExp`,
  `PaperLib.Pantograph.iteratedDeriv_deformedExp_zero` (and real counterparts): pantograph
  differential identities of all orders.
* `PaperLib.Pantograph.norm_deformedExp_le_exp`, `PaperLib.Pantograph.orderLE_one_deformedExp`,
  `PaperLib.Pantograph.isBigO_deformedExp_exp_rpow`, `PaperLib.Pantograph.orderLE_zero_deformedExp`,
  `PaperLib.Pantograph.growthOrder_deformedExp_eq_zero`,
  `PaperLib.Pantograph.tendsto_levin_coeff_order_deformedExp`,
  `PaperLib.Pantograph.growthOrder_deformedExp_one`: exponential norm bound, growth order `≤ 1`
  for `‖p‖ ≤ 1`, growth order `0` for `‖p‖ < 1`, Levin's coefficient order limit, and sharpness
  at `p = 1`.

## References

* K. Mahler, "On a Special Functional Equation", *J. London Math. Soc.* s1-15 (1940), 115–123,
  DOI `10.1112/jlms/s1-15.2.115`.
* L. Tschakaloff, "Über eine Darstellung des Newtonschen Differenzenquotienten und ihre
  Anwendungen", *Godishnik Sofiĭsk. Univ. Fiz.-Mat. Fak.* 32 (1936), 377–405.
* L. Fox, D. F. Mayers, J. R. Ockendon, and A. B. Tayler, "On a Functional Differential
  Equation", *IMA J. Appl. Math.* 8 (1971), 271–307, DOI `10.1093/imamat/8.3.271`.
* T. Kato and J. B. McLeod, "The functional-differential equation `y'(x) = ay(λx) + by(x)`",
  *Bull. Amer. Math. Soc.* 77 (1971), 891–938, DOI `10.1090/s0002-9904-1971-12805-7`.
* G. R. Morris, A. Feldstein, and E. W. Bowen, "The Phragmén–Lindelöf principle and a class of
  functional differential equations", in *Ordinary Differential Equations* (1972), 513–540.
* A. Iserles, "On the generalized pantograph functional-differential equation",
  *European J. Appl. Math.* 4 (1993), 1–38, DOI `10.1017/s0956792500000966`.
* G. Derfel and A. Iserles, "The Pantograph Equation in the Complex Plane",
  *J. Math. Anal. Appl.* 213 (1997), 117–132, DOI `10.1006/jmaa.1997.5483`.
* Asaf Shapira, Mykhaylo Tyomkyn, *Quasirandom Graphs and the Pantograph Equation*,
  arXiv:2101.08173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Bornology Metric Set Topology Asymptotics
open scoped BigOperators ContDiff Nat NNReal ENNReal

namespace PaperLib.Pantograph

/-! ### 1. Mahler's deformed exponential and summability -/

/-- Mahler's deformed exponential function over `ℂ`, defined by the power series
`∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j`. -/
noncomputable def deformedExp (p z : ℂ) : ℂ :=
  ∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j

/-- Mahler's deformed exponential function over `ℝ`, defined by the power series
`∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j`. -/
noncomputable def realDeformedExp (p x : ℝ) : ℝ :=
  ∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j

/-- Definitional unfolding of `PaperLib.Pantograph.deformedExp`. -/
theorem deformedExp_def (p z : ℂ) :
    deformedExp p z = ∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j := by
  rfl

/-- Definitional unfolding of `PaperLib.Pantograph.realDeformedExp`. -/
theorem realDeformedExp_def (p x : ℝ) :
    realDeformedExp p x = ∑' j : ℕ, p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j := by
  rfl

private lemma norm_deformedExp_term_le {p z : ℂ} (hp : ‖p‖ ≤ 1) (j : ℕ) :
    ‖p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j‖ ≤ ‖z‖ ^ j / (j.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, div_mul_eq_mul_div]
  gcongr
  calc
    ‖p‖ ^ j.choose 2 * ‖z‖ ^ j ≤ 1 * ‖z‖ ^ j := by
      gcongr
      exact pow_le_one₀ (norm_nonneg p) hp
    _ = ‖z‖ ^ j := one_mul _

/-- For `‖p‖ ≤ 1` and every `z : ℂ`, the series of norms of the Taylor terms of
`deformedExp p z` is summable. -/
theorem summable_norm_deformedExp_term {p : ℂ} (hp : ‖p‖ ≤ 1) (z : ℂ) :
    Summable (fun j : ℕ ↦ ‖p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_deformedExp_term_le hp) (Real.summable_pow_div_factorial ‖z‖)

/-- For `‖p‖ ≤ 1` and every `z : ℂ`, the series defining `deformedExp p z` is summable. -/
theorem summable_deformedExp_term {p : ℂ} (hp : ‖p‖ ≤ 1) (z : ℂ) :
    Summable (fun j : ℕ ↦ p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j) :=
  (summable_norm_deformedExp_term hp z).of_norm

/-- For `‖p‖ ≤ 1` and every `z : ℂ`, the defining series of `deformedExp p z` has sum
`deformedExp p z`. -/
theorem hasSum_deformedExp_term {p : ℂ} (hp : ‖p‖ ≤ 1) (z : ℂ) :
    HasSum (fun j : ℕ ↦ p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j) (deformedExp p z) :=
  (summable_deformedExp_term hp z).hasSum

/-- For `|p| ≤ 1` and every `x : ℝ`, the series of absolute values of the Taylor terms of
`realDeformedExp p x` is summable. -/
theorem summable_abs_realDeformedExp_term {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    Summable (fun j : ℕ ↦ |p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    (Real.summable_pow_div_factorial |x|)
  rw [abs_mul, abs_div, abs_pow, abs_pow,
    abs_of_nonneg (a := (j.factorial : ℝ)) (Nat.cast_nonneg _), div_mul_eq_mul_div]
  gcongr
  calc
    |p| ^ j.choose 2 * |x| ^ j ≤ 1 * |x| ^ j := by
      gcongr
      exact pow_le_one₀ (abs_nonneg p) hp
    _ = |x| ^ j := one_mul _

/-- For `|p| ≤ 1` and every `x : ℝ`, the series of norms of the Taylor terms of
`realDeformedExp p x` is summable. -/
theorem summable_norm_realDeformedExp_term {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    Summable (fun j : ℕ ↦ ‖p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j‖) := by
  simpa only [Real.norm_eq_abs] using summable_abs_realDeformedExp_term hp x

/-- For `|p| ≤ 1` and every `x : ℝ`, the series defining `realDeformedExp p x` is summable. -/
theorem summable_realDeformedExp_term {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    Summable (fun j : ℕ ↦ p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j) :=
  (summable_abs_realDeformedExp_term hp x).of_abs

/-- For `|p| ≤ 1` and every `x : ℝ`, the defining series of `realDeformedExp p x` has sum
`realDeformedExp p x`. -/
theorem hasSum_realDeformedExp_term {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    HasSum (fun j : ℕ ↦ p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j) (realDeformedExp p x) :=
  (summable_realDeformedExp_term hp x).hasSum

/-- Casting `realDeformedExp p x` to `ℂ` agrees unconditionally with `deformedExp p x`. -/
@[simp, grind =]
theorem ofReal_realDeformedExp (p x : ℝ) :
    ((realDeformedExp p x : ℝ) : ℂ) = deformedExp (p : ℂ) (x : ℂ) := by
  rw [realDeformedExp_def, deformedExp_def, Complex.ofReal_tsum]
  refine tsum_congr fun j ↦ ?_
  push_cast
  rfl

/-- Real-part compatibility `realDeformedExp p x = (deformedExp (p : ℂ) (x : ℂ)).re`. -/
theorem realDeformedExp_eq_re_complex (p x : ℝ) :
    realDeformedExp p x = (deformedExp (p : ℂ) (x : ℂ)).re := by
  rw [← ofReal_realDeformedExp, Complex.ofReal_re]

/-- At `z = 0`, Mahler's complex deformed exponential takes the value `1`. -/
@[simp, grind =]
theorem deformedExp_zero_right (p : ℂ) : deformedExp p 0 = 1 := by
  rw [deformedExp_def, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

/-- At `x = 0`, Mahler's real deformed exponential takes the value `1`. -/
@[simp, grind =]
theorem realDeformedExp_zero_right (p : ℝ) : realDeformedExp p 0 = 1 := by
  rw [← Complex.ofReal_inj, ofReal_realDeformedExp, Complex.ofReal_zero,
    deformedExp_zero_right, Complex.ofReal_one]

/-- At `p = 0`, Mahler's complex deformed exponential reduces to the affine function `1 + z`. -/
@[simp, grind =]
theorem deformedExp_zero_left (z : ℂ) : deformedExp 0 z = 1 + z := by
  rw [deformedExp_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj2 : 2 ≤ j := by omega
    have hchoose : j.choose 2 ≠ 0 := (Nat.choose_pos hj2).ne'
    simp [zero_pow hchoose]

/-- At `p = 0`, Mahler's real deformed exponential reduces to `1 + x`. -/
@[simp, grind =]
theorem realDeformedExp_zero_left (x : ℝ) : realDeformedExp 0 x = 1 + x := by
  rw [← Complex.ofReal_inj, ofReal_realDeformedExp]
  simp

/-- At `p = 1`, Mahler's complex deformed exponential equals `Complex.exp`. -/
@[simp, grind =]
theorem deformedExp_one_left (z : ℂ) : deformedExp 1 z = Complex.exp z := by
  rw [deformedExp_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun j ↦ ?_
  rw [one_pow, div_mul_eq_mul_div, one_mul]

/-- At `p = 1`, Mahler's real deformed exponential equals `Real.exp`. -/
@[simp, grind =]
theorem realDeformedExp_one_left (x : ℝ) : realDeformedExp 1 x = Real.exp x := by
  rw [← Complex.ofReal_inj, ofReal_realDeformedExp]
  simp

private lemma neg_one_pow_two_mul_choose_two (k : ℕ) :
    (-1 : ℂ) ^ (2 * k).choose 2 = (-1 : ℂ) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, mul_assoc,
      Nat.mul_div_cancel_left _ zero_lt_two, mul_comm, pow_mul, Odd.neg_one_pow ⟨m, rfl⟩]

private lemma neg_one_pow_two_mul_add_one_choose_two (k : ℕ) :
    (-1 : ℂ) ^ (2 * k + 1).choose 2 = (-1 : ℂ) ^ k := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, ← mul_assoc, mul_comm (2 * k + 1) 2,
    mul_assoc 2 (2 * k + 1) k, Nat.mul_div_cancel_left _ zero_lt_two, pow_mul,
    Odd.neg_one_pow ⟨k, rfl⟩]

/-- At `p = -1`, Mahler's complex deformed exponential equals `Complex.cos z + Complex.sin z`. -/
theorem deformedExp_neg_one_left (z : ℂ) :
    deformedExp (-1) z = Complex.cos z + Complex.sin z := by
  have heven : HasSum (fun k : ℕ ↦
      (-1 : ℂ) ^ (2 * k).choose 2 / ((2 * k).factorial : ℂ) * z ^ (2 * k)) (Complex.cos z) := by
    refine (Complex.hasSum_cos z).congr_fun fun k ↦ ?_
    rw [neg_one_pow_two_mul_choose_two, div_mul_eq_mul_div]
  have hodd : HasSum (fun k : ℕ ↦
      (-1 : ℂ) ^ (2 * k + 1).choose 2 / ((2 * k + 1).factorial : ℂ) * z ^ (2 * k + 1))
      (Complex.sin z) := by
    refine (Complex.hasSum_sin z).congr_fun fun k ↦ ?_
    rw [neg_one_pow_two_mul_add_one_choose_two, div_mul_eq_mul_div]
  rw [deformedExp_def]
  exact (HasSum.even_add_odd heven hodd).tsum_eq

/-- At `p = -1`, Mahler's real deformed exponential equals `Real.cos x + Real.sin x`. -/
theorem realDeformedExp_neg_one_left (x : ℝ) :
    realDeformedExp (-1) x = Real.cos x + Real.sin x := by
  apply Complex.ofReal_injective
  rw [ofReal_realDeformedExp, Complex.ofReal_neg, Complex.ofReal_one, deformedExp_neg_one_left,
    Complex.ofReal_add, Complex.ofReal_cos, Complex.ofReal_sin]

/-- For `0 ≤ p ≤ 1` and `x ≥ 0`, Mahler's real deformed exponential satisfies
`1 ≤ realDeformedExp p x`. -/
theorem one_le_realDeformedExp {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    1 ≤ realDeformedExp p x := by
  have habs : |p| ≤ 1 := abs_le.mpr ⟨by linarith, hp1⟩
  rw [realDeformedExp_def]
  have h0 : (1 : ℝ) = p ^ Nat.choose 0 2 / (Nat.factorial 0 : ℝ) * x ^ 0 := by simp
  rw [h0]
  exact Summable.le_tsum (summable_realDeformedExp_term habs x) 0 fun j _ ↦ by positivity

/-- For `0 ≤ p ≤ 1` and `x ≥ 0`, Mahler's real deformed exponential is strictly positive. -/
theorem realDeformedExp_pos_of_nonneg {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    0 < realDeformedExp p x :=
  lt_of_lt_of_le zero_lt_one (one_le_realDeformedExp hp0 hp1 hx)

/-- For `0 ≤ p ≤ 1`, `x ↦ realDeformedExp p x` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_realDeformedExp_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    StrictMonoOn (realDeformedExp p) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have habs : |p| ≤ 1 := abs_le.mpr ⟨by linarith, hp1⟩
  rw [realDeformedExp_def, realDeformedExp_def]
  refine (summable_realDeformedExp_term habs x).tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_
    (summable_realDeformedExp_term habs y)
  · have hpow : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx0 hxy.le n
    gcongr
  · simpa using hxy

/-! ### 2. Entirety, analyticity, smoothness, and joint continuity -/

/-- The formal multilinear power series at the origin whose `j`-th scalar coefficient is
`p ^ j.choose 2 / (j.factorial : ℂ)`. -/
noncomputable def deformedExpSeries (p : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun j ↦ p ^ j.choose 2 / (j.factorial : ℂ))

/-- Definitional unfolding of `PaperLib.Pantograph.deformedExpSeries`. -/
theorem deformedExpSeries_def (p : ℂ) :
    deformedExpSeries p =
      FormalMultilinearSeries.ofScalars ℂ (fun j ↦ p ^ j.choose 2 / (j.factorial : ℂ)) := by
  rfl

/-- The real formal multilinear power series at the origin whose `j`-th scalar coefficient is
`p ^ j.choose 2 / (j.factorial : ℝ)`. -/
noncomputable def realDeformedExpSeries (p : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun j ↦ p ^ j.choose 2 / (j.factorial : ℝ))

/-- Definitional unfolding of `PaperLib.Pantograph.realDeformedExpSeries`. -/
theorem realDeformedExpSeries_def (p : ℝ) :
    realDeformedExpSeries p =
      FormalMultilinearSeries.ofScalars ℝ (fun j ↦ p ^ j.choose 2 / (j.factorial : ℝ)) := by
  rfl

private lemma radius_deformedExpSeries_eq_top {p : ℂ} (hp : ‖p‖ ≤ 1) :
    (deformedExpSeries p).radius = (∞ : ℝ≥0∞) := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (Real.summable_pow_div_factorial (r : ℝ))
  rw [deformedExpSeries_def, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow,
    Complex.norm_natCast, div_mul_eq_mul_div]
  gcongr
  calc
    ‖p‖ ^ j.choose 2 * (r : ℝ) ^ j ≤ 1 * (r : ℝ) ^ j := by
      gcongr
      exact pow_le_one₀ (norm_nonneg p) hp
    _ = (r : ℝ) ^ j := one_mul _

/-- For `‖p‖ ≤ 1`, `deformedExp p` is represented on the whole complex plane (radius `∞`) by
`deformedExpSeries p` centered at `0`. -/
theorem hasFPowerSeriesOnBall_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) :
    HasFPowerSeriesOnBall (deformedExp p) (deformedExpSeries p) 0 (∞ : ℝ≥0∞) := by
  have hrad : (deformedExpSeries p).radius = (∞ : ℝ≥0∞) := radius_deformedExpSeries_eq_top hp
  have hball := (deformedExpSeries p).hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.coe_lt_top)
  rw [hrad] at hball
  refine hball.congr fun z _ ↦ ?_
  rw [deformedExp_def, deformedExpSeries_def, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [smul_eq_mul]

/-- For `‖p‖ ≤ 1`, `deformedExp p` admits `deformedExpSeries p` as its formal power series at
`0`. -/
theorem hasFPowerSeriesAt_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) :
    HasFPowerSeriesAt (deformedExp p) (deformedExpSeries p) 0 :=
  ⟨(∞ : ℝ≥0∞), hasFPowerSeriesOnBall_deformedExp hp⟩

/-- For `‖p‖ ≤ 1`, `deformedExp p` is complex-analytic at every point `z : ℂ`. -/
theorem analyticAt_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) (z : ℂ) :
    AnalyticAt ℂ (deformedExp p) z :=
  (hasFPowerSeriesOnBall_deformedExp hp).analyticAt_of_mem (by simp)

/-- For `‖p‖ ≤ 1`, `deformedExp p` is complex-analytic on a neighborhood of every point in `ℂ`. -/
theorem analyticOnNhd_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) :
    AnalyticOnNhd ℂ (deformedExp p) Set.univ :=
  fun z _ ↦ analyticAt_deformedExp hp z

/-- For `‖p‖ ≤ 1`, Mahler's complex deformed exponential `deformedExp p` is entire. -/
theorem differentiable_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) :
    Differentiable ℂ (deformedExp p) :=
  fun z ↦ (analyticAt_deformedExp hp z).differentiableAt

/-- For `‖p‖ ≤ 1`, `deformedExp p` is continuous on `ℂ`. -/
theorem continuous_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) :
    Continuous (deformedExp p) :=
  (differentiable_deformedExp hp).continuous

/-- Joint continuity of `(p, z) ↦ deformedExp p z` on `closedBall 0 1 ×ˢ Set.univ`. -/
theorem continuousOn_deformedExp_prod :
    ContinuousOn (fun q : ℂ × ℂ ↦ deformedExp q.1 q.2)
      (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.univ) := by
  intro ⟨r₀, z₀⟩ hp₀
  let R : ℝ := ‖z₀‖ + 1
  let S : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) R
  have hunif : TendstoUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ × ℂ) ↦
        ∑ j ∈ s, q.1 ^ j.choose 2 / (j.factorial : ℂ) * q.2 ^ j)
      (fun q : ℂ × ℂ ↦ deformedExp q.1 q.2) atTop S := by
    refine tendstoUniformlyOn_tsum (Real.summable_pow_div_factorial R) fun j q hq ↦ ?_
    have hr : ‖q.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
    have hz : ‖q.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2
    exact (norm_deformedExp_term_le hr j).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz j) (Nat.cast_nonneg _))
  have hcontS : ContinuousOn (fun q : ℂ × ℂ ↦ deformedExp q.1 q.2) S :=
    hunif.continuousOn (.of_forall fun _ ↦ Continuous.continuousOn <| by fun_prop)
  have hsub : S ∈ 𝓝[Metric.closedBall (0 : ℂ) 1 ×ˢ Set.univ] (r₀, z₀) := by
    have hball : Metric.ball z₀ 1 ⊆ Metric.closedBall (0 : ℂ) R := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz' : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := by linarith
        _ = R := by simp [R, add_comm]
    refine Filter.mem_of_superset ?_ (Set.prod_mono_right hball)
    have hopen : IsOpen ((Set.univ : Set ℂ) ×ˢ Metric.ball z₀ 1) :=
      isOpen_univ.prod Metric.isOpen_ball
    rw [mem_nhdsWithin]
    refine ⟨Set.univ ×ˢ Metric.ball z₀ 1, hopen, ⟨mem_univ _, Metric.mem_ball_self zero_lt_one⟩,
      ?_⟩
    rintro ⟨r, z⟩ ⟨⟨_, hz⟩, ⟨hr, _⟩⟩
    exact ⟨hr, hz⟩
  exact (hcontS (r₀, z₀) ⟨hp₀.1, by simp [R]⟩).mono_of_mem_nhdsWithin hsub

private lemma radius_realDeformedExpSeries_eq_top {p : ℝ} (hp : |p| ≤ 1) :
    (realDeformedExpSeries p).radius = (∞ : ℝ≥0∞) := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (Real.summable_pow_div_factorial (r : ℝ))
  rw [realDeformedExpSeries_def, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
    abs_div, abs_pow, abs_of_nonneg (a := (j.factorial : ℝ)) (Nat.cast_nonneg _),
    div_mul_eq_mul_div]
  gcongr
  calc
    |p| ^ j.choose 2 * (r : ℝ) ^ j ≤ 1 * (r : ℝ) ^ j := by
      gcongr
      exact pow_le_one₀ (abs_nonneg p) hp
    _ = (r : ℝ) ^ j := one_mul _

/-- For `|p| ≤ 1`, `realDeformedExp p` is represented on all of `ℝ` (radius `∞`) by
`realDeformedExpSeries p` centered at `0`. -/
theorem hasFPowerSeriesOnBall_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) :
    HasFPowerSeriesOnBall (realDeformedExp p) (realDeformedExpSeries p) 0 (∞ : ℝ≥0∞) := by
  have hrad : (realDeformedExpSeries p).radius = (∞ : ℝ≥0∞) :=
    radius_realDeformedExpSeries_eq_top hp
  have hball := (realDeformedExpSeries p).hasFPowerSeriesOnBall
    (by rw [hrad]; exact ENNReal.coe_lt_top)
  rw [hrad] at hball
  refine hball.congr fun x _ ↦ ?_
  rw [realDeformedExp_def, realDeformedExpSeries_def, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [smul_eq_mul]

/-- For `|p| ≤ 1`, `realDeformedExp p` admits `realDeformedExpSeries p` as its formal power series
at `0`. -/
theorem hasFPowerSeriesAt_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) :
    HasFPowerSeriesAt (realDeformedExp p) (realDeformedExpSeries p) 0 :=
  ⟨(∞ : ℝ≥0∞), hasFPowerSeriesOnBall_realDeformedExp hp⟩

/-- For `|p| ≤ 1`, `realDeformedExp p` is real-analytic at every point `x : ℝ`. -/
theorem analyticAt_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    AnalyticAt ℝ (realDeformedExp p) x :=
  (hasFPowerSeriesOnBall_realDeformedExp hp).analyticAt_of_mem (by simp)

/-- For `|p| ≤ 1`, `realDeformedExp p` is real-analytic on `Set.univ`. -/
theorem analyticOnNhd_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) :
    AnalyticOnNhd ℝ (realDeformedExp p) Set.univ :=
  fun x _ ↦ analyticAt_realDeformedExp hp x

/-- For `|p| ≤ 1`, `realDeformedExp p` is $C^\infty$-smooth on `ℝ`. -/
theorem contDiff_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) :
    ContDiff ℝ ∞ (realDeformedExp p) :=
  (analyticOnNhd_realDeformedExp hp).contDiff

/-- Joint continuity of `(p, x) ↦ realDeformedExp p x` on `Set.Icc (-1) 1 ×ˢ Set.univ`. -/
theorem continuousOn_realDeformedExp_prod :
    ContinuousOn (fun q : ℝ × ℝ ↦ realDeformedExp q.1 q.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) := by
  have hcomp : (fun q : ℝ × ℝ ↦ realDeformedExp q.1 q.2) =
      fun q : ℝ × ℝ ↦ (deformedExp (q.1 : ℂ) (q.2 : ℂ)).re := by
    ext ⟨r, x⟩
    exact realDeformedExp_eq_re_complex r x
  rw [hcomp]
  refine Complex.continuous_re.comp_continuousOn ?_
  refine continuousOn_deformedExp_prod.comp
    (Complex.continuous_ofReal.prodMap Complex.continuous_ofReal).continuousOn ?_
  rintro ⟨r, x⟩ ⟨hr, _⟩
  refine ⟨?_, mem_univ _⟩
  dsimp only [Prod.map]
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr hr

/-! ### 3. Pantograph differential identities of all orders -/

private lemma choose_succ_two (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- For `‖p‖ ≤ 1` and every `z : ℂ`, `deformedExp p` has complex derivative
`deformedExp p (p * z)` at `z`. -/
theorem hasDerivAt_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) (z : ℂ) :
    HasDerivAt (deformedExp p) (deformedExp p (p * z)) z := by
  let R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by positivity
  let t : Set ℂ := Metric.ball 0 R
  let g : ℕ → ℂ → ℂ := fun j w ↦ p ^ j.choose 2 / (j.factorial : ℂ) * w ^ j
  let g' : ℕ → ℂ → ℂ := fun j w ↦
    p ^ j.choose 2 / (j.factorial : ℂ) * ((j : ℂ) * w ^ (j - 1))
  let u : ℕ → ℝ := fun j ↦ (j : ℝ) * R ^ (j - 1) / (j.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun m : ℕ ↦ u (m + 1)) = fun m : ℕ ↦ R ^ m / (m.factorial : ℝ) := by
      ext m
      change ((m + 1 : ℕ) : ℝ) * R ^ m / ((m + 1).factorial : ℝ) = R ^ m / (m.factorial : ℝ)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    rw [heq]
    exact Real.summable_pow_div_factorial R
  have hg : ∀ j w, w ∈ t → HasDerivAt (g j) (g' j w) w := by
    intro j w _
    dsimp [g, g']
    simpa using ((hasDerivAt_pow j w).const_mul (p ^ j.choose 2 / (j.factorial : ℂ)))
  have hg' : ∀ j w, w ∈ t → ‖g' j w‖ ≤ u j := by
    intro j w hw
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    dsimp [g', u]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_natCast,
      norm_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg j.factorial)
    have hp1 : ‖p‖ ^ j.choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg p) hp
    have hw_pow : ‖w‖ ^ (j - 1) ≤ R ^ (j - 1) := pow_le_pow_left₀ (norm_nonneg w) hwR _
    calc
      ‖p‖ ^ j.choose 2 * ((j : ℝ) * ‖w‖ ^ (j - 1))
          ≤ 1 * ((j : ℝ) * R ^ (j - 1)) :=
            mul_le_mul hp1 (mul_le_mul_of_nonneg_left hw_pow (Nat.cast_nonneg j))
              (by positivity) zero_le_one
      _ = (j : ℝ) * R ^ (j - 1) := one_mul _
  have hz_mem : z ∈ t := by
    rw [mem_ball_zero_iff]
    dsimp [R]
    linarith
  have h0_mem : (0 : ℂ) ∈ t := Metric.mem_ball_self hR_pos
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball 0 R).isPreconnected hg hg' h0_mem (summable_deformedExp_term hp 0) hz_mem
  have hsum_eq : (∑' j : ℕ, g' j z) = deformedExp p (p * z) := by
    have hshift : Summable (fun j : ℕ ↦ g' j z) :=
      Summable.of_norm_bounded hu fun j ↦ hg' j z hz_mem
    rw [hshift.tsum_eq_zero_add]
    have hg'0 : g' 0 z = 0 := by simp [g']
    rw [hg'0, zero_add, deformedExp_def]
    refine tsum_congr fun m ↦ ?_
    change p ^ (m + 1).choose 2 / ((m + 1).factorial : ℂ) * (((m + 1 : ℕ) : ℂ) * z ^ m) =
      p ^ m.choose 2 / (m.factorial : ℂ) * (p * z) ^ m
    rw [choose_succ_two, pow_add, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, mul_pow]
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hfac]
  rw [hsum_eq] at hd
  exact hd

/-- For `‖p‖ ≤ 1`, the derivative of `deformedExp p` satisfies the pantograph equation
`deriv (deformedExp p) z = deformedExp p (p * z)`. -/
@[simp]
theorem deriv_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) (z : ℂ) :
    deriv (deformedExp p) z = deformedExp p (p * z) :=
  (hasDerivAt_deformedExp hp z).deriv

/-- Scaled complex pantograph derivative: for `‖a‖ ≤ 1`,
`HasDerivAt (fun t ↦ deformedExp a (b * t)) (b * deformedExp a (a * b * x)) x`. -/
theorem hasDerivAt_deformedExp_mul {a : ℂ} (ha : ‖a‖ ≤ 1) (b x : ℂ) :
    HasDerivAt (fun t ↦ deformedExp a (b * t)) (b * deformedExp a (a * b * x)) x := by
  have hd := (hasDerivAt_deformedExp ha (b * x)).comp x ((hasDerivAt_id x).const_mul b)
  refine hd.congr_deriv ?_
  simp only [mul_one]
  ring_nf

/-- Scaled complex pantograph derivative identity:
`deriv (fun t ↦ deformedExp a (b * t)) x = b * deformedExp a (a * b * x)` for `‖a‖ ≤ 1`. -/
theorem deriv_deformedExp_mul {a : ℂ} (ha : ‖a‖ ≤ 1) (b x : ℂ) :
    deriv (fun t ↦ deformedExp a (b * t)) x = b * deformedExp a (a * b * x) :=
  (hasDerivAt_deformedExp_mul ha b x).deriv

/-- Arbitrary-order complex pantograph differential identity:
`iteratedDeriv n (fun t ↦ deformedExp a (b * t)) x` equals
`a ^ n.choose 2 * b ^ n * deformedExp a (a ^ n * b * x)` for `‖a‖ ≤ 1`. -/
theorem iteratedDeriv_deformedExp {a : ℂ} (ha : ‖a‖ ≤ 1) (b : ℂ) (n : ℕ) (x : ℂ) :
    iteratedDeriv n (fun t ↦ deformedExp a (b * t)) x =
      a ^ n.choose 2 * b ^ n * deformedExp a (a ^ n * b * x) := by
  induction n generalizing b x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun t ↦ deformedExp a (b * t)) =
        fun t ↦ a ^ n.choose 2 * b ^ n * deformedExp a (a ^ n * b * t) :=
      funext fun t ↦ ih b t
    rw [iteratedDeriv_succ, hfun]
    have hd := (hasDerivAt_deformedExp_mul ha (a ^ n * b) x).const_mul (a ^ n.choose 2 * b ^ n)
    rw [hd.deriv, choose_succ_two, pow_add, pow_succ, pow_succ]
    ring_nf

/-- For `‖p‖ ≤ 1` and `k : ℕ`, the `k`-th iterated derivative of `deformedExp p` at `0` equals
`p ^ k.choose 2`. -/
theorem iteratedDeriv_deformedExp_zero {p : ℂ} (hp : ‖p‖ ≤ 1) (k : ℕ) :
    iteratedDeriv k (deformedExp p) 0 = p ^ k.choose 2 := by
  have h := iteratedDeriv_deformedExp hp 1 k 0
  simpa using h

/-- For `|p| ≤ 1` and every `x : ℝ`, `realDeformedExp p` has real derivative
`realDeformedExp p (p * x)` at `x`. -/
theorem hasDerivAt_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    HasDerivAt (realDeformedExp p) (realDeformedExp p (p * x)) x := by
  have hp_c : ‖(p : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hp
  have hc := (hasDerivAt_deformedExp hp_c (x : ℂ)).comp_ofReal
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have hfun : (Complex.reCLM ∘ fun t : ℝ ↦ deformedExp (p : ℂ) (t : ℂ)) =
      realDeformedExp p := by
    ext t
    exact (realDeformedExp_eq_re_complex p t).symm
  rw [hfun] at hre
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, ← ofReal_realDeformedExp, Complex.ofReal_re]

/-- For `|p| ≤ 1`, Mahler's real deformed exponential `realDeformedExp p` is differentiable on
all of `ℝ`. -/
theorem differentiable_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) :
    Differentiable ℝ (realDeformedExp p) :=
  fun x ↦ (hasDerivAt_realDeformedExp hp x).differentiableAt

/-- For `|p| ≤ 1`, `realDeformedExp p` is continuous on `ℝ`. -/
theorem continuous_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) :
    Continuous (realDeformedExp p) :=
  (differentiable_realDeformedExp hp).continuous

/-- For `|p| ≤ 1`, the derivative of `realDeformedExp p` satisfies the pantograph equation
`deriv (realDeformedExp p) x = realDeformedExp p (p * x)`. -/
@[simp]
theorem deriv_realDeformedExp {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    deriv (realDeformedExp p) x = realDeformedExp p (p * x) :=
  (hasDerivAt_realDeformedExp hp x).deriv

/-- Scaled real pantograph derivative: for `|a| ≤ 1`,
`HasDerivAt (fun t ↦ realDeformedExp a (b * t)) (b * realDeformedExp a (a * b * x)) x`. -/
theorem hasDerivAt_realDeformedExp_mul {a : ℝ} (ha : |a| ≤ 1) (b x : ℝ) :
    HasDerivAt (fun t ↦ realDeformedExp a (b * t)) (b * realDeformedExp a (a * b * x)) x := by
  have hd := (hasDerivAt_realDeformedExp ha (b * x)).comp x ((hasDerivAt_id x).const_mul b)
  refine hd.congr_deriv ?_
  simp only [mul_one]
  ring_nf

/-- Scaled real pantograph derivative identity:
`deriv (fun t ↦ realDeformedExp a (b * t)) x = b * realDeformedExp a (a * b * x)` for `|a| ≤ 1`. -/
theorem deriv_realDeformedExp_mul {a : ℝ} (ha : |a| ≤ 1) (b x : ℝ) :
    deriv (fun t ↦ realDeformedExp a (b * t)) x = b * realDeformedExp a (a * b * x) :=
  (hasDerivAt_realDeformedExp_mul ha b x).deriv

/-- Arbitrary-order real pantograph differential identity:
`iteratedDeriv n (fun t ↦ realDeformedExp a (b * t)) x` equals
`a ^ n.choose 2 * b ^ n * realDeformedExp a (a ^ n * b * x)` for `|a| ≤ 1`. -/
theorem iteratedDeriv_realDeformedExp {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ realDeformedExp a (b * t)) x =
      a ^ n.choose 2 * b ^ n * realDeformedExp a (a ^ n * b * x) := by
  induction n generalizing b x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun t ↦ realDeformedExp a (b * t)) =
        fun t ↦ a ^ n.choose 2 * b ^ n * realDeformedExp a (a ^ n * b * t) :=
      funext fun t ↦ ih b t
    rw [iteratedDeriv_succ, hfun]
    have hd := (hasDerivAt_realDeformedExp_mul ha (a ^ n * b) x).const_mul
      (a ^ n.choose 2 * b ^ n)
    rw [hd.deriv, choose_succ_two, pow_add, pow_succ, pow_succ]
    ring_nf

/-- For `|p| ≤ 1` and `k : ℕ`, the `k`-th iterated derivative of `realDeformedExp p` at `0`
equals `p ^ k.choose 2`. -/
theorem iteratedDeriv_realDeformedExp_zero {p : ℝ} (hp : |p| ≤ 1) (k : ℕ) :
    iteratedDeriv k (realDeformedExp p) 0 = p ^ k.choose 2 := by
  have h := iteratedDeriv_realDeformedExp hp 1 k 0
  simpa using h

/-! ### 4. Norm bounds, growth order, and Levin's coefficient order formula -/

/-- Exponential norm bound `‖deformedExp p z‖ ≤ Real.exp ‖z‖` for `‖p‖ ≤ 1`. -/
theorem norm_deformedExp_le_exp {p : ℂ} (hp : ‖p‖ ≤ 1) (z : ℂ) :
    ‖deformedExp p z‖ ≤ Real.exp ‖z‖ := by
  rw [deformedExp_def]
  have h1 := norm_tsum_le_tsum_norm (summable_norm_deformedExp_term hp z)
  have h2 : (∑' j : ℕ, ‖p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j‖) ≤
      ∑' j : ℕ, ‖z‖ ^ j / (j.factorial : ℝ) :=
    (summable_norm_deformedExp_term hp z).tsum_le_tsum (norm_deformedExp_term_le hp)
      (Real.summable_pow_div_factorial ‖z‖)
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact h1.trans h2

/-- For `‖p‖ ≤ 1`, `deformedExp p` has growth order at most `1`
(`TauCeti.OrderLE (deformedExp p) 1`). -/
theorem orderLE_one_deformedExp {p : ℂ} (hp : ‖p‖ ≤ 1) :
    TauCeti.OrderLE (deformedExp p) 1 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hO : deformedExp p =O[cobounded ℂ] fun z : ℂ ↦ Real.exp (1 * ‖z‖ ^ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using norm_deformedExp_le_exp hp z
  exact hO.trans (TauCeti.isBigO_exp_mul_norm_rpow 1 hA')

private lemma choose_two_cast_real (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd
    (by norm_num : (2 : ℝ) ≠ 0)]
  rcases n with _ | m
  · simp
  · simp

/-- Growth estimate for `‖p‖ < 1`: for every `ε > 0`,
`deformedExp p =O[cobounded ℂ] fun z ↦ Real.exp (‖z‖ ^ ε)`. -/
theorem isBigO_deformedExp_exp_rpow {p : ℂ} (hp : ‖p‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    deformedExp p =O[cobounded ℂ] fun z : ℂ ↦ Real.exp (‖z‖ ^ ε) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hpoly : (fun z : ℂ ↦ (1 : ℂ) + z) =
        (Polynomial.C 1 + Polynomial.X : Polynomial ℂ).eval := by
      ext z; simp
    have ho : TauCeti.OrderLE (deformedExp 0) 0 := by
      rw [show deformedExp 0 = fun z : ℂ ↦ 1 + z from funext deformedExp_zero_left, hpoly]
      exact Polynomial.orderLE_eval _
    exact ho.isBigO hε
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    let η : ℝ := -Real.log ‖p‖ / 2
    have hη : 0 < η := by
      dsimp [η]
      have hlog : Real.log ‖p‖ < 0 := Real.log_neg hp_pos hp
      linarith
    have hquad_bound : ∀ (z : ℂ), 1 ≤ ‖z‖ →
        ‖deformedExp p z‖ ≤
          Real.exp ((η + Real.log ‖z‖) ^ 2 / (4 * η)) * Real.exp 1 := by
      intro z hz1
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
      have hterm : ∀ j : ℕ, ‖p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j‖ ≤
          Real.exp ((η + Real.log ‖z‖) ^ 2 / (4 * η)) * ((1 : ℝ) / j.factorial) := by
        intro j
        rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, div_mul_eq_mul_div,
          mul_one_div]
        gcongr
        have hp_exp : ‖p‖ ^ j.choose 2 = Real.exp (-η * ((j : ℝ) * ((j : ℝ) - 1))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, choose_two_cast_real]
          congr 1
          dsimp [η]
          ring
        have hz_exp : ‖z‖ ^ j = Real.exp ((j : ℝ) * Real.log ‖z‖) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz_pos, mul_comm]
        rw [hp_exp, hz_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hexp_alg : -η * ((j : ℝ) * ((j : ℝ) - 1)) + (j : ℝ) * Real.log ‖z‖ =
            (η + Real.log ‖z‖) ^ 2 / (4 * η) -
              (2 * η * (j : ℝ) - (η + Real.log ‖z‖)) ^ 2 / (4 * η) := by
          field_simp [hη.ne']
          ring
        rw [hexp_alg]
        have hnonneg : 0 ≤ (2 * η * (j : ℝ) - (η + Real.log ‖z‖)) ^ 2 / (4 * η) := by positivity
        linarith
      have hsum_fac : Summable (fun j : ℕ ↦ (1 : ℝ) / j.factorial) := by
        simpa using Real.summable_pow_div_factorial 1
      have htsum_fac : (∑' j : ℕ, (1 : ℝ) / j.factorial) = Real.exp 1 := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        refine tsum_congr fun j ↦ ?_
        rw [one_pow]
      calc
        ‖deformedExp p z‖ ≤ ∑' j : ℕ, ‖p ^ j.choose 2 / (j.factorial : ℂ) * z ^ j‖ := by
          rw [deformedExp_def]
          exact norm_tsum_le_tsum_norm (summable_norm_deformedExp_term hp.le z)
        _ ≤ ∑' j : ℕ, Real.exp ((η + Real.log ‖z‖) ^ 2 / (4 * η)) * ((1 : ℝ) / j.factorial) :=
          Summable.tsum_le_tsum hterm (summable_norm_deformedExp_term hp.le z)
            (hsum_fac.mul_left _)
        _ = Real.exp ((η + Real.log ‖z‖) ^ 2 / (4 * η)) * Real.exp 1 := by
          rw [tsum_mul_left, htsum_fac]
    have hlog_littleO :
        (fun r : ℝ ↦ (η + Real.log r) ^ 2 / (4 * η)) =o[atTop] fun r : ℝ ↦ r ^ ε := by
      have h1 : (fun _ : ℝ ↦ η) =o[atTop] fun r : ℝ ↦ r ^ (ε / 2) :=
        isLittleO_const_left.mpr
          (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (half_pos hε))))
      have h2 : Real.log =o[atTop] fun r : ℝ ↦ r ^ (ε / 2) :=
        isLittleO_log_rpow_atTop (half_pos hε)
      have hsum : (fun r : ℝ ↦ η + Real.log r) =o[atTop] fun r : ℝ ↦ r ^ (ε / 2) := h1.add h2
      have hsq : (fun r : ℝ ↦ (η + Real.log r) ^ 2) =o[atTop]
          fun r : ℝ ↦ r ^ (ε / 2) * r ^ (ε / 2) := by
        simpa only [sq] using hsum.mul hsum
      have hsq' : (fun r : ℝ ↦ (η + Real.log r) ^ 2) =o[atTop] fun r : ℝ ↦ r ^ ε := by
        refine hsq.congr' EventuallyEq.rfl ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [← Real.rpow_add hr, add_halves]
      simpa only [div_eq_inv_mul] using hsq'.const_mul_left (4 * η)⁻¹
    have hev_real : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ (η + Real.log r) ^ 2 / (4 * η) ≤ r ^ ε := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hlog_littleO.bound one_pos] with r hr1 hbd
      refine ⟨hr1, ?_⟩
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hbd
      exact hbd
    refine IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually hev_real] with z ⟨hz1, hz_exp⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp 1)]
    exact (hquad_bound z hz1).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz_exp) (Real.exp_pos 1).le)

/-- For `‖p‖ < 1`, Mahler's complex deformed exponential `deformedExp p` has growth order at
most `0` (`TauCeti.OrderLE (deformedExp p) 0`). -/
theorem orderLE_zero_deformedExp {p : ℂ} (hp : ‖p‖ < 1) :
    TauCeti.OrderLE (deformedExp p) 0 :=
  TauCeti.orderLE_def.mpr fun _ hε ↦ isBigO_deformedExp_exp_rpow hp hε

/-- For `‖p‖ < 1`, the numerical growth order `Complex.growthOrder (deformedExp p)` equals `0`. -/
theorem growthOrder_deformedExp_eq_zero {p : ℂ} (hp : ‖p‖ < 1) :
    Complex.growthOrder (deformedExp p) = 0 :=
  le_antisymm (Complex.growthOrder_le_of_orderLE le_rfl (orderLE_zero_deformedExp hp))
    (Complex.growthOrder_nonneg _)

/-- Levin's Taylor-coefficient order formula for Mahler's deformed exponential: for `0 < p < 1`,
`(n * log n) / log (1 / (p ^ n.choose 2 / n!)) → 0` as `n → ∞`. -/
theorem tendsto_levin_coeff_order_deformedExp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * Real.log n / Real.log (1 / (p ^ n.choose 2 / (n.factorial : ℝ))))
      atTop (𝓝 0) := by
  have hlog_inv_pos : 0 < Real.log (1 / p) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hp0 hp1)
  have hupper_tendsto :
      Tendsto (fun n : ℕ ↦ 2 * Real.log n / (((n : ℝ) - 1) * Real.log (1 / p)))
        atTop (𝓝 0) := by
    have hlog_id : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) :=
      hlog_id.comp tendsto_natCast_atTop_atTop
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (x + 0) / (x + (-1))) atTop (𝓝 1) :=
        TauCeti.tendsto_add_div_add_atTop 0 (-1)
      exact (h1.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [sub_eq_add_neg]
    have hprod := (hlog_nat.const_mul (2 / Real.log (1 / p))).mul hratio
    rw [mul_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    field_simp [hn_pos.ne', hn1_pos.ne', hlog_inv_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hchoose_pos : 0 < n.choose 2 := Nat.choose_pos hn
    have hfac_ge1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hcoeff_pos : 0 < p ^ n.choose 2 / (n.factorial : ℝ) := by positivity
    have hcoeff_lt1 : p ^ n.choose 2 / (n.factorial : ℝ) < 1 := by
      have hp_pow_lt1 : p ^ n.choose 2 < 1 := pow_lt_one₀ hp0.le hp1 hchoose_pos.ne'
      exact (div_lt_one (by positivity)).mpr (hp_pow_lt1.trans_le hfac_ge1)
    have hinv_gt1 : 1 < 1 / (p ^ n.choose 2 / (n.factorial : ℝ)) :=
      one_lt_one_div hcoeff_pos hcoeff_lt1
    have hdenom_pos : 0 < Real.log (1 / (p ^ n.choose 2 / (n.factorial : ℝ))) :=
      Real.log_pos hinv_gt1
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hfac_pos : (0 : ℝ) < n.factorial := by positivity
    have hfac_ge1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hp_pow_pos : 0 < p ^ n.choose 2 := pow_pos hp0 _
    have hlog_denom :
        (n : ℝ) * ((n : ℝ) - 1) / 2 * Real.log (1 / p) ≤
          Real.log (1 / (p ^ n.choose 2 / (n.factorial : ℝ))) := by
      rw [one_div_div, Real.log_div hfac_pos.ne' hp_pow_pos.ne', Real.log_pow,
        one_div, Real.log_inv, choose_two_cast_real]
      have hlog_fac_nonneg : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg hfac_ge1
      linarith
    have hlhs_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 * Real.log (1 / p) := by positivity
    calc
      (n : ℝ) * Real.log n / Real.log (1 / (p ^ n.choose 2 / (n.factorial : ℝ)))
          ≤ (n : ℝ) * Real.log n / ((n : ℝ) * ((n : ℝ) - 1) / 2 * Real.log (1 / p)) :=
            div_le_div_of_nonneg_left (by positivity) hlhs_pos hlog_denom
      _ = 2 * Real.log n / (((n : ℝ) - 1) * Real.log (1 / p)) := by
            field_simp [hn_pos.ne', hn1_pos.ne', hlog_inv_pos.ne']

/-- Sharpness at the boundary `p = 1`: `deformedExp 1 = Complex.exp` has exact numerical growth
order `1`. -/
theorem growthOrder_deformedExp_one : Complex.growthOrder (deformedExp 1) = 1 := by
  have heq : deformedExp 1 = Complex.exp := funext deformedExp_one_left
  rw [heq, Complex.growthOrder_def]
  have hset : {A : ℝ | 0 ≤ A ∧ TauCeti.OrderLE Complex.exp A} = Set.Ici 1 := by
    ext A
    simp only [Set.mem_ofPred_eq, TauCeti.orderLE_cexp_iff, Set.mem_Ici, and_iff_right_iff_imp]
    intro hA
    linarith
  rw [hset, csInf_Ici]

end PaperLib.Pantograph
