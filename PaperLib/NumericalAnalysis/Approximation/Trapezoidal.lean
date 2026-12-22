module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Single-Panel and Composite Trapezoidal Quadrature

This module develops the single-panel and uniform-grid composite trapezoidal quadrature rules on
compact real intervals $[a, b]$:

1. **Single-panel trapezoidal rule** (`intervalIntegral.trapezoidalRule`): linearity, endpoint
   antisymmetry, monotonicity, nonnegativity, exactness on affine functions, and bridge to
   Mathlib's `trapezoidal_integral`.
2. **Peano kernel representation and sharp single-panel $C^2$ error bound**: exact double
   integration-by-parts remainder formula
   $\int_a^b f(x)\,dx - T(f; a, b) = \frac{1}{2} \int_a^b (x - a)(x - b) f''(x)\,dx$,
   sharp error bound $\lvert \int_a^b f(x)\,dx - T(f; a, b) \rvert \le M (b - a)^3 / 12$,
   exactness for zero second derivative, and exact sharpness witness on $f(x) = x^2$ over $[0, 1]$.
3. **Uniform-grid composite trapezoidal rule** (`intervalIntegral.trapezoidalStep`,
   `intervalIntegral.trapezoidalNode`, `intervalIntegral.compositeTrapezoidal`): algebraic
   properties, endpoint-and-interior formula, bridge to Mathlib's `trapezoidal_integral`,
   $O(h^2)$ composite error bound $M (b - a)^3 / (12 n^2)$, asymptotic convergence as
   $n \to \infty$, and exact sharpness witness on $f(x) = x^2$ over $[0, 1]$.

## Main declarations

* `intervalIntegral.trapezoidalRule`, `intervalIntegral.trapezoidalRule_def`,
  `intervalIntegral.trapezoidalRule_symm`, `intervalIntegral.trapezoidalRule_nonneg`,
  `intervalIntegral.trapezoidalRule_mono`, `intervalIntegral.trapezoidalRule_affine`,
  `intervalIntegral.trapezoidalRule_eq_trapezoidal_integral_one`
* `intervalIntegral.integral_sub_trapezoidalRule_eq_peano`,
  `intervalIntegral.abs_integral_sub_trapezoidalRule_le`,
  `intervalIntegral.integral_eq_trapezoidalRule_of_deriv_two_eq_zero`,
  `intervalIntegral.integral_sub_trapezoidalRule_sq_unit`
* `intervalIntegral.trapezoidalStep`, `intervalIntegral.trapezoidalNode`,
  `intervalIntegral.compositeTrapezoidal`,
  `intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico`,
  `intervalIntegral.compositeTrapezoidal_eq_trapezoidal_integral`,
  `intervalIntegral.compositeTrapezoidal_const`, `intervalIntegral.compositeTrapezoidal_affine`,
  `intervalIntegral.abs_integral_sub_compositeTrapezoidal_le`,
  `intervalIntegral.tendsto_compositeTrapezoidal`,
  `intervalIntegral.compositeTrapezoidal_sq_unit`,
  `intervalIntegral.integral_sub_compositeTrapezoidal_sq_unit`

## References

* Sachin Bhalekar, Jayvant Patade, *A Novel Third Order Numerical Method for Solving Volterra
  Integro-Differential Equations*, arXiv:1604.08863 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace intervalIntegral

/-! ### 1. Single-Panel Trapezoidal Rule -/

section SinglePanel

/-- The single-panel trapezoidal quadrature rule `(b - a) / 2 * (f a + f b)` for `f : ℝ → ℝ` on
`[a, b]`. -/
noncomputable def trapezoidalRule (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / 2 * (f a + f b)

/-- Definitional unfolding of `intervalIntegral.trapezoidalRule`. -/
theorem trapezoidalRule_def (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalRule f a b = (b - a) / 2 * (f a + f b) := rfl

@[simp, grind =]
theorem trapezoidalRule_self (f : ℝ → ℝ) (a : ℝ) : trapezoidalRule f a a = 0 := by
  simp [trapezoidalRule]

@[simp, grind =]
theorem trapezoidalRule_zero (a b : ℝ) : trapezoidalRule 0 a b = 0 := by
  simp [trapezoidalRule]

@[simp]
theorem trapezoidalRule_const (c a b : ℝ) :
    trapezoidalRule (fun _ ↦ c) a b = (b - a) * c := by
  simp only [trapezoidalRule]
  ring

@[simp]
theorem trapezoidalRule_add (f g : ℝ → ℝ) (a b : ℝ) :
    trapezoidalRule (fun x ↦ f x + g x) a b =
      trapezoidalRule f a b + trapezoidalRule g a b := by
  simp only [trapezoidalRule]
  ring

@[simp]
theorem trapezoidalRule_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalRule (fun x ↦ c * f x) a b = c * trapezoidalRule f a b := by
  simp only [trapezoidalRule]
  ring

@[simp]
theorem trapezoidalRule_neg (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalRule (fun x ↦ -f x) a b = -trapezoidalRule f a b := by
  simp only [trapezoidalRule]
  ring

@[simp]
theorem trapezoidalRule_sub (f g : ℝ → ℝ) (a b : ℝ) :
    trapezoidalRule (fun x ↦ f x - g x) a b =
      trapezoidalRule f a b - trapezoidalRule g a b := by
  simp only [trapezoidalRule]
  ring

/-- Reversing endpoints negates `intervalIntegral.trapezoidalRule`. -/
theorem trapezoidalRule_symm (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalRule f a b = -trapezoidalRule f b a := by
  simp only [trapezoidalRule]
  ring

/-- `intervalIntegral.trapezoidalRule` agrees with Mathlib's `trapezoidal_integral f 1 a b`. -/
theorem trapezoidalRule_eq_trapezoidal_integral_one (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalRule f a b = trapezoidal_integral f 1 a b := by
  rw [trapezoidal_integral_one, trapezoidalRule_def]

/-- Nonnegativity of `intervalIntegral.trapezoidalRule` when `a ≤ b` and `f` is nonnegative at
both endpoints. -/
theorem trapezoidalRule_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) : 0 ≤ trapezoidalRule f a b := by
  rw [trapezoidalRule_def]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hab) zero_le_two) (add_nonneg ha hb)

/-- Monotonicity of `intervalIntegral.trapezoidalRule` when `a ≤ b` and `f ≤ g` at both
endpoints. -/
theorem trapezoidalRule_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : f a ≤ g a) (hb : f b ≤ g b) :
    trapezoidalRule f a b ≤ trapezoidalRule g a b := by
  rw [trapezoidalRule_def, trapezoidalRule_def]
  exact mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (div_nonneg (sub_nonneg.mpr hab) zero_le_two)

/-- Exactness of `intervalIntegral.trapezoidalRule` on affine functions `x ↦ c * x + d`. -/
theorem trapezoidalRule_affine (c d a b : ℝ) :
    trapezoidalRule (fun x ↦ c * x + d) a b = ∫ x in a..b, (c * x + d) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ c * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [integral_add hint intervalIntegrable_const, integral_const_mul, integral_id, integral_const,
    smul_eq_mul, trapezoidalRule_def]
  ring

end SinglePanel

/-! ### 2. Peano Kernel Identity and Sharp Single-Panel Error Bound -/

section PeanoError

/-- Evaluation of the positive quadratic Peano kernel integral
`∫ x in a..b, (b - x) * (x - a) = (b - a) ^ 3 / 6`. -/
private lemma integral_peano_kernel (a b : ℝ) :
    ∫ x in a..b, (b - x) * (x - a) = (b - a) ^ 3 / 6 := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -t ^ 3 / 3 + (a + b) / 2 * t ^ 2 - a * b * t)
        ((b - x) * (x - a)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 3 / 3) (-(x ^ 2)) x := by
      convert (((hasDerivAt_pow 3 x).neg).div_const 3) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (a + b) / 2 * t ^ 2) ((a + b) * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul ((a + b) / 2)) using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ a * b * t) (a * b) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (a * b)
    convert (h1.add h2).sub h3 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (b - x) * (x - a)) volume a b :=
    ((continuous_const.sub continuous_id).mul
      (continuous_id.sub continuous_const)).intervalIntegrable a b
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Exact Peano kernel error identity** for the single-panel trapezoidal rule: if `f` has
derivative `f'` and `f'` has derivative `f''` on `[[a, b]]` with `f''` interval-integrable on
`a..b`, then
`(∫ x in a..b, f x) - trapezoidalRule f a b = (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x`. -/
theorem integral_sub_trapezoidalRule_eq_peano {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) :
    (∫ x in a..b, f x) - trapezoidalRule f a b =
      (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x := by
  let K : ℝ → ℝ := fun x ↦ (1 / 2) * ((x - a) * (x - b))
  let K' : ℝ → ℝ := fun x ↦ x - (a + b) / 2
  have hK : ∀ x ∈ [[a, b]], HasDerivAt K (K' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun t : ℝ ↦ t - b) 1 x := (hasDerivAt_id x).sub_const b
    convert ((h1.mul h2).const_mul (1 / 2 : ℝ)) using 1
    dsimp only [K']
    ring
  have hK' : ∀ x ∈ [[a, b]], HasDerivAt K' 1 x := fun x _ ↦
    (hasDerivAt_id x).sub_const ((a + b) / 2)
  have hK'_int : IntervalIntegrable K' volume a b :=
    (continuous_id.sub continuous_const).intervalIntegrable a b
  have hf'_cont : ContinuousOn f' [[a, b]] :=
    fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt
  have hf'_int : IntervalIntegrable f' volume a b :=
    hf'_cont.intervalIntegrable
  have hibp1 : ∫ x in a..b, K x * f'' x =
      K b * f' b - K a * f' a - ∫ x in a..b, K' x * f' x :=
    integral_mul_deriv_eq_deriv_mul hK hf' hK'_int hf''
  have hibp2 : ∫ x in a..b, K' x * f' x =
      K' b * f b - K' a * f a - ∫ x in a..b, (1 : ℝ) * f x :=
    integral_mul_deriv_eq_deriv_mul hK' hf intervalIntegrable_const hf'_int
  have hKb : K b = 0 := by simp [K]
  have hKa : K a = 0 := by simp [K]
  have hpull : (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x =
      ∫ x in a..b, K x * f'' x := by
    rw [← integral_const_mul]
    congr 1 with x
    dsimp only [K]
    ring
  rw [hpull, hibp1, hKb, hKa, hibp2]
  simp only [one_mul, zero_mul, sub_zero, zero_sub, neg_sub]
  dsimp only [K']
  rw [trapezoidalRule_def]
  ring

/-- **Sharp single-panel $C^2$ error bound** for `intervalIntegral.trapezoidalRule`: if `a ≤ b`,
`f` has derivative `f'` and `f'` has derivative `f''` on `Icc a b`, `f''` is interval-integrable
on `a..b`, and `|f'' x| ≤ M` on `Icc a b`, then
`|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ M * (b - a) ^ 3 / 12`. -/
theorem abs_integral_sub_trapezoidalRule_le {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ M * (b - a) ^ 3 / 12 := by
  have huIcc : [[a, b]] = Icc a b := uIcc_of_le hab
  rw [integral_sub_trapezoidalRule_eq_peano (huIcc ▸ hf) (huIcc ▸ hf') hf'', abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hbound : |∫ x in a..b, (x - a) * (x - b) * f'' x| ≤
      ∫ x in a..b, M * ((b - x) * (x - a)) := by
    refine (abs_integral_le_integral_abs hab).trans ?_
    refine integral_mono_on hab ?_ ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ ↦ (x - a) * (x - b)) [[a, b]] :=
        ((continuous_id.sub continuous_const).mul
          (continuous_id.sub continuous_const)).continuousOn
      exact (hf''.continuousOn_mul hcont).abs
    · exact (continuous_const.mul ((continuous_const.sub continuous_id).mul
        (continuous_id.sub continuous_const))).intervalIntegrable a b
    · intro x hx
      have hx1 : 0 ≤ x - a := sub_nonneg.mpr hx.1
      have hx2 : 0 ≤ b - x := sub_nonneg.mpr hx.2
      have hker : |(x - a) * (x - b)| = (b - x) * (x - a) := by
        rw [show (x - a) * (x - b) = -((b - x) * (x - a)) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hx2 hx1)]
      rw [abs_mul, hker, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (mul_nonneg hx2 hx1)
  calc
    (1 / 2) * |∫ x in a..b, (x - a) * (x - b) * f'' x|
        ≤ (1 / 2) * ∫ x in a..b, M * ((b - x) * (x - a)) :=
          mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (1 / 2) * (M * ∫ x in a..b, (b - x) * (x - a)) := by
          rw [integral_const_mul]
    _ = (1 / 2) * (M * ((b - a) ^ 3 / 6)) := by
          rw [integral_peano_kernel]
    _ = M * (b - a) ^ 3 / 12 := by ring

/-- Exactness of `intervalIntegral.trapezoidalRule` whenever `f'' = 0` on `[[a, b]]`. -/
theorem integral_eq_trapezoidalRule_of_deriv_two_eq_zero {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' 0 x) :
    ∫ x in a..b, f x = trapezoidalRule f a b := by
  have h := integral_sub_trapezoidalRule_eq_peano hf hf' intervalIntegrable_const
  simp only [mul_zero, integral_zero] at h
  linarith

/-- Sharpness witness for the single-panel error constant `1 / 12`: for `f x = x ^ 2` on `[0, 1]`,
`f'' = 2` and `(∫ x in 0..1, x ^ 2) - trapezoidalRule (fun x ↦ x ^ 2) 0 1 = -(1 / 6)`, whose
magnitude `1 / 6 = 2 * (1 - 0) ^ 3 / 12` attains the upper bound with equality. -/
theorem integral_sub_trapezoidalRule_sq_unit :
    (∫ x in (0 : ℝ)..1, x ^ 2) - trapezoidalRule (fun x ↦ x ^ 2) 0 1 = -(1 / 6) := by
  rw [integral_pow, trapezoidalRule_def]
  norm_num

end PeanoError

/-! ### 3. Uniform Grid and Composite Trapezoidal Rule -/

section Composite

/-- Uniform grid mesh size `(b - a) / n` for `n` subintervals on `[a, b]` (totalized to `0` when
`n = 0`; composite quadrature theorems guard against `n = 0` explicitly). -/
noncomputable def trapezoidalStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n

/-- Definitional unfolding of `intervalIntegral.trapezoidalStep`. -/
theorem trapezoidalStep_def (a b : ℝ) (n : ℕ) : trapezoidalStep a b n = (b - a) / n := rfl

@[simp, grind =]
theorem trapezoidalStep_zero (a b : ℝ) : trapezoidalStep a b 0 = 0 := by
  simp [trapezoidalStep]

@[simp, grind =]
theorem trapezoidalStep_one (a b : ℝ) : trapezoidalStep a b 1 = b - a := by
  simp [trapezoidalStep]

/-- Nonnegativity of `intervalIntegral.trapezoidalStep` when `a ≤ b`. -/
theorem trapezoidalStep_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    0 ≤ trapezoidalStep a b n :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)

/-- Strict positivity of `intervalIntegral.trapezoidalStep` when `a < b` and `0 < n`. -/
theorem trapezoidalStep_pos {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    0 < trapezoidalStep a b n :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)

/-- The `k`-th uniform grid node `a + k * ((b - a) / n)` on `[a, b]`. -/
noncomputable def trapezoidalNode (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) * trapezoidalStep a b n

/-- Definitional unfolding of `intervalIntegral.trapezoidalNode`. -/
theorem trapezoidalNode_def (a b : ℝ) (n k : ℕ) :
    trapezoidalNode a b n k = a + (k : ℝ) * trapezoidalStep a b n := rfl

@[simp, grind =]
theorem trapezoidalNode_zero (a b : ℝ) (n : ℕ) : trapezoidalNode a b n 0 = a := by
  simp [trapezoidalNode]

/-- The final grid node `k = n` equals `b` whenever `n ≠ 0`. -/
theorem trapezoidalNode_self (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    trapezoidalNode a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [trapezoidalNode, trapezoidalStep]
  field_simp
  ring

/-- Consecutive grid nodes differ by `trapezoidalStep a b n`. -/
theorem trapezoidalNode_succ_sub (a b : ℝ) (n k : ℕ) :
    trapezoidalNode a b n (k + 1) - trapezoidalNode a b n k = trapezoidalStep a b n := by
  simp only [trapezoidalNode, Nat.cast_add, Nat.cast_one]
  ring

/-- Monotonicity of uniform grid nodes when `a ≤ b`. -/
theorem trapezoidalNode_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    trapezoidalNode a b n j ≤ trapezoidalNode a b n k := by
  simp only [trapezoidalNode]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (trapezoidalStep_nonneg hab n)) a

/-- Every grid node with `k ≤ n` lies in `Icc a b` when `a ≤ b` and `n ≠ 0`. -/
theorem trapezoidalNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) :
    trapezoidalNode a b n k ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · simpa only [trapezoidalNode_zero] using trapezoidalNode_mono hab n (Nat.zero_le k)
  · simpa only [trapezoidalNode_self a b hn] using trapezoidalNode_mono hab n hk

/-- The `n`-panel uniform composite trapezoidal quadrature rule on `[a, b]`, defined as the sum
of single-panel trapezoidal rules over the `n` uniform subintervals. -/
noncomputable def compositeTrapezoidal (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    trapezoidalRule f (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))

/-- Definitional unfolding of `intervalIntegral.compositeTrapezoidal`. -/
theorem compositeTrapezoidal_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeTrapezoidal f a b n =
      ∑ k ∈ Finset.range n,
        trapezoidalRule f (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) := rfl

@[simp, grind =]
theorem compositeTrapezoidal_zero_steps (f : ℝ → ℝ) (a b : ℝ) :
    compositeTrapezoidal f a b 0 = 0 := by
  simp [compositeTrapezoidal]

@[simp, grind =]
theorem compositeTrapezoidal_one (f : ℝ → ℝ) (a b : ℝ) :
    compositeTrapezoidal f a b 1 = trapezoidalRule f a b := by
  simp [compositeTrapezoidal, trapezoidalNode_self a b one_ne_zero]

@[simp, grind =]
theorem compositeTrapezoidal_self (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    compositeTrapezoidal f a a n = 0 := by
  simp [compositeTrapezoidal, trapezoidalRule, trapezoidalNode, trapezoidalStep]

@[simp, grind =]
theorem compositeTrapezoidal_zero (a b : ℝ) (n : ℕ) :
    compositeTrapezoidal 0 a b n = 0 := by
  simp [compositeTrapezoidal]

@[simp]
theorem compositeTrapezoidal_add (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeTrapezoidal (fun x ↦ f x + g x) a b n =
      compositeTrapezoidal f a b n + compositeTrapezoidal g a b n := by
  simp [compositeTrapezoidal, Finset.sum_add_distrib]

@[simp]
theorem compositeTrapezoidal_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeTrapezoidal (fun x ↦ c * f x) a b n = c * compositeTrapezoidal f a b n := by
  simp [compositeTrapezoidal, Finset.mul_sum]

@[simp]
theorem compositeTrapezoidal_neg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeTrapezoidal (fun x ↦ -f x) a b n = -compositeTrapezoidal f a b n := by
  simp [compositeTrapezoidal, Finset.sum_neg_distrib]

@[simp]
theorem compositeTrapezoidal_sub (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeTrapezoidal (fun x ↦ f x - g x) a b n =
      compositeTrapezoidal f a b n - compositeTrapezoidal g a b n := by
  simp [compositeTrapezoidal, Finset.sum_sub_distrib]

/-- Exactness of `intervalIntegral.compositeTrapezoidal` on constant functions for `n ≠ 0`. -/
theorem compositeTrapezoidal_const (c a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    compositeTrapezoidal (fun _ ↦ c) a b n = (b - a) * c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [compositeTrapezoidal, trapezoidalRule_const, trapezoidalNode_succ_sub,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, trapezoidalStep]
  field_simp

/-- Nonnegativity of `intervalIntegral.compositeTrapezoidal` when `a ≤ b`, `n ≠ 0`, and `f ≥ 0` on
`Icc a b`. -/
theorem compositeTrapezoidal_nonneg {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : n ≠ 0)
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) : 0 ≤ compositeTrapezoidal f a b n := by
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  exact trapezoidalRule_nonneg (trapezoidalNode_mono hab n (Nat.le_succ k))
    (hf _ (trapezoidalNode_mem_Icc hab hn hk_lt.le))
    (hf _ (trapezoidalNode_mem_Icc hab hn hk_lt))

/-- Monotonicity of `intervalIntegral.compositeTrapezoidal` when `a ≤ b`, `n ≠ 0`, and `f ≤ g` on
`Icc a b`. -/
theorem compositeTrapezoidal_mono {f g : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : n ≠ 0)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    compositeTrapezoidal f a b n ≤ compositeTrapezoidal g a b n := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  exact trapezoidalRule_mono (trapezoidalNode_mono hab n (Nat.le_succ k))
    (hfg _ (trapezoidalNode_mem_Icc hab hn hk_lt.le))
    (hfg _ (trapezoidalNode_mem_Icc hab hn hk_lt))

/-- **Endpoint-and-interior formula** for the composite trapezoidal rule: for `n ≠ 0`,
`compositeTrapezoidal f a b n =
  trapezoidalStep a b n * ((f a + f b) / 2 + ∑ k ∈ Finset.Ico 1 n, f (trapezoidalNode a b n k))`.
-/
theorem compositeTrapezoidal_eq_step_mul_sum_Ico (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    compositeTrapezoidal f a b n =
      trapezoidalStep a b n *
        ((f a + f b) / 2 + ∑ k ∈ Finset.Ico 1 n, f (trapezoidalNode a b n k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let x : ℕ → ℝ := trapezoidalNode a b (m + 1)
  have hx0 : x 0 = a := trapezoidalNode_zero a b (m + 1)
  have hxn : x (m + 1) = b := trapezoidalNode_self a b (Nat.succ_ne_zero m)
  have hsum_panels : compositeTrapezoidal f a b (m + 1) =
      (trapezoidalStep a b (m + 1) / 2) *
        ((∑ k ∈ Finset.range (m + 1), f (x k)) +
          ∑ k ∈ Finset.range (m + 1), f (x (k + 1))) := by
    simp only [compositeTrapezoidal, trapezoidalRule, trapezoidalNode_succ_sub, ← Finset.mul_sum,
      Finset.sum_add_distrib, x]
  have hshift : ∑ k ∈ Finset.range m, f (x (k + 1)) = ∑ k ∈ Finset.Ico 1 (m + 1), f (x k) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
        Nat.succ_lt_succ (Finset.mem_range.mp hk)⟩
    · intro k₁ _ k₂ _ h
      exact Nat.succ.inj h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hsum_panels, Finset.sum_range_succ' (fun k ↦ f (x k)) m,
    Finset.sum_range_succ (fun k ↦ f (x (k + 1))) m, hshift, hx0, hxn]
  ring

/-- Bridge between `intervalIntegral.compositeTrapezoidal` and Mathlib's `trapezoidal_integral`
for `0 < n`. -/
theorem compositeTrapezoidal_eq_trapezoidal_integral (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    compositeTrapezoidal f a b n = trapezoidal_integral f n a b := by
  rw [compositeTrapezoidal_eq_step_mul_sum_Ico f a b hn.ne', trapezoidal_integral,
    trapezoidalStep_def]
  congr 2
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    rcases Finset.mem_Ico.mp hk₁ with ⟨h1, _⟩
    rcases Finset.mem_Ico.mp hk₂ with ⟨h2, _⟩
    omega
  · intro j hj
    have hjn : j < n - 1 := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le j), by omega⟩, by omega⟩
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, _⟩
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
    simp only [trapezoidalNode, trapezoidalStep, hcast, mul_div_assoc]

/-- Exactness of `intervalIntegral.compositeTrapezoidal` on affine functions `x ↦ c * x + d`
for `n ≠ 0`. -/
theorem compositeTrapezoidal_affine (c d a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    compositeTrapezoidal (fun x ↦ c * x + d) a b n = ∫ x in a..b, (c * x + d) := by
  have hint : ∀ k < n,
      IntervalIntegrable (fun x : ℝ ↦ c * x + d) volume
        (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) := fun _ _ ↦
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable _ _
  calc
    compositeTrapezoidal (fun x ↦ c * x + d) a b n
        = ∑ k ∈ Finset.range n,
            ∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), (c * x + d) := by
          refine Finset.sum_congr rfl fun k _ ↦ trapezoidalRule_affine c d _ _
    _ = ∫ x in trapezoidalNode a b n 0..trapezoidalNode a b n n, (c * x + d) :=
          sum_integral_adjacent_intervals hint
    _ = ∫ x in a..b, (c * x + d) := by
          rw [trapezoidalNode_zero, trapezoidalNode_self a b hn]

/-- **Composite $O(h^2)$ trapezoidal error bound**: if `a ≤ b`, `0 < n`, `f` has derivative `f'`
and `f'` has derivative `f''` on `Icc a b` with `f''` interval-integrable on `a..b` and
`|f'' x| ≤ M` on `Icc a b`, then
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2)`. -/
theorem abs_integral_sub_compositeTrapezoidal_le {f f' f'' : ℝ → ℝ} {a b M : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤
      M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hf_cont : ContinuousOn f (Icc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hsub_Icc : ∀ k < n,
      Icc (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) ⊆ Icc a b := by
    intro k hk
    exact Icc_subset_Icc (trapezoidalNode_mem_Icc hab hn0 hk.le).1
      (trapezoidalNode_mem_Icc hab hn0 hk).2
  have hsplit : ∫ x in a..b, f x =
      ∑ k ∈ Finset.range n,
        ∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), f x := by
    have h := sum_integral_adjacent_intervals (a := trapezoidalNode a b n) (n := n) (f := f)
      fun k hk ↦ (hf_cont.mono (hsub_Icc k hk)).intervalIntegrable_of_Icc (μ := volume)
        (trapezoidalNode_mono hab n (Nat.le_succ k))
    rw [trapezoidalNode_zero, trapezoidalNode_self a b hn0] at h
    exact h.symm
  rw [hsplit, compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  have hpanel : ∀ k ∈ Finset.range n,
      |(∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), f x) -
          trapezoidalRule f (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))| ≤
        M * trapezoidalStep a b n ^ 3 / 12 := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hsub := hsub_Icc k hk_lt
    have hle : trapezoidalNode a b n k ≤ trapezoidalNode a b n (k + 1) :=
      trapezoidalNode_mono hab n (Nat.le_succ k)
    have hf''_k : IntervalIntegrable f'' volume
        (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)) := by
      refine hf''.mono_set ?_
      rw [uIcc_of_le hle, uIcc_of_le hab]
      exact hsub
    simpa only [trapezoidalNode_succ_sub] using
      abs_integral_sub_trapezoidalRule_le hle
        (fun x hx ↦ hf x (hsub hx))
        (fun x hx ↦ hf' x (hsub hx))
        hf''_k
        (fun x hx ↦ hM x (hsub hx))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    |∑ k ∈ Finset.range n,
        ((∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), f x) -
          trapezoidalRule f (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1)))|
        ≤ ∑ k ∈ Finset.range n,
            |(∫ x in trapezoidalNode a b n k..trapezoidalNode a b n (k + 1), f x) -
              trapezoidalRule f (trapezoidalNode a b n k) (trapezoidalNode a b n (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (M * trapezoidalStep a b n ^ 3 / 12) :=
          Finset.sum_le_sum hpanel
    _ = (n : ℝ) * (M * ((b - a) / (n : ℝ)) ^ 3 / 12) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, trapezoidalStep]
    _ = M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
          field_simp

/-- **Asymptotic convergence** of the composite trapezoidal rule: for any `C^2` function on
`Icc a b` (`a ≤ b`), `compositeTrapezoidal f a b n → ∫ x in a..b, f x` as `n → ∞`. -/
theorem tendsto_compositeTrapezoidal {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Icc a b)) :
    Tendsto (fun n ↦ compositeTrapezoidal f a b n) atTop (nhds (∫ x in a..b, f x)) := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf''.abs
  let M : ℝ := |f'' x₀|
  have hM : ∀ x ∈ Icc a b, |f'' x| ≤ M := fun x hx ↦ hx₀ hx
  have hf''_int : IntervalIntegrable f'' volume a b := hf''.intervalIntegrable_of_Icc hab
  have hzero : Tendsto (fun n : ℕ ↦ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hmul := hinv.const_mul (M * (b - a) ^ 3 / 12)
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hzero
  obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hle := abs_integral_sub_compositeTrapezoidal_le hab hn_pos hf hf' hf''_int hM
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hbound_nn : 0 ≤ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  have hN_n := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbound_nn] at hN_n
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt hle hN_n

/-! ### 4. Exact Composite Witness and Sharpness -/

/-- Closed-form sum of squares identity in `ℝ`:
`6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n - 1) * n * (2 * n - 1)`. -/
private lemma six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Exact closed form of the `n`-panel composite trapezoidal rule for `f x = x ^ 2` on `[0, 1]`:
for `n ≠ 0`, `compositeTrapezoidal (fun x ↦ x ^ 2) 0 1 n = 1 / 3 + 1 / (6 * (n : ℝ) ^ 2)`. -/
theorem compositeTrapezoidal_sq_unit {n : ℕ} (hn : n ≠ 0) :
    compositeTrapezoidal (fun x ↦ x ^ 2) 0 1 n = 1 / 3 + 1 / (6 * (n : ℝ) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsum : ∑ k ∈ Finset.range n, ((k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) =
      (2 * (n : ℝ) ^ 3 + (n : ℝ)) / 3 := by
    have hsq : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 =
        (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) + (n : ℝ) ^ 2 := by
      have hsucc := Finset.sum_range_succ (fun k : ℕ ↦ (k : ℝ) ^ 2) n
      have hsucc' := Finset.sum_range_succ' (fun k : ℕ ↦ (k : ℝ) ^ 2) n
      simp only [Nat.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
        Nat.cast_add, Nat.cast_one] at hsucc'
      linarith
    rw [Finset.sum_add_distrib, hsq]
    have h6 := six_mul_sum_range_sq n
    linarith
  have hcomp : compositeTrapezoidal (fun x ↦ x ^ 2) 0 1 n =
      (1 / (2 * (n : ℝ) ^ 3)) *
        ∑ k ∈ Finset.range n, ((k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) := by
    simp only [compositeTrapezoidal, trapezoidalRule, trapezoidalNode, trapezoidalStep, sub_zero,
      zero_add, Nat.cast_add, Nat.cast_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp
    ring
  rw [hcomp, hsum]
  field_simp
  ring

/-- Sharpness witness for the composite $O(h^2)$ error bound: for `f x = x ^ 2` on `[0, 1]` and
`n ≠ 0`, `(∫ x in 0..1, x ^ 2) - compositeTrapezoidal (fun x ↦ x ^ 2) 0 1 n =
-(1 / (6 * (n : ℝ) ^ 2))`, whose magnitude `1 / (6 * n ^ 2) = 2 * (1 - 0) ^ 3 / (12 * n ^ 2)`
attains `abs_integral_sub_compositeTrapezoidal_le` with exact equality for every `n ≥ 1`. -/
theorem integral_sub_compositeTrapezoidal_sq_unit {n : ℕ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..1, x ^ 2) - compositeTrapezoidal (fun x ↦ x ^ 2) 0 1 n =
      -(1 / (6 * (n : ℝ) ^ 2)) := by
  rw [integral_pow, compositeTrapezoidal_sq_unit hn]
  norm_num

end Composite

end intervalIntegral
