module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.Simpson

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Composite Newton–Cotes Quadrature Rules

Composite Newton–Cotes quadrature infrastructure extending `intervalIntegral.compositeTrapezoidal`
and `Quadrature.simpsonAvg` to closed composite Newton–Cotes formulas on compact intervals
$[a, b]$:

1. **Composite trapezoidal bridges**: half-step endpoint-and-interior formula
   `PaperLib.Quadrature.compositeTrapezoidal_eq_half_step_mul` and uniform panel-pair sum
   `PaperLib.Quadrature.compositeTrapezoidal_eq_pair_sum`.
2. **Composite Simpson's 1/3 rule** (`PaperLib.Quadrature.compositeSimpson`): definition,
   `@[simp, grind =]` and linearity APIs, degree-$\le 3$ polynomial exactness, monotonicity,
   panel-sum and alternating $(1, 4, 2, \dots, 4, 1)$ weighted-sum representations, $O(h^4)$ error
   bound `PaperLib.Quadrature.abs_integral_sub_compositeSimpson_le` with constant $1/180$, and
   quartic sharpness witness `PaperLib.Quadrature.integral_sub_compositeSimpson_pow_four_unit`.
3. **Single-panel and composite Simpson's 3/8 rule** (`PaperLib.Quadrature.simpsonThreeEighthsAvg`,
   `PaperLib.Quadrature.compositeSimpsonThreeEighths`): endpoint symmetry, `@[simp, grind =]` and
   linearity APIs, monotonicity, degree-$\le 3$ polynomial exactness, $3$-subinterval panel sum,
   and 1-indexed weighted sum
   `PaperLib.Quadrature.compositeSimpsonThreeEighths_eq_weighted_sum`.

## Main declarations

* `PaperLib.Quadrature.compositeTrapezoidal_eq_half_step_mul`,
  `PaperLib.Quadrature.compositeTrapezoidal_eq_pair_sum`.
* `PaperLib.Quadrature.compositeSimpson`, `PaperLib.Quadrature.compositeSimpson_def`,
  `PaperLib.Quadrature.compositeSimpson_zero_steps`, `PaperLib.Quadrature.compositeSimpson_one`,
  `PaperLib.Quadrature.compositeSimpson_two`, `PaperLib.Quadrature.compositeSimpson_self`,
  `PaperLib.Quadrature.compositeSimpson_const_zero`, `PaperLib.Quadrature.compositeSimpson_add`,
  `PaperLib.Quadrature.compositeSimpson_smul`, `PaperLib.Quadrature.compositeSimpson_neg`,
  `PaperLib.Quadrature.compositeSimpson_sub`, `PaperLib.Quadrature.compositeSimpson_const`,
  `PaperLib.Quadrature.compositeSimpson_cubic_poly`, `PaperLib.Quadrature.compositeSimpson_affine`,
  `PaperLib.Quadrature.compositeSimpson_mono`, `PaperLib.Quadrature.compositeSimpson_eq_panel_sum`,
  `PaperLib.Quadrature.compositeSimpson_eq_weighted_sum`,
  `PaperLib.Quadrature.abs_integral_sub_compositeSimpson_le`,
  `PaperLib.Quadrature.integral_sub_compositeSimpson_pow_four_unit`.
* `PaperLib.Quadrature.simpsonThreeEighthsAvg`, `PaperLib.Quadrature.simpsonThreeEighthsAvg_def`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_comm`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_self`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_const`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_add`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_smul`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_neg`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_sub`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_mono`,
  `PaperLib.Quadrature.simpsonThreeEighthsAvg_cubic_poly`.
* `PaperLib.Quadrature.compositeSimpsonThreeEighths`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_def`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_zero_steps`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_one`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_two`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_three`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_self`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_const_zero`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_add`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_smul`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_neg`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_sub`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_const`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_cubic_poly`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_affine`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_mono`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_eq_panel_sum`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_eq_weighted_sum`,
  `PaperLib.Quadrature.compositeSimpsonThreeEighths_eq_endpoint_weighted_sum`.

## References

* Angshuman R. Goswami, Ferenc Hartung, *Hermite-Hadamard type inequalities by using
  Newton-Cotes quadrature formulas*, arXiv:2401.08620 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Quadrature

namespace PaperLib.Quadrature

/-! ### Private Subgrid and Algebraic Helpers -/

private lemma trapezoidalNode_add_sub (a b : ℝ) (n j m : ℕ) :
    intervalIntegral.trapezoidalNode a b n (j + m) -
      intervalIntegral.trapezoidalNode a b n j =
      (m : ℝ) * ((b - a) / (n : ℝ)) := by
  simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
  push_cast
  ring

private lemma trapezoidalNode_sub_self (a : ℝ) (n k : ℕ) :
    intervalIntegral.trapezoidalNode a a n k = a := by
  simp [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]

private lemma trapezoidalNode_midpoint_even (a b : ℝ) (n k : ℕ) :
    (intervalIntegral.trapezoidalNode a b n (2 * k) +
      intervalIntegral.trapezoidalNode a b n (2 * k + 2)) / 2 =
      intervalIntegral.trapezoidalNode a b n (2 * k + 1) := by
  simp only [intervalIntegral.trapezoidalNode_def]
  push_cast
  ring

private lemma trapezoidalNode_left_third (a b : ℝ) (n k : ℕ) :
    (2 * intervalIntegral.trapezoidalNode a b n (3 * k) +
      intervalIntegral.trapezoidalNode a b n (3 * k + 3)) / 3 =
      intervalIntegral.trapezoidalNode a b n (3 * k + 1) := by
  simp only [intervalIntegral.trapezoidalNode_def]
  push_cast
  ring

private lemma trapezoidalNode_right_third (a b : ℝ) (n k : ℕ) :
    (intervalIntegral.trapezoidalNode a b n (3 * k) +
      2 * intervalIntegral.trapezoidalNode a b n (3 * k + 3)) / 3 =
      intervalIntegral.trapezoidalNode a b n (3 * k + 2) := by
  simp only [intervalIntegral.trapezoidalNode_def]
  push_cast
  ring

private lemma trapezoidalNode_subgrid_mem_Icc {a b : ℝ} (hab : a ≤ b) {n j m : ℕ}
    (hn : n ≠ 0) (hjm : j + m ≤ n) :
    Icc (intervalIntegral.trapezoidalNode a b n j)
      (intervalIntegral.trapezoidalNode a b n (j + m)) ⊆ Icc a b :=
  Icc_subset_Icc
    (intervalIntegral.trapezoidalNode_mem_Icc hab hn (by omega)).1
    (intervalIntegral.trapezoidalNode_mem_Icc hab hn hjm).2

private lemma sum_subgrid_integral_on {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {s n : ℕ} (hn : n ≠ 0) (hdvd : s ∣ n) :
    ∑ k ∈ Finset.range (n / s),
        ∫ x in intervalIntegral.trapezoidalNode a b n (s * k)..
            intervalIntegral.trapezoidalNode a b n (s * k + s), f x =
      ∫ x in a..b, f x := by
  have hint : ∀ k < n / s,
      IntervalIntegrable f volume
        (intervalIntegral.trapezoidalNode a b n (s * k))
        (intervalIntegral.trapezoidalNode a b n (s * (k + 1))) := fun k hk ↦ by
    have hk' : s * k + s ≤ n := by
      have := Nat.mul_div_cancel' hdvd
      nlinarith
    have hsub := trapezoidalNode_subgrid_mem_Icc hab hn (n := n) (j := s * k) (m := s) hk'
    rw [Nat.mul_add, mul_one]
    exact (hf.mono hsub).intervalIntegrable_of_Icc
      (intervalIntegral.trapezoidalNode_mono hab n (by omega))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [mul_zero, intervalIntegral.trapezoidalNode_zero, Nat.mul_div_cancel' hdvd,
    intervalIntegral.trapezoidalNode_self a b hn] at hsum
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum
  rw [Nat.mul_add, mul_one]

private lemma sum_subgrid_integral {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ)
    {s n : ℕ} (hn : n ≠ 0) (hdvd : s ∣ n) :
    ∑ k ∈ Finset.range (n / s),
        ∫ x in intervalIntegral.trapezoidalNode a b n (s * k)..
            intervalIntegral.trapezoidalNode a b n (s * k + s), f x =
      ∫ x in a..b, f x := by
  have hint : ∀ k < n / s,
      IntervalIntegrable f volume
        (intervalIntegral.trapezoidalNode a b n (s * k))
        (intervalIntegral.trapezoidalNode a b n (s * (k + 1))) :=
    fun _ _ ↦ hf.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [mul_zero, intervalIntegral.trapezoidalNode_zero, Nat.mul_div_cancel' hdvd,
    intervalIntegral.trapezoidalNode_self a b hn] at hsum
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum
  rw [Nat.mul_add, mul_one]

private lemma integral_cubic_poly (c₀ c₁ c₂ c₃ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
        c₃ * (b ^ 4 - a ^ 4) / 4 := by
  have hi : ∀ p : ℝ → ℝ, Continuous p → IntervalIntegrable p volume a b :=
    fun _ hp ↦ hp.intervalIntegrable a b
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow 2,
    intervalIntegral.integral_const_mul, integral_pow 3]
  norm_num
  ring

private lemma sum_range_split_endpoints (g : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) :
    ∑ k ∈ Finset.range m, (g k + g (k + 1)) =
      g 0 + 2 * ∑ i ∈ Finset.Ico 1 m, g i + g m := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hico : ∑ i ∈ Finset.Ico 1 (p + 1), g i = ∑ k ∈ Finset.range p, g (k + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' g p,
    Finset.sum_range_succ (fun k ↦ g (k + 1)) p, hico]
  ring

/-! ### 1. Composite Trapezoidal Bridges -/

section CompositeTrapezoidalBridges

/-- **Half-step endpoint-and-interior formula** for `intervalIntegral.compositeTrapezoidal`: for
`n ≠ 0`, `compositeTrapezoidal f a b n` equals
`((b - a) / (2 * n)) * (f x₀ + 2 ∑_{i=1}^{n-1} f xᵢ + f xₙ)`. -/
theorem compositeTrapezoidal_eq_half_step_mul (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    intervalIntegral.compositeTrapezoidal f a b n =
      ((b - a) / (2 * (n : ℝ))) *
        (f (intervalIntegral.trapezoidalNode a b n 0) +
          2 * ∑ i ∈ Finset.Ico 1 n, f (intervalIntegral.trapezoidalNode a b n i) +
          f (intervalIntegral.trapezoidalNode a b n n)) := by
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f a b hn,
    intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_zero,
    intervalIntegral.trapezoidalNode_self a b hn]
  ring

/-- **Uniform panel-pair sum formula** for `intervalIntegral.compositeTrapezoidal`: for any `n : ℕ`,
`compositeTrapezoidal f a b n = ((b - a) / (2 * n)) * ∑_{k=0}^{n-1} (f xₖ + f xₖ₊₁)`. -/
theorem compositeTrapezoidal_eq_pair_sum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    intervalIntegral.compositeTrapezoidal f a b n =
      ((b - a) / (2 * (n : ℝ))) *
        ∑ k ∈ Finset.range n,
          (f (intervalIntegral.trapezoidalNode a b n k) +
            f (intervalIntegral.trapezoidalNode a b n (k + 1))) := by
  rw [intervalIntegral.compositeTrapezoidal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.trapezoidalRule_def, trapezoidalNode_add_sub a b n k 1, Nat.cast_one,
    one_mul]
  ring

end CompositeTrapezoidalBridges

/-! ### 2. Composite Simpson's 1/3 Rule -/

section CompositeSimpson

/-- The `n`-step uniform composite Simpson's 1/3 quadrature rule on `[a, b]`, summing single-panel
Simpson rules over the `n / 2` pairs of adjacent subintervals `[x_{2k}, x_{2k+2}]`. -/
def compositeSimpson (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2),
    (intervalIntegral.trapezoidalNode a b n (2 * k + 2) -
      intervalIntegral.trapezoidalNode a b n (2 * k)) *
      simpsonAvg f (intervalIntegral.trapezoidalNode a b n (2 * k))
        (intervalIntegral.trapezoidalNode a b n (2 * k + 2))

/-- Definitional unfolding of `PaperLib.Quadrature.compositeSimpson`. -/
theorem compositeSimpson_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpson f a b n =
      ∑ k ∈ Finset.range (n / 2),
        (intervalIntegral.trapezoidalNode a b n (2 * k + 2) -
          intervalIntegral.trapezoidalNode a b n (2 * k)) *
          simpsonAvg f (intervalIntegral.trapezoidalNode a b n (2 * k))
            (intervalIntegral.trapezoidalNode a b n (2 * k + 2)) := by rfl

@[simp, grind =]
theorem compositeSimpson_zero_steps (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpson f a b 0 = 0 := by
  simp [compositeSimpson_def]

@[simp, grind =]
theorem compositeSimpson_one (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpson f a b 1 = 0 := by
  simp [compositeSimpson_def]

@[simp, grind =]
theorem compositeSimpson_two (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpson f a b 2 = (b - a) * simpsonAvg f a b := by
  rw [compositeSimpson_def]
  simp [intervalIntegral.trapezoidalNode_self a b (by decide : (2 : ℕ) ≠ 0)]

@[simp, grind =]
theorem compositeSimpson_self (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    compositeSimpson f a a n = 0 := by
  simp [compositeSimpson_def, trapezoidalNode_sub_self]

@[simp, grind =]
theorem compositeSimpson_const_zero (a b : ℝ) (n : ℕ) :
    compositeSimpson (fun _ ↦ 0) a b n = 0 := by
  simp [compositeSimpson_def]

@[simp]
theorem compositeSimpson_add (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpson (fun x ↦ f x + g x) a b n =
      compositeSimpson f a b n + compositeSimpson g a b n := by
  simp only [compositeSimpson_def, simpsonAvg_add, mul_add, Finset.sum_add_distrib]

@[simp]
theorem compositeSimpson_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpson (fun x ↦ c * f x) a b n = c * compositeSimpson f a b n := by
  rw [compositeSimpson_def, compositeSimpson_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [simpsonAvg_smul]
  ring

@[simp]
theorem compositeSimpson_neg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpson (fun x ↦ -f x) a b n = -compositeSimpson f a b n := by
  have h := compositeSimpson_smul (-1) f a b n
  simpa using h

@[simp]
theorem compositeSimpson_sub (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpson (fun x ↦ f x - g x) a b n =
      compositeSimpson f a b n - compositeSimpson g a b n := by
  simp only [compositeSimpson_def, simpsonAvg_sub, mul_sub, Finset.sum_sub_distrib]

/-- Exactness of `PaperLib.Quadrature.compositeSimpson` on constant functions for even `n ≠ 0`. -/
theorem compositeSimpson_const (c a b : ℝ) {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    compositeSimpson (fun _ ↦ c) a b n = (b - a) * c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2m : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by
    exact_mod_cast (mul_comm (n / 2) 2).trans (Nat.two_mul_div_two_of_even hneven)
  rw [compositeSimpson_def]
  simp_rw [simpsonAvg_const, trapezoidalNode_add_sub a b n _ 2, Nat.cast_ofNat]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    ((n / 2 : ℕ) : ℝ) * (2 * ((b - a) / (n : ℝ)) * c)
        = (((n / 2 : ℕ) : ℝ) * 2) * ((b - a) / (n : ℝ)) * c := by ring
    _ = (n : ℝ) * ((b - a) / (n : ℝ)) * c := by rw [h2m]
    _ = (b - a) * c := by field_simp

/-- **Degree-$\le 3$ polynomial exactness** of `PaperLib.Quadrature.compositeSimpson` for even `n ≠
0`. -/
theorem compositeSimpson_cubic_poly (c₀ c₁ c₂ c₃ a b : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hneven : Even n) :
    compositeSimpson (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b n =
      ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  rw [compositeSimpson_def]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (sum_subgrid_integral (by fun_prop) a b hn (even_iff_two_dvd.mp hneven))
  exact mul_simpsonAvg_cubic_poly
    (intervalIntegral.trapezoidalNode a b n (2 * k))
    (intervalIntegral.trapezoidalNode a b n (2 * k + 2))
    c₀ c₁ c₂ c₃

/-- Exactness of `PaperLib.Quadrature.compositeSimpson` on affine functions `x ↦ c * x + d` for even
`n ≠ 0`. -/
theorem compositeSimpson_affine (c d a b : ℝ) {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    compositeSimpson (fun x ↦ c * x + d) a b n = ∫ x in a..b, (c * x + d) := by
  have h := compositeSimpson_cubic_poly d c 0 0 a b hn hneven
  simp only [zero_mul, add_zero] at h
  simpa only [add_comm d (c * _)] using h

/-- Monotonicity of `PaperLib.Quadrature.compositeSimpson` when `a ≤ b` and `f ≤ g` on `Icc a b`. -/
theorem compositeSimpson_mono {f g : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    compositeSimpson f a b n ≤ compositeSimpson g a b n := by
  rw [compositeSimpson_def, compositeSimpson_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < n / 2 := Finset.mem_range.mp hk
  have hn0 : n ≠ 0 := by rintro rfl; simp at hk_lt
  have hsub := trapezoidalNode_subgrid_mem_Icc hab hn0 (n := n) (j := 2 * k) (m := 2) (by omega)
  have hle : intervalIntegral.trapezoidalNode a b n (2 * k) ≤
      intervalIntegral.trapezoidalNode a b n (2 * k + 2) :=
    intervalIntegral.trapezoidalNode_mono hab n (by omega)
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hle)
  rw [simpsonAvg_def, simpsonAvg_def]
  have h0 : f (intervalIntegral.trapezoidalNode a b n (2 * k)) ≤
      g (intervalIntegral.trapezoidalNode a b n (2 * k)) :=
    hfg _ (hsub (left_mem_Icc.mpr hle))
  have hm : f ((intervalIntegral.trapezoidalNode a b n (2 * k) +
      intervalIntegral.trapezoidalNode a b n (2 * k + 2)) / 2) ≤
      g ((intervalIntegral.trapezoidalNode a b n (2 * k) +
      intervalIntegral.trapezoidalNode a b n (2 * k + 2)) / 2) :=
    hfg _ (hsub ⟨by linarith, by linarith⟩)
  have h2 : f (intervalIntegral.trapezoidalNode a b n (2 * k + 2)) ≤
      g (intervalIntegral.trapezoidalNode a b n (2 * k + 2)) :=
    hfg _ (hsub (right_mem_Icc.mpr hle))
  linarith

/-- **Panel-sum representation** of `PaperLib.Quadrature.compositeSimpson` over `k ∈ Finset.range (n
/ 2)`:
`compositeSimpson f a b n` equals
`((b - a) / (3 * n)) * ∑_{k=0}^{n/2 - 1} (f x_{2k} + 4 f x_{2k+1} + f x_{2k+2})`. -/
theorem compositeSimpson_eq_panel_sum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpson f a b n =
      ((b - a) / (3 * (n : ℝ))) *
        ∑ k ∈ Finset.range (n / 2),
          (f (intervalIntegral.trapezoidalNode a b n (2 * k)) +
            4 * f (intervalIntegral.trapezoidalNode a b n (2 * k + 1)) +
            f (intervalIntegral.trapezoidalNode a b n (2 * k + 2))) := by
  rw [compositeSimpson_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trapezoidalNode_add_sub a b n (2 * k) 2, simpsonAvg_def,
    trapezoidalNode_midpoint_even a b n k, Nat.cast_ofNat]
  ring

/-- **Alternating $(1, 4, 2, \dots, 4, 1)$ weighted-sum representation** of
`PaperLib.Quadrature.compositeSimpson` for `n ≠ 0` and `Even n`. -/
theorem compositeSimpson_eq_weighted_sum (f : ℝ → ℝ) (a b : ℝ) {n : ℕ}
    (hn : n ≠ 0) (hneven : Even n) :
    compositeSimpson f a b n =
      ((b - a) / (3 * (n : ℝ))) *
        (f (intervalIntegral.trapezoidalNode a b n 0) +
          2 * ∑ i ∈ Finset.Ico 1 (n / 2), f (intervalIntegral.trapezoidalNode a b n (2 * i)) +
          4 * ∑ i ∈ Finset.Ico 1 (n / 2 + 1),
            f (intervalIntegral.trapezoidalNode a b n (2 * i - 1)) +
          f (intervalIntegral.trapezoidalNode a b n n)) := by
  rw [compositeSimpson_eq_panel_sum f a b n]
  congr 1
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hneven
  have hm_ne : n / 2 ≠ 0 := by omega
  have hsplit : ∑ k ∈ Finset.range (n / 2),
      (f (intervalIntegral.trapezoidalNode a b n (2 * k)) +
        4 * f (intervalIntegral.trapezoidalNode a b n (2 * k + 1)) +
        f (intervalIntegral.trapezoidalNode a b n (2 * k + 2))) =
      (∑ k ∈ Finset.range (n / 2),
        (f (intervalIntegral.trapezoidalNode a b n (2 * k)) +
          f (intervalIntegral.trapezoidalNode a b n (2 * (k + 1))))) +
      4 * ∑ k ∈ Finset.range (n / 2), f (intervalIntegral.trapezoidalNode a b n (2 * k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.mul_add, mul_one]
    ring
  have heven_sum : ∑ k ∈ Finset.range (n / 2),
      (f (intervalIntegral.trapezoidalNode a b n (2 * k)) +
        f (intervalIntegral.trapezoidalNode a b n (2 * (k + 1)))) =
      f (intervalIntegral.trapezoidalNode a b n 0) +
        2 * ∑ i ∈ Finset.Ico 1 (n / 2), f (intervalIntegral.trapezoidalNode a b n (2 * i)) +
        f (intervalIntegral.trapezoidalNode a b n n) := by
    simpa only [mul_zero, Nat.two_mul_div_two_of_even hneven] using
      sum_range_split_endpoints (fun k ↦ f (intervalIntegral.trapezoidalNode a b n (2 * k))) hm_ne
  have hodd_sum : ∑ i ∈ Finset.Ico 1 (n / 2 + 1),
      f (intervalIntegral.trapezoidalNode a b n (2 * i - 1)) =
      ∑ k ∈ Finset.range (n / 2), f (intervalIntegral.trapezoidalNode a b n (2 * k + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    omega
  rw [hsplit, heven_sum, hodd_sum]
  ring

/-- **Composite $O(h^4)$ Simpson error bound**: for `a ≤ b`, `n ≠ 0`, `Even n`, `f` of class
`C^4` on `Icc a b` with `|iteratedDeriv 4 f x| ≤ M` on `Icc a b`,
`|(∫ x in a..b, f x) - compositeSimpson f a b n| ≤ M * (b - a) ^ 5 / (180 * (n : ℝ) ^ 4)`. -/
theorem abs_integral_sub_compositeSimpson_le {f : ℝ → ℝ} {a b M : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : n ≠ 0) (hneven : Even n)
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDeriv 4 f x| ≤ M) :
    |(∫ x in a..b, f x) - compositeSimpson f a b n| ≤
      M * (b - a) ^ 5 / (180 * (n : ℝ) ^ 4) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsplit : ∫ x in a..b, f x =
        ∑ k ∈ Finset.range (n / 2),
          ∫ x in intervalIntegral.trapezoidalNode a b n (2 * k)..
              intervalIntegral.trapezoidalNode a b n (2 * k + 2), f x :=
      (sum_subgrid_integral_on hab hf.continuousOn hn (even_iff_two_dvd.mp hneven)).symm
    have hpanel : ∀ k ∈ Finset.range (n / 2),
        |(∫ x in intervalIntegral.trapezoidalNode a b n (2 * k)..
              intervalIntegral.trapezoidalNode a b n (2 * k + 2), f x) -
            (intervalIntegral.trapezoidalNode a b n (2 * k + 2) -
              intervalIntegral.trapezoidalNode a b n (2 * k)) *
              simpsonAvg f (intervalIntegral.trapezoidalNode a b n (2 * k))
                (intervalIntegral.trapezoidalNode a b n (2 * k + 2))| ≤
          (2 * ((b - a) / (n : ℝ))) ^ 5 / 2880 * M := by
      intro k hk
      have hk_lt : k < n / 2 := Finset.mem_range.mp hk
      have hsub := trapezoidalNode_subgrid_mem_Icc hab hn (n := n) (j := 2 * k) (m := 2) (by omega)
      have hdiff_eq : intervalIntegral.trapezoidalNode a b n (2 * k + 2) -
          intervalIntegral.trapezoidalNode a b n (2 * k) = 2 * ((b - a) / (n : ℝ)) := by
        simpa only [Nat.cast_ofNat] using trapezoidalNode_add_sub a b n (2 * k) 2
      have hlt : intervalIntegral.trapezoidalNode a b n (2 * k) <
          intervalIntegral.trapezoidalNode a b n (2 * k + 2) := by
        rw [← sub_pos, hdiff_eq]
        positivity
      have herr := abs_simpsonError_le_of_iteratedDeriv_four hlt
        (hf.continuousOn.mono hsub)
        ((hf.mono hsub).mono Ioo_subset_Icc_self)
        (fun x hx ↦ hM x (hsub (Ioo_subset_Icc_self hx)))
      rw [abs_sub_comm, ← mul_simpsonError hlt.ne, abs_mul, abs_of_pos (sub_pos.mpr hlt),
        hdiff_eq]
      exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans_eq (by rw [hdiff_eq]; ring)
    have h2m : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by
      exact_mod_cast (mul_comm (n / 2) 2).trans (Nat.two_mul_div_two_of_even hneven)
    rw [hsplit, compositeSimpson_def, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range (n / 2),
          ((∫ x in intervalIntegral.trapezoidalNode a b n (2 * k)..
                intervalIntegral.trapezoidalNode a b n (2 * k + 2), f x) -
            (intervalIntegral.trapezoidalNode a b n (2 * k + 2) -
              intervalIntegral.trapezoidalNode a b n (2 * k)) *
              simpsonAvg f (intervalIntegral.trapezoidalNode a b n (2 * k))
                (intervalIntegral.trapezoidalNode a b n (2 * k + 2)))|
          ≤ ∑ k ∈ Finset.range (n / 2),
              |(∫ x in intervalIntegral.trapezoidalNode a b n (2 * k)..
                    intervalIntegral.trapezoidalNode a b n (2 * k + 2), f x) -
                (intervalIntegral.trapezoidalNode a b n (2 * k + 2) -
                  intervalIntegral.trapezoidalNode a b n (2 * k)) *
                  simpsonAvg f (intervalIntegral.trapezoidalNode a b n (2 * k))
                    (intervalIntegral.trapezoidalNode a b n (2 * k + 2))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (n / 2), ((2 * ((b - a) / (n : ℝ))) ^ 5 / 2880 * M) :=
            Finset.sum_le_sum hpanel
      _ = ((n / 2 : ℕ) : ℝ) * ((2 * ((b - a) / (n : ℝ))) ^ 5 / 2880 * M) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = M * (b - a) ^ 5 / (180 * (n : ℝ) ^ 4) := by
            have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by linarith
            rw [hhalf]
            field_simp
            ring

/-- **Quartic sharpness witness** for `PaperLib.Quadrature.abs_integral_sub_compositeSimpson_le`:
for
`f x = x ^ 4` on `[0, 1]` (`iteratedDeriv 4 f = 24`) and even `n ≠ 0`,
`(∫ x in 0..1, x ^ 4) - compositeSimpson (fun x ↦ x ^ 4) 0 1 n = -(2 / (15 * n ^ 4))`,
whose magnitude `2 / (15 * n ^ 4) = 24 * (1 - 0) ^ 5 / (180 * n ^ 4)` attains the error bound
with exact equality. -/
theorem integral_sub_compositeSimpson_pow_four_unit {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    (∫ x in (0 : ℝ)..1, x ^ 4) - compositeSimpson (fun x ↦ x ^ 4) 0 1 n =
      -(2 / (15 * (n : ℝ) ^ 4)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2m : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by
    exact_mod_cast (mul_comm (n / 2) 2).trans (Nat.two_mul_div_two_of_even hneven)
  have hsum : compositeSimpson (fun x ↦ x ^ 4) 0 1 n - ∫ x in (0 : ℝ)..1, x ^ 4 =
      2 / (15 * (n : ℝ) ^ 4) := by
    have hint : ∫ x in (0 : ℝ)..1, (x : ℝ) ^ 4 =
        ∑ k ∈ Finset.range (n / 2),
          ∫ x in intervalIntegral.trapezoidalNode 0 1 n (2 * k)..
              intervalIntegral.trapezoidalNode 0 1 n (2 * k + 2), x ^ 4 :=
      (sum_subgrid_integral (by fun_prop) 0 1 hn (even_iff_two_dvd.mp hneven)).symm
    rw [compositeSimpson_def, hint, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (n / 2),
        (intervalIntegral.trapezoidalNode 0 1 n (2 * k + 2) -
          intervalIntegral.trapezoidalNode 0 1 n (2 * k)) *
          simpsonAvg (fun x ↦ x ^ 4)
            (intervalIntegral.trapezoidalNode 0 1 n (2 * k))
            (intervalIntegral.trapezoidalNode 0 1 n (2 * k + 2)) -
          ∫ x in intervalIntegral.trapezoidalNode 0 1 n (2 * k)..
              intervalIntegral.trapezoidalNode 0 1 n (2 * k + 2), x ^ 4 =
        (2 / (n : ℝ)) ^ 5 / 120 := by
      intro k _
      rw [mul_simpsonAvg_sub_integral_pow_four]
      have hdiff : intervalIntegral.trapezoidalNode 0 1 n (2 * k + 2) -
          intervalIntegral.trapezoidalNode 0 1 n (2 * k) = 2 / (n : ℝ) := by
        rw [trapezoidalNode_add_sub 0 1 n (2 * k) 2]
        ring
      rw [hdiff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by linarith
    rw [hhalf]
    field_simp
    ring
  linarith

end CompositeSimpson

/-! ### 3. Single-Panel and Composite Simpson's 3/8 Rule -/

section SimpsonThreeEighths

/-- The single-panel Simpson's 3/8 quadrature average
`(1 / 8) * (f a + 3 * f ((2 * a + b) / 3) + 3 * f ((a + 2 * b) / 3) + f b)` on `[a, b]`. -/
def simpsonThreeEighthsAvg (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (f a + 3 * f ((2 * a + b) / 3) + 3 * f ((a + 2 * b) / 3) + f b)

/-- Definitional unfolding of `PaperLib.Quadrature.simpsonThreeEighthsAvg`. -/
theorem simpsonThreeEighthsAvg_def (f : ℝ → ℝ) (a b : ℝ) :
    simpsonThreeEighthsAvg f a b =
      (1 / 8 : ℝ) * (f a + 3 * f ((2 * a + b) / 3) + 3 * f ((a + 2 * b) / 3) + f b) := by rfl

/-- Endpoint symmetry of `PaperLib.Quadrature.simpsonThreeEighthsAvg`. -/
theorem simpsonThreeEighthsAvg_comm (f : ℝ → ℝ) (a b : ℝ) :
    simpsonThreeEighthsAvg f b a = simpsonThreeEighthsAvg f a b := by
  rw [simpsonThreeEighthsAvg_def, simpsonThreeEighthsAvg_def,
    show (2 * b + a) / 3 = (a + 2 * b) / 3 by ring,
    show (b + 2 * a) / 3 = (2 * a + b) / 3 by ring]
  ring

@[simp, grind =]
theorem simpsonThreeEighthsAvg_self (f : ℝ → ℝ) (a : ℝ) :
    simpsonThreeEighthsAvg f a a = f a := by
  rw [simpsonThreeEighthsAvg_def, show (2 * a + a) / 3 = a by ring,
    show (a + 2 * a) / 3 = a by ring]
  ring

@[simp]
theorem simpsonThreeEighthsAvg_const (c a b : ℝ) :
    simpsonThreeEighthsAvg (fun _ ↦ c) a b = c := by
  rw [simpsonThreeEighthsAvg_def]
  ring

@[simp]
theorem simpsonThreeEighthsAvg_add (f g : ℝ → ℝ) (a b : ℝ) :
    simpsonThreeEighthsAvg (fun x ↦ f x + g x) a b =
      simpsonThreeEighthsAvg f a b + simpsonThreeEighthsAvg g a b := by
  simp only [simpsonThreeEighthsAvg_def]
  ring

@[simp]
theorem simpsonThreeEighthsAvg_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    simpsonThreeEighthsAvg (fun x ↦ c * f x) a b = c * simpsonThreeEighthsAvg f a b := by
  simp only [simpsonThreeEighthsAvg_def]
  ring

@[simp]
theorem simpsonThreeEighthsAvg_neg (f : ℝ → ℝ) (a b : ℝ) :
    simpsonThreeEighthsAvg (fun x ↦ -f x) a b = -simpsonThreeEighthsAvg f a b := by
  simp only [simpsonThreeEighthsAvg_def]
  ring

@[simp]
theorem simpsonThreeEighthsAvg_sub (f g : ℝ → ℝ) (a b : ℝ) :
    simpsonThreeEighthsAvg (fun x ↦ f x - g x) a b =
      simpsonThreeEighthsAvg f a b - simpsonThreeEighthsAvg g a b := by
  simp only [simpsonThreeEighthsAvg_def]
  ring

/-- Monotonicity of `PaperLib.Quadrature.simpsonThreeEighthsAvg` when `a ≤ b` and `f ≤ g` on `Icc a
b`. -/
theorem simpsonThreeEighthsAvg_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    simpsonThreeEighthsAvg f a b ≤ simpsonThreeEighthsAvg g a b := by
  have ha : f a ≤ g a := hfg a (left_mem_Icc.mpr hab)
  have hm1 : f ((2 * a + b) / 3) ≤ g ((2 * a + b) / 3) :=
    hfg _ ⟨by linarith, by linarith⟩
  have hm2 : f ((a + 2 * b) / 3) ≤ g ((a + 2 * b) / 3) :=
    hfg _ ⟨by linarith, by linarith⟩
  have hb : f b ≤ g b := hfg b (right_mem_Icc.mpr hab)
  rw [simpsonThreeEighthsAvg_def, simpsonThreeEighthsAvg_def]
  linarith

/-- **Degree-$\le 3$ polynomial exactness** of `PaperLib.Quadrature.simpsonThreeEighthsAvg`: for
every
cubic polynomial `x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3` and arbitrary `a, b : ℝ`,
`(b - a) * simpsonThreeEighthsAvg (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b =
  ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)`. -/
theorem simpsonThreeEighthsAvg_cubic_poly (c₀ c₁ c₂ c₃ a b : ℝ) :
    (b - a) *
        simpsonThreeEighthsAvg (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b =
      ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  rw [integral_cubic_poly, simpsonThreeEighthsAvg_def]
  ring

/-- The `n`-step uniform composite Simpson's 3/8 quadrature rule on `[a, b]`, summing single-panel
Simpson's 3/8 rules over the `n / 3` triples of adjacent subintervals `[x_{3k}, x_{3k+3}]`. -/
def compositeSimpsonThreeEighths (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n / 3),
    (intervalIntegral.trapezoidalNode a b n (3 * k + 3) -
      intervalIntegral.trapezoidalNode a b n (3 * k)) *
      simpsonThreeEighthsAvg f (intervalIntegral.trapezoidalNode a b n (3 * k))
        (intervalIntegral.trapezoidalNode a b n (3 * k + 3))

/-- Definitional unfolding of `PaperLib.Quadrature.compositeSimpsonThreeEighths`. -/
theorem compositeSimpsonThreeEighths_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths f a b n =
      ∑ k ∈ Finset.range (n / 3),
        (intervalIntegral.trapezoidalNode a b n (3 * k + 3) -
          intervalIntegral.trapezoidalNode a b n (3 * k)) *
          simpsonThreeEighthsAvg f (intervalIntegral.trapezoidalNode a b n (3 * k))
            (intervalIntegral.trapezoidalNode a b n (3 * k + 3)) := by rfl

@[simp, grind =]
theorem compositeSimpsonThreeEighths_zero_steps (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpsonThreeEighths f a b 0 = 0 := by
  simp [compositeSimpsonThreeEighths_def]

@[simp, grind =]
theorem compositeSimpsonThreeEighths_one (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpsonThreeEighths f a b 1 = 0 := by
  simp [compositeSimpsonThreeEighths_def]

@[simp, grind =]
theorem compositeSimpsonThreeEighths_two (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpsonThreeEighths f a b 2 = 0 := by
  simp [compositeSimpsonThreeEighths_def]

@[simp, grind =]
theorem compositeSimpsonThreeEighths_three (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpsonThreeEighths f a b 3 = (b - a) * simpsonThreeEighthsAvg f a b := by
  rw [compositeSimpsonThreeEighths_def]
  simp [intervalIntegral.trapezoidalNode_self a b (by decide : (3 : ℕ) ≠ 0)]

@[simp, grind =]
theorem compositeSimpsonThreeEighths_self (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths f a a n = 0 := by
  simp [compositeSimpsonThreeEighths_def, trapezoidalNode_sub_self]

@[simp, grind =]
theorem compositeSimpsonThreeEighths_const_zero (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths (fun _ ↦ 0) a b n = 0 := by
  simp [compositeSimpsonThreeEighths_def]

@[simp]
theorem compositeSimpsonThreeEighths_add (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths (fun x ↦ f x + g x) a b n =
      compositeSimpsonThreeEighths f a b n + compositeSimpsonThreeEighths g a b n := by
  simp only [compositeSimpsonThreeEighths_def, simpsonThreeEighthsAvg_add, mul_add,
    Finset.sum_add_distrib]

@[simp]
theorem compositeSimpsonThreeEighths_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths (fun x ↦ c * f x) a b n =
      c * compositeSimpsonThreeEighths f a b n := by
  rw [compositeSimpsonThreeEighths_def, compositeSimpsonThreeEighths_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [simpsonThreeEighthsAvg_smul]
  ring

@[simp]
theorem compositeSimpsonThreeEighths_neg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths (fun x ↦ -f x) a b n =
      -compositeSimpsonThreeEighths f a b n := by
  have h := compositeSimpsonThreeEighths_smul (-1) f a b n
  simpa using h

@[simp]
theorem compositeSimpsonThreeEighths_sub (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths (fun x ↦ f x - g x) a b n =
      compositeSimpsonThreeEighths f a b n - compositeSimpsonThreeEighths g a b n := by
  simp only [compositeSimpsonThreeEighths_def, simpsonThreeEighthsAvg_sub, mul_sub,
    Finset.sum_sub_distrib]

/-- Exactness of `PaperLib.Quadrature.compositeSimpsonThreeEighths` on constant functions for `n ≠
0` with
`3 ∣ n`. -/
theorem compositeSimpsonThreeEighths_const (c a b : ℝ) {n : ℕ} (hn : n ≠ 0) (hdvd : 3 ∣ n) :
    compositeSimpsonThreeEighths (fun _ ↦ c) a b n = (b - a) * c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h3m : ((n / 3 : ℕ) : ℝ) * 3 = (n : ℝ) := by
    exact_mod_cast (mul_comm (n / 3) 3).trans (Nat.mul_div_cancel' hdvd)
  rw [compositeSimpsonThreeEighths_def]
  simp_rw [simpsonThreeEighthsAvg_const, trapezoidalNode_add_sub a b n _ 3, Nat.cast_ofNat]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    ((n / 3 : ℕ) : ℝ) * (3 * ((b - a) / (n : ℝ)) * c)
        = (((n / 3 : ℕ) : ℝ) * 3) * ((b - a) / (n : ℝ)) * c := by ring
    _ = (n : ℝ) * ((b - a) / (n : ℝ)) * c := by rw [h3m]
    _ = (b - a) * c := by field_simp

/-- **Degree-$\le 3$ polynomial exactness** of `PaperLib.Quadrature.compositeSimpsonThreeEighths`
for
`n ≠ 0` with `3 ∣ n`. -/
theorem compositeSimpsonThreeEighths_cubic_poly (c₀ c₁ c₂ c₃ a b : ℝ) {n : ℕ}
    (hn : n ≠ 0) (hdvd : 3 ∣ n) :
    compositeSimpsonThreeEighths (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) a b n =
      ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  rw [compositeSimpsonThreeEighths_def]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (sum_subgrid_integral (by fun_prop) a b hn hdvd)
  exact simpsonThreeEighthsAvg_cubic_poly c₀ c₁ c₂ c₃
    (intervalIntegral.trapezoidalNode a b n (3 * k))
    (intervalIntegral.trapezoidalNode a b n (3 * k + 3))

/-- Exactness of `PaperLib.Quadrature.compositeSimpsonThreeEighths` on affine functions `x ↦ c * x +
d` for
`n ≠ 0` with `3 ∣ n`. -/
theorem compositeSimpsonThreeEighths_affine (c d a b : ℝ) {n : ℕ} (hn : n ≠ 0) (hdvd : 3 ∣ n) :
    compositeSimpsonThreeEighths (fun x ↦ c * x + d) a b n = ∫ x in a..b, (c * x + d) := by
  have h := compositeSimpsonThreeEighths_cubic_poly d c 0 0 a b hn hdvd
  simp only [zero_mul, add_zero] at h
  simpa only [add_comm d (c * _)] using h

/-- Monotonicity of `PaperLib.Quadrature.compositeSimpsonThreeEighths` when `a ≤ b` and `f ≤ g` on
`Icc a b`. -/
theorem compositeSimpsonThreeEighths_mono {f g : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    compositeSimpsonThreeEighths f a b n ≤ compositeSimpsonThreeEighths g a b n := by
  rw [compositeSimpsonThreeEighths_def, compositeSimpsonThreeEighths_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < n / 3 := Finset.mem_range.mp hk
  have hn0 : n ≠ 0 := by rintro rfl; simp at hk_lt
  have hsub := trapezoidalNode_subgrid_mem_Icc hab hn0 (n := n) (j := 3 * k) (m := 3) (by omega)
  have hle : intervalIntegral.trapezoidalNode a b n (3 * k) ≤
      intervalIntegral.trapezoidalNode a b n (3 * k + 3) :=
    intervalIntegral.trapezoidalNode_mono hab n (by omega)
  exact mul_le_mul_of_nonneg_left
    (simpsonThreeEighthsAvg_mono hle fun x hx ↦ hfg x (hsub hx))
    (sub_nonneg.mpr hle)

/-- **Panel-sum representation** of `PaperLib.Quadrature.compositeSimpsonThreeEighths` over
`k ∈ Finset.range (n / 3)`. -/
theorem compositeSimpsonThreeEighths_eq_panel_sum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths f a b n =
      (3 * (b - a) / (8 * (n : ℝ))) *
        ∑ k ∈ Finset.range (n / 3),
          (f (intervalIntegral.trapezoidalNode a b n (3 * k)) +
            3 * f (intervalIntegral.trapezoidalNode a b n (3 * k + 1)) +
            3 * f (intervalIntegral.trapezoidalNode a b n (3 * k + 2)) +
            f (intervalIntegral.trapezoidalNode a b n (3 * k + 3))) := by
  rw [compositeSimpsonThreeEighths_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trapezoidalNode_add_sub a b n (3 * k) 3, simpsonThreeEighthsAvg_def,
    trapezoidalNode_left_third a b n k, trapezoidalNode_right_third a b n k, Nat.cast_ofNat]
  ring

/-- **1-indexed panel-weighted sum representation** of
`PaperLib.Quadrature.compositeSimpsonThreeEighths`
over `i ∈ Finset.Ico 1 (n / 3 + 1)` with nodes `3 * i - 3`, `3 * i - 2`, `3 * i - 1`, `3 * i`. -/
theorem compositeSimpsonThreeEighths_eq_weighted_sum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    compositeSimpsonThreeEighths f a b n =
      (3 * (b - a) / (8 * (n : ℝ))) *
        ∑ i ∈ Finset.Ico 1 (n / 3 + 1),
          (f (intervalIntegral.trapezoidalNode a b n (3 * i - 3)) +
            3 * f (intervalIntegral.trapezoidalNode a b n (3 * i - 2)) +
            3 * f (intervalIntegral.trapezoidalNode a b n (3 * i - 1)) +
            f (intervalIntegral.trapezoidalNode a b n (3 * i))) := by
  rw [compositeSimpsonThreeEighths_eq_panel_sum f a b n]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : 3 * (1 + k) - 3 = 3 * k := by omega
  have h1 : 3 * (1 + k) - 2 = 3 * k + 1 := by omega
  have h2 : 3 * (1 + k) - 1 = 3 * k + 2 := by omega
  have h3 : 3 * (1 + k) = 3 * k + 3 := by omega
  rw [h0, h1, h2, h3]

/-- **Expanded endpoint-and-interior weighted sum** of
`PaperLib.Quadrature.compositeSimpsonThreeEighths`
with boundary weight `1`, interior $3$-panel junction weight `2`, and interior weight `3` for
`n ≠ 0` with `3 ∣ n`. -/
theorem compositeSimpsonThreeEighths_eq_endpoint_weighted_sum (f : ℝ → ℝ) (a b : ℝ) {n : ℕ}
    (hn : n ≠ 0) (hdvd : 3 ∣ n) :
    compositeSimpsonThreeEighths f a b n =
      (3 * (b - a) / (8 * (n : ℝ))) *
        (f (intervalIntegral.trapezoidalNode a b n 0) +
          2 * ∑ i ∈ Finset.Ico 1 (n / 3), f (intervalIntegral.trapezoidalNode a b n (3 * i)) +
          3 * ∑ i ∈ Finset.Ico 1 (n / 3 + 1),
            (f (intervalIntegral.trapezoidalNode a b n (3 * i - 2)) +
              f (intervalIntegral.trapezoidalNode a b n (3 * i - 1))) +
          f (intervalIntegral.trapezoidalNode a b n n)) := by
  rw [compositeSimpsonThreeEighths_eq_weighted_sum f a b n]
  congr 1
  have hm_ne : n / 3 ≠ 0 := by
    obtain ⟨m, rfl⟩ := hdvd
    omega
  have hsplit : ∑ i ∈ Finset.Ico 1 (n / 3 + 1),
      (f (intervalIntegral.trapezoidalNode a b n (3 * i - 3)) +
        3 * f (intervalIntegral.trapezoidalNode a b n (3 * i - 2)) +
        3 * f (intervalIntegral.trapezoidalNode a b n (3 * i - 1)) +
        f (intervalIntegral.trapezoidalNode a b n (3 * i))) =
      (∑ k ∈ Finset.range (n / 3),
        (f (intervalIntegral.trapezoidalNode a b n (3 * k)) +
          f (intervalIntegral.trapezoidalNode a b n (3 * (k + 1))))) +
      3 * ∑ i ∈ Finset.Ico 1 (n / 3 + 1),
        (f (intervalIntegral.trapezoidalNode a b n (3 * i - 2)) +
          f (intervalIntegral.trapezoidalNode a b n (3 * i - 1))) := by
    have hr : ∑ k ∈ Finset.range (n / 3),
        (f (intervalIntegral.trapezoidalNode a b n (3 * k)) +
          f (intervalIntegral.trapezoidalNode a b n (3 * (k + 1)))) =
        ∑ i ∈ Finset.Ico 1 (n / 3 + 1),
          (f (intervalIntegral.trapezoidalNode a b n (3 * i - 3)) +
            f (intervalIntegral.trapezoidalNode a b n (3 * i))) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h0 : 3 * (1 + k) - 3 = 3 * k := by omega
      have h3 : 3 * (1 + k) = 3 * (k + 1) := by omega
      rw [h0, h3]
    rw [hr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hend : ∑ k ∈ Finset.range (n / 3),
      (f (intervalIntegral.trapezoidalNode a b n (3 * k)) +
        f (intervalIntegral.trapezoidalNode a b n (3 * (k + 1)))) =
      f (intervalIntegral.trapezoidalNode a b n 0) +
        2 * ∑ i ∈ Finset.Ico 1 (n / 3), f (intervalIntegral.trapezoidalNode a b n (3 * i)) +
        f (intervalIntegral.trapezoidalNode a b n n) := by
    simpa only [mul_zero, Nat.mul_div_cancel' hdvd] using
      sum_range_split_endpoints (fun k ↦ f (intervalIntegral.trapezoidalNode a b n (3 * k))) hm_ne
  rw [hsplit, hend]
  ring

end SimpsonThreeEighths

end PaperLib.Quadrature
