module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineThetaBounds
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.HigherDerivatives

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weight-4 Theta Tail $\nu(X)$, Dirichlet-Kernel Bounds, and Global Derivative Quotients

Building on `Real.jacobiTheta₂Cos` and `Real.jacobiThetaMu` ($\mu(X)$), this module introduces the
weight-$4$ shifted Fourier tail `Real.jacobiThetaNu` ($\nu(X)$), establishes quantitative
geometric-tail and degree-$5$ Taylor bounds at $X = 1 / 5, 3 / 10, 1 / 2$, proves polynomial bounds
for normalized Dirichlet-kernel ratios and their derivatives, and deduces global $X > 0$ strict
sign determination and harmonic quotient bounds $|\partial_Y \vartheta(X; k Y) /
\partial_Y \vartheta(X; Y)|$.

## Main declarations

- `Real.jacobiThetaNu`, `Real.jacobiThetaNu_def`: weight-$4$ shifted Fourier tail
  $\nu(X) = \sum_{n = 2}^{\infty} n^4 e^{-\pi (n^2 - 1) X}$, together with summability,
  antitonicity, comparison `Real.jacobiThetaMu_le_jacobiThetaNu`, and explicit bounds
  (`Real.jacobiThetaMu_one_fifth_lt`, `Real.one_sub_jacobiThetaMu_pos`,
  `Real.jacobiThetaNu_three_tenths_lt_one`, `Real.one_sub_jacobiThetaNu_pos`,
  `Real.jacobiThetaMu_jacobiThetaNu_half_lt`,
  `Real.jacobiThetaMu_jacobiThetaNu_tail4_one_fifth_lt`).
- `Real.summable_and_tsum_le_geom`, `Real.tsum_nat_peel_le_geom`,
  `Real.exp_neg_pi_mul_lt_of_bound`: geometric tail certificates and degree-$5$ Taylor exponential
  bounds.
- `Real.abs_sin_nat_mul_div_sin_le`, `Real.abs_sin_nat_mul_div_mul_sin_le_one`,
  `Real.one_sub_sin_nat_mul_div_nonneg`, `Real.one_sub_sin_nat_mul_div_le`,
  `Real.abs_deriv_sin_nat_mul_div_sin_div_sin_le`: Dirichlet-kernel ratio and derivative bounds.
- `Real.jacobiThetaDerivUpperLarge`, `Real.jacobiThetaDerivLowerLarge`,
  `Real.jacobiThetaDerivUpperSmall`, `Real.jacobiThetaDerivLowerSmall`,
  `Real.deriv_jacobiTheta₂Cos_right_neg_of_pos_of_sin_pos`,
  `Real.deriv_jacobiTheta₂Cos_right_pos_of_pos_of_sin_neg`,
  `Real.abs_deriv_jacobiTheta₂Cos_right_div_le_of_one_fifth_le`,
  `Real.abs_deriv_jacobiTheta₂Cos_right_div_le_of_lt_pi_div`: derivative envelopes, global $X > 0$
  strict sign, and harmonic quotient bounds.

## References

* Senping Luo, Juncheng Wei, *On lattice hexagonal crystallization for non-monotone potentials*,
  arXiv:2302.05042 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Real

namespace Real

/-! ### Weight-$4$ Shifted Tail Series $\nu(X)$ -/

/-- The weight-$4$ shifted Fourier tail
$\nu(X) = \sum_{n = 2}^{\infty} n^4 e^{-\pi (n^2 - 1) X}$ (indexed via $n \mapsto n + 2$). -/
def jacobiThetaNu (X : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X)

/-- Definitional unfolding of `Real.jacobiThetaNu`. -/
lemma jacobiThetaNu_def (X : ℝ) :
    jacobiThetaNu X =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := rfl

/-- Summability of $(n + 2)^k e^{-\pi ((n + 2)^2 - 1) X}$ for all $k \in \mathbb{N}$ and $X > 0$. -/
theorem summable_add_two_pow_mul_exp_neg_pi_mul_sub_one (k : ℕ) {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := by
  have hbase : Summable fun n : ℕ ↦
      Real.exp (Real.pi * X) *
        (((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X)) :=
    (summable_pow_mul_exp_neg_pi_mul_sq_nat k hX).mul_left _
  refine ((_root_.summable_nat_add_iff 1).mpr hbase).congr fun n ↦ ?_
  have hexp : Real.exp (Real.pi * X) * Real.exp (-Real.pi * (((n + 1 + 1 : ℕ) : ℝ) ^ 2) * X) =
      Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc Real.exp (Real.pi * X) *
        (((n + 1 + 1 : ℕ) : ℝ) ^ k *
          Real.exp (-Real.pi * ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * X))
    _ = ((n + 1 + 1 : ℕ) : ℝ) ^ k *
          (Real.exp (Real.pi * X) *
            Real.exp (-Real.pi * ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * X)) := by ring
    _ = ((n + 2 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := by
          rw [hexp]

/-- Summability of the series defining `Real.jacobiThetaNu X` for $X > 0$. -/
theorem summable_jacobiThetaNu {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) :=
  summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 4 hX

/-- `HasSum` witness for `Real.jacobiThetaNu X` ($X > 0$). -/
theorem hasSum_jacobiThetaNu {X : ℝ} (hX : 0 < X) :
    HasSum (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X))
      (jacobiThetaNu X) :=
  (summable_jacobiThetaNu hX).hasSum

/-- Nonnegativity $0 \le \mu(X)$ for every $X \in \mathbb{R}$. -/
theorem jacobiThetaMu_nonneg (X : ℝ) : 0 ≤ jacobiThetaMu X :=
  tsum_nonneg fun _ ↦ by positivity

/-- Strict positivity $\nu(X) > 0$ for all $X > 0$. -/
theorem jacobiThetaNu_pos {X : ℝ} (hX : 0 < X) : 0 < jacobiThetaNu X :=
  (summable_jacobiThetaNu hX).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- Nonnegativity $0 \le \nu(X)$ for every $X \in \mathbb{R}$. -/
theorem jacobiThetaNu_nonneg (X : ℝ) : 0 ≤ jacobiThetaNu X :=
  tsum_nonneg fun _ ↦ by positivity

/-- Comparison $\mu(X) \le \nu(X)$ for $X > 0$. -/
theorem jacobiThetaMu_le_jacobiThetaNu {X : ℝ} (hX : 0 < X) :
    jacobiThetaMu X ≤ jacobiThetaNu X := by
  refine (summable_jacobiThetaMu hX).tsum_le_tsum (fun n ↦ ?_) (summable_jacobiThetaNu hX)
  have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    nlinarith
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n + 2 : ℕ) : ℝ)]) (Real.exp_pos _).le

/-- Pointwise antitonicity of `Real.jacobiThetaMu` on $(0, \infty)$. -/
theorem jacobiThetaMu_anti {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (h : X₁ ≤ X₂) :
    jacobiThetaMu X₂ ≤ jacobiThetaMu X₁ :=
  jacobiThetaMu_antitoneOn hX₁ (hX₁.trans_le h) h

/-- Strict antitonicity of `Real.jacobiThetaNu` on $(0, \infty)$. -/
theorem jacobiThetaNu_strictAnti {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (h : X₁ < X₂) :
    jacobiThetaNu X₂ < jacobiThetaNu X₁ := by
  have hX₂ : 0 < X₂ := hX₁.trans h
  refine (summable_jacobiThetaNu hX₂).tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_
    (summable_jacobiThetaNu hX₁)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    nlinarith [mul_pos Real.pi_pos (by nlinarith : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 - 1)]
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by push_cast; nlinarith [Real.pi_pos]))
      (by positivity)

/-- Antitonicity of `Real.jacobiThetaNu` on $(0, \infty)$. -/
theorem jacobiThetaNu_anti {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (h : X₁ ≤ X₂) :
    jacobiThetaNu X₂ ≤ jacobiThetaNu X₁ :=
  h.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦ (jacobiThetaNu_strictAnti hX₁ hlt).le

/-! ### Elementary Geometric Tail & Exponential Numerical Bounds -/

/-- If a nonnegative sequence satisfies `a (n + 1) ≤ r * a n` with `0 ≤ r < 1`, then
`a` is summable and `∑' n, a n ≤ a 0 / (1 - r)`. -/
theorem summable_and_tsum_le_geom {a : ℕ → ℝ} {r : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hstep : ∀ n, a (n + 1) ≤ r * a n) :
    Summable a ∧ ∑' n : ℕ, a n ≤ a 0 / (1 - r) := by
  have hle : ∀ n : ℕ, a n ≤ a 0 * r ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k hk =>
      calc a (k + 1) ≤ r * a k := hstep k
        _ ≤ r * (a 0 * r ^ k) := mul_le_mul_of_nonneg_left hk hr₀
        _ = a 0 * r ^ (k + 1) := by rw [pow_succ]; ring
  have hgeom : Summable fun n : ℕ ↦ a 0 * r ^ n :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left (a 0)
  have hsum : Summable a := Summable.of_nonneg_of_le ha hle hgeom
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, a n ≤ ∑' n : ℕ, a 0 * r ^ n := hsum.tsum_le_tsum hle hgeom
    _ = a 0 * ∑' n : ℕ, r ^ n := tsum_mul_left
    _ = a 0 * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr₀ hr₁]
    _ = a 0 / (1 - r) := by rw [div_eq_mul_inv]

/-- Peeling $m$ initial terms and bounding the tail by a geometric ratio $r \in [0, 1)$. -/
theorem tsum_nat_peel_le_geom (m : ℕ) {a : ℕ → ℝ} {r : ℝ}
    (hs : Summable a) (ha : ∀ n, 0 ≤ a (n + m)) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hstep : ∀ n, a (n + m + 1) ≤ r * a (n + m)) :
    ∑' n : ℕ, a n ≤ (∑ i ∈ Finset.range m, a i) + a m / (1 - r) := by
  have hsplit := (hs.sum_add_tsum_nat_add m).symm
  have htail := summable_and_tsum_le_geom (a := fun n ↦ a (n + m)) ha hr₀ hr₁
    (fun n ↦ by simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hstep n)
  rw [hsplit]
  simpa only [zero_add] using add_le_add le_rfl htail.2

private lemma exp_neg_le_inv_sum {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    Real.exp (-x) ≤ (∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ))⁻¹ := by
  have hle : ∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx (N + 1)
  have hpos : 0 < ∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), by simp⟩
  rw [Real.exp_neg]
  exact inv_anti₀ hpos hle

/-- Numerical certificate helper for bounds `Real.exp (-π * c) < B` via degree-5 Taylor
truncation on `k` equal subintervals with `3.1415 < π`. -/
theorem exp_neg_pi_mul_lt_of_bound (c B : ℝ) (k : ℕ) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hpoly : ((∑ i ∈ Finset.range 6, ((3.1415 : ℝ) * c / k) ^ i /
        (i.factorial : ℝ))⁻¹) ^ k < B) :
    Real.exp (-Real.pi * c) < B := by
  have h1 : Real.exp (-Real.pi * c) ≤ Real.exp (-(3.1415 : ℝ) * c) :=
    Real.exp_le_exp.mpr (by have := Real.pi_gt_d4.le; nlinarith)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h2 := exp_neg_le_inv_sum (x := (3.1415 : ℝ) * c / k) (by positivity) 5
  have hpow : Real.exp (-(3.1415 : ℝ) * c) = (Real.exp (-((3.1415 : ℝ) * c / k))) ^ k := by
    rw [← exp_natCast_mul]; congr 1; field_simp [hk0]
  calc Real.exp (-Real.pi * c)
    _ ≤ Real.exp (-(3.1415 : ℝ) * c) := h1
    _ = (Real.exp (-((3.1415 : ℝ) * c / k))) ^ k := hpow
    _ ≤ ((∑ i ∈ Finset.range 6, ((3.1415 : ℝ) * c / k) ^ i /
          (i.factorial : ℝ))⁻¹) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le h2 k
    _ < B := hpoly

/-- Sharpened upper bound $\mu(1 / 5) < 7 / 10$. -/
theorem jacobiThetaMu_one_fifth_lt : jacobiThetaMu (1 / 5) < 7 / 10 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))
  have hs : Summable a := summable_jacobiThetaMu (by norm_num)
  have hstep : ∀ n : ℕ, a (n + 1 + 1) ≤ (1 / 10 : ℝ) * a (n + 1) := fun n ↦ by
    have hn3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have hratio_sq : ((n + 4 : ℕ) : ℝ) ^ 2 ≤ (16 / 9 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ 2 := by
      have hdiv : ((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      exact (pow_le_pow_left₀ (by positivity) hdiv 2).trans (by norm_num)
    have hexp_diff : Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) ≤
        Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) *
          Real.exp (-Real.pi * (7 / 5 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 4 : ℕ) : ℝ) ^ 2 - 1) - (((n + 3 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hc : 0 ≤ Real.pi * (1 / 5 : ℝ) := by positivity
      nlinarith
    have hexp_75 : Real.exp (-Real.pi * (7 / 5 : ℝ)) < 1 / 20 :=
      exp_neg_pi_mul_lt_of_bound (7 / 5) (1 / 20) 6 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    calc a (n + 1 + 1)
      _ = ((n + 4 : ℕ) : ℝ) ^ 2 *
            Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) := rfl
      _ ≤ ((16 / 9 : ℝ) * ((n + 3 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) *
              Real.exp (-Real.pi * (7 / 5 : ℝ))) :=
          mul_le_mul hratio_sq hexp_diff (Real.exp_pos _).le (by positivity)
      _ = (16 / 9 * Real.exp (-Real.pi * (7 / 5 : ℝ))) * a (n + 1) := by simp only [a]; ring_nf
      _ ≤ (16 / 9 * (1 / 20)) * a (n + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_75.le (by positivity)) (by positivity)
      _ ≤ (1 / 10 : ℝ) * a (n + 1) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hpeel := tsum_nat_peel_le_geom 1 hs (fun _ ↦ by positivity) (by norm_num) (by norm_num) hstep
  have h35 : Real.exp (-Real.pi * (3 / 5 : ℝ)) < 0.152 :=
    exp_neg_pi_mul_lt_of_bound (3 / 5) 0.152 4 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h85 : Real.exp (-Real.pi * (8 / 5 : ℝ)) < 0.0066 :=
    exp_neg_pi_mul_lt_of_bound (8 / 5) 0.0066 8 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have ha0 : a 0 ≤ 4 * (0.152 : ℝ) := by
    rw [show a 0 = 4 * Real.exp (-Real.pi * (3 / 5 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_le_mul_of_nonneg_left h35.le (by positivity)
  have ha1 : a 1 ≤ 9 * (0.0066 : ℝ) := by
    rw [show a 1 = 9 * Real.exp (-Real.pi * (8 / 5 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_le_mul_of_nonneg_left h85.le (by positivity)
  calc jacobiThetaMu (1 / 5) = ∑' n : ℕ, a n := rfl
    _ ≤ a 0 + a 1 / (1 - (1 / 10 : ℝ)) := by simpa only [Finset.sum_range_one] using hpeel
    _ ≤ 4 * (0.152 : ℝ) + (9 * (0.0066 : ℝ)) / (1 - (1 / 10 : ℝ)) :=
        add_le_add ha0 (div_le_div_of_nonneg_right ha1 (by norm_num))
    _ < 7 / 10 := by norm_num

/-- Positivity of $1 - \mu(X)$ for $X \ge 1 / 5$. -/
theorem one_sub_jacobiThetaMu_pos {X : ℝ} (hX : 1 / 5 ≤ X) : 0 < 1 - jacobiThetaMu X := by
  have hle : jacobiThetaMu X ≤ jacobiThetaMu (1 / 5) := jacobiThetaMu_anti (by norm_num) hX
  linarith [jacobiThetaMu_one_fifth_lt_one]

/-- Explicit upper bound $\nu(3 / 10) < 1$. -/
theorem jacobiThetaNu_three_tenths_lt_one : jacobiThetaNu (3 / 10) < 1 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (3 / 10))
  have hs : Summable a := summable_jacobiThetaNu (by norm_num)
  have hstep : ∀ n : ℕ, a (n + 3 + 1) ≤ (1 / 100 : ℝ) * a (n + 3) := fun n ↦ by
    have hn5 : (5 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ n + 5)
    have hratio : ((n + 6 : ℕ) : ℝ) ^ 4 ≤ (6 / 5 : ℝ) ^ 4 * ((n + 5 : ℕ) : ℝ) ^ 4 := by
      have hdiv : ((n + 6 : ℕ) : ℝ) / ((n + 5 : ℕ) : ℝ) ≤ 6 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hdiv 4
    have hexp_diff : Real.exp (-Real.pi * (((n + 6 : ℕ) : ℝ) ^ 2 - 1) * (3 / 10)) ≤
        Real.exp (-Real.pi * (((n + 5 : ℕ) : ℝ) ^ 2 - 1) * (3 / 10)) *
          Real.exp (-Real.pi * (33 / 10 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 6 : ℕ) : ℝ) ^ 2 - 1) - (((n + 5 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 5 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hc : 0 ≤ Real.pi * (3 / 10 : ℝ) := by positivity
      nlinarith
    have hexp_33 : Real.exp (-Real.pi * (33 / 10 : ℝ)) < 1 / 250 :=
      exp_neg_pi_mul_lt_of_bound (33 / 10) (1 / 250) 14 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    calc a (n + 3 + 1)
      _ = ((n + 6 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * (((n + 6 : ℕ) : ℝ) ^ 2 - 1) * (3 / 10)) := rfl
      _ ≤ ((6 / 5 : ℝ) ^ 4 * ((n + 5 : ℕ) : ℝ) ^ 4) *
            (Real.exp (-Real.pi * (((n + 5 : ℕ) : ℝ) ^ 2 - 1) * (3 / 10)) *
              Real.exp (-Real.pi * (33 / 10 : ℝ))) :=
          mul_le_mul hratio hexp_diff (Real.exp_pos _).le (by positivity)
      _ = ((6 / 5 : ℝ) ^ 4 * Real.exp (-Real.pi * (33 / 10 : ℝ))) * a (n + 3) := by
          simp only [a]; ring_nf
      _ ≤ ((6 / 5 : ℝ) ^ 4 * (1 / 250)) * a (n + 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_33.le (by positivity)) (by positivity)
      _ ≤ (1 / 100 : ℝ) * a (n + 3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hpeel := tsum_nat_peel_le_geom 3 hs (fun _ ↦ by positivity) (by norm_num) (by norm_num) hstep
  have h0_exp : Real.exp (-Real.pi * (9 / 10 : ℝ)) < 0.0592 :=
    exp_neg_pi_mul_lt_of_bound (9 / 10) 0.0592 4 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h1_exp : Real.exp (-Real.pi * (24 / 10 : ℝ)) < 0.000535 :=
    exp_neg_pi_mul_lt_of_bound (24 / 10) 0.000535 10 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2_exp : Real.exp (-Real.pi * (45 / 10 : ℝ)) < 0.0000008 :=
    exp_neg_pi_mul_lt_of_bound (45 / 10) 0.0000008 18 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h3_exp : Real.exp (-Real.pi * (72 / 10 : ℝ)) < 0.0000000002 :=
    exp_neg_pi_mul_lt_of_bound (72 / 10) 0.0000000002 28 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have ha0 : a 0 < 16 * 0.0592 := by
    rw [show a 0 = 16 * Real.exp (-Real.pi * (9 / 10 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h0_exp (by norm_num)
  have ha1 : a 1 < 81 * 0.000535 := by
    rw [show a 1 = 81 * Real.exp (-Real.pi * (24 / 10 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h1_exp (by norm_num)
  have ha2 : a 2 < 256 * 0.0000008 := by
    rw [show a 2 = 256 * Real.exp (-Real.pi * (45 / 10 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h2_exp (by norm_num)
  have ha3 : a 3 < 625 * 0.0000000002 := by
    rw [show a 3 = 625 * Real.exp (-Real.pi * (72 / 10 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h3_exp (by norm_num)
  have hsum_m3 : ∑ i ∈ Finset.range 3, a i = a 0 + a 1 + a 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  have hbound : a 0 + a 1 + a 2 + a 3 / (1 - (1 / 100 : ℝ)) <
      16 * 0.0592 + 81 * 0.000535 + 256 * 0.0000008 +
        (625 * 0.0000000002) / (1 - (1 / 100 : ℝ)) := by
    linarith [div_lt_div_of_pos_right ha3 (by norm_num : (0 : ℝ) < 1 - 1 / 100)]
  calc jacobiThetaNu (3 / 10) = ∑' n : ℕ, a n := rfl
    _ ≤ (∑ i ∈ Finset.range 3, a i) + a 3 / (1 - (1 / 100 : ℝ)) := hpeel
    _ = a 0 + a 1 + a 2 + a 3 / (1 - (1 / 100 : ℝ)) := by rw [hsum_m3]
    _ < 16 * 0.0592 + 81 * 0.000535 + 256 * 0.0000008 +
          (625 * 0.0000000002) / (1 - (1 / 100 : ℝ)) := hbound
    _ < 1 := by norm_num

/-- Positivity of $1 - \nu(X)$ for $X \ge 3 / 10$. -/
theorem one_sub_jacobiThetaNu_pos {X : ℝ} (hX : 3 / 10 ≤ X) : 0 < 1 - jacobiThetaNu X := by
  have hle : jacobiThetaNu X ≤ jacobiThetaNu (3 / 10) := jacobiThetaNu_anti (by norm_num) hX
  linarith [jacobiThetaNu_three_tenths_lt_one]

/-- Explicit upper bounds at $X = 1 / 2$: $\mu(1 / 2) < 1 / 25$ and $\nu(1 / 2) < 3 / 20$. -/
theorem jacobiThetaMu_jacobiThetaNu_half_lt :
    jacobiThetaMu (1 / 2) < 1 / 25 ∧ jacobiThetaNu (1 / 2) < 3 / 20 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2))
  have hs : Summable a := summable_jacobiThetaNu (by norm_num)
  have hstep : ∀ n : ℕ, a (n + 1 + 1) ≤ (1 / 20 : ℝ) * a (n + 1) := fun n ↦ by
    have hn3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have hratio : ((n + 4 : ℕ) : ℝ) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 * ((n + 3 : ℕ) : ℝ) ^ 4 := by
      have hdiv : ((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hdiv 4
    have hexp_diff : Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) ≤
        Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) *
          Real.exp (-Real.pi * (7 / 2 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 4 : ℕ) : ℝ) ^ 2 - 1) - (((n + 3 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hc : 0 ≤ Real.pi * (1 / 2 : ℝ) := by positivity
      nlinarith
    have hexp_72 : Real.exp (-Real.pi * (7 / 2 : ℝ)) < 1 / 100 :=
      exp_neg_pi_mul_lt_of_bound (7 / 2) (1 / 100) 14 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    calc a (n + 1 + 1)
      _ = ((n + 4 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) := rfl
      _ ≤ ((4 / 3 : ℝ) ^ 4 * ((n + 3 : ℕ) : ℝ) ^ 4) *
            (Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) *
              Real.exp (-Real.pi * (7 / 2 : ℝ))) :=
          mul_le_mul hratio hexp_diff (Real.exp_pos _).le (by positivity)
      _ = ((4 / 3 : ℝ) ^ 4 * Real.exp (-Real.pi * (7 / 2 : ℝ))) * a (n + 1) := by
          simp only [a]; ring_nf
      _ ≤ ((4 / 3 : ℝ) ^ 4 * (1 / 100)) * a (n + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_72.le (by positivity)) (by positivity)
      _ ≤ (1 / 20 : ℝ) * a (n + 1) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hpeel := tsum_nat_peel_le_geom 1 hs (fun _ ↦ by positivity) (by norm_num) (by norm_num) hstep
  have htail_geom := (summable_and_tsum_le_geom (a := fun n ↦ a (n + 1))
    (fun _ ↦ by positivity) (by norm_num) (by norm_num : (1 / 20 : ℝ) < 1)
    (fun n ↦ by simpa only [Nat.add_assoc, Nat.add_comm 1 1] using hstep n)).2
  have h0_exp : Real.exp (-Real.pi * (3 / 2 : ℝ)) < 0.009 :=
    exp_neg_pi_mul_lt_of_bound (3 / 2) 0.009 6 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h1_exp : Real.exp (-Real.pi * (4 : ℝ)) < 0.000004 :=
    exp_neg_pi_mul_lt_of_bound 4 0.000004 16 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have ha0 : a 0 < 16 * 0.009 := by
    rw [show a 0 = 16 * Real.exp (-Real.pi * (3 / 2 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h0_exp (by norm_num)
  have ha1 : a 1 < 81 * 0.000004 := by
    rw [show a 1 = 81 * Real.exp (-Real.pi * (4 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h1_exp (by norm_num)
  have hnu : jacobiThetaNu (1 / 2) < 3 / 20 := by
    calc jacobiThetaNu (1 / 2) = ∑' n : ℕ, a n := rfl
      _ ≤ a 0 + a 1 / (1 - (1 / 20 : ℝ)) := by simpa only [Finset.sum_range_one] using hpeel
      _ < 16 * 0.009 + (81 * 0.000004) / (1 - (1 / 20 : ℝ)) :=
          add_lt_add ha0 (div_lt_div_of_pos_right ha1 (by norm_num))
      _ < 3 / 20 := by norm_num
  have hmu_tail : ∑' n : ℕ,
      ((n + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) <
      0.0004 := by
    have hts : ∑' n : ℕ,
        ((n + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) ≤
        ∑' n : ℕ, (1 / 9 : ℝ) * a (n + 1) := by
      have hterm : Summable fun n : ℕ ↦
          ((n + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) :=
        (_root_.summable_nat_add_iff 1).mpr (summable_jacobiThetaMu (by norm_num))
      refine hterm.tsum_le_tsum (fun n ↦ ?_) ((hs.comp_injective (add_left_injective 1)).mul_left _)
      simp only [a]
      have hn : (9 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
        nlinarith
      calc ((n + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2))
        _ = (1 / 9 : ℝ) * (9 * ((n + 3 : ℕ) : ℝ) ^ 2 *
              Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2))) := by ring
        _ ≤ (1 / 9 : ℝ) * (((n + 3 : ℕ) : ℝ) ^ 2 * ((n + 3 : ℕ) : ℝ) ^ 2 *
              Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2))) := by gcongr
        _ = (1 / 9 : ℝ) * (((n + 1 + 2 : ℕ) : ℝ) ^ 4 *
              Real.exp (-Real.pi * (((n + 1 + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2))) := by
            norm_num; ring_nf
    calc ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2))
      _ ≤ ∑' n : ℕ, (1 / 9 : ℝ) * a (n + 1) := hts
      _ = (∑' n : ℕ, a (n + 1)) / 9 := by rw [tsum_mul_left]; ring
      _ ≤ (a 1 / (1 - (1 / 20 : ℝ))) / 9 := div_le_div_of_nonneg_right htail_geom (by norm_num)
      _ < ((81 * 0.000004) / (1 - (1 / 20 : ℝ))) / 9 :=
          div_lt_div_of_pos_right (div_lt_div_of_pos_right ha1 (by norm_num)) (by norm_num)
      _ < 0.0004 := by norm_num
  have hmu : jacobiThetaMu (1 / 2) < 1 / 25 := by
    have hmu_split :=
      (summable_jacobiThetaMu (by norm_num : (0 : ℝ) < 1 / 2)).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hmu_split
    have hmu0 : ((0 + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) < 4 * 0.009 := by
      rw [show ((0 + 2 : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) =
          4 * Real.exp (-Real.pi * (3 / 2 : ℝ)) by norm_num; ring_nf]
      exact mul_lt_mul_of_pos_left h0_exp (by norm_num)
    have hmu_eq : jacobiThetaMu (1 / 2) = ((0 + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) +
        ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * (((n + 3 : ℕ) : ℝ) ^ 2 - 1) * (1 / 2)) := by
      rw [jacobiThetaMu_def, ← hmu_split]
    linarith
  exact ⟨hmu, hnu⟩

/-- Explicit upper bounds at $X = 1 / 5$ for the tail sums of `jacobiThetaMu` and `jacobiThetaNu`
starting at index $n = 4$:
$\sum_{n \ge 4} n^2 e^{-\pi (n^2 - 1) / 5} < 0.002$ and
$\sum_{n \ge 4} n^4 e^{-\pi (n^2 - 1) / 5} < 0.025$. -/
theorem jacobiThetaMu_jacobiThetaNu_tail4_one_fifth_lt :
    (∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))) < 0.002 ∧
      (∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))) < 0.025 := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 4 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))
  have hstep : ∀ n : ℕ, a (n + 1) ≤ (1 / 100 : ℝ) * a n := fun n ↦ by
    have hn4 : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 4)
    have hratio : ((n + 5 : ℕ) : ℝ) ^ 4 ≤ (5 / 4 : ℝ) ^ 4 * ((n + 4 : ℕ) : ℝ) ^ 4 := by
      have hdiv : ((n + 5 : ℕ) : ℝ) / ((n + 4 : ℕ) : ℝ) ≤ 5 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hdiv 4
    have hexp_diff : Real.exp (-Real.pi * (((n + 5 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) ≤
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) *
          Real.exp (-Real.pi * (9 / 5 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsub : (((n + 5 : ℕ) : ℝ) ^ 2 - 1) - (((n + 4 : ℕ) : ℝ) ^ 2 - 1) =
          2 * ((n + 4 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hc : 0 ≤ Real.pi * (1 / 5 : ℝ) := by positivity
      nlinarith
    have hexp_95 : Real.exp (-Real.pi * (9 / 5 : ℝ)) < 1 / 250 :=
      exp_neg_pi_mul_lt_of_bound (9 / 5) (1 / 250) 8 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    calc a (n + 1)
      _ = ((n + 5 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * (((n + 5 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) := rfl
      _ ≤ ((5 / 4 : ℝ) ^ 4 * ((n + 4 : ℕ) : ℝ) ^ 4) *
            (Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) *
              Real.exp (-Real.pi * (9 / 5 : ℝ))) :=
          mul_le_mul hratio hexp_diff (Real.exp_pos _).le (by positivity)
      _ = ((5 / 4 : ℝ) ^ 4 * Real.exp (-Real.pi * (9 / 5 : ℝ))) * a n := by simp only [a]; ring_nf
      _ ≤ ((5 / 4 : ℝ) ^ 4 * (1 / 250)) * a n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_95.le (by positivity)) (by positivity)
      _ ≤ (1 / 100 : ℝ) * a n := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hgeom := summable_and_tsum_le_geom (a := a) (fun _ ↦ by positivity)
    (by norm_num) (by norm_num : (1 / 100 : ℝ) < 1) hstep
  have h3_exp : Real.exp (-Real.pi * (3 : ℝ)) < 0.000081 :=
    exp_neg_pi_mul_lt_of_bound 3 0.000081 12 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have ha0 : a 0 < 256 * 0.000081 := by
    rw [show a 0 = 256 * Real.exp (-Real.pi * (3 : ℝ)) by simp only [a]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h3_exp (by norm_num)
  have hnu4 : ∑' n : ℕ, a n < 0.025 :=
    (hgeom.2.trans_lt (div_lt_div_of_pos_right ha0 (by norm_num))).trans (by norm_num)
  have hmu4 : ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) < 0.002 := by
    have hsum_mu4 : Summable fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) :=
      (_root_.summable_nat_add_iff 2).mpr (summable_jacobiThetaMu (by norm_num))
    have hle : ∑' n : ℕ, ((n + 4 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5)) ≤
        ∑' n : ℕ, (1 / 16 : ℝ) * a n := by
      refine hsum_mu4.tsum_le_tsum (fun n ↦ ?_) (hgeom.1.mul_left _)
      have hn16 : (16 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 4)
        nlinarith
      simp only [a]
      calc ((n + 4 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))
        _ = (1 / 16 : ℝ) * (16 * ((n + 4 : ℕ) : ℝ) ^ 2 *
              Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))) := by ring
        _ ≤ (1 / 16 : ℝ) * (((n + 4 : ℕ) : ℝ) ^ 2 * ((n + 4 : ℕ) : ℝ) ^ 2 *
              Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))) := by gcongr
        _ = (1 / 16 : ℝ) * (((n + 4 : ℕ) : ℝ) ^ 4 *
              Real.exp (-Real.pi * (((n + 4 : ℕ) : ℝ) ^ 2 - 1) * (1 / 5))) := by ring
    rw [tsum_mul_left] at hle
    exact (hle.trans_lt (mul_lt_mul_of_pos_left hnu4 (by positivity))).trans (by norm_num)
  exact ⟨hmu4, hnu4⟩

/-! ### Dirichlet-Kernel Ratio and Derivative Bounds -/

/-- Dirichlet kernel ratio bound: $|\sin(n x) / \sin x| \le n$ for every $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem abs_sin_nat_mul_div_sin_le (n : ℕ) (x : ℝ) :
    |Real.sin ((n : ℝ) * x) / Real.sin x| ≤ (n : ℝ) := by
  by_cases hx : Real.sin x = 0
  · simp [hx, Nat.cast_nonneg]
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    exact abs_sin_nat_mul_le n x

/-- Normalized Dirichlet kernel bound: $|\sin(n x) / (n \sin x)| \le 1$ for $n \ge 1$. -/
theorem abs_sin_nat_mul_div_mul_sin_le_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |Real.sin ((n : ℝ) * x) / ((n : ℝ) * Real.sin x)| ≤ 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_comm (n : ℝ) (Real.sin x), ← div_div, abs_div, abs_of_pos hnpos, div_le_one hnpos]
  exact abs_sin_nat_mul_div_sin_le n x

/-- Signed version: $\sin(n x) / \sin x \le n$ for every $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem sin_nat_mul_div_sin_le (n : ℕ) (x : ℝ) :
    Real.sin ((n : ℝ) * x) / Real.sin x ≤ (n : ℝ) :=
  (le_abs_self _).trans (abs_sin_nat_mul_div_sin_le n x)

/-- Nonnegativity of $1 - \sin(n x) / (n \sin x)$ for $n \ge 1$. -/
theorem one_sub_sin_nat_mul_div_nonneg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 ≤ 1 - Real.sin ((n : ℝ) * x) / ((n : ℝ) * Real.sin x) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : Real.sin ((n : ℝ) * x) / ((n : ℝ) * Real.sin x) ≤ 1 := by
    rw [mul_comm (n : ℝ) (Real.sin x), ← div_div, div_le_one hnpos]
    exact sin_nat_mul_div_sin_le n x
  linarith

/-- Sharp quadratic comparison $1 - \sin(n x) / (n \sin x) \le \frac{n^2 - 1}{3} (1 - \cos x)$ for
all $n \ge 1$ when $\sin x \neq 0$. -/
theorem one_sub_sin_nat_mul_div_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : Real.sin x ≠ 0) :
    1 - Real.sin ((n : ℝ) * x) / ((n : ℝ) * Real.sin x) ≤
      (((n : ℝ) ^ 2 - 1) / 3) * (1 - Real.cos x) := by
  induction n, hn using Nat.le_induction with
  | base => simp [hx]
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcos_nonneg : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
    have hsin_add : Real.sin (((k + 1 : ℕ) : ℝ) * x) / Real.sin x =
        Real.cos x * (Real.sin ((k : ℝ) * x) / Real.sin x) + Real.cos ((k : ℝ) * x) := by
      rw [show ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x by push_cast; ring, Real.sin_add]
      field_simp [hx]
    have h_id : ((k + 1 : ℕ) : ℝ) *
          (1 - Real.sin (((k + 1 : ℕ) : ℝ) * x) / (((k + 1 : ℕ) : ℝ) * Real.sin x)) =
        (k : ℝ) * (1 - Real.sin ((k : ℝ) * x) / ((k : ℝ) * Real.sin x)) +
          (1 - Real.cos x) * (Real.sin ((k : ℝ) * x) / Real.sin x) +
          (1 - Real.cos ((k : ℝ) * x)) := by
      rw [mul_comm (((k + 1 : ℕ) : ℝ)) (Real.sin x), ← div_div, hsin_add,
        mul_comm (k : ℝ) (Real.sin x), ← div_div]
      field_simp [hk1pos.ne', hkpos.ne', hx]; push_cast; ring
    have hterm1 := mul_le_mul_of_nonneg_left ih hkpos.le
    have hterm2 := mul_le_mul_of_nonneg_left (sin_nat_mul_div_sin_le k x) hcos_nonneg
    have hterm3 : 1 - Real.cos ((k : ℝ) * x) ≤ (k : ℝ) ^ 2 * (1 - Real.cos x) := by
      have h1 : 1 - Real.cos ((k : ℝ) * x) = 2 * Real.sin ((k : ℝ) * (x / 2)) ^ 2 := by
        rw [show (k : ℝ) * x = 2 * ((k : ℝ) * (x / 2)) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * (x / 2))]
      have h2 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
        conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
      have hs := abs_sin_nat_mul_le k (x / 2)
      have hsq : Real.sin ((k : ℝ) * (x / 2)) ^ 2 ≤ (k : ℝ) ^ 2 * Real.sin (x / 2) ^ 2 := by
        rw [← sq_abs (Real.sin ((k : ℝ) * (x / 2))), ← sq_abs (Real.sin (x / 2)), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [h1, h2]; linarith
    have hsum : ((k + 1 : ℕ) : ℝ) *
          (1 - Real.sin (((k + 1 : ℕ) : ℝ) * x) / (((k + 1 : ℕ) : ℝ) * Real.sin x)) ≤
        ((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) ^ 2 - 1) / 3 * (1 - Real.cos x)) :=
      calc ((k + 1 : ℕ) : ℝ) *
            (1 - Real.sin (((k + 1 : ℕ) : ℝ) * x) / (((k + 1 : ℕ) : ℝ) * Real.sin x))
        _ = (k : ℝ) * (1 - Real.sin ((k : ℝ) * x) / ((k : ℝ) * Real.sin x)) +
              (1 - Real.cos x) * (Real.sin ((k : ℝ) * x) / Real.sin x) +
              (1 - Real.cos ((k : ℝ) * x)) := h_id
        _ ≤ (k : ℝ) * ((((k : ℝ) ^ 2 - 1) / 3) * (1 - Real.cos x)) +
              (1 - Real.cos x) * (k : ℝ) + (k : ℝ) ^ 2 * (1 - Real.cos x) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = ((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) ^ 2 - 1) / 3 * (1 - Real.cos x)) := by
            push_cast; ring
    exact le_of_mul_le_mul_left hsum hk1pos

/-- Differentiability for $y \mapsto \sin(2n\pi y) / \sin(2\pi y)$ when $\sin(2\pi Y) \neq 0$. -/
lemma differentiableAt_sin_nat_mul_div_sin (n : ℕ) {Y : ℝ} (hY : Real.sin (2 * Real.pi * Y) ≠ 0) :
    DifferentiableAt ℝ
      (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y)) Y :=
  (((differentiable_id.const_mul (2 * Real.pi * (n : ℝ))).sin) Y).div
    (((differentiable_id.const_mul (2 * Real.pi)).sin) Y) hY

private lemma deriv_sin_nat_mul_div_sin_succ (n : ℕ) {Y : ℝ} (hY : Real.sin (2 * Real.pi * Y) ≠ 0) :
    deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) /
        Real.sin (2 * Real.pi * y)) Y =
      Real.cos (2 * Real.pi * Y) *
          deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) /
            Real.sin (2 * Real.pi * y)) Y -
        2 * Real.pi * ((n : ℝ) + 1) * Real.sin (2 * Real.pi * Y) *
          (Real.sin (2 * Real.pi * (n : ℝ) * Y) / Real.sin (2 * Real.pi * Y)) := by
  have hsin_nz : ∀ᶠ y in 𝓝 Y, Real.sin (2 * Real.pi * y) ≠ 0 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt).eventually_ne hY
  have heq : (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) /
        Real.sin (2 * Real.pi * y)) =ᶠ[𝓝 Y]
      fun y : ℝ ↦ Real.cos (2 * Real.pi * y) *
          (Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y)) +
        Real.cos (2 * Real.pi * (n : ℝ) * y) := by
    filter_upwards [hsin_nz] with y hy
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y =
      2 * Real.pi * (n : ℝ) * y + 2 * Real.pi * y by push_cast; ring, Real.sin_add]
    field_simp [hy]
  rw [heq.deriv_eq]
  have hdcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
      (-2 * Real.pi * Real.sin (2 * Real.pi * Y)) Y := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) Y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id Y).const_mul (2 * Real.pi)
    convert h1.cos using 1; ring
  have hdcosn : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * y))
      (-2 * Real.pi * (n : ℝ) * Real.sin (2 * Real.pi * (n : ℝ) * Y)) Y := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (n : ℝ) * y)
        (2 * Real.pi * (n : ℝ)) Y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id Y).const_mul (2 * Real.pi * (n : ℝ))
    convert h1.cos using 1; ring
  have hdn := (differentiableAt_sin_nat_mul_div_sin n hY).hasDerivAt
  have hdsum : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y) *
      (Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y)) +
      Real.cos (2 * Real.pi * (n : ℝ) * y)) _ Y := (hdcos.mul hdn).add hdcosn
  rw [hdsum.deriv]
  field_simp [hY]; ring

/-- Uniform cubic bound on the differentiated Dirichlet-kernel quotient: for every $n \ge 1$ and
$Y \in \mathbb{R}$,
$\left|\frac{1}{\sin(2\pi Y)}\left(\frac{\sin(2n\pi Y)}{\sin(2\pi Y)}\right)'\right| \le
\frac{2\pi}{3}(n - 1)n(n + 1)$. -/
theorem abs_deriv_sin_nat_mul_div_sin_div_sin_le {n : ℕ} (hn : 1 ≤ n) (Y : ℝ) :
    |deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) / Real.sin (2 * Real.pi * y)) Y /
        Real.sin (2 * Real.pi * Y)| ≤
      (2 * Real.pi / 3) * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by
  by_cases hY : Real.sin (2 * Real.pi * Y) = 0
  · rw [hY, div_zero, abs_zero]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  · induction n, hn using Nat.le_induction with
    | base =>
      have hsin_nz : ∀ᶠ y in 𝓝 Y, Real.sin (2 * Real.pi * y) ≠ 0 :=
        ((Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).continuousAt).eventually_ne hY
      have heq : (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) * y) /
            Real.sin (2 * Real.pi * y)) =ᶠ[𝓝 Y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hsin_nz] with y hy; simp [hy]
      rw [heq.deriv_eq, deriv_const']; simp
    | succ k hk ih =>
      have hstep := deriv_sin_nat_mul_div_sin_succ k hY
      have hdiv : deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y) /
            Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y) =
          Real.cos (2 * Real.pi * Y) * (deriv (fun y : ℝ ↦
              Real.sin (2 * Real.pi * (k : ℝ) * y) / Real.sin (2 * Real.pi * y)) Y /
            Real.sin (2 * Real.pi * Y)) -
            2 * Real.pi * ((k : ℝ) + 1) *
              (Real.sin (2 * Real.pi * (k : ℝ) * Y) / Real.sin (2 * Real.pi * Y)) := by
        rw [hstep]; field_simp [hY]
      have hsin_arg : Real.sin (2 * Real.pi * (k : ℝ) * Y) / Real.sin (2 * Real.pi * Y) =
          Real.sin ((k : ℝ) * (2 * Real.pi * Y)) / Real.sin (2 * Real.pi * Y) := by
        congr 1; ring_nf
      have htri : |deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y) /
            Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y)| ≤
          |deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * y) /
              Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y)| +
            2 * Real.pi * ((k : ℝ) + 1) * (k : ℝ) := by
        have hc : 0 ≤ 2 * Real.pi * ((k : ℝ) + 1) := by positivity
        have hterm1 : |Real.cos (2 * Real.pi * Y) * (deriv (fun y : ℝ ↦
              Real.sin (2 * Real.pi * (k : ℝ) * y) / Real.sin (2 * Real.pi * y)) Y /
            Real.sin (2 * Real.pi * Y))| ≤
            |deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * y) /
              Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y)| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
        have hterm2 : |2 * Real.pi * ((k : ℝ) + 1) *
              (Real.sin (2 * Real.pi * (k : ℝ) * Y) / Real.sin (2 * Real.pi * Y))| ≤
            2 * Real.pi * ((k : ℝ) + 1) * (k : ℝ) := by
          rw [abs_mul, abs_of_nonneg hc, hsin_arg]
          exact mul_le_mul_of_nonneg_left (abs_sin_nat_mul_div_sin_le k (2 * Real.pi * Y)) hc
        rw [hdiv]
        exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
      calc |deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y) /
              Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y)|
        _ ≤ |deriv (fun y : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * y) /
                Real.sin (2 * Real.pi * y)) Y / Real.sin (2 * Real.pi * Y)| +
              2 * Real.pi * ((k : ℝ) + 1) * (k : ℝ) := htri
        _ ≤ (2 * Real.pi / 3) * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) +
              2 * Real.pi * ((k : ℝ) + 1) * (k : ℝ) := add_le_add ih le_rfl
        _ = (2 * Real.pi / 3) * (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) *
              (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring

/-! ### Derivative Envelopes, Global $X > 0$ Strict Sign, and Harmonic Quotients -/

/-- Large-$X$ upper envelope $4\pi e^{-\pi X}(1 + \mu(X))$ for
$|\partial_Y \vartheta(X; Y) / \sin(2\pi Y)|$. -/
def jacobiThetaDerivUpperLarge (X : ℝ) : ℝ :=
  4 * Real.pi * Real.exp (-Real.pi * X) * (1 + jacobiThetaMu X)

/-- Large-$X$ lower envelope $4\pi e^{-\pi X}(1 - \mu(X))$ for
$|\partial_Y \vartheta(X; Y) / \sin(2\pi Y)|$. -/
def jacobiThetaDerivLowerLarge (X : ℝ) : ℝ :=
  4 * Real.pi * Real.exp (-Real.pi * X) * (1 - jacobiThetaMu X)

/-- Small-$X$ upper envelope $X^{-3/2}$ for $|\partial_Y \vartheta(X; Y) / \sin(2\pi Y)|$. -/
def jacobiThetaDerivUpperSmall (X : ℝ) : ℝ :=
  X ^ (-(3 / 2 : ℝ))

/-- Small-$X$ lower envelope $\pi e^{-\pi / (4 X)} X^{-3/2}$ for
$|\partial_Y \vartheta(X; Y) / \sin(2\pi Y)|$. -/
def jacobiThetaDerivLowerSmall (X : ℝ) : ℝ :=
  Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ))

/-- Definitional unfolding of `Real.jacobiThetaDerivUpperLarge`. -/
@[simp] lemma jacobiThetaDerivUpperLarge_def (X : ℝ) :
    jacobiThetaDerivUpperLarge X =
      4 * Real.pi * Real.exp (-Real.pi * X) * (1 + jacobiThetaMu X) := rfl

/-- Definitional unfolding of `Real.jacobiThetaDerivLowerLarge`. -/
@[simp] lemma jacobiThetaDerivLowerLarge_def (X : ℝ) :
    jacobiThetaDerivLowerLarge X =
      4 * Real.pi * Real.exp (-Real.pi * X) * (1 - jacobiThetaMu X) := rfl

/-- Definitional unfolding of `Real.jacobiThetaDerivUpperSmall`. -/
@[simp] lemma jacobiThetaDerivUpperSmall_def (X : ℝ) :
    jacobiThetaDerivUpperSmall X = X ^ (-(3 / 2 : ℝ)) := rfl

/-- Definitional unfolding of `Real.jacobiThetaDerivLowerSmall`. -/
@[simp] lemma jacobiThetaDerivLowerSmall_def (X : ℝ) :
    jacobiThetaDerivLowerSmall X =
      Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ)) := rfl

/-- Strict positivity of `Real.jacobiThetaDerivUpperLarge` on $\mathbb{R}$. -/
theorem jacobiThetaDerivUpperLarge_pos (X : ℝ) : 0 < jacobiThetaDerivUpperLarge X := by
  rw [jacobiThetaDerivUpperLarge_def]; have := jacobiThetaMu_nonneg X; positivity

/-- Strict positivity of `Real.jacobiThetaDerivLowerLarge` for $X \ge 1 / 5$. -/
theorem jacobiThetaDerivLowerLarge_pos {X : ℝ} (hX : 1 / 5 ≤ X) :
    0 < jacobiThetaDerivLowerLarge X := by
  rw [jacobiThetaDerivLowerLarge_def]; have := one_sub_jacobiThetaMu_pos hX; positivity

/-- Ordering between the large-$X$ lower and upper envelopes. -/
theorem jacobiThetaDerivLowerLarge_le_upperLarge (X : ℝ) :
    jacobiThetaDerivLowerLarge X ≤ jacobiThetaDerivUpperLarge X := by
  rw [jacobiThetaDerivLowerLarge_def, jacobiThetaDerivUpperLarge_def]
  have := jacobiThetaMu_nonneg X
  have : 0 ≤ 4 * Real.pi * Real.exp (-Real.pi * X) := by positivity
  nlinarith

/-- Antitonicity of `Real.jacobiThetaDerivUpperLarge` on $(0, \infty)$. -/
theorem jacobiThetaDerivUpperLarge_anti {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (h : X₁ ≤ X₂) :
    jacobiThetaDerivUpperLarge X₂ ≤ jacobiThetaDerivUpperLarge X₁ := by
  rw [jacobiThetaDerivUpperLarge_def, jacobiThetaDerivUpperLarge_def]
  have hexp : Real.exp (-Real.pi * X₂) ≤ Real.exp (-Real.pi * X₁) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hmu : 1 + jacobiThetaMu X₂ ≤ 1 + jacobiThetaMu X₁ := by
    linarith [jacobiThetaMu_anti hX₁ h]
  have hpos₂ : 0 ≤ 1 + jacobiThetaMu X₂ := by linarith [jacobiThetaMu_nonneg X₂]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hmu hpos₂ (by positivity)

/-- Strict positivity of `Real.jacobiThetaDerivUpperSmall` for $X > 0$. -/
theorem jacobiThetaDerivUpperSmall_pos {X : ℝ} (hX : 0 < X) :
    0 < jacobiThetaDerivUpperSmall X :=
  Real.rpow_pos_of_pos hX _

/-- Strict positivity of `Real.jacobiThetaDerivLowerSmall` for $X > 0$. -/
theorem jacobiThetaDerivLowerSmall_pos {X : ℝ} (hX : 0 < X) :
    0 < jacobiThetaDerivLowerSmall X :=
  mul_pos (mul_pos Real.pi_pos (Real.exp_pos _)) (Real.rpow_pos_of_pos hX _)

/-- Factored unilateral sine series for $\partial_Y \vartheta(X; Y)$ ($X > 0$, $Y \in \mathbb{R}$),
separating the leading mode $\sin(2\pi Y)$. -/
theorem deriv_jacobiTheta₂Cos_right_eq_factor {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (jacobiTheta₂Cos X) Y =
      -4 * Real.pi * Real.exp (-Real.pi * X) *
        (Real.sin (2 * Real.pi * Y) +
          ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
            Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
              Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)) := by
  have hs : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) := by
    simpa only [pow_one] using summable_pow_mul_exp_neg_pi_mul_sq_sin_nat 1 hX Y
  rw [deriv_jacobiTheta₂Cos_right hX Y, hs.tsum_eq_zero_add]
  have htail :
      (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) *
          Real.exp (-Real.pi * ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * X) *
            Real.sin (2 * Real.pi * ((n + 1 + 1 : ℕ) : ℝ) * Y)) =
        Real.exp (-Real.pi * X) *
          ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
            Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) *
              Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [show Real.exp (-Real.pi * ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * X) =
        Real.exp (-Real.pi * X) * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) by
        rw [← Real.exp_add]; congr 1; push_cast; ring,
      show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
    ring
  rw [htail]; simp only [zero_add, Nat.cast_one, one_pow, mul_one, one_mul]; ring

private lemma abs_bounds_of_signed {L U d s : ℝ} (hL : 0 ≤ L)
    (h1 : 0 ≤ s → -U * s ≤ d ∧ d ≤ -L * s) (h2 : s ≤ 0 → -L * s ≤ d ∧ d ≤ -U * s) :
    L * |s| ≤ |d| ∧ |d| ≤ U * |s| := by
  by_cases hs : 0 ≤ s
  · have hb := h1 hs
    rw [abs_of_nonneg hs, abs_of_nonpos (by nlinarith)]
    exact ⟨by linarith, by linarith⟩
  · have hs' : s ≤ 0 := le_of_not_ge hs
    have hb := h2 hs'
    rw [abs_of_nonpos hs', abs_of_nonneg (by nlinarith)]
    exact ⟨by linarith, by linarith⟩

/-- Upper modulus bound $|\partial_Y \vartheta(X; Y)| \le
4\pi e^{-\pi X}(1 + \mu(X))|\sin(2\pi Y)|$ for all $X > 0$ and $Y \in \mathbb{R}$. -/
theorem abs_deriv_jacobiTheta₂Cos_right_le_upperLarge {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (jacobiTheta₂Cos X) Y| ≤
      jacobiThetaDerivUpperLarge X * |Real.sin (2 * Real.pi * Y)| := by
  have h := abs_deriv_jacobiTheta₂Cos_right_add_le hX Y
  have htri := abs_sub_abs_le_abs_sub (deriv (jacobiTheta₂Cos X) Y)
    (-(4 * Real.pi * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y)))
  rw [sub_neg_eq_add, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * Real.pi * Real.exp (-Real.pi * X))] at htri
  rw [jacobiThetaDerivUpperLarge_def]; nlinarith

/-- Lower modulus bound $4\pi e^{-\pi X}(1 - \mu(X))|\sin(2\pi Y)| \le
|\partial_Y \vartheta(X; Y)|$ for all $X > 0$ and $Y \in \mathbb{R}$. -/
theorem lowerLarge_mul_abs_sin_le_abs_deriv_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiThetaDerivLowerLarge X * |Real.sin (2 * Real.pi * Y)| ≤
      |deriv (jacobiTheta₂Cos X) Y| := by
  have h := abs_deriv_jacobiTheta₂Cos_right_add_le hX Y
  have htri := abs_sub_abs_le_abs_sub
    (4 * Real.pi * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y))
    (-(deriv (jacobiTheta₂Cos X) Y))
  rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * Real.pi * Real.exp (-Real.pi * X))] at htri
  rw [jacobiThetaDerivLowerLarge_def]; nlinarith

/-- Signed two-sided bounds on $\partial_Y \vartheta(X; Y)$ for $X \ge 1 / 5$. -/
theorem deriv_jacobiTheta₂Cos_right_bounds_of_one_fifth_le {X : ℝ} (hX : 1 / 5 ≤ X) (Y : ℝ) :
    (0 ≤ Real.sin (2 * Real.pi * Y) →
      -jacobiThetaDerivUpperLarge X * Real.sin (2 * Real.pi * Y) ≤
          deriv (jacobiTheta₂Cos X) Y ∧
        deriv (jacobiTheta₂Cos X) Y ≤
          -jacobiThetaDerivLowerLarge X * Real.sin (2 * Real.pi * Y)) ∧
    (Real.sin (2 * Real.pi * Y) ≤ 0 →
      -jacobiThetaDerivLowerLarge X * Real.sin (2 * Real.pi * Y) ≤
          deriv (jacobiTheta₂Cos X) Y ∧
        deriv (jacobiTheta₂Cos X) Y ≤
          -jacobiThetaDerivUpperLarge X * Real.sin (2 * Real.pi * Y)) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  refine ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩
  · simpa only [jacobiThetaDerivUpperLarge_def, jacobiThetaDerivLowerLarge_def, neg_mul] using
      deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonneg hX0 hY
  · simpa only [jacobiThetaDerivUpperLarge_def, jacobiThetaDerivLowerLarge_def, neg_mul] using
      deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonpos hX0 hY

/-- Signed two-sided bounds on $\partial_Y \vartheta(X; Y)$ for $X > 1 / 5$. -/
theorem deriv_jacobiTheta₂Cos_right_bounds_of_one_fifth_lt {X : ℝ} (hX : 1 / 5 < X) (Y : ℝ) :
    (0 ≤ Real.sin (2 * Real.pi * Y) →
      -jacobiThetaDerivUpperLarge X * Real.sin (2 * Real.pi * Y) ≤
          deriv (jacobiTheta₂Cos X) Y ∧
        deriv (jacobiTheta₂Cos X) Y ≤
          -jacobiThetaDerivLowerLarge X * Real.sin (2 * Real.pi * Y)) ∧
    (Real.sin (2 * Real.pi * Y) ≤ 0 →
      -jacobiThetaDerivLowerLarge X * Real.sin (2 * Real.pi * Y) ≤
          deriv (jacobiTheta₂Cos X) Y ∧
        deriv (jacobiTheta₂Cos X) Y ≤
          -jacobiThetaDerivUpperLarge X * Real.sin (2 * Real.pi * Y)) :=
  deriv_jacobiTheta₂Cos_right_bounds_of_one_fifth_le hX.le Y

/-- Signed two-sided bounds on $\partial_Y \vartheta(X; Y)$ for $0 < X < \pi / (\pi + 2)$. -/
theorem deriv_jacobiTheta₂Cos_right_bounds_of_lt_pi_div {X : ℝ} (hX : 0 < X)
    (hXub : X < Real.pi / (Real.pi + 2)) (Y : ℝ) :
    (0 ≤ Real.sin (2 * Real.pi * Y) →
      -jacobiThetaDerivUpperSmall X * Real.sin (2 * Real.pi * Y) ≤
          deriv (jacobiTheta₂Cos X) Y ∧
        deriv (jacobiTheta₂Cos X) Y ≤
          -jacobiThetaDerivLowerSmall X * Real.sin (2 * Real.pi * Y)) ∧
    (Real.sin (2 * Real.pi * Y) ≤ 0 →
      -jacobiThetaDerivLowerSmall X * Real.sin (2 * Real.pi * Y) ≤
          deriv (jacobiTheta₂Cos X) Y ∧
        deriv (jacobiTheta₂Cos X) Y ≤
          -jacobiThetaDerivUpperSmall X * Real.sin (2 * Real.pi * Y)) := by
  refine ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩
  · simpa only [jacobiThetaDerivUpperSmall_def, jacobiThetaDerivLowerSmall_def, neg_mul] using
      deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonneg hX hXub hY
  · simpa only [jacobiThetaDerivUpperSmall_def, jacobiThetaDerivLowerSmall_def, neg_mul] using
      deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonpos hX hXub hY

/-- Upper modulus bound $|\partial_Y \vartheta(X; Y)| \le X^{-3/2} |\sin(2\pi Y)|$ for
$0 < X < \pi / (\pi + 2)$. -/
theorem abs_deriv_jacobiTheta₂Cos_right_le_upperSmall {X : ℝ} (hX : 0 < X)
    (hXub : X < Real.pi / (Real.pi + 2)) (Y : ℝ) :
    |deriv (jacobiTheta₂Cos X) Y| ≤
      jacobiThetaDerivUpperSmall X * |Real.sin (2 * Real.pi * Y)| :=
  let hb := deriv_jacobiTheta₂Cos_right_bounds_of_lt_pi_div hX hXub Y
  (abs_bounds_of_signed (jacobiThetaDerivLowerSmall_pos hX).le hb.1 hb.2).2

/-- Lower modulus bound $\pi e^{-\pi / (4 X)} X^{-3/2} |\sin(2\pi Y)| \le
|\partial_Y \vartheta(X; Y)|$ for $0 < X < \pi / (\pi + 2)$. -/
theorem lowerSmall_mul_abs_sin_le_abs_deriv_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X)
    (hXub : X < Real.pi / (Real.pi + 2)) (Y : ℝ) :
    jacobiThetaDerivLowerSmall X * |Real.sin (2 * Real.pi * Y)| ≤
      |deriv (jacobiTheta₂Cos X) Y| :=
  let hb := deriv_jacobiTheta₂Cos_right_bounds_of_lt_pi_div hX hXub Y
  (abs_bounds_of_signed (jacobiThetaDerivLowerSmall_pos hX).le hb.1 hb.2).1

private lemma one_fifth_lt_pi_div_pi_add_two : (1 / 5 : ℝ) < Real.pi / (Real.pi + 2) := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith [Real.two_le_pi]

/-- Global strict sign determination: for every $X > 0$ and $Y \in \mathbb{R}$,
$\sin(2\pi Y) > 0 \implies \partial_Y \vartheta(X; Y) < 0$. -/
theorem deriv_jacobiTheta₂Cos_right_neg_of_pos_of_sin_pos {X : ℝ} (hX : 0 < X) {Y : ℝ}
    (hsin : 0 < Real.sin (2 * Real.pi * Y)) :
    deriv (jacobiTheta₂Cos X) Y < 0 := by
  by_cases hX15 : 1 / 5 < X
  · exact deriv_jacobiTheta₂Cos_right_neg_of_sin_pos hX15 hsin
  · have hXub : X < Real.pi / (Real.pi + 2) :=
      (le_of_not_gt hX15).trans_lt one_fifth_lt_pi_div_pi_add_two
    have hb := (deriv_jacobiTheta₂Cos_right_bounds_of_lt_pi_div hX hXub Y).1 hsin.le
    exact hb.2.trans_lt
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (jacobiThetaDerivLowerSmall_pos hX)) hsin)

/-- Global strict sign determination: for every $X > 0$ and $Y \in \mathbb{R}$,
$\sin(2\pi Y) < 0 \implies \partial_Y \vartheta(X; Y) > 0$. -/
theorem deriv_jacobiTheta₂Cos_right_pos_of_pos_of_sin_neg {X : ℝ} (hX : 0 < X) {Y : ℝ}
    (hsin : Real.sin (2 * Real.pi * Y) < 0) :
    0 < deriv (jacobiTheta₂Cos X) Y := by
  by_cases hX15 : 1 / 5 < X
  · exact deriv_jacobiTheta₂Cos_right_pos_of_sin_neg hX15 hsin
  · have hXub : X < Real.pi / (Real.pi + 2) :=
      (le_of_not_gt hX15).trans_lt one_fifth_lt_pi_div_pi_add_two
    have hb := (deriv_jacobiTheta₂Cos_right_bounds_of_lt_pi_div hX hXub Y).2 hsin.le
    exact (mul_pos_of_neg_of_neg (neg_neg_of_pos (jacobiThetaDerivLowerSmall_pos hX))
      hsin).trans_le hb.1

private lemma abs_deriv_right_div_le_of_bounds {X L U : ℝ} (hL : 0 < L) (hU_nn : 0 ≤ U)
    (hU : ∀ y : ℝ, |deriv (jacobiTheta₂Cos X) y| ≤ U * |Real.sin (2 * Real.pi * y)|)
    (hL_bd : ∀ y : ℝ, L * |Real.sin (2 * Real.pi * y)| ≤ |deriv (jacobiTheta₂Cos X) y|)
    (k : ℕ) (Y : ℝ) :
    |deriv (jacobiTheta₂Cos X) ((k : ℝ) * Y) / deriv (jacobiTheta₂Cos X) Y| ≤
      (k : ℝ) * (U / L) := by
  by_cases hsin : Real.sin (2 * Real.pi * Y) = 0
  · have h0 := hU Y; rw [hsin, abs_zero, mul_zero, abs_le] at h0
    rw [show deriv (jacobiTheta₂Cos X) Y = 0 by linarith [h0.1, h0.2], div_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg k) (div_nonneg hU_nn hL.le)
  · have hsin_pos : 0 < |Real.sin (2 * Real.pi * Y)| := abs_pos.mpr hsin
    have hsin_k : |Real.sin (2 * Real.pi * ((k : ℝ) * Y))| ≤
        (k : ℝ) * |Real.sin (2 * Real.pi * Y)| := by
      rw [show 2 * Real.pi * ((k : ℝ) * Y) = (k : ℝ) * (2 * Real.pi * Y) by ring]
      exact abs_sin_nat_mul_le k (2 * Real.pi * Y)
    have hnum_ub := (hU ((k : ℝ) * Y)).trans (mul_le_mul_of_nonneg_left hsin_k hU_nn)
    have hratio := div_le_div₀ (by positivity) hnum_ub (mul_pos hL hsin_pos) (hL_bd Y)
    rw [abs_div]; refine hratio.trans_eq ?_; field_simp [hL.ne', hsin_pos.ne']

/-- Harmonic derivative quotient bound for $X \ge 1 / 5$:
$|\partial_Y \vartheta(X; k Y) / \partial_Y \vartheta(X; Y)| \le
k (1 + \mu(X)) / (1 - \mu(X))$. -/
theorem abs_deriv_jacobiTheta₂Cos_right_div_le_of_one_fifth_le (k : ℕ) {X : ℝ} (hX : 1 / 5 ≤ X)
    (Y : ℝ) :
    |deriv (jacobiTheta₂Cos X) ((k : ℝ) * Y) / deriv (jacobiTheta₂Cos X) Y| ≤
      (k : ℝ) * (1 + jacobiThetaMu X) / (1 - jacobiThetaMu X) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hbd := abs_deriv_right_div_le_of_bounds (jacobiThetaDerivLowerLarge_pos hX)
    (jacobiThetaDerivUpperLarge_pos X).le (abs_deriv_jacobiTheta₂Cos_right_le_upperLarge hX0)
    (lowerLarge_mul_abs_sin_le_abs_deriv_jacobiTheta₂Cos_right hX0) k Y
  refine hbd.trans_eq ?_
  rw [jacobiThetaDerivUpperLarge_def, jacobiThetaDerivLowerLarge_def]
  have hpre : 4 * Real.pi * Real.exp (-Real.pi * X) ≠ 0 := by positivity
  field_simp [hpre, (one_sub_jacobiThetaMu_pos hX).ne']

/-- Harmonic derivative quotient bound for $X > 1 / 5$:
$|\partial_Y \vartheta(X; k Y) / \partial_Y \vartheta(X; Y)| \le
k (1 + \mu(X)) / (1 - \mu(X))$. -/
theorem abs_deriv_jacobiTheta₂Cos_right_div_le_of_one_fifth_lt (k : ℕ) {X : ℝ} (hX : 1 / 5 < X)
    (Y : ℝ) :
    |deriv (jacobiTheta₂Cos X) ((k : ℝ) * Y) / deriv (jacobiTheta₂Cos X) Y| ≤
      (k : ℝ) * (1 + jacobiThetaMu X) / (1 - jacobiThetaMu X) :=
  abs_deriv_jacobiTheta₂Cos_right_div_le_of_one_fifth_le k hX.le Y

/-- Harmonic derivative quotient bound for $0 < X < \pi / (\pi + 2)$:
$|\partial_Y \vartheta(X; k Y) / \partial_Y \vartheta(X; Y)| \le
\frac{k}{\pi} e^{\pi / (4 X)}$. -/
theorem abs_deriv_jacobiTheta₂Cos_right_div_le_of_lt_pi_div (k : ℕ) {X : ℝ} (hX : 0 < X)
    (hXub : X < Real.pi / (Real.pi + 2)) (Y : ℝ) :
    |deriv (jacobiTheta₂Cos X) ((k : ℝ) * Y) / deriv (jacobiTheta₂Cos X) Y| ≤
      (k : ℝ) / Real.pi * Real.exp (Real.pi / (4 * X)) := by
  have hbd := abs_deriv_right_div_le_of_bounds (jacobiThetaDerivLowerSmall_pos hX)
    (jacobiThetaDerivUpperSmall_pos hX).le
    (abs_deriv_jacobiTheta₂Cos_right_le_upperSmall hX hXub)
    (lowerSmall_mul_abs_sin_le_abs_deriv_jacobiTheta₂Cos_right hX hXub) k Y
  refine hbd.trans_eq ?_
  rw [jacobiThetaDerivUpperSmall_def, jacobiThetaDerivLowerSmall_def]
  have hr : X ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
  rw [show (k : ℝ) * (X ^ (-(3 / 2 : ℝ)) /
        (Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ)))) =
      (k : ℝ) / Real.pi * (Real.exp (-Real.pi / (4 * X)))⁻¹ by
    field_simp [Real.pi_ne_zero, hr, Real.exp_ne_zero _]]
  rw [show (-Real.pi / (4 * X)) = -(Real.pi / (4 * X)) by ring, Real.exp_neg, inv_inv]

end Real

end
