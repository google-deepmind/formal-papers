module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Large-$X$ and Small-$X$ $Y$-Derivative Bounds for $\vartheta(X; Y)$

This module establishes sharp two-sided bounds on the elliptic derivative
$\frac{\partial}{\partial Y}\vartheta(X; Y)$ of `Real.jacobiTheta₂Cos` in both the large-$X$
Fourier regime (via the higher-mode tail `Real.jacobiThetaMu` $\mu(X)$) and the small-$X$ Poisson
regime $0 < X < \min\{\pi/(\pi + 2), \pi/(4\log\pi)\} = \pi/(\pi + 2)$ (via convexity of the
infinite-product polynomial envelope on $[-1, 1]$ and endpoint second derivatives).

## Main declarations

- `Real.jacobiThetaMu`, `Real.jacobiThetaMu_def`, `Real.jacobiThetaMu_strictAntiOn`,
  `Real.jacobiThetaMu_lt_one`: higher-mode tail $\mu(X)$ and $\mu(X) < 1$ for $X > 1 / 5$.
- `Real.abs_sin_nat_mul_le`, `Real.abs_deriv_jacobiTheta₂Cos_right_add_le`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonneg`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_pos`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonpos`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_neg`: large-$X$ two-sided bounds on
  $\frac{\partial}{\partial Y}\vartheta(X; Y)$.
- `Real.min_pi_div_pi_add_two_eq`, `Real.neg_deriv_jacobiTheta₂Cos_right_div_sin_bounds_small`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonneg`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_pos`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonpos`,
  `Real.deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_neg`: small-$X$ two-sided bounds on
  $\frac{\partial}{\partial Y}\vartheta(X; Y)$ for $0 < X < \pi / (\pi + 2)$.

## References

* Senping Luo, Juncheng Wei, *On minima of difference of theta functions and application to
  hexagonal crystallization*, arXiv:2203.00264 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Real

/-! ### Higher-Mode Tail `Real.jacobiThetaMu` and Large-$X$ $Y$-Derivative Bounds -/

/-- The higher-mode derivative tail series
$\mu(X) = \sum_{n = 0}^{\infty} (n + 2)^2 e^{-\pi ((n + 2)^2 - 1) X}$. -/
def jacobiThetaMu (X : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X)

/-- Definitional unfolding of `Real.jacobiThetaMu`. -/
lemma jacobiThetaMu_def (X : ℝ) :
    jacobiThetaMu X =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := rfl

/-- For every $X > 0$, the series defining `Real.jacobiThetaMu X` is summable. -/
theorem summable_jacobiThetaMu {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) := by
  refine (((_root_.summable_nat_add_iff 1).mpr
    (summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX)).mul_left (Real.exp (Real.pi * X))).congr
    fun _ ↦ by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Strict positivity $\mu(X) > 0$ for every $X > 0$. -/
theorem jacobiThetaMu_pos {X : ℝ} (hX : 0 < X) : 0 < jacobiThetaMu X :=
  (summable_jacobiThetaMu hX).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- `Real.jacobiThetaMu` is strictly decreasing on $(0, \infty)$. -/
theorem jacobiThetaMu_strictAntiOn : StrictAntiOn jacobiThetaMu (Ioi 0) := by
  intro X₁ hX₁ X₂ hX₂ hlt; rw [jacobiThetaMu_def, jacobiThetaMu_def]
  refine (summable_jacobiThetaMu hX₂).tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_
    (summable_jacobiThetaMu hX₁)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    nlinarith [mul_pos Real.pi_pos (by nlinarith : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 - 1)]
  · refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
    rw [show (((0 + 2 : ℕ) : ℝ) ^ 2 - 1) = 3 by norm_num]; nlinarith [Real.pi_pos]

/-- `Real.jacobiThetaMu` is antitone on $(0, \infty)$. -/
theorem jacobiThetaMu_antitoneOn : AntitoneOn jacobiThetaMu (Ioi 0) :=
  jacobiThetaMu_strictAntiOn.antitoneOn

/-- Explicit geometric tail bound on `Real.jacobiThetaMu` when $X > 0$ and $2 e^{-6\pi X} < 1$. -/
theorem jacobiThetaMu_le_add_div {X : ℝ} (hX : 0 < X) (hr : 2 * Real.exp (-6 * Real.pi * X) < 1) :
    jacobiThetaMu X ≤ 4 * Real.exp (-3 * Real.pi * X) +
      9 * Real.exp (-8 * Real.pi * X) / (1 - 2 * Real.exp (-6 * Real.pi * X)) := by
  have hsq_le : ∀ k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hstep : ((k + 1 + 3 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      linarith [show 2 * (9 * (2 : ℝ) ^ k) = 9 * (2 : ℝ) ^ (k + 1) by ring]
  rw [jacobiThetaMu_def, (summable_jacobiThetaMu hX).tsum_eq_zero_add,
    show ((0 + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1) * X) =
      4 * Real.exp (-3 * Real.pi * X) by
      rw [show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num]
      congr 1; congr 1; ring]
  refine add_le_add_right ?_ _
  set q : ℝ := 2 * Real.exp (-6 * Real.pi * X)
  have hq0 : 0 ≤ q := by positivity
  have hgeom := (summable_geometric_of_lt_one hq0 hr).mul_left (9 * Real.exp (-8 * Real.pi * X))
  refine (((_root_.summable_nat_add_iff 1).mpr (summable_jacobiThetaMu hX)).tsum_le_tsum
    (fun k ↦ ?_) hgeom).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hr, div_eq_mul_inv])
  have hexp_le : Real.exp (-Real.pi * (((k + 1 + 2 : ℕ) : ℝ) ^ 2 - 1) * X) ≤
      Real.exp (-8 * Real.pi * X) * (Real.exp (-6 * Real.pi * X)) ^ k := by
    rw [← exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdeg : (8 : ℝ) + 6 * (k : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
    linarith [mul_le_mul_of_nonneg_right hdeg (mul_pos Real.pi_pos hX).le]
  have hk3 : (k + 1 + 2 : ℕ) = k + 3 := by omega
  refine (by rw [hk3]; exact mul_le_mul (hsq_le k) hexp_le (Real.exp_pos _).le (by positivity) :
    _ ≤ (9 * (2 : ℝ) ^ k) *
      (Real.exp (-8 * Real.pi * X) * (Real.exp (-6 * Real.pi * X)) ^ k)).trans_eq
    (by simp only [q, mul_pow]; ring)

/-- Concrete threshold bound $\mu(1 / 5) < 1$. -/
theorem jacobiThetaMu_one_fifth_lt_one : jacobiThetaMu (1 / 5) < 1 := by
  have hexp_inv_lt : ∀ {t B : ℝ}, 0 ≤ t → 0 < B →
      B < ∑ j ∈ Finset.range 5, t ^ j / j.factorial → Real.exp (-t) < 1 / B := fun ht hB hsum ↦ by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt hB (hsum.trans_le (Real.sum_le_exp_of_nonneg ht 5))
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have he3 : Real.exp (-3 * Real.pi * (1 / 5 : ℝ)) < 1 / 5 :=
    (Real.exp_le_exp.mpr (by linarith : -3 * Real.pi * (1 / 5 : ℝ) ≤ -(9 / 5 : ℝ))).trans_lt
      (hexp_inv_lt (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num))
  have he6 : Real.exp (-6 * Real.pi * (1 / 5 : ℝ)) < 1 / 20 :=
    (Real.exp_le_exp.mpr (by linarith : -6 * Real.pi * (1 / 5 : ℝ) ≤ -(18 / 5 : ℝ))).trans_lt
      (hexp_inv_lt (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num))
  have he8 : Real.exp (-8 * Real.pi * (1 / 5 : ℝ)) < 1 / 50 :=
    (Real.exp_le_exp.mpr (by linarith : -8 * Real.pi * (1 / 5 : ℝ) ≤ -(24 / 5 : ℝ))).trans_lt
      (hexp_inv_lt (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num))
  have hbound := jacobiThetaMu_le_add_div (by norm_num : (0 : ℝ) < 1 / 5) (by linarith)
  have hdiv : 9 * Real.exp (-8 * Real.pi * (1 / 5 : ℝ)) /
      (1 - 2 * Real.exp (-6 * Real.pi * (1 / 5 : ℝ))) < (9 / 50) / (9 / 10) :=
    (div_lt_div_of_pos_right (by linarith : 9 * Real.exp (-8 * Real.pi * (1 / 5 : ℝ)) < 9 / 50)
      (by linarith)).trans (div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith))
  linarith

/-- For every $X > 1 / 5$, one has $\mu(X) < 1$. -/
theorem jacobiThetaMu_lt_one {X : ℝ} (hX : 1 / 5 < X) : jacobiThetaMu X < 1 :=
  (jacobiThetaMu_strictAntiOn (by norm_num : (1 / 5 : ℝ) ∈ Ioi 0)
    (by simp only [mem_Ioi]; linarith) hX).trans jacobiThetaMu_one_fifth_lt_one

/-- Multiple-angle sine bound $|\sin(k \theta)| \le k |\sin \theta|$ ($k \in \mathbb{N}$). -/
theorem abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ)
      (abs_nonneg (Real.sin ((k : ℝ) * θ)))
    have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((k : ℝ) * θ))
      (abs_nonneg (Real.sin θ))
    push_cast; linarith

/-- **First-harmonic approximation of $\frac{\partial}{\partial Y}\vartheta(X; Y)$** ($X > 0$). -/
theorem abs_deriv_jacobiTheta₂Cos_right_add_le {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |deriv (jacobiTheta₂Cos X) Y +
        4 * Real.pi * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y)| ≤
      4 * Real.pi * Real.exp (-Real.pi * X) * jacobiThetaMu X * |Real.sin (2 * Real.pi * Y)| := by
  have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
    (summable_pow_mul_exp_neg_pi_mul_sq_nat 1 hX).of_norm_bounded fun n ↦ by
      have hp : 0 < ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) :=
        by positivity
      simp only [pow_one, Real.norm_eq_abs]; rw [abs_mul, abs_of_pos hp]
      exact mul_le_of_le_one_right hp.le (Real.abs_sin_le_one _)
  have htail := (_root_.summable_nat_add_iff 1).mpr hsum
  have hsplit : deriv (jacobiTheta₂Cos X) Y +
      4 * Real.pi * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) =
      -(4 * Real.pi) * ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y) := by
    rw [deriv_jacobiTheta₂Cos_right hX Y, hsum.tsum_eq_zero_add,
      show ((0 + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * Y) =
        Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) by norm_num]
    change -4 * Real.pi * (Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) +
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)) +
      4 * Real.pi * Real.exp (-Real.pi * X) * Real.sin (2 * Real.pi * Y) = _; ring
  have hrhs_eq :
      4 * Real.pi * Real.exp (-Real.pi * X) * jacobiThetaMu X * |Real.sin (2 * Real.pi * Y)| =
        4 * Real.pi * ∑' n : ℕ, Real.exp (-Real.pi * X) *
          (((n + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X)) *
          |Real.sin (2 * Real.pi * Y)| := by
    rw [jacobiThetaMu_def, mul_assoc (4 * Real.pi), ← tsum_mul_left, mul_assoc, ← tsum_mul_right]
  rw [hsplit, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 * Real.pi), hrhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm htail.norm).trans (htail.norm.tsum_le_tsum (fun n ↦ ?_)
    (((summable_jacobiThetaMu hX).mul_left (Real.exp (-Real.pi * X))).mul_right
      |Real.sin (2 * Real.pi * Y)|))
  have hsin : |Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)| ≤
      ((n + 2 : ℕ) : ℝ) * |Real.sin (2 * Real.pi * Y)| := by
    rw [show 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y = ((n + 2 : ℕ) : ℝ) * (2 * Real.pi * Y) by ring]
    exact abs_sin_nat_mul_le (n + 2) (2 * Real.pi * Y)
  have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  change ‖((n + 2 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2 * X) *
    Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * Y)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hn2, abs_of_pos (Real.exp_pos _),
    show Real.exp (-Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2 * X) =
      Real.exp (-Real.pi * X) * Real.exp (-Real.pi * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) * X) by
      rw [← Real.exp_add]; congr 1; ring]
  exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq (by ring)

/-- **Large-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) \ge 0$** ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonneg {X : ℝ} (hX : 0 < X) {Y : ℝ}
    (hY : 0 ≤ Real.sin (2 * Real.pi * Y)) :
    -4 * Real.pi * Real.exp (-Real.pi * X) * (1 + jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) ≤
        deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -4 * Real.pi * Real.exp (-Real.pi * X) *
        (1 - jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) := by
  have h := abs_deriv_jacobiTheta₂Cos_right_add_le hX Y
  rw [abs_of_nonneg hY, abs_le] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Large-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) > 0$** ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_pos {X : ℝ} (hX : 0 < X) {Y : ℝ}
    (hY : 0 < Real.sin (2 * Real.pi * Y)) :
    -4 * Real.pi * Real.exp (-Real.pi * X) * (1 + jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) ≤
        deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -4 * Real.pi * Real.exp (-Real.pi * X) *
        (1 - jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) :=
  deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonneg hX hY.le

/-- **Large-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) \le 0$** ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonpos {X : ℝ} (hX : 0 < X) {Y : ℝ}
    (hY : Real.sin (2 * Real.pi * Y) ≤ 0) :
    -4 * Real.pi * Real.exp (-Real.pi * X) * (1 - jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) ≤
        deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -4 * Real.pi * Real.exp (-Real.pi * X) *
        (1 + jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) := by
  have h := abs_deriv_jacobiTheta₂Cos_right_add_le hX Y
  rw [abs_of_nonpos hY, abs_le] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Large-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) < 0$** ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_neg {X : ℝ} (hX : 0 < X) {Y : ℝ}
    (hY : Real.sin (2 * Real.pi * Y) < 0) :
    -4 * Real.pi * Real.exp (-Real.pi * X) * (1 - jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) ≤
        deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -4 * Real.pi * Real.exp (-Real.pi * X) *
        (1 + jacobiThetaMu X) * Real.sin (2 * Real.pi * Y) :=
  deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_nonpos hX hY.le

/-- For $X > 1 / 5$ and $\sin(2\pi Y) > 0$, $\frac{\partial}{\partial Y}\vartheta(X; Y) < 0$. -/
theorem deriv_jacobiTheta₂Cos_right_neg_of_sin_pos {X : ℝ} (hX : 1 / 5 < X) {Y : ℝ}
    (hY : 0 < Real.sin (2 * Real.pi * Y)) : deriv (jacobiTheta₂Cos X) Y < 0 := by
  have hmu : 0 < 1 - jacobiThetaMu X := sub_pos.mpr (jacobiThetaMu_lt_one hX)
  have hub := (deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_pos (by linarith : 0 < X) hY).2
  have hpos : 0 < 4 * Real.pi * Real.exp (-Real.pi * X) * (1 - jacobiThetaMu X) *
      Real.sin (2 * Real.pi * Y) := by positivity
  linarith

/-- For $X > 1 / 5$ and $\sin(2\pi Y) < 0$, $\frac{\partial}{\partial Y}\vartheta(X; Y) > 0$. -/
theorem deriv_jacobiTheta₂Cos_right_pos_of_sin_neg {X : ℝ} (hX : 1 / 5 < X) {Y : ℝ}
    (hY : Real.sin (2 * Real.pi * Y) < 0) : 0 < deriv (jacobiTheta₂Cos X) Y := by
  have hmu : 0 < 1 - jacobiThetaMu X := sub_pos.mpr (jacobiThetaMu_lt_one hX)
  have hlb := (deriv_jacobiTheta₂Cos_right_bounds_large_of_sin_neg (by linarith : 0 < X) hY).1
  have h1 : 0 < 4 * Real.pi * Real.exp (-Real.pi * X) * (1 - jacobiThetaMu X) := by positivity
  nlinarith

/-! ### Small-$X$ Convexity-Poisson $Y$-Derivative Bounds -/

/-- Exact comparison of small-$X$ thresholds:
$\min\!\bigl\{\frac{\pi}{\pi + 2},\, \frac{\pi}{4\log\pi}\bigr\} = \frac{\pi}{\pi + 2}$. -/
theorem min_pi_div_pi_add_two_eq :
    min (Real.pi / (Real.pi + 2)) (Real.pi / (4 * Real.log Real.pi)) =
      Real.pi / (Real.pi + 2) := by
  apply min_eq_left
  have hpi_lt : Real.pi < Real.exp (5 / 4) :=
    Real.pi_lt_d2.trans ((by simp [Finset.sum_range_succ, Nat.factorial]; norm_num :
      (3.15 : ℝ) < ∑ j ∈ Finset.range 4, (5 / 4 : ℝ) ^ j / j.factorial).trans_le
      (Real.sum_le_exp_of_nonneg (by norm_num) 4))
  have hlog_pos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlog_lt : Real.log Real.pi < 5 / 4 := (Real.log_lt_iff_lt_exp Real.pi_pos).mpr hpi_lt
  exact (div_lt_div_of_pos_left Real.pi_pos (by positivity)
    (by linarith [Real.pi_gt_three] : 4 * Real.log Real.pi < Real.pi + 2)).le

private noncomputable def thetaProdAuxC (X : ℝ) (z : ℂ) : ℂ :=
  (∏' n : ℕ, (1 - ((Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X) : ℝ) : ℂ))) *
    ∏' n : ℕ, (1 + (((Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) +
      2 * ((Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) * z))

private noncomputable def thetaProdAux (X c : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X)) *
    (1 + Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) +
      2 * Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) * c)

private lemma thetaProdAux_eq_re {X : ℝ} (hX : 0 < X) (c : ℝ) :
    thetaProdAux X c = (thetaProdAuxC X (c : ℂ)).re := by
  have hm₁ := multipliable_jacobiTheta₂Cos_factor_left hX
  have hm₂ := multipliable_jacobiTheta₂Cos_factor_right hX c
  have hsplit : thetaProdAux X c =
      (∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X))) *
        ∏' n : ℕ, (1 + (Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) +
          2 * Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) * c)) := by
    rw [thetaProdAux, ← hm₁.tprod_mul hm₂]; exact tprod_congr fun _ ↦ by ring
  have hmap₁ := (hm₁.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  have hmap₂ := (hm₂.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  simp only [Complex.ofRealHom_eq_coe, Function.comp_apply] at hmap₁ hmap₂
  have hcoe : ((thetaProdAux X c : ℝ) : ℂ) = thetaProdAuxC X (c : ℂ) := by
    rw [hsplit, Complex.ofReal_mul, ← hmap₁, ← hmap₂, thetaProdAuxC]
    congr 1 <;> exact tprod_congr fun _ ↦ by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← hcoe, Complex.ofReal_re]

private lemma differentiable_thetaProdAuxC {X : ℝ} (hX : 0 < X) :
    Differentiable ℂ (thetaProdAuxC X) := by
  rw [← differentiableOn_univ]
  have hq_lt : Real.exp (-2 * Real.pi * X) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hloc : HasProdLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ 1 + (((Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) +
        2 * ((Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) * z))
      (fun z : ℂ ↦ ∏' n : ℕ, (1 + (((Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) +
        2 * ((Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) : ℝ) : ℂ) * z))) univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left
      ((1 + 2 * max M 0) * Real.exp (-Real.pi * X))).hasProdUniformlyOn_nat_one_add hK
      (.of_forall fun n z hz ↦
        norm_jacobiTheta₂Cos_prodTerm_le hX n ((hM z hz).trans (le_max_left M 0)))
      fun _ ↦ by fun_prop
  exact (differentiableOn_const _).mul (hloc.differentiableOn
    (.of_forall fun _ ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop) isOpen_univ)

private lemma contDiff_thetaProdAux {X : ℝ} (hX : 0 < X) : ContDiff ℝ 2 (thetaProdAux X) := by
  rw [funext (thetaProdAux_eq_re hX)]
  exact Complex.reCLM.contDiff.comp
    ((((differentiable_thetaProdAuxC hX).contDiff (n := 2)).restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)

private lemma convexOn_thetaProdAux {X : ℝ} (hX : 0 < X) :
    ConvexOn ℝ (Icc (-1) 1) (thetaProdAux X) := by
  let u : ℕ → ℝ → ℝ := fun n c ↦ (1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X)) *
    (1 + Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) +
      2 * Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X) * c)
  have hu : ∀ n : ℕ, (∀ c ∈ Icc (-1 : ℝ) 1, 0 ≤ u n c) ∧
      MonotoneOn (u n) (Icc (-1) 1) ∧ ConvexOn ℝ (Icc (-1) 1) (u n) := fun n ↦ by
    have hpos : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
    have ha : 0 < 1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    set r : ℝ := Real.exp (-(2 * (n : ℝ) + 1) * Real.pi * X)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr2 : Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X) = r ^ 2 := by
      simp only [r, sq, ← Real.exp_add]; congr 1; ring
    refine ⟨fun c hc ↦ by
        simp only [u, hr2]; exact mul_nonneg ha.le (by nlinarith [hc.1, sq_nonneg (1 - r)]),
      fun _ _ _ _ hxy ↦ by simp only [u, hr2]; exact mul_le_mul_of_nonneg_left (by nlinarith) ha.le,
      ⟨convex_Icc (-1) 1, fun _ _ _ _ a b _ _ hab ↦ le_of_eq (by
        simp only [u, smul_eq_mul]
        linear_combination -(1 - Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * X)) *
          (1 + Real.exp (-2 * (2 * (n : ℝ) + 1) * Real.pi * X)) * hab)⟩⟩
  let P : ℕ → ℝ → ℝ := fun N c ↦ ∏ n ∈ Finset.range N, u n c
  have hP : ∀ N : ℕ, (∀ c ∈ Icc (-1 : ℝ) 1, 0 ≤ P N c) ∧
      MonotoneOn (P N) (Icc (-1) 1) ∧ ConvexOn ℝ (Icc (-1) 1) (P N) := fun N ↦ by
    induction N with
    | zero => exact ⟨fun _ _ ↦ by simp [P], fun _ _ _ _ _ ↦ by simp [P],
        ⟨convex_Icc (-1) 1, fun _ _ _ _ a b _ _ hab ↦ by simp [P, hab]⟩⟩
    | succ N ih =>
      obtain ⟨hf0, hfm, hfc⟩ := ih; obtain ⟨hg0, hgm, hgc⟩ := hu N
      have hstep : ∀ c, P (N + 1) c = P N c * u N c := fun c ↦ Finset.prod_range_succ (u · c) N
      refine ⟨fun c hc ↦ by rw [hstep]; exact mul_nonneg (hf0 c hc) (hg0 c hc),
        fun x hx y hy hxy ↦ by
          rw [hstep, hstep]; exact mul_le_mul (hfm hx hy hxy) (hgm hx hy hxy) (hg0 x hx) (hf0 y hy),
        ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
      have hcheb : 0 ≤ (P N x - P N y) * (u N x - u N y) := by
        rcases le_total x y with hxy | hyx
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hfm hx hy hxy)) (sub_nonpos.mpr (hgm hx hy hxy))
        · exact mul_nonneg (sub_nonneg.mpr (hfm hy hx hyx)) (sub_nonneg.mpr (hgm hy hx hyx))
      have hmul : P N (a * x + b * y) * u N (a * x + b * y) ≤
          (a * P N x + b * P N y) * (a * u N x + b * u N y) := by
        simpa only [smul_eq_mul] using mul_le_mul (hfc.2 hx hy ha hb hab) (hgc.2 hx hy ha hb hab)
          (hg0 _ ((convex_Icc (-1) 1) hx hy ha hb hab))
          (add_nonneg (mul_nonneg ha (hf0 x hx)) (mul_nonneg hb (hf0 y hy)))
      have hid : (a * P N x + b * P N y) * (a * u N x + b * u N y) =
          a * (P N x * u N x) + b * (P N y * u N y) -
            a * b * ((P N x - P N y) * (u N x - u N y)) := by
        linear_combination (a * P N x * u N x + b * P N y * u N y) * hab
      simp only [smul_eq_mul, hstep]
      linarith [mul_nonneg (mul_nonneg ha hb) hcheb]
  refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlim : ∀ c : ℝ, Tendsto (fun N : ℕ ↦ P N c) atTop (𝓝 (thetaProdAux X c)) := fun c ↦
    (multipliable_jacobiTheta₂Cos_factor hX c).hasProd.tendsto_prod_nat
  exact le_of_tendsto_of_tendsto (hlim (a * x + b * y))
    (((hlim x).const_mul a).add ((hlim y).const_mul b))
    (Eventually.of_forall fun N ↦ (hP N).2.2.2 hx hy ha hb hab)

private lemma hasDerivAt_jacobiTheta₂Cos_right_thetaProdAux {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (jacobiTheta₂Cos X) (-2 * Real.pi * Real.sin (2 * Real.pi * Y) *
      deriv (thetaProdAux X) (Real.cos (2 * Real.pi * Y))) Y := by
  have hF := (contDiff_thetaProdAux hX).differentiable (by norm_num)
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) Y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id Y).const_mul (2 * Real.pi)
  rw [funext (jacobiTheta₂Cos_eq_tprod hX)]
  refine ((hF (Real.cos (2 * Real.pi * Y))).hasDerivAt.comp Y hlin.cos).congr_deriv ?_; ring

private lemma summable_poisson_deriv2_term {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℤ ↦ (2 * Real.pi * ((n : ℝ) - Y) ^ 2 / X - 1) *
      Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  set s : ℝ := Real.sqrt (X / (2 * Real.pi))
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr (div_pos hX (by positivity))
  have hs_sq : s ^ 2 = X / (2 * Real.pi) := Real.sq_sqrt (div_nonneg hX.le (by positivity))
  refine ((((summable_pow_mul_exp_neg_sub_sq 2 Y hs_ne).mul_left (2 * Real.pi / X)).add
    ((summable_pow_mul_exp_neg_sub_sq 1 Y hs_ne).mul_left (-4 * Real.pi * Y / X))).add
    ((summable_pow_mul_exp_neg_sub_sq 0 Y hs_ne).mul_left
      (2 * Real.pi * Y ^ 2 / X - 1))).congr fun n ↦ ?_
  rw [show -((n : ℝ) - Y) ^ 2 / (2 * s ^ 2) = -Real.pi * ((n : ℝ) - Y) ^ 2 / X by
    rw [hs_sq]; field_simp [Real.pi_ne_zero, hX.ne']]; field_simp [hX.ne']; ring

private lemma deriv2_jacobiTheta₂Cos_right_eq_poisson {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (deriv (jacobiTheta₂Cos X)) Y = 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) *
      ∑' n : ℤ, (2 * Real.pi * ((n : ℝ) - Y) ^ 2 / X - 1) *
        Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  set s : ℝ := Real.sqrt (X / (2 * Real.pi))
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr (div_pos hX (by positivity))
  have hs_sq : s ^ 2 = X / (2 * Real.pi) := Real.sq_sqrt (div_nonneg hX.le (by positivity))
  have hd₁ := hasDerivAt_tsum_pow_mul_exp_neg_sub_sq 1 Y s
  have hd₀ := (hasDerivAt_id Y).mul (hasDerivAt_gaussianLatticeSum Y s)
  have hcomb_pt : ∀ y : ℝ,
      (∑' n : ℤ, (y - (n : ℝ)) * Real.exp (-Real.pi * (y - (n : ℝ)) ^ 2 / X)) =
      y * gaussianLatticeSum y s -
        ∑' n : ℤ, (n : ℝ) ^ 1 * Real.exp (-((n : ℝ) - y) ^ 2 / (2 * s ^ 2)) := fun y ↦ by
    have hs1 := summable_pow_mul_exp_neg_sub_sq 1 y hs_ne
    have hs0 : Summable fun n : ℤ ↦ y * Real.exp (-((n : ℝ) - y) ^ 2 / (2 * s ^ 2)) := by
      simpa only [pow_zero, one_mul] using (summable_pow_mul_exp_neg_sub_sq 0 y hs_ne).mul_left y
    rw [gaussianLatticeSum_def, ← tsum_mul_left, ← hs0.tsum_sub hs1]
    exact tsum_congr fun n ↦ by
      rw [show -((n : ℝ) - y) ^ 2 / (2 * s ^ 2) = -Real.pi * (y - (n : ℝ)) ^ 2 / X by
        rw [hs_sq]; field_simp [Real.pi_ne_zero, hX.ne']; ring]; ring
  have hd_diff : HasDerivAt (deriv (jacobiTheta₂Cos X)) _ Y :=
    ((hd₀.sub hd₁).const_mul (-2 * Real.pi * X ^ (-(3 / 2 : ℝ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        rw [deriv_jacobiTheta₂Cos_right_eq_poisson hX y, hcomb_pt y]; rfl)
  rw [hd_diff.deriv]
  have hs_sum2 := ((((summable_pow_mul_exp_neg_sub_sq 2 Y hs_ne).mul_left (1 / s ^ 2)).add
    ((summable_pow_mul_exp_neg_sub_sq 1 Y hs_ne).mul_left (-2 * Y / s ^ 2))).add
    ((summable_pow_mul_exp_neg_sub_sq 0 Y hs_ne).mul_left (Y ^ 2 / s ^ 2))).congr
    (g := fun n : ℤ ↦ ((n : ℝ) - Y) ^ 2 / s ^ 2 * Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2)))
    fun _ ↦ by ring
  have hsA := (((summable_pow_mul_exp_neg_sub_sq 2 Y hs_ne).mul_left (1 / s ^ 2)).sub
    ((summable_pow_mul_exp_neg_sub_sq 1 Y hs_ne).mul_left (Y / s ^ 2))).congr
    (g := fun n : ℤ ↦ (n : ℝ) ^ 1 * (((n : ℝ) - Y) / s ^ 2 *
      Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2)))) fun _ ↦ by ring
  have hsB := (((summable_pow_mul_exp_neg_sub_sq 1 Y hs_ne).mul_left (Y / s ^ 2)).sub
    ((summable_pow_mul_exp_neg_sub_sq 0 Y hs_ne).mul_left (Y ^ 2 / s ^ 2))).congr
    (g := fun n : ℤ ↦ Y * (((n : ℝ) - Y) / s ^ 2 *
      Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2)))) fun _ ↦ by ring
  have hlin1 : (∑' n : ℤ, (n : ℝ) ^ 1 * (((n : ℝ) - Y) / s ^ 2 *
        Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2)))) -
      Y * (∑' n : ℤ, ((n : ℝ) - Y) / s ^ 2 * Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2))) =
      ∑' n : ℤ, ((n : ℝ) - Y) ^ 2 / s ^ 2 * Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2)) := by
    rw [← tsum_mul_left, ← hsA.tsum_sub hsB]; exact tsum_congr fun _ ↦ by ring
  have hdiff_final : (∑' n : ℤ, ((n : ℝ) - Y) ^ 2 / s ^ 2 *
        Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2))) - gaussianLatticeSum Y s =
      ∑' n : ℤ, (2 * Real.pi * ((n : ℝ) - Y) ^ 2 / X - 1) *
        Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
    rw [gaussianLatticeSum_def, ← hs_sum2.tsum_sub (hasSum_gaussianLatticeSum Y hs_ne).summable]
    exact tsum_congr fun n ↦ by
      rw [show -((n : ℝ) - Y) ^ 2 / (2 * s ^ 2) = -Real.pi * ((n : ℝ) - Y) ^ 2 / X by
        rw [hs_sq]; field_simp [Real.pi_ne_zero, hX.ne'], hs_sq]
      field_simp [Real.pi_ne_zero, hX.ne']
  simp only [id_eq]
  rw [show (1 * gaussianLatticeSum Y s +
        Y * ∑' n : ℤ, ((n : ℝ) - Y) / s ^ 2 * Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2))) -
      ∑' n : ℤ, (n : ℝ) ^ 1 * (((n : ℝ) - Y) / s ^ 2 *
        Real.exp (-((n : ℝ) - Y) ^ 2 / (2 * s ^ 2))) =
      -∑' n : ℤ, (2 * Real.pi * ((n : ℝ) - Y) ^ 2 / X - 1) *
        Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) by linarith [hlin1, hdiff_final]]; ring

private lemma deriv2_jacobiTheta₂Cos_right_eq_thetaProdAux {X : ℝ} (hX : 0 < X)
    {Y : ℝ} (hsin : Real.sin (2 * Real.pi * Y) = 0) :
    deriv (deriv (jacobiTheta₂Cos X)) Y = -4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * Y) *
      deriv (thetaProdAux X) (Real.cos (2 * Real.pi * Y)) := by
  have hF' := (contDiff_thetaProdAux hX).differentiable_deriv_two
  have hcos : Differentiable ℝ (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) := by fun_prop
  have hg := (hF'.comp hcos) Y
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) Y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id Y).const_mul (2 * Real.pi)
  have hprod : HasDerivAt (deriv (jacobiTheta₂Cos X)) _ Y :=
    ((hlin.sin.mul hg.hasDerivAt).const_mul (-2 * Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        rw [(hasDerivAt_jacobiTheta₂Cos_right_thetaProdAux hX y).deriv]
        change -2 * Real.pi * Real.sin (2 * Real.pi * y) *
            deriv (thetaProdAux X) (Real.cos (2 * Real.pi * y)) =
          -2 * Real.pi * (Real.sin (2 * Real.pi * y) *
            deriv (thetaProdAux X) (Real.cos (2 * Real.pi * y))); ring)
  rw [hprod.deriv, hsin, Function.comp_apply]; ring

private lemma two_pi_mul_deriv_thetaProdAux_bounds {X : ℝ} (hX₀ : 0 < X)
    (hX₁ : X < Real.pi / (Real.pi + 2)) (c : ℝ) (hc : c ∈ Icc (-1) 1) :
    Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ)) ≤
        2 * Real.pi * deriv (thetaProdAux X) c ∧
      2 * Real.pi * deriv (thetaProdAux X) c ≤ X ^ (-(3 / 2 : ℝ)) := by
  have hF_diff := (contDiff_thetaProdAux hX₀).differentiable (by norm_num)
  have hmono := (convexOn_thetaProdAux hX₀).monotoneOn_deriv fun x _ ↦ hF_diff x
  have hX_lt_one : X < 1 := hX₁.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hub_one : 2 * Real.pi * deriv (thetaProdAux X) 1 ≤ X ^ (-(3 / 2 : ℝ)) := by
    have hd_prod := deriv2_jacobiTheta₂Cos_right_eq_thetaProdAux hX₀ (Y := 0) (by simp)
    simp only [mul_zero, Real.cos_zero, mul_one] at hd_prod
    let f₀ : ℤ → ℝ := fun n ↦
      (2 * Real.pi * ((n : ℝ) - 0) ^ 2 / X - 1) * Real.exp (-Real.pi * ((n : ℝ) - 0) ^ 2 / X)
    have hsplit₀ := tsum_int_eq_zero_add_two_mul_tsum_pnat (f := f₀) (fun n ↦ by simp [f₀])
      (summable_poisson_deriv2_term hX₀ 0); simp only [two_smul] at hsplit₀
    have hf₀_tail : 0 ≤ ∑' n : ℕ+, f₀ n := tsum_nonneg fun n ↦ by
      simp only [f₀, sub_zero]; refine mul_nonneg ?_ (Real.exp_pos _).le
      have hpos : (1 : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast n.property
      have h2pi : 1 * X ≤ 2 * Real.pi * ((n : ℤ) : ℝ) ^ 2 := by nlinarith [Real.pi_gt_three]
      rwa [sub_nonneg, le_div_iff₀ hX₀]
    have hge : (-1 : ℝ) ≤ ∑' n : ℤ, f₀ n := by
      rw [hsplit₀, show f₀ 0 = -1 by simp [f₀]]; linarith
    have hd_ge : -2 * Real.pi * X ^ (-(3 / 2 : ℝ)) ≤ deriv (deriv (jacobiTheta₂Cos X)) 0 := by
      rw [deriv2_jacobiTheta₂Cos_right_eq_poisson hX₀ 0]
      change -2 * Real.pi * X ^ (-(3 / 2 : ℝ)) ≤ 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) * ∑' n : ℤ, f₀ n
      nlinarith [show 0 < 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) by positivity]
    rw [hd_prod, show -4 * Real.pi ^ 2 * deriv (thetaProdAux X) 1 =
      (-2 * Real.pi) * (2 * Real.pi * deriv (thetaProdAux X) 1) by ring] at hd_ge
    nlinarith [Real.pi_pos]
  have hlb_neg_one : Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ)) ≤
      2 * Real.pi * deriv (thetaProdAux X) (-1) := by
    have hd_prod := deriv2_jacobiTheta₂Cos_right_eq_thetaProdAux hX₀ (Y := 1 / 2)
      (by rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi])
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi] at hd_prod
    have hpi_div_X : Real.pi + 2 < Real.pi / X := by
      rw [lt_div_iff₀ hX₀, mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < Real.pi + 2)).mp hX₁
    let g : ℤ → ℝ := fun n ↦ (2 * Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / X - 1) *
      Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / X)
    have hg_nonneg : ∀ n : ℤ, 0 ≤ g n := fun n ↦ by
      simp only [g]; refine mul_nonneg ?_ (Real.exp_pos _).le
      have hodd : (1 : ℤ) ≤ (2 * n - 1) ^ 2 := by
        rcases lt_trichotomy (2 * n - 1) 0 with hn | hn | hn
        · have hn1 : 2 * n - 1 ≤ -1 := by omega
          nlinarith
        · omega
        · have hn1 : 1 ≤ 2 * n - 1 := by omega
          nlinarith
      have hodd_real : (1 : ℝ) ≤ (2 * (n : ℝ) - 1) ^ 2 := by exact_mod_cast hodd
      have h1 := mul_lt_mul_of_pos_right hpi_div_X hX₀
      rw [div_mul_cancel₀ _ hX₀.ne'] at h1
      rw [sub_nonneg, le_div_iff₀ hX₀]; nlinarith [Real.pi_pos]
    have hpair_le : g 0 + g 1 ≤ ∑' n : ℤ, g n := by
      simpa only [Finset.sum_pair zero_ne_one] using
        (summable_poisson_deriv2_term hX₀ (1 / 2)).sum_le_tsum ({0, 1} : Finset ℤ)
          (fun n _ ↦ hg_nonneg n)
    have hg01 : g 0 + g 1 = (Real.pi / X - 2) * Real.exp (-Real.pi / (4 * X)) := by
      simp only [g, Int.cast_zero, Int.cast_one]
      rw [show -Real.pi * ((0 : ℝ) - 1 / 2) ^ 2 / X = -Real.pi / (4 * X) by
          field_simp [hX₀.ne']; ring,
        show -Real.pi * ((1 : ℝ) - 1 / 2) ^ 2 / X = -Real.pi / (4 * X) by
          field_simp [hX₀.ne']; ring]
      field_simp [hX₀.ne']; ring
    have hsum_ge : Real.pi * Real.exp (-Real.pi / (4 * X)) ≤ ∑' n : ℤ, g n := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : Real.pi ≤ Real.pi / X - 2)
        (Real.exp_pos (-Real.pi / (4 * X))).le]
    have hd_ge : 2 * Real.pi * (Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ))) ≤
        deriv (deriv (jacobiTheta₂Cos X)) (1 / 2) := by
      rw [deriv2_jacobiTheta₂Cos_right_eq_poisson hX₀ (1 / 2)]
      change 2 * Real.pi * (Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ))) ≤
        2 * Real.pi * X ^ (-(3 / 2 : ℝ)) * ∑' n : ℤ, g n
      have hpos_pref : 0 < 2 * Real.pi * X ^ (-(3 / 2 : ℝ)) := by positivity
      linarith [mul_le_mul_of_nonneg_left hsum_ge hpos_pref.le]
    rw [hd_prod, show -4 * Real.pi ^ 2 * (-1) * deriv (thetaProdAux X) (-1) =
      2 * Real.pi * (2 * Real.pi * deriv (thetaProdAux X) (-1)) by ring] at hd_ge
    exact le_of_mul_le_mul_left hd_ge (by positivity : 0 < 2 * Real.pi)
  exact ⟨hlb_neg_one.trans
      (mul_le_mul_of_nonneg_left (hmono (by norm_num) hc hc.1) (by positivity)),
    (mul_le_mul_of_nonneg_left (hmono hc (by norm_num) hc.2) (by positivity)).trans hub_one⟩

/-- **Small-$X$ quotient bounds on $\frac{\partial}{\partial Y}\vartheta(X; Y)$**: for
$0 < X < \frac{\pi}{\pi + 2}$ and $\sin(2\pi Y) \neq 0$,
$\pi e^{-\pi / (4X)} X^{-3/2} \le \frac{-\frac{\partial}{\partial Y}\vartheta(X; Y)}{\sin(2\pi Y)}
\le X^{-3/2}$. -/
theorem neg_deriv_jacobiTheta₂Cos_right_div_sin_bounds_small {X : ℝ} (hX₀ : 0 < X)
    (hX₁ : X < Real.pi / (Real.pi + 2)) {Y : ℝ} (hY : Real.sin (2 * Real.pi * Y) ≠ 0) :
    Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ)) ≤
        -deriv (jacobiTheta₂Cos X) Y / Real.sin (2 * Real.pi * Y) ∧
      -deriv (jacobiTheta₂Cos X) Y / Real.sin (2 * Real.pi * Y) ≤ X ^ (-(3 / 2 : ℝ)) := by
  rw [show -deriv (jacobiTheta₂Cos X) Y / Real.sin (2 * Real.pi * Y) =
      2 * Real.pi * deriv (thetaProdAux X) (Real.cos (2 * Real.pi * Y)) by
    rw [(hasDerivAt_jacobiTheta₂Cos_right_thetaProdAux hX₀ Y).deriv]; field_simp [hY]]
  exact two_pi_mul_deriv_thetaProdAux_bounds hX₀ hX₁ (Real.cos (2 * Real.pi * Y))
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- **Small-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) \ge 0$**: for
$0 < X < \frac{\pi}{\pi + 2}$, $-X^{-3/2}\sin(2\pi Y) \le \frac{\partial}{\partial Y}\vartheta(X; Y)
\le -\pi e^{-\pi / (4X)} X^{-3/2}\sin(2\pi Y)$. -/
theorem deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonneg {X : ℝ} (hX₀ : 0 < X)
    (hX₁ : X < Real.pi / (Real.pi + 2)) {Y : ℝ} (hY : 0 ≤ Real.sin (2 * Real.pi * Y)) :
    -X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) ≤ deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -Real.pi * Real.exp (-Real.pi / (4 * X)) *
        X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) := by
  obtain ⟨hlb, hub⟩ := two_pi_mul_deriv_thetaProdAux_bounds hX₀ hX₁ (Real.cos (2 * Real.pi * Y))
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [(hasDerivAt_jacobiTheta₂Cos_right_thetaProdAux hX₀ Y).deriv]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hub hY],
    by linarith [mul_le_mul_of_nonneg_right hlb hY]⟩

/-- **Small-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) > 0$**
($0 < X < \frac{\pi}{\pi + 2}$). -/
theorem deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_pos {X : ℝ} (hX₀ : 0 < X)
    (hX₁ : X < Real.pi / (Real.pi + 2)) {Y : ℝ} (hY : 0 < Real.sin (2 * Real.pi * Y)) :
    -X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) ≤ deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -Real.pi * Real.exp (-Real.pi / (4 * X)) *
        X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) :=
  deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonneg hX₀ hX₁ hY.le

/-- **Small-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) \le 0$**: for
$0 < X < \frac{\pi}{\pi + 2}$, $-\pi e^{-\pi / (4X)} X^{-3/2}\sin(2\pi Y) \le
\frac{\partial}{\partial Y}\vartheta(X; Y) \le -X^{-3/2}\sin(2\pi Y)$. -/
theorem deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonpos {X : ℝ} (hX₀ : 0 < X)
    (hX₁ : X < Real.pi / (Real.pi + 2)) {Y : ℝ} (hY : Real.sin (2 * Real.pi * Y) ≤ 0) :
    -Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) ≤
        deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) := by
  obtain ⟨hlb, hub⟩ := two_pi_mul_deriv_thetaProdAux_bounds hX₀ hX₁ (Real.cos (2 * Real.pi * Y))
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [(hasDerivAt_jacobiTheta₂Cos_right_thetaProdAux hX₀ Y).deriv]
  have hY' : 0 ≤ -Real.sin (2 * Real.pi * Y) := neg_nonneg.mpr hY
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hlb hY'],
    by linarith [mul_le_mul_of_nonneg_right hub hY']⟩

/-- **Small-$X$ directional $Y$-derivative bounds when $\sin(2\pi Y) < 0$**
($0 < X < \frac{\pi}{\pi + 2}$). -/
theorem deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_neg {X : ℝ} (hX₀ : 0 < X)
    (hX₁ : X < Real.pi / (Real.pi + 2)) {Y : ℝ} (hY : Real.sin (2 * Real.pi * Y) < 0) :
    -Real.pi * Real.exp (-Real.pi / (4 * X)) * X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) ≤
        deriv (jacobiTheta₂Cos X) Y ∧
      deriv (jacobiTheta₂Cos X) Y ≤ -X ^ (-(3 / 2 : ℝ)) * Real.sin (2 * Real.pi * Y) :=
  deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_nonpos hX₀ hX₁ hY.le

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete large-$X$ negativity witness $\frac{\partial}{\partial Y}\vartheta(1; 1 / 4) < 0$. -/
theorem deriv_jacobiTheta₂Cos_one_quarter_neg : deriv (jacobiTheta₂Cos 1) (1 / 4) < 0 := by
  refine deriv_jacobiTheta₂Cos_right_neg_of_sin_pos (by norm_num) ?_
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact zero_lt_one

/-- Overlap-regime positivity witness $\frac{\partial}{\partial Y}\vartheta(1 / 2; 3 / 4) > 0$. -/
theorem deriv_jacobiTheta₂Cos_one_half_three_quarters_pos :
    0 < deriv (jacobiTheta₂Cos (1 / 2)) (3 / 4) := by
  refine deriv_jacobiTheta₂Cos_right_pos_of_sin_neg (by norm_num) ?_
  rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]; norm_num

/-- Concrete small-$X$ witness at $(X, Y) = (1 / 10, 1 / 4)$. -/
theorem deriv_jacobiTheta₂Cos_one_tenth_quarter_bounds :
    -(1 / 10 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ deriv (jacobiTheta₂Cos (1 / 10)) (1 / 4) ∧
      deriv (jacobiTheta₂Cos (1 / 10)) (1 / 4) ≤
        -Real.pi * Real.exp (-Real.pi / (4 * (1 / 10 : ℝ))) * (1 / 10 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hX₁ : (1 / 10 : ℝ) < Real.pi / (Real.pi + 2) := by
    rw [lt_div_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h := deriv_jacobiTheta₂Cos_right_bounds_small_of_sin_pos (by norm_num) hX₁
    (by rw [hsin]; exact zero_lt_one)
  rwa [hsin, mul_one, mul_one] at h

end Real

end
