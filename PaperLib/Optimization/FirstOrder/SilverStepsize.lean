/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Silver Stepsize Schedule and Exact Sublinear Convergence

Coordinate-free convergence theory for the Silver Stepsize Schedule of Altschuler and Parrilo
applied to unconstrained gradient descent on convex `1`-smooth (and rescaled `L`-smooth)
objectives over arbitrary real inner product spaces:

1. **Silver ratio and recursive schedule (`Optimization.silverRatio`, `Optimization.silverStep`)**:
   the silver ratio `ρ := 1 + √2` (`silverRatio ^ 2 = 2 * silverRatio + 1`), recursive dyadic
   stepsize schedule `π_1 = [√2]`, `π_{k + 1} = [π_k, 1 + ρ^{k - 1}, π_k]`, positivity, and
   exact block-sum identities.
2. **Gradient descent and interpolation (`Optimization.gdIter`,
   `Optimization.bregman_sub_half_norm_grad_sq_nonneg`)**: discrete gradient descent iterates and
   the convex `1`-smoothness interpolation inequality.
3. **Silver Stepsize Lyapunov inequality and convergence
   (`Optimization.silverStepsize_lyapunov_nonneg`, `Optimization.silverStepsize_gd_sub_le`,
   `Optimization.silverStepsize_gd_sub_le_of_hasLipschitzGrad`)**: inductive Lyapunov certificate
   and exact `1 / (4 * ρ ^ k - 2)` suboptimality rate.
4. **Nontrivial witnesses and Huber sharpness (`Optimization.huber`,
   `Optimization.silverStepsize_quadratic_witness`,
   `Optimization.silverStepsize_huber_sharpness_witness`,
   `Optimization.exists_not_silverStepsize_gd_sub_le_of_nonconvex`)**: quadratic witness on
   `[Nontrivial E]`, exact Huber sharpness at `k = 1`, and a `1`-smooth nonconvex counterexample.

## Main declarations

- **Silver schedule**: `Optimization.silverRatio`, `Optimization.silverRatio_def`,
  `Optimization.silverRatio_pos`, `Optimization.two_lt_silverRatio`, `Optimization.silverRatio_sq`,
  `Optimization.silverStep`, `Optimization.silverStep_def`, `Optimization.silverStep_zero`,
  `Optimization.silverStep_one`, `Optimization.silverStep_one_zero`,
  `Optimization.silverStep_one_of_ne_zero`, `Optimization.silverStep_succ_lt`,
  `Optimization.silverStep_succ_mid`, `Optimization.silverStep_succ_mirror`,
  `Optimization.silverStep_succ_shift`, `Optimization.silverStep_eq_zero_of_le`,
  `Optimization.silverStep_pos`, `Optimization.silverStep_nonneg`,
  `Optimization.sum_silverStep_range`, `Optimization.sum_silverStep_Ico`.
- **Gradient descent & rate**: `Optimization.gdIter`, `Optimization.gdIter_def`,
  `Optimization.gdIter_zero`, `Optimization.gdIter_succ`, `Optimization.gdIter_congr`,
  `Optimization.gdIter_add`, `Optimization.sum_Ico_smul_grad_gdIter`,
  `Optimization.bregman_sub_half_norm_grad_sq_nonneg`,
  `Optimization.silverStepsize_lyapunov_nonneg`, `Optimization.silverStepsize_gd_sub_le`,
  `Optimization.silverStepsize_gd_sub_le_of_hasLipschitzGrad`.
- **Huber & witnesses**: `Optimization.huber`, `Optimization.huber_def`,
  `Optimization.huber_of_abs_le`, `Optimization.huber_of_lt_abs`, `Optimization.huber_neg`,
  `Optimization.huber_zero`, `Optimization.huber_nonneg`, `Optimization.isMinOn_huber_zero`,
  `Optimization.huberDeriv`, `Optimization.huberDeriv_def`, `Optimization.hasDerivAt_huber`,
  `Optimization.monotone_huberDeriv`, `Optimization.convexOn_huber`,
  `Optimization.hasLipschitzGrad_huber`, `Optimization.silverStepsize_quadratic_witness`,
  `Optimization.silverStepsize_huber_sharpness_witness`,
  `Optimization.exists_not_silverStepsize_gd_sub_le_of_nonconvex`.

## References

* Hadi Abbaszadehpeivasti, Moslem Zamani, *On the convergence rate of the Douglas-Rachford
  splitting algorithm*, arXiv:2509.06676 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Set
open scoped InnerProductSpace
namespace Optimization

/-! ### 1. Silver ratio and silver stepsize schedule -/
section SilverSchedule

/-- The silver ratio `ρ := 1 + √2`, the unique positive root of `ρ ^ 2 = 2 * ρ + 1`. -/
noncomputable def silverRatio : ℝ := 1 + Real.sqrt 2

/-- Defining formula for `Optimization.silverRatio`. -/
theorem silverRatio_def : silverRatio = 1 + Real.sqrt 2 := rfl

/-- Strict positivity of `Optimization.silverRatio`. -/
theorem silverRatio_pos : 0 < silverRatio := by rw [silverRatio_def]; positivity

/-- Strict lower bound `2 < Optimization.silverRatio`. -/
theorem two_lt_silverRatio : 2 < silverRatio := by
  rw [silverRatio_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Quadratic identity `silverRatio ^ 2 = 2 * silverRatio + 1`. -/
theorem silverRatio_sq : silverRatio ^ 2 = 2 * silverRatio + 1 := by
  rw [silverRatio_def]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Recursive Silver Stepsize Schedule `silverStep k i` of horizon `2 ^ k - 1` (`k ≥ 1`), given
inductively by `π_1 = [√2]` and `π_{k + 1} = [π_k, 1 + ρ^{k - 1}, π_k]`, padded by `0` outside
`[0, 2 ^ k - 1)`. -/
noncomputable def silverStep : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, i => if i = 0 then Real.sqrt 2 else 0
  | k + 2, i =>
      let N := 2 ^ (k + 1) - 1
      if i < N then silverStep (k + 1) i
      else if i = N then 1 + silverRatio ^ k
      else if i < 2 * N + 1 then silverStep (k + 1) (i - (N + 1))
      else 0

/-- Pattern-matching defining formula for `Optimization.silverStep`. -/
theorem silverStep_def (k i : ℕ) :
    silverStep k i =
      match k with
      | 0 => 0
      | 1 => if i = 0 then Real.sqrt 2 else 0
      | m + 2 =>
          let N := 2 ^ (m + 1) - 1
          if i < N then silverStep (m + 1) i
          else if i = N then 1 + silverRatio ^ m
          else if i < 2 * N + 1 then silverStep (m + 1) (i - (N + 1))
          else 0 := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

/-- At level `0`, `silverStep 0 i` vanishes identically. -/
@[simp, grind =] theorem silverStep_zero (i : ℕ) : silverStep 0 i = 0 := rfl

/-- Evaluation of `silverStep` at level `1`. -/
theorem silverStep_one (i : ℕ) : silverStep 1 i = if i = 0 then Real.sqrt 2 else 0 := rfl

/-- First entry of the level-`1` silver stepsize schedule: `silverStep 1 0 = √2`. -/
@[simp, grind =] theorem silverStep_one_zero : silverStep 1 0 = Real.sqrt 2 := rfl

/-- Out-of-range entries of `silverStep 1` vanish. -/
@[simp] theorem silverStep_one_of_ne_zero {i : ℕ} (hi : i ≠ 0) : silverStep 1 i = 0 :=
  ite_eq_right_iff.2 fun h ↦ absurd h hi

private lemma two_mul_pow_sub_one_add_one (k : ℕ) :
    2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

/-- First half of the level-`(k + 1)` silver stepsize schedule (`i < 2 ^ k - 1`, `k ≥ 1`) agrees
with the level-`k` schedule. -/
theorem silverStep_succ_lt {k i : ℕ} (hk : 1 ≤ k) (hi : i < 2 ^ k - 1) :
    silverStep (k + 1) i = silverStep k i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [silverStep_def]; exact ite_eq_left_iff.2 fun h ↦ absurd hi h

/-- Middle entry of the level-`(k + 1)` silver stepsize schedule (`k ≥ 1`):
`silverStep (k + 1) (2 ^ k - 1) = 1 + silverRatio ^ (k - 1)`. -/
theorem silverStep_succ_mid {k : ℕ} (hk : 1 ≤ k) :
    silverStep (k + 1) (2 ^ k - 1) = 1 + silverRatio ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [silverStep_def, Nat.add_sub_cancel]; simp only [lt_self_iff_false, ↓reduceIte]

/-- Second (mirrored) half of the level-`(k + 1)` silver stepsize schedule
(`2 ^ k ≤ i < 2 ^ (k + 1) - 1`, `k ≥ 1`). -/
theorem silverStep_succ_mirror {k i : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ k ≤ i)
    (hhi : i < 2 ^ (k + 1) - 1) :
    silverStep (k + 1) i = silverStep k (i - 2 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hnotlt : ¬ (i < 2 ^ (m + 1) - 1) := by omega
  have hne : i ≠ 2 ^ (m + 1) - 1 := by omega
  have hlt2 : i < 2 * (2 ^ (m + 1) - 1) + 1 := by
    rw [two_mul_pow_sub_one_add_one (m + 1)]; exact hhi
  have hsub : i - (2 ^ (m + 1) - 1 + 1) = i - 2 ^ (m + 1) := by omega
  rw [silverStep_def]; dsimp only
  rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnotlt), ite_eq_right_iff.2 (fun h ↦ absurd h hne),
    ite_eq_left_iff.2 (fun h ↦ absurd hlt2 h), hsub]

/-- Shifted mirror identity for `silverStep`: `silverStep (k + 1) (2 ^ k + i) = silverStep k i` for
`k ≥ 1` and `i < 2 ^ k - 1`. -/
theorem silverStep_succ_shift {k i : ℕ} (hk : 1 ≤ k) (hi : i < 2 ^ k - 1) :
    silverStep (k + 1) (2 ^ k + i) = silverStep k i := by
  have hhi : 2 ^ k + i < 2 ^ (k + 1) - 1 := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  rw [silverStep_succ_mirror hk (Nat.le_add_right _ _) hhi, Nat.add_sub_cancel_left]

/-- Entries of `silverStep k` at or beyond `2 ^ k - 1` vanish. -/
theorem silverStep_eq_zero_of_le {k i : ℕ} (hi : 2 ^ k - 1 ≤ i) : silverStep k i = 0 := by
  rcases k with _ | _ | m
  · simp
  · have hne : i ≠ 0 := by omega
    simp [hne]
  · have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have h2 : 2 * (2 ^ (m + 1) - 1) + 1 ≤ i := by
      rw [two_mul_pow_sub_one_add_one (m + 1)]; exact hi
    have hnot1 : ¬ (i < 2 ^ (m + 1) - 1) := by omega
    have hne : i ≠ 2 ^ (m + 1) - 1 := by omega
    have hnot2 : ¬ (i < 2 * (2 ^ (m + 1) - 1) + 1) := by omega
    rw [silverStep_def]; dsimp only
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot1), ite_eq_right_iff.2 (fun h ↦ absurd h hne),
      ite_eq_right_iff.2 (fun h ↦ absurd h hnot2)]

/-- Strict positivity of every active entry `silverStep k i` (`1 ≤ k`, `i < 2 ^ k - 1`). -/
theorem silverStep_pos {k i : ℕ} (hk : 1 ≤ k) (hi : i < 2 ^ k - 1) : 0 < silverStep k i := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    have hi0 : i = 0 := by omega
    subst hi0; rw [silverStep_one_zero]; positivity
  | succ m hm ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rcases lt_trichotomy i (2 ^ m - 1) with hlt | rfl | hgt
    · rw [silverStep_succ_lt hm hlt]; exact ih hlt
    · rw [silverStep_succ_mid hm]; linarith [pow_pos silverRatio_pos (m - 1)]
    · rw [silverStep_succ_mirror hm (by omega) hi]; exact ih (by omega)

/-- Global nonnegativity of `silverStep k i` for all `k, i : ℕ`. -/
theorem silverStep_nonneg (k i : ℕ) : 0 ≤ silverStep k i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases hi : i < 2 ^ k - 1
    · exact (silverStep_pos hk hi).le
    · rw [silverStep_eq_zero_of_le (not_lt.1 hi)]

/-- Closed-form sum of a full `k`-horizon silver stepsize block (`k ≥ 1`):
`∑ i ∈ Finset.range (2 ^ k - 1), silverStep k i = silverRatio ^ k - 1`. -/
theorem sum_silverStep_range {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (2 ^ k - 1), silverStep k i = silverRatio ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp [silverRatio_def]
  | succ m hm ih =>
    set N := 2 ^ m - 1
    have hN_pos : 1 ≤ N := by
      have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by norm_num) hm
      omega
    have hN_add : N + 1 = 2 ^ m := by omega
    have h2N : 2 ^ (m + 1) - 1 = 2 * N + 1 := (two_mul_pow_sub_one_add_one m).symm
    have hle : N ≤ 2 ^ (m + 1) - 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hfirst : ∑ i ∈ Finset.range N, silverStep (m + 1) i = silverRatio ^ m - 1 := by
      rw [← ih]; exact Finset.sum_congr rfl fun i hi ↦ silverStep_succ_lt hm (Finset.mem_range.1 hi)
    have hIco :
        ∑ i ∈ Finset.Ico N (2 ^ (m + 1) - 1), silverStep (m + 1) i =
          silverRatio ^ m + silverRatio ^ (m - 1) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : N < 2 ^ (m + 1) - 1),
        silverStep_succ_mid hm, hN_add]
      have htail :
          ∑ i ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1) - 1), silverStep (m + 1) i =
            ∑ j ∈ Finset.range N, silverStep m j := by
        refine Finset.sum_bij (fun i _ ↦ i - 2 ^ m) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨2 ^ m + j, Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
        · intro i hi; rw [Finset.mem_Ico] at hi; exact silverStep_succ_mirror hm hi.1 hi.2
      rw [htail, ih]; ring
    rw [hfirst, hIco]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm
    rw [hr]; simp only [Nat.add_sub_cancel]
    calc
      (silverRatio ^ (r + 1) - 1) + (silverRatio ^ (r + 1) + silverRatio ^ r)
          = silverRatio ^ r * (2 * silverRatio + 1) - 1 := by ring
      _ = silverRatio ^ r * silverRatio ^ 2 - 1 := by rw [← silverRatio_sq]
      _ = silverRatio ^ (r + 1 + 1) - 1 := by ring

/-- Exact sum of the second-half silver stepsizes (`N = 2 ^ k - 1` through `2 * N`, `k ≥ 1`):
`∑ i ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), silverStep (k + 1) i =
silverRatio ^ k + silverRatio ^ (k - 1)`. -/
theorem sum_silverStep_Ico {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), silverStep (k + 1) i =
      silverRatio ^ k + silverRatio ^ (k - 1) := by
  have hle : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hsplit := Finset.sum_range_add_sum_Ico (silverStep (k + 1)) hle
  have hfirst : ∑ i ∈ Finset.range (2 ^ k - 1), silverStep (k + 1) i = silverRatio ^ k - 1 := by
    rw [← sum_silverStep_range hk]
    exact Finset.sum_congr rfl fun i hi ↦ silverStep_succ_lt hk (Finset.mem_range.1 hi)
  have hfull := sum_silverStep_range (Nat.le_succ_of_le hk)
  rw [hfirst, hfull] at hsplit
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpow_id : silverRatio ^ (m + 1 + 1) = 2 * silverRatio ^ (m + 1) + silverRatio ^ m := by
    calc silverRatio ^ (m + 1 + 1) = silverRatio ^ m * silverRatio ^ 2 := by ring
      _ = silverRatio ^ m * (2 * silverRatio + 1) := by rw [silverRatio_sq]
      _ = 2 * silverRatio ^ (m + 1) + silverRatio ^ m := by ring
  rw [Nat.succ_eq_add_one] at hsplit; linarith

end SilverSchedule

/-! ### 2. Gradient descent iteration and convex `1`-smoothness interpolation -/

section GradientDescent

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Gradient descent iterate sequence `x_{i + 1} = x_i - h_i • g (x_i)` starting at `x₀` with
stepsize schedule `h : ℕ → ℝ` and gradient map `g : E → E`. -/
def gdIter (g : E → E) (h : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | i + 1 => gdIter g h x₀ i - h i • g (gdIter g h x₀ i)

/-- Pattern-matching defining formula for `Optimization.gdIter`. -/
theorem gdIter_def (g : E → E) (h : ℕ → ℝ) (x₀ : E) (i : ℕ) :
    gdIter g h x₀ i =
      match i with
      | 0 => x₀
      | j + 1 => gdIter g h x₀ j - h j • g (gdIter g h x₀ j) := by
  cases i <;> rfl

/-- Initial iterate of `Optimization.gdIter` at `0`. -/
@[simp, grind =]
theorem gdIter_zero (g : E → E) (h : ℕ → ℝ) (x₀ : E) : gdIter g h x₀ 0 = x₀ := rfl

/-- One-step recurrence of `Optimization.gdIter` at `i + 1`. -/
@[simp, grind =]
theorem gdIter_succ (g : E → E) (h : ℕ → ℝ) (x₀ : E) (i : ℕ) :
    gdIter g h x₀ (i + 1) = gdIter g h x₀ i - h i • g (gdIter g h x₀ i) := rfl

/-- Finite-horizon congruence: if `h₁ j = h₂ j` for all `j < n`, then
`gdIter g h₁ x₀ n = gdIter g h₂ x₀ n`. -/
theorem gdIter_congr (g : E → E) {h₁ h₂ : ℕ → ℝ} (x₀ : E) {n : ℕ}
    (hh : ∀ j < n, h₁ j = h₂ j) : gdIter g h₁ x₀ n = gdIter g h₂ x₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [gdIter_succ, gdIter_succ, ih fun j hj ↦ hh j (Nat.lt_succ_of_lt hj),
      hh m (Nat.lt_succ_self m)]

/-- Time-shift identity for `Optimization.gdIter`: advancing `m + n` steps equals advancing `n`
steps under the shifted stepsize schedule `j ↦ h (m + j)` starting from `gdIter g h x₀ m`. -/
theorem gdIter_add (g : E → E) (h : ℕ → ℝ) (x₀ : E) (m n : ℕ) :
    gdIter g h x₀ (m + n) = gdIter g (fun j ↦ h (m + j)) (gdIter g h x₀ m) n := by
  induction n with | zero => rfl | succ r ih => rw [← Nat.add_assoc, gdIter_succ, gdIter_succ, ih]

/-- Telescoping vector sum of weighted gradients along a gradient-descent trajectory: for
`m ≤ n`,
`∑ i ∈ Finset.Ico m n, h i • g (gdIter g h x₀ i) = gdIter g h x₀ m - gdIter g h x₀ n`. -/
theorem sum_Ico_smul_grad_gdIter (g : E → E) (h : ℕ → ℝ) (x₀ : E) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, h i • g (gdIter g h x₀ i) = gdIter g h x₀ m - gdIter g h x₀ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega), gdIter_succ]; abel

end GradientDescent

section LyapunovAndRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex `1`-smoothness Bregman–gradient interpolation inequality: for any convex `1`-smooth
function `F : E → ℝ` with gradient `g` on a real inner product space,
`0 ≤ F y - F x - ⟪g x, y - x⟫_ℝ - (1 / 2) * ‖g y - g x‖ ^ 2`. -/
theorem bregman_sub_half_norm_grad_sq_nonneg {F : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad 1 F g) (x y : E) :
    0 ≤ F y - F x - ⟪g x, y - x⟫_ℝ - (1 / 2 : ℝ) * ‖g y - g x‖ ^ 2 := by
  have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman zero_lt_one hconv
    hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq x y
  linarith

private noncomputable def quadInterp (F : E → ℝ) (g : E → E) (y x : E) : ℝ :=
  F y - F x - ⟪g x, y - x⟫_ℝ - (1 / 2 : ℝ) * ‖g y - g x‖ ^ 2

private lemma quadInterp_at_isMin {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad 1 F g) {xStar : E} (hmin : IsMinOn F Set.univ xStar)
    (x : E) :
    quadInterp F g xStar x = F xStar - F x - ⟪g x, xStar - x⟫_ℝ - (1 / 2 : ℝ) * ‖g x‖ ^ 2 := by
  simp only [quadInterp, hsmooth.grad_eq_zero_of_isMin hmin, zero_sub, norm_neg]

private lemma quadInterp_sub_at_min (F : E → ℝ) {g : E → E} {xStar : E} (hgstar : g xStar = 0)
    (y x : E) :
    quadInterp F g y x =
      quadInterp F g xStar x + (F y - F xStar) - ⟪g x, y - g y - xStar⟫_ℝ -
        (1 / 2 : ℝ) * ‖g y‖ ^ 2 := by
  simp only [quadInterp, hgstar, zero_sub, norm_neg]
  have hnorm : ‖g y - g x‖ ^ 2 = ‖g y‖ ^ 2 - 2 * ⟪g y, g x⟫_ℝ + ‖g x‖ ^ 2 :=
    norm_sub_sq_real (g y) (g x)
  have hdiff :
      ⟪g x, y - g y - xStar⟫_ℝ = ⟪g x, y - x⟫_ℝ - ⟪g x, xStar - x⟫_ℝ - ⟪g y, g x⟫_ℝ := by
    rw [show y - g y - xStar = (y - x) - (xStar - x) - g y by abel,
      inner_sub_right, inner_sub_right, real_inner_comm (g x) (g y)]
  rw [hnorm, hdiff]; ring

private lemma quadInterp_swap (F : E → ℝ) (g : E → E) (y z : E) :
    quadInterp F g y z - quadInterp F g z y = 2 * (F y - F z) - ⟪g z + g y, y - z⟫_ℝ := by
  simp only [quadInterp, norm_sub_rev (g y) (g z)]
  have hin : ⟪g z + g y, y - z⟫_ℝ = ⟪g z, y - z⟫_ℝ - ⟪g y, z - y⟫_ℝ := by
    rw [inner_add_left, show z - y = -(y - z) by abel, inner_neg_right]; ring
  rw [hin]; ring

private lemma sum_quadInterp_Ico (F : E → ℝ) (g : E → E) (h : ℕ → ℝ) (x₀ xStar : E)
    (hgstar : g xStar = 0) (y : E) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, h i * quadInterp F g y (gdIter g h x₀ i) =
      ∑ i ∈ Finset.Ico m n, h i * quadInterp F g xStar (gdIter g h x₀ i)
        + (∑ i ∈ Finset.Ico m n, h i) * (F y - F xStar - (1 / 2 : ℝ) * ‖g y‖ ^ 2)
        - ⟪gdIter g h x₀ m - gdIter g h x₀ n, y - g y - xStar⟫_ℝ := by
  have hterm : ∀ i, h i * quadInterp F g y (gdIter g h x₀ i) =
      h i * quadInterp F g xStar (gdIter g h x₀ i)
        + h i * (F y - F xStar - (1 / 2 : ℝ) * ‖g y‖ ^ 2)
        - ⟪h i • g (gdIter g h x₀ i), y - g y - xStar⟫_ℝ := fun i ↦ by
    rw [quadInterp_sub_at_min F hgstar y (gdIter g h x₀ i), real_inner_smul_left]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← sum_inner, sum_Ico_smul_grad_gdIter g h x₀ hmn]

private lemma norm_sub_smul_sq (a u : E) (c : ℝ) :
    ‖a - c • u‖ ^ 2 = ‖a‖ ^ 2 - 2 * c * ⟪a, u⟫_ℝ + c ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma silverRatio_cube : silverRatio ^ 3 = 5 * silverRatio + 2 := by
  nlinarith [silverRatio_sq]

private lemma silverRatio_pow_four : silverRatio ^ 4 = 12 * silverRatio + 5 := by
  nlinarith [silverRatio_sq]

private noncomputable def silverLyapunov (F : E → ℝ) (g : E → E) (x₀ xStar : E) (k : ℕ) : ℝ :=
  let N := 2 ^ k - 1
  let x := gdIter g (silverStep k) x₀
  (2 * silverRatio ^ k - 1) * (F xStar - F (x N)) + (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2
    - ∑ i ∈ Finset.range N, silverStep k i * quadInterp F g xStar (x i)
    - silverRatio ^ k * quadInterp F g xStar (x N)
    - (1 / 2 : ℝ) * ‖x N - silverRatio ^ k • g (x N) - xStar‖ ^ 2

private lemma silverLyapunov_one {F : E → ℝ} {g : E → E} (x₀ xStar : E) (hgstar : g xStar = 0) :
    silverLyapunov F g x₀ xStar 1 =
      silverRatio * quadInterp F g x₀ (gdIter g (silverStep 1) x₀ 1)
        + quadInterp F g (gdIter g (silverStep 1) x₀ 1) x₀ := by
  set x₁ := gdIter g (silverStep 1) x₀ 1
  have hx₁ : x₁ = x₀ - Real.sqrt 2 • g x₀ := by simp [x₁]
  set a := x₀ - xStar; set u := g x₀; set v := g x₁
  have h1a : xStar - x₁ = Real.sqrt 2 • u - a := by rw [hx₁]; dsimp only [a, u]; abel
  have h1b : x₁ - silverRatio • v - xStar = a - (Real.sqrt 2 • u + silverRatio • v) := by
    rw [hx₁]; dsimp only [a, u]; abel
  have hQ0 : quadInterp F g xStar x₀ = F xStar - F x₀ - ⟪u, -a⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    simp [quadInterp, hgstar, a, u]
  have hQ1 : quadInterp F g xStar x₁ =
      F xStar - F x₁ - ⟪v, Real.sqrt 2 • u - a⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [quadInterp, hgstar, zero_sub, norm_neg, h1a]
  have hQ01 : quadInterp F g x₀ x₁ =
      F x₀ - F x₁ - ⟪v, Real.sqrt 2 • u⟫_ℝ - (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
    simp [quadInterp, hx₁, u, v]
  have hQ10 : quadInterp F g x₁ x₀ =
      F x₁ - F x₀ - ⟪u, -(Real.sqrt 2 • u)⟫_ℝ - (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
    simp [quadInterp, hx₁, u, v]
  have hnorm_end : ‖x₁ - silverRatio • v - xStar‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * ⟪a, Real.sqrt 2 • u + silverRatio • v⟫_ℝ +
        ‖Real.sqrt 2 • u + silverRatio • v‖ ^ 2 := by rw [h1b, norm_sub_sq_real]
  have hnorm_tail : ‖Real.sqrt 2 • u + silverRatio • v‖ ^ 2 =
      Real.sqrt 2 ^ 2 * ‖u‖ ^ 2 + 2 * (Real.sqrt 2 * silverRatio) * ⟪u, v⟫_ℝ +
        silverRatio ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.norm_of_nonneg silverRatio_pos.le, real_inner_smul_left, real_inner_smul_right]; ring
  have hin1 : ⟪v, Real.sqrt 2 • u - a⟫_ℝ = Real.sqrt 2 * ⟪u, v⟫_ℝ - ⟪a, v⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm v a, real_inner_comm v u]
  have hin2 : ⟪a, Real.sqrt 2 • u + silverRatio • v⟫_ℝ =
      Real.sqrt 2 * ⟪a, u⟫_ℝ + silverRatio * ⟪a, v⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hsqrt_sub : Real.sqrt 2 = silverRatio - 1 := by rw [silverRatio_def]; ring
  dsimp only [silverLyapunov]
  rw [show (2 : ℕ) ^ 1 - 1 = 1 by rfl, Finset.sum_range_one, gdIter_zero, silverStep_one_zero,
    pow_one]
  change (2 * silverRatio - 1) * (F xStar - F x₁) + (1 / 2 : ℝ) * ‖a‖ ^ 2 -
        Real.sqrt 2 * quadInterp F g xStar x₀ - silverRatio * quadInterp F g xStar x₁ -
        (1 / 2 : ℝ) * ‖x₁ - silverRatio • v - xStar‖ ^ 2 =
      silverRatio * quadInterp F g x₀ x₁ + quadInterp F g x₁ x₀
  rw [hQ0, hQ1, hQ01, hQ10, norm_sub_rev v u, norm_sub_sq_real u v, hnorm_end, hnorm_tail, hin1,
    hin2]
  simp only [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm u a, real_inner_comm v u]
  rw [hsqrt_sub]; apply sub_eq_zero.1; ring_nf; simp only [silverRatio_sq]; ring

private lemma silverLyapunov_succ_eq {F : E → ℝ} {g : E → E} (x₀ xStar : E) (hgstar : g xStar = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let N := 2 ^ k - 1
    let x := gdIter g (silverStep (k + 1)) x₀
    silverLyapunov F g x₀ xStar (k + 1) =
      silverLyapunov F g x₀ xStar k
        + (2 * silverRatio + 1) * silverLyapunov F g (x (N + 1)) xStar k
        + silverRatio *
            ∑ i ∈ Finset.Ico N (2 * N + 1), silverStep (k + 1) i * quadInterp F g (x N) (x i)
        + silverRatio *
            ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1),
              silverStep (k + 1) i * quadInterp F g (x (2 * N + 1)) (x i)
        + silverRatio * quadInterp F g (x N) (x (2 * N + 1))
        + silverRatio ^ k * quadInterp F g (x (2 * N + 1)) (x N) := by
  intro N x
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hN_add : N + 1 = 2 ^ k := by omega
  have h2N : 2 ^ (k + 1) - 1 = 2 * N + 1 := (two_mul_pow_sub_one_add_one k).symm
  have hN_le : N ≤ 2 * N + 1 := by omega
  have hN_lt : N < 2 * N + 1 := by omega
  have hx_first : ∀ j ≤ N, x j = gdIter g (silverStep k) x₀ j := fun j hj ↦
    gdIter_congr g x₀ fun r hr ↦ silverStep_succ_lt hk (lt_of_lt_of_le hr hj)
  have hx_second : ∀ j ≤ N, x (N + 1 + j) = gdIter g (silverStep k) (x (N + 1)) j := fun j hj ↦ by
    refine (gdIter_add g (silverStep (k + 1)) x₀ (N + 1) j).trans
      (gdIter_congr g (x (N + 1)) fun r hr ↦ ?_)
    rw [hN_add]; exact silverStep_succ_shift hk (lt_of_lt_of_le hr hj)
  have hxN : gdIter g (silverStep k) x₀ N = x N := (hx_first N le_rfl).symm
  have hx2N1 : gdIter g (silverStep k) (x (N + 1)) N = x (2 * N + 1) := by
    simpa [show N + 1 + N = 2 * N + 1 by omega] using (hx_second N le_rfl).symm
  have hsum_first :
      ∑ i ∈ Finset.range N, silverStep k i * quadInterp F g xStar (gdIter g (silverStep k) x₀ i) =
        ∑ i ∈ Finset.range N, silverStep (k + 1) i * quadInterp F g xStar (x i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hiN : i < N := Finset.mem_range.1 hi
      rw [silverStep_succ_lt hk hiN, hx_first i hiN.le]
  have hsum_second :
      ∑ i ∈ Finset.range N,
          silverStep k i * quadInterp F g xStar (gdIter g (silverStep k) (x (N + 1)) i) =
        ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1),
          silverStep (k + 1) i * quadInterp F g xStar (x i) := by
    refine Finset.sum_bij (fun j _ ↦ N + 1 + j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨i - (N + 1), Finset.mem_range.2 (by omega), by omega⟩
    · intro j hj
      have hjN : j < N := Finset.mem_range.1 hj
      rw [← hx_second j hjN.le, hN_add, silverStep_succ_shift hk hjN]
  have hsum_split :
      ∑ i ∈ Finset.range (2 * N + 1), silverStep (k + 1) i * quadInterp F g xStar (x i) =
        ∑ i ∈ Finset.range N, silverStep (k + 1) i * quadInterp F g xStar (x i)
          + (silverStep (k + 1) N * quadInterp F g xStar (x N)
            + ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1),
                silverStep (k + 1) i * quadInterp F g xStar (x i)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hN_le, Finset.sum_eq_sum_Ico_succ_bot hN_lt]
  have hsum_Ico_star :
      ∑ i ∈ Finset.Ico N (2 * N + 1), silverStep (k + 1) i * quadInterp F g xStar (x i) =
        silverStep (k + 1) N * quadInterp F g xStar (x N)
          + ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1),
              silverStep (k + 1) i * quadInterp F g xStar (x i) :=
    Finset.sum_eq_sum_Ico_succ_bot hN_lt _
  have hsum_Ico_q2 :
      ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1),
          silverStep (k + 1) i * quadInterp F g (x (2 * N + 1)) (x i) =
        ∑ i ∈ Finset.Ico N (2 * N + 1),
            silverStep (k + 1) i * quadInterp F g (x (2 * N + 1)) (x i)
          - silverStep (k + 1) N * quadInterp F g (x (2 * N + 1)) (x N) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hN_lt]; ring
  have hstep_N : x (N + 1) = x N - silverStep (k + 1) N • g (x N) := gdIter_succ _ _ _ N
  have hmid : silverStep (k + 1) N = 1 + silverRatio ^ (k - 1) := silverStep_succ_mid hk
  have hIco_step_sum :
      ∑ i ∈ Finset.Ico N (2 * N + 1), silverStep (k + 1) i =
        silverRatio ^ k + silverRatio ^ (k - 1) := by rw [← h2N]; exact sum_silverStep_Ico hk
  have hIco_y : ∀ y : E,
      ∑ i ∈ Finset.Ico N (2 * N + 1), silverStep (k + 1) i * quadInterp F g y (x i) =
        ∑ i ∈ Finset.Ico N (2 * N + 1), silverStep (k + 1) i * quadInterp F g xStar (x i)
          + (silverRatio ^ k + silverRatio ^ (k - 1)) *
              (F y - F xStar - (1 / 2 : ℝ) * ‖g y‖ ^ 2)
          - ⟪x N - x (2 * N + 1), y - g y - xStar⟫_ℝ := fun y ↦ by
    simpa only [x, hIco_step_sum] using
      sum_quadInterp_Ico F g (silverStep (k + 1)) x₀ xStar hgstar y hN_le
  have hswap := quadInterp_swap F g (x N) (x (2 * N + 1))
  set r := silverRatio; set p := silverRatio ^ (k - 1)
  have hrk : silverRatio ^ k = r * p := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, r, p, pow_succ]; ring
  have hrk1 : silverRatio ^ (k + 1) = r * r * p := by rw [pow_succ, hrk]; ring
  set a := x N - xStar; set b := x (2 * N + 1) - xStar; set u := g (x N); set v := g (x (2 * N + 1))
  have hxN_sub : x N - silverRatio ^ k • u - xStar = a - (r * p) • u := by
    rw [hrk]; dsimp only [a]; abel
  have hxN1_sub : x (N + 1) - xStar = a - (1 + p) • u := by
    rw [hstep_N, hmid]; dsimp only [a, u, p]; abel
  have hx2N1_sub_k : x (2 * N + 1) - silverRatio ^ k • v - xStar = b - (r * p) • v := by
    rw [hrk]; dsimp only [b]; abel
  have hx2N1_sub_k1 : x (2 * N + 1) - silverRatio ^ (k + 1) • v - xStar = b - (r * r * p) • v := by
    rw [hrk1]; dsimp only [b]; abel
  have hab_diff : x N - x (2 * N + 1) = a - b := by dsimp only [a, b]; abel
  have hQ_N : quadInterp F g xStar (x N) =
      F xStar - F (x N) + ⟪a, u⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    rw [quadInterp, hgstar, zero_sub, norm_neg, show xStar - x N = -a by dsimp [a]; abel,
      inner_neg_right, real_inner_comm u a]; ring
  have hQ_2N1 : quadInterp F g xStar (x (2 * N + 1)) =
      F xStar - F (x (2 * N + 1)) + ⟪b, v⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [quadInterp, hgstar, zero_sub, norm_neg, show xStar - x (2 * N + 1) = -b by dsimp [b]; abel,
      inner_neg_right, real_inner_comm v b]; ring
  have hin_cancel :
      ⟪a - b, x N - u - xStar⟫_ℝ + ⟪a - b, x (2 * N + 1) - v - xStar⟫_ℝ + ⟪v + u, a - b⟫_ℝ =
        ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
    rw [show x N - u - xStar = a - u by dsimp [a]; abel,
      show x (2 * N + 1) - v - xStar = b - v by dsimp [b]; abel,
      show ⟪v + u, a - b⟫_ℝ = ⟪a - b, v + u⟫_ℝ from real_inner_comm _ _,
      ← inner_add_right, ← inner_add_right, show (a - u) + (b - v) + (v + u) = a + b by abel,
      inner_sub_left, inner_add_right, inner_add_right, real_inner_comm b a,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  dsimp only [silverLyapunov]
  rw [h2N, hxN, hx2N1, hsum_first, hsum_second, hsum_split, hsum_Ico_q2, hIco_y (x N),
    hIco_y (x (2 * N + 1)), hsum_Ico_star]
  have hswap' : quadInterp F g (x N) (x (2 * N + 1)) =
      quadInterp F g (x (2 * N + 1)) (x N) + 2 * (F (x N) - F (x (2 * N + 1))) -
        ⟪v + u, a - b⟫_ℝ := by rw [← hab_diff]; linarith [hswap]
  rw [hswap', hab_diff, hxN_sub, hxN1_sub, hx2N1_sub_k, hx2N1_sub_k1, norm_sub_smul_sq,
    norm_sub_smul_sq, norm_sub_smul_sq, norm_sub_smul_sq, hmid, hQ_N, hQ_2N1, hrk, hrk1]
  rw [show ⟪a - b, x N - u - xStar⟫_ℝ = ‖a‖ ^ 2 - ‖b‖ ^ 2 -
      ⟪a - b, x (2 * N + 1) - v - xStar⟫_ℝ - ⟪v + u, a - b⟫_ℝ by linarith [hin_cancel]]
  set fStar := F xStar; set fN := F (x N); set f2N1 := F (x (2 * N + 1))
  set S0 := ∑ i ∈ Finset.range N, silverStep (k + 1) i * quadInterp F g xStar (x i)
  set S1 := ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1), silverStep (k + 1) i * quadInterp F g xStar (x i)
  set q21 := quadInterp F g (x (2 * N + 1)) (x N)
  set na := ‖a‖ ^ 2; set nb := ‖b‖ ^ 2; set nu := ‖u‖ ^ 2; set nv := ‖v‖ ^ 2
  set au := ⟪a, u⟫_ℝ; set bv := ⟪b, v⟫_ℝ
  set in2 := ⟪a - b, x (2 * N + 1) - v - xStar⟫_ℝ; set in3 := ⟪v + u, a - b⟫_ℝ
  have hr2 : r ^ 2 = 2 * r + 1 := silverRatio_sq
  have hr3 : r ^ 3 = 5 * r + 2 := silverRatio_cube
  have hr4 : r ^ 4 = 12 * r + 5 := silverRatio_pow_four
  apply sub_eq_zero.1; ring_nf; simp only [hr4, hr3, hr2]; ring

private lemma silverLyapunov_nonneg {F : E → ℝ} {g : E → E} {x₀ xStar : E} {k : ℕ}
    (hk : 1 ≤ k) (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad 1 F g)
    (hmin : IsMinOn F Set.univ xStar) :
    0 ≤ silverLyapunov F g x₀ xStar k := by
  have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hQ_nn : ∀ y x : E, 0 ≤ quadInterp F g y x := fun y x ↦
    bregman_sub_half_norm_grad_sq_nonneg hconv hsmooth x y
  induction k, hk using Nat.le_induction generalizing x₀ with
  | base =>
    rw [silverLyapunov_one x₀ xStar hgstar]
    exact add_nonneg (mul_nonneg silverRatio_pos.le (hQ_nn _ _)) (hQ_nn _ _)
  | succ m hm ih =>
    set N := 2 ^ m - 1; set x := gdIter g (silverStep (m + 1)) x₀
    rw [silverLyapunov_succ_eq x₀ xStar hgstar hm]
    have h1 : 0 ≤ silverLyapunov F g x₀ xStar m := ih
    have h2 : 0 ≤ silverLyapunov F g (x (N + 1)) xStar m := ih
    have h3 : 0 ≤ ∑ i ∈ Finset.Ico N (2 * N + 1),
        silverStep (m + 1) i * quadInterp F g (x N) (x i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (silverStep_nonneg _ _) (hQ_nn _ _)
    have h4 : 0 ≤ ∑ i ∈ Finset.Ico (N + 1) (2 * N + 1),
        silverStep (m + 1) i * quadInterp F g (x (2 * N + 1)) (x i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (silverStep_nonneg _ _) (hQ_nn _ _)
    nlinarith [silverRatio_pos, pow_nonneg silverRatio_pos.le m, hQ_nn (x N) (x (2 * N + 1)),
      hQ_nn (x (2 * N + 1)) (x N)]

/-- **Silver Stepsize Lyapunov Inequality**: for any convex `1`-smooth function `F : E → ℝ` with
gradient `g`, global minimizer `xStar`, horizon index `k ≥ 1` (`N = 2 ^ k - 1`), and trajectory
`x = gdIter g (silverStep k) x₀`, the Silver Lyapunov potential at step `N` is nonnegative. -/
theorem silverStepsize_lyapunov_nonneg {F : E → ℝ} {g : E → E} {x₀ xStar : E} {k : ℕ}
    (hk : 1 ≤ k) (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad 1 F g)
    (hmin : IsMinOn F Set.univ xStar) :
    0 ≤ (2 * silverRatio ^ k - 1) *
          (F xStar - F (gdIter g (silverStep k) x₀ (2 ^ k - 1)))
      + (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2
      - ∑ i ∈ Finset.range (2 ^ k - 1), silverStep k i *
          (F xStar - F (gdIter g (silverStep k) x₀ i)
            - ⟪g (gdIter g (silverStep k) x₀ i),
                xStar - gdIter g (silverStep k) x₀ i⟫_ℝ
            - (1 / 2 : ℝ) * ‖g (gdIter g (silverStep k) x₀ i)‖ ^ 2)
      - silverRatio ^ k *
          (F xStar - F (gdIter g (silverStep k) x₀ (2 ^ k - 1))
            - ⟪g (gdIter g (silverStep k) x₀ (2 ^ k - 1)),
                xStar - gdIter g (silverStep k) x₀ (2 ^ k - 1)⟫_ℝ
            - (1 / 2 : ℝ) * ‖g (gdIter g (silverStep k) x₀ (2 ^ k - 1))‖ ^ 2)
      - (1 / 2 : ℝ) *
          ‖gdIter g (silverStep k) x₀ (2 ^ k - 1)
            - silverRatio ^ k • g (gdIter g (silverStep k) x₀ (2 ^ k - 1)) - xStar‖ ^ 2 := by
  have h := silverLyapunov_nonneg (x₀ := x₀) hk hconv hsmooth hmin
  dsimp only [silverLyapunov] at h
  simp_rw [quadInterp_at_isMin hsmooth hmin] at h
  exact h

/-- **Silver Stepsize GD Convergence Theorem (`1`-smooth case)**: for any convex `1`-smooth
function `F : E → ℝ` with gradient `g`, global minimizer `xStar`, and `k ≥ 1` (`N = 2 ^ k - 1`),
gradient descent with schedule `silverStep k` satisfies
`F (gdIter g (silverStep k) x₀ (2 ^ k - 1)) - F xStar ≤
1 / (4 * silverRatio ^ k - 2) * ‖x₀ - xStar‖ ^ 2`. -/
theorem silverStepsize_gd_sub_le {F : E → ℝ} {g : E → E} {x₀ xStar : E} {k : ℕ} (hk : 1 ≤ k)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad 1 F g)
    (hmin : IsMinOn F Set.univ xStar) :
    F (gdIter g (silverStep k) x₀ (2 ^ k - 1)) - F xStar ≤
      1 / (4 * silverRatio ^ k - 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hlyap := silverStepsize_lyapunov_nonneg (x₀ := x₀) hk hconv hsmooth hmin
  have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hq_nn : ∀ x : E, 0 ≤ F xStar - F x - ⟪g x, xStar - x⟫_ℝ - (1 / 2 : ℝ) * ‖g x‖ ^ 2 :=
    fun x ↦ by simpa [hgstar] using bregman_sub_half_norm_grad_sq_nonneg hconv hsmooth x xStar
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (2 ^ k - 1), silverStep k i *
      (F xStar - F (gdIter g (silverStep k) x₀ i)
        - ⟪g (gdIter g (silverStep k) x₀ i), xStar - gdIter g (silverStep k) x₀ i⟫_ℝ
        - (1 / 2 : ℝ) * ‖g (gdIter g (silverStep k) x₀ i)‖ ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (silverStep_nonneg _ _) (hq_nn _)
  have hrk_nn : 0 ≤ silverRatio ^ k * (F xStar - F (gdIter g (silverStep k) x₀ (2 ^ k - 1))
      - ⟪g (gdIter g (silverStep k) x₀ (2 ^ k - 1)),
          xStar - gdIter g (silverStep k) x₀ (2 ^ k - 1)⟫_ℝ
      - (1 / 2 : ℝ) * ‖g (gdIter g (silverStep k) x₀ (2 ^ k - 1))‖ ^ 2) :=
    mul_nonneg (pow_nonneg silverRatio_pos.le k) (hq_nn _)
  have hnorm_nn : 0 ≤ (1 / 2 : ℝ) * ‖gdIter g (silverStep k) x₀ (2 ^ k - 1)
      - silverRatio ^ k • g (gdIter g (silverStep k) x₀ (2 ^ k - 1)) - xStar‖ ^ 2 := by positivity
  have hlin : (2 * silverRatio ^ k - 1) * (F (gdIter g (silverStep k) x₀ (2 ^ k - 1)) - F xStar) ≤
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by linarith
  have hpow_gt : 2 < silverRatio ^ k := by
    have h1 : silverRatio ≤ silverRatio ^ k :=
      le_self_pow₀ (by linarith [two_lt_silverRatio]) (by omega)
    linarith [two_lt_silverRatio]
  rw [one_div_mul_eq_div, le_div_iff₀' (by linarith : 0 < 4 * silverRatio ^ k - 2)]; linarith

/-- **Silver Stepsize GD Convergence Theorem (general `L`-smooth case)**: for `0 < L`, a convex
`L`-smooth function `F : E → ℝ` with gradient `g`, global minimizer `xStar`, and `k ≥ 1`,
gradient descent with rescaled schedule `i ↦ silverStep k i / L` satisfies
`F (gdIter g (fun i ↦ silverStep k i / L) x₀ (2 ^ k - 1)) - F xStar ≤
L / (4 * silverRatio ^ k - 2) * ‖x₀ - xStar‖ ^ 2`. -/
theorem silverStepsize_gd_sub_le_of_hasLipschitzGrad {L : ℝ} {F : E → ℝ} {g : E → E}
    {x₀ xStar : E} {k : ℕ} (hL : 0 < L) (hk : 1 ≤ k) (hconv : ConvexOn ℝ Set.univ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hmin : IsMinOn F Set.univ xStar) :
    F (gdIter g (fun i ↦ silverStep k i / L) x₀ (2 ^ k - 1)) - F xStar ≤
      L / (4 * silverRatio ^ k - 2) * ‖x₀ - xStar‖ ^ 2 := by
  let F' : E → ℝ := fun x ↦ L⁻¹ • F x; let g' : E → E := fun x ↦ L⁻¹ • g x
  have hL_inv_nn : 0 ≤ L⁻¹ := inv_nonneg.2 hL.le
  have hsmooth' : TauCeti.HasLipschitzGrad 1 F' g' := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · refine ((hsmooth.hasFDerivAt x).const_smul L⁻¹).congr_fderiv ?_; ext; simp [g', smul_eq_mul]
    · rw [one_mul]
      calc ‖g' x - g' y‖ = ‖L⁻¹ • (g x - g y)‖ := by dsimp [g']; rw [smul_sub]
        _ = L⁻¹ * ‖g x - g y‖ := by rw [norm_smul, Real.norm_of_nonneg hL_inv_nn]
        _ ≤ L⁻¹ * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hsmooth.lipschitz x y) hL_inv_nn
        _ = ‖x - y‖ := by rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have htraj : ∀ i : ℕ,
      gdIter g' (silverStep k) x₀ i = gdIter g (fun j ↦ silverStep k j / L) x₀ i := fun i ↦ by
    induction i with | zero => rfl | succ r ih =>
      rw [gdIter_succ, gdIter_succ, ih]; simp only [g', smul_smul, div_eq_mul_inv]
  have hrate := silverStepsize_gd_sub_le (x₀ := x₀) hk (hconv.smul hL_inv_nn) hsmooth'
    (fun y hy ↦ mul_le_mul_of_nonneg_left (hmin hy) hL_inv_nn)
  rw [htraj] at hrate
  have hscaled := mul_le_mul_of_nonneg_left hrate hL.le
  have hlhs : L * (F' (gdIter g (fun i ↦ silverStep k i / L) x₀ (2 ^ k - 1)) - F' xStar) =
      F (gdIter g (fun i ↦ silverStep k i / L) x₀ (2 ^ k - 1)) - F xStar := by
    dsimp [F', smul_eq_mul]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, one_mul]
  rwa [hlhs, show L * (1 / (4 * silverRatio ^ k - 2) * ‖x₀ - xStar‖ ^ 2) =
    L / (4 * silverRatio ^ k - 2) * ‖x₀ - xStar‖ ^ 2 by ring] at hscaled

end LyapunovAndRate

/-! ### 3. Huber regularization and nontrivial / sharpness witnesses -/

section HuberAndWitnesses

/-- The `1`-smooth scalar Huber regularization function with threshold `d : ℝ`:
`huber d x = (1 / 2) * x ^ 2` when `|x| ≤ d`, and `d * |x| - (1 / 2) * d ^ 2` otherwise. -/
noncomputable def huber (d x : ℝ) : ℝ :=
  if |x| ≤ d then (1 / 2 : ℝ) * x ^ 2 else d * |x| - (1 / 2 : ℝ) * d ^ 2

/-- Defining formula for `Optimization.huber`. -/
theorem huber_def (d x : ℝ) :
    huber d x = if |x| ≤ d then (1 / 2 : ℝ) * x ^ 2 else d * |x| - (1 / 2 : ℝ) * d ^ 2 := rfl

/-- Quadratic-regime formula for `Optimization.huber` when `|x| ≤ d`. -/
@[simp, grind =] theorem huber_of_abs_le {d x : ℝ} (h : |x| ≤ d) :
    huber d x = (1 / 2 : ℝ) * x ^ 2 := by simp [huber_def, h]

/-- Linear-regime formula for `Optimization.huber` when `d < |x|`. -/
theorem huber_of_lt_abs {d x : ℝ} (h : d < |x|) :
    huber d x = d * |x| - (1 / 2 : ℝ) * d ^ 2 := by simp [huber_def, not_le.2 h]

/-- Evenness of `Optimization.huber`: `huber d (-x) = huber d x`. -/
@[simp] theorem huber_neg (d x : ℝ) : huber d (-x) = huber d x := by simp [huber_def]

/-- Value of `Optimization.huber` at `0` for `0 ≤ d`. -/
theorem huber_zero {d : ℝ} (hd : 0 ≤ d) : huber d 0 = 0 := by
  rw [huber_of_abs_le (by simpa using hd)]; ring

/-- Global nonnegativity of `Optimization.huber d x` for `0 ≤ d`. -/
theorem huber_nonneg {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : 0 ≤ huber d x := by
  by_cases h : |x| ≤ d
  · rw [huber_of_abs_le h]; positivity
  · rw [huber_of_lt_abs (lt_of_not_ge h)]; nlinarith [lt_of_not_ge h]

/-- Global minimality of `0` for `Optimization.huber d` when `0 ≤ d`. -/
theorem isMinOn_huber_zero {d : ℝ} (hd : 0 ≤ d) : IsMinOn (huber d) Set.univ 0 :=
  fun x _ ↦ by rw [huber_zero hd]; exact huber_nonneg hd x

/-- Clamped derivative `max (-d) (min d x)` of `Optimization.huber d` (`d ≥ 0`). -/
noncomputable def huberDeriv (d x : ℝ) : ℝ := max (-d) (min d x)

/-- Defining formula for `Optimization.huberDeriv`. -/
theorem huberDeriv_def (d x : ℝ) : huberDeriv d x = max (-d) (min d x) := rfl

/-- Evaluation of `huberDeriv` in the quadratic regime `|x| ≤ d` (`0 ≤ d`). -/
@[simp, grind =] theorem huberDeriv_of_abs_le {d x : ℝ} (h : |x| ≤ d) : huberDeriv d x = x := by
  have ⟨hlo, hhi⟩ := abs_le.1 h; rw [huberDeriv_def, min_eq_right hhi, max_eq_right hlo]

/-- Evaluation of `huberDeriv` on the positive linear ray `d ≤ x` (`0 ≤ d`). -/
theorem huberDeriv_of_le {d x : ℝ} (hd : 0 ≤ d) (h : d ≤ x) : huberDeriv d x = d := by
  rw [huberDeriv_def, min_eq_left h, max_eq_right (by linarith)]

/-- Evaluation of `huberDeriv` on the negative linear ray `x ≤ -d` (`0 ≤ d`). -/
theorem huberDeriv_of_le_neg {d x : ℝ} (hd : 0 ≤ d) (h : x ≤ -d) : huberDeriv d x = -d := by
  rw [huberDeriv_def, min_eq_right (by linarith), max_eq_left h]

/-- Monotonicity of `Optimization.huberDeriv d` on `ℝ`. -/
theorem monotone_huberDeriv (d : ℝ) : Monotone (huberDeriv d) :=
  fun _ _ h ↦ max_le_max_left (-d) (min_le_min_left d h)

private lemma hasDerivAt_huber_at_pos_threshold {d : ℝ} (hd : 0 < d) :
    HasDerivAt (huber d) d d := by
  have hleft : HasDerivWithinAt (huber d) d (Set.Iic d) d := by
    have hq : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) d (Set.Iic d) d := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * d) d := by simpa using hasDerivAt_pow 2 d
      convert (hsq.const_mul (1 / 2 : ℝ)).hasDerivWithinAt using 1; ring
    refine hq.congr_of_eventuallyEq ?_ (huber_of_abs_le (by rw [abs_of_pos hd]))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -d < d by linarith))] with s hs_le hs_gt
    exact huber_of_abs_le (abs_le.2 ⟨hs_gt.le, hs_le⟩)
  have hright : HasDerivWithinAt (huber d) d (Set.Ici d) d := by
    have h0 : HasDerivAt (fun s : ℝ ↦ d * s - (1 / 2 : ℝ) * d ^ 2) d d := by
      simpa using ((hasDerivAt_id d).const_mul d).sub_const ((1 / 2 : ℝ) * d ^ 2)
    refine h0.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · rcases (Set.mem_Ici.1 hs).eq_or_lt with rfl | hlt
      · rw [huber_of_abs_le (by rw [abs_of_pos hd])]; ring
      · rw [huber_of_lt_abs (by rwa [abs_of_pos (hd.trans hlt)]), abs_of_pos (hd.trans hlt)]
    · rw [huber_of_abs_le (by rw [abs_of_pos hd])]; ring
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := d)]; exact hleft.union hright

private lemma hasDerivAt_huber_pos_ray {d x : ℝ} (hd : 0 < d) (hx : d < x) :
    HasDerivAt (huber d) d x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ d * s - (1 / 2 : ℝ) * d ^ 2) d x := by
    simpa using ((hasDerivAt_id x).const_mul d).sub_const ((1 / 2 : ℝ) * d ^ 2)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
  rw [Set.mem_Ioi] at hs
  rw [huber_of_lt_abs (by rw [abs_of_pos (hd.trans hs)]; exact hs), abs_of_pos (hd.trans hs)]

/-- Everywhere differentiability of `Optimization.huber d` with derivative
`Optimization.huberDeriv d` for every `d ≥ 0`. -/
theorem hasDerivAt_huber {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    HasDerivAt (huber d) (huberDeriv d x) x := by
  rcases hd.eq_or_lt with rfl | hdpos
  · have hzero : huber 0 = fun _ ↦ (0 : ℝ) := by
      ext s; by_cases hs : |s| ≤ 0
      · simp [abs_nonpos_iff.1 hs]
      · simp [huber_of_lt_abs (lt_of_not_ge hs)]
    rw [hzero, show huberDeriv 0 x = 0 by simp [huberDeriv_def]]; exact hasDerivAt_const x 0
  · rcases lt_trichotomy x (-d) with hlt | rfl | hgt
    · rw [huberDeriv_of_le_neg hd hlt.le]
      have hd' := (hasDerivAt_huber_pos_ray hdpos (by linarith : d < -x)).comp x (hasDerivAt_neg x)
      simpa [Function.comp_def, huber_neg] using hd'
    · rw [huberDeriv_of_le_neg hd le_rfl]
      have hd' : HasDerivAt (huber d) d (- -d) := by
        rw [neg_neg]; exact hasDerivAt_huber_at_pos_threshold hdpos
      simpa [Function.comp_def, huber_neg] using hd'.comp (-d) (hasDerivAt_neg (-d))
    · rcases lt_trichotomy x d with hlt' | rfl | hgt'
      · rw [huberDeriv_of_abs_le (abs_le.2 ⟨hgt.le, hlt'.le⟩)]
        have hq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) x x := by
          have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          convert hsq.const_mul (1 / 2 : ℝ) using 1; ring
        refine hq.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt'⟩] with s hs
        exact huber_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
      · rw [huberDeriv_of_le hd le_rfl]; exact hasDerivAt_huber_at_pos_threshold hdpos
      · rw [huberDeriv_of_le hd hgt'.le]; exact hasDerivAt_huber_pos_ray hdpos hgt'

/-- Global convexity of `Optimization.huber d` on `ℝ` for every `d ≥ 0`. -/
theorem convexOn_huber {d : ℝ} (hd : 0 ≤ d) : ConvexOn ℝ Set.univ (huber d) := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ (hasDerivAt_huber hd x).differentiableAt) ?_
  rw [show deriv (huber d) = huberDeriv d from funext fun x ↦ (hasDerivAt_huber hd x).deriv]
  exact monotone_huberDeriv d

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hx, min_eq_right hy]

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  have h := abs_min_sub_min_le (-c) (-x) (-y)
  rwa [min_neg_neg, min_neg_neg, neg_sub_neg, abs_sub_comm, neg_sub_neg, abs_sub_comm y x] at h

/-- Coordinate-free `1`-smoothness of `Optimization.huber d` with gradient
`Optimization.huberDeriv d` for every `d ≥ 0`. -/
theorem hasLipschitzGrad_huber {d : ℝ} (hd : 0 ≤ d) :
    TauCeti.HasLipschitzGrad 1 (huber d) (huberDeriv d) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (hasDerivAt_huber hd x).hasFDerivAt.congr_fderiv ?_; ext; simp
  · rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, huberDeriv_def, huberDeriv_def]
    exact (abs_max_sub_max_le (-d) (min d x) (min d y)).trans (abs_min_sub_min_le d x y)

/-- **Nontrivial quadratic witness**: on any nontrivial real inner product space `E`, the
`1`-smooth convex potential `x ↦ (1 / 2) * ‖x‖ ^ 2` at `k = 1` exhibits an explicit nonzero
initial point `v ≠ 0` with strictly positive residual strictly below the silver stepsize bound. -/
theorem silverStepsize_quadratic_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ v : E, v ≠ 0 ∧
      ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id ∧
      IsMinOn (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) Set.univ 0 ∧
      gdIter id (silverStep 1) v 1 = (1 - Real.sqrt 2) • v ∧
      (1 / 2 : ℝ) * ‖gdIter id (silverStep 1) v 1‖ ^ 2 - (1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2 =
        ((3 - 2 * Real.sqrt 2) / 2) * ‖v - 0‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖gdIter id (silverStep 1) v 1‖ ^ 2 - (1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2 <
        1 / (4 * silverRatio - 2) * ‖v - 0‖ ^ 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hconv : ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    (TauCeti.strongConvexOn_half_mul_norm_sq (1 : ℝ)).convexOn fun _ ↦ by positivity
  have hsmooth : TauCeti.HasLipschitzGrad 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id := by
    have heq : (fun x : E ↦ ‖x‖ ^ 2 / 2) = fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by ext x; ring
    exact heq ▸ TauCeti.hasLipschitzGrad_half_norm_sq
  have hmin : IsMinOn (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) Set.univ 0 := fun y _ ↦ by simp
  have hiter : gdIter id (silverStep 1) v 1 = (1 - Real.sqrt 2) • v := by
    rw [gdIter_succ, gdIter_zero, silverStep_one_zero, id_eq, sub_smul, one_smul]
  have hval :
      (1 / 2 : ℝ) * ‖gdIter id (silverStep 1) v 1‖ ^ 2 - (1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2 =
        ((3 - 2 * Real.sqrt 2) / 2) * ‖v - 0‖ ^ 2 := by
    rw [hiter, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sub_zero, norm_zero]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hcoeff : (3 - 2 * Real.sqrt 2) / 2 < 1 / (4 * silverRatio - 2) := by
    rw [lt_div_iff₀ (by linarith [two_lt_silverRatio]), silverRatio_def]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  refine ⟨v, hv, hconv, hsmooth, hmin, hiter, hval, ?_⟩
  rw [hval]
  exact mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos (norm_pos_iff.2 (by simpa using hv)))

/-- **Exact Huber sharpness witness (`k = 1`)**: for `d = 1 / (1 + 2 * √2)` on `ℝ`, the Huber
function `huber d` is convex and `1`-smooth with global minimizer `0` (`huber d 0 = 0`), and
starting at `x₀ = 1` attains exact equality in the Silver Stepsize bound at `k = 1`:
`huber d (gdIter (huberDeriv d) (silverStep 1) 1 1) - huber d 0 =
1 / (4 * silverRatio - 2) * ‖(1 : ℝ) - 0‖ ^ 2`. -/
theorem silverStepsize_huber_sharpness_witness :
    let d : ℝ := 1 / (1 + 2 * Real.sqrt 2)
    ConvexOn ℝ Set.univ (huber d) ∧
      TauCeti.HasLipschitzGrad 1 (huber d) (huberDeriv d) ∧
      IsMinOn (huber d) Set.univ 0 ∧ huber d 0 = 0 ∧
      huber d (gdIter (huberDeriv d) (silverStep 1) 1 1) - huber d 0 =
        1 / (4 * silverRatio - 2) * ‖(1 : ℝ) - 0‖ ^ 2 := by
  intro d
  have hd_pos : 0 < d := by positivity
  have hd_lt_one : d < 1 := by
    dsimp only [d]; rw [div_lt_one (by positivity)]
    linarith [show (0 : ℝ) < Real.sqrt 2 by positivity]
  have hx1_eq : gdIter (huberDeriv d) (silverStep 1) 1 1 = 1 - Real.sqrt 2 * d := by
    rw [gdIter_succ, gdIter_zero, silverStep_one_zero,
      huberDeriv_of_le hd_pos.le hd_lt_one.le, smul_eq_mul]
  have hx1_gt : d < gdIter (huberDeriv d) (silverStep 1) 1 1 := by
    rw [hx1_eq]
    have hden_pos : 0 < 1 + 2 * Real.sqrt 2 := by positivity
    have hid : 1 - Real.sqrt 2 * (1 / (1 + 2 * Real.sqrt 2)) =
        (1 + Real.sqrt 2) / (1 + 2 * Real.sqrt 2) := by field_simp; ring
    dsimp only [d]; rw [hid, div_lt_div_iff_of_pos_right hden_pos]
    linarith [show (0 : ℝ) < Real.sqrt 2 by positivity]
  refine ⟨convexOn_huber hd_pos.le, hasLipschitzGrad_huber hd_pos.le,
    isMinOn_huber_zero hd_pos.le, huber_zero hd_pos.le, ?_⟩
  rw [huber_of_lt_abs (hx1_gt.trans_le (le_abs_self _)), abs_of_pos (hd_pos.trans hx1_gt),
    hx1_eq, huber_zero hd_pos.le, sub_zero, sub_zero, norm_one, one_pow, mul_one, silverRatio_def]
  have hden1 : 1 + 2 * Real.sqrt 2 ≠ 0 := by positivity
  have hden2 : 4 * (1 + Real.sqrt 2) - 2 ≠ 0 := by
    linarith [show (0 : ℝ) < Real.sqrt 2 by positivity]
  dsimp only [d]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Necessity of convexity**: there exists a `1`-smooth nonconvex function `F : ℝ → ℝ` with a
global minimizer `xStar` such that Silver Stepsize gradient descent at `k = 1` strictly violates
the convex convergence bound. -/
theorem exists_not_silverStepsize_gd_sub_le_of_nonconvex :
    ∃ (F : ℝ → ℝ) (g : ℝ → ℝ) (x₀ xStar : ℝ),
      TauCeti.HasLipschitzGrad 1 F g ∧ IsMinOn F Set.univ xStar ∧ ¬ ConvexOn ℝ Set.univ F ∧
      1 / (4 * silverRatio - 2) * ‖x₀ - xStar‖ ^ 2 <
        F (gdIter g (silverStep 1) x₀ 1) - F xStar := by
  refine ⟨fun x ↦ 1 - Real.cos x, Real.sin, Real.pi, 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)
      refine hd.hasFDerivAt.congr_fderiv ?_; ext; simp
    · rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlip : LipschitzWith 1 Real.sin := by
        refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_sin fun z ↦ ?_
        rw [Real.deriv_sin, ← NNReal.coe_le_coe]; simpa using Real.abs_cos_le_one z
      simpa [dist_eq_norm] using hlip.dist_le_mul x y
  · intro y _; simp [Real.cos_le_one y]
  · intro hconv
    have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 * Real.pi))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * Real.pi) = Real.pi by
      simp [smul_eq_mul]] at hmid
    norm_num [Real.cos_zero, Real.cos_pi, Real.cos_two_pi] at hmid
  · have hiter : gdIter Real.sin (silverStep 1) Real.pi 1 = Real.pi := by
      simp [gdIter_succ, Real.sin_pi]
    rw [hiter, sub_zero, Real.norm_eq_abs, abs_of_nonneg Real.pi_nonneg]
    norm_num [Real.cos_pi, Real.cos_zero]
    rw [inv_mul_lt_iff₀ (by linarith [two_lt_silverRatio])]
    have hpi_sq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_nonneg (by norm_num)
    linarith [two_lt_silverRatio]

end HuberAndWitnesses

end Optimization
