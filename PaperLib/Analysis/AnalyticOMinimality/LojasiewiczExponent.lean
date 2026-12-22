/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Real-Analytic Łojasiewicz Exponents and Kurdyka–Łojasiewicz Slope Bounds

This module develops quantitative one-dimensional Łojasiewicz estimates for real-analytic
functions, exact order-of-vanishing Taylor power sandwiches, compact zero-distance bounds, the
unconditional local metric Kurdyka–Łojasiewicz property at every analytic point on `ℝ`, and
Cauchy's flat smooth counterexample separating `C^∞` functions from real-analytic germs.

## Main declarations

* `Real.lojasiewiczGradientExponent`: the one-dimensional Łojasiewicz gradient exponent
  `0` for `m ≤ 1` and `1 - (m : ℝ)⁻¹` for `m ≥ 2`.
* `Real.HasLojasiewiczZeroBoundOn`: Łojasiewicz zero-distance bound
  `c * Metric.infDist x {z ∈ K | f z = 0} ^ N ≤ |f x|` on a subset `K ⊆ ℝ`.
* `Real.HasLocalLojasiewiczGradientAt`: local Łojasiewicz gradient inequality
  `|f x - f x₀| ^ θ ≤ c * |deriv f x|` near `x₀` with exponent `θ ∈ Set.Ico 0 1`.
* `AnalyticAt.exists_pow_sandwich_and_deriv_of_analyticOrderAt_eq`: simultaneous two-sided local
  Taylor power sandwiches for `|f x - f x₀|` and `|deriv f x|` of orders `m` and `m - 1`.
* `AnalyticAt.hasLocalLojasiewiczGradientAt_of_analyticOrderAt_eq`,
  `AnalyticAt.not_hasLocalLojasiewiczGradientAt_of_lt`,
  `AnalyticAt.hasLocalLojasiewiczGradientAt_iff_of_analyticOrderAt_eq`: sharp local Łojasiewicz
  gradient inequality and exact exponent optimality `θ ≥ Real.lojasiewiczGradientExponent m`.
* `AnalyticOnNhd.exists_hasLojasiewiczZeroBoundOn_of_isCompact`,
  `AnalyticOnNhd.exists_pos_le_abs_of_isCompact_of_eq_empty`: compact Łojasiewicz zero-distance
  inequality and positive uniform lower bound on zero-free compact subsets.
* `AnalyticAt.exists_hasLocalLojasiewiczGradientAt`, `AnalyticAt.hasLocalMetricKLAt_coe`:
  unconditional local Łojasiewicz gradient inequality with `θ ∈ Set.Ico (1 / 2) 1` and local
  metric Kurdyka–Łojasiewicz property `TauCeti.HasLocalMetricKLAt` at every real-analytic point.
* `Real.cauchyFlatExp`, `Real.not_hasLojasiewiczZeroBoundOn_cauchyFlatExp_Icc`,
  `Real.not_hasLocalLojasiewiczGradientAt_cauchyFlatExp_zero`: Cauchy's flat smooth function
  `x ↦ exp (-(x ^ 2)⁻¹)` (`0` at `0`) and its failure of every finite zero-distance bound on
  `[-1, 1]` and every local Łojasiewicz gradient inequality at `0` for `θ ∈ [0, 1)`.

## References

* Hemanta Ban, Seddik M. Djouadi, Kevin Tomsovic, *Distributed Attraction-Repulsion Potential
  for Multi-Agent Formation Control*, arXiv:2605.01161 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Łojasiewicz gradient exponent and zero-distance / gradient predicates -/

namespace Real

section Definitions

/-- The *one-dimensional Łojasiewicz gradient exponent* associated to multiplicity `m : ℕ`:
`0` for `m ≤ 1` and `1 - (m : ℝ)⁻¹` for `m ≥ 2`. -/
def lojasiewiczGradientExponent (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else 1 - (m : ℝ)⁻¹

/-- Defining formula of `Real.lojasiewiczGradientExponent`. -/
theorem lojasiewiczGradientExponent_def (m : ℕ) :
    lojasiewiczGradientExponent m = if m ≤ 1 then 0 else 1 - (m : ℝ)⁻¹ := rfl

/-- For `m ≤ 1`, `Real.lojasiewiczGradientExponent m = 0`. -/
@[grind =] theorem lojasiewiczGradientExponent_of_le_one {m : ℕ} (hm : m ≤ 1) :
    lojasiewiczGradientExponent m = 0 := by
  rw [lojasiewiczGradientExponent_def, ite_eq_left_iff]
  exact fun h ↦ absurd hm h

/-- For `2 ≤ m`, `Real.lojasiewiczGradientExponent m = 1 - (m : ℝ)⁻¹`. -/
@[grind =] theorem lojasiewiczGradientExponent_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    lojasiewiczGradientExponent m = 1 - (m : ℝ)⁻¹ := by
  rw [lojasiewiczGradientExponent_def, ite_eq_right_iff]
  intro hle
  lia

@[simp, grind =] theorem lojasiewiczGradientExponent_zero :
    lojasiewiczGradientExponent 0 = 0 :=
  lojasiewiczGradientExponent_of_le_one (Nat.zero_le 1)

@[simp, grind =] theorem lojasiewiczGradientExponent_one :
    lojasiewiczGradientExponent 1 = 0 :=
  lojasiewiczGradientExponent_of_le_one le_rfl

/-- For positive multiplicity `1 ≤ m`, `lojasiewiczGradientExponent m = 1 - (m : ℝ)⁻¹`. -/
theorem lojasiewiczGradientExponent_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    lojasiewiczGradientExponent m = 1 - (m : ℝ)⁻¹ := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · exact lojasiewiczGradientExponent_of_two_le hgt

@[simp, grind =] theorem lojasiewiczGradientExponent_two :
    lojasiewiczGradientExponent 2 = 1 / 2 := by
  rw [lojasiewiczGradientExponent_of_two_le le_rfl]
  norm_num

/-- For every `m : ℕ`, `Real.lojasiewiczGradientExponent m ∈ Set.Ico 0 1`. -/
theorem lojasiewiczGradientExponent_mem_Ico (m : ℕ) :
    lojasiewiczGradientExponent m ∈ Ico 0 1 := by
  by_cases hm : m ≤ 1
  · rw [lojasiewiczGradientExponent_of_le_one hm]
    exact ⟨le_rfl, zero_lt_one⟩
  · have hm2 : 2 ≤ m := by lia
    rw [lojasiewiczGradientExponent_of_two_le hm2]
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm_ge_two : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hinv_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
    have hinv_le : (m : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos hm_ge_two
    exact ⟨by linarith, by linarith⟩

/-- Basic nonnegativity of `Real.lojasiewiczGradientExponent`. -/
theorem lojasiewiczGradientExponent_nonneg (m : ℕ) :
    0 ≤ lojasiewiczGradientExponent m :=
  (lojasiewiczGradientExponent_mem_Ico m).1

/-- Strict upper bound `Real.lojasiewiczGradientExponent m < 1`. -/
theorem lojasiewiczGradientExponent_lt_one (m : ℕ) :
    lojasiewiczGradientExponent m < 1 :=
  (lojasiewiczGradientExponent_mem_Ico m).2

/-- For `1 ≤ m`, `(m : ℝ) * Real.lojasiewiczGradientExponent m = ((m - 1 : ℕ) : ℝ)`. -/
theorem mul_lojasiewiczGradientExponent_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * lojasiewiczGradientExponent m = ((m - 1 : ℕ) : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  rw [lojasiewiczGradientExponent_of_one_le hm, mul_sub, mul_one, mul_inv_cancel₀ hm_ne,
    Nat.cast_sub hm, Nat.cast_one]

/-- `Real.lojasiewiczGradientExponent` is strictly increasing on `{m : ℕ | 1 ≤ m}`. -/
theorem strictMonoOn_lojasiewiczGradientExponent :
    StrictMonoOn lojasiewiczGradientExponent (Ici 1) := by
  intro m hm n hn hmn
  rw [lojasiewiczGradientExponent_of_one_le hm, lojasiewiczGradientExponent_of_one_le hn]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlt_cast : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have hinv_lt : (n : ℝ)⁻¹ < (m : ℝ)⁻¹ := inv_strictAnti₀ hm_pos hlt_cast
  linarith

/-- A function `f : ℝ → ℝ` satisfies a *Łojasiewicz zero-distance bound on `K`* with constant
`c > 0` and exponent `N : ℕ` if `{z ∈ K | f z = 0}` is nonempty and every `x ∈ K` satisfies
`c * Metric.infDist x {z ∈ K | f z = 0} ^ N ≤ |f x|`. -/
def HasLojasiewiczZeroBoundOn (f : ℝ → ℝ) (K : Set ℝ) (c : ℝ) (N : ℕ) : Prop :=
  0 < c ∧ {z ∈ K | f z = 0}.Nonempty ∧
    ∀ x ∈ K, c * Metric.infDist x {z ∈ K | f z = 0} ^ N ≤ |f x|

/-- Defining formula of `Real.HasLojasiewiczZeroBoundOn`. -/
theorem hasLojasiewiczZeroBoundOn_def (f : ℝ → ℝ) (K : Set ℝ) (c : ℝ) (N : ℕ) :
    HasLojasiewiczZeroBoundOn f K c N =
      (0 < c ∧ {z ∈ K | f z = 0}.Nonempty ∧
        ∀ x ∈ K, c * Metric.infDist x {z ∈ K | f z = 0} ^ N ≤ |f x|) := rfl

@[simp, grind =] theorem hasLojasiewiczZeroBoundOn_iff {f : ℝ → ℝ} {K : Set ℝ} {c : ℝ}
    {N : ℕ} :
    HasLojasiewiczZeroBoundOn f K c N ↔
      0 < c ∧ {z ∈ K | f z = 0}.Nonempty ∧
        ∀ x ∈ K, c * Metric.infDist x {z ∈ K | f z = 0} ^ N ≤ |f x| := Iff.rfl

/-- Positive constant projection of `Real.HasLojasiewiczZeroBoundOn`. -/
theorem HasLojasiewiczZeroBoundOn.c_pos {f : ℝ → ℝ} {K : Set ℝ} {c : ℝ} {N : ℕ}
    (h : HasLojasiewiczZeroBoundOn f K c N) : 0 < c := h.1

/-- Nonempty zero-locus projection of `Real.HasLojasiewiczZeroBoundOn`. -/
theorem HasLojasiewiczZeroBoundOn.zero_nonempty {f : ℝ → ℝ} {K : Set ℝ} {c : ℝ} {N : ℕ}
    (h : HasLojasiewiczZeroBoundOn f K c N) : {z ∈ K | f z = 0}.Nonempty := h.2.1

/-- Pointwise inequality projection of `Real.HasLojasiewiczZeroBoundOn`. -/
theorem HasLojasiewiczZeroBoundOn.bound {f : ℝ → ℝ} {K : Set ℝ} {c : ℝ} {N : ℕ}
    (h : HasLojasiewiczZeroBoundOn f K c N) {x : ℝ} (hx : x ∈ K) :
    c * Metric.infDist x {z ∈ K | f z = 0} ^ N ≤ |f x| := h.2.2 x hx

/-- A function `f : ℝ → ℝ` satisfies a *local Łojasiewicz gradient inequality at `x₀`* with
exponent `θ ∈ Set.Ico 0 1` if there exist `c > 0` and `δ > 0` such that
`|f x - f x₀| ^ θ ≤ c * |deriv f x|` for every `x ∈ Set.Ioo (x₀ - δ) (x₀ + δ)`. -/
def HasLocalLojasiewiczGradientAt (f : ℝ → ℝ) (x₀ θ : ℝ) : Prop :=
  θ ∈ Ico 0 1 ∧ ∃ c > 0, ∃ δ > 0,
    ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), |f x - f x₀| ^ θ ≤ c * |deriv f x|

/-- Defining formula of `Real.HasLocalLojasiewiczGradientAt`. -/
theorem hasLocalLojasiewiczGradientAt_def (f : ℝ → ℝ) (x₀ θ : ℝ) :
    HasLocalLojasiewiczGradientAt f x₀ θ =
      (θ ∈ Ico 0 1 ∧ ∃ c > 0, ∃ δ > 0,
        ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), |f x - f x₀| ^ θ ≤ c * |deriv f x|) := rfl

@[simp, grind =] theorem hasLocalLojasiewiczGradientAt_iff {f : ℝ → ℝ} {x₀ θ : ℝ} :
    HasLocalLojasiewiczGradientAt f x₀ θ ↔
      θ ∈ Ico 0 1 ∧ ∃ c > 0, ∃ δ > 0,
        ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), |f x - f x₀| ^ θ ≤ c * |deriv f x| := Iff.rfl

/-- Exponent range projection `θ ∈ Set.Ico 0 1` from `Real.HasLocalLojasiewiczGradientAt`. -/
theorem HasLocalLojasiewiczGradientAt.exp_mem_Ico {f : ℝ → ℝ} {x₀ θ : ℝ}
    (h : HasLocalLojasiewiczGradientAt f x₀ θ) : θ ∈ Ico 0 1 := h.1

/-- **Monotonicity in the Łojasiewicz exponent.** If `f` is continuous at `x₀` and satisfies a
local Łojasiewicz gradient inequality at `x₀` with exponent `θ₁`, then `f` satisfies a local
Łojasiewicz gradient inequality at `x₀` with every larger exponent `θ₂ ∈ [θ₁, 1)`. -/
theorem HasLocalLojasiewiczGradientAt.mono_exp {f : ℝ → ℝ} {x₀ θ₁ θ₂ : ℝ}
    (h : HasLocalLojasiewiczGradientAt f x₀ θ₁) (hcont : ContinuousAt f x₀)
    (hle : θ₁ ≤ θ₂) (hlt : θ₂ < 1) :
    HasLocalLojasiewiczGradientAt f x₀ θ₂ := by
  obtain ⟨hθ₁, c, hc, δ₁, hδ₁, hbd⟩ := h
  have hθ₂ : θ₂ ∈ Ico 0 1 := ⟨hθ₁.1.trans hle, hlt⟩
  have hev : ∀ᶠ x in 𝓝 x₀, |f x - f x₀| < 1 := by
    have hlim : Tendsto (fun x ↦ |f x - f x₀|) (𝓝 x₀) (𝓝 |f x₀ - f x₀|) :=
      (hcont.sub (continuousAt_const (y := f x₀))).abs.tendsto
    rw [sub_self, abs_zero] at hlim
    exact hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨hθ₂, c, hc, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hmin₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hmin₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  have hx₁ : x ∈ Ioo (x₀ - δ₁) (x₀ + δ₁) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx₂ : x ∈ Metric.ball x₀ δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have habs_lt : |f x - f x₀| < 1 := hsub hx₂
  rcases eq_or_lt_of_le (abs_nonneg (f x - f x₀)) with hzero | hpos
  · rcases eq_or_lt_of_le hθ₂.1 with rfl | hθ₂_pos
    · have hθ₁_zero : θ₁ = 0 := le_antisymm (hle.trans le_rfl) hθ₁.1
      subst hθ₁_zero
      exact hbd x hx₁
    · rw [← hzero, Real.zero_rpow hθ₂_pos.ne']
      exact mul_nonneg hc.le (abs_nonneg _)
  · calc |f x - f x₀| ^ θ₂
        ≤ |f x - f x₀| ^ θ₁ := Real.rpow_le_rpow_of_exponent_ge hpos habs_lt.le hle
      _ ≤ c * |deriv f x| := hbd x hx₁

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

/-- **Positive Łojasiewicz zero-distance witness on `ℝ`.** The identity map `id : ℝ → ℝ`
satisfies `Real.HasLojasiewiczZeroBoundOn id (Set.Icc (-1) 1) 1 1`. -/
theorem hasLojasiewiczZeroBoundOn_id_Icc :
    HasLojasiewiczZeroBoundOn id (Icc (-1 : ℝ) 1) 1 1 := by
  have hZ : {z ∈ Icc (-1 : ℝ) 1 | id z = 0} = {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_Icc, id_eq, mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ by subst h; norm_num⟩
  refine ⟨zero_lt_one, ?_, fun x _ ↦ ?_⟩
  · rw [hZ]; exact singleton_nonempty 0
  · rw [hZ, Metric.infDist_singleton, Real.dist_eq, sub_zero, pow_one, one_mul, id_eq]

/-- **Negative Łojasiewicz zero-distance witness on `ℝ`.** The quadratic map `x ↦ x ^ 2` fails
the linear (`N = 1`) zero-distance bound on `Set.Icc (-1) 1` for every `c > 0`. -/
theorem not_hasLojasiewiczZeroBoundOn_sq_Icc_one {c : ℝ} (hc : 0 < c) :
    ¬ HasLojasiewiczZeroBoundOn (fun x : ℝ ↦ x ^ 2) (Icc (-1 : ℝ) 1) c 1 := by
  intro h
  have hZ : {z ∈ Icc (-1 : ℝ) 1 | z ^ 2 = 0} = {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_Icc, sq_eq_zero_iff, mem_singleton_iff]
    exact ⟨fun hz ↦ hz.2, fun hz ↦ by subst hz; norm_num⟩
  set x : ℝ := min (1 / 2) (c / 2)
  have hx_pos : 0 < x := lt_min (by norm_num) (half_pos hc)
  have hx_le_one : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hx_mem : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hx_le_one⟩
  have hbd := h.bound hx_mem
  rw [hZ, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hx_pos, pow_one,
    abs_of_pos (sq_pos_of_pos hx_pos)] at hbd
  have hx_lt_c : x < c := (min_le_right _ _).trans_lt (half_lt_self hc)
  nlinarith

/-- **Positive local Łojasiewicz gradient witness on `ℝ`.** The quadratic map `x ↦ x ^ 2`
satisfies `Real.HasLocalLojasiewiczGradientAt (fun x ↦ x ^ 2) 0 (1 / 2)`. -/
theorem hasLocalLojasiewiczGradientAt_sq_zero :
    HasLocalLojasiewiczGradientAt (fun x : ℝ ↦ x ^ 2) 0 (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, 1 / 2, by norm_num, 1, zero_lt_one, fun x _ ↦ ?_⟩
  have hd : deriv (fun y : ℝ ↦ y ^ 2) x = 2 * x := by
    rw [(hasDerivAt_pow 2 x).deriv]; ring
  dsimp only
  rw [hd, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg x), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith [abs_nonneg x]

/-- **Negative local Łojasiewicz gradient witness on `ℝ`.** A nonconstant quadratic map
`x ↦ x ^ 2` fails `Real.HasLocalLojasiewiczGradientAt` at `0` with exponent `θ = 0` because
`deriv (· ^ 2) 0 = 0` while `0 ^ 0 = 1`. -/
theorem not_hasLocalLojasiewiczGradientAt_sq_zero_zero :
    ¬ HasLocalLojasiewiczGradientAt (fun x : ℝ ↦ x ^ 2) 0 0 := by
  rintro ⟨_, c, _, δ, hδ, hbd⟩
  have h0_mem : (0 : ℝ) ∈ Ioo ((0 : ℝ) - δ) (0 + δ) := ⟨by linarith, by linarith⟩
  have hineq := hbd 0 h0_mem
  have hd0 : deriv (fun y : ℝ ↦ y ^ 2) 0 = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℝ)).deriv]; ring
  rw [sub_self, abs_zero, Real.rpow_zero, hd0, abs_zero, mul_zero] at hineq
  linarith

end Definitions

end Real

/-! ### Order-of-vanishing Taylor power sandwich and optimal Łojasiewicz exponent -/

section AnalyticSandwich

private lemma analyticAt_pow_sandwich_of_order_eq {g : ℝ → ℝ} {x₀ : ℝ} {k : ℕ}
    (hg : AnalyticAt ℝ g x₀) (hk : analyticOrderAt g x₀ = (k : ℕ∞)) :
    ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < δ ∧
      ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ),
        c₁ * |x - x₀| ^ k ≤ |g x| ∧ |g x| ≤ c₂ * |x - x₀| ^ k := by
  have hθ := hg.isTheta_pow_sub (by rw [hk]; exact ENat.natCast_ne_top k)
  rw [analyticOrderNatAt, hk, ENat.toNat_natCast] at hθ
  obtain ⟨C₂, hC₂_pos, h2⟩ := hθ.1.exists_pos
  obtain ⟨C₁, hC₁_pos, h1⟩ := hθ.2.exists_pos
  have hbound : ∀ᶠ x in 𝓝 x₀, (1 / C₁) * |x - x₀| ^ k ≤ |g x| ∧ |g x| ≤ C₂ * |x - x₀| ^ k := by
    filter_upwards [h1.bound, h2.bound] with x hx1 hx2
    simp only [Real.norm_eq_abs, norm_pow] at hx1 hx2
    exact ⟨by rw [one_div, inv_mul_le_iff₀ hC₁_pos]; exact hx1, hx2⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hbound
  refine ⟨min (1 / C₁) C₂, C₂, δ, lt_min (one_div_pos.mpr hC₁_pos) hC₂_pos, min_le_right _ _, hδ,
    fun x hx ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hlo, hhi⟩ := hsub hx_ball
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (abs_nonneg _) k)) hlo,
    hhi⟩

/-- **Two-sided local Taylor power sandwich.** Let `f : ℝ → ℝ` be real-analytic at `x₀` such
that `x ↦ f x - f x₀` has finite positive analytic order `m ≥ 1` at `x₀`. Then there exist
constants `0 < c₁ ≤ c₂`, `0 < d₁ ≤ d₂`, and `δ > 0` so that on `(x₀ - δ, x₀ + δ)`
`c₁ * |x - x₀| ^ m ≤ |f x - f x₀| ≤ c₂ * |x - x₀| ^ m` and
`d₁ * |x - x₀| ^ (m - 1) ≤ |deriv f x| ≤ d₂ * |x - x₀| ^ (m - 1)` hold. -/
theorem AnalyticAt.exists_pow_sandwich_and_deriv_of_analyticOrderAt_eq
    {f : ℝ → ℝ} {x₀ : ℝ} {m : ℕ} (hf : AnalyticAt ℝ f x₀)
    (hm : analyticOrderAt (fun x ↦ f x - f x₀) x₀ = (m : ℕ∞)) (hm_pos : 1 ≤ m) :
    ∃ c₁ c₂ d₁ d₂ δ : ℝ,
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < d₁ ∧ d₁ ≤ d₂ ∧ 0 < δ ∧
      ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ),
        c₁ * |x - x₀| ^ m ≤ |f x - f x₀| ∧
        |f x - f x₀| ≤ c₂ * |x - x₀| ^ m ∧
        d₁ * |x - x₀| ^ (m - 1) ≤ |deriv f x| ∧
        |deriv f x| ≤ d₂ * |x - x₀| ^ (m - 1) := by
  have hg : AnalyticAt ℝ (fun x ↦ f x - f x₀) x₀ := hf.sub analyticAt_const
  obtain ⟨c₁, c₂, δ₁, hc₁, hc₁₂, hδ₁, h_f⟩ :=
    analyticAt_pow_sandwich_of_order_eq hg hm
  have horder_deriv : analyticOrderAt (deriv f) x₀ = ((m - 1 : ℕ) : ℕ∞) := by
    have hadd := hf.analyticOrderAt_deriv_add_one
    have hm_split : (m : ℕ∞) = ((m - 1 : ℕ) : ℕ∞) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hm_pos]
    rw [hm, hm_split] at hadd
    exact WithTop.add_right_cancel ENat.one_ne_top hadd
  obtain ⟨d₁, d₂, δ₂, hd₁, hd₁₂, hδ₂, h_df⟩ :=
    analyticAt_pow_sandwich_of_order_eq hf.deriv horder_deriv
  refine ⟨c₁, c₂, d₁, d₂, min δ₁ δ₂,
    hc₁, hc₁₂, hd₁, hd₁₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hmin₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hmin₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  have hx₁ : x ∈ Ioo (x₀ - δ₁) (x₀ + δ₁) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx₂ : x ∈ Ioo (x₀ - δ₂) (x₀ + δ₂) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨(h_f x hx₁).1, (h_f x hx₁).2, (h_df x hx₂).1, (h_df x hx₂).2⟩

/-- **Sharp local Łojasiewicz gradient inequality from analytic order.** If `f : ℝ → ℝ` is
real-analytic at `x₀` and `x ↦ f x - f x₀` has finite analytic order `m ≥ 1` at `x₀`,
then `f` satisfies
`Real.HasLocalLojasiewiczGradientAt f x₀ (Real.lojasiewiczGradientExponent m)`. -/
theorem AnalyticAt.hasLocalLojasiewiczGradientAt_of_analyticOrderAt_eq
    {f : ℝ → ℝ} {x₀ : ℝ} {m : ℕ} (hf : AnalyticAt ℝ f x₀)
    (hm : analyticOrderAt (fun x ↦ f x - f x₀) x₀ = (m : ℕ∞)) (hm_pos : 1 ≤ m) :
    Real.HasLocalLojasiewiczGradientAt f x₀ (Real.lojasiewiczGradientExponent m) := by
  obtain ⟨c₁, c₂, d₁, d₂, δ, hc₁, hc₁₂, hd₁, _, hδ, hsand⟩ :=
    hf.exists_pow_sandwich_and_deriv_of_analyticOrderAt_eq hm hm_pos
  set θ := Real.lojasiewiczGradientExponent m
  have hθ_Ico : θ ∈ Ico 0 1 := Real.lojasiewiczGradientExponent_mem_Ico m
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  set c : ℝ := c₂ ^ θ / d₁
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos hc₂_pos θ) hd₁
  refine ⟨hθ_Ico, c, hc_pos, δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨_, hf_hi, hdf_lo, _⟩ := hsand x hx
  have hmθ : (m : ℝ) * θ = ((m - 1 : ℕ) : ℝ) :=
    Real.mul_lojasiewiczGradientExponent_of_one_le hm_pos
  calc |f x - f x₀| ^ θ
      ≤ (c₂ * |x - x₀| ^ m) ^ θ :=
        Real.rpow_le_rpow (abs_nonneg _) hf_hi hθ_Ico.1
    _ = c₂ ^ θ * (|x - x₀| ^ m) ^ θ :=
        Real.mul_rpow hc₂_pos.le (pow_nonneg (abs_nonneg _) m)
    _ = c₂ ^ θ * |x - x₀| ^ ((m : ℝ) * θ) := by
        rw [← Real.rpow_natCast |x - x₀| m, ← Real.rpow_mul (abs_nonneg _)]
    _ = c₂ ^ θ * |x - x₀| ^ (m - 1) := by
        rw [hmθ, Real.rpow_natCast]
    _ = c * (d₁ * |x - x₀| ^ (m - 1)) := by dsimp [c]; field_simp [hd₁.ne']
    _ ≤ c * |deriv f x| :=
        mul_le_mul_of_nonneg_left hdf_lo hc_pos.le

/-- **Optimality of the Łojasiewicz gradient exponent.** If `f : ℝ → ℝ` is real-analytic at
`x₀` with finite analytic order `m ≥ 1` of `x ↦ f x - f x₀` at `x₀`, then no smaller
exponent `θ < Real.lojasiewiczGradientExponent m` can satisfy
`Real.HasLocalLojasiewiczGradientAt f x₀ θ`. -/
theorem AnalyticAt.not_hasLocalLojasiewiczGradientAt_of_lt
    {f : ℝ → ℝ} {x₀ θ : ℝ} {m : ℕ} (hf : AnalyticAt ℝ f x₀)
    (hm : analyticOrderAt (fun x ↦ f x - f x₀) x₀ = (m : ℕ∞)) (hm_pos : 1 ≤ m)
    (hθ : θ < Real.lojasiewiczGradientExponent m) :
    ¬ Real.HasLocalLojasiewiczGradientAt f x₀ θ := by
  rintro ⟨hθ_Ico, c, hc, δ', hδ', hbd⟩
  obtain ⟨c₁, c₂, d₁, d₂, δ, hc₁, _, hd₁, hd₁₂, hδ, hsand⟩ :=
    hf.exists_pow_sandwich_and_deriv_of_analyticOrderAt_eq hm hm_pos
  have hmθ_lt : (m : ℝ) * θ < ((m - 1 : ℕ) : ℝ) := by
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by lia)
    calc (m : ℝ) * θ
        < (m : ℝ) * Real.lojasiewiczGradientExponent m :=
          mul_lt_mul_of_pos_left hθ hm_real_pos
      _ = ((m - 1 : ℕ) : ℝ) := Real.mul_lojasiewiczGradientExponent_of_one_le hm_pos
  set α : ℝ := ((m - 1 : ℕ) : ℝ) - (m : ℝ) * θ
  have hα_pos : 0 < α := sub_pos.mpr hmθ_lt
  set δ₀ : ℝ := min δ δ'
  have hδ₀_pos : 0 < δ₀ := lt_min hδ hδ'
  have hlim : Tendsto (fun t : ℝ ↦ c * d₂ * t ^ α) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α)) :=
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)).tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hα_pos.ne'] at ht0
    simpa using ht0.const_mul (c * d₂)
  have hc₁θ_pos : 0 < c₁ ^ θ := Real.rpow_pos_of_pos hc₁ θ
  have hev_oo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀_pos
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * d₂ * t ^ α < c₁ ^ θ :=
    hlim.eventually (gt_mem_nhds hc₁θ_pos)
  obtain ⟨t, ⟨ht_pos, ht_lt_δ₀⟩, ht_small⟩ := (hev_oo.and hev_lt).exists
  set x : ℝ := x₀ + t
  have hx_sub : x - x₀ = t := by dsimp [x]; ring
  have hmin_l : δ₀ ≤ δ := min_le_left _ _
  have hmin_r : δ₀ ≤ δ' := min_le_right _ _
  have hx_δ : x ∈ Ioo (x₀ - δ) (x₀ + δ) :=
    ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_δ' : x ∈ Ioo (x₀ - δ') (x₀ + δ') :=
    ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  obtain ⟨hf_lo, _, _, hdf_hi⟩ := hsand x hx_δ
  have hgrad := hbd x hx_δ'
  rw [hx_sub, abs_of_pos ht_pos] at hf_lo hdf_hi
  have hlhs : c₁ ^ θ * t ^ ((m : ℝ) * θ) ≤ |f x - f x₀| ^ θ := by
    calc c₁ ^ θ * t ^ ((m : ℝ) * θ)
        = (c₁ * t ^ m) ^ θ := by
          rw [Real.mul_rpow hc₁.le (pow_nonneg ht_pos.le m), ← Real.rpow_natCast t m,
            ← Real.rpow_mul ht_pos.le]
      _ ≤ |f x - f x₀| ^ θ :=
          Real.rpow_le_rpow (mul_nonneg hc₁.le (pow_nonneg ht_pos.le m)) hf_lo hθ_Ico.1
  have hrhs : c * |deriv f x| ≤ c * d₂ * t ^ (((m - 1 : ℕ) : ℝ)) := by
    calc c * |deriv f x|
        ≤ c * (d₂ * t ^ (m - 1)) := mul_le_mul_of_nonneg_left hdf_hi hc.le
      _ = c * d₂ * t ^ (((m - 1 : ℕ) : ℝ)) := by rw [Real.rpow_natCast, mul_assoc]
  have hexp_sum : α + (m : ℝ) * θ = ((m - 1 : ℕ) : ℝ) := by dsimp [α]; ring
  have hcomb : c₁ ^ θ * t ^ ((m : ℝ) * θ) ≤ (c * d₂ * t ^ α) * t ^ ((m : ℝ) * θ) := by
    calc c₁ ^ θ * t ^ ((m : ℝ) * θ)
        ≤ c * d₂ * t ^ (((m - 1 : ℕ) : ℝ)) := (hlhs.trans hgrad).trans hrhs
      _ = (c * d₂ * t ^ α) * t ^ ((m : ℝ) * θ) := by
          rw [← hexp_sum, Real.rpow_add ht_pos, ← mul_assoc]
  have ht_pow_pos : 0 < t ^ ((m : ℝ) * θ) := Real.rpow_pos_of_pos ht_pos _
  have hcontra : c₁ ^ θ ≤ c * d₂ * t ^ α := le_of_mul_le_mul_right hcomb ht_pow_pos
  exact ht_small.not_ge hcontra

/-- **Exact characterization of admissible local Łojasiewicz exponents.** For `f : ℝ → ℝ`
real-analytic at `x₀` with `analyticOrderAt (fun x ↦ f x - f x₀) x₀ = m` (`1 ≤ m`) and any
`θ ∈ Set.Ico 0 1`, `f` satisfies `Real.HasLocalLojasiewiczGradientAt f x₀ θ` if and only if
`Real.lojasiewiczGradientExponent m ≤ θ`. -/
theorem AnalyticAt.hasLocalLojasiewiczGradientAt_iff_of_analyticOrderAt_eq
    {f : ℝ → ℝ} {x₀ θ : ℝ} {m : ℕ} (hf : AnalyticAt ℝ f x₀)
    (hm : analyticOrderAt (fun x ↦ f x - f x₀) x₀ = (m : ℕ∞)) (hm_pos : 1 ≤ m)
    (hθ : θ ∈ Ico 0 1) :
    Real.HasLocalLojasiewiczGradientAt f x₀ θ ↔ Real.lojasiewiczGradientExponent m ≤ θ := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt
    exact hf.not_hasLocalLojasiewiczGradientAt_of_lt hm hm_pos hlt h
  · exact (hf.hasLocalLojasiewiczGradientAt_of_analyticOrderAt_eq hm hm_pos).mono_exp
      hf.continuousAt hle hθ.2

end AnalyticSandwich

/-! ### Compact Łojasiewicz zero-distance bound and unconditional analytic KL property -/

section CompactAndMetricKL

/-- **Uniform positive lower bound on zero-free compact sets.** If `f : ℝ → ℝ` is continuous
on a nonempty compact subset `K ⊆ ℝ` and `{z ∈ K | f z = 0} = ∅`, then `|f|` has a strictly
positive lower bound on `K`. -/
theorem ContinuousOn.exists_pos_le_abs_of_isCompact_of_eq_empty
    {f : ℝ → ℝ} {K : Set ℝ} (hf : ContinuousOn f K) (hK : IsCompact K) (hne : K.Nonempty)
    (hz : {z ∈ K | f z = 0} = ∅) :
    ∃ c > 0, ∀ x ∈ K, c ≤ |f x| := by
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hne hf.abs
  have hx₀_ne : f x₀ ≠ 0 := by
    intro h0
    have hmem : x₀ ∈ ({z ∈ K | f z = 0} : Set ℝ) := ⟨hx₀K, h0⟩
    rw [hz] at hmem
    exact notMem_empty x₀ hmem
  exact ⟨|f x₀|, abs_pos.mpr hx₀_ne, fun x hx ↦ hx₀_min hx⟩

/-- **Analytic nonvanishing companion on compact sets.** If `f : ℝ → ℝ` is analytic on a
neighborhood of `U`, `K ⊆ U` is compact and nonempty, and `{z ∈ K | f z = 0} = ∅`, then there
exists `c > 0` such that `c ≤ |f x|` for all `x ∈ K`. -/
theorem AnalyticOnNhd.exists_pos_le_abs_of_isCompact_of_eq_empty
    {f : ℝ → ℝ} {U K : Set ℝ} (hf : AnalyticOnNhd ℝ f U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hne : K.Nonempty) (hz : {z ∈ K | f z = 0} = ∅) :
    ∃ c > 0, ∀ x ∈ K, c ≤ |f x| :=
  (hf.continuousOn.mono hKU).exists_pos_le_abs_of_isCompact_of_eq_empty hK hne hz

/-- **Compact Łojasiewicz zero-distance inequality.** Let `U ⊆ ℝ` be preconnected, let
`f : ℝ → ℝ` be real-analytic at every point of `U` and not identically zero on `U`
(`∃ u ∈ U, f u ≠ 0`), and let `K ⊆ U` be compact. If `{z ∈ K | f z = 0}` is nonempty, then
there exist `c > 0` and `N : ℕ` (`1 ≤ N`) such that `Real.HasLojasiewiczZeroBoundOn f K c N`. -/
theorem AnalyticOnNhd.exists_hasLojasiewiczZeroBoundOn_of_isCompact
    {f : ℝ → ℝ} {U K : Set ℝ} (hU : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (hnz : ∃ u ∈ U, f u ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U)
    (hZ_ne : {z ∈ K | f z = 0}.Nonempty) :
    ∃ c > 0, ∃ N : ℕ, 1 ≤ N ∧ Real.HasLojasiewiczZeroBoundOn f K c N := by
  classical
  obtain ⟨u₀, hu₀U, hfu₀⟩ := hnz
  set Z : Set ℝ := {z ∈ K | f z = 0}
  have hZ_fin : Z.Finite :=
    hf.finite_setOf_mem_and_eq_zero_of_isCompact hU hu₀U hfu₀ hK hKU
  let Zf : Finset ℝ := hZ_fin.toFinset
  have hZf_ne : Zf.Nonempty := by
    obtain ⟨z_ex, hz_ex⟩ := hZ_ne
    exact ⟨z_ex, hZ_fin.mem_toFinset.mpr hz_ex⟩
  have horder_fin : ∀ z ∈ Z, ∃ m : ℕ, 1 ≤ m ∧
      analyticOrderAt (fun x ↦ f x - f z) z = (m : ℕ∞) := by
    intro z hz
    have hzU : z ∈ U := hKU hz.1
    have hfz : f z = 0 := hz.2
    have h_not_top : analyticOrderAt f z ≠ ⊤ := by
      intro htop
      have hev0 : f =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
      have hfreq : ∃ᶠ x in 𝓝[≠] z, f x = 0 :=
        (hev0.filter_mono nhdsWithin_le_nhds).frequently
      have hzeroU := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU hzU hfreq
      exact hfu₀ (hzeroU hu₀U)
    have h_ne_zero : analyticOrderAt f z ≠ 0 := (hf z hzU).analyticOrderAt_ne_zero.mpr hfz
    set m := analyticOrderNatAt f z
    have hm_cast : (m : ℕ∞) = analyticOrderAt f z := Nat.cast_analyticOrderNatAt h_not_top
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      have hm_eq0 : m = 0 := Nat.le_zero.mp (by lia)
      rw [hm_eq0, Nat.cast_zero] at hm_cast
      exact h_ne_zero hm_cast.symm
    refine ⟨m, hm_pos, ?_⟩
    simpa [hfz] using hm_cast.symm
  have hloc : ∀ z : Zf,
      ∃ m : ℕ, ∃ cz δz : ℝ, 1 ≤ m ∧ 0 < cz ∧ 0 < δz ∧ δz ≤ 1 ∧
      ∀ x ∈ Ioo ((z : ℝ) - δz) ((z : ℝ) + δz), cz * |x - (z : ℝ)| ^ m ≤ |f x| := by
    rintro ⟨z, hzZf⟩
    have hz : z ∈ Z := hZ_fin.mem_toFinset.mp hzZf
    obtain ⟨m, hm_pos, hm_ord⟩ := horder_fin z hz
    obtain ⟨c₁, _, _, _, δ₁, hc₁, _, _, _, hδ₁, hsand⟩ :=
      (hf z (hKU hz.1)).exists_pow_sandwich_and_deriv_of_analyticOrderAt_eq hm_ord hm_pos
    refine ⟨m, c₁, min δ₁ 1, hm_pos, hc₁, lt_min hδ₁ zero_lt_one, min_le_right _ _,
      fun x hx ↦ ?_⟩
    have hmin_δ : min δ₁ 1 ≤ δ₁ := min_le_left _ _
    have hx₁ : x ∈ Ioo (z - δ₁) (z + δ₁) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := (hsand x hx₁).1
    rwa [hz.2, sub_zero] at h1
  choose m_of cz_of δz_of hm_of hcz_of hδz_of hδz_le1 hcz_bd using hloc
  let N : ℕ := Zf.attach.sup' (Zf.attach_nonempty_iff.mpr hZf_ne) m_of
  obtain ⟨z_witness, hz_witness⟩ := Zf.attach_nonempty_iff.mpr hZf_ne
  have hN_ge_one : 1 ≤ N := (hm_of z_witness).trans (Finset.le_sup' m_of hz_witness)
  let c_near : ℝ := Zf.attach.inf' (Zf.attach_nonempty_iff.mpr hZf_ne) cz_of
  have hc_near_pos : 0 < c_near :=
    (Finset.lt_inf'_iff (Zf.attach_nonempty_iff.mpr hZf_ne)).mpr fun z _ ↦ hcz_of z
  let W : Set ℝ := ⋃ z : Zf, Ioo ((z : ℝ) - δz_of z) ((z : ℝ) + δz_of z)
  have hW_open : IsOpen W := isOpen_iUnion fun _ ↦ isOpen_Ioo
  let K' : Set ℝ := K \ W
  have hK'_compact : IsCompact K' := hK.diff hW_open
  have hK'_no_zero : {z ∈ K' | f z = 0} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hzK, hzNotW⟩ hfz0
    have hzZf : z ∈ Zf := hZ_fin.mem_toFinset.mpr ⟨hzK, hfz0⟩
    apply hzNotW
    refine mem_iUnion.mpr ⟨⟨z, hzZf⟩, ?_⟩
    have hδ := hδz_of ⟨z, hzZf⟩
    exact ⟨by linarith, by linarith⟩
  have hnear_bound : ∀ x ∈ K ∩ W, c_near * Metric.infDist x Z ^ N ≤ |f x| := by
    rintro x ⟨_, hxW⟩
    obtain ⟨z, hxz⟩ := mem_iUnion.mp hxW
    have hzZ : (z : ℝ) ∈ Z := hZ_fin.mem_toFinset.mp z.property
    have hdist_le : Metric.infDist x Z ≤ |x - (z : ℝ)| := by
      simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem hzZ
    have habs_lt1 : |x - (z : ℝ)| < 1 := by
      rw [abs_lt]
      have hle1 := hδz_le1 z
      exact ⟨by linarith [hxz.1], by linarith [hxz.2]⟩
    have hm_le_N : m_of z ≤ N := Finset.le_sup' m_of (Finset.mem_attach Zf z)
    have hc_le_cz : c_near ≤ cz_of z := Finset.inf'_le cz_of (Finset.mem_attach Zf z)
    calc c_near * Metric.infDist x Z ^ N
        ≤ cz_of z * |x - (z : ℝ)| ^ N :=
          mul_le_mul hc_le_cz (pow_le_pow_left₀ Metric.infDist_nonneg hdist_le N)
            (pow_nonneg Metric.infDist_nonneg N) (hcz_of z).le
      _ ≤ cz_of z * |x - (z : ℝ)| ^ m_of z :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (abs_nonneg _) habs_lt1.le hm_le_N) (hcz_of z).le
      _ ≤ |f x| := hcz_bd z x hxz
  by_cases hK'_ne : K'.Nonempty
  · obtain ⟨μ, hμ_pos, hμ_bd⟩ :=
      (hf.continuousOn.mono (sdiff_subset.trans hKU)).exists_pos_le_abs_of_isCompact_of_eq_empty
        hK'_compact hK'_ne hK'_no_zero
    obtain ⟨M, hM_pos, hM_le⟩ := hK.isBounded.exists_pos_norm_le
    set D : ℝ := 1 + 2 * M
    have hD_pos : 0 < D := by dsimp [D]; linarith
    obtain ⟨z₀, hz₀Z⟩ := hZ_ne
    have hZ_ne' : Z.Nonempty := ⟨z₀, hz₀Z⟩
    have hdist_le_D : ∀ x ∈ K, Metric.infDist x Z ≤ D := by
      intro x hxK
      have hx_norm : |x| ≤ M := by simpa [Real.norm_eq_abs] using hM_le x hxK
      have hz₀_norm : |z₀| ≤ M := by simpa [Real.norm_eq_abs] using hM_le z₀ hz₀Z.1
      calc Metric.infDist x Z
          ≤ dist x z₀ := Metric.infDist_le_dist_of_mem hz₀Z
        _ = |x - z₀| := Real.dist_eq x z₀
        _ ≤ |x| + |z₀| := abs_sub _ _
        _ ≤ D := by dsimp [D]; linarith
    set c : ℝ := min c_near (μ / D ^ N)
    have hc_pos : 0 < c := lt_min hc_near_pos (div_pos hμ_pos (pow_pos hD_pos N))
    refine ⟨c, hc_pos, N, hN_ge_one, hc_pos, hZ_ne', fun x hxK ↦ ?_⟩
    by_cases hxW : x ∈ W
    · calc c * Metric.infDist x Z ^ N
          ≤ c_near * Metric.infDist x Z ^ N :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg Metric.infDist_nonneg N)
        _ ≤ |f x| := hnear_bound x ⟨hxK, hxW⟩
    · have hxK' : x ∈ K' := ⟨hxK, hxW⟩
      calc c * Metric.infDist x Z ^ N
          ≤ (μ / D ^ N) * D ^ N :=
            mul_le_mul (min_le_right _ _)
              (pow_le_pow_left₀ Metric.infDist_nonneg (hdist_le_D x hxK) N)
              (pow_nonneg Metric.infDist_nonneg N) (div_pos hμ_pos (pow_pos hD_pos N)).le
        _ = μ := div_mul_cancel₀ μ (pow_ne_zero N hD_pos.ne')
        _ ≤ |f x| := hμ_bd x hxK'
  · refine ⟨c_near, hc_near_pos, N, hN_ge_one, hc_near_pos, hZ_ne, fun x hxK ↦ ?_⟩
    have hxW : x ∈ W := by
      by_contra hxNotW
      exact hK'_ne ⟨x, hxK, hxNotW⟩
    exact hnear_bound x ⟨hxK, hxW⟩

/-- **Metric descending slope of a differentiable real function.** At every point `x : ℝ` where
`f : ℝ → ℝ` is differentiable, the metric descending slope of `z ↦ (f z : EReal)` equals
`ENNReal.ofReal |deriv f x|`. -/
theorem DifferentiableAt.descendingSlope_coe_eq {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    TauCeti.descendingSlope (fun z : ℝ ↦ (f z : EReal)) x = ENNReal.ofReal |deriv f x| := by
  rw [hf.hasDerivAt.descendingSlope_eq, ← ofReal_norm, Real.norm_eq_abs]

/-- Lower bound `ENNReal.ofReal |deriv f x| ≤ descendingSlope (fun z ↦ (f z : EReal)) x` for
`f : ℝ → ℝ` differentiable at `x`. -/
theorem DifferentiableAt.ofReal_abs_deriv_le_descendingSlope_coe {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    ENNReal.ofReal |deriv f x| ≤ TauCeti.descendingSlope (fun z : ℝ ↦ (f z : EReal)) x :=
  hf.descendingSlope_coe_eq.symm.le

/-- **Unconditional local Łojasiewicz gradient inequality at every real-analytic point.** For
every `f : ℝ → ℝ` analytic at `x₀ : ℝ`, there exists `θ ∈ Set.Ico (1 / 2) 1` such that
`Real.HasLocalLojasiewiczGradientAt f x₀ θ`. -/
theorem AnalyticAt.exists_hasLocalLojasiewiczGradientAt {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ θ ∈ Ico (1 / 2 : ℝ) 1, Real.HasLocalLojasiewiczGradientAt f x₀ θ := by
  have hg : AnalyticAt ℝ (fun x ↦ f x - f x₀) x₀ := hf.sub analyticAt_const
  rcases eq_or_ne (analyticOrderAt (fun x ↦ f x - f x₀) x₀) ⊤ with htop | hfin
  · have hev0 : ∀ᶠ x in 𝓝 x₀, f x - f x₀ = 0 := analyticOrderAt_eq_top.mp htop
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hev0
    refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, δ, hδ,
      fun x hx ↦ ?_⟩
    have hx_ball : x ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hsub hx_ball, abs_zero, Real.zero_rpow (by norm_num)]
    exact mul_nonneg zero_le_one (abs_nonneg _)
  · have hne0 : analyticOrderAt (fun x ↦ f x - f x₀) x₀ ≠ 0 :=
      hg.analyticOrderAt_ne_zero.mpr (sub_self (f x₀))
    set m := analyticOrderNatAt (fun x ↦ f x - f x₀) x₀
    have hm_cast : (m : ℕ∞) = analyticOrderAt (fun x ↦ f x - f x₀) x₀ :=
      Nat.cast_analyticOrderNatAt hfin
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      have hm_eq0 : m = 0 := Nat.le_zero.mp (by lia)
      rw [hm_eq0, Nat.cast_zero] at hm_cast
      exact hne0 hm_cast.symm
    let θ : ℝ := max (1 / 2) (Real.lojasiewiczGradientExponent m)
    have hθ_lt1 : θ < 1 := max_lt (by norm_num) (Real.lojasiewiczGradientExponent_lt_one m)
    have hθ_mem : θ ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_max_left _ _, hθ_lt1⟩
    refine ⟨θ, hθ_mem, ?_⟩
    exact (hf.hasLocalLojasiewiczGradientAt_of_analyticOrderAt_eq hm_cast.symm hm_pos).mono_exp
      hf.continuousAt (le_max_right _ _) hθ_lt1

/-- **Analytic local metric Kurdyka–Łojasiewicz theorem.** Every real-analytic function
`f` at `x₀` satisfies `TauCeti.HasLocalMetricKLAt (fun x : ℝ ↦ (f x : EReal)) x₀`.
-/
theorem AnalyticAt.hasLocalMetricKLAt_coe {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) :
    TauCeti.HasLocalMetricKLAt (fun x : ℝ ↦ (f x : EReal)) x₀ := by
  obtain ⟨θ, _, hθ_Ico, c, hc, δ₁, hδ₁, hgrad⟩ :=
    hf.exists_hasLocalLojasiewiczGradientAt
  obtain ⟨δ₂, hδ₂, h_an⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  have hmin₁ : δ ≤ δ₁ := min_le_left _ _
  have hmin₂ : δ ≤ δ₂ := min_le_right _ _
  let U : Set ℝ := Ioo (x₀ - δ) (x₀ + δ)
  have hU_nhds : U ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hloj : TauCeti.SatisfiesLojasiewiczOn (fun x : ℝ ↦ (f x : EReal)) U
      (f x₀) 1 c θ := by
    rw [TauCeti.satisfiesLojasiewiczOn_iff]
    refine ⟨zero_lt_one, hc, hθ_Ico, fun x hx _ _ hmem ↦ ?_⟩
    rw [EReal.toReal_coe] at hmem ⊢
    have hx₁ : x ∈ Ioo (x₀ - δ₁) (x₀ + δ₁) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx₂ : x ∈ Metric.ball x₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff : DifferentiableAt ℝ f x := (h_an hx₂).differentiableAt
    have hsub_pos : 0 < f x - f x₀ := sub_pos.mpr hmem.1
    have hineq := hgrad x hx₁
    rw [abs_of_pos hsub_pos] at hineq
    rw [hdiff.descendingSlope_coe_eq, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal hineq
  rw [TauCeti.hasLocalMetricKLAt_iff]
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, U, hU_nhds, 1,
    TauCeti.lojasiewiczProfile c θ, ?_⟩
  rw [EReal.toReal_coe]
  exact hloj.satisfiesMetricKLOn

end CompactAndMetricKL

/-! ### Cauchy's flat smooth counterexample -/

namespace Real

section CauchyCounterexample

/-- *Cauchy's flat smooth function* `x ↦ exp (-(x ^ 2)⁻¹)` for `x ≠ 0` and `0` at `x = 0`. -/
def cauchyFlatExp (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)

/-- Defining formula of `Real.cauchyFlatExp`. -/
theorem cauchyFlatExp_def (x : ℝ) :
    cauchyFlatExp x = if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹) := rfl

@[simp, grind =] theorem cauchyFlatExp_zero : cauchyFlatExp 0 = 0 := by
  rw [cauchyFlatExp_def, ite_eq_left rfl]

/-- Evaluation of `Real.cauchyFlatExp` away from `0`. -/
@[grind =] theorem cauchyFlatExp_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    cauchyFlatExp x = Real.exp (-(x ^ 2)⁻¹) := by
  rw [cauchyFlatExp_def, ite_eq_right hx]

/-- `Real.cauchyFlatExp x` is strictly positive for `x ≠ 0`. -/
theorem cauchyFlatExp_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    0 < cauchyFlatExp x := by
  rw [cauchyFlatExp_of_ne_zero hx]
  exact Real.exp_pos _

/-- `Real.cauchyFlatExp x` is nonnegative for every `x : ℝ`. -/
theorem cauchyFlatExp_nonneg (x : ℝ) : 0 ≤ cauchyFlatExp x := by
  by_cases hx : x = 0
  · rw [hx, cauchyFlatExp_zero]
  · exact (cauchyFlatExp_pos_of_ne_zero hx).le

/-- `Real.cauchyFlatExp` is an even function. -/
@[simp] theorem cauchyFlatExp_neg (x : ℝ) : cauchyFlatExp (-x) = cauchyFlatExp x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [cauchyFlatExp_of_ne_zero (neg_ne_zero.mpr hx), cauchyFlatExp_of_ne_zero hx, neg_sq]

/-- `Real.cauchyFlatExp x = 0` if and only if `x = 0`. -/
@[simp, grind =] theorem cauchyFlatExp_eq_zero_iff {x : ℝ} :
    cauchyFlatExp x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cauchyFlatExp_zero⟩
  by_contra hx
  exact (cauchyFlatExp_pos_of_ne_zero hx).ne' h

/-- Polynomial flatness bound `Real.cauchyFlatExp x ≤ (k.factorial : ℝ) * x ^ (2 * k)` for every
`k : ℕ` and `x : ℝ`. -/
theorem cauchyFlatExp_le_factorial_mul_pow (k : ℕ) (x : ℝ) :
    cauchyFlatExp x ≤ (k.factorial : ℝ) * x ^ (2 * k) := by
  by_cases hx : x = 0
  · rcases k with _ | k
    · simp [hx]
    · simp [hx, zero_pow (by positivity : 2 * (k + 1) ≠ 0)]
  · have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hinv_pos : 0 < (x ^ 2)⁻¹ := inv_pos.mpr hpos
    have hexp := Real.pow_div_factorial_le_exp (x ^ 2)⁻¹ hinv_pos.le k
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    have hpow_pos : 0 < x ^ (2 * k) := by rw [pow_mul]; exact pow_pos hpos k
    rw [cauchyFlatExp_of_ne_zero hx, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (mul_pos hfac_pos hpow_pos)]
    calc ((k.factorial : ℝ) * x ^ (2 * k))⁻¹
        = (x ^ 2)⁻¹ ^ k / (k.factorial : ℝ) := by
          rw [mul_inv, inv_pow, ← pow_mul, div_eq_mul_inv, mul_comm]
      _ ≤ Real.exp (x ^ 2)⁻¹ := hexp

/-- `Real.cauchyFlatExp` has derivative `0` at `0`. -/
theorem hasDerivAt_cauchyFlatExp_zero : HasDerivAt cauchyFlatExp 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine squeeze_zero_norm (a := fun x : ℝ ↦ 2 * |x| ^ 3) (fun x ↦ ?_) ?_
  · rw [slope_def_field, Real.norm_eq_abs]
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < cauchyFlatExp x := cauchyFlatExp_pos_of_ne_zero hx
      have hbd := cauchyFlatExp_le_factorial_mul_pow 2 x
      have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      have hx4 : x ^ (2 * 2) = |x| ^ 4 := by
        rw [show 2 * 2 = 4 by rfl, ← abs_pow, abs_of_nonneg (by positivity)]
      rw [hfac, hx4] at hbd
      rw [cauchyFlatExp_zero, sub_zero, sub_zero, abs_div, abs_of_pos hpos,
        div_le_iff₀ (abs_pos.mpr hx)]
      calc cauchyFlatExp x ≤ 2 * |x| ^ 4 := hbd
        _ = 2 * |x| ^ 3 * |x| := by ring
  · have hc : Continuous (fun x : ℝ ↦ 2 * |x| ^ 3) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Away from `0`, `Real.cauchyFlatExp` has derivative `2 / x ^ 3 * Real.exp (-(x ^ 2)⁻¹)`. -/
theorem hasDerivAt_cauchyFlatExp_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt cauchyFlatExp (2 / x ^ 3 * Real.exp (-(x ^ 2)⁻¹)) x := by
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hd_inner : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)⁻¹) (2 / x ^ 3) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)⁻¹)
        (-(-((2 : ℝ) * x ^ (2 - 1)) / (x ^ 2) ^ 2)) x :=
      ((hasDerivAt_pow 2 x).inv hx2_ne).neg
    have heq : -(-((2 : ℝ) * x ^ (2 - 1)) / (x ^ 2) ^ 2) = 2 / x ^ 3 := by
      field_simp [hx]; ring
    rwa [heq] at h1
  have hd_exp := (Real.hasDerivAt_exp (-(x ^ 2)⁻¹)).comp x hd_inner
  rw [mul_comm] at hd_exp
  refine hd_exp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact cauchyFlatExp_of_ne_zero hy

/-- `Real.cauchyFlatExp` is differentiable everywhere on `ℝ`. -/
theorem differentiable_cauchyFlatExp : Differentiable ℝ cauchyFlatExp := fun x ↦ by
  by_cases hx : x = 0
  · subst hx; exact hasDerivAt_cauchyFlatExp_zero.differentiableAt
  · exact (hasDerivAt_cauchyFlatExp_of_ne_zero hx).differentiableAt

/-- Derivative of `Real.cauchyFlatExp` at `0` is `0`. -/
@[simp, grind =] theorem deriv_cauchyFlatExp_zero : deriv cauchyFlatExp (0 : ℝ) = (0 : ℝ) :=
  hasDerivAt_cauchyFlatExp_zero.deriv

/-- Derivative formula of `Real.cauchyFlatExp` away from `0`. -/
theorem deriv_cauchyFlatExp_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv cauchyFlatExp x = 2 / x ^ 3 * Real.exp (-(x ^ 2)⁻¹) :=
  (hasDerivAt_cauchyFlatExp_of_ne_zero hx).deriv

/-- The zero set of `Real.cauchyFlatExp` on `Set.Icc (-1) 1` is `{0}`. -/
theorem setOf_mem_Icc_and_cauchyFlatExp_eq_zero :
    {z : ℝ | z ∈ Icc (-1 : ℝ) 1 ∧ cauchyFlatExp z = 0} = {0} := by
  have hmem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩
  exact Subset.antisymm (fun _ hz ↦ mem_singleton_iff.mpr (cauchyFlatExp_eq_zero_iff.mp hz.2))
    (singleton_subset_iff.mpr ⟨hmem, cauchyFlatExp_zero⟩)

/-- **Explicit witness violating every finite Łojasiewicz zero-distance bound for Cauchy's flat
function.** For every `c > 0` and `N : ℕ`, there exists `x ∈ Set.Icc (-1) 1` with `x ≠ 0` and
`|cauchyFlatExp x| < c * Metric.infDist x {z ∈ Set.Icc (-1) 1 | cauchyFlatExp z = 0} ^ N`. -/
theorem exists_mem_Icc_cauchyFlatExp_lt_mul_infDist_pow {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ x ∈ Icc (-1 : ℝ) 1, x ≠ 0 ∧
      |cauchyFlatExp x| <
        c * Metric.infDist x {z ∈ Icc (-1 : ℝ) 1 | cauchyFlatExp z = 0} ^ N := by
  have hfac_pos : (0 : ℝ) < (N + 1).factorial := Nat.cast_pos.mpr (N + 1).factorial_pos
  have hden_pos : (0 : ℝ) < 2 * (N + 1).factorial := mul_pos two_pos hfac_pos
  set x : ℝ := min (1 / 2) (c / (2 * (N + 1).factorial))
  have hx_pos : 0 < x := lt_min (one_div_pos.mpr two_pos) (div_pos hc hden_pos)
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_le1 : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hx_mem : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hx_le1⟩
  have hx_small : x ≤ c / (2 * (N + 1).factorial) := min_le_right _ _
  refine ⟨x, hx_mem, hx_ne, ?_⟩
  rw [setOf_mem_Icc_and_cauchyFlatExp_eq_zero, Metric.infDist_singleton, Real.dist_eq, sub_zero,
    abs_of_pos hx_pos, abs_of_pos (cauchyFlatExp_pos_of_ne_zero hx_ne)]
  have hbd := cauchyFlatExp_le_factorial_mul_pow (N + 1) x
  have hpow_split : x ^ (2 * (N + 1)) = x ^ N * (x * x ^ (N + 1)) := by
    rw [show 2 * (N + 1) = N + (1 + (N + 1)) by ring, pow_add, pow_add, pow_one]
  have hx_pow_le1 : x ^ (N + 1) ≤ 1 := pow_le_one₀ hx_pos.le hx_le1
  have hprod_lt : ((N + 1).factorial : ℝ) * (x * x ^ (N + 1)) < c := by
    calc ((N + 1).factorial : ℝ) * (x * x ^ (N + 1))
        ≤ ((N + 1).factorial : ℝ) * (x * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow_le1 hx_pos.le) hfac_pos.le
      _ = ((N + 1).factorial : ℝ) * x := by ring
      _ ≤ ((N + 1).factorial : ℝ) * (c / (2 * (N + 1).factorial)) :=
          mul_le_mul_of_nonneg_left hx_small hfac_pos.le
      _ = c / 2 := by field_simp [hfac_pos.ne']
      _ < c := half_lt_self hc
  calc cauchyFlatExp x
      ≤ ((N + 1).factorial : ℝ) * x ^ (2 * (N + 1)) := hbd
    _ = (((N + 1).factorial : ℝ) * (x * x ^ (N + 1))) * x ^ N := by
        rw [hpow_split]; ring
    _ < c * x ^ N := mul_lt_mul_of_pos_right hprod_lt (pow_pos hx_pos N)

/-- **Failure of every finite Łojasiewicz zero-distance bound for Cauchy's flat function.**
For all `c > 0` and `N : ℕ`,
`¬ Real.HasLojasiewiczZeroBoundOn cauchyFlatExp (Set.Icc (-1) 1) c N`.
-/
theorem not_hasLojasiewiczZeroBoundOn_cauchyFlatExp_Icc {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ¬ HasLojasiewiczZeroBoundOn cauchyFlatExp (Icc (-1 : ℝ) 1) c N := by
  intro h
  obtain ⟨x, hx_mem, _, hlt⟩ := exists_mem_Icc_cauchyFlatExp_lt_mul_infDist_pow hc N
  exact hlt.not_ge (h.bound hx_mem)

/-- **Explicit witness violating every local Łojasiewicz gradient inequality at `0` for
Cauchy's flat function.** For every `θ ∈ Set.Ico 0 1`, `c > 0`, and `δ > 0`, there exists
`x ∈ Set.Ioo 0 δ` with `c * |deriv cauchyFlatExp x| < |cauchyFlatExp x - cauchyFlatExp 0| ^ θ`.
-/
theorem exists_mem_Ioo_mul_abs_deriv_cauchyFlatExp_lt {θ c δ : ℝ}
    (hθ : θ ∈ Ico 0 1) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ x ∈ Ioo 0 δ, c * |deriv cauchyFlatExp x| < |cauchyFlatExp x - cauchyFlatExp 0| ^ θ := by
  set α : ℝ := 1 - θ
  have hα_pos : 0 < α := sub_pos.mpr hθ.2
  set x : ℝ := min (δ / 2) (α ^ 2 / (8 * c))
  have hx_pos : 0 < x := lt_min (half_pos hδ) (div_pos (sq_pos_of_pos hα_pos) (by positivity))
  have hx_lt_δ : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hx_le_c : x ≤ α ^ 2 / (8 * c) := min_le_right _ _
  refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
  have hx_ne : x ≠ 0 := hx_pos.ne'
  rw [cauchyFlatExp_zero, sub_zero, abs_of_pos (cauchyFlatExp_pos_of_ne_zero hx_ne),
    cauchyFlatExp_of_ne_zero hx_ne, deriv_cauchyFlatExp_of_ne_zero hx_ne]
  have hderiv_pos : 0 < 2 / x ^ 3 * Real.exp (-(x ^ 2)⁻¹) :=
    mul_pos (div_pos two_pos (pow_pos hx_pos 3)) (Real.exp_pos _)
  rw [abs_of_pos hderiv_pos, ← Real.exp_mul]
  have hexp_quad := Real.pow_div_factorial_le_exp (α * (x ^ 2)⁻¹) (by positivity) 2
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [hfac2] at hexp_quad
  have hquad_pos : 0 < (α * (x ^ 2)⁻¹) ^ 2 / 2 := by positivity
  have hinv_exp : Real.exp (-(α * (x ^ 2)⁻¹)) ≤ 2 * x ^ 4 / α ^ 2 := by
    rw [Real.exp_neg]
    calc (Real.exp (α * (x ^ 2)⁻¹))⁻¹
        ≤ ((α * (x ^ 2)⁻¹) ^ 2 / 2)⁻¹ := inv_anti₀ hquad_pos hexp_quad
      _ = 2 * x ^ 4 / α ^ 2 := by field_simp [hα_pos.ne', hx_ne]
  have hprod_lt1 : 2 * c / x ^ 3 * Real.exp (-(α * (x ^ 2)⁻¹)) < 1 := by
    calc 2 * c / x ^ 3 * Real.exp (-(α * (x ^ 2)⁻¹))
        ≤ 2 * c / x ^ 3 * (2 * x ^ 4 / α ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_exp (by positivity)
      _ = 4 * c / α ^ 2 * x := by field_simp [hα_pos.ne', hx_ne]; ring
      _ ≤ 4 * c / α ^ 2 * (α ^ 2 / (8 * c)) :=
          mul_le_mul_of_nonneg_left hx_le_c (by positivity)
      _ = 1 / 2 := by field_simp [hα_pos.ne', hc.ne']; norm_num
      _ < 1 := by norm_num
  have hexp_θ_pos : 0 < Real.exp (-(x ^ 2)⁻¹ * θ) := Real.exp_pos _
  have hsplit_exp : Real.exp (-(x ^ 2)⁻¹) =
      Real.exp (-(α * (x ^ 2)⁻¹)) * Real.exp (-(x ^ 2)⁻¹ * θ) := by
    rw [← Real.exp_add]; congr 1; dsimp [α]; ring
  calc c * (2 / x ^ 3 * Real.exp (-(x ^ 2)⁻¹))
      = (2 * c / x ^ 3 * Real.exp (-(α * (x ^ 2)⁻¹))) * Real.exp (-(x ^ 2)⁻¹ * θ) := by
        rw [hsplit_exp]; ring
    _ < 1 * Real.exp (-(x ^ 2)⁻¹ * θ) :=
        mul_lt_mul_of_pos_right hprod_lt1 hexp_θ_pos
    _ = Real.exp (-(x ^ 2)⁻¹ * θ) := one_mul _

/-- **Failure of every local Łojasiewicz gradient inequality at `0` for Cauchy's flat function.**
For every `θ : ℝ` (and in particular every `θ ∈ Set.Ico 0 1`),
`¬ Real.HasLocalLojasiewiczGradientAt cauchyFlatExp 0 θ`. -/
theorem not_hasLocalLojasiewiczGradientAt_cauchyFlatExp_zero (θ : ℝ) :
    ¬ HasLocalLojasiewiczGradientAt cauchyFlatExp 0 θ := by
  rintro ⟨hθ, c, hc, δ, hδ, hbd⟩
  obtain ⟨x, hx, hlt⟩ := exists_mem_Ioo_mul_abs_deriv_cauchyFlatExp_lt hθ hc hδ
  have hx_symm : x ∈ Ioo ((0 : ℝ) - δ) (0 + δ) :=
    ⟨by linarith [hx.1, hδ], by linarith [hx.2]⟩
  exact hlt.not_ge (hbd x hx_symm)

end CauchyCounterexample

end Real

end

end
