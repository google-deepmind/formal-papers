/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.OnlineConvex.DynamicRegret
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Follow-the-Regularized-Leader (FTRL) Regret and Saddle-Point Convergence

Reusable optimization theory under standard Lean axioms for Follow-the-Regularized-Leader (FTRL) on
real normed vector spaces and saddle-point duality-gap convergence in convex-concave games:

1. **FTRL objective and strong convexity**: `Optimization.ftrlObj`
   (`η⁻¹ * (ψ μ - c) + ∑ s ∈ range t, ℓ s μ`) with `@[simp, grind =]` API, preservation of
   strong convexity (`Optimization.strongConvexOn_ftrlObj`), and continuity on `M`
   (`Optimization.continuousOn_ftrlObj`).
2. **Derivative-free strong-convexity growth and one-step FTRL stability**:
   `Optimization.le_of_isMinOn_strongConvexOn` (`f xStar + m / 2 * ‖x - xStar‖ ^ 2 ≤ f x` via
   directional segment limits without differentiability), `Optimization.ftrl_one_step_le`
   (`(F x₁ + ℓ x₁) - (F x₂ + ℓ x₂) ≤ L ^ 2 / (2 * σ)`), and iterate stability
   `Optimization.norm_sub_le_of_isMinOn_strongConvexOn` (`‖x₁ - x₂‖ ≤ L / σ`).
3. **General and $O(\sqrt{T})$ FTRL regret bounds**: 0-based `Optimization.ftrl_regret_le` and
   one-step-shifted `Optimization.ftrl_regret_shifted_le` under antitone positive step sizes,
   together with square-root step-size `Optimization.ftrlSqrtStep` bounds
   `Optimization.ftrl_regret_sqrt_le`, `Optimization.ftrl_regret_sqrt_le_of_le`, and
   `Optimization.ftrl_regret_shifted_sqrt_le` via `Optimization.sum_add_one_rpow_neg_le`.
4. **Convex-concave saddle-point duality gap and convergence**:
   `Optimization.saddlePointDualityGap`, links to `GameTheory.maximinValue`,
   `GameTheory.minimaxValue`, and `IsSaddlePointOn`, the averaging inequality
   `Optimization.saddlePoint_dualityGap_le_regret_div`, $O(1/\sqrt{T})$ convergence
   `Optimization.tendsto_saddlePoint_dualityGap_zero` (both 0-based and shifted), and the
   compact-domain rollout specialization
   `Optimization.exists_ftrl_tendsto_saddlePoint_dualityGap_zero_of_compact`.
5. **Positive and sharpness witnesses**: concrete 1D quadratic FTRL witness on `[-1, 1]`, bilinear
   saddle-point convergence witness on `[-1, 1] × [-1, 1]`, non-uniqueness and $\Omega(T)$ linear
   regret when `m = 0`, and unboundedness failure on `M = ℝ` without a regularizer upper bound.

## Main declarations

- `Optimization.ftrlObj`, `Optimization.ftrlObj_def`, `Optimization.ftrlObj_apply`,
  `Optimization.ftrlObj_zero`, `Optimization.ftrlObj_succ`, `Optimization.strongConvexOn_ftrlObj`,
  `Optimization.continuousOn_ftrlObj`.
- `Optimization.le_of_isMinOn_strongConvexOn`, `Optimization.norm_sub_le_of_strongConvexOn_bounded`,
  `Optimization.ftrl_one_step_le`, `Optimization.norm_sub_le_of_isMinOn_strongConvexOn`.
- `Optimization.ftrl_regret_le`, `Optimization.ftrl_regret_shifted_le`,
  `Optimization.ftrlSqrtStep`, `Optimization.ftrlSqrtStep_def`, `Optimization.ftrlSqrtStep_apply`,
  `Optimization.ftrlSqrtStep_pos`, `Optimization.ftrlSqrtStep_antitone`,
  `Optimization.ftrl_regret_sqrt_le`, `Optimization.ftrl_regret_sqrt_le_of_le`,
  `Optimization.ftrl_regret_shifted_sqrt_le`.
- `Optimization.saddlePointDualityGap`, `Optimization.saddlePointDualityGap_def`,
  `Optimization.saddlePointDualityGap_apply`,
  `Optimization.saddlePointDualityGap_eq_sub_of_isMinOn`,
  `Optimization.saddlePointDualityGap_nonneg`,
  `Optimization.minimaxValue_sub_maximinValue_le_saddlePointDualityGap`,
  `Optimization.isSaddlePointOn_iff_saddlePointDualityGap_eq_zero`,
  `Optimization.saddlePoint_dualityGap_le_regret_div`,
  `Optimization.tendsto_saddlePoint_dualityGap_zero`,
  `Optimization.tendsto_saddlePoint_dualityGap_zero_shifted`,
  `Optimization.tendsto_saddlePoint_dualityGap_zero_of_compact`,
  `Optimization.exists_ftrl_tendsto_saddlePoint_dualityGap_zero_of_compact`.
- `Optimization.exists_nonunique_and_linear_regret_of_zero_strongConvex`,
  `Optimization.exists_unbounded_regularizer_and_regret_on_univ`
  (positive 1D quadratic and bilinear saddle-point witnesses are `private`).

## References

* Oswin So, Eric Yang Yu, Songyuan Zhang, Matthew Cleaveland, Mitchell Black, et al., *Solving
  Parameter-Robust Avoid Problems with Unknown Feasibility using Reinforcement Learning*,
  arXiv:2602.15817 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Optimization

/-! ### FTRL objective, strong convexity, and continuity -/

section Objective

/-- Follow-the-Regularized-Leader (FTRL) cumulative objective at round `t`:
`η⁻¹ * (ψ μ - c) + ∑ s ∈ Finset.range t, ℓ s μ`. -/
@[expose]
noncomputable def ftrlObj {E : Type*} (ψ : E → ℝ) (c η : ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (μ : E) :
    ℝ :=
  η⁻¹ * (ψ μ - c) + ∑ s ∈ Finset.range t, ℓ s μ

/-- Definitional equality for `Optimization.ftrlObj`. -/
theorem ftrlObj_def {E : Type*} (ψ : E → ℝ) (c η : ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    ftrlObj ψ c η ℓ t = fun μ ↦ η⁻¹ * (ψ μ - c) + ∑ s ∈ Finset.range t, ℓ s μ :=
  rfl

/-- Pointwise evaluation formula for `Optimization.ftrlObj`. -/
@[simp, grind =]
theorem ftrlObj_apply {E : Type*} (ψ : E → ℝ) (c η : ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (μ : E) :
    ftrlObj ψ c η ℓ t μ = η⁻¹ * (ψ μ - c) + ∑ s ∈ Finset.range t, ℓ s μ :=
  rfl

/-- At round `t = 0`, `Optimization.ftrlObj` reduces to the scaled regularizer `η⁻¹ * (ψ μ - c)`. -/
@[grind =]
theorem ftrlObj_zero {E : Type*} (ψ : E → ℝ) (c η : ℝ) (ℓ : ℕ → E → ℝ) (μ : E) :
    ftrlObj ψ c η ℓ 0 μ = η⁻¹ * (ψ μ - c) := by
  simp [ftrlObj_apply]

/-- One-step update recurrence for `Optimization.ftrlObj` at fixed step size `η`. -/
theorem ftrlObj_succ {E : Type*} (ψ : E → ℝ) (c η : ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (μ : E) :
    ftrlObj ψ c η ℓ (t + 1) μ = ftrlObj ψ c η ℓ t μ + ℓ t μ := by
  simp only [ftrlObj_apply, Finset.sum_range_succ, add_assoc]

private lemma ftrlObj_add_loss_le_of_antitone {E : Type*} {ψ : E → ℝ} {c η₁ η₂ : ℝ}
    {ℓ : ℕ → E → ℝ} {t : ℕ} {x : E}
    (hc : c ≤ ψ x) (hη₂ : 0 < η₂) (hη_le : η₂ ≤ η₁) :
    ftrlObj ψ c η₁ ℓ t x + ℓ t x ≤ ftrlObj ψ c η₂ ℓ (t + 1) x := by
  rw [← ftrlObj_succ]
  simp only [ftrlObj_apply]
  have hη₁ : 0 < η₁ := lt_of_lt_of_le hη₂ hη_le
  have hinv : η₁⁻¹ ≤ η₂⁻¹ := (inv_le_inv₀ hη₁ hη₂).mpr hη_le
  have hmul := mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hc)
  linarith

private lemma convexOn_range_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M : Set E} (hM : Convex ℝ M) {ℓ : ℕ → E → ℝ} {t : ℕ}
    (hℓ : ∀ s < t, ConvexOn ℝ M (ℓ s)) :
    ConvexOn ℝ M (fun μ ↦ ∑ s ∈ Finset.range t, ℓ s μ) := by
  induction t with
  | zero => simp [convexOn_const (0 : ℝ) hM]
  | succ k ih =>
    have hsum : (fun μ ↦ ∑ s ∈ Finset.range (k + 1), ℓ s μ) =
        (fun μ ↦ ∑ s ∈ Finset.range k, ℓ s μ) + ℓ k := by
      ext μ
      rw [Finset.sum_range_succ, Pi.add_apply]
    rw [hsum]
    exact (ih fun s hs ↦ hℓ s (Nat.lt_succ_of_lt hs)).add (hℓ k (Nat.lt_succ_self k))

private lemma continuousOn_range_sum {E : Type*} [TopologicalSpace E]
    {M : Set E} {ℓ : ℕ → E → ℝ} {t : ℕ}
    (hℓ : ∀ s < t, ContinuousOn (ℓ s) M) :
    ContinuousOn (fun μ ↦ ∑ s ∈ Finset.range t, ℓ s μ) M := by
  induction t with
  | zero => simp [continuousOn_const]
  | succ k ih =>
    have hsum : (fun μ ↦ ∑ s ∈ Finset.range (k + 1), ℓ s μ) =
        fun μ ↦ (∑ s ∈ Finset.range k, ℓ s μ) + ℓ k μ := by
      ext μ
      rw [Finset.sum_range_succ]
    rw [hsum]
    exact (ih fun s hs ↦ hℓ s (Nat.lt_succ_of_lt hs)).add (hℓ k (Nat.lt_succ_self k))

/-- If `ψ` is `m`-strongly convex on `M`, `0 < η`, and each loss `ℓ s` (`s < t`) is convex on `M`,
then `ftrlObj ψ c η ℓ t` is `(η⁻¹ * m)`-strongly convex on `M`. -/
theorem strongConvexOn_ftrlObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {ψ : E → ℝ} {c η m : ℝ} {ℓ : ℕ → E → ℝ} {t : ℕ}
    (hψ : StrongConvexOn M m ψ) (hη : 0 < η) (hℓ : ∀ s < t, ConvexOn ℝ M (ℓ s)) :
    StrongConvexOn M (η⁻¹ * m) (ftrlObj ψ c η ℓ t) := by
  have hsum := convexOn_range_sum hψ.1 hℓ
  refine ⟨hψ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hψ.2 hx hy ha hb hab
  have h2 := hsum.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hη_nn : 0 ≤ η⁻¹ := (inv_pos.mpr hη).le
  have hψ_sub : ψ (a • x + b • y) - c ≤
      a * (ψ x - c) + b * (ψ y - c) - a * b * (m / 2 * ‖x - y‖ ^ 2) := by
    have hc : c = (a + b) * c := by rw [hab, one_mul]
    linarith
  have hreg := mul_le_mul_of_nonneg_left hψ_sub hη_nn
  have heq : η⁻¹ * (a * (ψ x - c) + b * (ψ y - c) - a * b * (m / 2 * ‖x - y‖ ^ 2)) =
      a * (η⁻¹ * (ψ x - c)) + b * (η⁻¹ * (ψ y - c)) -
        a * b * (η⁻¹ * m / 2 * ‖x - y‖ ^ 2) := by
    ring
  rw [heq] at hreg
  simp only [ftrlObj_apply]
  linarith

/-- Continuity of `ftrlObj ψ c η ℓ t` on `M` from continuity of `ψ` and each `ℓ s` (`s < t`) on
`M`. -/
theorem continuousOn_ftrlObj {E : Type*} [TopologicalSpace E]
    {M : Set E} {ψ : E → ℝ} (c η : ℝ) {ℓ : ℕ → E → ℝ} {t : ℕ}
    (hψ : ContinuousOn ψ M) (hℓ : ∀ s < t, ContinuousOn (ℓ s) M) :
    ContinuousOn (ftrlObj ψ c η ℓ t) M := by
  rw [ftrlObj_def]
  exact (continuousOn_const.mul (hψ.sub continuousOn_const)).add (continuousOn_range_sum hℓ)

end Objective

/-! ### Derivative-free strong-convexity growth and one-step FTRL stability -/

section GrowthAndStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Derivative-free quadratic growth at a constrained minimizer**: if `f` is `m`-strongly convex
on `M` and `xStar ∈ M` minimizes `f` on `M`, then `f xStar + m / 2 * ‖x - xStar‖ ^ 2 ≤ f x` for
every `x ∈ M`, proved via directional convex combinations `(1 - a) • xStar + a • x` as `a → 0⁺`
without differentiability. -/
theorem le_of_isMinOn_strongConvexOn {M : Set E} {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn M m f) {xStar x : E} (hxStar : xStar ∈ M) (hmin : IsMinOn f M xStar)
    (hx : x ∈ M) :
    f xStar + m / 2 * ‖x - xStar‖ ^ 2 ≤ f x := by
  have hev : ∀ᶠ a : ℝ in 𝓝[>] 0, (1 - a) * (m / 2 * ‖x - xStar‖ ^ 2) ≤ f x - f xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    have hmem : (1 - a) • xStar + a • x ∈ M :=
      hf.1 hxStar hx (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel 1 a)
    have hmin_a : f xStar ≤ f ((1 - a) • xStar + a • x) := hmin hmem
    have hconv := hf.2 hxStar hx (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel 1 a)
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hconv
    have hmul : a * ((1 - a) * (m / 2 * ‖x - xStar‖ ^ 2)) ≤ a * (f x - f xStar) := by linarith
    exact le_of_mul_le_mul_left hmul ha.1
  have hlim : Tendsto (fun a : ℝ ↦ (1 - a) * (m / 2 * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (m / 2 * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim hev
  simp only [sub_zero, one_mul] at hle
  linarith

/-- **Diameter bound from bounded strongly convex regularizer**: if `ψ` is `m`-strongly convex on
`M` (`0 < m`) and satisfies `c ≤ ψ x` and `ψ x - c ≤ D` for all `x ∈ M`, then
`‖x - y‖ ≤ Real.sqrt (8 * D / m)` for all `x, y ∈ M`. -/
theorem norm_sub_le_of_strongConvexOn_bounded {M : Set E} {m c D : ℝ} {ψ : E → ℝ}
    (hψ : StrongConvexOn M m ψ) (hm : 0 < m)
    (hψ_bdd : ∀ x ∈ M, c ≤ ψ x ∧ ψ x - c ≤ D) {x y : E} (hx : x ∈ M) (hy : y ∈ M) :
    ‖x - y‖ ≤ Real.sqrt (8 * D / m) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ M := hψ.1 hx hy hhalf hhalf hsum
  have hconv := hψ.2 hx hy hhalf hhalf hsum
  simp only [smul_eq_mul] at hconv
  have hc_mid : c ≤ ψ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := (hψ_bdd _ hmid).1
  have hx_bd : ψ x - c ≤ D := (hψ_bdd x hx).2
  have hy_bd : ψ y - c ≤ D := (hψ_bdd y hy).2
  have hmul : m / 8 * ‖x - y‖ ^ 2 ≤ D := by linarith
  have hsq : ‖x - y‖ ^ 2 ≤ 8 * D / m := by
    rw [le_div_iff₀ hm]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **One-step FTRL inequality**: if `F` is `σ`-strongly convex on `M` (`0 < σ`), `x₁ ∈ M`
minimizes `F` on `M`, and `ℓ` is `L`-Lipschitz on `M`, then for every `x₂ ∈ M` (without requiring
differentiability or that `x₂` minimizes `F + ℓ`),
`(F x₁ + ℓ x₁) - (F x₂ + ℓ x₂) ≤ L ^ 2 / (2 * σ)`. -/
theorem ftrl_one_step_le {M : Set E} {σ L : ℝ} {F ℓ : E → ℝ} {x₁ x₂ : E}
    (hF : StrongConvexOn M σ F) (hσ : 0 < σ)
    (hLip : ∀ x ∈ M, ∀ y ∈ M, |ℓ x - ℓ y| ≤ L * ‖x - y‖)
    (hx₁ : x₁ ∈ M) (hmin₁ : IsMinOn F M x₁) (hx₂ : x₂ ∈ M) :
    (F x₁ + ℓ x₁) - (F x₂ + ℓ x₂) ≤ L ^ 2 / (2 * σ) := by
  have hgrowth := le_of_isMinOn_strongConvexOn hF hx₁ hmin₁ hx₂
  have hℓ_le : ℓ x₁ - ℓ x₂ ≤ L * ‖x₂ - x₁‖ := by
    have habs := (abs_le.mp (hLip x₁ hx₁ x₂ hx₂)).2
    rwa [norm_sub_rev] at habs
  have hsq : 0 ≤ (L - σ * ‖x₂ - x₁‖) ^ 2 / (2 * σ) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : L ^ 2 / (2 * σ) - (L * ‖x₂ - x₁‖ - σ / 2 * ‖x₂ - x₁‖ ^ 2) =
      (L - σ * ‖x₂ - x₁‖) ^ 2 / (2 * σ) := by
    field_simp [hσ.ne']
    ring
  linarith

/-- **FTRL iterate stability**: if `F` is `σ`-strongly convex on `M` (`0 < σ`), `ℓ` is convex and
`L`-Lipschitz on `M` (`0 ≤ L`), `x₁ ∈ M` minimizes `F` on `M`, and `x₂ ∈ M` minimizes `F + ℓ` on
`M`, then `‖x₁ - x₂‖ ≤ L / σ`. -/
theorem norm_sub_le_of_isMinOn_strongConvexOn {M : Set E} {σ L : ℝ} {F ℓ : E → ℝ} {x₁ x₂ : E}
    (hF : StrongConvexOn M σ F) (hσ : 0 < σ) (hℓ : ConvexOn ℝ M ℓ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ M, ∀ y ∈ M, |ℓ x - ℓ y| ≤ L * ‖x - y‖)
    (hx₁ : x₁ ∈ M) (hmin₁ : IsMinOn F M x₁)
    (hx₂ : x₂ ∈ M) (hmin₂ : IsMinOn (fun x ↦ F x + ℓ x) M x₂) :
    ‖x₁ - x₂‖ ≤ L / σ := by
  have hFℓ : StrongConvexOn M σ (fun x ↦ F x + ℓ x) := by
    refine ⟨hF.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hF.2 hx hy ha hb hab
    have h2 := hℓ.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    linarith
  have h1 := le_of_isMinOn_strongConvexOn hF hx₁ hmin₁ hx₂
  have h2 := le_of_isMinOn_strongConvexOn hFℓ hx₂ hmin₂ hx₁
  have hℓ_le : ℓ x₁ - ℓ x₂ ≤ L * ‖x₁ - x₂‖ := (abs_le.mp (hLip x₁ hx₁ x₂ hx₂)).2
  rw [norm_sub_rev x₂ x₁] at h1
  have hmul : σ * ‖x₁ - x₂‖ ^ 2 ≤ L * ‖x₁ - x₂‖ := by linarith
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
  · rw [← h0]
    exact div_nonneg hL hσ.le
  · have hdiv : σ * ‖x₁ - x₂‖ ≤ L := by
      have hmul' : (σ * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ ≤ L * ‖x₁ - x₂‖ := by
        calc
          (σ * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ = σ * ‖x₁ - x₂‖ ^ 2 := by ring
          _ ≤ L * ‖x₁ - x₂‖ := hmul
      exact le_of_mul_le_mul_right hmul' hpos
    exact (le_div_iff₀ hσ).mpr (by linarith)

end GrowthAndStability

/-! ### General and square-root FTRL regret bounds -/

section RegretBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **0-based FTRL regret bound**: for `0 < T`, `0 < m`, `m`-strongly convex regularizer `ψ` with
`∀ x ∈ M, c ≤ ψ x`, antitone positive step sizes `η`, convex `L`-Lipschitz losses `ℓ t`, and
iterates `μ t ∈ M` minimizing `ftrlObj ψ c (η t) ℓ t` for `t < T`, every comparator `u ∈ M`
satisfies
`∑ t ∈ range T, (ℓ t (μ t) - ℓ t u) ≤ (η (T - 1))⁻¹ * (ψ u - c) + L ^ 2 / (2 * m) * ∑ t < T, η t`.
-/
theorem ftrl_regret_le {M : Set E} {ψ : E → ℝ} {c m L : ℝ} {η : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {μ : ℕ → E} {T : ℕ}
    (hT : 0 < T) (hm : 0 < m) (hψ_sc : StrongConvexOn M m ψ) (hψ_ge : ∀ x ∈ M, c ≤ ψ x)
    (hη_pos : ∀ t < T, 0 < η t) (hη_anti : ∀ t, t + 1 < T → η (t + 1) ≤ η t)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ M (ℓ t))
    (hℓ_lip : ∀ t < T, ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ L * ‖x - y‖)
    (hμ_mem : ∀ t < T, μ t ∈ M)
    (hμ_min : ∀ t < T, IsMinOn (ftrlObj ψ c (η t) ℓ t) M (μ t))
    {u : E} (hu : u ∈ M) :
    ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) ≤
      (η (T - 1))⁻¹ * (ψ u - c) + L ^ 2 / (2 * m) * ∑ t ∈ Finset.range T, η t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  let F : ℕ → E → ℝ := fun t x ↦ ftrlObj ψ c (η t) ℓ t x
  have hstep : ∀ t ∈ Finset.range k,
      ℓ t (μ t) + (F t (μ t) - F (t + 1) (μ (t + 1))) ≤ L ^ 2 / (2 * m) * η t := by
    intro t ht
    have ht_lt : t < k := Finset.mem_range.mp ht
    have ht_T : t < k + 1 := Nat.lt_succ_of_lt ht_lt
    have ht1_T : t + 1 < k + 1 := Nat.succ_lt_succ ht_lt
    have hηt : 0 < η t := hη_pos t ht_T
    have hF_sc : StrongConvexOn M ((η t)⁻¹ * m) (F t) :=
      strongConvexOn_ftrlObj hψ_sc hηt fun s hs ↦ hℓ_conv s (hs.trans ht_T)
    have hone := ftrl_one_step_le hF_sc (mul_pos (inv_pos.mpr hηt) hm) (hℓ_lip t ht_T)
      (hμ_mem t ht_T) (hμ_min t ht_T) (hμ_mem (t + 1) ht1_T)
    have hmono := ftrlObj_add_loss_le_of_antitone (ℓ := ℓ) (t := t)
      (hψ_ge _ (hμ_mem (t + 1) ht1_T)) (hη_pos (t + 1) ht1_T) (hη_anti t ht1_T)
    have hrate : L ^ 2 / (2 * ((η t)⁻¹ * m)) = L ^ 2 / (2 * m) * η t := by
      field_simp [hηt.ne', hm.ne']
    change F t (μ t) + ℓ t (μ t) - (F t (μ (t + 1)) + ℓ t (μ (t + 1))) ≤ _ at hone
    change F t (μ (t + 1)) + ℓ t (μ (t + 1)) ≤ F (t + 1) (μ (t + 1)) at hmono
    linarith
  have hsum_k :
      ∑ t ∈ Finset.range k, ℓ t (μ t) + (F 0 (μ 0) - F k (μ k)) ≤
        L ^ 2 / (2 * m) * ∑ t ∈ Finset.range k, η t := by
    have h1 := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t ↦ F t (μ t)) k, ← Finset.mul_sum]
      at h1
    exact h1
  have hk_T : k < k + 1 := Nat.lt_succ_self k
  have hηk : 0 < η k := hη_pos k hk_T
  have hFk_sc : StrongConvexOn M ((η k)⁻¹ * m) (F k) :=
    strongConvexOn_ftrlObj hψ_sc hηk fun s hs ↦ hℓ_conv s (hs.trans hk_T)
  have hlast := ftrl_one_step_le hFk_sc (mul_pos (inv_pos.mpr hηk) hm) (hℓ_lip k hk_T)
    (hμ_mem k hk_T) (hμ_min k hk_T) hu
  have hrate_k : L ^ 2 / (2 * ((η k)⁻¹ * m)) = L ^ 2 / (2 * m) * η k := by
    field_simp [hηk.ne', hm.ne']
  have hF0_nn : 0 ≤ F 0 (μ 0) := by
    simp only [F, ftrlObj_zero]
    exact mul_nonneg (inv_nonneg.mpr (hη_pos 0 (Nat.succ_pos k)).le)
      (sub_nonneg.mpr (hψ_ge _ (hμ_mem 0 (Nat.succ_pos k))))
  have hFu_eq : F k u + ℓ k u = (η k)⁻¹ * (ψ u - c) + ∑ t ∈ Finset.range (k + 1), ℓ t u := by
    simp only [F, ftrlObj_apply, Finset.sum_range_succ]
    ring
  have hsub : k.succ - 1 = k := Nat.succ_sub_one k
  rw [hsub, Finset.sum_sub_distrib, Finset.sum_range_succ (fun t ↦ ℓ t (μ t)),
    Finset.sum_range_succ (fun t ↦ η t)]
  change F k (μ k) + ℓ k (μ k) - (F k u + ℓ k u) ≤ _ at hlast
  linarith

/-- **Shifted FTRL regret bound**: for `0 < T`, arbitrary `μ 0`, and `μ t ∈ M`
minimizing `ftrlObj ψ c (η (t - 1)) ℓ t` for `t ∈ Finset.Icc 1 T`, under antitone positive step
sizes `η`, `∀ x ∈ M, c ≤ ψ x`, and convex `L`-Lipschitz losses `ℓ t`, every `u ∈ M` satisfies
`∑ t ∈ range T, (ℓ t (μ t) - ℓ t u) ≤`
`(ℓ 0 (μ 0) - ℓ 0 (μ 1)) + (η (T - 1))⁻¹ * (ψ u - c) + L ^ 2 / (2 * m) * ∑ t ∈ Ico 1 T, η (t - 1)`.
-/
theorem ftrl_regret_shifted_le {M : Set E} {ψ : E → ℝ} {c m L : ℝ} {η : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {μ : ℕ → E} {T : ℕ}
    (hT : 0 < T) (hm : 0 < m) (hψ_sc : StrongConvexOn M m ψ) (hψ_ge : ∀ x ∈ M, c ≤ ψ x)
    (hη_pos : ∀ t < T, 0 < η t) (hη_anti : ∀ t, t + 1 < T → η (t + 1) ≤ η t)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ M (ℓ t))
    (hℓ_lip : ∀ t < T, ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ L * ‖x - y‖)
    (hμ_mem : ∀ t ∈ Finset.Icc 1 T, μ t ∈ M)
    (hμ_min : ∀ t ∈ Finset.Icc 1 T, IsMinOn (ftrlObj ψ c (η (t - 1)) ℓ t) M (μ t))
    {u : E} (hu : u ∈ M) :
    ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) ≤
      (ℓ 0 (μ 0) - ℓ 0 (μ 1)) + (η (T - 1))⁻¹ * (ψ u - c) +
        L ^ 2 / (2 * m) * ∑ t ∈ Finset.Ico 1 T, η (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  let G : ℕ → E → ℝ := fun s x ↦ ftrlObj ψ c (η s) ℓ (s + 1) x
  have hstep : ∀ s ∈ Finset.range k,
      ℓ (s + 1) (μ (s + 1)) + (G s (μ (s + 1)) - G (s + 1) (μ (s + 2))) ≤
        L ^ 2 / (2 * m) * η s := by
    intro s hs
    have hs_lt : s < k := Finset.mem_range.mp hs
    have hs_T : s < k + 1 := Nat.lt_succ_of_lt hs_lt
    have hs1_T : s + 1 < k + 1 := Nat.succ_lt_succ hs_lt
    have hs1_mem : s + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs2_mem : s + 2 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hηs : 0 < η s := hη_pos s hs_T
    have hGs_sc : StrongConvexOn M ((η s)⁻¹ * m) (G s) :=
      strongConvexOn_ftrlObj hψ_sc hηs fun r hr ↦ hℓ_conv r (by omega)
    have hmin_s : IsMinOn (G s) M (μ (s + 1)) := by
      simpa only [G, Nat.add_sub_cancel] using hμ_min (s + 1) hs1_mem
    have hone := ftrl_one_step_le hGs_sc (mul_pos (inv_pos.mpr hηs) hm) (hℓ_lip (s + 1) hs1_T)
      (hμ_mem (s + 1) hs1_mem) hmin_s (hμ_mem (s + 2) hs2_mem)
    have hmono := ftrlObj_add_loss_le_of_antitone (ℓ := ℓ) (t := s + 1)
      (hψ_ge _ (hμ_mem (s + 2) hs2_mem)) (hη_pos (s + 1) hs1_T) (hη_anti s hs1_T)
    have hrate : L ^ 2 / (2 * ((η s)⁻¹ * m)) = L ^ 2 / (2 * m) * η s := by
      field_simp [hηs.ne', hm.ne']
    change G s (μ (s + 1)) + ℓ (s + 1) (μ (s + 1)) -
      (G s (μ (s + 2)) + ℓ (s + 1) (μ (s + 2))) ≤ _ at hone
    change G s (μ (s + 2)) + ℓ (s + 1) (μ (s + 2)) ≤ G (s + 1) (μ (s + 2)) at hmono
    linarith
  have hsum_k :
      ∑ s ∈ Finset.range k, ℓ (s + 1) (μ (s + 1)) + (G 0 (μ 1) - G k (μ (k + 1))) ≤
        L ^ 2 / (2 * m) * ∑ s ∈ Finset.range k, η s := by
    have h1 := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun s ↦ G s (μ (s + 1))) k,
      ← Finset.mul_sum] at h1
    exact h1
  have h1_mem : 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩
  have hk1_mem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩
  have hG0_ge : ℓ 0 (μ 1) ≤ G 0 (μ 1) := by
    have hreg : 0 ≤ (η 0)⁻¹ * (ψ (μ 1) - c) :=
      mul_nonneg (inv_nonneg.mpr (hη_pos 0 (Nat.succ_pos k)).le)
        (sub_nonneg.mpr (hψ_ge _ (hμ_mem 1 h1_mem)))
    simp only [G, ftrlObj_apply, zero_add, Finset.range_one, Finset.sum_singleton]
    linarith
  have hGk_le : G k (μ (k + 1)) ≤ (η k)⁻¹ * (ψ u - c) + ∑ t ∈ Finset.range (k + 1), ℓ t u := by
    have hmin_k : IsMinOn (G k) M (μ (k + 1)) := by
      simpa only [G, Nat.add_sub_cancel] using hμ_min (k + 1) hk1_mem
    have hle : G k (μ (k + 1)) ≤ G k u := hmin_k hu
    simpa only [G, ftrlObj_apply] using hle
  have hIco : ∑ t ∈ Finset.Ico 1 (k + 1), η (t - 1) = ∑ s ∈ Finset.range k, η s := by
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Ico] at ht₁ ht₂; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨s + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s 1⟩
    · intro _ _; rfl
  have hsub : k.succ - 1 = k := Nat.succ_sub_one k
  rw [hsub, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t ↦ ℓ t (μ t)) k, hIco]
  linarith

/-- Square-root FTRL step-size schedule `α * √m / (L * √(t + 1))`. -/
@[expose]
noncomputable def ftrlSqrtStep (α m L : ℝ) (t : ℕ) : ℝ :=
  α * Real.sqrt m / (L * Real.sqrt ((t : ℝ) + 1))

/-- Definitional equality for `Optimization.ftrlSqrtStep`. -/
theorem ftrlSqrtStep_def (α m L : ℝ) :
    ftrlSqrtStep α m L = fun t : ℕ ↦ α * Real.sqrt m / (L * Real.sqrt ((t : ℝ) + 1)) :=
  rfl

/-- Evaluation formula for `Optimization.ftrlSqrtStep`. -/
@[simp, grind =]
theorem ftrlSqrtStep_apply (α m L : ℝ) (t : ℕ) :
    ftrlSqrtStep α m L t = α * Real.sqrt m / (L * Real.sqrt ((t : ℝ) + 1)) :=
  rfl

/-- Strict positivity of `Optimization.ftrlSqrtStep` for `0 < α`, `0 < m`, `0 < L`. -/
theorem ftrlSqrtStep_pos {α m L : ℝ} (hα : 0 < α) (hm : 0 < m) (hL : 0 < L) (t : ℕ) :
    0 < ftrlSqrtStep α m L t := by
  rw [ftrlSqrtStep_apply]
  have hrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hrt_t : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Antitonicity of `Optimization.ftrlSqrtStep` for `0 ≤ α` and `0 < L`. -/
theorem ftrlSqrtStep_antitone {α : ℝ} (m : ℝ) {L : ℝ} (hα : 0 ≤ α) (hL : 0 < L) :
    Antitone (ftrlSqrtStep α m L) := by
  intro s t hst
  simp only [ftrlSqrtStep_apply]
  have hle : (s : ℝ) + 1 ≤ (t : ℝ) + 1 := by
    have : (s : ℝ) ≤ t := Nat.cast_le.mpr hst
    linarith
  have hsqrt_le : Real.sqrt ((s : ℝ) + 1) ≤ Real.sqrt ((t : ℝ) + 1) := Real.sqrt_le_sqrt hle
  have hden_pos : 0 < L * Real.sqrt ((s : ℝ) + 1) :=
    mul_pos hL (Real.sqrt_pos.mpr (by positivity))
  have hden_le : L * Real.sqrt ((s : ℝ) + 1) ≤ L * Real.sqrt ((t : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hsqrt_le hL.le
  exact div_le_div_of_nonneg_left (mul_nonneg hα (Real.sqrt_nonneg m)) hden_pos hden_le

private lemma sum_ftrlSqrtStep_le {α m L : ℝ} (hα : 0 < α) (hm : 0 < m) (hL : 0 < L) (T : ℕ) :
    ∑ t ∈ Finset.range T, ftrlSqrtStep α m L t ≤
      (α * Real.sqrt m / L) * (2 * Real.sqrt (T : ℝ)) := by
  have heq : ∑ t ∈ Finset.range T, ftrlSqrtStep α m L t =
      (α * Real.sqrt m / L) * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ftrlSqrtStep_apply, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    ring
  rw [heq]
  have hsum := sum_add_one_rpow_neg_le (c := 1 / 2) (by norm_num) (by norm_num) T
  have hpow : (T : ℝ) ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2 : ℝ) = 2 * Real.sqrt (T : ℝ) := by
    have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h12, ← Real.sqrt_eq_rpow]
    ring
  rw [hpow] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma ftrlSqrtStep_pred_inv {α m L : ℝ} {T : ℕ} (hT : 0 < T) :
    (ftrlSqrtStep α m L (T - 1))⁻¹ = L * Real.sqrt (T : ℝ) / (α * Real.sqrt m) := by
  have hT_eq : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by
    have : T - 1 + 1 = T := Nat.sub_add_cancel hT
    exact_mod_cast this
  rw [ftrlSqrtStep_apply, hT_eq, inv_div]

private lemma ftrlSqrtStep_rate_mul {α m L : ℝ} (hm : 0 < m) (hL : 0 < L) (T : ℕ) :
    L ^ 2 / (2 * m) * ((α * Real.sqrt m / L) * (2 * Real.sqrt (T : ℝ))) =
      α * L / Real.sqrt m * Real.sqrt (T : ℝ) := by
  have hmsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hrt_m : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  field_simp [hm.ne', hL.ne', hrt_m]
  rw [sq, mul_assoc, hmsq]
  ring

/-- **Explicit $O(\sqrt{T})$ 0-based FTRL regret bound**: with step sizes
`η t = ftrlSqrtStep α m L t` (`0 < α, 0 < m, 0 < L`), every comparator `u ∈ M` satisfies
`∑ t ∈ range T, (ℓ t (μ t) - ℓ t u) ≤ (L * (ψ u - c) / (α * √m) + α * L / √m) * √T`. -/
theorem ftrl_regret_sqrt_le {M : Set E} {ψ : E → ℝ} {c α m L : ℝ} {ℓ : ℕ → E → ℝ}
    {μ : ℕ → E} {T : ℕ}
    (hT : 0 < T) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_ge : ∀ x ∈ M, c ≤ ψ x)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ M (ℓ t))
    (hℓ_lip : ∀ t < T, ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ L * ‖x - y‖)
    (hμ_mem : ∀ t < T, μ t ∈ M)
    (hμ_min : ∀ t < T, IsMinOn (ftrlObj ψ c (ftrlSqrtStep α m L t) ℓ t) M (μ t))
    {u : E} (hu : u ∈ M) :
    ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) ≤
      (L * (ψ u - c) / (α * Real.sqrt m) + α * L / Real.sqrt m) * Real.sqrt (T : ℝ) := by
  have hreg := ftrl_regret_le hT hm hψ_sc hψ_ge
    (fun t _ ↦ ftrlSqrtStep_pos hα hm hL t)
    (fun t _ ↦ ftrlSqrtStep_antitone m hα.le hL (Nat.le_succ t))
    hℓ_conv hℓ_lip hμ_mem hμ_min hu
  have hsum := sum_ftrlSqrtStep_le hα hm hL T
  have hterm1 : (ftrlSqrtStep α m L (T - 1))⁻¹ * (ψ u - c) =
      L * (ψ u - c) / (α * Real.sqrt m) * Real.sqrt (T : ℝ) := by
    rw [ftrlSqrtStep_pred_inv hT]
    ring
  have hterm2 : L ^ 2 / (2 * m) * ∑ t ∈ Finset.range T, ftrlSqrtStep α m L t ≤
      α * L / Real.sqrt m * Real.sqrt (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ L ^ 2 / (2 * m))
    exact hmul.trans_eq (ftrlSqrtStep_rate_mul hm hL T)
  linarith

/-- Uniform-$D$ $O(\sqrt{T})$ 0-based FTRL regret bound when `ψ u - c ≤ D`. -/
theorem ftrl_regret_sqrt_le_of_le {M : Set E} {ψ : E → ℝ} {c D α m L : ℝ} {ℓ : ℕ → E → ℝ}
    {μ : ℕ → E} {T : ℕ}
    (hT : 0 < T) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_ge : ∀ x ∈ M, c ≤ ψ x)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ M (ℓ t))
    (hℓ_lip : ∀ t < T, ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ L * ‖x - y‖)
    (hμ_mem : ∀ t < T, μ t ∈ M)
    (hμ_min : ∀ t < T, IsMinOn (ftrlObj ψ c (ftrlSqrtStep α m L t) ℓ t) M (μ t))
    {u : E} (hu : u ∈ M) (hD : ψ u - c ≤ D) :
    ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) ≤
      (L * D / (α * Real.sqrt m) + α * L / Real.sqrt m) * Real.sqrt (T : ℝ) := by
  have hbase := ftrl_regret_sqrt_le hT hα hm hL hψ_sc hψ_ge hℓ_conv hℓ_lip hμ_mem hμ_min hu
  have hfac : 0 ≤ L * Real.sqrt (T : ℝ) / (α * Real.sqrt m) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hD hfac
  have heq1 : L * Real.sqrt (T : ℝ) / (α * Real.sqrt m) * (ψ u - c) =
      L * (ψ u - c) / (α * Real.sqrt m) * Real.sqrt (T : ℝ) := by ring
  have heq2 : L * Real.sqrt (T : ℝ) / (α * Real.sqrt m) * D =
      L * D / (α * Real.sqrt m) * Real.sqrt (T : ℝ) := by ring
  linarith

/-- **Explicit $O(\sqrt{T})$ shifted FTRL regret bound**: for `0 < T`, arbitrary
`μ 0 ∈ M`, and `μ t ∈ M` minimizing `ftrlObj ψ c (ftrlSqrtStep α m L (t - 1)) ℓ t` for
`t ∈ Finset.Icc 1 T`, under uniform regularizer bounds `∀ x ∈ M, c ≤ ψ x ∧ ψ x - c ≤ D`, every
`u ∈ M` satisfies
`∑ t ∈ range T, (ℓ t (μ t) - ℓ t u) ≤ L * √(8 * D / m) + (L * D / (α * √m) + α * L / √m) * √T`.
-/
theorem ftrl_regret_shifted_sqrt_le {M : Set E} {ψ : E → ℝ} {c D α m L : ℝ} {ℓ : ℕ → E → ℝ}
    {μ : ℕ → E} {T : ℕ}
    (hT : 0 < T) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_bdd : ∀ x ∈ M, c ≤ ψ x ∧ ψ x - c ≤ D)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ M (ℓ t))
    (hℓ_lip : ∀ t < T, ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ L * ‖x - y‖)
    (hμ0 : μ 0 ∈ M) (hμ_mem : ∀ t ∈ Finset.Icc 1 T, μ t ∈ M)
    (hμ_min : ∀ t ∈ Finset.Icc 1 T,
      IsMinOn (ftrlObj ψ c (ftrlSqrtStep α m L (t - 1)) ℓ t) M (μ t))
    {u : E} (hu : u ∈ M) :
    ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) ≤
      L * Real.sqrt (8 * D / m) +
        (L * D / (α * Real.sqrt m) + α * L / Real.sqrt m) * Real.sqrt (T : ℝ) := by
  have hreg := ftrl_regret_shifted_le hT hm hψ_sc (fun x hx ↦ (hψ_bdd x hx).1)
    (fun t _ ↦ ftrlSqrtStep_pos hα hm hL t)
    (fun t _ ↦ ftrlSqrtStep_antitone m hα.le hL (Nat.le_succ t))
    hℓ_conv hℓ_lip hμ_mem hμ_min hu
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hdiam := norm_sub_le_of_strongConvexOn_bounded hψ_sc hm hψ_bdd hμ0 (hμ_mem 1 h1_mem)
  have hinit : ℓ 0 (μ 0) - ℓ 0 (μ 1) ≤ L * Real.sqrt (8 * D / m) :=
    ((abs_le.mp (hℓ_lip 0 hT (μ 0) hμ0 (μ 1) (hμ_mem 1 h1_mem))).2).trans
      (mul_le_mul_of_nonneg_left hdiam hL.le)
  have hterm1 : (ftrlSqrtStep α m L (T - 1))⁻¹ * (ψ u - c) ≤
      L * D / (α * Real.sqrt m) * Real.sqrt (T : ℝ) := by
    rw [ftrlSqrtStep_pred_inv hT]
    have hmul := mul_le_mul_of_nonneg_left (hψ_bdd u hu).2
      (by positivity : 0 ≤ L * Real.sqrt (T : ℝ) / (α * Real.sqrt m))
    exact hmul.trans_eq (by ring)
  have hIco_le : ∑ t ∈ Finset.Ico 1 T, ftrlSqrtStep α m L (t - 1) ≤
      ∑ s ∈ Finset.range T, ftrlSqrtStep α m L s := by
    have hIco_eq : ∑ t ∈ Finset.Ico 1 T, ftrlSqrtStep α m L (t - 1) =
        ∑ s ∈ Finset.range (T - 1), ftrlSqrtStep α m L s := by
      refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Ico] at ht₁ ht₂; omega
      · intro s hs; rw [Finset.mem_range] at hs
        refine ⟨s + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s 1⟩
      · intro t _; rfl
    rw [hIco_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le T 1))
      (fun s _ _ ↦ (ftrlSqrtStep_pos hα hm hL s).le)
  have hterm2 : L ^ 2 / (2 * m) * ∑ t ∈ Finset.Ico 1 T, ftrlSqrtStep α m L (t - 1) ≤
      α * L / Real.sqrt m * Real.sqrt (T : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (hIco_le.trans (sum_ftrlSqrtStep_le hα hm hL T)) (by positivity : 0 ≤ L ^ 2 / (2 * m))
    exact h1.trans_eq (ftrlSqrtStep_rate_mul hm hL T)
  linarith

end RegretBounds

/-! ### Saddle-point duality gap, regret bound, and convergence -/

section SaddlePoint

/-- Primal-dual saddle-point duality gap of `(x, y)` for `J : E₁ → E₂ → ℝ` over `M × Θ`:
`sup_{v ∈ Θ} J x v - inf_{u ∈ M} J u y`. -/
@[expose]
noncomputable def saddlePointDualityGap {E₁ E₂ : Type*} (M : Set E₁) (Θ : Set E₂)
    (J : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ :=
  sSup ((fun v ↦ J x v) '' Θ) - sInf ((fun u ↦ J u y) '' M)

/-- Definitional equality for `Optimization.saddlePointDualityGap`. -/
theorem saddlePointDualityGap_def {E₁ E₂ : Type*} (M : Set E₁) (Θ : Set E₂)
    (J : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    saddlePointDualityGap M Θ J x y =
      sSup ((fun v ↦ J x v) '' Θ) - sInf ((fun u ↦ J u y) '' M) :=
  rfl

/-- Evaluation formula for `Optimization.saddlePointDualityGap`. -/
@[simp, grind =]
theorem saddlePointDualityGap_apply {E₁ E₂ : Type*} (M : Set E₁) (Θ : Set E₂)
    (J : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    saddlePointDualityGap M Θ J x y =
      sSup ((fun v ↦ J x v) '' Θ) - sInf ((fun u ↦ J u y) '' M) :=
  rfl

/-- Whenever `μ' ∈ M` minimizes `u ↦ J u y` over `M`, `saddlePointDualityGap M Θ J x y` equals
`sSup ((fun v ↦ J x v) '' Θ) - J μ' y`. -/
theorem saddlePointDualityGap_eq_sub_of_isMinOn {E₁ E₂ : Type*} {M : Set E₁} {Θ : Set E₂}
    {J : E₁ → E₂ → ℝ} {x μ' : E₁} {y : E₂}
    (hμ' : μ' ∈ M) (hmin : IsMinOn (fun u ↦ J u y) M μ') :
    saddlePointDualityGap M Θ J x y = sSup ((fun v ↦ J x v) '' Θ) - J μ' y := by
  have hinf : sInf ((fun u ↦ J u y) '' M) = J μ' y := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨J μ' y, ?_⟩ ⟨μ', hμ', rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hmin hu
    · refine le_csInf (Set.Nonempty.image _ ⟨μ', hμ'⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hmin hu
  rw [saddlePointDualityGap_def, hinf]

/-- Nonnegativity of `Optimization.saddlePointDualityGap` for feasible `(x, y) ∈ M × Θ` under
slice boundedness. -/
theorem saddlePointDualityGap_nonneg {E₁ E₂ : Type*} {M : Set E₁} {Θ : Set E₂}
    {J : E₁ → E₂ → ℝ} {x : E₁} {y : E₂} (hx : x ∈ M) (hy : y ∈ Θ)
    (hbdd_below : BddBelow ((fun u ↦ J u y) '' M))
    (hbdd_above : BddAbove ((fun v ↦ J x v) '' Θ)) :
    0 ≤ saddlePointDualityGap M Θ J x y := by
  rw [saddlePointDualityGap_def]
  have h1 : sInf ((fun u ↦ J u y) '' M) ≤ J x y := csInf_le hbdd_below ⟨x, hx, rfl⟩
  have h2 : J x y ≤ sSup ((fun v ↦ J x v) '' Θ) := le_csSup hbdd_above ⟨y, hy, rfl⟩
  linarith

/-- Sandwich link between `GameTheory.maximinValue`, `GameTheory.minimaxValue`, and
`Optimization.saddlePointDualityGap` for feasible `(x, y) ∈ M × Θ`. -/
theorem minimaxValue_sub_maximinValue_le_saddlePointDualityGap {E₁ E₂ : Type*}
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {x : E₁} {y : E₂}
    (hx : x ∈ M) (hy : y ∈ Θ)
    (hbdd_below : ∀ v ∈ Θ, BddBelow ((fun u ↦ J u v) '' M))
    (hbdd_above : ∀ u ∈ M, BddAbove ((fun v ↦ J u v) '' Θ)) :
    GameTheory.minimaxValue M Θ J - GameTheory.maximinValue M Θ J ≤
      saddlePointDualityGap M Θ J x y := by
  have hminimax : GameTheory.minimaxValue M Θ J ≤ sSup ((fun v ↦ J x v) '' Θ) := by
    rw [GameTheory.minimaxValue_def]
    refine csInf_le ⟨sInf ((fun u ↦ J u y) '' M), ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le (hbdd_below y hy) ⟨u, hu, rfl⟩).trans
      (le_csSup (hbdd_above u hu) ⟨y, hy, rfl⟩)
  have hmaximin : sInf ((fun u ↦ J u y) '' M) ≤ GameTheory.maximinValue M Θ J := by
    rw [GameTheory.maximinValue_def]
    refine le_csSup ⟨sSup ((fun v ↦ J x v) '' Θ), ?_⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (csInf_le (hbdd_below v hv) ⟨x, hx, rfl⟩).trans
      (le_csSup (hbdd_above x hx) ⟨v, hv, rfl⟩)
  rw [saddlePointDualityGap_def]
  linarith

/-- Characterization of feasible saddle points by zero duality gap under slice boundedness. -/
theorem isSaddlePointOn_iff_saddlePointDualityGap_eq_zero {E₁ E₂ : Type*}
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {x : E₁} {y : E₂}
    (hx : x ∈ M) (hy : y ∈ Θ)
    (hbdd_below : BddBelow ((fun u ↦ J u y) '' M))
    (hbdd_above : BddAbove ((fun v ↦ J x v) '' Θ)) :
    IsSaddlePointOn M Θ J x y ↔ saddlePointDualityGap M Θ J x y = 0 := by
  constructor
  · intro hsaddle
    have hsup_le : sSup ((fun v ↦ J x v) '' Θ) ≤ sInf ((fun u ↦ J u y) '' M) := by
      refine csSup_le (Set.Nonempty.image _ ⟨y, hy⟩) ?_
      rintro _ ⟨v, hv, rfl⟩
      refine le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hsaddle u hu v hv
    have hnonneg := saddlePointDualityGap_nonneg hx hy hbdd_below hbdd_above
    rw [saddlePointDualityGap_def] at hnonneg ⊢
    linarith
  · intro hgap u hu v hv
    rw [saddlePointDualityGap_def] at hgap
    have h1 : J x v ≤ sSup ((fun w ↦ J x w) '' Θ) := le_csSup hbdd_above ⟨v, hv, rfl⟩
    have h2 : sInf ((fun w ↦ J w y) '' M) ≤ J u y := csInf_le hbdd_below ⟨u, hu, rfl⟩
    linarith

/-- **Saddle-point regret inequality**: for convex `M` and `Θ`, convex-concave `J` on `M × Θ`,
`0 < T`, feasible iterates `μ t ∈ M`, best responses `θ t ∈ Θ` (`IsMaxOn (J (μ t)) Θ (θ t)`),
time-averaged strategies `μBar = (T : ℝ)⁻¹ • ∑ t < T, μ t` and
`θBar = (T : ℝ)⁻¹ • ∑ t < T, θ t`, best response `μ' ∈ M` minimizing `x ↦ J x θBar` on `M`, and
`BddAbove ((fun y ↦ J μBar y) '' Θ)`, the primal-dual gap is nonnegative and bounded by the average
regret against `μ'`:
`0 ≤ sSup ((fun y ↦ J μBar y) '' Θ) - J μ' θBar ≤ (∑ t < T, (J (μ t) (θ t) - J μ' (θ t))) / T`.
-/
theorem saddlePoint_dualityGap_le_regret_div {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ}
    (hM : Convex ℝ M) (hΘ : Convex ℝ Θ)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    {T : ℕ} (hT : 0 < T) {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hμ : ∀ t < T, μ t ∈ M) (hθ_mem : ∀ t < T, θ t ∈ Θ)
    (hθ_max : ∀ t < T, IsMaxOn (J (μ t)) Θ (θ t))
    {μ' : E₁} (hμ' : μ' ∈ M)
    (hμ'_min : IsMinOn (fun x ↦ J x ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t)) M μ')
    (hbdd : BddAbove ((fun y ↦ J ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) y) '' Θ)) :
    let μBar : E₁ := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t
    let θBar : E₂ := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t
    0 ≤ sSup ((fun y ↦ J μBar y) '' Θ) - J μ' θBar ∧
      sSup ((fun y ↦ J μBar y) '' Θ) - J μ' θBar ≤
        (∑ t ∈ Finset.range T, (J (μ t) (θ t) - J μ' (θ t))) / (T : ℝ) := by
  let μBar : E₁ := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t
  let θBar : E₂ := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw_nn : ∀ t ∈ Finset.range T, (0 : ℝ) ≤ (T : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hTr.le
  have hw_sum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hTr.ne']
  have hμBar_eq : μBar = ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • μ t := by
    simp only [μBar, Finset.smul_sum]
  have hθBar_eq : θBar = ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • θ t := by
    simp only [θBar, Finset.smul_sum]
  have hμBar_mem : μBar ∈ M := by
    rw [hμBar_eq]
    exact hM.sum_mem hw_nn hw_sum fun t ht ↦ hμ t (Finset.mem_range.mp ht)
  have hθBar_mem : θBar ∈ Θ := by
    rw [hθBar_eq]
    exact hΘ.sum_mem hw_nn hw_sum fun t ht ↦ hθ_mem t (Finset.mem_range.mp ht)
  have hnonneg : 0 ≤ sSup ((fun y ↦ J μBar y) '' Θ) - J μ' θBar := by
    have h1 : J μ' θBar ≤ J μBar θBar := hμ'_min hμBar_mem
    have h2 : J μBar θBar ≤ sSup ((fun y ↦ J μBar y) '' Θ) :=
      le_csSup hbdd ⟨θBar, hθBar_mem, rfl⟩
    linarith
  have hsup_le : sSup ((fun y ↦ J μBar y) '' Θ) ≤
      (∑ t ∈ Finset.range T, J (μ t) (θ t)) / (T : ℝ) := by
    refine csSup_le (Set.Nonempty.image _ ⟨θBar, hθBar_mem⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hjensen := (hJ_conv y hy).map_sum_le hw_nn hw_sum fun t ht ↦ hμ t (Finset.mem_range.mp ht)
    rw [← hμBar_eq] at hjensen
    have hbr : ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * J (μ t) y ≤
        ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * J (μ t) (θ t) :=
      Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
        (hθ_max t (Finset.mem_range.mp ht) hy) (inv_nonneg.mpr hTr.le)
    have hdiv : ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * J (μ t) (θ t) =
        (∑ t ∈ Finset.range T, J (μ t) (θ t)) / (T : ℝ) := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    simp only [smul_eq_mul] at hjensen
    exact hjensen.trans (hbr.trans_eq hdiv)
  have hinf_ge : (∑ t ∈ Finset.range T, J μ' (θ t)) / (T : ℝ) ≤ J μ' θBar := by
    have hjensen :=
      (hJ_conc μ' hμ').le_map_sum hw_nn hw_sum fun t ht ↦ hθ_mem t (Finset.mem_range.mp ht)
    rw [← hθBar_eq] at hjensen
    have hdiv : ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * J μ' (θ t) =
        (∑ t ∈ Finset.range T, J μ' (θ t)) / (T : ℝ) := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    simp only [smul_eq_mul] at hjensen
    exact hdiv.symm.trans_le hjensen
  refine ⟨hnonneg, ?_⟩
  rw [Finset.sum_sub_distrib, sub_div]
  linarith

private lemma tendsto_const_add_div_sqrt_zero (C₀ C₁ : ℝ) :
    Tendsto (fun T : ℕ ↦ C₀ / (T : ℝ) + C₁ / Real.sqrt (T : ℝ)) atTop (𝓝 0) := by
  have hT_atTop : Tendsto (fun T : ℕ ↦ (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt_atTop : Tendsto (fun T : ℕ ↦ Real.sqrt (T : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (max b 0 ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_gt : max b 0 ^ 2 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have h1 : max b 0 ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (le_max_right b 0) (by positivity)]
      exact hn_gt.le
    exact (le_max_left b 0).trans h1
  have h1 : Tendsto (fun T : ℕ ↦ C₀ / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT_atTop
  have h2 : Tendsto (fun T : ℕ ↦ C₁ / Real.sqrt (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  simpa only [add_zero] using h1.add h2

private lemma tendsto_saddlePoint_dualityGap_zero_of_bound {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {μ : ℕ → E₁} {θ : ℕ → E₂} {C₀ C₁ : ℝ}
    (hM : Convex ℝ M) (hΘ : Convex ℝ Θ)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    (hμ_mem : ∀ t, μ t ∈ M) (hθ_mem : ∀ t, θ t ∈ Θ) (hθ_max : ∀ t, IsMaxOn (J (μ t)) Θ (θ t))
    (hbdd : ∀ T : ℕ, 1 ≤ T →
      BddAbove ((fun y ↦ J ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) y) '' Θ))
    (hmin_bar : ∀ T : ℕ, 1 ≤ T →
      ∃ μ' ∈ M, IsMinOn (fun x ↦ J x ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t)) M μ')
    (hreg_bd : ∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
      ∑ t ∈ Finset.range T, (J (μ t) (θ t) - J u (θ t)) ≤ C₀ + C₁ * Real.sqrt (T : ℝ)) :
    Tendsto (fun T : ℕ ↦ saddlePointDualityGap M Θ J
        ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ T : ℕ in atTop,
      (0 : ℝ) ≤ saddlePointDualityGap M Θ J
        ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t) ∧
      saddlePointDualityGap M Θ J
        ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t) ≤
        C₀ / (T : ℝ) + C₁ / Real.sqrt (T : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    obtain ⟨μ', hμ'_mem, hμ'_min⟩ := hmin_bar T hT
    have hgap_eq := saddlePointDualityGap_eq_sub_of_isMinOn (Θ := Θ)
      (x := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) hμ'_mem hμ'_min
    obtain ⟨h0, hle⟩ := saddlePoint_dualityGap_le_regret_div hM hΘ hJ_conv hJ_conc hT
      (fun t _ ↦ hμ_mem t) (fun t _ ↦ hθ_mem t) (fun t _ ↦ hθ_max t) hμ'_mem hμ'_min (hbdd T hT)
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsqrt_T : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTr.le
    have hrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTr
    have hdiv : (C₀ + C₁ * Real.sqrt (T : ℝ)) / (T : ℝ) =
        C₀ / (T : ℝ) + C₁ / Real.sqrt (T : ℝ) := by
      rw [add_div]
      congr 1
      nth_rw 2 [← hsqrt_T]
      field_simp [hrt_pos.ne']
    rw [← hgap_eq] at h0 hle
    exact ⟨h0, hle.trans ((div_le_div_of_nonneg_right (hreg_bd T hT μ' hμ'_mem) hTr.le).trans_eq
      hdiv)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_add_div_sqrt_zero C₀ C₁) (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- **Saddle-point duality-gap convergence (0-based FTRL)**: when player 0 runs FTRL with step
sizes `ftrlSqrtStep α m L t` against best responses `θ t ∈ Θ` on a convex-concave game `J` with
bounded strongly convex regularizer `∃ B, ∀ x ∈ M, c ≤ ψ x ∧ ψ x - c ≤ B`, the time-averaged
duality gap `saddlePointDualityGap M Θ J (μBar T) (θBar T)` converges to `0` at rate
$O(1/\sqrt{T})$. -/
theorem tendsto_saddlePoint_dualityGap_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {ψ : E₁ → ℝ} {c α m L : ℝ}
    {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hM : Convex ℝ M) (hΘ : Convex ℝ Θ)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    (hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ L * ‖x₁ - x₂‖)
    (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_bdd : ∃ B : ℝ, ∀ x ∈ M, c ≤ ψ x ∧ ψ x - c ≤ B)
    (hμ_mem : ∀ t, μ t ∈ M)
    (hμ_min : ∀ t, IsMinOn (ftrlObj ψ c (ftrlSqrtStep α m L t) (fun s x ↦ J x (θ s)) t) M (μ t))
    (hθ_mem : ∀ t, θ t ∈ Θ) (hθ_max : ∀ t, IsMaxOn (J (μ t)) Θ (θ t))
    (hbdd : ∀ T : ℕ, 1 ≤ T →
      BddAbove ((fun y ↦ J ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) y) '' Θ))
    (hmin_bar : ∀ T : ℕ, 1 ≤ T →
      ∃ μ' ∈ M, IsMinOn (fun x ↦ J x ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t)) M μ') :
    Tendsto (fun T : ℕ ↦ saddlePointDualityGap M Θ J
        ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t))
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hψ_bdd
  refine tendsto_saddlePoint_dualityGap_zero_of_bound
    (C₀ := 0) (C₁ := L * B / (α * Real.sqrt m) + α * L / Real.sqrt m)
    hM hΘ hJ_conv hJ_conc hμ_mem hθ_mem hθ_max hbdd hmin_bar fun T hT u hu ↦ ?_
  simpa only [zero_add] using ftrl_regret_sqrt_le_of_le hT hα hm hL hψ_sc (fun x hx ↦ (hB x hx).1)
    (fun t _ ↦ hJ_conv (θ t) (hθ_mem t)) (fun t _ ↦ hJ_lip (θ t) (hθ_mem t))
    (fun t _ ↦ hμ_mem t) (fun t _ ↦ hμ_min t) hu (hB u hu).2

/-- **Saddle-point duality-gap convergence (shifted FTRL)**: when player 0 initializes
at arbitrary `μ 0 ∈ M` and updates via shifted FTRL with step sizes `ftrlSqrtStep α m L (t - 1)`
for `t ≥ 1` against best responses `θ t ∈ Θ`, the time-averaged duality gap converges to `0` at
rate $O(1/\sqrt{T})$. -/
theorem tendsto_saddlePoint_dualityGap_zero_shifted {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {ψ : E₁ → ℝ} {c α m L : ℝ}
    {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hM : Convex ℝ M) (hΘ : Convex ℝ Θ)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    (hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ L * ‖x₁ - x₂‖)
    (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_bdd : ∃ B : ℝ, ∀ x ∈ M, c ≤ ψ x ∧ ψ x - c ≤ B)
    (hμ_mem : ∀ t, μ t ∈ M)
    (hμ_min : ∀ t : ℕ, 1 ≤ t →
      IsMinOn (ftrlObj ψ c (ftrlSqrtStep α m L (t - 1)) (fun s x ↦ J x (θ s)) t) M (μ t))
    (hθ_mem : ∀ t, θ t ∈ Θ) (hθ_max : ∀ t, IsMaxOn (J (μ t)) Θ (θ t))
    (hbdd : ∀ T : ℕ, 1 ≤ T →
      BddAbove ((fun y ↦ J ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) y) '' Θ))
    (hmin_bar : ∀ T : ℕ, 1 ≤ T →
      ∃ μ' ∈ M, IsMinOn (fun x ↦ J x ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t)) M μ') :
    Tendsto (fun T : ℕ ↦ saddlePointDualityGap M Θ J
        ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t))
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hψ_bdd
  refine tendsto_saddlePoint_dualityGap_zero_of_bound
    (C₀ := L * Real.sqrt (8 * B / m)) (C₁ := L * B / (α * Real.sqrt m) + α * L / Real.sqrt m)
    hM hΘ hJ_conv hJ_conc hμ_mem hθ_mem hθ_max hbdd hmin_bar fun T hT u hu ↦ ?_
  exact ftrl_regret_shifted_sqrt_le hT hα hm hL hψ_sc hB
    (fun t _ ↦ hJ_conv (θ t) (hθ_mem t)) (fun t _ ↦ hJ_lip (θ t) (hθ_mem t))
    (hμ_mem 0) (fun t _ ↦ hμ_mem t) (fun t ht ↦ hμ_min t (Finset.mem_Icc.mp ht).1) hu

private lemma continuousOn_of_lipOn {E : Type*} [NormedAddCommGroup E]
    {M : Set E} {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x₁ ∈ M, ∀ x₂ ∈ M, |f x₁ - f x₂| ≤ L * ‖x₁ - x₂‖) :
    ContinuousOn f M := by
  have hlip : LipschitzOnWith L.toNNReal f M := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ hx₁ x₂ hx₂
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
    exact hLip x₁ hx₁ x₂ hx₂
  exact hlip.continuousOn

private lemma exists_bdd_of_compact_continuousOn {E : Type*} [TopologicalSpace E]
    {M : Set E} {ψ : E → ℝ} (hM_comp : IsCompact M) (hM_ne : M.Nonempty)
    (hψ_cont : ContinuousOn ψ M) :
    let c := sInf (ψ '' M)
    (∃ x₀ ∈ M, IsMinOn ψ M x₀ ∧ ψ x₀ = c) ∧ (∃ B : ℝ, ∀ x ∈ M, c ≤ ψ x ∧ ψ x - c ≤ B) := by
  obtain ⟨x₀, hx₀, hmin⟩ := hM_comp.exists_isMinOn hM_ne hψ_cont
  obtain ⟨x₁, hx₁, hmax⟩ := hM_comp.exists_isMaxOn hM_ne hψ_cont
  have hc : ψ x₀ = sInf (ψ '' M) := by
    refine le_antisymm ?_ ?_
    · exact le_csInf (Set.Nonempty.image _ hM_ne) (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx)
    · exact csInf_le ⟨ψ x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩ ⟨x₀, hx₀, rfl⟩
  refine ⟨⟨x₀, hx₀, hmin, hc⟩, ψ x₁ - ψ x₀, fun x hx ↦ ?_⟩
  rw [← hc]
  exact ⟨hmin hx, sub_le_sub_right (hmax hx) (ψ x₀)⟩

private lemma bdd_and_minimax_of_compact_slices {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ}
    (hM_comp : IsCompact M) (hM_ne : M.Nonempty) (hM_conv : Convex ℝ M)
    (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hL : 0 ≤ L) (hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ L * ‖x₁ - x₂‖)
    (hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ) :
    (∀ y ∈ Θ, BddBelow ((fun x ↦ J x y) '' M)) ∧
      (∀ x ∈ M, BddAbove ((fun y ↦ J x y) '' Θ)) ∧
      (∀ (μ : ℕ → E₁) (θ : ℕ → E₂), (∀ t, μ t ∈ M) → (∀ t, θ t ∈ Θ) → ∀ T : ℕ, 1 ≤ T →
        BddAbove ((fun y ↦ J ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) y) '' Θ) ∧
        ∃ μ' ∈ M, IsMinOn (fun x ↦ J x ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t)) M μ') := by
  have hbdd_below : ∀ y ∈ Θ, BddBelow ((fun x ↦ J x y) '' M) := fun y hy ↦
    (hM_comp.image_of_continuousOn (continuousOn_of_lipOn hL (hJ_lip y hy))).bddBelow
  have hbdd_above : ∀ x ∈ M, BddAbove ((fun y ↦ J x y) '' Θ) := fun x hx ↦
    (hΘ_comp.image_of_continuousOn (hJ_cont_y x hx)).bddAbove
  refine ⟨hbdd_below, hbdd_above, fun μ θ hμ_mem hθ_mem T hT ↦ ?_⟩
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw_nn : ∀ t ∈ Finset.range T, (0 : ℝ) ≤ (T : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hTr.le
  have hw_sum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hTr.ne']
  have hμBar : (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t ∈ M := by
    rw [Finset.smul_sum]; exact hM_conv.sum_mem hw_nn hw_sum fun t _ ↦ hμ_mem t
  have hθBar : (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t ∈ Θ := by
    rw [Finset.smul_sum]; exact hΘ_conv.sum_mem hw_nn hw_sum fun t _ ↦ hθ_mem t
  exact ⟨hbdd_above _ hμBar,
    hM_comp.exists_isMinOn hM_ne (continuousOn_of_lipOn hL (hJ_lip _ hθBar))⟩

/-- **Compact-domain specialization of FTRL saddle-point convergence**: on nonempty compact convex
sets `M ⊆ E₁` and `Θ ⊆ E₂` with continuous strongly convex `ψ` attaining `c := sInf (ψ '' M)`, any
0-based FTRL + best-response trajectory satisfies `Tendsto (fun T ↦ saddlePointDualityGap ...) atTop
(𝓝 0)`, and `GameTheory.maximinValue M Θ J = GameTheory.minimaxValue M Θ J`. -/
theorem tendsto_saddlePoint_dualityGap_zero_of_compact {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {ψ : E₁ → ℝ} {α m L : ℝ}
    {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M)
    (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)
    (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_cont : ContinuousOn ψ M)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ L * ‖x₁ - x₂‖)
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    (hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ)
    (hμ_mem : ∀ t, μ t ∈ M)
    (hμ_min : ∀ t, IsMinOn
      (ftrlObj ψ (sInf (ψ '' M)) (ftrlSqrtStep α m L t) (fun s x ↦ J x (θ s)) t) M (μ t))
    (hθ_mem : ∀ t, θ t ∈ Θ) (hθ_max : ∀ t, IsMaxOn (J (μ t)) Θ (θ t)) :
    (∃ x₀ ∈ M, IsMinOn ψ M x₀ ∧ ψ x₀ = sInf (ψ '' M)) ∧
      Tendsto (fun T : ℕ ↦ saddlePointDualityGap M Θ J
          ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t))
        atTop (𝓝 0) ∧
      GameTheory.maximinValue M Θ J = GameTheory.minimaxValue M Θ J := by
  obtain ⟨hmin_ψ, hψ_bdd⟩ := exists_bdd_of_compact_continuousOn hM_comp hM_ne hψ_cont
  have hΘ_conv : Convex ℝ Θ := (hJ_conc _ hM_ne.some_mem).1
  obtain ⟨hbdd_below, hbdd_above, hbar⟩ := bdd_and_minimax_of_compact_slices
    hM_comp hM_ne hψ_sc.1 hΘ_comp hΘ_conv hL.le hJ_lip hJ_cont_y
  have htend := tendsto_saddlePoint_dualityGap_zero hψ_sc.1 hΘ_conv hJ_conv hJ_conc hJ_lip
    hα hm hL hψ_sc hψ_bdd hμ_mem hμ_min hθ_mem hθ_max
    (fun T hT ↦ (hbar μ θ hμ_mem hθ_mem T hT).1)
    (fun T hT ↦ (hbar μ θ hμ_mem hθ_mem T hT).2)
  have hweak : GameTheory.maximinValue M Θ J ≤ GameTheory.minimaxValue M Θ J :=
    GameTheory.maximinValue_le_minimaxValue hM_ne hΘ_ne hbdd_below hbdd_above
  have hdiff_le : ∀ T : ℕ, 1 ≤ T →
      GameTheory.minimaxValue M Θ J - GameTheory.maximinValue M Θ J ≤
        saddlePointDualityGap M Θ J
          ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t) := by
    intro T hT
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hw_nn : ∀ t ∈ Finset.range T, (0 : ℝ) ≤ (T : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hTr.le
    have hw_sum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hTr.ne']
    have hμBar : (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t ∈ M := by
      rw [Finset.smul_sum]; exact hψ_sc.1.sum_mem hw_nn hw_sum fun t _ ↦ hμ_mem t
    have hθBar : (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t ∈ Θ := by
      rw [Finset.smul_sum]; exact hΘ_conv.sum_mem hw_nn hw_sum fun t _ ↦ hθ_mem t
    exact minimaxValue_sub_maximinValue_le_saddlePointDualityGap hμBar hθBar hbdd_below hbdd_above
  have hev : ∀ᶠ T : ℕ in atTop,
      GameTheory.minimaxValue M Θ J - GameTheory.maximinValue M Θ J ≤
        saddlePointDualityGap M Θ J
          ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t) :=
    (eventually_ge_atTop 1).mono hdiff_le
  have hdiff_nonpos : GameTheory.minimaxValue M Θ J - GameTheory.maximinValue M Θ J ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  exact ⟨hmin_ψ, htend, le_antisymm hweak (by linarith)⟩

private noncomputable def ftrlBrPair {E₁ E₂ : Type*}
    (M : Set E₁) (Θ : Set E₂) (ψ : E₁ → ℝ) (c : ℝ) (η : ℕ → ℝ) (J : E₁ → E₂ → ℝ)
    (x₀ : E₁) (θ₀ : E₂) (t : ℕ) : E₁ × E₂ :=
  let θHist : ℕ → E₂ := fun s ↦ if _ : s < t then (ftrlBrPair M Θ ψ c η J x₀ θ₀ s).2 else θ₀
  let obj : E₁ → ℝ := ftrlObj ψ c (η t) (fun s x ↦ J x (θHist s)) t
  let μt : E₁ :=
    @dite E₁ (∃ x ∈ M, IsMinOn obj M x) (Classical.propDecidable _)
      Classical.choose (fun _ ↦ x₀)
  let θt : E₂ :=
    @dite E₂ (∃ y ∈ Θ, IsMaxOn (J μt) Θ y) (Classical.propDecidable _)
      Classical.choose (fun _ ↦ θ₀)
  (μt, θt)
termination_by t

private lemma ftrlBrPair_spec {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {M : Set E₁} {Θ : Set E₂} {ψ : E₁ → ℝ} {c L : ℝ} {η : ℕ → ℝ} {J : E₁ → E₂ → ℝ}
    (hM_comp : IsCompact M) (hM_ne : M.Nonempty)
    (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (hψ_cont : ContinuousOn ψ M)
    (hL : 0 ≤ L) (hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ L * ‖x₁ - x₂‖)
    (hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ)
    (x₀ : E₁) (θ₀ : E₂) (t : ℕ) :
    let seq := ftrlBrPair M Θ ψ c η J x₀ θ₀
    (seq t).1 ∈ M ∧
      IsMinOn (ftrlObj ψ c (η t) (fun s x ↦ J x (seq s).2) t) M (seq t).1 ∧
      (seq t).2 ∈ Θ ∧ IsMaxOn (J (seq t).1) Θ (seq t).2 := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let seq := ftrlBrPair M Θ ψ c η J x₀ θ₀
    let θHist : ℕ → E₂ := fun s ↦ if _ : s < t then (seq s).2 else θ₀
    let obj : E₁ → ℝ := ftrlObj ψ c (η t) (fun s x ↦ J x (θHist s)) t
    have hθHist_mem : ∀ s < t, θHist s ∈ Θ := fun s hs ↦ by
      simp only [θHist, dite_eq_left hs]
      exact (ih s hs).2.2.1
    have hobj_cont : ContinuousOn obj M :=
      continuousOn_ftrlObj c (η t) hψ_cont fun s hs ↦
        continuousOn_of_lipOn hL (hJ_lip (θHist s) (hθHist_mem s hs))
    have hex_min : ∃ x ∈ M, IsMinOn obj M x := hM_comp.exists_isMinOn hM_ne hobj_cont
    have hpair : seq t =
        (Classical.choose hex_min,
          @dite E₂ (∃ y ∈ Θ, IsMaxOn (J (Classical.choose hex_min)) Θ y)
            (Classical.propDecidable _) Classical.choose (fun _ ↦ θ₀)) := by
      rw [show seq t = ftrlBrPair M Θ ψ c η J x₀ θ₀ t from rfl, ftrlBrPair]
      dsimp only
      rw [dite_eq_left hex_min]
    have hμ_mem : (seq t).1 ∈ M := by rw [hpair]; exact (Classical.choose_spec hex_min).1
    have hμ_min_obj : IsMinOn obj M (seq t).1 := by
      rw [hpair]; exact (Classical.choose_spec hex_min).2
    have hobj_eq : obj = ftrlObj ψ c (η t) (fun s x ↦ J x (seq s).2) t := by
      ext x
      simp only [obj, ftrlObj_apply]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [θHist, dite_eq_left (Finset.mem_range.mp hs)]
    have hμ_min : IsMinOn (ftrlObj ψ c (η t) (fun s x ↦ J x (seq s).2) t) M (seq t).1 := by
      rwa [← hobj_eq]
    have hex_max : ∃ y ∈ Θ, IsMaxOn (J (seq t).1) Θ y :=
      hΘ_comp.exists_isMaxOn hΘ_ne (hJ_cont_y (seq t).1 hμ_mem)
    have hex_max' : ∃ y ∈ Θ, IsMaxOn (J (Classical.choose hex_min)) Θ y := by
      have h1 : (seq t).1 = Classical.choose hex_min := by rw [hpair]
      rwa [← h1]
    have hθ_eq : (seq t).2 = Classical.choose hex_max' := by
      rw [hpair]; exact dite_eq_left hex_max'
    have hθ_mem : (seq t).2 ∈ Θ := by
      rw [hθ_eq]; exact (Classical.choose_spec hex_max').1
    have hθ_max : IsMaxOn (J (seq t).1) Θ (seq t).2 := by
      have h1 : (seq t).1 = Classical.choose hex_min := by rw [hpair]
      rw [hθ_eq, h1]; exact (Classical.choose_spec hex_max').2
    exact ⟨hμ_mem, hμ_min, hθ_mem, hθ_max⟩

/-- **Existence of convergent FTRL + best-response rollout on compact domains**: on nonempty
compact convex sets `M ⊆ E₁` and `Θ ⊆ E₂` with continuous strongly convex `ψ` attaining
`c := sInf (ψ '' M)`, there exists an FTRL + best-response trajectory `(μ, θ)` whose time-averaged
duality gap converges to `0`, establishing `GameTheory.maximinValue M Θ J =
GameTheory.minimaxValue M Θ J`. -/
theorem exists_ftrl_tendsto_saddlePoint_dualityGap_zero_of_compact {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} (J : E₁ → E₂ → ℝ) (ψ : E₁ → ℝ) {α m L : ℝ}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M)
    (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)
    (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_cont : ContinuousOn ψ M)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ L * ‖x₁ - x₂‖)
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    (hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ) :
    let c := sInf (ψ '' M)
    ∃ (μ : ℕ → E₁) (θ : ℕ → E₂),
      (∀ t, μ t ∈ M ∧
        IsMinOn (ftrlObj ψ c (ftrlSqrtStep α m L t) (fun s x ↦ J x (θ s)) t) M (μ t)) ∧
      (∀ t, θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t)) ∧
      Tendsto (fun T : ℕ ↦ saddlePointDualityGap M Θ J
          ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t))
        atTop (𝓝 0) ∧
      GameTheory.maximinValue M Θ J = GameTheory.minimaxValue M Θ J := by
  let c := sInf (ψ '' M)
  let seq := ftrlBrPair M Θ ψ c (ftrlSqrtStep α m L) J hM_ne.some hΘ_ne.some
  let μ : ℕ → E₁ := fun t ↦ (seq t).1
  let θ : ℕ → E₂ := fun t ↦ (seq t).2
  have hspec : ∀ t, μ t ∈ M ∧
      IsMinOn (ftrlObj ψ c (ftrlSqrtStep α m L t) (fun s x ↦ J x (θ s)) t) M (μ t) ∧
      θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t) := fun t ↦
    ftrlBrPair_spec hM_comp hM_ne hΘ_comp hΘ_ne hψ_cont hL.le hJ_lip hJ_cont_y
      hM_ne.some hΘ_ne.some t
  have hmain := tendsto_saddlePoint_dualityGap_zero_of_compact hM_ne hM_comp hΘ_ne hΘ_comp hα hm hL
    hψ_sc hψ_cont hJ_conv hJ_lip hJ_conc hJ_cont_y (fun t ↦ (hspec t).1)
    (fun t ↦ (hspec t).2.1) (fun t ↦ (hspec t).2.2.1) (fun t ↦ (hspec t).2.2.2)
  exact ⟨μ, θ, fun t ↦ ⟨(hspec t).1, (hspec t).2.1⟩, fun t ↦ ⟨(hspec t).2.2.1, (hspec t).2.2.2⟩,
    hmain.2.1, hmain.2.2⟩

end SaddlePoint

/-! ### Positive and sharpness witnesses -/

section Witnesses

private lemma strongConvexOn_half_sq (M : Set ℝ) (hM : Convex ℝ M) :
    StrongConvexOn M (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) := by
  refine ⟨hM, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hb : b = 1 - a := by linarith
  subst hb
  linarith [le_of_eq (by ring :
    (a * x + (1 - a) * y) ^ 2 / 2 =
      a * (x ^ 2 / 2) + (1 - a) * (y ^ 2 / 2) - a * (1 - a) * (1 / 2 * (x - y) ^ 2))]

private lemma ftrl_half_sq_complete_sq (t : ℕ) (z : ℝ) :
    (ftrlSqrtStep 1 1 1 t)⁻¹ * (z ^ 2 / 2) + (t : ℝ) * z =
      (ftrlSqrtStep 1 1 1 t)⁻¹ / 2 * (z + ftrlSqrtStep 1 1 1 t * (t : ℝ)) ^ 2 -
        ftrlSqrtStep 1 1 1 t * (t : ℝ) ^ 2 / 2 := by
  have hη : 0 < ftrlSqrtStep 1 1 1 t := ftrlSqrtStep_pos zero_lt_one zero_lt_one zero_lt_one t
  field_simp [hη.ne']
  ring

/-- **Positive witness (1D quadratic FTRL on `[-1, 1]`)**: with `ψ x = x ^ 2 / 2`, `m = 1`, `c = 0`,
`ℓ t x = x`, `L = 1`, `α = 1`, the clamped iterates `μ t = max (-1) (-(ftrlSqrtStep 1 1 1 t * t))`
minimize `ftrlObj ψ 0 (ftrlSqrtStep 1 1 1 t) ℓ t` on `[-1, 1]` and satisfy the $O(\sqrt{T})$ regret
bound `(3 / 2) * √T` against every comparator `u ∈ [-1, 1]`. -/
private theorem ftrl_real_quadratic_witness :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let ℓ : ℕ → ℝ → ℝ := fun _ x ↦ x
    let μ : ℕ → ℝ := fun t ↦ max (-1 : ℝ) (-(ftrlSqrtStep 1 1 1 t * (t : ℝ)))
    ∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
      μ (T - 1) ∈ M ∧
      IsMinOn (ftrlObj ψ 0 (ftrlSqrtStep 1 1 1 (T - 1)) ℓ (T - 1)) M (μ (T - 1)) ∧
      ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) ≤ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
  dsimp only
  let M : Set ℝ := Set.Icc (-1 : ℝ) 1
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let ℓ : ℕ → ℝ → ℝ := fun _ x ↦ x
  let μ : ℕ → ℝ := fun t ↦ max (-1 : ℝ) (-(ftrlSqrtStep 1 1 1 t * (t : ℝ)))
  have hμ_mem : ∀ t, μ t ∈ M := fun t ↦ by
    have hpos := ftrlSqrtStep_pos zero_lt_one zero_lt_one zero_lt_one t
    have hnonpos : -(ftrlSqrtStep 1 1 1 t * (t : ℝ)) ≤ 1 := by
      have : 0 ≤ ftrlSqrtStep 1 1 1 t * (t : ℝ) := mul_nonneg hpos.le (Nat.cast_nonneg t)
      linarith
    exact ⟨le_max_left _ _, max_le (by norm_num) hnonpos⟩
  have hμ_min : ∀ t, IsMinOn (ftrlObj ψ 0 (ftrlSqrtStep 1 1 1 t) ℓ t) M (μ t) := fun t x hx ↦ by
    have hη : 0 < ftrlSqrtStep 1 1 1 t := ftrlSqrtStep_pos zero_lt_one zero_lt_one zero_lt_one t
    change (ftrlSqrtStep 1 1 1 t)⁻¹ * (μ t ^ 2 / 2 - 0) + ∑ _s ∈ Finset.range t, μ t ≤
      (ftrlSqrtStep 1 1 1 t)⁻¹ * (x ^ 2 / 2 - 0) + ∑ _s ∈ Finset.range t, x
    simp only [sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [ftrl_half_sq_complete_sq t (μ t), ftrl_half_sq_complete_sq t x]
    have hfac : 0 ≤ (ftrlSqrtStep 1 1 1 t)⁻¹ / 2 := by positivity
    have hsq_le : (μ t + ftrlSqrtStep 1 1 1 t * (t : ℝ)) ^ 2 ≤
        (x + ftrlSqrtStep 1 1 1 t * (t : ℝ)) ^ 2 := by
      rcases le_total (-1 : ℝ) (-(ftrlSqrtStep 1 1 1 t * (t : ℝ))) with hge | hlt
      · have hzero : μ t + ftrlSqrtStep 1 1 1 t * (t : ℝ) = 0 := by
          simp only [μ, max_eq_right hge]; ring
        rw [hzero, zero_pow (by norm_num)]
        exact sq_nonneg _
      · have hclamp : μ t = -1 := max_eq_left hlt
        have hx1 : -1 ≤ x := hx.1
        rw [hclamp]
        have h0 : 0 ≤ (-1 : ℝ) + ftrlSqrtStep 1 1 1 t * (t : ℝ) := by linarith
        have h1 : (-1 : ℝ) + ftrlSqrtStep 1 1 1 t * (t : ℝ) ≤
            x + ftrlSqrtStep 1 1 1 t * (t : ℝ) := by linarith
        exact pow_le_pow_left₀ h0 h1 2
    linarith [mul_le_mul_of_nonneg_left hsq_le hfac]
  have hψ_sc : StrongConvexOn M 1 ψ := strongConvexOn_half_sq M (convex_Icc (-1) 1)
  have hψ_ge : ∀ x ∈ M, (0 : ℝ) ≤ ψ x := fun x _ ↦ by positivity
  have hℓ_conv : ∀ t : ℕ, ConvexOn ℝ M (ℓ t) := fun _ ↦ convexOn_id (convex_Icc (-1) 1)
  have hℓ_lip : ∀ t : ℕ, ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ (1 : ℝ) * ‖x - y‖ :=
    fun _ x _ y _ ↦ by simp [ℓ, Real.norm_eq_abs]
  intro T hT u hu
  have hreg := ftrl_regret_sqrt_le_of_le (D := 1 / 2) hT zero_lt_one zero_lt_one zero_lt_one
    hψ_sc hψ_ge (fun t _ ↦ hℓ_conv t) (fun t _ ↦ hℓ_lip t)
    (fun t _ ↦ hμ_mem t) (fun t _ ↦ hμ_min t) hu
    (by
      have hu1 : -1 ≤ u := hu.1
      have hu2 : u ≤ 1 := hu.2
      have hsq : u ^ 2 ≤ 1 := by nlinarith
      dsimp only [ψ]; linarith)
  have hrhs : (1 * (1 / 2 : ℝ) / (1 * Real.sqrt 1) + 1 * 1 / Real.sqrt 1) * Real.sqrt (T : ℝ) =
      (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
    rw [Real.sqrt_one]; ring
  rw [hrhs] at hreg
  exact ⟨hμ_mem (T - 1), hμ_min (T - 1), hreg⟩

/-- **Positive witness (bilinear zero-sum game on `[-1, 1] × [-1, 1]`)**: for `J μ θ = μ * θ` on
`M × Θ = [-1, 1] × [-1, 1]` with `ψ x = x ^ 2 / 2`, `(0, 0)` is a saddle point with common
maximin/minimax value `0`, and `exists_ftrl_tendsto_saddlePoint_dualityGap_zero_of_compact` yields
an FTRL + best-response trajectory whose time-averaged duality gap converges to `0`. -/
private theorem ftrl_bilinear_saddlePoint_witness :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
    let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    IsSaddlePointOn M Θ J 0 0 ∧
      GameTheory.maximinValue M Θ J = 0 ∧ GameTheory.minimaxValue M Θ J = 0 ∧
      ∃ (μ : ℕ → ℝ) (θ : ℕ → ℝ),
        (∀ t, μ t ∈ M ∧
          IsMinOn (ftrlObj ψ 0 (ftrlSqrtStep 1 1 1 t) (fun s x ↦ J x (θ s)) t) M (μ t)) ∧
        (∀ t, θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t)) ∧
        Tendsto (fun T : ℕ ↦ saddlePointDualityGap M Θ J
            ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ t) ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t))
          atTop (𝓝 0) := by
  dsimp only
  let M : Set ℝ := Set.Icc (-1 : ℝ) 1
  let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have h0M : (0 : ℝ) ∈ M := ⟨by norm_num, by norm_num⟩
  have h0Θ : (0 : ℝ) ∈ Θ := ⟨by norm_num, by norm_num⟩
  have hsaddle : IsSaddlePointOn M Θ J 0 0 := fun x _ y _ ↦ by simp [J]
  have hcont_J : ContinuousOn (Function.uncurry J) (M ×ˢ Θ) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * p.2) (M ×ˢ Θ)
    fun_prop
  have hval := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    isCompact_Icc isCompact_Icc hcont_J h0M h0Θ hsaddle
  have hc_eq : sInf (ψ '' M) = 0 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩ ⟨0, h0M, by simp [ψ]⟩
    · exact le_csInf (Set.Nonempty.image _ ⟨0, h0M⟩) (by rintro _ ⟨x, -, rfl⟩; positivity)
  have hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y) := fun y _ ↦
    ⟨convex_Icc (-1) 1, fun x₁ _ x₂ _ a b _ _ _ ↦ by simp only [J, smul_eq_mul]; linarith⟩
  have hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y) := fun x _ ↦
    ⟨convex_Icc (-1) 1, fun y₁ _ y₂ _ a b _ _ _ ↦ by simp only [J, smul_eq_mul]; linarith⟩
  have hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ (1 : ℝ) * ‖x₁ - x₂‖ := by
    intro y hy x₁ _ x₂ _
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
    have hmul : |x₁ - x₂| * |y| ≤ |x₁ - x₂| * 1 := mul_le_mul_of_nonneg_left hy_abs (abs_nonneg _)
    simpa only [J, ← sub_mul, abs_mul, Real.norm_eq_abs, one_mul, mul_one] using hmul
  have hconv := exists_ftrl_tendsto_saddlePoint_dualityGap_zero_of_compact (M := M) (Θ := Θ) J ψ
    ⟨0, h0M⟩ isCompact_Icc ⟨0, h0Θ⟩ isCompact_Icc zero_lt_one zero_lt_one zero_lt_one
    (strongConvexOn_half_sq M (convex_Icc (-1) 1)) (by fun_prop : Continuous ψ).continuousOn
    hJ_conv hJ_lip hJ_conc (fun x _ ↦ (by fun_prop : Continuous (fun y ↦ J x y)).continuousOn)
  dsimp only at hconv
  rw [hc_eq] at hconv
  obtain ⟨μ, θ, hμ, hθ, htend, -⟩ := hconv
  refine ⟨hsaddle, ?_, ?_, μ, θ, hμ, hθ, htend⟩
  · simpa [J] using hval.1
  · simpa [J] using hval.2.symm

/-- **Sharpness witness (`m = 0`: non-uniqueness and linear regret)**: with `ψ ≡ 0` (`0`-strongly
convex) on `M = [-1, 1]` and `η _ = 1`, (1) the initial objective has distinct minimizers `0 ≠ 1`,
and (2) exact Follow-the-Leader iterates against `1`-Lipschitz linear losses suffer regret
`T - 1 / 2` for all `T ≥ 1`, defeating every $O(\sqrt{T})$ regret bound. -/
theorem exists_nonunique_and_linear_regret_of_zero_strongConvex :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun _ ↦ 0
    let ℓ : ℕ → ℝ → ℝ := fun t x ↦ if t = 0 then (1 / 2 : ℝ) * x else if Even t then x else -x
    let μ : ℕ → ℝ := fun t ↦ if Even t then (1 : ℝ) else -1
    StrongConvexOn M 0 ψ ∧
      (¬ ∃! w, w ∈ M ∧ IsMinOn (ftrlObj ψ 0 1 ℓ 0) M w) ∧
      (∀ t, ConvexOn ℝ M (ℓ t) ∧ ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ (1 : ℝ) * ‖x - y‖) ∧
      (∀ t, μ t ∈ M ∧ IsMinOn (ftrlObj ψ 0 1 ℓ t) M (μ t)) ∧
      (∀ T : ℕ, 1 ≤ T → ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t 0) = (T : ℝ) - 1 / 2) ∧
      (∀ C : ℝ, ∃ T : ℕ, 1 ≤ T ∧
        C * Real.sqrt (T : ℝ) < ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t 0)) := by
  dsimp only
  let M : Set ℝ := Set.Icc (-1 : ℝ) 1
  let ψ : ℝ → ℝ := fun _ ↦ 0
  let ℓ : ℕ → ℝ → ℝ := fun t x ↦ if t = 0 then (1 / 2 : ℝ) * x else if Even t then x else -x
  let μ : ℕ → ℝ := fun t ↦ if Even t then (1 : ℝ) else -1
  have hψ_sc : StrongConvexOn M 0 ψ :=
    strongConvexOn_zero.mpr (convexOn_const 0 (convex_Icc (-1) 1))
  have hnonuniq : ¬ ∃! w, w ∈ M ∧ IsMinOn (ftrlObj ψ 0 1 ℓ 0) M w := by
    rintro ⟨w, -, hw⟩
    have h0 := hw 0 ⟨⟨by norm_num, by norm_num⟩, fun x _ ↦ by simp [ψ]⟩
    have h1 := hw 1 ⟨⟨by norm_num, by norm_num⟩, fun x _ ↦ by simp [ψ]⟩
    linarith
  have hℓ_prop : ∀ t, ConvexOn ℝ M (ℓ t) ∧
      ∀ x ∈ M, ∀ y ∈ M, |ℓ t x - ℓ t y| ≤ (1 : ℝ) * ‖x - y‖ := fun t ↦ by
    refine ⟨⟨convex_Icc (-1) 1, fun x _ y _ a b _ _ _ ↦ ?_⟩, fun x _ y _ ↦ ?_⟩
    · dsimp only [ℓ]; split_ifs <;> simp only [smul_eq_mul] <;> linarith
    · dsimp only [ℓ]; rw [Real.norm_eq_abs, one_mul]
      split_ifs
      · rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_nonneg (x - y)]
      · exact le_rfl
      · rw [show -x - -y = -(x - y) by ring, abs_neg]
  have hsum_eq : ∀ t : ℕ, ∑ s ∈ Finset.range t, ℓ s = fun x ↦
      (if t = 0 then (0 : ℝ) else if Even t then -(1 / 2 : ℝ) else 1 / 2) * x := fun t ↦ by
    ext x
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Pi.add_apply, ih]
      cases k with
      | zero => simp [ℓ]
      | succ m =>
        have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
        have hne2 : m + 2 ≠ 0 := Nat.succ_ne_zero (m + 1)
        have hpar : Even (m + 2) ↔ ¬ Even (m + 1) := Nat.even_add_one
        simp only [hne, hne2, ↓reduceIte, hpar, ℓ]
        split_ifs <;> ring
  have hμ_min : ∀ t, μ t ∈ M ∧ IsMinOn (ftrlObj ψ 0 1 ℓ t) M (μ t) := fun t ↦ by
    have hmem : μ t ∈ M := by dsimp only [μ]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    refine ⟨hmem, fun x hx ↦ ?_⟩
    have hx1 : -1 ≤ x := hx.1
    have hx2 : x ≤ 1 := hx.2
    have heval : ∀ z : ℝ, ∑ s ∈ Finset.range t, ℓ s z =
        (if t = 0 then (0 : ℝ) else if Even t then -(1 / 2 : ℝ) else 1 / 2) * z := fun z ↦ by
      simpa only [Finset.sum_apply] using congr_fun (hsum_eq t) z
    simp only [ftrlObj_apply, ψ, sub_zero, mul_zero, zero_add]
    change ∑ s ∈ Finset.range t, ℓ s (μ t) ≤ ∑ s ∈ Finset.range t, ℓ s x
    rw [heval (μ t), heval x]
    dsimp only [μ]
    split_ifs <;> linarith
  have hreg_eq : ∀ T : ℕ, 1 ≤ T → ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t 0) = (T : ℝ) - 1 / 2 := by
    intro T hT
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
    have h0 : ℓ 0 (μ 0) - ℓ 0 0 = 1 / 2 := by simp [ℓ, μ]
    have hsucc : ∀ s : ℕ, ℓ (s + 1) (μ (s + 1)) - ℓ (s + 1) 0 = 1 := fun s ↦ by
      dsimp only [ℓ, μ]
      simp only [Nat.succ_ne_zero s, ↓reduceIte]
      split_ifs <;> ring
    rw [Finset.sum_range_succ', h0]
    simp only [hsucc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_succ]
    ring
  have hbeat : ∀ C : ℝ, ∃ T : ℕ, 1 ≤ T ∧
      C * Real.sqrt (T : ℝ) < ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t 0) := by
    intro C
    obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 + 1)
    let T : ℕ := (N + 1) ^ 2
    have hT : 1 ≤ T := Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)
    refine ⟨T, hT, ?_⟩
    rw [hreg_eq T hT]
    have hsqrt_T : Real.sqrt (T : ℝ) = (N : ℝ) + 1 := by
      rw [show (T : ℝ) = ((N : ℝ) + 1) ^ 2 by push_cast [T]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [hsqrt_T]
    have hC_lt : C < (N : ℝ) := by linarith [le_max_left C 0, hN]
    have hT_eq : (T : ℝ) = ((N : ℝ) + 1) * ((N : ℝ) + 1) := by push_cast [T]; ring
    nlinarith [show (0 : ℝ) < (N : ℝ) + 1 by positivity]
  exact ⟨hψ_sc, hnonuniq, hℓ_prop, hμ_min, hreg_eq, hbeat⟩

/-- **Sharpness witness (`M = ℝ` without regularizer upper bound)**: on `M = Set.univ : Set ℝ`
with `ψ x = x ^ 2 / 2`, (1) `ψ` has no uniform upper bound on `M`, (2) FTRL regret on `ℓ t x = x`
is unbounded above as the comparator `u ∈ ℝ` varies, and (3) for `J μ θ = μ * θ` on
`Set.univ ×ˢ [-1, 1]`, player 0's best-response slice against the round-1 average `θBar = 1` is not
bounded below on `ℝ`. -/
theorem exists_unbounded_regularizer_and_regret_on_univ :
    let M : Set ℝ := Set.univ
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let ℓ : ℕ → ℝ → ℝ := fun _ x ↦ x
    let μ : ℕ → ℝ := fun t ↦ -(ftrlSqrtStep 1 1 1 t * (t : ℝ))
    let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
    StrongConvexOn M 1 ψ ∧
      (¬ ∃ B : ℝ, ∀ x ∈ M, ψ x - 0 ≤ B) ∧
      (∀ t, IsMinOn (ftrlObj ψ 0 (ftrlSqrtStep 1 1 1 t) ℓ t) M (μ t)) ∧
      (∀ T : ℕ, 1 ≤ T → ∀ R : ℝ, ∃ u ∈ M, R < ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u)) ∧
      (IsMaxOn (J 0) Θ 1 ∧
        ¬ BddBelow ((fun x ↦ J x ((1 : ℝ)⁻¹ • ∑ _t ∈ Finset.range 1, (1 : ℝ))) '' M)) := by
  dsimp only
  let M : Set ℝ := Set.univ
  let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let ℓ : ℕ → ℝ → ℝ := fun _ x ↦ x
  let μ : ℕ → ℝ := fun t ↦ -(ftrlSqrtStep 1 1 1 t * (t : ℝ))
  let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
  have hψ_sc : StrongConvexOn M 1 ψ := strongConvexOn_half_sq M convex_univ
  have hnoB : ¬ ∃ B : ℝ, ∀ x ∈ M, ψ x - 0 ≤ B := by
    rintro ⟨B, hB⟩
    have h : (|B| + 2) ^ 2 / 2 - 0 ≤ B := hB (|B| + 2) (Set.mem_univ _)
    have hnn : 0 ≤ |B| := abs_nonneg B
    have hle : B ≤ |B| := le_abs_self B
    nlinarith
  have hμ_min : ∀ t, IsMinOn (ftrlObj ψ 0 (ftrlSqrtStep 1 1 1 t) ℓ t) M (μ t) := fun t x _ ↦ by
    have hη : 0 < ftrlSqrtStep 1 1 1 t := ftrlSqrtStep_pos zero_lt_one zero_lt_one zero_lt_one t
    change (ftrlSqrtStep 1 1 1 t)⁻¹ * (μ t ^ 2 / 2 - 0) + ∑ _s ∈ Finset.range t, μ t ≤
      (ftrlSqrtStep 1 1 1 t)⁻¹ * (x ^ 2 / 2 - 0) + ∑ _s ∈ Finset.range t, x
    simp only [sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [ftrl_half_sq_complete_sq t (μ t), ftrl_half_sq_complete_sq t x]
    have hzero : μ t + ftrlSqrtStep 1 1 1 t * (t : ℝ) = 0 := by simp [μ]
    rw [hzero]
    have hnn : 0 ≤ (ftrlSqrtStep 1 1 1 t)⁻¹ / 2 * (x + ftrlSqrtStep 1 1 1 t * (t : ℝ)) ^ 2 := by
      positivity
    linarith
  have hreg_unbdd : ∀ T : ℕ, 1 ≤ T → ∀ R : ℝ,
      ∃ u ∈ M, R < ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) := by
    intro T hT R
    let S : ℝ := ∑ t ∈ Finset.range T, μ t
    let u : ℝ := (S - R - 1) / (T : ℝ)
    refine ⟨u, Set.mem_univ _, ?_⟩
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsum : ∑ t ∈ Finset.range T, (ℓ t (μ t) - ℓ t u) = S - (T : ℝ) * u := by
      simp only [ℓ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, S]
    have hTu : (T : ℝ) * u = S - R - 1 := by
      dsimp only [u]; field_simp [hTr.ne']
    rw [hsum, hTu]
    linarith
  have hmax0 : IsMaxOn (J 0) Θ 1 := fun y _ ↦ by simp [J]
  have hnot_bdd :
      ¬ BddBelow ((fun x ↦ J x ((1 : ℝ)⁻¹ • ∑ _t ∈ Finset.range 1, (1 : ℝ))) '' M) := by
    rintro ⟨L, hL⟩
    have hmem : (-|L| - 1) ∈
        (fun x ↦ J x ((1 : ℝ)⁻¹ • ∑ _t ∈ Finset.range 1, (1 : ℝ))) '' M :=
      ⟨-|L| - 1, Set.mem_univ _, by simp [J]⟩
    have hle := hL hmem
    linarith [neg_le_abs L]
  exact ⟨hψ_sc, hnoB, hμ_min, hreg_unbdd, hmax0, hnot_bdd⟩

end Witnesses

end Optimization
