/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.RadialEpiderivative

/-!
# Weak Subdifferentials and Conic Support Functions

This module develops Kasimbeyli's weak subdifferential `VariationalAnalysis.weakSubdiff`, its
inner-product representation `VariationalAnalysis.innerWeakSubdiff`, conic supporting functions
`VariationalAnalysis.conicSupportFun` and `VariationalAnalysis.innerConicSupportFun`, global
optimality, and Kasimbeyli–Mammadov weak-subdifferentiability criteria. All declarations are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions and structure**: `VariationalAnalysis.weakSubdiff`,
   `VariationalAnalysis.innerWeakSubdiff`, `VariationalAnalysis.conicSupportFun`, and
   `VariationalAnalysis.innerConicSupportFun`, together with norm-closedness, convexity,
   real-valued specializations, continuity, and concavity of conic supporting functions.
2. **Global optimality and conic support**: `(0, 0) ∈ weakSubdiff f x₀ ↔ IsMinOn f Set.univ x₀`
   (and its inner-product counterpart) at finite points, together with the conic-support epigraph
   inclusion and closure-intersection characterization.
3. **Existence criteria**: nonemptiness of `weakSubdiff f 0` (and `innerWeakSubdiff f 0`) for
   positively homogeneous functionals bounded below near `0` (globally and on radial cones), and
   equivalence `(weakSubdiff f x₀).Nonempty ↔ IsLowerLipschitzAt f x₀` (and its inner-product
   counterpart).
4. **Nontrivial characterizations**: exact characterization of `weakSubdiff` and `innerWeakSubdiff`
   for `x ↦ |x|` at `0`, and emptiness of `weakSubdiff` and `innerWeakSubdiff` for
   `x ↦ -Real.sqrt |x|` at `0`.

## Main definitions

- `VariationalAnalysis.weakSubdiff`: weak subdifferential `∂^w f(x₀) ⊆ StrongDual ℝ E × ℝ`.
- `VariationalAnalysis.conicSupportFun`: conic supporting function
  `x ↦ y₀ + ξ (x - x₀) - c * ‖x - x₀‖` on a real seminormed space `E`.
- `VariationalAnalysis.innerWeakSubdiff`: primal Riesz-identified weak subdifferential
  `∂^w_{in} f(x₀) ⊆ H × ℝ` on a real inner product space `H`.
- `VariationalAnalysis.innerConicSupportFun`: inner-product conic supporting function
  `x ↦ y₀ + ⟪v, x - x₀⟫_ℝ - c * ‖x - x₀‖`.

## Main results

- `VariationalAnalysis.weakSubdiff_def`, `VariationalAnalysis.mem_weakSubdiff_iff`,
  `VariationalAnalysis.mem_weakSubdiff_coe_iff`, `VariationalAnalysis.weakSubdiff_of_eq_bot`,
  `VariationalAnalysis.weakSubdiff_of_eq_top`, `VariationalAnalysis.isClosed_weakSubdiff`,
  `VariationalAnalysis.convex_weakSubdiff`: membership, boundary emptiness, norm-closedness, and
  convexity of `weakSubdiff`.
- `VariationalAnalysis.conicSupportFun_def`, `VariationalAnalysis.conicSupportFun_apply`,
  `VariationalAnalysis.conicSupportFun_self`, `VariationalAnalysis.continuous_conicSupportFun`,
  `VariationalAnalysis.concaveOn_conicSupportFun`: evaluation, continuity, and concavity of
  `conicSupportFun`.
- `VariationalAnalysis.innerWeakSubdiff_def`, `VariationalAnalysis.mem_innerWeakSubdiff_iff`,
  `VariationalAnalysis.mem_innerWeakSubdiff_coe_iff`,
  `VariationalAnalysis.mem_innerWeakSubdiff_iff_toDual`,
  `VariationalAnalysis.isClosed_innerWeakSubdiff`, `VariationalAnalysis.convex_innerWeakSubdiff`,
  `VariationalAnalysis.innerConicSupportFun_def`, `VariationalAnalysis.innerConicSupportFun_apply`,
  `VariationalAnalysis.innerConicSupportFun_eq_conicSupportFun`: primal Riesz bridge, closedness,
  and convexity in real inner product spaces.
- `VariationalAnalysis.zero_mem_weakSubdiff_iff_isMinOn`,
  `VariationalAnalysis.zero_mem_innerWeakSubdiff_iff_isMinOn`,
  `VariationalAnalysis.mem_weakSubdiff_iff_epigraph_subset`: global optimality and conic-support
  epigraph characterization.
- `VariationalAnalysis.nonempty_weakSubdiff_zero_of_posHom_bddBelow`,
  `VariationalAnalysis.nonempty_weakSubdiff_zero_of_posHom_bddBelow_on`,
  `VariationalAnalysis.nonempty_weakSubdiff_iff_isLowerLipschitzAt`,
  `VariationalAnalysis.nonempty_weakSubdiff_of_isLowerLipschitzAt`,
  `VariationalAnalysis.nonempty_innerWeakSubdiff_zero_of_posHom_bddBelow`,
  `VariationalAnalysis.nonempty_innerWeakSubdiff_iff_isLowerLipschitzAt`,
  `VariationalAnalysis.nonempty_innerWeakSubdiff_of_isLowerLipschitzAt`: homogeneous and
  lower-Lipschitz existence criteria.
- `VariationalAnalysis.weakSubdiff_abs_zero`, `VariationalAnalysis.innerWeakSubdiff_abs_zero`,
  `VariationalAnalysis.weakSubdiff_neg_sqrt_abs_zero_eq_empty`,
  `VariationalAnalysis.innerWeakSubdiff_neg_sqrt_abs_zero_eq_empty`: concrete evaluations for
  `|·|` and `-√|·|` at `0`.

## References

- A. Yu. Azimov and R. N. Gasimov, *On weak conjugacy, weak subdifferentials and duality with
  zero-gap in nonconvex optimization*, International Journal of Applied Mathematics (1999).
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series **28**, Princeton University
  Press, Princeton, NJ, 1970, ISBN 0-691-08069-0.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer-Verlag, Berlin, 1998, ISBN 3-540-62772-3.
* Gulcin Dinc Yalcin, Refail Kasimbeyli, *On radially epidifferentiable functions and regularity
  conditions in nonconvex optimization*, arXiv:2209.02118 (2022) (source licensed under CC BY
  4.0).

## Tags

weak subdifferential, conic support function, variational analysis, lower Lipschitz, global
optimality
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma neg_opNorm_mul_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (v : E) : -(‖ξ‖ * ‖v‖) ≤ ξ v := by
  linarith [(abs_le.mp (ξ.le_opNorm v)).1]

private lemma nonneg_of_norm_eq_zero_of_posHom_bddBelow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal}
    (hhom : ∀ (x : E) {t : ℝ}, 0 < t → f (t • x) = (t : EReal) * f x)
    {r M : ℝ} (hr_pos : 0 < r) (hM : ∀ u ∈ Metric.ball (0 : E) r, (M : EReal) ≤ f u)
    {x : E} (hx_norm : ‖x‖ = 0) : (0 : EReal) ≤ f x := by
  have hball_nat : ∀ n : ℕ, ((n : ℝ) + 1) • x ∈ Metric.ball (0 : E) r := fun n ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hx_norm, mul_zero]
    exact hr_pos
  cases hfx : f x with
  | top => exact le_top
  | bot =>
    exfalso
    have h1 := hM (1 • x) (by simpa using hball_nat 0)
    rw [one_smul, hfx] at h1
    exact EReal.coe_ne_bot M (le_bot_iff.mp h1)
  | coe y =>
    rw [EReal.coe_nonneg]
    by_contra hy_neg
    push Not at hy_neg
    obtain ⟨n, hn⟩ := exists_nat_gt (M / y - 1)
    have hstep : (M : EReal) ≤ (((n : ℝ) + 1 : ℝ) : EReal) * (y : EReal) := by
      have hhom_n := hhom x (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      rw [hfx] at hhom_n
      rw [← hhom_n]
      exact hM (((n : ℝ) + 1) • x) (hball_nat n)
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hstep
    have hlt : ((n : ℝ) + 1) * y < M := (div_lt_iff_of_neg hy_neg).mp (by linarith)
    linarith

/-! ### Weak Subdifferential, Inner Weak Subdifferential, and Conic Support -/

section Definitions

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak subdifferential of `f : E → EReal` at `x₀ : E`, empty when `f x₀` is infinite, and
otherwise consisting of pairs `(ξ, c) : StrongDual ℝ E × ℝ` with `0 ≤ c` and
`(f x₀).toReal + ξ (x - x₀) - c * ‖x - x₀‖ ≤ f x` for all `x : E`. -/
@[expose] def weakSubdiff (f : E → EReal) (x₀ : E) : Set (StrongDual ℝ E × ℝ) :=
  {p | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ 0 ≤ p.2 ∧
    ∀ x : E, (((f x₀).toReal + p.1 (x - x₀) - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ f x}

/-- Definitional unfolding of `VariationalAnalysis.weakSubdiff`. -/
theorem weakSubdiff_def (f : E → EReal) (x₀ : E) :
    weakSubdiff f x₀ =
      {p | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ 0 ≤ p.2 ∧
        ∀ x : E, (((f x₀).toReal + p.1 (x - x₀) - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ f x} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.weakSubdiff`. -/
theorem mem_weakSubdiff_iff {f : E → EReal} {x₀ : E} {p : StrongDual ℝ E × ℝ} :
    p ∈ weakSubdiff f x₀ ↔
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ 0 ≤ p.2 ∧
        ∀ x : E, (((f x₀).toReal + p.1 (x - x₀) - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ f x :=
  Iff.rfl

/-- Membership characterization of `VariationalAnalysis.weakSubdiff` for `f : E → ℝ`. -/
theorem mem_weakSubdiff_coe_iff {f : E → ℝ} {x₀ : E} {p : StrongDual ℝ E × ℝ} :
    p ∈ weakSubdiff (fun z ↦ (f z : EReal)) x₀ ↔
      0 ≤ p.2 ∧ ∀ x : E, f x₀ + p.1 (x - x₀) - p.2 * ‖x - x₀‖ ≤ f x := by
  simp only [mem_weakSubdiff_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, EReal.toReal_coe, EReal.coe_le_coe_iff]

/-- Where `f x₀ = ⊥`, `weakSubdiff f x₀` is empty. -/
theorem weakSubdiff_of_eq_bot {f : E → EReal} {x₀ : E} (hx : f x₀ = ⊥) :
    weakSubdiff f x₀ = ∅ :=
  eq_empty_of_forall_notMem fun _ hp ↦ hp.1 hx

/-- Where `f x₀ = ⊤`, `weakSubdiff f x₀` is empty. -/
theorem weakSubdiff_of_eq_top {f : E → EReal} {x₀ : E} (hx : f x₀ = ⊤) :
    weakSubdiff f x₀ = ∅ :=
  eq_empty_of_forall_notMem fun _ hp ↦ hp.2.1 hx

/-- At every point `x₀ : E`, `weakSubdiff f x₀` is closed in `StrongDual ℝ E × ℝ`. -/
theorem isClosed_weakSubdiff (f : E → EReal) (x₀ : E) : IsClosed (weakSubdiff f x₀) := by
  -- Step 1: Handle infinite base values where `weakSubdiff f x₀ = ∅`.
  by_cases hbot : f x₀ = ⊥
  · rw [weakSubdiff_of_eq_bot hbot]
    exact isClosed_empty
  by_cases htop : f x₀ = ⊤
  · rw [weakSubdiff_of_eq_top htop]
    exact isClosed_empty
  -- Step 2: Express `weakSubdiff f x₀` as an intersection of closed half-spaces over `x : E`.
  have heq : weakSubdiff f x₀ =
      {p : StrongDual ℝ E × ℝ | 0 ≤ p.2} ∩ ⋂ x : E, {p : StrongDual ℝ E × ℝ |
        (((f x₀).toReal + p.1 (x - x₀) - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ f x} := by
    ext p
    simp [mem_weakSubdiff_iff, hbot, htop]
  rw [heq]
  refine (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun x ↦ ?_)
  cases hfx : f x with
  | top =>
    simp only [le_top, ofPred_true]
    exact isClosed_univ
  | bot =>
    have hempty : {p : StrongDual ℝ E × ℝ |
        (((f x₀).toReal + p.1 (x - x₀) - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ ⊥} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact EReal.bot_lt_coe _
    rw [hempty]
    exact isClosed_empty
  | coe r =>
    simp only [EReal.coe_le_coe_iff]
    exact isClosed_le ((continuous_const.add
      ((ContinuousLinearMap.apply ℝ ℝ (x - x₀)).continuous.comp continuous_fst)).sub
        (continuous_snd.mul continuous_const)) continuous_const

/-- At every point `x₀ : E`, `weakSubdiff f x₀` is convex in `StrongDual ℝ E × ℝ`. -/
theorem convex_weakSubdiff (f : E → EReal) (x₀ : E) : Convex ℝ (weakSubdiff f x₀) := by
  rintro ⟨ξ₁, c₁⟩ ⟨hbot, htop, hc₁, hle₁⟩ ⟨ξ₂, c₂⟩ ⟨_, _, hc₂, hle₂⟩ a b ha hb hab
  refine ⟨hbot, htop, add_nonneg (mul_nonneg ha hc₁) (mul_nonneg hb hc₂), fun x ↦ ?_⟩
  cases hfx : f x with
  | top => exact le_top
  | bot => exact absurd (le_bot_iff.mp (hfx ▸ hle₁ x)) (EReal.coe_ne_bot _)
  | coe r =>
    have h1 : (f x₀).toReal + ξ₁ (x - x₀) - c₁ * ‖x - x₀‖ ≤ r :=
      EReal.coe_le_coe_iff.mp (hfx ▸ hle₁ x)
    have h2 : (f x₀).toReal + ξ₂ (x - x₀) - c₂ * ‖x - x₀‖ ≤ r :=
      EReal.coe_le_coe_iff.mp (hfx ▸ hle₂ x)
    have hcomb_y : a * (f x₀).toReal + b * (f x₀).toReal = (f x₀).toReal := by
      linear_combination (f x₀).toReal * hab
    have hcomb_r : a * r + b * r = r := by linear_combination r * hab
    rw [EReal.coe_le_coe_iff]
    change (f x₀).toReal + (a • ξ₁ + b • ξ₂) (x - x₀) - (a * c₁ + b * c₂) * ‖x - x₀‖ ≤ r
    simp only [add_apply, smul_apply, smul_eq_mul]
    nlinarith

/-- Conic supporting function `x ↦ y₀ + ξ (x - x₀) - c * ‖x - x₀‖` on a seminormed space `E`. -/
@[expose] def conicSupportFun (x₀ : E) (y₀ : ℝ) (ξ : StrongDual ℝ E) (c : ℝ) (x : E) : ℝ :=
  y₀ + ξ (x - x₀) - c * ‖x - x₀‖

/-- Definitional unfolding of `VariationalAnalysis.conicSupportFun`. -/
theorem conicSupportFun_def (x₀ : E) (y₀ : ℝ) (ξ : StrongDual ℝ E) (c : ℝ) (x : E) :
    conicSupportFun x₀ y₀ ξ c x = y₀ + ξ (x - x₀) - c * ‖x - x₀‖ := rfl

/-- Evaluation formula for `VariationalAnalysis.conicSupportFun`. -/
@[simp]
theorem conicSupportFun_apply (x₀ : E) (y₀ : ℝ) (ξ : StrongDual ℝ E) (c : ℝ) (x : E) :
    conicSupportFun x₀ y₀ ξ c x = y₀ + ξ (x - x₀) - c * ‖x - x₀‖ := rfl

/-- At the base point `x₀`, `conicSupportFun` evaluates to `y₀`. -/
theorem conicSupportFun_self (x₀ : E) (y₀ : ℝ) (ξ : StrongDual ℝ E) (c : ℝ) :
    conicSupportFun x₀ y₀ ξ c x₀ = y₀ := by
  simp [conicSupportFun_apply]

/-- Continuity of `conicSupportFun x₀ y₀ ξ c` on `E`. -/
@[fun_prop]
theorem continuous_conicSupportFun (x₀ : E) (y₀ : ℝ) (ξ : StrongDual ℝ E) (c : ℝ) :
    Continuous (conicSupportFun x₀ y₀ ξ c) :=
  (continuous_const.add (ξ.continuous.comp (continuous_id.sub continuous_const))).sub
    (continuous_const.mul (continuous_id.sub continuous_const).norm)

/-- When `0 ≤ c`, `conicSupportFun x₀ y₀ ξ c` is concave on `E`. -/
theorem concaveOn_conicSupportFun (x₀ : E) (y₀ : ℝ) (ξ : StrongDual ℝ E) {c : ℝ}
    (hc : 0 ≤ c) : ConcaveOn ℝ Set.univ (conicSupportFun x₀ y₀ ξ c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [conicSupportFun_apply, smul_eq_mul]
  have hsub : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖(a • x + b • y) - x₀‖ ≤ a * ‖x - x₀‖ + b * ‖y - x₀‖ := by
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hxi : ξ ((a • x + b • y) - x₀) = a * ξ (x - x₀) + b * ξ (y - x₀) := by
    rw [hsub, ξ.map_add, ξ.map_smul, ξ.map_smul, smul_eq_mul, smul_eq_mul]
  have hy0 : a * y₀ + b * y₀ = y₀ := by linear_combination y₀ * hab
  rw [hxi]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hc]

end Seminormed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The primal (Riesz-identified) weak subdifferential of `f : H → EReal` at `x₀ : H`. -/
@[expose] def innerWeakSubdiff (f : H → EReal) (x₀ : H) : Set (H × ℝ) :=
  {p | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ 0 ≤ p.2 ∧
    ∀ x : H, (((f x₀).toReal + ⟪p.1, x - x₀⟫_ℝ - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ f x}

/-- Definitional unfolding of `VariationalAnalysis.innerWeakSubdiff`. -/
theorem innerWeakSubdiff_def (f : H → EReal) (x₀ : H) :
    innerWeakSubdiff f x₀ =
      {p | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ 0 ≤ p.2 ∧
        ∀ x : H, (((f x₀).toReal + ⟪p.1, x - x₀⟫_ℝ - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ f x} := rfl

/-- Membership characterization for `VariationalAnalysis.innerWeakSubdiff`. -/
theorem mem_innerWeakSubdiff_iff {f : H → EReal} {x₀ : H} {p : H × ℝ} :
    p ∈ innerWeakSubdiff f x₀ ↔
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ 0 ≤ p.2 ∧
        ∀ x : H, (((f x₀).toReal + ⟪p.1, x - x₀⟫_ℝ - p.2 * ‖x - x₀‖ : ℝ) : EReal) ≤ f x := Iff.rfl

/-- Membership characterization of `VariationalAnalysis.innerWeakSubdiff` for `f : H → ℝ`. -/
theorem mem_innerWeakSubdiff_coe_iff {f : H → ℝ} {x₀ : H} {p : H × ℝ} :
    p ∈ innerWeakSubdiff (fun z ↦ (f z : EReal)) x₀ ↔
      0 ≤ p.2 ∧ ∀ x : H, f x₀ + ⟪p.1, x - x₀⟫_ℝ - p.2 * ‖x - x₀‖ ≤ f x := by
  simp only [mem_innerWeakSubdiff_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, EReal.toReal_coe, EReal.coe_le_coe_iff]

/-- Correspondence between `innerWeakSubdiff` and `weakSubdiff` via `innerSL ℝ`. -/
theorem mem_innerWeakSubdiff_iff_toDual {f : H → EReal} {x₀ : H} {p : H × ℝ} :
    p ∈ innerWeakSubdiff f x₀ ↔ (innerSL ℝ p.1, p.2) ∈ weakSubdiff f x₀ := by
  simp only [mem_innerWeakSubdiff_iff, mem_weakSubdiff_iff, innerSL_apply_apply]

/-- At every point `x₀ : H`, `innerWeakSubdiff f x₀` is closed in `H × ℝ`. -/
theorem isClosed_innerWeakSubdiff (f : H → EReal) (x₀ : H) : IsClosed (innerWeakSubdiff f x₀) := by
  have hpre : innerWeakSubdiff f x₀ =
      (fun p : H × ℝ ↦ (innerSL ℝ p.1, p.2)) ⁻¹' weakSubdiff f x₀ := by
    ext p
    exact mem_innerWeakSubdiff_iff_toDual
  rw [hpre]
  exact (isClosed_weakSubdiff f x₀).preimage
    (((innerSL ℝ).continuous.comp continuous_fst).prodMk continuous_snd)

/-- At every point `x₀ : H`, `innerWeakSubdiff f x₀` is convex in `H × ℝ`. -/
theorem convex_innerWeakSubdiff (f : H → EReal) (x₀ : H) : Convex ℝ (innerWeakSubdiff f x₀) := by
  let L : (H × ℝ) →ₗ[ℝ] (StrongDual ℝ H × ℝ) := (innerSL ℝ).toLinearMap.prodMap LinearMap.id
  have hpre : innerWeakSubdiff f x₀ = L ⁻¹' weakSubdiff f x₀ := by
    ext p
    exact mem_innerWeakSubdiff_iff_toDual
  rw [hpre]
  exact (convex_weakSubdiff f x₀).linear_preimage L

/-- Inner-product conic supporting function `x ↦ y₀ + ⟪v, x - x₀⟫_ℝ - c * ‖x - x₀‖`. -/
@[expose] def innerConicSupportFun (x₀ : H) (y₀ : ℝ) (v : H) (c : ℝ) (x : H) : ℝ :=
  y₀ + ⟪v, x - x₀⟫_ℝ - c * ‖x - x₀‖

/-- Definitional unfolding of `VariationalAnalysis.innerConicSupportFun`. -/
theorem innerConicSupportFun_def (x₀ : H) (y₀ : ℝ) (v : H) (c : ℝ) (x : H) :
    innerConicSupportFun x₀ y₀ v c x = y₀ + ⟪v, x - x₀⟫_ℝ - c * ‖x - x₀‖ := rfl

/-- Evaluation formula for `VariationalAnalysis.innerConicSupportFun`. -/
@[simp]
theorem innerConicSupportFun_apply (x₀ : H) (y₀ : ℝ) (v : H) (c : ℝ) (x : H) :
    innerConicSupportFun x₀ y₀ v c x = y₀ + ⟪v, x - x₀⟫_ℝ - c * ‖x - x₀‖ := rfl

/-- `innerConicSupportFun x₀ y₀ v c` agrees with `conicSupportFun x₀ y₀ (innerSL ℝ v) c`. -/
theorem innerConicSupportFun_eq_conicSupportFun (x₀ : H) (y₀ : ℝ) (v : H) (c : ℝ) (x : H) :
    innerConicSupportFun x₀ y₀ v c x = conicSupportFun x₀ y₀ (innerSL ℝ v) c x := rfl

end InnerProduct

end Definitions

/-! ### Global Optimality, Conic Support, and Existence Criteria -/

section OptimalityAndExistence

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global optimality via the weak subdifferential: at a finite point `f x₀`,
`(0, 0) ∈ weakSubdiff f x₀` iff `f` attains its global minimum on `E` at `x₀`. -/
theorem zero_mem_weakSubdiff_iff_isMinOn {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    ((0 : StrongDual ℝ E), (0 : ℝ)) ∈ weakSubdiff f x₀ ↔ IsMinOn f Set.univ x₀ := by
  rw [mem_weakSubdiff_iff, isMinOn_univ_iff]
  simp [hbot, htop, EReal.coe_toReal]

/-- Conic support characterization of the weak subdifferential: at a finite point `f x₀`,
`(ξ, c) ∈ weakSubdiff f x₀` iff `0 ≤ c`, `epigraph f ⊆ epigraph g`, and
`(x₀, (f x₀).toReal) ∈ closure (epigraph f) ∩ Set.graphOn g Set.univ`, where
`g := conicSupportFun x₀ (f x₀).toReal ξ c`. -/
theorem mem_weakSubdiff_iff_epigraph_subset {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) {ξ : StrongDual ℝ E} {c : ℝ} :
    (ξ, c) ∈ weakSubdiff f x₀ ↔
      0 ≤ c ∧
        epigraph f ⊆ epigraph (fun x ↦ (conicSupportFun x₀ (f x₀).toReal ξ c x : EReal)) ∧
        (x₀, (f x₀).toReal) ∈
          closure (epigraph f) ∩ Set.graphOn (conicSupportFun x₀ (f x₀).toReal ξ c) Set.univ := by
  constructor
  · rintro ⟨_, _, hc, hle⟩
    refine ⟨hc, fun ⟨x, r⟩ hxr ↦ ?_, subset_closure ?_, x₀, mem_univ x₀, by simp⟩
    · rw [mem_epigraph_iff] at hxr ⊢
      exact (hle x).trans hxr
    · rw [mem_epigraph_iff, EReal.coe_toReal htop hbot]
  · rintro ⟨hc, hepi, _⟩
    refine ⟨hbot, htop, hc, fun x ↦ ?_⟩
    cases hfx : f x with
    | top => exact le_top
    | bot =>
      exfalso
      have hsub := hepi (show (x, conicSupportFun x₀ (f x₀).toReal ξ c x - 1) ∈ epigraph f by
        rw [mem_epigraph_iff, hfx]
        exact bot_le)
      rw [mem_epigraph_iff, EReal.coe_le_coe_iff] at hsub
      linarith
    | coe r =>
      have hsub := hepi (show (x, r) ∈ epigraph f by rw [mem_epigraph_iff, hfx])
      rwa [mem_epigraph_iff] at hsub

/-- Existence for positively homogeneous functionals bounded below near `0`: if `f : E → EReal`
satisfies `f 0 = 0`, positive homogeneity for `t > 0`, and `(M : EReal) ≤ f u` on some
neighborhood `U ∈ 𝓝 0`, then `weakSubdiff f 0` is nonempty. -/
theorem nonempty_weakSubdiff_zero_of_posHom_bddBelow {f : E → EReal}
    (hf0 : f 0 = 0)
    (hhom : ∀ (x : E) {t : ℝ}, 0 < t → f (t • x) = (t : EReal) * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, ∀ u ∈ U, (M : EReal) ≤ f u) :
    (weakSubdiff f 0).Nonempty := by
  -- Step 1: Extract a ball `Metric.ball 0 r` where `f ≥ M` (forcing `M ≤ 0`) and set `c = -2M / r`.
  rcases hbdd with ⟨U, hU, M, hM⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU
  have hM_ball : ∀ u ∈ Metric.ball (0 : E) r, (M : EReal) ≤ f u := fun u hu ↦ hM u (hr_ball hu)
  have hM_le_zero : M ≤ 0 := EReal.coe_le_coe_iff.mp (by
    simpa [hf0] using hM_ball 0 (Metric.mem_ball_self hr_pos))
  let c : ℝ := -(2 * M) / r
  refine ⟨((0 : StrongDual ℝ E), c), hf0 ▸ EReal.coe_ne_bot 0, hf0 ▸ EReal.coe_ne_top 0,
    div_nonneg (by linarith) hr_pos.le, fun x ↦ ?_⟩
  simp only [sub_zero, zero_apply, add_zero, hf0, EReal.toReal_zero, zero_sub]
  -- Step 2: Handle `‖x‖ = 0`, where arbitrary positive rescalings stay in `Metric.ball 0 r`.
  by_cases hx_norm : ‖x‖ = 0
  · simp only [hx_norm, mul_zero, neg_zero, EReal.coe_zero]
    exact nonneg_of_norm_eq_zero_of_posHom_bddBelow hhom hr_pos hM_ball hx_norm
  -- Step 3: For `‖x‖ > 0`, scale `x` by `t = r / (2 * ‖x‖)` into `Metric.ball 0 r`.
  have hx_pos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx_norm
  let t : ℝ := r / (2 * ‖x‖)
  have ht_pos : 0 < t := by positivity
  have hball : t • x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      show t * ‖x‖ = r / 2 by dsimp only [t]; field_simp [hx_pos.ne']]
    exact half_lt_self hr_pos
  have hM_tx : (M : EReal) ≤ (t : EReal) * f x := (hhom x ht_pos) ▸ hM_ball (t • x) hball
  cases hfx : f x with
  | top => exact le_top
  | bot =>
    exfalso
    rw [hfx, EReal.coe_mul_bot_of_pos ht_pos] at hM_tx
    exact EReal.coe_ne_bot M (le_bot_iff.mp hM_tx)
  | coe y =>
    rw [hfx, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hM_tx
    rw [EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_right hM_tx (by positivity : 0 ≤ 2 * ‖x‖ / r)
    have hleft : M * (2 * ‖x‖ / r) = -(c * ‖x‖) := by
      dsimp only [c]
      field_simp [hr_pos.ne']
    have hright : (t * y) * (2 * ‖x‖ / r) = y := by
      dsimp only [t]
      field_simp [hr_pos.ne', hx_pos.ne']
    linarith

/-- Cone-restricted positively homogeneous existence criterion: on a cone `S` (`0 ∈ S` and
`t • x ∈ S` for `x ∈ S`, `t > 0`), if `f 0 = 0`, `f` is positively homogeneous on `S`, and `f` is
bounded below on `S ∩ U` for some `U ∈ 𝓝 0`, then `fun x ↦ if x ∈ S then f x else ⊤` has
nonempty weak subdifferential at `0`. -/
theorem nonempty_weakSubdiff_zero_of_posHom_bddBelow_on {S : Set E} [DecidablePred (· ∈ S)]
    {f : E → EReal} (h0S : (0 : E) ∈ S) (hcone : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S)
    (hf0 : f 0 = 0) (hhom : ∀ x ∈ S, ∀ t : ℝ, 0 < t → f (t • x) = (t : EReal) * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, ∀ u ∈ S ∩ U, (M : EReal) ≤ f u) :
    (weakSubdiff (fun x ↦ if x ∈ S then f x else ⊤) 0).Nonempty := by
  let g : E → EReal := fun x ↦ if x ∈ S then f x else ⊤
  have hg0 : g 0 = 0 := by simp [g, h0S, hf0]
  have hghom : ∀ (x : E) {t : ℝ}, 0 < t → g (t • x) = (t : EReal) * g x := fun x t ht ↦ by
    by_cases hx : x ∈ S
    · simp [g, hx, hcone x hx t ht, hhom x hx t ht]
    · have htx : t • x ∉ S := fun hmem ↦ hx (by
        have hback := hcone (t • x) hmem t⁻¹ (inv_pos.mpr ht)
        rwa [inv_smul_smul₀ ht.ne'] at hback)
      simp [g, hx, htx, EReal.coe_mul_top_of_pos ht]
  obtain ⟨U, hU, M, hM⟩ := hbdd
  refine nonempty_weakSubdiff_zero_of_posHom_bddBelow hg0 hghom ⟨U, hU, M, fun u hu ↦ ?_⟩
  by_cases huS : u ∈ S
  · simpa [g, huS] using hM u ⟨huS, hu⟩
  · simp [huS]

/-- Nonemptiness of `weakSubdiff f x₀` is equivalent to `IsLowerLipschitzAt f x₀`. -/
theorem nonempty_weakSubdiff_iff_isLowerLipschitzAt {f : E → EReal} {x₀ : E} :
    (weakSubdiff f x₀).Nonempty ↔ IsLowerLipschitzAt f x₀ := by
  constructor
  · rintro ⟨⟨ξ, c⟩, hbot, htop, hc, hle⟩
    refine ⟨hbot, htop, ‖ξ‖ + c + 1, by positivity, fun x ↦ ?_⟩
    have hxi := neg_opNorm_mul_norm_le ξ (x - x₀)
    exact (EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg (x - x₀)])).trans (hle x)
  · rintro ⟨hbot, htop, L, hL_pos, hL⟩
    refine ⟨((0 : StrongDual ℝ E), L), hbot, htop, hL_pos.le, fun x ↦ ?_⟩
    simpa only [zero_apply, add_zero] using hL x

/-- Lower Lipschitzness at `x₀` guarantees `(weakSubdiff f x₀).Nonempty`. -/
theorem nonempty_weakSubdiff_of_isLowerLipschitzAt {f : E → EReal} {x₀ : E}
    (hf : IsLowerLipschitzAt f x₀) : (weakSubdiff f x₀).Nonempty :=
  nonempty_weakSubdiff_iff_isLowerLipschitzAt.mpr hf

end Seminormed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Global optimality via `innerWeakSubdiff`: at a finite point `f x₀`,
`(0, 0) ∈ innerWeakSubdiff f x₀` iff `f` attains its global minimum on `H` at `x₀`. -/
theorem zero_mem_innerWeakSubdiff_iff_isMinOn {f : H → EReal} {x₀ : H}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    ((0 : H), (0 : ℝ)) ∈ innerWeakSubdiff f x₀ ↔ IsMinOn f Set.univ x₀ := by
  rw [mem_innerWeakSubdiff_iff_toDual, map_zero]
  exact zero_mem_weakSubdiff_iff_isMinOn hbot htop

/-- Nonemptiness of `innerWeakSubdiff f 0` for positively homogeneous functionals bounded below
on a neighborhood of `0`. -/
theorem nonempty_innerWeakSubdiff_zero_of_posHom_bddBelow {f : H → EReal}
    (hf0 : f 0 = 0)
    (hhom : ∀ (x : H) {t : ℝ}, 0 < t → f (t • x) = (t : EReal) * f x)
    (hbdd : ∃ U ∈ 𝓝 (0 : H), ∃ M : ℝ, ∀ u ∈ U, (M : EReal) ≤ f u) :
    (innerWeakSubdiff f 0).Nonempty := by
  obtain ⟨⟨ξ, c⟩, hbot, htop, hc, hle⟩ :=
    nonempty_weakSubdiff_zero_of_posHom_bddBelow hf0 hhom hbdd
  refine ⟨((0 : H), ‖ξ‖ + c), hbot, htop, add_nonneg (norm_nonneg _) hc, fun x ↦ ?_⟩
  simp only [sub_zero, inner_zero_left, add_zero]
  have hxi := neg_opNorm_mul_norm_le ξ x
  have hsub : (((f 0).toReal - (‖ξ‖ + c) * ‖x‖ : ℝ) : EReal) ≤
      (((f 0).toReal + ξ x - c * ‖x‖ : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg x])
  exact hsub.trans (by simpa only [sub_zero] using hle x)

/-- Nonemptiness of `innerWeakSubdiff f x₀` is equivalent to `IsLowerLipschitzAt f x₀`. -/
theorem nonempty_innerWeakSubdiff_iff_isLowerLipschitzAt {f : H → EReal} {x₀ : H} :
    (innerWeakSubdiff f x₀).Nonempty ↔ IsLowerLipschitzAt f x₀ := by
  constructor
  · rintro ⟨p, hp⟩
    exact nonempty_weakSubdiff_iff_isLowerLipschitzAt.mp
      ⟨(innerSL ℝ p.1, p.2), mem_innerWeakSubdiff_iff_toDual.mp hp⟩
  · rintro ⟨hbot, htop, L, hL_pos, hL⟩
    refine ⟨((0 : H), L), ?_⟩
    rw [mem_innerWeakSubdiff_iff_toDual, map_zero]
    refine ⟨hbot, htop, hL_pos.le, fun x ↦ ?_⟩
    simpa only [zero_apply, add_zero] using hL x

/-- Lower Lipschitzness at `x₀` guarantees `(innerWeakSubdiff f x₀).Nonempty`. -/
theorem nonempty_innerWeakSubdiff_of_isLowerLipschitzAt {f : H → EReal} {x₀ : H}
    (hf : IsLowerLipschitzAt f x₀) : (innerWeakSubdiff f x₀).Nonempty :=
  nonempty_innerWeakSubdiff_iff_isLowerLipschitzAt.mpr hf

end InnerProduct

end OptimalityAndExistence

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Exact characterization of `weakSubdiff` for `x ↦ |x|` on `ℝ` at `0`: `(ξ, c)` lies in the
weak subdifferential iff `0 ≤ c` and `|ξ 1| ≤ c + 1`. -/
theorem weakSubdiff_abs_zero :
    weakSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 =
      {p : StrongDual ℝ ℝ × ℝ | 0 ≤ p.2 ∧ |p.1 1| ≤ p.2 + 1} := by
  ext ⟨ξ, c⟩
  simp only [mem_weakSubdiff_coe_iff, mem_ofPred_eq, sub_zero, abs_zero, zero_add]
  constructor
  · rintro ⟨hc, hle⟩
    refine ⟨hc, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hm := hle (-1)
      have hξm : ξ (-1) = -ξ 1 := ξ.map_neg (1 : ℝ)
      rw [hξm, abs_neg, abs_one, Real.norm_eq_abs, abs_neg, abs_one, mul_one] at hm
      linarith
    · have hp := hle 1
      rw [abs_one, Real.norm_eq_abs, abs_one, mul_one] at hp
      linarith
  · rintro ⟨hc, habs⟩
    refine ⟨hc, fun x ↦ ?_⟩
    have hξ : ξ x = x * ξ 1 := by simpa [smul_eq_mul] using ξ.map_smul x (1 : ℝ)
    rw [hξ, Real.norm_eq_abs]
    have hmul : x * ξ 1 ≤ |x| * |ξ 1| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hbound : |x| * |ξ 1| ≤ |x| * (c + 1) := mul_le_mul_of_nonneg_left habs (abs_nonneg x)
    linarith

/-- Inner-product characterization of `innerWeakSubdiff` for `x ↦ |x|` on `ℝ` at `0`. -/
theorem innerWeakSubdiff_abs_zero :
    innerWeakSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| ≤ p.2 + 1} := by
  ext ⟨v, c⟩
  rw [mem_innerWeakSubdiff_iff_toDual, weakSubdiff_abs_zero]
  simp [innerSL_apply_apply]

/-- The cusp function `x ↦ -Real.sqrt |x|` on `ℝ` has empty `weakSubdiff` at `0` because it fails
lower Lipschitz continuity at `0`. -/
theorem weakSubdiff_neg_sqrt_abs_zero_eq_empty :
    weakSubdiff (fun x : ℝ ↦ ((-Real.sqrt |x| : ℝ) : EReal)) 0 = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun p hp ↦
    not_isLowerLipschitzAt_neg_sqrt_abs_zero
      (nonempty_weakSubdiff_iff_isLowerLipschitzAt.mp ⟨p, hp⟩)

/-- The cusp function `x ↦ -Real.sqrt |x|` on `ℝ` has empty `innerWeakSubdiff` at `0`. -/
theorem innerWeakSubdiff_neg_sqrt_abs_zero_eq_empty :
    innerWeakSubdiff (fun x : ℝ ↦ ((-Real.sqrt |x| : ℝ) : EReal)) 0 = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hp ↦
    Set.notMem_empty _
      (weakSubdiff_neg_sqrt_abs_zero_eq_empty ▸ mem_innerWeakSubdiff_iff_toDual.mp hp)

end Witnesses

end VariationalAnalysis
