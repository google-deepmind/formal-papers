module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.NonlinearProgramming.QuadraticRatio
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Surrogates, Penalty Reformulations, and Alternating Descent

Reusable optimization infrastructure for fractional programming, successive convex
approximation (SCA), quadratic binary penalties, smooth inequality Augmented Lagrangians, and
monotone block/majorization-minimization (MM) descent:

1. **Concavity and convexity compositions on real vector spaces**:
   - Concavity of `x ↦ Real.sqrt (c * x)` on `Set.Ici 0` (`Optimization.concaveOn_Ici_sqrt_mul`)
     and compositions `x ↦ Real.sqrt (c * g x)` (`Optimization.concaveOn_sqrt_mul_comp`).
   - Concavity of `Real.log ∘ g` (`Optimization.concaveOn_log_comp`) and
     `x ↦ Real.logb b (g x)` for `1 < b` (`Optimization.concaveOn_logb_comp`) on the strictly
     positive locus `{x ∈ C | 0 < g x}` of a concave function `g` on a convex set `C`.
   - Convexity and antitonicity of `r ↦ 1 / r` (`Optimization.convexOn_Ioi_inv`,
     `Optimization.antitoneOn_Ioi_inv`) and `r ↦ 1 / r ^ 2` (`Optimization.convexOn_Ioi_inv_sq`,
     `Optimization.antitoneOn_Ioi_inv_sq`) on `Set.Ioi (0 : ℝ)`, composition
     `x ↦ 1 / (R x) ^ 2` for concave `R` (`Optimization.convexOn_inv_sq_comp`), and convexity of
     `f ↦ c / f` for `0 ≤ c` (`Optimization.convexOn_Ioi_const_div`,
     `Optimization.convexOn_const_div_comp`).
2. **Continuous quadratic characterization of binary scalars** (building on
   `Optimization.sub_sq_nonneg_of_mem_Icc` from
   `PaperLib.Optimization.NonlinearProgramming.QuadraticRatio` and `Optimization.IsBinary` from
   `PaperLib.Optimization.BigM.IntervalIndicator`):
   - Strict positivity on `Set.Ioo 0 1` (`Optimization.sub_sq_pos_of_mem_Ioo`), global concavity
     (`Optimization.concaveOn_sub_sq`), and exact equivalence between `Optimization.IsBinary x`
     and `0 ≤ x ∧ x ≤ 1 ∧ x - x ^ 2 ≤ 0` (`Optimization.isBinary_iff_mem_Icc_and_sub_sq_nonpos`,
     `Optimization.sub_sq_eq_zero_iff_isBinary`).
3. **Smooth inequality Augmented Lagrangian term and dual update**:
   - `Optimization.ineqAugLagTerm`, `Optimization.ineqAugLagUpdate`, lower bound
     `- (μ ^ 2 / (2 * ψ)) ≤ ineqAugLagTerm ψ μ g` (`Optimization.ineqAugLagTerm_ge`),
     nonpositivity for feasible `g ≤ 0` and `0 ≤ μ`
     (`Optimization.ineqAugLagTerm_nonpos_of_nonpos`), active/inactive piecewise formulas
     (`Optimization.ineqAugLagTerm_eq_of_add_mul_nonneg`,
     `Optimization.ineqAugLagTerm_eq_of_add_mul_nonpos`,
     `Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos`,
     `Optimization.ineqAugLagTerm_eq_zero_of_add_mul_nonpos`), monotonicity
     (`Optimization.monotone_ineqAugLagTerm`), and global/composite convexity
     (`Optimization.convexOn_ineqAugLagTerm`, `Optimization.convexOn_ineqAugLagTerm_comp`).
4. **Block alternating minimization and MM descent**:
   - Single-cycle and sequence antitonicity for constrained two-block alternating minimization
     (`Optimization.alternatingMin_step_le`, `Optimization.alternatingMin_antitone`) and
     majorization-minimization descent (`Optimization.mmSurrogate_step_le`,
     `Optimization.mmSurrogate_step_le_of_isMinOn`, `Optimization.mmSurrogate_antitone`).

## Main declarations

- `Optimization.concaveOn_Ici_sqrt_mul`, `Optimization.concaveOn_sqrt_mul_comp`,
  `Optimization.concaveOn_log_comp`, `Optimization.concaveOn_logb_comp`,
  `Optimization.convexOn_Ioi_inv`, `Optimization.antitoneOn_Ioi_inv`,
  `Optimization.convexOn_Ioi_inv_sq`, `Optimization.antitoneOn_Ioi_inv_sq`,
  `Optimization.convexOn_inv_sq_comp`, `Optimization.convexOn_Ioi_const_div`,
  `Optimization.convexOn_const_div_comp`.
- `Optimization.sub_sq_pos_of_mem_Ioo`, `Optimization.concaveOn_sub_sq`,
  `Optimization.isBinary_iff_mem_Icc_and_sub_sq_nonpos`, `Optimization.sub_sq_eq_zero_iff_isBinary`.
- `Optimization.ineqAugLagTerm`, `Optimization.ineqAugLagUpdate`,
  `Optimization.ineqAugLagTerm_def`, `Optimization.ineqAugLagUpdate_def`,
  `Optimization.ineqAugLagUpdate_nonneg`, `Optimization.ineqAugLagTerm_ge`,
  `Optimization.ineqAugLagTerm_nonpos_of_nonpos`,
  `Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos`,
  `Optimization.ineqAugLagTerm_eq_of_add_mul_nonpos`,
  `Optimization.ineqAugLagTerm_eq_zero_of_add_mul_nonpos`,
  `Optimization.ineqAugLagTerm_zero_eq_zero_of_nonpos`,
  `Optimization.ineqAugLagTerm_eq_of_add_mul_nonneg`,
  `Optimization.exists_ineqAugLagTerm_add_mul_nonpos_ne_zero`,
  `Optimization.monotone_ineqAugLagTerm`, `Optimization.convexOn_ineqAugLagTerm`,
  `Optimization.convexOn_ineqAugLagTerm_comp`.
- `Optimization.alternatingMin_step_le`, `Optimization.alternatingMin_antitone`,
  `Optimization.mmSurrogate_step_le`, `Optimization.mmSurrogate_step_le_of_isMinOn`,
  `Optimization.mmSurrogate_antitone`.

## Branch Behavior Notes

For `Optimization.ineqAugLagTerm ψ μ g = ((max 0 (μ + ψ * g)) ^ 2 - μ ^ 2) / (2 * ψ)` with
`0 < ψ`, the inactive branch `μ + ψ * g ≤ 0` evaluates to `- (μ ^ 2 / (2 * ψ))`
(`Optimization.ineqAugLagTerm_eq_of_add_mul_nonpos`) rather than `0` unless `μ = 0`
(`Optimization.ineqAugLagTerm_eq_zero_of_add_mul_nonpos`), whereas the dual multiplier update
`Optimization.ineqAugLagUpdate ψ μ g` vanishes
(`Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos`); see
`Optimization.exists_ineqAugLagTerm_add_mul_nonpos_ne_zero`.

## References

* Sheyda Zarandi, Hina Tabassum, *Delay Minimization in Sliced Multi-Cell Mobile Edge Computing
  (MEC) Systems*, arXiv:2101.03405 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Optimization

/-! ### 1. Concavity and Convexity Compositions on Real Vector Spaces -/

section ConcaveConvexCompositions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma convex_combo_pos_of_pos {a b u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * u + b * v := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)

private lemma convex_pos_locus {C : Set E} {g : E → ℝ}
    (hC : Convex ℝ C) (hg : ConcaveOn ℝ C g) :
    Convex ℝ {x ∈ C | 0 < g x} := by
  intro x hx y hy a b ha hb hab
  exact ⟨hC hx.1 hy.1 ha hb hab,
    (convex_combo_pos_of_pos hx.2 hy.2 ha hb hab).trans_le (hg.2 hx.1 hy.1 ha hb hab)⟩

/-- For `0 ≤ c`, `x ↦ Real.sqrt (c * x)` is concave on `Set.Ici 0`. -/
theorem concaveOn_Ici_sqrt_mul {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.sqrt (c * x)) := by
  refine (Real.strictConcaveOn_sqrt.concaveOn.smul (Real.sqrt_nonneg c)).congr fun x _ ↦ ?_
  exact (Real.sqrt_mul hc x).symm

/-- If `g` is concave on a convex set `C` and `0 ≤ c`, then `x ↦ Real.sqrt (c * g x)` is concave
on `{x ∈ C | 0 ≤ g x}`. -/
theorem concaveOn_sqrt_mul_comp {C : Set E} {g : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hC : Convex ℝ C) (hg : ConcaveOn ℝ C g) :
    ConcaveOn ℝ {x ∈ C | 0 ≤ g x} (fun x ↦ Real.sqrt (c * g x)) := by
  have hS : Convex ℝ {x ∈ C | 0 ≤ g x} := by
    intro x hx y hy a b ha hb hab
    refine ⟨hC hx.1 hy.1 ha hb hab, ?_⟩
    have hnonneg : 0 ≤ a * g x + b * g y := add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
    exact hnonneg.trans (hg.2 hx.1 hy.1 ha hb hab)
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hnonneg : 0 ≤ a * g x + b * g y := add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  calc
    a • Real.sqrt (c * g x) + b • Real.sqrt (c * g y)
        ≤ Real.sqrt (c * (a * g x + b * g y)) :=
          (concaveOn_Ici_sqrt_mul hc).2 hx.2 hy.2 ha hb hab
    _ ≤ Real.sqrt (c * g (a • x + b • y)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hg.2 hx.1 hy.1 ha hb hab) hc)

/-- If `g` is concave on a convex set `C`, then `Real.log ∘ g` is concave on `{x ∈ C | 0 < g x}`.
-/
theorem concaveOn_log_comp {C : Set E} {g : E → ℝ}
    (hC : Convex ℝ C) (hg : ConcaveOn ℝ C g) :
    ConcaveOn ℝ {x ∈ C | 0 < g x} (Real.log ∘ g) := by
  refine ⟨convex_pos_locus hC hg, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : 0 < a * g x + b * g y := convex_combo_pos_of_pos hx.2 hy.2 ha hb hab
  calc
    a • (Real.log ∘ g) x + b • (Real.log ∘ g) y
        = a * Real.log (g x) + b * Real.log (g y) := rfl
    _ ≤ Real.log (a * g x + b * g y) :=
        strictConcaveOn_log_Ioi.concaveOn.2 hx.2 hy.2 ha hb hab
    _ ≤ Real.log (g (a • x + b • y)) :=
        Real.log_le_log hcomb (hg.2 hx.1 hy.1 ha hb hab)

/-- If `g` is concave on a convex set `C` and `1 < b`, then `x ↦ Real.logb b (g x)` is concave on
`{x ∈ C | 0 < g x}`. -/
theorem concaveOn_logb_comp {C : Set E} {g : E → ℝ} {b : ℝ}
    (hb : 1 < b) (hC : Convex ℝ C) (hg : ConcaveOn ℝ C g) :
    ConcaveOn ℝ {x ∈ C | 0 < g x} (fun x ↦ Real.logb b (g x)) := by
  have hinv : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb).le
  refine ((concaveOn_log_comp hC hg).smul hinv).congr fun x _ ↦ ?_
  simp [Real.logb, div_eq_inv_mul]

/-- The reciprocal map `r ↦ 1 / r` is convex on `Set.Ioi (0 : ℝ)`. -/
theorem convexOn_Ioi_inv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ 1 / r) := by
  refine (strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn.congr fun r _ ↦ ?_
  simp [one_div]

/-- The reciprocal map `r ↦ 1 / r` is antitone on `Set.Ioi (0 : ℝ)`. -/
theorem antitoneOn_Ioi_inv : AntitoneOn (fun r : ℝ ↦ 1 / r) (Set.Ioi (0 : ℝ)) :=
  fun _ hx _ _ hxy ↦ one_div_le_one_div_of_le hx hxy

/-- The inverse-square map `r ↦ 1 / r ^ 2` is convex on `Set.Ioi (0 : ℝ)`. -/
theorem convexOn_Ioi_inv_sq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ 1 / r ^ 2) := by
  refine (strictConvexOn_zpow (m := -2) (by decide) (by decide)).convexOn.congr fun r _ ↦ ?_
  dsimp only
  rw [zpow_neg, zpow_two, one_div]
  ring

/-- The inverse-square map `r ↦ 1 / r ^ 2` is antitone on `Set.Ioi (0 : ℝ)`. -/
theorem antitoneOn_Ioi_inv_sq : AntitoneOn (fun r : ℝ ↦ 1 / r ^ 2) (Set.Ioi (0 : ℝ)) := by
  intro x hx y _ hxy
  exact one_div_le_one_div_of_le (sq_pos_of_pos hx) (sq_le_sq' (by linarith [hx.le]) hxy)

/-- If `R` is concave on a convex set `C`, then `x ↦ 1 / (R x) ^ 2` is convex on
`{x ∈ C | 0 < R x}`. -/
theorem convexOn_inv_sq_comp {C : Set E} {R : E → ℝ}
    (hC : Convex ℝ C) (hR : ConcaveOn ℝ C R) :
    ConvexOn ℝ {x ∈ C | 0 < R x} (fun x ↦ 1 / (R x) ^ 2) := by
  refine ⟨convex_pos_locus hC hR, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : 0 < a * R x + b * R y := convex_combo_pos_of_pos hx.2 hy.2 ha hb hab
  calc
    1 / (R (a • x + b • y)) ^ 2
        ≤ 1 / (a * R x + b * R y) ^ 2 :=
          antitoneOn_Ioi_inv_sq hcomb (hcomb.trans_le (hR.2 hx.1 hy.1 ha hb hab))
            (hR.2 hx.1 hy.1 ha hb hab)
    _ ≤ a * (1 / (R x) ^ 2) + b * (1 / (R y) ^ 2) :=
        convexOn_Ioi_inv_sq.2 hx.2 hy.2 ha hb hab

/-- For `0 ≤ c`, `f ↦ c / f` is convex on `Set.Ioi (0 : ℝ)`. -/
theorem convexOn_Ioi_const_div {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun f : ℝ ↦ c / f) := by
  refine (convexOn_Ioi_inv.smul hc).congr fun f _ ↦ ?_
  dsimp only
  rw [smul_eq_mul, div_eq_mul_one_div]
  ring

/-- For `0 ≤ c` and `f` concave on a convex set `C`, `x ↦ c / f x` is convex on
`{x ∈ C | 0 < f x}`. -/
theorem convexOn_const_div_comp {C : Set E} {f : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hC : Convex ℝ C) (hf : ConcaveOn ℝ C f) :
    ConvexOn ℝ {x ∈ C | 0 < f x} (fun x ↦ c / f x) := by
  refine ⟨convex_pos_locus hC hf, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : 0 < a * f x + b * f y := convex_combo_pos_of_pos hx.2 hy.2 ha hb hab
  calc
    c / f (a • x + b • y)
        = c * (1 / f (a • x + b • y)) := div_eq_mul_one_div c _
    _ ≤ c * (1 / (a * f x + b * f y)) :=
        mul_le_mul_of_nonneg_left
          (antitoneOn_Ioi_inv hcomb (hcomb.trans_le (hf.2 hx.1 hy.1 ha hb hab))
            (hf.2 hx.1 hy.1 ha hb hab)) hc
    _ = c / (a * f x + b * f y) := (div_eq_mul_one_div c _).symm
    _ ≤ a * (c / f x) + b * (c / f y) :=
        (convexOn_Ioi_const_div hc).2 hx.2 hy.2 ha hb hab

end ConcaveConvexCompositions

/-! ### 2. Continuous Quadratic Characterization of Binary Scalars -/

section BinaryQuadraticCharacterization

/-- For `x ∈ (0, 1)`, the quadratic binary penalty `x - x ^ 2` is strictly positive. -/
theorem sub_sq_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < x - x ^ 2 := by
  rcases hx with ⟨hx0, hx1⟩
  nlinarith

/-- The quadratic penalty `x ↦ x - x ^ 2` is concave on `ℝ`. -/
theorem concaveOn_sub_sq : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ x - x ^ 2) := by
  have hsq : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
    (Even.strictConvexOn_pow (by decide) (by decide)).convexOn
  exact ((concaveOn_id convex_univ).add hsq.neg).congr fun x _ ↦ by
    simp [sub_eq_add_neg]

/-- A real scalar `x` is binary (`IsBinary x`, i.e., `x ∈ {0, 1}`) if and only if
`0 ≤ x`, `x ≤ 1`, and `x - x ^ 2 ≤ 0`. -/
theorem isBinary_iff_mem_Icc_and_sub_sq_nonpos {x : ℝ} :
    IsBinary x ↔ (0 ≤ x ∧ x ≤ 1 ∧ x - x ^ 2 ≤ 0) := by
  rw [isBinary_iff, binary_iff_mem_Icc_and_sub_sq_le_zero, and_assoc]

/-- A real scalar `x` satisfies `x - x ^ 2 = 0` if and only if `IsBinary x`. -/
theorem sub_sq_eq_zero_iff_isBinary {x : ℝ} : x - x ^ 2 = 0 ↔ IsBinary x := by
  rw [sub_sq_eq_zero_iff, isBinary_iff]

end BinaryQuadraticCharacterization

/-! ### 3. Smooth Inequality Augmented Lagrangian Term and Dual Update -/

section InequalityAugLag

/-- Smooth inequality Augmented Lagrangian penalty term
`((max 0 (μ + ψ * g)) ^ 2 - μ ^ 2) / (2 * ψ)` for penalty parameter `ψ`, dual multiplier `μ`,
and constraint residual `g`. -/
@[expose]
noncomputable def ineqAugLagTerm (ψ μ g : ℝ) : ℝ :=
  ((max 0 (μ + ψ * g)) ^ 2 - μ ^ 2) / (2 * ψ)

/-- Projected dual multiplier update `max 0 (μ + ψ * g)` associated with `ineqAugLagTerm`. -/
@[expose]
noncomputable def ineqAugLagUpdate (ψ μ g : ℝ) : ℝ :=
  max 0 (μ + ψ * g)

/-- Definitional unfolding of `Optimization.ineqAugLagTerm`. -/
lemma ineqAugLagTerm_def (ψ μ g : ℝ) :
    ineqAugLagTerm ψ μ g = ((max 0 (μ + ψ * g)) ^ 2 - μ ^ 2) / (2 * ψ) :=
  rfl

/-- Definitional unfolding of `Optimization.ineqAugLagUpdate`. -/
lemma ineqAugLagUpdate_def (ψ μ g : ℝ) :
    ineqAugLagUpdate ψ μ g = max 0 (μ + ψ * g) :=
  rfl

/-- The updated dual multiplier `ineqAugLagUpdate ψ μ g` is always nonnegative. -/
@[simp]
theorem ineqAugLagUpdate_nonneg (ψ μ g : ℝ) : 0 ≤ ineqAugLagUpdate ψ μ g :=
  le_max_left 0 _

/-- For `0 < ψ`, `ineqAugLagTerm ψ μ g` is bounded below by `- (μ ^ 2 / (2 * ψ))`. -/
theorem ineqAugLagTerm_ge {ψ μ g : ℝ} (hψ : 0 < ψ) :
    - (μ ^ 2 / (2 * ψ)) ≤ ineqAugLagTerm ψ μ g := by
  rw [ineqAugLagTerm_def, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (max 0 (μ + ψ * g))]) (by positivity)

/-- For `0 < ψ`, `0 ≤ μ`, and feasible constraint value `g ≤ 0`, `ineqAugLagTerm ψ μ g ≤ 0`. -/
theorem ineqAugLagTerm_nonpos_of_nonpos {ψ μ g : ℝ}
    (hψ : 0 < ψ) (hμ : 0 ≤ μ) (hg : g ≤ 0) :
    ineqAugLagTerm ψ μ g ≤ 0 := by
  rw [ineqAugLagTerm_def]
  have hmax_le : max 0 (μ + ψ * g) ≤ μ := max_le hμ (by nlinarith)
  have hsq : (max 0 (μ + ψ * g)) ^ 2 ≤ μ ^ 2 :=
    sq_le_sq' (by linarith [le_max_left (0 : ℝ) (μ + ψ * g)]) hmax_le
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by positivity)

/-- In the inactive regime `μ + ψ * g ≤ 0`, the updated multiplier vanishes. -/
theorem ineqAugLagUpdate_eq_zero_of_add_mul_nonpos {ψ μ g : ℝ} (h : μ + ψ * g ≤ 0) :
    ineqAugLagUpdate ψ μ g = 0 :=
  max_eq_left h

/-- In the inactive regime `μ + ψ * g ≤ 0` with `0 < ψ`, `ineqAugLagTerm ψ μ g` saturates at
`- (μ ^ 2 / (2 * ψ))`. -/
theorem ineqAugLagTerm_eq_of_add_mul_nonpos {ψ μ g : ℝ} (_ : 0 < ψ) (h : μ + ψ * g ≤ 0) :
    ineqAugLagTerm ψ μ g = - (μ ^ 2 / (2 * ψ)) := by
  rw [ineqAugLagTerm_def, max_eq_left h, zero_pow two_ne_zero, zero_sub, neg_div]

/-- When `0 < ψ`, `μ = 0`, and `μ + ψ * g ≤ 0`, `ineqAugLagTerm ψ μ g = 0`. -/
theorem ineqAugLagTerm_eq_zero_of_add_mul_nonpos {ψ μ g : ℝ}
    (hψ : 0 < ψ) (hμ : μ = 0) (h : μ + ψ * g ≤ 0) :
    ineqAugLagTerm ψ μ g = 0 := by
  rw [ineqAugLagTerm_eq_of_add_mul_nonpos hψ h, hμ]
  simp

/-- For zero dual multiplier `μ = 0`, `0 < ψ`, and feasible `g ≤ 0`, `ineqAugLagTerm ψ 0 g = 0`. -/
theorem ineqAugLagTerm_zero_eq_zero_of_nonpos {ψ g : ℝ} (hψ : 0 < ψ) (hg : g ≤ 0) :
    ineqAugLagTerm ψ 0 g = 0 :=
  ineqAugLagTerm_eq_zero_of_add_mul_nonpos hψ rfl (by nlinarith)

/-- In the active regime `0 ≤ μ + ψ * g` with `0 < ψ`, `ineqAugLagTerm ψ μ g` expands to
`μ * g + (ψ / 2) * g ^ 2`. -/
theorem ineqAugLagTerm_eq_of_add_mul_nonneg {ψ μ g : ℝ}
    (hψ : 0 < ψ) (h : 0 ≤ μ + ψ * g) :
    ineqAugLagTerm ψ μ g = μ * g + (ψ / 2) * g ^ 2 := by
  rw [ineqAugLagTerm_def, max_eq_right h]
  field_simp
  ring

/-- Sharpness witness: when `μ ≠ 0` and `μ + ψ * g ≤ 0`,
`ineqAugLagTerm ψ μ g = - (μ ^ 2 / (2 * ψ))` need not vanish. -/
theorem exists_ineqAugLagTerm_add_mul_nonpos_ne_zero :
    ∃ ψ μ g : ℝ, 0 < ψ ∧ μ + ψ * g ≤ 0 ∧ ineqAugLagTerm ψ μ g ≠ 0 := by
  refine ⟨1, 1, -1, by norm_num, by norm_num, ?_⟩
  rw [ineqAugLagTerm_def]
  norm_num

/-- For `0 < ψ`, `g ↦ ineqAugLagTerm ψ μ g` is monotone on `ℝ`. -/
theorem monotone_ineqAugLagTerm {ψ μ : ℝ} (hψ : 0 < ψ) :
    Monotone (ineqAugLagTerm ψ μ) := by
  intro g₁ g₂ hg
  rw [ineqAugLagTerm_def, ineqAugLagTerm_def]
  have hmax : max 0 (μ + ψ * g₁) ≤ max 0 (μ + ψ * g₂) :=
    max_le_max_left 0 (by nlinarith)
  have hsq : (max 0 (μ + ψ * g₁)) ^ 2 ≤ (max 0 (μ + ψ * g₂)) ^ 2 :=
    sq_le_sq' (by linarith [le_max_left (0 : ℝ) (μ + ψ * g₁)]) hmax
  exact div_le_div_of_nonneg_right (sub_le_sub_right hsq _) (by positivity)

/-- For `0 < ψ`, `g ↦ ineqAugLagTerm ψ μ g` is convex on `Set.univ`. -/
theorem convexOn_ineqAugLagTerm {ψ μ : ℝ} (hψ : 0 < ψ) :
    ConvexOn ℝ Set.univ (ineqAugLagTerm ψ μ) := by
  have hpos : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max 0 t) :=
    (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_id convex_univ)
  have hsq : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ 2) :=
    (strictConvexOn_pow (by decide)).convexOn
  have hmax_sq : ConvexOn ℝ Set.univ (fun g : ℝ ↦ (max 0 (μ + ψ * g)) ^ 2) := by
    refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : μ + ψ * (a * g₁ + b * g₂) = a * (μ + ψ * g₁) + b * (μ + ψ * g₂) := by
      calc
        μ + ψ * (a * g₁ + b * g₂) = (a + b) * μ + ψ * (a * g₁ + b * g₂) := by rw [hab, one_mul]
        _ = a * (μ + ψ * g₁) + b * (μ + ψ * g₂) := by ring
    have h1 : max 0 (μ + ψ * (a * g₁ + b * g₂)) ≤
        a * max 0 (μ + ψ * g₁) + b * max 0 (μ + ψ * g₂) := by
      rw [hlin]
      exact hpos.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have h2 : (max 0 (μ + ψ * (a * g₁ + b * g₂))) ^ 2 ≤
        (a * max 0 (μ + ψ * g₁) + b * max 0 (μ + ψ * g₂)) ^ 2 :=
      sq_le_sq' (by linarith [le_max_left (0 : ℝ) (μ + ψ * (a * g₁ + b * g₂))]) h1
    have h3 : (a * max 0 (μ + ψ * g₁) + b * max 0 (μ + ψ * g₂)) ^ 2 ≤
        a * (max 0 (μ + ψ * g₁)) ^ 2 + b * (max 0 (μ + ψ * g₂)) ^ 2 :=
      hsq.2 (le_max_left 0 _) (le_max_left 0 _) ha hb hab
    exact h2.trans h3
  refine ((hmax_sq.add_const (- μ ^ 2)).smul (by positivity : 0 ≤ (2 * ψ)⁻¹)).congr
    fun g _ ↦ ?_
  simp [ineqAugLagTerm_def, div_eq_inv_mul, sub_eq_add_neg]

/-- If `g` is convex on a convex set `C` and `0 < ψ`, then `x ↦ ineqAugLagTerm ψ μ (g x)` is
convex on `C`. -/
theorem convexOn_ineqAugLagTerm_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {g : E → ℝ} {ψ μ : ℝ}
    (hψ : 0 < ψ) (hC : Convex ℝ C) (hg : ConvexOn ℝ C g) :
    ConvexOn ℝ C (fun x ↦ ineqAugLagTerm ψ μ (g x)) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  exact (monotone_ineqAugLagTerm hψ (hg.2 hx hy ha hb hab)).trans
    ((convexOn_ineqAugLagTerm hψ).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

end InequalityAugLag

/-! ### 4. Block Alternating Minimization and Majorization-Minimization Descent -/

section AlternatingAndMMDescent

/-- One full two-block alternating minimization cycle `(x₀, y₀) ↦ (x₀, y₁) ↦ (x₁, y₁)` on a
coupled feasible set `S` produces nonincreasing objective values at both half-steps. -/
theorem alternatingMin_step_le {α β : Type*} (f : α → β → ℝ) (S : Set (α × β))
    {x₀ x₁ : α} {y₀ y₁ : β}
    (h₀₀ : (x₀, y₀) ∈ S) (h₀₁ : (x₀, y₁) ∈ S)
    (hy₁ : IsMinOn (fun y ↦ f x₀ y) {y | (x₀, y) ∈ S} y₁)
    (hx₁ : IsMinOn (fun x ↦ f x y₁) {x | (x, y₁) ∈ S} x₁) :
    f x₁ y₁ ≤ f x₀ y₁ ∧ f x₀ y₁ ≤ f x₀ y₀ :=
  ⟨hx₁ h₀₁, hy₁ h₀₀⟩

/-- Exact two-block alternating minimization on a coupled feasible set `S` generates an antitone
sequence of objective values `n ↦ f (x n) (y n)`. -/
theorem alternatingMin_antitone {α β : Type*} (f : α → β → ℝ) (S : Set (α × β))
    (x : ℕ → α) (y : ℕ → β)
    (hxy : ∀ n, (x n, y n) ∈ S)
    (hxy' : ∀ n, (x n, y (n + 1)) ∈ S)
    (hy_min : ∀ n, IsMinOn (fun y' ↦ f (x n) y') {y' | (x n, y') ∈ S} (y (n + 1)))
    (hx_min : ∀ n, IsMinOn (fun x' ↦ f x' (y (n + 1))) {x' | (x', y (n + 1)) ∈ S} (x (n + 1))) :
    Antitone (fun n ↦ f (x n) (y n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hstep := alternatingMin_step_le f S (hxy n) (hxy' n) (hy_min n) (hx_min n)
  exact hstep.1.trans hstep.2

/-- Single-step Majorization-Minimization (MM) descent: if `g · z` majorizes `f` on `C` with
parameter domain `D`, is tight at `(x₀, z₁)`, and `g x₁ z₁ ≤ g x₀ z₁`, then `f x₁ ≤ f x₀`. -/
theorem mmSurrogate_step_le {α β : Type*} (f : α → ℝ) (g : α → β → ℝ)
    (C : Set α) (D : α → Set β)
    (hmaj : ∀ x ∈ C, ∀ z ∈ D x, f x ≤ g x z)
    {x₀ x₁ : α} {z₁ : β}
    (htight : g x₀ z₁ = f x₀)
    (hx₁ : x₁ ∈ C) (hz₁ : z₁ ∈ D x₁) (hdec : g x₁ z₁ ≤ g x₀ z₁) :
    f x₁ ≤ f x₀ :=
  calc
    f x₁ ≤ g x₁ z₁ := hmaj x₁ hx₁ z₁ hz₁
    _ ≤ g x₀ z₁ := hdec
    _ = f x₀ := htight

/-- Single-step Majorization-Minimization (MM) descent when `x₁` minimizes the tight surrogate
`x' ↦ g x' z₁` over `{x' ∈ C | z₁ ∈ D x'}`. -/
theorem mmSurrogate_step_le_of_isMinOn {α β : Type*} (f : α → ℝ) (g : α → β → ℝ)
    (C : Set α) (D : α → Set β)
    (hmaj : ∀ x ∈ C, ∀ z ∈ D x, f x ≤ g x z)
    {x₀ x₁ : α} {z₁ : β}
    (hx₀ : x₀ ∈ C) (hz₀ : z₁ ∈ D x₀) (htight : g x₀ z₁ = f x₀)
    (hx₁ : x₁ ∈ C) (hz₁ : z₁ ∈ D x₁)
    (hmin : IsMinOn (fun x' ↦ g x' z₁) {x' ∈ C | z₁ ∈ D x'} x₁) :
    f x₁ ≤ f x₀ :=
  mmSurrogate_step_le f g C D hmaj htight hx₁ hz₁ (hmin ⟨hx₀, hz₀⟩)

/-- Sequence Majorization-Minimization (MM) descent: if each iterate `x (n + 1)` minimizes the
tight surrogate `x' ↦ g x' (z (n + 1))` over `{x' ∈ C | z (n + 1) ∈ D x'}`, then
`n ↦ f (x n)` is antitone. -/
theorem mmSurrogate_antitone {α β : Type*} (f : α → ℝ) (g : α → β → ℝ)
    (C : Set α) (D : α → Set β)
    (hmaj : ∀ x ∈ C, ∀ z ∈ D x, f x ≤ g x z)
    (x : ℕ → α) (z : ℕ → β)
    (hx : ∀ n, x n ∈ C)
    (hz_prev : ∀ n, z (n + 1) ∈ D (x n))
    (htight : ∀ n, g (x n) (z (n + 1)) = f (x n))
    (hz_curr : ∀ n, z (n + 1) ∈ D (x (n + 1)))
    (hmin : ∀ n, IsMinOn (fun x' ↦ g x' (z (n + 1))) {x' ∈ C | z (n + 1) ∈ D x'} (x (n + 1))) :
    Antitone (fun n ↦ f (x n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  exact mmSurrogate_step_le_of_isMinOn f g C D hmaj (hx n) (hz_prev n) (htight n)
    (hx (n + 1)) (hz_curr n) (hmin n)

end AlternatingAndMMDescent

end Optimization
