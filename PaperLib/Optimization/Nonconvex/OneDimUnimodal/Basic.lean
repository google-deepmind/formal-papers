module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Unimodal Optimization and Epigraph Convexity

Foundational theory of one-dimensional unimodal and strictly unimodal minimization on compact real
intervals, epigraph characterization of convexity, the convexity-to-unimodality bridge,
bracket-elimination rules for derivative-free search, and concrete separation witnesses:

- Weak and strict unimodality predicates for minimization (`PaperLib.Optimization.IsUnimodalMinOn`,
  `PaperLib.Optimization.IsStrictUnimodalMinOn`) and maximization
  (`PaperLib.Optimization.IsUnimodalMaxOn`, `PaperLib.Optimization.IsStrictUnimodalMaxOn`, defined
  by sign-negation duality) with definitional, subinterval-permanence, global-optimality,
  strict-suboptimality, uniqueness, and reflection-duality APIs.
- Strict bracket-elimination rules for minimization
  (`PaperLib.Optimization.lt_right_of_le_of_isStrictUnimodalMinOn`,
  `PaperLib.Optimization.left_lt_of_le_of_isStrictUnimodalMinOn`, and subbracket unimodality
  transfer) and maximization (`PaperLib.Optimization.lt_right_of_ge_of_isStrictUnimodalMaxOn`,
  `PaperLib.Optimization.left_lt_of_ge_of_isStrictUnimodalMaxOn`).
- Restricted epigraphs (`PaperLib.Optimization.epigraphSet`), the epigraph characterization of
  convexity (`PaperLib.Optimization.convexOn_iff_convex_epigraphSet`), bridges from
  `(Strict)ConvexOn` to `(IsStrict)UnimodalMinOn`, and existence–uniqueness for continuous strictly
  convex functions on compact intervals
  (`PaperLib.Optimization.existsUnique_isStrictUnimodalMinOn_of_strictConvexOn`).
- Concrete non-vacuity and separation witnesses: shifted quadratics `(x - c) ^ 2` and
  `-(x - c) ^ 2`, the strictly unimodal non-convex witness `fun x ↦ √|x|` on `[-1, 1]`, and the
  convex non-strictly-unimodal constant witness `fun _ ↦ 0` on `[0, 1]`.

## Main declarations

- `PaperLib.Optimization.IsUnimodalMinOn`, `PaperLib.Optimization.isUnimodalMinOn_def`,
  `PaperLib.Optimization.isUnimodalMinOn_iff`, `PaperLib.Optimization.IsUnimodalMinOn.isMinOn`,
  `PaperLib.Optimization.IsUnimodalMinOn.subset_Icc`.
- `PaperLib.Optimization.IsStrictUnimodalMinOn`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_def`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_iff`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_comp_neg_iff`,
  `PaperLib.Optimization.IsStrictUnimodalMinOn.toIsUnimodalMinOn`,
  `PaperLib.Optimization.IsStrictUnimodalMinOn.lt_of_ne`,
  `PaperLib.Optimization.IsStrictUnimodalMinOn.eq_of_isMinOn`,
  `PaperLib.Optimization.IsStrictUnimodalMinOn.existsUnique_isMinOn`.
- `PaperLib.Optimization.IsUnimodalMaxOn`, `PaperLib.Optimization.IsStrictUnimodalMaxOn`,
  `PaperLib.Optimization.isStrictUnimodalMaxOn_iff`,
  `PaperLib.Optimization.isStrictUnimodalMaxOn_iff_isStrictUnimodalMinOn_neg_comp_neg`,
  `PaperLib.Optimization.IsStrictUnimodalMaxOn.isMaxOn`,
  `PaperLib.Optimization.IsStrictUnimodalMaxOn.eq_of_isMaxOn`,
  `PaperLib.Optimization.IsStrictUnimodalMaxOn.existsUnique_isMaxOn`.
- `PaperLib.Optimization.lt_right_of_le_of_isStrictUnimodalMinOn`,
  `PaperLib.Optimization.left_lt_of_le_of_isStrictUnimodalMinOn`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_left_of_le`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_right_of_le`,
  `PaperLib.Optimization.lt_right_of_ge_of_isStrictUnimodalMaxOn`,
  `PaperLib.Optimization.left_lt_of_ge_of_isStrictUnimodalMaxOn`,
  `PaperLib.Optimization.isStrictUnimodalMaxOn_left_of_ge`,
  `PaperLib.Optimization.isStrictUnimodalMaxOn_right_of_ge`.
- `PaperLib.Optimization.epigraphSet`, `PaperLib.Optimization.epigraphSet_def`,
  `PaperLib.Optimization.mem_epigraphSet_iff`,
  `PaperLib.Optimization.convexOn_iff_convex_epigraphSet`,
  `PaperLib.Optimization.isUnimodalMinOn_of_convexOn_of_isMinOn`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_of_strictConvexOn_of_isMinOn`,
  `PaperLib.Optimization.existsUnique_isStrictUnimodalMinOn_of_strictConvexOn`.
- `PaperLib.Optimization.strictConvexOn_sub_sq`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_sub_sq`,
  `PaperLib.Optimization.isStrictUnimodalMaxOn_neg_sq_sub`,
  `PaperLib.Optimization.existsUnique_isStrictUnimodalMinOn_sub_sq`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_sqrt_abs`,
  `PaperLib.Optimization.not_convexOn_sqrt_abs`, `PaperLib.Optimization.convexOn_const_zero`,
  `PaperLib.Optimization.not_isStrictUnimodalMinOn_const_zero`.

## References

* Gustavo E. O. Celis, Reza Arefidamghani, Hamidreza Anbarlooei, Daniel O. A. Cruz, *An
  optimization approach to study the phase changing behavior of multi-component mixtures*,
  arXiv:2306.16327 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Optimization

section UnimodalDefs

/-- Weak unimodality of `f : ℝ → ℝ` with minimizer `x₀` on `[a, b]`: `x₀ ∈ [a, b]`, `f` is
antitone on `[a, x₀]`, and `f` is monotone on `[x₀, b]`. -/
def IsUnimodalMinOn (f : ℝ → ℝ) (a b x₀ : ℝ) : Prop :=
  x₀ ∈ Set.Icc a b ∧ AntitoneOn f (Set.Icc a x₀) ∧ MonotoneOn f (Set.Icc x₀ b)

/-- Definitional unfolding of `PaperLib.Optimization.IsUnimodalMinOn`. -/
theorem isUnimodalMinOn_def (f : ℝ → ℝ) (a b x₀ : ℝ) :
    IsUnimodalMinOn f a b x₀ ↔
      x₀ ∈ Set.Icc a b ∧ AntitoneOn f (Set.Icc a x₀) ∧ MonotoneOn f (Set.Icc x₀ b) :=
  Iff.rfl

/-- Componentwise characterization of `PaperLib.Optimization.IsUnimodalMinOn`. -/
@[grind =]
theorem isUnimodalMinOn_iff {f : ℝ → ℝ} {a b x₀ : ℝ} :
    IsUnimodalMinOn f a b x₀ ↔
      (a ≤ x₀ ∧ x₀ ≤ b) ∧ AntitoneOn f (Set.Icc a x₀) ∧ MonotoneOn f (Set.Icc x₀ b) :=
  Iff.rfl

/-- Strict unimodality of `f : ℝ → ℝ` with minimizer `x₀` on `[a, b]`: `x₀ ∈ [a, b]`, `f` is
strictly antitone on `[a, x₀]`, and `f` is strictly monotone on `[x₀, b]`. -/
def IsStrictUnimodalMinOn (f : ℝ → ℝ) (a b x₀ : ℝ) : Prop :=
  x₀ ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a x₀) ∧ StrictMonoOn f (Set.Icc x₀ b)

/-- Definitional unfolding of `PaperLib.Optimization.IsStrictUnimodalMinOn`. -/
theorem isStrictUnimodalMinOn_def (f : ℝ → ℝ) (a b x₀ : ℝ) :
    IsStrictUnimodalMinOn f a b x₀ ↔
      x₀ ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a x₀) ∧ StrictMonoOn f (Set.Icc x₀ b) :=
  Iff.rfl

/-- Componentwise characterization of `PaperLib.Optimization.IsStrictUnimodalMinOn`. -/
@[grind =]
theorem isStrictUnimodalMinOn_iff {f : ℝ → ℝ} {a b x₀ : ℝ} :
    IsStrictUnimodalMinOn f a b x₀ ↔
      (a ≤ x₀ ∧ x₀ ≤ b) ∧ StrictAntiOn f (Set.Icc a x₀) ∧ StrictMonoOn f (Set.Icc x₀ b) :=
  Iff.rfl

namespace IsUnimodalMinOn

variable {f : ℝ → ℝ} {a b a' b' x₀ : ℝ}

/-- The unimodal minimizer lies in `[a, b]`. -/
theorem mem_Icc (h : IsUnimodalMinOn f a b x₀) : x₀ ∈ Set.Icc a b := h.1

/-- Left endpoint inequality `a ≤ x₀`. -/
theorem le_left (h : IsUnimodalMinOn f a b x₀) : a ≤ x₀ := h.1.1

/-- Right endpoint inequality `x₀ ≤ b`. -/
theorem le_right (h : IsUnimodalMinOn f a b x₀) : x₀ ≤ b := h.1.2

/-- Interval nonemptiness inequality `a ≤ b`. -/
theorem le (h : IsUnimodalMinOn f a b x₀) : a ≤ b := h.1.1.trans h.1.2

/-- `f` is antitone on the left subinterval `[a, x₀]`. -/
theorem antitoneOn (h : IsUnimodalMinOn f a b x₀) : AntitoneOn f (Set.Icc a x₀) := h.2.1

/-- `f` is monotone on the right subinterval `[x₀, b]`. -/
theorem monotoneOn (h : IsUnimodalMinOn f a b x₀) : MonotoneOn f (Set.Icc x₀ b) := h.2.2

/-- Subinterval permanence for `IsUnimodalMinOn` when `x₀ ∈ [a', b'] ⊆ [a, b]`. -/
theorem subset_Icc (h : IsUnimodalMinOn f a b x₀) (ha : a ≤ a') (hx₀ : x₀ ∈ Set.Icc a' b')
    (hb : b' ≤ b) : IsUnimodalMinOn f a' b' x₀ :=
  ⟨hx₀, h.antitoneOn.mono (Set.Icc_subset_Icc_left ha),
    h.monotoneOn.mono (Set.Icc_subset_Icc_right hb)⟩

/-- A unimodal minimizer `x₀` is a global minimizer of `f` on `[a, b]`. -/
theorem isMinOn (h : IsUnimodalMinOn f a b x₀) : IsMinOn f (Set.Icc a b) x₀ := by
  intro x hx
  rcases le_total x x₀ with hxx₀ | hx₀x
  · exact h.antitoneOn ⟨hx.1, hxx₀⟩ ⟨h.le_left, le_rfl⟩ hxx₀
  · exact h.monotoneOn ⟨le_rfl, h.le_right⟩ ⟨hx₀x, hx.2⟩ hx₀x

end IsUnimodalMinOn

/-- Any function is unimodal on a singleton interval `[a, a]`. -/
theorem isUnimodalMinOn_self (f : ℝ → ℝ) (a : ℝ) : IsUnimodalMinOn f a a a :=
  ⟨Set.left_mem_Icc.mpr le_rfl, (Set.subsingleton_Icc_of_ge le_rfl).antitoneOn _,
    (Set.subsingleton_Icc_of_ge le_rfl).monotoneOn _⟩

/-- Every constant function is unimodal at any point `x₀ ∈ [a, b]`. -/
theorem isUnimodalMinOn_const (c a b x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc a b) :
    IsUnimodalMinOn (fun _ ↦ c) a b x₀ :=
  ⟨hx₀, antitoneOn_const, monotoneOn_const⟩

namespace IsStrictUnimodalMinOn

variable {f : ℝ → ℝ} {a b a' b' x₀ : ℝ}

/-- The strict unimodal minimizer lies in `[a, b]`. -/
theorem mem_Icc (h : IsStrictUnimodalMinOn f a b x₀) : x₀ ∈ Set.Icc a b := h.1

/-- Left endpoint inequality `a ≤ x₀`. -/
theorem le_left (h : IsStrictUnimodalMinOn f a b x₀) : a ≤ x₀ := h.1.1

/-- Right endpoint inequality `x₀ ≤ b`. -/
theorem le_right (h : IsStrictUnimodalMinOn f a b x₀) : x₀ ≤ b := h.1.2

/-- Interval nonemptiness inequality `a ≤ b`. -/
theorem le (h : IsStrictUnimodalMinOn f a b x₀) : a ≤ b := h.1.1.trans h.1.2

/-- `f` is strictly antitone on the left subinterval `[a, x₀]`. -/
theorem strictAntiOn (h : IsStrictUnimodalMinOn f a b x₀) : StrictAntiOn f (Set.Icc a x₀) :=
  h.2.1

/-- `f` is strictly monotone on the right subinterval `[x₀, b]`. -/
theorem strictMonoOn (h : IsStrictUnimodalMinOn f a b x₀) : StrictMonoOn f (Set.Icc x₀ b) :=
  h.2.2

/-- Every strictly unimodal function is weakly unimodal with the same minimizer. -/
theorem toIsUnimodalMinOn (h : IsStrictUnimodalMinOn f a b x₀) : IsUnimodalMinOn f a b x₀ :=
  ⟨h.mem_Icc, h.strictAntiOn.antitoneOn, h.strictMonoOn.monotoneOn⟩

/-- Subinterval permanence for `IsStrictUnimodalMinOn` when `x₀ ∈ [a', b'] ⊆ [a, b]`. -/
theorem subset_Icc (h : IsStrictUnimodalMinOn f a b x₀) (ha : a ≤ a') (hx₀ : x₀ ∈ Set.Icc a' b')
    (hb : b' ≤ b) : IsStrictUnimodalMinOn f a' b' x₀ :=
  ⟨hx₀, h.strictAntiOn.mono (Set.Icc_subset_Icc_left ha),
    h.strictMonoOn.mono (Set.Icc_subset_Icc_right hb)⟩

/-- A strict unimodal minimizer `x₀` is a global minimizer of `f` on `[a, b]`. -/
theorem isMinOn (h : IsStrictUnimodalMinOn f a b x₀) : IsMinOn f (Set.Icc a b) x₀ :=
  h.toIsUnimodalMinOn.isMinOn

/-- Every point `x ∈ [a, b]` distinct from `x₀` has strictly larger objective value `f x₀ < f x`. -/
theorem lt_of_ne (h : IsStrictUnimodalMinOn f a b x₀) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hne : x ≠ x₀) : f x₀ < f x := by
  rcases hne.lt_or_gt with hlt | hlt
  · exact h.strictAntiOn ⟨hx.1, hlt.le⟩ ⟨h.le_left, le_rfl⟩ hlt
  · exact h.strictMonoOn ⟨le_rfl, h.le_right⟩ ⟨hlt.le, hx.2⟩ hlt

/-- Any global minimizer `x ∈ [a, b]` of a strictly unimodal function coincides with `x₀`. -/
theorem eq_of_isMinOn (h : IsStrictUnimodalMinOn f a b x₀) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hmin : IsMinOn f (Set.Icc a b) x) : x = x₀ := by
  by_contra hne
  exact not_lt_of_ge (hmin h.mem_Icc) (h.lt_of_ne hx hne)

/-- Uniqueness of the strict unimodal minimizer on `[a, b]`. -/
theorem eq_of_isStrictUnimodalMinOn (h₀ : IsStrictUnimodalMinOn f a b x₀) {x₁ : ℝ}
    (h₁ : IsStrictUnimodalMinOn f a b x₁) : x₁ = x₀ :=
  h₀.eq_of_isMinOn h₁.mem_Icc h₁.isMinOn

/-- Existence and uniqueness of the global minimizer of a strictly unimodal function on `[a, b]`. -/
theorem existsUnique_isMinOn (h : IsStrictUnimodalMinOn f a b x₀) :
    ∃! x ∈ Set.Icc a b, IsMinOn f (Set.Icc a b) x :=
  ⟨x₀, ⟨h.mem_Icc, h.isMinOn⟩, fun _ ⟨hx, hmin⟩ ↦ h.eq_of_isMinOn hx hmin⟩

/-- Post-composition with a strictly monotone transformation preserves strict unimodality. -/
theorem comp_strictMono (h : IsStrictUnimodalMinOn f a b x₀) {g : ℝ → ℝ} (hg : StrictMono g) :
    IsStrictUnimodalMinOn (g ∘ f) a b x₀ :=
  ⟨h.mem_Icc, hg.comp_strictAntiOn h.strictAntiOn, hg.comp_strictMonoOn h.strictMonoOn⟩

end IsStrictUnimodalMinOn

/-- Any function is strictly unimodal on a singleton interval `[a, a]`. -/
theorem isStrictUnimodalMinOn_self (f : ℝ → ℝ) (a : ℝ) : IsStrictUnimodalMinOn f a a a :=
  ⟨Set.left_mem_Icc.mpr le_rfl, (Set.subsingleton_Icc_of_ge le_rfl).strictAntiOn _,
    (Set.subsingleton_Icc_of_ge le_rfl).strictMonoOn _⟩

end UnimodalDefs

section BracketElimination

variable {f : ℝ → ℝ} {a b x₀ x₁ x₂ : ℝ}

/-- Left-comparison bracket elimination: if `a ≤ x₁ < x₂ ≤ b` and `f x₁ ≤ f x₂`, then the
strict unimodal minimizer `x₀` satisfies `x₀ < x₂`. -/
theorem lt_right_of_le_of_isStrictUnimodalMinOn (h : IsStrictUnimodalMinOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hfx : f x₁ ≤ f x₂) : x₀ < x₂ := by
  by_contra hx₂₀
  have hx₂₀' : x₂ ≤ x₀ := le_of_not_gt hx₂₀
  have hlt : f x₂ < f x₁ :=
    h.strictAntiOn ⟨hax₁, hx₁₂.le.trans hx₂₀'⟩ ⟨hax₁.trans hx₁₂.le, hx₂₀'⟩ hx₁₂
  exact not_lt_of_ge hfx hlt

/-- Left-comparison bracket containment: if `a ≤ x₁ < x₂ ≤ b` and `f x₁ ≤ f x₂`, then
`x₀ ∈ [a, x₂]`. -/
theorem mem_Icc_left_of_le_of_isStrictUnimodalMinOn (h : IsStrictUnimodalMinOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hfx : f x₁ ≤ f x₂) : x₀ ∈ Set.Icc a x₂ :=
  ⟨h.le_left, (lt_right_of_le_of_isStrictUnimodalMinOn h hax₁ hx₁₂ hfx).le⟩

/-- Left-comparison subbracket unimodality: if `a ≤ x₁ < x₂ ≤ b` and `f x₁ ≤ f x₂`, then `f`
remains strictly unimodal with minimizer `x₀` on `[a, x₂]`. -/
theorem isStrictUnimodalMinOn_left_of_le (h : IsStrictUnimodalMinOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₁ ≤ f x₂) :
    IsStrictUnimodalMinOn f a x₂ x₀ :=
  h.subset_Icc le_rfl (mem_Icc_left_of_le_of_isStrictUnimodalMinOn h hax₁ hx₁₂ hfx) hx₂b

/-- Right-comparison bracket elimination: if `a ≤ x₁ < x₂ ≤ b` and `f x₂ ≤ f x₁`, then the
strict unimodal minimizer `x₀` satisfies `x₁ < x₀`. -/
theorem left_lt_of_le_of_isStrictUnimodalMinOn (h : IsStrictUnimodalMinOn f a b x₀)
    (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₂ ≤ f x₁) : x₁ < x₀ := by
  by_contra hx₀₁
  have hx₀₁' : x₀ ≤ x₁ := le_of_not_gt hx₀₁
  have hlt : f x₁ < f x₂ :=
    h.strictMonoOn ⟨hx₀₁', hx₁₂.le.trans hx₂b⟩ ⟨hx₀₁'.trans hx₁₂.le, hx₂b⟩ hx₁₂
  exact not_lt_of_ge hfx hlt

/-- Right-comparison bracket containment: if `a ≤ x₁ < x₂ ≤ b` and `f x₂ ≤ f x₁`, then
`x₀ ∈ [x₁, b]`. -/
theorem mem_Icc_right_of_le_of_isStrictUnimodalMinOn (h : IsStrictUnimodalMinOn f a b x₀)
    (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₂ ≤ f x₁) : x₀ ∈ Set.Icc x₁ b :=
  ⟨(left_lt_of_le_of_isStrictUnimodalMinOn h hx₁₂ hx₂b hfx).le, h.le_right⟩

/-- Right-comparison subbracket unimodality: if `a ≤ x₁ < x₂ ≤ b` and `f x₂ ≤ f x₁`, then `f`
remains strictly unimodal with minimizer `x₀` on `[x₁, b]`. -/
theorem isStrictUnimodalMinOn_right_of_le (h : IsStrictUnimodalMinOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₂ ≤ f x₁) :
    IsStrictUnimodalMinOn f x₁ b x₀ :=
  h.subset_Icc hax₁ (mem_Icc_right_of_le_of_isStrictUnimodalMinOn h hx₁₂ hx₂b hfx) le_rfl

end BracketElimination

section UnimodalMax

/-- Reflection invariance for strict unimodal minimization: `fun x ↦ f (-x)` is strictly unimodal
with minimizer `-x₀` on `[-b, -a]` iff `f` is strictly unimodal with minimizer `x₀` on `[a, b]`.
-/
theorem isStrictUnimodalMinOn_comp_neg_iff {f : ℝ → ℝ} {a b x₀ : ℝ} :
    IsStrictUnimodalMinOn (fun x ↦ f (-x)) (-b) (-a) (-x₀) ↔ IsStrictUnimodalMinOn f a b x₀ := by
  constructor <;> intro h
  · refine ⟨⟨neg_le_neg_iff.mp h.1.2, neg_le_neg_iff.mp h.1.1⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      simpa only [neg_neg] using h.2.2 ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
        ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (neg_lt_neg hxy)
    · intro x hx y hy hxy
      simpa only [neg_neg] using h.2.1 ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
        ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (neg_lt_neg hxy)
  · refine ⟨⟨neg_le_neg h.1.2, neg_le_neg h.1.1⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      exact h.2.2 ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
        ⟨le_neg.mp hx.2, neg_le.mp hx.1⟩ (neg_lt_neg hxy)
    · intro x hx y hy hxy
      exact h.2.1 ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
        ⟨le_neg.mp hx.2, neg_le.mp hx.1⟩ (neg_lt_neg hxy)

/-- Weak unimodality for maximization of `f : ℝ → ℝ` with mode `x₀` on `[a, b]`, defined by
sign-negation duality as `IsUnimodalMinOn (fun x ↦ -f x) a b x₀`. -/
def IsUnimodalMaxOn (f : ℝ → ℝ) (a b x₀ : ℝ) : Prop :=
  IsUnimodalMinOn (fun x ↦ -f x) a b x₀

/-- Sign-negation duality between `IsUnimodalMaxOn` and `IsUnimodalMinOn`. -/
theorem isUnimodalMaxOn_iff_isUnimodalMinOn_neg (f : ℝ → ℝ) (a b x₀ : ℝ) :
    IsUnimodalMaxOn f a b x₀ ↔ IsUnimodalMinOn (fun x ↦ -f x) a b x₀ :=
  Iff.rfl

/-- Componentwise characterization of `PaperLib.Optimization.IsUnimodalMaxOn`. -/
theorem isUnimodalMaxOn_iff {f : ℝ → ℝ} {a b x₀ : ℝ} :
    IsUnimodalMaxOn f a b x₀ ↔
      x₀ ∈ Set.Icc a b ∧ MonotoneOn f (Set.Icc a x₀) ∧ AntitoneOn f (Set.Icc x₀ b) := by
  simp only [isUnimodalMaxOn_iff_isUnimodalMinOn_neg, isUnimodalMinOn_def, AntitoneOn, MonotoneOn,
    neg_le_neg_iff]

/-- Strict unimodality for maximization of `f : ℝ → ℝ` with mode `x₀` on `[a, b]`, defined by
sign-negation duality as `IsStrictUnimodalMinOn (fun x ↦ -f x) a b x₀`. -/
def IsStrictUnimodalMaxOn (f : ℝ → ℝ) (a b x₀ : ℝ) : Prop :=
  IsStrictUnimodalMinOn (fun x ↦ -f x) a b x₀

/-- Sign-negation duality between `IsStrictUnimodalMaxOn` and `IsStrictUnimodalMinOn`. -/
theorem isStrictUnimodalMaxOn_iff_isStrictUnimodalMinOn_neg (f : ℝ → ℝ) (a b x₀ : ℝ) :
    IsStrictUnimodalMaxOn f a b x₀ ↔ IsStrictUnimodalMinOn (fun x ↦ -f x) a b x₀ :=
  Iff.rfl

/-- Componentwise characterization of `PaperLib.Optimization.IsStrictUnimodalMaxOn`. -/
theorem isStrictUnimodalMaxOn_iff {f : ℝ → ℝ} {a b x₀ : ℝ} :
    IsStrictUnimodalMaxOn f a b x₀ ↔
      x₀ ∈ Set.Icc a b ∧ StrictMonoOn f (Set.Icc a x₀) ∧ StrictAntiOn f (Set.Icc x₀ b) := by
  simp only [isStrictUnimodalMaxOn_iff_isStrictUnimodalMinOn_neg, isStrictUnimodalMinOn_def,
    StrictAntiOn, StrictMonoOn, neg_lt_neg_iff]

/-- Reflection–negation duality between strict unimodal maximization on `[a, b]` and strict
unimodal minimization of `fun x ↦ -f (-x)` on `[-b, -a]`. -/
theorem isStrictUnimodalMaxOn_iff_isStrictUnimodalMinOn_neg_comp_neg (f : ℝ → ℝ) (a b x₀ : ℝ) :
    IsStrictUnimodalMaxOn f a b x₀ ↔ IsStrictUnimodalMinOn (fun x ↦ -f (-x)) (-b) (-a) (-x₀) :=
  (isStrictUnimodalMinOn_comp_neg_iff (f := fun x ↦ -f x)).symm

namespace IsUnimodalMaxOn

variable {f : ℝ → ℝ} {a b a' b' x₀ : ℝ}

/-- The unimodal maximizer lies in `[a, b]`. -/
theorem mem_Icc (h : IsUnimodalMaxOn f a b x₀) : x₀ ∈ Set.Icc a b := h.1

/-- Left endpoint inequality `a ≤ x₀`. -/
theorem le_left (h : IsUnimodalMaxOn f a b x₀) : a ≤ x₀ := h.1.1

/-- Right endpoint inequality `x₀ ≤ b`. -/
theorem le_right (h : IsUnimodalMaxOn f a b x₀) : x₀ ≤ b := h.1.2

/-- Interval nonemptiness inequality `a ≤ b`. -/
theorem le (h : IsUnimodalMaxOn f a b x₀) : a ≤ b := h.1.1.trans h.1.2

/-- `f` is monotone on the left subinterval `[a, x₀]`. -/
theorem monotoneOn (h : IsUnimodalMaxOn f a b x₀) : MonotoneOn f (Set.Icc a x₀) :=
  (isUnimodalMaxOn_iff.mp h).2.1

/-- `f` is antitone on the right subinterval `[x₀, b]`. -/
theorem antitoneOn (h : IsUnimodalMaxOn f a b x₀) : AntitoneOn f (Set.Icc x₀ b) :=
  (isUnimodalMaxOn_iff.mp h).2.2

/-- Subinterval permanence for `IsUnimodalMaxOn` when `x₀ ∈ [a', b'] ⊆ [a, b]`. -/
theorem subset_Icc (h : IsUnimodalMaxOn f a b x₀) (ha : a ≤ a') (hx₀ : x₀ ∈ Set.Icc a' b')
    (hb : b' ≤ b) : IsUnimodalMaxOn f a' b' x₀ :=
  IsUnimodalMinOn.subset_Icc h ha hx₀ hb

/-- A unimodal mode `x₀` is a global maximizer of `f` on `[a, b]`. -/
theorem isMaxOn (h : IsUnimodalMaxOn f a b x₀) : IsMaxOn f (Set.Icc a b) x₀ :=
  fun _ hx ↦ neg_le_neg_iff.mp (IsUnimodalMinOn.isMinOn h hx)

end IsUnimodalMaxOn

namespace IsStrictUnimodalMaxOn

variable {f : ℝ → ℝ} {a b a' b' x₀ : ℝ}

/-- The strict unimodal maximizer lies in `[a, b]`. -/
theorem mem_Icc (h : IsStrictUnimodalMaxOn f a b x₀) : x₀ ∈ Set.Icc a b := h.1

/-- Left endpoint inequality `a ≤ x₀`. -/
theorem le_left (h : IsStrictUnimodalMaxOn f a b x₀) : a ≤ x₀ := h.1.1

/-- Right endpoint inequality `x₀ ≤ b`. -/
theorem le_right (h : IsStrictUnimodalMaxOn f a b x₀) : x₀ ≤ b := h.1.2

/-- Interval nonemptiness inequality `a ≤ b`. -/
theorem le (h : IsStrictUnimodalMaxOn f a b x₀) : a ≤ b := h.1.1.trans h.1.2

/-- `f` is strictly monotone on the left subinterval `[a, x₀]`. -/
theorem strictMonoOn (h : IsStrictUnimodalMaxOn f a b x₀) : StrictMonoOn f (Set.Icc a x₀) :=
  (isStrictUnimodalMaxOn_iff.mp h).2.1

/-- `f` is strictly antitone on the right subinterval `[x₀, b]`. -/
theorem strictAntiOn (h : IsStrictUnimodalMaxOn f a b x₀) : StrictAntiOn f (Set.Icc x₀ b) :=
  (isStrictUnimodalMaxOn_iff.mp h).2.2

/-- Every strictly unimodal function for maximization is weakly unimodal with the same mode. -/
theorem toIsUnimodalMaxOn (h : IsStrictUnimodalMaxOn f a b x₀) : IsUnimodalMaxOn f a b x₀ :=
  IsStrictUnimodalMinOn.toIsUnimodalMinOn h

/-- Subinterval permanence for `IsStrictUnimodalMaxOn` when `x₀ ∈ [a', b'] ⊆ [a, b]`. -/
theorem subset_Icc (h : IsStrictUnimodalMaxOn f a b x₀) (ha : a ≤ a') (hx₀ : x₀ ∈ Set.Icc a' b')
    (hb : b' ≤ b) : IsStrictUnimodalMaxOn f a' b' x₀ :=
  IsStrictUnimodalMinOn.subset_Icc h ha hx₀ hb

/-- A strict unimodal mode `x₀` is a global maximizer of `f` on `[a, b]`. -/
theorem isMaxOn (h : IsStrictUnimodalMaxOn f a b x₀) : IsMaxOn f (Set.Icc a b) x₀ :=
  h.toIsUnimodalMaxOn.isMaxOn

/-- Every point `x ∈ [a, b]` distinct from `x₀` has strictly smaller objective value
`f x < f x₀`. -/
theorem lt_of_ne (h : IsStrictUnimodalMaxOn f a b x₀) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hne : x ≠ x₀) : f x < f x₀ :=
  neg_lt_neg_iff.mp (IsStrictUnimodalMinOn.lt_of_ne h hx hne)

/-- Any global maximizer `x ∈ [a, b]` of a strictly unimodal function coincides with `x₀`. -/
theorem eq_of_isMaxOn (h : IsStrictUnimodalMaxOn f a b x₀) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hmax : IsMaxOn f (Set.Icc a b) x) : x = x₀ :=
  IsStrictUnimodalMinOn.eq_of_isMinOn h hx (fun _ hy ↦ neg_le_neg (hmax hy))

/-- Uniqueness of the strict unimodal maximizer on `[a, b]`. -/
theorem eq_of_isStrictUnimodalMaxOn (h₀ : IsStrictUnimodalMaxOn f a b x₀) {x₁ : ℝ}
    (h₁ : IsStrictUnimodalMaxOn f a b x₁) : x₁ = x₀ :=
  IsStrictUnimodalMinOn.eq_of_isStrictUnimodalMinOn h₀ h₁

/-- Existence and uniqueness of the global maximizer of a strictly unimodal function on `[a, b]`. -/
theorem existsUnique_isMaxOn (h : IsStrictUnimodalMaxOn f a b x₀) :
    ∃! x ∈ Set.Icc a b, IsMaxOn f (Set.Icc a b) x :=
  ⟨x₀, ⟨h.mem_Icc, h.isMaxOn⟩, fun _ ⟨hx, hmax⟩ ↦ h.eq_of_isMaxOn hx hmax⟩

end IsStrictUnimodalMaxOn

variable {f : ℝ → ℝ} {a b x₀ x₁ x₂ : ℝ}

/-- Left-comparison bracket elimination for maximization: if `a ≤ x₁ < x₂ ≤ b` and `f x₂ ≤ f x₁`,
then the strict unimodal maximizer `x₀` satisfies `x₀ < x₂`. -/
theorem lt_right_of_ge_of_isStrictUnimodalMaxOn (h : IsStrictUnimodalMaxOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hfx : f x₂ ≤ f x₁) : x₀ < x₂ :=
  lt_right_of_le_of_isStrictUnimodalMinOn h hax₁ hx₁₂ (neg_le_neg hfx)

/-- Left-comparison bracket containment for maximization: if `a ≤ x₁ < x₂ ≤ b` and `f x₂ ≤ f x₁`,
then `x₀ ∈ [a, x₂]`. -/
theorem mem_Icc_left_of_ge_of_isStrictUnimodalMaxOn (h : IsStrictUnimodalMaxOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hfx : f x₂ ≤ f x₁) : x₀ ∈ Set.Icc a x₂ :=
  mem_Icc_left_of_le_of_isStrictUnimodalMinOn h hax₁ hx₁₂ (neg_le_neg hfx)

/-- Left-comparison subbracket unimodality for maximization: if `a ≤ x₁ < x₂ ≤ b` and
`f x₂ ≤ f x₁`, then `f` remains strictly unimodal for maximization with mode `x₀` on `[a, x₂]`. -/
theorem isStrictUnimodalMaxOn_left_of_ge (h : IsStrictUnimodalMaxOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₂ ≤ f x₁) :
    IsStrictUnimodalMaxOn f a x₂ x₀ :=
  isStrictUnimodalMinOn_left_of_le h hax₁ hx₁₂ hx₂b (neg_le_neg hfx)

/-- Right-comparison bracket elimination for maximization: if `a ≤ x₁ < x₂ ≤ b` and `f x₁ ≤ f x₂`,
then the strict unimodal maximizer `x₀` satisfies `x₁ < x₀`. -/
theorem left_lt_of_ge_of_isStrictUnimodalMaxOn (h : IsStrictUnimodalMaxOn f a b x₀)
    (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₁ ≤ f x₂) : x₁ < x₀ :=
  left_lt_of_le_of_isStrictUnimodalMinOn h hx₁₂ hx₂b (neg_le_neg hfx)

/-- Right-comparison bracket containment for maximization: if `a ≤ x₁ < x₂ ≤ b` and
`f x₁ ≤ f x₂`, then `x₀ ∈ [x₁, b]`. -/
theorem mem_Icc_right_of_ge_of_isStrictUnimodalMaxOn (h : IsStrictUnimodalMaxOn f a b x₀)
    (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₁ ≤ f x₂) : x₀ ∈ Set.Icc x₁ b :=
  mem_Icc_right_of_le_of_isStrictUnimodalMinOn h hx₁₂ hx₂b (neg_le_neg hfx)

/-- Right-comparison subbracket unimodality for maximization: if `a ≤ x₁ < x₂ ≤ b` and
`f x₁ ≤ f x₂`, then `f` remains strictly unimodal for maximization with mode `x₀` on `[x₁, b]`. -/
theorem isStrictUnimodalMaxOn_right_of_ge (h : IsStrictUnimodalMaxOn f a b x₀)
    (hax₁ : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂b : x₂ ≤ b) (hfx : f x₁ ≤ f x₂) :
    IsStrictUnimodalMaxOn f x₁ b x₀ :=
  isStrictUnimodalMinOn_right_of_le h hax₁ hx₁₂ hx₂b (neg_le_neg hfx)

end UnimodalMax

section EpigraphAndConvexity

/-- Restricted epigraph `{(x, t) ∈ ℝ × ℝ | x ∈ s ∧ f x ≤ t}` of `f : ℝ → ℝ` over `s : Set ℝ`. -/
def epigraphSet (s : Set ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ s ∧ f p.1 ≤ p.2}

/-- Definitional unfolding of `PaperLib.Optimization.epigraphSet`. -/
theorem epigraphSet_def (s : Set ℝ) (f : ℝ → ℝ) :
    epigraphSet s f = {p | p.1 ∈ s ∧ f p.1 ≤ p.2} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.epigraphSet`. -/
@[simp, grind =]
theorem mem_epigraphSet_iff {s : Set ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ epigraphSet s f ↔ p.1 ∈ s ∧ f p.1 ≤ p.2 := by
  rfl

/-- Every point on the graph `(x, f x)` with `x ∈ s` belongs to `epigraphSet s f`. -/
theorem mem_epigraphSet_self {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ s) :
    (x, f x) ∈ epigraphSet s f := by
  exact ⟨hx, le_rfl⟩

/-- A function `f : ℝ → ℝ` is convex on `s` if and only if its restricted epigraph
`epigraphSet s f` is a convex subset of `ℝ × ℝ`. -/
theorem convexOn_iff_convex_epigraphSet {s : Set ℝ} {f : ℝ → ℝ} :
    ConvexOn ℝ s f ↔ Convex ℝ (epigraphSet s f) := by
  exact convexOn_iff_convex_epigraph

/-- A convex function on `[a, b]` is unimodal at any global minimizer `x₀ ∈ [a, b]`. -/
theorem isUnimodalMinOn_of_convexOn_of_isMinOn {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx₀ : x₀ ∈ Set.Icc a b)
    (hmin : IsMinOn f (Set.Icc a b) x₀) : IsUnimodalMinOn f a b x₀ := by
  refine ⟨hx₀, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases eq_or_lt_of_le hy.2 with rfl | hyx₀
    · exact hmin ⟨hx.1, hx.2.trans hx₀.2⟩
    · rcases eq_or_lt_of_le hxy with rfl | hxy'
      · exact le_rfl
      · have hseg : y ∈ openSegment ℝ x x₀ :=
          (openSegment_eq_Ioo (hxy'.trans hyx₀)).symm ▸ ⟨hxy', hyx₀⟩
        have hle := hf.le_on_segment ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀
          (openSegment_subset_segment ℝ x x₀ hseg)
        rwa [max_eq_left (hmin ⟨hx.1, hx.2.trans hx₀.2⟩)] at hle
  · rcases eq_or_lt_of_le hx.1 with rfl | hx₀x
    · exact hmin ⟨hx₀.1.trans hy.1, hy.2⟩
    · rcases eq_or_lt_of_le hxy with rfl | hxy'
      · exact le_rfl
      · have hseg : x ∈ openSegment ℝ x₀ y :=
          (openSegment_eq_Ioo (hx₀x.trans hxy')).symm ▸ ⟨hx₀x, hxy'⟩
        have hle := hf.le_on_segment hx₀ ⟨hx₀.1.trans (hx₀x.le.trans hxy'.le), hy.2⟩
          (openSegment_subset_segment ℝ x₀ y hseg)
        rwa [max_eq_right (hmin ⟨hx₀.1.trans (hx₀x.le.trans hxy'.le), hy.2⟩)] at hle

/-- A strictly convex function on `[a, b]` is strictly unimodal at any global minimizer
`x₀ ∈ [a, b]`. -/
theorem isStrictUnimodalMinOn_of_strictConvexOn_of_isMinOn {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) (hx₀ : x₀ ∈ Set.Icc a b)
    (hmin : IsMinOn f (Set.Icc a b) x₀) : IsStrictUnimodalMinOn f a b x₀ := by
  refine ⟨hx₀, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hxab : x ∈ Set.Icc a b := ⟨hx.1, hx.2.trans hx₀.2⟩
    rcases eq_or_lt_of_le hy.2 with hy_eq | hyx₀
    · rw [hy_eq] at hxy ⊢
      let z := midpoint ℝ x x₀
      have hz_open : z ∈ openSegment ℝ x x₀ := midpoint_mem_openSegment x x₀
      have hz_mem : z ∈ Set.Icc a b := (convex_Icc a b).openSegment_subset hxab hx₀ hz_open
      have hlt : f z < max (f x) (f x₀) := hf.lt_on_openSegment hxab hx₀ hxy.ne hz_open
      rw [max_eq_left (hmin hxab)] at hlt
      exact (hmin hz_mem).trans_lt hlt
    · have hy_open : y ∈ openSegment ℝ x x₀ :=
        (openSegment_eq_Ioo (hxy.trans hyx₀)).symm ▸ ⟨hxy, hyx₀⟩
      have hlt : f y < max (f x) (f x₀) :=
        hf.lt_on_openSegment hxab hx₀ (hxy.trans hyx₀).ne hy_open
      rwa [max_eq_left (hmin hxab)] at hlt
  · have hyab : y ∈ Set.Icc a b := ⟨hx₀.1.trans hy.1, hy.2⟩
    rcases eq_or_lt_of_le hx.1 with hx_eq | hx₀x
    · rw [← hx_eq] at hxy ⊢
      let z := midpoint ℝ x₀ y
      have hz_open : z ∈ openSegment ℝ x₀ y := midpoint_mem_openSegment x₀ y
      have hz_mem : z ∈ Set.Icc a b := (convex_Icc a b).openSegment_subset hx₀ hyab hz_open
      have hlt : f z < max (f x₀) (f y) := hf.lt_on_openSegment hx₀ hyab hxy.ne hz_open
      rw [max_eq_right (hmin hyab)] at hlt
      exact (hmin hz_mem).trans_lt hlt
    · have hx_open : x ∈ openSegment ℝ x₀ y :=
        (openSegment_eq_Ioo (hx₀x.trans hxy)).symm ▸ ⟨hx₀x, hxy⟩
      have hlt : f x < max (f x₀) (f y) :=
        hf.lt_on_openSegment hx₀ hyab (hx₀x.trans hxy).ne hx_open
      rwa [max_eq_right (hmin hyab)] at hlt

/-- Every continuous strictly convex function on a nonempty compact interval `[a, b]` (`a ≤ b`)
admits a unique strict unimodal minimizer `x₀`. -/
theorem existsUnique_isStrictUnimodalMinOn_of_strictConvexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconv : StrictConvexOn ℝ (Set.Icc a b) f) (hcont : ContinuousOn f (Set.Icc a b)) :
    ∃! x₀ : ℝ, IsStrictUnimodalMinOn f a b x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  have hunim : IsStrictUnimodalMinOn f a b x₀ :=
    isStrictUnimodalMinOn_of_strictConvexOn_of_isMinOn hconv hx₀ hmin
  exact ⟨x₀, hunim, fun _ h₁ ↦ hunim.eq_of_isStrictUnimodalMinOn h₁⟩

/-- Every continuous strictly convex function on a nonempty compact interval `[a, b]` (`a ≤ b`)
admits a unique global minimizer in `[a, b]`. -/
theorem existsUnique_isMinOn_of_strictConvexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconv : StrictConvexOn ℝ (Set.Icc a b) f) (hcont : ContinuousOn f (Set.Icc a b)) :
    ∃! x ∈ Set.Icc a b, IsMinOn f (Set.Icc a b) x := by
  obtain ⟨x₀, hx₀, -⟩ := existsUnique_isStrictUnimodalMinOn_of_strictConvexOn hab hconv hcont
  exact hx₀.existsUnique_isMinOn

end EpigraphAndConvexity

section Witnesses

/-- Every shifted quadratic `fun x ↦ (x - c) ^ 2` is strictly convex on any convex set `s`. -/
theorem strictConvexOn_sub_sq (s : Set ℝ) (hs : Convex ℝ s) (c : ℝ) :
    StrictConvexOn ℝ s (fun x ↦ (x - c) ^ 2) := by
  refine ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < a * b * (x - y) ^ 2 := by
    have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  have hid : a * (x - c) ^ 2 + b * (y - c) ^ 2 - (a * x + b * y - c) ^ 2 =
      a * b * (x - y) ^ 2 := by
    have hc : c = (a + b) * c := by rw [hab, one_mul]
    conv_lhs => rhs; rw [hc]
    have hba : b = 1 - a := eq_sub_of_add_eq' hab
    rw [hba]
    ring
  linarith

/-- Whenever `c ∈ [a, b]`, the shifted quadratic `fun x ↦ (x - c) ^ 2` is strictly unimodal with
minimizer `c` on `[a, b]`. -/
theorem isStrictUnimodalMinOn_sub_sq {a b c : ℝ} (hc : c ∈ Set.Icc a b) :
    IsStrictUnimodalMinOn (fun x ↦ (x - c) ^ 2) a b c :=
  isStrictUnimodalMinOn_of_strictConvexOn_of_isMinOn
    (strictConvexOn_sub_sq (Set.Icc a b) (convex_Icc a b) c) hc
    (fun x _ ↦ by rw [sub_self, zero_pow two_ne_zero]; exact sq_nonneg _)

/-- Whenever `c ∈ [a, b]`, the shifted concave quadratic `fun x ↦ -(x - c) ^ 2` is strictly
unimodal for maximization with mode `c` on `[a, b]`. -/
theorem isStrictUnimodalMaxOn_neg_sq_sub {a b c : ℝ} (hc : c ∈ Set.Icc a b) :
    IsStrictUnimodalMaxOn (fun x ↦ -(x - c) ^ 2) a b c := by
  simpa only [IsStrictUnimodalMaxOn, neg_neg] using isStrictUnimodalMinOn_sub_sq hc

/-- For any `a ≤ b` and `c : ℝ`, `fun x ↦ (x - c) ^ 2` admits a unique strict unimodal minimizer
on `[a, b]`. -/
theorem existsUnique_isStrictUnimodalMinOn_sub_sq {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∃! x₀ : ℝ, IsStrictUnimodalMinOn (fun x ↦ (x - c) ^ 2) a b x₀ :=
  existsUnique_isStrictUnimodalMinOn_of_strictConvexOn hab
    (strictConvexOn_sub_sq (Set.Icc a b) (convex_Icc a b) c)
    ((continuous_id.sub continuous_const).pow 2).continuousOn

/-- Strictly unimodal non-convex separation witness: `fun x ↦ √|x|` is strictly unimodal with
minimizer `0` on `[-1, 1]`. -/
theorem isStrictUnimodalMinOn_sqrt_abs :
    IsStrictUnimodalMinOn (fun x : ℝ ↦ √|x|) (-1) 1 0 := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hx0 : x ≤ 0 := hx.2
    have hy0 : y ≤ 0 := hy.2
    dsimp only
    rw [abs_of_nonpos hx0, abs_of_nonpos hy0]
    exact Real.sqrt_lt_sqrt (neg_nonneg.mpr hy0) (neg_lt_neg hxy)
  · have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    dsimp only
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
    exact Real.sqrt_lt_sqrt hx0 hxy

/-- Strictly unimodal non-convex witness: `fun x ↦ √|x|` is not convex on `[-1, 1]`. -/
theorem not_convexOn_sqrt_abs : ¬ ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x ↦ √|x|) := by
  intro hconv
  have hineq := hconv.2 (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, abs_zero, Real.sqrt_zero, abs_one,
    Real.sqrt_one] at hineq
  have hquarter : √|(1 / 4 : ℝ)| = 1 / 2 := by
    rw [abs_of_nonneg (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  linarith

/-- Convex non-strictly-unimodal witness: `fun _ ↦ 0` is convex on `[0, 1]`. -/
theorem convexOn_const_zero : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (0 : ℝ)) :=
  convexOn_const 0 (convex_Icc 0 1)

/-- The constant function `fun _ ↦ 0` is weakly unimodal at every `x₀ ∈ [0, 1]`. -/
theorem isUnimodalMinOn_const_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsUnimodalMinOn (fun _ ↦ 0) 0 1 x₀ :=
  isUnimodalMinOn_const 0 0 1 x₀ hx₀

/-- Convex non-strictly-unimodal witness: `fun _ ↦ 0` is not strictly unimodal at any `x₀` on
`[0, 1]`. -/
theorem not_isStrictUnimodalMinOn_const_zero (x₀ : ℝ) :
    ¬ IsStrictUnimodalMinOn (fun _ ↦ (0 : ℝ)) 0 1 x₀ := by
  intro h
  rcases eq_or_lt_of_le h.le_left with rfl | h0x₀
  · have hlt := h.strictMonoOn ⟨le_rfl, h.le_right⟩ ⟨by norm_num, le_rfl⟩ (zero_lt_one' ℝ)
    exact lt_irrefl (0 : ℝ) hlt
  · have hlt := h.strictAntiOn ⟨le_rfl, h0x₀.le⟩ ⟨h.le_left, le_rfl⟩ h0x₀
    exact lt_irrefl (0 : ℝ) hlt

end Witnesses

end PaperLib.Optimization
