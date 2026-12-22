/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.Order.Field

import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search

/-!
# Golden Section Search for Unimodal Optimization

This module provides the `Bracket`-record maximization interface for Kiefer's golden section search
(`Real.goldenRatio`) on a closed interval `[a, b]`, backed by the canonical one-dimensional
unimodal optimization and golden section search theory in
`PaperLib.Optimization.Nonconvex.OneDimUnimodal.{Basic,Search}`:

1. **Golden interior probes and exact reuse identities**: `goldenLeft`, `goldenRight`, affine
   convex-combination representations, strict ordering `a < x_L < x_R < b`, exact `φ⁻¹` width
   contraction, and the single-evaluation reuse identities `goldenRight a (goldenRight a b) =
   goldenLeft a b` and `goldenLeft (goldenLeft a b) b = goldenRight a b`.
2. **Bracket iteration and termination**: `Bracket`, `leftSub`, `rightSub`, `stepMax`, `iterMax`,
   nestedness, exact geometric width `width / φ^n`, convergence `width → 0`, and finite
   termination under both absolute (`right - left < ε`) and relative
   (`(right - left) / right < ε`) stopping criteria.
3. **Strict unimodality and convergence to the maximizer**: `IsStrictlyUnimodalOn`, uniqueness of
   the maximizer on `[a, b]`, one-step and multi-step bracket containment of the mode `xstar`,
   quantitative `φ⁻ⁿ` error bounds, and convergence of endpoints and interior probes to `xstar`.
4. **Concrete witnesses**: quadratic unimodal convergence witness `x ↦ -(x - c) ^ 2` and a
   bimodal sharpness counterexample showing unimodality is required for bracket invariance.

## Main declarations

* `PaperLib.Optimization.GoldenSection.goldenLeft`,
  `PaperLib.Optimization.GoldenSection.goldenRight`,
  `PaperLib.Optimization.GoldenSection.goldenLeft_eq_add_div_sq`,
  `PaperLib.Optimization.GoldenSection.goldenRight_eq_add_div`,
  `PaperLib.Optimization.GoldenSection.goldenRight_goldenRight`,
  `PaperLib.Optimization.GoldenSection.goldenLeft_goldenLeft`.
* `PaperLib.Optimization.GoldenSection.Bracket`,
  `PaperLib.Optimization.GoldenSection.Bracket.stepMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.iterMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.width_iterMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.tendsto_width_iterMax`,
  `PaperLib.Optimization.GoldenSection.Bracket.exists_width_lt`,
  `PaperLib.Optimization.GoldenSection.Bracket.exists_relWidth_lt`.
* `PaperLib.Optimization.GoldenSection.IsStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.isMaxOn_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.mem_Icc_stepMax_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.mem_Icc_iterMax_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.abs_sub_le_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.tendsto_leftProbe_iterMax_of_isStrictlyUnimodalOn`,
  `PaperLib.Optimization.GoldenSection.tendsto_rightProbe_iterMax_of_isStrictlyUnimodalOn`.

## References

* Jack Kiefer, *Sequential minimax search for a maximum*, Proc. Amer. Math. Soc. 4 (1953),
  no. 3, 502–506, doi:10.1090/s0002-9939-1953-0055639-3.
* Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*, Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
* Alessandro Cultrera, Luca Callegaro, *A simple algorithm to find the L-curve corner in the
  regularisation of ill-posed inverse problems*, arXiv:1608.04571 (2016) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Topology
open scoped goldenRatio

namespace PaperLib.Optimization.GoldenSection

/-! ### Section 1: Golden Interior Probes and Exact Reuse Identities -/

section Probes

/-- Left golden interior probe `(b + φ * a) / (1 + φ)` of the interval `[a, b]`. -/
noncomputable def goldenLeft (a b : ℝ) : ℝ :=
  PaperLib.Optimization.goldenSectionLeft a b

/-- Definitional unfolding of `PaperLib.Optimization.GoldenSection.goldenLeft`. -/
theorem goldenLeft_def (a b : ℝ) : goldenLeft a b = (b + φ * a) / (1 + φ) :=
  PaperLib.Optimization.goldenSectionLeft_eq_div_one_add a b

/-- Right golden interior probe `a + (b - goldenLeft a b)` of the interval `[a, b]`. -/
noncomputable def goldenRight (a b : ℝ) : ℝ :=
  PaperLib.Optimization.goldenSectionRight a b

/-- Definitional unfolding of `PaperLib.Optimization.GoldenSection.goldenRight`. -/
theorem goldenRight_def (a b : ℝ) : goldenRight a b = a + (b - goldenLeft a b) :=
  PaperLib.Optimization.goldenSectionRight_eq_add_sub_left a b

/-- Affine representation `goldenLeft a b = a + (b - a) / φ ^ 2`. -/
theorem goldenLeft_eq_add_div_sq (a b : ℝ) : goldenLeft a b = a + (b - a) / φ ^ 2 :=
  PaperLib.Optimization.goldenSectionLeft_eq_add_div_sq a b

/-- Affine representation `goldenLeft a b = b - (b - a) / φ`. -/
theorem goldenLeft_eq_sub_div (a b : ℝ) : goldenLeft a b = b - (b - a) / φ :=
  PaperLib.Optimization.goldenSectionLeft_eq_sub_div a b

/-- Affine representation `goldenRight a b = a + (b - a) / φ`. -/
theorem goldenRight_eq_add_div (a b : ℝ) : goldenRight a b = a + (b - a) / φ :=
  PaperLib.Optimization.goldenSectionRight_eq_add_div a b

/-- Symmetry of the two golden probes around the midpoint of `[a, b]`. -/
theorem goldenLeft_add_goldenRight (a b : ℝ) : goldenLeft a b + goldenRight a b = a + b :=
  PaperLib.Optimization.goldenSectionLeft_add_goldenSectionRight a b

/-- Strict left-endpoint ordering `a < goldenLeft a b` when `a < b`. -/
theorem lt_goldenLeft {a b : ℝ} (h : a < b) : a < goldenLeft a b :=
  PaperLib.Optimization.lt_goldenSectionLeft h

/-- Strict ordering `goldenLeft a b < goldenRight a b` when `a < b`. -/
theorem goldenLeft_lt_goldenRight {a b : ℝ} (h : a < b) : goldenLeft a b < goldenRight a b :=
  PaperLib.Optimization.goldenSectionLeft_lt_goldenSectionRight h

/-- Strict right-endpoint ordering `goldenRight a b < b` when `a < b`. -/
theorem goldenRight_lt {a b : ℝ} (h : a < b) : goldenRight a b < b :=
  PaperLib.Optimization.goldenSectionRight_lt h

/-- Exact reuse identity on the left golden subbracket `[a, goldenRight a b]`: its right probe is
precisely `goldenLeft a b`. -/
theorem goldenRight_goldenRight (a b : ℝ) : goldenRight a (goldenRight a b) = goldenLeft a b :=
  PaperLib.Optimization.goldenSectionRight_goldenSectionRight a b

/-- Exact reuse identity on the right golden subbracket `[goldenLeft a b, b]`: its left probe is
precisely `goldenRight a b`. -/
theorem goldenLeft_goldenLeft (a b : ℝ) : goldenLeft (goldenLeft a b) b = goldenRight a b :=
  PaperLib.Optimization.goldenSectionLeft_goldenSectionLeft a b

/-- Width of the left golden subbracket `[a, goldenRight a b]`. -/
theorem goldenRight_sub_left (a b : ℝ) : goldenRight a b - a = (b - a) / φ :=
  PaperLib.Optimization.goldenSectionRight_sub_left a b

/-- Width of the right golden subbracket `[goldenLeft a b, b]`. -/
theorem right_sub_goldenLeft (a b : ℝ) : b - goldenLeft a b = (b - a) / φ :=
  PaperLib.Optimization.right_sub_goldenSectionLeft a b

end Probes

/-! ### Section 2: Bracket State, Iteration, Contraction, and Termination -/

/-- A search bracket `[left, right]` in `ℝ`. -/
@[ext]
structure Bracket where
  /-- Left endpoint of the search bracket. -/
  left : ℝ
  /-- Right endpoint of the search bracket. -/
  right : ℝ

namespace Bracket

/-- Width `I.right - I.left` of a search bracket `I`. -/
def width (I : Bracket) : ℝ := I.right - I.left

/-- Definitional unfolding of `Bracket.width`. -/
theorem width_def (I : Bracket) : I.width = I.right - I.left := by rfl

/-- Left golden interior probe of `I`. -/
noncomputable def leftProbe (I : Bracket) : ℝ := goldenLeft I.left I.right

/-- Definitional unfolding of `Bracket.leftProbe`. -/
theorem leftProbe_def (I : Bracket) : I.leftProbe = goldenLeft I.left I.right := by rfl

/-- Right golden interior probe of `I`. -/
noncomputable def rightProbe (I : Bracket) : ℝ := goldenRight I.left I.right

/-- Definitional unfolding of `Bracket.rightProbe`. -/
theorem rightProbe_def (I : Bracket) : I.rightProbe = goldenRight I.left I.right := by rfl

/-- Left golden subbracket `[I.left, I.rightProbe]`. -/
noncomputable def leftSub (I : Bracket) : Bracket := ⟨I.left, I.rightProbe⟩

/-- Right golden subbracket `[I.leftProbe, I.right]`. -/
noncomputable def rightSub (I : Bracket) : Bracket := ⟨I.leftProbe, I.right⟩

@[simp, grind =]
theorem leftSub_left (I : Bracket) : I.leftSub.left = I.left := by rfl

@[simp, grind =]
theorem leftSub_right (I : Bracket) : I.leftSub.right = I.rightProbe := by rfl

@[simp, grind =]
theorem rightSub_left (I : Bracket) : I.rightSub.left = I.leftProbe := by rfl

@[simp, grind =]
theorem rightSub_right (I : Bracket) : I.rightSub.right = I.right := by rfl

@[simp, grind =]
theorem rightProbe_leftSub (I : Bracket) : I.leftSub.rightProbe = I.leftProbe :=
  goldenRight_goldenRight I.left I.right

@[simp, grind =]
theorem leftProbe_rightSub (I : Bracket) : I.rightSub.leftProbe = I.rightProbe :=
  goldenLeft_goldenLeft I.left I.right

@[simp, grind =]
theorem width_leftSub (I : Bracket) : I.leftSub.width = I.width / φ :=
  goldenRight_sub_left I.left I.right

@[simp, grind =]
theorem width_rightSub (I : Bracket) : I.rightSub.width = I.width / φ :=
  right_sub_goldenLeft I.left I.right

/-- One maximization step of golden section search for `f : ℝ → ℝ`: retain `I.leftSub` when
`f I.leftProbe > f I.rightProbe` and `I.rightSub` otherwise. -/
noncomputable def stepMax (f : ℝ → ℝ) (I : Bracket) : Bracket :=
  let p := PaperLib.Optimization.goldenSectionStepMax f (I.left, I.right)
  ⟨p.1, p.2⟩

/-- Definitional unfolding of `Bracket.stepMax`. -/
theorem stepMax_def (f : ℝ → ℝ) (I : Bracket) :
    I.stepMax f = if f I.leftProbe > f I.rightProbe then I.leftSub else I.rightSub := by
  change Bracket.mk (PaperLib.Optimization.goldenSectionStepMax f (I.left, I.right)).1
    (PaperLib.Optimization.goldenSectionStepMax f (I.left, I.right)).2 = _
  rw [PaperLib.Optimization.goldenSectionStepMax_eq]
  change Bracket.mk (if f I.leftProbe > f I.rightProbe then (I.left, I.rightProbe)
      else (I.leftProbe, I.right)).1
    (if f I.leftProbe > f I.rightProbe then (I.left, I.rightProbe)
      else (I.leftProbe, I.right)).2 = _
  split_ifs <;> rfl

/-- The `n`-th bracket produced by iterating `Bracket.stepMax f` from `I`. -/
noncomputable def iterMax (f : ℝ → ℝ) (I : Bracket) (n : ℕ) : Bracket :=
  let p := PaperLib.Optimization.goldenSectionIterMax f n I.left I.right
  ⟨p.1, p.2⟩

@[simp, grind =]
theorem iterMax_zero (f : ℝ → ℝ) (I : Bracket) : I.iterMax f 0 = I := by
  change Bracket.mk (PaperLib.Optimization.goldenSectionIterMax f 0 I.left I.right).1
    (PaperLib.Optimization.goldenSectionIterMax f 0 I.left I.right).2 = I
  rw [PaperLib.Optimization.goldenSectionIterMax_zero]

@[simp, grind =]
theorem iterMax_succ (f : ℝ → ℝ) (I : Bracket) (n : ℕ) :
    I.iterMax f (n + 1) = (I.iterMax f n).stepMax f := by
  change Bracket.mk (PaperLib.Optimization.goldenSectionIterMax f (n + 1) I.left I.right).1
    (PaperLib.Optimization.goldenSectionIterMax f (n + 1) I.left I.right).2 = _
  rw [PaperLib.Optimization.goldenSectionIterMax_succ]
  rfl

/-- Definitional unfolding of `Bracket.iterMax`. -/
theorem iterMax_def (f : ℝ → ℝ) (I : Bracket) (n : ℕ) :
    I.iterMax f n = (stepMax f)^[n] I := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterMax_succ, ih, Function.iterate_succ_apply']

/-- Exact single-step width contraction `(I.stepMax f).width = I.width / φ`. -/
theorem width_stepMax (f : ℝ → ℝ) (I : Bracket) : (I.stepMax f).width = I.width / φ :=
  PaperLib.Optimization.goldenSectionStepMax_width f (I.left, I.right)

/-- Exact geometric contraction of bracket width: `(I.iterMax f n).width = I.width / φ ^ n`. -/
theorem width_iterMax (f : ℝ → ℝ) (I : Bracket) (n : ℕ) :
    (I.iterMax f n).width = I.width / φ ^ n :=
  PaperLib.Optimization.goldenSectionIterMax_width f n I.left I.right

/-- Strict non-degeneracy is preserved by one maximization step. -/
theorem left_lt_right_stepMax (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    (I.stepMax f).left < (I.stepMax f).right :=
  PaperLib.Optimization.goldenSectionStepMax_lt (p := (I.left, I.right)) h

/-- Left endpoints do not decrease in one maximization step. -/
theorem left_le_stepMax_left (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    I.left ≤ (I.stepMax f).left :=
  PaperLib.Optimization.goldenSectionStepMax_fst_ge (p := (I.left, I.right)) h.le

/-- Right endpoints do not increase in one maximization step. -/
theorem stepMax_right_le_right (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    (I.stepMax f).right ≤ I.right :=
  PaperLib.Optimization.goldenSectionStepMax_snd_le (p := (I.left, I.right)) h.le

/-- Strict non-degeneracy is preserved at every iteration. -/
theorem left_lt_right_iterMax (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) (n : ℕ) :
    (I.iterMax f n).left < (I.iterMax f n).right :=
  PaperLib.Optimization.goldenSectionIterMax_lt f n h

/-- The left endpoints form a monotone nondecreasing sequence. -/
theorem left_iterMax_mono (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    Monotone fun n ↦ (I.iterMax f n).left :=
  PaperLib.Optimization.goldenSectionIterMax_fst_mono f h.le

/-- The right endpoints form an antitone nonincreasing sequence. -/
theorem right_iterMax_anti (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) :
    Antitone fun n ↦ (I.iterMax f n).right :=
  PaperLib.Optimization.goldenSectionIterMax_snd_anti f h.le

/-- Every iterate bracket is contained in the initial bracket `[I.left, I.right]`. -/
theorem Icc_iterMax_subset (f : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) (n : ℕ) :
    Set.Icc (I.iterMax f n).left (I.iterMax f n).right ⊆ Set.Icc I.left I.right :=
  PaperLib.Optimization.goldenSectionIterMax_Icc_subset f h.le n

/-- The bracket width converges geometrically to `0`. -/
theorem tendsto_width_iterMax (f : ℝ → ℝ) (I : Bracket) :
    Tendsto (fun n ↦ (I.iterMax f n).width) atTop (𝓝 0) :=
  PaperLib.Optimization.tendsto_goldenSectionIterMax_width f I.left I.right

/-- Finite termination under an absolute width tolerance `ε > 0`. -/
theorem exists_width_lt (f : ℝ → ℝ) (I : Bracket) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (I.iterMax f n).width < ε :=
  PaperLib.Optimization.exists_goldenSectionIterMax_width_lt f I.left I.right hε

/-- Finite termination under the relative width tolerance `(right - left) / right < ε` when
`0 < I.left < I.right` and `0 < ε`. -/
theorem exists_relWidth_lt (f : ℝ → ℝ) {I : Bracket} (hpos : 0 < I.left) (h : I.left < I.right)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((I.iterMax f n).right - (I.iterMax f n).left) / (I.iterMax f n).right < ε :=
  PaperLib.Optimization.exists_goldenSectionIterMax_relWidth_lt f hpos h hε

end Bracket

/-! ### Section 3: Strict Unimodality and Convergence to the Maximizer -/

section Unimodal

/-- A real-valued function `f` is *strictly unimodal on `[a, b]` with mode `xstar`* if
`xstar ∈ [a, b]`, `f` is strictly increasing on `[a, xstar]`, and `f` is strictly decreasing on
`[xstar, b]`. -/
def IsStrictlyUnimodalOn (f : ℝ → ℝ) (a b xstar : ℝ) : Prop :=
  PaperLib.Optimization.IsStrictUnimodalMaxOn f a b xstar

/-- Definitional unfolding of `PaperLib.Optimization.GoldenSection.IsStrictlyUnimodalOn`. -/
theorem isStrictlyUnimodalOn_def (f : ℝ → ℝ) (a b xstar : ℝ) :
    IsStrictlyUnimodalOn f a b xstar ↔
      xstar ∈ Set.Icc a b ∧ StrictMonoOn f (Set.Icc a xstar) ∧ StrictAntiOn f (Set.Icc xstar b) :=
  PaperLib.Optimization.isStrictUnimodalMaxOn_iff

/-- The mode of a strictly unimodal function is a global maximizer on `[a, b]`. -/
theorem isMaxOn_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {a b xstar : ℝ}
    (hf : IsStrictlyUnimodalOn f a b xstar) :
    IsMaxOn f (Set.Icc a b) xstar :=
  PaperLib.Optimization.IsStrictUnimodalMaxOn.isMaxOn hf

/-- The mode of a strictly unimodal function is the unique maximizer on `[a, b]`. -/
theorem eq_of_isMaxOn_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {a b xstar y : ℝ}
    (hf : IsStrictlyUnimodalOn f a b xstar) (hy : y ∈ Set.Icc a b)
    (hmax : IsMaxOn f (Set.Icc a b) y) :
    y = xstar :=
  PaperLib.Optimization.IsStrictUnimodalMaxOn.eq_of_isMaxOn hf hy hmax

/-- One golden section step preserves membership of the mode `xstar` in the bracket. -/
theorem mem_Icc_stepMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    xstar ∈ Set.Icc (I.stepMax f).left (I.stepMax f).right := by
  rw [Bracket.stepMax_def]
  split_ifs with hcmp
  · exact PaperLib.Optimization.mem_Icc_left_of_ge_of_isStrictUnimodalMaxOn hf
      (lt_goldenLeft h).le (goldenLeft_lt_goldenRight h) hcmp.le
  · exact PaperLib.Optimization.mem_Icc_right_of_ge_of_isStrictUnimodalMaxOn hf
      (goldenLeft_lt_goldenRight h) (goldenRight_lt h).le (le_of_not_gt hcmp)

/-- Restriction of strict unimodality to a subbracket containing `xstar`. -/
theorem isStrictlyUnimodalOn_of_subset {f : ℝ → ℝ} {a b a' b' xstar : ℝ}
    (hf : IsStrictlyUnimodalOn f a b xstar) (ha : a ≤ a') (hb : b' ≤ b)
    (hx : xstar ∈ Set.Icc a' b') :
    IsStrictlyUnimodalOn f a' b' xstar :=
  PaperLib.Optimization.IsStrictUnimodalMaxOn.subset_Icc hf ha hx hb

/-- Every iterate bracket contains the mode `xstar` of a strictly unimodal function. -/
theorem mem_Icc_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) (n : ℕ) :
    xstar ∈ Set.Icc (I.iterMax f n).left (I.iterMax f n).right := by
  induction n with
  | zero =>
    rw [Bracket.iterMax_zero]
    exact hf.mem_Icc
  | succ n ih =>
    rw [Bracket.iterMax_succ]
    have hsub := isStrictlyUnimodalOn_of_subset hf
      (by simpa using Bracket.left_iterMax_mono f h (Nat.zero_le n))
      (by simpa using Bracket.right_iterMax_anti f h (Nat.zero_le n)) ih
    exact mem_Icc_stepMax_of_isStrictlyUnimodalOn (Bracket.left_lt_right_iterMax f h n) hsub

/-- Quantitative error bound: any point `y` inside the `n`-th iterate bracket satisfies
`|y - xstar| ≤ (I.right - I.left) / φ ^ n`. -/
theorem abs_sub_le_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar y : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) (n : ℕ)
    (hy : y ∈ Set.Icc (I.iterMax f n).left (I.iterMax f n).right) :
    |y - xstar| ≤ (I.right - I.left) / φ ^ n := by
  have hx := mem_Icc_iterMax_of_isStrictlyUnimodalOn h hf n
  have hwid := Bracket.width_iterMax f I n
  rw [Bracket.width_def, Bracket.width_def] at hwid
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2, hx.1, hx.2, hwid]

/-- Convergence of any sequence `x n ∈ [(I.iterMax f n).left, (I.iterMax f n).right]` to the mode
`xstar`. -/
theorem tendsto_of_mem_Icc_iterMax {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar)
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (I.iterMax f n).left (I.iterMax f n).right) :
    Tendsto x atTop (𝓝 xstar) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (Bracket.tendsto_width_iterMax f I)
  dsimp only [Function.comp_apply]
  rw [Bracket.width_iterMax, Bracket.width_def]
  exact abs_sub_le_of_isStrictlyUnimodalOn h hf n (hx n)

/-- The left endpoints converge to the mode `xstar`. -/
theorem tendsto_left_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).left) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦ ⟨le_rfl, (Bracket.left_lt_right_iterMax f h n).le⟩

/-- The right endpoints converge to the mode `xstar`. -/
theorem tendsto_right_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).right) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦ ⟨(Bracket.left_lt_right_iterMax f h n).le, le_rfl⟩

/-- The left golden interior probes converge to the mode `xstar`. -/
theorem tendsto_leftProbe_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).leftProbe) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦
    have hn := Bracket.left_lt_right_iterMax f h n
    ⟨(lt_goldenLeft hn).le, ((goldenLeft_lt_goldenRight hn).trans (goldenRight_lt hn)).le⟩

/-- The right golden interior probes converge to the mode `xstar`. -/
theorem tendsto_rightProbe_iterMax_of_isStrictlyUnimodalOn {f : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hf : IsStrictlyUnimodalOn f I.left I.right xstar) :
    Tendsto (fun n ↦ (I.iterMax f n).rightProbe) atTop (𝓝 xstar) :=
  tendsto_of_mem_Icc_iterMax h hf fun n ↦
    have hn := Bracket.left_lt_right_iterMax f h n
    ⟨((lt_goldenLeft hn).trans (goldenLeft_lt_goldenRight hn)).le, (goldenRight_lt hn).le⟩

end Unimodal

/-! ### Section 4: Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Positive witness: `x ↦ -(x - c) ^ 2` is strictly unimodal on `[a, b]` with mode `c` whenever
`c ∈ [a, b]`. -/
theorem isStrictlyUnimodalOn_neg_sq_sub {a b c : ℝ} (hc : c ∈ Set.Icc a b) :
    IsStrictlyUnimodalOn (fun x ↦ -(x - c) ^ 2) a b c :=
  PaperLib.Optimization.isStrictUnimodalMaxOn_neg_sq_sub hc

/-- Sharpness counterexample: without unimodality, one golden section step can discard the global
maximizer on `[0, 1]`. -/
theorem exists_not_mem_stepMax_globalMax :
    ∃ (f : ℝ → ℝ) (I : Bracket) (xstar : ℝ),
      I.left < I.right ∧ IsMaxOn f (Set.Icc I.left I.right) xstar ∧
      xstar ∈ Set.Icc I.left I.right ∧
      xstar ∉ Set.Icc (I.stepMax f).left (I.stepMax f).right := by
  obtain ⟨f, a, b, xstar, hab, hmax, hmem, hnot⟩ :=
    PaperLib.Optimization.exists_not_mem_goldenSectionStepMax_globalMax
  exact ⟨f, ⟨a, b⟩, xstar, hab, hmax, hmem, hnot⟩

end Witnesses

end PaperLib.Optimization.GoldenSection
