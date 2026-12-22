/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination

/-!
# McCormick Convex and Concave Envelopes for Bounded Bilinear Products

Polyhedral relaxation theory of bounded scalar bilinear products `w = x * y` over a compact box
`[xL, xU] × [yL, yU] ⊆ ℝ × ℝ`, following McCormick (1976) and Al-Khayyal and Falk (1983):
piecewise-affine envelopes `mccormickUnder` and `mccormickOver`, the relaxation system
`IsMcCormickProduct` and polyhedron `mccormickPolyhedron`, boundary exactness and singleton
collapse, convexity/concavity and sharp midpoint relaxation/width bounds, the Al-Khayyal–Falk
convex hull theorem over `bilinearGraphOnBox`, four-corner box bounds `mccormickBoxMin` and
`mccormickBoxMax` with sub-box monotonicity, compatibility with `IsMcCormickBinaryProductOn` and
`IsMcCormickBinaryProduct`, and strict relaxation witnesses (with concrete witness verified
internally as `private`). All declarations are proved under standard Lean axioms.

## Main declarations

- `Optimization.mccormickUnder`, `Optimization.mccormickOver`, `Optimization.IsMcCormickProduct`,
  `Optimization.mccormickPolyhedron`, `Optimization.bilinearGraphOnBox`
- `Optimization.mccormickUnder_le_mul`, `Optimization.mul_le_mccormickOver`,
  `Optimization.isMcCormickProduct_mul_self`, `Optimization.IsMcCormickProduct.mono_subbox`
- `Optimization.mccormickUnder_eq_mul_of_boundary`,
  `Optimization.mccormickOver_eq_mul_of_boundary`,
  `Optimization.isMcCormickProduct_singleton_left_iff`,
  `Optimization.isMcCormickProduct_singleton_right_iff`
- `Optimization.convexOn_mccormickUnder`, `Optimization.concaveOn_mccormickOver`,
  `Optimization.convex_mccormickPolyhedron`, `Optimization.mul_sub_mccormickUnder_le`,
  `Optimization.mccormickOver_sub_mul_le`, `Optimization.abs_sub_mul_le_of_isMcCormickProduct`,
  `Optimization.mccormickOver_sub_mccormickUnder_le`
- `Optimization.mccormickCorner`, `Optimization.exists_convex_combo_mccormickCorner`,
  `Optimization.mccormickPolyhedron_eq_convexHull_corners`,
  `Optimization.mccormickPolyhedron_eq_convexHull`
- `Optimization.mccormickBoxMin`, `Optimization.mccormickBoxMax`,
  `Optimization.mccormickBoxMin_le_of_isMcCormickProduct`,
  `Optimization.le_mccormickBoxMax_of_isMcCormickProduct`,
  `Optimization.mccormickBoxMin_mono_subbox`, `Optimization.mccormickBoxMax_anti_subbox`,
  `Optimization.isMcCormickProduct_Icc_zero_one_iff`,
  `Optimization.isMcCormickProduct_zero_one_iff`

## References

* Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua Xu, *NeuralQP: A General Hypergraph-based
  Optimization Framework for Large-scale QCQPs*, arXiv:2410.03720 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace Optimization

/-- Piecewise-affine McCormick convex underestimator of `x * y` on `[xL, xU] × [yL, yU]`. -/
def mccormickUnder (xL xU yL yU x y : ℝ) : ℝ :=
  max (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU)

theorem mccormickUnder_def (xL xU yL yU x y : ℝ) :
    mccormickUnder xL xU yL yU x y =
      max (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU) := by exact Eq.refl _

theorem mccormickUnder_le_iff {xL xU yL yU x y w : ℝ} :
    mccormickUnder xL xU yL yU x y ≤ w ↔
      yL * x + xL * y - xL * yL ≤ w ∧ yU * x + xU * y - xU * yU ≤ w := max_le_iff

/-- Piecewise-affine McCormick concave overestimator of `x * y` on `[xL, xU] × [yL, yU]`. -/
def mccormickOver (xL xU yL yU x y : ℝ) : ℝ :=
  min (yL * x + xU * y - xU * yL) (yU * x + xL * y - xL * yU)

theorem mccormickOver_def (xL xU yL yU x y : ℝ) :
    mccormickOver xL xU yL yU x y =
      min (yL * x + xU * y - xU * yL) (yU * x + xL * y - xL * yU) := by exact Eq.refl _

theorem le_mccormickOver_iff {xL xU yL yU x y w : ℝ} :
    w ≤ mccormickOver xL xU yL yU x y ↔
      w ≤ yL * x + xU * y - xU * yL ∧ w ≤ yU * x + xL * y - xL * yU := le_min_iff

/-- McCormick relaxation predicate for `(x, y, w)` over `[xL, xU] × [yL, yU]`. -/
def IsMcCormickProduct (xL xU yL yU x y w : ℝ) : Prop :=
  xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧
    mccormickUnder xL xU yL yU x y ≤ w ∧ w ≤ mccormickOver xL xU yL yU x y

theorem isMcCormickProduct_def (xL xU yL yU x y w : ℝ) :
    IsMcCormickProduct xL xU yL yU x y w = (xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧
      mccormickUnder xL xU yL yU x y ≤ w ∧ w ≤ mccormickOver xL xU yL yU x y) := by
  exact Eq.refl _

@[simp, grind =] theorem isMcCormickProduct_iff {xL xU yL yU x y w : ℝ} :
    IsMcCormickProduct xL xU yL yU x y w ↔ xL ≤ x ∧ x ≤ xU ∧ yL ≤ y ∧ y ≤ yU ∧
      mccormickUnder xL xU yL yU x y ≤ w ∧ w ≤ mccormickOver xL xU yL yU x y := Iff.rfl

theorem IsMcCormickProduct.left_lower {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : xL ≤ x := h.1

theorem IsMcCormickProduct.left_upper {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : x ≤ xU := h.2.1

theorem IsMcCormickProduct.right_lower {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : yL ≤ y := h.2.2.1

theorem IsMcCormickProduct.right_upper {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : y ≤ yU := h.2.2.2.1

theorem IsMcCormickProduct.under_le {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : mccormickUnder xL xU yL yU x y ≤ w :=
  h.2.2.2.2.1

theorem IsMcCormickProduct.le_over {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : w ≤ mccormickOver xL xU yL yU x y :=
  h.2.2.2.2.2

theorem IsMcCormickProduct.under_lower_le {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : yL * x + xL * y - xL * yL ≤ w :=
  (mccormickUnder_le_iff.mp h.under_le).1

theorem IsMcCormickProduct.under_upper_le {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : yU * x + xU * y - xU * yU ≤ w :=
  (mccormickUnder_le_iff.mp h.under_le).2

theorem IsMcCormickProduct.le_over_lower_upper {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : w ≤ yL * x + xU * y - xU * yL :=
  (le_mccormickOver_iff.mp h.le_over).1

theorem IsMcCormickProduct.le_over_upper_lower {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : w ≤ yU * x + xL * y - xL * yU :=
  (le_mccormickOver_iff.mp h.le_over).2

/-- Polyhedral McCormick relaxation in `ℝ × ℝ × ℝ` over `[xL, xU] × [yL, yU]`. -/
def mccormickPolyhedron (xL xU yL yU : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | IsMcCormickProduct xL xU yL yU p.1 p.2.1 p.2.2}

theorem mccormickPolyhedron_def (xL xU yL yU : ℝ) :
    mccormickPolyhedron xL xU yL yU =
      {p | IsMcCormickProduct xL xU yL yU p.1 p.2.1 p.2.2} := by exact Eq.refl _

@[simp, grind =] theorem mem_mccormickPolyhedron_iff {xL xU yL yU : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ mccormickPolyhedron xL xU yL yU ↔
      IsMcCormickProduct xL xU yL yU p.1 p.2.1 p.2.2 := Iff.rfl

/-- Exact graph in `ℝ × ℝ × ℝ` of `(x, y) ↦ x * y` over `[xL, xU] × [yL, yU]`. -/
def bilinearGraphOnBox (xL xU yL yU : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | xL ≤ p.1 ∧ p.1 ≤ xU ∧ yL ≤ p.2.1 ∧ p.2.1 ≤ yU ∧ p.2.2 = p.1 * p.2.1}

theorem bilinearGraphOnBox_def (xL xU yL yU : ℝ) :
    bilinearGraphOnBox xL xU yL yU =
      {p | xL ≤ p.1 ∧ p.1 ≤ xU ∧ yL ≤ p.2.1 ∧ p.2.1 ≤ yU ∧ p.2.2 = p.1 * p.2.1} := by
  exact Eq.refl _

@[simp, grind =] theorem mem_bilinearGraphOnBox_iff {xL xU yL yU : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ bilinearGraphOnBox xL xU yL yU ↔
      xL ≤ p.1 ∧ p.1 ≤ xU ∧ yL ≤ p.2.1 ∧ p.2.1 ≤ yU ∧ p.2.2 = p.1 * p.2.1 := Iff.rfl

theorem mccormickUnder_swap (xL xU yL yU x y : ℝ) :
    mccormickUnder yL yU xL xU y x = mccormickUnder xL xU yL yU x y := by
  rw [mccormickUnder_def, mccormickUnder_def]; congr 1 <;> ring

theorem mccormickOver_swap (xL xU yL yU x y : ℝ) :
    mccormickOver yL yU xL xU y x = mccormickOver xL xU yL yU x y := by
  rw [mccormickOver_def, mccormickOver_def, min_comm]; congr 1 <;> ring

theorem mccormickOver_eq_neg_mccormickUnder (xL xU yL yU x y : ℝ) :
    mccormickOver xL xU yL yU x y = -mccormickUnder xL xU (-yU) (-yL) x (-y) := by
  rw [mccormickOver_def, mccormickUnder_def]
  have hu1 := min_le_left (yL * x + xU * y - xU * yL) (yU * x + xL * y - xL * yU)
  have hu2 := min_le_right (yL * x + xU * y - xU * yL) (yU * x + xL * y - xL * yU)
  have hl1 := le_max_left (-yU * x + xL * -y - xL * -yU) (-yL * x + xU * -y - xU * -yL)
  have hl2 := le_max_right (-yU * x + xL * -y - xL * -yU) (-yL * x + xU * -y - xU * -yL)
  exact le_antisymm (le_neg.mpr (max_le (by linarith) (by linarith)))
    (le_min (by linarith) (by linarith))

theorem IsMcCormickProduct.swap {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : IsMcCormickProduct yL yU xL xU y x w := by
  rw [isMcCormickProduct_iff] at h ⊢
  rw [mccormickUnder_swap, mccormickOver_swap]
  exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem isMcCormickProduct_swap_iff (xL xU yL yU x y w : ℝ) :
    IsMcCormickProduct yL yU xL xU y x w ↔ IsMcCormickProduct xL xU yL yU x y w :=
  ⟨IsMcCormickProduct.swap, IsMcCormickProduct.swap⟩

theorem mccormickUnder_le_mul {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickUnder xL xU yL yU x y ≤ x * y :=
  mccormickUnder_le_iff.mpr ⟨by nlinarith, by nlinarith⟩

theorem mul_le_mccormickOver {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    x * y ≤ mccormickOver xL xU yL yU x y :=
  le_mccormickOver_iff.mpr ⟨by nlinarith, by nlinarith⟩

theorem mccormickUnder_le_mccormickOver {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickUnder xL xU yL yU x y ≤ mccormickOver xL xU yL yU x y :=
  (mccormickUnder_le_mul hxL hxU hyL hyU).trans (mul_le_mccormickOver hxL hxU hyL hyU)

theorem isMcCormickProduct_mul_self {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    IsMcCormickProduct xL xU yL yU x y (x * y) :=
  ⟨hxL, hxU, hyL, hyU, mccormickUnder_le_mul hxL hxU hyL hyU,
    mul_le_mccormickOver hxL hxU hyL hyU⟩

theorem bilinearGraphOnBox_subset_mccormickPolyhedron (xL xU yL yU : ℝ) :
    bilinearGraphOnBox xL xU yL yU ⊆ mccormickPolyhedron xL xU yL yU := by
  rintro ⟨x, y, w⟩ h
  rcases mem_bilinearGraphOnBox_iff.mp h with ⟨hxL, hxU, hyL, hyU, hw⟩
  dsimp only at hxL hxU hyL hyU hw
  exact hw ▸ isMcCormickProduct_mul_self hxL hxU hyL hyU

theorem mccormickUnder_mono_subbox {xL xU yL yU xL' xU' yL' yU' x y : ℝ}
    (hxL : xL ≤ xL') (hxL' : xL' ≤ x) (hxU' : x ≤ xU') (hxU : xU' ≤ xU)
    (hyL : yL ≤ yL') (hyL' : yL' ≤ y) (hyU' : y ≤ yU') (hyU : yU' ≤ yU) :
    mccormickUnder xL xU yL yU x y ≤ mccormickUnder xL' xU' yL' yU' x y := by
  rw [mccormickUnder_le_iff, mccormickUnder_def]
  exact ⟨le_trans (by nlinarith) (le_max_left _ _), le_trans (by nlinarith) (le_max_right _ _)⟩

theorem mccormickOver_anti_subbox {xL xU yL yU xL' xU' yL' yU' x y : ℝ}
    (hxL : xL ≤ xL') (hxL' : xL' ≤ x) (hxU' : x ≤ xU') (hxU : xU' ≤ xU)
    (hyL : yL ≤ yL') (hyL' : yL' ≤ y) (hyU' : y ≤ yU') (hyU : yU' ≤ yU) :
    mccormickOver xL' xU' yL' yU' x y ≤ mccormickOver xL xU yL yU x y := by
  rw [le_mccormickOver_iff, mccormickOver_def]
  exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (min_le_right _ _) (by nlinarith)⟩

theorem IsMcCormickProduct.mono_subbox {xL xU yL yU xL' xU' yL' yU' x y w : ℝ}
    (h : IsMcCormickProduct xL' xU' yL' yU' x y w)
    (hxL : xL ≤ xL') (hxU : xU' ≤ xU) (hyL : yL ≤ yL') (hyU : yU' ≤ yU) :
    IsMcCormickProduct xL xU yL yU x y w :=
  ⟨hxL.trans h.left_lower, h.left_upper.trans hxU, hyL.trans h.right_lower, h.right_upper.trans hyU,
    (mccormickUnder_mono_subbox hxL h.left_lower h.left_upper hxU
      hyL h.right_lower h.right_upper hyU).trans h.under_le,
    h.le_over.trans (mccormickOver_anti_subbox hxL h.left_lower h.left_upper hxU
      hyL h.right_lower h.right_upper hyU)⟩

/-! ### Boundary exactness, corner evaluations, and singleton-interval collapse -/

theorem mccormickUnder_eq_mul_of_boundary {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU)
    (hbd : x = xL ∨ x = xU ∨ y = yL ∨ y = yU) :
    mccormickUnder xL xU yL yU x y = x * y := by
  refine le_antisymm (mccormickUnder_le_mul hxL hxU hyL hyU) ?_
  rw [mccormickUnder_def]; rcases hbd with rfl | rfl | rfl | rfl
  exacts [le_trans (by linarith) (le_max_left _ _), le_trans (by linarith) (le_max_right _ _),
    le_trans (by linarith) (le_max_left _ _), le_trans (by linarith) (le_max_right _ _)]

theorem mccormickOver_eq_mul_of_boundary {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU)
    (hbd : x = xL ∨ x = xU ∨ y = yL ∨ y = yU) :
    mccormickOver xL xU yL yU x y = x * y := by
  refine le_antisymm ?_ (mul_le_mccormickOver hxL hxU hyL hyU)
  rw [mccormickOver_def]; rcases hbd with rfl | rfl | rfl | rfl
  exacts [le_trans (min_le_right _ _) (by linarith), le_trans (min_le_left _ _) (by linarith),
    le_trans (min_le_left _ _) (by linarith), le_trans (min_le_right _ _) (by linarith)]

theorem IsMcCormickProduct.eq_mul_of_boundary {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w)
    (hbd : x = xL ∨ x = xU ∨ y = yL ∨ y = yU) : w = x * y := by
  linarith [h.under_le, h.le_over,
    mccormickUnder_eq_mul_of_boundary h.left_lower h.left_upper h.right_lower h.right_upper hbd,
    mccormickOver_eq_mul_of_boundary h.left_lower h.left_upper h.right_lower h.right_upper hbd]

theorem isMcCormickProduct_boundary_iff {xL xU yL yU x y w : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU)
    (hbd : x = xL ∨ x = xU ∨ y = yL ∨ y = yU) :
    IsMcCormickProduct xL xU yL yU x y w ↔ w = x * y :=
  ⟨fun h ↦ h.eq_mul_of_boundary hbd,
    fun hw ↦ hw ▸ isMcCormickProduct_mul_self hxL hxU hyL hyU⟩

theorem mccormickUnder_bot_bot {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    mccormickUnder xL xU yL yU xL yL = xL * yL :=
  mccormickUnder_eq_mul_of_boundary le_rfl hx le_rfl hy (Or.inl rfl)

@[simp] theorem mccormickUnder_bot_top (xL xU yL yU : ℝ) :
    mccormickUnder xL xU yL yU xL yU = xL * yU := by
  rw [mccormickUnder_def, show yL * xL + xL * yU - xL * yL = xL * yU by ring,
    show yU * xL + xU * yU - xU * yU = xL * yU by ring, max_self]

@[simp] theorem mccormickUnder_top_bot (xL xU yL yU : ℝ) :
    mccormickUnder xL xU yL yU xU yL = xU * yL := by
  rw [mccormickUnder_def, show yL * xU + xL * yL - xL * yL = xU * yL by ring,
    show yU * xU + xU * yL - xU * yU = xU * yL by ring, max_self]

theorem mccormickUnder_top_top {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    mccormickUnder xL xU yL yU xU yU = xU * yU :=
  mccormickUnder_eq_mul_of_boundary hx le_rfl hy le_rfl (Or.inr (Or.inl rfl))

@[simp] theorem mccormickOver_bot_bot (xL xU yL yU : ℝ) :
    mccormickOver xL xU yL yU xL yL = xL * yL := by
  rw [mccormickOver_def, show yL * xL + xU * yL - xU * yL = xL * yL by ring,
    show yU * xL + xL * yL - xL * yU = xL * yL by ring, min_self]

theorem mccormickOver_bot_top {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    mccormickOver xL xU yL yU xL yU = xL * yU :=
  mccormickOver_eq_mul_of_boundary le_rfl hx hy le_rfl (Or.inl rfl)

theorem mccormickOver_top_bot {xL xU yL yU : ℝ} (hx : xL ≤ xU) (hy : yL ≤ yU) :
    mccormickOver xL xU yL yU xU yL = xU * yL :=
  mccormickOver_eq_mul_of_boundary hx le_rfl le_rfl hy (Or.inr (Or.inl rfl))

@[simp] theorem mccormickOver_top_top (xL xU yL yU : ℝ) :
    mccormickOver xL xU yL yU xU yU = xU * yU := by
  rw [mccormickOver_def, show yL * xU + xU * yU - xU * yL = xU * yU by ring,
    show yU * xU + xL * yU - xL * yU = xU * yU by ring, min_self]

theorem isMcCormickProduct_singleton_left_iff {xL xU yL yU x y w : ℝ} (hx : xL = xU) :
    IsMcCormickProduct xL xU yL yU x y w ↔ x = xL ∧ yL ≤ y ∧ y ≤ yU ∧ w = xL * y := by
  subst hx; refine ⟨fun h ↦ ?_, fun ⟨hx_eq, hyL, hyU, hw⟩ ↦ ?_⟩
  · have hx_eq : x = xL := le_antisymm h.left_upper h.left_lower
    exact ⟨hx_eq, h.right_lower, h.right_upper, hx_eq ▸ h.eq_mul_of_boundary (Or.inl hx_eq)⟩
  · rw [hx_eq, hw]; exact isMcCormickProduct_mul_self le_rfl le_rfl hyL hyU

theorem isMcCormickProduct_singleton_right_iff {xL xU yL yU x y w : ℝ} (hy : yL = yU) :
    IsMcCormickProduct xL xU yL yU x y w ↔ xL ≤ x ∧ x ≤ xU ∧ y = yL ∧ w = x * yL := by
  rw [← isMcCormickProduct_swap_iff, isMcCormickProduct_singleton_left_iff hy, mul_comm yL x]
  tauto

/-! ### Convexity, concavity, and sharp midpoint relaxation/width bounds -/

theorem convexOn_mccormickUnder (xL xU yL yU : ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ mccormickUnder xL xU yL yU p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rw [mccormickUnder_le_iff, mccormickUnder_def, mccormickUnder_def]
  have hc1 : yL * (a * p.1 + b * q.1) + xL * (a * p.2 + b * q.2) - xL * yL =
      a * (yL * p.1 + xL * p.2 - xL * yL) + b * (yL * q.1 + xL * q.2 - xL * yL) := by
    linear_combination (xL * yL) * hab
  have hc2 : yU * (a * p.1 + b * q.1) + xU * (a * p.2 + b * q.2) - xU * yU =
      a * (yU * p.1 + xU * p.2 - xU * yU) + b * (yU * q.1 + xU * q.2 - xU * yU) := by
    linear_combination (xU * yU) * hab
  exact ⟨hc1.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)),
    hc2.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))⟩

theorem concaveOn_mccormickOver (xL xU yL yU : ℝ) :
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ mccormickOver xL xU yL yU p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rw [le_mccormickOver_iff, mccormickOver_def, mccormickOver_def]
  have hc1 : yL * (a * p.1 + b * q.1) + xU * (a * p.2 + b * q.2) - xU * yL =
      a * (yL * p.1 + xU * p.2 - xU * yL) + b * (yL * q.1 + xU * q.2 - xU * yL) := by
    linear_combination (xU * yL) * hab
  have hc2 : yU * (a * p.1 + b * q.1) + xL * (a * p.2 + b * q.2) - xL * yU =
      a * (yU * p.1 + xL * p.2 - xL * yU) + b * (yU * q.1 + xL * q.2 - xL * yU) := by
    linear_combination (xL * yU) * hab
  exact ⟨(add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans_eq hc1.symm,
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans_eq hc2.symm⟩

theorem convex_mccormickPolyhedron (xL xU yL yU : ℝ) :
    Convex ℝ (mccormickPolyhedron xL xU yL yU) := by
  rintro ⟨x₁, y₁, w₁⟩ h₁ ⟨x₂, y₂, w₂⟩ h₂ a b ha hb hab
  simp only [mem_mccormickPolyhedron_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, isMcCormickProduct_iff] at h₁ h₂ ⊢
  have hx := (convex_Icc xL xU) ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ ha hb hab
  have hy := (convex_Icc yL yU) ⟨h₁.2.2.1, h₁.2.2.2.1⟩ ⟨h₂.2.2.1, h₂.2.2.2.1⟩ ha hb hab
  have hconv := (convexOn_mccormickUnder xL xU yL yU).2
    (Set.mem_univ (x₁, y₁)) (Set.mem_univ (x₂, y₂)) ha hb hab
  have hconc := (concaveOn_mccormickOver xL xU yL yU).2
    (Set.mem_univ (x₁, y₁)) (Set.mem_univ (x₂, y₂)) ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add] at hconv hconc
  exact ⟨hx.1, hx.2, hy.1, hy.2,
    hconv.trans (add_le_add (mul_le_mul_of_nonneg_left h₁.2.2.2.2.1 ha)
      (mul_le_mul_of_nonneg_left h₂.2.2.2.2.1 hb)),
    (add_le_add (mul_le_mul_of_nonneg_left h₁.2.2.2.2.2 ha)
      (mul_le_mul_of_nonneg_left h₂.2.2.2.2.2 hb)).trans hconc⟩

theorem mul_sub_mccormickUnder_le {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    x * y - mccormickUnder xL xU yL yU x y ≤ (xU - xL) * (yU - yL) / 4 := by
  set d := x * y - mccormickUnder xL xU yL yU x y
  have hB : 0 ≤ (xU - xL) * (yU - yL) :=
    mul_nonneg (sub_nonneg.mpr (hxL.trans hxU)) (sub_nonneg.mpr (hyL.trans hyU))
  rcases le_or_gt d 0 with hd | hd
  · linarith
  · have hd1 : d ≤ (x - xL) * (y - yL) := by
      have := le_max_left (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU)
      rw [← mccormickUnder_def] at this; nlinarith
    have hd2 : d ≤ (xU - x) * (yU - y) := by
      have := le_max_right (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU)
      rw [← mccormickUnder_def] at this; nlinarith
    have hprod : d * d ≤ ((x - xL) * (xU - x)) * ((y - yL) * (yU - y)) :=
      (mul_le_mul hd1 hd2 hd.le (mul_nonneg (sub_nonneg.mpr hxL) (sub_nonneg.mpr hyL))).trans_eq
        (by ring)
    have hxy := mul_le_mul
      (show 4 * ((x - xL) * (xU - x)) ≤ (xU - xL) ^ 2 by nlinarith [sq_nonneg (2 * x - xL - xU)])
      (show 4 * ((y - yL) * (yU - y)) ≤ (yU - yL) ^ 2 by nlinarith [sq_nonneg (2 * y - yL - yU)])
      (by nlinarith) (sq_nonneg (xU - xL))
    nlinarith

theorem mccormickOver_sub_mul_le {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickOver xL xU yL yU x y - x * y ≤ (xU - xL) * (yU - yL) / 4 := by
  have h := mul_sub_mccormickUnder_le hxL hxU (neg_le_neg hyU) (neg_le_neg hyL)
  rw [mccormickOver_eq_neg_mccormickUnder]; linarith

theorem abs_sub_mul_le_of_isMcCormickProduct {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) :
    |w - x * y| ≤ (xU - xL) * (yU - yL) / 4 := by
  rw [abs_sub_le_iff]
  have hover := mccormickOver_sub_mul_le h.left_lower h.left_upper h.right_lower h.right_upper
  have hunder := mul_sub_mccormickUnder_le h.left_lower h.left_upper h.right_lower h.right_upper
  exact ⟨by linarith [h.le_over], by linarith [h.under_le]⟩

theorem mccormickOver_sub_mccormickUnder_le (xL xU yL yU x y : ℝ) :
    mccormickOver xL xU yL yU x y - mccormickUnder xL xU yL yU x y ≤
      (xU - xL) * (yU - yL) / 2 := by
  rw [mccormickOver_def, mccormickUnder_def]
  have hu1 := min_le_left (yL * x + xU * y - xU * yL) (yU * x + xL * y - xL * yU)
  have hu2 := min_le_right (yL * x + xU * y - xU * yL) (yU * x + xL * y - xL * yU)
  have hl1 := le_max_left (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU)
  have hl2 := le_max_right (yL * x + xL * y - xL * yL) (yU * x + xU * y - xU * yU)
  linarith

theorem mccormickUnder_midpoint (xL xU yL yU : ℝ) :
    mccormickUnder xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) = (xU * yL + xL * yU) / 2 := by
  rw [mccormickUnder_def,
    show yL * ((xL + xU) / 2) + xL * ((yL + yU) / 2) - xL * yL = (xU * yL + xL * yU) / 2 by ring,
    show yU * ((xL + xU) / 2) + xU * ((yL + yU) / 2) - xU * yU = (xU * yL + xL * yU) / 2 by ring,
    max_self]

theorem mccormickOver_midpoint (xL xU yL yU : ℝ) :
    mccormickOver xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) = (xL * yL + xU * yU) / 2 := by
  rw [mccormickOver_def,
    show yL * ((xL + xU) / 2) + xU * ((yL + yU) / 2) - xU * yL = (xL * yL + xU * yU) / 2 by ring,
    show yU * ((xL + xU) / 2) + xL * ((yL + yU) / 2) - xL * yU = (xL * yL + xU * yU) / 2 by ring,
    min_self]

theorem mul_sub_mccormickUnder_midpoint (xL xU yL yU : ℝ) :
    ((xL + xU) / 2) * ((yL + yU) / 2) -
      mccormickUnder xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) =
      (xU - xL) * (yU - yL) / 4 := by rw [mccormickUnder_midpoint]; ring

theorem mccormickOver_sub_mul_midpoint (xL xU yL yU : ℝ) :
    mccormickOver xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) -
      ((xL + xU) / 2) * ((yL + yU) / 2) =
      (xU - xL) * (yU - yL) / 4 := by rw [mccormickOver_midpoint]; ring

theorem mccormickOver_sub_mccormickUnder_midpoint (xL xU yL yU : ℝ) :
    mccormickOver xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) -
      mccormickUnder xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2) =
      (xU - xL) * (yU - yL) / 2 := by rw [mccormickOver_midpoint, mccormickUnder_midpoint]; ring

/-! ### Al-Khayyal–Falk (1983) convex hull theorem -/

/-- The four lifted corner points of `bilinearGraphOnBox xL xU yL yU`. -/
def mccormickCorner (xL xU yL yU : ℝ) : Fin 4 → ℝ × ℝ × ℝ
  | 0 => (xL, yL, xL * yL)
  | 1 => (xU, yL, xU * yL)
  | 2 => (xL, yU, xL * yU)
  | 3 => (xU, yU, xU * yU)

theorem mccormickCorner_def (xL xU yL yU : ℝ) :
    mccormickCorner xL xU yL yU = fun
      | 0 => (xL, yL, xL * yL) | 1 => (xU, yL, xU * yL)
      | 2 => (xL, yU, xL * yU) | 3 => (xU, yU, xU * yU) := by exact Eq.refl _

theorem mccormickCorner_mem_bilinearGraphOnBox {xL xU yL yU : ℝ}
    (hx : xL ≤ xU) (hy : yL ≤ yU) (i : Fin 4) :
    mccormickCorner xL xU yL yU i ∈ bilinearGraphOnBox xL xU yL yU := by
  fin_cases i <;> simp [mccormickCorner, hx, hy]

private theorem exists_unit_weight {a b u : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - s) * a + s * b = u := by
  rcases (ha.trans hb).eq_or_lt with rfl | hlt
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hne : b - a ≠ 0 := hpos.ne'
    refine ⟨(u - a) / (b - a), div_nonneg (sub_nonneg.mpr ha) hpos.le,
      (div_le_one hpos).mpr (by linarith), by field_simp; ring⟩

theorem exists_convex_combo_mccormickCorner {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) :
    ∃ lam : Fin 4 → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      ∑ i, lam i • mccormickCorner xL xU yL yU i = (x, y, w) := by
  have hx : xL ≤ xU := h.left_lower.trans h.left_upper
  have hy : yL ≤ yU := h.right_lower.trans h.right_upper
  by_cases hdeg : xL = xU ∨ yL = yU
  · have hbd : x = xL ∨ x = xU ∨ y = yL ∨ y = yU := by
      rcases hdeg with rfl | rfl
      · exact Or.inl (le_antisymm h.left_upper h.left_lower)
      · exact Or.inr (Or.inr (Or.inl (le_antisymm h.right_upper h.right_lower)))
    have hw : w = x * y := h.eq_mul_of_boundary hbd
    obtain ⟨s, hs0, hs1, hsx⟩ := exists_unit_weight h.left_lower h.left_upper
    obtain ⟨t, ht0, ht1, hty⟩ := exists_unit_weight h.right_lower h.right_upper
    refine ⟨![(1 - s) * (1 - t), s * (1 - t), (1 - s) * t, s * t],
      fun i ↦ by fin_cases i <;> exact mul_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · rw [Fin.sum_univ_four]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [mccormickCorner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
      exacts [by linear_combination hsx, by linear_combination hty, by rw [hw, ← hsx, ← hty]; ring]
  · push Not at hdeg
    let D := (xU - xL) * (yU - yL)
    have hD : 0 < D := mul_pos (sub_pos.mpr (lt_of_le_of_ne hx hdeg.1))
      (sub_pos.mpr (lt_of_le_of_ne hy hdeg.2))
    have hDne : D ≠ 0 := hD.ne'
    refine ⟨![(w - (yU * x + xU * y - xU * yU)) / D, ((yU * x + xL * y - xL * yU) - w) / D,
        ((yL * x + xU * y - xU * yL) - w) / D, (w - (yL * x + xL * y - xL * yL)) / D],
      fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> exact div_nonneg
        (by linarith [h.under_upper_le, h.le_over_upper_lower,
          h.le_over_lower_upper, h.under_lower_le]) hD.le
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hDne]; dsimp only [D]; ring
    · rw [Fin.sum_univ_four]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [mccormickCorner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add] <;>
        field_simp [hDne] <;> dsimp only [D] <;> ring

theorem mccormickPolyhedron_eq_convexHull_corners {xL xU yL yU : ℝ}
    (hx : xL ≤ xU) (hy : yL ≤ yU) :
    mccormickPolyhedron xL xU yL yU =
      convexHull ℝ (Set.range (mccormickCorner xL xU yL yU)) := by
  refine Set.Subset.antisymm (fun ⟨x, y, w⟩ hp ↦ ?_) ?_
  · obtain ⟨lam, hlam0, hlam1, hsum⟩ := exists_convex_combo_mccormickCorner hp
    exact hsum ▸ (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hlam0 i) hlam1
      (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)
  · refine convexHull_min ?_ (convex_mccormickPolyhedron xL xU yL yU)
    rintro _ ⟨i, rfl⟩
    exact bilinearGraphOnBox_subset_mccormickPolyhedron xL xU yL yU
      (mccormickCorner_mem_bilinearGraphOnBox hx hy i)

/-- **Al-Khayyal–Falk Theorem (1983)**: for `xL ≤ xU` and `yL ≤ yU`, `mccormickPolyhedron` equals
the convex hull of `bilinearGraphOnBox`. -/
theorem mccormickPolyhedron_eq_convexHull {xL xU yL yU : ℝ}
    (hx : xL ≤ xU) (hy : yL ≤ yU) :
    mccormickPolyhedron xL xU yL yU = convexHull ℝ (bilinearGraphOnBox xL xU yL yU) := by
  refine Set.Subset.antisymm ?_
    (convexHull_min (bilinearGraphOnBox_subset_mccormickPolyhedron xL xU yL yU)
      (convex_mccormickPolyhedron xL xU yL yU))
  rw [mccormickPolyhedron_eq_convexHull_corners hx hy]
  exact convexHull_mono (by rintro _ ⟨i, rfl⟩; exact mccormickCorner_mem_bilinearGraphOnBox hx hy i)

/-! ### Four-corner box product bounds, binary compatibility, and strict witness -/

/-- Minimum of the four box-corner products `xL * yL`, `xL * yU`, `xU * yL`, `xU * yU`. -/
def mccormickBoxMin (xL xU yL yU : ℝ) : ℝ :=
  min (min (xL * yL) (xL * yU)) (min (xU * yL) (xU * yU))

theorem mccormickBoxMin_def (xL xU yL yU : ℝ) :
    mccormickBoxMin xL xU yL yU =
      min (min (xL * yL) (xL * yU)) (min (xU * yL) (xU * yU)) := by exact Eq.refl _

/-- Maximum of the four box-corner products `xL * yL`, `xL * yU`, `xU * yL`, `xU * yU`. -/
def mccormickBoxMax (xL xU yL yU : ℝ) : ℝ :=
  max (max (xL * yL) (xL * yU)) (max (xU * yL) (xU * yU))

theorem mccormickBoxMax_def (xL xU yL yU : ℝ) :
    mccormickBoxMax xL xU yL yU =
      max (max (xL * yL) (xL * yU)) (max (xU * yL) (xU * yU)) := by exact Eq.refl _

private theorem mccormickBoxMin_le_corner (xL xU yL yU : ℝ) (i : Fin 4) :
    mccormickBoxMin xL xU yL yU ≤ (mccormickCorner xL xU yL yU i).2.2 := by
  rw [mccormickBoxMin_def]; fin_cases i <;> simp only [mccormickCorner]
  exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_right _ _)]

private theorem corner_le_mccormickBoxMax (xL xU yL yU : ℝ) (i : Fin 4) :
    (mccormickCorner xL xU yL yU i).2.2 ≤ mccormickBoxMax xL xU yL yU := by
  rw [mccormickBoxMax_def]; fin_cases i <;> simp only [mccormickCorner]
  exacts [(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)]

theorem mccormickBoxMin_le_of_isMcCormickProduct {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : mccormickBoxMin xL xU yL yU ≤ w := by
  obtain ⟨lam, hlam0, hlam1, hsum⟩ := exists_convex_combo_mccormickCorner h
  have hw : w = ∑ i : Fin 4, lam i * (mccormickCorner xL xU yL yU i).2.2 := by
    simpa [Fin.sum_univ_four] using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hsum.symm
  rw [hw, ← one_mul (mccormickBoxMin xL xU yL yU), ← hlam1, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (mccormickBoxMin_le_corner xL xU yL yU i) (hlam0 i)

theorem le_mccormickBoxMax_of_isMcCormickProduct {xL xU yL yU x y w : ℝ}
    (h : IsMcCormickProduct xL xU yL yU x y w) : w ≤ mccormickBoxMax xL xU yL yU := by
  obtain ⟨lam, hlam0, hlam1, hsum⟩ := exists_convex_combo_mccormickCorner h
  have hw : w = ∑ i : Fin 4, lam i * (mccormickCorner xL xU yL yU i).2.2 := by
    simpa [Fin.sum_univ_four] using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hsum.symm
  rw [hw, ← one_mul (mccormickBoxMax xL xU yL yU), ← hlam1, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (corner_le_mccormickBoxMax xL xU yL yU i) (hlam0 i)

theorem mccormickBoxMin_le_mul {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    mccormickBoxMin xL xU yL yU ≤ x * y :=
  mccormickBoxMin_le_of_isMcCormickProduct (isMcCormickProduct_mul_self hxL hxU hyL hyU)

theorem mul_le_mccormickBoxMax {xL xU yL yU x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    x * y ≤ mccormickBoxMax xL xU yL yU :=
  le_mccormickBoxMax_of_isMcCormickProduct (isMcCormickProduct_mul_self hxL hxU hyL hyU)

theorem mccormickBoxMin_mono_subbox {xL xU yL yU xL' xU' yL' yU' : ℝ}
    (hxL : xL ≤ xL') (hxU : xU' ≤ xU) (hyL : yL ≤ yL') (hyU : yU' ≤ yU)
    (hx' : xL' ≤ xU') (hy' : yL' ≤ yU') :
    mccormickBoxMin xL xU yL yU ≤ mccormickBoxMin xL' xU' yL' yU' := by
  rw [mccormickBoxMin_def xL' xU' yL' yU']
  exact le_min
    (le_min (mccormickBoxMin_le_mul hxL (hx'.trans hxU) hyL (hy'.trans hyU))
      (mccormickBoxMin_le_mul hxL (hx'.trans hxU) (hyL.trans hy') hyU))
    (le_min (mccormickBoxMin_le_mul (hxL.trans hx') hxU hyL (hy'.trans hyU))
      (mccormickBoxMin_le_mul (hxL.trans hx') hxU (hyL.trans hy') hyU))

theorem mccormickBoxMax_anti_subbox {xL xU yL yU xL' xU' yL' yU' : ℝ}
    (hxL : xL ≤ xL') (hxU : xU' ≤ xU) (hyL : yL ≤ yL') (hyU : yU' ≤ yU)
    (hx' : xL' ≤ xU') (hy' : yL' ≤ yU') :
    mccormickBoxMax xL' xU' yL' yU' ≤ mccormickBoxMax xL xU yL yU := by
  rw [mccormickBoxMax_def xL' xU' yL' yU']
  exact max_le
    (max_le (mul_le_mccormickBoxMax hxL (hx'.trans hxU) hyL (hy'.trans hyU))
      (mul_le_mccormickBoxMax hxL (hx'.trans hxU) (hyL.trans hy') hyU))
    (max_le (mul_le_mccormickBoxMax (hxL.trans hx') hxU hyL (hy'.trans hyU))
      (mul_le_mccormickBoxMax (hxL.trans hx') hxU (hyL.trans hy') hyU))

theorem mccormickUnder_zero_one (xU x z : ℝ) :
    mccormickUnder 0 xU 0 1 x z = max 0 (x + xU * z - xU) := by
  rw [mccormickUnder_def]; congr 1 <;> ring

theorem mccormickOver_zero_one (xU x z : ℝ) :
    mccormickOver 0 xU 0 1 x z = min (xU * z) x := by
  rw [mccormickOver_def]; congr 1 <;> ring

theorem isMcCormickProduct_Icc_zero_one_iff (xL xU x z v : ℝ) :
    IsMcCormickProduct xL xU 0 1 x z v ↔
      xL ≤ x ∧ x ≤ xU ∧ 0 ≤ z ∧ z ≤ 1 ∧
        PaperLib.Optimization.IsMcCormickBinaryProductOn xL xU x z v := by
  rw [isMcCormickProduct_iff, PaperLib.Optimization.isMcCormickBinaryProductOn_iff,
    mccormickUnder_le_iff, le_mccormickOver_iff]
  constructor
  · rintro ⟨hxL, hxU, hz0, hz1, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨hxL, hxU, hz0, hz1, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · rintro ⟨hxL, hxU, hz0, hz1, ⟨h1, h2, h3, h4⟩⟩
    exact ⟨hxL, hxU, hz0, hz1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem isMcCormickProduct_zero_one_iff (xU x z v : ℝ) :
    IsMcCormickProduct 0 xU 0 1 x z v ↔
      0 ≤ x ∧ x ≤ xU ∧ 0 ≤ z ∧ z ≤ 1 ∧
        PaperLib.Optimization.IsMcCormickBinaryProduct xU x z v := by
  rw [isMcCormickProduct_Icc_zero_one_iff,
    PaperLib.Optimization.isMcCormickBinaryProductOn_zero_iff]

theorem exists_mem_mccormickPolyhedron_not_mem_bilinearGraphOnBox {xL xU yL yU : ℝ}
    (hx : xL < xU) (hy : yL < yU) :
    ∃ p ∈ mccormickPolyhedron xL xU yL yU, p ∉ bilinearGraphOnBox xL xU yL yU := by
  refine ⟨((xL + xU) / 2, (yL + yU) / 2,
    mccormickOver xL xU yL yU ((xL + xU) / 2) ((yL + yU) / 2)), ?_, ?_⟩
  · simp only [mem_mccormickPolyhedron_iff, isMcCormickProduct_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      mccormickUnder_le_mccormickOver (by linarith) (by linarith) (by linarith) (by linarith),
      le_rfl⟩
  · simp only [mem_bilinearGraphOnBox_iff, not_and]
    intro _ _ _ _ heq
    have hgap := mccormickOver_sub_mul_midpoint xL xU yL yU
    have hpos : 0 < (xU - xL) * (yU - yL) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
    linarith

theorem not_convex_bilinearGraphOnBox {xL xU yL yU : ℝ} (hx : xL < xU) (hy : yL < yU) :
    ¬ Convex ℝ (bilinearGraphOnBox xL xU yL yU) := by
  intro hconv
  obtain ⟨p, hp_poly, hp_not_graph⟩ :=
    exists_mem_mccormickPolyhedron_not_mem_bilinearGraphOnBox hx hy
  rw [mccormickPolyhedron_eq_convexHull hx.le hy.le, hconv.convexHull_eq] at hp_poly
  exact hp_not_graph hp_poly

private theorem mccormick_sign_indefinite_box_witness :
    mccormickBoxMin (-1) 2 (-2) 3 = -4 ∧
      mccormickUnder (-1) 2 (-2) 3 (1 / 2) (1 / 2) = -7 / 2 ∧
      mccormickOver (-1) 2 (-2) 3 (1 / 2) (1 / 2) = 4 ∧
      mccormickBoxMax (-1) 2 (-2) 3 = 6 ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ), (4 : ℝ)) ∈ mccormickPolyhedron (-1) 2 (-2) 3 ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ), (4 : ℝ)) ∉ bilinearGraphOnBox (-1) 2 (-2) 3 := by
  have hmin : mccormickBoxMin (-1) 2 (-2) 3 = -4 := by rw [mccormickBoxMin_def]; norm_num
  have hunder : mccormickUnder (-1) 2 (-2) 3 (1 / 2) (1 / 2) = -7 / 2 := by
    rw [mccormickUnder_def]; norm_num
  have hover : mccormickOver (-1) 2 (-2) 3 (1 / 2) (1 / 2) = 4 := by
    rw [mccormickOver_def]; norm_num
  have hmax : mccormickBoxMax (-1) 2 (-2) 3 = 6 := by rw [mccormickBoxMax_def]; norm_num
  refine ⟨hmin, hunder, hover, hmax, ?_, ?_⟩
  · rw [mem_mccormickPolyhedron_iff, isMcCormickProduct_iff, hunder, hover]; norm_num
  · rw [mem_bilinearGraphOnBox_iff]; norm_num

end Optimization
