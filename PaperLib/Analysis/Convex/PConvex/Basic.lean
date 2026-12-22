/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# $p$-Convex Segments, $p$-Convex Sets, and Topological Interior Regularity

This module develops $p$-convex segments and $p$-convex subsets of real modules, seminormed and
normed spaces, and topological vector spaces for $0 < p \le 1$ (and general $p > 0$ where valid),
covering $\ell^p$-arc scalar bounds, equivalent characterizations, origin contraction and exponent
monotonicity, algebraic operations, positive cones, real intervals, metric balls, and topological
interior--closure regularity.

## Main definitions

- `PaperLib.Convex.openPSegment`, `PaperLib.Convex.halfOpenPSegment`,
  `PaperLib.Convex.closedPSegment`, `PaperLib.Convex.PConvex`: $p$-convex segments and sets.
- `PaperLib.Convex.IsPosCone`, `PaperLib.Convex.PConvex.toConvexCone`: positive cones and the
  induced `ConvexCone`.

## Main results

- `PaperLib.Convex.pConvex_iff_closedPSegment_subset`,
  `PaperLib.Convex.pConvex_iff_forall_Icc_one_sub_rpow`,
  `PaperLib.Convex.pConvex_iff_forall_Icc_rpow`,
  `PaperLib.Convex.pConvex_one_iff_convex`: equivalent characterizations.
- `PaperLib.Convex.PConvex.starConvex_zero`, `PaperLib.Convex.PConvex.smul_mem_of_zero_mem`,
  `PaperLib.Convex.PConvex.mono_of_zero_mem`: origin contraction and exponent monotonicity.
- `PaperLib.Convex.PConvex.add_subset_of_isPosCone`,
  `PaperLib.Convex.add_subset_iff_isPosCone_and_exists_pConvex`: positive cones and additive
  closure.
- `PaperLib.Convex.pConvex_Ioi`, `PaperLib.Convex.pConvex_Ici`, `PaperLib.Convex.pConvex_Iio`,
  `PaperLib.Convex.pConvex_Iic`, `PaperLib.Convex.pConvex_Ioo`, `PaperLib.Convex.pConvex_Ioc`,
  `PaperLib.Convex.pConvex_Ico`, `PaperLib.Convex.pConvex_Icc`,
  `PaperLib.Convex.zero_mem_of_pConvex_of_neg_of_pos`: real intervals and zero.
- `PaperLib.Convex.pConvex_ball_of_zero_mem`, `PaperLib.Convex.pConvex_closedBall_of_zero_mem`,
  `PaperLib.Convex.pConvex_ball_norm`, `PaperLib.Convex.not_pConvex_ball_of_le_half`:
  $p$-convexity and non-$p$-convexity of metric balls.
- `PaperLib.Convex.PConvex.add_ball_zero`, `PaperLib.Convex.add_ball_zero_eq_thickening`,
  `PaperLib.Convex.add_ball_zero_eq_infDist_lt`, `PaperLib.Convex.PConvex.closure`,
  `PaperLib.Convex.PConvex.halfOpenPSegment_subset_interior`, `PaperLib.Convex.PConvex.interior`,
  `PaperLib.Convex.PConvex.closure_interior_eq_closure`,
  `PaperLib.Convex.PConvex.interior_eq_interior_closure`: tubular neighborhoods and topological
  regularity.

## References

- N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge Univ. Press, 1984,
  DOI `10.1017/cbo9780511662447`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge Univ. Press, 2014,
  DOI `10.1017/cbo9781139003858`.
- H. Jarchow, *Locally Convex Spaces*, B. G. Teubner, 1981, DOI `10.1007/978-3-322-90559-8`.
- F. F. Bonsall, *Linear Operators in Complete Positive Cones*, Proc. London Math. Soc. (3) **8**
  (1958), 53–75, DOI `10.1112/plms/s3-8.1.53`.
- W. Roth, *Hahn-Banach Type Theorems for Locally Convex Cones*, J. Aust. Math. Soc. **68**
  (2000), 104–125, DOI `10.1017/s1446788700001609`.
- Ky Fan, *Fixed-point and Minimax Theorems in Locally Convex Topological Linear Spaces*, Proc.
  Natl. Acad. Sci. **38** (1952), 121–126, DOI `10.1073/pnas.38.2.121`.
* Cristian Vera, *Some properties of sets, functions, and multi-objective optimization problems
  using p-convexity*, arXiv:2604.09882 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Pointwise Topology

namespace PaperLib.Convex

/-! ### 1. Fundamental Scalar Power Inequalities -/

section ScalarInequalities

private lemma rpow_one_div_cancel {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ p) ^ (1 / p) = x := by
  rw [one_div, Real.rpow_rpow_inv hx hp.ne']

private lemma one_div_rpow_cancel {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma rpow_anti_on_unit {x p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) : x ^ p ≤ x ^ q := by
  have hp : 0 < p := hq.trans_le hqp
  rcases eq_or_lt_of_le hx₀ with rfl | hx_pos
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx₁ hqp

private lemma continuous_one_sub_rpow_inv {p : ℝ} (hp : 0 < p) :
    Continuous fun t : ℝ ↦ (1 - t ^ p) ^ (1 / p) :=
  (continuous_const.sub (Real.continuous_rpow_const hp.le)).rpow_const fun _ ↦
    Or.inr (one_div_nonneg.mpr hp.le)

/-- If $p > 0$, $a, b \ge 0$, and $a^p + b^p = 1$, then $a \le 1$. -/
theorem le_one_of_rpow_add_rpow_eq_one_left {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ p + b ^ p = 1) : a ≤ 1 := by
  have hap : a ^ p ≤ 1 := by linarith [Real.rpow_nonneg hb p]
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hap (one_div_nonneg.mpr hp.le)
  rwa [rpow_one_div_cancel ha hp, Real.one_rpow] at h1

/-- If $p > 0$, $a, b \ge 0$, and $a^p + b^p = 1$, then $b \le 1$. -/
theorem le_one_of_rpow_add_rpow_eq_one_right {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ p + b ^ p = 1) : b ≤ 1 :=
  le_one_of_rpow_add_rpow_eq_one_left hp hb ha (by linarith)

/-- For $0 < p \le 1$ and $a, b \ge 0$ with $a^p + b^p = 1$, one has $a + b \le 1$. -/
theorem add_le_one_of_rpow_add_rpow_eq_one {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a ^ p + b ^ p = 1) : a + b ≤ 1 := by
  have ha1 := le_one_of_rpow_add_rpow_eq_one_left hp₀ ha hb hab
  have hb1 := le_one_of_rpow_add_rpow_eq_one_right hp₀ ha hb hab
  have hap : a ≤ a ^ p := by simpa using rpow_anti_on_unit hp₀ hp₁ ha ha1
  have hbp : b ≤ b ^ p := by simpa using rpow_anti_on_unit hp₀ hp₁ hb hb1
  linarith

/-- For $0 < p < 1$ and $a, b > 0$ with $a^p + b^p = 1$, one has $a + b < 1$. -/
theorem add_lt_one_of_rpow_add_rpow_eq_one {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ha : 0 < a)
    (hb : 0 < b) (hab : a ^ p + b ^ p = 1) : a + b < 1 := by
  have hap_lt : a ^ p < 1 := by linarith [Real.rpow_pos_of_pos hb p]
  have ha_lt_one : a < 1 := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg ha.le p) hap_lt (one_div_pos.mpr hp₀)
    rwa [rpow_one_div_cancel ha.le hp₀, Real.one_rpow] at h
  have ha_lt_ap : a < a ^ p := by simpa using Real.rpow_lt_rpow_of_exponent_gt ha ha_lt_one hp₁
  have hb1 := le_one_of_rpow_add_rpow_eq_one_right hp₀ ha.le hb.le hab
  have hb_le_bp : b ≤ b ^ p := by simpa using rpow_anti_on_unit hp₀ hp₁.le hb.le hb1
  linarith

/-- If $p > 0$, $a, b \ge 0$, and $a^p + b^p = 1$, then $0 < a + b$. -/
theorem add_pos_of_rpow_add_rpow_eq_one {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ p + b ^ p = 1) : 0 < a + b := by
  by_contra h
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
  simp [Real.zero_rpow hp.ne'] at hab

end ScalarInequalities

/-! ### 2. Open, Half-Open, and Closed $p$-Convex Segments -/

section PSegments

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The open $p$-convex segment $(x, y)_p$ joining $x$ and $y$ in a real module $E$. -/
@[expose] noncomputable def openPSegment (p : ℝ) (x y : E) : Set E :=
  (fun t : ℝ ↦ t • x + (1 - t ^ p) ^ (1 / p) • y) '' Set.Ioo 0 1

/-- Definitional unfolding of `PaperLib.Convex.openPSegment`. -/
theorem openPSegment_def (p : ℝ) (x y : E) :
    openPSegment p x y = (fun t : ℝ ↦ t • x + (1 - t ^ p) ^ (1 / p) • y) '' Set.Ioo 0 1 := rfl

@[grind =] theorem mem_openPSegment_iff {p : ℝ} {x y z : E} :
    z ∈ openPSegment p x y ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, t • x + (1 - t ^ p) ^ (1 / p) • y = z :=
  Iff.rfl

/-- The half-open $p$-convex segment $[x, y)_p$ joining $x$ and $y$ in a real module $E$. -/
@[expose] noncomputable def halfOpenPSegment (p : ℝ) (x y : E) : Set E :=
  (fun t : ℝ ↦ t • x + (1 - t ^ p) ^ (1 / p) • y) '' Set.Ioc 0 1

/-- Definitional unfolding of `PaperLib.Convex.halfOpenPSegment`. -/
theorem halfOpenPSegment_def (p : ℝ) (x y : E) :
    halfOpenPSegment p x y = (fun t : ℝ ↦ t • x + (1 - t ^ p) ^ (1 / p) • y) '' Set.Ioc 0 1 := rfl

@[grind =] theorem mem_halfOpenPSegment_iff {p : ℝ} {x y z : E} :
    z ∈ halfOpenPSegment p x y ↔ ∃ t ∈ Set.Ioc (0 : ℝ) 1, t • x + (1 - t ^ p) ^ (1 / p) • y = z :=
  Iff.rfl

/-- The closed $p$-convex segment $[x, y]_p$ joining $x$ and $y$ in a real module $E$. -/
@[expose] noncomputable def closedPSegment (p : ℝ) (x y : E) : Set E :=
  (fun t : ℝ ↦ t • x + (1 - t ^ p) ^ (1 / p) • y) '' Set.Icc 0 1

/-- Definitional unfolding of `PaperLib.Convex.closedPSegment`. -/
theorem closedPSegment_def (p : ℝ) (x y : E) :
    closedPSegment p x y = (fun t : ℝ ↦ t • x + (1 - t ^ p) ^ (1 / p) • y) '' Set.Icc 0 1 := rfl

@[grind =] theorem mem_closedPSegment_iff {p : ℝ} {x y z : E} :
    z ∈ closedPSegment p x y ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, t • x + (1 - t ^ p) ^ (1 / p) • y = z :=
  Iff.rfl

/-- Every open $p$-convex segment is contained in the corresponding half-open $p$-convex segment. -/
theorem openPSegment_subset_halfOpenPSegment (p : ℝ) (x y : E) :
    openPSegment p x y ⊆ halfOpenPSegment p x y := image_mono Ioo_subset_Ioc_self

/-- Every half-open $p$-convex segment is contained in the corresponding closed segment. -/
theorem halfOpenPSegment_subset_closedPSegment (p : ℝ) (x y : E) :
    halfOpenPSegment p x y ⊆ closedPSegment p x y := image_mono Ioc_subset_Icc_self

/-- Every open $p$-convex segment is contained in the corresponding closed $p$-convex segment. -/
theorem openPSegment_subset_closedPSegment (p : ℝ) (x y : E) :
    openPSegment p x y ⊆ closedPSegment p x y := image_mono Ioo_subset_Icc_self

/-- For $p > 0$, the left endpoint $x$ belongs to $[x, y)_p$. -/
theorem left_mem_halfOpenPSegment {p : ℝ} (hp : 0 < p) (x y : E) : x ∈ halfOpenPSegment p x y :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [Real.zero_rpow (inv_ne_zero hp.ne')]⟩

/-- For $p > 0$, the left endpoint $x$ belongs to $[x, y]_p$. -/
theorem left_mem_closedPSegment {p : ℝ} (hp : 0 < p) (x y : E) : x ∈ closedPSegment p x y :=
  halfOpenPSegment_subset_closedPSegment p x y (left_mem_halfOpenPSegment hp x y)

/-- For $p > 0$, the right endpoint $y$ belongs to $[x, y]_p$. -/
theorem right_mem_closedPSegment {p : ℝ} (hp : 0 < p) (x y : E) : y ∈ closedPSegment p x y :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [Real.zero_rpow hp.ne']⟩

private lemma symm_openPSegment_subset {p : ℝ} (hp : 0 < p) (x y : E) :
    openPSegment p x y ⊆ openPSegment p y x := by
  rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  have hsub_pos : 0 < 1 - t ^ p := sub_pos.mpr (Real.rpow_lt_one ht₀.le ht₁ hp)
  have hsub_lt : 1 - t ^ p < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos ht₀ p)
  refine ⟨(1 - t ^ p) ^ (1 / p), ⟨Real.rpow_pos_of_pos hsub_pos (1 / p),
    Real.rpow_lt_one hsub_pos.le hsub_lt (one_div_pos.mpr hp)⟩, ?_⟩
  dsimp only; rw [one_div_rpow_cancel hsub_pos.le hp, sub_sub_cancel,
    rpow_one_div_cancel ht₀.le hp, add_comm]

/-- Symmetry of open $p$-convex segments for $p > 0$: $(x, y)_p = (y, x)_p$. -/
theorem openPSegment_symm {p : ℝ} (hp : 0 < p) (x y : E) :
    openPSegment p x y = openPSegment p y x :=
  Subset.antisymm (symm_openPSegment_subset hp x y) (symm_openPSegment_subset hp y x)

private lemma symm_closedPSegment_subset {p : ℝ} (hp : 0 < p) (x y : E) :
    closedPSegment p x y ⊆ closedPSegment p y x := by
  rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  have hsub_nonneg : 0 ≤ 1 - t ^ p := sub_nonneg.mpr (Real.rpow_le_one ht₀ ht₁ hp.le)
  have hsub_le : 1 - t ^ p ≤ 1 := sub_le_self 1 (Real.rpow_nonneg ht₀ p)
  refine ⟨(1 - t ^ p) ^ (1 / p), ⟨Real.rpow_nonneg hsub_nonneg (1 / p),
    Real.rpow_le_one hsub_nonneg hsub_le (one_div_nonneg.mpr hp.le)⟩, ?_⟩
  dsimp only; rw [one_div_rpow_cancel hsub_nonneg hp, sub_sub_cancel,
    rpow_one_div_cancel ht₀ hp, add_comm]

/-- Symmetry of closed $p$-convex segments for $p > 0$: $[x, y]_p = [y, x]_p$. -/
theorem closedPSegment_symm {p : ℝ} (hp : 0 < p) (x y : E) :
    closedPSegment p x y = closedPSegment p y x :=
  Subset.antisymm (symm_closedPSegment_subset hp x y) (symm_closedPSegment_subset hp y x)

/-- At $p = 1$, the closed $p$-convex segment $[x, y]_1$ coincides with `segment ℝ x y`. -/
theorem closedPSegment_one_eq_segment (x y : E) : closedPSegment 1 x y = segment ℝ x y := by
  ext z; simp only [mem_closedPSegment_iff, segment, mem_ofPred_eq, Real.rpow_one, one_div_one]
  refine ⟨fun ⟨t, ⟨ht₀, ht₁⟩, h⟩ ↦ ⟨t, 1 - t, ht₀, sub_nonneg.mpr ht₁, add_sub_cancel _ _, h⟩, ?_⟩
  rintro ⟨a, b, ha, hb, hab, rfl⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  exact ⟨a, ⟨ha, by linarith⟩, rfl⟩

end PSegments

/-! ### 3. $p$-Convex Sets, Equivalent Characterizations, and Algebraic Operations -/

section PConvexModule

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A subset $s \subseteq E$ of a real module is *$p$-convex* if $a \bullet x + b \bullet y \in s$
for all $x, y \in s$ and all $a, b \ge 0$ satisfying $a^p + b^p = 1$. -/
@[expose] def PConvex (p : ℝ) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a ^ p + b ^ p = 1 →
    a • x + b • y ∈ s

/-- Definitional unfolding of `PaperLib.Convex.PConvex`. -/
theorem pConvex_def (p : ℝ) (s : Set E) :
    PConvex p s = (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      a ^ p + b ^ p = 1 → a • x + b • y ∈ s) := rfl

@[grind =] theorem pConvex_iff {p : ℝ} {s : Set E} :
    PConvex p s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      a ^ p + b ^ p = 1 → a • x + b • y ∈ s := Iff.rfl

/-- For $p > 0$, $s$ is $p$-convex iff $t \bullet x + (1 - t^p)^{1/p} \bullet y \in s$ for all
$x, y \in s$ and $t \in [0, 1]$. -/
theorem pConvex_iff_forall_Icc_one_sub_rpow {p : ℝ} (hp : 0 < p) {s : Set E} :
    PConvex p s ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x + (1 - t ^ p) ^ (1 / p) • y ∈ s := by
  constructor
  · intro hs x hx y hy t ⟨ht₀, ht₁⟩
    have hsub : 0 ≤ 1 - t ^ p := sub_nonneg.mpr (Real.rpow_le_one ht₀ ht₁ hp.le)
    refine hs hx hy ht₀ (Real.rpow_nonneg hsub (1 / p)) ?_
    rw [one_div_rpow_cancel hsub hp, add_sub_cancel]
  · intro h x hx y hy a b ha hb hab
    have ha1 := le_one_of_rpow_add_rpow_eq_one_left hp ha hb hab
    have hb_eq : b = (1 - a ^ p) ^ (1 / p) := by
      rw [show 1 - a ^ p = b ^ p by linarith, rpow_one_div_cancel hb hp]
    exact hb_eq ▸ h x hx y hy a ⟨ha, ha1⟩

/-- For $p > 0$, $s$ is $p$-convex if and only if $[x, y]_p \subseteq s$ for all $x, y \in s$. -/
theorem pConvex_iff_closedPSegment_subset {p : ℝ} (hp : 0 < p) {s : Set E} :
    PConvex p s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → closedPSegment p x y ⊆ s := by
  rw [pConvex_iff_forall_Icc_one_sub_rpow hp]
  refine ⟨fun h _ hx _ hy _ ⟨t, ht, htz⟩ ↦ htz ▸ h _ hx _ hy t ht,
    fun h _ hx _ hy t ht ↦ h hx hy ⟨t, ht, rfl⟩⟩

/-- Closed $p$-convex segments between points of a $p$-convex set ($p > 0$) remain in the set. -/
theorem PConvex.closedPSegment_subset {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : closedPSegment p x y ⊆ s :=
  (pConvex_iff_closedPSegment_subset hp).mp hs hx hy

/-- Half-open $p$-convex segments between points of a $p$-convex set ($p > 0$) remain in the set. -/
theorem PConvex.halfOpenPSegment_subset {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : halfOpenPSegment p x y ⊆ s :=
  (halfOpenPSegment_subset_closedPSegment p x y).trans (hs.closedPSegment_subset hp hx hy)

/-- Open $p$-convex segments between points of a $p$-convex set ($p > 0$) remain in the set. -/
theorem PConvex.openPSegment_subset {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : openPSegment p x y ⊆ s :=
  (openPSegment_subset_closedPSegment p x y).trans (hs.closedPSegment_subset hp hx hy)

/-- For $p > 0$, $s$ is $p$-convex iff $(1 - t)^{1/p} \bullet x + t^{1/p} \bullet y \in s$ for all
$x, y \in s$ and $t \in [0, 1]$. -/
theorem pConvex_iff_forall_Icc_rpow {p : ℝ} (hp : 0 < p) {s : Set E} :
    PConvex p s ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) ^ (1 / p) • x + t ^ (1 / p) • y ∈ s := by
  rw [pConvex_iff_forall_Icc_one_sub_rpow hp]
  constructor
  · intro h x hx y hy t ⟨ht₀, ht₁⟩
    have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    set u : ℝ := (1 - t) ^ (1 / p)
    have hmem := h x hx y hy u ⟨Real.rpow_nonneg hsub (1 / p),
      Real.rpow_le_one hsub (by linarith) (one_div_nonneg.mpr hp.le)⟩
    rwa [show 1 - u ^ p = t by rw [one_div_rpow_cancel hsub hp, sub_sub_cancel]] at hmem
  · intro h x hx y hy u ⟨hu₀, hu₁⟩
    set t : ℝ := 1 - u ^ p
    have hmem := h x hx y hy t ⟨sub_nonneg.mpr (Real.rpow_le_one hu₀ hu₁ hp.le),
      sub_le_self 1 (Real.rpow_nonneg hu₀ p)⟩
    have h1t : (1 - t) ^ (1 / p) = u := by
      change (1 - (1 - u ^ p)) ^ (1 / p) = u
      rw [sub_sub_cancel, rpow_one_div_cancel hu₀ hp]
    rwa [h1t] at hmem

/-- At $p = 1$, $p$-convexity coincides with classical convexity `Convex ℝ s`. -/
theorem pConvex_one_iff_convex {s : Set E} : PConvex 1 s ↔ Convex ℝ s := by
  simp only [convex_iff_add_mem, pConvex_iff, Real.rpow_one]

/-- The empty set is $p$-convex. -/
theorem pConvex_empty {p : ℝ} : PConvex p (∅ : Set E) := fun _ hx ↦ False.elim hx

/-- The whole module `Set.univ` is $p$-convex. -/
theorem pConvex_univ {p : ℝ} : PConvex p (Set.univ : Set E) := fun _ _ _ _ _ _ _ _ _ ↦ mem_univ _

/-- The origin singleton `{0}` is $p$-convex. -/
theorem pConvex_zero {p : ℝ} : PConvex p ({(0 : E)} : Set E) := fun _ hx _ hy _ _ _ _ _ ↦ by
  rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, smul_zero, smul_zero, add_zero]
  exact mem_singleton 0

/-- For $0 < p < 1$, a singleton `{x}` is $p$-convex if and only if $x = 0$. -/
theorem pConvex_singleton_iff {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {x : E} :
    PConvex p ({x} : Set E) ↔ x = 0 := by
  refine ⟨fun hs ↦ ?_, fun hx ↦ hx ▸ pConvex_zero⟩
  set a : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) (1 / p)
  have hap : a ^ p = 1 / 2 := one_div_rpow_cancel (by norm_num) hp₀
  have hab : a ^ p + a ^ p = 1 := by linarith
  have hlt : a + a < 1 := add_lt_one_of_rpow_add_rpow_eq_one hp₀ hp₁ ha_pos ha_pos hab
  have hmem : (a + a) • x = x := by
    simpa [add_smul] using hs (mem_singleton x) (mem_singleton x) ha_pos.le ha_pos.le hab
  have hsub : (1 - (a + a)) • x = 0 := by
    have h1 : (a + a) • x + (-(a + a) : ℝ) • x = x + (-(a + a) : ℝ) • x :=
      congrArg (· + (-(a + a) : ℝ) • x) hmem
    rw [← add_smul, add_neg_cancel, zero_smul] at h1; nth_rw 1 [← one_smul ℝ x] at h1
    rwa [← add_smul, ← sub_eq_add_neg, eq_comm] at h1
  rw [← one_smul ℝ x, ← inv_mul_cancel₀ (sub_ne_zero.mpr hlt.ne'), mul_smul, hsub, smul_zero]

/-- If $p > 0$, $s$ is $p$-convex, and $0 \in s$, then $t \bullet x \in s$ for $x \in s$ and
$t \in [0, 1]$. -/
theorem PConvex.smul_mem_of_zero_mem {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (h0 : (0 : E) ∈ s) {x : E} (hx : x ∈ s) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : t • x ∈ s := by
  simpa using (pConvex_iff_forall_Icc_one_sub_rpow hp).mp hs x hx 0 h0 t ⟨ht₀, ht₁⟩

/-- If $p > 0$, $s$ is $p$-convex, and $0 \in s$, then $s$ is star-convex at $0$. -/
theorem PConvex.starConvex_zero {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (h0 : (0 : E) ∈ s) : StarConvex ℝ 0 s := fun _ hy _ _ _ hb hab ↦ by
  rw [smul_zero, zero_add]; exact hs.smul_mem_of_zero_mem hp h0 hy hb (by linarith)

/-- Monotonicity in the exponent when $0 \in s$: if $0 < p_1 \le p$, $s$ is $p$-convex, and
$0 \in s$, then $s$ is $p_1$-convex. -/
theorem PConvex.mono_of_zero_mem {p₁ p : ℝ} {s : Set E} (hp₁ : 0 < p₁) (hpp : p₁ ≤ p)
    (hs : PConvex p s) (h0 : (0 : E) ∈ s) : PConvex p₁ s := by
  have hp : 0 < p := hp₁.trans_le hpp
  intro x hx y hy a b ha hb hab
  have hap := rpow_anti_on_unit hp₁ hpp ha (le_one_of_rpow_add_rpow_eq_one_left hp₁ ha hb hab)
  have hbp := rpow_anti_on_unit hp₁ hpp hb (le_one_of_rpow_add_rpow_eq_one_right hp₁ ha hb hab)
  have hsum_pos := add_pos_of_rpow_add_rpow_eq_one hp₁ ha hb hab
  have hpow_pos : 0 < a ^ p + b ^ p := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · linarith [Real.rpow_pos_of_pos (by linarith : 0 < b) p, Real.rpow_nonneg le_rfl p]
    · linarith [Real.rpow_pos_of_pos ha_pos p, Real.rpow_nonneg hb p]
  set c : ℝ := (a ^ p + b ^ p) ^ (1 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hpow_pos (1 / p)
  have hc_le : c ≤ 1 := Real.rpow_le_one hpow_pos.le (by linarith) (one_div_nonneg.mpr hp.le)
  have hz_mem : (a / c) • x + (b / c) • y ∈ s := by
    refine hs hx hy (div_nonneg ha hc_pos.le) (div_nonneg hb hc_pos.le) ?_
    rw [Real.div_rpow ha hc_pos.le, Real.div_rpow hb hc_pos.le, ← add_div,
      one_div_rpow_cancel hpow_pos.le hp, div_self hpow_pos.ne']
  have hcz := hs.smul_mem_of_zero_mem hp h0 hz_mem hc_pos.le hc_le
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc_pos.ne',
    mul_div_cancel₀ _ hc_pos.ne'] at hcz

/-- The intersection of two $p$-convex sets is $p$-convex. -/
protected theorem PConvex.inter {p : ℝ} {s t : Set E} (hs : PConvex p s) (ht : PConvex p t) :
    PConvex p (s ∩ t) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨hs hx.1 hy.1 ha hb hab, ht hx.2 hy.2 ha hb hab⟩

/-- An arbitrary intersection `⋂₀ S` of $p$-convex sets is $p$-convex. -/
theorem pConvex_sInter {p : ℝ} {S : Set (Set E)} (h : ∀ s ∈ S, PConvex p s) : PConvex p (⋂₀ S) :=
  fun _ hx _ hy _ _ ha hb hab s hs ↦ h s hs (hx s hs) (hy s hs) ha hb hab

/-- An indexed intersection `⋂ i, s i` of $p$-convex sets is $p$-convex. -/
theorem pConvex_iInter {ι : Sort*} {p : ℝ} {s : ι → Set E} (h : ∀ i, PConvex p (s i)) :
    PConvex p (⋂ i, s i) :=
  sInter_range s ▸ pConvex_sInter (forall_mem_range.mpr h)

/-- A bounded indexed intersection `⋂ i ∈ t, s i` of $p$-convex sets is $p$-convex. -/
theorem pConvex_biInter {ι : Type*} {p : ℝ} {t : Set ι} {s : ι → Set E}
    (h : ∀ i ∈ t, PConvex p (s i)) : PConvex p (⋂ i ∈ t, s i) :=
  pConvex_iInter fun i ↦ pConvex_iInter fun hi ↦ h i hi

/-- The Minkowski sum $s + t$ of two $p$-convex sets is $p$-convex. -/
protected theorem PConvex.add {p : ℝ} {s t : Set E} (hs : PConvex p s) (ht : PConvex p t) :
    PConvex p (s + t) := by
  rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩ _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩ a b ha hb hab
  refine ⟨a • x₁ + b • y₁, hs hx₁ hy₁ ha hb hab, a • x₂ + b • y₂, ht hx₂ hy₂ ha hb hab, ?_⟩
  rw [smul_add, smul_add, add_add_add_comm]

/-- Any real scalar multiple $c \bullet s$ of a $p$-convex set is $p$-convex. -/
protected theorem PConvex.smul {p : ℝ} {s : Set E} (hs : PConvex p s) (c : ℝ) :
    PConvex p (c • s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hs hx hy ha hb hab, ?_⟩
  change c • (a • x + b • y) = a • (c • x) + b • (c • y)
  rw [smul_add, smul_comm c a x, smul_comm c b y]

end PConvexModule

section PConvexLinear

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The image of a $p$-convex set under a real linear map is $p$-convex. -/
theorem PConvex.linear_image {p : ℝ} {s : Set E} (hs : PConvex p s) (f : E →ₗ[ℝ] F) :
    PConvex p (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hs hx hy ha hb hab, by simp⟩

/-- The preimage of a $p$-convex set under a real linear map is $p$-convex. -/
theorem PConvex.linear_preimage {p : ℝ} {s : Set F} (hs : PConvex p s) (f : E →ₗ[ℝ] F) :
    PConvex p (f ⁻¹' s) := fun x hx y hy a b ha hb hab ↦ by
  change f (a • x + b • y) ∈ s; rw [map_add, map_smul, map_smul]; exact hs hx hy ha hb hab

/-- The Cartesian product $s \times_S t$ of two $p$-convex sets is $p$-convex. -/
protected theorem PConvex.prod {p : ℝ} {s : Set E} {t : Set F} (hs : PConvex p s)
    (ht : PConvex p t) : PConvex p (s ×ˢ t) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨hs hx.1 hy.1 ha hb hab, ht hx.2 hy.2 ha hb hab⟩

end PConvexLinear

section PConvexGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The negation $-s$ of a $p$-convex set in a real vector space is $p$-convex. -/
protected theorem PConvex.neg {p : ℝ} {s : Set E} (hs : PConvex p s) : PConvex p (-s) :=
  fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [Set.mem_neg] at hx hy ⊢; simpa [smul_neg, neg_add_rev, add_comm] using hs hx hy ha hb hab

end PConvexGroup

/-! ### 4. Positive Cones and Additive Closure -/

section PosCones

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A subset $s \subseteq E$ is a *positive cone* if $c \bullet x \in s$ for all $c > 0$ and
$x \in s$. -/
@[expose] def IsPosCone (s : Set E) : Prop := ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : E⦄, x ∈ s → c • x ∈ s

/-- Definitional unfolding of `PaperLib.Convex.IsPosCone`. -/
theorem isPosCone_def (s : Set E) :
    IsPosCone s = (∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : E⦄, x ∈ s → c • x ∈ s) := rfl

@[grind =] theorem isPosCone_iff {s : Set E} :
    IsPosCone s ↔ ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : E⦄, x ∈ s → c • x ∈ s := Iff.rfl

/-- Every $p$-convex positive cone ($p > 0$) is closed under addition: $s + s \subseteq s$. -/
theorem PConvex.add_subset_of_isPosCone {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (hc : IsPosCone s) : s + s ⊆ s := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  set a : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) (1 / p)
  have hap : a ^ p = 1 / 2 := one_div_rpow_cancel (by norm_num) hp
  have hmem : a • (x + y) ∈ s := by
    simpa [smul_add] using hs hx hy ha_pos.le ha_pos.le (by linarith)
  have hinv := hc (inv_pos.mpr ha_pos) hmem
  rwa [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul] at hinv

/-- Bundled `ConvexCone ℝ E` constructed from a $p$-convex positive cone ($p > 0$). -/
@[expose] def PConvex.toConvexCone {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (hc : IsPosCone s) : ConvexCone ℝ E where
  carrier := s
  smul_mem' := hc
  add_mem' _ hx _ hy := hs.add_subset_of_isPosCone hp hc (add_mem_add hx hy)

/-- Definitional unfolding of `PaperLib.Convex.PConvex.toConvexCone`. -/
theorem PConvex.toConvexCone_def {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (hc : IsPosCone s) :
    hs.toConvexCone hp hc =
      ⟨s, hc, fun _ hx _ hy ↦ hs.add_subset_of_isPosCone hp hc (add_mem_add hx hy)⟩ := rfl

@[simp, norm_cast] theorem PConvex.coe_toConvexCone {p : ℝ} {s : Set E} (hp : 0 < p)
    (hs : PConvex p s) (hc : IsPosCone s) :
    ((hs.toConvexCone hp hc : ConvexCone ℝ E) : Set E) = s := rfl

@[simp, grind =] theorem PConvex.mem_toConvexCone {p : ℝ} {s : Set E} (hp : 0 < p)
    (hs : PConvex p s) (hc : IsPosCone s) {x : E} : x ∈ hs.toConvexCone hp hc ↔ x ∈ s := Iff.rfl

private lemma nat_smul_mem_of_add_subset {s : Set E} (hadd : s + s ⊆ s) {x : E} (hx : x ∈ s) :
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) • x ∈ s := fun n hn ↦ by
  induction n, hn using Nat.le_induction with
  | base => simpa using hx
  | succ k _ ih => push_cast; rw [add_smul, one_smul]; exact hadd (add_mem_add ih hx)

/-- Under $\alpha \bullet s \subseteq s$ for all $\alpha \in (0, 1]$, $s + s \subseteq s$ holds iff
$s$ is a positive cone and $p$-convex for some $p \in (0, 1]$. -/
theorem add_subset_iff_isPosCone_and_exists_pConvex {s : Set E}
    (hα : ∀ α ∈ Set.Ioc (0 : ℝ) 1, α • s ⊆ s) :
    s + s ⊆ s ↔ IsPosCone s ∧ ∃ p ∈ Set.Ioc (0 : ℝ) 1, PConvex p s := by
  refine ⟨fun hadd ↦ ?_, fun ⟨hc, p, hp, hs⟩ ↦ hs.add_subset_of_isPosCone hp.1 hc⟩
  have hc : IsPosCone s := fun c hc_pos x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max c 1)
    have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_right c 1).trans_lt hn).le
    have hcn : c < n := (le_max_left c 1).trans_lt hn
    have hn_pos : (0 : ℝ) < n := hc_pos.trans hcn
    have hmem := hα (c / n) ⟨div_pos hc_pos hn_pos, (div_le_one hn_pos).mpr hcn.le⟩
      (smul_mem_smul_set (nat_smul_mem_of_add_subset hadd hx n hn1))
    rwa [smul_smul, div_mul_cancel₀ _ hn_pos.ne'] at hmem
  refine ⟨hc, 1, ⟨zero_lt_one, le_rfl⟩, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Real.rpow_one, Real.rpow_one] at hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    · exact hadd (add_mem_add (hc ha_pos hx) (hc hb_pos hy))

end PosCones

/-! ### 5. $p$-Convex Real Intervals and Intermediate-Value Zero Containment -/

section RealIntervals

/-- For $0 < p \le 1$ and $a \le 0$, the open ray $(a, \infty)$ is $p$-convex. -/
theorem pConvex_Ioi {p a : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : a ≤ 0) : PConvex p (Set.Ioi a) := by
  intro x hx y hy u v hu hv huv; rw [mem_Ioi] at hx hy ⊢
  have hpos := add_pos_of_rpow_add_rpow_eq_one hp₀ hu hv huv
  have hle := add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ hu hv huv
  simp only [smul_eq_mul]; rcases eq_or_lt_of_le hu with rfl | hu_pos <;> nlinarith

/-- For $0 < p \le 1$ and $a \le 0$, the closed ray $[a, \infty)$ is $p$-convex. -/
theorem pConvex_Ici {p a : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : a ≤ 0) : PConvex p (Set.Ici a) := by
  intro x hx y hy u v hu hv huv; rw [mem_Ici] at hx hy ⊢
  have hle := add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ hu hv huv
  simp only [smul_eq_mul]; nlinarith

/-- For $0 < p \le 1$ and $0 < b$, the open ray $(-\infty, b)$ is $p$-convex. -/
theorem pConvex_Iio {p b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hb : 0 < b) : PConvex p (Set.Iio b) := by
  intro x hx y hy u v hu hv huv; rw [mem_Iio] at hx hy ⊢
  have hpos := add_pos_of_rpow_add_rpow_eq_one hp₀ hu hv huv
  have hub := mul_le_of_le_one_left hb.le (add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ hu hv huv)
  simp only [smul_eq_mul]; rcases eq_or_lt_of_le hu with rfl | hu_pos <;> nlinarith

/-- For $0 < p \le 1$ and $0 \le b$, the closed ray $(-\infty, b]$ is $p$-convex. -/
theorem pConvex_Iic {p b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hb : 0 ≤ b) : PConvex p (Set.Iic b) := by
  intro x hx y hy u v hu hv huv; rw [mem_Iic] at hx hy ⊢
  have hle := add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ hu hv huv
  simp only [smul_eq_mul]; nlinarith

/-- For $0 < p \le 1$, $a \le 0$, and $0 < b$, the open interval $(a, b)$ is $p$-convex. -/
theorem pConvex_Ioo {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : a ≤ 0) (hb : 0 < b) :
    PConvex p (Set.Ioo a b) :=
  Ioi_inter_Iio (a := a) (b := b) ▸ (pConvex_Ioi hp₀ hp₁ ha).inter (pConvex_Iio hp₀ hp₁ hb)

/-- For $0 < p \le 1$, $a \le 0$, and $0 < b$, the half-open interval $(a, b]$ is $p$-convex. -/
theorem pConvex_Ioc {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : a ≤ 0) (hb : 0 < b) :
    PConvex p (Set.Ioc a b) :=
  Ioi_inter_Iic (a := a) (b := b) ▸ (pConvex_Ioi hp₀ hp₁ ha).inter (pConvex_Iic hp₀ hp₁ hb.le)

/-- For $0 < p \le 1$, $a \le 0$, and $0 < b$, the half-open interval $[a, b)$ is $p$-convex. -/
theorem pConvex_Ico {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : a ≤ 0) (hb : 0 < b) :
    PConvex p (Set.Ico a b) :=
  Ici_inter_Iio (a := a) (b := b) ▸ (pConvex_Ici hp₀ hp₁ ha).inter (pConvex_Iio hp₀ hp₁ hb)

/-- For $0 < p \le 1$, $a \le 0$, and $0 \le b$, the closed interval $[a, b]$ is $p$-convex. -/
theorem pConvex_Icc {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : a ≤ 0) (hb : 0 ≤ b) :
    PConvex p (Set.Icc a b) :=
  Ici_inter_Iic (a := a) (b := b) ▸ (pConvex_Ici hp₀ hp₁ ha).inter (pConvex_Iic hp₀ hp₁ hb)

/-- If $p > 0$ and a $p$-convex set $s \subseteq \mathbb{R}$ contains $x < 0$ and $y > 0$, then
$0 \in s$. -/
theorem zero_mem_of_pConvex_of_neg_of_pos {p : ℝ} {s : Set ℝ} (hp : 0 < p) (hs : PConvex p s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hx₀ : x < 0) (hy₀ : 0 < y) : (0 : ℝ) ∈ s := by
  let g : ℝ → ℝ := fun t ↦ t * x + (1 - t ^ p) ^ (1 / p) * y
  have hcont : Continuous g :=
    (continuous_id.mul continuous_const).add ((continuous_one_sub_rpow_inv hp).mul continuous_const)
  have hg0 : g 0 = y := by simp [g, Real.zero_rpow hp.ne']
  have hg1 : g 1 = x := by simp [g, Real.zero_rpow (inv_ne_zero hp.ne')]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    ⟨hg1 ▸ hx₀.le, hg0 ▸ hy₀.le⟩
  exact hgt ▸ by
    simpa [g, smul_eq_mul] using (pConvex_iff_forall_Icc_one_sub_rpow hp).mp hs x hx y hy t ht

end RealIntervals

/-! ### 6. Normed Balls, Tubular Neighborhoods, and Topological Regularity -/

section SeminormedBalls

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_combo_sub_center_le {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a ^ p + b ^ p = 1) (x y x₀ : E) :
    ‖a • x + b • y - x₀‖ ≤ a * ‖x - x₀‖ + b * ‖y - x₀‖ + (1 - a - b) * ‖x₀‖ := by
  have hle := add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ ha hb hab
  have h1 : 0 ≤ 1 - a - b := by linarith
  have heq : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) - (1 - a - b) • x₀ := by
    rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel
  rw [heq]
  calc
    ‖a • (x - x₀) + b • (y - x₀) - (1 - a - b) • x₀‖
        ≤ ‖a • (x - x₀) + b • (y - x₀)‖ + ‖(1 - a - b) • x₀‖ := norm_sub_le _ _
    _ ≤ ‖a • (x - x₀)‖ + ‖b • (y - x₀)‖ + ‖(1 - a - b) • x₀‖ := by gcongr; exact norm_add_le _ _
    _ = a * ‖x - x₀‖ + b * ‖y - x₀‖ + (1 - a - b) * ‖x₀‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb, norm_smul_of_nonneg h1]

/-- For $0 < p \le 1$, any open ball $B(x_0, \delta)$ containing the origin $0$ is $p$-convex. -/
theorem pConvex_ball_of_zero_mem {p δ : ℝ} {x₀ : E} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (h0 : (0 : E) ∈ Metric.ball x₀ δ) : PConvex p (Metric.ball x₀ δ) := by
  rw [Metric.mem_ball, dist_zero_left] at h0; intro x hx y hy a b ha hb hab
  rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
  have hpos := add_pos_of_rpow_add_rpow_eq_one hp₀ ha hb hab
  have hle := add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ ha hb hab
  have hest := norm_combo_sub_center_le hp₀ hp₁ ha hb hab x y x₀
  rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith

/-- For $0 < p \le 1$, any closed ball $\overline{B}(x_0, \delta)$ containing $0$ is $p$-convex. -/
theorem pConvex_closedBall_of_zero_mem {p δ : ℝ} {x₀ : E} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (h0 : (0 : E) ∈ Metric.closedBall x₀ δ) : PConvex p (Metric.closedBall x₀ δ) := by
  rw [Metric.mem_closedBall, dist_zero_left] at h0; intro x hx y hy a b ha hb hab
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hle := add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ ha hb hab
  have hest := norm_combo_sub_center_le hp₀ hp₁ ha hb hab x y x₀; nlinarith

/-- For $0 < p \le 1$ and $x_0 \in E$, the open boundary ball $B(x_0, \|x_0\|)$ is $p$-convex. -/
theorem pConvex_ball_norm {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (x₀ : E) :
    PConvex p (Metric.ball x₀ ‖x₀‖) := by
  intro x hx y hy a b ha hb hab; rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
  have hpos := add_pos_of_rpow_add_rpow_eq_one hp₀ ha hb hab
  have hest := norm_combo_sub_center_le hp₀ hp₁ ha hb hab x y x₀
  rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith

/-- For $0 < p \le 1$, adding any open ball $B(0, \delta)$ preserves $p$-convexity. -/
theorem PConvex.add_ball_zero {p : ℝ} {s : Set E} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hs : PConvex p s)
    (δ : ℝ) : PConvex p (s + Metric.ball (0 : E) δ) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [Metric.ball_eq_empty.mpr hδ, add_empty]; exact pConvex_empty
  · exact hs.add (pConvex_ball_of_zero_mem hp₀ hp₁ (Metric.mem_ball_self hδ))

end SeminormedBalls

section SeminormedThickening

variable {E : Type*} [SeminormedAddCommGroup E]

/-- For $\delta > 0$, $s + B(0, \delta)$ coincides with `Metric.thickening δ s`. -/
theorem add_ball_zero_eq_thickening {s : Set E} {δ : ℝ} (hδ : 0 < δ) :
    s + Metric.ball (0 : E) δ = Metric.thickening δ s := by
  ext x
  rw [Metric.mem_thickening_iff_exists_edist_lt]
  constructor
  · rintro ⟨z, hz, v, hv, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    refine ⟨z, hz, ?_⟩
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ]
    simpa [dist_eq_norm] using hv
  · rintro ⟨z, hz, hxz⟩
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hxz
    exact ⟨z, hz, x - z, by simpa [Metric.mem_ball, dist_eq_norm] using hxz, add_sub_cancel z x⟩

/-- For $\delta > 0$ and nonempty $s$, $s + B(0, \delta) = \{x \in E : \mathrm{infDist}(x, s) <
\delta\}$. -/
theorem add_ball_zero_eq_infDist_lt {s : Set E} {δ : ℝ} (hδ : 0 < δ) (hs : s.Nonempty) :
    s + Metric.ball (0 : E) δ = {x | Metric.infDist x s < δ} := by
  rw [add_ball_zero_eq_thickening hδ]; ext x; exact Metric.mem_thickening_iff_infDist_lt hs

end SeminormedThickening

section NormedCounterexample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, if $x_0 \ne 0$, $\delta > 0$, $\beta \ge 1$,
$\beta \delta / \|x_0\| \le 1 / 2$, and $0 < p < 1 / 2$, then the open ball $B(x_0, \delta)$ is
not $p$-convex. -/
theorem not_pConvex_ball_of_le_half {x₀ : E} {δ β p : ℝ} (hx₀ : x₀ ≠ 0) (hδ : 0 < δ) (hβ : 1 ≤ β)
    (hβδ : β * δ / ‖x₀‖ ≤ 1 / 2) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    ¬ PConvex p (Metric.ball x₀ δ) := by
  intro hs
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have h2lt : 2 < 1 / p := by rw [lt_div_iff₀ hp₀]; linarith
  set a : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg (by norm_num) (1 / p)
  have ha_lt : a < 1 / 4 := (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
    h2lt).trans_eq (by norm_num : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4)
  have hap : a ^ p = 1 / 2 := one_div_rpow_cancel (by norm_num) hp₀
  have hmem := hs (Metric.mem_ball_self hδ) (Metric.mem_ball_self hδ) ha_nonneg ha_nonneg
    (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hmem
  have hvec : a • x₀ + a • x₀ - x₀ = -((1 - (a + a)) • x₀) := by
    rw [← add_smul, sub_smul, one_smul]; abel
  have hnorm_eq : ‖a • x₀ + a • x₀ - x₀‖ = (1 - (a + a)) * ‖x₀‖ := by
    rw [hvec, norm_neg, norm_smul_of_nonneg (by linarith)]
  have hβδ' : β * δ ≤ 1 / 2 * ‖x₀‖ := (div_le_iff₀ hnorm_pos).mp hβδ
  have hδ_le : δ ≤ β * δ := le_mul_of_one_le_left hδ.le hβ
  have hgt := mul_lt_mul_of_pos_right (by linarith : (1 / 2 : ℝ) < 1 - (a + a)) hnorm_pos
  linarith

end NormedCounterexample

section TopologicalClosure

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- In a topological module with continuous addition and scalar multiplication, the closure of any
$p$-convex set is $p$-convex. -/
protected theorem PConvex.closure {p : ℝ} {s : Set E} (hs : PConvex p s) : PConvex p (closure s) :=
  fun _ hx _ hy a b ha hb hab ↦
    map_mem_closure₂ (f := fun u v ↦ a • u + b • v)
      ((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd))
      hx hy fun _ hu _ hv ↦ hs hu hv ha hb hab

end TopologicalClosure

section TopologicalInterior

open Filter

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- **Interior Segment Lemma**: if $p > 0$, $s$ is $p$-convex, $x \in \mathrm{interior}\,s$, and
$y \in \mathrm{closure}\,s$, then $[x, y)_p \subseteq \mathrm{interior}\,s$. -/
theorem PConvex.halfOpenPSegment_subset_interior {p : ℝ} {s : Set E} (hp : 0 < p)
    (hs : PConvex p s) {x y : E} (hx : x ∈ interior s) (hy : y ∈ closure s) :
    halfOpenPSegment p x y ⊆ interior s := by
  rintro _ ⟨a, ⟨ha₀, ha₁⟩, rfl⟩
  set b : ℝ := (1 - a ^ p) ^ (1 / p)
  have hsub : 0 ≤ 1 - a ^ p := sub_nonneg.mpr (Real.rpow_le_one ha₀.le ha₁ hp.le)
  have hab : a ^ p + b ^ p = 1 := by rw [one_div_rpow_cancel hsub hp, add_sub_cancel]
  have hcombo_sub : a • s + b • s ⊆ s := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact hs hu hv ha₀.le (Real.rpow_nonneg hsub (1 / p)) hab
  have hset : a • interior s + b • closure s ⊆ interior s := by
    rw [← interior_smul₀ ha₀.ne' s]
    calc
      interior (a • s) + b • closure s ⊆ interior (a • s) + closure (b • s) :=
        add_subset_add Subset.rfl (smul_closure_subset b s)
      _ = interior (a • s) + b • s := isOpen_interior.add_closure (b • s)
      _ ⊆ interior (a • s + b • s) := subset_interior_add_left
      _ ⊆ interior s := interior_mono hcombo_sub
  exact hset (add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))

/-- If $p > 0$ and $s$ is $p$-convex, then $\mathrm{interior}\,s$ is $p$-convex. -/
protected theorem PConvex.interior {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s) :
    PConvex p (interior s) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow hp.ne', zero_add] at hab
    have hb1 : b = 1 := by
      have h := congrArg (fun u : ℝ ↦ u ^ (1 / p)) hab
      rwa [rpow_one_div_cancel hb hp, Real.one_rpow] at h
    subst hb1; simpa using hy
  · have ha1 := le_one_of_rpow_add_rpow_eq_one_left hp ha hb hab
    have hb_eq : b = (1 - a ^ p) ^ (1 / p) := by
      rw [show 1 - a ^ p = b ^ p by linarith, rpow_one_div_cancel hb hp]
    exact hb_eq ▸ hs.halfOpenPSegment_subset_interior hp hx (interior_subset_closure hy)
      ⟨a, ⟨ha_pos, ha1⟩, rfl⟩

/-- If $p > 0$, $s$ is $p$-convex, and $\mathrm{interior}\,s \ne \emptyset$, then
$\mathrm{closure}(\mathrm{interior}\,s) = \mathrm{closure}\,s$. -/
theorem PConvex.closure_interior_eq_closure {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (hne : (interior s).Nonempty) : closure (interior s) = closure s := by
  refine Subset.antisymm (closure_mono interior_subset) fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := hne
  let g : ℝ → E := fun t ↦ t • x + (1 - t ^ p) ^ (1 / p) • y
  have hcont : Continuous g := (continuous_id.smul continuous_const).add
    ((continuous_one_sub_rpow_inv hp).smul continuous_const)
  have hg0 : g 0 = y := by simp [g, Real.zero_rpow hp.ne']
  have htend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 y) :=
    hg0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  exact hs.halfOpenPSegment_subset_interior hp hx hy ⟨t, ht, rfl⟩

/-- If $p > 0$, $s$ is $p$-convex, and $\mathrm{interior}\,s \ne \emptyset$, then
$\mathrm{interior}\,s = \mathrm{interior}(\mathrm{closure}\,s)$. -/
theorem PConvex.interior_eq_interior_closure {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (hne : (interior s).Nonempty) : interior s = interior (closure s) := by
  refine Subset.antisymm (interior_mono subset_closure) fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := hne
  let μ : ℝ → ℝ := fun t ↦ (1 - t ^ p) ^ (1 / p)
  have hμ_cont : Continuous μ := continuous_one_sub_rpow_inv hp
  have hμ0 : μ 0 = 1 := by simp [μ, Real.zero_rpow hp.ne']
  let y : ℝ → E := fun t ↦ (μ t)⁻¹ • (z - t • x)
  have hy_cont_at : ContinuousAt y 0 :=
    (hμ_cont.continuousAt.inv₀ (by rw [hμ0]; exact one_ne_zero)).smul
      (continuousAt_const.sub (continuousAt_id.smul continuousAt_const))
  have hy0 : y 0 = z := by simp [y, hμ0]
  have hev_cl := hy_cont_at.tendsto.eventually_mem (hy0.symm ▸ mem_interior_iff_mem_nhds.mp hz)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ y t ∈ closure s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_cl.filter_mono nhdsWithin_le_nhds] with t h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨t, ⟨ht₀, ht₁⟩, hyt⟩ := hev.exists
  have hμ_pos : 0 < μ t :=
    Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one ht₀.le ht₁ hp)) (1 / p)
  refine hs.halfOpenPSegment_subset_interior hp hx hyt ⟨t, ⟨ht₀, ht₁.le⟩, ?_⟩
  change t • x + μ t • ((μ t)⁻¹ • (z - t • x)) = z
  rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul, add_sub_cancel]

end TopologicalInterior

/-! ### 7. Concrete Euclidean Benchmarks in Dimension $2$ -/

section ConcreteBenchmarks

/-- Positive benchmark on $\mathbb{R}^2$: the open unit ball at $0$ is $(1 / 2)$-convex. -/
theorem pConvex_half_unitBall_euclidean_fin_two :
    PConvex (1 / 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  pConvex_ball_of_zero_mem (by norm_num) (by norm_num) (Metric.mem_ball_self zero_lt_one)

/-- Negative benchmark on $\mathbb{R}^2$: the open unit ball at $(4, 0)$ is not $(1 / 4)$-convex. -/
theorem not_pConvex_quarter_ball_single_four_euclidean_fin_two :
    ¬ PConvex (1 / 4) (Metric.ball (EuclideanSpace.single (0 : Fin 2) (4 : ℝ)) 1) := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (4 : ℝ)‖ = 4 := by
    rw [EuclideanSpace.single, PiLp.norm_single]; norm_num
  have hx₀ : EuclideanSpace.single (0 : Fin 2) (4 : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine not_pConvex_ball_of_le_half hx₀ zero_lt_one le_rfl ?_ (by norm_num) (by norm_num)
  rw [hnorm]; norm_num

end ConcreteBenchmarks

end PaperLib.Convex
