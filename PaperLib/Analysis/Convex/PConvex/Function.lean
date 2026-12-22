/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PConvex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# $p$-Convex Functions, Epigraphs, Cone-Valued Mappings, and Extremal Rigidity

This module develops real-valued $p$-convex functions, epigraphs, and cone-valued $C$-$p$-convex
mappings on subsets of real modules, seminormed spaces, normed spaces, and topological modules for
$0 < p \le 1$ (and general $p \in \mathbb{R}$ or $p > 0$ where valid). We establish the epigraph
characterization, exponent monotonicity, scalar parameterizations, cone closure properties,
positively homogeneous reduction on positive cones, nonpositivity at the origin and at local minima
for $0 < p < 1$, automatic lower boundedness on balls and closed intervals, interior maximum
rigidity, and concrete examples and counterexamples.

## Main definitions

- `PaperLib.Convex.epigraphOn`: epigraph of a real-valued function over a domain.
- `PaperLib.Convex.PConvexOn`: real-valued $p$-convex functions on subsets of a real module.
- `PaperLib.Convex.ConePConvexOn`: cone-valued $C$-$p$-convex mappings.
- `PaperLib.Convex.IsStrictMaxOn`: strict global maximizer on a set.

## Main results

- `PaperLib.Convex.pConvexOn_def`, `PaperLib.Convex.pConvexOn_iff`,
  `PaperLib.Convex.PConvexOn.subset_pConvex`, `PaperLib.Convex.PConvexOn.apply_le`,
  `PaperLib.Convex.PConvexOn.subset`, `PaperLib.Convex.PConvexOn.congr`,
  `PaperLib.Convex.pConvexOn_empty`, `PaperLib.Convex.pConvexOn_const_of_nonpos`:
  real-valued $p$-convex function calculus.
- `PaperLib.Convex.epigraphOn_def`, `PaperLib.Convex.mem_epigraphOn_iff`,
  `PaperLib.Convex.pConvex_epigraphOn_iff`,
  `PaperLib.Convex.PConvexOn.mono_of_zero_mem_of_nonpos`: epigraph characterization and exponent
  monotonicity.
- `PaperLib.Convex.conePConvexOn_def`, `PaperLib.Convex.conePConvexOn_iff`,
  `PaperLib.Convex.ConePConvexOn.subset_pConvex`, `PaperLib.Convex.ConePConvexOn.sub_mem`,
  `PaperLib.Convex.ConePConvexOn.subset`, `PaperLib.Convex.ConePConvexOn.congr`,
  `PaperLib.Convex.conePConvexOn_iff_mem_add`,
  `PaperLib.Convex.conePConvexOn_Ici_zero_iff_pConvexOn`,
  `PaperLib.Convex.conePConvexOn_pi_nonneg_iff`: cone-valued $C$-$p$-convex mappings and
  coordinatewise reduction.
- `PaperLib.Convex.pConvexOn_iff_forall_Icc_one_sub_rpow`,
  `PaperLib.Convex.pConvexOn_iff_forall_Icc_rpow`,
  `PaperLib.Convex.pConvexOn_one_iff_convexOn`: equivalent scalar formulations and $p = 1$
  reduction to `ConvexOn`.
- `PaperLib.Convex.PConvexOn.add`, `PaperLib.Convex.PConvexOn.smul`,
  `PaperLib.Convex.PConvexOn.sup`, `PaperLib.Convex.ConePConvexOn.add`,
  `PaperLib.Convex.ConePConvexOn.smul`, `PaperLib.Convex.pConvexOn_linearMap`,
  `PaperLib.Convex.pConvexOn_seminorm`, `PaperLib.Convex.pConvexOn_norm`: cone closure and
  canonical examples.
- `PaperLib.Convex.PConvex.convex_of_isPosCone`,
  `PaperLib.Convex.PConvexOn.map_add_le_of_isPosCone`,
  `PaperLib.Convex.PConvexOn.convexOn_of_isPosCone`: positively homogeneous reduction on positive
  cones.
- `PaperLib.Convex.PConvexOn.apply_zero_nonpos`,
  `PaperLib.Convex.PConvexOn.isMinOn_zero_of_nonneg`,
  `PaperLib.Convex.PConvexOn.nonpos_of_isLocalMinOn`,
  `PaperLib.Convex.PConvexOn.nonpos_of_exists_ball_le`: nonpositivity at $0$ and at local minima
  for $0 < p < 1$.
- `PaperLib.Convex.PConvexOn.le_sub_of_mem_ball`,
  `PaperLib.Convex.PConvexOn.bddBelow_image_ball_of_bddAbove`,
  `PaperLib.Convex.PConvexOn.isBounded_image_ball_of_bddAbove`,
  `PaperLib.Convex.PConvexOn.le_sub_of_mem_closedBall`,
  `PaperLib.Convex.PConvexOn.bddBelow_image_closedBall_of_bddAbove`,
  `PaperLib.Convex.PConvexOn.isBounded_image_closedBall_of_bddAbove`: automatic lower boundedness
  on balls.
- `PaperLib.Convex.PConvexOn.apply_le_max_zero_Icc`,
  `PaperLib.Convex.PConvexOn.apply_le_max_Icc_of_pos`,
  `PaperLib.Convex.PConvexOn.bddAbove_image_Icc`,
  `PaperLib.Convex.PConvexOn.bddBelow_image_Icc`,
  `PaperLib.Convex.PConvexOn.isBounded_image_Icc`: upper and lower boundedness on closed real
  intervals $[a, b]$.
- `PaperLib.Convex.isStrictMaxOn_def`, `PaperLib.Convex.isStrictMaxOn_iff`,
  `PaperLib.Convex.IsStrictMaxOn.isMaxOn`,
  `PaperLib.Convex.PConvexOn.eq_zero_of_isMaxOn_interior`,
  `PaperLib.Convex.PConvexOn.not_isStrictMaxOn_interior`: interior maximum rigidity for
  nonnegative $p$-convex functions ($0 < p < 1$).
- `PaperLib.Convex.convexOn_sub_one_sq_Icc`,
  `PaperLib.Convex.not_pConvexOn_half_sub_one_sq_Icc`,
  `PaperLib.Convex.pConvexOn_half_neg_half_sq_sub_half_Icc`,
  `PaperLib.Convex.not_convexOn_neg_half_sq_sub_half_Icc`,
  `PaperLib.Convex.pConvexOn_half_norm_closedUnitBall_euclidean_fin_two`: concrete separation
  examples and norm illustrations.

## References

- N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge Univ. Press, 1984,
  DOI `10.1017/cbo9780511662447`.
- R. T. Rockafellar, *Convex Analysis*, Princeton Univ. Press, 1970,
  DOI `10.1515/9781400873173`.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI `10.1007/978-0-387-70914-7`.
- H. H. Bauschke, J. M. Borwein, and P. L. Combettes, *Essential Smoothness, Essential Strict
  Convexity, and Legendre Functions in Banach Spaces*, Commun. Contemp. Math. **3** (2001),
  615–647, DOI `10.1142/s0219199701000524`.
- W. Roth, *Hahn-Banach Type Theorems for Locally Convex Cones*, J. Aust. Math. Soc. **68**
  (2000), 104–125, DOI `10.1017/s1446788700001609`.
- Ky Fan, *Fixed-point and Minimax Theorems in Locally Convex Topological Linear Spaces*, Proc.
  Natl. Acad. Sci. **38** (1952), 121–126, DOI `10.1073/pnas.38.2.121`.
* Cristian Vera, *Some properties of sets, functions, and multi-objective optimization problems
  using p-convexity*, arXiv:2604.09882 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter
open scoped Pointwise Topology

namespace PaperLib.Convex

/-! ### 1. Scalar Power Helpers -/

section ScalarHelpers

private lemma rpow_one_div_cancel {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ p) ^ (1 / p) = x := by
  rw [one_div, Real.rpow_rpow_inv hx hp.ne']

private lemma one_div_rpow_cancel {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma continuous_one_sub_rpow_inv {p : ℝ} (hp : 0 < p) :
    Continuous fun t : ℝ ↦ (1 - t ^ p) ^ (1 / p) :=
  (continuous_const.sub (Real.continuous_rpow_const hp.le)).rpow_const fun _ ↦
    Or.inr (one_div_nonneg.mpr hp.le)

private lemma half_rpow_inv_pos (p : ℝ) : 0 < (1 / 2 : ℝ) ^ (1 / p) :=
  Real.rpow_pos_of_pos (by norm_num) (1 / p)

private lemma half_rpow_inv_add_eq_one {p : ℝ} (hp : 0 < p) :
    ((1 / 2 : ℝ) ^ (1 / p)) ^ p + ((1 / 2 : ℝ) ^ (1 / p)) ^ p = 1 := by
  have h := one_div_rpow_cancel (x := 1 / 2) (by norm_num) hp
  linarith

end ScalarHelpers

/-! ### 2. Epigraphs, $p$-Convex Functions, and Cone-Valued $C$-$p$-Convex Mappings -/

section EpigraphDef

variable {E : Type*}

/-- The epigraph $\{(x, r) \in E \times \mathbb{R} : x \in s \wedge f(x) \le r\}$ of $f$ over a
domain $s \subseteq E$. -/
@[expose] def epigraphOn (s : Set E) (f : E → ℝ) : Set (E × ℝ) :=
  {q | q.1 ∈ s ∧ f q.1 ≤ q.2}

/-- Definitional unfolding of `PaperLib.Convex.epigraphOn`. -/
theorem epigraphOn_def (s : Set E) (f : E → ℝ) :
    epigraphOn s f = {q | q.1 ∈ s ∧ f q.1 ≤ q.2} := rfl

@[simp, grind =] theorem mem_epigraphOn_iff {s : Set E} {f : E → ℝ} {q : E × ℝ} :
    q ∈ epigraphOn s f ↔ q.1 ∈ s ∧ f q.1 ≤ q.2 := Iff.rfl

end EpigraphDef

section PConvexOnDefs

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function $f \colon E \to \mathbb{R}$ is *$p$-convex on* $s \subseteq E$ if $s$ is $p$-convex
and $f(a \bullet x + b \bullet y) \le a f(x) + b f(y)$ for all $x, y \in s$ and $a, b \ge 0$ with
$a^p + b^p = 1$. -/
@[expose] def PConvexOn (p : ℝ) (s : Set E) (f : E → ℝ) : Prop :=
  PConvex p s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
    a ^ p + b ^ p = 1 → f (a • x + b • y) ≤ a * f x + b * f y

/-- Definitional unfolding of `PaperLib.Convex.PConvexOn`. -/
theorem pConvexOn_def (p : ℝ) (s : Set E) (f : E → ℝ) :
    PConvexOn p s f = (PConvex p s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      a ^ p + b ^ p = 1 → f (a • x + b • y) ≤ a * f x + b * f y) := rfl

theorem pConvexOn_iff {p : ℝ} {s : Set E} {f : E → ℝ} :
    PConvexOn p s f ↔ PConvex p s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      a ^ p + b ^ p = 1 → f (a • x + b • y) ≤ a * f x + b * f y := Iff.rfl

/-- The domain $s$ of a $p$-convex function on $s$ is $p$-convex. -/
theorem PConvexOn.subset_pConvex {p : ℝ} {s : Set E} {f : E → ℝ} (hf : PConvexOn p s f) :
    PConvex p s := hf.1

/-- Pointwise $\ell^p$-combination inequality for a $p$-convex function on $s$. -/
theorem PConvexOn.apply_le {p : ℝ} {s : Set E} {f : E → ℝ} (hf : PConvexOn p s f) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ p + b ^ p = 1) :
    f (a • x + b • y) ≤ a * f x + b * f y :=
  hf.2 hx hy ha hb hab

/-- Restriction of a $p$-convex function to a $p$-convex subset. -/
theorem PConvexOn.subset {p : ℝ} {s t : Set E} {f : E → ℝ} (hf : PConvexOn p t f) (hst : s ⊆ t)
    (hs : PConvex p s) : PConvexOn p s f :=
  ⟨hs, fun _ hx _ hy ↦ hf.2 (hst hx) (hst hy)⟩

/-- Congruence for `PConvexOn` under equality of functions on the domain $s$. -/
theorem PConvexOn.congr {p : ℝ} {s : Set E} {f g : E → ℝ} (hf : PConvexOn p s f)
    (hfg : EqOn f g s) : PConvexOn p s g :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [← hfg hx, ← hfg hy, ← hfg (pConvex_iff.mp hf.1 hx hy ha hb hab)]
    exact hf.2 hx hy ha hb hab⟩

/-- Every function is $p$-convex on the empty set. -/
theorem pConvexOn_empty {p : ℝ} {f : E → ℝ} : PConvexOn p (∅ : Set E) f :=
  ⟨pConvex_empty, fun _ hx ↦ False.elim hx⟩

/-- For $0 < p \le 1$ and $c \le 0$, the constant function $x \mapsto c$ is $p$-convex on any
$p$-convex set $s$. -/
theorem pConvexOn_const_of_nonpos {p c : ℝ} {s : Set E} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hs : PConvex p s) (hc : c ≤ 0) : PConvexOn p s (fun _ ↦ c) :=
  ⟨hs, fun _ _ _ _ a b ha hb hab ↦ by
    have hle := add_le_one_of_rpow_add_rpow_eq_one hp₀ hp₁ ha hb hab
    nlinarith⟩

end PConvexOnDefs

section ConePConvexOnDefs

variable {E Y : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]

/-- Given $s \subseteq E$ and $C \subseteq Y$, a map $F \colon E \to Y$ is *$C$-$p$-convex on $s$*
if $s$ is $p$-convex and $a \bullet F(x) + b \bullet F(y) - F(a \bullet x + b \bullet y) \in C$ for
all $x, y \in s$ and $a, b \ge 0$ with $a^p + b^p = 1$. -/
@[expose] def ConePConvexOn (p : ℝ) (s : Set E) (C : Set Y) (F : E → Y) : Prop :=
  PConvex p s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
    a ^ p + b ^ p = 1 → a • F x + b • F y - F (a • x + b • y) ∈ C

/-- Definitional unfolding of `PaperLib.Convex.ConePConvexOn`. -/
theorem conePConvexOn_def (p : ℝ) (s : Set E) (C : Set Y) (F : E → Y) :
    ConePConvexOn p s C F = (PConvex p s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a →
      0 ≤ b → a ^ p + b ^ p = 1 → a • F x + b • F y - F (a • x + b • y) ∈ C) := rfl

theorem conePConvexOn_iff {p : ℝ} {s : Set E} {C : Set Y} {F : E → Y} :
    ConePConvexOn p s C F ↔ PConvex p s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a →
      0 ≤ b → a ^ p + b ^ p = 1 → a • F x + b • F y - F (a • x + b • y) ∈ C := Iff.rfl

/-- The domain $s$ of a $C$-$p$-convex map on $s$ is $p$-convex. -/
theorem ConePConvexOn.subset_pConvex {p : ℝ} {s : Set E} {C : Set Y} {F : E → Y}
    (hF : ConePConvexOn p s C F) : PConvex p s := hF.1

/-- Cone-membership relation $a \bullet F(x) + b \bullet F(y) - F(a \bullet x + b \bullet y) \in C$
for a $C$-$p$-convex mapping. -/
theorem ConePConvexOn.sub_mem {p : ℝ} {s : Set E} {C : Set Y} {F : E → Y}
    (hF : ConePConvexOn p s C F) {x y : E} (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a ^ p + b ^ p = 1) :
    a • F x + b • F y - F (a • x + b • y) ∈ C :=
  hF.2 hx hy ha hb hab

/-- Restriction of a $C$-$p$-convex map to a $p$-convex subset. -/
theorem ConePConvexOn.subset {p : ℝ} {s t : Set E} {C : Set Y} {F : E → Y}
    (hF : ConePConvexOn p t C F) (hst : s ⊆ t) (hs : PConvex p s) : ConePConvexOn p s C F :=
  ⟨hs, fun _ hx _ hy ↦ hF.2 (hst hx) (hst hy)⟩

/-- Congruence for `ConePConvexOn` under equality of maps on the domain $s$. -/
theorem ConePConvexOn.congr {p : ℝ} {s : Set E} {C : Set Y} {F G : E → Y}
    (hF : ConePConvexOn p s C F) (hFG : EqOn F G s) : ConePConvexOn p s C G :=
  ⟨hF.1, fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [← hFG hx, ← hFG hy, ← hFG (pConvex_iff.mp hF.1 hx hy ha hb hab)]
    exact hF.2 hx hy ha hb hab⟩

/-- Minkowski-sum characterization of `ConePConvexOn`: $F$ is $C$-$p$-convex on $s$ iff $s$ is
$p$-convex and $a \bullet F(x) + b \bullet F(y) \in \{F(a \bullet x + b \bullet y)\} + C$. -/
theorem conePConvexOn_iff_mem_add {p : ℝ} {s : Set E} {C : Set Y} {F : E → Y} :
    ConePConvexOn p s C F ↔ PConvex p s ∧
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a ^ p + b ^ p = 1 →
        a • F x + b • F y ∈ ({F (a • x + b • y)} : Set Y) + C := by
  refine and_congr_right' (forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_)
  constructor
  · intro hc
    exact ⟨F (a • x + b • y), mem_singleton _, _, hc, add_sub_cancel _ _⟩
  · rintro ⟨w, hw, c, hc, hwc⟩
    rw [mem_singleton_iff.mp hw] at hwc
    rwa [← hwc, add_sub_cancel_left]

end ConePConvexOnDefs

/-! ### 3. Epigraph Characterization, Scalar Equivalences, Cone Closure, and Cones -/

section EpigraphAndEquivalences

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Epigraph characterization**: the epigraph `epigraphOn s f` is a $p$-convex subset of
$E \times \mathbb{R}$ if and only if $f$ is $p$-convex on $s$. -/
theorem pConvex_epigraphOn_iff {p : ℝ} {s : Set E} {f : E → ℝ} :
    PConvex p (epigraphOn s f) ↔ PConvexOn p s f := by
  rw [pConvex_iff, pConvexOn_iff, pConvex_iff]
  constructor
  · intro h
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · exact (h (x := (x, f x)) ⟨hx, le_rfl⟩ (y := (y, f y)) ⟨hy, le_rfl⟩ ha hb hab).1
    · simpa [smul_eq_mul] using
        (h (x := (x, f x)) ⟨hx, le_rfl⟩ (y := (y, f y)) ⟨hy, le_rfl⟩ ha hb hab).2
  · rintro ⟨hs, hf⟩ ⟨x, r⟩ ⟨hx, hrx⟩ ⟨y, t⟩ ⟨hy, hty⟩ a b ha hb hab
    refine ⟨hs hx hy ha hb hab, ?_⟩
    change f (a • x + b • y) ≤ a * r + b * t
    calc
      f (a • x + b • y) ≤ a * f x + b * f y := hf hx hy ha hb hab
      _ ≤ a * r + b * t := by gcongr

/-- Exponent monotonicity for $p$-convex functions: if $0 < p_1 \le p$, $f$ is $p$-convex on $s$,
$0 \in s$, and $f(0) \le 0$, then $f$ is $p_1$-convex on $s$. -/
theorem PConvexOn.mono_of_zero_mem_of_nonpos {p₁ p : ℝ} {s : Set E} {f : E → ℝ} (hp₁ : 0 < p₁)
    (hpp : p₁ ≤ p) (hf : PConvexOn p s f) (h0 : (0 : E) ∈ s) (hf0 : f 0 ≤ 0) :
    PConvexOn p₁ s f :=
  pConvex_epigraphOn_iff.mp
    ((pConvex_epigraphOn_iff.mpr hf).mono_of_zero_mem hp₁ hpp ⟨h0, hf0⟩)

/-- For $p > 0$, $f$ is $p$-convex on $s$ iff $s$ is $p$-convex and
$f(t \bullet x + (1 - t^p)^{1/p} \bullet y) \le t f(x) + (1 - t^p)^{1/p} f(y)$ for all $x, y \in s$
and $t \in [0, 1]$. -/
theorem pConvexOn_iff_forall_Icc_one_sub_rpow {p : ℝ} (hp : 0 < p) {s : Set E} {f : E → ℝ} :
    PConvexOn p s f ↔ PConvex p s ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f (t • x + (1 - t ^ p) ^ (1 / p) • y) ≤ t * f x + (1 - t ^ p) ^ (1 / p) * f y := by
  refine and_congr_right fun _ ↦ ⟨fun hf x hx y hy t ⟨ht₀, ht₁⟩ ↦ ?_,
    fun h x hx y hy a b ha hb hab ↦ ?_⟩
  · have hsub : 0 ≤ 1 - t ^ p := sub_nonneg.mpr (Real.rpow_le_one ht₀ ht₁ hp.le)
    refine hf hx hy ht₀ (Real.rpow_nonneg hsub (1 / p)) ?_
    rw [one_div_rpow_cancel hsub hp, add_sub_cancel]
  · have ha1 := le_one_of_rpow_add_rpow_eq_one_left hp ha hb hab
    have hb_eq : b = (1 - a ^ p) ^ (1 / p) := by
      rw [show 1 - a ^ p = b ^ p by linarith, rpow_one_div_cancel hb hp]
    exact hb_eq ▸ h x hx y hy a ⟨ha, ha1⟩

/-- For $p > 0$, $f$ is $p$-convex on $s$ iff $s$ is $p$-convex and
$f((1 - t)^{1/p} \bullet x + t^{1/p} \bullet y) \le (1 - t)^{1/p} f(x) + t^{1/p} f(y)$ for all
$x, y \in s$ and $t \in [0, 1]$. -/
theorem pConvexOn_iff_forall_Icc_rpow {p : ℝ} (hp : 0 < p) {s : Set E} {f : E → ℝ} :
    PConvexOn p s f ↔ PConvex p s ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - t) ^ (1 / p) • x + t ^ (1 / p) • y) ≤
        (1 - t) ^ (1 / p) * f x + t ^ (1 / p) * f y := by
  rw [pConvexOn_iff_forall_Icc_one_sub_rpow hp]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy t ⟨ht₀, ht₁⟩ ↦ ?_,
    fun h x hx y hy u ⟨hu₀, hu₁⟩ ↦ ?_⟩
  · have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    set u : ℝ := (1 - t) ^ (1 / p)
    have hle := h x hx y hy u ⟨Real.rpow_nonneg hsub (1 / p),
      Real.rpow_le_one hsub (by linarith) (one_div_nonneg.mpr hp.le)⟩
    rwa [show 1 - u ^ p = t by rw [one_div_rpow_cancel hsub hp, sub_sub_cancel]] at hle
  · set t : ℝ := 1 - u ^ p
    have hle := h x hx y hy t ⟨sub_nonneg.mpr (Real.rpow_le_one hu₀ hu₁ hp.le),
      sub_le_self 1 (Real.rpow_nonneg hu₀ p)⟩
    have h1t : (1 - t) ^ (1 / p) = u := by
      change (1 - (1 - u ^ p)) ^ (1 / p) = u
      rw [sub_sub_cancel, rpow_one_div_cancel hu₀ hp]
    rwa [h1t] at hle

/-- At $p = 1$, `PConvexOn 1 s f` coincides with classical convexity `ConvexOn ℝ s f`. -/
theorem pConvexOn_one_iff_convexOn {s : Set E} {f : E → ℝ} :
    PConvexOn 1 s f ↔ ConvexOn ℝ s f := by
  rw [← pConvex_epigraphOn_iff, pConvex_one_iff_convex, convexOn_iff_convex_epigraph,
    epigraphOn_def]

/-- $[0, \infty)$-$p$-convexity of $f \colon E \to \mathbb{R}$ coincides with `PConvexOn p s f`. -/
theorem conePConvexOn_Ici_zero_iff_pConvexOn {p : ℝ} {s : Set E} {f : E → ℝ} :
    ConePConvexOn p s (Set.Ici (0 : ℝ)) f ↔ PConvexOn p s f := by
  refine and_congr_right' (forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_)
  simp [smul_eq_mul]

/-- Coordinatewise characterization of cone $p$-convexity with respect to the nonnegative orthant
$\{y : \iota \to \mathbb{R} \mid \forall i,\, 0 \le y_i\}$. -/
theorem conePConvexOn_pi_nonneg_iff {ι : Type*} {p : ℝ} {s : Set E} {F : E → ι → ℝ} :
    ConePConvexOn p s {y : ι → ℝ | ∀ i, 0 ≤ y i} F ↔
      PConvex p s ∧ ∀ i, PConvexOn p s (fun x ↦ F x i) := by
  constructor
  · intro hF
    refine ⟨hF.subset_pConvex, fun i ↦ ⟨hF.subset_pConvex, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
    have hi := hF.sub_mem hx hy ha hb hab i
    simpa [sub_nonneg] using hi
  · rintro ⟨hs, hcoord⟩
    refine ⟨hs, fun x hx y hy a b ha hb hab i ↦ ?_⟩
    simpa [sub_nonneg] using (hcoord i).apply_le hx hy ha hb hab

/-- The sum $f + g$ of two $p$-convex functions on $s$ is $p$-convex on $s$. -/
protected theorem PConvexOn.add {p : ℝ} {s : Set E} {f g : E → ℝ} (hf : PConvexOn p s f)
    (hg : PConvexOn p s g) : PConvexOn p s (f + g) :=
  ⟨hf.subset_pConvex, fun _ hx _ hy _ _ ha hb hab ↦ by
    dsimp only [Pi.add_apply]
    linarith [hf.apply_le hx hy ha hb hab, hg.apply_le hx hy ha hb hab]⟩

/-- Scaling a $p$-convex function by $c \ge 0$ preserves $p$-convexity on $s$. -/
protected theorem PConvexOn.smul {p : ℝ} {s : Set E} {f : E → ℝ} (hf : PConvexOn p s f)
    {c : ℝ} (hc : 0 ≤ c) : PConvexOn p s (c • f) :=
  ⟨hf.subset_pConvex, fun _ hx _ hy a b ha hb hab ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left (hf.apply_le hx hy ha hb hab) hc
    linarith⟩

/-- The pointwise maximum $x \mapsto \max(f(x), g(x))$ of two $p$-convex functions on $s$ is
$p$-convex on $s$. -/
protected theorem PConvexOn.sup {p : ℝ} {s : Set E} {f g : E → ℝ} (hf : PConvexOn p s f)
    (hg : PConvexOn p s g) : PConvexOn p s (fun x ↦ max (f x) (g x)) := by
  refine ⟨hf.subset_pConvex, fun x hx y hy a b ha hb hab ↦ max_le ?_ ?_⟩
  · calc
      f (a • x + b • y) ≤ a * f x + b * f y := hf.apply_le hx hy ha hb hab
      _ ≤ a * max (f x) (g x) + b * max (f y) (g y) := by
        gcongr <;> exact le_max_left _ _
  · calc
      g (a • x + b • y) ≤ a * g x + b * g y := hg.apply_le hx hy ha hb hab
      _ ≤ a * max (f x) (g x) + b * max (f y) (g y) := by
        gcongr <;> exact le_max_right _ _

/-- Every real linear functional $f \colon E \toₗ[\mathbb{R}] \mathbb{R}$ is $p$-convex on any
$p$-convex subset $s \subseteq E$. -/
theorem pConvexOn_linearMap (f : E →ₗ[ℝ] ℝ) {p : ℝ} {s : Set E} (hs : PConvex p s) :
    PConvexOn p s f :=
  ⟨hs, fun _ _ _ _ _ _ _ _ _ ↦ by simp [map_add, map_smul, smul_eq_mul]⟩

/-- Alias for `PaperLib.Convex.pConvexOn_linearMap`. -/
theorem LinearMap.pConvexOn (f : E →ₗ[ℝ] ℝ) {p : ℝ} {s : Set E} (hs : PConvex p s) :
    PConvexOn p s f :=
  pConvexOn_linearMap f hs

end EpigraphAndEquivalences

section ConeClosure

variable {E Y : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]

/-- If $C + C \subseteq C$, the sum $F + G$ of two $C$-$p$-convex maps on $s$ is $C$-$p$-convex on
$s$. -/
protected theorem ConePConvexOn.add {p : ℝ} {s : Set E} {C : Set Y} {F G : E → Y}
    (hF : ConePConvexOn p s C F) (hG : ConePConvexOn p s C G) (hC : C + C ⊆ C) :
    ConePConvexOn p s C (F + G) := by
  refine ⟨hF.subset_pConvex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : (a • F x + b • F y - F (a • x + b • y)) +
      (a • G x + b • G y - G (a • x + b • y)) ∈ C :=
    hC (add_mem_add (hF.sub_mem hx hy ha hb hab) (hG.sub_mem hx hy ha hb hab))
  convert hmem using 1
  simp only [Pi.add_apply, smul_add]
  abel

/-- If $c \bullet C \subseteq C$ (in particular for $c \ge 0$ when $C$ is a convex cone), scaling a
$C$-$p$-convex map $F$ by $c$ yields a $C$-$p$-convex map $c \bullet F$ on $s$. -/
protected theorem ConePConvexOn.smul {p : ℝ} {s : Set E} {C : Set Y} {F : E → Y}
    (hF : ConePConvexOn p s C F) {c : ℝ} (hC : c • C ⊆ C) :
    ConePConvexOn p s C (c • F) := by
  refine ⟨hF.subset_pConvex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : c • (a • F x + b • F y - F (a • x + b • y)) ∈ C :=
    hC (smul_mem_smul_set (hF.sub_mem hx hy ha hb hab))
  convert hmem using 1
  simp only [Pi.smul_apply, smul_sub, smul_add]
  rw [smul_comm a c, smul_comm b c]

end ConeClosure

section SeminormAndNorm

/-- Every real seminorm $q$ on a real vector space $E$ is $p$-convex on any $p$-convex subset
$s \subseteq E$. -/
theorem pConvexOn_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E] (q : Seminorm ℝ E) {p : ℝ}
    {s : Set E} (hs : PConvex p s) : PConvexOn p s q :=
  ⟨hs, fun x _ y _ a b ha hb _ ↦
    calc
      q (a • x + b • y) ≤ q (a • x) + q (b • y) := map_add_le_add q _ _
      _ = a * q x + b * q y := by
        rw [map_smul_eq_mul q, map_smul_eq_mul q, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩

/-- Alias for `PaperLib.Convex.pConvexOn_seminorm`. -/
theorem Seminorm.pConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E] (q : Seminorm ℝ E) {p : ℝ}
    {s : Set E} (hs : PConvex p s) : PConvexOn p s q :=
  pConvexOn_seminorm q hs

/-- The norm on a real seminormed space is $p$-convex on any $p$-convex subset $s \subseteq E$. -/
theorem pConvexOn_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
    {s : Set E} (hs : PConvex p s) : PConvexOn p s norm :=
  pConvexOn_seminorm (normSeminorm ℝ E) hs

end SeminormAndNorm

section PosConeReduction

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Every $p$-convex positive cone ($p > 0$) is classically convex (`Convex ℝ s`). -/
theorem PConvex.convex_of_isPosCone {p : ℝ} {s : Set E} (hp : 0 < p) (hs : PConvex p s)
    (hc : IsPosCone s) : Convex ℝ s := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    · exact hs.add_subset_of_isPosCone hp hc
        (add_mem_add (isPosCone_iff.mp hc ha_pos hx) (isPosCone_iff.mp hc hb_pos hy))

/-- On a $p$-convex positive cone ($p > 0$), every positively $1$-homogeneous $p$-convex function is
subadditive: $f(x + y) \le f(x) + f(y)$ for all $x, y \in s$. -/
theorem PConvexOn.map_add_le_of_isPosCone {p : ℝ} {s : Set E} {f : E → ℝ} (hp : 0 < p)
    (hf : PConvexOn p s f) (hc : IsPosCone s)
    (hhom : ∀ x ∈ s, ∀ c : ℝ, 0 < c → f (c • x) = c * f x) :
    ∀ x ∈ s, ∀ y ∈ s, f (x + y) ≤ f x + f y := by
  intro x hx y hy
  set a : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have ha_pos : 0 < a := half_rpow_inv_pos p
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
  have hux : a⁻¹ • x ∈ s := isPosCone_iff.mp hc hainv_pos hx
  have huy : a⁻¹ • y ∈ s := isPosCone_iff.mp hc hainv_pos hy
  have hcombo : a • (a⁻¹ • x) + a • (a⁻¹ • y) = x + y := by
    rw [smul_smul, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, one_smul]
  have hle := hf.apply_le hux huy ha_pos.le ha_pos.le (half_rpow_inv_add_eq_one hp)
  rw [hcombo, hhom x hx a⁻¹ hainv_pos, hhom y hy a⁻¹ hainv_pos,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, one_mul] at hle
  exact hle

/-- On a $p$-convex positive cone ($p > 0$), every positively $1$-homogeneous $p$-convex function is
classically convex (`ConvexOn ℝ s f`). -/
theorem PConvexOn.convexOn_of_isPosCone {p : ℝ} {s : Set E} {f : E → ℝ} (hp : 0 < p)
    (hf : PConvexOn p s f) (hc : IsPosCone s)
    (hhom : ∀ x ∈ s, ∀ c : ℝ, 0 < c → f (c • x) = c * f x) :
    ConvexOn ℝ s f := by
  refine ⟨hf.subset_pConvex.convex_of_isPosCone hp hc, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    · calc
        f (a • x + b • y) ≤ f (a • x) + f (b • y) :=
          hf.map_add_le_of_isPosCone hp hc hhom (a • x) (isPosCone_iff.mp hc ha_pos hx)
            (b • y) (isPosCone_iff.mp hc hb_pos hy)
        _ = a * f x + b * f y := by rw [hhom x hx a ha_pos, hhom y hy b hb_pos]

end PosConeReduction

/-! ### 4. Extrema, Automatic Lower Boundedness, and Interior Maximum Rigidity -/

section OriginExtrema

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- If $0 < p < 1$, $f$ is $p$-convex on $s$, and $0 \in s$, then $f(0) \le 0$. -/
theorem PConvexOn.apply_zero_nonpos {p : ℝ} {s : Set E} {f : E → ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hf : PConvexOn p s f) (h0 : (0 : E) ∈ s) : f 0 ≤ 0 := by
  set a : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have ha_pos : 0 < a := half_rpow_inv_pos p
  have hab : a ^ p + a ^ p = 1 := half_rpow_inv_add_eq_one hp₀
  have hlt : a + a < 1 := add_lt_one_of_rpow_add_rpow_eq_one hp₀ hp₁ ha_pos ha_pos hab
  have hle : f 0 ≤ a * f 0 + a * f 0 := by
    simpa using hf.apply_le h0 h0 ha_pos.le ha_pos.le hab
  nlinarith

/-- If $0 < p < 1$, $f$ is $p$-convex and nonnegative on $s$, and $0 \in s$, then $0$ is a global
minimizer of $f$ on $s$. -/
theorem PConvexOn.isMinOn_zero_of_nonneg {p : ℝ} {s : Set E} {f : E → ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) (hf : PConvexOn p s f) (h0 : (0 : E) ∈ s) (hnonneg : ∀ x ∈ s, 0 ≤ f x) :
    IsMinOn f s 0 :=
  isMinOn_iff.mpr fun x hx ↦ (hf.apply_zero_nonpos hp₀ hp₁ h0).trans (hnonneg x hx)

end OriginExtrema

section LocalMinAndInteriorMax

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

private lemma phi_pos_and_lt_one {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < t + (1 - t ^ p) ^ (1 / p) ∧ t + (1 - t ^ p) ^ (1 / p) < 1 ∧
      t ^ p + ((1 - t ^ p) ^ (1 / p)) ^ p = 1 := by
  have hsub_pos : 0 < 1 - t ^ p := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hp₀)
  have hb_pos : 0 < (1 - t ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hsub_pos (1 / p)
  have hab : t ^ p + ((1 - t ^ p) ^ (1 / p)) ^ p = 1 := by
    rw [one_div_rpow_cancel hsub_pos.le hp₀, add_sub_cancel]
  exact ⟨by linarith [ht.1], add_lt_one_of_rpow_add_rpow_eq_one hp₀ hp₁ ht.1 hb_pos hab, hab⟩

/-- If $0 < p < 1$, $f$ is $p$-convex on $s$, $x_0 \in s$, and $x_0$ is a local minimizer of $f$
on $s$, then $f(x_0) \le 0$. -/
theorem PConvexOn.nonpos_of_isLocalMinOn {p : ℝ} {s : Set E} {f : E → ℝ} {x₀ : E} (hp₀ : 0 < p)
    (hp₁ : p < 1) (hf : PConvexOn p s f) (hx₀ : x₀ ∈ s) (hmin : IsLocalMinOn f s x₀) :
    f x₀ ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ t + (1 - t ^ p) ^ (1 / p)
  let z : ℝ → E := fun t ↦ φ t • x₀
  have hφ_cont : Continuous φ := continuous_id.add (continuous_one_sub_rpow_inv hp₀)
  have hz_cont : Continuous z := hφ_cont.smul continuous_const
  have hz1 : z 1 = x₀ := by simp [z, φ, Real.zero_rpow (inv_ne_zero hp₀.ne')]
  have hz_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, z t ∈ s := fun t ht ↦ by
    simpa [z, φ, add_smul] using
      (pConvex_iff_forall_Icc_one_sub_rpow hp₀).mp hf.subset_pConvex x₀ hx₀ x₀ hx₀ t
        ⟨ht.1.le, ht.2.le⟩
  have htend : Tendsto z (𝓝[<] (1 : ℝ)) (𝓝[s] x₀) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hz1 ▸ hz_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hz_mem⟩
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ f x₀ ≤ f (z t) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, htend.eventually hmin] with t h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨t, ht, hfx₀⟩ := hev.exists
  obtain ⟨_, hφ_lt, hab⟩ := phi_pos_and_lt_one hp₀ hp₁ ht
  have hb_nonneg : 0 ≤ (1 - t ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2.le hp₀.le)) (1 / p)
  have hconv : f (z t) ≤ φ t * f x₀ := by
    have h := hf.apply_le hx₀ hx₀ ht.1.le hb_nonneg hab
    simpa [z, φ, add_smul, add_mul] using h
  nlinarith

/-- **Interior maximum rigidity**: if $0 < p < 1$ and a nonnegative $p$-convex function $f$ on $s$
attains its global maximum on $s$ at an interior point $x_0 \in \mathrm{interior}\,s$, then $f$
vanishes identically on $s$. -/
theorem PConvexOn.eq_zero_of_isMaxOn_interior {p : ℝ} {s : Set E} {f : E → ℝ} {x₀ : E}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hf : PConvexOn p s f) (hnonneg : ∀ x ∈ s, 0 ≤ f x)
    (hx₀ : x₀ ∈ interior s) (hmax : IsMaxOn f s x₀) : ∀ x ∈ s, f x = 0 := by
  let φ : ℝ → ℝ := fun t ↦ t + (1 - t ^ p) ^ (1 / p)
  have hφ_cont : Continuous φ := continuous_id.add (continuous_one_sub_rpow_inv hp₀)
  have hφ1 : φ 1 = 1 := by simp [φ, Real.zero_rpow (inv_ne_zero hp₀.ne')]
  let u : ℝ → E := fun t ↦ (φ t)⁻¹ • x₀
  have hu_cont : ContinuousAt u 1 :=
    (hφ_cont.continuousAt.inv₀ (by rw [hφ1]; exact one_ne_zero)).smul continuousAt_const
  have hu1 : u 1 = x₀ := by simp [u, hφ1]
  have hev_s := hu_cont.tendsto.eventually_mem (hu1.symm ▸ mem_interior_iff_mem_nhds.mp hx₀)
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ u t ∈ s := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_s.filter_mono nhdsWithin_le_nhds] with t h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨t, ht, hut⟩ := hev.exists
  obtain ⟨hφ_pos, hφ_lt, hab⟩ := phi_pos_and_lt_one hp₀ hp₁ ht
  have hb_nonneg : 0 ≤ (1 - t ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2.le hp₀.le)) (1 / p)
  have hcombo : t • u t + (1 - t ^ p) ^ (1 / p) • u t = x₀ := by
    change t • ((φ t)⁻¹ • x₀) + (1 - t ^ p) ^ (1 / p) • ((φ t)⁻¹ • x₀) = x₀
    rw [← add_smul, smul_smul]
    change (φ t * (φ t)⁻¹) • x₀ = x₀
    rw [mul_inv_cancel₀ hφ_pos.ne', one_smul]
  have hfx₀_le : f x₀ ≤ φ t * f (u t) := by
    have h := hf.apply_le hut hut ht.1.le hb_nonneg hab
    rwa [hcombo, ← add_mul] at h
  have hut_le : f (u t) ≤ f x₀ := isMaxOn_iff.mp hmax (u t) hut
  have hfx₀_nonpos : f x₀ ≤ 0 := by nlinarith
  intro x hx
  exact le_antisymm ((isMaxOn_iff.mp hmax x hx).trans hfx₀_nonpos) (hnonneg x hx)

end LocalMinAndInteriorMax

section StrictMaxDef

/-- `IsStrictMaxOn f s a` means that $f(x) < f(a)$ for every $x \in s$ with $x \ne a$. -/
@[expose] def IsStrictMaxOn {α β : Type*} [Preorder β] (f : α → β) (s : Set α) (a : α) : Prop :=
  ∀ ⦃x⦄, x ∈ s → x ≠ a → f x < f a

/-- Definitional unfolding of `PaperLib.Convex.IsStrictMaxOn`. -/
theorem isStrictMaxOn_def {α β : Type*} [Preorder β] (f : α → β) (s : Set α) (a : α) :
    IsStrictMaxOn f s a = (∀ ⦃x⦄, x ∈ s → x ≠ a → f x < f a) := rfl

theorem isStrictMaxOn_iff {α β : Type*} [Preorder β] {f : α → β} {s : Set α}
    {a : α} : IsStrictMaxOn f s a ↔ ∀ ⦃x⦄, x ∈ s → x ≠ a → f x < f a := Iff.rfl

/-- Every strict global maximizer of $f$ on $s$ is a global maximizer (`IsMaxOn f s a`). -/
theorem IsStrictMaxOn.isMaxOn {α β : Type*} [Preorder β] {f : α → β} {s : Set α} {a : α}
    (h : IsStrictMaxOn f s a) : IsMaxOn f s a :=
  isMaxOn_iff.mpr fun x hx ↦ by
    rcases eq_or_ne x a with rfl | hxa
    · exact le_rfl
    · exact (h hx hxa).le

end StrictMaxDef

section BallBoundedness

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ball-neighborhood local minimum corollary: if $0 < p < 1$, $f$ is $p$-convex on $s$,
$x_0 \in s$, and $f(x_0) \le f(z)$ on $s \cap B(x_0, r)$ for some $r > 0$, then $f(x_0) \le 0$. -/
theorem PConvexOn.nonpos_of_exists_ball_le {p : ℝ} {s : Set E} {f : E → ℝ} {x₀ : E} (hp₀ : 0 < p)
    (hp₁ : p < 1) (hf : PConvexOn p s f) (hx₀ : x₀ ∈ s)
    (hmin : ∃ r > 0, ∀ z ∈ s ∩ Metric.ball x₀ r, f x₀ ≤ f z) : f x₀ ≤ 0 := by
  obtain ⟨r, hr, hball⟩ := hmin
  refine hf.nonpos_of_isLocalMinOn hp₀ hp₁ hx₀ ?_
  exact Filter.eventually_of_mem
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr))) hball

private lemma le_sub_of_reflect_mem {p M : ℝ} {s : Set E} {f : E → ℝ} {x₀ x : E} (hp : 0 < p)
    (hf : PConvexOn p s f) (hM : ∀ y ∈ s, f y ≤ M) (hx : x ∈ s)
    (hrefl : (2 : ℝ) • x₀ - x ∈ s) :
    (2 : ℝ) ^ (1 / p) * f ((2 : ℝ) ^ (1 - 1 / p) • x₀) - M ≤ f x := by
  set a : ℝ := (2 : ℝ) ^ (-(1 / p))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hap : a ^ p = 1 / 2 := by
    rw [← Real.rpow_mul two_pos.le, neg_mul, one_div_mul_cancel hp.ne']
    norm_num
  have hab : a ^ p + a ^ p = 1 := by linarith
  have h2a : (2 : ℝ) * a = (2 : ℝ) ^ (1 - 1 / p) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  have hcombo : a • x + a • ((2 : ℝ) • x₀ - x) = (2 : ℝ) ^ (1 - 1 / p) • x₀ := by
    rw [smul_sub, ← add_sub_assoc, add_sub_cancel_left, smul_smul, mul_comm, h2a]
  have hle := hf.apply_le hx hrefl ha_pos.le ha_pos.le hab
  rw [hcombo] at hle
  have hyM : f ((2 : ℝ) • x₀ - x) ≤ M := hM _ hrefl
  have hinv : (2 : ℝ) ^ (1 / p) * a = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have hpos2 : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos two_pos _
  have hmul := mul_le_mul_of_nonneg_left (by nlinarith : f ((2 : ℝ) ^ (1 - 1 / p) • x₀) ≤
    a * (f x + M)) hpos2.le
  rw [← mul_assoc, hinv, one_mul] at hmul
  linarith

/-- **Automatic lower bound on open balls**: if $p > 0$ and $f$ is $p$-convex on $B(x_0, \delta)$
with upper bound $M$, then $2^{1/p} f(2^{1 - 1/p} \bullet x_0) - M \le f(x)$ for all
$x \in B(x_0, \delta)$. -/
theorem PConvexOn.le_sub_of_mem_ball {p δ M : ℝ} {f : E → ℝ} {x₀ x : E} (hp : 0 < p)
    (hf : PConvexOn p (Metric.ball x₀ δ) f) (hM : ∀ y ∈ Metric.ball x₀ δ, f y ≤ M)
    (hx : x ∈ Metric.ball x₀ δ) :
    (2 : ℝ) ^ (1 / p) * f ((2 : ℝ) ^ (1 - 1 / p) • x₀) - M ≤ f x := by
  refine le_sub_of_reflect_mem hp hf hM hx ?_
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  have heq : (2 : ℝ) • x₀ - x - x₀ = -(x - x₀) := by rw [two_smul]; abel
  rwa [heq, norm_neg]

/-- If $p > 0$ and $f$ is $p$-convex and bounded above on $B(x_0, \delta)$, then $f$ is bounded
below on $B(x_0, \delta)$. -/
theorem PConvexOn.bddBelow_image_ball_of_bddAbove {p δ : ℝ} {f : E → ℝ} {x₀ : E} (hp : 0 < p)
    (hf : PConvexOn p (Metric.ball x₀ δ) f) (hbdd : BddAbove (f '' Metric.ball x₀ δ)) :
    BddBelow (f '' Metric.ball x₀ δ) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨(2 : ℝ) ^ (1 / p) * f ((2 : ℝ) ^ (1 - 1 / p) • x₀) - M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hf.le_sub_of_mem_ball hp (fun y hy ↦ hM (mem_image_of_mem f hy)) hx

/-- If $p > 0$ and $f$ is $p$-convex and bounded above on $B(x_0, \delta)$, then
$f(B(x_0, \delta))$ is metrically bounded (`Bornology.IsBounded`). -/
theorem PConvexOn.isBounded_image_ball_of_bddAbove {p δ : ℝ} {f : E → ℝ} {x₀ : E} (hp : 0 < p)
    (hf : PConvexOn p (Metric.ball x₀ δ) f) (hbdd : BddAbove (f '' Metric.ball x₀ δ)) :
    Bornology.IsBounded (f '' Metric.ball x₀ δ) :=
  Metric.isBounded_of_bddAbove_of_bddBelow hbdd (hf.bddBelow_image_ball_of_bddAbove hp hbdd)

/-- **Automatic lower bound on closed balls**: if $p > 0$ and $f$ is $p$-convex on
$\overline{B}(x_0, \delta)$ with upper bound $M$, then
$2^{1/p} f(2^{1 - 1/p} \bullet x_0) - M \le f(x)$ for all $x \in \overline{B}(x_0, \delta)$. -/
theorem PConvexOn.le_sub_of_mem_closedBall {p δ M : ℝ} {f : E → ℝ} {x₀ x : E} (hp : 0 < p)
    (hf : PConvexOn p (Metric.closedBall x₀ δ) f) (hM : ∀ y ∈ Metric.closedBall x₀ δ, f y ≤ M)
    (hx : x ∈ Metric.closedBall x₀ δ) :
    (2 : ℝ) ^ (1 / p) * f ((2 : ℝ) ^ (1 - 1 / p) • x₀) - M ≤ f x := by
  refine le_sub_of_reflect_mem hp hf hM hx ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have heq : (2 : ℝ) • x₀ - x - x₀ = -(x - x₀) := by rw [two_smul]; abel
  rwa [heq, norm_neg]

/-- If $p > 0$ and $f$ is $p$-convex and bounded above on $\overline{B}(x_0, \delta)$, then $f$ is
bounded below on $\overline{B}(x_0, \delta)$. -/
theorem PConvexOn.bddBelow_image_closedBall_of_bddAbove {p δ : ℝ} {f : E → ℝ} {x₀ : E} (hp : 0 < p)
    (hf : PConvexOn p (Metric.closedBall x₀ δ) f)
    (hbdd : BddAbove (f '' Metric.closedBall x₀ δ)) :
    BddBelow (f '' Metric.closedBall x₀ δ) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨(2 : ℝ) ^ (1 / p) * f ((2 : ℝ) ^ (1 - 1 / p) • x₀) - M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hf.le_sub_of_mem_closedBall hp (fun y hy ↦ hM (mem_image_of_mem f hy)) hx

/-- If $p > 0$ and $f$ is $p$-convex and bounded above on $\overline{B}(x_0, \delta)$, then
$f(\overline{B}(x_0, \delta))$ is metrically bounded (`Bornology.IsBounded`). -/
theorem PConvexOn.isBounded_image_closedBall_of_bddAbove {p δ : ℝ} {f : E → ℝ} {x₀ : E} (hp : 0 < p)
    (hf : PConvexOn p (Metric.closedBall x₀ δ) f)
    (hbdd : BddAbove (f '' Metric.closedBall x₀ δ)) :
    Bornology.IsBounded (f '' Metric.closedBall x₀ δ) :=
  Metric.isBounded_of_bddAbove_of_bddBelow hbdd (hf.bddBelow_image_closedBall_of_bddAbove hp hbdd)

end BallBoundedness

section IntervalBoundedness

/-- For $0 < p \le 1$, any $p$-convex function $f$ on $[a, b] \subseteq \mathbb{R}$ satisfies
$f(x) \le \max(\max(f(a), f(b)), 0)$ for all $x \in [a, b]$. -/
theorem PConvexOn.apply_le_max_zero_Icc {p a b x : ℝ} {f : ℝ → ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hf : PConvexOn p (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    f x ≤ max (max (f a) (f b)) 0 := by
  have hab : a ≤ b := hx.1.trans hx.2
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · have hconv : ConvexOn ℝ (Set.Icc a b) f := pConvexOn_one_iff_convexOn.mp hf
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · obtain rfl : x = a := le_antisymm hx.2 hx.1
      exact (le_max_left _ _).trans (le_max_left _ _)
    · have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
      set u : ℝ := (b - x) / (b - a)
      set v : ℝ := (x - a) / (b - a)
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) hba_pos.le
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le
      have huv : u + v = 1 := by
        rw [← add_div, show b - x + (x - a) = b - a by ring, div_self hba_pos.ne']
      have hx_eq : u • a + v • b = x := by
        simp only [u, v, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show (b - x) * a + (x - a) * b = x * (b - a) by ring, mul_div_cancel_right₀ _ hba_pos.ne']
      have hle := hconv.2 ha_mem hb_mem hu hv huv
      rw [hx_eq] at hle
      dsimp only [smul_eq_mul] at hle
      have hmax : u * f a + v * f b ≤ max (f a) (f b) := by
        calc
          u * f a + v * f b ≤ u * max (f a) (f b) + v * max (f a) (f b) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
          _ = max (f a) (f b) := by rw [← add_mul, huv, one_mul]
      exact (hle.trans hmax).trans (le_max_left _ _)
  · set c : ℝ := (1 / 2 : ℝ) ^ (1 / p)
    have hc_pos : 0 < c := half_rpow_inv_pos p
    have hcp : c ^ p + c ^ p = 1 := half_rpow_inv_add_eq_one hp₀
    have hc_lt : c + c < 1 := add_lt_one_of_rpow_add_rpow_eq_one hp₀ hp_lt hc_pos hc_pos hcp
    have ha_nonpos : a ≤ 0 := by
      have hmem := (pConvex_iff.mp hf.subset_pConvex ha_mem ha_mem hc_pos.le hc_pos.le hcp).1
      simp only [smul_eq_mul] at hmem
      nlinarith
    have hb_nonneg : 0 ≤ b := by
      have hmem := (pConvex_iff.mp hf.subset_pConvex hb_mem hb_mem hc_pos.le hc_pos.le hcp).2
      simp only [smul_eq_mul] at hmem
      nlinarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨ha_nonpos, hb_nonneg⟩
    have hf0 : f 0 ≤ 0 := hf.apply_zero_nonpos hp₀ hp_lt h0_mem
    have hchar := ((pConvexOn_iff_forall_Icc_one_sub_rpow hp₀).mp hf).2
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have ha_neg : a < 0 := hx.1.trans_lt hx_neg
      set t : ℝ := x / a
      have ht₀ : 0 ≤ t := div_nonneg_of_nonpos hx_neg.le ha_neg.le
      have ht₁ : t ≤ 1 := (div_le_one_of_neg ha_neg).mpr hx.1
      have hsub : 0 ≤ (1 - t ^ p) ^ (1 / p) :=
        Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht₀ ht₁ hp₀.le)) (1 / p)
      have hle := hchar a ha_mem 0 h0_mem t ⟨ht₀, ht₁⟩
      have htx : t • a + (1 - t ^ p) ^ (1 / p) • (0 : ℝ) = x := by
        simp [t, smul_eq_mul, div_mul_cancel₀ _ ha_neg.ne]
      rw [htx] at hle
      have hfa : f a ≤ max (max (f a) (f b)) 0 := (le_max_left _ _).trans (le_max_left _ _)
      have h0max : (0 : ℝ) ≤ max (max (f a) (f b)) 0 := le_max_right _ _
      nlinarith
    · exact hf0.trans (le_max_right _ _)
    · have hb_pos : 0 < b := hx_pos.trans_le hx.2
      set t : ℝ := x / b
      have ht₀ : 0 ≤ t := div_nonneg hx_pos.le hb_pos.le
      have ht₁ : t ≤ 1 := (div_le_one hb_pos).mpr hx.2
      have hsub : 0 ≤ (1 - t ^ p) ^ (1 / p) :=
        Real.rpow_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht₀ ht₁ hp₀.le)) (1 / p)
      have hle := hchar b hb_mem 0 h0_mem t ⟨ht₀, ht₁⟩
      have htx : t • b + (1 - t ^ p) ^ (1 / p) • (0 : ℝ) = x := by
        simp [t, smul_eq_mul, div_mul_cancel₀ _ hb_pos.ne']
      rw [htx] at hle
      have hfb : f b ≤ max (max (f a) (f b)) 0 := (le_max_right _ _).trans (le_max_left _ _)
      have h0max : (0 : ℝ) ≤ max (max (f a) (f b)) 0 := le_max_right _ _
      nlinarith

/-- For $0 < p \le 1$, if $f$ is $p$-convex on $[a, b]$ and $\max(f(a), f(b)) > 0$, then
$f(x) \le \max(f(a), f(b))$ for all $x \in [a, b]$. -/
theorem PConvexOn.apply_le_max_Icc_of_pos {p a b x : ℝ} {f : ℝ → ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hf : PConvexOn p (Set.Icc a b) f) (hmax : 0 < max (f a) (f b)) (hx : x ∈ Set.Icc a b) :
    f x ≤ max (f a) (f b) :=
  (hf.apply_le_max_zero_Icc hp₀ hp₁ hx).trans (max_eq_left hmax.le).le

/-- Every $p$-convex function ($0 < p \le 1$) on a closed real interval $[a, b]$ is bounded from
above on $[a, b]$. -/
theorem PConvexOn.bddAbove_image_Icc {p a b : ℝ} {f : ℝ → ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hf : PConvexOn p (Set.Icc a b) f) : BddAbove (f '' Set.Icc a b) :=
  ⟨max (max (f a) (f b)) 0, by rintro _ ⟨x, hx, rfl⟩; exact hf.apply_le_max_zero_Icc hp₀ hp₁ hx⟩

/-- Every $p$-convex function ($0 < p \le 1$) on a closed real interval $[a, b]$ is bounded from
below on $[a, b]$. -/
theorem PConvexOn.bddBelow_image_Icc {p a b : ℝ} {f : ℝ → ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hf : PConvexOn p (Set.Icc a b) f) : BddBelow (f '' Set.Icc a b) := by
  rcases lt_or_ge b a with hba | _hab
  · rw [Set.Icc_eq_empty hba.not_ge, image_empty]
    exact bddBelow_empty
  · have hball : Set.Icc a b = Metric.closedBall ((a + b) / 2) ((b - a) / 2) := by
      ext x
      simp only [mem_Icc, Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    have hbdd : BddAbove (f '' Metric.closedBall ((a + b) / 2) ((b - a) / 2)) :=
      hball ▸ hf.bddAbove_image_Icc hp₀ hp₁
    have hf_ball : PConvexOn p (Metric.closedBall ((a + b) / 2) ((b - a) / 2)) f := hball ▸ hf
    exact hball.symm ▸ hf_ball.bddBelow_image_closedBall_of_bddAbove hp₀ hbdd

/-- Every $p$-convex function ($0 < p \le 1$) on a closed real interval $[a, b]$ has metrically
bounded image $f([a, b])$. -/
theorem PConvexOn.isBounded_image_Icc {p a b : ℝ} {f : ℝ → ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hf : PConvexOn p (Set.Icc a b) f) : Bornology.IsBounded (f '' Set.Icc a b) :=
  Metric.isBounded_of_bddAbove_of_bddBelow
    (hf.bddAbove_image_Icc hp₀ hp₁) (hf.bddBelow_image_Icc hp₀ hp₁)

end IntervalBoundedness

section StrictInteriorMaxRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- In a nontrivial real normed space, no nonnegative $p$-convex function ($0 < p < 1$) on $s$ can
attain a strict global maximum at an interior point $x_0 \in \mathrm{interior}\,s$. -/
theorem PConvexOn.not_isStrictMaxOn_interior {p : ℝ} {s : Set E} {f : E → ℝ} {x₀ : E}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hf : PConvexOn p s f) (hnonneg : ∀ x ∈ s, 0 ≤ f x)
    (hx₀ : x₀ ∈ interior s) : ¬ IsStrictMaxOn f s x₀ := by
  intro hstrict
  have hzero := hf.eq_zero_of_isMaxOn_interior hp₀ hp₁ hnonneg hx₀ hstrict.isMaxOn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := r / (2 * ‖v‖)
  have hc_pos : 0 < c := div_pos hr (mul_pos two_pos hv_pos)
  let y : E := x₀ + c • v
  have hy_ne : y ≠ x₀ := by
    intro h
    have hcv : c • v = 0 := add_eq_left.mp h
    exact (smul_ne_zero hc_pos.ne' hv) hcv
  have hy_mem : y ∈ s := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x₀ = c • v := add_sub_cancel_left x₀ (c • v)
    rw [hsub, norm_smul_of_nonneg hc_pos.le]
    have hcalc : c * ‖v‖ = r / 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']
    linarith
  have hlt := isStrictMaxOn_iff.mp hstrict hy_mem hy_ne
  rw [hzero y hy_mem, hzero x₀ (interior_subset hx₀)] at hlt
  exact lt_irrefl 0 hlt

end StrictInteriorMaxRigidity

/-! ### 5. Concrete Examples and Separation Counterexamples -/

section ConcreteExamples

/-- The function $x \mapsto (x - 1)^2$ is classically convex (`ConvexOn ℝ`) on $[0, 2]$. -/
theorem convexOn_sub_one_sq_Icc :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun x : ℝ ↦ (x - 1) ^ 2) := by
  refine ⟨convex_Icc 0 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
      a * b * (x - y) ^ 2 := by
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    ring
  linarith

/-- Although convex on $[0, 2]$, $x \mapsto (x - 1)^2$ is not $(1 / 2)$-convex on $[0, 2]$ because
its value at $0 \in [0, 2]$ is $1 > 0$. -/
theorem not_pConvexOn_half_sub_one_sq_Icc :
    ¬ PConvexOn (1 / 2) (Set.Icc (0 : ℝ) 2) (fun x : ℝ ↦ (x - 1) ^ 2) := by
  intro hf
  have h := hf.apply_zero_nonpos (by norm_num) (by norm_num) ⟨le_rfl, by norm_num⟩
  norm_num at h

/-- The function $x \mapsto -x^2 / 2 - 1 / 2$ is $(1 / 2)$-convex on $[0, 1]$. -/
theorem pConvexOn_half_neg_half_sq_sub_half_Icc :
    PConvexOn (1 / 2) (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -x ^ 2 / 2 - 1 / 2) := by
  refine ⟨pConvex_Icc (by norm_num) (by norm_num) le_rfl zero_le_one,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  set u : ℝ := a ^ (1 / 2 : ℝ)
  set v : ℝ := b ^ (1 / 2 : ℝ)
  have hu₀ : 0 ≤ u := Real.rpow_nonneg ha _
  have hv₀ : 0 ≤ v := Real.rpow_nonneg hb _
  have hu_sq : u ^ 2 = a := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul ha]
    norm_num
  have hv_sq : v ^ 2 = b := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hb]
    norm_num
  have hv_eq : v = 1 - u := eq_sub_of_add_eq' hab
  have hu_one_sub : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hv_one_sub : 0 ≤ 1 - v ^ 2 := by nlinarith
  have hx_sq : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy_sq : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hxy : 0 ≤ 1 + x * y := by nlinarith [hx.1, hy.1]
  have hsum : 0 ≤ (2 * u ^ 2 * v ^ 2 * (1 + x * y) + u ^ 2 * (1 - u ^ 2) * (1 - x ^ 2) +
      v ^ 2 * (1 - v ^ 2) * (1 - y ^ 2)) / 2 := by positivity
  dsimp only [smul_eq_mul]
  rw [← hu_sq, ← hv_sq]
  have hid : u ^ 2 * (-x ^ 2 / 2 - 1 / 2) + v ^ 2 * (-y ^ 2 / 2 - 1 / 2) -
      (-(u ^ 2 * x + v ^ 2 * y) ^ 2 / 2 - 1 / 2) =
      (2 * u ^ 2 * v ^ 2 * (1 + x * y) + u ^ 2 * (1 - u ^ 2) * (1 - x ^ 2) +
        v ^ 2 * (1 - v ^ 2) * (1 - y ^ 2)) / 2 := by
    rw [hv_eq]
    ring
  linarith

/-- The function $x \mapsto -x^2 / 2 - 1 / 2$ is strictly concave and not classically convex
(`ConvexOn ℝ`) on $[0, 1]$. -/
theorem not_convexOn_neg_half_sq_sub_half_Icc :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -x ^ 2 / 2 - 1 / 2) := by
  intro hf
  have h := @hf.2 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only [smul_eq_mul] at h
  norm_num at h

/-- The Euclidean norm on the closed unit ball in $\mathbb{R}^2$ is $(1 / 2)$-convex. -/
theorem pConvexOn_half_norm_closedUnitBall_euclidean_fin_two :
    PConvexOn (1 / 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) norm :=
  pConvexOn_norm
    (pConvex_closedBall_of_zero_mem (by norm_num) (by norm_num)
      (Metric.mem_closedBall_self zero_le_one))

end ConcreteExamples

end PaperLib.Convex
