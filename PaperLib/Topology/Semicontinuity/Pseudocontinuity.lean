module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import Mathlib.Tactic.Linarith

/-!
# Pseudo-Continuous Functions, Extreme Value Attainment, and Cotrina's Berge Theorems

This module develops the topological and variational theory of upper, lower, and two-sided
pseudo-continuous real-valued functions in the sense of Morgan and Scalzo (*J. Math. Econ.* **43**
(2007), 174–183) and Cotrina (*Minimax Theory Appl.* **7** (2022), 267–282).

Unlike classical upper and lower semicontinuity, which test strict sublevel and superlevel sets
against arbitrary real thresholds $c \in \mathbb{R}$, pseudo-continuity tests strict inequalities
only against attained values $c = f(y)$ ($y \in X$). Consequently, pseudo-continuity is invariant
under arbitrary (possibly discontinuous) strictly increasing reparametrizations
$\varphi : \mathbb{R} \to \mathbb{R}$ and strictly generalizes classical semicontinuity and
continuity, while preserving Weierstrass extreme value attainment on compact sets and Berge's
maximum and minimum theorems without any Hausdorff separation assumption.

## Main declarations

- `IsUpperPseudocontinuousAt`, `IsUpperPseudocontinuousOn`, `IsUpperPseudocontinuous`,
  `IsLowerPseudocontinuousAt`, `IsLowerPseudocontinuousOn`, `IsLowerPseudocontinuous`,
  `IsPseudocontinuousAt`, `IsPseudocontinuousOn`, `IsPseudocontinuous`: pointwise, relative, and
  global upper, lower, and two-sided pseudo-continuity for `f : X → ℝ`.
- `isUpperPseudocontinuous_domRestrict_iff`, `isLowerPseudocontinuous_domRestrict_iff`,
  `isPseudocontinuous_domRestrict_iff`, `IsUpperPseudocontinuous.comp_continuous`,
  `IsLowerPseudocontinuous.comp_continuous`, `IsPseudocontinuous.comp_continuous`,
  `StrictMono.comp_isPseudocontinuous`, `isUpperPseudocontinuous_iff_isOpen_lt`,
  `isUpperPseudocontinuous_iff_isClosed_le`, `isLowerPseudocontinuous_iff_isOpen_gt`,
  `isLowerPseudocontinuous_iff_isClosed_le`: subspace restriction, continuous precomposition,
  strictly monotone postcomposition, and range-indexed level-set characterizations.
- `isPseudocontinuous_iff_exists_nhds_lt`, `isPseudocontinuousOn_iff_exists_nhdsWithin_lt`:
  Morgan--Scalzo pairwise neighborhood separation characterization of pseudo-continuity.
- `UpperSemicontinuous.isUpperPseudocontinuous`, `LowerSemicontinuous.isLowerPseudocontinuous`,
  `Continuous.isPseudocontinuous`, `morganScalzoStep`, `isPseudocontinuous_morganScalzoStep`,
  `not_upperSemicontinuousAt_morganScalzoStep_zero`, `not_upperSemicontinuous_morganScalzoStep`,
  `exists_isPseudocontinuous_not_upperSemicontinuous`: classical bridges and the Morgan--Scalzo
  discontinuous step-function strictness witness.
- `IsLowerPseudocontinuousOn.isCompact_argmin`, `IsLowerPseudocontinuousOn.exists_isMinOn`,
  `IsLowerPseudocontinuous.exists_isMinOn`, `IsUpperPseudocontinuousOn.isCompact_argmax`,
  `IsUpperPseudocontinuousOn.exists_isMaxOn`, `IsUpperPseudocontinuous.exists_isMaxOn`:
  Hausdorff-free Weierstrass extreme value attainment and compactness of extremizer sets.
- `IsCompact.biUnion_of_upperHemicontinuousOn`, `IsCompact.iUnion_of_upperHemicontinuous`:
  compactness of the image of a compact set under an upper hemicontinuous compact-valued
  correspondence without separation axioms.
- `pseudocontinuousArgmin`, `pseudocontinuousArgmax`, `convex_pseudocontinuousArgmin`,
  `convex_pseudocontinuousArgmax`, `nonempty_pseudocontinuousArgmin`,
  `isCompact_pseudocontinuousArgmin`, `upperHemicontinuousOn_pseudocontinuousArgmin`,
  `upperHemicontinuous_pseudocontinuousArgmin`, `nonempty_pseudocontinuousArgmax`,
  `isCompact_pseudocontinuousArgmax`, `upperHemicontinuousOn_pseudocontinuousArgmax`,
  `upperHemicontinuous_pseudocontinuousArgmax`: Cotrina's pseudo-continuous Berge minimum and
  maximum theorems (and concrete discontinuous step-function instantiations).

## References

* Carlos Calderón, John Cotrina, *Remarks on projected solutions for generalized Nash games*,
  arXiv:2307.13171 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Set Topology

/-! ### 1. Definitions and fundamental calculus of pseudo-continuity -/

section PseudocontinuityDefs
variable {X : Type*} [TopologicalSpace X]

/-- A function `f : X → ℝ` is **upper pseudo-continuous at `x`** if for every `y : X` with
`f x < f y`, the strict inequality `f x' < f y` holds eventually for `x'` in `𝓝 x`. -/
def IsUpperPseudocontinuousAt (f : X → ℝ) (x : X) : Prop :=
  ∀ y : X, f x < f y → ∀ᶠ x' in 𝓝 x, f x' < f y

/-- A function `f : X → ℝ` is **upper pseudo-continuous on `s`** if for all `x ∈ s` and `y ∈ s`
with `f x < f y`, the strict inequality `f x' < f y` holds eventually for `x'` in `𝓝[s] x`. -/
def IsUpperPseudocontinuousOn (f : X → ℝ) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∀ᶠ x' in 𝓝[s] x, f x' < f y

/-- A function `f : X → ℝ` is **upper pseudo-continuous** if for all `x, y : X` with `f x < f y`,
the strict inequality `f x' < f y` holds eventually for `x'` in `𝓝 x`. -/
def IsUpperPseudocontinuous (f : X → ℝ) : Prop :=
  ∀ x y : X, f x < f y → ∀ᶠ x' in 𝓝 x, f x' < f y

/-- A function `f : X → ℝ` is **lower pseudo-continuous at `x`** if `z ↦ -f z` is upper
pseudo-continuous at `x`. -/
def IsLowerPseudocontinuousAt (f : X → ℝ) (x : X) : Prop :=
  IsUpperPseudocontinuousAt (fun z ↦ -f z) x

/-- A function `f : X → ℝ` is **lower pseudo-continuous on `s`** if `z ↦ -f z` is upper
pseudo-continuous on `s`. -/
def IsLowerPseudocontinuousOn (f : X → ℝ) (s : Set X) : Prop :=
  IsUpperPseudocontinuousOn (fun z ↦ -f z) s

/-- A function `f : X → ℝ` is **lower pseudo-continuous** if `z ↦ -f z` is upper
pseudo-continuous. -/
def IsLowerPseudocontinuous (f : X → ℝ) : Prop :=
  IsUpperPseudocontinuous (fun z ↦ -f z)

/-- A function `f : X → ℝ` is **pseudo-continuous at `x`** if it is both lower and upper
pseudo-continuous at `x`. -/
def IsPseudocontinuousAt (f : X → ℝ) (x : X) : Prop :=
  IsLowerPseudocontinuousAt f x ∧ IsUpperPseudocontinuousAt f x

/-- A function `f : X → ℝ` is **pseudo-continuous on `s`** if it is both lower and upper
pseudo-continuous on `s`. -/
def IsPseudocontinuousOn (f : X → ℝ) (s : Set X) : Prop :=
  IsLowerPseudocontinuousOn f s ∧ IsUpperPseudocontinuousOn f s

/-- A function `f : X → ℝ` is **pseudo-continuous** if it is both lower and upper
pseudo-continuous. -/
def IsPseudocontinuous (f : X → ℝ) : Prop :=
  IsLowerPseudocontinuous f ∧ IsUpperPseudocontinuous f

/-- Definitional unfolding of `IsUpperPseudocontinuousAt`. -/
theorem isUpperPseudocontinuousAt_def (f : X → ℝ) (x : X) :
    IsUpperPseudocontinuousAt f x = (∀ y : X, f x < f y → ∀ᶠ x' in 𝓝 x, f x' < f y) := rfl

/-- Definitional unfolding of `IsUpperPseudocontinuousOn`. -/
theorem isUpperPseudocontinuousOn_def (f : X → ℝ) (s : Set X) :
    IsUpperPseudocontinuousOn f s =
      (∀ x ∈ s, ∀ y ∈ s, f x < f y → ∀ᶠ x' in 𝓝[s] x, f x' < f y) := rfl

/-- Definitional unfolding of `IsUpperPseudocontinuous`. -/
theorem isUpperPseudocontinuous_def (f : X → ℝ) :
    IsUpperPseudocontinuous f = (∀ x y : X, f x < f y → ∀ᶠ x' in 𝓝 x, f x' < f y) := rfl

/-- Definitional unfolding of `IsLowerPseudocontinuousAt`. -/
theorem isLowerPseudocontinuousAt_def (f : X → ℝ) (x : X) :
    IsLowerPseudocontinuousAt f x = IsUpperPseudocontinuousAt (fun z ↦ -f z) x := rfl

/-- Definitional unfolding of `IsLowerPseudocontinuousOn`. -/
theorem isLowerPseudocontinuousOn_def (f : X → ℝ) (s : Set X) :
    IsLowerPseudocontinuousOn f s = IsUpperPseudocontinuousOn (fun z ↦ -f z) s := rfl

/-- Definitional unfolding of `IsLowerPseudocontinuous`. -/
theorem isLowerPseudocontinuous_def (f : X → ℝ) :
    IsLowerPseudocontinuous f = IsUpperPseudocontinuous (fun z ↦ -f z) := rfl

/-- Definitional unfolding of `IsPseudocontinuousAt`. -/
theorem isPseudocontinuousAt_def (f : X → ℝ) (x : X) :
    IsPseudocontinuousAt f x = (IsLowerPseudocontinuousAt f x ∧ IsUpperPseudocontinuousAt f x) :=
  rfl

/-- Definitional unfolding of `IsPseudocontinuousOn`. -/
theorem isPseudocontinuousOn_def (f : X → ℝ) (s : Set X) :
    IsPseudocontinuousOn f s = (IsLowerPseudocontinuousOn f s ∧ IsUpperPseudocontinuousOn f s) :=
  rfl

/-- Definitional unfolding of `IsPseudocontinuous`. -/
theorem isPseudocontinuous_def (f : X → ℝ) :
    IsPseudocontinuous f = (IsLowerPseudocontinuous f ∧ IsUpperPseudocontinuous f) := rfl

/-- Neighborhood-filter characterization of `IsUpperPseudocontinuousAt`. -/
@[simp low, grind =]
theorem isUpperPseudocontinuousAt_iff {f : X → ℝ} {x : X} :
    IsUpperPseudocontinuousAt f x ↔ ∀ y : X, f x < f y → ∀ᶠ x' in 𝓝 x, f x' < f y := Iff.rfl

/-- Relative neighborhood-filter characterization of `IsUpperPseudocontinuousOn`. -/
@[simp low, grind =]
theorem isUpperPseudocontinuousOn_iff {f : X → ℝ} {s : Set X} :
    IsUpperPseudocontinuousOn f s ↔ ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∀ᶠ x' in 𝓝[s] x, f x' < f y :=
  Iff.rfl

/-- Global neighborhood-filter characterization of `IsUpperPseudocontinuous`. -/
@[simp low, grind =]
theorem isUpperPseudocontinuous_iff {f : X → ℝ} :
    IsUpperPseudocontinuous f ↔ ∀ x y : X, f x < f y → ∀ᶠ x' in 𝓝 x, f x' < f y := Iff.rfl

/-- Direct strict-inequality characterization of `IsLowerPseudocontinuousAt`. -/
@[simp low, grind =]
theorem isLowerPseudocontinuousAt_iff {f : X → ℝ} {x : X} :
    IsLowerPseudocontinuousAt f x ↔ ∀ y : X, f y < f x → ∀ᶠ x' in 𝓝 x, f y < f x' := by
  simp only [isLowerPseudocontinuousAt_def, isUpperPseudocontinuousAt_iff, neg_lt_neg_iff]

/-- Direct strict-inequality characterization of `IsLowerPseudocontinuousOn`. -/
@[simp low, grind =]
theorem isLowerPseudocontinuousOn_iff {f : X → ℝ} {s : Set X} :
    IsLowerPseudocontinuousOn f s ↔ ∀ x ∈ s, ∀ y ∈ s, f y < f x → ∀ᶠ x' in 𝓝[s] x, f y < f x' := by
  simp only [isLowerPseudocontinuousOn_def, isUpperPseudocontinuousOn_iff, neg_lt_neg_iff]

/-- Direct strict-inequality characterization of `IsLowerPseudocontinuous`. -/
@[simp low, grind =]
theorem isLowerPseudocontinuous_iff {f : X → ℝ} :
    IsLowerPseudocontinuous f ↔ ∀ x y : X, f y < f x → ∀ᶠ x' in 𝓝 x, f y < f x' := by
  simp only [isLowerPseudocontinuous_def, isUpperPseudocontinuous_iff, neg_lt_neg_iff]

/-- Conjunctive characterization of `IsPseudocontinuousAt`. -/
@[simp low, grind =]
theorem isPseudocontinuousAt_iff {f : X → ℝ} {x : X} :
    IsPseudocontinuousAt f x ↔ IsLowerPseudocontinuousAt f x ∧ IsUpperPseudocontinuousAt f x :=
  Iff.rfl

/-- Conjunctive characterization of `IsPseudocontinuousOn`. -/
@[simp low, grind =]
theorem isPseudocontinuousOn_iff {f : X → ℝ} {s : Set X} :
    IsPseudocontinuousOn f s ↔ IsLowerPseudocontinuousOn f s ∧ IsUpperPseudocontinuousOn f s :=
  Iff.rfl

/-- Conjunctive characterization of `IsPseudocontinuous`. -/
@[simp low, grind =]
theorem isPseudocontinuous_iff {f : X → ℝ} :
    IsPseudocontinuous f ↔ IsLowerPseudocontinuous f ∧ IsUpperPseudocontinuous f := Iff.rfl

/-- Global upper pseudo-continuity is equivalent to upper pseudo-continuity at every point. -/
theorem isUpperPseudocontinuous_iff_forall {f : X → ℝ} :
    IsUpperPseudocontinuous f ↔ ∀ x : X, IsUpperPseudocontinuousAt f x := Iff.rfl

/-- Global lower pseudo-continuity is equivalent to lower pseudo-continuity at every point. -/
theorem isLowerPseudocontinuous_iff_forall {f : X → ℝ} :
    IsLowerPseudocontinuous f ↔ ∀ x : X, IsLowerPseudocontinuousAt f x := Iff.rfl

/-- Global pseudo-continuity is equivalent to pseudo-continuity at every point. -/
theorem isPseudocontinuous_iff_forall {f : X → ℝ} :
    IsPseudocontinuous f ↔ ∀ x : X, IsPseudocontinuousAt f x := forall_and.symm

/-- Global upper pseudo-continuity implies upper pseudo-continuity at every point `x`. -/
theorem IsUpperPseudocontinuous.isUpperPseudocontinuousAt {f : X → ℝ}
    (hf : IsUpperPseudocontinuous f) (x : X) : IsUpperPseudocontinuousAt f x := hf x

/-- Global lower pseudo-continuity implies lower pseudo-continuity at every point `x`. -/
theorem IsLowerPseudocontinuous.isLowerPseudocontinuousAt {f : X → ℝ}
    (hf : IsLowerPseudocontinuous f) (x : X) : IsLowerPseudocontinuousAt f x := hf x

/-- Global pseudo-continuity implies pseudo-continuity at every point `x`. -/
theorem IsPseudocontinuous.isPseudocontinuousAt {f : X → ℝ}
    (hf : IsPseudocontinuous f) (x : X) : IsPseudocontinuousAt f x := ⟨hf.1 x, hf.2 x⟩

/-- Global upper pseudo-continuity implies relative upper pseudo-continuity on any subset `s`. -/
theorem IsUpperPseudocontinuous.isUpperPseudocontinuousOn {f : X → ℝ}
    (hf : IsUpperPseudocontinuous f) (s : Set X) : IsUpperPseudocontinuousOn f s :=
  fun x _ y _ hxy ↦ (hf x y hxy).filter_mono nhdsWithin_le_nhds

/-- Global lower pseudo-continuity implies relative lower pseudo-continuity on any subset `s`. -/
theorem IsLowerPseudocontinuous.isLowerPseudocontinuousOn {f : X → ℝ}
    (hf : IsLowerPseudocontinuous f) (s : Set X) : IsLowerPseudocontinuousOn f s :=
  IsUpperPseudocontinuous.isUpperPseudocontinuousOn hf s

/-- Global pseudo-continuity implies relative pseudo-continuity on any subset `s`. -/
theorem IsPseudocontinuous.isPseudocontinuousOn {f : X → ℝ}
    (hf : IsPseudocontinuous f) (s : Set X) : IsPseudocontinuousOn f s :=
  ⟨hf.1.isLowerPseudocontinuousOn s, hf.2.isUpperPseudocontinuousOn s⟩

/-- Upper pseudo-continuity on `Set.univ` is equivalent to global upper pseudo-continuity. -/
@[simp] theorem isUpperPseudocontinuousOn_univ_iff {f : X → ℝ} :
    IsUpperPseudocontinuousOn f Set.univ ↔ IsUpperPseudocontinuous f := by
  simp only [isUpperPseudocontinuousOn_iff, isUpperPseudocontinuous_iff, mem_univ, nhdsWithin_univ,
    forall_const]

/-- Lower pseudo-continuity on `Set.univ` is equivalent to global lower pseudo-continuity. -/
@[simp] theorem isLowerPseudocontinuousOn_univ_iff {f : X → ℝ} :
    IsLowerPseudocontinuousOn f Set.univ ↔ IsLowerPseudocontinuous f := by
  simp only [isLowerPseudocontinuousOn_def, isLowerPseudocontinuous_def,
    isUpperPseudocontinuousOn_univ_iff]

/-- Pseudo-continuity on `Set.univ` is equivalent to global pseudo-continuity. -/
@[simp] theorem isPseudocontinuousOn_univ_iff {f : X → ℝ} :
    IsPseudocontinuousOn f Set.univ ↔ IsPseudocontinuous f := by
  simp only [isPseudocontinuousOn_def, isPseudocontinuous_def, isLowerPseudocontinuousOn_univ_iff,
    isUpperPseudocontinuousOn_univ_iff]

/-- Global upper pseudo-continuity of `s.domRestrict f` on the subtype `↥s` is equivalent to
`IsUpperPseudocontinuousOn f s`. -/
@[simp] theorem isUpperPseudocontinuous_domRestrict_iff {f : X → ℝ} {s : Set X} :
    IsUpperPseudocontinuous (s.domRestrict f) ↔ IsUpperPseudocontinuousOn f s := by
  rw [isUpperPseudocontinuous_iff, isUpperPseudocontinuousOn_iff, SetCoe.forall]
  refine forall₂_congr fun x hx ↦ ?_
  rw [SetCoe.forall]
  refine forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  simp only [nhdsWithin_eq_map_subtypeVal hx, eventually_map, domRestrict_apply]

/-- Global lower pseudo-continuity of `s.domRestrict f` on the subtype `↥s` is equivalent to
`IsLowerPseudocontinuousOn f s`. -/
@[simp] theorem isLowerPseudocontinuous_domRestrict_iff {f : X → ℝ} {s : Set X} :
    IsLowerPseudocontinuous (s.domRestrict f) ↔ IsLowerPseudocontinuousOn f s :=
  isUpperPseudocontinuous_domRestrict_iff (f := fun z ↦ -f z)

/-- Global pseudo-continuity of `s.domRestrict f` on the subtype `↥s` is equivalent to
`IsPseudocontinuousOn f s`. -/
@[simp] theorem isPseudocontinuous_domRestrict_iff {f : X → ℝ} {s : Set X} :
    IsPseudocontinuous (s.domRestrict f) ↔ IsPseudocontinuousOn f s := by
  rw [isPseudocontinuous_def, isPseudocontinuousOn_def, isLowerPseudocontinuous_domRestrict_iff,
    isUpperPseudocontinuous_domRestrict_iff]

/-- Negation exchanges upper and lower pseudo-continuity at `x`. -/
theorem isUpperPseudocontinuousAt_neg_iff {f : X → ℝ} {x : X} :
    IsUpperPseudocontinuousAt (fun z ↦ -f z) x ↔ IsLowerPseudocontinuousAt f x := Iff.rfl

/-- Negation exchanges upper and lower pseudo-continuity on `s`. -/
theorem isUpperPseudocontinuousOn_neg_iff {f : X → ℝ} {s : Set X} :
    IsUpperPseudocontinuousOn (fun z ↦ -f z) s ↔ IsLowerPseudocontinuousOn f s := Iff.rfl

/-- Negation exchanges global upper and lower pseudo-continuity. -/
theorem isUpperPseudocontinuous_neg_iff {f : X → ℝ} :
    IsUpperPseudocontinuous (fun z ↦ -f z) ↔ IsLowerPseudocontinuous f := Iff.rfl

/-- Lower pseudo-continuity of `-f` at `x` is equivalent to upper pseudo-continuity of `f` at
`x`. -/
theorem isLowerPseudocontinuousAt_neg_iff {f : X → ℝ} {x : X} :
    IsLowerPseudocontinuousAt (fun z ↦ -f z) x ↔ IsUpperPseudocontinuousAt f x := by
  simp only [isLowerPseudocontinuousAt_iff, isUpperPseudocontinuousAt_iff, neg_lt_neg_iff]

/-- Lower pseudo-continuity of `-f` on `s` is equivalent to upper pseudo-continuity of `f` on
`s`. -/
theorem isLowerPseudocontinuousOn_neg_iff {f : X → ℝ} {s : Set X} :
    IsLowerPseudocontinuousOn (fun z ↦ -f z) s ↔ IsUpperPseudocontinuousOn f s := by
  simp only [isLowerPseudocontinuousOn_iff, isUpperPseudocontinuousOn_iff, neg_lt_neg_iff]

/-- Global lower pseudo-continuity of `-f` is equivalent to global upper pseudo-continuity of
`f`. -/
theorem isLowerPseudocontinuous_neg_iff {f : X → ℝ} :
    IsLowerPseudocontinuous (fun z ↦ -f z) ↔ IsUpperPseudocontinuous f := by
  simp only [isLowerPseudocontinuous_iff, isUpperPseudocontinuous_iff, neg_lt_neg_iff]

/-- Negation preserves `IsPseudocontinuousAt`. -/
theorem isPseudocontinuousAt_neg_iff {f : X → ℝ} {x : X} :
    IsPseudocontinuousAt (fun z ↦ -f z) x ↔ IsPseudocontinuousAt f x := by
  rw [isPseudocontinuousAt_def, isPseudocontinuousAt_def, isLowerPseudocontinuousAt_neg_iff,
    isUpperPseudocontinuousAt_neg_iff, and_comm]

/-- Negation preserves `IsPseudocontinuousOn`. -/
theorem isPseudocontinuousOn_neg_iff {f : X → ℝ} {s : Set X} :
    IsPseudocontinuousOn (fun z ↦ -f z) s ↔ IsPseudocontinuousOn f s := by
  rw [isPseudocontinuousOn_def, isPseudocontinuousOn_def, isLowerPseudocontinuousOn_neg_iff,
    isUpperPseudocontinuousOn_neg_iff, and_comm]

/-- Negation preserves `IsPseudocontinuous`. -/
theorem isPseudocontinuous_neg_iff {f : X → ℝ} :
    IsPseudocontinuous (fun z ↦ -f z) ↔ IsPseudocontinuous f := by
  rw [isPseudocontinuous_def, isPseudocontinuous_def, isLowerPseudocontinuous_neg_iff,
    isUpperPseudocontinuous_neg_iff, and_comm]

/-- Negation sends `IsUpperPseudocontinuousAt` to `IsLowerPseudocontinuousAt`. -/
theorem IsUpperPseudocontinuousAt.neg {f : X → ℝ} {x : X}
    (hf : IsUpperPseudocontinuousAt f x) : IsLowerPseudocontinuousAt (fun z ↦ -f z) x :=
  isLowerPseudocontinuousAt_neg_iff.mpr hf

/-- Negation sends `IsUpperPseudocontinuousOn` to `IsLowerPseudocontinuousOn`. -/
theorem IsUpperPseudocontinuousOn.neg {f : X → ℝ} {s : Set X}
    (hf : IsUpperPseudocontinuousOn f s) : IsLowerPseudocontinuousOn (fun z ↦ -f z) s :=
  isLowerPseudocontinuousOn_neg_iff.mpr hf

/-- Negation sends `IsUpperPseudocontinuous` to `IsLowerPseudocontinuous`. -/
theorem IsUpperPseudocontinuous.neg {f : X → ℝ}
    (hf : IsUpperPseudocontinuous f) : IsLowerPseudocontinuous (fun z ↦ -f z) :=
  isLowerPseudocontinuous_neg_iff.mpr hf

/-- Negation sends `IsLowerPseudocontinuousAt` to `IsUpperPseudocontinuousAt`. -/
theorem IsLowerPseudocontinuousAt.neg {f : X → ℝ} {x : X}
    (hf : IsLowerPseudocontinuousAt f x) : IsUpperPseudocontinuousAt (fun z ↦ -f z) x := hf

/-- Negation sends `IsLowerPseudocontinuousOn` to `IsUpperPseudocontinuousOn`. -/
theorem IsLowerPseudocontinuousOn.neg {f : X → ℝ} {s : Set X}
    (hf : IsLowerPseudocontinuousOn f s) : IsUpperPseudocontinuousOn (fun z ↦ -f z) s := hf

/-- Negation sends `IsLowerPseudocontinuous` to `IsUpperPseudocontinuous`. -/
theorem IsLowerPseudocontinuous.neg {f : X → ℝ}
    (hf : IsLowerPseudocontinuous f) : IsUpperPseudocontinuous (fun z ↦ -f z) := hf

/-- Negation preserves `IsPseudocontinuousAt`. -/
theorem IsPseudocontinuousAt.neg {f : X → ℝ} {x : X}
    (hf : IsPseudocontinuousAt f x) : IsPseudocontinuousAt (fun z ↦ -f z) x :=
  isPseudocontinuousAt_neg_iff.mpr hf

/-- Negation preserves `IsPseudocontinuousOn`. -/
theorem IsPseudocontinuousOn.neg {f : X → ℝ} {s : Set X}
    (hf : IsPseudocontinuousOn f s) : IsPseudocontinuousOn (fun z ↦ -f z) s :=
  isPseudocontinuousOn_neg_iff.mpr hf

/-- Negation preserves `IsPseudocontinuous`. -/
theorem IsPseudocontinuous.neg {f : X → ℝ}
    (hf : IsPseudocontinuous f) : IsPseudocontinuous (fun z ↦ -f z) :=
  isPseudocontinuous_neg_iff.mpr hf

/-- Monotonicity of `IsUpperPseudocontinuousOn` under subset inclusion `t ⊆ s`. -/
theorem IsUpperPseudocontinuousOn.mono {f : X → ℝ} {s t : Set X}
    (hf : IsUpperPseudocontinuousOn f s) (hts : t ⊆ s) : IsUpperPseudocontinuousOn f t :=
  fun x hx y hy hxy ↦ (hf x (hts hx) y (hts hy) hxy).filter_mono (nhdsWithin_mono x hts)

/-- Monotonicity of `IsLowerPseudocontinuousOn` under subset inclusion `t ⊆ s`. -/
theorem IsLowerPseudocontinuousOn.mono {f : X → ℝ} {s t : Set X}
    (hf : IsLowerPseudocontinuousOn f s) (hts : t ⊆ s) : IsLowerPseudocontinuousOn f t :=
  IsUpperPseudocontinuousOn.mono hf hts

/-- Monotonicity of `IsPseudocontinuousOn` under subset inclusion `t ⊆ s`. -/
theorem IsPseudocontinuousOn.mono {f : X → ℝ} {s t : Set X}
    (hf : IsPseudocontinuousOn f s) (hts : t ⊆ s) : IsPseudocontinuousOn f t :=
  ⟨hf.1.mono hts, hf.2.mono hts⟩

/-- Every constant map is upper pseudo-continuous at `x`. -/
theorem isUpperPseudocontinuousAt_const {c : ℝ} {x : X} :
    IsUpperPseudocontinuousAt (fun _ : X ↦ c) x := fun _ h ↦ (lt_irrefl c h).elim

/-- Every constant map is upper pseudo-continuous on `s`. -/
theorem isUpperPseudocontinuousOn_const {c : ℝ} {s : Set X} :
    IsUpperPseudocontinuousOn (fun _ : X ↦ c) s := fun _ _ _ _ h ↦ (lt_irrefl c h).elim

/-- Every constant map is globally upper pseudo-continuous. -/
theorem isUpperPseudocontinuous_const {c : ℝ} :
    IsUpperPseudocontinuous (fun _ : X ↦ c) := fun _ _ h ↦ (lt_irrefl c h).elim

/-- Every constant map is lower pseudo-continuous at `x`. -/
theorem isLowerPseudocontinuousAt_const {c : ℝ} {x : X} :
    IsLowerPseudocontinuousAt (fun _ : X ↦ c) x := isUpperPseudocontinuousAt_const

/-- Every constant map is lower pseudo-continuous on `s`. -/
theorem isLowerPseudocontinuousOn_const {c : ℝ} {s : Set X} :
    IsLowerPseudocontinuousOn (fun _ : X ↦ c) s := isUpperPseudocontinuousOn_const

/-- Every constant map is globally lower pseudo-continuous. -/
theorem isLowerPseudocontinuous_const {c : ℝ} :
    IsLowerPseudocontinuous (fun _ : X ↦ c) := isUpperPseudocontinuous_const

/-- Every constant map is pseudo-continuous at `x`. -/
theorem isPseudocontinuousAt_const {c : ℝ} {x : X} :
    IsPseudocontinuousAt (fun _ : X ↦ c) x :=
  ⟨isLowerPseudocontinuousAt_const, isUpperPseudocontinuousAt_const⟩

/-- Every constant map is pseudo-continuous on `s`. -/
theorem isPseudocontinuousOn_const {c : ℝ} {s : Set X} :
    IsPseudocontinuousOn (fun _ : X ↦ c) s :=
  ⟨isLowerPseudocontinuousOn_const, isUpperPseudocontinuousOn_const⟩

/-- Every constant map is globally pseudo-continuous. -/
theorem isPseudocontinuous_const {c : ℝ} :
    IsPseudocontinuous (fun _ : X ↦ c) :=
  ⟨isLowerPseudocontinuous_const, isUpperPseudocontinuous_const⟩

end PseudocontinuityDefs

section CompositionAndLevelSets
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Precomposition with a map continuous at `z` preserves `IsUpperPseudocontinuousAt`. -/
theorem IsUpperPseudocontinuousAt.comp_continuousAt {f : X → ℝ} {g : Z → X} {z : Z}
    (hf : IsUpperPseudocontinuousAt f (g z)) (hg : ContinuousAt g z) :
    IsUpperPseudocontinuousAt (f ∘ g) z :=
  fun w hzw ↦ hg.eventually (hf (g w) hzw)

/-- Precomposition with a map continuous at `z` preserves `IsLowerPseudocontinuousAt`. -/
theorem IsLowerPseudocontinuousAt.comp_continuousAt {f : X → ℝ} {g : Z → X} {z : Z}
    (hf : IsLowerPseudocontinuousAt f (g z)) (hg : ContinuousAt g z) :
    IsLowerPseudocontinuousAt (f ∘ g) z :=
  IsUpperPseudocontinuousAt.comp_continuousAt (f := fun x ↦ -f x) hf hg

/-- Precomposition with a map continuous at `z` preserves `IsPseudocontinuousAt`. -/
theorem IsPseudocontinuousAt.comp_continuousAt {f : X → ℝ} {g : Z → X} {z : Z}
    (hf : IsPseudocontinuousAt f (g z)) (hg : ContinuousAt g z) :
    IsPseudocontinuousAt (f ∘ g) z :=
  ⟨hf.1.comp_continuousAt hg, hf.2.comp_continuousAt hg⟩

/-- Precomposition with a `ContinuousOn` map sending `t` into `s` preserves
`IsUpperPseudocontinuousOn`. -/
theorem IsUpperPseudocontinuousOn.comp_continuousOn {f : X → ℝ} {g : Z → X} {s : Set X}
    {t : Set Z} (hf : IsUpperPseudocontinuousOn f s) (hg : ContinuousOn g t)
    (hmaps : MapsTo g t s) : IsUpperPseudocontinuousOn (f ∘ g) t :=
  fun z₁ hz₁ z₂ hz₂ hlt ↦
    ((hg z₁ hz₁).tendsto_nhdsWithin hmaps).eventually (hf (g z₁) (hmaps hz₁) (g z₂) (hmaps hz₂) hlt)

/-- Precomposition with a `ContinuousOn` map sending `t` into `s` preserves
`IsLowerPseudocontinuousOn`. -/
theorem IsLowerPseudocontinuousOn.comp_continuousOn {f : X → ℝ} {g : Z → X} {s : Set X}
    {t : Set Z} (hf : IsLowerPseudocontinuousOn f s) (hg : ContinuousOn g t)
    (hmaps : MapsTo g t s) : IsLowerPseudocontinuousOn (f ∘ g) t :=
  IsUpperPseudocontinuousOn.comp_continuousOn (f := fun x ↦ -f x) hf hg hmaps

/-- Precomposition with a `ContinuousOn` map sending `t` into `s` preserves
`IsPseudocontinuousOn`. -/
theorem IsPseudocontinuousOn.comp_continuousOn {f : X → ℝ} {g : Z → X} {s : Set X}
    {t : Set Z} (hf : IsPseudocontinuousOn f s) (hg : ContinuousOn g t)
    (hmaps : MapsTo g t s) : IsPseudocontinuousOn (f ∘ g) t :=
  ⟨hf.1.comp_continuousOn hg hmaps, hf.2.comp_continuousOn hg hmaps⟩

/-- Precomposition with a continuous map preserves `IsUpperPseudocontinuous`. -/
theorem IsUpperPseudocontinuous.comp_continuous {f : X → ℝ} {g : Z → X}
    (hf : IsUpperPseudocontinuous f) (hg : Continuous g) :
    IsUpperPseudocontinuous (f ∘ g) :=
  fun z ↦ (hf.isUpperPseudocontinuousAt (g z)).comp_continuousAt hg.continuousAt

/-- Precomposition with a continuous map preserves `IsLowerPseudocontinuous`. -/
theorem IsLowerPseudocontinuous.comp_continuous {f : X → ℝ} {g : Z → X}
    (hf : IsLowerPseudocontinuous f) (hg : Continuous g) :
    IsLowerPseudocontinuous (f ∘ g) :=
  IsUpperPseudocontinuous.comp_continuous (f := fun x ↦ -f x) hf hg

/-- Precomposition with a continuous map preserves `IsPseudocontinuous`. -/
theorem IsPseudocontinuous.comp_continuous {f : X → ℝ} {g : Z → X}
    (hf : IsPseudocontinuous f) (hg : Continuous g) :
    IsPseudocontinuous (f ∘ g) :=
  ⟨hf.1.comp_continuous hg, hf.2.comp_continuous hg⟩

end CompositionAndLevelSets

section StrictMonoAndLevelSets
variable {X : Type*} [TopologicalSpace X]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsUpperPseudocontinuousAt`. -/
theorem isUpperPseudocontinuousAt_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {x : X} :
    IsUpperPseudocontinuousAt (φ ∘ f) x ↔ IsUpperPseudocontinuousAt f x := by
  simp only [isUpperPseudocontinuousAt_iff, comp_apply, hφ.lt_iff_lt]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsUpperPseudocontinuousOn`. -/
theorem isUpperPseudocontinuousOn_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {s : Set X} :
    IsUpperPseudocontinuousOn (φ ∘ f) s ↔ IsUpperPseudocontinuousOn f s := by
  simp only [isUpperPseudocontinuousOn_iff, comp_apply, hφ.lt_iff_lt]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsUpperPseudocontinuous`. -/
theorem isUpperPseudocontinuous_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ) {f : X → ℝ} :
    IsUpperPseudocontinuous (φ ∘ f) ↔ IsUpperPseudocontinuous f := by
  simp only [isUpperPseudocontinuous_iff, comp_apply, hφ.lt_iff_lt]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsLowerPseudocontinuousAt`. -/
theorem isLowerPseudocontinuousAt_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {x : X} :
    IsLowerPseudocontinuousAt (φ ∘ f) x ↔ IsLowerPseudocontinuousAt f x := by
  simp only [isLowerPseudocontinuousAt_iff, comp_apply, hφ.lt_iff_lt]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsLowerPseudocontinuousOn`. -/
theorem isLowerPseudocontinuousOn_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {s : Set X} :
    IsLowerPseudocontinuousOn (φ ∘ f) s ↔ IsLowerPseudocontinuousOn f s := by
  simp only [isLowerPseudocontinuousOn_iff, comp_apply, hφ.lt_iff_lt]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsLowerPseudocontinuous`. -/
theorem isLowerPseudocontinuous_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ) {f : X → ℝ} :
    IsLowerPseudocontinuous (φ ∘ f) ↔ IsLowerPseudocontinuous f := by
  simp only [isLowerPseudocontinuous_iff, comp_apply, hφ.lt_iff_lt]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsPseudocontinuousAt`. -/
theorem isPseudocontinuousAt_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {x : X} :
    IsPseudocontinuousAt (φ ∘ f) x ↔ IsPseudocontinuousAt f x := by
  rw [isPseudocontinuousAt_def, isPseudocontinuousAt_def,
    isLowerPseudocontinuousAt_comp_strictMono_iff hφ,
    isUpperPseudocontinuousAt_comp_strictMono_iff hφ]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsPseudocontinuousOn`. -/
theorem isPseudocontinuousOn_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {s : Set X} :
    IsPseudocontinuousOn (φ ∘ f) s ↔ IsPseudocontinuousOn f s := by
  rw [isPseudocontinuousOn_def, isPseudocontinuousOn_def,
    isLowerPseudocontinuousOn_comp_strictMono_iff hφ,
    isUpperPseudocontinuousOn_comp_strictMono_iff hφ]

/-- Postcomposition with any strictly increasing map `φ : ℝ → ℝ` preserves and reflects
`IsPseudocontinuous`. -/
theorem isPseudocontinuous_comp_strictMono_iff {φ : ℝ → ℝ} (hφ : StrictMono φ) {f : X → ℝ} :
    IsPseudocontinuous (φ ∘ f) ↔ IsPseudocontinuous f := by
  rw [isPseudocontinuous_def, isPseudocontinuous_def,
    isLowerPseudocontinuous_comp_strictMono_iff hφ,
    isUpperPseudocontinuous_comp_strictMono_iff hφ]

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsUpperPseudocontinuousAt`. -/
theorem StrictMono.comp_isUpperPseudocontinuousAt {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {x : X} (hf : IsUpperPseudocontinuousAt f x) :
    IsUpperPseudocontinuousAt (φ ∘ f) x :=
  (isUpperPseudocontinuousAt_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsUpperPseudocontinuousOn`. -/
theorem StrictMono.comp_isUpperPseudocontinuousOn {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {s : Set X} (hf : IsUpperPseudocontinuousOn f s) :
    IsUpperPseudocontinuousOn (φ ∘ f) s :=
  (isUpperPseudocontinuousOn_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsUpperPseudocontinuous`. -/
theorem StrictMono.comp_isUpperPseudocontinuous {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} (hf : IsUpperPseudocontinuous f) :
    IsUpperPseudocontinuous (φ ∘ f) :=
  (isUpperPseudocontinuous_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsLowerPseudocontinuousAt`. -/
theorem StrictMono.comp_isLowerPseudocontinuousAt {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {x : X} (hf : IsLowerPseudocontinuousAt f x) :
    IsLowerPseudocontinuousAt (φ ∘ f) x :=
  (isLowerPseudocontinuousAt_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsLowerPseudocontinuousOn`. -/
theorem StrictMono.comp_isLowerPseudocontinuousOn {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {s : Set X} (hf : IsLowerPseudocontinuousOn f s) :
    IsLowerPseudocontinuousOn (φ ∘ f) s :=
  (isLowerPseudocontinuousOn_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsLowerPseudocontinuous`. -/
theorem StrictMono.comp_isLowerPseudocontinuous {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} (hf : IsLowerPseudocontinuous f) :
    IsLowerPseudocontinuous (φ ∘ f) :=
  (isLowerPseudocontinuous_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsPseudocontinuousAt`. -/
theorem StrictMono.comp_isPseudocontinuousAt {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {x : X} (hf : IsPseudocontinuousAt f x) :
    IsPseudocontinuousAt (φ ∘ f) x :=
  (isPseudocontinuousAt_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsPseudocontinuousOn`. -/
theorem StrictMono.comp_isPseudocontinuousOn {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} {s : Set X} (hf : IsPseudocontinuousOn f s) :
    IsPseudocontinuousOn (φ ∘ f) s :=
  (isPseudocontinuousOn_comp_strictMono_iff hφ).mpr hf

/-- Postcomposition with a strictly increasing map `φ : ℝ → ℝ` preserves
`IsPseudocontinuous`. -/
theorem StrictMono.comp_isPseudocontinuous {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f : X → ℝ} (hf : IsPseudocontinuous f) :
    IsPseudocontinuous (φ ∘ f) :=
  (isPseudocontinuous_comp_strictMono_iff hφ).mpr hf

/-- A function `f : X → ℝ` is upper pseudo-continuous if and only if every range-indexed strict
sublevel set `{x : X | f x < f y}` is open. -/
theorem isUpperPseudocontinuous_iff_isOpen_lt {f : X → ℝ} :
    IsUpperPseudocontinuous f ↔ ∀ y : X, IsOpen {x : X | f x < f y} :=
  ⟨fun h y ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ h x y hx,
    fun h _ y hxy ↦ (h y).mem_nhds hxy⟩

/-- A function `f : X → ℝ` is upper pseudo-continuous if and only if every range-indexed
superlevel set `{x : X | f y ≤ f x}` is closed. -/
theorem isUpperPseudocontinuous_iff_isClosed_le {f : X → ℝ} :
    IsUpperPseudocontinuous f ↔ ∀ y : X, IsClosed {x : X | f y ≤ f x} := by
  rw [isUpperPseudocontinuous_iff_isOpen_lt]
  refine forall_congr' fun y ↦ ?_
  rw [← isOpen_compl_iff]
  have hcompl : {x : X | f y ≤ f x}ᶜ = {x : X | f x < f y} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  rw [hcompl]

/-- A function `f : X → ℝ` is lower pseudo-continuous if and only if every range-indexed strict
superlevel set `{x : X | f y < f x}` is open. -/
theorem isLowerPseudocontinuous_iff_isOpen_gt {f : X → ℝ} :
    IsLowerPseudocontinuous f ↔ ∀ y : X, IsOpen {x : X | f y < f x} := by
  rw [isLowerPseudocontinuous_def, isUpperPseudocontinuous_iff_isOpen_lt]
  simp only [neg_lt_neg_iff]

/-- A function `f : X → ℝ` is lower pseudo-continuous if and only if every range-indexed sublevel
set `{x : X | f x ≤ f y}` is closed. -/
theorem isLowerPseudocontinuous_iff_isClosed_le {f : X → ℝ} :
    IsLowerPseudocontinuous f ↔ ∀ y : X, IsClosed {x : X | f x ≤ f y} := by
  rw [isLowerPseudocontinuous_def, isUpperPseudocontinuous_iff_isClosed_le]
  simp only [neg_le_neg_iff]

end StrictMonoAndLevelSets

/-! ### 2. Morgan--Scalzo pairwise separation, classical bridges, and strictness witnesses -/

section MorganScalzoSeparation
variable {X : Type*} [TopologicalSpace X]

/-- **Morgan--Scalzo Pairwise Neighborhood Separation**: a real-valued function `f : X → ℝ` is
pseudo-continuous if and only if whenever `f x < f y`, there exist neighborhoods `U ∈ 𝓝 x` and
`V ∈ 𝓝 y` such that `f x' < f y'` for all `x' ∈ U` and `y' ∈ V`. -/
theorem isPseudocontinuous_iff_exists_nhds_lt {f : X → ℝ} :
    IsPseudocontinuous f ↔
      ∀ x y : X, f x < f y → ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ x' ∈ U, ∀ y' ∈ V, f x' < f y' := by
  refine ⟨fun ⟨hlow, hupp⟩ x y hxy ↦ ?_,
    fun h ↦ ⟨isLowerPseudocontinuous_iff.mpr fun x y hyx ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · by_cases hmid : ∃ z : X, f x < f z ∧ f z < f y
    · obtain ⟨z, hxz, hzy⟩ := hmid
      refine ⟨{x' : X | f x' < f z}, hupp x z hxz,
        {y' : X | f z < f y'}, isLowerPseudocontinuous_iff.mp hlow y z hzy,
        fun x' hx' y' hy' ↦ hx'.trans hy'⟩
    · refine ⟨{x' : X | f x' < f y}, hupp x y hxy,
        {y' : X | f x < f y'}, isLowerPseudocontinuous_iff.mp hlow y x hxy,
        fun x' hx' y' hy' ↦ ?_⟩
      have hx'le : f x' ≤ f x := not_lt.mp fun hxx' ↦ hmid ⟨x', hxx', hx'⟩
      exact hx'le.trans_lt hy'
  · obtain ⟨U, hU, V, hV, hUV⟩ := h y x hyx
    exact Filter.mem_of_superset hV fun x' hx' ↦ hUV y (mem_of_mem_nhds hU) x' hx'
  · obtain ⟨U, hU, V, hV, hUV⟩ := h x y hxy
    exact Filter.mem_of_superset hU fun x' hx' ↦ hUV x' hx' y (mem_of_mem_nhds hV)

/-- Relative Morgan--Scalzo pairwise neighborhood separation characterization of
`IsPseudocontinuousOn f s`. -/
theorem isPseudocontinuousOn_iff_exists_nhdsWithin_lt {f : X → ℝ} {s : Set X} :
    IsPseudocontinuousOn f s ↔
      ∀ x ∈ s, ∀ y ∈ s, f x < f y →
        ∃ U ∈ 𝓝[s] x, ∃ V ∈ 𝓝[s] y, ∀ x' ∈ U, ∀ y' ∈ V, f x' < f y' := by
  rw [← isPseudocontinuous_domRestrict_iff, isPseudocontinuous_iff_exists_nhds_lt]
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun h ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ ?_⟩
  · obtain ⟨U, hU, V, hV, hUV⟩ := h ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine ⟨Subtype.val '' U, ?_, Subtype.val '' V, ?_, ?_⟩
    · rw [nhdsWithin_eq_map_subtypeVal hx]
      exact Filter.image_mem_map hU
    · rw [nhdsWithin_eq_map_subtypeVal hy]
      exact Filter.image_mem_map hV
    · rintro _ ⟨x', hx'U, rfl⟩ _ ⟨y', hy'V, rfl⟩
      exact hUV x' hx'U y' hy'V
  · obtain ⟨U, hU, V, hV, hUV⟩ := h x hx y hy hxy
    refine ⟨Subtype.val ⁻¹' U, ?_, Subtype.val ⁻¹' V, ?_,
      fun x' hx' y' hy' ↦ hUV x'.val hx' y'.val hy'⟩
    · rwa [nhdsWithin_eq_map_subtypeVal hx, mem_map] at hU
    · rwa [nhdsWithin_eq_map_subtypeVal hy, mem_map] at hV

/-- Every function upper semicontinuous at `x` is upper pseudo-continuous at `x`. -/
theorem UpperSemicontinuousAt.isUpperPseudocontinuousAt {f : X → ℝ} {x : X}
    (hf : UpperSemicontinuousAt f x) : IsUpperPseudocontinuousAt f x :=
  fun y hxy ↦ hf (f y) hxy

/-- Every function upper semicontinuous on `s` is upper pseudo-continuous on `s`. -/
theorem UpperSemicontinuousOn.isUpperPseudocontinuousOn {f : X → ℝ} {s : Set X}
    (hf : UpperSemicontinuousOn f s) : IsUpperPseudocontinuousOn f s :=
  fun x hx y _ hxy ↦ hf x hx (f y) hxy

/-- Every globally upper semicontinuous function is globally upper pseudo-continuous. -/
theorem UpperSemicontinuous.isUpperPseudocontinuous {f : X → ℝ}
    (hf : UpperSemicontinuous f) : IsUpperPseudocontinuous f :=
  fun x ↦ (hf.upperSemicontinuousAt x).isUpperPseudocontinuousAt

/-- Every function lower semicontinuous at `x` is lower pseudo-continuous at `x`. -/
theorem LowerSemicontinuousAt.isLowerPseudocontinuousAt {f : X → ℝ} {x : X}
    (hf : LowerSemicontinuousAt f x) : IsLowerPseudocontinuousAt f x :=
  isLowerPseudocontinuousAt_iff.mpr fun y hyx ↦ hf (f y) hyx

/-- Every function lower semicontinuous on `s` is lower pseudo-continuous on `s`. -/
theorem LowerSemicontinuousOn.isLowerPseudocontinuousOn {f : X → ℝ} {s : Set X}
    (hf : LowerSemicontinuousOn f s) : IsLowerPseudocontinuousOn f s :=
  isLowerPseudocontinuousOn_iff.mpr fun x hx y _ hyx ↦ hf x hx (f y) hyx

/-- Every globally lower semicontinuous function is globally lower pseudo-continuous. -/
theorem LowerSemicontinuous.isLowerPseudocontinuous {f : X → ℝ}
    (hf : LowerSemicontinuous f) : IsLowerPseudocontinuous f :=
  fun x ↦ (hf.lowerSemicontinuousAt x).isLowerPseudocontinuousAt

/-- Every function continuous at `x` is pseudo-continuous at `x`. -/
theorem ContinuousAt.isPseudocontinuousAt {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) : IsPseudocontinuousAt f x :=
  ⟨hf.lowerSemicontinuousAt.isLowerPseudocontinuousAt,
    hf.upperSemicontinuousAt.isUpperPseudocontinuousAt⟩

/-- Every function continuous on `s` is pseudo-continuous on `s`. -/
theorem ContinuousOn.isPseudocontinuousOn {f : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) : IsPseudocontinuousOn f s :=
  ⟨hf.lowerSemicontinuousOn.isLowerPseudocontinuousOn,
    hf.upperSemicontinuousOn.isUpperPseudocontinuousOn⟩

/-- Every continuous real-valued function is pseudo-continuous. -/
theorem Continuous.isPseudocontinuous {f : X → ℝ}
    (hf : Continuous f) : IsPseudocontinuous f :=
  ⟨hf.lowerSemicontinuous.isLowerPseudocontinuous,
    hf.upperSemicontinuous.isUpperPseudocontinuous⟩

end MorganScalzoSeparation

section MorganScalzoWitness

/-- The **Morgan--Scalzo step function** `x ↦ if x ≤ 0 then 0 else 1 + x` on `ℝ`, which is
two-sided pseudo-continuous yet fails to be upper semicontinuous at `0`. -/
noncomputable def morganScalzoStep (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 + x

/-- Definitional unfolding of `morganScalzoStep`. -/
theorem morganScalzoStep_def (x : ℝ) : morganScalzoStep x = if x ≤ 0 then 0 else 1 + x := rfl

/-- Evaluation of `morganScalzoStep` on `(-∞, 0]`. -/
@[simp, grind =]
theorem morganScalzoStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : morganScalzoStep x = 0 := ite_eq_left hx

/-- Evaluation of `morganScalzoStep` on `(0, ∞)`. -/
@[simp, grind =]
theorem morganScalzoStep_of_pos {x : ℝ} (hx : 0 < x) : morganScalzoStep x = 1 + x :=
  ite_eq_right hx.not_ge

/-- Value of `morganScalzoStep` at `0`. -/
theorem morganScalzoStep_zero : morganScalzoStep 0 = 0 := morganScalzoStep_of_nonpos le_rfl

/-- `morganScalzoStep` is monotone on `ℝ`. -/
theorem monotone_morganScalzoStep : Monotone morganScalzoStep := by
  intro a b hab
  by_cases ha : a ≤ 0
  · by_cases hb : b ≤ 0
    · simp only [morganScalzoStep_of_nonpos ha, morganScalzoStep_of_nonpos hb, le_refl]
    · have hb_pos : 0 < b := not_le.mp hb
      simp only [morganScalzoStep_of_nonpos ha, morganScalzoStep_of_pos hb_pos]
      linarith
  · have ha_pos : 0 < a := not_le.mp ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    simp only [morganScalzoStep_of_pos ha_pos, morganScalzoStep_of_pos hb_pos]
    linarith

private lemma strictMono_morganScalzoJump :
    StrictMono (fun s : ℝ ↦ if s ≤ 0 then s else 1 + s) := by
  intro a b hab
  by_cases hb : b ≤ 0
  · have ha : a ≤ 0 := hab.le.trans hb
    simpa only [ite_eq_left ha, ite_eq_left hb] using hab
  · by_cases ha : a ≤ 0
    · simp only [ite_eq_left ha, ite_eq_right hb]
      linarith
    · simp only [ite_eq_right ha, ite_eq_right hb]
      linarith

/-- The Morgan--Scalzo step function is pseudo-continuous on `ℝ`. -/
theorem isPseudocontinuous_morganScalzoStep : IsPseudocontinuous morganScalzoStep := by
  have hEq : morganScalzoStep =
      (fun s : ℝ ↦ if s ≤ 0 then s else 1 + s) ∘ (fun x : ℝ ↦ max 0 x) := by
    ext x
    by_cases hx : x ≤ 0
    · simp only [morganScalzoStep_of_nonpos hx, comp_apply, max_eq_left hx, le_refl, ↓reduceIte]
    · have hx_pos : 0 < x := not_le.mp hx
      simp only [morganScalzoStep_of_pos hx_pos, comp_apply, max_eq_right hx_pos.le,
        ite_eq_right hx]
  rw [hEq]
  exact strictMono_morganScalzoJump.comp_isPseudocontinuous
    (continuous_const.max continuous_id).isPseudocontinuous

/-- `morganScalzoStep` fails to be upper semicontinuous at `0`. -/
theorem not_upperSemicontinuousAt_morganScalzoStep_zero :
    ¬ UpperSemicontinuousAt morganScalzoStep 0 := by
  intro h
  have hlt : ∀ᶠ x' in 𝓝 (0 : ℝ), morganScalzoStep x' < 1 / 2 :=
    h (1 / 2) (by simp only [morganScalzoStep_of_nonpos le_rfl]; norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hlt
  have hpos : 0 < ε / 2 := half_pos hε
  have hdist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact half_lt_self hε
  have hval := hball hdist
  rw [morganScalzoStep_of_pos hpos] at hval
  linarith

/-- `morganScalzoStep` is not globally upper semicontinuous on `ℝ`. -/
theorem not_upperSemicontinuous_morganScalzoStep : ¬ UpperSemicontinuous morganScalzoStep :=
  fun h ↦ not_upperSemicontinuousAt_morganScalzoStep_zero (h 0)

/-- Strict separation of pseudo-continuity from upper semicontinuity on `ℝ`: there exists a
pseudo-continuous function `ℝ → ℝ` that is not upper semicontinuous. -/
theorem exists_isPseudocontinuous_not_upperSemicontinuous :
    ∃ f : ℝ → ℝ, IsPseudocontinuous f ∧ ¬ UpperSemicontinuous f :=
  ⟨morganScalzoStep, isPseudocontinuous_morganScalzoStep,
    not_upperSemicontinuous_morganScalzoStep⟩

/-- `-morganScalzoStep` is not lower semicontinuous on `ℝ`. -/
theorem not_lowerSemicontinuous_neg_morganScalzoStep :
    ¬ LowerSemicontinuous (fun x ↦ -morganScalzoStep x) := by
  intro h
  apply not_upperSemicontinuousAt_morganScalzoStep_zero
  intro y hy
  exact (h 0 (-y) (neg_lt_neg hy)).mono fun _ hx' ↦ neg_lt_neg_iff.mp hx'

/-- Strict separation of pseudo-continuity from lower semicontinuity on `ℝ`: there exists a
pseudo-continuous function `ℝ → ℝ` that is not lower semicontinuous. -/
theorem exists_isPseudocontinuous_not_lowerSemicontinuous :
    ∃ f : ℝ → ℝ, IsPseudocontinuous f ∧ ¬ LowerSemicontinuous f :=
  ⟨fun x ↦ -morganScalzoStep x, isPseudocontinuous_morganScalzoStep.neg,
    not_lowerSemicontinuous_neg_morganScalzoStep⟩

/-- The singleton indicator `Set.indicator {0} (fun _ ↦ (1 : ℝ))` on `ℝ` is upper
pseudo-continuous. -/
theorem isUpperPseudocontinuous_indicator_singleton_zero :
    IsUpperPseudocontinuous (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ))) :=
  (isClosed_singleton.upperSemicontinuous_indicator zero_le_one).isUpperPseudocontinuous

/-- The singleton indicator `Set.indicator {0} (fun _ ↦ (1 : ℝ))` on `ℝ` is not lower
pseudo-continuous. -/
theorem not_isLowerPseudocontinuous_indicator_singleton_zero :
    ¬ IsLowerPseudocontinuous (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ))) := by
  intro h
  have h10 : Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) 1 <
      Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) 0 := by
    simp only [indicator_of_notMem (show (1 : ℝ) ∉ ({0} : Set ℝ) by norm_num),
      indicator_of_mem (mem_singleton (0 : ℝ)), zero_lt_one]
  have hev := isLowerPseudocontinuous_iff.mp h 0 1 h10
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hpos : 0 < ε / 2 := half_pos hε
  have hdist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact half_lt_self hε
  have hval := hball hdist
  simp only [indicator_of_notMem (show (1 : ℝ) ∉ ({0} : Set ℝ) by norm_num),
    indicator_of_notMem (mem_singleton_iff.not.mpr hpos.ne'), lt_self_iff_false] at hval

/-- One-sided upper pseudo-continuity is strictly weaker than two-sided pseudo-continuity on `ℝ`. -/
theorem exists_isUpperPseudocontinuous_not_isLowerPseudocontinuous :
    ∃ f : ℝ → ℝ, IsUpperPseudocontinuous f ∧ ¬ IsLowerPseudocontinuous f :=
  ⟨Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)),
    isUpperPseudocontinuous_indicator_singleton_zero,
    not_isLowerPseudocontinuous_indicator_singleton_zero⟩

end MorganScalzoWitness

/-! ### 3. Weierstrass extreme value attainment and compact correspondence images -/

section WeierstrassExtrema
variable {X : Type*} [TopologicalSpace X]

/-- Without any separation hypothesis on `X`, if `f : X → ℝ` is lower pseudo-continuous on a
compact subset `K ⊆ X`, then the set of minimizers `{x ∈ K | ∀ w ∈ K, f x ≤ f w}` is compact. -/
theorem IsLowerPseudocontinuousOn.isCompact_argmin {f : X → ℝ} {K : Set X}
    (hf : IsLowerPseudocontinuousOn f K) (hK : IsCompact K) :
    IsCompact {x ∈ K | ∀ w ∈ K, f x ≤ f w} := by
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg : IsLowerPseudocontinuous (K.domRestrict f) :=
    isLowerPseudocontinuous_domRestrict_iff.mpr hf
  have hclosed : IsClosed {x : K | ∀ w : K, K.domRestrict f x ≤ K.domRestrict f w} := by
    have hEq : {x : K | ∀ w : K, K.domRestrict f x ≤ K.domRestrict f w} =
        ⋂ w : K, {x : K | K.domRestrict f x ≤ K.domRestrict f w} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
    rw [hEq]
    exact isClosed_iInter (isLowerPseudocontinuous_iff_isClosed_le.mp hg)
  have himg : Subtype.val '' {x : K | ∀ w : K, K.domRestrict f x ≤ K.domRestrict f w} =
      {x ∈ K | ∀ w ∈ K, f x ≤ f w} := by
    ext x
    constructor
    · rintro ⟨⟨x', hx'K⟩, hx'le, rfl⟩
      exact ⟨hx'K, fun w hwK ↦ hx'le ⟨w, hwK⟩⟩
    · rintro ⟨hxK, hxle⟩
      exact ⟨⟨x, hxK⟩, fun w ↦ hxle w.val w.property, rfl⟩
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtypeVal

/-- Global specialization of `IsLowerPseudocontinuousOn.isCompact_argmin`. -/
theorem IsLowerPseudocontinuous.isCompact_argmin {f : X → ℝ} {K : Set X}
    (hf : IsLowerPseudocontinuous f) (hK : IsCompact K) :
    IsCompact {x ∈ K | ∀ w ∈ K, f x ≤ f w} :=
  (hf.isLowerPseudocontinuousOn K).isCompact_argmin hK

/-- **Pseudo-Continuous Weierstrass Minimum Theorem**: without any Hausdorff assumption on `X`,
every real-valued function lower pseudo-continuous on a nonempty compact subset `K ⊆ X` attains its
minimum on `K`. -/
theorem IsLowerPseudocontinuousOn.exists_isMinOn {f : X → ℝ} {K : Set X}
    (hf : IsLowerPseudocontinuousOn f K) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ x ∈ K, IsMinOn f K x := by
  classical
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg : IsLowerPseudocontinuous (K.domRestrict f) :=
    isLowerPseudocontinuous_domRestrict_iff.mpr hf
  let F : K → Set K := fun w ↦ {x : K | K.domRestrict f x ≤ K.domRestrict f w}
  have hFc : ∀ w : K, IsClosed (F w) := isLowerPseudocontinuous_iff_isClosed_le.mp hg
  have hne : (⋂ w : K, F w).Nonempty := by
    by_contra hemp
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed F hFc
      (Set.disjoint_left.mpr fun x _ hx ↦ hemp ⟨x, hx⟩)
    rcases t.eq_empty_or_nonempty with rfl | htne
    · obtain ⟨x₀, hx₀K⟩ := hKne
      exact Set.disjoint_left.mp ht (mem_univ (⟨x₀, hx₀K⟩ : K)) (by simp)
    · obtain ⟨w₀, _, hw₀min⟩ := Finset.exists_min_image t (K.domRestrict f) htne
      exact Set.disjoint_left.mp ht (mem_univ w₀) (mem_iInter₂.mpr fun w hwt ↦ hw₀min w hwt)
  obtain ⟨⟨x, hxK⟩, hx⟩ := hne
  exact ⟨x, hxK, isMinOn_iff.mpr fun w hwK ↦ mem_iInter.mp hx ⟨w, hwK⟩⟩

/-- Global specialization of `IsLowerPseudocontinuousOn.exists_isMinOn`. -/
theorem IsLowerPseudocontinuous.exists_isMinOn {f : X → ℝ} {K : Set X}
    (hf : IsLowerPseudocontinuous f) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ x ∈ K, IsMinOn f K x :=
  (hf.isLowerPseudocontinuousOn K).exists_isMinOn hK hKne

/-- Without any separation hypothesis on `X`, if `f : X → ℝ` is upper pseudo-continuous on a
compact subset `K ⊆ X`, then the set of maximizers `{x ∈ K | ∀ w ∈ K, f w ≤ f x}` is compact. -/
theorem IsUpperPseudocontinuousOn.isCompact_argmax {f : X → ℝ} {K : Set X}
    (hf : IsUpperPseudocontinuousOn f K) (hK : IsCompact K) :
    IsCompact {x ∈ K | ∀ w ∈ K, f w ≤ f x} := by
  simpa only [neg_le_neg_iff] using hf.neg.isCompact_argmin hK

/-- Global specialization of `IsUpperPseudocontinuousOn.isCompact_argmax`. -/
theorem IsUpperPseudocontinuous.isCompact_argmax {f : X → ℝ} {K : Set X}
    (hf : IsUpperPseudocontinuous f) (hK : IsCompact K) :
    IsCompact {x ∈ K | ∀ w ∈ K, f w ≤ f x} :=
  (hf.isUpperPseudocontinuousOn K).isCompact_argmax hK

/-- **Pseudo-Continuous Weierstrass Maximum Theorem**: without any Hausdorff assumption on `X`,
every real-valued function upper pseudo-continuous on a nonempty compact subset `K ⊆ X` attains its
maximum on `K`. -/
theorem IsUpperPseudocontinuousOn.exists_isMaxOn {f : X → ℝ} {K : Set X}
    (hf : IsUpperPseudocontinuousOn f K) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ x ∈ K, IsMaxOn f K x := by
  obtain ⟨x, hxK, hmin⟩ := hf.neg.exists_isMinOn hK hKne
  exact ⟨x, hxK, isMaxOn_iff.mpr fun w hwK ↦ neg_le_neg_iff.mp (isMinOn_iff.mp hmin w hwK)⟩

/-- Global specialization of `IsUpperPseudocontinuousOn.exists_isMaxOn`. -/
theorem IsUpperPseudocontinuous.exists_isMaxOn {f : X → ℝ} {K : Set X}
    (hf : IsUpperPseudocontinuous f) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ x ∈ K, IsMaxOn f K x :=
  (hf.isUpperPseudocontinuousOn K).exists_isMaxOn hK hKne

end WeierstrassExtrema

section CompactCorrespondenceImage
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Without any separation hypothesis on `X` or `Y`, the image `⋃ x ∈ s, T x` of a compact set
`s ⊆ X` under a correspondence `T : X → Set Y` that is upper hemicontinuous on `s` with compact
values on `s` is compact in `Y`. -/
theorem IsCompact.biUnion_of_upperHemicontinuousOn {s : Set X} {T : X → Set Y}
    (hs : IsCompact s) (hTu : UpperHemicontinuousOn T s) (hTc : ∀ x ∈ s, IsCompact (T x)) :
    IsCompact (⋃ x ∈ s, T x) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
  have hstep : ∀ p : s, ∃ F : Finset ι, ∃ V : Set X,
      IsOpen V ∧ p.val ∈ V ∧ ∀ x' ∈ V ∩ s, T x' ⊆ ⋃ i ∈ F, U i := by
    rintro ⟨x, hx⟩
    have hTx : T x ⊆ ⋃ i, U i := (subset_biUnion_of_mem hx).trans hcov
    obtain ⟨F, hF⟩ := (hTc x hx).elim_finite_subcover U hUo hTx
    have hWo : IsOpen (⋃ i ∈ F, U i) := isOpen_biUnion fun i _ ↦ hUo i
    have hev := hTu.forall_isOpen x hx (⋃ i ∈ F, U i) hWo hF
    obtain ⟨V, hVo, hxV, hVs⟩ := mem_nhdsWithin.mp hev
    exact ⟨F, V, hVo, hxV, hVs⟩
  choose F V hVo hxV hVs using hstep
  have hscov : s ⊆ ⋃ p : s, V p := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨G, hG⟩ := hs.elim_finite_subcover V hVo hscov
  refine ⟨G.biUnion F, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hyTx⟩ := mem_iUnion₂.mp hy
  obtain ⟨p, hpG, hxVp⟩ := mem_iUnion₂.mp (hG hx)
  obtain ⟨i, hiF, hyU⟩ := mem_iUnion₂.mp (hVs p x ⟨hxVp, hx⟩ hyTx)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨p, hpG, hiF⟩, hyU⟩

/-- Global specialization of `IsCompact.biUnion_of_upperHemicontinuousOn`: on a compact space `X`,
if `T : X → Set Y` is upper hemicontinuous with compact values, then `⋃ x, T x` is compact. -/
theorem IsCompact.iUnion_of_upperHemicontinuous [CompactSpace X] {T : X → Set Y}
    (hTu : UpperHemicontinuous T) (hTc : ∀ x, IsCompact (T x)) :
    IsCompact (⋃ x, T x) := by
  simpa only [biUnion_univ] using isCompact_univ.biUnion_of_upperHemicontinuousOn
    (hTu.upperHemicontinuousOn univ) (fun x _ ↦ hTc x)

end CompactCorrespondenceImage

/-! ### 4. Cotrina's pseudo-continuous Berge minimum and maximum theorems -/

section ParametricExtremizers
variable {X Y : Type*}

/-- The **parametric minimizer correspondence** `x ↦ {y ∈ T x | ∀ w ∈ T x, f (x, y) ≤ f (x, w)}`
for a feasible correspondence `T : X → Set Y` and objective `f : X × Y → ℝ`. -/
def pseudocontinuousArgmin (T : X → Set Y) (f : X × Y → ℝ) (x : X) : Set Y :=
  {y ∈ T x | ∀ w ∈ T x, f (x, y) ≤ f (x, w)}

/-- The **parametric maximizer correspondence** `x ↦ {y ∈ T x | ∀ w ∈ T x, f (x, w) ≤ f (x, y)}`
for a feasible correspondence `T : X → Set Y` and objective `f : X × Y → ℝ`. -/
def pseudocontinuousArgmax (T : X → Set Y) (f : X × Y → ℝ) (x : X) : Set Y :=
  {y ∈ T x | ∀ w ∈ T x, f (x, w) ≤ f (x, y)}

/-- Definitional unfolding of `pseudocontinuousArgmin`. -/
theorem pseudocontinuousArgmin_def (T : X → Set Y) (f : X × Y → ℝ) (x : X) :
    pseudocontinuousArgmin T f x = {y ∈ T x | ∀ w ∈ T x, f (x, y) ≤ f (x, w)} := rfl

/-- Definitional unfolding of `pseudocontinuousArgmax`. -/
theorem pseudocontinuousArgmax_def (T : X → Set Y) (f : X × Y → ℝ) (x : X) :
    pseudocontinuousArgmax T f x = {y ∈ T x | ∀ w ∈ T x, f (x, w) ≤ f (x, y)} := rfl

/-- Membership characterization for `pseudocontinuousArgmin`. -/
@[simp, grind =]
theorem mem_pseudocontinuousArgmin_iff {T : X → Set Y} {f : X × Y → ℝ} {x : X} {y : Y} :
    y ∈ pseudocontinuousArgmin T f x ↔ y ∈ T x ∧ ∀ w ∈ T x, f (x, y) ≤ f (x, w) := Iff.rfl

/-- Membership characterization for `pseudocontinuousArgmax`. -/
@[simp, grind =]
theorem mem_pseudocontinuousArgmax_iff {T : X → Set Y} {f : X × Y → ℝ} {x : X} {y : Y} :
    y ∈ pseudocontinuousArgmax T f x ↔ y ∈ T x ∧ ∀ w ∈ T x, f (x, w) ≤ f (x, y) := Iff.rfl

/-- Every parametric minimizer at `x` lies in the feasible set `T x`. -/
theorem pseudocontinuousArgmin_subset (T : X → Set Y) (f : X × Y → ℝ) (x : X) :
    pseudocontinuousArgmin T f x ⊆ T x := fun _ hy ↦ hy.1

/-- Every parametric maximizer at `x` lies in the feasible set `T x`. -/
theorem pseudocontinuousArgmax_subset (T : X → Set Y) (f : X × Y → ℝ) (x : X) :
    pseudocontinuousArgmax T f x ⊆ T x := fun _ hy ↦ hy.1

/-- Negation duality between `pseudocontinuousArgmax` and `pseudocontinuousArgmin`. -/
theorem pseudocontinuousArgmax_eq_pseudocontinuousArgmin_neg (T : X → Set Y) (f : X × Y → ℝ) :
    pseudocontinuousArgmax T f = pseudocontinuousArgmin T (fun p ↦ -f p) := by
  ext x y
  simp only [mem_pseudocontinuousArgmax_iff, mem_pseudocontinuousArgmin_iff, neg_le_neg_iff]

/-- Pointwise negation duality between `pseudocontinuousArgmax` and `pseudocontinuousArgmin`. -/
theorem pseudocontinuousArgmax_apply_eq_pseudocontinuousArgmin_neg
    (T : X → Set Y) (f : X × Y → ℝ) (x : X) :
    pseudocontinuousArgmax T f x = pseudocontinuousArgmin T (fun p ↦ -f p) x :=
  congr_fun (pseudocontinuousArgmax_eq_pseudocontinuousArgmin_neg T f) x

end ParametricExtremizers

section ConvexityOfExtremizers
variable {𝕜 X Y : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid Y] [SMul 𝕜 Y]

/-- If the slice `y ↦ f (x, y)` is `𝕜`-quasiconvex on `T x`, then `pseudocontinuousArgmin T f x`
is `𝕜`-convex. -/
theorem convex_pseudocontinuousArgmin {T : X → Set Y} {f : X × Y → ℝ} {x : X}
    (hf : QuasiconvexOn 𝕜 (T x) (fun y ↦ f (x, y))) :
    Convex 𝕜 (pseudocontinuousArgmin T f x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨hf.convex hy₁.1 hy₂.1 ha hb hab, fun w hw ↦ ?_⟩
  exact (hf (f (x, w)) ⟨hy₁.1, hy₁.2 w hw⟩ ⟨hy₂.1, hy₂.2 w hw⟩ ha hb hab).2

/-- If the slice `y ↦ f (x, y)` is `𝕜`-quasiconcave on `T x`, then `pseudocontinuousArgmax T f x`
is `𝕜`-convex. -/
theorem convex_pseudocontinuousArgmax {T : X → Set Y} {f : X × Y → ℝ} {x : X}
    (hf : QuasiconcaveOn 𝕜 (T x) (fun y ↦ f (x, y))) :
    Convex 𝕜 (pseudocontinuousArgmax T f x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨hf.convex hy₁.1 hy₂.1 ha hb hab, fun w hw ↦ ?_⟩
  exact (hf (f (x, w)) ⟨hy₁.1, hy₁.2 w hw⟩ ⟨hy₂.1, hy₂.2 w hw⟩ ha hb hab).2

end ConvexityOfExtremizers

section FiberwiseCotrina
variable {X Y : Type*} [TopologicalSpace Y]

/-- Fiberwise compactness of `pseudocontinuousArgmin T f x` when `T x` is compact and the slice
`y ↦ f (x, y)` is lower pseudo-continuous on `T x`. -/
theorem IsLowerPseudocontinuousOn.isCompact_pseudocontinuousArgmin {T : X → Set Y}
    {f : X × Y → ℝ} {x : X}
    (hf : IsLowerPseudocontinuousOn (fun y ↦ f (x, y)) (T x)) (hTc : IsCompact (T x)) :
    IsCompact (pseudocontinuousArgmin T f x) :=
  hf.isCompact_argmin hTc

/-- Fiberwise nonemptiness of `pseudocontinuousArgmin T f x` when `T x` is nonempty and compact and
the slice `y ↦ f (x, y)` is lower pseudo-continuous on `T x`. -/
theorem IsLowerPseudocontinuousOn.nonempty_pseudocontinuousArgmin {T : X → Set Y}
    {f : X × Y → ℝ} {x : X}
    (hf : IsLowerPseudocontinuousOn (fun y ↦ f (x, y)) (T x)) (hTc : IsCompact (T x))
    (hTn : (T x).Nonempty) : (pseudocontinuousArgmin T f x).Nonempty := by
  obtain ⟨y, hyT, hymin⟩ := hf.exists_isMinOn hTc hTn
  exact ⟨y, hyT, isMinOn_iff.mp hymin⟩

/-- Fiberwise compactness of `pseudocontinuousArgmax T f x` when `T x` is compact and the slice
`y ↦ f (x, y)` is upper pseudo-continuous on `T x`. -/
theorem IsUpperPseudocontinuousOn.isCompact_pseudocontinuousArgmax {T : X → Set Y}
    {f : X × Y → ℝ} {x : X}
    (hf : IsUpperPseudocontinuousOn (fun y ↦ f (x, y)) (T x)) (hTc : IsCompact (T x)) :
    IsCompact (pseudocontinuousArgmax T f x) :=
  hf.isCompact_argmax hTc

/-- Fiberwise nonemptiness of `pseudocontinuousArgmax T f x` when `T x` is nonempty and compact and
the slice `y ↦ f (x, y)` is upper pseudo-continuous on `T x`. -/
theorem IsUpperPseudocontinuousOn.nonempty_pseudocontinuousArgmax {T : X → Set Y}
    {f : X × Y → ℝ} {x : X}
    (hf : IsUpperPseudocontinuousOn (fun y ↦ f (x, y)) (T x)) (hTc : IsCompact (T x))
    (hTn : (T x).Nonempty) : (pseudocontinuousArgmax T f x).Nonempty := by
  obtain ⟨y, hyT, hymax⟩ := hf.exists_isMaxOn hTc hTn
  exact ⟨y, hyT, isMaxOn_iff.mp hymax⟩

end FiberwiseCotrina

section CotrinaBerge
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Fiberwise compactness of `pseudocontinuousArgmin T f x` when `f` is globally lower
pseudo-continuous and `T x` is compact. -/
theorem IsLowerPseudocontinuous.isCompact_pseudocontinuousArgmin {T : X → Set Y}
    {f : X × Y → ℝ} {x : X} (hf : IsLowerPseudocontinuous f) (hTc : IsCompact (T x)) :
    IsCompact (pseudocontinuousArgmin T f x) :=
  ((hf.comp_continuous (Continuous.prodMk_right x)).isLowerPseudocontinuousOn
    (T x)).isCompact_pseudocontinuousArgmin hTc

/-- Fiberwise nonemptiness of `pseudocontinuousArgmin T f x` when `f` is globally lower
pseudo-continuous and `T x` is nonempty and compact. -/
theorem IsLowerPseudocontinuous.nonempty_pseudocontinuousArgmin {T : X → Set Y}
    {f : X × Y → ℝ} {x : X} (hf : IsLowerPseudocontinuous f) (hTc : IsCompact (T x))
    (hTn : (T x).Nonempty) : (pseudocontinuousArgmin T f x).Nonempty :=
  ((hf.comp_continuous (Continuous.prodMk_right x)).isLowerPseudocontinuousOn
    (T x)).nonempty_pseudocontinuousArgmin hTc hTn

/-- Fiberwise compactness of `pseudocontinuousArgmax T f x` when `f` is globally upper
pseudo-continuous and `T x` is compact. -/
theorem IsUpperPseudocontinuous.isCompact_pseudocontinuousArgmax {T : X → Set Y}
    {f : X × Y → ℝ} {x : X} (hf : IsUpperPseudocontinuous f) (hTc : IsCompact (T x)) :
    IsCompact (pseudocontinuousArgmax T f x) :=
  ((hf.comp_continuous (Continuous.prodMk_right x)).isUpperPseudocontinuousOn
    (T x)).isCompact_pseudocontinuousArgmax hTc

/-- Fiberwise nonemptiness of `pseudocontinuousArgmax T f x` when `f` is globally upper
pseudo-continuous and `T x` is nonempty and compact. -/
theorem IsUpperPseudocontinuous.nonempty_pseudocontinuousArgmax {T : X → Set Y}
    {f : X × Y → ℝ} {x : X} (hf : IsUpperPseudocontinuous f) (hTc : IsCompact (T x))
    (hTn : (T x).Nonempty) : (pseudocontinuousArgmax T f x).Nonempty :=
  ((hf.comp_continuous (Continuous.prodMk_right x)).isUpperPseudocontinuousOn
    (T x)).nonempty_pseudocontinuousArgmax hTc hTn

/-- Without any separation hypothesis on `X` or `Y`, if `f : X × Y → ℝ` is pseudo-continuous and
`T : X → Set Y` has nonempty compact values, then `pseudocontinuousArgmin T f x` is nonempty for
every `x : X`. -/
theorem nonempty_pseudocontinuousArgmin {T : X → Set Y} {f : X × Y → ℝ}
    (hf : IsPseudocontinuous f) (hTc : ∀ x, IsCompact (T x)) (hTn : ∀ x, (T x).Nonempty) :
    ∀ x, (pseudocontinuousArgmin T f x).Nonempty :=
  fun x ↦ hf.1.nonempty_pseudocontinuousArgmin (hTc x) (hTn x)

/-- Without any separation hypothesis on `X` or `Y`, if `f : X × Y → ℝ` is pseudo-continuous and
`T : X → Set Y` has compact values, then `pseudocontinuousArgmin T f x` is compact for every
`x : X`. -/
theorem isCompact_pseudocontinuousArgmin {T : X → Set Y} {f : X × Y → ℝ}
    (hf : IsPseudocontinuous f) (hTc : ∀ x, IsCompact (T x)) :
    ∀ x, IsCompact (pseudocontinuousArgmin T f x) :=
  fun x ↦ hf.1.isCompact_pseudocontinuousArgmin (hTc x)

/-- **Cotrina's Relative Pseudo-Continuous Berge Minimum Theorem**: without any Hausdorff
assumption on `X` or `Y`, if `f : X × Y → ℝ` is pseudo-continuous on `s ×ˢ u`, `T : X → Set Y`
satisfies `T x ⊆ u` and `IsCompact (T x)` for every `x ∈ s`, and `T` is both upper and lower
hemicontinuous on `s`, then `pseudocontinuousArgmin T f` is upper hemicontinuous on `s`. -/
theorem IsPseudocontinuousOn.upperHemicontinuousOn_pseudocontinuousArgmin
    {T : X → Set Y} {f : X × Y → ℝ} {s : Set X} {u : Set Y}
    (hf : IsPseudocontinuousOn f (s ×ˢ u)) (hsub : ∀ x ∈ s, T x ⊆ u)
    (hTu : UpperHemicontinuousOn T s) (hTl : LowerHemicontinuousOn T s)
    (hTc : ∀ x ∈ s, IsCompact (T x)) :
    UpperHemicontinuousOn (pseudocontinuousArgmin T f) s := by
  classical
  refine UpperHemicontinuousOn.of_forall_isOpen fun x₀ hx₀ G hGo hMG ↦ ?_
  let K₀ : Set Y := T x₀ ∩ Gᶜ
  have hK₀ : IsCompact K₀ := (hTc x₀ hx₀).inter_right hGo.isClosed_compl
  have hsep := isPseudocontinuousOn_iff_exists_nhdsWithin_lt.mp hf
  have hpoint : ∀ q : K₀, ∃ V : Set Y, ∃ N : Set X,
      IsOpen V ∧ q.val ∈ V ∧ N ∈ 𝓝[s] x₀ ∧
        ∀ x' ∈ N, ∀ y' ∈ T x' ∩ V, y' ∉ pseudocontinuousArgmin T f x' := by
    rintro ⟨y, hyT, hyG⟩
    have hynotM : y ∉ pseudocontinuousArgmin T f x₀ := fun hyM ↦ hyG (hMG hyM)
    rw [mem_pseudocontinuousArgmin_iff] at hynotM
    push Not at hynotM
    obtain ⟨z, hz, hlt⟩ := hynotM hyT
    obtain ⟨N₁, hN₁, N₂, hN₂, hNlt⟩ := hsep (x₀, z) ⟨hx₀, hsub x₀ hx₀ hz⟩
      (x₀, y) ⟨hx₀, hsub x₀ hx₀ hyT⟩ hlt
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hN₁ hN₂
    obtain ⟨A₁, hA₁, W₁, hW₁, hAW₁⟩ := hN₁
    obtain ⟨A₂, hA₂, V₁, hV₁, hAV₁⟩ := hN₂
    obtain ⟨W, hWo, hzW, hWu⟩ := mem_nhdsWithin.mp hW₁
    obtain ⟨V, hVo, hyV, hVu⟩ := mem_nhdsWithin.mp hV₁
    have hTlW : ∀ᶠ x' in 𝓝[s] x₀, (T x' ∩ W).Nonempty :=
      lowerHemicontinuousWithinAt_iff.mp (hTl x₀ hx₀) W hWo ⟨z, hz, hzW⟩
    refine ⟨V, A₁ ∩ A₂ ∩ s ∩ {x' | (T x' ∩ W).Nonempty}, hVo, hyV,
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hA₁ hA₂) self_mem_nhdsWithin) hTlW, ?_⟩
    rintro x' ⟨⟨⟨hx'A₁, hx'A₂⟩, hx's⟩, z', hz'T, hz'W⟩ y' ⟨hy'T, hy'V⟩ hy'M
    have hz'W₁ : z' ∈ W₁ := hWu ⟨hz'W, hsub x' hx's hz'T⟩
    have hy'V₁ : y' ∈ V₁ := hVu ⟨hy'V, hsub x' hx's hy'T⟩
    have hstrict : f (x', z') < f (x', y') :=
      hNlt (x', z') (hAW₁ ⟨hx'A₁, hz'W₁⟩) (x', y') (hAV₁ ⟨hx'A₂, hy'V₁⟩)
    exact hstrict.not_ge (hy'M.2 z' hz'T)
  choose V N hVo hqV hNmem hNdisj using hpoint
  have hKcov : K₀ ⊆ ⋃ q : K₀, V q := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hqV ⟨y, hy⟩⟩
  obtain ⟨F, hFcov⟩ := hK₀.elim_finite_subcover V hVo hKcov
  have hGunion_open : IsOpen (G ∪ ⋃ q ∈ F, V q) :=
    hGo.union (isOpen_biUnion fun q _ ↦ hVo q)
  have hTsub : T x₀ ⊆ G ∪ ⋃ q ∈ F, V q := by
    intro y hyT
    by_cases hyG : y ∈ G
    · exact Or.inl hyG
    · exact Or.inr (hFcov ⟨hyT, hyG⟩)
  have hTuG : ∀ᶠ x' in 𝓝[s] x₀, T x' ⊆ G ∪ ⋃ q ∈ F, V q :=
    hTu.forall_isOpen x₀ hx₀ (G ∪ ⋃ q ∈ F, V q) hGunion_open hTsub
  have hNfin : (⋂ q ∈ F, N q) ∈ 𝓝[s] x₀ :=
    (Finset.iInter_mem_sets F).mpr fun q _ ↦ hNmem q
  filter_upwards [hTuG, hNfin] with x' hx'T hx'N y' hy'M
  rcases hx'T hy'M.1 with hy'G | hy'V
  · exact hy'G
  · obtain ⟨q, hqF, hy'Vq⟩ := mem_iUnion₂.mp hy'V
    exact (hNdisj q x' (mem_iInter₂.mp hx'N q hqF) y' ⟨hy'M.1, hy'Vq⟩ hy'M).elim

/-- **Cotrina's Pseudo-Continuous Berge Minimum Theorem on a Subset**: if `f : X × Y → ℝ` is
pseudo-continuous and `T : X → Set Y` is both upper and lower hemicontinuous on `s` with compact
values on `s`, then `pseudocontinuousArgmin T f` is upper hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_pseudocontinuousArgmin {T : X → Set Y} {f : X × Y → ℝ} {s : Set X}
    (hf : IsPseudocontinuous f) (hTu : UpperHemicontinuousOn T s)
    (hTl : LowerHemicontinuousOn T s) (hTc : ∀ x ∈ s, IsCompact (T x)) :
    UpperHemicontinuousOn (pseudocontinuousArgmin T f) s :=
  (hf.isPseudocontinuousOn (s ×ˢ univ)).upperHemicontinuousOn_pseudocontinuousArgmin
    (fun _ _ ↦ subset_univ _) hTu hTl hTc

/-- **Cotrina's Global Pseudo-Continuous Berge Minimum Theorem**: without any Hausdorff separation
hypothesis on `X` or `Y`, if `f : X × Y → ℝ` is pseudo-continuous and `T : X → Set Y` is upper and
lower hemicontinuous with compact values, then `pseudocontinuousArgmin T f` is globally upper
hemicontinuous. -/
theorem upperHemicontinuous_pseudocontinuousArgmin {T : X → Set Y} {f : X × Y → ℝ}
    (hf : IsPseudocontinuous f) (hTu : UpperHemicontinuous T)
    (hTl : LowerHemicontinuous T) (hTc : ∀ x, IsCompact (T x)) :
    UpperHemicontinuous (pseudocontinuousArgmin T f) :=
  upperHemicontinuousOn_univ_iff.mp <| upperHemicontinuousOn_pseudocontinuousArgmin hf
    (hTu.upperHemicontinuousOn univ) (hTl.lowerHemicontinuousOn univ) (fun x _ ↦ hTc x)

/-- Without any separation hypothesis on `X` or `Y`, if `f : X × Y → ℝ` is pseudo-continuous and
`T : X → Set Y` has nonempty compact values, then `pseudocontinuousArgmax T f x` is nonempty for
every `x : X`. -/
theorem nonempty_pseudocontinuousArgmax {T : X → Set Y} {f : X × Y → ℝ}
    (hf : IsPseudocontinuous f) (hTc : ∀ x, IsCompact (T x)) (hTn : ∀ x, (T x).Nonempty) :
    ∀ x, (pseudocontinuousArgmax T f x).Nonempty :=
  fun x ↦ hf.2.nonempty_pseudocontinuousArgmax (hTc x) (hTn x)

/-- Without any separation hypothesis on `X` or `Y`, if `f : X × Y → ℝ` is pseudo-continuous and
`T : X → Set Y` has compact values, then `pseudocontinuousArgmax T f x` is compact for every
`x : X`. -/
theorem isCompact_pseudocontinuousArgmax {T : X → Set Y} {f : X × Y → ℝ}
    (hf : IsPseudocontinuous f) (hTc : ∀ x, IsCompact (T x)) :
    ∀ x, IsCompact (pseudocontinuousArgmax T f x) :=
  fun x ↦ hf.2.isCompact_pseudocontinuousArgmax (hTc x)

/-- **Cotrina's Relative Pseudo-Continuous Berge Maximum Theorem** on `s ×ˢ u`. -/
theorem IsPseudocontinuousOn.upperHemicontinuousOn_pseudocontinuousArgmax
    {T : X → Set Y} {f : X × Y → ℝ} {s : Set X} {u : Set Y}
    (hf : IsPseudocontinuousOn f (s ×ˢ u)) (hsub : ∀ x ∈ s, T x ⊆ u)
    (hTu : UpperHemicontinuousOn T s) (hTl : LowerHemicontinuousOn T s)
    (hTc : ∀ x ∈ s, IsCompact (T x)) :
    UpperHemicontinuousOn (pseudocontinuousArgmax T f) s := by
  rw [pseudocontinuousArgmax_eq_pseudocontinuousArgmin_neg]
  exact hf.neg.upperHemicontinuousOn_pseudocontinuousArgmin hsub hTu hTl hTc

/-- **Cotrina's Pseudo-Continuous Berge Maximum Theorem on a Subset**: if `f : X × Y → ℝ` is
pseudo-continuous and `T : X → Set Y` is both upper and lower hemicontinuous on `s` with compact
values on `s`, then `pseudocontinuousArgmax T f` is upper hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_pseudocontinuousArgmax {T : X → Set Y} {f : X × Y → ℝ} {s : Set X}
    (hf : IsPseudocontinuous f) (hTu : UpperHemicontinuousOn T s)
    (hTl : LowerHemicontinuousOn T s) (hTc : ∀ x ∈ s, IsCompact (T x)) :
    UpperHemicontinuousOn (pseudocontinuousArgmax T f) s := by
  rw [pseudocontinuousArgmax_eq_pseudocontinuousArgmin_neg]
  exact upperHemicontinuousOn_pseudocontinuousArgmin hf.neg hTu hTl hTc

/-- **Cotrina's Global Pseudo-Continuous Berge Maximum Theorem**: without any Hausdorff separation
hypothesis on `X` or `Y`, if `f : X × Y → ℝ` is pseudo-continuous and `T : X → Set Y` is upper and
lower hemicontinuous with compact values, then `pseudocontinuousArgmax T f` is globally upper
hemicontinuous. -/
theorem upperHemicontinuous_pseudocontinuousArgmax {T : X → Set Y} {f : X × Y → ℝ}
    (hf : IsPseudocontinuous f) (hTu : UpperHemicontinuous T)
    (hTl : LowerHemicontinuous T) (hTc : ∀ x, IsCompact (T x)) :
    UpperHemicontinuous (pseudocontinuousArgmax T f) := by
  rw [pseudocontinuousArgmax_eq_pseudocontinuousArgmin_neg]
  exact upperHemicontinuous_pseudocontinuousArgmin hf.neg hTu hTl hTc

end CotrinaBerge

section DiscontinuousBergeBenchmark

/-- The coupled discontinuous step objective `p ↦ morganScalzoStep (p.2 - p.1)` is
pseudo-continuous on `ℝ × ℝ`. -/
theorem isPseudocontinuous_morganScalzoStep_sub :
    IsPseudocontinuous (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1)) :=
  isPseudocontinuous_morganScalzoStep.comp_continuous (continuous_snd.sub continuous_fst)

/-- The coupled step objective `p ↦ morganScalzoStep (p.2 - p.1)` is not upper semicontinuous on
`ℝ × ℝ` (so classical Berge's theorem does not apply). -/
theorem not_upperSemicontinuous_morganScalzoStep_sub :
    ¬ UpperSemicontinuous (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1)) := by
  intro h
  have hslice : UpperSemicontinuous morganScalzoStep := by
    simpa only [comp_def, sub_zero] using h.comp (Continuous.prodMk_right (0 : ℝ))
  exact not_upperSemicontinuous_morganScalzoStep hslice

/-- Upper hemicontinuity of the parametric argmin correspondence for the discontinuous
pseudo-continuous objective `p ↦ morganScalzoStep (p.2 - p.1)` over `T x = [0, 1]`. -/
theorem upperHemicontinuous_pseudocontinuousArgmin_morganScalzoStep_sub :
    UpperHemicontinuous (pseudocontinuousArgmin (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1))) :=
  upperHemicontinuous_pseudocontinuousArgmin isPseudocontinuous_morganScalzoStep_sub
    UpperHemicontinuous.const LowerHemicontinuous.const (fun _ ↦ isCompact_Icc)

/-- Upper hemicontinuity of the parametric argmax correspondence for the discontinuous
pseudo-continuous objective `p ↦ morganScalzoStep (p.2 - p.1)` over `T x = [0, 1]`. -/
theorem upperHemicontinuous_pseudocontinuousArgmax_morganScalzoStep_sub :
    UpperHemicontinuous (pseudocontinuousArgmax (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1))) :=
  upperHemicontinuous_pseudocontinuousArgmax isPseudocontinuous_morganScalzoStep_sub
    UpperHemicontinuous.const LowerHemicontinuous.const (fun _ ↦ isCompact_Icc)

/-- Nonemptiness of the parametric minimizer set for `p ↦ morganScalzoStep (p.2 - p.1)` over
`[0, 1]`. -/
theorem nonempty_pseudocontinuousArgmin_morganScalzoStep_sub (x : ℝ) :
    (pseudocontinuousArgmin (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1)) x).Nonempty :=
  nonempty_pseudocontinuousArgmin isPseudocontinuous_morganScalzoStep_sub
    (fun _ ↦ isCompact_Icc) (fun _ ↦ nonempty_Icc.mpr zero_le_one) x

/-- Compactness of the parametric minimizer set for `p ↦ morganScalzoStep (p.2 - p.1)` over
`[0, 1]`. -/
theorem isCompact_pseudocontinuousArgmin_morganScalzoStep_sub (x : ℝ) :
    IsCompact (pseudocontinuousArgmin (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1)) x) :=
  isCompact_pseudocontinuousArgmin isPseudocontinuous_morganScalzoStep_sub
    (fun _ ↦ isCompact_Icc) x

/-- Convexity of the parametric minimizer set for `p ↦ morganScalzoStep (p.2 - p.1)` over
`[0, 1]`. -/
theorem convex_pseudocontinuousArgmin_morganScalzoStep_sub (x : ℝ) :
    Convex ℝ (pseudocontinuousArgmin (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1)) x) := by
  refine convex_pseudocontinuousArgmin ?_
  have hmono : Monotone fun y : ℝ ↦ morganScalzoStep (y - x) :=
    monotone_morganScalzoStep.comp fun _ _ h ↦ sub_le_sub_right h x
  exact (hmono.monotoneOn _).quasiconvexOn (convex_Icc 0 1)

end DiscontinuousBergeBenchmark
