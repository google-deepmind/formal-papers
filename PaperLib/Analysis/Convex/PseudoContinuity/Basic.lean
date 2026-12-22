module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Pseudo-Continuous Real Functions and Scalzo's Representation Theorem

Upper pseudo-continuity, lower pseudo-continuity, and pseudo-continuity for real-valued functions
on topological spaces, open and closed sublevel characterizations, permanence under semicontinuity,
continuity, negation, continuous precomposition, and strictly monotone postcomposition, Scalzo's
representation theorem over connected spaces
(`PaperLib.PseudoContinuity.isPseudoContinuous_iff_exists_continuous_strictMono` and
`PaperLib.PseudoContinuity.exists_continuous_order_equiv_of_isPseudoContinuous`), and separation
witnesses distinguishing pseudo-continuity from continuity and one-sided semicontinuity.

## Main definitions

* `PaperLib.PseudoContinuity.IsUpperPseudoContinuous`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous`.

## Main results

* `PaperLib.PseudoContinuity.isUpperPseudoContinuous_def`,
  `PaperLib.PseudoContinuity.isUpperPseudoContinuous_iff`,
  `PaperLib.PseudoContinuity.isUpperPseudoContinuous_iff_isOpen`,
  `PaperLib.PseudoContinuity.isUpperPseudoContinuous_iff_isClosed`.
* `PaperLib.PseudoContinuity.isLowerPseudoContinuous_def`,
  `PaperLib.PseudoContinuity.isLowerPseudoContinuous_iff`,
  `PaperLib.PseudoContinuity.isLowerPseudoContinuous_iff_isOpen`,
  `PaperLib.PseudoContinuity.isLowerPseudoContinuous_iff_isClosed`.
* `PaperLib.PseudoContinuity.isPseudoContinuous_def`,
  `PaperLib.PseudoContinuity.isPseudoContinuous_iff`.
* `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.of_upperSemicontinuous`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.of_lowerSemicontinuous`,
  `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.of_continuous`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.of_continuous`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous.of_continuous`,
  `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.neg`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.neg`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous.neg`,
  `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.comp_continuous`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.comp_continuous`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous.comp_continuous`,
  `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.comp_strictMono`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.comp_strictMono`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous.comp_strictMono`,
  `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.comp_strictMono_range`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.comp_strictMono_range`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous.comp_strictMono_range`,
  `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.comp_strictMonoOn`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.comp_strictMonoOn`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous.comp_strictMonoOn`,
  `PaperLib.PseudoContinuity.IsUpperPseudoContinuous.comp_strictAnti`,
  `PaperLib.PseudoContinuity.IsLowerPseudoContinuous.comp_strictAnti`,
  `PaperLib.PseudoContinuity.IsPseudoContinuous.comp_strictAnti`.
* `PaperLib.PseudoContinuity.isPseudoContinuous_iff_exists_continuous_strictMono`,
  `PaperLib.PseudoContinuity.exists_continuous_order_equiv_of_isPseudoContinuous`.
* `PaperLib.PseudoContinuity.isPseudoContinuous_jump_at_zero`,
  `PaperLib.PseudoContinuity.not_upperSemicontinuous_jump_at_zero`,
  `PaperLib.PseudoContinuity.not_continuous_jump_at_zero`,
  `PaperLib.PseudoContinuity.lowerSemicontinuous_jump_at_zero`,
  `PaperLib.PseudoContinuity.isPseudoContinuous_left_jump_at_zero`,
  `PaperLib.PseudoContinuity.not_lowerSemicontinuous_left_jump_at_zero`,
  `PaperLib.PseudoContinuity.isPseudoContinuous_two_sided_jump`,
  `PaperLib.PseudoContinuity.not_upperSemicontinuous_two_sided_jump`,
  `PaperLib.PseudoContinuity.not_lowerSemicontinuous_two_sided_jump`,
  `PaperLib.PseudoContinuity.not_continuous_two_sided_jump`,
  `PaperLib.PseudoContinuity.not_isUpperPseudoContinuous_unit_step`,
  `PaperLib.PseudoContinuity.not_isPseudoContinuous_unit_step`,
  `PaperLib.PseudoContinuity.isLowerPseudoContinuous_unit_step`.

## References

* G. Tian and J. Zhou, *Transfer continuities, generalizations of the Weierstrass and maximum
  theorems: A full characterization*, J. Math. Econom. (1995),
  DOI: `10.1016/0304-4068(94)00687-6`.
* A. Daniilidis and N. Hadjisavvas, *Characterization of Nonsmooth Semistrictly Quasiconvex and
  Strictly Quasiconvex Functions*, J. Optim. Theory Appl. (1999),
  DOI: `10.1023/a:1022693822102`.
* D. Aussel, *Subdifferential Properties of Quasiconvex and Pseudoconvex Functions: Unified
  Approach*, J. Optim. Theory Appl. (1998), DOI: `10.1023/a:1022618915698`.
* V. Scalzo (2009), representation of pseudo-continuous functions on connected topological spaces;
  see also C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer (2006),
  DOI: `10.1007/3-540-29587-9`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer (1998),
  DOI: `10.1007/978-3-642-02431-3`.
* Carlos Calderón, John Cotrina, *The generalized Nash game proposed by Rosen*, arXiv:2307.03532
  (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Set Topology

namespace PaperLib.PseudoContinuity

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- A function $f : X \to \mathbb{R}$ on a topological space is upper pseudo-continuous if for all
$x, y \in X$ with $f(x) < f(y)$, there exists a neighborhood $V$ of $x$ such that $f(x') < f(y)$
for every $x' \in V$. -/
@[expose]
def IsUpperPseudoContinuous (f : X → ℝ) : Prop :=
  ∀ x y : X, f x < f y → ∃ V ∈ 𝓝 x, ∀ x' ∈ V, f x' < f y

/-- Definitional unfolding of `IsUpperPseudoContinuous`. -/
theorem isUpperPseudoContinuous_def (f : X → ℝ) :
    IsUpperPseudoContinuous f = ∀ x y : X, f x < f y → ∃ V ∈ 𝓝 x, ∀ x' ∈ V, f x' < f y :=
  rfl

/-- Logical equivalence unfolding `IsUpperPseudoContinuous`. -/
@[grind =]
theorem isUpperPseudoContinuous_iff {f : X → ℝ} :
    IsUpperPseudoContinuous f ↔ ∀ x y : X, f x < f y → ∃ V ∈ 𝓝 x, ∀ x' ∈ V, f x' < f y :=
  Iff.rfl

/-- A function $f : X \to \mathbb{R}$ on a topological space is lower pseudo-continuous if $-f$ is
upper pseudo-continuous. -/
@[expose]
def IsLowerPseudoContinuous (f : X → ℝ) : Prop :=
  IsUpperPseudoContinuous (-f)

/-- Definitional unfolding of `IsLowerPseudoContinuous`. -/
theorem isLowerPseudoContinuous_def (f : X → ℝ) :
    IsLowerPseudoContinuous f = IsUpperPseudoContinuous (-f) :=
  rfl

/-- Pointwise neighborhood characterization of `IsLowerPseudoContinuous`: for all $x, y \in X$
with $f(y) < f(x)$, there exists a neighborhood $V$ of $x$ such that $f(y) < f(x')$ for all
$x' \in V$. -/
@[grind =]
theorem isLowerPseudoContinuous_iff {f : X → ℝ} :
    IsLowerPseudoContinuous f ↔ ∀ x y : X, f y < f x → ∃ V ∈ 𝓝 x, ∀ x' ∈ V, f y < f x' := by
  simp only [IsLowerPseudoContinuous, isUpperPseudoContinuous_iff, Pi.neg_apply, neg_lt_neg_iff]

/-- A function $f : X \to \mathbb{R}$ on a topological space is pseudo-continuous if it is both
upper pseudo-continuous and lower pseudo-continuous. -/
@[expose]
def IsPseudoContinuous (f : X → ℝ) : Prop :=
  IsUpperPseudoContinuous f ∧ IsLowerPseudoContinuous f

/-- Definitional unfolding of `IsPseudoContinuous`. -/
theorem isPseudoContinuous_def (f : X → ℝ) :
    IsPseudoContinuous f = (IsUpperPseudoContinuous f ∧ IsLowerPseudoContinuous f) :=
  rfl

/-- Logical equivalence unfolding `IsPseudoContinuous`. -/
@[grind =]
theorem isPseudoContinuous_iff {f : X → ℝ} :
    IsPseudoContinuous f ↔ IsUpperPseudoContinuous f ∧ IsLowerPseudoContinuous f :=
  Iff.rfl

/-- Extract upper pseudo-continuity from pseudo-continuity. -/
theorem IsPseudoContinuous.isUpperPseudoContinuous {f : X → ℝ} (hf : IsPseudoContinuous f) :
    IsUpperPseudoContinuous f :=
  hf.1

/-- Extract lower pseudo-continuity from pseudo-continuity. -/
theorem IsPseudoContinuous.isLowerPseudoContinuous {f : X → ℝ} (hf : IsPseudoContinuous f) :
    IsLowerPseudoContinuous f :=
  hf.2

end Definitions

section BasicAPI

variable {X : Type*} [TopologicalSpace X] {f g : X → ℝ}

/-- Open sublevel-set characterization of `IsUpperPseudoContinuous`: $f$ is upper
pseudo-continuous if and only if $\{x \in X \mid f(x) < f(y)\}$ is open for every $y \in X$. -/
theorem isUpperPseudoContinuous_iff_isOpen :
    IsUpperPseudoContinuous f ↔ ∀ y : X, IsOpen {x : X | f x < f y} := by
  constructor
  · intro hf y
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    obtain ⟨V, hV, hVlt⟩ := hf x y hx
    exact mem_of_superset hV hVlt
  · intro hopen x y hxy
    exact ⟨{x' : X | f x' < f y}, (hopen y).mem_nhds hxy, fun _ hx' ↦ hx'⟩

/-- For an upper pseudo-continuous function $f$ and any $y \in X$, the strict sublevel set
$\{x \in X \mid f(x) < f(y)\}$ is open. -/
theorem IsUpperPseudoContinuous.isOpen_lt (hf : IsUpperPseudoContinuous f) (y : X) :
    IsOpen {x : X | f x < f y} :=
  isUpperPseudoContinuous_iff_isOpen.mp hf y

/-- Open superlevel-set characterization of `IsLowerPseudoContinuous`: $f$ is lower
pseudo-continuous if and only if $\{x \in X \mid f(y) < f(x)\}$ is open for every $y \in X$. -/
theorem isLowerPseudoContinuous_iff_isOpen :
    IsLowerPseudoContinuous f ↔ ∀ y : X, IsOpen {x : X | f y < f x} := by
  rw [isLowerPseudoContinuous_def, isUpperPseudoContinuous_iff_isOpen]
  refine forall_congr' fun y ↦ ?_
  simp only [Pi.neg_apply, neg_lt_neg_iff]

/-- For a lower pseudo-continuous function $f$ and any $y \in X$, the strict superlevel set
$\{x \in X \mid f(y) < f(x)\}$ is open. -/
theorem IsLowerPseudoContinuous.isOpen_gt (hf : IsLowerPseudoContinuous f) (y : X) :
    IsOpen {x : X | f y < f x} :=
  isLowerPseudoContinuous_iff_isOpen.mp hf y

/-- Closed superlevel-set characterization of `IsUpperPseudoContinuous`: $f$ is upper
pseudo-continuous if and only if $\{x \in X \mid f(y) \le f(x)\}$ is closed for every $y \in X$. -/
theorem isUpperPseudoContinuous_iff_isClosed :
    IsUpperPseudoContinuous f ↔ ∀ y : X, IsClosed {x : X | f y ≤ f x} := by
  rw [isUpperPseudoContinuous_iff_isOpen]
  refine forall_congr' fun y ↦ ?_
  have hcompl : {x : X | f y ≤ f x}ᶜ = {x : X | f x < f y} := by
    ext x
    simp [not_le]
  rw [← isOpen_compl_iff, hcompl]

/-- For an upper pseudo-continuous function $f$ and any $y \in X$, the superlevel set
$\{x \in X \mid f(y) \le f(x)\}$ is closed. -/
theorem IsUpperPseudoContinuous.isClosed_ge (hf : IsUpperPseudoContinuous f) (y : X) :
    IsClosed {x : X | f y ≤ f x} :=
  isUpperPseudoContinuous_iff_isClosed.mp hf y

/-- Closed sublevel-set characterization of `IsLowerPseudoContinuous`: $f$ is lower
pseudo-continuous if and only if $\{x \in X \mid f(x) \le f(y)\}$ is closed for every $y \in X$. -/
theorem isLowerPseudoContinuous_iff_isClosed :
    IsLowerPseudoContinuous f ↔ ∀ y : X, IsClosed {x : X | f x ≤ f y} := by
  rw [isLowerPseudoContinuous_iff_isOpen]
  refine forall_congr' fun y ↦ ?_
  have hcompl : {x : X | f x ≤ f y}ᶜ = {x : X | f y < f x} := by
    ext x
    simp [not_le]
  rw [← isOpen_compl_iff, hcompl]

/-- For a lower pseudo-continuous function $f$ and any $y \in X$, the sublevel set
$\{x \in X \mid f(x) \le f(y)\}$ is closed. -/
theorem IsLowerPseudoContinuous.isClosed_le (hf : IsLowerPseudoContinuous f) (y : X) :
    IsClosed {x : X | f x ≤ f y} :=
  isLowerPseudoContinuous_iff_isClosed.mp hf y

/-- Every upper semicontinuous function $X \to \mathbb{R}$ is upper pseudo-continuous. -/
theorem IsUpperPseudoContinuous.of_upperSemicontinuous (hf : UpperSemicontinuous f) :
    IsUpperPseudoContinuous f :=
  isUpperPseudoContinuous_iff_isOpen.mpr fun y ↦ hf.isOpen_preimage (f y)

/-- Dot-notation wrapper for `IsUpperPseudoContinuous.of_upperSemicontinuous`. -/
theorem UpperSemicontinuous.isUpperPseudoContinuous (hf : UpperSemicontinuous f) :
    IsUpperPseudoContinuous f :=
  .of_upperSemicontinuous hf

/-- Every lower semicontinuous function $X \to \mathbb{R}$ is lower pseudo-continuous. -/
theorem IsLowerPseudoContinuous.of_lowerSemicontinuous (hf : LowerSemicontinuous f) :
    IsLowerPseudoContinuous f :=
  isLowerPseudoContinuous_iff_isOpen.mpr fun y ↦ hf.isOpen_preimage (f y)

/-- Dot-notation wrapper for `IsLowerPseudoContinuous.of_lowerSemicontinuous`. -/
theorem LowerSemicontinuous.isLowerPseudoContinuous (hf : LowerSemicontinuous f) :
    IsLowerPseudoContinuous f :=
  .of_lowerSemicontinuous hf

/-- A function that is both upper and lower semicontinuous is pseudo-continuous. -/
theorem IsPseudoContinuous.of_upperSemicontinuous_lowerSemicontinuous
    (hu : UpperSemicontinuous f) (hl : LowerSemicontinuous f) : IsPseudoContinuous f :=
  ⟨.of_upperSemicontinuous hu, .of_lowerSemicontinuous hl⟩

/-- Every continuous function $X \to \mathbb{R}$ is upper pseudo-continuous. -/
theorem IsUpperPseudoContinuous.of_continuous (hf : Continuous f) :
    IsUpperPseudoContinuous f :=
  .of_upperSemicontinuous hf.upperSemicontinuous

/-- Dot-notation wrapper for `IsUpperPseudoContinuous.of_continuous`. -/
theorem Continuous.isUpperPseudoContinuous (hf : Continuous f) : IsUpperPseudoContinuous f :=
  .of_continuous hf

/-- Every continuous function $X \to \mathbb{R}$ is lower pseudo-continuous. -/
theorem IsLowerPseudoContinuous.of_continuous (hf : Continuous f) :
    IsLowerPseudoContinuous f :=
  .of_lowerSemicontinuous hf.lowerSemicontinuous

/-- Dot-notation wrapper for `IsLowerPseudoContinuous.of_continuous`. -/
theorem Continuous.isLowerPseudoContinuous (hf : Continuous f) : IsLowerPseudoContinuous f :=
  .of_continuous hf

/-- Every continuous function $X \to \mathbb{R}$ is pseudo-continuous. -/
theorem IsPseudoContinuous.of_continuous (hf : Continuous f) : IsPseudoContinuous f :=
  ⟨.of_continuous hf, .of_continuous hf⟩

/-- Dot-notation wrapper for `IsPseudoContinuous.of_continuous`. -/
theorem Continuous.isPseudoContinuous (hf : Continuous f) : IsPseudoContinuous f :=
  .of_continuous hf

/-- Negating an upper pseudo-continuous function yields a lower pseudo-continuous function. -/
theorem IsUpperPseudoContinuous.neg (hf : IsUpperPseudoContinuous f) :
    IsLowerPseudoContinuous (-f) := by
  rwa [isLowerPseudoContinuous_def, neg_neg]

/-- Negating a lower pseudo-continuous function yields an upper pseudo-continuous function. -/
theorem IsLowerPseudoContinuous.neg (hf : IsLowerPseudoContinuous f) :
    IsUpperPseudoContinuous (-f) :=
  hf

/-- Negation preserves pseudo-continuity. -/
theorem IsPseudoContinuous.neg (hf : IsPseudoContinuous f) : IsPseudoContinuous (-f) :=
  ⟨hf.2.neg, hf.1.neg⟩

/-- Characterization of upper pseudo-continuity of `-f`. -/
theorem isUpperPseudoContinuous_neg_iff :
    IsUpperPseudoContinuous (-f) ↔ IsLowerPseudoContinuous f :=
  Iff.rfl

/-- Characterization of lower pseudo-continuity of `-f`. -/
theorem isLowerPseudoContinuous_neg_iff :
    IsLowerPseudoContinuous (-f) ↔ IsUpperPseudoContinuous f := by
  rw [isLowerPseudoContinuous_def, neg_neg]

/-- Characterization of pseudo-continuity of `-f`. -/
theorem isPseudoContinuous_neg_iff : IsPseudoContinuous (-f) ↔ IsPseudoContinuous f :=
  ⟨fun h ↦ ⟨isLowerPseudoContinuous_neg_iff.mp h.2, h.1⟩, fun h ↦ h.neg⟩

/-- Every constant function is upper pseudo-continuous. -/
theorem isUpperPseudoContinuous_const (c : ℝ) : IsUpperPseudoContinuous (fun _ : X ↦ c) :=
  IsUpperPseudoContinuous.of_continuous continuous_const

/-- Every constant function is lower pseudo-continuous. -/
theorem isLowerPseudoContinuous_const (c : ℝ) : IsLowerPseudoContinuous (fun _ : X ↦ c) :=
  IsLowerPseudoContinuous.of_continuous continuous_const

/-- Every constant function is pseudo-continuous. -/
theorem isPseudoContinuous_const (c : ℝ) : IsPseudoContinuous (fun _ : X ↦ c) :=
  IsPseudoContinuous.of_continuous continuous_const

/-- Upper pseudo-continuity is preserved under pointwise equality. -/
theorem IsUpperPseudoContinuous.congr (hf : IsUpperPseudoContinuous f) (h : ∀ x, f x = g x) :
    IsUpperPseudoContinuous g := by
  have heq : f = g := funext h
  rwa [← heq]

/-- Lower pseudo-continuity is preserved under pointwise equality. -/
theorem IsLowerPseudoContinuous.congr (hf : IsLowerPseudoContinuous f) (h : ∀ x, f x = g x) :
    IsLowerPseudoContinuous g := by
  have heq : f = g := funext h
  rwa [← heq]

/-- Pseudo-continuity is preserved under pointwise equality. -/
theorem IsPseudoContinuous.congr (hf : IsPseudoContinuous f) (h : ∀ x, f x = g x) :
    IsPseudoContinuous g :=
  ⟨hf.1.congr h, hf.2.congr h⟩

/-- Precomposing an upper pseudo-continuous function with a continuous map preserves upper
pseudo-continuity. -/
theorem IsUpperPseudoContinuous.comp_continuous {Y : Type*} [TopologicalSpace Y]
    (hf : IsUpperPseudoContinuous f) {g : Y → X} (hg : Continuous g) :
    IsUpperPseudoContinuous (f ∘ g) :=
  isUpperPseudoContinuous_iff_isOpen.mpr fun y ↦ (hf.isOpen_lt (g y)).preimage hg

/-- Precomposing a lower pseudo-continuous function with a continuous map preserves lower
pseudo-continuity. -/
theorem IsLowerPseudoContinuous.comp_continuous {Y : Type*} [TopologicalSpace Y]
    (hf : IsLowerPseudoContinuous f) {g : Y → X} (hg : Continuous g) :
    IsLowerPseudoContinuous (f ∘ g) :=
  isLowerPseudoContinuous_iff_isOpen.mpr fun y ↦ (hf.isOpen_gt (g y)).preimage hg

/-- Precomposing a pseudo-continuous function with a continuous map preserves
pseudo-continuity. -/
theorem IsPseudoContinuous.comp_continuous {Y : Type*} [TopologicalSpace Y]
    (hf : IsPseudoContinuous f) {g : Y → X} (hg : Continuous g) :
    IsPseudoContinuous (f ∘ g) :=
  ⟨hf.1.comp_continuous hg, hf.2.comp_continuous hg⟩

/-- Postcomposing an upper pseudo-continuous function with a strictly increasing function
`h : ℝ → ℝ` preserves upper pseudo-continuity. -/
theorem IsUpperPseudoContinuous.comp_strictMono (hf : IsUpperPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictMono h) : IsUpperPseudoContinuous (h ∘ f) := by
  rw [isUpperPseudoContinuous_iff_isOpen]
  intro y
  have hset : {x : X | (h ∘ f) x < (h ∘ f) y} = {x : X | f x < f y} := by
    ext x
    exact hh.lt_iff_lt
  rw [hset]
  exact hf.isOpen_lt y

/-- Postcomposing a lower pseudo-continuous function with a strictly increasing function
`h : ℝ → ℝ` preserves lower pseudo-continuity. -/
theorem IsLowerPseudoContinuous.comp_strictMono (hf : IsLowerPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictMono h) : IsLowerPseudoContinuous (h ∘ f) := by
  rw [isLowerPseudoContinuous_iff_isOpen]
  intro y
  have hset : {x : X | (h ∘ f) y < (h ∘ f) x} = {x : X | f y < f x} := by
    ext x
    exact hh.lt_iff_lt
  rw [hset]
  exact hf.isOpen_gt y

/-- Postcomposing a pseudo-continuous function with a strictly increasing function `h : ℝ → ℝ`
preserves pseudo-continuity. -/
theorem IsPseudoContinuous.comp_strictMono (hf : IsPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictMono h) : IsPseudoContinuous (h ∘ f) :=
  ⟨hf.1.comp_strictMono hh, hf.2.comp_strictMono hh⟩

/-- Postcomposing an upper pseudo-continuous function with a strictly increasing function defined on
its range preserves upper pseudo-continuity. -/
theorem IsUpperPseudoContinuous.comp_strictMono_range (hf : IsUpperPseudoContinuous f)
    {h : Set.range f → ℝ} (hh : StrictMono h) :
    IsUpperPseudoContinuous (fun x ↦ h ⟨f x, Set.mem_range_self x⟩) := by
  rw [isUpperPseudoContinuous_iff_isOpen]
  intro y
  have hset :
      {x : X | h ⟨f x, Set.mem_range_self x⟩ < h ⟨f y, Set.mem_range_self y⟩} =
        {x : X | f x < f y} := by
    ext x
    exact hh.lt_iff_lt
  rw [hset]
  exact hf.isOpen_lt y

/-- Postcomposing a lower pseudo-continuous function with a strictly increasing function defined on
its range preserves lower pseudo-continuity. -/
theorem IsLowerPseudoContinuous.comp_strictMono_range (hf : IsLowerPseudoContinuous f)
    {h : Set.range f → ℝ} (hh : StrictMono h) :
    IsLowerPseudoContinuous (fun x ↦ h ⟨f x, Set.mem_range_self x⟩) := by
  rw [isLowerPseudoContinuous_iff_isOpen]
  intro y
  have hset :
      {x : X | h ⟨f y, Set.mem_range_self y⟩ < h ⟨f x, Set.mem_range_self x⟩} =
        {x : X | f y < f x} := by
    ext x
    exact hh.lt_iff_lt
  rw [hset]
  exact hf.isOpen_gt y

/-- Postcomposing a pseudo-continuous function with a strictly increasing function defined on its
range preserves pseudo-continuity. -/
theorem IsPseudoContinuous.comp_strictMono_range (hf : IsPseudoContinuous f)
    {h : Set.range f → ℝ} (hh : StrictMono h) :
    IsPseudoContinuous (fun x ↦ h ⟨f x, Set.mem_range_self x⟩) :=
  ⟨hf.1.comp_strictMono_range hh, hf.2.comp_strictMono_range hh⟩

/-- Postcomposing an upper pseudo-continuous function with a function `h : ℝ → ℝ` that is strictly
increasing on `Set.range f` preserves upper pseudo-continuity. -/
theorem IsUpperPseudoContinuous.comp_strictMonoOn (hf : IsUpperPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictMonoOn h (Set.range f)) : IsUpperPseudoContinuous (h ∘ f) := by
  rw [isUpperPseudoContinuous_iff_isOpen]
  intro y
  have hset : {x : X | (h ∘ f) x < (h ∘ f) y} = {x : X | f x < f y} := by
    ext x
    exact hh.lt_iff_lt (Set.mem_range_self x) (Set.mem_range_self y)
  rw [hset]
  exact hf.isOpen_lt y

/-- Postcomposing a lower pseudo-continuous function with a function `h : ℝ → ℝ` that is strictly
increasing on `Set.range f` preserves lower pseudo-continuity. -/
theorem IsLowerPseudoContinuous.comp_strictMonoOn (hf : IsLowerPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictMonoOn h (Set.range f)) : IsLowerPseudoContinuous (h ∘ f) := by
  rw [isLowerPseudoContinuous_iff_isOpen]
  intro y
  have hset : {x : X | (h ∘ f) y < (h ∘ f) x} = {x : X | f y < f x} := by
    ext x
    exact hh.lt_iff_lt (Set.mem_range_self y) (Set.mem_range_self x)
  rw [hset]
  exact hf.isOpen_gt y

/-- Postcomposing a pseudo-continuous function with a function `h : ℝ → ℝ` that is strictly
increasing on `Set.range f` preserves pseudo-continuity. -/
theorem IsPseudoContinuous.comp_strictMonoOn (hf : IsPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictMonoOn h (Set.range f)) : IsPseudoContinuous (h ∘ f) :=
  ⟨hf.1.comp_strictMonoOn hh, hf.2.comp_strictMonoOn hh⟩

/-- Postcomposing an upper pseudo-continuous function with a strictly decreasing function turns it
into a lower pseudo-continuous function. -/
theorem IsUpperPseudoContinuous.comp_strictAnti (hf : IsUpperPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictAnti h) : IsLowerPseudoContinuous (h ∘ f) := by
  rw [isLowerPseudoContinuous_iff_isOpen]
  intro y
  have hset : {x : X | (h ∘ f) y < (h ∘ f) x} = {x : X | f x < f y} := by
    ext x
    exact hh.lt_iff_gt
  rw [hset]
  exact hf.isOpen_lt y

/-- Postcomposing a lower pseudo-continuous function with a strictly decreasing function turns it
into an upper pseudo-continuous function. -/
theorem IsLowerPseudoContinuous.comp_strictAnti (hf : IsLowerPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictAnti h) : IsUpperPseudoContinuous (h ∘ f) := by
  rw [isUpperPseudoContinuous_iff_isOpen]
  intro y
  have hset : {x : X | (h ∘ f) x < (h ∘ f) y} = {x : X | f y < f x} := by
    ext x
    exact hh.lt_iff_gt
  rw [hset]
  exact hf.isOpen_gt y

/-- Postcomposing a pseudo-continuous function with a strictly decreasing function preserves
pseudo-continuity. -/
theorem IsPseudoContinuous.comp_strictAnti (hf : IsPseudoContinuous f) {h : ℝ → ℝ}
    (hh : StrictAnti h) : IsPseudoContinuous (h ∘ f) :=
  ⟨hf.2.comp_strictAnti hh, hf.1.comp_strictAnti hh⟩

end BasicAPI

section ScalzoRepresentation

/-! ### Dedekind completeness of connected order topologies and Scalzo's theorem -/

private lemma exists_isLUB_of_preconnectedSpace {R : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] [PreconnectedSpace R] {S : Set R} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ s : R, IsLUB S s := by
  by_contra! hno
  let U : Set R := ⋃ s ∈ S, Iio s
  let V : Set R := upperBounds S
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_Iio
  have hV_open : IsOpen V := by
    refine isOpen_iff_forall_mem_open.mpr fun r hr ↦ ?_
    have hnot : ¬ IsLUB S r := hno r
    have hnot_least : ¬ ∀ u ∈ upperBounds S, r ≤ u := fun hleast ↦ hnot ⟨hr, hleast⟩
    push Not at hnot_least
    obtain ⟨r', hr', hr'lt⟩ := hnot_least
    refine ⟨Ioi r', fun x hx s hs ↦ (hr' hs).trans hx.le, isOpen_Ioi, hr'lt⟩
  have hUV_cover : (univ : Set R) ⊆ U ∪ V := by
    intro r _
    by_cases hmem : r ∈ U
    · exact Or.inl hmem
    · refine Or.inr fun s hs ↦ le_of_not_gt fun hrs ↦ hmem ?_
      exact mem_biUnion hs hrs
  have hU_ne : (univ ∩ U).Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hne
    have hnot_ub : ¬ ∀ s ∈ S, s ≤ s₀ := by
      intro hmax
      exact hno s₀ ⟨hmax, fun u hu ↦ hu hs₀⟩
    push Not at hnot_ub
    obtain ⟨s₁, hs₁, hs₀₁⟩ := hnot_ub
    exact ⟨s₀, mem_univ s₀, mem_biUnion hs₁ hs₀₁⟩
  have hV_ne : (univ ∩ V).Nonempty := by
    obtain ⟨u, hu⟩ := hbdd
    exact ⟨u, mem_univ u, hu⟩
  obtain ⟨r, -, hrU, hrV⟩ := isPreconnected_univ U V hU_open hV_open hUV_cover hU_ne hV_ne
  obtain ⟨s, hs, hrs⟩ := mem_iUnion₂.mp hrU
  exact (hrs.not_ge (hrV hs)).elim

private structure RangeOrder {X : Type*} (f : X → ℝ) where
  val : ℝ
  mem : val ∈ Set.range f

private noncomputable instance instLinearOrderRangeOrder {X : Type*} (f : X → ℝ) :
    LinearOrder (RangeOrder f) :=
  LinearOrder.lift' RangeOrder.val fun a b h ↦ by
    cases a
    cases b
    cases h
    rfl

private noncomputable instance instTopologicalSpaceRangeOrder {X : Type*} (f : X → ℝ) :
    TopologicalSpace (RangeOrder f) :=
  Preorder.topology (RangeOrder f)

private instance instOrderTopologyRangeOrder {X : Type*} (f : X → ℝ) :
    OrderTopology (RangeOrder f) :=
  ⟨rfl⟩

private def rationalCuts {X : Type*} (f : X → ℝ) : Set (RangeOrder f) :=
  {s : RangeOrder f |
    (¬ IsMin s) ∧ (¬ IsMax s) ∧ ∃ q : ℚ, IsLUB {r : RangeOrder f | r.val < q} s}

private lemma exists_mem_rationalCuts_between {X : Type*} {f : X → ℝ}
    [ConnectedSpace (RangeOrder f)] {a b : RangeOrder f} (hab : a < b) :
    ∃ d ∈ rationalCuts f, a < d ∧ d < b := by
  have hDense : DenselyOrdered (RangeOrder f) := denselyOrdered_of_preconnectedSpace
  obtain ⟨c₁, hac₁, hc₁b⟩ := exists_between hab
  obtain ⟨c₂, hc₁₂, hc₂b⟩ := exists_between hc₁b
  have hc₁₂_real : c₁.val < c₂.val := hc₁₂
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hc₁₂_real
  let S : Set (RangeOrder f) := {r : RangeOrder f | r.val < q}
  have hS_ne : S.Nonempty := ⟨c₁, hq₁⟩
  have hS_bdd : BddAbove S := by
    refine ⟨c₂, fun r hr ↦ ?_⟩
    exact show r.val ≤ c₂.val from le_of_lt (lt_trans (show r.val < (q : ℝ) from hr) hq₂)
  obtain ⟨s, hs⟩ := exists_isLUB_of_preconnectedSpace hS_ne hS_bdd
  have hc₁s : c₁ ≤ s := hs.1 hq₁
  have hsc₂ : s ≤ c₂ := hs.2 fun r hr ↦
    show r.val ≤ c₂.val from le_of_lt (lt_trans (show r.val < (q : ℝ) from hr) hq₂)
  have has : a < s := lt_of_lt_of_le hac₁ hc₁s
  have hsb : s < b := lt_of_le_of_lt hsc₂ hc₂b
  have hnotMin : ¬ IsMin s := fun hmin ↦ not_lt_of_ge (hmin has.le) has
  have hnotMax : ¬ IsMax s := fun hmax ↦ not_lt_of_ge (hmax hsb.le) hsb
  exact ⟨s, ⟨hnotMin, hnotMax, q, hs⟩, has, hsb⟩

private lemma countable_rationalCuts {X : Type*} [Nonempty X] (f : X → ℝ) :
    (rationalCuts f).Countable := by
  classical
  let x₀ : X := Classical.arbitrary X
  let fallback : RangeOrder f := ⟨f x₀, Set.mem_range_self x₀⟩
  let cutChoice : ℚ → RangeOrder f := fun q ↦
    if h : ∃ s : RangeOrder f, IsLUB {r : RangeOrder f | r.val < q} s then
      Classical.choose h
    else fallback
  refine (Set.countable_range cutChoice).mono ?_
  rintro s ⟨_, _, q, hq⟩
  have hex : ∃ s' : RangeOrder f, IsLUB {r : RangeOrder f | r.val < q} s' := ⟨s, hq⟩
  refine ⟨q, ?_⟩
  simp only [cutChoice, hex, dite_true]
  exact (Classical.choose_spec hex).unique hq

private lemma exists_strictMono_continuous_rangeOrder {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {f : X → ℝ} (hf : IsPseudoContinuous f)
    (hnonconst : ∃ x₀ y₀ : X, f x₀ ≠ f y₀) :
    ∃ g : RangeOrder f → ℝ, StrictMono g ∧ Continuous g := by
  classical
  let φ : X → RangeOrder f := fun x ↦ ⟨f x, Set.mem_range_self x⟩
  have hφ_cont : Continuous φ := by
    rw [OrderTopology.continuous_iff]
    rintro ⟨y, x, rfl⟩
    refine ⟨?_, ?_⟩
    · change IsOpen {x' : X | f x < f x'}
      exact hf.2.isOpen_gt x
    · change IsOpen {x' : X | f x' < f x}
      exact hf.1.isOpen_lt x
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hConnR : ConnectedSpace (RangeOrder f) := hφ_surj.connectedSpace hφ_cont
  obtain ⟨x₀, y₀, hne⟩ := hnonconst
  have hpair : ∃ a b : RangeOrder f, a < b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨φ x₀, φ y₀, hlt⟩
    · exact ⟨φ y₀, φ x₀, hgt⟩
  let Dset : Set (RangeOrder f) := rationalCuts f
  let D := ↑Dset
  have hD_count : Countable D := (countable_rationalCuts f).to_subtype
  have hD_ne : Nonempty D := by
    obtain ⟨a, b, hab⟩ := hpair
    obtain ⟨d, hd, _, _⟩ := exists_mem_rationalCuts_between hab
    exact ⟨⟨d, hd⟩⟩
  have hD_dense : DenselyOrdered D := by
    refine ⟨fun ⟨d₁, _⟩ ⟨d₂, _⟩ hlt ↦ ?_⟩
    obtain ⟨d, hd, h₁, h₂⟩ := exists_mem_rationalCuts_between (show d₁ < d₂ from hlt)
    exact ⟨⟨d, hd⟩, h₁, h₂⟩
  have hD_noMin : NoMinOrder D := by
    refine ⟨fun ⟨d, hd⟩ ↦ ?_⟩
    have hnotMin : ¬ IsMin d := hd.1
    have hex : ∃ a : RangeOrder f, a < d := by
      by_contra! hall
      exact hnotMin fun x _ ↦ hall x
    obtain ⟨a, had⟩ := hex
    obtain ⟨d', hd', _, hlt⟩ := exists_mem_rationalCuts_between had
    exact ⟨⟨d', hd'⟩, hlt⟩
  have hD_noMax : NoMaxOrder D := by
    refine ⟨fun ⟨d, hd⟩ ↦ ?_⟩
    have hnotMax : ¬ IsMax d := hd.2.1
    have hex : ∃ b : RangeOrder f, d < b := by
      by_contra! hall
      exact hnotMax fun x _ ↦ hall x
    obtain ⟨b, hdb⟩ := hex
    obtain ⟨d', hd', hlt, _⟩ := exists_mem_rationalCuts_between hdb
    exact ⟨⟨d', hd'⟩, hlt⟩
  have hIoo_ne : Nonempty (Set.Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense D (Set.Ioo (0 : ℚ) 1)
  let S : RangeOrder f → Set ℝ := fun r ↦
    insert (0 : ℝ) {x : ℝ | ∃ d : D, d.val ≤ r ∧ ((e d).val : ℝ) = x}
  let g : RangeOrder f → ℝ := fun r ↦ sSup (S r)
  have hS_ne : ∀ r, (S r).Nonempty := fun r ↦ ⟨0, Set.mem_insert 0 _⟩
  have hS_le_one : ∀ r x, x ∈ S r → x ≤ 1 := by
    intro r x hx
    rcases hx with rfl | ⟨d, _, rfl⟩
    · exact zero_le_one
    · exact_mod_cast (e d).property.2.le
  have hS_bdd : ∀ r, BddAbove (S r) := fun r ↦ ⟨1, hS_le_one r⟩
  have hg_nonneg : ∀ r, 0 ≤ g r := fun r ↦ le_csSup (hS_bdd r) (Set.mem_insert 0 _)
  have hg_le_one : ∀ r, g r ≤ 1 := fun r ↦ csSup_le (hS_ne r) (hS_le_one r)
  have hval_le_g : ∀ {d : D} {r : RangeOrder f}, d.val ≤ r → ((e d).val : ℝ) ≤ g r :=
    fun {d r} hdr ↦ le_csSup (hS_bdd r) (Set.mem_insert_of_mem 0 ⟨d, hdr, rfl⟩)
  have hg_coe_le : ∀ d : D, g d.val ≤ ((e d).val : ℝ) := by
    intro d
    refine csSup_le (hS_ne d.val) fun x hx ↦ ?_
    rcases hx with rfl | ⟨d₁, hd₁, rfl⟩
    · exact_mod_cast (e d).property.1.le
    · have hd_le : d₁ ≤ d := hd₁
      exact_mod_cast show (e d₁).val ≤ (e d).val from e.monotone hd_le
  have hg_strict : StrictMono g := by
    intro r₁ r₂ hr
    obtain ⟨d₁, hd₁, hr₁d₁, hd₁r₂⟩ := exists_mem_rationalCuts_between hr
    obtain ⟨d₂, hd₂, hd₁₂, hd₂r₂⟩ := exists_mem_rationalCuts_between hd₁r₂
    let d₁' : D := ⟨d₁, hd₁⟩
    let d₂' : D := ⟨d₂, hd₂⟩
    have hleft : g r₁ ≤ ((e d₁').val : ℝ) := by
      refine csSup_le (hS_ne r₁) fun x hx ↦ ?_
      rcases hx with rfl | ⟨d, hdr, rfl⟩
      · exact_mod_cast (e d₁').property.1.le
      · have hdd₁ : d ≤ d₁' := show d.val ≤ d₁'.val from le_of_lt (lt_of_le_of_lt hdr hr₁d₁)
        exact_mod_cast show (e d).val ≤ (e d₁').val from e.monotone hdd₁
    have hmid : ((e d₁').val : ℝ) < ((e d₂').val : ℝ) := by
      exact_mod_cast show (e d₁').val < (e d₂').val from e.strictMono hd₁₂
    have hright : ((e d₂').val : ℝ) ≤ g r₂ := hval_le_g hd₂r₂.le
    exact lt_of_le_of_lt hleft (lt_of_lt_of_le hmid hright)
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun r₀ ↦ tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨y, hyS, hay⟩ := exists_lt_of_lt_csSup (hS_ne r₀) ha
      rcases hyS with rfl | ⟨d, hdr₀, rfl⟩
      · exact Filter.Eventually.of_forall fun r ↦ lt_of_lt_of_le hay (hg_nonneg r)
      · have hmax_lt : max a 0 < ((e d).val : ℝ) :=
          max_lt hay (by exact_mod_cast (e d).property.1)
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hmax_lt
        have hq0 : 0 < q := by
          exact_mod_cast lt_of_le_of_lt (le_max_right a 0) hq_lo
        have hq1 : q < 1 := by
          have hed1 : ((e d).val : ℝ) < 1 := by exact_mod_cast (e d).property.2
          exact_mod_cast lt_trans hq_hi hed1
        let q' : Set.Ioo (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
        let d' : D := e.symm q'
        have hd'_lt_d : d' < d := by
          rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]
          exact_mod_cast hq_hi
        have hd'_lt_r₀ : d'.val < r₀ := lt_of_lt_of_le hd'_lt_d hdr₀
        refine (lt_mem_nhds hd'_lt_r₀).mono fun r hr ↦ ?_
        have h_eq : (q : ℝ) = ((e d').val : ℝ) := by
          simp [d', q']
        have haq : a < ((e d').val : ℝ) := by
          rw [← h_eq]
          exact lt_of_le_of_lt (le_max_left a 0) hq_lo
        exact lt_of_lt_of_le haq (lt_of_le_of_lt (hval_le_g le_rfl) (hg_strict hr)).le
    · by_cases hmax : IsMax r₀
      · refine Filter.Eventually.of_forall fun r ↦ ?_
        exact lt_of_le_of_lt (hg_strict.monotone (hmax.isTop r)) hb
      · have hex : ∃ r₁ : RangeOrder f, r₀ < r₁ := by
          by_contra! hall
          exact hmax fun x _ ↦ hall x
        obtain ⟨r₁, hr₀₁⟩ := hex
        have hg_lt_one : g r₀ < 1 := lt_of_lt_of_le (hg_strict hr₀₁) (hg_le_one r₁)
        have hlt_min : g r₀ < min b 1 := lt_min hb hg_lt_one
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt_min
        have hq0 : 0 < q := by
          exact_mod_cast lt_of_le_of_lt (hg_nonneg r₀) hq_lo
        have hq1 : q < 1 := by
          exact_mod_cast lt_of_lt_of_le hq_hi (min_le_right b 1)
        let d : D := e.symm ⟨q, hq0, hq1⟩
        have hr₀_lt_d : r₀ < d.val := by
          refine lt_of_not_ge fun hdr₀ ↦ ?_
          have hle : ((e d).val : ℝ) ≤ g r₀ := hval_le_g hdr₀
          have heq : ((e d).val : ℝ) = (q : ℝ) := by simp [d]
          rw [heq] at hle
          exact not_lt_of_ge hle hq_lo
        refine (gt_mem_nhds hr₀_lt_d).mono fun r hr ↦ ?_
        have hgd : g d.val ≤ (q : ℝ) := by
          have heq : ((e d).val : ℝ) = (q : ℝ) := by simp [d]
          simpa [heq] using hg_coe_le d
        exact (hg_strict hr).trans_le (hgd.trans (hq_hi.le.trans (min_le_left b 1)))
  exact ⟨g, hg_strict, hg_cont⟩

/-- **Scalzo's representation theorem**: on a connected topological space $X$, a real-valued
function $f : X \to \mathbb{R}$ is pseudo-continuous if and only if there exist a continuous
function $u : X \to \mathbb{R}$ and a strictly increasing function
$h : \mathrm{range}(u) \to \mathbb{R}$ such that $f(x) = h(u(x))$ for all $x \in X$. -/
theorem isPseudoContinuous_iff_exists_continuous_strictMono
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {f : X → ℝ} :
    IsPseudoContinuous f ↔
      ∃ (u : X → ℝ) (h : Set.range u → ℝ),
        Continuous u ∧ StrictMono h ∧ ∀ x : X, f x = h ⟨u x, Set.mem_range_self x⟩ := by
  constructor
  · intro hf
    by_cases hconst : ∀ x y : X, f x = f y
    · refine ⟨fun _ ↦ 0, fun _ ↦ f (Classical.arbitrary X), continuous_const, ?_, ?_⟩
      · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hlt
        exact (lt_irrefl (0 : ℝ) hlt).elim
      · intro x
        exact hconst x (Classical.arbitrary X)
    · push Not at hconst
      obtain ⟨g, hg_strict, hg_cont⟩ := exists_strictMono_continuous_rangeOrder hf hconst
      let φ : X → RangeOrder f := fun x ↦ ⟨f x, Set.mem_range_self x⟩
      have hφ_cont : Continuous φ := by
        rw [OrderTopology.continuous_iff]
        rintro ⟨y, x, rfl⟩
        exact ⟨hf.2.isOpen_gt x, hf.1.isOpen_lt x⟩
      let u : X → ℝ := g ∘ φ
      have hu_cont : Continuous u := hg_cont.comp hφ_cont
      classical
      let h : Set.range u → ℝ := fun y ↦ f (Classical.choose y.property)
      refine ⟨u, h, hu_cont, ?_, ?_⟩
      · rintro y₁ y₂ hy
        have hx₁ : u (Classical.choose y₁.property) = y₁.val := Classical.choose_spec y₁.property
        have hx₂ : u (Classical.choose y₂.property) = y₂.val := Classical.choose_spec y₂.property
        have hlt_u : u (Classical.choose y₁.property) < u (Classical.choose y₂.property) := by
          simpa [hx₁, hx₂] using hy
        exact hg_strict.lt_iff_lt.mp hlt_u
      · intro x
        have hmem : u x ∈ Set.range u := Set.mem_range_self x
        have hx : u (Classical.choose hmem) = u x := Classical.choose_spec hmem
        have hφ_eq : φ (Classical.choose hmem) = φ x := hg_strict.injective hx
        exact (congrArg RangeOrder.val hφ_eq).symm
  · rintro ⟨u, h, hu, hh, hfac⟩
    exact (IsPseudoContinuous.of_continuous hu |>.comp_strictMono_range hh).congr
      fun x ↦ (hfac x).symm

/-- Order-equivalent continuous utility corollary of Scalzo's representation theorem: for any
pseudo-continuous function $f : X \to \mathbb{R}$ on a connected space $X$, there exists a
continuous function $u : X \to \mathbb{R}$ representing the exact same order relations on $X$. -/
theorem exists_continuous_order_equiv_of_isPseudoContinuous
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {f : X → ℝ} (hf : IsPseudoContinuous f) :
    ∃ u : X → ℝ, Continuous u ∧
      (∀ x y : X, u x ≤ u y ↔ f x ≤ f y) ∧
      (∀ x y : X, u x < u y ↔ f x < f y) := by
  obtain ⟨u, h, hu, hh, hfac⟩ := isPseudoContinuous_iff_exists_continuous_strictMono.mp hf
  refine ⟨u, hu, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hfac x, hfac y]
    exact (hh.le_iff_le (a := ⟨u x, Set.mem_range_self x⟩)
      (b := ⟨u y, Set.mem_range_self y⟩)).symm
  · rw [hfac x, hfac y]
    exact (hh.lt_iff_lt (a := ⟨u x, Set.mem_range_self x⟩)
      (b := ⟨u y, Set.mem_range_self y⟩)).symm

end ScalzoRepresentation

section SeparationWitnesses

private lemma not_mem_nhds_zero_of_pos_bad {P : ℝ → Prop}
    (hbad : ∀ ε : ℝ, 0 < ε → ¬ P (ε / 2)) : {x : ℝ | P x} ∉ 𝓝 (0 : ℝ) := by
  intro hmem
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hmem
  have hdist : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]
    exact half_lt_self hεpos
  exact hbad ε hεpos (hε hdist)

private lemma not_mem_nhds_zero_of_neg_bad {P : ℝ → Prop}
    (hbad : ∀ ε : ℝ, 0 < ε → ¬ P (-(ε / 2))) : {x : ℝ | P x} ∉ 𝓝 (0 : ℝ) := by
  intro hmem
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hmem
  have hdist : dist (-(ε / 2)) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hεpos)]
    exact half_lt_self hεpos
  exact hbad ε hεpos (hε hdist)

/-- The jump function $x \mapsto \text{if } x \le 0 \text{ then } x \text{ else } x + 1$ is
pseudo-continuous. -/
theorem isPseudoContinuous_jump_at_zero :
    IsPseudoContinuous (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) := by
  have hmono : StrictMono (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) := by
    intro a b hab
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp [ha, hb] <;> linarith
  exact (IsPseudoContinuous.of_continuous continuous_id).comp_strictMono hmono

/-- The jump function $x \mapsto \text{if } x \le 0 \text{ then } x \text{ else } x + 1$ is not
upper semicontinuous. -/
theorem not_upperSemicontinuous_jump_at_zero :
    ¬ UpperSemicontinuous (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) := by
  intro husc
  have hopen := husc.isOpen_preimage (1 / 2 : ℝ)
  have h0 : (0 : ℝ) ∈ (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) ⁻¹' Iio (1 / 2) := by
    norm_num
  have hnhds : {x : ℝ | (if x ≤ 0 then x else x + 1) < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds h0
  refine not_mem_nhds_zero_of_pos_bad (fun ε hε hbad ↦ ?_) hnhds
  have hnot : ¬ ε / 2 ≤ 0 := not_le.mpr (half_pos hε)
  simp [hnot] at hbad
  linarith

/-- The jump function $x \mapsto \text{if } x \le 0 \text{ then } x \text{ else } x + 1$ is not
continuous. -/
theorem not_continuous_jump_at_zero :
    ¬ Continuous (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) :=
  fun hc ↦ not_upperSemicontinuous_jump_at_zero hc.upperSemicontinuous

/-- Note that $x \mapsto \text{if } x \le 0 \text{ then } x \text{ else } x + 1$ is lower
semicontinuous (so it separates pseudo-continuity from upper semicontinuity and continuity). -/
theorem lowerSemicontinuous_jump_at_zero :
    LowerSemicontinuous (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy0 : y < 0
  · have hset : (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) ⁻¹' Ioi y = Ioi y := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      by_cases hx : x ≤ 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    rw [hset]
    exact isOpen_Ioi
  · by_cases hy1 : y ≤ 1
    · have hset : (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) ⁻¹' Ioi y = Ioi 0 := by
        ext x
        simp only [mem_preimage, mem_Ioi]
        by_cases hx : x ≤ 0
        · simp only [hx, ↓reduceIte]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        · simp only [hx, ↓reduceIte]
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      rw [hset]
      exact isOpen_Ioi
    · have hset : (fun x : ℝ ↦ if x ≤ 0 then x else x + 1) ⁻¹' Ioi y = Ioi (y - 1) := by
        ext x
        simp only [mem_preimage, mem_Ioi]
        by_cases hx : x ≤ 0
        · simp only [hx, ↓reduceIte]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        · simp only [hx, ↓reduceIte]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hset]
      exact isOpen_Ioi

/-- The left-strict jump function $x \mapsto \text{if } x < 0 \text{ then } x \text{ else } x + 1$
is pseudo-continuous. -/
theorem isPseudoContinuous_left_jump_at_zero :
    IsPseudoContinuous (fun x : ℝ ↦ if x < 0 then x else x + 1) := by
  have hmono : StrictMono (fun x : ℝ ↦ if x < 0 then x else x + 1) := by
    intro a b hab
    by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb] <;> linarith
  exact (IsPseudoContinuous.of_continuous continuous_id).comp_strictMono hmono

/-- The left-strict jump function $x \mapsto \text{if } x < 0 \text{ then } x \text{ else } x + 1$
is not lower semicontinuous. -/
theorem not_lowerSemicontinuous_left_jump_at_zero :
    ¬ LowerSemicontinuous (fun x : ℝ ↦ if x < 0 then x else x + 1) := by
  intro hlsc
  have hopen := hlsc.isOpen_preimage (1 / 2 : ℝ)
  have h0 : (0 : ℝ) ∈ (fun x : ℝ ↦ if x < 0 then x else x + 1) ⁻¹' Ioi (1 / 2) := by
    norm_num
  have hnhds : {x : ℝ | (1 / 2 : ℝ) < if x < 0 then x else x + 1} ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds h0
  refine not_mem_nhds_zero_of_neg_bad (fun ε hε hbad ↦ ?_) hnhds
  have hneg : -(ε / 2) < 0 := neg_lt_zero.mpr (half_pos hε)
  simp [hneg] at hbad
  linarith

/-- The two-sided jump function sending $x < 0$ to $x - 1$, $0$ to $0$, and $x > 0$ to $x + 1$ is
pseudo-continuous. -/
theorem isPseudoContinuous_two_sided_jump :
    IsPseudoContinuous (fun x : ℝ ↦ if x < 0 then x - 1 else if x = 0 then 0 else x + 1) := by
  have hmono : StrictMono (fun x : ℝ ↦ if x < 0 then x - 1 else if x = 0 then 0 else x + 1) := by
    intro a b hab
    by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
      simp [ha, hb, ha0, hb0] <;> linarith
  exact (IsPseudoContinuous.of_continuous continuous_id).comp_strictMono hmono

/-- The two-sided jump function fails upper semicontinuity. -/
theorem not_upperSemicontinuous_two_sided_jump :
    ¬ UpperSemicontinuous (fun x : ℝ ↦ if x < 0 then x - 1 else if x = 0 then 0 else x + 1) := by
  intro husc
  have hopen := husc.isOpen_preimage (1 / 2 : ℝ)
  have h0 :
      (0 : ℝ) ∈ (fun x : ℝ ↦ if x < 0 then x - 1 else if x = 0 then 0 else x + 1) ⁻¹' Iio (1 / 2) :=
    by norm_num
  have hnhds :
      {x : ℝ | (if x < 0 then x - 1 else if x = 0 then 0 else x + 1) < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds h0
  refine not_mem_nhds_zero_of_pos_bad (fun ε hε hbad ↦ ?_) hnhds
  have hnotlt : ¬ ε / 2 < 0 := not_lt.mpr (half_pos hε).le
  have hne : ε / 2 ≠ 0 := (half_pos hε).ne'
  simp [hnotlt, hne] at hbad
  linarith

/-- The two-sided jump function fails lower semicontinuity. -/
theorem not_lowerSemicontinuous_two_sided_jump :
    ¬ LowerSemicontinuous (fun x : ℝ ↦ if x < 0 then x - 1 else if x = 0 then 0 else x + 1) := by
  intro hlsc
  have hopen := hlsc.isOpen_preimage (-1 / 2 : ℝ)
  have h0 :
      (0 : ℝ) ∈
        (fun x : ℝ ↦ if x < 0 then x - 1 else if x = 0 then 0 else x + 1) ⁻¹' Ioi (-1 / 2) := by
    norm_num
  have hnhds :
      {x : ℝ | (-1 / 2 : ℝ) < if x < 0 then x - 1 else if x = 0 then 0 else x + 1} ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds h0
  refine not_mem_nhds_zero_of_neg_bad (fun ε hε hbad ↦ ?_) hnhds
  have hlt : -(ε / 2) < 0 := neg_lt_zero.mpr (half_pos hε)
  simp [hlt] at hbad
  linarith

/-- The two-sided jump function fails continuity. -/
theorem not_continuous_two_sided_jump :
    ¬ Continuous (fun x : ℝ ↦ if x < 0 then x - 1 else if x = 0 then 0 else x + 1) :=
  fun hc ↦ not_upperSemicontinuous_two_sided_jump hc.upperSemicontinuous

/-- The unit step function $x \mapsto \text{if } x \le 0 \text{ then } 0 \text{ else } 1$ fails
upper pseudo-continuity. -/
theorem not_isUpperPseudoContinuous_unit_step :
    ¬ IsUpperPseudoContinuous (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) := by
  intro hupc
  have hopen := hupc.isOpen_lt (1 : ℝ)
  have h0 : (0 : ℝ) ∈ {x : ℝ | (if x ≤ 0 then (0 : ℝ) else 1) < (if (1 : ℝ) ≤ 0 then 0 else 1)} :=
    by norm_num
  refine not_mem_nhds_zero_of_pos_bad (fun ε hε hbad ↦ ?_) (hopen.mem_nhds h0)
  have hnot : ¬ ε / 2 ≤ 0 := not_le.mpr (half_pos hε)
  simp only [hnot, ↓reduceIte] at hbad
  norm_num at hbad

/-- The unit step function $x \mapsto \text{if } x \le 0 \text{ then } 0 \text{ else } 1$ fails
pseudo-continuity. -/
theorem not_isPseudoContinuous_unit_step :
    ¬ IsPseudoContinuous (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) :=
  fun hpc ↦ not_isUpperPseudoContinuous_unit_step hpc.1

/-- The unit step function $x \mapsto \text{if } x \le 0 \text{ then } 0 \text{ else } 1$ is lower
pseudo-continuous (separating `IsLowerPseudoContinuous` from `IsUpperPseudoContinuous` and
`IsPseudoContinuous`). -/
theorem isLowerPseudoContinuous_unit_step :
    IsLowerPseudoContinuous (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 1) := by
  rw [isLowerPseudoContinuous_iff_isOpen]
  intro y
  by_cases hy : y ≤ 0
  · have hset :
        {x : ℝ | (if y ≤ 0 then (0 : ℝ) else 1) < if x ≤ 0 then 0 else 1} = Ioi 0 := by
      ext x
      by_cases hx : x ≤ 0 <;> simp [hy, hx, not_le.mp]
    rw [hset]
    exact isOpen_Ioi
  · have hset :
        {x : ℝ | (if y ≤ 0 then (0 : ℝ) else 1) < if x ≤ 0 then 0 else 1} = ∅ := by
      ext x
      by_cases hx : x ≤ 0 <;> simp [hy, hx]
    rw [hset]
    exact isOpen_empty

end SeparationWitnesses

end PaperLib.PseudoContinuity
