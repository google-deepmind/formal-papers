module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Ordered-Module Cones, $R$-Metric Spaces, Comparison Functions, and Condition (C)

This module establishes the core definitions and basic API for cones in topological modules over
partially ordered rings, $R$-metric spaces taking values in such cones, cone convergence and
completeness, geometric-series ring elements, weak compatibility, comparison functions, and
condition $(C)$ contractions.

## Main definitions

* `PaperLib.ModuleMetric.IsModuleCone`, `PaperLib.ModuleMetric.coneLE`,
  `PaperLib.ModuleMetric.coneLT`, `PaperLib.ModuleMetric.coneLL`,
  `PaperLib.ModuleMetric.IsModuleCone.toPartialOrder`: ordered-module cones, induced cone
  orderings, and the cone-induced partial order structure.
* `PaperLib.ModuleMetric.IsRMetric`, `PaperLib.ModuleMetric.TendstoCone`,
  `PaperLib.ModuleMetric.IsCauchyCone`, `PaperLib.ModuleMetric.IsCompleteRMetric`,
  `PaperLib.ModuleMetric.IsCompleteRMetricSubset`: cone-valued $R$-metric spaces, cone
  convergence, cone-Cauchy sequences, and completeness.
* `PaperLib.ModuleMetric.IsGeomSeriesRingElem`, `PaperLib.ModuleMetric.IsCoincidencePoint`,
  `PaperLib.ModuleMetric.IsPointOfCoincidence`, `PaperLib.ModuleMetric.WeaklyCompatible`,
  `PaperLib.ModuleMetric.IsComparisonFun`, `PaperLib.ModuleMetric.IsComparisonContraction`:
  geometric-series ring elements, coincidence and weak compatibility predicates, comparison
  functions on cones, and condition $(C)$ contractions.

## Main results

* `PaperLib.ModuleMetric.coneLE_refl`, `PaperLib.ModuleMetric.coneLE_antisymm`,
  `PaperLib.ModuleMetric.coneLE_trans`, `PaperLib.ModuleMetric.coneLE_add_iff_left`,
  `PaperLib.ModuleMetric.coneLE_add_iff_right`, `PaperLib.ModuleMetric.coneLE_smul`: order
  calculus for cones in topological modules.
* `PaperLib.ModuleMetric.isModuleCone_Ici_real`,
  `PaperLib.ModuleMetric.not_isModuleCone_univ_real`,
  `PaperLib.ModuleMetric.not_isModuleCone_singleton_zero_real`: positive and negative real-line
  cone witnesses.
* `PaperLib.ModuleMetric.isCompleteRMetric_iff_univ`,
  `PaperLib.ModuleMetric.isCompleteRMetricSubset_univ`: equivalence of global completeness with
  completeness of `Set.univ`.
* `PaperLib.ModuleMetric.IsComparisonFun.coneLE_self`,
  `PaperLib.ModuleMetric.IsComparisonContraction.cases`: weak decrease of comparison functions and
  three-way disjunction characterization of condition $(C)$.

## References

* Long-Guang Huang and Xian Zhang, *Cone metric spaces and fixed point theorems of contractive
  mappings*, J. Math. Anal. Appl. **332** (2006), 1468–1476, `doi:10.1016/j.jmaa.2005.03.087`.
* M. Abbas and G. Jungck, *Common fixed point results for noncommuting mappings without continuity
  in cone metric spaces*, J. Math. Anal. Appl. **341** (2007), 416–420,
  `doi:10.1016/j.jmaa.2007.09.070`.
* Sh. Rezapour and R. Hamlbarani, *Some notes on the paper "Cone metric spaces and fixed point
  theorems of contractive mappings"*, J. Math. Anal. Appl. **345** (2008), 719–724,
  `doi:10.1016/j.jmaa.2008.04.049`.
* Hao Liu and Shaoyuan Xu, *Cone metric spaces with Banach algebras and fixed point theorems of
  generalized Lipschitz mappings*, Fixed Point Theory Appl. **2013**, 320,
  `doi:10.1186/1687-1812-2013-320`.
* Vasile Berinde, *Iterative Approximation of Fixed Points*, Lecture Notes in Mathematics **1912**,
  Springer, 2007, `doi:10.1007/978-3-540-72234-2`.
* Kazimierz Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University
  Press, 1990, `doi:10.1017/cbo9780511526152`.
* Ion Olaru, *Some common fixed points results on metric spaces over topological modules*,
  arXiv:1111.4537 (2011) (source licensed under CC BY 3.0).
-/

public section
open scoped Pointwise

namespace PaperLib.ModuleMetric

/-! ### 1. Ordered-module cones and cone orderings (`sec:fp-mm-defs-cone`) -/

section ModuleCone

/-- A subset `P ⊆ E` of a topological `R`-module over a partially ordered ring `R` is an
**ordered-module cone** if `P` is closed, nonempty, distinct from `{0}`, closed under nonnegative
`R`-linear combinations `a • x + b • y`, and pointed (`P ∩ (-P) = {0}`). -/
@[expose]
def IsModuleCone (R : Type*) {E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] (P : Set E) : Prop :=
  IsClosed P ∧ P.Nonempty ∧ P ≠ {(0 : E)} ∧
    (∀ a b : R, 0 ≤ a → 0 ≤ b → ∀ x ∈ P, ∀ y ∈ P, a • x + b • y ∈ P) ∧
    P ∩ (-P) = {(0 : E)}

/-- Definitional expansion of `PaperLib.ModuleMetric.IsModuleCone`. -/
theorem isModuleCone_def (R : Type*) {E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] (P : Set E) :
    IsModuleCone R P =
      (IsClosed P ∧ P.Nonempty ∧ P ≠ {(0 : E)} ∧
        (∀ a b : R, 0 ≤ a → 0 ≤ b → ∀ x ∈ P, ∀ y ∈ P, a • x + b • y ∈ P) ∧
        P ∩ (-P) = {(0 : E)}) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsModuleCone`. -/
@[grind =]
theorem isModuleCone_iff {R E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] {P : Set E} :
    IsModuleCone R P ↔
      IsClosed P ∧ P.Nonempty ∧ P ≠ {(0 : E)} ∧
        (∀ a b : R, 0 ≤ a → 0 ≤ b → ∀ x ∈ P, ∀ y ∈ P, a • x + b • y ∈ P) ∧
        P ∩ (-P) = {(0 : E)} :=
  Iff.rfl

section Projections

variable {R E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
  [Module R E] [TopologicalSpace E] {P : Set E}

/-- An ordered-module cone is closed in `E`. -/
theorem IsModuleCone.isClosed (hP : IsModuleCone R P) : IsClosed P :=
  hP.1

/-- An ordered-module cone is nonempty. -/
theorem IsModuleCone.nonempty (hP : IsModuleCone R P) : P.Nonempty :=
  hP.2.1

/-- An ordered-module cone is not equal to `{0}`. -/
theorem IsModuleCone.ne_singleton_zero (hP : IsModuleCone R P) : P ≠ {(0 : E)} :=
  hP.2.2.1

/-- An ordered-module cone is closed under nonnegative `R`-linear combinations. -/
theorem IsModuleCone.smul_add_smul_mem (hP : IsModuleCone R P) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    a • x + b • y ∈ P :=
  hP.2.2.2.1 a b ha hb x hx y hy

/-- The intersection of an ordered-module cone with its negation is `{0}`. -/
theorem IsModuleCone.inter_neg_eq_singleton_zero (hP : IsModuleCone R P) :
    P ∩ (-P) = {(0 : E)} :=
  hP.2.2.2.2

/-- Zero belongs to every ordered-module cone. -/
theorem IsModuleCone.zero_mem (hP : IsModuleCone R P) : (0 : E) ∈ P := by
  obtain ⟨x, hx⟩ := hP.nonempty
  simpa using hP.smul_add_smul_mem (le_refl (0 : R)) (le_refl (0 : R)) hx hx

/-- Every ordered-module cone contains a nonzero element. -/
theorem IsModuleCone.exists_ne_zero (hP : IsModuleCone R P) : ∃ x ∈ P, x ≠ 0 := by
  have hsub : {(0 : E)} ⊂ P :=
    ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hP.zero_mem, hP.ne_singleton_zero.symm⟩
  obtain ⟨x, hxP, hx0⟩ := Set.exists_of_ssubset hsub
  exact ⟨x, hxP, by simpa using hx0⟩

/-- An ordered-module cone is closed under nonnegative scalar multiplication. -/
theorem IsModuleCone.smul_mem (hP : IsModuleCone R P) {a : R} (ha : 0 ≤ a) {x : E}
    (hx : x ∈ P) : a • x ∈ P := by
  simpa using hP.smul_add_smul_mem ha (le_refl (0 : R)) hx hx

/-- Pointedness of an ordered-module cone: if `x ∈ P` and `-x ∈ P`, then `x = 0`. -/
theorem IsModuleCone.eq_zero_of_mem_of_neg_mem (hP : IsModuleCone R P) {x : E}
    (hx : x ∈ P) (hnx : -x ∈ P) : x = 0 := by
  have hmem : x ∈ P ∩ (-P) := ⟨hx, by simpa using hnx⟩
  simpa [hP.inter_neg_eq_singleton_zero] using hmem

/-- For `x` in an ordered-module cone `P`, `-x ∈ P` if and only if `x = 0`. -/
theorem IsModuleCone.neg_mem_iff (hP : IsModuleCone R P) {x : E} (hx : x ∈ P) :
    -x ∈ P ↔ x = 0 :=
  ⟨fun hnx ↦ hP.eq_zero_of_mem_of_neg_mem hx hnx, fun h ↦ by simpa [h] using hP.zero_mem⟩

end Projections

/-- An ordered-module cone over an ordered ring is closed under addition. -/
theorem IsModuleCone.add_mem {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) : x + y ∈ P := by
  simpa using hP.smul_add_smul_mem zero_le_one zero_le_one hx hy

/-- The **cone preorder relation** `x ≤_P y`, defined by `y - x ∈ P`. -/
@[expose]
def coneLE {E : Type*} [Sub E] (P : Set E) (x y : E) : Prop :=
  y - x ∈ P

/-- Definitional expansion of `PaperLib.ModuleMetric.coneLE`. -/
theorem coneLE_def {E : Type*} [Sub E] (P : Set E) (x y : E) :
    coneLE P x y = (y - x ∈ P) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.coneLE`. -/
@[simp, grind =]
theorem coneLE_iff {E : Type*} [Sub E] {P : Set E} {x y : E} :
    coneLE P x y ↔ y - x ∈ P :=
  Iff.rfl

/-- The **strict cone order relation** `x <_P y`, defined by `coneLE P x y ∧ x ≠ y`. -/
@[expose]
def coneLT {E : Type*} [Sub E] (P : Set E) (x y : E) : Prop :=
  coneLE P x y ∧ x ≠ y

/-- Definitional expansion of `PaperLib.ModuleMetric.coneLT`. -/
theorem coneLT_def {E : Type*} [Sub E] (P : Set E) (x y : E) :
    coneLT P x y = (coneLE P x y ∧ x ≠ y) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.coneLT`. -/
@[simp, grind =]
theorem coneLT_iff {E : Type*} [Sub E] {P : Set E} {x y : E} :
    coneLT P x y ↔ coneLE P x y ∧ x ≠ y :=
  Iff.rfl

/-- The **interior cone order relation** `x ≪_P y`, defined by `y - x ∈ interior P`. -/
@[expose]
def coneLL {E : Type*} [Sub E] [TopologicalSpace E] (P : Set E) (x y : E) : Prop :=
  y - x ∈ interior P

/-- Definitional expansion of `PaperLib.ModuleMetric.coneLL`. -/
theorem coneLL_def {E : Type*} [Sub E] [TopologicalSpace E] (P : Set E) (x y : E) :
    coneLL P x y = (y - x ∈ interior P) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.coneLL`. -/
@[simp, grind =]
theorem coneLL_iff {E : Type*} [Sub E] [TopologicalSpace E] {P : Set E} {x y : E} :
    coneLL P x y ↔ y - x ∈ interior P :=
  Iff.rfl

/-- Characterization of `coneLE P 0 y` as membership `y ∈ P`. -/
theorem coneLE_zero_iff {E : Type*} [SubNegZeroMonoid E] {P : Set E} {y : E} :
    coneLE P 0 y ↔ y ∈ P := by
  rw [coneLE_iff, sub_zero]

/-- Characterization of `coneLT P 0 y` as `y ∈ P ∧ y ≠ 0`. -/
theorem coneLT_zero_iff {E : Type*} [SubNegZeroMonoid E] {P : Set E} {y : E} :
    coneLT P 0 y ↔ y ∈ P ∧ y ≠ 0 := by
  rw [coneLT_iff, coneLE_zero_iff, ne_comm]

/-- Characterization of `coneLL P 0 y` as interior membership `y ∈ interior P`. -/
theorem coneLL_zero_iff {E : Type*} [SubNegZeroMonoid E] [TopologicalSpace E]
    {P : Set E} {y : E} : coneLL P 0 y ↔ y ∈ interior P := by
  rw [coneLL_iff, sub_zero]

/-- Reflexivity of `coneLE P` when `P` is an ordered-module cone. -/
theorem coneLE_refl {R E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P) (x : E) :
    coneLE P x x := by
  rw [coneLE_iff, sub_self]
  exact hP.zero_mem

/-- Antisymmetry of `coneLE P` when `P` is an ordered-module cone. -/
theorem coneLE_antisymm {R E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P) {x y : E}
    (hxy : coneLE P x y) (hyx : coneLE P y x) : x = y := by
  rw [coneLE_iff] at hxy hyx
  have hsub : y - x = 0 := hP.eq_zero_of_mem_of_neg_mem hxy (by simpa [neg_sub] using hyx)
  exact (sub_eq_zero.mp hsub).symm

/-- Transitivity of `coneLE P` when `P` is an ordered-module cone over an ordered ring. -/
theorem coneLE_trans {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P) {x y z : E}
    (hxy : coneLE P x y) (hyz : coneLE P y z) : coneLE P x z := by
  rw [coneLE_iff] at hxy hyz ⊢
  simpa [sub_add_sub_cancel] using hP.add_mem hyz hxy

/-- Strict cone order implies weak cone order. -/
theorem coneLE_of_coneLT {E : Type*} [Sub E] {P : Set E} {x y : E}
    (h : coneLT P x y) : coneLE P x y :=
  h.1

/-- Interior cone order implies weak cone order. -/
theorem coneLE_of_coneLL {E : Type*} [Sub E] [TopologicalSpace E] {P : Set E} {x y : E}
    (h : coneLL P x y) : coneLE P x y :=
  interior_subset h

/-- Left translation preserves `coneLE P`. -/
theorem coneLE_add_left {E : Type*} [AddCommGroup E] {P : Set E} {x y : E}
    (h : coneLE P x y) (z : E) : coneLE P (z + x) (z + y) := by
  simpa [coneLE_iff, add_sub_add_left_eq_sub] using h

/-- Right translation preserves `coneLE P`. -/
theorem coneLE_add_right {E : Type*} [AddCommGroup E] {P : Set E} {x y : E}
    (h : coneLE P x y) (z : E) : coneLE P (x + z) (y + z) := by
  simpa [coneLE_iff, add_sub_add_right_eq_sub] using h

/-- Left translation invariance of `coneLE P`. -/
theorem coneLE_add_iff_left {E : Type*} [AddCommGroup E] (P : Set E) (z x y : E) :
    coneLE P (z + x) (z + y) ↔ coneLE P x y := by
  simp [coneLE_iff, add_sub_add_left_eq_sub]

/-- Right translation invariance of `coneLE P`. -/
theorem coneLE_add_iff_right {E : Type*} [AddCommGroup E] (P : Set E) (x y z : E) :
    coneLE P (x + z) (y + z) ↔ coneLE P x y := by
  simp [coneLE_iff, add_sub_add_right_eq_sub]

/-- Multiplication by a nonnegative scalar preserves `coneLE P`. -/
theorem coneLE_smul {R E : Type*} [Ring R] [PartialOrder R] [AddCommGroup E]
    [Module R E] [TopologicalSpace E] {P : Set E} (hP : IsModuleCone R P)
    {a : R} (ha : 0 ≤ a) {x y : E} (hxy : coneLE P x y) :
    coneLE P (a • x) (a • y) := by
  rw [coneLE_iff, ← smul_sub]
  exact hP.smul_mem ha hxy

/-- The partial order on `E` induced by an ordered-module cone `P` (`x ≤ y ↔ coneLE P x y`,
`x < y ↔ coneLT P x y`). Declared as a `def` rather than an `instance` to avoid colliding with
existing partial orders on `E` (such as `Pi.partialOrder`). -/
@[expose, instance_reducible]
def IsModuleCone.toPartialOrder {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] {P : Set E}
    (hP : IsModuleCone R P) : PartialOrder E where
  le := coneLE P
  lt := coneLT P
  le_refl := coneLE_refl hP
  le_trans _ _ _ := coneLE_trans hP
  le_antisymm _ _ := coneLE_antisymm hP
  lt_iff_le_not_ge a b := by
    refine ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, fun hba ↦ hne (coneLE_antisymm hP hab hba)⟩, ?_⟩
    rintro ⟨hab, hn⟩
    exact ⟨hab, fun h ↦ hn (h ▸ coneLE_refl hP b)⟩

/-- Positive witness: `[0, ∞)` is an ordered-module cone in `ℝ` over `ℝ`. -/
theorem isModuleCone_Ici_real : IsModuleCone ℝ (Set.Ici (0 : ℝ)) := by
  refine ⟨isClosed_Ici, ⟨0, Set.mem_Ici.mpr le_rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have hmem : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := h ▸ Set.mem_Ici.mpr zero_le_one
    norm_num at hmem
  · intro a b ha hb x hx y hy
    simp only [Set.mem_Ici] at hx hy ⊢
    rw [smul_eq_mul, smul_eq_mul]
    positivity
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_Ici, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hnx⟩ ↦ le_antisymm (neg_nonneg.mp hnx) hx, fun h ↦ by simp [h]⟩

/-- Negative witness: `Set.univ` is not an ordered-module cone in `ℝ` (fails pointedness). -/
theorem not_isModuleCone_univ_real : ¬ IsModuleCone ℝ (Set.univ : Set ℝ) := by
  intro h
  have hzero := h.eq_zero_of_mem_of_neg_mem (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-(1 : ℝ)))
  exact one_ne_zero hzero

/-- Negative witness: `{0}` is not an ordered-module cone in `ℝ` (fails nontriviality). -/
theorem not_isModuleCone_singleton_zero_real : ¬ IsModuleCone ℝ ({0} : Set ℝ) :=
  fun h ↦ h.ne_singleton_zero rfl

end ModuleCone

/-! ### 2. $R$-metric spaces, Cauchy sequences, and completeness (`sec:fp-mm-defs-rmetric`) -/

section RMetric

/-- A map `d : X → X → E` is an **`R`-metric** with respect to `P : Set E` if `d x y` is
`coneLE P 0`-nonnegative, vanishes iff `x = y`, is symmetric, and satisfies the `coneLE P`
triangle inequality. -/
@[expose]
def IsRMetric {E X : Type*} [AddCommGroup E] (P : Set E) (d : X → X → E) : Prop :=
  (∀ x y : X, coneLE P 0 (d x y)) ∧ (∀ x y : X, d x y = 0 ↔ x = y) ∧
    (∀ x y : X, d x y = d y x) ∧ (∀ x y z : X, coneLE P (d x z) (d x y + d y z))

/-- Definitional expansion of `PaperLib.ModuleMetric.IsRMetric`. -/
theorem isRMetric_def {E X : Type*} [AddCommGroup E] (P : Set E) (d : X → X → E) :
    IsRMetric P d =
      ((∀ x y : X, coneLE P 0 (d x y)) ∧ (∀ x y : X, d x y = 0 ↔ x = y) ∧
        (∀ x y : X, d x y = d y x) ∧ (∀ x y z : X, coneLE P (d x z) (d x y + d y z))) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsRMetric`. -/
@[grind =]
theorem isRMetric_iff {E X : Type*} [AddCommGroup E] {P : Set E} {d : X → X → E} :
    IsRMetric P d ↔
      (∀ x y : X, coneLE P 0 (d x y)) ∧ (∀ x y : X, d x y = 0 ↔ x = y) ∧
        (∀ x y : X, d x y = d y x) ∧ (∀ x y z : X, coneLE P (d x z) (d x y + d y z)) :=
  Iff.rfl

section RMetricProjections

variable {E X : Type*} [AddCommGroup E] {P : Set E} {d : X → X → E}

/-- Cone nonnegativity of an `R`-metric: `coneLE P 0 (d x y)`. -/
theorem IsRMetric.nonneg (hd : IsRMetric P d) (x y : X) : coneLE P 0 (d x y) :=
  hd.1 x y

/-- Values of an `R`-metric lie in the cone `P`. -/
theorem IsRMetric.mem_cone (hd : IsRMetric P d) (x y : X) : d x y ∈ P :=
  coneLE_zero_iff.mp (hd.nonneg x y)

/-- Definiteness of an `R`-metric: `d x y = 0 ↔ x = y`. -/
theorem IsRMetric.eq_zero_iff (hd : IsRMetric P d) (x y : X) : d x y = 0 ↔ x = y :=
  hd.2.1 x y

/-- Zero distance on identical points in an `R`-metric space. -/
theorem IsRMetric.self (hd : IsRMetric P d) (x : X) : d x x = 0 :=
  (hd.eq_zero_iff x x).mpr rfl

/-- Symmetry of an `R`-metric: `d x y = d y x`. -/
theorem IsRMetric.symm (hd : IsRMetric P d) (x y : X) : d x y = d y x :=
  hd.2.2.1 x y

/-- Cone triangle inequality for an `R`-metric. -/
theorem IsRMetric.triangle (hd : IsRMetric P d) (x y z : X) :
    coneLE P (d x z) (d x y + d y z) :=
  hd.2.2.2 x y z

/-- Distinct points have nonzero `R`-metric distance. -/
theorem IsRMetric.ne_zero_of_ne (hd : IsRMetric P d) {x y : X} (hxy : x ≠ y) : d x y ≠ 0 :=
  mt (hd.eq_zero_iff x y).mp hxy

end RMetricProjections

/-- Cone convergence `x n → l` with respect to `(P, d)`: for every `c ∈ interior P`, eventually
`coneLL P (d (x n) l) c`. -/
@[expose]
def TendstoCone {E X : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (d : X → X → E) (x : ℕ → X) (l : X) : Prop :=
  ∀ c ∈ interior P, ∃ N : ℕ, ∀ n : ℕ, N < n → coneLL P (d (x n) l) c

/-- Definitional expansion of `PaperLib.ModuleMetric.TendstoCone`. -/
theorem tendstoCone_def {E X : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (d : X → X → E) (x : ℕ → X) (l : X) :
    TendstoCone P d x l =
      (∀ c ∈ interior P, ∃ N : ℕ, ∀ n : ℕ, N < n → coneLL P (d (x n) l) c) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.TendstoCone`. -/
@[grind =]
theorem tendstoCone_iff {E X : Type*} [AddCommGroup E] [TopologicalSpace E] {P : Set E}
    {d : X → X → E} {x : ℕ → X} {l : X} :
    TendstoCone P d x l ↔
      ∀ c ∈ interior P, ∃ N : ℕ, ∀ n : ℕ, N < n → coneLL P (d (x n) l) c :=
  Iff.rfl

/-- Extracting an eventual `coneLL` bound from `TendstoCone`. -/
theorem TendstoCone.coneLL {E X : Type*} [AddCommGroup E] [TopologicalSpace E] {P : Set E}
    {d : X → X → E} {x : ℕ → X} {l : X} (h : TendstoCone P d x l) {c : E}
    (hc : c ∈ interior P) : ∃ N : ℕ, ∀ n : ℕ, N < n → coneLL P (d (x n) l) c :=
  h c hc

/-- Cone Cauchy condition for a sequence `x : ℕ → X` with respect to `(P, d)`. -/
@[expose]
def IsCauchyCone {E X : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (d : X → X → E) (x : ℕ → X) : Prop :=
  ∀ c ∈ interior P, ∃ N : ℕ, ∀ m n : ℕ, N < m → N < n → coneLL P (d (x m) (x n)) c

/-- Definitional expansion of `PaperLib.ModuleMetric.IsCauchyCone`. -/
theorem isCauchyCone_def {E X : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (d : X → X → E) (x : ℕ → X) :
    IsCauchyCone P d x =
      (∀ c ∈ interior P, ∃ N : ℕ, ∀ m n : ℕ, N < m → N < n → coneLL P (d (x m) (x n)) c) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsCauchyCone`. -/
@[grind =]
theorem isCauchyCone_iff {E X : Type*} [AddCommGroup E] [TopologicalSpace E] {P : Set E}
    {d : X → X → E} {x : ℕ → X} :
    IsCauchyCone P d x ↔
      ∀ c ∈ interior P, ∃ N : ℕ, ∀ m n : ℕ, N < m → N < n → coneLL P (d (x m) (x n)) c :=
  Iff.rfl

/-- Extracting an eventual pairwise `coneLL` bound from `IsCauchyCone`. -/
theorem IsCauchyCone.coneLL {E X : Type*} [AddCommGroup E] [TopologicalSpace E] {P : Set E}
    {d : X → X → E} {x : ℕ → X} (h : IsCauchyCone P d x) {c : E}
    (hc : c ∈ interior P) : ∃ N : ℕ, ∀ m n : ℕ, N < m → N < n → coneLL P (d (x m) (x n)) c :=
  h c hc

/-- Completeness of `(X, d)` with respect to cone convergence in `P`: every cone-Cauchy sequence
in `X` converges in `X`. -/
@[expose]
def IsCompleteRMetric {E X : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (d : X → X → E) : Prop :=
  ∀ x : ℕ → X, IsCauchyCone P d x → ∃ l : X, TendstoCone P d x l

/-- Definitional expansion of `PaperLib.ModuleMetric.IsCompleteRMetric`. -/
theorem isCompleteRMetric_def {E X : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (d : X → X → E) :
    IsCompleteRMetric P d =
      (∀ x : ℕ → X, IsCauchyCone P d x → ∃ l : X, TendstoCone P d x l) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsCompleteRMetric`. -/
@[grind =]
theorem isCompleteRMetric_iff {E X : Type*} [AddCommGroup E] [TopologicalSpace E] {P : Set E}
    {d : X → X → E} :
    IsCompleteRMetric P d ↔ ∀ x : ℕ → X, IsCauchyCone P d x → ∃ l : X, TendstoCone P d x l :=
  Iff.rfl

/-- Extracting a limit in `X` from completeness and `IsCauchyCone`. -/
theorem IsCompleteRMetric.exists_tendsto {E X : Type*} [AddCommGroup E] [TopologicalSpace E]
    {P : Set E} {d : X → X → E} (h : IsCompleteRMetric P d) {x : ℕ → X}
    (hx : IsCauchyCone P d x) : ∃ l : X, TendstoCone P d x l :=
  h x hx

/-- Completeness of a subset `S ⊆ X` with respect to `(P, d)`: every cone-Cauchy sequence taking
values in `S` converges to a point in `S`. -/
@[expose]
def IsCompleteRMetricSubset {E X : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (d : X → X → E) (S : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∈ S) → IsCauchyCone P d x → ∃ l ∈ S, TendstoCone P d x l

/-- Definitional expansion of `PaperLib.ModuleMetric.IsCompleteRMetricSubset`. -/
theorem isCompleteRMetricSubset_def {E X : Type*} [AddCommGroup E] [TopologicalSpace E]
    (P : Set E) (d : X → X → E) (S : Set X) :
    IsCompleteRMetricSubset P d S =
      (∀ x : ℕ → X, (∀ n, x n ∈ S) → IsCauchyCone P d x → ∃ l ∈ S, TendstoCone P d x l) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsCompleteRMetricSubset`. -/
@[grind =]
theorem isCompleteRMetricSubset_iff {E X : Type*} [AddCommGroup E] [TopologicalSpace E]
    {P : Set E} {d : X → X → E} {S : Set X} :
    IsCompleteRMetricSubset P d S ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ S) → IsCauchyCone P d x → ∃ l ∈ S, TendstoCone P d x l :=
  Iff.rfl

/-- Extracting a limit in `S` from subset completeness and `IsCauchyCone`. -/
theorem IsCompleteRMetricSubset.exists_tendsto {E X : Type*} [AddCommGroup E] [TopologicalSpace E]
    {P : Set E} {d : X → X → E} {S : Set X} (h : IsCompleteRMetricSubset P d S) {x : ℕ → X}
    (hxS : ∀ n, x n ∈ S) (hx : IsCauchyCone P d x) : ∃ l ∈ S, TendstoCone P d x l :=
  h x hxS hx

/-- Global `R`-metric completeness is equivalent to completeness of `Set.univ`. -/
theorem isCompleteRMetric_iff_univ {E X : Type*} [AddCommGroup E] [TopologicalSpace E]
    {P : Set E} {d : X → X → E} :
    IsCompleteRMetric P d ↔ IsCompleteRMetricSubset P d Set.univ := by
  refine ⟨fun h x _ hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h x hx
    exact ⟨l, Set.mem_univ l, hl⟩
  · obtain ⟨l, -, hl⟩ := h x (fun _ ↦ Set.mem_univ _) hx
    exact ⟨l, hl⟩

/-- In a complete `R`-metric space, `Set.univ` is a complete subset. -/
theorem isCompleteRMetricSubset_univ {E X : Type*} [AddCommGroup E] [TopologicalSpace E]
    {P : Set E} {d : X → X → E} (h : IsCompleteRMetric P d) :
    IsCompleteRMetricSubset P d Set.univ :=
  isCompleteRMetric_iff_univ.mp h

end RMetric

/-! ### 3. Geometric-series ring elements, weak compatibility, and contractions
(`sec:fp-mm-defs-contractions`) -/

section ContractionDefs

/-- An element `k` of a partially ordered topological ring `R` belongs to the **geometric-series
class** `𝒦` if `0 ≤ k` and the partial sums `∑ j ∈ Finset.range (n + 1), k ^ j` converge to a
unique limit in `R` as `n → ∞`. -/
@[expose]
def IsGeomSeriesRingElem {R : Type*} [Ring R] [PartialOrder R] [TopologicalSpace R]
    (k : R) : Prop :=
  0 ≤ k ∧
    ∃! S : R,
      Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j) Filter.atTop (nhds S)

/-- Definitional expansion of `PaperLib.ModuleMetric.IsGeomSeriesRingElem`. -/
theorem isGeomSeriesRingElem_def {R : Type*} [Ring R] [PartialOrder R] [TopologicalSpace R]
    (k : R) :
    IsGeomSeriesRingElem k =
      (0 ≤ k ∧
        ∃! S : R,
          Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j)
            Filter.atTop (nhds S)) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsGeomSeriesRingElem`. -/
@[grind =]
theorem isGeomSeriesRingElem_iff {R : Type*} [Ring R] [PartialOrder R] [TopologicalSpace R]
    {k : R} :
    IsGeomSeriesRingElem k ↔
      0 ≤ k ∧
        ∃! S : R,
          Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j)
            Filter.atTop (nhds S) :=
  Iff.rfl

/-- Nonnegativity of a geometric-series ring element. -/
theorem IsGeomSeriesRingElem.nonneg {R : Type*} [Ring R] [PartialOrder R] [TopologicalSpace R]
    {k : R} (hk : IsGeomSeriesRingElem k) : 0 ≤ k :=
  hk.1

/-- Unique convergence of the geometric partial sums for `IsGeomSeriesRingElem k`. -/
theorem IsGeomSeriesRingElem.existsUnique_tendsto {R : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] {k : R} (hk : IsGeomSeriesRingElem k) :
    ∃! S : R,
      Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j) Filter.atTop (nhds S) :=
  hk.2

/-- Existence of a geometric-series limit for `IsGeomSeriesRingElem k`. -/
theorem IsGeomSeriesRingElem.exists_tendsto {R : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] {k : R} (hk : IsGeomSeriesRingElem k) :
    ∃ S : R,
      Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j) Filter.atTop (nhds S) :=
  hk.2.exists

/-- Uniqueness of limits of the geometric partial sums for `IsGeomSeriesRingElem k`. -/
theorem IsGeomSeriesRingElem.tendsto_unique {R : Type*} [Ring R] [PartialOrder R]
    [TopologicalSpace R] {k : R} (hk : IsGeomSeriesRingElem k) {S₁ S₂ : R}
    (h₁ : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j)
      Filter.atTop (nhds S₁))
    (h₂ : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), k ^ j)
      Filter.atTop (nhds S₂)) : S₁ = S₂ := by
  obtain ⟨S, _, huniq⟩ := hk.2
  exact (huniq S₁ h₁).trans (huniq S₂ h₂).symm

/-- `x` is a **coincidence point** of `f` and `g` if `f x = g x`. -/
@[expose]
def IsCoincidencePoint {X : Type*} (f g : X → X) (x : X) : Prop :=
  f x = g x

/-- Definitional expansion of `PaperLib.ModuleMetric.IsCoincidencePoint`. -/
theorem isCoincidencePoint_def {X : Type*} (f g : X → X) (x : X) :
    IsCoincidencePoint f g x = (f x = g x) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsCoincidencePoint`. -/
@[simp, grind =]
theorem isCoincidencePoint_iff {X : Type*} {f g : X → X} {x : X} :
    IsCoincidencePoint f g x ↔ f x = g x :=
  Iff.rfl

/-- Equality `f x = g x` from `IsCoincidencePoint f g x`. -/
theorem IsCoincidencePoint.eq {X : Type*} {f g : X → X} {x : X}
    (h : IsCoincidencePoint f g x) : f x = g x :=
  h

/-- Symmetry of `IsCoincidencePoint` in `(f, g)`. -/
theorem IsCoincidencePoint.symm {X : Type*} {f g : X → X} {x : X}
    (h : IsCoincidencePoint f g x) : IsCoincidencePoint g f x :=
  Eq.symm h

/-- `w` is a **point of coincidence** of `f` and `g` if `w = f x = g x` for some `x`. -/
@[expose]
def IsPointOfCoincidence {X : Type*} (f g : X → X) (w : X) : Prop :=
  ∃ x : X, f x = g x ∧ w = f x

/-- Definitional expansion of `PaperLib.ModuleMetric.IsPointOfCoincidence`. -/
theorem isPointOfCoincidence_def {X : Type*} (f g : X → X) (w : X) :
    IsPointOfCoincidence f g w = (∃ x : X, f x = g x ∧ w = f x) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsPointOfCoincidence`. -/
@[grind =]
theorem isPointOfCoincidence_iff {X : Type*} {f g : X → X} {w : X} :
    IsPointOfCoincidence f g w ↔ ∃ x : X, f x = g x ∧ w = f x :=
  Iff.rfl

/-- Witness extraction from `IsPointOfCoincidence f g w`. -/
theorem IsPointOfCoincidence.exists_coincidence {X : Type*} {f g : X → X} {w : X}
    (h : IsPointOfCoincidence f g w) : ∃ x : X, IsCoincidencePoint f g x ∧ w = f x :=
  h

/-- The shared value `f x` at a coincidence point `x` is a point of coincidence. -/
theorem IsCoincidencePoint.isPointOfCoincidence {X : Type*} {f g : X → X} {x : X}
    (h : IsCoincidencePoint f g x) : IsPointOfCoincidence f g (f x) :=
  ⟨x, h, rfl⟩

/-- The shared value `g x` at a coincidence point `x` is a point of coincidence. -/
theorem IsCoincidencePoint.isPointOfCoincidence_right {X : Type*} {f g : X → X} {x : X}
    (h : IsCoincidencePoint f g x) : IsPointOfCoincidence f g (g x) :=
  ⟨x, h, h.symm⟩

/-- A pair `(f, g)` of self-maps on `X` is **weakly compatible** if `f` and `g` commute at every
coincidence point `x` (`f x = g x → f (g x) = g (f x)`). -/
@[expose]
def WeaklyCompatible {X : Type*} (f g : X → X) : Prop :=
  ∀ x : X, f x = g x → f (g x) = g (f x)

/-- Definitional expansion of `PaperLib.ModuleMetric.WeaklyCompatible`. -/
theorem weaklyCompatible_def {X : Type*} (f g : X → X) :
    WeaklyCompatible f g = (∀ x : X, f x = g x → f (g x) = g (f x)) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.WeaklyCompatible`. -/
@[grind =]
theorem weaklyCompatible_iff {X : Type*} {f g : X → X} :
    WeaklyCompatible f g ↔ ∀ x : X, f x = g x → f (g x) = g (f x) :=
  Iff.rfl

/-- Commutation `f (g x) = g (f x)` from weak compatibility and `f x = g x`. -/
theorem WeaklyCompatible.apply_eq {X : Type*} {f g : X → X} (h : WeaklyCompatible f g)
    {x : X} (hx : f x = g x) : f (g x) = g (f x) :=
  h x hx

/-- Commutation `f (g x) = g (f x)` from weak compatibility at a coincidence point. -/
theorem WeaklyCompatible.comm_of_isCoincidencePoint {X : Type*} {f g : X → X}
    (h : WeaklyCompatible f g) {x : X} (hx : IsCoincidencePoint f g x) :
    f (g x) = g (f x) :=
  h x hx

/-- Symmetry of `WeaklyCompatible` in `(f, g)`. -/
theorem WeaklyCompatible.symm {X : Type*} {f g : X → X} (h : WeaklyCompatible f g) :
    WeaklyCompatible g f :=
  fun x hx ↦ (h x hx.symm).symm

/-- A map `φ : E → E` is a **comparison function** on `P ⊆ E` if it preserves `P`, fixes `0`,
satisfies `coneLT P (φ t) t` on `P \ {0}`, is `coneLE P`-monotone on `P`, preserves
`interior P` via `t ↦ t - φ t`, and sends iterates `φ^[n] t` eventually below every
`c ∈ interior P` in `coneLL P` for `t ∈ P \ {0}`. -/
@[expose]
def IsComparisonFun {E : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (φ : E → E) : Prop :=
  Set.MapsTo φ P P ∧ φ 0 = 0 ∧
    (∀ t ∈ P, t ≠ 0 → coneLT P (φ t) t) ∧
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, coneLE P t₁ t₂ → coneLE P (φ t₁) (φ t₂)) ∧
    (∀ t ∈ interior P, t - φ t ∈ interior P) ∧
    (∀ t ∈ P, t ≠ 0 → ∀ c ∈ interior P, ∃ n₀ : ℕ, ∀ n ≥ n₀, coneLL P (φ^[n] t) c)

/-- Definitional expansion of `PaperLib.ModuleMetric.IsComparisonFun`. -/
theorem isComparisonFun_def {E : Type*} [AddCommGroup E] [TopologicalSpace E] (P : Set E)
    (φ : E → E) :
    IsComparisonFun P φ =
      (Set.MapsTo φ P P ∧ φ 0 = 0 ∧
        (∀ t ∈ P, t ≠ 0 → coneLT P (φ t) t) ∧
        (∀ t₁ ∈ P, ∀ t₂ ∈ P, coneLE P t₁ t₂ → coneLE P (φ t₁) (φ t₂)) ∧
        (∀ t ∈ interior P, t - φ t ∈ interior P) ∧
        (∀ t ∈ P, t ≠ 0 → ∀ c ∈ interior P, ∃ n₀ : ℕ, ∀ n ≥ n₀, coneLL P (φ^[n] t) c)) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsComparisonFun`. -/
@[grind =]
theorem isComparisonFun_iff {E : Type*} [AddCommGroup E] [TopologicalSpace E] {P : Set E}
    {φ : E → E} :
    IsComparisonFun P φ ↔
      Set.MapsTo φ P P ∧ φ 0 = 0 ∧
        (∀ t ∈ P, t ≠ 0 → coneLT P (φ t) t) ∧
        (∀ t₁ ∈ P, ∀ t₂ ∈ P, coneLE P t₁ t₂ → coneLE P (φ t₁) (φ t₂)) ∧
        (∀ t ∈ interior P, t - φ t ∈ interior P) ∧
        (∀ t ∈ P, t ≠ 0 → ∀ c ∈ interior P, ∃ n₀ : ℕ, ∀ n ≥ n₀, coneLL P (φ^[n] t) c) :=
  Iff.rfl

section ComparisonFunProjections

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] {P : Set E} {φ : E → E}

/-- A comparison function maps `P` into `P`. -/
theorem IsComparisonFun.mapsTo (h : IsComparisonFun P φ) : Set.MapsTo φ P P :=
  h.1

/-- Membership preservation `t ∈ P → φ t ∈ P` for a comparison function. -/
theorem IsComparisonFun.mem_of_mem (h : IsComparisonFun P φ) {t : E} (ht : t ∈ P) :
    φ t ∈ P :=
  h.1 ht

/-- Iterate membership preservation `t ∈ P → φ^[n] t ∈ P` for a comparison function. -/
theorem IsComparisonFun.iterate_mem (h : IsComparisonFun P φ) {t : E} (ht : t ∈ P)
    (n : ℕ) : φ^[n] t ∈ P :=
  h.1.iterate n ht

/-- A comparison function fixes `0`. -/
theorem IsComparisonFun.map_zero (h : IsComparisonFun P φ) : φ 0 = 0 :=
  h.2.1

/-- Strict decrease `coneLT P (φ t) t` on nonzero elements of `P`. -/
theorem IsComparisonFun.coneLT_self (h : IsComparisonFun P φ) {t : E} (ht : t ∈ P)
    (ht0 : t ≠ 0) : coneLT P (φ t) t :=
  h.2.2.1 t ht ht0

/-- Weak decrease `coneLE P (φ t) t` on all of `P` (including `0`) when `0 ∈ P`. -/
theorem IsComparisonFun.coneLE_self (h : IsComparisonFun P φ) (h0 : (0 : E) ∈ P) {t : E}
    (ht : t ∈ P) : coneLE P (φ t) t := by
  by_cases ht0 : t = 0
  · subst ht0
    simpa [coneLE_iff, h.map_zero] using h0
  · exact coneLE_of_coneLT (h.coneLT_self ht ht0)

/-- Monotonicity of a comparison function on `P` with respect to `coneLE P`. -/
theorem IsComparisonFun.mono (h : IsComparisonFun P φ) {t₁ t₂ : E} (ht₁ : t₁ ∈ P)
    (ht₂ : t₂ ∈ P) (hle : coneLE P t₁ t₂) : coneLE P (φ t₁) (φ t₂) :=
  h.2.2.2.1 t₁ ht₁ t₂ ht₂ hle

/-- Interior contraction property `t - φ t ∈ interior P` for `t ∈ interior P`. -/
theorem IsComparisonFun.sub_mem_interior (h : IsComparisonFun P φ) {t : E}
    (ht : t ∈ interior P) : t - φ t ∈ interior P :=
  h.2.2.2.2.1 t ht

/-- Eventual `coneLL`-domination of iterates `φ^[n] t` by any `c ∈ interior P`. -/
theorem IsComparisonFun.iterate_coneLL (h : IsComparisonFun P φ) {t : E} (ht : t ∈ P)
    (ht0 : t ≠ 0) {c : E} (hc : c ∈ interior P) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, coneLL P (φ^[n] t) c :=
  h.2.2.2.2.2 t ht ht0 c hc

end ComparisonFunProjections

/-- **Condition `(C)`** for self-maps `(f, g)` with respect to `(P, d, φ)`: for all `x, y : X`,
there exists `u ∈ {d (g x) (g y), d (g x) (f x), d (g y) (f y)}` such that
`coneLE P (d (f x) (f y)) (φ u)`. -/
@[expose]
def IsComparisonContraction {E X : Type*} [AddCommGroup E] (P : Set E) (d : X → X → E)
    (φ : E → E) (f g : X → X) : Prop :=
  ∀ x y : X, ∃ u ∈ ({d (g x) (g y), d (g x) (f x), d (g y) (f y)} : Set E),
    coneLE P (d (f x) (f y)) (φ u)

/-- Definitional expansion of `PaperLib.ModuleMetric.IsComparisonContraction`. -/
theorem isComparisonContraction_def {E X : Type*} [AddCommGroup E] (P : Set E) (d : X → X → E)
    (φ : E → E) (f g : X → X) :
    IsComparisonContraction P d φ f g =
      (∀ x y : X, ∃ u ∈ ({d (g x) (g y), d (g x) (f x), d (g y) (f y)} : Set E),
        coneLE P (d (f x) (f y)) (φ u)) :=
  rfl

/-- Characterization of `PaperLib.ModuleMetric.IsComparisonContraction`. -/
@[grind =]
theorem isComparisonContraction_iff {E X : Type*} [AddCommGroup E] {P : Set E}
    {d : X → X → E} {φ : E → E} {f g : X → X} :
    IsComparisonContraction P d φ f g ↔
      ∀ x y : X, ∃ u ∈ ({d (g x) (g y), d (g x) (f x), d (g y) (f y)} : Set E),
        coneLE P (d (f x) (f y)) (φ u) :=
  Iff.rfl

/-- Extracting the witnessing term `u` from `IsComparisonContraction`. -/
theorem IsComparisonContraction.exists_mem {E X : Type*} [AddCommGroup E] {P : Set E}
    {d : X → X → E} {φ : E → E} {f g : X → X} (h : IsComparisonContraction P d φ f g)
    (x y : X) :
    ∃ u ∈ ({d (g x) (g y), d (g x) (f x), d (g y) (f y)} : Set E),
      coneLE P (d (f x) (f y)) (φ u) :=
  h x y

/-- Three-way disjunction form of condition `(C)` for `(f, g)` at `(x, y)`. -/
theorem IsComparisonContraction.cases {E X : Type*} [AddCommGroup E] {P : Set E}
    {d : X → X → E} {φ : E → E} {f g : X → X} (h : IsComparisonContraction P d φ f g)
    (x y : X) :
    coneLE P (d (f x) (f y)) (φ (d (g x) (g y))) ∨
      coneLE P (d (f x) (f y)) (φ (d (g x) (f x))) ∨
      coneLE P (d (f x) (f y)) (φ (d (g y) (f y))) := by
  obtain ⟨u, hu, hle⟩ := h x y
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact Or.inl hle
  · exact Or.inr (Or.inl hle)
  · exact Or.inr (Or.inr hle)

end ContractionDefs

end PaperLib.ModuleMetric
