/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Bases

/-!
# Euclidean Hypercube Tilings, Signed-Permutation Symmetries, and Matrix Lattices

Foundational Euclidean geometry, measure theory, and symmetry-group theory for axis-aligned
hypercubes and hypercube tilings of `Fin n → ℝ` (with Lebesgue product measure `volume`):

1. **Axis-aligned hypercubes**: `closedHypercube`, `openHypercube`, `cornerHypercube`, and
   `halfOpenCornerHypercube`, closure/interior identities, exact Lebesgue volumes, zero-measure
   overlap characterization (`volume_closedHypercube_inter_eq_zero_iff`), translation equivariance,
   and contact relations (`HypercubesShareFullFacet`, `HypercubesProperlyTouch`,
   `HypercubesShareCorner`).
2. **Signed-permutation matrix group `B'_n`**: `IsSignedPermMatrix`, entrywise characterization,
   group closure, orthogonality, determinant `±1`, hypercube action, norm preservation, and
   exact cardinality `2 ^ n * n.factorial` (`card_signedPermMatrix_eq`).
3. **Hypercube tilings, matrix lattices, and Bölcskei's conjecture**: `IsHypercubeTiling`
   (`countable`, `finite_inter_bounded`), `IsUnilateralHypercubeTiling`, `hypercubeTilingSymmetry`,
   `IsEquitransitiveHypercubeTiling`, `matrixLattice` (including the covering-plus-volume
   fundamental-domain criterion `isAddFundamentalDomain_matrixLattice_of_covers_of_volume_le`),
   `IsLatticeHypercubeTiling` (`isEquitransitive`), `BolcskeiConjectureAt`, `BolcskeiConjecture`,
   and concrete non-vacuity witnesses (`standardUnitCubeTiling`, `isSignedPermMatrix_rot90_fin2`).

## Main declarations

- `EuclideanGeometry.closedHypercube`, `EuclideanGeometry.openHypercube`,
  `EuclideanGeometry.cornerHypercube`, `EuclideanGeometry.halfOpenCornerHypercube`,
  `EuclideanGeometry.volume_closedHypercube`,
  `EuclideanGeometry.volume_closedHypercube_inter_eq_zero_iff`,
  `EuclideanGeometry.HypercubesShareFullFacet`, `EuclideanGeometry.HypercubesProperlyTouch`,
  `EuclideanGeometry.HypercubesShareCorner`.
- `EuclideanGeometry.IsSignedPermMatrix`, `EuclideanGeometry.isSignedPermMatrix_iff_entries`,
  `EuclideanGeometry.card_signedPermMatrix_eq`.
- `EuclideanGeometry.IsHypercubeTiling`, `EuclideanGeometry.IsHypercubeTiling.countable`,
  `EuclideanGeometry.IsHypercubeTiling.finite_inter_bounded`,
  `EuclideanGeometry.IsUnilateralHypercubeTiling`, `EuclideanGeometry.hypercubeTilingSymmetry`,
  `EuclideanGeometry.IsEquitransitiveHypercubeTiling`, `EuclideanGeometry.matrixLattice`,
  `EuclideanGeometry.isAddFundamentalDomain_matrixLattice`,
  `EuclideanGeometry.isAddFundamentalDomain_matrixLattice_of_covers_of_volume_le`,
  `EuclideanGeometry.IsLatticeHypercubeTiling`,
  `EuclideanGeometry.IsLatticeHypercubeTiling.isEquitransitive`,
  `EuclideanGeometry.BolcskeiConjectureAt`, `EuclideanGeometry.BolcskeiConjecture`,
  `EuclideanGeometry.standardUnitCubeTiling`.

## References

* Jakob Führer, *Filling space with hypercubes of two sizes -- The pythagorean tiling in higher
  dimensions*, arXiv:2204.11529 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace EuclideanGeometry

open MeasureTheory Set
open scoped Matrix Pointwise

/-! ### Axis-aligned hypercubes in `Fin n → ℝ` -/

section Hypercubes

variable {n : ℕ}

/-- The closed axis-aligned hypercube in `Fin n → ℝ` with center `c` and side length `r`. -/
def closedHypercube (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (c i - r / 2) (c i + r / 2)

theorem closedHypercube_def (c : Fin n → ℝ) (r : ℝ) :
    closedHypercube c r = Set.pi Set.univ fun i ↦ Set.Icc (c i - r / 2) (c i + r / 2) := rfl

@[simp, grind =]
theorem mem_closedHypercube_iff {c x : Fin n → ℝ} {r : ℝ} :
    x ∈ closedHypercube c r ↔ ∀ i, c i - r / 2 ≤ x i ∧ x i ≤ c i + r / 2 := by
  simp only [closedHypercube, Set.mem_univ_pi, Set.mem_Icc]

/-- The open axis-aligned hypercube in `Fin n → ℝ` with center `c` and side length `r`. -/
def openHypercube (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ioo (c i - r / 2) (c i + r / 2)

theorem openHypercube_def (c : Fin n → ℝ) (r : ℝ) :
    openHypercube c r = Set.pi Set.univ fun i ↦ Set.Ioo (c i - r / 2) (c i + r / 2) := rfl

@[simp, grind =]
theorem mem_openHypercube_iff {c x : Fin n → ℝ} {r : ℝ} :
    x ∈ openHypercube c r ↔ ∀ i, c i - r / 2 < x i ∧ x i < c i + r / 2 := by
  simp only [openHypercube, Set.mem_univ_pi, Set.mem_Ioo]

/-- The closed axis-aligned hypercube in `Fin n → ℝ` with lower corner `a` and side length `r`. -/
def cornerHypercube (a : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (a i + r)

theorem cornerHypercube_def (a : Fin n → ℝ) (r : ℝ) :
    cornerHypercube a r = Set.pi Set.univ fun i ↦ Set.Icc (a i) (a i + r) := rfl

@[simp, grind =]
theorem mem_cornerHypercube_iff {a x : Fin n → ℝ} {r : ℝ} :
    x ∈ cornerHypercube a r ↔ ∀ i, a i ≤ x i ∧ x i ≤ a i + r := by
  simp only [cornerHypercube, Set.mem_univ_pi, Set.mem_Icc]

/-- The half-open axis-aligned hypercube in `Fin n → ℝ` with lower corner `a` and side `r`. -/
def halfOpenCornerHypercube (a : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ico (a i) (a i + r)

theorem halfOpenCornerHypercube_def (a : Fin n → ℝ) (r : ℝ) :
    halfOpenCornerHypercube a r = Set.pi Set.univ fun i ↦ Set.Ico (a i) (a i + r) := rfl

@[simp, grind =]
theorem mem_halfOpenCornerHypercube_iff {a x : Fin n → ℝ} {r : ℝ} :
    x ∈ halfOpenCornerHypercube a r ↔ ∀ i, a i ≤ x i ∧ x i < a i + r := by
  simp only [halfOpenCornerHypercube, Set.mem_univ_pi, Set.mem_Ico]

/-- A corner-anchored closed hypercube equals the centered closed hypercube at `a + (r/2, ...)`. -/
theorem cornerHypercube_eq_closedHypercube (a : Fin n → ℝ) (r : ℝ) :
    cornerHypercube a r = closedHypercube (fun i ↦ a i + r / 2) r := by
  ext x; simp only [mem_cornerHypercube_iff, mem_closedHypercube_iff]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem closedHypercube_eq_cornerHypercube (c : Fin n → ℝ) (r : ℝ) :
    closedHypercube c r = cornerHypercube (fun i ↦ c i - r / 2) r := by
  rw [cornerHypercube_eq_closedHypercube]; congr 1; ext i; ring

theorem openHypercube_subset_closedHypercube (c : Fin n → ℝ) (r : ℝ) :
    openHypercube c r ⊆ closedHypercube c r := fun _ hx ↦
  mem_closedHypercube_iff.mpr fun i ↦
    ⟨(mem_openHypercube_iff.mp hx i).1.le, (mem_openHypercube_iff.mp hx i).2.le⟩

theorem halfOpenCornerHypercube_subset_cornerHypercube (a : Fin n → ℝ) (r : ℝ) :
    halfOpenCornerHypercube a r ⊆ cornerHypercube a r := fun _ hx ↦
  mem_cornerHypercube_iff.mpr fun i ↦
    ⟨(mem_halfOpenCornerHypercube_iff.mp hx i).1, (mem_halfOpenCornerHypercube_iff.mp hx i).2.le⟩

theorem isClosed_closedHypercube (c : Fin n → ℝ) (r : ℝ) : IsClosed (closedHypercube c r) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem isClosed_cornerHypercube (a : Fin n → ℝ) (r : ℝ) : IsClosed (cornerHypercube a r) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem isOpen_openHypercube (c : Fin n → ℝ) (r : ℝ) : IsOpen (openHypercube c r) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

theorem measurableSet_closedHypercube (c : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (closedHypercube c r) := (isClosed_closedHypercube c r).measurableSet

theorem measurableSet_openHypercube (c : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (openHypercube c r) := (isOpen_openHypercube c r).measurableSet

theorem measurableSet_cornerHypercube (a : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (cornerHypercube a r) := (isClosed_cornerHypercube a r).measurableSet

theorem measurableSet_halfOpenCornerHypercube (a : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (halfOpenCornerHypercube a r) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

theorem center_mem_closedHypercube {c : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    c ∈ closedHypercube c r := mem_closedHypercube_iff.mpr fun _ ↦ ⟨by linarith, by linarith⟩

theorem center_mem_openHypercube {c : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    c ∈ openHypercube c r := mem_openHypercube_iff.mpr fun _ ↦ ⟨by linarith, by linarith⟩

/-- The topological interior of `closedHypercube c r` is `openHypercube c r`. -/
theorem interior_closedHypercube (c : Fin n → ℝ) (r : ℝ) :
    interior (closedHypercube c r) = openHypercube c r := by
  simp only [closedHypercube, openHypercube, interior_pi_set Set.finite_univ, interior_Icc]

/-- For positive side length, the closure of `openHypercube c r` is `closedHypercube c r`. -/
theorem closure_openHypercube (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    closure (openHypercube c r) = closedHypercube c r := by
  rw [openHypercube, closure_pi_set, closedHypercube]
  exact Set.pi_congr rfl fun _ _ ↦ closure_Ioo (by linarith)

/-- Exact Lebesgue volume of a closed hypercube of nonnegative side length `r`. -/
theorem volume_closedHypercube (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedHypercube c r) = ENNReal.ofReal (r ^ n) := by
  rw [closedHypercube, volume_pi_pi]
  simp only [Real.volume_Icc, show ∀ i : Fin n, c i + r / 2 - (c i - r / 2) = r from
    fun _ ↦ by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow hr]

/-- Exact Lebesgue volume of an open hypercube of nonnegative side length `r`. -/
theorem volume_openHypercube (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (openHypercube c r) = ENNReal.ofReal (r ^ n) := by
  rw [openHypercube, volume_pi_pi]
  simp only [Real.volume_Ioo, show ∀ i : Fin n, c i + r / 2 - (c i - r / 2) = r from
    fun _ ↦ by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow hr]

/-- Exact Lebesgue volume of a corner-anchored closed hypercube of nonnegative side length `r`. -/
theorem volume_cornerHypercube (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (cornerHypercube a r) = ENNReal.ofReal (r ^ n) := by
  rw [cornerHypercube_eq_closedHypercube, volume_closedHypercube _ hr]

/-- Exact Lebesgue volume of a half-open corner hypercube of nonnegative side length `r`. -/
theorem volume_halfOpenCornerHypercube (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (halfOpenCornerHypercube a r) = ENNReal.ofReal (r ^ n) := by
  rw [halfOpenCornerHypercube, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hr]

/-- The boundary difference between a closed hypercube and its half-open counterpart has
Lebesgue measure zero. -/
theorem volume_closedHypercube_diff_halfOpenCornerHypercube (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedHypercube c r \ halfOpenCornerHypercube (fun i ↦ c i - r / 2) r) = 0 := by
  have hsub : halfOpenCornerHypercube (fun i ↦ c i - r / 2) r ⊆ closedHypercube c r := by
    rw [closedHypercube_eq_cornerHypercube]
    exact halfOpenCornerHypercube_subset_cornerHypercube _ _
  rw [measure_sdiff hsub (measurableSet_halfOpenCornerHypercube _ _).nullMeasurableSet
    (by rw [volume_halfOpenCornerHypercube _ hr]; exact ENNReal.ofReal_ne_top),
    volume_closedHypercube _ hr, volume_halfOpenCornerHypercube _ hr, tsub_self]

/-- The boundary difference between a corner hypercube and its half-open counterpart has
Lebesgue measure zero. -/
theorem volume_cornerHypercube_diff_halfOpenCornerHypercube (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (cornerHypercube a r \ halfOpenCornerHypercube a r) = 0 := by
  rw [cornerHypercube_eq_closedHypercube]
  have heq : (fun i ↦ a i + r / 2 - r / 2) = a := by ext i; ring
  simpa only [heq] using
    volume_closedHypercube_diff_halfOpenCornerHypercube (fun i ↦ a i + r / 2) hr

/-- Disjointness of two open hypercubes of positive side lengths is equivalent to coordinatewise
separation by at least `(r₁ + r₂) / 2`. -/
theorem disjoint_openHypercube_iff {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Disjoint (openHypercube c₁ r₁) (openHypercube c₂ r₂) ↔
      ∃ i : Fin n, (r₁ + r₂) / 2 ≤ |c₁ i - c₂ i| := by
  constructor
  · intro hdisj; by_contra hnot; push Not at hnot
    let x : Fin n → ℝ := fun i ↦
      (max (c₁ i - r₁ / 2) (c₂ i - r₂ / 2) + min (c₁ i + r₁ / 2) (c₂ i + r₂ / 2)) / 2
    have hlt : ∀ i, max (c₁ i - r₁ / 2) (c₂ i - r₂ / 2) < min (c₁ i + r₁ / 2) (c₂ i + r₂ / 2) :=
      fun i ↦ by
        have hi := abs_lt.mp (hnot i)
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hx₁ : x ∈ openHypercube c₁ r₁ := mem_openHypercube_iff.mpr fun i ↦ by
      have hi := hlt i; dsimp only [x]
      exact ⟨by linarith [le_max_left (c₁ i - r₁ / 2) (c₂ i - r₂ / 2)],
        by linarith [min_le_left (c₁ i + r₁ / 2) (c₂ i + r₂ / 2)]⟩
    have hx₂ : x ∈ openHypercube c₂ r₂ := mem_openHypercube_iff.mpr fun i ↦ by
      have hi := hlt i; dsimp only [x]
      exact ⟨by linarith [le_max_right (c₁ i - r₁ / 2) (c₂ i - r₂ / 2)],
        by linarith [min_le_right (c₁ i + r₁ / 2) (c₂ i + r₂ / 2)]⟩
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  · rintro ⟨i, hi⟩
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 := mem_openHypercube_iff.mp hx₁ i; have h2 := mem_openHypercube_iff.mp hx₂ i
    rcases le_or_gt 0 (c₁ i - c₂ i) with hsign | hsign
    · rw [abs_of_nonneg hsign] at hi; linarith
    · rw [abs_of_neg hsign] at hi; linarith

/-- Two closed hypercubes of positive side lengths have zero-measure intersection if and only if
their open interiors are disjoint. -/
theorem volume_closedHypercube_inter_eq_zero_iff {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    volume (closedHypercube c₁ r₁ ∩ closedHypercube c₂ r₂) = 0 ↔
      Disjoint (openHypercube c₁ r₁) (openHypercube c₂ r₂) := by
  constructor
  · intro hvol; rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne
    have hpos : 0 < volume (openHypercube c₁ r₁ ∩ openHypercube c₂ r₂) :=
      ((isOpen_openHypercube c₁ r₁).inter (isOpen_openHypercube c₂ r₂)).measure_pos volume
        (Set.ne_empty_iff_nonempty.mp hne)
    exact hpos.not_ge ((measure_mono (Set.inter_subset_inter
      (openHypercube_subset_closedHypercube c₁ r₁)
      (openHypercube_subset_closedHypercube c₂ r₂))).trans_eq hvol)
  · intro hdisj
    obtain ⟨i, hi⟩ := (disjoint_openHypercube_iff hr₁ hr₂).mp hdisj
    have hEq : closedHypercube c₁ r₁ ∩ closedHypercube c₂ r₂ =
        Set.pi Set.univ fun j ↦
          Set.Icc (max (c₁ j - r₁ / 2) (c₂ j - r₂ / 2))
            (min (c₁ j + r₁ / 2) (c₂ j + r₂ / 2)) := by
      ext x
      simp only [Set.mem_inter_iff, mem_closedHypercube_iff, Set.mem_univ_pi, Set.mem_Icc,
        max_le_iff, le_min_iff]
      exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨⟨(h1 j).1, (h2 j).1⟩, ⟨(h1 j).2, (h2 j).2⟩⟩,
        fun h ↦ ⟨fun j ↦ ⟨(h j).1.1, (h j).2.1⟩, fun j ↦ ⟨(h j).1.2, (h j).2.2⟩⟩⟩
    rw [hEq, volume_pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
    rcases le_or_gt 0 (c₁ i - c₂ i) with hsign | hsign
    · rw [abs_of_nonneg hsign] at hi
      exact (min_le_right _ _).trans ((show c₂ i + r₂ / 2 ≤ c₁ i - r₁ / 2 by linarith).trans
        (le_max_left _ _))
    · rw [abs_of_neg hsign] at hi
      exact (min_le_left _ _).trans ((show c₁ i + r₁ / 2 ≤ c₂ i - r₂ / 2 by linarith).trans
        (le_max_right _ _))

/-- Two closed hypercubes of positive side lengths have zero-measure intersection if and only if
some coordinate separates their centers by at least `(r₁ + r₂) / 2`. -/
theorem volume_closedHypercube_inter_eq_zero_iff_exists_le {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    volume (closedHypercube c₁ r₁ ∩ closedHypercube c₂ r₂) = 0 ↔
      ∃ i : Fin n, (r₁ + r₂) / 2 ≤ |c₁ i - c₂ i| :=
  (volume_closedHypercube_inter_eq_zero_iff hr₁ hr₂).trans (disjoint_openHypercube_iff hr₁ hr₂)

/-- Translation equivariance of `closedHypercube`. -/
@[simp]
theorem vadd_closedHypercube (v c : Fin n → ℝ) (r : ℝ) :
    v +ᵥ closedHypercube c r = closedHypercube (v + c) r := by
  ext x; simp only [Set.mem_vadd_set, mem_closedHypercube_iff, vadd_eq_add]
  refine ⟨fun ⟨y, hy, hxy⟩ i ↦ ?_, fun hx ↦ ⟨x - v, fun i ↦ ?_, add_sub_cancel v x⟩⟩
  · have hi := hy i; rw [← hxy]; simp only [Pi.add_apply]; exact ⟨by linarith, by linarith⟩
  · have hi := hx i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    exact ⟨by linarith, by linarith⟩

/-- Translation equivariance of `openHypercube`. -/
@[simp]
theorem vadd_openHypercube (v c : Fin n → ℝ) (r : ℝ) :
    v +ᵥ openHypercube c r = openHypercube (v + c) r := by
  ext x; simp only [Set.mem_vadd_set, mem_openHypercube_iff, vadd_eq_add]
  refine ⟨fun ⟨y, hy, hxy⟩ i ↦ ?_, fun hx ↦ ⟨x - v, fun i ↦ ?_, add_sub_cancel v x⟩⟩
  · have hi := hy i; rw [← hxy]; simp only [Pi.add_apply]; exact ⟨by linarith, by linarith⟩
  · have hi := hx i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    exact ⟨by linarith, by linarith⟩

/-- Translation equivariance of `cornerHypercube`. -/
@[simp]
theorem vadd_cornerHypercube (v a : Fin n → ℝ) (r : ℝ) :
    v +ᵥ cornerHypercube a r = cornerHypercube (v + a) r := by
  rw [cornerHypercube_eq_closedHypercube, vadd_closedHypercube, cornerHypercube_eq_closedHypercube]
  congr 1; ext i; simp [add_assoc]

/-- Translation equivariance of `halfOpenCornerHypercube`. -/
@[simp]
theorem vadd_halfOpenCornerHypercube (v a : Fin n → ℝ) (r : ℝ) :
    v +ᵥ halfOpenCornerHypercube a r = halfOpenCornerHypercube (v + a) r := by
  ext x; simp only [Set.mem_vadd_set, mem_halfOpenCornerHypercube_iff, vadd_eq_add]
  refine ⟨fun ⟨y, hy, hxy⟩ i ↦ ?_, fun hx ↦ ⟨x - v, fun i ↦ ?_, add_sub_cancel v x⟩⟩
  · have hi := hy i; rw [← hxy]; simp only [Pi.add_apply]; exact ⟨by linarith, by linarith⟩
  · have hi := hx i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    exact ⟨by linarith, by linarith⟩

end Hypercubes

/-! ### Signed-permutation matrix group `B'_n` -/

section SignedPermMatrix

variable {n : ℕ}

/-- A real `n × n` matrix is a *signed-permutation matrix* (`S ∈ B'_n`) if `S i j = ±1` when
`i = σ j` and `0` otherwise for some permutation `σ : Equiv.Perm (Fin n)` and signs `ε`. -/
def IsSignedPermMatrix (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    ∀ i j, S i j = if i = σ j then (if ε j then -1 else 1) else 0

theorem isSignedPermMatrix_def (S : Matrix (Fin n) (Fin n) ℝ) :
    IsSignedPermMatrix S =
      (∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
        ∀ i j, S i j = if i = σ j then (if ε j then -1 else 1) else 0) := rfl

private def boolSign (b : Bool) : ℝ := if b then -1 else 1

private lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

private lemma boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]

private lemma eq_boolSign_of_pm_one {x : ℝ} (hx : x = 1 ∨ x = -1) : ∃ b : Bool, x = boolSign b :=
  hx.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)

/-- Entrywise characterization of `IsSignedPermMatrix`: every entry lies in `{0, 1, -1}`, and
every row and every column contains a unique nonzero entry. -/
theorem isSignedPermMatrix_iff_entries (S : Matrix (Fin n) (Fin n) ℝ) :
    IsSignedPermMatrix S ↔
      (∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1) ∧
      (∀ i, ∃! j, S i j ≠ 0) ∧
      (∀ j, ∃! i, S i j ≠ 0) := by
  constructor
  · rintro ⟨σ, ε, hS⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hS i j]
      by_cases hij : i = σ j
      · simp only [hij, ↓reduceIte]; cases ε j <;> simp
      · simp [hij]
    · refine ⟨σ.symm i, ?_, fun j hj ↦ ?_⟩
      · dsimp only; rw [hS i (σ.symm i), Equiv.apply_symm_apply, ite_eq_left rfl]
        cases ε (σ.symm i) <;> norm_num
      · dsimp only at hj; rw [hS i j] at hj; by_contra hne
        exact hj (by simp [show i ≠ σ j from fun h ↦ hne (by simp [h])])
    · refine ⟨σ j, ?_, fun i hi ↦ ?_⟩
      · dsimp only; rw [hS (σ j) j, ite_eq_left rfl]; cases ε j <;> norm_num
      · dsimp only at hi; rw [hS i j] at hi; by_contra hne; exact hi (by simp [hne])
  · rintro ⟨hent, hrow, hcol⟩
    choose σ hσ_ne hσ_uniq using hcol; choose τ hτ_ne hτ_uniq using hrow
    let e : Equiv.Perm (Fin n) :=
      ⟨σ, τ, fun j ↦ (hτ_uniq (σ j) j (hσ_ne j)).symm, fun i ↦ (hσ_uniq (τ i) i (hτ_ne i)).symm⟩
    have hpm : ∀ j, S (e j) j = 1 ∨ S (e j) j = -1 := fun j ↦
      (hent (e j) j).elim (fun h0 ↦ (hσ_ne j h0).elim) id
    choose ε hε using fun j ↦ eq_boolSign_of_pm_one (hpm j)
    refine ⟨e, ε, fun i j ↦ ?_⟩
    by_cases hij : i = e j
    · subst hij; simpa [boolSign] using hε j
    · rw [ite_eq_right hij]; by_contra hne; exact hij (hσ_uniq j i hne)

/-- The identity matrix is a signed-permutation matrix. -/
theorem isSignedPermMatrix_one : IsSignedPermMatrix (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Equiv.refl (Fin n), fun _ ↦ false, fun i j ↦ by simp [Matrix.one_apply]⟩

/-- Negation preserves signed-permutation matrices. -/
theorem isSignedPermMatrix_neg {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSignedPermMatrix S) :
    IsSignedPermMatrix (-S) := by
  rcases hS with ⟨σ, ε, hS⟩
  refine ⟨σ, fun j ↦ !(ε j), fun i j ↦ ?_⟩
  simp only [Matrix.neg_apply, hS i j]
  by_cases hij : i = σ j
  · simp only [hij, ↓reduceIte]
    change -(boolSign (ε j)) = boolSign (!(ε j))
    cases ε j <;> simp [boolSign]
  · simp [hij]

/-- The product of two signed-permutation matrices is a signed-permutation matrix. -/
theorem isSignedPermMatrix_mul {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (hT : IsSignedPermMatrix T) : IsSignedPermMatrix (S * T) := by
  rcases hS with ⟨σ, ε, hS⟩; rcases hT with ⟨τ, δ, hT⟩
  refine ⟨σ * τ, fun j ↦ xor (ε (τ j)) (δ j), fun i j ↦ ?_⟩
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin n, S i k * T k j = S i (τ j) * T (τ j) j :=
    Finset.sum_eq_single (τ j) (fun k _ hk ↦ by rw [hT k j, ite_eq_right hk, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [hsum, hS i (τ j), hT (τ j) j, ite_eq_left rfl]
  change (if i = σ (τ j) then boolSign (ε (τ j)) else 0) * boolSign (δ j) =
    if i = (σ * τ) j then boolSign (xor (ε (τ j)) (δ j)) else 0
  by_cases hij : i = σ (τ j)
  · simp only [Equiv.Perm.mul_apply, hij, ↓reduceIte, boolSign_xor]
  · simp [Equiv.Perm.mul_apply, hij]

/-- The transpose of a signed-permutation matrix is a signed-permutation matrix. -/
theorem isSignedPermMatrix_transpose {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSignedPermMatrix S) :
    IsSignedPermMatrix Sᵀ := by
  rcases hS with ⟨σ, ε, hS⟩
  refine ⟨σ.symm, fun j ↦ ε (σ.symm j), fun i j ↦ ?_⟩
  rw [Matrix.transpose_apply, hS j i]
  by_cases hij : i = σ.symm j
  · have hji : j = σ i := by rw [hij, Equiv.apply_symm_apply]
    rw [ite_eq_left hji, ite_eq_left hij, hij]
  · have hji : j ≠ σ i := fun h ↦ hij (by rw [h, Equiv.symm_apply_apply])
    rw [ite_eq_right hji, ite_eq_right hij]

/-- A signed-permutation matrix satisfies `S * Sᵀ = 1`. -/
theorem IsSignedPermMatrix.mul_transpose_eq_one {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) : S * Sᵀ = 1 := by
  rcases hS with ⟨σ, ε, hS⟩
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin n, S i k * Sᵀ k j = S i (σ.symm i) * S j (σ.symm i) :=
    Finset.sum_eq_single (σ.symm i)
      (fun k _ hk ↦ by
        rw [hS i k, ite_eq_right (fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])), zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [hsum, hS i (σ.symm i), hS j (σ.symm i), Equiv.apply_symm_apply, ite_eq_left rfl]
  by_cases hij : i = j
  · subst hij; simpa [boolSign] using boolSign_sq (ε (σ.symm i))
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero]

/-- A signed-permutation matrix satisfies `Sᵀ * S = 1`. -/
theorem IsSignedPermMatrix.transpose_mul_eq_one {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) : Sᵀ * S = 1 := by
  simpa [Matrix.transpose_transpose] using (isSignedPermMatrix_transpose hS).mul_transpose_eq_one

/-- Every signed-permutation matrix has determinant `1` or `-1`. -/
theorem IsSignedPermMatrix.det_eq_pm_one {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) : S.det = 1 ∨ S.det = -1 := by
  have hsq : S.det * S.det = 1 := by
    calc S.det * S.det = S.det * Sᵀ.det := by rw [Matrix.det_transpose]
      _ = (S * Sᵀ).det := (Matrix.det_mul S Sᵀ).symm
      _ = 1 := by rw [hS.mul_transpose_eq_one, Matrix.det_one]
  exact mul_self_eq_one_iff.mp hsq

/-- Every signed-permutation matrix has unit determinant. -/
theorem IsSignedPermMatrix.isUnit_det {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) : IsUnit S.det :=
  hS.det_eq_pm_one.elim (fun h ↦ h ▸ isUnit_one) (fun h ↦ h ▸ isUnit_one.neg)

theorem IsSignedPermMatrix.det_ne_zero {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) : S.det ≠ 0 := hS.isUnit_det.ne_zero

/-- Explicit coordinate formula for `S *ᵥ x` when `S` is a signed-permutation matrix. -/
theorem IsSignedPermMatrix.mulVec_apply_of_spec {S : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool}
    (hS : ∀ i j, S i j = if i = σ j then (if ε j then -1 else 1) else 0)
    (x : Fin n → ℝ) (i : Fin n) :
    (S *ᵥ x) i = (if ε (σ.symm i) then -1 else 1) * x (σ.symm i) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single (σ.symm i)
    (fun k _ hk ↦ by
      rw [hS i k, ite_eq_right (fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])), zero_mul])
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  rw [hS i (σ.symm i), Equiv.apply_symm_apply, ite_eq_left rfl]

private lemma transpose_mulVec_apply_of_spec {S : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool}
    (hS : ∀ i j, S i j = if i = σ j then (if ε j then -1 else 1) else 0)
    (y : Fin n → ℝ) (j : Fin n) :
    (Sᵀ *ᵥ y) j = (if ε j then -1 else 1) * y (σ j) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single (σ j)
    (fun k _ hk ↦ by rw [Matrix.transpose_apply, hS k j, ite_eq_right hk, zero_mul])
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  rw [Matrix.transpose_apply, hS (σ j) j, ite_eq_left rfl]

/-- Signed-permutation matrices map closed axis-aligned hypercubes to closed hypercubes of the
same side length. -/
theorem IsSignedPermMatrix.image_closedHypercube {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (c : Fin n → ℝ) (r : ℝ) :
    (fun x ↦ S *ᵥ x) '' closedHypercube c r = closedHypercube (S *ᵥ c) r := by
  rcases hS with ⟨σ, ε, hSspec⟩
  have hS : IsSignedPermMatrix S := ⟨σ, ε, hSspec⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine mem_closedHypercube_iff.mpr fun i ↦ ?_
    dsimp only
    rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec x i,
      IsSignedPermMatrix.mulVec_apply_of_spec hSspec c i]
    have hxi := mem_closedHypercube_iff.mp hx (σ.symm i)
    cases ε (σ.symm i) <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] <;>
      exact ⟨by linarith, by linarith⟩
  · intro hy
    refine ⟨Sᵀ *ᵥ y, mem_closedHypercube_iff.mpr fun j ↦ ?_, ?_⟩
    · rw [transpose_mulVec_apply_of_spec hSspec y j]
      have hyj := mem_closedHypercube_iff.mp hy (σ j)
      rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec c (σ j), Equiv.symm_apply_apply] at hyj
      cases hε : ε j <;>
        simp only [hε, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at hyj ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    · dsimp only; rw [Matrix.mulVec_mulVec, hS.mul_transpose_eq_one, Matrix.one_mulVec]

/-- Signed-permutation matrices map open axis-aligned hypercubes to open hypercubes of the same
side length. -/
theorem IsSignedPermMatrix.image_openHypercube {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (c : Fin n → ℝ) (r : ℝ) :
    (fun x ↦ S *ᵥ x) '' openHypercube c r = openHypercube (S *ᵥ c) r := by
  rcases hS with ⟨σ, ε, hSspec⟩
  have hS : IsSignedPermMatrix S := ⟨σ, ε, hSspec⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine mem_openHypercube_iff.mpr fun i ↦ ?_
    dsimp only
    rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec x i,
      IsSignedPermMatrix.mulVec_apply_of_spec hSspec c i]
    have hxi := mem_openHypercube_iff.mp hx (σ.symm i)
    cases ε (σ.symm i) <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] <;>
      exact ⟨by linarith, by linarith⟩
  · intro hy
    refine ⟨Sᵀ *ᵥ y, mem_openHypercube_iff.mpr fun j ↦ ?_, ?_⟩
    · rw [transpose_mulVec_apply_of_spec hSspec y j]
      have hyj := mem_openHypercube_iff.mp hy (σ j)
      rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec c (σ j), Equiv.symm_apply_apply] at hyj
      cases hε : ε j <;>
        simp only [hε, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at hyj ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    · dsimp only; rw [Matrix.mulVec_mulVec, hS.mul_transpose_eq_one, Matrix.one_mulVec]

/-- Signed-permutation matrices preserve the squared Euclidean norm `∑ i, (x i) ^ 2`. -/
theorem IsSignedPermMatrix.sum_sq_mulVec {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (x : Fin n → ℝ) :
    ∑ i : Fin n, ((S *ᵥ x) i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rcases hS with ⟨σ, ε, hSspec⟩
  calc ∑ i : Fin n, ((S *ᵥ x) i) ^ 2
      = ∑ i : Fin n, ((if ε (σ.symm i) then (-1 : ℝ) else 1) * x (σ.symm i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec x i]
    _ = ∑ i : Fin n, (x (σ.symm i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by cases ε (σ.symm i) <;> simp
    _ = ∑ i : Fin n, (x i) ^ 2 := Equiv.sum_comp σ.symm (fun j ↦ (x j) ^ 2)

/-- Explicit bijection between `Equiv.Perm (Fin n) × (Fin n → Bool)` and the subtype of
`n × n` signed-permutation matrices. -/
def signedPermMatrixEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × (Fin n → Bool) ≃
      {S : Matrix (Fin n) (Fin n) ℝ // IsSignedPermMatrix S} := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨Matrix.of fun i j ↦ if i = p.1 j then (if p.2 j then -1 else 1) else 0,
      ⟨p.1, p.2, fun _ _ ↦ rfl⟩⟩) ⟨?_, ?_⟩
  · rintro ⟨σ₁, ε₁⟩ ⟨σ₂, ε₂⟩ h
    have hmat : ∀ i j,
        (if i = σ₁ j then (if ε₁ j then (-1 : ℝ) else 1) else 0) =
          if i = σ₂ j then (if ε₂ j then (-1 : ℝ) else 1) else 0 := fun i j ↦
      congr_fun (congr_fun (congr_arg Subtype.val h) i) j
    have hσ : σ₁ = σ₂ := by
      ext j
      have hj := hmat (σ₁ j) j; rw [ite_eq_left rfl] at hj
      by_contra hne
      have hne' : σ₁ j ≠ σ₂ j := fun h' ↦ hne (congr_arg Fin.val h')
      rw [ite_eq_right hne'] at hj
      cases h1 : ε₁ j <;> simp [h1] at hj
    subst hσ
    have hε : ε₁ = ε₂ := by
      ext j
      have hj := hmat (σ₁ j) j; simp only [↓reduceIte] at hj
      cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp [h1, h2] at hj ⊢ <;> norm_num at hj
    rw [hε]
  · rintro ⟨S, σ, ε, hS⟩
    exact ⟨(σ, ε), Subtype.ext (Matrix.ext fun i j ↦ (hS i j).symm)⟩

/-- Canonical `Fintype` instance on `{S : Matrix (Fin n) (Fin n) ℝ // IsSignedPermMatrix S}`. -/
instance instFintypeSignedPermMatrix (n : ℕ) :
    Fintype {S : Matrix (Fin n) (Fin n) ℝ // IsSignedPermMatrix S} :=
  Fintype.ofEquiv _ (signedPermMatrixEquiv n)

/-- The signed-permutation matrix group `B'_n` has cardinality `2 ^ n * n!`. -/
theorem card_signedPermMatrix_eq (n : ℕ) :
    Fintype.card {S : Matrix (Fin n) (Fin n) ℝ // IsSignedPermMatrix S} = 2 ^ n * n.factorial := by
  rw [← Fintype.card_congr (signedPermMatrixEquiv n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]

end SignedPermMatrix

/-! ### Contact relations between axis-aligned hypercubes -/

section HypercubeContacts

variable {n : ℕ}

/-- Two axis-aligned hypercubes *share a full facet* when `r₁ = r₂`, their centers differ by
`r₁` in one coordinate, and they agree in all remaining coordinates. -/
def HypercubesShareFullFacet (c₁ : Fin n → ℝ) (r₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) : Prop :=
  r₁ = r₂ ∧ ∃ i : Fin n, |c₁ i - c₂ i| = r₁ ∧ ∀ j ≠ i, c₁ j = c₂ j

theorem hypercubesShareFullFacet_def (c₁ : Fin n → ℝ) (r₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) :
    HypercubesShareFullFacet c₁ r₁ c₂ r₂ =
      (r₁ = r₂ ∧ ∃ i : Fin n, |c₁ i - c₂ i| = r₁ ∧ ∀ j ≠ i, c₁ j = c₂ j) := rfl

@[simp, grind =]
theorem hypercubesShareFullFacet_iff {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ} :
    HypercubesShareFullFacet c₁ r₁ c₂ r₂ ↔
      r₁ = r₂ ∧ ∃ i : Fin n, |c₁ i - c₂ i| = r₁ ∧ ∀ j ≠ i, c₁ j = c₂ j := Iff.rfl

/-- Two axis-aligned hypercubes *properly touch* when their centers are separated by `(r₁ + r₂)/2`
along one coordinate and strictly less than `(r₁ + r₂)/2` in every other coordinate. -/
def HypercubesProperlyTouch (c₁ : Fin n → ℝ) (r₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) : Prop :=
  ∃ i : Fin n, |c₁ i - c₂ i| = (r₁ + r₂) / 2 ∧ ∀ j ≠ i, |c₁ j - c₂ j| < (r₁ + r₂) / 2

theorem hypercubesProperlyTouch_def (c₁ : Fin n → ℝ) (r₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) :
    HypercubesProperlyTouch c₁ r₁ c₂ r₂ =
      (∃ i : Fin n, |c₁ i - c₂ i| = (r₁ + r₂) / 2 ∧ ∀ j ≠ i, |c₁ j - c₂ j| < (r₁ + r₂) / 2) := rfl

@[simp, grind =]
theorem hypercubesProperlyTouch_iff {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ} :
    HypercubesProperlyTouch c₁ r₁ c₂ r₂ ↔
      ∃ i : Fin n, |c₁ i - c₂ i| = (r₁ + r₂) / 2 ∧ ∀ j ≠ i, |c₁ j - c₂ j| < (r₁ + r₂) / 2 :=
  Iff.rfl

/-- Two axis-aligned hypercubes *share a corner* when they have a common vertex. -/
def HypercubesShareCorner (c₁ : Fin n → ℝ) (r₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) : Prop :=
  ∃ v : Fin n → ℝ,
    (∀ i, v i = c₁ i - r₁ / 2 ∨ v i = c₁ i + r₁ / 2) ∧
    (∀ i, v i = c₂ i - r₂ / 2 ∨ v i = c₂ i + r₂ / 2)

theorem hypercubesShareCorner_def (c₁ : Fin n → ℝ) (r₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) :
    HypercubesShareCorner c₁ r₁ c₂ r₂ =
      (∃ v : Fin n → ℝ,
        (∀ i, v i = c₁ i - r₁ / 2 ∨ v i = c₁ i + r₁ / 2) ∧
        (∀ i, v i = c₂ i - r₂ / 2 ∨ v i = c₂ i + r₂ / 2)) := rfl

@[simp, grind =]
theorem hypercubesShareCorner_iff {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ} :
    HypercubesShareCorner c₁ r₁ c₂ r₂ ↔
      ∃ v : Fin n → ℝ,
        (∀ i, v i = c₁ i - r₁ / 2 ∨ v i = c₁ i + r₁ / 2) ∧
        (∀ i, v i = c₂ i - r₂ / 2 ∨ v i = c₂ i + r₂ / 2) := Iff.rfl

theorem HypercubesShareFullFacet.symm {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ}
    (h : HypercubesShareFullFacet c₁ r₁ c₂ r₂) : HypercubesShareFullFacet c₂ r₂ c₁ r₁ := by
  rcases h with ⟨rfl, i, hi, hj⟩
  exact ⟨rfl, i, by rw [abs_sub_comm]; exact hi, fun j hji ↦ (hj j hji).symm⟩

theorem HypercubesProperlyTouch.symm {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ}
    (h : HypercubesProperlyTouch c₁ r₁ c₂ r₂) : HypercubesProperlyTouch c₂ r₂ c₁ r₁ := by
  rcases h with ⟨i, hi, hj⟩
  exact ⟨i, by rw [abs_sub_comm, add_comm]; exact hi,
    fun j hji ↦ by rw [abs_sub_comm, add_comm]; exact hj j hji⟩

theorem HypercubesShareCorner.symm {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ}
    (h : HypercubesShareCorner c₁ r₁ c₂ r₂) : HypercubesShareCorner c₂ r₂ c₁ r₁ :=
  let ⟨v, h1, h2⟩ := h; ⟨v, h2, h1⟩

theorem HypercubesShareFullFacet.properlyTouch {c₁ c₂ : Fin n → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h : HypercubesShareFullFacet c₁ r₁ c₂ r₂) : HypercubesProperlyTouch c₁ r₁ c₂ r₂ := by
  rcases h with ⟨rfl, i, hi, hj⟩
  exact ⟨i, by linarith, fun j hji ↦ by rw [hj j hji, sub_self, abs_zero]; linarith⟩

theorem hypercubesShareFullFacet_vadd_iff (v c₁ c₂ : Fin n → ℝ) (r₁ r₂ : ℝ) :
    HypercubesShareFullFacet (c₁ + v) r₁ (c₂ + v) r₂ ↔ HypercubesShareFullFacet c₁ r₁ c₂ r₂ := by
  simp only [hypercubesShareFullFacet_iff, Pi.add_apply, add_sub_add_right_eq_sub, add_left_inj]

theorem hypercubesProperlyTouch_vadd_iff (v c₁ c₂ : Fin n → ℝ) (r₁ r₂ : ℝ) :
    HypercubesProperlyTouch (c₁ + v) r₁ (c₂ + v) r₂ ↔ HypercubesProperlyTouch c₁ r₁ c₂ r₂ := by
  simp only [hypercubesProperlyTouch_iff, Pi.add_apply, add_sub_add_right_eq_sub]

theorem hypercubesShareCorner_vadd_iff (v c₁ c₂ : Fin n → ℝ) (r₁ r₂ : ℝ) :
    HypercubesShareCorner (c₁ + v) r₁ (c₂ + v) r₂ ↔ HypercubesShareCorner c₁ r₁ c₂ r₂ := by
  refine ⟨fun ⟨w, h1, h2⟩ ↦ ⟨w - v, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨w, h1, h2⟩ ↦ ⟨w + v, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases h1 i with h | h <;> simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases h2 i with h | h <;> simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases h1 i with h | h <;> simp only [Pi.add_apply] at h ⊢
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases h2 i with h | h <;> simp only [Pi.add_apply] at h ⊢
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem IsSignedPermMatrix.hypercubesShareFullFacet_iff {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (c₁ c₂ : Fin n → ℝ) (r₁ r₂ : ℝ) :
    HypercubesShareFullFacet (S *ᵥ c₁) r₁ (S *ᵥ c₂) r₂ ↔ HypercubesShareFullFacet c₁ r₁ c₂ r₂ := by
  rcases hS with ⟨σ, ε, hSspec⟩
  have hsub : ∀ i, |(S *ᵥ c₁) i - (S *ᵥ c₂) i| = |c₁ (σ.symm i) - c₂ (σ.symm i)| := fun i ↦ by
    rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec c₁ i,
      IsSignedPermMatrix.mulVec_apply_of_spec hSspec c₂ i, ← mul_sub, abs_mul]
    cases ε (σ.symm i) <;> simp
  have heq : ∀ i, (S *ᵥ c₁) i = (S *ᵥ c₂) i ↔ c₁ (σ.symm i) = c₂ (σ.symm i) := fun i ↦ by
    rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec c₁ i,
      IsSignedPermMatrix.mulVec_apply_of_spec hSspec c₂ i]
    cases ε (σ.symm i) <;> simp
  refine ⟨fun ⟨hr, i, hi, hj⟩ ↦ ⟨hr, σ.symm i, by rwa [← hsub i], fun j hji ↦ ?_⟩,
    fun ⟨hr, i, hi, hj⟩ ↦ ⟨hr, σ i, by rw [hsub (σ i), Equiv.symm_apply_apply]; exact hi,
      fun j hji ↦ (heq j).mpr (hj (σ.symm j) fun h ↦ hji (by rw [← h, Equiv.apply_symm_apply]))⟩⟩
  simpa only [Equiv.symm_apply_apply] using
    (heq (σ j)).mp (hj (σ j) fun h ↦ hji (by rw [← h, Equiv.symm_apply_apply]))

theorem IsSignedPermMatrix.hypercubesProperlyTouch_iff {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (c₁ c₂ : Fin n → ℝ) (r₁ r₂ : ℝ) :
    HypercubesProperlyTouch (S *ᵥ c₁) r₁ (S *ᵥ c₂) r₂ ↔ HypercubesProperlyTouch c₁ r₁ c₂ r₂ := by
  rcases hS with ⟨σ, ε, hSspec⟩
  have hsub : ∀ i, |(S *ᵥ c₁) i - (S *ᵥ c₂) i| = |c₁ (σ.symm i) - c₂ (σ.symm i)| := fun i ↦ by
    rw [IsSignedPermMatrix.mulVec_apply_of_spec hSspec c₁ i,
      IsSignedPermMatrix.mulVec_apply_of_spec hSspec c₂ i, ← mul_sub, abs_mul]
    cases ε (σ.symm i) <;> simp
  refine ⟨fun ⟨i, hi, hj⟩ ↦ ⟨σ.symm i, by rwa [← hsub i], fun j hji ↦ ?_⟩,
    fun ⟨i, hi, hj⟩ ↦ ⟨σ i, by rw [hsub (σ i), Equiv.symm_apply_apply]; exact hi, fun j hji ↦ by
      rw [hsub j]; exact hj (σ.symm j) fun h ↦ hji (by rw [← h, Equiv.apply_symm_apply])⟩⟩
  simpa only [hsub (σ j), Equiv.symm_apply_apply] using
    hj (σ j) fun h ↦ hji (by rw [← h, Equiv.symm_apply_apply])

theorem IsSignedPermMatrix.hypercubesShareCorner_iff {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (c₁ c₂ : Fin n → ℝ) (r₁ r₂ : ℝ) :
    HypercubesShareCorner (S *ᵥ c₁) r₁ (S *ᵥ c₂) r₂ ↔ HypercubesShareCorner c₁ r₁ c₂ r₂ := by
  have hfwd : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (_ : IsSignedPermMatrix M) {a₁ a₂ : Fin n → ℝ},
      HypercubesShareCorner a₁ r₁ a₂ r₂ → HypercubesShareCorner (M *ᵥ a₁) r₁ (M *ᵥ a₂) r₂ := by
    rintro M ⟨σ, ε, hM⟩ a₁ a₂ ⟨v, h1, h2⟩
    refine ⟨M *ᵥ v, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [IsSignedPermMatrix.mulVec_apply_of_spec hM v i,
        IsSignedPermMatrix.mulVec_apply_of_spec hM a₁ i]
      rcases h1 (σ.symm i) with hv | hv <;> rw [hv] <;> cases ε (σ.symm i)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp; ring)
      · exact Or.inr (by simp)
      · exact Or.inl (by simp; ring)
    · rw [IsSignedPermMatrix.mulVec_apply_of_spec hM v i,
        IsSignedPermMatrix.mulVec_apply_of_spec hM a₂ i]
      rcases h2 (σ.symm i) with hv | hv <;> rw [hv] <;> cases ε (σ.symm i)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp; ring)
      · exact Or.inr (by simp)
      · exact Or.inl (by simp; ring)
  refine ⟨fun h ↦ ?_, hfwd hS⟩
  have h' := hfwd (isSignedPermMatrix_transpose hS) h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS.transpose_mul_eq_one,
    Matrix.one_mulVec, Matrix.one_mulVec] at h'

end HypercubeContacts

/-! ### Hypercube tilings, symmetries, and matrix lattices -/

section Tilings

variable {n : ℕ}

/-- A collection `𝒯` of `(center, side)` pairs is an *axis-aligned hypercube tiling* of
`Fin n → ℝ` if every tile has positive side length, the closed hypercubes cover `Fin n → ℝ`,
and distinct tiles intersect in a set of Lebesgue measure zero. -/
def IsHypercubeTiling (𝒯 : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  (∀ t ∈ 𝒯, 0 < t.2) ∧
  (⋃ t ∈ 𝒯, closedHypercube t.1 t.2) = Set.univ ∧
  ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ →
    volume (closedHypercube t₁.1 t₁.2 ∩ closedHypercube t₂.1 t₂.2) = 0

theorem isHypercubeTiling_def (𝒯 : Set ((Fin n → ℝ) × ℝ)) :
    IsHypercubeTiling 𝒯 =
      ((∀ t ∈ 𝒯, 0 < t.2) ∧
       (⋃ t ∈ 𝒯, closedHypercube t.1 t.2) = Set.univ ∧
       ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ →
         volume (closedHypercube t₁.1 t₁.2 ∩ closedHypercube t₂.1 t₂.2) = 0) := rfl

@[simp, grind =]
theorem isHypercubeTiling_iff {𝒯 : Set ((Fin n → ℝ) × ℝ)} :
    IsHypercubeTiling 𝒯 ↔
      (∀ t ∈ 𝒯, 0 < t.2) ∧
      (⋃ t ∈ 𝒯, closedHypercube t.1 t.2) = Set.univ ∧
      ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ →
        volume (closedHypercube t₁.1 t₁.2 ∩ closedHypercube t₂.1 t₂.2) = 0 := Iff.rfl

theorem IsHypercubeTiling.pos {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h : IsHypercubeTiling 𝒯)
    {t : (Fin n → ℝ) × ℝ} (ht : t ∈ 𝒯) : 0 < t.2 := h.1 t ht

theorem IsHypercubeTiling.covers {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h : IsHypercubeTiling 𝒯)
    (x : Fin n → ℝ) : ∃ t ∈ 𝒯, x ∈ closedHypercube t.1 t.2 := by
  have hx : x ∈ ⋃ t ∈ 𝒯, closedHypercube t.1 t.2 := h.2.1.symm ▸ Set.mem_univ x
  simpa only [Set.mem_iUnion, exists_prop] using hx

theorem IsHypercubeTiling.disjoint_openHypercube {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (h : IsHypercubeTiling 𝒯) {t₁ t₂ : (Fin n → ℝ) × ℝ}
    (ht₁ : t₁ ∈ 𝒯) (ht₂ : t₂ ∈ 𝒯) (hne : t₁ ≠ t₂) :
    Disjoint (openHypercube t₁.1 t₁.2) (openHypercube t₂.1 t₂.2) :=
  (volume_closedHypercube_inter_eq_zero_iff (h.pos ht₁) (h.pos ht₂)).mp (h.2.2 t₁ ht₁ t₂ ht₂ hne)

/-- Every hypercube tiling of `Fin n → ℝ` is countable. -/
theorem IsHypercubeTiling.countable {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h : IsHypercubeTiling 𝒯) :
    𝒯.Countable :=
  Set.PairwiseDisjoint.countable_of_isOpen (s := fun t ↦ openHypercube t.1 t.2)
    (fun _ ht₁ _ ht₂ hne ↦ h.disjoint_openHypercube ht₁ ht₂ hne)
    (fun t _ ↦ isOpen_openHypercube t.1 t.2)
    (fun t ht ↦ ⟨t.1, center_mem_openHypercube (h.pos ht)⟩)

/-- Local finiteness of hypercube tilings with side lengths bounded below by `r₀ > 0`: only
finitely many tiles intersect any bounded subset `K` of `Fin n → ℝ`. -/
theorem IsHypercubeTiling.finite_inter_bounded {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (h : IsHypercubeTiling 𝒯) {r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : ∀ t ∈ 𝒯, r₀ ≤ t.2)
    {K : Set (Fin n → ℝ)} (hK : Bornology.IsBounded K) :
    {t ∈ 𝒯 | (closedHypercube t.1 t.2 ∩ K).Nonempty}.Finite := by
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).mp hK
  let M : ℝ := max R 0 + r₀
  let S : Set ((Fin n → ℝ) × ℝ) := {t ∈ 𝒯 | (closedHypercube t.1 t.2 ∩ K).Nonempty}
  have hsub_small : ∀ t ∈ S, ∃ a : Fin n → ℝ,
      openHypercube a (r₀ / 2) ⊆ openHypercube t.1 t.2 ∧
      openHypercube a (r₀ / 2) ⊆ closedHypercube (0 : Fin n → ℝ) (2 * M) := by
    rintro t ⟨ht, x, hxt, hxK⟩
    have hxball : dist x 0 ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hKR hxK)).trans (le_max_left R 0)
    have hxcoord : ∀ i, |x i| ≤ max R 0 := fun i ↦ by
      simpa [Real.dist_eq] using (dist_pi_le_iff (le_max_right R 0)).mp hxball i
    have hrt : r₀ ≤ t.2 := hmin t ht
    let a : Fin n → ℝ := fun i ↦ if x i ≤ t.1 i then x i + r₀ / 4 else x i - r₀ / 4
    refine ⟨a, fun y hy ↦ mem_openHypercube_iff.mpr fun i ↦ ?_,
      fun y hy ↦ mem_closedHypercube_iff.mpr fun i ↦ ?_⟩
    · have hyi := mem_openHypercube_iff.mp hy i; have hxi := mem_closedHypercube_iff.mp hxt i
      dsimp only [a] at hyi; split_ifs at hyi with hle <;> exact ⟨by linarith, by linarith⟩
    · have hyi := mem_openHypercube_iff.mp hy i; have hxi := abs_le.mp (hxcoord i)
      dsimp only [a] at hyi; simp only [Pi.zero_apply, zero_sub, zero_add]
      split_ifs at hyi with hle <;> exact ⟨by linarith, by linarith⟩
  choose a ha_in ha_box using hsub_small
  by_contra hinf
  have hSinf : S.Infinite := hinf
  have hpow : (0 : ℝ) < (r₀ / 2) ^ n := pow_pos (half_pos hr₀) n
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M) ^ n / (r₀ / 2) ^ n)
  obtain ⟨F, hFS, hFcard⟩ := hSinf.exists_subset_card_eq N
  have hdisj : (F : Set ((Fin n → ℝ) × ℝ)).PairwiseDisjoint
      fun t ↦ openHypercube t.1 t.2 ∩ closedHypercube (0 : Fin n → ℝ) (2 * M) :=
    fun _ ht₁ _ ht₂ hne ↦ (h.disjoint_openHypercube (hFS ht₁).1 (hFS ht₂).1 hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hsum_le :
      ∑ t ∈ F, volume (openHypercube t.1 t.2 ∩ closedHypercube (0 : Fin n → ℝ) (2 * M)) ≤
        volume (closedHypercube (0 : Fin n → ℝ) (2 * M)) := by
    rw [← measure_biUnion_finset hdisj fun t _ ↦
      (measurableSet_openHypercube t.1 t.2).inter (measurableSet_closedHypercube _ _)]
    exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
  have hlower :
      (N : ENNReal) * ENNReal.ofReal ((r₀ / 2) ^ n) ≤
        ∑ t ∈ F, volume (openHypercube t.1 t.2 ∩ closedHypercube (0 : Fin n → ℝ) (2 * M)) := by
    calc (N : ENNReal) * ENNReal.ofReal ((r₀ / 2) ^ n)
        = ∑ _t ∈ F, ENNReal.ofReal ((r₀ / 2) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
      _ ≤ ∑ t ∈ F, volume (openHypercube t.1 t.2 ∩ closedHypercube (0 : Fin n → ℝ) (2 * M)) :=
          Finset.sum_le_sum fun t ht ↦ by
            have htS : t ∈ S := hFS ht
            rw [← volume_openHypercube (a t htS) (by linarith)]
            exact measure_mono (Set.subset_inter (ha_in t htS) (ha_box t htS))
  have hM : 0 < M := by positivity
  have hbound : (N : ENNReal) * ENNReal.ofReal ((r₀ / 2) ^ n) ≤ ENNReal.ofReal ((2 * M) ^ n) :=
    hlower.trans (hsum_le.trans_eq (volume_closedHypercube _ (by positivity)))
  have hbound_real : (N : ℝ) * (r₀ / 2) ^ n ≤ (2 * M) ^ n := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
  exact ((div_lt_iff₀ hpow).mp hN).not_ge hbound_real

/-- A hypercube tiling is *unilateral* if no two distinct tiles share a full facet. -/
def IsUnilateralHypercubeTiling (𝒯 : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  IsHypercubeTiling 𝒯 ∧
    ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → ¬ HypercubesShareFullFacet t₁.1 t₁.2 t₂.1 t₂.2

theorem isUnilateralHypercubeTiling_def (𝒯 : Set ((Fin n → ℝ) × ℝ)) :
    IsUnilateralHypercubeTiling 𝒯 =
      (IsHypercubeTiling 𝒯 ∧
        ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → ¬ HypercubesShareFullFacet t₁.1 t₁.2 t₂.1 t₂.2) := rfl

@[simp, grind =]
theorem isUnilateralHypercubeTiling_iff {𝒯 : Set ((Fin n → ℝ) × ℝ)} :
    IsUnilateralHypercubeTiling 𝒯 ↔
      IsHypercubeTiling 𝒯 ∧
        ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → ¬ HypercubesShareFullFacet t₁.1 t₁.2 t₂.1 t₂.2 := Iff.rfl

/-- Affine symmetry action `(S, v)` sending `(c, r)` to `(S *ᵥ c + v, r)`. -/
def hypercubeTilingSymmetry (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (𝒯 : Set ((Fin n → ℝ) × ℝ)) : Set ((Fin n → ℝ) × ℝ) :=
  (fun p ↦ (S *ᵥ p.1 + v, p.2)) '' 𝒯

theorem hypercubeTilingSymmetry_def (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (𝒯 : Set ((Fin n → ℝ) × ℝ)) :
    hypercubeTilingSymmetry S v 𝒯 = (fun p ↦ (S *ᵥ p.1 + v, p.2)) '' 𝒯 := rfl

@[simp, grind =]
theorem mem_hypercubeTilingSymmetry_iff {S : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p : (Fin n → ℝ) × ℝ} :
    p ∈ hypercubeTilingSymmetry S v 𝒯 ↔ ∃ q ∈ 𝒯, (S *ᵥ q.1 + v, q.2) = p := Iff.rfl

@[simp]
theorem hypercubeTilingSymmetry_one_zero (𝒯 : Set ((Fin n → ℝ) × ℝ)) :
    hypercubeTilingSymmetry (1 : Matrix (Fin n) (Fin n) ℝ) 0 𝒯 = 𝒯 := by
  ext ⟨c, r⟩; simp

theorem hypercubeTilingSymmetry_comp (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (v₁ v₂ : Fin n → ℝ)
    (𝒯 : Set ((Fin n → ℝ) × ℝ)) :
    hypercubeTilingSymmetry S₁ v₁ (hypercubeTilingSymmetry S₂ v₂ 𝒯) =
      hypercubeTilingSymmetry (S₁ * S₂) (S₁ *ᵥ v₂ + v₁) 𝒯 := by
  ext ⟨c, r⟩; simp only [mem_hypercubeTilingSymmetry_iff]
  exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, h⟩ ↦
      ⟨q, hq, by simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc] using h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨(S₂ *ᵥ q.1 + v₂, q.2), ⟨q, hq, rfl⟩,
      by simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc] using h⟩⟩

/-- Applying a signed-permutation affine symmetry `(S, v)` preserves `IsHypercubeTiling`. -/
theorem IsHypercubeTiling.symmetry {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSignedPermMatrix S) (v : Fin n → ℝ) :
    IsHypercubeTiling (hypercubeTilingSymmetry S v 𝒯) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact h𝒯.1 t ht
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    obtain ⟨t, ht, hxt⟩ := h𝒯.covers (Sᵀ *ᵥ (x - v))
    refine ⟨(S *ᵥ t.1 + v, t.2), ⟨t, ht, rfl⟩, ?_⟩
    have hmem : S *ᵥ (Sᵀ *ᵥ (x - v)) ∈ closedHypercube (S *ᵥ t.1) t.2 := by
      rw [← hS.image_closedHypercube t.1 t.2]; exact ⟨_, hxt, rfl⟩
    rw [Matrix.mulVec_mulVec, hS.mul_transpose_eq_one, Matrix.one_mulVec] at hmem
    have hvmem : v + (x - v) ∈ v +ᵥ closedHypercube (S *ᵥ t.1) t.2 := Set.vadd_mem_vadd_set hmem
    rw [vadd_closedHypercube, add_sub_cancel, add_comm] at hvmem
    exact hvmem
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    have htne : t₁ ≠ t₂ := fun h ↦ hne (by rw [h])
    change volume (closedHypercube (S *ᵥ t₁.1 + v) t₁.2 ∩ closedHypercube (S *ᵥ t₂.1 + v) t₂.2) = 0
    rw [volume_closedHypercube_inter_eq_zero_iff (h𝒯.pos ht₁) (h𝒯.pos ht₂), Set.disjoint_left]
    intro x hx₁ hx₂
    have hpre : ∀ t : (Fin n → ℝ) × ℝ, x ∈ openHypercube (S *ᵥ t.1 + v) t.2 →
        Sᵀ *ᵥ (x - v) ∈ openHypercube t.1 t.2 := fun t hxt ↦ by
      have h1 : x - v ∈ openHypercube (S *ᵥ t.1) t.2 := by
        have hv : (-v) +ᵥ x ∈ (-v) +ᵥ openHypercube (S *ᵥ t.1 + v) t.2 := Set.vadd_mem_vadd_set hxt
        rw [vadd_openHypercube, show -v + (S *ᵥ t.1 + v) = S *ᵥ t.1 by abel] at hv
        simpa [vadd_eq_add, sub_eq_neg_add] using hv
      rw [← hS.image_openHypercube] at h1
      rcases h1 with ⟨y, hy, hyx⟩
      have : Sᵀ *ᵥ (x - v) = y := by
        rw [← hyx, Matrix.mulVec_mulVec, hS.transpose_mul_eq_one, Matrix.one_mulVec]
      rwa [this]
    exact Set.disjoint_left.mp (h𝒯.disjoint_openHypercube ht₁ ht₂ htne) (hpre t₁ hx₁) (hpre t₂ hx₂)

/-- Applying a signed-permutation affine symmetry `(S, v)` preserves
`IsUnilateralHypercubeTiling`. -/
theorem IsUnilateralHypercubeTiling.symmetry {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (h𝒯 : IsUnilateralHypercubeTiling 𝒯) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (v : Fin n → ℝ) :
    IsUnilateralHypercubeTiling (hypercubeTilingSymmetry S v 𝒯) := by
  refine ⟨h𝒯.1.symmetry hS v, ?_⟩
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne hshare
  rw [hypercubesShareFullFacet_vadd_iff, hS.hypercubesShareFullFacet_iff] at hshare
  exact h𝒯.2 t₁ ht₁ t₂ ht₂ (fun h ↦ hne (by rw [h])) hshare

/-- A hypercube tiling `𝒯` is *equitransitive* if any two tiles of the same side length are
mapped to each other by a signed-permutation affine symmetry preserving `𝒯`. -/
def IsEquitransitiveHypercubeTiling (𝒯 : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁.2 = t₂.2 →
    ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      IsSignedPermMatrix S ∧ hypercubeTilingSymmetry S v 𝒯 = 𝒯 ∧ S *ᵥ t₁.1 + v = t₂.1

theorem isEquitransitiveHypercubeTiling_def (𝒯 : Set ((Fin n → ℝ) × ℝ)) :
    IsEquitransitiveHypercubeTiling 𝒯 =
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁.2 = t₂.2 →
        ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
          IsSignedPermMatrix S ∧ hypercubeTilingSymmetry S v 𝒯 = 𝒯 ∧ S *ᵥ t₁.1 + v = t₂.1) := rfl

@[simp, grind =]
theorem isEquitransitiveHypercubeTiling_iff {𝒯 : Set ((Fin n → ℝ) × ℝ)} :
    IsEquitransitiveHypercubeTiling 𝒯 ↔
      ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁.2 = t₂.2 →
        ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
          IsSignedPermMatrix S ∧ hypercubeTilingSymmetry S v 𝒯 = 𝒯 ∧ S *ᵥ t₁.1 + v = t₂.1 :=
  Iff.rfl

/-! ### Full-rank matrix lattices `B ℤⁿ` -/

/-- The additive subgroup `B ℤⁿ = { B *ᵥ z | z : Fin n → ℤ }` of `Fin n → ℝ`. -/
def matrixLattice (B : Matrix (Fin n) (Fin n) ℝ) : AddSubgroup (Fin n → ℝ) where
  carrier := Set.range fun z : Fin n → ℤ ↦ B *ᵥ fun i ↦ (z i : ℝ)
  add_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    refine ⟨z₁ + z₂, ?_⟩
    dsimp only
    rw [show (fun i ↦ (((z₁ + z₂) i : ℤ) : ℝ)) = (fun i ↦ (z₁ i : ℝ)) + fun i ↦ (z₂ i : ℝ) by
      ext i; simp, Matrix.mulVec_add]
  zero_mem' := ⟨0, by
    dsimp only
    rw [show (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℤ) : ℝ)) = 0 by ext i; simp,
      Matrix.mulVec_zero]⟩
  neg_mem' := by
    rintro _ ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    dsimp only
    rw [show (fun i ↦ (((-z) i : ℤ) : ℝ)) = -(fun i ↦ (z i : ℝ)) by ext i; simp,
      Matrix.mulVec_neg]

theorem matrixLattice_def (B : Matrix (Fin n) (Fin n) ℝ) :
    (matrixLattice B : Set (Fin n → ℝ)) =
      Set.range fun z : Fin n → ℤ ↦ B *ᵥ fun i ↦ (z i : ℝ) := rfl

@[simp, grind =]
theorem mem_matrixLattice_iff {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ matrixLattice B ↔ ∃ z : Fin n → ℤ, B *ᵥ (fun i ↦ (z i : ℝ)) = x := Iff.rfl

private def matrixLinearEquiv {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.equivOfDetNeZero B.mulVecLin (by rwa [Matrix.det_mulVecLin])

private lemma matrixLinearEquiv_apply {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (x : Fin n → ℝ) : matrixLinearEquiv hB x = B *ᵥ x := Matrix.mulVecLin_apply B x

private def matrixBasis {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map (matrixLinearEquiv hB)

private lemma matrixBasis_apply {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) (j i : Fin n) :
    matrixBasis hB j i = B i j := by
  simp only [matrixBasis, Module.Basis.map_apply, Pi.basisFun_apply, matrixLinearEquiv_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]

private lemma matrixLattice_eq_span_matrixBasis {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    matrixLattice B = (Submodule.span ℤ (Set.range (matrixBasis hB))).toAddSubgroup := by
  ext x
  simp only [mem_matrixLattice_iff, Submodule.mem_toAddSubgroup,
    Module.Basis.mem_span_iff_repr_mem]
  constructor
  · rintro ⟨z, rfl⟩ i
    have hsymm : (matrixLinearEquiv hB).symm (B *ᵥ fun k ↦ (z k : ℝ)) = fun k ↦ (z k : ℝ) :=
      (matrixLinearEquiv hB).symm_apply_eq.mpr (matrixLinearEquiv_apply hB _).symm
    have hrepr : (matrixBasis hB).repr (B *ᵥ fun k ↦ (z k : ℝ)) i = (z i : ℝ) := by
      rw [matrixBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, hsymm, Pi.basisFun_repr]
    rw [hrepr]; exact ⟨z i, rfl⟩
  · intro h; choose z hz using h; refine ⟨z, ?_⟩
    rw [← (matrixBasis hB).sum_repr x]; ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hz j, matrixBasis_apply hB j i, eq_intCast, mul_comm]

/-- A full-rank matrix lattice `B ℤⁿ` carries the discrete topology. -/
theorem discreteTopology_matrixLattice {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    DiscreteTopology (matrixLattice B) := by
  rw [matrixLattice_eq_span_matrixBasis hB]; infer_instance

/-- Every matrix lattice `B ℤⁿ` is countable. -/
theorem countable_matrixLattice (B : Matrix (Fin n) (Fin n) ℝ) : Countable (matrixLattice B) :=
  (show Function.Surjective (fun z : Fin n → ℤ ↦
    (⟨B *ᵥ fun i ↦ (z i : ℝ), ⟨z, rfl⟩⟩ : matrixLattice B)) from
    fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩).countable

/-- The image of `[0, 1)^n` under a nonsingular matrix `B` is an additive fundamental domain
of `matrixLattice B` with respect to Lebesgue measure. -/
theorem isAddFundamentalDomain_matrixLattice {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    IsAddFundamentalDomain (matrixLattice B)
      ((fun x ↦ B *ᵥ x) '' halfOpenCornerHypercube (0 : Fin n → ℝ) 1) volume := by
  have heq : (fun x ↦ B *ᵥ x) '' halfOpenCornerHypercube (0 : Fin n → ℝ) 1 =
      ZSpan.fundamentalDomain (matrixBasis hB) := by
    rw [matrixBasis, ← ZSpan.map_fundamentalDomain, ZSpan.fundamentalDomain_pi_basisFun]
    ext y; simp only [Set.mem_image, halfOpenCornerHypercube, Pi.zero_apply, zero_add,
      matrixLinearEquiv_apply]
  rw [heq, matrixLattice_eq_span_matrixBasis hB]
  exact ZSpan.isAddFundamentalDomain' (matrixBasis hB) volume

/-- Exact Lebesgue volume of the canonical parallelepiped `B([0, 1)^n)`. -/
theorem volume_fundamentalDomain_matrixLattice (B : Matrix (Fin n) (Fin n) ℝ) :
    volume ((fun x ↦ B *ᵥ x) '' halfOpenCornerHypercube (0 : Fin n → ℝ) 1) =
      ENNReal.ofReal |B.det| := by
  have hlin : (fun x ↦ B *ᵥ x) '' halfOpenCornerHypercube (0 : Fin n → ℝ) 1 =
      B.mulVecLin '' halfOpenCornerHypercube (0 : Fin n → ℝ) 1 := rfl
  rw [hlin, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin,
    volume_halfOpenCornerHypercube (0 : Fin n → ℝ) zero_le_one, one_pow, ENNReal.ofReal_one,
    mul_one]

/-- Helper: if a countable family of measurable sets has finite sum of measures equal to the
measure of their union, then any two distinct members have measure-zero intersection. -/
private lemma measure_inter_eq_zero_of_measure_iUnion_eq_tsum {ι α : Type*} [Countable ι]
    [MeasurableSpace α] {μ : Measure α} {f : ι → Set α} (hf : ∀ i, MeasurableSet (f i))
    (hfin : (∑' i, μ (f i)) ≠ ⊤) (heq : μ (⋃ i, f i) = ∑' i, μ (f i))
    {i j : ι} (hij : i ≠ j) : μ (f i ∩ f j) = 0 := by
  classical
  let R : Set α := ⋃ k : {k : ι // k ≠ i ∧ k ≠ j}, f k.val
  have hUnion : (⋃ k, f k) = f i ∪ f j ∪ R := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, R]
    constructor
    · rintro ⟨k, hk⟩
      by_cases h1 : k = i
      · exact Or.inl (Or.inl (h1 ▸ hk))
      · by_cases h2 : k = j
        · exact Or.inl (Or.inr (h2 ▸ hk))
        · exact Or.inr ⟨⟨k, h1, h2⟩, hk⟩
    · rintro ((h | h) | ⟨k, hk⟩)
      · exact ⟨i, h⟩
      · exact ⟨j, h⟩
      · exact ⟨k.val, hk⟩
  have hS2 : ∑' k, μ (f k) =
      μ (f i) + μ (f j) + ∑' k : {k : ι // k ≠ i ∧ k ≠ j}, μ (f k.val) := by
    let S2 : Finset ι := {i, j}
    have hsplit : ∑' k, μ (f k) =
        (∑ k ∈ S2, μ (f k)) + ∑' k : ((S2 : Set ι)ᶜ : Set ι), μ (f k.val) :=
      (sum_add_tsum_compl S2 fun k ↦ μ (f k)).symm
    rw [Finset.sum_pair hij] at hsplit
    refine hsplit.trans ?_; congr 1
    let e : {k : ι // k ∈ (S2 : Set ι)ᶜ} ≃ {k : ι // k ≠ i ∧ k ≠ j} :=
      Equiv.subtypeEquivRight fun k ↦ by
        simp [S2, Set.mem_compl_iff, not_or]
    exact Equiv.tsum_eq e (fun k ↦ μ (f k.val))
  have hle : μ (f i ∪ f j ∪ R) + μ (f i ∩ f j) ≤ ∑' k, μ (f k) := by
    calc μ (f i ∪ f j ∪ R) + μ (f i ∩ f j)
        ≤ (μ (f i ∪ f j) + μ R) + μ (f i ∩ f j) :=
          add_le_add_left (measure_union_le (f i ∪ f j) R) _
      _ = (μ (f i ∪ f j) + μ (f i ∩ f j)) + μ R := by ac_rfl
      _ = μ (f i) + μ (f j) + μ R := by rw [measure_union_add_inter (f i) (hf j)]
      _ ≤ μ (f i) + μ (f j) + ∑' k : {k : ι // k ≠ i ∧ k ≠ j}, μ (f k.val) :=
          add_le_add_right (measure_iUnion_le _) _
      _ = ∑' k, μ (f k) := hS2.symm
  rw [← hUnion, heq] at hle
  exact nonpos_iff_eq_zero.mp
    ((ENNReal.add_le_add_iff_left hfin).mp (by simpa [add_zero] using hle))

/-- **Covering-plus-volume fundamental-domain criterion**: if `B` is nonsingular (`B.det ≠ 0`),
`C` is measurable, `matrixLattice B`-translates of `C` cover `Fin n → ℝ` almost everywhere, and
`volume C ≤ ENNReal.ofReal |B.det|`, then `C` is an additive fundamental domain of
`matrixLattice B` with respect to Lebesgue measure. -/
theorem isAddFundamentalDomain_matrixLattice_of_covers_of_volume_le
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) {C : Set (Fin n → ℝ)}
    (hC : MeasurableSet C) (hcov : ∀ᵐ x ∂volume, ∃ v : matrixLattice B, v +ᵥ x ∈ C)
    (hvol : volume C ≤ ENNReal.ofReal |B.det|) :
    IsAddFundamentalDomain (matrixLattice B) C volume := by
  have : Countable (matrixLattice B) := countable_matrixLattice B
  let P : Set (Fin n → ℝ) := (fun x ↦ B *ᵥ x) '' halfOpenCornerHypercube (0 : Fin n → ℝ) 1
  have hP : IsAddFundamentalDomain (matrixLattice B) P volume :=
    isAddFundamentalDomain_matrixLattice hB
  have hPvol : volume P = ENNReal.ofReal |B.det| := volume_fundamentalDomain_matrixLattice B
  have hPfin : volume P ≠ ⊤ := hPvol ▸ ENNReal.ofReal_ne_top
  have hC_decomp : volume C = ∑' v : matrixLattice B, volume ((v +ᵥ C) ∩ P) :=
    hP.measure_eq_tsum C
  have hP_le_union : volume P ≤ volume (⋃ v : matrixLattice B, (v +ᵥ C) ∩ P) := by
    refine measure_mono_ae ?_
    filter_upwards [hcov] with x hx hxP
    rcases hx with ⟨v, hv⟩
    exact Set.mem_iUnion.mpr ⟨-v, ⟨⟨v +ᵥ x, hv, by simp [vadd_vadd]⟩, hxP⟩⟩
  have hC_eq_P : volume C = volume P := le_antisymm (hvol.trans_eq hPvol.symm)
    (hP_le_union.trans ((measure_iUnion_le _).trans_eq hC_decomp.symm))
  have htsum_eq : volume (⋃ v : matrixLattice B, (v +ᵥ C) ∩ P) =
      ∑' v : matrixLattice B, volume ((v +ᵥ C) ∩ P) :=
    le_antisymm (measure_iUnion_le _) (by rw [← hC_decomp, hC_eq_P]; exact hP_le_union)
  have hP_meas : MeasurableSet P := by
    have heq : P = (matrixLinearEquiv hB) '' halfOpenCornerHypercube (0 : Fin n → ℝ) 1 := rfl
    rw [heq, LinearEquiv.image_eq_preimage_symm]
    exact (measurableSet_halfOpenCornerHypercube _ _).preimage
      ((matrixLinearEquiv hB).symm.toLinearMap.continuous_of_finiteDimensional.measurable)
  have hfin : (∑' v : matrixLattice B, volume ((v +ᵥ C) ∩ P)) ≠ ⊤ := by
    rw [← hC_decomp, hC_eq_P]; exact hPfin
  refine IsAddFundamentalDomain.mk'' hC.nullMeasurableSet hcov ?_ (fun v ↦
    (measurePreserving_vadd v volume).quasiMeasurePreserving)
  intro g hg
  change volume ((g +ᵥ C) ∩ C) = 0
  rw [hP.measure_eq_tsum ((g +ᵥ C) ∩ C), tsum_eq_zero_iff]
  intro v
  have heq : (v +ᵥ ((g +ᵥ C) ∩ C)) ∩ P = ((v +ᵥ C) ∩ P) ∩ (((v + g) +ᵥ C) ∩ P) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, neg_add, vadd_vadd,
      add_comm (-g) (-v)]
    tauto
  rw [heq]
  exact measure_inter_eq_zero_of_measure_iUnion_eq_tsum
    (fun w ↦ (hC.const_vadd w).inter hP_meas) hfin htsum_eq
    (fun h ↦ hg (add_left_cancel (h.symm.trans (add_zero v).symm)))

/-- A hypercube tiling `𝒯` is a *lattice hypercube tiling* if there exists a nonsingular matrix
`B` (`B.det ≠ 0`) such that for every side length `r`, the centers of tiles of side `r` are
either empty or a single translate of `matrixLattice B`. -/
def IsLatticeHypercubeTiling (𝒯 : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  IsHypercubeTiling 𝒯 ∧
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
      ∀ r : ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} = ∅ ∨
        ∃ c₀ : Fin n → ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} =
          c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))

theorem isLatticeHypercubeTiling_def (𝒯 : Set ((Fin n → ℝ) × ℝ)) :
    IsLatticeHypercubeTiling 𝒯 =
      (IsHypercubeTiling 𝒯 ∧
        ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
          ∀ r : ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} = ∅ ∨
            ∃ c₀ : Fin n → ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} =
              c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) := rfl

@[simp, grind =]
theorem isLatticeHypercubeTiling_iff {𝒯 : Set ((Fin n → ℝ) × ℝ)} :
    IsLatticeHypercubeTiling 𝒯 ↔
      IsHypercubeTiling 𝒯 ∧
        ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
          ∀ r : ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} = ∅ ∨
            ∃ c₀ : Fin n → ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} =
              c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ)) := Iff.rfl

/-- Every lattice hypercube tiling is equitransitive. -/
theorem IsLatticeHypercubeTiling.isEquitransitive {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (h : IsLatticeHypercubeTiling 𝒯) : IsEquitransitiveHypercubeTiling 𝒯 := by
  rcases h with ⟨_, B, _, hlat⟩
  intro t₁ ht₁ t₂ ht₂ hside
  rcases hlat t₁.2 with hempty | ⟨c₀, hcoset⟩
  · exact (Set.notMem_empty t₁.1 (hempty ▸ ht₁)).elim
  · rcases (hcoset ▸ ht₁ : t₁.1 ∈ c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with ⟨w₁, hw₁, hcw₁⟩
    rcases (hcoset ▸ (show (t₂.1, t₁.2) ∈ 𝒯 from hside ▸ ht₂) :
      t₂.1 ∈ c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with ⟨w₂, hw₂, hcw₂⟩
    refine ⟨1, t₂.1 - t₁.1, isSignedPermMatrix_one, ?_, by simp⟩
    have hvmem : t₂.1 - t₁.1 ∈ matrixLattice B := by
      have hdiff : t₂.1 - t₁.1 = w₂ - w₁ := by
        simp only [vadd_eq_add] at hcw₁ hcw₂; rw [← hcw₁, ← hcw₂]; abel
      rw [hdiff]; exact (matrixLattice B).sub_mem hw₂ hw₁
    ext ⟨c, r⟩; simp only [mem_hypercubeTilingSymmetry_iff, Matrix.one_mulVec]
    constructor
    · rintro ⟨⟨c', r'⟩, hq, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rcases hlat r' with hempty' | ⟨c₀', hcoset'⟩
      · exact (Set.notMem_empty c' (hempty' ▸ hq)).elim
      · rcases (hcoset' ▸ hq : c' ∈ c₀' +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with ⟨w, hw, rfl⟩
        have hmem : c₀' + w + (t₂.1 - t₁.1) ∈ {c | (c, r') ∈ 𝒯} := by
          rw [hcoset']
          exact ⟨w + (t₂.1 - t₁.1), (matrixLattice B).add_mem hw hvmem, by
            simp only [vadd_eq_add, add_assoc]⟩
        simpa [vadd_eq_add] using hmem
    · intro hcr
      rcases hlat r with hempty' | ⟨c₀', hcoset'⟩
      · exact (Set.notMem_empty c (hempty' ▸ hcr)).elim
      · rcases (hcoset' ▸ hcr : c ∈ c₀' +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with ⟨w, hw, rfl⟩
        refine ⟨(c₀' +ᵥ (w - (t₂.1 - t₁.1)), r), ?_, by
          simp only [vadd_eq_add, Prod.mk.injEq, and_true]; abel⟩
        have hmem : c₀' +ᵥ (w - (t₂.1 - t₁.1)) ∈ {c | (c, r) ∈ 𝒯} := by
          rw [hcoset']; exact ⟨w - (t₂.1 - t₁.1), (matrixLattice B).sub_mem hw hvmem, rfl⟩
        exact hmem

/-! ### Canonical Bölcskei conjecture -/

/-- **Bölcskei's conjecture in dimension `n`** (Bölcskei, 2001): for every `0 < q < p`, there
exists a unique equitransitive unilateral hypercube tiling of `Fin n → ℝ` by cubes of side
lengths `p` and `q`, up to signed-permutation affine symmetries `(S, v)`. -/
def BolcskeiConjectureAt (n : ℕ) : Prop :=
  ∀ p q : ℝ, 0 < q → q < p →
    ∃ 𝒯 : Set ((Fin n → ℝ) × ℝ),
      IsUnilateralHypercubeTiling 𝒯 ∧
      IsEquitransitiveHypercubeTiling 𝒯 ∧
      (∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) ∧
      (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) ∧
      ∀ 𝒯' : Set ((Fin n → ℝ) × ℝ),
        IsUnilateralHypercubeTiling 𝒯' →
        IsEquitransitiveHypercubeTiling 𝒯' →
        (∀ t ∈ 𝒯', t.2 = p ∨ t.2 = q) →
        (∃ c, (c, p) ∈ 𝒯') → (∃ c, (c, q) ∈ 𝒯') →
        ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
          IsSignedPermMatrix S ∧ hypercubeTilingSymmetry S v 𝒯 = 𝒯'

theorem bolcskeiConjectureAt_def (n : ℕ) :
    BolcskeiConjectureAt n =
      (∀ p q : ℝ, 0 < q → q < p →
        ∃ 𝒯 : Set ((Fin n → ℝ) × ℝ),
          IsUnilateralHypercubeTiling 𝒯 ∧
          IsEquitransitiveHypercubeTiling 𝒯 ∧
          (∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) ∧
          (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) ∧
          ∀ 𝒯' : Set ((Fin n → ℝ) × ℝ),
            IsUnilateralHypercubeTiling 𝒯' →
            IsEquitransitiveHypercubeTiling 𝒯' →
            (∀ t ∈ 𝒯', t.2 = p ∨ t.2 = q) →
            (∃ c, (c, p) ∈ 𝒯') → (∃ c, (c, q) ∈ 𝒯') →
            ∃ (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
              IsSignedPermMatrix S ∧ hypercubeTilingSymmetry S v 𝒯 = 𝒯') := rfl

/-- **Bölcskei's conjecture** (Bölcskei, 2001): `BolcskeiConjectureAt n` holds for all `n ≥ 2`. -/
def BolcskeiConjecture : Prop := ∀ n ≥ 2, BolcskeiConjectureAt n

theorem bolcskeiConjecture_def : BolcskeiConjecture = (∀ n ≥ 2, BolcskeiConjectureAt n) := rfl

/-! ### Concrete non-vacuity witnesses -/

/-- The standard `ℤⁿ` tiling of `Fin n → ℝ` by unit closed hypercubes centered at integer points. -/
def standardUnitCubeTiling (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.2 = 1 ∧ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) = p.1}

theorem standardUnitCubeTiling_def (n : ℕ) :
    standardUnitCubeTiling n =
      {p | p.2 = 1 ∧ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) = p.1} := rfl

@[simp, grind =]
theorem mem_standardUnitCubeTiling_iff {n : ℕ} {p : (Fin n → ℝ) × ℝ} :
    p ∈ standardUnitCubeTiling n ↔ p.2 = 1 ∧ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) = p.1 :=
  Iff.rfl

/-- The standard `ℤⁿ` unit-cube family is a hypercube tiling of `Fin n → ℝ`. -/
theorem isHypercubeTiling_standardUnitCubeTiling (n : ℕ) :
    IsHypercubeTiling (standardUnitCubeTiling n) := by
  refine ⟨fun t ht ↦ by rw [ht.1]; exact zero_lt_one, ?_, ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    let z : Fin n → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
    refine ⟨(fun i ↦ (z i : ℝ), 1), ⟨rfl, z, rfl⟩, mem_closedHypercube_iff.mpr fun i ↦ ?_⟩
    have h1 : (z i : ℝ) ≤ x i + 1 / 2 := Int.floor_le (x i + 1 / 2)
    have h2 : x i + 1 / 2 < (z i : ℝ) + 1 := Int.lt_floor_add_one (x i + 1 / 2)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨c₁, r₁⟩ ⟨rfl, z₁, rfl⟩ ⟨c₂, r₂⟩ ⟨rfl, z₂, rfl⟩ hne
    rw [volume_closedHypercube_inter_eq_zero_iff zero_lt_one zero_lt_one,
      disjoint_openHypercube_iff zero_lt_one zero_lt_one]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show z₁ ≠ z₂ from fun h ↦ hne (by rw [h]))
    refine ⟨i, ?_⟩
    have hsub : (z₁ i : ℝ) - (z₂ i : ℝ) = ((z₁ i - z₂ i : ℤ) : ℝ) := by push_cast; rfl
    have habs : (1 : ℤ) ≤ |z₁ i - z₂ i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    rw [hsub, ← Int.cast_abs]
    have : (1 : ℝ) ≤ ((|z₁ i - z₂ i| : ℤ) : ℝ) := by exact_mod_cast habs
    linarith

/-- The standard `ℤⁿ` unit-cube tiling is a lattice hypercube tiling (for `B = 1`). -/
theorem isLatticeHypercubeTiling_standardUnitCubeTiling (n : ℕ) :
    IsLatticeHypercubeTiling (standardUnitCubeTiling n) := by
  refine ⟨isHypercubeTiling_standardUnitCubeTiling n, 1, by simp, fun r ↦ ?_⟩
  by_cases hr : r = 1
  · subst hr; refine Or.inr ⟨0, ?_⟩; ext c
    simp only [Set.mem_ofPred_eq, mem_standardUnitCubeTiling_iff, true_and, Set.mem_vadd_set,
      SetLike.mem_coe, mem_matrixLattice_iff, Matrix.one_mulVec, vadd_eq_add, zero_add,
      exists_eq_right]
  · refine Or.inl ?_; ext c
    simp only [Set.mem_ofPred_eq, mem_standardUnitCubeTiling_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun h _ ↦ hr h

/-- In every positive dimension `n ≥ 1`, the standard `ℤⁿ` unit-cube tiling is not unilateral. -/
theorem not_isUnilateralHypercubeTiling_standardUnitCubeTiling {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsUnilateralHypercubeTiling (standardUnitCubeTiling n) := by
  intro hunil
  let i₀ : Fin n := ⟨0, hn⟩
  let t₁ : (Fin n → ℝ) × ℝ := (0, 1)
  let t₂ : (Fin n → ℝ) × ℝ := (Pi.single i₀ (1 : ℝ), 1)
  have ht₁ : t₁ ∈ standardUnitCubeTiling n := ⟨rfl, 0, by ext i; simp [t₁]⟩
  have ht₂ : t₂ ∈ standardUnitCubeTiling n :=
    ⟨rfl, Pi.single i₀ (1 : ℤ), by ext i; by_cases h : i = i₀ <;> simp [t₂, h]⟩
  have hne : t₁ ≠ t₂ := fun h ↦ by
    have h0 := congr_fun (congr_arg Prod.fst h) i₀; simp [t₁, t₂] at h0
  exact hunil.2 t₁ ht₁ t₂ ht₂ hne
    ⟨rfl, i₀, by simp [t₁, t₂], fun j hj ↦ by simp [t₁, t₂, Pi.single_eq_of_ne hj]⟩

/-- Concrete `2 × 2` signed-permutation witness: the `90°` rotation `[[0, -1], [1, 0]] ∈ B'_2`. -/
theorem isSignedPermMatrix_rot90_fin2 :
    IsSignedPermMatrix (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0) :=
  ⟨Equiv.swap 0 1, fun j ↦ decide (j = 1), fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- Concrete `2 × 2` non-signed-permutation witness: the all-ones matrix is not in `B'_2`. -/
theorem not_isSignedPermMatrix_allOnes_fin2 :
    ¬ IsSignedPermMatrix (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨_, hrow, _⟩ := (isSignedPermMatrix_iff_entries _).mp h
  obtain ⟨j, _, hj⟩ := hrow 0
  exact zero_ne_one ((hj 0 (by simp)).trans (hj 1 (by simp)).symm)

end Tilings

end EuclideanGeometry
