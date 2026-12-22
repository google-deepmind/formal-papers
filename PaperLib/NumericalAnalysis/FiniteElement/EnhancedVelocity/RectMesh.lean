module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

import PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePrism.Poincare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular Non-Matching Meshes, Fubini Splitting, and Box Poincaré Inequalities

Reusable rectangular-mesh, sub-face partition, Fubini coordinate-splitting, and box
Poincaré–Wirtinger / face-to-cell average infrastructure on `EuclideanSpace ℝ (Fin (n + 1))`
for enhanced-velocity and mortar mixed finite element methods on non-matching multiblock
hyperrectangular grids.

## Main declarations

- `PaperLib.FiniteElement.RectCell`, `PaperLib.FiniteElement.insertCoord`,
  `PaperLib.FiniteElement.dropCoord`
- `PaperLib.FiniteElement.OpenSubBox`, `PaperLib.FiniteElement.BoxPartition`,
  `PaperLib.FiniteElement.BoxPartition.trivial`, `PaperLib.FiniteElement.BoxPartition.uniform1D`
- `PaperLib.FiniteElement.EnhancedMesh`, `PaperLib.FiniteElement.EnhancedMesh.meshSize`,
  `PaperLib.FiniteElement.EnhancedMesh.HasBoundedAspectRatio`,
  `PaperLib.FiniteElement.EnhancedMesh.IsQuasiUniform`,
  `PaperLib.FiniteElement.EnhancedMesh.isInterfaceCell`,
  `PaperLib.FiniteElement.EnhancedMesh.interfaceStrip`,
  `PaperLib.FiniteElement.EnhancedMesh.interfaceStripMeasure`
- `PaperLib.FiniteElement.BoxPartition.setIntegral_eq_sum`,
  `PaperLib.FiniteElement.EnhancedMesh.setIntegral_eq_sum_cells`,
  `PaperLib.FiniteElement.prismSet`, `PaperLib.FiniteElement.setIntegral_prismSet_eq_iterated`,
  `PaperLib.FiniteElement.setIntegral_rectCell_eq_iterated`,
  `PaperLib.FiniteElement.setIntegral_rectCell_eq_sum_prismSet`
- `PaperLib.FiniteElement.intervalIntegral_sub_avg_sq_le`,
  `PaperLib.FiniteElement.intervalIntegral_endpoint_sub_avg_sq_le_left`,
  `PaperLib.FiniteElement.intervalIntegral_endpoint_sub_avg_sq_le_right`,
  `PaperLib.FiniteElement.prism_faceAvg_sub_cellAvg_sq_le_lo`,
  `PaperLib.FiniteElement.prism_faceAvg_sub_cellAvg_sq_le_hi`,
  `PaperLib.FiniteElement.openBox_integral_sub_avg_sq_le`,
  `PaperLib.FiniteElement.rectCell_integral_sub_avg_sq_le`,
  `PaperLib.FiniteElement.prism_integral_sub_avg_sq_le`
- `PaperLib.FiniteElement.twoBlockNonMatchingMesh`: concrete 2D non-matching witness
  on `(0, 1)^2`

## References

* Yerlan Amanbek, Mary F. Wheeler, *A priori error analysis for transient problems using
  Enhanced Velocity approach in the discrete-time setting*, arXiv:1812.04809 (2018) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators

namespace PaperLib.FiniteElement

open _root_.FiniteElement

/-! ### 1. Coordinate Insertion/Projection and Axis-Aligned Rectangular Cells -/

section Coordinates

variable {n : ℕ}

/-- Insert coordinate `t : ℝ` at index `i : Fin (n + 1)` into `y : EuclideanSpace ℝ (Fin n)`. -/
def insertCoord (i : Fin (n + 1)) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (i.insertNth t y.ofLp)

/-- Drop coordinate `i : Fin (n + 1)` from `x : EuclideanSpace ℝ (Fin (n + 1))`. -/
def dropCoord (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (x.ofLp ∘ i.succAbove)

theorem insertCoord_def (i : Fin (n + 1)) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i t y = WithLp.toLp 2 (i.insertNth t y.ofLp) := by rfl
theorem dropCoord_def (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord i x = WithLp.toLp 2 (x.ofLp ∘ i.succAbove) := by rfl
@[simp, grind =] theorem insertCoord_apply_self (i : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : insertCoord i t y i = t := by simp [insertCoord_def]
@[simp, grind =] theorem insertCoord_apply_succAbove (i : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    insertCoord i t y (i.succAbove j) = y j := by simp [insertCoord_def]
@[simp, grind =] theorem dropCoord_apply (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) : dropCoord i x j = x (i.succAbove j) := by simp [dropCoord_def]
@[simp, grind =] theorem dropCoord_insertCoord (i : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : dropCoord i (insertCoord i t y) = y := by ext j; simp
@[simp, grind =] theorem insertCoord_dropCoord (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : insertCoord i (x i) (dropCoord i x) = x := by
  ext k; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp

theorem insertCoord_add_single (i : Fin (n + 1)) (t h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i (t + h) y = insertCoord i t y + h • EuclideanSpace.single i 1 := by
  ext k; refine Fin.succAboveCases i (by simp) (fun j ↦ by simp [i.succAbove_ne j]) k

theorem hasDerivAt_insertCoord (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ insertCoord i s y) (EuclideanSpace.single i 1) t := by
  have hlin : (fun s : ℝ ↦ insertCoord i s y) =
      fun s ↦ insertCoord i 0 y + s • EuclideanSpace.single i 1 := by
    ext s k; have := insertCoord_add_single i 0 s y; rw [zero_add] at this
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v k) this
  rw [hlin]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
    (insertCoord i 0 y)
theorem continuous_insertCoord (i : Fin (n + 1)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ insertCoord i p.1 p.2) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ insertCoord i p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (i.insertNth p.1 p.2.ofLp) := by ext p k; rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  refine Fin.succAboveCases i (by simpa using continuous_fst) (fun j ↦ ?_) k
  have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 j) :=
    (EuclideanSpace.proj j).continuous.comp continuous_snd
  simpa [Fin.insertNth_apply_succAbove] using hc
theorem continuous_dropCoord (i : Fin (n + 1)) : Continuous (dropCoord i) := by
  have hfun : dropCoord i = fun x ↦ WithLp.toLp 2 (x.ofLp ∘ i.succAbove) := by ext x j; rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  simpa using (EuclideanSpace.proj (i.succAbove j)).continuous
end Coordinates
/-- Closed axis-aligned hyperrectangle `{x | ∀ i, a i ≤ x i ∧ x i ≤ b i}` in
  `EuclideanSpace ℝ (Fin m)`. -/
def closedBox {m : ℕ} (a b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}
theorem closedBox_def {m : ℕ} (a b : Fin m → ℝ) :
    closedBox a b = {x | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by rfl
@[grind =] theorem mem_closedBox_iff {m : ℕ} {a b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} : x ∈ closedBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by rfl
theorem openBox_subset_closedBox {m : ℕ} (a b : Fin m → ℝ) :
    (openBox a b : Set (EuclideanSpace ℝ (Fin m))) ⊆ closedBox a b :=
  fun _ hx ↦ mem_closedBox_iff.mpr fun i ↦
    ⟨((mem_openBox_iff.mp hx) i).1.le, ((mem_openBox_iff.mp hx) i).2.le⟩
theorem isCompact_closedBox {m : ℕ} (a b : Fin m → ℝ) : IsCompact (closedBox a b) := by
  have hEq : closedBox a b =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ''
        Set.univ.pi fun i ↦ Icc (a i) (b i) := by
    ext x; rw [mem_closedBox_iff]
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨_, hy, hx⟩ i ↦ hx ▸ hy i (mem_univ i)⟩
  rw [hEq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ))

/-- Nonempty axis-aligned open hyperrectangular cell in `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[ext]
structure RectCell (n : ℕ) where
  /-- Lower coordinate bounds of the cell. -/
  lo : Fin (n + 1) → ℝ
  /-- Upper coordinate bounds of the cell. -/
  hi : Fin (n + 1) → ℝ
  /-- Strict positivity of every coordinate side length. -/
  lt : ∀ i, lo i < hi i

namespace RectCell

variable {n : ℕ} (T : RectCell n)

/-- Open hyperrectangle `openBox T.lo T.hi` associated with `T`. -/
def openSet : Opens (EuclideanSpace ℝ (Fin (n + 1))) := openBox T.lo T.hi
/-- Closed hyperrectangle `{x | ∀ i, T.lo i ≤ x i ∧ x i ≤ T.hi i}` associated with `T`. -/
def closedSet : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBox T.lo T.hi
/-- Length `T.hi i - T.lo i` of cell `T` along coordinate axis `i`. -/
def side (i : Fin (n + 1)) : ℝ := T.hi i - T.lo i
/-- Maximum coordinate side length of `T`. -/
def meshSize : ℝ := boxMeshSize T.lo T.hi
/-- Lebesgue measure `∏ i, (T.hi i - T.lo i)` of `T`. -/
def measure : ℝ := ∏ i : Fin (n + 1), T.side i
/-- Lower coordinate bounds of the codimension-1 face of `T` orthogonal to axis `i`. -/
def faceLo (i : Fin (n + 1)) : Fin n → ℝ := T.lo ∘ i.succAbove
/-- Upper coordinate bounds of the codimension-1 face of `T` orthogonal to axis `i`. -/
def faceHi (i : Fin (n + 1)) : Fin n → ℝ := T.hi ∘ i.succAbove
/-- Open codimension-1 face hyperrectangle of `T` orthogonal to axis `i`. -/
def faceSet (i : Fin (n + 1)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (openBox (T.faceLo i) (T.faceHi i) : Set (EuclideanSpace ℝ (Fin n)))
/-- `n`-dimensional Lebesgue measure `∏ j, T.side (i.succAbove j)` of face `i`. -/
def faceMeasure (i : Fin (n + 1)) : ℝ := ∏ j : Fin n, T.side (i.succAbove j)

theorem openSet_def : T.openSet = openBox T.lo T.hi := by rfl
theorem closedSet_def : T.closedSet = closedBox T.lo T.hi := by rfl
theorem side_def (i : Fin (n + 1)) : T.side i = T.hi i - T.lo i := by rfl
theorem meshSize_def : T.meshSize = boxMeshSize T.lo T.hi := by rfl
theorem measure_def : T.measure = ∏ i : Fin (n + 1), T.side i := by rfl
theorem faceLo_def (i : Fin (n + 1)) : T.faceLo i = T.lo ∘ i.succAbove := by rfl
theorem faceHi_def (i : Fin (n + 1)) : T.faceHi i = T.hi ∘ i.succAbove := by rfl
theorem faceSet_def (i : Fin (n + 1)) :
    T.faceSet i = (openBox (T.faceLo i) (T.faceHi i) : Set (EuclideanSpace ℝ (Fin n))) := by rfl
theorem faceMeasure_def (i : Fin (n + 1)) :
    T.faceMeasure i = ∏ j : Fin n, T.side (i.succAbove j) := by rfl
@[grind =] theorem mem_openSet_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ T.openSet ↔ ∀ i, T.lo i < x i ∧ x i < T.hi i := by rw [openSet_def]; exact mem_openBox_iff
@[grind =] theorem mem_closedSet_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ T.closedSet ↔ ∀ i, T.lo i ≤ x i ∧ x i ≤ T.hi i := by
  rw [closedSet_def]; exact mem_closedBox_iff
@[simp, grind =] theorem faceLo_apply (i : Fin (n + 1)) (j : Fin n) :
    T.faceLo i j = T.lo (i.succAbove j) := by rfl
@[simp, grind =] theorem faceHi_apply (i : Fin (n + 1)) (j : Fin n) :
    T.faceHi i j = T.hi (i.succAbove j) := by rfl
@[grind =] theorem mem_faceSet_iff (i : Fin (n + 1)) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ T.faceSet i ↔ ∀ j, T.lo (i.succAbove j) < y j ∧ y j < T.hi (i.succAbove j) := by
  rw [faceSet_def]; exact mem_openBox_iff
theorem side_pos (i : Fin (n + 1)) : 0 < T.side i := by rw [side_def]; exact sub_pos.mpr (T.lt i)
theorem meshSize_pos : 0 < T.meshSize := by
  rw [meshSize_def]; exact boxMeshSize_pos (Nat.succ_pos n) T.lt
theorem side_le_meshSize (i : Fin (n + 1)) : T.side i ≤ T.meshSize := by
  rw [side_def, meshSize_def]; exact le_boxMeshSize T.lo T.hi i
theorem measure_pos : 0 < T.measure := by
  rw [measure_def]; exact Finset.prod_pos fun i _ ↦ T.side_pos i
theorem openSet_subset_closedSet :
    (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ T.closedSet := by
  rw [openSet_def, closedSet_def]; exact openBox_subset_closedBox T.lo T.hi
theorem isCompact_closedSet : IsCompact T.closedSet := by
  rw [closedSet_def]; exact isCompact_closedBox T.lo T.hi

theorem volume_openSet :
    volume (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ENNReal.ofReal T.measure := by
  rw [openSet_def, volume_openBox_of_le fun i ↦ (T.lt i).le, measure_def]; rfl
theorem volume_openSet_ne_top :
    volume (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ∞ := by
  rw [T.volume_openSet]; exact ENNReal.ofReal_ne_top
theorem measureReal_openSet :
    volume.real (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) = T.measure := by
  rw [measureReal_def, T.volume_openSet, ENNReal.toReal_ofReal T.measure_pos.le]
theorem face_lt (i : Fin (n + 1)) (j : Fin n) : T.faceLo i j < T.faceHi i j := T.lt (i.succAbove j)
theorem faceMeasure_pos (i : Fin (n + 1)) : 0 < T.faceMeasure i := by
  rw [faceMeasure_def]; exact Finset.prod_pos fun j _ ↦ T.side_pos (i.succAbove j)
theorem faceMeasure_mul_side (i : Fin (n + 1)) : T.faceMeasure i * T.side i = T.measure := by
  rw [faceMeasure_def, measure_def, mul_comm]
  exact (Fin.prod_univ_succAbove (fun k ↦ T.side k) i).symm
theorem volume_faceSet (i : Fin (n + 1)) :
    volume (T.faceSet i) = ENNReal.ofReal (T.faceMeasure i) := by
  rw [faceSet_def, volume_openBox_of_le fun j ↦ (T.face_lt i j).le, faceMeasure_def]; rfl
theorem volume_faceSet_ne_top (i : Fin (n + 1)) : volume (T.faceSet i) ≠ ∞ := by
  rw [T.volume_faceSet]; exact ENNReal.ofReal_ne_top
theorem measureReal_faceSet (i : Fin (n + 1)) : volume.real (T.faceSet i) = T.faceMeasure i := by
  rw [measureReal_def, T.volume_faceSet, ENNReal.toReal_ofReal (T.faceMeasure_pos i).le]
@[grind =] theorem insertCoord_mem_openSet_iff (i : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i t y ∈ T.openSet ↔
      (T.lo i < t ∧ t < T.hi i) ∧ y ∈ T.faceSet i := by
  simp only [mem_openSet_iff, mem_faceSet_iff]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j ↦ by simpa using h (i.succAbove j)⟩,
    fun ⟨ht, hy⟩ k ↦ Fin.succAboveCases i (by simpa using ht) (fun j ↦ by simpa using hy j) k⟩
@[grind =] theorem insertCoord_mem_closedSet_iff (i : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    insertCoord i t y ∈ T.closedSet ↔
      (T.lo i ≤ t ∧ t ≤ T.hi i) ∧ y ∈ closedBox (T.faceLo i) (T.faceHi i) := by
  simp only [mem_closedSet_iff, mem_closedBox_iff, faceLo_apply, faceHi_apply]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j ↦ by simpa using h (i.succAbove j)⟩,
    fun ⟨ht, hy⟩ k ↦ Fin.succAboveCases i (by simpa using ht) (fun j ↦ by simpa using hy j) k⟩
end RectCell

/-! ### 2. Open Sub-Boxes and Finite Box Partitions -/
/-- Nonempty axis-aligned open sub-box in `EuclideanSpace ℝ (Fin n)` (including `n = 0`). -/
@[ext] structure OpenSubBox (n : ℕ) where
  /-- Lower coordinate bounds. -/
  lo : Fin n → ℝ
  /-- Upper coordinate bounds. -/
  hi : Fin n → ℝ
  /-- Strict positivity of every side length. -/
  lt : ∀ j, lo j < hi j
namespace OpenSubBox
variable {n : ℕ} (B : OpenSubBox n)
/-- Underlying open set `openBox B.lo B.hi` in `EuclideanSpace ℝ (Fin n)`. -/
def set : Set (EuclideanSpace ℝ (Fin n)) := (openBox B.lo B.hi : Set (EuclideanSpace ℝ (Fin n)))
/-- Lebesgue measure `∏ j, (B.hi j - B.lo j)` (equals `1` when `n = 0`). -/
def measure : ℝ := ∏ j : Fin n, (B.hi j - B.lo j)
theorem set_def : B.set = (openBox B.lo B.hi : Set (EuclideanSpace ℝ (Fin n))) := by rfl
theorem measure_def : B.measure = ∏ j : Fin n, (B.hi j - B.lo j) := by rfl
@[grind =] theorem mem_set_iff {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ B.set ↔ ∀ j, B.lo j < y j ∧ y j < B.hi j := by rw [set_def]; exact mem_openBox_iff
theorem isOpen_set : IsOpen B.set := by rw [set_def]; exact (openBox B.lo B.hi).isOpen
theorem measurableSet_set : MeasurableSet B.set := B.isOpen_set.measurableSet
theorem measure_pos : 0 < B.measure := by
  rw [measure_def]; exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (B.lt j)
theorem volume_set : volume B.set = ENNReal.ofReal B.measure := by
  rw [set_def, measure_def]; exact volume_openBox_of_le fun j ↦ (B.lt j).le
theorem volume_set_ne_top : volume B.set ≠ ∞ := by rw [B.volume_set]; exact ENNReal.ofReal_ne_top
theorem measureReal_set : volume.real B.set = B.measure := by
  rw [measureReal_def, B.volume_set, ENNReal.toReal_ofReal B.measure_pos.le]
end OpenSubBox

/-- Finite almost-everywhere partition of an open box `openBox a b` in `EuclideanSpace ℝ (Fin n)`
  into pairwise disjoint open sub-boxes indexed by `ι`. -/
structure BoxPartition (n : ℕ) (a b : Fin n → ℝ) (ι : Type) [Fintype ι] where
  /-- Sub-box assigned to each index `k : ι`. -/
  sub : ι → OpenSubBox n
  /-- Every sub-box lower bound is at least `a`. -/
  lo_ge : ∀ k j, a j ≤ (sub k).lo j
  /-- Every sub-box upper bound is at most `b`. -/
  hi_le : ∀ k j, (sub k).hi j ≤ b j
  /-- Distinct sub-boxes are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun k₁ k₂ ↦ Disjoint (sub k₁).set (sub k₂).set
  /-- Sub-box measures sum to the full box measure. -/
  sum_measure : ∑ k : ι, (sub k).measure = ∏ j : Fin n, (b j - a j)

namespace BoxPartition

variable {n : ℕ} {a b : Fin n → ℝ} {ι : Type} [Fintype ι]

theorem sub_subset (P : BoxPartition n a b ι) (k : ι) :
    (P.sub k).set ⊆ (openBox a b : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hy ↦ mem_openBox_iff.mpr fun j ↦
    ⟨lt_of_le_of_lt (P.lo_ge k j) ((OpenSubBox.mem_set_iff _).mp hy j).1,
     lt_of_lt_of_le ((OpenSubBox.mem_set_iff _).mp hy j).2 (P.hi_le k j)⟩
theorem iUnion_subset (P : BoxPartition n a b ι) :
    (⋃ k : ι, (P.sub k).set) ⊆ (openBox a b : Set (EuclideanSpace ℝ (Fin n))) :=
  Set.iUnion_subset P.sub_subset
theorem volume_iUnion (P : BoxPartition n a b ι) :
    volume (⋃ k : ι, (P.sub k).set) = ENNReal.ofReal (∏ j : Fin n, (b j - a j)) := by
  rw [measure_iUnion P.pairwise_disjoint fun k ↦ (P.sub k).measurableSet_set, tsum_fintype]
  simp_rw [OpenSubBox.volume_set]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (P.sub k).measure_pos.le, P.sum_measure]
/-- The complement of the union of sub-boxes inside `openBox a b` has Lebesgue measure zero. -/
theorem cover_ae (P : BoxPartition n a b ι) (hab : ∀ j, a j < b j) :
    volume ((openBox a b : Set (EuclideanSpace ℝ (Fin n))) \ ⋃ k : ι, (P.sub k).set) = 0 := by
  have hmeas : MeasurableSet (⋃ k : ι, (P.sub k).set) :=
    MeasurableSet.iUnion fun k ↦ (P.sub k).measurableSet_set
  have hfin : volume (⋃ k : ι, (P.sub k).set) ≠ ∞ := by
    rw [P.volume_iUnion]; exact ENNReal.ofReal_ne_top
  rw [measure_sdiff P.iUnion_subset hmeas.nullMeasurableSet hfin,
    volume_openBox_of_le fun j ↦ (hab j).le, P.volume_iUnion, tsub_self]
/-- Splitting a set integral over `openBox a b` across a `BoxPartition`. -/
theorem setIntegral_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : BoxPartition n a b ι) (hab : ∀ j, a j < b j) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : IntegrableOn f (openBox a b : Set (EuclideanSpace ℝ (Fin n))) volume) :
    ∫ y in (openBox a b : Set (EuclideanSpace ℝ (Fin n))), f y =
      ∑ k : ι, ∫ y in (P.sub k).set, f y := by
  have hae : (openBox a b : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      ⋃ k : ι, (P.sub k).set := by
    rw [ae_eq_set]
    exact ⟨P.cover_ae hab, by rw [sdiff_eq_empty.mpr P.iUnion_subset, measure_empty]⟩
  rw [setIntegral_congr_set hae]
  exact integral_iUnion_fintype (fun k ↦ (P.sub k).measurableSet_set) P.pairwise_disjoint
    fun k ↦ hf.mono_set (P.sub_subset k)
/-- Trivial one-piece partition of a nonempty box `openBox a b`. -/
def trivial (hab : ∀ j, a j < b j) : BoxPartition n a b Unit where
  sub := fun _ ↦ ⟨a, b, hab⟩
  lo_ge := fun _ _ ↦ le_rfl
  hi_le := fun _ _ ↦ le_rfl
  pairwise_disjoint := fun k₁ k₂ hne ↦ absurd (Subsingleton.elim k₁ k₂) hne
  sum_measure := by simp [OpenSubBox.measure_def]
@[simp, grind =] theorem trivial_sub (hab : ∀ j, a j < b j) (u : Unit) :
    (BoxPartition.trivial hab).sub u = ⟨a, b, hab⟩ := by rfl

/-- Uniform `m`-piece partition of a 1D open interval `(a, b)`. -/
def uniform1D {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m) :
    BoxPartition 1 (fun _ ↦ a) (fun _ ↦ b) (Fin m) where
  sub := fun k ↦
    { lo := fun _ ↦ a + (k.val : ℝ) * (b - a) / m
      hi := fun _ ↦ a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / m
      lt := fun _ ↦ by
        have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hstep : 0 < (b - a) / m := div_pos (sub_pos.mpr hab) hm'
        have hEq : a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / m =
            a + (k.val : ℝ) * (b - a) / m + (b - a) / m := by push_cast; ring
        linarith }
  lo_ge := fun k _ ↦ by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have : 0 ≤ (k.val : ℝ) * (b - a) / m :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hab).le) hm'.le
    linarith
  hi_le := fun k _ ↦ by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hk : ((k.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast k.isLt
    have : ((k.val + 1 : ℕ) : ℝ) * (b - a) / m ≤ b - a := by
      rw [div_le_iff₀ hm']; nlinarith [sub_pos.mpr hab]
    linarith
  pairwise_disjoint := fun k₁ k₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro y hy₁ hy₂
    have _hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have _hba : 0 < b - a := sub_pos.mpr hab
    wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
    · exact this k₂ k₁ hne.symm hy₂ hy₁
        (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (Fin.ext h.symm))
    have h1 := (OpenSubBox.mem_set_iff _).mp hy₁ 0
    have h2 := (OpenSubBox.mem_set_iff _).mp hy₂ 0
    have hk : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
    have : a + ((k₁.val + 1 : ℕ) : ℝ) * (b - a) / m ≤ a + (k₂.val : ℝ) * (b - a) / m := by gcongr
    linarith [h1.2, h2.1]
  sum_measure := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [OpenSubBox.measure_def, Fin.prod_univ_one]
    have hterm : ∀ k : Fin m,
        (a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / m) - (a + (k.val : ℝ) * (b - a) / m) =
          (b - a) / m := fun k ↦ by push_cast; field_simp [hm']; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm']

@[simp, grind =] theorem uniform1D_sub_lo {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m)
    (k : Fin m) (j : Fin 1) :
    ((BoxPartition.uniform1D hab m hm).sub k).lo j = a + (k.val : ℝ) * (b - a) / m := by rfl
@[simp, grind =] theorem uniform1D_sub_hi {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m)
    (k : Fin m) (j : Fin 1) :
    ((BoxPartition.uniform1D hab m hm).sub k).hi j =
      a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / m := by rfl

end BoxPartition

/-! ### 3. Non-Matching Enhanced-Velocity Rectangular Meshes -/

/-- Non-matching rectangular finite element mesh on an open domain `Ω` in
  `EuclideanSpace ℝ (Fin (n + 1))`, equipped with finite sub-face partitions on every cell face
  and matching sub-faces across shared cell interfaces. -/
structure EnhancedMesh (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) where
  /-- Index type of rectangular mesh cells. -/
  Elem : Type
  /-- Fintype of the cell index type. -/
  fintypeElem : Fintype Elem
  /-- Decidable equality on the cell index type. -/
  decEqElem : DecidableEq Elem
  /-- Nonemptiness of the cell index type. -/
  nonemptyElem : Nonempty Elem
  /-- Rectangular cell assigned to each element index. -/
  cell : Elem → RectCell n
  /-- Every open cell lies inside `Ω`. -/
  cell_subset : ∀ T : Elem, (cell T).openSet ≤ Ω
  /-- Distinct open cells are pairwise disjoint. -/
  pairwise_disjoint :
    Pairwise fun T₁ T₂ ↦
      Disjoint ((cell T₁).openSet : Set (EuclideanSpace ℝ (Fin (n + 1))))
        ((cell T₂).openSet : Set (EuclideanSpace ℝ (Fin (n + 1))))
  /-- The open cells cover `Ω` up to a set of Lebesgue measure zero. -/
  cover_ae :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
      ⋃ T : Elem, ((cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1))))) = 0
  /-- Index type of sub-faces on face `(i, s)` (`false` = lower, `true` = upper) of cell `T`. -/
  FaceIdx : Elem → Fin (n + 1) → Bool → Type
  /-- Fintype of each face partition index type. -/
  fintypeFaceIdx : ∀ T i s, Fintype (FaceIdx T i s)
  /-- Decidable equality on each face partition index type. -/
  decEqFaceIdx : ∀ T i s, DecidableEq (FaceIdx T i s)
  /-- Sub-face partition of face `(i, s)` of cell `T`. -/
  facePart : ∀ T i s, BoxPartition n ((cell T).faceLo i) ((cell T).faceHi i) (FaceIdx T i s)
  /-- Forward interface compatibility across shared faces. -/
  interface_compat :
    ∀ (T₁ T₂ : Elem) (i : Fin (n + 1)), (cell T₁).hi i = (cell T₂).lo i →
      ∀ k₁ : FaceIdx T₁ i true,
        (((facePart T₁ i true).sub k₁).set ∩ (cell T₂).faceSet i).Nonempty →
        ∃ k₂ : FaceIdx T₂ i false,
          (facePart T₁ i true).sub k₁ = (facePart T₂ i false).sub k₂
  /-- Symmetric interface compatibility across shared faces. -/
  interface_compat_symm :
    ∀ (T₁ T₂ : Elem) (i : Fin (n + 1)), (cell T₁).hi i = (cell T₂).lo i →
      ∀ k₂ : FaceIdx T₂ i false,
        (((facePart T₂ i false).sub k₂).set ∩ (cell T₁).faceSet i).Nonempty →
        ∃ k₁ : FaceIdx T₁ i true,
          (facePart T₁ i true).sub k₁ = (facePart T₂ i false).sub k₂

attribute [instance] EnhancedMesh.fintypeElem EnhancedMesh.decEqElem EnhancedMesh.nonemptyElem
  EnhancedMesh.fintypeFaceIdx EnhancedMesh.decEqFaceIdx

namespace EnhancedMesh

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (mesh : EnhancedMesh n Ω)

/-- Global mesh size `h = max_T h_T`. -/
def meshSize : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun T : mesh.Elem ↦ (mesh.cell T).meshSize
theorem meshSize_def :
    mesh.meshSize =
      Finset.univ.sup' Finset.univ_nonempty fun T : mesh.Elem ↦ (mesh.cell T).meshSize := by rfl
theorem cell_meshSize_le (T : mesh.Elem) : (mesh.cell T).meshSize ≤ mesh.meshSize := by
  rw [meshSize_def]
  exact Finset.le_sup' (fun K : mesh.Elem ↦ (mesh.cell K).meshSize) (Finset.mem_univ T)
theorem meshSize_pos : 0 < mesh.meshSize := by
  obtain ⟨T⟩ := mesh.nonemptyElem
  exact ((mesh.cell T).meshSize_pos).trans_le (mesh.cell_meshSize_le T)
/-- Uniform cell aspect-ratio bound `γ` across every cell of `mesh`. -/
def HasBoundedAspectRatio (γ : ℝ) : Prop :=
  ∀ T : mesh.Elem,
    _root_.FiniteElement.HasBoundedAspectRatio (mesh.cell T).lo (mesh.cell T).hi γ
@[grind =] theorem hasBoundedAspectRatio_iff {γ : ℝ} :
    mesh.HasBoundedAspectRatio γ ↔
      ∀ T : mesh.Elem,
        _root_.FiniteElement.HasBoundedAspectRatio (mesh.cell T).lo (mesh.cell T).hi γ := by
  rfl
/-- Quasi-uniformity of `mesh` with shape-regularity constant `γ ≥ 1` and global size ratio
  `σ ≥ 1`. -/
def IsQuasiUniform (γ σ : ℝ) : Prop :=
  1 ≤ γ ∧ 1 ≤ σ ∧ mesh.HasBoundedAspectRatio γ ∧
    ∀ T : mesh.Elem, mesh.meshSize ≤ σ * (mesh.cell T).meshSize
@[grind =] theorem isQuasiUniform_iff {γ σ : ℝ} :
    mesh.IsQuasiUniform γ σ ↔
      1 ≤ γ ∧ 1 ≤ σ ∧ mesh.HasBoundedAspectRatio γ ∧
        ∀ T : mesh.Elem, mesh.meshSize ≤ σ * (mesh.cell T).meshSize := by rfl
/-- Predicate selecting interface cells that carry a strictly refined sub-face partition
  (`card (FaceIdx T i s) > 1`) on at least one face. -/
def isInterfaceCell (T : mesh.Elem) : Prop :=
  ∃ (i : Fin (n + 1)) (s : Bool), 1 < Fintype.card (mesh.FaceIdx T i s)
@[grind =] theorem isInterfaceCell_iff (T : mesh.Elem) :
    mesh.isInterfaceCell T ↔
      ∃ (i : Fin (n + 1)) (s : Bool), 1 < Fintype.card (mesh.FaceIdx T i s) := by rfl
/-- Open union of all interface cells of `mesh`. -/
def interfaceStrip : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⋃ (T : mesh.Elem) (_ : mesh.isInterfaceCell T),
    ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1))))
theorem interfaceStrip_def :
    mesh.interfaceStrip =
      ⋃ (T : mesh.Elem) (_ : mesh.isInterfaceCell T),
        ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by rfl
/-- Total Lebesgue measure of all interface cells of `mesh`. -/
def interfaceStripMeasure : ℝ := by
  classical exact ∑ T ∈ Finset.univ.filter mesh.isInterfaceCell, (mesh.cell T).measure
theorem interfaceStripMeasure_def :
    mesh.interfaceStripMeasure =
      by classical
        exact ∑ T ∈ Finset.univ.filter mesh.isInterfaceCell, (mesh.cell T).measure := by rfl
theorem interfaceStripMeasure_nonneg : 0 ≤ mesh.interfaceStripMeasure := by
  classical rw [interfaceStripMeasure_def]
  exact Finset.sum_nonneg fun T _ ↦ (mesh.cell T).measure_pos.le
theorem volume_interfaceStrip :
    volume mesh.interfaceStrip = ENNReal.ofReal mesh.interfaceStripMeasure := by
  classical
  have hEq : mesh.interfaceStrip =
      ⋃ T ∈ Finset.univ.filter mesh.isInterfaceCell,
        ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x; simp [interfaceStrip_def]
  rw [hEq, measure_biUnion_finset (fun T₁ _ T₂ _ hne ↦ mesh.pairwise_disjoint hne)
    (fun T _ ↦ (mesh.cell T).openSet.isOpen.measurableSet)]
  simp_rw [RectCell.volume_openSet]
  rw [← ENNReal.ofReal_sum_of_nonneg fun T _ ↦ (mesh.cell T).measure_pos.le]; rfl
private theorem ae_eq_iUnion_cells :
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume]
      ⋃ T : mesh.Elem, ((mesh.cell T).openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hsub := Set.iUnion_subset fun T : mesh.Elem ↦ SetLike.coe_subset_coe.mpr (mesh.cell_subset T)
  rw [ae_eq_set]
  exact ⟨mesh.cover_ae, by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
theorem volume_eq_sum :
    volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ∑ T : mesh.Elem, ENNReal.ofReal (mesh.cell T).measure := by
  rw [measure_congr mesh.ae_eq_iUnion_cells, measure_iUnion mesh.pairwise_disjoint
    fun T ↦ (mesh.cell T).openSet.isOpen.measurableSet, tsum_fintype]
  simp_rw [RectCell.volume_openSet]
theorem volume_ne_top (mesh : EnhancedMesh n Ω) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ∞ := by
  rw [mesh.volume_eq_sum]; exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Splitting a set integral over `Ω` into the sum of cell integrals across `mesh`. -/
theorem setIntegral_eq_sum_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hf : IntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x =
      ∑ T : mesh.Elem, ∫ x in ((mesh.cell T).openSet : Set _), f x := by
  rw [setIntegral_congr_set mesh.ae_eq_iUnion_cells]
  exact integral_iUnion_fintype
    (fun T ↦ (mesh.cell T).openSet.isOpen.measurableSet) mesh.pairwise_disjoint
    fun T ↦ hf.mono_set (SetLike.coe_subset_coe.mpr (mesh.cell_subset T))

end EnhancedMesh

/-! ### 4. Fubini Coordinate Splitting on Rectangular Cells and Sub-Face Prisms -/

section FubiniSplitting

variable {n : ℕ}

private def coordSplitMeasEquiv (i : Fin (n + 1)) :
    ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans <|
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm).trans <|
      MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)

private theorem coordSplitMeasEquiv_apply (i : Fin (n + 1)) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    coordSplitMeasEquiv i p = insertCoord i p.1 p.2 := by
  ext k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · exact (Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i p.1 p.2.ofLp).trans
      (insertCoord_apply_self i p.1 p.2).symm
  · exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i p.1 p.2.ofLp j).trans
      (insertCoord_apply_succAbove i p.1 p.2 j).symm

private theorem measurePreserving_coordSplitMeasEquiv (i : Fin (n + 1)) :
    MeasurePreserving (coordSplitMeasEquiv i) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  exact ((PiLp.volume_preserving_toLp (Fin (n + 1))).comp h2).comp h1

/-- Open prism `(T.lo i, T.hi i) × S` aligned with axis `i` inside cell `T`. -/
def prismSet (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | T.lo i < x i ∧ x i < T.hi i ∧ dropCoord i x ∈ S.set}
/-- Lebesgue measure `T.side i * S.measure` of the prism `prismSet T i S`. -/
def prismMeasure (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) : ℝ :=
  T.side i * S.measure
theorem prismSet_def (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    prismSet T i S = {x | T.lo i < x i ∧ x i < T.hi i ∧ dropCoord i x ∈ S.set} := by rfl
theorem prismMeasure_def (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    prismMeasure T i S = T.side i * S.measure := by rfl
@[grind =] theorem mem_prismSet_iff (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ prismSet T i S ↔ T.lo i < x i ∧ x i < T.hi i ∧ dropCoord i x ∈ S.set := by rfl
theorem prismMeasure_pos (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    0 < prismMeasure T i S := by rw [prismMeasure_def]; exact mul_pos (T.side_pos i) S.measure_pos
theorem isOpen_prismSet (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    IsOpen (prismSet T i S) := by
  have hEq : prismSet T i S =
      ((EuclideanSpace.proj i) ⁻¹' Ioo (T.lo i) (T.hi i)) ∩ ((dropCoord i) ⁻¹' S.set) := by
    ext x; simp [prismSet_def, mem_Ioo, and_assoc]
  rw [hEq]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous).inter
    (S.isOpen_set.preimage (continuous_dropCoord i))
theorem prismSet_measurableSet (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    MeasurableSet (prismSet T i S) := (isOpen_prismSet T i S).measurableSet
theorem prismSet_subset_openSet (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n)
    (hS : S.set ⊆ T.faceSet i) :
    prismSet T i S ⊆ (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro x hx
  have hx' := (T.insertCoord_mem_openSet_iff i (x i) (dropCoord i x)).mpr
    ⟨⟨(mem_prismSet_iff T i S).mp hx |>.1, ((mem_prismSet_iff T i S).mp hx).2.1⟩,
     hS ((mem_prismSet_iff T i S).mp hx).2.2⟩
  simpa only [insertCoord_dropCoord, SetLike.mem_coe] using hx'
private theorem prismSet_preimage_coordSplit (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    (coordSplitMeasEquiv i) ⁻¹' prismSet T i S = Ioo (T.lo i) (T.hi i) ×ˢ S.set := by
  ext ⟨t, y⟩; simp [coordSplitMeasEquiv_apply, prismSet_def, mem_Ioo, and_assoc]
theorem volume_prismSet (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    volume (prismSet T i S) = ENNReal.ofReal (prismMeasure T i S) := by
  have hmp := measurePreserving_coordSplitMeasEquiv i
  rw [← hmp.measure_preimage (prismSet_measurableSet T i S).nullMeasurableSet,
    prismSet_preimage_coordSplit, Measure.prod_prod, Real.volume_Ioo, S.volume_set,
    ← RectCell.side_def, ← ENNReal.ofReal_mul (T.side_pos i).le, prismMeasure_def]
theorem volume_prismSet_ne_top (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    volume (prismSet T i S) ≠ ∞ := by rw [volume_prismSet]; exact ENNReal.ofReal_ne_top
theorem measureReal_prismSet (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n) :
    volume.real (prismSet T i S) = prismMeasure T i S := by
  rw [measureReal_def, volume_prismSet, ENNReal.toReal_ofReal (prismMeasure_pos T i S).le]
private theorem integrable_coordSplit_prod {E : Type*} [NormedAddCommGroup E]
    (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → E} (hf : IntegrableOn f (prismSet T i S) volume) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f (insertCoord i p.1 p.2))
      ((volume.restrict (Ioo (T.lo i) (T.hi i))).prod (volume.restrict S.set)) := by
  have h1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f (coordSplitMeasEquiv i p))
      ((volume.restrict (Ioo (T.lo i) (T.hi i))).prod (volume.restrict S.set)) := by
    rw [Measure.prod_restrict, ← prismSet_preimage_coordSplit T i S]
    exact ((measurePreserving_coordSplitMeasEquiv i).integrableOn_comp_preimage
      (coordSplitMeasEquiv i).measurableEmbedding).mpr hf
  exact h1.congr (ae_of_all _ fun p ↦ by simp [coordSplitMeasEquiv_apply])
private theorem setIntegral_prismSet_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → E) :
    ∫ x in prismSet T i S, f x =
      ∫ p in Ioo (T.lo i) (T.hi i) ×ˢ S.set,
        f (insertCoord i p.1 p.2) ∂(volume.prod volume) := by
  have hmp := measurePreserving_coordSplitMeasEquiv i
  rw [← hmp.setIntegral_preimage_emb (coordSplitMeasEquiv i).measurableEmbedding f (prismSet T i S),
    prismSet_preimage_coordSplit]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [coordSplitMeasEquiv_apply])
/-- Fubini coordinate splitting of a set integral on the prism `prismSet T i S`. -/
theorem setIntegral_prismSet_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : RectCell n) (i : Fin (n + 1)) (S : OpenSubBox n)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → E} (hf : IntegrableOn f (prismSet T i S) volume) :
    ∫ x in prismSet T i S, f x =
      ∫ y in S.set, ∫ t in (T.lo i)..(T.hi i), f (insertCoord i t y) := by
  rw [setIntegral_prismSet_eq_prod T i S f, ← Measure.prod_restrict,
    integral_prod_symm _ (integrable_coordSplit_prod T i S hf)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [intervalIntegral.integral_of_le (T.lt i).le, integral_Ioc_eq_integral_Ioo])
/-- Full-face open sub-box of cell `T` orthogonal to coordinate `i`. -/
def RectCell.faceSubBox (T : RectCell n) (i : Fin (n + 1)) : OpenSubBox n :=
  ⟨T.faceLo i, T.faceHi i, T.face_lt i⟩
@[simp, grind =] theorem RectCell.faceSubBox_set (T : RectCell n) (i : Fin (n + 1)) :
    (T.faceSubBox i).set = T.faceSet i := by rfl
@[simp, grind =] theorem RectCell.faceSubBox_measure (T : RectCell n) (i : Fin (n + 1)) :
    (T.faceSubBox i).measure = T.faceMeasure i := by rfl

theorem prismSet_faceSubBox (T : RectCell n) (i : Fin (n + 1)) :
    prismSet T i (T.faceSubBox i) = (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  ext x; simp only [mem_prismSet_iff, RectCell.faceSubBox_set, SetLike.mem_coe]
  have h := T.insertCoord_mem_openSet_iff i (x i) (dropCoord i x)
  rw [insertCoord_dropCoord] at h; rw [h, and_assoc]

/-- Fubini coordinate splitting of a set integral over a rectangular cell `T.openSet`. -/
theorem setIntegral_rectCell_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : RectCell n) (i : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hf : IntegrableOn f (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume) :
    ∫ x in (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x =
      ∫ y in T.faceSet i, ∫ t in (T.lo i)..(T.hi i), f (insertCoord i t y) := by
  have hEq := prismSet_faceSubBox T i; rw [← hEq] at hf ⊢
  simpa [RectCell.faceSubBox_set] using setIntegral_prismSet_eq_iterated T i (T.faceSubBox i) hf

/-- Splitting a cell integral across prisms induced by any `BoxPartition` of face `i`. -/
theorem setIntegral_rectCell_eq_sum_prismSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] (T : RectCell n) (i : Fin (n + 1))
    (P : BoxPartition n (T.faceLo i) (T.faceHi i) ι)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hf : IntegrableOn f (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume) :
    ∫ x in (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x =
      ∑ k : ι, ∫ x in prismSet T i (P.sub k), f x := by
  have houter : IntegrableOn
      (fun y ↦ ∫ t in (T.lo i)..(T.hi i), f (insertCoord i t y)) (T.faceSet i) volume :=
    ((integrable_coordSplit_prod T i (T.faceSubBox i)
      (by rwa [prismSet_faceSubBox])).integral_prod_right).congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le (T.lt i).le, integral_Ioc_eq_integral_Ioo])
  rw [setIntegral_rectCell_eq_iterated T i hf, RectCell.faceSet_def,
    P.setIntegral_eq_sum (T.face_lt i) houter]
  exact Finset.sum_congr rfl fun k _ ↦ (setIntegral_prismSet_eq_iterated T i (P.sub k)
    (hf.mono_set (prismSet_subset_openSet T i (P.sub k) (P.sub_subset k)))).symm

end FubiniSplitting

/-! ### 5. One-Dimensional and Box Poincaré–Wirtinger and Face-Average Estimates -/

section BoxPoincare

private theorem memLp_Ioo_of_continuousOn {a b : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) : MemLp h 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  exact MemLp.of_bound ((hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hC t (Ioo_subset_Icc_self ht))
private theorem ftc_on_Icc {a b : ℝ} {g g' : ℝ → ℝ}
    (hg' : ContinuousOn g' (Icc a b)) (hderiv : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) :
    ∀ t ∈ Icc a b, g t - g a = ∫ s in a..t, g' s := fun t ht ↦ by
  have hsub : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hderiv s (hsub hs))
    ((hg'.mono hsub).intervalIntegrable)).symm
private theorem setAverage_Ioo_eq_inv_mul_intervalIntegral {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ⨍ s in Ioo a b, g s = (b - a)⁻¹ * ∫ s in a..b, g s := by
  rw [setAverage_eq, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo]
private theorem intervalIntegral_sq_eq_setIntegral_Ioo_norm_sq {a b : ℝ} (hab : a < b)
    (h : ℝ → ℝ) : ∫ t in a..b, (h t) ^ 2 = ∫ t in Ioo a b, ‖h t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq_abs])
/-- One-dimensional Poincaré–Wirtinger inequality on `(a, b)` for continuously differentiable
  functions on `[a, b]`. -/
theorem intervalIntegral_sub_avg_sq_le {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (_hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) :
    ∫ t in a..b, (g t - (b - a)⁻¹ * ∫ s in a..b, g s) ^ 2 ≤
      (b - a) ^ 2 * ∫ t in a..b, (g' t) ^ 2 := by
  have hpw := setIntegral_Ioo_norm_sub_setAverage_sq_le_deriv hab
    (memLp_Ioo_of_continuousOn hg') (ftc_on_Icc hg' hderiv)
  rw [intervalIntegral_sq_eq_setIntegral_Ioo_norm_sq hab,
    intervalIntegral_sq_eq_setIntegral_Ioo_norm_sq hab,
    ← setAverage_Ioo_eq_inv_mul_intervalIntegral hab g]
  exact hpw.trans (mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _))
private theorem endpoint_sub_avg_sq_le_of_friedrichs {a b c : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hfried : ∫ t in Ioo a b, ‖g t - c‖ ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ t in Ioo a b, ‖g' t‖ ^ 2) :
    (b - a) * (c - ⨍ s in Ioo a b, g s) ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ t in Ioo a b, ‖g' t‖ ^ 2 := by
  have hvar := setIntegral_norm_sub_sq_eq_add
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top : volume (Ioo a b) ≠ ∞) hg c
  have hvol : volume.real (Ioo a b) = b - a := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  have h1 : (b - a) * (c - ⨍ s in Ioo a b, g s) ^ 2 ≤ ∫ t in Ioo a b, ‖g t - c‖ ^ 2 := by
    rw [hvar, hvol]
    have hsq : (c - ⨍ s in Ioo a b, g s) ^ 2 = ‖(⨍ s in Ioo a b, g s) - c‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, sub_sq_comm]
    rw [hsq]; exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
  exact h1.trans hfried
/-- Left-endpoint-to-average bound on `(a, b)`:
  `(b - a) * (g a - avg)^2 ≤ (b - a)^2 * ∫_a^b (g' t)^2 dt`. -/
theorem intervalIntegral_endpoint_sub_avg_sq_le_left {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) :
    (b - a) * (g a - (b - a)⁻¹ * ∫ s in a..b, g s) ^ 2 ≤
      (b - a) ^ 2 * ∫ t in a..b, (g' t) ^ 2 := by
  have h1 := endpoint_sub_avg_sq_le_of_friedrichs hab (memLp_Ioo_of_continuousOn hg)
    (setIntegral_Ioo_norm_sq_le_deriv_of_left_eq_zero hab (memLp_Ioo_of_continuousOn hg')
      (fun t ht ↦ by rw [sub_self, sub_zero]; exact ftc_on_Icc hg' hderiv t ht) (sub_self _))
  rw [setAverage_Ioo_eq_inv_mul_intervalIntegral hab g] at h1
  rw [intervalIntegral_sq_eq_setIntegral_Ioo_norm_sq hab]
  exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _))
/-- Right-endpoint-to-average bound on `(a, b)`:
  `(b - a) * (g b - avg)^2 ≤ (b - a)^2 * ∫_a^b (g' t)^2 dt`. -/
theorem intervalIntegral_endpoint_sub_avg_sq_le_right {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) :
    (b - a) * (g b - (b - a)⁻¹ * ∫ s in a..b, g s) ^ 2 ≤
      (b - a) ^ 2 * ∫ t in a..b, (g' t) ^ 2 := by
  have h1 := endpoint_sub_avg_sq_le_of_friedrichs hab (memLp_Ioo_of_continuousOn hg)
    (setIntegral_Ioo_norm_sq_le_deriv_of_right_eq_zero hab (memLp_Ioo_of_continuousOn hg')
      (fun t ht ↦ by have := ftc_on_Icc hg' hderiv t ht; linarith) (sub_self _))
  rw [setAverage_Ioo_eq_inv_mul_intervalIntegral hab g] at h1
  rw [intervalIntegral_sq_eq_setIntegral_Ioo_norm_sq hab]
  exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _))
private theorem mapsTo_insertCoord_closedBox {n : ℕ} (T : RectCell n) (i : Fin (n + 1))
    (S : OpenSubBox n) (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBox S.lo S.hi) :
    MapsTo (fun t ↦ insertCoord i t y) (Icc (T.lo i) (T.hi i)) T.closedSet := fun t ht ↦
  (T.insertCoord_mem_closedSet_iff i t y).mpr
    ⟨ht, mem_closedBox_iff.mpr fun j ↦
      ⟨(hS j).1.trans ((mem_closedBox_iff.mp hy) j).1,
       ((mem_closedBox_iff.mp hy) j).2.trans (hS j).2⟩⟩
private theorem memLp_of_continuousOn_closedBox {m : ℕ} {a b : Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : ContinuousOn h (closedBox a b)) :
    MemLp h 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin m)))) := by
  have : IsFiniteMeasure (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin m)))) :=
    ⟨by simpa using (volume_openBox_ne_top a b).lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBox a b).exists_bound_of_continuousOn hh
  exact MemLp.of_bound
    ((hh.mono (openBox_subset_closedBox a b)).aestronglyMeasurable
      (openBox a b).isOpen.measurableSet)
    C ((ae_restrict_mem (openBox a b).isOpen.measurableSet).mono fun x hx ↦
      hC x (openBox_subset_closedBox a b hx))
private theorem integrableOn_of_continuousOn_closedBox {m : ℕ} {a b : Fin m → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : ContinuousOn h (closedBox a b)) :
    IntegrableOn h (openBox a b : Set (EuclideanSpace ℝ (Fin m))) volume := by
  have : IsFiniteMeasure (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin m)))) :=
    ⟨by simpa using (volume_openBox_ne_top a b).lt_top⟩
  exact (memLp_of_continuousOn_closedBox hh).integrable one_le_two
private theorem faceAvg_memLp_of_continuousOn {n : ℕ} (T : RectCell n) (i : Fin (n + 1))
    (S : OpenSubBox n) (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ContinuousOn g T.closedSet) :
    MemLp (fun t ↦ ⨍ y in S.set, g (insertCoord i t y)) 2
      (volume.restrict (Ioo (T.lo i) (T.hi i))) := by
  have hSsub : S.set ⊆ T.faceSet i := fun y hy ↦ (T.mem_faceSet_iff i).mpr fun j ↦
    ⟨lt_of_le_of_lt (hS j).1 ((OpenSubBox.mem_set_iff _).mp hy j).1,
     lt_of_lt_of_le ((OpenSubBox.mem_set_iff _).mp hy j).2 (hS j).2⟩
  have hg_prod := integrable_coordSplit_prod T i S
    ((integrableOn_of_continuousOn_closedBox (by rwa [← RectCell.closedSet_def])).mono_set
      (prismSet_subset_openSet T i S hSsub))
  have hmeas : AEStronglyMeasurable (fun t ↦ ⨍ y in S.set, g (insertCoord i t y))
      (volume.restrict (Ioo (T.lo i) (T.hi i))) :=
    (hg_prod.integral_prod_left.aestronglyMeasurable.const_smul (volume.real S.set)⁻¹).congr
      (ae_of_all _ fun t ↦ by simp [setAverage_eq])
  have : IsFiniteMeasure (volume.restrict (Ioo (T.lo i) (T.hi i))) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := T.isCompact_closedSet.exists_bound_of_continuousOn hg
  refine MemLp.of_bound hmeas C ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
  rw [setAverage_eq, smul_eq_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  have hbd : ‖∫ y in S.set, g (insertCoord i t y)‖ ≤ C * volume.real S.set :=
    norm_setIntegral_le_of_norm_le_const S.volume_set_ne_top.lt_top fun y hy ↦
      hC _ (mapsTo_insertCoord_closedBox T i S hS
        (openBox_subset_closedBox _ _ (by rwa [← OpenSubBox.set_def])) ⟨ht.1.le, ht.2.le⟩)
  exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr measureReal_nonneg)).trans_eq
    (by rw [S.measureReal_set]; field_simp [S.measure_pos.ne'])

private theorem faceAvg_ftc_and_energy {n : ℕ} (T : RectCell n) (i : Fin (n + 1))
    (S : OpenSubBox n) (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {df : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    (hf : ContinuousOn f T.closedSet) (hdf : ContinuousOn df T.closedSet)
    (hderiv : ∀ x ∈ T.closedSet, HasFDerivAt f (df x) x) :
    let u : ℝ → ℝ := fun t ↦ ⨍ y in S.set, f (insertCoord i t y)
    let u' : ℝ → ℝ := fun s ↦ ⨍ y in S.set, df (insertCoord i s y) (EuclideanSpace.single i 1)
    MemLp u 2 (volume.restrict (Ioo (T.lo i) (T.hi i))) ∧
      MemLp u' 2 (volume.restrict (Ioo (T.lo i) (T.hi i))) ∧
      (∀ t ∈ Icc (T.lo i) (T.hi i), u t - u (T.lo i) = ∫ s in (T.lo i)..t, u' s) ∧
      S.measure * ∫ s in Ioo (T.lo i) (T.hi i), ‖u' s‖ ^ 2 ≤
        ∫ x in prismSet T i S, (df x (EuclideanSpace.single i 1)) ^ 2 := by
  intro u u'
  have hSsub : S.set ⊆ T.faceSet i := fun y hy ↦ (T.mem_faceSet_iff i).mpr fun j ↦
    ⟨lt_of_le_of_lt (hS j).1 ((OpenSubBox.mem_set_iff _).mp hy j).1,
     lt_of_lt_of_le ((OpenSubBox.mem_set_iff _).mp hy j).2 (hS j).2⟩
  have hprism_sub := prismSet_subset_openSet T i S hSsub
  have hdfi_cont : ContinuousOn (fun x ↦ df x (EuclideanSpace.single i 1)) T.closedSet :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn hdf
  have hdfi_sq_cont : ContinuousOn (fun x ↦ (df x (EuclideanSpace.single i 1)) ^ 2) T.closedSet :=
    hdfi_cont.pow 2
  have hu_mem := faceAvg_memLp_of_continuousOn T i S hS hf
  have hu'_mem := faceAvg_memLp_of_continuousOn T i S hS hdfi_cont
  have hdfi_prod : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        df (insertCoord i p.1 p.2) (EuclideanSpace.single i 1))
      ((volume.restrict (Ioo (T.lo i) (T.hi i))).prod (volume.restrict S.set)) :=
    integrable_coordSplit_prod T i S
      ((integrableOn_of_continuousOn_closedBox
        (by rwa [← RectCell.closedSet_def] : ContinuousOn
          (fun x ↦ df x (EuclideanSpace.single i 1)) (closedBox T.lo T.hi))).mono_set hprism_sub)
  have hdfi_sq_prod : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (df (insertCoord i p.1 p.2) (EuclideanSpace.single i 1)) ^ 2)
      ((volume.restrict (Ioo (T.lo i) (T.hi i))).prod (volume.restrict S.set)) :=
    integrable_coordSplit_prod T i S
      ((integrableOn_of_continuousOn_closedBox (by rwa [← RectCell.closedSet_def])).mono_set
        hprism_sub)
  have hftc : ∀ t ∈ Icc (T.lo i) (T.hi i), u t - u (T.lo i) = ∫ s in (T.lo i)..t, u' s := by
    intro t ht
    have hcont_at : ∀ r ∈ Icc (T.lo i) (T.hi i),
        IntegrableOn (fun y ↦ f (insertCoord i r y)) S.set volume := fun r hr ↦ by
      rw [OpenSubBox.set_def]
      exact integrableOn_of_continuousOn_closedBox
        (hf.comp ((continuous_insertCoord i).comp
          (continuous_const.prodMk continuous_id)).continuousOn
          fun y hy ↦ mapsTo_insertCoord_closedBox T i S hS hy hr)
    have hprod_sub : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          df (insertCoord i p.1 p.2) (EuclideanSpace.single i 1))
        ((volume.restrict (Ioo (T.lo i) t)).prod (volume.restrict S.set)) :=
      hdfi_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    calc u t - u (T.lo i)
        = (volume.real S.set)⁻¹ * ∫ y in S.set,
            (f (insertCoord i t y) - f (insertCoord i (T.lo i) y)) := by
          simp only [u, setAverage_eq, smul_eq_mul, ← mul_sub]
          rw [← integral_sub (hcont_at t ht) (hcont_at (T.lo i) ⟨le_rfl, (T.lt i).le⟩)]
      _ = (volume.real S.set)⁻¹ * ∫ y in S.set,
            ∫ s in Ioo (T.lo i) t, df (insertCoord i s y) (EuclideanSpace.single i 1) := by
          congr 1; refine setIntegral_congr_fun S.measurableSet_set fun y hy ↦ ?_
          have hmaps := mapsTo_insertCoord_closedBox T i S hS
            (openBox_subset_closedBox _ _ (by rwa [← OpenSubBox.set_def]))
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
          exact ftc_on_Icc
            (hdfi_cont.comp ((continuous_insertCoord i).comp
              (continuous_id.prodMk continuous_const)).continuousOn hmaps)
            (fun r hr ↦ (hderiv _ (hmaps hr)).comp_hasDerivAt r (hasDerivAt_insertCoord i y r))
            t ht
      _ = (volume.real S.set)⁻¹ * ∫ s in Ioo (T.lo i) t,
            ∫ y in S.set, df (insertCoord i s y) (EuclideanSpace.single i 1) := by
          rw [(integral_prod_symm _ hprod_sub).symm.trans (integral_prod _ hprod_sub)]
      _ = ∫ s in (T.lo i)..t, u' s := by
          rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
            ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [u', setAverage_eq])
  have henergy : S.measure * ∫ s in Ioo (T.lo i) (T.hi i), ‖u' s‖ ^ 2 ≤
      ∫ x in prismSet T i S, (df x (EuclideanSpace.single i 1)) ^ 2 := by
    have hpt : ∀ s ∈ Ioo (T.lo i) (T.hi i),
        S.measure * ‖u' s‖ ^ 2 ≤
          ∫ y in S.set, (df (insertCoord i s y) (EuclideanSpace.single i 1)) ^ 2 := by
      intro s hs
      have hmem_s : MemLp (fun y ↦ df (insertCoord i s y) (EuclideanSpace.single i 1)) 2
          (volume.restrict S.set) := by
        rw [OpenSubBox.set_def]
        exact memLp_of_continuousOn_closedBox
          (hdfi_cont.comp ((continuous_insertCoord i).comp
            (continuous_const.prodMk continuous_id)).continuousOn
            fun y hy ↦ mapsTo_insertCoord_closedBox T i S hS hy ⟨hs.1.le, hs.2.le⟩)
      have hvar := setIntegral_norm_sub_sq_eq_add S.volume_set_ne_top hmem_s (0 : ℝ)
      simp only [sub_zero, S.measureReal_set] at hvar
      have hsq : ∫ y in S.set, ‖df (insertCoord i s y) (EuclideanSpace.single i 1)‖ ^ 2 =
          ∫ y in S.set, (df (insertCoord i s y) (EuclideanSpace.single i 1)) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs, sq_abs])
      rw [← hsq, hvar]; exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
    calc S.measure * ∫ s in Ioo (T.lo i) (T.hi i), ‖u' s‖ ^ 2
        = ∫ s in Ioo (T.lo i) (T.hi i), S.measure * ‖u' s‖ ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ s in Ioo (T.lo i) (T.hi i),
            ∫ y in S.set, (df (insertCoord i s y) (EuclideanSpace.single i 1)) ^ 2 :=
          setIntegral_mono_on (hu'_mem.norm.integrable_sq.const_mul S.measure)
            hdfi_sq_prod.integral_prod_left measurableSet_Ioo hpt
      _ = ∫ x in prismSet T i S, (df x (EuclideanSpace.single i 1)) ^ 2 := by
          rw [setIntegral_prismSet_eq_prod T i S, ← Measure.prod_restrict,
            integral_prod _ hdfi_sq_prod]
  exact ⟨hu_mem, hu'_mem, hftc, henergy⟩

private theorem prism_faceAvg_sub_cellAvg_sq_le_aux {n : ℕ} (T : RectCell n) (i : Fin (n + 1))
    (S : OpenSubBox n) (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {df : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    (hf : ContinuousOn f T.closedSet) (hdf : ContinuousOn df T.closedSet)
    (hderiv : ∀ x ∈ T.closedSet, HasFDerivAt f (df x) x)
    (t₀ : ℝ) (ht₀ : t₀ = T.lo i ∨ t₀ = T.hi i) :
    (T.side i * S.measure) *
      ((S.measure)⁻¹ * (∫ y in S.set, f (insertCoord i t₀ y)) -
        (T.side i * S.measure)⁻¹ * ∫ x in prismSet T i S, f x) ^ 2 ≤
      (T.side i) ^ 2 * ∫ x in prismSet T i S, (df x (EuclideanSpace.single i 1)) ^ 2 := by
  obtain ⟨hu_mem, hu'_mem, hftc, henergy⟩ := faceAvg_ftc_and_energy T i S hS hf hdf hderiv
  let u : ℝ → ℝ := fun t ↦ ⨍ y in S.set, f (insertCoord i t y)
  let u' : ℝ → ℝ := fun s ↦ ⨍ y in S.set, df (insertCoord i s y) (EuclideanSpace.single i 1)
  have hSsub : S.set ⊆ T.faceSet i := fun y hy ↦ (T.mem_faceSet_iff i).mpr fun j ↦
    ⟨lt_of_le_of_lt (hS j).1 ((OpenSubBox.mem_set_iff _).mp hy j).1,
     lt_of_lt_of_le ((OpenSubBox.mem_set_iff _).mp hy j).2 (hS j).2⟩
  have hf_prism : IntegrableOn f (prismSet T i S) volume :=
    (integrableOn_of_continuousOn_closedBox (by rwa [← RectCell.closedSet_def])).mono_set
      (prismSet_subset_openSet T i S hSsub)
  have havg_u : ⨍ t in Ioo (T.lo i) (T.hi i), u t =
      (T.side i * S.measure)⁻¹ * ∫ x in prismSet T i S, f x := by
    have hvol0 : volume.real (Ioo (T.lo i) (T.hi i)) = T.side i := by
      rw [measureReal_def, Real.volume_Ioo, ← RectCell.side_def,
        ENNReal.toReal_ofReal (T.side_pos i).le]
    rw [setAverage_eq, smul_eq_mul, hvol0]
    simp_rw [u, setAverage_eq, smul_eq_mul, S.measureReal_set, integral_const_mul]
    rw [setIntegral_prismSet_eq_prod T i S f, ← Measure.prod_restrict,
      integral_prod _ (integrable_coordSplit_prod T i S hf_prism), ← mul_assoc, mul_inv]
  have h1d : T.side i * (u t₀ - ⨍ t in Ioo (T.lo i) (T.hi i), u t) ^ 2 ≤
      ((T.side i) ^ 2 / 2) * ∫ s in Ioo (T.lo i) (T.hi i), ‖u' s‖ ^ 2 := by
    rw [RectCell.side_def]
    refine endpoint_sub_avg_sq_le_of_friedrichs (T.lt i) hu_mem ?_
    rcases ht₀ with rfl | rfl
    · exact setIntegral_Ioo_norm_sq_le_deriv_of_left_eq_zero (T.lt i) hu'_mem
        (fun t ht ↦ by rw [sub_self, sub_zero]; exact hftc t ht) (sub_self _)
    · exact setIntegral_Ioo_norm_sq_le_deriv_of_right_eq_zero (T.lt i) hu'_mem
        (fun t ht ↦ by have := hftc t ht; linarith) (sub_self _)
  have hu_t₀ : u t₀ = (S.measure)⁻¹ * ∫ y in S.set, f (insertCoord i t₀ y) := by
    simp [u, setAverage_eq, S.measureReal_set]
  rw [havg_u, hu_t₀] at h1d
  set A := (S.measure)⁻¹ * (∫ y in S.set, f (insertCoord i t₀ y)) -
    (T.side i * S.measure)⁻¹ * ∫ x in prismSet T i S, f x
  set J := ∫ s in Ioo (T.lo i) (T.hi i), ‖u' s‖ ^ 2
  have hnn : 0 ≤ S.measure * J := mul_nonneg S.measure_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
  calc (T.side i * S.measure) * A ^ 2 = S.measure * (T.side i * A ^ 2) := by ring
    _ ≤ S.measure * (((T.side i) ^ 2 / 2) * J) := mul_le_mul_of_nonneg_left h1d S.measure_pos.le
    _ = ((T.side i) ^ 2 / 2) * (S.measure * J) := by ring
    _ ≤ (T.side i) ^ 2 * ∫ x in prismSet T i S, (df x (EuclideanSpace.single i 1)) ^ 2 :=
        (mul_le_mul_of_nonneg_right (by nlinarith) hnn).trans
          (mul_le_mul_of_nonneg_left henergy (sq_nonneg _))
/-- Lower-face-average to prism-average bound on `prismSet T i S`. -/
theorem prism_faceAvg_sub_cellAvg_sq_le_lo {n : ℕ} (T : RectCell n) (i : Fin (n + 1))
    (S : OpenSubBox n) (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {df : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    (hf : ContinuousOn f T.closedSet) (hdf : ContinuousOn df T.closedSet)
    (hderiv : ∀ x ∈ T.closedSet, HasFDerivAt f (df x) x) :
    (T.side i * S.measure) *
      ((S.measure)⁻¹ * (∫ y in S.set, f (insertCoord i (T.lo i) y)) -
        (T.side i * S.measure)⁻¹ * ∫ x in prismSet T i S, f x) ^ 2 ≤
      (T.side i) ^ 2 * ∫ x in prismSet T i S, (df x (EuclideanSpace.single i 1)) ^ 2 :=
  prism_faceAvg_sub_cellAvg_sq_le_aux T i S hS hf hdf hderiv (T.lo i) (Or.inl rfl)
/-- Upper-face-average to prism-average bound on `prismSet T i S`. -/
theorem prism_faceAvg_sub_cellAvg_sq_le_hi {n : ℕ} (T : RectCell n) (i : Fin (n + 1))
    (S : OpenSubBox n) (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {df : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    (hf : ContinuousOn f T.closedSet) (hdf : ContinuousOn df T.closedSet)
    (hderiv : ∀ x ∈ T.closedSet, HasFDerivAt f (df x) x) :
    (T.side i * S.measure) *
      ((S.measure)⁻¹ * (∫ y in S.set, f (insertCoord i (T.hi i) y)) -
        (T.side i * S.measure)⁻¹ * ∫ x in prismSet T i S, f x) ^ 2 ≤
      (T.side i) ^ 2 * ∫ x in prismSet T i S, (df x (EuclideanSpace.single i 1)) ^ 2 :=
  prism_faceAvg_sub_cellAvg_sq_le_aux T i S hS hf hdf hderiv (T.hi i) (Or.inr rfl)

private theorem sum_coord_deriv_sq_le_opNorm_sq {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ∑ i : Fin m, (L (EuclideanSpace.single i 1)) ^ 2 ≤ ‖L‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ L (EuclideanSpace.single i 1))
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin m, (L (EuclideanSpace.single i 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
  have hLv : L v = ∑ i : Fin m, (L (EuclideanSpace.single i 1)) ^ 2 := by
    have hv_sum : v = ∑ i : Fin m, (L (EuclideanSpace.single i 1)) • EuclideanSpace.single i 1 := by
      simpa [v, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v).symm
    rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, sq]
  have hbound : ∑ i : Fin m, (L (EuclideanSpace.single i 1)) ^ 2 ≤ ‖L‖ * ‖v‖ :=
    hLv.symm.le.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (L.le_opNorm v)))
  by_cases hv0 : ‖v‖ = 0
  · rw [← hv_sq, hv0, zero_pow two_ne_zero]; exact sq_nonneg _
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hle : ‖v‖ ≤ ‖L‖ := by rw [← hv_sq, sq] at hbound; nlinarith
    rw [← hv_sq]; exact pow_le_pow_left₀ (norm_nonneg v) hle 2

private def insertZeroCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ insertCoord 0 0 y
      map_add' := fun y₁ y₂ ↦ by
        ext k; refine Fin.succAboveCases (0 : Fin (n + 1)) (by simp) (fun j ↦ ?_) k
        change insertCoord 0 0 (y₁ + y₂) ((0 : Fin (n + 1)).succAbove j) =
          insertCoord 0 0 y₁ ((0 : Fin (n + 1)).succAbove j) +
            insertCoord 0 0 y₂ ((0 : Fin (n + 1)).succAbove j)
        rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove, insertCoord_apply_succAbove,
          PiLp.add_apply]
      map_smul' := fun c y ↦ by
        ext k; refine Fin.succAboveCases (0 : Fin (n + 1)) (by simp) (fun j ↦ ?_) k
        change insertCoord 0 0 (c • y) ((0 : Fin (n + 1)).succAbove j) =
          c * insertCoord 0 0 y ((0 : Fin (n + 1)).succAbove j)
        rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove, PiLp.smul_apply,
          smul_eq_mul] }
private theorem insertZeroCLM_single {n : ℕ} (j : Fin n) :
    insertZeroCLM n (EuclideanSpace.single j 1) = EuclideanSpace.single (Fin.succ j) 1 := by
  ext k; refine Fin.succAboveCases (0 : Fin (n + 1)) ?_ (fun r ↦ ?_) k
  · change insertCoord 0 0 (EuclideanSpace.single j 1) 0 =
      (EuclideanSpace.single (Fin.succ j) (1 : ℝ)) 0
    rw [insertCoord_apply_self]; simp
  · change insertCoord 0 0 (EuclideanSpace.single j 1) ((0 : Fin (n + 1)).succAbove r) =
      (EuclideanSpace.single (Fin.succ j) (1 : ℝ)) ((0 : Fin (n + 1)).succAbove r)
    rw [insertCoord_apply_succAbove, Fin.succAbove_zero]; simp [PiLp.single_apply]
private theorem hasFDerivAt_insertCoord_zero {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z ↦ insertCoord 0 t z) (insertZeroCLM n) y := by
  have hEq : (fun z ↦ insertCoord 0 t z) = fun z ↦ insertCoord 0 t 0 + insertZeroCLM n z := by
    ext z k; refine Fin.succAboveCases (0 : Fin (n + 1)) (by simp [insertZeroCLM]) (fun j ↦ ?_) k
    change insertCoord 0 t z ((0 : Fin (n + 1)).succAbove j) =
      insertCoord 0 t 0 ((0 : Fin (n + 1)).succAbove j) +
        insertCoord 0 0 z ((0 : Fin (n + 1)).succAbove j)
    rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove, insertCoord_apply_succAbove]
    simp
  rw [hEq]; exact (insertZeroCLM n).hasFDerivAt.const_add (insertCoord 0 t 0)

/-- Anisotropic Poincaré–Wirtinger inequality on any axis-aligned open hyperrectangle
  `openBox a b` in `EuclideanSpace ℝ (Fin m)`. -/
theorem openBox_integral_sub_avg_sq_le :
    ∀ {m : ℕ} {a b : Fin m → ℝ} (_hab : ∀ i, a i < b i)
      {f : EuclideanSpace ℝ (Fin m) → ℝ}
      {df : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
      (_hf : ContinuousOn f (closedBox a b)) (_hdf : ContinuousOn df (closedBox a b))
      (_hderiv : ∀ x ∈ closedBox a b, HasFDerivAt f (df x) x),
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin m))),
        (f x - (∏ i : Fin m, (b i - a i))⁻¹ *
          ∫ z in (openBox a b : Set (EuclideanSpace ℝ (Fin m))), f z) ^ 2 ≤
        ∑ i : Fin m, (b i - a i) ^ 2 *
          ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin m))),
            (df x (EuclideanSpace.single i 1)) ^ 2
  | 0, a, b, _hab, f, _df, _hf, _hdf, _hderiv => by
    have huniv : (openBox a b : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by ext x; simp
    have hvol : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [measureReal_def, ← huniv, volume_openBox_of_le fun i ↦ Fin.elim0 i]; simp
    have hconst : ∀ x : EuclideanSpace ℝ (Fin 0), f x = f 0 := fun x ↦ by
      congr 1; exact Subsingleton.elim x 0
    have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), (f x - f 0) ^ 2 = 0 := fun x ↦ by
      rw [hconst x, sub_self, zero_pow two_ne_zero]
    simp only [huniv, Finset.univ_eq_empty, Finset.prod_empty, inv_one, one_mul, Finset.sum_empty]
    rw [integral_congr_ae (ae_of_all _ hconst), setIntegral_const, smul_eq_mul, hvol, one_mul]
    simp [hzero]
  | n + 1, a, b, hab, f, df, hf, hdf, hderiv => by
    let T : RectCell n := ⟨a, b, hab⟩
    let S := T.faceSubBox 0
    have hT_closed : T.closedSet = closedBox a b := by rw [RectCell.closedSet_def]
    have hT_open : (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by rw [RectCell.openSet_def]
    have hT_prism : (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) = prismSet T 0 S :=
      hT_open.trans (prismSet_faceSubBox T 0).symm
    have hS : ∀ j, T.faceLo 0 j ≤ S.lo j ∧ S.hi j ≤ T.faceHi 0 j := fun _ ↦ ⟨le_rfl, le_rfl⟩
    have hvol0 : volume (Ioo (a 0) (b 0)) ≠ ∞ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hvolF : volume (T.faceSet 0) ≠ ∞ := T.volume_faceSet_ne_top 0
    let v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ f (insertCoord 0 p.1 p.2)
    have hv_mem : MemLp v 2 ((volume.prod volume).restrict (Ioo (a 0) (b 0) ×ˢ T.faceSet 0)) := by
      have : IsFiniteMeasure ((volume.prod volume).restrict (Ioo (a 0) (b 0) ×ˢ T.faceSet 0)) :=
        ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
            exact ENNReal.mul_lt_top hvol0.lt_top hvolF.lt_top⟩
      obtain ⟨C, hC⟩ := (isCompact_closedBox a b).exists_bound_of_continuousOn hf
      have hv_int := integrable_coordSplit_prod T 0 S
        (by rw [← hT_prism]; exact integrableOn_of_continuousOn_closedBox hf)
      rw [Measure.prod_restrict] at hv_int
      refine MemLp.of_bound hv_int.aestronglyMeasurable C
        ((ae_restrict_mem (measurableSet_Ioo.prod (openBox _ _).isOpen.measurableSet)).mono
          fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ hC _ (hT_closed ▸ (T.insertCoord_mem_closedSet_iff 0 t y).mpr
            ⟨⟨ht.1.le, ht.2.le⟩, openBox_subset_closedBox _ _ hy⟩))
    have h_prod_j : ∀ j : Fin n, Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (df (insertCoord 0 p.1 p.2) (EuclideanSpace.single (Fin.succ j) 1)) ^ 2)
        ((volume.restrict (Ioo (a 0) (b 0))).prod (volume.restrict (T.faceSet 0))) := fun j ↦
      integrable_coordSplit_prod T 0 S (by
        rw [← hT_prism]
        exact integrableOn_of_continuousOn_closedBox
          (((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single (Fin.succ j) 1)).continuous.comp_continuousOn hdf).pow 2))
    let E_x : ℝ → ℝ := fun t ↦ ∑ j : Fin n, (T.faceHi 0 j - T.faceLo 0 j) ^ 2 *
      ∫ y in T.faceSet 0, (df (insertCoord 0 t y) (EuclideanSpace.single (Fin.succ j) 1)) ^ 2
    have hEx_int : IntegrableOn E_x (Ioo (a 0) (b 0)) volume :=
      integrable_finsetSum Finset.univ fun j _ ↦
        (h_prod_j j).integral_prod_left.const_mul ((T.faceHi 0 j - T.faceLo 0 j) ^ 2)
    have hspatial : ∀ᵐ t ∂volume.restrict (Ioo (a 0) (b 0)),
        ∫ y in T.faceSet 0, ‖v (t, y) - ⨍ w in T.faceSet 0, v (t, w)‖ ^ 2 ≤ 1 * E_x t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [one_mul]
      have hmaps : MapsTo (fun y ↦ insertCoord 0 t y)
          (closedBox (T.faceLo 0) (T.faceHi 0)) (closedBox a b) :=
        fun y hy ↦ hT_closed ▸ (T.insertCoord_mem_closedSet_iff 0 t y).mpr ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
      have hfc := hf.comp ((continuous_insertCoord 0).comp
        (continuous_const.prodMk continuous_id)).continuousOn hmaps
      have hdfc := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin (n + 1))) ℝ).flip (insertZeroCLM n)).continuous.comp_continuousOn
        (hdf.comp ((continuous_insertCoord 0).comp
          (continuous_const.prodMk continuous_id)).continuousOn hmaps)
      have hder : ∀ y ∈ closedBox (T.faceLo 0) (T.faceHi 0),
          HasFDerivAt (fun z ↦ f (insertCoord 0 t z))
            ((df (insertCoord 0 t y)).comp (insertZeroCLM n)) y :=
        fun y hy ↦ (hderiv _ (hmaps hy)).comp y (hasFDerivAt_insertCoord_zero t y)
      have hih := openBox_integral_sub_avg_sq_le (T.face_lt 0) hfc hdfc hder
      have hlhs : ∫ y in T.faceSet 0, ‖v (t, y) - ⨍ w in T.faceSet 0, v (t, w)‖ ^ 2 =
          ∫ y in T.faceSet 0, (f (insertCoord 0 t y) - (T.faceMeasure 0)⁻¹ *
            ∫ w in T.faceSet 0, f (insertCoord 0 t w)) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          simp only [v, setAverage_eq, smul_eq_mul, T.measureReal_faceSet 0, Real.norm_eq_abs,
            sq_abs])
      rw [hlhs, RectCell.faceSet_def, RectCell.faceMeasure_def]
      refine hih.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [insertZeroCLM_single])
    obtain ⟨_, hu'_mem, hftc, henergy⟩ := faceAvg_ftc_and_energy T 0 S hS
      (hT_closed.symm ▸ hf) (hT_closed.symm ▸ hdf) (hT_closed.symm ▸ hderiv)
    have htemporal := setIntegral_Ioo_norm_sub_setAverage_sq_le_deriv (T.lt 0) hu'_mem hftc
    have haniso := setIntegral_prod_norm_sub_setAverage_sq_le_anisotropic hvol0 hvolF hv_mem
      hEx_int hspatial htemporal
    have havg_v : ⨍ q in Ioo (a 0) (b 0) ×ˢ T.faceSet 0, v q ∂(volume.prod volume) =
        (∏ i : Fin (n + 1), (b i - a i))⁻¹ * ∫ z in (openBox a b : Set _), f z := by
      have hmeas : (b 0 - a 0) * T.faceMeasure 0 = ∏ i : Fin (n + 1), (b i - a i) := by
        rw [mul_comm, show b 0 - a 0 = T.side 0 by rw [RectCell.side_def],
          T.faceMeasure_mul_side 0, RectCell.measure_def]; simp_rw [RectCell.side_def]; rfl
      rw [setAverage_eq, smul_eq_mul, measureReal_def, Measure.prod_prod, Real.volume_Ioo,
        T.volume_faceSet 0, ← ENNReal.ofReal_mul (sub_pos.mpr (hab 0)).le,
        ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr (hab 0)).le (T.faceMeasure_pos 0).le),
        hmeas]
      congr 1; rw [hT_prism]; exact (setIntegral_prismSet_eq_prod T 0 S f).symm
    have h_lhs_eq : ∫ x in (openBox a b : Set _),
        (f x - (∏ i : Fin (n + 1), (b i - a i))⁻¹ * ∫ z in (openBox a b : Set _), f z) ^ 2 =
        ∫ p in Ioo (a 0) (b 0) ×ˢ T.faceSet 0,
          ‖v p - ⨍ q in Ioo (a 0) (b 0) ×ˢ T.faceSet 0, v q ∂(volume.prod volume)‖ ^ 2
          ∂(volume.prod volume) := by
      rw [havg_v, hT_prism, setIntegral_prismSet_eq_prod T 0 S]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [v, Real.norm_eq_abs, sq_abs])
    have h_int_Ex : ∫ t in Ioo (a 0) (b 0), E_x t =
        ∑ j : Fin n, (T.faceHi 0 j - T.faceLo 0 j) ^ 2 *
          ∫ x in (openBox a b : Set _), (df x (EuclideanSpace.single (Fin.succ j) 1)) ^ 2 := by
      rw [integral_finsetSum _ fun j _ ↦
        (h_prod_j j).integral_prod_left.const_mul ((T.faceHi 0 j - T.faceLo 0 j) ^ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hT_prism, setIntegral_prismSet_eq_prod T 0 S, RectCell.faceSubBox_set,
        ← Measure.prod_restrict, integral_prod _ (h_prod_j j)]
    have h_t2 : volume.real (T.faceSet 0) *
        (((b 0 - a 0) ^ 2 / 2) *
          ∫ t in Ioo (a 0) (b 0),
            ‖⨍ y in T.faceSet 0, df (insertCoord 0 t y) (EuclideanSpace.single 0 1)‖ ^ 2) ≤
        (b 0 - a 0) ^ 2 * ∫ x in (openBox a b : Set _), (df x (EuclideanSpace.single 0 1)) ^ 2 := by
      rw [← hT_prism, RectCell.faceSubBox_measure, RectCell.faceSubBox_set] at henergy
      rw [T.measureReal_faceSet 0]
      set J := ∫ t in Ioo (a 0) (b 0),
        ‖⨍ y in T.faceSet 0, df (insertCoord 0 t y) (EuclideanSpace.single 0 1)‖ ^ 2
      have hnn : 0 ≤ T.faceMeasure 0 * J :=
        mul_nonneg (T.faceMeasure_pos 0).le (integral_nonneg fun _ ↦ sq_nonneg _)
      calc T.faceMeasure 0 * (((b 0 - a 0) ^ 2 / 2) * J)
          = ((b 0 - a 0) ^ 2 / 2) * (T.faceMeasure 0 * J) := by ring
        _ ≤ (b 0 - a 0) ^ 2 * (T.faceMeasure 0 * J) := mul_le_mul_of_nonneg_right (by nlinarith) hnn
        _ ≤ (b 0 - a 0) ^ 2 * ∫ x in (openBox a b : Set _),
              (df x (EuclideanSpace.single 0 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
    rw [one_mul, h_int_Ex, RectCell.faceSubBox_set] at haniso
    rw [h_lhs_eq, Fin.sum_univ_succ]
    simpa [T, RectCell.faceLo_apply, RectCell.faceHi_apply, Fin.succAbove_zero, add_comm]
      using haniso.trans (add_le_add le_rfl h_t2)

/-- Box Poincaré–Wirtinger inequality on a rectangular cell `T`:
  `∫_T (f - f_T)^2 ≤ h_T^2 ∫_T ‖df‖^2`. -/
theorem rectCell_integral_sub_avg_sq_le {n : ℕ} (T : RectCell n)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {df : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    (hf : ContinuousOn f T.closedSet) (hdf : ContinuousOn df T.closedSet)
    (hderiv : ∀ x ∈ T.closedSet, HasFDerivAt f (df x) x) :
    ∫ x in (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        (f x - T.measure⁻¹ *
          ∫ z in (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))), f z) ^ 2 ≤
      T.meshSize ^ 2 * ∫ x in (T.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖df x‖ ^ 2 := by
  have hbox := openBox_integral_sub_avg_sq_le T.lt
    (by rwa [← RectCell.closedSet_def]) (by rwa [← RectCell.closedSet_def])
    (by rwa [← RectCell.closedSet_def])
  rw [← RectCell.openSet_def] at hbox
  have hmeas : ∏ i : Fin (n + 1), (T.hi i - T.lo i) = T.measure := by
    rw [RectCell.measure_def]; rfl
  rw [hmeas] at hbox
  have hint_i : ∀ i : Fin (n + 1), IntegrableOn
      (fun x ↦ (df x (EuclideanSpace.single i 1)) ^ 2) (T.openSet : Set _) volume := fun i ↦ by
    rw [RectCell.openSet_def]
    exact integrableOn_of_continuousOn_closedBox
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
        (by rwa [← RectCell.closedSet_def])).pow 2)
  refine hbox.trans ?_
  calc ∑ i : Fin (n + 1), (T.hi i - T.lo i) ^ 2 *
          ∫ x in (T.openSet : Set _), (df x (EuclideanSpace.single i 1)) ^ 2
      ≤ ∑ i : Fin (n + 1), T.meshSize ^ 2 *
          ∫ x in (T.openSet : Set _), (df x (EuclideanSpace.single i 1)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (T.side_pos i).le (T.side_le_meshSize i) 2)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = T.meshSize ^ 2 * ∫ x in (T.openSet : Set _),
          ∑ i : Fin (n + 1), (df x (EuclideanSpace.single i 1)) ^ 2 := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint_i i]
    _ ≤ T.meshSize ^ 2 * ∫ x in (T.openSet : Set _), ‖df x‖ ^ 2 := by
        have hdf_norm : ContinuousOn (fun x ↦ ‖df x‖ ^ 2) (closedBox T.lo T.hi) :=
          (by rwa [← RectCell.closedSet_def] : ContinuousOn df (closedBox T.lo T.hi)).norm.pow 2
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (integrable_finsetSum _ fun i _ ↦ hint_i i)
            (by rw [RectCell.openSet_def]; exact integrableOn_of_continuousOn_closedBox hdf_norm)
            T.openSet.isOpen.measurableSet fun x _ ↦ sum_coord_deriv_sq_le_opNorm_sq (df x))
          (sq_nonneg _)

/-- Box Poincaré–Wirtinger inequality on a sub-face prism `prismSet T i S`:
  `∫_P (f - f_P)^2 ≤ h_T^2 ∫_P ‖df‖^2`. -/
theorem prism_integral_sub_avg_sq_le {n : ℕ} (T : RectCell n) (i : Fin (n + 1))
    (S : OpenSubBox n) (hS : ∀ j, T.faceLo i j ≤ S.lo j ∧ S.hi j ≤ T.faceHi i j)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {df : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    (hf : ContinuousOn f T.closedSet) (hdf : ContinuousOn df T.closedSet)
    (hderiv : ∀ x ∈ T.closedSet, HasFDerivAt f (df x) x) :
    ∫ x in prismSet T i S,
        (f x - (prismMeasure T i S)⁻¹ * ∫ z in prismSet T i S, f z) ^ 2 ≤
      T.meshSize ^ 2 * ∫ x in prismSet T i S, ‖df x‖ ^ 2 := by
  let a : Fin (n + 1) → ℝ := i.insertNth (α := fun _ ↦ ℝ) (T.lo i) S.lo
  let b : Fin (n + 1) → ℝ := i.insertNth (α := fun _ ↦ ℝ) (T.hi i) S.hi
  have hab : ∀ k, a k < b k := fun k ↦
    Fin.succAboveCases i (by simpa [a, b] using T.lt i) (fun j ↦ by simpa [a, b] using S.lt j) k
  let P : RectCell n := ⟨a, b, hab⟩
  have hP_open : (P.openSet : Set (EuclideanSpace ℝ (Fin (n + 1)))) = prismSet T i S := by
    ext x
    simp only [SetLike.mem_coe, RectCell.mem_openSet_iff, mem_prismSet_iff, OpenSubBox.mem_set_iff,
      dropCoord_apply, P, a, b]
    refine ⟨fun h ↦ ⟨(by simpa using (h i).1), (by simpa using (h i).2),
      fun j ↦ by simpa using h (i.succAbove j)⟩,
      fun ⟨h1, h2, h3⟩ k ↦ Fin.succAboveCases i (by simpa using ⟨h1, h2⟩)
        (fun j ↦ by simpa using h3 j) k⟩
  have hP_closed : P.closedSet ⊆ T.closedSet := fun x hx ↦
    T.mem_closedSet_iff.mpr fun k ↦
      Fin.succAboveCases i (by simpa [P, a, b] using (P.mem_closedSet_iff.mp hx) i) (fun j ↦ by
        have hj := (P.mem_closedSet_iff.mp hx) (i.succAbove j)
        simp only [P, a, b, Fin.insertNth_apply_succAbove] at hj
        exact ⟨(hS j).1.trans hj.1, hj.2.trans (hS j).2⟩) k
  have hP_meas : P.measure = prismMeasure T i S := by
    rw [RectCell.measure_def, prismMeasure_def, Fin.prod_univ_succAbove _ i]
    simp [P, a, b, RectCell.side_def, OpenSubBox.measure_def]
  have hP_mesh : P.meshSize ≤ T.meshSize := by
    rw [RectCell.meshSize_def, boxMeshSize_def]
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun k _ ↦ Fin.succAboveCases i ?_ (fun j ↦ ?_) k
      · have hEq : P.hi i - P.lo i = T.side i := by simp [P, a, b, RectCell.side_def]
        exact hEq ▸ T.side_le_meshSize i
      · have hEq : P.hi (i.succAbove j) - P.lo (i.succAbove j) = S.hi j - S.lo j := by
          simp [P, a, b]
        have hle : S.hi j - S.lo j ≤ T.side (i.succAbove j) := by
          have := hS j; simp only [RectCell.faceLo_apply, RectCell.faceHi_apply,
            RectCell.side_def] at this ⊢; linarith
        exact (hEq ▸ hle).trans (T.side_le_meshSize (i.succAbove j))
    · exact T.meshSize_pos.le
  have hpw := rectCell_integral_sub_avg_sq_le P (hf.mono hP_closed) (hdf.mono hP_closed)
    fun x hx ↦ hderiv x (hP_closed hx)
  rw [hP_open, hP_meas] at hpw
  exact hpw.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ P.meshSize_pos.le hP_mesh 2) (integral_nonneg fun _ ↦ sq_nonneg _))

end BoxPoincare

/-! ### 6. Concrete 2D Non-Matching Multiblock Witness -/

section Witness

/-- Concrete 2D non-matching multiblock mesh on `(0, 1)^2`: the left half `(0, 1/2) × (0, 1)` is
  split vertically into two fine cells `(0, 1/2) × (0, 1/2)` and `(0, 1/2) × (1/2, 1)`, while the
  right half `(1/2, 1) × (0, 1)` is a single coarse cell whose left face carries the matching
  two-piece sub-face partition. -/
@[expose] def twoBlockNonMatchingMesh :
    EnhancedMesh 1 (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) where
  Elem := Fin 3
  fintypeElem := inferInstance
  decEqElem := inferInstance
  nonemptyElem := ⟨0⟩
  cell := fun T ↦ match T.val with
    | 0 => { lo := ![0, 0], hi := ![1 / 2, 1 / 2], lt := fun i ↦ by fin_cases i <;> norm_num }
    | 1 => { lo := ![0, 1 / 2], hi := ![1 / 2, 1], lt := fun i ↦ by fin_cases i <;> norm_num }
    | _ => { lo := ![1 / 2, 0], hi := ![1, 1], lt := fun i ↦ by fin_cases i <;> norm_num }
  cell_subset := fun T x hx ↦ mem_openBox_iff.mpr fun i ↦ by
    have hi := (RectCell.mem_openSet_iff _).mp hx i
    fin_cases T <;> fin_cases i <;> simp at hi ⊢ <;> constructor <;> linarith
  pairwise_disjoint := fun T₁ T₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 := (RectCell.mem_openSet_iff _).mp hx₁
    have h2 := (RectCell.mem_openSet_iff _).mp hx₂
    have h10 := h1 0; have h11 := h1 1; have h20 := h2 0; have h21 := h2 1
    fin_cases T₁ <;> fin_cases T₂ <;> simp at h10 h11 h20 h21
    all_goals first | exact hne rfl | linarith
  cover_ae := by
    let c : Fin 3 → RectCell 1 := fun T ↦ match T.val with
      | 0 => { lo := ![0, 0], hi := ![1 / 2, 1 / 2], lt := fun i ↦ by fin_cases i <;> norm_num }
      | 1 => { lo := ![0, 1 / 2], hi := ![1 / 2, 1], lt := fun i ↦ by fin_cases i <;> norm_num }
      | _ => { lo := ![1 / 2, 0], hi := ![1, 1], lt := fun i ↦ by fin_cases i <;> norm_num }
    have hdisj : Pairwise fun T₁ T₂ : Fin 3 ↦
        Disjoint ((c T₁).openSet : Set (EuclideanSpace ℝ (Fin 2)))
          ((c T₂).openSet : Set (EuclideanSpace ℝ (Fin 2))) := fun T₁ T₂ hne ↦ by
      dsimp only; rw [Set.disjoint_left]; intro x hx₁ hx₂
      have h1 := (RectCell.mem_openSet_iff _).mp hx₁
      have h2 := (RectCell.mem_openSet_iff _).mp hx₂
      have h10 := h1 0; have h11 := h1 1; have h20 := h2 0; have h21 := h2 1
      fin_cases T₁ <;> fin_cases T₂ <;> simp [c] at h10 h11 h20 h21
      all_goals first | exact hne rfl | linarith
    have hsub : (⋃ T : Fin 3, ((c T).openSet : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
        (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _) :=
      Set.iUnion_subset fun T x hx ↦ mem_openBox_iff.mpr fun i ↦ by
        have hi := (RectCell.mem_openSet_iff _).mp hx i
        fin_cases T <;> fin_cases i <;> simp [c] at hi ⊢ <;> constructor <;> linarith
    have hvol : volume (⋃ T : Fin 3, ((c T).openSet : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
      rw [measure_iUnion hdisj fun T ↦ (c T).openSet.isOpen.measurableSet, tsum_fintype]
      simp_rw [RectCell.volume_openSet]
      rw [← ENNReal.ofReal_sum_of_nonneg fun T _ ↦ (c T).measure_pos.le]
      have hsum : ∑ T : Fin 3, (c T).measure = 1 := by
        simp [Fin.sum_univ_three, RectCell.measure_def, RectCell.side_def, c, Fin.prod_univ_two]
        norm_num
      rw [hsum, ENNReal.ofReal_one]
    have hmeas : MeasurableSet (⋃ T : Fin 3, ((c T).openSet : Set (EuclideanSpace ℝ (Fin 2)))) :=
      MeasurableSet.iUnion fun T ↦ (c T).openSet.isOpen.measurableSet
    have h01 : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ (1 : Fin 2 → ℝ) i := fun _ ↦ by norm_num
    change volume ((openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _) \
      ⋃ T : Fin 3, ((c T).openSet : Set (EuclideanSpace ℝ (Fin 2)))) = 0
    rw [measure_sdiff hsub hmeas.nullMeasurableSet (by rw [hvol]; simp),
      volume_openBox_of_le h01, hvol]; simp
  FaceIdx := fun T i s ↦ match T.val, i.val, s with | 2, 0, false => Fin 2 | _, _, _ => Unit
  fintypeFaceIdx := fun T i s ↦ match T.val, i.val, s with
    | 2, 0, false => inferInstanceAs (Fintype (Fin 2))
    | 0, _, _ | 1, _, _ | 2, 0, true | 2, _ + 1, _ | _ + 3, _, _ => inferInstanceAs (Fintype Unit)
  decEqFaceIdx := fun T i s ↦ match T.val, i.val, s with
    | 2, 0, false => inferInstanceAs (DecidableEq (Fin 2))
    | 0, _, _ | 1, _, _ | 2, 0, true | 2, _ + 1, _ | _ + 3, _, _ =>
      inferInstanceAs (DecidableEq Unit)
  facePart := fun T i s ↦ match T, i, s with
    | ⟨2, _⟩, ⟨0, _⟩, false =>
      show BoxPartition 1 _ _ (Fin 2) from
      { sub := fun k ↦
          { lo := fun _ ↦ (k.val : ℝ) / 2
            hi := fun _ ↦ ((k.val + 1 : ℕ) : ℝ) / 2
            lt := fun _ ↦ by fin_cases k <;> norm_num }
        lo_ge := fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [RectCell.faceLo_apply]
        hi_le := fun k j ↦ by
          fin_cases k <;> fin_cases j <;> simp [RectCell.faceHi_apply]; norm_num
        pairwise_disjoint := fun k₁ k₂ hne ↦ by
          dsimp only; rw [Set.disjoint_left]; intro y hy₁ hy₂
          have h1 := (OpenSubBox.mem_set_iff _).mp hy₁ 0
          have h2 := (OpenSubBox.mem_set_iff _).mp hy₂ 0
          fin_cases k₁ <;> fin_cases k₂
          · exact hne rfl
          · norm_num at h1 h2; linarith
          · norm_num at h1 h2; linarith
          · exact hne rfl
        sum_measure := by
          simp [OpenSubBox.measure_def, RectCell.faceLo_apply, RectCell.faceHi_apply] }
    | ⟨0, _⟩, i, _ => BoxPartition.trivial (RectCell.face_lt _ i)
    | ⟨1, _⟩, i, _ => BoxPartition.trivial (RectCell.face_lt _ i)
    | ⟨2, _⟩, ⟨0, _⟩, true => BoxPartition.trivial (RectCell.face_lt _ 0)
    | ⟨2, _⟩, ⟨1, _⟩, _ => BoxPartition.trivial (RectCell.face_lt _ 1)
  interface_compat := by
    intro T₁ T₂ i hhi k₁ ⟨y, hy₁, hy₂⟩
    fin_cases T₁ <;> fin_cases T₂ <;> fin_cases i
    all_goals simp at hhi
    · exact ⟨(), by ext j <;> (fin_cases j; simp [RectCell.faceLo_apply, RectCell.faceHi_apply])⟩
    · exact ⟨(0 : Fin 2), by
        ext j <;> (fin_cases j; simp [RectCell.faceLo_apply, RectCell.faceHi_apply])⟩
    · exact ⟨(1 : Fin 2), by
        ext j <;> (fin_cases j; simp [RectCell.faceLo_apply, RectCell.faceHi_apply])⟩
  interface_compat_symm := by
    intro T₁ T₂ i hhi k₂ ⟨y, hy₂, hy₁⟩
    fin_cases T₁ <;> fin_cases T₂ <;> fin_cases i
    all_goals simp at hhi
    · exact ⟨(), by ext j <;> (fin_cases j; simp [RectCell.faceLo_apply, RectCell.faceHi_apply])⟩
    · refine ⟨(), ?_⟩
      have h1 := (RectCell.mem_faceSet_iff _ _).mp hy₁ 0
      have h2 := (OpenSubBox.mem_set_iff _).mp hy₂ 0
      change Fin 2 at k₂; fin_cases k₂
      · ext j <;> (fin_cases j; simp [RectCell.faceLo_apply, RectCell.faceHi_apply])
      · simp at h1 h2; linarith
    · refine ⟨(), ?_⟩
      have h1 := (RectCell.mem_faceSet_iff _ _).mp hy₁ 0
      have h2 := (OpenSubBox.mem_set_iff _).mp hy₂ 0
      change Fin 2 at k₂; fin_cases k₂
      · simp at h1 h2; linarith
      · ext j <;> (fin_cases j; simp [RectCell.faceLo_apply, RectCell.faceHi_apply])
/-- Cell `2` (the coarse right-half cell `(1/2, 1) × (0, 1)`) is an interface cell of
  `twoBlockNonMatchingMesh`. -/
theorem twoBlockNonMatchingMesh_isInterfaceCell_coarse :
    twoBlockNonMatchingMesh.isInterfaceCell (2 : Fin 3) := by
  refine ⟨0, false, ?_⟩; change 1 < Fintype.card (Fin 2); norm_num
/-- Cells `0` and `1` (the fine left-half cells) are not interface cells of
  `twoBlockNonMatchingMesh`. -/
theorem twoBlockNonMatchingMesh_not_isInterfaceCell_fine (T : Fin 3) (hT : T ≠ 2) :
    ¬ twoBlockNonMatchingMesh.isInterfaceCell T := by
  rintro ⟨i, s, hcard⟩
  fin_cases T
  · fin_cases i <;> cases s <;> (change 1 < Fintype.card Unit at hcard; simp at hcard)
  · fin_cases i <;> cases s <;> (change 1 < Fintype.card Unit at hcard; simp at hcard)
  · exact hT rfl
/-- The interface strip of `twoBlockNonMatchingMesh` has exact Lebesgue measure `1 / 2`. -/
theorem twoBlockNonMatchingMesh_interfaceStripMeasure :
    twoBlockNonMatchingMesh.interfaceStripMeasure = 1 / 2 := by
  classical
  rw [EnhancedMesh.interfaceStripMeasure_def]
  let two : twoBlockNonMatchingMesh.Elem := (2 : Fin 3)
  have hfilt : Finset.univ.filter twoBlockNonMatchingMesh.isInterfaceCell = {two} := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by_contra fun hne ↦ twoBlockNonMatchingMesh_not_isInterfaceCell_fine T hne h,
      fun h ↦ h ▸ twoBlockNonMatchingMesh_isInterfaceCell_coarse⟩
  rw [hfilt, Finset.sum_singleton]
  simp [two, twoBlockNonMatchingMesh, RectCell.measure_def, RectCell.side_def, Fin.prod_univ_two]
  norm_num
end Witness
end PaperLib.FiniteElement
