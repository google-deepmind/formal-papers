module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.CartesianPPR

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cell Super-Patches and Sobolev Boundedness of Cartesian Gradient Recovery

Establishes the cell super-patch geometry `Ω_{Q_α}`, `3^d` finite-overlap property, scale-invariant
local nodal-to-gradient supremum bounds, local cell-to-super-patch `L^2`–`H^1` stability, and
global `L^2`–`H^1` boundedness of the Cartesian Polynomial-Preserving Recovery (`PPR`) operator on
aspect-ratio-bounded `d`-dimensional hyperrectangle meshes under standard Lean axioms.

## Main declarations

* Cell super-patches & overlap: `FiniteElement.cellSuperPatchStart1D`,
  `FiniteElement.cellSuperPatchWidth1D`, `FiniteElement.cellSuperPatchLower`,
  `FiniteElement.cellSuperPatchUpper`, `FiniteElement.cellSuperPatch`,
  `FiniteElement.meshCell_le_cellSuperPatch`, `FiniteElement.cellSuperPatch_le`,
  `FiniteElement.cartesianPatchNode_mem_closure_cellSuperPatch`,
  `FiniteElement.cartesianPPR_cell_congr`, `FiniteElement.cellSuperPatch_overlap_card_le`.
* Local & global boundedness: `FiniteElement.exists_cartesianPPR_local_nodal_sup_const`,
  `FiniteElement.exists_cartesianPPR_local_bounded_const`,
  `FiniteElement.exists_cartesianPPR_bounded_const`.
* Witnesses: `FiniteElement.exists_cellSuperPatch_bounded_witness`,
  `FiniteElement.exists_cellSuperPatch_boundary_witness`.

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Polynomial

namespace FiniteElement

/-! ### 1. Cell Super-Patches `Ω_{Q_α}` & Overlap Bounds -/

section SuperPatches

/-- Univariate starting cell index of the super-patch enclosing all vertex patches of cell `e`. -/
def cellSuperPatchStart1D (M e : ℕ) : ℕ :=
  if e = 0 then 0 else if e + 1 = M then M - 2 else e - 1

theorem cellSuperPatchStart1D_def (M e : ℕ) :
    cellSuperPatchStart1D M e = if e = 0 then 0 else if e + 1 = M then M - 2 else e - 1 := by rfl

/-- Univariate cell count (`2` at boundary cells, `3` at interior cells) of cell `e`'s super-patch.
-/
def cellSuperPatchWidth1D (M e : ℕ) : ℕ := if e = 0 ∨ e + 1 = M then 2 else 3

theorem cellSuperPatchWidth1D_def (M e : ℕ) :
    cellSuperPatchWidth1D M e = if e = 0 ∨ e + 1 = M then 2 else 3 := by rfl

/-- Every univariate super-patch spans at least `2` coarse cells. -/
theorem two_le_cellSuperPatchWidth1D (M e : ℕ) : 2 ≤ cellSuperPatchWidth1D M e := by
  rw [cellSuperPatchWidth1D_def]; split_ifs <;> omega

/-- Every univariate super-patch spans at most `3` coarse cells. -/
theorem cellSuperPatchWidth1D_le_three (M e : ℕ) : cellSuperPatchWidth1D M e ≤ 3 := by
  rw [cellSuperPatchWidth1D_def]; split_ifs <;> omega

/-- For `2 ≤ M` and `e < M`, the univariate super-patch fits inside `[0, M]`. -/
theorem cellSuperPatchStart1D_add_width_le {M e : ℕ} (hM2 : 2 ≤ M) (he : e < M) :
    cellSuperPatchStart1D M e + cellSuperPatchWidth1D M e ≤ M := by
  rw [cellSuperPatchStart1D_def, cellSuperPatchWidth1D_def]; split_ifs <;> omega

/-- Every cell `e` lies at or to the right of `cellSuperPatchStart1D M e`. -/
theorem cellSuperPatchStart1D_le (M e : ℕ) : cellSuperPatchStart1D M e ≤ e := by
  rw [cellSuperPatchStart1D_def]; split_ifs <;> omega

/-- Every cell `e` satisfies `e + 1 ≤ cellSuperPatchStart1D M e + cellSuperPatchWidth1D M e`. -/
theorem succ_le_cellSuperPatchEnd1D (M e : ℕ) :
    e + 1 ≤ cellSuperPatchStart1D M e + cellSuperPatchWidth1D M e := by
  rw [cellSuperPatchStart1D_def, cellSuperPatchWidth1D_def]; split_ifs <;> omega

private theorem patchCellStart1D_le_cell {M e v : ℕ} (he : e < M) (hv : e ≤ v ∧ v ≤ e + 1) :
    patchCellStart1D M v ≤ e := by rw [patchCellStart1D_def]; split_ifs <;> omega

private theorem cell_succ_le_patchCellEnd1D {M e v : ℕ} (hM2 : 2 ≤ M) (he : e < M)
    (hv : e ≤ v ∧ v ≤ e + 1) : e + 1 ≤ patchCellStart1D M v + 2 := by
  rw [patchCellStart1D_def]; split_ifs <;> omega

private theorem cellSuperPatchStart1D_le_patchCellStart1D {M e v : ℕ} (hM2 : 2 ≤ M) (he : e < M)
    (hv : e ≤ v ∧ v ≤ e + 1) : cellSuperPatchStart1D M e ≤ patchCellStart1D M v := by
  rw [patchCellStart1D_def, cellSuperPatchStart1D_def]; split_ifs <;> omega

private theorem patchCellEnd1D_le_cellSuperPatchEnd1D {M e v : ℕ} (hM2 : 2 ≤ M) (he : e < M)
    (hv : e ≤ v ∧ v ≤ e + 1) :
    patchCellStart1D M v + 2 ≤ cellSuperPatchStart1D M e + cellSuperPatchWidth1D M e := by
  rw [patchCellStart1D_def, cellSuperPatchStart1D_def, cellSuperPatchWidth1D_def]
  split_ifs <;> omega

/-- Lower-corner coordinate vector of the cell super-patch `Ω_{Q_α}`. -/
def cellSuperPatchLower {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) : Fin d → ℝ :=
  fun k ↦ a k + ((cellSuperPatchStart1D (M k) (α k).val : ℝ) / (M k : ℝ)) * (b k - a k)

theorem cellSuperPatchLower_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) (k : Fin d) :
    cellSuperPatchLower a b M α k =
      a k + ((cellSuperPatchStart1D (M k) (α k).val : ℝ) / (M k : ℝ)) * (b k - a k) := by rfl

/-- Upper-corner coordinate vector of the cell super-patch `Ω_{Q_α}`. -/
def cellSuperPatchUpper {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) : Fin d → ℝ :=
  fun k ↦ a k + (((cellSuperPatchStart1D (M k) (α k).val +
    cellSuperPatchWidth1D (M k) (α k).val : ℕ) : ℝ) / (M k : ℝ)) * (b k - a k)

theorem cellSuperPatchUpper_apply {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) (k : Fin d) :
    cellSuperPatchUpper a b M α k =
      a k + (((cellSuperPatchStart1D (M k) (α k).val +
        cellSuperPatchWidth1D (M k) (α k).val : ℕ) : ℝ) / (M k : ℝ)) * (b k - a k) := by rfl

@[simp, grind =]
theorem cellSuperPatchUpper_sub_cellSuperPatchLower {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) (k : Fin d) :
    cellSuperPatchUpper a b M α k - cellSuperPatchLower a b M α k =
      (cellSuperPatchWidth1D (M k) (α k).val : ℝ) * ((b k - a k) / (M k : ℝ)) := by
  rw [cellSuperPatchUpper_apply, cellSuperPatchLower_apply, Nat.cast_add]; ring

private theorem cellSuperPatchLower_lt_upper {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (α : CartesianCellIdx M) (k : Fin d) :
    cellSuperPatchLower a b M α k < cellSuperPatchUpper a b M α k := by
  rw [← sub_pos, cellSuperPatchUpper_sub_cellSuperPatchLower]
  have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (α k).isLt)
  have hw : (0 : ℝ) < cellSuperPatchWidth1D (M k) (α k).val :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by omega) (two_le_cellSuperPatchWidth1D _ _))
  exact mul_pos hw (div_pos (sub_pos.mpr (hab k)) hMk)

/-- Open hyperrectangle super-patch `Ω_{Q_α}` enclosing `Q_α` and all `2^d` corner vertex patches.
-/
def cellSuperPatch {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (cellSuperPatchLower a b M α) (cellSuperPatchUpper a b M α)

theorem cellSuperPatch_def {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (α : CartesianCellIdx M) :
    cellSuperPatch a b M α =
      openBox (cellSuperPatchLower a b M α) (cellSuperPatchUpper a b M α) := by rfl

private theorem meshCell_le_cellSuperPatch_iff_index {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (α β : CartesianCellIdx M) :
    meshCell a b M β ≤ cellSuperPatch a b M α ↔
      ∀ k, cellSuperPatchStart1D (M k) (α k).val ≤ (β k).val ∧
        (β k).val + 1 ≤
          cellSuperPatchStart1D (M k) (α k).val + cellSuperPatchWidth1D (M k) (α k).val := by
  refine ⟨fun hle k ↦ ?_, fun hidx x hx ↦ ?_⟩
  · let xβ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ (cellLower a b M β i + cellUpper a b M β i) / 2)
    have hxβ : xβ ∈ meshCell a b M β := mem_meshCell_iff.mpr fun i ↦ by
      have hlt := strictMono_coarseKnot1D (hab i) (M i) (β i).castSucc_lt_succ
      rw [← cellLower_apply, ← cellUpper_apply] at hlt
      have hxβ_i : xβ i = (cellLower a b M β i + cellUpper a b M β i) / 2 := rfl
      rw [hxβ_i]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2⟩ := (mem_openBox_iff.mp (by simpa only [cellSuperPatch_def] using hle hxβ)) k
    have hxβ_k : xβ k = (cellLower a b M β k + cellUpper a b M β k) / 2 := rfl
    rw [hxβ_k] at h1 h2
    rw [cellSuperPatchLower_apply, cellLower_apply, cellUpper_apply,
      coarseKnot1D_apply, coarseKnot1D_apply, Fin.val_castSucc, Fin.val_succ] at h1
    rw [cellSuperPatchUpper_apply, cellLower_apply, cellUpper_apply,
      coarseKnot1D_apply, coarseKnot1D_apply, Fin.val_castSucc, Fin.val_succ] at h2
    have hstep : 0 < (b k - a k) / (M k : ℝ) :=
      div_pos (sub_pos.mpr (hab k)) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (β k).isLt))
    have h1' : (cellSuperPatchStart1D (M k) (α k).val : ℝ) < ((β k).val : ℝ) + 1 / 2 :=
      by_contra fun hc ↦ by
        have hmul := mul_le_mul_of_nonneg_right (not_lt.mp hc) hstep.le
        push_cast at h1; ring_nf at h1 hmul; linarith
    have h2' : ((β k).val : ℝ) + 1 / 2 < ((cellSuperPatchStart1D (M k) (α k).val +
        cellSuperPatchWidth1D (M k) (α k).val : ℕ) : ℝ) :=
      by_contra fun hc ↦ by
        have hmul := mul_le_mul_of_nonneg_right (not_lt.mp hc) hstep.le
        push_cast at h2 hmul; ring_nf at h2 hmul; linarith
    exact ⟨by_contra fun hc ↦ by
        have := Nat.cast_le (α := ℝ).mpr (Nat.lt_of_not_ge hc); push_cast at this; linarith,
      by_contra fun hc ↦ by
        have := Nat.cast_le (α := ℝ).mpr (Nat.le_of_lt_succ (Nat.lt_of_not_ge hc)); linarith⟩
  · rw [mem_meshCell_iff] at hx; rw [cellSuperPatch_def, mem_openBox_iff]; intro k
    have hba := (sub_pos.mpr (hab k)).le
    have hMk := (Nat.cast_pos (α := ℝ).mpr (Nat.zero_lt_of_lt (β k).isLt)).le
    refine ⟨(add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hidx k).1) hMk) hba) _).trans_lt ?_,
      (hx k).2.trans_le ?_⟩
    · simpa only [cellLower_apply, coarseKnot1D_apply, Fin.val_castSucc] using (hx k).1
    · rw [cellSuperPatchUpper_apply, cellUpper_apply, coarseKnot1D_apply, Fin.val_succ]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hidx k).2) hMk) hba) _

/-- Every mesh cell `meshCell a b M α` is contained in its super-patch `cellSuperPatch a b M α`. -/
theorem meshCell_le_cellSuperPatch {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (α : CartesianCellIdx M) :
    meshCell a b M α ≤ cellSuperPatch a b M α :=
  (meshCell_le_cellSuperPatch_iff_index hab α α).mpr fun k ↦
    ⟨cellSuperPatchStart1D_le (M k) (α k).val, succ_le_cellSuperPatchEnd1D (M k) (α k).val⟩

/-- Every super-patch `cellSuperPatch a b M α` (`2 ≤ M k`) is contained in `openBox a b`. -/
theorem cellSuperPatch_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (α : CartesianCellIdx M) :
    cellSuperPatch a b M α ≤ openBox a b := fun x hx ↦ by
  rw [cellSuperPatch_def, mem_openBox_iff] at hx; rw [mem_openBox_iff]; intro k
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (by have := hM2 k; omega)
  have hle := (div_le_one hMk).mpr
    (Nat.cast_le.mpr (cellSuperPatchStart1D_add_width_le (hM2 k) (α k).isLt))
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hMk.le)
    hba.le)).trans_lt (hx k).1, (hx k).2.trans_le (by
      rw [cellSuperPatchUpper_apply]; nlinarith [mul_le_mul_of_nonneg_right hle hba.le])⟩

/-- For every corner vertex `v` of cell `α`, all sample nodes `cartesianPatchNode a b M r hM2 v s`
lie in `closure (cellSuperPatch a b M α)`. -/
theorem cartesianPatchNode_mem_closure_cellSuperPatch {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {r : ℕ} (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (α : CartesianCellIdx M) {v : CartesianVertexIdx M}
    (hv : ∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1) (s : CartesianPatchNodeIdx d r) :
    cartesianPatchNode a b M r hM2 v s ∈
      closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [cellSuperPatch_def, closure_openBox (cellSuperPatchLower_lt_upper hab α)]; intro k
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (by have := hM2 k; omega)
  have hrM : (0 : ℝ) < (r * M k : ℕ) := by push_cast; exact mul_pos (Nat.cast_pos.mpr hr) hMk
  rw [cartesianPatchNode_apply, uniformNode1D_apply, val_cartesianPatchNodeIdx_apply,
    cellSuperPatchLower_apply, cellSuperPatchUpper_apply]
  have hdiv1 : (cellSuperPatchStart1D (M k) (α k).val : ℝ) / (M k : ℝ) ≤
      ((r * patchCellStart1D (M k) (v k).val + (s k).val : ℕ) : ℝ) / ((r * M k : ℕ) : ℝ) :=
    (div_le_div_iff₀ hMk hrM).mpr (by
      have h1 : r * cellSuperPatchStart1D (M k) (α k).val ≤
          r * patchCellStart1D (M k) (v k).val + (s k).val := by
        have := cellSuperPatchStart1D_le_patchCellStart1D (hM2 k) (α k).isLt (hv k); nlinarith
      have hc := Nat.cast_le (α := ℝ).mpr h1; push_cast at hc ⊢; nlinarith)
  have hdiv2 : ((r * patchCellStart1D (M k) (v k).val + (s k).val : ℕ) : ℝ) / ((r * M k : ℕ) : ℝ) ≤
      ((cellSuperPatchStart1D (M k) (α k).val + cellSuperPatchWidth1D (M k) (α k).val : ℕ) : ℝ) /
        (M k : ℝ) :=
    (div_le_div_iff₀ hrM hMk).mpr (by
      have h2 : r * patchCellStart1D (M k) (v k).val + (s k).val ≤
          r * (cellSuperPatchStart1D (M k) (α k).val + cellSuperPatchWidth1D (M k) (α k).val) := by
        have := patchCellEnd1D_le_cellSuperPatchEnd1D (hM2 k) (α k).isLt (hv k)
        nlinarith [(s k).isLt]
      have hc := Nat.cast_le (α := ℝ).mpr h2; push_cast at hc ⊢; nlinarith)
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hdiv1 hba.le],
    by nlinarith [mul_le_mul_of_nonneg_right hdiv2 hba.le]⟩

private theorem cell_node_of_tensorLagrangeBasis_ne_zero {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} {r : ℕ} (hab : ∀ k, a k < b k) (hM1 : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    {α : CartesianCellIdx M} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))))
    {ν : CartesianNodeIdx M r} (hν : tensorLagrangeBasis a b M r ν x ≠ 0) :
    ∀ k, r * (α k).val ≤ (ν k).val ∧ (ν k).val ≤ r * ((α k).val + 1) := by
  have hlt : ∀ k, cellLower a b M α k < cellUpper a b M α k := fun k ↦ by
    rw [cellLower_apply, cellUpper_apply]
    exact strictMono_coarseKnot1D (hab k) (M k) (α k).castSucc_lt_succ
  rw [meshCell_def, closure_openBox hlt] at hx
  intro k; by_contra hnot; apply hν; rw [tensorLagrangeBasis_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have hxk := hx k; rw [cellLower_apply, cellUpper_apply] at hxk
  rw [globalLagrange1D_eq_cellLagrangePoly1D (hab k) (hM1 k) hr (α k) (ν k) hxk,
    eval_cellLagrangePoly1D, dite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Cell-level locality of `cartesianPPR` on `closure (meshCell a b M α)`. -/
theorem cartesianPPR_cell_congr {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (α : CartesianCellIdx M) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))))
    (hu : ∀ v : CartesianVertexIdx M, (∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1) →
      ∀ s : CartesianPatchNodeIdx d r,
        u₁ (cartesianPatchNode a b M r hM2 v s) = u₂ (cartesianPatchNode a b M r hM2 v s)) :
    cartesianPPR a b M r hab hM2 hr u₁ x = cartesianPPR a b M r hab hM2 hr u₂ x :=
  cartesianPPR_congr hab hM2 hr fun _ hφ v hw s ↦
    hu v (cell_corner_of_pprVertexWeight_ne_zero hr
      (cell_node_of_tensorLagrangeBasis_ne_zero hab (fun k ↦ by have := hM2 k; omega) hr hx hφ) hw)
      s

/-- Bounded overlap of cell super-patches: any finite family `S` of cell indices `α` whose
super-patches contain `meshCell a b M β` has cardinality at most `3 ^ d`. -/
theorem cellSuperPatch_overlap_card_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (β : CartesianCellIdx M)
    (S : Finset (CartesianCellIdx M))
    (hS : ∀ α ∈ S, meshCell a b M β ≤ cellSuperPatch a b M α) : S.card ≤ 3 ^ d := by
  have hindex : ∀ α ∈ S, ∀ k : Fin d, (β k).val ≤ (α k).val + 1 ∧ (α k).val ≤ (β k).val + 1 :=
    fun α hα k ↦ by
      obtain ⟨hn1, hn2⟩ := (meshCell_le_cellSuperPatch_iff_index hab α β).mp (hS α hα) k
      have := hM2 k; have := (α k).isLt; have := (β k).isLt
      rw [cellSuperPatchStart1D_def] at hn1
      rw [cellSuperPatchStart1D_def, cellSuperPatchWidth1D_def] at hn2
      split_ifs at hn1 hn2 <;> omega
  let f : CartesianCellIdx M → (Fin d → Fin 3) := fun α k ↦
    ⟨min 2 ((α k).val + 1 - (β k).val), by omega⟩
  refine (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _)
    fun α₁ hα₁ α₂ hα₂ heq ↦ funext fun k ↦ Fin.ext ?_).trans_eq (by simp)
  have hval := congrArg Fin.val (congr_fun heq k); dsimp only [f] at hval
  have := hindex α₁ hα₁ k; have := hindex α₂ hα₂ k; omega

end SuperPatches

/-! ### 2. Local Nodal Supremum, Local `H^1`, and Global `L^2`–`H^1` Boundedness -/

section Boundedness

private def refPatchNode (d r : ℕ) (s : CartesianPatchNodeIdx d r) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ ((s k).val : ℝ) / (r : ℝ))

private theorem isNodallyInjective_refPatchNode {d r : ℕ} (hr : 1 ≤ r) :
    IsNodallyInjective (coordPolySubmodule (fun _ : Fin d ↦ r + 1)) (refPatchNode d r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  refine isNodallyInjective_coordPolySubmodule_of_product (m := fun _ ↦ 2 * r + 1)
    (p := fun _ ↦ r + 1) (t := fun _ (j : Fin (2 * r + 1)) ↦ (j.val : ℝ) / (r : ℝ))
    (fun _ ↦ by omega) fun _ j₁ j₂ hj ↦ Fin.ext (Nat.cast_injective (R := ℝ) ?_)
  have := congrArg (· * (r : ℝ)) hj; dsimp only at this
  rwa [div_mul_cancel₀ _ hr_pos.ne', div_mul_cancel₀ _ hr_pos.ne'] at this

private theorem gradient_apply_coord {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∇ f x) k = fderiv ℝ f x (WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)) := by
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := ek)
  rw [PiLp.inner_apply, Finset.sum_eq_single k (fun i _ hik ↦ by simp [ek, hik])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)] at h
  simpa [ek] using h

private theorem gradient_finset_sum {d : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (q : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hq : ∀ s ∈ S, Differentiable ℝ (q s))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ ∑ s ∈ S, w s * q s y) x = ∑ s ∈ S, w s • ∇ (q s) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s₀ S hs₀ ih =>
    have hd₀ := ((hq s₀ (Finset.mem_insert_self s₀ S)) x).const_mul (w s₀)
    have hdS :=
      (Differentiable.fun_sum fun s hs ↦ (hq s (Finset.mem_insert_of_mem hs)).const_mul (w s)) x
    rw [show (fun y ↦ ∑ s ∈ insert s₀ S, w s * q s y) =
        (fun y ↦ w s₀ * q s₀ y) + (fun y ↦ ∑ s ∈ S, w s * q s y) from by
      ext y; simp [Finset.sum_insert hs₀]]
    ext k
    have h0_coord : fderiv ℝ (fun y ↦ w s₀ * q s₀ y) x
        (WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)) = w s₀ * (∇ (q s₀) x) k := by
      rw [show (fun y ↦ w s₀ * q s₀ y) = w s₀ • q s₀ from rfl,
        fderiv_const_smul ((hq s₀ (Finset.mem_insert_self s₀ S)) x),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← gradient_apply_coord]
    rw [gradient_apply_coord, fderiv_add hd₀ hdS, FunLike.coe_add, Pi.add_apply, h0_coord,
      ← gradient_apply_coord (fun y ↦ ∑ s ∈ S, w s * q s y) x k,
      ih (fun s hs ↦ hq s (Finset.mem_insert_of_mem hs)), Finset.sum_insert hs₀,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem exists_refPatch_dlspa_grad_bound (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_ref > 0, ∀ (w : CartesianPatchNodeIdx d r → ℝ) {B : ℝ}, 0 ≤ B → (∀ s, |w s| ≤ B) →
      ∀ xhat ∈ closure (openBox (0 : Fin d → ℝ) (fun _ ↦ (2 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin d))),
        ‖∇ (dlspaProj (coordPolySubmodule (fun _ : Fin d ↦ r + 1))
          (refPatchNode d r) (isNodallyInjective_refPatchNode hr) w).val xhat‖ ≤ C_ref * B := by
  let proj := dlspaProj (coordPolySubmodule (fun _ : Fin d ↦ r + 1))
    (refPatchNode d r) (isNodallyInjective_refPatchNode hr)
  let K := closure (openBox (0 : Fin d → ℝ) (fun _ ↦ (2 : ℝ)) : Set (EuclideanSpace ℝ (Fin d)))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := by
    dsimp only [K]
    rw [closure_openBox (a := (0 : Fin d → ℝ)) (b := fun _ ↦ (2 : ℝ))
      (fun _ ↦ (by norm_num : (0 : ℝ) < 2))]
    exact fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hmax : ∀ s : CartesianPatchNodeIdx d r,
      ∃ Ms : ℝ, 0 ≤ Ms ∧ ∀ xhat ∈ K, ‖∇ (proj (Pi.single s 1)).val xhat‖ ≤ Ms := fun s ↦ by
    have hcont : Continuous (∇ (proj (Pi.single s 1)).val) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((contDiff_of_mem_coordPolySubmodule (proj (Pi.single s 1)).property).continuous_fderiv
            (by simp))
    obtain ⟨y₀, _, hy₀⟩ := (isBounded_openBox _ _).isCompact_closure.exists_isMaxOn
      ⟨0, h0_mem⟩ hcont.norm.continuousOn
    exact ⟨‖∇ (proj (Pi.single s 1)).val y₀‖, norm_nonneg _, fun xhat hx ↦ hy₀ hx⟩
  choose Ms hMs_nn hMs using hmax
  refine ⟨(∑ s : CartesianPatchNodeIdx d r, Ms s) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun s _ ↦ hMs_nn s) zero_lt_one,
    fun w {B} hB hw xhat hxhat ↦ ?_⟩
  rw [show (proj w).val = fun y ↦ ∑ s, w s * (proj (Pi.single s 1)).val y from by
      conv_lhs => rw [show w = ∑ s, w s • Pi.single s (1 : ℝ) from by
        ext t; simp [Pi.single_apply], map_sum]
      ext y; simp [map_smul],
    gradient_finset_sum Finset.univ w (fun s ↦ (proj (Pi.single s 1)).val)
      (fun s _ ↦ (contDiff_of_mem_coordPolySubmodule (proj (Pi.single s 1)).property).differentiable
        (by simp)) xhat]
  calc ‖∑ s, w s • ∇ (proj (Pi.single s 1)).val xhat‖
      ≤ ∑ s, ‖w s • ∇ (proj (Pi.single s 1)).val xhat‖ := norm_sum_le _ _
    _ ≤ ∑ s, B * Ms s := Finset.sum_le_sum fun s _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hw s) (hMs s xhat hxhat) (norm_nonneg _) hB
    _ = B * ∑ s, Ms s := (Finset.mul_sum _ _ _).symm
    _ ≤ ((∑ s, Ms s) + 1) * B := by nlinarith

private def coordPolyBoxEquiv {d : ℕ} (q_deg : Fin d → ℕ) {p₀ p₁ : Fin d → ℝ}
    (hp : ∀ k, p₀ k < p₁ k) : coordPolySubmodule q_deg ≃ₗ[ℝ] coordPolySubmodule q_deg where
  toFun q := ⟨fun x ↦ q.val (boxAffineMap p₀ p₁ x),
    comp_boxAffineMap_mem_coordPolySubmodule p₀ p₁ q.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨fun y ↦ q.val (boxAffineMapInv hp y), by
    rw [show (fun y ↦ q.val (boxAffineMapInv hp y)) = fun y ↦ q.val (WithLp.toLp 2
      (fun k ↦ (-(p₁ k - p₀ k)⁻¹ * p₀ k) + (p₁ k - p₀ k)⁻¹ * y k)) from
      funext fun y ↦ congrArg q.val (by ext k; rw [boxAffineMapInv_apply]; ring)]
    exact comp_axisAffine_mem_coordPolySubmodule _ _ q.property⟩
  left_inv q := Subtype.ext (funext fun x ↦ congrArg q.val (boxAffineMap_comp_boxAffineMapInv hp x))
  right_inv q := Subtype.ext (funext fun y ↦ congrArg q.val
      (boxAffineMapInv_comp_boxAffineMap hp y))

private theorem gradient_comp_boxAffineMapInv_coord {d : ℕ} {p₀ p₁ : Fin d → ℝ}
    (hp : ∀ k, p₀ k < p₁ k) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (y : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∇ (fun z ↦ f (boxAffineMapInv hp z)) y) k =
      (p₁ k - p₀ k)⁻¹ * (∇ f (boxAffineMapInv hp y)) k := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (boxLinearEquiv hp).symm.toContinuousLinearMap
  have hInv_fderiv : HasFDerivAt (boxAffineMapInv hp) L y := by
    rw [show (boxAffineMapInv hp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun z ↦ L z + (-L (WithLp.toLp 2 p₀)) from by
      ext z i; simp only [L, PiLp.add_apply, PiLp.neg_apply, ContinuousLinearEquiv.coe_coe,
        boxLinearEquiv_symm_apply, boxAffineMapInv_apply]; ring]
    simpa using L.hasFDerivAt.add_const (-L (WithLp.toLp 2 p₀))
  have hcomp := (hf (boxAffineMapInv hp y)).hasFDerivAt.comp y hInv_fderiv
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
  have hLek : L ek = (p₁ k - p₀ k)⁻¹ • ek := by
    ext i; simp only [L, ContinuousLinearEquiv.coe_coe, boxLinearEquiv_symm_apply,
      PiLp.smul_apply, smul_eq_mul, ek]; split_ifs with hik <;> [subst hik; skip] <;> ring
  rw [gradient_apply_coord, show (fun z ↦ f (boxAffineMapInv hp z)) = f ∘ boxAffineMapInv hp from
    rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply, hLek, map_smul, smul_eq_mul,
    ← gradient_apply_coord]

/-- Local nodal-to-gradient sup estimate for `cartesianPPR` on `closure (meshCell a b M α)`. -/
theorem exists_cartesianPPR_local_nodal_sup_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M) (B : ℝ),
        (∀ (v : CartesianVertexIdx M),
          (∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1) →
          ∀ s : CartesianPatchNodeIdx d r, |c (cartesianPatchNodeIdx M r hM2 v s)| ≤ B) →
        ∀ x ∈ closure (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))),
          ‖cartesianPPR a b M r hab hM2 hr (tensorLagrangeFun a b M r c) x‖ ≤
            C * (cartesianMeshSize a b M)⁻¹ * B := by
  obtain ⟨C_ref, hC_ref, href⟩ := exists_refPatch_dlspa_grad_bound d hr
  refine ⟨C_ref * γ * (refLebesgueConst r) ^ d, mul_pos (mul_pos hC_ref
      (lt_of_lt_of_le zero_lt_one hγ1)) (pow_pos (refLebesgueConst_pos r) d),
    fun a b M hab hM2 hγ c α B hc x hx ↦ ?_⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  have hh_pos : 0 < cartesianMeshSize a b M := cartesianMeshSize_pos hd hab hM1
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hc (fun k ↦ (α k).castSucc) (fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩) (fun _ ↦ 0))
  have hH_inv : ∀ k, ((b k - a k) / (M k : ℝ))⁻¹ ≤ γ * (cartesianMeshSize a b M)⁻¹ := fun k ↦ by
    have hγ' := hasBoundedAspectRatio_iff.mp hγ; rw [← cartesianMeshSize_def] at hγ'
    have hHk_pos : 0 < (b k - a k) / (M k : ℝ) := by simpa using hγ'.2.1 k
    have hle : cartesianMeshSize a b M ≤ γ * ((b k - a k) / (M k : ℝ)) := by simpa using hγ'.2.2 k
    rw [inv_le_iff_one_le_mul₀ hHk_pos, ← inv_mul_cancel₀ hh_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh_pos.le)]
  let uh := tensorLagrangeFun a b M r c
  let P := coordPolySubmodule (fun _ : Fin d ↦ r + 1)
  let M_grad := C_ref * γ * (cartesianMeshSize a b M)⁻¹ * B
  have hv_bound : ∀ (ν : CartesianNodeIdx M r),
      (∀ k, r * (α k).val ≤ (ν k).val ∧ (ν k).val ≤ r * ((α k).val + 1)) →
      ∀ (v : CartesianVertexIdx M), (∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1) →
        ‖∇ (pprVertexFit (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
          (isNodallyInjective_cartesianPatchNode hab hM2 hr) uh v).val
            (cartesianNode a b M r ν)‖ ≤ M_grad := fun ν hν v hv ↦ by
    let H : Fin d → ℝ := fun k ↦ (b k - a k) / (M k : ℝ)
    let p₀ : Fin d → ℝ := fun k ↦ a k + (patchCellStart1D (M k) (v k).val : ℝ) * H k
    let p₁ : Fin d → ℝ := fun k ↦ p₀ k + H k
    have hp : ∀ k, p₀ k < p₁ k := fun k ↦ by
      have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (show 0 < M k by have := hM2 k; omega)
      dsimp [p₁, H]; linarith [div_pos (sub_pos.mpr (hab k)) hMk]
    have hpatch_eq : cartesianPatchNode a b M r hM2 v = boxAffineMap p₀ p₁ ∘ refPatchNode d r := by
      funext s; ext k
      have hMk : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (show M k ≠ 0 by have := hM2 k; omega)
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Function.comp_apply, boxAffineMap_apply, cartesianPatchNode_apply, uniformNode1D_apply,
        val_cartesianPatchNodeIdx_apply]
      change _ = p₀ k + (p₁ k - p₀ k) * (((s k).val : ℝ) / (r : ℝ))
      dsimp only [p₀, p₁, H]; push_cast; field_simp [hMk, hr0]; ring
    let wv : CartesianPatchNodeIdx d r → ℝ := fun s ↦ uh (cartesianPatchNode a b M r hM2 v s)
    let p_ref := dlspaProj P (refPatchNode d r) (isNodallyInjective_refPatchNode hr) wv
    have hfit_eq : (pprVertexFit (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
        (isNodallyInjective_cartesianPatchNode hab hM2 hr) uh v).val =
        fun z ↦ p_ref.val (boxAffineMapInv hp z) := by
      ext z; rw [pprVertexFit_apply]
      have hinj' : IsNodallyInjective P (boxAffineMap p₀ p₁ ∘ refPatchNode d r) :=
        hpatch_eq ▸ isNodallyInjective_cartesianPatchNode hab hM2 hr v
      have hcongr : dlspaProj P (cartesianPatchNode a b M r hM2 v)
          (isNodallyInjective_cartesianPatchNode hab hM2 hr v) wv =
          dlspaProj P (boxAffineMap p₀ p₁ ∘ refPatchNode d r) hinj' wv := by
        have hy := hpatch_eq; revert hinj'; rw [← hy]; intro _; rfl
      have hcov := dlspaProj_comp_space P (refPatchNode d r) (isNodallyInjective_refPatchNode hr)
        (coordPolyBoxEquiv (fun _ ↦ r + 1) hp) (fun _ _ ↦ rfl) hinj' wv (boxAffineMapInv hp z)
      rw [boxAffineMap_comp_boxAffineMapInv hp z] at hcov; rw [hcongr, hcov]
    let zν := cartesianNode a b M r ν; let xhat := boxAffineMapInv hp zν
    have hxhat_mem : xhat ∈ closure (openBox (0 : Fin d → ℝ) (fun _ ↦ (2 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin d))) := by
      rw [closure_openBox (a := (0 : Fin d → ℝ)) (b := fun _ ↦ (2 : ℝ))
        (fun _ ↦ (by norm_num : (0 : ℝ) < 2))]; intro k
      have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (show 0 < M k by have := hM2 k; omega)
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hba_pos : 0 < b k - a k := sub_pos.mpr (hab k)
      have hxhat_k : xhat k =
          (((ν k).val : ℝ) - (r : ℝ) * (patchCellStart1D (M k) (v k).val : ℝ)) / (r : ℝ) := by
        dsimp only [xhat, zν, p₀, p₁, H]
        rw [boxAffineMapInv_apply, cartesianNode_apply, uniformNode1D_apply,
          show ((r * M k : ℕ) : ℝ) = (r : ℝ) * (M k : ℝ) by push_cast; ring,
          show a k + (patchCellStart1D (M k) (v k).val : ℝ) * ((b k - a k) / (M k : ℝ)) +
            (b k - a k) / (M k : ℝ) - (a k + (patchCellStart1D (M k) (v k).val : ℝ) *
            ((b k - a k) / (M k : ℝ))) = (b k - a k) / (M k : ℝ) by ring]
        field_simp [hMk.ne', hr_pos.ne', hba_pos.ne']; ring
      rw [hxhat_k]
      have hlo : (r : ℝ) * (patchCellStart1D (M k) (v k).val : ℝ) ≤ ((ν k).val : ℝ) := by
        exact_mod_cast (show r * patchCellStart1D (M k) (v k).val ≤ (ν k).val by
          have := patchCellStart1D_le_cell (α k).isLt (hv k); nlinarith [(hν k).1])
      have hhi : ((ν k).val : ℝ) ≤ (r : ℝ) * ((patchCellStart1D (M k) (v k).val : ℝ) + 2) := by
        exact_mod_cast (show (ν k).val ≤ r * (patchCellStart1D (M k) (v k).val + 2) by
          have := cell_succ_le_patchCellEnd1D (hM2 k) (α k).isLt (hv k); nlinarith [(hν k).2])
      exact ⟨div_nonneg (by linarith) hr_pos.le, (div_le_iff₀ hr_pos).mpr (by linarith)⟩
    have href_bound := href wv hB (fun s ↦ by
      dsimp [wv, uh]; rw [cartesianPatchNode_def, tensorLagrangeFun_cartesianNode hab hM1 hr]
      exact hc v hv s) xhat hxhat_mem
    have hdiff_p := (contDiff_of_mem_coordPolySubmodule p_ref.property).differentiable (by simp)
    have hsq : ‖∇ (pprVertexFit (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
        (isNodallyInjective_cartesianPatchNode hab hM2 hr) uh v).val zν‖ ^ 2 ≤
        (γ * (cartesianMeshSize a b M)⁻¹) ^ 2 * ‖∇ p_ref.val xhat‖ ^ 2 := by
      rw [hfit_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [gradient_comp_boxAffineMapInv_coord hp hdiff_p zν k,
        show p₁ k - p₀ k = H k by dsimp [p₁]; ring, mul_pow]
      have hHk : 0 < H k :=
        div_pos (sub_pos.mpr (hab k)) (Nat.cast_pos.mpr (show 0 < M k by have := hM2 k; omega))
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hHk.le) (hH_inv k) 2) (sq_nonneg _)
    have hnorm_le : ‖∇ (pprVertexFit (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
        (isNodallyInjective_cartesianPatchNode hab hM2 hr) uh v).val zν‖ ≤
        γ * (cartesianMeshSize a b M)⁻¹ * ‖∇ p_ref.val xhat‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [mul_pow]; exact hsq)
    exact (hnorm_le.trans (mul_le_mul_of_nonneg_left href_bound (by positivity))).trans_eq
      (by dsimp [M_grad]; ring)
  have hM_grad_nn : 0 ≤ M_grad := by positivity
  have hnod_bound : ∀ ν : CartesianNodeIdx M r, tensorLagrangeBasis a b M r ν x ≠ 0 →
      ‖pprNodalGrad (cartesianNode a b M r) (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
        (isNodallyInjective_cartesianPatchNode hab hM2 hr) (pprVertexWeight M r) uh ν‖ ≤
        M_grad := fun ν hφ ↦ by
    have hν := cell_node_of_tensorLagrangeBasis_ne_zero hab hM1 hr hx hφ
    rw [pprNodalGrad_apply]
    calc ‖∑ v, pprVertexWeight M r ν v •
            ∇ (pprVertexFit (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
              (isNodallyInjective_cartesianPatchNode hab hM2 hr) uh v).val
              (cartesianNode a b M r ν)‖
        ≤ ∑ v, ‖pprVertexWeight M r ν v •
            ∇ (pprVertexFit (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
              (isNodallyInjective_cartesianPatchNode hab hM2 hr) uh v).val
              (cartesianNode a b M r ν)‖ := norm_sum_le _ _
      _ ≤ ∑ v, pprVertexWeight M r ν v * M_grad := Finset.sum_le_sum fun v _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pprVertexWeight_nonneg hr ν v)]
          by_cases hw : pprVertexWeight M r ν v = 0
          · simp [hw]
          · exact mul_le_mul_of_nonneg_left
              (hv_bound ν hν v (cell_corner_of_pprVertexWeight_ne_zero hr hν hw))
              (pprVertexWeight_nonneg hr ν v)
      _ = M_grad := by rw [← Finset.sum_mul, sum_pprVertexWeight hr ν, one_mul]
  rw [cartesianPPR_apply, pprRecoveredGrad_apply]
  calc ‖∑ ν, tensorLagrangeBasis a b M r ν x •
          pprNodalGrad (cartesianNode a b M r) (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
            (isNodallyInjective_cartesianPatchNode hab hM2 hr) (pprVertexWeight M r) uh ν‖
      ≤ ∑ ν, ‖tensorLagrangeBasis a b M r ν x •
          pprNodalGrad (cartesianNode a b M r) (fun _ ↦ P) (cartesianPatchNode a b M r hM2)
            (isNodallyInjective_cartesianPatchNode hab hM2 hr) (pprVertexWeight M r) uh ν‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ν, |tensorLagrangeBasis a b M r ν x| * M_grad := Finset.sum_le_sum fun ν _ ↦ by
        by_cases hφ : tensorLagrangeBasis a b M r ν x = 0
        · simp [hφ]
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hnod_bound ν hφ) (abs_nonneg _)
    _ = (∑ ν, |tensorLagrangeBasis a b M r ν x|) * M_grad := (Finset.sum_mul _ _ _).symm
    _ ≤ (refLebesgueConst r) ^ d * M_grad :=
        mul_le_mul_of_nonneg_right (sum_abs_tensorLagrangeBasis_le hab hM1 hr x) hM_grad_nn
    _ = C_ref * γ * (refLebesgueConst r) ^ d * (cartesianMeshSize a b M)⁻¹ * B := by
        dsimp [M_grad]; ring

/-! #### Reference Super-Patch `H^1` Coercivity & Local/Global Boundedness -/

private def refSuperPatchMesh {d : ℕ} (W : Fin d → Bool) : Fin d → ℕ :=
  fun k ↦ if W k then 3 else 2

private lemma one_le_refSuperPatchMesh {d : ℕ} (W : Fin d → Bool) (k : Fin d) :
    1 ≤ refSuperPatchMesh W k := by dsimp [refSuperPatchMesh]; split_ifs <;> omega

private lemma eq_zero_on_open_of_ae_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (U : Opens (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Continuous f) (hae : ∀ᵐ x ∂volume.restrict (U : Set _), f x = 0) :
    ∀ x ∈ U, f x = 0 := fun x hx ↦ by
  by_contra hfx
  have hpos := (U.isOpen.inter (isOpen_compl_singleton.preimage hf)).measure_pos volume
    ⟨x, hx, hfx⟩
  have h0 := ae_iff.mp hae; rw [Measure.restrict_apply' U.isOpen.measurableSet, inter_comm] at h0
  exact hpos.ne' h0

private theorem exists_refSuperPatch_nodal_bound (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_sup > 0, ∀ (W : Fin d → Bool) (c : CartesianNodeIdx (refSuperPatchMesh W) r → ℝ),
      c 0 = 0 → ∀ μ : CartesianNodeIdx (refSuperPatchMesh W) r,
        |c μ| ≤ C_sup * sobolevSeminorm (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ)) 1 1 le_rfl
          (tensorLagrangeToWkp 0 1 (refSuperPatchMesh W) r (fun _ ↦ zero_lt_one)
            (one_le_refSuperPatchMesh W) hr c) := by
  let Q₀ : Opens (EuclideanSpace ℝ (Fin d)) := openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ)
  have h01 : ∀ k : Fin d, (0 : Fin d → ℝ) k < (1 : Fin d → ℝ) k := fun _ ↦ zero_lt_one
  have hW_bound : ∀ W : Fin d → Bool, ∃ C_W : ℝ, 0 ≤ C_W ∧
      ∀ c : CartesianNodeIdx (refSuperPatchMesh W) r → ℝ, c 0 = 0 → ∀ μ,
        |c μ| ≤ C_W * sobolevSeminorm Q₀ 1 1 le_rfl
          (tensorLagrangeToWkp 0 1 (refSuperPatchMesh W) r h01
            (one_le_refSuperPatchMesh W) hr c) := fun W ↦ by
    let MW : Fin d → ℕ := refSuperPatchMesh W
    have hMW1 : ∀ k, 1 ≤ MW k := one_le_refSuperPatchMesh W
    let V₀ := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : CartesianNodeIdx MW r ↦ ℝ) 0)
    let T₀ := (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Q₀) (p := 2) 0).toLinearMap
      |>.comp ((tensorLagrangeToWkp 0 1 MW r h01 hMW1 hr).comp V₀.subtype)
    have hT₀_inj : Function.Injective T₀ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      let u₀ := tensorLagrangeToWkp 0 1 MW r h01 hMW1 hr c.val
      have hgrad0 : TauCeti.Wkp.iteratedGradient 0 u₀ = 0 := by
        rw [← TauCeti.Wkp.iteratedGradientL_apply]; exact hc
      let uh := tensorLagrangeFun 0 1 MW r c.val
      have hlt_cell : ∀ β : CartesianCellIdx MW, ∀ k,
          cellLower 0 1 MW β k < cellUpper 0 1 MW β k := fun β k ↦ by
        rw [cellLower_apply, cellUpper_apply]
        exact strictMono_coarseKnot1D (h01 k) (MW k) (β k).castSucc_lt_succ
      have hcell_const : ∀ (β : CartesianCellIdx MW) {x y : EuclideanSpace ℝ (Fin d)},
          x ∈ closure (meshCell 0 1 MW β : Set _) →
          y ∈ closure (meshCell 0 1 MW β : Set _) → uh x = uh y := fun β {x y} hx hy ↦ by
        let Uβ := meshCell 0 1 MW β
        have hUb : Bornology.IsBounded (Uβ : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [show Uβ = openBox _ _ from meshCell_def 0 1 MW β]; exact isBounded_openBox _ _
        let q := cellCoordPoly 0 1 MW r c.val β
        have hae0 : (TauCeti.Wkp.iteratedGradient 0 u₀ :
            EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume.restrict (Uβ : Set _)] 0 := by
          rw [hgrad0]
          exact ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.mpr (meshCell_le h01 β))
            (Lp.coeFn_zero (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) 0) 2
              (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin d)))))
        have hae1 : ∀ᵐ z ∂volume.restrict (Uβ : Set _),
            TauCeti.Wkp.iteratedGradient 0 (polyToWkp Uβ hUb 1 q) z = 0 := by
          have htr :=
            (TauCeti.Wkp.iteratedGradient_restrictL_ae (meshCell_le h01 β) 0 u₀).trans hae0
          dsimp only [u₀, Uβ] at htr
          rwa [restrictL_tensorLagrangeToWkp_eq_polyToWkp h01 hMW1 hr c.val β] at htr
        have hq_cd := contDiff_of_mem_coordPolySubmodule q.property
        have hae2 := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (polyToWkp Uβ hUb 1 q)
          (hq_cd.of_le (by simp)).contDiffOn (value_polyToWkp_ae Uβ hUb 1 q)
        have hgrad_z := eq_zero_on_open_of_ae_zero Uβ (f := ∇ q.val)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
            (hq_cd.continuous_fderiv (by simp)))
          (by filter_upwards [hae1, hae2] with z hz1 hz2; simpa using hz2.symm.trans hz1)
        have hq_diff := hq_cd.differentiable (by simp)
        have hfdw : ∀ z ∈ (Uβ : Set _), fderivWithin ℝ q.val (Uβ : Set _) z = 0 := fun z hz ↦ by
          rw [fderivWithin_eq_fderiv (Uβ.isOpen.uniqueDiffWithinAt hz) (hq_diff z)]
          ext v; rw [← inner_gradient_left, hgrad_z z hz, inner_zero_left, zero_apply]
        obtain ⟨mβ, hmβ⟩ : (Uβ : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
          rw [show Uβ = openBox _ _ from meshCell_def 0 1 MW β]; exact nonempty_openBox (hlt_cell β)
        have hconv : Convex ℝ (Uβ : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [show Uβ = openBox _ _ from meshCell_def 0 1 MW β]; exact convex_openBox _ _
        have hcl : closure (Uβ : Set _) ⊆ {z | q.val z = q.val mβ} :=
          closure_minimal (fun z hz ↦ Convex.is_const_of_fderivWithin_eq_zero hconv
            hq_diff.differentiableOn hfdw hz hmβ) (isClosed_eq hq_diff.continuous continuous_const)
        dsimp only [uh]
        rw [← cellCoordPoly_eq_tensorLagrangeFun_on_closure h01 hMW1 hr c.val β hx,
          ← cellCoordPoly_eq_tensorLagrangeFun_on_closure h01 hMW1 hr c.val β hy, hcl hx, hcl hy]
      have hcell_mem_lo : ∀ β : CartesianCellIdx MW,
          WithLp.toLp 2 (cellLower 0 1 MW β) ∈ closure (meshCell 0 1 MW β : Set _) := fun β ↦ by
        rw [meshCell_def, closure_openBox (hlt_cell β)]; exact fun k ↦ ⟨le_rfl, (hlt_cell β k).le⟩
      have hcorner0 : ∀ (n : ℕ) (β : CartesianCellIdx MW), ∑ k, (β k).val = n →
          uh (WithLp.toLp 2 (cellLower 0 1 MW β)) = 0 := by
        intro n; induction n with
        | zero =>
          intro β hn
          have hβ0 : β = fun k ↦ ⟨0, hMW1 k⟩ := funext fun k ↦
            Fin.ext ((Finset.sum_eq_zero_iff.mp hn) k (Finset.mem_univ k))
          subst hβ0
          rw [show WithLp.toLp 2 (cellLower 0 1 MW fun k ↦ ⟨0, hMW1 k⟩) =
              cartesianNode 0 1 MW r 0 from by
            ext k; simp [cellLower_apply, coarseKnot1D_apply, cartesianNode_apply,
              uniformNode1D_apply]]
          dsimp [uh]; rw [tensorLagrangeFun_cartesianNode h01 hMW1 hr]; exact c.property
        | succ m ih =>
          intro β hn
          obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, (β k₀).val ≠ 0 := by
            by_contra hall; push Not at hall; simp [hall] at hn
          let β' : CartesianCellIdx MW := Function.update β k₀ ⟨(β k₀).val - 1, by omega⟩
          have hsum' : ∑ k, (β' k).val = m := by
            have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ (β' k).val) (Finset.mem_univ k₀)
            have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ (β k).val) (Finset.mem_univ k₀)
            have h3 : ∑ k ∈ Finset.univ.erase k₀, (β' k).val =
                ∑ k ∈ Finset.univ.erase k₀, (β k).val := Finset.sum_congr rfl fun k hk ↦ by
              simp [β', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            have h4 : (β' k₀).val = (β k₀).val - 1 := by simp [β']
            omega
          have hmem : WithLp.toLp 2 (cellLower 0 1 MW β) ∈
              closure (meshCell 0 1 MW β' : Set _) := by
            rw [meshCell_def, closure_openBox (hlt_cell β')]; intro k
            change cellLower 0 1 MW β' k ≤ cellLower 0 1 MW β k ∧
              cellLower 0 1 MW β k ≤ cellUpper 0 1 MW β' k
            by_cases hk : k = k₀
            · subst hk; rw [show cellLower 0 1 MW β k = cellUpper 0 1 MW β' k from by
                rw [cellLower_apply, cellUpper_apply]; congr 1; apply Fin.ext; simp [β']; omega]
              exact ⟨(hlt_cell β' k).le, le_rfl⟩
            · rw [show cellLower 0 1 MW β k = cellLower 0 1 MW β' k from by
                rw [cellLower_apply, cellLower_apply]; simp [β', hk]]
              exact ⟨le_rfl, (hlt_cell β' k).le⟩
          exact (hcell_const β' hmem (hcell_mem_lo β')).trans (ih β' hsum')
      apply Subtype.ext; funext ν
      let β : CartesianCellIdx MW := fun k ↦ ⟨min ((ν k).val / r) (MW k - 1), by
        have := hMW1 k; omega⟩
      have hν_mem : cartesianNode 0 1 MW r ν ∈ closure (meshCell 0 1 MW β : Set _) := by
        rw [meshCell_def, closure_openBox (hlt_cell β)]; intro k
        have hMW_pos : (0 : ℝ) < MW k := Nat.cast_pos.mpr (by have := hMW1 k; omega)
        have hrMW_pos : (0 : ℝ) < (r * MW k : ℕ) := by
          push_cast; exact mul_pos (Nat.cast_pos.mpr hr) hMW_pos
        rw [cartesianNode_apply, uniformNode1D_apply, cellLower_apply, cellUpper_apply,
          coarseKnot1D_apply, coarseKnot1D_apply, Fin.val_castSucc, Fin.val_succ]
        simp only [Pi.zero_apply, Pi.one_apply, sub_zero, mul_one, zero_add]
        have hidx : r * (β k).val ≤ (ν k).val ∧ (ν k).val ≤ r * ((β k).val + 1) := by
          dsimp only [β]
          have hν_le := Nat.le_of_lt_succ (ν k).isLt
          have hle_div := Nat.mul_div_le (ν k).val r
          have hdiv_le : (ν k).val ≤ r * ((ν k).val / r + 1) := by
            have := Nat.div_add_mod (ν k).val r; have := Nat.mod_lt (ν k).val hr
            rw [mul_add, mul_one]; omega
          by_cases hle : (ν k).val / r ≤ MW k - 1
          · rw [Nat.min_eq_left hle]; exact ⟨hle_div, hdiv_le⟩
          · rw [Nat.min_eq_right (by omega)]
            exact ⟨(Nat.mul_le_mul_left r (by omega : MW k - 1 ≤ (ν k).val / r)).trans hle_div,
              by rw [Nat.sub_add_cancel (hMW1 k)]; exact hν_le⟩
        exact ⟨(div_le_div_iff₀ hMW_pos hrMW_pos).mpr (by
            have hcast := Nat.cast_le (α := ℝ).mpr hidx.1; push_cast at hcast ⊢; nlinarith),
          (div_le_div_iff₀ hrMW_pos hMW_pos).mpr (by
            have hcast := Nat.cast_le (α := ℝ).mpr hidx.2; push_cast at hcast ⊢; nlinarith)⟩
      change c.val ν = 0; rw [← tensorLagrangeFun_cartesianNode h01 hMW1 hr c.val ν]
      exact (hcell_const β hν_mem (hcell_mem_lo β)).trans (hcorner0 _ β rfl)
    let e : V₀ ≃ₗ[ℝ] LinearMap.range T₀ := LinearEquiv.ofInjective T₀ hT₀_inj
    have : FiniteDimensional ℝ (LinearMap.range T₀) := LinearMap.finiteDimensional_range T₀
    let L : LinearMap.range T₀ →L[ℝ] (CartesianNodeIdx MW r → ℝ) :=
      (V₀.subtype.comp e.symm.toLinearMap).toContinuousLinearMap
    refine ⟨‖L‖, norm_nonneg L, fun c hc0 μ ↦ ?_⟩
    let y : LinearMap.range T₀ := e ⟨c, hc0⟩
    have hLy : L y = c := by simp [L, y]
    have hy_norm : ‖y‖ = sobolevSeminorm Q₀ 1 1 le_rfl
        (tensorLagrangeToWkp 0 1 MW r h01 hMW1 hr c) := by
      rw [sobolevSeminorm_succ_order, lowerOrderN_self, ← TauCeti.Wkp.iteratedGradientL_apply]; rfl
    have hbd : |c μ| ≤ ‖L‖ * ‖y‖ := by
      rw [← hLy, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (L y) μ).trans (L.le_opNorm y)
    rwa [hy_norm] at hbd
  choose C_W hCW_nn hCW using hW_bound
  refine ⟨(Finset.univ.sup' Finset.univ_nonempty C_W) + 1, add_pos_of_nonneg_of_pos
      ((hCW_nn (fun _ ↦ false)).trans (Finset.le_sup' C_W (Finset.mem_univ _))) zero_lt_one,
    fun W c hc0 μ ↦ (hCW W c hc0 μ).trans (mul_le_mul_of_nonneg_right
      (by linarith [Finset.le_sup' C_W (Finset.mem_univ W)]) (sobolevSeminorm_nonneg _ 1 1 _ _))⟩

/-- Local cell-to-super-patch `L^2`–`H^1` boundedness of `cartesianPPR` on aspect-ratio-bounded
Cartesian meshes. -/
theorem exists_cartesianPPR_local_bounded_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (c : CartesianNodeIdx M r → ℝ) (α : CartesianCellIdx M),
        (eLpNorm (cartesianPPRToLpLM a b M r hab hM2 hr c) 2
          (volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
          C * sobolevSeminorm (cellSuperPatch a b M α) 1 1 le_rfl
            (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) 1
              (tensorLagrangeToWkp a b M r hab (fun k ↦ by have := hM2 k; omega) hr c)) := by
  obtain ⟨C_nod, hC_nod, hnod⟩ := exists_cartesianPPR_local_nodal_sup_const hd hr hγ1
  obtain ⟨C_sup, hC_sup, hsup⟩ := exists_refSuperPatch_nodal_bound d hr
  refine ⟨3 * C_nod * C_sup, by positivity, fun a b M hab hM2 hγ c α ↦ ?_⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  have hh_pos : 0 < cartesianMeshSize a b M := cartesianMeshSize_pos hd hab hM1
  let s1D : Fin d → ℕ := fun k ↦ cellSuperPatchStart1D (M k) (α k).val
  let W : Fin d → Bool := fun k ↦ !decide ((α k).val = 0 ∨ (α k).val + 1 = M k)
  have hW_eq : ∀ k, refSuperPatchMesh W k = cellSuperPatchWidth1D (M k) (α k).val := fun k ↦ by
    dsimp [W, refSuperPatchMesh]; rw [cellSuperPatchWidth1D_def]
    by_cases h : (α k).val = 0 ∨ (α k).val + 1 = M k <;> simp [h]
  let ν₀ : CartesianNodeIdx M r := fun k ↦ ⟨r * s1D k, by
    have := cellSuperPatchStart1D_add_width_le (hM2 k) (α k).isLt
    have := two_le_cellSuperPatchWidth1D (M k) (α k).val; dsimp [s1D]; nlinarith⟩
  let c₀ : ℝ := c ν₀; let c' : CartesianNodeIdx M r → ℝ := c - fun _ ↦ c₀
  have hPPR_const : cartesianPPRToLpLM a b M r hab hM2 hr (fun _ ↦ c₀) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_cartesianPPRToLpLM_ae hab hM2 hr (fun _ ↦ c₀),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2
    rw [h1, h2, Pi.zero_apply, ← cartesianPPRNodal_apply, cartesianPPRNodal_const_eq_zero]
  have hPPR_eq : cartesianPPRToLpLM a b M r hab hM2 hr c =
      cartesianPPRToLpLM a b M r hab hM2 hr c' := by dsimp [c']; rw [map_sub, hPPR_const, sub_zero]
  let a' := cellSuperPatchLower a b M α; let b' := cellSuperPatchUpper a b M α
  have hle' : openBox a' b' ≤ openBox a b := cellSuperPatch_le hab hM2 α
  have hsem_eq : sobolevSeminorm (openBox a' b') 1 1 le_rfl
      (TauCeti.Wkp.restrictL hle' 1 (tensorLagrangeToWkp a b M r hab hM1 hr c')) =
      sobolevSeminorm (cellSuperPatch a b M α) 1 1 le_rfl
        (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) 1
          (tensorLagrangeToWkp a b M r hab hM1 hr c)) := by
    have hval_c0 : (TauCeti.Wkp.value 1
        (tensorLagrangeToWkp a b M r hab hM1 hr (fun _ ↦ c₀)) : _ → ℝ) =ᵐ[
        volume.restrict (openBox a b : Set _)] fun _ ↦ c₀ :=
      (value_tensorLagrangeToWkp_ae hab hM1 hr (fun _ ↦ c₀)).trans
        ((ae_restrict_mem (openBox a b).isOpen.measurableSet).mono fun x _ ↦ by
          simp [tensorLagrangeFun_apply, ← Finset.mul_sum, sum_tensorLagrangeBasis hab hM1 hr])
    have hgrad_c0 : TauCeti.Wkp.iteratedGradient 0
        (tensorLagrangeToWkp a b M r hab hM1 hr (fun _ ↦ c₀)) = 0 := by
      rw [← cartesianPPRToLpLM_interp_eq_iteratedGradient hab hM2 hr
        (const_mem_totalDegreePolySubmodule d (r + 1) c₀) _ hval_c0, hPPR_const]
    have hres_c0 : TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.restrictL hle' 1 (tensorLagrangeToWkp a b M r hab hM1 hr (fun _ ↦ c₀))) = 0 :=
      by simpa [sobolevSeminorm_succ_order, lowerOrderN_self, hgrad_c0] using
        sobolevSeminorm_restrictL_le hle' 1 1 le_rfl
          (tensorLagrangeToWkp a b M r hab hM1 hr (fun _ ↦ c₀))
    change sobolevSeminorm (openBox a' b') 1 1 le_rfl
        (TauCeti.Wkp.restrictL hle' 1 (tensorLagrangeToWkp a b M r hab hM1 hr c')) =
      sobolevSeminorm (openBox a' b') 1 1 le_rfl
        (TauCeti.Wkp.restrictL hle' 1 (tensorLagrangeToWkp a b M r hab hM1 hr c))
    simp only [sobolevSeminorm_succ_order, lowerOrderN_self]; dsimp [c']
    rw [map_sub, map_sub, ← TauCeti.Wkp.iteratedGradientL_apply, map_sub,
      TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply, hres_c0, sub_zero]
  have hab' : ∀ k, a' k < b' k := cellSuperPatchLower_lt_upper hab α
  let H : Fin d → ℝ := fun k ↦ (b k - a k) / (M k : ℝ)
  have hγ' := hasBoundedAspectRatio_iff.mp hγ; rw [← cartesianMeshSize_def] at hγ'
  have hb'_le : boxMeshSize a' b' ≤ 3 * cartesianMeshSize a b M := by
    rw [boxMeshSize_def]; split_ifs with hne
    · refine Finset.sup'_le hne _ fun k _ ↦ ?_
      rw [cellSuperPatchUpper_sub_cellSuperPatchLower]
      have hHk_pos : 0 < H k := by simpa [H] using hγ'.2.1 k
      have hHk_le : H k ≤ cartesianMeshSize a b M := by
        rw [cartesianMeshSize_def]; simpa using le_boxMeshSize (fun _ : Fin d ↦ (0 : ℝ)) H k
      exact mul_le_mul (Nat.cast_le.mpr (cellSuperPatchWidth1D_le_three _ _)) hHk_le hHk_pos.le
        (by norm_num)
    · positivity
  have hγ_super : HasBoundedAspectRatio a' b' (3 * γ) := by
    rw [hasBoundedAspectRatio_iff]; refine ⟨by positivity, hab', fun k ↦ hb'_le.trans ?_⟩
    rw [cellSuperPatchUpper_sub_cellSuperPatchLower]
    have hw2 : (1 : ℝ) ≤ cellSuperPatchWidth1D (M k) (α k).val := by
      have := two_le_cellSuperPatchWidth1D (M k) (α k).val; exact_mod_cast (by omega : 1 ≤ _)
    have hHk_pos : 0 < H k := by simpa [H] using hγ'.2.1 k
    have hle_k : cartesianMeshSize a b M ≤ γ * H k := by simpa [H] using hγ'.2.2 k
    nlinarith [mul_le_mul_of_nonneg_right hw2 hHk_pos.le]
  let u_α' := TauCeti.Wkp.restrictL hle' 1 (tensorLagrangeToWkp a b M r hab hM1 hr c')
  obtain ⟨w, hw_ae, hw_fwd, -⟩ := exists_pullback_openBox hd hγ_super 1 u_α'
  let MW := refSuperPatchMesh W; have hMW1 : ∀ k, 1 ≤ MW k := one_le_refSuperPatchMesh W
  have h01 : ∀ k : Fin d, (0 : Fin d → ℝ) k < (1 : Fin d → ℝ) k := fun _ ↦ zero_lt_one
  let c_sub : CartesianNodeIdx MW r → ℝ := fun μ ↦ c' fun k ↦
    ⟨r * s1D k + (μ k).val, by
      have := cellSuperPatchStart1D_add_width_le (hM2 k) (α k).isLt
      have := (μ k).isLt; have := hW_eq k; dsimp [MW, s1D] at *; nlinarith⟩
  have hw_eq : w = tensorLagrangeToWkp 0 1 MW r h01 hMW1 hr c_sub := by
    apply TauCeti.Wkp.ext 1; apply Lp.ext
    let Q₀ : Opens (EuclideanSpace ℝ (Fin d)) := openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ)
    have hqmp : QuasiMeasurePreserving (boxAffineMap a' b')
        (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin d))))
        (volume.restrict (openBox a' b' : Set _)) := by
      rw [show (boxAffineMap a' b' : _ → _) = fun x ↦ boxLinearEquiv hab' x + WithLp.toLp 2 a' from
        funext (boxAffineMap_eq_boxLinearEquiv_add hab')]
      exact qmp_affine_restrict (boxLinearEquiv hab') (WithLp.toLp 2 a') (by
        rw [show (fun x ↦ boxLinearEquiv hab' x + WithLp.toLp 2 a') = boxAffineMap a' b' from
          funext fun x ↦ (boxAffineMap_eq_boxLinearEquiv_add hab' x).symm,
          preimage_boxAffineMap_openBox hab'])
    have hu_ae : (TauCeti.Wkp.value 1 u_α' : _ → ℝ) =ᵐ[volume.restrict (openBox a' b' : Set _)]
        tensorLagrangeFun a b M r c' :=
      (TauCeti.Wkp.value_restrictL_ae hle' 1 _).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle')
          (value_tensorLagrangeToWkp_ae hab hM1 hr c'))
    have hcell_union : ∀ᵐ x ∂volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin d))),
        x ∈ ⋃ γ_c : CartesianCellIdx MW,
          (meshCell 0 1 MW γ_c : Set (EuclideanSpace ℝ (Fin d))) := by
      let U_c : Set (EuclideanSpace ℝ (Fin d)) :=
        ⋃ γ_c : CartesianCellIdx MW, (meshCell 0 1 MW γ_c : Set (EuclideanSpace ℝ (Fin d)))
      rw [Filter.eventually_iff_exists_mem]; refine ⟨U_c, ?_, fun _ hx ↦ hx⟩
      rw [mem_ae_iff, Measure.restrict_apply' Q₀.isOpen.measurableSet,
        show U_cᶜ ∩ (Q₀ : Set _) = (Q₀ : Set _) \ U_c by ext; simp [and_comm]]
      exact volume_openBox_sdiff_iUnion_meshCell hMW1
    filter_upwards [hw_ae, hqmp.ae hu_ae, value_tensorLagrangeToWkp_ae h01 hMW1 hr c_sub,
      hcell_union] with x hx1 hx2 hx3 hxU
    obtain ⟨γ_c, hx_γ⟩ := Set.mem_iUnion.mp hxU
    have hlt_γ : ∀ k, cellLower 0 1 MW γ_c k < cellUpper 0 1 MW γ_c k := fun k ↦ by
      rw [cellLower_apply, cellUpper_apply]
      exact strictMono_coarseKnot1D (h01 k) (MW k) (γ_c k).castSucc_lt_succ
    let yhat := boxAffineMapInv hlt_γ x
    have hyhat_mem : yhat ∈ closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) : Set _) :=
      subset_closure (by
        change boxAffineMapInv hlt_γ x ∈ (Q₀ : Set (EuclideanSpace ℝ (Fin d)))
        rw [← preimage_boxAffineMap_openBox hlt_γ, mem_preimage,
          boxAffineMap_comp_boxAffineMapInv hlt_γ]
        simpa only [meshCell_def] using hx_γ)
    let β : CartesianCellIdx M := fun k ↦ ⟨s1D k + (γ_c k).val, by
      have := cellSuperPatchStart1D_add_width_le (hM2 k) (α k).isLt
      have := (γ_c k).isLt; have := hW_eq k; dsimp [MW, s1D] at *; omega⟩
    have hmap_eq : boxAffineMap a' b' x =
        boxAffineMap (cellLower a b M β) (cellUpper a b M β) yhat := by
      conv_lhs => rw [← boxAffineMap_comp_boxAffineMapInv hlt_γ x]
      ext k
      have hMk : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM2 k; omega)
      have hMWk : (cellSuperPatchWidth1D (M k) (α k).val : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := two_le_cellSuperPatchWidth1D (M k) (α k).val; omega)
      rw [boxAffineMap_apply, boxAffineMap_apply, boxAffineMap_apply]
      dsimp only [a', b', β, s1D]
      rw [cellSuperPatchUpper_sub_cellSuperPatchLower, cellSuperPatchLower_apply,
        cellUpper_sub_cellLower, cellLower_apply, cellUpper_sub_cellLower, cellLower_apply,
        coarseKnot1D_apply, coarseKnot1D_apply, Fin.val_castSucc, Fin.val_castSucc,
        show (MW k : ℝ) = cellSuperPatchWidth1D (M k) (α k).val by exact_mod_cast hW_eq k]
      simp only [Pi.zero_apply, Pi.one_apply, sub_zero, mul_one, zero_add, Nat.cast_add]
      field_simp [hMk, hMWk]; ring
    have ht1 := tensorLagrangeFun_comp_boxAffineMap_cell hab hM1 hr c' β hyhat_mem
    have ht2 := tensorLagrangeFun_comp_boxAffineMap_cell h01 hMW1 hr c_sub γ_c hyhat_mem
    rw [boxAffineMap_comp_boxAffineMapInv hlt_γ x] at ht2
    rw [hx1, hx2, hx3, hmap_eq, ht1, show (fun m : CartesianNodeIdx (fun _ ↦ 1) r ↦
        c' fun k ↦ ⟨r * (β k).val + (m k).val, by nlinarith [(β k).isLt, (m k).isLt]⟩) =
        (fun m ↦ c_sub fun k ↦ ⟨r * (γ_c k).val + (m k).val,
          by nlinarith [(γ_c k).isLt, (m k).isLt]⟩) from by
      funext m; dsimp [c_sub, β]; congr 1; funext k; apply Fin.ext; dsimp; ring, ← ht2]
  let S_α := sobolevSeminorm (cellSuperPatch a b M α) 1 1 le_rfl
    (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) 1
      (tensorLagrangeToWkp a b M r hab hM1 hr c))
  have hS_nn : 0 ≤ S_α := sobolevSeminorm_nonneg _ 1 1 le_rfl _
  let V_super : ℝ := ∏ k : Fin d, (b' k - a' k)
  have hV_super_pos : 0 < V_super := Finset.prod_pos fun k _ ↦ sub_pos.mpr (hab' k)
  let B_val := 3 * C_sup * cartesianMeshSize a b M * V_super ^ (-(1 : ℝ) / 2) * S_α
  have hc'_patch : ∀ (v : CartesianVertexIdx M),
      (∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1) →
      ∀ s : CartesianPatchNodeIdx d r, |c' (cartesianPatchNodeIdx M r hM2 v s)| ≤ B_val :=
    fun v hv s ↦ by
      let μ : CartesianNodeIdx MW r := fun k ↦
        ⟨r * (patchCellStart1D (M k) (v k).val - s1D k) + (s k).val, by
          have hlo := cellSuperPatchStart1D_le_patchCellStart1D (hM2 k) (α k).isLt (hv k)
          have hhi := patchCellEnd1D_le_cellSuperPatchEnd1D (hM2 k) (α k).isLt (hv k)
          have hdiff : patchCellStart1D (M k) (v k).val - s1D k + 2 ≤ MW k := by
            have := hW_eq k; dsimp [MW, s1D] at *; omega
          nlinarith [(s k).isLt, hdiff]⟩
      rw [show cartesianPatchNodeIdx M r hM2 v s = fun k ↦
          ⟨r * s1D k + (μ k).val, by
            have := cellSuperPatchStart1D_add_width_le (hM2 k) (α k).isLt
            have := (μ k).isLt; have := hW_eq k; dsimp [MW, s1D] at *; nlinarith⟩ from by
        funext k; apply Fin.ext
        have h1 := cellSuperPatchStart1D_le_patchCellStart1D (hM2 k) (α k).isLt (hv k)
        rw [val_cartesianPatchNodeIdx_apply]
        dsimp [μ, s1D]
        rw [← add_assoc, ← Nat.mul_add, Nat.add_sub_of_le h1]]
      change |c_sub μ| ≤ B_val
      have h1 := hsup W c_sub (sub_eq_zero.mpr rfl) μ; rw [← hw_eq] at h1
      have h2 := hw_fwd 1 le_rfl; rw [pow_one, hsem_eq] at h2
      refine (h1.trans (mul_le_mul_of_nonneg_left h2 hC_sup.le)).trans ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb'_le (Real.rpow_nonneg hV_super_pos.le _)) hS_nn)
        hC_sup.le).trans_eq (by dsimp [B_val]; ring)
  have hsup_cell := hnod a b M hab hM2 hγ c' α B_val hc'_patch
  let M_B := 3 * C_nod * C_sup * V_super ^ (-(1 : ℝ) / 2) * S_α
  have hMB_nn : 0 ≤ M_B := by positivity
  let μ_α := volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))
  let g := cartesianPPRToLpLM a b M r hab hM2 hr c'
  have heLp := eLpNorm_le_of_ae_bound (p := 2) (C := M_B)
    ((Lp.aestronglyMeasurable g).mono_measure (Measure.restrict_mono (meshCell_le hab α) le_rfl))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (meshCell_le hab α))
        (coeFn_cartesianPPRToLpLM_ae hab hM2 hr c'),
        ae_restrict_mem (meshCell a b M α).isOpen.measurableSet] with x hx hmem
      rw [hx, show M_B = C_nod * (cartesianMeshSize a b M)⁻¹ * B_val by
        dsimp [B_val, M_B]; field_simp [hh_pos.ne']]
      exact hsup_cell x (subset_closure hmem))
  let V_cell : ℝ := ∏ k : Fin d, (cellUpper a b M α k - cellLower a b M α k)
  have hlt_α : ∀ k, cellLower a b M α k < cellUpper a b M α k := fun k ↦ by
    rw [cellLower_apply, cellUpper_apply]
    exact strictMono_coarseKnot1D (hab k) (M k) (α k).castSucc_lt_succ
  have hV_cell_pos : 0 < V_cell := Finset.prod_pos fun k _ ↦ sub_pos.mpr (hlt_α k)
  have hV_le : V_cell ≤ V_super := Finset.prod_le_prod₀
    (fun k _ ↦ (sub_pos.mpr (hlt_α k)).le) fun k _ ↦ by
    dsimp only [a', b']
    rw [cellUpper_sub_cellLower, cellSuperPatchUpper_sub_cellSuperPatchLower]
    have hw : (1 : ℝ) ≤ cellSuperPatchWidth1D (M k) (α k).val := by
      have := two_le_cellSuperPatchWidth1D (M k) (α k).val; exact_mod_cast (by omega : 1 ≤ _)
    have hHk_pos : 0 < (b k - a k) / (M k : ℝ) := by
      have h := sub_pos.mpr (hlt_α k); rwa [cellUpper_sub_cellLower] at h
    simpa using mul_le_mul_of_nonneg_right hw hHk_pos.le
  have hμ_univ : μ_α Set.univ = ENNReal.ofReal V_cell := by
    dsimp [μ_α]; rw [Measure.restrict_apply_univ, meshCell_def,
      volume_openBox_of_le fun k ↦ (hlt_α k).le]
  rw [hPPR_eq]
  have htoReal := ENNReal.toReal_mono (by
    rw [hμ_univ]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) heLp
  rw [hμ_univ, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.ofReal_rpow_of_pos hV_cell_pos,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hV_cell_pos.le _), ENNReal.toReal_ofReal hMB_nn]
    at htoReal
  have hrpow_le : V_cell ^ (2 : ℝ)⁻¹ * V_super ^ (-(1 : ℝ) / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hV_cell_pos.le hV_le (by positivity))
      (Real.rpow_nonneg hV_super_pos.le _)).trans_eq
      ((Real.rpow_add hV_super_pos _ _).symm.trans (by norm_num))
  exact htoReal.trans ((by dsimp [M_B]; ring : V_cell ^ (2 : ℝ)⁻¹ * M_B =
    (3 * C_nod * C_sup * S_α) * (V_cell ^ (2 : ℝ)⁻¹ * V_super ^ (-(1 : ℝ) / 2))).trans_le
    ((mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans_eq (mul_one _)))

/-- Global `L^2`–`H^1` boundedness of `cartesianPPR` uniformly on aspect-ratio-bounded Cartesian
meshes. -/
theorem exists_cartesianPPR_bounded_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ c : CartesianNodeIdx M r → ℝ,
        ‖cartesianPPRToLpLM a b M r hab hM2 hr c‖ ≤
          C * sobolevSeminorm (openBox a b) 1 1 le_rfl
            (tensorLagrangeToWkp a b M r hab (fun k ↦ by have := hM2 k; omega) hr c) := by
  classical
  obtain ⟨C_loc, hC_loc, hloc⟩ := exists_cartesianPPR_local_bounded_const hd hr hγ1
  refine ⟨Real.sqrt ((3 : ℝ) ^ d) * C_loc, by positivity, fun a b M hab hM2 hγ c ↦ ?_⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  let g := cartesianPPRToLpLM a b M r hab hM2 hr c
  let U := tensorLagrangeToWkp a b M r hab hM1 hr c
  let F : CartesianCellIdx M → ℝ := fun β ↦
    sobolevSeminorm (meshCell a b M β) 1 1 le_rfl
      (TauCeti.Wkp.restrictL (meshCell_le hab β) 1 U) ^ 2
  have hsuper_sq : ∀ α : CartesianCellIdx M,
      sobolevSeminorm (cellSuperPatch a b M α) 1 1 le_rfl
        (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) 1 U) ^ 2 ≤
        ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β :=
    fun α ↦ by
      let a' := cellSuperPatchLower a b M α; let b' := cellSuperPatchUpper a b M α
      let W_α : Fin d → ℕ := fun k ↦ cellSuperPatchWidth1D (M k) (α k).val
      have hab' : ∀ k, a' k < b' k := cellSuperPatchLower_lt_upper hab α
      have hW1 : ∀ k, 1 ≤ W_α k := fun k ↦ by
        have := two_le_cellSuperPatchWidth1D (M k) (α k).val; dsimp [W_α]; omega
      have hle_α : openBox a' b' ≤ openBox a b := cellSuperPatch_le hab hM2 α
      let u_α := TauCeti.Wkp.restrictL hle_α 1 U
      change sobolevSeminorm (openBox a' b') 1 1 le_rfl u_α ^ 2 ≤ _
      rw [sobolevSeminorm_sq_eq_sum_meshCell hab' hW1 1 1 le_rfl u_α]
      let f : CartesianCellIdx W_α → CartesianCellIdx M := fun γ_c k ↦
        ⟨cellSuperPatchStart1D (M k) (α k).val + (γ_c k).val, by
          have := cellSuperPatchStart1D_add_width_le (hM2 k) (α k).isLt
          have h2 := (γ_c k).isLt; dsimp [W_α] at h2; omega⟩
      have hf_inj : Function.Injective f := fun γ₁ γ₂ h ↦ funext fun k ↦ Fin.ext (by
        have hk := congrArg Fin.val (congr_fun h k); dsimp [f] at hk; omega)
      have hf_mem : ∀ γ_c, f γ_c ∈ Finset.univ.filter
          (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α) := fun γ_c ↦ by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _,
          (meshCell_le_cellSuperPatch_iff_index hab α (f γ_c)).mpr fun k ↦ ?_⟩
        have h2 := (γ_c k).isLt; dsimp [W_α] at h2; dsimp [f]; omega
      have hterm_le : ∀ γ_c : CartesianCellIdx W_α,
          sobolevSeminorm (meshCell a' b' W_α γ_c) 1 1 le_rfl
            (TauCeti.Wkp.restrictL (meshCell_le hab' γ_c) 1 u_α) ^ 2 ≤ F (f γ_c) := fun γ_c ↦ by
        have hsub : meshCell a' b' W_α γ_c ≤ meshCell a b M (f γ_c) := fun x hx ↦ by
          rw [mem_meshCell_iff] at hx ⊢; intro k
          have hMk : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM2 k; omega)
          have hWk : (cellSuperPatchWidth1D (M k) (α k).val : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := two_le_cellSuperPatchWidth1D (M k) (α k).val; omega)
          have hlo : cellLower a' b' W_α γ_c k = cellLower a b M (f γ_c) k := by
            dsimp only [a', b', W_α, f]
            rw [cellLower_apply, cellLower_apply, coarseKnot1D_apply, coarseKnot1D_apply,
              Fin.val_castSucc, Fin.val_castSucc, cellSuperPatchUpper_sub_cellSuperPatchLower,
              cellSuperPatchLower_apply]
            push_cast; field_simp [hMk, hWk]; ring
          have hhi : cellUpper a' b' W_α γ_c k = cellUpper a b M (f γ_c) k := by
            dsimp only [a', b', W_α, f]
            rw [cellUpper_apply, cellUpper_apply, coarseKnot1D_apply, coarseKnot1D_apply,
              Fin.val_succ, Fin.val_succ, cellSuperPatchUpper_sub_cellSuperPatchLower,
              cellSuperPatchLower_apply]
            push_cast; field_simp [hMk, hWk]; ring
          exact ⟨hlo ▸ (hx k).1, hhi ▸ (hx k).2⟩
        have hres_eq : TauCeti.Wkp.restrictL (meshCell_le hab' γ_c) 1 u_α =
            TauCeti.Wkp.restrictL hsub 1 (TauCeti.Wkp.restrictL (meshCell_le hab (f γ_c)) 1 U) := by
          dsimp only [u_α]; rw [TauCeti.Wkp.restrictL_restrictL, TauCeti.Wkp.restrictL_restrictL]
        dsimp only [F]; rw [hres_eq]
        exact pow_le_pow_left₀ (sobolevSeminorm_nonneg _ 1 1 le_rfl _)
          (sobolevSeminorm_restrictL_le hsub 1 1 le_rfl _) 2
      calc ∑ γ_c, sobolevSeminorm (meshCell a' b' W_α γ_c) 1 1 le_rfl
              (TauCeti.Wkp.restrictL (meshCell_le hab' γ_c) 1 u_α) ^ 2
          ≤ ∑ γ_c, F (f γ_c) := Finset.sum_le_sum fun γ_c _ ↦ hterm_le γ_c
        _ = ∑ β ∈ Finset.univ.image f, F β := (Finset.sum_image fun _ _ _ _ h ↦ hf_inj h).symm
        _ ≤ ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr fun γ_c _ ↦ hf_mem γ_c) fun _ _ _ ↦ sq_nonneg _
  have hg_sq : ‖g‖ ^ 2 = ∑ α : CartesianCellIdx M,
      (eLpNorm g 2 (volume.restrict (meshCell a b M α : Set _))).toReal ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g,
      setIntegral_openBox_eq_sum_meshCell hab hM1 ((Lp.memLp g).integrable_norm_pow two_ne_zero)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmem_α : MemLp g 2 (volume.restrict (meshCell a b M α : Set _)) :=
      (Lp.memLp g).mono_measure (Measure.restrict_mono (meshCell_le hab α) le_rfl)
    rw [← MeasureTheory.MemLp.norm_toLp_sq hmem_α, MeasureTheory.Lp.norm_toLp]
  have hcell_le : ∀ α : CartesianCellIdx M,
      (eLpNorm g 2 (volume.restrict (meshCell a b M α : Set _))).toReal ^ 2 ≤
        C_loc ^ 2 * ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α),
          F β := fun α ↦ by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hloc a b M hab hM2 hγ c α) 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hsuper_sq α) (sq_nonneg C_loc))
  have hswap : (∑ α : CartesianCellIdx M,
      ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β) =
      ∑ β : CartesianCellIdx M,
        ((Finset.univ.filter fun α : CartesianCellIdx M ↦
          meshCell a b M β ≤ cellSuperPatch a b M α).card : ℝ) * F β := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ by simp [Finset.sum_ite]
  have hsq : ‖g‖ ^ 2 ≤ (Real.sqrt ((3 : ℝ) ^ d) * C_loc *
      sobolevSeminorm (openBox a b) 1 1 le_rfl U) ^ 2 := by
    rw [hg_sq]
    calc ∑ α, (eLpNorm g 2 (volume.restrict (meshCell a b M α : Set _))).toReal ^ 2
        ≤ ∑ α, C_loc ^ 2 *
            ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β :=
          Finset.sum_le_sum fun α _ ↦ hcell_le α
      _ = C_loc ^ 2 * ∑ β, ((Finset.univ.filter fun α : CartesianCellIdx M ↦
              meshCell a b M β ≤ cellSuperPatch a b M α).card : ℝ) * F β := by
          rw [← Finset.mul_sum, hswap]
      _ ≤ C_loc ^ 2 * ∑ β, ((3 : ℝ) ^ d) * F β := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) (sq_nonneg _)
          have hcard : ((Finset.univ.filter fun α : CartesianCellIdx M ↦
              meshCell a b M β ≤ cellSuperPatch a b M α).card : ℝ) ≤ (3 : ℝ) ^ d := by
            exact_mod_cast cellSuperPatch_overlap_card_le hab hM2 β _
              (fun α hα ↦ (Finset.mem_filter.mp hα).2)
          exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = (Real.sqrt ((3 : ℝ) ^ d) * C_loc * sobolevSeminorm (openBox a b) 1 1 le_rfl U) ^ 2 := by
          rw [← Finset.mul_sum, ← sobolevSeminorm_sq_eq_sum_meshCell hab hM1 1 1 le_rfl U,
            mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ d)]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (by positivity) (sobolevSeminorm_nonneg _ 1 1 le_rfl _)) hsq

end Boundedness

/-! ### 3. Super-Patch & Boundedness Witnesses -/

section Witnesses

/-- Concrete `3 × 3` Cartesian witness on `(0, 1)^2` (`M = ![3, 3]`, `r = 1`): the interior cell
`α = ![1, 1]` has full `3 × 3` super-patch `(0, 1)^2`, and the bilinear interpolant of `x₀` has
strictly positive global `L^2` PPR norm satisfying `exists_cartesianPPR_bounded_const`. -/
theorem exists_cellSuperPatch_bounded_witness :
    ∃ (hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k)
      (hM2 : ∀ k : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) k)
      (C : ℝ),
      0 < C ∧
      let α : CartesianCellIdx ![3, 3] := fun k ↦ ⟨1, by fin_cases k <;> decide⟩
      let c1 : CartesianNodeIdx ![3, 3] 1 → ℝ :=
        fun ν ↦ cartesianNode (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 ν 0
      cellSuperPatch (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] α =
        openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ∧
      0 < ‖cartesianPPRToLpLM (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 hab hM2 le_rfl c1‖ ∧
      ‖cartesianPPRToLpLM (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 hab hM2 le_rfl c1‖ ≤
        C * sobolevSeminorm (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 1 1 le_rfl
          (tensorLagrangeToWkp 0 1 ![3, 3] 1 hab (fun k ↦ by have := hM2 k; omega) le_rfl c1) := by
  have hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  have hM2 : ∀ k : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  obtain ⟨C, hC, hbdd⟩ := exists_cartesianPPR_bounded_const (d := 2) (r := 1) (by decide) le_rfl
    (γ := 1) le_rfl
  refine ⟨hab, hM2, C, hC, ?_⟩
  intro α c1
  have hsp : cellSuperPatch (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] α =
      openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
    rw [cellSuperPatch_def]; congr 1
    · ext k; fin_cases k <;>
        norm_num [cellSuperPatchLower_apply, cellSuperPatchStart1D_def, α]
    · ext k; fin_cases k <;>
        norm_num [cellSuperPatchUpper_apply, cellSuperPatchStart1D_def,
          cellSuperPatchWidth1D_def, α]
  have hγ : HasBoundedAspectRatio (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun k : Fin 2 ↦ ((1 : Fin 2 → ℝ) k - (0 : Fin 2 → ℝ) k) / ((![3, 3] : Fin 2 → ℕ) k : ℝ))
      1 := by
    rw [hasBoundedAspectRatio_iff]
    refine ⟨zero_lt_one, fun k ↦ by fin_cases k <;> norm_num, fun k ↦ ?_⟩
    rw [boxMeshSize_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun j _ ↦ ?_
      fin_cases j <;> fin_cases k <;> norm_num
    · fin_cases k <;> norm_num
  let p1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hp1 : p1 ∈ totalDegreePolySubmodule 2 2 := by
    rw [show p1 = monomialFun ![1, 0] from by ext x; simp [p1, monomialFun_def, Fin.prod_univ_two]]
    exact monomialFun_mem_totalDegreePolySubmodule (by decide)
  have hpos : 0 <
      ‖cartesianPPRToLpLM (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 hab hM2 le_rfl c1‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hae : ∀ᵐ x ∂volume.restrict
        (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))),
        cartesianPPR (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 hab hM2 le_rfl
          (tensorLagrangeFun (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 c1) x = 0 := by
      have hae0 := coeFn_cartesianPPRToLpLM_ae hab hM2 le_rfl c1
      rw [h0] at hae0
      filter_upwards [hae0, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) :
          Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2
      rw [← hx1, hx2, Pi.zero_apply]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hx₀ : x₀ ∈ openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
      rw [mem_openBox_iff]; intro k; fin_cases k <;> simp [x₀] <;> norm_num
    have hzero := eq_zero_on_open_of_ae_zero (openBox 0 1)
      (continuous_cartesianPPR hab hM2 le_rfl _) hae x₀ hx₀
    have htf : tensorLagrangeFun (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 c1 =
        tensorLagrangeInterp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] 1 p1 :=
      funext fun y ↦ (tensorLagrangeInterp_apply _ _ _ _ p1 y).symm
    rw [htf, cartesianPPR_interp_eq_gradient hab hM2 le_rfl hp1 (subset_closure hx₀)] at hzero
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    rw [gradient_apply_coord] at hc
    have hd : fderiv ℝ p1 x₀ = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := by
      simpa [p1] using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).fderiv
    rw [hd] at hc; simp at hc
  exact ⟨hsp, hpos, hbdd 0 1 ![3, 3] hab hM2 hγ c1⟩

/-- Boundary super-patch width witness on `(0, 1)^2` (`M = ![3, 3]`): the corner cell `α = ![0, 0]`
has width `2` per coordinate, so `cellSuperPatch 0 1 ![3, 3] ![0, 0] = (0, 2/3)^2` is strictly
smaller than `(0, 1)^2`. -/
theorem exists_cellSuperPatch_boundary_witness :
    let α₀ : CartesianCellIdx ![3, 3] := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
    cellSuperPatch (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] α₀ =
      openBox (0 : Fin 2 → ℝ) (fun _ ↦ (2 / 3 : ℝ)) ∧
    cellSuperPatch (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] α₀ <
      openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
  intro α₀
  have hab : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k < (1 : Fin 2 → ℝ) k := fun _ ↦ zero_lt_one
  have hM2 : ∀ k : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  have hsp : cellSuperPatch (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ![3, 3] α₀ =
      openBox (0 : Fin 2 → ℝ) (fun _ ↦ (2 / 3 : ℝ)) := by
    rw [cellSuperPatch_def]; congr 1
    · ext k; fin_cases k <;>
        norm_num [cellSuperPatchLower_apply, cellSuperPatchStart1D_def, α₀]
    · ext k; fin_cases k <;>
        norm_num [cellSuperPatchUpper_apply, cellSuperPatchStart1D_def,
          cellSuperPatchWidth1D_def, α₀]
  refine ⟨hsp, lt_of_le_of_ne (cellSuperPatch_le hab hM2 α₀) fun heq ↦ ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 6, 5 / 6]
  have hx₁ : x₁ ∈ openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
    rw [mem_openBox_iff]; intro k; fin_cases k <;> simp [x₁] <;> norm_num
  rw [← heq, hsp, mem_openBox_iff] at hx₁
  have h0 := (hx₁ 0).2; simp [x₁] at h0; linarith

end Witnesses

end FiniteElement
end
