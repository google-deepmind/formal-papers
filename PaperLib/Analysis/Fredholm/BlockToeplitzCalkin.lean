/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Toeplitz.VectorHardy
public import PaperLib.Analysis.Fredholm.ToeplitzIndex

import TauCeti.Analysis.Fourier.Hardy.FiniteSection
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Topology.UrysohnsLemma

/-!
# Calkin Calculus and Fredholm Criterion for Continuous Block Toeplitz Operators

This module develops the Calkin symbol calculus and Gohberg--Krein Fredholm criterion for
continuous matrix-valued block Toeplitz operators on
`PaperLib.BlockToeplitz.VecHardySpace (EuclideanSpace ℂ (Fin n))` over `UnitAddCircle = ℝ / ℤ`:

1. **Continuous matrix symbols and block Toeplitz operators**
   (`PaperLib.BlockToeplitz.continuousMatrixEntry`, `PaperLib.BlockToeplitz.ofMatrixContinuousMap`,
   `PaperLib.BlockToeplitz.detContinuousMap`, `PaperLib.BlockToeplitz.continuousBlockToeplitz`):
   entrywise continuous symbol extraction, `L∞` embedding, algebraic laws, adjoint identity,
   operator norm bound, and continuity of `A ↦ continuousBlockToeplitz A`.
2. **Block Calkin symbol homomorphism and compactness dichotomy**
   (`PaperLib.BlockToeplitz.isCompactOperator_continuousBlockToeplitz_comp_sub`,
   `PaperLib.BlockToeplitz.isCompactOperator_continuousBlockToeplitz_iff`,
   `PaperLib.BlockToeplitz.blockToeplitzCalkinStarAlgHom`):
   compactness of block Toeplitz semicommutators `T_A T_B - T_{AB}`, absence of nonzero compact
   continuous block Toeplitz operators, and injectivity of the unital `⋆`-algebra homomorphism
   into `ContinuousLinearMap.CalkinAlgebra`.
3. **Gohberg--Krein block Fredholm criterion**
   (`PaperLib.BlockToeplitz.isFredholm_continuousBlockToeplitz_iff`):
   `continuousBlockToeplitz A` is Fredholm if and only if `(A t).det ≠ 0` for all
   `t : UnitAddCircle`.

## Main declarations

* `PaperLib.BlockToeplitz.continuousMatrixEntry`, `PaperLib.BlockToeplitz.ofMatrixContinuousMap`,
  `PaperLib.BlockToeplitz.detContinuousMap`, `PaperLib.BlockToeplitz.continuousMatrixLpSymbol`,
  `PaperLib.BlockToeplitz.continuousBlockToeplitz`.
* `PaperLib.BlockToeplitz.adjoint_continuousBlockToeplitz`,
  `PaperLib.BlockToeplitz.vecHardyFinEquiv_continuousBlockToeplitz_apply`,
  `PaperLib.BlockToeplitz.norm_continuousBlockToeplitz_le`,
  `PaperLib.BlockToeplitz.continuous_continuousBlockToeplitz`.
* `PaperLib.BlockToeplitz.isCompactOperator_continuousBlockToeplitz_comp_sub`,
  `PaperLib.BlockToeplitz.isCompactOperator_continuousBlockToeplitz_iff`,
  `PaperLib.BlockToeplitz.blockToeplitzCalkinStarAlgHom`,
  `PaperLib.BlockToeplitz.blockToeplitzCalkinStarAlgHom_injective`.
* `PaperLib.BlockToeplitz.isFredholm_continuousBlockToeplitz_iff`.

## References

* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open _root_ (Matrix)
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace PaperLib.BlockToeplitz

section ContinuousBlockToeplitz

/-- Extract the `(i, j)` scalar continuous symbol of a continuous matrix symbol on
`UnitAddCircle`. -/
@[expose] def continuousMatrixEntry {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) : C(UnitAddCircle, ℂ) where
  toFun t := A t i j
  continuous_toFun := continuous_pi_iff.mp (continuous_pi_iff.mp A.continuous i) j

theorem continuousMatrixEntry_def {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) :
    continuousMatrixEntry A i j =
      ⟨fun t ↦ A t i j, continuous_pi_iff.mp (continuous_pi_iff.mp A.continuous i) j⟩ := rfl

@[simp, grind =]
theorem continuousMatrixEntry_apply {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) (t : UnitAddCircle) :
    continuousMatrixEntry A i j t = A t i j := rfl

@[simp]
theorem continuousMatrixEntry_zero {n : ℕ} (i j : Fin n) :
    continuousMatrixEntry (0 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) i j = 0 := rfl

@[simp]
theorem continuousMatrixEntry_one {n : ℕ} (i j : Fin n) :
    continuousMatrixEntry (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) i j =
      if i = j then 1 else 0 := by
  ext t; by_cases hij : i = j <;> simp [hij]

@[simp]
theorem continuousMatrixEntry_add {n : ℕ} (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) :
    continuousMatrixEntry (A + B) i j =
      continuousMatrixEntry A i j + continuousMatrixEntry B i j := rfl

@[simp]
theorem continuousMatrixEntry_sub {n : ℕ} (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) :
    continuousMatrixEntry (A - B) i j =
      continuousMatrixEntry A i j - continuousMatrixEntry B i j := rfl

@[simp]
theorem continuousMatrixEntry_neg {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) :
    continuousMatrixEntry (-A) i j = -continuousMatrixEntry A i j := rfl

@[simp]
theorem continuousMatrixEntry_smul {n : ℕ} (c : ℂ)
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n) :
    continuousMatrixEntry (c • A) i j = c • continuousMatrixEntry A i j := rfl

/-- Product entry formula for continuous matrix symbols on `UnitAddCircle`. -/
theorem continuousMatrixEntry_mul {n : ℕ} (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) :
    continuousMatrixEntry (A * B) i j =
      ∑ k : Fin n, continuousMatrixEntry A i k * continuousMatrixEntry B k j := by
  ext t; simp [Matrix.mul_apply]

/-- Involution entry formula for continuous matrix symbols on `UnitAddCircle`. -/
theorem continuousMatrixEntry_star {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (i j : Fin n) :
    continuousMatrixEntry (star A) i j = star (continuousMatrixEntry A j i) := by
  ext t; simp

/-- Construct a continuous matrix symbol on `UnitAddCircle` from a matrix of scalar symbols. -/
@[expose] def ofMatrixContinuousMap {n : ℕ} (F : Matrix (Fin n) (Fin n) C(UnitAddCircle, ℂ)) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) where
  toFun t := Matrix.of fun i j ↦ F i j t
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ (F i j).continuous

theorem ofMatrixContinuousMap_def {n : ℕ} (F : Matrix (Fin n) (Fin n) C(UnitAddCircle, ℂ)) :
    ofMatrixContinuousMap F =
      ⟨fun t ↦ Matrix.of fun i j ↦ F i j t,
        continuous_pi fun i ↦ continuous_pi fun j ↦ (F i j).continuous⟩ := rfl

@[simp, grind =]
theorem ofMatrixContinuousMap_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) C(UnitAddCircle, ℂ))
    (t : UnitAddCircle) (i j : Fin n) :
    ofMatrixContinuousMap F t i j = F i j t := rfl

@[simp]
theorem continuousMatrixEntry_ofMatrixContinuousMap {n : ℕ}
    (F : Matrix (Fin n) (Fin n) C(UnitAddCircle, ℂ)) (i j : Fin n) :
    continuousMatrixEntry (ofMatrixContinuousMap F) i j = F i j := by
  ext t; rfl

/-- The pointwise determinant of a continuous matrix symbol on `UnitAddCircle`. -/
@[expose] def detContinuousMap {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    C(UnitAddCircle, ℂ) where
  toFun t := (A t).det
  continuous_toFun := A.continuous.matrix_det

theorem detContinuousMap_def {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    detContinuousMap A = ⟨fun t ↦ (A t).det, A.continuous.matrix_det⟩ := rfl

@[simp, grind =]
theorem detContinuousMap_apply {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (t : UnitAddCircle) :
    detContinuousMap A t = (A t).det := rfl

@[simp]
theorem detContinuousMap_one {n : ℕ} :
    detContinuousMap (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  ext t; simp

@[simp]
theorem detContinuousMap_mul {n : ℕ} (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    detContinuousMap (A * B) = detContinuousMap A * detContinuousMap B := by
  ext t; simp [Matrix.det_mul]

/-- The `L∞` matrix symbol associated to a continuous matrix symbol on `UnitAddCircle`. -/
@[expose] def continuousMatrixLpSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  Matrix.of fun i j ↦ ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
    (continuousMatrixEntry A i j)

theorem continuousMatrixLpSymbol_def {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    continuousMatrixLpSymbol A = Matrix.of fun i j ↦
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        (continuousMatrixEntry A i j) := rfl

/-- The continuous-symbol block Toeplitz operator on `VecHardySpace (EuclideanSpace ℂ (Fin n))`. -/
@[expose] def continuousBlockToeplitz {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  blockToeplitz (continuousMatrixLpSymbol A)

theorem continuousBlockToeplitz_def {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    continuousBlockToeplitz A = blockToeplitz (continuousMatrixLpSymbol A) := rfl

@[simp]
theorem continuousBlockToeplitz_zero {n : ℕ} :
    continuousBlockToeplitz (0 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  rw [continuousBlockToeplitz_def]
  have hs : continuousMatrixLpSymbol (0 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp [continuousMatrixLpSymbol]
  rw [hs, blockToeplitz_zero]

@[simp]
theorem continuousBlockToeplitz_one {n : ℕ} :
    continuousBlockToeplitz (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) =
      ContinuousLinearMap.id ℂ (VecHardySpace (EuclideanSpace ℂ (Fin n))) := by
  rw [continuousBlockToeplitz_def, blockToeplitz_def]
  refine (vecToeplitz_congr_ae _ ContinuousLinearMap.isStronglyMeasurableOpField_one ?_).trans
    vecToeplitz_one
  have h0 (i j : Fin n) :
      ⇑(continuousMatrixLpSymbol (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) i j)
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    simp only [continuousMatrixLpSymbol, Matrix.of_apply]
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (continuousMatrixEntry (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) i j)] with t ht
    rw [ht, continuousMatrixEntry_apply]; rfl
  filter_upwards [ae_all_iff.mpr fun p : Fin n × Fin n ↦ h0 p.1 p.2] with t ht
  rw [matrixOpField_apply, show (Matrix.of fun i j ↦ continuousMatrixLpSymbol
      (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) i j t) = 1 from
    Matrix.ext fun i j ↦ ht (i, j), map_one]

/-- A constant matrix symbol acts via `blockToeplitz` of its entrywise `L∞` constant lifts. -/
theorem continuousBlockToeplitz_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    continuousBlockToeplitz (ContinuousMap.const UnitAddCircle M) =
      blockToeplitz (M.map (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)))) := by
  rw [continuousBlockToeplitz_def]
  apply congrArg blockToeplitz
  refine Matrix.ext fun i j ↦ Lp.ext ?_
  rw [continuousMatrixLpSymbol, Matrix.of_apply, Matrix.map_apply]
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (continuousMatrixEntry (ContinuousMap.const UnitAddCircle M) i j),
    Lp.coeFn_const ∞ (AddCircle.haarAddCircle (T := 1)) (M i j)] with t ht hc
  rw [ht, hc]; rfl

theorem continuousBlockToeplitz_add {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    continuousBlockToeplitz (A + B) = continuousBlockToeplitz A + continuousBlockToeplitz B := by
  rw [continuousBlockToeplitz_def, continuousBlockToeplitz_def, continuousBlockToeplitz_def,
    ← blockToeplitz_add]
  apply congrArg blockToeplitz
  exact Matrix.ext fun i j ↦ by simp [continuousMatrixLpSymbol]

theorem continuousBlockToeplitz_sub {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    continuousBlockToeplitz (A - B) = continuousBlockToeplitz A - continuousBlockToeplitz B := by
  rw [continuousBlockToeplitz_def, continuousBlockToeplitz_def, continuousBlockToeplitz_def,
    ← blockToeplitz_sub]
  apply congrArg blockToeplitz
  exact Matrix.ext fun i j ↦ by simp [continuousMatrixLpSymbol]

theorem continuousBlockToeplitz_neg {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    continuousBlockToeplitz (-A) = -continuousBlockToeplitz A := by
  rw [continuousBlockToeplitz_def, continuousBlockToeplitz_def, ← blockToeplitz_neg]
  apply congrArg blockToeplitz
  exact Matrix.ext fun i j ↦ by simp [continuousMatrixLpSymbol]

theorem continuousBlockToeplitz_smul {n : ℕ} (c : ℂ)
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    continuousBlockToeplitz (c • A) = c • continuousBlockToeplitz A := by
  rw [continuousBlockToeplitz_def, continuousBlockToeplitz_def, ← blockToeplitz_smul]
  apply congrArg blockToeplitz
  exact Matrix.ext fun i j ↦ by simp [continuousMatrixLpSymbol]

@[simp]
theorem adjoint_continuousBlockToeplitz {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    (continuousBlockToeplitz A).adjoint = continuousBlockToeplitz (star A) := by
  rw [continuousBlockToeplitz_def, continuousBlockToeplitz_def, adjoint_blockToeplitz]
  apply congrArg blockToeplitz
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.conjTranspose_apply, continuousMatrixLpSymbol, Matrix.of_apply,
    continuousMatrixLpSymbol, Matrix.of_apply, continuousMatrixEntry_star]
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
      (continuousMatrixEntry A j i)),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (continuousMatrixEntry A j i),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (star (continuousMatrixEntry A j i))] with t h1 h2 h3
  rw [h1, Pi.star_apply, h2, h3, ContinuousMap.star_apply]

@[simp]
theorem star_continuousBlockToeplitz {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    star (continuousBlockToeplitz A) = continuousBlockToeplitz (star A) :=
  adjoint_continuousBlockToeplitz A

/-- Coordinate formula for `continuousBlockToeplitz A` under
`PaperLib.BlockToeplitz.vecHardyFinEquiv`. -/
theorem vecHardyFinEquiv_continuousBlockToeplitz_apply {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n (continuousBlockToeplitz A f) i =
      ∑ j : Fin n, continuousToeplitz (continuousMatrixEntry A i j) (vecHardyFinEquiv n f j) := by
  rw [continuousBlockToeplitz_def, vecHardyFinEquiv_blockToeplitz_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [continuousToeplitz_apply]; rfl

/-- Operator norm bound by the sum of scalar supremum norms of entries. -/
theorem norm_continuousBlockToeplitz_le {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    ‖continuousBlockToeplitz A‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖continuousMatrixEntry A i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hsq : ‖continuousBlockToeplitz A f‖ ≤
      ∑ i : Fin n, ‖vecHardyFinEquiv n (continuousBlockToeplitz A f) i‖ := by
    have h2 : ‖continuousBlockToeplitz A f‖ ^ 2 ≤
        (∑ i : Fin n, ‖vecHardyFinEquiv n (continuousBlockToeplitz A f) i‖) ^ 2 := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hn := lp.norm_rpow_eq_tsum hp (vecHardyFinEquiv n (continuousBlockToeplitz A f))
      rw [LinearIsometryEquiv.norm_map] at hn
      have hn' : ‖continuousBlockToeplitz A f‖ ^ 2 =
          ∑ i : Fin n, ‖vecHardyFinEquiv n (continuousBlockToeplitz A f) i‖ ^ 2 := by
        simpa [tsum_fintype] using hn
      rw [hn']
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg (continuousBlockToeplitz A f),
      Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
        norm_nonneg (vecHardyFinEquiv n (continuousBlockToeplitz A f) i)]
  have hcomp (i : Fin n) :
      ‖vecHardyFinEquiv n (continuousBlockToeplitz A f) i‖ ≤
        (∑ j : Fin n, ‖continuousMatrixEntry A i j‖) * ‖f‖ := by
    rw [vecHardyFinEquiv_continuousBlockToeplitz_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_continuousToeplitz]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖vecHardyFinEquiv n f j‖
        ≤ ‖vecHardyFinEquiv n f‖ := lp.norm_apply_le_norm two_ne_zero _ j
      _ = ‖f‖ := (vecHardyFinEquiv n).norm_map f
  calc ‖continuousBlockToeplitz A f‖
      ≤ ∑ i : Fin n, ‖vecHardyFinEquiv n (continuousBlockToeplitz A f) i‖ := hsq
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, ‖continuousMatrixEntry A i j‖) * ‖f‖ :=
        Finset.sum_le_sum fun i _ ↦ hcomp i
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖continuousMatrixEntry A i j‖) * ‖f‖ :=
        (Finset.sum_mul _ _ _).symm

private lemma lp_finsetSum_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → lp (fun _ : Fin n ↦ HardySpace) 2) (i : Fin n) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  rw [← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) i, map_sum]
  simp only [lp.evalCLM_apply]

private lemma continuousBlockToeplitz_conj_entry {n : ℕ}
    (T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n) T =
      ∑ i : Fin n, ∑ j : Fin n,
        (lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 i) ∘L
          (lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 i ∘L
            LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n) T ∘L
            lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j) ∘L
          (lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 j) := by
  ext g : 1; apply lp.ext; funext i
  rw [sum_apply, lp_finsetSum_apply]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, lp.evalCLM_apply]
  rw [Finset.sum_eq_single i]
  · change (LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n) T g) i =
      ∑ j : Fin n, (lp.single 2 i ((LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n) T
        (lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j (g j))) i) :
        Fin n → HardySpace) i
    simp only [lp.single_apply, Pi.single_eq_same, LinearIsometryEquiv.unitaryConj_apply]
    have hg_sum : g = ∑ j : Fin n,
        lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j (g j) := by
      apply lp.ext; funext j
      rw [lp_finsetSum_apply]
      change g j = ∑ x : Fin n, (lp.single 2 x (g x) : Fin n → HardySpace) j
      rw [Finset.sum_eq_single j]
      · simp [lp.single_apply]
      · intro k _ hkj; simp [lp.single_apply, hkj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    conv_lhs =>
      rw [hg_sum, map_sum (vecHardyFinEquiv n).symm, map_sum T, map_sum (vecHardyFinEquiv n)]
    rw [lp_finsetSum_apply]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (lp.single 2 i' (_ : HardySpace) : Fin n → HardySpace) i = 0
    simp [lp.single_apply, hi'.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma continuousBlockToeplitz_eq_sum {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    continuousBlockToeplitz A =
      (vecHardyFinEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (∑ i : Fin n, ∑ j : Fin n,
          lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 i ∘L
            continuousToeplitz (continuousMatrixEntry A i j) ∘L
            lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 j) ∘L
        (vecHardyFinEquiv n).toContinuousLinearEquiv.toContinuousLinearMap := by
  let U := vecHardyFinEquiv n
  have hblk (i j : Fin n) :
      lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 i ∘L
        LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n) (continuousBlockToeplitz A) ∘L
        lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j =
      continuousToeplitz (continuousMatrixEntry A i j) := by
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
      LinearIsometryEquiv.unitaryConj_apply, vecHardyFinEquiv_continuousBlockToeplitz_apply,
      (vecHardyFinEquiv n).apply_symm_apply]
    rw [Finset.sum_eq_single j]
    · change continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) j) = _
      simp [lp.single_apply]
    · intro k _ hkj
      change continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) k) = 0
      simp [lp.single_apply, hkj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum := continuousBlockToeplitz_conj_entry (continuousBlockToeplitz A)
  simp_rw [hblk] at hsum
  ext x : 1
  have hx := congrArg (fun T ↦ U.symm (T (U x))) hsum
  simpa [LinearIsometryEquiv.unitaryConj_apply, U] using hx

private lemma continuous_finsetSum {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_comp_right {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [NormedSpace ℂ G] (L : E →L[ℂ] F) : Continuous (fun T : F →L[ℂ] G ↦ T ∘L L) :=
  let f : (F →L[ℂ] G) →ₗ[ℂ] (E →L[ℂ] G) :=
    { toFun := fun T ↦ T ∘L L
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  (f.mkContinuous ‖L‖ fun T ↦ (T.opNorm_comp_le L).trans (mul_comm _ _).le).continuous

/-- `continuousBlockToeplitz` depends continuously on the continuous matrix symbol `A`. -/
theorem continuous_continuousBlockToeplitz (n : ℕ) :
    Continuous (continuousBlockToeplitz (n := n)) := by
  have heq : continuousBlockToeplitz (n := n) = fun A ↦
      (vecHardyFinEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (∑ i : Fin n, ∑ j : Fin n,
          lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 i ∘L
            continuousToeplitz (continuousMatrixEntry A i j) ∘L
            lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 j) ∘L
        (vecHardyFinEquiv n).toContinuousLinearEquiv.toContinuousLinearMap :=
    funext continuousBlockToeplitz_eq_sum
  rw [heq]
  let postCLM := ContinuousLinearMap.compL ℂ
    (lp (fun _ : Fin n ↦ HardySpace) 2)
    (lp (fun _ : Fin n ↦ HardySpace) 2)
    (VecHardySpace (EuclideanSpace ℂ (Fin n)))
    (vecHardyFinEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine (continuous_comp_right
    (vecHardyFinEquiv n).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (postCLM.continuous.comp ?_)
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  let post_i := ContinuousLinearMap.compL ℂ
    HardySpace HardySpace (lp (fun _ : Fin n ↦ HardySpace) 2)
    (lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 i)
  have hentry : Continuous fun A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) ↦
      continuousMatrixEntry A i j :=
    ContinuousMap.continuous_postcomp ⟨fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j,
      continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id i) j⟩
  exact (continuous_comp_right (lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 j)).comp
    (post_i.continuous.comp (continuousToeplitz.continuous.comp hentry))

end ContinuousBlockToeplitz

section CalkinCalculus

private lemma isCompactOperator_finsetSum {𝕜 E F ι : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (s : Finset ι) {f : ι → E →L[𝕜] F} (hf : ∀ i ∈ s, IsCompactOperator (f i)) :
    IsCompactOperator ⇑(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    change IsCompactOperator (⇑(f a) + ⇑(∑ i ∈ s, f i))
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For continuous matrix symbols `A, B`, the block Toeplitz semicommutator `T_A T_B - T_{AB}`
is compact. -/
theorem isCompactOperator_continuousBlockToeplitz_comp_sub {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    IsCompactOperator
      (continuousBlockToeplitz A ∘L continuousBlockToeplitz B -
        continuousBlockToeplitz (A * B)) := by
  let D := continuousBlockToeplitz A ∘L continuousBlockToeplitz B -
    continuousBlockToeplitz (A * B)
  let U := vecHardyFinEquiv n
  have hU : ⇑D =
      ⇑U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘
        ⇑(LinearIsometryEquiv.unitaryConj U D) ∘
        ⇑U.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext x; simp [LinearIsometryEquiv.unitaryConj_apply]
  change IsCompactOperator ⇑D
  rw [hU]
  refine (IsCompactOperator.clm_comp ?_ _).comp_clm _
  rw [continuousBlockToeplitz_conj_entry D]
  refine isCompactOperator_finsetSum Finset.univ fun i _ ↦
    isCompactOperator_finsetSum Finset.univ fun j _ ↦ ?_
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  refine ((?_ : IsCompactOperator _).comp_clm _).clm_comp _
  have hblk : lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 i ∘L
      LinearIsometryEquiv.unitaryConj U D ∘L
      lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j =
      ∑ k : Fin n,
        (continuousToeplitz (continuousMatrixEntry A i k) ∘L
            continuousToeplitz (continuousMatrixEntry B k j) -
          continuousToeplitz (continuousMatrixEntry A i k * continuousMatrixEntry B k j)) := by
    ext x : 1
    simp only [D, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
      LinearIsometryEquiv.unitaryConj_apply, sub_apply,
      map_sub, sum_apply]
    change vecHardyFinEquiv n (continuousBlockToeplitz A (continuousBlockToeplitz B
        ((vecHardyFinEquiv n).symm
          (lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j x)))) i -
      vecHardyFinEquiv n (continuousBlockToeplitz (A * B) ((vecHardyFinEquiv n).symm
        (lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j x))) i = _
    rw [vecHardyFinEquiv_continuousBlockToeplitz_apply,
      vecHardyFinEquiv_continuousBlockToeplitz_apply]
    simp_rw [vecHardyFinEquiv_continuousBlockToeplitz_apply, (vecHardyFinEquiv n).apply_symm_apply]
    have hinner : ∑ k : Fin n, continuousToeplitz (continuousMatrixEntry A i k)
        (∑ l : Fin n, continuousToeplitz (continuousMatrixEntry B k l)
          ((lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j x) l)) =
        ∑ k : Fin n, continuousToeplitz (continuousMatrixEntry A i k)
          (continuousToeplitz (continuousMatrixEntry B k j) x) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · change continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) j) = _
        simp [lp.single_apply]
      · intro l _ hlj
        change continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) l) = 0
        simp [lp.single_apply, hlj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have houter : ∑ l : Fin n, continuousToeplitz (continuousMatrixEntry (A * B) i l)
        ((lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j x) l) =
        continuousToeplitz (continuousMatrixEntry (A * B) i j) x := by
      rw [Finset.sum_eq_single j]
      · change continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) j) = _
        simp [lp.single_apply]
      · intro l _ hlj
        change continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) l) = 0
        simp [lp.single_apply, hlj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hinner, houter, continuousMatrixEntry_mul, map_sum, sum_apply,
      ← Finset.sum_sub_distrib]
  rw [hblk]
  exact isCompactOperator_finsetSum Finset.univ fun k _ ↦
    isCompactOperator_continuousToeplitz_comp_sub _ _

/-- A continuous-symbol block Toeplitz operator is compact if and only if its symbol is zero. -/
@[simp]
theorem isCompactOperator_continuousBlockToeplitz_iff {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)} :
    IsCompactOperator (continuousBlockToeplitz A) ↔ A = 0 := by
  refine ⟨fun hK ↦ ?_, fun h0 ↦ ?_⟩
  · ext t i j
    have hij : IsCompactOperator (continuousToeplitz (continuousMatrixEntry A i j)) := by
      have heq : ⇑(continuousToeplitz (continuousMatrixEntry A i j)) =
          ⇑(lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 i) ∘
            ⇑(LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n) (continuousBlockToeplitz A)) ∘
            ⇑(lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j) := by
        ext x : 1
        simp only [Function.comp_apply, lp.evalCLM_apply,
          LinearIsometryEquiv.unitaryConj_apply, vecHardyFinEquiv_continuousBlockToeplitz_apply,
          (vecHardyFinEquiv n).apply_symm_apply]
        rw [Finset.sum_eq_single j]
        · change _ = continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) j)
          simp [lp.single_apply]
        · intro k _ hkj
          change continuousToeplitz _ ((lp.single 2 j x : Fin n → HardySpace) k) = 0
          simp [lp.single_apply, hkj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      change IsCompactOperator ⇑(continuousToeplitz (continuousMatrixEntry A i j))
      rw [heq]
      have hK' : IsCompactOperator
          ⇑(LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n) (continuousBlockToeplitz A)) := by
        have hconj : ⇑(LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n)
              (continuousBlockToeplitz A)) =
            ⇑(vecHardyFinEquiv n).toContinuousLinearEquiv.toContinuousLinearMap ∘
              ⇑(continuousBlockToeplitz A) ∘
              ⇑(vecHardyFinEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl
        rw [hconj]
        exact (hK.comp_clm _).clm_comp _
      exact (hK'.comp_clm _).clm_comp _
    rw [isCompactOperator_continuousToeplitz_iff] at hij
    simpa using congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) hij
  · rw [h0, continuousBlockToeplitz_zero]
    exact isCompactOperator_zero

/-- The Calkin symbol `⋆`-homomorphism for continuous matrix symbols. -/
@[expose] def blockToeplitzCalkinStarAlgHom (n : ℕ) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) →⋆ₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ (VecHardySpace (EuclideanSpace ℂ (Fin n))) where
  toFun A := ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz A)
  map_one' := by
    rw [continuousBlockToeplitz_one]
    exact (ContinuousLinearMap.calkinMk ℂ _).map_one
  map_mul' A B := by
    rw [← map_mul (ContinuousLinearMap.calkinMk ℂ _), eq_comm, ContinuousLinearMap.calkinMk_eq_iff,
      ContinuousLinearMap.mul_def]
    exact isCompactOperator_continuousBlockToeplitz_comp_sub A B
  map_zero' := by
    rw [continuousBlockToeplitz_zero]
    exact (ContinuousLinearMap.calkinMk ℂ _).map_zero
  map_add' A B := by
    rw [continuousBlockToeplitz_add]
    exact (ContinuousLinearMap.calkinMk ℂ _).map_add _ _
  commutes' c := by
    have hc : algebraMap ℂ (C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) c =
        c • (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) := by
      ext t i j; simp [Algebra.algebraMap_eq_smul_one]
    rw [hc, continuousBlockToeplitz_smul, continuousBlockToeplitz_one,
      ← ContinuousLinearMap.one_def, Algebra.algebraMap_eq_smul_one,
      ← map_one (ContinuousLinearMap.calkinMk ℂ (VecHardySpace (EuclideanSpace ℂ (Fin n))))]
    exact LinearMap.map_smul
      (ContinuousLinearMap.calkinMk ℂ (VecHardySpace (EuclideanSpace ℂ (Fin n)))).toLinearMap c 1
  map_star' A := by
    rw [← star_continuousBlockToeplitz, ← ContinuousLinearMap.star_calkinMk]

theorem blockToeplitzCalkinStarAlgHom_def (n : ℕ) :
    blockToeplitzCalkinStarAlgHom n =
      { toFun := fun A ↦ ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz A)
        map_one' := (blockToeplitzCalkinStarAlgHom n).map_one'
        map_mul' := (blockToeplitzCalkinStarAlgHom n).map_mul'
        map_zero' := (blockToeplitzCalkinStarAlgHom n).map_zero'
        map_add' := (blockToeplitzCalkinStarAlgHom n).map_add'
        commutes' := (blockToeplitzCalkinStarAlgHom n).commutes'
        map_star' := (blockToeplitzCalkinStarAlgHom n).map_star' } := rfl

@[simp, grind =]
theorem blockToeplitzCalkinStarAlgHom_apply {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    blockToeplitzCalkinStarAlgHom n A =
      ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz A) := rfl

theorem blockToeplitzCalkinStarAlgHom_injective (n : ℕ) :
    Function.Injective (blockToeplitzCalkinStarAlgHom n) := by
  intro A B hab
  rw [blockToeplitzCalkinStarAlgHom_apply, blockToeplitzCalkinStarAlgHom_apply,
    ContinuousLinearMap.calkinMk_eq_iff, ← continuousBlockToeplitz_sub,
    isCompactOperator_continuousBlockToeplitz_iff, sub_eq_zero] at hab
  exact hab

end CalkinCalculus

section FredholmCriterion

private def invertibleSymbolInverse {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) where
  toFun t := ((A t).det)⁻¹ • (A t).adjugate
  continuous_toFun := by
    have hdet : Continuous fun t ↦ ((A t).det)⁻¹ :=
      (detContinuousMap A).continuous.inv₀ hA
    have hadj : Continuous fun t ↦ (A t).adjugate := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp_rw [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact continuous_const
      · exact (continuousMatrixEntry A r c).continuous
    exact hdet.smul hadj

private lemma mul_invertibleSymbolInverse {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    A * invertibleSymbolInverse A hA = 1 ∧ invertibleSymbolInverse A hA * A = 1 := by
  constructor <;> ext t i j <;> simp only [mul_apply, one_apply,
    invertibleSymbolInverse, ContinuousMap.coe_mk]
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hA t), one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hA t), one_smul]

private lemma opNorm_toEuclideanCLM_le_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y : EuclideanSpace ℂ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℂ) M x
  have hy : ‖y‖ ≤ ∑ i : Fin n, ‖y.ofLp i‖ := by
    have hsq : ‖y‖ ^ 2 ≤ (∑ i : Fin n, ‖y.ofLp i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg y,
      Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (y.ofLp i)]
  have hcoord (i : Fin n) : ‖y.ofLp i‖ ≤ (∑ j : Fin n, ‖M i j‖) * ‖x‖ := by
    have hmul : y.ofLp i = ∑ j : Fin n, M i j * x.ofLp j := by simp [y, Matrix.mulVec, dotProduct]
    rw [hmul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
  calc ‖y‖ ≤ ∑ i : Fin n, ‖y.ofLp i‖ := hy
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, ‖M i j‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma norm_toLp_two_pos_of_ne_zero {φ : C(UnitAddCircle, ℂ)} (hφ : φ ≠ 0) :
    0 < ‖ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ℂ φ‖ := by
  rw [norm_pos_iff]
  intro h0
  apply hφ
  ext t
  have hae : (φ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)] 0 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (AddCircle.haarAddCircle (T := 1)) φ,
      (Lp.eq_zero_iff_ae_eq_zero.mp h0)] with x hx1 hx2
    rw [← hx1, hx2]
  by_contra hne
  have hopen : IsOpen {x : UnitAddCircle | φ x ≠ 0} := isOpen_ne.preimage φ.continuous
  have hpos : AddCircle.haarAddCircle (T := 1) {x : UnitAddCircle | φ x ≠ 0} ≠ 0 :=
    hopen.measure_ne_zero _ ⟨t, hne⟩
  exact hpos (measure_mono_null (fun _ hx ↦ hx) (ae_iff.mp hae))

private lemma exists_trigPoly_close (φ : C(UnitAddCircle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℤ →₀ ℂ),
      ‖(∑ k ∈ c.support, c k • AddCircle.fourier (T := 1) k) - φ‖ < δ := by
  have hd : Dense (Submodule.span ℂ (Set.range
      (@AddCircle.fourier 1)) : Set C(UnitAddCircle, ℂ)) := by
    simpa [Submodule.dense_iff_topologicalClosure_eq_top] using
      (AddCircle.span_fourier_closure_eq_top (T := 1))
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ φ) δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hp_mem
  obtain ⟨c, rfl⟩ := hp_mem
  refine ⟨c, ?_⟩
  simpa [dist_eq_norm, Finsupp.sum, norm_sub_rev] using hp_dist

private lemma tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_continuousBlockToeplitz_wavepacket_le {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) {t₀ : UnitAddCircle}
    {v : EuclideanSpace ℂ (Fin n)} (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (A t₀) v = 0)
    {ε δ C_A : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hCA : 0 ≤ C_A)
    (hCA_le : ∀ t, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t)‖ ≤ C_A)
    {φ : C(UnitAddCircle, ℝ)}
    (hφ_supp : ∀ t, ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t - A t₀)‖ → φ t = 0)
    {p : C(UnitAddCircle, ℂ)}
    (hp_diff : ∀ t, ‖p t - (φ t : ℂ)‖ ≤ δ)
    (q : HardySpace) (hq : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ‖(q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ = ‖p t‖)
    (g : VecHardySpace (EuclideanSpace ℂ (Fin n)))
    (hg : (g : Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1)))
      =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ (q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t • v) :
    ‖continuousBlockToeplitz A g‖ ≤
      ε * ‖v‖ * ‖ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ℂ p‖ +
        C_A * δ * ‖v‖ := by
  let μ := AddCircle.haarAddCircle (T := 1)
  have hproj : ‖continuousBlockToeplitz A g‖ ≤
      ‖ContinuousLinearMap.strongDecomposableOp μ (matrixOpField (continuousMatrixLpSymbol A))
        (isStronglyMeasurableOpField_matrixOpField _) g.val‖ := by
    rw [continuousBlockToeplitz_def, blockToeplitz_apply]
    exact ((vecHardySubmodule (EuclideanSpace ℂ (Fin n))).orthogonalProjectionOnto.le_opNorm
      (ContinuousLinearMap.strongDecomposableOp μ (matrixOpField (continuousMatrixLpSymbol A))
        (isStronglyMeasurableOpField_matrixOpField _) g.val)).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (vecHardySubmodule (EuclideanSpace ℂ (Fin n))).orthogonalProjectionOnto_norm_le)
  refine hproj.trans ?_
  set M_A := ContinuousLinearMap.strongDecomposableOp μ (matrixOpField (continuousMatrixLpSymbol A))
    (isStronglyMeasurableOpField_matrixOpField _) g.val
  have hae (i j : Fin n) : ⇑(continuousMatrixLpSymbol A i j) =ᵐ[μ] fun t ↦ A t i j :=
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (continuousMatrixEntry A i j)
  have hM : ⇑M_A =ᵐ[μ] fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A t)
      ((q : Lp ℂ 2 μ) t • v) := by
    filter_upwards [ContinuousLinearMap.strongDecomposableOp_apply_ae
        (matrixOpField (continuousMatrixLpSymbol A))
        (isStronglyMeasurableOpField_matrixOpField _) g.val,
      hg, ae_all_iff.mpr fun k : Fin n × Fin n ↦ hae k.1 k.2] with t h1 h2 hmat
    rw [h1, h2, matrixOpField_apply]
    have hmeq : (Matrix.of fun i j ↦ continuousMatrixLpSymbol A i j t) = A t :=
      Matrix.ext fun i j ↦ hmat (i, j)
    rw [hmeq]
  have hpt : ∀ᵐ t ∂μ, ‖M_A t‖ ≤ ε * ‖v‖ * ‖p t‖ + C_A * δ * ‖v‖ := by
    filter_upwards [hM, hq] with t ht hqt
    rw [ht, map_smul, norm_smul, hqt]
    by_cases hU : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t - A t₀)‖ < ε
    · have hAv : Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) v =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (A t - A t₀) v := by
        rw [map_sub, sub_apply, hv, sub_zero]
      have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) v‖ ≤ ε * ‖v‖ := by
        rw [hAv]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hU.le (norm_nonneg _))
      calc ‖p t‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) v‖
          ≤ ‖p t‖ * (ε * ‖v‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ε * ‖v‖ * ‖p t‖ := by ring
        _ ≤ ε * ‖v‖ * ‖p t‖ + C_A * δ * ‖v‖ := le_add_of_nonneg_right (by positivity)
    · have hφ0 : φ t = 0 := hφ_supp t (not_lt.mp hU)
      have hpδ : ‖p t‖ ≤ δ := by simpa [hφ0] using hp_diff t
      have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) v‖ ≤ C_A * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hCA_le t) (norm_nonneg _))
      calc ‖p t‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) v‖
          ≤ δ * (C_A * ‖v‖) := mul_le_mul hpδ hle (norm_nonneg _) hδ
        _ = C_A * δ * ‖v‖ := by ring
        _ ≤ ε * ‖v‖ * ‖p t‖ + C_A * δ * ‖v‖ := le_add_of_nonneg_left (by positivity)
  let pNorm : C(UnitAddCircle, ℝ) := ⟨fun t ↦ ‖p t‖, p.continuous.norm⟩
  let pNormLp : Lp ℝ 2 μ := ContinuousMap.toLp (E := ℝ) 2 μ ℝ pNorm
  let cLp : Lp ℝ 2 μ := Lp.const 2 μ (C_A * δ * ‖v‖)
  let rhs : Lp ℝ 2 μ := (ε * ‖v‖) • pNormLp + cLp
  have hrhs_ae : ⇑rhs =ᵐ[μ] fun t ↦ ε * ‖v‖ * ‖p t‖ + C_A * δ * ‖v‖ := by
    filter_upwards [Lp.coeFn_add ((ε * ‖v‖) • pNormLp) cLp,
      Lp.coeFn_smul (ε * ‖v‖) pNormLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ pNorm,
      Lp.coeFn_const 2 μ (C_A * δ * ‖v‖)] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    rfl
  have hmono : eLpNorm (⇑M_A) 2 μ ≤ eLpNorm (⇑rhs) 2 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable M_A) ?_
    filter_upwards [hpt, hrhs_ae] with t ht1 ht2
    rw [Real.norm_of_nonneg (ht2 ▸ add_nonneg (by positivity) (by positivity)), ht2]
    exact ht1
  have hnorm_le : ‖M_A‖ ≤ ‖rhs‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hmono
  refine hnorm_le.trans ((norm_add_le _ _).trans ?_)
  have hpNorm_le : ‖pNormLp‖ ≤ ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable pNormLp) ?_)
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ pNorm,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ p] with t h1 h2
    rw [h1, h2]; simp [pNorm]
  have h1 : ‖(ε * ‖v‖) • pNormLp‖ ≤ ε * ‖v‖ * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hpNorm_le (by positivity)
  have h2 : ‖cLp‖ ≤ C_A * δ * ‖v‖ := by
    have hp : cLp = ContinuousMap.toLp (E := ℝ) 2 μ ℝ
        (ContinuousMap.const UnitAddCircle (C_A * δ * ‖v‖)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 μ (C_A * δ * ‖v‖),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
          (ContinuousMap.const UnitAddCircle (C_A * δ * ‖v‖))] with t ha hb
      rw [ha, hb]; rfl
    rw [hp]
    have hle := ContinuousLinearMap.le_of_opNorm_le _
      (ContinuousMap.toLp_norm_le (p := 2) μ (𝕜 := ℝ))
      (ContinuousMap.const UnitAddCircle (C_A * δ * ‖v‖))
    refine hle.trans ?_
    have hμ : measureUnivNNReal μ = 1 :=
      ENNReal.coe_injective (by rw [coe_measureUnivNNReal, ENNReal.coe_one]; exact measure_univ)
    have hcnst : ‖ContinuousMap.const UnitAddCircle (C_A * δ * ‖v‖)‖ ≤ C_A * δ * ‖v‖ :=
      (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hCA hδ) (norm_nonneg v))).mpr fun _ ↦
        (Real.norm_of_nonneg (mul_nonneg (mul_nonneg hCA hδ) (norm_nonneg v))).le
    rw [hμ, NNReal.coe_one, Real.one_rpow, one_mul]
    exact hcnst
  linarith

private lemma tendsto_compact_wavepacket_zero {m : ℕ}
    (K : VecHardySpace (EuclideanSpace ℂ (Fin (m + 1))) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin (m + 1))))
    (hK : IsCompactOperator ⇑K) (v : EuclideanSpace ℂ (Fin (m + 1))) (c : ℤ →₀ ℂ) (M : ℕ) :
    Tendsto (fun r ↦ K ((vecHardyFinEquiv (m + 1)).symm
      ⟨fun i ↦ v i • ∑ k ∈ c.support, c k • hardyBasis (r + (k + (M : ℤ)).toNat),
        Memℓp.all _⟩))
      atTop (𝓝 0) := by
  let K' : lp (fun _ : Fin (m + 1) ↦ HardySpace) 2 →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin (m + 1))) :=
    K ∘L (vecHardyFinEquiv (m + 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K_i (i : Fin (m + 1)) : HardySpace →L[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin (m + 1))) :=
    K' ∘L lp.singleContinuousLinearMap ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 i
  have hKi_comp (i : Fin (m + 1)) : IsCompactOperator ⇑(K_i i) := by
    change IsCompactOperator (⇑K ∘ ⇑(
      (vecHardyFinEquiv (m + 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        lp.singleContinuousLinearMap ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 i))
    exact hK.comp_clm _
  have hKi_tendsto (i : Fin (m + 1)) (d : ℕ) :
      Tendsto (fun r ↦ ‖K_i i (hardyBasis (r + d))‖) atTop (𝓝 0) := by
    have h := (hardyBasis.tendsto_compact_comp_finiteReflection_apply
      (K_i i) (hKi_comp i) (hardyBasis 0)).congr fun s ↦ by
      have h0 : hardyBasis 0 = hardyBasis ((0 : Fin (s + 1)) : ℕ) := rfl
      rw [h0, HilbertBasis.finiteReflection_basis, Fin.val_rev, Fin.val_zero,
        Nat.zero_add, Nat.add_sub_cancel]
    simpa only [norm_zero, Function.comp_apply] using (h.comp (tendsto_add_atTop_nat d)).norm
  have hnorm_le (r : ℕ) :
      ‖K ((vecHardyFinEquiv (m + 1)).symm
        ⟨fun i ↦ v i • ∑ k ∈ c.support, c k • hardyBasis (r + (k + (M : ℤ)).toNat),
          Memℓp.all _⟩)‖ ≤
        ∑ i : Fin (m + 1), ∑ k ∈ c.support,
          ‖v i * c k‖ * ‖K_i i (hardyBasis (r + (k + (M : ℤ)).toNat))‖ := by
    have hvq : (⟨fun i ↦ v i • ∑ k ∈ c.support, c k • hardyBasis (r + (k + (M : ℤ)).toNat),
        Memℓp.all _⟩ : lp (fun _ : Fin (m + 1) ↦ HardySpace) 2) =
        ∑ i : Fin (m + 1), ∑ k ∈ c.support,
          (v i * c k) •
            lp.singleContinuousLinearMap ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 i
              (hardyBasis (r + (k + (M : ℤ)).toNat)) := by
      apply lp.ext; funext i
      rw [lp_finsetSum_apply]
      simp only [lp_finsetSum_apply, FunLike.coe_smul, lp.singleContinuousLinearMap_apply]
      rw [Finset.sum_eq_single i]
      · change v i • ∑ k ∈ c.support, c k • hardyBasis (r + (k + (M : ℤ)).toNat) =
            ∑ k ∈ c.support, (v i * c k) •
              ((lp.single 2 i (hardyBasis (r + (k + (M : ℤ)).toNat)) :
                Fin (m + 1) → HardySpace) i)
        simp only [lp.single_apply, Pi.single_eq_same, Finset.smul_sum, mul_smul]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        change (v i' * c k) •
          ((lp.single 2 i' (hardyBasis (r + (k + (M : ℤ)).toNat)) :
            Fin (m + 1) → HardySpace) i) = 0
        simp [lp.single_apply, hi'.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    change ‖K' _‖ ≤ _
    rw [hvq, map_sum K']
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_sum K']
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [map_smul K', norm_smul]
    rfl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsum_lim : Tendsto (fun r ↦ ∑ i : Fin (m + 1), ∑ k ∈ c.support,
      ‖v i * c k‖ * ‖K_i i (hardyBasis (r + (k + (M : ℤ)).toNat))‖) atTop (𝓝 0) := by
    have hzero : (∑ _i : Fin (m + 1), ∑ _k ∈ c.support, (0 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [← hzero]
    refine tendsto_finset_sum' Finset.univ fun i _ ↦
      tendsto_finset_sum' c.support fun k _ ↦ ?_
    simpa only [mul_zero] using (hKi_tendsto i (k + (M : ℤ)).toNat).const_mul ‖v i * c k‖
  exact squeeze_zero (fun r ↦ norm_nonneg _) hnorm_le hsum_lim

private lemma calkinMk_continuousBlockToeplitz_mul_eq_one {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (hAB : A * B = 1) :
    ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz A) *
      ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz B) = 1 := by
  change blockToeplitzCalkinStarAlgHom n A * blockToeplitzCalkinStarAlgHom n B = 1
  rw [← map_mul (blockToeplitzCalkinStarAlgHom n) A B, hAB,
    map_one (blockToeplitzCalkinStarAlgHom n)]

/-- **Gohberg--Krein block Fredholm criterion**: `continuousBlockToeplitz A` is Fredholm on
`VecHardySpace (EuclideanSpace ℂ (Fin n))` if and only if `(A t).det ≠ 0` for every
`t : UnitAddCircle`. -/
theorem isFredholm_continuousBlockToeplitz_iff {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)} :
    (continuousBlockToeplitz A).IsFredholm ↔ ∀ t : UnitAddCircle, (A t).det ≠ 0 := by
  refine ⟨fun hF ↦ ?_, fun hA ↦ ?_⟩
  · by_contra! hzero
    obtain ⟨t₀, ht₀⟩ := hzero
    cases n with
    | zero => simp at ht₀
    | succ m =>
      obtain ⟨v_raw, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [ht₀])
      let v : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 v_raw
      have hv0 : v ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
      have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hv_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) (A t₀) v = 0 := by
        ext i; simp [v, hv_eq]
      obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm.mpr hF
      obtain ⟨S, hS⟩ := ContinuousLinearMap.calkinMk_surjective u.inv
      let K := S ∘L continuousBlockToeplitz A - 1
      have hK : IsCompactOperator ⇑K :=
        ContinuousLinearMap.calkinMk_mul_eq_one_iff.mp (by rw [hS, ← hu, u.inv_val])
      let C_A : ℝ := 1 + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖continuousMatrixEntry A i j‖
      have hCA_pos : 0 < C_A := by positivity
      have hCA_le (t : UnitAddCircle) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t)‖ ≤ C_A := by
        refine (opNorm_toEuclideanCLM_le_sum (A t)).trans ?_
        have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖A t i j‖ ≤
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖continuousMatrixEntry A i j‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (continuousMatrixEntry A i j).norm_coe_le_norm t
        linarith
      let Snorm : ℝ := ‖S‖ + 1
      have hSn : 0 < Snorm := by positivity
      let ε : ℝ := 1 / (8 * Snorm)
      have hε : 0 < ε := by positivity
      let U : Set UnitAddCircle := {t | ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A t - A t₀)‖ < ε}
      have hU_open : IsOpen U := isOpen_lt
        ((Matrix.continuous_toEuclideanCLM.comp (A.continuous.sub continuous_const)).norm)
        continuous_const
      have ht₀_U : t₀ ∈ U := by simpa [U] using hε
      obtain ⟨φ, hφ_zero, hφ_one, _⟩ := exists_continuous_zero_one_of_isClosed
        hU_open.isClosed_compl (isClosed_singleton (x := t₀))
        (Set.disjoint_singleton_right.mpr (not_not.mpr ht₀_U))
      let φC : C(UnitAddCircle, ℂ) :=
        ⟨fun t ↦ (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
      have hφ_ne : φC ≠ 0 := fun h ↦ by
        have h1 : φ t₀ = 1 := hφ_one (Set.mem_singleton t₀)
        have := congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t₀) h
        simp [φC, h1] at this
      let μ := AddCircle.haarAddCircle (T := 1)
      let c₂ : ℝ := ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ φC‖
      have hc₂ : 0 < c₂ := norm_toLp_two_pos_of_ne_zero hφ_ne
      let δ : ℝ := min (c₂ / 2) (c₂ / (8 * Snorm * C_A))
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      obtain ⟨c, hc⟩ := exists_trigPoly_close φC hδ
      let p : C(UnitAddCircle, ℂ) := ∑ k ∈ c.support, c k • AddCircle.fourier (T := 1) k
      have hp_diff (t : UnitAddCircle) : ‖p t - (φ t : ℂ)‖ ≤ δ :=
        ((p - φC).norm_coe_le_norm t).trans hc.le
      have hp_l2_diff : ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p -
          ContinuousMap.toLp (E := ℂ) 2 μ ℂ φC‖ ≤ δ := by
        rw [← map_sub]
        have hle := ContinuousLinearMap.le_of_opNorm_le _
          (ContinuousMap.toLp_norm_le (p := 2) (E := ℂ) μ (𝕜 := ℂ)) (p - φC)
        refine hle.trans ?_
        have hμ : measureUnivNNReal μ = 1 :=
          ENNReal.coe_injective (by rw [coe_measureUnivNNReal, ENNReal.coe_one]; exact measure_univ)
        rw [hμ, NNReal.coe_one, Real.one_rpow, one_mul]
        exact hc.le
      have hp_l2_lower : c₂ / 2 ≤ ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖ := by
        have htri := norm_sub_norm_le (ContinuousMap.toLp (E := ℂ) 2 μ ℂ φC)
          (ContinuousMap.toLp (E := ℂ) 2 μ ℂ p)
        rw [norm_sub_rev] at htri
        linarith [htri.trans hp_l2_diff, min_le_left (c₂ / 2) (c₂ / (8 * Snorm * C_A))]
      have hp_l2_upper : ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖ ≤ 2 * c₂ := by
        have htri := norm_add_le (ContinuousMap.toLp (E := ℂ) 2 μ ℂ p -
          ContinuousMap.toLp (E := ℂ) 2 μ ℂ φC) (ContinuousMap.toLp (E := ℂ) 2 μ ℂ φC)
        simp only [sub_add_cancel] at htri
        linarith [hp_l2_diff, min_le_left (c₂ / 2) (c₂ / (8 * Snorm * C_A))]
      let M : ℕ := 1 + c.support.sup Int.natAbs
      have hM (k : ℤ) (hk : k ∈ c.support) : (↑(k + (M : ℤ)).toNat : ℤ) = k + (M : ℤ) := by
        have hle : k.natAbs ≤ c.support.sup Int.natAbs := Finset.le_sup hk
        have h0 : 0 ≤ k + (M : ℤ) := by omega
        exact Int.toNat_of_nonneg h0
      let q : ℕ → HardySpace := fun r ↦
        ∑ k ∈ c.support, c k • hardyBasis (r + (k + (M : ℤ)).toNat)
      have hq_ae (r : ℕ) : ((q r : HardySpace) : Lp ℂ 2 μ) =ᵐ[μ]
          fun t ↦ AddCircle.fourier (T := 1) ((r : ℤ) + (M : ℤ)) t * p t := by
        have hterm (k : ℤ) (hk : k ∈ c.support) :
            (c k • (hardyBasis (r + (k + (M : ℤ)).toNat) : Lp ℂ 2 μ) : Lp ℂ 2 μ) =ᵐ[μ]
              fun t ↦ c k * (AddCircle.fourier (T :=
                  1) ((r : ℤ) + (M : ℤ)) t * AddCircle.fourier (T := 1) k t) := by
          filter_upwards [Lp.coeFn_smul (c k) (hardyBasis (r + (k + (M : ℤ)).toNat) : Lp ℂ 2 μ),
            AddCircle.coeFn_fourierLp (T := 1) 2 ((r + (k + (M : ℤ)).toNat : ℕ) : ℤ)] with t hs hf
          rw [hs, Pi.smul_apply, smul_eq_mul, coe_hardyBasis, AddCircle.coe_fourierBasis, hf]
          have heq : (((r + (k + (M : ℤ)).toNat : ℕ) : ℤ)) = (r : ℤ) + (M : ℤ) + k := by
            push_cast; rw [hM k hk]; ring
          rw [heq, AddCircle.fourier_add]
        have hsum := Lp.coeFn_fun_finsetSum c.support (fun k ↦
          c k • (hardyBasis (r + (k + (M : ℤ)).toNat) : Lp ℂ 2 μ))
        have hall : ∀ᵐ t ∂μ, ∀ k ∈ c.support,
            (c k • (hardyBasis (r + (k + (M : ℤ)).toNat) : Lp ℂ 2 μ)) t =
              c k * (AddCircle.fourier (T := 1) ((r : ℤ) + (M : ℤ)) t * AddCircle.fourier (T :=
                  1) k t) :=
          (ae_ball_iff c.support.countable_toSet).mpr hterm
        filter_upwards [hsum, hall] with t hst hkt
        have hco : ((q r : HardySpace) : Lp ℂ 2 μ) =
            ∑ k ∈ c.support, c k • (hardyBasis (r + (k + (M : ℤ)).toNat) : Lp ℂ 2 μ) := by
          simp only [q, Submodule.coe_sum, Submodule.coe_smul]
        rw [hco, hst]
        dsimp only [p]
        rw [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hkt k hk, smul_apply, smul_eq_mul]; ring
      have hq_norm (r : ℕ) : ‖q r‖ = ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖ := by
        change ‖((q r : HardySpace) : Lp ℂ 2 μ)‖ = ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [hq_ae r, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ p] with t h1 h2
        rw [h1, h2, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
      have hq_norm_ae (r : ℕ) : ∀ᵐ t ∂μ, ‖((q r : HardySpace) : Lp ℂ 2 μ) t‖ = ‖p t‖ := by
        filter_upwards [hq_ae r] with t ht
        rw [ht, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
      let g : ℕ → VecHardySpace (EuclideanSpace ℂ (Fin (m + 1))) := fun r ↦
        (vecHardyFinEquiv (m + 1)).symm ⟨fun i ↦ v i • q r, Memℓp.all _⟩
      have hg_norm (r : ℕ) : ‖g r‖ = ‖q r‖ * ‖v‖ := by
        have h2 : ‖g r‖ ^ 2 = (‖q r‖ * ‖v‖) ^ 2 := by
          have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
          have hn := lp.norm_rpow_eq_tsum hp ((vecHardyFinEquiv (m + 1)) (g r))
          rw [LinearIsometryEquiv.norm_map] at hn
          have hn' : ‖g r‖ ^ 2 = ∑ i : Fin (m + 1), ‖v i • q r‖ ^ 2 := by
            simpa [g, tsum_fintype] using hn
          rw [hn']
          simp_rw [norm_smul, mul_pow, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h2
      have hg_ae (r : ℕ) :
          ((g r : VecHardySpace (EuclideanSpace ℂ (Fin (m + 1)))) :
              Lp (EuclideanSpace ℂ (Fin (m + 1))) 2 μ) =ᵐ[μ]
            fun t ↦ (q r : Lp ℂ 2 μ) t • v := by
        have hcomp (i : Fin (m + 1)) : ∀ᵐ t ∂μ,
            ((g r : VecHardySpace (EuclideanSpace ℂ (Fin (m + 1)))) :
              Lp (EuclideanSpace ℂ (Fin (m + 1))) 2 μ) t i = (q r : Lp ℂ 2 μ) t * v i := by
          filter_upwards [vecHardyFinEquiv_apply_ae (m + 1) (g r) i,
            Lp.coeFn_smul (v i) (q r : Lp ℂ 2 μ)] with t ht hs
          have hi : ((vecHardyFinEquiv (m + 1)) (g r) i : Lp ℂ 2 μ) =
              v i • (q r : Lp ℂ 2 μ) := by
            simp [g]
          rw [← ht, hi, hs, Pi.smul_apply, smul_eq_mul, mul_comm]
        filter_upwards [ae_all_iff.mpr hcomp] with t ht
        ext i; exact ht i
      have hKg_lower (r : ℕ) : (c₂ / 8) * ‖v‖ ≤ ‖K (g r)‖ := by
        have hsplit : g r = S (continuousBlockToeplitz A (g r)) - K (g r) := by
          simp [K]
        have hTA := norm_continuousBlockToeplitz_wavepacket_le A hv_clm hε.le hδ.le hCA_pos.le
          hCA_le (fun t ht ↦ hφ_zero (by simpa [U] using ht)) hp_diff (q r) (hq_norm_ae r)
          (g r) (hg_ae r)
        have hS_bound : ‖S (continuousBlockToeplitz A (g r))‖ ≤
            Snorm * (ε * ‖v‖ * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖ + C_A * δ * ‖v‖) := by
          refine (S.le_opNorm _).trans ?_
          refine mul_le_mul (by linarith [norm_nonneg S]) hTA (norm_nonneg _) hSn.le
        have ht1 : Snorm * (ε * ‖v‖ * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖) ≤
            (c₂ / 4) * ‖v‖ := by
          have hSe : Snorm * ε = 1 / 8 := by simp [ε, Snorm]; field_simp
          calc Snorm * (ε * ‖v‖ * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖)
              = (Snorm * ε) * ‖v‖ * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖ := by ring
            _ ≤ (1 / 8) * ‖v‖ * (2 * c₂) := by
                rw [hSe]
                exact mul_le_mul_of_nonneg_left hp_l2_upper (by positivity)
            _ = (c₂ / 4) * ‖v‖ := by ring
        have ht2 : Snorm * (C_A * δ * ‖v‖) ≤ (c₂ / 8) * ‖v‖ := by
          have hδ2 : δ ≤ c₂ / (8 * Snorm * C_A) := min_le_right _ _
          calc Snorm * (C_A * δ * ‖v‖)
              = (Snorm * C_A) * δ * ‖v‖ := by ring
            _ ≤ (Snorm * C_A) * (c₂ / (8 * Snorm * C_A)) * ‖v‖ := by
                gcongr
            _ = (c₂ / 8) * ‖v‖ := by field_simp [hSn.ne', hCA_pos.ne']
        have hlow : (c₂ / 2) * ‖v‖ ≤ ‖g r‖ := by
          rw [hg_norm, hq_norm]; exact mul_le_mul_of_nonneg_right hp_l2_lower hvnorm.le
        have htri : ‖g r‖ ≤ ‖S (continuousBlockToeplitz A (g r))‖ + ‖K (g r)‖ := by
          simpa only [← hsplit] using norm_sub_le (S (continuousBlockToeplitz A (g r))) (K (g r))
        nlinarith [mul_add Snorm (ε * ‖v‖ * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℂ p‖) (C_A * δ * ‖v‖)]
      have hKg_lim : Tendsto (fun r ↦ K (g r)) atTop (𝓝 0) :=
        tendsto_compact_wavepacket_zero K hK v c M
      have hpos : 0 < (c₂ / 8) * ‖v‖ := mul_pos (div_pos hc₂ (by norm_num)) hvnorm
      obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp hKg_lim.norm) ((c₂ / 8) * ‖v‖) hpos
      have hr0 := hr r le_rfl
      rw [Real.dist_eq, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hr0
      exact (hKg_lower r).not_gt hr0
  · let B := invertibleSymbolInverse A hA
    have hmul := mul_invertibleSymbolInverse A hA
    exact ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm.mp
      ⟨⟨ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz A),
        ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz B),
        calkinMk_continuousBlockToeplitz_mul_eq_one A B hmul.1,
        calkinMk_continuousBlockToeplitz_mul_eq_one B A hmul.2⟩, rfl⟩

end FredholmCriterion

end PaperLib.BlockToeplitz
end
end
