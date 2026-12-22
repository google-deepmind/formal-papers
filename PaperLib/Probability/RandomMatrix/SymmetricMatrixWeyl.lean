/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SymCoord
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue

import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylDensity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weyl Pushforward Proportionality and Positive-Orthant Symmetrization on Symmetric Matrices

This module bridges `TauCeti.symmetricLebesgue m` on
`selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` with the Weyl Jacobian identity on real
symmetric coordinates from `PaperLib.Probability.RandomMatrixUniversality.BGG.WeylDensity` and
provides `m!`-fold permutation symmetrization over the strictly decreasing positive cone:

* `ProbabilityTheory.symmMeasEquivSymCoord`: measure-preserving equivalence identifying
  `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` under `TauCeti.symmetricLebesgue m` with
  Lebesgue volume on `(Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ)`.
* `ProbabilityTheory.exists_pos_lintegral_orderedEigenvalues_symmetricLebesgue`: proves under
  standard Lean axioms that for every `1 ≤ m`, pushing `TauCeti.symmetricLebesgue m` forward along
  the nonincreasing eigenvalue map equals a positive finite constant `K` times Lebesgue measure on
  `{x : Fin m → ℝ | StrictAnti x}` weighted by `∏_{i < j} (x i - x j)`.
* `ProbabilityTheory.lintegral_posOrthant_eq_factorial_mul_strictAnti` and
  `ProbabilityTheory.integral_posOrthant_eq_factorial_mul_strictAnti`: partition of `(0, ∞)^m`
  (up to the null coincidence diagonal) into `m!` disjoint strictly decreasing permuted chambers.

## Formalization notes

None.

## References

* Armine Bagyan, Donald Richards, *Hoffmann-J{\o}rgensen Inequalities for Random Walks on the
  Cone of Positive Definite Matrices*, arXiv:2206.10138 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Measure-Preserving Equivalence with Real Symmetric Coordinates -/

/-- Measure-preserving measurable equivalence between
`selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)` and real symmetric coordinates
`(Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ)`. -/
def symmMeasEquivSymCoord (m : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ≃ᵐ
      (Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ) :=
  (TauCeti.symmetricCoordinatesMeasurableEquiv m).trans (upperEquivSymCoord m)

/-- Definitional expansion of `ProbabilityTheory.symmMeasEquivSymCoord`. -/
theorem symmMeasEquivSymCoord_def (m : ℕ) :
    symmMeasEquivSymCoord m =
      (TauCeti.symmetricCoordinatesMeasurableEquiv m).trans (upperEquivSymCoord m) := by
  unfold symmMeasEquivSymCoord
  rfl

/-- Coordinate action of `ProbabilityTheory.symmMeasEquivSymCoord`. -/
theorem symmMeasEquivSymCoord_apply {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    symmMeasEquivSymCoord m A =
      (fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) ℝ) i i,
        fun p : {ij : Fin m × Fin m // ij.1 < ij.2} ↦
          (A : Matrix (Fin m) (Fin m) ℝ) p.val.1 p.val.2) := by
  rw [symmMeasEquivSymCoord_def, MeasurableEquiv.trans_apply, upperEquivSymCoord_apply,
    TauCeti.symmetricCoordinatesMeasurableEquiv_coe]
  simp [TauCeti.symmetricCoordinates_apply]

/-- `realSymOfCoord` recovers the underlying matrix of `A` from `symmMeasEquivSymCoord m A`. -/
@[simp]
theorem realSymOfCoord_symmMeasEquivSymCoord {m : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    realSymOfCoord (symmMeasEquivSymCoord m A) = (A : Matrix (Fin m) (Fin m) ℝ) := by
  have hsym : symmMeasEquivSymCoord m A = symCoordOfReal (A : Matrix (Fin m) (Fin m) ℝ) := by
    rw [symmMeasEquivSymCoord_apply, symCoordOfReal_def]
  rw [hsym]
  exact realSymOfCoord_symCoordOfReal (selfAdjoint.isHermitian_coe A)

/-- `symmMeasEquivSymCoord m` preserves `TauCeti.symmetricLebesgue m` to Lebesgue volume. -/
theorem measurePreserving_symmMeasEquivSymCoord (m : ℕ) :
    MeasurePreserving (symmMeasEquivSymCoord m) (TauCeti.symmetricLebesgue m) volume := by
  have h1 : MeasurePreserving (TauCeti.symmetricCoordinatesMeasurableEquiv m)
      (TauCeti.symmetricLebesgue m) volume := by
    simpa only [TauCeti.symmetricCoordinatesMeasurableEquiv_coe] using
      TauCeti.measurePreserving_symmetricCoordinates m
  exact (measurePreserving_upperEquivSymCoord_volume m).comp h1

/-! ### Unnormalized Weyl Integration Formula via Cayley Charts -/

private lemma trace_sq_realSymOfCoord_eq_sum_eig_sq {m : ℕ}
    (c : (Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ)) :
    (realSymOfCoord c ^ 2).trace =
      ∑ i : Fin m,
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) i) ^ 2 := by
  obtain ⟨V, hV⟩ := exists_orthogonal_diag_realIncreasingEigenvalues
    (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hVtV : V.valᵀ * V.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp V.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  set y : Fin m → ℝ :=
    realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  conv_lhs => rw [sq, hV]
  calc ((V.val * Matrix.diagonal y * V.valᵀ) * (V.val * Matrix.diagonal y * V.valᵀ)).trace
      = (V.val * Matrix.diagonal y * (V.valᵀ * V.val) * Matrix.diagonal y * V.valᵀ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (V.val * Matrix.diagonal y * Matrix.diagonal y * V.valᵀ).trace := by
        rw [hVtV, Matrix.mul_one]
    _ = (V.valᵀ * V.val * Matrix.diagonal y * Matrix.diagonal y).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal y * Matrix.diagonal y).trace := by rw [hVtV, one_mul]
    _ = ∑ i : Fin m, (y i) ^ 2 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ (sq (y i)).symm

/-- **Weyl Pushforward Proportionality for Symmetric Matrices (`1 ≤ m`)**: pushing
`TauCeti.symmetricLebesgue m` forward along the nonincreasing eigenvalue map yields a positive
finite constant `K` times Lebesgue measure on `{x : Fin m → ℝ | StrictAnti x}` weighted by
`∏_{i < j} (x i - x j)`. -/
theorem exists_pos_lintegral_orderedEigenvalues_symmetricLebesgue {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ≥0∞, (0 < K ∧ K ≠ ⊤) ∧
      ∀ {F : (Fin m → ℝ) → ℝ≥0∞}, Measurable F →
        ∫⁻ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
            F (fun i : Fin m ↦
              (selfAdjoint.isHermitian_coe A).eigenvalues₀ (i.cast (Fintype.card_fin m).symm))
            ∂(TauCeti.symmetricLebesgue m) =
          K * ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
            ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) * F x ∂volume := by
  let K : ℝ≥0∞ := cayleyJacIntegral m * (weylHaarFiberConst m)⁻¹
  obtain ⟨hW_pos, hW_top⟩ := weylHaarFiberConst_pos_and_ne_top hm
  obtain ⟨hJ_pos, hJ_top⟩ := cayleyJacIntegral_pos_and_ne_top hm
  have hK_pos : 0 < K := ENNReal.mul_pos hJ_pos.ne' (ENNReal.inv_ne_zero.mpr hW_top)
  have hK_top : K ≠ ⊤ := ENNReal.mul_ne_top hJ_top (ENNReal.inv_ne_top.mpr hW_pos.ne')
  refine ⟨K, ⟨hK_pos, hK_top⟩, fun {F} hF ↦ ?_⟩
  let eigC : (Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ) → (Fin m → ℝ) :=
    fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  let revE : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) Fin.revPerm
  have hrev_app (y : Fin m → ℝ) (i : Fin m) : revE y i = y i.rev := by
    change Equiv.piCongrLeft (fun _ : Fin m ↦ ℝ) Fin.revPerm y i = y i.rev
    simp [Equiv.piCongrLeft, Fin.revPerm]
  have hmp_rev : MeasurePreserving revE volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) Fin.revPerm
  have heig_A (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
      (fun i : Fin m ↦ (selfAdjoint.isHermitian_coe A).eigenvalues₀
          (i.cast (Fintype.card_fin m).symm)) =
        revE (eigC (symmMeasEquivSymCoord m A)) := by
    have haux (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian)
        (hBA : B = (A : Matrix (Fin m) (Fin m) ℝ)) :
        (fun i : Fin m ↦ (selfAdjoint.isHermitian_coe A).eigenvalues₀
            (i.cast (Fintype.card_fin m).symm)) =
          revE (realIncreasingEigenvalues B hB) := by
      subst hBA
      ext i
      rw [hrev_app, realIncreasingEigenvalues_def]
      dsimp only
      rw [Fin.rev_rev]
    exact haux _ _ (realSymOfCoord_symmMeasEquivSymCoord A)
  have hLHS_vol :
      ∫⁻ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
          F (fun i : Fin m ↦
            (selfAdjoint.isHermitian_coe A).eigenvalues₀ (i.cast (Fintype.card_fin m).symm))
          ∂(TauCeti.symmetricLebesgue m) =
        ∫⁻ c : (Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ),
          F (revE (eigC c)) ∂volume := by
    have hcongr :
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          F (fun i : Fin m ↦ (selfAdjoint.isHermitian_coe A).eigenvalues₀
            (i.cast (Fintype.card_fin m).symm))) =
          fun A ↦ F (revE (eigC (symmMeasEquivSymCoord m A))) :=
      funext fun A ↦ congrArg F (heig_A A)
    rw [hcongr]
    dsimp only [eigC]
    simpa only [Function.comp_apply] using
      (measurePreserving_symmMeasEquivSymCoord m).lintegral_comp
        (hF.comp (revE.measurable.comp (continuous_realIncreasingEigenvalues m).measurable))
  let C_const : ℝ := goeMatrixDensityConst m
  have hC_pos : 0 < C_const := goeMatrixDensityConst_pos hm
  let G : (Fin m → ℝ) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal C_const⁻¹ * ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2)) *
      F (revE y)
  have hG_meas : Measurable G :=
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2))))).mul
      (hF.comp revE.measurable)
  have hdens_meas :
      Measurable (fun c : (Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ) ↦
        ENNReal.ofReal (goeMatrixDensityConst m *
          Real.exp (-(m : ℝ) / 4 * (realSymOfCoord c ^ 2).trace))) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp
          ((continuous_realSymOfCoord m).pow 2)))))).measurable)
  have hLHS_goe :
      ∫⁻ c : (Fin m → ℝ) × ({ij : Fin m × Fin m // ij.1 < ij.2} → ℝ),
          F (revE (eigC c)) ∂volume =
        ∫⁻ c, G (eigC c) ∂(goeCoordMeasure m) := by
    change _ = ∫⁻ c, (G ∘ eigC) c ∂(goeCoordMeasure m)
    rw [goeCoordMeasure_eq_withDensity hm,
      lintegral_withDensity_eq_lintegral_mul _ hdens_meas
        (hG_meas.comp (continuous_realIncreasingEigenvalues m).measurable)]
    refine lintegral_congr fun c ↦ ?_
    dsimp only [Pi.mul_apply, Function.comp_apply, G]
    have htr : (realSymOfCoord c ^ 2).trace = ∑ i : Fin m, (eigC c i) ^ 2 :=
      trace_sq_realSymOfCoord_eq_sum_eig_sq c
    have hcancel :
        ENNReal.ofReal (goeMatrixDensityConst m *
            Real.exp (-(m : ℝ) / 4 * (realSymOfCoord c ^ 2).trace)) *
            (ENNReal.ofReal C_const⁻¹ *
              ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2))) = 1 := by
      rw [htr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
        ← ENNReal.ofReal_mul (mul_pos hC_pos (Real.exp_pos _)).le]
      have hreal :
          goeMatrixDensityConst m * Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2) *
            (C_const⁻¹ * Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2)) = 1 := by
        dsimp only [C_const]
        calc goeMatrixDensityConst m * Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2) *
              ((goeMatrixDensityConst m)⁻¹ *
                Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2))
            = (goeMatrixDensityConst m * (goeMatrixDensityConst m)⁻¹) *
                (Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2) *
                  Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2)) := by ring
          _ = 1 * Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2 +
                (m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2) := by
              rw [mul_inv_cancel₀ hC_pos.ne', ← Real.exp_add]
          _ = 1 := by
              rw [show -(m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2 +
                  (m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2 = 0 by ring,
                Real.exp_zero, mul_one]
      rw [hreal, ENNReal.ofReal_one]
    calc F (revE (eigC c))
        = 1 * F (revE (eigC c)) := (one_mul _).symm
      _ = (ENNReal.ofReal (goeMatrixDensityConst m *
              Real.exp (-(m : ℝ) / 4 * (realSymOfCoord c ^ 2).trace)) *
            (ENNReal.ofReal C_const⁻¹ *
              ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (eigC c i) ^ 2)))) *
            F (revE (eigC c)) := by rw [hcancel]
      _ = _ := by dsimp only [eigC]; ring
  have hweyl := weylHaarFiberConst_mul_lintegral_goeCoord hm hG_meas
  have hRHS_simp :
      ENNReal.ofReal C_const * cayleyJacIntegral m *
          ∫⁻ y in dysonWeylChamber m, goeWeylWeight m y * G y ∂volume =
        cayleyJacIntegral m *
          ∫⁻ y in dysonWeylChamber m,
            ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
              F (revE y) ∂volume := by
    have hint_eq :
        ∫⁻ y in dysonWeylChamber m, goeWeylWeight m y * G y ∂volume =
          ENNReal.ofReal C_const⁻¹ *
            ∫⁻ y in dysonWeylChamber m,
              ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
                F (revE y) ∂volume := by
      have hmeas_prod :
          Measurable (fun y : Fin m → ℝ ↦
            ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
              F (revE y)) :=
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun p _ ↦
          (measurable_pi_apply p.val.2).sub (measurable_pi_apply p.val.1))).mul
          (hF.comp revE.measurable)
      rw [← lintegral_const_mul _ hmeas_prod]
      refine setLIntegral_congr_fun (isOpen_dysonWeylChamber m).measurableSet fun y hy ↦ ?_
      rw [goeWeylWeight_def, Set.indicator_of_mem hy]
      dsimp only [G]
      have hv_nn : 0 ≤ ∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1) :=
        Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (lt_of_mem_dysonWeylChamber hy p.property).le
      have hexp_cancel :
          ENNReal.ofReal (Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2) *
              ∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
            (ENNReal.ofReal C_const⁻¹ *
              ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2))) =
          ENNReal.ofReal C_const⁻¹ *
            ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 -
                y p.val.1)) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        calc (ENNReal.ofReal (Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2)) *
                ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 -
                    y p.val.1))) *
              (ENNReal.ofReal C_const⁻¹ *
                ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2)))
            = (ENNReal.ofReal (Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2)) *
                ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2))) *
                (ENNReal.ofReal C_const⁻¹ *
                  ENNReal.ofReal
                    (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1))) := by
              ring
          _ = ENNReal.ofReal (Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2) *
                Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2)) *
                (ENNReal.ofReal C_const⁻¹ *
                  ENNReal.ofReal
                    (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          _ = _ := by
              have h1 : Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2) *
                  Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2) = 1 := by
                rw [← Real.exp_add,
                  show -(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2 +
                    (m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2 = 0 by ring,
                  Real.exp_zero]
              rw [h1, ENNReal.ofReal_one, one_mul]
      calc ENNReal.ofReal (Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2) *
              ∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
            (ENNReal.ofReal C_const⁻¹ *
              ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2)) * F (revE y))
          = (ENNReal.ofReal (Real.exp (-(m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2) *
                ∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
              (ENNReal.ofReal C_const⁻¹ *
                ENNReal.ofReal (Real.exp ((m : ℝ) / 4 * ∑ i : Fin m, (y i) ^ 2)))) *
              F (revE y) := by ring
        _ = (ENNReal.ofReal C_const⁻¹ *
              ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1))) *
              F (revE y) := by rw [hexp_cancel]
        _ = ENNReal.ofReal C_const⁻¹ *
              (ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
                F (revE y)) := by ring
    rw [hint_eq]
    calc ENNReal.ofReal C_const * cayleyJacIntegral m *
          (ENNReal.ofReal C_const⁻¹ *
            ∫⁻ y in dysonWeylChamber m,
              ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
                F (revE y) ∂volume)
        = (ENNReal.ofReal C_const * ENNReal.ofReal C_const⁻¹) * cayleyJacIntegral m *
            ∫⁻ y in dysonWeylChamber m,
              ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
                F (revE y) ∂volume := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC_pos.le, mul_inv_cancel₀ hC_pos.ne', ENNReal.ofReal_one,
            one_mul]
  have hRHS_rev :
      ∫⁻ y in dysonWeylChamber m,
          ENNReal.ofReal (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) *
            F (revE y) ∂volume =
        ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
          ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) * F x ∂volume := by
    let SA : Set (Fin m → ℝ) := {x : Fin m → ℝ | StrictAnti x}
    have hSA_meas : MeasurableSet SA := by
      have heq : SA =
          ⋂ p : {q : Fin m × Fin m // q.1 < q.2}, {x : Fin m → ℝ | x p.val.2 < x p.val.1} := by
        ext x
        simp only [SA, StrictAnti, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
      rw [heq]
      exact MeasurableSet.iInter fun p ↦ measurableSet_lt (measurable_pi_apply p.val.2)
        (measurable_pi_apply p.val.1)
    have hpre_SA : revE ⁻¹' SA = dysonWeylChamber m := by
      ext y
      simp only [Set.mem_preimage, SA, Set.mem_ofPred_eq, mem_dysonWeylChamber_iff]
      constructor
      · intro ha a b hab
        have hlt := ha (Fin.rev_lt_rev.mpr hab)
        simpa only [hrev_app, Fin.rev_rev] using hlt
      · intro hm a b hab
        simpa only [hrev_app] using hm (Fin.rev_lt_rev.mpr hab)
    have hvand_rev (y : Fin m → ℝ) :
        (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) =
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (revE y i - revE y j) := by
      have h1 :
          (∏ p : {ij : Fin m × Fin m // ij.1 < ij.2}, (y p.val.2 - y p.val.1)) =
            ∏ q : {ij : Fin m × Fin m // ij.1 < ij.2}, (revE y q.val.1 - revE y q.val.2) := by
        refine Fintype.prod_equiv
          { toFun := fun p ↦ ⟨(p.val.2.rev, p.val.1.rev), Fin.rev_lt_rev.mpr p.property⟩
            invFun := fun q ↦ ⟨(q.val.2.rev, q.val.1.rev), Fin.rev_lt_rev.mpr q.property⟩
            left_inv := fun ⟨⟨i, j⟩, _⟩ ↦ by simp
            right_inv := fun ⟨⟨i, j⟩, _⟩ ↦ by simp }
          _ _ fun p ↦ ?_
        simp [hrev_app]
      rw [h1, Finset.prod_sigma']
      refine Finset.prod_bij (fun q _ ↦ ⟨q.val.1, q.val.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro q _
        simp [Finset.mem_sigma, q.property]
      · intro q₁ _ q₂ _ h
        exact Subtype.ext (Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2))
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hs
        exact ⟨⟨(s.1, s.2), hs⟩, Finset.mem_univ _, rfl⟩
    have hmeas_int :
        Measurable (SA.indicator fun x : Fin m → ℝ ↦
          ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) * F x) :=
      ((ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
        Finset.measurable_prod _ fun j _ ↦
          (measurable_pi_apply i).sub (measurable_pi_apply j))).mul hF).indicator hSA_meas
    rw [← MeasureTheory.lintegral_indicator (isOpen_dysonWeylChamber m).measurableSet,
      ← MeasureTheory.lintegral_indicator hSA_meas, ← hmp_rev.lintegral_comp hmeas_int]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ dysonWeylChamber m
    · have hy' : revE y ∈ SA := by rwa [← Set.mem_preimage, hpre_SA]
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', hvand_rev y]
    · have hy' : revE y ∉ SA := by rwa [← Set.mem_preimage, hpre_SA]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hmul_eq :
      weylHaarFiberConst m *
          ∫⁻ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
            F (fun i : Fin m ↦
              (selfAdjoint.isHermitian_coe A).eigenvalues₀ (i.cast (Fintype.card_fin m).symm))
            ∂(TauCeti.symmetricLebesgue m) =
        cayleyJacIntegral m *
          ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
            ENNReal.ofReal (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) * F x ∂volume := by
    rw [hLHS_vol, hLHS_goe]
    rw [hweyl, hRHS_simp, hRHS_rev]
  have hfinal := congrArg (fun t ↦ (weylHaarFiberConst m)⁻¹ * t) hmul_eq
  rw [← mul_assoc, ENNReal.inv_mul_cancel hW_pos.ne' hW_top, one_mul] at hfinal
  rw [hfinal]
  dsimp only [K]
  ring

/-! ### Positive-Orthant `m!`-Fold Chamber Symmetrization -/

private lemma volume_diag_eq_zero (m : ℕ) :
    MeasureTheory.volume {x : Fin m → ℝ | ∃ i j : Fin m, i ≠ j ∧ x i = x j} = 0 := by
  have hunion : {x : Fin m → ℝ | ∃ i j : Fin m, i ≠ j ∧ x i = x j} =
      ⋃ i : Fin m, ⋃ j ∈ Finset.univ.erase i, {x : Fin m → ℝ | x i = x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨i, j, hne, heq⟩ ↦ ⟨i, j, hne.symm, heq⟩,
      fun ⟨i, j, hne, heq⟩ ↦ ⟨i, j, hne.symm, heq⟩⟩
  rw [hunion]
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hj ↦ ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
  have hset : {x : Fin m → ℝ | x i = x j} = (LinearMap.ker L : Set (Fin m → ℝ)) := by
    ext x
    simp [L, sub_eq_zero]
  rw [hset]
  refine MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) ?_
  intro htop
  have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
  simp [L, hij] at hmem

private lemma strictMono_perm_eq_one {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ i : Fin m, i.val ≤ (σ i).val := by
    intro i
    induction h : i.val generalizing i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hk : k < m := by omega
        have hlt : (⟨k, hk⟩ : Fin m) < i := by change k < i.val; omega
        have hstep : (σ ⟨k, hk⟩).val < (σ i).val := hσ hlt
        have hprev := ih ⟨k, hk⟩ rfl
        omega
  have hsum : ∑ i : Fin m, (σ i).val = ∑ i : Fin m, i.val :=
    Equiv.sum_comp σ (fun i : Fin m ↦ i.val)
  refine Equiv.ext fun i ↦ ?_
  by_contra hne
  have hgt : i.val < (σ i).val := lt_of_le_of_ne (hle i) (fun h ↦ hne (Fin.ext h.symm))
  have hlt_sum : ∑ k : Fin m, k.val < ∑ k : Fin m, (σ k).val :=
    Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hgt⟩
  omega

private lemma permStrictAntiPos_decomp (m : ℕ) :
    let C : Set (Fin m → ℝ) := {x | StrictAnti x ∧ ∀ i : Fin m, 0 < x i}
    let P : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
    let D : Set (Fin m → ℝ) := {x | ∃ i j : Fin m, i ≠ j ∧ x i = x j}
    let chamber : Equiv.Perm (Fin m) → Set (Fin m → ℝ) :=
      fun σ ↦ (fun x : Fin m → ℝ ↦ x ∘ σ) ⁻¹' C
    MeasurableSet C ∧
      (∀ σ : Equiv.Perm (Fin m), MeasurableSet (chamber σ)) ∧
      Pairwise (fun σ₁ σ₂ : Equiv.Perm (Fin m) ↦ Disjoint (chamber σ₁) (chamber σ₂)) ∧
      P \ D = (⋃ σ : Equiv.Perm (Fin m), chamber σ) ∧
      (P =ᵐ[MeasureTheory.volume] P \ D) := by
  intro C P D chamber
  have hC_meas : MeasurableSet C := by
    have heq : C =
        (⋂ (a : Fin m) (b : Fin m) (_ : a < b), {x : Fin m → ℝ | x b < x a}) ∩ P := by
      ext x; simp [C, P, StrictAnti]
    rw [heq]
    exact (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply b)
        (measurable_pi_apply a)).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
  refine ⟨hC_meas, fun σ ↦ hC_meas.preimage
    (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)), ?_, ?_, ?_⟩
  · intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    have hmono : StrictMono (σ₂.trans σ₁.symm) := fun a b hab ↦
      h1.1.lt_iff_gt.mp (by simpa [Equiv.trans_apply] using h2.1 hab)
    have h1eq := strictMono_perm_eq_one hmono
    apply hne
    refine Equiv.ext fun i ↦ ?_
    have hval := Equiv.congr_fun h1eq i
    simp only [Equiv.trans_apply, Equiv.Perm.coe_one, id_eq] at hval
    exact ((Equiv.symm_apply_eq σ₁).mp hval).symm
  · ext x
    simp only [Set.mem_sdiff, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left,
      Set.mem_ofPred_eq, not_exists, not_and, Set.mem_iUnion, Set.mem_preimage, C, P, D, chamber]
    constructor
    · rintro ⟨hpos, hinj⟩
      let τ : Equiv.Perm (Fin m) := Fin.revPerm.trans (Tuple.sort x)
      refine ⟨τ, fun i j hij ↦ lt_of_le_of_ne
        (Tuple.monotone_sort x (Fin.rev_lt_rev.mpr hij).le)
        (fun heq ↦ hinj (τ j) (τ i) (τ.injective.ne hij.ne') heq), fun i ↦ hpos (τ i)⟩
    · rintro ⟨σ, hsa, hpos⟩
      refine ⟨fun i ↦ by simpa using hpos (σ.symm i), fun i j hne heq ↦ hne ?_⟩
      have h1 : x (σ (σ.symm i)) = x (σ (σ.symm j)) := by simpa using heq
      simpa using congr_arg σ (hsa.injective h1)
  · refine ae_eq_set.mpr ⟨?_, by simp⟩
    exact measure_mono_null (fun x hx ↦ by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩)
      (volume_diag_eq_zero m)

/-- **Positive-Orthant Symmetrization (`ℝ≥0∞` form)**: integrating a measurable
permutation-invariant function over `(0, ∞)^m` equals `m!` times its integral over the
decreasing positive chamber `{x : Fin m → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}`. -/
theorem lintegral_posOrthant_eq_factorial_mul_strictAnti (m : ℕ)
    {ψ : (Fin m → ℝ) → ℝ≥0∞} (hψ : Measurable ψ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) {x : Fin m → ℝ},
      (∀ i : Fin m, 0 < x i) → ψ (x ∘ σ) = ψ x) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)), ψ x ∂MeasureTheory.volume =
      (Nat.factorial m : ℝ≥0∞) *
        ∫⁻ x in {x : Fin m → ℝ | StrictAnti x ∧ ∀ i : Fin m, 0 < x i},
          ψ x ∂MeasureTheory.volume := by
  let C : Set (Fin m → ℝ) := {x | StrictAnti x ∧ ∀ i : Fin m, 0 < x i}
  let P : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
  let D : Set (Fin m → ℝ) := {x | ∃ i j : Fin m, i ≠ j ∧ x i = x j}
  let chamber : Equiv.Perm (Fin m) → Set (Fin m → ℝ) :=
    fun σ ↦ (fun x : Fin m → ℝ ↦ x ∘ σ) ⁻¹' C
  rcases permStrictAntiPos_decomp m with ⟨hC_meas, hch_meas, hdisj, hunion, hae⟩
  have hperm_eq : ∀ σ : Equiv.Perm (Fin m),
      ∫⁻ x in chamber σ, ψ x ∂MeasureTheory.volume =
        ∫⁻ x in C, ψ x ∂MeasureTheory.volume := fun σ ↦ by
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm
    have he_eq : ∀ x : Fin m → ℝ, e x = x ∘ σ := fun x ↦ by
      funext i
      simpa [e, MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ ℝ) σ.symm x (σ i)
    have hmeas_ind : Measurable (C.indicator ψ) := hψ.indicator hC_meas
    calc ∫⁻ x in chamber σ, ψ x ∂MeasureTheory.volume
        = ∫⁻ x, (chamber σ).indicator ψ x ∂MeasureTheory.volume :=
            (lintegral_indicator (hch_meas σ) _).symm
      _ = ∫⁻ x, C.indicator ψ (e x) ∂MeasureTheory.volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [he_eq x]
          by_cases hx : x ∘ σ ∈ C
          · have hx' : x ∈ chamber σ := hx
            have hpos_x : ∀ i : Fin m, 0 < x i := fun i ↦ by simpa using hx.2 (σ.symm i)
            rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hsymm σ hpos_x]
          · have hx' : x ∉ chamber σ := hx
            rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
      _ = ∫⁻ y, C.indicator ψ y ∂MeasureTheory.volume := hmp.lintegral_comp hmeas_ind
      _ = ∫⁻ y in C, ψ y ∂MeasureTheory.volume := lintegral_indicator hC_meas _
  calc ∫⁻ x in P, ψ x ∂MeasureTheory.volume
      = ∫⁻ x in P \ D, ψ x ∂MeasureTheory.volume := setLIntegral_congr hae
    _ = ∫⁻ x in ⋃ σ : Equiv.Perm (Fin m), chamber σ, ψ x ∂MeasureTheory.volume := by rw [hunion]
    _ = ∑' σ : Equiv.Perm (Fin m), ∫⁻ x in chamber σ, ψ x ∂MeasureTheory.volume :=
        lintegral_iUnion hch_meas hdisj _
    _ = ∑ σ : Equiv.Perm (Fin m), ∫⁻ x in C, ψ x ∂MeasureTheory.volume := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun σ _ ↦ hperm_eq σ
    _ = (Nat.factorial m : ℝ≥0∞) * ∫⁻ x in C, ψ x ∂MeasureTheory.volume := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Positive-Orthant Symmetrization (Bochner form)**: integrating a permutation-invariant
real-valued function over `(0, ∞)^m` equals `m!` times its integral over the decreasing positive
chamber `{x : Fin m → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}`. -/
theorem integral_posOrthant_eq_factorial_mul_strictAnti (m : ℕ)
    {φ : (Fin m → ℝ) → ℝ}
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) {x : Fin m → ℝ},
      (∀ i : Fin m, 0 < x i) → φ (x ∘ σ) = φ x) :
    ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)), φ x ∂MeasureTheory.volume =
      (Nat.factorial m : ℝ) *
        ∫ x in {x : Fin m → ℝ | StrictAnti x ∧ ∀ i : Fin m, 0 < x i},
          φ x ∂MeasureTheory.volume := by
  let C : Set (Fin m → ℝ) := {x | StrictAnti x ∧ ∀ i : Fin m, 0 < x i}
  let P : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
  let D : Set (Fin m → ℝ) := {x | ∃ i j : Fin m, i ≠ j ∧ x i = x j}
  let chamber : Equiv.Perm (Fin m) → Set (Fin m → ℝ) :=
    fun σ ↦ (fun x : Fin m → ℝ ↦ x ∘ σ) ⁻¹' C
  rcases permStrictAntiPos_decomp m with ⟨_, hch_meas, hdisj, hunion, hae⟩
  by_cases hint : IntegrableOn φ C MeasureTheory.volume
  · have hperm_int : ∀ σ : Equiv.Perm (Fin m),
        IntegrableOn φ (chamber σ) MeasureTheory.volume ∧
          ∫ x in chamber σ, φ x ∂MeasureTheory.volume =
            ∫ x in C, φ x ∂MeasureTheory.volume := fun σ ↦ by
      have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm
      let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm
      have he_eq : ∀ x : Fin m → ℝ, e x = x ∘ σ := fun x ↦ by
        funext i
        simpa [e, MeasurableEquiv.coe_piCongrLeft] using
          Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ ℝ) σ.symm x (σ i)
      have hpre : e ⁻¹' C = chamber σ := by
        ext x
        simp [he_eq x, chamber]
      have hmp_rest : MeasurePreserving e
          (MeasureTheory.volume.restrict (chamber σ))
          (MeasureTheory.volume.restrict C) := by
        rw [← hpre]
        exact hmp.restrict_preimage_emb e.measurableEmbedding C
      have hcongr : ∀ x ∈ chamber σ, φ (e x) = φ x := fun x hx ↦ by
        rw [he_eq x]
        exact hsymm σ fun i ↦ by simpa using hx.2 (σ.symm i)
      have hint_comp : Integrable (φ ∘ e) (MeasureTheory.volume.restrict (chamber σ)) :=
        (hmp_rest.integrable_comp_emb e.measurableEmbedding).mpr hint
      have hint_σ : IntegrableOn φ (chamber σ) MeasureTheory.volume :=
        hint_comp.congr (ae_restrict_of_forall_mem (hch_meas σ) hcongr)
      refine ⟨hint_σ, ?_⟩
      calc ∫ x in chamber σ, φ x ∂MeasureTheory.volume
          = ∫ x in chamber σ, φ (e x) ∂MeasureTheory.volume :=
              setIntegral_congr_fun (hch_meas σ) fun x hx ↦ (hcongr x hx).symm
        _ = ∫ y in C, φ y ∂MeasureTheory.volume :=
              hmp_rest.integral_comp e.measurableEmbedding φ
    calc ∫ x in P, φ x ∂MeasureTheory.volume
        = ∫ x in P \ D, φ x ∂MeasureTheory.volume := setIntegral_congr_set hae
      _ = ∫ x in ⋃ σ : Equiv.Perm (Fin m), chamber σ, φ x ∂MeasureTheory.volume := by rw [hunion]
      _ = ∑ σ : Equiv.Perm (Fin m), ∫ x in chamber σ, φ x ∂MeasureTheory.volume :=
          integral_iUnion_fintype hch_meas hdisj fun σ ↦ (hperm_int σ).1
      _ = ∑ _σ : Equiv.Perm (Fin m), ∫ x in C, φ x ∂MeasureTheory.volume :=
          Finset.sum_congr rfl fun σ _ ↦ (hperm_int σ).2
      _ = (Nat.factorial m : ℝ) * ∫ x in C, φ x ∂MeasureTheory.volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  · have hnotP : ¬ IntegrableOn φ P MeasureTheory.volume := fun hP ↦
      hint (hP.mono_set fun x hx ↦ by simp [P, hx.2])
    rw [integral_undef hnotP, integral_undef hint, mul_zero]

end ProbabilityTheory
