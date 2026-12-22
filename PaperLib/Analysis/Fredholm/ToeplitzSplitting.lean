/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.BlockToeplitzPartition
public import PaperLib.Analysis.InnerProductSpace.LowerSingularValue

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Bottcher's K-Splitting Theorem and Singular Value Convergence for Block Toeplitz Sections

On `PaperLib.BlockToeplitz.VecHardySpace (EuclideanSpace ℂ (Fin n))`, this module proves
**Bottcher's K-splitting theorem** and singular-value convergence for finite block Toeplitz
sections `blockFiniteSection A m`:

1. **Splitting operator** (`PaperLib.BlockToeplitz.splittingNullity`,
   `PaperLib.BlockToeplitz.blockSplittingOp`):
   direct sum `T_A ⊕ T_{\widetilde{A}}` on `H_n ⊕₂ H_n` with nullity
   `K = finrank ℂ (ker T_A) + finrank ℂ (ker T_{\widetilde{A}})`, vanishing lower singular
   values for `r < K`, and strictly positive lower singular values `μ_r > 0` for `r ≥ K` when
   `∀ t, (A t).det ≠ 0`.
2. **Asymptotic upper bound**
   (`PaperLib.BlockToeplitz.eventually_lowerSingularValue_blockFiniteSection_le`):
   two-boundary embedding `Φ_m(u, v) = ι_m^*(P_m u + W_m v)` gives
   `lim sup_{m → ∞} μ_r(H_m) ≤ μ_r(T_A ⊕ T_{\widetilde{A}})`.
3. **Asymptotic lower bound and K-splitting convergence**
   (`PaperLib.BlockToeplitz.eventually_le_lowerSingularValue_blockFiniteSection`,
   `PaperLib.BlockToeplitz.tendsto_lowerSingularValue_blockFiniteSection`,
   `PaperLib.BlockToeplitz.tendsto_singularValues_rev_blockFiniteSection`,
   `PaperLib.BlockToeplitz.k_splitting_blockFiniteSection`,
   `PaperLib.BlockToeplitz.tendsto_norm_apply_rightSingularBasis_of_lt_splittingNullity`):
   using the Widom--Silbermann product identity, compact semicommutator finite-rank cutoff,
   and a cosine--sine diagonal partition of unity with vanishing commutator `‖[H_m, D_m]‖ → 0`,
   the lower singular values of `H_m` converge to `μ_r`, giving exact `K`-splitting of the
   ascending singular-value spectrum and vanishing norm `‖H_m v_m‖ → 0` of the right singular
   zero modes.

## Main declarations

* `PaperLib.BlockToeplitz.splittingNullity`, `PaperLib.BlockToeplitz.blockSplittingOp`,
  `PaperLib.BlockToeplitz.lowerSingularValue_blockSplittingOp_eq_zero`,
  `PaperLib.BlockToeplitz.lowerSingularValue_blockSplittingOp_pos`,
  `PaperLib.BlockToeplitz.eventually_lowerSingularValue_blockFiniteSection_le`,
  `PaperLib.BlockToeplitz.eventually_le_lowerSingularValue_blockFiniteSection`,
  `PaperLib.BlockToeplitz.tendsto_lowerSingularValue_blockFiniteSection`,
  `PaperLib.BlockToeplitz.tendsto_singularValues_rev_blockFiniteSection`,
  `PaperLib.BlockToeplitz.k_splitting_blockFiniteSection`,
  `PaperLib.BlockToeplitz.tendsto_norm_apply_rightSingularBasis_of_lt_splittingNullity`.

## References

* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TauCeti
open _root_ (Matrix)
open scoped BigOperators InnerProductSpace Matrix Topology

namespace PaperLib.BlockToeplitz

section SplittingOperator

/-- Total boundary nullity `K(A) = dim ker(T_A) + dim ker(T_{\widetilde{A}})` governing the
K-splitting theorem for finite sections of `A`. -/
@[expose] def splittingNullity {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) +
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n))))

theorem splittingNullity_def {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    splittingNullity A =
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n)))) +
        Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n)))) := rfl

private lemma piLp_finTwo_norm_le_add {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖WithLp.toLp 2 ![u, v]‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 ![u, v]‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [norm_nonneg u, norm_nonneg v]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).mp hsq

/-- Two-boundary direct-sum operator `T_A ⊕ T_{\widetilde{A}}` on `H_n ⊕₂ H_n`. -/
@[expose] def blockSplittingOp {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →L[ℂ]
      PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦
        WithLp.toLp 2 ![continuousBlockToeplitz A (z 0),
          continuousBlockToeplitz (reflectedSymbol A) (z 1)]
      map_add' := fun x y ↦ by
        apply PiLp.ext; intro i; fin_cases i <;> simp [map_add]
      map_smul' := fun c x ↦ by
        apply PiLp.ext; intro i; fin_cases i <;> simp [map_smul] }
    (‖continuousBlockToeplitz A‖ + ‖continuousBlockToeplitz (reflectedSymbol A)‖)
    fun z ↦ by
      have h0 : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
      have h1 : ‖z 1‖ ≤ ‖z‖ := PiLp.norm_apply_le z 1
      calc ‖WithLp.toLp 2 ![continuousBlockToeplitz A (z 0),
              continuousBlockToeplitz (reflectedSymbol A) (z 1)]‖
          ≤ ‖continuousBlockToeplitz A (z 0)‖ +
              ‖continuousBlockToeplitz (reflectedSymbol A) (z 1)‖ := piLp_finTwo_norm_le_add _ _
        _ ≤ ‖continuousBlockToeplitz A‖ * ‖z 0‖ +
              ‖continuousBlockToeplitz (reflectedSymbol A)‖ * ‖z 1‖ :=
            add_le_add ((continuousBlockToeplitz A).le_opNorm _)
              ((continuousBlockToeplitz (reflectedSymbol A)).le_opNorm _)
        _ ≤ ‖continuousBlockToeplitz A‖ * ‖z‖ +
              ‖continuousBlockToeplitz (reflectedSymbol A)‖ * ‖z‖ :=
            add_le_add (mul_le_mul_of_nonneg_left h0 (norm_nonneg (continuousBlockToeplitz A)))
              (mul_le_mul_of_nonneg_left h1
                (norm_nonneg (continuousBlockToeplitz (reflectedSymbol A))))
        _ = (‖continuousBlockToeplitz A‖ +
              ‖continuousBlockToeplitz (reflectedSymbol A)‖) * ‖z‖ := by ring

@[simp]
theorem blockSplittingOp_apply_zero {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (z : PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    blockSplittingOp A z 0 = continuousBlockToeplitz A (z 0) := rfl

@[simp]
theorem blockSplittingOp_apply_one {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (z : PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    blockSplittingOp A z 1 = continuousBlockToeplitz (reflectedSymbol A) (z 1) := rfl

theorem norm_blockSplittingOp_sq {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (z : PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    ‖blockSplittingOp A z‖ ^ 2 =
      ‖continuousBlockToeplitz A (z 0)‖ ^ 2 +
        ‖continuousBlockToeplitz (reflectedSymbol A) (z 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [blockSplittingOp_apply_zero, blockSplittingOp_apply_one]

theorem mem_ker_blockSplittingOp_iff {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (z : PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    z ∈ LinearMap.ker (blockSplittingOp A :
        PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) ↔
      z 0 ∈ LinearMap.ker (continuousBlockToeplitz A :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n))) ∧
        z 1 ∈ LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n))) := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hz
    exact ⟨by simpa using congrArg (fun w ↦ w 0) hz, by simpa using congrArg (fun w ↦ w 1) hz⟩
  · rintro ⟨h0, h1⟩
    apply PiLp.ext; intro i; fin_cases i
    · simpa using h0
    · simpa using h1

private def kerBlockSplittingEquiv {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    LinearMap.ker (blockSplittingOp A :
        PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) ≃ₗ[ℂ]
      LinearMap.ker (continuousBlockToeplitz A :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n))) ×
        LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n))) where
  toFun z := ⟨⟨z.val 0, (mem_ker_blockSplittingOp_iff A z.val).mp z.property |>.1⟩,
    ⟨z.val 1, (mem_ker_blockSplittingOp_iff A z.val).mp z.property |>.2⟩⟩
  invFun p := ⟨WithLp.toLp 2 ![p.1.val, p.2.val],
    (mem_ker_blockSplittingOp_iff A _).mpr ⟨p.1.property, p.2.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := Subtype.ext (by apply PiLp.ext; intro i; fin_cases i <;> rfl)
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem finiteDimensional_ker_blockSplittingOp {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    FiniteDimensional ℂ (LinearMap.ker (blockSplittingOp A :
      PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
        PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))))) := by
  have hF1 : (continuousBlockToeplitz A).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr hA
  have hF2 : (continuousBlockToeplitz (reflectedSymbol A)).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr fun t ↦ hA (-t)
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) := hF1.finite_ker
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) := hF2.finite_ker
  exact Module.Finite.equiv (kerBlockSplittingEquiv A).symm

theorem finrank_ker_blockSplittingOp {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (blockSplittingOp A :
        PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →ₗ[ℂ]
          PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))))) =
      splittingNullity A := by
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) :=
    (isFredholm_continuousBlockToeplitz_iff.mpr hA).finite_ker
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) :=
    (isFredholm_continuousBlockToeplitz_iff.mpr fun t ↦ hA (-t)).finite_ker
  have : Module.Free ℂ ↥(LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) :=
    Module.Free.of_divisionRing ℂ ↥(LinearMap.ker (continuousBlockToeplitz A :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n))))
  have : Module.Free ℂ ↥(LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)))) :=
    Module.Free.of_divisionRing ℂ ↥(LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
      VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n))))
  rw [(kerBlockSplittingEquiv A).finrank_eq, Module.finrank_prod, splittingNullity_def]

theorem exists_finrank_eq_piLp_vecHardy {n : ℕ} [NeZero n] (r : ℕ) :
    ∃ V : Submodule ℂ (PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))),
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V = r + 1 := by
  let v : Fin (r + 1) → PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) :=
    fun k ↦ WithLp.toLp 2 ![(vecHardyFinEquiv n).symm (lp.single 2 0 (hardyBasis k)), 0]
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_left, add_zero]
    rw [← (vecHardyFinEquiv n).inner_map_map, (vecHardyFinEquiv n).apply_symm_apply,
      (vecHardyFinEquiv n).apply_symm_apply, lp.inner_eq_tsum, tsum_fintype,
      Finset.sum_eq_single 0]
    · simp [orthonormal_iff_ite.mp hardyBasis.orthonormal, Fin.ext_iff]
    · intro c _ hc0; simp [lp.single_apply, hc0.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨Submodule.span ℂ (Set.range v),
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v), ?_⟩
  rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]

theorem lowerSingularValue_blockSplittingOp_eq_zero {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0)
    {r : ℕ} (hr : r < splittingNullity A) :
    (blockSplittingOp A).lowerSingularValue r = 0 := by
  refine ContinuousLinearMap.lowerSingularValue_eq_zero_of_lt_finrank_ker _
    (finiteDimensional_ker_blockSplittingOp hA) ?_
  rwa [finrank_ker_blockSplittingOp hA]

theorem lowerSingularValue_blockSplittingOp_pos {n : ℕ} [NeZero n]
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0)
    {r : ℕ} (hr : splittingNullity A ≤ r) :
    0 < (blockSplittingOp A).lowerSingularValue r := by
  have hF1 : (continuousBlockToeplitz A).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr hA
  have hF2 : (continuousBlockToeplitz (reflectedSymbol A)).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr fun t ↦ hA (-t)
  let K1 : Submodule ℂ (VecHardySpace (EuclideanSpace ℂ (Fin n))) :=
    (continuousBlockToeplitz A).ker
  let K2 : Submodule ℂ (VecHardySpace (EuclideanSpace ℂ (Fin n))) :=
    (continuousBlockToeplitz (reflectedSymbol A)).ker
  have hp1 : K1.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := K1)).mpr
      (continuousBlockToeplitz A).isClosed_ker
  have hp2 : K2.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := K2)).mpr
      (continuousBlockToeplitz (reflectedSymbol A)).isClosed_ker
  obtain ⟨C1, hC1_pos, hC1⟩ :=
    (continuousBlockToeplitz A).exists_norm_le_mul_norm_of_mem hF1.isClosed_range
      (Submodule.isTopCompl_orthogonal (K := K1))
  obtain ⟨C2, _hC2_pos, hC2⟩ :=
    (continuousBlockToeplitz (reflectedSymbol A)).exists_norm_le_mul_norm_of_mem hF2.isClosed_range
      (Submodule.isTopCompl_orthogonal (K := K2))
  let C : ℝ := max C1 C2
  have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  have hcoer : ∀ z ∈ ((blockSplittingOp A).ker : Submodule ℂ _)ᗮ,
      (1 / C) * ‖z‖ ≤ ‖blockSplittingOp A z‖ := by
    intro z hz
    have hz0 : z 0 ∈ K1ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hu_mem : WithLp.toLp 2 ![u, 0] ∈ (blockSplittingOp A).ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        change blockSplittingOp A (WithLp.toLp 2 ![u, 0]) = 0
        apply PiLp.ext; intro i; fin_cases i
        · exact hu
        · simp [blockSplittingOp_apply_one]
      have h0 := (Submodule.mem_orthogonal _ _).mp hz _ hu_mem
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
      simpa using h0
    have hz1 : z 1 ∈ K2ᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv
      have hv_mem : WithLp.toLp 2 ![0, v] ∈ (blockSplittingOp A).ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        change blockSplittingOp A (WithLp.toLp 2 ![0, v]) = 0
        apply PiLp.ext; intro i; fin_cases i
        · simp [blockSplittingOp_apply_zero]
        · exact hv
      have h0 := (Submodule.mem_orthogonal _ _).mp hz _ hv_mem
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
      simpa using h0
    have hsq : ‖z‖ ^ 2 ≤ C ^ 2 * ‖blockSplittingOp A z‖ ^ 2 := by
      have hb0 : ‖z 0‖ ≤ C * ‖continuousBlockToeplitz A (z 0)‖ :=
        (hC1 (z 0) hz0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hb1 : ‖z 1‖ ≤ C * ‖continuousBlockToeplitz (reflectedSymbol A) (z 1)‖ :=
        (hC2 (z 1) hz1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      have h0sq : ‖z 0‖ ^ 2 ≤ C ^ 2 * ‖continuousBlockToeplitz A (z 0)‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb0 2
      have h1sq :
          ‖z 1‖ ^ 2 ≤ C ^ 2 * ‖continuousBlockToeplitz (reflectedSymbol A) (z 1)‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb1 2
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_blockSplittingOp_sq, mul_add]
      exact add_le_add h0sq h1sq
    have hle : ‖z‖ ≤ C * ‖blockSplittingOp A z‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
        two_ne_zero).mp (by simpa [mul_pow] using hsq)
    calc (1 / C) * ‖z‖ = ‖z‖ / C := by ring
      _ ≤ ‖blockSplittingOp A z‖ := (div_le_iff₀ hC_pos).mpr (by linarith)
  refine ContinuousLinearMap.lowerSingularValue_pos_of_coercive_on_orthogonal _
    (finiteDimensional_ker_blockSplittingOp hA) ?_ (exists_finrank_eq_piLp_vecHardy r)
    (one_div_pos.mpr hC_pos) hcoer
  rwa [finrank_ker_blockSplittingOp hA]

end SplittingOperator

section UpperBound

private def splittingEmbed (n m : ℕ) :
    PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →L[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ blockCoordinateCutoff n m (z 0 + blockFiniteReflection n m (z 1))
      map_add' := fun x y ↦ by
        change blockCoordinateCutoff n m ((x 0 + y 0) + blockFiniteReflection n m (x 1 + y 1)) =
          blockCoordinateCutoff n m (x 0 + blockFiniteReflection n m (x 1)) +
          blockCoordinateCutoff n m (y 0 + blockFiniteReflection n m (y 1))
        rw [map_add (blockFiniteReflection n m), ← map_add (blockCoordinateCutoff n m)]
        congr 1
        abel
      map_smul' := fun c x ↦ by
        change blockCoordinateCutoff n m (c • x 0 + blockFiniteReflection n m (c • x 1)) =
          c • blockCoordinateCutoff n m (x 0 + blockFiniteReflection n m (x 1))
        rw [map_smul, ← smul_add, map_smul] }
    2
    fun z ↦ by
      have h0 : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
      have h1 : ‖z 1‖ ≤ ‖z‖ := PiLp.norm_apply_le z 1
      have hc := (blockCoordinateCutoff n m).le_opNorm (z 0 + blockFiniteReflection n m (z 1))
      have hw : ‖blockFiniteReflection n m (z 1)‖ ≤ ‖z 1‖ := by
        have hb := (blockFiniteReflection n m).le_opNorm (z 1)
        have hm := mul_le_mul_of_nonneg_right (norm_blockFiniteReflection_le n m)
          (norm_nonneg (z 1))
        rw [one_mul] at hm
        exact hb.trans hm
      have hcut : ‖blockCoordinateCutoff n m‖ ≤ 1 := norm_blockCoordinateCutoff_le n m
      calc ‖blockCoordinateCutoff n m (z 0 + blockFiniteReflection n m (z 1))‖
          ≤ ‖blockCoordinateCutoff n m‖ * ‖z 0 + blockFiniteReflection n m (z 1)‖ := hc
        _ ≤ 1 * (‖z 0‖ + ‖blockFiniteReflection n m (z 1)‖) :=
            mul_le_mul hcut (norm_add_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖z‖ + ‖z‖) := by linarith
        _ = 2 * ‖z‖ := by ring

private lemma blockFiniteInclusion_splittingEmbed {n m : ℕ}
    (z : PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    blockFiniteInclusion n m (splittingEmbed n m z) =
      blockFiniteProjection n m (z 0) + blockFiniteReflection n m (z 1) := by
  change blockFiniteInclusion n m
      (blockCoordinateCutoff n m (z 0 + blockFiniteReflection n m (z 1))) = _
  have hcomp := congrArg (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ T (z 0 + blockFiniteReflection n m (z 1)))
    (blockFiniteInclusion_comp_blockCoordinateCutoff n m)
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcomp
  rw [hcomp, map_add]
  congr 1
  exact DFunLike.congr_fun (blockFiniteProjection_comp_blockFiniteReflection n m) (z 1)

private lemma tendsto_inner_splittingEmbed {n : ℕ}
    (z z' : PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    Tendsto (fun m ↦ ⟪splittingEmbed n m z, splittingEmbed n m z'⟫_ℂ) atTop (𝓝 ⟪z, z'⟫_ℂ) := by
  have heq (m : ℕ) : ⟪splittingEmbed n m z, splittingEmbed n m z'⟫_ℂ =
      ⟪blockFiniteProjection n m (z 0), blockFiniteProjection n m (z' 0)⟫_ℂ +
      ⟪z 0, blockFiniteReflection n m (z' 1)⟫_ℂ +
      star ⟪z' 0, blockFiniteReflection n m (z 1)⟫_ℂ +
      ⟪z 1, blockFiniteProjection n m (z' 1)⟫_ℂ := by
    rw [← (blockFiniteInclusion n m).inner_map_map, blockFiniteInclusion_splittingEmbed,
      blockFiniteInclusion_splittingEmbed, inner_add_left, inner_add_right, inner_add_right]
    have h12 : ⟪blockFiniteProjection n m (z 0), blockFiniteReflection n m (z' 1)⟫_ℂ =
        ⟪z 0, blockFiniteReflection n m (z' 1)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_blockFiniteProjection]
      exact congrArg (⟪z 0, ·⟫_ℂ)
        (DFunLike.congr_fun (blockFiniteProjection_comp_blockFiniteReflection n m) (z' 1))
    have h21 : ⟪blockFiniteReflection n m (z 1), blockFiniteProjection n m (z' 0)⟫_ℂ =
        star ⟪z' 0, blockFiniteReflection n m (z 1)⟫_ℂ := by
      rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        adjoint_blockFiniteProjection]
      exact congrArg (star ⟪z' 0, ·⟫_ℂ)
        (DFunLike.congr_fun (blockFiniteProjection_comp_blockFiniteReflection n m) (z 1))
    have h22 : ⟪blockFiniteReflection n m (z 1), blockFiniteReflection n m (z' 1)⟫_ℂ =
        ⟪z 1, blockFiniteProjection n m (z' 1)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_blockFiniteReflection]
      exact congrArg (⟪z 1, ·⟫_ℂ)
        (DFunLike.congr_fun (blockFiniteReflection_comp_self n m) (z' 1))
    rw [h12, h21, h22]; ring
  simp_rw [heq]
  have ht1 : Tendsto (fun m ↦ ⟪blockFiniteProjection n m (z 0),
      blockFiniteProjection n m (z' 0)⟫_ℂ) atTop (𝓝 ⟪z 0, z' 0⟫_ℂ) :=
    (tendsto_blockFiniteProjection n (z 0)).inner (tendsto_blockFiniteProjection n (z' 0))
  have ht2 : Tendsto (fun m ↦ ⟪z 0, blockFiniteReflection n m (z' 1)⟫_ℂ) atTop (𝓝 0) :=
    tendsto_inner_blockFiniteReflection n (z' 1) (z 0)
  have ht3 : Tendsto (fun m ↦ star ⟪z' 0, blockFiniteReflection n m (z 1)⟫_ℂ) atTop (𝓝 0) := by
    simpa using (tendsto_inner_blockFiniteReflection n (z 1) (z' 0)).star
  have ht4 :
      Tendsto (fun m ↦ ⟪z 1, blockFiniteProjection n m (z' 1)⟫_ℂ) atTop (𝓝 ⟪z 1, z' 1⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_blockFiniteProjection n (z' 1))
  have hsum : ⟪z, z'⟫_ℂ = ⟪z 0, z' 0⟫_ℂ + 0 + 0 + ⟪z 1, z' 1⟫_ℂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [hsum]
  exact ((ht1.add ht2).add ht3).add ht4

private lemma tendsto_inner_of_tendsto_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u u' v v' : ℕ → H} {Cz Cv' : ℝ} {L : ℂ}
    (hu : Tendsto (fun m ↦ u m - u' m) atTop (𝓝 0))
    (hv : Tendsto (fun m ↦ v m - v' m) atTop (𝓝 0))
    (hu' : ∀ m, ‖u' m‖ ≤ Cz) (hv' : ∀ m, ‖v' m‖ ≤ Cv')
    (hL : Tendsto (fun m ↦ ⟪u' m, v' m⟫_ℂ) atTop (𝓝 L)) :
    Tendsto (fun m ↦ ⟪u m, v m⟫_ℂ) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun m ↦ ⟪u m, v m⟫_ℂ - ⟪u' m, v' m⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound (m : ℕ) : ‖⟪u m, v m⟫_ℂ - ⟪u' m, v' m⟫_ℂ‖ ≤
        ‖u m - u' m‖ * (‖v m - v' m‖ + Cv') + Cz * ‖v m - v' m‖ := by
      have hid : ⟪u m, v m⟫_ℂ - ⟪u' m, v' m⟫_ℂ =
          ⟪u m - u' m, v m⟫_ℂ + ⟪u' m, v m - v' m⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hid]
      have h1 : ‖⟪u m - u' m, v m⟫_ℂ‖ ≤ ‖u m - u' m‖ * (‖v m - v' m‖ + Cv') := by
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        calc ‖v m‖ = ‖(v m - v' m) + v' m‖ := by rw [sub_add_cancel]
          _ ≤ ‖v m - v' m‖ + ‖v' m‖ := norm_add_le _ _
          _ ≤ ‖v m - v' m‖ + Cv' := add_le_add le_rfl (hv' m)
      have h2 : ‖⟪u' m, v m - v' m⟫_ℂ‖ ≤ Cz * ‖v m - v' m‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu' m) (norm_nonneg _))
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have h01 := tendsto_zero_iff_norm_tendsto_zero.mp hu
    have h02 := tendsto_zero_iff_norm_tendsto_zero.mp hv
    simpa using (h01.mul (h02.add tendsto_const_nhds)).add (tendsto_const_nhds.mul h02)
  have hsum : Tendsto (fun m ↦ (⟪u m, v m⟫_ℂ - ⟪u' m, v' m⟫_ℂ) + ⟪u' m, v' m⟫_ℂ)
      atTop (𝓝 (0 + L)) := hdiff.add hL
  rw [zero_add] at hsum
  exact hsum.congr fun m ↦ sub_add_cancel _ _

private lemma tendsto_inner_blockFiniteSection_splittingEmbed {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (z z' : PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :
    Tendsto (fun m ↦ ⟪blockFiniteSection A m (splittingEmbed n m z),
        blockFiniteSection A m (splittingEmbed n m z')⟫_ℂ)
      atTop (𝓝 ⟪blockSplittingOp A z, blockSplittingOp A z'⟫_ℂ) := by
  let u : ℕ → PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →
      VecHardySpace (EuclideanSpace ℂ (Fin n)) := fun m w ↦
    blockFiniteInclusion n m (blockFiniteSection A m (splittingEmbed n m w))
  let u' : ℕ → PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) →
      VecHardySpace (EuclideanSpace ℂ (Fin n)) := fun m w ↦
    continuousBlockToeplitz A (w 0) +
      blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (w 1))
  have hu_eq (m : ℕ) (w) : u m w =
      blockFiniteProjection n m (continuousBlockToeplitz A (blockFiniteProjection n m (w 0))) +
        blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A)
          (blockFiniteProjection n m (w 1))) := by
    dsimp [u]
    have hs := congrArg (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ T (w 0 + blockFiniteReflection n m (w 1)))
      (zeroExtended_blockFiniteSection_eq A m)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap] at hs
    change blockFiniteInclusion n m (blockFiniteSection A m (splittingEmbed n m w)) =
        (blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L
          blockFiniteProjection n m) (w 0 + blockFiniteReflection n m (w 1)) at hs
    rw [hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
    have hp1 : blockFiniteProjection n m (blockFiniteReflection n m (w 1)) =
        blockFiniteReflection n m (w 1) :=
      DFunLike.congr_fun (blockFiniteProjection_comp_blockFiniteReflection n m) (w 1)
    rw [hp1, map_add, map_add]
    congr 1
    have hw0 := congrArg (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ blockFiniteReflection n m (T (w 1)))
      (blockFiniteReflection_comp_toeplitz_comp_blockFiniteReflection A m)
    have hwL : blockFiniteReflection n m ((blockFiniteReflection n m ∘L
        continuousBlockToeplitz A ∘L blockFiniteReflection n m) (w 1)) =
        blockFiniteProjection n m
          (continuousBlockToeplitz A (blockFiniteReflection n m (w 1))) := by
      simp only [ContinuousLinearMap.comp_apply]
      exact congrArg (fun S : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ S (continuousBlockToeplitz A
          (blockFiniteReflection n m (w 1)))) (blockFiniteReflection_comp_self n m)
    have hwR : blockFiniteReflection n m ((blockFiniteProjection n m ∘L
        continuousBlockToeplitz (reflectedSymbol A) ∘L blockFiniteProjection n m) (w 1)) =
        blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A)
          (blockFiniteProjection n m (w 1))) := by
      simp only [ContinuousLinearMap.comp_apply]
      exact congrArg (fun S : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ S (continuousBlockToeplitz (reflectedSymbol A)
          (blockFiniteProjection n m (w 1)))) (blockFiniteReflection_comp_blockFiniteProjection n m)
    rw [← hwL, hw0, hwR]
  have hu_diff (w) : Tendsto (fun m ↦ u m w - u' m w) atTop (𝓝 0) := by
    have heq (m : ℕ) : u m w - u' m w =
        ((blockFiniteProjection n m (continuousBlockToeplitz A (w 0)) -
          continuousBlockToeplitz A (w 0)) +
          blockFiniteProjection n m (continuousBlockToeplitz A
            (blockFiniteProjection n m (w 0) - w 0))) +
        blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A)
          (blockFiniteProjection n m (w 1) - w 1)) := by
      rw [hu_eq]
      dsimp [u']
      simp only [map_sub]
      abel
    simp_rw [heq]
    have h1 : Tendsto (fun m ↦ blockFiniteProjection n m (continuousBlockToeplitz A (w 0)) -
        continuousBlockToeplitz A (w 0)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_blockFiniteProjection n (continuousBlockToeplitz A (w 0))).sub_const
          (continuousBlockToeplitz A (w 0))
    have h2 : Tendsto (fun m ↦ blockFiniteProjection n m (continuousBlockToeplitz A
        (blockFiniteProjection n m (w 0) - w 0))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle (m : ℕ) : ‖blockFiniteProjection n m (continuousBlockToeplitz A
            (blockFiniteProjection n m (w 0) - w 0))‖ ≤
          ‖continuousBlockToeplitz A‖ * ‖blockFiniteProjection n m (w 0) - w 0‖ := by
        have hb1 := (blockFiniteProjection n m).le_opNorm
          (continuousBlockToeplitz A (blockFiniteProjection n m (w 0) - w 0))
        have hb2 := (continuousBlockToeplitz A).le_opNorm (blockFiniteProjection n m (w 0) - w 0)
        calc ‖blockFiniteProjection n m (continuousBlockToeplitz A
                (blockFiniteProjection n m (w 0) - w 0))‖
            ≤ 1 * ‖continuousBlockToeplitz A (blockFiniteProjection n m (w 0) - w 0)‖ :=
              hb1.trans (mul_le_mul_of_nonneg_right (norm_blockFiniteProjection_le n m)
                (norm_nonneg _))
          _ ≤ ‖continuousBlockToeplitz A‖ * ‖blockFiniteProjection n m (w 0) - w 0‖ := by
              rw [one_mul]; exact hb2
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
      have hw0 : Tendsto (fun m ↦ blockFiniteProjection n m (w 0) - w 0) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_blockFiniteProjection n (w 0)).sub_const (w 0)
      simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hw0)
    have h3 : Tendsto (fun m ↦ blockFiniteReflection n m
        (continuousBlockToeplitz (reflectedSymbol A)
          (blockFiniteProjection n m (w 1) - w 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle (m : ℕ) : ‖blockFiniteReflection n m
            (continuousBlockToeplitz (reflectedSymbol A)
              (blockFiniteProjection n m (w 1) - w 1))‖ ≤
          ‖continuousBlockToeplitz (reflectedSymbol A)‖ *
            ‖blockFiniteProjection n m (w 1) - w 1‖ := by
        have hb1 := (blockFiniteReflection n m).le_opNorm
          (continuousBlockToeplitz (reflectedSymbol A) (blockFiniteProjection n m (w 1) - w 1))
        have hb2 := (continuousBlockToeplitz (reflectedSymbol A)).le_opNorm
          (blockFiniteProjection n m (w 1) - w 1)
        calc ‖blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A)
                (blockFiniteProjection n m (w 1) - w 1))‖
            ≤ 1 * ‖continuousBlockToeplitz (reflectedSymbol A)
                (blockFiniteProjection n m (w 1) - w 1)‖ :=
              hb1.trans (mul_le_mul_of_nonneg_right (norm_blockFiniteReflection_le n m)
                (norm_nonneg _))
          _ ≤ ‖continuousBlockToeplitz (reflectedSymbol A)‖ *
                ‖blockFiniteProjection n m (w 1) - w 1‖ := by
              rw [one_mul]; exact hb2
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
      have hw1 : Tendsto (fun m ↦ blockFiniteProjection n m (w 1) - w 1) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_blockFiniteProjection n (w 1)).sub_const (w 1)
      simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hw1)
    simpa only [add_zero] using (h1.add h2).add h3
  have hu'_inner : Tendsto (fun m ↦ ⟪u' m z, u' m z'⟫_ℂ) atTop
      (𝓝 ⟪blockSplittingOp A z, blockSplittingOp A z'⟫_ℂ) := by
    have heq (m : ℕ) : ⟪u' m z, u' m z'⟫_ℂ =
        ⟪continuousBlockToeplitz A (z 0), continuousBlockToeplitz A (z' 0)⟫_ℂ +
        ⟪continuousBlockToeplitz A (z 0),
          blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z' 1))⟫_ℂ +
        star ⟪continuousBlockToeplitz A (z' 0),
          blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z 1))⟫_ℂ +
        ⟪continuousBlockToeplitz (reflectedSymbol A) (z 1),
          blockFiniteProjection n m (continuousBlockToeplitz (reflectedSymbol A) (z' 1))⟫_ℂ := by
      have hid : ⟪u' m z, u' m z'⟫_ℂ =
          ⟪continuousBlockToeplitz A (z 0) +
              blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z 1)),
            continuousBlockToeplitz A (z' 0) +
              blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z' 1))⟫_ℂ :=
        rfl
      rw [hid, inner_add_left, inner_add_right, inner_add_right]
      have h21 : ⟪blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z 1)),
            continuousBlockToeplitz A (z' 0)⟫_ℂ =
          star ⟪continuousBlockToeplitz A (z' 0),
            blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z 1))⟫_ℂ :=
        (inner_conj_symm _ _).symm
      have h22 : ⟪blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z 1)),
            blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z' 1))⟫_ℂ =
          ⟪continuousBlockToeplitz (reflectedSymbol A) (z 1),
            blockFiniteProjection n m (continuousBlockToeplitz (reflectedSymbol A) (z' 1))⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_blockFiniteReflection]
        exact congrArg (⟪continuousBlockToeplitz (reflectedSymbol A) (z 1), ·⟫_ℂ)
          (DFunLike.congr_fun (blockFiniteReflection_comp_self n m) _)
      rw [h21, h22]; ring
    simp_rw [heq]
    have ht1 : Tendsto (fun _ : ℕ ↦
        ⟪continuousBlockToeplitz A (z 0), continuousBlockToeplitz A (z' 0)⟫_ℂ) atTop
        (𝓝 ⟪continuousBlockToeplitz A (z 0), continuousBlockToeplitz A (z' 0)⟫_ℂ) :=
      tendsto_const_nhds
    have ht2 : Tendsto (fun m : ℕ ↦ ⟪continuousBlockToeplitz A (z 0),
        blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z' 1))⟫_ℂ)
        atTop (𝓝 0) := tendsto_inner_blockFiniteReflection n _ _
    have ht3 : Tendsto (fun m : ℕ ↦ star ⟪continuousBlockToeplitz A (z' 0),
        blockFiniteReflection n m (continuousBlockToeplitz (reflectedSymbol A) (z 1))⟫_ℂ)
        atTop (𝓝 0) := by
      simpa using (tendsto_inner_blockFiniteReflection n
        (continuousBlockToeplitz (reflectedSymbol A) (z 1))
        (continuousBlockToeplitz A (z' 0))).star
    have ht4 : Tendsto (fun m : ℕ ↦ ⟪continuousBlockToeplitz (reflectedSymbol A) (z 1),
        blockFiniteProjection n m (continuousBlockToeplitz (reflectedSymbol A) (z' 1))⟫_ℂ)
        atTop (𝓝 ⟪continuousBlockToeplitz (reflectedSymbol A) (z 1),
          continuousBlockToeplitz (reflectedSymbol A) (z' 1)⟫_ℂ) :=
      tendsto_const_nhds.inner (tendsto_blockFiniteProjection n _)
    have hsum : ⟪blockSplittingOp A z, blockSplittingOp A z'⟫_ℂ =
        ⟪continuousBlockToeplitz A (z 0), continuousBlockToeplitz A (z' 0)⟫_ℂ + 0 + 0 +
          ⟪continuousBlockToeplitz (reflectedSymbol A) (z 1),
            continuousBlockToeplitz (reflectedSymbol A) (z' 1)⟫_ℂ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [blockSplittingOp_apply_zero, blockSplittingOp_apply_one]; ring
    rw [hsum]
    exact ((ht1.add ht2).add ht3).add ht4
  have hu'_bdd (w) (m : ℕ) : ‖u' m w‖ ≤ ‖continuousBlockToeplitz A (w 0)‖ +
      ‖continuousBlockToeplitz (reflectedSymbol A) (w 1)‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have hle := (blockFiniteReflection n m).le_opNorm
      (continuousBlockToeplitz (reflectedSymbol A) (w 1))
    have hm := mul_le_mul_of_nonneg_right (norm_blockFiniteReflection_le n m)
      (norm_nonneg (continuousBlockToeplitz (reflectedSymbol A) (w 1)))
    rw [one_mul] at hm
    exact hle.trans hm
  have him : Tendsto (fun m ↦ ⟪u m z, u m z'⟫_ℂ) atTop
      (𝓝 ⟪blockSplittingOp A z, blockSplittingOp A z'⟫_ℂ) :=
    tendsto_inner_of_tendsto_sub (hu_diff z) (hu_diff z') (hu'_bdd z) (hu'_bdd z') hu'_inner
  refine him.congr fun m ↦ ?_
  rw [← (blockFiniteInclusion n m).inner_map_map]

/-- Asymptotic upper bound: `lim sup_{m → ∞} μ_r(H_m) ≤ μ_r(T_A ⊕ T_{\widetilde{A}})`. -/
theorem eventually_lowerSingularValue_blockFiniteSection_le {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (r : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hex : ∃ V : Submodule ℂ (PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))),
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V = r + 1) :
    ∀ᶠ m in atTop,
      (blockFiniteSection A m).lowerSingularValue r ≤
        (blockSplittingOp A).lowerSingularValue r + ε := by
  let μ := (blockSplittingOp A).lowerSingularValue r
  have hμ_nn : 0 ≤ μ := ContinuousLinearMap.lowerSingularValue_nonneg _ r
  obtain ⟨c', V, _hc'_nn, hc'_lt, hV_fin, hV_dim, hV_bound⟩ :=
    ContinuousLinearMap.exists_finrank_norm_le_of_lowerSingularValue_lt
      (blockSplittingOp A) hex (show μ < μ + ε / 2 by linarith)
  have hV_fin' : FiniteDimensional ℂ V := hV_fin
  let e0 := stdOrthonormalBasis ℂ V
  let e : OrthonormalBasis (Fin (r + 1)) ℂ V := e0.reindex (finCongr hV_dim)
  have hgram_norm : ∀ i j : Fin (r + 1),
      Tendsto (fun m ↦ ‖⟪splittingEmbed n m (e i).val, splittingEmbed n m (e j).val⟫_ℂ -
        ⟪(e i).val, (e j).val⟫_ℂ‖) atTop (𝓝 0) := fun i j ↦ by
    simpa [tendsto_zero_iff_norm_tendsto_zero] using
      (tendsto_inner_splittingEmbed (e i).val (e j).val).sub_const ⟪(e i).val, (e j).val⟫_ℂ
  have him_norm : ∀ i j : Fin (r + 1),
      Tendsto (fun m ↦ ‖⟪blockFiniteSection A m (splittingEmbed n m (e i).val),
          blockFiniteSection A m (splittingEmbed n m (e j).val)⟫_ℂ -
        ⟪blockSplittingOp A (e i).val, blockSplittingOp A (e j).val⟫_ℂ‖) atTop (𝓝 0) :=
    fun i j ↦ by
      simpa [tendsto_zero_iff_norm_tendsto_zero] using
        (tendsto_inner_blockFiniteSection_splittingEmbed A (e i).val (e j).val).sub_const
          ⟪blockSplittingOp A (e i).val, blockSplittingOp A (e j).val⟫_ℂ
  let gap : ℝ := (μ + ε) ^ 2 - (μ + ε / 2) ^ 2
  have hgap_pos : 0 < gap := by
    have : μ + ε / 2 < μ + ε := by linarith
    dsimp [gap]
    nlinarith
  obtain ⟨δ, hδ_pos, hδ_ineq⟩ : ∃ δ > 0, δ * (r + 1 : ℝ) < 1 / 2 ∧
      ((μ + ε / 2) ^ 2 + (r + 1 : ℝ) * δ) ≤ (μ + ε) ^ 2 * (1 - (r + 1 : ℝ) * δ) := by
    let denom : ℝ := (r + 1 : ℝ) * (1 + (μ + ε) ^ 2) + 1
    have hdenom_pos : 0 < denom := by positivity
    refine ⟨min (1 / (4 * (r + 1 : ℝ))) (gap / (2 * denom)), by positivity, ?_, ?_⟩
    · calc min (1 / (4 * (r + 1 : ℝ))) (gap / (2 * denom)) * (r + 1 : ℝ)
          ≤ (1 / (4 * (r + 1 : ℝ))) * (r + 1 : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 1 / 4 := by field_simp
        _ < 1 / 2 := by norm_num
    · have hmul : (r + 1 : ℝ) * min (1 / (4 * (r + 1 : ℝ))) (gap / (2 * denom)) *
          (1 + (μ + ε) ^ 2) ≤ gap / 2 := by
        calc (r + 1 : ℝ) * min (1 / (4 * (r + 1 : ℝ))) (gap / (2 * denom)) *
              (1 + (μ + ε) ^ 2)
            ≤ (r + 1 : ℝ) * (gap / (2 * denom)) * (1 + (μ + ε) ^ 2) := by
              gcongr; exact min_le_right _ _
          _ = gap / 2 * (((r + 1 : ℝ) * (1 + (μ + ε) ^ 2)) / denom) := by
              rw [← div_div]; ring
          _ ≤ gap / 2 * 1 := by
              refine mul_le_mul_of_nonneg_left ((div_le_one hdenom_pos).mpr ?_) (by positivity)
              dsimp [denom]; linarith
          _ = gap / 2 := mul_one _
      have hexp :
          (μ + ε) ^ 2 * (1 - (r + 1 : ℝ) * min (1 / (4 * (r + 1 : ℝ))) (gap / (2 * denom))) -
            ((μ + ε / 2) ^ 2 +
              (r + 1 : ℝ) * min (1 / (4 * (r + 1 : ℝ))) (gap / (2 * denom))) =
            gap - (r + 1 : ℝ) * min (1 / (4 * (r + 1 : ℝ))) (gap / (2 * denom)) *
              (1 + (μ + ε) ^ 2) := by
        dsimp [gap]; ring
      linarith
  have hev1 : ∀ᶠ m in atTop, ∀ i j : Fin (r + 1),
      ‖⟪splittingEmbed n m (e i).val, splittingEmbed n m (e j).val⟫_ℂ -
        ⟪(e i).val, (e j).val⟫_ℂ‖ ≤ δ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (hgram_norm i j).eventually (gt_mem_nhds hδ_pos) |>.mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ m in atTop, ∀ i j : Fin (r + 1),
      ‖⟪blockFiniteSection A m (splittingEmbed n m (e i).val),
          blockFiniteSection A m (splittingEmbed n m (e j).val)⟫_ℂ -
        ⟪blockSplittingOp A (e i).val, blockSplittingOp A (e j).val⟫_ℂ‖ ≤ δ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (him_norm i j).eventually (gt_mem_nhds hδ_pos) |>.mono fun _ h ↦ h.le
  refine (hev1.and hev2).mono fun m ⟨hm1, hm2⟩ ↦ ?_
  let Φm : V →L[ℂ] EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
    (splittingEmbed n m).comp V.subtypeL
  have hnorm1 (z : V) : |‖Φm z‖ ^ 2 - ‖z‖ ^ 2| ≤ (r + 1 : ℝ) * δ * ‖z‖ ^ 2 := by
    have := ContinuousLinearMap.abs_norm_sq_sub_norm_sq_le e Φm V.subtypeL hδ_pos.le
      (fun i j ↦ hm1 i j) z
    simpa [Φm] using this
  have hnorm2 (z : V) :
      |‖(blockFiniteSection A m).comp Φm z‖ ^ 2 - ‖(blockSplittingOp A).comp V.subtypeL z‖ ^ 2| ≤
        (r + 1 : ℝ) * δ * ‖z‖ ^ 2 := by
    have := ContinuousLinearMap.abs_norm_sq_sub_norm_sq_le e ((blockFiniteSection A m).comp Φm)
      ((blockSplittingOp A).comp V.subtypeL) hδ_pos.le (fun i j ↦ hm2 i j) z
    simpa [Φm] using this
  have hinj : Function.Injective (Φm : V →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1) × Fin n)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
    have hlow : (1 - (r + 1 : ℝ) * δ) * ‖z‖ ^ 2 ≤ ‖Φm z‖ ^ 2 := by
      linarith [(abs_le.mp (hnorm1 z)).1]
    rw [hz, norm_zero, zero_pow two_ne_zero] at hlow
    have hsq0 : ‖z‖ ^ 2 = 0 := le_antisymm (by nlinarith [hδ_ineq.1]) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let Vm : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :=
    Submodule.map (Φm : V →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1) × Fin n)) ⊤
  have hVm_dim : Module.finrank ℂ Vm = r + 1 := by
    have htop := ((⊤ : Submodule ℂ V).equivMapOfInjective
      (Φm : V →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1) × Fin n)) hinj).finrank_eq
    exact htop.symm.trans ((finrank_top ℂ V).trans hV_dim)
  refine ContinuousLinearMap.lowerSingularValue_le_of_exists (blockFiniteSection A m)
    (by linarith) inferInstance hVm_dim fun w hw ↦ ?_
  obtain ⟨z, -, rfl⟩ := Submodule.mem_map.mp hw
  have hlow : (1 - (r + 1 : ℝ) * δ) * ‖z‖ ^ 2 ≤ ‖Φm z‖ ^ 2 := by
    linarith [(abs_le.mp (hnorm1 z)).1]
  have hB : ‖blockSplittingOp A z.val‖ ≤ (μ + ε / 2) * ‖z‖ :=
    (hV_bound z.val z.property).trans (mul_le_mul_of_nonneg_right hc'_lt.le (norm_nonneg _))
  have hBsq : ‖blockSplittingOp A z.val‖ ^ 2 ≤ (μ + ε / 2) ^ 2 * ‖z‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hB 2
  have him_sq : ‖blockFiniteSection A m (Φm z)‖ ^ 2 ≤ (μ + ε) ^ 2 * ‖Φm z‖ ^ 2 := by
    have h2 : ‖blockFiniteSection A m (Φm z)‖ ^ 2 ≤
        ‖blockSplittingOp A z.val‖ ^ 2 + (r + 1 : ℝ) * δ * ‖z‖ ^ 2 := by
      have habs := (abs_le.mp (hnorm2 z)).2
      change ‖blockFiniteSection A m (Φm z)‖ ^ 2 - ‖blockSplittingOp A z.val‖ ^ 2 ≤
          (r + 1 : ℝ) * δ * ‖z‖ ^ 2 at habs
      linarith
    calc ‖blockFiniteSection A m (Φm z)‖ ^ 2
        ≤ ((μ + ε / 2) ^ 2 + (r + 1 : ℝ) * δ) * ‖z‖ ^ 2 := by linarith
      _ ≤ ((μ + ε) ^ 2 * (1 - (r + 1 : ℝ) * δ)) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hδ_ineq.2 (sq_nonneg _)
      _ = (μ + ε) ^ 2 * ((1 - (r + 1 : ℝ) * δ) * ‖z‖ ^ 2) := by ring
      _ ≤ (μ + ε) ^ 2 * ‖Φm z‖ ^ 2 := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
    two_ne_zero).mp (by simpa [mul_pow] using him_sq)

end UpperBound

section LowerBound

private def splittingLift (n m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin n) →L[ℂ]
      PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2
        ![blockFiniteInclusion n m (cosScaleOp n m x),
          blockFiniteReflection n m (blockFiniteInclusion n m (sinScaleOp n m x))]
      map_add' := fun x y ↦ by
        apply PiLp.ext; intro i; fin_cases i
        · simp [map_add]
        · simp [map_add]
      map_smul' := fun c x ↦ by
        apply PiLp.ext; intro i; fin_cases i
        · simp [map_smul]
        · simp [map_smul] }
    1
    fun x ↦ by
      rw [one_mul]
      have hw :
          ‖blockFiniteReflection n m (blockFiniteInclusion n m (sinScaleOp n m x))‖ ^ 2 =
            ‖sinScaleOp n m x‖ ^ 2 := by
        rw [norm_blockFiniteReflection_blockFiniteInclusion]
      have hsq : ‖WithLp.toLp 2 ![blockFiniteInclusion n m (cosScaleOp n m x),
            blockFiniteReflection n m (blockFiniteInclusion n m (sinScaleOp n m x))]‖ ^ 2 =
          ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (blockFiniteInclusion n m).norm_map,
          hw, norm_cosScaleOp_sq_add_sinScaleOp_sq]
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq).le

private lemma norm_splittingLift (n m : ℕ) (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    ‖splittingLift n m x‖ = ‖x‖ := by
  have hw : ‖blockFiniteReflection n m (blockFiniteInclusion n m (sinScaleOp n m x))‖ ^ 2 =
      ‖sinScaleOp n m x‖ ^ 2 := by
    rw [norm_blockFiniteReflection_blockFiniteInclusion]
  have hsq : ‖splittingLift n m x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖WithLp.toLp 2 ![blockFiniteInclusion n m (cosScaleOp n m x),
        blockFiniteReflection n m (blockFiniteInclusion n m (sinScaleOp n m x))]‖ ^ 2 = ‖x‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (blockFiniteInclusion n m).norm_map,
      hw, norm_cosScaleOp_sq_add_sinScaleOp_sq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private lemma isometry_splittingLift (n m : ℕ) : Isometry (splittingLift n m) :=
  AddMonoidHomClass.isometry_of_norm (splittingLift n m) (norm_splittingLift n m)

private lemma norm_sq_commutator_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H D : E →L[ℂ] E) {B η : ℝ} (hH : ‖H‖ ≤ B) (hD : ‖D‖ ≤ 1) (hB : 0 ≤ B)
    (hcomm : ‖H ∘L D - D ∘L H‖ ≤ η) (x : E) :
    ‖H (D x)‖ ^ 2 ≤ ‖D (H x)‖ ^ 2 + (2 * B * η) * ‖x‖ ^ 2 := by
  have h1 : ‖H (D x)‖ ≤ B * ‖x‖ := by
    calc ‖H (D x)‖ ≤ ‖H‖ * ‖D x‖ := H.le_opNorm _
      _ ≤ B * (‖D‖ * ‖x‖) := mul_le_mul hH (D.le_opNorm x) (norm_nonneg _) hB
      _ ≤ B * (1 * ‖x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) hB
      _ = B * ‖x‖ := by ring
  have h2 : ‖D (H x)‖ ≤ B * ‖x‖ := by
    calc ‖D (H x)‖ ≤ ‖D‖ * ‖H x‖ := D.le_opNorm _
      _ ≤ 1 * (‖H‖ * ‖x‖) := mul_le_mul hD (H.le_opNorm x) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (B * ‖x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hH (norm_nonneg _)) zero_le_one
      _ = B * ‖x‖ := by ring
  have hd : ‖H (D x)‖ - ‖D (H x)‖ ≤ η * ‖x‖ := by
    calc ‖H (D x)‖ - ‖D (H x)‖
        ≤ ‖H (D x) - D (H x)‖ := norm_sub_norm_le _ _
      _ = ‖(H ∘L D - D ∘L H) x‖ := by rfl
      _ ≤ ‖H ∘L D - D ∘L H‖ * ‖x‖ := (H ∘L D - D ∘L H).le_opNorm x
      _ ≤ η * ‖x‖ := mul_le_mul_of_nonneg_right hcomm (norm_nonneg x)
  have hsum : ‖H (D x)‖ + ‖D (H x)‖ ≤ 2 * B * ‖x‖ := by linarith
  have hprod : (‖H (D x)‖ - ‖D (H x)‖) * (‖H (D x)‖ + ‖D (H x)‖) ≤
      (η * ‖x‖) * (2 * B * ‖x‖) := by
    by_cases hneg : 0 ≤ ‖H (D x)‖ - ‖D (H x)‖
    · exact mul_le_mul hd hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (le_trans hneg hd)
    · have hleft : (‖H (D x)‖ - ‖D (H x)‖) * (‖H (D x)‖ + ‖D (H x)‖) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hη_nn : 0 ≤ η := (norm_nonneg _).trans hcomm
      exact hleft.trans (mul_nonneg (mul_nonneg hη_nn (norm_nonneg _))
        (mul_nonneg (mul_nonneg two_pos.le hB) (norm_nonneg _)))
  linarith

private lemma tendsto_norm_comp_zero_of_isCompactOperator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : ℕ → E →L[ℂ] E} (C : ℝ) (hB : ∀ k, ‖B k‖ ≤ C)
    (hlim : ∀ f, Tendsto (fun k ↦ B k f) atTop (𝓝 0))
    (K : E →L[ℂ] E) (hK : IsCompactOperator ⇑K) :
    Tendsto (fun k ↦ ‖B k ∘L K‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator (C := C) hB hlim K hK)

private lemma eventually_norm_blockSplittingOp_splittingLift_sq_le {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x : EuclideanSpace ℂ (Fin (m + 1) × Fin n),
      ‖blockSplittingOp A (splittingLift n m x)‖ ^ 2 ≤
        ‖blockFiniteSection A m x‖ ^ 2 + ε * ‖x‖ ^ 2 := by
  let KL := blockSemicommutator (star A) A
  let KR := blockSemicommutator (star (reflectedSymbol A)) (reflectedSymbol A)
  have hconv (K : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n))) (hK : IsCompactOperator ⇑K) :
      Tendsto (fun k ↦ ‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k) ∘L K‖)
        atTop (𝓝 0) :=
    tendsto_norm_comp_zero_of_isCompactOperator 2
      (fun k ↦ (norm_sub_le _ _).trans (by
        have h1 : ‖ContinuousLinearMap.id ℂ (VecHardySpace (EuclideanSpace ℂ (Fin n)))‖ ≤ 1 :=
          ContinuousLinearMap.norm_id_le
        linarith [norm_blockFiniteProjection_le n k]))
      (fun f ↦ by
        simpa [sub_self] using (tendsto_blockFiniteProjection n f).const_sub f)
      K hK
  have hKL := hconv KL (isCompactOperator_blockSemicommutator (star A) A)
  have hKR := hconv KR
    (isCompactOperator_blockSemicommutator (star (reflectedSymbol A)) (reflectedSymbol A))
  obtain ⟨kL, hkL⟩ :=
    eventually_atTop.mp (hKL.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)))
  obtain ⟨kR, hkR⟩ :=
    eventually_atTop.mp (hKR.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)))
  let k₀ : ℕ := max kL kR
  have hkL₀ : ‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L KL‖ < ε / 8 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hkL k₀ (le_max_left _ _)
  have hkR₀ : ‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L KR‖ < ε / 8 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hkR k₀ (le_max_right _ _)
  let M_K : ℝ := ‖KL‖ + ‖KR‖ + 1
  let B : ℝ := ‖continuousBlockToeplitz A‖
  have hB_nn : 0 ≤ B := norm_nonneg (continuousBlockToeplitz A)
  let η : ℝ := ε / (4 * (2 * B + 1))
  have hη_pos : 0 < η := by positivity
  have hcomm_ev := tendsto_commutator_cosScaleOp_sinScaleOp A hη_pos
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (Real.pi * (k₀ : ℝ) * M_K / (2 * (ε / 8)))
  refine (hcomm_ev.and (eventually_ge_atTop (max (max k₀ 1) M₁))).mono
    fun m ⟨⟨hcc, hcs⟩, hm⟩ x ↦ ?_
  have hk₀_le : k₀ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hm_pos : 0 < m :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm))
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hcut_mk : (Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * M_K ≤ ε / 8 := by
    have hM₁_lt : Real.pi * (k₀ : ℝ) * M_K / (2 * (ε / 8)) < (m : ℝ) :=
      hM₁.trans_le (by exact_mod_cast le_trans (le_max_right _ _) hm)
    have hlt' := (div_lt_iff₀ (show 0 < 2 * (ε / 8) by positivity)).mp hM₁_lt
    calc (Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * M_K
        = (Real.pi * (k₀ : ℝ) * M_K) / (2 * (m : ℝ)) := by ring
      _ ≤ ε / 8 := (div_le_iff₀ (mul_pos two_pos hm_real)).mpr (by linarith)
  let Cx := cosScaleOp n m x
  let Sx := sinScaleOp n m x
  let fR := blockFiniteReflection n m (blockFiniteInclusion n m Cx)
  let fL := blockFiniteInclusion n m Sx
  have hfR_le : ‖fR‖ ≤ ‖x‖ := by
    rw [norm_blockFiniteReflection_blockFiniteInclusion]
    exact (cosScaleOp n m).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right (norm_cosScaleOp_le n m) (norm_nonneg x) |>.trans_eq (one_mul _))
  have hfL_le : ‖fL‖ ≤ ‖x‖ := by
    rw [(blockFiniteInclusion n m).norm_map]
    exact (sinScaleOp n m).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right (norm_sinScaleOp_le n m) (norm_nonneg x) |>.trans_eq (one_mul _))
  have henergy : ‖blockSplittingOp A (splittingLift n m x)‖ ^ 2 =
      ‖blockFiniteSection A m Cx‖ ^ 2 + ‖blockFiniteSection A m Sx‖ ^ 2 +
        ((⟪fR, KR fR⟫_ℂ).re + (⟪fL, KL fL⟫_ℂ).re) := by
    rw [norm_blockSplittingOp_sq]
    change ‖continuousBlockToeplitz A (blockFiniteInclusion n m Cx)‖ ^ 2 +
        ‖continuousBlockToeplitz (reflectedSymbol A)
          (blockFiniteReflection n m (blockFiniteInclusion n m Sx))‖ ^ 2 = _
    rw [norm_continuousBlockToeplitz_inclusion_sq A Cx,
      norm_reflected_continuousBlockToeplitz_reflection_sq A Sx]
    dsimp [fR, fL, KR, KL]
    ring
  have hKR_bound : (⟪fR, KR fR⟫_ℂ).re ≤ (ε / 4) * ‖x‖ ^ 2 := by
    have hb := inner_compact_bound_of_blockFiniteProjection KR k₀ fR
    have hpR : ‖blockFiniteProjection n k₀ fR‖ ≤ (Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * ‖x‖ :=
      norm_blockFiniteProjection_reflection_cosScaleOp_le hk₀_le hm_pos x
    have hKR_le : ‖KR‖ ≤ M_K := by dsimp [M_K]; linarith [norm_nonneg KL]
    have ht1 : ‖blockFiniteProjection n k₀ fR‖ * ‖KR‖ * ‖fR‖ ≤ (ε / 8) * ‖x‖ ^ 2 := by
      calc ‖blockFiniteProjection n k₀ fR‖ * ‖KR‖ * ‖fR‖
          ≤ ((Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * ‖x‖) * M_K * ‖x‖ := by
            gcongr
        _ = ((Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * M_K) * ‖x‖ ^ 2 := by ring
        _ ≤ (ε / 8) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcut_mk (sq_nonneg _)
    have ht2 : ‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L KR‖ * ‖fR‖ ^ 2 ≤
        (ε / 8) * ‖x‖ ^ 2 :=
      mul_le_mul hkR₀.le (pow_le_pow_left₀ (norm_nonneg _) hfR_le 2) (sq_nonneg _) (by positivity)
    exact (le_abs_self _).trans (hb.trans (by linarith))
  have hKL_bound : (⟪fL, KL fL⟫_ℂ).re ≤ (ε / 4) * ‖x‖ ^ 2 := by
    have hb := inner_compact_bound_of_blockFiniteProjection KL k₀ fL
    have hpL : ‖blockFiniteProjection n k₀ fL‖ ≤ (Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * ‖x‖ :=
      norm_blockFiniteProjection_inclusion_sinScaleOp_le hk₀_le hm_pos x
    have hKL_le : ‖KL‖ ≤ M_K := by dsimp [M_K]; linarith [norm_nonneg KR]
    have ht1 : ‖blockFiniteProjection n k₀ fL‖ * ‖KL‖ * ‖fL‖ ≤ (ε / 8) * ‖x‖ ^ 2 := by
      calc ‖blockFiniteProjection n k₀ fL‖ * ‖KL‖ * ‖fL‖
          ≤ ((Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * ‖x‖) * M_K * ‖x‖ := by
            gcongr
        _ = ((Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * M_K) * ‖x‖ ^ 2 := by ring
        _ ≤ (ε / 8) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcut_mk (sq_nonneg _)
    have ht2 : ‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L KL‖ * ‖fL‖ ^ 2 ≤
        (ε / 8) * ‖x‖ ^ 2 :=
      mul_le_mul hkL₀.le (pow_le_pow_left₀ (norm_nonneg _) hfL_le 2) (sq_nonneg _) (by positivity)
    exact (le_abs_self _).trans (hb.trans (by linarith))
  have hB_eta : 2 * B * η ≤ ε / 4 := by
    have h2B : 2 * B + 1 ≠ 0 := by positivity
    calc 2 * B * η = (ε / 4) * ((2 * B) / (2 * B + 1)) := by dsimp [η]; field_simp
      _ ≤ (ε / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
            (by positivity)
      _ = ε / 4 := mul_one _
  have hc_sq : ‖blockFiniteSection A m Cx‖ ^ 2 ≤
      ‖cosScaleOp n m (blockFiniteSection A m x)‖ ^ 2 + (ε / 4) * ‖x‖ ^ 2 := by
    have hb := norm_sq_commutator_apply_le (blockFiniteSection A m) (cosScaleOp n m)
      (norm_blockFiniteSection_le A m) (norm_cosScaleOp_le n m) hB_nn hcc x
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB_eta (sq_nonneg _)))
  have hs_sq : ‖blockFiniteSection A m Sx‖ ^ 2 ≤
      ‖sinScaleOp n m (blockFiniteSection A m x)‖ ^ 2 + (ε / 4) * ‖x‖ ^ 2 := by
    have hb := norm_sq_commutator_apply_le (blockFiniteSection A m) (sinScaleOp n m)
      (norm_blockFiniteSection_le A m) (norm_sinScaleOp_le n m) hB_nn hcs x
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB_eta (sq_nonneg _)))
  have hpyth := norm_cosScaleOp_sq_add_sinScaleOp_sq n m (blockFiniteSection A m x)
  linarith

private lemma exists_finrank_eq_euclideanSpace {n : ℕ} [NeZero n] {r m : ℕ} (hrm : r ≤ m) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)),
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V = r + 1 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcard : r + 1 ≤ Fintype.card (Fin (m + 1) × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc r + 1 ≤ m + 1 := Nat.succ_le_succ hrm
      _ = (m + 1) * 1 := (mul_one _).symm
      _ ≤ (m + 1) * n := Nat.mul_le_mul_left _ hn_pos
  let b := EuclideanSpace.basisFun (Fin (m + 1) × Fin n) ℂ
  let e := (Fintype.equivFin (Fin (m + 1) × Fin n)).symm
  let v : Fin (r + 1) → EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
    fun k ↦ b (e ⟨k.val, k.isLt.trans_le hcard⟩)
  have hv_inj : Function.Injective (fun k : Fin (r + 1) ↦ e ⟨k.val, k.isLt.trans_le hcard⟩) := by
    intro i j hij
    have hfin := congrArg Fin.val (e.injective hij)
    exact Fin.ext hfin
  have hv_li : LinearIndependent ℂ v := (b.orthonormal.comp _ hv_inj).linearIndependent
  refine ⟨Submodule.span ℂ (Set.range v),
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v), ?_⟩
  rw [finrank_span_eq_card hv_li, Fintype.card_fin]

/-- Asymptotic lower bound: `lim inf_{m → ∞} μ_r(H_m) ≥ μ_r(T_A ⊕ T_{\widetilde{A}})`. -/
theorem eventually_le_lowerSingularValue_blockFiniteSection {n : ℕ} [NeZero n]
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      (blockSplittingOp A).lowerSingularValue r - ε ≤
        (blockFiniteSection A m).lowerSingularValue r := by
  let μ := (blockSplittingOp A).lowerSingularValue r
  have hμ_nn : 0 ≤ μ := ContinuousLinearMap.lowerSingularValue_nonneg _ r
  by_cases hμ_le : μ ≤ ε
  · refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
    exact (sub_nonpos.mpr hμ_le).trans (ContinuousLinearMap.lowerSingularValue_nonneg _ r)
  · have hε_lt : ε < μ := lt_of_not_ge hμ_le
    let δ : ℝ := μ ^ 2 - (μ - ε) ^ 2
    have hδ_pos : 0 < δ := by
      have : 0 < μ - ε := sub_pos.mpr hε_lt
      nlinarith
    have hev_lift := eventually_norm_blockSplittingOp_splittingLift_sq_le A hδ_pos
    refine (hev_lift.and (eventually_ge_atTop r)).mono fun m ⟨hm_lift, hm_r⟩ ↦ ?_
    refine ContinuousLinearMap.le_lowerSingularValue_of_forall (blockFiniteSection A m)
      (exists_finrank_eq_euclideanSpace hm_r) fun c V hc_nn hV_fin hV_dim hb ↦ ?_
    let Ψm : EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
        PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n))) :=
      (splittingLift n m : _ →ₗ[ℂ] _)
    let W : Submodule ℂ (PiLp 2 (fun _ : Fin 2 ↦ VecHardySpace (EuclideanSpace ℂ (Fin n)))) :=
      Submodule.map Ψm V
    have hΨ_inj : Function.Injective Ψm := (isometry_splittingLift n m).injective
    have : FiniteDimensional ℂ V := hV_fin
    have hW_fin : FiniteDimensional ℂ W := (V.equivMapOfInjective Ψm hΨ_inj).finiteDimensional
    have hW_dim : Module.finrank ℂ W = r + 1 := by
      rw [← hV_dim]
      exact (V.equivMapOfInjective Ψm hΨ_inj).finrank_eq.symm
    have hμ_le_sqrt : μ ≤ Real.sqrt (c ^ 2 + δ) := by
      refine ContinuousLinearMap.lowerSingularValue_le_of_exists (blockSplittingOp A)
        (Real.sqrt_nonneg _) hW_fin hW_dim fun z hz ↦ ?_
      obtain ⟨x, hxV, rfl⟩ := Submodule.mem_map.mp hz
      have hx_norm : ‖splittingLift n m x‖ = ‖x‖ := norm_splittingLift n m x
      have h1 := hm_lift x
      have h2 : ‖blockFiniteSection A m x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hb x hxV) 2
      have hsq : ‖blockSplittingOp A (splittingLift n m x)‖ ^ 2 ≤
          (Real.sqrt (c ^ 2 + δ) * ‖splittingLift n m x‖) ^ 2 := by
        rw [hx_norm, mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp hsq
    have hμ_sq : μ ^ 2 ≤ (Real.sqrt (c ^ 2 + δ)) ^ 2 :=
      pow_le_pow_left₀ hμ_nn hμ_le_sqrt 2
    rw [Real.sq_sqrt (by positivity)] at hμ_sq
    have hsub_sq : (μ - ε) ^ 2 ≤ c ^ 2 := by dsimp [δ] at hμ_sq; linarith
    exact (pow_le_pow_iff_left₀ (sub_pos.mpr hε_lt).le hc_nn two_ne_zero).mp hsub_sq

/-- Variational lower singular values of finite block Toeplitz sections converge to those of the
two-boundary splitting operator `T_A ⊕ T_{\widetilde{A}}`. -/
theorem tendsto_lowerSingularValue_blockFiniteSection {n : ℕ} [NeZero n]
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (r : ℕ) :
    Tendsto (fun m ↦ (blockFiniteSection A m).lowerSingularValue r) atTop
      (𝓝 ((blockSplittingOp A).lowerSingularValue r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := eventually_lowerSingularValue_blockFiniteSection_le A r (half_pos hε)
    (exists_finrank_eq_piLp_vecHardy r)
  have h2 := eventually_le_lowerSingularValue_blockFiniteSection A r (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨hle, hge⟩ := hN m hm
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For `n ≥ 1` and each fixed offset `r : ℕ`, the `(M - 1 - r)`-th descending singular value of
`blockFiniteSection A m` (where `M = (m + 1) * n`) converges to
`(blockSplittingOp A).lowerSingularValue r`. -/
theorem tendsto_singularValues_rev_blockFiniteSection {n : ℕ} [NeZero n]
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (r : ℕ) :
    Tendsto (fun m ↦ (blockFiniteSection A m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r)) atTop
      (𝓝 ((blockSplittingOp A).lowerSingularValue r)) := by
  refine (tendsto_lowerSingularValue_blockFiniteSection A r).congr' ?_
  filter_upwards [eventually_ge_atTop r] with m hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hfin_eq : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) = (m + 1) * n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hr_lt : r < Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) := by
    rw [hfin_eq]
    calc r < m + 1 := Nat.lt_succ_of_le hm
      _ = (m + 1) * 1 := (mul_one _).symm
      _ ≤ (m + 1) * n := Nat.mul_le_mul_left _ hn_pos
  exact ContinuousLinearMap.lowerSingularValue_finiteDim (blockFiniteSection A m) hr_lt

/-- **Bottcher's K-splitting theorem** for finite block Toeplitz sections of an invertible
continuous matrix symbol `A`: for `r < splittingNullity A` the `r`-th smallest singular value
converges to `0`, while for `splittingNullity A ≤ r` it converges to a strictly positive limit
`μ > 0`. -/
theorem k_splitting_blockFiniteSection {n : ℕ} [NeZero n]
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (∀ r < splittingNullity A,
      Tendsto (fun m ↦ (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r)) atTop (𝓝 0)) ∧
    (∀ r, splittingNullity A ≤ r →
      ∃ μ > 0, Tendsto (fun m ↦ (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r)) atTop (𝓝 μ)) := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simpa [lowerSingularValue_blockSplittingOp_eq_zero hA hr] using
      tendsto_singularValues_rev_blockFiniteSection A r
  · exact ⟨(blockSplittingOp A).lowerSingularValue r,
      lowerSingularValue_blockSplittingOp_pos hA hr,
      tendsto_singularValues_rev_blockFiniteSection A r⟩

/-- Each of the `K = splittingNullity A` smallest singular value modes yields a sequence of unit
right singular vectors `v_m` satisfying `‖H_m(A) v_m‖ → 0` as `m → ∞`. -/
theorem tendsto_norm_apply_rightSingularBasis_of_lt_splittingNullity {n : ℕ} [NeZero n]
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0)
    {r : ℕ} (hr : r < splittingNullity A) :
    ∃ v : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin n),
      (∀ m, ‖v m‖ = 1) ∧
      (∀ m, r < Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) →
        ‖blockFiniteSection A m (v m)‖ =
          (blockFiniteSection A m :
            EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
              EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
            (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r)) ∧
      Tendsto (fun m ↦ ‖blockFiniteSection A m (v m)‖) atTop (𝓝 0) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdim_pos (m : ℕ) :
      0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos (Nat.succ_pos m) hn_pos
  let idx (m : ℕ) : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n))) :=
    ⟨Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (hdim_pos m) Nat.zero_lt_one)⟩
  let v : ∀ m : ℕ, EuclideanSpace ℂ (Fin (m + 1) × Fin n) := fun m ↦
    (blockFiniteSection A m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin n)).rightSingularBasis (idx m)
  refine ⟨v, fun m ↦ ?_, fun m _ ↦ ?_, ?_⟩
  · exact ((blockFiniteSection A m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin n)).rightSingularBasis.orthonormal.1 (idx m))
  · exact LinearMap.norm_apply_rightSingularBasis _ (idx m)
  · have hfn : ∀ m : ℕ, ‖blockFiniteSection A m (v m)‖ =
        (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin n)).singularValues
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin n)) - 1 - r) := fun m ↦
      LinearMap.norm_apply_rightSingularBasis _ (idx m)
    simp_rw [hfn]
    exact (k_splitting_blockFiniteSection hA).1 r hr

end LowerBound

section Witnesses

/-- Non-vacuity witness: the scalar backward shift `A(t) = e_{-1}(t)` (`1 × 1` symbol) is
nowhere vanishing with `splittingNullity A = 1`, its smallest singular value `s_m(H_m)` converges
to `0`, and `s_{m-1}(H_m)` converges to a strictly positive limit. -/
private lemma exists_k_splitting_blockFiniteSection_witness :
    ∃ A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ),
      (∀ t : UnitAddCircle, (A t).det ≠ 0) ∧
      splittingNullity A = 1 ∧
      Tendsto (fun m ↦ (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 1) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 1)).singularValues m) atTop (𝓝 0) ∧
      ∃ μ > 0, Tendsto (fun m ↦ (blockFiniteSection A m :
          EuclideanSpace ℂ (Fin (m + 1) × Fin 1) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin (m + 1) × Fin 1)).singularValues (m - 1)) atTop (𝓝 μ) := by
  let A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ) :=
    ofMatrixContinuousMap (Matrix.of ![![AddCircle.fourier (T := 1) (-1)]])
  have hAne (t : UnitAddCircle) : (A t).det ≠ 0 := by
    have hdet : (A t).det = AddCircle.fourier (T := 1) (-1) t := by simp [A]
    rw [hdet]
    exact fourier_apply_ne_zero (-1) t
  have hdet_eq : detContinuousMap A = AddCircle.fourier (T := 1) (-1) := by ext t; simp [A]
  have hsplit : splittingNullity A = 1 := by
    rw [splittingNullity_def, (coburn_alternative_finOne hAne).2, hdet_eq,
      circleWindingNumber_fourier]
    norm_num
  have hks := k_splitting_blockFiniteSection hAne
  have hfin (m : ℕ) : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1) × Fin 1)) - 1 = m := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨A, hAne, hsplit, ?_, ?_⟩
  · have h0 := hks.1 0 (by omega)
    simpa [hfin] using h0
  · obtain ⟨μ, hμ, h1⟩ := hks.2 1 (by omega)
    refine ⟨μ, hμ, ?_⟩
    simpa [hfin] using h1

end Witnesses

end PaperLib.BlockToeplitz
end
end
