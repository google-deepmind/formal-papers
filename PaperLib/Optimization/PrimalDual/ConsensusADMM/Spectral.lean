/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.PrimalDual.ConsensusADMM.Operator
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral and Orthogonal-Subspace Decomposition of Consensus ADMM

This module develops the orthogonal fixed-point decomposition, complex norm-dissipation identity,
and reduced-subspace Schur stability theory for the relaxed directed-edge consensus ADMM operator
`PaperLib.Optimization.consensusAdmmMatrix` on finite simple graphs:

1. **Fixed-point subspace and orthonormal basis decomposition**:
   - `PaperLib.Optimization.consensusAdmmFixedSubmodule`: kernel
     `LinearMap.ker (1 - T.toEuclideanLin)` in `EuclideanSpace ℝ (G.Dart × F)`.
   - `PaperLib.Optimization.consensusAdmmKernelRank`, `PaperLib.Optimization.consensusAdmmPerpRank`:
     dimensions of the fixed-point subspace `K` and its orthogonal complement `Kᗮ`.
   - `PaperLib.Optimization.consensusAdmmBasisB`, `PaperLib.Optimization.consensusAdmmBasisM`:
     orthonormal column matrices `B` and `M` for `K` and `Kᗮ` built from `stdOrthonormalBasis`,
     satisfying `Bᵀ * B = 1`, `Mᵀ * M = 1`, `Mᵀ * B = 0`, `Bᵀ * M = 0`, and `B * Bᵀ + M * Mᵀ = 1`.
2. **Exact norm-dissipation identity and kernel characterization**:
   - Complex reflection matrix `PaperLib.Optimization.consensusAdmmReflectionComplex` and complex
     ADMM transition matrix `PaperLib.Optimization.consensusAdmmMatrixComplex`, satisfying exact
     degree-fiber norm dissipation
     (`PaperLib.Optimization.sum_norm_sq_consensusAdmmReflectionComplex_mulVec`,
     `PaperLib.Optimization.sum_norm_sq_consensusAdmmMatrixComplex_mulVec`).
   - Kernel and adjoint-kernel characterizations (`PaperLib.Optimization.consensusAdmm_fixedPt_iff`,
     `PaperLib.Optimization.consensusAdmm_transpose_fixedPt_iff`) for `0 < ρ` and `β ∈ Set.Ioo 0 1`,
     yielding `Dᵀ * B = 0`, `(1 + S) * B = 0`, `Bᵀ * b = 0`, and `T * M = M * (Mᵀ * T * M)`.
3. **Reduced subsystem, Schur stability, and equilibrium reconstruction**:
   - `PaperLib.Optimization.consensusAdmmReducedMatrix`,
     `PaperLib.Optimization.consensusAdmmReducedInput`,
     `PaperLib.Optimization.consensusAdmmReducedProxy`, and
     `PaperLib.Optimization.consensusAdmmReducedEq`.
   - Orthogonality invariance `PaperLib.Optimization.admmLocalProxy_eq_reducedProxy`, Schur
     stability `PaperLib.Optimization.consensusAdmmReducedMatrix_isSchurStable`, nonsingularity
     `PaperLib.Optimization.isUnit_one_sub_consensusAdmmReducedMatrix`, equilibrium fixed-point and
     global consensus averaging (`PaperLib.Optimization.consensusAdmmReducedEq_fixed`,
     `PaperLib.Optimization.consensusAdmmReducedEq_step`,
     `PaperLib.Optimization.card_mul_consensusAdmmReducedProxy_eq_of_preconnected`,
     `PaperLib.Optimization.consensusAdmmReducedProxy_eq_avg_of_connected`), Euclidean Lipschitz
     stability `PaperLib.Optimization.norm_toLp_two_consensusAdmmReducedEq_sub_le`, and an
     explicit `K₂` example
     (`PaperLib.Optimization.completeFinTwo_consensusAdmmReducedMatrix_isSchurStable`).

## Main declarations

- **Fixed-point subspace and orthonormal bases**:
  `PaperLib.Optimization.consensusAdmmFixedSubmodule`,
  `PaperLib.Optimization.consensusAdmmFixedSubmodule_def`,
  `PaperLib.Optimization.mem_consensusAdmmFixedSubmodule_iff`,
  `PaperLib.Optimization.consensusAdmmKernelRank`,
  `PaperLib.Optimization.consensusAdmmKernelRank_def`,
  `PaperLib.Optimization.consensusAdmmPerpRank`,
  `PaperLib.Optimization.consensusAdmmPerpRank_def`, `PaperLib.Optimization.consensusAdmmBasisB`,
  `PaperLib.Optimization.consensusAdmmBasisB_def`,
  `PaperLib.Optimization.consensusAdmmBasisB_apply`, `PaperLib.Optimization.consensusAdmmBasisM`,
  `PaperLib.Optimization.consensusAdmmBasisM_def`,
  `PaperLib.Optimization.consensusAdmmBasisM_apply`,
  `PaperLib.Optimization.consensusAdmmBasisB_transpose_mul_self`,
  `PaperLib.Optimization.consensusAdmmBasisM_transpose_mul_self`,
  `PaperLib.Optimization.consensusAdmmBasisM_transpose_mul_basisB`,
  `PaperLib.Optimization.consensusAdmmBasisB_transpose_mul_basisM`,
  `PaperLib.Optimization.consensusAdmmBasisB_mul_transpose_add_basisM`.
- **Complex norm dissipation and kernel characterization**:
  `PaperLib.Optimization.consensusAdmmReflectionComplex`,
  `PaperLib.Optimization.consensusAdmmReflectionComplex_def`,
  `PaperLib.Optimization.consensusAdmmMatrixComplex`,
  `PaperLib.Optimization.consensusAdmmMatrixComplex_def`,
  `PaperLib.Optimization.consensusAdmmMatrixComplex_eq_convex_comb`,
  `PaperLib.Optimization.sum_norm_sq_consensusAdmmReflectionComplex_mulVec`,
  `PaperLib.Optimization.sum_norm_sq_consensusAdmmMatrixComplex_mulVec`,
  `PaperLib.Optimization.consensusAdmm_fixedPt_iff`,
  `PaperLib.Optimization.consensusAdmm_transpose_fixedPt_iff`,
  `PaperLib.Optimization.dartIncidenceMatrix_transpose_mul_basisB`,
  `PaperLib.Optimization.one_add_dartSwapMatrix_mul_basisB`,
  `PaperLib.Optimization.consensusAdmmBasisB_transpose_mul_input`,
  `PaperLib.Optimization.consensusAdmmMatrix_mul_basisM`.
- **Reduced subsystem and Schur stability**: `PaperLib.Optimization.consensusAdmmReducedMatrix`,
  `PaperLib.Optimization.consensusAdmmReducedMatrix_def`,
  `PaperLib.Optimization.consensusAdmmReducedInput`,
  `PaperLib.Optimization.consensusAdmmReducedInput_def`,
  `PaperLib.Optimization.consensusAdmmReducedProxy`,
  `PaperLib.Optimization.consensusAdmmReducedProxy_def`,
  `PaperLib.Optimization.consensusAdmmReducedEq`,
  `PaperLib.Optimization.consensusAdmmReducedEq_def`,
  `PaperLib.Optimization.admmLocalProxy_eq_reducedProxy`,
  `PaperLib.Optimization.consensusAdmmReducedMatrix_isSchurStable`,
  `PaperLib.Optimization.isUnit_one_sub_consensusAdmmReducedMatrix`,
  `PaperLib.Optimization.consensusAdmmReducedEq_fixed`,
  `PaperLib.Optimization.consensusAdmmReducedEq_step`,
  `PaperLib.Optimization.card_mul_consensusAdmmReducedProxy_eq_of_preconnected`,
  `PaperLib.Optimization.consensusAdmmReducedProxy_eq_avg_of_connected`,
  `PaperLib.Optimization.norm_toLp_two_consensusAdmmReducedEq_sub_le`,
  `PaperLib.Optimization.completeFinTwo_consensusAdmmReducedMatrix_isSchurStable`.

## References

* Mohamed Abdelmouamin Messilem, Guido Carnevale, Ruggero Carli, *Distributed Constraint-Coupled
  Optimization: Harnessing ADMM-consensus for robustness*, arXiv:2502.06763 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Fixed-point subspace and orthonormal basis decomposition -/

section FixedSubspaceAndBases

private noncomputable def submoduleBasisMatrix {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Matrix ι (Fin (Module.finrank ℝ K)) ℝ :=
  Matrix.of fun p j ↦ (stdOrthonormalBasis ℝ K j : EuclideanSpace ℝ ι) p

private lemma submoduleBasisMatrix_transpose_mul_self {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (submoduleBasisMatrix K)ᵀ * submoduleBasisMatrix K = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, submoduleBasisMatrix, Matrix.of_apply]
  have hinner :
      (∑ p : ι,
          (stdOrthonormalBasis ℝ K i : EuclideanSpace ℝ ι) p *
            (stdOrthonormalBasis ℝ K j : EuclideanSpace ℝ ι) p) =
        ⟪stdOrthonormalBasis ℝ K i, stdOrthonormalBasis ℝ K j⟫_ℝ := by
    rw [Submodule.coe_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, (stdOrthonormalBasis ℝ K).inner_eq_ite i j, Matrix.one_apply]

private lemma submoduleBasisMatrix_transpose_mul_orthogonal {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (submoduleBasisMatrix Kᗮ)ᵀ * submoduleBasisMatrix K = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.transpose_apply, submoduleBasisMatrix, Matrix.of_apply]
  have hmem := (K.mem_orthogonal _).1 (stdOrthonormalBasis ℝ Kᗮ i).property _
    (stdOrthonormalBasis ℝ K j).property
  rw [PiLp.inner_apply] at hmem
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) hmem
  rw [RCLike.inner_apply, conj_trivial]

private lemma submoduleBasisMatrix_mul_transpose_mulVec {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (w : ι → ℝ) :
    (submoduleBasisMatrix K * (submoduleBasisMatrix K)ᵀ) *ᵥ w =
      (K.starProjection (WithLp.toLp 2 w)).ofLp := by
  let b := stdOrthonormalBasis ℝ K
  have hproj : K.starProjection (WithLp.toLp 2 w) =
      ∑ j, ⟪(b j : EuclideanSpace ℝ ι), WithLp.toLp 2 w⟫_ℝ •
        (b j : EuclideanSpace ℝ ι) := by
    simpa [FunLike.coe_sum, sum_apply, InnerProductSpace.rankOne_apply] using
      DFunLike.congr_fun (b.starProjection_eq_sum_rankOne) (WithLp.toLp 2 w)
  ext p
  have hproj_p := congrArg (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p) hproj
  rw [map_sum] at hproj_p
  change ((submoduleBasisMatrix K * (submoduleBasisMatrix K)ᵀ) *ᵥ w) p =
    PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p (K.starProjection (WithLp.toLp 2 w))
  rw [hproj_p, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
  simp only [submoduleBasisMatrix, Matrix.of_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.transpose_apply, PiLp.projₗ_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_comm]

private lemma submoduleBasisMatrix_mul_transpose_add_orthogonal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    submoduleBasisMatrix K * (submoduleBasisMatrix K)ᵀ +
      submoduleBasisMatrix Kᗮ * (submoduleBasisMatrix Kᗮ)ᵀ = 1 := by
  ext p q
  let eq1 : ι → ℝ := Pi.single q 1
  have hproj_sum := congrArg (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p)
    (Submodule.starProjection_add_starProjection_orthogonal (K := K) (WithLp.toLp 2 eq1))
  rw [map_add] at hproj_sum
  have hmul1 := congr_fun (submoduleBasisMatrix_mul_transpose_mulVec K eq1) p
  have hmul2 := congr_fun (submoduleBasisMatrix_mul_transpose_mulVec Kᗮ eq1) p
  have hmul :
      ((submoduleBasisMatrix K * (submoduleBasisMatrix K)ᵀ +
          submoduleBasisMatrix Kᗮ * (submoduleBasisMatrix Kᗮ)ᵀ) *ᵥ eq1) p = eq1 p := by
    rw [Matrix.add_mulVec, Pi.add_apply]
    exact (congrArg₂ (· + ·) hmul1 hmul2).trans hproj_sum
  simpa [eq1, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hmul

private lemma toLp_submoduleBasisMatrix_mulVec_mem {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (x : Fin (Module.finrank ℝ K) → ℝ) :
    WithLp.toLp 2 (submoduleBasisMatrix K *ᵥ x) ∈ K := by
  have heq : WithLp.toLp 2 (submoduleBasisMatrix K *ᵥ x) =
      ∑ j, x j • (stdOrthonormalBasis ℝ K j : EuclideanSpace ℝ ι) := by
    ext p
    have hp := map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p)
      (fun j ↦ x j • (stdOrthonormalBasis ℝ K j : EuclideanSpace ℝ ι)) Finset.univ
    change (submoduleBasisMatrix K *ᵥ x) p =
      PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) p
        (∑ j, x j • (stdOrthonormalBasis ℝ K j : EuclideanSpace ℝ ι))
    rw [hp, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [submoduleBasisMatrix, mul_comm]
  rw [heq]
  exact K.sum_mem fun j _ ↦ K.smul_mem (x j) (stdOrthonormalBasis ℝ K j).property

/-- The fixed-point submodule `LinearMap.ker (1 - T.toEuclideanLin)` of the relaxed consensus ADMM
transition operator `T = consensusAdmmMatrix G F ρ β` in `EuclideanSpace ℝ (G.Dart × F)`. -/
@[expose] noncomputable def consensusAdmmFixedSubmodule {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) : Submodule ℝ (EuclideanSpace ℝ (G.Dart × F)) :=
  LinearMap.ker (1 - (consensusAdmmMatrix G F ρ β).toEuclideanLin)

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmFixedSubmodule`. -/
theorem consensusAdmmFixedSubmodule_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmFixedSubmodule G F ρ β =
      LinearMap.ker (1 - (consensusAdmmMatrix G F ρ β).toEuclideanLin) :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.consensusAdmmFixedSubmodule`:
a vector lies in `consensusAdmmFixedSubmodule G F ρ β` iff it is fixed by
`consensusAdmmMatrix G F ρ β`. -/
@[simp, grind =]
theorem mem_consensusAdmmFixedSubmodule_iff {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (w : EuclideanSpace ℝ (G.Dart × F)) :
    w ∈ consensusAdmmFixedSubmodule G F ρ β ↔
      consensusAdmmMatrix G F ρ β *ᵥ w.ofLp = w.ofLp := by
  rw [consensusAdmmFixedSubmodule_def, LinearMap.mem_ker, LinearMap.sub_apply]
  change w - (consensusAdmmMatrix G F ρ β).toEuclideanLin w = 0 ↔ _
  rw [sub_eq_zero, eq_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  constructor
  · intro h
    exact congrArg WithLp.ofLp h
  · intro h
    ext p
    exact congr_fun h p

/-- Dimension `Module.finrank ℝ (consensusAdmmFixedSubmodule G F ρ β)` of the fixed-point
subspace of `PaperLib.Optimization.consensusAdmmMatrix`. -/
@[expose] noncomputable def consensusAdmmKernelRank {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) : ℕ :=
  Module.finrank ℝ (consensusAdmmFixedSubmodule G F ρ β)

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmKernelRank`. -/
theorem consensusAdmmKernelRank_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmKernelRank G F ρ β =
      Module.finrank ℝ (consensusAdmmFixedSubmodule G F ρ β) :=
  rfl

/-- Dimension `Module.finrank ℝ (consensusAdmmFixedSubmodule G F ρ β)ᗮ` of the orthogonal
complement of the fixed-point subspace of `PaperLib.Optimization.consensusAdmmMatrix`. -/
@[expose] noncomputable def consensusAdmmPerpRank {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) : ℕ :=
  Module.finrank ℝ (consensusAdmmFixedSubmodule G F ρ β)ᗮ

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmPerpRank`. -/
theorem consensusAdmmPerpRank_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmPerpRank G F ρ β =
      Module.finrank ℝ (consensusAdmmFixedSubmodule G F ρ β)ᗮ :=
  rfl

/-- Orthonormal column basis matrix `B` for
`PaperLib.Optimization.consensusAdmmFixedSubmodule G F ρ β`,
constructed from `stdOrthonormalBasis`. -/
@[expose] noncomputable def consensusAdmmBasisB {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    Matrix (G.Dart × F) (Fin (consensusAdmmKernelRank G F ρ β)) ℝ :=
  Matrix.of fun p j ↦
    (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β) j :
      EuclideanSpace ℝ (G.Dart × F)) p

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmBasisB`. -/
theorem consensusAdmmBasisB_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmBasisB G F ρ β =
      Matrix.of fun p j ↦
        (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β) j :
          EuclideanSpace ℝ (G.Dart × F)) p :=
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.consensusAdmmBasisB`. -/
@[simp, grind =]
theorem consensusAdmmBasisB_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (p : G.Dart × F) (j : Fin (consensusAdmmKernelRank G F ρ β)) :
    consensusAdmmBasisB G F ρ β p j =
      (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β) j :
        EuclideanSpace ℝ (G.Dart × F)) p :=
  rfl

/-- Orthonormal column basis matrix `M` for `(consensusAdmmFixedSubmodule G F ρ β)ᗮ`,
constructed from `stdOrthonormalBasis`. -/
@[expose] noncomputable def consensusAdmmBasisM {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    Matrix (G.Dart × F) (Fin (consensusAdmmPerpRank G F ρ β)) ℝ :=
  Matrix.of fun p j ↦
    (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β)ᗮ j :
      EuclideanSpace ℝ (G.Dart × F)) p

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmBasisM`. -/
theorem consensusAdmmBasisM_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmBasisM G F ρ β =
      Matrix.of fun p j ↦
        (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β)ᗮ j :
          EuclideanSpace ℝ (G.Dart × F)) p :=
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.consensusAdmmBasisM`. -/
@[simp, grind =]
theorem consensusAdmmBasisM_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (p : G.Dart × F) (j : Fin (consensusAdmmPerpRank G F ρ β)) :
    consensusAdmmBasisM G F ρ β p j =
      (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β)ᗮ j :
        EuclideanSpace ℝ (G.Dart × F)) p :=
  rfl

/-- Orthonormality of the columns of `PaperLib.Optimization.consensusAdmmBasisB`: `Bᵀ * B = 1`. -/
@[simp]
theorem consensusAdmmBasisB_transpose_mul_self {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    (consensusAdmmBasisB G F ρ β)ᵀ * consensusAdmmBasisB G F ρ β = 1 :=
  submoduleBasisMatrix_transpose_mul_self (consensusAdmmFixedSubmodule G F ρ β)

/-- Orthonormality of the columns of `PaperLib.Optimization.consensusAdmmBasisM`: `Mᵀ * M = 1`. -/
@[simp]
theorem consensusAdmmBasisM_transpose_mul_self {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    (consensusAdmmBasisM G F ρ β)ᵀ * consensusAdmmBasisM G F ρ β = 1 :=
  submoduleBasisMatrix_transpose_mul_self (consensusAdmmFixedSubmodule G F ρ β)ᗮ

/-- Mutual orthogonality of `PaperLib.Optimization.consensusAdmmBasisM` and
`PaperLib.Optimization.consensusAdmmBasisB`: `Mᵀ * B = 0`. -/
@[simp]
theorem consensusAdmmBasisM_transpose_mul_basisB {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    (consensusAdmmBasisM G F ρ β)ᵀ * consensusAdmmBasisB G F ρ β = 0 :=
  submoduleBasisMatrix_transpose_mul_orthogonal (consensusAdmmFixedSubmodule G F ρ β)

/-- Mutual orthogonality of `PaperLib.Optimization.consensusAdmmBasisB` and
`PaperLib.Optimization.consensusAdmmBasisM`: `Bᵀ * M = 0`. -/
@[simp]
theorem consensusAdmmBasisB_transpose_mul_basisM {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    (consensusAdmmBasisB G F ρ β)ᵀ * consensusAdmmBasisM G F ρ β = 0 := by
  have h := congrArg Matrix.transpose (consensusAdmmBasisM_transpose_mul_basisB G F ρ β)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h

/-- Orthogonal projector completeness: `B * Bᵀ + M * Mᵀ = 1`. -/
theorem consensusAdmmBasisB_mul_transpose_add_basisM {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmBasisB G F ρ β * (consensusAdmmBasisB G F ρ β)ᵀ +
        consensusAdmmBasisM G F ρ β * (consensusAdmmBasisM G F ρ β)ᵀ =
      1 :=
  submoduleBasisMatrix_mul_transpose_add_orthogonal (consensusAdmmFixedSubmodule G F ρ β)

end FixedSubspaceAndBases

/-! ### Exact norm-dissipation identity and kernel characterization -/

section NormDissipationAndKernel

/-- The complex Peaceman–Rachford reflection matrix
`-S_ℂ * (1 - (2 * ρ) • (D_ℂ * H_ℂ * D_ℂᵀ))` on `G.Dart × F`. -/
@[expose]
noncomputable def consensusAdmmReflectionComplex {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ : ℝ) : Matrix (G.Dart × F) (G.Dart × F) ℂ :=
  -((dartSwapMatrix G F).map Complex.ofRealHom) *
    (1 - (2 * (ρ : ℂ)) •
      ((dartIncidenceMatrix G F).map Complex.ofRealHom *
        (admmResolventMatrix G F ρ).map Complex.ofRealHom *
        ((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ))

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmReflectionComplex`. -/
theorem consensusAdmmReflectionComplex_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ : ℝ) :
    consensusAdmmReflectionComplex G F ρ =
      -((dartSwapMatrix G F).map Complex.ofRealHom) *
        (1 - (2 * (ρ : ℂ)) •
          ((dartIncidenceMatrix G F).map Complex.ofRealHom *
            (admmResolventMatrix G F ρ).map Complex.ofRealHom *
            ((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ)) :=
  rfl

/-- Complexification `(consensusAdmmMatrix G F ρ β).map Complex.ofRealHom` of the consensus ADMM
transition operator. -/
@[expose] noncomputable def consensusAdmmMatrixComplex {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) : Matrix (G.Dart × F) (G.Dart × F) ℂ :=
  (consensusAdmmMatrix G F ρ β).map Complex.ofRealHom

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmMatrixComplex`. -/
theorem consensusAdmmMatrixComplex_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmMatrixComplex G F ρ β =
      (consensusAdmmMatrix G F ρ β).map Complex.ofRealHom :=
  rfl

/-- Averaged-operator representation of `PaperLib.Optimization.consensusAdmmMatrixComplex`:
`T_ℂ = (1 - β) • 1 + β • R_ℂ`. -/
theorem consensusAdmmMatrixComplex_eq_convex_comb {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmMatrixComplex G F ρ β =
      (1 - (β : ℂ)) • 1 + (β : ℂ) • consensusAdmmReflectionComplex G F ρ := by
  rw [consensusAdmmMatrixComplex_def, consensusAdmmMatrix_def,
    consensusAdmmReflectionComplex_def]
  let f := Complex.ofRealHom
  let Sℂ := (dartSwapMatrix G F).map f
  let Dℂ := (dartIncidenceMatrix G F).map f
  let Hℂ := (admmResolventMatrix G F ρ).map f
  have hmap :
      (1 - β • (1 + dartSwapMatrix G F -
        (2 * ρ) • (dartSwapMatrix G F * dartIncidenceMatrix G F *
          admmResolventMatrix G F ρ * (dartIncidenceMatrix G F)ᵀ))).map f =
        1 - (β : ℂ) • (1 + Sℂ - (2 * (ρ : ℂ)) • (Sℂ * Dℂ * Hℂ * Dℂᵀ)) := by
    ext p q
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      map_sub, map_add, map_mul, map_sum, Complex.ofRealHom_eq_coe, f, Sℂ, Dℂ, Hℂ]
    split_ifs <;> simp
  rw [hmap]
  have hR : -Sℂ * (1 - (2 * (ρ : ℂ)) • (Dℂ * Hℂ * Dℂᵀ)) =
      -Sℂ + (2 * (ρ : ℂ)) • (Sℂ * Dℂ * Hℂ * Dℂᵀ) := by
    rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, neg_sub, sub_eq_add_neg,
      add_comm]
    simp only [Matrix.mul_assoc]
  rw [hR]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

private lemma dartSwapMatrix_map_mulVec_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype (G.Dart × F)] [DecidableEq (G.Dart × F)]
    (w : G.Dart × F → ℂ) (d : G.Dart) (r : F) :
    ((dartSwapMatrix G F).map Complex.ofRealHom *ᵥ w) (d, r) = w (d.symm, r) := by
  rw [Matrix.mulVec_apply_eq_sum,
    Finset.sum_eq_single_of_mem (d.symm, r) (Finset.mem_univ _)]
  · simp [dartSwapMatrix_def]
  · intro q _ hq
    simp [dartSwapMatrix_def, Ne.symm hq]

private lemma dartIncidenceMatrix_map_mulVec_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype (V × F)] [DecidableEq (V × F)]
    (x : V × F → ℂ) (d : G.Dart) (r : F) :
    ((dartIncidenceMatrix G F).map Complex.ofRealHom *ᵥ x) (d, r) = x (d.fst, r) := by
  rw [Matrix.mulVec_apply_eq_sum,
    Finset.sum_eq_single_of_mem (d.fst, r) (Finset.mem_univ _)]
  · simp [dartIncidenceMatrix_def]
  · intro q _ hq
    simp [dartIncidenceMatrix_def, Ne.symm hq]

private lemma dartIncidenceMatrix_map_transpose_mulVec_apply
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (w : G.Dart × F → ℂ) (i : V) (r : F) :
    (((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ w) (i, r) =
      ∑ d : G.Dart with d.fst = i, w (d, r) := by
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type]
  simp_rw [Matrix.transpose_apply, Matrix.map_apply, dartIncidenceMatrix_apply]
  have hinner : ∀ d : G.Dart,
      (∑ s : F,
          Complex.ofRealHom (if d.fst = i ∧ s = r then (1 : ℝ) else 0) * w (d, s)) =
        if d.fst = i then w (d, r) else 0 := by
    intro d
    by_cases hd : d.fst = i
    · simp only [hd, true_and]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
      · simp
      · intro s _ hs
        simp [hs]
    · simp [hd]
  simp_rw [hinner]
  rw [← Finset.sum_filter]

private lemma admmResolventMatrix_map_mulVec_apply
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (F : Type*)
    [Fintype (V × F)] [DecidableEq (V × F)]
    (ρ : ℝ) (x : V × F → ℂ) (i : V) (r : F) :
    ((admmResolventMatrix G F ρ).map Complex.ofRealHom *ᵥ x) (i, r) =
      (((1 + ρ * (G.degree i : ℝ))⁻¹ : ℝ) : ℂ) * x (i, r) := by
  rw [admmResolventMatrix_def, Matrix.diagonal_map (h := map_zero _), Matrix.mulVec_diagonal]
  rfl

private lemma consensusAdmmReflectionComplex_mulVec_apply
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ : ℝ) (w : G.Dart × F → ℂ) (d : G.Dart) (r : F) :
    (consensusAdmmReflectionComplex G F ρ *ᵥ w) (d, r) =
      2 * (ρ : ℂ) *
          ((admmResolventMatrix G F ρ).map Complex.ofRealHom *ᵥ
            (((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ w)) (d.snd, r) -
        w (d.symm, r) := by
  rw [consensusAdmmReflectionComplex_def, Matrix.neg_mul, Matrix.neg_mulVec, Pi.neg_apply,
    ← Matrix.mulVec_mulVec, dartSwapMatrix_map_mulVec_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dartIncidenceMatrix_map_mulVec_apply,
    Dart.fst_symm]
  ring

private lemma complex_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [sq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  ring

private lemma fiber_norm_sq_identity {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : G.Dart × F → ℂ) (i : V) (r : F) :
    (∑ d : G.Dart with d.fst = i,
        ‖2 * (ρ : ℂ) *
            ((((1 + ρ * (G.degree i : ℝ))⁻¹ : ℝ) : ℂ) *
              (∑ d' : G.Dart with d'.fst = i, w (d', r))) - w (d, r)‖ ^ 2) =
      (∑ d : G.Dart with d.fst = i, ‖w (d, r)‖ ^ 2) -
        4 * ρ * (‖∑ d' : G.Dart with d'.fst = i, w (d', r)‖ ^ 2 /
          (1 + ρ * (G.degree i : ℝ)) ^ 2) := by
  set a : ℝ := 1 + ρ * (G.degree i : ℝ)
  have ha_pos : 0 < a := by
    have hdeg : (0 : ℝ) ≤ (G.degree i : ℝ) := Nat.cast_nonneg _
    linarith [mul_nonneg hρ hdeg]
  have ha_ne : a ≠ 0 := ha_pos.ne'
  set s : ℂ := ∑ d' : G.Dart with d'.fst = i, w (d', r)
  set y : ℂ := ((a⁻¹ : ℝ) : ℂ) * s
  have hy_re : y.re = a⁻¹ * s.re := by simp [y]
  have hy_im : y.im = a⁻¹ * s.im := by simp [y]
  have hs_re : (∑ d : G.Dart with d.fst = i, (w (d, r)).re) = a * y.re := by
    have h1 : (∑ d : G.Dart with d.fst = i, (w (d, r)).re) = s.re := by
      rw [← Complex.re_sum]
    rw [h1, hy_re, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
  have hs_im : (∑ d : G.Dart with d.fst = i, (w (d, r)).im) = a * y.im := by
    have h1 : (∑ d : G.Dart with d.fst = i, (w (d, r)).im) = s.im := by
      rw [← Complex.im_sum]
    rw [h1, hy_im, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
  have hterm : ∀ d : G.Dart,
      ‖2 * (ρ : ℂ) * y - w (d, r)‖ ^ 2 =
        4 * ρ ^ 2 * (y.re ^ 2 + y.im ^ 2) -
          4 * ρ * y.re * (w (d, r)).re - 4 * ρ * y.im * (w (d, r)).im +
          ‖w (d, r)‖ ^ 2 := by
    intro d
    rw [complex_norm_sq, complex_norm_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hsum_expand :
      (∑ d : G.Dart with d.fst = i, ‖2 * (ρ : ℂ) * y - w (d, r)‖ ^ 2) =
        (G.degree i : ℝ) * (4 * ρ ^ 2 * (y.re ^ 2 + y.im ^ 2)) -
          4 * ρ * y.re * (a * y.re) - 4 * ρ * y.im * (a * y.im) +
          ∑ d : G.Dart with d.fst = i, ‖w (d, r)‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree i,
      ← Finset.mul_sum, ← Finset.mul_sum, hs_re, hs_im]
  have hy_norm : y.re ^ 2 + y.im ^ 2 = ‖s‖ ^ 2 / a ^ 2 := by
    rw [complex_norm_sq s, hy_re, hy_im]
    field_simp [ha_ne]
  have hpoly :
      (G.degree i : ℝ) * (4 * ρ ^ 2 * (y.re ^ 2 + y.im ^ 2)) -
          4 * ρ * y.re * (a * y.re) - 4 * ρ * y.im * (a * y.im) =
        -4 * ρ * (y.re ^ 2 + y.im ^ 2) := by
    dsimp only [a]
    ring
  change (∑ d : G.Dart with d.fst = i, ‖2 * (ρ : ℂ) * y - w (d, r)‖ ^ 2) = _
  rw [hsum_expand, hpoly, hy_norm]
  ring

/-- Exact complex degree-fiber norm-dissipation identity for the Peaceman–Rachford reflection
matrix `R_ℂ = PaperLib.Optimization.consensusAdmmReflectionComplex G F ρ`:
`∑ p, ‖(R_ℂ *ᵥ w) p‖^2 + 4 * ρ * ∑ q, ‖(D_ℂᵀ *ᵥ w) q‖^2 / (1 + ρ * d_{q.1})^2 = ∑ p, ‖w p‖^2`. -/
theorem sum_norm_sq_consensusAdmmReflectionComplex_mulVec
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : G.Dart × F → ℂ) :
    (∑ p : G.Dart × F, ‖(consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2) +
        4 * ρ *
          (∑ q : V × F,
            ‖(((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ w) q‖ ^ 2 /
              (1 + ρ * (G.degree q.1 : ℝ)) ^ 2) =
      ∑ p : G.Dart × F, ‖w p‖ ^ 2 := by
  let Dℂ := (dartIncidenceMatrix G F).map Complex.ofRealHom
  let Hℂ := (admmResolventMatrix G F ρ).map Complex.ofRealHom
  let y : V × F → ℂ := Hℂ *ᵥ (Dℂᵀ *ᵥ w)
  have hy_eq : ∀ (i : V) (r : F),
      y (i, r) = (((1 + ρ * (G.degree i : ℝ))⁻¹ : ℝ) : ℂ) *
        (∑ d' : G.Dart with d'.fst = i, w (d', r)) := fun i r ↦ by
    dsimp only [y, Hℂ, Dℂ]
    rw [admmResolventMatrix_map_mulVec_apply, dartIncidenceMatrix_map_transpose_mulVec_apply]
  have hsymm :
      (∑ p : G.Dart × F, ‖(consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2) =
        ∑ r : F, ∑ d : G.Dart, ‖2 * (ρ : ℂ) * y (d.fst, r) - w (d, r)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hbij :
        (∑ d : G.Dart, ∑ r : F, ‖(consensusAdmmReflectionComplex G F ρ *ᵥ w) (d, r)‖ ^ 2) =
          ∑ d : G.Dart, ∑ r : F, ‖(consensusAdmmReflectionComplex G F ρ *ᵥ w) (d.symm, r)‖ ^ 2 :=
      (Fintype.sum_bijective Dart.symm Dart.symm_involutive.bijective _ _ fun _ ↦ rfl).symm
    rw [hbij, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [consensusAdmmReflectionComplex_mulVec_apply, Dart.symm_symm]
    rfl
  have hfib_lhs :
      (∑ r : F, ∑ d : G.Dart, ‖2 * (ρ : ℂ) * y (d.fst, r) - w (d, r)‖ ^ 2) =
        ∑ r : F, ∑ i : V, ∑ d : G.Dart with d.fst = i,
          ‖2 * (ρ : ℂ) *
              ((((1 + ρ * (G.degree i : ℝ))⁻¹ : ℝ) : ℂ) *
                (∑ d' : G.Dart with d'.fst = i, w (d', r))) - w (d, r)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
      (t := (Finset.univ : Finset V)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    have hfst : d.fst = i := (Finset.mem_filter.mp hd).2
    rw [hfst, hy_eq i r]
  have hfib_rhs :
      (∑ p : G.Dart × F, ‖w p‖ ^ 2) =
        ∑ r : F, ∑ i : V, ∑ d : G.Dart with d.fst = i, ‖w (d, r)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
      (t := (Finset.univ : Finset V)) (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hfib_adj :
      (∑ q : V × F,
          ‖(Dℂᵀ *ᵥ w) q‖ ^ 2 / (1 + ρ * (G.degree q.1 : ℝ)) ^ 2) =
        ∑ r : F, ∑ i : V,
          ‖∑ d' : G.Dart with d'.fst = i, w (d', r)‖ ^ 2 /
            (1 + ρ * (G.degree i : ℝ)) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dartIncidenceMatrix_map_transpose_mulVec_apply]
  rw [hsymm, hfib_lhs, hfib_rhs]
  change (∑ r : F, ∑ i : V, _) + 4 * ρ * (∑ q : V × F, ‖(Dℂᵀ *ᵥ w) q‖ ^ 2 / _) = _
  rw [hfib_adj]
  simp_rw [fiber_norm_sq_identity G F hρ w, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

private lemma complex_convex_norm_sq (β : ℝ) (a b : ℂ) :
    ‖(1 - (β : ℂ)) * a + (β : ℂ) * b‖ ^ 2 + β * (1 - β) * ‖a - b‖ ^ 2 =
      (1 - β) * ‖a‖ ^ 2 + β * ‖b‖ ^ 2 := by
  rw [complex_norm_sq, complex_norm_sq, complex_norm_sq a, complex_norm_sq b]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

/-- Exact complex norm-dissipation identity for the relaxed consensus ADMM transition matrix
`T_ℂ = PaperLib.Optimization.consensusAdmmMatrixComplex G F ρ β`. -/
theorem sum_norm_sq_consensusAdmmMatrixComplex_mulVec
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (β : ℝ) (w : G.Dart × F → ℂ) :
    (∑ p : G.Dart × F, ‖(consensusAdmmMatrixComplex G F ρ β *ᵥ w) p‖ ^ 2) +
        β * (1 - β) *
          (∑ p : G.Dart × F, ‖w p - (consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2) +
        4 * β * ρ *
          (∑ q : V × F,
            ‖(((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ w) q‖ ^ 2 /
              (1 + ρ * (G.degree q.1 : ℝ)) ^ 2) =
      ∑ p : G.Dart × F, ‖w p‖ ^ 2 := by
  have hT : ∀ p : G.Dart × F,
      (consensusAdmmMatrixComplex G F ρ β *ᵥ w) p =
        (1 - (β : ℂ)) * w p + (β : ℂ) * (consensusAdmmReflectionComplex G F ρ *ᵥ w) p := by
    intro p
    rw [consensusAdmmMatrixComplex_eq_convex_comb, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hconv :
      (∑ p : G.Dart × F, ‖(consensusAdmmMatrixComplex G F ρ β *ᵥ w) p‖ ^ 2) +
          β * (1 - β) *
            (∑ p : G.Dart × F, ‖w p - (consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2) =
        (1 - β) * (∑ p : G.Dart × F, ‖w p‖ ^ 2) +
          β * (∑ p : G.Dart × F, ‖(consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hT p]
    exact complex_convex_norm_sq β (w p) ((consensusAdmmReflectionComplex G F ρ *ᵥ w) p)
  have hR := sum_norm_sq_consensusAdmmReflectionComplex_mulVec G F hρ w
  have hR' :
      (∑ p : G.Dart × F, ‖(consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2) =
        (∑ p : G.Dart × F, ‖w p‖ ^ 2) -
          4 * ρ *
            (∑ q : V × F,
              ‖(((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ w) q‖ ^ 2 /
                (1 + ρ * (G.degree q.1 : ℝ)) ^ 2) := by
    linarith
  rw [hconv, hR']
  ring

private lemma complex_fixedPt_iff {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (w : G.Dart × F → ℂ) :
    consensusAdmmMatrixComplex G F ρ β *ᵥ w = w ↔
      (((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ w = 0 ∧
        (1 + (dartSwapMatrix G F).map Complex.ofRealHom) *ᵥ w = 0) := by
  rcases hβ with ⟨hβ0, hβ1_lt⟩
  let Dℂ := (dartIncidenceMatrix G F).map Complex.ofRealHom
  let Sℂ := (dartSwapMatrix G F).map Complex.ofRealHom
  let Rℂ := consensusAdmmReflectionComplex G F ρ
  have hR_of_D : Dℂᵀ *ᵥ w = 0 → Rℂ *ᵥ w = -Sℂ *ᵥ w := by
    intro hD0
    ext ⟨d, r⟩
    change (consensusAdmmReflectionComplex G F ρ *ᵥ w) (d, r) = _
    rw [consensusAdmmReflectionComplex_mulVec_apply]
    have hD_dr : (Dℂᵀ *ᵥ w) (d.snd, r) = 0 := congr_fun hD0 (d.snd, r)
    change 2 * (ρ : ℂ) *
        ((admmResolventMatrix G F ρ).map Complex.ofRealHom *ᵥ (Dℂᵀ *ᵥ w)) (d.snd, r) -
      w (d.symm, r) = _
    rw [admmResolventMatrix_map_mulVec_apply, hD_dr, mul_zero, mul_zero, zero_sub,
      Matrix.neg_mulVec, Pi.neg_apply, dartSwapMatrix_map_mulVec_apply]
  constructor
  · intro hfix
    have hdiss := sum_norm_sq_consensusAdmmMatrixComplex_mulVec G F hρ.le β w
    rw [hfix] at hdiss
    have hβ1 : 0 < β * (1 - β) := mul_pos hβ0 (sub_pos.mpr hβ1_lt)
    have hβρ : 0 < 4 * β * ρ := by positivity
    have hterm1_nonneg : 0 ≤ β * (1 - β) * ∑ p : G.Dart × F, ‖w p - (Rℂ *ᵥ w) p‖ ^ 2 :=
      mul_nonneg hβ1.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm2_nonneg :
        0 ≤ 4 * β * ρ * ∑ q : V × F, ‖(Dℂᵀ *ᵥ w) q‖ ^ 2 / (1 + ρ * (G.degree q.1 : ℝ)) ^ 2 :=
      mul_nonneg hβρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hterm1_zero : β * (1 - β) * ∑ p : G.Dart × F, ‖w p - (Rℂ *ᵥ w) p‖ ^ 2 = 0 := by
      linarith
    have hterm2_zero :
        4 * β * ρ * ∑ q : V × F, ‖(Dℂᵀ *ᵥ w) q‖ ^ 2 / (1 + ρ * (G.degree q.1 : ℝ)) ^ 2 = 0 := by
      linarith
    have hsum1_zero : (∑ p : G.Dart × F, ‖w p - (Rℂ *ᵥ w) p‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hterm1_zero).resolve_left hβ1.ne'
    have hsum2_zero :
        (∑ q : V × F, ‖(Dℂᵀ *ᵥ w) q‖ ^ 2 / (1 + ρ * (G.degree q.1 : ℝ)) ^ 2) = 0 :=
      (mul_eq_zero.mp hterm2_zero).resolve_left hβρ.ne'
    have hD_zero : Dℂᵀ *ᵥ w = 0 := by
      ext q
      have hq_zero : ‖(Dℂᵀ *ᵥ w) q‖ ^ 2 / (1 + ρ * (G.degree q.1 : ℝ)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum2_zero q
          (Finset.mem_univ q)
      have hden_pos : 0 < (1 + ρ * (G.degree q.1 : ℝ)) ^ 2 := by positivity
      have hnorm_sq : ‖(Dℂᵀ *ᵥ w) q‖ ^ 2 = 0 :=
        (div_eq_zero_iff.mp hq_zero).resolve_right hden_pos.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    have hR_fix : Rℂ *ᵥ w = w := by
      ext p
      have hp_zero : ‖w p - (Rℂ *ᵥ w) p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum1_zero p
          (Finset.mem_univ p)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp_zero))).symm
    have hS_neg : Sℂ *ᵥ w = -w := by
      have h1 : -Sℂ *ᵥ w = w := (hR_of_D hD_zero).symm.trans hR_fix
      rw [Matrix.neg_mulVec, neg_eq_iff_eq_neg] at h1
      exact h1
    refine ⟨hD_zero, ?_⟩
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hS_neg, add_neg_cancel]
  · rintro ⟨hD_zero, hS_zero⟩
    have hS_neg : Sℂ *ᵥ w = -w := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_comm, add_eq_zero_iff_eq_neg] at hS_zero
      exact hS_zero
    have hR_fix : consensusAdmmReflectionComplex G F ρ *ᵥ w = w := by
      change Rℂ *ᵥ w = w
      rw [hR_of_D hD_zero, Matrix.neg_mulVec, hS_neg, neg_neg]
    rw [consensusAdmmMatrixComplex_eq_convex_comb, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hR_fix, ← add_smul, sub_add_cancel, one_smul]

private lemma real_mulVec_eq_iff_complex {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    A *ᵥ x = y ↔ A.map Complex.ofRealHom *ᵥ (fun j ↦ (x j : ℂ)) = fun i ↦ (y i : ℂ) := by
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    rw [Matrix.mulVec_apply_eq_sum] at hi ⊢
    simp only [Matrix.map_apply]
    simpa [← Complex.ofReal_mul, ← Complex.ofReal_sum] using congrArg Complex.ofReal hi
  · intro h
    ext i
    have hi := congrArg Complex.re (congr_fun h i)
    simpa [Matrix.mulVec_apply_eq_sum, Matrix.map_apply] using hi

/-- Characterization of fixed points of `PaperLib.Optimization.consensusAdmmMatrix` over `ℝ`
for `0 < ρ` and `β ∈ Set.Ioo 0 1`: `T *ᵥ w = w ↔ Dᵀ *ᵥ w = 0 ∧ (1 + S) *ᵥ w = 0`. -/
theorem consensusAdmm_fixedPt_iff {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (w : G.Dart × F → ℝ) :
    consensusAdmmMatrix G F ρ β *ᵥ w = w ↔
      ((dartIncidenceMatrix G F)ᵀ *ᵥ w = 0 ∧ (1 + dartSwapMatrix G F) *ᵥ w = 0) := by
  let wℂ : G.Dart × F → ℂ := fun p ↦ (w p : ℂ)
  have h1 : consensusAdmmMatrix G F ρ β *ᵥ w = w ↔
      consensusAdmmMatrixComplex G F ρ β *ᵥ wℂ = wℂ := by
    rw [consensusAdmmMatrixComplex_def]
    exact real_mulVec_eq_iff_complex (consensusAdmmMatrix G F ρ β) w w
  have h2 : (dartIncidenceMatrix G F)ᵀ *ᵥ w = 0 ↔
      ((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ wℂ = 0 := by
    rw [← Matrix.transpose_map]
    exact real_mulVec_eq_iff_complex (dartIncidenceMatrix G F)ᵀ w 0
  have h3 : (1 + dartSwapMatrix G F) *ᵥ w = 0 ↔
      (1 + (dartSwapMatrix G F).map Complex.ofRealHom) *ᵥ wℂ = 0 := by
    have hmap1 : (1 + dartSwapMatrix G F).map Complex.ofRealHom =
        1 + (dartSwapMatrix G F).map Complex.ofRealHom := by
      ext p q
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, map_add,
        Complex.ofRealHom_eq_coe]
      split_ifs <;> simp
    rw [← hmap1]
    exact real_mulVec_eq_iff_complex (1 + dartSwapMatrix G F) w 0
  rw [h1, h2, h3]
  exact complex_fixedPt_iff G F hρ hβ wℂ

private lemma consensusAdmmMatrix_transpose_eq_conj {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    (consensusAdmmMatrix G F ρ β)ᵀ =
      dartSwapMatrix G F * consensusAdmmMatrix G F ρ β * dartSwapMatrix G F := by
  let S := dartSwapMatrix G F
  let D := dartIncidenceMatrix G F
  let H := admmResolventMatrix G F ρ
  have hT : (consensusAdmmMatrix G F ρ β)ᵀ =
      1 - β • (1 + S - (2 * ρ) • (D * H * Dᵀ * S)) := by
    rw [consensusAdmmMatrix_def]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, dartSwapMatrix_transpose,
      admmResolventMatrix_transpose, Matrix.transpose_transpose, Matrix.mul_assoc, S, D, H]
  have hconj : S * consensusAdmmMatrix G F ρ β * S =
      1 - β • (1 + S - (2 * ρ) • (D * H * Dᵀ * S)) := by
    rw [consensusAdmmMatrix_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_assoc, dartSwapMatrix_mul_self, S, D, H]
  exact hT.trans hconj.symm

/-- Characterization of adjoint fixed points of `PaperLib.Optimization.consensusAdmmMatrix`
over `ℝ` for `0 < ρ` and `β ∈ Set.Ioo 0 1`:
`Tᵀ *ᵥ w = w ↔ Dᵀ *ᵥ w = 0 ∧ (1 + S) *ᵥ w = 0`. -/
theorem consensusAdmm_transpose_fixedPt_iff {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (w : G.Dart × F → ℝ) :
    (consensusAdmmMatrix G F ρ β)ᵀ *ᵥ w = w ↔
      ((dartIncidenceMatrix G F)ᵀ *ᵥ w = 0 ∧ (1 + dartSwapMatrix G F) *ᵥ w = 0) := by
  let S := dartSwapMatrix G F
  let T := consensusAdmmMatrix G F ρ β
  have hconj : Tᵀ *ᵥ w = w ↔ T *ᵥ (S *ᵥ w) = S *ᵥ w := by
    have hSTS : (S * T * S) *ᵥ w = S *ᵥ (T *ᵥ (S *ᵥ w)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [consensusAdmmMatrix_transpose_eq_conj, hSTS]
    constructor
    · intro h
      have hS := congrArg (fun v ↦ S *ᵥ v) h
      rwa [Matrix.mulVec_mulVec, dartSwapMatrix_mul_self, Matrix.one_mulVec] at hS
    · intro h
      rw [h, Matrix.mulVec_mulVec, dartSwapMatrix_mul_self, Matrix.one_mulVec]
  rw [hconj, consensusAdmm_fixedPt_iff G F hρ hβ (S *ᵥ w)]
  have hS_cond : (1 + S) *ᵥ (S *ᵥ w) = (1 + S) *ᵥ w := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, dartSwapMatrix_mul_self,
      Matrix.one_mulVec, add_comm, Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hS_cond]
  constructor
  · rintro ⟨hD, hS⟩
    have hSw : S *ᵥ w = -w := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_comm, add_eq_zero_iff_eq_neg] at hS
      exact hS
    rw [hSw, Matrix.mulVec_neg, neg_eq_zero] at hD
    exact ⟨hD, hS⟩
  · rintro ⟨hD, hS⟩
    have hSw : S *ᵥ w = -w := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_comm, add_eq_zero_iff_eq_neg] at hS
      exact hS
    refine ⟨?_, hS⟩
    rw [hSw, Matrix.mulVec_neg, neg_eq_zero]
    exact hD

/-- Fixed-point equivalence between `Tᵀ` and `T`: `Tᵀ *ᵥ w = w ↔ T *ᵥ w = w`. -/
theorem consensusAdmm_transpose_mulVec_eq_self_iff {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (w : G.Dart × F → ℝ) :
    (consensusAdmmMatrix G F ρ β)ᵀ *ᵥ w = w ↔ consensusAdmmMatrix G F ρ β *ᵥ w = w :=
  (consensusAdmm_transpose_fixedPt_iff G F hρ hβ w).trans
    (consensusAdmm_fixedPt_iff G F hρ hβ w).symm

private lemma consensusAdmmMatrix_mulVec_basisB_col {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (j : Fin (consensusAdmmKernelRank G F ρ β)) :
    consensusAdmmMatrix G F ρ β *ᵥ (fun p ↦ consensusAdmmBasisB G F ρ β p j) =
      fun p ↦ consensusAdmmBasisB G F ρ β p j := by
  have hmem : (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β) j :
      EuclideanSpace ℝ (G.Dart × F)) ∈ consensusAdmmFixedSubmodule G F ρ β :=
    (stdOrthonormalBasis ℝ (consensusAdmmFixedSubmodule G F ρ β) j).property
  rw [mem_consensusAdmmFixedSubmodule_iff] at hmem
  exact hmem

/-- Tail-incidence annihilation on the fixed-point basis `B`: `Dᵀ * B = 0`. -/
theorem dartIncidenceMatrix_transpose_mul_basisB {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (dartIncidenceMatrix G F)ᵀ * consensusAdmmBasisB G F ρ β = 0 := by
  ext q j
  have hcol := (consensusAdmm_fixedPt_iff G F hρ hβ
    (fun p ↦ consensusAdmmBasisB G F ρ β p j)).mp
    (consensusAdmmMatrix_mulVec_basisB_col G F ρ β j)
  exact congr_fun hcol.1 q

/-- Dart-swap anti-symmetry on the fixed-point basis `B`: `(1 + S) * B = 0`. -/
theorem one_add_dartSwapMatrix_mul_basisB {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (1 + dartSwapMatrix G F) * consensusAdmmBasisB G F ρ β = 0 := by
  ext p j
  have hcol := (consensusAdmm_fixedPt_iff G F hρ hβ
    (fun p' ↦ consensusAdmmBasisB G F ρ β p' j)).mp
    (consensusAdmmMatrix_mulVec_basisB_col G F ρ β j)
  exact congr_fun hcol.2 p

/-- Orthogonality of the affine input `consensusAdmmInput G F ρ β u` to the fixed-point
subspace: `Bᵀ *ᵥ b = 0`. -/
theorem consensusAdmmBasisB_transpose_mul_input {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (u : V × F → ℝ) :
    (consensusAdmmBasisB G F ρ β)ᵀ *ᵥ consensusAdmmInput G F ρ β u = 0 := by
  let B := consensusAdmmBasisB G F ρ β
  let S := dartSwapMatrix G F
  let D := dartIncidenceMatrix G F
  have hSB : S * B = -B := by
    have h1 := one_add_dartSwapMatrix_mul_basisB G F hρ hβ
    rw [Matrix.add_mul, Matrix.one_mul, add_comm, add_eq_zero_iff_eq_neg] at h1
    exact h1
  have hBtS : Bᵀ * S = -Bᵀ := by
    have h1 := congrArg Matrix.transpose hSB
    rw [Matrix.transpose_mul, dartSwapMatrix_transpose, Matrix.transpose_neg] at h1
    exact h1
  have hBtD : Bᵀ * D = 0 := by
    have h1 := congrArg Matrix.transpose (dartIncidenceMatrix_transpose_mul_basisB G F hρ hβ)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h1
    exact h1
  have hBtSD : Bᵀ * S * D = 0 := by
    rw [hBtS, Matrix.neg_mul, hBtD, neg_zero]
  rw [consensusAdmmInput_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  change (2 * β * ρ) • ((Bᵀ * S * D * admmResolventMatrix G F ρ) *ᵥ u) = 0
  rw [hBtSD, Matrix.zero_mul, Matrix.zero_mulVec, smul_zero]

/-- Fixed-point invariance of `PaperLib.Optimization.consensusAdmmMatrix` on `B`: `T * B = B`. -/
theorem consensusAdmmMatrix_mul_basisB {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmMatrix G F ρ β * consensusAdmmBasisB G F ρ β =
      consensusAdmmBasisB G F ρ β := by
  ext p j
  exact congr_fun (consensusAdmmMatrix_mulVec_basisB_col G F ρ β j) p

/-- Adjoint fixed-point invariance on `B` for `0 < ρ` and `β ∈ Set.Ioo 0 1`: `Bᵀ * T = Bᵀ`. -/
theorem consensusAdmmBasisB_transpose_mul_matrix {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (consensusAdmmBasisB G F ρ β)ᵀ * consensusAdmmMatrix G F ρ β =
      (consensusAdmmBasisB G F ρ β)ᵀ := by
  have hTtB : (consensusAdmmMatrix G F ρ β)ᵀ * consensusAdmmBasisB G F ρ β =
      consensusAdmmBasisB G F ρ β := by
    ext p j
    exact congr_fun ((consensusAdmm_transpose_mulVec_eq_self_iff G F hρ hβ
      (fun p' ↦ consensusAdmmBasisB G F ρ β p' j)).mpr
      (consensusAdmmMatrix_mulVec_basisB_col G F ρ β j)) p
  have h1 := congrArg Matrix.transpose hTtB
  simpa [Matrix.transpose_mul] using h1

/-- Invariance and block-intertwining of `PaperLib.Optimization.consensusAdmmMatrix` on the
orthogonal complement basis `M`: `T * M = M * (Mᵀ * T * M)`. -/
theorem consensusAdmmMatrix_mul_basisM {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    consensusAdmmMatrix G F ρ β * consensusAdmmBasisM G F ρ β =
      consensusAdmmBasisM G F ρ β *
        ((consensusAdmmBasisM G F ρ β)ᵀ * consensusAdmmMatrix G F ρ β *
          consensusAdmmBasisM G F ρ β) := by
  let B := consensusAdmmBasisB G F ρ β
  let M := consensusAdmmBasisM G F ρ β
  let T := consensusAdmmMatrix G F ρ β
  have hBtTM : Bᵀ * T * M = 0 := by
    rw [consensusAdmmBasisB_transpose_mul_matrix G F hρ hβ,
      consensusAdmmBasisB_transpose_mul_basisM]
  calc T * M
      = 1 * (T * M) := (Matrix.one_mul (T * M)).symm
    _ = (B * Bᵀ + M * Mᵀ) * (T * M) := by rw [consensusAdmmBasisB_mul_transpose_add_basisM]
    _ = B * (Bᵀ * T * M) + M * (Mᵀ * T * M) := by
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc]
    _ = M * (Mᵀ * T * M) := by rw [hBtTM, Matrix.mul_zero, zero_add]

end NormDissipationAndKernel

/-! ### Reduced subsystem, Schur stability, and equilibrium reconstruction -/

section ReducedSubsystem

open scoped Matrix.Norms.Frobenius

/-- The reduced transition matrix `Mᵀ * T * M` on the orthogonal complement of the fixed-point
subspace, indexed by `Fin (consensusAdmmPerpRank G F ρ β)`. -/
@[expose] noncomputable def consensusAdmmReducedMatrix {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    Matrix (Fin (consensusAdmmPerpRank G F ρ β)) (Fin (consensusAdmmPerpRank G F ρ β)) ℝ :=
  (consensusAdmmBasisM G F ρ β)ᵀ * consensusAdmmMatrix G F ρ β * consensusAdmmBasisM G F ρ β

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmReducedMatrix`. -/
theorem consensusAdmmReducedMatrix_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmReducedMatrix G F ρ β =
      (consensusAdmmBasisM G F ρ β)ᵀ * consensusAdmmMatrix G F ρ β *
        consensusAdmmBasisM G F ρ β :=
  rfl

/-- The reduced affine input vector `Mᵀ *ᵥ consensusAdmmInput G F ρ β u`. -/
@[expose] noncomputable def consensusAdmmReducedInput {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) :
    Fin (consensusAdmmPerpRank G F ρ β) → ℝ :=
  (consensusAdmmBasisM G F ρ β)ᵀ *ᵥ consensusAdmmInput G F ρ β u

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmReducedInput`. -/
theorem consensusAdmmReducedInput_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) :
    consensusAdmmReducedInput G F ρ β u =
      (consensusAdmmBasisM G F ρ β)ᵀ *ᵥ consensusAdmmInput G F ρ β u :=
  rfl

/-- The local primal proxy evaluated at the lifted orthogonal-subspace state `M *ᵥ zPerp`. -/
@[expose] noncomputable def consensusAdmmReducedProxy {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) (zPerp : Fin (consensusAdmmPerpRank G F ρ β) → ℝ) :
    V × F → ℝ :=
  admmLocalProxy G F ρ u (consensusAdmmBasisM G F ρ β *ᵥ zPerp)

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmReducedProxy`. -/
theorem consensusAdmmReducedProxy_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) (zPerp : Fin (consensusAdmmPerpRank G F ρ β) → ℝ) :
    consensusAdmmReducedProxy G F ρ β u zPerp =
      admmLocalProxy G F ρ u (consensusAdmmBasisM G F ρ β *ᵥ zPerp) :=
  rfl

/-- The unique reduced-subspace equilibrium state `(1 - T_⊥)⁻¹ *ᵥ b_⊥` parameterized by `u`. -/
@[expose] noncomputable def consensusAdmmReducedEq {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) :
    Fin (consensusAdmmPerpRank G F ρ β) → ℝ :=
  (1 - consensusAdmmReducedMatrix G F ρ β)⁻¹ *ᵥ consensusAdmmReducedInput G F ρ β u

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmReducedEq`. -/
theorem consensusAdmmReducedEq_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) :
    consensusAdmmReducedEq G F ρ β u =
      (1 - consensusAdmmReducedMatrix G F ρ β)⁻¹ *ᵥ consensusAdmmReducedInput G F ρ β u :=
  rfl

/-- Orthogonality invariance of the local primal proxy: for any dart state `z`,
`admmLocalProxy G F ρ u z` depends only on `Mᵀ *ᵥ z`. -/
theorem admmLocalProxy_eq_reducedProxy {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (u : V × F → ℝ) (z : G.Dart × F → ℝ) :
    admmLocalProxy G F ρ u z =
      consensusAdmmReducedProxy G F ρ β u ((consensusAdmmBasisM G F ρ β)ᵀ *ᵥ z) := by
  let B := consensusAdmmBasisB G F ρ β
  let M := consensusAdmmBasisM G F ρ β
  let D := dartIncidenceMatrix G F
  have hz_decomp : B *ᵥ (Bᵀ *ᵥ z) + M *ᵥ (Mᵀ *ᵥ z) = z := by
    have h1 := congrArg (fun A ↦ A *ᵥ z) (consensusAdmmBasisB_mul_transpose_add_basisM G F ρ β)
    simpa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] using h1
  have hDz : Dᵀ *ᵥ z = Dᵀ *ᵥ (M *ᵥ (Mᵀ *ᵥ z)) := by
    calc Dᵀ *ᵥ z
        = Dᵀ *ᵥ (B *ᵥ (Bᵀ *ᵥ z) + M *ᵥ (Mᵀ *ᵥ z)) := by rw [hz_decomp]
      _ = (Dᵀ * B) *ᵥ (Bᵀ *ᵥ z) + Dᵀ *ᵥ (M *ᵥ (Mᵀ *ᵥ z)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
      _ = Dᵀ *ᵥ (M *ᵥ (Mᵀ *ᵥ z)) := by
          rw [dartIncidenceMatrix_transpose_mul_basisB G F hρ hβ, Matrix.zero_mulVec, zero_add]
  rw [consensusAdmmReducedProxy_def, admmLocalProxy_def, admmLocalProxy_def, hDz]

/-- **Schur stability of the reduced consensus ADMM operator**: for any `0 < ρ` and
`β ∈ Set.Ioo 0 1`, every complex eigenvalue of `consensusAdmmReducedMatrix G F ρ β` has modulus
strictly less than `1`, so `(consensusAdmmReducedMatrix G F ρ β).IsSchurStable`. -/
theorem consensusAdmmReducedMatrix_isSchurStable {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (consensusAdmmReducedMatrix G F ρ β).IsSchurStable := by
  rcases hβ with ⟨hβ0, hβ1_lt⟩
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨y, hy_ne, hy_eig⟩ := hμ
  let M := consensusAdmmBasisM G F ρ β
  let T := consensusAdmmMatrix G F ρ β
  let Tperp := consensusAdmmReducedMatrix G F ρ β
  let Mℂ := M.map Complex.ofRealHom
  let w : G.Dart × F → ℂ := Mℂ *ᵥ y
  have hMtM : Mℂᵀ * Mℂ = 1 := by
    ext i j
    have h1 := congr_fun (congr_fun (consensusAdmmBasisM_transpose_mul_self G F ρ β) i) j
    have h2 := congrArg Complex.ofRealHom h1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply,
      map_sum, map_mul, Mℂ, M] using h2
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hy0 : y = 0 := by
      calc y = (1 : Matrix _ _ ℂ) *ᵥ y := (Matrix.one_mulVec y).symm
        _ = (Mℂᵀ * Mℂ) *ᵥ y := by rw [hMtM]
        _ = Mℂᵀ *ᵥ (Mℂ *ᵥ y) := (Matrix.mulVec_mulVec y Mℂᵀ Mℂ).symm
        _ = 0 := by change Mℂᵀ *ᵥ w = 0; rw [hw0, Matrix.mulVec_zero]
    exact hy_ne hy0
  have hTM : T * M = M * Tperp := consensusAdmmMatrix_mul_basisM G F hρ ⟨hβ0, hβ1_lt⟩
  have hTℂMℂ : consensusAdmmMatrixComplex G F ρ β * Mℂ = Mℂ * (Tperp.map Complex.ofRealHom) := by
    ext p j
    have h1 := congr_fun (congr_fun hTM p) j
    simp only [consensusAdmmMatrixComplex_def, Matrix.mul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Mℂ, T, M, Tperp] at h1 ⊢
    exact_mod_cast h1
  have hw_eig : consensusAdmmMatrixComplex G F ρ β *ᵥ w = μ • w := by
    calc consensusAdmmMatrixComplex G F ρ β *ᵥ w
        = (consensusAdmmMatrixComplex G F ρ β * Mℂ) *ᵥ y :=
            Matrix.mulVec_mulVec y (consensusAdmmMatrixComplex G F ρ β) Mℂ
      _ = (Mℂ * (Tperp.map Complex.ofRealHom)) *ᵥ y := by rw [hTℂMℂ]
      _ = Mℂ *ᵥ ((Tperp.map Complex.ofRealHom) *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Mℂ *ᵥ (μ • y) := by rw [hy_eig]
      _ = μ • w := Matrix.mulVec_smul Mℂ μ y
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, w p₀ ≠ 0 := Function.ne_iff.mp hw_ne
  have hSw_pos : 0 < ∑ p : G.Dart × F, ‖w p‖ ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨p₀, Finset.mem_univ p₀, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hp₀)
  have hdiss := sum_norm_sq_consensusAdmmMatrixComplex_mulVec G F hρ.le β w
  have hTw_sum :
      (∑ p : G.Dart × F, ‖(consensusAdmmMatrixComplex G F ρ β *ᵥ w) p‖ ^ 2) =
        ‖μ‖ ^ 2 * ∑ p : G.Dart × F, ‖w p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hw_eig, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hβ1 : 0 < β * (1 - β) := mul_pos hβ0 (sub_pos.mpr hβ1_lt)
  have hβρ : 0 < 4 * β * ρ := by positivity
  have hterm1_nonneg :
      0 ≤ β * (1 - β) *
        ∑ p : G.Dart × F, ‖w p - (consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2 :=
    mul_nonneg hβ1.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm2_nonneg :
      0 ≤ 4 * β * ρ *
        ∑ q : V × F,
          ‖(((dartIncidenceMatrix G F).map Complex.ofRealHom)ᵀ *ᵥ w) q‖ ^ 2 /
            (1 + ρ * (G.degree q.1 : ℝ)) ^ 2 :=
    mul_nonneg hβρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hμ_sq_le : ‖μ‖ ^ 2 ≤ 1 := by
    have hmul_le :
        ‖μ‖ ^ 2 * (∑ p : G.Dart × F, ‖w p‖ ^ 2) ≤
          1 * (∑ p : G.Dart × F, ‖w p‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_right hmul_le hSw_pos
  rcases lt_or_eq_of_le hμ_sq_le with hlt | heq
  · nlinarith [norm_nonneg μ]
  · exfalso
    have hterm1_zero :
        β * (1 - β) *
          ∑ p : G.Dart × F, ‖w p - (consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2 = 0 := by
      rw [hTw_sum, heq, one_mul] at hdiss
      linarith
    have hsum1_zero :
        (∑ p : G.Dart × F, ‖w p - (consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hterm1_zero).resolve_left hβ1.ne'
    have hR_fix : consensusAdmmReflectionComplex G F ρ *ᵥ w = w := by
      ext p
      have hp_zero : ‖w p - (consensusAdmmReflectionComplex G F ρ *ᵥ w) p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum1_zero p
          (Finset.mem_univ p)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp_zero))).symm
    have hT_fix : consensusAdmmMatrixComplex G F ρ β *ᵥ w = w := by
      rw [consensusAdmmMatrixComplex_eq_convex_comb, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hR_fix, ← add_smul, sub_add_cancel, one_smul]
    let wRe : G.Dart × F → ℝ := fun p ↦ (w p).re
    let wIm : G.Dart × F → ℝ := fun p ↦ (w p).im
    have hwRe_ker : WithLp.toLp 2 wRe ∈ consensusAdmmFixedSubmodule G F ρ β := by
      rw [mem_consensusAdmmFixedSubmodule_iff, WithLp.ofLp_toLp]
      ext p
      have hp := congrArg Complex.re (congr_fun hT_fix p)
      simpa [consensusAdmmMatrixComplex_def, Matrix.mulVec_apply_eq_sum, Matrix.map_apply,
        wRe] using hp
    have hwIm_ker : WithLp.toLp 2 wIm ∈ consensusAdmmFixedSubmodule G F ρ β := by
      rw [mem_consensusAdmmFixedSubmodule_iff, WithLp.ofLp_toLp]
      ext p
      have hp := congrArg Complex.im (congr_fun hT_fix p)
      simpa [consensusAdmmMatrixComplex_def, Matrix.mulVec_apply_eq_sum, Matrix.map_apply,
        wIm] using hp
    have hwRe_perp : WithLp.toLp 2 wRe ∈ (consensusAdmmFixedSubmodule G F ρ β)ᗮ := by
      have heq_mul : wRe = M *ᵥ fun j ↦ (y j).re := by
        ext p
        simp [wRe, w, Mℂ, Matrix.mulVec_apply_eq_sum, Matrix.map_apply]
      rw [heq_mul]
      exact toLp_submoduleBasisMatrix_mulVec_mem (consensusAdmmFixedSubmodule G F ρ β)ᗮ _
    have hwIm_perp : WithLp.toLp 2 wIm ∈ (consensusAdmmFixedSubmodule G F ρ β)ᗮ := by
      have heq_mul : wIm = M *ᵥ fun j ↦ (y j).im := by
        ext p
        simp [wIm, w, Mℂ, Matrix.mulVec_apply_eq_sum, Matrix.map_apply]
      rw [heq_mul]
      exact toLp_submoduleBasisMatrix_mulVec_mem (consensusAdmmFixedSubmodule G F ρ β)ᗮ _
    have hwRe_zero : WithLp.toLp 2 wRe = 0 :=
      inner_self_eq_zero.mp
        ((consensusAdmmFixedSubmodule G F ρ β).mem_orthogonal (WithLp.toLp 2 wRe) |>.mp
          hwRe_perp _ hwRe_ker)
    have hwIm_zero : WithLp.toLp 2 wIm = 0 :=
      inner_self_eq_zero.mp
        ((consensusAdmmFixedSubmodule G F ρ β).mem_orthogonal (WithLp.toLp 2 wIm) |>.mp
          hwIm_perp _ hwIm_ker)
    have hp0_re : (w p₀).re = 0 := congr_fun (congrArg WithLp.ofLp hwRe_zero) p₀
    have hp0_im : (w p₀).im = 0 := congr_fun (congrArg WithLp.ofLp hwIm_zero) p₀
    exact hp₀ (Complex.ext hp0_re hp0_im)

/-- Invertibility of `1 - consensusAdmmReducedMatrix G F ρ β` for `0 < ρ` and
`β ∈ Set.Ioo 0 1`. -/
theorem isUnit_one_sub_consensusAdmmReducedMatrix
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnit (1 - consensusAdmmReducedMatrix G F ρ β) := by
  let A := consensusAdmmReducedMatrix G F ρ β
  have hspec := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp
    (consensusAdmmReducedMatrix_isSchurStable G F hρ hβ)
  have hnot_mem : (1 : ℂ) ∉ spectrum ℂ (A.map Complex.ofRealHom) := by
    intro hmem
    have hlt := hspec 1 hmem
    rw [norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [spectrum.notMem_iff] at hnot_mem
  have hmap_sub :
      algebraMap ℂ (Matrix (Fin (consensusAdmmPerpRank G F ρ β))
        (Fin (consensusAdmmPerpRank G F ρ β)) ℂ) 1 - A.map Complex.ofRealHom =
        (1 - A).map Complex.ofRealHom := by
    ext i j
    simp only [Algebra.algebraMap_eq_smul_one, one_smul, Matrix.sub_apply, Matrix.one_apply,
      Matrix.map_apply, map_sub, Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  rw [hmap_sub, Matrix.isUnit_iff_isUnit_det] at hnot_mem
  have hdet_map : ((1 - A).map Complex.ofRealHom).det = ((1 - A).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (1 - A)).symm
  rw [hdet_map, isUnit_iff_ne_zero, Complex.ofReal_ne_zero, ← isUnit_iff_ne_zero] at hnot_mem
  exact (Matrix.isUnit_iff_isUnit_det (1 - A)).mpr hnot_mem

/-- Linear equilibrium equation `(1 - T_⊥) *ᵥ z_eq = b_⊥` for
`PaperLib.Optimization.consensusAdmmReducedEq`. -/
theorem consensusAdmmReducedEq_fixed {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (u : V × F → ℝ) :
    (1 - consensusAdmmReducedMatrix G F ρ β) *ᵥ consensusAdmmReducedEq G F ρ β u =
      consensusAdmmReducedInput G F ρ β u := by
  rw [consensusAdmmReducedEq_def, Matrix.mulVec_mulVec]
  have hdet : IsUnit (1 - consensusAdmmReducedMatrix G F ρ β).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_consensusAdmmReducedMatrix G F hρ hβ)
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Fixed-point invariance `T_⊥ *ᵥ z_eq + b_⊥ = z_eq` for
`PaperLib.Optimization.consensusAdmmReducedEq`. -/
theorem consensusAdmmReducedEq_step {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (u : V × F → ℝ) :
    consensusAdmmReducedMatrix G F ρ β *ᵥ consensusAdmmReducedEq G F ρ β u +
        consensusAdmmReducedInput G F ρ β u =
      consensusAdmmReducedEq G F ρ β u := by
  have hfix := consensusAdmmReducedEq_fixed G F hρ hβ u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hfix
  ext j
  have hj := congr_fun hfix j
  simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
  linarith

/-- Exact lifting of the reduced affine input to the full dart space:
`M *ᵥ b_⊥ = consensusAdmmInput G F ρ β u`. -/
theorem basisM_mulVec_reducedInput_eq {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (u : V × F → ℝ) :
    consensusAdmmBasisM G F ρ β *ᵥ consensusAdmmReducedInput G F ρ β u =
      consensusAdmmInput G F ρ β u := by
  rw [consensusAdmmReducedInput_def, Matrix.mulVec_mulVec]
  have hcompl := congrArg (fun A ↦ A *ᵥ consensusAdmmInput G F ρ β u)
    (consensusAdmmBasisB_mul_transpose_add_basisM G F ρ β)
  rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    consensusAdmmBasisB_transpose_mul_input G F hρ hβ u, Matrix.mulVec_zero, zero_add] at hcompl
  exact hcompl

/-- Lifting `M *ᵥ consensusAdmmReducedEq G F ρ β u` solves the full consensus ADMM fixed-point
equation `T *ᵥ (M *ᵥ z_eq) + b = M *ᵥ z_eq`. -/
theorem consensusAdmm_isFixedPt_basisM_mulVec_reducedEq
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (u : V × F → ℝ) :
    consensusAdmmMatrix G F ρ β *ᵥ
        (consensusAdmmBasisM G F ρ β *ᵥ consensusAdmmReducedEq G F ρ β u) +
        consensusAdmmInput G F ρ β u =
      consensusAdmmBasisM G F ρ β *ᵥ consensusAdmmReducedEq G F ρ β u := by
  rw [Matrix.mulVec_mulVec, consensusAdmmMatrix_mul_basisM G F hρ hβ,
    ← consensusAdmmReducedMatrix_def, ← Matrix.mulVec_mulVec,
    ← basisM_mulVec_reducedInput_eq G F hρ hβ u, ← Matrix.mulVec_add,
    consensusAdmmReducedEq_step G F hρ hβ u]

/-- Global sum conservation for the reduced equilibrium proxy on preconnected graphs:
`(Fintype.card V : ℝ) * consensusAdmmReducedProxy G F ρ β u z_eq (i, r) = ∑ j, u (j, r)`. -/
theorem card_mul_consensusAdmmReducedProxy_eq_of_preconnected
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (hG : G.Preconnected) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (u : V × F → ℝ) (i : V) (r : F) :
    (Fintype.card V : ℝ) *
        consensusAdmmReducedProxy G F ρ β u (consensusAdmmReducedEq G F ρ β u) (i, r) =
      ∑ j : V, u (j, r) := by
  rw [consensusAdmmReducedProxy_def]
  exact card_mul_admmLocalProxy_eq_of_preconnected G F hG hρ hβ.1.ne' u
    (consensusAdmm_isFixedPt_basisM_mulVec_reducedEq G F hρ hβ u) i r

/-- Exact global average reconstruction on connected graphs:
`consensusAdmmReducedProxy G F ρ β u z_eq (i, r) = (1 / Fintype.card V) * ∑ j, u (j, r)`. -/
theorem consensusAdmmReducedProxy_eq_avg_of_connected
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (hG : G.Connected) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (u : V × F → ℝ) (i : V) (r : F) :
    consensusAdmmReducedProxy G F ρ β u (consensusAdmmReducedEq G F ρ β u) (i, r) =
      (1 / (Fintype.card V : ℝ)) * ∑ j : V, u (j, r) := by
  have hne : Nonempty V := hG.nonempty
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul := card_mul_consensusAdmmReducedProxy_eq_of_preconnected G F hG.preconnected hρ hβ u i r
  field_simp [hcard]
  linarith

/-- Explicit linear operator representation of `PaperLib.Optimization.consensusAdmmReducedEq`
in `u`. -/
theorem consensusAdmmReducedEq_eq_mulVec {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) :
    consensusAdmmReducedEq G F ρ β u =
      ((1 - consensusAdmmReducedMatrix G F ρ β)⁻¹ *
        ((2 * β * ρ) • ((consensusAdmmBasisM G F ρ β)ᵀ * dartSwapMatrix G F *
          dartIncidenceMatrix G F * admmResolventMatrix G F ρ))) *ᵥ u := by
  rw [consensusAdmmReducedEq_def, consensusAdmmReducedInput_def, consensusAdmmInput_def,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- Global Euclidean (`WithLp.toLp 2`) Lipschitz bound for
`PaperLib.Optimization.consensusAdmmReducedEq` with respect to `u`. -/
theorem norm_toLp_two_consensusAdmmReducedEq_sub_le
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    ∃ L ≥ 0, ∀ u₁ u₂ : V × F → ℝ,
      ‖WithLp.toLp 2 (consensusAdmmReducedEq G F ρ β u₁) -
          WithLp.toLp 2 (consensusAdmmReducedEq G F ρ β u₂)‖ ≤
        L * ‖WithLp.toLp 2 (u₁ - u₂)‖ := by
  let A : Matrix (Fin (consensusAdmmPerpRank G F ρ β)) (V × F) ℝ :=
    (1 - consensusAdmmReducedMatrix G F ρ β)⁻¹ *
      ((2 * β * ρ) • ((consensusAdmmBasisM G F ρ β)ᵀ * dartSwapMatrix G F *
        dartIncidenceMatrix G F * admmResolventMatrix G F ρ))
  refine ⟨‖A‖, norm_nonneg A, fun u₁ u₂ ↦ ?_⟩
  have hdiff : WithLp.toLp 2 (consensusAdmmReducedEq G F ρ β u₁) -
      WithLp.toLp 2 (consensusAdmmReducedEq G F ρ β u₂) =
      WithLp.toLp 2 (A *ᵥ (u₁ - u₂)) := by
    ext j
    change consensusAdmmReducedEq G F ρ β u₁ j - consensusAdmmReducedEq G F ρ β u₂ j =
      (A *ᵥ (u₁ - u₂)) j
    rw [consensusAdmmReducedEq_eq_mulVec, consensusAdmmReducedEq_eq_mulVec, Matrix.mulVec_sub,
      Pi.sub_apply]
  rw [hdiff]
  have hrep : A * Matrix.replicateCol Unit (u₁ - u₂) =
      Matrix.replicateCol Unit (A *ᵥ (u₁ - u₂)) := by
    ext j _
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← Matrix.frobenius_norm_replicateCol (ι := Unit) (A *ᵥ (u₁ - u₂)),
    ← Matrix.frobenius_norm_replicateCol (ι := Unit) (u₁ - u₂), ← hrep]
  exact Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit (u₁ - u₂))

/-- Concrete non-vacuity witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`) with `F = Unit`, `ρ = 1`,
and `β = 1 / 2`: the reduced consensus ADMM matrix is Schur stable. -/
theorem completeFinTwo_consensusAdmmReducedMatrix_isSchurStable :
    (consensusAdmmReducedMatrix (⊤ : SimpleGraph (Fin 2)) Unit 1 (1 / 2)).IsSchurStable :=
  consensusAdmmReducedMatrix_isSchurStable (⊤ : SimpleGraph (Fin 2)) Unit zero_lt_one
    ⟨by norm_num, by norm_num⟩

/-- Concrete equilibrium average witness on `K₂`: for any node inputs `u`, the reduced equilibrium
proxy equals `(u (0, ()) + u (1, ())) / 2` at both vertices. -/
theorem completeFinTwo_consensusAdmmReducedProxy_eq (u : Fin 2 × Unit → ℝ) (i : Fin 2) :
    consensusAdmmReducedProxy (⊤ : SimpleGraph (Fin 2)) Unit 1 (1 / 2) u
        (consensusAdmmReducedEq (⊤ : SimpleGraph (Fin 2)) Unit 1 (1 / 2) u) (i, ()) =
      (u (0, ()) + u (1, ())) / 2 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    SimpleGraph.connected_top
  have havg :
      consensusAdmmReducedProxy (⊤ : SimpleGraph (Fin 2)) Unit 1 (1 / 2) u
          (consensusAdmmReducedEq (⊤ : SimpleGraph (Fin 2)) Unit 1 (1 / 2) u) (i, ()) =
        (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, u (j, ()) :=
    consensusAdmmReducedProxy_eq_avg_of_connected
      (⊤ : SimpleGraph (Fin 2)) Unit hconn zero_lt_one ⟨by norm_num, by norm_num⟩ u i ()
  rw [havg]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue]
  ring

end ReducedSubsystem

end PaperLib.Optimization

end
