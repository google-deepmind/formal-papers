/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.FlagFiltration
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.Topology.CWComplex.Classical.CWType

import PaperLib.Analysis.Matrix.GeneralLinearHEP
import PaperLib.Analysis.Matrix.UnitaryManifoldCW
import PaperLib.Topology.CWComplex.ColimitCWType
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Category.TopCat.Limits.Basic
import TauCeti.Topology.Coherent
import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.Homotopy.Extension.Basic

/-!
# CW Homotopy Type and Compact Factorization of Finite-Dimensional GL(∞)

For a normed space `E` over `𝕜` (`[RCLike 𝕜]`), a normed perturbation class `P` on `E`, and an
`ℕ`-flag `F` on `E`, this module proves that the inductive limit general linear group
`F.finiteGLInf P = ⋃ n : ℕ+, GL(n)` has CW homotopy type and admits compact factorizations into
finite stages.

1. **Adapted bases** (`PaperLib.ContinuousLinearMap.DeltaFlag.adaptedSeq`,
   `PaperLib.ContinuousLinearMap.DeltaFlag.adaptedBasis`): inductively construct a sequence
   `v : ℕ → E` such that `(v 0, ..., v k)` is a `𝕜`-basis of `F.subspace ⟨k + 1, _⟩` and
   `v (k + 1)` lies in the closed complement `F.compl ⟨k + 1, _⟩`.
2. **Topological group identifications with `GL(k + 1, 𝕜)`**
   (`PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLSubgroupHomeomorphGL`,
   `PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLSubgroupHomeomorphGL_inclusion`): each finite
   subgroup `F.finiteGLSubgroup P ⟨k + 1, _⟩` is isomorphic as a topological group to
   `GL (Fin (k + 1)) 𝕜` via the adapted basis, strictly intertwining subgroup inclusions with
   `TauCeti.stabilizeGL`.
3. **CW type of `GL(∞)`** (`PaperLib.ContinuousLinearMap.DeltaFlag.cwType_finiteGLInf`): the stage
   images `A k = range (ofStep _ (k + 1))` form a coherent increasing cover of `F.finiteGLInf P`
   whose colimit cocone in `TopCat` is a closed cofibration tower of `CWType` spaces; applying
   `PaperLib.Topology.CWComplex.cwType_of_isColimit_cofibrationTower` yields
   `TauCeti.CWType (F.finiteGLInf P)` without assuming completeness of `E`.
4. **Compact factorization**
   (`PaperLib.ContinuousLinearMap.DeltaFlag.exists_step_lift_of_isCompact`,
   `PaperLib.ContinuousLinearMap.DeltaFlag.exists_boundary_step_of_cube`): every continuous map
   from a compact space—and in particular every cube boundary restriction—lifts continuously into a
   single finite stage `F.finiteGLSubgroup P N`.

All results are proved under the standard Lean axioms.

## Main definitions

* `PaperLib.ContinuousLinearMap.DeltaFlag.adaptedSeq`: adapted sequence `(v k)` for an `ℕ`-flag
  `F` with `v (k + 1) ∈ F.compl ⟨k + 1, _⟩`.
* `PaperLib.ContinuousLinearMap.DeltaFlag.adaptedBasis`: adapted `𝕜`-basis `(v 0, ..., v k)` of
  `F.subspace ⟨k + 1, _⟩`.
* `PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLSubgroupHomeomorphGL`: topological group
  isomorphism `F.finiteGLSubgroup P ⟨k + 1, _⟩ ≃ₜ* GL (Fin (k + 1)) 𝕜`.

## Main results

* `PaperLib.ContinuousLinearMap.DeltaFlag.linearIndependent_adaptedSubspace`: linear independence
  of `(v 0, ..., v k)` in `F.subspace ⟨k + 1, _⟩`.
* `PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLSubgroupHomeomorphGL_apply`: matrix action
  formula for `finiteGLSubgroupHomeomorphGL` in the adapted basis.
* `PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLSubgroupHomeomorphGL_inclusion`: compatibility
  of `finiteGLSubgroupHomeomorphGL` with `TauCeti.stabilizeGL`.
* `PaperLib.ContinuousLinearMap.DeltaFlag.cwType_finiteGLInf`: `F.finiteGLInf P` has
  `TauCeti.CWType`.
* `PaperLib.ContinuousLinearMap.DeltaFlag.exists_step_lift_of_isCompact`: continuous factorization
  of compact-domain maps into a single finite stage `F.finiteGLSubgroup P N`.
* `PaperLib.ContinuousLinearMap.DeltaFlag.exists_boundary_step_of_cube`: finite-stage factorization
  of continuous `n`-cube boundary maps into `F.finiteGLInf P`.

## References

* K. D. Elworthy and A. J. Tromba, *Differential structures and Fredholm maps on Banach
  manifolds*, in *Global Analysis*, Proc. Sympos. Pure Math. **XV**, Amer. Math. Soc., 1970,
  pp. 45–94.
* R. S. Palais, *On the homotopy type of certain groups of operators*, Topology **3** (1965),
  271–279.
* K. K. Mukherjea, *Cohomology theory for Banach manifolds*, J. Math. Mech. **19** (1970),
  731–744.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.F and Chapter 0.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Set Topology
open _root_.ContinuousLinearMap _root_.ContinuousLinearMap.DeltaFlag
open scoped ContinuousMap

namespace PaperLib.ContinuousLinearMap.DeltaFlag

section AdaptedBasis

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_mem_subspace_zero (F : NatFlag 𝕜 E) :
    ∃ x ∈ F.subspace ⟨1, Nat.succ_pos 0⟩, x ≠ 0 := by
  have hfin : Module.finrank 𝕜 (F.subspace ⟨1, Nat.succ_pos 0⟩) = 1 :=
    F.finrank_subspace ⟨1, Nat.succ_pos 0⟩
  have hnt : Nontrivial (F.subspace ⟨1, Nat.succ_pos 0⟩) :=
    Module.nontrivial_of_finrank_eq_succ hfin
  obtain ⟨x, hx⟩ := exists_ne (0 : F.subspace ⟨1, Nat.succ_pos 0⟩)
  exact ⟨x.val, x.property, fun h ↦ hx (Subtype.ext h)⟩

private lemma exists_mem_subspace_succ_not_mem (F : NatFlag 𝕜 E) (k : ℕ) :
    ∃ x ∈ F.subspace ⟨k + 2, Nat.succ_pos (k + 1)⟩,
      x ∉ F.subspace ⟨k + 1, Nat.succ_pos k⟩ := by
  by_contra! hsub
  let n₁ : ℕ+ := Nat.succPNat k
  let n₂ : ℕ+ := Nat.succPNat (k + 1)
  have hle : F.subspace n₂ ≤ F.subspace n₁ := fun x hx ↦ hsub x hx
  have _ := F.finiteDimensional n₁
  have hfin : Module.finrank 𝕜 (F.subspace n₂) ≤ Module.finrank 𝕜 (F.subspace n₁) :=
    Submodule.finrank_mono hle
  rw [F.finrank_subspace n₂, F.finrank_subspace n₁] at hfin
  change k + 2 ≤ k + 1 at hfin
  omega

/-- An adapted sequence `v : ℕ → E` for an `ℕ`-flag `F`, where `v 0, ..., v k` spans
`F.subspace ⟨k + 1, _⟩` and `v (k + 1)` lies in the closed complement `F.compl ⟨k + 1, _⟩`. -/
def adaptedSeq (F : NatFlag 𝕜 E) : ℕ → E
  | 0 => (exists_mem_subspace_zero F).choose
  | k + 1 =>
      let x := (exists_mem_subspace_succ_not_mem F k).choose
      x - F.proj ⟨k + 1, Nat.succ_pos k⟩ x

/-- The `i`-th term of the adapted sequence lies in `F.subspace ⟨i + 1, _⟩`. -/
theorem adaptedSeq_mem_subspace (F : NatFlag 𝕜 E) :
    ∀ i : ℕ, adaptedSeq F i ∈ F.subspace ⟨i + 1, Nat.succ_pos i⟩
  | 0 => (exists_mem_subspace_zero F).choose_spec.1
  | k + 1 => by
      have hx := (exists_mem_subspace_succ_not_mem F k).choose_spec.1
      have hp : F.proj ⟨k + 1, Nat.succ_pos k⟩
          (exists_mem_subspace_succ_not_mem F k).choose ∈
          F.subspace ⟨k + 2, Nat.succ_pos (k + 1)⟩ :=
        F.mono_subspace ⟨k + 1, Nat.succ_pos k⟩ (F.proj_mem_subspace _ _)
      exact (F.subspace ⟨k + 2, Nat.succ_pos (k + 1)⟩).sub_mem hx hp

/-- Whenever `i ≤ k`, the `i`-th term of the adapted sequence lies in `F.subspace ⟨k + 1, _⟩`. -/
theorem adaptedSeq_mem_subspace_of_le (F : NatFlag 𝕜 E) {i k : ℕ} (hik : i ≤ k) :
    adaptedSeq F i ∈ F.subspace ⟨k + 1, Nat.succ_pos k⟩ :=
  F.subspace_mono (show (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) ≤ ⟨k + 1, Nat.succ_pos k⟩ by
    change i + 1 ≤ k + 1; omega) (adaptedSeq_mem_subspace F i)

/-- The `(k + 1)`-st term of the adapted sequence lies in the complement `F.compl ⟨k + 1, _⟩`. -/
theorem adaptedSeq_succ_mem_compl (F : NatFlag 𝕜 E) (k : ℕ) :
    adaptedSeq F (k + 1) ∈ F.compl ⟨k + 1, Nat.succ_pos k⟩ :=
  F.sub_proj_mem_compl ⟨k + 1, Nat.succ_pos k⟩ _

/-- Every term of the adapted sequence is nonzero. -/
theorem adaptedSeq_ne_zero (F : NatFlag 𝕜 E) : ∀ i : ℕ, adaptedSeq F i ≠ 0
  | 0 => (exists_mem_subspace_zero F).choose_spec.2
  | k + 1 => by
      intro h0
      have heq : F.proj ⟨k + 1, Nat.succ_pos k⟩
          (exists_mem_subspace_succ_not_mem F k).choose =
          (exists_mem_subspace_succ_not_mem F k).choose :=
        (sub_eq_zero.mp h0).symm
      have hmem : (exists_mem_subspace_succ_not_mem F k).choose ∈
          F.subspace ⟨k + 1, Nat.succ_pos k⟩ :=
        (F.proj_eq_self_iff ⟨k + 1, Nat.succ_pos k⟩).mp heq
      exact (exists_mem_subspace_succ_not_mem F k).choose_spec.2 hmem

/-- For every `k : ℕ`, the initial segment `(v 0, ..., v k)` of the adapted sequence is linearly
independent in `E`. -/
theorem linearIndependent_adaptedSeq (F : NatFlag 𝕜 E) :
    ∀ k : ℕ, LinearIndependent 𝕜 (fun i : Fin (k + 1) ↦ adaptedSeq F i.val)
  | 0 => by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      change ∑ j : Fin 1, c j • adaptedSeq F j.val = 0 at hc
      rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero] at hc
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right (adaptedSeq_ne_zero F 0)
      change ∀ i : Fin 1, c i = 0
      intro i
      rw [Fin.fin_one_eq_zero i]
      exact hc0
  | k + 1 => by
      have ih := linearIndependent_adaptedSeq F k
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      rw [Fin.sum_univ_castSucc] at hc
      simp only [Fin.val_castSucc, Fin.val_last] at hc
      let n : ℕ+ := Nat.succPNat k
      have hproj := congrArg (F.proj n) hc
      rw [map_add, map_zero, map_sum] at hproj
      have hsum : (∑ i : Fin (k + 1),
          F.proj n (c i.castSucc • adaptedSeq F i.val)) =
          ∑ i : Fin (k + 1), c i.castSucc • adaptedSeq F i.val := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul,
          F.proj_apply_mem n (adaptedSeq_mem_subspace_of_le F (Nat.le_of_lt_succ i.isLt))]
      have hlast : F.proj n (c (Fin.last (k + 1)) • adaptedSeq F (k + 1)) = 0 := by
        rw [map_smul, F.proj_apply_compl n (adaptedSeq_succ_mem_compl F k), smul_zero]
      rw [hsum, hlast, add_zero] at hproj
      have hcast : ∀ i : Fin (k + 1), c i.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp ih _ hproj
      have hc_last : c (Fin.last (k + 1)) = 0 := by
        have hzero : (∑ i : Fin (k + 1), c i.castSucc • adaptedSeq F i.val) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hcast i, zero_smul]
        rw [hzero, zero_add] at hc
        exact (smul_eq_zero.mp hc).resolve_right (adaptedSeq_ne_zero F (k + 1))
      exact Fin.lastCases hc_last hcast

/-- For every `k : ℕ`, the initial segment `(v 0, ..., v k)` is linearly independent in the
subspace `F.subspace ⟨k + 1, _⟩`. -/
theorem linearIndependent_adaptedSubspace (F : NatFlag 𝕜 E) (k : ℕ) :
    LinearIndependent 𝕜 (fun i : Fin (k + 1) ↦
      (⟨adaptedSeq F i.val, adaptedSeq_mem_subspace_of_le F (Nat.le_of_lt_succ i.isLt)⟩ :
        F.subspace ⟨k + 1, Nat.succ_pos k⟩)) := by
  let f : F.subspace ⟨k + 1, Nat.succ_pos k⟩ →ₗ[𝕜] E :=
    (F.subspace ⟨k + 1, Nat.succ_pos k⟩).subtype
  have hf : Function.Injective f := Submodule.subtype_injective _
  exact (linearIndependent_adaptedSeq F k).of_comp f

/-- The adapted `𝕜`-basis `(v 0, ..., v k)` of `F.subspace ⟨k + 1, _⟩` induced by
`adaptedSeq F`. -/
def adaptedBasis (F : NatFlag 𝕜 E) (k : ℕ) :
    Module.Basis (Fin (k + 1)) 𝕜 (F.subspace ⟨k + 1, Nat.succ_pos k⟩) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_adaptedSubspace F k)
    (by rw [Fintype.card_fin, F.finrank_subspace ⟨k + 1, Nat.succ_pos k⟩]; rfl)

/-- The `i`-th vector of `adaptedBasis F k` coerced to `E` equals `adaptedSeq F i.1`. -/
@[simp]
theorem adaptedBasis_apply (F : NatFlag 𝕜 E) (k : ℕ) (i : Fin (k + 1)) :
    (adaptedBasis F k i : E) = adaptedSeq F i.val := by
  dsimp only [adaptedBasis]
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

end AdaptedBasis

private lemma hasSummableGeomSeries_linfty (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    @HasSummableGeomSeries (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
      (Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))).toNonUnitalNormedRing := by
  let _ := Matrix.linftyOpNormedRing (α := 𝕜) (n := Fin (n + 1))
  refine HasSummableGeomSeries.of_summable_pow fun x hx ↦ ?_
  have h1 : Summable fun k : ℕ ↦ ‖x‖ ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx)
  have h2 : Summable fun k : ℕ ↦ x ^ (k + 1) :=
    @Summable.of_norm_bounded (ι := ℕ) (E := Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
      Matrix.linftyOpSeminormedAddCommGroup
      (inferInstanceAs (CompleteSpace (Fin (n + 1) → Fin (n + 1) → 𝕜)))
      (fun k ↦ x ^ (k + 1)) (fun k ↦ ‖x‖ ^ (k + 1)) h1
      fun k ↦ norm_pow_le' x (Nat.succ_pos k)
  exact (summable_nat_add_iff 1).mp h2

private lemma isOpenEmbedding_val_GL (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Topology.IsOpenEmbedding
      (Units.val : GL (Fin (n + 1)) 𝕜 → Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :=
  @Units.isOpenEmbedding_val (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    Matrix.linftyOpNormedRing (hasSummableGeomSeries_linfty n 𝕜)

section MatrixGroupEquiv

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private abbrev toMatrixMem {F : NatFlag 𝕜 E} {P : NormedPerturbationClass 𝕜 E} {n : ℕ+}
    (T : F.finiteGLSubgroup P n) : F.matrixSubmodule P n :=
  ⟨T.val.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 T.property⟩

private def matrixSubmoduleToMatrix (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (k : ℕ) :
    F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ ≃ₗ[𝕜] Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  (F.matrixSubmoduleEquiv P ⟨k + 1, Nat.succ_pos k⟩).trans
    (LinearMap.toMatrixAlgEquiv (adaptedBasis F k)).toLinearEquiv

private lemma matrixSubmoduleEquiv_mul (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) (K₁ K₂ : F.matrixSubmodule P n)
    (hmul : K₁.val * K₂.val ∈ F.matrixSubmodule P n) :
    F.matrixSubmoduleEquiv P n ⟨K₁.val * K₂.val, hmul⟩ =
      (F.matrixSubmoduleEquiv P n K₁) * (F.matrixSubmoduleEquiv P n K₂) := by
  ext x
  rw [F.matrixSubmoduleEquiv_apply, mul_apply_eq_comp, F.matrixSubmoduleEquiv_apply,
    F.matrixSubmoduleEquiv_apply, NormedPerturbationClass.Carrier.toCLM_mul,
    _root_.ContinuousLinearMap.comp_apply]

private lemma matrixSubmoduleToMatrix_mul (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (k : ℕ) (K₁ K₂ : F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩)
    (hmul : K₁.val * K₂.val ∈ F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩) :
    matrixSubmoduleToMatrix F P k ⟨K₁.val * K₂.val, hmul⟩ =
      matrixSubmoduleToMatrix F P k K₁ * matrixSubmoduleToMatrix F P k K₂ := by
  dsimp only [matrixSubmoduleToMatrix, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply]
  exact (congrArg (LinearMap.toMatrixAlgEquiv (adaptedBasis F k))
    (matrixSubmoduleEquiv_mul F P ⟨k + 1, Nat.succ_pos k⟩ K₁ K₂ hmul)).trans
    (map_mul (LinearMap.toMatrixAlgEquiv (adaptedBasis F k)) _ _)

private lemma mul_mem_matrixSubmodule (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) {K₁ K₂ : P.Carrier} (h₁ : K₁ ∈ F.matrixSubmodule P n)
    (h₂ : K₂ ∈ F.matrixSubmodule P n) :
    K₁ * K₂ ∈ F.matrixSubmodule P n := by
  rw [F.mem_matrixSubmodule_iff P n] at h₁ h₂ ⊢
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [NormedPerturbationClass.Carrier.toCLM_mul, _root_.ContinuousLinearMap.comp_apply]
    exact h₁.1 _ (h₂.1 x hx)
  · rw [NormedPerturbationClass.Carrier.toCLM_mul, _root_.ContinuousLinearMap.comp_apply,
      h₂.2 y hy, map_zero]

private lemma gl_add_mul_eq_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hAB : A * B = 1) : (A - 1) + (B - 1) + (A - 1) * (B - 1) = 0 := by
  calc (A - 1) + (B - 1) + (A - 1) * (B - 1)
      = A * B - 1 := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr hAB

private def finiteGLToMat (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  1 + matrixSubmoduleToMatrix F P k (toMatrixMem T)

private lemma finiteGLToMat_mul_inv (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (k : ℕ) (T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) :
    finiteGLToMat F P k T * finiteGLToMat F P k T⁻¹ = 1 := by
  dsimp only [finiteGLToMat]
  have hmul_carrier : T.val.toOffset + (T.val⁻¹).toOffset +
      T.val.toOffset * (T.val⁻¹).toOffset = 0 := by
    rw [← NormedPerturbationClass.FredholmGroup.toOffset_mul, mul_inv_cancel,
      NormedPerturbationClass.FredholmGroup.toOffset_one]
  have hprod : (toMatrixMem T).val * (toMatrixMem T⁻¹).val ∈
      F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ :=
    mul_mem_matrixSubmodule F P ⟨k +
        1, Nat.succ_pos k⟩ (toMatrixMem T).property (toMatrixMem T⁻¹).property
  have hsum : toMatrixMem T + toMatrixMem T⁻¹ +
      ⟨(toMatrixMem T).val * (toMatrixMem T⁻¹).val, hprod⟩ = 0 := by
    ext1
    exact hmul_carrier
  have hmat := congrArg (matrixSubmoduleToMatrix F P k) hsum
  rw [map_add, map_add, map_zero, matrixSubmoduleToMatrix_mul] at hmat
  have h1 : (1 + matrixSubmoduleToMatrix F P k (toMatrixMem T)) *
      (1 + matrixSubmoduleToMatrix F P k (toMatrixMem T⁻¹)) =
      1 + (matrixSubmoduleToMatrix F P k (toMatrixMem T) +
        matrixSubmoduleToMatrix F P k (toMatrixMem T⁻¹) +
        matrixSubmoduleToMatrix F P k (toMatrixMem T) *
          matrixSubmoduleToMatrix F P k (toMatrixMem T⁻¹)) := by
    noncomm_ring
  rw [h1, hmat, add_zero]

private lemma finiteGLToMat_inv_mul (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (k : ℕ) (T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) :
    finiteGLToMat F P k T⁻¹ * finiteGLToMat F P k T = 1 := by
  simpa only [inv_inv] using finiteGLToMat_mul_inv F P k T⁻¹

private def finiteGLToGL (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) : GL (Fin (k + 1)) 𝕜 :=
  ⟨finiteGLToMat F P k T, finiteGLToMat F P k T⁻¹,
    finiteGLToMat_mul_inv F P k T, finiteGLToMat_inv_mul F P k T⟩

private def glToCarrier (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (M : GL (Fin (k + 1)) 𝕜) : F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ :=
  (matrixSubmoduleToMatrix F P k).symm ((M : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) - 1)

private lemma glToCarrier_add_mul (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (M : GL (Fin (k + 1)) 𝕜) :
    (glToCarrier F P k M).val + (glToCarrier F P k M⁻¹).val +
      (glToCarrier F P k M).val * (glToCarrier F P k M⁻¹).val = 0 := by
  let A : F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ := glToCarrier F P k M
  let B : F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ := glToCarrier F P k M⁻¹
  have hmul_mat :
      ((M : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) - 1) +
        ((M⁻¹ : GL (Fin (k + 1)) 𝕜) - 1) +
        ((M : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) - 1) *
          ((M⁻¹ : GL (Fin (k + 1)) 𝕜) - 1) = 0 :=
    gl_add_mul_eq_zero M.mul_inv
  have hprod : A.val * B.val ∈ F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ :=
    mul_mem_matrixSubmodule F P ⟨k + 1, Nat.succ_pos k⟩ A.property B.property
  have hAB : matrixSubmoduleToMatrix F P k ⟨A.val * B.val, hprod⟩ =
      ((M : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) - 1) *
        ((M⁻¹ : GL (Fin (k + 1)) 𝕜) - 1) := by
    rw [matrixSubmoduleToMatrix_mul]
    simp only [A, B, glToCarrier, LinearEquiv.apply_symm_apply]
  have htot : matrixSubmoduleToMatrix F P k (A + B + ⟨A.val * B.val, hprod⟩) = 0 := by
    rw [map_add, map_add, hAB]
    simp only [A, B, glToCarrier, LinearEquiv.apply_symm_apply]
    exact hmul_mat
  have hzero : A + B + ⟨A.val * B.val, hprod⟩ = 0 := (matrixSubmoduleToMatrix F P k).injective (by
    rw [htot, map_zero])
  exact congrArg (fun x : F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ ↦ x.val) hzero

private def glToFiniteGL (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (M : GL (Fin (k + 1)) 𝕜) : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩ :=
  let K := glToCarrier F P k M
  let Kinv := glToCarrier F P k M⁻¹
  have h1 : (1 + K.val.toCLM) * (1 + Kinv.val.toCLM) = 1 := by
    have hclm := congrArg NormedPerturbationClass.Carrier.toCLM (glToCarrier_add_mul F P k M)
    rw [NormedPerturbationClass.Carrier.toCLM_add, NormedPerturbationClass.Carrier.toCLM_add,
      NormedPerturbationClass.Carrier.toCLM_mul, NormedPerturbationClass.Carrier.toCLM_zero,
      ← _root_.ContinuousLinearMap.mul_def] at hclm
    calc (1 + K.val.toCLM) * (1 + Kinv.val.toCLM)
        = 1 + (K.val.toCLM + Kinv.val.toCLM + K.val.toCLM * Kinv.val.toCLM) := by noncomm_ring
      _ = 1 + 0 := congrArg (fun x ↦ 1 + x) hclm
      _ = 1 := add_zero 1
  have h2 : (1 + Kinv.val.toCLM) * (1 + K.val.toCLM) = 1 := by
    have hinv := glToCarrier_add_mul F P k M⁻¹
    rw [inv_inv] at hinv
    have hclm := congrArg NormedPerturbationClass.Carrier.toCLM hinv
    rw [NormedPerturbationClass.Carrier.toCLM_add, NormedPerturbationClass.Carrier.toCLM_add,
      NormedPerturbationClass.Carrier.toCLM_mul, NormedPerturbationClass.Carrier.toCLM_zero,
      ← _root_.ContinuousLinearMap.mul_def] at hclm
    calc (1 + Kinv.val.toCLM) * (1 + K.val.toCLM)
        = 1 + (Kinv.val.toCLM + K.val.toCLM + Kinv.val.toCLM * K.val.toCLM) := by noncomm_ring
      _ = 1 + 0 := congrArg (fun x ↦ 1 + x) hclm
      _ = 1 := add_zero 1
  let u : (E →L[𝕜] E)ˣ := ⟨1 + K.val.toCLM, 1 + Kinv.val.toCLM, h1, h2⟩
  let T : P.FredholmGroup := ⟨u, by
    change (1 + K.val.toCLM) - 1 ∈ P.toSubmodule
    rw [add_sub_cancel_left]
    exact K.val.mem⟩
  ⟨T, (F.mem_finiteGLSubgroup_iff P ⟨k + 1, Nat.succ_pos k⟩).2 (by
    have hEq : T.toOffset = K.val := by
      apply NormedPerturbationClass.Carrier.ext
      rw [NormedPerturbationClass.FredholmGroup.toCLM_toOffset]
      change (1 + K.val.toCLM) - 1 = K.val.toCLM
      exact add_sub_cancel_left 1 K.val.toCLM
    rw [hEq]
    exact K.property)⟩

private lemma continuous_toOffset_fredholmGroup (P : NormedPerturbationClass 𝕜 E) :
    Continuous (NormedPerturbationClass.FredholmGroup.toOffset (P := P)) :=
  continuous_induced_dom

/-- Topological group isomorphism between the `(k + 1)`-st finite-dimensional subgroup
`F.finiteGLSubgroup P ⟨k + 1, _⟩` and `GL (Fin (k + 1)) 𝕜` via the adapted basis. -/
def finiteGLSubgroupHomeomorphGL (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ) :
    F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩ ≃ₜ* GL (Fin (k + 1)) 𝕜 where
  toFun := finiteGLToGL F P k
  invFun := glToFiniteGL F P k
  left_inv T := by
    apply Subtype.ext
    apply NormedPerturbationClass.FredholmGroup.toOffset_injective
    apply NormedPerturbationClass.Carrier.ext
    rw [NormedPerturbationClass.FredholmGroup.toCLM_toOffset]
    change (1 + (glToCarrier F P k (finiteGLToGL F P k T)).val.toCLM) - 1 = T.val.toOffset.toCLM
    rw [add_sub_cancel_left]
    have hcar : glToCarrier F P k (finiteGLToGL F P k T) = toMatrixMem T := by
      dsimp only [glToCarrier, finiteGLToGL, finiteGLToMat]
      rw [add_sub_cancel_left, LinearEquiv.symm_apply_apply]
    rw [hcar]
  right_inv M := by
    apply Units.ext
    dsimp only [finiteGLToGL, finiteGLToMat, glToFiniteGL]
    have hto : (glToFiniteGL F P k M).val.toOffset = (glToCarrier F P k M).val := by
      apply NormedPerturbationClass.Carrier.ext
      rw [NormedPerturbationClass.FredholmGroup.toCLM_toOffset]
      change (1 + (glToCarrier F P k M).val.toCLM) - 1 = (glToCarrier F P k M).val.toCLM
      exact add_sub_cancel_left 1 _
    have hsub : toMatrixMem (glToFiniteGL F P k M) = glToCarrier F P k M :=
      Subtype.ext hto
    change 1 + matrixSubmoduleToMatrix F P k (toMatrixMem (glToFiniteGL F P k M)) =
      (M : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)
    rw [hsub]
    dsimp only [glToCarrier]
    rw [LinearEquiv.apply_symm_apply, add_sub_cancel]
  map_mul' S T := by
    apply Units.ext
    rw [Units.val_mul]
    dsimp only [finiteGLToGL, finiteGLToMat]
    have hmul_carrier : (S * T).val.toOffset =
        S.val.toOffset + T.val.toOffset + S.val.toOffset * T.val.toOffset :=
      NormedPerturbationClass.FredholmGroup.toOffset_mul S.val T.val
    have hprod : (toMatrixMem S).val * (toMatrixMem T).val ∈
        F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩ :=
      mul_mem_matrixSubmodule F P ⟨k +
          1, Nat.succ_pos k⟩ (toMatrixMem S).property (toMatrixMem T).property
    have hsub : toMatrixMem (S * T) =
        toMatrixMem S + toMatrixMem T + ⟨(toMatrixMem S).val * (toMatrixMem T).val, hprod⟩ := by
      ext1
      exact hmul_carrier
    rw [hsub, map_add, map_add, matrixSubmoduleToMatrix_mul]
    change 1 + _ = (1 + _) * (1 + _)
    noncomm_ring
  continuous_toFun := by
    rw [(isOpenEmbedding_val_GL k 𝕜).isInducing.continuous_iff]
    have _ : FiniteDimensional 𝕜 (F.matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩) :=
      F.finiteDimensional_matrixSubmodule P ⟨k + 1, Nat.succ_pos k⟩
    have hlin : Continuous (matrixSubmoduleToMatrix F P k).toLinearMap :=
      LinearMap.continuous_of_finiteDimensional _
    have hsub : Continuous (fun T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩ ↦
        toMatrixMem T) :=
      ((continuous_toOffset_fredholmGroup P).comp continuous_subtypeVal).subtype_mk _
    exact continuous_const.add (hlin.comp hsub)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_induced_rng]
    have _ : FiniteDimensional 𝕜 (Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) :=
      Module.Finite.matrix
    have hlin : Continuous (matrixSubmoduleToMatrix F P k).symm.toLinearMap :=
      LinearMap.continuous_of_finiteDimensional _
    let f : GL (Fin (k + 1)) 𝕜 → P.Carrier := fun M ↦
      ((matrixSubmoduleToMatrix F P k).symm ((M : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) - 1)).val
    have hf : Continuous f :=
      continuous_subtypeVal.comp (hlin.comp (Units.continuous_val.sub continuous_const))
    refine hf.congr fun M ↦ ?_
    apply NormedPerturbationClass.Carrier.ext
    rw [Function.comp_apply, NormedPerturbationClass.FredholmGroup.toCLM_toOffset]
    change (glToCarrier F P k M).val.toCLM = (1 + (glToCarrier F P k M).val.toCLM) - 1
    exact (add_sub_cancel_left 1 _).symm

/-- Matrix formula for `finiteGLSubgroupHomeomorphGL`: `T` maps to `I + (T - I)|_{E_{k+1}}`
expressed in the `k`-th adapted basis `adaptedBasis F k`. -/
theorem finiteGLSubgroupHomeomorphGL_apply (F : NatFlag 𝕜 E)
    (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) :
    (finiteGLSubgroupHomeomorphGL F P k T : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) =
      LinearMap.toMatrixAlgEquiv (adaptedBasis F k)
        (1 + F.matrixSubmoduleEquiv P ⟨k + 1, Nat.succ_pos k⟩
          ⟨T.val.toOffset, (F.mem_finiteGLSubgroup_iff P ⟨k +
              1, Nat.succ_pos k⟩).1 T.property⟩) := by
  change 1 + LinearMap.toMatrixAlgEquiv (adaptedBasis F k)
    (F.matrixSubmoduleEquiv P ⟨k + 1, Nat.succ_pos k⟩ (toMatrixMem T)) = _
  rw [← map_one (LinearMap.toMatrixAlgEquiv (adaptedBasis F k)), ← map_add]

/-- Entrywise matrix formula for `finiteGLSubgroupHomeomorphGL` in the `k`-th adapted basis
`adaptedBasis F k`. -/
theorem finiteGLSubgroupHomeomorphGL_apply_entry (F : NatFlag 𝕜 E)
    (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) (i j : Fin (k + 1)) :
    (finiteGLSubgroupHomeomorphGL F P k T : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) i j =
      (adaptedBasis F k).repr
        ((1 + F.matrixSubmoduleEquiv P ⟨k + 1, Nat.succ_pos k⟩
          ⟨T.val.toOffset, (F.mem_finiteGLSubgroup_iff P ⟨k + 1, Nat.succ_pos k⟩).1 T.property⟩)
          (adaptedBasis F k j)) i := by
  rw [finiteGLSubgroupHomeomorphGL_apply F P k T]
  exact LinearMap.toMatrixAlgEquiv_apply _ _ i j

private lemma one_add_matrixSubmoduleEquiv_coe (F : NatFlag 𝕜 E)
    (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) (T : F.finiteGLSubgroup P n)
    (x : F.subspace n) :
    (((1 + F.matrixSubmoduleEquiv P n (toMatrixMem T)) x : F.subspace n) : E) =
      (T.val.toUnit : E →L[𝕜] E) x.val := by
  change (x.val : E) + (F.matrixSubmoduleEquiv P n (toMatrixMem T) x : E) = _
  rw [F.matrixSubmoduleEquiv_apply, NormedPerturbationClass.FredholmGroup.toCLM_toOffset]
  simp only [sub_apply, one_apply_eq_self]
  abel

/-- Passing from `GL(k + 1)` to `GL(k + 2)` intertwines `finiteGLSubgroupHomeomorphGL` with
single-step matrix stabilization `TauCeti.stabilizeGL`. -/
theorem finiteGLSubgroupHomeomorphGL_inclusion (F : NatFlag 𝕜 E)
    (P : NormedPerturbationClass 𝕜 E) (k : ℕ)
    (T : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) :
    finiteGLSubgroupHomeomorphGL F P (k + 1)
        (Subgroup.inclusion (F.finiteGLSubgroup_mono P ⟨k + 1, Nat.succ_pos k⟩) T) =
      TauCeti.stabilizeGL 𝕜 (Nat.le_succ (k + 1))
        (finiteGLSubgroupHomeomorphGL F P k T) := by
  apply Units.ext
  ext i j
  let T' : F.finiteGLSubgroup P ⟨k + 2, Nat.succ_pos (k + 1)⟩ :=
    ⟨(Subgroup.inclusion (F.finiteGLSubgroup_mono P ⟨k + 1, Nat.succ_pos k⟩) T).val,
      (F.finiteGLSubgroup_mono P ⟨k + 1, Nat.succ_pos k⟩) T.property⟩
  have hL :
      (finiteGLSubgroupHomeomorphGL F P (k + 1)
        (Subgroup.inclusion (F.finiteGLSubgroup_mono P ⟨k + 1, Nat.succ_pos k⟩) T) :
        Matrix (Fin (k + 2)) (Fin (k + 2)) 𝕜) i j =
        (adaptedBasis F (k + 1)).repr
          ((1 + F.matrixSubmoduleEquiv P ⟨k + 2, Nat.succ_pos (k + 1)⟩ (toMatrixMem T'))
            (adaptedBasis F (k + 1) j)) i :=
    finiteGLSubgroupHomeomorphGL_apply_entry F P (k + 1) T' i j
  have hR :
      (TauCeti.stabilizeGL 𝕜 (Nat.le_succ (k + 1))
        (finiteGLSubgroupHomeomorphGL F P k T) : Matrix (Fin (k + 2)) (Fin (k + 2)) 𝕜) i j =
        if hij : (i : ℕ) < k + 1 ∧ (j : ℕ) < k + 1 then
          (finiteGLSubgroupHomeomorphGL F P k T : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)
            ⟨i, hij.1⟩ ⟨j, hij.2⟩
        else (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) 𝕜) i j :=
    TauCeti.coe_stabilizeGL_apply (Nat.le_succ (k + 1)) _ i j
  rw [hL, hR]
  have hTchar := (F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl P ⟨k +
      1, Nat.succ_pos k⟩).1 T.property
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have heq : (1 + F.matrixSubmoduleEquiv P ⟨k + 2, Nat.succ_pos (k + 1)⟩ (toMatrixMem T'))
        (adaptedBasis F (k + 1) (Fin.last (k + 1))) =
        adaptedBasis F (k + 1) (Fin.last (k + 1)) := by
      apply Subtype.ext
      refine (one_add_matrixSubmoduleEquiv_coe F P (Nat.succPNat (k + 1)) T' _).trans ?_
      rw [adaptedBasis_apply F, Fin.val_last]
      exact hTchar.2 _ (adaptedSeq_succ_mem_compl F k)
    rw [heq, (adaptedBasis F (k + 1)).repr_self, Finsupp.single_apply]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hf : ¬ ((Fin.last (k + 1) : ℕ) < k + 1 ∧ (Fin.last (k + 1) : ℕ) < k + 1) := by
        simp
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hf), Matrix.one_apply_eq,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hf : ¬ ((i'.castSucc : ℕ) < k + 1 ∧ (Fin.last (k + 1) : ℕ) < k + 1) := by
        simp
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hf)]
      simp [Fin.castSucc_ne_last]
  · let y : F.subspace ⟨k + 1, Nat.succ_pos k⟩ :=
      (1 + F.matrixSubmoduleEquiv P ⟨k + 1, Nat.succ_pos k⟩ (toMatrixMem T))
        (adaptedBasis F k j')
    let c : Fin (k + 1) → 𝕜 := fun r ↦ (adaptedBasis F k).repr y r
    have hy_sum : (y : E) = ∑ r : Fin (k + 1), c r • adaptedSeq F r.val := by
      have hy0 := congrArg Subtype.val ((adaptedBasis F k).sum_repr y)
      rw [Submodule.coe_sum] at hy0
      refine hy0.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [SetLike.val_smul, adaptedBasis_apply F]
    let w : F.subspace ⟨k + 2, Nat.succ_pos (k + 1)⟩ :=
      ∑ r : Fin (k + 1), c r • adaptedBasis F (k + 1) r.castSucc
    have hw : (1 + F.matrixSubmoduleEquiv P ⟨k + 2, Nat.succ_pos (k + 1)⟩ (toMatrixMem T'))
        (adaptedBasis F (k + 1) j'.castSucc) = w := by
      apply Subtype.ext
      refine (one_add_matrixSubmoduleEquiv_coe F P (Nat.succPNat (k + 1)) T' _).trans ?_
      rw [adaptedBasis_apply F, Fin.val_castSucc]
      have hy_val : (y : E) = (T.val.toUnit : E →L[𝕜] E) (adaptedSeq F j'.val) :=
        (one_add_matrixSubmoduleEquiv_coe F P (Nat.succPNat k) T _).trans
          (congrArg (fun v : E ↦ (T.val.toUnit : E →L[𝕜] E) v) (adaptedBasis_apply F k j'))
      have hw_val : (w : E) = ∑ r : Fin (k + 1), c r • adaptedSeq F r.val := by
        dsimp only [w]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [SetLike.val_smul, adaptedBasis_apply F, Fin.val_castSucc]
      change (T.val.toUnit : E →L[𝕜] E) (adaptedSeq F j'.val) = (w : E)
      rw [← hy_val, hy_sum, hw_val]
    rw [hw]
    dsimp only [w]
    have hsum_apply :
        ∀ (s : Finset (Fin (k + 1))) (f : Fin (k + 1) → Fin (k + 2) →₀ 𝕜),
          (∑ r ∈ s, f r) i = ∑ r ∈ s, f r i := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp only [Finset.sum_cons, add_apply, ih]
    rw [map_sum, hsum_apply]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      (adaptedBasis F (k + 1)).repr_self, Finsupp.single_apply]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hf : ¬ ((Fin.last (k + 1) : ℕ) < k + 1 ∧ (j'.castSucc : ℕ) < k + 1) := by
        simp
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hf)]
      simp [fun x : Fin (k + 1) ↦ (Fin.castSucc_ne_last x).symm]
    · have ht : (i'.castSucc : ℕ) < k + 1 ∧ (j'.castSucc : ℕ) < k + 1 :=
        ⟨i'.isLt, j'.isLt⟩
      rw [Finset.sum_eq_single i']
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        split_ifs
        change c i' = _
        dsimp only [c, y]
        exact (finiteGLSubgroupHomeomorphGL_apply_entry F P k T i' j').symm
      · intro r _ hri
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.castSucc_injective (k + 1) h.symm) hri),
          mul_zero]
      · intro hi'
        exact absurd (Finset.mem_univ i') hi'

end MatrixGroupEquiv

section CWTypeAndCompact

universe u v u₁ u₂

private lemma cwType_ulift {X : Type u} [TopologicalSpace X] [hCW : TauCeti.CWType X] :
    TauCeti.CWType (ULift.{v, u} X) := by
  obtain ⟨Y, _, _, C, _, ⟨e⟩⟩ := hCW.exists_homotopyEquiv
  let C' : Set (ULift.{v, u} Y) := ULift.down ⁻¹' C
  let hMap (n : ℕ) (i : ULift.{v, u} (Topology.CWComplex.cell C n)) :
      PartialEquiv (Fin n → ℝ) (ULift.{v, u} Y) :=
    (Topology.CWComplex.map n i.down).trans (Homeomorph.ulift.{v, u}.symm.toPartialEquiv)
  have hMap_apply (n : ℕ) (i : ULift.{v, u} (Topology.CWComplex.cell C n)) (x : Fin n → ℝ) :
      hMap n i x = ULift.up (Topology.CWComplex.map n i.down x) := rfl
  have hMap_image (n : ℕ) (i : ULift.{v, u} (Topology.CWComplex.cell C n)) (s : Set (Fin n → ℝ)) :
      hMap n i '' s = ULift.up '' (Topology.CWComplex.map n i.down '' s) := by
    ext ⟨y⟩
    simp [hMap_apply]
  have hCW' : Topology.CWComplex C' :=
    { cell := fun n ↦ ULift.{v, u} (Topology.CWComplex.cell C n)
      map := hMap
      source_eq := fun n i ↦ by
        dsimp only [hMap]
        rw [PartialEquiv.trans_source, Topology.CWComplex.source_eq]
        simp
      continuousOn := fun n i ↦
        continuous_uliftUp.comp_continuousOn (Topology.CWComplex.continuousOn n i.down)
      continuousOn_symm := fun n i ↦ by
        dsimp only [hMap]
        refine (Topology.CWComplex.continuousOn_symm n i.down).comp
          continuous_uliftDown.continuousOn fun x hx ↦ ?_
        exact hx.2
      pairwiseDisjoint' := by
        rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
        rcases i with ⟨i⟩
        rcases j with ⟨j⟩
        have hne' : (⟨n, i⟩ : Σ n, Topology.CWComplex.cell C n) ≠ ⟨m, j⟩ := by
          intro h
          apply hne
          cases h
          rfl
        have hdisj := Topology.RelCWComplex.disjoint_openCell_of_ne (C := C) hne'
        change Disjoint (hMap n ⟨i⟩ '' Metric.ball 0 1) (hMap m ⟨j⟩ '' Metric.ball 0 1)
        rw [hMap_image, hMap_image, Set.disjoint_left]
        rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
        rw [← ULift.up_injective heq] at hy₁
        exact Set.disjoint_left.1 hdisj hy₁ hy₂
      mapsTo' := fun n i ↦ by
        obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo (C := C) n i.down
        classical
        refine ⟨fun m ↦ (I m).image ULift.up, fun x hx ↦ ?_⟩
        have hx' := hI hx
        simp only [mem_iUnion, exists_prop] at hx' ⊢
        obtain ⟨m, hm, j, hj, hjx⟩ := hx'
        refine ⟨m, hm, ULift.up j, Finset.mem_image_of_mem _ hj, ?_⟩
        rw [hMap_image]
        exact mem_image_of_mem _ hjx
      closed' := fun A' hAC' hcl ↦ by
        let A : Set Y := ULift.up ⁻¹' A'
        have hAC : A ⊆ C := fun y hy ↦ hAC' hy
        have hA_closed : IsClosed A := by
          refine (Topology.CWComplex.closed C A hAC).2 fun n j ↦ ?_
          have hpre : A ∩ Topology.RelCWComplex.closedCell (C := C) n j =
              ULift.up ⁻¹' (A' ∩ hMap n ⟨j⟩ '' Metric.closedBall 0 1) := by
            ext y
            rw [mem_inter_iff, mem_preimage, mem_preimage, mem_inter_iff, hMap_image]
            refine and_congr Iff.rfl ?_
            exact ⟨fun h ↦ mem_image_of_mem _ h, fun ⟨z, hz, heq⟩ ↦ by
              have : z = y := congrArg ULift.down heq
              subst this; exact hz⟩
          rw [hpre]
          exact (hcl n ⟨j⟩).preimage continuous_uliftUp
        have hA'_eq : A' = ULift.down ⁻¹' A := by
          ext ⟨y⟩
          rfl
        rw [hA'_eq]
        exact hA_closed.preimage continuous_uliftDown
      union' := by
        ext ⟨y⟩
        simp only [mem_iUnion, mem_preimage, C']
        constructor
        · rintro ⟨n, i, x, hx, heq⟩
          have heq' : Topology.CWComplex.map n i.down x = y := congrArg ULift.down heq
          rw [← Topology.CWComplex.union (C := C)]
          exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i.down, x, hx, heq'⟩⟩
        · intro hy
          rw [← Topology.CWComplex.union (C := C)] at hy
          obtain ⟨n, hn⟩ := mem_iUnion.1 hy
          obtain ⟨j, x, hx, heq⟩ := mem_iUnion.1 hn
          exact ⟨n, ⟨j⟩, x, hx, congrArg ULift.up heq⟩ }
  let toFun : C(ULift.{v, u} X, C') :=
    ⟨fun x ↦ ⟨⟨(e x.down).val⟩, (e x.down).property⟩,
      continuous_uliftUp.comp (continuous_subtypeVal.comp (e.continuous.comp continuous_uliftDown))
        |>.subtype_mk _⟩
  let invFun : C(C', ULift.{v, u} X) :=
    ⟨fun y ↦ ⟨e.symm ⟨y.val.down, y.property⟩⟩,
      continuous_uliftUp.comp (e.invFun.continuous.comp
        ((continuous_uliftDown.comp continuous_subtypeVal).subtype_mk _))⟩
  have hleft : (invFun.comp toFun).Homotopic (ContinuousMap.id (ULift.{v, u} X)) := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{ toFun := fun p ↦ ⟨H (p.1, p.2.down)⟩
             continuous_toFun := continuous_uliftUp.comp (H.continuous.comp
               (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
             map_zero_left := fun x ↦ congrArg ULift.up (H.map_zero_left x.down)
             map_one_left := fun x ↦ congrArg ULift.up (H.map_one_left x.down) }⟩
  have hright : (toFun.comp invFun).Homotopic (ContinuousMap.id C') := by
    obtain ⟨H⟩ := e.right_inv
    exact ⟨{ toFun := fun p ↦ ⟨⟨(H (p.1, ⟨p.2.val.down, p.2.property⟩)).val⟩,
               (H (p.1, ⟨p.2.val.down, p.2.property⟩)).property⟩
             continuous_toFun := continuous_uliftUp.comp (continuous_subtypeVal.comp
               (H.continuous.comp (continuous_fst.prodMk
                 ((continuous_uliftDown.comp continuous_subtypeVal).comp continuous_snd
                   |>.subtype_mk _))))
               |>.subtype_mk _
             map_zero_left := fun y ↦ Subtype.ext (congrArg ULift.up
               (congrArg Subtype.val (H.map_zero_left ⟨y.val.down, y.property⟩)))
             map_one_left := fun y ↦ Subtype.ext (congrArg ULift.up
               (congrArg Subtype.val (H.map_one_left ⟨y.val.down, y.property⟩))) }⟩
  let e' : ULift.{v, u} X ≃ₕ C' :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright }
  exact ContinuousMap.HomotopyEquiv.cwType (h := @TauCeti.CWType.of_cwComplex _ _ _ C' hCW') e'

private def glMapHomeomorph {𝕜 : Type u₁} [RCLike 𝕜] {𝕜' : Type u₂} [RCLike 𝕜']
    (k : ℕ) (e : 𝕜 ≃+* 𝕜') (he : Continuous e) (he' : Continuous e.symm) :
    GL (Fin (k + 1)) 𝕜 ≃ₜ GL (Fin (k + 1)) 𝕜' where
  toEquiv := (Matrix.GeneralLinearGroup.mapEquiv (Fin (k + 1)) e).toEquiv
  continuous_toFun := by
    rw [(isOpenEmbedding_val_GL k 𝕜').isInducing.continuous_iff]
    have hval :
        Continuous (Units.val : GL (Fin (k + 1)) 𝕜 → Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) :=
      Units.continuous_val
    refine continuous_matrix fun i j ↦ ?_
    exact he.comp ((continuous_apply j).comp ((continuous_apply i).comp hval))
  continuous_invFun := by
    rw [(isOpenEmbedding_val_GL k 𝕜).isInducing.continuous_iff]
    have hval :
        Continuous (Units.val : GL (Fin (k + 1)) 𝕜' → Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜') :=
      Units.continuous_val
    refine continuous_matrix fun i j ↦ ?_
    exact he'.comp ((continuous_apply j).comp ((continuous_apply i).comp hval))

private lemma cwType_stage_of_homeo {𝕜 : Type u₁} [RCLike 𝕜] {X : Type u₂} [TopologicalSpace X]
    (k : ℕ) (eX : X ≃ₜ GL (Fin (k + 1)) 𝕜) :
    TauCeti.CWType X := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have him (z : 𝕜) : RCLike.im z = 0 := by
      rw [← RCLike.I_im z, hI, map_zero, mul_zero]
    let e𝕜 : 𝕜 ≃+* ℝ :=
      { toFun := RCLike.re
        invFun := RCLike.ofReal
        left_inv := fun z ↦ by
          have h := RCLike.re_add_im z
          rw [hI, mul_zero, add_zero] at h
          exact h
        right_inv := RCLike.ofReal_re
        map_mul' := fun z w ↦ by
          rw [RCLike.mul_re, him z, him w, mul_zero, sub_zero]
        map_add' := fun z w ↦ map_add RCLike.re z w }
    let eGL : GL (Fin (k + 1)) 𝕜 ≃ₜ GL (Fin (k + 1)) ℝ :=
      glMapHomeomorph k e𝕜 RCLike.continuous_re RCLike.continuous_ofReal
    let _ : TauCeti.CWType (GL (Fin (k + 1)) ℝ) :=
      PaperLib.Matrix.GeneralLinearGroup.cwType (k + 1) ℝ
    let _ : TauCeti.CWType (ULift.{u₂, 0} (GL (Fin (k + 1)) ℝ)) := cwType_ulift.{0, u₂}
    let e : X ≃ₜ ULift.{u₂, 0} (GL (Fin (k + 1)) ℝ) :=
      (eX.trans eGL).trans Homeomorph.ulift.{u₂, 0}.symm
    exact e.cwType
  · have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
    let e𝕜 : 𝕜 ≃+* ℂ :=
      { toFun := fun z ↦ ⟨RCLike.re z, RCLike.im z⟩
        invFun := fun z ↦ (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I
        left_inv := fun z ↦ RCLike.re_add_im z
        right_inv := fun z ↦ by
          apply Complex.ext
          · simp only [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_im,
              RCLike.I_re, mul_zero, zero_mul, sub_zero, add_zero]
          · simp only [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re,
              himI, mul_one, zero_mul, add_zero, zero_add]
        map_mul' := fun z w ↦ by
          apply Complex.ext
          · simp only [RCLike.mul_re, Complex.mul_re]
          · simp only [RCLike.mul_im, Complex.mul_im]
        map_add' := fun z w ↦ by
          apply Complex.ext
          · simp only [map_add, Complex.add_re]
          · simp only [map_add, Complex.add_im] }
    have he1 : Continuous e𝕜 := by
      have heq : (e𝕜 : 𝕜 → ℂ) =
          fun z ↦ (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I := by
        funext z
        apply Complex.ext <;> simp [e𝕜]
      rw [heq]
      exact (Complex.continuous_ofReal.comp RCLike.continuous_re).add
        ((Complex.continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)
    have he2 : Continuous e𝕜.symm :=
      (RCLike.continuous_ofReal.comp Complex.continuous_re).add
        ((RCLike.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
    let eGL : GL (Fin (k + 1)) 𝕜 ≃ₜ GL (Fin (k + 1)) ℂ :=
      glMapHomeomorph k e𝕜 he1 he2
    let _ : TauCeti.CWType (GL (Fin (k + 1)) ℂ) :=
      PaperLib.Matrix.GeneralLinearGroup.cwType (k + 1) ℂ
    let _ : TauCeti.CWType (ULift.{u₂, 0} (GL (Fin (k + 1)) ℂ)) := cwType_ulift.{0, u₂}
    let e : X ≃ₜ ULift.{u₂, 0} (GL (Fin (k + 1)) ℂ) :=
      (eX.trans eGL).trans Homeomorph.ulift.{u₂, 0}.symm
    exact e.cwType

section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private abbrev finiteGLSteps (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) :
    ℕ+ → Set P.FredholmGroup :=
  fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)

private def finiteGLStage (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ) :
    Set (F.finiteGLInf P) :=
  Set.range (Topology.InductiveLimitUnion.ofStep (finiteGLSteps F P) (Nat.succPNat k))

private lemma monotone_finiteGLStage (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) :
    Monotone (finiteGLStage F P) := by
  intro m n hmn z hz
  obtain ⟨x, rfl⟩ := hz
  have hx : x.val ∈ F.finiteGLSubgroup P (Nat.succPNat n) :=
    F.finiteGLSubgroup_mono_of_le P (Nat.succPNat_mono hmn) x.property
  refine ⟨⟨x.val, hx⟩, ?_⟩
  exact Topology.InductiveLimitUnion.ext
    ((Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) (Nat.succPNat n)
      ⟨x.val, hx⟩).trans
      (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) (Nat.succPNat m) x).symm)

private lemma iUnion_finiteGLStage (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) :
    ⋃ k : ℕ, finiteGLStage F P k = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 z.mem
  let m : ℕ+ := Nat.succPNat ((n : ℕ) - 1)
  have hpn : m = n :=
    PNat.eq (by change (n : ℕ) - 1 + 1 = (n : ℕ); have hpos := n.pos; omega)
  have hmem : z.val ∈ finiteGLSteps F P m := by
    rw [hpn]
    exact hn
  refine ⟨(n : ℕ) - 1, ⟨⟨z.val, hmem⟩, ?_⟩⟩
  exact Topology.InductiveLimitUnion.ext
    (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) m ⟨z.val, hmem⟩)

private lemma isCoherentWith_finiteGLStage (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) :
    Topology.IsCoherentWith (Set.range (finiteGLStage F P)) := by
  refine Topology.IsCoherentWith.mk fun U hU ↦ ?_
  rw [Topology.InductiveLimitUnion.isOpen_iff]
  intro n
  let m : ℕ+ := Nat.succPNat ((n : ℕ) - 1)
  have hpn : m = n :=
    PNat.eq (by change (n : ℕ) - 1 + 1 = (n : ℕ); have hpos := n.pos; omega)
  have hUn := hU _ ⟨(n : ℕ) - 1, rfl⟩
  let g : finiteGLSteps F P n → finiteGLStage F P ((n : ℕ) - 1) := fun x ↦
    ⟨Topology.InductiveLimitUnion.ofStep (finiteGLSteps F P) n x, by
      have hx : x.val ∈ finiteGLSteps F P m := by
        rw [hpn]
        exact x.property
      refine ⟨⟨x.val, hx⟩, ?_⟩
      exact Topology.InductiveLimitUnion.ext
        ((Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) m ⟨x.val, hx⟩).trans
          (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) n x).symm)⟩
  have hg : Continuous g :=
    (Topology.InductiveLimitUnion.continuous_ofStep (finiteGLSteps F P) n).subtype_mk _
  have hpre : Topology.InductiveLimitUnion.ofStep (finiteGLSteps F P) n ⁻¹' U =
      g ⁻¹' (Subtype.val ⁻¹' U) := rfl
  rw [hpre]
  exact hUn.preimage hg

private lemma isEmbedding_ofStep {X : Type*} [TopologicalSpace X] (S : ℕ+ → Set X) (n : ℕ+) :
    Topology.IsEmbedding (Topology.InductiveLimitUnion.ofStep S n) := by
  have hcomp : Topology.InductiveLimitUnion.val ∘ Topology.InductiveLimitUnion.ofStep S n =
      (Subtype.val : S n → X) := by
    funext x
    exact Topology.InductiveLimitUnion.ofStep_val n x
  refine .of_comp (Topology.InductiveLimitUnion.continuous_ofStep S n)
    (Topology.InductiveLimitUnion.continuous_val S) ?_
  rw [hcomp]
  exact Topology.IsEmbedding.subtypeVal

private def stepHomeoStage (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ) :
    F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩ ≃ₜ finiteGLStage F P k :=
  (isEmbedding_ofStep (finiteGLSteps F P) (Nat.succPNat k)).toHomeomorph

private lemma stepHomeoStage_inclusion (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (k : ℕ) (x : F.finiteGLSubgroup P ⟨k + 1, Nat.succ_pos k⟩) :
    Set.inclusion ((monotone_finiteGLStage F P) k.le_succ) (stepHomeoStage F P k x) =
      stepHomeoStage F P (k + 1)
        (Subgroup.inclusion (F.finiteGLSubgroup_mono P ⟨k + 1, Nat.succ_pos k⟩) x) := by
  apply Subtype.ext
  apply Topology.InductiveLimitUnion.ext
  let x' : F.finiteGLSubgroup P (Nat.succPNat (k + 1)) :=
    ⟨x.val, F.finiteGLSubgroup_mono P ⟨k + 1, Nat.succ_pos k⟩ x.property⟩
  exact (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) (Nat.succPNat k) x).trans
    (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) (Nat.succPNat (k + 1))
      x').symm

private def stageHomeomorphGL (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (k : ℕ) :
    finiteGLStage F P k ≃ₜ GL (Fin (k + 1)) 𝕜 :=
  (stepHomeoStage F P k).symm.trans (finiteGLSubgroupHomeomorphGL F P k).toHomeomorph

private lemma stageHomeomorphGL_inclusion (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (k : ℕ) (z : finiteGLStage F P k) :
    stageHomeomorphGL F P (k + 1)
        (Set.inclusion ((monotone_finiteGLStage F P) k.le_succ) z) =
      TauCeti.stabilizeGL 𝕜 (Nat.le_succ (k + 1)) (stageHomeomorphGL F P k z) := by
  obtain ⟨x, rfl⟩ := (stepHomeoStage F P k).surjective z
  rw [stepHomeoStage_inclusion]
  dsimp only [stageHomeomorphGL, Homeomorph.trans_apply]
  let x' : F.finiteGLSubgroup P ⟨k + 2, Nat.succ_pos (k + 1)⟩ :=
    ⟨x.val, F.finiteGLSubgroup_mono P ⟨k + 1, Nat.succ_pos k⟩ x.property⟩
  have h1 : (stepHomeoStage F P (k + 1)).symm (stepHomeoStage F P (k + 1) x') = x' :=
    (stepHomeoStage F P (k + 1)).symm_apply_apply x'
  have h2 : (stepHomeoStage F P k).symm (stepHomeoStage F P k x) = x :=
    (stepHomeoStage F P k).symm_apply_apply x
  change (finiteGLSubgroupHomeomorphGL F P (k + 1))
      ((stepHomeoStage F P (k + 1)).symm (stepHomeoStage F P (k + 1) x')) =
    TauCeti.stabilizeGL 𝕜 (Nat.le_succ (k + 1))
      ((finiteGLSubgroupHomeomorphGL F P k)
        ((stepHomeoStage F P k).symm (stepHomeoStage F P k x)))
  rw [h1, h2]
  exact finiteGLSubgroupHomeomorphGL_inclusion F P k x

private lemma inclusion_eq_stageConj (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (k : ℕ) :
    Set.inclusion ((monotone_finiteGLStage F P) k.le_succ) =
      (stageHomeomorphGL F P (k + 1)).symm ∘
        TauCeti.stabilizeGL 𝕜 (Nat.le_succ (k + 1)) ∘
          stageHomeomorphGL F P k := by
  funext z
  apply (stageHomeomorphGL F P (k + 1)).injective
  rw [Function.comp_apply, Function.comp_apply,
    (stageHomeomorphGL F P (k + 1)).apply_symm_apply]
  exact stageHomeomorphGL_inclusion F P k z

end

/-- The direct-limit general linear group `F.finiteGLInf P` has CW homotopy type for every
`ℕ`-flag `F` and normed perturbation class `P` over `𝕜` (`ℝ` or `ℂ`). -/
theorem cwType_finiteGLInf {𝕜 : Type u₁} [RCLike 𝕜] {E : Type u₂}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    TauCeti.CWType (F.finiteGLInf P) := by
  have hA := monotone_finiteGLStage F P
  let D := TauCeti.TopCat.subspaceDiagram hA
  have hF : ∀ k : ℕ, Topology.IsClosedEmbedding (D.map (homOfLE k.le_succ)) := fun k ↦ by
    change Topology.IsClosedEmbedding (Set.inclusion (hA k.le_succ))
    rw [inclusion_eq_stageConj F P k]
    exact (stageHomeomorphGL F P (k + 1)).symm.isClosedEmbedding.comp
      ((PaperLib.Matrix.GeneralLinearGroup.isClosedEmbedding_stabilizeGL_succ (k + 1) 𝕜).comp
        (stageHomeomorphGL F P k).isClosedEmbedding)
  have hFh : ∀ k : ℕ, TauCeti.HasHomotopyExtensionProperty
      (Set.range (D.map (homOfLE k.le_succ))) := fun k ↦ by
    change TauCeti.HasHomotopyExtensionProperty (Set.range (Set.inclusion (hA k.le_succ)))
    rw [inclusion_eq_stageConj F P k, Set.range_comp, Set.range_comp,
      (stageHomeomorphGL F P k).range_coe, Set.image_univ]
    have hclosed : IsClosed (Set.range (TauCeti.stabilizeGL 𝕜 (Nat.le_succ (k + 1)))) :=
      (PaperLib.Matrix.GeneralLinearGroup.isClosedEmbedding_stabilizeGL_succ
        (k + 1) 𝕜).isClosed_range
    exact (PaperLib.Matrix.GeneralLinearGroup.hasHomotopyExtensionProperty_stabilizeGL_succ
      (k + 1) 𝕜).image_of_isClosed
      (stageHomeomorphGL F P (k + 1)).symm hclosed
  have hCW : ∀ k : ℕ, TauCeti.CWType (D.obj k) := fun k ↦
    cwType_stage_of_homeo k (stageHomeomorphGL F P k)
  have hc := TauCeti.TopCat.isColimitOfIsCoherentWith hA
    (iUnion_finiteGLStage F P) (isCoherentWith_finiteGLStage F P)
  exact PaperLib.Topology.CWComplex.cwType_of_isColimit_cofibrationTower hF hFh hCW hc

/-- Every continuous map from a compact space into `F.finiteGLInf P` factors continuously through
a single finite-dimensional subgroup `F.finiteGLSubgroup P N`. -/
theorem exists_step_lift_of_isCompact {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E)
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, F.finiteGLInf P)) :
    ∃ N : ℕ+, ∃ g₀ : C(K, F.finiteGLSubgroup P N),
      g = (⟨Topology.InductiveLimitUnion.ofStep
          (fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)) N,
        Topology.InductiveLimitUnion.continuous_ofStep
          (fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)) N⟩ :
          C(F.finiteGLSubgroup P N, F.finiteGLInf P)).comp g₀ := by
  let _ : T2Space P.FredholmGroup :=
    T2Space.of_injective_continuous
      NormedPerturbationClass.FredholmGroup.toOffset_injective
      (continuous_toOffset_fredholmGroup P)
  have _ : T1Space (F.finiteGLInf P) := inferInstance
  obtain ⟨k, hk⟩ := Topology.IsCoherentWith.exists_subset_of_isCompact
    (monotone_finiteGLStage F P) (isCoherentWith_finiteGLStage F P)
    (iUnion_finiteGLStage F P) (isCompact_range g.continuous)
  let N : ℕ+ := Nat.succPNat k
  have hmem : ∀ t : K, (g t).val ∈ F.finiteGLSubgroup P N := fun t ↦ by
    obtain ⟨x, hx⟩ := hk ⟨t, rfl⟩
    have hxval : x.val = (g t).val :=
      (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P)
        (Nat.succPNat k) x).symm.trans (congrArg Topology.InductiveLimitUnion.val hx)
    rw [← hxval]
    exact x.property
  have hEmb := isEmbedding_ofStep (finiteGLSteps F P) N
  let g₀_fun : K → F.finiteGLSubgroup P N := fun t ↦ ⟨(g t).val, hmem t⟩
  have hg₀_cont : Continuous g₀_fun := by
    rw [hEmb.continuous_iff]
    have hcomp : Topology.InductiveLimitUnion.ofStep (finiteGLSteps F P) N ∘ g₀_fun = g := by
      funext t
      apply Topology.InductiveLimitUnion.ext
      exact Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) N (g₀_fun t)
    rw [hcomp]
    exact g.continuous
  refine ⟨N, ⟨g₀_fun, hg₀_cont⟩, ?_⟩
  refine ContinuousMap.ext fun t ↦ Topology.InductiveLimitUnion.ext ?_
  exact (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) N (g₀_fun t)).symm

/-- Every continuous map on the `n`-cube `I^n → F.finiteGLInf P` sends the boundary
`Cube.boundary (Fin n)` into a single finite-dimensional subgroup `F.finiteGLSubgroup P N₀`. -/
theorem exists_boundary_step_of_cube {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E)
    (n : ℕ) (g : C(Fin n → unitInterval, F.finiteGLInf P)) :
    ∃ N₀ : ℕ+, ∀ t ∈ Cube.boundary (Fin n), (g t).val ∈ F.finiteGLSubgroup P N₀ := by
  let _ : T2Space P.FredholmGroup :=
    T2Space.of_injective_continuous
      NormedPerturbationClass.FredholmGroup.toOffset_injective
      (continuous_toOffset_fredholmGroup P)
  have _ : T1Space (F.finiteGLInf P) := inferInstance
  have hcomp : IsCompact (g '' Cube.boundary (Fin n)) :=
    (Cube.isClosed_boundary (N := Fin n)).isCompact.image g.continuous
  obtain ⟨k, hk⟩ := Topology.IsCoherentWith.exists_subset_of_isCompact
    (monotone_finiteGLStage F P) (isCoherentWith_finiteGLStage F P)
    (iUnion_finiteGLStage F P) hcomp
  refine ⟨Nat.succPNat k, fun t ht ↦ ?_⟩
  obtain ⟨x, hx⟩ := hk (Set.mem_image_of_mem g ht)
  have hxval : x.val = (g t).val :=
    (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P)
      (Nat.succPNat k) x).symm.trans (congrArg Topology.InductiveLimitUnion.val hx)
  rw [← hxval]
  exact x.property

end CWTypeAndCompact

section Witness

/-- Concrete non-degenerate witness on `ℓ²(ℕ, ℝ)` with the Hilbert-basis `ℕ`-flag and finite-rank
normed perturbation class: `GL(∞)` is nontrivial, has CW homotopy type, and admits compact
factorizations. -/
private theorem cwType_finiteGLInf_l2_real_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ E := default
    let F : NatFlag ℝ E := hilbertBasisNatFlag b
    let P : NormedPerturbationClass ℝ E := finiteRankNormedPerturbationClass ℝ E
    Nontrivial (F.finiteGLInf P) ∧ TauCeti.CWType (F.finiteGLInf P) := by
  intro E b F P
  refine ⟨?_, cwType_finiteGLInf P F⟩
  let u : GL (Fin 1) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 2 two_ne_zero)
  let x₁ : F.finiteGLInf P :=
    Topology.InductiveLimitUnion.ofStep (finiteGLSteps F P) (1 : ℕ+)
      ((finiteGLSubgroupHomeomorphGL F P 0).symm u)
  let x₀ : F.finiteGLInf P :=
    Topology.InductiveLimitUnion.ofStep (finiteGLSteps F P) (1 : ℕ+) 1
  refine ⟨⟨x₁, x₀, fun h ↦ ?_⟩⟩
  have hval : ((finiteGLSubgroupHomeomorphGL F P 0).symm u : P.FredholmGroup) =
      ((1 : F.finiteGLSubgroup P ⟨1, Nat.succ_pos 0⟩) : P.FredholmGroup) :=
    (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) (1 : ℕ+)
      ((finiteGLSubgroupHomeomorphGL F P 0).symm u)).symm.trans
      ((congrArg Topology.InductiveLimitUnion.val h).trans
        (Topology.InductiveLimitUnion.ofStep_val (S := finiteGLSteps F P) (1 : ℕ+) 1))
  have hsub : ((finiteGLSubgroupHomeomorphGL F P 0).symm u :
      F.finiteGLSubgroup P ⟨1, Nat.succ_pos 0⟩) = 1 := Subtype.ext hval
  have hu : u = 1 := by
    have := congrArg (finiteGLSubgroupHomeomorphGL F P 0) hsub
    simpa [map_one] using this
  have h00 := congrArg (fun g : GL (Fin 1) ℝ ↦ (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0) hu
  simp [u] at h00

end Witness

end PaperLib.ContinuousLinearMap.DeltaFlag
