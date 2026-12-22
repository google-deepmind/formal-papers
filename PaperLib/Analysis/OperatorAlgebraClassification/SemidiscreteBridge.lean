/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteInjective

import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
import PaperLib.Analysis.OperatorAlgebraClassification.SemifiniteAFD
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIAFD
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Semidiscreteness Equivalence via Tracial Matrix Stages and Haagerup Reduction

This module completes the characterization of injectivity via Effros–Lance semidiscreteness on
separable complex Hilbert spaces:

* `VonNeumannAlgebra.HasStrongCPAP.of_finite_tracial_no_abelian`: every separable diffuse
  injective von Neumann algebra with a faithful ultraweak-norm-limit tracial state satisfies
  `HasStrongCPAP`.
* `VonNeumannAlgebra.HasStrongCPAP.of_finite_tracial`: every separable injective von Neumann
  algebra with a faithful ultraweak-norm-limit tracial state satisfies `HasStrongCPAP`.
* `VonNeumannAlgebra.isInjective_iff_hasUltraweakCPAP`: on any separable Hilbert space,
  `M.IsInjective ↔ M.HasUltraweakCPAP`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section TracialStageCPAP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma stage_diag_pos_im_zero {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (l : Fin S.L) (r : Fin (S.k l)) :
    (τ (S.e l r r)).im = 0 :=
  (positiveLinearMap_map_proj_nonneg_im_zero τ
    ⟨by rw [IsIdempotentElem, S.he_mul]; simp, S.he_star l r r⟩).2

private lemma stage_diag_eq {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (l : Fin S.L) (r : Fin (S.k l)) :
    τ (S.e l r r) = τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) := by
  calc τ (S.e l r r)
      = τ (S.e l r ⟨0, S.hk l⟩ * S.e l ⟨0, S.hk l⟩ r) := by rw [S.he_mul]; simp
    _ = τ (S.e l ⟨0, S.hk l⟩ r * S.e l r ⟨0, S.hk l⟩) := hτ.map_mul_comm _ _
    _ = τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) := by rw [S.he_mul]; simp

private lemma stage_offdiag_zero {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (l : Fin S.L)
    {r s : Fin (S.k l)} (hrs : r ≠ s) :
    τ (S.e l r s) = 0 := by
  have h1 : S.e l r s = S.e l r s * S.e l s s := by rw [S.he_mul]; simp
  have h2 : S.e l s s * S.e l r s = 0 := by rw [S.he_mul]; simp [hrs.symm]
  rw [h1, hτ.map_mul_comm, h2, map_zero]

private noncomputable def stageBlockLM {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (l : Fin S.L) :
    M →ₗ[ℂ] CStarMatrix (Fin (S.k l)) (Fin (S.k l)) ℂ where
  toFun a := CStarMatrix.ofMatrix (Matrix.of fun r s ↦
    (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹) * τ (S.e l s r * a))
  map_add' a b := by
    ext r s
    simp [mul_add, map_add, CStarMatrix.add_apply]
  map_smul' c a := by
    ext r s
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, mul_smul_comm, map_smul,
      smul_eq_mul, CStarMatrix.smul_apply, RingHom.id_apply]
    ring

private lemma stageBlockLM_cstarMatrix_nonneg {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (l : Fin S.L)
    {q : ℕ} (X : CStarMatrix (Fin q) (Fin q) M) (hX : 0 ≤ X) :
    0 ≤ X.map (stageBlockLM S l) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro y
  let inv0 : ℝ := ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re)⁻¹
  have hinv0_pos : 0 < inv0 := inv_pos.mpr (S.hdiag_pos l ⟨0, S.hk l⟩)
  let c : Fin q → M := fun α ↦
    ∑ r : Fin (S.k l), (∑ a' : Fin (S.k l), v α r a' * y a') • S.e l r ⟨0, S.hk l⟩
  have hXnn := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX c
  have hτ_nn : 0 ≤ τ (∑ α : Fin q, ∑ β : Fin q, star (c α) * X α β * c β) :=
    τ.map_nonneg hXnn
  have hτ_nonneg : 0 ≤ (τ (∑ α : Fin q, ∑ β : Fin q, star (c α) * X α β * c β)).re ∧
      0 = (τ (∑ α : Fin q, ∑ β : Fin q, star (c α) * X α β * c β)).im :=
    Complex.nonneg_iff.mp hτ_nn
  have hterm (α β : Fin q) :
      inv0 * τ (star (c α) * X α β * c β) =
        ∑ a' : Fin (S.k l), ∑ b' : Fin (S.k l),
          star (y a') * ((star (v α) * stageBlockLM S l (X α β) * v β) a' b') * y b' := by
    have hstar_c :
        star (c α) = ∑ r : Fin (S.k l),
          star (∑ a' : Fin (S.k l), v α r a' * y a') • S.e l ⟨0, S.hk l⟩ r := by
      dsimp only [c]
      simp only [star_sum, star_smul, S.he_star]
    have hτ_prod :
        τ (star (c α) * X α β * c β) =
          ∑ r : Fin (S.k l), ∑ s : Fin (S.k l),
            (star (∑ a' : Fin (S.k l), v α r a' * y a') *
              (∑ b' : Fin (S.k l), v β s b' * y b')) * τ (S.e l s r * X α β) := by
      rw [hstar_c]
      dsimp only [c]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      have hswap : τ (S.e l ⟨0, S.hk l⟩ r * X α β * S.e l s ⟨0, S.hk l⟩) =
          τ (S.e l s r * X α β) := by
        rw [hτ.map_mul_comm _ (S.e l s ⟨0, S.hk l⟩), ← mul_assoc, S.he_mul]; simp
      rw [hswap]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hτ_prod, Finset.mul_sum]
    have h1 :
        (∑ r : Fin (S.k l), (inv0 : ℂ) * ∑ s : Fin (S.k l),
            (star (∑ a' : Fin (S.k l), v α r a' * y a') *
              (∑ b' : Fin (S.k l), v β s b' * y b')) * τ (S.e l s r * X α β)) =
          ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), ∑ a' : Fin (S.k l), ∑ b' : Fin (S.k l),
            star (y a') * (star (v α r a') *
              (((inv0 : ℂ) * τ (S.e l s r * X α β)) * v β s b')) * y b' := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      ring
    let F : Fin (S.k l) → Fin (S.k l) → Fin (S.k l) → Fin (S.k l) → ℂ := fun r s a' b' ↦
      star (y a') * (star (v α r a') * (((inv0 : ℂ) * τ (S.e l s r * X α β)) * v β s b')) * y b'
    have h2 : (∑ r, ∑ s, ∑ a', ∑ b', F r s a' b') =
        ∑ a', ∑ b', ∑ r, ∑ s, F r s a' b' := by
      calc (∑ r, ∑ s, ∑ a', ∑ b', F r s a' b')
          = ∑ r, ∑ a', ∑ s, ∑ b', F r s a' b' :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ a', ∑ r, ∑ s, ∑ b', F r s a' b' := Finset.sum_comm
        _ = ∑ a', ∑ r, ∑ b', ∑ s, F r s a' b' :=
            Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ a', ∑ b', ∑ r, ∑ s, F r s a' b' :=
            Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
    rw [h1]
    refine h2.trans (Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_)
    dsimp only [F]
    simp only [stageBlockLM, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [inv0]; rw [Complex.ofReal_inv]; ring
  have hsum_eq :
      (inv0 : ℂ) * τ (∑ α : Fin q, ∑ β : Fin q, star (c α) * X α β * c β) =
        ∑ a' : Fin (S.k l), ∑ b' : Fin (S.k l), star (y a') *
          ((∑ α : Fin q, ∑ β : Fin q,
            star (v α) * (X.map (stageBlockLM S l)) α β * v β) a' b') * y b' := by
    rw [map_sum, Finset.mul_sum]
    have houter :
        (∑ α : Fin q, (inv0 : ℂ) * τ (∑ β : Fin q, star (c α) * X α β * c β)) =
          ∑ α : Fin q, ∑ β : Fin q, ∑ a' : Fin (S.k l), ∑ b' : Fin (S.k l),
            star (y a') * ((star (v α) * stageBlockLM S l (X α β) * v β) a' b') * y b' := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ hterm α β
    let G : Fin q → Fin q → Fin (S.k l) → Fin (S.k l) → ℂ := fun α β a' b' ↦
      star (y a') * ((star (v α) * stageBlockLM S l (X α β) * v β) a' b') * y b'
    have hswapG : (∑ α, ∑ β, ∑ a', ∑ b', G α β a' b') =
        ∑ a', ∑ b', ∑ α, ∑ β, G α β a' b' := by
      calc (∑ α, ∑ β, ∑ a', ∑ b', G α β a' b')
          = ∑ α, ∑ a', ∑ β, ∑ b', G α β a' b' :=
            Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
        _ = ∑ a', ∑ α, ∑ β, ∑ b', G α β a' b' := Finset.sum_comm
        _ = ∑ a', ∑ α, ∑ b', ∑ β, G α β a' b' :=
            Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
        _ = ∑ a', ∑ b', ∑ α, ∑ β, G α β a' b' :=
            Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
    rw [houter]
    refine hswapG.trans (Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_)
    dsimp only [G]
    simp only [CStarMatrix.sum_apply, CStarMatrix.map_apply, Finset.mul_sum, Finset.sum_mul]
  rw [← hsum_eq]
  rw [Complex.nonneg_iff]
  have hmul_eq :
      ((inv0 : ℂ) * τ (∑ α : Fin q, ∑ β : Fin q, star (c α) * X α β * c β)) =
        ((inv0 * (τ (∑ α : Fin q, ∑ β : Fin q,
          star (c α) * X α β * c β)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
        zero_mul, sub_zero]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
        ← hτ_nonneg.2, mul_zero, zero_mul, add_zero]
  rw [hmul_eq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg hinv0_pos.le hτ_nonneg.1, rfl⟩

private noncomputable def stageBlockCP {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (l : Fin S.L) :
    M →CP CStarMatrix (Fin (S.k l)) (Fin (S.k l)) ℂ where
  toLinearMap := stageBlockLM S l
  map_cstarMatrix_nonneg' _ X hX := stageBlockLM_cstarMatrix_nonneg S hτ l X hX

private noncomputable def stageBlockLiftHom {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (l : Fin S.L) :
    CStarMatrix (Fin (S.k l)) (Fin (S.k l)) ℂ →⋆ₙₐ[ℂ] M where
  toFun B := ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), B r s • S.e l r s
  map_zero' := by simp
  map_add' A B := by simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, MonoidHom.id_apply, Finset.smul_sum, mul_smul]
  map_mul' A B := by
    symm
    calc (∑ r : Fin (S.k l), ∑ s : Fin (S.k l), A r s • S.e l r s) *
          (∑ t : Fin (S.k l), ∑ w : Fin (S.k l), B t w • S.e l t w)
        = ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), ∑ t : Fin (S.k l), ∑ w : Fin (S.k l),
            (A r s * B t w) • (S.e l r s * S.e l t w) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), ∑ w : Fin (S.k l),
            (A r s * B s w) • S.e l r w := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single s]
          · refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [S.he_mul]; simp
          · intro t _ hts; refine Finset.sum_eq_zero fun w _ ↦ ?_; rw [S.he_mul]; simp [hts.symm]
          · intro hs; exact absurd (Finset.mem_univ s) hs
      _ = ∑ r : Fin (S.k l), ∑ w : Fin (S.k l),
            (∑ s : Fin (S.k l), A r s * B s w) • S.e l r w := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_smul]
      _ = ∑ r : Fin (S.k l), ∑ w : Fin (S.k l),
            (A * B) r w • S.e l r w := by
          simp only [CStarMatrix.mul_apply]
  map_star' A := by
    simp only [CStarMatrix.star_apply, star_sum, star_smul, S.he_star]
    exact Finset.sum_comm

private noncomputable def stageBlockLiftCP {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (l : Fin S.L) :
    CStarMatrix (Fin (S.k l)) (Fin (S.k l)) ℂ →CP M :=
  CompletelyPositiveMap.ofNonUnitalStarAlgHom (stageBlockLiftHom S l)

private lemma stageBlockCP_apply {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (l : Fin S.L) (a : M)
    (r s : Fin (S.k l)) :
    stageBlockCP S hτ l a r s =
      (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹) * τ (S.e l s r * a) := rfl

private lemma stageBlockLiftCP_apply {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (l : Fin S.L) (B : CStarMatrix (Fin (S.k l)) (Fin (S.k l)) ℂ) :
    stageBlockLiftCP S l B = ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), B r s • S.e l r s := rfl

private noncomputable def stagePhi {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) :
    M →CP CStarMatrix (Fin (Fintype.card (Σ l : Fin S.L, Fin (S.k l))))
      (Fin (Fintype.card (Σ l : Fin S.L, Fin (S.k l)))) ℂ :=
  let e := Fintype.equivFin (Σ l : Fin S.L, Fin (S.k l))
  _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (CStarMatrix.reindexₐ ℂ ℂ e).toNonUnitalStarAlgHom)
      (cpSum fun l ↦
        _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom
            (CStarMatrix.blockDiagonalSingle (n := fun i ↦ Fin (S.k i)) ℂ ℂ l))
            (stageBlockCP S hτ l))

private noncomputable def stagePsi {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) :
    CStarMatrix (Fin (Fintype.card (Σ l : Fin S.L, Fin (S.k l))))
      (Fin (Fintype.card (Σ l : Fin S.L, Fin (S.k l)))) ℂ →CP M :=
  let e := Fintype.equivFin (Σ l : Fin S.L, Fin (S.k l))
  cpSum fun l ↦ _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (stageBlockLiftCP S l) (projBlockCP S.k e l)

private lemma stage_diag_inv_mul {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (l : Fin S.L) :
    (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹) *
      τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) = 1 := by
  have hre : τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) =
      ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ) :=
    Complex.ext rfl (stage_diag_pos_im_zero S l ⟨0, S.hk l⟩)
  have hne : ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ) ≠ 0 := by
    exact_mod_cast (S.hdiag_pos l ⟨0, S.hk l⟩).ne'
  conv_lhs => rhs; rw [hre]
  exact inv_mul_cancel₀ hne

private lemma stagePhi_apply {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (a : M) :
    stagePhi S hτ a =
      CStarMatrix.reindexₐ ℂ ℂ (Fintype.equivFin (Σ l : Fin S.L, Fin (S.k l)))
        (∑ l : Fin S.L, CStarMatrix.blockDiagonalSingle (n := fun i ↦ Fin (S.k i)) ℂ ℂ l
          (stageBlockCP S hτ l a)) := by
  dsimp only [stagePhi]
  rw [PaperLib.Analysis.OperatorAlgebraClassification.comp_apply, cpSum_apply]
  simp only [PaperLib.Analysis.OperatorAlgebraClassification.comp_apply,
    CompletelyPositiveMap.ofNonUnitalStarAlgHom_apply]
  rfl

private lemma stagePsi_apply {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ)
    (B : CStarMatrix (Fin (Fintype.card (Σ l : Fin S.L, Fin (S.k l))))
      (Fin (Fintype.card (Σ l : Fin S.L, Fin (S.k l)))) ℂ) :
    stagePsi S B =
      ∑ l : Fin S.L, stageBlockLiftCP S l
        (projBlockCP S.k (Fintype.equivFin (Σ l : Fin S.L, Fin (S.k l))) l B) := by
  dsimp only [stagePsi]
  rw [cpSum_apply]
  rfl

private lemma stagePhi_one {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) : stagePhi S hτ 1 = 1 := by
  have hbl_one (l : Fin S.L) : stageBlockCP S hτ l 1 = 1 := by
    ext r s
    rw [stageBlockCP_apply, mul_one, CStarMatrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; rw [ite_eq_left rfl, stage_diag_eq S hτ l r, stage_diag_inv_mul]
    · rw [ite_eq_right hrs, stage_offdiag_zero S hτ l (Ne.symm hrs), mul_zero]
  rw [stagePhi_apply]
  simp only [hbl_one, CStarMatrix.sum_blockDiagonalSingle_one, map_one]

private lemma stagePsi_one {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) : stagePsi S 1 = 1 := by
  have hlift_one (l : Fin S.L) : stageBlockLiftCP S l 1 = ∑ r : Fin (S.k l), S.e l r r := by
    rw [stageBlockLiftCP_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hrs; simp [hrs.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hproj1 (l : Fin S.L) :
      projBlockCP S.k (Fintype.equivFin (Σ l : Fin S.L, Fin (S.k l))) l 1 = 1 := by
    let e := Fintype.equivFin (Σ l : Fin S.L, Fin (S.k l))
    ext r s
    change (1 : CStarMatrix _ _ ℂ) (e ⟨l, r⟩) (e ⟨l, s⟩) =
      (1 : CStarMatrix (Fin (S.k l)) (Fin (S.k l)) ℂ) r s
    simp [CStarMatrix.one_apply]
  rw [stagePsi_apply]
  simp only [hproj1, hlift_one]; exact S.he_sum

private lemma stagePsi_stagePhi_comp {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (a : M) :
    stagePsi S (stagePhi S hτ a) =
      ∑ l : Fin S.L, stageBlockLiftCP S l (stageBlockCP S hτ l a) := by
  let e := Fintype.equivFin (Σ l : Fin S.L, Fin (S.k l))
  rw [stagePsi_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; ext r s
  change stagePhi S hτ a (e ⟨l, r⟩) (e ⟨l, s⟩) = stageBlockCP S hτ l a r s
  rw [stagePhi_apply, CStarMatrix.reindexₐ_apply_apply, e.symm_apply_apply, e.symm_apply_apply,
    CStarMatrix.sum_apply, Finset.sum_eq_single l]
  · exact CStarMatrix.blockDiagonalSingle_apply_same ..
  · intro l' _ hl'
    exact CStarMatrix.blockDiagonalSingle_apply_diag_of_ne (Ne.symm hl') ..
  · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma stagePsi_stagePhi_subalg {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) :
    ∀ y ∈ S.subalgM, stagePsi S (stagePhi S hτ y) = y := by
  rintro _ ⟨c, rfl⟩
  rw [stagePsi_stagePhi_comp, MatrixSumStage.eval_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [stageBlockLiftCP_apply]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stageBlockCP_apply]; congr 1
  have hmul_eval : S.e l s r *
      (∑ l' : Fin S.L, ∑ r' : Fin (S.k l'), ∑ s' : Fin (S.k l'),
        c l' r' s' • S.e l' r' s') =
      ∑ s' : Fin (S.k l), c l r s' • S.e l s s' := by
    rw [Finset.mul_sum, Finset.sum_eq_single l]
    · rw [Finset.mul_sum, Finset.sum_eq_single r]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [mul_smul_comm, S.he_mul]; simp
      · intro r' _ hr'; rw [Finset.mul_sum, Finset.sum_eq_zero]
        intro s' _; rw [mul_smul_comm, S.he_mul]; simp [hr'.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro l' _ hl'; rw [Finset.mul_sum, Finset.sum_eq_zero]
      intro r' _; rw [Finset.mul_sum, Finset.sum_eq_zero]
      intro s' _; rw [mul_smul_comm, S.he_orth l l' hl'.symm, smul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hmul_eval, map_sum, Finset.sum_eq_single s]
  · rw [map_smul, smul_eq_mul, stage_diag_eq S hτ l s, mul_left_comm, stage_diag_inv_mul, mul_one]
  · intro s' _ hs'; rw [map_smul, smul_eq_mul, stage_offdiag_zero S hτ l hs'.symm, mul_zero]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma stagePsi_stagePhi_tau {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (a : M) :
    τ (stagePsi S (stagePhi S hτ a)) = τ a := by
  rw [stagePsi_stagePhi_comp]; simp_rw [stageBlockLiftCP_apply, stageBlockCP_apply]; rw [map_sum]
  calc ∑ l : Fin S.L, τ (∑ r : Fin (S.k l), ∑ s : Fin (S.k l),
          ((((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹) *
            τ (S.e l s r * a)) • S.e l r s)
      = ∑ l : Fin S.L, ∑ r : Fin (S.k l), τ (S.e l r r * a) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [map_sum, Finset.sum_eq_single r]
        · rw [map_smul, smul_eq_mul, stage_diag_eq S hτ l r, mul_right_comm,
            stage_diag_inv_mul, one_mul]
        · intro s _ hrs; rw [map_smul, smul_eq_mul, stage_offdiag_zero S hτ l hrs.symm, mul_zero]
        · intro hr; exact absurd (Finset.mem_univ r) hr
    _ = τ ((∑ l : Fin S.L, ∑ r : Fin (S.k l), S.e l r r) * a) := by
        rw [Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul, map_sum]
    _ = τ a := by rw [S.he_sum, one_mul]

private lemma stagePsi_stagePhi_gns_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) (a : M) :
    ‖τ.toGNS (stagePsi S (stagePhi S hτ a))‖ ≤ ‖τ.toGNS a‖ := by
  let Θ : M →CP M := _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (stagePsi S) (stagePhi S hτ)
  have hΘ1 : Θ 1 = 1 := by
    change stagePsi S (stagePhi S hτ 1) = 1
    rw [stagePhi_one, stagePsi_one]
  have hks : star (Θ a) * Θ a ≤ Θ (star a * a) :=
    CompletelyPositiveMapClass.star_map_mul_map_le_of_map_one Θ hΘ1 a
  have hτ_le : τ (star (Θ a) * Θ a) ≤ τ (star a * a) := by
    calc τ (star (Θ a) * Θ a) ≤ τ (Θ (star a * a)) := τ.mono hks
      _ = τ (star a * a) := stagePsi_stagePhi_tau S hτ (star a * a)
  have hsq : ‖τ.toGNS (Θ a)‖ ^ 2 ≤ ‖τ.toGNS a‖ ^ 2 := by
    rw [norm_toGNS_sq_eq_re, norm_toGNS_sq_eq_re]
    exact (Complex.le_def.mp hτ_le).1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private structure StageUCPResult {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) where
  N : ℕ
  Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ
  Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M
  hΦc : Φ.IsContractive
  hΨc : Ψ.IsContractive
  hΦ1 : Φ 1 = 1
  hΨ1 : Ψ 1 = 1
  hsub : ∀ y ∈ S.subalgM, Ψ (Φ y) = y
  hgns : ∀ a : M, ‖τ.toGNS (Ψ (Φ a))‖ ≤ ‖τ.toGNS a‖

private lemma nonempty_stageUCPResult {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (S : MatrixSumStage M τ) (hτ : τ.IsTracialState) : Nonempty (StageUCPResult S) :=
  ⟨{ N := _
     Φ := stagePhi S hτ
     Ψ := stagePsi S
     hΦc := by
       rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, stagePhi_one]
       exact CStarRing.norm_one_le
     hΨc := by
       rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, stagePsi_one]
       exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
     hΦ1 := stagePhi_one S hτ
     hΨ1 := stagePsi_one S
     hsub := stagePsi_stagePhi_subalg S hτ
     hgns := stagePsi_stagePhi_gns_le S hτ }⟩

private lemma real_inv_succ_lt_div {ε Bmax : ℝ} (hε : 0 < ε) (hBmax : 0 < Bmax)
    {Nidx K₀ : ℕ} (hK_le : K₀ ≤ Nidx) (hK₀ : (6 * Bmax) / ε < K₀) :
    Bmax * (2 * ((Nidx + 1 : ℝ)⁻¹)) < ε / 2 := by
  have hN_gt : (6 * Bmax) / ε < (Nidx : ℝ) + 1 :=
    lt_of_lt_of_le hK₀ (by linarith [show (K₀ : ℝ) ≤ Nidx from by exact_mod_cast hK_le])
  have hN_pos : (0 : ℝ) < (Nidx : ℝ) + 1 := by positivity
  have hinv_lt : ((Nidx : ℝ) + 1)⁻¹ < ε / (6 * Bmax) := by
    rw [← one_div, div_lt_div_iff₀ hN_pos (by positivity : (0 : ℝ) < 6 * Bmax), one_mul]
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_gt
  have hmul : Bmax * (2 * ((Nidx : ℝ) + 1)⁻¹) < Bmax * (2 * (ε / (6 * Bmax))) := by gcongr
  have heq : Bmax * (2 * (ε / (6 * Bmax))) = ε / 3 := by
    have hB0 : Bmax ≠ 0 := hBmax.ne'
    field_simp [hB0]; norm_num
  linarith

private lemma clm_apply_lt_of_approx {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : G →L[ℂ] G) (v w : G) {ε : ℝ} (hε : 0 < ε)
    (h1 : ‖T (v - w)‖ ≤ ε / 3) (h2 : ‖T w‖ < ε / 2) :
    ‖T v‖ < ε := by
  have hv : T v = T (v - w) + T w := by rw [← T.map_add, sub_add_cancel]
  calc ‖T v‖ = ‖T (v - w) + T w‖ := congrArg norm hv
    _ ≤ ‖T (v - w)‖ + ‖T w‖ := norm_add_le _ _
    _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
    _ < ε := by linarith

private lemma gnsStarAlgHom_sub_apply_lt {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {ε C Bmax : ℝ} (hε : 0 < ε) (hC : 0 < C) (hBmax : 0 < Bmax)
    {Nidx K₀ : ℕ} (hK_le : K₀ ≤ Nidx) (hK₀ : (6 * Bmax) / ε < K₀)
    (z : M) (hz_norm : ‖z‖ ≤ 2 * C) (hz_gns : ‖τ.toGNS z‖ < 2 * ((Nidx + 1 : ℝ)⁻¹))
    (v : τ.GNS) (b : M) (hb_dist : ‖v - τ.toGNS b‖ < ε / (6 * C)) (hb_norm : ‖b‖ < Bmax) :
    ‖τ.gnsStarAlgHom z v‖ < ε := by
  have hD_norm : ‖τ.gnsStarAlgHom z‖ ≤ 2 * C := (norm_gnsStarAlgHom hfaith z).le.trans hz_norm
  have hDb : ‖τ.gnsStarAlgHom z (τ.toGNS b)‖ < ε / 2 := by
    rw [gnsStarAlgHom_apply_toGNS τ z b]
    calc ‖τ.toGNS (z * b)‖ ≤ ‖τ.toGNS z‖ * ‖b‖ := norm_toGNS_mul_le_right hτ z b
      _ = ‖b‖ * ‖τ.toGNS z‖ := mul_comm _ _
      _ ≤ Bmax * (2 * ((Nidx + 1 : ℝ)⁻¹)) := by gcongr
      _ < ε / 2 := real_inv_succ_lt_div hε hBmax hK_le hK₀
  have hDv : ‖τ.gnsStarAlgHom z (v - τ.toGNS b)‖ ≤ ε / 3 := by
    have heq : (2 * C) * (ε / (6 * C)) = ε / 3 := by
      have hC0 : C ≠ 0 := hC.ne'
      field_simp [hC0]; norm_num
    calc ‖τ.gnsStarAlgHom z (v - τ.toGNS b)‖
        ≤ ‖τ.gnsStarAlgHom z‖ * ‖v - τ.toGNS b‖ := (τ.gnsStarAlgHom z).le_opNorm _
      _ ≤ (2 * C) * (ε / (6 * C)) :=
          mul_le_mul hD_norm hb_dist.le (norm_nonneg _) (by positivity)
      _ = ε / 3 := heq
  exact clm_apply_lt_of_approx (τ.gnsStarAlgHom z) v (τ.toGNS b) hε hDv hDb

private lemma exists_seq_of_finset {α : Type*} [Zero α] (F : Finset α) :
    ∃ (seq : ℕ → α) (N₀ : ℕ), ∀ x ∈ F, ∃ n < N₀, seq n = x := by
  classical
  refine ⟨fun n ↦ if h : n < F.card then F.toList[n]'(by simpa [Finset.length_toList] using h)
    else 0, F.card, fun x hx ↦ ?_⟩
  obtain ⟨n, hn_lt, hn_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
  have hn_card : n < F.card := by simpa [Finset.length_toList] using hn_lt
  exact ⟨n, hn_card, by simp [hn_card, hn_eq]⟩

private lemma tracialGNS_norm_step {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (F : Finset M) {C : ℝ} (hF_le : ∀ x ∈ F, ‖x‖ ≤ C) {Nidx : ℕ}
    (S : MatrixSumStage M τ) (r : StageUCPResult S)
    (hS : ∀ x ∈ F, ∃ y ∈ S.subalgM, ‖τ.toGNS (x - y)‖ < ((Nidx + 1 : ℝ)⁻¹)) :
    ∀ x ∈ F, ‖r.Ψ (r.Φ x) - x‖ ≤ 2 * C ∧
      ‖τ.toGNS (r.Ψ (r.Φ x) - x)‖ < 2 * ((Nidx + 1 : ℝ)⁻¹) := by
  intro x hx
  obtain ⟨y, hyS, hy_dist⟩ := hS x hx
  have hTx_le : ‖r.Ψ (r.Φ x)‖ ≤ C := (r.hΨc (r.Φ x)).trans ((r.hΦc x).trans (hF_le x hx))
  refine ⟨?_, ?_⟩
  · calc ‖r.Ψ (r.Φ x) - x‖ ≤ ‖r.Ψ (r.Φ x)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add hTx_le (hF_le x hx)
      _ = 2 * C := by ring
  · have hsplit : r.Ψ (r.Φ x) - x = r.Ψ (r.Φ (x - y)) - (x - y) := by
      rw [map_sub, map_sub, r.hsub y hyS, sub_sub_sub_cancel_right]
    rw [hsplit, τ.toGNS.map_sub]
    calc ‖τ.toGNS (r.Ψ (r.Φ (x - y))) - τ.toGNS (x - y)‖
        ≤ ‖τ.toGNS (r.Ψ (r.Φ (x - y)))‖ + ‖τ.toGNS (x - y)‖ := norm_sub_le _ _
      _ ≤ ‖τ.toGNS (x - y)‖ + ‖τ.toGNS (x - y)‖ := add_le_add (r.hgns (x - y)) le_rfl
      _ = 2 * ‖τ.toGNS (x - y)‖ := (two_mul _).symm
      _ < 2 * ((Nidx + 1 : ℝ)⁻¹) := mul_lt_mul_of_pos_left hy_dist zero_lt_two

private lemma exists_tracialGNS_approx {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) (F : Finset M) {C : ℝ} (hF_le : ∀ x ∈ F, ‖x‖ ≤ C)
    (K₀ : ℕ) :
    ∃ (Nidx N : ℕ) (Φ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M),
      K₀ ≤ Nidx ∧ Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ x ∈ F, ‖Ψ (Φ x) - x‖ ≤ 2 * C ∧ ‖τ.toGNS (Ψ (Φ x) - x)‖ < 2 * ((Nidx + 1 : ℝ)⁻¹) := by
  classical
  obtain ⟨seq, N₀, hseq⟩ := exists_seq_of_finset F
  let Nidx := max N₀ K₀
  obtain ⟨S, _, hS⟩ := exists_matrixStageSeq hno_ab hM hτ hfaith hτ_ul seq
  obtain ⟨r⟩ := nonempty_stageUCPResult (S (Nidx + 1)) hτ
  have hS' : ∀ x ∈ F, ∃ y ∈ (S (Nidx + 1)).subalgM, ‖τ.toGNS (x - y)‖ < ((Nidx + 1 : ℝ)⁻¹) := by
    intro x hx
    obtain ⟨n, hn_lt, hn_eq⟩ := hseq x hx
    obtain ⟨y, hyS, hy_dist⟩ :=
      (hS Nidx).2 ⟨n, Nat.lt_succ_of_le (hn_lt.le.trans (le_max_left _ _))⟩
    exact ⟨y, hyS, hn_eq ▸ hy_dist⟩
  exact ⟨Nidx, r.N, r.Φ, r.Ψ, le_max_right _ _, r.hΦc, r.hΨc, r.hΦ1, r.hΨ1,
    tracialGNS_norm_step F hF_le _ r hS'⟩

private lemma exists_finset_norm_bound {α : Type*} [NormedAddCommGroup α] (F : Finset α) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ F, ‖x‖ ≤ C := by
  refine ⟨1 + ∑ x ∈ F, ‖x‖, by linarith [Finset.sum_nonneg (s := F) fun x _ ↦ norm_nonneg x],
    fun x hx ↦ ?_⟩
  linarith [Finset.single_le_sum (f := fun z : α ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) hx]

private lemma exists_gns_approx_bound {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    (V : Finset τ.GNS) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Bmax : ℝ, 0 < Bmax ∧ ∀ v ∈ V, ∃ b : M, ‖v - τ.toGNS b‖ < δ ∧ ‖b‖ < Bmax := by
  classical
  have hchoose_b : ∀ v : V, ∃ b : M, ‖v.val - τ.toGNS b‖ < δ := fun v ↦ by
    obtain ⟨b, hb⟩ := Metric.denseRange_iff.mp τ.denseRange_toGNS v.val δ hδ
    exact ⟨b, by rwa [dist_eq_norm] at hb⟩
  choose b_map hb_approx using hchoose_b
  obtain ⟨Bmax, hB_pos, hB_le⟩ := exists_finset_norm_bound (Finset.univ.image b_map)
  exact ⟨Bmax + 1, by positivity, fun v hv ↦ ⟨b_map ⟨v, hv⟩, hb_approx ⟨v, hv⟩,
    by linarith [hB_le _ (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)]⟩⟩

private lemma transfer_cp_pair {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {M : VonNeumannAlgebra H} {M₂ : VonNeumannAlgebra K} (θ : M ≃⋆ₐ[ℂ] M₂)
    {N : ℕ} (Φ₀ : M →CP CStarMatrix (Fin N) (Fin N) ℂ)
    (Ψ₀ : CStarMatrix (Fin N) (Fin N) ℂ →CP M)
    (hΦc : Φ₀.IsContractive) (hΨc : Ψ₀.IsContractive) (hΦ1 : Φ₀ 1 = 1) (hΨ1 : Ψ₀ 1 = 1)
    {FG : Finset M₂} {VG : Finset K} {ε : ℝ}
    (happrox : ∀ T ∈ FG, ∀ v ∈ VG,
      ‖((θ (Ψ₀ (Φ₀ (θ.symm T)) - θ.symm T) : M₂) : K →L[ℂ] K) v‖ < ε) :
    ∃ (Φ : M₂ →CP CStarMatrix (Fin N) (Fin N) ℂ)
      (Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M₂),
      Φ.IsContractive ∧ Ψ.IsContractive ∧ Φ 1 = 1 ∧ Ψ 1 = 1 ∧
      ∀ T ∈ FG, ∀ v ∈ VG, ‖((Ψ (Φ T) : K →L[ℂ] K) - (T : K →L[ℂ] K)) v‖ < ε := by
  let Φ : M₂ →CP CStarMatrix (Fin N) (Fin N) ℂ :=
    PaperLib.Analysis.OperatorAlgebraClassification.comp
      Φ₀ (CompletelyPositiveMap.ofNonUnitalStarAlgHom θ.symm.toNonUnitalStarAlgHom)
  let Ψ : CStarMatrix (Fin N) (Fin N) ℂ →CP M₂ :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom) Ψ₀
  refine ⟨Φ, Ψ,
    hΦc.comp (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _),
    (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp hΨc,
    ?_, ?_, fun T hT v hv ↦ ?_⟩
  · change Φ₀ (θ.symm 1) = 1; rw [map_one, hΦ1]
  · change θ (Ψ₀ 1) = 1; rw [hΨ1, map_one]
  · have heq : ((Ψ (Φ T) : K →L[ℂ] K) - (T : K →L[ℂ] K)) =
        ((θ (Ψ₀ (Φ₀ (θ.symm T)) - θ.symm T) : M₂) : K →L[ℂ] K) := by
      change ((θ (Ψ₀ (Φ₀ (θ.symm T))) : M₂) : K →L[ℂ] K) - (T : K →L[ℂ] K) = _
      rw [map_sub θ, θ.apply_symm_apply]; rfl
    rw [heq]; exact happrox T hT v hv

private lemma hasStrongCPAP_of_tracialGNS_abstract {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
    {M₂ : VonNeumannAlgebra K} (θ : M ≃⋆ₐ[ℂ] M₂)
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) (κ : τ.GNS ≃ₗᵢ[ℂ] K)
    (hcoe : ∀ (z : M) (v : K),
      ((θ z : M₂) : K →L[ℂ] K) v = κ (τ.gnsStarAlgHom z (κ.symm v))) :
    M₂.HasStrongCPAP := by
  classical
  intro FG VG ε hε
  let F : Finset M := FG.image θ.symm
  let VG' : Finset τ.GNS := VG.image κ.symm
  obtain ⟨C, hC_pos, hF_le⟩ := exists_finset_norm_bound F
  obtain ⟨Bmax, hBmax_pos, hb_all⟩ :=
    exists_gns_approx_bound τ VG' (by positivity : 0 < ε / (6 * C))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((6 * Bmax) / ε)
  obtain ⟨Nidx, N, Φ₀, Ψ₀, hK_le, hΦc, hΨc, hΦ1, hΨ1, happrox⟩ :=
    exists_tracialGNS_approx hno_ab hM hτ hfaith hτ_ul F hF_le K₀
  refine ⟨N, transfer_cp_pair θ Φ₀ Ψ₀ hΦc hΨc hΦ1 hΨ1 fun T hT v hv ↦ ?_⟩
  obtain ⟨b, hb_dist, hb_norm⟩ := hb_all (κ.symm v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  obtain ⟨hzn, hzg⟩ := happrox (θ.symm T) (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
  rw [hcoe, LinearIsometryEquiv.norm_map]
  exact gnsStarAlgHom_sub_apply_lt hτ hfaith hε hC_pos hBmax_pos hK_le hK₀
    (Ψ₀ (Φ₀ (θ.symm T)) - θ.symm T) hzn hzg (κ.symm v) b hb_dist hb_norm

/-- Every separable diffuse injective von Neumann algebra equipped with a faithful
ultraweak-norm-limit tracial state satisfies `HasStrongCPAP`. -/
theorem HasStrongCPAP.of_finite_tracial_no_abelian [SeparableSpace H]
    {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) :
    M.HasStrongCPAP := by
  have _ : SeparableSpace τ.GNS := separableSpace_gns_of_isUltraweakNormLimit hτ_ul
  exact (hasStrongCPAP_of_tracialGNS_abstract (gnsRangeEquivOfUw hτ hfaith hτ_ul)
    hno_ab hM hτ hfaith hτ_ul (LinearIsometryEquiv.refl ℂ τ.GNS)
    (fun _ _ ↦ rfl)).of_starAlgEquiv (gnsRangeEquivOfUw hτ hfaith hτ_ul).symm

end TracialStageCPAP

section FiniteTracialCPAP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hasStrongCPAP_of_finite_abelian_partition [SeparableSpace H]
    {M : VonNeumannAlgebra H} {k : ℕ} (hk : 0 < k) (f : Fin k → M)
    (hf_proj : ∀ i, IsStarProjection (f i)) (hf_orth : ∀ i j, i ≠ j → f i * f j = 0)
    (hf_sum : ∑ i : Fin k, f i = 1)
    (hf_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv (f i) (f ⟨0, hk⟩))
    (hf0_ab : StarProjection.IsAbelianProjection (f ⟨0, hk⟩)) :
    M.HasStrongCPAP := by
  have hv_ex : ∀ i : Fin k, ∃ v : M,
      star v * v = f ⟨0, hk⟩ ∧ v * star v = f i := fun i ↦ (hf_eq i).symm
  choose v hv_init hv_fin using hv_ex
  obtain ⟨θ⟩ := starAlgEquiv_matrixVNA_corner M hk f v hf_proj hf_orth hf_sum hv_init hv_fin
  have _ : SeparableSpace (cornerSubspace (f ⟨0, hk⟩).val) :=
    separableSpace_cornerSubspace (f ⟨0, hk⟩).val
  have hf0_cp : (cornerVonNeumannAlgebra M (f ⟨0, hk⟩).property
      (isStarProjection_coe (hf_proj ⟨0, hk⟩))).HasStrongCPAP :=
    HasStrongCPAP.of_isAbelian (isAbelian_cornerVonNeumannAlgebra hf0_ab)
  exact (hf0_cp.matrixVNA k).of_starAlgEquiv θ.symm

private lemma isCentralStarProjection_one_sub_br {M : VonNeumannAlgebra H} {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, fun a ↦ by
    rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm a]⟩

private lemma isCentralStarProjection_mul_br {M : VonNeumannAlgebra H} {z w : M}
    (hz : StarProjection.IsCentralStarProjection z)
    (hw : StarProjection.IsCentralStarProjection w) :
    StarProjection.IsCentralStarProjection (z * w) :=
  ⟨⟨by
      calc (z * w) * (z * w) = z * (w * z * w) := by simp only [mul_assoc]
        _ = z * (z * w * w) := by rw [← hw.mul_comm z]
        _ = (z * z) * (w * w) := by simp only [mul_assoc]
        _ = z * w := by
            rw [hz.isStarProjection.isIdempotentElem.eq,
              hw.isStarProjection.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, star_mul, hz.isStarProjection.isSelfAdjoint.star_eq,
      hw.isStarProjection.isSelfAdjoint.star_eq, hz.mul_comm w]⟩,
   fun a ↦ by
     calc a * (z * w) = (a * z) * w := (mul_assoc _ _ _).symm
       _ = (z * a) * w := by rw [hz.mul_comm a]
       _ = z * (a * w) := mul_assoc _ _ _
       _ = z * (w * a) := by rw [hw.mul_comm a]
       _ = (z * w) * a := (mul_assoc _ _ _).symm⟩

private lemma projLe_mul_central_self {M : VonNeumannAlgebra H} {z p : M}
    (_hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    StarProjection.ProjLe (z * p) p := by
  rw [StarProjection.projLe_iff, mul_assoc, hp.isIdempotentElem.eq]

private lemma isStarProjection_mul_central_br {M : VonNeumannAlgebra H} {z p : M}
    (hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    IsStarProjection (z * p) :=
  ⟨by rw [IsIdempotentElem, mul_assoc z p (z * p), ← mul_assoc p z p, hz.mul_comm p,
      mul_assoc z p p, hp.isIdempotentElem.eq, ← mul_assoc,
      hz.isStarProjection.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, star_mul, hz.isStarProjection.isSelfAdjoint.star_eq,
      hp.isSelfAdjoint.star_eq, hz.mul_comm p]⟩

private lemma murrayVonNeumannSubequiv_mul_central' {M : VonNeumannAlgebra H} {z e f : M}
    (hz : StarProjection.IsCentralStarProjection z)
    (hsub : StarProjection.MurrayVonNeumannSubequiv e f) :
    StarProjection.MurrayVonNeumannSubequiv (z * e) (z * f) := by
  obtain ⟨r, hr_proj, hr_le, hr_eq⟩ := hsub
  refine ⟨z * r, isStarProjection_mul_central_br hz hr_proj, ?_, ?_⟩
  · rw [StarProjection.projLe_iff, mul_assoc z r, ← mul_assoc r z f, hz.mul_comm r,
      mul_assoc z r f, hr_le.mul_eq, ← mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
  · obtain ⟨v, hv1, hv2⟩ := hr_eq
    refine ⟨z * v, ?_, ?_⟩
    · calc star (z * v) * (z * v)
          = (star v * z) * (z * v) := by
              rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq]
        _ = star v * ((z * z) * v) := by simp only [mul_assoc]
        _ = (star v * z) * v := by
              rw [hz.isStarProjection.isIdempotentElem.eq, mul_assoc]
        _ = (z * star v) * v := by rw [← hz.mul_comm (star v)]
        _ = z * (star v * v) := mul_assoc _ _ _
        _ = z * e := by rw [hv1]
    · calc (z * v) * star (z * v)
          = (z * v) * (star v * z) := by
              rw [star_mul, hz.isStarProjection.isSelfAdjoint.star_eq]
        _ = z * ((v * star v) * z) := by simp only [mul_assoc]
        _ = z * (r * z) := by rw [hv2]
        _ = z * (z * r) := by rw [← hz.mul_comm r]
        _ = (z * z) * r := (mul_assoc _ _ _).symm
        _ = z * r := by rw [hz.isStarProjection.isIdempotentElem.eq]

private lemma starAlgHom_murrayVonNeumannEquiv' {A B : Type*} [Ring A] [Ring B] [StarRing A]
    [StarRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {e f : A}
    (h : StarProjection.MurrayVonNeumannEquiv e f) :
    StarProjection.MurrayVonNeumannEquiv (φ e) (φ f) := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨φ v, by rw [← map_star, ← map_mul], by rw [← map_star, ← map_mul]⟩

private lemma starAlgHom_murrayVonNeumannSubequiv' {A B : Type*} [Ring A] [Ring B] [StarRing A]
    [StarRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {e f : A}
    (h : StarProjection.MurrayVonNeumannSubequiv e f) :
    StarProjection.MurrayVonNeumannSubequiv (φ e) (φ f) := by
  obtain ⟨r, hr, hrf, hpr⟩ := h
  refine ⟨φ r, hr.map φ, ?_, starAlgHom_murrayVonNeumannEquiv' φ hpr⟩
  rw [StarProjection.projLe_iff, ← map_mul, hrf.mul_eq]

private lemma hasStrongCPAP_corner_of_finite_abelian_cover [SeparableSpace H]
    {M : VonNeumannAlgebra H} {k : ℕ} (hk_pos : 0 < k) {q₀ c₀ rem w' : M}
    (hq₀ : StarProjection.IsAbelianProjection q₀)
    (hw'_cent : StarProjection.IsCentralStarProjection w') (hw'_le : StarProjection.ProjLe w' c₀)
    (hw'_rem : w' * rem = 0) (e : Fin k → M) (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv (e i) q₀)
    (hc₀_eq : rem + ∑ i : Fin k, e i = c₀) :
    (cornerVonNeumannAlgebra M w'.property
      (isStarProjection_coe hw'_cent.isStarProjection)).HasStrongCPAP := by
  have _ : SeparableSpace (cornerSubspace w'.val) := separableSpace_cornerSubspace w'.val
  let Mw' := cornerVonNeumannAlgebra M w'.property (isStarProjection_coe hw'_cent.isStarProjection)
  let φ' := centralProjHom M hw'_cent
  let f : Fin k → Mw' := fun i ↦ φ' (e i)
  have hf_proj : ∀ i, IsStarProjection (f i) := fun i ↦ (he_proj i).map φ'
  have hf_orth : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij ↦ by
    dsimp only [f]
    rw [← map_mul φ', he_orth i j hij, map_zero φ']
  have hw'_sum : w' = ∑ i : Fin k, w' * e i := by
    calc w' = w' * c₀ := (hw'_le.mul_eq).symm
      _ = w' * (rem + ∑ i : Fin k, e i) := by rw [hc₀_eq]
      _ = w' * rem + w' * ∑ i : Fin k, e i := mul_add _ _ _
      _ = ∑ i : Fin k, w' * e i := by rw [hw'_rem, zero_add, Finset.mul_sum]
  have hf_sum : ∑ i : Fin k, f i = 1 := by
    have hw'_proj := hw'_cent.isStarProjection
    have h1 : φ' w' = 1 := Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp w'.val)
      rw [OneMemClass.coe_one, liftCornerOp_one (isStarProjection_coe hw'_proj)]
      change liftCornerOp w'.val (compressOp w'.val w'.val) = w'.val
      rw [liftCornerOp_compressOp (isStarProjection_coe hw'_proj)]
      have hww := congrArg Subtype.val hw'_proj.isIdempotentElem.eq
      change w'.val * w'.val = w'.val at hww
      rw [hww, hww]
    have h2 : ∀ i, φ' (w' * e i) = f i := fun i ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp w'.val)
      change liftCornerOp w'.val (compressOp w'.val (w'.val * (e i).val)) =
        liftCornerOp w'.val (compressOp w'.val (e i).val)
      rw [liftCornerOp_compressOp (isStarProjection_coe hw'_proj),
        liftCornerOp_compressOp (isStarProjection_coe hw'_proj)]
      have hww := congrArg Subtype.val hw'_proj.isIdempotentElem.eq
      change w'.val * w'.val = w'.val at hww
      rw [← mul_assoc w'.val w'.val, hww]
    have hsum_w : φ' w' = ∑ i : Fin k, φ' (w' * e i) := by
      calc φ' w' = φ' (∑ i : Fin k, w' * e i) := congrArg φ' hw'_sum
        _ = ∑ i : Fin k, φ' (w' * e i) := map_sum φ' _ _
    rw [← h1, hsum_w]
    exact Finset.sum_congr rfl fun i _ ↦ (h2 i).symm
  have hf_eq : ∀ i : Fin k,
      StarProjection.MurrayVonNeumannEquiv (f i) (f ⟨0, hk_pos⟩) := fun i ↦ by
    have h1 := starAlgHom_murrayVonNeumannEquiv' φ' (he_eq i)
    have h0 := starAlgHom_murrayVonNeumannEquiv' φ' (he_eq ⟨0, hk_pos⟩)
    exact h1.trans (hf_proj i) (hq₀.isStarProjection.map φ') (hf_proj ⟨0, hk_pos⟩) h0.symm
  have hf0_ab : StarProjection.IsAbelianProjection (f ⟨0, hk_pos⟩) := by
    have he0_ab : StarProjection.IsAbelianProjection (e ⟨0, hk_pos⟩) :=
      isAbelianProjection_of_murrayVonNeumannEquiv hq₀
        (he_proj ⟨0, hk_pos⟩) (he_eq ⟨0, hk_pos⟩)
    refine ⟨hf_proj ⟨0, hk_pos⟩, fun a b ↦ ?_⟩
    let liftA : Mw' → M := fun x ↦ ⟨liftCornerOp w'.val x.val, x.property⟩
    have ha' : a = φ' (liftA a) := Subtype.ext <| by
      change a.val = compressOp w'.val (liftCornerOp w'.val a.val)
      rw [compressOp_liftCornerOp]
    have hb' : b = φ' (liftA b) := Subtype.ext <| by
      change b.val = compressOp w'.val (liftCornerOp w'.val b.val)
      rw [compressOp_liftCornerOp]
    rw [ha', hb']
    dsimp only [f]
    simp only [← map_mul φ']
    exact congrArg φ' (he0_ab.corner_mul_comm (liftA a) (liftA b))
  exact hasStrongCPAP_of_finite_abelian_partition hk_pos f hf_proj hf_orth hf_sum hf_eq hf0_ab

private lemma hasStrongCPAP_of_finite_snoc_abstract {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]
    {M : VonNeumannAlgebra H} {Mw : VonNeumannAlgebra K} (φ : M →⋆ₐ[ℂ] Mw)
    {k : ℕ} (hk_pos : 0 < k) {q₀ c₀ rem w : M}
    (hq₀_proj : IsStarProjection q₀) (hφ_c0 : φ c₀ = 1)
    (hφ_w_mul : ∀ a : M, φ (w * a) = φ a)
    (hq0_ab_w : StarProjection.IsAbelianProjection (φ q₀))
    (hrem_proj : IsStarProjection rem)
    (hrem_eq : StarProjection.MurrayVonNeumannEquiv (w * rem) (w * q₀))
    (e : Fin k → M) (he_proj : ∀ i, IsStarProjection (e i))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0) (hrem_orth : ∀ i, rem * e i = 0)
    (he_eq : ∀ i, StarProjection.MurrayVonNeumannEquiv (e i) q₀)
    (hc₀_eq : rem + ∑ i : Fin k, e i = c₀) : Mw.HasStrongCPAP := by
  let f : Fin (k + 1) → Mw := Fin.snoc (fun i ↦ φ (e i)) (φ rem)
  have hf_proj : ∀ i, IsStarProjection (f i) := Fin.lastCases
    (by simpa [f] using hrem_proj.map φ) (fun j ↦ by simpa [f] using (he_proj j).map φ)
  have hf_orth : ∀ i j, i ≠ j → f i * f j = 0 := by
    refine Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun j _ ↦ ?_)
      (fun i ↦ Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_))
    · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
      rw [← map_mul φ, hrem_orth j, map_zero φ]
    · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
      have h0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hrem_proj
        (he_proj i) (hrem_orth i)
      rw [← map_mul φ, h0, map_zero φ]
    · simp only [f, Fin.snoc_castSucc]
      rw [← map_mul φ, he_orth i j (fun h ↦ hij (congrArg Fin.castSucc h)), map_zero φ]
  have hf_sum : ∑ i : Fin (k + 1), f i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_comm, ← hφ_c0, ← hc₀_eq, map_add φ, map_sum φ]
  have hf_eq : ∀ i : Fin (k + 1),
      StarProjection.MurrayVonNeumannEquiv (f i) (f ⟨0, Nat.succ_pos k⟩) := by
    have h0_eq :
        StarProjection.MurrayVonNeumannEquiv (f ⟨0, Nat.succ_pos k⟩) (φ q₀) := by
      have hcast : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = Fin.castSucc ⟨0, hk_pos⟩ := rfl
      simp only [f, hcast, Fin.snoc_castSucc]
      exact starAlgHom_murrayVonNeumannEquiv' φ (he_eq ⟨0, hk_pos⟩)
    refine Fin.lastCases ?_ (fun j ↦ ?_)
    · simp only [f, Fin.snoc_last]
      have hrem_phi : StarProjection.MurrayVonNeumannEquiv (φ rem) (φ q₀) := by
        rw [← hφ_w_mul rem, ← hφ_w_mul q₀]
        exact starAlgHom_murrayVonNeumannEquiv' φ hrem_eq
      exact hrem_phi.trans (hrem_proj.map φ) (hq₀_proj.map φ)
        (hf_proj ⟨0, Nat.succ_pos k⟩) h0_eq.symm
    · simp only [f, Fin.snoc_castSucc]
      have hj := starAlgHom_murrayVonNeumannEquiv' φ (he_eq j)
      exact hj.trans ((he_proj j).map φ) (hq₀_proj.map φ)
        (hf_proj ⟨0, Nat.succ_pos k⟩) h0_eq.symm
  have hf0_ab : StarProjection.IsAbelianProjection (f ⟨0, Nat.succ_pos k⟩) := by
    have h0_eq :
        StarProjection.MurrayVonNeumannEquiv (f ⟨0, Nat.succ_pos k⟩) (φ q₀) := by
      have hcast : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = Fin.castSucc ⟨0, hk_pos⟩ := rfl
      simp only [f, hcast, Fin.snoc_castSucc]
      exact starAlgHom_murrayVonNeumannEquiv' φ (he_eq ⟨0, hk_pos⟩)
    exact isAbelianProjection_of_murrayVonNeumannEquiv hq0_ab_w
      (hf_proj ⟨0, Nat.succ_pos k⟩) h0_eq
  exact hasStrongCPAP_of_finite_abelian_partition (Nat.succ_pos k) f hf_proj hf_orth hf_sum
    hf_eq hf0_ab

private lemma exists_central_hasStrongCPAP_of_abelian_proj [SeparableSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {q₀ : M} (hq₀ : StarProjection.IsAbelianProjection q₀) (hq₀0 : q₀ ≠ 0) :
    ∃ (w : M) (hw : StarProjection.IsCentralStarProjection w),
      w ≠
        0 ∧ StarProjection.ProjLe w (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
        M q₀) ∧
      (cornerVonNeumannAlgebra M w.property
        (isStarProjection_coe hw.isStarProjection)).HasStrongCPAP := by
  classical
  let c₀ : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀
  have hc₀ : StarProjection.IsCentralStarProjection c₀ :=
    isCentralStarProjection_centralSupport M q₀
  have ha_pos : 0 < (τ q₀).re := by
    have hnn := positiveLinearMap_map_proj_nonneg_im_zero τ hq₀.isStarProjection
    have hne : (τ q₀).re ≠ 0 := fun h0 ↦ hq₀0 <| hfaith q₀ <| by
      rw [hq₀.isStarProjection.isSelfAdjoint.star_eq, hq₀.isStarProjection.isIdempotentElem.eq]
      exact Complex.ext h0 hnn.2
    exact lt_of_le_of_ne hnn.1 hne.symm
  let P : ℕ → Prop := fun k ↦ ∃ e : Fin k → M,
    (∀ i, IsStarProjection (e i)) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∀ i, StarProjection.MurrayVonNeumannEquiv (e i) q₀)
  have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hP1 : P 1 := ⟨fun _ ↦ q₀, fun _ ↦ hq₀.isStarProjection,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun _ ↦ StarProjection.murrayVonNeumannEquiv_refl hq₀.isStarProjection⟩
  have hbound : ∀ k, P k → (k : ℝ) * (τ q₀).re ≤ (τ 1).re := by
    rintro k ⟨e, he, horth, heq⟩
    have hsum_proj : IsStarProjection (∑ i : Fin k, e i) :=
      (isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth Finset.univ).1
    have hle := positiveLinearMap_re_le_of_projLe τ hsum_proj (.one M)
      (StarProjection.projLe_one_right _)
    rw [map_sum, Complex.re_sum] at hle
    have hval : ∑ i : Fin k, (τ (e i)).re = (k : ℝ) * (τ q₀).re := by
      calc ∑ i : Fin k, (τ (e i)).re
          = ∑ _i : Fin k, (τ q₀).re := Finset.sum_congr rfl fun i _ ↦
              congrArg Complex.re (positiveLinearMap_re_eq_of_murrayVonNeumannEquiv hτ (heq i))
        _ = (k : ℝ) * (τ q₀).re := by simp
    linarith
  have hex_not : ∃ K : ℕ, ¬ P K := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((τ 1).re / (τ q₀).re)
    refine ⟨K, fun hPK ↦ ?_⟩
    have hb := hbound K hPK
    have hlt : (τ 1).re < (K : ℝ) * (τ q₀).re := (div_lt_iff₀ ha_pos).mp hK
    linarith
  let K₀ : ℕ := Nat.find hex_not
  have hK₀_not : ¬ P K₀ := Nat.find_spec hex_not
  have hK₀_gt1 : 1 < K₀ := by
    by_contra hle1
    have hle : K₀ ≤ 1 := Nat.le_of_not_lt hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact hK₀_not (h0 ▸ hP0)
    · exact hK₀_not (h1 ▸ hP1)
  let k : ℕ := K₀ - 1
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hK₀_gt1
  have hk_lt : k < K₀ := Nat.sub_lt (lt_trans zero_lt_one hK₀_gt1) one_pos
  have hPk : P k := by
    by_contra h
    exact (Nat.find_min hex_not hk_lt) h
  have hPk1_not : ¬ P (k + 1) := by
    rwa [Nat.sub_add_cancel (lt_trans zero_lt_one hK₀_gt1)]
  obtain ⟨e, he, horth, heq⟩ := hPk
  let S : M := ∑ i : Fin k, e i
  have hS_proj : IsStarProjection S :=
    (isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth Finset.univ).1
  have he_le_c₀ : ∀ i : Fin k, StarProjection.ProjLe (e i) c₀ := fun i ↦ by
    have hcs : PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M (e i) = c₀ :=
      centralSupport_eq_of_murrayVonNeumannEquiv M (he i) hq₀.isStarProjection (heq i)
    rw [← hcs]
    exact projLe_centralSupport M (he i)
  have hS_le_c₀ : StarProjection.ProjLe S c₀ := by
    rw [StarProjection.projLe_iff]; dsimp [S]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (he_le_c₀ i).mul_eq
  let rem : M := c₀ - S
  have hrem_proj : IsStarProjection rem :=
    hS_le_c₀.isStarProjection_sub hS_proj hc₀.isStarProjection
  have hrem_le_c₀ : StarProjection.ProjLe rem c₀ := by
    rw [StarProjection.projLe_iff]; dsimp [rem]
    rw [sub_mul, hc₀.isStarProjection.isIdempotentElem.eq, hS_le_c₀.mul_eq]
  have hrem_orth : ∀ i : Fin k, rem * e i = 0 := fun i ↦ by
    have hSe : S * e i = e i := by
      dsimp [S]; rw [Finset.sum_mul, Finset.sum_eq_single i]
      · exact (he i).isIdempotentElem.eq
      · intro j _ hji; exact horth j i hji
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    dsimp [rem]
    rw [sub_mul, (he_le_c₀ i).mul_eq_right (he i) hc₀.isStarProjection, hSe, sub_self]
  obtain ⟨z₁, hz₁, hsub1, hsub2⟩ :=
    generalized_projection_comparison M hq₀.isStarProjection hrem_proj
  have h1z₁ := isCentralStarProjection_one_sub_br hz₁
  let w : M := (1 - z₁) * c₀
  have hw_cent : StarProjection.IsCentralStarProjection w :=
    isCentralStarProjection_mul_br h1z₁ hc₀
  have hw_proj : IsStarProjection w := hw_cent.isStarProjection
  have hw_le_c₀ : StarProjection.ProjLe w c₀ :=
    projLe_mul_central_self h1z₁ hc₀.isStarProjection
  have hw_ne : w ≠ 0 := fun hw0 ↦ hPk1_not <| by
    have hz₁c₀ : z₁ * c₀ = c₀ := by
      have h : c₀ - z₁ * c₀ = 0 := by simpa [w, sub_mul] using hw0
      exact (sub_eq_zero.mp h).symm
    have hz₁q₀ : z₁ * q₀ = q₀ := by
      calc z₁ * q₀ = z₁ * (c₀ * q₀) := by rw [mul_centralSupport_eq_self M q₀]
        _ = (z₁ * c₀) * q₀ := (mul_assoc _ _ _).symm
        _ = c₀ * q₀ := by rw [hz₁c₀]
        _ = q₀ := mul_centralSupport_eq_self M q₀
    have hz₁rem : z₁ * rem = rem := by
      calc z₁ * rem = z₁ * (c₀ * rem) := by
            rw [hrem_le_c₀.mul_eq_right hrem_proj hc₀.isStarProjection]
        _ = (z₁ * c₀) * rem := (mul_assoc _ _ _).symm
        _ = c₀ * rem := by rw [hz₁c₀]
        _ = rem := hrem_le_c₀.mul_eq_right hrem_proj hc₀.isStarProjection
    rw [hz₁q₀, hz₁rem] at hsub1
    obtain ⟨r, hr, hr_le, hqr⟩ := hsub1
    have hr_orth : ∀ i : Fin k, r * e i = 0 := fun i ↦ by
      calc r * e i = (r * rem) * e i := by rw [hr_le.mul_eq]
        _ = r * (rem * e i) := mul_assoc _ _ _
        _ = 0 := by rw [hrem_orth i, mul_zero]
    let e' : Fin (k + 1) → M := Fin.snoc e r
    refine ⟨e', ?_, ?_, ?_⟩
    · exact Fin.lastCases (by simpa [e'] using hr) (fun j ↦ by simpa [e'] using he j)
    · refine Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun j _ ↦ ?_)
        (fun i' ↦ Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_))
      · simpa [e'] using hr_orth j
      · simpa [e'] using
          StarProjection.mul_eq_zero_symm_of_isStarProjection hr (he i') (hr_orth i')
      · simp only [e', Fin.snoc_castSucc]
        exact horth i' j' fun h ↦ hij (congrArg Fin.castSucc h)
    · exact Fin.lastCases (by simpa [e'] using hqr.symm) (fun j ↦ by simpa [e'] using heq j)
  have hsub_w : StarProjection.MurrayVonNeumannSubequiv (w * rem) (w * q₀) := by
    have h := murrayVonNeumannSubequiv_mul_central' hc₀ hsub2
    rwa [← mul_assoc, ← mul_assoc, h1z₁.mul_comm c₀] at h
  obtain ⟨s, hs_proj, hs_le, hs_eq⟩ := hsub_w
  have hwq₀_proj : IsStarProjection (w * q₀) :=
    isStarProjection_mul_central_br hw_cent hq₀.isStarProjection
  have hwq₀_ab : StarProjection.IsAbelianProjection (w * q₀) :=
    isAbelianProjection_of_projLe hq₀ hwq₀_proj
      (projLe_mul_central_self hw_cent hq₀.isStarProjection)
  let cs : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M s
  have hcs : StarProjection.IsCentralStarProjection cs :=
    isCentralStarProjection_centralSupport M s
  have hcs_eq : cs * (w * q₀) = s := centralSupport_mul_abelian_eq M hwq₀_ab hs_proj hs_le
  have hc₀_eq : rem + ∑ i : Fin k, e i = c₀ := sub_add_cancel c₀ S
  by_cases hcs_ne : w * (1 - cs) ≠ 0
  · let h1cs := isCentralStarProjection_one_sub_br hcs
    let w' : M := w * (1 - cs)
    have hw'_cent : StarProjection.IsCentralStarProjection w' :=
      isCentralStarProjection_mul_br hw_cent h1cs
    have hw'_le : StarProjection.ProjLe w' c₀ := by
      have hw'_le_w : StarProjection.ProjLe w' w := by
        rw [StarProjection.projLe_iff]; dsimp only [w']
        rw [mul_assoc, ← h1cs.mul_comm w, ← mul_assoc, hw_proj.isIdempotentElem.eq]
      exact hw'_le_w.trans hw_le_c₀
    have h1cs_s : (1 - cs) * s = 0 := by
      rw [sub_mul, one_mul, mul_centralSupport_eq_self M s, sub_self]
    have h1cs_wrem : (1 - cs) * (w * rem) = 0 := by
      obtain ⟨v, hv1, hv2⟩ := hs_eq
      have hvv : ((1 - cs) * v) * star ((1 - cs) * v) = 0 := by
        rw [star_mul, h1cs.isStarProjection.isSelfAdjoint.star_eq, mul_assoc (1 - cs) v,
          ← mul_assoc v (star v) (1 - cs), h1cs.mul_comm (v * star v), ← mul_assoc,
          h1cs.isStarProjection.isIdempotentElem.eq, hv2, h1cs_s]
      have h0 : (1 - cs) * v = 0 :=
        star_eq_zero.mp (star_mul_self_eq_zero.mp (by simpa [star_star] using hvv))
      rw [← hv1, ← mul_assoc, ← h1cs.mul_comm (star v), mul_assoc, h0, mul_zero]
    have hw'_rem : w' * rem = 0 := by
      dsimp only [w']; rw [h1cs.mul_comm w, mul_assoc, h1cs_wrem]
    exact ⟨w', hw'_cent, hcs_ne, hw'_le,
      hasStrongCPAP_corner_of_finite_abelian_cover hk_pos hq₀ hw'_cent hw'_le hw'_rem
        e he horth heq hc₀_eq⟩
  · push Not at hcs_ne
    have hcs_w : cs * w = w := by
      have h : w - w * cs = 0 := by simpa [mul_sub] using hcs_ne
      rw [hw_cent.mul_comm cs, ← sub_eq_zero.mp h]
    have hrem_eq_wq₀ : StarProjection.MurrayVonNeumannEquiv (w * rem) (w * q₀) := by
      rwa [← (show s = w * q₀ by rw [← hcs_eq, ← mul_assoc, hcs_w])]
    have _ : SeparableSpace (cornerSubspace w.val) := separableSpace_cornerSubspace w.val
    let Mw := cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_proj)
    let φ := centralProjHom M hw_cent
    have hφ_c0 : φ c₀ = 1 := Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
      rw [OneMemClass.coe_one, liftCornerOp_one (isStarProjection_coe hw_proj)]
      change liftCornerOp w.val (compressOp w.val c₀.val) = w.val
      rw [liftCornerOp_compressOp (isStarProjection_coe hw_proj)]
      have h1 := congrArg Subtype.val (hw_le_c₀.mul_eq_right hw_proj hc₀.isStarProjection)
      change c₀.val * w.val = w.val at h1
      rw [mul_assoc, h1]
      exact congrArg Subtype.val hw_proj.isIdempotentElem.eq
    have hφ_w_mul : ∀ a : M, φ (w * a) = φ a := fun a ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
      change liftCornerOp w.val (compressOp w.val (w.val * a.val)) =
        liftCornerOp w.val (compressOp w.val a.val)
      rw [liftCornerOp_compressOp (isStarProjection_coe hw_proj),
        liftCornerOp_compressOp (isStarProjection_coe hw_proj)]
      have hww : w.val * w.val = w.val := congrArg Subtype.val hw_proj.isIdempotentElem.eq
      rw [← mul_assoc w.val w.val, hww]
    have hq0_ab_w : StarProjection.IsAbelianProjection (φ q₀) := by
      rw [← hφ_w_mul q₀]
      refine ⟨hwq₀_proj.map φ, fun a b ↦ ?_⟩
      let liftA : Mw → M := fun x ↦ ⟨liftCornerOp w.val x.val, x.property⟩
      have ha' : a = φ (liftA a) := Subtype.ext <| by
        change a.val = compressOp w.val (liftCornerOp w.val a.val)
        rw [compressOp_liftCornerOp]
      have hb' : b = φ (liftA b) := Subtype.ext <| by
        change b.val = compressOp w.val (liftCornerOp w.val b.val)
        rw [compressOp_liftCornerOp]
      rw [ha', hb']
      simp only [← map_mul φ]
      exact congrArg φ (hwq₀_ab.corner_mul_comm (liftA a) (liftA b))
    exact ⟨w, hw_cent, hw_ne, hw_le_c₀,
      hasStrongCPAP_of_finite_snoc_abstract φ hk_pos hq₀.isStarProjection hφ_c0 hφ_w_mul
        hq0_ab_w hrem_proj hrem_eq_wq₀ e he horth hrem_orth heq hc₀_eq⟩

/-- Every separable injective von Neumann algebra equipped with a faithful ultraweak-norm-limit
tracial state satisfies `HasStrongCPAP`. -/
theorem HasStrongCPAP.of_finite_tracial [SeparableSpace H]
    {M : VonNeumannAlgebra H}
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) :
    M.HasStrongCPAP := by
  classical
  refine hasStrongCPAP_of_forall_corner_exists_central fun z hz0 hz ↦ ?_
  by_cases hAb :
      ∃ q : M, StarProjection.IsAbelianProjection q ∧ q ≠ 0 ∧ StarProjection.ProjLe q z
  · obtain ⟨q₀, hq₀_ab, hq₀0, hq₀_le⟩ := hAb
    obtain ⟨w, hw_cent, hw0, hw_le_c0, hw_cp⟩ :=
      exists_central_hasStrongCPAP_of_abelian_proj hτ hfaith hq₀_ab hq₀0
    have
      hc0_le_z
      : StarProjection.ProjLe
      (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀) z :=
      projLe_central_of_mul_eq_self M hz
        (hq₀_le.mul_eq_right hq₀_ab.isStarProjection hz.isStarProjection)
    exact ⟨w, hw_cent, hw0, hw_le_c0.trans hc0_le_z, hw_cp⟩
  · push Not at hAb
    let zp := isStarProjection_coe hz.isStarProjection
    let Mz := cornerVonNeumannAlgebra M z.property zp
    let ιz := cornerEmbed M z.property zp
    have _ : SeparableSpace (cornerSubspace z.val) := separableSpace_cornerSubspace z.val
    have hMz_inj : Mz.IsInjective := hM.cornerVonNeumannAlgebra z.property zp
    have hz_pos : 0 < (τ z).re := by
      have hre_nn := (positiveLinearMap_map_proj_nonneg_im_zero τ hz.isStarProjection).1
      have him := (positiveLinearMap_map_proj_nonneg_im_zero τ hz.isStarProjection).2
      have hne0 : (τ z).re ≠ 0 := fun h0 ↦ hz0 <| hfaith z <| by
        rw [hz.isStarProjection.isSelfAdjoint.star_eq, hz.isStarProjection.isIdempotentElem.eq]
        exact Complex.ext h0 him
      exact lt_of_le_of_ne hre_nn hne0.symm
    let c₀ : ℝ := (τ z).re⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.mpr hz_pos
    let τz : Mz →ₚ[ℂ] ℂ := scaledPullbackState τ ιz hc₀_pos.le
    have hτz_tr : τz.IsTracialState :=
      isTracialState_scaledPullback_corner hτ hz.isStarProjection hz_pos
    have hτz_fa : τz.IsFaithful := isFaithful_scaledPullback_corner hfaith z.property zp hc₀_pos
    have hτz_ul : IsUltraweakNormLimit τz :=
      isUltraweakNormLimit_scaledPullback_corner hτ_ul z.property zp hc₀_pos.le
    have hMz_noab : ∀ q : Mz, StarProjection.IsAbelianProjection q → q = 0 := fun q hq ↦ by
      by_contra hq0
      have hq_ab : StarProjection.IsAbelianProjection (ιz q) :=
        isAbelianProjection_cornerEmbed z.property zp hq
      have hq_le : StarProjection.ProjLe (ιz q) z := by
        rw [StarProjection.projLe_iff]
        have h1 := congrArg ιz (mul_one q)
        rw [nu_map_mul, cornerEmbed_one_eq z.property zp] at h1
        exact h1
      exact hAb (ιz q) hq_ab
        (fun h0 ↦ hq0 (cornerEmbed_injective M z.property zp (h0.trans (map_zero ιz).symm))) hq_le
    exact ⟨z, hz, hz0, StarProjection.projLe_refl hz.isStarProjection,
      HasStrongCPAP.of_finite_tracial_no_abelian hMz_noab hMz_inj hτz_tr hτz_fa hτz_ul⟩

end FiniteTracialCPAP

section SemidiscreteEquiv

private lemma eventually_ball_finset {α : Type*} (s : Finset α)
    {P : α → ℕ → Prop} (h : ∀ a ∈ s, ∀ᶠ n : ℕ in atTop, P a n) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ s, P a n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ ↦ by simp
  | @insert a s has ih =>
      exact ((h a (Finset.mem_insert_self a s)).and
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))).mono fun _ ⟨h1, h2⟩ b hb ↦
        (Finset.mem_insert.mp hb).elim (fun e ↦ e ▸ h1) (h2 b)

private lemma hasUltraweakCPAP_of_isInjective_universeZero
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]
    (N : VonNeumannAlgebra K) (hN : N.IsInjective)
    (Ω : K) (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω)
    (hΩ_sep : N.IsSeparatingVector Ω) :
    N.HasUltraweakCPAP := by
  classical
  have hΩ_sep_comm : N.commutant.IsCyclicVector Ω :=
    N.isSeparatingVector_iff_isCyclicVector_commutant.mp hΩ_sep
  let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm
  have hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1 :=
    fun t ↦
      ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
       by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩
  have hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t) :=
    tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep_comm
  have hU_zero : U_mod 0 = 1 := tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep_comm
  have hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t :=
    tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep_comm
  have hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v) :=
    tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep_comm
  have hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N :=
    fun t _ hx ↦ tomita_modular_group_mem N Ω hΩ_cyc hΩ_sep_comm t hx
  let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep_comm
  let J_mod := tomitaJ N Ω hΩ_cyc hΩ_sep_comm
  obtain ⟨hHaag_sep, -, -, hE₀1, -, hE₀_inner, -, hNseq_le, -, hΩseq_norm, hΩseq_sep,
    hΩseq_tr, hEseq1, _, _, _, hEseq_lim⟩ :=
    haagerup_reduction_of_tomita_data N Ω hΩ_norm hΩ_cyc H_mod (fun v ↦ J_mod v) U_mod
      (tomitaH_isSelfAdjoint N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaH_nonneg N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaH_le_two N Ω hΩ_cyc hΩ_sep_comm)
      (fun v hv ↦ tomitaH_injective N Ω hΩ_cyc hΩ_sep_comm (by simpa [map_zero] using hv))
      (fun v hv ↦
        two_sub_tomitaH_injective N Ω hΩ_cyc hΩ_sep_comm (by simpa [map_zero] using hv))
      (fun x y ↦ map_add J_mod x y)
      (fun c x ↦ tomitaJ_smul N Ω hΩ_cyc hΩ_sep_comm c x)
      (tomitaJ_inner N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaJ_involutive N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaJ_omega N Ω hΩ_cyc hΩ_sep_comm)
      hU_unitary hU_star hU_zero hU_add hU_cont
      (tomitaDeltaPow_omega N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaJ_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm)
      (tomitaDeltaPow_comm_H N Ω hΩ_cyc hΩ_sep_comm)
      (fun x hx ↦ tomita_sqrt_mem N Ω hΩ_cyc hΩ_sep_comm hx)
      (fun x hx ↦ ⟨tomitaConjByJ N Ω hΩ_cyc hΩ_sep_comm x,
        tomita_conjugation_mem_commutant N Ω hΩ_cyc hΩ_sep_comm hx, fun _ ↦ rfl⟩)
      hU_N (tomitaDeltaPow_mul_cfc_spec N Ω hΩ_cyc hΩ_sep_comm)
  have _ : SeparableSpace (HaagerupSpace K) := hHaag_sep
  obtain ⟨-, hNseq⟩ := haagerup_subalg_injective_and_isAFD N hN Ω hΩ_norm hΩ_cyc hΩ_sep
  let N_tilde := crossedVNA N U_mod hU_unitary hU_star
  let ι := crossedEmb N U_mod hU_unitary hU_star
  let E₀ := crossedCompressCP N U_mod hU_unitary hU_star hU_zero hU_add hU_N
  let N_seq := haagerupSubalg N U_mod hU_unitary hU_star
  let E_seq := haagerupExpCP N U_mod hU_unitary hU_star hU_zero hU_add hU_cont hU_N
  have hNseq_cp : ∀ k : ℕ, (N_seq k).HasStrongCPAP := fun k ↦ by
    let τk : N_seq k →ₚ[ℂ] ℂ := vectorFunctional (N_seq k) (haagerupTraceVec Ω k)
    have hτk_tr : τk.IsTracialState := by
      refine ⟨?_, fun a b ↦ hΩseq_tr k a b⟩
      change ⟪haagerupTraceVec Ω k, (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K)
        (haagerupTraceVec Ω k)⟫_ℂ = 1
      rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩseq_norm k]
      norm_num
    have hτk_fa : τk.IsFaithful := fun x hx ↦ by
      change ⟪haagerupTraceVec Ω k,
        (star x.val * x.val) (haagerupTraceVec Ω k)⟫_ℂ = 0 at hx
      have hnorm0 : x.val (haagerupTraceVec Ω k) = 0 := by
        have hadj : ⟪x.val (haagerupTraceVec Ω k), x.val (haagerupTraceVec Ω k)⟫_ℂ = 0 := by
          calc ⟪x.val (haagerupTraceVec Ω k), x.val (haagerupTraceVec Ω k)⟫_ℂ
              = ⟪haagerupTraceVec Ω k, (ContinuousLinearMap.adjoint x.val)
                  (x.val (haagerupTraceVec Ω k))⟫_ℂ :=
                (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
            _ = ⟪haagerupTraceVec Ω k, (star x.val * x.val) (haagerupTraceVec Ω k)⟫_ℂ := rfl
            _ = 0 := hx
        exact inner_self_eq_zero.mp hadj
      exact Subtype.ext (isSeparatingVector_iff.mp (hΩseq_sep k) x.property hnorm0)
    have hτk_ul : IsUltraweakNormLimit τk := fun _ _ ↦
      ⟨1, fun _ ↦ haagerupTraceVec Ω k, fun _ ↦ haagerupTraceVec Ω k, fun x ↦ by
        simp only [τk, vectorFunctional_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, sub_self, norm_zero]
        positivity⟩
    exact HasStrongCPAP.of_finite_tracial (hNseq k).1 hτk_tr hτk_fa hτk_ul
  intro F G ε hε
  set C : ℝ := 1 + ∑ x ∈ F, ‖(x : K →L[ℂ] K)‖
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ x ∈ F, ‖(x : K →L[ℂ] K)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C]; linarith
  have hev_p : ∀ p ∈ G, ∀ᶠ R : ℕ in atTop,
      ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ < ε / 3 :=
    fun p _ ↦ by
    have hlim : Tendsto (fun R : ℕ ↦ ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖)
        atTop (𝓝 0) := by
      have ht := (hasSum_lpIncl p.2).tendsto_sum_nat
      simpa only [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp ht)
    have hmul : Tendsto (fun R : ℕ ↦
        ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖)
        atTop (𝓝 0) := by
      simpa using (hlim.mul_const (2 * C)).mul_const ‖p.1‖
    exact hmul.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
  have hev_all : ∀ᶠ R : ℕ in atTop, ∀ p ∈ G,
      ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ < ε / 3 :=
    eventually_ball_finset G hev_p
  obtain ⟨R, hR_tail⟩ := (hev_all.and (eventually_ge_atTop 1)).exists
  obtain ⟨hR_tail, hR_ge⟩ := hR_tail
  let δ : ℝ := ε / (3 * (R : ℝ))
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_ge
  have hδ_pos : 0 < δ := by positivity
  let V₀ : Finset (K × K) :=
    (G.product (Finset.range R)).image fun q ↦ (q.1.2 q.2, q.1.1 q.2)
  have hev_k_pair : ∀ x ∈ F, ∀ q ∈ V₀, ∀ᶠ k : ℕ in atTop,
      ‖⟪crossedOmega q.1, ((E_seq k (ι x)).val - (ι x).val) (crossedOmega q.2)⟫_ℂ‖ <
        δ / 2 :=
    fun x _ q _ ↦ by
    have ht : Tendsto (fun k : ℕ ↦
        ⟪crossedOmega q.1, (E_seq k (ι x)).val (crossedOmega q.2)⟫_ℂ)
        atTop (𝓝 ⟪crossedOmega q.1, (ι x).val (crossedOmega q.2)⟫_ℂ) :=
      hEseq_lim x (crossedOmega q.1) (crossedOmega q.2)
    have ht' : Tendsto (fun k : ℕ ↦
        ⟪crossedOmega q.1, ((E_seq k (ι x)).val - (ι x).val) (crossedOmega q.2)⟫_ℂ)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun k : ℕ ↦
          ⟪crossedOmega q.1, (E_seq k (ι x)).val (crossedOmega q.2)⟫_ℂ -
            ⟪crossedOmega q.1, (ι x).val (crossedOmega q.2)⟫_ℂ) atTop (𝓝 0) := by
        simpa [sub_self] using ht.sub_const ⟪crossedOmega q.1, (ι x).val (crossedOmega q.2)⟫_ℂ
      refine hsub.congr fun k ↦ ?_
      rw [sub_apply, inner_sub_right]
    exact (tendsto_norm_zero.comp ht').eventually (gt_mem_nhds (by positivity : 0 < δ / 2))
  have hev_k_all : ∀ᶠ k : ℕ in atTop, ∀ x ∈ F, ∀ q ∈ V₀,
      ‖⟪crossedOmega q.1, ((E_seq k (ι x)).val - (ι x).val) (crossedOmega q.2)⟫_ℂ‖ <
        δ / 2 :=
    eventually_ball_finset F fun x hx ↦ eventually_ball_finset V₀ (hev_k_pair x hx)
  obtain ⟨k, hk_approx⟩ := hev_k_all.exists
  let Fk : Finset (N_seq k) := F.image fun x ↦ E_seq k (ι x)
  let Vk : Finset (HaagerupSpace K) := V₀.image fun q ↦ crossedOmega q.2
  set M_ω : ℝ := 1 + ∑ q ∈ V₀, ‖crossedOmega q.1‖
  have hMω_pos : 0 < M_ω := by
    have hnn : 0 ≤ ∑ q ∈ V₀, ‖crossedOmega q.1‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [M_ω]; linarith
  let εk : ℝ := δ / (2 * M_ω)
  have hεk_pos : 0 < εk := by positivity
  obtain ⟨n, φk, ψk, hφkc, hψkc, hφk1, hψk1, hk_cp⟩ := hNseq_cp k Fk Vk hεk_pos
  let ιCP : N →CP N_tilde :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom ι.toNonUnitalStarAlgHom
  let incl_k : N_seq k →CP N_tilde :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom (inclusion (hNseq_le k)).toNonUnitalStarAlgHom
  let φ : N →CP CStarMatrix (Fin n) (Fin n) ℂ :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp φk
    (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (E_seq k) ιCP)
  let ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP N :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp E₀
    (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp incl_k ψk)
  have hφ1 : φ 1 = 1 := by change φk (E_seq k (ι 1)) = 1; rw [map_one ι, hEseq1 k, hφk1]
  have hψ1 : ψ 1 = 1 := by
    change E₀ (incl_k (ψk 1)) = 1; rw [hψk1]; exact hE₀1
  have hφc : φ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hφ1]
    exact CStarRing.norm_one_le
  have hψc : ψ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hψ1]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  refine ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, fun x hx p hp ↦ ?_⟩
  have hT_norm : ‖(ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)‖ ≤ 2 * C := by
    have hxC : ‖(x : K →L[ℂ] K)‖ ≤ C := by
      have h1 := Finset.single_le_sum (f := fun z : N ↦ ‖(z : K →L[ℂ] K)‖)
        (fun _ _ ↦ norm_nonneg _) hx
      dsimp only [C]; linarith
    have hψφ_le : ‖(ψ (φ x) : K →L[ℂ] K)‖ ≤ C := ((hψc (φ x)).trans (hφc x)).trans hxC
    calc ‖(ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)‖
        ≤ ‖(ψ (φ x) : K →L[ℂ] K)‖ + ‖(x : K →L[ℂ] K)‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add hψφ_le hxC
      _ = 2 * C := by ring
  have hinner_pair : ∀ q ∈ V₀,
      ‖⟪q.1, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) q.2⟫_ℂ‖ < δ := fun q hq ↦ by
    have hq_le : ‖crossedOmega q.1‖ < M_ω := by
      have h1 := Finset.single_le_sum (f := fun r : K × K ↦ ‖crossedOmega r.1‖)
        (fun _ _ ↦ norm_nonneg _) hq
      dsimp only [M_ω]; linarith
    have h1_lt : ‖⟪crossedOmega q.1,
        ((incl_k (ψk (φk (E_seq k (ι x))))).val - (E_seq k (ι x)).val)
          (crossedOmega q.2)⟫_ℂ‖ < δ / 2 := by
      have hcp := hk_cp (E_seq k (ι x)) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        (crossedOmega q.2) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      calc ‖⟪crossedOmega q.1,
              ((incl_k (ψk (φk (E_seq k (ι x))))).val - (E_seq k (ι x)).val)
                (crossedOmega q.2)⟫_ℂ‖
          ≤ ‖crossedOmega q.1‖ *
              ‖((ψk (φk (E_seq k (ι x)))).val - (E_seq k (ι x)).val) (crossedOmega q.2)‖ :=
            norm_inner_le_norm _ _
        _ ≤ M_ω *
              ‖((ψk (φk (E_seq k (ι x)))).val - (E_seq k (ι x)).val) (crossedOmega q.2)‖ := by
                  gcongr
        _ < M_ω * εk := by gcongr
        _ = δ / 2 := by dsimp only [εk]; field_simp
    have h2_lt := hk_approx x hx q hq
    have hsplit_inner : ⟪q.1, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) q.2⟫_ℂ =
        ⟪crossedOmega q.1, ((incl_k (ψk (φk (E_seq k (ι x))))).val - (E_seq k (ι x)).val)
            (crossedOmega q.2)⟫_ℂ +
          ⟪crossedOmega q.1, ((E_seq k (ι x)).val - (ι x).val) (crossedOmega q.2)⟫_ℂ := by
      have ha1 : ⟪q.1, (ψ (φ x) : K →L[ℂ] K) q.2⟫_ℂ =
          ⟪crossedOmega q.1, (incl_k (ψk (φk (E_seq k (ι x))))).val (crossedOmega q.2)⟫_ℂ :=
        hE₀_inner q.1 q.2 (incl_k (ψk (φk (E_seq k (ι x)))))
      have ha2 : ⟪q.1, (x : K →L[ℂ] K) q.2⟫_ℂ =
          ⟪crossedOmega q.1, (ι x).val (crossedOmega q.2)⟫_ℂ := by
        conv_lhs => rw [show x = E₀ (ι x) from (crossedCompressCP_crossedEmb
          N U_mod hU_unitary hU_star hU_zero hU_add hU_N x).symm]
        exact hE₀_inner q.1 q.2 (ι x)
      rw [sub_apply, inner_sub_right, ha1, ha2, sub_apply, inner_sub_right, sub_apply,
        inner_sub_right]; ring
    rw [hsplit_inner]
    exact (norm_add_le _ _).trans_lt ((add_lt_add h1_lt h2_lt).trans_eq (add_halves δ))
  have htrunc : ⟪p.2, lp.ampliation ℕ 2 ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) p.1⟫_ℂ =
      ⟪p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i),
        lp.ampliation ℕ 2 ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) p.1⟫_ℂ +
      ∑ i ∈ Finset.range R, ⟪p.2 i, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) (p.1 i)⟫_ℂ := by
    have hsum : ⟪∑ i ∈ Finset.range R, lpIncl i (p.2 i),
        lp.ampliation ℕ 2 ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) p.1⟫_ℂ =
        ∑ i ∈ Finset.range R, ⟪p.2 i, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) (p.1 i)⟫_ℂ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_lpIncl_left, lp.ampliation_apply_apply]
    rw [← hsum, inner_sub_left, sub_add_cancel]
  rw [htrunc]
  have htail_bd : ‖⟪p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i),
      lp.ampliation ℕ 2 ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) p.1⟫_ℂ‖ < ε / 3 := by
    refine lt_of_le_of_lt ((norm_inner_le_norm _ _).trans ?_) (hR_tail p hp)
    calc ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ *
          ‖lp.ampliation ℕ 2 ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) p.1‖
        ≤ ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ *
            (‖lp.ampliation ℕ 2 ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K))‖ * ‖p.1‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * ((2 * C) * ‖p.1‖) := by
          gcongr; exact (norm_ampliation_nat_le _).trans hT_norm
      _ = ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ := by ring
  have hhead_bd : ‖∑ i ∈ Finset.range R,
      ⟪p.2 i, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) (p.1 i)⟫_ℂ‖ < ε / 3 := by
    calc ‖∑ i ∈ Finset.range R, ⟪p.2 i, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) (p.1 i)⟫_ℂ‖
        ≤ ∑ i ∈ Finset.range R, ‖⟪p.2 i, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) (p.1 i)⟫_ℂ‖ :=
          norm_sum_le _ _
      _ < ∑ _i ∈ Finset.range R, δ := Finset.sum_lt_sum_of_nonempty
          (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hR_ge)) fun i hi ↦
            hinner_pair (p.2 i, p.1 i)
              (Finset.mem_image.mpr ⟨(p, i), Finset.mem_product.mpr ⟨hp, hi⟩, rfl⟩)
      _ = (R : ℝ) * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε / 3 := by dsimp only [δ]; field_simp
  linarith [norm_add_le
    ⟪p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i),
      lp.ampliation ℕ 2 ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) p.1⟫_ℂ
    (∑ i ∈ Finset.range R, ⟪p.2 i, ((ψ (φ x) : K →L[ℂ] K) - (x : K →L[ℂ] K)) (p.1 i)⟫_ℂ)]

/-- **Effros–Lance semidiscreteness characterization**: on any separable complex Hilbert space `H`
in any universe `u`, a concrete von Neumann algebra `M` is injective if and only if it satisfies
point-ultraweak unital contractive completely positive matrix approximation (`HasUltraweakCPAP`). -/
theorem isInjective_iff_hasUltraweakCPAP.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (M : VonNeumannAlgebra H) :
    M.IsInjective ↔ M.HasUltraweakCPAP := by
  classical
  refine ⟨fun hM ↦ ?_, HasUltraweakCPAP.isInjective⟩
  by_cases hH : Subsingleton H
  · exact (HasStrongCPAP.of_subsingleton M).hasUltraweakCPAP
  rw [not_subsingleton_iff_nontrivial] at hH
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have _ : Countable w := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    have hch (i : w) : ∃ d ∈ D, dist d (b i) < (1 : ℝ) / 2 := by
      obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense (b i) (1 / 2) (by norm_num)
      exact ⟨d, hdD, by simpa [Metric.mem_ball] using hdB⟩
    let g : w → D := fun i ↦ ⟨(hch i).choose, (hch i).choose_spec.1⟩
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      have h1 : dist (hch i).choose (b i) < 1 / 2 := (hch i).choose_spec.2
      have h2 : dist (hch i).choose (b j) < 1 / 2 := by
        rw [show (hch i).choose = (hch j).choose from congrArg Subtype.val hij]
        exact (hch j).choose_spec.2
      have hlt : dist (b i) (b j) < 1 := by
        calc dist (b i) (b j) ≤ dist (b i) (hch i).choose + dist (hch i).choose (b j) :=
              dist_triangle _ _ _
          _ < 1 / 2 + 1 / 2 := by rw [dist_comm (b i)]; exact add_lt_add h1 h2
          _ = 1 := by norm_num
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq ℂ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]; norm_num
      rw [dist_eq_norm] at hlt; nlinarith [norm_nonneg (b i - b j)]
    have _ : Countable D := hD_cnt.to_subtype
    exact hg_inj.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat w
  let e : w ≃ Set.range f := Equiv.ofInjective f hf
  have hortho : Orthonormal ℂ (fun x : Set.range f ↦ b (e.symm x)) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [orthonormal_iff_ite.mp b.orthonormal]; simp [e.symm.injective.eq_iff]
  have hdense : ⊤ ≤ (Submodule.span ℂ
      (Set.range (fun x : Set.range f ↦ b (e.symm x)))).topologicalClosure := by
    have hrange : Set.range (fun x : Set.range f ↦ b (e.symm x)) = Set.range b := by
      ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.symm x, hx⟩, fun ⟨z, hz⟩ ↦ ⟨e z, by simpa using hz⟩⟩
    rw [hrange]; exact b.dense_span.ge
  let U : H ≃ₗᵢ[ℂ] lp (fun _ : Set.range f ↦ ℂ) 2 := (HilbertBasis.mk hortho hdense).repr
  have _ : SeparableSpace (lp (fun _ : Set.range f ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have _ : Nontrivial (lp (fun _ : Set.range f ↦ ℂ) 2) :=
    let ⟨x, y, hxy⟩ := exists_pair_ne H; ⟨⟨U x, U y, fun h ↦ hxy (U.injective h)⟩⟩
  let M₀ : VonNeumannAlgebra (lp (fun _ : Set.range f ↦ ℂ) 2) := M.mapLinearIsometryEquiv U
  let θ₀ : M ≃⋆ₐ[ℂ] M₀ := VonNeumannAlgebra.equivMapLinearIsometryEquiv U M
  obtain ⟨K, _, _, _, _, N, θ₁, Ω, hΩ_norm, hΩc, hΩs⟩ := exists_cyclic_separating_rep.{0} M₀
  have _ : Nontrivial K :=
    ⟨⟨Ω, 0, fun h0 ↦ by rw [h0, norm_zero] at hΩ_norm; norm_num at hΩ_norm⟩⟩
  have hN : N.IsInjective :=
    PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv hM (θ₀.trans θ₁)
  exact (hasUltraweakCPAP_of_isInjective_universeZero N hN
    Ω hΩ_norm hΩc hΩs).of_starAlgEquiv (θ₀.trans θ₁).symm

end SemidiscreteEquiv

end VonNeumannAlgebra
