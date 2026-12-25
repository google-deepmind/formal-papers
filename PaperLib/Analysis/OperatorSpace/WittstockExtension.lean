module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Paulsen's Off-Diagonal Lemma, Wittstock's Theorem, and Injective Concrete Operator Spaces

This module develops Wittstock's complete contraction extension theorem and the theory of injective
and rigid concrete operator spaces under standard Lean axioms on top of
`PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension`: Paulsen's $2 \times 2$
off-diagonal operator
system and complete positivity argument, Wittstock's complete contraction extension theorem for
arbitrary unital C⋆-algebras and Hilbert-space operator subspaces, the characterization of injective
concrete operator spaces `E ≤ (H →L[ℂ] H)` as ranges of completely contractive idempotents,
universe-polymorphic extension, conditional-expectation injectivity, the upper-triangular Toeplitz
non-injectivity counterexample, and rigid operator inclusions `Submodule.IsRigidOpInclusion`.

## Main declarations

- `Submodule.exists_isCompleteContraction_extension_cstar`,
  `Submodule.exists_isCompleteContraction_extension`: Wittstock's complete contraction extension
  theorem via Paulsen's off-diagonal lemma.
- `Submodule.IsInjectiveOpSpace`, `Submodule.isInjectiveOpSpace_top`,
  `Submodule.isInjectiveOpSpace_iff_exists_cc_idempotent`,
  `Submodule.IsInjectiveOpSpace.extend_universe`,
  `Submodule.isInjectiveOpSpace_range_of_cstarConditionalExpectation`,
  `Submodule.exists_not_isInjectiveOpSpace`: injective concrete operator spaces, idempotent
  characterization, and separation witness.
- `Submodule.IsRigidOpInclusion`, `Submodule.isRigidOpInclusion_self`,
  `Submodule.not_isRigidOpInclusion_bot_top`: rigid inclusions of operator spaces and witnesses.

## References

* Thomas Sinclair, *A short proof of the existence of the injective envelope of an operator
  space*, arXiv:2507.10931 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace Submodule

/-! ### Section 1: Paulsen's Off-Diagonal Lemma and Wittstock's Extension Theorem -/

section Wittstock

private lemma smul_one_eq_smul_one_iff {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (a b : ℂ) : a • (1 : A) = b • (1 : A) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hnorm : ‖a - b‖ * ‖(1 : A)‖ = 0 := by rw [← norm_smul, sub_smul, h, sub_self, norm_zero]
  simpa [norm_one, sub_eq_zero] using hnorm

private lemma cstarMatrix_finTwo_swap_nonneg_iff {k : ℕ} {B : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin 2) (Fin 2) B)) :
    0 ≤ M ↔ 0 ≤ CStarMatrix.twoByTwo
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 0))
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 1))
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 0))
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 1)) := by
  let N := CStarMatrix.twoByTwo
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 0))
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 1))
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 0))
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 1))
  change 0 ≤ M ↔ 0 ≤ N
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff N]
  let e : Fin k × Fin 2 ≃ Fin 2 × Fin k := Equiv.prodComm (Fin k) (Fin 2)
  have hreindex : CStarMatrix.reindexₐ ℂ B e (CStarMatrix.blockNonUnitalStarAlgEquiv M) =
      CStarMatrix.blockNonUnitalStarAlgEquiv N := by
    ext ⟨i, p⟩ ⟨j, q⟩; fin_cases i <;> fin_cases j <;> rfl
  rw [← hreindex, ← map_zero (CStarMatrix.reindexₐ ℂ B e)]
  exact (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.reindexₐ ℂ B e).toNonUnitalStarAlgHom
    (CStarMatrix.reindexₐ ℂ B e).injective).symm

private def diagScalarCStarHom {A : Type*} [CStarAlgebra A] (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) A where
  toFun Λ := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ Λ p q • (1 : A))
  map_one' := by ext p q; by_cases hpq : p = q <;> simp [CStarMatrix.one_apply, hpq]
  map_mul' Λ₁ Λ₂ := by
    ext p q; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_mul_smul_comm, mul_one]
  map_zero' := by ext p q; simp
  map_add' Λ₁ Λ₂ := by ext p q; simp [add_smul]
  map_star' Λ := by ext p q; simp [CStarMatrix.star_apply, star_smul]
  commutes' c := by ext p q; by_cases hpq : p = q <;> simp [hpq, Algebra.algebraMap_eq_smul_one]

private lemma diagScalarCStarHom_injective {A : Type*} [CStarAlgebra A] [Nontrivial A] (k : ℕ) :
    Function.Injective (diagScalarCStarHom (A := A) k) := fun Λ₁ Λ₂ h ↦ by
  ext p q; exact (smul_one_eq_smul_one_iff (A := A) _ _).mp
    (congrArg (fun M : CStarMatrix (Fin k) (Fin k) A ↦ M p q) h)

private lemma diagScalarCStarHom_mul_left {A : Type*} [CStarAlgebra A] {k : ℕ}
    (Λ : CStarMatrix (Fin k) (Fin k) ℂ) (X : CStarMatrix (Fin k) (Fin k) A) :
    diagScalarCStarHom k Λ * X = CStarMatrix.ofMatrix
      (Matrix.opSMulLeft (CStarMatrix.ofMatrix.symm Λ) (CStarMatrix.ofMatrix.symm X)) := by
  ext p q; simp [diagScalarCStarHom, CStarMatrix.mul_apply, Matrix.opSMulLeft_apply]

private lemma mul_diagScalarCStarHom_right {A : Type*} [CStarAlgebra A] {k : ℕ}
    (X : CStarMatrix (Fin k) (Fin k) A) (Μ : CStarMatrix (Fin k) (Fin k) ℂ) :
    X * diagScalarCStarHom k Μ = CStarMatrix.ofMatrix
      (Matrix.opSMulRight (CStarMatrix.ofMatrix.symm X) (CStarMatrix.ofMatrix.symm Μ)) := by
  ext p q; simp [diagScalarCStarHom, CStarMatrix.mul_apply, Matrix.opSMulRight_apply]

private lemma paulsen_corner_input_norm_le {m n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (x : Matrix (Fin m) (Fin n) A) :
    ‖(CStarMatrix.ofMatrix (x.map fun a ↦ CStarMatrix.twoByTwo 0 a 0 0) :
        CStarMatrix (Fin m) (Fin n) (CStarMatrix (Fin 2) (Fin 2) A))‖ ≤
      ‖(CStarMatrix.ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖ := by
  let X : CStarMatrix (Fin m) (Fin n) (CStarMatrix (Fin 2) (Fin 2) A) :=
    CStarMatrix.ofMatrix (x.map fun a ↦ CStarMatrix.twoByTwo 0 a 0 0)
  let xM : CStarMatrix (Fin m) (Fin n) A := CStarMatrix.ofMatrix x
  let emb : A →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) A :=
    { toFun := fun a ↦ CStarMatrix.twoByTwo 0 0 0 a, map_smul' := fun _ _ ↦ by simp,
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp, map_mul' := fun _ _ ↦ by simp,
      map_star' := fun _ ↦ by simp }
  have hmul : X.conjTranspose * X = (xM.conjTranspose * xM).map emb := by
    ext p q i j
    fin_cases i <;> fin_cases j <;> simp [X, xM, emb, CStarMatrix.mul_apply, CStarMatrix.sum_apply]
  refine (sq_le_sq₀ (norm_nonneg X) (norm_nonneg xM)).mp ?_
  calc ‖X‖ ^ 2 = ‖CStarMatrix.mapₙₐ emb (xM.conjTranspose * xM)‖ := by
        rw [← CStarMatrix.norm_conjTranspose_mul X, hmul]; rfl
    _ ≤ ‖xM‖ ^ 2 := (NonUnitalStarAlgHom.norm_apply_le _ _).trans_eq
        (CStarMatrix.norm_conjTranspose_mul xM)

private lemma paulsen_corner_output_norm_le {m n : ℕ} {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    (Y : Matrix (Fin m) (Fin n) (CStarMatrix (Fin 2) (Fin 2) B)) :
    ‖(CStarMatrix.ofMatrix (Y.map fun M ↦ M 0 1) : CStarMatrix (Fin m) (Fin n) B)‖ ≤
      ‖(CStarMatrix.ofMatrix Y : CStarMatrix (Fin m) (Fin n) (CStarMatrix (Fin 2) (Fin 2) B))‖ := by
  let Z : CStarMatrix (Fin m) (Fin n) B := CStarMatrix.ofMatrix (Y.map fun M ↦ M 0 1)
  let YM : CStarMatrix (Fin m) (Fin n) (CStarMatrix (Fin 2) (Fin 2) B) := CStarMatrix.ofMatrix Y
  let emb : B →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B :=
    { toFun := fun b ↦ CStarMatrix.twoByTwo b 0 0 0, map_smul' := fun _ _ ↦ by simp,
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp, map_mul' := fun _ _ ↦ by simp,
      map_star' := fun _ ↦ by simp }
  have hmap_inj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin n) emb) := fun M₁ M₂ h ↦ by
    ext p q; exact congrArg (fun M ↦ M 0 0) (CStarMatrix.ext_iff.mpr h p q)
  let e₀₀ : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 1 0 0 0
  let e₁₀ : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 0 0 1 0
  have he₀₀_norm : ‖e₀₀‖ ≤ 1 := by
    have hle : ‖e₀₀‖ ^ 2 = ‖e₀₀‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, show star e₀₀ * e₀₀ = e₀₀ from by simp [e₀₀]]
    rcases (norm_nonneg e₀₀).eq_or_lt with h0 | hpos
    · exact h0 ▸ zero_le_one
    · exact (mul_left_cancel₀ hpos.ne' (by simpa [sq] using hle)).le
  have he₁₀_norm : ‖e₁₀‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg e₁₀) zero_le_one).mp <| by
    rw [one_pow, sq, ← CStarRing.norm_star_mul_self, show star e₁₀ * e₁₀ = e₀₀ by simp [e₁₀, e₀₀]]
    exact he₀₀_norm
  let P : CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin 2) (Fin 2) B) :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦ if p = q then e₀₀ else 0)
  let Q : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin 2) (Fin 2) B) :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦ if p = q then e₁₀ else 0)
  have hP : ‖P‖ ≤ 1 := (CStarMatrix.norm_ofMatrix_diag_const_le m e₀₀).trans he₀₀_norm
  have hQ : ‖Q‖ ≤ 1 := (CStarMatrix.norm_ofMatrix_diag_const_le n e₁₀).trans he₁₀_norm
  have hPYQ : P * YM * Q = Z.map emb := by
    ext p q i j; rw [CStarMatrix.mul_apply]
    have hPY (r : Fin n) : (P * YM) p r = e₀₀ * YM p r := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single p (fun s _ hs ↦ by simp [P, hs.symm])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp [P]
    simp_rw [hPY]; rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [Q, hr])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    simp only [Q, CStarMatrix.ofMatrix_apply, Matrix.of_apply, ↓reduceIte, Z, YM,
      CStarMatrix.map_apply]
    have hprod : e₀₀ * Y p q * e₁₀ = CStarMatrix.twoByTwo (Y p q 0 1) 0 0 0 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [e₀₀, e₁₀, CStarMatrix.mul_apply, Fin.sum_univ_two]
    change (e₀₀ * Y p q * e₁₀) i j = emb (Y p q 0 1) i j; rw [hprod]; rfl
  refine (sq_le_sq₀ (norm_nonneg Z) (norm_nonneg YM)).mp ?_
  calc ‖Z‖ ^ 2 = ‖CStarMatrix.mapₙₐ emb (Z.conjTranspose * Z)‖ := by
        rw [← CStarMatrix.norm_conjTranspose_mul Z, NonUnitalStarAlgHom.norm_map _ hmap_inj]
    _ = ‖Z.map emb‖ ^ 2 := by
        rw [← CStarMatrix.norm_conjTranspose_mul (Z.map emb)]
        congr 1; ext p q i j
        fin_cases i <;> fin_cases j <;> simp [emb, CStarMatrix.mul_apply, CStarMatrix.sum_apply]
    _ = ‖P * YM * Q‖ ^ 2 := by rw [hPYQ]
    _ ≤ (1 * ‖YM‖ * 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        ((CStarMatrix.norm_mul_le _ _).trans <|
          (mul_le_mul_of_nonneg_right (CStarMatrix.norm_mul_le _ _) (norm_nonneg _)).trans
            (by gcongr)) 2
    _ = ‖YM‖ ^ 2 := by ring

private lemma conjugate_twoByTwo_diagScalar_nonneg {k : ℕ} {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {P Q Y : CStarMatrix (Fin k) (Fin k) B}
    (h : 0 ≤ CStarMatrix.twoByTwo P Y (star Y) Q)
    {C₁ C₂ : CStarMatrix (Fin k) (Fin k) ℂ} (hC₁ : IsSelfAdjoint C₁) (hC₂ : IsSelfAdjoint C₂) :
    0 ≤ CStarMatrix.twoByTwo
      (diagScalarCStarHom k C₁ * P * diagScalarCStarHom k C₁)
      (diagScalarCStarHom k C₁ * Y * diagScalarCStarHom k C₂)
      (star (diagScalarCStarHom k C₁ * Y * diagScalarCStarHom k C₂))
      (diagScalarCStarHom k C₂ * Q * diagScalarCStarHom k C₂) := by
  have hc := star_left_conjugate_nonneg h
    (CStarMatrix.twoByTwo (diagScalarCStarHom k C₁) 0 0 (diagScalarCStarHom k C₂))
  have hs₁ : star (diagScalarCStarHom (A := B) k C₁) = diagScalarCStarHom k C₁ := by
    rw [← map_star, hC₁.star_eq]
  have hs₂ : star (diagScalarCStarHom (A := B) k C₂) = diagScalarCStarHom k C₂ := by
    rw [← map_star, hC₂.star_eq]
  have hYs : diagScalarCStarHom (A := B) k C₂ * star Y * diagScalarCStarHom k C₁ =
      star (diagScalarCStarHom k C₁ * Y * diagScalarCStarHom k C₂) := by
    simp only [star_mul, hs₁, hs₂, mul_assoc]
  simpa only [CStarMatrix.star_twoByTwo, hs₁, hs₂, CStarMatrix.twoByTwo_mul, star_zero, zero_mul,
    mul_zero, add_zero, zero_add, hYs] using hc

private lemma twoByTwo_paulsen_epsilon_nonneg {k : ℕ} {A H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Submodule ℂ A} (φ : E →L[ℂ] (H →L[ℂ] H)) (hφ : φ.IsCompleteContraction ℂ)
    {Λ Μ : CStarMatrix (Fin k) (Fin k) ℂ} (hΛ : 0 ≤ Λ) (hΜ : 0 ≤ Μ) (X : Matrix (Fin k) (Fin k) E)
    (hM2 : 0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k Λ)
      (CStarMatrix.ofMatrix (X.map E.subtype)) (star (CStarMatrix.ofMatrix (X.map E.subtype)))
      (diagScalarCStarHom k Μ)) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k (Λ + (ε : ℂ) • 1))
      (CStarMatrix.ofMatrix (X.map φ)) (star (CStarMatrix.ofMatrix (X.map φ)))
      (diagScalarCStarHom k (Μ + (ε : ℂ) • 1)) := by
  let _ : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let Λε := Λ + (ε : ℂ) • 1; let Με := Μ + (ε : ℂ) • 1
  have hε_alg : (ε : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ) =
      ε • (1 : CStarMatrix (Fin k) (Fin k) ℂ) := by ext p q; simp [Complex.real_smul]
  have hε_sp : IsStrictlyPositive ((ε : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) :=
    ⟨by rw [hε_alg]; exact smul_nonneg hε.le zero_le_one,
      by rw [hε_alg, ← Algebra.algebraMap_eq_smul_one]; exact (Ne.isUnit hε.ne').map _⟩
  have hΛε_sp : IsStrictlyPositive Λε := IsStrictlyPositive.nonneg_add hΛ hε_sp
  have hΜε_sp : IsStrictlyPositive Με := IsStrictlyPositive.nonneg_add hΜ hε_sp
  let R₁ := Λε ^ (-(1 / 2) : ℝ); let R₂ := Με ^ (-(1 / 2) : ℝ)
  have hR₁_sa : IsSelfAdjoint R₁ := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hR₂_sa : IsSelfAdjoint R₂ := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hR₁_mul : R₁ * Λε * R₁ = 1 := CFC.conjugate_rpow_neg_one_half Λε hΛε_sp
  have hR₂_mul : R₂ * Με * R₂ = 1 := CFC.conjugate_rpow_neg_one_half Με hΜε_sp
  have hM2_eps : 0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k Λε)
      (CStarMatrix.ofMatrix (X.map E.subtype)) (star (CStarMatrix.ofMatrix (X.map E.subtype)))
      (diagScalarCStarHom k Με) := by
    simpa [Λε, Με, map_add] using add_nonneg hM2 (CStarMatrix.nonneg_twoByTwo_diag_iff.mpr
      ⟨map_nonneg _ hε_sp.nonneg, map_nonneg _ hε_sp.nonneg⟩)
  let Y_A := CStarMatrix.ofMatrix
    (Matrix.opBimodule (CStarMatrix.ofMatrix.symm R₁) (X.map E.subtype)
      (CStarMatrix.ofMatrix.symm R₂))
  have hW_conj : 0 ≤ CStarMatrix.twoByTwo 1 Y_A (star Y_A) 1 := by
    have hc := conjugate_twoByTwo_diagScalar_nonneg hM2_eps hR₁_sa hR₂_sa
    have h1_A : diagScalarCStarHom (A := A) k R₁ * diagScalarCStarHom k Λε *
        diagScalarCStarHom k R₁ = 1 := by rw [← map_mul, ← map_mul, hR₁_mul, map_one]
    have h2_A : diagScalarCStarHom (A := A) k R₂ * diagScalarCStarHom k Με *
        diagScalarCStarHom k R₂ = 1 := by rw [← map_mul, ← map_mul, hR₂_mul, map_one]
    have hY_A : diagScalarCStarHom (A := A) k R₁ * CStarMatrix.ofMatrix (X.map E.subtype) *
        diagScalarCStarHom k R₂ = Y_A := by
      rw [diagScalarCStarHom_mul_left, mul_diagScalarCStarHom_right]; rfl
    rwa [h1_A, h2_A, hY_A] at hc
  let Z := Matrix.opBimodule (CStarMatrix.ofMatrix.symm R₁) X (CStarMatrix.ofMatrix.symm R₂)
  have hZ_norm : OperatorSpace.matrixNorm ℂ k k Z ≤ 1 := by
    rw [Submodule.matrixNorm_apply, CStarAlgebra.cstar_matrixNorm_eq, Matrix.map_opBimodule]
    exact (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one Y_A).mp hW_conj
  let Y_H := CStarMatrix.ofMatrix
    (Matrix.opBimodule (CStarMatrix.ofMatrix.symm R₁) (X.map φ) (CStarMatrix.ofMatrix.symm R₂))
  have hYH_two : 0 ≤ CStarMatrix.twoByTwo 1 Y_H (star Y_H) 1 := by
    refine (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one Y_H).mpr ?_
    have hφZ := ((ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le φ).mp hφ
      k k Z).trans hZ_norm
    rwa [CStarAlgebra.cstar_matrixNorm_eq, Matrix.map_opBimodule φ] at hφZ
  let S₁ := CFC.sqrt Λε; let S₂ := CFC.sqrt Με
  have hS₁_sa : IsSelfAdjoint S₁ := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Λε)
  have hS₂_sa : IsSelfAdjoint S₂ := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Με)
  have hS₁_mul : S₁ * R₁ = 1 := by
    simp only [S₁, R₁, CFC.sqrt_eq_rpow]
    rw [← CFC.rpow_add hΛε_sp.isUnit]; norm_num; exact CFC.rpow_zero _
  have hS₂_mul : R₂ * S₂ = 1 := by
    simp only [S₂, R₂, CFC.sqrt_eq_rpow]
    rw [← CFC.rpow_add hΜε_sp.isUnit]; norm_num; exact CFC.rpow_zero _
  have hback := conjugate_twoByTwo_diagScalar_nonneg hYH_two hS₁_sa hS₂_sa
  have h1_H : diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * 1 * diagScalarCStarHom k S₁ =
      diagScalarCStarHom k Λε := by
    rw [mul_one, ← map_mul, CFC.sqrt_mul_sqrt_self Λε hΛε_sp.nonneg]
  have h2_H : diagScalarCStarHom (A := H →L[ℂ] H) k S₂ * 1 * diagScalarCStarHom k S₂ =
      diagScalarCStarHom k Με := by
    rw [mul_one, ← map_mul, CFC.sqrt_mul_sqrt_self Με hΜε_sp.nonneg]
  have hYH_back : diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * Y_H * diagScalarCStarHom k S₂ =
      CStarMatrix.ofMatrix (X.map φ) := by
    have hL : diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * diagScalarCStarHom k R₁ = 1 := by
      rw [← map_mul, hS₁_mul, map_one]
    have hR : diagScalarCStarHom (A := H →L[ℂ] H) k R₂ * diagScalarCStarHom k S₂ = 1 := by
      rw [← map_mul, hS₂_mul, map_one]
    have hY_def : Y_H = diagScalarCStarHom (A := H →L[ℂ] H) k R₁ *
        CStarMatrix.ofMatrix (X.map φ) * diagScalarCStarHom k R₂ := by
      rw [diagScalarCStarHom_mul_left, mul_diagScalarCStarHom_right]; rfl
    calc diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * Y_H * diagScalarCStarHom k S₂
        = (diagScalarCStarHom k S₁ * diagScalarCStarHom k R₁) * CStarMatrix.ofMatrix (X.map φ) *
            (diagScalarCStarHom k R₂ * diagScalarCStarHom k S₂) := by
            rw [hY_def]; simp only [mul_assoc]
      _ = CStarMatrix.ofMatrix (X.map φ) := by rw [hL, hR, one_mul, mul_one]
  rwa [h1_H, h2_H, hYH_back] at hback

/-- **Wittstock's extension theorem** (for an arbitrary unital C⋆-algebra `A`): every completely
contractive `ℂ`-linear map `φ : E →L[ℂ] (H →L[ℂ] H)` on a subspace `E ≤ A` extends to a
completely contractive `ℂ`-linear map `ψ : A →L[ℂ] (H →L[ℂ] H)`. -/
theorem exists_isCompleteContraction_extension_cstar {A H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ A) (φ : E →L[ℂ] (H →L[ℂ] H)) (hφ : φ.IsCompleteContraction ℂ) :
    ∃ ψ : A →L[ℂ] (H →L[ℂ] H), ψ.IsCompleteContraction ℂ ∧ ∀ x : E, ψ x = φ x := by
  classical
  by_cases hA : Nontrivial A
  · let paulsenS : Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) A) :=
      { carrier := {M | (∃ l : ℂ, M 0 0 = l • 1) ∧ M 0 1 ∈ E ∧ star (M 1 0) ∈ E ∧
          (∃ r : ℂ, M 1 1 = r • 1)}
        zero_mem' := ⟨⟨0, by simp⟩, E.zero_mem, by simp, ⟨0, by simp⟩⟩
        add_mem' := by
          rintro M N ⟨⟨l₁, hl₁⟩, hM01, hM10, ⟨r₁, hr₁⟩⟩ ⟨⟨l₂, hl₂⟩, hN01, hN10, ⟨r₂, hr₂⟩⟩
          exact ⟨⟨l₁ + l₂, by simp [hl₁, hl₂, add_smul]⟩, E.add_mem hM01 hN01,
            by rw [CStarMatrix.add_apply, star_add]; exact E.add_mem hM10 hN10,
            ⟨r₁ + r₂, by simp [hr₁, hr₂, add_smul]⟩⟩
        smul_mem' := by
          rintro c M ⟨⟨l, hl⟩, hM01, hM10, ⟨r, hr⟩⟩
          exact ⟨⟨c * l, by simp [hl, mul_smul]⟩, E.smul_mem c hM01,
            by rw [CStarMatrix.smul_apply, star_smul]; exact E.smul_mem (star c) hM10,
            ⟨c * r, by simp [hr, mul_smul]⟩⟩ }
    have hpaulsenS : PaperLib.Submodule.IsOperatorSystem paulsenS :=
      ⟨⟨⟨1, by simp⟩, by simp [E.zero_mem], by simp [E.zero_mem], ⟨1, by simp⟩⟩,
        fun M ⟨⟨l, hl⟩, hM01, hM10, ⟨r, hr⟩⟩ ↦
          ⟨⟨star l, by simp [CStarMatrix.star_apply, hl, star_smul]⟩,
           by simpa [CStarMatrix.star_apply] using hM10,
           by simpa [CStarMatrix.star_apply] using hM01,
           ⟨star r, by simp [CStarMatrix.star_apply, hr, star_smul]⟩⟩⟩
    let diag0 (M : paulsenS) : ℂ := Classical.choose M.property.1
    let diag1 (M : paulsenS) : ℂ := Classical.choose M.property.2.2.2
    have hdiag0 (M : paulsenS) : M.val 0 0 = diag0 M • (1 : A) := Classical.choose_spec M.property.1
    have hdiag1 (M : paulsenS) : M.val 1 1 = diag1 M • (1 : A) :=
        Classical.choose_spec M.property.2.2.2
    have hsmul1 {a b : ℂ} (hab : a • (1 : A) = b • (1 : A)) : a = b :=
      (smul_one_eq_smul_one_iff a b).mp hab
    let paulsenMap : paulsenS →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H) :=
      { toFun := fun M ↦ CStarMatrix.twoByTwo
          (diag0 M • (1 : H →L[ℂ] H)) (φ ⟨M.val 0 1, M.property.2.1⟩)
          (star (φ ⟨star (M.val 1 0), M.property.2.2.1⟩)) (diag1 M • (1 : H →L[ℂ] H))
        map_add' := fun M N ↦ by
          have hd0 : diag0 (M + N) = diag0 M + diag0 N := hsmul1 <| by
            rw [← hdiag0 (M + N), add_smul, ← hdiag0 M, ← hdiag0 N]; rfl
          have hd1 : diag1 (M + N) = diag1 M + diag1 N := hsmul1 <| by
            rw [← hdiag1 (M + N), add_smul, ← hdiag1 M, ← hdiag1 N]; rfl
          have h10 : (⟨star ((M + N).val 1 0), (M + N).property.2.2.1⟩ : E) =
              ⟨star (M.val 1 0), M.property.2.2.1⟩ + ⟨star (N.val 1 0), N.property.2.2.1⟩ := by
            ext; simp [CStarMatrix.add_apply, star_add]
          rw [hd0, hd1, show (⟨(M + N).val 0 1, (M + N).property.2.1⟩ : E) =
            ⟨M.val 0 1, M.property.2.1⟩ +
                ⟨N.val 0 1, N.property.2.1⟩ from rfl, h10, map_add, map_add, star_add]
          simp [add_smul]
        map_smul' := fun c M ↦ by
          have hd0 : diag0 (c • M) = c * diag0 M := hsmul1 <| by
            rw [← hdiag0 (c • M), mul_smul, ← hdiag0 M]; rfl
          have hd1 : diag1 (c • M) = c * diag1 M := hsmul1 <| by
            rw [← hdiag1 (c • M), mul_smul, ← hdiag1 M]; rfl
          have h10 : (⟨star ((c • M).val 1 0), (c • M).property.2.2.1⟩ : E) =
              star c • ⟨star (M.val 1 0), M.property.2.2.1⟩ := by
            ext; simp [CStarMatrix.smul_apply, star_smul]
          rw [hd0, hd1, show (⟨(c • M).val 0 1, (c • M).property.2.1⟩ : E) =
            c • ⟨M.val 0 1, M.property.2.1⟩ from rfl, h10, map_smul, map_smul, star_smul, star_star]
          simp [mul_smul] }
    have hpaulsen_cp : PaperLib.Submodule.IsCompletelyPositiveOn paulsenS paulsenMap := by
      intro k M hM
      have hM_sa : IsSelfAdjoint (M.map paulsenS.subtype) := IsSelfAdjoint.of_nonneg hM
      let Λ : CStarMatrix (Fin k) (Fin k) ℂ :=
        CStarMatrix.ofMatrix (Matrix.of fun p q ↦ diag0 (M p q))
      let Μ : CStarMatrix (Fin k) (Fin k) ℂ :=
        CStarMatrix.ofMatrix (Matrix.of fun p q ↦ diag1 (M p q))
      let X : Matrix (Fin k) (Fin k) E :=
          Matrix.of fun p q ↦ ⟨(M p q).val 0 1, (M p q).property.2.1⟩
      have h10_sub (p q : Fin k) : (⟨star ((M p q).val 1 0), (M p q).property.2.2.1⟩ : E) =
          ⟨(M q p).val 0 1, (M q p).property.2.1⟩ := by
        ext; simpa [CStarMatrix.star_apply] using congrArg
          (fun N : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin 2) (Fin 2) A) ↦ N q p 0 1)
          hM_sa.star_eq
      have hM2' : 0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k Λ)
          (CStarMatrix.ofMatrix (X.map E.subtype))
          (star (CStarMatrix.ofMatrix (X.map E.subtype))) (diagScalarCStarHom k Μ) := by
        rw [show diagScalarCStarHom k Λ =
            CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).val 0 0) from
            by ext p q; exact (hdiag0 (M p q)).symm,
          show diagScalarCStarHom k Μ =
            CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).val 1 1) from
            by ext p q; exact (hdiag1 (M p q)).symm,
          show star (CStarMatrix.ofMatrix (X.map E.subtype)) =
            CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).val 1 0) from by
            ext p q; symm; simpa [CStarMatrix.star_apply, X] using
              congrArg (fun y : E ↦ star (y : A)) (h10_sub p q)]
        exact (cstarMatrix_finTwo_swap_nonneg_iff (M.map paulsenS.subtype)).mp hM
      have hscalar_nonneg {Γ : CStarMatrix (Fin k) (Fin k) ℂ}
          (hΓ : 0 ≤ diagScalarCStarHom (A := A) k Γ) : 0 ≤ Γ := by
        rw [← map_zero (diagScalarCStarHom (A := A) k)] at hΓ
        exact (NonUnitalStarAlgHom.map_le_map_iff
          (diagScalarCStarHom (A := A) k).toNonUnitalStarAlgHom
          (diagScalarCStarHom_injective k)).mp hΓ
      have hΛ_nonneg : 0 ≤ Λ := hscalar_nonneg (CStarMatrix.nonneg_topLeft_of_nonneg_twoByTwo hM2')
      have hΜ_nonneg : 0 ≤ Μ := hscalar_nonneg (CStarMatrix.nonneg_botRight_of_nonneg_twoByTwo hM2')
      let target := CStarMatrix.twoByTwo (diagScalarCStarHom k Λ) (CStarMatrix.ofMatrix (X.map φ))
        (star (CStarMatrix.ofMatrix (X.map φ))) (diagScalarCStarHom k Μ)
      have htarget_eq : CStarMatrix.twoByTwo
          (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 0 0))
          (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 0 1))
          (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 1 0))
          (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 1 1)) =
          target := by
        ext i j p q; fin_cases i <;> fin_cases j <;>
          simp [target, Λ, Μ, X, diagScalarCStarHom, paulsenMap, CStarMatrix.star_apply, h10_sub]
      rw [cstarMatrix_finTwo_swap_nonneg_iff, htarget_eq,
        ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
        PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]
      intro ξ
      let B := CStarMatrix.blockNonUnitalStarAlgEquiv target
      let z : ℂ := ∑ p : Fin 2 × Fin k, ∑ q : Fin 2 × Fin k, ⟪ξ p, B p q (ξ q)⟫_ℂ
      let r : ℝ := ∑ p : Fin 2 × Fin k, ‖ξ p‖ ^ 2
      have heps (ε : ℝ) (hε : 0 < ε) : 0 ≤ z + (ε : ℂ) * (r : ℂ) := by
        let target_eps := CStarMatrix.twoByTwo
          (diagScalarCStarHom k (Λ + (ε : ℂ) • 1)) (CStarMatrix.ofMatrix (X.map φ))
          (star (CStarMatrix.ofMatrix (X.map φ))) (diagScalarCStarHom k (Μ + (ε : ℂ) • 1))
        let B_eps := CStarMatrix.blockNonUnitalStarAlgEquiv target_eps
        have hpos' : 0 ≤ ∑ p : Fin 2 × Fin k, ∑ q : Fin 2 × Fin k, ⟪ξ p, B_eps p q (ξ q)⟫_ℂ :=
          (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM B_eps).mp
            ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff target_eps).mpr
              (twoByTwo_paulsen_epsilon_nonneg φ hφ hΛ_nonneg hΜ_nonneg X hM2' hε)) ξ
        have hentry (p q : Fin 2 × Fin k) :
            B_eps p q = B p q + (if p = q then (ε : ℂ) • (1 : H →L[ℂ] H) else 0) := by
          rcases p with ⟨i, p⟩; rcases q with ⟨j, q⟩
          change target_eps i j p q = target i j p q +
            (if (i, p) = (j, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)
          have h1 : diagScalarCStarHom (A := H →L[ℂ] H) k ((ε : ℂ) • 1) p q =
              if p = q then (ε : ℂ) • (1 : H →L[ℂ] H) else 0 := by
            change ((ε : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) p q • (1 : H →L[ℂ] H) = _
            by_cases hpq : p = q <;> simp [hpq]
          fin_cases i <;> fin_cases j
          · change diagScalarCStarHom k (Λ + (ε : ℂ) • 1) p q = diagScalarCStarHom k Λ p q +
              (if ((0 : Fin 2), p) = (0, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)
            rw [map_add, CStarMatrix.add_apply, h1]; simp
          · change CStarMatrix.ofMatrix (X.map φ) p q = CStarMatrix.ofMatrix (X.map φ) p q +
              (if ((0 : Fin 2), p) = (1, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0); simp
          · change (star (CStarMatrix.ofMatrix (X.map φ))) p q =
              (star (CStarMatrix.ofMatrix (X.map φ))) p q +
                (if ((1 : Fin 2), p) = (0, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0); simp
          · change diagScalarCStarHom k (Μ + (ε : ℂ) • 1) p q = diagScalarCStarHom k Μ p q +
              (if ((1 : Fin 2), p) = (1, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)
            rw [map_add, CStarMatrix.add_apply, h1]; simp
        have hdiag (p : Fin 2 × Fin k) : (∑ q,
            ⟪ξ p, (B p q + (if p = q then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)) (ξ q)⟫_ℂ) =
            (∑ q, ⟪ξ p, B p q (ξ q)⟫_ℂ) + (ε : ℂ) * (‖ξ p‖ ^ 2 : ℝ) := by
          simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq.symm])
            (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp [inner_self_eq_norm_sq_to_K]
        simp_rw [hentry, hdiag, Finset.sum_add_distrib, ← Finset.mul_sum] at hpos'
        simpa [z, r, Complex.ofReal_sum] using hpos'
      have hz_im : z.im = 0 := by simpa using (Complex.le_def.mp (heps 1 zero_lt_one)).2.symm
      have hz_re : 0 ≤ z.re := by
        by_contra hlt; have hlt' : z.re < 0 := not_le.mp hlt
        have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hε_pos : 0 < (-z.re) / (2 * (r + 1)) := div_pos (neg_pos.mpr hlt') (by linarith)
        have hre := (Complex.le_def.mp (heps _ hε_pos)).1
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.zero_re] at hre
        have : r / (r + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith [div_mul_cancel₀ (-z.re) (show (2 * (r + 1) : ℝ) ≠ 0 by linarith)]
      exact Complex.le_def.mpr ⟨hz_re, hz_im.symm⟩
    let e₂ := PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H) (Fin 2)
    let paulsenMap' := e₂.toAlgEquiv.toLinearMap.comp paulsenMap
    have hpaulsen_cp' : PaperLib.Submodule.IsCompletelyPositiveOn paulsenS paulsenMap' :=
      fun k M hM ↦ by
        rw [show M.map paulsenMap' = CStarMatrix.mapₙₐ e₂.toNonUnitalStarAlgHom (M.map paulsenMap)
          from by ext p q; rfl]
        exact map_nonneg (CStarMatrix.mapₙₐ e₂.toNonUnitalStarAlgHom) (hpaulsen_cp k M hM)
    obtain ⟨Ψ', hΨ'_ext⟩ :=
      PaperLib.Submodule.exists_cp_extension_hilbert paulsenS hpaulsenS paulsenMap' hpaulsen_cp'
    let Ψ : CStarMatrix (Fin 2) (Fin 2) A →CP CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H) :=
      { toLinearMap := e₂.symm.toAlgEquiv.toLinearMap.comp Ψ'.toLinearMap
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          rw [show M.map (e₂.symm.toAlgEquiv.toLinearMap.comp Ψ'.toLinearMap).toFun =
            CStarMatrix.mapₙₐ e₂.symm.toNonUnitalStarAlgHom (M.map Ψ') from by ext p q; rfl]
          exact map_nonneg (CStarMatrix.mapₙₐ e₂.symm.toNonUnitalStarAlgHom)
            (Ψ'.map_cstarMatrix_nonneg M hM) }
    have hΨ_ext (x : paulsenS) : Ψ x = paulsenMap x := by
      change e₂.symm (Ψ' x) = paulsenMap x; rw [hΨ'_ext x]; exact e₂.symm_apply_apply _
    have hΨ1 : Ψ 1 = 1 := by
      let oneP : paulsenS := ⟨1, hpaulsenS.one_mem⟩
      have hd0 : diag0 oneP = 1 := hsmul1 (by simpa [oneP] using (hdiag0 oneP).symm)
      have hd1 : diag1 oneP = 1 := hsmul1 (by simpa [oneP] using (hdiag1 oneP).symm)
      have hφ01 : φ ⟨oneP.val 0 1, oneP.property.2.1⟩ = 0 := by
        rw [show (⟨oneP.val 0 1, oneP.property.2.1⟩ : E) = 0 from by ext; simp [oneP], map_zero]
      have hφ10 : φ ⟨star (oneP.val 1 0), oneP.property.2.2.1⟩ = 0 := by
        rw [show (⟨star (oneP.val 1 0), oneP.property.2.2.1⟩ : E) =
            0 from by ext; simp [oneP], map_zero]
      change Ψ oneP = 1; rw [hΨ_ext oneP]
      change CStarMatrix.twoByTwo (diag0 oneP • (1 : H →L[ℂ] H))
          (φ ⟨oneP.val 0 1, oneP.property.2.1⟩)
        (star (φ ⟨star (oneP.val 1 0), oneP.property.2.2.1⟩)) (diag1 oneP • (1 : H →L[ℂ] H)) = 1
      rw [hd0, hd1, hφ01, hφ10, one_smul, star_zero, CStarMatrix.twoByTwo_one]
    let ψL : A →ₗ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun a ↦ (Ψ (CStarMatrix.twoByTwo 0 a 0 0)) 0 1
        map_add' := fun a b ↦ by
          rw [show CStarMatrix.twoByTwo 0 (a + b) 0 0 =
            CStarMatrix.twoByTwo 0 a 0 0 + CStarMatrix.twoByTwo 0 b 0 0 from by simp,
            map_add, CStarMatrix.add_apply]
        map_smul' := fun c a ↦ by
          rw [show CStarMatrix.twoByTwo 0 (c • a) 0 0 =
            c • CStarMatrix.twoByTwo 0 a 0 0 from by simp, map_smul, CStarMatrix.smul_apply]; rfl }
    have hΨ_cc := Ψ.isCompleteContraction_of_map_one hΨ1
    have hψ_matrix_le (m n : ℕ) (x : Matrix (Fin m) (Fin n) A) :
        OperatorSpace.matrixNorm ℂ m n (x.map ψL) ≤ OperatorSpace.matrixNorm ℂ m n x := by
      let X := x.map fun a ↦ CStarMatrix.twoByTwo 0 a 0 0
      have h1 : OperatorSpace.matrixNorm ℂ m n (x.map ψL) ≤
          OperatorSpace.matrixNorm
            ℂ m n (X.map (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Ψ)) := by
        change OperatorSpace.matrixNorm ℂ m n
          ((X.map (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Ψ)).map fun M ↦ M 0 1) ≤ _
        rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
        exact
          paulsen_corner_output_norm_le
          (X.map (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Ψ))
      have h3 : OperatorSpace.matrixNorm ℂ m n X ≤ OperatorSpace.matrixNorm ℂ m n x := by
        rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
        exact paulsen_corner_input_norm_le x
      exact h1.trans (((ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le
        (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Ψ)).mp hΨ_cc m n X).trans h3)
    let ψ : A →L[ℂ] (H →L[ℂ] H) := ψL.mkContinuous 1 fun a ↦ by
      have h11 := hψ_matrix_le 1 1 (Matrix.of fun _ _ ↦ a)
      change OperatorSpace.matrixNorm ℂ 1 1 (Matrix.of fun _ _ ↦ ψL a) ≤
        OperatorSpace.matrixNorm ℂ 1 1 (Matrix.of fun _ _ ↦ a) at h11
      simpa [OperatorSpace.matrixNorm_one_one_eq] using h11
    refine ⟨ψ, (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le ψ).mpr
        hψ_matrix_le, fun x ↦ ?_⟩
    change (Ψ (CStarMatrix.twoByTwo 0 (x : A) 0 0)) 0 1 = φ x
    rw [hΨ_ext ⟨CStarMatrix.twoByTwo 0
        (x : A) 0 0, ⟨0, by simp⟩, x.property, by simp, ⟨0, by simp⟩⟩]
    simp [paulsenMap]
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    refine ⟨0, (ContinuousLinearMap.isCompleteContraction_iff _).mpr <| by
      rw [ContinuousLinearMap.ecbNorm_zero]; exact zero_le_one, fun x ↦ by
      rw [Subsingleton.elim (x : A) 0, Subsingleton.elim x 0, map_zero, map_zero]⟩

private lemma isCompleteContraction_subtypeL {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E] (S : Submodule 𝕜 E) :
    S.subtypeL.IsCompleteContraction 𝕜 :=
  (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le S.subtypeL).mpr
    fun _ _ _ ↦ le_rfl

private lemma isCompleteContraction_comp {𝕜 E F G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OperatorSpace 𝕜 G] {v : F →L[𝕜] G} {u : E →L[𝕜] F}
    (hv : v.IsCompleteContraction 𝕜) (hu : u.IsCompleteContraction 𝕜) :
    (v.comp u).IsCompleteContraction 𝕜 := by
  rw [ContinuousLinearMap.isCompleteContraction_iff] at hv hu ⊢
  exact (ContinuousLinearMap.ecbNorm_comp_le v u).trans (mul_le_one hv hu)

/-- **Wittstock's extension theorem** (subspace inclusion form for $B(K)$): for submodules
`E ≤ B` of `K →L[ℂ] K`, every completely contractive map `φ : E →L[ℂ] (H →L[ℂ] H)` extends to a
completely contractive map `ψ : B →L[ℂ] (H →L[ℂ] H)`. -/
theorem exists_isCompleteContraction_extension {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E B : Submodule ℂ (K →L[ℂ] K)} (hEB : E ≤ B) (φ : E →L[ℂ] (H →L[ℂ] H))
    (hφ : φ.IsCompleteContraction ℂ) :
    ∃ ψ : B →L[ℂ] (H →L[ℂ] H), ψ.IsCompleteContraction ℂ ∧
      ∀ x : E, ψ ⟨x.val, hEB x.property⟩ = φ x := by
  obtain ⟨Ψ, hΨ_cc, hΨ_ext⟩ := exists_isCompleteContraction_extension_cstar E φ hφ
  exact ⟨Ψ.comp B.subtypeL, isCompleteContraction_comp hΨ_cc (isCompleteContraction_subtypeL B),
    fun x ↦ hΨ_ext x⟩

end Wittstock

/-! ### Section 2: Injective and Rigid Concrete Operator Spaces -/

section Injective

/-- A concrete operator subspace `E ≤ (H →L[ℂ] H)` is injective if every completely contractive
`ℂ`-linear map `φ : A →L[ℂ] E` from a subspace `A ≤ B` of `K →L[ℂ] K` (in the same universe as
`H`) extends to a completely contractive map `φ' : B →L[ℂ] E`. -/
def IsInjectiveOpSpace.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ (H →L[ℂ] H)) : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : Submodule ℂ (K →L[ℂ] K)) (hAB : A ≤ B) (φ : A →L[ℂ] E), φ.IsCompleteContraction ℂ →
    ∃ φ' : B →L[ℂ] E, φ'.IsCompleteContraction ℂ ∧ ∀ x : A, φ' ⟨x.val, hAB x.property⟩ = φ x

/-- Definitional characterization of `Submodule.IsInjectiveOpSpace`. -/
theorem isInjectiveOpSpace_def.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ (H →L[ℂ] H)) :
    E.IsInjectiveOpSpace ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (A B : Submodule ℂ (K →L[ℂ] K)) (hAB : A ≤ B) (φ : A →L[ℂ] E), φ.IsCompleteContraction ℂ →
        ∃ φ' : B →L[ℂ] E, φ'.IsCompleteContraction ℂ ∧
            ∀ x : A, φ' ⟨x.val, hAB x.property⟩ = φ x := Iff.rfl

/-- Characterization of `Submodule.IsInjectiveOpSpace` by its universal extension property. -/
theorem isInjectiveOpSpace_iff.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ (H →L[ℂ] H)) :
    E.IsInjectiveOpSpace ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (A B : Submodule ℂ (K →L[ℂ] K)) (hAB : A ≤ B) (φ : A →L[ℂ] E), φ.IsCompleteContraction ℂ →
        ∃ φ' : B →L[ℂ] E, φ'.IsCompleteContraction ℂ ∧
            ∀ x : A, φ' ⟨x.val, hAB x.property⟩ = φ x := Iff.rfl

private lemma isCompleteContraction_codRestrict {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F] {f : E →L[𝕜] F}
    (p : Submodule 𝕜 F) (hp : ∀ x, f x ∈ p) (hf : f.IsCompleteContraction 𝕜) :
    (f.codRestrict p hp).IsCompleteContraction 𝕜 := by
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le] at hf ⊢
  intro m n x; rw [Submodule.matrixNorm_apply]; exact hf m n x

/-- The ambient operator algebra `⊤ ≤ (H →L[ℂ] H)` is an injective concrete operator space. -/
@[simp] theorem isInjectiveOpSpace_top.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    (⊤ : Submodule ℂ (H →L[ℂ] H)).IsInjectiveOpSpace := fun _ _ _ _ _ _ hAB φ hφ ↦ by
  obtain ⟨ψ, hψ_cc, hψ_ext⟩ := exists_isCompleteContraction_extension hAB
    ((⊤ : Submodule ℂ (H →L[ℂ] H)).subtypeL.comp φ)
    (isCompleteContraction_comp (isCompleteContraction_subtypeL _) hφ)
  exact ⟨ψ.codRestrict ⊤ fun _ ↦ Submodule.mem_top,
    isCompleteContraction_codRestrict ⊤ _ hψ_cc, fun x ↦ Subtype.ext (hψ_ext x)⟩

private lemma extend_of_cc_idempotent {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {E : Submodule ℂ (H →L[ℂ] H)} {P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)}
    (hP_cc : P.IsCompleteContraction ℂ) (hP_idem : P.comp P = P)
    (hP_range : LinearMap.range P.toLinearMap = E) {A B : Submodule ℂ (K →L[ℂ] K)} (hAB : A ≤ B)
    (φ : A →L[ℂ] E) (hφ : φ.IsCompleteContraction ℂ) :
    ∃ φ' : B →L[ℂ] E, φ'.IsCompleteContraction ℂ ∧ ∀ x : A, φ' ⟨x.val, hAB x.property⟩ = φ x := by
  obtain ⟨ψ, hψ_cc, hψ_ext⟩ := exists_isCompleteContraction_extension hAB (E.subtypeL.comp φ)
    (isCompleteContraction_comp (isCompleteContraction_subtypeL E) hφ)
  have hmem (b : B) : P (ψ b) ∈ E := hP_range ▸ ⟨ψ b, rfl⟩
  refine ⟨(P.comp ψ).codRestrict E hmem,
    isCompleteContraction_codRestrict E hmem (isCompleteContraction_comp hP_cc hψ_cc), fun x ↦ ?_⟩
  ext1; change P (ψ ⟨x.val, hAB x.property⟩) = (φ x).val; rw [hψ_ext x]
  obtain ⟨S, hS⟩ : ∃ S : H →L[ℂ] H, P S = (φ x).val := hP_range ▸ (φ x).property
  change P (φ x).val = (φ x).val; rw [← hS]
  exact congrArg (fun f : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) ↦ f S) hP_idem

/-- An operator subspace `E ≤ (H →L[ℂ] H)` is injective if and only if it is the range of a
completely contractive idempotent projection `φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)`. -/
theorem isInjectiveOpSpace_iff_exists_cc_idempotent.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : Submodule ℂ (H →L[ℂ] H)) :
    E.IsInjectiveOpSpace ↔ ∃ φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      φ.IsCompleteContraction ℂ ∧ φ.comp φ = φ ∧ LinearMap.range φ.toLinearMap = E := by
  refine ⟨fun hE ↦ ?_, fun ⟨_, hP_cc, hP_idem, hP_range⟩ K _ _ _ A B hAB φ hφ ↦
    extend_of_cc_idempotent hP_cc hP_idem hP_range hAB φ hφ⟩
  have hid : (ContinuousLinearMap.id ℂ E).IsCompleteContraction ℂ :=
    ContinuousLinearMap.isCompleteContraction_iff _ |>.mpr ContinuousLinearMap.ecbNorm_id_le
  obtain ⟨φ', hφ'_cc, hφ'_ext⟩ := hE H E ⊤ le_top (ContinuousLinearMap.id ℂ E) hid
  let toTop := (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).codRestrict ⊤ fun _ ↦ Submodule.mem_top
  have htoTop_cc : toTop.IsCompleteContraction ℂ := isCompleteContraction_codRestrict ⊤ _ <|
    ContinuousLinearMap.isCompleteContraction_iff _ |>.mpr ContinuousLinearMap.ecbNorm_id_le
  let φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := E.subtypeL.comp (φ'.comp toTop)
  refine ⟨φ, isCompleteContraction_comp (isCompleteContraction_subtypeL E)
    (isCompleteContraction_comp hφ'_cc htoTop_cc),
    ContinuousLinearMap.ext fun T ↦ congrArg Subtype.val (hφ'_ext ⟨φ T, (φ'
        (toTop T)).property⟩), ?_⟩
  ext T; exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ (φ' (toTop S)).property,
    fun hT ↦ ⟨T, congrArg Subtype.val (hφ'_ext ⟨T, hT⟩)⟩⟩

/-- Universe-polymorphic extension property of an injective concrete operator space `E`. -/
theorem IsInjectiveOpSpace.extend_universe.{u, v} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {E : Submodule ℂ (H →L[ℂ] H)}
    (hE : E.IsInjectiveOpSpace) (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : Submodule ℂ (K →L[ℂ] K)) (hAB : A ≤ B) (φ : A →L[ℂ] E)
    (hφ : φ.IsCompleteContraction ℂ) :
    ∃ φ' : B →L[ℂ] E, φ'.IsCompleteContraction ℂ ∧ ∀ x : A, φ' ⟨x.val, hAB x.property⟩ = φ x := by
  obtain ⟨_, hP_cc, hP_idem, hP_range⟩ := (isInjectiveOpSpace_iff_exists_cc_idempotent E).mp hE
  exact extend_of_cc_idempotent hP_cc hP_idem hP_range hAB φ hφ

/-- Any unital C⋆-subalgebra inclusion `ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)` admitting a C⋆-conditional
expectation `E : TauCeti.CStarConditionalExpectation ι` has injective range as a concrete operator
space. -/
theorem isInjectiveOpSpace_range_of_cstarConditionalExpectation.{u} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (E : TauCeti.CStarConditionalExpectation ι) :
    (LinearMap.range ι.toLinearMap).IsInjectiveOpSpace := by
  let _ : OperatorSpace ℂ B := CStarAlgebra.instOperatorSpace
  have _ : CStarAlgebra.IsCStarOperatorSpace B := ⟨rfl⟩
  rw [isInjectiveOpSpace_iff_exists_cc_idempotent]
  let ι₀ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H) := ι.toNonUnitalStarAlgHom
  let P := ι₀.toContinuousLinearMap.comp E.toContinuousLinearMap
  refine ⟨P, isCompleteContraction_comp ι₀.isCompleteContraction_toContinuousLinearMap
    E.isCompleteContraction_toContinuousLinearMap,
    ContinuousLinearMap.ext fun T ↦ by simp [P, ι₀, E.map_inclusion], ?_⟩
  ext T; exact ⟨fun ⟨S, hS⟩ ↦ ⟨E S, by simpa [P, ι₀] using hS⟩,
    fun ⟨b, hb⟩ ↦ ⟨ι b, by rw [← hb]; simp [P, ι₀, E.map_inclusion]⟩⟩

private lemma opNorm_le_one_of_isCompleteContraction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace ℂ F]
    {P : E →L[ℂ] F} (hP : P.IsCompleteContraction ℂ) : ‖P‖ ≤ 1 := by
  rw [ContinuousLinearMap.isCompleteContraction_iff] at hP
  exact_mod_cast P.nnnorm_le_ecbNorm.trans hP

private lemma toEuclideanRectCLM_ofLp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (α : Matrix m n ℂ) (v : EuclideanSpace ℂ n) (i : m) :
    (Matrix.toEuclideanRectCLM α v).ofLp i = ∑ j, α i j * v.ofLp j := by
  change (Matrix.toLpLin 2 2 α v).ofLp i = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Negative witness for `Submodule.IsInjectiveOpSpace`: on `H = EuclideanSpace ℂ (Fin 2)`, the
$2$-dimensional upper-triangular Toeplitz subspace `span ℂ {1, E₀₁}` is not injective. -/
theorem exists_not_isInjectiveOpSpace :
    ∃ E : Submodule ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ¬ E.IsInjectiveOpSpace := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let E₀₁ : H₂ →L[ℂ] H₂ := Matrix.toEuclideanRectCLM (Matrix.single 0 1 (1 : ℂ))
  let E₁₀ : H₂ →L[ℂ] H₂ := Matrix.toEuclideanRectCLM (Matrix.single 1 0 (1 : ℂ))
  let E : Submodule ℂ (H₂ →L[ℂ] H₂) := Submodule.span ℂ ({1, E₀₁} : Set (H₂ →L[ℂ] H₂))
  refine ⟨E, fun hE ↦ ?_⟩
  obtain ⟨P, hP_cc, hP_idem, hP_range⟩ := (isInjectiveOpSpace_iff_exists_cc_idempotent E).mp hE
  have hP_norm : ‖P‖ ≤ 1 := opNorm_le_one_of_isCompleteContraction hP_cc
  have hP_fix : ∀ T ∈ E, P T = T := fun T hT ↦ by
    obtain ⟨S, rfl⟩ := hP_range ▸ hT
    exact congrArg (fun f : (H₂ →L[ℂ] H₂) →L[ℂ] (H₂ →L[ℂ] H₂) ↦ f S) hP_idem
  have hP_one : P 1 = 1 := hP_fix 1 (Submodule.subset_span (by simp))
  have hP_E₀₁ : P E₀₁ = E₀₁ := hP_fix E₀₁ (Submodule.subset_span (by simp))
  obtain ⟨c, d, hPE₁₀⟩ := Submodule.mem_span_pair.mp (hP_range ▸ ⟨E₁₀, rfl⟩ : P E₁₀ ∈ E)
  let vec (a b : ℂ) : H₂ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)
  have hvec_sq (a b : ℂ) : ‖vec a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [vec]
  have hE₀₁_ofLp (v : H₂) (i : Fin 2) : (E₀₁ v).ofLp i = if i = 0 then v.ofLp 1 else 0 := by
    rw [toEuclideanRectCLM_ofLp, Fin.sum_univ_two]; fin_cases i <;> simp
  have hE₁₀_ofLp (v : H₂) (i : Fin 2) : (E₁₀ v).ofLp i = if i = 1 then v.ofLp 0 else 0 := by
    rw [toEuclideanRectCLM_ofLp, Fin.sum_univ_two]; fin_cases i <;> simp
  let e₀ : H₂ := vec 1 0; let e₁ : H₂ := vec 0 1
  have he₁_norm : ‖e₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [e₁, hvec_sq])
  have hE₀₁_e₀ : E₀₁ e₀ = 0 := by ext i; rw [hE₀₁_ofLp]; fin_cases i <;> simp [e₀, vec]
  have hE₀₁_e₁ : E₀₁ e₁ = e₀ := by ext i; rw [hE₀₁_ofLp]; fin_cases i <;> simp [e₀, e₁, vec]
  have hshift_norm (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ‖E₀₁ + ζ • E₁₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hv0 : ((E₀₁ + ζ • E₁₀) v).ofLp 0 = v.ofLp 1 := by
      change (E₀₁ v).ofLp 0 + ζ * (E₁₀ v).ofLp 0 = _; simp [hE₀₁_ofLp, hE₁₀_ofLp]
    have hv1 : ((E₀₁ + ζ • E₁₀) v).ofLp 1 = ζ * v.ofLp 0 := by
      change (E₀₁ v).ofLp 1 + ζ * (E₁₀ v).ofLp 1 = _; simp [hE₀₁_ofLp, hE₁₀_ofLp]
    rw [hv0, hv1, norm_mul, hζ, one_mul, add_comm]
  have hcd_bound (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ‖1 + ζ * d‖ ^ 2 + ‖ζ * c‖ ^ 2 ≤ 1 := by
    have hle1 : ‖P (E₀₁ + ζ • E₁₀)‖ ≤ 1 := (P.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP_norm).trans (hshift_norm ζ hζ))
    have hval : P (E₀₁ + ζ • E₁₀) e₁ = vec (1 + ζ * d) (ζ * c) := by
      rw [map_add, map_smul, hP_E₀₁, ← hPE₁₀]
      simp only [add_apply, smul_apply, one_apply_eq_self, hE₀₁_e₁]; ext i
      change e₀.ofLp i + ζ * (c * e₁.ofLp i + d * e₀.ofLp i) = _; fin_cases i <;> simp [e₀, e₁, vec]
    have h := (P (E₀₁ + ζ • E₁₀)).le_opNorm e₁; rw [he₁_norm, mul_one] at h
    have hle2 := (pow_le_pow_left₀ (norm_nonneg _) (h.trans hle1) 2).trans_eq (one_pow 2)
    rwa [hval, hvec_sq] at hle2
  let ζ : ℂ := if d = 0 then 1 else star d / (‖d‖ : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    by_cases hd : d = 0; · simp [ζ, hd]
    · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd; simp only [ζ, hd, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_star, div_self hpos.ne']
  have hζd : 1 + ζ * d = ((1 + ‖d‖ : ℝ) : ℂ) := by
    by_cases hd : d = 0; · simp [ζ, hd]
    · have hpos : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)
      have hdm : star d * d = (‖d‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.star_def, Complex.mul_conj']
      simp only [ζ, hd, ↓reduceIte, div_mul_eq_mul_div, hdm]; push_cast; field_simp [hpos]
  have hcd_main := hcd_bound ζ hζ
  rw [hζd, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖d‖),
    norm_mul, hζ, one_mul] at hcd_main
  have hc_zero : c = 0 := norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg d, norm_nonneg c]) (norm_nonneg c))
  have hd_zero : d = 0 := norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg d, norm_nonneg c]) (norm_nonneg d))
  have hPE₁₀_zero : P E₁₀ = 0 := by rw [← hPE₁₀, hc_zero, hd_zero, zero_smul, zero_smul, add_zero]
  let U : H₂ →L[ℂ] H₂ := 1 + E₀₁ - E₁₀
  have hU_norm : ‖U‖ ≤ √2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hu0 : (U v).ofLp 0 = v.ofLp 0 + v.ofLp 1 := by
      change v.ofLp 0 + (E₀₁ v).ofLp 0 - (E₁₀ v).ofLp 0 = _; simp [hE₀₁_ofLp, hE₁₀_ofLp]
    have hu1 : (U v).ofLp 1 = v.ofLp 1 - v.ofLp 0 := by
      change v.ofLp 1 + (E₀₁ v).ofLp 1 - (E₁₀ v).ofLp 1 = _; simp [hE₀₁_ofLp, hE₁₀_ofLp]
    rw [hu0, hu1, add_comm (v.ofLp 0) (v.ofLp 1)]
    linarith [parallelogram_law_with_norm ℂ (v.ofLp 1) (v.ofLp 0)]
  have hPU_eq : P U = 1 + E₀₁ := by simp [U, map_sub, map_add, hP_one, hP_E₀₁, hPE₁₀_zero]
  let w : H₂ := vec 1 1; have hw_sq : ‖w‖ ^ 2 = 2 := by rw [hvec_sq]; norm_num
  have hPUw_sq : ‖P U w‖ ^ 2 = 5 := by
    have hval : P U w = vec 2 1 := by
      rw [hPU_eq, show w = e₀ + e₁ from by
        ext i; change w.ofLp i = e₀.ofLp i + e₁.ofLp i; fin_cases i <;> simp [w, e₀, e₁, vec]]
      simp only [add_apply, one_apply_eq_self, map_add, hE₀₁_e₀, hE₀₁_e₁, add_zero]
      ext i; change e₀.ofLp i + (e₁.ofLp i + e₀.ofLp i) = (vec 2 1).ofLp i
      fin_cases i; · simp [e₀, e₁, vec]; norm_num
      · simp [e₀, e₁, vec]
    rw [hval, hvec_sq]; norm_num
  have h2 : ‖P U‖ ≤ √2 :=
    (P.le_opNorm U).trans ((mul_le_of_le_one_left (norm_nonneg _) hP_norm).trans hU_norm)
  have hsq1 : ‖P U‖ ^ 2 ≤ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mpr h2).trans_eq (Real.sq_sqrt zero_le_two)
  have hle_final : ‖P U w‖ ^ 2 ≤ 4 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) ((P U).le_opNorm w) 2
    rw [mul_pow, hw_sq] at hp; nlinarith [norm_nonneg (P U)]
  linarith

end Injective

section Rigid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]

/-- An inclusion `A ≤ B` of `ℂ`-submodules of an operator space `E` is rigid if every completely
contractive endomorphism `θ : B →L[ℂ] B` fixing `A` pointwise equals the identity on `B`. -/
def IsRigidOpInclusion (A B : Submodule ℂ E) : Prop :=
  A ≤ B ∧ ∀ θ : B →L[ℂ] B, θ.IsCompleteContraction ℂ →
    (∀ x : B, x.val ∈ A → θ x = x) → θ = ContinuousLinearMap.id ℂ B

/-- Definitional characterization of `Submodule.IsRigidOpInclusion`. -/
theorem isRigidOpInclusion_def (A B : Submodule ℂ E) :
    A.IsRigidOpInclusion B ↔ A ≤ B ∧ ∀ θ : B →L[ℂ] B, θ.IsCompleteContraction ℂ →
      (∀ x : B, x.val ∈ A → θ x = x) → θ = ContinuousLinearMap.id ℂ B := Iff.rfl

/-- Characterization of `Submodule.IsRigidOpInclusion`. -/
@[simp, grind =] theorem isRigidOpInclusion_iff (A B : Submodule ℂ E) :
    A.IsRigidOpInclusion B ↔ A ≤ B ∧ ∀ θ : B →L[ℂ] B, θ.IsCompleteContraction ℂ →
      (∀ x : B, x.val ∈ A → θ x = x) → θ = ContinuousLinearMap.id ℂ B := Iff.rfl

/-- Inclusion `A ≤ B` extracted from `A.IsRigidOpInclusion B`. -/
theorem IsRigidOpInclusion.le {A B : Submodule ℂ E} (h : A.IsRigidOpInclusion B) : A ≤ B := h.1

/-- Positive witness for `Submodule.IsRigidOpInclusion`: the identity inclusion `B ≤ B` is
always rigid (in particular on nontrivial spaces such as `ℂ`). -/
theorem isRigidOpInclusion_self (B : Submodule ℂ E) : B.IsRigidOpInclusion B :=
  ⟨le_rfl, fun _ _ hfix ↦ ContinuousLinearMap.ext fun x ↦ hfix x x.property⟩

/-- Negative witness for `Submodule.IsRigidOpInclusion`: on any nontrivial operator space `E`,
the inclusion `⊥ ≤ ⊤` is not rigid (witnessed by the zero endomorphism `0 : ⊤ →L[ℂ] ⊤`). -/
theorem not_isRigidOpInclusion_bot_top [Nontrivial E] :
    ¬ (⊥ : Submodule ℂ E).IsRigidOpInclusion ⊤ := fun h ↦ by
  have h0_cc : (0 : (⊤ : Submodule ℂ E) →L[ℂ] (⊤ : Submodule ℂ E)).IsCompleteContraction ℂ := by
    rw [ContinuousLinearMap.isCompleteContraction_iff, ContinuousLinearMap.ecbNorm_zero]
    exact zero_le_one
  have h0_fix (x : (⊤ : Submodule ℂ E)) (hx : x.val ∈ (⊥ : Submodule ℂ E)) :
      (0 : (⊤ : Submodule ℂ E) →L[ℂ] (⊤ : Submodule ℂ E)) x = x := by
    rw [show x = 0 from Subtype.ext ((Submodule.mem_bot ℂ).mp hx), map_zero]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact hv (by simpa using (congrArg (fun f : (⊤ : Submodule ℂ E) →L[ℂ] (⊤ : Submodule ℂ E) ↦
    (f ⟨v, Submodule.mem_top⟩).val) (h.2 0 h0_cc h0_fix)).symm)

end Rigid

end Submodule

end
