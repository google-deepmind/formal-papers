module

public import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Combinatorics.Young.Addable
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew

/-!
# Complex Unitary Specht Realizations, Branch Invariance, and Young Sparsity

This module constructs the canonical complex Young orthogonal unitary realization
`Nat.Partition.spechtUnitaryRep` of $S_n$ on
`EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))` by complexifying
`TauCeti.spechtOrthogonalRep`. It establishes unitarity, adjoint inversion, equivalence with
`TauCeti.spechtModuleℂ`, irreducibility, pairwise inequivalence, and completeness over $S_n$,
diagonal self-adjoint action and joint spectral simplicity of Jucys–Murphy elements,
$S_{n-1}$-branch block-diagonality across distinct last-entry corners, Young's axial-distance
diagonal formula, and Young's sharp $2$-sparse column bound for adjacent transpositions.

## Main declarations

* `Nat.Partition.spechtUnitaryRep`, `Nat.Partition.spechtUnitaryRep_def`,
  `Nat.Partition.toMatrix_spechtUnitaryRep`, `Nat.Partition.spechtUnitaryRep_basisFun`:
  complex Young orthogonal unitary realization of $S_n$ and its matrix/basis action.
* `Nat.Partition.spechtUnitaryRep_isUnitary`, `Nat.Partition.inner_spechtUnitaryRep_left`,
  `Nat.Partition.adjoint_spechtUnitaryRep`, `Nat.Partition.spechtUnitaryRep_inv_eq_adjoint`:
  unitarity and Hilbert-space adjoint inversion $\rho_\lambda(g)^* = \rho_\lambda(g^{-1})$.
* `Nat.Partition.nonempty_equiv_spechtUnitaryRep`, `Nat.Partition.character_spechtUnitaryRep`,
  `Nat.Partition.instIsIrreducibleSpechtUnitaryRep`,
  `Nat.Partition.isEmpty_equiv_spechtUnitaryRep_of_ne`,
  `Nat.Partition.pairwise_isEmpty_equiv_spechtUnitaryRep`,
  `Nat.Partition.existsUnique_equiv_spechtUnitaryRep_of_isIrreducible`,
  `Nat.Partition.exists_equiv_spechtUnitaryRep_of_isIrreducible`: Specht equivalence, character,
  irreducibility, pairwise inequivalence, and completeness over $S_n$.
* `Nat.Partition.spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun`,
  `Nat.Partition.spechtUnitaryRep_asAlgebraHom_jucysMurphy_single`,
  `Nat.Partition.inner_spechtUnitaryRep_asAlgebraHom_jucysMurphy_left`,
  `Nat.Partition.eq_of_spechtUnitaryRep_jucysMurphy_eigenvalues_eq`: diagonalization,
  self-adjointness, and joint spectral simplicity of Jucys–Murphy elements.
* `Nat.Partition.spechtUnitaryRep_finCastSuccHom_inner_eq_zero_of_last_cell_ne`,
  `Nat.Partition.spechtUnitaryRep_swap_succ_diag_inner`,
  `Nat.Partition.card_support_spechtUnitaryRep_swap_succ_le_two`,
  `Nat.Partition.one_le_card_support_spechtUnitaryRep_swap_succ`,
  `Nat.Partition.card_support_spechtUnitaryRep_swap_succ_singletonSecondRow_one`:
  $S_{n-1}$-branch invariance, axial-distance diagonal, and sharp $2$-sparsity of swaps.

## References

* Armando Bellante, Martin Plávala, Alessandro Luongo, *The Generalized Skew Spectrum of
  Graphs*, arXiv:2505.23609 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace MonoidAlgebra TensorProduct

namespace Nat.Partition

open TauCeti

/-! ### 1. Complex Young Orthogonal Unitary Realization and Adjoint Inversion -/

private lemma toMatrix_basisFun_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : Module.End ℝ (EuclideanSpace ℝ κ)) (i j : κ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun κ ℝ).toBasis
      (EuclideanSpace.basisFun κ ℝ).toBasis f i j =
      ⟪EuclideanSpace.basisFun κ ℝ i, f (EuclideanSpace.basisFun κ ℝ j)⟫_ℝ := by
  let b := EuclideanSpace.basisFun κ ℝ
  rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]

private noncomputable def spechtUnitaryMatrix {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n)) :
    Matrix (StandardYoungTableau (YoungDiagram.ofPartition lam))
      (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ :=
  (LinearMap.toMatrix
    (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
    (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
    (spechtOrthogonalRep lam g)).map Complex.ofReal

/-- **Complex Young orthogonal unitary realization**: the complex unitary representation of $S_n$
on `EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))` obtained by
complexifying the matrix of `TauCeti.spechtOrthogonalRep lam` in the standard basis. -/
noncomputable def spechtUnitaryRep {n : ℕ} (lam : n.Partition) :
    Representation ℂ (Equiv.Perm (Fin n))
      (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) where
  toFun g := Matrix.toLin
    (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
    (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
    (spechtUnitaryMatrix lam g)
  map_one' := by
    classical
    simp only [spechtUnitaryMatrix, map_one]
    rw [show (1 : Module.End ℝ _) = LinearMap.id from rfl, LinearMap.toMatrix_id]
    ext T x; simp
  map_mul' g h := by
    classical
    let bℝ := (EuclideanSpace.basisFun
      (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
    simp only [spechtUnitaryMatrix, map_mul]
    rw [show (spechtOrthogonalRep lam g * spechtOrthogonalRep lam h : Module.End ℝ _) =
      spechtOrthogonalRep lam g ∘ₗ spechtOrthogonalRep lam h from rfl,
      LinearMap.toMatrix_comp _ bℝ]
    have hmul : ((LinearMap.toMatrix bℝ bℝ (spechtOrthogonalRep lam g) *
          LinearMap.toMatrix bℝ bℝ (spechtOrthogonalRep lam h)).map Complex.ofReal) =
        (LinearMap.toMatrix bℝ bℝ (spechtOrthogonalRep lam g)).map Complex.ofReal *
          (LinearMap.toMatrix bℝ bℝ (spechtOrthogonalRep lam h)).map Complex.ofReal := by
      ext T₁ T₂; simp [Matrix.mul_apply]
    rw [hmul, Matrix.toLin_mul _ (EuclideanSpace.basisFun _ ℂ).toBasis]; rfl

/-- Defining equation for `Nat.Partition.spechtUnitaryRep`. -/
theorem spechtUnitaryRep_def {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    lam.spechtUnitaryRep g = Matrix.toLin
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      ((LinearMap.toMatrix
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
        (spechtOrthogonalRep lam g)).map Complex.ofReal) := by rfl

/-- In `EuclideanSpace.basisFun _ ℂ`, the matrix of `lam.spechtUnitaryRep g` is the complexified
matrix of `TauCeti.spechtOrthogonalRep lam g`. -/
@[simp, grind =]
theorem toMatrix_spechtUnitaryRep {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n))
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
      (lam.spechtUnitaryRep g) T₁ T₂ =
      ((LinearMap.toMatrix
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
        (spechtOrthogonalRep lam g) T₁ T₂ : ℝ) : ℂ) := by
  change LinearMap.toMatrix _ _ (Matrix.toLin _ _ (spechtUnitaryMatrix lam g)) T₁ T₂ = _
  rw [LinearMap.toMatrix_toLin]; rfl

/-- Action of `lam.spechtUnitaryRep g` on a standard basis vector `e_T`. -/
theorem spechtUnitaryRep_basisFun {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n))
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    lam.spechtUnitaryRep g
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
      ∑ T' : StandardYoungTableau (YoungDiagram.ofPartition lam),
        ((LinearMap.toMatrix
          (EuclideanSpace.basisFun
            (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
          (EuclideanSpace.basisFun
            (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
          (spechtOrthogonalRep lam g) T' T : ℝ) : ℂ) •
          EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T' := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  conv_lhs => rw [← bℂ.sum_repr' (lam.spechtUnitaryRep g (bℂ T))]
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  have hmat := toMatrix_spechtUnitaryRep lam g T' T
  rw [LinearMap.toMatrix_apply, bℂ.coe_toBasis, bℂ.coe_toBasis_repr_apply,
    bℂ.repr_apply_apply] at hmat
  rw [hmat]

/-- Every permutation acts as a unitary isometry in `lam.spechtUnitaryRep`. -/
@[simp]
theorem spechtUnitaryRep_isUnitary {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n))
    (x y : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    ⟪lam.spechtUnitaryRep g x, lam.spechtUnitaryRep g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  classical
  let κ := StandardYoungTableau (YoungDiagram.ofPartition lam)
  let bℝ := EuclideanSpace.basisFun κ ℝ; let bℂ := EuclideanSpace.basisFun κ ℂ
  have hbℂ := orthonormal_iff_ite.mp bℂ.orthonormal
  have hbℝ := orthonormal_iff_ite.mp bℝ.orthonormal
  have hbasis : ∀ T₁ T₂ : κ,
      ⟪lam.spechtUnitaryRep g (bℂ T₁), lam.spechtUnitaryRep g (bℂ T₂)⟫_ℂ = ⟪bℂ T₁, bℂ T₂⟫_ℂ :=
    fun T₁ T₂ ↦ by
      have hexpℂ : ∀ T : κ, lam.spechtUnitaryRep g (bℂ T) =
          ∑ T' : κ, (⟪bℝ T', spechtOrthogonalRep lam g (bℝ T)⟫_ℝ : ℂ) • bℂ T' := fun T ↦ by
        rw [spechtUnitaryRep_basisFun]
        exact Finset.sum_congr rfl fun T' _ ↦ by rw [toMatrix_basisFun_apply]
      rw [hexpℂ T₁, hexpℂ T₂, sum_inner]
      have hrow : ∀ T' : κ,
          ⟪(⟪bℝ T', spechtOrthogonalRep lam g (bℝ T₁)⟫_ℝ : ℂ) • bℂ T',
            ∑ S : κ, (⟪bℝ S, spechtOrthogonalRep lam g (bℝ T₂)⟫_ℝ : ℂ) • bℂ S⟫_ℂ =
          ((⟪bℝ T', spechtOrthogonalRep lam g (bℝ T₁)⟫_ℝ *
            ⟪bℝ T', spechtOrthogonalRep lam g (bℝ T₂)⟫_ℝ : ℝ) : ℂ) := fun T' ↦ by
        rw [inner_sum, Finset.sum_eq_single T']
        · rw [inner_smul_left, inner_smul_right, hbℂ T' T', Complex.conj_ofReal,
            Complex.ofReal_mul]; simp
        · intro S _ hne
          rw [inner_smul_left, inner_smul_right, hbℂ T' S,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ T') hmem
      rw [Finset.sum_congr rfl fun T' _ ↦ hrow T', ← Complex.ofReal_sum]
      have horth := spechtOrthogonalRep_isOrthogonal lam g (bℝ T₁) (bℝ T₂)
      conv_lhs at horth =>
        rw [← bℝ.sum_repr' (spechtOrthogonalRep lam g (bℝ T₁)),
          ← bℝ.sum_repr' (spechtOrthogonalRep lam g (bℝ T₂)), sum_inner]
      have hrowℝ : ∀ T' : κ,
          ⟪⟪bℝ T', spechtOrthogonalRep lam g (bℝ T₁)⟫_ℝ • bℝ T',
            ∑ S : κ, ⟪bℝ S, spechtOrthogonalRep lam g (bℝ T₂)⟫_ℝ • bℝ S⟫_ℝ =
          ⟪bℝ T', spechtOrthogonalRep lam g (bℝ T₁)⟫_ℝ *
            ⟪bℝ T', spechtOrthogonalRep lam g (bℝ T₂)⟫_ℝ := fun T' ↦ by
        rw [inner_sum, Finset.sum_eq_single T']
        · rw [inner_smul_left, inner_smul_right, hbℝ T' T']; simp
        · intro S _ hne
          rw [inner_smul_left, inner_smul_right, hbℝ T' S,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ T') hmem
      rw [Finset.sum_congr rfl fun T' _ ↦ hrowℝ T'] at horth
      rw [horth, hbℝ, hbℂ]; by_cases hTT : T₁ = T₂ <;> simp [hTT]
  nth_rewrite 1 [← bℂ.sum_repr' x]; nth_rewrite 1 [← bℂ.sum_repr' y]
  nth_rewrite 2 [← bℂ.sum_repr' x]; nth_rewrite 2 [← bℂ.sum_repr' y]
  simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hbasis]

/-- Inner-product adjoint identity for `lam.spechtUnitaryRep`: moving `lam.spechtUnitaryRep g`
across the inner product inverts `g`. -/
theorem inner_spechtUnitaryRep_left {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n))
    (x y : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    ⟪lam.spechtUnitaryRep g x, y⟫_ℂ = ⟪x, lam.spechtUnitaryRep g⁻¹ y⟫_ℂ := by
  rw [← spechtUnitaryRep_isUnitary lam g⁻¹ (lam.spechtUnitaryRep g x) y,
    ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_eq_id, LinearMap.id_apply]

/-- Algebraic Hilbert-space adjoint of `lam.spechtUnitaryRep g` equals
`lam.spechtUnitaryRep g⁻¹`. -/
@[simp]
theorem adjoint_spechtUnitaryRep {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    LinearMap.adjoint (lam.spechtUnitaryRep g) = lam.spechtUnitaryRep g⁻¹ := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_spechtUnitaryRep_left]

/-- Continuous-linear Hilbert-space adjoint of `lam.spechtUnitaryRep g` equals
`lam.spechtUnitaryRep g⁻¹`. -/
@[simp]
theorem spechtUnitaryRep_inv_eq_adjoint {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (lam.spechtUnitaryRep g)) =
      LinearMap.toContinuousLinearMap (lam.spechtUnitaryRep g⁻¹) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]; exact inner_spechtUnitaryRep_left lam g x y

/-! ### 2. Equivalence with `spechtModuleℂ`, Irreducibility, and Completeness -/

/-- `lam.spechtUnitaryRep` is equivalent to the complex Specht module
`TauCeti.spechtModuleℂ lam`. -/
theorem nonempty_equiv_spechtUnitaryRep {n : ℕ} (lam : n.Partition) :
    Nonempty ((lam.spechtUnitaryRep).Equiv (spechtModuleℂ lam).ρ) := by
  classical
  let κ := StandardYoungTableau (YoungDiagram.ofPartition lam)
  let bℝ := EuclideanSpace.basisFun κ ℝ; let bℂ := EuclideanSpace.basisFun κ ℂ
  let bTen : Module.Basis κ ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ κ) := bℝ.toBasis.baseChange ℂ
  let eBase : (ℂ ⊗[ℝ] EuclideanSpace ℝ κ) ≃ₗ[ℂ] EuclideanSpace ℂ κ :=
    bTen.equiv bℂ.toBasis (Equiv.refl κ)
  have heBase_tmul : ∀ T : κ, eBase ((1 : ℂ) ⊗ₜ[ℝ] bℝ T) = bℂ T := fun T ↦ by
    have hb : bTen T = (1 : ℂ) ⊗ₜ[ℝ] bℝ T := by simp [bTen]
    rw [← hb]; simp [eBase]
  have heBase_inter : ∀ g : Equiv.Perm (Fin n),
      eBase.toLinearMap ∘ₗ Representation.baseChange ℂ (spechtOrthogonalRep lam) g =
        lam.spechtUnitaryRep g ∘ₗ eBase.toLinearMap := fun g ↦ by
    refine bTen.ext fun T ↦ ?_
    have hb : bTen T = (1 : ℂ) ⊗ₜ[ℝ] bℝ T := by simp [bTen]
    rw [hb, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      heBase_tmul T, Representation.baseChange_apply, LinearMap.baseChange_tmul,
      spechtUnitaryRep_basisFun]
    have hexp : spechtOrthogonalRep lam g (bℝ T) =
        ∑ T' : κ, LinearMap.toMatrix bℝ.toBasis bℝ.toBasis (spechtOrthogonalRep lam g) T' T •
          bℝ T' := by
      conv_lhs => rw [← bℝ.sum_repr' (spechtOrthogonalRep lam g (bℝ T))]
      exact Finset.sum_congr rfl fun T' _ ↦ by rw [toMatrix_basisFun_apply]
    rw [hexp, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun T' _ ↦ ?_
    set r : ℝ := LinearMap.toMatrix bℝ.toBasis bℝ.toBasis (spechtOrthogonalRep lam g) T' T
    rw [TensorProduct.tmul_smul,
      show r • ((1 : ℂ) ⊗ₜ[ℝ] bℝ T') = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] bℝ T') from
        algebra_compatible_smul ℂ r _, map_smul, heBase_tmul T']
  let eq1 : (Representation.baseChange ℂ (spechtOrthogonalRep lam)).Equiv lam.spechtUnitaryRep :=
    Representation.Equiv.mk eBase heBase_inter
  obtain ⟨eℝ⟩ := nonempty_equiv_spechtOrthogonalRep lam
  suffices ∀ (Xℝ : FDRep ℝ (Equiv.Perm (Fin n))) (Xℂ : FDRep ℂ (Equiv.Perm (Fin n))),
      Xℝ = FDRep.of (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ) →
      Xℂ = FDRep.of (Representation.baseChange ℂ (spechtModule (R := ℚ) lam).ρ) →
      (spechtOrthogonalRep lam).Equiv Xℝ.ρ → Nonempty (lam.spechtUnitaryRep.Equiv Xℂ.ρ) from
    this (spechtModuleℝ lam) (spechtModuleℂ lam) (spechtModuleℝ_def lam)
      (spechtModuleℂ_def lam) eℝ
  rintro _ _ rfl rfl eℝ'
  let eq2 := Representation.Equiv.baseChange (A := ℂ) eℝ'
  let M := (spechtModule (R := ℚ) lam).V
  let eCancel : (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] M)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] M) :=
    (TensorProduct.AlgebraTensorModule.assoc ℚ ℝ ℂ ℂ ℝ M).symm.trans
      (TensorProduct.AlgebraTensorModule.congr
        (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ) (LinearEquiv.refl ℚ M))
  let eq3 : (Representation.baseChange ℂ
      (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ)).Equiv
      (Representation.baseChange ℂ (spechtModule (R := ℚ) lam).ρ) :=
    Representation.Equiv.mk eCancel fun g ↦ LinearMap.ext fun z ↦ by
      change eCancel (Representation.baseChange ℂ
        (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ) g z) =
        Representation.baseChange ℂ (spechtModule (R := ℚ) lam).ρ g (eCancel z)
      induction z with
      | tmul c w =>
        induction w with
        | tmul r m => simp [eCancel, Representation.baseChange_apply, LinearMap.baseChange_tmul]
        | add w₁ w₂ hw₁ hw₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hw₁, hw₂]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  exact ⟨eq1.symm.trans (eq2.trans eq3)⟩

/-- Character of `lam.spechtUnitaryRep` equals the integer-valued Specht character
`(spechtChar lam g : ℂ)`. -/
theorem character_spechtUnitaryRep {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    lam.spechtUnitaryRep.character g = (spechtChar lam g : ℂ) := by
  obtain ⟨e⟩ := nonempty_equiv_spechtUnitaryRep lam
  rw [← character_spechtModuleℂ_intCast lam g, ← FDRep.character_ρ, Representation.character,
    Representation.character]
  have hconj : (spechtModuleℂ lam).ρ g = e.toLinearEquiv.conj (lam.spechtUnitaryRep g) := by
    ext y
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply]
    have happ := LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm y)
    change e.toLinearEquiv (lam.spechtUnitaryRep g (e.toLinearEquiv.symm y)) =
      (spechtModuleℂ lam).ρ g (e.toLinearEquiv (e.toLinearEquiv.symm y)) at happ
    rw [e.toLinearEquiv.apply_symm_apply] at happ
    exact happ.symm
  rw [hconj, LinearMap.trace_conj']

/-- `lam.spechtUnitaryRep` is an irreducible complex representation of $S_n$. -/
instance instIsIrreducibleSpechtUnitaryRep {n : ℕ} (lam : n.Partition) :
    lam.spechtUnitaryRep.IsIrreducible := by
  obtain ⟨e⟩ := nonempty_equiv_spechtUnitaryRep lam
  have hirr : Representation.IsIrreducible (spechtModuleℂ lam).ρ :=
    (FDRep.simple_iff_isIrreducible (spechtModuleℂ lam)).mp inferInstance
  exact Representation.isIrreducible_of_linearEquiv e.symm.toLinearEquiv
    (fun g x ↦ LinearMap.congr_fun (e.symm.isIntertwining' g) x) hirr

/-- `spechtUnitaryRep` representations for distinct partitions are inequivalent. -/
theorem isEmpty_equiv_spechtUnitaryRep_of_ne {n : ℕ} {lam mu : n.Partition} (h : lam ≠ mu) :
    IsEmpty (lam.spechtUnitaryRep.Equiv mu.spechtUnitaryRep) := by
  refine ⟨fun psi ↦ h ?_⟩
  obtain ⟨e₁⟩ := nonempty_equiv_spechtUnitaryRep lam
  obtain ⟨e₂⟩ := nonempty_equiv_spechtUnitaryRep mu
  exact (spechtModuleℂ_iso_iff lam mu).mp
    (nonempty_fdRepIso_iff.mpr ⟨e₁.symm.trans (psi.trans e₂)⟩)

/-- The family `fun lam : n.Partition ↦ lam.spechtUnitaryRep` is pairwise inequivalent. -/
theorem pairwise_isEmpty_equiv_spechtUnitaryRep (n : ℕ) :
    Pairwise fun lam mu : n.Partition ↦
      IsEmpty (lam.spechtUnitaryRep.Equiv mu.spechtUnitaryRep) :=
  fun _ _ h ↦ isEmpty_equiv_spechtUnitaryRep_of_ne h

/-- **Exhaustive classification of irreducible complex $S_n$-representations**: every
finite-dimensional irreducible complex representation of $S_n$ (in any universe) is equivalent
to `lam.spechtUnitaryRep` for a unique partition `lam : n.Partition`. -/
theorem existsUnique_equiv_spechtUnitaryRep_of_isIrreducible {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (σ : Representation ℂ (Equiv.Perm (Fin n)) V) [σ.IsIrreducible] :
    ∃! lam : n.Partition, Nonempty (σ.Equiv lam.spechtUnitaryRep) := by
  let d := Module.finrank ℂ V
  let e₀ : V ≃ₗ[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ V).equivFun
  let σ₀ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ) :=
    { toFun g := e₀.conj (σ g), map_one' := by ext x; simp, map_mul' g h := by ext x; simp }
  let eq₀ : σ.Equiv σ₀ := Representation.Equiv.mk e₀ fun g ↦ LinearMap.ext fun x ↦ by simp [σ₀]
  have hσ₀ : σ₀.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv (ρ := σ) (σ := σ₀) e₀
      (fun g x ↦ by simp [σ₀]) inferInstance
  let X : FDRep ℂ (Equiv.Perm (Fin n)) := FDRep.of σ₀
  have _ : CategoryTheory.Simple X := (FDRep.simple_iff_isIrreducible X).mpr hσ₀
  obtain ⟨lam, ⟨iso⟩, -⟩ := existsUnique_nonempty_iso_spechtModuleℂ X
  obtain ⟨eq₁⟩ := (nonempty_fdRepIso_iff (X := X) (Y := spechtModuleℂ lam)).mp ⟨iso⟩
  obtain ⟨eq₂⟩ := nonempty_equiv_spechtUnitaryRep lam
  have hex : Nonempty (σ.Equiv lam.spechtUnitaryRep) := ⟨eq₀.trans (eq₁.trans eq₂.symm)⟩
  refine ⟨lam, hex, fun mu ⟨eqMu⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨eqLam⟩ := hex
  exact (isEmpty_equiv_spechtUnitaryRep_of_ne hne).false (eqMu.symm.trans eqLam)

/-- **Completeness of `spechtUnitaryRep`**: every finite-dimensional irreducible complex
representation of $S_n$ (in any universe) is equivalent to `lam.spechtUnitaryRep` for some
partition `lam : n.Partition`. -/
theorem exists_equiv_spechtUnitaryRep_of_isIrreducible {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (σ : Representation ℂ (Equiv.Perm (Fin n)) V) [σ.IsIrreducible] :
    ∃ lam : n.Partition, Nonempty (σ.Equiv lam.spechtUnitaryRep) :=
  let ⟨lam, hlam, _⟩ := existsUnique_equiv_spechtUnitaryRep_of_isIrreducible σ
  ⟨lam, hlam⟩

/-! ### 3. Jucys–Murphy Diagonalization, Self-Adjointness, and Simple Spectrum -/

/-- On the standard basis vector `e_T` indexed by a standard Young tableau `T`, the $k$-th
Jucys–Murphy element acts in `lam.spechtUnitaryRep` by scalar multiplication by the content
`cellContent (T⁻¹(k))`. -/
theorem spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n) :
    lam.spechtUnitaryRep.asAlgebraHom (Equiv.Perm.jucysMurphy ℂ k)
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
      (YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℂ) •
        EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T := by
  classical
  let κ := StandardYoungTableau (YoungDiagram.ofPartition lam)
  let bℝ := EuclideanSpace.basisFun κ ℝ
  have hℝ := spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun lam T k
  rw [Equiv.Perm.jucysMurphy_def, map_sum, LinearMap.sum_apply] at hℝ ⊢
  simp only [Representation.asAlgebraHom_single, one_smul] at hℝ ⊢
  simp_rw [spechtUnitaryRep_basisFun]; rw [Finset.sum_comm]
  have hcoord : ∀ T' : κ,
      ∑ i ∈ Finset.univ.filter (· < k),
        LinearMap.toMatrix bℝ.toBasis bℝ.toBasis (spechtOrthogonalRep lam (Equiv.swap i k)) T' T =
      if T' = T then
        (YoungDiagram.cellContent
          (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ)
      else 0 := fun T' ↦ by
    have h1 := congrArg (fun v ↦ ⟪bℝ T', v⟫_ℝ) hℝ
    simp only [inner_sum, inner_smul_right] at h1
    rw [Finset.sum_congr rfl fun i _ ↦ toMatrix_basisFun_apply _ T' T, h1,
      (orthonormal_iff_ite.mp bℝ.orthonormal) T' T]
    by_cases hTT : T' = T <;> simp [hTT]
  simp_rw [← Finset.sum_smul]
  have hterm : ∀ T' : κ,
      (∑ x ∈ Finset.univ.filter (· < k), ((LinearMap.toMatrix bℝ.toBasis bℝ.toBasis
          (spechtOrthogonalRep lam (Equiv.swap x k)) T' T : ℝ) : ℂ)) •
        EuclideanSpace.basisFun κ ℂ T' =
      (if T' = T then (YoungDiagram.cellContent
          (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℂ)
      else 0) • EuclideanSpace.basisFun κ ℂ T' := fun T' ↦ by
    rw [← Complex.ofReal_sum, hcoord T']; by_cases hTT : T' = T <;> simp [hTT]
  rw [Finset.sum_congr rfl fun T' _ ↦ hterm T']; simp [Finset.sum_ite_eq']

/-- Action of the $k$-th Jucys–Murphy element on `EuclideanSpace.single T 1` in
`lam.spechtUnitaryRep`. -/
@[simp]
theorem spechtUnitaryRep_asAlgebraHom_jucysMurphy_single {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n) :
    lam.spechtUnitaryRep.asAlgebraHom (Equiv.Perm.jucysMurphy ℂ k)
        (EuclideanSpace.single T (1 : ℂ)) =
      (YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℂ) •
        EuclideanSpace.single T (1 : ℂ) := by
  have h := spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun lam T k
  rwa [EuclideanSpace.basisFun_apply] at h

/-- Every Jucys–Murphy element acts as a self-adjoint operator on `lam.spechtUnitaryRep`. -/
theorem inner_spechtUnitaryRep_asAlgebraHom_jucysMurphy_left {n : ℕ} (lam : n.Partition)
    (k : Fin n)
    (x y : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    ⟪lam.spechtUnitaryRep.asAlgebraHom (Equiv.Perm.jucysMurphy ℂ k) x, y⟫_ℂ =
      ⟪x, lam.spechtUnitaryRep.asAlgebraHom (Equiv.Perm.jucysMurphy ℂ k) y⟫_ℂ := by
  classical
  rw [Equiv.Perm.jucysMurphy_def, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Representation.asAlgebraHom_single, one_smul]
  rw [inner_spechtUnitaryRep_left, Equiv.swap_inv]

private lemma inner_eq_zero_of_commute_jucysMurphy_of_cellContent_ne {n : ℕ}
    (lam : n.Partition) {σ : Equiv.Perm (Fin n)} {k : Fin n}
    (hcomm : Commute (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ) (Equiv.Perm.jucysMurphy ℂ k))
    {T T' : StandardYoungTableau (YoungDiagram.ofPartition lam)}
    (hc : YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val ≠
      YoungDiagram.cellContent
        (T'.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val) :
    ⟪lam.spechtUnitaryRep σ
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T),
      EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T'⟫_ℂ =
      0 := by
  let b := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  set cT := YoungDiagram.cellContent
    (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val
  set cT' := YoungDiagram.cellContent
    (T'.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val
  have hop := LinearMap.congr_fun (congrArg lam.spechtUnitaryRep.asAlgebraHom hcomm.eq) (b T)
  rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.comp_apply, LinearMap.comp_apply] at hop
  simp only [Representation.asAlgebraHom_of] at hop
  rw [spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun, map_smul] at hop
  have hinn := congrArg (fun v ↦ ⟪v, b T'⟫_ℂ) hop
  rw [inner_smul_left, map_intCast, inner_spechtUnitaryRep_asAlgebraHom_jucysMurphy_left,
    spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun, inner_smul_right] at hinn
  by_contra hne
  exact hc (Int.cast_injective (mul_right_cancel₀ (M₀ := ℂ) hne hinn))

/-! ### 4. Combinatorial Content Reconstruction of Standard Young Tableaux -/

private lemma isCorner_eq_of_cellContent_eq {μ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : μ.IsCorner c) (hd : μ.IsCorner d)
    (hcontent : YoungDiagram.cellContent c = YoungDiagram.cellContent d) : c = d := by
  rcases c with ⟨i₁, j₁⟩; rcases d with ⟨i₂, j₂⟩
  rw [YoungDiagram.cellContent_mk, YoungDiagram.cellContent_mk] at hcontent
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · have hanti := μ.rowLen_anti i₁ i₂ (le_of_lt hlt)
    rw [hc.rowLen_eq_snd_add_one, hd.rowLen_eq_snd_add_one] at hanti; omega
  · exact hc.eq_of_fst_eq hd heq
  · have hanti := μ.rowLen_anti i₂ i₁ (le_of_lt hgt)
    rw [hc.rowLen_eq_snd_add_one, hd.rowLen_eq_snd_add_one] at hanti; omega

private lemma syt_lt_of_lt {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {d c : ℕ × ℕ} (hlt : d < c) (hc : c ∈ μ) :
    T ⟨d, μ.up_left_mem (le_of_lt hlt).1 (le_of_lt hlt).2 hc⟩ < T ⟨c, hc⟩ := by
  have hle := le_of_lt hlt
  have hmid : (d.1, c.2) ∈ μ := μ.up_left_mem hle.1 le_rfl hc
  rcases eq_or_lt_of_le hle.1 with hi | hi
  · have hj : d.2 < c.2 := lt_of_le_of_ne hle.2 fun hj ↦ hlt.ne (Prod.ext hi hj)
    have heq : (⟨(d.1, c.2), hmid⟩ : ↥μ.cells) = ⟨c, hc⟩ := Subtype.ext (Prod.ext hi rfl)
    simpa [heq] using T.row_strict hj hmid
  · rcases eq_or_lt_of_le hle.2 with hj | hj
    · have heq : (⟨d, μ.up_left_mem hle.1 hle.2 hc⟩ : ↥μ.cells) = ⟨(d.1, c.2), hmid⟩ :=
        Subtype.ext (Prod.ext rfl hj)
      simpa [← heq] using T.col_strict hi hc
    · exact lt_trans (T.row_strict hj hmid) (T.col_strict hi hc)

private def sytPrefixDiagram {μ : YoungDiagram} (T : StandardYoungTableau μ) (r : ℕ) :
    YoungDiagram where
  cells := μ.cells.filter fun c ↦ ∃ hc : c ∈ μ, (T ⟨c, hc⟩).val < r
  isLowerSet c d hdc hc := by
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc ⊢
    obtain ⟨_, hcμ, hcr⟩ := hc
    have hdμ : d ∈ μ := μ.up_left_mem hdc.1 hdc.2 hcμ
    refine ⟨hdμ, hdμ, ?_⟩
    rcases eq_or_lt_of_le hdc with rfl | hlt
    · exact hcr
    · exact lt_trans (syt_lt_of_lt T hlt hcμ) hcr

private lemma mem_sytPrefixDiagram_iff {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (r : ℕ) (c : ℕ × ℕ) :
    c ∈ sytPrefixDiagram T r ↔ ∃ hc : c ∈ μ, (T ⟨c, hc⟩).val < r := by
  change c ∈ (sytPrefixDiagram T r).cells ↔ _; simp [sytPrefixDiagram]

private lemma isAddable_sytPrefixDiagram_symm {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (m : Fin μ.card) : (sytPrefixDiagram T m.val).IsAddable (T.toTableau.symm m).val := by
  rw [YoungDiagram.isAddable_def]
  set x := T.toTableau.symm m
  have hTx : T x = m := T.toTableau.apply_symm_apply m
  refine ⟨fun hmem ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨hc, hlt⟩ := (mem_sytPrefixDiagram_iff T m.val x.val).mp hmem
    have heq : (⟨x.val, hc⟩ : ↥μ.cells) = x := Subtype.ext rfl
    rw [heq, hTx] at hlt; exact Nat.lt_irrefl _ hlt
  · exact (mem_sytPrefixDiagram_iff T m.val d).mpr
      ⟨μ.up_left_mem (le_of_lt hd).1 (le_of_lt hd).2 x.property,
        by simpa [hTx] using syt_lt_of_lt T hd x.property⟩

private lemma isCorner_sytPrefixDiagram_succ_symm {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (m : Fin μ.card) :
    (sytPrefixDiagram T (m.val + 1)).IsCorner (T.toTableau.symm m).val := by
  rw [YoungDiagram.isCorner_def]
  set x := T.toTableau.symm m
  have hTx : T x = m := T.toTableau.apply_symm_apply m
  refine ⟨(mem_sytPrefixDiagram_iff T (m.val + 1) x.val).mpr ⟨x.property, by simp [hTx]⟩,
    fun hr ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨hrμ, hrlt⟩ := (mem_sytPrefixDiagram_iff T (m.val + 1) (x.val.1, x.val.2 + 1)).mp hr
    have hgt := Fin.lt_def.mp (T.row_strict (show x.val.2 < x.val.2 + 1 by omega) hrμ)
    rw [hTx] at hgt; omega
  · obtain ⟨hbμ, hblt⟩ := (mem_sytPrefixDiagram_iff T (m.val + 1) (x.val.1 + 1, x.val.2)).mp hb
    have hgt := Fin.lt_def.mp (T.col_strict (show x.val.1 < x.val.1 + 1 by omega) hbμ)
    rw [hTx] at hgt; omega

private lemma sytPrefixDiagram_eq_of_symm_eq_lt {μ : YoungDiagram}
    {T T' : StandardYoungTableau μ} {r : ℕ}
    (h : ∀ i : Fin μ.card, i.val < r → T.toTableau.symm i = T'.toTableau.symm i) :
    sytPrefixDiagram T r = sytPrefixDiagram T' r := by
  have hstep : ∀ {A B : StandardYoungTableau μ},
      (∀ i : Fin μ.card, i.val < r → A.toTableau.symm i = B.toTableau.symm i) →
      ∀ c, c ∈ sytPrefixDiagram A r → c ∈ sytPrefixDiagram B r := by
    rintro A B hAB c hc
    obtain ⟨hcμ, hlt⟩ := (mem_sytPrefixDiagram_iff A r c).mp hc
    have hval := congrArg B.toTableau
      ((hAB (A ⟨c, hcμ⟩) hlt).symm.trans (A.toTableau.symm_apply_apply ⟨c, hcμ⟩))
    rw [B.toTableau.apply_symm_apply, B.toTableau_apply] at hval
    exact (mem_sytPrefixDiagram_iff B r c).mpr ⟨hcμ, by simpa [← hval] using hlt⟩
  ext c; exact ⟨hstep h c, hstep (fun i hi ↦ (h i hi).symm) c⟩

private lemma sytPrefixDiagram_eq_of_symm_eq_ge {μ : YoungDiagram}
    {T T' : StandardYoungTableau μ} {r : ℕ}
    (h : ∀ i : Fin μ.card, r ≤ i.val → T.toTableau.symm i = T'.toTableau.symm i) :
    sytPrefixDiagram T r = sytPrefixDiagram T' r := by
  have hstep : ∀ {A B : StandardYoungTableau μ},
      (∀ i : Fin μ.card, r ≤ i.val → A.toTableau.symm i = B.toTableau.symm i) →
      ∀ c (hcμ : c ∈ μ), r ≤ (B ⟨c, hcμ⟩).val → r ≤ (A ⟨c, hcμ⟩).val := by
    rintro A B hAB c hcμ hge
    have hval := congrArg A.toTableau
      ((hAB (B ⟨c, hcμ⟩) hge).trans (B.toTableau.symm_apply_apply ⟨c, hcμ⟩))
    rw [A.toTableau.apply_symm_apply, A.toTableau_apply] at hval
    simpa [← hval] using hge
  ext c; simp only [YoungDiagram.mem_cells, mem_sytPrefixDiagram_iff]
  refine exists_congr fun hcμ ↦ ?_
  have hiff : r ≤ (T ⟨c, hcμ⟩).val ↔ r ≤ (T' ⟨c, hcμ⟩).val :=
    ⟨hstep (fun i hi ↦ (h i hi).symm) c hcμ, hstep h c hcμ⟩
  omega

private lemma syt_symm_eq_of_cellContent_eq_lt {μ : YoungDiagram}
    {T T' : StandardYoungTableau μ} {k : ℕ}
    (hcontent : ∀ j : Fin μ.card, j.val < k →
      YoungDiagram.cellContent (T.toTableau.symm j).val =
        YoungDiagram.cellContent (T'.toTableau.symm j).val) :
    ∀ j : Fin μ.card, j.val < k → T.toTableau.symm j = T'.toTableau.symm j := by
  suffices ∀ (m : ℕ) (hm : m < μ.card), m < k →
      T.toTableau.symm ⟨m, hm⟩ = T'.toTableau.symm ⟨m, hm⟩ from
    fun j hj ↦ this j.val j.isLt hj
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hmk
    have hdiag : sytPrefixDiagram T m = sytPrefixDiagram T' m :=
      sytPrefixDiagram_eq_of_symm_eq_lt fun i hi ↦ ih i.val hi i.isLt (lt_trans hi hmk)
    have haddT := isAddable_sytPrefixDiagram_symm T ⟨m, hm⟩
    have haddT' := isAddable_sytPrefixDiagram_symm T' ⟨m, hm⟩
    rw [← hdiag] at haddT'
    exact Subtype.ext ((sytPrefixDiagram T m).injOn_cellContent haddT haddT'
      (hcontent ⟨m, hm⟩ hmk))

private lemma syt_symm_eq_of_cellContent_eq_gt {μ : YoungDiagram}
    {T T' : StandardYoungTableau μ} {k : ℕ}
    (hcontent : ∀ j : Fin μ.card, k < j.val →
      YoungDiagram.cellContent (T.toTableau.symm j).val =
        YoungDiagram.cellContent (T'.toTableau.symm j).val) :
    ∀ j : Fin μ.card, k < j.val → T.toTableau.symm j = T'.toTableau.symm j := by
  suffices ∀ (d m : ℕ) (hm : m < μ.card), μ.card - 1 - m = d → k < m →
      T.toTableau.symm ⟨m, hm⟩ = T'.toTableau.symm ⟨m, hm⟩ from
    fun j hj ↦ this (μ.card - 1 - j.val) j.val j.isLt rfl hj
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hm hd hkm
    have hdiag : sytPrefixDiagram T (m + 1) = sytPrefixDiagram T' (m + 1) :=
      sytPrefixDiagram_eq_of_symm_eq_ge fun i hi ↦
        ih (μ.card - 1 - i.val) (by omega) i.val i.isLt rfl (by omega)
    have hcorT := isCorner_sytPrefixDiagram_succ_symm T ⟨m, hm⟩
    have hcorT' := isCorner_sytPrefixDiagram_succ_symm T' ⟨m, hm⟩
    rw [← hdiag] at hcorT'
    exact Subtype.ext (isCorner_eq_of_cellContent_eq hcorT hcorT' (hcontent ⟨m, hm⟩ hkm))

private lemma syt_eq_of_symm_eq {μ : YoungDiagram} {S₁ S₂ : StandardYoungTableau μ}
    (h : ∀ j : Fin μ.card, S₁.toTableau.symm j = S₂.toTableau.symm j) : S₁ = S₂ := by
  apply StandardYoungTableau.ext fun c ↦ ?_
  have hc := congrArg S₂.toTableau ((h (S₁ c)).symm.trans (S₁.toTableau.symm_apply_apply c))
  rw [S₂.toTableau.apply_symm_apply, S₂.toTableau_apply] at hc; exact hc

/-- **Simple joint Jucys–Murphy spectrum**: standard Young tableaux of shape `lam` are uniquely
determined by their Jucys–Murphy eigenvalue tuples in `lam.spechtUnitaryRep`. -/
theorem eq_of_spechtUnitaryRep_jucysMurphy_eigenvalues_eq {n : ℕ} (lam : n.Partition)
    {T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)}
    (h : ∀ k : Fin n,
      YoungDiagram.cellContent
          (T₁.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val =
        YoungDiagram.cellContent
          (T₂.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val) :
    T₁ = T₂ := by
  have hcard := YoungDiagram.card_ofPartition lam
  exact syt_eq_of_symm_eq fun j ↦
    syt_symm_eq_of_cellContent_eq_lt (k := (YoungDiagram.ofPartition lam).card)
      (fun i _ ↦ by simpa using h (Fin.cast hcard i)) j j.isLt

/-! ### 5. $S_{n-1}$-Branch Invariance and Young's $2$-Sparse Adjacent Transposition Bound -/

/-- **$S_{n-1}$-branch block-diagonality of `spechtUnitaryRep`**: for `g : Equiv.Perm (Fin m)`,
if `T` and `T'` place the largest entry `m` in distinct corner cells of `lam`, then
`⟪lam.spechtUnitaryRep (Equiv.Perm.finCastSuccHom m g) (b T), b T'⟫_ℂ = 0`. -/
theorem spechtUnitaryRep_finCastSuccHom_inner_eq_zero_of_last_cell_ne
    {m : ℕ} (lam : (m + 1).Partition) (g : Equiv.Perm (Fin m))
    (T T' : StandardYoungTableau (YoungDiagram.ofPartition lam))
    (hne : T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm (Fin.last m)) ≠
      T'.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm (Fin.last m))) :
    ⟪lam.spechtUnitaryRep (Equiv.Perm.finCastSuccHom m g)
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T),
      EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T'⟫_ℂ =
      0 := by
  let D := YoungDiagram.ofPartition lam
  have hDcard : D.card = m + 1 := YoungDiagram.card_ofPartition lam
  have hDpos : 0 < D.card := by omega
  have hcomm : Commute
      (MonoidAlgebra.of ℂ (Equiv.Perm (Fin (m + 1))) (Equiv.Perm.finCastSuccHom m g))
      (Equiv.Perm.jucysMurphy ℂ (Fin.last m)) := by
    refine commute_of_jucysMurphy_of_lt_imp ℂ (Equiv.Perm.finCastSuccHom_apply_last g)
      fun i hi ↦ ?_
    rw [Fin.lt_last_iff_ne_last] at hi ⊢
    intro heq; rw [← Equiv.Perm.finCastSuccHom_apply_last g] at heq
    exact hi ((Equiv.Perm.finCastSuccHom m g).injective heq)
  have hmax : ∀ S : StandardYoungTableau D,
      (S.toTableau.symm (Fin.cast hDcard.symm (Fin.last m))).val = S.maxCell hDpos := fun S ↦ by
    set k' := Fin.cast hDcard.symm (Fin.last m)
    refine ((S.maxCell_eq_iff hDpos (S.toTableau.symm k').property).mpr ?_).symm
    have hv : (S ⟨(S.toTableau.symm k').val, (S.toTableau.symm k').property⟩).val = k'.val :=
      congrArg Fin.val (S.toTableau.apply_symm_apply k')
    have hk' : k'.val = m := by simp [k']
    omega
  refine inner_eq_zero_of_commute_jucysMurphy_of_cellContent_ne lam hcomm fun hce ↦ hne ?_
  apply Subtype.ext; rw [hmax T, hmax T']
  refine isCorner_eq_of_cellContent_eq (T.isCorner_maxCell hDpos) (T'.isCorner_maxCell hDpos) ?_
  rwa [← hmax T, ← hmax T']

private lemma mul_inner_spechtUnitaryRep_swap_succ_diag {n : ℕ} (lam : n.Partition)
    (k : ℕ) (hk : k + 1 < n) (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    ((YoungDiagram.cellContent
        (T.toTableau.symm
          (Fin.cast (YoungDiagram.card_ofPartition lam).symm ⟨k + 1, hk⟩)).val : ℂ) -
      (YoungDiagram.cellContent
        (T.toTableau.symm
          (Fin.cast (YoungDiagram.card_ofPartition lam).symm ⟨k, by omega⟩)).val : ℂ)) *
      ⟪lam.spechtUnitaryRep (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
          (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T),
        EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T⟫_ℂ =
      1 := by
  let b := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  have hop := LinearMap.congr_fun
    (congrArg lam.spechtUnitaryRep.asAlgebraHom (swap_mul_jucysMurphy_succ ℂ k hk)) (b T)
  rw [map_mul, map_add, map_mul, map_one, Module.End.mul_eq_comp, LinearMap.add_apply,
    Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    Module.End.one_eq_id, LinearMap.id_apply] at hop
  simp only [Representation.asAlgebraHom_of] at hop
  rw [spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun, map_smul] at hop
  have hinn := congrArg (fun v ↦ ⟪v, b T⟫_ℂ) hop
  rw [inner_smul_left, map_intCast, inner_add_left,
    inner_spechtUnitaryRep_asAlgebraHom_jucysMurphy_left,
    spechtUnitaryRep_asAlgebraHom_jucysMurphy_basisFun, inner_smul_right,
    (orthonormal_iff_ite.mp b.orthonormal) T T] at hinn
  simp only [↓reduceIte] at hinn
  linear_combination hinn

/-- **Young's axial-distance diagonal formula**: in `lam.spechtUnitaryRep`, the $(T, T)$ diagonal
matrix entry of the adjacent transposition $(k\;\; k+1)$ equals
$(c(T^{-1}(k+1)) - c(T^{-1}(k)))^{-1}$. -/
theorem spechtUnitaryRep_swap_succ_diag_inner {n : ℕ} (lam : n.Partition)
    (k : ℕ) (hk : k + 1 < n) (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    ⟪lam.spechtUnitaryRep (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T),
      EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T⟫_ℂ =
      ((YoungDiagram.cellContent
          (T.toTableau.symm
            (Fin.cast (YoungDiagram.card_ofPartition lam).symm ⟨k + 1, hk⟩)).val : ℂ) -
        (YoungDiagram.cellContent
          (T.toTableau.symm
            (Fin.cast (YoungDiagram.card_ofPartition lam).symm ⟨k, by omega⟩)).val : ℂ))⁻¹ :=
  eq_inv_of_mul_eq_one_right (mul_inner_spechtUnitaryRep_swap_succ_diag lam k hk T)

private lemma syt_eq_of_symm_eq_compl_singleton {μ : YoungDiagram}
    {S₁ S₂ : StandardYoungTableau μ} (j₁ : Fin μ.card)
    (h : ∀ j : Fin μ.card, j ≠ j₁ → S₁.toTableau.symm j = S₂.toTableau.symm j) : S₁ = S₂ := by
  refine syt_eq_of_symm_eq fun j ↦ ?_
  by_cases hj : j = j₁
  · subst hj
    set y := S₁.toTableau (S₂.toTableau.symm j)
    have hy : S₁.toTableau.symm y = S₂.toTableau.symm j := S₁.toTableau.symm_apply_apply _
    by_cases hyj : y = j
    · rwa [hyj] at hy
    · exact absurd (S₂.toTableau.symm.injective ((h y hyj).symm.trans hy)) hyj
  · exact h j hj

/-- **Young's $2$-sparse adjacent transposition bound**: for every partition `lam` of `n`,
every `k` with `k + 1 < n`, and every standard Young tableau `T`, at most $2$ basis vectors
`e_{T'}` have nonzero inner product with `lam.spechtUnitaryRep (Equiv.swap k (k + 1)) e_T`. -/
theorem card_support_spechtUnitaryRep_swap_succ_le_two
    {n : ℕ} (lam : n.Partition) (k : ℕ) (hk : k + 1 < n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (Finset.univ.filter fun T' : StandardYoungTableau (YoungDiagram.ofPartition lam) ↦
      ⟪lam.spechtUnitaryRep (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
          (EuclideanSpace.basisFun _ ℂ T),
        EuclideanSpace.basisFun _ ℂ T'⟫_ℂ ≠ 0).card ≤ 2 := by
  classical
  let D := YoungDiagram.ofPartition lam
  have hD : D.card = n := YoungDiagram.card_ofPartition lam
  let b := EuclideanSpace.basisFun (StandardYoungTableau D) ℂ
  set s := Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
  set supp := Finset.univ.filter fun T' : StandardYoungTableau D ↦
    ⟪lam.spechtUnitaryRep s (b T), b T'⟫_ℂ ≠ 0
  let j₀ : Fin D.card := ⟨k, by omega⟩
  let j₁ : Fin D.card := ⟨k + 1, by omega⟩
  have hoff : ∀ T' ∈ supp, ∀ j : Fin D.card, j ≠ j₀ → j ≠ j₁ →
      T.toTableau.symm j = T'.toTableau.symm j := by
    intro T' hT'
    have hnz : ⟪lam.spechtUnitaryRep s (b T), b T'⟫_ℂ ≠ 0 := (Finset.mem_filter.mp hT').2
    have hcont : ∀ i : Fin D.card, i.val ≠ k → i.val ≠ k + 1 →
        YoungDiagram.cellContent (T.toTableau.symm i).val =
          YoungDiagram.cellContent (T'.toTableau.symm i).val := by
      intro i hik hik1; by_contra hne
      have hcomm := commute_swap_jucysMurphy_of_ne ℂ hk
        (m := Fin.cast hD i) (by simpa using hik) (by simpa using hik1)
      exact hnz (inner_eq_zero_of_commute_jucysMurphy_of_cellContent_ne lam hcomm
        (by simpa using hne))
    have hlt := syt_symm_eq_of_cellContent_eq_lt (T := T) (T' := T') (k := k)
      fun i hi ↦ hcont i (by omega) (by omega)
    have hgt := syt_symm_eq_of_cellContent_eq_gt (T := T) (T' := T') (k := k + 1)
      fun i hi ↦ hcont i (by omega) (by omega)
    intro j hj0 hj1
    have hj0' : j.val ≠ k := fun hv ↦ hj0 (Fin.ext hv)
    have hj1' : j.val ≠ k + 1 := fun hv ↦ hj1 (Fin.ext hv)
    rcases lt_or_gt_of_ne hj0' with hltj | hgtj
    · exact hlt j hltj
    · exact hgt j (by omega)
  have hc_of_erase : ∀ T' ∈ supp.erase T, T'.toTableau.symm j₀ = T.toTableau.symm j₁ := by
    intro T' hT'
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hT'
    set x := T.toTableau (T'.toTableau.symm j₀)
    have hx : T.toTableau.symm x = T'.toTableau.symm j₀ := T.toTableau.symm_apply_apply _
    by_cases hx0 : x = j₀
    · refine absurd (syt_eq_of_symm_eq_compl_singleton j₁ fun j hj ↦ ?_) hne
      by_cases hj0 : j = j₀
      · subst hj0; rw [← hx, hx0]
      · exact (hoff T' hs j hj0 hj).symm
    · by_cases hx1 : x = j₁
      · rw [← hx, hx1]
      · exact absurd (T'.toTableau.symm.injective ((hoff T' hs x hx0 hx1).symm.trans hx)) hx0
  have herase_le : (supp.erase T).card ≤ 1 := by
    rw [Finset.card_le_one]; intro T'₁ h₁ T'₂ h₂
    obtain ⟨-, hs₁⟩ := Finset.mem_erase.mp h₁; obtain ⟨-, hs₂⟩ := Finset.mem_erase.mp h₂
    refine syt_eq_of_symm_eq_compl_singleton j₁ fun j hj ↦ ?_
    by_cases hj0 : j = j₀
    · subst hj0; exact (hc_of_erase T'₁ h₁).trans (hc_of_erase T'₂ h₂).symm
    · exact (hoff T'₁ hs₁ j hj0 hj).symm.trans (hoff T'₂ hs₂ j hj0 hj)
  have hcard_le : supp.card ≤ (supp.erase T).card + 1 := by
    by_cases hmem : T ∈ supp
    · rw [Finset.card_erase_add_one hmem]
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  omega

/-- Every adjacent transposition column in `lam.spechtUnitaryRep` has nonempty support (in fact,
its diagonal entry at `T` itself is always nonzero). -/
theorem one_le_card_support_spechtUnitaryRep_swap_succ
    {n : ℕ} (lam : n.Partition) (k : ℕ) (hk : k + 1 < n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    1 ≤ (Finset.univ.filter fun T' : StandardYoungTableau (YoungDiagram.ofPartition lam) ↦
      ⟪lam.spechtUnitaryRep (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
          (EuclideanSpace.basisFun _ ℂ T),
        EuclideanSpace.basisFun _ ℂ T'⟫_ℂ ≠ 0).card := by
  classical
  refine Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, ?_⟩⟩
  exact right_ne_zero_of_mul_eq_one (mul_inner_spechtUnitaryRep_swap_succ_diag lam k hk T)

/-- **Sharpness of Young's $2$-sparsity bound on $S_3$**: for $\lambda = (2, 1)$
(`Nat.Partition.singletonSecondRow 1`) and the adjacent transposition $s_1 = (1\;\; 2)$, there
exists a standard Young tableau `T` for which the column support in `lam.spechtUnitaryRep` has
cardinality exactly $2$. -/
theorem card_support_spechtUnitaryRep_swap_succ_singletonSecondRow_one :
    ∃ T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)),
      (Finset.univ.filter fun T' : StandardYoungTableau
          (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)) ↦
        ⟪(Nat.Partition.singletonSecondRow 1).spechtUnitaryRep
            (Equiv.swap (1 : Fin 3) (2 : Fin 3)) (EuclideanSpace.basisFun _ ℂ T),
          EuclideanSpace.basisFun _ ℂ T'⟫_ℂ ≠ 0).card = 2 := by
  classical
  let lam := Nat.Partition.singletonSecondRow 1
  let κ := StandardYoungTableau (YoungDiagram.ofPartition lam)
  let bℝ := EuclideanSpace.basisFun κ ℝ; let bℂ := EuclideanSpace.basisFun κ ℂ
  obtain ⟨T₁, -, -, hT₁, -⟩ := jucysMurphy_eigenvalues_singletonSecondRow_one
  refine ⟨T₁, ?_⟩
  have hk : 1 + 1 < 3 := by omega
  have hle2 := card_support_spechtUnitaryRep_swap_succ_le_two lam 1 hk T₁
  have hc_val : ∀ k : Fin 3,
      (YoungDiagram.cellContent
        (T₁.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ) =
      (![0, 1, -1] : Fin 3 → ℝ) k := fun k ↦ by
    have h1 := spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun lam T₁ k
    rw [hT₁ k] at h1
    have hinn := congrArg (fun v ↦ ⟪bℝ T₁, v⟫_ℝ) h1
    change ⟪bℝ T₁, _ • bℝ T₁⟫_ℝ = ⟪bℝ T₁, _ • bℝ T₁⟫_ℝ at hinn
    rw [inner_smul_right, inner_smul_right, (orthonormal_iff_ite.mp bℝ.orthonormal) T₁ T₁] at hinn
    simpa using hinn.symm
  have hc1 : YoungDiagram.cellContent
      (T₁.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm (1 : Fin 3))).val = 1 :=
    Int.cast_injective (α := ℝ) (by simpa using hc_val 1)
  have hc2 : YoungDiagram.cellContent
      (T₁.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm (2 : Fin 3))).val =
        -1 := Int.cast_injective (α := ℝ) (by simpa using hc_val 2)
  set s := Equiv.swap (1 : Fin 3) (2 : Fin 3)
  have hdiag : ⟪lam.spechtUnitaryRep s (bℂ T₁), bℂ T₁⟫_ℂ = -(1 / 2 : ℂ) := by
    have hd := spechtUnitaryRep_swap_succ_diag_inner lam 1 hk T₁
    change ⟪lam.spechtUnitaryRep s (bℂ T₁), bℂ T₁⟫_ℂ = _ at hd
    rw [hd, show (⟨1 + 1, hk⟩ : Fin 3) = 2 from rfl,
      show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, hc2, hc1]; norm_num
  set supp := Finset.univ.filter fun T' : κ ↦ ⟪lam.spechtUnitaryRep s (bℂ T₁), bℂ T'⟫_ℂ ≠ 0
  change supp.card = 2; change supp.card ≤ 2 at hle2
  have hT₁_mem : T₁ ∈ supp :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T₁, by rw [hdiag]; norm_num⟩
  have hpos : 0 < supp.card := Finset.card_pos.mpr ⟨T₁, hT₁_mem⟩
  by_contra hne2
  obtain ⟨T₀, hT₀⟩ := Finset.card_eq_one.mp (show supp.card = 1 by omega)
  have hT₁_eq : T₁ = T₀ := Finset.mem_singleton.mp (by rwa [hT₀] at hT₁_mem)
  rw [← hT₁_eq] at hT₀
  have hrepr : lam.spechtUnitaryRep s (bℂ T₁) = (-(1 / 2 : ℂ)) • bℂ T₁ := by
    conv_lhs => rw [← bℂ.sum_repr' (lam.spechtUnitaryRep s (bℂ T₁))]
    rw [Finset.sum_eq_single T₁]
    · rw [← inner_conj_symm, hdiag, map_neg, map_div₀, map_one, map_ofNat]
    · intro T' _ hne
      have hnot : T' ∉ supp := by rw [hT₀]; exact Finset.notMem_singleton.mpr hne
      have h0 : ⟪lam.spechtUnitaryRep s (bℂ T₁), bℂ T'⟫_ℂ = 0 := by simpa [supp] using hnot
      rw [← inner_conj_symm, h0, map_zero, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ T₁) hmem
  have hnorm : ⟪lam.spechtUnitaryRep s (bℂ T₁), lam.spechtUnitaryRep s (bℂ T₁)⟫_ℂ = 1 := by
    rw [spechtUnitaryRep_isUnitary, (orthonormal_iff_ite.mp bℂ.orthonormal) T₁ T₁]; simp
  rw [hrepr, inner_smul_left, inner_smul_right,
    (orthonormal_iff_ite.mp bℂ.orthonormal) T₁ T₁, map_neg, map_div₀, map_one, map_ofNat] at hnorm
  simp at hnorm; norm_num at hnorm

end Nat.Partition
