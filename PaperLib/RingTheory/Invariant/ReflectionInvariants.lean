/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Invariant.ChevalleyShephardTodd
public import PaperLib.RingTheory.Invariant.MooreDeterminant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RepresentationTheory.Pseudoreflection
import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd

/-!
# General Chevalley–Shephard–Todd Theorem for Finite Matrix Groups

Let $K$ be a field of characteristic zero and let $G \le \mathrm{GL}_n(K)$ be a finite subgroup
acting on the polynomial algebra $K[X_0, \dots, X_{n-1}]$ (`MvPolynomial (Fin n) K`) by linear
column substitution (`MvPolynomial.instMulSemiringActionGeneralLinearGroup`).

This module bridges the abstract coordinate-free Chevalley–Shephard–Todd theorem on symmetric
algebras (`TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd`) to concrete matrix
subgroups $G \le \mathrm{GL}_n(K)$ and polynomial rings `MvPolynomial (Fin n) K`:
1. The exact correspondence between column substitution (`MvPolynomial.generalLinearAlgHom`) and row
   substitution $h \mapsto h(A \cdot \mathbf{x})$ (`MvPolynomial.linearSubst`,
   `MvPolynomial.eval_generalLinearGroup_smul`,
   `MvPolynomial.linearSubst_eq_iff_smul_eq`) via the contragredient inverse-transpose
   automorphism $\sigma \mapsto (\sigma^{-1})^{\mathsf{T}}$
   (`Matrix.GeneralLinearGroup.inverseTranspose`).
2. Preservation of pseudo-reflections and pseudo-reflection groups under the contragredient
   inverse-transpose automorphism
   (`Matrix.GeneralLinearGroup.isPseudoReflection_inverseTranspose_iff`,
   `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_map_inverseTranspose_iff`).
3. The full **Chevalley–Shephard–Todd theorem** in characteristic zero for arbitrary finite
   subgroups $G \le \mathrm{GL}_n(K)$ (`Matrix.GeneralLinearGroup.chevalley_shephard_todd`,
   `Matrix.GeneralLinearGroup.exists_basicInvariants_of_isPseudoReflectionGroup`,
   `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_of_exists_basicInvariants`), together with
   its row-substitution formulation (`Matrix.GeneralLinearGroup.chevalley_shephard_todd_row`).

## Main declarations

* `MvPolynomial.eval_generalLinearGroup_smul`: evaluation identity
  $\mathrm{eval}_x(\sigma \cdot P) = \mathrm{eval}_{\sigma^{\mathsf{T}} x}(P)$ for the linear
  column-substitution action of $\mathrm{GL}_n(R)$.
* `MvPolynomial.linearSubst_eq_smul_inverseTranspose_inv`,
  `MvPolynomial.linearSubst_eq_iff_smul_eq`: equivalence between row-substitution
  (`MvPolynomial.linearSubst`) invariance under $G$ and column-substitution invariance under $G$
  mapped via `Matrix.GeneralLinearGroup.inverseTranspose`.
* `Matrix.GeneralLinearGroup.rank_inverseTranspose_sub_one`,
  `Matrix.GeneralLinearGroup.isPseudoReflection_inverseTranspose_iff`,
  `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_map_inverseTranspose_iff`: invariance of
  matrix rank of $A - I_n$, pseudo-reflections, and pseudo-reflection groups under
  `Matrix.GeneralLinearGroup.inverseTranspose`.
* `Matrix.GeneralLinearGroup.exists_basicInvariants_of_isPseudoReflectionGroup`,
  `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_of_exists_basicInvariants`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd_row`: full characteristic-zero
  Chevalley–Shephard–Todd theorem for finite subgroups $G \le \mathrm{GL}_n(K)$.

## References

* Thi Xuan Vu, *Computing Polynomial Representation in Subrings of Multivariate Polynomial
  Rings*, arXiv:2504.21708 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Row-vs-Column Linear Substitution via Inverse Transpose -/

namespace MvPolynomial

section RowAndColumnAction

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Evaluating the column-substitution action $\sigma \cdot P$ at a point $x \in R^n$ equals
evaluating $P$ at $\sigma^{\mathsf{T}} x$. -/
theorem eval_generalLinearGroup_smul (σ : Matrix.GeneralLinearGroup (Fin n) R)
    (P : MvPolynomial (Fin n) R) (x : Fin n → R) :
    eval x (σ • P) = eval ((σ : Matrix (Fin n) (Fin n) R).transpose.mulVec x) P := by
  have heq : generalLinearAlgHom σ =
      TauCeti.polynomialAction (σ : Matrix (Fin n) (Fin n) R) := by
    apply algHom_ext
    intro j
    simp [TauCeti.polynomialAction_X, smul_eq_C_mul]
  rw [generalLinearGroup_smul_def, heq, TauCeti.eval_polynomialAction]

/-- Row substitution `MvPolynomial.linearSubst` by $A \in \mathrm{GL}_n(R)$ coincides with column
substitution by $A^{\mathsf{T}} = \mathrm{inverseTranspose}(A^{-1})$. -/
theorem linearSubst_eq_smul_inverseTranspose_inv
    (A : Matrix.GeneralLinearGroup (Fin n) R) (P : MvPolynomial (Fin n) R) :
    linearSubst (A : Matrix (Fin n) (Fin n) R) P =
      Matrix.GeneralLinearGroup.inverseTranspose A⁻¹ • P := by
  change linearSubst (A : Matrix (Fin n) (Fin n) R) P =
    generalLinearAlgHom (Matrix.GeneralLinearGroup.inverseTranspose A⁻¹) P
  refine AlgHom.congr_fun ?_ P
  apply algHom_ext
  intro i
  rw [linearSubst_X, generalLinearAlgHom_X,
    Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv]
  simp [Matrix.transpose_apply, smul_eq_C_mul]

/-- A polynomial $P \in R[X_0, \dots, X_{n-1}]$ is fixed under row substitution
`MvPolynomial.linearSubst` by all $A \in G$ if and only if $P$ belongs to the column-substitution
invariant subalgebra
`FixedPoints.subalgebra R (MvPolynomial (Fin n) R) (G.map inverseTranspose.toMonoidHom)`. -/
theorem linearSubst_eq_iff_smul_eq
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)) (P : MvPolynomial (Fin n) R) :
    (∀ A ∈ G, linearSubst (A : Matrix (Fin n) (Fin n) R) P = P) ↔
      P ∈ FixedPoints.subalgebra R (MvPolynomial (Fin n) R)
        (G.map Matrix.GeneralLinearGroup.inverseTranspose.toMonoidHom) := by
  rw [FixedPoints.mem_subalgebra]
  refine ⟨fun h ⟨B, hB⟩ ↦ ?_, fun h A hA ↦ ?_⟩
  · rcases hB with ⟨A, hA, rfl⟩
    change Matrix.GeneralLinearGroup.inverseTranspose A • P = P
    have hinv : A⁻¹ ∈ G := G.inv_mem hA
    have hrow := h A⁻¹ hinv
    rwa [linearSubst_eq_smul_inverseTranspose_inv, inv_inv] at hrow
  · rw [linearSubst_eq_smul_inverseTranspose_inv]
    exact h ⟨Matrix.GeneralLinearGroup.inverseTranspose A⁻¹,
      ⟨A⁻¹, G.inv_mem hA, rfl⟩⟩

end RowAndColumnAction

end MvPolynomial

/-! ### 2. Contragredient Invariance of Pseudo-Reflections and Matrix Rank -/

namespace Matrix.GeneralLinearGroup

section PseudoReflectionContragredient

variable {n : ℕ} {K : Type*} [Field K]

/-- For any $A \in \mathrm{GL}_n(K)$, $\mathrm{rk}((A^{-1})^{\mathsf{T}} - I_n) =
\mathrm{rk}(A - I_n)$. -/
theorem rank_inverseTranspose_sub_one (A : Matrix.GeneralLinearGroup (Fin n) K) :
    ((inverseTranspose A : Matrix (Fin n) (Fin n) K) - 1).rank =
      ((A : Matrix (Fin n) (Fin n) K) - 1).rank := by
  have htr :
      (inverseTranspose A : Matrix (Fin n) (Fin n) K) - 1 =
        (((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1)ᵀ := by
    rw [coe_inverseTranspose, Matrix.transpose_sub, Matrix.transpose_one]
  rw [htr, Matrix.rank_transpose]
  have hfact :
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1 =
        (-((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) *
          ((A : Matrix (Fin n) (Fin n) K) - 1) := by
    rw [neg_mul, mul_sub, mul_one]
    have hmul :
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (A : Matrix (Fin n) (Fin n) K) = 1 := by
      change ((A⁻¹ * A : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
      rw [inv_mul_cancel, Units.val_one]
    rw [hmul, neg_sub]
  have hunit :
      IsUnit (-((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) :=
    IsUnit.neg (Units.isUnit A⁻¹)
  rw [hfact, Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- An element $A \in \mathrm{GL}_n(K)$ is a pseudo-reflection if and only if its contragredient
image $(A^{-1})^{\mathsf{T}}$ is a pseudo-reflection. -/
theorem isPseudoReflection_inverseTranspose_iff (A : Matrix.GeneralLinearGroup (Fin n) K) :
    IsPseudoReflection (inverseTranspose A) ↔ IsPseudoReflection A := by
  rw [isPseudoReflection_iff, isPseudoReflection_iff, rank_inverseTranspose_sub_one]

/-- A subgroup $G \le \mathrm{GL}_n(K)$ is a pseudo-reflection group if and only if its
contragredient image `G.map inverseTranspose.toMonoidHom` is a pseudo-reflection group. -/
theorem isPseudoReflectionGroup_map_inverseTranspose_iff
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    IsPseudoReflectionGroup (G.map inverseTranspose.toMonoidHom) ↔ IsPseudoReflectionGroup G := by
  have hset :
      {B : Matrix.GeneralLinearGroup (Fin n) K |
          B ∈ G.map inverseTranspose.toMonoidHom ∧ IsPseudoReflection B} =
        inverseTranspose.toMonoidHom '' {A : Matrix.GeneralLinearGroup (Fin n) K |
          A ∈ G ∧ IsPseudoReflection A} := by
    ext B
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hpr⟩
      exact ⟨A, ⟨hA, (isPseudoReflection_inverseTranspose_iff A).mp hpr⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hpr⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, (isPseudoReflection_inverseTranspose_iff A).mpr hpr⟩
  rw [isPseudoReflectionGroup_iff, isPseudoReflectionGroup_iff, hset,
    ← MonoidHom.map_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact Subgroup.map_injective inverseTranspose.injective h

end PseudoReflectionContragredient

/-! ### 3. Bridge from `TauCeti` Symmetric-Algebra Invariants to `MvPolynomial` -/

section Bridge

variable {n : ℕ} {K : Type*} [Field K]

/-- The faithful contragredient linear representation $\rho : G \to \mathrm{GL}(K^n)$ sending
$g \in G$ to the linear map with matrix $(g^{-1})^{\mathsf{T}}$. Its dual representation
$\rho^*$ acts on the dual basis $(e_j^*)$ by column substitution $e_j^* \mapsto \sum_k g_{k,j}
e_k^*$, matching `MvPolynomial.instMulSemiringActionGeneralLinearGroup`. -/
private noncomputable def contragredientRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Representation K G (Fin n → K) where
  toFun g := Matrix.mulVecLin (inverseTranspose g.val : Matrix (Fin n) (Fin n) K)
  map_one' := by
    change Matrix.mulVecLin (inverseTranspose (1 : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1
    rw [map_one, Units.val_one, Matrix.mulVecLin_one]
    rfl
  map_mul' g₁ g₂ := by
    change Matrix.mulVecLin (inverseTranspose (g₁.val * g₂.val) : Matrix (Fin n) (Fin n) K) =
      Matrix.mulVecLin (inverseTranspose g₁.val : Matrix (Fin n) (Fin n) K) ∘ₗ
        Matrix.mulVecLin (inverseTranspose g₂.val : Matrix (Fin n) (Fin n) K)
    rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVecLin_mul]

private theorem contragredientRep_injective
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Function.Injective (contragredientRep G) := by
  intro g₁ g₂ h
  have hmat :
      (inverseTranspose g₁.val : Matrix (Fin n) (Fin n) K) =
        (inverseTranspose g₂.val : Matrix (Fin n) (Fin n) K) :=
    Matrix.mulVecLin_injective h
  exact Subtype.ext (inverseTranspose.injective (Units.ext hmat))

private theorem finrank_quotient_fixedSubmodule_contragredientRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (g : G) :
    Module.finrank K ((Fin n → K) ⧸ (contragredientRep G g).fixedSubmodule) =
      ((g.val : Matrix (Fin n) (Fin n) K) - 1).rank := by
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := contragredientRep G g - LinearMap.id
  have hker : (contragredientRep G g).fixedSubmodule = LinearMap.ker f := by
    ext v
    simp [f, LinearMap.mem_fixedSubmodule_iff, sub_eq_zero]
  rw [hker, LinearEquiv.finrank_eq (f.quotKerEquivRange)]
  have hf_eq :
      f = Matrix.mulVecLin ((inverseTranspose g.val : Matrix (Fin n) (Fin n) K) - 1) := by
    ext v i
    simp [f, contragredientRep]
  rw [hf_eq, Matrix.finrank_range_mulVecLin]
  exact rank_inverseTranspose_sub_one g.val

private theorem pseudoreflectionSubgroup_contragredientRep_eq_top_iff
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (contragredientRep G).pseudoreflectionSubgroup = ⊤ ↔ IsPseudoReflectionGroup G := by
  rw [Representation.pseudoreflectionSubgroup_def, isPseudoReflectionGroup_iff]
  have hset :
      {g : G | Module.finrank K ((Fin n → K) ⧸ (contragredientRep G g).fixedSubmodule) = 1} =
        {g : G | IsPseudoReflection g.val} := by
    ext g
    simp [finrank_quotient_fixedSubmodule_contragredientRep, isPseudoReflection_iff]
  rw [hset]
  have himg :
      G.subtype '' {g : G | IsPseudoReflection g.val} =
        {A : Matrix.GeneralLinearGroup (Fin n) K | A ∈ G ∧ IsPseudoReflection A} := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.property, hg⟩
    · rintro ⟨hA, hpr⟩
      exact ⟨⟨A, hA⟩, hpr, rfl⟩
  have hmap :
      (Subgroup.closure {g : G | IsPseudoReflection g.val}).map G.subtype =
        Subgroup.closure
          {A : Matrix.GeneralLinearGroup (Fin n) K | A ∈ G ∧ IsPseudoReflection A} := by
    rw [MonoidHom.map_closure, himg]
  have htop : (⊤ : Subgroup G).map G.subtype = G := by
    ext A
    simp
  constructor
  · intro h
    rw [← hmap, h, htop]
  · intro h
    exact Subgroup.map_injective G.subtype_injective (by rw [hmap, h, htop])

private theorem contragredientRep_dual_dualBasis
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (g : G) (j : Fin n) :
    (contragredientRep G).dual g ((Pi.basisFun K (Fin n)).dualBasis j) =
      ∑ k : Fin n, (g.val : Matrix (Fin n) (Fin n) K) k j •
        (Pi.basisFun K (Fin n)).dualBasis k := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hcoord : ∀ (i : Fin n) (w : Fin n → K),
      (Pi.basisFun K (Fin n)).dualBasis i w = w i := by
    intro i w
    rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
  simp_rw [hcoord]
  change (Matrix.mulVecLin (inverseTranspose (g⁻¹).val : Matrix (Fin n) (Fin n) K) v) j =
    ∑ k : Fin n, (g.val : Matrix (Fin n) (Fin n) K) k j * v k
  have hmat :
      (inverseTranspose (g⁻¹).val : Matrix (Fin n) (Fin n) K) =
        (g.val : Matrix (Fin n) (Fin n) K)ᵀ := by
    change (inverseTranspose g.val⁻¹ : Matrix (Fin n) (Fin n) K) = _
    rw [coe_inverseTranspose, inv_inv]
  rw [hmat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply]

private theorem equivMvPolynomial_symmetricAlgebra_contragredientRep_dual
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (g : G)
    (p : SymmetricAlgebra K (Module.Dual K (Fin n → K))) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin n)).dualBasis
        ((contragredientRep G).dual.symmetricAlgebra g p) =
      g.val • SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin n)).dualBasis p := by
  rw [Representation.symmetricAlgebra_apply, MvPolynomial.generalLinearGroup_smul_def]
  let b := (Pi.basisFun K (Fin n)).dualBasis
  let e := SymmetricAlgebra.equivMvPolynomial b
  change (e.toAlgHom.comp (SymmetricAlgebra.map K ((contragredientRep G).dual g))) p =
    ((MvPolynomial.generalLinearAlgHom g.val).comp e.toAlgHom) p
  refine AlgHom.congr_fun ?_ p
  apply SymmetricAlgebra.algHom_ext
  apply b.ext
  intro j
  change e (SymmetricAlgebra.map K ((contragredientRep G).dual g)
      (SymmetricAlgebra.ι K _ (b j))) =
    MvPolynomial.generalLinearAlgHom g.val (e (SymmetricAlgebra.ι K _ (b j)))
  rw [← Representation.symmetricAlgebra_apply, Representation.symmetricAlgebra_ι,
    contragredientRep_dual_dualBasis]
  simp only [e, b, map_sum, map_smul, SymmetricAlgebra.equivMvPolynomial_ι,
    Module.Basis.constr_basis, MvPolynomial.generalLinearAlgHom_X]

/-- Canonical $K$-algebra equivalence identifying the symmetric-algebra invariants of the dual
contragredient representation with `FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G`. -/
private noncomputable def symmetricAlgebraInvariantsEquivFixedPoints
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (contragredientRep G).dual.symmetricAlgebraInvariants ≃ₐ[K]
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin n)).dualBasis
  { toFun := fun p ↦ ⟨e p.val, by
      rw [FixedPoints.mem_subalgebra]
      intro g
      change g.val • e p.val = e p.val
      rw [← equivMvPolynomial_symmetricAlgebra_contragredientRep_dual G g p.val]
      exact congrArg e ((Representation.mem_symmetricAlgebraInvariants _ p.val).mp p.property g)⟩
    invFun := fun q ↦ ⟨e.symm q.val, by
      rw [Representation.mem_symmetricAlgebraInvariants]
      intro g
      apply e.injective
      rw [equivMvPolynomial_symmetricAlgebra_contragredientRep_dual G g (e.symm q.val),
        AlgEquiv.apply_symm_apply]
      exact FixedPoints.mem_subalgebra.mp q.property g⟩
    left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.val)
    right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.val)
    map_mul' := fun p₁ p₂ ↦ Subtype.ext (map_mul e p₁.val p₂.val)
    map_add' := fun p₁ p₂ ↦ Subtype.ext (map_add e p₁.val p₂.val)
    map_smul' := fun c p ↦ Subtype.ext (map_smul e c p.val) }

end Bridge

/-! ### 4. Full Chevalley–Shephard–Todd Theorem in Characteristic Zero -/

section ChevalleyShephardToddGeneral

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- **Chevalley–Shephard–Todd theorem (forward direction)**: if $G \le \mathrm{GL}_n(K)$ is a
finite pseudo-reflection group over a field $K$ of characteristic zero, then there exist $n$
algebraically independent homogeneous polynomials $g_0, \dots, g_{n-1} \in K[X_0, \dots, X_{n-1}]$
of strictly positive total degree generating the invariant subalgebra
$K[X_0, \dots, X_{n-1}]^G$. -/
theorem exists_basicInvariants_of_isPseudoReflectionGroup
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (hG : IsPseudoReflectionGroup G) :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, 0 < (g i).totalDegree ∧ (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g) := by
  have htop : (contragredientRep G).pseudoreflectionSubgroup = ⊤ :=
    (pseudoreflectionSubgroup_contragredientRep_eq_top_iff G).mpr hG
  have hfin : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  open Representation in
  have hiff :=
    pseudoreflectionSubgroup_eq_top_iff_exists_homogeneous_bijective_aeval
      (contragredientRep G) (contragredientRep_injective G)
  obtain ⟨f, hf_hom, hf_bij⟩ := hiff.mp htop
  let eInv := symmetricAlgebraInvariantsEquivFixedPoints G
  let castFin : Fin n ≃ Fin (Module.finrank K (Fin n → K)) := finCongr hfin.symm
  let gSub : Fin n → FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
    fun i ↦ eInv (f (castFin i))
  let g : Fin n → MvPolynomial (Fin n) K := fun i ↦ (gSub i).val
  have haeval_sub_eq :
      MvPolynomial.aeval gSub =
        eInv.toAlgHom.comp ((MvPolynomial.aeval f).comp (MvPolynomial.rename castFin)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [gSub]
  have hgSub_bij : Function.Bijective (MvPolynomial.aeval (R := K) gSub) := by
    rw [haeval_sub_eq]
    exact eInv.bijective.comp (hf_bij.comp (MvPolynomial.renameEquiv K castFin).bijective)
  have haeval_eq :
      MvPolynomial.aeval (R := K) g =
        (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G).val.comp
          (MvPolynomial.aeval (R := K) gSub) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [g]
  have hg_ind : AlgebraicIndependent K g := by
    rw [algebraicIndependent_iff_injective_aeval, haeval_eq]
    exact Subtype.val_injective.comp hgSub_bij.1
  refine ⟨g, hg_ind, fun i ↦ ?_, ?_⟩
  · obtain ⟨d, hd_pos, hfd⟩ := hf_hom (castFin i)
    have hgi_hom_d : (g i).IsHomogeneous d :=
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Module.Dual K (Fin n → K))
        (Pi.basisFun K (Fin n)).dualBasis d (f (castFin i)).val).mpr hfd
    have hgi_ne : g i ≠ 0 := by
      intro h0
      have hinj := algebraicIndependent_iff_injective_aeval.mp hg_ind
      have hX0 :
          MvPolynomial.aeval (R := K) g (MvPolynomial.X i) = MvPolynomial.aeval (R := K) g 0 := by
        simp [h0]
      exact MvPolynomial.X_ne_zero (R := K) i (hinj hX0)
    have hdeg : (g i).totalDegree = d := hgi_hom_d.totalDegree hgi_ne
    exact ⟨hdeg ▸ hd_pos, hdeg ▸ hgi_hom_d⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨p, hp⟩ := hgSub_bij.2 ⟨q, hq⟩
      have hqp : MvPolynomial.aeval g p = q := by
        rw [haeval_eq]
        exact congrArg Subtype.val hp
      rw [← MvPolynomial.aeval_range (R := K) g]
      exact ⟨p, hqp⟩
    · intro hq
      have hle : Algebra.adjoin K (Set.range g) ≤
          FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
        Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (gSub i).property)
      exact hle hq

/-- **Chevalley–Shephard–Todd theorem (converse direction)**: if the invariant subalgebra
$K[X_0, \dots, X_{n-1}]^G$ of a finite subgroup $G \le \mathrm{GL}_n(K)$ over a field $K$ of
characteristic zero is generated by $n$ algebraically independent homogeneous polynomials, then
$G$ is a pseudo-reflection group. -/
theorem isPseudoReflectionGroup_of_exists_basicInvariants
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (h : ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g)) :
    IsPseudoReflectionGroup G := by
  obtain ⟨g, hg_ind, -, hG_eq⟩ := h
  let eInv := symmetricAlgebraInvariantsEquivFixedPoints G
  have hg_mem : ∀ i : Fin n, g i ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G := by
    intro i
    rw [hG_eq]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  let gSub : Fin n → FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
    fun i ↦ ⟨g i, hg_mem i⟩
  let f : Fin n → (contragredientRep G).dual.symmetricAlgebraInvariants :=
    fun i ↦ eInv.symm (gSub i)
  have haeval_f :
      MvPolynomial.aeval (R := K) f =
        eInv.symm.toAlgHom.comp (MvPolynomial.aeval (R := K) gSub) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f]
  have haeval_g :
      MvPolynomial.aeval (R := K) g =
        (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G).val.comp
          (MvPolynomial.aeval (R := K) gSub) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [gSub]
  have hgSub_inj : Function.Injective (MvPolynomial.aeval (R := K) gSub) := by
    intro p₁ p₂ hp
    apply algebraicIndependent_iff_injective_aeval.mp hg_ind
    rw [haeval_g]
    exact congrArg Subtype.val hp
  have hgSub_surj : Function.Surjective (MvPolynomial.aeval (R := K) gSub) := by
    rintro ⟨q, hq⟩
    rw [hG_eq, ← MvPolynomial.aeval_range (R := K) g] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, Subtype.ext ?_⟩
    change ((MvPolynomial.aeval (R := K) gSub) p).val = q
    rw [← hp]
    exact (AlgHom.congr_fun haeval_g p).symm
  have hf_bij : Function.Bijective (MvPolynomial.aeval (R := K) f) := by
    rw [haeval_f]
    exact eInv.symm.bijective.comp ⟨hgSub_inj, hgSub_surj⟩
  open Representation in
  have htop : (contragredientRep G).pseudoreflectionSubgroup = ⊤ :=
    pseudoreflectionSubgroup_eq_top_of_bijective_aeval
      (contragredientRep G) (contragredientRep_injective G) hf_bij
  exact (pseudoreflectionSubgroup_contragredientRep_eq_top_iff G).mp htop

/-- **Chevalley–Shephard–Todd theorem in characteristic zero**: for any finite subgroup
$G \le \mathrm{GL}_n(K)$ over a field $K$ of characteristic zero, the invariant subalgebra
$K[X_0, \dots, X_{n-1}]^G$ is generated by $n$ algebraically independent homogeneous polynomials
if and only if $G$ is a pseudo-reflection group. -/
theorem chevalley_shephard_todd
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g)) ↔
      IsPseudoReflectionGroup G := by
  refine ⟨isPseudoReflectionGroup_of_exists_basicInvariants G, fun hG ↦ ?_⟩
  obtain ⟨g, hg_ind, hg_hom, hG_eq⟩ := exists_basicInvariants_of_isPseudoReflectionGroup G hG
  exact ⟨g, hg_ind, fun i ↦ (hg_hom i).2, hG_eq⟩

/-- **Row-substitution Chevalley–Shephard–Todd theorem in characteristic zero**: for any finite
subgroup $G \le \mathrm{GL}_n(K)$ over a field $K$ of characteristic zero, the subalgebra of
polynomials invariant under linear row substitution $h(\mathbf{x}) = h(A \cdot \mathbf{x})$ for
all $A \in G$ is generated by $n$ algebraically independent homogeneous polynomials if and only if
$G$ is a pseudo-reflection group. -/
theorem chevalley_shephard_todd_row
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      ∀ h : MvPolynomial (Fin n) K,
        (∀ A ∈ G, MvPolynomial.linearSubst (A : Matrix (Fin n) (Fin n) K) h = h) ↔
          h ∈ Algebra.adjoin K (Set.range g)) ↔
      IsPseudoReflectionGroup G := by
  have : Finite (G.map inverseTranspose.toMonoidHom) :=
    Finite.of_surjective
      (fun g : G ↦ (⟨inverseTranspose g.val, ⟨g.val, g.property, rfl⟩⟩ : G.map
          inverseTranspose.toMonoidHom))
      (by rintro ⟨_, ⟨a, ha, rfl⟩⟩; exact ⟨⟨a, ha⟩, rfl⟩)
  rw [← isPseudoReflectionGroup_map_inverseTranspose_iff G,
    ← chevalley_shephard_todd (G.map inverseTranspose.toMonoidHom)]
  refine ⟨fun ⟨g, hg_ind, hg_hom, hmem⟩ ↦ ⟨g, hg_ind, hg_hom, ?_⟩,
    fun ⟨g, hg_ind, hg_hom, heq⟩ ↦ ⟨g, hg_ind, hg_hom, ?_⟩⟩
  · ext h
    rw [← MvPolynomial.linearSubst_eq_iff_smul_eq G h]
    exact hmem h
  · intro h
    rw [MvPolynomial.linearSubst_eq_iff_smul_eq G h, heq]

end ChevalleyShephardToddGeneral

end Matrix.GeneralLinearGroup
