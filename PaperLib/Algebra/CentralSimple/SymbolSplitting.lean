/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.CyclicSymbolAlgebra
public import PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
public import TauCeti.RingTheory.Norm.Units

import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.BrauerGroup.Splitting
import TauCeti.Algebra.CrossedProduct.Splitting.Class
import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
import TauCeti.FieldTheory.GaloisCohomology.Kummer.CoeffProP
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Compact
import TauCeti.FieldTheory.GaloisCohomology.Kummer.InverseLimit
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass

/-!
# Cyclic Symbol Algebras: Symmetries, Prime Dichotomy, and the Brauer--Kummer Bridge

This module establishes structural symmetries, base-change and $m$-th root splitting theory,
prime-degree split-or-division dichotomy (and its degree-$4$ counterexample), cohomological
Brauer--Kummer identification, the Steinberg relation, Albert's norm-splitting criteria, and real
classification for degree-$m$ cyclic symbol algebras `(a, b)_ζ = CyclicSymbolAlgebra m a b ζ`.

## Main declarations

* Symmetries & splitting: `Algebra.cyclicOpAlgEquiv`,
  `Algebra.brauerGroup_mk_cyclicSymbolAlgebra_inv`,
  `Algebra.brauerGroup_mk_cyclicSymbolAlgebra_mul_left`, `Algebra.cyclicInvRootAlgEquiv`,
  `Algebra.cyclicSymbolBaseChangeEquiv`, `Algebra.baseChange_brauerGroup_mk_cyclicSymbolAlgebra`,
  `Algebra.cyclicSplitOfPowEqAlgEquiv`, `Algebra.isSplittingField_cyclicSymbolAlgebra_of_pow_eq`,
  `Algebra.nonempty_algEquiv_matrix_of_add_eq_one`,
  `Algebra.brauerGroup_mk_cyclicSymbolAlgebra_eq_one_of_add_eq_one`
* Degree, index & prime dichotomy: `Algebra.deg_cyclicSymbolAlgebra`,
  `Algebra.index_cyclicSymbolAlgebra_dvd`,
  `Algebra.isSplittingField_or_forall_isUnit_cyclicSymbolAlgebra`,
  `Algebra.nonempty_algEquiv_matrix_or_forall_isUnit_cyclicSymbolAlgebra`,
  `Algebra.cyclicFourSqAlgEquivMatrixQuaternion`,
  `Algebra.not_isSplittingField_and_not_forall_isUnit_cyclicSymbolAlgebra_four_gaussianRat`,
  `Algebra.exists_not_isSplittingField_and_not_forall_isUnit_cyclicSymbolAlgebra_four`
* Brauer--Kummer bridge & norm splitting:
  `Algebra.brauerGroupEquivBr_cyclicSymbolAlgebra_eq_kummerBrauerClass`,
  `Algebra.brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup`,
  `Algebra.brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup_left`,
  `Algebra.nonempty_algEquiv_matrix_iff_mem_normGroup_left`,
  `Algebra.forall_isUnit_cyclicSymbolAlgebra_iff_notMem_normGroup`,
  `Algebra.cyclicSymbolBrauer_two_eq_one_iff_of_ringEquiv_real`,
  `Algebra.nonempty_algEquiv_matrix_real_two_neg_one_two`,
  `Algebra.forall_isUnit_cyclicSymbolAlgebra_real_neg_one_neg_one`

## References

* Diana Savin, *About split quaternion algebras over quadratic fields and symbol algebras of
  degree $n$*, arXiv:1511.07509 (2015) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion TensorProduct

universe u v

namespace Algebra

open CyclicSymbolAlgebra

/-! ### 1. Opposite, root-inversion, base-change symmetries, and $m$-th root splitting -/

section SymmetriesAndSplitting

variable {F : Type u} [Field F]

private noncomputable def cyclicToOpHom (m : ℕ) (a b : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m a b ζ →ₐ[F] (CyclicSymbolAlgebra m b a ζ)ᵐᵒᵖ :=
  cyclicLift (MulOpposite.op (genY m b a ζ)) (MulOpposite.op (genX m b a ζ))
    (by rw [← MulOpposite.op_pow, genY_pow]; rfl)
    (by rw [← MulOpposite.op_pow, genX_pow]; rfl)
    (by rw [← MulOpposite.op_mul, genY_mul_genX, ← Algebra.smul_def, MulOpposite.op_smul,
      MulOpposite.op_mul, Algebra.smul_def])

private noncomputable def cyclicFromOpHom (m : ℕ) (a b : Fˣ) (ζ : F) :
    (CyclicSymbolAlgebra m a b ζ)ᵐᵒᵖ →ₐ[F] CyclicSymbolAlgebra m b a ζ where
  toFun x := (cyclicToOpHom m a b ζ x.unop).unop
  map_one' := by simp
  map_mul' _ _ := by simp only [MulOpposite.unop_mul, map_mul]
  map_zero' := by simp
  map_add' _ _ := by simp only [MulOpposite.unop_add, map_add]
  commutes' _ := by simp [AlgHom.commutes]

/-- Opposite-algebra swap isomorphism $(a, b)_\zeta^{\mathrm{op}} \simeq_F (b, a)_\zeta$. -/
noncomputable def cyclicOpAlgEquiv (m : ℕ) (a b : Fˣ) (ζ : F) :
    (CyclicSymbolAlgebra m a b ζ)ᵐᵒᵖ ≃ₐ[F] CyclicSymbolAlgebra m b a ζ :=
  AlgEquiv.ofAlgHom (cyclicFromOpHom m a b ζ) (cyclicToOpHom m b a ζ)
    (by ext <;> simp [cyclicFromOpHom, cyclicToOpHom])
    (by
      apply AlgHom.ext; intro x; obtain ⟨z, rfl⟩ := MulOpposite.op_surjective x
      apply MulOpposite.unop_injective
      let f : CyclicSymbolAlgebra m a b ζ →ₐ[F] CyclicSymbolAlgebra m a b ζ :=
        { toFun w := (cyclicToOpHom m b a ζ (cyclicToOpHom m a b ζ w).unop).unop
          map_one' := by simp, map_mul' _ _ := by simp, map_zero' := by simp,
          map_add' _ _ := by simp, commutes' _ := by simp [AlgHom.commutes] }
      exact DFunLike.congr_fun (show f = AlgHom.id F _ by ext <;> simp [f, cyclicToOpHom]) z)

@[simp, grind =] theorem cyclicOpAlgEquiv_op_genX (m : ℕ) (a b : Fˣ) (ζ : F) :
    cyclicOpAlgEquiv m a b ζ (MulOpposite.op (genX m a b ζ)) = genY m b a ζ := by
  simp [cyclicOpAlgEquiv, cyclicFromOpHom, cyclicToOpHom]

@[simp, grind =] theorem cyclicOpAlgEquiv_op_genY (m : ℕ) (a b : Fˣ) (ζ : F) :
    cyclicOpAlgEquiv m a b ζ (MulOpposite.op (genY m a b ζ)) = genX m b a ζ := by
  simp [cyclicOpAlgEquiv, cyclicFromOpHom, cyclicToOpHom]

@[simp, grind =] theorem cyclicOpAlgEquiv_symm_genX (m : ℕ) (a b : Fˣ) (ζ : F) :
    (cyclicOpAlgEquiv m a b ζ).symm (genX m b a ζ) = MulOpposite.op (genY m a b ζ) := by
  simp [cyclicOpAlgEquiv, cyclicToOpHom]

@[simp, grind =] theorem cyclicOpAlgEquiv_symm_genY (m : ℕ) (a b : Fˣ) (ζ : F) :
    (cyclicOpAlgEquiv m a b ζ).symm (genY m b a ζ) = MulOpposite.op (genX m a b ζ) := by
  simp [cyclicOpAlgEquiv, cyclicToOpHom]

private lemma brauerGroup_mk_cyclicSymbolAlgebra_one_left {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (m : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (b : Fˣ)
    [FiniteDimensional F (CyclicSymbolAlgebra m 1 b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m 1 b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m 1 b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m 1 b ζ)) = 1 := by
  have : NeZero m := ⟨by omega⟩
  exact (TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
    (A := TauCeti.CSA.of F (CyclicSymbolAlgebra m 1 b ζ))
    (B := TauCeti.CSA.of F (Matrix (Fin m) (Fin m) F))
    (cyclicOneLeftAlgEquivMatrix hm hunit hζ b)).trans
    (TauCeti.BrauerGroup.mk_eq_one_iff.mpr (TauCeti.isBrauerTrivial_matrix F m))

private lemma brauerGroup_mk_cyclicSymbolAlgebra_mul_right {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (m : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b₁ b₂ : Fˣ)
    [FiniteDimensional F (CyclicSymbolAlgebra m a (b₁ * b₂) ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a (b₁ * b₂) ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a (b₁ * b₂) ζ)]
    [FiniteDimensional F (CyclicSymbolAlgebra m a b₁ ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b₁ ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b₁ ζ)]
    [FiniteDimensional F (CyclicSymbolAlgebra m a b₂ ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b₂ ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b₂ ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a (b₁ * b₂) ζ)) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b₁ ζ)) *
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b₂ ζ)) := by
  have := finiteDimensional_of_isPrimitiveRoot hm hunit 1 b₂ hζ
  have := isCentral hm hunit 1 b₂ hζ; have := isSimpleRing hm hunit 1 b₂ hζ
  have heq : TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a (b₁ * b₂) ζ)) *
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m 1 b₂ ζ)) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b₁ ζ)) *
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b₂ ζ)) := by
    simpa only [← TauCeti.BrauerGroup.mk_tensorProduct] using
      TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
        (A := TauCeti.CSA.tensorProduct
          (TauCeti.CSA.of F (CyclicSymbolAlgebra m a (b₁ * b₂) ζ))
          (TauCeti.CSA.of F (CyclicSymbolAlgebra m 1 b₂ ζ)))
        (B := TauCeti.CSA.tensorProduct (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b₁ ζ))
          (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b₂ ζ)))
        (cyclicMulRightTensorAlgEquiv hm hunit hζ a b₁ b₂)
  rwa [brauerGroup_mk_cyclicSymbolAlgebra_one_left hm hunit hζ b₂, mul_one] at heq

/-- Opposite-algebra inversion: $[(a, b)_\zeta]^{-1} = [(b, a)_\zeta]$ in $\mathrm{Br}(F)$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_inv (m : ℕ) (a b : Fˣ) (ζ : F)
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)]
    [FiniteDimensional F (CyclicSymbolAlgebra m b a ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m b a ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m b a ζ)] :
    (TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)))⁻¹ =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m b a ζ)) := by
  rw [← TauCeti.BrauerGroup.mk_op]
  exact TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
    (A := TauCeti.CSA.op (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)))
    (B := TauCeti.CSA.of F (CyclicSymbolAlgebra m b a ζ)) (cyclicOpAlgEquiv m a b ζ)

/-- Left-slot multiplicativity $[(a_1 a_2, b)_\zeta] = [(a_1, b)_\zeta] \cdot [(a_2, b)_\zeta]$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_mul_left {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a₁ a₂ b : Fˣ)
    [FiniteDimensional F (CyclicSymbolAlgebra m (a₁ * a₂) b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m (a₁ * a₂) b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m (a₁ * a₂) b ζ)]
    [FiniteDimensional F (CyclicSymbolAlgebra m a₁ b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a₁ b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a₁ b ζ)]
    [FiniteDimensional F (CyclicSymbolAlgebra m a₂ b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a₂ b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a₂ b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m (a₁ * a₂) b ζ)) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a₁ b ζ)) *
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a₂ b ζ)) := by
  have := finiteDimensional_of_isPrimitiveRoot hm hunit b (a₁ * a₂) hζ
  have := isCentral hm hunit b (a₁ * a₂) hζ; have := isSimpleRing hm hunit b (a₁ * a₂) hζ
  have := finiteDimensional_of_isPrimitiveRoot hm hunit b a₁ hζ
  have := isCentral hm hunit b a₁ hζ; have := isSimpleRing hm hunit b a₁ hζ
  have := finiteDimensional_of_isPrimitiveRoot hm hunit b a₂ hζ
  have := isCentral hm hunit b a₂ hζ; have := isSimpleRing hm hunit b a₂ hζ
  rw [← inv_inv (TauCeti.BrauerGroup.mk _), brauerGroup_mk_cyclicSymbolAlgebra_inv,
    brauerGroup_mk_cyclicSymbolAlgebra_mul_right hm hunit hζ,
    mul_inv, brauerGroup_mk_cyclicSymbolAlgebra_inv, brauerGroup_mk_cyclicSymbolAlgebra_inv]

/-- Root-inversion swap isomorphism $(a, b)_\zeta \simeq_F (b, a)_{\zeta^{-1}}$ for any
$\zeta \ne 0$, sending $X \mapsto Y$ and $Y \mapsto X$. -/
noncomputable def cyclicInvRootAlgEquiv {ζ : F} (hζ0 : ζ ≠ 0) (m : ℕ) (a b : Fˣ) :
    CyclicSymbolAlgebra m a b ζ ≃ₐ[F] CyclicSymbolAlgebra m b a ζ⁻¹ :=
  AlgEquiv.ofAlgHom
    (cyclicLift (genY m b a ζ⁻¹) (genX m b a ζ⁻¹) genY_pow genX_pow (by
      rw [genY_mul_genX, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hζ0, map_one, one_mul]))
    (cyclicLift (genY m a b ζ) (genX m a b ζ) genY_pow genX_pow (by
      rw [genY_mul_genX, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ0, map_one, one_mul]))
    (by ext <;> simp) (by ext <;> simp)

@[simp, grind =] theorem cyclicInvRootAlgEquiv_genX {ζ : F} (hζ0 : ζ ≠ 0) (m : ℕ) (a b : Fˣ) :
    cyclicInvRootAlgEquiv hζ0 m a b (genX m a b ζ) = genY m b a ζ⁻¹ := by
  simp [cyclicInvRootAlgEquiv]

@[simp, grind =] theorem cyclicInvRootAlgEquiv_genY {ζ : F} (hζ0 : ζ ≠ 0) (m : ℕ) (a b : Fˣ) :
    cyclicInvRootAlgEquiv hζ0 m a b (genY m a b ζ) = genX m b a ζ⁻¹ := by
  simp [cyclicInvRootAlgEquiv]

@[simp, grind =] theorem cyclicInvRootAlgEquiv_symm_genX {ζ : F} (hζ0 : ζ ≠ 0) (m : ℕ) (a b : Fˣ) :
    (cyclicInvRootAlgEquiv hζ0 m a b).symm (genX m b a ζ⁻¹) = genY m a b ζ := by
  simp [cyclicInvRootAlgEquiv]

@[simp, grind =] theorem cyclicInvRootAlgEquiv_symm_genY {ζ : F} (hζ0 : ζ ≠ 0) (m : ℕ) (a b : Fˣ) :
    (cyclicInvRootAlgEquiv hζ0 m a b).symm (genY m b a ζ⁻¹) = genX m a b ζ := by
  simp [cyclicInvRootAlgEquiv]

/-- Brauer invariance under simultaneous argument swap and root inversion:
$[(b, a)_{\zeta^{-1}}] = [(a, b)_\zeta]$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_swap_inv_root (m : ℕ) (a b : Fˣ) {ζ : F} (hζ0 : ζ ≠ 0)
    [FiniteDimensional F (CyclicSymbolAlgebra m b a ζ⁻¹)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m b a ζ⁻¹)]
    [IsSimpleRing (CyclicSymbolAlgebra m b a ζ⁻¹)]
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m b a ζ⁻¹)) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)) :=
  (TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
    (A := TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ))
    (B := TauCeti.CSA.of F (CyclicSymbolAlgebra m b a ζ⁻¹))
    (cyclicInvRootAlgEquiv hζ0 m a b)).symm

/-- Inverting the primitive root inverts the cyclic symbol Brauer class:
$[(a, b)_{\zeta^{-1}}] = [(a, b)_\zeta]^{-1}$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_inv_root {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (m : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ)
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ⁻¹)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ⁻¹)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ⁻¹)]
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ⁻¹)) =
      (TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)))⁻¹ := by
  have := finiteDimensional_of_isPrimitiveRoot hm hunit b a hζ
  have := isCentral hm hunit b a hζ; have := isSimpleRing hm hunit b a hζ
  rw [brauerGroup_mk_cyclicSymbolAlgebra_swap_inv_root m b a (hζ.ne_zero (by omega)),
    brauerGroup_mk_cyclicSymbolAlgebra_inv]

section BaseChange

variable {K : Type v} [Field K] [Algebra F K]

private noncomputable def cyclicBaseChangeToHom (m : ℕ) (a b : Fˣ) (ζ : F) :
    K ⊗[F] CyclicSymbolAlgebra m a b ζ →ₐ[K]
      CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
        (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ) :=
  let aK := Units.map (algebraMap F K : F →* K) a
  let bK := Units.map (algebraMap F K : F →* K) b
  let ζK := algebraMap F K ζ
  let B := CyclicSymbolAlgebra m aK bK ζK
  let _ : Algebra F B := Algebra.restrictScalars F K B
  have _ : IsScalarTower F K B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : CyclicSymbolAlgebra m a b ζ →ₐ[F] B :=
    cyclicLift (genX m aK bK ζK) (genY m aK bK ζK)
      (by rw [genX_pow, IsScalarTower.algebraMap_apply F K B]; rfl)
      (by rw [genY_pow, IsScalarTower.algebraMap_apply F K B]; rfl)
      (by rw [genY_mul_genX, IsScalarTower.algebraMap_apply F K B])
  Algebra.TensorProduct.lift (Algebra.ofId K B) g fun k z ↦ by
    rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left k (g z)

private noncomputable def cyclicBaseChangeInvHom (m : ℕ) (a b : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
      (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ) →ₐ[K]
      K ⊗[F] CyclicSymbolAlgebra m a b ζ :=
  cyclicLift (1 ⊗ₜ[F] genX m a b ζ) (1 ⊗ₜ[F] genY m a b ζ)
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, genX_pow,
      Algebra.algebraMap_eq_smul_one (R := F), ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.algebraMap_apply]; rfl)
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, genY_pow,
      Algebra.algebraMap_eq_smul_one (R := F), ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.algebraMap_apply]; rfl)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      genY_mul_genX, ← Algebra.smul_def, TensorProduct.tmul_smul, ← Algebra.smul_def,
      IsScalarTower.algebraMap_smul])

private lemma cyclicBaseChangeToHom_tmul_gen (m : ℕ) (a b : Fˣ) (ζ : F) :
    cyclicBaseChangeToHom (K := K) m a b ζ (1 ⊗ₜ[F] genX m a b ζ) =
        genX m (Units.map (algebraMap F K : F →* K) a)
          (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ) ∧
      cyclicBaseChangeToHom (K := K) m a b ζ (1 ⊗ₜ[F] genY m a b ζ) =
        genY m (Units.map (algebraMap F K : F →* K) a)
          (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ) := by
  let B := CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
    (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ)
  let _ : Algebra F B := Algebra.restrictScalars F K B
  have _ : IsScalarTower F K B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  unfold cyclicBaseChangeToHom
  exact ⟨by rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, cyclicLift_genX],
    by rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, cyclicLift_genY]⟩

/-- Canonical scalar-extension isomorphism
$K \otimes_F (a, b)_\zeta \simeq_K (a_K, b_K)_{\zeta_K}$ along any field extension $K / F$. -/
noncomputable def cyclicSymbolBaseChangeEquiv (m : ℕ) (a b : Fˣ) (ζ : F) :
    K ⊗[F] CyclicSymbolAlgebra m a b ζ ≃ₐ[K]
      CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
        (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ) :=
  AlgEquiv.ofAlgHom (cyclicBaseChangeToHom (K := K) m a b ζ)
    (cyclicBaseChangeInvHom (K := K) m a b ζ)
    (by
      have h := cyclicBaseChangeToHom_tmul_gen (K := K) m a b ζ
      ext <;> simp [cyclicBaseChangeInvHom, h.1, h.2])
    (by
      have h := cyclicBaseChangeToHom_tmul_gen (K := K) m a b ζ
      apply Algebra.TensorProduct.ext (by ext); ext <;> simp [cyclicBaseChangeInvHom, h.1, h.2])

@[simp, grind =] theorem cyclicSymbolBaseChangeEquiv_one_tmul_genX (m : ℕ) (a b : Fˣ) (ζ : F) :
    cyclicSymbolBaseChangeEquiv (K := K) m a b ζ (1 ⊗ₜ[F] genX m a b ζ) =
      genX m (Units.map (algebraMap F K : F →* K) a)
        (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ) :=
  (cyclicBaseChangeToHom_tmul_gen m a b ζ).1

@[simp, grind =] theorem cyclicSymbolBaseChangeEquiv_one_tmul_genY (m : ℕ) (a b : Fˣ) (ζ : F) :
    cyclicSymbolBaseChangeEquiv (K := K) m a b ζ (1 ⊗ₜ[F] genY m a b ζ) =
      genY m (Units.map (algebraMap F K : F →* K) a)
        (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ) :=
  (cyclicBaseChangeToHom_tmul_gen m a b ζ).2

@[simp, grind =] theorem cyclicSymbolBaseChangeEquiv_symm_genX (m : ℕ) (a b : Fˣ) (ζ : F) :
    (cyclicSymbolBaseChangeEquiv (K := K) m a b ζ).symm
        (genX m (Units.map (algebraMap F K : F →* K) a)
          (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ)) =
      1 ⊗ₜ[F] genX m a b ζ := by
  simp [cyclicSymbolBaseChangeEquiv, cyclicBaseChangeInvHom]

@[simp, grind =] theorem cyclicSymbolBaseChangeEquiv_symm_genY (m : ℕ) (a b : Fˣ) (ζ : F) :
    (cyclicSymbolBaseChangeEquiv (K := K) m a b ζ).symm
        (genY m (Units.map (algebraMap F K : F →* K) a)
          (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ)) =
      1 ⊗ₜ[F] genY m a b ζ := by
  simp [cyclicSymbolBaseChangeEquiv, cyclicBaseChangeInvHom]

end BaseChange

/-- Scalar extension of cyclic symbol Brauer classes along a field extension $K / F$ in a common
universe: `baseChange F K [(a, b)_ζ] = [(a_K, b_K)_{ζ_K}]`. -/
theorem baseChange_brauerGroup_mk_cyclicSymbolAlgebra {K : Type u} [Field K] [Algebra F K]
    (m : ℕ) (a b : Fˣ) (ζ : F)
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)]
    [FiniteDimensional K (CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
      (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ))]
    [Algebra.IsCentral K (CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
      (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ))]
    [IsSimpleRing (CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
      (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ))] :
    TauCeti.BrauerGroup.baseChange F K
        (TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ))) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m
        (Units.map (algebraMap F K : F →* K) a) (Units.map (algebraMap F K : F →* K) b)
        (algebraMap F K ζ))) := by
  rw [TauCeti.BrauerGroup.baseChange_mk]
  exact TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
    (A := TauCeti.CSA.baseChange K (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)))
    (B := TauCeti.CSA.of K (CyclicSymbolAlgebra m (Units.map (algebraMap F K : F →* K) a)
      (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ)))
    (cyclicSymbolBaseChangeEquiv (K := K) m a b ζ)

/-- Scaling $X \mapsto \alpha X$ yields $(a, b)_\zeta \simeq_F (1, b)_\zeta$ whenever
$\alpha^m = a$. -/
noncomputable def cyclicPowLeftAlgEquivOfEq {m : ℕ} {a : Fˣ} (α b : Fˣ) (ζ : F)
    (hα : (α : F) ^ m = (a : F)) :
    CyclicSymbolAlgebra m a b ζ ≃ₐ[F] CyclicSymbolAlgebra m 1 b ζ :=
  have hcomm (c : F) (d : Fˣ) : genY m d b ζ * (c • genX m d b ζ) =
      algebraMap F _ ζ * ((c • genX m d b ζ) * genY m d b ζ) := by
    rw [Algebra.mul_smul_comm, genY_mul_genX, ← Algebra.smul_def, smul_comm,
      Algebra.smul_def, ← Algebra.smul_mul_assoc]
  AlgEquiv.ofAlgHom
    (cyclicLift ((α : F) • genX m 1 b ζ) (genY m 1 b ζ)
      (by rw [smul_pow, genX_pow, Units.val_one, map_one, Algebra.smul_def, mul_one, hα])
      genY_pow (hcomm _ _))
    (cyclicLift (((α⁻¹ : Fˣ) : F) • genX m a b ζ) (genY m a b ζ)
      (by rw [smul_pow, genX_pow, ← hα, Algebra.smul_def, ← map_mul, ← mul_pow,
        Units.inv_mul, one_pow, Units.val_one]) genY_pow (hcomm _ _))
    (by ext <;> simp [smul_smul]) (by ext <;> simp [smul_smul])

/-- Scaling $X \mapsto \alpha X$ yields $(\alpha^m, b)_\zeta \simeq_F (1, b)_\zeta$. -/
noncomputable def cyclicPowLeftAlgEquiv {m : ℕ} (α b : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m (α ^ m) b ζ ≃ₐ[F] CyclicSymbolAlgebra m 1 b ζ :=
  cyclicPowLeftAlgEquivOfEq α b ζ (Units.val_pow_eq_pow_val α m).symm

@[simp, grind =] theorem cyclicPowLeftAlgEquivOfEq_genX {m : ℕ} {a : Fˣ} (α b : Fˣ) (ζ : F)
    (hα : (α : F) ^ m = (a : F)) :
    cyclicPowLeftAlgEquivOfEq α b ζ hα (genX m a b ζ) = (α : F) • genX m 1 b ζ := by
  simp [cyclicPowLeftAlgEquivOfEq]

@[simp, grind =] theorem cyclicPowLeftAlgEquivOfEq_genY {m : ℕ} {a : Fˣ} (α b : Fˣ) (ζ : F)
    (hα : (α : F) ^ m = (a : F)) :
    cyclicPowLeftAlgEquivOfEq α b ζ hα (genY m a b ζ) = genY m 1 b ζ := by
  simp [cyclicPowLeftAlgEquivOfEq]

/-- Explicit matrix splitting $K \otimes_F (a, b)_\zeta \simeq_K M_m(K)$ over any field extension
$K / F$ containing an $m$-th root $\alpha \in K^\times$ of $a$. -/
noncomputable def cyclicSplitOfPowEqAlgEquiv {K : Type v} [Field K] [Algebra F K]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) {a : Fˣ} (b : Fˣ)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (α : Kˣ) (hα : (α : K) ^ m = algebraMap F K (a : F)) :
    K ⊗[F] CyclicSymbolAlgebra m a b ζ ≃ₐ[K] Matrix (Fin m) (Fin m) K :=
  (cyclicSymbolBaseChangeEquiv (K := K) m a b ζ).trans <|
    (cyclicPowLeftAlgEquivOfEq α (Units.map (algebraMap F K : F →* K) b) (algebraMap F K ζ)
      (by simpa using hα)).trans <|
      cyclicOneLeftAlgEquivMatrix hm (by simpa using hunit.map (algebraMap F K))
        (hζ.map_of_injective (algebraMap F K).injective)
        (Units.map (algebraMap F K : F →* K) b)

@[simp, grind =] theorem cyclicSplitOfPowEqAlgEquiv_one_tmul_genX {K : Type v} [Field K]
    [Algebra F K] {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) {a : Fˣ} (b : Fˣ)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (α : Kˣ) (hα : (α : K) ^ m = algebraMap F K (a : F)) :
    cyclicSplitOfPowEqAlgEquiv hm hunit b hζ α hα (1 ⊗ₜ[F] genX m a b ζ) =
      algEquivMatrix (Pi.basisFun K (Fin m)) (cyclicDiagEndo m (α : K) (algebraMap F K ζ)) := by
  dsimp only [cyclicSplitOfPowEqAlgEquiv, AlgEquiv.trans_apply]
  rw [cyclicSymbolBaseChangeEquiv_one_tmul_genX, cyclicPowLeftAlgEquivOfEq_genX, map_smul,
    cyclicOneLeftAlgEquivMatrix_apply, cyclicEndoLift_genX, ← map_smul]
  congr 1; apply LinearMap.ext; intro v; funext r; simp [cyclicDiagEndo_apply, mul_assoc]

@[simp, grind =] theorem cyclicSplitOfPowEqAlgEquiv_one_tmul_genY {K : Type v} [Field K]
    [Algebra F K] {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) {a : Fˣ} (b : Fˣ)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (α : Kˣ) (hα : (α : K) ^ m = algebraMap F K (a : F)) :
    cyclicSplitOfPowEqAlgEquiv hm hunit b hζ α hα (1 ⊗ₜ[F] genY m a b ζ) =
      algEquivMatrix (Pi.basisFun K (Fin m)) (cyclicShiftEndo m (algebraMap F K (b : F))) := by
  dsimp only [cyclicSplitOfPowEqAlgEquiv, AlgEquiv.trans_apply]
  rw [cyclicSymbolBaseChangeEquiv_one_tmul_genY, cyclicPowLeftAlgEquivOfEq_genY,
    cyclicOneLeftAlgEquivMatrix_apply, cyclicEndoLift_genY]; rfl

/-- Any field extension $K / F$ in which $a$ has an $m$-th root splits $(a, b)_\zeta$. -/
theorem isSplittingField_cyclicSymbolAlgebra_of_pow_eq {K : Type v} [Field K] [Algebra F K]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) {a : Fˣ} (b : Fˣ)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (α : Kˣ) (hα : (α : K) ^ m = algebraMap F K (a : F)) :
    TauCeti.Algebra.IsSplittingField F (CyclicSymbolAlgebra m a b ζ) K :=
  (TauCeti.Algebra.isSplittingField_iff F (CyclicSymbolAlgebra m a b ζ) K).2
    ⟨m, ⟨cyclicSplitOfPowEqAlgEquiv hm hunit b hζ α hα⟩⟩

/-- Any field extension $K / F$ in which $b$ has an $m$-th root splits $(a, b)_\zeta$. -/
theorem isSplittingField_cyclicSymbolAlgebra_of_pow_eq_right {K : Type v} [Field K] [Algebra F K]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a : Fˣ) {b : Fˣ}
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (β : Kˣ) (hβ : (β : K) ^ m = algebraMap F K (b : F)) :
    TauCeti.Algebra.IsSplittingField F (CyclicSymbolAlgebra m a b ζ) K :=
  (TauCeti.Algebra.isSplittingField_congr F _ K (cyclicInvRootAlgEquiv (hζ.ne_zero (by omega))
    m a b)).2 (isSplittingField_cyclicSymbolAlgebra_of_pow_eq hm hunit a hζ.inv β hβ)

private lemma cyclicShiftEndo_pow_apply' {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (b : R)
    (j : ℕ) (hj : j ≤ m) (v : Fin m → R) (r : Fin m) :
    ((cyclicShiftEndo m b ^ j) v) r =
      if h : r.val + j < m then v ⟨r.val + j, h⟩ else b * v ⟨r.val + j - m, by omega⟩ := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, cyclicShiftEndo_apply]
    have hm0 : 0 < m := by omega
    by_cases hr1 : r.val + 1 < m
    · simp only [hr1, ↓reduceDIte, ih (by omega) ⟨r.val + 1, hr1⟩]
      by_cases hrj : r.val + 1 + j < m
      · simp only [hrj, show r.val + (j + 1) < m by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [hrj, show ¬ (r.val + (j + 1) < m) by omega, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · simp only [hr1, hm0, ↓reduceDIte, ih (by omega) ⟨0, hm0⟩, show 0 + j < m by omega,
        show ¬ (r.val + (j + 1) < m) by omega]
      congr 2; exact Fin.ext (by dsimp; omega)

private lemma cyclicShiftEndo_pow_self' {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (b : R) :
    cyclicShiftEndo m b ^ m = algebraMap R (Module.End R (Fin m → R)) b := by
  apply LinearMap.ext; intro v; funext r
  rw [cyclicShiftEndo_pow_apply' hm b m le_rfl v r]; simp [show ¬ (r.val + m < m) by omega]

private lemma cyclicShiftEndo_mul_diag' {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (b ζ : R)
    (hζ : ζ ^ m = 1) :
    cyclicShiftEndo m b * cyclicDiagEndo m 1 ζ =
      algebraMap R (Module.End R (Fin m → R)) ζ *
        (cyclicDiagEndo m 1 ζ * cyclicShiftEndo m b) := by
  apply LinearMap.ext; intro v; funext r
  have hm0 : 0 < m := by omega
  by_cases hr1 : r.val + 1 < m
  · simp [mul_apply_eq_comp, hr1, pow_succ]; ring
  · have hrm : r.val + 1 = m := by omega
    simp only [mul_apply_eq_comp, Module.algebraMap_end_apply, cyclicDiagEndo_apply,
      cyclicShiftEndo_apply, hr1, hm0, ↓reduceDIte, pow_zero, Pi.smul_apply, smul_eq_mul]
    calc b * (1 * 1 * v ⟨0, hm0⟩) = 1 * ζ ^ (r.val + 1) * (b * v ⟨0, hm0⟩) := by rw [hrm, hζ]; ring
      _ = ζ * (1 * ζ ^ r.val * (b * v ⟨0, hm0⟩)) := by rw [pow_succ]; ring

/-- **Steinberg splitting isomorphism**: whenever $a + b = 1$ in $F$, the cyclic symbol algebra
$(a, b)_\zeta$ splits directly over $F$ as $M_m(F)$. -/
theorem nonempty_algEquiv_matrix_of_add_eq_one {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) {a b : Fˣ} (hab : (a : F) + (b : F) = 1) :
    Nonempty (CyclicSymbolAlgebra m a b ζ ≃ₐ[F] Matrix (Fin m) (Fin m) F) := by
  let S : Module.End F (Fin m → F) := cyclicShiftEndo m (a : F)
  let D' : Module.End F (Fin m → F) := cyclicDiagEndo m 1 ζ⁻¹
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hSD' : S * D' = algebraMap F (Module.End F (Fin m → F)) ζ⁻¹ * (D' * S) :=
    cyclicShiftEndo_mul_diag' hm (a : F) ζ⁻¹ (by rw [inv_pow, hζ.pow_eq_one, inv_one])
  have hD'S : D' * S = algebraMap F (Module.End F (Fin m → F)) ζ * (S * D') := by
    rw [← one_mul (D' * S), ← map_one (algebraMap F (Module.End F (Fin m → F))),
      ← mul_inv_cancel₀ hζ0, map_mul, mul_assoc, ← hSD']
  have hD'_pow : D' ^ m = 1 := by
    apply LinearMap.ext; intro v; funext r
    have hpow (k : ℕ) : ((D' ^ k) v) r = (1 * (ζ⁻¹) ^ r.val) ^ k * v r := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, cyclicDiagEndo_apply, ih, pow_succ']; ring
    rw [hpow m, one_mul, ← pow_mul, mul_comm r.val m, pow_mul, inv_pow, hζ.pow_eq_one, inv_one,
      one_pow, one_mul]; rfl
  have hD'kS (k : ℕ) : D' ^ k * S = (ζ ^ k) • (S * D' ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hD'S, ← Algebra.smul_def, Algebra.mul_smul_comm, ← mul_assoc, ih,
        Algebra.smul_mul_assoc, smul_smul, pow_succ', mul_assoc]
  let P (k : ℕ) : Polynomial F :=
    ∏ j ∈ Finset.range k, (1 - Polynomial.C (ζ ^ j) * Polynomial.X)
  let ev : Polynomial F →ₐ[F] Module.End F (Fin m → F) := Polynomial.aeval S
  let MY : Module.End F (Fin m → F) := (1 - S) * D'
  have hMY_pow (k : ℕ) : MY ^ k = ev (P k) * D' ^ k := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have hev_step : ev (P (k + 1)) = ev (P k) * (1 - (ζ ^ k) • S) := by
        simp [P, Finset.prod_range_succ, ev, Algebra.smul_def]
      calc MY ^ (k + 1) = (ev (P k) * D' ^ k) * ((1 - S) * D') := by rw [pow_succ, ih]
        _ = ev (P k) * ((D' ^ k - D' ^ k * S) * D') := by
          simp only [sub_mul, one_mul, mul_sub, mul_assoc]
        _ = ev (P k) * ((1 - (ζ ^ k) • S) * (D' ^ k * D')) := by
          rw [hD'kS k]; simp only [sub_mul, one_mul, Algebra.smul_mul_assoc, mul_assoc]
        _ = ev (P (k + 1)) * D' ^ (k + 1) := by rw [hev_step, pow_succ, mul_assoc]
  have hX : S ^ m = algebraMap F (Module.End F (Fin m → F)) (a : F) :=
    cyclicShiftEndo_pow_self' hm (a : F)
  have hY : MY ^ m = algebraMap F (Module.End F (Fin m → F)) (b : F) := by
    have hpoly : P m = 1 - Polynomial.X ^ m := by
      classical
      have hζp : IsPrimitiveRoot (Polynomial.C ζ : Polynomial F) m :=
        hζ.map_of_injective Polynomial.C_injective
      have hfac := IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul (by omega : 0 < m) hζp
        (x := (1 : Polynomial F)) (y := Polynomial.X)
      rw [one_pow] at hfac
      let img : Finset (Polynomial F) := (Finset.range m).image (fun j ↦ Polynomial.C (ζ ^ j))
      have hsub : img ⊆ Polynomial.nthRootsFinset m (1 : Polynomial F) := by
        intro ω hω; rcases Finset.mem_image.mp hω with ⟨j, _, rfl⟩
        rw [Polynomial.mem_nthRootsFinset (by omega), ← map_pow, ← pow_mul, mul_comm j m,
          pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have hinj : Set.InjOn (fun j : ℕ ↦ (Polynomial.C (ζ ^ j) : Polynomial F))
          (Finset.range m : Set ℕ) := fun i hi j hj hij ↦
        hζ.injOn_pow hi hj (Polynomial.C_injective hij)
      have hcard : (Polynomial.nthRootsFinset m (1 : Polynomial F)).card ≤ img.card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        exact hζp.card_nthRootsFinset.le
      rw [hfac, show Polynomial.nthRootsFinset m (1 : Polynomial F) = img from
        (Finset.eq_of_subset_of_card_le hsub hcard).symm, Finset.prod_image hinj]
    rw [hMY_pow m, hD'_pow, mul_one, hpoly, map_sub, map_one, map_pow, Polynomial.aeval_X, hX,
      ← map_one (algebraMap F (Module.End F (Fin m → F))), ← map_sub,
      sub_eq_iff_eq_add'.mpr hab.symm]
  have hcomm : MY * S = algebraMap F (Module.End F (Fin m → F)) ζ * (S * MY) := by
    calc MY * S = (1 - S) * (D' * S) := by dsimp only [MY]; rw [mul_assoc]
      _ = (1 - S) * (algebraMap F (Module.End F (Fin m → F)) ζ * (S * D')) := by rw [hD'S]
      _ = algebraMap F (Module.End F (Fin m → F)) ζ * (S * ((1 - S) * D')) := by
        rw [← Algebra.smul_def, Algebra.mul_smul_comm, Algebra.smul_def]
        congr 1; simp only [sub_mul, one_mul, mul_sub]
  let f : CyclicSymbolAlgebra m a b ζ →ₐ[F] Matrix (Fin m) (Fin m) F :=
    (algEquivMatrix (Pi.basisFun F (Fin m))).toAlgHom.comp (cyclicLift S MY hX hY hcomm)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have := isSimpleRing hm hunit a b hζ; have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  have hinj : Function.Injective f.toLinearMap := f.toRingHom.injective
  have hdim : Module.finrank F (CyclicSymbolAlgebra m a b ζ) =
      Module.finrank F (Matrix (Fin m) (Fin m) F) := by
    rw [finrank_eq hm hunit a b hζ, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, sq]
  exact ⟨AlgEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩⟩

end SymmetriesAndSplitting

/-! ### 2. Degree, Schur index, prime-degree dichotomy, and degree-$4$ counterexample -/

section PrimeDichotomy

variable {F : Type u} [Field F]

/-- The central simple degree of $(a, b)_\zeta$ over $F$ is $m$. -/
@[grind =]
theorem deg_cyclicSymbolAlgebra {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    TauCeti.Algebra.deg F (CyclicSymbolAlgebra m a b ζ) = m :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq (finrank_eq hm hunit a b hζ)

/-- $(a, b)_\zeta$ is split over $F$ iff $(a, b)_\zeta \simeq_F M_m(F)$. -/
theorem isSplittingField_self_iff_algEquiv_matrix {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    TauCeti.Algebra.IsSplittingField F (CyclicSymbolAlgebra m a b ζ) F ↔
      Nonempty (CyclicSymbolAlgebra m a b ζ ≃ₐ[F] Matrix (Fin m) (Fin m) F) := by
  rw [TauCeti.Algebra.isSplittingField_iff_deg, deg_cyclicSymbolAlgebra hm hunit a b hζ]
  exact ⟨fun ⟨e⟩ ↦ ⟨(Algebra.TensorProduct.lid F _).symm.trans e⟩,
    fun ⟨e⟩ ↦ ⟨(Algebra.TensorProduct.lid F _).trans e⟩⟩

/-- $[(a, b)_\zeta] = 1$ in $\mathrm{Br}(F)$ iff $(a, b)_\zeta$ is split over $F$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_isSplittingField (m : ℕ) (a b : Fˣ) (ζ : F)
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)) = 1 ↔
      TauCeti.Algebra.IsSplittingField F (CyclicSymbolAlgebra m a b ζ) F :=
  TauCeti.BrauerGroup.mk_eq_one_iff_isSplittingField F (CyclicSymbolAlgebra m a b ζ)

/-- $[(a, b)_\zeta] = 1$ in $\mathrm{Br}(F)$ iff $(a, b)_\zeta \simeq_F M_m(F)$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_nonempty_algEquiv_matrix {m : ℕ}
    (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)) = 1 ↔
      Nonempty (CyclicSymbolAlgebra m a b ζ ≃ₐ[F] Matrix (Fin m) (Fin m) F) :=
  (brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_isSplittingField m a b ζ).trans
    (isSplittingField_self_iff_algEquiv_matrix hm hunit a b hζ)

/-- **Steinberg relation for cyclic symbol algebras**: if $(a : F) + (b : F) = 1$, then
$[(a, b)_\zeta] = 1$ in $\mathrm{Br}(F)$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_eq_one_of_add_eq_one {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (m : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ m) {a b : Fˣ}
    (hab : (a : F) + (b : F) = 1)
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)) = 1 :=
  (brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_nonempty_algEquiv_matrix hm hunit a b hζ).2
    (nonempty_algEquiv_matrix_of_add_eq_one hm hunit hζ hab)

/-- The Schur index of $(a, b)_\zeta$ divides $m$. -/
theorem index_cyclicSymbolAlgebra_dvd {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    [FiniteDimensional F (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.Algebra.index F (CyclicSymbolAlgebra m a b ζ) ∣ m :=
  (TauCeti.Algebra.index_dvd_deg F _).trans (deg_cyclicSymbolAlgebra hm hunit a b hζ).dvd

/-- **Prime-degree split-or-division dichotomy**: if $p$ is prime and invertible in $F$ and
$\zeta \in \mu_p(F)$ is primitive, then $(a, b)_\zeta$ is either split over $F$ or a division
ring. -/
theorem isSplittingField_or_forall_isUnit_cyclicSymbolAlgebra {p : ℕ} (hp : Nat.Prime p)
    (hunit : IsUnit (p : F)) (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    TauCeti.Algebra.IsSplittingField F (CyclicSymbolAlgebra p a b ζ) F ∨
      ∀ z : CyclicSymbolAlgebra p a b ζ, z ≠ 0 → IsUnit z := by
  have hm : 1 ≤ p := hp.one_lt.le; have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  have := isCentral hm hunit a b hζ; have := isSimpleRing hm hunit a b hζ
  rcases hp.eq_one_or_self_of_dvd _ (index_cyclicSymbolAlgebra_dvd hm hunit a b hζ) with h1 | hp'
  · exact Or.inl ((TauCeti.Algebra.isSplittingField_self_iff_index_eq_one F _).2 h1)
  · exact Or.inr ((PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg F _).2
      (hp'.trans (deg_cyclicSymbolAlgebra hm hunit a b hζ).symm))

/-- **Prime-degree dichotomy (matrix form)**: either $(a, b)_\zeta \simeq_F M_p(F)$ or every
nonzero element of $(a, b)_\zeta$ is a unit. -/
theorem nonempty_algEquiv_matrix_or_forall_isUnit_cyclicSymbolAlgebra {p : ℕ} (hp : Nat.Prime p)
    (hunit : IsUnit (p : F)) (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    Nonempty (CyclicSymbolAlgebra p a b ζ ≃ₐ[F] Matrix (Fin p) (Fin p) F) ∨
      ∀ z : CyclicSymbolAlgebra p a b ζ, z ≠ 0 → IsUnit z :=
  (isSplittingField_or_forall_isUnit_cyclicSymbolAlgebra hp hunit a b hζ).imp_left
    (isSplittingField_self_iff_algEquiv_matrix hp.one_lt.le hunit a b hζ).1

/-- For prime degree $p$, $[(a, b)_\zeta] \ne 1$ in $\mathrm{Br}(F)$ iff $(a, b)_\zeta$ is a
division ring. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_ne_one_iff_forall_isUnit {p : ℕ} (hp : Nat.Prime p)
    (hunit : IsUnit (p : F)) (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ p)
    [FiniteDimensional F (CyclicSymbolAlgebra p a b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra p a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra p a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra p a b ζ)) ≠ 1 ↔
      ∀ z : CyclicSymbolAlgebra p a b ζ, z ≠ 0 → IsUnit z := by
  have hm : 1 ≤ p := hp.one_lt.le
  rw [ne_eq, brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_isSplittingField p a b ζ,
    TauCeti.Algebra.isSplittingField_self_iff_index_eq_one,
    PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg F (CyclicSymbolAlgebra p a b ζ),
    deg_cyclicSymbolAlgebra hm hunit a b hζ]
  exact ⟨fun hne ↦ (hp.eq_one_or_self_of_dvd _ (index_cyclicSymbolAlgebra_dvd hm hunit a b hζ)
    ).resolve_left hne, fun heq h1 ↦ hp.ne_one (heq.symm.trans h1)⟩

/-- For $m \ge 2$, $(a, b)_\zeta$ cannot be both split over $F$ and a division ring. -/
theorem not_isSplittingField_and_forall_isUnit_cyclicSymbolAlgebra {m : ℕ} (hm2 : 2 ≤ m)
    (hunit : IsUnit (m : F)) (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    ¬ (TauCeti.Algebra.IsSplittingField F (CyclicSymbolAlgebra m a b ζ) F ∧
        ∀ z : CyclicSymbolAlgebra m a b ζ, z ≠ 0 → IsUnit z) := by
  have hm : 1 ≤ m := by omega
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  have := isCentral hm hunit a b hζ; have := isSimpleRing hm hunit a b hζ
  rintro ⟨hsplit, hdiv⟩
  have h1 := (TauCeti.Algebra.isSplittingField_self_iff_index_eq_one F _).1 hsplit
  rw [PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg F (CyclicSymbolAlgebra m a b ζ),
    deg_cyclicSymbolAlgebra hm hunit a b hζ] at hdiv; omega

/-- Degree-$4$ square-slot isomorphism $(a^2, b)_\zeta \simeq_F M_2(\mathbb{H}[F, a, b])$ for any
primitive $4$-th root of unity $\zeta \in F$. -/
noncomputable def cyclicFourSqAlgEquivMatrixQuaternion (hunit : IsUnit ((4 : ℕ) : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ 4) (a b : Fˣ) :
    CyclicSymbolAlgebra 4 (a ^ 2) b ζ ≃ₐ[F] Matrix (Fin 2) (Fin 2) ℍ[F, (a : F), (b : F)] :=
  have hζ2 : ζ ^ 2 = -1 := by
    have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ.pow_eq_one
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) (mt (hζ.pow_eq_one_iff_dvd 2).mp (by decide))
    · exact eq_neg_of_add_eq_zero_left h1
  let I : ℍ[F, (a : F), (b : F)] := ⟨0, 1, 0, 0⟩
  let J : ℍ[F, (a : F), (b : F)] := ⟨0, 0, 1, 0⟩
  let Xmat : Matrix (Fin 2) (Fin 2) ℍ[F, (a : F), (b : F)] :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => I | 1, 1 => ζ • I | _, _ => 0
  let Ymat : Matrix (Fin 2) (Fin 2) ℍ[F, (a : F), (b : F)] :=
    Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => J | _, _ => 0
  have hX4 : Xmat ^ 4 = algebraMap F _ ((a ^ 2 : Fˣ) : F) := by
    have hX2 : Xmat * Xmat = Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then algebraMap F _ (a : F) else algebraMap F _ (-(a : F)) := by
      ext i j <;> (fin_cases i <;> fin_cases j) <;>
        simp [Xmat, I, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one]
      linear_combination (a : F) * hζ2
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two, hX2]
    ext i j <;> (fin_cases i <;> fin_cases j) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, sq]
  have hY4 : Ymat ^ 4 = algebraMap F _ (b : F) := by
    have hY2 : Ymat * Ymat = Matrix.diagonal fun _ : Fin 2 ↦ J := by
      ext i j <;> (fin_cases i <;> fin_cases j) <;> simp [Ymat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two, hY2]
    ext i j <;> (fin_cases i <;> fin_cases j) <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one]
  have hcomm : Ymat * Xmat = algebraMap F _ ζ * (Xmat * Ymat) := by
    ext i j <;> (fin_cases i <;> fin_cases j) <;>
      simp [Xmat, Ymat, I, J, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one]
    linear_combination -hζ2
  let f : CyclicSymbolAlgebra 4 (a ^ 2) b ζ →ₐ[F]
      Matrix (Fin 2) (Fin 2) ℍ[F, (a : F), (b : F)] := cyclicLift Xmat Ymat hX4 hY4 hcomm
  have := isSimpleRing (by decide : 1 ≤ 4) hunit (a ^ 2) b hζ
  have := finiteDimensional_of_isPrimitiveRoot (by decide : 1 ≤ 4) hunit (a ^ 2) b hζ
  have hinj : Function.Injective f.toLinearMap := f.toRingHom.injective
  have hdim : Module.finrank F (CyclicSymbolAlgebra 4 (a ^ 2) b ζ) =
      Module.finrank F (Matrix (Fin 2) (Fin 2) ℍ[F, (a : F), (b : F)]) := by
    rw [finrank_eq (by decide : 1 ≤ 4) hunit (a ^ 2) b hζ, Module.finrank_matrix,
      Fintype.card_fin, _root_.QuaternionAlgebra.finrank_eq_four]; norm_num
  AlgEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Over any field with $2$ invertible and primitive $4$-th root $\zeta$,
$[(a^2, b)_\zeta] = [(a, b)]_{\mathrm{quat}}$ in $\mathrm{Br}(F)$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_four_sq_eq_quaternionClass [Invertible (2 : F)]
    (hunit : IsUnit ((4 : ℕ) : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ 4) (a b : Fˣ)
    [FiniteDimensional F (CyclicSymbolAlgebra 4 (a ^ 2) b ζ)]
    [Algebra.IsCentral F (CyclicSymbolAlgebra 4 (a ^ 2) b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra 4 (a ^ 2) b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of F (CyclicSymbolAlgebra 4 (a ^ 2) b ζ)) =
      TauCeti.BrauerGroup.quaternionClass a b := by
  rw [TauCeti.BrauerGroup.quaternionClass_def]
  exact (TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
    (A := TauCeti.CSA.of F (CyclicSymbolAlgebra 4 (a ^ 2) b ζ))
    (B := TauCeti.CSA.matrix (TauCeti.CSA.of F ℍ[F, (a : F), (b : F)]) 2)
    (cyclicFourSqAlgEquivMatrixQuaternion hunit hζ a b)).trans (TauCeti.BrauerGroup.mk_matrix _ 2)

private lemma exists_three_mul_gaussianInt {u : GaussianInt} (h1 : u.re % 3 = 0)
    (h2 : u.im % 3 = 0) : ∃ u₁, u = 3 * u₁ := by
  obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero h1; obtain ⟨i, hi⟩ := Int.dvd_of_emod_eq_zero h2
  exact ⟨⟨r, i⟩, by ext <;> simp [hr, hi]⟩

private lemma no_gaussianInt_three_mul_sq_eq (n : ℕ) :
    ∀ (d u v : GaussianInt), d ≠ 0 → d.norm.natAbs = n →
      (3 : GaussianInt) * d ^ 2 ≠ u ^ 2 - (⟨1, 1⟩ : GaussianInt) * v ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d u v hd0 hn heq
    have hm3 (z : ℤ) : 0 ≤ z % 3 ∧ z % 3 < 3 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hsq (z : ℤ) : z ^ 2 % 3 = (z % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
    have hmod_sq (x y : ℤ) : (x + 3 * y) ^ 2 % 3 = x ^ 2 % 3 := by
      rw [show (x + 3 * y) ^ 2 = x ^ 2 + 3 * (2 * x * y + 3 * y ^ 2) by ring,
        Int.add_mul_emod_self_left]
    have h3 : (3 : GaussianInt) = ⟨3, 0⟩ := rfl
    have hu : u ^ 2 = (⟨1, 1⟩ : GaussianInt) * v ^ 2 + (3 : GaussianInt) * d ^ 2 := by
      linear_combination -heq
    have hnorm_congr : ((u.re ^ 2 + u.im ^ 2) ^ 2) % 3 = (2 * (v.re ^ 2 + v.im ^ 2) ^ 2) % 3 := by
      have hre : (u ^ 2).re = ((⟨1, 1⟩ : GaussianInt) * v ^ 2).re + 3 * (d ^ 2).re := by
        rw [hu, Zsqrtd.re_add, h3, Zsqrtd.re_mul]; simp
      have him : (u ^ 2).im = ((⟨1, 1⟩ : GaussianInt) * v ^ 2).im + 3 * (d ^ 2).im := by
        rw [hu, Zsqrtd.im_add, h3, Zsqrtd.im_mul]; simp
      have hmod : ((u ^ 2).re ^ 2 + (u ^ 2).im ^ 2) % 3 =
          (((⟨1, 1⟩ : GaussianInt) * v ^ 2).re ^ 2 +
            ((⟨1, 1⟩ : GaussianInt) * v ^ 2).im ^ 2) % 3 := by
        rw [Int.add_emod, hre, him, hmod_sq, hmod_sq, ← Int.add_emod]
      have h1 : (u ^ 2).re ^ 2 + (u ^ 2).im ^ 2 = (u.re ^ 2 + u.im ^ 2) ^ 2 := by
        simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      have h2 : ((⟨1, 1⟩ : GaussianInt) * v ^ 2).re ^ 2 +
          ((⟨1, 1⟩ : GaussianInt) * v ^ 2).im ^ 2 = 2 * (v.re ^ 2 + v.im ^ 2) ^ 2 := by
        rw [Zsqrtd.re_mul, Zsqrtd.im_mul]; simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      rwa [h1, h2] at hmod
    have hnu_nv : (u.re ^ 2 + u.im ^ 2) % 3 = 0 ∧ (v.re ^ 2 + v.im ^ 2) % 3 = 0 := by
      set A := u.re ^ 2 + u.im ^ 2; set B := v.re ^ 2 + v.im ^ 2
      have hAB : (A % 3) ^ 2 % 3 = (2 * (B % 3) ^ 2) % 3 := by
        rw [← hsq A, Int.mul_emod, ← hsq B, ← Int.mul_emod]; exact hnorm_congr
      obtain ⟨_, _⟩ := hm3 A; obtain ⟨_, _⟩ := hm3 B
      interval_cases A % 3 <;> interval_cases B % 3 <;> omega
    have h3_of_norm (w : GaussianInt) (hw : (w.re ^ 2 + w.im ^ 2) % 3 = 0) :
        ∃ w₁, w = 3 * w₁ := by
      obtain ⟨_, _⟩ := hm3 w.re; obtain ⟨_, _⟩ := hm3 w.im
      have hxy : ((w.re % 3) ^ 2 + (w.im % 3) ^ 2) % 3 = 0 := by
        rw [Int.add_emod, ← hsq, ← hsq, ← Int.add_emod, hw]
      have h0 : w.re % 3 = 0 ∧ w.im % 3 = 0 := by
        interval_cases w.re % 3 <;> interval_cases w.im % 3 <;> omega
      exact exists_three_mul_gaussianInt h0.1 h0.2
    obtain ⟨u₁, hu_eq⟩ := h3_of_norm u hnu_nv.1
    obtain ⟨v₁, hv_eq⟩ := h3_of_norm v hnu_nv.2
    have hd_sq : d ^ 2 = (3 : GaussianInt) * (u₁ ^ 2 - (⟨1, 1⟩ : GaussianInt) * v₁ ^ 2) :=
      mul_left_cancel₀ (by decide : (3 : GaussianInt) ≠ 0) <| by
        rw [show (3 : GaussianInt) * d ^ 2 = (3 * u₁) ^ 2 - (⟨1, 1⟩ : GaussianInt) * (3 * v₁) ^ 2
          by rw [← hu_eq, ← hv_eq, heq]]; ring
    have hd_mod : (d.re ^ 2 - d.im ^ 2) % 3 = 0 ∧ (2 * d.re * d.im) % 3 = 0 := by
      have hd_sq' := hd_sq; rw [h3] at hd_sq'
      have hre := congrArg Zsqrtd.re hd_sq'; have him := congrArg Zsqrtd.im hd_sq'
      simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, mul_zero, zero_mul, add_zero, neg_mul,
        one_mul] at hre him
      refine ⟨?_, ?_⟩
      · rw [show d.re ^ 2 - d.im ^ 2 = d.re * d.re + -(d.im * d.im) by ring, hre]
        exact Int.mul_emod_right 3 _
      · rw [show 2 * d.re * d.im = d.re * d.im + d.im * d.re by ring, him]
        exact Int.mul_emod_right 3 _
    obtain ⟨d₁, hd_eq⟩ : ∃ d₁, d = 3 * d₁ := by
      obtain ⟨_, _⟩ := hm3 d.re; obtain ⟨_, _⟩ := hm3 d.im
      have h1' : ((d.re % 3) ^ 2 - (d.im % 3) ^ 2) % 3 = 0 := by
        rw [Int.sub_emod, ← hsq, ← hsq, ← Int.sub_emod, hd_mod.1]
      have h2' : (2 * (d.re % 3) * (d.im % 3)) % 3 = 0 := by
        simpa [Int.mul_emod, mul_assoc] using hd_mod.2
      have h0 : d.re % 3 = 0 ∧ d.im % 3 = 0 := by
        interval_cases d.re % 3 <;> interval_cases d.im % 3 <;> omega
      exact exists_three_mul_gaussianInt h0.1 h0.2
    have hd₁0 : d₁ ≠ 0 := fun h ↦ hd0 (by rw [hd_eq, h, mul_zero])
    have heq₁ : (3 : GaussianInt) * d₁ ^ 2 = u₁ ^ 2 - (⟨1, 1⟩ : GaussianInt) * v₁ ^ 2 :=
      mul_left_cancel₀ (by decide : (3 : GaussianInt) ≠ 0) <| by
        calc (3 : GaussianInt) * ((3 : GaussianInt) * d₁ ^ 2) = d ^ 2 := by rw [hd_eq]; ring
          _ = (3 : GaussianInt) * (u₁ ^ 2 - (⟨1, 1⟩ : GaussianInt) * v₁ ^ 2) := hd_sq
    have hd_norm_pos : 0 < d₁.norm := by
      rw [Zsqrtd.norm_def]
      rcases (show d₁.re ≠ 0 ∨ d₁.im ≠ 0 by
        by_contra! hall; exact hd₁0 (by ext <;> simp [hall.1, hall.2])) with hr | hi
      · nlinarith [mul_self_pos.mpr hr, mul_self_nonneg d₁.im]
      · nlinarith [mul_self_nonneg d₁.re, mul_self_pos.mpr hi]
    have hnorm_lt : d₁.norm.natAbs < n := by
      have h9 : d.norm = 9 * d₁.norm := by rw [hd_eq, Zsqrtd.norm_mul]; simp [Zsqrtd.norm_def]
      rw [← hn, h9]; omega
    exact ih d₁.norm.natAbs hnorm_lt d₁ u₁ v₁ hd₁0 rfl heq₁

/-- **Concrete degree-$4$ composite counterexample over $\mathbb{Q}(i)$**: over
$K = \mathrm{Frac}(\mathbb{Z}[i])$, with $\zeta = i$, $a_0 = 1 + i$, and $b = 3$, the degree-$4$
symbol algebra $((1+i)^2, 3)_i$ is neither split over $K$ nor a division ring. -/
theorem not_isSplittingField_and_not_forall_isUnit_cyclicSymbolAlgebra_four_gaussianRat :
    let K := FractionRing GaussianInt
    let ι := algebraMap GaussianInt K
    let hinj : Function.Injective ι := IsFractionRing.injective GaussianInt K
    let a₀ : Kˣ := Units.mk0 (ι ⟨1, 1⟩) ((map_ne_zero_iff ι hinj).2 (by decide))
    let b : Kˣ := Units.mk0 (ι 3) ((map_ne_zero_iff ι hinj).2 (by decide))
    let ζ : K := ι ⟨0, 1⟩
    IsUnit ((4 : ℕ) : K) ∧ IsPrimitiveRoot ζ 4 ∧
      ¬ TauCeti.Algebra.IsSplittingField K (CyclicSymbolAlgebra 4 (a₀ ^ 2) b ζ) K ∧
        ¬ (∀ z : CyclicSymbolAlgebra 4 (a₀ ^ 2) b ζ, z ≠ 0 → IsUnit z) := by
  intro K ι hinj a₀ b ζ
  have hunit : IsUnit ((4 : ℕ) : K) := by
    rw [show ((4 : ℕ) : K) = ι (4 : GaussianInt) from (map_ofNat ι 4).symm]
    exact ((map_ne_zero_iff ι hinj).2 (by decide)).isUnit
  have hζ : IsPrimitiveRoot ζ 4 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 by decide, map_one], ?_⟩
    intro l hl
    have hl' : (⟨0, 1⟩ : GaussianInt) ^ l = 1 := hinj (by simpa [ζ] using hl)
    have h4l : (⟨0, 1⟩ : GaussianInt) ^ (l % 4) = 1 := by
      calc (⟨0, 1⟩ : GaussianInt) ^ (l % 4)
          = (⟨0, 1⟩ : GaussianInt) ^ (l % 4) * ((⟨0, 1⟩ : GaussianInt) ^ 4) ^ (l / 4) := by
            rw [show (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 by decide, one_pow, mul_one]
        _ = (⟨0, 1⟩ : GaussianInt) ^ l := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ = 1 := hl'
    have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
    interval_cases h : l % 4 <;> simp_all only [Nat.dvd_iff_mod_eq_zero]
    all_goals exact absurd h4l (by decide)
  have : Invertible (2 : K) := IsUnit.invertible <| by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, Nat.cast_mul] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  refine ⟨hunit, hζ, fun hsplit ↦ ?_, fun hdiv ↦ ?_⟩
  · have := finiteDimensional_of_isPrimitiveRoot (by decide : 1 ≤ 4) hunit (a₀ ^ 2) b hζ
    have := isCentral (by decide : 1 ≤ 4) hunit (a₀ ^ 2) b hζ
    have := isSimpleRing (by decide : 1 ≤ 4) hunit (a₀ ^ 2) b hζ
    have hbr := (brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_isSplittingField 4 (a₀ ^ 2) b ζ).2
      hsplit
    rw [brauerGroup_mk_cyclicSymbolAlgebra_four_sq_eq_quaternionClass hunit hζ a₀ b,
      TauCeti.BrauerGroup.quaternionClass_eq_one_iff_exists_eq_sq_sub_mul_sq] at hbr
    obtain ⟨x, y, hxy⟩ := hbr
    obtain ⟨xu, xd, hxd, hxq⟩ := IsFractionRing.div_surjective (A := GaussianInt) x
    obtain ⟨yu, yd, hyd, hyq⟩ := IsFractionRing.div_surjective (A := GaussianInt) y
    let d : GaussianInt := xd * yd
    have hd0 : d ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hxd) (nonZeroDivisors.ne_zero hyd)
    have hxd0 : ι xd ≠ 0 := (map_ne_zero_iff ι hinj).2 (nonZeroDivisors.ne_zero hxd)
    have hyd0 : ι yd ≠ 0 := (map_ne_zero_iff ι hinj).2 (nonZeroDivisors.ne_zero hyd)
    have hKeq : ι ((3 : GaussianInt) * d ^ 2) =
        ι ((xu * yd) ^ 2 - (⟨1, 1⟩ : GaussianInt) * (yu * xd) ^ 2) := by
      simp only [map_mul, map_sub, map_pow, d]; rw [← hxq, ← hyq] at hxy
      have hxy' : ι 3 = (ι xu / ι xd) ^ 2 - ι ⟨1, 1⟩ * (ι yu / ι yd) ^ 2 := by
        simpa [a₀, b] using hxy
      rw [hxy']; field_simp [hxd0, hyd0]
    exact no_gaussianInt_three_mul_sq_eq d.norm.natAbs d (xu * yd) (yu * xd) hd0 rfl (hinj hKeq)
  · let e := cyclicFourSqAlgEquivMatrixQuaternion hunit hζ a₀ b
    let m0 : Matrix (Fin 2) (Fin 2) ℍ[K, (a₀ : K), (b : K)] := Matrix.single 0 0 1
    let m1 : Matrix (Fin 2) (Fin 2) ℍ[K, (a₀ : K), (b : K)] := Matrix.single 1 1 1
    have hm0_ne : m0 ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[K, (a₀ : K), (b : K)] ↦ M 0 0) h
      simp [m0] at h0
    have hm0_mul : m0 * m1 = 0 := by
      ext i j <;> (fin_cases i <;> fin_cases j) <;>
        simp [m0, m1, Matrix.mul_apply, Fin.sum_univ_two]
    have hu : IsUnit (e (e.symm m0)) :=
      (hdiv (e.symm m0) (by simp [hm0_ne])).map e.toAlgHom.toMonoidHom
    rw [e.apply_symm_apply] at hu
    have h1 : m1 = 0 := by
      simpa [← mul_assoc] using congrArg
        (fun M : Matrix (Fin 2) (Fin 2) ℍ[K, (a₀ : K), (b : K)] ↦
          ((hu.unit⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℍ[K, (a₀ : K), (b : K)]) * M) hm0_mul
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[K, (a₀ : K), (b : K)] ↦ M 1 1) h1
    simp [m1] at h0

/-- **Failure of the split-or-division dichotomy in composite degree $m = 4$**: there exist a
field $K$ with $4$ invertible, a primitive $4$-th root of unity $\zeta \in K$, and units
$a, b \in K^\times$ such that $(a, b)_\zeta$ is neither split over $K$ nor a division ring. -/
theorem exists_not_isSplittingField_and_not_forall_isUnit_cyclicSymbolAlgebra_four :
    ∃ (K : Type) (_ : Field K) (_ : IsUnit ((4 : ℕ) : K)) (a b : Kˣ) (ζ : K)
      (_ : IsPrimitiveRoot ζ 4),
      ¬ TauCeti.Algebra.IsSplittingField K (CyclicSymbolAlgebra 4 a b ζ) K ∧
        ¬ (∀ z : CyclicSymbolAlgebra 4 a b ζ, z ≠ 0 → IsUnit z) := by
  let K := FractionRing GaussianInt; let ι := algebraMap GaussianInt K
  have hinj : Function.Injective ι := IsFractionRing.injective GaussianInt K
  let a₀ : Kˣ := Units.mk0 (ι ⟨1, 1⟩) ((map_ne_zero_iff ι hinj).2 (by decide))
  let b : Kˣ := Units.mk0 (ι 3) ((map_ne_zero_iff ι hinj).2 (by decide))
  obtain ⟨hunit, hζ, hnsplit, hndiv⟩ :=
    not_isSplittingField_and_not_forall_isUnit_cyclicSymbolAlgebra_four_gaussianRat
  exact ⟨K, inferInstance, hunit, a₀ ^ 2, b, ι ⟨0, 1⟩, hζ, hnsplit, hndiv⟩

end PrimeDichotomy

/-! ### 3. Cohomological Brauer--Kummer bridge -/

section BrauerKummerBridge

open TauCeti.ClassFieldTheory
open scoped IntermediateField

variable {K : Type} [Field K]

private noncomputable def cyclicExp {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (σ : G) : ℕ := by
  classical exact (Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg σ))).choose

private lemma cyclicExp_lt {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (σ : G) : cyclicExp g hg σ < orderOf g := by
  classical exact Finset.mem_range.1 <|
    (Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg σ))).choose_spec.1

private lemma pow_cyclicExp {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (σ : G) : g ^ cyclicExp g hg σ = σ := by
  classical exact (Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg σ))).choose_spec.2

private lemma cyclicExp_pow {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) {i : ℕ} (hi : i < orderOf g) : cyclicExp g hg (g ^ i) = i :=
  pow_injOn_Iio_orderOf (cyclicExp_lt g hg (g ^ i)) hi (pow_cyclicExp g hg (g ^ i))

private lemma cyclicExp_mul {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (σ τ : G) :
    cyclicExp g hg (σ * τ) = (cyclicExp g hg σ + cyclicExp g hg τ) % orderOf g := by
  refine pow_injOn_Iio_orderOf (cyclicExp_lt g hg (σ * τ)) (Nat.mod_lt _ (orderOf_pos g)) ?_
  dsimp only; rw [pow_cyclicExp, pow_mod_orderOf, pow_add, pow_cyclicExp, pow_cyclicExp]

private lemma kummerBrauerClass_antisymm {m : ℕ} [NeZero m] {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) : kummerBrauerClass ζ hζ a b = -kummerBrauerClass ζ hζ b a := by
  rw [kummerBrauerClass_def, kummerBrauerClass_def, (kummerCupPairing ζ hζ).cup_gradedComm 1 1,
    kummerCupPairing_flip]; simp

private noncomputable def cyclicSplitUnitS {L : Type} [Field L] [Algebra K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) (s : Lˣ) (hs : (s : L) ^ m = algebraMap K L (a : K)) :
    Matrix.GeneralLinearGroup (Fin m) L :=
  Units.map (cyclicSplitOfPowEqAlgEquiv hm hunit b hζ s hs).toMonoidHom
    (Units.map (Algebra.TensorProduct.includeRight :
      CyclicSymbolAlgebra m a b ζ →ₐ[K] L ⊗[K] CyclicSymbolAlgebra m a b ζ).toMonoidHom
      (unitY hm a b ζ))

private lemma cyclicSplitUnitS_val {L : Type} [Field L] [Algebra K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) (s : Lˣ) (hs : (s : L) ^ m = algebraMap K L (a : K)) :
    (cyclicSplitUnitS hm hunit hζ a b s hs : Matrix (Fin m) (Fin m) L) =
      cyclicSplitOfPowEqAlgEquiv hm hunit b hζ s hs (1 ⊗ₜ[K] genY m a b ζ) := by
  simp [cyclicSplitUnitS, Algebra.TensorProduct.includeRight_apply, val_unitY]

private lemma cyclicSplitUnitS_pow {L : Type} [Field L] [Algebra K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) (s : Lˣ) (hs : (s : L) ^ m = algebraMap K L (a : K)) :
    cyclicSplitUnitS hm hunit hζ a b s hs ^ m =
      Matrix.GeneralLinearGroup.scalar (Fin m) (Units.map (algebraMap K L : K →* L) b) := by
  let φ := cyclicSplitOfPowEqAlgEquiv hm hunit b hζ s hs
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, cyclicSplitUnitS_val, ← map_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, genY_pow, Algebra.algebraMap_eq_smul_one (R := K), ← TensorProduct.smul_tmul,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.algebraMap_apply,
    IsScalarTower.algebraMap_apply K L (L ⊗[K] CyclicSymbolAlgebra m a b ζ), φ.commutes]
  ext i j; simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

private lemma algEquivMatrix_piFun_apply {R : Type*} [CommRing R] {m : ℕ}
    (f : Module.End R (Fin m → R)) (i j : Fin m) :
    algEquivMatrix (Pi.basisFun R (Fin m)) f i j = f (Pi.single j 1) i := by
  simp [algEquivMatrix, algEquivMatrix', Pi.basisFun_equivFun]

private lemma cyclicSplitUnitS_map {L : Type} [Field L] [Algebra K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) (s : Lˣ) (hs : (s : L) ^ m = algebraMap K L (a : K)) (σ : L ≃ₐ[K] L) :
    Matrix.GeneralLinearGroup.map (σ : L →+* L) (cyclicSplitUnitS hm hunit hζ a b s hs) =
      cyclicSplitUnitS hm hunit hζ a b s hs := by
  apply Units.ext; ext i j
  have hm0 : 0 < m := by omega
  rw [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, cyclicSplitUnitS_val,
    cyclicSplitOfPowEqAlgEquiv_one_tmul_genY, algEquivMatrix_piFun_apply, cyclicShiftEndo_apply]
  by_cases h1 : i.val + 1 < m
  · simp [h1, Pi.single_apply]
  · simp only [h1, hm0, ↓reduceDIte, Pi.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp [AlgEquiv.commutes]

private lemma cyclicSplit_conj_splittingAut {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) (s : Lˣ) (hs : (s : L) ^ m = algebraMap K L (a : K))
    {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hgs : g (s : L) = algebraMap K L (ζ ^ (m / Module.finrank K L)) * (s : L)) :
    let φ := cyclicSplitOfPowEqAlgEquiv hm hunit b hζ s hs
    let uS := cyclicSplitUnitS hm hunit hζ a b s hs
    let q := m / Module.finrank K L
    let M : (L ≃ₐ[K] L) → Matrix.GeneralLinearGroup (Fin m) L :=
      fun σ ↦ (uS ^ (q * cyclicExp g hg σ))⁻¹
    ∀ σ N, (M σ : Matrix (Fin m) (Fin m) L) * N *
        (((M σ)⁻¹ : Matrix.GeneralLinearGroup (Fin m) L) : Matrix (Fin m) (Fin m) L) =
      TauCeti.splittingAut φ σ N := by
  intro φ uS q M σ N
  let GLm := Matrix.GeneralLinearGroup (Fin m) L
  let D : Matrix (Fin m) (Fin m) L := φ (1 ⊗ₜ[K] genX m a b ζ)
  let S : Matrix (Fin m) (Fin m) L := φ (1 ⊗ₜ[K] genY m a b ζ)
  have huS_val : (uS : Matrix (Fin m) (Fin m) L) = S := cyclicSplitUnitS_val hm hunit hζ a b s hs
  have hS_map : S.map σ = S := by
    ext i j; rw [Matrix.map_apply, ← huS_val]
    simpa [uS, Matrix.GeneralLinearGroup.map_apply] using
      congrArg (fun U : GLm ↦ U.val i j) (cyclicSplitUnitS_map hm hunit hζ a b s hs σ)
  have hD_diag : D = Matrix.diagonal fun r : Fin m ↦ (s : L) * algebraMap K L (ζ ^ r.val) := by
    ext i j
    rw [show D = _ from cyclicSplitOfPowEqAlgEquiv_one_tmul_genX hm hunit b hζ s hs,
      algEquivMatrix_piFun_apply]
    simp only [cyclicDiagEndo_apply, Matrix.diagonal_apply, Pi.single_apply, map_pow]
    split_ifs with hij <;> simp_all
  have hgp_s (i : ℕ) : (g ^ i) (s : L) = algebraMap K L (ζ ^ (q * i)) * (s : L) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hgs, mul_add, mul_one,
        pow_add, map_mul]; ring
  have hD_map (i : ℕ) : D.map (g ^ i) = algebraMap K L (ζ ^ (q * i)) • D := by
    ext r c; rw [Matrix.map_apply, hD_diag, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [map_mul, AlgEquiv.commutes, hgp_s i, smul_eq_mul]; ring
    · simp
  have hSD : S * D = algebraMap K L ζ • (D * S) := by
    rw [← map_mul φ, Algebra.TensorProduct.tmul_mul_tmul, one_mul, genY_mul_genX,
      ← Algebra.smul_def, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul L, map_smul]
    congr 1; dsimp only [D, S]; rw [← map_mul φ, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have huSD_pow (k : ℕ) : ((uS ^ k : GLm) : Matrix (Fin m) (Fin m) L) * D *
      (((uS ^ k)⁻¹ : GLm) : Matrix (Fin m) (Fin m) L) = algebraMap K L (ζ ^ k) • D := by
    induction k with
    | zero => simp
    | succ k ih =>
      have huSD : (uS : Matrix (Fin m) (Fin m) L) * D * ((uS⁻¹ : GLm) : Matrix (Fin m) (Fin m) L) =
          algebraMap K L ζ • D := by
        rw [huS_val, hSD, Algebra.smul_mul_assoc, mul_assoc, ← huS_val, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, mul_one]
      calc (((uS ^ (k + 1) : GLm) : Matrix (Fin m) (Fin m) L) * D *
            (((uS ^ (k + 1))⁻¹ : GLm) : Matrix (Fin m) (Fin m) L))
          = (uS : Matrix (Fin m) (Fin m) L) * (((uS ^ k : GLm) : Matrix (Fin m) (Fin m) L) * D *
              (((uS ^ k)⁻¹ : GLm) : Matrix (Fin m) (Fin m) L)) * (uS⁻¹ : GLm) := by
            rw [pow_succ', _root_.mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [mul_assoc]
        _ = algebraMap K L (ζ ^ (k + 1)) • D := by
          rw [ih, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, huSD, smul_smul,
            ← map_mul, ← pow_succ]
  have huSD_inv_pow (k : ℕ) : (((uS ^ k)⁻¹ : GLm) : Matrix (Fin m) (Fin m) L) * D *
      ((uS ^ k : GLm) : Matrix (Fin m) (Fin m) L) = (algebraMap K L (ζ ^ k))⁻¹ • D := by
    have h1 : (((uS ^ k)⁻¹ : GLm) : Matrix (Fin m) (Fin m) L) * (algebraMap K L (ζ ^ k) • D) *
        ((uS ^ k : GLm) : Matrix (Fin m) (Fin m) L) = D := by
      rw [← huSD_pow k, ← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hne : algebraMap K L (ζ ^ k) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).2 (pow_ne_zero _ (hζ.ne_zero (by omega)))
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h1
    have h2 := congrArg ((algebraMap K L (ζ ^ k))⁻¹ • ·) h1
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  let fL : L ⊗[K] CyclicSymbolAlgebra m a b ζ →ₐ[L] Matrix (Fin m) (Fin m) L :=
    { toFun z := (M σ : Matrix (Fin m) (Fin m) L) * φ z * (((M σ)⁻¹ : GLm) : _)
      map_one' := by rw [map_one, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      map_mul' x y := by
        calc (M σ : Matrix (Fin m) (Fin m) L) * φ (x * y) * (((M σ)⁻¹ : GLm) : _)
            = (M σ : _) * (φ x * ((((M σ)⁻¹ : GLm) : _) * (M σ : _)) * φ y) *
                (((M σ)⁻¹ : GLm) : _) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, map_mul]
          _ = _ := by simp only [mul_assoc]
      map_zero' := by simp, map_add' x y := by simp [mul_add, add_mul]
      commutes' r := by
        rw [φ.commutes, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one] }
  let fR : L ⊗[K] CyclicSymbolAlgebra m a b ζ →ₐ[L] Matrix (Fin m) (Fin m) L :=
    (TauCeti.splittingAut φ σ).toAlgHom.comp φ.toAlgHom
  have hgen_f : fL = fR := by
    apply Algebra.TensorProduct.ext (by ext)
    apply CyclicSymbolAlgebra.algHom_ext
    · change (M σ : Matrix (Fin m) (Fin m) L) * D *
          (((M σ)⁻¹ : GLm) : Matrix (Fin m) (Fin m) L) = TauCeti.splittingAut φ σ D
      have hcon : TauCeti.splittingAut φ σ (D.map σ) = D := by
        rw [TauCeti.splittingAut_map, AlgEquiv.symm_apply_apply]; simp [D]
      rw [← pow_cyclicExp g hg σ, hD_map, map_smul, pow_cyclicExp g hg σ] at hcon
      have hne : algebraMap K L (ζ ^ (q * cyclicExp g hg σ)) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K L).injective).2 (pow_ne_zero _ (hζ.ne_zero (by omega)))
      rw [← one_smul L (TauCeti.splittingAut φ σ D), ← inv_mul_cancel₀ hne, mul_smul, hcon]
      dsimp only [M]; rw [inv_inv]; exact huSD_inv_pow (q * cyclicExp g hg σ)
    · change (M σ : Matrix (Fin m) (Fin m) L) * S *
          (((M σ)⁻¹ : GLm) : Matrix (Fin m) (Fin m) L) = TauCeti.splittingAut φ σ S
      have hcon : TauCeti.splittingAut φ σ (S.map σ) = S := by
        rw [TauCeti.splittingAut_map, AlgEquiv.symm_apply_apply]; simp [S]
      rw [hS_map] at hcon; rw [hcon, ← huS_val]; dsimp only [M]; rw [inv_inv]
      rw [← Units.val_mul, ← Units.val_mul]; congr 1
      rw [mul_assoc, ← pow_succ', pow_succ, ← mul_assoc, inv_mul_cancel, one_mul]
  have hN : (M σ : Matrix (Fin m) (Fin m) L) * φ (φ.symm N) * (((M σ)⁻¹ : GLm) : _) =
      TauCeti.splittingAut φ σ (φ (φ.symm N)) := DFunLike.congr_fun hgen_f (φ.symm N)
  rwa [φ.apply_symm_apply] at hN

private lemma brauerGroupEquivBr_cyclicSymbolAlgebra_eq_kummerBrauerClass_aux
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
    {m : ℕ} [NeZero m] {ζ : K} (hζ : IsPrimitiveRoot ζ m) (a b : Kˣ)
    [FiniteDimensional K (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral K (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)]
    {s : L} (hs : s ^ m = algebraMap K L (a : K)) {g : L ≃ₐ[K] L}
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (hd : Module.finrank K L ∣ m)
    (hgs : g s = algebraMap K L (ζ ^ (m / Module.finrank K L)) * s) (c : TauCeti.TwoCocycle K L)
    (hc : ∀ i j, i < orderOf g → j < orderOf g → c.toFun (g ^ i) (g ^ j) =
      if orderOf g ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
    (hbr : brauerGroupEquivBr K (Additive.ofMul
        (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m a b ζ)))) =
      unitsRepH2Equiv K (c.inflateH2 L)) :
    brauerGroupEquivBr K (Additive.ofMul
      (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m a b ζ)))) =
        kummerBrauerClass ζ hζ a b := by
  have hinfl_eq (σ τ : TauCeti.AbsoluteGaloisGroup K) :
      (c.inflateZ2 L : _ → _) (σ, τ) =
        (TauCeti.embeddedUnitsEquivInvariants K L L.val
          (Additive.ofMul (c.toFun (L.val.restrictNormalHom σ) (L.val.restrictNormalHom τ))) :
          TauCeti.UnitsCoeff K) := by
    apply Additive.toMul.injective; apply Units.ext
    rw [TauCeti.TwoCocycle.coe_inflateZ2]; dsimp only
    rw [TauCeti.TwoCocycle.inflate_toFun, toMul_ofMul, ← IntermediateField.restrictNormalHom_val,
      TauCeti.embeddedUnitsEquivInvariants_apply, toMul_ofMul,
      TauCeti.toMul_coe_embeddedUnitsInvariants]
  obtain ⟨crel, hcrel, hrel_eq⟩ := exists_relBrCocycle_eq K L L.val (c.inflateZ2 L)
    (fun p ↦ c.toFun p.1 p.2) hinfl_eq
  have hH2π : groupCohomology.H2π _ crel = TauCeti.cyclicClass hg (Additive.ofMul b) :=
    TauCeti.H2π_eq_cyclicClass hg crel b fun i j hi hj ↦
      (hcrel (g ^ i, g ^ j)).trans (hc i j hi hj)
  have hrel_infl : unitsRepH2Equiv K
      (TauCeti.ContCohomology.H2pi _ _ (relBrCocycle K L L.val crel)) =
      relBrInfl K L L.val (groupCohomology.H2π _ crel) :=
    (relBrInfl_H2π (K := K) (L := L) (σ := L.val) crel).symm
  rw [hbr, TauCeti.TwoCocycle.inflateH2_def, ← hrel_eq, hrel_infl, hH2π,
    kummerBrauerClass_antisymm hζ a b,
    kummerBrauerClass_eq_neg_relBrInfl_cyclicClass hζ b a hs hg hd hgs L.val, neg_neg]

private lemma cohomologous_cocycleOfSplitting_ofConjugators
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
    {m : ℕ} [NeZero m] {ζ : K} (a b : Kˣ)
    [FiniteDimensional K (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral K (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)]
    (φ : L ⊗[K] CyclicSymbolAlgebra m a b ζ ≃ₐ[L] Matrix (Fin m) (Fin m) L)
    (M : (L ≃ₐ[K] L) → Matrix.GeneralLinearGroup (Fin m) L)
    (hM : ∀ σ N, (M σ : Matrix (Fin m) (Fin m) L) * N *
        (((M σ)⁻¹ : Matrix.GeneralLinearGroup (Fin m) L) : Matrix (Fin m) (Fin m) L) =
      TauCeti.splittingAut φ σ N) :
    brauerGroupEquivBr K (Additive.ofMul
      (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m a b ζ)))) =
        unitsRepH2Equiv K ((TauCeti.TwoCocycle.ofConjugators φ M hM).inflateH2 L) := by
  let c := TauCeti.TwoCocycle.ofConjugators φ M hM
  have hcoh : (TauCeti.cocycleOfSplitting φ).Cohomologous c := by
    have hconj (σ : L ≃ₐ[K] L) (x : Matrix.GeneralLinearGroup (Fin m) L) :
        M σ * x * (M σ)⁻¹ =
          TauCeti.splittingConjugator φ σ * x * (TauCeti.splittingConjugator φ σ)⁻¹ := by
      apply Units.ext; simp only [Units.val_mul]
      rw [hM, Matrix.coe_units_inv, TauCeti.splittingConjugator_mul_mul_inv]
    choose u hu using fun σ ↦
      (Matrix.GeneralLinearGroup.forall_conj_eq_iff_exists_scalar_mul_eq
        (g := M σ) (h := TauCeti.splittingConjugator φ σ)).1 (hconj σ)
    refine TauCeti.TwoCocycle.cohomologous_iff.2 ⟨fun σ ↦ (u σ)⁻¹, fun σ τ ↦ ?_⟩
    have hw : c.toFun σ τ = (TauCeti.cocycleOfSplitting φ).toFun σ τ *
        (Units.map ((σ : L →+* L) : L →* L) (u τ))⁻¹ * u (σ * τ) * (u σ)⁻¹ := by
      rw [TauCeti.TwoCocycle.ofConjugators_toFun_eq_iff, ← hu, ← hu, ← hu,
        ← TauCeti.scalar_cocycleOfSplitting_mul φ σ τ, map_mul (Matrix.GeneralLinearGroup.map _),
        Matrix.GeneralLinearGroup.map_scalar,
        mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin m) (u σ)),
        ← mul_assoc (TauCeti.splittingConjugator φ σ),
        ← Matrix.GeneralLinearGroup.scalar_commute]
      simp only [← mul_assoc, ← map_mul]; congr 3; simp only [mul_assoc, inv_mul_cancel_left]
      rw [mul_comm, mul_assoc, mul_comm (u (σ * τ)), ← mul_assoc, inv_mul_cancel_left]
    rw [hw]; simp [Units.val_inv_eq_inv_val]
  rw [brauerGroupEquivBr_apply, ← TauCeti.BrauerGroup.crossedProductClass_cocycleOfSplitting φ,
    TauCeti.brauerExplicitH2Equiv_crossedProductClass L,
    TauCeti.TwoCocycle.inflateH2_eq_of_cohomologous L hcoh]

/-- **Cohomological Brauer--Kummer bridge**: under `TauCeti.ClassFieldTheory.brauerGroupEquivBr`,
the Brauer class `[(a, b)_\zeta]` equals `TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a b`. -/
theorem brauerGroupEquivBr_cyclicSymbolAlgebra_eq_kummerBrauerClass
    {m : ℕ} [NeZero m] (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m) (a b : Kˣ)
    [FiniteDimensional K (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral K (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    brauerGroupEquivBr K (Additive.ofMul
      (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m a b ζ)))) =
        kummerBrauerClass ζ hζ a b := by
  have hm : 1 ≤ m := NeZero.pos m
  obtain ⟨α, hα⟩ := TauCeti.exists_pow_eq_units_map hunit a
  let L : IntermediateField K (SeparableClosure K) := K⟮(α : SeparableClosure K)⟯
  have hs_mem : (α : SeparableClosure K) ∈ L := IntermediateField.mem_adjoin_simple_self K _
  let s : Lˣ := ⟨⟨(α : SeparableClosure K), hs_mem⟩,
    ⟨((α⁻¹ : (SeparableClosure K)ˣ) : SeparableClosure K), by simpa using L.inv_mem hs_mem⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have hs : s.val ^ m = algebraMap K L (a : K) := L.val.injective <| by
    simpa [s, L.val.commutes] using congrArg Units.val hα
  have hgen : K⟮s.val⟯ = ⊤ := top_unique fun x _ ↦ by
    have hsub : L ≤ (K⟮s.val⟯).map L.val := IntermediateField.adjoin_simple_le_iff.mpr
      ⟨s.val, IntermediateField.mem_adjoin_simple_self K s.val, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsub x.property; exact L.val.injective hyx ▸ hy
  have := TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ hs hgen
  have : FiniteDimensional K L :=
    Polynomial.IsSplittingField.finiteDimensional L (Polynomial.X ^ m - Polynomial.C (a : K))
  have := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hs hgen
  obtain ⟨g, hg, hd, hgs⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ hs hgen
  set d := Module.finrank K L; set q := m / d
  have hqd : q * d = m := Nat.div_mul_cancel hd
  have hord : orderOf g = d :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans (IsGalois.card_aut_eq_finrank K L)
  let uS := cyclicSplitUnitS hm hunit hζ a b s hs
  let M : (L ≃ₐ[K] L) → _ := fun σ ↦ (uS ^ (q * cyclicExp g hg σ))⁻¹
  have hM := cyclicSplit_conj_splittingAut hm hunit hζ a b s hs hg hgs
  refine brauerGroupEquivBr_cyclicSymbolAlgebra_eq_kummerBrauerClass_aux L hζ a b hs hg hd hgs
    (TauCeti.TwoCocycle.ofConjugators _ M hM) (fun i j hi hj ↦ ?_)
    (cohomologous_cocycleOfSplitting_ofConjugators L a b _ M hM)
  rw [TauCeti.TwoCocycle.ofConjugators_toFun_eq_iff]
  simp only [M, cyclicExp_pow g hg hi, cyclicExp_pow g hg hj, cyclicExp_mul g hg, map_inv, map_pow]
  rw [show Matrix.GeneralLinearGroup.map ((g ^ i : L ≃ₐ[K] L) : L →+* L) uS = uS from
    cyclicSplitUnitS_map hm hunit hζ a b s hs (g ^ i)]
  rw [← _root_.mul_inv_rev, ← pow_add, add_comm (q * j) (q * i), ← mul_add]; rw [hord] at hi hj ⊢
  split_ifs with hij
  · have hmod_sub : (i + j) % d = i + j - d :=
      (Nat.mod_eq_sub_mod hij).trans (Nat.mod_eq_of_lt (by omega))
    rw [show q * (i + j) = m + q * ((i + j) % d) by rw [hmod_sub, ← hqd]; zify [hij]; ring,
      pow_add, cyclicSplitUnitS_pow, _root_.mul_inv_rev,
      Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, inv_mul_cancel, mul_one]
  · rw [Nat.mod_eq_of_lt (by omega), map_one, one_mul]

/-- Equivalence between triviality of $[(a, b)_\zeta]$ and vanishing of `kummerBrauerClass`. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_kummerBrauerClass_eq_zero {m : ℕ} [NeZero m]
    (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m) (a b : Kˣ)
    [FiniteDimensional K (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral K (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m a b ζ)) = 1 ↔
      kummerBrauerClass ζ hζ a b = 0 := by
  rw [← ofMul_eq_zero, ← (brauerGroupEquivBr K).map_eq_zero_iff,
    brauerGroupEquivBr_cyclicSymbolAlgebra_eq_kummerBrauerClass hunit hζ a b]

end BrauerKummerBridge

/-! ### 4. Norm-splitting criterion and real/complex witnesses -/

section NormSplittingAndWitnesses

open TauCeti.ClassFieldTheory
open scoped IntermediateField

variable {K : Type} [Field K]

/-- **Albert's norm criterion for cyclic symbol algebras (right radical $L = K(\sqrt[m]{b})$)**:
if $L = K(s)$ with $s^m = b$, then $[(a, b)_\zeta] = 1$ in $\mathrm{Br}(K)$ if and only if
$a \in N_{L/K}(L^\times)$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) {s : L} (hs : s ^ m = algebraMap K L (b : K)) (hgen : K⟮s⟯ = ⊤)
    [FiniteDimensional K (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral K (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m a b ζ)) = 1 ↔
      a ∈ TauCeti.normGroup K L := by
  have : NeZero m := ⟨by omega⟩
  rw [brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_kummerBrauerClass_eq_zero hunit hζ a b,
    kummerBrauerClass_def, _root_.map_eq_zero_iff _ (h2MuToBr_injective m K hunit)]
  exact cup_kummerClass_eq_zero_iff_mem_normGroup hζ hunit a b hs hgen

/-- **Albert's norm criterion (left radical $L = K(\sqrt[m]{a})$)**: if $L = K(s)$ with $s^m = a$,
then $[(a, b)_\zeta] = 1$ in $\mathrm{Br}(K)$ iff $b \in N_{L/K}(L^\times)$. -/
theorem brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup_left
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) {s : L} (hs : s ^ m = algebraMap K L (a : K)) (hgen : K⟮s⟯ = ⊤)
    [FiniteDimensional K (CyclicSymbolAlgebra m a b ζ)]
    [Algebra.IsCentral K (CyclicSymbolAlgebra m a b ζ)]
    [IsSimpleRing (CyclicSymbolAlgebra m a b ζ)] :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of K (CyclicSymbolAlgebra m a b ζ)) = 1 ↔
      b ∈ TauCeti.normGroup K L := by
  have := finiteDimensional_of_isPrimitiveRoot hm hunit b a hζ
  have := isCentral hm hunit b a hζ; have := isSimpleRing hm hunit b a hζ
  rw [← inv_eq_one, brauerGroup_mk_cyclicSymbolAlgebra_inv m a b ζ]
  exact brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup hm hunit hζ b a hs hgen

/-- Matrix-splitting form of the norm criterion for $L = K(\sqrt[m]{b})$. -/
theorem nonempty_algEquiv_matrix_iff_mem_normGroup
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) {s : L} (hs : s ^ m = algebraMap K L (b : K)) (hgen : K⟮s⟯ = ⊤) :
    Nonempty (CyclicSymbolAlgebra m a b ζ ≃ₐ[K] Matrix (Fin m) (Fin m) K) ↔
      a ∈ TauCeti.normGroup K L := by
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  have := isCentral hm hunit a b hζ; have := isSimpleRing hm hunit a b hζ
  exact (brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_nonempty_algEquiv_matrix
    hm hunit a b hζ).symm.trans
    (brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup hm hunit hζ a b hs hgen)

/-- Matrix-splitting form of the norm criterion for $L = K(\sqrt[m]{a})$. -/
theorem nonempty_algEquiv_matrix_iff_mem_normGroup_left
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (a b : Kˣ) {s : L} (hs : s ^ m = algebraMap K L (a : K)) (hgen : K⟮s⟯ = ⊤) :
    Nonempty (CyclicSymbolAlgebra m a b ζ ≃ₐ[K] Matrix (Fin m) (Fin m) K) ↔
      b ∈ TauCeti.normGroup K L := by
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  have := isCentral hm hunit a b hζ; have := isSimpleRing hm hunit a b hζ
  exact (brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_nonempty_algEquiv_matrix
    hm hunit a b hζ).symm.trans
    (brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup_left hm hunit hζ a b hs hgen)

/-- **Prime-degree division criterion**: for prime $p$ and $L = K(\sqrt[p]{b})$, $(a, b)_\zeta$
is a division ring iff $a \notin N_{L/K}(L^\times)$. -/
theorem forall_isUnit_cyclicSymbolAlgebra_iff_notMem_normGroup
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {p : ℕ} (hp : Nat.Prime p) (hunit : IsUnit (p : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (a b : Kˣ) {s : L} (hs : s ^ p = algebraMap K L (b : K)) (hgen : K⟮s⟯ = ⊤) :
    (∀ z : CyclicSymbolAlgebra p a b ζ, z ≠ 0 → IsUnit z) ↔ a ∉ TauCeti.normGroup K L := by
  have hm := hp.one_lt.le
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  have := isCentral hm hunit a b hζ; have := isSimpleRing hm hunit a b hζ
  rw [← brauerGroup_mk_cyclicSymbolAlgebra_ne_one_iff_forall_isUnit hp hunit a b hζ, ne_eq,
    brauerGroup_mk_cyclicSymbolAlgebra_eq_one_iff_mem_normGroup hm hunit hζ a b hs hgen]

end NormSplittingAndWitnesses

section RealClassification

variable {K : Type*} [Field K]

/-- Over $K \simeq+* \mathbb{R}$ via $e$, $[(a, b)_{-1}] = 1$ iff $e(a) > 0$ or $e(b) > 0$. -/
theorem cyclicSymbolBrauer_two_eq_one_iff_of_ringEquiv_real (e : K ≃+* ℝ)
    (hunit : IsUnit ((2 : ℕ) : K)) (hζ : IsPrimitiveRoot (-1 : K) 2) (a b : Kˣ) :
    cyclicSymbolBrauer (by decide : 1 ≤ 2) hunit hζ a b = 1 ↔
      0 < e (a : K) ∨ 0 < e (b : K) := by
  have : Invertible (2 : K) := hunit.invertible
  rw [cyclicSymbolBrauer_two_eq_quaternionClass (by decide) hunit hζ a b,
    TauCeti.BrauerGroup.quaternionClass_eq_one_iff_exists_eq_sq_sub_mul_sq]
  have ha0 := (map_ne_zero e).2 a.ne_zero; have hb0 := (map_ne_zero e).2 b.ne_zero
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · have hreal : e (b : K) = (e x) ^ 2 - e (a : K) * (e y) ^ 2 := by
      simpa [map_sub, map_mul, map_pow] using congrArg e hxy
    by_contra! hle
    have ha_neg : e (a : K) < 0 := lt_of_le_of_ne hle.1 ha0
    have hb_neg : e (b : K) < 0 := lt_of_le_of_ne hle.2 hb0
    nlinarith [sq_nonneg (e x), sq_nonneg (e y)]
  · rcases hpos with ha | hb
    · refine ⟨e.symm ((e (b : K) + 1) / 2), e.symm ((e (b : K) - 1) / (2 * Real.sqrt (e (a : K)))),
        e.injective ?_⟩
      have hsq : Real.sqrt (e (a : K)) ^ 2 = e (a : K) := Real.sq_sqrt ha.le
      have hrt : Real.sqrt (e (a : K)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
      simp only [map_sub, map_mul, map_pow, RingEquiv.apply_symm_apply]
      field_simp [hrt]; rw [hsq]; ring
    · refine ⟨e.symm (Real.sqrt (e (b : K))), 0, e.injective (by simp [Real.sq_sqrt hb.le])⟩

/-- Over $K \simeq+* \mathbb{R}$, $(a, b)_{-1} \simeq_K M_2(K)$ iff $e(a) > 0$ or $e(b) > 0$. -/
theorem nonempty_algEquiv_matrix_two_iff_of_ringEquiv_real (e : K ≃+* ℝ)
    (hunit : IsUnit ((2 : ℕ) : K)) (hζ : IsPrimitiveRoot (-1 : K) 2) (a b : Kˣ) :
    Nonempty (CyclicSymbolAlgebra 2 a b (-1) ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) ↔
      0 < e (a : K) ∨ 0 < e (b : K) := by
  have : Invertible (2 : K) := hunit.invertible
  rw [show Nonempty (CyclicSymbolAlgebra 2 a b (-1) ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) ↔
        Nonempty (ℍ[K, (a : K), (b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) from
      ⟨fun ⟨φ⟩ ↦ ⟨(cyclicTwoAlgEquivQuaternion a b).symm.trans φ⟩,
        fun ⟨φ⟩ ↦ ⟨(cyclicTwoAlgEquivQuaternion a b).trans φ⟩⟩,
    ← TauCeti.BrauerGroup.quaternionClass_eq_one_iff a b,
    ← cyclicSymbolBrauer_two_eq_quaternionClass (by decide) hunit hζ a b,
    cyclicSymbolBrauer_two_eq_one_iff_of_ringEquiv_real e hunit hζ a b]

/-- Over $K \simeq+* \mathbb{R}$, $(a, b)_{-1}$ is a division ring iff $e(a) < 0$ and $e(b) < 0$. -/
theorem forall_isUnit_cyclicSymbolAlgebra_two_iff_of_ringEquiv_real (e : K ≃+* ℝ)
    (hunit : IsUnit ((2 : ℕ) : K)) (hζ : IsPrimitiveRoot (-1 : K) 2) (a b : Kˣ) :
    (∀ z : CyclicSymbolAlgebra 2 a b (-1), z ≠ 0 → IsUnit z) ↔ e (a : K) < 0 ∧ e (b : K) < 0 := by
  have hdiv_iff : (∀ z : CyclicSymbolAlgebra 2 a b (-1), z ≠ 0 → IsUnit z) ↔
      ¬ Nonempty (CyclicSymbolAlgebra 2 a b (-1) ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :=
    ⟨fun hd hm ↦ not_isSplittingField_and_forall_isUnit_cyclicSymbolAlgebra (by decide) hunit a b hζ
        ⟨(isSplittingField_self_iff_algEquiv_matrix (by decide) hunit a b hζ).2 hm, hd⟩,
      fun hm ↦ (nonempty_algEquiv_matrix_or_forall_isUnit_cyclicSymbolAlgebra Nat.prime_two
        hunit a b hζ).resolve_left hm⟩
  rw [hdiv_iff, nonempty_algEquiv_matrix_two_iff_of_ringEquiv_real e hunit hζ a b, not_or]
  have ha0 := (map_ne_zero e).2 a.ne_zero; have hb0 := (map_ne_zero e).2 b.ne_zero
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨lt_of_le_of_ne (not_lt.1 ha) ha0, lt_of_le_of_ne (not_lt.1 hb) hb0⟩,
    fun ⟨ha, hb⟩ ↦ ⟨not_lt.2 ha.le, not_lt.2 hb.le⟩⟩

/-- Over $\mathbb{R}$, $[(a, b)_{-1}] = 1$ in $\mathrm{Br}(\mathbb{R})$ iff $a > 0$ or $b > 0$. -/
theorem cyclicSymbolBrauer_real_two_eq_one_iff
    (hunit : IsUnit ((2 : ℕ) : ℝ)) (hζ : IsPrimitiveRoot (-1 : ℝ) 2) (a b : ℝˣ) :
    cyclicSymbolBrauer (by decide : 1 ≤ 2) hunit hζ a b = 1 ↔ 0 < (a : ℝ) ∨ 0 < (b : ℝ) :=
  cyclicSymbolBrauer_two_eq_one_iff_of_ringEquiv_real (RingEquiv.refl ℝ) hunit hζ a b

/-- Active split witness over $\mathbb{R}$: $(-1, 2)_{-1} \simeq_{\mathbb{R}} M_2(\mathbb{R})$. -/
theorem nonempty_algEquiv_matrix_real_two_neg_one_two :
    Nonempty (CyclicSymbolAlgebra 2 (-1 : ℝˣ) (Units.mk0 (2 : ℝ) (by norm_num)) (-1) ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [nonempty_algEquiv_matrix_two_iff_of_ringEquiv_real (RingEquiv.refl ℝ) (by norm_num)
    (IsPrimitiveRoot.neg_one 0 (by decide))]; right; norm_num

/-- Active division-ring witness over $\mathbb{R}$: $(-1, -1)_{-1}$ is a division ring. -/
theorem forall_isUnit_cyclicSymbolAlgebra_real_neg_one_neg_one :
    ∀ z : CyclicSymbolAlgebra 2 (-1 : ℝˣ) (-1 : ℝˣ) (-1), z ≠ 0 → IsUnit z := by
  rw [forall_isUnit_cyclicSymbolAlgebra_two_iff_of_ringEquiv_real (RingEquiv.refl ℝ) (by norm_num)
    (IsPrimitiveRoot.neg_one 0 (by decide))]; norm_num

end RealClassification

end Algebra
