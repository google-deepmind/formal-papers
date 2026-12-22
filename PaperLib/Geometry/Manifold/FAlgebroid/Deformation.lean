/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.TransposedPoisson.Basic
public import PaperLib.Geometry.Manifold.FAlgebroid.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Deformations of Transposed `F`-Algebroids: Dubrovin Duals, Nijenhuis Twists, and Pre-Lie-Com

Section-algebra bridge to `PaperLib.Algebra.TransposedPoisson.Basic`, pseudoeventual and
eventual identities, twisted products, Dubrovin dual identities, Nijenhuis bracket collapse and
rescaled transposed `F`-algebroids, and zero-anchor pre-Lie-com algebroids on smooth bundles.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Manifold.CommAssocAlgebroid.twist`,
  `PaperLib.Manifold.CommAssocAlgebroid.SectionRing`,
  `PaperLib.Manifold.CommAssocAlgebroid.sectionRingEquiv`,
  `PaperLib.Manifold.CommAssocAlgebroid.sectionRingLin₂`,
  `PaperLib.Manifold.FAlgebroid.sectionRingBracket`: `E`-twisted product, section
  `NonUnitalCommRing` carrier, and bracket transport.
* `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity`,
  `PaperLib.Manifold.FAlgebroid.IsEventualIdentity`: pseudoeventual and eventual identities.
* `PaperLib.Manifold.FAlgebroid.twistProduct`,
  `PaperLib.Manifold.FAlgebroid.nijenhuisBracketRaw`,
  `PaperLib.Manifold.FAlgebroid.nijenhuisAnchor`,
  `PaperLib.Manifold.FAlgebroid.nijenhuisDeform`: twisted products and Nijenhuis deformations of
  transposed `F`-algebroids.
* `PaperLib.Manifold.PreLieComAlgebroid`,
  `PaperLib.Manifold.PreLieComAlgebroid.subadjacentBracket`,
  `PaperLib.Manifold.PreLieComAlgebroid.subadjacentLieAlgebroid`,
  `PaperLib.Manifold.PreLieComAlgebroid.subadjacentFAlgebroidOfTransposed`,
  `PaperLib.Manifold.CommAssocAlgebroid.derivationPreLieCom`: zero-anchor pre-Lie-com algebroids
  and their derivation origin.
* `PaperLib.Manifold.FAlgebroid.dualNumberEventualSection`,
  `PaperLib.Manifold.FAlgebroid.dualNumberEventualInverse`: explicit dual-number eventual identity
  and inverse sections.

## Main results

* `PaperLib.Manifold.FAlgebroid.isTransposed_iff_isTransposedPoissonBracket`: equivalence between
  transposed `F`-algebroids and transposed Poisson brackets on the section ring.
* `PaperLib.Manifold.CommAssocAlgebroid.IsIdentitySection.isPseudoeventualIdentity`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.isPseudoeventualIdentity`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.isEventualIdentity`: every section (resp. invertible
  section) of a unital transposed `F`-algebroid is a pseudoeventual (resp. eventual) identity.
* `PaperLib.Manifold.CommAssocAlgebroid.twist_isIdentitySection`,
  `PaperLib.Manifold.FAlgebroid.twistProduct_isTransposed`,
  `PaperLib.Manifold.FAlgebroid.twistProduct_isIdentitySection`: stability of transposedness under
  product twists and the Dubrovin dual identity.
* `PaperLib.Manifold.FAlgebroid.IsTransposed.nijenhuisBracketRaw_eq`,
  `PaperLib.Manifold.FAlgebroid.IsTransposed.nijenhuisBracketRaw_jacobi`,
  `PaperLib.Manifold.FAlgebroid.nijenhuisDeform_isTransposed`,
  `PaperLib.Manifold.FAlgebroid.nijenhuisDeform_isIdentitySection`: Nijenhuis collapse to the
  rescaled bracket and deformed transposed `F`-algebroids.
* `PaperLib.Manifold.CommAssocAlgebroid.derivationPreLieCom_subadjacent_eq_zeroAnchorTransposed`:
  coincidence of the subadjacent `F`-algebroid of a derivation pre-Lie-com algebroid with the
  zero-anchor transposed `F`-algebroid.
* `PaperLib.Manifold.FAlgebroid.nonTransposed_not_isPseudoeventualIdentity`: negative separation
  witness showing pseudoeventual identities need not be arbitrary in non-transposed `F`-algebroids.

## References

* C. Hertling, *Frobenius Manifolds and Moduli Spaces for Singularities*, Cambridge University
  Press, 2002, doi:10.1017/cbo9780511543104.
* Y. I. Manin, *Frobenius Manifolds, Quantum Cohomology, and Moduli Spaces*, American Mathematical
  Society, 1999, doi:10.1090/coll/047.
* C. Hertling and Y. I. Manin, *Weak Frobenius manifolds*, Internat. Math. Res. Notices (1999),
  doi:10.1155/s1073792899000148.
* L. David and I. A. B. Strachan, *Dubrovin's duality for F-manifolds with eventual identities*,
  Adv. Math. (2010), doi:10.1016/j.aim.2010.11.006.
* V. Dotsenko, *Algebraic structures of F-manifolds via pre-Lie algebras*, Ann. Mat. Pura Appl.
  (2018), doi:10.1007/s10231-018-0787-z.
* C. Bai, R. Bai, L. Guo, and Y. Wu, *Transposed Poisson algebras, Novikov-Poisson algebras and
  3-Lie algebras*, J. Algebra (2023), doi:10.1016/j.jalgebra.2023.06.006.

## Tags

F-algebroid, transposed F-algebroid, Dubrovin dual, eventual identity, Nijenhuis deformation,
pre-Lie-com algebroid
-/

public section
noncomputable section

open Bundle FiberBundle Manifold TauCeti
open scoped ContDiff

namespace PaperLib.Manifold
section MainTheory
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-! ### 1. Section-Ring Carrier, Twisted Product, and Transposed-Poisson Bridge -/

namespace CommAssocAlgebroid

/-- The `E_sec`-twisted commutative associative algebroid `(V, ·_E)` with section product
`X ·_E Y = (X · Y) · E_sec`. -/
def twist (C : CommAssocAlgebroid I F V) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    CommAssocAlgebroid I F V where
  mul := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun X Y ↦ C.mul (C.mul X Y) E_sec)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [C.mul_smul_left])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [C.mul_smul_right, C.mul_smul_left])
  mul_comm X Y := by simp only [LinearMap.mk₂_apply, C.mul_comm X Y]
  mul_assoc X Y Z := by
    simp only [LinearMap.mk₂_apply]
    rw [C.mul_assoc (C.mul X Y) E_sec Z, C.mul_comm E_sec Z, ← C.mul_assoc (C.mul X Y) Z E_sec,
      C.mul_assoc X Y Z, C.mul_assoc X (C.mul Y Z) E_sec]

@[simp, grind =] theorem twist_mul (C : CommAssocAlgebroid I F V) (E_sec X Y : Cₛ^∞⟮I; F, V⟯) :
    (C.twist E_sec).mul X Y = C.mul (C.mul X Y) E_sec := (rfl)

/-- If `E_inv · E_sec = e` for an identity section `e` of `C`, then `E_inv` is an identity section
for `C.twist E_sec` (Dubrovin dual identity). -/
theorem twist_isIdentitySection {C : CommAssocAlgebroid I F V} {e E_sec E_inv : Cₛ^∞⟮I; F, V⟯}
    (he : C.IsIdentitySection e) (hinv : C.mul E_inv E_sec = e) :
    (C.twist E_sec).IsIdentitySection E_inv := by
  rw [isIdentitySection_iff]; intro X
  rw [twist_mul, C.mul_right_comm E_inv X E_sec, hinv, he.mul_left]

/-- Type synonym equipping smooth global sections of `C` with its commutative associative product as
a `NonUnitalCommRing`, indexed by `C` to prevent instance diamonds on the same bundle. -/
@[expose] def SectionRing (_C : CommAssocAlgebroid I F V) : Type _ := Cₛ^∞⟮I; F, V⟯

namespace SectionRing
variable {C : CommAssocAlgebroid I F V}
instance instAddCommGroup : AddCommGroup C.SectionRing :=
  inferInstanceAs (AddCommGroup Cₛ^∞⟮I; F, V⟯)

instance instModuleReal : Module ℝ C.SectionRing := inferInstanceAs (Module ℝ Cₛ^∞⟮I; F, V⟯)

instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ C.SectionRing :=
  inferInstanceAs (Module C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)

instance instIsScalarTowerReal : IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ C.SectionRing :=
  inferInstanceAs (IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)

instance instSMulCommClassReal : SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ C.SectionRing :=
  inferInstanceAs (SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯)
end SectionRing

/-- The `C^∞(M, ℝ)`-linear equivalence identifying `C.SectionRing` with `Cₛ^∞⟮I; F, V⟯`. -/
def sectionRingEquiv (C : CommAssocAlgebroid I F V) :
    C.SectionRing ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ := LinearEquiv.refl _ _

namespace SectionRing
variable {C : CommAssocAlgebroid I F V}
instance instNonUnitalCommRing : NonUnitalCommRing C.SectionRing where
  mul X Y := C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv X) (C.sectionRingEquiv Y))
  left_distrib _ _ _ := by
    change C.sectionRingEquiv.symm (C.mul _ (C.sectionRingEquiv (_ + _))) = _
    rw [map_add, map_add, map_add]; rfl
  right_distrib _ _ _ := by
    change C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv (_ + _)) _) = _
    rw [map_add, map_add, LinearMap.add_apply, map_add]; rfl
  zero_mul _ := by
    change C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv 0) _) = 0
    rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
  mul_zero _ := by
    change C.sectionRingEquiv.symm (C.mul _ (C.sectionRingEquiv 0)) = 0
    rw [map_zero, map_zero, map_zero]
  mul_assoc X Y Z := by
    change C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv (C.sectionRingEquiv.symm
        (C.mul (C.sectionRingEquiv X) (C.sectionRingEquiv Y)))) (C.sectionRingEquiv Z)) =
      C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv X) (C.sectionRingEquiv
        (C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv Y) (C.sectionRingEquiv Z)))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, C.mul_assoc]
  mul_comm X Y := by
    change C.sectionRingEquiv.symm (C.mul _ _) = C.sectionRingEquiv.symm (C.mul _ _)
    rw [C.mul_comm]

instance instIsScalarTowerContMDiffMap :
    IsScalarTower C^∞⟮I, M; ℝ⟯ C.SectionRing C.SectionRing where
  smul_assoc f X Y := by
    change C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv (f • X)) _) = _
    rw [map_smul, C.mul_smul_left, map_smul]; rfl

instance instSMulCommClassContMDiffMap :
    SMulCommClass C^∞⟮I, M; ℝ⟯ C.SectionRing C.SectionRing where
  smul_comm f X Y := by
    change _ = C.sectionRingEquiv.symm (C.mul _ (C.sectionRingEquiv (f • Y)))
    rw [map_smul, C.mul_smul_right, map_smul]; rfl

instance instIsScalarTowerRealMul : IsScalarTower ℝ C.SectionRing C.SectionRing where
  smul_assoc c X Y := by
    change C.sectionRingEquiv.symm (C.mul (C.sectionRingEquiv (c • X)) _) = _
    rw [LinearMapClass.map_smul_of_tower C.sectionRingEquiv c, C.mul_const_smul_left,
      LinearMapClass.map_smul_of_tower C.sectionRingEquiv.symm c]; rfl

instance instSMulCommClassRealMul : SMulCommClass ℝ C.SectionRing C.SectionRing where
  smul_comm c X Y := by
    change _ = C.sectionRingEquiv.symm (C.mul _ (C.sectionRingEquiv (c • Y)))
    rw [LinearMapClass.map_smul_of_tower C.sectionRingEquiv c, C.mul_const_smul_right,
      LinearMapClass.map_smul_of_tower C.sectionRingEquiv.symm c]; rfl
end SectionRing

@[simp, grind =]
theorem sectionRingEquiv_mul (C : CommAssocAlgebroid I F V) (X Y : C.SectionRing) :
    C.sectionRingEquiv (X * Y) = C.mul (C.sectionRingEquiv X) (C.sectionRingEquiv Y) :=
  C.sectionRingEquiv.apply_symm_apply _

@[simp, grind =]
theorem sectionRingEquiv_symm_mul (C : CommAssocAlgebroid I F V) (X Y : Cₛ^∞⟮I; F, V⟯) :
    C.sectionRingEquiv.symm (C.mul X Y) =
      C.sectionRingEquiv.symm X * C.sectionRingEquiv.symm Y :=
  C.sectionRingEquiv.injective <| by simp

/-- Transport a `C^∞(M, ℝ)`-bilinear map on smooth sections to `C.SectionRing`. -/
def sectionRingLin₂ (C : CommAssocAlgebroid I F V)
    (Φ : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) :
    C.SectionRing →ₗ[C^∞⟮I, M; ℝ⟯] C.SectionRing →ₗ[C^∞⟮I, M; ℝ⟯] C.SectionRing :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun X Y ↦ C.sectionRingEquiv.symm (Φ (C.sectionRingEquiv X) (C.sectionRingEquiv Y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul])

@[simp, grind =]
theorem sectionRingEquiv_sectionRingLin₂ (C : CommAssocAlgebroid I F V)
    (Φ : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (X Y : C.SectionRing) :
    C.sectionRingEquiv (C.sectionRingLin₂ Φ X Y) =
      Φ (C.sectionRingEquiv X) (C.sectionRingEquiv Y) := C.sectionRingEquiv.apply_symm_apply _

end CommAssocAlgebroid

section ManifoldTheory
variable [IsManifold I ∞ M]
namespace FAlgebroid
section SectionRingBridge
variable (A : FAlgebroid I F V)

/-- Transport of `A.bracket` to an `ℝ`-bilinear map on `A.toCommAssocAlgebroid.SectionRing`. -/
def sectionRingBracket :
    A.toCommAssocAlgebroid.SectionRing →ₗ[ℝ] A.toCommAssocAlgebroid.SectionRing →ₗ[ℝ]
      A.toCommAssocAlgebroid.SectionRing :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ A.toCommAssocAlgebroid.sectionRingEquiv.symm
      (A.bracket (A.toCommAssocAlgebroid.sectionRingEquiv X)
        (A.toCommAssocAlgebroid.sectionRingEquiv Y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c _ _ ↦ by
      change A.toCommAssocAlgebroid.sectionRingEquiv.symm (A.bracket _ _) = c • _
      rw [LinearMapClass.map_smul_of_tower A.toCommAssocAlgebroid.sectionRingEquiv c, map_smul,
        LinearMap.smul_apply,
        LinearMapClass.map_smul_of_tower A.toCommAssocAlgebroid.sectionRingEquiv.symm c])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun c _ _ ↦ by
      change A.toCommAssocAlgebroid.sectionRingEquiv.symm (A.bracket _ _) = c • _
      rw [LinearMapClass.map_smul_of_tower A.toCommAssocAlgebroid.sectionRingEquiv c, map_smul,
        LinearMapClass.map_smul_of_tower A.toCommAssocAlgebroid.sectionRingEquiv.symm c])

@[simp, grind =]
theorem sectionRingEquiv_sectionRingBracket (X Y : A.toCommAssocAlgebroid.SectionRing) :
    A.toCommAssocAlgebroid.sectionRingEquiv (A.sectionRingBracket X Y) =
      A.bracket (A.toCommAssocAlgebroid.sectionRingEquiv X)
        (A.toCommAssocAlgebroid.sectionRingEquiv Y) :=
  A.toCommAssocAlgebroid.sectionRingEquiv.apply_symm_apply _

/-- `A.sectionRingBracket` is an `ℝ`-Lie bracket on `A.toCommAssocAlgebroid.SectionRing`. -/
theorem isLieBracket_sectionRingBracket : A.sectionRingBracket.IsLieBracket := by
  refine ⟨fun X ↦ A.toCommAssocAlgebroid.sectionRingEquiv.injective ?_,
    fun X Y Z ↦ A.toCommAssocAlgebroid.sectionRingEquiv.injective ?_⟩
  · simp [A.bracket_self]
  · simp only [LinearMap.cyclicSum_apply, map_add, sectionRingEquiv_sectionRingBracket, map_zero]
    let eqv := A.toCommAssocAlgebroid.sectionRingEquiv
    have hJ := A.bracket_bracket (eqv X) (eqv Y) (eqv Z)
    have hsw1 := A.bracket_swap (A.bracket (eqv X) (eqv Y)) (eqv Z)
    have hsw2 := A.bracket_swap (eqv X) (eqv Z)
    rw [hsw2, map_neg] at hJ; linear_combination (norm := module) hJ + hsw1

/-- `A.IsTransposed` is equivalent to `A.sectionRingBracket.IsTransposedPoissonBracket`. -/
theorem isTransposed_iff_isTransposedPoissonBracket :
    A.IsTransposed ↔ A.sectionRingBracket.IsTransposedPoissonBracket := by
  rw [A.isTransposed_iff_nsmul, LinearMap.isTransposedPoissonBracket_iff]
  refine ⟨fun h ↦ ⟨A.isLieBracket_sectionRingBracket, fun X Y Z ↦
    A.toCommAssocAlgebroid.sectionRingEquiv.injective ?_⟩, fun ⟨_, h⟩ X Y Z ↦ ?_⟩
  · simpa only [map_nsmul, CommAssocAlgebroid.sectionRingEquiv_mul,
      sectionRingEquiv_sectionRingBracket, map_add] using h _ _ _
  · let eqv := A.toCommAssocAlgebroid.sectionRingEquiv
    have h' := congrArg eqv (h (eqv.symm X) (eqv.symm Y) (eqv.symm Z))
    rwa [map_nsmul, map_add, CommAssocAlgebroid.sectionRingEquiv_mul,
      sectionRingEquiv_sectionRingBracket, sectionRingEquiv_sectionRingBracket,
      CommAssocAlgebroid.sectionRingEquiv_mul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h'

end SectionRingBridge

/-! ### 2. Pseudoeventual and Eventual Identities -/

section Pseudoeventual
variable (A : FAlgebroid I F V)

/-- A section `E_sec` of an `F`-algebroid `A` (with reference identity section `e`) is a
*pseudoeventual identity* if `P_{E_sec}(X, Y) = [e, E_sec] · X · Y` for all `X, Y`. -/
def IsPseudoeventualIdentity (e E_sec : Cₛ^∞⟮I; F, V⟯) : Prop :=
  ∀ X Y : Cₛ^∞⟮I; F, V⟯,
    A.hertlingManinTensor E_sec X Y = A.mul (A.mul (A.bracket e E_sec) X) Y

/-- Definitional unfolding of `FAlgebroid.IsPseudoeventualIdentity`. -/
theorem isPseudoeventualIdentity_def (e E_sec : Cₛ^∞⟮I; F, V⟯) :
    A.IsPseudoeventualIdentity e E_sec = ∀ X Y : Cₛ^∞⟮I; F, V⟯,
      A.hertlingManinTensor E_sec X Y = A.mul (A.mul (A.bracket e E_sec) X) Y := (rfl)

/-- Unfolding characterization of `FAlgebroid.IsPseudoeventualIdentity`. -/
@[grind =] theorem isPseudoeventualIdentity_iff (e E_sec : Cₛ^∞⟮I; F, V⟯) :
    A.IsPseudoeventualIdentity e E_sec ↔ ∀ X Y : Cₛ^∞⟮I; F, V⟯,
      A.hertlingManinTensor E_sec X Y = A.mul (A.mul (A.bracket e E_sec) X) Y := Iff.rfl

/-- A section `E_sec` is an *eventual identity* of `A` relative to `e` if it is a pseudoeventual
identity and admits a multiplicative inverse `E_inv` with `E_inv · E_sec = e`. -/
def IsEventualIdentity (e E_sec : Cₛ^∞⟮I; F, V⟯) : Prop :=
  A.IsPseudoeventualIdentity e E_sec ∧ ∃ E_inv : Cₛ^∞⟮I; F, V⟯, A.mul E_inv E_sec = e

/-- Definitional unfolding of `FAlgebroid.IsEventualIdentity`. -/
theorem isEventualIdentity_def (e E_sec : Cₛ^∞⟮I; F, V⟯) :
    A.IsEventualIdentity e E_sec =
      (A.IsPseudoeventualIdentity e E_sec ∧ ∃ E_inv : Cₛ^∞⟮I; F, V⟯, A.mul E_inv E_sec = e) :=
  (rfl)

/-- Unfolding characterization of `FAlgebroid.IsEventualIdentity`. -/
@[grind =] theorem isEventualIdentity_iff (e E_sec : Cₛ^∞⟮I; F, V⟯) :
    A.IsEventualIdentity e E_sec ↔
      A.IsPseudoeventualIdentity e E_sec ∧ ∃ E_inv : Cₛ^∞⟮I; F, V⟯, A.mul E_inv E_sec = e :=
  Iff.rfl

end Pseudoeventual
end FAlgebroid

namespace CommAssocAlgebroid

/-- Any identity section `e` of an `F`-algebroid `A` is a pseudoeventual identity (`P_e = 0`). -/
theorem IsIdentitySection.isPseudoeventualIdentity
    {A : FAlgebroid I F V} {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) :
    A.IsPseudoeventualIdentity e e := by
  intro X Y; have hHM := A.hertlingManin_eq e e X Y
  rw [he.mul_left e, he.mul_left (A.hertlingManinTensor e X Y)] at hHM
  rw [add_eq_left.1 hHM.symm, A.bracket_self, map_zero, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

end CommAssocAlgebroid

namespace FAlgebroid
section Pseudoeventual

/-- Any identity section `e` of an `F`-algebroid `A` is an eventual identity (with inverse `e`). -/
theorem isEventualIdentity_self {A : FAlgebroid I F V} {e : Cₛ^∞⟮I; F, V⟯}
    (he : A.IsIdentitySection e) : A.IsEventualIdentity e e :=
  ⟨he.isPseudoeventualIdentity, e, he.mul_left e⟩

/-- In any unital transposed `F`-algebroid with identity section `e`, every section `E_sec` is a
pseudoeventual identity. -/
theorem IsTransposed.isPseudoeventualIdentity {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    A.IsPseudoeventualIdentity e E_sec := by
  intro X Y
  rw [A.hertlingManinTensor_def, hA.bracket_eq_of_isIdentitySection he E_sec (A.mul X Y),
    hA.bracket_eq_of_isIdentitySection he E_sec X,
    hA.bracket_eq_of_isIdentitySection he E_sec Y, hA.bracket_identity_mul he X Y]
  let eqv := A.toCommAssocAlgebroid.sectionRingEquiv
  apply eqv.symm.injective
  have hmul (U W : Cₛ^∞⟮I; F, V⟯) : eqv.symm (A.mul U W) = eqv.symm U * eqv.symm W :=
    CommAssocAlgebroid.sectionRingEquiv_symm_mul _ U W
  have hsub (U W : Cₛ^∞⟮I; F, V⟯) : eqv.symm (U - W) = eqv.symm U - eqv.symm W := map_sub _ U W
  have hadd (U W : Cₛ^∞⟮I; F, V⟯) : eqv.symm (U + W) = eqv.symm U + eqv.symm W := map_add _ U W
  simp only [hmul, hsub, hadd, mul_add, mul_sub, sub_mul]
  rw [mul_left_comm (eqv.symm E_sec) (eqv.symm X) (eqv.symm (A.bracket e Y)),
    mul_comm (eqv.symm Y) (eqv.symm (A.bracket e X)),
    ← mul_assoc (eqv.symm E_sec) (eqv.symm (A.bracket e X)) (eqv.symm Y),
    mul_assoc (eqv.symm X) (eqv.symm Y) (eqv.symm (A.bracket e E_sec)),
    mul_comm (eqv.symm (A.bracket e E_sec)) (eqv.symm X)]
  abel

/-- In any unital transposed `F`-algebroid with identity section `e`, every multiplicatively
invertible section `E_sec` is an eventual identity. -/
theorem IsTransposed.isEventualIdentity {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e E_sec : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e)
    (hinv : ∃ E_inv : Cₛ^∞⟮I; F, V⟯, A.mul E_inv E_sec = e) :
    A.IsEventualIdentity e E_sec := ⟨hA.isPseudoeventualIdentity he E_sec, hinv⟩

end Pseudoeventual

/-! ### 3. Twisted Product, Dubrovin Dual, and Nijenhuis Deformation -/

section TwistProduct

/-- Twisting the multiplication of a transposed `F`-algebroid `A` by any section `E_sec` (even
without an identity section) produces a transposed `F`-algebroid `(V, a_V, [-,-]_V, ·_E)`. -/
def twistProduct (A : FAlgebroid I F V) (hA : A.IsTransposed) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    FAlgebroid I F V :=
  FAlgebroid.ofTransposed A.toLieAlgebroid (A.toCommAssocAlgebroid.twist E_sec) fun X Y Z ↦ by
    simp only [CommAssocAlgebroid.twist_mul]
    rw [A.mul_right_comm Z (A.bracket X Y) E_sec, A.mul_right_comm Z X E_sec,
      A.mul_right_comm Z Y E_sec]
    exact A.isTransposed_iff.1 hA X Y (A.mul Z E_sec)

@[simp, grind =] theorem twistProduct_toLieAlgebroid (A : FAlgebroid I F V)
    (hA : A.IsTransposed) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    (A.twistProduct hA E_sec).toLieAlgebroid = A.toLieAlgebroid :=
  ofTransposed_toLieAlgebroid _ _ _

@[simp, grind =] theorem twistProduct_toCommAssocAlgebroid (A : FAlgebroid I F V)
    (hA : A.IsTransposed) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    (A.twistProduct hA E_sec).toCommAssocAlgebroid = A.toCommAssocAlgebroid.twist E_sec :=
  ofTransposed_toCommAssocAlgebroid _ _ _

/-- Every product twist `A.twistProduct hA E_sec` of a transposed `F`-algebroid is transposed. -/
theorem twistProduct_isTransposed (A : FAlgebroid I F V) (hA : A.IsTransposed)
    (E_sec : Cₛ^∞⟮I; F, V⟯) : (A.twistProduct hA E_sec).IsTransposed :=
  FAlgebroid.ofTransposed_isTransposed _ _ _

/-- **Dubrovin dual identity**: if `E_inv · E_sec = e` for an identity section `e` of a transposed
`F`-algebroid `A`, then `E_inv` is an identity section of `A.twistProduct hA E_sec`. -/
theorem twistProduct_isIdentitySection {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e E_sec E_inv : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e)
    (hinv : A.mul E_inv E_sec = e) :
    (A.twistProduct hA E_sec).IsIdentitySection E_inv := by
  rw [CommAssocAlgebroid.isIdentitySection_iff]; intro X
  rw [show (A.twistProduct hA E_sec).toCommAssocAlgebroid.mul E_inv X =
      (A.toCommAssocAlgebroid.twist E_sec).mul E_inv X from
    congrArg (fun C : CommAssocAlgebroid I F V ↦ C.mul E_inv X)
      (A.twistProduct_toCommAssocAlgebroid hA E_sec)]
  exact (A.toCommAssocAlgebroid.twist_isIdentitySection he hinv).mul_left X

end TwistProduct

section NijenhuisDeformation

/-- The Nijenhuis-deformed bracket attached to a section `E_sec` of an `F`-algebroid `A`:
`[X, Y]_E = [E_sec · X, Y] + [X, E_sec · Y] - E_sec · [X, Y]`. -/
def nijenhuisBracketRaw (A : FAlgebroid I F V) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ A.bracket (A.mul E_sec X) Y + A.bracket X (A.mul E_sec Y) -
      A.mul E_sec (A.bracket X Y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [A.mul_const_smul_right, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [A.mul_const_smul_right, map_smul, smul_add, smul_sub])

@[simp, grind =] theorem nijenhuisBracketRaw_apply (A : FAlgebroid I F V)
    (E_sec X Y : Cₛ^∞⟮I; F, V⟯) : A.nijenhuisBracketRaw E_sec X Y =
      A.bracket (A.mul E_sec X) Y + A.bracket X (A.mul E_sec Y) -
        A.mul E_sec (A.bracket X Y) := (rfl)

/-- **Nijenhuis collapse**: on any transposed `F`-algebroid `A`, the Nijenhuis-deformed bracket
collapses to the rescaled bracket `[X, Y]_E = E_sec · [X, Y]`. -/
theorem IsTransposed.nijenhuisBracketRaw_eq {A : FAlgebroid I F V} (hA : A.IsTransposed)
    (E_sec X Y : Cₛ^∞⟮I; F, V⟯) :
    A.nijenhuisBracketRaw E_sec X Y = A.mul E_sec (A.bracket X Y) := by
  rw [FAlgebroid.nijenhuisBracketRaw_apply, ← A.isTransposed_iff.1 hA X Y E_sec, two_smul,
    add_sub_cancel_right]

/-- Leibniz rule for `A.nijenhuisBracketRaw E_sec` against smooth functions `f`. -/
theorem nijenhuisBracketRaw_smul_right (A : FAlgebroid I F V) (E_sec X Y : Cₛ^∞⟮I; F, V⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    A.nijenhuisBracketRaw E_sec X (f • Y) =
      f • A.nijenhuisBracketRaw E_sec X Y + A.anchorDeriv (A.mul E_sec X) f • Y := by
  simp only [nijenhuisBracketRaw_apply, A.mul_smul_right, A.bracket_smul_right, map_add,
    smul_sub, smul_add]; abel

/-- On any transposed `F`-algebroid `A`, `A.nijenhuisBracketRaw E_sec` satisfies the Jacobi identity
(via `LinearMap.IsTransposedPoissonBracket.rescaleBracket`). -/
theorem IsTransposed.nijenhuisBracketRaw_jacobi {A : FAlgebroid I F V} (hA : A.IsTransposed)
    (E_sec X Y Z : Cₛ^∞⟮I; F, V⟯) :
    A.nijenhuisBracketRaw E_sec X (A.nijenhuisBracketRaw E_sec Y Z) =
      A.nijenhuisBracketRaw E_sec (A.nijenhuisBracketRaw E_sec X Y) Z +
        A.nijenhuisBracketRaw E_sec Y (A.nijenhuisBracketRaw E_sec X Z) := by
  let eqv := A.toCommAssocAlgebroid.sectionRingEquiv
  let B := LinearMap.rescaleBracket (R := ℝ) (A := A.toCommAssocAlgebroid.SectionRing)
    (eqv.symm E_sec) A.sectionRingBracket
  have hRes : B.IsTransposedPoissonBracket :=
    (A.isTransposed_iff_isTransposedPoissonBracket.1 hA).rescaleBracket (eqv.symm E_sec)
  have hApply (u w : A.toCommAssocAlgebroid.SectionRing) :
      eqv (B u w) = A.nijenhuisBracketRaw E_sec (eqv u) (eqv w) := by
    rw [show B u w = eqv.symm E_sec * A.sectionRingBracket u w from rfl,
      CommAssocAlgebroid.sectionRingEquiv_mul, sectionRingEquiv_sectionRingBracket,
      LinearEquiv.apply_symm_apply, hA.nijenhuisBracketRaw_eq]
  have hcyc := congrArg eqv (hRes.jacobi (eqv.symm X) (eqv.symm Y) (eqv.symm Z))
  have hsw1 := congrArg eqv (hRes.skew (eqv.symm Z) (B (eqv.symm X) (eqv.symm Y)))
  have hsw2 := congrArg eqv (hRes.skew (eqv.symm Z) (eqv.symm X))
  simp only [map_add, map_neg, map_zero, hApply, LinearEquiv.apply_symm_apply] at hcyc hsw1 hsw2
  rw [hsw2, map_neg] at hcyc; linear_combination (norm := module) hcyc - hsw1

section BundledNijenhuis
variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I]

/-- The smooth deformed anchor bundle map `a_E(x)(v) = a_V(x)(E_sec(x) · v)`. -/
def nijenhuisAnchor (A : FAlgebroid I F V) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F →L[ℝ] E, fun x ↦ V x →L[ℝ] TangentSpace I x⟯ :=
  A.anchor.clmComp
    ⟨fun x ↦ A.bundleMul x (E_sec x), A.bundleMul.contMDiff.clm_bundle_apply E_sec.contMDiff⟩

@[simp, grind =] theorem nijenhuisAnchor_apply (A : FAlgebroid I F V)
    (E_sec : Cₛ^∞⟮I; F, V⟯) (x : M) (v : V x) :
    A.nijenhuisAnchor E_sec x v = A.anchor x (A.bundleMul x (E_sec x) v) := by
  change (A.anchor.clmComp
    ⟨fun y ↦ A.bundleMul y (E_sec y), A.bundleMul.contMDiff.clm_bundle_apply E_sec.contMDiff⟩)
    x v = A.anchor x (A.bundleMul x (E_sec x) v)
  rw [ContMDiffSection.clmComp_apply, ContinuousLinearMap.comp_apply]; rfl

private def nijenhuisLieAlgebroid (A : FAlgebroid I F V) (hA : A.IsTransposed)
    (E_sec : Cₛ^∞⟮I; F, V⟯) : LieAlgebroid I F V where
  anchor := A.nijenhuisAnchor E_sec
  bracket := A.nijenhuisBracketRaw E_sec
  bracket_self X := by rw [hA.nijenhuisBracketRaw_eq, A.bracket_self, map_zero]
  bracket_bracket X Y Z := hA.nijenhuisBracketRaw_jacobi E_sec X Y Z
  bracket_smul_apply X Y f x := by
    have h := congrArg (fun s : Cₛ^∞⟮I; F, V⟯ ↦ s x)
      (A.nijenhuisBracketRaw_smul_right E_sec X Y f)
    simpa only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      LieAlgebroid.anchorDeriv_apply, nijenhuisAnchor_apply, CommAssocAlgebroid.bundleMul_apply]
      using h

/-- **Nijenhuis deformation of a transposed `F`-algebroid**: on a finite-rank smooth vector bundle
over a finite-dimensional Hausdorff manifold, every smooth section `E_sec` of a transposed
`F`-algebroid `A` yields a deformed transposed `F`-algebroid `(V, a_E, [-,-]_E, ·_E)`. -/
def nijenhuisDeform (A : FAlgebroid I F V) (hA : A.IsTransposed) (E_sec : Cₛ^∞⟮I; F, V⟯) :
    FAlgebroid I F V :=
  FAlgebroid.ofTransposed (A.nijenhuisLieAlgebroid hA E_sec)
    (A.toCommAssocAlgebroid.twist E_sec) fun X Y Z ↦ by
      change (2 : ℝ) • A.mul (A.mul Z (A.nijenhuisBracketRaw E_sec X Y)) E_sec =
        A.nijenhuisBracketRaw E_sec (A.mul (A.mul Z X) E_sec) Y +
          A.nijenhuisBracketRaw E_sec X (A.mul (A.mul Z Y) E_sec)
      simp only [hA.nijenhuisBracketRaw_eq]
      rw [A.mul_right_comm Z (A.mul E_sec (A.bracket X Y)) E_sec,
        A.mul_left_comm (A.mul Z E_sec) E_sec (A.bracket X Y),
        ← A.mul_const_smul_right E_sec (2 : ℝ), A.isTransposed_iff.1 hA X Y (A.mul Z E_sec),
        map_add, A.mul_right_comm Z X E_sec, A.mul_right_comm Z Y E_sec]

@[simp, grind =] theorem nijenhuisDeform_anchor (A : FAlgebroid I F V) (hA : A.IsTransposed)
    (E_sec : Cₛ^∞⟮I; F, V⟯) : (A.nijenhuisDeform hA E_sec).anchor = A.nijenhuisAnchor E_sec :=
  congrArg LieAlgebroid.anchor (ofTransposed_toLieAlgebroid (A.nijenhuisLieAlgebroid hA E_sec)
    (A.toCommAssocAlgebroid.twist E_sec) _)

@[simp, grind =] theorem nijenhuisDeform_bracket (A : FAlgebroid I F V) (hA : A.IsTransposed)
    (E_sec : Cₛ^∞⟮I; F, V⟯) :
    (A.nijenhuisDeform hA E_sec).bracket = A.nijenhuisBracketRaw E_sec :=
  congrArg LieAlgebroid.bracket (ofTransposed_toLieAlgebroid (A.nijenhuisLieAlgebroid hA E_sec)
    (A.toCommAssocAlgebroid.twist E_sec) _)

/-- Pointwise section evaluation `(A.nijenhuisDeform hA E_sec).bracket X Y = E_sec · [X, Y]`. -/
theorem nijenhuisDeform_bracket_apply (A : FAlgebroid I F V) (hA : A.IsTransposed)
    (E_sec X Y : Cₛ^∞⟮I; F, V⟯) :
    (A.nijenhuisDeform hA E_sec).bracket X Y = A.mul E_sec (A.bracket X Y) := by
  rw [A.nijenhuisDeform_bracket hA E_sec, hA.nijenhuisBracketRaw_eq]

@[simp, grind =] theorem nijenhuisDeform_mul (A : FAlgebroid I F V) (hA : A.IsTransposed)
    (E_sec X Y : Cₛ^∞⟮I; F, V⟯) :
    (A.nijenhuisDeform hA E_sec).mul X Y = A.mul (A.mul X Y) E_sec := by
  change (FAlgebroid.ofTransposed (A.nijenhuisLieAlgebroid hA E_sec)
    (A.toCommAssocAlgebroid.twist E_sec) _).toCommAssocAlgebroid.mul X Y =
      A.mul (A.mul X Y) E_sec
  rw [ofTransposed_toCommAssocAlgebroid, CommAssocAlgebroid.twist_mul]

/-- Every Nijenhuis deformation `A.nijenhuisDeform hA E_sec` is transposed. -/
theorem nijenhuisDeform_isTransposed (A : FAlgebroid I F V) (hA : A.IsTransposed)
    (E_sec : Cₛ^∞⟮I; F, V⟯) : (A.nijenhuisDeform hA E_sec).IsTransposed :=
  FAlgebroid.ofTransposed_isTransposed _ _ _

/-- If `E_inv · E_sec = e` for an identity section `e` of `A`, then `E_inv` is an identity section
of `A.nijenhuisDeform hA E_sec`. -/
theorem nijenhuisDeform_isIdentitySection {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e E_sec E_inv : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e)
    (hinv : A.mul E_inv E_sec = e) :
    (A.nijenhuisDeform hA E_sec).IsIdentitySection E_inv := by
  rw [CommAssocAlgebroid.isIdentitySection_iff]; intro X
  rw [show (A.nijenhuisDeform hA E_sec).toCommAssocAlgebroid.mul E_inv X =
      (A.nijenhuisDeform hA E_sec).mul E_inv X from rfl, A.nijenhuisDeform_mul hA]
  exact (A.toCommAssocAlgebroid.twist_isIdentitySection he hinv).mul_left X

end BundledNijenhuis
end NijenhuisDeformation
end FAlgebroid
end ManifoldTheory

/-! ### 4. Zero-Anchor Pre-Lie-Com Algebroids and Derivation Origin -/

variable (I F V) in
/-- A *zero-anchor pre-Lie-com algebroid* on a smooth real vector bundle `V → M`: a commutative
associative algebroid `toCommAssocAlgebroid` paired with a `C^∞(M, ℝ)`-bilinear product
`preLieMul` satisfying `LinearMap.IsPreLieCom` on the section ring. -/
@[ext] structure PreLieComAlgebroid extends CommAssocAlgebroid I F V where
  /-- The `C^∞(M, ℝ)`-bilinear pre-Lie-com multiplication on smooth global sections. -/
  preLieMul : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯
  /-- Left-symmetry and right-derivation compatibility (`LinearMap.IsPreLieCom`) of `preLieMul`. -/
  isPreLieCom :
    LinearMap.IsPreLieCom (R := C^∞⟮I, M; ℝ⟯) (A := toCommAssocAlgebroid.SectionRing)
      (toCommAssocAlgebroid.sectionRingLin₂ preLieMul)

/-- Extensionality for `PreLieComAlgebroid`. -/
add_decl_doc PreLieComAlgebroid.ext
/-- Extensionality equivalence for `PreLieComAlgebroid`. -/
add_decl_doc PreLieComAlgebroid.ext_iff

namespace PreLieComAlgebroid
variable (P : PreLieComAlgebroid I F V)

/-- Left-symmetry of `P.preLieMul`. -/
theorem left_symm (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    P.preLieMul (P.preLieMul X Y) Z - P.preLieMul X (P.preLieMul Y Z) =
      P.preLieMul (P.preLieMul Y X) Z - P.preLieMul Y (P.preLieMul X Z) := by
  have h := congrArg P.toCommAssocAlgebroid.sectionRingEquiv
    (P.isPreLieCom.1 (P.toCommAssocAlgebroid.sectionRingEquiv.symm X)
      (P.toCommAssocAlgebroid.sectionRingEquiv.symm Y)
      (P.toCommAssocAlgebroid.sectionRingEquiv.symm Z))
  simpa only [LinearMap.mulAssociator_apply, map_sub,
    CommAssocAlgebroid.sectionRingEquiv_sectionRingLin₂, LinearEquiv.apply_symm_apply] using h

/-- Right-derivation compatibility: `X * (Y · Z) = (X * Y) · Z + Y · (X * Z)`. -/
theorem leibniz_mul (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    P.preLieMul X (P.mul Y Z) = P.mul (P.preLieMul X Y) Z + P.mul Y (P.preLieMul X Z) := by
  have h := congrArg P.toCommAssocAlgebroid.sectionRingEquiv
    (P.isPreLieCom.2 (P.toCommAssocAlgebroid.sectionRingEquiv.symm X)
      (P.toCommAssocAlgebroid.sectionRingEquiv.symm Y)
      (P.toCommAssocAlgebroid.sectionRingEquiv.symm Z))
  simpa only [CommAssocAlgebroid.sectionRingEquiv_sectionRingLin₂,
    CommAssocAlgebroid.sectionRingEquiv_mul, map_add, LinearEquiv.apply_symm_apply] using h

/-- The subadjacent commutator bracket `X * Y - Y * X` of a zero-anchor pre-Lie-com algebroid. -/
def subadjacentBracket : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ P.preLieMul X Y - P.preLieMul Y X)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c X Y ↦ by
      change P.preLieMul (c • X) Y - P.preLieMul Y (c • X) =
        c • (P.preLieMul X Y - P.preLieMul Y X)
      rw [LinearMapClass.map_smul_of_tower P.preLieMul c,
        LinearMapClass.map_smul_of_tower (P.preLieMul Y) c, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c X Y ↦ by
      change P.preLieMul X (c • Y) - P.preLieMul (c • Y) X =
        c • (P.preLieMul X Y - P.preLieMul Y X)
      rw [LinearMapClass.map_smul_of_tower (P.preLieMul X) c,
        LinearMapClass.map_smul_of_tower P.preLieMul c, LinearMap.smul_apply, smul_sub])

@[simp, grind =] theorem subadjacentBracket_apply (X Y : Cₛ^∞⟮I; F, V⟯) :
    P.subadjacentBracket X Y = P.preLieMul X Y - P.preLieMul Y X := (rfl)

/-- On any smooth manifold `M`, the subadjacent commutator bracket of `P` defines a zero-anchor
Lie algebroid on `V`. -/
def subadjacentLieAlgebroid [IsManifold I ∞ M] : LieAlgebroid I F V where
  anchor := 0
  bracket := P.subadjacentBracket
  bracket_self _ := sub_self _
  bracket_bracket X Y Z := by
    let eqv := P.toCommAssocAlgebroid.sectionRingEquiv
    let B := LinearMap.commBracket (R := C^∞⟮I, M; ℝ⟯) (U := P.toCommAssocAlgebroid.SectionRing)
      (P.toCommAssocAlgebroid.sectionRingLin₂ P.preLieMul)
    have hLie : B.IsLieBracket := P.isPreLieCom.1.isLieAdmissible.isLieBracket_commBracket
    have hComm (u w : P.toCommAssocAlgebroid.SectionRing) :
        eqv (B u w) = P.subadjacentBracket (eqv u) (eqv w) := by
      rw [show B u w = P.toCommAssocAlgebroid.sectionRingLin₂ P.preLieMul u w -
          P.toCommAssocAlgebroid.sectionRingLin₂ P.preLieMul w u from rfl, map_sub,
        CommAssocAlgebroid.sectionRingEquiv_sectionRingLin₂,
        CommAssocAlgebroid.sectionRingEquiv_sectionRingLin₂, subadjacentBracket_apply]
    have hcyc := congrArg eqv (hLie.2 (eqv.symm X) (eqv.symm Y) (eqv.symm Z))
    simp only [LinearMap.cyclicSum_apply, map_add, map_zero, hComm,
      LinearEquiv.apply_symm_apply] at hcyc
    have hsw1 : P.subadjacentBracket Z (P.subadjacentBracket X Y) =
        -P.subadjacentBracket (P.subadjacentBracket X Y) Z := by
      simp only [subadjacentBracket_apply, neg_sub]
    have hsw2 : P.subadjacentBracket Z X = -P.subadjacentBracket X Z := by
      simp only [subadjacentBracket_apply, neg_sub]
    rw [hsw1, hsw2, map_neg] at hcyc; linear_combination (norm := module) hcyc
  bracket_smul_apply X Y f x := by
    simp only [subadjacentBracket_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
      zero_apply, map_zero, zero_smul, add_zero, ContMDiffSection.coe_sub, Pi.sub_apply]
    rw [map_smul, LinearMap.map_smul₂ P.preLieMul, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply, smul_sub]

@[simp, grind =] theorem subadjacentLieAlgebroid_anchor [IsManifold I ∞ M] :
    P.subadjacentLieAlgebroid.anchor = 0 := (rfl)

@[simp, grind =] theorem subadjacentLieAlgebroid_bracket [IsManifold I ∞ M] :
    P.subadjacentLieAlgebroid.bracket = P.subadjacentBracket := (rfl)

/-- The subadjacent zero-anchor `F`-algebroid of `P` under a transposedness hypothesis `htp`. -/
def subadjacentFAlgebroidOfTransposed [IsManifold I ∞ M]
    (htp : ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
      (2 : ℝ) • P.mul Z (P.subadjacentBracket X Y) =
        P.subadjacentBracket (P.mul Z X) Y + P.subadjacentBracket X (P.mul Z Y)) :
    FAlgebroid I F V :=
  FAlgebroid.ofTransposed P.subadjacentLieAlgebroid P.toCommAssocAlgebroid htp

@[simp, grind =] theorem subadjacentFAlgebroidOfTransposed_anchor [IsManifold I ∞ M]
    (htp : ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
      (2 : ℝ) • P.mul Z (P.subadjacentBracket X Y) =
        P.subadjacentBracket (P.mul Z X) Y + P.subadjacentBracket X (P.mul Z Y)) :
    (P.subadjacentFAlgebroidOfTransposed htp).anchor = 0 :=
  (congrArg LieAlgebroid.anchor
    (FAlgebroid.ofTransposed_toLieAlgebroid P.subadjacentLieAlgebroid P.toCommAssocAlgebroid
      htp)).trans P.subadjacentLieAlgebroid_anchor

@[simp, grind =] theorem subadjacentFAlgebroidOfTransposed_bracket [IsManifold I ∞ M]
    (htp : ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
      (2 : ℝ) • P.mul Z (P.subadjacentBracket X Y) =
        P.subadjacentBracket (P.mul Z X) Y + P.subadjacentBracket X (P.mul Z Y)) :
    (P.subadjacentFAlgebroidOfTransposed htp).bracket = P.subadjacentBracket :=
  (congrArg LieAlgebroid.bracket
    (FAlgebroid.ofTransposed_toLieAlgebroid P.subadjacentLieAlgebroid P.toCommAssocAlgebroid
      htp)).trans P.subadjacentLieAlgebroid_bracket

@[simp, grind =] theorem subadjacentFAlgebroidOfTransposed_toCommAssocAlgebroid [IsManifold I ∞ M]
    (htp : ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
      (2 : ℝ) • P.mul Z (P.subadjacentBracket X Y) =
        P.subadjacentBracket (P.mul Z X) Y + P.subadjacentBracket X (P.mul Z Y)) :
    (P.subadjacentFAlgebroidOfTransposed htp).toCommAssocAlgebroid = P.toCommAssocAlgebroid :=
  FAlgebroid.ofTransposed_toCommAssocAlgebroid _ _ _

end PreLieComAlgebroid

namespace CommAssocAlgebroid

/-- **Pre-Lie-com origin**: for any commutative associative algebroid `C` and any
`C^∞(M, ℝ)`-linear section derivation `D` of `C`, `X * Y = X · D Y` defines a zero-anchor
pre-Lie-com algebroid on `V`. -/
def derivationPreLieCom (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D) :
    PreLieComAlgebroid I F V where
  toCommAssocAlgebroid := C
  preLieMul := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun X Y ↦ C.mul X (D Y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [C.mul_smul_left])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul, C.mul_smul_right])
  isPreLieCom := by
    let Dsr : C.SectionRing →ₗ[C^∞⟮I, M; ℝ⟯] C.SectionRing :=
      C.sectionRingEquiv.symm.toLinearMap.comp (D.comp C.sectionRingEquiv.toLinearMap)
    have hDsr : LinearMap.IsMulDerivation (R := C^∞⟮I, M; ℝ⟯) Dsr := fun X Y ↦
      C.sectionRingEquiv.injective <| by
        simpa only [Dsr, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, sectionRingEquiv_mul, map_add] using
          (C.isSectionDerivation_iff D).1 hD (C.sectionRingEquiv X) (C.sectionRingEquiv Y)
    have hEq :
        C.sectionRingLin₂ (LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun X Y ↦ C.mul X (D Y))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
          (fun _ _ _ ↦ by simp only [C.mul_smul_left])
          (fun _ _ _ ↦ by simp only [map_add])
          (fun _ _ _ ↦ by simp only [map_smul, C.mul_smul_right])) =
          LinearMap.wronskianPreLie Dsr := by
      ext X Y; apply C.sectionRingEquiv.injective
      simp only [sectionRingEquiv_sectionRingLin₂, LinearMap.mk₂_apply,
        LinearMap.wronskianPreLie_apply, sectionRingEquiv_mul, Dsr, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [hEq]; exact hDsr.isPreLieCom_wronskianPreLie

@[simp, grind =] theorem derivationPreLieCom_toCommAssocAlgebroid (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D) :
    (C.derivationPreLieCom D hD).toCommAssocAlgebroid = C := (rfl)

@[simp, grind =] theorem derivationPreLieCom_preLieMul (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D)
    (X Y : Cₛ^∞⟮I; F, V⟯) :
    (C.derivationPreLieCom D hD).preLieMul X Y = C.mul X (D Y) := (rfl)

/-- The subadjacent bracket of `C.derivationPreLieCom D hD` coincides with the bracket of
`C.zeroAnchorTransposed D hD`. -/
theorem derivationPreLieCom_subadjacentBracket_eq [IsManifold I ∞ M]
    (C : CommAssocAlgebroid I F V) (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (hD : C.IsSectionDerivation D) (X Y : Cₛ^∞⟮I; F, V⟯) :
    (C.derivationPreLieCom D hD).subadjacentBracket X Y =
      (C.zeroAnchorTransposed D hD).bracket X Y := by
  rw [PreLieComAlgebroid.subadjacentBracket_apply, derivationPreLieCom_preLieMul,
    derivationPreLieCom_preLieMul, C.zeroAnchorTransposed_bracket D hD X Y]

/-- The subadjacent zero-anchor `F`-algebroid of `C.derivationPreLieCom D hD` coincides
with `C.zeroAnchorTransposed D hD`. -/
theorem derivationPreLieCom_subadjacent_eq_zeroAnchorTransposed [IsManifold I ∞ M]
    (C : CommAssocAlgebroid I F V) (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (hD : C.IsSectionDerivation D) :
    ((C.derivationPreLieCom D hD).subadjacentFAlgebroidOfTransposed fun X Y Z ↦ by
      simp only [derivationPreLieCom_subadjacentBracket_eq,
        derivationPreLieCom_toCommAssocAlgebroid]
      have htp := (FAlgebroid.isTransposed_iff (C.zeroAnchorTransposed D hD)).1
        (C.zeroAnchorTransposed_isTransposed D hD) X Y Z
      simpa only [C.zeroAnchorTransposed_mul] using htp) =
      C.zeroAnchorTransposed D hD := by
  refine FAlgebroid.ext ?_ (LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ ?_)
    (LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ ?_)
  · exact (PreLieComAlgebroid.subadjacentFAlgebroidOfTransposed_anchor
      (P := C.derivationPreLieCom D hD) _).trans (C.zeroAnchorTransposed_anchor D hD).symm
  · rw [PreLieComAlgebroid.subadjacentFAlgebroidOfTransposed_bracket,
      derivationPreLieCom_subadjacentBracket_eq]
  · rw [show ((C.derivationPreLieCom D hD).subadjacentFAlgebroidOfTransposed _).mul X Y =
        ((C.derivationPreLieCom D hD).subadjacentFAlgebroidOfTransposed
          _).toCommAssocAlgebroid.mul X Y from rfl,
      PreLieComAlgebroid.subadjacentFAlgebroidOfTransposed_toCommAssocAlgebroid,
      derivationPreLieCom_toCommAssocAlgebroid, C.zeroAnchorTransposed_mul]

end CommAssocAlgebroid
end MainTheory

/-! ### 5. Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

private def mkPair (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  ⟨fun x ↦ (u x, v x), fun _ ↦ by
    rw [Bundle.contMDiffAt_section_iff]
    exact (contMDiff_iff_contDiff.2 (hu.prodMk hv)).contMDiffAt⟩

@[simp] private theorem mkPair_apply (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : ℝ) : mkPair u v hu hv x = (u x, v x) := (rfl)

private theorem cd_pair (X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (X x).1) ∧ ContDiff ℝ ∞ (fun x : ℝ ↦ (X x).2) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x ↦ (X x : ℝ × ℝ)) := fun x ↦
    (Bundle.contMDiffAt_section_iff (IB := 𝓘(ℝ, ℝ)) (F := ℝ × ℝ)
      (E := Bundle.Trivial ℝ (ℝ × ℝ)) x).1 (X.contMDiff x)
  exact ⟨(contMDiff_iff_contDiff.1 h).fst, (contMDiff_iff_contDiff.1 h).snd⟩

private def mkPairAlg (op : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ)
    (h1 : ∀ X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯,
      ContDiff ℝ ∞ fun x ↦ (op (X x) (Y x)).1)
    (h2 : ∀ X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯,
      ContDiff ℝ ∞ fun x ↦ (op (X x) (Y x)).2)
    (haddL : ∀ p₁ p₂ q, op (p₁ + p₂) q = op p₁ q + op p₂ q)
    (hsmulL : ∀ c : ℝ, ∀ p q, op (c • p) q = c • op p q)
    (hcomm : ∀ p q, op p q = op q p) (hassoc : ∀ p q r, op (op p q) r = op p (op q r)) :
    CommAssocAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) where
  mul := LinearMap.mk₂ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯
    (fun X Y ↦ mkPair _ _ (h1 X Y) (h2 X Y))
    (fun _ _ _ ↦ by ext x <;> simp [haddL]) (fun f _ _ ↦ by ext x <;> simp [hsmulL (f x)])
    (fun X _ _ ↦ by ext x <;> simp [hcomm (X x), haddL])
    (fun f X _ ↦ by ext x <;> simp [hcomm (X x), hsmulL (f x)])
  mul_comm X Y := by ext x <;> simp [hcomm (X x) (Y x)]
  mul_assoc X Y Z := by ext x <;> simp [hassoc (X x) (Y x) (Z x)]

private def dualWitnessAlg : CommAssocAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) :=
  mkPairAlg (fun p q ↦ (p.1 * q.1, p.1 * q.2 + p.2 * q.1))
    (fun X Y ↦ (cd_pair X).1.mul (cd_pair Y).1)
    (fun X Y ↦ ((cd_pair X).1.mul (cd_pair Y).2).add ((cd_pair X).2.mul (cd_pair Y).1))
    (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)

private def dualWitnessUnit : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  mkPair (fun _ ↦ 1) (fun _ ↦ 0) contDiff_const contDiff_const

private def dualWitnessDeriv :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ →ₗ[C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯]
      Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ where
  toFun X := mkPair (fun _ ↦ 0) (fun x ↦ (X x).2) contDiff_const (cd_pair X).2
  map_add' _ _ := by ext x <;> simp
  map_smul' _ _ := by ext x <;> simp

private theorem dualWitnessDeriv_isSectionDerivation :
    dualWitnessAlg.IsSectionDerivation dualWitnessDeriv := by
  rw [CommAssocAlgebroid.isSectionDerivation_iff]; intro X Y
  ext x <;> simp [dualWitnessAlg, mkPairAlg, dualWitnessDeriv]; ring

private def dualWitnessFAlgebroid : FAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) :=
  dualWitnessAlg.zeroAnchorTransposed dualWitnessDeriv dualWitnessDeriv_isSectionDerivation

private theorem dualWitnessFAlgebroid_isIdentity :
    dualWitnessFAlgebroid.IsIdentitySection dualWitnessUnit := by
  rw [CommAssocAlgebroid.isIdentitySection_iff]; intro X
  rw [show dualWitnessFAlgebroid.toCommAssocAlgebroid.mul dualWitnessUnit X =
      dualWitnessAlg.mul dualWitnessUnit X from
    CommAssocAlgebroid.zeroAnchorTransposed_mul _ _ _ _ _]
  ext x <;> simp [dualWitnessAlg, mkPairAlg, dualWitnessUnit]

namespace FAlgebroid

/-- Positive nontrivial witness on `FAlgebroid.dualNumberTransposedFAlgebroid`: twisting and
Nijenhuis-deforming by `dualNumberIdentity` both preserve transposedness. -/
private theorem dualNumberIdentity_nijenhuisDeform_witness :
    (dualNumberTransposedFAlgebroid.twistProduct dualNumberTransposedFAlgebroid_isTransposed
        dualNumberIdentity).IsTransposed ∧
      (dualNumberTransposedFAlgebroid.nijenhuisDeform dualNumberTransposedFAlgebroid_isTransposed
        dualNumberIdentity).IsTransposed :=
  ⟨dualNumberTransposedFAlgebroid.twistProduct_isTransposed _ _,
    dualNumberTransposedFAlgebroid.nijenhuisDeform_isTransposed _ _⟩

/-- The constant dual-number unit `1 + ε = (1, 1)` on the trivial rank-2 bundle over `ℝ`. -/
def dualNumberEventualSection : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  mkPair (fun _ ↦ 1) (fun _ ↦ 1) contDiff_const contDiff_const

@[simp, grind =] theorem dualNumberEventualSection_apply (x : ℝ) :
    dualNumberEventualSection x = (1, 1) := (rfl)

/-- The multiplicative inverse `1 - ε = (1, -1)` of `dualNumberEventualSection`. -/
def dualNumberEventualInverse : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  mkPair (fun _ ↦ 1) (fun _ ↦ -1) contDiff_const contDiff_const

@[simp, grind =] theorem dualNumberEventualInverse_apply (x : ℝ) :
    dualNumberEventualInverse x = (1, -1) := (rfl)

/-- Positive nontrivial witness: on the dual-number transposed `F`-algebroid over `ℝ`, `1 + ε` is
a non-identity eventual identity whose Dubrovin dual identity is `1 - ε`, whose Nijenhuis
deformation is transposed with identity `1 - ε` and nonvanishing bracket, and whose Wronskian
pre-Lie-com product is nonzero. -/
private theorem dualNumberEventualSection_witness :
    ∃ (A : FAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ))) (hA : A.IsTransposed)
      (e : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯)
      (C : CommAssocAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)))
      (D : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ →ₗ[C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯]
        Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) (hD : C.IsSectionDerivation D),
      A.IsEventualIdentity e dualNumberEventualSection ∧ dualNumberEventualSection ≠ e ∧
        (A.twistProduct hA dualNumberEventualSection).IsIdentitySection
          dualNumberEventualInverse ∧
        (A.nijenhuisDeform hA dualNumberEventualSection).IsTransposed ∧
        (A.nijenhuisDeform hA dualNumberEventualSection).IsIdentitySection
          dualNumberEventualInverse ∧
        (A.nijenhuisDeform hA dualNumberEventualSection).bracket ≠ 0 ∧
        (C.derivationPreLieCom D hD).preLieMul ≠ 0 := by
  have hT := dualWitnessAlg.zeroAnchorTransposed_isTransposed _
    dualWitnessDeriv_isSectionDerivation
  have hinv : dualWitnessFAlgebroid.mul dualNumberEventualInverse dualNumberEventualSection =
      dualWitnessUnit := by
    rw [show dualWitnessFAlgebroid.mul dualNumberEventualInverse dualNumberEventualSection =
        dualWitnessAlg.mul dualNumberEventualInverse dualNumberEventualSection from
      CommAssocAlgebroid.zeroAnchorTransposed_mul _ _ _ _ _]
    ext x <;> simp [dualWitnessAlg, mkPairAlg, dualWitnessUnit]
  refine ⟨dualWitnessFAlgebroid, hT, dualWitnessUnit, dualWitnessAlg, dualWitnessDeriv,
    dualWitnessDeriv_isSectionDerivation,
    hT.isEventualIdentity dualWitnessFAlgebroid_isIdentity ⟨dualNumberEventualInverse, hinv⟩,
    fun h ↦ by
      have h2 := congrArg (fun s : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ ↦ (s 0).2) h
      simp [dualWitnessUnit] at h2,
    twistProduct_isIdentitySection hT dualWitnessFAlgebroid_isIdentity hinv,
    dualWitnessFAlgebroid.nijenhuisDeform_isTransposed hT _,
    nijenhuisDeform_isIdentitySection hT dualWitnessFAlgebroid_isIdentity hinv,
    fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · let Y := mkPair (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const contDiff_const
    have hval := congrArg (fun B : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ →ₗ[ℝ]
        Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ →ₗ[ℝ]
          Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ ↦
        (B dualWitnessUnit Y (0 : ℝ)).2) h0
    rw [dualWitnessFAlgebroid.nijenhuisDeform_bracket_apply hT] at hval
    dsimp only [dualWitnessFAlgebroid] at hval
    rw [CommAssocAlgebroid.zeroAnchorTransposed_mul,
      CommAssocAlgebroid.zeroAnchorTransposed_bracket] at hval
    simp [dualWitnessAlg, mkPairAlg, dualWitnessDeriv, dualWitnessUnit, Y] at hval
  · let Y := mkPair (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const contDiff_const
    have hval := congrArg
      (fun M : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ →ₗ[C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯]
          Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ →ₗ[C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯]
            Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ ↦
        (M dualWitnessUnit Y (0 : ℝ)).2) h0
    rw [CommAssocAlgebroid.derivationPreLieCom_preLieMul] at hval
    simp [dualWitnessAlg, mkPairAlg, dualWitnessDeriv, dualWitnessUnit, Y] at hval

/-- Negative separation witness for `IsPseudoeventualIdentity`: on the trivial rank-2 bundle
over `ℝ` with componentwise product `(u₁, v₁) * (u₂, v₂)` and bracket
`[(u₁, v₁), (u₂, v₂)] = (u₁ u₂' - u₂ u₁', u₁ v₂' - u₂ v₁')` (anchor `(u, v) ↦ u • ∂_x`), `(1, 1)`
is the identity section while `E_sec = (0, x)` fails to be a pseudoeventual identity
(`P_{(0, x)}((1, 0), (1, 0)) = (0, -1) ≠ (0, 0)`). -/
theorem nonTransposed_not_isPseudoeventualIdentity :
    ∃ (A : FAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)))
      (e E_sec : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯),
      A.IsIdentitySection e ∧ ¬ A.IsPseudoeventualIdentity e E_sec := by
  let cd := fun X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ ↦ cd_pair X
  let cdd : ∀ {u : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ (deriv u) := fun hu ↦ hu.deriv'
  let dadd : ∀ {u v : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ∀ x,
      deriv (fun t ↦ u t + v t) x = deriv u x + deriv v x := fun hu hv x ↦
    deriv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)
  let dmul : ∀ {u v : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ∀ x,
      deriv (fun t ↦ u t * v t) x = deriv u x * v x + u x * deriv v x := fun hu hv x ↦
    deriv_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)
  let prodAlg : CommAssocAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) :=
    mkPairAlg (fun p q ↦ (p.1 * q.1, p.2 * q.2))
      (fun X Y ↦ (cd X).1.mul (cd Y).1) (fun X Y ↦ (cd X).2.mul (cd Y).2)
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
      (fun _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
  let amap : ∀ x : ℝ, Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let anch : Cₛ^∞⟮𝓘(ℝ, ℝ); (ℝ × ℝ) →L[ℝ] ℝ,
      fun x ↦ Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x⟯ :=
    ⟨amap, (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, ℝ)) (F := ℝ × ℝ)
      (V := Bundle.Trivial ℝ (ℝ × ℝ)) (G := ℝ) (W := TangentSpace 𝓘(ℝ, ℝ)) amap).2 fun s hs ↦
      contMDiff_vectorSpace_iff_contDiff.2 (cd ⟨s, hs⟩).1⟩
  let A : FAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) :=
    { anchor := anch
      bracket := LinearMap.mk₂ ℝ
        (fun X Y ↦ mkPair
          (fun x ↦ (X x).1 * deriv (fun t ↦ (Y t).1) x - (Y x).1 * deriv (fun t ↦ (X t).1) x)
          (fun x ↦ (X x).1 * deriv (fun t ↦ (Y t).2) x - (Y x).1 * deriv (fun t ↦ (X t).2) x)
          (((cd X).1.mul (cdd (cd Y).1)).sub ((cd Y).1.mul (cdd (cd X).1)))
          (((cd X).1.mul (cdd (cd Y).2)).sub ((cd Y).1.mul (cdd (cd X).2))))
        (fun X₁ X₂ _ ↦ by
          ext x <;> simp only [mkPair_apply, ContMDiffSection.coe_add, Pi.add_apply,
            Prod.fst_add, Prod.snd_add, dadd (cd X₁).1 (cd X₂).1, dadd (cd X₁).2 (cd X₂).2] <;>
            ring)
        (fun _ _ _ ↦ by ext x <;> simp [deriv_const_mul_field] <;> ring)
        (fun _ Y₁ Y₂ ↦ by
          ext x <;> simp only [mkPair_apply, ContMDiffSection.coe_add, Pi.add_apply,
            Prod.fst_add, Prod.snd_add, dadd (cd Y₁).1 (cd Y₂).1, dadd (cd Y₁).2 (cd Y₂).2] <;>
            ring)
        (fun _ _ _ ↦ by ext x <;> simp [deriv_const_mul_field] <;> ring)
      bracket_self := fun _ ↦ by ext x <;> simp
      bracket_bracket := fun X Y Z ↦ by
        have hd2 {u v w₁ w₂ : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
            (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiff ℝ ∞ w₂) (x : ℝ) :
            deriv (fun t ↦ u t * deriv w₂ t - v t * deriv w₁ t) x =
              deriv u x * deriv w₂ x + u x * deriv (deriv w₂) x -
                (deriv v x * deriv w₁ x + v x * deriv (deriv w₁) x) := by
          rw [show (fun t ↦ u t * deriv w₂ t - v t * deriv w₁ t) =
              (fun t ↦ u t * deriv w₂ t) - (fun t ↦ v t * deriv w₁ t) from rfl,
            deriv_sub ((hu.mul (cdd hw₂)).differentiable (by simp) x)
              ((hv.mul (cdd hw₁)).differentiable (by simp) x),
            dmul hu (cdd hw₂), dmul hv (cdd hw₁)]
        ext x <;> simp only [LinearMap.mk₂_apply, mkPair_apply, ContMDiffSection.coe_add,
          Pi.add_apply, Prod.fst_add, Prod.snd_add]
        · rw [hd2 (cd Y).1 (cd Z).1 (cd Y).1 (cd Z).1 x,
            hd2 (cd X).1 (cd Y).1 (cd X).1 (cd Y).1 x,
            hd2 (cd X).1 (cd Z).1 (cd X).1 (cd Z).1 x]; ring
        · rw [hd2 (cd Y).1 (cd Z).1 (cd Y).2 (cd Z).2 x,
            hd2 (cd X).1 (cd Y).1 (cd X).2 (cd Y).2 x,
            hd2 (cd X).1 (cd Z).1 (cd X).2 (cd Z).2 x]; ring
      bracket_smul_apply := fun X Y f x ↦ by
        have hf := contMDiff_iff_contDiff.1 f.contMDiff
        have hmvf : mvfderiv 𝓘(ℝ, ℝ) f x (anch x (X x)) = (X x).1 * deriv f x := by
          change mvfderiv 𝓘(ℝ, ℝ) f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (X x).1) = _
          rw [mvfderiv_eq_fderiv]; simp [mul_comm]
        ext <;> simp only [LinearMap.mk₂_apply, ContMDiffSection.smul_apply, mkPair_apply,
          Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        · rw [hmvf, dmul hf (cd Y).1]; ring
        · rw [hmvf, dmul hf (cd Y).2]; ring
      toCommAssocAlgebroid := prodAlg
      hertlingManin := fun X Y Z W ↦ by
        ext x <;> simp only [prodAlg, mkPairAlg, LinearMap.mk₂_apply, mkPair_apply,
          ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_add, Pi.add_apply,
          Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add,
          dmul (cd X).1 (cd Y).1, dmul (cd Z).1 (cd W).1,
          dmul (cd X).2 (cd Y).2, dmul (cd Z).2 (cd W).2] <;> ring }
  let e := mkPair (fun _ ↦ 1) (fun _ ↦ 1) contDiff_const contDiff_const
  let E_sec := mkPair (fun _ ↦ 0) id contDiff_const contDiff_id
  let X := mkPair (fun _ ↦ 1) (fun _ ↦ 0) contDiff_const contDiff_const
  refine ⟨A, e, E_sec, ?_, fun hE ↦ ?_⟩
  · rw [CommAssocAlgebroid.isIdentitySection_iff]; intro Y
    ext x <;> simp [A, prodAlg, mkPairAlg, e]
  · have h := congrArg (fun s : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ ↦ (s 0).2) (hE X X)
    rw [hertlingManinTensor_def] at h
    simp [A, prodAlg, mkPairAlg, e, E_sec, X] at h

end FAlgebroid
end Witnesses
end PaperLib.Manifold
