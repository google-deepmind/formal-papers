module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Berezinian
public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.SuperTensorProduct
public import PaperLib.Algebra.Superalgebra.SquareZero
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Supercommutative Algebra Categories, Super-Tensor Coproducts, and the Functor of Points

Grothendieck's functor-of-points formalism for affine superschemes and affine supergroups over a
commutative ring `R` on the category `PaperLib.CommSuperAlgCat R` of bundled supercommutative
`R`-superalgebras under standard Lean axioms:

1. **Even supermatrix functoriality (`PaperLib.Superalgebra.EvenSupermatrix.mapGradedAlgHom`)**:
   entrywise `R`-algebra homomorphism on `(m | n)` even supermatrices induced by any graded
   `R`-algebra homomorphism `φ: 𝒜 →ₐᵍ[R] ℬ`, and compatibility with `berezinian` on invertible
   blocks.
2. **Bundled category (`PaperLib.CommSuperAlgCat`) and the body-even adjoint triple**:
   `isIso_iff_bijective`, `evenFunctor`, fully faithful `purelyEvenFunctor`, `bodyFunctor`, and
   `bodyFunctor R ⊣ purelyEvenFunctor R ⊣ evenFunctor R`.
3. **Binary coproducts and the Grassmann envelope**: `binaryCofanIsColimit`,
   `instHasBinaryCoproducts`, `pointsTensorNatIso`, and `grassmannEnvelopeFunctor`.
4. **Contravariant Yoneda embedding and affine `(m | n)`-superspace**: full faithfulness of
   `pointsFunctor`, coordinate recovery `homOfPointsNatTrans` and `pointsNatTransEquiv`,
   corepresentability of `affineSuperspaceFunctor R m n` by `R[xᵢ: i ∈ m] \hat{⊗}_R Λ_R(Rⁿ)` when
   `2` is invertible in `R`, characteristic-`2` sharpness on `AddMonoidAlgebra (ZMod 2) (ZMod 2)`,
   and non-corepresentability of the constant empty functor.
5. **General linear supergroup functor and the Berezinian character**: `evenUnitsFunctor`
   (`𝔾_{m,ev}`), `generalLinearSupergroupFunctor` (`GL_{m|n}`), the group-valued natural
   transformation `berezinianNatTrans: GL_{m|n} ⟹ 𝔾_{m,ev}` when `2` is invertible in `R`, and its
   nontriviality witness over `ℚ` on `grassmannSupermatrix ℚ`.

## Main definitions

- `PaperLib.Superalgebra.EvenSupermatrix.mapGradedAlgHom`: entrywise functoriality of even
  supermatrices along graded `R`-algebra homomorphisms.
- `PaperLib.CommSuperAlgCat`, `PaperLib.CommSuperAlgCat.Hom`,
  `PaperLib.CommSuperAlgCat.of`, `PaperLib.CommSuperAlgCat.ofHom`,
  `PaperLib.CommSuperAlgCat.isoMk`, `PaperLib.CommSuperAlgCat.isoOfBijective`: bundled category of
  supercommutative `R`-superalgebras and graded morphisms.
- `PaperLib.CommSuperAlgCat.evenFunctor`, `PaperLib.CommSuperAlgCat.purelyEvenFunctor`,
  `PaperLib.CommSuperAlgCat.purelyEvenFunctorFullyFaithful`,
  `PaperLib.CommSuperAlgCat.bodyFunctor`, `PaperLib.CommSuperAlgCat.bodyPurelyEvenHomEquiv`,
  `PaperLib.CommSuperAlgCat.purelyEvenEvenHomEquiv`,
  `PaperLib.CommSuperAlgCat.bodyPurelyEvenAdjunction`,
  `PaperLib.CommSuperAlgCat.purelyEvenEvenAdjunction`: even, purely even, and reduced body functors
  and `bodyFunctor ⊣ purelyEvenFunctor ⊣ evenFunctor`.
- `PaperLib.CommSuperAlgCat.tensorObj`, `PaperLib.CommSuperAlgCat.inl`,
  `PaperLib.CommSuperAlgCat.inr`, `PaperLib.CommSuperAlgCat.desc`,
  `PaperLib.CommSuperAlgCat.binaryCofan`, `PaperLib.CommSuperAlgCat.binaryCofanIsColimit`,
  `PaperLib.CommSuperAlgCat.tensorRightFunctor`,
  `PaperLib.CommSuperAlgCat.grassmannEnvelopeFunctor`: super-tensor binary coproducts and the
  `G`-Grassmann envelope functor.
- `PaperLib.CommSuperAlgCat.pointsFunctor`,
  `PaperLib.CommSuperAlgCat.pointsFunctorFullyFaithful`,
  `PaperLib.CommSuperAlgCat.IsAffineSuperscheme`, `PaperLib.CommSuperAlgCat.homOfPointsNatTrans`,
  `PaperLib.CommSuperAlgCat.pointsNatTransEquiv`, `PaperLib.CommSuperAlgCat.pointsTensorEquiv`,
  `PaperLib.CommSuperAlgCat.pointsProdFunctor`, `PaperLib.CommSuperAlgCat.pointsTensorNatIso`:
  contravariant Yoneda embedding and coordinate recovery.
- `PaperLib.CommSuperAlgCat.affineSuperspaceFunctor`,
  `PaperLib.CommSuperAlgCat.affineSuperspaceCoord`,
  `PaperLib.CommSuperAlgCat.mvPolynomialPurelyEvenHomEquiv`,
  `PaperLib.CommSuperAlgCat.affineSuperspaceCorepresentableBy`,
  `PaperLib.CommSuperAlgCat.affineSuperspaceNatIso`: affine `(m | n)`-superspace functor and its
  corepresenting coordinate superalgebra.
- `PaperLib.CommSuperAlgCat.evenUnitsFunctor`,
  `PaperLib.CommSuperAlgCat.generalLinearSupergroupFunctor`,
  `PaperLib.CommSuperAlgCat.berezinianNatTrans`: `𝔾_{m,ev}`, `GL_{m|n}`, and the Berezinian group
  character `GL_{m|n} ⟹ 𝔾_{m,ev}`.

## Main results

- `PaperLib.Superalgebra.EvenSupermatrix.toMatrix_mapGradedAlgHom`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinian_mapGradedAlgHom`: ambient matrix and
  Berezinian naturality of `mapGradedAlgHom`.
- `PaperLib.CommSuperAlgCat.isIso_iff_bijective`,
  `PaperLib.CommSuperAlgCat.isIso_of_isIso_pointsFunctor_map`: isomorphism criteria in
  `CommSuperAlgCat R`.
- `PaperLib.CommSuperAlgCat.instHasBinaryCoproducts`, `PaperLib.CommSuperAlgCat.inl_desc`,
  `PaperLib.CommSuperAlgCat.inr_desc`, `PaperLib.CommSuperAlgCat.tensorObj_hom_ext`: binary
  coproducts via the Koszul super-tensor product.
- `PaperLib.CommSuperAlgCat.isAffineSuperscheme_pointsFunctor_obj`,
  `PaperLib.CommSuperAlgCat.not_isAffineSuperscheme_const_pempty`,
  `PaperLib.CommSuperAlgCat.isAffineSuperscheme_affineSuperspaceFunctor`: representability and
  non-representability results.
- `PaperLib.CommSuperAlgCat.subsingleton_exterior_hom_zmod_two`,
  `PaperLib.CommSuperAlgCat.isEmpty_exterior_hom_equiv_odd_zmod_two`: characteristic-`2` sharpness
  witnesses.
- `PaperLib.CommSuperAlgCat.berezinianNatTrans_app_exteriorProd_ne_one`,
  `PaperLib.CommSuperAlgCat.berezinianNatTrans_ne_one_rat`: nontriviality witnesses for the
  Berezinian character over nontrivial rings and `ℚ`.

## Implementation notes

- overview of the supercommutative algebra category,
  functor of points, affine superspaces, and the Berezinian character.
- `PaperLib.Superalgebra.EvenSupermatrix.mapGradedAlgHom`,
  `PaperLib.CommSuperAlgCat`, `PaperLib.CommSuperAlgCat.Hom`,
  `PaperLib.CommSuperAlgCat.instCategory`, `PaperLib.CommSuperAlgCat.of`,
  `PaperLib.CommSuperAlgCat.ofHom`, `PaperLib.CommSuperAlgCat.isoMk`,
  `PaperLib.CommSuperAlgCat.purelyEvenFunctor`, `PaperLib.CommSuperAlgCat.evenFunctor`,
  `PaperLib.CommSuperAlgCat.bodyFunctor`, `PaperLib.CommSuperAlgCat.tensorObj`,
  `PaperLib.CommSuperAlgCat.inl`, `PaperLib.CommSuperAlgCat.inr`,
  `PaperLib.CommSuperAlgCat.desc`, `PaperLib.CommSuperAlgCat.grassmannEnvelopeFunctor`,
  `PaperLib.CommSuperAlgCat.pointsFunctor`, `PaperLib.CommSuperAlgCat.IsAffineSuperscheme`,
  `PaperLib.CommSuperAlgCat.affineSuperspaceFunctor`,
  `PaperLib.CommSuperAlgCat.affineSuperspaceCoord`, `PaperLib.CommSuperAlgCat.evenUnitsFunctor`,
  `PaperLib.CommSuperAlgCat.generalLinearSupergroupFunctor`.
- `PaperLib.CommSuperAlgCat.isoOfBijective`,
  `PaperLib.CommSuperAlgCat.isIso_iff_bijective`,
  `PaperLib.CommSuperAlgCat.purelyEvenFunctorFullyFaithful`,
  `PaperLib.CommSuperAlgCat.bodyPurelyEvenHomEquiv`,
  `PaperLib.CommSuperAlgCat.purelyEvenEvenHomEquiv`,
  `PaperLib.CommSuperAlgCat.bodyPurelyEvenAdjunction`,
  `PaperLib.CommSuperAlgCat.purelyEvenEvenAdjunction`,
  `PaperLib.CommSuperAlgCat.binaryCofanIsColimit`,
  `PaperLib.CommSuperAlgCat.instHasBinaryCoproducts`,
  `PaperLib.CommSuperAlgCat.pointsTensorEquiv`, `PaperLib.CommSuperAlgCat.pointsTensorNatIso`,
  `PaperLib.CommSuperAlgCat.pointsFunctorFullyFaithful`,
  `PaperLib.CommSuperAlgCat.homOfPointsNatTrans`, `PaperLib.CommSuperAlgCat.pointsNatTransEquiv`,
  `PaperLib.CommSuperAlgCat.isIso_of_isIso_pointsFunctor_map`,
  `PaperLib.CommSuperAlgCat.isAffineSuperscheme_pointsFunctor_obj`,
  `PaperLib.CommSuperAlgCat.not_isAffineSuperscheme_const_pempty`,
  `PaperLib.CommSuperAlgCat.mvPolynomialPurelyEvenHomEquiv`,
  `PaperLib.CommSuperAlgCat.affineSuperspaceCorepresentableBy`,
  `PaperLib.CommSuperAlgCat.affineSuperspaceNatIso`,
  `PaperLib.CommSuperAlgCat.isAffineSuperscheme_affineSuperspaceFunctor`,
  `PaperLib.CommSuperAlgCat.subsingleton_exterior_hom_zmod_two`,
  `PaperLib.CommSuperAlgCat.isEmpty_exterior_hom_equiv_odd_zmod_two`.
-
  `PaperLib.Superalgebra.EvenSupermatrix.toMatrix_mapGradedAlgHom`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinian_mapGradedAlgHom`,
  `PaperLib.CommSuperAlgCat.berezinianNatTrans`,
  `PaperLib.CommSuperAlgCat.berezinianNatTrans_app_exteriorProd_ne_one`,
  `PaperLib.CommSuperAlgCat.berezinianNatTrans_ne_one_rat`.

## References

* C. Carmeli, L. Caston, and R. Fioresi, *Mathematical Foundations of Supersymmetry*, EMS Ser.
  Lect. Math., EMS Press, 2011, `doi:10.4171/097`.
* V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lect. Notes
  Math. **11**, Amer. Math. Soc., Providence, RI, 2004, `doi:10.1090/cln/011`.
* Y. I. Manin, *Gauge Field Theory and Complex Geometry*, 2nd ed., Grundlehren math. Wiss. **289**,
  Springer, Berlin, 1997, `doi:10.1007/978-3-662-07386-5`.
* D. A. Leites, *Introduction to the theory of supermanifolds*, Russian Math. Surveys (1980),
  `doi:10.1070/rm1980v035n01abeh001545`.

## Tags

superalgebra, categorical supergeometry, functor of points, affine superspace, Berezinian
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace PaperLib
open _root_.Superalgebra

namespace Superalgebra
namespace EvenSupermatrix

/-! ### Entrywise functoriality of `EvenSupermatrix` and compatibility with `berezinian` -/

section MapGradedAlgHom
variable {R A B m n : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable {𝒜 : ZMod 2 → Submodule R A} {ℬ : ZMod 2 → Submodule R B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma toMatrix_mk_map (φ : 𝒜 →ₐᵍ[R] ℬ) (M : EvenSupermatrix 𝒜 m n) :
    (⟨M.P.map (GradedAlgHom.gradeZeroAlgHom φ),
      M.Q.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩,
      M.R.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩,
      M.S.map (GradedAlgHom.gradeZeroAlgHom φ)⟩ : EvenSupermatrix ℬ m n).toMatrix =
      φ.toAlgHom.toRingHom.mapMatrix M.toMatrix := by
  ext (_ | _) (_ | _) : 1 <;> rfl

/-- Entrywise `R`-algebra homomorphism on `(m | n)` even supermatrices induced by any graded
`R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ`. -/
@[expose]
def mapGradedAlgHom (φ : 𝒜 →ₐᵍ[R] ℬ) : EvenSupermatrix 𝒜 m n →ₐ[R] EvenSupermatrix ℬ m n where
  toFun M := ⟨M.P.map (GradedAlgHom.gradeZeroAlgHom φ),
    M.Q.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩,
    M.R.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩,
    M.S.map (GradedAlgHom.gradeZeroAlgHom φ)⟩
  map_one' := toMatrix_injective <| by rw [toMatrix_mk_map, toMatrix_one, map_one, toMatrix_one]
  map_mul' M₁ M₂ := toMatrix_injective <| by
    rw [toMatrix_mk_map, toMatrix_mul, map_mul, toMatrix_mul, toMatrix_mk_map, toMatrix_mk_map]
  map_zero' := toMatrix_injective <| by rw [toMatrix_mk_map, toMatrix_zero, map_zero, toMatrix_zero]
  map_add' M₁ M₂ := toMatrix_injective <| by
    rw [toMatrix_mk_map, toMatrix_add, map_add, toMatrix_add, toMatrix_mk_map, toMatrix_mk_map]
  commutes' r := toMatrix_injective <| by
    rw [toMatrix_mk_map, toMatrix_algebraMap, toMatrix_algebraMap]
    ext (_ | _) (_ | _) : 1 <;> simp [Matrix.algebraMap_matrix_apply] <;> split_ifs <;> simp

/-- Definitional unfolding of `mapGradedAlgHom φ M`. -/
theorem mapGradedAlgHom_def (φ : 𝒜 →ₐᵍ[R] ℬ) (M : EvenSupermatrix 𝒜 m n) :
    mapGradedAlgHom φ M =
      ⟨M.P.map (GradedAlgHom.gradeZeroAlgHom φ),
        M.Q.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩,
        M.R.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩,
        M.S.map (GradedAlgHom.gradeZeroAlgHom φ)⟩ := rfl

/-- Top-left block of `mapGradedAlgHom φ M` is `M.P.map φ.gradeZeroAlgHom`. -/
@[simp, grind =] theorem mapGradedAlgHom_P (φ : 𝒜 →ₐᵍ[R] ℬ) (M : EvenSupermatrix 𝒜 m n) :
    (mapGradedAlgHom φ M).P = M.P.map (GradedAlgHom.gradeZeroAlgHom φ) := rfl

/-- Top-right block of `mapGradedAlgHom φ M` applies `φ` entrywise to `M.Q`. -/
@[simp, grind =] theorem mapGradedAlgHom_Q (φ : 𝒜 →ₐᵍ[R] ℬ) (M : EvenSupermatrix 𝒜 m n) :
    (mapGradedAlgHom φ M).Q = M.Q.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩ := rfl

/-- Bottom-left block of `mapGradedAlgHom φ M` applies `φ` entrywise to `M.R`. -/
@[simp, grind =] theorem mapGradedAlgHom_R (φ : 𝒜 →ₐᵍ[R] ℬ) (M : EvenSupermatrix 𝒜 m n) :
    (mapGradedAlgHom φ M).R = M.R.map fun x ↦ ⟨φ x, GradedFunLike.map_mem φ x.property⟩ := rfl

/-- Bottom-right block of `mapGradedAlgHom φ M` is `M.S.map φ.gradeZeroAlgHom`. -/
@[simp, grind =] theorem mapGradedAlgHom_S (φ : 𝒜 →ₐᵍ[R] ℬ) (M : EvenSupermatrix 𝒜 m n) :
    (mapGradedAlgHom φ M).S = M.S.map (GradedAlgHom.gradeZeroAlgHom φ) := rfl

/-- Ambient matrix of `mapGradedAlgHom φ M` is `φ.toAlgHom.toRingHom.mapMatrix M.toMatrix`. -/
@[simp, grind =] theorem toMatrix_mapGradedAlgHom (φ : 𝒜 →ₐᵍ[R] ℬ) (M : EvenSupermatrix 𝒜 m n) :
    (mapGradedAlgHom φ M).toMatrix = φ.toAlgHom.toRingHom.mapMatrix M.toMatrix :=
  toMatrix_mk_map φ M

/-- `mapGradedAlgHom` preserves the identity graded algebra homomorphism. -/
@[simp, grind =] theorem mapGradedAlgHom_id :
    mapGradedAlgHom (m := m) (n := n) (GradedAlgHom.id R 𝒜) = AlgHom.id R (EvenSupermatrix 𝒜 m n) :=
  by ext M : 1; apply toMatrix_injective; rw [toMatrix_mapGradedAlgHom]; ext : 1; rfl

/-- `mapGradedAlgHom` preserves composition of graded algebra homomorphisms. -/
@[simp, grind =] theorem mapGradedAlgHom_comp {C : Type*} [Ring C] [Algebra R C]
    {𝒞 : ZMod 2 → Submodule R C} [GradedAlgebra 𝒞] (ψ : ℬ →ₐᵍ[R] 𝒞) (φ : 𝒜 →ₐᵍ[R] ℬ) :
    mapGradedAlgHom (m := m) (n := n) (ψ.comp φ) =
      (mapGradedAlgHom ψ).comp (mapGradedAlgHom φ) := by
  ext M : 1; apply toMatrix_injective
  rw [AlgHom.comp_apply, toMatrix_mapGradedAlgHom, toMatrix_mapGradedAlgHom,
    toMatrix_mapGradedAlgHom]
  ext : 1; rfl

/-- Entrywise application of a graded `R`-algebra homomorphism `φ : 𝒜 →ₐᵍ[R] ℬ` commutes with
`berezinian` whenever the bottom-right even block `M.S` is invertible. -/
theorem berezinian_mapGradedAlgHom [IsSuperCommutative 𝒜] [IsSuperCommutative ℬ]
    (φ : 𝒜 →ₐᵍ[R] ℬ) {M : EvenSupermatrix 𝒜 m n} (hS : IsUnit M.S) :
    (mapGradedAlgHom φ M).berezinian = GradedAlgHom.gradeZeroAlgHom φ M.berezinian := by
  let ψ : ↥(𝒜 0) →+* ↥(ℬ 0) := (GradedAlgHom.gradeZeroAlgHom φ).toRingHom
  have hSdet : IsUnit M.S.det := (Matrix.isUnit_iff_isUnit_det M.S).mp hS
  have hinv : (M.S.map (GradedAlgHom.gradeZeroAlgHom φ))⁻¹ =
      M.S⁻¹.map (GradedAlgHom.gradeZeroAlgHom φ) := by
    change (ψ.mapMatrix M.S)⁻¹ = ψ.mapMatrix M.S⁻¹
    exact Matrix.inv_eq_right_inv <| by rw [← map_mul, Matrix.mul_nonsing_inv M.S hSdet, map_one]
  have hschur :
      (mapGradedAlgHom φ M).P - oddMulOdd (evenOddMulRight (mapGradedAlgHom φ M).Q
        (mapGradedAlgHom φ M).S⁻¹) (mapGradedAlgHom φ M).R =
      ψ.mapMatrix (M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R) := by
    rw [mapGradedAlgHom_P, mapGradedAlgHom_Q, mapGradedAlgHom_R, mapGradedAlgHom_S, hinv]
    ext i j : 2; simp [ψ, map_sub, map_sum, map_mul]
  rw [berezinian_def, berezinian_def, hschur, map_mul, ← ψ.map_det]
  congr 1
  change Ring.inverse (ψ.mapMatrix M.S).det = ψ (Ring.inverse M.S.det)
  rw [← ψ.map_det, (hSdet.map_ringInverse ψ).symm]

end MapGradedAlgHom

end EvenSupermatrix
end Superalgebra

/-! ### Category `CommSuperAlgCat` of bundled supercommutative `R`-superalgebras -/

/-- Bundled category `CommSuperAlgCat.{v} R` of supercommutative `R`-superalgebras in universe `v`,
whose morphisms are parity-preserving `R`-algebra homomorphisms. -/
structure CommSuperAlgCat (R : Type u) [CommRing R] where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- The associative unital ring structure on `carrier`. -/
  [instRing : Ring carrier]
  /-- The `R`-algebra structure on `carrier`. -/
  [instAlgebra : Algebra R carrier]
  /-- The internal `ZMod 2` submodule grading on `carrier`. -/
  grading : ZMod 2 → Submodule R carrier
  /-- The `ZMod 2`-graded `R`-algebra structure on `grading`. -/
  [instGradedAlgebra : GradedAlgebra grading]
  /-- Koszul supercommutativity of `grading`. -/
  [instIsSuperCommutative : IsSuperCommutative grading]

attribute [instance] CommSuperAlgCat.instRing CommSuperAlgCat.instAlgebra
  CommSuperAlgCat.instGradedAlgebra CommSuperAlgCat.instIsSuperCommutative

namespace CommSuperAlgCat

section CategoryStructure
variable {R : Type u} [CommRing R]

/-- Coercion from an object of `CommSuperAlgCat R` to its underlying carrier type. -/
instance instCoeSort : CoeSort (CommSuperAlgCat.{v} R) (Type v) := ⟨CommSuperAlgCat.carrier⟩
attribute [coe] CommSuperAlgCat.carrier

variable (R) in
/-- Bundle a type `X` equipped with a supercommutative `R`-superalgebra grading `𝒳` as an object of
`CommSuperAlgCat R`. -/
abbrev of {X : Type v} [Ring X] [Algebra R X]
    (𝒳 : ZMod 2 → Submodule R X) [GradedAlgebra 𝒳] [IsSuperCommutative 𝒳] :
    CommSuperAlgCat.{v} R := ⟨X, 𝒳⟩

/-- Bundled graded `R`-algebra morphisms `A ⟶ B` in `CommSuperAlgCat R`. -/
@[ext]
structure Hom (A B : CommSuperAlgCat.{v} R) where
  /-- The underlying graded `R`-algebra homomorphism `A.grading →ₐᵍ[R] B.grading`. -/
  hom : A.grading →ₐᵍ[R] B.grading

/-- Category structure on `CommSuperAlgCat R` with graded `R`-algebra homomorphisms as morphisms. -/
instance instCategory : Category (CommSuperAlgCat.{v} R) where
  Hom := Hom
  id A := ⟨GradedAlgHom.id R A.grading⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Bundle `f : 𝒳 →ₐᵍ[R] 𝒴` as a morphism `of R 𝒳 ⟶ of R 𝒴` in `CommSuperAlgCat R`. -/
@[expose]
def ofHom {X Y : Type v} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y]
    {𝒳 : ZMod 2 → Submodule R X} {𝒴 : ZMod 2 → Submodule R Y} [GradedAlgebra 𝒳] [GradedAlgebra 𝒴]
    [IsSuperCommutative 𝒳] [IsSuperCommutative 𝒴]
    (f : 𝒳 →ₐᵍ[R] 𝒴) : of R 𝒳 ⟶ of R 𝒴 := ⟨f⟩

/-- Definitional unfolding of `ofHom f`. -/
theorem ofHom_def {X Y : Type v} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y]
    {𝒳 : ZMod 2 → Submodule R X} {𝒴 : ZMod 2 → Submodule R Y} [GradedAlgebra 𝒳] [GradedAlgebra 𝒴]
    [IsSuperCommutative 𝒳] [IsSuperCommutative 𝒴]
    (f : 𝒳 →ₐᵍ[R] 𝒴) : ofHom f = ⟨f⟩ := rfl

/-- Extensionality for morphisms in `CommSuperAlgCat R` via their underlying `GradedAlgHom`. -/
@[ext] theorem hom_ext {A B : CommSuperAlgCat.{v} R} {f g : A ⟶ B} (h : f.hom = g.hom) :
    f = g := Hom.ext h

/-- Underlying graded algebra homomorphism of `𝟙 A` is `GradedAlgHom.id R A.grading`. -/
@[simp, grind =] theorem hom_id (A : CommSuperAlgCat.{v} R) :
    (𝟙 A : A ⟶ A).hom = GradedAlgHom.id R A.grading := rfl

/-- Underlying graded algebra homomorphism of `f ≫ g` is `g.hom.comp f.hom`. -/
@[simp, grind =] theorem hom_comp {A B C : CommSuperAlgCat.{v} R} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Underlying graded algebra homomorphism of `ofHom f` is `f`. -/
@[simp, grind =] theorem hom_ofHom {X Y : Type v} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y]
    {𝒳 : ZMod 2 → Submodule R X} {𝒴 : ZMod 2 → Submodule R Y} [GradedAlgebra 𝒳] [GradedAlgebra 𝒴]
    [IsSuperCommutative 𝒳] [IsSuperCommutative 𝒴]
    (f : 𝒳 →ₐᵍ[R] 𝒴) : (ofHom f).hom = f := rfl

/-- Construct an isomorphism `A ≅ B` in `CommSuperAlgCat R` from mutually inverse graded `R`-algebra
homomorphisms. -/
@[expose]
def isoMk {A B : CommSuperAlgCat.{v} R} (f : A.grading →ₐᵍ[R] B.grading)
    (g : B.grading →ₐᵍ[R] A.grading) (hfg : g.comp f = GradedAlgHom.id R A.grading)
    (hgf : f.comp g = GradedAlgHom.id R B.grading) : A ≅ B :=
  ⟨⟨f⟩, ⟨g⟩, hom_ext hfg, hom_ext hgf⟩

/-- Forward graded algebra homomorphism of `isoMk f g hfg hgf` is `f`. -/
@[simp, grind =] theorem isoMk_hom_hom {A B : CommSuperAlgCat.{v} R}
    (f : A.grading →ₐᵍ[R] B.grading) (g : B.grading →ₐᵍ[R] A.grading)
    (hfg : g.comp f = GradedAlgHom.id R A.grading)
    (hgf : f.comp g = GradedAlgHom.id R B.grading) : (isoMk f g hfg hgf).hom.hom = f := rfl

/-- Inverse graded algebra homomorphism of `isoMk f g hfg hgf` is `g`. -/
@[simp, grind =] theorem isoMk_inv_hom {A B : CommSuperAlgCat.{v} R}
    (f : A.grading →ₐᵍ[R] B.grading) (g : B.grading →ₐᵍ[R] A.grading)
    (hfg : g.comp f = GradedAlgHom.id R A.grading)
    (hgf : f.comp g = GradedAlgHom.id R B.grading) : (isoMk f g hfg hgf).inv.hom = g := rfl

/-- Any bijective morphism in `CommSuperAlgCat R` upgrades to an isomorphism in `CommSuperAlgCat R`.
-/
@[expose]
noncomputable def isoOfBijective {A B : CommSuperAlgCat.{v} R} (f : A ⟶ B)
    (hf : Function.Bijective f.hom) : A ≅ B :=
  let e : A ≃ₐ[R] B := AlgEquiv.ofBijective f.hom.toAlgHom hf
  have hmem_inv : ∀ ⦃i : ZMod 2⦄ ⦃y : B⦄, y ∈ B.grading i → e.symm y ∈ A.grading i := by
    intro i y hy
    have hproj : ∀ j : ZMod 2, f.hom (proj A.grading j (e.symm y)) ∈ B.grading j :=
      fun j ↦ GradedFunLike.map_mem f.hom (proj_mem A.grading j _)
    have hsum_img : f.hom (proj A.grading 0 (e.symm y)) +
        f.hom (proj A.grading 1 (e.symm y)) = y := by
      rw [← map_add, proj_zero_add_proj_one]; exact e.apply_symm_apply y
    have hmem_other : f.hom (proj A.grading (i + 1) (e.symm y)) ∈ B.grading i := by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show (0 : ZMod 2) + 1 = 1 from rfl, eq_sub_of_add_eq' hsum_img]
        exact (B.grading 0).sub_mem hy (hproj 0)
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, eq_sub_of_add_eq hsum_img]
        exact (B.grading 1).sub_mem hy (hproj 1)
    have hzero_img : f.hom (proj A.grading (i + 1) (e.symm y)) = 0 := by
      rw [← Submodule.mem_bot R, ← inf_eq_bot B.grading]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact ⟨hmem_other, hproj 1⟩
      · exact ⟨hproj 0, hmem_other⟩
    have hp_zero : proj A.grading (i + 1) (e.symm y) = 0 :=
      hf.1 (by rw [hzero_img, map_zero])
    have hsum := proj_zero_add_proj_one A.grading (e.symm y)
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [show (0 : ZMod 2) + 1 = 1 from rfl] at hp_zero
      rw [hp_zero, add_zero] at hsum; exact hsum ▸ proj_mem A.grading 0 _
    · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hp_zero
      rw [hp_zero, zero_add] at hsum; exact hsum ▸ proj_mem A.grading 1 _
  isoMk f.hom ⟨e.symm.toAlgHom, fun hy ↦ hmem_inv hy⟩
    (by ext a; exact e.symm_apply_apply a) (by ext b; exact e.apply_symm_apply b)

/-- Forward morphism of `isoOfBijective f hf` is `f`. -/
@[simp, grind =] theorem isoOfBijective_hom {A B : CommSuperAlgCat.{v} R} (f : A ⟶ B)
    (hf : Function.Bijective f.hom) : (isoOfBijective f hf).hom = f := rfl

/-- A morphism in `CommSuperAlgCat R` is an isomorphism if and only if its underlying function is
bijective. -/
theorem isIso_iff_bijective {A B : CommSuperAlgCat.{v} R} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f.hom := by
  refine ⟨fun _ ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(inv f).hom y,
      GradedAlgHom.congr_fun (congr_arg Hom.hom (IsIso.inv_hom_id f)) y⟩⟩,
    fun hf ↦ (isoOfBijective f hf).isIso_hom⟩
  have h1 := GradedAlgHom.congr_fun (congr_arg Hom.hom (IsIso.hom_inv_id f)) x
  have h2 := GradedAlgHom.congr_fun (congr_arg Hom.hom (IsIso.hom_inv_id f)) y
  simp only [hom_comp, hom_id, GradedAlgHom.comp_apply, GradedAlgHom.id_apply] at h1 h2
  rw [← h1, ← h2, hxy]

end CategoryStructure

/-! ### Even, purely even, and reduced body functors and the adjoint triple -/

section FunctorsAndAdjunctions
variable (R : Type u) [CommRing R]

/-- The even subalgebra functor `(-)_0 : CommSuperAlgCat R ⥤ CommAlgCat R` sending `A ↦ ↥(A_0)`. -/
@[expose]
def evenFunctor : CommSuperAlgCat.{v} R ⥤ CommAlgCat.{v} R where
  obj A := CommAlgCat.of R ↥(A.grading 0)
  map f := CommAlgCat.ofHom (PaperLib.GradedAlgHom.gradeZeroAlgHom f.hom)
  map_id _ := by ext1; exact PaperLib.GradedAlgHom.gradeZeroAlgHom_id
  map_comp f g := by ext1; exact PaperLib.GradedAlgHom.gradeZeroAlgHom_comp g.hom f.hom

/-- Object action of `evenFunctor R` sends `A` to `CommAlgCat.of R ↥(A.grading 0)`. -/
@[grind =] theorem evenFunctor_obj (A : CommSuperAlgCat.{v} R) :
    (evenFunctor.{v} R).obj A = CommAlgCat.of R ↥(A.grading 0) := rfl

/-- Morphism action of `evenFunctor R` restricts `f.hom` to degree `0`. -/
@[simp, grind =] theorem evenFunctor_map_hom {A B : CommSuperAlgCat.{v} R} (f : A ⟶ B) :
    ((evenFunctor.{v} R).map f).hom = PaperLib.GradedAlgHom.gradeZeroAlgHom f.hom := rfl

/-- The purely even inclusion functor `ι_ev : CommAlgCat R ⥤ CommSuperAlgCat R`. -/
@[expose]
def purelyEvenFunctor : CommAlgCat.{v} R ⥤ CommSuperAlgCat.{v} R where
  obj C := of R (purelyEvenGrading R C)
  map f := ofHom (Superalgebra.purelyEvenGradedAlgHom f.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Object action of `purelyEvenFunctor R` equips `C` with its purely even grading. -/
@[grind =] theorem purelyEvenFunctor_obj (C : CommAlgCat.{v} R) :
    (purelyEvenFunctor.{v} R).obj C = of R (purelyEvenGrading R C) := rfl

/-- Morphism action of `purelyEvenFunctor R` promotes `f.hom` to a purely even graded map. -/
@[simp, grind =] theorem purelyEvenFunctor_map_hom {C D : CommAlgCat.{v} R} (f : C ⟶ D) :
    ((purelyEvenFunctor.{v} R).map f).hom = Superalgebra.purelyEvenGradedAlgHom f.hom := rfl

/-- Full faithfulness witness for `purelyEvenFunctor R : CommAlgCat R ⥤ CommSuperAlgCat R`. -/
@[expose]
def purelyEvenFunctorFullyFaithful : (purelyEvenFunctor.{v} R).FullyFaithful :=
  ⟨fun g ↦ CommAlgCat.ofHom g.hom.toAlgHom, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

/-- `purelyEvenFunctor R` is full. -/
instance instFullPurelyEvenFunctor : (purelyEvenFunctor.{v} R).Full :=
  (purelyEvenFunctorFullyFaithful R).full

/-- `purelyEvenFunctor R` is faithful. -/
instance instFaithfulPurelyEvenFunctor : (purelyEvenFunctor.{v} R).Faithful :=
  (purelyEvenFunctorFullyFaithful R).faithful

/-- The reduced body functor `(-)_red : CommSuperAlgCat R ⥤ CommAlgCat R` sending
`A ↦ A ⧸ bodyIdeal A.grading`. -/
@[expose]
def bodyFunctor : CommSuperAlgCat.{v} R ⥤ CommAlgCat.{v} R where
  obj A := CommAlgCat.of R (A ⧸ bodyIdeal A.grading)
  map f := CommAlgCat.ofHom (Superalgebra.bodyQuotientAlgHom f.hom)
  map_id _ := by ext1; exact Superalgebra.bodyQuotientAlgHom_id
  map_comp f g := by ext1; exact Superalgebra.bodyQuotientAlgHom_comp g.hom f.hom

/-- Object action of `bodyFunctor R` sends `A` to `CommAlgCat.of R (A ⧸ bodyIdeal A.grading)`. -/
@[grind =] theorem bodyFunctor_obj (A : CommSuperAlgCat.{v} R) :
    (bodyFunctor.{v} R).obj A = CommAlgCat.of R (A ⧸ bodyIdeal A.grading) := rfl

/-- Morphism action of `bodyFunctor R` induces the body quotient homomorphism on `f.hom`. -/
@[simp, grind =] theorem bodyFunctor_map_hom {A B : CommSuperAlgCat.{v} R} (f : A ⟶ B) :
    ((bodyFunctor.{v} R).map f).hom = Superalgebra.bodyQuotientAlgHom f.hom := rfl

variable {R}

/-- Canonical Hom bijection `Hom(A / J_A, C) ≃ Hom(A, ι_ev(C))`. -/
@[expose]
def bodyPurelyEvenHomEquiv (A : CommSuperAlgCat.{v} R) (C : CommAlgCat.{v} R) :
    ((bodyFunctor R).obj A ⟶ C) ≃ (A ⟶ (purelyEvenFunctor R).obj C) :=
  ⟨fun f ↦ ⟨Superalgebra.gradedAlgHomOfBodyQuotient f.hom⟩,
    fun g ↦ CommAlgCat.ofHom (Superalgebra.bodyQuotientAlgHomOfPurelyEven g.hom),
    fun _ ↦ by ext1; exact AlgHom.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl,
    fun _ ↦ by ext; rfl⟩

/-- Forward evaluation of `bodyPurelyEvenHomEquiv A C` on underlying graded homomorphisms. -/
@[simp, grind =] theorem bodyPurelyEvenHomEquiv_apply_hom (A : CommSuperAlgCat.{v} R)
    (C : CommAlgCat.{v} R) (f : (bodyFunctor R).obj A ⟶ C) :
    (bodyPurelyEvenHomEquiv A C f).hom = Superalgebra.gradedAlgHomOfBodyQuotient f.hom := rfl

/-- Inverse evaluation of `bodyPurelyEvenHomEquiv A C` on underlying algebra homomorphisms. -/
@[simp, grind =] theorem bodyPurelyEvenHomEquiv_symm_apply_hom (A : CommSuperAlgCat.{v} R)
    (C : CommAlgCat.{v} R) (g : A ⟶ (purelyEvenFunctor R).obj C) :
    ((bodyPurelyEvenHomEquiv A C).symm g).hom =
      Superalgebra.bodyQuotientAlgHomOfPurelyEven g.hom := rfl

/-- Canonical Hom bijection `Hom(ι_ev(C), A) ≃ Hom(C, A_0)`. -/
@[expose]
def purelyEvenEvenHomEquiv (C : CommAlgCat.{v} R) (A : CommSuperAlgCat.{v} R) :
    ((purelyEvenFunctor R).obj C ⟶ A) ≃ (C ⟶ (evenFunctor R).obj A) :=
  ⟨fun g ↦ CommAlgCat.ofHom (Superalgebra.algHomToEvenOfPurelyEven g.hom),
    fun f ↦ ⟨Superalgebra.gradedAlgHomOfEven f.hom⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ by ext1; exact AlgHom.ext fun _ ↦ Subtype.ext rfl⟩

/-- Forward evaluation of `purelyEvenEvenHomEquiv C A` on underlying algebra homomorphisms. -/
@[simp, grind =] theorem purelyEvenEvenHomEquiv_apply_hom (C : CommAlgCat.{v} R)
    (A : CommSuperAlgCat.{v} R) (g : (purelyEvenFunctor R).obj C ⟶ A) :
    (purelyEvenEvenHomEquiv C A g).hom = Superalgebra.algHomToEvenOfPurelyEven g.hom := rfl

/-- Inverse evaluation of `purelyEvenEvenHomEquiv C A` on underlying graded homomorphisms. -/
@[simp, grind =] theorem purelyEvenEvenHomEquiv_symm_apply_hom (C : CommAlgCat.{v} R)
    (A : CommSuperAlgCat.{v} R) (f : C ⟶ (evenFunctor R).obj A) :
    ((purelyEvenEvenHomEquiv C A).symm f).hom = Superalgebra.gradedAlgHomOfEven f.hom := rfl

variable (R)

/-- Categorical adjunction `bodyFunctor R ⊣ purelyEvenFunctor R`. -/
@[expose]
def bodyPurelyEvenAdjunction : bodyFunctor.{v} R ⊣ purelyEvenFunctor.{v} R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := bodyPurelyEvenHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        ext1; exact AlgHom.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext; rfl }

/-- Hom-set equivalence of `bodyPurelyEvenAdjunction R` agrees with `bodyPurelyEvenHomEquiv`. -/
@[simp, grind =] theorem bodyPurelyEvenAdjunction_homEquiv_apply (A : CommSuperAlgCat.{v} R)
    (C : CommAlgCat.{v} R) (f : (bodyFunctor R).obj A ⟶ C) :
    (bodyPurelyEvenAdjunction R).homEquiv A C f = bodyPurelyEvenHomEquiv A C f := by
  simp [bodyPurelyEvenAdjunction]

/-- Categorical adjunction `purelyEvenFunctor R ⊣ evenFunctor R`. -/
@[expose]
def purelyEvenEvenAdjunction : purelyEvenFunctor.{v} R ⊣ evenFunctor.{v} R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := purelyEvenEvenHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext; rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext1; exact AlgHom.ext fun _ ↦ Subtype.ext rfl }

/-- Hom-set equivalence of `purelyEvenEvenAdjunction R` agrees with `purelyEvenEvenHomEquiv`. -/
@[simp, grind =] theorem purelyEvenEvenAdjunction_homEquiv_apply (C : CommAlgCat.{v} R)
    (A : CommSuperAlgCat.{v} R) (g : (purelyEvenFunctor R).obj C ⟶ A) :
    (purelyEvenEvenAdjunction R).homEquiv C A g = purelyEvenEvenHomEquiv C A g := by
  simp [purelyEvenEvenAdjunction]

end FunctorsAndAdjunctions

/-! ### Super-tensor binary coproducts and the Grassmann envelope functor -/

section CoproductsAndGrassmannEnvelope
variable {R : Type u} [CommRing R]

/-- The Koszul super-tensor product `A \hat{⊗}_R B` of two objects in `CommSuperAlgCat R`. -/
@[expose]
noncomputable def tensorObj (A B : CommSuperAlgCat.{v} R) : CommSuperAlgCat.{v} R :=
  of R (Superalgebra.SuperTensorProduct.grading A.grading B.grading)

/-- Definitional unfolding of `tensorObj A B`. -/
theorem tensorObj_def (A B : CommSuperAlgCat.{v} R) :
    tensorObj A B = of R (Superalgebra.SuperTensorProduct.grading A.grading B.grading) := rfl

/-- Left coproduct injection `A ⟶ tensorObj A B` sending `a ↦ a \hat{⊗} 1`. -/
@[expose]
noncomputable def inl (A B : CommSuperAlgCat.{v} R) : A ⟶ tensorObj A B :=
  ⟨Superalgebra.SuperTensorProduct.inl A.grading B.grading⟩

/-- Right coproduct injection `B ⟶ tensorObj A B` sending `b ↦ 1 \hat{⊗} b`. -/
@[expose]
noncomputable def inr (A B : CommSuperAlgCat.{v} R) : B ⟶ tensorObj A B :=
  ⟨Superalgebra.SuperTensorProduct.inr A.grading B.grading⟩

/-- Universal coproduct morphism `tensorObj A B ⟶ T` induced by `f : A ⟶ T` and `g : B ⟶ T`. -/
@[expose]
noncomputable def desc {A B T : CommSuperAlgCat.{v} R} (f : A ⟶ T) (g : B ⟶ T) :
    tensorObj A B ⟶ T := ⟨Superalgebra.SuperTensorProduct.lift f.hom g.hom⟩

/-- Underlying graded algebra homomorphism of `inl A B` is `SuperTensorProduct.inl`. -/
@[simp, grind =] theorem inl_hom (A B : CommSuperAlgCat.{v} R) :
    (inl A B).hom = Superalgebra.SuperTensorProduct.inl A.grading B.grading := rfl

/-- Underlying graded algebra homomorphism of `inr A B` is `SuperTensorProduct.inr`. -/
@[simp, grind =] theorem inr_hom (A B : CommSuperAlgCat.{v} R) :
    (inr A B).hom = Superalgebra.SuperTensorProduct.inr A.grading B.grading := rfl

/-- Underlying graded algebra homomorphism of `desc f g` is `SuperTensorProduct.lift f.hom g.hom`.
-/
@[simp, grind =] theorem desc_hom {A B T : CommSuperAlgCat.{v} R} (f : A ⟶ T) (g : B ⟶ T) :
    (desc f g).hom = Superalgebra.SuperTensorProduct.lift f.hom g.hom := rfl

/-- Left universal triangle `inl A B ≫ desc f g = f`. -/
@[simp, grind =] theorem inl_desc {A B T : CommSuperAlgCat.{v} R} (f : A ⟶ T) (g : B ⟶ T) :
    inl A B ≫ desc f g = f := hom_ext (Superalgebra.SuperTensorProduct.lift_comp_inl f.hom g.hom)

/-- Right universal triangle `inr A B ≫ desc f g = g`. -/
@[simp, grind =] theorem inr_desc {A B T : CommSuperAlgCat.{v} R} (f : A ⟶ T) (g : B ⟶ T) :
    inr A B ≫ desc f g = g := hom_ext (Superalgebra.SuperTensorProduct.lift_comp_inr f.hom g.hom)

/-- Morphism extensionality out of `tensorObj A B` via `inl A B` and `inr A B`. -/
theorem tensorObj_hom_ext {A B T : CommSuperAlgCat.{v} R} {h₁ h₂ : tensorObj A B ⟶ T}
    (hl : inl A B ≫ h₁ = inl A B ≫ h₂) (hr : inr A B ≫ h₁ = inr A B ≫ h₂) : h₁ = h₂ :=
  hom_ext (Superalgebra.SuperTensorProduct.hom_ext (congr_arg Hom.hom hl) (congr_arg Hom.hom hr))

/-- Explicit binary cofan exhibiting `tensorObj A B` with `inl A B` and `inr A B`. -/
@[expose]
noncomputable def binaryCofan (A B : CommSuperAlgCat.{v} R) : BinaryCofan A B :=
  BinaryCofan.mk (inl A B) (inr A B)

/-- Apex of `binaryCofan A B` is `tensorObj A B`. -/
@[simp, grind =] theorem binaryCofan_pt (A B : CommSuperAlgCat.{v} R) :
    (binaryCofan A B).pt = tensorObj A B := rfl

/-- Left injection of `binaryCofan A B` is `inl A B`. -/
@[simp, grind =] theorem binaryCofan_inl (A B : CommSuperAlgCat.{v} R) :
    (binaryCofan A B).inl = inl A B := rfl

/-- Right injection of `binaryCofan A B` is `inr A B`. -/
@[simp, grind =] theorem binaryCofan_inr (A B : CommSuperAlgCat.{v} R) :
    (binaryCofan A B).inr = inr A B := rfl

/-- The Koszul super-tensor cofan `binaryCofan A B` is a colimit cocone in `CommSuperAlgCat R`. -/
@[expose]
noncomputable def binaryCofanIsColimit (A B : CommSuperAlgCat.{v} R) :
    IsColimit (binaryCofan A B) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ desc f g) (fun f g ↦ inl_desc f g)
    (fun f g ↦ inr_desc f g) fun f g _ hm₁ hm₂ ↦
      tensorObj_hom_ext (hm₁.trans (inl_desc f g).symm) (hm₂.trans (inr_desc f g).symm)

/-- Every pair `(A, B)` in `CommSuperAlgCat R` admits a binary coproduct. -/
instance instHasBinaryCoproduct (A B : CommSuperAlgCat.{v} R) : HasBinaryCoproduct A B :=
  HasColimit.mk ⟨binaryCofan A B, binaryCofanIsColimit A B⟩

/-- `CommSuperAlgCat R` has all binary coproducts. -/
instance instHasBinaryCoproducts : HasBinaryCoproducts (CommSuperAlgCat.{v} R) :=
  hasBinaryCoproducts_of_hasColimit_pair (CommSuperAlgCat.{v} R)

/-- Functoriality of `tensorObj` in its first argument with a fixed right factor `G`. -/
@[expose]
noncomputable def tensorRightFunctor (G : CommSuperAlgCat.{v} R) :
    CommSuperAlgCat.{v} R ⥤ CommSuperAlgCat.{v} R where
  obj A := tensorObj A G
  map f := desc (f ≫ inl _ G) (inr _ G)
  map_id _ := tensorObj_hom_ext (by simp) (by simp)
  map_comp _ _ := tensorObj_hom_ext
    (by rw [← Category.assoc, inl_desc, Category.assoc, inl_desc, Category.assoc, inl_desc])
    (by rw [← Category.assoc, inr_desc, inr_desc, inr_desc])

/-- The `G`-Grassmann envelope functor `CommSuperAlgCat R ⥤ CommAlgCat R` sending
`A ↦ (A \hat{⊗}_R G)_0`. -/
@[expose]
noncomputable def grassmannEnvelopeFunctor (G : CommSuperAlgCat.{v} R) :
    CommSuperAlgCat.{v} R ⥤ CommAlgCat.{v} R := tensorRightFunctor G ⋙ evenFunctor R

/-- Definitional unfolding of `grassmannEnvelopeFunctor G`. -/
theorem grassmannEnvelopeFunctor_def (G : CommSuperAlgCat.{v} R) :
    grassmannEnvelopeFunctor G = tensorRightFunctor G ⋙ evenFunctor R := rfl

/-- Object action of `grassmannEnvelopeFunctor G` sends `A` to
`(evenFunctor R).obj (tensorObj A G)`. -/
@[grind =] theorem grassmannEnvelopeFunctor_obj (G A : CommSuperAlgCat.{v} R) :
    (grassmannEnvelopeFunctor G).obj A = (evenFunctor R).obj (tensorObj A G) := rfl

/-- Morphism action of `grassmannEnvelopeFunctor G` applies `evenFunctor R` to
`desc (f ≫ inl B G) (inr B G)`. -/
@[simp, grind =] theorem grassmannEnvelopeFunctor_map {G A B : CommSuperAlgCat.{v} R}
    (f : A ⟶ B) : (grassmannEnvelopeFunctor G).map f =
      (evenFunctor R).map (desc (f ≫ inl B G) (inr B G)) := rfl

end CoproductsAndGrassmannEnvelope

/-! ### Functor of points, Yoneda full faithfulness, and affine `(m | n)`-superspace -/

section FunctorOfPoints
variable (R : Type u) [CommRing R]

/-- Contravariant functor-of-points embedding `h^(-) : (CommSuperAlgCat R)ᵒᵖ ⥤
(CommSuperAlgCat R ⥤ Type v)` sending `op A` to `Hom(A, -)`. -/
@[expose]
def pointsFunctor : (CommSuperAlgCat.{v} R)ᵒᵖ ⥤ (CommSuperAlgCat.{v} R ⥤ Type v) := coyoneda

/-- Definitional unfolding of `pointsFunctor R` as `coyoneda`. -/
theorem pointsFunctor_def : pointsFunctor.{v} R = coyoneda := rfl

/-- Full faithfulness of the contravariant functor-of-points embedding `pointsFunctor R`. -/
@[expose]
def pointsFunctorFullyFaithful : (pointsFunctor.{v} R).FullyFaithful := Coyoneda.fullyFaithful

variable {R}

/-- Evaluation of `(pointsFunctor R).obj (op A)` on a test superalgebra `T` is `A ⟶ T`. -/
@[grind =] theorem pointsFunctor_obj_obj (A T : CommSuperAlgCat.{v} R) :
    ((pointsFunctor.{v} R).obj (op A)).obj T = (A ⟶ T) := rfl

/-- A covariant functor `F : CommSuperAlgCat R ⥤ Type v` is an affine `R`-superscheme if `F` is
corepresentable. -/
@[expose]
def IsAffineSuperscheme (F : CommSuperAlgCat.{v} R ⥤ Type v) : Prop := F.IsCorepresentable

/-- Unfolding equivalence `IsAffineSuperscheme F ↔ F.IsCorepresentable`. -/
@[simp, grind =] theorem isAffineSuperscheme_iff (F : CommSuperAlgCat.{v} R ⥤ Type v) :
    IsAffineSuperscheme F ↔ F.IsCorepresentable := Iff.rfl

/-- Every corepresentable functor of points `(pointsFunctor R).obj (op A)` is an affine
`R`-superscheme. -/
theorem isAffineSuperscheme_pointsFunctor_obj (A : CommSuperAlgCat.{v} R) :
    IsAffineSuperscheme ((pointsFunctor.{v} R).obj (op A)) := by
  rw [isAffineSuperscheme_iff, pointsFunctor_def]; infer_instance

/-- `pointsFunctor R` is full. -/
instance instFullPointsFunctor : (pointsFunctor.{v} R).Full := (pointsFunctorFullyFaithful R).full

/-- `pointsFunctor R` is faithful. -/
instance instFaithfulPointsFunctor : (pointsFunctor.{v} R).Faithful :=
  (pointsFunctorFullyFaithful R).faithful

/-- Coordinate-ring morphism `B ⟶ A` recovered from `Φ : h^A ⟹ h^B` via `Φ_A(𝟙 A)`. -/
@[expose]
def homOfPointsNatTrans {A B : CommSuperAlgCat.{v} R}
    (Φ : (pointsFunctor.{v} R).obj (op A) ⟶ (pointsFunctor.{v} R).obj (op B)) : B ⟶ A :=
  Φ.app A (𝟙 A)

/-- Definitional unfolding of `homOfPointsNatTrans Φ`. -/
theorem homOfPointsNatTrans_def {A B : CommSuperAlgCat.{v} R}
    (Φ : (pointsFunctor.{v} R).obj (op A) ⟶ (pointsFunctor.{v} R).obj (op B)) :
    homOfPointsNatTrans Φ = Φ.app A (𝟙 A) := rfl

/-- Recovering a morphism from `(pointsFunctor R).map f.op` returns `f`. -/
@[simp, grind =] theorem homOfPointsNatTrans_map {A B : CommSuperAlgCat.{v} R} (f : B ⟶ A) :
    homOfPointsNatTrans ((pointsFunctor.{v} R).map f.op) = f := Category.comp_id f

/-- Mapping `homOfPointsNatTrans Φ` through `pointsFunctor R` recovers `Φ`. -/
@[simp, grind =] theorem map_op_homOfPointsNatTrans {A B : CommSuperAlgCat.{v} R}
    (Φ : (pointsFunctor.{v} R).obj (op A) ⟶ (pointsFunctor.{v} R).obj (op B)) :
    (pointsFunctor.{v} R).map (homOfPointsNatTrans Φ).op = Φ :=
  (pointsFunctorFullyFaithful.{v} R).map_preimage Φ

/-- Contravariant Yoneda bijection `Nat(h^A, h^B) ≃ (B ⟶ A)` via `Φ ↦ Φ_A(𝟙 A)`. -/
@[expose]
def pointsNatTransEquiv (A B : CommSuperAlgCat.{v} R) :
    ((pointsFunctor.{v} R).obj (op A) ⟶ (pointsFunctor.{v} R).obj (op B)) ≃ (B ⟶ A) :=
  ⟨homOfPointsNatTrans, fun f ↦ (pointsFunctor.{v} R).map f.op,
    map_op_homOfPointsNatTrans, homOfPointsNatTrans_map⟩

/-- Forward evaluation of `pointsNatTransEquiv A B` is `homOfPointsNatTrans`. -/
@[simp, grind =] theorem pointsNatTransEquiv_apply {A B : CommSuperAlgCat.{v} R}
    (Φ : (pointsFunctor.{v} R).obj (op A) ⟶ (pointsFunctor.{v} R).obj (op B)) :
    pointsNatTransEquiv A B Φ = homOfPointsNatTrans Φ := rfl

/-- Inverse evaluation of `pointsNatTransEquiv A B` sends `f` to `(pointsFunctor R).map f.op`. -/
@[simp, grind =] theorem pointsNatTransEquiv_symm_apply {A B : CommSuperAlgCat.{v} R} (f : B ⟶ A) :
    (pointsNatTransEquiv A B).symm f = (pointsFunctor.{v} R).map f.op := rfl

/-- `homOfPointsNatTrans` sends the identity natural transformation to `𝟙 A`. -/
@[simp, grind =] theorem homOfPointsNatTrans_id (A : CommSuperAlgCat.{v} R) :
    homOfPointsNatTrans (𝟙 ((pointsFunctor.{v} R).obj (op A))) = 𝟙 A := rfl

/-- `homOfPointsNatTrans` reverses composition of natural transformations. -/
@[simp, grind =] theorem homOfPointsNatTrans_comp {A B C : CommSuperAlgCat.{v} R}
    (Φ : (pointsFunctor.{v} R).obj (op A) ⟶ (pointsFunctor.{v} R).obj (op B))
    (Ψ : (pointsFunctor.{v} R).obj (op B) ⟶ (pointsFunctor.{v} R).obj (op C)) :
    homOfPointsNatTrans (Φ ≫ Ψ) = homOfPointsNatTrans Ψ ≫ homOfPointsNatTrans Φ := by
  apply (pointsNatTransEquiv A C).symm.injective
  change (pointsFunctor.{v} R).map (homOfPointsNatTrans (Φ ≫ Ψ)).op =
    (pointsFunctor.{v} R).map (homOfPointsNatTrans Ψ ≫ homOfPointsNatTrans Φ).op
  rw [op_comp, Functor.map_comp, map_op_homOfPointsNatTrans, map_op_homOfPointsNatTrans,
    map_op_homOfPointsNatTrans]

/-- Reflection of isomorphisms along `pointsFunctor R`. -/
theorem isIso_of_isIso_pointsFunctor_map {A B : CommSuperAlgCat.{v} R} (f : B ⟶ A)
    [IsIso ((pointsFunctor.{v} R).map f.op)] : IsIso f := by
  have _ : IsIso f.op := isIso_of_fully_faithful (pointsFunctor.{v} R) f.op; exact isIso_of_op f

/-- Canonical bijection `(tensorObj A B ⟶ T) ≃ (A ⟶ T) × (B ⟶ T)` on `T`-points. -/
@[expose]
noncomputable def pointsTensorEquiv (A B T : CommSuperAlgCat.{v} R) :
    (tensorObj A B ⟶ T) ≃ (A ⟶ T) × (B ⟶ T) :=
  ⟨fun h ↦ (inl A B ≫ h, inr A B ≫ h), fun fg ↦ desc fg.1 fg.2,
    fun _ ↦ tensorObj_hom_ext (inl_desc _ _) (inr_desc _ _),
    fun fg ↦ Prod.ext (inl_desc fg.1 fg.2) (inr_desc fg.1 fg.2)⟩

/-- Forward evaluation of `pointsTensorEquiv A B T` restricts along `inl A B` and `inr A B`. -/
@[simp, grind =] theorem pointsTensorEquiv_apply (A B T : CommSuperAlgCat.{v} R)
    (h : tensorObj A B ⟶ T) : pointsTensorEquiv A B T h = (inl A B ≫ h, inr A B ≫ h) := rfl

/-- Inverse evaluation of `pointsTensorEquiv A B T` is `desc fg.1 fg.2`. -/
@[simp, grind =] theorem pointsTensorEquiv_symm_apply (A B T : CommSuperAlgCat.{v} R)
    (fg : (A ⟶ T) × (B ⟶ T)) : (pointsTensorEquiv A B T).symm fg = desc fg.1 fg.2 := rfl

/-- Product functor `h^A × h^B : CommSuperAlgCat R ⥤ Type v` sending `T ↦ (A ⟶ T) × (B ⟶ T)`. -/
@[expose]
def pointsProdFunctor (A B : CommSuperAlgCat.{v} R) : CommSuperAlgCat.{v} R ⥤ Type v where
  obj T := (A ⟶ T) × (B ⟶ T)
  map u := TypeCat.ofHom fun fg ↦ (fg.1 ≫ u, fg.2 ≫ u)

/-- Natural isomorphism `h^{A \hat{⊗}_R B} ≅ h^A × h^B` of functors `CommSuperAlgCat R ⥤ Type v`. -/
@[expose]
noncomputable def pointsTensorNatIso (A B : CommSuperAlgCat.{v} R) :
    (pointsFunctor.{v} R).obj (op (tensorObj A B)) ≅ pointsProdFunctor A B :=
  (Functor.CorepresentableBy.mk (homEquiv := fun {T} ↦ pointsTensorEquiv A B T)
    (homEquiv_comp := fun u h ↦ Prod.ext
      (Category.assoc (inl A B) h u).symm (Category.assoc (inr A B) h u).symm)).toIso

variable (R) in
/-- Negative witness for `IsAffineSuperscheme`: the constant empty functor is not corepresentable.
-/
theorem not_isAffineSuperscheme_const_pempty :
    ¬ IsAffineSuperscheme ((Functor.const (CommSuperAlgCat.{v} R)).obj PEmpty) := by
  rintro ⟨A, ⟨e⟩⟩; exact PEmpty.elim (e.homEquiv (𝟙 A))

end FunctorOfPoints

section AffineSuperspace
variable (R : Type u) [CommRing R]

/-- The affine `(m | n)`-superspace functor `𝔸_R^{m|n} : CommSuperAlgCat.{max u v} R ⥤
Type (max u v)` sending `T ↦ (m → ↥(T_0)) × (n → ↥(T_1))`. -/
@[expose]
def affineSuperspaceFunctor (m n : Type v) :
    CommSuperAlgCat.{max u v} R ⥤ Type (max u v) where
  obj T := (m → ↥(T.grading 0)) × (n → ↥(T.grading 1))
  map f := TypeCat.ofHom fun xy ↦
    (fun i ↦ PaperLib.GradedAlgHom.gradeZeroAlgHom f.hom (xy.1 i),
      fun j ↦ ⟨f.hom (xy.2 j), GradedFunLike.map_mem f.hom (xy.2 j).property⟩)

/-- Coordinate superalgebra `R[xᵢ : i ∈ m] \hat{⊗}_R Λ_R(Rⁿ)` of affine `(m | n)`-superspace. -/
@[expose]
noncomputable def affineSuperspaceCoord (m n : Type v) : CommSuperAlgCat.{max u v} R :=
  tensorObj ((purelyEvenFunctor R).obj (CommAlgCat.of R (MvPolynomial m R)))
    (of R (CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R))))

variable {R}

/-- Object evaluation of `affineSuperspaceFunctor R m n` at `T` is `(m → ↥(T_0)) × (n → ↥(T_1))`.
-/
@[grind =] theorem affineSuperspaceFunctor_obj (m n : Type v)
    (T : CommSuperAlgCat.{max u v} R) :
    (affineSuperspaceFunctor R m n).obj T = ((m → ↥(T.grading 0)) × (n → ↥(T.grading 1))) := rfl

/-- Canonical bijection between morphisms `ι_ev(R[xᵢ : i ∈ m]) ⟶ T` and `m → ↥(T.grading 0)`. -/
@[expose]
noncomputable def mvPolynomialPurelyEvenHomEquiv (m : Type v)
    (T : CommSuperAlgCat.{max u v} R) :
    ((purelyEvenFunctor R).obj (CommAlgCat.of R (MvPolynomial m R)) ⟶ T) ≃
      (m → ↥(T.grading 0)) :=
  (purelyEvenEvenHomEquiv (CommAlgCat.of R (MvPolynomial m R)) T).trans
    ⟨fun f i ↦ f.hom (MvPolynomial.X i), fun x ↦ CommAlgCat.ofHom (MvPolynomial.aeval x),
      fun _ ↦ by ext1; exact MvPolynomial.algHom_ext fun i ↦ MvPolynomial.aeval_X _ i,
      fun x ↦ funext fun i ↦ MvPolynomial.aeval_X x i⟩

/-- Corepresentability witness exhibiting `affineSuperspaceCoord R m n` as a corepresenting object
for `affineSuperspaceFunctor R m n` whenever `2` is invertible in `R` and `n` is finite. -/
@[expose]
noncomputable def affineSuperspaceCorepresentableBy [Invertible (2 : R)] (m n : Type v)
    [Fintype n] :
    (affineSuperspaceFunctor R m n).CorepresentableBy (affineSuperspaceCoord R m n) where
  homEquiv {T} :=
    let eHom : (of R (CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R))) ⟶ T) ≃
        (CliffordAlgebra.evenOdd (0 : QuadraticForm R (n → R)) →ₐᵍ[R] T.grading) :=
      ⟨fun g ↦ g.hom, fun φ ↦ ⟨φ⟩, fun g ↦ by cases g; rfl, fun _ ↦ rfl⟩
    (pointsTensorEquiv _ _ T).trans
      (Equiv.prodCongr (mvPolynomialPurelyEvenHomEquiv m T)
        (eHom.trans (Superalgebra.exteriorPiGradedAlgHomEquiv T.grading)))
  homEquiv_comp _ _ := Prod.ext (funext fun _ ↦ Subtype.ext rfl) (funext fun _ ↦ Subtype.ext rfl)

/-- Natural isomorphism `h^{R[xᵢ] \hat{⊗}_R Λ_R(Rⁿ)} ≅ 𝔸_R^{m|n}` when `2` is invertible in `R`. -/
@[expose]
noncomputable def affineSuperspaceNatIso [Invertible (2 : R)] (m n : Type v) [Fintype n] :
    (pointsFunctor.{max u v} R).obj (op (affineSuperspaceCoord R m n)) ≅
      affineSuperspaceFunctor R m n :=
  (affineSuperspaceCorepresentableBy m n).toIso

/-- When `2` is invertible in `R` and `n` is finite, `affineSuperspaceFunctor R m n` is an affine
`R`-superscheme. -/
theorem isAffineSuperscheme_affineSuperspaceFunctor [Invertible (2 : R)] (m n : Type v)
    [Finite n] : IsAffineSuperscheme (affineSuperspaceFunctor R m n) := by
  have _ : Fintype n := Fintype.ofFinite n
  exact (affineSuperspaceCorepresentableBy m n).isCorepresentable

end AffineSuperspace

/-! ### General linear supergroup functor `GL_{m|n}` and the Berezinian character -/

section GeneralLinearSupergroup
variable (R : Type u) [CommRing R]

/-- The even multiplicative group functor `𝔾_{m,ev} : CommSuperAlgCat R ⥤ GrpCat` sending
`T ↦ (↥(T_0))ˣ`. -/
@[expose]
def evenUnitsFunctor : CommSuperAlgCat.{v} R ⥤ GrpCat.{v} where
  obj T := GrpCat.of (↥(T.grading 0))ˣ
  map f := GrpCat.ofHom (Units.map (PaperLib.GradedAlgHom.gradeZeroAlgHom f.hom).toMonoidHom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Object evaluation of `evenUnitsFunctor R` sends `T` to `GrpCat.of (↥(T.grading 0))ˣ`. -/
@[grind =] theorem evenUnitsFunctor_obj (T : CommSuperAlgCat.{v} R) :
    (evenUnitsFunctor.{v} R).obj T = GrpCat.of (↥(T.grading 0))ˣ := rfl

/-- Morphism action of `evenUnitsFunctor R` maps even units via `f.hom.gradeZeroAlgHom`. -/
@[simp, grind =] theorem evenUnitsFunctor_map_hom {A B : CommSuperAlgCat.{v} R} (f : A ⟶ B) :
    ((evenUnitsFunctor.{v} R).map f).hom =
      Units.map (PaperLib.GradedAlgHom.gradeZeroAlgHom f.hom).toMonoidHom := rfl

/-- The general linear supergroup functor `GL_{m|n} : CommSuperAlgCat.{max v w} R ⥤
GrpCat.{max v w}` sending `T` to the group `(EvenSupermatrix T.grading m n)ˣ` of invertible even
`(m | n) × (m | n)` block supermatrices over `T`. -/
@[expose]
def generalLinearSupergroupFunctor (m n : Type w) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    CommSuperAlgCat.{max v w} R ⥤ GrpCat.{max v w} where
  obj T := GrpCat.of (Superalgebra.EvenSupermatrix T.grading m n)ˣ
  map f := GrpCat.ofHom (Units.map (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom).toMonoidHom)
  map_id T := by
    apply GrpCat.hom_ext
    rw [GrpCat.hom_ofHom, GrpCat.hom_id, hom_id, Superalgebra.EvenSupermatrix.mapGradedAlgHom_id]
    ext u : 1; exact Units.ext rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    rw [GrpCat.hom_ofHom, GrpCat.hom_comp, GrpCat.hom_ofHom, GrpCat.hom_ofHom, hom_comp,
      Superalgebra.EvenSupermatrix.mapGradedAlgHom_comp]
    ext u : 1; exact Units.ext rfl

/-- Object evaluation of `generalLinearSupergroupFunctor R m n` at `T` is
`GrpCat.of (EvenSupermatrix T.grading m n)ˣ`. -/
@[grind =] theorem generalLinearSupergroupFunctor_obj (m n : Type w)
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (T : CommSuperAlgCat.{max v w} R) :
    (generalLinearSupergroupFunctor.{w, v} R m n).obj T =
      GrpCat.of (Superalgebra.EvenSupermatrix T.grading m n)ˣ := rfl

/-- Morphism action of `generalLinearSupergroupFunctor R m n` maps supermatrix units via
`EvenSupermatrix.mapGradedAlgHom f.hom`. -/
@[simp, grind =] theorem generalLinearSupergroupFunctor_map_hom (m n : Type w)
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A B : CommSuperAlgCat.{max v w} R} (f : A ⟶ B) :
    ((generalLinearSupergroupFunctor.{w, v} R m n).map f).hom =
      Units.map (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom).toMonoidHom := rfl

/-- When `2` is invertible in `R`, the Berezinian defines a natural transformation of group-valued
functors `Ber : GL_{m|n} ⟹ 𝔾_{m,ev}`. -/
@[expose]
noncomputable def berezinianNatTrans [Invertible (2 : R)] (m n : Type w)
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    generalLinearSupergroupFunctor.{w, v} R m n ⟶ evenUnitsFunctor.{max v w} R where
  app T := GrpCat.ofHom (Superalgebra.EvenSupermatrix.berezinianHom (𝒜 := T.grading) (m := m)
    (n := n))
  naturality {A _} f :=
    GrpCat.hom_ext <| MonoidHom.ext fun (u : (Superalgebra.EvenSupermatrix A.grading m n)ˣ) ↦
      Units.ext <| Superalgebra.EvenSupermatrix.berezinian_mapGradedAlgHom f.hom
        (Superalgebra.EvenSupermatrix.isUnit_iff.mp u.isUnit).2

/-- Component of `berezinianNatTrans R m n` at `T` is `GrpCat.ofHom EvenSupermatrix.berezinianHom`.
-/
@[simp, grind =] theorem berezinianNatTrans_app [Invertible (2 : R)] (m n : Type w)
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (T : CommSuperAlgCat.{max v w} R) :
    (berezinianNatTrans.{w, v} R m n).app T =
      GrpCat.ofHom (Superalgebra.EvenSupermatrix.berezinianHom (𝒜 := T.grading) (m := m)
        (n := n)) := rfl

/-- `[Nontrivial]` witness: over any commutative ring `R` with `[Nontrivial R]` and
`[Invertible (2 : R)]`, the Berezinian character `berezinianNatTrans R Unit Unit`
on `GL_{1|1}` is nontrivial (not equal to the constant-`1` group homomorphism on
`ExteriorAlgebra R (R × R)`). -/
theorem berezinianNatTrans_app_exteriorProd_ne_one [Nontrivial R] [Invertible (2 : R)] :
    (berezinianNatTrans.{0, u} R Unit Unit).app
      (of R (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)))) ≠ 1 := by
  intro h1
  obtain ⟨u, hu_eq⟩ := Superalgebra.isUnit_grassmannSupermatrix R
  have happ : (Superalgebra.EvenSupermatrix.berezinianHom u :
      ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)) 0)) = 1 :=
    congr_arg Units.val (DFunLike.congr_fun (congr_arg GrpCat.Hom.hom h1) u)
  rw [Superalgebra.EvenSupermatrix.coe_berezinianHom, hu_eq,
    Superalgebra.berezinian_grassmannSupermatrix] at happ
  exact grassmannTheta01Even_ne_zero R (sub_eq_self.mp happ)

/-- Concrete `ℚ` specialization: the Berezinian character `berezinianNatTrans ℚ Unit Unit` on
`GL_{1|1}` is nontrivial. -/
theorem berezinianNatTrans_ne_one_rat :
    ∃ _ : Invertible (2 : ℚ),
      (berezinianNatTrans.{0, 0} ℚ Unit Unit).app
        (of ℚ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℚ × ℚ)))) ≠ 1 :=
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  ⟨inferInstance, berezinianNatTrans_app_exteriorProd_ne_one ℚ⟩

end GeneralLinearSupergroup

/-! ### Characteristic-`2` sharpness witnesses -/

section CharTwoSharpness

private lemma zmod_two_eq_zero_of_mul_self {x : ZMod 2} (h : x * x = 0) : x = 0 := by
  revert x h; decide

/-- Characteristic-`2` sharpness: over `ZMod 2`, every morphism `Λ_{𝔽₂}(𝔽₂) ⟶ 𝔽₂[ℤ/2ℤ]` in
`CommSuperAlgCat (ZMod 2)` sends the odd generator to `0`, so the Hom type is a `Subsingleton`. -/
theorem subsingleton_exterior_hom_zmod_two :
    Subsingleton
      (of (ZMod 2) (CliffordAlgebra.evenOdd (0 : QuadraticForm (ZMod 2) (ZMod 2))) ⟶
        of (ZMod 2) (AddMonoidAlgebra.grade (ZMod 2) (M := ZMod 2))) := by
  refine ⟨fun f g ↦ ?_⟩
  have hzero : ∀ h : of (ZMod 2) (CliffordAlgebra.evenOdd (0 : QuadraticForm (ZMod 2) (ZMod 2))) ⟶
      of (ZMod 2) (AddMonoidAlgebra.grade (ZMod 2) (M := ZMod 2)),
      h.hom (ExteriorAlgebra.ι (ZMod 2) 1) = 0 := fun h ↦ by
    obtain ⟨rh, hrh⟩ := (AddMonoidAlgebra.mem_grade_iff' (ZMod 2) 1 _).mp
      (GradedFunLike.map_mem h.hom (CliffordAlgebra.ι_mem_evenOdd_one _ 1))
    change AddMonoidAlgebra.single 1 rh = _ at hrh
    have hsq : h.hom (ExteriorAlgebra.ι (ZMod 2) 1) * h.hom (ExteriorAlgebra.ι (ZMod 2) 1) = 0 := by
      rw [← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
    rw [← hrh, AddMonoidAlgebra.single_mul_single, show (1 : ZMod 2) + 1 = 0 by decide,
      AddMonoidAlgebra.single_eq_zero] at hsq
    rw [← hrh, zmod_two_eq_zero_of_mul_self hsq, AddMonoidAlgebra.single_zero]
  ext1; apply GradedAlgHom.coe_toAlgHom_injective; apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext_ring
  change f.hom (ExteriorAlgebra.ι (ZMod 2) 1) = g.hom (ExteriorAlgebra.ι (ZMod 2) 1)
  rw [hzero f, hzero g]

/-- Characteristic-`2` sharpness: over `ZMod 2`, there is no bijection between
`Hom_{CommSuperAlgCat (ZMod 2)}(Λ_{𝔽₂}(𝔽₂), 𝔽₂[ℤ/2ℤ])` and `𝔽₂[ℤ/2ℤ]_1`, showing that
`[Invertible (2 : R)]` in `affineSuperspaceCorepresentableBy` cannot be omitted. -/
theorem isEmpty_exterior_hom_equiv_odd_zmod_two :
    IsEmpty
      ((of (ZMod 2) (CliffordAlgebra.evenOdd (0 : QuadraticForm (ZMod 2) (ZMod 2))) ⟶
          of (ZMod 2) (AddMonoidAlgebra.grade (ZMod 2) (M := ZMod 2))) ≃
        ↥(AddMonoidAlgebra.grade (ZMod 2) (M := ZMod 2) 1)) := by
  refine ⟨fun e ↦ ?_⟩
  let g1 : ↥(AddMonoidAlgebra.grade (ZMod 2) (M := ZMod 2) 1) :=
    ⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single_mem_grade 1 1⟩
  have hg1_ne : g1 ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun x : AddMonoidAlgebra (ZMod 2) (ZMod 2) ↦ x.coeff 1)
      (congr_arg Subtype.val h)
    change (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ZMod 2)).coeff 1 =
      (0 : AddMonoidAlgebra (ZMod 2) (ZMod 2)).coeff 1 at hc
    simp at hc
  exact hg1_ne (e.symm.injective (subsingleton_exterior_hom_zmod_two.elim _ _))

end CharTwoSharpness

end CommSuperAlgCat

end PaperLib
