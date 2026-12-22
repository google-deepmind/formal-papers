module

public import PaperLib.Algebra.NonAssociative.RotaBaxter.PostLie
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Lie Biderivations, Symmetric Biderivations, and $A_{BD}$-Structures

Let `R` be a commutative ring, `L` a Lie `R`-algebra, and `M` a Lie `L`-module. An `R`-bilinear map
`φ : L →ₗ[R] L →ₗ[R] M` is a *Lie biderivation* (`LieBiderivation R L M`) if it is a Lie derivation
in both its right and left arguments:
* `φ x ⁅y, z⁆ = ⁅y, φ x z⁆ - ⁅z, φ x y⁆`,
* `φ ⁅y, z⁆ x = ⁅y, φ z x⁆ - ⁅z, φ y x⁆`.

This module develops the foundational carrier and structural API for module-valued Lie
biderivations, symmetric biderivations, algebras of biderivation type ($A_{BD}$-structures), and
commutative post-Lie algebra structures (CPA-structures):
1. Bundled `LieBiderivation R L M` with `FunLike`, coercion to `L →ₗ[R] L →ₗ[R] M`, `AddCommGroup`,
   `Module R`, partial derivations `leftDerivation` and `rightDerivation`, argument flip `flip`
   (`flipLinearEquiv`), and the adjoint bracket biderivation `adBracket R L`.
2. Symmetric Lie biderivations (`LieBiderivation.IsSymm`, `LieBiderivation.symmSubmodule`),
   $A_{BD}$-structures (`LieBiderivation.IsABDStructure`), and CPA-structures
   (`LieBiderivation.IsCPAStructure`), together with the equivalence
   `isABDStructure_iff_isSymm` identifying $A_{BD}$-structures on `L` with symmetric adjoint-valued
   Lie biderivations.
3. Extension of scalars `LieBiderivation.baseChange` along any commutative `R`-algebra `A`,
   preservation of symmetry and $A_{BD}$-structures, and faithfulness `baseChange_ne_zero` over
   fields into nontrivial commutative algebras.
4. Transport along Lie algebra and Lie module equivalences (`LieBiderivation.congr`,
   `LieBiderivation.congrEquiv`, and `LieBiderivation.IsABDStructure.congr`).
5. Concrete witnesses over `ℚ`: `adBracket ℚ (sl (Fin 2) ℚ)` is nonzero and not symmetric, while
   field multiplication on the `1`-dimensional abelian Lie algebra `AbelianLie ℚ` is a nonzero
   CPA-structure and hence a nonzero $A_{BD}$-structure.

## Main declarations

* `LieBiderivation`, `LieBiderivation.leftDerivation`, `LieBiderivation.rightDerivation`,
  `LieBiderivation.flip`, `LieBiderivation.flipLinearEquiv`, `LieBiderivation.adBracket`.
* `LieBiderivation.IsSymm`, `LieBiderivation.isSymm_iff`, `LieBiderivation.symmSubmodule`.
* `LieBiderivation.IsABDStructure`, `LieBiderivation.isABDStructure_def`,
  `LieBiderivation.isABDStructure_iff_isSymm`, `LieBiderivation.IsABDStructure.toLieBiderivation`,
  `LieBiderivation.IsSymm.isABDStructure`.
* `LieBiderivation.IsCPAStructure`, `LieBiderivation.isCPAStructure_def`,
  `LieBiderivation.IsCPAStructure.isABDStructure`.
* `LieBiderivation.baseChange`, `LieBiderivation.baseChange_tmul`,
  `LieBiderivation.IsSymm.baseChange`, `LieBiderivation.baseChange_ne_zero`,
  `LieBiderivation.IsABDStructure.baseChange`.
* `LieBiderivation.congr`, `LieBiderivation.congrEquiv`,
  `LieBiderivation.IsABDStructure.congr`.
* `LieBiderivation.adBracket_sl_fin_two_ne_zero`,
  `LieBiderivation.not_isSymm_adBracket_sl_fin_two`,
  `LieBiderivation.abelianLieRatMul`, `LieBiderivation.isCPAStructure_abelianLieRatMul`,
  `LieBiderivation.isABDStructure_abelianLieRatMul`, `LieBiderivation.abelianLieRatMul_ne_zero`.

## References

* Ignacio Bajo, Saïd Benayadi, Hassan Oubba, *Non-existence of symmetric biderivations on
  finite-dimensional perfect Lie algebras*, arXiv:2503.13059 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped TensorProduct

/-- A *Lie biderivation* from a Lie `R`-algebra `L` with values in an `L`-module `M` is an
`R`-bilinear map `φ : L →ₗ[R] L →ₗ[R] M` that satisfies the Lie derivation Leibniz rule in both its
right and left arguments. -/
structure LieBiderivation (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    extends L →ₗ[R] L →ₗ[R] M where
  /-- Right-argument Lie derivation rule `φ x ⁅y, z⁆ = ⁅y, φ x z⁆ - ⁅z, φ x y⁆`. -/
  protected apply_lie_right' (x y z : L) :
    toLinearMap x ⁅y, z⁆ = ⁅y, toLinearMap x z⁆ - ⁅z, toLinearMap x y⁆
  /-- Left-argument Lie derivation rule `φ ⁅y, z⁆ x = ⁅y, φ z x⁆ - ⁅z, φ y x⁆`. -/
  protected apply_lie_left' (y z x : L) :
    toLinearMap ⁅y, z⁆ x = ⁅y, toLinearMap z x⁆ - ⁅z, toLinearMap y x⁆

/-- The underlying `R`-bilinear map `L →ₗ[R] L →ₗ[R] M` of a `LieBiderivation`. -/
add_decl_doc LieBiderivation.toLinearMap

namespace LieBiderivation

/-! ### 1. Carrier API, module structure, partial derivations, flip, and adjoint bracket -/

section Basic

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Function-like coercion sending `φ : LieBiderivation R L M` to `L → L →ₗ[R] M`. -/
instance instFunLike : FunLike (LieBiderivation R L M) L (L →ₗ[R] M) where
  coe φ := φ.toLinearMap
  coe_injective φ₁ φ₂ h := by
    cases φ₁; cases φ₂; congr
    exact DFunLike.coe_injective h

/-- `LieBiderivation R L M` is an `R`-linear map class from `L` to `L →ₗ[R] M`. -/
instance instLinearMapClass : LinearMapClass (LieBiderivation R L M) R L (L →ₗ[R] M) where
  map_add φ := φ.toLinearMap.map_add'
  map_smulₛₗ φ := φ.toLinearMap.map_smul

attribute [coe] toLinearMap

/-- Coercion from `LieBiderivation R L M` to `L →ₗ[R] L →ₗ[R] M`. -/
instance instCoeToLinearMap : Coe (LieBiderivation R L M) (L →ₗ[R] L →ₗ[R] M) :=
  ⟨toLinearMap⟩

@[simp, norm_cast]
theorem coe_coe (φ : LieBiderivation R L M) :
    ⇑(φ : L →ₗ[R] L →ₗ[R] M) = φ := rfl

@[simp]
theorem coe_mk (f : L →ₗ[R] L →ₗ[R] M) (hr hl) :
    ((⟨f, hr, hl⟩ : LieBiderivation R L M) : L →ₗ[R] L →ₗ[R] M) = f := rfl

@[simp, grind =]
theorem mk_apply (f : L →ₗ[R] L →ₗ[R] M) (hr hl) (x y : L) :
    (⟨f, hr, hl⟩ : LieBiderivation R L M) x y = f x y := rfl

/-- Coercion to `L →ₗ[R] L →ₗ[R] M` is injective. -/
theorem toLinearMap_injective :
    Function.Injective ((↑) : LieBiderivation R L M → L →ₗ[R] L →ₗ[R] M) := by
  intro φ₁ φ₂ h
  cases φ₁; cases φ₂; congr

/-- Two Lie biderivations are equal if and only if they agree on all pairs of elements. -/
@[ext]
theorem ext {φ₁ φ₂ : LieBiderivation R L M} (h : ∀ x y : L, φ₁ x y = φ₂ x y) : φ₁ = φ₂ :=
  toLinearMap_injective (LinearMap.ext₂ h)

theorem congr_fun₂ {φ₁ φ₂ : LieBiderivation R L M} (h : φ₁ = φ₂) (x y : L) :
    φ₁ x y = φ₂ x y :=
  h ▸ rfl

/-- Right Leibniz rule `φ x ⁅y, z⁆ = ⁅y, φ x z⁆ - ⁅z, φ x y⁆`. -/
@[simp, grind =]
theorem apply_lie_right (φ : LieBiderivation R L M) (x y z : L) :
    φ x ⁅y, z⁆ = ⁅y, φ x z⁆ - ⁅z, φ x y⁆ :=
  φ.apply_lie_right' x y z

/-- Left Leibniz rule `φ ⁅y, z⁆ x = ⁅y, φ z x⁆ - ⁅z, φ y x⁆`. -/
@[simp, grind =]
theorem apply_lie_left (φ : LieBiderivation R L M) (y z x : L) :
    φ ⁅y, z⁆ x = ⁅y, φ z x⁆ - ⁅z, φ y x⁆ :=
  φ.apply_lie_left' y z x

@[grind =]
theorem map_add_left (φ : LieBiderivation R L M) (x₁ x₂ y : L) :
    φ (x₁ + x₂) y = φ x₁ y + φ x₂ y := by
  simp

@[grind =]
theorem map_smul_left (φ : LieBiderivation R L M) (r : R) (x y : L) :
    φ (r • x) y = r • φ x y := by
  simp

@[grind =]
theorem map_zero_left (φ : LieBiderivation R L M) (y : L) :
    φ 0 y = 0 := by
  simp

@[grind =]
theorem map_neg_left (φ : LieBiderivation R L M) (x y : L) :
    φ (-x) y = -φ x y := by
  simp

@[grind =]
theorem map_sub_left (φ : LieBiderivation R L M) (x₁ x₂ y : L) :
    φ (x₁ - x₂) y = φ x₁ y - φ x₂ y := by
  simp

/-- Zero Lie biderivation. -/
instance instZero : Zero (LieBiderivation R L M) where
  zero :=
    { toLinearMap := 0
      apply_lie_right' := fun _ _ _ ↦ by simp
      apply_lie_left' := fun _ _ _ ↦ by simp }

/-- Inhabited instance via the zero Lie biderivation. -/
instance instInhabited : Inhabited (LieBiderivation R L M) := ⟨0⟩

@[simp, norm_cast]
theorem coe_zero : ((0 : LieBiderivation R L M) : L →ₗ[R] L →ₗ[R] M) = 0 := rfl

@[simp, grind =]
theorem zero_apply (x : L) : (0 : LieBiderivation R L M) x = 0 := rfl

/-- Pointwise sum of two Lie biderivations. -/
instance instAdd : Add (LieBiderivation R L M) where
  add φ ψ :=
    { toLinearMap := (φ : L →ₗ[R] L →ₗ[R] M) + (ψ : L →ₗ[R] L →ₗ[R] M)
      apply_lie_right' := fun x y z ↦ by
        simp only [LinearMap.add_apply, coe_coe, apply_lie_right, lie_add, add_sub_add_comm]
      apply_lie_left' := fun y z x ↦ by
        simp only [LinearMap.add_apply, coe_coe, apply_lie_left, lie_add, add_sub_add_comm] }

@[simp, norm_cast]
theorem coe_add (φ ψ : LieBiderivation R L M) :
    ((φ + ψ : LieBiderivation R L M) : L →ₗ[R] L →ₗ[R] M) =
      (φ : L →ₗ[R] L →ₗ[R] M) + (ψ : L →ₗ[R] L →ₗ[R] M) := rfl

@[simp, grind =]
theorem add_apply (φ ψ : LieBiderivation R L M) (x : L) : (φ + ψ) x = φ x + ψ x := rfl

/-- Pointwise negation of a Lie biderivation. -/
instance instNeg : Neg (LieBiderivation R L M) where
  neg φ :=
    { toLinearMap := -(φ : L →ₗ[R] L →ₗ[R] M)
      apply_lie_right' := fun x y z ↦ by
        simp only [LinearMap.neg_apply, coe_coe, apply_lie_right, lie_neg]
        abel
      apply_lie_left' := fun y z x ↦ by
        simp only [LinearMap.neg_apply, coe_coe, apply_lie_left, lie_neg]
        abel }

@[simp, norm_cast]
theorem coe_neg (φ : LieBiderivation R L M) :
    ((-φ : LieBiderivation R L M) : L →ₗ[R] L →ₗ[R] M) = -(φ : L →ₗ[R] L →ₗ[R] M) := rfl

@[simp, grind =]
theorem neg_apply (φ : LieBiderivation R L M) (x : L) : (-φ) x = -φ x := rfl

/-- Pointwise difference of two Lie biderivations. -/
instance instSub : Sub (LieBiderivation R L M) where
  sub φ ψ :=
    { toLinearMap := (φ : L →ₗ[R] L →ₗ[R] M) - (ψ : L →ₗ[R] L →ₗ[R] M)
      apply_lie_right' := fun x y z ↦ by
        simp only [LinearMap.sub_apply, coe_coe, apply_lie_right, lie_sub, sub_sub_sub_comm]
      apply_lie_left' := fun y z x ↦ by
        simp only [LinearMap.sub_apply, coe_coe, apply_lie_left, lie_sub, sub_sub_sub_comm] }

@[simp, norm_cast]
theorem coe_sub (φ ψ : LieBiderivation R L M) :
    ((φ - ψ : LieBiderivation R L M) : L →ₗ[R] L →ₗ[R] M) =
      (φ : L →ₗ[R] L →ₗ[R] M) - (ψ : L →ₗ[R] L →ₗ[R] M) := rfl

@[simp, grind =]
theorem sub_apply (φ ψ : LieBiderivation R L M) (x : L) : (φ - ψ) x = φ x - ψ x := rfl

/-- Scalar action of a monoid `S` commuting with `R` and the `L`-bracket on `M`. -/
instance instSMul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    [LieDerivation.SMulBracketCommClass S L M] : SMul S (LieBiderivation R L M) where
  smul c φ :=
    { toLinearMap := c • (φ : L →ₗ[R] L →ₗ[R] M)
      apply_lie_right' := fun x y z ↦ by
        simp only [LinearMap.smul_apply, coe_coe, apply_lie_right, smul_sub,
          LieDerivation.SMulBracketCommClass.smul_bracket_comm]
      apply_lie_left' := fun y z x ↦ by
        simp only [LinearMap.smul_apply, coe_coe, apply_lie_left, smul_sub,
          LieDerivation.SMulBracketCommClass.smul_bracket_comm] }

@[simp, norm_cast]
theorem coe_smul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    [LieDerivation.SMulBracketCommClass S L M] (c : S) (φ : LieBiderivation R L M) :
    ((c • φ : LieBiderivation R L M) : L →ₗ[R] L →ₗ[R] M) =
      c • (φ : L →ₗ[R] L →ₗ[R] M) := rfl

@[simp, grind =]
theorem smul_apply {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    [LieDerivation.SMulBracketCommClass S L M] (c : S) (φ : LieBiderivation R L M) (x : L) :
    (c • φ) x = c • φ x := rfl

/-- Additive commutative group structure on `LieBiderivation R L M`. -/
instance instAddCommGroup : AddCommGroup (LieBiderivation R L M) :=
  toLinearMap_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion to `L →ₗ[R] L →ₗ[R] M` bundled as an additive monoid homomorphism. -/
def coeAddMonoidHom : LieBiderivation R L M →+ (L →ₗ[R] L →ₗ[R] M) where
  toFun := toLinearMap
  map_zero' := coe_zero
  map_add' := coe_add

@[simp, grind =]
theorem coeAddMonoidHom_apply (φ : LieBiderivation R L M) :
    coeAddMonoidHom φ = (φ : L →ₗ[R] L →ₗ[R] M) := rfl

/-- `S`-module structure on `LieBiderivation R L M` (in particular for `S = R`). -/
instance instModule {S : Type*} [Semiring S] [Module S M] [SMulCommClass R S M]
    [LieDerivation.SMulBracketCommClass S L M] : Module S (LieBiderivation R L M) :=
  Function.Injective.module S coeAddMonoidHom toLinearMap_injective coe_smul

variable (R L M) in
/-- The `R`-linear embedding of `LieBiderivation R L M` into `L →ₗ[R] L →ₗ[R] M`. -/
def coeLinearMap : LieBiderivation R L M →ₗ[R] (L →ₗ[R] L →ₗ[R] M) where
  toFun := toLinearMap
  map_add' := coe_add
  map_smul' := coe_smul

@[simp, grind =]
theorem coeLinearMap_apply (φ : LieBiderivation R L M) :
    coeLinearMap R L M φ = (φ : L →ₗ[R] L →ₗ[R] M) := rfl

/-- Fixing the first argument `x : L` of `φ` yields the Lie derivation `y ↦ φ x y` (`L_x^φ`). -/
def leftDerivation (φ : LieBiderivation R L M) (x : L) : LieDerivation R L M where
  toLinearMap := φ x
  leibniz' y z := φ.apply_lie_right x y z

theorem leftDerivation_def (φ : LieBiderivation R L M) (x : L) :
    (φ.leftDerivation x : L →ₗ[R] M) = φ x := rfl

@[simp, grind =]
theorem leftDerivation_apply (φ : LieBiderivation R L M) (x y : L) :
    φ.leftDerivation x y = φ x y := rfl

/-- Fixing the second argument `x : L` of `φ` yields the Lie derivation `y ↦ φ y x` (`R_x^φ`). -/
def rightDerivation (φ : LieBiderivation R L M) (x : L) : LieDerivation R L M where
  toLinearMap := (φ : L →ₗ[R] L →ₗ[R] M).flip x
  leibniz' y z := φ.apply_lie_left y z x

theorem rightDerivation_def (φ : LieBiderivation R L M) (x : L) :
    (φ.rightDerivation x : L →ₗ[R] M) = (φ : L →ₗ[R] L →ₗ[R] M).flip x := rfl

@[simp, grind =]
theorem rightDerivation_apply (φ : LieBiderivation R L M) (x y : L) :
    φ.rightDerivation x y = φ y x := rfl

/-- Transposing the two arguments of a Lie biderivation produces a Lie biderivation. -/
def flip (φ : LieBiderivation R L M) : LieBiderivation R L M where
  toLinearMap := (φ : L →ₗ[R] L →ₗ[R] M).flip
  apply_lie_right' x y z := φ.apply_lie_left y z x
  apply_lie_left' y z x := φ.apply_lie_right x y z

theorem flip_def (φ : LieBiderivation R L M) :
    (φ.flip : L →ₗ[R] L →ₗ[R] M) = (φ : L →ₗ[R] L →ₗ[R] M).flip := rfl

@[simp, grind =]
theorem flip_apply (φ : LieBiderivation R L M) (x y : L) :
    φ.flip x y = φ y x := rfl

@[simp]
theorem flip_flip (φ : LieBiderivation R L M) : φ.flip.flip = φ := rfl

variable (R L M) in
/-- Argument transposition as an `R`-linear equivalence on `LieBiderivation R L M`. -/
def flipLinearEquiv : LieBiderivation R L M ≃ₗ[R] LieBiderivation R L M where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem flipLinearEquiv_apply (φ : LieBiderivation R L M) :
    flipLinearEquiv R L M φ = φ.flip := rfl

@[simp]
theorem flipLinearEquiv_symm :
    (flipLinearEquiv R L M).symm = flipLinearEquiv R L M := rfl

end Basic

section Adjoint

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- On the adjoint module `M = L`, the right Leibniz rule takes the standard derivation form
`φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆`. -/
theorem apply_lie_right_eq_add (φ : LieBiderivation R L L) (x y z : L) :
    φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆ := by
  rw [φ.apply_lie_right x y z, sub_eq_add_neg, lie_skew, add_comm]

/-- On the adjoint module `M = L`, the left Leibniz rule takes the standard derivation form
`φ ⁅x, y⁆ z = ⁅φ x z, y⁆ + ⁅x, φ y z⁆`. -/
theorem apply_lie_left_eq_add (φ : LieBiderivation R L L) (x y z : L) :
    φ ⁅x, y⁆ z = ⁅φ x z, y⁆ + ⁅x, φ y z⁆ := by
  rw [φ.apply_lie_left x y z, sub_eq_add_neg, lie_skew, add_comm]

variable (R L) in
/-- The Lie bracket `(x, y) ↦ ⁅x, y⁆` as a canonical adjoint-valued Lie biderivation on `L`. -/
def adBracket : LieBiderivation R L L where
  toLinearMap := LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  apply_lie_right' x y z := by
    simp only [LinearMap.mk₂_apply]
    rw [leibniz_lie x y z, ← lie_skew ⁅x, y⁆ z]
    abel
  apply_lie_left' y z x := by
    simp only [LinearMap.mk₂_apply]
    rw [leibniz_lie y z x]
    abel

variable (R L) in
theorem adBracket_def :
    (adBracket R L : L →ₗ[R] L →ₗ[R] L) =
      LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul := rfl

@[simp, grind =]
theorem adBracket_apply (x y : L) : adBracket R L x y = ⁅x, y⁆ := rfl

end Adjoint

/-! ### 2. Symmetric biderivations, $A_{BD}$-structures, and CPA-structures -/

section SymmetricAndABD

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- A Lie biderivation `φ : LieBiderivation R L M` is *symmetric* if `φ x y = φ y x` for all
`x, y : L`. -/
def IsSymm (φ : LieBiderivation R L M) : Prop :=
  ∀ x y : L, φ x y = φ y x

theorem isSymm_def (φ : LieBiderivation R L M) :
    φ.IsSymm = ∀ x y : L, φ x y = φ y x := rfl

@[simp, grind =]
theorem isSymm_iff {φ : LieBiderivation R L M} :
    φ.IsSymm ↔ ∀ x y : L, φ x y = φ y x := Iff.rfl

/-- Symmetry is equivalent to being fixed by `LieBiderivation.flip`. -/
theorem isSymm_iff_flip_eq {φ : LieBiderivation R L M} :
    φ.IsSymm ↔ φ.flip = φ :=
  ⟨fun h ↦ ext fun x y ↦ (h x y).symm, fun h x y ↦ (congr_fun₂ h x y).symm⟩

/-- For a symmetric Lie biderivation, the left and right partial derivations coincide. -/
theorem IsSymm.rightDerivation_eq_leftDerivation {φ : LieBiderivation R L M}
    (hφ : φ.IsSymm) (x : L) :
    φ.rightDerivation x = φ.leftDerivation x :=
  LieDerivation.ext fun y ↦ hφ y x

/-- The zero Lie biderivation is symmetric. -/
theorem isSymm_zero : (0 : LieBiderivation R L M).IsSymm :=
  fun _ _ ↦ rfl

/-- Symmetry is closed under addition. -/
theorem IsSymm.add {φ ψ : LieBiderivation R L M} (hφ : φ.IsSymm) (hψ : ψ.IsSymm) :
    (φ + ψ).IsSymm :=
  fun x y ↦ by simp [hφ x y, hψ x y]

/-- Symmetry is closed under negation. -/
theorem IsSymm.neg {φ : LieBiderivation R L M} (hφ : φ.IsSymm) : (-φ).IsSymm :=
  fun x y ↦ by simp [hφ x y]

/-- Symmetry is closed under subtraction. -/
theorem IsSymm.sub {φ ψ : LieBiderivation R L M} (hφ : φ.IsSymm) (hψ : ψ.IsSymm) :
    (φ - ψ).IsSymm :=
  fun x y ↦ by simp [hφ x y, hψ x y]

/-- Symmetry is closed under scalar multiplication. -/
theorem IsSymm.smul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    [LieDerivation.SMulBracketCommClass S L M] (c : S) {φ : LieBiderivation R L M}
    (hφ : φ.IsSymm) : (c • φ).IsSymm :=
  fun x y ↦ by simp [hφ x y]

/-- Flipping preserves symmetry. -/
theorem IsSymm.flip {φ : LieBiderivation R L M} (hφ : φ.IsSymm) : φ.flip.IsSymm :=
  fun x y ↦ hφ y x

variable (R L M) in
/-- The `R`-submodule of symmetric Lie biderivations inside `LieBiderivation R L M`. -/
def symmSubmodule : Submodule R (LieBiderivation R L M) where
  carrier := {φ | φ.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' hφ hψ := IsSymm.add hφ hψ
  smul_mem' r _ hφ := IsSymm.smul r hφ

theorem symmSubmodule_def :
    (symmSubmodule R L M : Set (LieBiderivation R L M)) = {φ | φ.IsSymm} := rfl

@[simp, grind =]
theorem mem_symmSubmodule_iff {φ : LieBiderivation R L M} :
    φ ∈ symmSubmodule R L M ↔ φ.IsSymm := Iff.rfl

/-- An *$A_{BD}$-structure* (algebra-of-biderivation-type structure) on a Lie `R`-algebra `L` is a
commutative `R`-bilinear product `φ : L →ₗ[R] L →ₗ[R] L` whose left multiplications are Lie
derivations: `(∀ x y, φ x y = φ y x) ∧ ∀ x y z, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆`. -/
def IsABDStructure (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y : L, φ x y = φ y x) ∧ ∀ x y z : L, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆

theorem isABDStructure_def (φ : L →ₗ[R] L →ₗ[R] L) :
    IsABDStructure φ =
      ((∀ x y : L, φ x y = φ y x) ∧ ∀ x y z : L, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆) := rfl

@[simp, grind =]
theorem isABDStructure_iff {φ : L →ₗ[R] L →ₗ[R] L} :
    IsABDStructure φ ↔
      (∀ x y : L, φ x y = φ y x) ∧ ∀ x y z : L, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆ := Iff.rfl

/-- Symmetry of an $A_{BD}$-structure. -/
theorem IsABDStructure.symm {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsABDStructure φ) (x y : L) :
    φ x y = φ y x :=
  hφ.1 x y

/-- Left-multiplication Leibniz identity of an $A_{BD}$-structure. -/
theorem IsABDStructure.apply_lie {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsABDStructure φ) (x y z : L) :
    φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆ :=
  hφ.2 x y z

/-- Package an $A_{BD}$-structure `φ : L →ₗ[R] L →ₗ[R] L` as a bundled `LieBiderivation R L L`. -/
def IsABDStructure.toLieBiderivation {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsABDStructure φ) :
    LieBiderivation R L L where
  toLinearMap := φ
  apply_lie_right' x y z := by
    rw [hφ.2 x y z, ← lie_skew (φ x y) z]
    abel
  apply_lie_left' y z x := by
    rw [hφ.1 ⁅y, z⁆ x, hφ.2 x y z, hφ.1 x y, hφ.1 x z, ← lie_skew (φ y x) z]
    abel

@[simp]
theorem IsABDStructure.coe_toLieBiderivation {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsABDStructure φ) :
    (hφ.toLieBiderivation : L →ₗ[R] L →ₗ[R] L) = φ := rfl

@[simp, grind =]
theorem IsABDStructure.toLieBiderivation_apply {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsABDStructure φ) (x y : L) :
    hφ.toLieBiderivation x y = φ x y := rfl

/-- The `LieBiderivation` attached to an $A_{BD}$-structure is symmetric. -/
theorem IsABDStructure.isSymm_toLieBiderivation {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsABDStructure φ) :
    hφ.toLieBiderivation.IsSymm :=
  hφ.1

/-- Every symmetric adjoint-valued Lie biderivation defines an $A_{BD}$-structure on `L`. -/
theorem IsSymm.isABDStructure {φ : LieBiderivation R L L} (hφ : φ.IsSymm) :
    IsABDStructure (φ : L →ₗ[R] L →ₗ[R] L) :=
  ⟨hφ, φ.apply_lie_right_eq_add⟩

/-- An `R`-bilinear map `φ : L →ₗ[R] L →ₗ[R] L` is an $A_{BD}$-structure if and only if it is the
underlying bilinear map of a symmetric `LieBiderivation R L L`. -/
theorem isABDStructure_iff_exists_isSymm {φ : L →ₗ[R] L →ₗ[R] L} :
    IsABDStructure φ ↔ ∃ ψ : LieBiderivation R L L, ψ.IsSymm ∧ (ψ : L →ₗ[R] L →ₗ[R] L) = φ :=
  ⟨fun h ↦ ⟨h.toLieBiderivation, h.isSymm_toLieBiderivation, rfl⟩,
    fun ⟨_, hψ, h⟩ ↦ h ▸ hψ.isABDStructure⟩

/-- For a bundled `LieBiderivation R L L`, its underlying bilinear map is an $A_{BD}$-structure if
and only if the biderivation is symmetric. -/
theorem isABDStructure_iff_isSymm {φ : LieBiderivation R L L} :
    IsABDStructure (φ : L →ₗ[R] L →ₗ[R] L) ↔ φ.IsSymm :=
  ⟨fun h ↦ h.1, IsSymm.isABDStructure⟩

/-- The zero bilinear map is an $A_{BD}$-structure. -/
theorem isABDStructure_zero : IsABDStructure (0 : L →ₗ[R] L →ₗ[R] L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- A *commutative post-Lie algebra structure* (*CPA-structure*) on a Lie `R`-algebra `L` is an
`R`-bilinear product `φ : L →ₗ[R] L →ₗ[R] L` that is commutative, acts by Lie derivations on the
left, and satisfies `φ ⁅x, y⁆ z = φ x (φ y z) - φ y (φ x z)`. -/
def IsCPAStructure (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y : L, φ x y = φ y x) ∧
    (∀ x y z : L, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆) ∧
    (∀ x y z : L, φ ⁅x, y⁆ z = φ x (φ y z) - φ y (φ x z))

theorem isCPAStructure_def (φ : L →ₗ[R] L →ₗ[R] L) :
    IsCPAStructure φ =
      ((∀ x y : L, φ x y = φ y x) ∧
        (∀ x y z : L, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆) ∧
        (∀ x y z : L, φ ⁅x, y⁆ z = φ x (φ y z) - φ y (φ x z))) := rfl

@[simp, grind =]
theorem isCPAStructure_iff {φ : L →ₗ[R] L →ₗ[R] L} :
    IsCPAStructure φ ↔
      (∀ x y : L, φ x y = φ y x) ∧
        (∀ x y z : L, φ x ⁅y, z⁆ = ⁅φ x y, z⁆ + ⁅y, φ x z⁆) ∧
        (∀ x y z : L, φ ⁅x, y⁆ z = φ x (φ y z) - φ y (φ x z)) := Iff.rfl

/-- Every CPA-structure on `L` is an $A_{BD}$-structure on `L`. -/
theorem IsCPAStructure.isABDStructure {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsCPAStructure φ) :
    IsABDStructure φ :=
  ⟨hφ.1, hφ.2.1⟩

/-- The zero bilinear map is a CPA-structure. -/
theorem isCPAStructure_zero : IsCPAStructure (0 : L →ₗ[R] L →ₗ[R] L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

end SymmetricAndABD

/-! ### 3. Extension of scalars along commutative algebras -/

section BaseChange

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

variable (A : Type*) [CommRing A] [Algebra R A]

/-- Extension of scalars of a Lie biderivation `φ : LieBiderivation R L M` along any commutative
`R`-algebra `A`, producing an `A`-bilinear Lie biderivation on `A ⊗[R] L` with values in
`A ⊗[R] M` characterized by `baseChange A φ (a ⊗ₜ x) (b ⊗ₜ y) = (a * b) ⊗ₜ φ x y`. -/
noncomputable def baseChange (φ : LieBiderivation R L M) :
    LieBiderivation A (A ⊗[R] L) (A ⊗[R] M) where
  toLinearMap := LinearMap.BilinMap.baseChange A (φ : L →ₗ[R] L →ₗ[R] M)
  apply_lie_right' u v w := by
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | tmul b y =>
        induction w using TensorProduct.inductionOn with
        | tmul c z =>
          simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.BilinMap.baseChange_tmul,
            coe_coe, φ.apply_lie_right x y z, TensorProduct.tmul_sub]
          rw [show a * (b * c) = b * (a * c) by ring, show c * (a * b) = b * (a * c) by ring]
        | add w₁ w₂ hw₁ hw₂ =>
          simp only [lie_add, map_add, hw₁, hw₂, add_lie, sub_add_sub_comm]
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [add_lie, map_add, hv₁, hv₂, lie_add, sub_add_sub_comm]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, LinearMap.add_apply, hu₁, hu₂, lie_add, add_sub_add_comm]
  apply_lie_left' v w u := by
    induction v using TensorProduct.inductionOn with
    | tmul b y =>
      induction w using TensorProduct.inductionOn with
      | tmul c z =>
        induction u using TensorProduct.inductionOn with
        | tmul a x =>
          simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.BilinMap.baseChange_tmul,
            coe_coe, φ.apply_lie_left y z x, TensorProduct.tmul_sub]
          rw [show b * c * a = b * (c * a) by ring, show c * (b * a) = b * (c * a) by ring]
        | add u₁ u₂ hu₁ hu₂ =>
          simp only [map_add, hu₁, hu₂, lie_add, add_sub_add_comm]
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [lie_add, map_add, LinearMap.add_apply, hw₁, hw₂, add_lie, sub_add_sub_comm]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [add_lie, map_add, LinearMap.add_apply, hv₁, hv₂, lie_add, sub_add_sub_comm]

theorem baseChange_def (φ : LieBiderivation R L M) :
    (φ.baseChange A : (A ⊗[R] L) →ₗ[A] (A ⊗[R] L) →ₗ[A] (A ⊗[R] M)) =
      LinearMap.BilinMap.baseChange A (φ : L →ₗ[R] L →ₗ[R] M) := rfl

@[simp]
theorem coe_baseChange (φ : LieBiderivation R L M) :
    (φ.baseChange A : (A ⊗[R] L) →ₗ[A] (A ⊗[R] L) →ₗ[A] (A ⊗[R] M)) =
      LinearMap.BilinMap.baseChange A (φ : L →ₗ[R] L →ₗ[R] M) := rfl

/-- Evaluation of `LieBiderivation.baseChange` on pure tensors. -/
@[simp, grind =]
theorem baseChange_tmul (φ : LieBiderivation R L M) (a b : A) (x y : L) :
    φ.baseChange A (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = (a * b) ⊗ₜ[R] φ x y := rfl

@[simp]
theorem baseChange_zero : (0 : LieBiderivation R L M).baseChange A = 0 := by
  ext u v
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y => simp
    | add _ _ hv₁ hv₂ => simp [hv₁, hv₂]
  | add _ _ hu₁ hu₂ => simp [hu₁, hu₂]

@[simp]
theorem baseChange_add (φ ψ : LieBiderivation R L M) :
    (φ + ψ).baseChange A = φ.baseChange A + ψ.baseChange A := by
  ext u v
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | tmul b y => simp [TensorProduct.tmul_add]
    | add _ _ hv₁ hv₂ => simp [hv₁, hv₂, add_add_add_comm]
  | add _ _ hu₁ hu₂ => simp [hu₁, hu₂, add_add_add_comm]

variable {A} in
/-- Extension of scalars preserves symmetry of Lie biderivations. -/
theorem IsSymm.baseChange {φ : LieBiderivation R L M} (hφ : φ.IsSymm) :
    (φ.baseChange A).IsSymm :=
  LinearMap.BilinMap.baseChange_isSymm hφ

variable {A} in
/-- Extension of scalars along any commutative `R`-algebra `A` carries an $A_{BD}$-structure on `L`
to an $A_{BD}$-structure on `A ⊗[R] L`. -/
theorem IsABDStructure.baseChange {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsABDStructure φ) :
    IsABDStructure (LinearMap.BilinMap.baseChange A φ) := by
  have h := (hφ.isSymm_toLieBiderivation.baseChange (A := A)).isABDStructure
  rwa [coe_baseChange, hφ.coe_toLieBiderivation] at h

end BaseChange

section BaseChangeField

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Over a field `K`, scalar extension of a nonzero Lie biderivation along any nontrivial
commutative `K`-algebra `A` remains nonzero. -/
theorem baseChange_ne_zero (A : Type*) [CommRing A] [Nontrivial A] [Algebra K A]
    {φ : LieBiderivation K L M} (hφ : φ ≠ 0) :
    φ.baseChange A ≠ 0 := by
  intro h0
  apply hφ
  ext x y
  have hker : LinearMap.ker (Algebra.linearMap K A) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K A))
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K A) hker
  have h1 : f 1 = 1 := by
    simpa using LinearMap.congr_fun hf (1 : K)
  have hxy := congr_fun₂ h0 ((1 : A) ⊗ₜ[K] x) ((1 : A) ⊗ₜ[K] y)
  simp only [baseChange_tmul, one_mul, zero_apply, LinearMap.zero_apply] at hxy
  have hret := congrArg ((TensorProduct.lid K M).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id)
    hxy
  simpa [h1] using hret

end BaseChangeField

/-! ### 4. Transport along Lie algebra and Lie module equivalences -/

section Transport

variable {R L L' M M' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']

/-- Transport a Lie biderivation across a Lie algebra equivalence `e : L ≃ₗ⁅R⁆ L'` and an
`e`-compatible `R`-linear equivalence `f : M ≃ₗ[R] M'` (`∀ x m, f ⁅x, m⁆ = ⁅e x, f m⁆`). -/
def congrEquiv (e : L ≃ₗ⁅R⁆ L') (f : M ≃ₗ[R] M')
    (hf : ∀ (x : L) (m : M), f ⁅x, m⁆ = ⁅e x, f m⁆) :
    LieBiderivation R L M ≃ₗ[R] LieBiderivation R L' M' :=
  have hsymm : ∀ (x' : L') (m' : M'), f.symm ⁅x', m'⁆ = ⁅e.symm x', f.symm m'⁆ := fun x' m' ↦
    f.injective <| by rw [f.apply_symm_apply, hf, e.apply_symm_apply, f.apply_symm_apply]
  { toFun := fun φ ↦
      { toLinearMap :=
          (LinearEquiv.arrowCongr e.toLinearEquiv f).toLinearMap ∘ₗ
            (φ : L →ₗ[R] L →ₗ[R] M) ∘ₗ e.symm.toLinearEquiv.toLinearMap
        apply_lie_right' := fun x y z ↦ by
          change f (φ (e.symm x) (e.symm ⁅y, z⁆)) =
            ⁅y, f (φ (e.symm x) (e.symm z))⁆ - ⁅z, f (φ (e.symm x) (e.symm y))⁆
          rw [e.symm.map_lie y z, φ.apply_lie_right, map_sub, hf, hf,
            e.apply_symm_apply, e.apply_symm_apply]
        apply_lie_left' := fun y z x ↦ by
          change f (φ (e.symm ⁅y, z⁆) (e.symm x)) =
            ⁅y, f (φ (e.symm z) (e.symm x))⁆ - ⁅z, f (φ (e.symm y) (e.symm x))⁆
          rw [e.symm.map_lie y z, φ.apply_lie_left, map_sub, hf, hf,
            e.apply_symm_apply, e.apply_symm_apply] }
    invFun := fun ψ ↦
      { toLinearMap :=
          (LinearEquiv.arrowCongr e.symm.toLinearEquiv f.symm).toLinearMap ∘ₗ
            (ψ : L' →ₗ[R] L' →ₗ[R] M') ∘ₗ e.toLinearEquiv.toLinearMap
        apply_lie_right' := fun x y z ↦ by
          change f.symm (ψ (e x) (e ⁅y, z⁆)) =
            ⁅y, f.symm (ψ (e x) (e z))⁆ - ⁅z, f.symm (ψ (e x) (e y))⁆
          rw [e.map_lie y z, ψ.apply_lie_right, map_sub, hsymm, hsymm,
            e.symm_apply_apply, e.symm_apply_apply]
        apply_lie_left' := fun y z x ↦ by
          change f.symm (ψ (e ⁅y, z⁆) (e x)) =
            ⁅y, f.symm (ψ (e z) (e x))⁆ - ⁅z, f.symm (ψ (e y) (e x))⁆
          rw [e.map_lie y z, ψ.apply_lie_left, map_sub, hsymm, hsymm,
            e.symm_apply_apply, e.symm_apply_apply] }
    left_inv := fun φ ↦ by
      ext x y
      change f.symm (f (φ (e.symm (e x)) (e.symm (e y)))) = φ x y
      rw [f.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
    right_inv := fun ψ ↦ by
      ext x' y'
      change f (f.symm (ψ (e (e.symm x')) (e (e.symm y')))) = ψ x' y'
      rw [f.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    map_add' := fun φ ψ ↦ by
      ext x' y'
      change f ((φ + ψ) (e.symm x') (e.symm y')) =
        f (φ (e.symm x') (e.symm y')) + f (ψ (e.symm x') (e.symm y'))
      simp
    map_smul' := fun r φ ↦ by
      ext x' y'
      change f ((r • φ) (e.symm x') (e.symm y')) = r • f (φ (e.symm x') (e.symm y'))
      simp }

@[simp, grind =]
theorem congrEquiv_apply (e : L ≃ₗ⁅R⁆ L') (f : M ≃ₗ[R] M')
    (hf : ∀ (x : L) (m : M), f ⁅x, m⁆ = ⁅e x, f m⁆)
    (φ : LieBiderivation R L M) (x' y' : L') :
    congrEquiv e f hf φ x' y' = f (φ (e.symm x') (e.symm y')) := rfl

@[simp, grind =]
theorem congrEquiv_symm_apply (e : L ≃ₗ⁅R⁆ L') (f : M ≃ₗ[R] M')
    (hf : ∀ (x : L) (m : M), f ⁅x, m⁆ = ⁅e x, f m⁆)
    (ψ : LieBiderivation R L' M') (x y : L) :
    (congrEquiv e f hf).symm ψ x y = f.symm (ψ (e x) (e y)) := rfl

/-- `LieBiderivation.congrEquiv` preserves symmetry of Lie biderivations. -/
theorem IsSymm.congrEquiv (e : L ≃ₗ⁅R⁆ L') (f : M ≃ₗ[R] M')
    (hf : ∀ (x : L) (m : M), f ⁅x, m⁆ = ⁅e x, f m⁆)
    {φ : LieBiderivation R L M} (hφ : φ.IsSymm) :
    (LieBiderivation.congrEquiv e f hf φ).IsSymm :=
  fun x' y' ↦ by simp [hφ (e.symm x') (e.symm y')]

/-- Transport adjoint-valued Lie biderivations along a Lie algebra equivalence `e : L ≃ₗ⁅R⁆ L'`. -/
def congr (e : L ≃ₗ⁅R⁆ L') :
    LieBiderivation R L L ≃ₗ[R] LieBiderivation R L' L' :=
  congrEquiv e e.toLinearEquiv e.map_lie

@[simp, grind =]
theorem congr_apply (e : L ≃ₗ⁅R⁆ L') (φ : LieBiderivation R L L) (x' y' : L') :
    congr e φ x' y' = e (φ (e.symm x') (e.symm y')) := rfl

@[simp, grind =]
theorem congr_symm_apply (e : L ≃ₗ⁅R⁆ L') (ψ : LieBiderivation R L' L') (x y : L) :
    (congr e).symm ψ x y = e.symm (ψ (e x) (e y)) := rfl

/-- `LieBiderivation.congr` preserves symmetry of adjoint-valued Lie biderivations. -/
theorem IsSymm.congr (e : L ≃ₗ⁅R⁆ L') {φ : LieBiderivation R L L} (hφ : φ.IsSymm) :
    (LieBiderivation.congr e φ).IsSymm :=
  hφ.congrEquiv e e.toLinearEquiv e.map_lie

/-- Transporting an $A_{BD}$-structure along a Lie algebra equivalence `e : L ≃ₗ⁅R⁆ L'` yields an
$A_{BD}$-structure on `L'`. -/
theorem IsABDStructure.congr (e : L ≃ₗ⁅R⁆ L') {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsABDStructure φ) :
    IsABDStructure
      ((LinearEquiv.arrowCongr e.toLinearEquiv e.toLinearEquiv).toLinearMap ∘ₗ
        φ ∘ₗ e.symm.toLinearEquiv.toLinearMap) :=
  ((hφ.isSymm_toLieBiderivation).congr e).isABDStructure

end Transport

/-! ### 5. Concrete witnesses on $\mathfrak{sl}_2(\mathbb{Q})$ and `AbelianLie ℚ` -/

section Witnesses

open LieAlgebra.SpecialLinear

/-- On `sl (Fin 2) ℚ`, the adjoint bracket Lie biderivation `adBracket ℚ (sl (Fin 2) ℚ)` is
nonzero. -/
theorem adBracket_sl_fin_two_ne_zero :
    adBracket ℚ (sl (Fin 2) ℚ) ≠ 0 := by
  intro h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hef := congrArg (fun X : sl (Fin 2) ℚ ↦ X.val 0 0)
    (congr_fun₂ h (single 0 1 h01 (1 : ℚ)) (single 1 0 h01.symm (1 : ℚ)))
  simp only [adBracket_apply, zero_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    Matrix.zero_apply, sl_bracket, val_single, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.single_apply] at hef
  norm_num at hef

/-- On `sl (Fin 2) ℚ`, the adjoint bracket Lie biderivation `adBracket ℚ (sl (Fin 2) ℚ)` is not
symmetric. -/
theorem not_isSymm_adBracket_sl_fin_two :
    ¬ (adBracket ℚ (sl (Fin 2) ℚ)).IsSymm := by
  intro hsymm
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hef := congrArg (fun X : sl (Fin 2) ℚ ↦ X.val 0 0)
    (hsymm (single 0 1 h01 (1 : ℚ)) (single 1 0 h01.symm (1 : ℚ)))
  simp only [adBracket_apply, sl_bracket, val_single, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.single_apply] at hef
  norm_num at hef

/-- Field multiplication `(x, y) ↦ x * y` transferred to the `1`-dimensional abelian Lie algebra
`AbelianLie ℚ` as a `ℚ`-bilinear product. -/
def abelianLieRatMul : AbelianLie ℚ →ₗ[ℚ] AbelianLie ℚ →ₗ[ℚ] AbelianLie ℚ :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ AbelianLie.ofAbelian (AbelianLie.ofAbelian.symm x * AbelianLie.ofAbelian.symm y))
    (fun x y z ↦ add_mul (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y)
      (AbelianLie.ofAbelian.symm z))
    (fun c x y ↦ smul_mul_assoc c (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y))
    (fun x y z ↦ mul_add (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y)
      (AbelianLie.ofAbelian.symm z))
    (fun c x y ↦ mul_smul_comm c (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y))

theorem abelianLieRatMul_def :
    abelianLieRatMul = LinearMap.mk₂ ℚ
      (fun x y ↦ AbelianLie.ofAbelian (AbelianLie.ofAbelian.symm x * AbelianLie.ofAbelian.symm y))
      (fun x y z ↦ add_mul (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y)
        (AbelianLie.ofAbelian.symm z))
      (fun c x y ↦ smul_mul_assoc c (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y))
      (fun x y z ↦ mul_add (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y)
        (AbelianLie.ofAbelian.symm z))
      (fun c x y ↦ mul_smul_comm c (AbelianLie.ofAbelian.symm x) (AbelianLie.ofAbelian.symm y)) :=
  rfl

@[simp, grind =]
theorem symm_abelianLieRatMul_apply (x y : AbelianLie ℚ) :
    AbelianLie.ofAbelian.symm (abelianLieRatMul x y) =
      AbelianLie.ofAbelian.symm x * AbelianLie.ofAbelian.symm y := rfl

/-- Field multiplication on `AbelianLie ℚ` is a CPA-structure. -/
theorem isCPAStructure_abelianLieRatMul : IsCPAStructure abelianLieRatMul := by
  refine ⟨fun x y ↦ AbelianLie.ofAbelian.symm.injective ?_,
    fun x y z ↦ AbelianLie.ofAbelian.symm.injective ?_,
    fun x y z ↦ AbelianLie.ofAbelian.symm.injective ?_⟩
  · simp [mul_comm]
  · simp only [AbelianLie.lie_eq_zero, map_zero, zero_add]
  · simp only [AbelianLie.lie_eq_zero, map_zero]
    change (0 : ℚ) = AbelianLie.ofAbelian.symm x *
        (AbelianLie.ofAbelian.symm y * AbelianLie.ofAbelian.symm z) -
      AbelianLie.ofAbelian.symm y *
        (AbelianLie.ofAbelian.symm x * AbelianLie.ofAbelian.symm z)
    ring

/-- Field multiplication on `AbelianLie ℚ` is an $A_{BD}$-structure. -/
theorem isABDStructure_abelianLieRatMul : IsABDStructure abelianLieRatMul :=
  isCPAStructure_abelianLieRatMul.isABDStructure

/-- The $A_{BD}$-structure `abelianLieRatMul` on `AbelianLie ℚ` is nonzero. -/
theorem abelianLieRatMul_ne_zero : abelianLieRatMul ≠ 0 := by
  intro h
  have h11 : AbelianLie.ofAbelian.symm
      (abelianLieRatMul (AbelianLie.ofAbelian 1) (AbelianLie.ofAbelian 1)) =
      AbelianLie.ofAbelian.symm (0 : AbelianLie ℚ) := by
    rw [h]; rfl
  change (1 : ℚ) * 1 = 0 at h11
  norm_num at h11

end Witnesses

end LieBiderivation
