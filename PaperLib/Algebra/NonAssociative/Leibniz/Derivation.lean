module

public import PaperLib.Algebra.NonAssociative.Leibniz.Ideal
public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
public import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Left Leibniz Derivations, Inner Adjoint Ideal, and D-Invariance

This module develops the derivation Lie algebra `LeftLeibnizDerivation R L` of a left Leibniz
`R`-algebra `L`, the canonical Lie algebra homomorphism and inner left-adjoint ideal
`LeftLeibnizAlgebra.adIdeal R L` (`Ad^l(L)`), `D`-annihilators, `D`-centers, `D`-brackets, and
`D`-derived ideals relative to a Lie subalgebra `D ≤ LeftLeibnizDerivation R L` containing
`Ad^l(L)`, Lie algebra bridges with Mathlib's `LieDerivation`, quotient descent and subalgebra
restriction of `D`-invariant submodules with codimension/rank bounds, and concrete non-Lie witnesses
on `CyclicLeibniz` and `LeftLeibnizWitness`.

## Main declarations

- `LeftLeibnizDerivation`: bundled `R`-linear derivations of a left Leibniz `R`-algebra `L`,
  equipped with `AddCommGroup`, `Module R`, commutator `Bracket`, `LieRing`, `LieAlgebra R`,
  `LeftLeibnizDerivation.toLinearMapLieHom`, and `LeftLeibnizDerivation.lieEquivLieDerivation`.
- `LeftLeibnizAlgebra.leftMul`, `LeftLeibnizAlgebra.leftMulDeriv`,
  `LeftLeibnizAlgebra.bracket_leftMulDeriv`, `LeftLeibnizAlgebra.adIdeal`,
  `LeftLeibnizAlgebra.adSubalgebra`, `LeftLeibnizAlgebra.adIdealOfLe`,
  `LeftLeibnizAlgebra.ker_leftMulDeriv_eq_leftCenter`: left multiplication operators, the inner
  derivation ideal `Ad^l(L)`, and its restriction inside super-subalgebras `D`.
- `LeftLeibnizAlgebra.dAnnihilator`, `LeftLeibnizAlgebra.dCenterSubalgebra`,
  `LeftLeibnizAlgebra.dCenter`, `LeftLeibnizAlgebra.dBracket`, `LeftLeibnizAlgebra.dDerived`,
  `LeftLeibnizAlgebra.dDerivedIdeal`: `D`-annihilator, `D`-center, `D`-bracket, and `D`-derived
  ideal, plus `LeftLeibnizAlgebra.dCenter_top_toSubmodule_eq_iInf_ker` and
  `LeftLeibnizAlgebra.dDerived_top_eq_iSup_range` for Lie algebras.
- `LeftLeibnizDerivation.IsDInvariant`, `LeftLeibnizDerivation.quotientMap`,
  `LeftLeibnizIdeal.quotientDerivHom`, `LeftLeibnizIdeal.quotientDerivSubalgebra`,
  `LeftLeibnizIdeal.finiteDimensional_quotientDerivSubalgebra_quot_adIdeal`,
  `LeftLeibnizDerivation.restrictMap`, `LeftLeibnizSubalgebra.restrictDerivHom`,
  `LeftLeibnizSubalgebra.restrictDerivSubalgebra`,
  `LeftLeibnizSubalgebra.finiteDimensional_restrictDerivSubalgebra_quot_adIdeal`,
  `LeftLeibnizSubalgebra.map_dDerived_restrictDerivSubalgebra`: `D`-invariance, quotient descent,
  subalgebra restriction, and finite-dimensional quotient bounds.
- `CyclicLeibniz.scaleDeriv`, `CyclicLeibniz.scaleDeriv_notMem_adIdeal`,
  `CyclicLeibniz.adIdeal_lt_top`, `CyclicLeibniz.dCenter_top_lt_center_rat`,
  `CyclicLeibniz.derivedIdeal_lt_dDerivedIdeal_top_rat`: explicit outer derivation and central
  separation witnesses on `CyclicLeibniz`.

## References

* Aleksandr A. Pypka, *Relationships between the generalized central series of Leibniz
  algebras*, arXiv:2105.02610 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### Left Leibniz derivations and Lie algebra structure -/

/-- An `R`-linear derivation of a left Leibniz `R`-algebra `L`. -/
structure LeftLeibnizDerivation (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] extends L →ₗ[R] L where
  /-- The Leibniz derivation identity for the left Leibniz bracket. -/
  leibniz' : ∀ a b : L, toLinearMap ⁅a, b⁆ = ⁅toLinearMap a, b⁆ + ⁅a, toLinearMap b⁆

namespace LeftLeibnizDerivation

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

attribute [coe] LeftLeibnizDerivation.toLinearMap

/-- Coercion from a left Leibniz derivation to its underlying `R`-linear endomorphism. -/
instance instCoeOutLinearMap : CoeOut (LeftLeibnizDerivation R L) (L →ₗ[R] L) :=
  ⟨LeftLeibnizDerivation.toLinearMap⟩

/-- `FunLike` instance on `LeftLeibnizDerivation`. -/
instance instFunLike : FunLike (LeftLeibnizDerivation R L) L L where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LeftLeibnizDerivation`. -/
instance instLinearMapClass : LinearMapClass (LeftLeibnizDerivation R L) R L L where
  map_add D x y := D.toLinearMap.map_add x y
  map_smulₛₗ D r x := D.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (D : LeftLeibnizDerivation R L) : D.toFun = ⇑D := rfl

@[simp, norm_cast] theorem coe_toLinearMap (D : LeftLeibnizDerivation R L) :
    ⇑(D : L →ₗ[R] L) = D := rfl

@[simp] theorem mk_apply (f : L →ₗ[R] L) (h) (x : L) :
    (⟨f, h⟩ : LeftLeibnizDerivation R L) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : L →ₗ[R] L) (h) :
    ((⟨f, h⟩ : LeftLeibnizDerivation R L) : L →ₗ[R] L) = f := rfl

@[simp] theorem map_lie (D : LeftLeibnizDerivation R L) (a b : L) :
    D ⁅a, b⁆ = ⁅D a, b⁆ + ⁅a, D b⁆ := D.leibniz' a b

@[ext] theorem ext {D₁ D₂ : LeftLeibnizDerivation R L} (h : ∀ x, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

/-- The zero derivation of a left Leibniz algebra. -/
instance instZero : Zero (LeftLeibnizDerivation R L) :=
  ⟨⟨0, fun _ _ ↦ by simp⟩⟩

/-- `LeftLeibnizDerivation R L` is inhabited by `0`. -/
instance instInhabited : Inhabited (LeftLeibnizDerivation R L) := ⟨0⟩

/-- Pointwise sum of two left Leibniz derivations. -/
instance instAdd : Add (LeftLeibnizDerivation R L) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap + D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.add_apply, coe_toLinearMap, map_lie, LeftLeibnizRing.add_lie,
      LeftLeibnizRing.lie_add]; abel⟩⟩

/-- Pointwise negation of a left Leibniz derivation. -/
instance instNeg : Neg (LeftLeibnizDerivation R L) :=
  ⟨fun D ↦ ⟨-D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.neg_apply, coe_toLinearMap, map_lie, LeftLeibnizRing.neg_lie,
      LeftLeibnizRing.lie_neg, neg_add]⟩⟩

/-- Pointwise difference of two left Leibniz derivations. -/
instance instSub : Sub (LeftLeibnizDerivation R L) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap - D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.sub_apply, coe_toLinearMap, map_lie, LeftLeibnizRing.sub_lie,
      LeftLeibnizRing.lie_sub]; abel⟩⟩

/-- `R`-scalar multiplication on left Leibniz derivations. -/
instance instSMul : SMul R (LeftLeibnizDerivation R L) :=
  ⟨fun r D ↦ ⟨r • D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.smul_apply, coe_toLinearMap, map_lie, smul_add,
      LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul]⟩⟩

/-- `AddCommGroup` structure on `LeftLeibnizDerivation R L`. -/
instance instAddCommGroup : AddCommGroup (LeftLeibnizDerivation R L) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Module R` structure on `LeftLeibnizDerivation R L`. -/
instance instModule : Module R (LeftLeibnizDerivation R L) where
  one_smul _ := ext fun _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul R _

@[simp] theorem zero_apply (x : L) : (0 : LeftLeibnizDerivation R L) x = 0 := rfl

@[simp] theorem add_apply (D₁ D₂ : LeftLeibnizDerivation R L) (x : L) :
    (D₁ + D₂) x = D₁ x + D₂ x := rfl

@[simp] theorem neg_apply (D : LeftLeibnizDerivation R L) (x : L) : (-D) x = -D x := rfl

@[simp] theorem sub_apply (D₁ D₂ : LeftLeibnizDerivation R L) (x : L) :
    (D₁ - D₂) x = D₁ x - D₂ x := rfl

@[simp] theorem smul_apply (r : R) (D : LeftLeibnizDerivation R L) (x : L) :
    (r • D) x = r • D x := rfl

@[simp] theorem toLinearMap_zero : ((0 : LeftLeibnizDerivation R L) : L →ₗ[R] L) = 0 := rfl

@[simp] theorem toLinearMap_add (D₁ D₂ : LeftLeibnizDerivation R L) :
    ((D₁ + D₂ : _) : L →ₗ[R] L) = (D₁ : L →ₗ[R] L) + D₂ := rfl

@[simp] theorem toLinearMap_neg (D : LeftLeibnizDerivation R L) :
    ((-D : _) : L →ₗ[R] L) = -(D : L →ₗ[R] L) := rfl

@[simp] theorem toLinearMap_sub (D₁ D₂ : LeftLeibnizDerivation R L) :
    ((D₁ - D₂ : _) : L →ₗ[R] L) = (D₁ : L →ₗ[R] L) - D₂ := rfl

@[simp] theorem toLinearMap_smul (r : R) (D : LeftLeibnizDerivation R L) :
    ((r • D : _) : L →ₗ[R] L) = r • (D : L →ₗ[R] L) := rfl

/-- Commutator bracket `⁅D₁, D₂⁆ = D₁ ∘ D₂ - D₂ ∘ D₁` on `LeftLeibnizDerivation R L`. -/
instance instBracket : Bracket (LeftLeibnizDerivation R L) (LeftLeibnizDerivation R L) where
  bracket D₁ D₂ :=
    ⟨D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap, fun a b ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap, map_lie, map_add,
        LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub]
      abel⟩

@[simp] theorem lie_apply (D₁ D₂ : LeftLeibnizDerivation R L) (x : L) :
    ⁅D₁, D₂⁆ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

/-- `LieRing` structure on `LeftLeibnizDerivation R L` under the commutator bracket. -/
instance instLieRing : LieRing (LeftLeibnizDerivation R L) where
  add_lie _ _ _ := ext fun _ ↦ by simp only [lie_apply, add_apply, map_add]; abel
  lie_add _ _ _ := ext fun _ ↦ by simp only [lie_apply, add_apply, map_add]; abel
  lie_self _ := ext fun _ ↦ by simp only [lie_apply, zero_apply]; abel
  leibniz_lie _ _ _ := ext fun _ ↦ by simp only [lie_apply, add_apply, map_sub]; abel

/-- `LieAlgebra R` structure on `LeftLeibnizDerivation R L`. -/
instance instLieAlgebra : LieAlgebra R (LeftLeibnizDerivation R L) where
  lie_smul _ _ _ := ext fun _ ↦ by simp only [lie_apply, map_smul, smul_sub, smul_apply]

end Basic

section EndHom

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

@[simp] theorem toLinearMap_lie (D₁ D₂ : LeftLeibnizDerivation R L) :
    ((⁅D₁, D₂⁆ : LeftLeibnizDerivation R L) : L →ₗ[R] L) =
      ⁅(D₁ : Module.End R L), (D₂ : Module.End R L)⁆ := rfl

/-- The Lie algebra homomorphism sending a left Leibniz derivation to its underlying `R`-linear
endomorphism of `L`. -/
def toLinearMapLieHom : LeftLeibnizDerivation R L →ₗ⁅R⁆ Module.End R L where
  toFun := toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp] theorem toLinearMapLieHom_apply (D : LeftLeibnizDerivation R L) :
    toLinearMapLieHom R L D = (D : Module.End R L) := rfl

/-- The inclusion `toLinearMapLieHom R L` into `Module.End R L` is injective. -/
theorem toLinearMapLieHom_injective : Function.Injective (toLinearMapLieHom R L) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Over a field, derivations of a finite-dimensional left Leibniz algebra are
finite-dimensional. -/
instance instFiniteDimensional {F : Type u} {A : Type v} [Field F] [LeftLeibnizRing A]
    [LeftLeibnizAlgebra F A] [FiniteDimensional F A] :
    FiniteDimensional F (LeftLeibnizDerivation F A) :=
  FiniteDimensional.of_injective (toLinearMapLieHom F A).toLinearMap
    (toLinearMapLieHom_injective F A)

end EndHom

section LieBridge

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Equivalence of Lie `R`-algebras between `LeftLeibnizDerivation R L` and Mathlib's
`LieDerivation R L L` when `L` is a Lie `R`-algebra. -/
def lieEquivLieDerivation : LeftLeibnizDerivation R L ≃ₗ⁅R⁆ LieDerivation R L L where
  toFun D :=
    ⟨D.toLinearMap, fun a b ↦ by
      rw [D.leibniz' a b, ← lie_skew b, add_comm, sub_eq_add_neg, neg_neg]⟩
  invFun D := ⟨D.toLinearMap, fun a b ↦ by
    have h := D.apply_lie_eq_add a b
    rw [← LieDerivation.coeFn_coe D] at h
    rw [h, add_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_lie' := rfl

@[simp] theorem lieEquivLieDerivation_apply (D : LeftLeibnizDerivation R L) (x : L) :
    lieEquivLieDerivation R L D x = D x := rfl

@[simp] theorem lieEquivLieDerivation_symm_apply (D : LieDerivation R L L) (x : L) :
    (lieEquivLieDerivation R L).symm D x = D x := rfl

@[simp] theorem toLinearMap_lieEquivLieDerivation (D : LeftLeibnizDerivation R L) :
    ((lieEquivLieDerivation R L D : LieDerivation R L L) : L →ₗ[R] L) = (D : L →ₗ[R] L) := rfl

@[simp] theorem toLinearMap_lieEquivLieDerivation_symm (D : LieDerivation R L L) :
    (((lieEquivLieDerivation R L).symm D : LeftLeibnizDerivation R L) : L →ₗ[R] L) =
      (D : L →ₗ[R] L) := rfl

end LieBridge

end LeftLeibnizDerivation

/-! ### Left multiplication and inner derivation ideal `Ad^l(L)` -/

namespace LeftLeibnizAlgebra

section InnerDerivations

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Left multiplication `x ↦ ⁅a, x⁆` as an `R`-linear endomorphism of `L`. -/
def leftMul (a : L) : L →ₗ[R] L where
  toFun x := ⁅a, x⁆
  map_add' x y := LeftLeibnizRing.lie_add a x y
  map_smul' r x := LeftLeibnizAlgebra.lie_smul r a x

@[simp] theorem leftMul_apply (a x : L) : leftMul R L a x = ⁅a, x⁆ := rfl

/-- Inner left-adjoint derivation homomorphism `Ad^l : L → LeftLeibnizDerivation R L`,
`a ↦ (x ↦ ⁅a, x⁆)`. -/
def leftMulDeriv : LeibnizHom R L (LeftLeibnizDerivation R L) where
  toLinearMap :=
    { toFun := fun a ↦ ⟨leftMul R L a, fun x y ↦ leibniz_lie a x y⟩
      map_add' := fun a b ↦ LeftLeibnizDerivation.ext fun x ↦ LeftLeibnizRing.add_lie a b x
      map_smul' := fun r a ↦ LeftLeibnizDerivation.ext fun x ↦
        LeftLeibnizAlgebra.smul_lie r a x }
  map_lie' a b := LeftLeibnizDerivation.ext fun x ↦ by
    change ⁅⁅a, b⁆, x⁆ = ⁅a, ⁅b, x⁆⁆ - ⁅b, ⁅a, x⁆⁆
    rw [leibniz_lie a b x, add_sub_cancel_right]

@[simp] theorem leftMulDeriv_apply (a x : L) : leftMulDeriv R L a x = ⁅a, x⁆ := rfl

@[simp] theorem toLinearMap_leftMulDeriv (a : L) :
    (leftMulDeriv R L a : L →ₗ[R] L) = leftMul R L a := rfl

variable {R L}

/-- Commutator identity `[D, l_a] = l_{D a}` between an arbitrary derivation and an inner
left-adjoint derivation. -/
@[simp] theorem bracket_leftMulDeriv (D : LeftLeibnizDerivation R L) (a : L) :
    ⁅D, leftMulDeriv R L a⁆ = leftMulDeriv R L (D a) := by
  ext x
  simp only [LeftLeibnizDerivation.lie_apply, leftMulDeriv_apply,
    LeftLeibnizDerivation.map_lie, add_sub_cancel_right]

variable (R L)

/-- The inner left-adjoint derivation ideal `Ad^l(L) = {l_a | a ∈ L}` as a Lie ideal of
`LeftLeibnizDerivation R L`. -/
def adIdeal : LieIdeal R (LeftLeibnizDerivation R L) where
  toSubmodule := LinearMap.range (leftMulDeriv R L).toLinearMap
  lie_mem {D α} hα := by
    obtain ⟨a, rfl⟩ := hα
    exact ⟨D a, (bracket_leftMulDeriv D a).symm⟩

/-- Definitional set description of `adIdeal R L`. -/
theorem adIdeal_def :
    (adIdeal R L : Set (LeftLeibnizDerivation R L)) = {D | ∃ a : L, leftMulDeriv R L a = D} := rfl

@[simp] theorem adIdeal_toSubmodule :
    (adIdeal R L).toSubmodule = LinearMap.range (leftMulDeriv R L).toLinearMap := rfl

@[simp, grind =] theorem mem_adIdeal_iff {D : LeftLeibnizDerivation R L} :
    D ∈ adIdeal R L ↔ ∃ a : L, leftMulDeriv R L a = D := LinearMap.mem_range

/-- Every inner derivation `leftMulDeriv R L a` lies in `adIdeal R L`. -/
theorem leftMulDeriv_mem_adIdeal (a : L) : leftMulDeriv R L a ∈ adIdeal R L := ⟨a, rfl⟩

/-- The kernel of `leftMulDeriv R L` equals the left center `leftCenter R L`. -/
theorem ker_leftMulDeriv_eq_leftCenter :
    (leftMulDeriv R L).ker = leftCenter R L := by
  ext x
  simp only [LeibnizHom.mem_ker, mem_leftCenter_iff, LeftLeibnizDerivation.ext_iff,
    leftMulDeriv_apply, LeftLeibnizDerivation.zero_apply]

/-- The inner left-adjoint derivation ideal viewed as a `LieSubalgebra` of
`LeftLeibnizDerivation R L`. -/
def adSubalgebra : LieSubalgebra R (LeftLeibnizDerivation R L) :=
  (adIdeal R L : LieSubalgebra R (LeftLeibnizDerivation R L))

@[simp] theorem adSubalgebra_toSubmodule :
    (adSubalgebra R L).toSubmodule = (adIdeal R L).toSubmodule := rfl

@[simp, grind =] theorem mem_adSubalgebra_iff {D : LeftLeibnizDerivation R L} :
    D ∈ adSubalgebra R L ↔ ∃ a : L, leftMulDeriv R L a = D := mem_adIdeal_iff R L

variable {R L}

/-- Characterization of `adSubalgebra R L ≤ D` in terms of `leftMulDeriv`. -/
theorem adSubalgebra_le_iff {D : LieSubalgebra R (LeftLeibnizDerivation R L)} :
    adSubalgebra R L ≤ D ↔ ∀ a : L, leftMulDeriv R L a ∈ D :=
  ⟨fun h a ↦ h (leftMulDeriv_mem_adIdeal R L a),
   fun h _ ⟨a, ha⟩ ↦ ha ▸ h a⟩

/-- Given a Lie subalgebra `D ≤ LeftLeibnizDerivation R L` containing `adSubalgebra R L`,
`adIdealOfLe D hAd` packages `Ad^l(L)` as a Lie ideal of `D`. -/
def adIdealOfLe (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) : LieIdeal R D where
  toSubmodule := (LieSubalgebra.ofLe hAd).toSubmodule
  lie_mem {α β} hβ := by
    change ⁅α, β⁆ ∈ LieSubalgebra.ofLe hAd
    change β ∈ LieSubalgebra.ofLe hAd at hβ
    rw [LieSubalgebra.mem_ofLe] at hβ ⊢
    exact (adIdeal R L).lie_mem hβ

@[simp, grind =] theorem mem_adIdealOfLe_iff
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)} (hAd : adSubalgebra R L ≤ D) {α : D} :
    α ∈ adIdealOfLe D hAd ↔ (α : LeftLeibnizDerivation R L) ∈ adIdeal R L :=
  LieSubalgebra.mem_ofLe hAd α

/-- For `D = adSubalgebra R L`, `adIdealOfLe` equals `⊤`. -/
@[simp] theorem adIdealOfLe_adSubalgebra_eq_top :
    adIdealOfLe (adSubalgebra R L) (le_refl _) = ⊤ := by
  ext α
  simp only [LieSubmodule.mem_top, iff_true, mem_adIdealOfLe_iff]
  exact α.property

/-- The quotient of `adSubalgebra R L` by `adIdealOfLe (adSubalgebra R L) le_rfl` is a
subsingleton. -/
instance instSubsingletonAdSubalgebraQuot :
    Subsingleton (adSubalgebra R L ⧸ adIdealOfLe (adSubalgebra R L) le_rfl) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  induction q₁ using Submodule.Quotient.induction_on with | _ x =>
  induction q₂ using Submodule.Quotient.induction_on with | _ y =>
  have hx : (Submodule.Quotient.mk x :
      adSubalgebra R L ⧸ (adIdealOfLe (adSubalgebra R L) le_rfl).toSubmodule) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((mem_adIdealOfLe_iff le_rfl).mpr x.property)
  have hy : (Submodule.Quotient.mk y :
      adSubalgebra R L ⧸ (adIdealOfLe (adSubalgebra R L) le_rfl).toSubmodule) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((mem_adIdealOfLe_iff le_rfl).mpr y.property)
  exact hx.trans hy.symm

/-- Over a field, `adSubalgebra F L ⧸ adIdealOfLe (adSubalgebra F L) le_rfl` is
finite-dimensional of dimension `0`. -/
theorem finrank_adSubalgebra_quot_adIdealOfLe {F : Type u} {A : Type v} [Field F]
    [LeftLeibnizRing A] [LeftLeibnizAlgebra F A] :
    Module.finrank F (adSubalgebra F A ⧸ adIdealOfLe (adSubalgebra F A) le_rfl) = 0 :=
  Module.finrank_zero_of_subsingleton

end InnerDerivations

end LeftLeibnizAlgebra

/-! ### `D`-annihilator, `D`-center, `D`-bracket, and `D`-derived ideal -/

namespace LeftLeibnizAlgebra

section DSubstructures

variable {R : Type u} (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The `D`-annihilator `Ann_L(D) = {x ∈ L | ∀ α ∈ D, α x = 0}` as a left Leibniz subalgebra of
`L`. -/
def dAnnihilator (D : LieSubalgebra R (LeftLeibnizDerivation R L)) : LeftLeibnizSubalgebra R L where
  carrier := {x : L | ∀ α ∈ D, α x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy α hα := by rw [map_add, hx α hα, hy α hα, add_zero]
  smul_mem' r x hx α hα := by rw [map_smul, hx α hα, smul_zero]
  lie_mem' {x y} hx hy α hα := by
    rw [LeftLeibnizDerivation.map_lie, hx α hα, hy α hα,
      LeftLeibnizRing.zero_lie, LeftLeibnizRing.lie_zero, add_zero]

/-- Definitional carrier formula for `dAnnihilator L D`. -/
theorem dAnnihilator_def (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    (dAnnihilator L D : Set L) = {x : L | ∀ α ∈ D, α x = 0} := rfl

@[simp, grind =] theorem mem_dAnnihilator_iff
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) {x : L} :
    x ∈ dAnnihilator L D ↔ ∀ α ∈ D, α x = 0 := Iff.rfl

/-- `dAnnihilator L` is antitone in `D`. -/
theorem dAnnihilator_antitone :
    Antitone (dAnnihilator (R := R) L) := fun _ _ h _ hx α hα ↦ hx α (h hα)

/-- Whenever `adSubalgebra R L ≤ D`, the `D`-annihilator is contained in the right center
`rightCenter R L`. -/
theorem dAnnihilator_le_rightCenter {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : adSubalgebra R L ≤ D) : dAnnihilator L D ≤ rightCenter R L := by
  intro x hx
  rw [mem_rightCenter_iff]
  intro y
  exact hx (leftMulDeriv R L y) (hAd (leftMulDeriv_mem_adIdeal R L y))

/-- For `D = adSubalgebra R L`, `dAnnihilator L (adSubalgebra R L)` equals `rightCenter R L`. -/
theorem dAnnihilator_adSubalgebra_eq_rightCenter :
    dAnnihilator L (adSubalgebra R L) = rightCenter R L := by
  refine le_antisymm (dAnnihilator_le_rightCenter L le_rfl) fun x hx α hα ↦ ?_
  obtain ⟨a, rfl⟩ := (mem_adSubalgebra_iff R L).mp hα
  exact (mem_rightCenter_iff.mp hx) a

/-- The `D`-center `A_L(D) = ζˡ(L) ⊓ Ann_L(D)` as a left Leibniz subalgebra of `L`. -/
def dCenterSubalgebra (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    LeftLeibnizSubalgebra R L :=
  (leftCenter R L).toLeftLeibnizSubalgebra ⊓ dAnnihilator L D

@[simp] theorem dCenterSubalgebra_toSubmodule
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    (dCenterSubalgebra L D).toSubmodule =
      (leftCenter R L).toSubmodule ⊓ (dAnnihilator L D).toSubmodule := rfl

@[simp, grind =] theorem mem_dCenterSubalgebra_iff
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) {x : L} :
    x ∈ dCenterSubalgebra L D ↔ (∀ y : L, ⁅x, y⁆ = 0) ∧ (∀ α ∈ D, α x = 0) := by
  simp only [dCenterSubalgebra, LeftLeibnizSubalgebra.mem_inf,
    LeftLeibnizIdeal.mem_toLeftLeibnizSubalgebra, mem_leftCenter_iff, mem_dAnnihilator_iff]

/-- Whenever `adSubalgebra R L ≤ D`, the `D`-center `dCenter L D hAd` is a two-sided ideal of
`L`. -/
def dCenter (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) : LeftLeibnizIdeal R L where
  toSubmodule := (dCenterSubalgebra L D).toSubmodule
  lie_mem_left' {x y} hx := by
    have hxy : ⁅x, y⁆ = 0 := ((mem_dCenterSubalgebra_iff L D).mp hx).1 y
    rw [hxy]
    exact Submodule.zero_mem _
  lie_mem_right' {x y} hy := by
    have hyAnn : y ∈ dAnnihilator L D := by
      have hmem := (mem_dCenterSubalgebra_iff L D).mp hy
      exact (mem_dAnnihilator_iff L D).mpr hmem.2
    have hyR : y ∈ rightCenter R L := dAnnihilator_le_rightCenter L hAd hyAnn
    rw [mem_rightCenter_iff.mp hyR x]
    exact Submodule.zero_mem _

@[simp] theorem dCenter_toSubmodule (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) :
    (dCenter L D hAd).toSubmodule = (dCenterSubalgebra L D).toSubmodule := rfl

@[simp] theorem dCenter_toLeftLeibnizSubalgebra
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (hAd : adSubalgebra R L ≤ D) :
    (dCenter L D hAd).toLeftLeibnizSubalgebra = dCenterSubalgebra L D := by
  ext x
  rw [LeftLeibnizIdeal.mem_toLeftLeibnizSubalgebra, ← LeftLeibnizIdeal.mem_toSubmodule,
    dCenter_toSubmodule, LeftLeibnizSubalgebra.mem_toSubmodule]

@[simp, grind =] theorem mem_dCenter_iff
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (hAd : adSubalgebra R L ≤ D) {x : L} :
    x ∈ dCenter L D hAd ↔ (∀ y : L, ⁅x, y⁆ = 0) ∧ (∀ α ∈ D, α x = 0) := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule, dCenter_toSubmodule,
    LeftLeibnizSubalgebra.mem_toSubmodule, mem_dCenterSubalgebra_iff]

/-- Whenever `adSubalgebra R L ≤ D`, `dCenter L D hAd` is contained in the two-sided center
`center R L`. -/
theorem dCenter_le_center {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : adSubalgebra R L ≤ D) : dCenter L D hAd ≤ center R L := by
  intro x hx
  rw [mem_center_iff]
  have hx' := (mem_dCenter_iff L D hAd).mp hx
  exact ⟨hx'.1, fun y ↦ hx'.2 (leftMulDeriv R L y) (hAd (leftMulDeriv_mem_adIdeal R L y))⟩

/-- For `D = adSubalgebra R L`, `dCenter L (adSubalgebra R L) le_rfl` equals `center R L`. -/
theorem dCenter_adSubalgebra_eq_center :
    dCenter L (adSubalgebra R L) le_rfl = center R L := by
  refine le_antisymm (dCenter_le_center L le_rfl) fun x hx ↦ ?_
  rw [mem_center_iff] at hx
  rw [mem_dCenter_iff]
  refine ⟨hx.1, fun α hα ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (mem_adSubalgebra_iff R L).mp hα
  exact hx.2 a

/-- `dCenter L` is antitone in `D`. -/
theorem dCenter_antitone {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd₁ : adSubalgebra R L ≤ D₁) (hAd₂ : adSubalgebra R L ≤ D₂) (h : D₁ ≤ D₂) :
    dCenter L D₂ hAd₂ ≤ dCenter L D₁ hAd₁ := fun _ hx ↦ by
  rw [mem_dCenter_iff] at hx ⊢
  exact ⟨hx.1, fun α hα ↦ hx.2 α (h hα)⟩

/-- The `D`-bracket `[M, D]` of a submodule `M ≤ L` by `D ≤ LeftLeibnizDerivation R L`,
defined as the `R`-span of `{α x | α ∈ D, x ∈ M}`. -/
def dBracket (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (M : Submodule R L) :
    Submodule R L :=
  Submodule.span R {w : L | ∃ α ∈ D, ∃ x ∈ M, α x = w}

/-- Definitional span expression for `dBracket L D M`. -/
theorem dBracket_def (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (M : Submodule R L) :
    dBracket L D M = Submodule.span R {w : L | ∃ α ∈ D, ∃ x ∈ M, α x = w} := rfl

/-- Every image `α x` with `α ∈ D` and `x ∈ M` lies in `dBracket L D M`. -/
theorem apply_mem_dBracket {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    {M : Submodule R L} {α : LeftLeibnizDerivation R L} {x : L} (hα : α ∈ D) (hx : x ∈ M) :
    α x ∈ dBracket L D M :=
  Submodule.subset_span ⟨α, hα, x, hx, rfl⟩

/-- `dBracket L D M ≤ N` if and only if `α x ∈ N` for all `α ∈ D` and `x ∈ M`. -/
theorem dBracket_le_iff {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    {M N : Submodule R L} :
    dBracket L D M ≤ N ↔ ∀ α ∈ D, ∀ x ∈ M, α x ∈ N := by
  rw [dBracket_def, Submodule.span_le]
  exact ⟨fun h α hα x hx ↦ h ⟨α, hα, x, hx, rfl⟩,
    fun h _ ⟨α, hα, x, hx, hw⟩ ↦ hw ▸ h α hα x hx⟩

/-- Monotonicity of `dBracket L` in both `D` and `M`. -/
theorem dBracket_mono {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)}
    {M₁ M₂ : Submodule R L} (hD : D₁ ≤ D₂) (hM : M₁ ≤ M₂) :
    dBracket L D₁ M₁ ≤ dBracket L D₂ M₂ :=
  (dBracket_le_iff L).mpr fun _ hα _ hx ↦ apply_mem_dBracket L (hD hα) (hM hx)

@[simp] theorem dBracket_bot (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    dBracket L D ⊥ = ⊥ :=
  eq_bot_iff.mpr <| (dBracket_le_iff L).mpr fun α _ _ hx ↦ by
    rw [(Submodule.mem_bot R).mp hx, map_zero]; exact Submodule.zero_mem _

/-- `dBracket L D` distributes over `⊔` in its submodule argument. -/
theorem dBracket_sup_left (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (M₁ M₂ : Submodule R L) :
    dBracket L D (M₁ ⊔ M₂) = dBracket L D M₁ ⊔ dBracket L D M₂ := by
  refine le_antisymm ((dBracket_le_iff L).mpr fun α hα x hx ↦ ?_)
    (sup_le (dBracket_mono L le_rfl le_sup_left) (dBracket_mono L le_rfl le_sup_right))
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (apply_mem_dBracket L hα hx₁))
    (Submodule.mem_sup_right (apply_mem_dBracket L hα hx₂))

/-- The `D`-derived submodule `[L, D] = dBracket L D ⊤`. -/
def dDerived (D : LieSubalgebra R (LeftLeibnizDerivation R L)) : Submodule R L :=
  dBracket L D ⊤

/-- Definitional identity `dDerived L D = dBracket L D ⊤`. -/
theorem dDerived_def (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    dDerived L D = dBracket L D ⊤ := rfl

/-- Every value `α x` with `α ∈ D` lies in `dDerived L D`. -/
theorem apply_mem_dDerived {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    {α : LeftLeibnizDerivation R L} (hα : α ∈ D) (x : L) : α x ∈ dDerived L D :=
  apply_mem_dBracket L hα Submodule.mem_top

/-- `dDerived L D ≤ N` if and only if `α x ∈ N` for all `α ∈ D` and `x : L`. -/
theorem dDerived_le_iff {D : LieSubalgebra R (LeftLeibnizDerivation R L)} {N : Submodule R L} :
    dDerived L D ≤ N ↔ ∀ α ∈ D, ∀ x : L, α x ∈ N := by
  rw [dDerived_def, dBracket_le_iff]
  simp

/-- Monotonicity of `dDerived L` in `D`. -/
theorem dDerived_mono {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)} (h : D₁ ≤ D₂) :
    dDerived L D₁ ≤ dDerived L D₂ :=
  dBracket_mono L h le_rfl

/-- Whenever `adSubalgebra R L ≤ D`, the derived ideal `[L, L]` is contained in `dDerived L D`. -/
theorem derivedIdeal_le_dDerived {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : adSubalgebra R L ≤ D) : (derivedIdeal R L).toSubmodule ≤ dDerived L D := by
  rw [derivedIdeal_toSubmodule, bracketSubmodule_le_iff]
  intro u _ v _
  exact apply_mem_dDerived L (hAd (leftMulDeriv_mem_adIdeal R L u)) v

/-- For `D = adSubalgebra R L`, `dDerived L (adSubalgebra R L)` equals
`(derivedIdeal R L).toSubmodule`. -/
theorem dDerived_adSubalgebra_eq_derivedIdeal :
    dDerived L (adSubalgebra R L) = (derivedIdeal R L).toSubmodule := by
  refine le_antisymm ?_ (derivedIdeal_le_dDerived L le_rfl)
  rw [dDerived_le_iff]
  intro α hα x
  obtain ⟨a, rfl⟩ := (mem_adSubalgebra_iff R L).mp hα
  exact lie_mem_derivedIdeal a x

/-- Whenever `adSubalgebra R L ≤ D`, `dDerived L D` is a two-sided ideal of `L`. -/
def dDerivedIdeal (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) : LeftLeibnizIdeal R L where
  toSubmodule := dDerived L D
  lie_mem_left' _ := derivedIdeal_le_dDerived L hAd (lie_mem_derivedIdeal _ _)
  lie_mem_right' _ := derivedIdeal_le_dDerived L hAd (lie_mem_derivedIdeal _ _)

@[simp] theorem dDerivedIdeal_toSubmodule (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) : (dDerivedIdeal L D hAd).toSubmodule = dDerived L D := rfl

@[simp] theorem mem_dDerivedIdeal_iff (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) {x : L} :
    x ∈ dDerivedIdeal L D hAd ↔ x ∈ dDerived L D := Iff.rfl

/-- Whenever `adSubalgebra R L ≤ D`, `derivedIdeal R L ≤ dDerivedIdeal L D hAd`. -/
theorem derivedIdeal_le_dDerivedIdeal {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : adSubalgebra R L ≤ D) : derivedIdeal R L ≤ dDerivedIdeal L D hAd :=
  derivedIdeal_le_dDerived L hAd

/-- For `D = adSubalgebra R L`, `dDerivedIdeal L (adSubalgebra R L) le_rfl` equals
`derivedIdeal R L`. -/
theorem dDerivedIdeal_adSubalgebra_eq_derivedIdeal :
    dDerivedIdeal L (adSubalgebra R L) le_rfl = derivedIdeal R L :=
  LeftLeibnizIdeal.toSubmodule_injective (dDerived_adSubalgebra_eq_derivedIdeal L)

/-- Monotonicity of `dDerivedIdeal L` in `D`. -/
theorem dDerivedIdeal_mono {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd₁ : adSubalgebra R L ≤ D₁) (hAd₂ : adSubalgebra R L ≤ D₂) (h : D₁ ≤ D₂) :
    dDerivedIdeal L D₁ hAd₁ ≤ dDerivedIdeal L D₂ hAd₂ :=
  dDerived_mono L h

end DSubstructures

section LieBridges

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- For a Lie `R`-algebra `L`, the `⊤`-center ideal equals the intersection of kernels of all
Mathlib `LieDerivation R L L`. -/
theorem dCenter_top_toSubmodule_eq_iInf_ker :
    (dCenter L (⊤ : LieSubalgebra R (LeftLeibnizDerivation R L)) le_top).toSubmodule =
      ⨅ α : LieDerivation R L L, LinearMap.ker (α : L →ₗ[R] L) := by
  ext x
  simp only [LeftLeibnizIdeal.mem_toSubmodule, mem_dCenter_iff, LieSubalgebra.mem_top,
    forall_true_left, Submodule.mem_iInf, LinearMap.mem_ker, LieDerivation.coeFn_coe]
  refine ⟨fun ⟨_, hD⟩ α ↦ hD ((LeftLeibnizDerivation.lieEquivLieDerivation R L).symm α),
    fun h ↦ ⟨fun y ↦ ?_, fun α ↦ h (LeftLeibnizDerivation.lieEquivLieDerivation R L α)⟩⟩
  rw [← lie_skew]
  have hy : (LeftLeibnizDerivation.lieEquivLieDerivation R L (leftMulDeriv R L y)) x = 0 :=
    h (LeftLeibnizDerivation.lieEquivLieDerivation R L (leftMulDeriv R L y))
  simpa using neg_eq_zero.mpr hy

/-- For a Lie `R`-algebra `L`, the `⊤`-derived submodule equals the supremum of ranges of all
Mathlib `LieDerivation R L L`. -/
theorem dDerived_top_eq_iSup_range :
    dDerived L (⊤ : LieSubalgebra R (LeftLeibnizDerivation R L)) =
      ⨆ α : LieDerivation R L L, LinearMap.range (α : L →ₗ[R] L) := by
  refine le_antisymm ((dDerived_le_iff L).mpr fun α _ x ↦ ?_) (iSup_le fun α _ hx ↦ ?_)
  · refine Submodule.mem_iSup_of_mem (LeftLeibnizDerivation.lieEquivLieDerivation R L α) ?_
    exact ⟨x, rfl⟩
  · obtain ⟨x, rfl⟩ := hx
    exact apply_mem_dDerived L
      (α := (LeftLeibnizDerivation.lieEquivLieDerivation R L).symm α) (LieSubalgebra.mem_top _) x

end LieBridges

end LeftLeibnizAlgebra

/-! ### `D`-invariance, quotient descent, and subalgebra restriction -/

namespace LeftLeibnizDerivation

section Invariance

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A submodule `M ≤ L` is `D`-invariant if `α x ∈ M` for all `α ∈ D` and `x ∈ M`. -/
def IsDInvariant (M : Submodule R L) (D : LieSubalgebra R (LeftLeibnizDerivation R L)) : Prop :=
  ∀ α ∈ D, ∀ x ∈ M, α x ∈ M

/-- Definitional equality for `LeftLeibnizDerivation.IsDInvariant`. -/
theorem isDInvariant_def (M : Submodule R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant M D = ∀ α ∈ D, ∀ x ∈ M, α x ∈ M := rfl

@[simp, grind =] theorem isDInvariant_iff (M : Submodule R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant M D ↔ ∀ α ∈ D, ∀ x ∈ M, α x ∈ M := Iff.rfl

/-- `⊥` is `D`-invariant for every `D`. -/
theorem isDInvariant_bot (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant (⊥ : Submodule R L) D := fun α _ x hx ↦ by
  rw [(Submodule.mem_bot R).mp hx, map_zero]; exact Submodule.zero_mem _

/-- `⊤` is `D`-invariant for every `D`. -/
theorem isDInvariant_top (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant (⊤ : Submodule R L) D := fun _ _ _ _ ↦ Submodule.mem_top

/-- Monotonicity of `IsDInvariant` under shrinking `D`. -/
theorem IsDInvariant.mono {M : Submodule R L}
    {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (h : IsDInvariant M D₂) (hD : D₁ ≤ D₂) : IsDInvariant M D₁ :=
  fun α hα x hx ↦ h α (hD hα) x hx

/-- Infimum of two `D`-invariant submodules is `D`-invariant. -/
theorem IsDInvariant.inf {M₁ M₂ : Submodule R L}
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (h₁ : IsDInvariant M₁ D) (h₂ : IsDInvariant M₂ D) : IsDInvariant (M₁ ⊓ M₂) D :=
  fun α hα _ hx ↦ ⟨h₁ α hα _ hx.1, h₂ α hα _ hx.2⟩

/-- Supremum of two `D`-invariant submodules is `D`-invariant. -/
theorem IsDInvariant.sup {M₁ M₂ : Submodule R L}
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (h₁ : IsDInvariant M₁ D) (h₂ : IsDInvariant M₂ D) : IsDInvariant (M₁ ⊔ M₂) D := by
  intro α hα x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (h₁ α hα a ha))
    (Submodule.mem_sup_right (h₂ α hα b hb))

/-- The `D`-center `dCenter L D hAd` is `D`-invariant. -/
theorem dCenter_isDInvariant {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : LeftLeibnizAlgebra.adSubalgebra R L ≤ D) :
    IsDInvariant (LeftLeibnizAlgebra.dCenter L D hAd).toSubmodule D := by
  intro α hα x hx
  rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_dCenter_iff] at hx ⊢
  rw [hx.2 α hα]
  exact ⟨fun y ↦ LeftLeibnizRing.zero_lie y, fun β _ ↦ map_zero β⟩

/-- The derived ideal `derivedIdeal R L` is `D`-invariant for every `D`. -/
theorem derivedIdeal_isDInvariant (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant (LeftLeibnizAlgebra.derivedIdeal R L).toSubmodule D := by
  intro α _ w hw
  rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule,
    LeftLeibnizAlgebra.bracketSubmodule_def] at hw
  rw [LeftLeibnizIdeal.mem_toSubmodule]
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, _, v, _, rfl⟩ := h
    rw [map_lie]
    exact Submodule.add_mem _ (LeftLeibnizAlgebra.lie_mem_derivedIdeal (α u) v)
      (LeftLeibnizAlgebra.lie_mem_derivedIdeal u (α v))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The `D`-derived ideal `dDerivedIdeal L D hAd` is `D`-invariant. -/
theorem dDerivedIdeal_isDInvariant {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : LeftLeibnizAlgebra.adSubalgebra R L ≤ D) :
    IsDInvariant (LeftLeibnizAlgebra.dDerivedIdeal L D hAd).toSubmodule D :=
  fun _ hα x _ ↦ LeftLeibnizAlgebra.apply_mem_dDerived L hα x

/-- The left center `leftCenter R L` is `D`-invariant for every `D`. -/
theorem leftCenter_isDInvariant (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant (LeftLeibnizAlgebra.leftCenter R L).toSubmodule D := by
  intro α _ x hx
  rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_leftCenter_iff] at hx ⊢
  intro y
  have h0 : α ⁅x, y⁆ = 0 := by rw [hx y, map_zero]
  rw [map_lie, hx (α y), add_zero] at h0
  exact h0

/-- The right center `rightCenter R L` is `D`-invariant for every `D`. -/
theorem rightCenter_isDInvariant (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant (LeftLeibnizAlgebra.rightCenter R L).toSubmodule D := by
  intro α _ x hx
  rw [LeftLeibnizSubalgebra.mem_toSubmodule, LeftLeibnizAlgebra.mem_rightCenter_iff] at hx ⊢
  intro y
  have h0 : α ⁅y, x⁆ = 0 := by rw [hx y, map_zero]
  rw [map_lie, hx (α y), zero_add] at h0
  exact h0

/-- The two-sided center `center R L` is `D`-invariant for every `D`. -/
theorem center_isDInvariant (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant (LeftLeibnizAlgebra.center R L).toSubmodule D := by
  intro α hα x hx
  rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_center_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · exact (leftCenter_isDInvariant D α hα x hx.1)
  · exact (rightCenter_isDInvariant D α hα x hx.2)

/-- The Leibniz kernel ideal `leibnizKernelIdeal R L` is `D`-invariant for every `D`. -/
theorem leibnizKernelIdeal_isDInvariant (D : LieSubalgebra R (LeftLeibnizDerivation R L)) :
    IsDInvariant (LeftLeibnizAlgebra.leibnizKernelIdeal R L).toSubmodule D := by
  intro α _ x hx
  rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_leibnizKernelIdeal,
    LeftLeibnizAlgebra.leibnizKernel_def] at hx
  rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_leibnizKernelIdeal]
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    rw [map_lie]
    exact LeftLeibnizAlgebra.lie_add_swap_mem_leibnizKernel (α u) u
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end Invariance

section QuotientAndRestrictMaps

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Descends a derivation `α` stabilizing a two-sided ideal `I` to a derivation of `L ⧸ I`. -/
def quotientMap (α : LeftLeibnizDerivation R L) (I : LeftLeibnizIdeal R L)
    (hα : ∀ x ∈ I, α x ∈ I) : LeftLeibnizDerivation R (L ⧸ I) where
  toLinearMap := I.toSubmodule.mapQ I.toSubmodule α.toLinearMap hα
  leibniz' q₁ q₂ := by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective q₁
    obtain ⟨b, rfl⟩ := I.mkQ_surjective q₂
    change I.mkQ (α ⁅a, b⁆) = ⁅I.mkQ (α a), I.mkQ b⁆ + ⁅I.mkQ a, I.mkQ (α b)⁆
    rw [α.map_lie, map_add, I.mkQ.map_lie, I.mkQ.map_lie]

@[simp] theorem toLinearMap_quotientMap (α : LeftLeibnizDerivation R L)
    (I : LeftLeibnizIdeal R L) (hα : ∀ x ∈ I, α x ∈ I) :
    (α.quotientMap I hα : (L ⧸ I) →ₗ[R] (L ⧸ I)) =
      I.toSubmodule.mapQ I.toSubmodule α.toLinearMap hα := rfl

@[simp, grind =] theorem quotientMap_mkQ (α : LeftLeibnizDerivation R L)
    (I : LeftLeibnizIdeal R L) (hα : ∀ x ∈ I, α x ∈ I) (x : L) :
    α.quotientMap I hα (I.mkQ x) = I.mkQ (α x) := rfl

/-- Restricts a derivation `α` stabilizing a left Leibniz subalgebra `K` to a derivation of
`↥K`. -/
def restrictMap (α : LeftLeibnizDerivation R L) (K : LeftLeibnizSubalgebra R L)
    (hα : ∀ x ∈ K, α x ∈ K) : LeftLeibnizDerivation R ↥K where
  toLinearMap := α.toLinearMap.restrict hα
  leibniz' a b := Subtype.ext (α.map_lie a b)

@[simp] theorem toLinearMap_restrictMap (α : LeftLeibnizDerivation R L)
    (K : LeftLeibnizSubalgebra R L) (hα : ∀ x ∈ K, α x ∈ K) :
    (α.restrictMap K hα : ↥K →ₗ[R] ↥K) = α.toLinearMap.restrict hα := rfl

@[simp, norm_cast] theorem coe_restrictMap_apply (α : LeftLeibnizDerivation R L)
    (K : LeftLeibnizSubalgebra R L) (hα : ∀ x ∈ K, α x ∈ K) (x : K) :
    ((α.restrictMap K hα x : K) : L) = α x := rfl

end QuotientAndRestrictMaps

end LeftLeibnizDerivation

namespace LeftLeibnizIdeal

section QuotientDeriv

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Lie algebra homomorphism sending `α ∈ D` to the induced derivation on `L ⧸ I` when `I` is
`D`-invariant. -/
def quotientDerivHom (I : LeftLeibnizIdeal R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) :
    D →ₗ⁅R⁆ LeftLeibnizDerivation R (L ⧸ I) where
  toFun α := α.val.quotientMap I (hI α.val α.property)
  map_add' α β := LeftLeibnizDerivation.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    simp [map_add]
  map_smul' r α := LeftLeibnizDerivation.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    simp [map_smul]
  map_lie' {α β} := LeftLeibnizDerivation.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    simp [map_sub]

@[simp] theorem quotientDerivHom_apply (I : LeftLeibnizIdeal R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) (α : D) :
    I.quotientDerivHom D hI α = α.val.quotientMap I (hI α.val α.property) := rfl

theorem quotientDerivHom_apply_mkQ (I : LeftLeibnizIdeal R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) (α : D) (x : L) :
    I.quotientDerivHom D hI α (I.mkQ x) = I.mkQ (α.val x) := rfl

/-- Image Lie subalgebra of `D` in `LeftLeibnizDerivation R (L ⧸ I)`. -/
def quotientDerivSubalgebra (I : LeftLeibnizIdeal R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) :
    LieSubalgebra R (LeftLeibnizDerivation R (L ⧸ I)) :=
  (I.quotientDerivHom D hI).range

@[simp, grind =] theorem mem_quotientDerivSubalgebra_iff (I : LeftLeibnizIdeal R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D)
    {β : LeftLeibnizDerivation R (L ⧸ I)} :
    β ∈ I.quotientDerivSubalgebra D hI ↔ ∃ α : D, I.quotientDerivHom D hI α = β :=
  LieHom.mem_range (I.quotientDerivHom D hI) β

/-- `quotientDerivHom` maps the inner derivation `l_a` to `l_{I.mkQ a}`. -/
theorem quotientDerivHom_leftMulDeriv (I : LeftLeibnizIdeal R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D)
    (hAd : LeftLeibnizAlgebra.adSubalgebra R L ≤ D) (a : L) :
    I.quotientDerivHom D hI
        ⟨LeftLeibnizAlgebra.leftMulDeriv R L a,
          hAd (LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal R L a)⟩ =
      LeftLeibnizAlgebra.leftMulDeriv R (L ⧸ I) (I.mkQ a) := by
  ext q
  obtain ⟨x, rfl⟩ := I.mkQ_surjective q
  simp [I.mkQ.map_lie]

/-- Whenever `adSubalgebra R L ≤ D`, `adSubalgebra R (L ⧸ I)` is contained in
`I.quotientDerivSubalgebra D hI`. -/
theorem adSubalgebra_le_quotientDerivSubalgebra (I : LeftLeibnizIdeal R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D)
    (hAd : LeftLeibnizAlgebra.adSubalgebra R L ≤ D) :
    LeftLeibnizAlgebra.adSubalgebra R (L ⧸ I) ≤ I.quotientDerivSubalgebra D hI := by
  intro β hβ
  obtain ⟨q, rfl⟩ := (LeftLeibnizAlgebra.mem_adSubalgebra_iff R (L ⧸ I)).mp hβ
  obtain ⟨a, rfl⟩ := I.mkQ_surjective q
  exact ⟨⟨LeftLeibnizAlgebra.leftMulDeriv R L a,
      hAd (LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal R L a)⟩,
    I.quotientDerivHom_leftMulDeriv D hI hAd a⟩

private lemma finiteDimensional_finrank_le_quot_of_surjective {F : Type u} {V W : Type*}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (J : Submodule F V) [FiniteDimensional F (V ⧸ J)] (f : V →ₗ[F] W)
    (hf : Function.Surjective f) (hker : J ≤ LinearMap.ker f) :
    FiniteDimensional F W ∧ Module.finrank F W ≤ Module.finrank F (V ⧸ J) := by
  let g := J.liftQ f hker
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact ⟨FiniteDimensional.of_surjective g hg, LinearMap.finrank_le_finrank_of_surjective hg⟩

/-- Quotient codimension bound for `quotientDerivSubalgebra`: if `D ⧸ adIdealOfLe D hAd` is
finite-dimensional over a field `F`, then the corresponding quotient on `L ⧸ I` is
finite-dimensional of dimension at most `finrank F (D ⧸ adIdealOfLe D hAd)`. -/
theorem finiteDimensional_quotientDerivSubalgebra_quot_adIdeal {F : Type u} {A : Type v} [Field F]
    [LeftLeibnizRing A] [LeftLeibnizAlgebra F A] (I : LeftLeibnizIdeal F A)
    (D : LieSubalgebra F (LeftLeibnizDerivation F A))
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D)
    (hAd : LeftLeibnizAlgebra.adSubalgebra F A ≤ D)
    [FiniteDimensional F (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd)] :
    FiniteDimensional F
        (I.quotientDerivSubalgebra D hI ⧸
          LeftLeibnizAlgebra.adIdealOfLe (I.quotientDerivSubalgebra D hI)
            (I.adSubalgebra_le_quotientDerivSubalgebra D hI hAd)) ∧
      Module.finrank F
          (I.quotientDerivSubalgebra D hI ⧸
            LeftLeibnizAlgebra.adIdealOfLe (I.quotientDerivSubalgebra D hI)
              (I.adSubalgebra_le_quotientDerivSubalgebra D hI hAd)) ≤
        Module.finrank F (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd) := by
  let D' := I.quotientDerivSubalgebra D hI
  let J' := LeftLeibnizAlgebra.adIdealOfLe D' (I.adSubalgebra_le_quotientDerivSubalgebra D hI hAd)
  let f : D →ₗ[F] D' := (I.quotientDerivHom D hI).rangeRestrict.toLinearMap
  let compMap : D →ₗ[F] (D' ⧸ J'.toSubmodule) := J'.toSubmodule.mkQ.comp f
  refine finiteDimensional_finrank_le_quot_of_surjective
    (LeftLeibnizAlgebra.adIdealOfLe D hAd).toSubmodule compMap
    ((Submodule.mkQ_surjective _).comp (I.quotientDerivHom D hI).surjective_rangeRestrict) ?_
  intro α hα
  rw [LieSubmodule.mem_toSubmodule, LeftLeibnizAlgebra.mem_adIdealOfLe_iff,
    LeftLeibnizAlgebra.mem_adIdeal_iff] at hα
  obtain ⟨a, ha⟩ := hα
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule,
    LeftLeibnizAlgebra.mem_adIdealOfLe_iff, LeftLeibnizAlgebra.mem_adIdeal_iff]
  refine ⟨I.mkQ a, ?_⟩
  have hEq : (f α : LeftLeibnizDerivation F (A ⧸ I)) = I.quotientDerivHom D hI α := rfl
  have hαEq : α = ⟨LeftLeibnizAlgebra.leftMulDeriv F A a,
      hAd (LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal F A a)⟩ := Subtype.ext ha.symm
  rw [hEq, hαEq, I.quotientDerivHom_leftMulDeriv D hI hAd a]

end QuotientDeriv

end LeftLeibnizIdeal

namespace LeftLeibnizSubalgebra

section RestrictDeriv

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Lie algebra homomorphism sending `α ∈ D` to its restriction to a `D`-invariant left Leibniz
subalgebra `K`. -/
def restrictDerivHom (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D) :
    D →ₗ⁅R⁆ LeftLeibnizDerivation R ↥K where
  toFun α := α.val.restrictMap K (hK α.val α.property)
  map_add' _ _ := LeftLeibnizDerivation.ext fun _ ↦ Subtype.ext rfl
  map_smul' _ _ := LeftLeibnizDerivation.ext fun _ ↦ Subtype.ext rfl
  map_lie' := LeftLeibnizDerivation.ext fun _ ↦ Subtype.ext rfl

@[simp] theorem restrictDerivHom_apply (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D) (α : D) :
    K.restrictDerivHom D hK α = α.val.restrictMap K (hK α.val α.property) := rfl

theorem restrictDerivHom_apply_coe (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D) (α : D) (x : K) :
    ((K.restrictDerivHom D hK α x : K) : L) = α.val x := rfl

/-- Image Lie subalgebra of `D` in `LeftLeibnizDerivation R ↥K`. -/
def restrictDerivSubalgebra (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D) :
    LieSubalgebra R (LeftLeibnizDerivation R ↥K) :=
  (K.restrictDerivHom D hK).range

@[simp, grind =] theorem mem_restrictDerivSubalgebra_iff (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D)
    {β : LeftLeibnizDerivation R ↥K} :
    β ∈ K.restrictDerivSubalgebra D hK ↔ ∃ α : D, K.restrictDerivHom D hK α = β :=
  LieHom.mem_range (K.restrictDerivHom D hK) β

/-- `restrictDerivHom` maps the inner derivation `l_k` (`k : K`) to `l_k` on `↥K`. -/
theorem restrictDerivHom_leftMulDeriv (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D)
    (hAd : LeftLeibnizAlgebra.adSubalgebra R L ≤ D) (k : K) :
    K.restrictDerivHom D hK
        ⟨LeftLeibnizAlgebra.leftMulDeriv R L k,
          hAd (LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal R L k)⟩ =
      LeftLeibnizAlgebra.leftMulDeriv R ↥K k := by
  ext x
  simp [K.coe_bracket k x]

/-- Whenever `adSubalgebra R L ≤ D`, `adSubalgebra R ↥K` is contained in
`K.restrictDerivSubalgebra D hK`. -/
theorem adSubalgebra_le_restrictDerivSubalgebra (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D)
    (hAd : LeftLeibnizAlgebra.adSubalgebra R L ≤ D) :
    LeftLeibnizAlgebra.adSubalgebra R ↥K ≤ K.restrictDerivSubalgebra D hK := by
  intro β hβ
  obtain ⟨k, rfl⟩ := (LeftLeibnizAlgebra.mem_adSubalgebra_iff R ↥K).mp hβ
  exact ⟨⟨LeftLeibnizAlgebra.leftMulDeriv R L k,
      hAd (LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal R L k)⟩,
    K.restrictDerivHom_leftMulDeriv D hK hAd k⟩

/-- If `D` is finite-dimensional over a field `F`, then `K.restrictDerivSubalgebra D hK` is
finite-dimensional with `finrank ≤ finrank F D`. -/
theorem finiteDimensional_restrictDerivSubalgebra {F : Type u} {A : Type v} [Field F]
    [LeftLeibnizRing A] [LeftLeibnizAlgebra F A] (K : LeftLeibnizSubalgebra F A)
    (D : LieSubalgebra F (LeftLeibnizDerivation F A))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D) [FiniteDimensional F D] :
    FiniteDimensional F (K.restrictDerivSubalgebra D hK) ∧
      Module.finrank F (K.restrictDerivSubalgebra D hK) ≤ Module.finrank F D := by
  have hsurj : Function.Surjective (K.restrictDerivHom D hK).rangeRestrict.toLinearMap :=
    (K.restrictDerivHom D hK).surjective_rangeRestrict
  exact ⟨FiniteDimensional.of_surjective _ hsurj,
    LinearMap.finrank_le_finrank_of_surjective hsurj⟩

/-- If `D ⧸ adIdealOfLe D hAd` is finite-dimensional over a field `F`, then the quotient of
`K.restrictDerivSubalgebra D hK` by the image of `adIdealOfLe D hAd` is finite-dimensional of
dimension at most `finrank F (D ⧸ adIdealOfLe D hAd)`. -/
theorem finiteDimensional_restrictDerivSubalgebra_quot_map_adIdeal {F : Type u} {A : Type v}
    [Field F] [LeftLeibnizRing A] [LeftLeibnizAlgebra F A] (K : LeftLeibnizSubalgebra F A)
    (D : LieSubalgebra F (LeftLeibnizDerivation F A))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D)
    (hAd : LeftLeibnizAlgebra.adSubalgebra F A ≤ D)
    [FiniteDimensional F (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd)] :
    let J' := (LeftLeibnizAlgebra.adIdealOfLe D hAd).map (K.restrictDerivHom D hK).rangeRestrict
    FiniteDimensional F (K.restrictDerivSubalgebra D hK ⧸ J') ∧
      Module.finrank F (K.restrictDerivSubalgebra D hK ⧸ J') ≤
        Module.finrank F (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd) := by
  intro J'
  let f : D →ₗ[F] K.restrictDerivSubalgebra D hK :=
    (K.restrictDerivHom D hK).rangeRestrict.toLinearMap
  let compMap : D →ₗ[F] (K.restrictDerivSubalgebra D hK ⧸ J'.toSubmodule) :=
    J'.toSubmodule.mkQ.comp f
  refine LeftLeibnizIdeal.finiteDimensional_finrank_le_quot_of_surjective
    (LeftLeibnizAlgebra.adIdealOfLe D hAd).toSubmodule compMap
    ((Submodule.mkQ_surjective _).comp (K.restrictDerivHom D hK).surjective_rangeRestrict) ?_
  intro α hα
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule]
  exact LieIdeal.mem_map hα

/-- Codimension bound for `restrictDerivSubalgebra` modulo `Ad^l(K)`: if `D ⧸ adIdealOfLe D hAd`
and `A ⧸ K` are finite-dimensional over `F`, then `K.restrictDerivSubalgebra D hK ⧸ Ad^l(K)` is
finite-dimensional of dimension at most
`finrank F (D ⧸ adIdealOfLe D hAd) + finrank F (A ⧸ K.toSubmodule)`. -/
theorem finiteDimensional_restrictDerivSubalgebra_quot_adIdeal {F : Type u} {A : Type v}
    [Field F] [LeftLeibnizRing A] [LeftLeibnizAlgebra F A] (K : LeftLeibnizSubalgebra F A)
    (D : LieSubalgebra F (LeftLeibnizDerivation F A))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D)
    (hAd : LeftLeibnizAlgebra.adSubalgebra F A ≤ D)
    [FiniteDimensional F (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd)]
    [FiniteDimensional F (A ⧸ K.toSubmodule)] :
    FiniteDimensional F
        (K.restrictDerivSubalgebra D hK ⧸
          LeftLeibnizAlgebra.adIdealOfLe (K.restrictDerivSubalgebra D hK)
            (K.adSubalgebra_le_restrictDerivSubalgebra D hK hAd)) ∧
      Module.finrank F
          (K.restrictDerivSubalgebra D hK ⧸
            LeftLeibnizAlgebra.adIdealOfLe (K.restrictDerivSubalgebra D hK)
              (K.adSubalgebra_le_restrictDerivSubalgebra D hK hAd)) ≤
        Module.finrank F (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd) +
          Module.finrank F (A ⧸ K.toSubmodule) := by
  let D' := K.restrictDerivSubalgebra D hK
  let J' := LeftLeibnizAlgebra.adIdealOfLe D' (K.adSubalgebra_le_restrictDerivSubalgebra D hK hAd)
  let Q' := D' ⧸ J'
  let f : D →ₗ[F] D' := (K.restrictDerivHom D hK).rangeRestrict.toLinearMap
  have hf : Function.Surjective f := (K.restrictDerivHom D hK).surjective_rangeRestrict
  let adEmb : A →ₗ[F] D :=
    { toFun := fun a ↦ ⟨LeftLeibnizAlgebra.leftMulDeriv F A a,
        hAd (LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal F A a)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let ψ : A →ₗ[F] Q' := J'.toSubmodule.mkQ.comp (f.comp adEmb)
  have hkerK : K.toSubmodule ≤ LinearMap.ker ψ := by
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule,
      LeftLeibnizAlgebra.mem_adIdealOfLe_iff, LeftLeibnizAlgebra.mem_adIdeal_iff]
    exact ⟨⟨a, ha⟩, (K.restrictDerivHom_leftMulDeriv D hK hAd ⟨a, ha⟩).symm⟩
  let U : Submodule F Q' := LinearMap.range ψ
  let ψQuot : (A ⧸ K.toSubmodule) →ₗ[F] U :=
    (K.toSubmodule.liftQ ψ hkerK).codRestrict U fun q ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K.toSubmodule q
      exact ⟨a, rfl⟩
  have hψQuot_surj : Function.Surjective ψQuot := fun ⟨y, hy⟩ ↦ by
    obtain ⟨a, rfl⟩ := hy
    exact ⟨Submodule.Quotient.mk a, Subtype.ext rfl⟩
  have hfinU : FiniteDimensional F U := FiniteDimensional.of_surjective ψQuot hψQuot_surj
  have hrankU : Module.finrank F U ≤ Module.finrank F (A ⧸ K.toSubmodule) :=
    LinearMap.finrank_le_finrank_of_surjective hψQuot_surj
  let compMap : D →ₗ[F] (Q' ⧸ U) := U.mkQ.comp (J'.toSubmodule.mkQ.comp f)
  have hkerAd : (LeftLeibnizAlgebra.adIdealOfLe D hAd).toSubmodule ≤ LinearMap.ker compMap := by
    intro α hα
    rw [LieSubmodule.mem_toSubmodule, LeftLeibnizAlgebra.mem_adIdealOfLe_iff,
      LeftLeibnizAlgebra.mem_adIdeal_iff] at hα
    obtain ⟨a, ha⟩ := hα
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨a, by rw [show α = adEmb a from Subtype.ext ha.symm]; rfl⟩
  obtain ⟨hfinQ'U, hrankQ'U⟩ := LeftLeibnizIdeal.finiteDimensional_finrank_le_quot_of_surjective
    (LeftLeibnizAlgebra.adIdealOfLe D hAd).toSubmodule compMap
    ((Submodule.mkQ_surjective U).comp ((Submodule.mkQ_surjective _).comp hf)) hkerAd
  have hfinQ' : FiniteDimensional F Q' := Module.Finite.of_submodule_quotient U
  refine ⟨hfinQ', ?_⟩
  rw [← Submodule.finrank_quotient_add_finrank U]
  exact Nat.add_le_add hrankQ'U hrankU

/-- `dBracket L D K.toSubmodule` is contained in the image of
`dDerived (↥K) (K.restrictDerivSubalgebra D hK)` inside `L`. -/
theorem dBracket_le_map_dDerived_restrict (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D) :
    LeftLeibnizAlgebra.dBracket L D K.toSubmodule ≤
      (LeftLeibnizAlgebra.dDerived (↥K) (K.restrictDerivSubalgebra D hK)).map
        K.toSubmodule.subtype := by
  rw [LeftLeibnizAlgebra.dBracket_le_iff]
  intro α hα x hx
  refine ⟨K.restrictDerivHom D hK ⟨α, hα⟩ ⟨x, hx⟩, ?_, rfl⟩
  exact LeftLeibnizAlgebra.apply_mem_dDerived (↥K)
    (D := K.restrictDerivSubalgebra D hK) (α := K.restrictDerivHom D hK ⟨α, hα⟩)
    ⟨⟨α, hα⟩, rfl⟩ ⟨x, hx⟩

/-- Pushing forward `dDerived (↥K) (K.restrictDerivSubalgebra D hK)` along `K.toSubmodule.subtype`
recovers `dBracket L D K.toSubmodule`. -/
theorem map_dDerived_restrictDerivSubalgebra (K : LeftLeibnizSubalgebra R L)
    (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D) :
    (LeftLeibnizAlgebra.dDerived (↥K) (K.restrictDerivSubalgebra D hK)).map
        K.toSubmodule.subtype =
      LeftLeibnizAlgebra.dBracket L D K.toSubmodule := by
  refine le_antisymm ?_ (K.dBracket_le_map_dDerived_restrict D hK)
  rw [Submodule.map_le_iff_le_comap, LeftLeibnizAlgebra.dDerived_le_iff]
  intro β hβ x
  obtain ⟨α, rfl⟩ := (K.mem_restrictDerivSubalgebra_iff D hK).mp hβ
  exact LeftLeibnizAlgebra.apply_mem_dBracket L α.property x.property

/-- Counterexample on `LeftLeibnizWitness ℚ` showing that `finrank` of
`K.restrictDerivSubalgebra D hK ⧸ adIdealOfLe ...` can strictly exceed
`finrank` of `D ⧸ adIdealOfLe D hAd` (so the `+ finrank (A ⧸ K)` term in
`finiteDimensional_restrictDerivSubalgebra_quot_adIdeal` cannot be omitted). -/
theorem exists_restrictDerivSubalgebra_quot_adIdeal_finrank_gt :
    let L := LeftLeibnizWitness ℚ
    let K := (LeftLeibnizAlgebra.leftCenter ℚ L).toLeftLeibnizSubalgebra
    let D := LeftLeibnizAlgebra.adSubalgebra ℚ L
    let hK : LeftLeibnizDerivation.IsDInvariant K.toSubmodule D :=
      LeftLeibnizDerivation.leftCenter_isDInvariant D
    let hAd : LeftLeibnizAlgebra.adSubalgebra ℚ L ≤ D := le_rfl
    Module.finrank ℚ (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd) <
      Module.finrank ℚ
        (K.restrictDerivSubalgebra D hK ⧸
          LeftLeibnizAlgebra.adIdealOfLe (K.restrictDerivSubalgebra D hK)
            (K.adSubalgebra_le_restrictDerivSubalgebra D hK hAd)) := by
  intro L K D hK hAd
  rw [LeftLeibnizAlgebra.finrank_adSubalgebra_quot_adIdealOfLe]
  let D' := K.restrictDerivSubalgebra D hK
  let J' := LeftLeibnizAlgebra.adIdealOfLe D' (K.adSubalgebra_le_restrictDerivSubalgebra D hK hAd)
  have h1mem : LeftLeibnizAlgebra.leftMulDeriv ℚ L (LeftLeibnizWitness.mk 1 0) ∈ D :=
    LeftLeibnizAlgebra.leftMulDeriv_mem_adIdeal ℚ L _
  let α : D' :=
    ⟨K.restrictDerivHom D hK ⟨LeftLeibnizAlgebra.leftMulDeriv ℚ L (LeftLeibnizWitness.mk 1 0),
        h1mem⟩,
      ⟨⟨LeftLeibnizAlgebra.leftMulDeriv ℚ L (LeftLeibnizWitness.mk 1 0), h1mem⟩, rfl⟩⟩
  have h01 : LeftLeibnizWitness.mk (0 : ℚ) 1 ∈ K := by
    rw [LeftLeibnizIdeal.mem_toLeftLeibnizSubalgebra, LeftLeibnizWitness.mem_leftCenter_iff]; rfl
  have hα_notMem : α ∉ J' := by
    intro hα
    rw [LeftLeibnizAlgebra.mem_adIdealOfLe_iff, LeftLeibnizAlgebra.mem_adIdeal_iff] at hα
    obtain ⟨k, hk⟩ := hα
    have hk1 : (k : L).1 = 0 :=
      LeftLeibnizWitness.mem_leftCenter_iff.mp
        ((LeftLeibnizIdeal.mem_toLeftLeibnizSubalgebra _).mp k.property)
    have hval := congrArg (fun z : L ↦ z.2)
      (congrArg Subtype.val (DFunLike.congr_fun hk ⟨LeftLeibnizWitness.mk 0 1, h01⟩))
    have hL : (LeftLeibnizAlgebra.leftMulDeriv ℚ ↥K k ⟨LeftLeibnizWitness.mk 0 1, h01⟩ : L).2 =
        0 := by
      rw [LeftLeibnizAlgebra.leftMulDeriv_apply, K.coe_bracket, LeftLeibnizWitness.snd_lie, hk1,
        zero_mul]
    have hR : (α.val ⟨LeftLeibnizWitness.mk 0 1, h01⟩ : L).2 = 1 := by
      change (LeftLeibnizAlgebra.leftMulDeriv ℚ L (LeftLeibnizWitness.mk 1 0)
        (LeftLeibnizWitness.mk 0 1)).2 = 1
      rw [LeftLeibnizAlgebra.leftMulDeriv_apply, LeftLeibnizWitness.snd_lie,
        LeftLeibnizWitness.fst_mk, LeftLeibnizWitness.snd_mk, one_mul]
    rw [hL, hR] at hval
    exact zero_ne_one hval
  have hq_ne : (Submodule.Quotient.mk α : D' ⧸ J') ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule]
    exact hα_notMem
  have hnt : Nontrivial (D' ⧸ J') := ⟨⟨Submodule.Quotient.mk α, 0, hq_ne⟩⟩
  have hfinL : FiniteDimensional ℚ L :=
    (LinearEquiv.refl ℚ (ℚ × ℚ)).finiteDimensional
  have hfinD : FiniteDimensional ℚ D :=
    Submodule.finiteDimensional_of_le (le_top : D.toSubmodule ≤ ⊤)
  have hfinD' : FiniteDimensional ℚ D' := (K.finiteDimensional_restrictDerivSubalgebra D hK).1
  exact Module.finrank_pos

end RestrictDeriv

end LeftLeibnizSubalgebra

/-! ### Non-Lie cyclic witness with outer derivation and central separation -/

namespace CyclicLeibniz

section OuterDerivation

variable (R : Type u) [CommRing R]

/-- The explicit outer derivation `(a, b) ↦ (a, 2 * b)` on `CyclicLeibniz R`. -/
def scaleDeriv : LeftLeibnizDerivation R (CyclicLeibniz R) where
  toLinearMap :=
    { toFun := fun x ↦ mk x.1 (2 * x.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (mul_add 2 _ _)
      map_smul' := fun _ _ ↦ Prod.ext rfl (mul_left_comm 2 _ _) }
  leibniz' x y := Prod.ext (add_zero (0 : R)).symm <| by
    change 2 * (x.1 * y.1) = x.1 * y.1 + x.1 * y.1
    rw [two_mul]

@[simp] theorem scaleDeriv_apply (a b : R) : scaleDeriv R (mk a b) = mk a (2 * b) := rfl

@[simp] theorem scaleDeriv_fst (x : CyclicLeibniz R) : (scaleDeriv R x).1 = x.1 := rfl

@[simp] theorem scaleDeriv_snd (x : CyclicLeibniz R) : (scaleDeriv R x).2 = 2 * x.2 := rfl

/-- `scaleDeriv R` stabilizes every inner left-adjoint derivation via `[scaleDeriv, l_c] = l_c`. -/
theorem scaleDeriv_bracket_leftMulDeriv (c : CyclicLeibniz R) :
    ⁅scaleDeriv R, LeftLeibnizAlgebra.leftMulDeriv R (CyclicLeibniz R) c⁆ =
      LeftLeibnizAlgebra.leftMulDeriv R (CyclicLeibniz R) c := by
  rw [LeftLeibnizAlgebra.bracket_leftMulDeriv]
  ext x
  change ⁅scaleDeriv R c, x⁆ = ⁅c, x⁆
  rw [bracket_def, bracket_def, scaleDeriv_fst]

/-- Over any nontrivial commutative ring `R`, `scaleDeriv R` is not an inner left-adjoint
derivation of `CyclicLeibniz R`. -/
theorem scaleDeriv_notMem_adIdeal [Nontrivial R] :
    scaleDeriv R ∉ LeftLeibnizAlgebra.adIdeal R (CyclicLeibniz R) := by
  rw [LeftLeibnizAlgebra.mem_adIdeal_iff]
  rintro ⟨c, hc⟩
  have h1 : (LeftLeibnizAlgebra.leftMulDeriv R (CyclicLeibniz R) c (mk 1 0)).1 =
      (scaleDeriv R (mk 1 0)).1 := congrArg Prod.fst (DFunLike.congr_fun hc (mk 1 0))
  rw [LeftLeibnizAlgebra.leftMulDeriv_apply, fst_lie, scaleDeriv_fst, fst_mk] at h1
  exact zero_ne_one h1

/-- Over any nontrivial commutative ring `R`, `adIdeal R (CyclicLeibniz R)` is strictly smaller
than `⊤`. -/
theorem adIdeal_lt_top [Nontrivial R] :
    LeftLeibnizAlgebra.adIdeal R (CyclicLeibniz R) < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    scaleDeriv_notMem_adIdeal R (htop ▸ LieSubmodule.mem_top _)

/-- Over any nontrivial commutative ring `R`, `adSubalgebra R (CyclicLeibniz R)` is strictly
smaller than `⊤`. -/
theorem adSubalgebra_lt_top [Nontrivial R] :
    LeftLeibnizAlgebra.adSubalgebra R (CyclicLeibniz R) < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    scaleDeriv_notMem_adIdeal R <|
      (LeftLeibnizAlgebra.mem_adSubalgebra_iff R (CyclicLeibniz R)).mp
        (htop ▸ LieSubalgebra.mem_top (scaleDeriv R))

end OuterDerivation

section RationalSeparation

/-- `CyclicLeibniz ℚ` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalRat : FiniteDimensional ℚ (CyclicLeibniz ℚ) :=
  (LinearEquiv.refl ℚ (ℚ × ℚ)).finiteDimensional

/-- Over `ℚ`, the `⊤`-center of `CyclicLeibniz ℚ` is trivial (`⊥`). -/
theorem dCenter_top_eq_bot_rat :
    LeftLeibnizAlgebra.dCenter (CyclicLeibniz ℚ)
        (⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) le_top = ⊥ := by
  ext x
  rw [LeftLeibnizAlgebra.mem_dCenter_iff, LeftLeibnizIdeal.mem_bot]
  refine ⟨fun ⟨_, hD⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨fun _ ↦ by simp, fun _ _ ↦ map_zero _⟩⟩
  have h0 := hD (scaleDeriv ℚ) (LieSubalgebra.mem_top _)
  have h1 : x.1 = 0 := (congrArg Prod.fst h0).trans rfl
  have h2 : (2 : ℚ) * x.2 = 0 := (congrArg Prod.snd h0).trans rfl
  have h2' : x.2 = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact Prod.ext h1 h2'

/-- Over `ℚ`, the two-sided center of `CyclicLeibniz ℚ` is nontrivial (contains `(0, 1)`). -/
theorem center_ne_bot_rat :
    LeftLeibnizAlgebra.center ℚ (CyclicLeibniz ℚ) ≠ ⊥ := by
  intro hbot
  have hmem : mk (0 : ℚ) 1 ∈ LeftLeibnizAlgebra.center ℚ (CyclicLeibniz ℚ) := by
    rw [LeftLeibnizAlgebra.mem_center_iff]
    exact ⟨fun y ↦ Prod.ext rfl (zero_mul y.1), fun y ↦ Prod.ext rfl (mul_zero y.1)⟩
  rw [hbot, LeftLeibnizIdeal.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.snd hmem)

/-- On `CyclicLeibniz ℚ`, `dCenter _ ⊤ le_top` is strictly smaller than `center`. -/
theorem dCenter_top_lt_center_rat :
    LeftLeibnizAlgebra.dCenter (CyclicLeibniz ℚ)
        (⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) le_top <
      LeftLeibnizAlgebra.center ℚ (CyclicLeibniz ℚ) :=
  lt_of_le_of_ne (LeftLeibnizAlgebra.dCenter_le_center _ le_top) fun h ↦
    center_ne_bot_rat (h.symm.trans dCenter_top_eq_bot_rat)

/-- Over `ℚ`, the `⊤`-derived ideal of `CyclicLeibniz ℚ` equals `⊤`. -/
theorem dDerived_top_eq_top_rat :
    LeftLeibnizAlgebra.dDerived (CyclicLeibniz ℚ)
        (⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  have h1 : scaleDeriv ℚ (mk a (b / 2)) = mk a b := by
    rw [scaleDeriv_apply]
    exact congrArg (mk a) (mul_div_cancel₀ b two_ne_zero)
  change (mk a b : CyclicLeibniz ℚ) ∈ _
  rw [← h1]
  exact LeftLeibnizAlgebra.apply_mem_dDerived (CyclicLeibniz ℚ)
    (D := ⊤) (α := scaleDeriv ℚ) (LieSubalgebra.mem_top _) _

/-- Over `ℚ`, `derivedIdeal ℚ (CyclicLeibniz ℚ)` is strictly smaller than `⊤` (`(1, 0)` is not
in the derived ideal). -/
theorem derivedIdeal_lt_top_rat :
    LeftLeibnizAlgebra.derivedIdeal ℚ (CyclicLeibniz ℚ) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : mk (1 : ℚ) 0 ∈ (LeftLeibnizAlgebra.derivedIdeal ℚ (CyclicLeibniz ℚ)).toSubmodule := by
    rw [LeftLeibnizIdeal.mem_toSubmodule, htop]
    exact LeftLeibnizIdeal.mem_top _
  rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_def] at hmem
  have hfst : ∀ x ∈ Submodule.span ℚ {w : CyclicLeibniz ℚ |
      ∃ u ∈ (⊤ : Submodule ℚ (CyclicLeibniz ℚ)),
        ∃ v ∈ (⊤ : Submodule ℚ (CyclicLeibniz ℚ)), ⁅u, v⁆ = w}, x.1 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨_, _, _, _, rfl⟩ := h; exact fst_lie _ _
    | zero => rfl
    | add _ _ _ _ ha hb => exact congrArg₂ (· + ·) ha hb |>.trans (add_zero 0)
    | smul r _ _ ha => exact congrArg (r * ·) ha |>.trans (mul_zero r)
  exact one_ne_zero (hfst (mk 1 0) hmem)

/-- On `CyclicLeibniz ℚ`, `derivedIdeal` is strictly smaller than `dDerivedIdeal _ ⊤ le_top`. -/
theorem derivedIdeal_lt_dDerivedIdeal_top_rat :
    LeftLeibnizAlgebra.derivedIdeal ℚ (CyclicLeibniz ℚ) <
      LeftLeibnizAlgebra.dDerivedIdeal (CyclicLeibniz ℚ)
        (⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) le_top := by
  refine lt_of_le_of_ne (LeftLeibnizAlgebra.derivedIdeal_le_dDerivedIdeal _ le_top) fun h ↦ ?_
  have htop : LeftLeibnizAlgebra.derivedIdeal ℚ (CyclicLeibniz ℚ) = ⊤ := by
    rw [← LeftLeibnizIdeal.toSubmodule_inj, h, LeftLeibnizAlgebra.dDerivedIdeal_toSubmodule,
      dDerived_top_eq_top_rat, LeftLeibnizIdeal.top_toSubmodule]
  exact derivedIdeal_lt_top_rat.ne htop

/-- On `CyclicLeibniz ℚ`, the space of outer derivations `(⊤ / Ad^l)` has strictly positive
dimension. -/
theorem finrank_top_quot_adIdealOfLe_pos_rat :
    0 < Module.finrank ℚ
      ((⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) ⧸
        LeftLeibnizAlgebra.adIdealOfLe
          (⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) le_top) := by
  let D : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ)) := ⊤
  let J := LeftLeibnizAlgebra.adIdealOfLe D le_top
  let q : D ⧸ J := Submodule.Quotient.mk ⟨scaleDeriv ℚ, LieSubalgebra.mem_top _⟩
  have hq : q ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule,
      LeftLeibnizAlgebra.mem_adIdealOfLe_iff]
    exact scaleDeriv_notMem_adIdeal ℚ
  have hnt : Nontrivial (D ⧸ J) := ⟨⟨q, 0, hq⟩⟩
  exact Module.finrank_pos

end RationalSeparation

end CyclicLeibniz
