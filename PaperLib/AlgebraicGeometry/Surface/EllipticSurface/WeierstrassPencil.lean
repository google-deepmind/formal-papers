module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange

import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.Algebra.Polynomial.Homogenize.Roots
import TauCeti.Algebra.Polynomial.Homogenize.SignVariations
import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Polynomial Weierstrass Pencils, Surface Fibrations, and Projective-Line Chart Models

Over a commutative ring `R`, a one-parameter polynomial Weierstrass pencil is a Weierstrass curve
`W : WeierstrassCurve R[X]` over `R[X]`, cutting out an affine cubic family over `Spec R[X]` and a
proper projective Weierstrass surface `W.projModelOver : W.projModel ⟶ Spec R[X]` via `TauCeti`'s
projective model. Over a field `F`, base changing along `algebraMap F[X] (RatFunc F)` yields the
generic fibre `W.baseChange (RatFunc F)` under standard Lean axioms.

## Main definitions

* `PaperLib.WeierstrassCurve.splitCubic`: split-cubic Weierstrass curve
  `y² = (x - e₁)(x - e₂)(x - e₃)`.
* `PaperLib.WeierstrassCurve.affineScheme`, `PaperLib.WeierstrassCurve.affineOver`,
  `PaperLib.WeierstrassCurve.affineBaseChange`, `PaperLib.WeierstrassCurve.evalPencil`,
  `PaperLib.WeierstrassCurve.pencilStructureMorphism`: affine Weierstrass schemes, base-change
  morphisms, closed-fibre specialization, and pencil structural morphisms.
* `PaperLib.WeierstrassCurve.HasPencilDegreeBound`, `PaperLib.WeierstrassCurve.homBaseChange`,
  `PaperLib.WeierstrassCurve.inftyModel`, `PaperLib.WeierstrassCurve.shiftPencil`,
  `PaperLib.WeierstrassCurve.localChartModel`: level-`m` degree bounds, degree-homogenized base
  change, infinity models, and unified projective-line chart models on `OnePoint R`.
* `PaperLib.WeierstrassCurve.ordZeroOr`, `PaperLib.WeierstrassCurve.ratFuncOrdZero`: capped
  vanishing order at `X = 0` on `F[X]` and numerator vanishing order on `RatFunc F`.

## Main results

* `PaperLib.WeierstrassCurve.splitCubic_c₄`, `PaperLib.WeierstrassCurve.splitCubic_c₆`,
  `PaperLib.WeierstrassCurve.splitCubic_Δ`,
  `PaperLib.WeierstrassCurve.isElliptic_splitCubic_iff`,
  `PaperLib.WeierstrassCurve.splitCubic_zero_eq_freyCurve`: split-cubic Tate invariants,
  ellipticity criterion, and specialization to `TauCeti.freyCurve`.
* `PaperLib.WeierstrassCurve.isPullback_affineBaseChange`,
  `PaperLib.WeierstrassCurve.isPullback_affineEvalPencil`,
  `PaperLib.WeierstrassCurve.isPullback_affineGenericFibre`,
  `PaperLib.WeierstrassCurve.isPullback_projModelEvalPencil`,
  `PaperLib.WeierstrassCurve.isPullback_projModelGenericFibre`,
  `PaperLib.WeierstrassCurve.isPullback_projModelZero_evalPencil`,
  `PaperLib.WeierstrassCurve.isPullback_projModelZero_genericFibre`,
  `PaperLib.WeierstrassCurve.baseChange_ratFunc_injective`,
  `PaperLib.WeierstrassCurve.isElliptic_baseChange_ratFunc_iff`: flatness, finite type,
  integrality, Cartesian closed/generic fibre pullbacks, and generic-fibre ellipticity.
* `PaperLib.WeierstrassCurve.HasPencilDegreeBound.natDegree_c₄_le`,
  `PaperLib.WeierstrassCurve.HasPencilDegreeBound.natDegree_c₆_le`,
  `PaperLib.WeierstrassCurve.HasPencilDegreeBound.natDegree_Δ_le`,
  `PaperLib.WeierstrassCurve.homBaseChange_c₄`, `PaperLib.WeierstrassCurve.homBaseChange_c₆`,
  `PaperLib.WeierstrassCurve.homBaseChange_Δ`, `PaperLib.WeierstrassCurve.inftyModel_c₄`,
  `PaperLib.WeierstrassCurve.inftyModel_c₆`, `PaperLib.WeierstrassCurve.inftyModel_Δ`,
  `PaperLib.WeierstrassCurve.inftyModel_splitCubic`,
  `PaperLib.WeierstrassCurve.inftyModel_c₄_aeval_inv`,
  `PaperLib.WeierstrassCurve.inftyModel_c₆_aeval_inv`,
  `PaperLib.WeierstrassCurve.inftyModel_Δ_aeval_inv`,
  `PaperLib.WeierstrassCurve.exists_hasPencilDegreeBound`,
  `PaperLib.WeierstrassCurve.exists_not_hasPencilDegreeBound`: weighted degree bounds,
  homogeneous transformation laws, rational-function inversion formulas, and non-vacuity and
  non-tautology witnesses.
* `PaperLib.WeierstrassCurve.denom_eval_zero_ne_zero_of_eq_div`,
  `PaperLib.WeierstrassCurve.ratFuncOrdZero_div_of_eval_ne_zero`: denominator nonvanishing and
  exact vanishing-order calculation for rational fractions regular at `X = 0`.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces*,
  2nd ed., Springer-Verlag, Berlin, 2004, DOI: `10.1007/978-3-642-57739-0`.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  DOI: `10.1093/oso/9780198502845.001.0001`.
* J. Tate, *Algorithm for determining the type of a singular fiber in an elliptic pencil*,
  Lecture Notes in Math. **476**, Springer, 1975, 33–52, DOI: `10.1007/bfb0097582`.
* U. Persson, *Configurations of Kodaira fibers on rational elliptic surfaces*,
  Math. Z. **205** (1990), 1–47, DOI: `10.1007/bf02571223`.
* T. Shioda, *On the Mordell-Weil lattices*,
  Comment. Math. Univ. St. Pauli **39** (1990), 211–240.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

universe u

/-! ### Split-cubic Weierstrass curves -/

section SplitCubic
variable {R : Type*} [CommRing R]

/-- The split-cubic curve `y² = (x - e₁)(x - e₂)(x - e₃)` over a commutative ring `R`. -/
@[expose, simps a₂ a₄ a₆] def splitCubic (e₁ e₂ e₃ : R) : WeierstrassCurve R :=
  ⟨0, -(e₁ + e₂ + e₃), 0, e₁ * e₂ + e₂ * e₃ + e₃ * e₁, -(e₁ * e₂ * e₃)⟩

/-- The `a₁` coefficient of `splitCubic e₁ e₂ e₃` vanishes. -/
@[grind =] lemma splitCubic_a₁ (e₁ e₂ e₃ : R) : (splitCubic e₁ e₂ e₃).a₁ = 0 := rfl

/-- The `a₃` coefficient of `splitCubic e₁ e₂ e₃` vanishes. -/
@[grind =] lemma splitCubic_a₃ (e₁ e₂ e₃ : R) : (splitCubic e₁ e₂ e₃).a₃ = 0 := rfl
attribute [grind =] splitCubic_a₂ splitCubic_a₄ splitCubic_a₆
/-- Definitional unfolding of `splitCubic e₁ e₂ e₃`. -/
lemma splitCubic_def (e₁ e₂ e₃ : R) :
    splitCubic e₁ e₂ e₃ = ⟨0, -(e₁ + e₂ + e₃), 0, e₁ * e₂ + e₂ * e₃ + e₃ * e₁, -(e₁ * e₂ * e₃)⟩ :=
  rfl

/-- Every split-cubic Weierstrass curve lies in characteristic-`≠ 2` normal form. -/
instance instIsCharNeTwoNFSplitCubic (e₁ e₂ e₃ : R) : (splitCubic e₁ e₂ e₃).IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- Ring-homomorphism base change commutes with `splitCubic`. -/
@[simp, grind =] lemma map_splitCubic {S : Type*} [CommRing S] (φ : R →+* S) (e₁ e₂ e₃ : R) :
    (splitCubic e₁ e₂ e₃).map φ = splitCubic (φ e₁) (φ e₂) (φ e₃) := by ext <;> simp

/-- Algebra base change commutes with `splitCubic`. -/
@[simp, grind =] lemma baseChange_splitCubic {S : Type*} [CommRing S] [Algebra R S] (e₁ e₂ e₃ : R) :
    (splitCubic e₁ e₂ e₃).baseChange S =
      splitCubic (algebraMap R S e₁) (algebraMap R S e₂) (algebraMap R S e₃) :=
  map_splitCubic (algebraMap R S) e₁ e₂ e₃

/-- Swapping the first two roots leaves `splitCubic` unchanged. -/
lemma splitCubic_comm (e₁ e₂ e₃ : R) : splitCubic e₂ e₁ e₃ = splitCubic e₁ e₂ e₃ := by
  rw [splitCubic_def, splitCubic_def]; congr 1 <;> ring

/-- Cyclically rotating the three roots leaves `splitCubic` unchanged. -/
lemma splitCubic_rotate (e₁ e₂ e₃ : R) : splitCubic e₂ e₃ e₁ = splitCubic e₁ e₂ e₃ := by
  rw [splitCubic_def, splitCubic_def]; congr 1 <;> ring

/-- The Tate invariant `c₄` of `splitCubic e₁ e₂ e₃`. -/
theorem splitCubic_c₄ (e₁ e₂ e₃ : R) :
    (splitCubic e₁ e₂ e₃).c₄ =
      16 * ((e₁ - e₂) ^ 2 + (e₂ - e₃) ^ 2 - (e₁ - e₂) * (e₃ - e₂)) := by
  rw [c₄_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄]; ring

/-- The Tate invariant `c₆` of `splitCubic e₁ e₂ e₃`. -/
theorem splitCubic_c₆ (e₁ e₂ e₃ : R) :
    (splitCubic e₁ e₂ e₃).c₆ =
      32 * (2 * e₁ - e₂ - e₃) * (2 * e₂ - e₃ - e₁) * (2 * e₃ - e₁ - e₂) := by
  rw [c₆_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄, splitCubic_a₆]; ring

/-- The discriminant `Δ` of `splitCubic e₁ e₂ e₃` equals `16 ((e₁ - e₂)(e₂ - e₃)(e₃ - e₁))²`. -/
theorem splitCubic_Δ (e₁ e₂ e₃ : R) :
    (splitCubic e₁ e₂ e₃).Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 := by
  rw [Δ_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄, splitCubic_a₆]; ring

/-- Over a domain with `(2 : R) ≠ 0`, `splitCubic` has `Δ ≠ 0` when the roots are distinct. -/
lemma splitCubic_Δ_ne_zero [IsDomain R] {e₁ e₂ e₃ : R} (h2 : (2 : R) ≠ 0)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h31 : e₃ ≠ e₁) : (splitCubic e₁ e₂ e₃).Δ ≠ 0 := by
  rw [splitCubic_Δ, show (16 : R) = 2 ^ 4 by norm_num]
  exact mul_ne_zero (pow_ne_zero 4 h2) <| pow_ne_zero 2 <|
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23)) (sub_ne_zero.mpr h31)

/-- `splitCubic e₁ e₂ e₃` over `R` is elliptic iff `2` and all root differences are units. -/
theorem isElliptic_splitCubic_iff {e₁ e₂ e₃ : R} :
    (splitCubic e₁ e₂ e₃).IsElliptic ↔
      IsUnit (2 : R) ∧ IsUnit (e₁ - e₂) ∧ IsUnit (e₂ - e₃) ∧ IsUnit (e₃ - e₁) := by
  rw [isElliptic_iff, splitCubic_Δ, show (16 : R) = 2 ^ 4 by norm_num]
  simp only [IsUnit.mul_iff, isUnit_pow_iff (by norm_num : (4 : ℕ) ≠ 0),
    isUnit_pow_iff (by norm_num : (2 : ℕ) ≠ 0), and_assoc]

/-- Specializing `splitCubic` to roots `0`, `A`, and `-B` recovers `TauCeti.freyCurve A B`. -/
@[simp, grind =] theorem splitCubic_zero_eq_freyCurve (A B : R) :
    splitCubic 0 A (-B) = TauCeti.freyCurve A B := by ext <;> simp; ring
end SplitCubic

/-! ### Affine Weierstrass schemes and arbitrary base change -/

section AffineScheme
open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct Polynomial.Bivariate
variable {A : Type u} [CommRing A]
private lemma algebraMap_coordinateRing (W : WeierstrassCurve A) (a : A) :
    algebraMap A W.toAffine.CoordinateRing a = Affine.CoordinateRing.mk W.toAffine (C (C a)) := by
  rw [IsScalarTower.algebraMap_apply A A[X] W.toAffine.CoordinateRing,
    Polynomial.algebraMap_eq, AdjoinRoot.algebraMap_eq, AdjoinRoot.of]; rfl

section CoordinateRingPushout
variable {B : Type u} [CommRing B] [Algebra A B] (W : WeierstrassCurve A)
private noncomputable def coordMapAlgHom :
    W.toAffine.CoordinateRing →ₐ[A] (W.map (algebraMap A B)).toAffine.CoordinateRing where
  toRingHom := Affine.CoordinateRing.map W.toAffine (algebraMap A B)
  commutes' a := by
    change Affine.CoordinateRing.map W.toAffine (algebraMap A B)
        (algebraMap A W.toAffine.CoordinateRing a) =
      algebraMap A (W.map (algebraMap A B)).toAffine.CoordinateRing a
    rw [algebraMap_coordinateRing W a, IsScalarTower.algebraMap_apply A B _,
      algebraMap_coordinateRing (W.map (algebraMap A B)) _, Affine.CoordinateRing.map_mk]; simp

private noncomputable def polyToTensor : B[X] →ₐ[B] B ⊗[A] W.toAffine.CoordinateRing :=
  Polynomial.aeval ((1 : B) ⊗ₜ[A] Affine.CoordinateRing.mk W.toAffine (C X))

private lemma eval₂_poly_in_tensor :
    Polynomial.eval₂ (↑(polyToTensor (B := B) W) : B[X] →+* B ⊗[A] W.toAffine.CoordinateRing)
      ((1 : B) ⊗ₜ[A] AdjoinRoot.root W.toAffine.polynomial)
      (W.map (algebraMap A B)).toAffine.polynomial = 0 := by
  change Polynomial.eval₂ (polyToTensor (B := B) W).toRingHom _ _ = 0
  rw [Affine.map_polynomial W.toAffine (algebraMap A B), Polynomial.eval₂_map]
  let inc := (Algebra.TensorProduct.includeRight (R := A) (A := B)
    (B := W.toAffine.CoordinateRing)).toRingHom
  have hcomp : (polyToTensor (B := B) W).toRingHom.comp (Polynomial.mapRingHom (algebraMap A B)) =
      inc.comp (AdjoinRoot.of W.toAffine.polynomial) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coe_mapRingHom, Polynomial.map_C, polyToTensor, Polynomial.aeval_C,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        inc, Algebra.TensorProduct.includeRight_apply]
      rw [Algebra.TensorProduct.tmul_one_eq_one_tmul, algebraMap_coordinateRing W a]; rfl
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coe_mapRingHom, Polynomial.map_X, polyToTensor, Polynomial.aeval_X, inc,
        Algebra.TensorProduct.includeRight_apply, AdjoinRoot.of]
  have hroot : ((1 : B) ⊗ₜ[A] AdjoinRoot.root W.toAffine.polynomial) =
      inc (AdjoinRoot.root W.toAffine.polynomial) := rfl
  rw [hcomp, hroot, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

private noncomputable def coordToTensor :
    (W.map (algebraMap A B)).toAffine.CoordinateRing →ₐ[B] B ⊗[A] W.toAffine.CoordinateRing :=
  AdjoinRoot.liftAlgHom _ (polyToTensor (B := B) W)
    ((1 : B) ⊗ₜ[A] AdjoinRoot.root W.toAffine.polynomial) (eval₂_poly_in_tensor (B := B) W)

private noncomputable def tensorToCoord :
    B ⊗[A] W.toAffine.CoordinateRing →ₐ[B] (W.map (algebraMap A B)).toAffine.CoordinateRing :=
  Algebra.TensorProduct.lift (Algebra.ofId B _) (coordMapAlgHom W) fun _ _ ↦ Commute.all _ _

private lemma tensorToCoord_comp_coordToTensor :
    (tensorToCoord (B := B) W).comp (coordToTensor (B := B) W) = AlgHom.id B _ := by
  apply AdjoinRoot.algHom_ext'
  · apply AlgHom.ext_of_adjoin_eq_top (s := {X}) (by rw [← Polynomial.adjoin_X])
    rintro _ rfl; simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply]
    change (tensorToCoord (B := B) W) ((coordToTensor (B := B) W) (AdjoinRoot.of _ X)) =
      Affine.CoordinateRing.mk (W.map (algebraMap A B)).toAffine (C X)
    rw [coordToTensor, AdjoinRoot.liftAlgHom_of, polyToTensor, Polynomial.aeval_X, tensorToCoord,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change Affine.CoordinateRing.map W.toAffine (algebraMap A B)
      (Affine.CoordinateRing.mk W.toAffine (C X)) = _
    rw [Affine.CoordinateRing.map_mk]; simp
  · rw [AlgHom.comp_apply, coordToTensor, AdjoinRoot.liftAlgHom_root, tensorToCoord,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.id_apply]
    change Affine.CoordinateRing.map W.toAffine (algebraMap A B)
      (Affine.CoordinateRing.mk W.toAffine Y) =
      Affine.CoordinateRing.mk (W.map (algebraMap A B)).toAffine Y
    rw [Affine.CoordinateRing.map_mk]; simp

private lemma coordToTensor_comp_tensorToCoord :
    (coordToTensor (B := B) W).comp (tensorToCoord (B := B) W) = AlgHom.id B _ := by
  apply Algebra.TensorProduct.ext (by ext)
  apply AdjoinRoot.algHom_ext'
  · apply AlgHom.ext_of_adjoin_eq_top (s := {X}) (by rw [← Polynomial.adjoin_X])
    rintro _ rfl
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      Algebra.TensorProduct.includeRight_apply, tensorToCoord, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, AlgHom.id_apply, AdjoinRoot.ofAlgHom]
    change (coordToTensor (B := B) W) (Affine.CoordinateRing.map W.toAffine (algebraMap A B)
      (Affine.CoordinateRing.mk W.toAffine (C X))) = 1 ⊗ₜ[A] Affine.CoordinateRing.mk _ (C X)
    rw [Affine.CoordinateRing.map_mk]; simp only [map_C, coe_mapRingHom, map_X]
    change (coordToTensor (B := B) W) (AdjoinRoot.of _ X) = _
    rw [coordToTensor, AdjoinRoot.liftAlgHom_of, polyToTensor, Polynomial.aeval_X]
  · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      Algebra.TensorProduct.includeRight_apply, tensorToCoord, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, AlgHom.id_apply]
    change (coordToTensor (B := B) W) (Affine.CoordinateRing.map W.toAffine (algebraMap A B)
      (Affine.CoordinateRing.mk W.toAffine Y)) = 1 ⊗ₜ[A] AdjoinRoot.root W.toAffine.polynomial
    rw [Affine.CoordinateRing.map_mk, map_X]; exact AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma coordinateRing_isPushout_of_algebra :
    IsPushout (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A W.toAffine.CoordinateRing))
      (CommRingCat.ofHom (algebraMap B (W.map (algebraMap A B)).toAffine.CoordinateRing))
      (CommRingCat.ofHom (Affine.CoordinateRing.map W.toAffine (algebraMap A B))) := by
  let e : B ⊗[A] W.toAffine.CoordinateRing ≃ₐ[B]
      (W.map (algebraMap A B)).toAffine.CoordinateRing :=
    AlgEquiv.ofAlgHom (tensorToCoord (B := B) W) (coordToTensor (B := B) W)
      (tensorToCoord_comp_coordToTensor (B := B) W) (coordToTensor_comp_tensorToCoord (B := B) W)
  refine (CommRingCat.isPushout_tensorProduct A B W.toAffine.CoordinateRing).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toCommRingCatIso (by simp) (by simp)
    (CommRingCat.hom_ext (RingHom.ext e.commutes)) (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  change tensorToCoord (B := B) W (1 ⊗ₜ[A] x) = Affine.CoordinateRing.map W.toAffine _ x
  rw [tensorToCoord, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
end CoordinateRingPushout

/-- The affine Weierstrass scheme `Spec A[W] = Spec (A[X, Y] ⧸ ⟨W(X, Y)⟩)` of `W`. -/
@[expose] noncomputable def affineScheme (W : WeierstrassCurve A) : Scheme.{u} :=
  Spec (.of W.toAffine.CoordinateRing)

/-- Definitional unfolding of `affineScheme W` as `Spec` of the affine coordinate ring. -/
lemma affineScheme_def (W : WeierstrassCurve A) :
    affineScheme W = Spec (.of W.toAffine.CoordinateRing) := rfl

/-- The affine structure morphism `affineScheme W ⟶ Spec A` induced by `algebraMap A A[W]`. -/
@[expose] noncomputable def affineOver (W : WeierstrassCurve A) :
    affineScheme W ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A W.toAffine.CoordinateRing))

/-- Definitional unfolding of the affine structure morphism `affineOver W`. -/
lemma affineOver_def (W : WeierstrassCurve A) :
    affineOver W = Spec.map (CommRingCat.ofHom (algebraMap A W.toAffine.CoordinateRing)) := rfl

/-- The base-change morphism `affineScheme (W.map f) ⟶ affineScheme W` along `f : A →+* B`. -/
@[expose] noncomputable def affineBaseChange {B : Type u} [CommRing B] (W : WeierstrassCurve A)
    (f : A →+* B) : affineScheme (W.map f) ⟶ affineScheme W :=
  Spec.map (CommRingCat.ofHom (Affine.CoordinateRing.map W.toAffine f))

/-- Definitional unfolding of the affine base-change morphism `affineBaseChange W f`. -/
lemma affineBaseChange_def {B : Type u} [CommRing B] (W : WeierstrassCurve A) (f : A →+* B) :
    affineBaseChange W f = Spec.map (CommRingCat.ofHom (Affine.CoordinateRing.map W.toAffine f)) :=
  rfl

/-- For every Weierstrass curve `W` over `A`, `affineOver W` is flat (`A[W]` is free over `A`). -/
instance instFlatAffineOver (W : WeierstrassCurve A) : Flat (affineOver W) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap A W.toAffine.CoordinateRing)))
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  exact Module.Flat.of_free

/-- For every Weierstrass curve `W` over `A`, `affineOver W` is locally of finite type. -/
instance instLocallyOfFiniteTypeAffineOver (W : WeierstrassCurve A) :
    LocallyOfFiniteType (affineOver W) := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A W.toAffine.CoordinateRing)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
    CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]; infer_instance

/-- Over an integral domain `A`, `affineScheme W` is an integral scheme. -/
instance instIsIntegralAffineScheme [IsDomain A] (W : WeierstrassCurve A) :
    AlgebraicGeometry.IsIntegral (affineScheme W) := by rw [affineScheme_def]; infer_instance

/-- `affineScheme (W.map f)` over `Spec B` is the pullback of `affineOver W` along `Spec f`. -/
theorem isPullback_affineBaseChange {B : Type u} [CommRing B] (W : WeierstrassCurve A)
    (f : A →+* B) :
    IsPullback (affineOver (W.map f)) (affineBaseChange W f)
      (Spec.map (CommRingCat.ofHom f)) (affineOver W) := by
  let : Algebra A B := f.toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (coordinateRing_isPushout_of_algebra (B := B) W)

/-- The affine base-change morphism lies over `Spec f : Spec B ⟶ Spec A`. -/
@[reassoc (attr := simp), grind =]
theorem affineBaseChange_affineOver {B : Type u} [CommRing B] (W : WeierstrassCurve A)
    (f : A →+* B) :
    affineBaseChange W f ≫ affineOver W =
      affineOver (W.map f) ≫ Spec.map (CommRingCat.ofHom f) :=
  (isPullback_affineBaseChange W f).w.symm
end AffineScheme

/-! ### Specializations and fibrations of polynomial Weierstrass pencils -/

section PencilSpecializations
open AlgebraicGeometry CategoryTheory Polynomial

section EvalPencil
variable {R : Type*} [CommRing R]

/-- Specializes a polynomial Weierstrass pencil `W : WeierstrassCurve R[X]` at `v : R`. -/
@[expose] noncomputable def evalPencil (v : R) (W : WeierstrassCurve R[X]) : WeierstrassCurve R :=
  W.map (Polynomial.evalRingHom v)

/-- Definitional unfolding of `evalPencil v W` as `W.map (Polynomial.evalRingHom v)`. -/
lemma evalPencil_def (v : R) (W : WeierstrassCurve R[X]) :
    evalPencil v W = W.map (Polynomial.evalRingHom v) := rfl

section EvalSimp
variable (v : R) (W : WeierstrassCurve R[X])
/-- The `a₁` coefficient of `evalPencil v W` is `W.a₁.eval v`. -/
@[simp, grind =] lemma evalPencil_a₁ : (evalPencil v W).a₁ = W.a₁.eval v := rfl

/-- The `a₂` coefficient of `evalPencil v W` is `W.a₂.eval v`. -/
@[simp, grind =] lemma evalPencil_a₂ : (evalPencil v W).a₂ = W.a₂.eval v := rfl

/-- The `a₃` coefficient of `evalPencil v W` is `W.a₃.eval v`. -/
@[simp, grind =] lemma evalPencil_a₃ : (evalPencil v W).a₃ = W.a₃.eval v := rfl

/-- The `a₄` coefficient of `evalPencil v W` is `W.a₄.eval v`. -/
@[simp, grind =] lemma evalPencil_a₄ : (evalPencil v W).a₄ = W.a₄.eval v := rfl

/-- The `a₆` coefficient of `evalPencil v W` is `W.a₆.eval v`. -/
@[simp, grind =] lemma evalPencil_a₆ : (evalPencil v W).a₆ = W.a₆.eval v := rfl

/-- The `b₂` invariant of `evalPencil v W` is `W.b₂.eval v`. -/
@[simp, grind =] lemma evalPencil_b₂ : (evalPencil v W).b₂ = W.b₂.eval v := W.map_b₂ _

/-- The `b₄` invariant of `evalPencil v W` is `W.b₄.eval v`. -/
@[simp, grind =] lemma evalPencil_b₄ : (evalPencil v W).b₄ = W.b₄.eval v := W.map_b₄ _

/-- The `b₆` invariant of `evalPencil v W` is `W.b₆.eval v`. -/
@[simp, grind =] lemma evalPencil_b₆ : (evalPencil v W).b₆ = W.b₆.eval v := W.map_b₆ _

/-- The `b₈` invariant of `evalPencil v W` is `W.b₈.eval v`. -/
@[simp, grind =] lemma evalPencil_b₈ : (evalPencil v W).b₈ = W.b₈.eval v := W.map_b₈ _

/-- The `c₄` invariant of `evalPencil v W` is `W.c₄.eval v`. -/
@[simp, grind =] lemma evalPencil_c₄ : (evalPencil v W).c₄ = W.c₄.eval v := W.map_c₄ _

/-- The `c₆` invariant of `evalPencil v W` is `W.c₆.eval v`. -/
@[simp, grind =] lemma evalPencil_c₆ : (evalPencil v W).c₆ = W.c₆.eval v := W.map_c₆ _

/-- The discriminant `Δ` of `evalPencil v W` is `W.Δ.eval v`. -/
@[simp, grind =] lemma evalPencil_Δ : (evalPencil v W).Δ = W.Δ.eval v := W.map_Δ _
end EvalSimp

/-- Evaluating `splitCubic e₁ e₂ e₃` at `v` evaluates each root polynomial at `v`. -/
@[simp, grind =] lemma evalPencil_splitCubic (v : R) (e₁ e₂ e₃ : R[X]) :
    evalPencil v (splitCubic e₁ e₂ e₃) = splitCubic (e₁.eval v) (e₂.eval v) (e₃.eval v) :=
  map_splitCubic (Polynomial.evalRingHom v) e₁ e₂ e₃
end EvalPencil

section PencilSchemes
variable {R : Type u} [CommRing R]

/-- The structural morphism `affineScheme W ⟶ Spec R` of an affine Weierstrass pencil over `R`. -/
@[expose] noncomputable def pencilStructureMorphism (W : WeierstrassCurve R[X]) :
    affineScheme W ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R W.toAffine.CoordinateRing))

/-- Definitional unfolding of `pencilStructureMorphism W`. -/
lemma pencilStructureMorphism_def (W : WeierstrassCurve R[X]) :
    pencilStructureMorphism W =
      Spec.map (CommRingCat.ofHom (algebraMap R W.toAffine.CoordinateRing)) := rfl

/-- Composing `affineOver W` with `Spec R[X] ⟶ Spec R` recovers `pencilStructureMorphism W`. -/
@[reassoc (attr := simp), grind =]
theorem affineOver_comp_toSpecRing (W : WeierstrassCurve R[X]) :
    affineOver W ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = pencilStructureMorphism W := by
  change Spec.map (CommRingCat.ofHom (algebraMap R[X] W.toAffine.CoordinateRing)) ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) =
    Spec.map (CommRingCat.ofHom (algebraMap R W.toAffine.CoordinateRing))
  rw [← Polynomial.algebraMap_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

/-- `pencilStructureMorphism W` over `Spec R` is locally of finite type. -/
instance instLocallyOfFiniteTypePencilStructureMorphism (W : WeierstrassCurve R[X]) :
    LocallyOfFiniteType (pencilStructureMorphism W) := by
  rw [← affineOver_comp_toSpecRing]
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))) := by
    rw [← Polynomial.algebraMap_eq, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
      CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]; infer_instance
  infer_instance

section EvalPullbacks
variable (v : R) (W : WeierstrassCurve R[X])
/-- Cartesian closed-fibre pullback square for `affineOver W` at `v : R`. -/
theorem isPullback_affineEvalPencil :
    IsPullback (affineOver (evalPencil v W)) (affineBaseChange W (Polynomial.evalRingHom v))
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom v))) (affineOver W) :=
  isPullback_affineBaseChange W (Polynomial.evalRingHom v)

/-- Cartesian closed-fibre pullback square for `W.projModelOver` at `v : R`. -/
theorem isPullback_projModelEvalPencil :
    IsPullback (W.projModelBaseChange (Polynomial.evalRingHom v)) (evalPencil v W).projModelOver
      W.projModelOver (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom v))) :=
  W.isPullback_projModelBaseChange (Polynomial.evalRingHom v)

/-- Zero-section pullback square for `(evalPencil v W).projModelZero` at `v : R`. -/
theorem isPullback_projModelZero_evalPencil :
    IsPullback (evalPencil v W).projModelZero
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom v)))
      (W.projModelBaseChange (Polynomial.evalRingHom v)) W.projModelZero :=
  W.isPullback_projModelZero_projModelBaseChange (Polynomial.evalRingHom v)
end EvalPullbacks
end PencilSchemes

section GenericFibre
section GenericPullbacks
variable {F : Type u} [Field F] (W : WeierstrassCurve F[X])
/-- Cartesian generic-fibre pullback square for `affineOver W` over `Spec (RatFunc F)`. -/
theorem isPullback_affineGenericFibre :
    IsPullback (affineOver (W.baseChange (RatFunc F)))
      (affineBaseChange W (algebraMap F[X] (RatFunc F)))
      (Spec.map (CommRingCat.ofHom (algebraMap F[X] (RatFunc F)))) (affineOver W) :=
  isPullback_affineBaseChange W (algebraMap F[X] (RatFunc F))

/-- Cartesian generic-fibre pullback square for `W.projModelOver` over `Spec (RatFunc F)`. -/
theorem isPullback_projModelGenericFibre :
    IsPullback (W.projModelBaseChange (algebraMap F[X] (RatFunc F)))
      (W.baseChange (RatFunc F)).projModelOver W.projModelOver
      (Spec.map (CommRingCat.ofHom (algebraMap F[X] (RatFunc F)))) :=
  W.isPullback_projModelBaseChange (algebraMap F[X] (RatFunc F))

/-- Zero-section pullback square for `(W.baseChange (RatFunc F)).projModelZero`. -/
theorem isPullback_projModelZero_genericFibre :
    IsPullback (W.baseChange (RatFunc F)).projModelZero
      (Spec.map (CommRingCat.ofHom (algebraMap F[X] (RatFunc F))))
      (W.projModelBaseChange (algebraMap F[X] (RatFunc F))) W.projModelZero :=
  W.isPullback_projModelZero_projModelBaseChange (algebraMap F[X] (RatFunc F))
end GenericPullbacks

/-- Base changing polynomial Weierstrass pencils over `F[X]` to `RatFunc F` is injective. -/
lemma baseChange_ratFunc_injective {F : Type*} [Field F] :
    Function.Injective (fun W : WeierstrassCurve F[X] ↦ W.baseChange (RatFunc F)) := by
  intro W₁ W₂ h; have hinj := RatFunc.algebraMap_injective F; ext : 1
  exacts [hinj (congrArg a₁ h), hinj (congrArg a₂ h), hinj (congrArg a₃ h),
    hinj (congrArg a₄ h), hinj (congrArg a₆ h)]

/-- Over a field `F`, `(W.baseChange (RatFunc F)).IsElliptic` holds iff `W.Δ ≠ 0` in `F[X]`. -/
theorem isElliptic_baseChange_ratFunc_iff {F : Type*} [Field F] (W : WeierstrassCurve F[X]) :
    (W.baseChange (RatFunc F)).IsElliptic ↔ W.Δ ≠ 0 := by
  rw [isElliptic_iff, baseChange, map_Δ, isUnit_iff_ne_zero,
    map_ne_zero_iff _ (RatFunc.algebraMap_injective F)]
end GenericFibre
end PencilSpecializations

/-! ### Level-`m` degree bounds, projective-line chart models, and homogenized base change -/

section ChartModelsAndHomBaseChange
open Polynomial
open scoped OnePoint

section CommRing
variable {R : Type*} [CommRing R]

/-- A polynomial Weierstrass pencil `W : WeierstrassCurve R[X]` satisfies `HasPencilDegreeBound W m`
if `natDegree W.aᵢ ≤ i * m` for each `i ∈ {1, 2, 3, 4, 6}`. -/
@[expose] def HasPencilDegreeBound (W : WeierstrassCurve R[X]) (m : ℕ) : Prop :=
  W.a₁.natDegree ≤ m ∧ W.a₂.natDegree ≤ 2 * m ∧ W.a₃.natDegree ≤ 3 * m ∧
    W.a₄.natDegree ≤ 4 * m ∧ W.a₆.natDegree ≤ 6 * m

/-- Characterization of `HasPencilDegreeBound W m` as the five coefficient degree bounds. -/
@[grind =] lemma hasPencilDegreeBound_iff (W : WeierstrassCurve R[X]) (m : ℕ) :
    HasPencilDegreeBound W m ↔
      W.a₁.natDegree ≤ m ∧ W.a₂.natDegree ≤ 2 * m ∧ W.a₃.natDegree ≤ 3 * m ∧
        W.a₄.natDegree ≤ 4 * m ∧ W.a₆.natDegree ≤ 6 * m := Iff.rfl

section BoundProjections
variable {W : WeierstrassCurve R[X]} {m : ℕ}
/-- Degree bound `W.a₁.natDegree ≤ m` from `HasPencilDegreeBound W m`. -/
lemma HasPencilDegreeBound.natDegree_a₁_le (h : HasPencilDegreeBound W m) : W.a₁.natDegree ≤ m :=
  h.1

/-- Degree bound `W.a₂.natDegree ≤ 2 * m` from `HasPencilDegreeBound W m`. -/
lemma HasPencilDegreeBound.natDegree_a₂_le (h : HasPencilDegreeBound W m) :
    W.a₂.natDegree ≤ 2 * m := h.2.1

/-- Degree bound `W.a₃.natDegree ≤ 3 * m` from `HasPencilDegreeBound W m`. -/
lemma HasPencilDegreeBound.natDegree_a₃_le (h : HasPencilDegreeBound W m) :
    W.a₃.natDegree ≤ 3 * m := h.2.2.1

/-- Degree bound `W.a₄.natDegree ≤ 4 * m` from `HasPencilDegreeBound W m`. -/
lemma HasPencilDegreeBound.natDegree_a₄_le (h : HasPencilDegreeBound W m) :
    W.a₄.natDegree ≤ 4 * m := h.2.2.2.1

/-- Degree bound `W.a₆.natDegree ≤ 6 * m` from `HasPencilDegreeBound W m`. -/
lemma HasPencilDegreeBound.natDegree_a₆_le (h : HasPencilDegreeBound W m) :
    W.a₆.natDegree ≤ 6 * m := h.2.2.2.2

/-- Monotonicity of `HasPencilDegreeBound` in the level `m`. -/
lemma HasPencilDegreeBound.mono {n : ℕ} (h : HasPencilDegreeBound W m) (hmn : m ≤ n) :
    HasPencilDegreeBound W n :=
  ⟨h.1.trans hmn, h.2.1.trans (Nat.mul_le_mul_left 2 hmn),
    h.2.2.1.trans (Nat.mul_le_mul_left 3 hmn), h.2.2.2.1.trans (Nat.mul_le_mul_left 4 hmn),
    h.2.2.2.2.trans (Nat.mul_le_mul_left 6 hmn)⟩

/-- Coefficientwise ring homomorphism preserves `HasPencilDegreeBound m`. -/
lemma HasPencilDegreeBound.map {S : Type*} [CommRing S] (h : HasPencilDegreeBound W m)
    (φ : R →+* S) : HasPencilDegreeBound (W.map (Polynomial.mapRingHom φ)) m :=
  ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, natDegree_map_le.trans h.2.2.1,
    natDegree_map_le.trans h.2.2.2.1, natDegree_map_le.trans h.2.2.2.2⟩
end BoundProjections

/-- `splitCubic e₁ e₂ e₃` satisfies `HasPencilDegreeBound m` when `natDegree eᵢ ≤ 2 * m`. -/
lemma hasPencilDegreeBound_splitCubic {e₁ e₂ e₃ : R[X]} {m : ℕ}
    (h₁ : e₁.natDegree ≤ 2 * m) (h₂ : e₂.natDegree ≤ 2 * m) (h₃ : e₃.natDegree ≤ 2 * m) :
    HasPencilDegreeBound (splitCubic e₁ e₂ e₃) m := by
  refine ⟨by simp, ?_, by simp, ?_, ?_⟩
  · rw [splitCubic_a₂, natDegree_neg]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h₁ h₂)) h₃)
  · rw [splitCubic_a₄]
    have h12 : (e₁ * e₂).natDegree ≤ 4 * m := natDegree_mul_le.trans (by omega)
    have h23 : (e₂ * e₃).natDegree ≤ 4 * m := natDegree_mul_le.trans (by omega)
    have h31 : (e₃ * e₁).natDegree ≤ 4 * m := natDegree_mul_le.trans (by omega)
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le h12 h23)) h31)
  · rw [splitCubic_a₆, natDegree_neg]
    exact natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le h₃ |>.trans (by omega))

private noncomputable def homogenizePencil (W : WeierstrassCurve R[X]) (m : ℕ) :
    WeierstrassCurve (MvPolynomial (Fin 2) R) :=
  ⟨W.a₁.homogenize m, W.a₂.homogenize (2 * m), W.a₃.homogenize (3 * m),
    W.a₄.homogenize (4 * m), W.a₆.homogenize (6 * m)⟩

private lemma map_aeval_X_one_homogenizePencil {W : WeierstrassCurve R[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) :
    (homogenizePencil W m).map (MvPolynomial.aeval ![(X : R[X]), 1]).toRingHom = W := by
  ext : 1
  exacts [aeval_homogenize_X_one W.a₁ h.1, aeval_homogenize_X_one W.a₂ h.2.1,
    aeval_homogenize_X_one W.a₃ h.2.2.1, aeval_homogenize_X_one W.a₄ h.2.2.2.1,
    aeval_homogenize_X_one W.a₆ h.2.2.2.2]

private lemma isHomogeneous_ofNat_mul {φ : MvPolynomial (Fin 2) R} {d : ℕ}
    (k : ℕ) [k.AtLeastTwo] (hφ : φ.IsHomogeneous d) : (OfNat.ofNat k * φ).IsHomogeneous d := by
  rw [← map_ofNat MvPolynomial.C k]; exact hφ.C_mul _

private lemma isHomogeneous_mul_eq {φ ψ : MvPolynomial (Fin 2) R} {a b : ℕ}
    (hφ : φ.IsHomogeneous a) (hψ : ψ.IsHomogeneous b) (d : ℕ) (hd : a + b = d) :
    (φ * ψ).IsHomogeneous d := hd ▸ hφ.mul hψ

private lemma isHomogeneous_pow_eq {φ : MvPolynomial (Fin 2) R} {a : ℕ}
    (k : ℕ) (hφ : φ.IsHomogeneous a) (d : ℕ) (hd : a * k = d) :
    (φ ^ k).IsHomogeneous d := hd ▸ hφ.pow k

private lemma isHomogeneous_homogenizePencil_b₂ (W : WeierstrassCurve R[X]) (m : ℕ) :
    (homogenizePencil W m).b₂.IsHomogeneous (2 * m) := by
  rw [b₂]
  exact (isHomogeneous_pow_eq 2 (isHomogeneous_homogenize (n := m) W.a₁) (2 * m) (by omega)).add
    (isHomogeneous_ofNat_mul 4 (isHomogeneous_homogenize (n := 2 * m) W.a₂))

private lemma isHomogeneous_homogenizePencil_b₄ (W : WeierstrassCurve R[X]) (m : ℕ) :
    (homogenizePencil W m).b₄.IsHomogeneous (4 * m) := by
  rw [b₄]
  exact (isHomogeneous_ofNat_mul 2 (isHomogeneous_homogenize (n := 4 * m) W.a₄)).add
    (isHomogeneous_mul_eq (isHomogeneous_homogenize (n := m) W.a₁)
      (isHomogeneous_homogenize (n := 3 * m) W.a₃) (4 * m) (by omega))

private lemma isHomogeneous_homogenizePencil_b₆ (W : WeierstrassCurve R[X]) (m : ℕ) :
    (homogenizePencil W m).b₆.IsHomogeneous (6 * m) := by
  rw [b₆]
  exact (isHomogeneous_pow_eq 2 (isHomogeneous_homogenize (n := 3 * m) W.a₃) (6 * m)
    (by omega)).add (isHomogeneous_ofNat_mul 4 (isHomogeneous_homogenize (n := 6 * m) W.a₆))

private lemma isHomogeneous_homogenizePencil_b₈ (W : WeierstrassCurve R[X]) (m : ℕ) :
    (homogenizePencil W m).b₈.IsHomogeneous (8 * m) := by
  have ha₁ : (homogenizePencil W m).a₁.IsHomogeneous m := isHomogeneous_homogenize W.a₁
  have ha₂ : (homogenizePencil W m).a₂.IsHomogeneous (2 * m) := isHomogeneous_homogenize W.a₂
  have ha₃ : (homogenizePencil W m).a₃.IsHomogeneous (3 * m) := isHomogeneous_homogenize W.a₃
  have ha₄ : (homogenizePencil W m).a₄.IsHomogeneous (4 * m) := isHomogeneous_homogenize W.a₄
  have ha₆ : (homogenizePencil W m).a₆.IsHomogeneous (6 * m) := isHomogeneous_homogenize W.a₆
  rw [b₈]
  have h1 := isHomogeneous_mul_eq (isHomogeneous_pow_eq 2 ha₁ (2 * m) (by omega)) ha₆
    (8 * m) (by omega)
  have h2 := isHomogeneous_mul_eq (isHomogeneous_ofNat_mul 4 ha₂) ha₆ (8 * m) (by omega)
  have h3 := isHomogeneous_mul_eq (isHomogeneous_mul_eq ha₁ ha₃ (4 * m) (by omega)) ha₄
    (8 * m) (by omega)
  have h4 := isHomogeneous_mul_eq ha₂ (isHomogeneous_pow_eq 2 ha₃ (6 * m) (by omega))
    (8 * m) (by omega)
  exact (((h1.add h2).sub h3).add h4).sub (isHomogeneous_pow_eq 2 ha₄ (8 * m) (by omega))

private lemma isHomogeneous_homogenizePencil_c₄ (W : WeierstrassCurve R[X]) (m : ℕ) :
    (homogenizePencil W m).c₄.IsHomogeneous (4 * m) := by
  rw [c₄]
  exact (isHomogeneous_pow_eq 2 (isHomogeneous_homogenizePencil_b₂ W m) (4 * m) (by omega)).sub
    (isHomogeneous_ofNat_mul 24 (isHomogeneous_homogenizePencil_b₄ W m))

private lemma isHomogeneous_homogenizePencil_c₆ (W : WeierstrassCurve R[X]) (m : ℕ) :
    (homogenizePencil W m).c₆.IsHomogeneous (6 * m) := by
  rw [c₆]
  have h1 := (isHomogeneous_pow_eq 3 (isHomogeneous_homogenizePencil_b₂ W m)
    (6 * m) (by omega)).neg
  have h2 := isHomogeneous_mul_eq
    (isHomogeneous_ofNat_mul 36 (isHomogeneous_homogenizePencil_b₂ W m))
    (isHomogeneous_homogenizePencil_b₄ W m) (6 * m) (by omega)
  exact (h1.add h2).sub (isHomogeneous_ofNat_mul 216 (isHomogeneous_homogenizePencil_b₆ W m))

private lemma isHomogeneous_homogenizePencil_Δ (W : WeierstrassCurve R[X]) (m : ℕ) :
    (homogenizePencil W m).Δ.IsHomogeneous (12 * m) := by
  rw [Δ]
  have h1 := isHomogeneous_mul_eq
    (isHomogeneous_pow_eq 2 (isHomogeneous_homogenizePencil_b₂ W m) (4 * m) (by omega)).neg
    (isHomogeneous_homogenizePencil_b₈ W m) (12 * m) (by omega)
  have h2 := isHomogeneous_ofNat_mul 8
    (isHomogeneous_pow_eq 3 (isHomogeneous_homogenizePencil_b₄ W m) (12 * m) (by omega))
  have h3 := isHomogeneous_ofNat_mul 27
    (isHomogeneous_pow_eq 2 (isHomogeneous_homogenizePencil_b₆ W m) (12 * m) (by omega))
  have h4 := isHomogeneous_mul_eq
    (isHomogeneous_mul_eq (isHomogeneous_ofNat_mul 9 (isHomogeneous_homogenizePencil_b₂ W m))
      (isHomogeneous_homogenizePencil_b₄ W m) (6 * m) (by omega))
    (isHomogeneous_homogenizePencil_b₆ W m) (12 * m) (by omega)
  exact ((h1.sub h2).sub h3).add h4

private lemma natDeg_aeval {p : R[X]} {P : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (heq : MvPolynomial.aeval ![(X : R[X]), 1] P = p) :
    p.natDegree ≤ d := by
  rw [← heq]; exact hP.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp [natDegree_X_le]

section InvariantDegreeBounds
variable {W : WeierstrassCurve R[X]} {m : ℕ}
/-- If `W` satisfies `HasPencilDegreeBound m`, then `W.b₂.natDegree ≤ 2 * m`. -/
lemma HasPencilDegreeBound.natDegree_b₂_le (h : HasPencilDegreeBound W m) :
    W.b₂.natDegree ≤ 2 * m := natDeg_aeval (isHomogeneous_homogenizePencil_b₂ W m)
  (by simpa using congrArg b₂ (map_aeval_X_one_homogenizePencil h))

/-- If `W` satisfies `HasPencilDegreeBound m`, then `W.b₄.natDegree ≤ 4 * m`. -/
lemma HasPencilDegreeBound.natDegree_b₄_le (h : HasPencilDegreeBound W m) :
    W.b₄.natDegree ≤ 4 * m := natDeg_aeval (isHomogeneous_homogenizePencil_b₄ W m)
  (by simpa using congrArg b₄ (map_aeval_X_one_homogenizePencil h))

/-- If `W` satisfies `HasPencilDegreeBound m`, then `W.b₆.natDegree ≤ 6 * m`. -/
lemma HasPencilDegreeBound.natDegree_b₆_le (h : HasPencilDegreeBound W m) :
    W.b₆.natDegree ≤ 6 * m := natDeg_aeval (isHomogeneous_homogenizePencil_b₆ W m)
  (by simpa using congrArg b₆ (map_aeval_X_one_homogenizePencil h))

/-- If `W` satisfies `HasPencilDegreeBound m`, then `W.b₈.natDegree ≤ 8 * m`. -/
lemma HasPencilDegreeBound.natDegree_b₈_le (h : HasPencilDegreeBound W m) :
    W.b₈.natDegree ≤ 8 * m := natDeg_aeval (isHomogeneous_homogenizePencil_b₈ W m)
  (by simpa using congrArg b₈ (map_aeval_X_one_homogenizePencil h))

/-- If `W` satisfies `HasPencilDegreeBound m`, then `natDegree W.c₄ ≤ 4 * m`. -/
theorem HasPencilDegreeBound.natDegree_c₄_le (h : HasPencilDegreeBound W m) :
    W.c₄.natDegree ≤ 4 * m := natDeg_aeval (isHomogeneous_homogenizePencil_c₄ W m)
  (by simpa using congrArg c₄ (map_aeval_X_one_homogenizePencil h))

/-- If `W` satisfies `HasPencilDegreeBound m`, then `natDegree W.c₆ ≤ 6 * m`. -/
theorem HasPencilDegreeBound.natDegree_c₆_le (h : HasPencilDegreeBound W m) :
    W.c₆.natDegree ≤ 6 * m := natDeg_aeval (isHomogeneous_homogenizePencil_c₆ W m)
  (by simpa using congrArg c₆ (map_aeval_X_one_homogenizePencil h))

/-- If `W` satisfies `HasPencilDegreeBound m`, then `natDegree W.Δ ≤ 12 * m`. -/
theorem HasPencilDegreeBound.natDegree_Δ_le (h : HasPencilDegreeBound W m) :
    W.Δ.natDegree ≤ 12 * m := natDeg_aeval (isHomogeneous_homogenizePencil_Δ W m)
  (by simpa using congrArg Δ (map_aeval_X_one_homogenizePencil h))
end InvariantDegreeBounds

/-- Degree-homogenized base change of level `m` of `W : WeierstrassCurve R[X]` along `(u, v)`. -/
@[expose, simps] noncomputable def homBaseChange (W : WeierstrassCurve R[X]) (m : ℕ) (u v : R[X]) :
    WeierstrassCurve R[X] :=
  ⟨MvPolynomial.aeval ![u, v] (W.a₁.homogenize m),
    MvPolynomial.aeval ![u, v] (W.a₂.homogenize (2 * m)),
    MvPolynomial.aeval ![u, v] (W.a₃.homogenize (3 * m)),
    MvPolynomial.aeval ![u, v] (W.a₄.homogenize (4 * m)),
    MvPolynomial.aeval ![u, v] (W.a₆.homogenize (6 * m))⟩
attribute [grind =] homBaseChange_a₁ homBaseChange_a₂ homBaseChange_a₃ homBaseChange_a₄
  homBaseChange_a₆
/-- Definitional unfolding of `homBaseChange W m u v`. -/
lemma homBaseChange_def (W : WeierstrassCurve R[X]) (m : ℕ) (u v : R[X]) :
    homBaseChange W m u v = ⟨MvPolynomial.aeval ![u, v] (W.a₁.homogenize m),
      MvPolynomial.aeval ![u, v] (W.a₂.homogenize (2 * m)),
      MvPolynomial.aeval ![u, v] (W.a₃.homogenize (3 * m)),
      MvPolynomial.aeval ![u, v] (W.a₄.homogenize (4 * m)),
      MvPolynomial.aeval ![u, v] (W.a₆.homogenize (6 * m))⟩ := rfl

private lemma homBaseChange_eq_map_homogenizePencil (W : WeierstrassCurve R[X]) (m : ℕ)
    (u v : R[X]) :
    homBaseChange W m u v = (homogenizePencil W m).map (MvPolynomial.aeval ![u, v]).toRingHom := rfl

/-- `homBaseChange W m u v` satisfies `HasPencilDegreeBound m` when `u, v` have degree `≤ 1`. -/
lemma hasPencilDegreeBound_homBaseChange (W : WeierstrassCurve R[X]) (m : ℕ) {u v : R[X]}
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) :
    HasPencilDegreeBound (homBaseChange W m u v) m := by
  have huv (i : Fin 2) : (![u, v] i).natDegree ≤ 1 := by fin_cases i <;> simp [hu, hv]
  exact ⟨(isHomogeneous_homogenize W.a₁).natDegree_aeval_le huv,
    (isHomogeneous_homogenize W.a₂).natDegree_aeval_le huv,
    (isHomogeneous_homogenize W.a₃).natDegree_aeval_le huv,
    (isHomogeneous_homogenize W.a₄).natDegree_aeval_le huv,
    (isHomogeneous_homogenize W.a₆).natDegree_aeval_le huv⟩

private lemma aeval_hom_eq {p q : R[X]} {P : MvPolynomial (Fin 2) R} {d : ℕ} {u v : R[X]}
    (hP : P.IsHomogeneous d) (hp : MvPolynomial.aeval ![(X : R[X]), 1] P = p)
    (hq : q = MvPolynomial.aeval ![u, v] P) : q = MvPolynomial.aeval ![u, v] (p.homogenize d) := by
  rw [homogenize_eq_of_isHomogeneous hP hp, hq]

section HomBaseChangeInvariants
variable {W : WeierstrassCurve R[X]} {m : ℕ}
/-- Under `HasPencilDegreeBound m`, `b₂` transforms homogeneously of weight `2 * m`. -/
lemma homBaseChange_b₂ (h : HasPencilDegreeBound W m) (u v : R[X]) :
    (homBaseChange W m u v).b₂ = MvPolynomial.aeval ![u, v] (W.b₂.homogenize (2 * m)) :=
  aeval_hom_eq (isHomogeneous_homogenizePencil_b₂ W m)
    (by simpa using congrArg b₂ (map_aeval_X_one_homogenizePencil h))
    (by rw [homBaseChange_eq_map_homogenizePencil, map_b₂]; rfl)

/-- Under `HasPencilDegreeBound m`, `b₄` transforms homogeneously of weight `4 * m`. -/
lemma homBaseChange_b₄ (h : HasPencilDegreeBound W m) (u v : R[X]) :
    (homBaseChange W m u v).b₄ = MvPolynomial.aeval ![u, v] (W.b₄.homogenize (4 * m)) :=
  aeval_hom_eq (isHomogeneous_homogenizePencil_b₄ W m)
    (by simpa using congrArg b₄ (map_aeval_X_one_homogenizePencil h))
    (by rw [homBaseChange_eq_map_homogenizePencil, map_b₄]; rfl)

/-- Under `HasPencilDegreeBound m`, `b₆` transforms homogeneously of weight `6 * m`. -/
lemma homBaseChange_b₆ (h : HasPencilDegreeBound W m) (u v : R[X]) :
    (homBaseChange W m u v).b₆ = MvPolynomial.aeval ![u, v] (W.b₆.homogenize (6 * m)) :=
  aeval_hom_eq (isHomogeneous_homogenizePencil_b₆ W m)
    (by simpa using congrArg b₆ (map_aeval_X_one_homogenizePencil h))
    (by rw [homBaseChange_eq_map_homogenizePencil, map_b₆]; rfl)

/-- Under `HasPencilDegreeBound m`, `b₈` transforms homogeneously of weight `8 * m`. -/
lemma homBaseChange_b₈ (h : HasPencilDegreeBound W m) (u v : R[X]) :
    (homBaseChange W m u v).b₈ = MvPolynomial.aeval ![u, v] (W.b₈.homogenize (8 * m)) :=
  aeval_hom_eq (isHomogeneous_homogenizePencil_b₈ W m)
    (by simpa using congrArg b₈ (map_aeval_X_one_homogenizePencil h))
    (by rw [homBaseChange_eq_map_homogenizePencil, map_b₈]; rfl)

/-- Under `HasPencilDegreeBound m`, `c₄` transforms homogeneously of weight `4 * m`. -/
theorem homBaseChange_c₄ (h : HasPencilDegreeBound W m) (u v : R[X]) :
    (homBaseChange W m u v).c₄ = MvPolynomial.aeval ![u, v] (W.c₄.homogenize (4 * m)) :=
  aeval_hom_eq (isHomogeneous_homogenizePencil_c₄ W m)
    (by simpa using congrArg c₄ (map_aeval_X_one_homogenizePencil h))
    (by rw [homBaseChange_eq_map_homogenizePencil, map_c₄]; rfl)

/-- Under `HasPencilDegreeBound m`, `c₆` transforms homogeneously of weight `6 * m`. -/
theorem homBaseChange_c₆ (h : HasPencilDegreeBound W m) (u v : R[X]) :
    (homBaseChange W m u v).c₆ = MvPolynomial.aeval ![u, v] (W.c₆.homogenize (6 * m)) :=
  aeval_hom_eq (isHomogeneous_homogenizePencil_c₆ W m)
    (by simpa using congrArg c₆ (map_aeval_X_one_homogenizePencil h))
    (by rw [homBaseChange_eq_map_homogenizePencil, map_c₆]; rfl)

/-- Under `HasPencilDegreeBound m`, `Δ` transforms homogeneously of weight `12 * m`. -/
theorem homBaseChange_Δ (h : HasPencilDegreeBound W m) (u v : R[X]) :
    (homBaseChange W m u v).Δ = MvPolynomial.aeval ![u, v] (W.Δ.homogenize (12 * m)) :=
  aeval_hom_eq (isHomogeneous_homogenizePencil_Δ W m)
    (by simpa using congrArg Δ (map_aeval_X_one_homogenizePencil h))
    (by rw [homBaseChange_eq_map_homogenizePencil, map_Δ]; rfl)
end HomBaseChangeInvariants

/-- The infinity Weierstrass model of level `m` of `W : WeierstrassCurve R[X]`, obtained by
reflecting each `W.aᵢ` in degree `i * m`. -/
@[expose, simps] noncomputable def inftyModel (W : WeierstrassCurve R[X]) (m : ℕ) :
    WeierstrassCurve R[X] :=
  ⟨Polynomial.reflect m W.a₁, Polynomial.reflect (2 * m) W.a₂,
    Polynomial.reflect (3 * m) W.a₃, Polynomial.reflect (4 * m) W.a₄,
    Polynomial.reflect (6 * m) W.a₆⟩
attribute [grind =] inftyModel_a₁ inftyModel_a₂ inftyModel_a₃ inftyModel_a₄ inftyModel_a₆
/-- Definitional unfolding of the infinity model `inftyModel W m`. -/
lemma inftyModel_def (W : WeierstrassCurve R[X]) (m : ℕ) :
    inftyModel W m = ⟨Polynomial.reflect m W.a₁, Polynomial.reflect (2 * m) W.a₂,
      Polynomial.reflect (3 * m) W.a₃, Polynomial.reflect (4 * m) W.a₄,
      Polynomial.reflect (6 * m) W.a₆⟩ := rfl

/-- Coefficientwise base change commutes with `inftyModel m`. -/
@[simp, grind =]
lemma map_inftyModel {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R[X]) (m : ℕ) :
    (inftyModel W m).map (Polynomial.mapRingHom φ) =
      inftyModel (W.map (Polynomial.mapRingHom φ)) m := by ext <;> simp [Polynomial.reflect_map]

/-- `inftyModel m` preserves `HasPencilDegreeBound m`. -/
lemma HasPencilDegreeBound.inftyModel {W : WeierstrassCurve R[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) : HasPencilDegreeBound (inftyModel W m) m :=
  ⟨natDegree_reflect_le_of_natDegree_le h.1, natDegree_reflect_le_of_natDegree_le h.2.1,
    natDegree_reflect_le_of_natDegree_le h.2.2.1, natDegree_reflect_le_of_natDegree_le h.2.2.2.1,
    natDegree_reflect_le_of_natDegree_le h.2.2.2.2⟩

private lemma aeval_one_X_homogenize {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    MvPolynomial.aeval ![(1 : R[X]), X] (p.homogenize N) = Polynomial.reflect N p := by
  rw [← aeval_homogenize_reflect p N X 1,
    aeval_homogenize_X_one _ (natDegree_reflect_le_of_natDegree_le hp)]

section InftyModelInvariants
variable {W : WeierstrassCurve R[X]} {m : ℕ}
/-- Under `HasPencilDegreeBound m`, `homBaseChange W m 1 X` equals `inftyModel W m`. -/
lemma homBaseChange_one_X_eq_inftyModel (h : HasPencilDegreeBound W m) :
    homBaseChange W m 1 X = inftyModel W m := by
  ext : 1
  exacts [aeval_one_X_homogenize h.1, aeval_one_X_homogenize h.2.1,
    aeval_one_X_homogenize h.2.2.1, aeval_one_X_homogenize h.2.2.2.1,
    aeval_one_X_homogenize h.2.2.2.2]

private lemma inftyModel_inv {F : WeierstrassCurve R[X] → R[X]} {d : ℕ}
    (h : HasPencilDegreeBound W m)
    (hhom : F (homBaseChange W m 1 X) = MvPolynomial.aeval ![1, X] ((F W).homogenize d))
    (hdeg : (F W).natDegree ≤ d) : F (inftyModel W m) = Polynomial.reflect d (F W) := by
  rw [← homBaseChange_one_X_eq_inftyModel h, hhom, aeval_one_X_homogenize hdeg]

/-- Under `HasPencilDegreeBound m`, `(inftyModel W m).b₂` is `Polynomial.reflect (2 * m) W.b₂`. -/
lemma inftyModel_b₂ (h : HasPencilDegreeBound W m) :
    (inftyModel W m).b₂ = Polynomial.reflect (2 * m) W.b₂ :=
  inftyModel_inv h (homBaseChange_b₂ h 1 X) h.natDegree_b₂_le

/-- Under `HasPencilDegreeBound m`, `(inftyModel W m).b₄` is `Polynomial.reflect (4 * m) W.b₄`. -/
lemma inftyModel_b₄ (h : HasPencilDegreeBound W m) :
    (inftyModel W m).b₄ = Polynomial.reflect (4 * m) W.b₄ :=
  inftyModel_inv h (homBaseChange_b₄ h 1 X) h.natDegree_b₄_le

/-- Under `HasPencilDegreeBound m`, `(inftyModel W m).b₆` is `Polynomial.reflect (6 * m) W.b₆`. -/
lemma inftyModel_b₆ (h : HasPencilDegreeBound W m) :
    (inftyModel W m).b₆ = Polynomial.reflect (6 * m) W.b₆ :=
  inftyModel_inv h (homBaseChange_b₆ h 1 X) h.natDegree_b₆_le

/-- Under `HasPencilDegreeBound m`, `(inftyModel W m).b₈` is `Polynomial.reflect (8 * m) W.b₈`. -/
lemma inftyModel_b₈ (h : HasPencilDegreeBound W m) :
    (inftyModel W m).b₈ = Polynomial.reflect (8 * m) W.b₈ :=
  inftyModel_inv h (homBaseChange_b₈ h 1 X) h.natDegree_b₈_le

/-- Under `HasPencilDegreeBound m`, `(inftyModel W m).c₄` is `Polynomial.reflect (4 * m) W.c₄`. -/
theorem inftyModel_c₄ (h : HasPencilDegreeBound W m) :
    (inftyModel W m).c₄ = Polynomial.reflect (4 * m) W.c₄ :=
  inftyModel_inv h (homBaseChange_c₄ h 1 X) h.natDegree_c₄_le

/-- Under `HasPencilDegreeBound m`, `(inftyModel W m).c₆` is `Polynomial.reflect (6 * m) W.c₆`. -/
theorem inftyModel_c₆ (h : HasPencilDegreeBound W m) :
    (inftyModel W m).c₆ = Polynomial.reflect (6 * m) W.c₆ :=
  inftyModel_inv h (homBaseChange_c₆ h 1 X) h.natDegree_c₆_le

/-- Under `HasPencilDegreeBound m`, `(inftyModel W m).Δ` is `Polynomial.reflect (12 * m) W.Δ`. -/
theorem inftyModel_Δ (h : HasPencilDegreeBound W m) :
    (inftyModel W m).Δ = Polynomial.reflect (12 * m) W.Δ :=
  inftyModel_inv h (homBaseChange_Δ h 1 X) h.natDegree_Δ_le
end InftyModelInvariants

/-- For a split-cubic pencil whose root polynomials have degree at most `2 * m`, `inftyModel m` is
the split-cubic pencil of the degree-`2 * m` reflected root polynomials. -/
theorem inftyModel_splitCubic {e₁ e₂ e₃ : R[X]} {m : ℕ}
    (h₁ : e₁.natDegree ≤ 2 * m) (h₂ : e₂.natDegree ≤ 2 * m) (h₃ : e₃.natDegree ≤ 2 * m) :
    inftyModel (splitCubic e₁ e₂ e₃) m =
      splitCubic (Polynomial.reflect (2 * m) e₁) (Polynomial.reflect (2 * m) e₂)
        (Polynomial.reflect (2 * m) e₃) := by
  have h12 : (e₁ * e₂).natDegree ≤ 4 * m := natDegree_mul_le.trans (by omega)
  ext : 1
  · simp
  · simp [add_assoc]
  · simp
  · simp only [inftyModel_a₄, splitCubic_a₄, reflect_add]
    rw [show 4 * m = 2 * m + 2 * m by omega, reflect_mul _ _ h₁ h₂, reflect_mul _ _ h₂ h₃,
      reflect_mul _ _ h₃ h₁]
  · simp only [inftyModel_a₆, splitCubic_a₆, reflect_neg]
    rw [show 6 * m = 4 * m + 2 * m by omega, reflect_mul _ _ h12 h₃,
      show 4 * m = 2 * m + 2 * m by omega, reflect_mul _ _ h₁ h₂]

/-- Translates the base parameter `X ↦ X + C v` of `W : WeierstrassCurve R[X]`. -/
@[expose, simps] noncomputable def shiftPencil (W : WeierstrassCurve R[X]) (v : R) :
    WeierstrassCurve R[X] :=
  ⟨W.a₁.comp (X + C v), W.a₂.comp (X + C v), W.a₃.comp (X + C v),
    W.a₄.comp (X + C v), W.a₆.comp (X + C v)⟩
attribute [grind =] shiftPencil_a₁ shiftPencil_a₂ shiftPencil_a₃ shiftPencil_a₄ shiftPencil_a₆
/-- Definitional unfolding of the translated pencil `shiftPencil W v`. -/
lemma shiftPencil_def (W : WeierstrassCurve R[X]) (v : R) :
    shiftPencil W v = ⟨W.a₁.comp (X + C v), W.a₂.comp (X + C v), W.a₃.comp (X + C v),
      W.a₄.comp (X + C v), W.a₆.comp (X + C v)⟩ := rfl

private lemma shiftPencil_eq_map_aeval (W : WeierstrassCurve R[X]) (v : R) :
    shiftPencil W v = W.map (Polynomial.aeval (X + C v : R[X])).toRingHom := by
  ext <;> simp [Polynomial.comp_eq_aeval]

/-- Translating a Weierstrass pencil by `0` leaves it unchanged. -/
@[simp, grind =] lemma shiftPencil_zero (W : WeierstrassCurve R[X]) : shiftPencil W 0 = W := by
  ext <;> simp

/-- Coefficientwise base change commutes with `shiftPencil`. -/
@[simp, grind =]
lemma map_shiftPencil {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R[X]) (v : R) :
    (shiftPencil W v).map (Polynomial.mapRingHom φ) =
      shiftPencil (W.map (Polynomial.mapRingHom φ)) (φ v) := by ext <;> simp [Polynomial.map_comp]

private lemma aeval_one_right_homogenize {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) (u : R[X]) :
    MvPolynomial.aeval ![u, (1 : R[X])] (p.homogenize N) = p.comp u := by
  rw [aeval_homogenize_of_eq_one hp ![u, (1 : R[X])] rfl, Matrix.cons_val_zero,
    Polynomial.comp_eq_aeval]

/-- Under `HasPencilDegreeBound m`, `homBaseChange W m (X + C v) 1` equals `shiftPencil W v`. -/
lemma homBaseChange_X_add_C_one_eq_shiftPencil {W : WeierstrassCurve R[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) (v : R) :
    homBaseChange W m (X + C v) 1 = shiftPencil W v := by
  ext : 1
  exacts [aeval_one_right_homogenize h.1 _, aeval_one_right_homogenize h.2.1 _,
    aeval_one_right_homogenize h.2.2.1 _, aeval_one_right_homogenize h.2.2.2.1 _,
    aeval_one_right_homogenize h.2.2.2.2 _]

/-- `shiftPencil v` preserves `HasPencilDegreeBound m`. -/
lemma HasPencilDegreeBound.shiftPencil {W : WeierstrassCurve R[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) (v : R) : HasPencilDegreeBound (shiftPencil W v) m := by
  rw [← homBaseChange_X_add_C_one_eq_shiftPencil h v]
  exact hasPencilDegreeBound_homBaseChange W m
    ((natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))) (by simp)

section ShiftPencilInvariants
variable (W : WeierstrassCurve R[X]) (v : R)
/-- The `b₂` invariant of `shiftPencil W v` is `W.b₂.comp (X + C v)`. -/
@[simp, grind =] lemma shiftPencil_b₂ : (shiftPencil W v).b₂ = W.b₂.comp (X + C v) := by
  rw [shiftPencil_eq_map_aeval, map_b₂, Polynomial.comp_eq_aeval]; rfl

/-- The `b₄` invariant of `shiftPencil W v` is `W.b₄.comp (X + C v)`. -/
@[simp, grind =] lemma shiftPencil_b₄ : (shiftPencil W v).b₄ = W.b₄.comp (X + C v) := by
  rw [shiftPencil_eq_map_aeval, map_b₄, Polynomial.comp_eq_aeval]; rfl

/-- The `b₆` invariant of `shiftPencil W v` is `W.b₆.comp (X + C v)`. -/
@[simp, grind =] lemma shiftPencil_b₆ : (shiftPencil W v).b₆ = W.b₆.comp (X + C v) := by
  rw [shiftPencil_eq_map_aeval, map_b₆, Polynomial.comp_eq_aeval]; rfl

/-- The `b₈` invariant of `shiftPencil W v` is `W.b₈.comp (X + C v)`. -/
@[simp, grind =] lemma shiftPencil_b₈ : (shiftPencil W v).b₈ = W.b₈.comp (X + C v) := by
  rw [shiftPencil_eq_map_aeval, map_b₈, Polynomial.comp_eq_aeval]; rfl

/-- The `c₄` invariant of `shiftPencil W v` is `W.c₄.comp (X + C v)`. -/
@[simp, grind =] lemma shiftPencil_c₄ : (shiftPencil W v).c₄ = W.c₄.comp (X + C v) := by
  rw [shiftPencil_eq_map_aeval, map_c₄, Polynomial.comp_eq_aeval]; rfl

/-- The `c₆` invariant of `shiftPencil W v` is `W.c₆.comp (X + C v)`. -/
@[simp, grind =] lemma shiftPencil_c₆ : (shiftPencil W v).c₆ = W.c₆.comp (X + C v) := by
  rw [shiftPencil_eq_map_aeval, map_c₆, Polynomial.comp_eq_aeval]; rfl

/-- The discriminant `Δ` of `shiftPencil W v` is `W.Δ.comp (X + C v)`. -/
@[simp, grind =] lemma shiftPencil_Δ : (shiftPencil W v).Δ = W.Δ.comp (X + C v) := by
  rw [shiftPencil_eq_map_aeval, map_Δ, Polynomial.comp_eq_aeval]; rfl
end ShiftPencilInvariants

/-- Translating `splitCubic e₁ e₂ e₃` by `v` translates each root polynomial by `v`. -/
@[simp, grind =] lemma shiftPencil_splitCubic (e₁ e₂ e₃ : R[X]) (v : R) :
    shiftPencil (splitCubic e₁ e₂ e₃) v =
      splitCubic (e₁.comp (X + C v)) (e₂.comp (X + C v)) (e₃.comp (X + C v)) := by
  rw [shiftPencil_eq_map_aeval, map_splitCubic]; simp [Polynomial.comp_eq_aeval]

/-- Unified projective-line chart model of level `m` centered at `z : OnePoint R`, sending finite
points `(v : OnePoint R)` to `shiftPencil W v` and `∞` to `inftyModel W m`. -/
@[expose] noncomputable def localChartModel (W : WeierstrassCurve R[X]) (m : ℕ) :
    OnePoint R → WeierstrassCurve R[X]
  | .some v => shiftPencil W v
  | .infty => inftyModel W m

/-- Definitional unfolding of `localChartModel W m z`. -/
lemma localChartModel_def (W : WeierstrassCurve R[X]) (m : ℕ) (z : OnePoint R) :
    localChartModel W m z = match z with
      | .some v => shiftPencil W v
      | .infty => inftyModel W m := rfl

/-- At a finite point `(v : OnePoint R)`, `localChartModel W m` is `shiftPencil W v`. -/
@[simp, grind =] lemma localChartModel_coe (W : WeierstrassCurve R[X]) (m : ℕ) (v : R) :
    localChartModel W m (v : OnePoint R) = shiftPencil W v := rfl

/-- At `∞`, `localChartModel W m` is `inftyModel W m`. -/
@[simp, grind =] lemma localChartModel_infty (W : WeierstrassCurve R[X]) (m : ℕ) :
    localChartModel W m ∞ = inftyModel W m := rfl

/-- Coefficientwise base change commutes with `localChartModel m`. -/
@[simp, grind =]
lemma map_localChartModel {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R[X])
    (m : ℕ) (z : OnePoint R) :
    (localChartModel W m z).map (Polynomial.mapRingHom φ) =
      localChartModel (W.map (Polynomial.mapRingHom φ)) m (OnePoint.map φ z) := by
  induction z using OnePoint.rec with
  | infty => exact map_inftyModel φ W m
  | coe v => exact map_shiftPencil φ W v

/-- `localChartModel m z` preserves `HasPencilDegreeBound m`. -/
lemma HasPencilDegreeBound.localChartModel {W : WeierstrassCurve R[X]} {m : ℕ}
    (h : HasPencilDegreeBound W m) (z : OnePoint R) :
    HasPencilDegreeBound (localChartModel W m z) m := by
  induction z using OnePoint.rec with
  | infty => exact h.inftyModel
  | coe v => exact h.shiftPencil v
end CommRing

section RatFuncInfty
variable {F : Type*} [Field F]
private lemma aeval_ratFunc_X (p : F[X]) :
    aeval (RatFunc.X : RatFunc F) p = algebraMap F[X] (RatFunc F) p := by
  have heq : (aeval (RatFunc.X : RatFunc F) : F[X] →ₐ[F] RatFunc F) =
      IsScalarTower.toAlgHom F F[X] (RatFunc F) :=
    Polynomial.algHom_ext (by simp [RatFunc.algebraMap_X])
  exact DFunLike.congr_fun heq p

private lemma algebraMap_reflect_eq_pow_mul_aeval_inv {p : F[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    algebraMap F[X] (RatFunc F) (Polynomial.reflect N p) =
      (RatFunc.X : RatFunc F) ^ N * aeval (RatFunc.X⁻¹ : RatFunc F) p := by
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have href := p.eval₂_inv_reflect_mul_pow (algebraMap F (RatFunc F)) (inv_ne_zero hX) hp
  rw [inv_inv, ← aeval_def, ← aeval_def, aeval_ratFunc_X, inv_pow] at href
  calc
    algebraMap F[X] (RatFunc F) (Polynomial.reflect N p)
      = (algebraMap F[X] (RatFunc F) (Polynomial.reflect N p) * (RatFunc.X ^ N)⁻¹) *
          RatFunc.X ^ N := by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hX), mul_one]
    _ = (RatFunc.X : RatFunc F) ^ N * aeval (RatFunc.X⁻¹ : RatFunc F) p := by rw [href, mul_comm]

variable {W : WeierstrassCurve F[X]} {m : ℕ}

/-- Over a field `F`, under `HasPencilDegreeBound m`, `(inftyModel W m).c₄` maps to
`X ^ (4 * m) * c₄(X⁻¹)` in `RatFunc F`. -/
theorem inftyModel_c₄_aeval_inv (h : HasPencilDegreeBound W m) :
    algebraMap F[X] (RatFunc F) (inftyModel W m).c₄ =
      (RatFunc.X : RatFunc F) ^ (4 * m) * aeval (RatFunc.X⁻¹ : RatFunc F) W.c₄ := by
  rw [inftyModel_c₄ h, algebraMap_reflect_eq_pow_mul_aeval_inv h.natDegree_c₄_le]

/-- Over a field `F`, under `HasPencilDegreeBound m`, `(inftyModel W m).c₆` maps to
`X ^ (6 * m) * c₆(X⁻¹)` in `RatFunc F`. -/
theorem inftyModel_c₆_aeval_inv (h : HasPencilDegreeBound W m) :
    algebraMap F[X] (RatFunc F) (inftyModel W m).c₆ =
      (RatFunc.X : RatFunc F) ^ (6 * m) * aeval (RatFunc.X⁻¹ : RatFunc F) W.c₆ := by
  rw [inftyModel_c₆ h, algebraMap_reflect_eq_pow_mul_aeval_inv h.natDegree_c₆_le]

/-- Over a field `F`, under `HasPencilDegreeBound m`, `(inftyModel W m).Δ` maps to
`X ^ (12 * m) * Δ(X⁻¹)` in `RatFunc F`. -/
theorem inftyModel_Δ_aeval_inv (h : HasPencilDegreeBound W m) :
    algebraMap F[X] (RatFunc F) (inftyModel W m).Δ =
      (RatFunc.X : RatFunc F) ^ (12 * m) * aeval (RatFunc.X⁻¹ : RatFunc F) W.Δ := by
  rw [inftyModel_Δ h, algebraMap_reflect_eq_pow_mul_aeval_inv h.natDegree_Δ_le]
end RatFuncInfty

section DegreeBoundWitnesses
/-- Positive non-vacuity witness for `HasPencilDegreeBound` over `ℚ[X]`: `splitCubic 0 1 X`
satisfies `HasPencilDegreeBound 1` and has elliptic generic fibre. -/
theorem exists_hasPencilDegreeBound :
    ∃ W : WeierstrassCurve ℚ[X],
      HasPencilDegreeBound W 1 ∧ (W.baseChange (RatFunc ℚ)).IsElliptic := by
  refine ⟨splitCubic 0 1 X, hasPencilDegreeBound_splitCubic (by simp)
    (by rw [natDegree_one]; omega) (natDegree_X_le.trans (by decide)), ?_⟩
  rw [isElliptic_baseChange_ratFunc_iff]
  refine splitCubic_Δ_ne_zero (by norm_num) zero_ne_one ?_ Polynomial.X_ne_zero
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  simp only [eval_one, eval_X, one_ne_zero] at hev

/-- Negative non-tautology witness for `HasPencilDegreeBound` over `ℚ[X]`: `splitCubic 0 1 (X ^ 3)`
violates `HasPencilDegreeBound 1` since `natDegree a₂ = 3 > 2`. -/
theorem exists_not_hasPencilDegreeBound :
    ∃ W : WeierstrassCurve ℚ[X], ¬ HasPencilDegreeBound W 1 := by
  refine ⟨splitCubic 0 1 (X ^ 3), fun h ↦ ?_⟩
  have ha2 := h.natDegree_a₂_le
  have hdeg : 3 ≤ (splitCubic 0 1 (X ^ 3 : ℚ[X])).a₂.natDegree := by
    rw [splitCubic_a₂, zero_add, natDegree_neg]
    exact le_natDegree_of_ne_zero (by simp [coeff_X_pow, coeff_one])
  omega
end DegreeBoundWitnesses
end ChartModelsAndHomBaseChange

/-! ### Valuation utilities at `X = 0` -/

section ValuationAtZero
open Polynomial
variable {F : Type*} [Field F]

/-- Capped vanishing order of `f : F[X]` at `X = 0`, returning `topVal` when `f = 0`. -/
@[expose] noncomputable def ordZeroOr (topVal : ℕ) (f : F[X]) : ℕ := by
  classical exact if f = 0 then topVal else f.rootMultiplicity 0

/-- Definitional unfolding of `ordZeroOr topVal f`. -/
lemma ordZeroOr_def (topVal : ℕ) (f : F[X]) :
    ordZeroOr topVal f = by classical exact if f = 0 then topVal else f.rootMultiplicity 0 := rfl

/-- The capped vanishing order of `0` at `X = 0` is `topVal`. -/
@[simp, grind =] lemma ordZeroOr_zero (topVal : ℕ) : ordZeroOr topVal (0 : F[X]) = topVal := by
  classical simp [ordZeroOr_def]

/-- For `f ≠ 0`, `ordZeroOr topVal f` equals `f.rootMultiplicity 0`. -/
@[simp, grind =] lemma ordZeroOr_of_ne_zero (topVal : ℕ) {f : F[X]} (hf : f ≠ 0) :
    ordZeroOr topVal f = f.rootMultiplicity 0 := by classical simp [ordZeroOr_def, hf]

/-- Numerator vanishing order at `X = 0` of `r : RatFunc F` in `WithTop ℕ`, returning `⊤` when
`r = 0` and `(r.num.rootMultiplicity 0 : WithTop ℕ)` otherwise. -/
@[expose] noncomputable def ratFuncOrdZero (r : RatFunc F) : WithTop ℕ := by
  classical exact if r = 0 then ⊤ else (r.num.rootMultiplicity 0 : WithTop ℕ)

/-- Definitional unfolding of `ratFuncOrdZero r`. -/
lemma ratFuncOrdZero_def (r : RatFunc F) :
    ratFuncOrdZero r =
      by classical exact if r = 0 then ⊤ else (r.num.rootMultiplicity 0 : WithTop ℕ) := rfl

/-- The numerator vanishing order of `0 : RatFunc F` at `X = 0` is `⊤`. -/
@[simp, grind =] lemma ratFuncOrdZero_zero : ratFuncOrdZero (0 : RatFunc F) = ⊤ := by
  classical simp [ratFuncOrdZero_def]

/-- For `r ≠ 0`, `ratFuncOrdZero r` equals `(r.num.rootMultiplicity 0 : WithTop ℕ)`. -/
@[simp, grind =] lemma ratFuncOrdZero_of_ne_zero {r : RatFunc F} (hr : r ≠ 0) :
    ratFuncOrdZero r = (r.num.rootMultiplicity 0 : WithTop ℕ) := by
  classical simp [ratFuncOrdZero_def, hr]

private lemma num_neg_eq (r : RatFunc F) : (-r).num = -r.num := by
  have hmul := RatFunc.num_denom_neg r
  have hd1 : (-r).denom ∣ r.denom :=
    (-r).isCoprime_num_denom.symm.dvd_of_dvd_mul_left ⟨-r.num, by rw [hmul, mul_comm]⟩
  have hd2 : r.denom ∣ (-r).denom :=
    r.isCoprime_num_denom.symm.neg_right.dvd_of_dvd_mul_left ⟨(-r).num, by rw [← hmul, mul_comm]⟩
  have hden : r.denom = (-r).denom :=
    eq_of_monic_of_dvd_of_natDegree_le (-r).monic_denom r.monic_denom hd1
      (natDegree_le_of_dvd hd2 (-r).denom_ne_zero)
  exact mul_right_cancel₀ r.denom_ne_zero (by rwa [← hden] at hmul)

/-- Negation preserves `ratFuncOrdZero`. -/
@[simp, grind =] lemma ratFuncOrdZero_neg (r : RatFunc F) :
    ratFuncOrdZero (-r) = ratFuncOrdZero r := by
  classical
  by_cases hr : r = 0
  · simp [hr]
  · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
    have h1 : -r.num = C (-1 : F) * r.num := by simp
    have hrm : (-r.num).rootMultiplicity 0 = r.num.rootMultiplicity 0 := by
      rw [h1, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (RatFunc.num_ne_zero hr)),
        Polynomial.rootMultiplicity_C, zero_add]
    rw [ratFuncOrdZero_of_ne_zero hnr, ratFuncOrdZero_of_ne_zero hr, num_neg_eq, hrm]

/-- If `r = A / B` in `RatFunc F` with `B.eval 0 ≠ 0`, then `r.denom.eval 0 ≠ 0`. -/
lemma denom_eval_zero_ne_zero_of_eq_div {r : RatFunc F} {A B : F[X]} (hB_ev : B.eval 0 ≠ 0)
    (hr_eq : r = algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B) :
    r.denom.eval 0 ≠ 0 := by
  have hB0 : B ≠ 0 := fun h0 ↦ hB_ev (by simp [h0])
  obtain ⟨q, hq⟩ := (RatFunc.denom_dvd hB0).mpr ⟨A, hr_eq⟩
  exact fun h0 ↦ hB_ev (by rw [hq, eval_mul, h0, zero_mul])

/-- For `B.eval 0 ≠ 0`, `ratFuncOrdZero (A / B)` is `⊤` if `A = 0` else `A.rootMultiplicity 0`. -/
lemma ratFuncOrdZero_div_of_eval_ne_zero (A : F[X]) {B : F[X]} (hB : B.eval 0 ≠ 0) :
    ratFuncOrdZero (algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B) =
      by classical exact if A = 0 then ⊤ else (A.rootMultiplicity 0 : WithTop ℕ) := by
  classical
  have hB0 : B ≠ 0 := fun h0 ↦ hB (by simp [h0])
  have hB_rf : algebraMap F[X] (RatFunc F) B ≠ 0 := RatFunc.algebraMap_ne_zero hB0
  by_cases hA : A = 0
  · simp [hA]
  · set r : RatFunc F := algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B
    have hr_ne : r ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hA) hB_rf
    have hr_den_ev : r.denom.eval 0 ≠ 0 := denom_eval_zero_ne_zero_of_eq_div hB rfl
    have heq := RatFunc.num_div_denom r
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero) hB_rf,
      ← map_mul, ← map_mul] at heq
    have hrm_eq := congrArg (Polynomial.rootMultiplicity 0) (RatFunc.algebraMap_injective F heq)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hr_ne) hB0),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hA r.denom_ne_zero),
      Polynomial.rootMultiplicity_eq_zero hB, Polynomial.rootMultiplicity_eq_zero hr_den_ev,
      add_zero, add_zero] at hrm_eq
    simp only [hA, ↓reduceIte, ratFuncOrdZero_of_ne_zero hr_ne, hrm_eq]
end ValuationAtZero
end PaperLib.WeierstrassCurve
