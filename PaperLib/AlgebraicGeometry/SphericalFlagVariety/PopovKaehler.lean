module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Dense
public import TauCeti.RingTheory.Smooth.Field
public import TauCeti.RingTheory.Smooth.Regular
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.Localization
public import TauCeti.RingTheory.Flat.LocalCriterion
public import TauCeti.RingTheory.FiniteType.PointSeparation
public import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
public import TauCeti.Topology.Constructible.Basic
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovBorel

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kähler Differentials and Infinitesimal Dominance for Smooth Affine Groups

This module proves the general commutative-algebra and Hopf-algebra core behind the infinitesimal
dominance criterion for morphisms of smooth connected affine algebraic groups over an algebraically
closed field $K$ of characteristic zero:

1. **Free Kähler differentials** (`kaehlerEquivTensorCotangent`): for every commutative Hopf
   algebra $H$ over a commutative ring $K$, there is a canonical $H$-linear isomorphism
   $\Omega^1_{H/K} \simeq_H H \otimes_K (\mathfrak{m}_1 / \mathfrak{m}_1^2)$ whose evaluation at
   any rational point $y \in \mathrm{Hom}_{K\text{-}\mathrm{Alg}}(H, K)$ matches the cotangent map
   of left translation $L_y$.
2. **Generic smoothness / surjectivity of differentials**
   (`exists_point_injective_cotangent_of_injective`): if $\varphi : A \to B$ is an injective
   $K$-algebra homomorphism between finite-type connected commutative Hopf algebras over an
   algebraically closed field $K$ of characteristic zero, then there exists a rational point
   $y : B \to_K K$ (with $x := y \circ \varphi$) such that the counit-preserving translate
   $L_y \circ \varphi \circ L_{x^{-1}}$ induces an injective cotangent map from
   $\mathfrak{m}_{A,1}/\mathfrak{m}_{A,1}^2$ to $\mathfrak{m}_{B,1}/\mathfrak{m}_{B,1}^2$.
3. **Local flatness from cotangent injectivity** (`injective_of_injective_cotangent`): conversely,
   if a counit-preserving $K$-algebra homomorphism $\varphi : A \to B$ between finite-type
   connected commutative Hopf algebras induces an injective cotangent map at the identity, then
   $\varphi$ is injective (via regular local rings, regular sequences, and the local criterion for
   flatness).
4. **Chevalley constructibility bridge**
   (`injective_iff_exists_nonempty_basicOpen_subset_range_points`): $\varphi : A \to B$ is
   injective if and only if the induced map on $K$-points covers a nonempty principal open set
   $D(a) \subseteq \mathrm{Hom}_{K\text{-}\mathrm{Alg}}(A, K)$.

## Main declarations

- `TauCeti.PopovProof.kaehlerEquivTensorCotangent`,
  `TauCeti.PopovProof.kaehlerEquivTensorCotangent_D`,
  `TauCeti.PopovProof.lid_rTensor_kaehlerEquivTensorCotangent_D`
- `TauCeti.PopovProof.cotangentMapOfCounitPreserving`,
  `TauCeti.PopovProof.cotangentMapOfCounitPreserving_cotangentMap`
- `TauCeti.PopovProof.translatedAlgHom`,
  `TauCeti.PopovProof.translatedAlgHom_eq`,
  `TauCeti.PopovProof.injective_translatedAlgHom_iff`,
  `TauCeti.PopovProof.counitAlgHom_comp_translatedAlgHom`
- `TauCeti.PopovProof.exists_point_injective_cotangent_of_injective`
- `TauCeti.PopovProof.injective_of_injective_cotangent`
- `TauCeti.PopovProof.injective_iff_exists_nonempty_basicOpen_subset_range_points`
-/

public section

open scoped TensorProduct Matrix Pointwise
open TauCeti Coalgebra WithConv

namespace TauCeti.PopovProof

universe u

/-! ### Part 1: Free Kähler Differentials of a Commutative Hopf Algebra -/

section FreeKaehler

variable (K : Type*) [CommRing K] (H : Type*) [CommRing H] [HopfAlgebra K H]

/-- The Maurer–Cartan derivation `H → H ⊗[K] CotangentSpace K H`, sending `a ↦ (id ⊗ cot)(Δ a)`. -/
private noncomputable def maurerCartanDerivation :
    Derivation K H (H ⊗[K] Bialgebra.CotangentSpace K H) where
  toLinearMap := (Bialgebra.cotangentMap K H).lTensor H ∘ₗ Coalgebra.comul (R := K) (A := H)
  map_one_eq_zero' := by
    simp only [LinearMap.comp_apply, _root_.Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      LinearMap.lTensor_tmul, Bialgebra.cotangentMap_one, TensorProduct.tmul_zero]
  leibniz' a b := by
    simp only [LinearMap.comp_apply, _root_.Bialgebra.comul_mul]
    have hmul (x y : H ⊗[K] H) :
        (Bialgebra.cotangentMap K H).lTensor H (x * y) =
          TensorProduct.rid K H ((Coalgebra.counit (R := K) (A := H)).lTensor H x) •
            (Bialgebra.cotangentMap K H).lTensor H y +
          TensorProduct.rid K H ((Coalgebra.counit (R := K) (A := H)).lTensor H y) •
            (Bialgebra.cotangentMap K H).lTensor H x := by
      induction x using TensorProduct.inductionOn with
      | tmul x₁ x₂ =>
        induction y using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
            Bialgebra.cotangentMap_mul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
            TensorProduct.rid_tmul, TensorProduct.smul_tmul', smul_eq_mul,
            Algebra.smul_def]
          congr 1 <;> congr 1 <;> ring
        | add y₁ y₂ hy₁ hy₂ =>
          rw [mul_add, map_add, map_add, map_add, map_add, hy₁, hy₂, smul_add, add_smul]
          abel
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_mul, map_add, map_add, map_add, map_add, hx₁, hx₂, add_smul, smul_add]
        abel
    rw [hmul, Coalgebra.lTensor_counit_comul, Coalgebra.lTensor_counit_comul,
      TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, one_smul]

@[simp]
private theorem maurerCartanDerivation_apply (a : H) :
    maurerCartanDerivation K H a =
      (Bialgebra.cotangentMap K H).lTensor H (Coalgebra.comul (R := K) (A := H) a) := rfl

/-- The `K`-linear map `H ⊗[K] H → Ω[H⁄K]` sending `x ⊗ₜ y ↦ x • D y`. -/
private noncomputable def smulKaehlerD : H ⊗[K] H →ₗ[K] Ω[H⁄K] :=
  TensorProduct.lift
    { toFun := fun x ↦
        (LinearMap.lsmul H Ω[H⁄K] x).restrictScalars K ∘ₗ (KaehlerDifferential.D K H).toLinearMap
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          LinearMap.lsmul_apply, map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          LinearMap.lsmul_apply, RingHom.id_apply, LinearMap.smul_apply, smul_assoc] }

@[simp]
private theorem smulKaehlerD_tmul (x y : H) :
    smulKaehlerD K H (x ⊗ₜ[K] y) = x • KaehlerDifferential.D K H y := rfl

/-- The `K`-linear map `H → Ω[H⁄K]` sending `a ↦ ∑ S(a₁) • d(a₂)`. -/
private noncomputable def invMaurerCartanAux : H →ₗ[K] Ω[H⁄K] :=
  smulKaehlerD K H ∘ₗ (HopfAlgebra.antipode K).rTensor H ∘ₗ Coalgebra.comul (R := K) (A := H)

private theorem invMaurerCartanAux_mul (a b : H) :
    invMaurerCartanAux K H (a * b) =
      Coalgebra.counit (R := K) a • invMaurerCartanAux K H b +
      Coalgebra.counit (R := K) b • invMaurerCartanAux K H a := by
  let B : H ⊗[K] H →ₗ[K] Ω[H⁄K] := smulKaehlerD K H ∘ₗ (HopfAlgebra.antipode K).rTensor H
  have hB_tmul (x y : H) :
      B (x ⊗ₜ[K] y) = HopfAlgebra.antipode K x • KaehlerDifferential.D K H y := rfl
  have hB_mul (u v : H ⊗[K] H) :
      B (u * v) =
        LinearMap.mul' K H ((HopfAlgebra.antipode K).rTensor H u) • B v +
        LinearMap.mul' K H ((HopfAlgebra.antipode K).rTensor H v) • B u := by
    induction u using TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      induction v using TensorProduct.inductionOn with
      | tmul v₁ v₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hB_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, Derivation.leibniz, smul_add,
          HopfAlgebra.antipode_mul_antidistrib, smul_smul]
        congr 1 <;> congr 1 <;> ring
      | add v₁ v₂ hv₁ hv₂ =>
        rw [mul_add, map_add, map_add, map_add, map_add, hv₁, hv₂, smul_add, add_smul]
        abel
    | add u₁ u₂ hu₁ hu₂ =>
      rw [add_mul, map_add, map_add, map_add, map_add, hu₁, hu₂, add_smul, smul_add]
      abel
  change B (Coalgebra.comul (a * b)) = _
  rw [_root_.Bialgebra.comul_mul, hB_mul, HopfAlgebra.mul_antipode_rTensor_comul_apply,
    HopfAlgebra.mul_antipode_rTensor_comul_apply, algebraMap_smul, algebraMap_smul]
  rfl

private theorem invMaurerCartanAux_one : invMaurerCartanAux K H 1 = 0 := by
  simp only [invMaurerCartanAux, LinearMap.comp_apply, _root_.Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, smulKaehlerD_tmul,
    Derivation.map_one_eq_zero, smul_zero]

/-- The `K`-linear map `CotangentSpace K H → Ω[H⁄K]` induced by `invMaurerCartanAux`. -/
private noncomputable def cotangentToKaehler :
    Bialgebra.CotangentSpace K H →ₗ[K] Ω[H⁄K] :=
  Ideal.Cotangent.lift
    ((invMaurerCartanAux K H).comp ((Bialgebra.AugmentationIdeal K H).subtype.restrictScalars K))
    fun x y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
        MulMemClass.coe_mul, invMaurerCartanAux_mul]
      have hx : Coalgebra.counit (R := K) (x : H) = 0 := x.prop
      have hy : Coalgebra.counit (R := K) (y : H) = 0 := y.prop
      rw [hx, hy, zero_smul, zero_smul, add_zero]

@[simp]
private theorem cotangentToKaehler_cotangentMap (a : H) :
    cotangentToKaehler K H (Bialgebra.cotangentMap K H a) = invMaurerCartanAux K H a := by
  rw [Bialgebra.cotangentMap_apply, cotangentToKaehler, Ideal.Cotangent.lift_toCotangent]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
    map_sub, Algebra.algebraMap_eq_smul_one, map_smul, invMaurerCartanAux_one, smul_zero, sub_zero]

/-- **Free Kähler differentials for a commutative Hopf algebra**:
`Ω[H⁄K] ≃ₗ[H] H ⊗[K] Bialgebra.CotangentSpace K H`. -/
noncomputable def kaehlerEquivTensorCotangent :
    Ω[H⁄K] ≃ₗ[H] H ⊗[K] Bialgebra.CotangentSpace K H :=
  LinearEquiv.ofLinearMap
    (maurerCartanDerivation K H).liftKaehlerDifferential
    ((TensorProduct.isBaseChange K (Bialgebra.CotangentSpace K H) H).lift
      (cotangentToKaehler K H))
    (by
      apply (TensorProduct.isBaseChange K (Bialgebra.CotangentSpace K H) H).algHom_ext
      intro c
      obtain ⟨a, rfl⟩ := Bialgebra.cotangentMap_surjective K H c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, IsBaseChange.lift_eq,
        cotangentToKaehler_cotangentMap]
      let F : (H ⊗[K] H) ⊗[K] H →ₗ[K] H ⊗[K] Bialgebra.CotangentSpace K H :=
        (Bialgebra.cotangentMap K H).lTensor H ∘ₗ
          (LinearMap.mul' K H ∘ₗ (HopfAlgebra.antipode K).rTensor H).rTensor H
      have hLHS (u : H ⊗[K] H) :
          (maurerCartanDerivation K H).liftKaehlerDifferential
              (smulKaehlerD K H ((HopfAlgebra.antipode K).rTensor H u)) =
            F ((TensorProduct.assoc K H H H).symm
              ((Coalgebra.comul (R := K) (A := H)).lTensor H u)) := by
        induction u using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [LinearMap.rTensor_tmul, smulKaehlerD_tmul, map_smul,
            Derivation.liftKaehlerDifferential_comp_D, maurerCartanDerivation_apply,
            LinearMap.lTensor_tmul]
          induction Coalgebra.comul (R := K) y using TensorProduct.inductionOn with
          | tmul y₁ y₂ =>
            simp only [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul,
              TensorProduct.assoc_symm_tmul, F, LinearMap.comp_apply, LinearMap.rTensor_tmul,
              LinearMap.mul'_apply]
          | add v₁ v₂ hv₁ hv₂ => simp only [TensorProduct.tmul_add, map_add, smul_add, hv₁, hv₂]
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      change (maurerCartanDerivation K H).liftKaehlerDifferential
        (smulKaehlerD K H ((HopfAlgebra.antipode K).rTensor H (Coalgebra.comul (R := K) a))) = _
      rw [hLHS, Coalgebra.coassoc_symm_apply a]
      have hF : F ∘ₗ (Coalgebra.comul (R := K) (A := H)).rTensor H =
          (Bialgebra.cotangentMap K H).lTensor H ∘ₗ
            (Algebra.linearMap K H ∘ₗ Coalgebra.counit (R := K) (A := H)).rTensor H := by
        dsimp only [F]
        rw [LinearMap.comp_assoc, ← LinearMap.rTensor_comp, LinearMap.comp_assoc,
          HopfAlgebra.mul_antipode_rTensor_comul]
      have hstep := congrArg (fun g : H ⊗[K] H →ₗ[K] H ⊗[K] Bialgebra.CotangentSpace K H ↦
        g (Coalgebra.comul a)) hF
      simp only [LinearMap.comp_apply] at hstep ⊢
      rw [hstep, LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
        LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one, LinearMap.lTensor_tmul]
      rfl)
    (by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      have hlhs : ((TensorProduct.isBaseChange K (Bialgebra.CotangentSpace K H) H).lift
            (cotangentToKaehler K H) ∘ₗ
          (maurerCartanDerivation K H).liftKaehlerDifferential).compDer
            (KaehlerDifferential.D K H) a =
          (TensorProduct.isBaseChange K (Bialgebra.CotangentSpace K H) H).lift
            (cotangentToKaehler K H)
            ((Bialgebra.cotangentMap K H).lTensor H (Coalgebra.comul (R := K) a)) := by
        change (TensorProduct.isBaseChange K (Bialgebra.CotangentSpace K H) H).lift
          (cotangentToKaehler K H)
          ((maurerCartanDerivation K H).liftKaehlerDifferential (KaehlerDifferential.D K H a)) = _
        rw [Derivation.liftKaehlerDifferential_comp_D, maurerCartanDerivation_apply]
      rw [hlhs]
      let G : (H ⊗[K] H) ⊗[K] H →ₗ[K] Ω[H⁄K] :=
        smulKaehlerD K H ∘ₗ (LinearMap.mul' K H ∘ₗ (HopfAlgebra.antipode K).lTensor H).rTensor H
      have hLHS (u : H ⊗[K] H) :
          (TensorProduct.isBaseChange K (Bialgebra.CotangentSpace K H) H).lift
              (cotangentToKaehler K H) ((Bialgebra.cotangentMap K H).lTensor H u) =
            G ((TensorProduct.assoc K H H H).symm
              ((Coalgebra.comul (R := K) (A := H)).lTensor H u)) := by
        induction u using TensorProduct.inductionOn with
        | tmul x y =>
          rw [LinearMap.lTensor_tmul,
            show x ⊗ₜ[K] Bialgebra.cotangentMap K H y =
              x • (TensorProduct.mk K H (Bialgebra.CotangentSpace K H) 1
                (Bialgebra.cotangentMap K H y)) from by
                  rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
            map_smul, IsBaseChange.lift_eq, cotangentToKaehler_cotangentMap, LinearMap.lTensor_tmul]
          change x • smulKaehlerD K H ((HopfAlgebra.antipode K).rTensor H (Coalgebra.comul y)) = _
          induction Coalgebra.comul (R := K) y using TensorProduct.inductionOn with
          | tmul y₁ y₂ =>
            simp only [LinearMap.rTensor_tmul, smulKaehlerD_tmul, smul_smul,
              TensorProduct.assoc_symm_tmul, G, LinearMap.comp_apply, LinearMap.lTensor_tmul,
              LinearMap.mul'_apply]
          | add v₁ v₂ hv₁ hv₂ => simp only [TensorProduct.tmul_add, map_add, smul_add, hv₁, hv₂]
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      rw [hLHS, Coalgebra.coassoc_symm_apply a]
      have hG : G ∘ₗ (Coalgebra.comul (R := K) (A := H)).rTensor H =
          smulKaehlerD K H ∘ₗ
            (Algebra.linearMap K H ∘ₗ Coalgebra.counit (R := K) (A := H)).rTensor H := by
        dsimp only [G]
        rw [LinearMap.comp_assoc, ← LinearMap.rTensor_comp, LinearMap.comp_assoc,
          HopfAlgebra.mul_antipode_lTensor_comul]
      have hstep := congrArg (fun g : H ⊗[K] H →ₗ[K] Ω[H⁄K] ↦ g (Coalgebra.comul a)) hG
      simp only [LinearMap.comp_apply] at hstep ⊢
      rw [hstep, LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
        LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one, smulKaehlerD_tmul, one_smul]
      rfl)

/-- Evaluating `kaehlerEquivTensorCotangent K H` on `KaehlerDifferential.D K H a` gives
`(Bialgebra.cotangentMap K H).lTensor H (Coalgebra.comul a)`. -/
@[simp]
theorem kaehlerEquivTensorCotangent_D (a : H) :
    kaehlerEquivTensorCotangent K H (KaehlerDifferential.D K H a) =
      (Bialgebra.cotangentMap K H).lTensor H (Coalgebra.comul (R := K) (A := H) a) :=
  (maurerCartanDerivation K H).liftKaehlerDifferential_comp_D a

/-- Evaluating `kaehlerEquivTensorCotangent K H (D a)` at a rational point `y : H →ₐ[K] K` yields
`cotangentMap K H (leftTranslationAlgEquiv y a)`. -/
theorem lid_rTensor_kaehlerEquivTensorCotangent_D
    (y : WithConv (H →ₐ[K] K)) (a : H) :
    TensorProduct.lid K (Bialgebra.CotangentSpace K H)
        (y.ofConv.toLinearMap.rTensor (Bialgebra.CotangentSpace K H)
          (kaehlerEquivTensorCotangent K H (KaehlerDifferential.D K H a))) =
      Bialgebra.cotangentMap K H (HopfAlgebra.leftTranslationAlgEquiv y a) := by
  rw [kaehlerEquivTensorCotangent_D, HopfAlgebra.leftTranslationAlgEquiv_apply]
  induction Coalgebra.comul (R := K) a using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      TensorProduct.lid_tmul, map_smul]
  | add u v hu hv => simp only [map_add, hu, hv]

end FreeKaehler

/-! ### Part 2: Cotangent Map of a Counit-Preserving Algebra Homomorphism -/

section CounitPreserving

variable {K : Type u} [Field K]
variable {A B : Type u} [CommRing A] [HopfAlgebra K A] [CommRing B] [HopfAlgebra K B]

/-- The cotangent map `CotangentSpace K A →ₗ[K] CotangentSpace K B` induced by a counit-preserving
algebra homomorphism `φ : A →ₐ[K] B`. -/
noncomputable def cotangentMapOfCounitPreserving (φ : A →ₐ[K] B)
    (hφ : (Bialgebra.counitAlgHom K B).comp φ = Bialgebra.counitAlgHom K A) :
    Bialgebra.CotangentSpace K A →ₗ[K] Bialgebra.CotangentSpace K B :=
  Ideal.mapCotangent (Bialgebra.AugmentationIdeal K A) (Bialgebra.AugmentationIdeal K B) φ
    fun x hx ↦ by
      rw [Ideal.mem_comap]
      change Coalgebra.counit (R := K) (φ x) = 0
      have h := AlgHom.congr_fun hφ x
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] at h
      rw [h]
      exact hx

/-- On `Bialgebra.cotangentMap K A a`, `cotangentMapOfCounitPreserving φ hφ` evaluates to
`Bialgebra.cotangentMap K B (φ a)`. -/
@[simp]
theorem cotangentMapOfCounitPreserving_cotangentMap (φ : A →ₐ[K] B)
    (hφ : (Bialgebra.counitAlgHom K B).comp φ = Bialgebra.counitAlgHom K A) (a : A) :
    cotangentMapOfCounitPreserving φ hφ (Bialgebra.cotangentMap K A a) =
      Bialgebra.cotangentMap K B (φ a) := by
  rw [Bialgebra.cotangentMap_apply, Bialgebra.cotangentMap_apply,
    cotangentMapOfCounitPreserving, Ideal.mapCotangent_toCotangent]
  congr 1
  ext
  have h := AlgHom.congr_fun hφ a
  simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] at h
  simp [h, AlgHom.commutes]

/-- Translating any algebra homomorphism `φ : A →ₐ[K] B` by a point `y : B →ₐ[K] K` and
`x := y ∘ φ` produces a counit-preserving algebra homomorphism `L_y ∘ φ ∘ L_{x⁻¹}`. -/
noncomputable def translatedAlgHom (φ : A →ₐ[K] B) (y : WithConv (B →ₐ[K] K)) : A →ₐ[K] B :=
  (HopfAlgebra.leftTranslationAlgEquiv y).toAlgHom.comp
    (φ.comp (HopfAlgebra.leftTranslationAlgEquiv (toConv (y.ofConv.comp φ))⁻¹).toAlgHom)

/-- Definitional unfolding of `translatedAlgHom φ y` as `L_y ∘ φ ∘ L_{x⁻¹}` where `x = y ∘ φ`. -/
theorem translatedAlgHom_eq (φ : A →ₐ[K] B) (y : WithConv (B →ₐ[K] K)) :
    translatedAlgHom φ y =
      (HopfAlgebra.leftTranslationAlgEquiv y).toAlgHom.comp
        (φ.comp (HopfAlgebra.leftTranslationAlgEquiv (toConv (y.ofConv.comp φ))⁻¹).toAlgHom) := by
  rfl

/-- `translatedAlgHom φ y` is injective if and only if `φ` is injective. -/
theorem injective_translatedAlgHom_iff (φ : A →ₐ[K] B) (y : WithConv (B →ₐ[K] K)) :
    Function.Injective (translatedAlgHom φ y) ↔ Function.Injective φ := by
  let eL := HopfAlgebra.leftTranslationAlgEquiv y
  let eR := HopfAlgebra.leftTranslationAlgEquiv (toConv (y.ofConv.comp φ))⁻¹
  constructor
  · intro h a₁ a₂ ha
    have htr : translatedAlgHom φ y (eR.symm a₁) = translatedAlgHom φ y (eR.symm a₂) := by
      simp only [translatedAlgHom_eq, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [eR.apply_symm_apply, eR.apply_symm_apply, ha]
    exact eR.symm.injective (h htr)
  · intro h
    rw [translatedAlgHom_eq]
    exact eL.injective.comp (h.comp eR.injective)

/-- `translatedAlgHom φ y` preserves the counit algebra homomorphism. -/
theorem counitAlgHom_comp_translatedAlgHom (φ : A →ₐ[K] B) (y : WithConv (B →ₐ[K] K)) :
    (Bialgebra.counitAlgHom K B).comp (translatedAlgHom φ y) = Bialgebra.counitAlgHom K A := by
  let x : WithConv (A →ₐ[K] K) := toConv (y.ofConv.comp φ)
  have hmapId {H : Type u} [CommRing H] [HopfAlgebra K H] (z : WithConv (H →ₐ[K] K)) :
      (Algebra.ofId K K).mapValue z = z := by
    rw [show Algebra.ofId K K = AlgHom.id K K from AlgHom.ext fun _ ↦ rfl, AlgHom.mapValue_id]
    rfl
  have hy_counit : (Bialgebra.counitAlgHom K B).comp
      (HopfAlgebra.leftTranslationAlgEquiv y).toAlgHom = y.ofConv := by
    apply toConv_injective
    change toConv ((1 : WithConv (B →ₐ[K] K)).ofConv.comp
      (HopfAlgebra.leftTranslationAlgEquiv y).toAlgHom) = y
    rw [HopfAlgebra.toConv_comp_leftTranslationAlgEquiv y (1 : WithConv (B →ₐ[K] K)),
      mul_one, hmapId]
  have hx_counit : x.ofConv.comp (HopfAlgebra.leftTranslationAlgEquiv x⁻¹).toAlgHom =
      Bialgebra.counitAlgHom K A := by
    apply toConv_injective
    rw [HopfAlgebra.toConv_comp_leftTranslationAlgEquiv x⁻¹ x, hmapId, inv_mul_cancel]
    rfl
  change (Bialgebra.counitAlgHom K B).comp
      ((HopfAlgebra.leftTranslationAlgEquiv y).toAlgHom.comp
        (φ.comp (HopfAlgebra.leftTranslationAlgEquiv x⁻¹).toAlgHom)) = _
  rw [← AlgHom.comp_assoc, hy_counit, ← AlgHom.comp_assoc]
  exact hx_counit

end CounitPreserving

/-! ### Part 3: Direction 1 — Generic Injectivity of the Cotangent Map -/

section GenericSmoothness

/-- **Direction 1 (Generic Smoothness)**: if `φ : A →ₐ[K] B` is an injective `K`-algebra
homomorphism between finite-type connected commutative Hopf algebras over an algebraically closed
field `K` of characteristic zero, then there exists a rational point `y : WithConv (B →ₐ[K] K)`
such that the counit-preserving translate `translatedAlgHom φ y` induces an injective cotangent map
`CotangentSpace K A →ₗ[K] CotangentSpace K B`. -/
theorem exists_point_injective_cotangent_of_injective
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (A B : _root_.CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)]
    (φ : A →ₐ[K] B) (hφ : Function.Injective φ) :
    ∃ y : WithConv (B →ₐ[K] K),
      Function.Injective
        (cotangentMapOfCounitPreserving (translatedAlgHom φ y)
          (counitAlgHom_comp_translatedAlgHom φ y)) := by
  let _ : IsDomain A := isDomain_of_connectedSpace_charZero A
  let _ : IsDomain B := isDomain_of_connectedSpace_charZero B
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  -- Build the `B`-linear Maurer–Cartan differential `Mφ : B ⊗[K] Cot_A →ₗ[B] B ⊗[K] Cot_B`.
  let eA := kaehlerEquivTensorCotangent K A
  let eB := kaehlerEquivTensorCotangent K B
  let baseEq : B ⊗[K] Bialgebra.CotangentSpace K A ≃ₗ[B] B ⊗[A] Ω[A⁄K] :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange K A B B
      (Bialgebra.CotangentSpace K A)).symm.trans (eA.symm.baseChange A B _ _)
  let Mφ : B ⊗[K] Bialgebra.CotangentSpace K A →ₗ[B] B ⊗[K] Bialgebra.CotangentSpace K B :=
    eB.toLinearMap ∘ₗ KaehlerDifferential.mapBaseChange K A B ∘ₗ baseEq.toLinearMap
  -- Step 1: Pass to fraction fields `L = FractionRing A`, `M = FractionRing B` and show
  -- `M ⊗[B] Mφ` is injective via `TauCeti.formallySmooth_of_perfectField`.
  let L := FractionRing A
  let M := FractionRing B
  have hφ_nonZero : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ.toRingHom := fun a ha ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero ha (hφ (h0.trans (map_zero φ).symm))
  let φFrac : L →+* M := IsLocalization.map M φ.toRingHom hφ_nonZero
  let _ : Algebra L M := φFrac.toAlgebra
  have hAM : IsScalarTower A L M := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap B M (φ a) = φFrac (algebraMap A L a)
    exact (IsLocalization.map_eq hφ_nonZero a).symm
  have hKM : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply K A L, IsScalarTower.algebraMap_apply K A M,
      IsScalarTower.algebraMap_apply A L M]
  have hABM : IsScalarTower A B M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have _ : Algebra.FormallySmooth L M := TauCeti.formallySmooth_of_perfectField
  have hLM_inj : Function.Injective (KaehlerDifferential.mapBaseChange K L M) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange K L M z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  have _ : Algebra.FormallyEtale A L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have _ : Algebra.FormallyEtale B M := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  let eAL : L ⊗[A] Ω[A⁄K] ≃ₗ[L] Ω[L⁄K] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A L
  let eBM : M ⊗[B] Ω[B⁄K] ≃ₗ[M] Ω[M⁄K] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B M
  -- Show `Mφ.baseChange M : M ⊗[B] (B ⊗[K] Cot_A) →ₗ[M] M ⊗[B] (B ⊗[K] Cot_B)` is injective.
  have hMφ_inj : Function.Injective (Mφ.baseChange M) := by
    -- Express `eBM ∘ (eB.symm.baseChange B M) ∘ Mφ.baseChange M` as `mapBaseChange K L M ∘ equiv`.
    let eqSrc : M ⊗[B] (B ⊗[K] Bialgebra.CotangentSpace K A) ≃ₗ[M] M ⊗[L] Ω[L⁄K] :=
      (baseEq.baseChange B M _ _).trans
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B M M Ω[A⁄K]).trans
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange A L M M Ω[A⁄K]).symm.trans
            (eAL.baseChange L M _ _)))
    let eqTgt : M ⊗[B] (B ⊗[K] Bialgebra.CotangentSpace K B) ≃ₗ[M] Ω[M⁄K] :=
      (eB.symm.baseChange B M _ _).trans eBM
    have hcomm : eqTgt.toLinearMap ∘ₗ Mφ.baseChange M =
        KaehlerDifferential.mapBaseChange K L M ∘ₗ eqSrc.toLinearMap := by
      -- Both sides are `M`-linear and agree on `baseEq.symm` applied to `m ⊗ₜ (b ⊗ₜ D a)`.
      apply LinearMap.ext
      intro z
      obtain ⟨w, rfl⟩ := (baseEq.symm.baseChange B M _ _).surjective z
      induction w using TensorProduct.inductionOn with
      | tmul m u =>
        induction u using TensorProduct.inductionOn with
        | tmul b ω =>
          have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
            rw [KaehlerDifferential.span_range_derivation]; trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
          · rintro _ ⟨a, rfl⟩
            simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
              LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.apply_symm_apply,
              Mφ, eqSrc, eqTgt, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
              TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
              KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, eAL, eBM,
              map_smul, one_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              Algebra.smul_def]
            rw [LinearEquiv.symm_apply_apply, KaehlerDifferential.map_D,
              ← IsScalarTower.algebraMap_apply A B M a, ← IsScalarTower.algebraMap_apply A L M a]
          · simp
          · intro ω₁ ω₂ _ _ h1 h2
            simp only [TensorProduct.tmul_add, map_add, h1, h2]
          · intro a ω₁ _ h1
            have hsmul : b ⊗ₜ[A] (a • ω₁) = (φ a * b) ⊗ₜ[A] ω₁ := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def]
              rfl
            rw [hsmul]
            have hpull (c : B) : m ⊗ₜ[B] ((c * b) ⊗ₜ[A] ω₁) =
                (algebraMap B M c) • (m ⊗ₜ[B] (b ⊗ₜ[A] ω₁)) := by
              have hcb : (c * b) ⊗ₜ[A] ω₁ = c • (b ⊗ₜ[A] ω₁) := by
                rw [TensorProduct.smul_tmul', smul_eq_mul]
              rw [hcb, TensorProduct.tmul_smul, ← algebraMap_smul M c]
            rw [hpull, map_smul, map_smul, map_smul, h1]
        | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.tmul_add, map_add, hu₁, hu₂]
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    intro x₁ x₂ hx
    apply eqSrc.injective
    apply hLM_inj
    have h1 := congrArg eqTgt hx
    have hc1 := LinearMap.congr_fun hcomm x₁
    have hc2 := LinearMap.congr_fun hcomm x₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc1 hc2
    rw [← hc1, ← hc2, h1]
  -- Step 2: Choose finite `K`-bases of `Cot_A` and `Cot_B` and extract a nonzero minor `Δ ∈ B`.
  let dA := Module.finrank K (Bialgebra.CotangentSpace K A)
  let dB := Module.finrank K (Bialgebra.CotangentSpace K B)
  let bA : Module.Basis (Fin dA) K (Bialgebra.CotangentSpace K A) := Module.finBasis K _
  let bB : Module.Basis (Fin dB) K (Bialgebra.CotangentSpace K B) := Module.finBasis K _
  let bAB : Module.Basis (Fin dA) B (B ⊗[K] Bialgebra.CotangentSpace K A) := bA.baseChange B
  let bBB : Module.Basis (Fin dB) B (B ⊗[K] Bialgebra.CotangentSpace K B) := bB.baseChange B
  let Mat : Matrix (Fin dB) (Fin dA) B := LinearMap.toMatrix bAB bBB Mφ
  -- Base change `Mat` to `M`: its `mulVecLin` is conjugate to `Mφ.baseChange M`, hence injective.
  have hMatM_inj : Function.Injective (Mat.map (algebraMap B M)).mulVecLin := by
    let bAM := bAB.baseChange M
    let bBM := bBB.baseChange M
    have hmat_eq : LinearMap.toMatrix bAM bBM (Mφ.baseChange M) = Mat.map (algebraMap B M) := by
      ext i j
      simp only [Matrix.map_apply, LinearMap.toMatrix_apply, bAM, bBM, Mat,
        Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
      have h1 : Mφ (bAB j) = ∑ k : Fin dB, (bBB.repr (Mφ (bAB j)) k) • bBB k :=
        (bBB.sum_repr (Mφ (bAB j))).symm
      conv_lhs => rw [h1]
      rw [TensorProduct.tmul_sum, map_sum]
      change (FunLike.evalLinearMap M (Fin dB →₀ M) i) _ = _
      rw [map_sum]
      have hterm (k : Fin dB) :
          (FunLike.evalLinearMap M (Fin dB →₀ M) i)
            ((bBB.baseChange M).repr ((1 : M) ⊗ₜ[B] ((bBB.repr (Mφ (bAB j)) k) • bBB k))) =
            if i = k then algebraMap B M (bBB.repr (Mφ (bAB j)) k) else 0 := by
        rw [FunLike.evalLinearMap_apply, TensorProduct.tmul_smul, ← algebraMap_smul M, map_smul,
          ← Module.Basis.baseChange_apply M bBB k, Module.Basis.repr_self,
          smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp_rw [hterm]
      simp
    rw [← hmat_eq]
    intro v₁ v₂ hv
    let w₁ := bAM.equivFun.symm v₁
    let w₂ := bAM.equivFun.symm v₂
    have hw : w₁ = w₂ := by
      apply hMφ_inj
      apply bBM.repr.injective
      ext i
      have h1 := congrFun (LinearMap.toMatrix_mulVec_repr bAM bBM (Mφ.baseChange M) w₁) i
      have h2 := congrFun (LinearMap.toMatrix_mulVec_repr bAM bBM (Mφ.baseChange M) w₂) i
      have heq1 : (bAM.repr w₁ : Fin dA → M) = v₁ := bAM.equivFun.apply_symm_apply v₁
      have heq2 : (bAM.repr w₂ : Fin dA → M) = v₂ := bAM.equivFun.apply_symm_apply v₂
      rw [← h1, ← h2, heq1, heq2]
      exact congrFun hv i
    exact bAM.equivFun.symm.injective hw
  have hcol : LinearIndependent M (Mat.map (algebraMap B M))ᵀ.row := by
    rw [Matrix.row_transpose]
    exact Matrix.mulVec_injective_iff.mp hMatM_inj
  obtain ⟨σ, hσ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hcol
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose] at hσ
  let Δ : B := (Mat.submatrix σ id).det
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    apply hσ
    have hmap : algebraMap B M Δ = ((Mat.map (algebraMap B M)).submatrix σ id).det := by
      rw [RingHom.map_det]
      rfl
    rw [← hmap, h0, map_zero]
  -- Step 3: Pick `y : B →ₐ[K] K` with `y Δ ≠ 0` using `PointSeparation`.
  obtain ⟨y0, hy0⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) hΔ_ne
  let y : WithConv (B →ₐ[K] K) := toConv y0
  refine ⟨y, ?_⟩
  -- Step 4: Show that the matrix of `cot_y` in `(bA, bB)` is `Mat.map y0`, hence injective.
  let cotY := cotangentMapOfCounitPreserving (translatedAlgHom φ y)
    (counitAlgHom_comp_translatedAlgHom φ y)
  have hmat_cotY : LinearMap.toMatrix bA bB cotY = Mat.map y0 := by
    -- Evaluate `Mφ` at `y`: `ev_y (Mφ (1 ⊗ v)) = cotY v`.
    let evB : B ⊗[K] Bialgebra.CotangentSpace K B →ₗ[K] Bialgebra.CotangentSpace K B :=
      (TensorProduct.lid K (Bialgebra.CotangentSpace K B)).toLinearMap ∘ₗ
        y0.toLinearMap.rTensor (Bialgebra.CotangentSpace K B)
    have hevB_smul (b : B) (w : B ⊗[K] Bialgebra.CotangentSpace K B) :
        evB (b • w) = y0 b • evB w := by
      induction w using TensorProduct.inductionOn with
      | tmul b' c =>
        simp only [evB, TensorProduct.smul_tmul', smul_eq_mul, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul, map_mul, mul_smul]
      | add w₁ w₂ h1 h2 => simp only [smul_add, map_add, h1, h2]
    have hevB_Mφ (v : Bialgebra.CotangentSpace K A) :
        evB (Mφ ((1 : B) ⊗ₜ[K] v)) = cotY v := by
      obtain ⟨a, rfl⟩ := Bialgebra.cotangentMap_surjective K A v
      let x : WithConv (A →ₐ[K] K) := toConv (y.ofConv.comp φ)
      let a' : A := HopfAlgebra.leftTranslationAlgEquiv x⁻¹ a
      have ha' : HopfAlgebra.leftTranslationAlgEquiv x a' = a := by
        dsimp only [a']
        change (HopfAlgebra.leftTranslationAlgEquiv x *
          HopfAlgebra.leftTranslationAlgEquiv x⁻¹) a = a
        rw [← HopfAlgebra.leftTranslationAlgEquiv_mul, inv_mul_cancel,
          HopfAlgebra.leftTranslationAlgEquiv_one]
        rfl
      -- Compute `evB (Mφ ((φ ⊗ id)(eA (D a'))))` in two ways.
      let evA : A ⊗[K] Bialgebra.CotangentSpace K A →ₗ[K] Bialgebra.CotangentSpace K A :=
        (TensorProduct.lid K (Bialgebra.CotangentSpace K A)).toLinearMap ∘ₗ
          x.ofConv.toLinearMap.rTensor (Bialgebra.CotangentSpace K A)
      have hLHS : evB (Mφ (φ.toLinearMap.rTensor (Bialgebra.CotangentSpace K A)
            (eA (KaehlerDifferential.D K A a')))) =
          evB (eB (KaehlerDifferential.D K B (φ a'))) := by
        congr 1
        have hbase : baseEq (φ.toLinearMap.rTensor (Bialgebra.CotangentSpace K A)
            (eA (KaehlerDifferential.D K A a'))) =
            (1 : B) ⊗ₜ[A] KaehlerDifferential.D K A a' := by
          have hgeneral (z : A ⊗[K] Bialgebra.CotangentSpace K A) :
              baseEq (φ.toLinearMap.rTensor (Bialgebra.CotangentSpace K A) z) =
                (1 : B) ⊗ₜ[A] eA.symm z := by
            induction z using TensorProduct.inductionOn with
            | tmul r c =>
              simp only [baseEq, LinearEquiv.trans_apply, LinearMap.rTensor_tmul,
                AlgHom.toLinearMap_apply, LinearEquiv.baseChange_tmul,
                TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
              have h2 : r ⊗ₜ[K] c = r • ((1 : A) ⊗ₜ[K] c) := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
              rw [h2, map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
              rfl
            | add z₁ z₂ hz₁ hz₂ => simp only [map_add, TensorProduct.tmul_add, hz₁, hz₂]
          rw [hgeneral, LinearEquiv.symm_apply_apply]
        simp only [Mφ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hbase,
          KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
        rfl
      have hRHS_eq : evB (eB (KaehlerDifferential.D K B (φ a'))) =
          cotY (Bialgebra.cotangentMap K A a) := by
        rw [cotangentMapOfCounitPreserving_cotangentMap]
        exact lid_rTensor_kaehlerEquivTensorCotangent_D K B y (φ a')
      have hLHS_eval (z : A ⊗[K] Bialgebra.CotangentSpace K A) :
          evB (Mφ (φ.toLinearMap.rTensor (Bialgebra.CotangentSpace K A) z)) =
            evB (Mφ ((1 : B) ⊗ₜ[K] evA z)) := by
        induction z using TensorProduct.inductionOn with
        | tmul r c =>
          have h1 : φ r ⊗ₜ[K] c = φ r • ((1 : B) ⊗ₜ[K] c) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, h1, map_smul, hevB_smul,
            evA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
            TensorProduct.tmul_smul]
          rw [← algebraMap_smul B (x.ofConv r), map_smul, hevB_smul, y0.commutes]
          rfl
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [map_add, TensorProduct.tmul_add, hz₁, hz₂]
      have hEvA : evA (eA (KaehlerDifferential.D K A a')) =
          Bialgebra.cotangentMap K A (HopfAlgebra.leftTranslationAlgEquiv x a') :=
        lid_rTensor_kaehlerEquivTensorCotangent_D K A x a'
      rw [hLHS_eval, hEvA, ha'] at hLHS
      exact hLHS.trans hRHS_eq
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply, Mat]
    have hrepr := bBB.sum_repr (Mφ (bAB j))
    have hev := congrArg evB hrepr
    rw [map_sum] at hev
    have hev_lhs : evB (Mφ (bAB j)) = cotY (bA j) := by
      rw [show bAB j = (1 : B) ⊗ₜ[K] bA j from Module.Basis.baseChange_apply B bA j]
      exact hevB_Mφ (bA j)
    rw [hev_lhs] at hev
    have hterm (k : Fin dB) :
        evB ((bBB.repr (Mφ (bAB j)) k) • bBB k) = y0 (bBB.repr (Mφ (bAB j)) k) • bB k := by
      rw [hevB_smul]
      simp only [evB, bBB, Module.Basis.baseChange_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul, one_smul]
    simp_rw [hterm] at hev
    have hcoeff := congrArg
      (fun w ↦ FunLike.evalLinearMap K (Fin dB →₀ K) i (bB.repr w)) hev.symm
    rw [map_sum, map_sum] at hcoeff
    simp only [map_smul, Module.Basis.repr_self, FunLike.evalLinearMap_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hcoeff
  -- Since `((Mat.map y0).submatrix σ id).det = y0 Δ ≠ 0`, `cotY` is injective.
  let SMat : Matrix (Fin dA) (Fin dA) K := (Mat.map y0).submatrix σ id
  have hsub_det : SMat.det ≠ 0 := by
    have hdet_eq : SMat.det = y0 Δ := by
      change ((Mat.submatrix σ id).map y0.toRingHom).det = y0.toRingHom (Mat.submatrix σ id).det
      exact (RingHom.map_det y0.toRingHom _).symm
    rw [hdet_eq]
    exact hy0
  intro v₁ v₂ hv
  apply bA.repr.injective
  ext j
  have hvec : (Mat.map y0).mulVec (bA.repr v₁) = (Mat.map y0).mulVec (bA.repr v₂) := by
    rw [← hmat_cotY, LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, hv]
  have hsub_vec : SMat *ᵥ (bA.repr v₁) = SMat *ᵥ (bA.repr v₂) := by
    ext k
    exact congrFun hvec (σ k)
  have hmul := congrArg (SMat⁻¹ *ᵥ ·) hsub_vec
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsub_det),
    Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  exact congrFun hmul j

end GenericSmoothness

/-! ### Part 4: Direction 2 — Local Flatness and Injectivity from Cotangent Injectivity -/

section LocalFlatness

/-- Over a regular local ring `S`, any list of elements of `maximalIdeal S` whose images in the
cotangent space `IsLocalRing.CotangentSpace S` are linearly independent over `ResidueField S` forms
a weakly `S`-regular sequence. -/
private theorem isWeaklyRegular_of_linearIndependent_cotangent :
    ∀ (n : ℕ) {S : Type u} [CommRing S] [IsRegularLocalRing S]
      (ss : List S) (_ : ss.length = n)
      (hmem : ∀ s ∈ ss, s ∈ IsLocalRing.maximalIdeal S),
      LinearIndependent (IsLocalRing.ResidueField S)
        (fun i : Fin ss.length ↦
          (IsLocalRing.maximalIdeal S).toCotangent ⟨ss[i], hmem _ (List.getElem_mem _)⟩) →
      RingTheory.Sequence.IsWeaklyRegular S ss
  | 0, S, _, _, [], _, _, _ => RingTheory.Sequence.IsWeaklyRegular.nil S S
  | 0, _, _, _, _ :: _, hlen, _, _ => absurd hlen (Nat.succ_ne_zero _)
  | n + 1, _, _, _, [], hlen, _, _ => absurd hlen.symm (Nat.succ_ne_zero _)
  | n + 1, S, _, _, s :: ts, hlen, hmem, hli => by
    have hs_mem : s ∈ IsLocalRing.maximalIdeal S := hmem s List.mem_cons_self
    have hv0_ne : (IsLocalRing.maximalIdeal S).toCotangent ⟨s, hs_mem⟩ ≠ 0 := by
      simpa using hli.ne_zero ⟨0, Nat.succ_pos _⟩
    have hs_not_sq : s ∉ IsLocalRing.maximalIdeal S ^ 2 := by
      intro hsq
      exact hv0_ne (((IsLocalRing.maximalIdeal S).toCotangent_eq_zero ⟨s, hs_mem⟩).mpr hsq)
    have hs_ne : s ≠ 0 := fun h0 ↦ hs_not_sq (h0 ▸ Submodule.zero_mem _)
    have _ : IsDomain S := TauCeti.IsRegularLocalRing.isDomain
    have hs_reg : IsSMulRegular S s := fun a b hab ↦ mul_left_cancel₀ hs_ne hab
    let I : Ideal S := Ideal.span {s}
    let S' := S ⧸ I
    let π : S →+* S' := Ideal.Quotient.mk I
    have hI_le : I ≤ IsLocalRing.maximalIdeal S :=
      (Ideal.span_singleton_le_iff_mem _).mpr hs_mem
    have _ : IsRegularLocalRing S' :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hs_mem hs_not_sq
    have hts_mem : ∀ t ∈ ts.map π, t ∈ IsLocalRing.maximalIdeal S' := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      rw [← IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem π (hmem u (List.mem_cons_of_mem s hu))
    -- Compute the kernel of the cotangent map `q : CotangentSpace S → CotangentSpace S'`.
    have hcomap : (IsLocalRing.maximalIdeal S').comap π = IsLocalRing.maximalIdeal S := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective]
      have hker_bot : Ideal.comap π ⊥ = I := by
        rw [← RingHom.ker_eq_comap_bot]
        exact Ideal.mk_ker
      rw [hker_bot]
      exact sup_eq_left.mpr hI_le
    have hcomap_alg : IsLocalRing.maximalIdeal S ≤
        (IsLocalRing.maximalIdeal S').comap (Algebra.ofId S S') := by
      rw [← hcomap]
      exact le_rfl
    let q : IsLocalRing.CotangentSpace S →ₗ[S] IsLocalRing.CotangentSpace S' :=
      Ideal.mapCotangent (IsLocalRing.maximalIdeal S) (IsLocalRing.maximalIdeal S')
        (Algebra.ofId S S') hcomap_alg
    have hker_q : LinearMap.ker q =
        Submodule.span S {(IsLocalRing.maximalIdeal S).toCotangent ⟨s, hs_mem⟩} := by
      have h1 := Ideal.mapCotangent_ker_of_surjective (A := S) (B := S')
        (I := IsLocalRing.maximalIdeal S') (J := IsLocalRing.maximalIdeal S)
        Ideal.Quotient.mk_surjective (by
          rw [Ideal.Quotient.algebraMap_eq]
          change (IsLocalRing.maximalIdeal S').comap π = RingHom.ker π ⊔ IsLocalRing.maximalIdeal S
          rw [hcomap, show RingHom.ker π = I from Ideal.mk_ker, sup_eq_right.mpr hI_le])
      have hker_alg : RingHom.ker (algebraMap S S') = I := Ideal.mk_ker
      change LinearMap.ker (Ideal.mapCotangent _ _ (Algebra.ofId S S') _) = _
      rw [h1, hker_alg]
      ext v
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Ideal.mem_inf,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨⟨x, hx_m⟩, ⟨hx_I, _⟩, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx_I
        refine ⟨r, ?_⟩
        have hsub : (⟨r * s, hx_m⟩ : IsLocalRing.maximalIdeal S) = r • ⟨s, hs_mem⟩ := by
          ext; rfl
        rw [hsub, map_smul]
      · rintro ⟨r, rfl⟩
        refine ⟨r • (⟨s, hs_mem⟩ : IsLocalRing.maximalIdeal S),
          ⟨Ideal.mul_mem_left I r (Ideal.subset_span (Set.mem_singleton s)),
            (r • (⟨s, hs_mem⟩ : IsLocalRing.maximalIdeal S)).property⟩, map_smul _ r _⟩
    -- Residue fields of `S` and `S'` are isomorphic along `π`.
    let gRes : S →+* IsLocalRing.ResidueField S' :=
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S')).comp π
    have hgRes_surj : Function.Surjective gRes :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hgRes_ker : RingHom.ker gRes = IsLocalRing.maximalIdeal S := by
      ext a
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal S') (π a) = 0 ↔
        a ∈ IsLocalRing.maximalIdeal S
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap (f := π), hcomap]
    let eRes : IsLocalRing.ResidueField S ≃+* IsLocalRing.ResidueField S' :=
      (Ideal.quotientEquiv (IsLocalRing.maximalIdeal S) (RingHom.ker gRes) (RingEquiv.refl S)
        (by rw [hgRes_ker]; exact (Ideal.map_id _).symm)).trans
        (RingHom.quotientKerEquivOfSurjective (f := gRes) hgRes_surj)
    have hq_smul (r : IsLocalRing.ResidueField S) (v : IsLocalRing.CotangentSpace S) :
        q (r • v) = eRes r • q v := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      have heRes_mk : eRes (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (π a) := rfl
      rw [heRes_mk]
      change q ((a : S) • v) = (π a) • q v
      rw [map_smul]
      rfl
    -- Deduce linear independence of `(ts.map π)` in `CotangentSpace S'`.
    have hli' : LinearIndependent (IsLocalRing.ResidueField S')
        (fun i : Fin (ts.map π).length ↦
          (IsLocalRing.maximalIdeal S').toCotangent
            ⟨(ts.map π)[i], hts_mem _ (List.getElem_mem _)⟩) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let cS : Fin ts.length → IsLocalRing.ResidueField S :=
        fun i ↦ eRes.symm (c ⟨i.val, by simp [i.isLt]⟩)
      have hq_sum : q (∑ i : Fin ts.length, cS i •
          (IsLocalRing.maximalIdeal S).toCotangent
            ⟨ts[i], hmem _ (List.mem_cons_of_mem s (List.getElem_mem _))⟩) = 0 := by
        rw [map_sum]
        simp_rw [hq_smul, cS, RingEquiv.apply_symm_apply]
        have hsum_eq : ∑ i : Fin ts.length, c ⟨i.val, by simp [i.isLt]⟩ •
            q ((IsLocalRing.maximalIdeal S).toCotangent
              ⟨ts[i], hmem _ (List.mem_cons_of_mem s (List.getElem_mem _))⟩) =
            ∑ i : Fin (ts.map π).length, c i •
              (IsLocalRing.maximalIdeal S').toCotangent
                ⟨(ts.map π)[i], hts_mem _ (List.getElem_mem _)⟩ := by
          refine Fintype.sum_equiv
            (Fin.castOrderIso (List.length_map π).symm).toEquiv _ _ fun i ↦ ?_
          refine congrArg (c ⟨i.val, by simp [i.isLt]⟩ • ·) ?_
          dsimp only [q]
          rw [Ideal.mapCotangent_toCotangent]
          congr 1
          apply Subtype.ext
          exact (List.getElem_map π).symm
        exact hsum_eq.trans hc
      have hmem_ker : ∑ i : Fin ts.length, cS i •
          (IsLocalRing.maximalIdeal S).toCotangent
            ⟨ts[i], hmem _ (List.mem_cons_of_mem s (List.getElem_mem _))⟩ ∈ LinearMap.ker q :=
        hq_sum
      rw [hker_q, Submodule.mem_span_singleton] at hmem_ker
      obtain ⟨r0, hr0⟩ := hmem_ker
      let r0' : IsLocalRing.ResidueField S := Ideal.Quotient.mk _ r0
      have hr0' : r0 • (IsLocalRing.maximalIdeal S).toCotangent ⟨s, hs_mem⟩ =
          r0' • (IsLocalRing.maximalIdeal S).toCotangent ⟨s, hs_mem⟩ := rfl
      rw [hr0'] at hr0
      let d : Fin (s :: ts).length → IsLocalRing.ResidueField S :=
        fun j ↦ if hj : j.val = 0 then -r0' else cS ⟨j.val - 1, by
          have hlt := j.isLt; simp only [List.length_cons] at hlt; omega⟩
      have hd_sum : ∑ j : Fin (s :: ts).length, d j •
          (IsLocalRing.maximalIdeal S).toCotangent
            ⟨(s :: ts)[j], hmem _ (List.getElem_mem _)⟩ = 0 := by
        have hcast : ∑ j : Fin (s :: ts).length, d j •
            (IsLocalRing.maximalIdeal S).toCotangent
              ⟨(s :: ts)[j], hmem _ (List.getElem_mem _)⟩ =
            ∑ j : Fin (ts.length + 1), d ⟨j.val, by simp [j.isLt]⟩ •
              (IsLocalRing.maximalIdeal S).toCotangent
                ⟨(s :: ts)[j.val]'(by simp [j.isLt]), hmem _ (List.getElem_mem _)⟩ :=
          Fintype.sum_equiv (Fin.castOrderIso (List.length_cons (a := s) (as := ts))).toEquiv
            _ _ fun _ ↦ rfl
        rw [hcast, Fin.sum_univ_succ]
        simp only [d, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
          Nat.add_sub_cancel, neg_smul]
        have hhead : (IsLocalRing.maximalIdeal S).toCotangent
            ⟨(s :: ts)[0]'(by simp), hmem _ (List.getElem_mem _)⟩ =
            (IsLocalRing.maximalIdeal S).toCotangent ⟨s, hs_mem⟩ := rfl
        have htail : ∑ x : Fin ts.length, cS ⟨x.val, x.isLt⟩ •
            (IsLocalRing.maximalIdeal S).toCotangent
              ⟨(s :: ts)[x.val + 1]'(by simp [x.isLt]), hmem _ (List.getElem_mem _)⟩ =
            ∑ i : Fin ts.length, cS i •
              (IsLocalRing.maximalIdeal S).toCotangent
                ⟨ts[i], hmem _ (List.mem_cons_of_mem s (List.getElem_mem _))⟩ :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hhead, htail, ← hr0, neg_add_cancel]
      have hd0 := Fintype.linearIndependent_iff.mp hli d hd_sum
      intro i
      have hi0 := hd0 ⟨i.val + 1, by
        have hlt := i.isLt; simp only [List.length_map] at hlt; simp only [List.length_cons]; omega⟩
      simp only [d, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, cS] at hi0
      exact eRes.symm.injective (hi0.trans (map_zero eRes.symm).symm)
    have hreg_ts : RingTheory.Sequence.IsWeaklyRegular S' (ts.map π) :=
      isWeaklyRegular_of_linearIndependent_cotangent n (ts.map π)
        (by rw [List.length_map]; exact Nat.succ.inj hlen) hts_mem hli'
    have hreg_S' : RingTheory.Sequence.IsWeaklyRegular S' ts :=
      (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := S) (S := S') S' ts).mp hreg_ts
    have hI_eq : I = s • (⊤ : Submodule S S) := by
      ext x
      simp only [I, Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_top, true_and, smul_eq_mul, dvd_def, eq_comm]
    let eQ : S' ≃ₗ[S] QuotSMulTop s S := Submodule.quotEquivOfEq I (s • (⊤ : Submodule S S)) hI_eq
    have hreg_quot : RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop s S) ts :=
      (eQ.isWeaklyRegular_congr ts).mp hreg_S'
    exact (RingTheory.Sequence.isWeaklyRegular_cons_iff S s ts).mpr ⟨hs_reg, hreg_quot⟩

/-- **Direction 2 (Local Flatness)**: if `φ : A →ₐ[K] B` is a counit-preserving `K`-algebra
homomorphism between finite-type connected commutative Hopf algebras over a field `K` of
characteristic zero, and its cotangent map `cotangentMapOfCounitPreserving φ hφ` is injective,
then `φ` is injective. -/
theorem injective_of_injective_cotangent
    {K : Type u} [Field K] [CharZero K]
    (A B : _root_.CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)]
    (φ : A →ₐ[K] B)
    (hφ : (Bialgebra.counitAlgHom K B).comp φ = Bialgebra.counitAlgHom K A)
    (hcot : Function.Injective (cotangentMapOfCounitPreserving φ hφ)) :
    Function.Injective φ := by
  let _ : IsDomain A := isDomain_of_connectedSpace_charZero A
  let _ : IsDomain B := isDomain_of_connectedSpace_charZero B
  have _ : Algebra.Smooth K A := (TauCeti.smoothCommHopfAlgProperty_iff _).mp
    (TauCeti.smoothCommHopfAlgProperty_of_charZero K A)
  have _ : Algebra.Smooth K B := (TauCeti.smoothCommHopfAlgProperty_iff _).mp
    (TauCeti.smoothCommHopfAlgProperty_of_charZero K B)
  have _ : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := K)
  have _ : IsRegularRing B := TauCeti.IsRegularRing.of_smooth (R := K)
  let mA : Ideal A := Bialgebra.AugmentationIdeal K A
  let mB : Ideal B := Bialgebra.AugmentationIdeal K B
  have hmA_max : mA.IsMaximal := by
    have hsurj : Function.Surjective (Bialgebra.counitAlgHom K A).toRingHom :=
      fun r ↦ ⟨algebraMap K A r, (Bialgebra.counitAlgHom K A).commutes r⟩
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hmB_max : mB.IsMaximal := by
    have hsurj : Function.Surjective (Bialgebra.counitAlgHom K B).toRingHom :=
      fun r ↦ ⟨algebraMap K B r, (Bialgebra.counitAlgHom K B).commutes r⟩
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hcomap : mB.comap φ.toRingHom = mA := by
    ext a
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change Coalgebra.counit (R := K) (φ a) = 0 ↔ Coalgebra.counit (R := K) a = 0
    have h := AlgHom.congr_fun hφ a
    simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] at h
    rw [h]
  let R := Localization.AtPrime mA
  let S := Localization.AtPrime mB
  have _ : IsRegularLocalRing R := IsRegularRing.isRegularLocalRing_localization mA
  have _ : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization mB
  let f : R →+* S := Localization.localRingHom mA mB φ.toRingHom hcomap.symm
  have _ : IsLocalHom f := inferInstance
  -- Identify `K` with `ResidueField S`.
  let eKB : K ≃+* B ⧸ mB := (RingHom.quotientKerEquivOfSurjective
    (f := (Bialgebra.counitAlgHom K B).toRingHom)
    (fun r ↦ ⟨algebraMap K B r, (Bialgebra.counitAlgHom K B).commutes r⟩)).symm
  let eKS : K ≃+* IsLocalRing.ResidueField S :=
    eKB.trans (IsLocalization.AtPrime.equivQuotMaximalIdeal mB S).toRingEquiv
  -- Pick a `K`-basis of `CotangentSpace K A`, lift to elements of `mA`, and push to `R`.
  let d := Module.finrank K (Bialgebra.CotangentSpace K A)
  let bA : Module.Basis (Fin d) K (Bialgebra.CotangentSpace K A) := Module.finBasis K _
  have hlift (i : Fin d) : ∃ a : mA, mA.toCotangent a = bA i :=
    mA.toCotangent_surjective (bA i)
  choose aElem haElem using hlift
  let rs : List R := List.ofFn fun i : Fin d ↦ algebraMap A R (aElem i : A)
  -- Show `Ideal.ofList rs = IsLocalRing.maximalIdeal R` via Nakayama's lemma.
  have hrs_le : Ideal.ofList rs ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, Ideal.span_le]
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R mA _).mpr (aElem i).property
  have hrs_eq : Ideal.ofList rs = IsLocalRing.maximalIdeal R := by
    apply le_antisymm hrs_le
    -- `m_R ≤ Ideal.ofList rs ⊔ m_R • m_R` because `aElem` spans `mA / mA² ≃ m_R / m_R²`.
    have hsup : IsLocalRing.maximalIdeal R ≤
        Ideal.ofList rs ⊔ (IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal R) := by
      intro x hx
      let eLocA := Ideal.cotangentLocalizationEquiv mA R
      obtain ⟨v, hv⟩ := eLocA.surjective ((IsLocalRing.maximalIdeal R).toCotangent ⟨x, hx⟩)
      have hv_sum : v = ∑ i : Fin d, bA.repr v i • mA.toCotangent (aElem i) := by
        simp_rw [haElem]; exact (bA.sum_repr v).symm
      let y : R := ∑ i : Fin d,
        algebraMap A R (algebraMap K A (bA.repr v i)) * algebraMap A R (aElem i : A)
      have hy_mem_list : y ∈ Ideal.ofList rs := by
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩))
      have hy_mem_max : y ∈ IsLocalRing.maximalIdeal R := hrs_le hy_mem_list
      have hcot_eq : (IsLocalRing.maximalIdeal R).toCotangent ⟨y, hy_mem_max⟩ =
          (IsLocalRing.maximalIdeal R).toCotangent ⟨x, hx⟩ := by
        rw [← hv, hv_sum, map_sum]
        have hsum_y : (IsLocalRing.maximalIdeal R).toCotangent ⟨y, hy_mem_max⟩ =
            ∑ i : Fin d, eLocA (bA.repr v i • mA.toCotangent (aElem i)) := by
          have hy_sub : (⟨y, hy_mem_max⟩ : IsLocalRing.maximalIdeal R) =
              ∑ i : Fin d, (algebraMap A R (algebraMap K A (bA.repr v i)) : R) •
                (⟨algebraMap A R (aElem i : A),
                  (IsLocalization.AtPrime.to_map_mem_maximal_iff R mA _).mpr (aElem i).property⟩ :
                  IsLocalRing.maximalIdeal R) := by
            ext
            simp only [y, Submodule.coe_sum, SetLike.val_smul, smul_eq_mul]
          rw [hy_sub, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          have hsmul_A : bA.repr v i • mA.toCotangent (aElem i) =
              algebraMap K A (bA.repr v i) • mA.toCotangent (aElem i) :=
            (algebraMap_smul A (bA.repr v i) _).symm
          rw [hsmul_A, map_smul, Ideal.cotangentLocalizationEquiv_toCotangent, algebraMap_smul]
        exact hsum_y
      have hdiff_sq : x - y ∈ IsLocalRing.maximalIdeal R ^ 2 := by
        have h := (IsLocalRing.maximalIdeal R).toCotangent_eq.mp hcot_eq.symm
        simpa using h
      rw [pow_two] at hdiff_sq
      rw [Ideal.smul_eq_mul]
      have hx_eq : x = y + (x - y) := (add_sub_cancel y x).symm
      rw [hx_eq]
      exact Submodule.add_mem_sup hy_mem_list hdiff_sq
    -- Apply Nakayama on `(maximalIdeal R)` modulo `Ideal.ofList rs`.
    let Q := R ⧸ Ideal.ofList rs
    let mkQ : R →ₗ[R] Q := (Ideal.Quotient.mkₐ R (Ideal.ofList rs)).toLinearMap
    let M : Submodule R Q := Submodule.map mkQ (IsLocalRing.maximalIdeal R)
    have hM_le : M ≤ IsLocalRing.maximalIdeal R • M := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hsup hx)
      have hy0 : mkQ y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
      rw [map_add, hy0, zero_add]
      rw [← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem hz
    have hM_bot : M = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) M
        (Submodule.FG.map _ (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing)
        hM_le (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    intro x hx
    have h0 : mkQ x = 0 := by
      have : mkQ x ∈ M := Submodule.mem_map_of_mem hx
      rwa [hM_bot, Submodule.mem_bot] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  -- Show `rs.map f` has linearly independent cotangent classes in `CotangentSpace S`.
  have hmap_mem : ∀ s ∈ rs.map f, s ∈ IsLocalRing.maximalIdeal S := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact (IsLocalRing.mem_maximalIdeal _).mpr
      (mt (IsLocalHom.map_nonunit (f := f) r)
        ((IsLocalRing.mem_maximalIdeal _).mp (hrs_le (Ideal.subset_span hr))))
  have hlen_map : (rs.map f).length = d := by simp [rs]
  have hmap_li : LinearIndependent (IsLocalRing.ResidueField S)
      (fun i : Fin (rs.map f).length ↦
        (IsLocalRing.maximalIdeal S).toCotangent
          ⟨(rs.map f)[i], hmap_mem _ (List.getElem_mem _)⟩) := by
    let eLocB := Ideal.cotangentLocalizationEquiv mB S
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hterm (i : Fin (rs.map f).length) :
        c i • (IsLocalRing.maximalIdeal S).toCotangent
            ⟨(rs.map f)[i], hmap_mem _ (List.getElem_mem _)⟩ =
          eLocB (eKS.symm (c i) •
            cotangentMapOfCounitPreserving φ hφ (bA ⟨i.val, hlen_map ▸ i.isLt⟩)) := by
      have hidx : i.val < d := hlen_map ▸ i.isLt
      have hget : (rs.map f)[i.val] = algebraMap B S (φ (aElem ⟨i.val, hidx⟩ : A)) := by
        rw [List.getElem_map]
        simp only [rs, List.getElem_ofFn]
        exact Localization.localRingHom_to_map mA mB φ.toRingHom hcomap.symm _
      have hcot_eq : (IsLocalRing.maximalIdeal S).toCotangent
            ⟨(rs.map f)[i], hmap_mem _ (List.getElem_mem _)⟩ =
          eLocB (cotangentMapOfCounitPreserving φ hφ (bA ⟨i.val, hidx⟩)) := by
        rw [← haElem ⟨i.val, hidx⟩, cotangentMapOfCounitPreserving, Ideal.mapCotangent_toCotangent,
          Ideal.cotangentLocalizationEquiv_toCotangent]
        congr 1; ext; exact hget
      rw [hcot_eq]
      have hsmul_K : eKS.symm (c i) • cotangentMapOfCounitPreserving φ hφ (bA ⟨i.val, hidx⟩) =
          eKB (eKS.symm (c i)) • cotangentMapOfCounitPreserving φ hφ (bA ⟨i.val, hidx⟩) := by
        have hmk : eKB (eKS.symm (c i)) =
            Ideal.Quotient.mk mB (algebraMap K B (eKS.symm (c i))) := by
          apply eKB.symm.injective
          rw [RingEquiv.symm_apply_apply]
          change eKS.symm (c i) =
            (Bialgebra.counitAlgHom K B) (algebraMap K B (eKS.symm (c i)))
          exact ((Bialgebra.counitAlgHom K B).commutes (eKS.symm (c i))).symm
        rw [hmk]
        exact (algebraMap_smul B (eKS.symm (c i)) _).symm
      rw [hsmul_K, Ideal.cotangentLocalizationEquiv_smul]
      congr 1
      change c i = eKS (eKS.symm (c i))
      exact (eKS.apply_symm_apply (c i)).symm
    simp_rw [hterm, ← map_sum] at hc
    have hsum0 : ∑ i : Fin (rs.map f).length, eKS.symm (c i) •
        cotangentMapOfCounitPreserving φ hφ (bA ⟨i.val, hlen_map ▸ i.isLt⟩) = 0 :=
      eLocB.injective (hc.trans (map_zero eLocB).symm)
    simp_rw [← map_smul] at hsum0
    rw [← map_sum, ← map_zero (cotangentMapOfCounitPreserving φ hφ)] at hsum0
    have hsum_A : ∑ i : Fin (rs.map f).length, eKS.symm (c i) •
        bA ⟨i.val, hlen_map ▸ i.isLt⟩ = 0 := hcot hsum0
    have hsum_d : ∑ i : Fin d,
        eKS.symm (c ⟨i.val, hlen_map.symm ▸ i.isLt⟩) • bA i = 0 := by
      refine (Fintype.sum_equiv (Fin.castOrderIso hlen_map.symm).toEquiv _ _ fun i ↦ ?_).trans
        hsum_A
      rfl
    have hc0 := Fintype.linearIndependent_iff.mp bA.linearIndependent _ hsum_d
    intro i
    have hi := hc0 ⟨i.val, hlen_map ▸ i.isLt⟩
    exact eKS.symm.injective (hi.trans (map_zero eKS.symm).symm)
  have hreg : RingTheory.Sequence.IsWeaklyRegular S (rs.map f) :=
    isWeaklyRegular_of_linearIndependent_cotangent (rs.map f).length (rs.map f) rfl hmap_mem hmap_li
  have hf_flat : f.Flat := RingHom.Flat.of_isWeaklyRegular_map f hrs_eq hreg
  have hf_inj : Function.Injective f := by
    algebraize [f]
    have _ : Module.Flat R S := hf_flat
    have _ : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact FaithfulSMul.algebraMap_injective R S
  -- Pull back injectivity from `f : R →+* S` to `φ : A →ₐ[K] B`.
  intro a₁ a₂ ha
  have hlocA_inj : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors mA)
  apply hlocA_inj
  apply hf_inj
  change Localization.localRingHom mA mB φ.toRingHom hcomap.symm (algebraMap A R a₁) =
    Localization.localRingHom mA mB φ.toRingHom hcomap.symm (algebraMap A R a₂)
  rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
  exact congrArg (algebraMap B S) ha

end LocalFlatness

/-! ### Part 5: Chevalley Constructibility Bridge -/

section ChevalleyBridge

/-- For finite-type connected commutative Hopf algebras `A, B` over an algebraically closed field
`K` of characteristic zero, `φ : A →ₐ[K] B` is injective if and only if the induced map on
`K`-points covers a nonempty principal open set `{x : A →ₐ[K] K | x a ≠ 0}` for some `a ≠ 0`. -/
theorem injective_iff_exists_nonempty_basicOpen_subset_range_points
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (A B : _root_.CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)]
    (φ : A →ₐ[K] B) :
    Function.Injective φ ↔
      ∃ a : A, a ≠ 0 ∧ ∀ x : A →ₐ[K] K, x a ≠ 0 → ∃ y : B →ₐ[K] K, y.comp φ = x := by
  let _ : IsDomain A := isDomain_of_connectedSpace_charZero A
  let _ : IsDomain B := isDomain_of_connectedSpace_charZero B
  constructor
  · intro hinj
    have hft : φ.toRingHom.FiniteType := RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap K A) (g := φ.toRingHom)
      (φ.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr
        (inferInstance : Algebra.FiniteType K B))
    let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
    have hfp : φ.toRingHom.FinitePresentation :=
      RingHom.FinitePresentation.of_finiteType.mp hft
    have hdense : DenseRange (PrimeSpectrum.comap φ.toRingHom) :=
      RingHom.denseRange_comap_of_injective φ.toRingHom hinj
    have hUdense : Dense (interior (Set.range (PrimeSpectrum.comap φ.toRingHom))) :=
      (PrimeSpectrum.isConstructible_range_comap hfp).dense_interior hdense
    let _ : Nonempty (PrimeSpectrum A) := ⟨AlgHom.kernelPoint (Bialgebra.counitAlgHom K A)⟩
    obtain ⟨p, hpU⟩ := hUdense.nonempty
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hpa, haU⟩ := (PrimeSpectrum.isBasis_basic_opens.mem_nhds_iff.mp
      (isOpen_interior.mem_nhds hpU))
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, PrimeSpectrum.basicOpen_zero] at hpa
      exact hpa
    refine ⟨a, ha_ne, fun x hxa ↦ ?_⟩
    have hkx : (AlgHom.kernelPoint x : PrimeSpectrum A) ∈
        (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
      change a ∉ (AlgHom.kernelPoint x).asIdeal
      rw [AlgHom.kernelPoint_asIdeal]
      exact hxa
    obtain ⟨P, hP⟩ := interior_subset (haU hkx)
    have hP' : PrimeSpectrum.comap φ.toRingHom P =
        ⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime x.toRingHom⟩ := by
      apply PrimeSpectrum.ext
      exact (congrArg PrimeSpectrum.asIdeal hP).trans (AlgHom.kernelPoint_asIdeal x)
    exact _root_.AlgHom.exists_comp_eq_of_comap_eq_ker φ hft x P hP'
  · rintro ⟨a, ha_ne, hcov⟩
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hab : a * b = 0 := by
      apply TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K)
      intro x
      rw [map_mul, map_zero]
      by_cases hxa : x a = 0
      · rw [hxa, zero_mul]
      · obtain ⟨y, hy⟩ := hcov x hxa
        rw [← hy, AlgHom.comp_apply, AlgHom.comp_apply, hb, map_zero, mul_zero]
    exact (mul_eq_zero.mp hab).resolve_left ha_ne

end ChevalleyBridge

end TauCeti.PopovProof
