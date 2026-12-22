module

public import PaperLib.RingTheory.ReesAlgebra.AssociatedGraded
public import PaperLib.RingTheory.ReesAlgebra.LinearType
public import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import PaperLib.RingTheory.ReesAlgebra.RegularSequence
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Hom
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Relative
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Splitting
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Projective Normal Cones, Linear-Type Centers, and Witnesses

Defines the projective normal cone `I.projectiveNormalCone = Proj (Ideal.AssociatedGraded.grade I)`
over `TauCeti`'s canonical `(R ⧸ I)`-grading on `I.AssociatedGraded` and center-fiber theory
(`TauCeti.AlgebraicGeometry.Blowup.CenterFiber`), proves the symmetric-algebra presentations for
ideals of linear type, and constructs explicit witnesses over `ℚ[X]` and `ℚ[X₀, X₁]`.

## Main declarations

* `Ideal.projectiveNormalCone`, `Ideal.projectiveNormalCone_def`: projective normal cone
  `Proj (gr_I R)`.
* `reesAlgebra.toSymmetricAlgebraGraded`, `Ideal.IsLinearType.projReesIsoSymmetric`,
  `Ideal.IsLinearType.isPullback_projectiveNormalCone_projSymmetric`,
  `Ideal.IsLinearType.projectiveNormalConeIsoProjSymmetric`: symmetric-algebra presentations for
  ideals of linear type.
* `Ideal.NormalConeWitnesses`: witnesses over `ℚ[X]` and `ℚ[X₀, X₁]` for linear type,
  `Proj (gr_{(X)}(ℚ[X])) ≅ Spec ℚ`, `Proj (gr_{(X₀, X₁)}(ℚ[X₀, X₁])) ≅ ℙ¹_ℚ`, and `[𝒪(1)] ≠ 1`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace DirectSum Polynomial AlgebraicGeometry
open scoped TensorProduct

universe u

/-! ### 1. The projective normal cone -/

namespace Ideal

variable {R : Type u} [CommRing R]

/-- The **projective normal cone** `Proj (gr_I R)` of the closed subscheme `V(I) ⊆ Spec R`. -/
@[expose] noncomputable def projectiveNormalCone (I : Ideal R) : Scheme.{u} :=
  Proj (AssociatedGraded.grade I)

/-- Definitional unfolding of `Ideal.projectiveNormalCone`. -/
theorem projectiveNormalCone_def (I : Ideal R) :
    I.projectiveNormalCone = Proj (AssociatedGraded.grade I) := (rfl)

end Ideal

/-! ### 2. Symmetric-algebra presentation for ideals of linear type -/

namespace reesAlgebra

variable {R : Type*} [CommRing R]

/-- Inverse `ℕ`-graded homomorphism `reesAlgebra I →+*ᵍ SymmetricAlgebra R I` for linear type. -/
noncomputable def toSymmetricAlgebraGraded (I : Ideal R) [I.IsLinearType] :
    grade I →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule R I where
  __ := (equivOfIsLinearType I).symm.toRingHom
  map_mem {n f} hf := by
    let z := (equivOfIsLinearType I).symm f
    have hz : fromSymmetricAlgebraGraded I
        (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z n) =
          fromSymmetricAlgebraGraded I z := by
      rw [GradedRingHom.map_directSumDecompose, fromSymmetricAlgebraGraded_apply,
        ← equivOfIsLinearType_def, AlgEquiv.apply_symm_apply,
        DirectSum.decompose_of_mem_same (grade I) hf]
    have heq : (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z n :
        SymmetricAlgebra R I) = z :=
      (Ideal.isLinearType_iff.mp ‹I.IsLinearType›) <| by
        simpa only [fromSymmetricAlgebraGraded_apply] using hz
    change z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R I n
    rw [← heq]; exact SetLike.coe_mem _

/-- The underlying ring homomorphism of `reesAlgebra.toSymmetricAlgebraGraded I` is
`(equivOfIsLinearType I).symm.toRingHom`. -/
theorem toSymmetricAlgebraGraded_def (I : Ideal R) [I.IsLinearType] :
    (toSymmetricAlgebraGraded I).toRingHom = (equivOfIsLinearType I).symm.toRingHom := (rfl)

/-- Evaluating `reesAlgebra.toSymmetricAlgebraGraded I` agrees with
`(equivOfIsLinearType I).symm`. -/
@[simp, grind =]
theorem toSymmetricAlgebraGraded_apply (I : Ideal R) [I.IsLinearType] (f : reesAlgebra I) :
    toSymmetricAlgebraGraded I f = (equivOfIsLinearType I).symm f := (rfl)

end reesAlgebra

namespace Ideal.IsLinearType

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- **Symmetric-algebra presentation of the blowup**: when `I : Ideal R` is of linear type, the
canonical graded isomorphism `SymmetricAlgebra R I ≃+*ᵍ reesAlgebra I` induces a canonical
`Spec R`-scheme isomorphism `Proj (reesAlgebra.grade I) ≅ Proj (Sym_R I)`. -/
noncomputable def projReesIsoSymmetric (hI : I.IsLinearType) :
    Proj (reesAlgebra.grade I) ≅ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) :=
  have := hI
  Proj.mapIso (reesAlgebra.fromSymmetricAlgebraGraded I) (reesAlgebra.toSymmetricAlgebraGraded I)
    (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])
    (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])

/-- Definitional unfolding of `Ideal.IsLinearType.projReesIsoSymmetric`. -/
theorem projReesIsoSymmetric_def (hI : I.IsLinearType) :
    hI.projReesIsoSymmetric = (have := hI; Proj.mapIso (reesAlgebra.fromSymmetricAlgebraGraded I)
      (reesAlgebra.toSymmetricAlgebraGraded I)
      (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])
      (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])) := (rfl)

/-- `Ideal.IsLinearType.projReesIsoSymmetric` commutes with the projections to `Spec R`. -/
@[reassoc (attr := simp)]
theorem projReesIsoSymmetric_hom_projToSpec (hI : I.IsLinearType) :
    hI.projReesIsoSymmetric.hom ≫ TauCeti.SymmetricAlgebra.projToSpec R I =
      Proj.toSpecCoeff (reesAlgebra.grade I) := by
  have := hI
  rw [projReesIsoSymmetric_def, Proj.mapIso_hom, ← Proj.toSpecCoeff_homogeneousSubmodule]
  refine Proj.map_toSpecCoeff _ _ _ fun r ↦ ?_
  rw [reesAlgebra.fromSymmetricAlgebraGraded_def]
  exact SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R (reesAlgebra.grade I)
    (reesAlgebra.degreeOneToGrade I) r

/-- The inverse of `Ideal.IsLinearType.projReesIsoSymmetric` commutes with `Spec R`. -/
@[reassoc (attr := simp)]
theorem projReesIsoSymmetric_inv_toSpecCoeff (hI : I.IsLinearType) :
    hI.projReesIsoSymmetric.inv ≫ Proj.toSpecCoeff (reesAlgebra.grade I) =
      TauCeti.SymmetricAlgebra.projToSpec R I := by
  rw [← hI.projReesIsoSymmetric_hom_projToSpec, Iso.inv_hom_id_assoc]

/-- Transport of the projective normal cone pullback square along `projReesIsoSymmetric`. -/
theorem isPullback_projectiveNormalCone_projSymmetric (hI : I.IsLinearType) :
    IsPullback (TauCeti.AlgebraicGeometry.affineBlowupAssociatedGradedι I ≫
        hI.projReesIsoSymmetric.hom)
      (Proj.toSpecCoeff (Ideal.AssociatedGraded.grade I))
      (Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  (TauCeti.AlgebraicGeometry.isPullback_affineBlowupAssociatedGradedι I).of_iso
    (Iso.refl _) hI.projReesIsoSymmetric
    (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by simp [Proj.toSpecCoeff_homogeneousSubmodule])
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- For an ideal `I : Ideal R` of linear type, `I.projectiveNormalCone` is canonically isomorphic
over `Spec (R ⧸ I)` to `Proj (Sym_{R ⧸ I} ((R ⧸ I) ⊗[R] I))`. -/
noncomputable def projectiveNormalConeIsoProjSymmetric (hI : I.IsLinearType) :
    I.projectiveNormalCone ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule (R ⧸ I) ((R ⧸ I) ⊗[R] I)) :=
  (hI.isPullback_projectiveNormalCone_projSymmetric).isoPullback ≪≫
    (Proj.symmetricAlgebraBaseChangeIso R (R ⧸ I) I).symm

/-- Definitional unfolding of `Ideal.IsLinearType.projectiveNormalConeIsoProjSymmetric`. -/
theorem projectiveNormalConeIsoProjSymmetric_def (hI : I.IsLinearType) :
    hI.projectiveNormalConeIsoProjSymmetric =
      ((hI.isPullback_projectiveNormalCone_projSymmetric).isoPullback ≪≫
        (Proj.symmetricAlgebraBaseChangeIso R (R ⧸ I) I).symm) := (rfl)

/-- `Ideal.IsLinearType.projectiveNormalConeIsoProjSymmetric` commutes with `Spec (R ⧸ I)`. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoProjSymmetric_hom_projToSpec (hI : I.IsLinearType) :
    hI.projectiveNormalConeIsoProjSymmetric.hom ≫
        TauCeti.SymmetricAlgebra.projToSpec (R ⧸ I) ((R ⧸ I) ⊗[R] I) =
      Proj.toSpecCoeff (Ideal.AssociatedGraded.grade I) := by
  change ((hI.isPullback_projectiveNormalCone_projSymmetric).isoPullback ≪≫
        (Proj.symmetricAlgebraBaseChangeIso R (R ⧸ I) I).symm).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec (R ⧸ I) ((R ⧸ I) ⊗[R] I) =
    Proj.toSpecCoeff (Ideal.AssociatedGraded.grade I)
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← Proj.toSpecCoeff_homogeneousSubmodule,
    Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff, IsPullback.isoPullback_hom_snd]

/-- Inverse compatibility of `projectiveNormalConeIsoProjSymmetric` over `Spec (R ⧸ I)`. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoProjSymmetric_inv_toSpecQuotient (hI : I.IsLinearType) :
    hI.projectiveNormalConeIsoProjSymmetric.inv ≫
        Proj.toSpecCoeff (Ideal.AssociatedGraded.grade I) =
      TauCeti.SymmetricAlgebra.projToSpec (R ⧸ I) ((R ⧸ I) ⊗[R] I) := by
  rw [← hI.projectiveNormalConeIsoProjSymmetric_hom_projToSpec, Iso.inv_hom_id_assoc]

end Ideal.IsLinearType

/-! ### 3. Normal-cone and linear-type witnesses over `ℚ[X]` and `ℚ[X₀, X₁]` -/

namespace Ideal.NormalConeWitnesses

open TauCeti.AlgebraicGeometry

/-- The principal ideal `(X)` in `ℚ[X]` is of linear type. -/
theorem isLinearType_span_X_rat : (Ideal.span {(Polynomial.X : ℚ[X])}).IsLinearType :=
  Ideal.isLinearType_span_singleton_of_mul_injective (mul_right_injective₀ Polynomial.X_ne_zero)

private noncomputable def quotSpanXRatEquiv :
    (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])}) ≃+* ℚ := by
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) = Ideal.span {(Polynomial.X : ℚ[X])} :=
    Ideal.ext fun p ↦ by
      rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      rfl
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩)

private lemma isIso_projectiveNormalConeToSpecQuotient_span_X_rat :
    IsIso (Proj.toSpecCoeff
      (Ideal.AssociatedGraded.grade (Ideal.span {(Polynomial.X : ℚ[X])}))) := by
  have : IsIso (Proj.toSpecCoeff (reesAlgebra.grade (Ideal.span {(Polynomial.X : ℚ[X])}))) := by
    rw [toSpecCoeff_reesAlgebra]
    exact isIso_toSpecZero_reesAlgebra_span_singleton fun _ _ h ↦
      mul_left_cancel₀ Polynomial.X_ne_zero h
  exact IsPullback.isIso_snd_of_isIso
    (isPullback_affineBlowupAssociatedGradedι (Ideal.span {(Polynomial.X : ℚ[X])}))

/-- Canonical scheme isomorphism `Proj (gr_{(X)}(ℚ[X])) ≅ Spec ℚ`. -/
noncomputable def projectiveNormalConeSpanXRatIsoSpec :
    (Ideal.span {(Polynomial.X : ℚ[X])}).projectiveNormalCone ≅ Spec (.of ℚ) :=
  @asIso _ _ _ _
    (Proj.toSpecCoeff (Ideal.AssociatedGraded.grade (Ideal.span {(Polynomial.X : ℚ[X])})))
    isIso_projectiveNormalConeToSpecQuotient_span_X_rat ≪≫
    Scheme.Spec.mapIso quotSpanXRatEquiv.symm.toCommRingCatIso.op

/-- Compatibility of `projectiveNormalConeSpanXRatIsoSpec` with the projections to
`Spec (.of ℚ[X])`. -/
theorem projectiveNormalConeSpanXRatIsoSpec_hom_specMap :
    projectiveNormalConeSpanXRatIsoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) =
      affineBlowupAssociatedGradedι (Ideal.span {(Polynomial.X : ℚ[X])}) ≫
        Proj.toSpecCoeff (reesAlgebra.grade (Ideal.span {(Polynomial.X : ℚ[X])})) := by
  have := isIso_projectiveNormalConeToSpecQuotient_span_X_rat
  change (asIso (Proj.toSpecCoeff
      (Ideal.AssociatedGraded.grade (Ideal.span {(Polynomial.X : ℚ[X])}))) ≪≫
      Scheme.Spec.mapIso quotSpanXRatEquiv.symm.toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) = _
  rw [Iso.trans_hom, asIso_hom, Category.assoc, Scheme.Spec.mapIso_hom,
    (isPullback_affineBlowupAssociatedGradedι (Ideal.span {(Polynomial.X : ℚ[X])})).w]
  congr 1
  change Spec.map (CommRingCat.ofHom quotSpanXRatEquiv.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p ↦ quotSpanXRatEquiv.injective
    (RingEquiv.apply_symm_apply quotSpanXRatEquiv (Polynomial.eval 0 p))))

/-- The projective normal cone `Proj (gr_{(X)}(ℚ[X]))` is nonempty. -/
theorem nonempty_projectiveNormalConeSpanXRat :
    Nonempty (Ideal.span {(Polynomial.X : ℚ[X])}).projectiveNormalCone :=
  have hspec : Nonempty (Spec (.of ℚ)) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  ⟨projectiveNormalConeSpanXRatIsoSpec.inv hspec.some⟩

/-- The maximal ideal `(X₀, X₁)` of the origin in `ℚ[X₀, X₁]`. -/
noncomputable def mvPolySpanPairRat : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Definitional unfolding of `Ideal.NormalConeWitnesses.mvPolySpanPairRat`. -/
theorem mvPolySpanPairRat_def :
    mvPolySpanPairRat = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := (rfl)

/-- The ideal `(X₀, X₁)` in `ℚ[X₀, X₁]` equals `Ideal.span (Set.range MvPolynomial.X)`. -/
theorem span_pair_rat_eq_span_range_X :
    mvPolySpanPairRat =
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ)) := by
  rw [mvPolySpanPairRat_def]; congr 1; ext p
  exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
    by rintro ⟨i, rfl⟩; fin_cases i; exacts [Or.inl rfl, Or.inr rfl]⟩

private lemma mem_pow_mvPolySpanPairRat_iff (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ mvPolySpanPairRat ^ n ↔ ∀ e : Fin 2 →₀ ℕ, e.degree < n → p.coeff e = 0 := by
  have h : mvPolySpanPairRat = MvPolynomial.idealOfVars (Fin 2) ℚ := span_pair_rat_eq_span_range_X
  rw [h, MvPolynomial.mem_pow_idealOfVars_iff']

/-- The maximal ideal `(X₀, X₁)` in `ℚ[X₀, X₁]` is of linear type. -/
theorem isLinearType_span_pair_rat : mvPolySpanPairRat.IsLinearType := by
  rw [mvPolySpanPairRat_def]
  refine Ideal.isLinearType_span_pair_of_regular
    (mul_right_injective₀ (MvPolynomial.X_ne_zero (0 : Fin 2))) fun q₁ q₂ hq ↦ ?_
  let e := MvPolynomial.finSuccEquiv ℚ 1
  let φ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
    (Polynomial.evalRingHom 0).comp e.toRingHom
  have hker (p : MvPolynomial (Fin 2) ℚ) :
      p ∈ Ideal.span {MvPolynomial.X (0 : Fin 2)} ↔ φ p = 0 := by
    rw [Ideal.mem_span_singleton]
    have hX0 : e (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hdvd : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ p ↔ Polynomial.X ∣ e p :=
      ⟨fun ⟨q, hq⟩ ↦ ⟨e q, by rw [hq, map_mul, hX0]⟩, fun ⟨q, hq⟩ ↦ ⟨e.symm q,
        e.injective (by rw [map_mul, hX0, AlgEquiv.apply_symm_apply]; exact hq)⟩⟩
    rw [hdvd, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; rfl
  have hφ1 : φ (MvPolynomial.X 1) = MvPolynomial.X 0 := by
    change Polynomial.eval 0 (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ 0))) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C]
  induction q₁ using Quotient.inductionOn with | _ p₁ =>
  induction q₂ using Quotient.inductionOn with | _ p₂ =>
  have h0 : MvPolynomial.X (0 : Fin 1) * φ (p₁ - p₂) = 0 := by
    rw [← hφ1, ← map_mul]; exact (hker _).mp (by rw [mul_sub, ← Ideal.Quotient.eq]; exact hq)
  exact Ideal.Quotient.eq.mpr ((hker _).mpr
    ((mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero (0 : Fin 1))))

private noncomputable def reesGradeRat (n : ℕ) : Submodule ℚ (reesAlgebra mvPolySpanPairRat) :=
  (reesAlgebra.grade mvPolySpanPairRat n).restrictScalars ℚ

private instance : SetLike.GradedMonoid reesGradeRat where
  one_mem := SetLike.GradedOne.one_mem (A := reesAlgebra.grade mvPolySpanPairRat)
  mul_mem _ _ _ _ hf hg := SetLike.mul_mem_graded (A := reesAlgebra.grade mvPolySpanPairRat) hf hg

private noncomputable def symLinearToRees : (Fin 2 → ℚ) →ₗ[ℚ] ↥(reesGradeRat 1) :=
  (Pi.basisFun ℚ (Fin 2)).constr ℚ fun i ↦ Subtype.mk (reesAlgebra.monomialDegreeOne
    (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩ :
      MvPolynomial.X i ∈ mvPolySpanPairRat)) (reesAlgebra.monomialDegreeOne_mem_grade _)

private noncomputable def symToReesGraded :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) →+*ᵍ
      reesAlgebra.grade mvPolySpanPairRat where
  __ := (SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees).toRingHom
  map_mem hx := Graded.map_mem (SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees) hx

private noncomputable def symToAssociatedGraded :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) →+*ᵍ
      Ideal.AssociatedGraded.grade mvPolySpanPairRat :=
  (reesAlgebra.gradedToAssociatedGraded mvPolySpanPairRat).comp symToReesGraded

private lemma symToAssociatedGraded_decompose (x : SymmetricAlgebra ℚ (Fin 2 → ℚ)) (n : ℕ) :
    symToAssociatedGraded
        (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) x n) =
      (DirectSum.decompose (Ideal.AssociatedGraded.grade mvPolySpanPairRat)
        (symToAssociatedGraded x) n : mvPolySpanPairRat.AssociatedGraded) :=
  GradedRingHom.map_directSumDecompose _ _ symToAssociatedGraded

private lemma evalOne_symToReesGraded (z : SymmetricAlgebra ℚ (Fin 2 → ℚ)) :
    reesAlgebra.evalOne mvPolySpanPairRat (symToReesGraded z) =
      SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z := by
  let lhs : SymmetricAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    ((reesAlgebra.evalOne mvPolySpanPairRat).restrictScalars ℚ).comp
      (SymmetricAlgebra.lift ((reesGradeRat 1).subtype ∘ₗ symLinearToRees))
  have hlhs : lhs = (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2))).toAlgHom := by
    refine SymmetricAlgebra.algHom_ext ((Pi.basisFun ℚ (Fin 2)).ext fun i ↦ ?_)
    change reesAlgebra.evalOne mvPolySpanPairRat ((SymmetricAlgebra.lift
      ((reesGradeRat 1).subtype ∘ₗ symLinearToRees))
      (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) i))) = _
    rw [← SymmetricAlgebra.gradedLift_apply, SymmetricAlgebra.gradedLift_ι]; simp [symLinearToRees]
  change reesAlgebra.evalOne mvPolySpanPairRat
    ((SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees) z) = _
  rw [SymmetricAlgebra.gradedLift_apply]; exact DFunLike.congr_fun hlhs z

private lemma symToAssociatedGraded_of_mem {n : ℕ} {z : SymmetricAlgebra ℚ (Fin 2 → ℚ)}
    (hz : z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) n) :
    ∃ hmem : SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z ∈ mvPolySpanPairRat ^ n,
      symToAssociatedGraded z = Ideal.AssociatedGraded.mk mvPolySpanPairRat n ⟨_, hmem⟩ := by
  obtain ⟨r, hr, hrf⟩ := reesAlgebra.mem_grade_iff.mp (symToReesGraded.map_mem hz)
  have hreq : r = SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z := by
    have hev : reesAlgebra.evalOne mvPolySpanPairRat (symToReesGraded z) =
        (Polynomial.monomial n r).eval 1 := by
      rw [reesAlgebra.evalOne_apply]; exact congrArg (Polynomial.eval 1) hrf.symm
    rw [evalOne_symToReesGraded, Polynomial.eval_monomial, one_pow, mul_one] at hev; exact hev.symm
  subst hreq; refine ⟨hr, ?_⟩
  have hfeq : symToReesGraded z =
      ⟨Polynomial.monomial n (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z),
        reesAlgebra.monomial_mem.mpr hr⟩ := Subtype.ext hrf.symm
  rw [symToAssociatedGraded, GradedRingHom.comp_apply, reesAlgebra.gradedToAssociatedGraded_apply,
    hfeq, reesAlgebra.toAssociatedGraded_monomial]

private lemma symToAssociatedGraded_bijective : Function.Bijective symToAssociatedGraded := by
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · classical
    have hsub : symToAssociatedGraded (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    rw [← DirectSum.sum_support_decompose 𝒜 (x - y)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    let z : SymmetricAlgebra ℚ (Fin 2 → ℚ) := DirectSum.decompose 𝒜 (x - y) n
    have hzn : symToAssociatedGraded z = 0 := by
      rw [symToAssociatedGraded_decompose, hsub, Ideal.AssociatedGraded.coe_decompose_grade,
        DirectSum.zero_apply, map_zero]
    obtain ⟨hmem, hmk⟩ := symToAssociatedGraded_of_mem (SetLike.coe_mem _)
    have hpow : e z ∈ mvPolySpanPairRat ^ (n + 1) :=
      (Ideal.AssociatedGraded.mk_eq_zero_iff ⟨e z, hmem⟩).mp (hmk.symm.trans hzn)
    have hp_hom : (e z).IsHomogeneous n :=
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℚ (Fin 2 → ℚ)
        (Pi.basisFun ℚ (Fin 2)) n z).mpr (SetLike.coe_mem _)
    refine e.injective ((MvPolynomial.ext _ _ fun d ↦ ?_).trans (map_zero e).symm)
    change (e z).coeff d = 0
    by_cases hne : (e z).coeff d = 0
    · exact hne
    · have hd : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hp_hom hne
      exact (mem_pow_mvPolySpanPairRat_iff (n + 1) (e z)).mp hpow d (by omega)
  · induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ ha hb =>
      obtain ⟨xa, rfl⟩ := ha; obtain ⟨xb, rfl⟩ := hb; exact ⟨xa + xb, map_add _ _ _⟩
    | of n q =>
      induction q using Submodule.Quotient.induction_on with | _ x =>
      let p := MvPolynomial.homogeneousComponent n x.val
      have hz_mem : e.symm p ∈ 𝒜 n := by
        rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℚ (Fin 2 → ℚ)
          (Pi.basisFun ℚ (Fin 2)) n (e.symm p)]
        simpa only [e, AlgEquiv.apply_symm_apply] using
          MvPolynomial.homogeneousComponent_isHomogeneous n x.val
      obtain ⟨_, hmk⟩ := symToAssociatedGraded_of_mem hz_mem
      have hp_sub : p - x.val ∈ mvPolySpanPairRat ^ (n + 1) := by
        rw [mem_pow_mvPolySpanPairRat_iff]; intro d hd
        rw [AddMonoidAlgebra.coeff_sub, _root_.sub_apply, MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hdn
        · exact sub_self _
        · rw [(mem_pow_mvPolySpanPairRat_iff n x.val).mp x.property d (by omega), sub_zero]
      refine ⟨e.symm p, ?_⟩
      rw [hmk, ← Ideal.AssociatedGraded.mk_apply]
      refine (Ideal.AssociatedGraded.mk_eq_mk_iff _ x).mpr ?_
      have heeq : SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) (e.symm p) = p :=
        e.apply_symm_apply p
      simpa only [heeq] using hp_sub

private noncomputable def associatedGradedToSym :
    Ideal.AssociatedGraded.grade mvPolySpanPairRat →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) :=
  let eqv := Equiv.ofBijective symToAssociatedGraded symToAssociatedGraded_bijective
  let hinj := symToAssociatedGraded_bijective.injective
  have hinv : ∀ w, symToAssociatedGraded (eqv.symm w) = w := eqv.apply_symm_apply
  { toFun := eqv.symm
    map_one' := hinj (by rw [hinv, map_one]), map_zero' := hinj (by rw [hinv, map_zero])
    map_add' a b := hinj (by rw [hinv, map_add, hinv, hinv])
    map_mul' a b := hinj (by rw [hinv, map_mul, hinv, hinv])
    map_mem {n w} hw := by
      let z := eqv.symm w
      have hz : symToAssociatedGraded
          (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) z n) =
            symToAssociatedGraded z := by
        rw [symToAssociatedGraded_decompose, hinv w,
          DirectSum.decompose_of_mem_same (Ideal.AssociatedGraded.grade mvPolySpanPairRat) hw]
      change z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) n
      rw [← hinj hz]; exact SetLike.coe_mem _ }

private lemma symToGr_rightInv :
    Function.RightInverse associatedGradedToSym symToAssociatedGraded :=
  (Equiv.ofBijective symToAssociatedGraded symToAssociatedGraded_bijective).apply_symm_apply

private lemma symToGr_leftInv :
    Function.LeftInverse associatedGradedToSym symToAssociatedGraded :=
  (Equiv.ofBijective symToAssociatedGraded symToAssociatedGraded_bijective).symm_apply_apply

/-- Canonical scheme isomorphism `Proj (gr_{(X₀, X₁)}(ℚ[X₀, X₁])) ≅ ℙ¹_ℚ`. -/
noncomputable def projectiveNormalConeSpanPairRatIsoProjectiveLine :
    mvPolySpanPairRat.projectiveNormalCone ≅ projectiveLine ℚ :=
  Proj.mapIso symToAssociatedGraded associatedGradedToSym symToGr_rightInv symToGr_leftInv

/-- Compatibility of `projectiveNormalConeSpanPairRatIsoProjectiveLine` with the
projections to `Spec (.of ℚ)`. -/
theorem projectiveNormalConeSpanPairRatIsoProjectiveLine_hom_toSpecCoeff :
    projectiveNormalConeSpanPairRatIsoProjectiveLine.hom ≫
        Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) =
      Proj.toSpecCoeff (Ideal.AssociatedGraded.grade mvPolySpanPairRat) ≫
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk mvPolySpanPairRat).comp
            (MvPolynomial.C (σ := Fin 2) (R := ℚ)))) := by
  change (Proj.mapIso symToAssociatedGraded associatedGradedToSym
      symToGr_rightInv symToGr_leftInv).hom ≫
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) =
    Proj.toSpecCoeff (Ideal.AssociatedGraded.grade mvPolySpanPairRat) ≫ _
  rw [Proj.mapIso_hom, Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc,
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  refine congrArg _ (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun q ↦ Subtype.ext ?_)))
  change symToAssociatedGraded (algebraMap ℚ _ q) =
      algebraMap (MvPolynomial (Fin 2) ℚ ⧸ mvPolySpanPairRat) mvPolySpanPairRat.AssociatedGraded
        (Ideal.Quotient.mk mvPolySpanPairRat (MvPolynomial.C q))
  rw [symToAssociatedGraded, GradedRingHom.comp_apply, reesAlgebra.gradedToAssociatedGraded_apply]
  change reesAlgebra.toAssociatedGraded mvPolySpanPairRat
    ((SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees) (algebraMap ℚ _ q)) = _
  rw [SymmetricAlgebra.gradedLift_apply, AlgHom.commutes]
  have hrees : algebraMap ℚ (reesAlgebra mvPolySpanPairRat) q =
      algebraMap (MvPolynomial (Fin 2) ℚ) (reesAlgebra mvPolySpanPairRat) (MvPolynomial.C q) := rfl
  rw [hrees, AlgHom.commutes, Ideal.AssociatedGraded.algebraMap_quotient_mk]

/-- The projective normal cone `Proj (gr_{(X₀, X₁)}(ℚ[X₀, X₁]))` is nontrivial. -/
scoped instance instNontrivialProjectiveNormalConeSpanPairRat :
    Nontrivial mvPolySpanPairRat.projectiveNormalCone := by
  let e := projectiveNormalConeSpanPairRatIsoProjectiveLine
  have hq0 : Nonempty (Spec (.of ℚ[X])) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ[X]))
  refine ⟨⟨e.inv (projectiveLine.polynomialChartι ℚ 0 hq0.some), e.inv (projectiveLine.infinity ℚ),
    fun h ↦ projectiveLine.infinity_notMem_range_polynomialChartι ℚ ⟨hq0.some, ?_⟩⟩⟩
  have hcancel (y : projectiveLine ℚ) : e.hom (e.inv y) = y := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  simpa only [hcancel] using congrArg e.hom h

private lemma iSup_basicOpen_reesAlgebra_span_pair_eq_top :
    (⨆ i : Fin 2, Proj.basicOpen (reesAlgebra.grade mvPolySpanPairRat)
      (reesAlgebra.monomialDegreeOne
        (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩ :
          MvPolynomial.X i ∈ mvPolySpanPairRat))) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _
    (reesAlgebra.irrelevant_eq_span_monomialDegreeOne span_pair_rat_eq_span_range_X.symm).le

/-- The twisting sheaf `𝒪(1)` on `Proj (reesAlgebra.grade (X₀, X₁))` is invertible. -/
theorem isInvertible_twistingOne_span_pair_rat :
    SheafOfModules.isInvertible (Proj (reesAlgebra.grade mvPolySpanPairRat))
      (Proj.twistingSheaf (reesAlgebra.grade mvPolySpanPairRat) 1) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun i : Fin 2 ↦ reesAlgebra.monomialDegreeOne
      (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩))
    (fun _ ↦ reesAlgebra.monomialDegreeOne_mem_grade _)
    iSup_basicOpen_reesAlgebra_span_pair_eq_top 1

/-- `[𝒪(1)]` is nontrivial in `Pic (Proj (reesAlgebra.grade (X₀, X₁)))`. -/
theorem lineBundleClass_twistingOne_span_pair_ne_one :
    LineBundleClass.mk
      ⟨Proj.twistingSheaf (reesAlgebra.grade mvPolySpanPairRat) 1,
        isInvertible_twistingOne_span_pair_rat⟩ ≠ 1 := by
  intro h1
  let γ : reesAlgebra.grade mvPolySpanPairRat →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) :=
    associatedGradedToSym.comp (reesAlgebra.gradedToAssociatedGraded mvPolySpanPairRat)
  have hγ_irr : HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade mvPolySpanPairRat)).map γ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective γ fun z ↦
      ⟨symToReesGraded z, symToGr_leftInv z⟩
  let ιP : projectiveLine ℚ ⟶ Proj (reesAlgebra.grade mvPolySpanPairRat) := Proj.map γ hγ_irr
  let L_P1 : InvertibleSheaf (projectiveLine ℚ) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
      inferInstance⟩
  have hiso : ((InvertibleSheaf.pullback ιP).obj
      ⟨Proj.twistingSheaf (reesAlgebra.grade mvPolySpanPairRat) 1,
        isInvertible_twistingOne_span_pair_rat⟩).obj ≅ L_P1.obj :=
    Proj.pullbackTwistingSheafIso γ hγ_irr
      (fun i : Fin 2 ↦ reesAlgebra.monomialDegreeOne
        (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩))
      (fun _ ↦ reesAlgebra.monomialDegreeOne_mem_grade _)
      iSup_basicOpen_reesAlgebra_span_pair_eq_top 1
  have hLP1_one : LineBundleClass.mk L_P1 = 1 := by
    rw [← LineBundleClass.pullback_one ιP, ← h1, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨hiso.symm⟩
  have hdeg0 : LineBundleClass.eulerDegree ℚ (LineBundleClass.mk L_P1) = 0 := by
    rw [hLP1_one, LineBundleClass.eulerDegree_one]
  have hdeg1 : LineBundleClass.eulerDegree ℚ (LineBundleClass.mk L_P1) = 1 := by
    rw [LineBundleClass.eulerDegree_mk]; exact projectiveLine.eulerDegree_twistingSheaf ℚ 1
  omega

end Ideal.NormalConeWitnesses
