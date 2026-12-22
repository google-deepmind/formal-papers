module

public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts

import PaperLib.AlgebraicGeometry.Blowup.UniversalProperty
import PaperLib.AlgebraicGeometry.IdealSheaf.FiniteType
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# The Origin Blowup of Affine Space: Radial Projection, Incidence, and Charts

For an arbitrary commutative ring `R` and `n : ℕ`, this module constructs the scheme-theoretic
blowup `originBlowup R n = Proj (reesAlgebra.grade (originIdeal R n))` of relative affine space
`𝔸^{n+1}_R = Spec (MvPolynomial (Fin (n + 1)) R)` along the origin ideal
`originIdeal R n = (X₀, …, Xₙ)`, together with its projective/proper structural morphism to
`𝔸^{n+1}_R`, its everywhere-defined radial projection to
`ℙⁿ_R = Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)`, its incidence closed immersion
into `𝔸^{n+1}_R ×_{Spec R} ℙⁿ_R`, and its explicit polynomial coordinate charts over `Spec R`.

## Main declarations

* `AlgebraicGeometry.originIdeal`, `AlgebraicGeometry.quotientOriginIdealAlgEquiv`: origin ideal
  `(X₀, …, Xₙ) = ker(constantCoeff)` and `(MvPolynomial (Fin (n + 1)) R ⧸ originIdeal R n) ≃ₐ[R] R`.
* `AlgebraicGeometry.originBlowup`, `AlgebraicGeometry.originBlowupToAffineSpace`,
  `AlgebraicGeometry.originBlowupToSpec`, `AlgebraicGeometry.originBlowupRadialHom`,
  `AlgebraicGeometry.originBlowupToProjSpace`: relative origin blowup `Bl₀(𝔸^{n+1}_R)`, its
  projective/proper projection, and radial projection to `ℙⁿ_R`.
* `AlgebraicGeometry.originBlowupIncidenceHom`,
  `AlgebraicGeometry.instIsClosedImmersionOriginBlowupIncidenceHom`: paired incidence closed
  immersion `Bl₀(𝔸^{n+1}_R) ↪ 𝔸^{n+1}_R ×_{Spec R} ℙⁿ_R`.
* `AlgebraicGeometry.originBlowupChartAlgEquiv`, `AlgebraicGeometry.originBlowupChartIso`,
  `AlgebraicGeometry.originBlowupChartι`, `AlgebraicGeometry.originBlowupChartι_toAffineSpace`,
  `AlgebraicGeometry.originBlowupChartι_toSpec`,
  `AlgebraicGeometry.iSup_opensRange_originBlowupChartι`: polynomial coordinate chart isomorphism
  and open-immersion cover over `Spec R`.

## References

* Yoshinori Watanabe, *Log canonical threshold of du Val singularities*, arXiv:2312.16187 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization Polynomial
open TauCeti.AlgebraicGeometry TauCeti.Localization
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

private lemma mvPolynomial_X_mem_nonZeroDivisors {σ R : Type*} [CommRing R] (i : σ) :
    MvPolynomial.X i ∈ nonZeroDivisors (MvPolynomial σ R) :=
  isRegular_iff_mem_nonZeroDivisors.mp isRegular_one.monomial

/-! ### Section 1: Relative Origin Blowup of `𝔸^{n+1}_R` and Radial Projection to `ℙⁿ_R` -/

section OriginBlowupAndProjection

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The origin ideal `(X₀, …, Xₙ)` of `MvPolynomial (Fin (n + 1)) R`, cutting out the zero section
`Spec R ↪ 𝔸^{n+1}_R`. -/
noncomputable def originIdeal : Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.span (Set.range MvPolynomial.X)

/-- Definitional unfolding of `originIdeal`. -/
theorem originIdeal_def : originIdeal R n = Ideal.span (Set.range MvPolynomial.X) := rfl

private lemma originIdeal_eq_idealOfVars :
    originIdeal R n = MvPolynomial.idealOfVars (Fin (n + 1)) R := rfl

/-- Every coordinate variable `X i` belongs to `originIdeal R n`. -/
theorem X_mem_originIdeal (i : Fin (n + 1)) : MvPolynomial.X i ∈ originIdeal R n :=
  Ideal.subset_span ⟨i, rfl⟩

/-- A polynomial belongs to `originIdeal R n` if and only if its constant coefficient vanishes. -/
@[simp]
theorem mem_originIdeal_iff {f : MvPolynomial (Fin (n + 1)) R} :
    f ∈ originIdeal R n ↔ MvPolynomial.constantCoeff f = 0 := by
  rw [originIdeal_def, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image,
    MvPolynomial.constantCoeff_eq]
  refine ⟨fun h ↦ Classical.byContradiction fun h0 ↦ ?_, fun h0 m hm ↦ ?_⟩
  · obtain ⟨i, -, hi⟩ := h 0 (MvPolynomial.mem_support_iff.mpr h0)
    exact hi rfl
  · by_contra! hm0
    have hm_zero : m = 0 := Finsupp.ext fun i ↦ hm0 i (Set.mem_univ i)
    exact MvPolynomial.mem_support_iff.mp hm (hm_zero ▸ h0)

/-- The origin ideal `(X₀, …, Xₙ)` equals the kernel of `MvPolynomial.constantCoeff`. -/
theorem originIdeal_eq_ker_constantCoeff :
    originIdeal R n =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (n + 1)) R →+* R) :=
  Ideal.ext fun _ ↦ mem_originIdeal_iff R n

/-- Canonical `R`-algebra isomorphism `(R[X₀, …, Xₙ] ⧸ originIdeal R n) ≃ₐ[R] R` induced by
`MvPolynomial.constantCoeff`. -/
@[no_expose] noncomputable def quotientOriginIdealAlgEquiv :
    (MvPolynomial (Fin (n + 1)) R ⧸ originIdeal R n) ≃ₐ[R] R :=
  let c : MvPolynomial (Fin (n + 1)) R →ₐ[R] R :=
    { __ := MvPolynomial.constantCoeff, commutes' := MvPolynomial.constantCoeff_C (Fin (n + 1)) }
  (Ideal.quotientEquivAlgOfEq R (originIdeal_eq_ker_constantCoeff R n)).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := c)
      (g := Algebra.ofId R (MvPolynomial (Fin (n + 1)) R))
      (MvPolynomial.constantCoeff_C (Fin (n + 1))))

/-- Evaluating `quotientOriginIdealAlgEquiv` on a quotient class extracts the constant
coefficient. -/
@[simp]
theorem quotientOriginIdealAlgEquiv_mk (f : MvPolynomial (Fin (n + 1)) R) :
    quotientOriginIdealAlgEquiv R n (Ideal.Quotient.mk (originIdeal R n) f) =
      MvPolynomial.constantCoeff f := by rfl

/-- Definitional characterization of `quotientOriginIdealAlgEquiv` as the quotient lift of
`MvPolynomial.constantCoeff`. -/
theorem quotientOriginIdealAlgEquiv_def (q : MvPolynomial (Fin (n + 1)) R ⧸ originIdeal R n) :
    quotientOriginIdealAlgEquiv R n q =
      Ideal.Quotient.lift (originIdeal R n) MvPolynomial.constantCoeff
        (fun _ hf ↦ (mem_originIdeal_iff R n).mp hf) q := by
  induction q using Quotient.inductionOn with | _ f => exact quotientOriginIdealAlgEquiv_mk R n f

/-- The inverse of `quotientOriginIdealAlgEquiv` sends a scalar to the class of its constant
polynomial. -/
@[simp]
theorem quotientOriginIdealAlgEquiv_symm_apply (r : R) :
    (quotientOriginIdealAlgEquiv R n).symm r =
      Ideal.Quotient.mk (originIdeal R n) (MvPolynomial.C r) :=
  (quotientOriginIdealAlgEquiv R n).injective <| by
    rw [AlgEquiv.apply_symm_apply, quotientOriginIdealAlgEquiv_mk,
      MvPolynomial.constantCoeff_C (Fin (n + 1))]

/-- The origin ideal `(X₀, …, Xₙ)` in `MvPolynomial (Fin (n + 1)) R` is finitely generated. -/
theorem originIdeal_fg : (originIdeal R n).FG := MvPolynomial.fg_idealOfVars (Fin (n + 1)) R

/-- The scheme-theoretic blowup `Bl₀(𝔸^{n+1}_R) = Proj (reesAlgebra.grade (originIdeal R n))` of
relative affine `(n + 1)`-space at the origin section. -/
noncomputable def originBlowup : Scheme.{u} := Proj (reesAlgebra.grade (originIdeal R n))

/-- Definitional unfolding of `originBlowup`. -/
theorem originBlowup_def : originBlowup R n = Proj (reesAlgebra.grade (originIdeal R n)) := rfl

/-- The blowup structural morphism `π : Bl₀(𝔸^{n+1}_R) ⟶ 𝔸^{n+1}_R` to relative affine space. -/
noncomputable def originBlowupToAffineSpace :
    originBlowup R n ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) R)) :=
  Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R n))

/-- Definitional unfolding of `originBlowupToAffineSpace`. -/
theorem originBlowupToAffineSpace_def :
    originBlowupToAffineSpace R n = Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R n)) := rfl

/-- The structural morphism `Bl₀(𝔸^{n+1}_R) ⟶ Spec R` to the base ring spectrum. -/
noncomputable def originBlowupToSpec : originBlowup R n ⟶ Spec (.of R) :=
  originBlowupToAffineSpace R n ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R)))

/-- Definitional unfolding of `originBlowupToSpec`. -/
theorem originBlowupToSpec_def :
    originBlowupToSpec R n =
      originBlowupToAffineSpace R n ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R))) := rfl

/-- Compatibility of `originBlowupToAffineSpace` with `originBlowupToSpec`. -/
@[reassoc]
theorem originBlowupToAffineSpace_toSpec :
    originBlowupToAffineSpace R n ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R))) =
      originBlowupToSpec R n := rfl

/-- The origin blowup morphism `originBlowupToAffineSpace R n` is projective. -/
@[instance]
theorem isProjective_originBlowupToAffineSpace : IsProjective (originBlowupToAffineSpace R n) := by
  let I := Scheme.IdealSheafData.ofIdealTop
    ((originIdeal R n).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) R))).inv.hom)
  have : I.sheaf.IsFiniteType :=
    Scheme.IdealSheafData.isFiniteType_sheaf_ofIdealTop_of_fg ((originIdeal_fg R n).map _)
  change IsProjective (Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R n)))
  exact IsBlowupAlong.isProjective I (Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R n)))

/-- The origin blowup morphism `originBlowupToAffineSpace R n` is proper. -/
@[instance]
theorem isProper_originBlowupToAffineSpace : IsProper (originBlowupToAffineSpace R n) :=
  inferInstance

private noncomputable def radialEvalAlgHom :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] reesAlgebra (originIdeal R n) :=
  MvPolynomial.aeval fun i ↦ reesAlgebra.monomialDegreeOne (X_mem_originIdeal R n i)

private lemma coe_radialEvalAlgHom_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : p.IsHomogeneous d) :
    (radialEvalAlgHom R n p : (MvPolynomial (Fin (n + 1)) R)[X]) = Polynomial.monomial d p := by
  let valR := (reesAlgebra (originIdeal R n)).val.restrictScalars R
  let tgt : MvPolynomial (Fin (n + 1)) R →ₐ[R] (MvPolynomial (Fin (n + 1)) R)[X] :=
    MvPolynomial.aeval fun i ↦ Polynomial.X * Polynomial.C (MvPolynomial.X i)
  have heq : valR.comp (radialEvalAlgHom R n) = tgt := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, radialEvalAlgHom, MvPolynomial.aeval_X,
      show tgt (MvPolynomial.X i) = Polynomial.X * Polynomial.C (MvPolynomial.X i) from
        MvPolynomial.aeval_X _ i]
    change (reesAlgebra.monomialDegreeOne (X_mem_originIdeal R n i) :
      (MvPolynomial (Fin (n + 1)) R)[X]) = _
    rw [reesAlgebra.coe_monomialDegreeOne, ← Polynomial.C_mul_X_eq_monomial, Polynomial.X_mul_C]
  have hval : valR.comp (radialEvalAlgHom R n) p =
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap R (MvPolynomial (Fin (n + 1)) R)))
        (fun i ↦ Polynomial.X * (Polynomial.C ∘ MvPolynomial.X) i) p := by
    rw [heq]; change MvPolynomial.eval₂ (algebraMap R (MvPolynomial (Fin (n + 1)) R)[X]) _ p = _
    rw [IsScalarTower.algebraMap_eq R (MvPolynomial (Fin (n + 1)) R)
      (MvPolynomial (Fin (n + 1)) R)[X], ← Polynomial.algebraMap_eq]; rfl
  change valR.comp (radialEvalAlgHom R n) p = _
  rw [hval, hp.eval₂_const_mul, ← MvPolynomial.eval₂_comp_left Polynomial.C,
    show MvPolynomial.eval₂ (algebraMap R _) MvPolynomial.X p = p by simp, mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma mem_pow_originIdeal_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : p.IsHomogeneous d) : p ∈ originIdeal R n ^ d := by
  rw [originIdeal_eq_idealOfVars, MvPolynomial.mem_pow_idealOfVars_iff]
  intro s hs; rw [Finsupp.degree_eq_weight_one]; exact (hp (MvPolynomial.mem_support_iff.mp hs)).ge

/-- The graded ring homomorphism `R[X₀, …, Xₙ] →+*ᵍ reesAlgebra (originIdeal R n)` sending each
coordinate variable `X i` to the degree-`1` generator `X i · t`. -/
@[no_expose] noncomputable def originBlowupRadialHom :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      reesAlgebra.grade (originIdeal R n) where
  __ := (radialEvalAlgHom R n).toRingHom
  map_mem {d p} hp := by
    have hp' : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp hp
    exact reesAlgebra.mem_grade_iff.mpr ⟨p, mem_pow_originIdeal_of_isHomogeneous R n hp',
      (coe_radialEvalAlgHom_of_isHomogeneous R n hp').symm⟩

/-- `originBlowupRadialHom R n` sends each coordinate variable `X i` to `X i · t`. -/
@[simp]
theorem originBlowupRadialHom_X (i : Fin (n + 1)) :
    originBlowupRadialHom R n (MvPolynomial.X i) =
      reesAlgebra.monomialDegreeOne (X_mem_originIdeal R n i) :=
  MvPolynomial.aeval_X _ i

/-- On a homogeneous polynomial `p` of degree `d`, `originBlowupRadialHom R n p` has underlying
polynomial `Polynomial.monomial d p`. -/
theorem coe_originBlowupRadialHom_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : p.IsHomogeneous d) :
    (originBlowupRadialHom R n p : (MvPolynomial (Fin (n + 1)) R)[X]) = Polynomial.monomial d p :=
  coe_radialEvalAlgHom_of_isHomogeneous R n hp

private lemma originBlowupRadialHom_algebraMap (r : R) :
    originBlowupRadialHom R n (algebraMap R (MvPolynomial (Fin (n + 1)) R) r) =
      algebraMap R (reesAlgebra (originIdeal R n)) r := (radialEvalAlgHom R n).commutes r

/-- The irrelevant ideal of `reesAlgebra (originIdeal R n)` lies inside the image of the
irrelevant ideal of `R[X₀, …, Xₙ]` under `originBlowupRadialHom R n`. -/
theorem irrelevant_le_map_originBlowupRadialHom :
    HomogeneousIdeal.irrelevant (reesAlgebra.grade (originIdeal R n)) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).map
        (originBlowupRadialHom R n) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map,
    reesAlgebra.irrelevant_eq_span_monomialDegreeOne (originIdeal_def R n).symm, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hX : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∈
      HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R i))
  have hmem := Ideal.mem_map_of_mem (originBlowupRadialHom R n).toRingHom hX
  rw [show (originBlowupRadialHom R n).toRingHom (MvPolynomial.X i) =
      reesAlgebra.monomialDegreeOne (X_mem_originIdeal R n i) from
    originBlowupRadialHom_X R n i] at hmem
  exact hmem

/-- The everywhere-defined radial projection
`originBlowup R n ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)` resolving the
indeterminacy of `[X₀ : … : Xₙ]` at the origin. -/
@[no_expose] noncomputable def originBlowupToProjSpace :
    originBlowup R n ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  Proj.map (originBlowupRadialHom R n) (irrelevant_le_map_originBlowupRadialHom R n)

/-- Definitional unfolding of `originBlowupToProjSpace`. -/
theorem originBlowupToProjSpace_def :
    originBlowupToProjSpace R n =
      Proj.map (originBlowupRadialHom R n) (irrelevant_le_map_originBlowupRadialHom R n) := by rfl

/-- The radial projection `originBlowupToProjSpace R n` commutes with the structural morphisms to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem originBlowupToProjSpace_toSpecCoeff :
    originBlowupToProjSpace R n ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) =
      originBlowupToSpec R n := by
  have hphi : (originBlowupRadialHom R n).gradedZeroRingHom.comp
        (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)) =
      (algebraMap (MvPolynomial (Fin (n + 1)) R) (reesAlgebra.grade (originIdeal R n) 0)).comp
        (algebraMap R (MvPolynomial (Fin (n + 1)) R)) :=
    RingHom.ext fun r ↦ Subtype.ext <|
      (originBlowupRadialHom_algebraMap R n r).trans
        (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin (n + 1)) R) _ r)
  change Proj.map (originBlowupRadialHom R n) _ ≫ Proj.toSpecCoeff _ =
    Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R n)) ≫ Spec.map _
  rw [Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, Proj.toSpecCoeff_def, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hphi]

end OriginBlowupAndProjection

/-! ### Section 2: Incidence Closed Immersion and Polynomial Coordinate Charts -/

section IncidenceAndCharts

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The paired incidence morphism
`Bl₀(𝔸^{n+1}_R) ⟶ 𝔸^{n+1}_R ×_{Spec R} ℙⁿ_R` combining the blowup projection
`originBlowupToAffineSpace` and the radial projection `originBlowupToProjSpace`. -/
@[no_expose] noncomputable def originBlowupIncidenceHom :
    originBlowup R n ⟶
      pullback
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R))))
        (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :=
  pullback.lift (originBlowupToAffineSpace R n) (originBlowupToProjSpace R n)
    (originBlowupToProjSpace_toSpecCoeff R n).symm

/-- Definitional unfolding of `originBlowupIncidenceHom`. -/
theorem originBlowupIncidenceHom_def :
    originBlowupIncidenceHom R n =
      pullback.lift (originBlowupToAffineSpace R n) (originBlowupToProjSpace R n)
        (originBlowupToProjSpace_toSpecCoeff R n).symm := by rfl

/-- The first projection of `originBlowupIncidenceHom` is `originBlowupToAffineSpace`. -/
@[reassoc (attr := simp)]
theorem originBlowupIncidenceHom_fst :
    originBlowupIncidenceHom R n ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R))))
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) =
      originBlowupToAffineSpace R n := pullback.lift_fst _ _ _

/-- The second projection of `originBlowupIncidenceHom` is `originBlowupToProjSpace`. -/
@[reassoc (attr := simp)]
theorem originBlowupIncidenceHom_snd :
    originBlowupIncidenceHom R n ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R))))
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) =
      originBlowupToProjSpace R n := pullback.lift_snd _ _ _

private lemma surjective_baseChangeLift_radial :
    Function.Surjective
      (TauCeti.GradedAlgebra.baseChangeLift
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (originBlowupRadialHom R n) (originBlowupRadialHom_algebraMap R n)) := by
  let P := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let L := TauCeti.GradedAlgebra.baseChangeLift P (originBlowupRadialHom R n)
    (originBlowupRadialHom_algebraMap R n)
  have hdeg (d : ℕ) (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ originIdeal R n ^ d) :
      (⟨Polynomial.monomial d f, reesAlgebra.monomial_mem.mpr hf⟩ :
        reesAlgebra (originIdeal R n)) ∈ Set.range L := by
    rw [originIdeal_eq_idealOfVars, MvPolynomial.pow_idealOfVars_eq_span] at hf
    have hmem (g : MvPolynomial (Fin (n + 1)) R)
        (hg : g ∈ Ideal.span
          ((fun s ↦ MvPolynomial.monomial s (1 : R)) '' (Finsupp.degree ⁻¹' {d}))) :
        ∃ u, (L u : (MvPolynomial (Fin (n + 1)) R)[X]) = Polynomial.monomial d g := by
      induction hg using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨s, hs, rfl⟩ := hx
        refine ⟨1 ⊗ₜ[R] MvPolynomial.monomial s 1, ?_⟩
        rw [TauCeti.GradedAlgebra.baseChangeLift_tmul, one_smul]
        exact coe_originBlowupRadialHom_of_isHomogeneous R n
          (MvPolynomial.isHomogeneous_monomial 1 hs)
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
        exact ⟨u + v, by rw [map_add, Subalgebra.coe_add, hu, hv, map_add]⟩
      | smul a x _ hx =>
        obtain ⟨u, hu⟩ := hx
        refine ⟨(a ⊗ₜ[R] 1) * u, ?_⟩
        have ha : L (a ⊗ₜ[R] 1) = algebraMap _ (reesAlgebra (originIdeal R n)) a := by
          rw [TauCeti.GradedAlgebra.baseChangeLift_tmul, map_one, Algebra.smul_def, mul_one]
        rw [map_mul, ha, Subalgebra.coe_mul, hu, Subalgebra.coe_algebraMap,
          Polynomial.algebraMap_eq, smul_eq_mul, Polynomial.C_mul_monomial]
    obtain ⟨u, hu⟩ := hmem f hf; exact ⟨u, Subtype.ext hu⟩
  intro y; classical
  rw [← DirectSum.sum_support_decompose (reesAlgebra.grade (originIdeal R n)) y]
  have hsum (d : ℕ) : (DirectSum.decompose (reesAlgebra.grade (originIdeal R n)) y d :
      reesAlgebra (originIdeal R n)) ∈ Set.range L := by
    obtain ⟨c, hc, hmon⟩ := reesAlgebra.mem_grade_iff.mp
      (DirectSum.decompose (reesAlgebra.grade (originIdeal R n)) y d).property
    obtain ⟨z, hz⟩ := hdeg d c hc; exact ⟨z, hz.trans (Subtype.ext hmon)⟩
  choose z hz using hsum
  exact ⟨∑ d ∈ (DirectSum.decompose (reesAlgebra.grade (originIdeal R n)) y).support, z d,
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun d _ ↦ hz d)⟩

/-- **Incidence closed immersion of the origin blowup**: the paired morphism
`Bl₀(𝔸^{n+1}_R) ⟶ 𝔸^{n+1}_R ×_{Spec R} ℙⁿ_R` is a closed immersion over any commutative ring `R`. -/
instance instIsClosedImmersionOriginBlowupIncidenceHom :
    IsClosedImmersion (originBlowupIncidenceHom R n) := by
  let P := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R; let A := MvPolynomial (Fin (n + 1)) R
  let L := TauCeti.GradedAlgebra.baseChangeLift P (originBlowupRadialHom R n)
    (originBlowupRadialHom_algebraMap R n)
  let f₁ := Proj.map L
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (surjective_baseChangeLift_radial R n))
  let f₂ := (Proj.baseChangeIso P A).hom
  let f₃ := (pullbackSymmetry (Proj.toSpecCoeff P)
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))).hom
  have heq : originBlowupIncidenceHom R n = f₁ ≫ f₂ ≫ f₃ := by
    apply pullback.hom_ext
    · rw [originBlowupIncidenceHom_fst]
      change Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R n)) = (f₁ ≫ f₂ ≫ f₃) ≫ _
      rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst, Proj.baseChangeIso_hom_snd]
      symm; refine Proj.map_toSpecCoeff _ L _ fun a ↦ Subtype.ext ?_
      change L (algebraMap A (A ⊗[R] A) a) = algebraMap A (reesAlgebra (originIdeal R n)) a
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        TauCeti.GradedAlgebra.baseChangeLift_tmul, map_one, Algebra.smul_def, mul_one]
    · rw [originBlowupIncidenceHom_snd]
      change Proj.map (originBlowupRadialHom R n) _ = (f₁ ≫ f₂ ≫ f₃) ≫ _
      rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd, Proj.baseChangeIso_hom_fst,
        Proj.baseChangeProjection_def, ← Proj.map_comp]
      exact (Proj.map_congr (TauCeti.GradedAlgebra.baseChangeLift_comp_baseChangeMap P
        (originBlowupRadialHom R n) (originBlowupRadialHom_algebraMap R n)) _ _).symm
  have : IsClosedImmersion f₁ := Proj.isClosedImmersion_map _ _
    (surjective_baseChangeLift_radial R n)
  have : IsClosedImmersion (f₂ ≫ f₃) := IsClosedImmersion.comp f₂ f₃
  rw [heq]; exact IsClosedImmersion.comp f₁ (f₂ ≫ f₃)

/-! #### Explicit polynomial coordinate charts -/

private noncomputable def originBlowupForwardGen (i k : Fin (n + 1)) :
    (originIdeal R n).affineBlowup (MvPolynomial.X (R := R) i)
      (Localization.Away (MvPolynomial.X (R := R) i)) :=
  if k = i then algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X i)
  else ⟨divBy (MvPolynomial.X k) (MvPolynomial.X i),
    Ideal.divBy_mem_affineBlowup (X_mem_originIdeal R n k)⟩

private noncomputable def originBlowupBaseSubst (i k : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R :=
  if k = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X k

private lemma originBlowup_fwd_comp_subst (i : Fin (n + 1)) :
    (MvPolynomial.aeval (originBlowupForwardGen R n i)).comp
        (MvPolynomial.aeval (originBlowupBaseSubst R n i)) =
      IsScalarTower.toAlgHom R (MvPolynomial (Fin (n + 1)) R)
        ((originIdeal R n).affineBlowup (MvPolynomial.X (R := R) i)
          (Localization.Away (MvPolynomial.X (R := R) i))) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.toAlgHom_apply]
  dsimp only [originBlowupBaseSubst]
  split_ifs with hki
  · subst hki; simp [originBlowupForwardGen]
  · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [originBlowupForwardGen, ↓reduceIte, hki]; ext; exact algebraMap_mul_divBy _ _

private lemma originBlowupChartAlgEquiv_bijective (i : Fin (n + 1)) :
    Function.Bijective (MvPolynomial.aeval (originBlowupForwardGen R n i) :
      MvPolynomial (Fin (n + 1)) R →ₐ[R]
        (originIdeal R n).affineBlowup (MvPolynomial.X (R := R) i)
          (Localization.Away (MvPolynomial.X (R := R) i))) := by
  set A := MvPolynomial (Fin (n + 1)) R; set x₀ : A := MvPolynomial.X i
  let S := Localization.Away x₀; let B := (originIdeal R n).affineBlowup x₀ S
  let fwd : A →ₐ[R] B := MvPolynomial.aeval (originBlowupForwardGen R n i)
  let ψ : A →ₐ[R] A := MvPolynomial.aeval (originBlowupBaseSubst R n i)
  have hx₀ψ : ψ x₀ = x₀ := by
    change MvPolynomial.aeval (originBlowupBaseSubst R n i) (MvPolynomial.X i) = x₀
    simp [originBlowupBaseSubst, x₀]
  let φ : A →+* S := (algebraMap A S).comp ψ.toRingHom
  have hu : IsUnit (φ x₀) := by
    change IsUnit (algebraMap A S (ψ x₀)); rw [hx₀ψ]; exact IsLocalization.Away.algebraMap_isUnit x₀
  let liftS : S →+* S := IsLocalization.Away.lift x₀ hu
  have hcomp_id : liftS.comp ((B.val.restrictScalars R).comp fwd).toRingHom = algebraMap A S := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun k ↦ ?_
    · change liftS (((B.val.restrictScalars R).comp fwd) (algebraMap R A c)) =
        algebraMap A S (algebraMap R A c)
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R A S, IsLocalization.Away.lift_eq]
      exact congrArg (algebraMap A S) (ψ.commutes c)
    · change liftS (fwd (MvPolynomial.X k) : S) = algebraMap A S (MvPolynomial.X k)
      rw [show fwd (.X k) = originBlowupForwardGen R n i k from MvPolynomial.aeval_X _ k]
      dsimp only [originBlowupForwardGen]; split_ifs with hki
      · subst hki; change liftS (algebraMap A S x₀) = algebraMap A S x₀
        rw [IsLocalization.Away.lift_eq]; exact congrArg (algebraMap A S) hx₀ψ
      · apply hu.mul_left_cancel
        rw [show φ x₀ * liftS (divBy (MvPolynomial.X k) x₀) = φ (MvPolynomial.X k) by
          rw [← IsLocalization.Away.lift_eq (S := S) (x := x₀) hu, ← map_mul,
            algebraMap_mul_divBy (S := S), IsLocalization.Away.lift_eq]]
        change algebraMap A S (ψ (MvPolynomial.X k)) =
          algebraMap A S (ψ x₀) * algebraMap A S (MvPolynomial.X k)
        rw [show ψ (MvPolynomial.X k) = originBlowupBaseSubst R n i k from MvPolynomial.aeval_X _ k,
          hx₀ψ, ← map_mul]
        simp [originBlowupBaseSubst, hki, x₀]
  have hinj : Function.Injective fwd := fun a₁ a₂ h ↦
    IsLocalization.injective S (M := Submonoid.powers x₀)
      (Submonoid.powers_le.mpr (mvPolynomial_X_mem_nonZeroDivisors i))
      ((RingHom.congr_fun hcomp_id a₁).symm.trans
        ((congrArg (fun b : B ↦ liftS b.val) h).trans (RingHom.congr_fun hcomp_id a₂)))
  let R_sub : Subalgebra R S := ((B.val.restrictScalars R).comp fwd).range
  let R_algA : Subalgebra A S :=
    { carrier := R_sub, mul_mem' := R_sub.mul_mem', one_mem' := R_sub.one_mem',
      add_mem' := R_sub.add_mem', zero_mem' := R_sub.zero_mem',
      algebraMap_mem' := fun a ↦ ⟨ψ a, congrArg Subtype.val
        (AlgHom.congr_fun (originBlowup_fwd_comp_subst R n i) a)⟩ }
  have hB_le : (originIdeal R n).affineBlowup x₀ S ≤ R_algA := by
    rw [Ideal.affineBlowup_eq_adjoin_of_span_eq (I := originIdeal R n) (originIdeal_def R n),
      Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; change divBy (MvPolynomial.X j) x₀ ∈ R_sub
    by_cases hj : j = i
    · subst hj; rw [show MvPolynomial.X j = x₀ from rfl, divBy_self]; exact R_sub.one_mem
    · refine ⟨MvPolynomial.X j, ?_⟩; change (fwd (MvPolynomial.X j) : S) = _
      rw [show fwd (MvPolynomial.X j) = originBlowupForwardGen R n i j from
        MvPolynomial.aeval_X _ _]
      simp [originBlowupForwardGen, hj, x₀]
  exact ⟨hinj, fun b ↦ let ⟨a, ha⟩ := hB_le b.property; ⟨a, Subtype.ext ha⟩⟩

/-- **Polynomial coordinate chart `R`-algebra isomorphism of the origin blowup**: over any
commutative ring `R`, the `i`-th affine blowup algebra `R[X₀, …, Xₙ][I / Xᵢ]` is isomorphic as an
`R`-algebra to `MvPolynomial (Fin (n + 1)) R`, sending `X i` to `X i` and `X j` (`j ≠ i`) to
`X j / X i`. -/
@[no_expose] noncomputable def originBlowupChartAlgEquiv (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R]
      (originIdeal R n).affineBlowup (MvPolynomial.X (R := R) i)
        (Localization.Away (MvPolynomial.X (R := R) i)) :=
  AlgEquiv.ofBijective _ (originBlowupChartAlgEquiv_bijective R n i)

private lemma originBlowupChartAlgEquiv_eq_aeval (i : Fin (n + 1)) (f) :
    originBlowupChartAlgEquiv R n i f = MvPolynomial.aeval (originBlowupForwardGen R n i) f := rfl

/-- Explicit action of `originBlowupChartAlgEquiv R n i` on any variable `X j`. -/
theorem originBlowupChartAlgEquiv_apply_X (i j : Fin (n + 1)) :
    originBlowupChartAlgEquiv R n i (MvPolynomial.X j) =
      if j = i then algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X i)
      else ⟨divBy (MvPolynomial.X j) (MvPolynomial.X i),
        Ideal.divBy_mem_affineBlowup (X_mem_originIdeal R n j)⟩ := by
  rw [originBlowupChartAlgEquiv_eq_aeval, MvPolynomial.aeval_X]; rfl

/-- On the `i`-th coordinate variable, `originBlowupChartAlgEquiv R n i` sends `X i` to `X i`. -/
@[simp]
theorem originBlowupChartAlgEquiv_apply_X_self (i : Fin (n + 1)) :
    originBlowupChartAlgEquiv R n i (MvPolynomial.X i) =
      algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X i) := by
  simp [originBlowupChartAlgEquiv_apply_X]

/-- On a coordinate variable `X j` with `j ≠ i`, `originBlowupChartAlgEquiv R n i` sends `X j` to
`X j / X i`. -/
@[simp]
theorem originBlowupChartAlgEquiv_apply_X_of_ne {i j : Fin (n + 1)} (hj : j ≠ i) :
    originBlowupChartAlgEquiv R n i (MvPolynomial.X j) =
      ⟨divBy (MvPolynomial.X j) (MvPolynomial.X i),
        Ideal.divBy_mem_affineBlowup (X_mem_originIdeal R n j)⟩ := by
  simp [originBlowupChartAlgEquiv_apply_X, hj]

/-- The inverse chart equivalence sends `X i` to `X i`. -/
@[simp]
theorem originBlowupChartAlgEquiv_symm_algebraMap_X_self (i : Fin (n + 1)) :
    (originBlowupChartAlgEquiv R n i).symm
      (algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X i)) = MvPolynomial.X i :=
  (originBlowupChartAlgEquiv R n i).symm_apply_eq.mpr
    (originBlowupChartAlgEquiv_apply_X_self R n i).symm

/-- The inverse chart equivalence sends `X j / X i` (`j ≠ i`) to `X j`. -/
@[simp]
theorem originBlowupChartAlgEquiv_symm_divBy_X_of_ne {i j : Fin (n + 1)} (hj : j ≠ i) :
    (originBlowupChartAlgEquiv R n i).symm ⟨divBy (MvPolynomial.X j) (MvPolynomial.X i),
      Ideal.divBy_mem_affineBlowup (X_mem_originIdeal R n j)⟩ = MvPolynomial.X j :=
  (originBlowupChartAlgEquiv R n i).symm_apply_eq.mpr
    (originBlowupChartAlgEquiv_apply_X_of_ne R n hj).symm

/-- The inverse chart equivalence sends `X j` (`j ≠ i`) to `X i * X j`. -/
@[simp]
theorem originBlowupChartAlgEquiv_symm_algebraMap_X_of_ne {i j : Fin (n + 1)} (hj : j ≠ i) :
    (originBlowupChartAlgEquiv R n i).symm
      (algebraMap (MvPolynomial (Fin (n + 1)) R) _ (MvPolynomial.X j)) =
        MvPolynomial.X i * MvPolynomial.X j := by
  refine (originBlowupChartAlgEquiv R n i).symm_apply_eq.mpr ?_
  rw [map_mul, originBlowupChartAlgEquiv_apply_X_self,
    originBlowupChartAlgEquiv_apply_X_of_ne R n hj]; ext; exact (algebraMap_mul_divBy _ _).symm

/-- Scheme isomorphism between `𝔸^{n+1}_R` and the `i`-th affine blowup chart
`Spec R[X₀, …, Xₙ][I / Xᵢ]` induced by `originBlowupChartAlgEquiv`. -/
noncomputable def originBlowupChartIso (i : Fin (n + 1)) :
    Spec (.of (MvPolynomial (Fin (n + 1)) R)) ≅
      Spec (.of ((originIdeal R n).affineBlowup (MvPolynomial.X (R := R) i)
        (Localization.Away (MvPolynomial.X (R := R) i)))) :=
  Scheme.Spec.mapIso (originBlowupChartAlgEquiv R n i).symm.toRingEquiv.toCommRingCatIso.op

/-- The forward morphism of `originBlowupChartIso R n i` is `Spec.map` of the inverse chart
equivalence. -/
@[simp]
theorem originBlowupChartIso_hom (i : Fin (n + 1)) :
    (originBlowupChartIso R n i).hom =
      Spec.map (CommRingCat.ofHom (originBlowupChartAlgEquiv R n i).symm.toRingHom) := rfl

/-- The inverse morphism of `originBlowupChartIso R n i` is `Spec.map` of the forward chart
equivalence. -/
@[simp]
theorem originBlowupChartIso_inv (i : Fin (n + 1)) :
    (originBlowupChartIso R n i).inv =
      Spec.map (CommRingCat.ofHom (originBlowupChartAlgEquiv R n i).toRingHom) := rfl

/-- The `i`-th polynomial coordinate chart open immersion
`𝔸^{n+1}_R = Spec (MvPolynomial (Fin (n + 1)) R) ⟶ originBlowup R n`. -/
noncomputable def originBlowupChartι (i : Fin (n + 1)) :
    Spec (.of (MvPolynomial (Fin (n + 1)) R)) ⟶ originBlowup R n :=
  (originBlowupChartIso R n i).hom ≫
    affineBlowupι (Localization.Away (MvPolynomial.X (R := R) i)) (X_mem_originIdeal R n i)

/-- Definitional unfolding of `originBlowupChartι`. -/
theorem originBlowupChartι_def (i : Fin (n + 1)) :
    originBlowupChartι R n i =
      (originBlowupChartIso R n i).hom ≫
        affineBlowupι (Localization.Away (MvPolynomial.X (R := R) i))
          (X_mem_originIdeal R n i) := rfl

/-- `originBlowupChartι R n i` is an open immersion. -/
instance instIsOpenImmersionOriginBlowupChartι (i : Fin (n + 1)) :
    IsOpenImmersion (originBlowupChartι R n i) := by
  change IsOpenImmersion ((originBlowupChartIso R n i).hom ≫
    affineBlowupι (Localization.Away (MvPolynomial.X (R := R) i)) (X_mem_originIdeal R n i))
  infer_instance

/-- The open range of `originBlowupChartι R n i` is the standard open `D₊(Xᵢ t)`. -/
@[simp]
theorem opensRange_originBlowupChartι (i : Fin (n + 1)) :
    (originBlowupChartι R n i).opensRange =
      Proj.basicOpen (reesAlgebra.grade (originIdeal R n))
        (reesAlgebra.monomialDegreeOne (X_mem_originIdeal R n i)) :=
  (Scheme.Hom.opensRange_comp_of_isIso (originBlowupChartIso R n i).hom
    (affineBlowupι (Localization.Away (MvPolynomial.X (R := R) i))
      (X_mem_originIdeal R n i))).trans
    (opensRange_affineBlowupι (Localization.Away (MvPolynomial.X (R := R) i))
      (X_mem_originIdeal R n i))

/-- The `n + 1` polynomial coordinate charts `originBlowupChartι R n i` cover `originBlowup R n`. -/
theorem iSup_opensRange_originBlowupChartι :
    ⨆ i, (originBlowupChartι R n i).opensRange = ⊤ := by
  refine (iSup_congr fun i ↦ by rw [opensRange_originBlowupChartι, opensRange_affineBlowupι]).trans
    (iSup_opensRange_affineBlowupι (originIdeal_def R n).symm)

/-- On the `i`-th polynomial coordinate chart, the blowup morphism `originBlowupToAffineSpace R n`
is induced by the coordinate substitution `X i ↦ X i` and `X k ↦ X i * X k` (`k ≠ i`). -/
@[reassoc]
theorem originBlowupChartι_toAffineSpace (i : Fin (n + 1)) :
    originBlowupChartι R n i ≫ originBlowupToAffineSpace R n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (R := R) fun k ↦
          if k = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X k).toRingHom) := by
  change ((originBlowupChartIso R n i).hom ≫
      affineBlowupι (Localization.Away (MvPolynomial.X (R := R) i)) (X_mem_originIdeal R n i)) ≫
    Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R n)) = _
  rw [toSpecCoeff_reesAlgebra, Category.assoc, affineBlowupι_toSpecZero, originBlowupChartIso_hom,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun f ↦ (originBlowupChartAlgEquiv R n i).injective ?_
  change originBlowupChartAlgEquiv R n i
      ((originBlowupChartAlgEquiv R n i).symm (algebraMap _ _ f)) =
    originBlowupChartAlgEquiv R n i (MvPolynomial.aeval (originBlowupBaseSubst R n i) f)
  rw [AlgEquiv.apply_symm_apply, originBlowupChartAlgEquiv_eq_aeval]
  exact (AlgHom.congr_fun (originBlowup_fwd_comp_subst R n i) f).symm

/-- Each polynomial coordinate chart `originBlowupChartι R n i : 𝔸^{n+1}_R ⟶ Bl₀(𝔸^{n+1}_R)` is
a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem originBlowupChartι_toSpec (i : Fin (n + 1)) :
    originBlowupChartι R n i ≫ originBlowupToSpec R n =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin (n + 1)) R))) := by
  rw [originBlowupToSpec_def, ← Category.assoc, originBlowupChartι_toAffineSpace, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom)
    (RingHom.ext (MvPolynomial.aeval (originBlowupBaseSubst R n i)).commutes)

end IncidenceAndCharts

end AlgebraicGeometry
