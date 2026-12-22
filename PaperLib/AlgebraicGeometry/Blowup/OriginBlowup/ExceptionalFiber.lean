module

public import PaperLib.AlgebraicGeometry.Blowup.OriginBlowup.Charts
public import TauCeti.AlgebraicGeometry.Blowup.Exceptional

import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded

/-!
# The Origin Blowup of Affine Space: Exceptional Fiber and Dimension Dichotomy

Building on `PaperLib.AlgebraicGeometry.Blowup.OriginBlowup.Charts`, this module identifies
the scheme-theoretic exceptional fiber of the origin blowup `originBlowup R n` with projective
`n`-space `ℙⁿ_R = Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)` over `Spec R` via
the projective normal cone, and establishes the sharp dimension dichotomy for
`originBlowupToAffineSpace R n : Bl₀(𝔸^{n+1}_R) ⟶ 𝔸^{n+1}_R`: it is a flat isomorphism when
`n = 0`, whereas over any nontrivial commutative ring `R` and `0 < n` it is neither flat nor an
isomorphism.

## Main declarations

* `AlgebraicGeometry.originBlowupExceptionalIsoProjSpace`: canonical `Spec R`-isomorphism between
  the exceptional closed subscheme of `originBlowup R n` and `ℙⁿ_R`, together with its
  compatibility lemmas `originBlowupExceptionalIsoProjSpace_hom`,
  `subschemeι_originBlowupToProjSpace`, `originBlowupExceptionalIsoProjSpace_hom_toSpecCoeff`, and
  `originBlowupExceptionalIsoProjSpace_inv_toSpec`.
* `AlgebraicGeometry.isIso_originBlowupToAffineSpace_zero`,
  `AlgebraicGeometry.flat_originBlowupToAffineSpace_zero`,
  `AlgebraicGeometry.instNontrivialOriginBlowup`,
  `AlgebraicGeometry.not_flat_originBlowupToAffineSpace`,
  `AlgebraicGeometry.not_isIso_originBlowupToAffineSpace`: dimension dichotomy (`n = 0` vs `0 < n`)
  and non-vacuity witness over every nontrivial base ring.
-/

@[expose] public section

open CategoryTheory Polynomial
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

private lemma mvPolynomial_X_mem_nonZeroDivisors {σ R : Type*} [CommRing R] (i : σ) :
    MvPolynomial.X i ∈ nonZeroDivisors (MvPolynomial σ R) :=
  isRegular_iff_mem_nonZeroDivisors.mp isRegular_one.monomial

private lemma originIdeal_eq_idealOfVars (R : Type u) [CommRing R] (n : ℕ) :
    originIdeal R n = MvPolynomial.idealOfVars (Fin (n + 1)) R :=
  originIdeal_def R n

private lemma mem_pow_originIdeal_of_isHomogeneous (R : Type u) [CommRing R] (n : ℕ)
    {d : ℕ} {p : MvPolynomial (Fin (n + 1)) R} (hp : p.IsHomogeneous d) :
    p ∈ originIdeal R n ^ d := by
  rw [originIdeal_eq_idealOfVars, MvPolynomial.mem_pow_idealOfVars_iff]
  intro s hs; rw [Finsupp.degree_eq_weight_one]; exact (hp (MvPolynomial.mem_support_iff.mp hs)).ge

/-! ### Section 3: Exceptional Fiber Isomorphism with `ℙⁿ_R` -/

section ExceptionalProjSpace

variable (R : Type u) [CommRing R] (n : ℕ)

private noncomputable def radialToAssociatedGraded :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      Ideal.AssociatedGraded.grade (originIdeal R n) :=
  (reesAlgebra.gradedToAssociatedGraded (originIdeal R n)).comp (originBlowupRadialHom R n)

private lemma radialToAssociatedGraded_decompose (p : MvPolynomial (Fin (n + 1)) R) (d : ℕ) :
    radialToAssociatedGraded R n
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) p d) =
      (DirectSum.decompose (Ideal.AssociatedGraded.grade (originIdeal R n))
        (radialToAssociatedGraded R n p) d : (originIdeal R n).AssociatedGraded) :=
  GradedRingHom.map_directSumDecompose _ _ (radialToAssociatedGraded R n)

private lemma radialToAssociatedGraded_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : p.IsHomogeneous d) :
    radialToAssociatedGraded R n p =
      Ideal.AssociatedGraded.mk (originIdeal R n) d
        ⟨p, mem_pow_originIdeal_of_isHomogeneous R n hp⟩ := by
  dsimp only [radialToAssociatedGraded]
  rw [GradedRingHom.comp_apply, reesAlgebra.gradedToAssociatedGraded_apply,
    show originBlowupRadialHom R n p = ⟨Polynomial.monomial d p,
      reesAlgebra.monomial_mem.mpr (mem_pow_originIdeal_of_isHomogeneous R n hp)⟩ from
      Subtype.ext (coe_originBlowupRadialHom_of_isHomogeneous R n hp),
    reesAlgebra.toAssociatedGraded_monomial]

private lemma radialToAssociatedGraded_bijective :
    Function.Bijective (radialToAssociatedGraded R n) := by
  let P := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  refine ⟨fun p q hpq ↦ ?_, fun w ↦ ?_⟩
  · classical
    have hsub : radialToAssociatedGraded R n (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    suffices h0 : p - q = 0 from sub_eq_zero.mp h0
    rw [← DirectSum.sum_support_decompose P (p - q)]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    let z : MvPolynomial (Fin (n + 1)) R := DirectSum.decompose P (p - q) d
    have hz_hom : z.IsHomogeneous d :=
      (MvPolynomial.mem_homogeneousSubmodule d z).mp (SetLike.coe_mem _)
    have hzd : radialToAssociatedGraded R n z = 0 := by
      rw [radialToAssociatedGraded_decompose, hsub, Ideal.AssociatedGraded.coe_decompose_grade,
        DirectSum.zero_apply, map_zero]
    have hpow : z ∈ originIdeal R n ^ (d + 1) :=
      (Ideal.AssociatedGraded.mk_eq_zero_iff
        ⟨z, mem_pow_originIdeal_of_isHomogeneous R n hz_hom⟩).mp
        ((radialToAssociatedGraded_of_isHomogeneous R n hz_hom).symm.trans hzd)
    rw [originIdeal_eq_idealOfVars, MvPolynomial.mem_pow_idealOfVars_iff'] at hpow
    ext s
    by_cases hne : z.coeff s = 0
    · exact hne
    · have hs : s.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hz_hom hne
      exact hpow s (by omega)
  · induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ ha hb =>
      obtain ⟨pa, rfl⟩ := ha; obtain ⟨pb, rfl⟩ := hb; exact ⟨pa + pb, map_add _ _ _⟩
    | of d q =>
      induction q using Submodule.Quotient.induction_on with | _ x =>
      let p := MvPolynomial.homogeneousComponent d x.val
      have hp_sub : p - x.val ∈ originIdeal R n ^ (d + 1) := by
        have hx := (MvPolynomial.mem_pow_idealOfVars_iff' d x.val).mp x.property
        refine (MvPolynomial.mem_pow_idealOfVars_iff' (d + 1) (p - x.val)).mpr fun s hs ↦ ?_
        rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hsd; · exact sub_self _
        · rw [hx s (by omega), sub_zero]
      refine ⟨p, ?_⟩
      rw [radialToAssociatedGraded_of_isHomogeneous R n
        (MvPolynomial.homogeneousComponent_isHomogeneous d x.val), ←
            Ideal.AssociatedGraded.mk_apply]
      exact (Ideal.AssociatedGraded.mk_eq_mk_iff _ x).mpr hp_sub

private noncomputable def associatedGradedToMvPoly :
    Ideal.AssociatedGraded.grade (originIdeal R n) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R :=
  let eqv := Equiv.ofBijective (radialToAssociatedGraded R n)
    (radialToAssociatedGraded_bijective R n)
  let hinj := (radialToAssociatedGraded_bijective R n).injective
  have hinv : ∀ w, radialToAssociatedGraded R n (eqv.symm w) = w := eqv.apply_symm_apply
  { toFun := eqv.symm
    map_one' := hinj (by rw [hinv, map_one]), map_zero' := hinj (by rw [hinv, map_zero])
    map_add' a b := hinj (by rw [hinv, map_add, hinv, hinv])
    map_mul' a b := hinj (by rw [hinv, map_mul, hinv, hinv])
    map_mem {d w} hw := by
      let p := eqv.symm w
      have hp : radialToAssociatedGraded R n
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) p d) =
            radialToAssociatedGraded R n p := by
        rw [radialToAssociatedGraded_decompose, hinv w,
          DirectSum.decompose_of_mem_same (Ideal.AssociatedGraded.grade (originIdeal R n)) hw]
      change p ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d
      rw [← hinj hp]; exact SetLike.coe_mem _ }

private noncomputable def projectiveNormalConeOriginIsoProjSpace :
    Proj (Ideal.AssociatedGraded.grade (originIdeal R n)) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  Proj.mapIso (radialToAssociatedGraded R n) (associatedGradedToMvPoly R n)
    (Equiv.ofBijective _ (radialToAssociatedGraded_bijective R n)).apply_symm_apply
    (Equiv.ofBijective _ (radialToAssociatedGraded_bijective R n)).symm_apply_apply

private noncomputable def projAssociatedGradedι :
    Proj (Ideal.AssociatedGraded.grade (originIdeal R n)) ⟶
      Proj (reesAlgebra.grade (originIdeal R n)) :=
  Proj.map (reesAlgebra.gradedToAssociatedGraded (originIdeal R n))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (reesAlgebra.gradedToAssociatedGraded_surjective (originIdeal R n)))

private lemma ker_projAssociatedGradedι :
    (projAssociatedGradedι R n).ker = affineBlowupExceptionalIdeal (originIdeal R n) := by
  let I := originIdeal R n
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have hpb : IsPullback (projAssociatedGradedι R n)
      (Proj.toSpecCoeff (Ideal.AssociatedGraded.grade I))
      (Proj.toSpecCoeff (reesAlgebra.grade I)) q := by
    refine Proj.isPullback_map_of_isBaseChange (𝒜 := reesAlgebra.grade I)
      (S := MvPolynomial (Fin (n + 1)) R ⧸ I) (B := I.AssociatedGraded)
      (ℬ := Ideal.AssociatedGraded.grade I) (reesAlgebra.gradedToAssociatedGraded I) ?_ ?_
    · intro r
      rw [reesAlgebra.gradedToAssociatedGraded_apply]
      exact (reesAlgebra.toAssociatedGraded I).commutes r
    · convert reesAlgebra.isBaseChange_toAssociatedGraded I using 1
      exact LinearMap.ext fun x ↦ reesAlgebra.gradedToAssociatedGraded_apply I x
  rw [affineBlowupExceptionalIdeal_def, Scheme.IdealSheafData.ker_eq_comap_of_isPullback q hpb,
    Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]

/-- **Exceptional fiber isomorphism with `ℙⁿ_R`**: the scheme-theoretic exceptional fiber
`(affineBlowupExceptionalIdeal (originIdeal R n)).subscheme` of the origin blowup is canonically
isomorphic over `Spec R` to projective `n`-space
`Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)`. -/
@[no_expose] noncomputable def originBlowupExceptionalIsoProjSpace :
    (affineBlowupExceptionalIdeal (originIdeal R n)).subscheme ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  have : IsClosedImmersion (projAssociatedGradedι R n) :=
    Proj.isClosedImmersion_map _ _ (reesAlgebra.gradedToAssociatedGraded_surjective _)
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (ker_projAssociatedGradedι R n).symm) ≪≫
    (asIso (projAssociatedGradedι R n).toImage).symm ≪≫
    projectiveNormalConeOriginIsoProjSpace R n

/-- The forward direction of `originBlowupExceptionalIsoProjSpace` is the restriction of the radial
projection `originBlowupToProjSpace` to the exceptional subscheme. -/
theorem originBlowupExceptionalIsoProjSpace_hom :
    (originBlowupExceptionalIsoProjSpace R n).hom =
      (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫
        originBlowupToProjSpace R n := by
  have : IsClosedImmersion (projAssociatedGradedι R n) :=
    Proj.isClosedImmersion_map _ _ (reesAlgebra.gradedToAssociatedGraded_surjective _)
  let rad : Proj (reesAlgebra.grade (originIdeal R n)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
    Proj.map (originBlowupRadialHom R n) (irrelevant_le_map_originBlowupRadialHom R n)
  have hcomp : (projectiveNormalConeOriginIsoProjSpace R n).hom =
      projAssociatedGradedι R n ≫ rad :=
    (Proj.mapIso_hom _ _ _ _).trans ((Proj.map_congr rfl _ _).trans (Proj.map_comp _ _ _ _))
  have htoImage : inv (projAssociatedGradedι R n).toImage ≫ projAssociatedGradedι R n =
      (projAssociatedGradedι R n).ker.subschemeι := by
    rw [IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]
  rw [originBlowupToProjSpace_def]
  change (eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (ker_projAssociatedGradedι R n).symm)).hom ≫
      inv (projAssociatedGradedι R n).toImage ≫
      (projectiveNormalConeOriginIsoProjSpace R n).hom =
    (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫ rad
  rw [hcomp, ← Category.assoc (inv _), htoImage, ← Category.assoc, eqToIso.hom,
    Scheme.IdealSheafData.eqToHom_subschemeι (ker_projAssociatedGradedι R n).symm]

/-- Restricting `originBlowupToProjSpace` to the exceptional divisor gives
`(originBlowupExceptionalIsoProjSpace R n).hom`. -/
@[simp]
theorem subschemeι_originBlowupToProjSpace :
    (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫
        originBlowupToProjSpace R n =
      (originBlowupExceptionalIsoProjSpace R n).hom :=
  (originBlowupExceptionalIsoProjSpace_hom R n).symm

/-- Reassociated form of `subschemeι_originBlowupToProjSpace`. -/
@[simp]
theorem subschemeι_originBlowupToProjSpace_assoc {Z : Scheme.{u}}
    (h : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ⟶ Z) :
    (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫
        originBlowupToProjSpace R n ≫ h =
      (originBlowupExceptionalIsoProjSpace R n).hom ≫ h := by
  let subι : (affineBlowupExceptionalIdeal (originIdeal R n)).subscheme ⟶ originBlowup R n :=
    (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι
  exact (Category.assoc subι _ h).symm.trans (congrArg (· ≫ h)
    (subschemeι_originBlowupToProjSpace R n))

/-- Composing `(originBlowupExceptionalIsoProjSpace R n).inv` with the exceptional inclusion and
radial projection is the identity on `ℙⁿ_R`. -/
@[reassoc]
theorem originBlowupExceptionalIsoProjSpace_inv_originBlowupToProjSpace :
    (originBlowupExceptionalIsoProjSpace R n).inv ≫
        (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫
           originBlowupToProjSpace R n =
      𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := by
  rw [subschemeι_originBlowupToProjSpace, Iso.inv_hom_id]

/-- The isomorphism `originBlowupExceptionalIsoProjSpace R n` commutes with the structural
morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem originBlowupExceptionalIsoProjSpace_hom_toSpecCoeff :
    (originBlowupExceptionalIsoProjSpace R n).hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) =
      (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫
        originBlowupToSpec R n := by
  let subι : (affineBlowupExceptionalIdeal (originIdeal R n)).subscheme ⟶ originBlowup R n :=
    (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι
  change (originBlowupExceptionalIsoProjSpace R n).hom ≫ _ = subι ≫ originBlowupToSpec R n
  rw [originBlowupExceptionalIsoProjSpace_hom]
  change (subι ≫ originBlowupToProjSpace R n) ≫ _ = _
  rw [Category.assoc, originBlowupToProjSpace_toSpecCoeff]

/-- The inverse of `originBlowupExceptionalIsoProjSpace R n` commutes with the structural
morphisms to `Spec (.of R)`. -/
@[simp]
theorem originBlowupExceptionalIsoProjSpace_inv_toSpec :
    (originBlowupExceptionalIsoProjSpace R n).inv ≫
        (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫
          originBlowupToSpec R n =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
  rw [← originBlowupExceptionalIsoProjSpace_hom_toSpecCoeff, Iso.inv_hom_id_assoc]

/-- Reassociated form of `originBlowupExceptionalIsoProjSpace_inv_toSpec`. -/
@[simp]
theorem originBlowupExceptionalIsoProjSpace_inv_toSpec_assoc {Z : Scheme.{u}}
    (h : Spec (.of R) ⟶ Z) :
    (originBlowupExceptionalIsoProjSpace R n).inv ≫
        (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι ≫
          originBlowupToSpec R n ≫ h =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫ h := by
  let subι : (affineBlowupExceptionalIdeal (originIdeal R n)).subscheme ⟶ originBlowup R n :=
    (affineBlowupExceptionalIdeal (originIdeal R n)).subschemeι
  change (originBlowupExceptionalIsoProjSpace R n).inv ≫ subι ≫ originBlowupToSpec R n ≫ h = _
  rw [← Category.assoc subι, ← Category.assoc]
  exact congrArg (· ≫ h) (originBlowupExceptionalIsoProjSpace_inv_toSpec R n)

end ExceptionalProjSpace

/-! ### Section 4: Dimension Dichotomy, Non-Isomorphism, and Non-Flatness -/

section Dichotomy

variable (R : Type u) [CommRing R]

/-- At `n = 0`, the origin blowup morphism `Bl₀(𝔸¹_R) ⟶ 𝔸¹_R` is an isomorphism, because
`originIdeal R 0 = (X₀)` is generated by a single nonzerodivisor. -/
@[instance]
theorem isIso_originBlowupToAffineSpace_zero : IsIso (originBlowupToAffineSpace R 0) := by
  have hspan : originIdeal R 0 = Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
    rw [originIdeal_def]; congr 1; ext f
    exact ⟨by rintro ⟨i, rfl⟩; rw [Fin.eq_zero i]; rfl, fun hf ↦ ⟨0, hf.symm⟩⟩
  change IsIso (Proj.toSpecCoeff (reesAlgebra.grade (originIdeal R 0)))
  rw [toSpecCoeff_reesAlgebra, hspan]
  exact isIso_toSpecZero_reesAlgebra_span_singleton
    (isRegular_iff_mem_nonZeroDivisors.mpr
      (mvPolynomial_X_mem_nonZeroDivisors (0 : Fin 1))).left.isSMulRegular

/-- At `n = 0`, the origin blowup morphism `Bl₀(𝔸¹_R) ⟶ 𝔸¹_R` is flat. -/
@[instance]
theorem flat_originBlowupToAffineSpace_zero : Flat (originBlowupToAffineSpace R 0) := inferInstance

/-- Over any nontrivial commutative ring `R`, `originBlowup R n` has at least two distinct points
for every `n : ℕ`. -/
instance instNontrivialOriginBlowup [Nontrivial R] (n : ℕ) : Nontrivial (originBlowup R n) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R; have := h𝔪.isPrime
  let ev₀ : MvPolynomial (Fin (n + 1)) R →+* R := MvPolynomial.eval 0
  let ev₁ : MvPolynomial (Fin (n + 1)) R →+* R := MvPolynomial.eval fun _ ↦ 1
  let p₀ : PrimeSpectrum (MvPolynomial (Fin (n + 1)) R) := ⟨𝔪.comap ev₀, Ideal.comap_isPrime 𝔪 ev₀⟩
  let p₁ : PrimeSpectrum (MvPolynomial (Fin (n + 1)) R) := ⟨𝔪.comap ev₁, Ideal.comap_isPrime 𝔪 ev₁⟩
  refine ⟨originBlowupChartι R n 0 p₀, originBlowupChartι R n 0 p₁, fun h ↦ ?_⟩
  have h1 : (1 : R) ∈ 𝔪 := by
    have hp := congrArg PrimeSpectrum.asIdeal
      ((originBlowupChartι R n 0).isOpenEmbedding.injective h)
    have h0 : MvPolynomial.X 0 ∈ p₀.asIdeal := by change ev₀ (MvPolynomial.X 0) ∈ 𝔪; simp [ev₀]
    have h0' : MvPolynomial.X 0 ∈ p₁.asIdeal := hp ▸ h0
    simpa [p₁, ev₁] using h0'
  exact h𝔪.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)

private lemma isSMulRegular_quotient_X_zero_X_one {n : ℕ} (hn : 0 < n) :
    IsSMulRegular
      (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {MvPolynomial.X (R := R) (0 : Fin (n + 1))})
      (MvPolynomial.X (R := R) (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1))) := by
  have h := MvPolynomial.isSMulRegular_quotient_span_X_image (R := R) ({0} : Set (Fin (n + 1)))
    (i := ⟨1, Nat.succ_lt_succ hn⟩)
    fun h ↦ Nat.one_ne_zero (congrArg Fin.val (Set.mem_singleton_iff.mp h))
  rwa [Set.image_singleton] at h

private lemma isSMulRegular_map_of_flat {A B : Type*} [CommRing A] [CommRing B]
    {φ : A →+* B} (hφ : φ.Flat) (I : Ideal A) {r : A} (hreg : IsSMulRegular (A ⧸ I) r) :
    IsSMulRegular (B ⧸ I.map φ) (φ r) := by
  algebraize [φ]
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.restrictScalars A
  intro y z hyz
  refine e.injective (IsSMulRegular.lTensor B hreg ?_)
  change r • e y = r • e z; rw [← LinearEquiv.map_smul, ← LinearEquiv.map_smul]
  refine congrArg e (?_ : algebraMap A (B ⧸ I.map φ) r * y = algebraMap A (B ⧸ I.map φ) r * z)
  rwa [IsScalarTower.algebraMap_apply A B (B ⧸ I.map φ), RingHom.algebraMap_toAlgebra]

/-- **Non-flatness of the origin blowup in dimension at least `2`**: for `0 < n` and any nontrivial
commutative ring `R`, the origin blowup morphism `Bl₀(𝔸^{n+1}_R) ⟶ 𝔸^{n+1}_R` is not flat. -/
theorem not_flat_originBlowupToAffineSpace [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    ¬ Flat (originBlowupToAffineSpace R n) := by
  intro hflat
  have hchartFlat : Flat (originBlowupChartι R n 0 ≫ originBlowupToAffineSpace R n) := inferInstance
  rw [originBlowupChartι_toAffineSpace, Flat.SpecMap_iff, CommRingCat.hom_ofHom] at hchartFlat
  set A := MvPolynomial (Fin (n + 1)) R
  let ψ : A →+* A :=
    (MvPolynomial.aeval (R := R) fun k : Fin (n + 1) ↦
      if k = 0 then MvPolynomial.X 0 else MvPolynomial.X 0 * MvPolynomial.X k).toRingHom
  let x₀ : A := MvPolynomial.X 0; let x₁ : A := MvPolynomial.X ⟨1, Nat.succ_lt_succ hn⟩
  have h10 : (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) ≠ 0 :=
    fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  have hψ₀ : ψ x₀ = x₀ := by
    change MvPolynomial.aeval _ (.X 0) = x₀
    simp [x₀]
  have hψ₁ : ψ x₁ = x₀ * x₁ := by
    change MvPolynomial.aeval _ (.X _) = x₀ * x₁
    simp [x₀, x₁, h10]
  have hreg := isSMulRegular_map_of_flat hchartFlat (Ideal.span {x₀})
    (isSMulRegular_quotient_X_zero_X_one R hn)
  have h10_quot : (Ideal.Quotient.mk ((Ideal.span {x₀}).map ψ) 1 :
      A ⧸ (Ideal.span {x₀}).map ψ) = 0 := hreg (by
    dsimp only
    rw [smul_zero, hψ₁, Algebra.smul_def, map_one, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.map_span, Set.image_singleton, hψ₀]
    exact Ideal.mul_mem_right x₁ _ (Ideal.subset_span rfl))
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.map_span, Set.image_singleton, hψ₀] at h10_quot
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h10_quot
  have hconst := congrArg MvPolynomial.constantCoeff hc; simp [x₀] at hconst

/-- **Non-isomorphism of the origin blowup in dimension at least `2`**: for `0 < n` and any
nontrivial commutative ring `R`, `originBlowupToAffineSpace R n` is not an isomorphism. -/
theorem not_isIso_originBlowupToAffineSpace [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    ¬ IsIso (originBlowupToAffineSpace R n) := fun _ ↦
  not_flat_originBlowupToAffineSpace R hn inferInstance

end Dichotomy

end AlgebraicGeometry
