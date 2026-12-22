module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Closed Subschemes of Projective Space as `Proj (K[X] ⧸ P)` and Low-Dimensional Base Cases

This module establishes two pieces of infrastructure for projective schemes of the form
`Proj L.quotientGrading`:

1. **Integral closed subschemes of `projectiveSpace K N`**:
   Every closed immersion `i : Y ⟶ projectiveSpace K N` from an integral scheme `Y` over a
   commutative ring `K` factors through an isomorphism `e : Y ≅ Proj P.quotientGrading` for a
   homogeneous prime ideal `P ⊂ K[X₀, …, X_N]`, compatibly with the canonical closed immersion
   `projQuotientClosedImmersion P : Proj P.quotientGrading ⟶ projectiveSpace K N` and pulling back
   `projectiveSpaceTwistingOne K N` to `projQuotientTwisting P 1`.
2. **Base cases for higher-cohomology vanishing (`s = 0` and `s = 1`)**:
   - When `Proj L.quotientGrading` is empty (in particular when every coordinate `X_i` is nilpotent
     modulo `L`, or when `L = ⊤`), `Proj L.quotientGrading` is affine and every quasi-coherent
     module has vanishing higher cohomology `H^q = 0` for `q > 0`.
   - When a degree-`1` form `y₀` satisfies `X_i ^ m ∈ ⟨y₀⟩` modulo `L` for every `i`,
     the single standard affine chart `D₊(y₀)` equals `⊤`, so `Proj L.quotientGrading`
     is affine and every quasi-coherent module has `H^q = 0` for `q > 0`.

## Main declarations

* `AlgebraicGeometry.instIsInvertibleTwistingSheafQuotientGrading`
* `AlgebraicGeometry.projQuotientTwisting`
* `AlgebraicGeometry.lineBundleClass_projQuotientTwisting_eq_zpow`
* `AlgebraicGeometry.projQuotientClosedImmersion`
* `AlgebraicGeometry.lineBundleClass_projectiveSpaceTwistingOne_eq_projQuotientTwisting`
* `AlgebraicGeometry.pullback_projectiveSpaceTwistingOne_projQuotientClosedImmersion`
* `AlgebraicGeometry.exists_iso_proj_quotientGrading_of_isIntegral`
* `AlgebraicGeometry.exists_iso_proj_quotientGrading_over_of_isIntegral`
* `AlgebraicGeometry.subsingleton_cohomology_proj_of_isEmpty`
* `AlgebraicGeometry.isEmpty_proj_of_pow_eq_zero`
* `AlgebraicGeometry.isEmpty_proj_of_eq_top`
* `AlgebraicGeometry.isAffine_proj_of_eq_top`
* `AlgebraicGeometry.basicOpen_proj_eq_top_of_pow_mem_span`
* `AlgebraicGeometry.isAffine_proj_of_pow_mem_span`
* `AlgebraicGeometry.subsingleton_cohomology_proj_of_pow_mem_span`
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" R:arg N:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))

universe u

namespace AlgebraicGeometry

/-! ### 1. Twisting Sheaf and Canonical Closed Immersion for `Proj P.quotientGrading` -/

section ProjQuotient

/-- Named `HasWeakSheafify` instance on over-sites of the Zariski topology of a scheme, preventing
typeclass search from unfolding complex scheme terms such as `Proj L.quotientGrading`. -/
instance instHasWeakSheafifyOverScheme (X : Scheme.{u}) (Y : X.Opens) :
    HasWeakSheafify ((Opens.grothendieckTopology X).over Y) AddCommGrpCat.{u} :=
  inferInstance

/-- Named `WEqualsLocallyBijective` instance on over-sites of the Zariski topology of a scheme,
preventing typeclass search from unfolding complex scheme terms such as
`Proj L.quotientGrading`. -/
instance instWEqualsLocallyBijectiveOverScheme (X : Scheme.{u}) (Y : X.Opens) :
    ((Opens.grothendieckTopology X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

private theorem iSup_basicOpen_ulift_quotientGrading {R : Type u} [CommRing R] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    ⨆ i : ULift.{u} (Fin (N + 1)),
      Proj.basicOpen L.quotientGrading
        (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i.down)) = ⊤ := by
  rw [← L.iSup_basicOpen_eq_top]
  exact le_antisymm
    (iSup_le fun i ↦ le_iSup (fun j : Fin (N + 1) ↦
      Proj.basicOpen L.quotientGrading
        (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j))) i.down)
    (iSup_le fun i ↦ le_iSup (fun j : ULift.{u} (Fin (N + 1)) ↦
      Proj.basicOpen L.quotientGrading
        (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X j.down))) ⟨i⟩)

/-- Every twisting sheaf `𝒪(m)` on `Proj (R[X₀, …, X_N] ⧸ L)` is invertible. -/
instance instIsInvertibleTwistingSheafQuotientGrading {R : Type u} [CommRing R] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (m : ℤ) :
    TauCeti.SheafOfModules.IsInvertible (R := (Proj L.quotientGrading).ringCatSheaf)
      (Proj.twistingSheaf L.quotientGrading m) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun i : ULift.{u} (Fin (N + 1)) ↦ Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i.down))
    (fun i ↦ L.mk_X_mem_quotientGrading i.down)
    (iSup_basicOpen_ulift_quotientGrading L) m

/-- The invertible twisting sheaf `𝒪(m)` on `Proj (R[X₀, …, X_N] ⧸ L)`. -/
@[expose]
def projQuotientTwisting {R : Type u} [CommRing R] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (m : ℤ) :
    InvertibleSheaf (Proj L.quotientGrading) :=
  ⟨Proj.twistingSheaf L.quotientGrading m, inferInstance⟩

@[simp]
theorem projQuotientTwisting_obj {R : Type u} [CommRing R] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (m : ℤ) :
    (projQuotientTwisting L m).obj = Proj.twistingSheaf L.quotientGrading m :=
  rfl

/-- In the Picard group of `Proj L.quotientGrading`, `[𝒪(m)] = [𝒪(1)] ^ m`. -/
theorem lineBundleClass_projQuotientTwisting_eq_zpow {R : Type u} [CommRing R] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (m : ℤ) :
    LineBundleClass.mk (projQuotientTwisting L m) =
      (LineBundleClass.mk (projQuotientTwisting L 1)) ^ m :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin (N + 1)) ↦ Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i.down))
    (fun i ↦ L.mk_X_mem_quotientGrading i.down)
    (iSup_basicOpen_ulift_quotientGrading L) m

/-- The canonical surjective graded ring homomorphism `R[X] ⧸ ⊥ →+*ᵍ R[X] ⧸ P`. -/
private def botToQuotientGradedHom {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    (botHomIdeal R N).quotientGrading →+*ᵍ P.quotientGrading where
  toRingHom := Ideal.Quotient.factor (bot_le : (botHomIdeal R N).toIdeal ≤ P.toIdeal)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    simpa using TauCeti.GradedAlgebra.mk_mem_quotientPiece _ P.toIdeal hp

private theorem botToQuotientGradedHom_mk {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (p : MvPolynomial (Fin (N + 1)) R) :
    botToQuotientGradedHom P (Ideal.Quotient.mk (botHomIdeal R N).toIdeal p) =
      Ideal.Quotient.mk P.toIdeal p :=
  rfl

private theorem botToQuotientGradedHom_surjective {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    Function.Surjective (botToQuotientGradedHom P) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk (botHomIdeal R N).toIdeal p, rfl⟩

/-- The canonical closed immersion `Proj (R[X₀, …, X_N] ⧸ P) ⟶ projectiveSpace R N`. -/
def projQuotientClosedImmersion {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    Proj P.quotientGrading ⟶ projectiveSpace R N :=
  Proj.map (botToQuotientGradedHom P)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (botToQuotientGradedHom_surjective P))

instance instIsClosedImmersionClosedProjQuot {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    IsClosedImmersion (projQuotientClosedImmersion P) :=
  Proj.isClosedImmersion_map _ _ (botToQuotientGradedHom_surjective P)

instance instIsOverClosedProjQuot {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    (projQuotientClosedImmersion P).IsOver (Spec (.of R)) where
  comp_over := by
    rw [over_projectiveSpace, HomogeneousIdeal.over_proj_quotientGrading]
    exact Proj.map_toSpecCoeff (botHomIdeal R N).quotientGrading (botToQuotientGradedHom P)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (botToQuotientGradedHom_surjective P))
      fun r ↦ Subtype.ext (botToQuotientGradedHom_mk P (MvPolynomial.C r))

@[simp]
theorem projQuotientClosedImmersion_preimage_basicOpen {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (i : Fin (N + 1)) :
    projQuotientClosedImmersion P ⁻¹ᵁ projectiveSpaceBasicOpen R N i =
      Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X i)) := by
  rw [projectiveSpaceBasicOpen_def]
  exact Proj.map_preimage_basicOpen (botToQuotientGradedHom P)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (botToQuotientGradedHom_surjective P))
    (Ideal.Quotient.mk (botHomIdeal R N).toIdeal (MvPolynomial.X i))

/-- On `projectiveSpace R N`, `projectiveSpaceTwistingOne R N` agrees in the Picard group with
the `Proj` twisting sheaf `projQuotientTwisting (⊥ : HomogeneousIdeal _) 1`. -/
theorem lineBundleClass_projectiveSpaceTwistingOne_eq_projQuotientTwisting
    (R : Type u) [CommRing R] (N : ℕ) :
    LineBundleClass.mk (projectiveSpaceTwistingOne R N) =
      LineBundleClass.mk (projQuotientTwisting (botHomIdeal R N) 1) := by
  let b := Pi.basisFun R (Fin (N + 1))
  let g := symmetricToQuotientBotGradedHom b
  let hg := HomogeneousIdeal.irrelevant_le_map_of_surjective g
    (quotientBotGradedHom_leftInverse b).surjective
  have heinv : (projSymmetricAlgebraIsoProjectiveSpace b).inv =
      (Proj.map g hg : projectiveSpace R N ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R))) :=
    Proj.mapIso_inv (quotientBotToSymmetricGradedHom b) g
      (quotientBotGradedHom_rightInverse b) (quotientBotGradedHom_leftInverse b)
  rw [projectiveSpaceTwistingOne_def, heinv]
  change LineBundleClass.mk ((InvertibleSheaf.pullback (Proj.map g hg)).obj
      (symTwistingOne R (Fin (N + 1) → R))) =
    LineBundleClass.mk (projQuotientTwisting (botHomIdeal R N) 1)
  rw [LineBundleClass.mk_eq_mk_iff]
  have hIso : IsIso (Proj.pullbackTwistingSheafMap g hg 1) :=
    TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap g hg 1
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj (Proj.map g hg)
      (symTwistingOne R (Fin (N + 1) → R))) ≪≫ @asIso _ _ _ _ _ hIso⟩

/-- Pulling back `projectiveSpaceTwistingOne R N` along `projQuotientClosedImmersion P` recovers
the twisting sheaf `projQuotientTwisting P 1` in the Picard group. -/
theorem pullback_projectiveSpaceTwistingOne_projQuotientClosedImmersion
    {R : Type u} [CommRing R] {N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    LineBundleClass.pullback (projQuotientClosedImmersion P)
        (LineBundleClass.mk (projectiveSpaceTwistingOne R N)) =
      LineBundleClass.mk (projQuotientTwisting P 1) := by
  let f := botToQuotientGradedHom P
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f (botToQuotientGradedHom_surjective P)
  rw [lineBundleClass_projectiveSpaceTwistingOne_eq_projQuotientTwisting]
  change LineBundleClass.pullback (Proj.map f hf)
      (LineBundleClass.mk (projQuotientTwisting (botHomIdeal R N) 1)) =
    LineBundleClass.mk (projQuotientTwisting P 1)
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj (Proj.map f hf)
      (projQuotientTwisting (botHomIdeal R N) 1)) ≪≫ ?_⟩
  exact Proj.pullbackTwistingSheafIso f hf
    (fun j : Fin (N + 1) ↦ Ideal.Quotient.mk (botHomIdeal R N).toIdeal (MvPolynomial.X j))
    (botHomIdeal R N).mk_X_mem_quotientGrading (botHomIdeal R N).iSup_basicOpen_eq_top 1

end ProjQuotient

/-! ### 2. Integral Closed Subschemes of `projectiveSpace K N` as `Proj P.quotientGrading` -/

section IntegralClosedSubscheme

private def mkBotGradedHom (K : Type u) [CommRing K] (N : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K →+*ᵍ
      (botHomIdeal K N).quotientGrading where
  toRingHom := Ideal.Quotient.mk (botHomIdeal K N).toIdeal
  map_mem {_ _} hx := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal K N).toIdeal hx

private lemma ker_eq_vanishingIdeal_of_isReduced {Z₀ X : Scheme.{u}} [IsReduced Z₀]
    (f : Z₀ ⟶ X) [IsClosedImmersion f] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal
      ⟨Set.range f, f.isClosedEmbedding.isClosed_range⟩ := by
  have hsupp : f.ker.support = ⟨Set.range f, f.isClosedEmbedding.isClosed_range⟩ := by
    ext x
    change x ∈ (f.ker.support : Set X) ↔ x ∈ Set.range f
    rw [f.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq]
  refine le_antisymm ?_
    (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f Set.Subset.rfl)
  calc f.ker ≤ f.ker.radical := f.ker.le_radical
    _ = Scheme.IdealSheafData.vanishingIdeal f.ker.support := f.ker.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          ⟨Set.range f, f.isClosedEmbedding.isClosed_range⟩ := by
      rw [hsupp]

private lemma range_projQuotientClosedImmersion_comap_point {K : Type u} [CommRing K] {N : ℕ}
    (η : projectiveSpace K N) :
    let P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
      η.asHomogeneousIdeal.comap (mkBotGradedHom K N)
    Set.range (projQuotientClosedImmersion P) = closure {η} := by
  intro P
  let B := botHomIdeal K N
  let f := botToQuotientGradedHom P
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f (botToQuotientGradedHom_surjective P)
  have hker : RingHom.ker f.toRingHom = η.asHomogeneousIdeal.toIdeal := by
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk P.toIdeal p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rfl
  let η' : Proj B.quotientGrading := η
  change Set.range (Proj.map f hf) = closure ({η'} : Set (Proj B.quotientGrading))
  ext x
  have hcl : η'.asHomogeneousIdeal ≤ x.asHomogeneousIdeal ↔
      x ∈ closure ({η'} : Set (Proj B.quotientGrading)) :=
    ProjectiveSpectrum.le_iff_mem_closure B.quotientGrading η' x
  rw [← hcl]
  constructor
  · rintro ⟨y, rfl⟩
    intro a ha
    have hfa : f a = 0 := RingHom.mem_ker.mp (hker.symm ▸ ha)
    change f a ∈ y.asHomogeneousIdeal.toIdeal
    rw [hfa]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hle
    have hker_le : RingHom.ker f.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := hker.le.trans hle
    have _ : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have hcomap : (x.asHomogeneousIdeal.toIdeal.map f.toRingHom).comap f.toRingHom =
        x.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.comap_map_of_surjective f.toRingHom (botToQuotientGradedHom_surjective P)]
      exact sup_eq_left.mpr hker_le
    let y : Proj P.quotientGrading :=
      { asHomogeneousIdeal := x.asHomogeneousIdeal.map f
        isPrime := Ideal.map_isPrime_of_surjective (botToQuotientGradedHom_surjective P) hker_le
        not_irrelevant_le := fun hirr ↦ x.not_irrelevant_le fun a ha ↦ by
          have hfa : f a ∈ HomogeneousIdeal.irrelevant P.quotientGrading := by
            rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at ha ⊢
            rw [← f.map_directSumDecompose, ha, map_zero]
          have hmem : f a ∈ x.asHomogeneousIdeal.toIdeal.map f.toRingHom := hirr hfa
          change a ∈ x.asHomogeneousIdeal.toIdeal
          rw [← hcomap]
          exact Ideal.mem_comap.mpr hmem }
    refine ⟨y, ?_⟩
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    exact hcomap

private lemma range_eq_closure_genericPoint {Y X : Scheme.{u}} [IrreducibleSpace Y]
    (i : Y ⟶ X) [IsClosedImmersion i] :
    Set.range i = closure {i (genericPoint Y)} := by
  refine Set.Subset.antisymm ?_
    (closure_minimal (Set.singleton_subset_iff.mpr ⟨genericPoint Y, rfl⟩)
      i.isClosedEmbedding.isClosed_range)
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ closure ({genericPoint Y} : Set Y) := by
    rw [genericPoint_spec Y]
    exact Set.mem_univ y
  have himg := image_closure_subset_closure_image i.continuous ⟨y, hy, rfl⟩
  simpa only [Set.image_singleton] using himg

/-- Every closed immersion `i : Y ⟶ projectiveSpace K N` from an integral scheme `Y` over a
commutative ring `K` is isomorphic to `Proj P.quotientGrading` for a homogeneous prime ideal
`P ⊂ K[X₀, …, X_N]`, compatibly with `projQuotientClosedImmersion P` and the tautological
twisting sheaf `𝒪(1)`. -/
theorem exists_iso_proj_quotientGrading_of_isIntegral
    {K : Type u} [CommRing K] {N : ℕ}
    {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ projectiveSpace K N) [IsClosedImmersion i] :
    ∃ (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
      (_ : P.toIdeal.IsPrime)
      (e : Y ≅ Proj P.quotientGrading),
      e.hom ≫ projQuotientClosedImmersion P = i ∧
      LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne K N)) =
        LineBundleClass.pullback e.hom (LineBundleClass.mk (projQuotientTwisting P 1)) := by
  let η : projectiveSpace K N := i (genericPoint Y)
  let P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
    η.asHomogeneousIdeal.comap (mkBotGradedHom K N)
  have hP : P.toIdeal.IsPrime := η.isPrime.comap (mkBotGradedHom K N).toRingHom
  have _ : IsDomain (MvPolynomial (Fin (N + 1)) K ⧸ P.toIdeal) :=
    Ideal.Quotient.isDomain P.toIdeal
  have _ : IsReduced (Proj P.quotientGrading) := Proj.isReduced P.quotientGrading
  have hrange : Set.range (projQuotientClosedImmersion P) = Set.range i :=
    (range_projQuotientClosedImmersion_comap_point η).trans (range_eq_closure_genericPoint i).symm
  have hker : (projQuotientClosedImmersion P).ker = i.ker := by
    rw [ker_eq_vanishingIdeal_of_isReduced (projQuotientClosedImmersion P),
      ker_eq_vanishingIdeal_of_isReduced i]
    congr 1
    exact SetLike.ext' hrange
  have _ : IsIso (IsClosedImmersion.lift (projQuotientClosedImmersion P) i hker.le) :=
    IsClosedImmersion.isIso_lift (projQuotientClosedImmersion P) i hker
  let e : Y ≅ Proj P.quotientGrading :=
    asIso (IsClosedImmersion.lift (projQuotientClosedImmersion P) i hker.le)
  have hcomm : e.hom ≫ projQuotientClosedImmersion P = i :=
    IsClosedImmersion.lift_fac (projQuotientClosedImmersion P) i hker.le
  refine ⟨P, hP, e, hcomm, ?_⟩
  rw [← hcomm, ← LineBundleClass.pullback_comp,
    pullback_projectiveSpaceTwistingOne_projQuotientClosedImmersion]

/-- `Spec K`-over variant of `exists_iso_proj_quotientGrading_of_isIntegral`, additionally
recording compatibility of `e : Y ≅ Proj P.quotientGrading` with the structure morphisms over
`Spec K` and an isomorphism of invertible sheaves for `𝒪(1)`. -/
theorem exists_iso_proj_quotientGrading_over_of_isIntegral
    {K : Type u} [CommRing K] {N : ℕ}
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (.of K))]
    (i : Y ⟶ projectiveSpace K N) [IsClosedImmersion i] [i.IsOver (Spec (.of K))] :
    ∃ (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
      (_ : P.toIdeal.IsPrime)
      (e : Y ≅ Proj P.quotientGrading),
      e.hom ≫ projQuotientClosedImmersion P = i ∧
      e.hom ≫ (Proj P.quotientGrading ↘ Spec (.of K)) = Y ↘ Spec (.of K) ∧
      Nonempty ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne K N) ≅
        (InvertibleSheaf.pullback e.hom).obj (projQuotientTwisting P 1)) := by
  obtain ⟨P, hP, e, hcomm, hpic⟩ := exists_iso_proj_quotientGrading_of_isIntegral i
  have hover : e.hom ≫ (Proj P.quotientGrading ↘ Spec (.of K)) = Y ↘ Spec (.of K) := by
    rw [← comp_over (projQuotientClosedImmersion P) (Spec (.of K)), ← Category.assoc, hcomm,
      comp_over]
  have hiso : Nonempty ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne K N) ≅
      (InvertibleSheaf.pullback e.hom).obj (projQuotientTwisting P 1)) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
      at hpic
    obtain ⟨φ⟩ := hpic
    exact ⟨ObjectProperty.isoMk (SheafOfModules.isInvertible Y) φ⟩
  exact ⟨P, hP, e, hcomm, hover, hiso⟩

end IntegralClosedSubscheme

/-! ### 3. Base Cases for Uniform Fujita Vanishing (`s = 0` and `s = 1`) -/

section BaseCases

/-- On an empty `Proj L.quotientGrading`, every quasi-coherent module has vanishing higher
cohomology `H^q = 0` for all `q > 0`. -/
theorem subsingleton_cohomology_proj_of_isEmpty {κ : Type u} [CommRing κ] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (h : IsEmpty (Proj L.quotientGrading))
    (M : (Proj L.quotientGrading).Modules) [M.IsQuasicoherent]
    {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology M q) := by
  have _ : IsAffine (Proj L.quotientGrading) := inferInstance
  rcases q with _ | n
  · exact absurd hq (lt_irrefl 0)
  · exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine M n

/-- If every coordinate `X_i` is nilpotent modulo `L`, then `Proj L.quotientGrading` is empty. -/
theorem isEmpty_proj_of_pow_eq_zero {κ : Type u} [CommRing κ] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (hpow : ∀ i : Fin (N + 1), ∃ m : ℕ,
      (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i)) ^ m = 0) :
    IsEmpty (Proj L.quotientGrading) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ (⨆ i : Fin (N + 1),
      Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i))) := by
    rw [L.iSup_basicOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨m, hm⟩ := hpow i
  have hmem : (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i)) ^ m ∈
      x.asHomogeneousIdeal.toIdeal := by
    rw [hm]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  exact hi (x.isPrime.mem_of_pow_mem m hmem)

/-- If `L.toIdeal = ⊤`, then `Proj L.quotientGrading` is empty. -/
theorem isEmpty_proj_of_eq_top {κ : Type u} [CommRing κ] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (hL : L.toIdeal = ⊤) :
    IsEmpty (Proj L.quotientGrading) :=
  isEmpty_proj_of_pow_eq_zero L fun i ↦ ⟨1, by
    rw [pow_one, Ideal.Quotient.eq_zero_iff_mem, hL]
    trivial⟩

/-- If `L.toIdeal = ⊤`, then `Proj L.quotientGrading` is affine. -/
theorem isAffine_proj_of_eq_top {κ : Type u} [CommRing κ] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (hL : L.toIdeal = ⊤) :
    IsAffine (Proj L.quotientGrading) := by
  have _ : IsEmpty (Proj L.quotientGrading) := isEmpty_proj_of_eq_top L hL
  infer_instance

/-- If every coordinate `X_i` has a power divisible by `y₀` modulo `L`, then the standard open
`D₊(y₀)` covers all of `Proj L.quotientGrading`. -/
theorem basicOpen_proj_eq_top_of_pow_mem_span {κ : Type u} [CommRing κ] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (y₀ : MvPolynomial (Fin (N + 1)) κ)
    (hpow : ∀ i : Fin (N + 1), ∃ (m : ℕ) (r : MvPolynomial (Fin (N + 1)) κ ⧸ L.toIdeal),
      (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i)) ^ m =
        Ideal.Quotient.mk L.toIdeal y₀ * r) :
    Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal y₀) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  intro hy₀
  have hx : x ∈ (⨆ i : Fin (N + 1),
      Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i))) := by
    rw [L.iSup_basicOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨m, r, hmr⟩ := hpow i
  have hmem : (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i)) ^ m ∈
      x.asHomogeneousIdeal.toIdeal := by
    rw [hmr]
    exact x.asHomogeneousIdeal.toIdeal.mul_mem_right r hy₀
  exact hi (x.isPrime.mem_of_pow_mem m hmem)

/-- If a degree-`1` form `y₀` divides a power of every coordinate `X_i` modulo `L`, then
`Proj L.quotientGrading` is affine (it equals the single standard affine chart `D₊(y₀)`). -/
theorem isAffine_proj_of_pow_mem_span {κ : Type u} [CommRing κ] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (y₀ : MvPolynomial (Fin (N + 1)) κ)
    (hy₀ : y₀ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ 1)
    (hpow : ∀ i : Fin (N + 1), ∃ (m : ℕ) (r : MvPolynomial (Fin (N + 1)) κ ⧸ L.toIdeal),
      (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i)) ^ m =
        Ideal.Quotient.mk L.toIdeal y₀ * r) :
    IsAffine (Proj L.quotientGrading) := by
  let U := Proj.basicOpen L.quotientGrading (Ideal.Quotient.mk L.toIdeal y₀)
  have hTop : U = ⊤ := basicOpen_proj_eq_top_of_pow_mem_span L y₀ hpow
  have _ : IsAffine (U : Scheme.{u}) := Proj.isAffineOpen_basicOpen L.quotientGrading
    (Ideal.Quotient.mk L.toIdeal y₀)
    (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hy₀) Nat.one_pos
  have _ : IsIso U.ι := by
    rw [hTop, ← Scheme.topIso_hom]
    infer_instance
  exact IsAffine.of_isIso (asIso U.ι).inv

/-- If a degree-`1` form `y₀` divides a power of every coordinate `X_i` modulo `L`, then every
quasi-coherent module on `Proj L.quotientGrading` has vanishing higher cohomology `H^q = 0` for
all `q > 0`. -/
theorem subsingleton_cohomology_proj_of_pow_mem_span {κ : Type u} [CommRing κ] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ))
    (y₀ : MvPolynomial (Fin (N + 1)) κ)
    (hy₀ : y₀ ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) κ 1)
    (hpow : ∀ i : Fin (N + 1), ∃ (m : ℕ) (r : MvPolynomial (Fin (N + 1)) κ ⧸ L.toIdeal),
      (Ideal.Quotient.mk L.toIdeal (MvPolynomial.X i)) ^ m =
        Ideal.Quotient.mk L.toIdeal y₀ * r)
    (M : (Proj L.quotientGrading).Modules) [M.IsQuasicoherent]
    {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology M q) := by
  have _ : IsAffine (Proj L.quotientGrading) := isAffine_proj_of_pow_mem_span L y₀ hy₀ hpow
  rcases q with _ | n
  · exact absurd hq (lt_irrefl 0)
  · exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine M n

end BaseCases

end AlgebraicGeometry

end
