module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import TauCeti.RingTheory.RegularLocalRing.Smooth
public import TauCeti.RingTheory.Smooth.Regular

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Over
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.StalkDifferentials
import TauCeti.RingTheory.Smooth.Field

/-!
# Smoothness over fields, generic regularity, and codimension one

This module compares the relative smooth locus with the regular locus for algebras and morphisms of
schemes, establishes generic regularity on arbitrary reduced rings and schemes without Noetherian
assumptions, and proves that the singular locus of a locally Noetherian normal scheme has
codimension at least two.

Over any regular scheme `S`, the relative smooth locus of a morphism locally of finite presentation
is contained in the regular locus. Over a field `k`, the smooth locus and regular locus agree at
every point whose residue field is formally smooth over `k`; in particular, over a perfect field
`k`, the two loci coincide globally and the regular locus of any finite-type algebra or locally
finite-type scheme over `k` is open.

Independently of any base field or Noetherian hypothesis, localizing a reduced commutative ring at
a minimal prime produces a field, whence every minimal prime lies in the regular locus and the
regular locus of any reduced ring or reduced scheme is dense. Finally, on a locally Noetherian
normal scheme, every point of specialization coheight at most `1` has a field or discrete valuation
ring stalk and therefore lies in the regular locus, so every singular point has coheight at least
`2`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smoothLocus_subset_regularLocus`: inclusion of the relative smooth
  locus in the regular locus over a regular base.
* `TauCeti.Excellence.smoothLocus_eq_regularLocus_of_perfectField` and
  `TauCeti.Excellence.isOpen_regularLocus_of_finiteType_of_perfectField`: comparison of smooth and
  regular loci for algebras over perfect fields and openness of the regular locus.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_mem_regularLocus`,
  `AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_regularLocus_of_perfectField`, and
  `AlgebraicGeometry.Scheme.Hom.isOpen_regularLocus_of_perfectField`: comparison of smooth and
  regular loci for schemes over fields and openness over perfect fields.
* `TauCeti.Excellence.isField_localization_of_mem_minimalPrimes`,
  `TauCeti.Excellence.mem_regularLocus_of_mem_minimalPrimes`, and
  `TauCeti.Excellence.dense_regularLocus_of_isReduced`: minimal-prime localizations and topological
  density of the regular locus of a reduced commutative ring.
* `AlgebraicGeometry.Scheme.isRegularLocalRing_stalk_genericPoint`,
  `AlgebraicGeometry.Scheme.genericPoint_mem_regularLocus`, and
  `AlgebraicGeometry.Scheme.dense_regularLocus_of_isReduced`: generic regularity of integral and
  reduced schemes.
* `AlgebraicGeometry.Scheme.mem_regularLocus_of_coheight_le_one` and
  `AlgebraicGeometry.Scheme.two_le_coheight_of_notMem_regularLocus`: regularity in codimension at
  most one and codimension bound for the singular locus on locally Noetherian normal schemes.
-/

public section

universe u

namespace TauCeti.Excellence

section SmoothLocus

/-- Over a perfect field `k`, the relative smooth locus of any `k`-algebra `A` essentially of
finite type coincides with `regularLocus A`. -/
theorem smoothLocus_eq_regularLocus_of_perfectField (k : Type*) [Field k] [PerfectField k]
    (A : Type*) [CommRing A] [Algebra k A] [Algebra.EssFiniteType k A] :
    Algebra.smoothLocus k A = regularLocus A :=
  (regularLocus_eq_smoothLocus k).symm

/-- For any algebra `A` of finite type over a perfect field `k`, the regular locus `regularLocus A`
is open in `PrimeSpectrum A`. -/
theorem isOpen_regularLocus_of_finiteType_of_perfectField (k : Type*) [Field k] [PerfectField k]
    (A : Type*) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    IsOpen (regularLocus A) := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [← smoothLocus_eq_regularLocus_of_perfectField k A]
  exact Algebra.isOpen_smoothLocus

end SmoothLocus

section MinimalPrimes

/-- Localizing a reduced commutative ring `R` at any minimal prime `q` yields a field. -/
theorem isField_localization_of_mem_minimalPrimes {R : Type*} [CommRing R] [IsReduced R]
    {q : Ideal R} (hq : q ∈ minimalPrimes R) :
    let := hq.isPrime
    IsField (Localization.AtPrime q) := by
  let := hq.isPrime
  have : Ring.KrullDimLE 0 (Localization.AtPrime q) := .of_isLocalization q hq _
  exact Ring.KrullDimLE.isField_of_isReduced

/-- Every minimal prime of a reduced commutative ring `R` belongs to `regularLocus R`. -/
theorem mem_regularLocus_of_mem_minimalPrimes {R : Type*} [CommRing R] [IsReduced R]
    {q : PrimeSpectrum R} (hq : q.asIdeal ∈ minimalPrimes R) : q ∈ regularLocus R := by
  have hfield : IsField (Localization.AtPrime q.asIdeal) :=
    isField_localization_of_mem_minimalPrimes hq
  have : IsPrincipalIdealRing (Localization.AtPrime q.asIdeal) := hfield.isPrincipalIdealRing
  have : IsDomain (Localization.AtPrime q.asIdeal) := hfield.isDomain
  exact mem_regularLocus.mpr inferInstance

/-- The regular locus of any reduced commutative ring `R` (without Noetherian assumptions) is
topologically dense in `PrimeSpectrum R`. -/
theorem dense_regularLocus_of_isReduced (R : Type*) [CommRing R] [IsReduced R] :
    Dense (regularLocus R) := by
  refine dense_iff_inter_open.mpr fun U hU ⟨p, hpU⟩ ↦ ?_
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p.asIdeal)
  have hspec : (⟨q, hq.isPrime⟩ : PrimeSpectrum R) ⤳ p :=
    (PrimeSpectrum.le_iff_specializes _ _).mp hqp
  exact ⟨⟨q, hq.isPrime⟩, hspec.mem_open hU hpU, mem_regularLocus_of_mem_minimalPrimes hq⟩

end MinimalPrimes

end TauCeti.Excellence

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

/-- For a morphism `f : X ⟶ S` locally of finite presentation into a regular scheme `S`, the
relative smooth locus `f.smoothLocus` is contained in `X.regularLocus`. -/
theorem smoothLocus_subset_regularLocus {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [TauCeti.AlgebraicGeometry.IsRegular S] :
    (f.smoothLocus : Set X) ⊆ X.regularLocus := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hreg : TauCeti.AlgebraicGeometry.IsRegular (f.smoothLocus : Scheme.{u}) :=
    .of_smooth (f.smoothLocus.ι ≫ f)
  exact (Scheme.isRegular_opens_iff_subset_regularLocus f.smoothLocus).mp hreg

/-- For a morphism `f : X ⟶ Spec k` locally of finite presentation over a field `k` and a point
`x : X` whose residue-field map `f.residueFieldMap x` is formally smooth, `x` lies in
`f.smoothLocus` if and only if `x` lies in `X.regularLocus`. -/
theorem mem_smoothLocus_iff_mem_regularLocus {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f] {x : X}
    (hx : (f.residueFieldMap x).hom.FormallySmooth) :
    x ∈ (f.smoothLocus : Set X) ↔ x ∈ X.regularLocus := by
  have : (f x).asIdeal.IsPrime := (f x).isPrime
  let K' := ↥((Spec (.of k)).presheaf.stalk (f x))
  let S := ↥(X.presheaf.stalk x)
  let e₀ : k ≃+* Localization.AtPrime (f x).asIdeal :=
    (IsLocalization.atUnits k (f x).asIdeal.primeCompl fun a ha ↦
      isUnit_iff_ne_zero.mpr fun h ↦ ha (h ▸ (f x).asIdeal.zero_mem)).toRingEquiv
  let e : k ≃+* K' :=
    e₀.trans (Spec.stalkIso (.of k) (f x)).symm.commRingCatIsoToRingEquiv
  let : Field K' := (e.symm.isField (Field.toIsField k)).toField
  have hiso : IsIso ((Spec (.of k)).residue (f x)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨((Spec (.of k)).residue (f x)).hom.injective, (Spec (.of k)).residue_surjective (f x)⟩
  let := (f.stalkMap x).hom.toAlgebra
  have : Algebra.EssFiniteType K' S := LocallyOfFiniteType.stalkMap f x
  have hres : Algebra.FormallySmooth K' (IsLocalRing.ResidueField S) := by
    have hcomp : (((Spec (.of k)).residue (f x)) ≫ f.residueFieldMap x).hom.FormallySmooth :=
      (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
        ((Spec (.of k)).residue (f x)) (f.residueFieldMap x)).mpr hx
    rw [Scheme.residue_residueFieldMap f x] at hcomp
    have halg : (f.stalkMap x ≫ X.residue x).hom = algebraMap K' (IsLocalRing.ResidueField S) :=
      (IsScalarTower.algebraMap_eq K' S (IsLocalRing.ResidueField S)).symm
    rw [CommRingCat.hom_comp] at halg
    exact RingHom.formallySmooth_algebraMap.mp (halg ▸ hcomp)
  rw [SetLike.mem_coe, f.mem_smoothLocus, Scheme.mem_regularLocus]
  refine ⟨fun hf ↦ ?_, fun hreg ↦ ?_⟩
  · have : Algebra.FormallySmooth K' S := RingHom.formallySmooth_algebraMap.mp hf
    exact TauCeti.IsRegularLocalRing.of_formallySmooth (R := K')
  · exact RingHom.formallySmooth_algebraMap.mpr
      (TauCeti.formallySmooth_of_isRegularLocalRing (k := K') (S := S))

/-- Over a perfect field `k`, the relative smooth locus of any morphism `f : X ⟶ Spec k` locally
of finite presentation coincides with `X.regularLocus`. -/
theorem smoothLocus_eq_regularLocus_of_perfectField {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f] :
    (f.smoothLocus : Set X) = X.regularLocus := by
  ext x
  refine f.mem_smoothLocus_iff_mem_regularLocus ?_
  let φ := (Spec.residueFieldIsoOfField (f x)).inv ≫ f.residueFieldMap x
  let := φ.hom.toAlgebra
  have hφ : φ.hom.FormallySmooth :=
    RingHom.formallySmooth_algebraMap.mpr
      (TauCeti.formallySmooth_of_perfectField (K := k) (L := X.residueField x))
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (Spec.residueFieldIsoOfField (f x)).inv (f.residueFieldMap x)).mp hφ

/-- For any scheme `X` locally of finite type over a perfect field `k`, the regular locus
`X.regularLocus` is open in `X`. -/
theorem isOpen_regularLocus_of_perfectField {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    IsOpen X.regularLocus := by
  rw [← f.smoothLocus_eq_regularLocus_of_perfectField]
  exact f.smoothLocus.isOpen

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

section GenericDensity

/-- The stalk at the generic point of any integral scheme `X` is a regular local ring. -/
@[simp]
instance isRegularLocalRing_stalk_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    IsRegularLocalRing (X.presheaf.stalk (genericPoint X)) := by
  have hdim : Ring.KrullDimLE 0 (X.presheaf.stalk (genericPoint X)) :=
    krullDimLE_of_coheight_le
      (Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint).le
  have hfield : IsField (X.presheaf.stalk (genericPoint X)) :=
    Ring.KrullDimLE.isField_of_isReduced
  have : IsPrincipalIdealRing (X.presheaf.stalk (genericPoint X)) := hfield.isPrincipalIdealRing
  have : IsDomain (X.presheaf.stalk (genericPoint X)) := hfield.isDomain
  infer_instance

/-- The generic point of any integral scheme `X` belongs to `X.regularLocus`. -/
theorem genericPoint_mem_regularLocus (X : Scheme.{u}) [IsIntegral X] :
    genericPoint X ∈ X.regularLocus :=
  mem_regularLocus.mpr inferInstance

/-- The regular locus of any reduced scheme `X` (without Noetherian assumptions) is topologically
dense in `X`. -/
theorem dense_regularLocus_of_isReduced (X : Scheme.{u}) [IsReduced X] :
    Dense X.regularLocus := by
  refine dense_iff_inter_open.mpr fun U hU ⟨y, hyU⟩ ↦ ?_
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨U, hU⟩) hyU
  let W : Set (Spec Γ(X, V)) := hV.fromSpec ⁻¹' U
  have hW : IsOpen W := hU.preimage hV.fromSpec.continuous
  have hWne : W.Nonempty := ⟨hV.primeIdealOf ⟨y, hyV⟩, by
    change hV.fromSpec (hV.primeIdealOf ⟨y, hyV⟩) ∈ U
    rw [hV.fromSpec_primeIdealOf]
    exact hyU⟩
  obtain ⟨q, hqW, hqReg⟩ :=
    (TauCeti.Excellence.dense_regularLocus_of_isReduced Γ(X, V)).inter_open_nonempty W hW hWne
  refine ⟨hV.fromSpec q, hqW, ?_⟩
  rwa [← preimage_fromSpec_regularLocus hV] at hqReg

end GenericDensity

section NormalCodimension

/-- On a locally Noetherian normal scheme `X`, every point `x : X` of specialization coheight at
most `1` belongs to `X.regularLocus`. -/
theorem mem_regularLocus_of_coheight_le_one {X : Scheme.{u}} [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {x : X} (hx : Order.coheight x ≤ 1) :
    x ∈ X.regularLocus := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr hx
  have : IsPrincipalIdealRing (X.presheaf.stalk x) := by
    by_cases hfield : IsField (X.presheaf.stalk x)
    · exact hfield.isPrincipalIdealRing
    · exact (IsDiscreteValuationRing.of_krullDimLE_one hfield).toIsPrincipalIdealRing
  exact mem_regularLocus.mpr inferInstance

/-- On a locally Noetherian normal scheme `X`, every singular point `x ∉ X.regularLocus` has
specialization coheight at least `2`. -/
theorem two_le_coheight_of_notMem_regularLocus {X : Scheme.{u}} [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {x : X} (hx : x ∉ X.regularLocus) :
    2 ≤ Order.coheight x := by
  have hlt : 1 < Order.coheight x :=
    lt_of_not_ge fun hle ↦ hx (mem_regularLocus_of_coheight_le_one hle)
  exact Order.add_one_le_of_lt hlt

end NormalCodimension

end AlgebraicGeometry.Scheme
