module

public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus

/-!
# The regular locus of commutative rings and schemes

This module extends the ring-level regular locus `TauCeti.Excellence.regularLocus` with
localization, principal-open, generization-stability, maximal-ideal, and reducedness properties,
and defines the scheme-level regular locus `AlgebraicGeometry.Scheme.regularLocus` as the set of
points `x : X` whose stalk `𝒪_{X,x}` is a regular local ring.

On any scheme `X`, we identify the pullback of `X.regularLocus` along affine open immersions
`Spec Γ(X, U) ⟶ X` with `TauCeti.Excellence.regularLocus Γ(X, U)`, relate global and open-subscheme
regularity (`TauCeti.AlgebraicGeometry.IsRegular`) to `X.regularLocus`, prove stability under
generization via `TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes`, and deduce
closed-point criteria for global regularity on Jacobson and quasi-compact schemes.

## Main declarations

* `TauCeti.Excellence.comap_preimage_regularLocus_of_isLocalization`: localization identifies the
  regular locus with the preimage under `PrimeSpectrum.comap`.
* `TauCeti.Excellence.basicOpen_subset_regularLocus_of_isRegularRing` and
  `TauCeti.Excellence.basicOpen_subset_regularLocus_iff`: inclusion of `D(f)` in `regularLocus R`
  versus regularity of `Localization.Away f`.
* `TauCeti.Excellence.mem_regularLocus_of_le`,
  `TauCeti.Excellence.stableUnderGeneralization_regularLocus`, and
  `TauCeti.Excellence.stableUnderSpecialization_compl_regularLocus`: stability of the ring regular
  locus under generization.
* `TauCeti.Excellence.regularLocus_eq_univ_iff_forall_isMaximal` and
  `TauCeti.Excellence.isReduced_of_regularLocus_eq_univ`: maximal-ideal characterization and
  reducedness without Noetherian hypotheses.
* `AlgebraicGeometry.Scheme.regularLocus`: the set of points `x : X` with `IsRegularLocalRing`
  stalk `𝒪_{X,x}`.
* 
  `AlgebraicGeometry.Scheme.preimage_fromSpec_regularLocus`, and
  `AlgebraicGeometry.Scheme.mem_regularLocus_iff_primeIdealOf_mem`: compatibility with `Spec` and
  affine opens.
* 
  `AlgebraicGeometry.Scheme.isRegular_opens_iff_subset_regularLocus`, and
  `AlgebraicGeometry.Scheme.isRegular_of_isOpen_regularLocus`: global and open-subscheme regularity
  on locally Noetherian schemes.
* `AlgebraicGeometry.Scheme.mem_regularLocus_of_specializes`,
  `AlgebraicGeometry.Scheme.stableUnderGeneralization_regularLocus`, and
  `AlgebraicGeometry.Scheme.stableUnderSpecialization_compl_regularLocus`: stability of the scheme
  regular locus under generization.
* `AlgebraicGeometry.Scheme.regularLocus_eq_univ_iff_closedPoints_subset_of_jacobsonSpace`,
  `AlgebraicGeometry.Scheme.regularLocus_eq_univ_iff_closedPoints_subset_of_compactSpace`,
  `AlgebraicGeometry.Scheme.isRegular_iff_closedPoints_of_jacobsonSpace`, and
  `AlgebraicGeometry.Scheme.isRegular_iff_closedPoints_of_compactSpace`: closed-point criteria for
  global regularity.
* `AlgebraicGeometry.Scheme.exists_mem_regularLocus_spec_int` and
  `AlgebraicGeometry.Scheme.exists_notMem_regularLocus_spec_trivSqZeroExt`: domain-authentic
  non-vacuity and non-tautology witnesses.
-/

public section

universe u

namespace TauCeti.Excellence

section Localization

variable {R : Type*} [CommRing R]

/-- If `S` is a localization of `R` at a submonoid `M`, then the preimage of `regularLocus R`
under `PrimeSpectrum.comap (algebraMap R S)` is `regularLocus S`. -/
theorem comap_preimage_regularLocus_of_isLocalization (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] :
    PrimeSpectrum.comap (algebraMap R S) ⁻¹' regularLocus R = regularLocus S := by
  ext q
  have : IsLocalization.AtPrime (Localization.AtPrime q.asIdeal)
      (PrimeSpectrum.comap (algebraMap R S) q).asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime q.asIdeal) q.asIdeal
  rw [Set.mem_preimage,
    mem_regularLocus_iff_of_isLocalization (Localization.AtPrime q.asIdeal),
    mem_regularLocus]

/-- If `Localization.Away f` is a regular ring, then the principal open `D(f)` is contained in
`regularLocus R`. -/
theorem basicOpen_subset_regularLocus_of_isRegularRing {f : R}
    [IsRegularRing (Localization.Away f)] :
    (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ regularLocus R := by
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f, Set.range_subset_iff]
  intro q
  change q ∈ PrimeSpectrum.comap (algebraMap R (Localization.Away f)) ⁻¹' regularLocus R
  rw [comap_preimage_regularLocus_of_isLocalization (.powers f) (Localization.Away f),
    regularLocus_eq_univ]
  exact Set.mem_univ q

/-- Over a Noetherian ring `R`, the principal open `D(f)` is contained in `regularLocus R` if and
only if `Localization.Away f` is a regular ring. -/
theorem basicOpen_subset_regularLocus_iff [IsNoetherianRing R] {f : R} :
    (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ regularLocus R ↔
      IsRegularRing (Localization.Away f) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ basicOpen_subset_regularLocus_of_isRegularRing⟩
  have : IsNoetherianRing (Localization.Away f) :=
    IsLocalization.isNoetherianRing (.powers f) (Localization.Away f) inferInstance
  rw [← regularLocus_eq_univ_iff,
    ← comap_preimage_regularLocus_of_isLocalization (.powers f) (Localization.Away f)]
  refine Set.eq_univ_of_forall fun q ↦ h ?_
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
  exact ⟨q, rfl⟩

end Localization

section Generization

variable {R : Type*} [CommRing R]

/-- The regular locus of a commutative ring is downward-closed under prime inclusion: if `q ⊆ p`
and `R_p` is regular, then `R_q` is a localization of `R_p` and hence regular. -/
theorem mem_regularLocus_of_le {q p : PrimeSpectrum R} (hqp : q.asIdeal ≤ p.asIdeal)
    (hp : p ∈ regularLocus R) : q ∈ regularLocus R := by
  rw [mem_regularLocus] at hp ⊢
  let S := Localization.AtPrime p.asIdeal
  let T := Localization.AtPrime q.asIdeal
  have hle : p.asIdeal.primeCompl ≤ q.asIdeal.primeCompl := fun _ hs hq ↦ hs (hqp hq)
  let : Algebra S T :=
    IsLocalization.localizationAlgebraOfSubmonoidLe S T p.asIdeal.primeCompl q.asIdeal.primeCompl
      hle
  have : IsScalarTower R S T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le S T p.asIdeal.primeCompl
      q.asIdeal.primeCompl hle
  have : IsLocalization (q.asIdeal.primeCompl.map (algebraMap R S)) T :=
    IsLocalization.isLocalization_of_submonoid_le S T p.asIdeal.primeCompl q.asIdeal.primeCompl hle
  have : IsRegularRing S := inferInstance
  have : IsRegularRing T :=
    TauCeti.IsRegularRing.of_isLocalization (q.asIdeal.primeCompl.map (algebraMap R S)) T
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing T

variable (R) in
/-- The regular locus of any commutative ring is stable under generalization in `Spec R`. -/
theorem stableUnderGeneralization_regularLocus :
    StableUnderGeneralization (regularLocus R) :=
  fun _ _ hyx hx ↦ mem_regularLocus_of_le ((PrimeSpectrum.le_iff_specializes _ _).mpr hyx) hx

variable (R) in
/-- The singular locus `(regularLocus R)ᶜ` of any commutative ring is stable under specialization
in `Spec R`. -/
theorem stableUnderSpecialization_compl_regularLocus :
    StableUnderSpecialization (regularLocus R)ᶜ :=
  (stableUnderGeneralization_regularLocus R).compl

variable (R) in
/-- For any commutative ring `R` (without Noetherian assumptions), every prime lies in the regular
locus if and only if the localization at every maximal ideal is a regular local ring. -/
theorem regularLocus_eq_univ_iff_forall_isMaximal :
    regularLocus R = Set.univ ↔
      ∀ (m : Ideal R) [m.IsMaximal], IsRegularLocalRing (Localization.AtPrime m) := by
  refine ⟨fun h m hm ↦ mem_regularLocus.mp (Set.eq_univ_iff_forall.mp h ⟨m, hm.isPrime⟩),
    fun h ↦ ?_⟩
  refine Set.eq_univ_of_forall fun q ↦ ?_
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  exact mem_regularLocus_of_le (p := ⟨m, hm.isPrime⟩) hqm (mem_regularLocus.mpr (h m))

/-- Any commutative ring whose regular locus is all of `Spec R` is reduced. -/
theorem isReduced_of_regularLocus_eq_univ (h : regularLocus R = Set.univ) : IsReduced R := by
  refine isReduced_ofLocalizationMaximal R fun m hm ↦ ?_
  have : IsRegularLocalRing (Localization.AtPrime m) :=
    mem_regularLocus.mp (Set.eq_univ_iff_forall.mp h ⟨m, hm.isPrime⟩)
  infer_instance

end Generization

end TauCeti.Excellence

namespace AlgebraicGeometry.Scheme

open CategoryTheory TopologicalSpace

section Basic

/-- Explicit set-builder characterization of `AlgebraicGeometry.Scheme.regularLocus`. -/
theorem regularLocus_def (X : Scheme.{u}) :
    X.regularLocus = {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
  ext x; exact mem_regularLocus

/-- An empty scheme has empty regular locus. -/
@[simp]
theorem regularLocus_eq_empty_of_isEmpty (X : Scheme.{u}) [IsEmpty X] : X.regularLocus = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- For an affine open `U` of a scheme `X`, pulling back `X.regularLocus` along `hU.fromSpec`
recovers the ring-theoretic regular locus of `Γ(X, U)`. -/
theorem preimage_fromSpec_regularLocus {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ⁻¹' X.regularLocus = TauCeti.Excellence.regularLocus Γ(X, U) := by
  rw [← regularLocus_Spec]
  ext p
  rw [Set.mem_preimage, mem_regularLocus, mem_regularLocus]
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion hU.fromSpec p

/-- A point `x` in an affine open `U` of `X` belongs to `X.regularLocus` if and only if its
associated prime `hU.primeIdealOf ⟨x, hx⟩` belongs to `TauCeti.Excellence.regularLocus Γ(X, U)`. -/
theorem mem_regularLocus_iff_primeIdealOf_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) :
    x ∈ X.regularLocus ↔
      hU.primeIdealOf ⟨x, hx⟩ ∈ TauCeti.Excellence.regularLocus Γ(X, U) := by
  change (⟨x, hx⟩ : U).val ∈ X.regularLocus ↔ _
  rw [← hU.fromSpec_primeIdealOf ⟨x, hx⟩]
  exact Set.ext_iff.mp (preimage_fromSpec_regularLocus hU) (hU.primeIdealOf ⟨x, hx⟩)

/-- Any scheme whose regular locus is the entire underlying space is reduced. -/
theorem isReduced_of_regularLocus_eq_univ {X : Scheme.{u}} (h : X.regularLocus = Set.univ) :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x ↦ by
    have : IsRegularLocalRing (X.presheaf.stalk x) :=
      mem_regularLocus.mp (h.symm ▸ Set.mem_univ x)
    infer_instance
  exact isReduced_of_isReduced_stalk X

end Basic

section LocallyNoetherian

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- On a locally Noetherian scheme `X`, an open subscheme `U` is regular if and only if its
underlying set is contained in `X.regularLocus`. -/
theorem isRegular_opens_iff_subset_regularLocus (U : X.Opens) :
    TauCeti.AlgebraicGeometry.IsRegular (U : Scheme.{u}) ↔ (U : Set X) ⊆ X.regularLocus := by
  have : IsLocallyNoetherian (U : Scheme.{u}) := isLocallyNoetherian_of_isOpenImmersion U.ι
  rw [show TauCeti.AlgebraicGeometry.IsRegular (U : Scheme.{u}) ↔
      (U : Scheme.{u}).regularLocus = Set.univ from
    ⟨fun _ ↦ regularLocus_eq_univ, fun h ↦ ⟨fun x ↦ (mem_regularLocus).mp (h ▸ trivial)⟩⟩,
    Set.eq_univ_iff_forall]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · have hU :=
      (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι ⟨x, hx⟩).mpr
        (mem_regularLocus.mp (h ⟨x, hx⟩))
    rw [Scheme.Opens.ι_apply] at hU
    exact mem_regularLocus.mpr hU
  · have hx : U.ι x ∈ X.regularLocus := (Scheme.Opens.ι_apply U x).symm ▸ h x.property
    exact mem_regularLocus.mpr
      ((TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι x).mp
        (mem_regularLocus.mp hx))

/-- If the regular locus of a locally Noetherian scheme `X` is open, then the corresponding open
subscheme is regular. -/
theorem isRegular_of_isOpen_regularLocus (h : IsOpen X.regularLocus) :
    TauCeti.AlgebraicGeometry.IsRegular (⟨X.regularLocus, h⟩ : X.Opens) :=
  (isRegular_opens_iff_subset_regularLocus ⟨X.regularLocus, h⟩).mpr Set.Subset.rfl

end LocallyNoetherian

section GenerizationAndClosedPoints

/-- If `x ⤳ y` on a scheme `X` and `y ∈ X.regularLocus`, then `x ∈ X.regularLocus`: the stalk
`𝒪_{X,x}` is a prime localization of the regular local ring `𝒪_{X,y}`. -/
theorem mem_regularLocus_of_specializes {X : Scheme.{u}} {x y : X} (h : x ⤳ y)
    (hy : y ∈ X.regularLocus) : x ∈ X.regularLocus := by
  rw [mem_regularLocus] at hy ⊢
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let 𝔮 : PrimeSpectrum (X.presheaf.stalk y) :=
    ⟨(IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom,
      inferInstance⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) 𝔮.asIdeal :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes h
  have h𝔮 : 𝔮 ∈ TauCeti.Excellence.regularLocus (X.presheaf.stalk y) := by
    rw [TauCeti.Excellence.regularLocus_eq_univ]
    exact Set.mem_univ 𝔮
  exact (TauCeti.Excellence.mem_regularLocus_iff_of_isLocalization (X.presheaf.stalk x)).mp h𝔮

/-- The regular locus of any scheme is stable under generalization. -/
theorem stableUnderGeneralization_regularLocus (X : Scheme.{u}) :
    StableUnderGeneralization X.regularLocus :=
  fun _ _ hyx hx ↦ mem_regularLocus_of_specializes hyx hx

/-- The singular locus `(X.regularLocus)ᶜ` of any scheme is stable under specialization. -/
theorem stableUnderSpecialization_compl_regularLocus (X : Scheme.{u}) :
    StableUnderSpecialization (X.regularLocus)ᶜ :=
  (stableUnderGeneralization_regularLocus X).compl

/-- On a Jacobson scheme `X`, the regular locus is the entire scheme if and only if every closed
point lies in the regular locus. -/
theorem regularLocus_eq_univ_iff_closedPoints_subset_of_jacobsonSpace {X : Scheme.{u}}
    [JacobsonSpace X] :
    X.regularLocus = Set.univ ↔ closedPoints X ⊆ X.regularLocus := by
  refine ⟨fun h ↦ h ▸ Set.subset_univ _, fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨y, hyx, hyc⟩ :=
    nonempty_inter_closedPoints ⟨x, subset_closure (Set.mem_singleton x)⟩
      isClosed_closure.isLocallyClosed
  exact mem_regularLocus_of_specializes (specializes_iff_mem_closure.mpr hyx) (h hyc)

/-- On a quasi-compact scheme `X`, the regular locus is the entire scheme if and only if every
closed point lies in the regular locus. -/
theorem regularLocus_eq_univ_iff_closedPoints_subset_of_compactSpace {X : Scheme.{u}}
    [CompactSpace X] :
    X.regularLocus = Set.univ ↔ closedPoints X ⊆ X.regularLocus := by
  refine ⟨fun h ↦ h ▸ Set.subset_univ _, fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨y, hyx, hyc⟩ :=
    isClosed_closure.exists_closed_singleton ⟨x, subset_closure (Set.mem_singleton x)⟩
  exact mem_regularLocus_of_specializes (specializes_iff_mem_closure.mpr hyx) (h hyc)

/-- A locally Noetherian Jacobson scheme is regular if and only if every closed point lies in its
regular locus. -/
theorem isRegular_iff_closedPoints_of_jacobsonSpace {X : Scheme.{u}} [IsLocallyNoetherian X]
    [JacobsonSpace X] :
    TauCeti.AlgebraicGeometry.IsRegular X ↔ closedPoints X ⊆ X.regularLocus := by
  rw [show TauCeti.AlgebraicGeometry.IsRegular X ↔ X.regularLocus = Set.univ from
    ⟨fun _ ↦ regularLocus_eq_univ, fun h ↦ ⟨fun x ↦ (mem_regularLocus).mp (h ▸ trivial)⟩⟩,
    regularLocus_eq_univ_iff_closedPoints_subset_of_jacobsonSpace]

/-- A locally Noetherian quasi-compact scheme is regular if and only if every closed point lies in
its regular locus. -/
theorem isRegular_iff_closedPoints_of_compactSpace {X : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] :
    TauCeti.AlgebraicGeometry.IsRegular X ↔ closedPoints X ⊆ X.regularLocus := by
  rw [show TauCeti.AlgebraicGeometry.IsRegular X ↔ X.regularLocus = Set.univ from
    ⟨fun _ ↦ regularLocus_eq_univ, fun h ↦ ⟨fun x ↦ (mem_regularLocus).mp (h ▸ trivial)⟩⟩,
    regularLocus_eq_univ_iff_closedPoints_subset_of_compactSpace]

end GenerizationAndClosedPoints

section Witnesses

/-- Non-vacuity witness: the prime spectrum of `ℤ` has points in its regular locus. -/
theorem exists_mem_regularLocus_spec_int :
    ∃ x : Spec (.of ℤ), x ∈ (Spec (.of ℤ)).regularLocus := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum ℤ))
  refine ⟨x, ?_⟩
  rw [regularLocus_Spec, TauCeti.Excellence.regularLocus_eq_univ]
  exact Set.mem_univ x

/-- Non-tautology witness: the prime spectrum of the dual numbers `ℚ[ε]/(ε²)` has points outside
its regular locus. -/
theorem exists_notMem_regularLocus_spec_trivSqZeroExt :
    ∃ x : Spec (.of (TrivSqZeroExt ℚ ℚ)),
      x ∉ (Spec (.of (TrivSqZeroExt ℚ ℚ))).regularLocus := by
  have : Nontrivial (TrivSqZeroExt ℚ ℚ) := TrivSqZeroExt.fst_surjective.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum (TrivSqZeroExt ℚ ℚ)))
  refine ⟨x, ?_⟩
  rw [regularLocus_Spec, TauCeti.Excellence.regularLocus_trivSqZeroExt_eq_empty]
  exact Set.notMem_empty x

end Witnesses

end AlgebraicGeometry.Scheme
