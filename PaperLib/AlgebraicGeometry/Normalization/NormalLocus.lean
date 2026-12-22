module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import PaperLib.RingTheory.Localization.Normalization
public import TauCeti.RingTheory.Japanese

import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Localization.Reduced

/-!
# The normal locus of commutative rings and schemes

This module develops the ring-level normal locus `Ring.normalLocus` and the scheme-level normal
locus `AlgebraicGeometry.Scheme.normalLocus`, together with their functoriality, generization
stability, conductor-complement description, openness criteria, and étale descent.

For a commutative ring `R`, `Ring.normalLocus R` consists of those prime ideals `p` whose
localization `Localization.AtPrime p.asIdeal` is an integrally closed domain. Without any
Noetherian assumptions, `Ring.normalLocus R` contains `TauCeti.Excellence.regularLocus R`,
commutes with localization along `PrimeSpectrum.comap`, is stable under generization in
`PrimeSpectrum R`, and equals `Set.univ` if and only if `Spec R` is a normal scheme (equivalently,
every localization at a maximal ideal is an integrally closed domain). When `R` is an N-1 domain
(with no Noetherian hypothesis) or a reduced Noetherian N-1 commutative ring, `Ring.normalLocus R`
coincides with the complement of `PrimeSpectrum.zeroLocus (Ring.conductorIdeal R)` and is therefore
Zariski-open.

For a scheme `X`, `X.normalLocus` is the set of points `x : X` whose stalk `𝒪_{X,x}` is an
integrally closed domain. We identify `X.normalLocus` on affine schemes and affine open subschemes
with `Ring.normalLocus`, show that `X.regularLocus ⊆ X.normalLocus` with equality on locally
Noetherian schemes of Krull dimension at most `1`, prove stability under generization and closed-
point criteria on Jacobson and quasi-compact schemes, establish invariance and descent of
normality and openness along open immersions, open covers, flat morphisms, and étale morphisms,
prove generic normality and topological density on reduced schemes, and exhibit domain-authentic
nontrivial witnesses on `Spec ℤ` and on the split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)`.

## Main declarations

* `Ring.normalLocus`, `Ring.normalLocus_def`, `Ring.mem_normalLocus_iff`,
  `Ring.mem_normalLocus_iff_of_isLocalization`, and `Ring.mem_normalLocus_iff_of_isDomain`:
  definition and stalk/localization characterizations of the ring normal locus.
* `Ring.normalLocus_ringEquiv`, `Ring.regularLocus_subset_normalLocus`,
  `Ring.comap_preimage_normalLocus_of_isLocalization`, and `Ring.basicOpen_subset_normalLocus_iff`:
  isomorphism invariance, regular-locus inclusion, localization pullback, and principal-open
  normality criterion.
* `Ring.mem_normalLocus_of_le`, `Ring.stableUnderGeneralization_normalLocus`,
  `Ring.stableUnderSpecialization_compl_normalLocus`, `Ring.normalLocus_eq_univ_iff`,
  `Ring.normalLocus_eq_univ_iff_forall_isMaximal`, and `Ring.isReduced_of_normalLocus_eq_univ`:
  unconditional generization stability, global normality, maximal-ideal criterion, and reducedness.
* `Ring.normalLocus_eq_compl_zeroLocus_conductorIdeal_of_isDomain`,
  `Ring.normalLocus_eq_compl_zeroLocus_conductorIdeal`,
  `Ring.isOpen_normalLocus_of_isDomain_of_isN1`, and
  `Ring.isOpen_normalLocus_of_isReduced_of_isN1`: exact conductor-complement formulas and Zariski
  openness of the normal locus.
* `AlgebraicGeometry.Scheme.normalLocus`, `AlgebraicGeometry.Scheme.normalLocus_def`,
  `AlgebraicGeometry.Scheme.mem_normalLocus_iff`,
  `AlgebraicGeometry.Scheme.regularLocus_subset_normalLocus`, and
  `AlgebraicGeometry.Scheme.normalLocus_eq_regularLocus_of_topologicalKrullDim_le_one`:
  scheme-level normal locus and comparison with the regular locus.
* `AlgebraicGeometry.Scheme.normalLocus_Spec`,
  `AlgebraicGeometry.Scheme.preimage_fromSpec_normalLocus`,
  `AlgebraicGeometry.Scheme.mem_normalLocus_iff_primeIdealOf_mem`,
  `AlgebraicGeometry.Scheme.normalLocus_eq_univ_iff`,
  `AlgebraicGeometry.Scheme.isNormalScheme_opens_iff_subset_normalLocus`, and
  `AlgebraicGeometry.Scheme.isNormalScheme_of_isOpen_normalLocus`: compatibility with `Spec`,
  affine opens, and open subschemes.
* `AlgebraicGeometry.Scheme.mem_normalLocus_of_specializes`,
  `AlgebraicGeometry.Scheme.stableUnderGeneralization_normalLocus`,
  `AlgebraicGeometry.Scheme.stableUnderSpecialization_compl_normalLocus`,
  `AlgebraicGeometry.Scheme.normalLocus_eq_univ_iff_closedPoints_subset_of_jacobsonSpace`,
  `AlgebraicGeometry.Scheme.normalLocus_eq_univ_iff_closedPoints_subset_of_compactSpace`,
  `AlgebraicGeometry.Scheme.isNormalScheme_iff_closedPoints_of_jacobsonSpace`, and
  `AlgebraicGeometry.Scheme.isNormalScheme_iff_closedPoints_of_compactSpace`: generization
  stability and closed-point criteria on schemes.
* `AlgebraicGeometry.Scheme.Hom.preimage_normalLocus_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.Hom.image_normalLocus_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.normalLocus_opens`,
  `AlgebraicGeometry.Scheme.Iso.image_normalLocus`,
  `AlgebraicGeometry.Scheme.isOpen_normalLocus_iff_openCover`,
  `AlgebraicGeometry.Scheme.isOpen_normalLocus_iff_forall_affineOpens`,
  `AlgebraicGeometry.Scheme.Hom.preimage_normalLocus_of_etale`,
  `AlgebraicGeometry.Scheme.Hom.image_normalLocus_of_etale_of_surjective`,
  `AlgebraicGeometry.Scheme.Hom.isNormalScheme_iff_of_etale_of_surjective`, and
  `AlgebraicGeometry.Scheme.Hom.isOpen_normalLocus_iff_of_etale_of_surjective`: open immersions,
  covers, flat descent, and étale invariance/descent.
* `AlgebraicGeometry.Scheme.genericPoint_mem_normalLocus`,
  `AlgebraicGeometry.Scheme.dense_normalLocus_of_isReduced`,
  `AlgebraicGeometry.Scheme.nonempty_normalLocus_spec_int`,
  `AlgebraicGeometry.Scheme.nontrivial_spec_nodeAlgebra_rat`,
  `AlgebraicGeometry.Scheme.nonempty_normalLocus_spec_nodeAlgebra_rat`, and
  `AlgebraicGeometry.Scheme.normalLocus_spec_nodeAlgebra_rat_ne_univ`: generic points, topological
  density, and nontrivial separation witnesses.
-/

public section

universe u v

private lemma isDomain_and_isIntegrallyClosed_iff_of_ringEquiv {A : Type*} {B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) :
    (IsDomain A ∧ IsIntegrallyClosed A) ↔ (IsDomain B ∧ IsIntegrallyClosed B) :=
  ⟨fun ⟨_, _⟩ ↦ ⟨e.symm.toMulEquiv.isDomain A, IsIntegrallyClosed.of_equiv e⟩,
    fun ⟨_, _⟩ ↦ ⟨e.toMulEquiv.isDomain B, IsIntegrallyClosed.of_equiv e.symm⟩⟩

namespace Ring

open scoped nonZeroDivisors

section Basic

/-- The *normal locus* of a commutative ring `R`: the set of prime ideals `p` of `R` whose
localization `Localization.AtPrime p.asIdeal` is an integrally closed domain. -/
@[expose]
def normalLocus (R : Type u) [CommRing R] : Set (PrimeSpectrum R) :=
  {p : PrimeSpectrum R | IsDomain (Localization.AtPrime p.asIdeal) ∧
    IsIntegrallyClosed (Localization.AtPrime p.asIdeal)}

/-- Explicit set-builder characterization of `Ring.normalLocus`. -/
theorem normalLocus_def (R : Type u) [CommRing R] :
    normalLocus R = {p : PrimeSpectrum R | IsDomain (Localization.AtPrime p.asIdeal) ∧
      IsIntegrallyClosed (Localization.AtPrime p.asIdeal)} := rfl

/-- A prime `p : PrimeSpectrum R` belongs to `Ring.normalLocus R` if and only if
`Localization.AtPrime p.asIdeal` is an integrally closed domain. -/
@[simp, grind =]
theorem mem_normalLocus_iff {R : Type u} [CommRing R] {p : PrimeSpectrum R} :
    p ∈ normalLocus R ↔ IsDomain (Localization.AtPrime p.asIdeal) ∧
      IsIntegrallyClosed (Localization.AtPrime p.asIdeal) := Iff.rfl

/-- Membership of `p` in `Ring.normalLocus R` can be tested on any localization `S` of `R` at
`p.asIdeal`. -/
theorem mem_normalLocus_iff_of_isLocalization {R : Type*} [CommRing R] {p : PrimeSpectrum R}
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S p.asIdeal] :
    p ∈ normalLocus R ↔ IsDomain S ∧ IsIntegrallyClosed S := by
  let e : Localization.AtPrime p.asIdeal ≃+* S :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl _ S).toRingEquiv
  exact mem_normalLocus_iff.trans (isDomain_and_isIntegrallyClosed_iff_of_ringEquiv e)

/-- Over an integral domain `R`, every prime localization is automatically a domain, so `p` belongs
to `Ring.normalLocus R` if and only if `Localization.AtPrime p.asIdeal` is integrally closed. -/
theorem mem_normalLocus_iff_of_isDomain {R : Type u} [CommRing R] [IsDomain R]
    {p : PrimeSpectrum R} :
    p ∈ normalLocus R ↔ IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
  mem_normalLocus_iff.trans
    (and_iff_right (IsLocalization.isDomain_localization p.asIdeal.primeCompl_le_nonZeroDivisors))

/-- A subsingleton commutative ring has empty normal locus. -/
@[simp]
theorem normalLocus_eq_empty_of_subsingleton (R : Type u) [CommRing R] [Subsingleton R] :
    normalLocus R = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- A ring isomorphism `e : R ≃+* S` identifies the normal loci of `R` and `S` along
`PrimeSpectrum.comap`. -/
theorem normalLocus_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S] (e : R ≃+* S) :
    PrimeSpectrum.comap (e : R →+* S) ⁻¹' normalLocus R = normalLocus S := by
  ext p
  let q := PrimeSpectrum.comap (e : R →+* S) p
  let f : Localization.AtPrime q.asIdeal ≃+* Localization.AtPrime p.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv (M := q.asIdeal.primeCompl) _ _ e
      (e.map_primeCompl_comap_eq p.asIdeal)
  rw [Set.mem_preimage, mem_normalLocus_iff, mem_normalLocus_iff]
  exact isDomain_and_isIntegrallyClosed_iff_of_ringEquiv f

/-- Every regular local ring is an integrally closed domain, so `TauCeti.Excellence.regularLocus R`
is contained in `Ring.normalLocus R` for every commutative ring `R`. -/
theorem regularLocus_subset_normalLocus (R : Type u) [CommRing R] :
    TauCeti.Excellence.regularLocus R ⊆ normalLocus R := by
  intro p hp
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    TauCeti.Excellence.mem_regularLocus.mp hp
  exact mem_normalLocus_iff.mpr ⟨inferInstance, inferInstance⟩

end Basic

section LocalizationAndGlobal

/-- If `S` is a localization of `R` at a submonoid `M`, pulling back `Ring.normalLocus R` along
`PrimeSpectrum.comap (algebraMap R S)` recovers `Ring.normalLocus S`. -/
theorem comap_preimage_normalLocus_of_isLocalization {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    PrimeSpectrum.comap (algebraMap R S) ⁻¹' normalLocus R = normalLocus S := by
  ext q
  have : IsLocalization.AtPrime (Localization.AtPrime q.asIdeal)
      (PrimeSpectrum.comap (algebraMap R S) q).asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime q.asIdeal) q.asIdeal
  rw [Set.mem_preimage,
    mem_normalLocus_iff_of_isLocalization (Localization.AtPrime q.asIdeal),
    mem_normalLocus_iff]

/-- For any commutative ring `R` (with no Noetherian assumption), `Ring.normalLocus R = Set.univ`
if and only if `Spec R` is a normal scheme. -/
@[simp, grind =]
theorem normalLocus_eq_univ_iff {R : Type u} [CommRing R] :
    normalLocus R = Set.univ ↔
      TauCeti.AlgebraicGeometry.IsNormalScheme (AlgebraicGeometry.Spec (.of R)) := by
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization (.of R),
    Set.eq_univ_iff_forall]
  exact ⟨fun h p hp ↦ mem_normalLocus_iff.mp (h ⟨p, hp⟩),
    fun h p ↦ mem_normalLocus_iff.mpr (h p.asIdeal)⟩

/-- Over an integral domain `R`, `Ring.normalLocus R = Set.univ` if and only if `R` is integrally
closed. -/
theorem normalLocus_eq_univ_iff_of_isDomain {R : Type u} [CommRing R] [IsDomain R] :
    normalLocus R = Set.univ ↔ IsIntegrallyClosed R :=
  normalLocus_eq_univ_iff.trans (TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff (.of R))

/-- For any commutative ring `R` and `f : R`, the principal open `PrimeSpectrum.basicOpen f` is
contained in `Ring.normalLocus R` if and only if `Spec (Localization.Away f)` is a normal scheme. -/
theorem basicOpen_subset_normalLocus_iff {R : Type u} [CommRing R] {f : R} :
    (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ normalLocus R ↔
      TauCeti.AlgebraicGeometry.IsNormalScheme
        (AlgebraicGeometry.Spec (.of (Localization.Away f))) := by
  rw [← normalLocus_eq_univ_iff,
    ← comap_preimage_normalLocus_of_isLocalization (.powers f) (Localization.Away f),
    ← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f,
    Set.range_subset_iff, Set.eq_univ_iff_forall]
  rfl

end LocalizationAndGlobal

section Generization

/-- Unconditional downward stability of `Ring.normalLocus` under prime inclusion: if `q ⊆ p` and
`Localization.AtPrime p.asIdeal` is an integrally closed domain, then
`Localization.AtPrime q.asIdeal` is a localization of `Localization.AtPrime p.asIdeal` at
nonzerodivisors and is therefore also an integrally closed domain. -/
theorem mem_normalLocus_of_le {R : Type*} [CommRing R] {q p : PrimeSpectrum R}
    (hqp : q.asIdeal ≤ p.asIdeal) (hp : p ∈ normalLocus R) : q ∈ normalLocus R := by
  obtain ⟨_, _⟩ := mem_normalLocus_iff.mp hp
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
  have hM : q.asIdeal.primeCompl.map (algebraMap R S) ≤ S⁰ := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl S x).mp h0
    rcases q.isPrime.mem_or_mem (hu ▸ q.asIdeal.zero_mem : u.val * x ∈ q.asIdeal) with huq | hxq
    · exact u.property (hqp huq)
    · exact hx hxq
  exact mem_normalLocus_iff.mpr
    ⟨IsLocalization.isDomain_of_le_nonZeroDivisors T hM,
      isIntegrallyClosed_of_isLocalization T (q.asIdeal.primeCompl.map (algebraMap R S)) hM⟩

/-- The normal locus of any commutative ring is stable under generalization in `PrimeSpectrum R`. -/
theorem stableUnderGeneralization_normalLocus (R : Type*) [CommRing R] :
    StableUnderGeneralization (normalLocus R) :=
  fun _ _ hyx hx ↦ mem_normalLocus_of_le ((PrimeSpectrum.le_iff_specializes _ _).mpr hyx) hx

/-- The non-normal locus `(Ring.normalLocus R)ᶜ` of any commutative ring is stable under
specialization in `PrimeSpectrum R`. -/
theorem stableUnderSpecialization_compl_normalLocus (R : Type*) [CommRing R] :
    StableUnderSpecialization (normalLocus R)ᶜ :=
  (stableUnderGeneralization_normalLocus R).compl

/-- Unconditional maximal-ideal criterion: `Ring.normalLocus R = Set.univ` if and only if the
localization of `R` at every maximal ideal is an integrally closed domain. -/
theorem normalLocus_eq_univ_iff_forall_isMaximal (R : Type*) [CommRing R] :
    normalLocus R = Set.univ ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) := by
  refine ⟨fun h m hm ↦ mem_normalLocus_iff.mp (Set.eq_univ_iff_forall.mp h ⟨m, hm.isPrime⟩),
    fun h ↦ Set.eq_univ_of_forall fun q ↦ ?_⟩
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  exact mem_normalLocus_of_le (p := ⟨m, hm.isPrime⟩) hqm (mem_normalLocus_iff.mpr (h m))

/-- Any commutative ring whose normal locus is `Set.univ` is reduced. -/
theorem isReduced_of_normalLocus_eq_univ {R : Type*} [CommRing R] (h : normalLocus R = Set.univ) :
    IsReduced R := by
  refine isReduced_ofLocalizationMaximal R fun m hm ↦ ?_
  obtain ⟨_, _⟩ := mem_normalLocus_iff.mp (Set.eq_univ_iff_forall.mp h ⟨m, hm.isPrime⟩)
  infer_instance

/-- Every minimal prime of a reduced commutative ring `R` belongs to `Ring.normalLocus R`. -/
theorem mem_normalLocus_of_mem_minimalPrimes {R : Type*} [CommRing R] [IsReduced R]
    {q : PrimeSpectrum R} (hq : q.asIdeal ∈ minimalPrimes R) : q ∈ normalLocus R :=
  regularLocus_subset_normalLocus R (TauCeti.Excellence.mem_regularLocus_of_mem_minimalPrimes hq)

/-- The normal locus of any reduced commutative ring `R` (with no Noetherian assumption) is
topologically dense in `PrimeSpectrum R`. -/
theorem dense_normalLocus_of_isReduced (R : Type*) [CommRing R] [IsReduced R] :
    Dense (normalLocus R) :=
  (TauCeti.Excellence.dense_regularLocus_of_isReduced R).mono (regularLocus_subset_normalLocus R)

end Generization

section Conductor

private lemma map_eq_top_iff_mem_compl_zeroLocus {R : Type*} [CommRing R] (I : Ideal R)
    (p : PrimeSpectrum R) :
    I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊤ ↔
      p ∈ (PrimeSpectrum.zeroLocus (I : Set R))ᶜ := by
  rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  refine ⟨fun h hp ↦ ?_, fun h ↦ ?_⟩
  · have hle : I.map (algebraMap R (Localization.AtPrime p.asIdeal)) ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hp
    exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p.asIdeal)).ne_top
      (top_le_iff.mp (h ▸ hle))
  · obtain ⟨c, hcI, hcp⟩ : ∃ c ∈ I, c ∉ p.asIdeal := by
      by_contra! hsub
      exact h hsub
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hcI)
      (IsLocalization.map_units (Localization.AtPrime p.asIdeal)
        (⟨c, hcp⟩ : p.asIdeal.primeCompl))

private lemma surjective_localization_integralClosure {R : Type*} [CommRing R]
    (p : PrimeSpectrum R) [IsDomain (Localization.AtPrime p.asIdeal)]
    [IsIntegrallyClosed (Localization.AtPrime p.asIdeal)] :
    Function.Surjective (algebraMap (Localization.AtPrime p.asIdeal)
      (Localization (Algebra.algebraMapSubmonoid
        (integralClosure R (FractionRing R)) p.asIdeal.primeCompl))) := by
  let E := FractionRing R
  let C := integralClosure R E
  let M := p.asIdeal.primeCompl
  let Rp := Localization.AtPrime p.asIdeal
  let Cp := Localization (Algebra.algebraMapSubmonoid C M)
  intro z
  have hcomm : ∀ r : R, algebraMap Rp Cp (algebraMap R Rp r) =
      algebraMap C Cp (algebraMap R C r) := fun r ↦
    (IsScalarTower.algebraMap_apply R Rp Cp r).symm.trans
      (IsScalarTower.algebraMap_apply R C Cp r)
  obtain ⟨⟨c, ⟨_, m, hm, rfl⟩⟩, hz⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid C M) z
  obtain ⟨x, t, hxt⟩ := IsLocalization.exists_mk'_eq R⁰ (c : E)
  have hc_int : IsIntegral R (IsLocalization.mk' E x t) := hxt.symm ▸ c.property
  obtain ⟨b, u, w, hu, hw, hmul⟩ :=
    TauCeti.IsLocalization.exists_mul_eq_mul_of_isIntegral_mk' (le_rfl : R⁰ ≤ R⁰) x t hc_int M
  have hc_eq : algebraMap R C (w * u) * c = algebraMap R C (w * b) := by
    apply Subtype.ext
    have huE : IsUnit (algebraMap R E t.val) := IsLocalization.map_units E t
    refine huE.mul_left_inj.mp ?_
    calc
      (↑(algebraMap R C (w * u) * c) : E) * algebraMap R E t.val
          = algebraMap R E (w * u) * ((c : E) * algebraMap R E t.val) := by simp [mul_assoc]
      _ = algebraMap R E w * (algebraMap R E u * algebraMap R E x) := by
            rw [← hxt, IsLocalization.mk'_spec, map_mul, mul_assoc]
      _ = algebraMap R E (w * (u * x)) := by simp
      _ = algebraMap R E (w * (b * t.val)) := by rw [hmul]
      _ = (↑(algebraMap R C (w * b)) : E) * algebraMap R E t.val := by simp [mul_assoc]
  have hwm : w * u * m ∈ M := mul_mem (mul_mem hw hu) hm
  refine ⟨IsLocalization.mk' Rp (w * b) ⟨w * u * m, hwm⟩, ?_⟩
  have hunit : IsUnit (algebraMap C Cp (algebraMap R C (w * u * m))) :=
    IsLocalization.map_units Cp
      (⟨algebraMap R C (w * u * m),
        Algebra.mem_algebraMapSubmonoid_of_mem ⟨w * u * m, hwm⟩⟩ :
        Algebra.algebraMapSubmonoid C M)
  refine hunit.mul_left_inj.mp ?_
  have hz' : z * algebraMap C Cp (algebraMap R C m) = algebraMap C Cp c := hz
  calc
    algebraMap Rp Cp (IsLocalization.mk' Rp (w * b) ⟨w * u * m, hwm⟩) *
        algebraMap C Cp (algebraMap R C (w * u * m))
        = algebraMap Rp Cp (IsLocalization.mk' Rp (w * b) ⟨w * u * m, hwm⟩ *
            algebraMap R Rp (w * u * m)) := by rw [← hcomm, ← map_mul]
    _ = algebraMap C Cp (algebraMap R C (w * b)) := by rw [IsLocalization.mk'_spec, hcomm]
    _ = algebraMap C Cp (algebraMap R C (w * u) * c) := by rw [hc_eq]
    _ = algebraMap C Cp (algebraMap R C (w * u)) * (z * algebraMap C Cp (algebraMap R C m)) := by
        rw [map_mul, hz']
    _ = z * algebraMap C Cp (algebraMap R C (w * u * m)) := by
        rw [map_mul (algebraMap R C) (w * u) m, map_mul (algebraMap C Cp)]
        ring

private lemma algebraMap_integralClosure_fractionRing_injective (R : Type*) [CommRing R] :
    Function.Injective (algebraMap R (integralClosure R (FractionRing R))) := fun a b hab ↦
  IsFractionRing.injective R (FractionRing R) (by
    simpa [← IsScalarTower.algebraMap_apply R (integralClosure R (FractionRing R))
      (FractionRing R)] using
      congrArg (algebraMap (integralClosure R (FractionRing R)) (FractionRing R)) hab)

/-- **Conductor complement formula for N-1 domains** (with no Noetherian assumption): if `R` is an
integral domain whose integral closure in `FractionRing R` is module-finite (`TauCeti.Ring.IsN1 R`),
then `Ring.normalLocus R` is the exact complement of the vanishing locus of `Ring.conductorIdeal R`
in `PrimeSpectrum R`. -/
theorem normalLocus_eq_compl_zeroLocus_conductorIdeal_of_isDomain (R : Type*) [CommRing R]
    [IsDomain R] [TauCeti.Ring.IsN1 R] :
    normalLocus R = (PrimeSpectrum.zeroLocus (Ring.conductorIdeal R : Set R))ᶜ := by
  let E := FractionRing R
  let C := integralClosure R E
  have : Module.Finite R C := TauCeti.Ring.IsN1.finite_integralClosure_fractionRing
  have : Module.Finite R (C ⧸ (1 : Submodule R C)) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  ext p
  let M := p.asIdeal.primeCompl
  let Rp := Localization.AtPrime p.asIdeal
  let Cp := Localization (Algebra.algebraMapSubmonoid C M)
  have hcond : TauCeti.Algebra.conductor Rp Cp =
      (Ring.conductorIdeal R).map (algebraMap R Rp) := by
    rw [Ring.conductorIdeal_def]
    exact TauCeti.Algebra.conductor_eq_map M Rp Cp
  rw [mem_normalLocus_iff_of_isDomain, ← map_eq_top_iff_mem_compl_zeroLocus, ← hcond,
    TauCeti.Algebra.conductor_eq_top_iff]
  have : IsDomain Rp := IsLocalization.isDomain_localization p.asIdeal.primeCompl_le_nonZeroDivisors
  refine ⟨fun _ ↦ surjective_localization_integralClosure p, fun hsurj ↦ ?_⟩
  have hinjC := algebraMap_integralClosure_fractionRing_injective R
  have hinj : Function.Injective (algebraMap Rp Cp) :=
    localizationAlgebra_injective Rp Cp hinjC
  let e : Rp ≃+* Cp := RingEquiv.ofBijective (algebraMap Rp Cp) ⟨hinj, hsurj⟩
  have : IsIntegrallyClosedIn C E := IsIntegrallyClosedIn.of_isIntegralClosure (R := R)
  have : IsIntegrallyClosed C := .of_isIntegrallyClosed_of_isIntegrallyClosedIn C E
  have hMC : Algebra.algebraMapSubmonoid C M ≤ C⁰ := by
    rintro _ ⟨m, hm, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hm ?_
    rw [hinjC (h0.trans (map_zero _).symm)]
    exact p.asIdeal.zero_mem
  have hCp : IsIntegrallyClosed Cp :=
    isIntegrallyClosed_of_isLocalization Cp (Algebra.algebraMapSubmonoid C M) hMC
  exact hCp.of_equiv e.symm

/-- **Conductor complement formula for reduced Noetherian N-1 rings**: if `R` is a reduced
Noetherian commutative ring satisfying `TauCeti.Ring.IsN1 R`, then `Ring.normalLocus R` is the
exact complement of `PrimeSpectrum.zeroLocus (Ring.conductorIdeal R)` in `PrimeSpectrum R`. -/
theorem normalLocus_eq_compl_zeroLocus_conductorIdeal (R : Type*) [CommRing R] [IsReduced R]
    [IsNoetherianRing R] [TauCeti.Ring.IsN1 R] :
    normalLocus R = (PrimeSpectrum.zeroLocus (Ring.conductorIdeal R : Set R))ᶜ := by
  let E := FractionRing R
  let C := integralClosure R E
  have : Module.Finite R C := TauCeti.Ring.IsN1.finite_integralClosure_fractionRing
  have : Module.Finite R (C ⧸ (1 : Submodule R C)) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have : IsIntegrallyClosedIn C E := IsIntegrallyClosedIn.of_isIntegralClosure (R := R)
  have : IsArtinianRing E := IsFractionRing.isArtinianRing_of_isReduced R E
  have : IsReduced E := IsLocalization.isReduced R⁰ E
  ext p
  let M := p.asIdeal.primeCompl
  let Rp := Localization.AtPrime p.asIdeal
  let Cp := Localization (Algebra.algebraMapSubmonoid C M)
  have hcond : TauCeti.Algebra.conductor Rp Cp =
      (Ring.conductorIdeal R).map (algebraMap R Rp) := by
    rw [Ring.conductorIdeal_def]
    exact TauCeti.Algebra.conductor_eq_map M Rp Cp
  rw [mem_normalLocus_iff, ← map_eq_top_iff_mem_compl_zeroLocus, ← hcond,
    TauCeti.Algebra.conductor_eq_top_iff]
  refine ⟨fun ⟨_, _⟩ ↦ surjective_localization_integralClosure p, fun hsurj ↦ ?_⟩
  have hinjC := algebraMap_integralClosure_fractionRing_injective R
  have hinj : Function.Injective (algebraMap Rp Cp) :=
    localizationAlgebra_injective Rp Cp hinjC
  let e : Rp ≃+* Cp := RingEquiv.ofBijective (algebraMap Rp Cp) ⟨hinj, hsurj⟩
  have : IsLocalRing Cp := e.isLocalRing
  let mCp : Ideal Cp := IsLocalRing.maximalIdeal Cp
  let Q : Ideal C := mCp.comap (algebraMap C Cp)
  have : IsLocalization.AtPrime (Localization.AtPrime mCp) Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid C M) (Localization.AtPrime mCp) mCp
  let eLoc : Cp ≃+* Localization.AtPrime mCp :=
    (IsLocalization.atUnits Cp mCp.primeCompl fun _ hu ↦
      IsLocalRing.notMem_maximalIdeal.mp hu).toRingEquiv
  let eQ : Localization.AtPrime mCp ≃+* Localization.AtPrime Q :=
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime mCp)
      (Localization.AtPrime Q)).toRingEquiv
  have hDom : IsDomain (Localization.AtPrime Q) :=
    IsIntegrallyClosedIn.isDomain_localization_atPrime E Q
  have hInt : IsIntegrallyClosed (Localization.AtPrime Q) :=
    IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime E Q
  let f : Rp ≃+* Localization.AtPrime Q := (e.trans eLoc).trans eQ
  exact ⟨f.toMulEquiv.isDomain _, hInt.of_equiv f.symm⟩

/-- For any N-1 integral domain `R` (with no Noetherian hypothesis), `Ring.normalLocus R` is open
in the Zariski topology on `PrimeSpectrum R`. -/
theorem isOpen_normalLocus_of_isDomain_of_isN1 (R : Type*) [CommRing R] [IsDomain R]
    [TauCeti.Ring.IsN1 R] :
    IsOpen (normalLocus R) := by
  rw [normalLocus_eq_compl_zeroLocus_conductorIdeal_of_isDomain R]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- For any reduced Noetherian N-1 commutative ring `R`, `Ring.normalLocus R` is open in the
Zariski topology on `PrimeSpectrum R`. -/
theorem isOpen_normalLocus_of_isReduced_of_isN1 (R : Type*) [CommRing R] [IsReduced R]
    [IsNoetherianRing R] [TauCeti.Ring.IsN1 R] :
    IsOpen (normalLocus R) := by
  rw [normalLocus_eq_compl_zeroLocus_conductorIdeal R]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

end Conductor

section RingWitnesses

open Polynomial

/-- The coordinate algebra `TauCeti.NodeAlgebra ℚ 0` of the split nodal curve over `ℚ` satisfies
`TauCeti.Ring.IsN1`. -/
theorem isN1_nodeAlgebra_rat : TauCeti.Ring.IsN1 (TauCeti.NodeAlgebra ℚ 0) := by
  let A := TauCeti.NodeAlgebra ℚ 0
  let F := FractionRing ℚ[X]
  let : Algebra A (ℚ[X] × ℚ[X]) := (TauCeti.NodeAlgebra.branchMap ℚ).toRingHom.toAlgebra
  let : Algebra A (F × F) := (TauCeti.NodeAlgebra.branchFractionMap ℚ F).toAlgebra
  let : Algebra (ℚ[X] × ℚ[X]) (F × F) :=
    ((algebraMap ℚ[X] F).prodMap (algebraMap ℚ[X] F)).toAlgebra
  have : IsScalarTower A (ℚ[X] × ℚ[X]) (F × F) :=
    IsScalarTower.of_algebraMap_eq' (TauCeti.NodeAlgebra.branchFractionMap_def ℚ F)
  have : IsFractionRing A (F × F) := TauCeti.NodeAlgebra.isFractionRing_branchFractionMap ℚ F
  have : IsIntegralClosure (ℚ[X] × ℚ[X]) A (F × F) :=
    TauCeti.NodeAlgebra.isIntegralClosure_branchFractionMap ℚ F
  have : Module.Finite A (ℚ[X] × ℚ[X]) := TauCeti.NodeAlgebra.finite_branchMap ℚ
  let e : integralClosure A (F × F) ≃ₐ[A] (ℚ[X] × ℚ[X]) :=
    IsIntegralClosure.equiv A (integralClosure A (F × F)) (F × F) (ℚ[X] × ℚ[X])
  have : Module.Finite A (integralClosure A (F × F)) :=
    Module.Finite.equiv e.symm.toLinearEquiv
  exact TauCeti.Ring.IsN1.of_finite_integralClosure (F × F)

/-- Non-vacuity witness: the normal locus of `ℤ` is the entire spectrum `Set.univ`. -/
theorem normalLocus_int_eq_univ : normalLocus ℤ = Set.univ :=
  normalLocus_eq_univ_iff_of_isDomain.mpr inferInstance

/-- Active openness witness: the normal locus of `TauCeti.NodeAlgebra ℚ 0` is Zariski-open. -/
theorem isOpen_normalLocus_nodeAlgebra_rat :
    IsOpen (normalLocus (TauCeti.NodeAlgebra ℚ 0)) :=
  have := isReduced_nodeAlgebra_rat
  have := isNoetherianRing_nodeAlgebra_rat
  have := isN1_nodeAlgebra_rat
  isOpen_normalLocus_of_isReduced_of_isN1 (TauCeti.NodeAlgebra ℚ 0)

/-- Non-vacuity witness: the normal locus of `TauCeti.NodeAlgebra ℚ 0` is nonempty. -/
theorem nonempty_normalLocus_nodeAlgebra_rat :
    (normalLocus (TauCeti.NodeAlgebra ℚ 0)).Nonempty := by
  have : IsReduced (TauCeti.NodeAlgebra ℚ 0) := isReduced_nodeAlgebra_rat
  have hsurj : Function.Surjective (TauCeti.NodeAlgebra.nodeValue ℚ) := fun q ↦
    ⟨algebraMap ℚ (TauCeti.NodeAlgebra ℚ 0) q, (TauCeti.NodeAlgebra.nodeValue ℚ).commutes q⟩
  have : Nontrivial (TauCeti.NodeAlgebra ℚ 0) := hsurj.nontrivial
  exact (dense_normalLocus_of_isReduced (TauCeti.NodeAlgebra ℚ 0)).nonempty

/-- Non-tautology witness: the normal locus of `TauCeti.NodeAlgebra ℚ 0` is a proper subset of
`PrimeSpectrum (TauCeti.NodeAlgebra ℚ 0)`, since the node maximal ideal contains the conductor. -/
theorem normalLocus_nodeAlgebra_rat_ne_univ :
    normalLocus (TauCeti.NodeAlgebra ℚ 0) ≠ Set.univ := by
  have := isReduced_nodeAlgebra_rat
  have := isNoetherianRing_nodeAlgebra_rat
  have := isN1_nodeAlgebra_rat
  rw [normalLocus_eq_compl_zeroLocus_conductorIdeal (TauCeti.NodeAlgebra ℚ 0)]
  intro huniv
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal
    (conductorIdeal (TauCeti.NodeAlgebra ℚ 0)) conductorIdeal_nodeAlgebra_rat_ne_top
  have hmem : (⟨m, hm.isPrime⟩ : PrimeSpectrum (TauCeti.NodeAlgebra ℚ 0)) ∈
      (PrimeSpectrum.zeroLocus (conductorIdeal (TauCeti.NodeAlgebra ℚ 0) : Set _))ᶜ :=
    huniv ▸ Set.mem_univ _
  exact hmem (SetLike.coe_subset_coe.mpr hcm)

end RingWitnesses

end Ring

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

namespace Scheme

section Basic

/-- The *normal locus* of a scheme `X`: the set of points `x : X` whose local ring `𝒪_{X,x}` is an
integrally closed domain. -/
@[expose]
def normalLocus (X : Scheme.{u}) : Set X :=
  {x : X | IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)}

/-- Explicit set-builder characterization of `AlgebraicGeometry.Scheme.normalLocus`. -/
theorem normalLocus_def (X : Scheme.{u}) :
    X.normalLocus =
      {x : X | IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)} := rfl

/-- A point `x : X` belongs to `X.normalLocus` if and only if its stalk `X.presheaf.stalk x` is an
integrally closed domain. -/
@[simp, grind =]
theorem mem_normalLocus_iff {X : Scheme.{u}} {x : X} :
    x ∈ X.normalLocus ↔
      IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := Iff.rfl

/-- An empty scheme has empty normal locus. -/
@[simp]
theorem normalLocus_eq_empty_of_isEmpty (X : Scheme.{u}) [IsEmpty X] : X.normalLocus = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- On any scheme `X`, `X.regularLocus` is contained in `X.normalLocus`. -/
theorem regularLocus_subset_normalLocus (X : Scheme.{u}) :
    X.regularLocus ⊆ X.normalLocus := by
  intro x hx
  have : IsRegularLocalRing (X.presheaf.stalk x) := mem_regularLocus.mp hx
  exact mem_normalLocus_iff.mpr ⟨inferInstance, inferInstance⟩

/-- On a locally Noetherian scheme `X` of topological Krull dimension at most `1`, the normal locus
coincides with the regular locus: every normal Noetherian local ring of Krull dimension at most `1`
is a field or a discrete valuation ring. -/
theorem normalLocus_eq_regularLocus_of_topologicalKrullDim_le_one {X : Scheme.{u}}
    [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) :
    X.normalLocus = X.regularLocus := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) X.regularLocus_subset_normalLocus
  obtain ⟨_, _⟩ := mem_normalLocus_iff.mp hx
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
    exact (TauCeti.coheight_le_topologicalKrullDim x).trans hX
  have : IsPrincipalIdealRing (X.presheaf.stalk x) := by
    by_cases hfield : IsField (X.presheaf.stalk x)
    · exact hfield.isPrincipalIdealRing
    · exact (IsDiscreteValuationRing.of_krullDimLE_one hfield).toIsPrincipalIdealRing
  exact mem_regularLocus.mpr inferInstance

/-- On an affine scheme `Spec R`, the scheme-level normal locus agrees with `Ring.normalLocus R`. -/
@[simp]
theorem normalLocus_Spec (R : CommRingCat.{u}) :
    (Spec R).normalLocus = Ring.normalLocus R := by
  ext x
  have : x.asIdeal.IsPrime := x.isPrime
  let e := (Spec.stalkIso R x).commRingCatIsoToRingEquiv
  exact (mem_normalLocus_iff (X := Spec R)).trans
    ((isDomain_and_isIntegrallyClosed_iff_of_ringEquiv e).trans Ring.mem_normalLocus_iff.symm)

/-- For an affine open `U` of `X`, pulling back `X.normalLocus` along `hU.fromSpec` recovers
`Ring.normalLocus Γ(X, U)`. -/
theorem preimage_fromSpec_normalLocus {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ⁻¹' X.normalLocus = Ring.normalLocus Γ(X, U) := by
  rw [← normalLocus_Spec]
  ext p
  rw [Set.mem_preimage, mem_normalLocus_iff, mem_normalLocus_iff]
  exact Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion
    hU.fromSpec p

/-- A point `x` in an affine open `U` of `X` belongs to `X.normalLocus` if and only if its
associated prime ideal `hU.primeIdealOf ⟨x, hx⟩` belongs to `Ring.normalLocus Γ(X, U)`. -/
theorem mem_normalLocus_iff_primeIdealOf_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) :
    x ∈ X.normalLocus ↔ hU.primeIdealOf ⟨x, hx⟩ ∈ Ring.normalLocus Γ(X, U) := by
  change (⟨x, hx⟩ : U).val ∈ X.normalLocus ↔ _
  rw [← hU.fromSpec_primeIdealOf ⟨x, hx⟩]
  exact Set.ext_iff.mp (preimage_fromSpec_normalLocus hU) (hU.primeIdealOf ⟨x, hx⟩)

/-- For any scheme `X` (with no locally Noetherian assumption), `X.normalLocus = Set.univ` if and
only if `X` is a normal scheme (`TauCeti.AlgebraicGeometry.IsNormalScheme X`). -/
@[simp, grind =]
theorem normalLocus_eq_univ_iff {X : Scheme.{u}} :
    X.normalLocus = Set.univ ↔ TauCeti.AlgebraicGeometry.IsNormalScheme X := by
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk, Set.eq_univ_iff_forall]
  rfl

/-- Any scheme whose normal locus is `Set.univ` is reduced. -/
theorem isReduced_of_normalLocus_eq_univ {X : Scheme.{u}} (h : X.normalLocus = Set.univ) :
    IsReduced X :=
  have := normalLocus_eq_univ_iff.mp h
  inferInstance

/-- An open subscheme `U` of `X` is a normal scheme if and only if `(U : Set X) ⊆ X.normalLocus`. -/
theorem isNormalScheme_opens_iff_subset_normalLocus {X : Scheme.{u}} {U : X.Opens} :
    TauCeti.AlgebraicGeometry.IsNormalScheme U ↔ (U : Set X) ⊆ X.normalLocus := by
  rw [← normalLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · have hU :=
      (Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion
        U.ι ⟨x, hx⟩).mpr (mem_normalLocus_iff.mp (h ⟨x, hx⟩))
    rwa [Scheme.Opens.ι_apply, ← mem_normalLocus_iff] at hU
  · have hx : U.ι x ∈ X.normalLocus := (Scheme.Opens.ι_apply U x).symm ▸ h x.property
    exact mem_normalLocus_iff.mpr
      ((Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion
        U.ι x).mp (mem_normalLocus_iff.mp hx))

/-- If `X.normalLocus` is open in `X`, then the open subscheme `⟨X.normalLocus, h⟩` is a normal
scheme. -/
theorem isNormalScheme_of_isOpen_normalLocus {X : Scheme.{u}} (h : IsOpen X.normalLocus) :
    TauCeti.AlgebraicGeometry.IsNormalScheme (⟨X.normalLocus, h⟩ : X.Opens) :=
  (isNormalScheme_opens_iff_subset_normalLocus (U := ⟨X.normalLocus, h⟩)).mpr Set.Subset.rfl

end Basic

section GenerizationAndClosedPoints

/-- If `x ⤳ y` on a scheme `X` and `y ∈ X.normalLocus`, then `x ∈ X.normalLocus`: the stalk
`𝒪_{X,x}` is a prime localization of the integrally closed domain `𝒪_{X,y}`. -/
theorem mem_normalLocus_of_specializes {X : Scheme.{u}} {x y : X} (h : x ⤳ y)
    (hy : y ∈ X.normalLocus) : x ∈ X.normalLocus := by
  obtain ⟨_, _⟩ := mem_normalLocus_iff.mp hy
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let 𝔮 : PrimeSpectrum (X.presheaf.stalk y) :=
    ⟨(IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom,
      inferInstance⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) 𝔮.asIdeal :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes h
  have h𝔮 : 𝔮 ∈ Ring.normalLocus (X.presheaf.stalk y) := by
    rw [Ring.normalLocus_eq_univ_iff_of_isDomain.mpr inferInstance]
    exact Set.mem_univ 𝔮
  exact mem_normalLocus_iff.mpr
    ((Ring.mem_normalLocus_iff_of_isLocalization (X.presheaf.stalk x)).mp h𝔮)

/-- The normal locus of any scheme is stable under generalization. -/
theorem stableUnderGeneralization_normalLocus (X : Scheme.{u}) :
    StableUnderGeneralization X.normalLocus :=
  fun _ _ hyx hx ↦ mem_normalLocus_of_specializes hyx hx

/-- The non-normal locus `(X.normalLocus)ᶜ` of any scheme is stable under specialization. -/
theorem stableUnderSpecialization_compl_normalLocus (X : Scheme.{u}) :
    StableUnderSpecialization (X.normalLocus)ᶜ :=
  (stableUnderGeneralization_normalLocus X).compl

/-- On a Jacobson scheme `X`, `X.normalLocus = Set.univ` if and only if every closed point of `X`
belongs to `X.normalLocus`. -/
theorem normalLocus_eq_univ_iff_closedPoints_subset_of_jacobsonSpace {X : Scheme.{u}}
    [JacobsonSpace X] :
    X.normalLocus = Set.univ ↔ closedPoints X ⊆ X.normalLocus := by
  refine ⟨fun h ↦ h ▸ Set.subset_univ _, fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨y, hyx, hyc⟩ :=
    nonempty_inter_closedPoints ⟨x, subset_closure (Set.mem_singleton x)⟩
      isClosed_closure.isLocallyClosed
  exact mem_normalLocus_of_specializes (specializes_iff_mem_closure.mpr hyx) (h hyc)

/-- On a quasi-compact scheme `X`, `X.normalLocus = Set.univ` if and only if every closed point of
`X` belongs to `X.normalLocus`. -/
theorem normalLocus_eq_univ_iff_closedPoints_subset_of_compactSpace {X : Scheme.{u}}
    [CompactSpace X] :
    X.normalLocus = Set.univ ↔ closedPoints X ⊆ X.normalLocus := by
  refine ⟨fun h ↦ h ▸ Set.subset_univ _, fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨y, hyx, hyc⟩ :=
    isClosed_closure.exists_closed_singleton ⟨x, subset_closure (Set.mem_singleton x)⟩
  exact mem_normalLocus_of_specializes (specializes_iff_mem_closure.mpr hyx) (h hyc)

/-- A Jacobson scheme `X` is a normal scheme if and only if every closed point lies in
`X.normalLocus` (with no locally Noetherian assumption). -/
theorem isNormalScheme_iff_closedPoints_of_jacobsonSpace {X : Scheme.{u}} [JacobsonSpace X] :
    TauCeti.AlgebraicGeometry.IsNormalScheme X ↔ closedPoints X ⊆ X.normalLocus := by
  rw [← normalLocus_eq_univ_iff, normalLocus_eq_univ_iff_closedPoints_subset_of_jacobsonSpace]

/-- A quasi-compact scheme `X` is a normal scheme if and only if every closed point lies in
`X.normalLocus` (with no locally Noetherian assumption). -/
theorem isNormalScheme_iff_closedPoints_of_compactSpace {X : Scheme.{u}} [CompactSpace X] :
    TauCeti.AlgebraicGeometry.IsNormalScheme X ↔ closedPoints X ⊆ X.normalLocus := by
  rw [← normalLocus_eq_univ_iff, normalLocus_eq_univ_iff_closedPoints_subset_of_compactSpace]

end GenerizationAndClosedPoints

end Scheme

section OpenImmersionAndCovers

/-- An open immersion `f : X ⟶ Y` pulls back `Y.normalLocus` to `X.normalLocus`. -/
theorem Scheme.Hom.preimage_normalLocus_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    f ⁻¹' Y.normalLocus = X.normalLocus := by
  ext x
  rw [Set.mem_preimage, Scheme.mem_normalLocus_iff, Scheme.mem_normalLocus_iff]
  exact Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion f x

/-- Under an open immersion `f : X ⟶ Y`, the image of `X.normalLocus` equals
`Y.normalLocus ∩ Set.range f`. -/
theorem Scheme.Hom.image_normalLocus_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    f '' X.normalLocus = Y.normalLocus ∩ Set.range f := by
  rw [← f.preimage_normalLocus_of_isOpenImmersion, Set.image_preimage_eq_inter_range]

/-- The normal locus of an open subscheme `U` of `X` is the preimage `U.ι ⁻¹' X.normalLocus`. -/
theorem Scheme.normalLocus_opens {X : Scheme.{u}} (U : X.Opens) :
    (U : Scheme.{u}).normalLocus = U.ι ⁻¹' X.normalLocus :=
  U.ι.preimage_normalLocus_of_isOpenImmersion.symm

/-- An isomorphism of schemes `f : X ⟶ Y` pulls back `Y.normalLocus` to `X.normalLocus`. -/
theorem Scheme.Hom.preimage_normalLocus_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    f ⁻¹' Y.normalLocus = X.normalLocus :=
  f.preimage_normalLocus_of_isOpenImmersion

/-- An isomorphism of schemes `e : X ≅ Y` maps `X.normalLocus` onto `Y.normalLocus`. -/
theorem Scheme.Iso.image_normalLocus {X Y : Scheme.{u}} (e : X ≅ Y) :
    e.hom '' X.normalLocus = Y.normalLocus := by
  rw [← e.hom.preimage_normalLocus_of_isIso]
  exact e.hom.surjective.image_preimage Y.normalLocus

/-- Given an open cover `𝒰` of `X`, a point `x : X` belongs to `X.normalLocus` if and only if
every preimage of `x` in any cover piece `𝒰.X i` belongs to `(𝒰.X i).normalLocus`. -/
theorem Scheme.mem_normalLocus_iff_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) {x : X} :
    x ∈ X.normalLocus ↔
      ∀ (i : 𝒰.I₀) (y : 𝒰.X i), 𝒰.f i y = x → y ∈ (𝒰.X i).normalLocus := by
  refine ⟨fun hx i y hyx ↦ ?_, fun h ↦ ?_⟩
  · rw [← (𝒰.f i).preimage_normalLocus_of_isOpenImmersion, Set.mem_preimage, hyx]
    exact hx
  · obtain ⟨y, hy⟩ := 𝒰.covers x
    have hy' := h (𝒰.idx x) y hy
    rwa [← (𝒰.f (𝒰.idx x)).preimage_normalLocus_of_isOpenImmersion, Set.mem_preimage, hy] at hy'

/-- For any open cover `𝒰` of `X`, `X.normalLocus` is the union of the images of
`(𝒰.X i).normalLocus`. -/
theorem Scheme.normalLocus_eq_iUnion_image_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    X.normalLocus = ⋃ i, 𝒰.f i '' (𝒰.X i).normalLocus := by
  simp_rw [(𝒰.f _).image_normalLocus_of_isOpenImmersion, ← Set.inter_iUnion, 𝒰.iUnion_range,
    Set.inter_univ]

/-- For any open cover `𝒰` of `X`, `X.normalLocus` is open in `X` if and only if
`(𝒰.X i).normalLocus` is open in `𝒰.X i` for every index `i`. -/
theorem Scheme.isOpen_normalLocus_iff_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    IsOpen X.normalLocus ↔ ∀ i, IsOpen (𝒰.X i).normalLocus := by
  refine ⟨fun hX i ↦ ?_, fun h ↦ ?_⟩
  · rw [← (𝒰.f i).preimage_normalLocus_of_isOpenImmersion]
    exact hX.preimage (𝒰.f i).continuous
  · rw [Scheme.normalLocus_eq_iUnion_image_openCover 𝒰]
    exact isOpen_iUnion fun i ↦ (𝒰.f i).isOpenEmbedding.isOpenMap _ (h i)

/-- On any scheme `X`, `X.normalLocus` is open in `X` if and only if `Ring.normalLocus Γ(X, U)` is
open in `Spec Γ(X, U)` for every affine open subscheme `U` of `X`. -/
theorem Scheme.isOpen_normalLocus_iff_forall_affineOpens {X : Scheme.{u}} :
    IsOpen X.normalLocus ↔
      ∀ U : X.affineOpens, IsOpen (Ring.normalLocus Γ(X, U)) := by
  refine ⟨fun hX U ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
  · rw [← Scheme.preimage_fromSpec_normalLocus U.property]
    exact hX.preimage U.property.fromSpec.continuous
  · obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    refine ⟨hU.fromSpec '' Ring.normalLocus Γ(X, U), ?_,
      hU.fromSpec.isOpenEmbedding.isOpenMap _ (h ⟨U, hU⟩), ?_⟩
    · rw [← Scheme.normalLocus_Spec, hU.fromSpec.image_normalLocus_of_isOpenImmersion]
      exact Set.inter_subset_left
    · rw [← Scheme.normalLocus_Spec, hU.fromSpec.image_normalLocus_of_isOpenImmersion,
        hU.range_fromSpec]
      exact ⟨hx, hxU⟩

end OpenImmersionAndCovers

namespace Scheme.Hom

section FlatAndEtale

/-- Along any flat morphism `f : X ⟶ Y` (with no Noetherian assumptions), the image of
`X.normalLocus` is contained in `Y.normalLocus`, by faithful flatness of flat local homomorphisms
on stalks. -/
theorem image_normalLocus_subset_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    f '' X.normalLocus ⊆ Y.normalLocus := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, _⟩ := Scheme.mem_normalLocus_iff.mp hx
  let := (f.stalkMap x).hom.toAlgebra
  have := f.isLocalHom_stalkMap_toAlgebra x
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    .of_flat_of_isLocalHom
  exact Scheme.mem_normalLocus_iff.mpr
    ⟨IsDomain.of_faithfulSMul _ (X.presheaf.stalk x),
      TauCeti.IsIntegrallyClosed.of_faithfullyFlat _ (X.presheaf.stalk x)⟩

/-- Along any flat morphism `f : X ⟶ Y` (with no Noetherian assumptions), `X.normalLocus` is
contained in `f ⁻¹' Y.normalLocus`. -/
theorem normalLocus_subset_preimage_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    X.normalLocus ⊆ f ⁻¹' Y.normalLocus :=
  Set.image_subset_iff.mp f.image_normalLocus_subset_of_flat

/-- An étale morphism `f : X ⟶ Y` pulls back `Y.normalLocus` to `X.normalLocus` (with no
Noetherian assumptions on `X` or `Y`). -/
@[simp]
theorem preimage_normalLocus_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    f ⁻¹' Y.normalLocus = X.normalLocus := by
  ext x
  rw [Set.mem_preimage, Scheme.mem_normalLocus_iff, Scheme.mem_normalLocus_iff]
  exact f.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale x

/-- A surjective étale morphism `f : X ⟶ Y` maps `X.normalLocus` onto `Y.normalLocus`. -/
theorem image_normalLocus_of_etale_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    [Surjective f] :
    f '' X.normalLocus = Y.normalLocus := by
  rw [← f.preimage_normalLocus_of_etale]
  exact f.surjective.image_preimage Y.normalLocus

/-- Along a surjective étale morphism `f : X ⟶ Y` (with no Noetherian assumptions), `X` is a
normal scheme if and only if `Y` is a normal scheme. -/
theorem isNormalScheme_iff_of_etale_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    [Surjective f] :
    TauCeti.AlgebraicGeometry.IsNormalScheme X ↔
      TauCeti.AlgebraicGeometry.IsNormalScheme Y := by
  rw [← Scheme.normalLocus_eq_univ_iff, ← Scheme.normalLocus_eq_univ_iff]
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · rw [← f.image_normalLocus_of_etale_of_surjective, hX, Set.image_univ, f.surjective.range_eq]
  · rw [← f.preimage_normalLocus_of_etale, hY, Set.preimage_univ]

/-- Along a surjective étale morphism `f : X ⟶ Y`, `X.normalLocus` is open in `X` if and only if
`Y.normalLocus` is open in `Y`. -/
theorem isOpen_normalLocus_iff_of_etale_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    [Surjective f] :
    IsOpen X.normalLocus ↔ IsOpen Y.normalLocus := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · rw [← f.image_normalLocus_of_etale_of_surjective]
    exact f.isOpenMap X.normalLocus hX
  · rw [← f.preimage_normalLocus_of_etale]
    exact hY.preimage f.continuous

end FlatAndEtale

end Scheme.Hom

namespace Scheme

section GenericDensity

/-- The generic point of any integral scheme `X` belongs to `X.normalLocus`. -/
theorem genericPoint_mem_normalLocus (X : Scheme.{u}) [IsIntegral X] :
    genericPoint X ∈ X.normalLocus :=
  X.regularLocus_subset_normalLocus (genericPoint_mem_regularLocus X)

/-- The normal locus of any reduced scheme `X` (with no locally Noetherian assumption) is
topologically dense in `X`. -/
theorem dense_normalLocus_of_isReduced (X : Scheme.{u}) [IsReduced X] :
    Dense X.normalLocus :=
  (dense_regularLocus_of_isReduced X).mono X.regularLocus_subset_normalLocus

end GenericDensity

section Witnesses

open Polynomial

/-- Non-vacuity witness: the normal locus of `Spec ℤ` equals `Set.univ`. -/
theorem normalLocus_spec_int_eq_univ : (Spec (.of ℤ)).normalLocus = Set.univ :=
  normalLocus_eq_univ_iff.mpr inferInstance

/-- Non-vacuity witness: the normal locus of `Spec ℤ` is nonempty. -/
theorem nonempty_normalLocus_spec_int : (Spec (.of ℤ)).normalLocus.Nonempty := by
  rw [normalLocus_spec_int_eq_univ]
  have := AlgebraicGeometry.nontrivial_spec_int
  exact Set.univ_nonempty

/-- Domain-authentic nontriviality witness: the split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)`
over `ℚ` has at least two distinct points (the singular node and a branch generic point). -/
theorem nontrivial_spec_nodeAlgebra_rat :
    Nontrivial (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := by
  let A := TauCeti.NodeAlgebra ℚ 0
  have hsurj : Function.Surjective (TauCeti.NodeAlgebra.nodeValue ℚ).toRingHom := fun q ↦
    ⟨algebraMap ℚ A q, (TauCeti.NodeAlgebra.nodeValue ℚ).commutes q⟩
  let pNode : PrimeSpectrum A :=
    ⟨RingHom.ker (TauCeti.NodeAlgebra.nodeValue ℚ).toRingHom,
      (RingHom.ker_isMaximal_of_surjective _ hsurj).isPrime⟩
  let φ : A →+* ℚ[X] :=
    (RingHom.fst ℚ[X] ℚ[X]).comp (TauCeti.NodeAlgebra.branchMap ℚ).toRingHom
  let pBranch : PrimeSpectrum A := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  refine ⟨pNode, pBranch, fun heq ↦ ?_⟩
  have hxNode : TauCeti.NodeAlgebra.coord (0 : ℚ) 0 ∈ pNode.asIdeal := by
    change TauCeti.NodeAlgebra.nodeValue ℚ (TauCeti.NodeAlgebra.coord (0 : ℚ) 0) = 0
    exact TauCeti.NodeAlgebra.nodeValue_coord_zero ℚ
  have hxBranch : TauCeti.NodeAlgebra.coord (0 : ℚ) 0 ∈ pBranch.asIdeal :=
    (congrArg PrimeSpectrum.asIdeal heq) ▸ hxNode
  have hX0 : (X : ℚ[X]) = 0 := by
    simpa [pBranch, φ] using RingHom.mem_ker.mp hxBranch
  exact X_ne_zero hX0

/-- Active openness witness: the normal locus of `Spec (TauCeti.NodeAlgebra ℚ 0)` is open. -/
theorem isOpen_normalLocus_spec_nodeAlgebra_rat :
    IsOpen (Spec (.of (TauCeti.NodeAlgebra ℚ 0))).normalLocus := by
  rw [normalLocus_Spec]
  exact Ring.isOpen_normalLocus_nodeAlgebra_rat

/-- Non-vacuity witness: the normal locus of `Spec (TauCeti.NodeAlgebra ℚ 0)` is nonempty. -/
theorem nonempty_normalLocus_spec_nodeAlgebra_rat :
    (Spec (.of (TauCeti.NodeAlgebra ℚ 0))).normalLocus.Nonempty := by
  rw [normalLocus_Spec]
  exact Ring.nonempty_normalLocus_nodeAlgebra_rat

/-- Non-tautology witness: the normal locus of `Spec (TauCeti.NodeAlgebra ℚ 0)` is strictly
contained in `Set.univ`. -/
theorem normalLocus_spec_nodeAlgebra_rat_ne_univ :
    (Spec (.of (TauCeti.NodeAlgebra ℚ 0))).normalLocus ≠ Set.univ := by
  rw [normalLocus_Spec]
  exact Ring.normalLocus_nodeAlgebra_rat_ne_univ

end Witnesses

end Scheme

end AlgebraicGeometry

