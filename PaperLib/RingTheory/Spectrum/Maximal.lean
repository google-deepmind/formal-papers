module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import TauCeti.RingTheory.Spectrum.Maximal.Topology

import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.Topology.WithTopology
import TauCeti.RingTheory.Jacobson.FiniteType
import TauCeti.RingTheory.Jacobson.Ring
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Spectral.ConstructibleTopology

/-!
# Maximal Spectrum Topology, Jacobson Frame Isomorphism, and Zero-Dimensional Stone Duality

This module develops the intrinsic Zariski topology, Jacobson radical Galois correspondence,
unconditional quasi-compactness, and contravariant functoriality of `MaximalSpectrum R`
over a commutative ring `R`; establishes the open/closed lattice isomorphisms characterizing
Jacobson rings; proves the six-way `List.TFAE` characterizing `Ring.KrullDimLE 0 R`; constructs the
Stone representation order and ring isomorphisms for `BooleanRing R` onto
`Clopens (PrimeSpectrum R)`; and gives `[Nontrivial]` witnesses on `ℤ`, `ℚ`, and
`AsBoolRing (Bool × Bool)`.

## Main declarations

* `MaximalSpectrum.zeroLocus`, `MaximalSpectrum.vanishingIdeal`,
  `MaximalSpectrum.gc`, `MaximalSpectrum.gc_ideal`, `MaximalSpectrum.instCompactSpace`.
* `RingHom.IsMaximalContracting`, `MaximalSpectrum.comap`, `MaximalSpectrum.homeomorphOfRingEquiv`,
  `MaximalSpectrum.isClosedMap_comap_of_isIntegral`,
  `MaximalSpectrum.isClosedEmbedding_comap_of_surjective`,
  `MaximalSpectrum.quotientHomeomorphZeroLocus`, `MaximalSpectrum.comapAlgHomOfFiniteType`.
* `MaximalSpectrum.closedsOrderIsoOfIsJacobsonRing`,
  `MaximalSpectrum.opensOrderIsoOfIsJacobsonRing`,
  `MaximalSpectrum.isJacobsonRing_iff_opens_comap_injective`.
* `MaximalSpectrum.homeomorphPrimeSpectrumOfKrullDimLEZero`, `PrimeSpectrum.krullDimLE_zero_tfae`.
* `BooleanRing.instKrullDimLEZero`, `BooleanRing.basicClopen`,
  `BooleanRing.asBoolAlgOrderIsoClopens`, `BooleanRing.ringEquivClopens`.
-/

@[expose] public section

open scoped Topology symmDiff

/-! ### 1. Intrinsic Zariski Topology, Galois Connection, and Compactness of `MaximalSpectrum` -/

namespace MaximalSpectrum

section ZariskiTopology

variable {R : Type*} [CommRing R]

/-- The underlying prime ideal of `MaximalSpectrum.toPrimeSpectrum m` is `m.asIdeal`. -/
@[simp, grind =] theorem toPrimeSpectrum_asIdeal (m : MaximalSpectrum R) :
    (toPrimeSpectrum m).asIdeal = m.asIdeal := rfl

/-- The *maximal zero locus* $V_{\mathrm{max}}(s) = \iota_R^{-1}(V(s)) \subseteq \mathrm{Max}(R)$
of a subset $s \subseteq R$. -/
def zeroLocus (s : Set R) : Set (MaximalSpectrum R) :=
  toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus s

/-- Definitional unfolding of `MaximalSpectrum.zeroLocus`. -/
theorem zeroLocus_def (s : Set R) :
    zeroLocus s = toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus s := rfl

/-- A maximal ideal `m` belongs to `zeroLocus s` if and only if `s ⊆ m.asIdeal`. -/
@[simp, grind =]
theorem mem_zeroLocus {m : MaximalSpectrum R} {s : Set R} : m ∈ zeroLocus s ↔ s ⊆ m.asIdeal := .rfl

/-- The maximal zero locus of the empty set is `Set.univ`. -/
@[simp] theorem zeroLocus_empty : MaximalSpectrum.zeroLocus (∅ : Set R) = Set.univ := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_empty, Set.preimage_univ]

/-- The maximal zero locus of `Set.univ` is `∅`. -/
@[simp] theorem zeroLocus_univ : zeroLocus (Set.univ : Set R) = ∅ := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_univ, Set.preimage_empty]

/-- The maximal zero locus of `Ideal.span s` coincides with `zeroLocus s`. -/
@[simp] theorem zeroLocus_span (s : Set R) : zeroLocus (Ideal.span s : Set R) = zeroLocus s := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_span, ← zeroLocus_def]

/-- Maximal zero locus of a binary union of subsets is the intersection of their zero loci. -/
theorem zeroLocus_union (s s' : Set R) : zeroLocus (s ∪ s') = zeroLocus s ∩ zeroLocus s' := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_union]; rfl

/-- Maximal zero locus of a sum of ideals is the intersection of their zero loci. -/
theorem zeroLocus_sup (I J : Ideal R) :
    zeroLocus ((I ⊔ J : Ideal R) : Set R) = zeroLocus I ∩ zeroLocus J := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_sup]; rfl

/-- Maximal zero locus of an intersection of ideals is the union of their zero loci. -/
theorem zeroLocus_inf (I J : Ideal R) :
    zeroLocus ((I ⊓ J : Ideal R) : Set R) = zeroLocus I ∪ zeroLocus J := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_inf]; rfl

/-- Maximal zero locus of a product of ideals is the union of their zero loci. -/
theorem zeroLocus_mul (I J : Ideal R) :
    zeroLocus ((I * J : Ideal R) : Set R) = zeroLocus I ∪ zeroLocus J := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_mul]; rfl

/-- Maximal zero locus of an indexed union of subsets is the intersection of their zero loci. -/
theorem zeroLocus_iUnion {ι : Sort*} (s : ι → Set R) :
    zeroLocus (⋃ i, s i) = ⋂ i, zeroLocus (s i) := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_iUnion, Set.preimage_iInter]; rfl

/-- Maximal zero locus of an indexed supremum of ideals is the intersection of their zero loci. -/
theorem zeroLocus_iSup {ι : Sort*} (I : ι → Ideal R) :
    zeroLocus ((⨆ i, I i : Ideal R) : Set R) = ⋂ i, zeroLocus (I i) := by
  rw [zeroLocus_def, PrimeSpectrum.zeroLocus_iSup, Set.preimage_iInter]; rfl

/-- Every maximal zero locus `zeroLocus s` is closed in `MaximalSpectrum R`. -/
theorem isClosed_zeroLocus (s : Set R) : IsClosed (zeroLocus s) :=
  (PrimeSpectrum.isClosed_zeroLocus s).preimage toPrimeSpectrum_continuous

/-- Closed subsets of `MaximalSpectrum R` are precisely `zeroLocus s` for `s : Set R`. -/
theorem isClosed_iff_zeroLocus {Z : Set (MaximalSpectrum R)} :
    IsClosed Z ↔ ∃ s : Set R, Z = zeroLocus s := by
  rw [isClosed_induced_iff]
  exact ⟨fun ⟨W, hW, hWZ⟩ ↦ let ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus W).mp hW
    ⟨s, hWZ.symm.trans (hs ▸ rfl)⟩,
    fun ⟨s, hs⟩ ↦ ⟨_, PrimeSpectrum.isClosed_zeroLocus s, hs.symm⟩⟩

/-- Closed subsets of `MaximalSpectrum R` are precisely `zeroLocus I` for `I : Ideal R`. -/
theorem isClosed_iff_zeroLocus_ideal {Z : Set (MaximalSpectrum R)} :
    IsClosed Z ↔ ∃ I : Ideal R, Z = zeroLocus (I : Set R) :=
  isClosed_iff_zeroLocus.trans ⟨fun ⟨s, hs⟩ ↦ ⟨.span s, hs.trans (zeroLocus_span s).symm⟩,
    fun ⟨I, hI⟩ ↦ ⟨I, hI⟩⟩

/-- For any ideal `I` of `R`, `zeroLocus I = ∅ ↔ I = ⊤`. -/
@[simp] theorem zeroLocus_eq_empty_iff {I : Ideal R} : zeroLocus (I : Set R) = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h, Submodule.top_coe, zeroLocus_univ]⟩
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hne
  exact Set.eq_empty_iff_forall_notMem.mp h ⟨m, hm⟩ hIm

/-- The *maximal vanishing ideal* $I_{\mathrm{max}}(t) = \bigcap_{\mathfrak{m} \in t} \mathfrak{m}$
of a subset $t \subseteq \mathrm{Max}(R)$. -/
def vanishingIdeal (t : Set (MaximalSpectrum R)) : Ideal R :=
  sInf (MaximalSpectrum.asIdeal '' t)

/-- Definitional unfolding of `MaximalSpectrum.vanishingIdeal`. -/
theorem vanishingIdeal_def (t : Set (MaximalSpectrum R)) :
    vanishingIdeal t = sInf (MaximalSpectrum.asIdeal '' t) := rfl

/-- An element `r : R` belongs to `vanishingIdeal t` if and only if `r ∈ m.asIdeal` for all
`m ∈ t`. -/
@[simp, grind =] theorem mem_vanishingIdeal {t : Set (MaximalSpectrum R)} {r : R} :
    r ∈ vanishingIdeal t ↔ ∀ m ∈ t, r ∈ m.asIdeal := by
  simp only [vanishingIdeal_def, Submodule.mem_sInf, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- For `I : Ideal R` and `t ⊆ MaximalSpectrum R`, `t ⊆ zeroLocus I ↔ I ≤ vanishingIdeal t`. -/
theorem subset_zeroLocus_iff_le_vanishingIdeal {t : Set (MaximalSpectrum R)} {I : Ideal R} :
    t ⊆ zeroLocus (I : Set R) ↔ I ≤ vanishingIdeal t :=
  ⟨fun h _ hr ↦ mem_vanishingIdeal.mpr fun _ hm ↦ h hm hr,
    fun h m hm _ hr ↦ mem_vanishingIdeal.mp (h hr) m hm⟩

/-- For `s ⊆ R` and `t ⊆ MaximalSpectrum R`, `t ⊆ zeroLocus s ↔ s ⊆ vanishingIdeal t`. -/
theorem subset_zeroLocus_iff_subset_vanishingIdeal {t : Set (MaximalSpectrum R)} {s : Set R} :
    t ⊆ zeroLocus s ↔ s ⊆ (vanishingIdeal t : Set R) := by
  rw [← zeroLocus_span, subset_zeroLocus_iff_le_vanishingIdeal, Ideal.span_le]

variable (R) in
/-- Antitone Galois connection between subsets of `R` and subsets of `MaximalSpectrum R` given by
`zeroLocus` and `vanishingIdeal`. -/
theorem gc :
    GaloisConnection (fun s : Set R ↦ OrderDual.toDual (zeroLocus s))
      (fun t : (Set (MaximalSpectrum R))ᵒᵈ ↦ (vanishingIdeal (OrderDual.ofDual t) : Set R)) :=
  fun _ _ ↦ subset_zeroLocus_iff_subset_vanishingIdeal

variable (R) in
/-- Antitone Galois connection between ideals of `R` and subsets of `MaximalSpectrum R` given by
`zeroLocus` and `vanishingIdeal`. -/
theorem gc_ideal :
    GaloisConnection (fun I : Ideal R ↦ OrderDual.toDual (zeroLocus (I : Set R)))
      (fun t : (Set (MaximalSpectrum R))ᵒᵈ ↦ vanishingIdeal (OrderDual.ofDual t)) :=
  fun _ _ ↦ subset_zeroLocus_iff_le_vanishingIdeal

/-- The vanishing ideal of `Set.univ : Set (MaximalSpectrum R)` is `Ring.jacobson R`. -/
@[simp] theorem vanishingIdeal_univ_eq_jacobson :
    vanishingIdeal (Set.univ : Set (MaximalSpectrum R)) = Ring.jacobson R := by
  ext r; rw [mem_vanishingIdeal, ← Ideal.jacobson_bot, Ideal.jacobson, Submodule.mem_sInf]
  exact ⟨fun h M ⟨_, hM⟩ ↦ h ⟨M, hM⟩ ⟨⟩, fun h m _ ↦ h m.asIdeal ⟨bot_le, m.isMaximal⟩⟩

/-- For any `I : Ideal R`, `vanishingIdeal (zeroLocus I)` equals `I.jacobson`. -/
@[simp] theorem vanishingIdeal_zeroLocus_eq_jacobson (I : Ideal R) :
    vanishingIdeal (zeroLocus (I : Set R)) = I.jacobson := by
  ext r; rw [mem_vanishingIdeal, Ideal.jacobson, Submodule.mem_sInf]
  exact ⟨fun h M ⟨hIM, hM⟩ ↦ h ⟨M, hM⟩ hIM, fun h m hm ↦ h m.asIdeal ⟨hm, m.isMaximal⟩⟩

/-- Passing to the Jacobson radical `I.jacobson` leaves `zeroLocus I` unchanged. -/
@[simp] theorem zeroLocus_jacobson (I : Ideal R) :
    zeroLocus (I.jacobson : Set R) = zeroLocus (I : Set R) :=
  vanishingIdeal_zeroLocus_eq_jacobson I ▸ (gc_ideal R).l_u_l_eq_l I

/-- The Zariski closure of any subset `t ⊆ MaximalSpectrum R` is `zeroLocus (vanishingIdeal t)`. -/
theorem zeroLocus_vanishingIdeal_eq_closure (t : Set (MaximalSpectrum R)) :
    zeroLocus (vanishingIdeal t : Set R) = closure t := by
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal (R := R)).mp (isClosed_closure (s := t))
  refine Set.Subset.antisymm ?_ ((isClosed_zeroLocus _).closure_subset_iff.mpr
    ((gc_ideal R).l_u_le t))
  have hsub : t ⊆ zeroLocus (I : Set R) := hI ▸ subset_closure
  rw [hI]
  exact (gc_ideal R).monotone_l (subset_zeroLocus_iff_le_vanishingIdeal.mp hsub)

/-- Definitional unfolding of `MaximalSpectrum.basicOpen`. -/
theorem basicOpen_def (r : R) :
    basicOpen r =
      (PrimeSpectrum.basicOpen r).comap ⟨toPrimeSpectrum, toPrimeSpectrum_continuous⟩ :=
  TopologicalSpace.Opens.ext (preimage_toPrimeSpectrum_basicOpen r).symm

/-- The underlying set of `MaximalSpectrum.basicOpen r` is the complement of `zeroLocus {r}`. -/
theorem coe_basicOpen_eq_compl_zeroLocus (r : R) :
    (basicOpen r : Set (MaximalSpectrum R)) = (zeroLocus {r})ᶜ := by
  ext m; simp [mem_basicOpen, mem_zeroLocus]

/-- For every commutative ring `R`, `MaximalSpectrum R` is quasi-compact (`CompactSpace`). -/
instance instCompactSpace : CompactSpace (MaximalSpectrum R) := by
  refine compactSpace_of_finite_subfamily_closed fun {ι} S hS hEmpty ↦ ?_
  choose I hI using fun i ↦ isClosed_iff_zeroLocus_ideal.mp (hS i)
  have hEmpty' : zeroLocus ((⨆ i, I i : Ideal R) : Set R) = ∅ := by
    rw [zeroLocus_iSup]; simpa only [← hI] using hEmpty
  obtain ⟨t, ht⟩ := IsCompactElement.exists_finset_of_le_iSup Ideal.isCompactElement_top I
    (zeroLocus_eq_empty_iff.mp hEmpty').ge
  exact ⟨t, by simpa only [zeroLocus_iSup, ← hI] using zeroLocus_eq_empty_iff.mpr (top_unique ht)⟩

end ZariskiTopology

end MaximalSpectrum

/-! ### 2. Functoriality of `MaximalSpectrum` Along Maximal-Contracting Morphisms -/

/-- A ring homomorphism `f : R →+* S` of commutative rings is *maximal-contracting* if the
preimage `m.comap f` of every maximal ideal `m` of `S` is a maximal ideal of `R`. -/
class RingHom.IsMaximalContracting {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Prop where
  /-- Every maximal ideal of `S` contracts along `f` to a maximal ideal of `R`. -/
  comap_isMaximal : ∀ (m : Ideal S) [m.IsMaximal], (m.comap f).IsMaximal

/-- Unfolding equivalence for `RingHom.IsMaximalContracting`. -/
@[simp, grind =]
theorem RingHom.isMaximalContracting_iff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.IsMaximalContracting ↔ ∀ (m : Ideal S) [m.IsMaximal], (m.comap f).IsMaximal :=
  ⟨fun h ↦ h.comap_isMaximal, fun h ↦ ⟨h⟩⟩

namespace RingHom.IsMaximalContracting

/-- The identity ring homomorphism `RingHom.id R` is maximal-contracting. -/
instance id (R : Type*) [CommRing R] :
    (RingHom.id R).IsMaximalContracting where
  comap_isMaximal m _ := by simpa only [Ideal.comap_id] using (inferInstance : m.IsMaximal)

/-- Composition of maximal-contracting ring homomorphisms is maximal-contracting. -/
instance comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {g : S →+* T} {f : R →+* S} [g.IsMaximalContracting] [f.IsMaximalContracting] :
    (g.comp f).IsMaximalContracting where
  comap_isMaximal m _ :=
    let _ : (m.comap g).IsMaximal := RingHom.IsMaximalContracting.comap_isMaximal m
    Ideal.comap_comap (f := f) (g := g) (I := m) ▸
      RingHom.IsMaximalContracting.comap_isMaximal (m.comap g)

end RingHom.IsMaximalContracting

/-- Every integral ring homomorphism `f : R →+* S` is maximal-contracting. -/
theorem RingHom.IsIntegral.isMaximalContracting {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsIntegral) : f.IsMaximalContracting where
  comap_isMaximal m _ := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal f hf m

namespace RingHom.IsMaximalContracting

/-- Every surjective ring homomorphism `f : R →+* S` is maximal-contracting. -/
theorem of_surjective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) : f.IsMaximalContracting where
  comap_isMaximal _ _ := Ideal.comap_isMaximal_of_surjective f hf

/-- The quotient ring homomorphism `Ideal.Quotient.mk I : R →+* R ⧸ I` is maximal-contracting. -/
instance quotientMk {R : Type*} [CommRing R] (I : Ideal R) :
    (Ideal.Quotient.mk I).IsMaximalContracting :=
  .of_surjective Ideal.Quotient.mk_surjective

end RingHom.IsMaximalContracting

namespace AlgHom

/-- For any commutative Jacobson ring `A` and `A`-algebra homomorphism `φ : R →ₐ[A] S` into a
finite-type `A`-algebra `S`, `φ.toRingHom` is maximal-contracting (via Zariski's lemma in
`Ideal.isMaximal_under_of_finiteType`). -/
instance isMaximalContracting_of_finiteType (A : Type*) {R S : Type*} [CommRing A]
    [IsJacobsonRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    [Algebra.FiniteType A S] (φ : R →ₐ[A] S) : φ.toRingHom.IsMaximalContracting where
  comap_isMaximal m _ := by
    let _ : Algebra R S := φ.toRingHom.toAlgebra
    have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
    exact Ideal.isMaximal_under_of_finiteType A m

end AlgHom

namespace MaximalSpectrum

section Functoriality

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Contravariant continuous pullback map `MaximalSpectrum S → MaximalSpectrum R` induced by a
maximal-contracting ring homomorphism `f : R →+* S`. -/
def comap (f : R →+* S) [f.IsMaximalContracting] : C(MaximalSpectrum S, MaximalSpectrum R) where
  toFun m := ⟨m.asIdeal.comap f, RingHom.IsMaximalContracting.comap_isMaximal m.asIdeal⟩
  continuous_toFun := by
    refine isEmbedding_toPrimeSpectrum.isInducing.continuous_iff.mpr ?_
    change Continuous (PrimeSpectrum.comap f ∘ toPrimeSpectrum)
    exact (PrimeSpectrum.continuous_comap f).comp toPrimeSpectrum_continuous

/-- Definitional unfolding of `MaximalSpectrum.comap`. -/
theorem comap_def (f : R →+* S) [f.IsMaximalContracting] (m : MaximalSpectrum S) :
    comap f m = ⟨m.asIdeal.comap f, RingHom.IsMaximalContracting.comap_isMaximal m.asIdeal⟩ := rfl

/-- The underlying ideal of `MaximalSpectrum.comap f m` is `m.asIdeal.comap f`. -/
@[simp, grind =]
theorem comap_asIdeal (f : R →+* S) [f.IsMaximalContracting] (m : MaximalSpectrum S) :
    (comap f m).asIdeal = m.asIdeal.comap f := rfl

/-- `MaximalSpectrum.comap f` is compatible with `PrimeSpectrum.comap f` under `toPrimeSpectrum`. -/
@[simp]
theorem toPrimeSpectrum_comap (f : R →+* S) [f.IsMaximalContracting] (m : MaximalSpectrum S) :
    toPrimeSpectrum (comap f m) = PrimeSpectrum.comap f (toPrimeSpectrum m) := rfl

/-- Contravariant identity law for `MaximalSpectrum.comap`. -/
@[simp] theorem comap_id : comap (RingHom.id R) = ContinuousMap.id (MaximalSpectrum R) := by
  ext m : 1; exact MaximalSpectrum.ext (Ideal.comap_id m.asIdeal)

/-- Contravariant composition law for `MaximalSpectrum.comap`. -/
@[simp]
theorem comap_comp (g : S →+* T) (f : R →+* S) [g.IsMaximalContracting] [f.IsMaximalContracting] :
    comap (g.comp f) = (comap f).comp (comap g) := by
  ext m : 1; exact MaximalSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)

/-- Preimage of a maximal zero locus along `MaximalSpectrum.comap f` is `zeroLocus (f '' s)`. -/
@[simp] theorem preimage_comap_zeroLocus (f : R →+* S) [f.IsMaximalContracting] (s : Set R) :
    comap f ⁻¹' zeroLocus s = zeroLocus (f '' s) :=
  Set.ext fun _ ↦ Set.image_subset_iff.symm

/-- Pullback of `MaximalSpectrum.basicOpen r` along `MaximalSpectrum.comap f` is `basicOpen (f r)`.
-/
@[simp] theorem comap_basicOpen (f : R →+* S) [f.IsMaximalContracting] (r : R) :
    (basicOpen r).comap (comap f) = basicOpen (f r) := by
  ext m; simp [mem_basicOpen]

/-- Homeomorphism `MaximalSpectrum R ≃ₜ MaximalSpectrum S` induced by a ring isomorphism
`e : R ≃+* S`, sending `m` to `comap e.symm.toRingHom m`. -/
def homeomorphOfRingEquiv (e : R ≃+* S) : MaximalSpectrum R ≃ₜ MaximalSpectrum S :=
  let _ : e.toRingHom.IsMaximalContracting := .of_surjective e.surjective
  let _ : e.symm.toRingHom.IsMaximalContracting := .of_surjective e.symm.surjective
  { toFun := comap e.symm.toRingHom
    invFun := comap e.toRingHom
    left_inv m := MaximalSpectrum.ext <| by
      simp only [comap_asIdeal, Ideal.comap_comap, RingEquiv.symm_toRingHom_comp_toRingHom,
        Ideal.comap_id]
    right_inv m := MaximalSpectrum.ext <| by
      simp only [comap_asIdeal, Ideal.comap_comap, RingEquiv.toRingHom_comp_symm_toRingHom,
        Ideal.comap_id]
    continuous_toFun := (comap e.symm.toRingHom).continuous
    continuous_invFun := (comap e.toRingHom).continuous }

/-- Underlying ideal of `homeomorphOfRingEquiv e m` is `m.asIdeal.comap e.symm.toRingHom`. -/
@[simp, grind =] theorem homeomorphOfRingEquiv_apply_asIdeal (e : R ≃+* S) (m : MaximalSpectrum R) :
    (homeomorphOfRingEquiv e m).asIdeal = m.asIdeal.comap e.symm.toRingHom := rfl

/-- Underlying ideal of `(homeomorphOfRingEquiv e).symm m` is `m.asIdeal.comap e.toRingHom`. -/
@[simp, grind =]
theorem homeomorphOfRingEquiv_symm_apply_asIdeal (e : R ≃+* S) (m : MaximalSpectrum S) :
    ((homeomorphOfRingEquiv e).symm m).asIdeal = m.asIdeal.comap e.toRingHom := rfl

/-- For any integral ring homomorphism `f : R →+* S`, the pullback `MaximalSpectrum.comap f` is a
closed map. -/
theorem isClosedMap_comap_of_isIntegral {f : R →+* S} (hf : f.IsIntegral) :
    let _ := hf.isMaximalContracting
    IsClosedMap (comap f) := by
  intro _ Z hZ
  obtain ⟨J, rfl⟩ := isClosed_iff_zeroLocus_ideal.mp hZ
  suffices hEq : comap f '' zeroLocus (J : Set S) = zeroLocus (J.comap f : Set R) by
    rw [hEq]
    exact isClosed_zeroLocus _
  ext m
  simp only [Set.mem_image, mem_zeroLocus, SetLike.coe_subset_coe]
  refine ⟨fun ⟨n, hn, hnm⟩ ↦ hnm ▸ Ideal.comap_mono hn, fun hm ↦ ?_⟩
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  let φ : R →+* S ⧸ J := (Ideal.Quotient.mk J).comp f
  have hφ : φ.IsIntegral :=
    hf.trans f (Ideal.Quotient.mk J)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  let _ : Algebra R (S ⧸ J) := φ.toAlgebra
  have : Algebra.IsIntegral R (S ⧸ J) := ⟨hφ⟩
  have hker : RingHom.ker (algebraMap R (S ⧸ J)) ≤ m.asIdeal := fun x hx ↦ by
    have hx' : Ideal.Quotient.mk J (f x) = 0 := hx
    exact hm (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hx'))
  obtain ⟨Q, hQmax, hQunder⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := R) (S := S ⧸ J) m.asIdeal hker
  let M : Ideal S := Q.comap (Ideal.Quotient.mk J)
  have hMmax : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨⟨M, hMmax⟩, fun y hy ↦ ?_, MaximalSpectrum.ext ?_⟩
  · change Ideal.Quotient.mk J y ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy]
    exact Q.zero_mem
  · exact Ideal.ext fun x ↦ Ideal.ext_iff.mp hQunder x

/-- For any integral ring homomorphism `f : R →+* S` satisfying `RingHom.ker f ≤ Ring.jacobson R`
(in particular when `f` is injective), `MaximalSpectrum.comap f` is surjective. -/
theorem comap_surjective_of_isIntegral_of_ker_le_jacobson {f : R →+* S} (hf : f.IsIntegral)
    (hker : RingHom.ker f ≤ Ring.jacobson R) :
    let _ := hf.isMaximalContracting
    Function.Surjective (comap f) := by
  intro _ m
  let _ : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have hle : RingHom.ker (algebraMap R S) ≤ m.asIdeal :=
    hker.trans (Ring.jacobson_le_of_isMaximal m.asIdeal)
  obtain ⟨Q, hQmax, hQunder⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := R) (S := S) m.asIdeal hle
  exact ⟨⟨Q, hQmax⟩, MaximalSpectrum.ext hQunder⟩

/-- For any surjective ring homomorphism `f : R →+* S`, the range of `MaximalSpectrum.comap f` is
`zeroLocus (RingHom.ker f)`. -/
theorem range_comap_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    let _ := RingHom.IsMaximalContracting.of_surjective hf
    Set.range (comap f) = zeroLocus (RingHom.ker f : Set R) := by
  intro _
  ext m
  simp only [Set.mem_range, mem_zeroLocus, SetLike.coe_subset_coe]
  refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ Ideal.ker_le_comap f, fun hker ↦ ?_⟩
  have hker' : Ideal.comap f ⊥ ≤ m.asIdeal := by rwa [← RingHom.ker_eq_comap_bot]
  have hmap_ne_top : m.asIdeal.map f ≠ ⊤ := by
    intro htop
    apply m.isMaximal.ne_top
    rw [← sup_eq_left.mpr hker', ← Ideal.comap_map_of_surjective f hf m.asIdeal, htop,
      Ideal.comap_top]
  have hmax : (m.asIdeal.map f).IsMaximal :=
    (Ideal.map_eq_top_or_isMaximal_of_surjective f hf m.isMaximal).resolve_left hmap_ne_top
  refine ⟨⟨m.asIdeal.map f, hmax⟩, MaximalSpectrum.ext ?_⟩
  rw [comap_asIdeal, Ideal.comap_map_of_surjective f hf, sup_eq_left.mpr hker']

/-- For any surjective ring homomorphism `f : R →+* S`, `MaximalSpectrum.comap f` is a closed
topological embedding. -/
theorem isClosedEmbedding_comap_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    let _ := RingHom.IsMaximalContracting.of_surjective hf
    Topology.IsClosedEmbedding (comap f) := by
  intro _
  have hinj : Function.Injective (comap f) := fun m₁ m₂ h ↦
    MaximalSpectrum.ext (Ideal.comap_injective_of_surjective f hf (congrArg asIdeal h))
  have hind : Topology.IsInducing (comap f) := by
    have hcomp : Topology.IsInducing (toPrimeSpectrum ∘ comap f) := by
      have heq : (toPrimeSpectrum : MaximalSpectrum R → PrimeSpectrum R) ∘ comap f =
          PrimeSpectrum.comap f ∘ toPrimeSpectrum := rfl
      rw [heq]
      exact (PrimeSpectrum.comap_isInducing_of_surjective S f hf).comp
        isEmbedding_toPrimeSpectrum.isInducing
    exact Topology.IsInducing.of_comp (comap f).continuous toPrimeSpectrum_continuous hcomp
  refine ⟨⟨hind, hinj⟩, ?_⟩
  rw [range_comap_of_surjective hf]
  exact isClosed_zeroLocus _

/-- Canonical homeomorphism `MaximalSpectrum (R ⧸ I) ≃ₜ zeroLocus (I : Set R)` induced by
contraction along `Ideal.Quotient.mk I`. -/
noncomputable def quotientHomeomorphZeroLocus (I : Ideal R) :
    MaximalSpectrum (R ⧸ I) ≃ₜ zeroLocus (I : Set R) :=
  (isClosedEmbedding_comap_of_surjective (Ideal.Quotient.mk_surjective (I := I)))
    |>.isEmbedding.toHomeomorph.trans <|
    Homeomorph.setCongr <| by
      rw [range_comap_of_surjective Ideal.Quotient.mk_surjective, Ideal.mk_ker]

/-- Evaluating `quotientHomeomorphZeroLocus I` recovers `comap (Ideal.Quotient.mk I)`. -/
@[simp, grind =]
theorem quotientHomeomorphZeroLocus_apply_coe (I : Ideal R) (m : MaximalSpectrum (R ⧸ I)) :
    (quotientHomeomorphZeroLocus I m : MaximalSpectrum R) = comap (Ideal.Quotient.mk I) m := rfl

/-- Continuous pullback `C(MaximalSpectrum S, MaximalSpectrum R)` induced by an `A`-algebra
homomorphism `φ : R →ₐ[A] S` over a Jacobson ring `A` when `S` is a finite-type `A`-algebra. -/
def comapAlgHomOfFiniteType (A : Type*) [CommRing A] [IsJacobsonRing A]
    [Algebra A R] [Algebra A S] [Algebra.FiniteType A S] (φ : R →ₐ[A] S) :
    C(MaximalSpectrum S, MaximalSpectrum R) :=
  comap φ.toRingHom

/-- The underlying ideal of `comapAlgHomOfFiniteType A φ m` is `m.asIdeal.comap φ.toRingHom`. -/
@[simp, grind =] theorem comapAlgHomOfFiniteType_asIdeal (A : Type*) [CommRing A] [IsJacobsonRing A]
    [Algebra A R] [Algebra A S] [Algebra.FiniteType A S] (φ : R →ₐ[A] S)
    (m : MaximalSpectrum S) :
    (comapAlgHomOfFiniteType A φ m).asIdeal = m.asIdeal.comap φ.toRingHom := rfl

end Functoriality

/-! ### 3. Jacobson Ring Open/Closed Frame Isomorphism -/

section JacobsonFrameIso

variable {R : Type*} [CommRing R]

/-- Over a Jacobson ring `R`, the canonical inclusion `MaximalSpectrum.toPrimeSpectrum` has dense
range in `PrimeSpectrum R`. -/
theorem denseRange_toPrimeSpectrum [IsJacobsonRing R] :
    DenseRange (toPrimeSpectrum (R := R)) := by
  rw [denseRange_iff_closure_range, toPrimeSpectrum_range]
  exact closure_closedPoints

/-- Over a Jacobson ring `R`, the image of `toPrimeSpectrum ⁻¹' Z` is dense in every closed subset
`Z ⊆ PrimeSpectrum R` (`closure (toPrimeSpectrum '' (toPrimeSpectrum ⁻¹' Z)) = Z`). -/
theorem closure_image_toPrimeSpectrum_preimage_of_isClosed [IsJacobsonRing R]
    {Z : Set (PrimeSpectrum R)} (hZ : IsClosed Z) :
    closure (toPrimeSpectrum '' (toPrimeSpectrum ⁻¹' Z)) = Z := by
  rw [Set.image_preimage_eq_inter_range, toPrimeSpectrum_range]
  exact closure_inter_closedPoints hZ

variable (R) in
/-- Over a Jacobson ring `R`, preimage along `toPrimeSpectrum` is an order isomorphism from closed
subsets of `PrimeSpectrum R` onto closed subsets of `MaximalSpectrum R`, with inverse
`T ↦ closure (toPrimeSpectrum '' T)`. -/
def closedsOrderIsoOfIsJacobsonRing [IsJacobsonRing R] :
    TopologicalSpace.Closeds (PrimeSpectrum R) ≃o TopologicalSpace.Closeds (MaximalSpectrum R) where
  toFun Z := Z.preimage toPrimeSpectrum_continuous
  invFun T := ⟨closure (toPrimeSpectrum '' (T : Set (MaximalSpectrum R))), isClosed_closure⟩
  left_inv Z := TopologicalSpace.Closeds.ext
    (closure_image_toPrimeSpectrum_preimage_of_isClosed Z.isClosed)
  right_inv T := by
    obtain ⟨Z, hZ, hTZ⟩ := isClosed_induced_iff.mp T.isClosed
    apply TopologicalSpace.Closeds.ext
    change toPrimeSpectrum ⁻¹' closure (toPrimeSpectrum '' (T : Set (MaximalSpectrum R))) = T
    rw [← hTZ, closure_image_toPrimeSpectrum_preimage_of_isClosed hZ]
  map_rel_iff' {Z₁ Z₂} := ⟨fun h ↦ by
    rw [← SetLike.coe_subset_coe,
      ← closure_image_toPrimeSpectrum_preimage_of_isClosed Z₁.isClosed,
      ← closure_image_toPrimeSpectrum_preimage_of_isClosed Z₂.isClosed]
    exact closure_mono (Set.image_mono h), fun h ↦ Set.preimage_mono h⟩

/-- Forward action of `closedsOrderIsoOfIsJacobsonRing R` takes a closed set to its preimage in
`MaximalSpectrum R`. -/
@[simp, grind =] theorem closedsOrderIsoOfIsJacobsonRing_apply [IsJacobsonRing R]
    (Z : TopologicalSpace.Closeds (PrimeSpectrum R)) :
    closedsOrderIsoOfIsJacobsonRing R Z = Z.preimage toPrimeSpectrum_continuous := rfl

/-- Inverse action of `closedsOrderIsoOfIsJacobsonRing R` takes a closed set in `MaximalSpectrum R`
to the closure of its image in `PrimeSpectrum R`. -/
@[simp, grind =] theorem coe_closedsOrderIsoOfIsJacobsonRing_symm_apply [IsJacobsonRing R]
    (T : TopologicalSpace.Closeds (MaximalSpectrum R)) :
    ((closedsOrderIsoOfIsJacobsonRing R).symm T : Set (PrimeSpectrum R)) =
      closure (toPrimeSpectrum '' (T : Set (MaximalSpectrum R))) := rfl

variable (R) in
/-- Over a Jacobson ring `R`, pullback along `toPrimeSpectrum` is an order isomorphism of complete
frames `TopologicalSpace.Opens (PrimeSpectrum R) ≃o TopologicalSpace.Opens (MaximalSpectrum R)`. -/
def opensOrderIsoOfIsJacobsonRing [IsJacobsonRing R] :
    TopologicalSpace.Opens (PrimeSpectrum R) ≃o TopologicalSpace.Opens (MaximalSpectrum R) where
  toFun := TopologicalSpace.Opens.comap ⟨toPrimeSpectrum, toPrimeSpectrum_continuous⟩
  invFun V := ((closedsOrderIsoOfIsJacobsonRing R).symm V.compl).compl
  left_inv U := by
    apply TopologicalSpace.Opens.compl_bijective.injective
    rw [TopologicalSpace.Closeds.compl_compl]
    exact (closedsOrderIsoOfIsJacobsonRing R).left_inv U.compl
  right_inv V := TopologicalSpace.Opens.ext <| by
    have hV := congrArg SetLike.coe ((closedsOrderIsoOfIsJacobsonRing R).right_inv V.compl)
    exact (congrArg compl hV).trans (compl_compl (V : Set (MaximalSpectrum R)))
  map_rel_iff' {U₁ U₂} := by
    refine ⟨fun h ↦ ?_, fun h _ hm ↦ h hm⟩
    have hc : closedsOrderIsoOfIsJacobsonRing R U₂.compl ≤
        closedsOrderIsoOfIsJacobsonRing R U₁.compl := fun _ hm hU₁ ↦ hm (h hU₁)
    exact Set.compl_subset_compl.mp ((closedsOrderIsoOfIsJacobsonRing R).map_rel_iff.mp hc)

/-- Forward action of `opensOrderIsoOfIsJacobsonRing R` pulls back an open set along
`toPrimeSpectrum`. -/
@[simp, grind =] theorem opensOrderIsoOfIsJacobsonRing_apply [IsJacobsonRing R]
    (U : TopologicalSpace.Opens (PrimeSpectrum R)) :
    opensOrderIsoOfIsJacobsonRing R U = U.comap ⟨toPrimeSpectrum, toPrimeSpectrum_continuous⟩ := rfl

/-- Inverse action of `opensOrderIsoOfIsJacobsonRing R` via complements and
`closedsOrderIsoOfIsJacobsonRing R`. -/
@[simp, grind =] theorem opensOrderIsoOfIsJacobsonRing_symm_apply [IsJacobsonRing R]
    (V : TopologicalSpace.Opens (MaximalSpectrum R)) :
    (opensOrderIsoOfIsJacobsonRing R).symm V =
      ((closedsOrderIsoOfIsJacobsonRing R).symm V.compl).compl := rfl

variable (R) in
/-- A commutative ring `R` is a Jacobson ring if and only if open pullback along
`MaximalSpectrum.toPrimeSpectrum` is injective on `TopologicalSpace.Opens (PrimeSpectrum R)`. -/
theorem isJacobsonRing_iff_opens_comap_injective :
    IsJacobsonRing R ↔
      Function.Injective
        (TopologicalSpace.Opens.comap ⟨toPrimeSpectrum (R := R), toPrimeSpectrum_continuous⟩) := by
  refine ⟨fun _ ↦ (opensOrderIsoOfIsJacobsonRing R).injective, fun hinj ↦ ?_⟩
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP ↦ ?_
  let U₁ : TopologicalSpace.Opens (PrimeSpectrum R) :=
    ⟨(PrimeSpectrum.zeroLocus (P : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let U₂ : TopologicalSpace.Opens (PrimeSpectrum R) :=
    ⟨(PrimeSpectrum.zeroLocus (P.jacobson : Set R))ᶜ,
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  have hpre : TopologicalSpace.Opens.comap ⟨toPrimeSpectrum, toPrimeSpectrum_continuous⟩ U₁ =
      TopologicalSpace.Opens.comap ⟨toPrimeSpectrum, toPrimeSpectrum_continuous⟩ U₂ := by
    ext m
    change ¬ (P : Set R) ⊆ m.asIdeal ↔ ¬ (P.jacobson : Set R) ⊆ m.asIdeal
    simp only [SetLike.coe_subset_coe]
    exact not_congr ⟨fun hPm ↦ sInf_le ⟨hPm, m.isMaximal⟩,
      fun hJm ↦ Ideal.le_jacobson.trans hJm⟩
  have heq : PrimeSpectrum.zeroLocus (P : Set R) = PrimeSpectrum.zeroLocus (P.jacobson : Set R) :=
    compl_injective (congrArg SetLike.coe (hinj hpre))
  have hrad : P.radical = P.jacobson.radical := PrimeSpectrum.zeroLocus_eq_iff.mp heq
  rw [hP.radical, P.isRadical_jacobson.radical] at hrad
  exact hrad.symm

end JacobsonFrameIso

end MaximalSpectrum

/-! ### 4. Six-Way Topological Characterization of `Ring.KrullDimLE 0 R` -/

section ZeroDimensionalSpectrum

private lemma isClopen_basicOpen_of_krullDimLE_zero_aux {R : Type*} [CommRing R]
    [Ring.KrullDimLE 0 R] (a : R) :
    IsClopen (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_),
    PrimeSpectrum.isOpen_basicOpen⟩
  have hap : a ∈ p.asIdeal := by simpa only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    Set.mem_compl_iff, not_not] using hp
  have hp_min : p.asIdeal ∈ minimalPrimes R := p.asIdeal.mem_minimalPrimes_of_krullDimLE_zero
  have : Ring.KrullDimLE 0 (Localization.AtPrime p.asIdeal) :=
    Ring.KrullDimLE.of_isLocalization p.asIdeal hp_min (Localization.AtPrime p.asIdeal)
  obtain ⟨m, hm⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime p.asIdeal) p.asIdeal a).mpr hap)
  rw [← map_pow, IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl] at hm
  obtain ⟨⟨s, hs⟩, hsa⟩ := hm
  refine ⟨PrimeSpectrum.basicOpen s, fun q hq hqa ↦ ?_, PrimeSpectrum.isOpen_basicOpen, hs⟩
  exact (q.isPrime.mem_or_mem (hsa ▸ q.asIdeal.zero_mem)).elim (fun hqs ↦ hq hqs)
    (fun hqam ↦ hqa (q.isPrime.mem_of_pow_mem m hqam))

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- `Ring.KrullDimLE 0 R` holds if and only if `PrimeSpectrum R` is a `T1Space`. -/
theorem krullDimLE_zero_iff_t1Space : Ring.KrullDimLE 0 R ↔ T1Space (PrimeSpectrum R) :=
  ⟨fun _ ↦ ⟨fun p ↦ (isClosed_singleton_iff_isMaximal p).mpr p.isPrime.isMaximal'⟩,
   fun _ ↦ Ring.KrullDimLE.mk₀ fun I hI ↦
     (isClosed_singleton_iff_isMaximal ⟨I, hI⟩).mp isClosed_singleton⟩

/-- When `Ring.KrullDimLE 0 R`, `PrimeSpectrum R` is totally separated (`TotallySeparatedSpace`). -/
theorem totallySeparatedSpace_of_krullDimLE_zero [Ring.KrullDimLE 0 R] :
    TotallySeparatedSpace (PrimeSpectrum R) :=
  totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦
    let ⟨a, hax, hay⟩ := Set.not_subset.mp fun hle : x.asIdeal ≤ y.asIdeal ↦
      hxy (PrimeSpectrum.ext (x.isPrime.isMaximal'.eq_of_le y.isPrime.ne_top hle))
    ⟨(basicOpen a : Set (PrimeSpectrum R))ᶜ, (isClopen_basicOpen_of_krullDimLE_zero_aux a).compl,
      by simpa only [SetLike.mem_coe, mem_basicOpen, Set.mem_compl_iff, not_not] using hax,
      fun hy ↦ hay (by simpa only [SetLike.mem_coe, mem_basicOpen, Set.mem_compl_iff, not_not]
        using hy)⟩

/-- `Ring.KrullDimLE 0 R` holds if and only if `PrimeSpectrum R` is Hausdorff (`T2Space`). -/
theorem krullDimLE_zero_iff_t2Space : Ring.KrullDimLE 0 R ↔ T2Space (PrimeSpectrum R) :=
  ⟨fun _ ↦ let _ := totallySeparatedSpace_of_krullDimLE_zero (R := R); inferInstance,
   fun _ ↦ krullDimLE_zero_iff_t1Space.mpr inferInstance⟩

/-- `Ring.KrullDimLE 0 R` holds if and only if `PrimeSpectrum R` is `TotallySeparatedSpace`. -/
theorem krullDimLE_zero_iff_totallySeparatedSpace :
    Ring.KrullDimLE 0 R ↔ TotallySeparatedSpace (PrimeSpectrum R) :=
  ⟨fun _ ↦ totallySeparatedSpace_of_krullDimLE_zero,
   fun _ ↦ krullDimLE_zero_iff_t2Space.mpr inferInstance⟩

/-- A commutative ring `R` satisfies `Ring.KrullDimLE 0 R` if and only if the constructible (patch)
topology on `PrimeSpectrum R` coincides with the Zariski topology. -/
theorem krullDimLE_zero_iff_constructibleTopology_eq_zariskiTopology :
    Ring.KrullDimLE 0 R ↔
      constructibleTopology (PrimeSpectrum R) = PrimeSpectrum.zariskiTopology := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · refine TopologicalSpace.ext_iff.mpr fun s ↦
      ⟨fun hs ↦ ?_, fun hs ↦ hs.isOpen_constructibleTopology⟩
    induction hs with
    | basic u hu =>
      obtain ⟨ho, _⟩ | ⟨hcl, hcp⟩ := hu
      · exact ho
      · obtain ⟨t, ht⟩ := isCompact_isOpen_iff.mp ⟨hcp, hcl.isOpen_compl⟩
        have hu' : u = ⋂ x ∈ t, (basicOpen x : Set (PrimeSpectrum R))ᶜ := by
          rw [← compl_compl u, ← ht, compl_compl]; ext p
          simp only [mem_zeroLocus, Set.subset_def, Set.mem_iInter, Set.mem_compl_iff,
            SetLike.mem_coe, mem_basicOpen, not_not]
        rw [hu']
        exact t.finite_toSet.isOpen_biInter fun x _ ↦
          (isClopen_basicOpen_of_krullDimLE_zero_aux x).compl.isOpen
    | univ => exact isOpen_univ
    | inter _ _ _ _ hu hv => exact hu.inter hv
    | sUnion _ _ hS => exact isOpen_sUnion hS
  · refine Ring.KrullDimLE.mk₀ fun I hI ↦ ?_
    let p : PrimeSpectrum R := ⟨I, hI⟩
    change p.asIdeal.IsMaximal
    rw [← isClosed_singleton_iff_isMaximal]
    have hcl_w : IsClosed ({WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) p} :
        Set (WithConstructibleTopology (PrimeSpectrum R))) := isClosed_singleton
    rw [WithConstructibleTopology.isClosed_iff] at hcl_w
    have hpre : WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) ⁻¹'
        {WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) p} = {p} := by
      ext q; simp [(WithTopology.toTopology_injective _).eq_iff]
    rwa [hpre, h] at hcl_w

/-- The canonical inclusion `MaximalSpectrum.toPrimeSpectrum` is surjective if and only if
`Ring.KrullDimLE 0 R`. -/
theorem _root_.MaximalSpectrum.surjective_toPrimeSpectrum_iff_krullDimLE_zero :
    Function.Surjective (MaximalSpectrum.toPrimeSpectrum (R := R)) ↔ Ring.KrullDimLE 0 R :=
  ⟨fun hsurj ↦ Ring.KrullDimLE.mk₀ fun I hI ↦ by
     obtain ⟨m, hm⟩ := hsurj ⟨I, hI⟩
     have hIeq : m.asIdeal = I := congrArg PrimeSpectrum.asIdeal hm
     exact hIeq ▸ m.isMaximal,
   fun _ p ↦ ⟨⟨p.asIdeal, p.isPrime.isMaximal'⟩, rfl⟩⟩

variable (R) in
/-- When `Ring.KrullDimLE 0 R`, `MaximalSpectrum.toPrimeSpectrum` upgrades to a canonical
homeomorphism `MaximalSpectrum R ≃ₜ PrimeSpectrum R`. -/
def _root_.MaximalSpectrum.homeomorphPrimeSpectrumOfKrullDimLEZero [Ring.KrullDimLE 0 R] :
    MaximalSpectrum R ≃ₜ PrimeSpectrum R where
  toFun := MaximalSpectrum.toPrimeSpectrum
  invFun p := ⟨p.asIdeal, p.isPrime.isMaximal'⟩
  left_inv _ := MaximalSpectrum.ext rfl
  right_inv _ := PrimeSpectrum.ext rfl
  continuous_toFun := MaximalSpectrum.toPrimeSpectrum_continuous
  continuous_invFun :=
    MaximalSpectrum.isEmbedding_toPrimeSpectrum.isInducing.continuous_iff.mpr continuous_id

/-- Forward action of `homeomorphPrimeSpectrumOfKrullDimLEZero R` is `toPrimeSpectrum`. -/
@[simp, grind =]
theorem _root_.MaximalSpectrum.homeomorphPrimeSpectrumOfKrullDimLEZero_apply [Ring.KrullDimLE 0 R]
    (m : MaximalSpectrum R) :
    MaximalSpectrum.homeomorphPrimeSpectrumOfKrullDimLEZero R m = m.toPrimeSpectrum := rfl

/-- Underlying ideal of `(homeomorphPrimeSpectrumOfKrullDimLEZero R).symm p` is `p.asIdeal`. -/
@[simp, grind =] theorem _root_.MaximalSpectrum.homeomorphPrimeSpectrumOfKrullDimLEZero_symm_asIdeal
    [Ring.KrullDimLE 0 R] (p : PrimeSpectrum R) :
    ((MaximalSpectrum.homeomorphPrimeSpectrumOfKrullDimLEZero R).symm p).asIdeal = p.asIdeal := rfl

/-- The canonical inclusion `MaximalSpectrum.toPrimeSpectrum` is a homeomorphism if and only if
`Ring.KrullDimLE 0 R`. -/
theorem _root_.MaximalSpectrum.isHomeomorph_toPrimeSpectrum_iff_krullDimLE_zero :
    IsHomeomorph (MaximalSpectrum.toPrimeSpectrum (R := R)) ↔ Ring.KrullDimLE 0 R :=
  ⟨fun h ↦ MaximalSpectrum.surjective_toPrimeSpectrum_iff_krullDimLE_zero.mp h.surjective,
   fun _ ↦ (MaximalSpectrum.homeomorphPrimeSpectrumOfKrullDimLEZero R).isHomeomorph⟩

variable (R) in
/-- **Six-way topological characterization of `Ring.KrullDimLE 0 R`**: `Ring.KrullDimLE 0 R`,
`T1Space (PrimeSpectrum R)`, `T2Space (PrimeSpectrum R)`, `TotallySeparatedSpace (PrimeSpectrum R)`,
`constructibleTopology (PrimeSpectrum R) = PrimeSpectrum.zariskiTopology`, and
`IsHomeomorph (MaximalSpectrum.toPrimeSpectrum (R := R))` are equivalent. -/
theorem krullDimLE_zero_tfae :
    List.TFAE [Ring.KrullDimLE 0 R, T1Space (PrimeSpectrum R), T2Space (PrimeSpectrum R),
      TotallySeparatedSpace (PrimeSpectrum R),
      constructibleTopology (PrimeSpectrum R) = PrimeSpectrum.zariskiTopology,
      IsHomeomorph (MaximalSpectrum.toPrimeSpectrum (R := R))] := by
  tfae_have 1 ↔ 2 := krullDimLE_zero_iff_t1Space
  tfae_have 1 ↔ 3 := krullDimLE_zero_iff_t2Space
  tfae_have 1 ↔ 4 := krullDimLE_zero_iff_totallySeparatedSpace
  tfae_have 1 ↔ 5 := krullDimLE_zero_iff_constructibleTopology_eq_zariskiTopology
  tfae_have 6 ↔ 1 := MaximalSpectrum.isHomeomorph_toPrimeSpectrum_iff_krullDimLE_zero
  tfae_finish

end PrimeSpectrum

end ZeroDimensionalSpectrum

/-! ### 5. Stone Representation for Boolean Rings -/

namespace BooleanRing

/-- Every Boolean ring `R` has Krull dimension at most zero (`Ring.KrullDimLE 0 R`): every prime
ideal is maximal. -/
instance instKrullDimLEZero (R : Type*) [BooleanRing R] : Ring.KrullDimLE 0 R := by
  refine Ring.KrullDimLE.mk₀ fun I hI ↦ Ideal.isMaximal_iff.mpr
    ⟨fun h1 ↦ hI.ne_top ((Ideal.eq_top_iff_one I).mpr h1), fun J x hIJ hxI hxJ ↦ ?_⟩
  have h1x : 1 + x ∈ I :=
    (hI.mem_or_mem (BooleanRing.mul_one_add_self x ▸ I.zero_mem)).resolve_left hxI
  have hsum : (1 + x) + x = 1 := by rw [add_assoc, BooleanRing.add_self, add_zero]
  exact hsum ▸ J.add_mem (hIJ h1x) hxJ

end BooleanRing

namespace PrimeSpectrum

/-- For every Boolean ring `R`, `PrimeSpectrum R` is a totally separated space. -/
instance instTotallySeparatedSpaceOfBooleanRing (R : Type*) [BooleanRing R] :
    TotallySeparatedSpace (PrimeSpectrum R) :=
  PrimeSpectrum.totallySeparatedSpace_of_krullDimLE_zero

/-- For every Boolean ring `R`, `PrimeSpectrum R` is a Hausdorff (`T2Space`) space. -/
instance instT2SpaceOfBooleanRing (R : Type*) [BooleanRing R] :
    T2Space (PrimeSpectrum R) := inferInstance

end PrimeSpectrum

namespace BooleanRing

section StoneRepresentation

variable {R : Type*} [BooleanRing R]

/-- The basic clopen subset `D(r) ∈ Clopens (PrimeSpectrum R)` cut out by an element `r` of a
Boolean ring `R`. -/
def basicClopen (r : R) : TopologicalSpace.Clopens (PrimeSpectrum R) :=
  ⟨PrimeSpectrum.basicOpen r,
    PrimeSpectrum.isClopen_basicOpen_of_mul_add r (1 + r)
      (BooleanRing.mul_one_add_self r)
      (by rw [add_comm r (1 + r), add_assoc, BooleanRing.add_self, add_zero])⟩

/-- Definitional unfolding of `BooleanRing.basicClopen`. -/
theorem basicClopen_def (r : R) :
    basicClopen r =
      ⟨PrimeSpectrum.basicOpen r,
        PrimeSpectrum.isClopen_basicOpen_of_mul_add r (1 + r)
          (BooleanRing.mul_one_add_self r)
          (by rw [add_comm r (1 + r), add_assoc, BooleanRing.add_self, add_zero])⟩ :=
  rfl

/-- Underlying set of `BooleanRing.basicClopen r` is `PrimeSpectrum.basicOpen r`. -/
@[simp, grind =] theorem coe_basicClopen (r : R) :
    (basicClopen r : Set (PrimeSpectrum R)) = PrimeSpectrum.basicOpen r := rfl

/-- A prime ideal `p` belongs to `basicClopen r` if and only if `r ∉ p.asIdeal`. -/
@[simp, grind =] theorem mem_basicClopen {r : R} {p : PrimeSpectrum R} :
    p ∈ basicClopen r ↔ r ∉ p.asIdeal := Iff.rfl

variable (R) in
/-- Order isomorphism from a Boolean ring `R` viewed as a Boolean algebra `AsBoolAlg R` onto the
Boolean algebra of idempotent elements `{e : R // IsIdempotentElem e}`. -/
def asBoolAlgOrderIsoIdempotents :
    AsBoolAlg R ≃o {e : R // IsIdempotentElem e} where
  toFun x := ⟨ofBoolAlg x, BooleanRing.isIdempotentElem (ofBoolAlg x)⟩
  invFun e := toBoolAlg e.val
  left_inv _ := toBoolAlg_ofBoolAlg _
  right_inv e := Subtype.ext (ofBoolAlg_toBoolAlg e.val)
  map_rel_iff' := ofBoolAlg_mul_ofBoolAlg_eq_left_iff

variable (R) in
/-- **Stone representation order isomorphism for Boolean rings**: viewing a Boolean ring `R` as a
Boolean algebra `AsBoolAlg R` (under `a ≤ b ↔ a * b = a`), `x ↦ basicClopen (ofBoolAlg x)` is an
order isomorphism onto `TopologicalSpace.Clopens (PrimeSpectrum R)`. -/
noncomputable def asBoolAlgOrderIsoClopens :
    AsBoolAlg R ≃o TopologicalSpace.Clopens (PrimeSpectrum R) :=
  (asBoolAlgOrderIsoIdempotents R).trans PrimeSpectrum.isIdempotentElemEquivClopens

/-- Forward action of `asBoolAlgOrderIsoClopens R` sends `x` to `basicClopen (ofBoolAlg x)`. -/
@[simp, grind =] theorem asBoolAlgOrderIsoClopens_apply (x : AsBoolAlg R) :
    asBoolAlgOrderIsoClopens R x = basicClopen (ofBoolAlg x) :=
  TopologicalSpace.Clopens.ext (PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply _)

/-- Inverse action of `asBoolAlgOrderIsoClopens R` sends `basicClopen r` to `toBoolAlg r`. -/
@[simp, grind =] theorem asBoolAlgOrderIsoClopens_symm_basicClopen (r : R) :
    (asBoolAlgOrderIsoClopens R).symm (basicClopen r) = toBoolAlg r :=
  (asBoolAlgOrderIsoClopens R).injective <| by
    rw [OrderIso.apply_symm_apply, asBoolAlgOrderIsoClopens_apply, ofBoolAlg_toBoolAlg]

/-- `basicClopen 0` is the empty clopen `⊥`. -/
@[simp] theorem basicClopen_zero : basicClopen (0 : R) = ⊥ := by
  rw [← ofBoolAlg_bot, ← asBoolAlgOrderIsoClopens_apply, map_bot]

/-- `basicClopen 1` is the full clopen `⊤`. -/
@[simp] theorem basicClopen_one : basicClopen (1 : R) = ⊤ := by
  rw [← ofBoolAlg_top, ← asBoolAlgOrderIsoClopens_apply, map_top]

/-- `basicClopen` maps multiplication to intersection `⊓`. -/
@[simp] theorem basicClopen_mul (a b : R) :
    basicClopen (a * b) = basicClopen a ⊓ basicClopen b := by
  change basicClopen (ofBoolAlg (toBoolAlg a ⊓ toBoolAlg b)) = _
  rw [← asBoolAlgOrderIsoClopens_apply, map_inf,
    asBoolAlgOrderIsoClopens_apply, asBoolAlgOrderIsoClopens_apply]; rfl

/-- `basicClopen (1 + a)` is the complement `(basicClopen a)ᶜ`. -/
@[grind =] theorem basicClopen_one_add (a : R) :
    basicClopen (1 + a) = (basicClopen a)ᶜ := by
  change basicClopen (ofBoolAlg (toBoolAlg a)ᶜ) = _
  rw [← asBoolAlgOrderIsoClopens_apply, map_compl, asBoolAlgOrderIsoClopens_apply]; rfl

/-- `basicClopen` maps addition to symmetric difference `∆`. -/
@[simp] theorem basicClopen_add (a b : R) :
    basicClopen (a + b) = basicClopen a ∆ basicClopen b := by
  rw [← ofBoolAlg_toBoolAlg (a + b), toBoolAlg_add, ← asBoolAlgOrderIsoClopens_apply, map_symmDiff,
    asBoolAlgOrderIsoClopens_apply, asBoolAlgOrderIsoClopens_apply]; rfl

variable (R) in
/-- **Stone representation ring isomorphism for Boolean rings**: `r ↦ toBoolRing (basicClopen r)`
is a ring isomorphism from `R` onto the Boolean ring
`AsBoolRing (TopologicalSpace.Clopens (PrimeSpectrum R))` (with symmetric difference `∆` as
addition and intersection `⊓` as multiplication). -/
noncomputable def ringEquivClopens :
    R ≃+* AsBoolRing (TopologicalSpace.Clopens (PrimeSpectrum R)) where
  toFun r := toBoolRing (basicClopen r)
  invFun U := ofBoolAlg ((asBoolAlgOrderIsoClopens R).symm (ofBoolRing U))
  left_inv r := by
    simp [asBoolAlgOrderIsoClopens_symm_basicClopen]
  right_inv U := by
    dsimp only; rw [← asBoolAlgOrderIsoClopens_apply, OrderIso.apply_symm_apply]; rfl
  map_mul' a b := by rw [basicClopen_mul, toBoolRing_inf]
  map_add' a b := by rw [basicClopen_add, toBoolRing_symmDiff]

/-- Forward action of `ringEquivClopens R` sends `r` to `toBoolRing (basicClopen r)`. -/
@[simp, grind =] theorem ringEquivClopens_apply (r : R) :
    ringEquivClopens R r = toBoolRing (basicClopen r) := rfl

/-- Inverse action of `ringEquivClopens R` via `asBoolAlgOrderIsoClopens R`. -/
@[simp, grind =] theorem ringEquivClopens_symm_apply
    (U : AsBoolRing (TopologicalSpace.Clopens (PrimeSpectrum R))) :
    (ringEquivClopens R).symm U =
      ofBoolAlg ((asBoolAlgOrderIsoClopens R).symm (ofBoolRing U)) :=
  rfl

/-- Applying `(ringEquivClopens R).symm` to `toBoolRing (basicClopen r)` recovers `r`. -/
@[grind =] theorem ringEquivClopens_symm_toBoolRing_basicClopen (r : R) :
    (ringEquivClopens R).symm (toBoolRing (basicClopen r)) = r :=
  (ringEquivClopens R).symm_apply_apply r

end StoneRepresentation

end BooleanRing

/-! ### 6. Nontrivial Positive and Separation Witnesses -/

section Witnesses

/-- `Int.castRingHom ℚ` is not maximal-contracting, since `(⊥ : Ideal ℤ)` is not maximal. -/
theorem RingHom.not_isMaximalContracting_int_rat :
    ¬ (Int.castRingHom ℚ).IsMaximalContracting := fun h ↦
  have hcomap : (⊥ : Ideal ℚ).comap (Int.castRingHom ℚ) = ⊥ :=
    Ideal.comap_bot_of_injective (Int.castRingHom ℚ) Int.cast_injective
  Int.not_isField <| Ring.isField_iff_maximal_bot.mpr
    (hcomap ▸ @RingHom.IsMaximalContracting.comap_isMaximal _ _ _ _ _ h ⊥ Ideal.bot_isMaximal)

namespace Int

/-- `ℤ` is a Jacobson ring (`IsJacobsonRing ℤ`), so `Opens (PrimeSpectrum ℤ)` is order-isomorphic
to `Opens (MaximalSpectrum ℤ)`. -/
instance instIsJacobsonRing : IsJacobsonRing ℤ := by
  refine TauCeti.isJacobsonRing_of_quotient_span_singleton ?_ fun x hx ↦ ?_
  · rw [eq_bot_iff]
    intro a ha; rw [Ideal.mem_bot]; by_contra ha0
    have hu := Ring.mem_jacobson_iff.mp ha 1
    have hu' := Ring.mem_jacobson_iff.mp ha (-1)
    rw [Int.isUnit_iff] at hu hu'; omega
  · have : NeZero x.natAbs := ⟨Int.natAbs_ne_zero.mpr hx⟩
    have : Finite (ℤ ⧸ Ideal.span {x}) :=
      Finite.of_equiv _ (Int.quotientSpanEquivZMod x).symm.toEquiv
    infer_instance

end Int

/-- Separation witness on `ℤ`: although `IsJacobsonRing ℤ` holds, `ℤ` does *not* have Krull
dimension at most zero (`¬ Ring.KrullDimLE 0 ℤ`). -/
theorem Int.not_krullDimLE_zero : ¬ Ring.KrullDimLE 0 ℤ :=
  fun _ ↦ Int.not_isField (Ring.isField_iff_maximal_bot.mpr Ideal.isPrime_bot.isMaximal')

/-- Separation witness on `ℤ`: `PrimeSpectrum ℤ` is *not* a `T1Space` (hence not Hausdorff), even
though `MaximalSpectrum ℤ` is `T1Space` and
`Opens (PrimeSpectrum ℤ) ≃o Opens (MaximalSpectrum ℤ)`. -/
theorem PrimeSpectrum.not_t1Space_int : ¬ T1Space (PrimeSpectrum ℤ) :=
  mt PrimeSpectrum.krullDimLE_zero_iff_t1Space.mpr Int.not_krullDimLE_zero

/-- Separation witness on `ℤ`: the dense embedding `MaximalSpectrum.toPrimeSpectrum (R := ℤ)` is
*not* surjective. -/
theorem MaximalSpectrum.not_surjective_toPrimeSpectrum_int :
    ¬ Function.Surjective (MaximalSpectrum.toPrimeSpectrum (R := ℤ)) :=
  mt MaximalSpectrum.surjective_toPrimeSpectrum_iff_krullDimLE_zero.mp Int.not_krullDimLE_zero

namespace BooleanRing

/-- Nontriviality of the four-element Boolean product ring `AsBoolRing (Bool × Bool)`. -/
scoped instance instNontrivialBoolProd : Nontrivial (AsBoolRing (Bool × Bool)) :=
  ⟨toBoolRing (false, false), toBoolRing (true, false), fun h ↦ by
    have h' : (false, false) = (true, false) := toBoolRing_inj.mp h
    exact Bool.false_ne_true (congrArg Prod.fst h')⟩

/-- Active non-vacuity witness on the nontrivial four-element Boolean ring
`AsBoolRing (Bool × Bool)`: its prime spectrum is Hausdorff and totally separated, and the
orthogonal idempotents `(true, false)` and `(false, true)` map to distinct clopen subsets under
`BooleanRing.ringEquivClopens`. -/
theorem ringEquivClopens_boolProd_ne :
    T2Space (PrimeSpectrum (AsBoolRing (Bool × Bool))) ∧
      TotallySeparatedSpace (PrimeSpectrum (AsBoolRing (Bool × Bool))) ∧
      BooleanRing.ringEquivClopens (AsBoolRing (Bool × Bool)) (toBoolRing (true, false)) ≠
        BooleanRing.ringEquivClopens (AsBoolRing (Bool × Bool)) (toBoolRing (false, true)) :=
  ⟨inferInstance, inferInstance, fun h ↦ by
    have h' := (BooleanRing.ringEquivClopens (AsBoolRing (Bool × Bool))).injective h
    have h'' : (true, false) = (false, true) := toBoolRing_inj.mp h'
    exact Bool.false_ne_true (congrArg Prod.fst h'').symm⟩

end BooleanRing

end Witnesses
