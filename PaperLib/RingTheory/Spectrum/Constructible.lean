module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.Topology.WithTopology
public import TauCeti.Topology.Spectral.ProConstructible

import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.ZMod

/-!
# Spectral Morphisms, Constructible Sets, and Finite Presentation on Prime Spectra

This module develops spectral functoriality, constructible-topology (patch) closedness and
properness, pro-constructible image and specialization-closure permanence, the sharp
characterization of constructible subsets of $\mathrm{Spec}(R)$ via finitely presented $R$-algebras,
and explicit separation witnesses on $\mathrm{Spec}(\mathbb{Z})$:

1. **Spectral pullback maps and patch functoriality (
 )**:
   - Every homomorphism $f: R \to S$ of commutative semirings induces a spectral map
     `PrimeSpectrum.comap f: PrimeSpectrum S → PrimeSpectrum R`
     (`PrimeSpectrum.isSpectralMap_comap`), bundled as `PrimeSpectrum.spectralComap f` with
     identity, composition, and continuous-map compatibility lemmas.
   - Preimage stability of constructible and pro-constructible subsets along `PrimeSpectrum.comap f`
     (`PrimeSpectrum.isConstructible_preimage_comap`,
     `PrimeSpectrum.isProConstructible_preimage_comap`), together with clopenness and
     pro-constructibility of constructible subsets of `PrimeSpectrum R`
     (`PrimeSpectrum.isClopen_constructibleTopology_of_isConstructible`,
     `PrimeSpectrum.isProConstructible_of_isConstructible`).
   - Induced continuous map `PrimeSpectrum.withConstructibleComap f` between the constructible
     (patch) spaces `WithConstructibleTopology (PrimeSpectrum S)` and
     `WithConstructibleTopology (PrimeSpectrum R)`, which is proper
     (`PrimeSpectrum.isProperMap_withConstructibleComap`) and closed
     (`PrimeSpectrum.isClosedMap_withConstructibleComap`).
   - Pro-constructibility, quasi-compactness, spectral subspace structure, Zariski closure via
     prime-ideal specialization, and Zariski-closedness criteria for images `comap f '' Z` of
     pro-constructible subsets $Z \subseteq \mathrm{Spec}(S)$ and for full spectral ranges
     `Set.range (comap f)`.
2. **Constructible subsets as ranges of finitely presented algebras
**:
   - Over a commutative ring $R$, every constructible subset $s \subseteq \mathrm{Spec}(R)$ is the
     image `Set.range (comap f)` of a finitely presented ring homomorphism $f: R \to S$
     (`PrimeSpectrum.exists_finitePresentation_range_comap_eq_of_isConstructible`), strengthening
     Mathlib's `PrimeSpectrum.exists_range_eq_of_isConstructible` (Stacks Tag 00F8) with finite
     presentation via finite products of principal localizations of finitely presented quotients.
   - Combined with Chevalley's theorem (`PrimeSpectrum.isConstructible_range_comap`), this yields
     both the exact characterization
     `PrimeSpectrum.isConstructible_iff_exists_finitePresentation_range_comap` and the three-way
     `List.TFAE` theorem `PrimeSpectrum.isConstructible_tfae`.
3. **Constructible versus pro-constructible witnesses on $\mathrm{Spec}(\mathbb{Z})$
**:
   - The generic point singleton $\{\langle 0 \rangle\} \subseteq \mathrm{Spec}(\mathbb{Z})$ equals
     $\mathrm{im}(\mathrm{Spec}(\mathbb{Q}) \to \mathrm{Spec}(\mathbb{Z})) = \bigcap_{n \ge 1} D(n)$
     and is pro-constructible, stable under generalization, and Zariski dense, yet neither Zariski
     open nor constructible (`PrimeSpectrum.not_isOpen_singleton_bot_int`,
     `PrimeSpectrum.not_isConstructible_singleton_bot_int`), whence $\mathbb{Z} \to \mathbb{Q}$ is
     not of finite presentation (`PrimeSpectrum.not_finitePresentation_int_rat`).
   - Conversely, the distinguished open $D(2) = \mathrm{im}(\mathrm{Spec}(\mathbb{Z}[1/2]) \to
     \mathrm{Spec}(\mathbb{Z}))$ and the closed singleton $\{\langle 2 \rangle\} =
     \mathrm{im}(\mathrm{Spec}(\mathbb{F}_2) \to \mathrm{Spec}(\mathbb{Z}))$ are genuine
     constructible subsets realized by finitely presented $\mathbb{Z}$-algebras
     (`PrimeSpectrum.isConstructible_basicOpen_two_int`,
     `PrimeSpectrum.isConstructible_singleton_span_two_int`).

## Main declarations

- `PrimeSpectrum.isSpectralMap_comap`, `PrimeSpectrum.spectralComap`,
  `PrimeSpectrum.spectralComap_def`, `PrimeSpectrum.coe_spectralComap`,
  `PrimeSpectrum.spectralComap_apply`, `PrimeSpectrum.spectralComap_id`,
  `PrimeSpectrum.spectralComap_comp`, `PrimeSpectrum.toContinuousMap_spectralComap`
- `PrimeSpectrum.isClopen_constructibleTopology_of_isConstructible`,
  `PrimeSpectrum.isProConstructible_of_isConstructible`,
  `PrimeSpectrum.isProConstructible_basicOpen`, `PrimeSpectrum.isProConstructible_zeroLocus`,
  `PrimeSpectrum.isConstructible_preimage_comap`, `PrimeSpectrum.isProConstructible_preimage_comap`
- `PrimeSpectrum.withConstructibleComap`, `PrimeSpectrum.withConstructibleComap_def`,
  `PrimeSpectrum.coe_withConstructibleComap`, `PrimeSpectrum.withConstructibleComap_apply`,
  `PrimeSpectrum.ofTopology_withConstructibleComap_apply`,
  `PrimeSpectrum.withConstructibleComap_toTopology`, `PrimeSpectrum.withConstructibleComap_id`,
  `PrimeSpectrum.withConstructibleComap_comp`, `PrimeSpectrum.isProperMap_withConstructibleComap`,
  `PrimeSpectrum.isClosedMap_withConstructibleComap`
- `PrimeSpectrum.isProConstructible_image_comap`, `PrimeSpectrum.isProConstructible_range_comap`,
  `PrimeSpectrum.isCompact_image_comap_of_isProConstructible`,
  `PrimeSpectrum.isCompact_range_comap`,
  `PrimeSpectrum.spectralSpace_image_comap_of_isProConstructible`,
  `PrimeSpectrum.spectralSpace_range_comap`,
  `PrimeSpectrum.closure_image_comap_of_isProConstructible`,
  `PrimeSpectrum.closure_range_comap_eq_setOf_exists_le`,
  `PrimeSpectrum.isClosed_image_comap_iff_stableUnderSpecialization`,
  `PrimeSpectrum.isClosed_range_comap_iff_stableUnderSpecialization`
- `PrimeSpectrum.exists_finitePresentation_range_comap_eq_of_isConstructible`,
  `PrimeSpectrum.isConstructible_iff_exists_finitePresentation_range_comap`,
  `PrimeSpectrum.isConstructible_tfae`
- `PrimeSpectrum.range_comap_ratCast_eq_singleton_bot`,
  `PrimeSpectrum.singleton_bot_int_eq_iInter_basicOpen`,
  `PrimeSpectrum.isProConstructible_singleton_bot_int`,
  `PrimeSpectrum.stableUnderGeneralization_singleton_bot_int`,
  `PrimeSpectrum.dense_singleton_bot_int`, `PrimeSpectrum.not_isOpen_singleton_bot_int`,
  `PrimeSpectrum.not_isConstructible_singleton_bot_int`,
  `PrimeSpectrum.not_finitePresentation_int_rat`,
  `PrimeSpectrum.spanTwoInt`, `PrimeSpectrum.isConstructible_basicOpen_two_int`,
  `PrimeSpectrum.isConstructible_singleton_span_two_int`,
  `PrimeSpectrum.exists_nontrivial_isProConstructible_not_isConstructible`,
  `PrimeSpectrum.exists_nontrivial_isConstructible_range_comap`
-/

@[expose] public section

open Topology

namespace PrimeSpectrum

/-! ### Spectral functoriality, constructible topology, and pro-constructible images -/

section CommSemiring

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- For every homomorphism $f : R \to S$ of commutative semirings, the contravariant pullback map
`PrimeSpectrum.comap f : PrimeSpectrum S → PrimeSpectrum R` is a spectral map: it is continuous and
pulls every quasi-compact open subset of $\mathrm{Spec}(R)$ back to a quasi-compact subset of
$\mathrm{Spec}(S)$. -/
theorem isSpectralMap_comap (f : R →+* S) : IsSpectralMap (comap f) := by
  refine TauCeti.isSpectralMap_of_isTopologicalBasis isTopologicalBasis_basic_opens
    (continuous_comap f) ?_
  rintro _ ⟨r, rfl⟩
  change IsCompact (basicOpen (f r) : Set (PrimeSpectrum S))
  exact isCompact_basicOpen (f r)

/-- The contravariant prime-spectrum pullback along a homomorphism $f : R \to S$ of commutative
semirings, bundled as a `SpectralMap (PrimeSpectrum S) (PrimeSpectrum R)`. -/
def spectralComap (f : R →+* S) : SpectralMap (PrimeSpectrum S) (PrimeSpectrum R) where
  toFun := comap f
  spectral' := isSpectralMap_comap f

/-- Definitional unfolding of `PrimeSpectrum.spectralComap`. -/
theorem spectralComap_def (f : R →+* S) :
    spectralComap f = ⟨comap f, isSpectralMap_comap f⟩ :=
  rfl

/-- The underlying function of `PrimeSpectrum.spectralComap f` is `PrimeSpectrum.comap f`. -/
@[simp, grind =]
theorem coe_spectralComap (f : R →+* S) :
    ⇑(spectralComap f) = comap f :=
  rfl

/-- Applying `PrimeSpectrum.spectralComap f` to a prime `p` yields `PrimeSpectrum.comap f p`. -/
@[simp, grind =]
theorem spectralComap_apply (f : R →+* S) (p : PrimeSpectrum S) :
    spectralComap f p = comap f p :=
  rfl

/-- Contravariant identity law for `PrimeSpectrum.spectralComap`:
$\mathrm{Spec}(\mathrm{id}_R) = \mathrm{id}_{\mathrm{Spec}(R)}$. -/
@[simp]
theorem spectralComap_id :
    spectralComap (RingHom.id R) = SpectralMap.id (PrimeSpectrum R) := by
  ext p
  rfl

/-- Contravariant composition law for `PrimeSpectrum.spectralComap`: for homomorphisms
$f : R \to S$ and $g : S \to T$ of commutative semirings,
$\mathrm{Spec}(g \circ f) = \mathrm{Spec}(f) \circ \mathrm{Spec}(g)$. -/
@[simp]
theorem spectralComap_comp (f : R →+* S) (g : S →+* T) :
    spectralComap (g.comp f) = (spectralComap f).comp (spectralComap g) := by
  ext p
  rfl

/-- The underlying continuous map of `PrimeSpectrum.spectralComap f` is `PrimeSpectrum.comap f`
bundled with `PrimeSpectrum.continuous_comap f`. -/
@[simp]
theorem toContinuousMap_spectralComap (f : R →+* S) :
    (spectralComap f).toContinuousMap = ⟨comap f, continuous_comap f⟩ :=
  rfl

/-- Every constructible subset of $\mathrm{Spec}(R)$ is clopen in the constructible (patch)
topology on $\mathrm{Spec}(R)$. -/
theorem isClopen_constructibleTopology_of_isConstructible {E : Set (PrimeSpectrum R)}
    (hE : IsConstructible E) : IsClopen[constructibleTopology (PrimeSpectrum R)] E := by
  have hopen {F : Set (PrimeSpectrum R)} (hF : IsConstructible F) :
      IsOpen[constructibleTopology (PrimeSpectrum R)] F := by
    rw [constructibleTopology_eq_generateFrom_isConstructible]
    exact TopologicalSpace.isOpen_generateFrom_of_mem hF
  exact ⟨(@isOpen_compl_iff _ _ (constructibleTopology (PrimeSpectrum R))).mp (hopen hE.compl),
    hopen hE⟩

/-- Every constructible subset of $\mathrm{Spec}(R)$ is pro-constructible. -/
theorem isProConstructible_of_isConstructible {E : Set (PrimeSpectrum R)}
    (hE : IsConstructible E) : TauCeti.IsProConstructible E :=
  TauCeti.isProConstructible_iff_isClosed.mpr
    (isClopen_constructibleTopology_of_isConstructible hE).1

/-- Every distinguished open $D(r) \subseteq \mathrm{Spec}(R)$ is pro-constructible. -/
theorem isProConstructible_basicOpen (r : R) :
    TauCeti.IsProConstructible (basicOpen r : Set (PrimeSpectrum R)) :=
  (isCompact_basicOpen r).isProConstructible isOpen_basicOpen

/-- Every Zariski zero locus $V(s) \subseteq \mathrm{Spec}(R)$ is pro-constructible. -/
theorem isProConstructible_zeroLocus (s : Set R) :
    TauCeti.IsProConstructible (zeroLocus s) :=
  (isClosed_zeroLocus s).isProConstructible

/-- Preimage stability of constructible sets along prime-spectrum pullback: for any homomorphism
$f : R \to S$ of commutative semirings and constructible subset $E \subseteq \mathrm{Spec}(R)$, the
preimage $(\mathrm{Spec}(f))^{-1}(E)$ is constructible in $\mathrm{Spec}(S)$. -/
theorem isConstructible_preimage_comap (f : R →+* S) {E : Set (PrimeSpectrum R)}
    (hE : IsConstructible E) : IsConstructible (comap f ⁻¹' E) :=
  (isSpectralMap_comap f).isConstructible_preimage hE

/-- Preimage stability of pro-constructible sets along prime-spectrum pullback: for any
homomorphism $f : R \to S$ of commutative semirings and pro-constructible subset
$F \subseteq \mathrm{Spec}(R)$, the preimage $(\mathrm{Spec}(f))^{-1}(F)$ is pro-constructible in
$\mathrm{Spec}(S)$. -/
theorem isProConstructible_preimage_comap (f : R →+* S) {F : Set (PrimeSpectrum R)}
    (hF : TauCeti.IsProConstructible F) : TauCeti.IsProConstructible (comap f ⁻¹' F) :=
  hF.preimage (isSpectralMap_comap f)

/-- The continuous pullback map $\mathrm{Spec}(S)_{\mathrm{cons}} \to
\mathrm{Spec}(R)_{\mathrm{cons}}$ between constructible (patch) topologies induced by a homomorphism
$f : R \to S$ of commutative semirings. -/
def withConstructibleComap (f : R →+* S) :
    C(WithConstructibleTopology (PrimeSpectrum S),
      WithConstructibleTopology (PrimeSpectrum R)) where
  toFun := WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) ∘
    comap f ∘ WithTopology.ofTopology
  continuous_toFun := (isSpectralMap_comap f).continuous_withConstructibleTopology

/-- Definitional unfolding of `PrimeSpectrum.withConstructibleComap`. -/
theorem withConstructibleComap_def (f : R →+* S) :
    withConstructibleComap f =
      ⟨WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) ∘
        comap f ∘ WithTopology.ofTopology,
        (isSpectralMap_comap f).continuous_withConstructibleTopology⟩ :=
  rfl

/-- Underlying function of `PrimeSpectrum.withConstructibleComap f`. -/
@[simp, grind =]
theorem coe_withConstructibleComap (f : R →+* S) :
    ⇑(withConstructibleComap f) =
      WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) ∘
        comap f ∘ WithTopology.ofTopology :=
  rfl

/-- Evaluation of `PrimeSpectrum.withConstructibleComap f` at a point of the constructible topology
on `PrimeSpectrum S`. -/
@[simp, grind =]
theorem withConstructibleComap_apply (f : R →+* S)
    (p : WithConstructibleTopology (PrimeSpectrum S)) :
    withConstructibleComap f p =
      WithTopology.toTopology (constructibleTopology (PrimeSpectrum R))
        (comap f (WithTopology.ofTopology p)) :=
  rfl

/-- Forgetting the constructible topology after `PrimeSpectrum.withConstructibleComap f` yields
`PrimeSpectrum.comap f`. -/
@[simp, grind =]
theorem ofTopology_withConstructibleComap_apply (f : R →+* S)
    (p : WithConstructibleTopology (PrimeSpectrum S)) :
    WithTopology.ofTopology (withConstructibleComap f p) =
      comap f (WithTopology.ofTopology p) :=
  rfl

/-- Action of `PrimeSpectrum.withConstructibleComap f` on an element transported via
`WithTopology.toTopology`. -/
@[simp, grind =]
theorem withConstructibleComap_toTopology (f : R →+* S) (p : PrimeSpectrum S) :
    withConstructibleComap f
      (WithTopology.toTopology (constructibleTopology (PrimeSpectrum S)) p) =
      WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) (comap f p) :=
  rfl

/-- Contravariant identity law for `PrimeSpectrum.withConstructibleComap` on constructible
topologies. -/
@[simp]
theorem withConstructibleComap_id :
    withConstructibleComap (RingHom.id R) =
      ContinuousMap.id (WithConstructibleTopology (PrimeSpectrum R)) := by
  ext p
  rfl

/-- Contravariant composition law for `PrimeSpectrum.withConstructibleComap` on constructible
topologies. -/
@[simp]
theorem withConstructibleComap_comp (f : R →+* S) (g : S →+* T) :
    withConstructibleComap (g.comp f) =
      (withConstructibleComap f).comp (withConstructibleComap g) := by
  ext p
  rfl

/-- Viewed between constructible (patch) topologies, `PrimeSpectrum.withConstructibleComap f` is a
proper map, being a continuous map from the compact space $\mathrm{Spec}(S)_{\mathrm{cons}}$ to the
Hausdorff space $\mathrm{Spec}(R)_{\mathrm{cons}}$. -/
theorem isProperMap_withConstructibleComap (f : R →+* S) :
    IsProperMap (withConstructibleComap f) :=
  (withConstructibleComap f).continuous.isProperMap

/-- Viewed between constructible (patch) topologies, `PrimeSpectrum.withConstructibleComap f` is a
closed map. -/
theorem isClosedMap_withConstructibleComap (f : R →+* S) :
    IsClosedMap (withConstructibleComap f) :=
  (isProperMap_withConstructibleComap f).isClosedMap

/-- For any homomorphism $f : R \to S$ of commutative semirings and any pro-constructible subset
$Z \subseteq \mathrm{Spec}(S)$, the image `comap f '' Z` is pro-constructible in
$\mathrm{Spec}(R)$. -/
theorem isProConstructible_image_comap (f : R →+* S) {Z : Set (PrimeSpectrum S)}
    (hZ : TauCeti.IsProConstructible Z) : TauCeti.IsProConstructible (comap f '' Z) :=
  hZ.image (isSpectralMap_comap f)

/-- For any homomorphism $f : R \to S$ of commutative semirings, the spectral range
`Set.range (comap f)` is pro-constructible in $\mathrm{Spec}(R)$. -/
theorem isProConstructible_range_comap (f : R →+* S) :
    TauCeti.IsProConstructible (Set.range (comap f)) := by
  rw [← Set.image_univ]
  exact isProConstructible_image_comap f TauCeti.isProConstructible_univ

/-- For any homomorphism $f : R \to S$ of commutative semirings and any pro-constructible subset
$Z \subseteq \mathrm{Spec}(S)$, the image `comap f '' Z` is quasi-compact in the Zariski topology on
$\mathrm{Spec}(R)$. -/
theorem isCompact_image_comap_of_isProConstructible (f : R →+* S) {Z : Set (PrimeSpectrum S)}
    (hZ : TauCeti.IsProConstructible Z) : IsCompact (comap f '' Z) :=
  (isProConstructible_image_comap f hZ).isCompact

/-- For any homomorphism $f : R \to S$ of commutative semirings, `Set.range (comap f)` is
quasi-compact in $\mathrm{Spec}(R)$. -/
theorem isCompact_range_comap (f : R →+* S) :
    IsCompact (Set.range (comap f)) :=
  (isProConstructible_range_comap f).isCompact

/-- For any homomorphism $f : R \to S$ of commutative semirings and any pro-constructible subset
$Z \subseteq \mathrm{Spec}(S)$, the subspace `comap f '' Z` of $\mathrm{Spec}(R)$ is a spectral
space. -/
theorem spectralSpace_image_comap_of_isProConstructible (f : R →+* S)
    {Z : Set (PrimeSpectrum S)} (hZ : TauCeti.IsProConstructible Z) :
    SpectralSpace (comap f '' Z) :=
  (isProConstructible_image_comap f hZ).spectralSpace

/-- For any homomorphism $f : R \to S$ of commutative semirings, the range `Set.range (comap f)`
equipped with the subspace topology from $\mathrm{Spec}(R)$ is a spectral space. -/
theorem spectralSpace_range_comap (f : R →+* S) :
    SpectralSpace (Set.range (comap f)) :=
  (isProConstructible_range_comap f).spectralSpace

/-- For any homomorphism $f : R \to S$ of commutative semirings and any pro-constructible subset
$Z \subseteq \mathrm{Spec}(S)$, the Zariski closure of `comap f '' Z` equals its specialization
closure $\{\mathfrak{p} \in \mathrm{Spec}(R) \mid \exists \mathfrak{q} \in Z,\;
f^{-1}(\mathfrak{q}) \subseteq \mathfrak{p}\}$. -/
theorem closure_image_comap_of_isProConstructible (f : R →+* S) {Z : Set (PrimeSpectrum S)}
    (hZ : TauCeti.IsProConstructible Z) :
    closure (comap f '' Z) =
      {p : PrimeSpectrum R | ∃ q ∈ Z, (comap f q).asIdeal ≤ p.asIdeal} := by
  rw [(isProConstructible_image_comap f hZ).closure_eq_setOfPred_specializes]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, ← le_iff_specializes, ← asIdeal_le_asIdeal]
  exact ⟨fun ⟨_, ⟨q, hqZ, rfl⟩, hle⟩ ↦ ⟨q, hqZ, hle⟩,
    fun ⟨q, hqZ, hle⟩ ↦ ⟨comap f q, ⟨q, hqZ, rfl⟩, hle⟩⟩

/-- For any homomorphism $f : R \to S$ of commutative semirings, the Zariski closure of
`Set.range (comap f)` equals its specialization closure
$\{\mathfrak{p} \in \mathrm{Spec}(R) \mid \exists \mathfrak{q} \in \mathrm{Spec}(S),\;
f^{-1}(\mathfrak{q}) \subseteq \mathfrak{p}\}$. -/
theorem closure_range_comap_eq_setOf_exists_le (f : R →+* S) :
    closure (Set.range (comap f)) =
      {p : PrimeSpectrum R | ∃ q : PrimeSpectrum S, (comap f q).asIdeal ≤ p.asIdeal} := by
  rw [← Set.image_univ,
    closure_image_comap_of_isProConstructible f TauCeti.isProConstructible_univ]
  simp

/-- For any homomorphism $f : R \to S$ of commutative semirings and any pro-constructible subset
$Z \subseteq \mathrm{Spec}(S)$, the image `comap f '' Z` is Zariski closed in $\mathrm{Spec}(R)$ if
and only if it is stable under specialization. -/
theorem isClosed_image_comap_iff_stableUnderSpecialization (f : R →+* S)
    {Z : Set (PrimeSpectrum S)} (hZ : TauCeti.IsProConstructible Z) :
    IsClosed (comap f '' Z) ↔ StableUnderSpecialization (comap f '' Z) :=
  (isProConstructible_image_comap f hZ).isClosed_iff_stableUnderSpecialization

/-- For any homomorphism $f : R \to S$ of commutative semirings, the range `Set.range (comap f)` is
Zariski closed in $\mathrm{Spec}(R)$ if and only if it is stable under specialization. -/
theorem isClosed_range_comap_iff_stableUnderSpecialization (f : R →+* S) :
    IsClosed (Set.range (comap f)) ↔ StableUnderSpecialization (Set.range (comap f)) :=
  (isProConstructible_range_comap f).isClosed_iff_stableUnderSpecialization

end CommSemiring

/-! ### Constructible subsets as ranges of finitely presented algebras -/

section CommRing

universe u

/-- For any basic constructible datum $C = (f, g_1, \dots, g_n)$ over a commutative ring $R$, the
basic locally closed piece $V(g_1, \dots, g_n) \setminus V(f)$ equals the image under
$\mathrm{Spec}(R / I) \to \mathrm{Spec}(R)$ of the distinguished open $D(\overline{f})$, where
$I = (g_1, \dots, g_n)$. -/
private lemma basicConstructibleSetData_toSet_eq_image_quotient {R : Type u} [CommRing R]
    (C : BasicConstructibleSetData R) :
    let I : Ideal R := Ideal.span (Set.range C.g)
    C.toSet =
      comap (Ideal.Quotient.mk I) ''
        (basicOpen (Ideal.Quotient.mk I C.f) : Set (PrimeSpectrum (R ⧸ I))) := by
  intro I
  symm
  rw [← comap_basicOpen, TopologicalSpace.Opens.coe_comap, ContinuousMap.coe_mk,
    Set.image_preimage_eq_inter_range,
    range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, BasicConstructibleSetData.toSet,
    Set.sdiff_eq_compl_inter, basicOpen_eq_zeroLocus_compl, Ideal.mk_ker, zeroLocus_span]

/-- Given a finite family of finitely generated ideals $I_a \subseteq R$ and elements
$f_a \in R / I_a$, the finite product $\prod_{a \in A} (R / I_a)_{f_a}$ of principal localizations
is finitely presented over $R$ and its prime-spectrum range equals
$\bigcup_{a \in A} \pi_a^*(D(f_a))$. -/
private lemma finitePresentation_and_range_pi_away_quotient {R : Type u} [CommRing R]
    {A : Type u} [Finite A] (I : A → Ideal R) (f : ∀ a, R ⧸ I a) (hIfg : ∀ a, (I a).FG) :
    let S : Type u := Π a : A, Localization.Away (f a)
    (algebraMap R S).FinitePresentation ∧
      Set.range (comap (algebraMap R S)) =
        ⋃ a, comap (Ideal.Quotient.mk (I a)) ''
          (basicOpen (f a) : Set (PrimeSpectrum (R ⧸ I a))) := by
  intro S
  have hfp_a (a : A) : Algebra.FinitePresentation R (Localization.Away (f a)) := by
    have : Algebra.FinitePresentation R (R ⧸ I a) := Algebra.FinitePresentation.quotient (hIfg a)
    have : Algebra.FinitePresentation (R ⧸ I a) (Localization.Away (f a)) :=
      IsLocalization.Away.finitePresentation (f a)
    exact Algebra.FinitePresentation.trans R (R ⧸ I a) (Localization.Away (f a))
  refine ⟨RingHom.finitePresentation_algebraMap.mpr inferInstance, ?_⟩
  rw [← iUnion_range_comap_comp_evalRingHom]
  refine Set.iUnion_congr fun a ↦ ?_
  trans comap (Ideal.Quotient.mk (I a)) ''
      Set.range (comap (algebraMap (R ⧸ I a) (Localization.Away (f a))))
  · rw [← Set.range_comp]
    rfl
  · rw [localization_away_comap_range _ (f a)]

/-- **Stacks Tag 00F8 (with finite presentation)**: over a commutative ring $R$, every constructible
subset $s \subseteq \mathrm{Spec}(R)$ is the image `Set.range (comap f)` of $\mathrm{Spec}(S) \to
\mathrm{Spec}(R)$ for a commutative ring $S$ and a finitely presented ring homomorphism
$f : R \to S$. -/
theorem exists_finitePresentation_range_comap_eq_of_isConstructible
    {R : Type u} [CommRing R] {s : Set (PrimeSpectrum R)} (hs : IsConstructible s) :
    ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
      f.FinitePresentation ∧ Set.range (comap f) = s := by
  classical
  obtain ⟨D, rfl⟩ := exists_constructibleSetData_iff.mpr hs
  let I : D → Ideal R := fun C ↦ Ideal.span (Set.range C.val.g)
  let f : ∀ C : D, R ⧸ I C := fun C ↦ Ideal.Quotient.mk (I C) C.val.f
  have hIfg (C : D) : (I C).FG := ⟨Finset.univ.image C.val.g, by simp [I]⟩
  obtain ⟨hfp, hrange⟩ := finitePresentation_and_range_pi_away_quotient I f hIfg
  refine ⟨Π C : D, Localization.Away (f C), inferInstance, algebraMap R _, hfp, ?_⟩
  rw [hrange, ConstructibleSetData.toSet]
  simp_rw [← Finset.mem_coe, Set.biUnion_eq_iUnion]
  exact Set.iUnion_congr fun C ↦ (basicConstructibleSetData_toSet_eq_image_quotient C.val).symm

/-- **Characterization of constructible subsets via finitely presented algebras**: over a
commutative ring $R$, a subset $s \subseteq \mathrm{Spec}(R)$ is constructible if and only if there
exist a commutative ring $S$ and a finitely presented ring homomorphism $f : R \to S$ with
`Set.range (comap f) = s`. -/
theorem isConstructible_iff_exists_finitePresentation_range_comap
    {R : Type u} [CommRing R] {s : Set (PrimeSpectrum R)} :
    IsConstructible s ↔
      ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
        f.FinitePresentation ∧ Set.range (comap f) = s := by
  refine ⟨exists_finitePresentation_range_comap_eq_of_isConstructible, ?_⟩
  rintro ⟨S, _, f, hf, rfl⟩
  exact isConstructible_range_comap hf

/-- **Three-way characterization of constructible subsets of $\mathrm{Spec}(R)$**: for a commutative
ring $R$ and a subset $s \subseteq \mathrm{Spec}(R)$, the following conditions are equivalent:
1. $s$ is constructible in $\mathrm{Spec}(R)$;
2. there exist a commutative ring $S$ and a finitely presented ring homomorphism $f : R \to S$ such
   that `Set.range (comap f) = s`;
3. there exist a finite index type $A$, finitely generated ideals $I_a \subseteq R$, and elements
   $f_a \in R / I_a$ ($a \in A$) such that $s = \bigcup_{a \in A} \pi_a^*(D(f_a))$, where
   $\pi_a : R \to R / I_a$ is the quotient homomorphism. -/
theorem isConstructible_tfae {R : Type u} [CommRing R] (s : Set (PrimeSpectrum R)) :
    List.TFAE [
      IsConstructible s,
      ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
        f.FinitePresentation ∧ Set.range (comap f) = s,
      ∃ (A : Type u) (_ : Finite A) (I : A → Ideal R) (f : ∀ a, R ⧸ I a),
        (∀ a, (I a).FG) ∧
          s = ⋃ a, comap (Ideal.Quotient.mk (I a)) ''
            (basicOpen (f a) : Set (PrimeSpectrum (R ⧸ I a)))] := by
  tfae_have 2 → 1 := by
    rintro ⟨S, _, g, hg, rfl⟩
    exact isConstructible_range_comap hg
  tfae_have 1 → 3 := by
    intro hs
    classical
    obtain ⟨D, rfl⟩ := exists_constructibleSetData_iff.mpr hs
    refine ⟨D, inferInstance,
      fun a ↦ Ideal.span (Set.range a.val.g),
      fun a ↦ Ideal.Quotient.mk (Ideal.span (Set.range a.val.g)) a.val.f,
      fun a ↦ ⟨Finset.univ.image a.val.g, by simp⟩, ?_⟩
    rw [ConstructibleSetData.toSet]
    simp_rw [← Finset.mem_coe, Set.biUnion_eq_iUnion]
    exact Set.iUnion_congr fun a ↦ basicConstructibleSetData_toSet_eq_image_quotient a.val
  tfae_have 3 → 2 := by
    rintro ⟨A, _, I, f, hIfg, rfl⟩
    obtain ⟨hfp, hrange⟩ := finitePresentation_and_range_pi_away_quotient I f hIfg
    exact ⟨Π a : A, Localization.Away (f a), inferInstance, algebraMap R _, hfp, hrange⟩
  tfae_finish

end CommRing

/-! ### Constructible versus pro-constructible witnesses on `Spec ℤ` -/

section IntWitnesses

/-- The image of $\mathrm{Spec}(\mathbb{Q}) \to \mathrm{Spec}(\mathbb{Z})$ along the canonical cast
homomorphism $\mathbb{Z} \to \mathbb{Q}$ is the generic point singleton $\{\langle 0 \rangle\}$. -/
theorem range_comap_ratCast_eq_singleton_bot :
    Set.range (comap (Int.castRingHom ℚ)) = {(⊥ : PrimeSpectrum ℤ)} := by
  rw [Set.range_unique, Set.singleton_eq_singleton_iff]
  change comap (Int.castRingHom ℚ) ⊥ = ⊥
  ext x
  simp

/-- On $\mathrm{Spec}(\mathbb{Z})$, the generic singleton $\{\langle 0 \rangle\}$ is the countable
intersection $\bigcap_{n \ge 1} D(n)$ of nonempty distinguished quasi-compact opens. -/
theorem singleton_bot_int_eq_iInter_basicOpen :
    ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) =
      ⋂ (n : ℕ) (_ : 1 ≤ n), (basicOpen (n : ℤ) : Set (PrimeSpectrum ℤ)) := by
  ext p
  simp only [Set.mem_singleton_iff, Set.mem_iInter, SetLike.mem_coe, mem_basicOpen]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl n hn
    rw [asIdeal_bot, Ideal.mem_bot]
    exact Nat.cast_ne_zero.mpr (by omega)
  · ext m
    rw [asIdeal_bot, Ideal.mem_bot]
    refine ⟨fun hm ↦ ?_, fun hm ↦ hm.symm ▸ p.asIdeal.zero_mem⟩
    by_contra hm_ne
    have hpos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm_ne
    have hmem : (m.natAbs : ℤ) ∈ p.asIdeal := by
      rcases Int.natAbs_eq m with h_eq | h_eq
      · rwa [← h_eq]
      · rw [← neg_eq_iff_eq_neg.mpr h_eq]
        exact p.asIdeal.neg_mem hm
    exact h m.natAbs hpos hmem

/-- The generic point singleton $\{\langle 0 \rangle\}$ in $\mathrm{Spec}(\mathbb{Z})$ is
pro-constructible. -/
theorem isProConstructible_singleton_bot_int :
    TauCeti.IsProConstructible ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) := by
  rw [← range_comap_ratCast_eq_singleton_bot]
  exact isProConstructible_range_comap (Int.castRingHom ℚ)

/-- The generic point singleton $\{\langle 0 \rangle\}$ in $\mathrm{Spec}(\mathbb{Z})$ is stable
under generalization. -/
theorem stableUnderGeneralization_singleton_bot_int :
    StableUnderGeneralization ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) := by
  rintro p q hpq hp
  rw [Set.mem_singleton_iff] at hp ⊢
  subst hp
  exact le_bot_iff.mp ((le_iff_specializes q ⊥).mpr hpq)

/-- The generic point singleton $\{\langle 0 \rangle\}$ is Zariski dense in
$\mathrm{Spec}(\mathbb{Z})$. -/
theorem dense_singleton_bot_int :
    Dense ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) := by
  rw [dense_iff_closure_eq, closure_singleton, asIdeal_bot, zeroLocus_bot]

/-- The generic point singleton $\{\langle 0 \rangle\}$ is not Zariski open in
$\mathrm{Spec}(\mathbb{Z})$: every nonempty distinguished open $D(m)$ ($m \ne 0$) contains a maximal
ideal $\langle p \rangle$ for any prime $p > |m|$. -/
theorem not_isOpen_singleton_bot_int :
    ¬ IsOpen ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) := by
  intro hopen
  obtain ⟨_, ⟨m, rfl⟩, hm0, hsub⟩ :=
    isTopologicalBasis_basic_opens.mem_nhds_iff.mp (hopen.mem_nhds rfl)
  have hm_ne : m ≠ 0 := by
    simpa [mem_basicOpen] using hm0
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (m.natAbs + 1)
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  let P : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)},
    (Ideal.span_singleton_prime hp_prime_int.ne_zero).mpr hp_prime_int⟩
  have hPm : P ∈ basicOpen m := by
    rw [mem_basicOpen, Ideal.mem_span_singleton]
    intro hdvd
    have hdvd_nat : p ∣ m.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_ne) hdvd_nat
    omega
  have hPbot : P = ⊥ := Set.mem_singleton_iff.mp (hsub hPm)
  have hp_zero : (p : ℤ) ∈ (⊥ : Ideal ℤ) := by
    have hpP : (p : ℤ) ∈ P.asIdeal := Ideal.subset_span rfl
    rwa [hPbot, asIdeal_bot] at hpP
  exact hp_prime_int.ne_zero hp_zero

/-- The generic point singleton $\{\langle 0 \rangle\}$ is not constructible in
$\mathrm{Spec}(\mathbb{Z})$, separating pro-constructible spectral ranges from constructible sets on
a nontrivial non-discrete prime spectrum. -/
theorem not_isConstructible_singleton_bot_int :
    ¬ IsConstructible ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) := by
  intro hcons
  exact not_isOpen_singleton_bot_int
    (isOpen_of_stableUnderGeneralization_of_isConstructible
      stableUnderGeneralization_singleton_bot_int hcons)

/-- The canonical ring homomorphism $\mathbb{Z} \to \mathbb{Q}$ is not of finite presentation, as
its spectral range $\{\langle 0 \rangle\} \subseteq \mathrm{Spec}(\mathbb{Z})$ is not constructible.
-/
theorem not_finitePresentation_int_rat :
    ¬ (Int.castRingHom ℚ).FinitePresentation := by
  intro hfp
  have hcons : IsConstructible (Set.range (comap (Int.castRingHom ℚ))) :=
    isConstructible_range_comap hfp
  rw [range_comap_ratCast_eq_singleton_bot] at hcons
  exact not_isConstructible_singleton_bot_int hcons

/-- The principal localization $\mathbb{Z} \to \mathbb{Z}[1/2]$ is of finite presentation. -/
theorem finitePresentation_away_two_int :
    (algebraMap ℤ (Localization.Away (2 : ℤ))).FinitePresentation := by
  rw [RingHom.finitePresentation_algebraMap]
  exact IsLocalization.Away.finitePresentation (2 : ℤ)

/-- The spectral range of $\mathrm{Spec}(\mathbb{Z}[1/2]) \to \mathrm{Spec}(\mathbb{Z})$ is the
distinguished open $D(2)$. -/
theorem range_comap_away_two_eq_basicOpen_two :
    Set.range (comap (algebraMap ℤ (Localization.Away (2 : ℤ)))) =
      (basicOpen (2 : ℤ) : Set (PrimeSpectrum ℤ)) :=
  localization_away_comap_range (Localization.Away (2 : ℤ)) (2 : ℤ)

/-- Positive constructible witness on $\mathrm{Spec}(\mathbb{Z})$: the distinguished open $D(2)$ is
constructible, realized by the finitely presented localization $\mathbb{Z}[1/2]$. -/
theorem isConstructible_basicOpen_two_int :
    IsConstructible (basicOpen (2 : ℤ) : Set (PrimeSpectrum ℤ)) := by
  rw [← range_comap_away_two_eq_basicOpen_two]
  exact isConstructible_range_comap finitePresentation_away_two_int

/-- The closed point $\langle 2 \rangle \in \mathrm{Spec}(\mathbb{Z})$ corresponding to the prime
ideal $(2) \subseteq \mathbb{Z}$. -/
def spanTwoInt : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩

/-- Definitional unfolding of `PrimeSpectrum.spanTwoInt`. -/
theorem spanTwoInt_def :
    spanTwoInt =
      ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩ :=
  rfl

/-- The underlying ideal of `PrimeSpectrum.spanTwoInt` is `Ideal.span {(2 : ℤ)}`. -/
@[simp, grind =]
theorem asIdeal_spanTwoInt : spanTwoInt.asIdeal = Ideal.span {(2 : ℤ)} :=
  rfl

/-- The quotient cast $\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ is of finite presentation. -/
theorem finitePresentation_zmodTwo_int :
    (Int.castRingHom (ZMod 2)).FinitePresentation := by
  refine RingHom.FinitePresentation.of_surjective _ (ZMod.ringHom_surjective _) ?_
  rw [ZMod.ker_intCastRingHom]
  exact Submodule.fg_span_singleton _

/-- The spectral range of $\mathrm{Spec}(\mathbb{Z}/2\mathbb{Z}) \to \mathrm{Spec}(\mathbb{Z})$ is
the closed singleton $\{\langle 2 \rangle\}$. -/
theorem range_comap_zmodTwo_eq_singleton_spanTwoInt :
    Set.range (comap (Int.castRingHom (ZMod 2))) = {spanTwoInt} := by
  have : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  rw [range_comap_of_surjective _ _ (ZMod.ringHom_surjective _), ZMod.ker_intCastRingHom,
    Nat.cast_ofNat]
  exact zeroLocus_eq_singleton (Ideal.span {(2 : ℤ)})

/-- Positive constructible witness on $\mathrm{Spec}(\mathbb{Z})$: the closed point singleton
$\{\langle 2 \rangle\}$ is constructible, realized as the spectral range of the finitely presented
quotient homomorphism $\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem isConstructible_singleton_span_two_int :
    IsConstructible ({spanTwoInt} : Set (PrimeSpectrum ℤ)) := by
  rw [← range_comap_zmodTwo_eq_singleton_spanTwoInt]
  exact isConstructible_range_comap finitePresentation_zmodTwo_int

/-- The closed point $\langle 2 \rangle$ is distinct from the generic point $\langle 0 \rangle$ in
$\mathrm{Spec}(\mathbb{Z})$. -/
theorem spanTwoInt_ne_bot : spanTwoInt ≠ (⊥ : PrimeSpectrum ℤ) := by
  intro h
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [← asIdeal_bot, ← h, asIdeal_spanTwoInt]
    exact Ideal.mem_span_singleton_self (2 : ℤ)
  exact absurd (Ideal.mem_bot.mp h2) (by decide)

/-- Non-tautology separation witness on a nontrivial non-discrete prime spectrum: there exist
commutative rings $R$ and $S$ with `[Nontrivial (PrimeSpectrum R)]`, `¬ DiscreteTopology
(PrimeSpectrum R)`, and a ring homomorphism $f : R \to S$ whose spectral range is nonempty and
pro-constructible, yet not constructible (hence $f$ is not of finite presentation). -/
theorem exists_nontrivial_isProConstructible_not_isConstructible :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : Nontrivial (PrimeSpectrum R))
      (f : R →+* S),
      ¬ DiscreteTopology (PrimeSpectrum R) ∧
        (Set.range (comap f)).Nonempty ∧
        TauCeti.IsProConstructible (Set.range (comap f)) ∧
        ¬ IsConstructible (Set.range (comap f)) ∧
        ¬ f.FinitePresentation := by
  have hnt : Nontrivial (PrimeSpectrum ℤ) := ⟨⟨spanTwoInt, ⊥, spanTwoInt_ne_bot⟩⟩
  have hnot_disc : ¬ DiscreteTopology (PrimeSpectrum ℤ) := fun _ ↦
    not_isOpen_singleton_bot_int (isOpen_discrete _)
  refine ⟨ℤ, ℚ, inferInstance, inferInstance, hnt, Int.castRingHom ℚ, hnot_disc, ?_,
    isProConstructible_range_comap _, ?_, not_finitePresentation_int_rat⟩
  · rw [range_comap_ratCast_eq_singleton_bot]
    exact Set.singleton_nonempty ⊥
  · rw [range_comap_ratCast_eq_singleton_bot]
    exact not_isConstructible_singleton_bot_int

/-- Non-vacuity witness on a nontrivial non-discrete prime spectrum: there exist commutative rings
$R$ and $S$ with `[Nontrivial (PrimeSpectrum R)]`, `¬ DiscreteTopology (PrimeSpectrum R)`, and a
finitely presented ring homomorphism $f : R \to S$ whose spectral range is a nonempty proper
constructible subset of $\mathrm{Spec}(R)$. -/
theorem exists_nontrivial_isConstructible_range_comap :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : Nontrivial (PrimeSpectrum R))
      (f : R →+* S),
      ¬ DiscreteTopology (PrimeSpectrum R) ∧
        f.FinitePresentation ∧
        (Set.range (comap f)).Nonempty ∧
        Set.range (comap f) ≠ Set.univ ∧
        IsConstructible (Set.range (comap f)) := by
  have hnt : Nontrivial (PrimeSpectrum ℤ) := ⟨⟨spanTwoInt, ⊥, spanTwoInt_ne_bot⟩⟩
  have hnot_disc : ¬ DiscreteTopology (PrimeSpectrum ℤ) := fun _ ↦
    not_isOpen_singleton_bot_int (isOpen_discrete _)
  refine ⟨ℤ, ZMod 2, inferInstance, inferInstance, hnt, Int.castRingHom (ZMod 2), hnot_disc,
    finitePresentation_zmodTwo_int, ?_, ?_,
    isConstructible_range_comap finitePresentation_zmodTwo_int⟩
  · rw [range_comap_zmodTwo_eq_singleton_spanTwoInt]
    exact Set.singleton_nonempty spanTwoInt
  · rw [range_comap_zmodTwo_eq_singleton_spanTwoInt]
    intro huniv
    exact spanTwoInt_ne_bot.symm
      (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ (⊥ : PrimeSpectrum ℤ)))

end IntWitnesses

end PrimeSpectrum

end
