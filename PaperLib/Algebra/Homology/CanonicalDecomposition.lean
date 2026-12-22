module

public import PaperLib.Algebra.Homology.ContractibleIso
public import PaperLib.Algebra.Homology.SplitComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# Canonical Direct-Sum Decomposition of Split Complexes

This module establishes the canonical direct-sum decomposition of split homological complexes into
a zero-differential homology complex and a contractible complement, together with the uniqueness up
to isomorphism of both summands without any direct-sum cancellation or finiteness assumptions:

- **Canonical homology inclusion and contractible complement**: For a homological complex $K$ with
  split homology projections, `PaperLib.HomologicalComplex.fromHomologyComplex` embeds
  $K_{\mathrm{hom}}$ as a section of `HomologicalComplex.toHomologyComplex`. In an abelian
  category, when cycle inclusions also split, the kernel
  `PaperLib.HomologicalComplex.contractiblePart` of `HomologicalComplex.toHomologyComplex` comes
  equipped with its canonical inclusion `PaperLib.HomologicalComplex.contractiblePartIncl` and
  complementary projection `PaperLib.HomologicalComplex.toContractiblePart`.
- **Canonical direct-sum decomposition**: When cycle inclusions and homology projections split in
  every degree in an abelian category, `PaperLib.HomologicalComplex.homotopyIdToHomologyComplex`
  and `PaperLib.HomologicalComplex.homologyComplexHomotopyEquiv` exhibit an explicit chain homotopy
  equivalence $K \simeq K_{\mathrm{hom}}$, `PaperLib.HomologicalComplex.contractiblePartHomotopy`
  gives an explicit contracting null-homotopy on $K_{\mathrm{contr}}$, and
  `PaperLib.HomologicalComplex.canonicalDecompositionIso` establishes $K \cong K_{\mathrm{hom}}
  \oplus K_{\mathrm{contr}}$. Consequently, an arbitrary complex in an abelian category is split if
  and only if it is isomorphic to the binary biproduct of a zero-differential complex and a
  contractible complex (`PaperLib.HomologicalComplex.isSplitComplex_iff_exists_iso_biprod`).
- **Uniqueness of both canonical summands**: In any preadditive category with the relevant binary
  biproducts, the zero-differential summand in a decomposition $K \cong M \oplus A$ is unique up to
  isomorphism (`PaperLib.HomologicalComplex.canonicalMinimalSummandIsoOfIso`,
  `PaperLib.HomologicalComplex.canonicalDecomposition_unique_minimal`). In any abelian category,
  the differential images of $M \oplus A$ agree up to isomorphism with those of $A$
  (`PaperLib.HomologicalComplex.imageBiprodDIsoOfHasZeroDifferential`), so both the
  zero-differential summand and the contractible summand are uniquely determined up to isomorphism
  (`PaperLib.HomologicalComplex.canonicalContractibleSummandIsoOfIso`,
  `PaperLib.HomologicalComplex.canonicalDecomposition_unique`).
- **Semisimple and projective applications and separation witnesses**: Automatic canonical
  decompositions and summand uniqueness for complexes of semisimple modules
  (`PaperLib.HomologicalComplex.semisimpleCanonicalDecompositionIso`,
  `PaperLib.HomologicalComplex.canonicalDecomposition_of_isSemisimpleModule`) and for
  $\mathbb{N}$-indexed chain complexes of projective objects with projective homology
  (`PaperLib.ChainComplex.projectiveCanonicalDecompositionIso`,
  `PaperLib.ChainComplex.canonicalDecomposition_of_projective_homology`), together with nontrivial
  positive and negative witnesses over $\mathbb{Z}$ exhibiting both canonical summands active
  simultaneously.

## Main definitions

- `PaperLib.HomologicalComplex.fromHomologyComplex`: canonical section
  $K_{\mathrm{hom}} \longrightarrow K$ of `HomologicalComplex.toHomologyComplex`.
- `PaperLib.HomologicalComplex.contractiblePart`,
  `PaperLib.HomologicalComplex.contractiblePartIncl`,
  `PaperLib.HomologicalComplex.contractiblePartXIso`,
  `PaperLib.HomologicalComplex.toContractiblePart`: kernel complement
  $K_{\mathrm{contr}} = \mathrm{ker}(K \to K_{\mathrm{hom}})$, its kernel monomorphism,
  degreewise kernel identification, and complementary projection.
- `PaperLib.HomologicalComplex.homotopyIdToHomologyComplex`,
  `PaperLib.HomologicalComplex.homologyComplexHomotopyEquiv`: explicit chain homotopy from
  $\mathrm{id}_K$ to `toHomologyComplex ≫ fromHomologyComplex` and induced homotopy equivalence
  $K \simeq K_{\mathrm{hom}}$.
- `PaperLib.HomologicalComplex.contractiblePartHomotopy`: explicit contracting null-homotopy on
  `PaperLib.HomologicalComplex.contractiblePart K`.
- `PaperLib.HomologicalComplex.canonicalDecompositionIso`: canonical biproduct isomorphism
  $K \cong K_{\mathrm{hom}} \oplus K_{\mathrm{contr}}$.
- `PaperLib.HomologicalComplex.biprodHomotopyIdFstInl`,
  `PaperLib.HomologicalComplex.biprodInlHomotopyEquiv`,
  `PaperLib.HomologicalComplex.canonicalMinimalSummandIsoOfIso`,
  `PaperLib.HomologicalComplex.imageBiprodDIsoOfHasZeroDifferential`,
  `PaperLib.HomologicalComplex.canonicalContractibleSummandIsoOfIso`,
  `PaperLib.HomologicalComplex.canonicalMinimalSummandIso`,
  `PaperLib.HomologicalComplex.canonicalContractibleSummandIso`: explicit homotopy equivalences and
  canonical summand comparison isomorphisms.
- `PaperLib.HomologicalComplex.semisimpleCanonicalDecompositionIso`,
  `PaperLib.ChainComplex.projectiveCanonicalDecompositionIso`: explicit canonical decomposition
  isomorphisms for semisimple-module and projective chain complexes.
- `PaperLib.HomologicalComplex.canonicalWitnessComplexInt`: concrete split chain complex over
  $\mathbb{Z}$ with both canonical summands simultaneously nonzero.

## Main results

- `PaperLib.HomologicalComplex.hasZeroDifferential_homologyComplex`,
  `PaperLib.HomologicalComplex.fromHomologyComplex_comp_toHomologyComplex`,
  `PaperLib.HomologicalComplex.toContractiblePart_comp_incl`,
  `PaperLib.HomologicalComplex.contractiblePartIncl_comp_toContractiblePart`,
  `PaperLib.HomologicalComplex.fromHomologyComplex_comp_toContractiblePart`,
  `PaperLib.HomologicalComplex.toHomologyComplex_fromHomologyComplex_add_toContractiblePart_incl`:
  biproduct splitting identities for the homology and contractible summands.
- `PaperLib.HomologicalComplex.nonempty_homotopy_id_zero_contractiblePart`,
  `PaperLib.HomologicalComplex.isSplitComplex_iff_exists_iso_biprod`: contractibility of the
  kernel complement and characterization of split complexes in abelian categories as biproducts of
  zero-differential and contractible complexes.
- `PaperLib.HomologicalComplex.canonicalDecomposition_unique_minimal`,
  `PaperLib.HomologicalComplex.isoImageDOfIso_canonicalContractibleSummandIsoOfIso`,
  `PaperLib.HomologicalComplex.canonicalDecomposition_unique`,
  `PaperLib.HomologicalComplex.isoImageDOfIso_canonicalContractibleSummandIso`: uniqueness up to
  isomorphism of the zero-differential summand in preadditive categories and of both summands in
  abelian categories.
- `PaperLib.HomologicalComplex.canonicalDecomposition_of_isSemisimpleModule`,
  `PaperLib.ChainComplex.canonicalDecomposition_of_projective_homology`: canonical decompositions
  and summand uniqueness for complexes of semisimple modules and projective chain complexes.
- `PaperLib.HomologicalComplex.exists_nontrivial_active_canonicalDecomposition`,
  `PaperLib.HomologicalComplex.exists_nontrivial_not_exists_iso_biprod`: domain-authentic
  separation witnesses on `ChainComplex (ModuleCat ℤ) ℕ`.

## References

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994.
  DOI: `10.1017/cbo9781139644136`.
- Saunders Mac Lane, *Homology*, Springer-Verlag, Berlin, 1963.
  DOI: `10.1007/978-3-642-62029-4`.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, Springer-Verlag, Berlin,
  2003. DOI: `10.1007/978-3-662-12492-5`.
- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, Princeton,
  NJ, 1956. DOI: `10.1515/9781400883844`.
- Peter J. Hilton and Urs Stammbach, *A Course in Homological Algebra*, Springer, New York, 1997.
  DOI: `10.1007/978-1-4419-8566-8`.
* Wajid Mannan, *Homotopy types of truncated projective resolutions*, arXiv:2308.11871 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Category Limits

universe v u

namespace PaperLib

namespace HomologicalComplex

open _root_.HomologicalComplex
open scoped PaperLib.HomologicalComplex

section CanonicalSummandsZeroMorphisms

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- The complex `K.homologyComplex` of homology objects of `K` has zero differential. -/
theorem hasZeroDifferential_homologyComplex (K : _root_.HomologicalComplex C c)
    [∀ i, K.HasHomology i] :
    HasZeroDifferential K.homologyComplex :=
  hasZeroDifferential_graded c fun i ↦ K.homology i

/-- Canonical inclusion chain map `K.homologyComplex ⟶ K` defined in degree `i` by the chosen
section `section_ (K.homologyπ i)` followed by the cycle inclusion `K.iCycles i`. -/
@[expose] noncomputable def fromHomologyComplex (K : _root_.HomologicalComplex C c)
    [∀ i, K.HasHomology i] [∀ i, IsSplitEpi (K.homologyπ i)] : K.homologyComplex ⟶ K where
  f i := section_ (K.homologyπ i) ≫ K.iCycles i
  comm' _ _ _ := by simp

/-- Definitional formula identifying `PaperLib.HomologicalComplex.fromHomologyComplex K` with
`K.fromGraded`. -/
lemma fromHomologyComplex_def (K : _root_.HomologicalComplex C c) [∀ i, K.HasHomology i]
    [∀ i, IsSplitEpi (K.homologyπ i)] :
    fromHomologyComplex K = K.fromGraded (fun i ↦ section_ (K.homologyπ i)) :=
  rfl

/-- Degree-`i` component of `PaperLib.HomologicalComplex.fromHomologyComplex K`. -/
@[simp]
lemma fromHomologyComplex_f (K : _root_.HomologicalComplex C c) [∀ i, K.HasHomology i]
    [∀ i, IsSplitEpi (K.homologyπ i)] (i : ι) :
    (fromHomologyComplex K).f i = section_ (K.homologyπ i) ≫ K.iCycles i :=
  rfl

/-- `PaperLib.HomologicalComplex.fromHomologyComplex K` is a right-inverse (section) of
`K.toHomologyComplex`. -/
@[reassoc (attr := simp)]
theorem fromHomologyComplex_comp_toHomologyComplex (K : _root_.HomologicalComplex C c)
    [∀ i, K.HasHomology i] [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)] :
    fromHomologyComplex K ≫ K.toHomologyComplex = 𝟙 K.homologyComplex := by
  ext i
  simp

end CanonicalSummandsZeroMorphisms

section CanonicalSummandsAbelian

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}

section CycleSplit

variable (K : _root_.HomologicalComplex C c) [∀ i, IsSplitMono (K.iCycles i)]

/-- The contractible complement `PaperLib.HomologicalComplex.contractiblePart K` of a complex `K`
with split cycle inclusions in an abelian category, defined as the kernel complex
`Limits.kernel K.toHomologyComplex`. -/
@[expose] noncomputable def contractiblePart : _root_.HomologicalComplex C c :=
  Limits.kernel K.toHomologyComplex

/-- Definitional equality identifying `PaperLib.HomologicalComplex.contractiblePart K` with
`Limits.kernel K.toHomologyComplex`. -/
lemma contractiblePart_def : contractiblePart K = Limits.kernel K.toHomologyComplex :=
  rfl

/-- Canonical kernel monomorphism `contractiblePart K ⟶ K` of the contractible complement into
`K`. -/
@[expose] noncomputable def contractiblePartIncl : contractiblePart K ⟶ K :=
  Limits.kernel.ι K.toHomologyComplex

/-- Definitional equality identifying `PaperLib.HomologicalComplex.contractiblePartIncl K` with
`Limits.kernel.ι K.toHomologyComplex`. -/
lemma contractiblePartIncl_def :
    contractiblePartIncl K = Limits.kernel.ι K.toHomologyComplex :=
  rfl

/-- The canonical inclusion `PaperLib.HomologicalComplex.contractiblePartIncl K` is a monomorphism
of complexes. -/
instance mono_contractiblePartIncl : Mono (contractiblePartIncl K) :=
  inferInstanceAs (Mono (Limits.kernel.ι K.toHomologyComplex))

/-- Canonical degreewise isomorphism identifying `(contractiblePart K).X i` with the kernel of
`K.toHomologyComplex.f i`. -/
noncomputable def contractiblePartXIso (i : ι) :
    (contractiblePart K).X i ≅ Limits.kernel (K.toHomologyComplex.f i) :=
  Limits.PreservesKernel.iso (eval C c i) K.toHomologyComplex

/-- Composing `(contractiblePartXIso K i).inv` with the degree-`i` inclusion
`(contractiblePartIncl K).f i` recovers `Limits.kernel.ι (K.toHomologyComplex.f i)`. -/
@[reassoc (attr := simp)]
lemma contractiblePartXIso_inv_comp_incl_f (i : ι) :
    (contractiblePartXIso K i).inv ≫ (contractiblePartIncl K).f i =
      Limits.kernel.ι (K.toHomologyComplex.f i) :=
  Limits.PreservesKernel.iso_inv_ι (eval C c i) K.toHomologyComplex

/-- Composing `(contractiblePartXIso K i).hom` with `Limits.kernel.ι (K.toHomologyComplex.f i)`
recovers the degree-`i` inclusion `(contractiblePartIncl K).f i`. -/
@[reassoc (attr := simp)]
lemma contractiblePartXIso_hom_comp_ι (i : ι) :
    (contractiblePartXIso K i).hom ≫ Limits.kernel.ι (K.toHomologyComplex.f i) =
      (contractiblePartIncl K).f i := by
  rw [← contractiblePartXIso_inv_comp_incl_f K i, Iso.hom_inv_id_assoc]

/-- The inclusion `contractiblePartIncl K` followed by `K.toHomologyComplex` vanishes. -/
@[reassoc (attr := simp)]
theorem contractiblePartIncl_comp_toHomologyComplex :
    contractiblePartIncl K ≫ K.toHomologyComplex = 0 :=
  Limits.kernel.condition K.toHomologyComplex

private noncomputable def sectionFromBoundaries {j i : ι} (hji : c.Rel j i) :
    Limits.kernel (K.homologyπ i) ⟶ K.X j :=
  (CokernelCofork.IsColimit.desc' (K.toBoundariesIsCokernel hji)
    (𝟙 (K.X j) - retraction (K.iCycles j) ≫ K.iCycles j)
    (by simp [Preadditive.comp_sub])).val

private lemma toBoundaries_comp_sectionFromBoundaries {j i : ι} (hji : c.Rel j i) :
    K.toBoundaries j i ≫ sectionFromBoundaries K hji =
      𝟙 (K.X j) - retraction (K.iCycles j) ≫ K.iCycles j :=
  (CokernelCofork.IsColimit.desc' (K.toBoundariesIsCokernel hji) _ _).property

private lemma sectionFromBoundaries_comp_d {j i : ι} (hji : c.Rel j i) :
    sectionFromBoundaries K hji ≫ K.d j i = Limits.kernel.ι (K.homologyπ i) ≫ K.iCycles i := by
  have : Epi (K.toBoundaries j i) := K.epi_toBoundaries hji
  rw [← cancel_epi (K.toBoundaries j i), reassoc_of% toBoundaries_comp_sectionFromBoundaries K hji]
  simp [Preadditive.sub_comp]

end CycleSplit

section FullySplit

variable (K : _root_.HomologicalComplex C c) [∀ i, IsSplitMono (K.iCycles i)]
  [∀ i, IsSplitEpi (K.homologyπ i)]

/-- Complementary projection `K ⟶ contractiblePart K` lifting the idempotent
`𝟙 K - K.toHomologyComplex ≫ fromHomologyComplex K` through the kernel of
`K.toHomologyComplex`. -/
@[expose] noncomputable def toContractiblePart : K ⟶ contractiblePart K :=
  Limits.kernel.lift K.toHomologyComplex (𝟙 K - K.toHomologyComplex ≫ fromHomologyComplex K)
    (by simp [Preadditive.sub_comp])

/-- Definitional formula for `PaperLib.HomologicalComplex.toContractiblePart K`. -/
lemma toContractiblePart_def :
    toContractiblePart K =
      Limits.kernel.lift K.toHomologyComplex (𝟙 K - K.toHomologyComplex ≫ fromHomologyComplex K)
        (by simp [Preadditive.sub_comp]) :=
  rfl

/-- Composing `toContractiblePart K` with `contractiblePartIncl K` recovers the complementary
idempotent `𝟙 K - K.toHomologyComplex ≫ fromHomologyComplex K`. -/
@[reassoc (attr := simp)]
theorem toContractiblePart_comp_incl :
    toContractiblePart K ≫ contractiblePartIncl K =
      𝟙 K - K.toHomologyComplex ≫ fromHomologyComplex K :=
  Limits.kernel.lift_ι _ _ _

/-- `contractiblePartIncl K` is a section of `toContractiblePart K`. -/
@[reassoc (attr := simp)]
theorem contractiblePartIncl_comp_toContractiblePart :
    contractiblePartIncl K ≫ toContractiblePart K = 𝟙 (contractiblePart K) := by
  rw [← cancel_mono (contractiblePartIncl K), assoc, toContractiblePart_comp_incl,
    Preadditive.comp_sub, comp_id, id_comp, contractiblePartIncl_comp_toHomologyComplex_assoc,
    zero_comp, sub_zero]

/-- Orthogonality of `fromHomologyComplex K` and `toContractiblePart K`. -/
@[reassoc (attr := simp)]
theorem fromHomologyComplex_comp_toContractiblePart :
    fromHomologyComplex K ≫ toContractiblePart K = 0 := by
  rw [← cancel_mono (contractiblePartIncl K), assoc, toContractiblePart_comp_incl,
    Preadditive.comp_sub, comp_id, zero_comp, fromHomologyComplex_comp_toHomologyComplex_assoc,
    sub_self]

/-- Resolution of the identity `𝟙 K` into the orthogonal idempotents factoring through
`K.homologyComplex` and `contractiblePart K`. -/
theorem toHomologyComplex_fromHomologyComplex_add_toContractiblePart_incl :
    K.toHomologyComplex ≫ fromHomologyComplex K +
      toContractiblePart K ≫ contractiblePartIncl K = 𝟙 K := by
  simp

private noncomputable def toBoundariesProjection (i : ι) :
    K.X i ⟶ Limits.kernel (K.homologyπ i) :=
  Limits.kernel.lift (K.homologyπ i)
    (retraction (K.iCycles i) ≫ (𝟙 (K.cycles i) - K.homologyπ i ≫ section_ (K.homologyπ i)))
    (by simp [Preadditive.sub_comp])

-- Invoked via `@[reassoc]`-generated `d_comp_toBoundariesProjection_assoc` in
-- `dNext_canonicalHomotopyMap`.
@[reassoc]
private lemma d_comp_toBoundariesProjection (j i : ι) :
    K.d j i ≫ toBoundariesProjection K i = K.toBoundaries j i := by
  have hd : K.d j i ≫ retraction (K.iCycles i) = K.toCycles j i := by
    rw [← K.toCycles_i j i, assoc, IsSplitMono.id, comp_id]
  rw [← cancel_mono (Limits.kernel.ι (K.homologyπ i))]
  simp only [toBoundariesProjection, assoc, Limits.kernel.lift_ι, K.toBoundaries_ι,
    Preadditive.comp_sub, comp_id]
  rw [reassoc_of% hd, hd, K.toCycles_comp_homologyπ_assoc, zero_comp, sub_zero]

private noncomputable def canonicalHomotopyMap (i j : ι) : K.X i ⟶ K.X j := by
  classical
  exact if hji : c.Rel j i then toBoundariesProjection K i ≫ sectionFromBoundaries K hji else 0

private lemma dNext_canonicalHomotopyMap (i : ι) :
    dNext i (canonicalHomotopyMap K) = 𝟙 (K.X i) - retraction (K.iCycles i) ≫ K.iCycles i := by
  classical
  by_cases hn : c.Rel i (c.next i)
  · rw [dNext_eq _ hn]
    dsimp only [canonicalHomotopyMap]
    rw [dite_eq_left hn, d_comp_toBoundariesProjection_assoc,
      toBoundaries_comp_sectionFromBoundaries]
  · rw [dNext_eq_zero _ _ hn]
    have : IsIso (K.iCycles i) := K.isIso_iCycles i (c.next i) rfl (K.shape _ _ hn)
    have hZ : retraction (K.iCycles i) ≫ K.iCycles i = 𝟙 (K.X i) := by
      rw [← cancel_epi (K.iCycles i), IsSplitMono.id_assoc, comp_id]
    rw [hZ, sub_self]

private lemma prevD_canonicalHomotopyMap (i : ι) :
    prevD i (canonicalHomotopyMap K) =
      retraction (K.iCycles i) ≫ K.iCycles i -
        (K.toHomologyComplex ≫ fromHomologyComplex K).f i := by
  classical
  by_cases hp : c.Rel (c.prev i) i
  · rw [prevD_eq _ hp]
    dsimp only [canonicalHomotopyMap]
    rw [dite_eq_left hp, assoc, sectionFromBoundaries_comp_d]
    simp [toBoundariesProjection, Preadditive.sub_comp, Preadditive.comp_sub]
  · rw [prevD_eq_zero _ _ hp]
    have : IsIso (K.homologyπ i) := K.isIso_homologyπ (c.prev i) i rfl (K.shape _ _ hp)
    have hB : K.homologyπ i ≫ section_ (K.homologyπ i) = 𝟙 (K.cycles i) := by
      rw [← cancel_mono (K.homologyπ i), assoc, IsSplitEpi.id, id_comp, comp_id]
    simp [reassoc_of% hB]

/-- Explicit chain homotopy from `𝟙 K` to `K.toHomologyComplex ≫ fromHomologyComplex K`
constructed from the degreewise cycle retractions and homology sections in an abelian category. -/
noncomputable def homotopyIdToHomologyComplex :
    _root_.Homotopy (𝟙 K) (K.toHomologyComplex ≫ fromHomologyComplex K) where
  hom := canonicalHomotopyMap K
  zero i j hji := by
    classical
    exact dite_eq_right hji
  comm i := by
    rw [dNext_canonicalHomotopyMap, prevD_canonicalHomotopyMap, id_f]
    abel

/-- Explicit chain homotopy equivalence `K ≃ K.homologyComplex` induced by `K.toHomologyComplex`
and `fromHomologyComplex K`. -/
@[expose] noncomputable def homologyComplexHomotopyEquiv :
    _root_.HomotopyEquiv K K.homologyComplex where
  hom := K.toHomologyComplex
  inv := fromHomologyComplex K
  homotopyHomInvId := (homotopyIdToHomologyComplex K).symm
  homotopyInvHomId := _root_.Homotopy.ofEq (fromHomologyComplex_comp_toHomologyComplex K)

/-- Forward chain map of `PaperLib.HomologicalComplex.homologyComplexHomotopyEquiv K` is
`K.toHomologyComplex`. -/
@[simp]
lemma homologyComplexHomotopyEquiv_hom :
    (homologyComplexHomotopyEquiv K).hom = K.toHomologyComplex :=
  rfl

/-- Inverse chain map of `PaperLib.HomologicalComplex.homologyComplexHomotopyEquiv K` is
`PaperLib.HomologicalComplex.fromHomologyComplex K`. -/
@[simp]
lemma homologyComplexHomotopyEquiv_inv :
    (homologyComplexHomotopyEquiv K).inv = fromHomologyComplex K :=
  rfl

/-- Explicit contracting null-homotopy on `contractiblePart K` obtained by conjugating
`homotopyIdToHomologyComplex K` with `contractiblePartIncl K` and `toContractiblePart K`. -/
@[expose] noncomputable def contractiblePartHomotopy :
    _root_.Homotopy (𝟙 (contractiblePart K)) 0 where
  hom i j :=
    (contractiblePartIncl K).f i ≫ (homotopyIdToHomologyComplex K).hom i j ≫
      (toContractiblePart K).f j
  zero i j hij := by
    rw [(homotopyIdToHomologyComplex K).zero i j hij, zero_comp, comp_zero]
  comm i := by
    rw [dNext_comp_left, dNext_comp_right, prevD_comp_left, prevD_comp_right, zero_f, add_zero]
    have hH := (contractiblePartIncl K).f i ≫= (homotopyIdToHomologyComplex K).comm i =≫
      (toContractiblePart K).f i
    have hkill :
        (contractiblePartIncl K).f i ≫
          (K.toHomologyComplex ≫ fromHomologyComplex K).f i ≫ (toContractiblePart K).f i = 0 := by
      have hzero :
          contractiblePartIncl K ≫ (K.toHomologyComplex ≫ fromHomologyComplex K) ≫
            toContractiblePart K = 0 := by
        simp
      simpa only [comp_f, zero_f] using congr_hom hzero i
    have hid : (contractiblePartIncl K).f i ≫ (toContractiblePart K).f i =
        Hom.f (𝟙 (contractiblePart K)) i := by
      rw [← comp_f, contractiblePartIncl_comp_toContractiblePart]
    simpa only [id_f, id_comp, Preadditive.add_comp, Preadditive.comp_add, assoc, hkill,
      add_zero, ← hid] using hH

/-- Component formula for `PaperLib.HomologicalComplex.contractiblePartHomotopy K`. -/
@[simp]
lemma contractiblePartHomotopy_hom (i j : ι) :
    (contractiblePartHomotopy K).hom i j =
      (contractiblePartIncl K).f i ≫ (homotopyIdToHomologyComplex K).hom i j ≫
        (toContractiblePart K).f j :=
  rfl

/-- The contractible complement `contractiblePart K` admits a contracting null-homotopy. -/
theorem nonempty_homotopy_id_zero_contractiblePart :
    Nonempty (_root_.Homotopy (𝟙 (contractiblePart K)) 0) :=
  ⟨contractiblePartHomotopy K⟩

/-- Canonical direct-sum isomorphism `K ≅ K.homologyComplex ⊞ contractiblePart K` induced by the
canonical projections `(K.toHomologyComplex, toContractiblePart K)` and inclusions
`(fromHomologyComplex K, contractiblePartIncl K)`. -/
@[expose] noncomputable def canonicalDecompositionIso :
    K ≅ K.homologyComplex ⊞ contractiblePart K where
  hom := biprod.lift K.toHomologyComplex (toContractiblePart K)
  inv := biprod.desc (fromHomologyComplex K) (contractiblePartIncl K)
  hom_inv_id := by
    rw [biprod.lift_desc, toHomologyComplex_fromHomologyComplex_add_toContractiblePart_incl]
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;> simp

/-- Definitional formula for `(canonicalDecompositionIso K).hom`. -/
lemma canonicalDecompositionIso_hom_def :
    (canonicalDecompositionIso K).hom = biprod.lift K.toHomologyComplex (toContractiblePart K) :=
  rfl

/-- Definitional formula for `(canonicalDecompositionIso K).inv`. -/
lemma canonicalDecompositionIso_inv_def :
    (canonicalDecompositionIso K).inv =
      biprod.desc (fromHomologyComplex K) (contractiblePartIncl K) :=
  rfl

/-- Postcomposing `(canonicalDecompositionIso K).hom` with the first biproduct projection
`biprod.fst` recovers `K.toHomologyComplex`. -/
@[reassoc (attr := simp)]
theorem canonicalDecompositionIso_hom_comp_fst :
    (canonicalDecompositionIso K).hom ≫ biprod.fst = K.toHomologyComplex := by
  simp [canonicalDecompositionIso_hom_def]

/-- Postcomposing `(canonicalDecompositionIso K).hom` with the second biproduct projection
`biprod.snd` recovers `toContractiblePart K`. -/
@[reassoc (attr := simp)]
theorem canonicalDecompositionIso_hom_comp_snd :
    (canonicalDecompositionIso K).hom ≫ biprod.snd = toContractiblePart K := by
  simp [canonicalDecompositionIso_hom_def]

/-- Precomposing `(canonicalDecompositionIso K).inv` with the first biproduct inclusion
`biprod.inl` recovers `fromHomologyComplex K`. -/
@[reassoc (attr := simp)]
theorem inl_comp_canonicalDecompositionIso_inv :
    biprod.inl ≫ (canonicalDecompositionIso K).inv = fromHomologyComplex K := by
  simp [canonicalDecompositionIso_inv_def]

/-- Precomposing `(canonicalDecompositionIso K).inv` with the second biproduct inclusion
`biprod.inr` recovers `contractiblePartIncl K`. -/
@[reassoc (attr := simp)]
theorem inr_comp_canonicalDecompositionIso_inv :
    biprod.inr ≫ (canonicalDecompositionIso K).inv = contractiblePartIncl K := by
  simp [canonicalDecompositionIso_inv_def]

end FullySplit

/-- A homological complex `K` in an abelian category is split if and only if there exist a
zero-differential complex `M` and a contractible complex `A` such that `K ≅ M ⊞ A`. -/
theorem isSplitComplex_iff_exists_iso_biprod (K : _root_.HomologicalComplex C c) :
    IsSplitComplex K ↔
      ∃ M A : _root_.HomologicalComplex C c,
        HasZeroDifferential M ∧ Nonempty (_root_.Homotopy (𝟙 A) 0) ∧ Nonempty (K ≅ M ⊞ A) := by
  constructor
  · intro hK
    have : ∀ i : ι, IsSplitMono (K.iCycles i) := hK.isSplitMono_iCycles
    have : ∀ i : ι, IsSplitEpi (K.homologyπ i) := hK.isSplitEpi_homologyπ
    exact ⟨K.homologyComplex, contractiblePart K, hasZeroDifferential_homologyComplex K,
      nonempty_homotopy_id_zero_contractiblePart K, ⟨canonicalDecompositionIso K⟩⟩
  · rintro ⟨M, A, hM, ⟨HA⟩, ⟨e⟩⟩
    exact (PaperLib.CategoryTheory.Iso.isSplitComplex_iff e).mpr
      ((isSplitComplex_biprod_iff M A).mpr
        ⟨IsSplitComplex.of_d_eq_zero hM.d_eq_zero, IsSplitComplex.of_homotopy_id_zero HA⟩)

end CanonicalSummandsAbelian

section UniquenessPreadditive

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}

/-- Explicit chain homotopy from `𝟙 (M ⊞ A)` to `biprod.fst ≫ biprod.inl` induced by a
contracting null-homotopy `HA` on `A`. -/
@[expose] noncomputable def biprodHomotopyIdFstInl (M A : _root_.HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (M.X i) (A.X i)] (HA : _root_.Homotopy (𝟙 A) 0) :
    _root_.Homotopy (𝟙 (M ⊞ A)) (biprod.fst ≫ biprod.inl) where
  hom i j := (biprod.snd : M ⊞ A ⟶ A).f i ≫ HA.hom i j ≫ (biprod.inr : A ⟶ M ⊞ A).f j
  zero i j hij := by
    rw [HA.zero i j hij, zero_comp, comp_zero]
  comm i := by
    rw [dNext_comp_left, dNext_comp_right, prevD_comp_left, prevD_comp_right]
    have hA := (biprod.snd : M ⊞ A ⟶ A).f i ≫= HA.comm i =≫ (biprod.inr : A ⟶ M ⊞ A).f i
    have hA' :
        (biprod.snd : M ⊞ A ⟶ A).f i ≫ (biprod.inr : A ⟶ M ⊞ A).f i =
          (biprod.snd : M ⊞ A ⟶ A).f i ≫ dNext i HA.hom ≫ (biprod.inr : A ⟶ M ⊞ A).f i +
            (biprod.snd : M ⊞ A ⟶ A).f i ≫ prevD i HA.hom ≫ (biprod.inr : A ⟶ M ⊞ A).f i := by
      simpa only [id_f, id_comp, zero_f, add_zero, Preadditive.add_comp, Preadditive.comp_add,
        assoc] using hA
    have htot :
        (biprod.fst : M ⊞ A ⟶ M).f i ≫ (biprod.inl : M ⟶ M ⊞ A).f i +
          (biprod.snd : M ⊞ A ⟶ A).f i ≫ (biprod.inr : A ⟶ M ⊞ A).f i = 𝟙 ((M ⊞ A).X i) := by
      have h := congr_hom (biprod.total (X := M) (Y := A)) i
      simpa only [add_f_apply, comp_f, id_f] using h
    rw [← hA', comp_f, id_f, add_comm, htot]

/-- Degree-`(i, j)` component of `PaperLib.HomologicalComplex.biprodHomotopyIdFstInl M A HA`,
given by `(biprod.snd : M ⊞ A ⟶ A).f i ≫ HA.hom i j ≫ (biprod.inr : A ⟶ M ⊞ A).f j`. -/
@[simp]
lemma biprodHomotopyIdFstInl_hom (M A : _root_.HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (M.X i) (A.X i)] (HA : _root_.Homotopy (𝟙 A) 0) (i j : ι) :
    (biprodHomotopyIdFstInl M A HA).hom i j =
      (biprod.snd : M ⊞ A ⟶ A).f i ≫ HA.hom i j ≫ (biprod.inr : A ⟶ M ⊞ A).f j :=
  rfl

/-- Explicit chain homotopy equivalence `M ≃ M ⊞ A` via `biprod.inl` and `biprod.fst` whenever
`A` admits a contracting null-homotopy `HA`. -/
@[expose] noncomputable def biprodInlHomotopyEquiv (M A : _root_.HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (M.X i) (A.X i)] (HA : _root_.Homotopy (𝟙 A) 0) :
    _root_.HomotopyEquiv M (M ⊞ A) where
  hom := biprod.inl
  inv := biprod.fst
  homotopyHomInvId := _root_.Homotopy.ofEq biprod.inl_fst
  homotopyInvHomId := (biprodHomotopyIdFstInl M A HA).symm

/-- Forward chain map of `PaperLib.HomologicalComplex.biprodInlHomotopyEquiv M A HA` is
`biprod.inl`. -/
@[simp]
lemma biprodInlHomotopyEquiv_hom (M A : _root_.HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (M.X i) (A.X i)] (HA : _root_.Homotopy (𝟙 A) 0) :
    (biprodInlHomotopyEquiv M A HA).hom = biprod.inl :=
  rfl

/-- Inverse chain map of `PaperLib.HomologicalComplex.biprodInlHomotopyEquiv M A HA` is
`biprod.fst`. -/
@[simp]
lemma biprodInlHomotopyEquiv_inv (M A : _root_.HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (M.X i) (A.X i)] (HA : _root_.Homotopy (𝟙 A) 0) :
    (biprodInlHomotopyEquiv M A HA).inv = biprod.fst :=
  rfl

/-- Explicit isomorphism `M₁ ≅ M₂` between the zero-differential summands of any two
decompositions `e₁ : K ≅ M₁ ⊞ A₁` and `e₂ : K ≅ M₂ ⊞ A₂` with contractible complements `A₁, A₂`
in a preadditive category. -/
@[expose] noncomputable def canonicalMinimalSummandIsoOfIso
    {K M₁ A₁ M₂ A₂ : _root_.HomologicalComplex C c}
    [∀ i, HasBinaryBiproduct (M₁.X i) (A₁.X i)]
    [∀ i, HasBinaryBiproduct (M₂.X i) (A₂.X i)]
    (hM₁ : HasZeroDifferential M₁) (hM₂ : HasZeroDifferential M₂)
    (HA₁ : _root_.Homotopy (𝟙 A₁) 0) (HA₂ : _root_.Homotopy (𝟙 A₂) 0)
    (e₁ : K ≅ M₁ ⊞ A₁) (e₂ : K ≅ M₂ ⊞ A₂) :
    M₁ ≅ M₂ :=
  PaperLib.HomotopyEquiv.toIsoOfHasZeroDifferential
    ((biprodInlHomotopyEquiv M₁ A₁ HA₁).trans
      ((_root_.HomotopyEquiv.ofIso (e₁.symm ≪≫ e₂)).trans
        (biprodInlHomotopyEquiv M₂ A₂ HA₂).symm)) hM₁ hM₂

/-- Forward chain map of `PaperLib.HomologicalComplex.canonicalMinimalSummandIsoOfIso`. -/
@[simp]
lemma canonicalMinimalSummandIsoOfIso_hom {K M₁ A₁ M₂ A₂ : _root_.HomologicalComplex C c}
    [∀ i, HasBinaryBiproduct (M₁.X i) (A₁.X i)]
    [∀ i, HasBinaryBiproduct (M₂.X i) (A₂.X i)]
    (hM₁ : HasZeroDifferential M₁) (hM₂ : HasZeroDifferential M₂)
    (HA₁ : _root_.Homotopy (𝟙 A₁) 0) (HA₂ : _root_.Homotopy (𝟙 A₂) 0)
    (e₁ : K ≅ M₁ ⊞ A₁) (e₂ : K ≅ M₂ ⊞ A₂) :
    (canonicalMinimalSummandIsoOfIso hM₁ hM₂ HA₁ HA₂ e₁ e₂).hom =
      biprod.inl ≫ (e₁.inv ≫ e₂.hom) ≫ biprod.fst := by
  simp [canonicalMinimalSummandIsoOfIso, PaperLib.HomotopyEquiv.toIsoOfHasZeroDifferential_hom,
    _root_.HomotopyEquiv.ofIso]

/-- Inverse chain map of `PaperLib.HomologicalComplex.canonicalMinimalSummandIsoOfIso`. -/
@[simp]
lemma canonicalMinimalSummandIsoOfIso_inv {K M₁ A₁ M₂ A₂ : _root_.HomologicalComplex C c}
    [∀ i, HasBinaryBiproduct (M₁.X i) (A₁.X i)]
    [∀ i, HasBinaryBiproduct (M₂.X i) (A₂.X i)]
    (hM₁ : HasZeroDifferential M₁) (hM₂ : HasZeroDifferential M₂)
    (HA₁ : _root_.Homotopy (𝟙 A₁) 0) (HA₂ : _root_.Homotopy (𝟙 A₂) 0)
    (e₁ : K ≅ M₁ ⊞ A₁) (e₂ : K ≅ M₂ ⊞ A₂) :
    (canonicalMinimalSummandIsoOfIso hM₁ hM₂ HA₁ HA₂ e₁ e₂).inv =
      (biprod.inl ≫ e₂.inv ≫ e₁.hom) ≫ biprod.fst := by
  simp [canonicalMinimalSummandIsoOfIso, PaperLib.HomotopyEquiv.toIsoOfHasZeroDifferential_inv,
    _root_.HomotopyEquiv.ofIso]

/-- Uniqueness up to isomorphism of the zero-differential summand in any decomposition
`K ≅ M ⊞ A` with `M` zero-differential and `A` contractible in a preadditive category. -/
theorem canonicalDecomposition_unique_minimal {K M₁ A₁ M₂ A₂ : _root_.HomologicalComplex C c}
    [∀ i, HasBinaryBiproduct (M₁.X i) (A₁.X i)]
    [∀ i, HasBinaryBiproduct (M₂.X i) (A₂.X i)]
    (hM₁ : HasZeroDifferential M₁) (hM₂ : HasZeroDifferential M₂)
    (hA₁ : Nonempty (_root_.Homotopy (𝟙 A₁) 0)) (hA₂ : Nonempty (_root_.Homotopy (𝟙 A₂) 0))
    (e₁ : K ≅ M₁ ⊞ A₁) (e₂ : K ≅ M₂ ⊞ A₂) :
    Nonempty (M₁ ≅ M₂) := by
  obtain ⟨HA₁⟩ := hA₁
  obtain ⟨HA₂⟩ := hA₂
  exact ⟨canonicalMinimalSummandIsoOfIso hM₁ hM₂ HA₁ HA₂ e₁ e₂⟩

private lemma biprod_d_of_hasZeroDifferential_left {M : _root_.HomologicalComplex C c}
    (hM : HasZeroDifferential M) (A : _root_.HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (M.X i) (A.X i)] (i j : ι) :
    (M ⊞ A).d i j =
      (biprod.snd : M ⊞ A ⟶ A).f i ≫ A.d i j ≫ (biprod.inr : A ⟶ M ⊞ A).f j := by
  apply biprodX_ext_from'
  · rw [(biprod.inl : M ⟶ M ⊞ A).comm, hM.d_eq_zero, zero_comp, inl_f_comp_snd_f_assoc,
      zero_comp]
  · rw [(biprod.inr : A ⟶ M ⊞ A).comm, inr_f_comp_snd_f_assoc]

end UniquenessPreadditive

section UniquenessAbelian

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}

/-- When `M` has zero differential in an abelian category, the differential image
`Limits.image ((M ⊞ A).d i j)` is canonically isomorphic to `Limits.image (A.d i j)` in every
bidegree `(i, j)`. -/
noncomputable def imageBiprodDIsoOfHasZeroDifferential {M : _root_.HomologicalComplex C c}
    (hM : HasZeroDifferential M) (A : _root_.HomologicalComplex C c) (i j : ι) :
    Limits.image ((M ⊞ A).d i j) ≅ Limits.image (A.d i j) := by
  have hepi_snd : Epi ((biprod.snd : M ⊞ A ⟶ A).f i) :=
    epi_of_epi_fac (inr_f_comp_snd_f M A i)
  have hmono_inr : Mono ((biprod.inr : A ⟶ M ⊞ A).f j) :=
    mono_of_mono_fac (inr_f_comp_snd_f M A j)
  have hepi : Epi ((biprod.snd : M ⊞ A ⟶ A).f i ≫ Limits.factorThruImage (A.d i j)) :=
    epi_comp _ _
  have : StrongEpi ((biprod.snd : M ⊞ A ⟶ A).f i ≫ Limits.factorThruImage (A.d i j)) :=
    strongEpi_of_epi _
  have : Mono (Limits.image.ι (A.d i j) ≫ (biprod.inr : A ⟶ M ⊞ A).f j) :=
    mono_comp _ _
  have hfac :
      ((biprod.snd : M ⊞ A ⟶ A).f i ≫ Limits.factorThruImage (A.d i j)) ≫
        (Limits.image.ι (A.d i j) ≫ (biprod.inr : A ⟶ M ⊞ A).f j) = (M ⊞ A).d i j := by
    rw [assoc, Limits.image.fac_assoc, biprod_d_of_hasZeroDifferential_left hM A i j]
  exact (Limits.image.isoStrongEpiMono
    ((biprod.snd : M ⊞ A ⟶ A).f i ≫ Limits.factorThruImage (A.d i j))
    (Limits.image.ι (A.d i j) ≫ (biprod.inr : A ⟶ M ⊞ A).f j) hfac).symm

/-- Compatibility of `(imageBiprodDIsoOfHasZeroDifferential hM A i j).inv` with image inclusions
and the second biproduct inclusion `(biprod.inr : A ⟶ M ⊞ A).f j`. -/
@[reassoc (attr := simp)]
theorem imageBiprodDIsoOfHasZeroDifferential_inv_comp_ι {M : _root_.HomologicalComplex C c}
    (hM : HasZeroDifferential M) (A : _root_.HomologicalComplex C c) (i j : ι) :
    (imageBiprodDIsoOfHasZeroDifferential hM A i j).inv ≫ Limits.image.ι ((M ⊞ A).d i j) =
      Limits.image.ι (A.d i j) ≫ (biprod.inr : A ⟶ M ⊞ A).f j := by
  simp [imageBiprodDIsoOfHasZeroDifferential]

/-- Compatibility of `(imageBiprodDIsoOfHasZeroDifferential hM A i j).hom` with image inclusions
and the second biproduct projection `(biprod.snd : M ⊞ A ⟶ A).f j`. -/
@[reassoc (attr := simp)]
theorem imageBiprodDIsoOfHasZeroDifferential_hom_comp_ι {M : _root_.HomologicalComplex C c}
    (hM : HasZeroDifferential M) (A : _root_.HomologicalComplex C c) (i j : ι) :
    (imageBiprodDIsoOfHasZeroDifferential hM A i j).hom ≫ Limits.image.ι (A.d i j) =
      Limits.image.ι ((M ⊞ A).d i j) ≫ (biprod.snd : M ⊞ A ⟶ A).f j := by
  have h := imageBiprodDIsoOfHasZeroDifferential_inv_comp_ι hM A i j
  have h' := (imageBiprodDIsoOfHasZeroDifferential hM A i j).hom ≫= h =≫
    (biprod.snd : M ⊞ A ⟶ A).f j
  simpa only [Iso.hom_inv_id_assoc, assoc, inr_f_comp_snd_f, comp_id] using h'.symm

/-- Explicit isomorphism `A₁ ≅ A₂` between the contractible summands of any two decompositions
`e₁ : K ≅ M₁ ⊞ A₁` and `e₂ : K ≅ M₂ ⊞ A₂` with zero-differential summands `M₁, M₂` in an
abelian category, constructed without direct-summand cancellation by transporting differential
images across `M₁ ⊞ A₁ ≅ K ≅ M₂ ⊞ A₂`. -/
noncomputable def canonicalContractibleSummandIsoOfIso
    {K M₁ A₁ M₂ A₂ : _root_.HomologicalComplex C c}
    (hM₁ : HasZeroDifferential M₁) (hM₂ : HasZeroDifferential M₂)
    (HA₁ : _root_.Homotopy (𝟙 A₁) 0) (HA₂ : _root_.Homotopy (𝟙 A₂) 0)
    (e₁ : K ≅ M₁ ⊞ A₁) (e₂ : K ≅ M₂ ⊞ A₂) :
    A₁ ≅ A₂ :=
  contractibleIso HA₁ HA₂ fun i j _ ↦
    (imageBiprodDIsoOfHasZeroDifferential hM₁ A₁ i j).symm ≪≫
      isoImageDOfIso (e₁.symm ≪≫ e₂) i j ≪≫
      imageBiprodDIsoOfHasZeroDifferential hM₂ A₂ i j

/-- On related degrees `c.Rel i j`, `canonicalContractibleSummandIsoOfIso` induces the composite
differential-image isomorphism through `M₁ ⊞ A₁ ≅ K ≅ M₂ ⊞ A₂`. -/
@[simp]
theorem isoImageDOfIso_canonicalContractibleSummandIsoOfIso
    {K M₁ A₁ M₂ A₂ : _root_.HomologicalComplex C c}
    (hM₁ : HasZeroDifferential M₁) (hM₂ : HasZeroDifferential M₂)
    (HA₁ : _root_.Homotopy (𝟙 A₁) 0) (HA₂ : _root_.Homotopy (𝟙 A₂) 0)
    (e₁ : K ≅ M₁ ⊞ A₁) (e₂ : K ≅ M₂ ⊞ A₂) {i j : ι} (hij : c.Rel i j) :
    isoImageDOfIso (canonicalContractibleSummandIsoOfIso hM₁ hM₂ HA₁ HA₂ e₁ e₂) i j =
      (imageBiprodDIsoOfHasZeroDifferential hM₁ A₁ i j).symm ≪≫
        isoImageDOfIso (e₁.symm ≪≫ e₂) i j ≪≫
        imageBiprodDIsoOfHasZeroDifferential hM₂ A₂ i j :=
  isoImageDOfIso_contractibleIso HA₁ HA₂ _ i j hij

/-- Uniqueness up to isomorphism of both the zero-differential summand and the contractible
summand in any two decompositions `K ≅ M₁ ⊞ A₁` and `K ≅ M₂ ⊞ A₂` in an abelian category. -/
theorem canonicalDecomposition_unique {K M₁ A₁ M₂ A₂ : _root_.HomologicalComplex C c}
    (hM₁ : HasZeroDifferential M₁) (hM₂ : HasZeroDifferential M₂)
    (hA₁ : Nonempty (_root_.Homotopy (𝟙 A₁) 0)) (hA₂ : Nonempty (_root_.Homotopy (𝟙 A₂) 0))
    (e₁ : K ≅ M₁ ⊞ A₁) (e₂ : K ≅ M₂ ⊞ A₂) :
    Nonempty (M₁ ≅ M₂) ∧ Nonempty (A₁ ≅ A₂) := by
  obtain ⟨HA₁⟩ := hA₁
  obtain ⟨HA₂⟩ := hA₂
  exact ⟨⟨canonicalMinimalSummandIsoOfIso hM₁ hM₂ HA₁ HA₂ e₁ e₂⟩,
    ⟨canonicalContractibleSummandIsoOfIso hM₁ hM₂ HA₁ HA₂ e₁ e₂⟩⟩

/-- Explicit isomorphism `M ≅ K.homologyComplex` identifying the zero-differential summand in any
decomposition `K ≅ M ⊞ A` (with `A` contractible) with `K.homologyComplex`. -/
noncomputable def canonicalMinimalSummandIso {K M A : _root_.HomologicalComplex C c}
    [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
    (hM : HasZeroDifferential M) (HA : _root_.Homotopy (𝟙 A) 0) (e : K ≅ M ⊞ A) :
    M ≅ K.homologyComplex :=
  canonicalMinimalSummandIsoOfIso hM (hasZeroDifferential_homologyComplex K)
    HA (contractiblePartHomotopy K) e (canonicalDecompositionIso K)

/-- Definitional formula for `PaperLib.HomologicalComplex.canonicalMinimalSummandIso`. -/
theorem canonicalMinimalSummandIso_def {K M A : _root_.HomologicalComplex C c}
    [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
    (hM : HasZeroDifferential M) (HA : _root_.Homotopy (𝟙 A) 0) (e : K ≅ M ⊞ A) :
    canonicalMinimalSummandIso hM HA e =
      canonicalMinimalSummandIsoOfIso hM (hasZeroDifferential_homologyComplex K)
        HA (contractiblePartHomotopy K) e (canonicalDecompositionIso K) := by
  rfl

/-- Forward chain map of `PaperLib.HomologicalComplex.canonicalMinimalSummandIso`. -/
@[simp]
theorem canonicalMinimalSummandIso_hom {K M A : _root_.HomologicalComplex C c}
    [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
    (hM : HasZeroDifferential M) (HA : _root_.Homotopy (𝟙 A) 0) (e : K ≅ M ⊞ A) :
    (canonicalMinimalSummandIso hM HA e).hom = biprod.inl ≫ e.inv ≫ K.toHomologyComplex := by
  simp [canonicalMinimalSummandIso_def]

/-- Inverse chain map of `PaperLib.HomologicalComplex.canonicalMinimalSummandIso`. -/
@[simp]
theorem canonicalMinimalSummandIso_inv {K M A : _root_.HomologicalComplex C c}
    [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
    (hM : HasZeroDifferential M) (HA : _root_.Homotopy (𝟙 A) 0) (e : K ≅ M ⊞ A) :
    (canonicalMinimalSummandIso hM HA e).inv = fromHomologyComplex K ≫ e.hom ≫ biprod.fst := by
  simp [canonicalMinimalSummandIso_def]

/-- Explicit isomorphism `A ≅ contractiblePart K` identifying the contractible summand in any
decomposition `K ≅ M ⊞ A` (with `M` zero-differential) with `contractiblePart K`. -/
noncomputable def canonicalContractibleSummandIso {K M A : _root_.HomologicalComplex C c}
    [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
    (hM : HasZeroDifferential M) (HA : _root_.Homotopy (𝟙 A) 0) (e : K ≅ M ⊞ A) :
    A ≅ contractiblePart K :=
  canonicalContractibleSummandIsoOfIso hM (hasZeroDifferential_homologyComplex K)
    HA (contractiblePartHomotopy K) e (canonicalDecompositionIso K)

/-- Definitional formula for `PaperLib.HomologicalComplex.canonicalContractibleSummandIso`. -/
theorem canonicalContractibleSummandIso_def {K M A : _root_.HomologicalComplex C c}
    [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
    (hM : HasZeroDifferential M) (HA : _root_.Homotopy (𝟙 A) 0) (e : K ≅ M ⊞ A) :
    canonicalContractibleSummandIso hM HA e =
      canonicalContractibleSummandIsoOfIso hM (hasZeroDifferential_homologyComplex K)
        HA (contractiblePartHomotopy K) e (canonicalDecompositionIso K) := by
  rfl

/-- On related degrees `c.Rel i j`, `canonicalContractibleSummandIso` induces the composite
differential-image isomorphism through `M ⊞ A ≅ K ≅ K.homologyComplex ⊞ contractiblePart K`. -/
@[simp]
theorem isoImageDOfIso_canonicalContractibleSummandIso {K M A : _root_.HomologicalComplex C c}
    [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
    (hM : HasZeroDifferential M) (HA : _root_.Homotopy (𝟙 A) 0) (e : K ≅ M ⊞ A)
    {i j : ι} (hij : c.Rel i j) :
    isoImageDOfIso (canonicalContractibleSummandIso hM HA e) i j =
      (imageBiprodDIsoOfHasZeroDifferential hM A i j).symm ≪≫
        (isoImageDOfIso e i j).symm ≪≫
        isoImageDOfIso (canonicalDecompositionIso K) i j ≪≫
        imageBiprodDIsoOfHasZeroDifferential (hasZeroDifferential_homologyComplex K)
          (contractiblePart K) i j := by
  simp [canonicalContractibleSummandIso_def, hij]

end UniquenessAbelian

section Semisimple

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}

/-- Explicit canonical decomposition isomorphism `K ≅ K.homologyComplex ⊞ contractiblePart K` for
any homological complex `K` of semisimple `R`-modules. -/
@[expose] noncomputable def semisimpleCanonicalDecompositionIso
    (K : _root_.HomologicalComplex (ModuleCat.{v} R) c) [∀ i, IsSemisimpleModule R (K.X i)] :
    K ≅ K.homologyComplex ⊞ contractiblePart K :=
  canonicalDecompositionIso K

/-- Definitional equality for
`PaperLib.HomologicalComplex.semisimpleCanonicalDecompositionIso`. -/
lemma semisimpleCanonicalDecompositionIso_def
    (K : _root_.HomologicalComplex (ModuleCat.{v} R) c) [∀ i, IsSemisimpleModule R (K.X i)] :
    semisimpleCanonicalDecompositionIso K = canonicalDecompositionIso K :=
  rfl

/-- Every homological complex `K` of semisimple `R`-modules decomposes canonically as
`K ≅ K.homologyComplex ⊞ contractiblePart K` with `K.homologyComplex` zero-differential and
`contractiblePart K` contractible, and in any decomposition `K ≅ M ⊞ A` into a zero-differential
complex `M` and a contractible complex `A` both summands are uniquely determined up to
isomorphism (`M ≅ K.homologyComplex` and `A ≅ contractiblePart K`). -/
theorem canonicalDecomposition_of_isSemisimpleModule
    (K : _root_.HomologicalComplex (ModuleCat.{v} R) c) [∀ i, IsSemisimpleModule R (K.X i)] :
    HasZeroDifferential K.homologyComplex ∧
      Nonempty (_root_.Homotopy (𝟙 (contractiblePart K)) 0) ∧
      Nonempty (K ≅ K.homologyComplex ⊞ contractiblePart K) ∧
      ∀ M A : _root_.HomologicalComplex (ModuleCat.{v} R) c,
        HasZeroDifferential M → Nonempty (_root_.Homotopy (𝟙 A) 0) → Nonempty (K ≅ M ⊞ A) →
          Nonempty (M ≅ K.homologyComplex) ∧ Nonempty (A ≅ contractiblePart K) :=
  ⟨hasZeroDifferential_homologyComplex K,
    nonempty_homotopy_id_zero_contractiblePart K,
    ⟨semisimpleCanonicalDecompositionIso K⟩,
    fun _ _ hM ⟨HA⟩ ⟨e⟩ ↦
      ⟨⟨canonicalMinimalSummandIso hM HA e⟩, ⟨canonicalContractibleSummandIso hM HA e⟩⟩⟩

end Semisimple

end HomologicalComplex

namespace ChainComplex

open _root_.HomologicalComplex
open scoped PaperLib.HomologicalComplex

section Projective

variable {C : Type*} [Category* C] [Abelian C]

/-- In an `ℕ`-indexed chain complex in an abelian category whose terms and homology objects are
all projective, every cycle inclusion `K.iCycles n` is a split monomorphism. -/
scoped instance instIsSplitMonoICyclesOfProjectiveHomology
    (K : _root_.ChainComplex C ℕ) [∀ n, Projective (K.X n)] [∀ n, Projective (K.homology n)]
    (n : ℕ) :
    IsSplitMono (K.iCycles n) :=
  K.isSplitMono_iCycles_of_projective_homology n

open scoped PaperLib.ChainComplex

/-- Explicit canonical decomposition isomorphism `K ≅ K.homologyComplex ⊞ contractiblePart K` for
any `ℕ`-indexed chain complex in an abelian category whose terms and homology objects are
projective. -/
@[expose] noncomputable def projectiveCanonicalDecompositionIso
    (K : _root_.ChainComplex C ℕ) [∀ n, Projective (K.X n)] [∀ n, Projective (K.homology n)] :
    K ≅ K.homologyComplex ⊞ HomologicalComplex.contractiblePart K :=
  HomologicalComplex.canonicalDecompositionIso K

/-- Definitional equality for `PaperLib.ChainComplex.projectiveCanonicalDecompositionIso`. -/
lemma projectiveCanonicalDecompositionIso_def
    (K : _root_.ChainComplex C ℕ) [∀ n, Projective (K.X n)] [∀ n, Projective (K.homology n)] :
    projectiveCanonicalDecompositionIso K = HomologicalComplex.canonicalDecompositionIso K :=
  rfl

/-- Every `ℕ`-indexed chain complex `K` in an abelian category whose terms and homology objects
are projective decomposes canonically as `K ≅ K.homologyComplex ⊞ contractiblePart K` with
`K.homologyComplex` zero-differential and `contractiblePart K` contractible, and in any
decomposition `K ≅ M ⊞ A` into a zero-differential complex `M` and a contractible complex `A`
both summands are uniquely determined up to isomorphism (`M ≅ K.homologyComplex` and
`A ≅ contractiblePart K`). -/
theorem canonicalDecomposition_of_projective_homology
    (K : _root_.ChainComplex C ℕ) [∀ n, Projective (K.X n)] [∀ n, Projective (K.homology n)] :
    HomologicalComplex.HasZeroDifferential K.homologyComplex ∧
      Nonempty (_root_.Homotopy (𝟙 (HomologicalComplex.contractiblePart K)) 0) ∧
      Nonempty (K ≅ K.homologyComplex ⊞ HomologicalComplex.contractiblePart K) ∧
      ∀ M A : _root_.ChainComplex C ℕ,
        HomologicalComplex.HasZeroDifferential M →
          Nonempty (_root_.Homotopy (𝟙 A) 0) → Nonempty (K ≅ M ⊞ A) →
          Nonempty (M ≅ K.homologyComplex) ∧
            Nonempty (A ≅ HomologicalComplex.contractiblePart K) :=
  ⟨HomologicalComplex.hasZeroDifferential_homologyComplex K,
    HomologicalComplex.nonempty_homotopy_id_zero_contractiblePart K,
    ⟨projectiveCanonicalDecompositionIso K⟩,
    fun _ _ hM ⟨HA⟩ ⟨e⟩ ↦
      ⟨⟨HomologicalComplex.canonicalMinimalSummandIso hM HA e⟩,
        ⟨HomologicalComplex.canonicalContractibleSummandIso hM HA e⟩⟩⟩

end Projective

end ChainComplex

namespace HomologicalComplex

open _root_.HomologicalComplex
open scoped PaperLib.HomologicalComplex

section SeparationWitnesses

/-- Concrete split chain complex over `ℤ` given by the biproduct of `ℤ` concentrated in degree `0`
and the elementary disk complex on `ℤ` in degrees `1` and `0`, exhibiting both canonical summands
active simultaneously. -/
@[expose] noncomputable def canonicalWitnessComplexInt :
    _root_.ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj (ModuleCat.of ℤ ℤ)) ⊞
    diskComplex (ComplexShape.down ℕ) (by simp : (ComplexShape.down ℕ).Rel 1 0) (ModuleCat.of ℤ ℤ)

/-- Definitional formula for `PaperLib.HomologicalComplex.canonicalWitnessComplexInt`. -/
lemma canonicalWitnessComplexInt_def :
    canonicalWitnessComplexInt =
      (((single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj (ModuleCat.of ℤ ℤ)) ⊞
        diskComplex (ComplexShape.down ℕ) (by simp : (ComplexShape.down ℕ).Rel 1 0)
          (ModuleCat.of ℤ ℤ)) :=
  rfl

/-- The degree-`0` term of `canonicalWitnessComplexInt` is nontrivial. -/
theorem nontrivial_canonicalWitnessComplexInt_X_zero :
    Nontrivial (canonicalWitnessComplexInt.X 0) := by
  let S := (single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj (ModuleCat.of ℤ ℤ)
  let D := diskComplex (ComplexShape.down ℕ) (by simp : (ComplexShape.down ℕ).Rel 1 0)
    (ModuleCat.of ℤ ℤ)
  have hsplit : (biprod.inl : S ⟶ S ⊞ D).f 0 ≫ (biprod.fst : S ⊞ D ⟶ S).f 0 = 𝟙 (S.X 0) :=
    inl_f_comp_fst_f S D 0
  have hinj : Function.Injective ((biprod.inl : S ⟶ S ⊞ D).f 0).hom := by
    intro x y hxy
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsplit) x
    have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsplit) y
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_coe,
      id_eq] at h h'
    rw [← h, ← h', hxy]
  have hS : Nontrivial (S.X 0) := by
    dsimp only [S]
    rw [single_obj_X_self]
    infer_instance
  rw [canonicalWitnessComplexInt_def]
  exact hinj.nontrivial

/-- `canonicalWitnessComplexInt` is a split chain complex. -/
theorem isSplitComplex_canonicalWitnessComplexInt :
    IsSplitComplex canonicalWitnessComplexInt := by
  rw [canonicalWitnessComplexInt_def, isSplitComplex_biprod_iff]
  exact ⟨isSplitComplex_single _ _ _,
    IsSplitComplex.of_homotopy_id_zero
      (diskComplexHomotopy (by simp : (ComplexShape.down ℕ).Rel 1 0) (by decide)
        (ModuleCat.of ℤ ℤ))⟩

/-- `canonicalWitnessComplexInt` does not have zero differential (its contractible summand is
nonzero). -/
theorem not_hasZeroDifferential_canonicalWitnessComplexInt :
    ¬ HasZeroDifferential canonicalWitnessComplexInt := by
  rw [canonicalWitnessComplexInt_def, hasZeroDifferential_biprod_iff]
  exact fun h ↦ not_hasZeroDifferential_diskComplex_one_zero_int h.2

/-- `canonicalWitnessComplexInt` has nonzero homology in degree `0` (its zero-differential summand
is nonzero). -/
theorem not_isZero_homology_zero_canonicalWitnessComplexInt :
    ¬ IsZero (canonicalWitnessComplexInt.homology 0) := by
  let S := (single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj (ModuleCat.of ℤ ℤ)
  let D := diskComplex (ComplexShape.down ℕ) (by simp : (ComplexShape.down ℕ).Rel 1 0)
    (ModuleCat.of ℤ ℤ)
  let HD := diskComplexHomotopy (by simp : (ComplexShape.down ℕ).Rel 1 0) (by decide)
    (ModuleCat.of ℤ ℤ)
  let eHom : S.homology 0 ≅ (S ⊞ D).homology 0 := (biprodInlHomotopyEquiv S D HD).toHomologyIso 0
  let eZ : ModuleCat.of ℤ ℤ ≅ S.homology 0 :=
    (singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ ℤ)).symm ≪≫
      S.XIsoHomologyOfDEqZero 0 (hasZeroDifferential_single_zero_int.d_eq_zero _ _)
        (hasZeroDifferential_single_zero_int.d_eq_zero _ _)
  intro hZero
  rw [canonicalWitnessComplexInt_def] at hZero
  have hZ0 : IsZero (ModuleCat.of ℤ ℤ) := hZero.of_iso (eZ ≪≫ eHom)
  rw [ModuleCat.isZero_of_iff_subsingleton] at hZ0
  exact not_subsingleton ℤ hZ0

/-- `canonicalWitnessComplexInt` is not contractible. -/
theorem not_nonempty_homotopy_id_zero_canonicalWitnessComplexInt :
    ¬ Nonempty (_root_.Homotopy (𝟙 canonicalWitnessComplexInt) 0) := by
  rintro ⟨HW⟩
  have hH0 : IsZero (canonicalWitnessComplexInt.homology 0) := by
    rw [IsZero.iff_id_eq_zero, ← homologyMap_id,
      HW.homologyMap_eq 0, homologyMap_zero]
  exact not_isZero_homology_zero_canonicalWitnessComplexInt hH0

/-- Positive separation witness on `ChainComplex (ModuleCat ℤ) ℕ`: there exists a nontrivial split
chain complex with both nonzero homology in degree `0` and nonzero differential, so both canonical
summands in its decomposition `K ≅ M ⊞ A` are simultaneously active. -/
theorem exists_nontrivial_active_canonicalDecomposition :
    ∃ K : _root_.ChainComplex (ModuleCat.{0} ℤ) ℕ,
      Nontrivial (K.X 0) ∧ IsSplitComplex K ∧ ¬ IsZero (K.homology 0) ∧
        ¬ HasZeroDifferential K ∧ ¬ Nonempty (_root_.Homotopy (𝟙 K) 0) :=
  ⟨canonicalWitnessComplexInt,
    nontrivial_canonicalWitnessComplexInt_X_zero,
    isSplitComplex_canonicalWitnessComplexInt,
    not_isZero_homology_zero_canonicalWitnessComplexInt,
    not_hasZeroDifferential_canonicalWitnessComplexInt,
    not_nonempty_homotopy_id_zero_canonicalWitnessComplexInt⟩

/-- Negative separation witness on `ChainComplex (ModuleCat ℤ) ℕ`: there exists a nontrivial chain
complex over `ℤ` that admits no direct-sum decomposition `K ≅ M ⊞ A` into a zero-differential
complex `M` and a contractible complex `A`. -/
theorem exists_nontrivial_not_exists_iso_biprod :
    ∃ K : _root_.ChainComplex (ModuleCat.{0} ℤ) ℕ,
      Nontrivial (K.X 1) ∧
        ¬ ∃ M A : _root_.ChainComplex (ModuleCat.{0} ℤ) ℕ,
          HasZeroDifferential M ∧ Nonempty (_root_.Homotopy (𝟙 A) 0) ∧ Nonempty (K ≅ M ⊞ A) := by
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)
  refine ⟨double f hrel, (doubleXIso₀ f hrel).toLinearEquiv.toEquiv.nontrivial, ?_⟩
  rw [← isSplitComplex_iff_exists_iso_biprod]
  exact not_isSplitComplex_double_two_smul_int

end SeparationWitnesses

end HomologicalComplex

end PaperLib
