/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic
public import PaperLib.Combinatorics.CentralSet.StoneCech

/-!
# Central Sets and Ultrafilter Characterizations of Piecewise Syndeticity

This module completes the Stone--Čech foundation for central sets in arbitrary semigroups under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ultrafilter characterizations of syndetic, thick, and piecewise syndetic sets**:
   characterizing syndeticity (`L ∩ {p | A ∈ p} ≠ ∅` for all minimal left ideals `L`),
   thickness (`L ⊆ {p | A ∈ p}` for some minimal left ideal `L`), and piecewise syndeticity
   (`∃ p ∈ K(β S), A ∈ p`), together with partition regularity of piecewise syndetic sets
   (with `@[to_additive]` counterparts).
2. **Central sets (`PaperLib.Set.IsCentralSet` and `PaperLib.Set.IsAddCentralSet`)**: sets
   belonging to a minimal idempotent ultrafilter in `β S`, multiplicative--additive transport,
   characterization via idempotents (`p * p = p` / `p + p = p`) in `K(β S)`, monotonicity,
   boundary cases (`Set.univ` and `∅`), containment of thick sets, piecewise syndeticity of
   central sets, partition regularity, containment of `Hindman.FP` / `Hindman.FS` sets, and the
   exact `ℕ+` ↔ `ℕ` equivalence.
3. **Concrete nontrivial separation witnesses on `ℕ+`**: multiples `{x : ℕ+ | (k : ℕ) ∣ (x : ℕ)}`
   via `Ultrafilter.extend_add_of_mem_topologicalCentre` on `ℕ+ →ₙ+ ZMod k`, even positive
   integers as central proper subsets, odd positive integers as syndetic and piecewise syndetic
   sets that are not central, singletons as non-central, and `twoPowIntervalUnion` as a thick
   hence central proper subset.

## Main definitions

- `PaperLib.Set.IsCentralSet`, `PaperLib.Set.IsAddCentralSet`: central and additively central
  subsets of a semigroup via minimal idempotents in `Ultrafilter S`.

## Main results

- `PaperLib.Set.isThickSet_iff_exists_isMinimalLeftIdeal_subset`,
  `PaperLib.Set.isAddThickSet_iff_exists_isMinimalLeftIdeal_subset`,
  `PaperLib.Set.isSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty`,
  `PaperLib.Set.isAddSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty`,
  `PaperLib.Set.isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal`,
  `PaperLib.Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal`,
  `PaperLib.Set.IsPiecewiseSyndeticSet.exists_mem_inter_isPiecewiseSyndeticSet`,
  `PaperLib.Set.IsAddPiecewiseSyndeticSet.exists_mem_inter_isAddPiecewiseSyndeticSet`: ultrafilter
  characterizations and partition regularity.
- `PaperLib.Set.isCentralSet_def`, `PaperLib.Set.isAddCentralSet_def`,
  `PaperLib.Set.isAddCentralSet_multiplicative_iff`,
  `PaperLib.Set.isCentralSet_iff_exists_mem_minimalIdeal_idempotent`,
  `PaperLib.Set.isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent`: unfolding equations,
  transport, and minimal-kernel idempotent characterizations.
- `PaperLib.Set.IsCentralSet.mono`, `PaperLib.Set.IsAddCentralSet.mono`,
  `PaperLib.Set.isCentralSet_univ`, `PaperLib.Set.isAddCentralSet_univ`,
  `PaperLib.Set.not_isCentralSet_empty`, `PaperLib.Set.not_isAddCentralSet_empty`,
  `PaperLib.Set.IsThickSet.isCentralSet`, `PaperLib.Set.IsAddThickSet.isAddCentralSet`,
  `PaperLib.Set.IsCentralSet.isPiecewiseSyndeticSet`,
  `PaperLib.Set.IsAddCentralSet.isAddPiecewiseSyndeticSet`,
  `PaperLib.Set.IsCentralSet.exists_mem_inter_isCentralSet`,
  `PaperLib.Set.IsAddCentralSet.exists_mem_inter_isAddCentralSet`,
  `PaperLib.Set.IsCentralSet.exists_FP`, `PaperLib.Set.IsAddCentralSet.exists_FS`,
  `PaperLib.Set.isAddCentralSet_preimage_pnatVal_iff`, `PaperLib.Set.isAddCentralSet_pnat_iff`:
  structural properties of central sets, Hindman IP/FS containment, and the `ℕ+` ↔ `ℕ` bridge.
- `PaperLib.Set.isAddCentralSet_dvd_pnat`, `PaperLib.Set.isAddCentralSet_even_pnat`,
  `PaperLib.Set.not_isAddCentralSet_odd_pnat`,
  `PaperLib.Set.isAddPiecewiseSyndeticSet_odd_not_isAddCentralSet_pnat`,
  `PaperLib.Set.not_isAddCentralSet_singleton_pnat`,
  `PaperLib.Set.isAddCentralSet_twoPowIntervalUnion_pnat`: concrete nontrivial witnesses on `ℕ+`.

## References

- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, DOI `10.1515/9781400855162`.
- V. Bergelson and N. Hindman, *Nonmetrizable topological dynamics and Ramsey theory*, Trans. Amer.
  Math. Soc. 320 (1990), 293--320, DOI `10.1090/s0002-9947-1990-0982232-5`.
- N. Hindman, A. Maleki, and D. Strauss, *Central sets and their combinatorial characterization*,
  J. Combin. Theory Ser. A 74 (1996), 188--208, DOI `10.1006/jcta.1996.0048`.
- N. Hindman and D. Strauss, *Algebra in the Stone--Čech Compactification*, De Gruyter, 2011,
  DOI `10.1515/9783110258356`.
* Sayan Goswami, *An infinitary Zero sum theorem*, arXiv:2202.01070 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Set

/-! ### 1. Ultrafilter Characterizations of Syndetic, Thick, and Piecewise Syndetic Sets -/

section UltrafilterCharacterizations

open scoped PaperLib.UltrafilterSemigroup
open _root_.Set (IsThickSet IsAddThickSet IsSyndeticSet IsAddSyndeticSet
  IsPiecewiseSyndeticSet IsAddPiecewiseSyndeticSet
  leftPreimageSet leftAddPreimageSet mem_leftPreimageSet_iff mem_leftAddPreimageSet_iff
  isThickSet_iff isAddThickSet_iff isSyndeticSet_iff_iUnion_eq_univ
  isSyndeticSet_iff_not_isThickSet_compl isPiecewiseSyndeticSet_iff isAddPiecewiseSyndeticSet_iff
  isAddSyndeticSet_even_pnat isAddSyndeticSet_odd_pnat
  not_isAddPiecewiseSyndeticSet_singleton_pnat isAddThickSet_twoPowIntervalUnion_pnat)

private lemma isThickSet_multiplicative_iff {S : Type*} [AddSemigroup S] {A : Set S} :
    IsThickSet (Multiplicative.toAdd ⁻¹' A) ↔ IsAddThickSet A := by
  rw [isThickSet_iff, isAddThickSet_iff]
  refine ⟨fun h F ↦ ?_, fun h F ↦ ?_⟩
  · obtain ⟨s, hs⟩ := h (F.map Multiplicative.ofAdd.toEmbedding)
    refine ⟨s.toAdd, fun t htF ↦ ?_⟩
    simpa only [Set.mem_preimage, toAdd_mul, toAdd_ofAdd] using
      hs (Multiplicative.ofAdd t) (Finset.mem_map.mpr ⟨t, htF, rfl⟩)
  · obtain ⟨s, hs⟩ := h (F.map Multiplicative.toAdd.toEmbedding)
    refine ⟨Multiplicative.ofAdd s, fun t htF ↦ ?_⟩
    simpa only [Set.mem_preimage, toAdd_mul, toAdd_ofAdd] using
      hs t.toAdd (Finset.mem_map.mpr ⟨t, htF, rfl⟩)

private lemma isPiecewiseSyndeticSet_multiplicative_iff {S : Type*} [AddSemigroup S] {A : Set S} :
    IsPiecewiseSyndeticSet (Multiplicative.toAdd ⁻¹' A) ↔ IsAddPiecewiseSyndeticSet A := by
  classical
  rw [isPiecewiseSyndeticSet_iff, isAddPiecewiseSyndeticSet_iff]
  refine ⟨fun ⟨G, hGne, hT⟩ ↦ ⟨G.image Multiplicative.toAdd, hGne.image _, ?_⟩,
      fun ⟨G, hGne, hT⟩ ↦ ⟨G.image Multiplicative.ofAdd, hGne.image _, ?_⟩⟩
  · rw [← isThickSet_multiplicative_iff]
    refine hT.mono fun s hs ↦ ?_
    rw [Set.mem_iUnion₂] at hs
    obtain ⟨t, htG, hts⟩ := hs
    rw [mem_leftPreimageSet_iff, Set.mem_preimage, toAdd_mul] at hts
    exact Set.mem_preimage.mpr <| Set.mem_iUnion₂.mpr
      ⟨t.toAdd, Finset.mem_image_of_mem _ htG, mem_leftAddPreimageSet_iff.mpr hts⟩
  · have hT' : IsThickSet (Multiplicative.toAdd ⁻¹' ⋃ t ∈ G, leftAddPreimageSet t A) :=
      isThickSet_multiplicative_iff.mpr hT
    refine hT'.mono fun s hs ↦ ?_
    rw [Set.mem_preimage, Set.mem_iUnion₂] at hs
    obtain ⟨t, htG, hts⟩ := hs
    rw [mem_leftAddPreimageSet_iff] at hts
    exact Set.mem_iUnion₂.mpr ⟨Multiplicative.ofAdd t, Finset.mem_image_of_mem _ htG,
      by simpa [mem_leftPreimageSet_iff] using hts⟩

private lemma isThickSet_iff_exists_isMinimalLeftIdeal_subset_mul {S : Type*} [Semigroup S]
    [Nonempty S] {A : Set S} :
    IsThickSet A ↔
      ∃ L : Set (Ultrafilter S),
        Semigroup.IsMinimalLeftIdeal (Ultrafilter S) L ∧ L ⊆ {p : Ultrafilter S | A ∈ p} := by
  classical
  constructor
  · intro hA
    let ℱ : Set (Set S) := Set.range fun t : S ↦ leftPreimageSet t A
    have hfip : ∀ T : Finset (Set S),
        (T : Set (Set S)) ⊆ ℱ → (⋂₀ (T : Set (Set S))).Nonempty := by
      intro T hT
      let pick : Set S → S := fun B ↦
        if hB : B ∈ ℱ then Classical.choose hB else Classical.arbitrary S
      obtain ⟨s, hs⟩ := isThickSet_iff.mp hA (T.image pick)
      refine ⟨s, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
      have hBℱ : B ∈ ℱ := hT hBT
      have hpick := hs (pick B) (Finset.mem_image_of_mem pick hBT)
      have hEq : leftPreimageSet (pick B) A = B := by
        dsimp only [pick]
        split_ifs
        exact Classical.choose_spec hBℱ
      rw [← hEq, mem_leftPreimageSet_iff]
      exact hpick
    obtain ⟨q, hq⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ℱ hfip
    obtain ⟨L, hLsub, hLcl⟩ := Semigroup.exists_isMinimalClosedLeftIdeal_subset
      (Semigroup.isLeftIdeal_principalLeftIdeal q) (Semigroup.isClosed_principalLeftIdeal q)
    refine ⟨L, Semigroup.isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal.mpr hLcl,
      fun p hpL ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Semigroup.mem_principalLeftIdeal_iff.mp (hLsub hpL)
    rw [Set.mem_ofPred_eq, Ultrafilter.mem_mul_iff_leftPreimageSet]
    have huniv : {t : S | leftPreimageSet t A ∈ q} = Set.univ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hq ⟨t, rfl⟩
    rw [huniv]
    exact Filter.univ_mem
  · rintro ⟨L, hL, hLA⟩
    rw [isThickSet_iff]
    intro F
    obtain ⟨q, hqL⟩ := hL.nonempty
    have hmem : (⋂ t ∈ F, leftPreimageSet t A) ∈ q :=
      (Filter.biInter_finset_mem F).mpr fun t _ ↦
        Ultrafilter.mem_pure_mul_iff.mp (hLA (hL.mul_mem (pure t) hqL))
    obtain ⟨s, hs⟩ := Ultrafilter.nonempty_of_mem hmem
    refine ⟨s, fun t htF ↦ ?_⟩
    rw [Set.mem_iInter₂] at hs
    exact mem_leftPreimageSet_iff.mp (hs t htF)

/-- An additive subset $A \subseteq S$ of a nonempty additive semigroup $S$ is additively thick if
and only if there exists a minimal additive left ideal $L \subseteq \beta S$ such that $A \in p$
for all $p \in L$. -/
theorem isAddThickSet_iff_exists_isMinimalLeftIdeal_subset {S : Type*} [AddSemigroup S]
    [Nonempty S] {A : Set S} :
    IsAddThickSet A ↔
      ∃ L : Set (Ultrafilter S),
        AddSemigroup.IsMinimalLeftIdeal (Ultrafilter S) L ∧
          L ⊆ {p : Ultrafilter S | A ∈ p} := by
  let _ : Nonempty (Multiplicative S) := ⟨Multiplicative.ofAdd (Classical.arbitrary S)⟩
  rw [← isThickSet_multiplicative_iff, isThickSet_iff_exists_isMinimalLeftIdeal_subset_mul]
  refine ⟨fun ⟨L, hL, hLA⟩ ↦
      ⟨Ultrafilter.multiplicativeHomeomorph S ⁻¹' L,
        Ultrafilter.isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff.mpr hL,
        fun p hp ↦ ?_⟩,
      fun ⟨L, hL, hLA⟩ ↦
      ⟨(Ultrafilter.multiplicativeHomeomorph S).symm ⁻¹' L, ?_, fun p hp ↦ ?_⟩⟩
  · have hmem : (Multiplicative.toAdd ⁻¹' A) ∈ Ultrafilter.multiplicativeHomeomorph S p := hLA hp
    change (Multiplicative.toAdd ⁻¹' A) ∈ p.map Multiplicative.ofAdd at hmem
    exact Ultrafilter.mem_map.mp hmem
  · rw [← Ultrafilter.isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff]
    convert hL using 1
    ext p
    simp [Set.mem_preimage, Function.comp_def]
  · have hmem : A ∈ (Ultrafilter.multiplicativeHomeomorph S).symm p := hLA hp
    change A ∈ p.map Multiplicative.toAdd at hmem
    exact Ultrafilter.mem_map.mp hmem

/-- A subset $A \subseteq S$ of a nonempty semigroup $S$ is thick if and only if there exists a
minimal left ideal $L \subseteq \beta S$ such that $A \in p$ for all $p \in L$. -/
@[to_additive existing isAddThickSet_iff_exists_isMinimalLeftIdeal_subset]
theorem isThickSet_iff_exists_isMinimalLeftIdeal_subset {S : Type*} [Semigroup S] [Nonempty S]
    {A : Set S} :
    IsThickSet A ↔
      ∃ L : Set (Ultrafilter S),
        Semigroup.IsMinimalLeftIdeal (Ultrafilter S) L ∧ L ⊆ {p : Ultrafilter S | A ∈ p} :=
  isThickSet_iff_exists_isMinimalLeftIdeal_subset_mul

/-- A subset $A \subseteq S$ of a nonempty semigroup $S$ is syndetic if and only if
$L \cap \{p \in \beta S \mid A \in p\} \neq \emptyset$ for every minimal left ideal
$L \subseteq \beta S$. -/
@[to_additive isAddSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty
  /-- A subset $A \subseteq S$ of a nonempty additive semigroup $S$ is additively syndetic if and
  only if $L \cap \{p \in \beta S \mid A \in p\} \neq \emptyset$ for every minimal additive left
  ideal $L \subseteq \beta S$. -/]
theorem isSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty {S : Type*} [Semigroup S]
    [Nonempty S] {A : Set S} :
    IsSyndeticSet A ↔
      ∀ L : Set (Ultrafilter S),
        Semigroup.IsMinimalLeftIdeal (Ultrafilter S) L →
          (L ∩ {p : Ultrafilter S | A ∈ p}).Nonempty := by
  constructor
  · intro hA L hL
    obtain ⟨F, hF⟩ := isSyndeticSet_iff_iUnion_eq_univ.mp hA
    obtain ⟨q, hqL⟩ := hL.nonempty
    have hmem : (⋃ t ∈ F, leftPreimageSet t A) ∈ q := hF ▸ Filter.univ_mem
    obtain ⟨t, _, htq⟩ := (Ultrafilter.finite_biUnion_mem_iff F.finite_toSet).mp hmem
    exact ⟨pure t * q, hL.mul_mem (pure t) hqL, Ultrafilter.mem_pure_mul_iff.mpr htq⟩
  · intro h
    rw [isSyndeticSet_iff_not_isThickSet_compl]
    intro hAc
    obtain ⟨L, hL, hLsub⟩ := isThickSet_iff_exists_isMinimalLeftIdeal_subset.mp hAc
    obtain ⟨p, hpL, hpA⟩ := h L hL
    exact (Ultrafilter.compl_mem_iff_notMem.mp (hLsub hpL)) hpA

private lemma isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal_mul {S : Type*} [Semigroup S]
    [Nonempty S] {A : Set S} :
    IsPiecewiseSyndeticSet A ↔
      ∃ p ∈ Semigroup.minimalIdeal (Ultrafilter S), A ∈ p := by
  constructor
  · intro hA
    obtain ⟨G, _, hT⟩ := isPiecewiseSyndeticSet_iff.mp hA
    obtain ⟨L, hL, hLsub⟩ := isThickSet_iff_exists_isMinimalLeftIdeal_subset.mp hT
    obtain ⟨q, hqL⟩ := hL.nonempty
    obtain ⟨t, _, htq⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff G.finite_toSet).mp (hLsub hqL)
    exact ⟨pure t * q, hL.subset_minimalIdeal (hL.mul_mem (pure t) hqL),
      Ultrafilter.mem_pure_mul_iff.mpr htq⟩
  · rintro ⟨p, hp, hAp⟩
    obtain ⟨L, hL, hpL⟩ := Semigroup.mem_minimalIdeal_iff.mp hp
    have hcov : L ⊆ ⋃ t : S, {q : Ultrafilter S | leftPreimageSet t A ∈ q} := by
      intro q hqL
      have hprin : Semigroup.principalLeftIdeal q = L :=
        Semigroup.principalLeftIdeal_eq_of_isMinimalLeftIdeal hL hqL
      obtain ⟨r, hr⟩ := Semigroup.mem_principalLeftIdeal_iff.mp (hprin.symm ▸ hpL)
      have hopen : IsOpen ((· * q) ⁻¹' {u : Ultrafilter S | A ∈ u}) :=
        (ultrafilter_isOpen_basic A).preimage (IsRightTopologicalSemigroup.continuous_mul_right q)
      obtain ⟨_, hmem_open, t, rfl⟩ :=
        mem_closure_iff.mp (denseRange_pure r) _ hopen (by simpa [hr] using hAp)
      exact Set.mem_iUnion.mpr ⟨t, Ultrafilter.mem_pure_mul_iff.mp hmem_open⟩
    obtain ⟨G, hG⟩ := (Semigroup.isCompact_of_isMinimalLeftIdeal hL).elim_finite_subcover
      (fun t ↦ {q : Ultrafilter S | leftPreimageSet t A ∈ q})
      (fun t ↦ ultrafilter_isOpen_basic _) hcov
    obtain ⟨q₀, hq₀L⟩ := hL.nonempty
    obtain ⟨t₀, ht₀G, _⟩ := Set.mem_iUnion₂.mp (hG hq₀L)
    refine isPiecewiseSyndeticSet_iff.mpr ⟨G, ⟨t₀, ht₀G⟩,
      isThickSet_iff_exists_isMinimalLeftIdeal_subset.mpr ⟨L, hL, fun q hqL ↦ ?_⟩⟩
    obtain ⟨t, htG, htq⟩ := Set.mem_iUnion₂.mp (hG hqL)
    exact Filter.mem_of_superset htq
      (Set.subset_biUnion_of_mem (u := fun x ↦ leftPreimageSet x A) (Finset.mem_coe.mpr htG))

/-- A subset $A \subseteq S$ of a nonempty additive semigroup $S$ is additively piecewise syndetic
if and only if there exists $p \in K(\beta S)$ with $A \in p$. -/
theorem isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal {S : Type*} [AddSemigroup S]
    [Nonempty S] {A : Set S} :
    IsAddPiecewiseSyndeticSet A ↔
      ∃ p ∈ AddSemigroup.minimalIdeal (Ultrafilter S), A ∈ p := by
  let _ : Nonempty (Multiplicative S) := ⟨Multiplicative.ofAdd (Classical.arbitrary S)⟩
  rw [← isPiecewiseSyndeticSet_multiplicative_iff,
    isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal_mul]
  refine ⟨fun ⟨p, hp, hAp⟩ ↦ ⟨(Ultrafilter.multiplicativeHomeomorph S).symm p, ?_, ?_⟩,
      fun ⟨p, hp, hAp⟩ ↦ ⟨Ultrafilter.multiplicativeHomeomorph S p,
        Ultrafilter.mem_minimalIdeal_multiplicativeHomeomorph_iff.mp hp, ?_⟩⟩
  · rw [Ultrafilter.mem_minimalIdeal_multiplicativeHomeomorph_iff,
      Homeomorph.apply_symm_apply]
    exact hp
  · rw [← Homeomorph.apply_symm_apply (Ultrafilter.multiplicativeHomeomorph S) p] at hAp
    change (Multiplicative.toAdd ⁻¹' A) ∈
      ((Ultrafilter.multiplicativeHomeomorph S).symm p).map Multiplicative.ofAdd at hAp
    exact Ultrafilter.mem_map.mp hAp
  · change (Multiplicative.toAdd ⁻¹' A) ∈ p.map Multiplicative.ofAdd
    exact Ultrafilter.mem_map.mpr hAp

/-- A subset $A \subseteq S$ of a nonempty semigroup $S$ is piecewise syndetic if and only if
there exists $p \in K(\beta S)$ with $A \in p$. -/
@[to_additive existing isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal]
theorem isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal {S : Type*} [Semigroup S] [Nonempty S]
    {A : Set S} :
    IsPiecewiseSyndeticSet A ↔
      ∃ p ∈ Semigroup.minimalIdeal (Ultrafilter S), A ∈ p :=
  isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal_mul

/-- Partition regularity of piecewise syndetic sets: if $A \subseteq S$ is piecewise syndetic and
$A \subseteq \bigcup_{i \in I} C_i$ for a finite index set $I$, then $A \cap C_i$ is piecewise
syndetic for some $i \in I$. -/
@[to_additive IsAddPiecewiseSyndeticSet.exists_mem_inter_isAddPiecewiseSyndeticSet
  /-- Partition regularity of additively piecewise syndetic sets: if $A \subseteq S$ is additively
  piecewise syndetic and $A \subseteq \bigcup_{i \in I} C_i$ for a finite index set $I$, then
  $A \cap C_i$ is additively piecewise syndetic for some $i \in I$. -/]
theorem IsPiecewiseSyndeticSet.exists_mem_inter_isPiecewiseSyndeticSet {S ι : Type*}
    [Semigroup S] {A : Set S} (hA : IsPiecewiseSyndeticSet A) {I : Finset ι} {C : ι → Set S}
    (hcov : A ⊆ ⋃ i ∈ I, C i) :
    ∃ i ∈ I, IsPiecewiseSyndeticSet (A ∩ C i) := by
  obtain ⟨G, ⟨t₀, _⟩, _⟩ := isPiecewiseSyndeticSet_iff.mp hA
  have : Nonempty S := ⟨t₀⟩
  obtain ⟨p, hp, hAp⟩ := isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hA
  obtain ⟨i, hiI, hi_mem⟩ :=
    (Ultrafilter.finite_biUnion_mem_iff I.finite_toSet).mp (Filter.mem_of_superset hAp hcov)
  exact ⟨i, hiI, isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr
    ⟨p, hp, Filter.inter_mem hAp hi_mem⟩⟩

end UltrafilterCharacterizations

/-! ### 2. Central Sets and Their Properties -/

section CentralDefs

/-- A subset $A \subseteq S$ of a semigroup $S$ is *central* if there exists a minimal idempotent
ultrafilter $p \in \beta S$ with $A \in p$. -/
@[expose] def IsCentralSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  ∃ p : Ultrafilter S,
    let _ := Ultrafilter.semigroup (M := S)
    Semigroup.IsMinimalIdempotentElem p ∧ A ∈ p

/-- Definitional unfolding of `PaperLib.Set.IsCentralSet`. -/
theorem isCentralSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsCentralSet A =
      (∃ p : Ultrafilter S,
        let _ := Ultrafilter.semigroup (M := S)
        Semigroup.IsMinimalIdempotentElem p ∧ A ∈ p) := rfl

/-- A subset $A \subseteq S$ of an additive semigroup $S$ is *additively central* if there exists
a minimal additive idempotent ultrafilter $p \in \beta S$ with $A \in p$. -/
@[expose] def IsAddCentralSet {S : Type*} [AddSemigroup S] (A : Set S) : Prop :=
  ∃ p : Ultrafilter S,
    let _ := Ultrafilter.addSemigroup (M := S)
    AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ p

/-- Definitional unfolding of `PaperLib.Set.IsAddCentralSet`. -/
theorem isAddCentralSet_def {S : Type*} [AddSemigroup S] (A : Set S) :
    IsAddCentralSet A =
      (∃ p : Ultrafilter S,
        let _ := Ultrafilter.addSemigroup (M := S)
        AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ p) := rfl

end CentralDefs

section CentralProperties

open scoped PaperLib.UltrafilterSemigroup
open _root_.Set (IsThickSet IsAddThickSet IsPiecewiseSyndeticSet IsAddPiecewiseSyndeticSet)

/-- Transport between `PaperLib.Set.IsCentralSet` on `Multiplicative S` and
`PaperLib.Set.IsAddCentralSet` on `S`. -/
theorem isAddCentralSet_multiplicative_iff {S : Type*} [AddSemigroup S] {A : Set S} :
    IsCentralSet (Multiplicative.toAdd ⁻¹' A) ↔ IsAddCentralSet A := by
  rw [isCentralSet_def, isAddCentralSet_def]
  change (∃ q : Ultrafilter (Multiplicative S),
      Semigroup.IsMinimalIdempotentElem q ∧ (Multiplicative.toAdd ⁻¹' A) ∈ q) ↔
    (∃ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ p)
  refine ⟨fun ⟨q, hq, hqA⟩ ↦ ⟨(Ultrafilter.multiplicativeHomeomorph S).symm q, ?_, ?_⟩,
      fun ⟨p, hp, hpA⟩ ↦ ⟨Ultrafilter.multiplicativeHomeomorph S p,
        Ultrafilter.isMinimalIdempotentElem_multiplicativeHomeomorph_iff.mp hp, ?_⟩⟩
  · rw [Ultrafilter.isMinimalIdempotentElem_multiplicativeHomeomorph_iff,
      Homeomorph.apply_symm_apply]
    exact hq
  · rw [← Homeomorph.apply_symm_apply (Ultrafilter.multiplicativeHomeomorph S) q] at hqA
    change (Multiplicative.toAdd ⁻¹' A) ∈
      ((Ultrafilter.multiplicativeHomeomorph S).symm q).map Multiplicative.ofAdd at hqA
    exact Ultrafilter.mem_map.mp hqA
  · change (Multiplicative.toAdd ⁻¹' A) ∈ p.map Multiplicative.ofAdd
    exact Ultrafilter.mem_map.mpr hpA

/-- A subset $A \subseteq S$ of a semigroup $S$ is central if and only if there exists an
idempotent ultrafilter $p \in K(\beta S)$ with $A \in p$. -/
theorem isCentralSet_iff_exists_mem_minimalIdeal_idempotent {S : Type*} [Semigroup S]
    {A : Set S} :
    IsCentralSet A ↔
      ∃ p ∈ Semigroup.minimalIdeal (Ultrafilter S), p * p = p ∧ A ∈ p := by
  rw [isCentralSet_def]
  change (∃ p : Ultrafilter S, Semigroup.IsMinimalIdempotentElem p ∧ A ∈ p) ↔ _
  simp only [Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal, isIdempotentElem_iff]
  exact ⟨fun ⟨p, ⟨hpK, hp_idem⟩, hAp⟩ ↦ ⟨p, hpK, hp_idem, hAp⟩,
    fun ⟨p, hpK, hp_idem, hAp⟩ ↦ ⟨p, ⟨hpK, hp_idem⟩, hAp⟩⟩

/-- A subset $A \subseteq S$ of an additive semigroup $S$ is additively central if and only if
there exists an additive idempotent ultrafilter $p \in K(\beta S)$ with $A \in p$. -/
theorem isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent {S : Type*} [AddSemigroup S]
    {A : Set S} :
    IsAddCentralSet A ↔
      ∃ p ∈ AddSemigroup.minimalIdeal (Ultrafilter S), p + p = p ∧ A ∈ p := by
  rw [isAddCentralSet_def]
  change (∃ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ p) ↔ _
  simp only [AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal]
  exact ⟨fun ⟨p, ⟨hpK, hpp⟩, hAp⟩ ↦ ⟨p, hpK, hpp, hAp⟩,
    fun ⟨p, hpK, hpp, hAp⟩ ↦ ⟨p, ⟨hpK, hpp⟩, hAp⟩⟩

/-- Any superset of a central set in a semigroup $S$ is central. -/
theorem IsCentralSet.mono {S : Type*} [Semigroup S] {A B : Set S} (hA : IsCentralSet A)
    (hAB : A ⊆ B) : IsCentralSet B := by
  rw [isCentralSet_def] at hA ⊢
  obtain ⟨p, hp, hAp⟩ := hA
  exact ⟨p, hp, Filter.mem_of_superset hAp hAB⟩

/-- Any superset of an additively central set in an additive semigroup $S$ is additively
central. -/
theorem IsAddCentralSet.mono {S : Type*} [AddSemigroup S] {A B : Set S} (hA : IsAddCentralSet A)
    (hAB : A ⊆ B) : IsAddCentralSet B := by
  rw [isAddCentralSet_def] at hA ⊢
  obtain ⟨p, hp, hAp⟩ := hA
  exact ⟨p, hp, Filter.mem_of_superset hAp hAB⟩

/-- In a nonempty semigroup $S$, the universal set `Set.univ` is central. -/
@[simp]
theorem isCentralSet_univ {S : Type*} [Semigroup S] [Nonempty S] :
    IsCentralSet (Set.univ : Set S) := by
  rw [isCentralSet_def]
  obtain ⟨p, hp⟩ := Semigroup.exists_isMinimalIdempotentElem (S := Ultrafilter S)
  exact ⟨p, hp, Filter.univ_mem⟩

/-- In a nonempty additive semigroup $S$, the universal set `Set.univ` is additively central. -/
@[simp]
theorem isAddCentralSet_univ {S : Type*} [AddSemigroup S] [Nonempty S] :
    IsAddCentralSet (Set.univ : Set S) := by
  rw [isAddCentralSet_def]
  obtain ⟨p, hp⟩ :=
    AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter S)
  exact ⟨p, hp, Filter.univ_mem⟩

/-- In any semigroup $S$, the empty set is not central. -/
@[simp]
theorem not_isCentralSet_empty {S : Type*} [Semigroup S] : ¬ IsCentralSet (∅ : Set S) := by
  rw [isCentralSet_def]
  rintro ⟨_, _, hmem⟩
  exact Ultrafilter.empty_notMem hmem

/-- In any additive semigroup $S$, the empty set is not additively central. -/
@[simp]
theorem not_isAddCentralSet_empty {S : Type*} [AddSemigroup S] :
    ¬ IsAddCentralSet (∅ : Set S) := by
  rw [isAddCentralSet_def]
  rintro ⟨_, _, hmem⟩
  exact Ultrafilter.empty_notMem hmem

/-- Every thick subset $T \subseteq S$ of a semigroup $S$ is central. -/
theorem IsThickSet.isCentralSet {S : Type*} [Semigroup S] {T : Set S} (hT : IsThickSet T) :
    IsCentralSet T := by
  obtain ⟨s₀, _⟩ := hT ∅
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨L, hL, hLT⟩ := isThickSet_iff_exists_isMinimalLeftIdeal_subset.mp hT
  obtain ⟨p, hpL, hp_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hL
  rw [isCentralSet_def]
  exact ⟨p, Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hL hpL hp_idem, hLT hpL⟩

/-- Every additively thick subset $T \subseteq S$ of an additive semigroup $S$ is additively
central. -/
theorem IsAddThickSet.isAddCentralSet {S : Type*} [AddSemigroup S] {T : Set S}
    (hT : IsAddThickSet T) : IsAddCentralSet T :=
  isAddCentralSet_multiplicative_iff.mp
    (IsThickSet.isCentralSet (isThickSet_multiplicative_iff.mpr hT))

/-- Every central subset $A \subseteq S$ of a semigroup $S$ is piecewise syndetic. -/
theorem IsCentralSet.isPiecewiseSyndeticSet {S : Type*} [Semigroup S] {A : Set S}
    (hA : IsCentralSet A) : IsPiecewiseSyndeticSet A := by
  obtain ⟨p, hpK, _, hAp⟩ := isCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hA
  have : Nonempty S := ⟨(Ultrafilter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ p)).some⟩
  exact isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨p, hpK, hAp⟩

/-- Every additively central subset $A \subseteq S$ of an additive semigroup $S$ is additively
piecewise syndetic. -/
theorem IsAddCentralSet.isAddPiecewiseSyndeticSet {S : Type*} [AddSemigroup S] {A : Set S}
    (hA : IsAddCentralSet A) : IsAddPiecewiseSyndeticSet A := by
  obtain ⟨p, hpK, _, hAp⟩ := isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hA
  have : Nonempty S := ⟨(Ultrafilter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ p)).some⟩
  exact isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨p, hpK, hAp⟩

/-- Partition regularity of central sets: if $A \subseteq S$ is central and
$A \subseteq \bigcup_{i \in I} C_i$ for a finite index set $I$, then $A \cap C_i$ is central for
some $i \in I$. -/
theorem IsCentralSet.exists_mem_inter_isCentralSet {S ι : Type*} [Semigroup S] {A : Set S}
    (hA : IsCentralSet A) {I : Finset ι} {C : ι → Set S} (hcov : A ⊆ ⋃ i ∈ I, C i) :
    ∃ i ∈ I, IsCentralSet (A ∩ C i) := by
  rw [isCentralSet_def] at hA
  obtain ⟨p, hp, hAp⟩ := hA
  obtain ⟨i, hiI, hi_mem⟩ :=
    (Ultrafilter.finite_biUnion_mem_iff I.finite_toSet).mp (Filter.mem_of_superset hAp hcov)
  exact ⟨i, hiI, by rw [isCentralSet_def]; exact ⟨p, hp, Filter.inter_mem hAp hi_mem⟩⟩

/-- Partition regularity of additively central sets: if $A \subseteq S$ is additively central and
$A \subseteq \bigcup_{i \in I} C_i$ for a finite index set $I$, then $A \cap C_i$ is additively
central for some $i \in I$. -/
theorem IsAddCentralSet.exists_mem_inter_isAddCentralSet {S ι : Type*} [AddSemigroup S]
    {A : Set S} (hA : IsAddCentralSet A) {I : Finset ι} {C : ι → Set S}
    (hcov : A ⊆ ⋃ i ∈ I, C i) :
    ∃ i ∈ I, IsAddCentralSet (A ∩ C i) := by
  rw [isAddCentralSet_def] at hA
  obtain ⟨p, hp, hAp⟩ := hA
  obtain ⟨i, hiI, hi_mem⟩ :=
    (Ultrafilter.finite_biUnion_mem_iff I.finite_toSet).mp (Filter.mem_of_superset hAp hcov)
  exact ⟨i, hiI, by rw [isAddCentralSet_def]; exact ⟨p, hp, Filter.inter_mem hAp hi_mem⟩⟩

/-- Every central subset $A \subseteq S$ of a semigroup $S$ contains an `FP`-set (`Hindman.FP`). -/
theorem IsCentralSet.exists_FP {S : Type*} [Semigroup S] {A : Set S} (hA : IsCentralSet A) :
    ∃ a : Stream' S, ∀ m : S, Hindman.FP a m → m ∈ A := by
  obtain ⟨p, _, hp_idem, hAp⟩ := isCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hA
  exact Hindman.exists_FP_of_large p hp_idem A hAp

/-- Every additively central subset $A \subseteq S$ of an additive semigroup $S$ contains an
`FS`-set (`Hindman.FS`). -/
theorem IsAddCentralSet.exists_FS {S : Type*} [AddSemigroup S] {A : Set S}
    (hA : IsAddCentralSet A) :
    ∃ a : Stream' S, ∀ m : S, Hindman.FS a m → m ∈ A := by
  obtain ⟨p, _, hpp, hAp⟩ := isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hA
  exact Hindman.exists_FS_of_large p hpp A hAp

/-- A preimage `PNat.val ⁻¹' B` is additively central in `ℕ+` if and only if `B` is additively
central in `ℕ`. -/
theorem isAddCentralSet_preimage_pnatVal_iff {B : Set ℕ} :
    IsAddCentralSet (PNat.val ⁻¹' B) ↔ IsAddCentralSet B := by
  rw [isAddCentralSet_def, isAddCentralSet_def]
  change (∃ q : Ultrafilter ℕ+, AddSemigroup.IsMinimalIdempotentElem q ∧ PNat.val ⁻¹' B ∈ q) ↔
    (∃ p : Ultrafilter ℕ, AddSemigroup.IsMinimalIdempotentElem p ∧ B ∈ p)
  have hI : AddSemigroup.IsTwoSidedIdeal (Set.range (PNat.coeAddHom : ℕ+ →ₙ+ ℕ)) :=
    ⟨by rintro s _ ⟨x, rfl⟩; exact ⟨⟨s + x, Nat.add_pos_right s x.pos⟩, rfl⟩,
     by rintro _ s ⟨x, rfl⟩; exact ⟨⟨x + s, Nat.add_pos_left x.pos s⟩, rfl⟩⟩
  constructor
  · rintro ⟨q, hq, hqB⟩
    refine ⟨q.map PNat.coeAddHom, ?_, hqB⟩
    exact (Ultrafilter.isAddMinimalIdempotentElem_map_iff_of_isTwoSidedIdeal_range
      (f := PNat.coeAddHom) PNat.coe_injective hI).mp hq
  · rintro ⟨p, hp, hpB⟩
    have hp_mem : p ∈ AddSemigroup.minimalIdeal (Ultrafilter ℕ) :=
      (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp).1
    obtain ⟨q, hq⟩ := Ultrafilter.addMinimalIdeal_subset_range_map_of_isTwoSidedIdeal
      (f := PNat.coeAddHom) hI hp_mem
    refine ⟨q, ?_, ?_⟩
    · exact (Ultrafilter.isAddMinimalIdempotentElem_map_iff_of_isTwoSidedIdeal_range
        (f := PNat.coeAddHom) PNat.coe_injective hI).mpr (hq ▸ hp)
    · change B ∈ q.map PNat.coeAddHom
      rwa [hq]

/-- A subset $A \subseteq \mathbb{N}_+$ is additively central in `ℕ+` if and only if its image
`PNat.val '' A` is additively central in `ℕ`. -/
theorem isAddCentralSet_pnat_iff {A : Set ℕ+} :
    IsAddCentralSet A ↔ IsAddCentralSet (PNat.val '' A) := by
  have h := isAddCentralSet_preimage_pnatVal_iff (B := PNat.val '' A)
  rwa [Set.preimage_image_eq A PNat.coe_injective] at h

end CentralProperties

/-! ### 3. Concrete Nontrivial Witnesses on `ℕ+` -/

section ConcreteWitnesses

open scoped PaperLib.UltrafilterSemigroup
open _root_.Set (IsAddSyndeticSet IsAddPiecewiseSyndeticSet isAddSyndeticSet_even_pnat
  isAddSyndeticSet_odd_pnat not_isAddPiecewiseSyndeticSet_singleton_pnat
  isAddThickSet_twoPowIntervalUnion_pnat)

/-- For every positive integer `k : ℕ+`, the set `{x : ℕ+ | (k : ℕ) ∣ (x : ℕ)}` of multiples of
`k` is additively central in `ℕ+`. -/
theorem isAddCentralSet_dvd_pnat (k : ℕ+) :
    IsAddCentralSet {x : ℕ+ | (k : ℕ) ∣ (x : ℕ)} := by
  have _ : NeZero (k : ℕ) := ⟨k.ne_zero⟩
  let _ : TopologicalSpace (ZMod (k : ℕ)) := ⊥
  have _ : DiscreteTopology (ZMod (k : ℕ)) := ⟨rfl⟩
  have _ : IsRightTopologicalSemigroup (Multiplicative (ZMod (k : ℕ))) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let f : ℕ+ →ₙ+ ZMod (k : ℕ) :=
    ⟨fun x ↦ ((x : ℕ) : ZMod (k : ℕ)), fun x y ↦ by rw [PNat.add_coe, Nat.cast_add]⟩
  have hf_tc : ∀ s : ℕ+,
      Multiplicative.ofAdd (f s) ∈ topologicalCentre (Multiplicative (ZMod (k : ℕ))) :=
    fun _ ↦ _root_.mem_topologicalCentre_iff.mpr continuous_of_discreteTopology
  obtain ⟨p, hp⟩ :=
    AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter ℕ+)
  have hext : Ultrafilter.extend f p + Ultrafilter.extend f p = Ultrafilter.extend f p := by
    rw [← Ultrafilter.extend_add_of_mem_topologicalCentre f hf_tc p p, hp.add_self]
  have hext0 : Ultrafilter.extend f p = 0 := add_left_cancel (hext.trans (add_zero _).symm)
  have hle : (↑(p.map f) : Filter (ZMod (k : ℕ))) ≤ pure 0 := by
    simpa [nhds_discrete] using ultrafilter_extend_eq_iff.mp hext0
  have hmem : {x : ℕ+ | (k : ℕ) ∣ (x : ℕ)} ∈ p := by
    have hpre : f ⁻¹' {(0 : ZMod (k : ℕ))} ∈ p := Filter.le_pure_iff.mp hle
    refine Filter.mem_of_superset hpre fun x hx ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hx
    exact (ZMod.natCast_eq_zero_iff (x : ℕ) (k : ℕ)).mp hx
  rw [isAddCentralSet_def]
  exact ⟨p, hp, hmem⟩

/-- The set of even positive integers is additively central in `ℕ+` and distinct from `Set.univ`.
-/
theorem isAddCentralSet_even_pnat :
    IsAddCentralSet {x : ℕ+ | Even (x : ℕ)} ∧ {x : ℕ+ | Even (x : ℕ)} ≠ Set.univ := by
  have heq : {x : ℕ+ | Even (x : ℕ)} = {x : ℕ+ | ((2 : ℕ+) : ℕ) ∣ (x : ℕ)} := by
    ext x; simp [even_iff_two_dvd]
  exact ⟨heq ▸ isAddCentralSet_dvd_pnat 2, isAddSyndeticSet_even_pnat.2⟩

/-- The set of odd positive integers is not additively central in `ℕ+`. -/
theorem not_isAddCentralSet_odd_pnat : ¬ IsAddCentralSet {x : ℕ+ | Odd (x : ℕ)} := by
  intro h
  obtain ⟨a, ha⟩ := h.exists_FS
  have h0 : Odd ((a.get 0 : ℕ+) : ℕ) := ha (a.get 0) (Hindman.FS.singleton a 0)
  have h1 : Odd ((a.get 1 : ℕ+) : ℕ) := ha (a.get 1) (Hindman.FS.singleton a 1)
  have h01 : Odd (((a.get 0 + a.get 1 : ℕ+) : ℕ)) :=
    ha (a.get 0 + a.get 1) (Hindman.FS.add_two a 0 1 Nat.zero_lt_one)
  rw [PNat.add_coe] at h01
  rcases h0 with ⟨m, hm⟩
  rcases h1 with ⟨n, hn⟩
  rcases h01 with ⟨r, hr⟩
  omega

/-- Separation witness: the set of odd positive integers is additively syndetic and additively
piecewise syndetic in `ℕ+`, yet not additively central. -/
theorem isAddPiecewiseSyndeticSet_odd_not_isAddCentralSet_pnat :
    IsAddSyndeticSet {x : ℕ+ | Odd (x : ℕ)} ∧
      IsAddPiecewiseSyndeticSet {x : ℕ+ | Odd (x : ℕ)} ∧
      ¬ IsAddCentralSet {x : ℕ+ | Odd (x : ℕ)} :=
  ⟨isAddSyndeticSet_odd_pnat.1, isAddSyndeticSet_odd_pnat.1.isAddPiecewiseSyndeticSet,
    not_isAddCentralSet_odd_pnat⟩

/-- No singleton `{a}` in `ℕ+` is additively central. -/
theorem not_isAddCentralSet_singleton_pnat (a : ℕ+) : ¬ IsAddCentralSet ({a} : Set ℕ+) :=
  fun h ↦ not_isAddPiecewiseSyndeticSet_singleton_pnat a h.isAddPiecewiseSyndeticSet

/-- The union of intervals $\bigcup_{n \in \mathbb{N}_+} [2^n, 2^n + n]$ in `ℕ+` is additively
central (being additively thick) and distinct from `Set.univ`. -/
theorem isAddCentralSet_twoPowIntervalUnion_pnat :
    IsAddCentralSet {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)} ∧
      {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)} ≠ Set.univ :=
  ⟨IsAddThickSet.isAddCentralSet isAddThickSet_twoPowIntervalUnion_pnat.1,
    isAddThickSet_twoPowIntervalUnion_pnat.2⟩

end ConcreteWitnesses

end PaperLib.Set
