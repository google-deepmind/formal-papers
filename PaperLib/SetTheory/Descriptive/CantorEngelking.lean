module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import PaperLib.Topology.Metrizable.HilbertCube
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.SetTheory.Descriptive.PrunedTree
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Baire.Perfect
import TauCeti.Topology.Perfect

/-!
# Cantor Sets, Brouwer's Characterization, and Engelking's Closed Surjection Theorem

This module develops three foundational theorems of classical descriptive set theory and general
topology over `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Isolated points of countable compact Hausdorff spaces and cardinality of $F_\sigma$ sets**:
   every nonempty countable compact subset of a Hausdorff space admits an isolated point (hence a
   point of continuity for every function on it); in any second-countable space, the family of
   $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) subsets has cardinality at most `𝔠`.
2. **Cantor sets and Brouwer's characterization (`Descriptive.IsCantorSet`)**:
   nonempty compact perfect totally disconnected subsets, homeomorphism invariance, uncountability,
   a discontinuity criterion, `[Nontrivial]` witnesses, and Brouwer's characterization that a
   subset of a metrizable space is a Cantor set if and only if it is homeomorphic to `ℕ → Bool`.
3. **Cantor surjections onto the Hilbert cube and Engelking's closed surjection theorem**:
   explicit continuous closed surjections from `ℕ → Bool` onto `[0, 1]` and
   `TopologicalSpace.HilbertCube`, yielding Engelking's theorem that every separable metrizable
   space is the image of a subspace of Baire space `ℕ → ℕ` under a closed continuous surjection.

## Main declarations

- `Descriptive.exists_isOpen_singleton_of_isCompact_countable`,
  `Descriptive.exists_continuousAt_domRestrict_of_isCompact_countable`,
  `Descriptive.card_isBoldfaceSigma0_two_le_continuum`,
  `Descriptive.exists_not_isBoldfaceSigma0_two_of_continuum_le_card`: isolated points of countable
  compact Hausdorff spaces and cardinality bounds for $F_\sigma$ sets.
- `Descriptive.IsCantorSet`, `Descriptive.isCantorSet_def`, `Descriptive.isCantorSet_iff`,
  `Descriptive.IsCantorSet.not_countable`, `Descriptive.isCantorSet_of_forall_not_continuousAt`,
  `Descriptive.IsCantorSet.image_homeomorph`, `Descriptive.IsCantorSet.preimage_homeomorph`,
  `Homeomorph.isCantorSet_image_iff`, `Homeomorph.isCantorSet_preimage_iff`,
  `Descriptive.isCantorSet_univ_cantorSpace`, `Descriptive.not_isCantorSet_singleton`,
  `Descriptive.not_isCantorSet_singleton_cantorSpace`,
  `Descriptive.IsCantorSet.nonempty_homeomorph_cantorSpace`,
  `Descriptive.isCantorSet_of_homeomorph_cantorSpace`,
  `Descriptive.isCantorSet_iff_nonempty_homeomorph_cantorSpace`: Cantor sets, Brouwer's
  characterization, and `[Nontrivial]` witnesses.
- `Descriptive.binaryUnitIntervalMap`, `Descriptive.continuous_binaryUnitIntervalMap`,
  `Descriptive.surjective_binaryUnitIntervalMap`, `Descriptive.cantorToHilbertCubeMap`,
  `Descriptive.continuous_cantorToHilbertCubeMap`,
  `Descriptive.surjective_cantorToHilbertCubeMap`,
  `Descriptive.isClosedMap_cantorToHilbertCubeMap`,
  `Descriptive.exists_closed_continuous_surjective_subspace_baireSpace`: continuous closed
  surjection from Cantor space onto the Hilbert cube and Engelking's closed continuous surjection
  theorem for separable metrizable spaces.

## References

* Olga Frolkina, *Most Cantor sets in $\mathbb R^N$ are in general position with respect to all
  projections*, arXiv:2104.10495 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Descriptive

open PaperLib.Descriptive

section CountableCompactAndFSigma

open Cardinal

universe u v

/-- Every nonempty countable compact subset `K` of a Hausdorff space `X` contains an isolated point
in its subspace topology. -/
theorem exists_isOpen_singleton_of_isCompact_countable {X : Type u} [TopologicalSpace X]
    [T2Space X] {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) (hcnt : K.Countable) :
    ∃ x : K, IsOpen ({x} : Set K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  by_contra hno
  push Not at hno
  have : PerfectSpace K := by
    refine perfectSpace_iff_forall_not_isolated.mpr fun x ↦ ?_
    rw [neBot_iff]
    exact fun h ↦ hno x ((isOpen_singleton_iff_punctured_nhds x).mpr h)
  have huniv_cnt : (Set.univ : Set K).Countable := by
    rw [countable_univ_iff]
    exact hcnt.to_subtype
  exact TauCeti.not_countable_of_mem_residual (X := K) Filter.univ_mem huniv_cnt

/-- Every function from a nonempty countable compact subset `K` of a Hausdorff space `X` into any
topological space `Y` has at least one point of continuity on `K`. -/
theorem exists_continuousAt_domRestrict_of_isCompact_countable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (hcnt : K.Countable) (f : X → Y) :
    ∃ x : K, ContinuousAt (K.domRestrict f) x := by
  obtain ⟨x, hx⟩ := exists_isOpen_singleton_of_isCompact_countable hK hne hcnt
  refine ⟨x, ?_⟩
  rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure x).mp hx]
  exact pure_le_nhds _

/-- In any second-countable topological space `X`, the collection of $\boldsymbol{\Sigma}^0_2$
($F_\sigma$) subsets has cardinality at most the continuum `𝔠`. -/
theorem card_isBoldfaceSigma0_two_le_continuum (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] :
    #{A : Set X | IsBoldfaceSigma0 2 A} ≤ 𝔠 := by
  let φ : (ℕ → {F : Set X | IsClosed F}) → {A : Set X | IsBoldfaceSigma0 2 A} :=
    fun F ↦ ⟨⋃ n : ℕ, (F n).val,
      isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨fun n ↦ (F n).val, fun n ↦ (F n).property, rfl⟩⟩
  have hφ : Surjective φ := by
    rintro ⟨A, hA⟩
    obtain ⟨F, hF, rfl⟩ := isBoldfaceSigma0_two_iff_exists_isClosed.mp hA
    exact ⟨fun n ↦ ⟨F n, hF n⟩, Subtype.ext rfl⟩
  have hle : #{F : Set X | IsClosed F} ≤ 𝔠 := card_isClosed_le_continuum X
  have hpow : #(ℕ → {F : Set X | IsClosed F}) ≤ 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    calc
      #{F : Set X | IsClosed F} ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hle
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  exact (Cardinal.mk_le_of_surjective hφ).trans hpow

/-- Every second-countable topological space `X` of cardinality at least `𝔠` contains a subset
outside $\boldsymbol{\Sigma}^0_2$ (not $F_\sigma$). -/
theorem exists_not_isBoldfaceSigma0_two_of_continuum_le_card {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] (hcard : 𝔠 ≤ #X) :
    ∃ A : Set X, ¬ IsBoldfaceSigma0 2 A := by
  by_contra hall
  push Not at hall
  have huniv : {A : Set X | IsBoldfaceSigma0 2 A} = Set.univ := eq_univ_of_forall hall
  have hset : #(Set X) ≤ 𝔠 := by
    have h := card_isBoldfaceSigma0_two_le_continuum X
    rwa [huniv, Cardinal.mk_univ] at h
  have hlt : 𝔠 < #(Set X) := by
    rw [Cardinal.mk_set]
    exact (Cardinal.cantor 𝔠).trans_le (Cardinal.power_le_power_left two_ne_zero hcard)
  exact not_lt_of_ge hset hlt

end CountableCompactAndFSigma

section CantorSets

universe u v

/-- A subset `C` of a topological space `X` is a **Cantor set** (`Descriptive.IsCantorSet C`) if
it is nonempty, compact, perfect, and totally disconnected. -/
def IsCantorSet {X : Type u} [TopologicalSpace X] (C : Set X) : Prop :=
  C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C

/-- Definitional unfolding of `Descriptive.IsCantorSet`. -/
lemma isCantorSet_def {X : Type u} [TopologicalSpace X] (C : Set X) :
    IsCantorSet C = (C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C) :=
  rfl

/-- Characterization of `Descriptive.IsCantorSet`. -/
@[grind =]
theorem isCantorSet_iff {X : Type u} [TopologicalSpace X] {C : Set X} :
    IsCantorSet C ↔ C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C :=
  Iff.rfl

/-- Every Cantor set is nonempty. -/
lemma IsCantorSet.nonempty {X : Type u} [TopologicalSpace X] {C : Set X} (hC : IsCantorSet C) :
    C.Nonempty :=
  hC.1

/-- Every Cantor set is compact. -/
lemma IsCantorSet.isCompact {X : Type u} [TopologicalSpace X] {C : Set X} (hC : IsCantorSet C) :
    IsCompact C :=
  hC.2.1

/-- Every Cantor set is perfect. -/
lemma IsCantorSet.perfect {X : Type u} [TopologicalSpace X] {C : Set X} (hC : IsCantorSet C) :
    Perfect C :=
  hC.2.2.1

/-- Every Cantor set is closed. -/
lemma IsCantorSet.isClosed {X : Type u} [TopologicalSpace X] {C : Set X} (hC : IsCantorSet C) :
    IsClosed C :=
  hC.perfect.isClosed

/-- Every Cantor set is preperfect (dense-in-itself). -/
lemma IsCantorSet.preperfect {X : Type u} [TopologicalSpace X] {C : Set X} (hC : IsCantorSet C) :
    Preperfect C :=
  hC.perfect.preperfect

/-- Every Cantor set is totally disconnected. -/
lemma IsCantorSet.isTotallyDisconnected {X : Type u} [TopologicalSpace X] {C : Set X}
    (hC : IsCantorSet C) : IsTotallyDisconnected C :=
  hC.2.2.2

/-- A subset `C` of a topological space is preperfect if and only if its subspace topology has no
isolated points. -/
private lemma preperfect_iff_perfectSpace_subtype {X : Type u} [TopologicalSpace X] {C : Set X} :
    Preperfect C ↔ PerfectSpace C := by
  rw [preperfect_iff_nhds, perfectSpace_iff_forall_not_isolated]
  refine ⟨fun hC ⟨x, hx⟩ ↦ neBot_iff.mpr fun hbot ↦ ?_, fun hC x hx U hU ↦ ?_⟩
  · obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp
      ((isOpen_singleton_iff_punctured_nhds (⟨x, hx⟩ : C)).mpr hbot)
    have hxU : x ∈ U := by
      have hmem : (⟨x, hx⟩ : C) ∈ ((↑) : C → X) ⁻¹' U := hUeq.symm ▸ (rfl : (⟨x, hx⟩ : C) = ⟨x, hx⟩)
      exact hmem
    obtain ⟨y, ⟨hyU, hyC⟩, hyx⟩ := hC x hx U (hU.mem_nhds hxU)
    have hmem : (⟨y, hyC⟩ : C) ∈ ({⟨x, hx⟩} : Set C) := hUeq ▸ hyU
    exact hyx (congrArg Subtype.val (mem_singleton_iff.mp hmem))
  · obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    have hnot_iso : ¬ IsOpen ({⟨x, hx⟩} : Set C) :=
      (isOpen_singleton_iff_punctured_nhds _).not.mpr (hC ⟨x, hx⟩).ne
    have hne : ((↑) : C → X) ⁻¹' V ≠ {⟨x, hx⟩} :=
      fun h ↦ hnot_iso (h ▸ hVopen.preimage continuous_subtypeVal)
    have hsub : ({⟨x, hx⟩} : Set C) ⊆ ((↑) : C → X) ⁻¹' V := singleton_subset_iff.mpr hxV
    obtain ⟨⟨y, hyC⟩, hyV, hyne⟩ := exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
    exact ⟨y, ⟨hVU hyV, hyC⟩, fun h ↦ hyne (Subtype.ext h)⟩

/-- Every Cantor set in a Hausdorff space is uncountable. -/
theorem IsCantorSet.not_countable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}
    (hC : IsCantorSet C) : ¬ C.Countable := fun hcnt ↦ by
  obtain ⟨x, hx⟩ := exists_isOpen_singleton_of_isCompact_countable hC.isCompact hC.nonempty hcnt
  exact (perfectSpace_iff_forall_not_isolated.mp
    (preperfect_iff_perfectSpace_subtype.mp hC.preperfect) x).ne
    ((isOpen_singleton_iff_punctured_nhds x).mp hx)

/-- If `C` is a nonempty compact subset of a totally disconnected Hausdorff space `X` admitting a
function `f : X → Y` whose restriction to `C` is nowhere continuous, then `C` is a Cantor set. -/
theorem isCantorSet_of_forall_not_continuousAt {X : Type u} {Y : Type v} [TopologicalSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] [TopologicalSpace Y] {C : Set X} (hne : C.Nonempty)
    (hK : IsCompact C) (hdisc : ∃ f : X → Y, ∀ x : C, ¬ ContinuousAt (C.domRestrict f) x) :
    IsCantorSet C := by
  refine ⟨hne, hK, ⟨hK.isClosed, preperfect_iff_perfectSpace_subtype.mpr ?_⟩,
    isTotallyDisconnected_of_totallyDisconnectedSpace C⟩
  obtain ⟨f, hf⟩ := hdisc
  refine perfectSpace_iff_forall_not_isolated.mpr fun x ↦ neBot_iff.mpr fun hbot ↦ hf x ?_
  rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure x).mp
    ((isOpen_singleton_iff_punctured_nhds x).mpr hbot)]
  exact pure_le_nhds _

/-- Pushing forward a Cantor set along a homeomorphism yields a Cantor set. -/
theorem IsCantorSet.image_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {C : Set X} (hC : IsCantorSet C) :
    IsCantorSet (e '' C) :=
  ⟨hC.nonempty.image e, hC.isCompact.image e.continuous, e.perfect_image.mpr hC.perfect,
    e.isEmbedding.isTotallyDisconnected_image.mpr hC.isTotallyDisconnected⟩

/-- Pulling back a Cantor set along a homeomorphism yields a Cantor set. -/
theorem IsCantorSet.preimage_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {C : Set Y} (hC : IsCantorSet C) :
    IsCantorSet (e ⁻¹' C) := by
  have heq : e ⁻¹' C = e.symm '' C := by
    ext x; exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [mem_preimage, ← hyx, e.apply_symm_apply]; exact hy⟩
  rw [heq]
  exact hC.image_homeomorph e.symm

/-- Image under a homeomorphism preserves `Descriptive.IsCantorSet` exactly. -/
@[simp, grind =]
theorem _root_.Homeomorph.isCantorSet_image_iff {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {C : Set X} :
    IsCantorSet (e '' C) ↔ IsCantorSet C :=
  ⟨fun h ↦ by simpa [Set.preimage_image_eq _ e.injective] using h.preimage_homeomorph e,
    fun h ↦ h.image_homeomorph e⟩

/-- Preimage under a homeomorphism preserves `Descriptive.IsCantorSet` exactly. -/
@[simp, grind =]
theorem _root_.Homeomorph.isCantorSet_preimage_iff {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {C : Set Y} :
    IsCantorSet (e ⁻¹' C) ↔ IsCantorSet C :=
  ⟨fun h ↦ by simpa [Set.image_preimage_eq _ e.surjective] using h.image_homeomorph e,
    fun h ↦ h.preimage_homeomorph e⟩

/-- Positive `[Nontrivial]` witness: the whole Cantor space `ℕ → Bool` is a Cantor set. -/
theorem isCantorSet_univ_cantorSpace : IsCantorSet (univ : Set (ℕ → Bool)) :=
  ⟨univ_nonempty, isCompact_univ, PerfectSpace.univ_perfect (ℕ → Bool),
    isTotallyDisconnected_of_totallyDisconnectedSpace univ⟩

/-- Negative `[Nontrivial]` witness: a singleton `{x}` in any topological space is not a Cantor set.
-/
theorem not_isCantorSet_singleton {X : Type u} [TopologicalSpace X] (x : X) :
    ¬ IsCantorSet ({x} : Set X) := fun hC ↦ by
  obtain ⟨y, ⟨-, hy⟩, hyx⟩ := preperfect_iff_nhds.mp hC.preperfect x rfl univ univ_mem
  exact hyx (mem_singleton_iff.mp hy)

/-- Negative witness on a nontrivial Cantor space: `{fun _ ↦ false}` is not a Cantor set. -/
theorem not_isCantorSet_singleton_cantorSpace :
    ¬ IsCantorSet ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) :=
  not_isCantorSet_singleton _

/-- Converse direction of Brouwer's theorem: any subset `C` of a Hausdorff space `X` that is
homeomorphic to Cantor space `ℕ → Bool` is a Cantor set. -/
theorem isCantorSet_of_homeomorph_cantorSpace {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} (h : Nonempty (C ≃ₜ (ℕ → Bool))) : IsCantorSet C := by
  obtain ⟨e⟩ := h
  have hne : C.Nonempty := nonempty_coe_sort.mp ⟨e.symm (fun _ ↦ false)⟩
  have hK : IsCompact C := isCompact_iff_compactSpace.mpr e.symm.compactSpace
  have hP : PerfectSpace C := perfectSpace_iff_forall_not_isolated.mpr fun x ↦ neBot_iff.mpr
    fun hbot ↦ (perfectSpace_iff_forall_not_isolated.mp
      (inferInstance : PerfectSpace (ℕ → Bool)) (e x)).ne
      ((isOpen_singleton_iff_punctured_nhds (e x)).mp
        (by simpa using e.isOpen_image.mpr ((isOpen_singleton_iff_punctured_nhds x).mpr hbot)))
  exact ⟨hne, hK, ⟨hK.isClosed, preperfect_iff_perfectSpace_subtype.mpr hP⟩,
    totallyDisconnectedSpace_subtype_iff.mp e.symm.totallyDisconnectedSpace⟩

end CantorSets

section BrouwerCharacterization

open Metric

universe u

/-- A nonempty compact totally disconnected metric space with no isolated points can partition any
nonempty clopen subset `U` into a nonempty finite list of at least two pairwise disjoint nonempty
clopen subsets, each of diameter strictly less than `ε`. -/
private lemma exists_clopen_partition_lt {K : Type u} [MetricSpace K] [CompactSpace K]
    [PerfectSpace K] [TotallyDisconnectedSpace K] {U : Set K} (hU_clopen : IsClopen U)
    (hU_ne : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (Set K), 2 ≤ L.length ∧ (∀ V ∈ L, IsClopen V ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ y ∈ V, dist x y < ε) ∧ L.Pairwise Disjoint ∧ ⋃ V ∈ L, V = U := by
  classical
  have hbasis : IsTopologicalBasis {s : Set K | IsClopen s} :=
    zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mp inferInstance
  have hpoint : ∀ x : U, ∃ W : Set K, IsClopen W ∧ x.val ∈ W ∧ W ⊆ U ∧ W ⊆ ball x.val (ε / 2) := by
    intro x
    have hx_mem : x.val ∈ U ∩ ball x.val (ε / 2) := ⟨x.property, mem_ball_self (half_pos hε)⟩
    obtain ⟨W, hWclopen, hxW, hWsub⟩ := hbasis.exists_subset_of_mem_open hx_mem
      (hU_clopen.isOpen.inter isOpen_ball)
    exact ⟨W, hWclopen, hxW, hWsub.trans inter_subset_left, hWsub.trans inter_subset_right⟩
  choose W hW_clopen hxW hW_sub hW_ball using hpoint
  obtain ⟨t, ht⟩ := hU_clopen.isClosed.isCompact.elim_finite_subcover W
    (fun x ↦ (hW_clopen x).isOpen) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  let raw : List (Set K) := t.toList.map W
  have hraw_clopen : ∀ V ∈ raw, IsClopen V := by
    rintro V hV; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hV; exact hW_clopen x
  have hraw_diam : ∀ V ∈ raw, ∀ a ∈ V, ∀ b ∈ V, dist a b < ε := by
    rintro V hV a ha b hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hV
    have hax : dist a x.val < ε / 2 := mem_ball.mp (hW_ball x ha)
    have hbx : dist b x.val < ε / 2 := mem_ball.mp (hW_ball x hb)
    linarith [dist_triangle a x.val b, dist_comm x.val b]
  have hraw_union : ⋃ V ∈ raw, V = U := by
    refine Subset.antisymm (iUnion₂_subset fun V hV ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hV; exact hW_sub y
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion₂.mpr ⟨W y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, hxy⟩
  have hdisj_build : ∀ (M : List (Set K)), (∀ V ∈ M, IsClopen V) →
      (∀ V ∈ M, ∀ a ∈ V, ∀ b ∈ V, dist a b < ε) →
      ∃ N : List (Set K), (∀ V ∈ N, IsClopen V ∧ V.Nonempty ∧
        ∀ a ∈ V, ∀ b ∈ V, dist a b < ε) ∧ N.Pairwise Disjoint ∧
        (⋃ V ∈ N, V) = ⋃ V ∈ M, V := by
    intro M
    induction M with
    | nil => intro _ _; exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
    | cons A Ms ih =>
      intro hcl hdm
      obtain ⟨N, hNprop, hNdisj, hNunion⟩ := ih (fun V hV ↦ hcl V (List.mem_cons_of_mem A hV))
        (fun V hV ↦ hdm V (List.mem_cons_of_mem A hV))
      let B : Set K := A \ ⋃ V ∈ N, V
      have hNunion_clopen : IsClopen (⋃ V ∈ N, V) :=
        ⟨(N.finite_toSet.isClosed_biUnion fun V hV ↦ (hNprop V hV).1.isClosed),
          isOpen_iUnion fun V ↦ isOpen_iUnion fun hV ↦ (hNprop V hV).1.isOpen⟩
      have hunion_eq : B ∪ (⋃ V ∈ N, V) = ⋃ V ∈ (A :: Ms), V := by
        ext x
        have hNx : (x ∈ ⋃ V ∈ N, V) ↔ x ∈ ⋃ V ∈ Ms, V := by rw [hNunion]
        simp only [B, mem_union, Set.mem_sdiff]
        refine ⟨by rintro (⟨hxA, -⟩ | hxN)
                   · exact mem_iUnion₂.mpr ⟨A, List.mem_cons_self, hxA⟩
                   · obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (hNx.mp hxN)
                     exact mem_iUnion₂.mpr ⟨V, List.mem_cons_of_mem A hV, hxV⟩, fun hx ↦ ?_⟩
        obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hx
        rcases List.mem_cons.mp hV with rfl | hV
        · exact (em (x ∈ ⋃ W ∈ N, W)).elim Or.inr fun hxN ↦ Or.inl ⟨hxV, hxN⟩
        · exact Or.inr (hNx.mpr (mem_iUnion₂.mpr ⟨V, hV, hxV⟩))
      by_cases hBne : B.Nonempty
      · refine ⟨B :: N, fun V hV ↦ (List.mem_cons.mp hV).elim
          (fun h ↦ h ▸ ⟨(hcl A List.mem_cons_self).diff hNunion_clopen, hBne,
            fun a ha b hb ↦ hdm A List.mem_cons_self a ha.1 b hb.1⟩) (hNprop V),
          List.pairwise_cons.mpr ⟨fun V hV ↦ disjoint_left.mpr fun x hxB hxV ↦
            hxB.2 (mem_iUnion₂.mpr ⟨V, hV, hxV⟩), hNdisj⟩, ?_⟩
        rw [← hunion_eq]
        ext x
        simp only [mem_union, mem_iUnion, List.mem_cons, exists_prop]
        exact ⟨fun ⟨V, hV, hxV⟩ ↦ hV.elim (fun h ↦ Or.inl (h ▸ hxV)) (fun h ↦ Or.inr ⟨V, h, hxV⟩),
          fun h ↦ h.elim (fun hxB ↦ ⟨B, Or.inl rfl, hxB⟩) fun ⟨V, hV, hxV⟩ ↦ ⟨V, Or.inr hV, hxV⟩⟩
      · rw [not_nonempty_iff_eq_empty] at hBne
        exact ⟨N, hNprop, hNdisj, by rw [← hunion_eq, hBne, empty_union]⟩
  obtain ⟨N, hNprop, hNdisj, hNunion⟩ := hdisj_build raw hraw_clopen hraw_diam
  rw [hraw_union] at hNunion
  cases N with
  | nil =>
    exfalso; rcases hU_ne with ⟨x, hx⟩; rw [← hNunion] at hx; simp at hx
  | cons A Ns =>
    cases Ns with
    | nil =>
      have hA_eq : A = U := by rw [← hNunion]; ext x; simp
      have hA_prop := hNprop A List.mem_cons_self
      obtain ⟨x, hxA⟩ := hA_prop.2.1
      obtain ⟨y, ⟨hyA, -⟩, hyx⟩ := preperfect_iff_nhds.mp PerfectSpace.univ_preperfect x trivial A
        (hA_prop.1.isOpen.mem_nhds hxA)
      have : TotallySeparatedSpace K :=
        (totallyDisconnectedSpace_iff_totallySeparatedSpace (X := K)).mp inferInstance
      obtain ⟨S, hS_clopen, hxS, hySc⟩ := exists_isClopen_of_totally_separated hyx.symm
      refine ⟨[A ∩ S, A ∩ Sᶜ], by simp, ?_, ?_, ?_⟩
      · intro V hV
        rcases List.mem_cons.mp hV with rfl | hV
        · exact ⟨hA_prop.1.inter hS_clopen, ⟨x, hxA, hxS⟩,
            fun a ha b hb ↦ hA_prop.2.2 a ha.1 b hb.1⟩
        · rw [List.mem_singleton.mp hV]
          exact ⟨hA_prop.1.inter hS_clopen.compl, ⟨y, hyA, hySc⟩,
            fun a ha b hb ↦ hA_prop.2.2 a ha.1 b hb.1⟩
      · refine List.pairwise_cons.mpr ⟨fun V hV ↦ ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton.mp hV]
        exact disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₂.2 hz₁.2
      · rw [← hA_eq]
        ext z
        simp only [mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
        exact ⟨fun ⟨V, hV, hz⟩ ↦ hV.elim (fun h ↦ (h ▸ hz).1) (fun h ↦ (h ▸ hz).1),
          fun hzA ↦ (em (z ∈ S)).elim (fun hzS ↦ ⟨A ∩ S, Or.inl rfl, hzA, hzS⟩)
            fun hzSc ↦ ⟨A ∩ Sᶜ, Or.inr rfl, hzA, hzSc⟩⟩
    | cons B Rest =>
      exact ⟨A :: B :: Rest, by simp, hNprop, hNdisj, hNunion⟩

/-- Recursive state for Brouwer's binary Cantor scheme on a compact perfect totally disconnected
metric space `K`: a stage counter `stage : ℕ` together with a nonempty list `pieces` of pairwise
disjoint nonempty clopen subsets of `K`, where at stage `k > 0` every piece has diameter `< 1 / k`.
-/
private structure BrouwerState (K : Type u) [MetricSpace K] where
  stage : ℕ
  pieces : List (Set K)
  pieces_ne : pieces ≠ []
  pieces_clopen : ∀ V ∈ pieces, IsClopen V
  pieces_nonempty : ∀ V ∈ pieces, V.Nonempty
  pieces_disjoint : pieces.Pairwise Disjoint
  pieces_small : 0 < stage → ∀ V ∈ pieces, ∀ x ∈ V, ∀ y ∈ V, dist x y < (stage : ℝ)⁻¹

/-- Union of the clopen pieces of a `BrouwerState`. -/
private def BrouwerState.carrier {K : Type u} [MetricSpace K] (st : BrouwerState K) : Set K :=
  ⋃ V ∈ st.pieces, V

private lemma BrouwerState.isClopen_carrier {K : Type u} [MetricSpace K] (st : BrouwerState K) :
    IsClopen st.carrier := by
  have hfin : ({V : Set K | V ∈ st.pieces}).Finite := st.pieces.finite_toSet
  refine ⟨?_, isOpen_iUnion fun V ↦ isOpen_iUnion fun hV ↦ (st.pieces_clopen V hV).isOpen⟩
  have hcl_set : IsClosed (⋃ V ∈ ({V : Set K | V ∈ st.pieces}), V) :=
    hfin.isClosed_biUnion fun V hV ↦ (st.pieces_clopen V hV).isClosed
  exact hcl_set

private lemma BrouwerState.nonempty_carrier {K : Type u} [MetricSpace K] (st : BrouwerState K) :
    st.carrier.Nonempty := by
  cases h : st.pieces with
  | nil => exact False.elim (st.pieces_ne h)
  | cons A As =>
    have hA : A ∈ st.pieces := h ▸ List.mem_cons_self
    obtain ⟨x, hx⟩ := st.pieces_nonempty A hA
    exact ⟨x, mem_iUnion₂.mpr ⟨A, hA, hx⟩⟩

/-- Every `BrouwerState K` splits into two disjoint child states partitioning its carrier such that
either `stage` increments by `1` (when `pieces.length = 1`) or `stage` stays fixed and
`pieces.length` strictly decreases (when `pieces.length ≥ 2`). -/
private lemma BrouwerState.exists_split {K : Type u} [MetricSpace K] [CompactSpace K]
    [PerfectSpace K] [TotallyDisconnectedSpace K] (st : BrouwerState K) :
    ∃ s0 s1 : BrouwerState K,
      s0.carrier ∪ s1.carrier = st.carrier ∧
      Disjoint s0.carrier s1.carrier ∧
      (st.pieces.length = 1 → s0.stage = st.stage + 1 ∧ s1.stage = st.stage + 1) ∧
      (1 < st.pieces.length →
        s0.stage = st.stage ∧ s1.stage = st.stage ∧
        s0.pieces.length < st.pieces.length ∧ s1.pieces.length < st.pieces.length) := by
  have mkSplit : ∀ (k : ℕ) (P Q : Set K) (Rest : List (Set K)),
      (∀ V ∈ P :: Q :: Rest, IsClopen V) →
      (∀ V ∈ P :: Q :: Rest, V.Nonempty) →
      (P :: Q :: Rest).Pairwise Disjoint →
      (0 < k → ∀ V ∈ P :: Q :: Rest, ∀ x ∈ V, ∀ y ∈ V, dist x y < (k : ℝ)⁻¹) →
      ∃ s0 s1 : BrouwerState K,
        s0.stage = k ∧ s1.stage = k ∧
        s0.pieces = [P] ∧ s1.pieces = Q :: Rest ∧
        s0.carrier ∪ s1.carrier = (⋃ V ∈ P :: Q :: Rest, V) ∧
        Disjoint s0.carrier s1.carrier := by
    intro k P Q Rest hcl hne hdisj hsm
    let s0 : BrouwerState K :=
      { stage := k, pieces := [P], pieces_ne := List.cons_ne_nil _ _
        pieces_clopen := fun V hV ↦ List.mem_singleton.mp hV ▸ hcl P List.mem_cons_self
        pieces_nonempty := fun V hV ↦ List.mem_singleton.mp hV ▸ hne P List.mem_cons_self
        pieces_disjoint := List.pairwise_singleton _ _
        pieces_small := fun hpos V hV x hx y hy ↦ by
          rw [List.mem_singleton.mp hV] at hx hy
          exact hsm hpos P List.mem_cons_self x hx y hy }
    let s1 : BrouwerState K :=
      { stage := k, pieces := Q :: Rest, pieces_ne := List.cons_ne_nil _ _
        pieces_clopen := fun V hV ↦ hcl V (List.mem_cons_of_mem P hV)
        pieces_nonempty := fun V hV ↦ hne V (List.mem_cons_of_mem P hV)
        pieces_disjoint := (List.pairwise_cons.mp hdisj).2
        pieces_small := fun hpos V hV x hx y hy ↦
          hsm hpos V (List.mem_cons_of_mem P hV) x hx y hy }
    refine ⟨s0, s1, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · ext x
      simp only [BrouwerState.carrier, s0, s1, mem_union, mem_iUnion, List.mem_cons,
        List.not_mem_nil, or_false, exists_prop]
      exact ⟨by rintro (⟨V, rfl, hx⟩ | ⟨V, rfl | hV, hx⟩)
                · exact ⟨V, Or.inl rfl, hx⟩
                · exact ⟨V, Or.inr (Or.inl rfl), hx⟩
                · exact ⟨V, Or.inr (Or.inr hV), hx⟩,
        by rintro ⟨V, rfl | rfl | hV, hx⟩
           · exact Or.inl ⟨V, rfl, hx⟩
           · exact Or.inr ⟨V, Or.inl rfl, hx⟩
           · exact Or.inr ⟨V, Or.inr hV, hx⟩⟩
    · refine disjoint_left.mpr fun x hx0 hx1 ↦ ?_
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hx0
      obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp hx1
      rw [List.mem_singleton.mp hV] at hxV
      exact disjoint_left.mp ((List.pairwise_cons.mp hdisj).1 W hW) hxV hxW
  cases hp : st.pieces with
  | nil => exact False.elim (st.pieces_ne hp)
  | cons A As =>
    cases As with
    | nil =>
      have hA_mem : A ∈ st.pieces := hp ▸ List.mem_cons_self
      obtain ⟨L, hLlen, hLprop, hLdisj, hLunion⟩ := exists_clopen_partition_lt
        (st.pieces_clopen A hA_mem) (st.pieces_nonempty A hA_mem)
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos st.stage)))
      cases L with
      | nil => simp at hLlen
      | cons P Ps =>
        cases Ps with
        | nil => simp at hLlen
        | cons Q Rest =>
          obtain ⟨s0, s1, hs0, hs1, -, -, hunion, hdisj⟩ := mkSplit (st.stage + 1) P Q Rest
            (fun V hV ↦ (hLprop V hV).1) (fun V hV ↦ (hLprop V hV).2.1) hLdisj
            (fun _ V hV x hx y hy ↦ (hLprop V hV).2.2 x hx y hy)
          refine ⟨s0, s1, ?_, hdisj, fun _ ↦ ⟨hs0, hs1⟩, fun hgt ↦ by simp at hgt⟩
          rw [hunion, hLunion, BrouwerState.carrier, hp]
          ext x
          simp
    | cons B Rest =>
      obtain ⟨s0, s1, hs0, hs1, hp0, hp1, hunion, hdisj⟩ := mkSplit st.stage A B Rest
        (fun V hV ↦ st.pieces_clopen V (hp ▸ hV)) (fun V hV ↦ st.pieces_nonempty V (hp ▸ hV))
        (hp ▸ st.pieces_disjoint) (fun hpos V hV ↦ st.pieces_small hpos V (hp ▸ hV))
      refine ⟨s0, s1, by rw [hunion, BrouwerState.carrier, hp], hdisj,
        fun h1 ↦ by simp at h1, fun _ ↦ ⟨hs0, hs1, by simp [hp0], by simp [hp1]⟩⟩

/-- Chosen binary children of a `BrouwerState K`. -/
private noncomputable def BrouwerState.child {K : Type u} [MetricSpace K] [CompactSpace K]
    [PerfectSpace K] [TotallyDisconnectedSpace K] (st : BrouwerState K) (b : Bool) :
    BrouwerState K :=
  cond b st.exists_split.choose_spec.choose st.exists_split.choose

private lemma BrouwerState.child_union {K : Type u} [MetricSpace K] [CompactSpace K]
    [PerfectSpace K] [TotallyDisconnectedSpace K] (st : BrouwerState K) :
    (st.child false).carrier ∪ (st.child true).carrier = st.carrier :=
  st.exists_split.choose_spec.choose_spec.1

private lemma BrouwerState.child_disjoint {K : Type u} [MetricSpace K] [CompactSpace K]
    [PerfectSpace K] [TotallyDisconnectedSpace K] (st : BrouwerState K) :
    Disjoint (st.child false).carrier (st.child true).carrier :=
  st.exists_split.choose_spec.choose_spec.2.1

private lemma BrouwerState.child_stage_of_len_one {K : Type u} [MetricSpace K] [CompactSpace K]
    [PerfectSpace K] [TotallyDisconnectedSpace K] (st : BrouwerState K)
    (h1 : st.pieces.length = 1) (b : Bool) : (st.child b).stage = st.stage + 1 := by
  have h := st.exists_split.choose_spec.choose_spec.2.2.1 h1
  cases b
  · exact h.1
  · exact h.2

private lemma BrouwerState.child_progress_of_len_gt_one {K : Type u} [MetricSpace K]
    [CompactSpace K] [PerfectSpace K] [TotallyDisconnectedSpace K] (st : BrouwerState K)
    (hgt : 1 < st.pieces.length) (b : Bool) :
    (st.child b).stage = st.stage ∧ (st.child b).pieces.length < st.pieces.length := by
  have h := st.exists_split.choose_spec.choose_spec.2.2.2 hgt
  cases b
  · exact ⟨h.1, h.2.2.1⟩
  · exact ⟨h.2.1, h.2.2.2⟩

/-- When a state has `pieces.length = 1` and `0 < stage`, its carrier has diameter `< stage⁻¹`. -/
private lemma BrouwerState.carrier_diam_lt {K : Type u} [MetricSpace K] (st : BrouwerState K)
    (hpos : 0 < st.stage) (hlen : st.pieces.length = 1) {x y : K}
    (hx : x ∈ st.carrier) (hy : y ∈ st.carrier) : dist x y < (st.stage : ℝ)⁻¹ := by
  cases hp : st.pieces with
  | nil => simp [hp] at hlen
  | cons A As =>
    have hAs : As = [] := List.length_eq_zero_iff.mp (by rw [hp] at hlen; simpa using hlen)
    subst hAs
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hx
    obtain ⟨W, hW, hyW⟩ := mem_iUnion₂.mp hy
    rw [hp, List.mem_singleton] at hV hW
    rw [hV] at hxV
    rw [hW] at hyW
    exact st.pieces_small hpos A (hp ▸ List.mem_cons_self) x hxV y hyW

/-- Initial root state `univ` for Brouwer's binary Cantor scheme. -/
private def brouwerRoot {K : Type u} [MetricSpace K] [Nonempty K] : BrouwerState K where
  stage := 0
  pieces := [univ]
  pieces_ne := List.cons_ne_nil _ _
  pieces_clopen := fun V hV ↦ by rw [List.mem_singleton.mp hV]; exact isClopen_univ
  pieces_nonempty := fun V hV ↦ by rw [List.mem_singleton.mp hV]; exact univ_nonempty
  pieces_disjoint := List.pairwise_singleton _ _
  pieces_small := fun h ↦ False.elim (lt_irrefl 0 h)

/-- Recursive binary scheme `brouwerScheme : List Bool → BrouwerState K` defined by `List.foldl`
from `brouwerRoot`. -/
private noncomputable def brouwerScheme {K : Type u} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [PerfectSpace K] [TotallyDisconnectedSpace K] (s : List Bool) : BrouwerState K :=
  s.foldl BrouwerState.child brouwerRoot

private lemma brouwerScheme_nil_carrier {K : Type u} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [PerfectSpace K] [TotallyDisconnectedSpace K] :
    (brouwerScheme ([] : List Bool) : BrouwerState K).carrier = univ := by
  simp [brouwerScheme, brouwerRoot, BrouwerState.carrier]

private lemma brouwerScheme_append_singleton {K : Type u} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [PerfectSpace K] [TotallyDisconnectedSpace K] (s : List Bool) (b : Bool) :
    (brouwerScheme (s ++ [b]) : BrouwerState K) = (brouwerScheme s).child b := by
  simp [brouwerScheme, List.foldl_append]

private lemma brouwerScheme_antitone {K : Type u} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [PerfectSpace K] [TotallyDisconnectedSpace K] (α : ℕ → Bool) :
    Antitone (fun n ↦ (brouwerScheme (seqPrefix α n) : BrouwerState K).carrier) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [seqPrefix_succ, brouwerScheme_append_singleton,
    ← (brouwerScheme (seqPrefix α n) : BrouwerState K).child_union]
  cases α n
  · exact subset_union_left
  · exact subset_union_right

/-- Along any infinite branch `α : ℕ → Bool`, for every `k : ℕ`, there is a depth `n` at which
`brouwerScheme (seqPrefix α n)` has stage `≥ k + 1` and a single piece (`pieces.length = 1`). -/
private lemma exists_single_piece_stage_ge {K : Type u} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [PerfectSpace K] [TotallyDisconnectedSpace K] (α : ℕ → Bool) :
    ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ (brouwerScheme (seqPrefix α n) : BrouwerState K).stage ∧
      (brouwerScheme (seqPrefix α n) : BrouwerState K).pieces.length = 1 := by
  have hlen_pos : ∀ m : ℕ, 1 ≤ (brouwerScheme (seqPrefix α m) : BrouwerState K).pieces.length :=
    fun m ↦ Nat.one_le_iff_ne_zero.mpr (List.length_pos_of_ne_nil
      (brouwerScheme (seqPrefix α m) : BrouwerState K).pieces_ne).ne'
  have hstep_single : ∀ m : ℕ, ∃ n ≥ m,
      (brouwerScheme (seqPrefix α n) : BrouwerState K).stage =
        (brouwerScheme (seqPrefix α m) : BrouwerState K).stage ∧
      (brouwerScheme (seqPrefix α n) : BrouwerState K).pieces.length = 1 := by
    suffices haux : ∀ d m : ℕ,
        (brouwerScheme (seqPrefix α m) : BrouwerState K).pieces.length ≤ d + 1 →
        ∃ n ≥ m,
          (brouwerScheme (seqPrefix α n) : BrouwerState K).stage =
            (brouwerScheme (seqPrefix α m) : BrouwerState K).stage ∧
          (brouwerScheme (seqPrefix α n) : BrouwerState K).pieces.length = 1 by
      intro m
      have := hlen_pos m
      exact haux ((brouwerScheme (seqPrefix α m) : BrouwerState K).pieces.length - 1) m (by omega)
    intro d
    induction d with
    | zero => intro m hm; have := hlen_pos m; exact ⟨m, le_rfl, rfl, by omega⟩
    | succ d ih =>
      intro m hm
      by_cases hlen : (brouwerScheme (seqPrefix α m) : BrouwerState K).pieces.length = 1
      · exact ⟨m, le_rfl, rfl, hlen⟩
      · have := hlen_pos m
        have hprog := (brouwerScheme (seqPrefix α m) : BrouwerState K).child_progress_of_len_gt_one
          (by omega) (α m)
        rw [← brouwerScheme_append_singleton, ← seqPrefix_succ] at hprog
        obtain ⟨n, hnm, hst, hlen_n⟩ := ih (m + 1) (by omega)
        exact ⟨n, le_trans (Nat.le_succ m) hnm, hst.trans hprog.1, hlen_n⟩
  have hinc : ∀ m : ℕ, (brouwerScheme (seqPrefix α m) : BrouwerState K).pieces.length = 1 →
      ∃ n : ℕ, (brouwerScheme (seqPrefix α n) : BrouwerState K).stage =
        (brouwerScheme (seqPrefix α m) : BrouwerState K).stage + 1 ∧
      (brouwerScheme (seqPrefix α n) : BrouwerState K).pieces.length = 1 := by
    intro m hm
    have hsucc : (brouwerScheme (seqPrefix α (m + 1)) : BrouwerState K).stage =
        (brouwerScheme (seqPrefix α m) : BrouwerState K).stage + 1 := by
      rw [seqPrefix_succ, brouwerScheme_append_singleton]
      exact (brouwerScheme (seqPrefix α m) : BrouwerState K).child_stage_of_len_one hm (α m)
    obtain ⟨n, -, hst, hlen⟩ := hstep_single (m + 1)
    exact ⟨n, hst.trans hsucc, hlen⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨m, -, -, hm_len⟩ := hstep_single 0
    obtain ⟨n, hst, hlen⟩ := hinc m hm_len
    exact ⟨n, by omega, hlen⟩
  | succ k ih =>
    obtain ⟨m, hm_st, hm_len⟩ := ih
    obtain ⟨n, hst, hlen⟩ := hinc m hm_len
    exact ⟨n, by omega, hlen⟩

/-- Core Brouwer homeomorphism for a nonempty compact perfect totally disconnected metric space
`K`. -/
private theorem nonempty_homeomorph_cantorSpace_of_metric {K : Type u} [MetricSpace K]
    [CompactSpace K] [Nonempty K] [PerfectSpace K] [TotallyDisconnectedSpace K] :
    Nonempty (K ≃ₜ (ℕ → Bool)) := by
  have hdiam_eps : ∀ (α : ℕ → Bool) {ε : ℝ}, 0 < ε → ∃ n : ℕ,
      ∀ x ∈ (brouwerScheme (seqPrefix α n) : BrouwerState K).carrier,
      ∀ y ∈ (brouwerScheme (seqPrefix α n) : BrouwerState K).carrier, dist x y < ε := by
    intro α ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn_stage, hn_len⟩ := exists_single_piece_stage_ge (K := K) α k
    refine ⟨n, fun x hx y hy ↦ ?_⟩
    have hlt := (brouwerScheme (seqPrefix α n) : BrouwerState K).carrier_diam_lt
      (by omega) hn_len hx hy
    have hle_inv : ((brouwerScheme (seqPrefix α n) : BrouwerState K).stage : ℝ)⁻¹ ≤
        1 / ((k : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hn_stage)
    linarith
  have hex_unique : ∀ α : ℕ → Bool,
      ∃! x : K, x ∈ ⋂ n : ℕ, (brouwerScheme (seqPrefix α n) : BrouwerState K).carrier := by
    intro α
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (brouwerScheme (seqPrefix α n) : BrouwerState K).carrier)
      (fun n ↦ brouwerScheme_antitone α (Nat.le_succ n))
      (fun n ↦ (brouwerScheme (seqPrefix α n) : BrouwerState K).nonempty_carrier)
      (brouwerScheme (seqPrefix α 0) : BrouwerState K).isClopen_carrier.isClosed.isCompact
      (fun n ↦ (brouwerScheme (seqPrefix α n) : BrouwerState K).isClopen_carrier.isClosed)
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := hdiam_eps α (dist_pos.mpr hne)
    exact lt_irrefl _ (hn y (mem_iInter.mp hy n) x (mem_iInter.mp hx n))
  let φ : (ℕ → Bool) → K := fun α ↦ (hex_unique α).choose
  have hφ_mem : ∀ α n, φ α ∈ (brouwerScheme (seqPrefix α n) : BrouwerState K).carrier :=
    fun α n ↦ mem_iInter.mp (hex_unique α).choose_spec.1 n
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro α
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := hdiam_eps α hε
    filter_upwards [(PiNat.isOpen_wordCylinder _).mem_nhds (self_mem_wordCylinder_seqPrefix α n)]
      with β hβ
    have hpref : seqPrefix β n = seqPrefix α n := by
      simpa only [length_seqPrefix] using mem_wordCylinder_iff_seqPrefix_eq.mp hβ
    exact hn (φ β) (hpref ▸ hφ_mem β n) (φ α) (hφ_mem α n)
  have hφ_inj : Injective φ := by
    intro α β hαβ
    by_contra hne
    have hex_diff : ∃ n : ℕ, α n ≠ β n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    classical
    let n := Nat.find hex_diff
    have hdiff : α n ≠ β n := Nat.find_spec hex_diff
    have hagree : seqPrefix α n = seqPrefix β n := by
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      rw [getElem_seqPrefix, getElem_seqPrefix]
      have hilt : i < n := by simpa using hi₁
      by_contra h
      exact Nat.find_min hex_diff hilt h
    let stn : BrouwerState K := brouwerScheme (seqPrefix α n)
    have hα_next : φ α ∈ (stn.child (α n)).carrier := by
      rw [← brouwerScheme_append_singleton, ← seqPrefix_succ]; exact hφ_mem α (n + 1)
    have hβ_next : φ α ∈ (stn.child (β n)).carrier := by
      rw [← brouwerScheme_append_singleton, hαβ, hagree, ← seqPrefix_succ]; exact hφ_mem β (n + 1)
    have hdisj := stn.child_disjoint
    cases hαn : α n <;> cases hβn : β n
    · exact hdiff (hαn.trans hβn.symm)
    · exact disjoint_left.mp hdisj (hαn ▸ hα_next) (hβn ▸ hβ_next)
    · exact disjoint_left.mp hdisj (hβn ▸ hβ_next) (hαn ▸ hα_next)
    · exact hdiff (hαn.trans hβn.symm)
  have hφ_surj : Surjective φ := by
    intro x
    classical
    let nextBit : List Bool → Bool :=
      fun s ↦ decide (x ∉ ((brouwerScheme s : BrouwerState K).child false).carrier)
    let step : ℕ → List Bool := Nat.rec [] fun _ s ↦ s ++ [nextBit s]
    have hstep_mem : ∀ n, x ∈ (brouwerScheme (step n) : BrouwerState K).carrier := by
      intro n
      induction n with
      | zero =>
        change x ∈ (brouwerScheme ([] : List Bool) : BrouwerState K).carrier
        rw [brouwerScheme_nil_carrier]; trivial
      | succ n ih =>
        change x ∈ (brouwerScheme (step n ++ [nextBit (step n)]) : BrouwerState K).carrier
        rw [brouwerScheme_append_singleton]
        by_cases h0 : x ∈ ((brouwerScheme (step n) : BrouwerState K).child false).carrier
        · simp [nextBit, h0]
        · have hunion := (brouwerScheme (step n) : BrouwerState K).child_union
          simpa [nextBit, h0] using (hunion.symm ▸ ih).resolve_left h0
    let α : ℕ → Bool := fun n ↦ nextBit (step n)
    have hstep_eq : ∀ n, step n = seqPrefix α n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => change step n ++ [α n] = seqPrefix α (n + 1); rw [seqPrefix_succ, ih]
    refine ⟨α, ((hex_unique α).choose_spec.2 x (mem_iInter.mpr fun n ↦ ?_)).symm⟩
    rw [← hstep_eq n]
    exact hstep_mem n
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
    hφ_cont).symm⟩

/-- **Brouwer's characterization of Cantor space**: every Cantor set `C` (nonempty, compact,
perfect, totally disconnected subset) in a metrizable space `X` is homeomorphic to Cantor space
`ℕ → Bool`. -/
theorem IsCantorSet.nonempty_homeomorph_cantorSpace {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] {C : Set X} (hC : IsCantorSet C) :
    Nonempty (C ≃ₜ (ℕ → Bool)) := by
  let : MetricSpace X := metrizableSpaceMetric X
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have : Nonempty C := hC.nonempty.to_subtype
  have : PerfectSpace C := preperfect_iff_perfectSpace_subtype.mp hC.preperfect
  have : TotallyDisconnectedSpace C :=
    totallyDisconnectedSpace_subtype_iff.mpr hC.isTotallyDisconnected
  exact nonempty_homeomorph_cantorSpace_of_metric

/-- **Brouwer's equivalence**: in a metrizable space `X`, a subset `C ⊆ X` is a Cantor set if and
only if `C` is homeomorphic to Cantor space `ℕ → Bool`. -/
theorem isCantorSet_iff_nonempty_homeomorph_cantorSpace {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] {C : Set X} :
    IsCantorSet C ↔ Nonempty (C ≃ₜ (ℕ → Bool)) :=
  ⟨IsCantorSet.nonempty_homeomorph_cantorSpace, isCantorSet_of_homeomorph_cantorSpace⟩

end BrouwerCharacterization

section EngelkingClosedSurjection

universe u

/-- Explicit binary expansion map from Cantor space `ℕ → Bool` onto the unit interval `[0, 1]`,
sending `α` to `Real.ofDigits (fun n ↦ cond (α n) (1 : Fin 2) 0)`. -/
noncomputable def binaryUnitIntervalMap (α : ℕ → Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits (fun n ↦ cond (α n) (1 : Fin 2) 0),
    Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- Definitional unfolding of `Descriptive.binaryUnitIntervalMap`. -/
lemma binaryUnitIntervalMap_def (α : ℕ → Bool) :
    binaryUnitIntervalMap α =
      ⟨Real.ofDigits (fun n ↦ cond (α n) (1 : Fin 2) 0),
        Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩ :=
  rfl

/-- Real value of `Descriptive.binaryUnitIntervalMap`. -/
@[simp, grind =]
lemma coe_binaryUnitIntervalMap (α : ℕ → Bool) :
    (binaryUnitIntervalMap α : ℝ) = Real.ofDigits (fun n ↦ cond (α n) (1 : Fin 2) 0) :=
  rfl

/-- The binary expansion map `Descriptive.binaryUnitIntervalMap : (ℕ → Bool) → [0, 1]` is
continuous. -/
theorem continuous_binaryUnitIntervalMap : Continuous binaryUnitIntervalMap := by
  refine Continuous.subtype_mk ?_ _
  refine Real.continuous_ofDigits.comp (continuous_pi fun n ↦ ?_)
  exact (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b (1 : Fin 2) 0)).comp
    (continuous_apply n)

/-- The binary expansion map `Descriptive.binaryUnitIntervalMap : (ℕ → Bool) → [0, 1]` is
surjective. -/
theorem surjective_binaryUnitIntervalMap : Surjective binaryUnitIntervalMap := by
  rintro ⟨t, ht⟩
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) ht
  refine ⟨fun n ↦ decide (d n = 1), Subtype.ext ?_⟩
  change Real.ofDigits (fun n ↦ cond (decide (d n = 1)) (1 : Fin 2) 0) = t
  rw [← hd]
  congr 1
  ext n
  have hdn : d n = 0 ∨ d n = 1 := by
    have hlt : (d n).val < 2 := (d n).isLt
    rcases (by omega : (d n).val = 0 ∨ (d n).val = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hdn with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Explicit continuous surjection from Cantor space `ℕ → Bool` onto the Hilbert cube
`TopologicalSpace.HilbertCube = (ℕ → Set.Icc (0 : ℝ) 1)`, obtained by splitting `ℕ → Bool` into
countably many Cantor copies and applying `Descriptive.binaryUnitIntervalMap` coordinatewise. -/
noncomputable def cantorToHilbertCubeMap (α : ℕ → Bool) : HilbertCube :=
  fun k ↦ binaryUnitIntervalMap (cantorSpaceHomeomorphNatToCantorSpace α k)

/-- Definitional unfolding of `Descriptive.cantorToHilbertCubeMap`. -/
lemma cantorToHilbertCubeMap_def (α : ℕ → Bool) :
    cantorToHilbertCubeMap α =
      fun k ↦ binaryUnitIntervalMap (cantorSpaceHomeomorphNatToCantorSpace α k) :=
  rfl

/-- Coordinate evaluation of `Descriptive.cantorToHilbertCubeMap`. -/
@[simp, grind =]
lemma cantorToHilbertCubeMap_apply (α : ℕ → Bool) (k : ℕ) :
    cantorToHilbertCubeMap α k =
      binaryUnitIntervalMap (cantorSpaceHomeomorphNatToCantorSpace α k) :=
  rfl

/-- The map `Descriptive.cantorToHilbertCubeMap : (ℕ → Bool) → HilbertCube` is continuous. -/
theorem continuous_cantorToHilbertCubeMap : Continuous cantorToHilbertCubeMap :=
  continuous_pi fun k ↦
    continuous_binaryUnitIntervalMap.comp
      ((continuous_apply k).comp cantorSpaceHomeomorphNatToCantorSpace.continuous)

/-- The map `Descriptive.cantorToHilbertCubeMap : (ℕ → Bool) → HilbertCube` is surjective. -/
theorem surjective_cantorToHilbertCubeMap : Surjective cantorToHilbertCubeMap := by
  intro y
  choose β hβ using fun k ↦ surjective_binaryUnitIntervalMap (y k)
  refine ⟨cantorSpaceHomeomorphNatToCantorSpace.symm β, funext fun k ↦ ?_⟩
  rw [cantorToHilbertCubeMap_apply, Homeomorph.apply_symm_apply, hβ k]

/-- The map `Descriptive.cantorToHilbertCubeMap : (ℕ → Bool) → HilbertCube` is a closed map
(continuous map from compact Cantor space to Hausdorff `HilbertCube`). -/
theorem isClosedMap_cantorToHilbertCubeMap : IsClosedMap cantorToHilbertCubeMap :=
  continuous_cantorToHilbertCubeMap.isClosedMap

/-- Restricting a closed map `p : Z → Y` to the preimage `p ⁻¹' S` of any subset `S ⊆ Y` preserves
closedness. -/
private lemma isClosedMap_restrict_preimage {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {p : Z → Y} (hp_closed : IsClosedMap p) (S : Set Y) :
    IsClosedMap (fun z : (p ⁻¹' S : Set Z) ↦ (⟨p z.val, z.property⟩ : S)) := by
  intro F hF
  rw [isClosed_induced_iff] at hF ⊢
  obtain ⟨C, hC, rfl⟩ := hF
  refine ⟨p '' C, hp_closed C hC, ?_⟩
  ext ⟨y, hyS⟩
  simp only [mem_preimage, mem_image, Subtype.exists, Subtype.mk.injEq]
  constructor
  · rintro ⟨z, hzC, rfl⟩
    exact ⟨z, hyS, hzC, rfl⟩
  · rintro ⟨z, _, hzC, rfl⟩
    exact ⟨z, hzC, rfl⟩

/-- **Engelking's closed continuous surjection theorem**: every separable metrizable topological
space `X` is the image of a subspace `X' ⊆ (ℕ → ℕ)` of Baire space under a closed continuous
surjection `g : X' → X`. -/
theorem exists_closed_continuous_surjective_subspace_baireSpace (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] [MetrizableSpace X] :
    ∃ (X' : Set (ℕ → ℕ)) (g : X' → X), Continuous g ∧ IsClosedMap g ∧ Surjective g := by
  obtain ⟨ι, hι⟩ := exists_isEmbedding_hilbertCube X
  let emb : (ℕ → Bool) → (ℕ → ℕ) := fun α n ↦ if α n then 1 else 0
  have hemb_cont : Continuous emb :=
    continuous_pi fun n ↦
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
        (continuous_apply n)
  have hemb_inj : Injective emb := by
    intro α β h
    ext n
    have hn : (if α n then (1 : ℕ) else 0) = if β n then 1 else 0 := congrFun h n
    cases hα : α n <;> cases hβ : β n <;> simp_all
  have hemb_closed : IsClosedEmbedding emb := hemb_cont.isClosedEmbedding hemb_inj
  let eC : Set.range emb ≃ₜ (ℕ → Bool) := (hemb_closed.isEmbedding.toHomeomorph).symm
  let p : Set.range emb → HilbertCube := cantorToHilbertCubeMap ∘ eC
  have hp_cont : Continuous p := continuous_cantorToHilbertCubeMap.comp eC.continuous
  have hp_surj : Surjective p := surjective_cantorToHilbertCubeMap.comp eC.surjective
  have hp_closed : IsClosedMap p := isClosedMap_cantorToHilbertCubeMap.comp eC.isClosedMap
  let S : Set HilbertCube := Set.range ι
  let X' : Set (ℕ → ℕ) := {x : ℕ → ℕ | ∃ hx : x ∈ Set.range emb, p ⟨x, hx⟩ ∈ S}
  let eSub : X' ≃ₜ (p ⁻¹' S : Set (Set.range emb)) :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun z ↦ ⟨z.val.val, z.val.property, z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  let q : (p ⁻¹' S : Set (Set.range emb)) → S := fun z ↦ ⟨p z.val, z.property⟩
  have hq_cont : Continuous q := (hp_cont.comp continuous_subtypeVal).subtype_mk _
  have hq_closed : IsClosedMap q := isClosedMap_restrict_preimage hp_closed S
  have hq_surj : Surjective q := by
    rintro ⟨y, hyS⟩
    obtain ⟨z, rfl⟩ := hp_surj y
    exact ⟨⟨z, hyS⟩, rfl⟩
  let eX : S ≃ₜ X := hι.toHomeomorph.symm
  refine ⟨X', eX ∘ q ∘ eSub,
    eX.continuous.comp (hq_cont.comp eSub.continuous),
    eX.isClosedMap.comp (hq_closed.comp eSub.isClosedMap),
    eX.surjective.comp (hq_surj.comp eSub.surjective)⟩

end EngelkingClosedSurjection

end Descriptive
