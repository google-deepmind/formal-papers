module

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Topology.Baire.BaireMeasurable

import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.Perfect

/-!
# Banach's Category Theorem, the Meagre Kernel, and Scheeffer–Kuratowski Category Support

This module develops locally meagre subsets of an arbitrary topological space, proves Banach's
category theorem asserting that arbitrary unions of open meagre sets are meagre without any
countability hypothesis on the index family, deduces the relative Banach category theorem
identifying locally meagre sets with meagre sets, introduces the open meagre kernel
(`meagreInterior`) and Scheeffer–Kuratowski category support (`meagreSupport`) together with their
regular-open, Boolean, and residual-congruence calculus, establishes the six-way Baire category
characterization (`baireSpace_tfae`), and exhibits domain-authentic positive and negative category
witnesses on Euclidean $\mathbb{R}$ and the rational space $\mathbb{Q}$.

## Main declarations

- `IsLocallyMeagre`, `isLocallyMeagre_def`, `isLocallyMeagre_iff`,
  `isLocallyMeagre_iff_exists_isOpen`, `isLocallyMeagre_empty`, `IsLocallyMeagre.mono`,
  `IsLocallyMeagre.union`, `IsMeagre.isLocallyMeagre`:
  locally meagre subsets $s \subseteq X$ admitting a relatively meagre neighborhood at every point
  of $s$, together with monotonicity, finite-union closure, and global-to-local implication.
- `isMeagre_sUnion_of_isOpen`, `isMeagre_iUnion_of_isOpen`, `isMeagre_biUnion_of_isOpen`,
  `IsLocallyMeagre.isMeagre`, `isLocallyMeagre_iff_isMeagre`:
  Banach's category theorem for arbitrary unions of open meagre sets and the relative Banach
  category theorem identifying locally meagre sets with meagre sets in every topological space.
- `meagreInterior`, `meagreInterior_def`, `mem_meagreInterior_iff`, `isOpen_meagreInterior`,
  `isMeagre_meagreInterior_inter`, `subset_meagreInterior_of_isOpen`, `meagreInterior_eq_univ_iff`,
  `meagreInterior_empty`, `meagreInterior_antitone`, `meagreInterior_union`, `meagreInterior_congr`,
  `isRegularOpen_meagreInterior`:
  the open meagre kernel
  $\bigcup \{U \subseteq X \mid U \text{ open and } U \cap s \text{ meagre}\}$,
  its meagreness on $s$, maximality among open sets meeting $s$ in a meagre set, regular openness,
  and invariance under residual eventual equality `=ᵇ`.
- `meagreSupport`, `meagreSupport_def`, `mem_meagreSupport_iff`, `isClosed_meagreSupport`,
  `isMeagre_diff_meagreSupport`, `meagreSupport_eq_empty_iff`, `meagreSupport_mono`,
  `meagreSupport_empty`, `meagreSupport_subset_closure`, `meagreSupport_union`,
  `meagreSupport_idem`, `meagreSupport_congr`, `closure_interior_meagreSupport_eq`,
  `meagreSupport_residualEq_of_isOpen`:
  the Scheeffer–Kuratowski category support $(\mathrm{meagreInterior}(s))^c$ consisting of points
  at which $s$ is locally of second category, its operator idempotence
  $\mathrm{meagreSupport}(\mathrm{meagreSupport}(s)) = \mathrm{meagreSupport}(s)$ and regular-closed
  identity $\overline{\mathrm{int}(\mathrm{meagreSupport}(s))} = \mathrm{meagreSupport}(s)$,
  additivity over binary unions, and congruence under `=ᵇ`.
- `baireSpace_tfae`, `baireSpace_iff_forall_isOpen_nonempty_not_isMeagre`,
  `baireSpace_iff_forall_isMeagre_interior_eq_empty`, `baireSpace_iff_forall_mem_residual_dense`,
  `baireSpace_iff_meagreInterior_univ`, `baireSpace_iff_meagreSupport_univ`:
  category characterizations of `BaireSpace X` via nonempty open sets, interiors of meagre sets,
  density of residual sets, vanishing of `meagreInterior Set.univ`, and full category support
  `meagreSupport Set.univ = Set.univ`.
- `isMeagre_range_ratCast_real`, `isLocallyMeagre_range_ratCast_real`,
  `meagreInterior_range_ratCast_real`, `meagreSupport_range_ratCast_real`,
  `not_isMeagre_Ioo_zero_one_real`, `not_isLocallyMeagre_Ioo_zero_one_real`,
  `meagreSupport_Ioo_real`, `meagreSupport_Ioo_zero_one_real`, `meagreInterior_Ioo_real`,
  `meagreInterior_Ioo_zero_one_real`, `meagreInterior_univ_real`, `meagreSupport_univ_real`,
  `exists_nontrivial_isLocallyMeagre`, `exists_nontrivial_not_isLocallyMeagre`,
  `isMeagre_univ_rat`, `not_baireSpace_rat`, `meagreInterior_univ_rat`, `meagreSupport_univ_rat`:
  domain-authentic category witnesses on $\mathbb{R}$ and $\mathbb{Q}$.

## References

* Marek Balcerzak, Paolo Leonetti, *Linear relations modulo meager sets*, arXiv:2607.23113
  (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Set Topology TopologicalSpace

section LocallyMeagreAndBanachCategory

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s$ of a topological space $X$ is *locally meagre* if every point $x \in s$ admits a
neighborhood $U \in \mathcal{N}(x)$ such that $U \cap s$ is meagre in $X$. -/
def IsLocallyMeagre (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ U ∈ 𝓝 x, IsMeagre (U ∩ s)

/-- Explicit equational unfolding of `IsLocallyMeagre`. -/
lemma isLocallyMeagre_def (s : Set X) :
    IsLocallyMeagre s = (∀ x ∈ s, ∃ U ∈ 𝓝 x, IsMeagre (U ∩ s)) := by
  rfl

/-- Unfolding characterization of `IsLocallyMeagre`. -/
@[simp, grind =]
lemma isLocallyMeagre_iff {s : Set X} :
    IsLocallyMeagre s ↔ ∀ x ∈ s, ∃ U ∈ 𝓝 x, IsMeagre (U ∩ s) := by
  rfl

/-- A subset $s \subseteq X$ is locally meagre if and only if every point $x \in s$ admits an open
subset $U \subseteq X$ with $x \in U$ such that $U \cap s$ is meagre in $X$. -/
theorem isLocallyMeagre_iff_exists_isOpen {s : Set X} :
    IsLocallyMeagre s ↔ ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsMeagre (U ∩ s) := by
  rw [isLocallyMeagre_iff]
  refine ⟨fun hs x hxs ↦ ?_, fun hs x hxs ↦ ?_⟩
  · rcases hs x hxs with ⟨V, hV, hm⟩
    rcases mem_nhds_iff.mp hV with ⟨U, hUV, hUo, hxU⟩
    exact ⟨U, hUo, hxU, hm.mono (inter_subset_inter_left s hUV)⟩
  · rcases hs x hxs with ⟨U, hUo, hxU, hm⟩
    exact ⟨U, hUo.mem_nhds hxU, hm⟩

/-- The empty set is locally meagre in every topological space. -/
@[simp high]
theorem isLocallyMeagre_empty : IsLocallyMeagre (∅ : Set X) := by
  simp

/-- Any subset of a locally meagre set is locally meagre. -/
@[gcongr]
theorem IsLocallyMeagre.mono {s t : Set X} (hts : t ⊆ s) (hs : IsLocallyMeagre s) :
    IsLocallyMeagre t := by
  rw [isLocallyMeagre_iff] at hs ⊢
  intro x hxt
  rcases hs x (hts hxt) with ⟨U, hU, hm⟩
  exact ⟨U, hU, hm.mono (inter_subset_inter_right U hts)⟩

/-- Every meagre subset of a topological space is locally meagre. -/
theorem IsMeagre.isLocallyMeagre {s : Set X} (hs : IsMeagre s) : IsLocallyMeagre s :=
  isLocallyMeagre_iff.mpr fun _ _ ↦ ⟨Set.univ, univ_mem, hs.mono inter_subset_right⟩

private lemma isNowhereDense_frontier_of_isOpen {U : Set X} (hU : IsOpen U) :
    IsNowhereDense (frontier U) := by
  rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
  exact interior_frontier hU.isClosed_compl

private lemma isNowhereDense_biUnion_of_pairwiseDisjoint_isOpen {𝒟 : Set (Set X)}
    (ho : ∀ D ∈ 𝒟, IsOpen D) (hpd : 𝒟.PairwiseDisjoint id)
    {N : Set X → Set X} (hN_sub : ∀ D ∈ 𝒟, N D ⊆ D)
    (hN_nd : ∀ D ∈ 𝒟, IsNowhereDense (N D)) :
    IsNowhereDense (⋃ D ∈ 𝒟, N D) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  have hsub : ⋃ D ∈ 𝒟, N D ⊆ ⋃₀ 𝒟 := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨D, hD, hzN⟩
    exact mem_sUnion.mpr ⟨D, hD, hN_sub D hD hzN⟩
  have hne : (interior (closure (⋃ D ∈ 𝒟, N D)) ∩ ⋃₀ 𝒟).Nonempty :=
    (mem_closure_iff.mp (closure_mono hsub (interior_subset hx))) _ isOpen_interior hx
  rcases hne with ⟨y, hy_int, hy_sU⟩
  rcases mem_sUnion.mp hy_sU with ⟨D, hD, hyD⟩
  have hW_sub : interior (closure (⋃ D' ∈ 𝒟, N D')) ∩ D ⊆ closure (N D) := by
    intro z ⟨hz_int, hzD⟩
    rw [mem_closure_iff]
    intro V hVo hzV
    rcases (mem_closure_iff.mp (interior_subset hz_int)) _ (hVo.inter (ho D hD)) ⟨hzV, hzD⟩ with
      ⟨w, ⟨hwV, hwD⟩, hwU⟩
    rcases mem_iUnion₂.mp hwU with ⟨D', hD', hwN'⟩
    have hDD' : D = D' := by
      by_contra hne'
      exact Set.disjoint_left.mp (hpd hD hD' hne') hwD (hN_sub D' hD' hwN')
    subst hDD'
    exact ⟨w, hwV, hwN'⟩
  have hy_in_int : y ∈ interior (closure (N D)) :=
    interior_maximal hW_sub (isOpen_interior.inter (ho D hD)) ⟨hy_int, hyD⟩
  rw [hN_nd D hD] at hy_in_int
  exact hy_in_int

private lemma isMeagre_sUnion_inter_of_isOpen {𝒜 : Set (Set X)} {s : Set X}
    (ho : ∀ U ∈ 𝒜, IsOpen U) (hm : ∀ U ∈ 𝒜, IsMeagre (U ∩ s)) :
    IsMeagre ((⋃₀ 𝒜) ∩ s) := by
  let S : Set (Set (Set X)) :=
    {𝒟 | (∀ D ∈ 𝒟, IsOpen D ∧ ∃ U ∈ 𝒜, D ⊆ U) ∧ 𝒟.PairwiseDisjoint id}
  obtain ⟨𝒟, h𝒟_max⟩ := zorn_subset S fun c hcS hchain ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun d hd ↦ subset_sUnion_of_mem hd⟩
    · rintro D ⟨d, hdc, hDd⟩
      exact (hcS hdc).1 D hDd
    · rintro D₁ ⟨d₁, hd₁c, hD₁⟩ D₂ ⟨d₂, hd₂c, hD₂⟩ hne
      rcases hchain.total hd₁c hd₂c with hle | hle
      · exact (hcS hd₂c).2 (hle hD₁) hD₂ hne
      · exact (hcS hd₁c).2 hD₁ (hle hD₂) hne
  have h𝒟S : 𝒟 ∈ S := h𝒟_max.prop
  have h𝒟_open : ∀ D ∈ 𝒟, IsOpen D := fun D hD ↦ (h𝒟S.1 D hD).1
  have h𝒟_meagre : ∀ D ∈ 𝒟, IsMeagre (D ∩ s) := by
    intro D hD
    rcases (h𝒟S.1 D hD).2 with ⟨U, hU𝒜, hDU⟩
    exact (hm U hU𝒜).mono (inter_subset_inter_left s hDU)
  have h𝒟_pd : 𝒟.PairwiseDisjoint id := h𝒟S.2
  have h_sub_cl : ⋃₀ 𝒜 ⊆ closure (⋃₀ 𝒟) := by
    intro x hx
    rcases mem_sUnion.mp hx with ⟨U, hU𝒜, hxU⟩
    by_contra hx_not_cl
    let W := U \ closure (⋃₀ 𝒟)
    have hWo : IsOpen W := (ho U hU𝒜).sdiff isClosed_closure
    have hxW : x ∈ W := ⟨hxU, hx_not_cl⟩
    have hW_disj : ∀ D ∈ 𝒟, Disjoint W D := by
      intro D hD
      refine Set.disjoint_left.mpr fun z hzW hzD ↦ hzW.2 ?_
      exact subset_closure (mem_sUnion.mpr ⟨D, hD, hzD⟩)
    have hW_notMem : W ∉ 𝒟 := fun hW𝒟 ↦ Set.disjoint_left.mp (hW_disj W hW𝒟) hxW hxW
    have hins_S : insert W 𝒟 ∈ S := by
      refine ⟨?_, ?_⟩
      · intro D hD
        rcases mem_insert_iff.mp hD with rfl | hD𝒟
        · exact ⟨hWo, U, hU𝒜, sdiff_subset⟩
        · exact h𝒟S.1 D hD𝒟
      · rw [pairwiseDisjoint_insert]
        exact ⟨h𝒟_pd, fun D hD _ ↦ hW_disj D hD⟩
    have hle : insert W 𝒟 ⊆ 𝒟 := h𝒟_max.eq_of_subset hins_S (subset_insert W 𝒟) ▸ Subset.rfl
    exact hW_notMem (hle (mem_insert W 𝒟))
  have h_diff_nd : IsNowhereDense (⋃₀ 𝒜 \ ⋃₀ 𝒟) := by
    refine IsNowhereDense.mono (sdiff_subset_sdiff_left h_sub_cl) ?_
    rw [← (isOpen_sUnion h𝒟_open).frontier_eq]
    exact isNowhereDense_frontier_of_isOpen (isOpen_sUnion h𝒟_open)
  have h_ex : ∀ D : Set X, ∃ f : ℕ → Set X,
      (∀ n, f n ⊆ D) ∧ (∀ n, IsNowhereDense (f n)) ∧ (D ∈ 𝒟 → D ∩ s ⊆ ⋃ n, f n) := by
    classical
    intro D
    by_cases hD : D ∈ 𝒟
    · obtain ⟨T, hT_nd, hT_cnt, hD_sub⟩ :=
        isMeagre_iff_countable_union_isNowhereDense.mp (h𝒟_meagre D hD)
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · refine ⟨fun _ ↦ ∅, fun _ ↦ empty_subset D, fun _ ↦ isNowhereDense_empty, fun _ ↦ ?_⟩
        simpa using hD_sub
      · obtain ⟨g, rfl⟩ := hT_cnt.exists_eq_range hTne
        refine ⟨fun n ↦ g n ∩ D, fun _ ↦ inter_subset_right,
          fun n ↦ (hT_nd (g n) (mem_range_self n)).mono inter_subset_left, fun _ x hx ↦ ?_⟩
        rcases mem_sUnion.mp (hD_sub hx) with ⟨_, ⟨n, rfl⟩, hxn⟩
        exact mem_iUnion.mpr ⟨n, hxn, hx.1⟩
    · exact ⟨fun _ ↦ ∅, fun _ ↦ empty_subset D, fun _ ↦ isNowhereDense_empty,
        fun h ↦ False.elim (hD h)⟩
  choose f hf_sub hf_nd hf_cov using h_ex
  have h_sU_meagre : IsMeagre ((⋃₀ 𝒟) ∩ s) := by
    refine (isMeagre_iUnion fun n ↦
      (isNowhereDense_biUnion_of_pairwiseDisjoint_isOpen h𝒟_open h𝒟_pd
        (fun D _ ↦ hf_sub D n) (fun D _ ↦ hf_nd D n)).isMeagre).mono ?_
    rintro x ⟨hx𝒟, hxs⟩
    rcases mem_sUnion.mp hx𝒟 with ⟨D, hD, hxD⟩
    rcases mem_iUnion.mp (hf_cov D hD ⟨hxD, hxs⟩) with ⟨n, hxn⟩
    exact mem_iUnion.mpr ⟨n, mem_biUnion hD hxn⟩
  exact (h_sU_meagre.union h_diff_nd.isMeagre).mono fun x ⟨hx𝒜, hxs⟩ ↦ by
    by_cases hx𝒟 : x ∈ ⋃₀ 𝒟
    · exact Or.inl ⟨hx𝒟, hxs⟩
    · exact Or.inr ⟨hx𝒜, hx𝒟⟩

/-- **Banach's Category Theorem** (`Set.sUnion` form): in any topological space, the union of an
arbitrary family of open meagre subsets is meagre, with no countability restriction on the
family. -/
theorem isMeagre_sUnion_of_isOpen {𝒜 : Set (Set X)}
    (ho : ∀ U ∈ 𝒜, IsOpen U) (hm : ∀ U ∈ 𝒜, IsMeagre U) :
    IsMeagre (⋃₀ 𝒜) := by
  simpa using isMeagre_sUnion_inter_of_isOpen (s := Set.univ) ho (by simpa using hm)

/-- **Banach's Category Theorem** (`iUnion` form): an arbitrary indexed union of open meagre subsets
of a topological space is meagre, with no countability assumption on the index sort `ι`. -/
theorem isMeagre_iUnion_of_isOpen {ι : Sort*} {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hm : ∀ i, IsMeagre (U i)) :
    IsMeagre (⋃ i, U i) := by
  rw [← sUnion_range]
  exact isMeagre_sUnion_of_isOpen (forall_mem_range.mpr ho) (forall_mem_range.mpr hm)

/-- **Banach's Category Theorem** (`biUnion` form): an arbitrary bounded indexed union of open
meagre subsets of a topological space is meagre. -/
theorem isMeagre_biUnion_of_isOpen {ι : Type*} {I : Set ι} {U : ι → Set X}
    (ho : ∀ i ∈ I, IsOpen (U i)) (hm : ∀ i ∈ I, IsMeagre (U i)) :
    IsMeagre (⋃ i ∈ I, U i) := by
  rw [biUnion_eq_iUnion]
  exact isMeagre_iUnion_of_isOpen (fun ⟨i, hi⟩ ↦ ho i hi) (fun ⟨i, hi⟩ ↦ hm i hi)

/-- **Relative Banach Category Theorem** (local-to-global direction): every locally meagre subset of
a topological space is meagre. -/
theorem IsLocallyMeagre.isMeagre {s : Set X} (hs : IsLocallyMeagre s) : IsMeagre s := by
  let 𝒜 : Set (Set X) := {U : Set X | IsOpen U ∧ IsMeagre (U ∩ s)}
  refine (isMeagre_sUnion_inter_of_isOpen (𝒜 := 𝒜) (s := s)
    (fun _ hU ↦ hU.1) (fun _ hU ↦ hU.2)).mono ?_
  intro x hxs
  rcases isLocallyMeagre_iff_exists_isOpen.mp hs x hxs with ⟨U, hUo, hxU, hm⟩
  exact ⟨mem_sUnion.mpr ⟨U, ⟨hUo, hm⟩, hxU⟩, hxs⟩

/-- **Relative Banach Category Theorem**: a subset of an arbitrary topological space is locally
meagre if and only if it is meagre. -/
theorem isLocallyMeagre_iff_isMeagre {s : Set X} :
    IsLocallyMeagre s ↔ IsMeagre s :=
  ⟨IsLocallyMeagre.isMeagre, IsMeagre.isLocallyMeagre⟩

/-- The union of two locally meagre subsets of a topological space is locally meagre. -/
theorem IsLocallyMeagre.union {s t : Set X} (hs : IsLocallyMeagre s) (ht : IsLocallyMeagre t) :
    IsLocallyMeagre (s ∪ t) :=
  (hs.isMeagre.union ht.isMeagre).isLocallyMeagre

end LocallyMeagreAndBanachCategory

section MeagreKernelAndSupport

variable {X : Type*} [TopologicalSpace X]

/-- The *open meagre kernel* (or *meagre interior*) of a subset $s \subseteq X$ is the union of all
open subsets $U \subseteq X$ whose intersection $U \cap s$ is meagre in $X$. -/
def meagreInterior (s : Set X) : Set X :=
  ⋃₀ {U : Set X | IsOpen U ∧ IsMeagre (U ∩ s)}

/-- The *Scheeffer–Kuratowski category support* (or *meagre support*) of $s \subseteq X$ is the
complement of `meagreInterior s`, i.e., the closed set of points at which every neighborhood meets
$s$ in a set of second category. -/
def meagreSupport (s : Set X) : Set X :=
  (meagreInterior s)ᶜ

/-- Explicit equational unfolding of `meagreInterior`. -/
lemma meagreInterior_def (s : Set X) :
    meagreInterior s = ⋃₀ {U : Set X | IsOpen U ∧ IsMeagre (U ∩ s)} := by
  rfl

/-- Membership characterization of `meagreInterior`. -/
@[simp, grind =]
lemma mem_meagreInterior_iff {s : Set X} {x : X} :
    x ∈ meagreInterior s ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsMeagre (U ∩ s) := by
  simp only [meagreInterior_def, mem_sUnion, mem_ofPred_eq]
  tauto

/-- For every subset $s \subseteq X$, the meagre kernel `meagreInterior s` is open. -/
theorem isOpen_meagreInterior (s : Set X) : IsOpen (meagreInterior s) :=
  isOpen_sUnion fun _ hU ↦ hU.1

/-- By Banach's category theorem, the intersection `meagreInterior s ∩ s` is meagre in $X$. -/
theorem isMeagre_meagreInterior_inter (s : Set X) : IsMeagre (meagreInterior s ∩ s) :=
  isMeagre_sUnion_inter_of_isOpen (fun _ hU ↦ hU.1) (fun _ hU ↦ hU.2)

/-- Every open subset $U \subseteq X$ such that $U \cap s$ is meagre is contained in
`meagreInterior s`. -/
theorem subset_meagreInterior_of_isOpen {U s : Set X} (hU : IsOpen U) (hm : IsMeagre (U ∩ s)) :
    U ⊆ meagreInterior s :=
  subset_sUnion_of_mem ⟨hU, hm⟩

/-- The open meagre kernel of $s$ equals the whole space if and only if $s$ is meagre. -/
@[simp]
theorem meagreInterior_eq_univ_iff {s : Set X} :
    meagreInterior s = Set.univ ↔ IsMeagre s := by
  refine ⟨fun h ↦ ?_, fun hs ↦ eq_univ_of_univ_subset ?_⟩
  · simpa [h] using isMeagre_meagreInterior_inter s
  · exact subset_meagreInterior_of_isOpen isOpen_univ (by simpa using hs)

/-- The open meagre kernel of the empty set is the whole space. -/
@[simp]
theorem meagreInterior_empty : meagreInterior (∅ : Set X) = Set.univ :=
  meagreInterior_eq_univ_iff.mpr IsMeagre.empty

/-- `meagreInterior` is antitone with respect to set inclusion. -/
theorem meagreInterior_antitone {s t : Set X} (hst : s ⊆ t) :
    meagreInterior t ⊆ meagreInterior s := by
  intro x hx
  rcases mem_meagreInterior_iff.mp hx with ⟨U, hUo, hxU, hm⟩
  exact mem_meagreInterior_iff.mpr ⟨U, hUo, hxU, hm.mono (inter_subset_inter_right U hst)⟩

/-- `meagreInterior` converts binary unions into intersections:
`meagreInterior (s ∪ t) = meagreInterior s ∩ meagreInterior t`. -/
@[simp]
theorem meagreInterior_union (s t : Set X) :
    meagreInterior (s ∪ t) = meagreInterior s ∩ meagreInterior t := by
  refine Subset.antisymm
    (subset_inter (meagreInterior_antitone subset_union_left)
      (meagreInterior_antitone subset_union_right)) ?_
  rintro x ⟨hxs, hxt⟩
  rcases mem_meagreInterior_iff.mp hxs with ⟨U, hUo, hxU, hUs⟩
  rcases mem_meagreInterior_iff.mp hxt with ⟨V, hVo, hxV, hVt⟩
  refine mem_meagreInterior_iff.mpr ⟨U ∩ V, hUo.inter hVo, ⟨hxU, hxV⟩, ?_⟩
  rw [inter_union_distrib_left]
  exact (hUs.mono (inter_subset_inter_left s inter_subset_left)).union
    (hVt.mono (inter_subset_inter_left t inter_subset_right))

/-- `meagreInterior` is invariant under residual eventual equality `=ᵇ`. -/
theorem meagreInterior_congr {s t : Set X} (h : s =ᵇ t) :
    meagreInterior s = meagreInterior t := by
  have hst : IsMeagre (s \ t) := by
    change (s \ t)ᶜ ∈ residual X
    filter_upwards [Filter.eventuallyEqSet_iff.mp h] with x hx
    simp [Set.mem_sdiff, hx]
  have hts : IsMeagre (t \ s) := by
    change (t \ s)ᶜ ∈ residual X
    filter_upwards [Filter.eventuallyEqSet_iff.mp h] with x hx
    simp [Set.mem_sdiff, hx]
  ext x
  simp only [mem_meagreInterior_iff]
  refine ⟨fun ⟨U, hUo, hxU, hm⟩ ↦ ⟨U, hUo, hxU, ?_⟩,
    fun ⟨U, hUo, hxU, hm⟩ ↦ ⟨U, hUo, hxU, ?_⟩⟩
  · refine (hm.union hts).mono ?_
    rintro y ⟨hyU, hyt⟩
    by_cases hys : y ∈ s
    · exact Or.inl ⟨hyU, hys⟩
    · exact Or.inr ⟨hyt, hys⟩
  · refine (hm.union hst).mono ?_
    rintro y ⟨hyU, hys⟩
    by_cases hyt : y ∈ t
    · exact Or.inl ⟨hyU, hyt⟩
    · exact Or.inr ⟨hys, hyt⟩

/-- For every subset $s \subseteq X$, the open meagre kernel `meagreInterior s` is regular open. -/
theorem isRegularOpen_meagreInterior (s : Set X) :
    TopologicalSpace.IsRegularOpen (meagreInterior s) := by
  rw [TopologicalSpace.isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨isOpen_meagreInterior s, ?_⟩
  apply subset_meagreInterior_of_isOpen isOpen_interior
  have h_sub : interior (closure (meagreInterior s)) ∩ s ⊆
      (meagreInterior s ∩ s) ∪ frontier (meagreInterior s) := by
    rintro x ⟨hx_int, hxs⟩
    have hx_cl : x ∈ closure (meagreInterior s) := interior_subset hx_int
    by_cases hx_mi : x ∈ meagreInterior s
    · exact Or.inl ⟨hx_mi, hxs⟩
    · rw [(isOpen_meagreInterior s).frontier_eq]
      exact Or.inr ⟨hx_cl, hx_mi⟩
  exact ((isMeagre_meagreInterior_inter s).union
    (isNowhereDense_frontier_of_isOpen (isOpen_meagreInterior s)).isMeagre).mono h_sub

/-- Explicit equational unfolding of `meagreSupport`. -/
lemma meagreSupport_def (s : Set X) :
    meagreSupport s = (meagreInterior s)ᶜ := by
  rfl

/-- Pointwise neighborhood characterization of `meagreSupport`: a point $x \in X$ belongs to
`meagreSupport s` if and only if every neighborhood $U \in \mathcal{N}(x)$ meets $s$ in a non-meagre
set. -/
@[simp, grind =]
lemma mem_meagreSupport_iff {s : Set X} {x : X} :
    x ∈ meagreSupport s ↔ ∀ U ∈ 𝓝 x, ¬ IsMeagre (U ∩ s) := by
  rw [meagreSupport_def, mem_compl_iff, mem_meagreInterior_iff]
  push Not
  refine ⟨fun h U hU hm ↦ ?_, fun h U hUo hxU ↦ h U (hUo.mem_nhds hxU)⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  exact h V hVo hxV (hm.mono (inter_subset_inter_left s hVU))

/-- For every subset $s \subseteq X$, the Scheeffer–Kuratowski support `meagreSupport s` is
closed. -/
theorem isClosed_meagreSupport (s : Set X) : IsClosed (meagreSupport s) :=
  (isOpen_meagreInterior s).isClosed_compl

/-- The part of $s$ lying outside its category support `meagreSupport s` is meagre in $X$. -/
theorem isMeagre_diff_meagreSupport (s : Set X) : IsMeagre (s \ meagreSupport s) := by
  rw [meagreSupport_def, sdiff_compl, inter_comm]
  exact isMeagre_meagreInterior_inter s

/-- The category support `meagreSupport s` is empty if and only if $s$ is meagre in $X$. -/
@[simp]
theorem meagreSupport_eq_empty_iff {s : Set X} :
    meagreSupport s = ∅ ↔ IsMeagre s := by
  rw [meagreSupport_def, compl_empty_iff, meagreInterior_eq_univ_iff]

/-- The category support of the empty set is empty. -/
@[simp]
theorem meagreSupport_empty : meagreSupport (∅ : Set X) = ∅ :=
  meagreSupport_eq_empty_iff.mpr IsMeagre.empty

/-- `meagreSupport` is monotone with respect to set inclusion. -/
@[gcongr]
theorem meagreSupport_mono {s t : Set X} (hst : s ⊆ t) :
    meagreSupport s ⊆ meagreSupport t := by
  rw [meagreSupport_def, meagreSupport_def, compl_subset_compl]
  exact meagreInterior_antitone hst

/-- The category support of any subset $s \subseteq X$ is contained in its topological closure
`closure s`. -/
theorem meagreSupport_subset_closure (s : Set X) :
    meagreSupport s ⊆ closure s := by
  rw [meagreSupport_def, compl_subset_comm]
  refine subset_meagreInterior_of_isOpen isClosed_closure.isOpen_compl ?_
  have h_emp : (closure s)ᶜ ∩ s = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun hx_ncl hxs ↦ hx_ncl (subset_closure hxs)
  rw [h_emp]
  exact IsMeagre.empty

/-- `meagreSupport` distributes over binary unions:
`meagreSupport (s ∪ t) = meagreSupport s ∪ meagreSupport t`. -/
@[simp]
theorem meagreSupport_union (s t : Set X) :
    meagreSupport (s ∪ t) = meagreSupport s ∪ meagreSupport t := by
  rw [meagreSupport_def, meagreSupport_def, meagreSupport_def, meagreInterior_union, compl_inter]

/-- `meagreSupport` is idempotent: `meagreSupport (meagreSupport s) = meagreSupport s`. -/
@[simp]
theorem meagreSupport_idem (s : Set X) :
    meagreSupport (meagreSupport s) = meagreSupport s := by
  refine Subset.antisymm
    ((meagreSupport_subset_closure _).trans (isClosed_meagreSupport s).closure_eq.le) ?_
  calc meagreSupport s
      = meagreSupport ((s ∩ meagreSupport s) ∪ (s \ meagreSupport s)) := by
        rw [inter_union_sdiff]
    _ = meagreSupport (s ∩ meagreSupport s) := by
        rw [meagreSupport_union, meagreSupport_eq_empty_iff.mpr (isMeagre_diff_meagreSupport s),
          union_empty]
    _ ⊆ meagreSupport (meagreSupport s) := meagreSupport_mono inter_subset_right

/-- `meagreSupport` is invariant under residual eventual equality `=ᵇ`. -/
theorem meagreSupport_congr {s t : Set X} (h : s =ᵇ t) :
    meagreSupport s = meagreSupport t := by
  rw [meagreSupport_def, meagreSupport_def, meagreInterior_congr h]

/-- For every subset $s \subseteq X$, `meagreSupport s` is regular closed: the closure of its
interior equals `meagreSupport s`. -/
theorem closure_interior_meagreSupport_eq (s : Set X) :
    closure (interior (meagreSupport s)) = meagreSupport s := by
  rw [meagreSupport_def, interior_compl, closure_compl,
    (isRegularOpen_meagreInterior s).interior_closure]

/-- For an open subset $U \subseteq X$, its category support `meagreSupport U` agrees with $U$ up to
a meagre set (`meagreSupport U =ᵇ U`). -/
theorem meagreSupport_residualEq_of_isOpen {U : Set X} (hU : IsOpen U) :
    meagreSupport U =ᵇ U := by
  have h1 : IsMeagre (U \ meagreSupport U) := isMeagre_diff_meagreSupport U
  have h2 : IsMeagre (meagreSupport U \ U) := by
    refine IsNowhereDense.isMeagre ?_
    refine (isNowhereDense_frontier_of_isOpen hU).mono ?_
    rw [hU.frontier_eq]
    exact sdiff_subset_sdiff_left (meagreSupport_subset_closure U)
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [h2, h1] with x hx2 hx1
  simp only [mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hx1 hx2
  exact ⟨hx2, hx1⟩

end MeagreKernelAndSupport

section BaireSpaceCharacterizations

/-- **Category Characterizations of Baire Spaces**: for an arbitrary topological space $X$, the
following six assertions are equivalent:
1. `BaireSpace X`: every countable intersection of dense open subsets of $X$ is dense;
2. every nonempty open subset of $X$ is non-meagre (of second category in $X$);
3. every meagre subset of $X$ has empty interior;
4. every residual (comeagre) subset of $X$ is dense;
5. the open meagre kernel of the whole space vanishes (`meagreInterior Set.univ = ∅`);
6. the Scheeffer–Kuratowski support of the whole space is `Set.univ`
   (`meagreSupport Set.univ = Set.univ`). -/
theorem baireSpace_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE
      [BaireSpace X,
       ∀ U : Set X, IsOpen U → U.Nonempty → ¬ IsMeagre U,
       ∀ s : Set X, IsMeagre s → interior s = ∅,
       ∀ s : Set X, s ∈ residual X → Dense s,
       meagreInterior (Set.univ : Set X) = ∅,
       meagreSupport (Set.univ : Set X) = Set.univ] := by
  tfae_have 1 → 2 := fun hB U hUo hUne ↦
    @not_isMeagre_of_isOpen X _ hB U hUo hUne
  tfae_have 2 → 3 := by
    intro h s hs
    by_contra hne
    exact h (interior s) isOpen_interior (ne_empty_iff_nonempty.mp hne)
      (hs.mono interior_subset)
  tfae_have 3 → 4 := by
    intro h s hs
    rw [← interior_compl_eq_empty_iff_dense]
    exact h sᶜ (by rwa [IsMeagre, compl_compl])
  tfae_have 4 → 1 := by
    intro h
    refine ⟨fun f ho hd ↦ h (⋂ n, f n) ?_⟩
    exact countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (ho n) (hd n)
  tfae_have 2 → 5 := by
    intro h
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rcases mem_meagreInterior_iff.mp hx with ⟨U, hUo, hxU, hm⟩
    exact h U hUo ⟨x, hxU⟩ (by simpa using hm)
  tfae_have 5 → 6 := by
    intro h
    rw [meagreSupport_def, h, compl_empty]
  tfae_have 6 → 2 := by
    intro h U hUo ⟨x, hxU⟩ hm
    have hx_supp : x ∈ meagreSupport (Set.univ : Set X) := by simp [h]
    rw [meagreSupport_def, mem_compl_iff] at hx_supp
    exact hx_supp (subset_meagreInterior_of_isOpen hUo (by simpa using hm) hxU)
  tfae_finish

variable {X : Type*} [TopologicalSpace X]

/-- A topological space $X$ is a Baire space if and only if every nonempty open subset of $X$ is
non-meagre. -/
theorem baireSpace_iff_forall_isOpen_nonempty_not_isMeagre :
    BaireSpace X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → ¬ IsMeagre U :=
  (baireSpace_tfae X).out 1 2

/-- A topological space $X$ is a Baire space if and only if every meagre subset of $X$ has empty
interior. -/
theorem baireSpace_iff_forall_isMeagre_interior_eq_empty :
    BaireSpace X ↔ ∀ s : Set X, IsMeagre s → interior s = ∅ :=
  (baireSpace_tfae X).out 1 3

/-- A topological space $X$ is a Baire space if and only if every residual subset of $X$ is
dense. -/
theorem baireSpace_iff_forall_mem_residual_dense :
    BaireSpace X ↔ ∀ s : Set X, s ∈ residual X → Dense s :=
  (baireSpace_tfae X).out 1 4

/-- A topological space $X$ is a Baire space if and only if `meagreInterior Set.univ = ∅`. -/
theorem baireSpace_iff_meagreInterior_univ :
    BaireSpace X ↔ meagreInterior (Set.univ : Set X) = ∅ :=
  (baireSpace_tfae X).out 1 5

/-- A topological space $X$ is a Baire space if and only if `meagreSupport Set.univ = Set.univ`. -/
theorem baireSpace_iff_meagreSupport_univ :
    BaireSpace X ↔ meagreSupport (Set.univ : Set X) = Set.univ :=
  (baireSpace_tfae X).out 1 6

end BaireSpaceCharacterizations

section CategoryWitnesses

/-- The image of $\mathbb{Q}$ in $\mathbb{R}$ is meagre in $\mathbb{R}$. -/
theorem isMeagre_range_ratCast_real : IsMeagre (Set.range ((↑) : ℚ → ℝ)) :=
  (Set.countable_range ((↑) : ℚ → ℝ)).isMeagre

/-- The image of $\mathbb{Q}$ in $\mathbb{R}$ is locally meagre in $\mathbb{R}$. -/
theorem isLocallyMeagre_range_ratCast_real : IsLocallyMeagre (Set.range ((↑) : ℚ → ℝ)) :=
  isMeagre_range_ratCast_real.isLocallyMeagre

/-- The open meagre kernel of $\mathbb{Q} \subseteq \mathbb{R}$ is the whole real line. -/
@[simp]
theorem meagreInterior_range_ratCast_real :
    meagreInterior (Set.range ((↑) : ℚ → ℝ)) = Set.univ :=
  meagreInterior_eq_univ_iff.mpr isMeagre_range_ratCast_real

/-- The Scheeffer–Kuratowski category support of $\mathbb{Q} \subseteq \mathbb{R}$ is empty. -/
@[simp]
theorem meagreSupport_range_ratCast_real :
    meagreSupport (Set.range ((↑) : ℚ → ℝ)) = ∅ :=
  meagreSupport_eq_empty_iff.mpr isMeagre_range_ratCast_real

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is not meagre in $\mathbb{R}$. -/
theorem not_isMeagre_Ioo_zero_one_real : ¬ IsMeagre (Set.Ioo (0 : ℝ) 1) :=
  not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is not locally meagre in $\mathbb{R}$. -/
theorem not_isLocallyMeagre_Ioo_zero_one_real : ¬ IsLocallyMeagre (Set.Ioo (0 : ℝ) 1) := by
  rw [isLocallyMeagre_iff_isMeagre]
  exact not_isMeagre_Ioo_zero_one_real

/-- For any nonempty bounded open interval $(a, b) \subseteq \mathbb{R}$ ($a < b$), its
Scheeffer–Kuratowski category support equals the closed interval $[a, b]$. -/
theorem meagreSupport_Ioo_real {a b : ℝ} (hab : a < b) :
    meagreSupport (Set.Ioo a b) = Set.Icc a b := by
  refine Subset.antisymm ?_ ?_
  · exact (meagreSupport_subset_closure (Set.Ioo a b)).trans (closure_Ioo hab.ne).le
  · have h_sub : Set.Ioo a b ⊆ meagreSupport (Set.Ioo a b) := by
      intro x hx
      rw [mem_meagreSupport_iff]
      intro U hU hm
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
      exact not_isMeagre_of_isOpen (hVo.inter isOpen_Ioo) ⟨x, hxV, hx⟩
        (hm.mono (inter_subset_inter_left _ hVU))
    simpa [closure_Ioo hab.ne] using
      (isClosed_meagreSupport (Set.Ioo a b)).closure_subset_iff.mpr h_sub

/-- The Scheeffer–Kuratowski category support of $(0, 1) \subseteq \mathbb{R}$ is $[0, 1]$. -/
@[simp]
theorem meagreSupport_Ioo_zero_one_real :
    meagreSupport (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 :=
  meagreSupport_Ioo_real zero_lt_one

/-- For any nonempty bounded open interval $(a, b) \subseteq \mathbb{R}$ ($a < b$), its open meagre
kernel equals $\mathbb{R} \setminus [a, b]$. -/
theorem meagreInterior_Ioo_real {a b : ℝ} (hab : a < b) :
    meagreInterior (Set.Ioo a b) = (Set.Icc a b)ᶜ := by
  rw [← compl_compl (meagreInterior (Set.Ioo a b)), ← meagreSupport_def, meagreSupport_Ioo_real hab]

/-- The open meagre kernel of $(0, 1) \subseteq \mathbb{R}$ is $\mathbb{R} \setminus [0, 1]$. -/
@[simp]
theorem meagreInterior_Ioo_zero_one_real :
    meagreInterior (Set.Ioo (0 : ℝ) 1) = (Set.Icc 0 1)ᶜ :=
  meagreInterior_Ioo_real zero_lt_one

/-- The open meagre kernel of $\mathbb{R}$ in itself is empty. -/
@[simp]
theorem meagreInterior_univ_real :
    meagreInterior (Set.univ : Set ℝ) = ∅ :=
  baireSpace_iff_meagreInterior_univ.mp inferInstance

/-- The Scheeffer–Kuratowski category support of $\mathbb{R}$ in itself is $\mathbb{R}$. -/
@[simp]
theorem meagreSupport_univ_real :
    meagreSupport (Set.univ : Set ℝ) = Set.univ :=
  baireSpace_iff_meagreSupport_univ.mp inferInstance

/-- Non-vacuity witness: there exists a nontrivial topological space containing a nonempty dense
locally meagre subset. -/
theorem exists_nontrivial_isLocallyMeagre :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧
      ∃ s : Set X, s.Nonempty ∧ Dense s ∧ IsLocallyMeagre s :=
  ⟨ℝ, inferInstance, inferInstance, Set.range ((↑) : ℚ → ℝ),
    ⟨0, 0, Rat.cast_zero⟩, Rat.denseRange_cast, isLocallyMeagre_range_ratCast_real⟩

/-- Non-tautology witness: there exists a nontrivial topological space containing a bounded open
subset that is not locally meagre. -/
theorem exists_nontrivial_not_isLocallyMeagre :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧
      ∃ s : Set X, IsOpen s ∧ s.Nonempty ∧ ¬ IsLocallyMeagre s :=
  ⟨ℝ, inferInstance, inferInstance, Set.Ioo (0 : ℝ) 1,
    isOpen_Ioo, nonempty_Ioo.mpr zero_lt_one, not_isLocallyMeagre_Ioo_zero_one_real⟩

/-- The rational space $\mathbb{Q}$ is meagre in itself. -/
theorem isMeagre_univ_rat : IsMeagre (Set.univ : Set ℚ) := by
  have : PerfectSpace ℚ := perfectSpace_iff_forall_not_isolated.mpr inferInstance
  exact Set.countable_univ.isMeagre

/-- The rational space $\mathbb{Q}$ is not a Baire space. -/
theorem not_baireSpace_rat : ¬ BaireSpace ℚ := by
  rw [baireSpace_iff_forall_isOpen_nonempty_not_isMeagre]
  push Not
  exact ⟨Set.univ, isOpen_univ, univ_nonempty, isMeagre_univ_rat⟩

/-- The open meagre kernel of $\mathbb{Q}$ in itself is the whole space $\mathbb{Q}$. -/
@[simp]
theorem meagreInterior_univ_rat : meagreInterior (Set.univ : Set ℚ) = Set.univ :=
  meagreInterior_eq_univ_iff.mpr isMeagre_univ_rat

/-- The Scheeffer–Kuratowski category support of $\mathbb{Q}$ in itself is empty. -/
@[simp]
theorem meagreSupport_univ_rat : meagreSupport (Set.univ : Set ℚ) = ∅ :=
  meagreSupport_eq_empty_iff.mpr isMeagre_univ_rat

end CategoryWitnesses

end
