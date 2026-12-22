module

public import PaperLib.Topology.Compactness.LimitPointCompact
public import PaperLib.Topology.Hyperspace.HitMissTopology

/-!
# Closed-Map and Nested-Intersection Continuity on Countably Compact Sequential Spaces

This module develops order embeddings and nested-infimum APIs on `TopologicalSpace.NonemptyCloseds`
($\mathcal{F}(X)$) and `TopologicalSpace.NonemptyCompacts` ($\mathcal{K}(X)$), proves the
Jachymski--Gajek--Pokarowski order-theoretic characterization of countable compactness via greatest
lower bounds of decreasing sequences in `NonemptyCloseds X` (equivalently, suprema in
`(NonemptyCloseds X)ᵒᵈ`), establishes closedness of sequentially compact subsets in sequential
Hausdorff spaces, sequential compactness of closed subsets in countably compact sequential spaces,
and compactness and intersection identities for tails of convergent sequences, proves the four-way
Jachymski--Gajek--Pokarowski continuity theorem characterizing continuity between countably compact
sequential Hausdorff spaces in both raw set form and bundled hyperspace form (`NonemptyCloseds`
and `NonemptyCompacts`), and constructs concrete sharpness counterexamples on `unitInterval` and
`ℝ`.

## Main declarations

- `TopologicalSpace.NonemptyCloseds.toClosedsOrderEmbedding`,
  `TopologicalSpace.NonemptyCompacts.toNonemptyClosedsOrderEmbedding`: canonical order embeddings
  $\mathcal{F}(X) \hookrightarrow \mathrm{Closeds}(X)$ and $\mathcal{K}(X) \hookrightarrow
  \mathcal{F}(X)$.
- `TopologicalSpace.NonemptyCloseds.hasGLB_range_iff_nonempty_iInter`,
  `TopologicalSpace.NonemptyCloseds.hasGLB_antitone_iff_nonempty_iInter`,
  `TopologicalSpace.NonemptyCloseds.isGLB_iInter`,
  `TopologicalSpace.NonemptyCloseds.isLUB_toDual_iInter`,
  `TopologicalSpace.countablyCompactSpace_iff_forall_antitone_nonemptyCloseds_exists_isGLB`,
  `TopologicalSpace.countablyCompactSpace_iff_forall_monotone_nonemptyCloseds_dual_exists_isLUB`,
  `TopologicalSpace.NonemptyCompacts.iInter`,
  `TopologicalSpace.NonemptyCompacts.isGLB_iInter`: order-theoretic characterization of countable
  compactness and nested compact intersections.
- `IsSeqCompact.isClosed`, `IsClosed.isSeqCompact`,
  `Continuous.isClosedMap_of_countablyCompact_sequential`,
  `TopologicalSpace.NonemptyCloseds.closedImageMap`,
  `Filter.Tendsto.isCompact_insert_image_Ici`,
  `Filter.Tendsto.iInter_insert_image_Ici`: sequential compactness, closedness, closed-map
  pushforward, and convergent-sequence tail compacta.
- `TopologicalSpace.continuous_tfae_of_countablyCompact_sequential`,
  `TopologicalSpace.continuous_bundled_tfae_of_countablyCompact_sequential`,
  `TopologicalSpace.continuous_iff_isClosed_image_and_isClosed_fiber`,
  `TopologicalSpace.continuous_iff_isClosed_image_and_antitone_closed_iInter`,
  `TopologicalSpace.continuous_iff_isCompact_image_and_antitone_compact_iInter`,
  `TopologicalSpace.continuous_iff_nonemptyCloseds_and_isClosed_fiber`,
  `TopologicalSpace.continuous_iff_nonemptyCloseds_and_antitone_iInter`,
  `TopologicalSpace.continuous_iff_nonemptyCompacts_and_antitone_iInter`: four-way
  Jachymski--Gajek--Pokarowski characterization of continuity and pairwise equivalences.
- `TopologicalSpace.unitIntervalStep`,
  `TopologicalSpace.exists_closed_image_not_isClosed_fiber_not_continuous_unitInterval`,
  `TopologicalSpace.exists_continuous_not_antitone_nonemptyCloseds_iInter_real`: concrete sharpness
  counterexamples for closed fibres and domain countable compactness.

## References

* Bogdan-Alexandru Luchian, *Applications of the Tarski-Kantorovitch Fixed-Point Principle to
  the study of Infinite Iterated Function Systems*, arXiv:2110.04650 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function OrderDual Set Topology

namespace TopologicalSpace

/-! ### 1. Order embeddings for `NonemptyCloseds` and `NonemptyCompacts` -/

namespace NonemptyCloseds

section OrderEmbeddings

variable {α : Type*} [TopologicalSpace α]

/-- `toCloseds` as an order embedding `NonemptyCloseds α ↪o Closeds α`. -/
def toClosedsOrderEmbedding : NonemptyCloseds α ↪o Closeds α :=
  .ofMapLEIff toCloseds fun _ _ ↦ .rfl

@[simp] theorem coe_toClosedsOrderEmbedding :
    ⇑(toClosedsOrderEmbedding (α := α)) = toCloseds := rfl

@[simp] theorem toClosedsOrderEmbedding_apply (s : NonemptyCloseds α) :
    toClosedsOrderEmbedding s = s.toCloseds := rfl

end OrderEmbeddings

end NonemptyCloseds

namespace NonemptyCompacts

section OrderEmbeddings

variable {α : Type*} [TopologicalSpace α] [T2Space α]

/-- `toNonemptyCloseds` as an order embedding `NonemptyCompacts α ↪o NonemptyCloseds α`. -/
def toNonemptyClosedsOrderEmbedding : NonemptyCompacts α ↪o NonemptyCloseds α :=
  .ofMapLEIff toNonemptyCloseds fun _ _ ↦ .rfl

@[simp] theorem coe_toNonemptyClosedsOrderEmbedding :
    ⇑(toNonemptyClosedsOrderEmbedding (α := α)) = toNonemptyCloseds := rfl

@[simp] theorem toNonemptyClosedsOrderEmbedding_apply (K : NonemptyCompacts α) :
    toNonemptyClosedsOrderEmbedding K = K.toNonemptyCloseds := rfl

end OrderEmbeddings

end NonemptyCompacts

/-! ### 2. Greatest lower bounds in `NonemptyCloseds` and countable compactness -/

namespace NonemptyCloseds

section Infima

variable {X : Type*} [TopologicalSpace X]

/-- Bundled intersection $\bigcap_{i} C_i$ of a family `C : ι → NonemptyCloseds X` whose
set-theoretic intersection is nonempty. -/
def iInter {ι : Sort*} (C : ι → NonemptyCloseds X) (hne : (⋂ i, (C i : Set X)).Nonempty) :
    NonemptyCloseds X :=
  ⟨⟨⋂ i, (C i : Set X), isClosed_iInter fun i ↦ (C i).isClosed⟩, hne⟩

/-- Explicit definitional unfolding of `NonemptyCloseds.iInter`. -/
lemma iInter_def {ι : Sort*} (C : ι → NonemptyCloseds X)
    (hne : (⋂ i, (C i : Set X)).Nonempty) :
    iInter C hne = ⟨⟨⋂ i, (C i : Set X), isClosed_iInter fun i ↦ (C i).isClosed⟩, hne⟩ := rfl

@[simp, norm_cast] theorem coe_iInter {ι : Sort*} (C : ι → NonemptyCloseds X)
    (hne : (⋂ i, (C i : Set X)).Nonempty) :
    (iInter C hne : Set X) = ⋂ i, (C i : Set X) := rfl

@[simp, grind =] theorem mem_iInter_iff {ι : Sort*} {C : ι → NonemptyCloseds X}
    {hne : (⋂ i, (C i : Set X)).Nonempty} {x : X} :
    x ∈ iInter C hne ↔ ∀ i, x ∈ C i := Set.mem_iInter

@[simp] theorem toCloseds_iInter {ι : Sort*} (C : ι → NonemptyCloseds X)
    (hne : (⋂ i, (C i : Set X)).Nonempty) :
    (iInter C hne).toCloseds = ⨅ i, (C i).toCloseds := by ext x; simp

/-- Whenever $\bigcap_{i} C_i$ is nonempty, `NonemptyCloseds.iInter C hne` is the greatest lower
bound of `Set.range C` in `(NonemptyCloseds X, ≤)`. -/
theorem isGLB_iInter {ι : Sort*} (C : ι → NonemptyCloseds X)
    (hne : (⋂ i, (C i : Set X)).Nonempty) : IsGLB (range C) (iInter C hne) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact Set.iInter_subset (fun j ↦ (C j : Set X)) i,
    fun _ hB ↦ Set.subset_iInter fun i ↦ hB ⟨i, rfl⟩⟩

/-- Dual formulation: whenever $\bigcap_{i} C_i$ is nonempty, `toDual (iInter C hne)` is the least
upper bound (supremum) of `toDual ∘ C` in the reverse-inclusion poset `(NonemptyCloseds X)ᵒᵈ`. -/
theorem isLUB_toDual_iInter {ι : Sort*} (C : ι → NonemptyCloseds X)
    (hne : (⋂ i, (C i : Set X)).Nonempty) : IsLUB (range (toDual ∘ C)) (toDual (iInter C hne)) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact Set.iInter_subset (fun j ↦ (C j : Set X)) i,
    fun _ hB ↦ Set.subset_iInter fun i ↦ hB ⟨i, rfl⟩⟩

/-- Any lower bound of `Set.range C` in `NonemptyCloseds X` witnesses nonemptiness of
$\bigcap_{i} C_i$, and conversely. -/
theorem exists_lowerBounds_range_iff_nonempty_iInter {ι : Sort*} (C : ι → NonemptyCloseds X) :
    (∃ B : NonemptyCloseds X, B ∈ lowerBounds (range C)) ↔ (⋂ i, (C i : Set X)).Nonempty :=
  ⟨fun ⟨B, hB⟩ ↦ B.nonempty.mono (Set.subset_iInter fun i ↦ hB ⟨i, rfl⟩),
    fun hne ↦ ⟨iInter C hne, (isGLB_iInter C hne).1⟩⟩

/-- For any family `C : ι → NonemptyCloseds X`, `Set.range C` admits a greatest lower bound in
`NonemptyCloseds X` if and only if $\bigcap_{i} C_i$ is nonempty. -/
theorem hasGLB_range_iff_nonempty_iInter {ι : Sort*} (C : ι → NonemptyCloseds X) :
    (∃ B : NonemptyCloseds X, IsGLB (range C) B) ↔ (⋂ i, (C i : Set X)).Nonempty :=
  ⟨fun ⟨B, hB⟩ ↦ (exists_lowerBounds_range_iff_nonempty_iInter C).mp ⟨B, hB.1⟩,
    fun hne ↦ ⟨iInter C hne, isGLB_iInter C hne⟩⟩

/-- For a decreasing sequence `C : ℕ → NonemptyCloseds X`, `Set.range C` admits a greatest lower
bound in `NonemptyCloseds X` if and only if $\bigcap_{n \in \mathbb{N}} C_n$ is nonempty. -/
theorem hasGLB_antitone_iff_nonempty_iInter {C : ℕ → NonemptyCloseds X} (_hC : Antitone C) :
    (∃ B : NonemptyCloseds X, IsGLB (range C) B) ↔ (⋂ n, (C n : Set X)).Nonempty :=
  hasGLB_range_iff_nonempty_iInter C

/-- Dual formulation: for any family `C : ι → NonemptyCloseds X`, `range (toDual ∘ C)` admits a
supremum in `(NonemptyCloseds X)ᵒᵈ` if and only if $\bigcap_{i} C_i$ is nonempty. -/
theorem hasLUB_toDual_range_iff_nonempty_iInter {ι : Sort*} (C : ι → NonemptyCloseds X) :
    (∃ B : (NonemptyCloseds X)ᵒᵈ, IsLUB (range (toDual ∘ C)) B) ↔
      (⋂ i, (C i : Set X)).Nonempty :=
  ⟨fun ⟨B, hB⟩ ↦ (ofDual B).nonempty.mono (Set.subset_iInter fun i ↦ hB.1 ⟨i, rfl⟩),
    fun hne ↦ ⟨toDual (iInter C hne), isLUB_toDual_iInter C hne⟩⟩

/-- Any greatest lower bound `B` of `Set.range C` in `NonemptyCloseds X` has underlying set
$\bigcap_{i} C_i$. -/
theorem coe_eq_iInter_of_isGLB_range {ι : Sort*} {C : ι → NonemptyCloseds X}
    {B : NonemptyCloseds X} (hB : IsGLB (range C) B) : (B : Set X) = ⋂ i, (C i : Set X) :=
  congrArg SetLike.coe
    (hB.unique (isGLB_iInter C ((hasGLB_range_iff_nonempty_iInter C).mp ⟨B, hB⟩)))

/-- Uniqueness of the greatest lower bound of `Set.range C` in `NonemptyCloseds X`. -/
theorem eq_iInter_of_isGLB_range {ι : Sort*} {C : ι → NonemptyCloseds X}
    {B : NonemptyCloseds X} (hB : IsGLB (range C) B)
    (hne : (⋂ i, (C i : Set X)).Nonempty := (hasGLB_range_iff_nonempty_iInter C).mp ⟨B, hB⟩) :
    B = iInter C hne := hB.unique (isGLB_iInter C hne)

end Infima

end NonemptyCloseds

namespace NonemptyCompacts

section Infima

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Cantor's intersection operation on `NonemptyCompacts X` in a Hausdorff space: the intersection
$\bigcap_{n \in \mathbb{N}} K_n$ of a decreasing sequence `K : ℕ → NonemptyCompacts X` is nonempty
and compact. -/
def iInter (K : ℕ → NonemptyCompacts X) (hK : Antitone K) : NonemptyCompacts X :=
  ⟨⟨⋂ n, (K n : Set X),
      (K 0).isCompact.of_isClosed_subset (isClosed_iInter fun n ↦ (K n).isCompact.isClosed)
        (Set.iInter_subset (fun n ↦ (K n : Set X)) 0)⟩,
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ (K n : Set X))
      (fun n ↦ hK (Nat.le_succ n)) (fun n ↦ (K n).nonempty) (K 0).isCompact
      (fun n ↦ (K n).isCompact.isClosed)⟩

/-- Explicit definitional unfolding of `NonemptyCompacts.iInter`. -/
lemma iInter_def (K : ℕ → NonemptyCompacts X) (hK : Antitone K) :
    iInter K hK = ⟨⟨⋂ n, (K n : Set X),
      (K 0).isCompact.of_isClosed_subset (isClosed_iInter fun n ↦ (K n).isCompact.isClosed)
        (Set.iInter_subset (fun n ↦ (K n : Set X)) 0)⟩,
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ (K n : Set X))
        (fun n ↦ hK (Nat.le_succ n)) (fun n ↦ (K n).nonempty) (K 0).isCompact
        (fun n ↦ (K n).isCompact.isClosed)⟩ := rfl

@[simp, norm_cast] theorem coe_iInter (K : ℕ → NonemptyCompacts X) (hK : Antitone K) :
    (iInter K hK : Set X) = ⋂ n, (K n : Set X) := rfl

@[simp, grind =] theorem mem_iInter_iff {K : ℕ → NonemptyCompacts X} {hK : Antitone K} {x : X} :
    x ∈ iInter K hK ↔ ∀ n, x ∈ K n := Set.mem_iInter

/-- In a Hausdorff space, `NonemptyCompacts.iInter K hK` is the greatest lower bound of
`Set.range K` in `(NonemptyCompacts X, ≤)`. -/
theorem isGLB_iInter (K : ℕ → NonemptyCompacts X) (hK : Antitone K) :
    IsGLB (range K) (iInter K hK) :=
  ⟨by rintro _ ⟨n, rfl⟩; exact Set.iInter_subset (fun m ↦ (K m : Set X)) n,
    fun _ hL ↦ Set.subset_iInter fun n ↦ hL ⟨n, rfl⟩⟩

/-- Dual formulation: in a Hausdorff space, `toDual (iInter K hK)` is the supremum of an
increasing sequence in `(NonemptyCompacts X)ᵒᵈ`. -/
theorem isLUB_toDual_iInter (K : ℕ → NonemptyCompacts X) (hK : Antitone K) :
    IsLUB (range (toDual ∘ K)) (toDual (iInter K hK)) :=
  ⟨by rintro _ ⟨n, rfl⟩; exact Set.iInter_subset (fun m ↦ (K m : Set X)) n,
    fun _ hL ↦ Set.subset_iInter fun n ↦ hL ⟨n, rfl⟩⟩

end Infima

end NonemptyCompacts

section CountablyCompactOrderCharacterization

variable {X : Type*} [TopologicalSpace X]

/-- **Jachymski--Gajek--Pokarowski characterization of countable compactness** (greatest lower
bound form): a topological space $X$ is countably compact if and only if every decreasing sequence
$C_0 \supseteq C_1 \supseteq \cdots$ in `NonemptyCloseds X` admits a greatest lower bound in
`NonemptyCloseds X`. -/
theorem countablyCompactSpace_iff_forall_antitone_nonemptyCloseds_exists_isGLB :
    CountablyCompactSpace X ↔
      ∀ C : ℕ → NonemptyCloseds X, Antitone C → ∃ B : NonemptyCloseds X, IsGLB (range C) B := by
  rw [countablyCompactSpace_iff_nested_closed_iInter_nonempty]
  refine ⟨fun h C hC ↦ (NonemptyCloseds.hasGLB_antitone_iff_nonempty_iInter hC).mpr <|
      h (fun n ↦ (C n : Set X)) (fun n ↦ (C n).nonempty) (fun n ↦ (C n).isClosed)
        (fun n ↦ hC (Nat.le_succ n)), fun h E hne hclosed hstep ↦ ?_⟩
  let C : ℕ → NonemptyCloseds X := fun n ↦ ⟨⟨E n, hclosed n⟩, hne n⟩
  have hC : Antitone C := antitone_nat_of_succ_le hstep
  exact (NonemptyCloseds.hasGLB_antitone_iff_nonempty_iInter hC).mp (h C hC)

/-- **Jachymski--Gajek--Pokarowski characterization of countable compactness** (reverse-inclusion
supremum form): a topological space $X$ is countably compact if and only if every increasing
sequence in `(NonemptyCloseds X)ᵒᵈ` (ordered by $\supseteq$) admits a supremum. -/
theorem countablyCompactSpace_iff_forall_monotone_nonemptyCloseds_dual_exists_isLUB :
    CountablyCompactSpace X ↔
      ∀ C : ℕ → (NonemptyCloseds X)ᵒᵈ, Monotone C →
        ∃ B : (NonemptyCloseds X)ᵒᵈ, IsLUB (range C) B := by
  rw [countablyCompactSpace_iff_forall_antitone_nonemptyCloseds_exists_isGLB]
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · let C' : ℕ → NonemptyCloseds X := fun n ↦ ofDual (C n)
    obtain ⟨B, hB⟩ := h C' fun _ _ hmn ↦ hC hmn
    have hne := (NonemptyCloseds.hasGLB_range_iff_nonempty_iInter C').mp ⟨B, hB⟩
    have hcomp : toDual ∘ C' = C := rfl
    exact ⟨toDual (NonemptyCloseds.iInter C' hne),
      hcomp ▸ NonemptyCloseds.isLUB_toDual_iInter C' hne⟩
  · obtain ⟨B, hB⟩ := h (toDual ∘ C) fun _ _ hmn ↦ hC hmn
    have hne := (NonemptyCloseds.hasLUB_toDual_range_iff_nonempty_iInter C).mp ⟨B, hB⟩
    exact ⟨NonemptyCloseds.iInter C hne, NonemptyCloseds.isGLB_iInter C hne⟩

end CountablyCompactOrderCharacterization

end TopologicalSpace

/-! ### 3. Sequential compactness, closedness, and convergent-sequence tail compacta -/

section SeqCompactAndTails

/-- In a sequential Hausdorff space, every sequentially compact subset is closed. -/
theorem IsSeqCompact.isClosed {Y : Type*} [TopologicalSpace Y] [SequentialSpace Y] [T2Space Y]
    {s : Set Y} (hs : IsSeqCompact s) : IsClosed s := by
  refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
  obtain ⟨z, hzs, φ, hφ, hz⟩ := hs hu
  exact (tendsto_nhds_unique (hy.comp hφ.tendsto_atTop) hz) ▸ hzs

/-- In a countably compact sequential space, every closed subset is sequentially compact. -/
theorem IsClosed.isSeqCompact {X : Type*} [TopologicalSpace X] [CountablyCompactSpace X]
    [SequentialSpace X] {s : Set X} (hs : IsClosed s) : IsSeqCompact s := fun u hu ↦
  let ⟨a, φ, hφ, ha⟩ := SeqCompactSpace.tendsto_subseq u
  ⟨a, hs.isSeqClosed (fun k ↦ hu (φ k)) ha, φ, hφ, ha⟩

/-- Every continuous map from a countably compact sequential space into a sequential Hausdorff
space is a closed map. -/
theorem Continuous.isClosedMap_of_countablyCompact_sequential {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CountablyCompactSpace X] [SequentialSpace X]
    [SequentialSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) : IsClosedMap f :=
  fun _ hA ↦ (hA.isSeqCompact.image hf.seqContinuous).isClosed

/-- Direct images of closed subsets under a continuous map from a countably compact sequential
space into a sequential Hausdorff space are closed. -/
theorem Continuous.isClosed_image_of_countablyCompact_sequential {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CountablyCompactSpace X] [SequentialSpace X]
    [SequentialSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {A : Set X}
    (hA : IsClosed A) : IsClosed (f '' A) :=
  hf.isClosedMap_of_countablyCompact_sequential A hA

namespace TopologicalSpace.NonemptyCloseds

section ClosedImageMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CountablyCompactSpace X] [SequentialSpace X] [SequentialSpace Y] [T2Space Y]

/-- Unclosed pushforward of `TopologicalSpace.NonemptyCloseds` along a continuous map from a
countably compact sequential space into a sequential Hausdorff space. -/
def closedImageMap (f : X → Y) (hf : Continuous f) (A : NonemptyCloseds X) : NonemptyCloseds Y :=
  ⟨⟨f '' A, hf.isClosed_image_of_countablyCompact_sequential A.isClosed⟩, A.nonempty.image f⟩

/-- Explicit definitional unfolding of `NonemptyCloseds.closedImageMap`. -/
lemma closedImageMap_def (f : X → Y) (hf : Continuous f) (A : NonemptyCloseds X) :
    A.closedImageMap f hf =
      ⟨⟨f '' A, hf.isClosed_image_of_countablyCompact_sequential A.isClosed⟩,
        A.nonempty.image f⟩ := rfl

@[simp, norm_cast] theorem coe_closedImageMap {f : X → Y} (hf : Continuous f)
    (A : NonemptyCloseds X) : (A.closedImageMap f hf : Set Y) = f '' A := rfl

@[simp, grind =] theorem mem_closedImageMap_iff {f : X → Y} {hf : Continuous f}
    {A : NonemptyCloseds X} {y : Y} : y ∈ A.closedImageMap f hf ↔ y ∈ f '' A := Iff.rfl

@[simp] theorem closedImageMap_id [T2Space X] (A : NonemptyCloseds X) :
    A.closedImageMap id continuous_id = A := by ext; simp

/-- Composition law for `NonemptyCloseds.closedImageMap`. -/
theorem closedImageMap_comp [CountablyCompactSpace Y] [SequentialSpace Z] [T2Space Z]
    {g : Y → Z} {f : X → Y} (hg : Continuous g) (hf : Continuous f) (A : NonemptyCloseds X) :
    A.closedImageMap (g ∘ f) (hg.comp hf) = (A.closedImageMap f hf).closedImageMap g hg := by
  ext; simp

@[simp] theorem closedImageMap_singleton [T1Space X] {f : X → Y} (hf : Continuous f) (x : X) :
    (singleton x).closedImageMap f hf = singleton (f x) := by ext y; simp

/-- `NonemptyCloseds.closedImageMap` is monotone with respect to inclusion. -/
theorem closedImageMap_mono {f : X → Y} (hf : Continuous f) :
    Monotone (NonemptyCloseds.closedImageMap f hf) :=
  fun _ _ h ↦ Set.image_mono h

end ClosedImageMap

end TopologicalSpace.NonemptyCloseds

/-- For any convergent sequence $u_k \to x$ in a topological space $X$ and every $m \in \mathbb{N}$,
the tail union $\{x\} \cup \{u_k \mid k \ge m\}$ is compact. -/
theorem Filter.Tendsto.isCompact_insert_image_Ici {X : Type*} [TopologicalSpace X] {u : ℕ → X}
    {x : X} (hu : Tendsto u atTop (𝓝 x)) (m : ℕ) : IsCompact (insert x (u '' Ici m)) := by
  have hshift : Tendsto (fun k ↦ u (k + m)) atTop (𝓝 x) := hu.comp (tendsto_add_atTop_nat m)
  have hrange : range (fun k ↦ u (k + m)) = u '' Ici m := Set.ext fun _ ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k + m, Nat.le_add_left m k, hk⟩,
      fun ⟨j, hmj, hj⟩ ↦ ⟨j - m, by dsimp; rw [Nat.sub_add_cancel hmj]; exact hj⟩⟩
  simpa [hrange] using hshift.isCompact_insert_range

/-- Bundled tail union $\{x\} \cup \{u_k \mid k \ge m\} \in \mathcal{K}(X)$ of a convergent
sequence $u_k \to x$. -/
def Filter.Tendsto.tailNonemptyCompacts {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (𝓝 x)) (m : ℕ) : TopologicalSpace.NonemptyCompacts X :=
  ⟨⟨insert x (u '' Ici m), hu.isCompact_insert_image_Ici m⟩, insert_nonempty x _⟩

/-- Explicit definitional unfolding of `Filter.Tendsto.tailNonemptyCompacts`. -/
lemma Filter.Tendsto.tailNonemptyCompacts_def {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (𝓝 x)) (m : ℕ) :
    hu.tailNonemptyCompacts m =
      ⟨⟨insert x (u '' Ici m), hu.isCompact_insert_image_Ici m⟩, insert_nonempty x _⟩ := rfl

@[simp, norm_cast] theorem Filter.Tendsto.coe_tailNonemptyCompacts {X : Type*}
    [TopologicalSpace X] {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) (m : ℕ) :
    (hu.tailNonemptyCompacts m : Set X) = insert x (u '' Ici m) := rfl

/-- The sequence of tail compacta `m ↦ hu.tailNonemptyCompacts m` is decreasing (`Antitone`). -/
theorem Filter.Tendsto.antitone_tailNonemptyCompacts {X : Type*} [TopologicalSpace X] {u : ℕ → X}
    {x : X} (hu : Tendsto u atTop (𝓝 x)) : Antitone hu.tailNonemptyCompacts :=
  fun _ _ hmn ↦ insert_subset_insert (image_mono (Ici_subset_Ici.mpr hmn))

/-- In a Hausdorff space, the intersection of the tail unions $\{x\} \cup \{u_k \mid k \ge m\}$ of
a convergent sequence $u_k \to x$ is $\{x\}$. -/
theorem Filter.Tendsto.iInter_insert_image_Ici {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    (⋂ m : ℕ, insert x (u '' Ici m)) = {x} := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (subset_iInter fun _ ↦ singleton_subset_iff.mpr (Or.inl rfl))
  rw [mem_singleton_iff]
  by_contra hzx
  obtain ⟨U, V, hUo, _, hxU, hzV, hdisj⟩ := t2_separation (Ne.symm hzx)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hu (hUo.mem_nhds hxU))
  rcases mem_iInter.mp hz M with hzeq | ⟨k, hkM, hzuk⟩
  · exact hzx hzeq
  · exact Set.disjoint_left.mp hdisj (hM k hkM) (hzuk ▸ hzV)

/-- Bundled intersection identity: in a Hausdorff space, the Cantor intersection of
`hu.tailNonemptyCompacts` is the singleton `{x}`. -/
@[simp] theorem Filter.Tendsto.iInter_tailNonemptyCompacts {X : Type*} [TopologicalSpace X]
    [T2Space X] {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    TopologicalSpace.NonemptyCompacts.iInter hu.tailNonemptyCompacts
        hu.antitone_tailNonemptyCompacts = {x} := by
  ext z; simp [hu.iInter_insert_image_Ici]

end SeqCompactAndTails

/-! ### 4. The Jachymski--Gajek--Pokarowski Continuity Theorem -/

namespace TopologicalSpace

section JachymskiContinuity

private lemma continuous_of_tail_compact_closed_image_and_iInter {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SequentialSpace X] [T2Space X]
    [CountablyCompactSpace Y] [SequentialSpace Y] {f : X → Y}
    (him : ∀ K : Set X, IsCompact K → K.Nonempty → IsClosed (f '' K))
    (hinter : ∀ K : ℕ → Set X, (∀ n, IsCompact (K n)) → (∀ n, (K n).Nonempty) →
      Antitone K → f '' (⋂ n, K n) = ⋂ n, f '' K n) : Continuous f := by
  rw [continuous_iff_seqContinuous]
  intro xseq x hx
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨V, hVo, hfxV, hnot_ev⟩ := hnot
  obtain ⟨φ, hφ_mono, hφV⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hnot_ev)
  obtain ⟨y, ψ, hψ_mono, hy_lim⟩ := SeqCompactSpace.tendsto_subseq (fun k ↦ f (xseq (φ k)))
  have hy_notV : y ∈ Vᶜ := hVo.isClosed_compl.isSeqClosed (fun j ↦ hφV (ψ j)) hy_lim
  have hy_ne : y ≠ f x := fun heq ↦ hy_notV (heq ▸ hfxV)
  let u : ℕ → X := fun j ↦ xseq (φ (ψ j))
  have hu_lim : Tendsto u atTop (𝓝 x) := hx.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  let C : ℕ → Set X := fun m ↦ insert x (u '' Ici m)
  have hy_mem : y ∈ ⋂ m, f '' C m := mem_iInter.mpr fun m ↦
    (him (C m) (hu_lim.isCompact_insert_image_Ici m) (insert_nonempty x _)).isSeqClosed
      (fun k ↦ mem_image_of_mem f (Or.inr ⟨k + m, Nat.le_add_left m k, rfl⟩))
      (hy_lim.comp (tendsto_add_atTop_nat m))
  rw [← hinter C hu_lim.isCompact_insert_image_Ici (fun _ ↦ insert_nonempty x _)
      (fun _ _ hmn ↦ insert_subset_insert (image_mono (Ici_subset_Ici.mpr hmn))),
    hu_lim.iInter_insert_image_Ici, image_singleton, mem_singleton_iff] at hy_mem
  exact hy_ne hy_mem

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CountablyCompactSpace X] [SequentialSpace X] [T2Space X]
  [CountablyCompactSpace Y] [SequentialSpace Y] [T2Space Y] {f : X → Y}

/-- **Jachymski--Gajek--Pokarowski Continuity Theorem** (raw set formulation): for countably
compact, sequential, Hausdorff spaces $X$ and $Y$ and any map $f : X \to Y$, the following four
conditions are equivalent: (1) $f$ is continuous; (2) $f$ maps nonempty closed sets to closed sets
and has closed fibres; (3) $f$ maps nonempty closed sets to closed sets and commutes with
decreasing sequences of nonempty closed sets; (4) $f$ maps nonempty compact sets to compact sets
and commutes with decreasing sequences of nonempty compact sets. -/
theorem continuous_tfae_of_countablyCompact_sequential :
    [Continuous f,
      (∀ A : Set X, IsClosed A → A.Nonempty → IsClosed (f '' A)) ∧
        ∀ y : Y, IsClosed (f ⁻¹' {y}),
      (∀ A : Set X, IsClosed A → A.Nonempty → IsClosed (f '' A)) ∧
        ∀ A : ℕ → Set X, (∀ n, IsClosed (A n)) → (∀ n, (A n).Nonempty) → Antitone A →
          f '' (⋂ n, A n) = ⋂ n, f '' A n,
      (∀ A : Set X, IsCompact A → A.Nonempty → IsCompact (f '' A)) ∧
        ∀ A : ℕ → Set X, (∀ n, IsCompact (A n)) → (∀ n, (A n).Nonempty) → Antitone A →
          f '' (⋂ n, A n) = ⋂ n, f '' A n].TFAE := by
  tfae_have 1 → 2 := fun hf ↦
    ⟨fun A hA _ ↦ hf.isClosed_image_of_countablyCompact_sequential hA,
      fun y ↦ isClosed_singleton.preimage hf⟩
  tfae_have 2 → 3 := by
    rintro ⟨him, hfib⟩
    refine ⟨him, fun A hAcl _ hAanti ↦ Subset.antisymm (image_iInter_subset A f) fun y hy ↦ ?_⟩
    let B : ℕ → Set X := fun n ↦ A n ∩ f ⁻¹' {y}
    have hB_ne : ∀ n, (B n).Nonempty := fun n ↦
      let ⟨x, hxA, hfx⟩ := mem_iInter.mp hy n; ⟨x, hxA, hfx⟩
    obtain ⟨x, hx⟩ := countablyCompactSpace_iff_nested_closed_iInter_nonempty.mp inferInstance
      B hB_ne (fun n ↦ (hAcl n).inter (hfib y))
      (fun n ↦ inter_subset_inter_left _ (hAanti (Nat.le_succ n)))
    exact ⟨x, mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).1, (mem_iInter.mp hx 0).2⟩
  tfae_have 3 → 4 := by
    rintro ⟨him, hinter⟩
    have hf : Continuous f := continuous_of_tail_compact_closed_image_and_iInter
      (fun K hK hKne ↦ him K hK.isClosed hKne)
      (fun K hK hKne hKanti ↦ hinter K (fun n ↦ (hK n).isClosed) hKne hKanti)
    exact ⟨fun A hA _ ↦ hA.image hf,
      fun A hA hAne hAanti ↦ hinter A (fun n ↦ (hA n).isClosed) hAne hAanti⟩
  tfae_have 4 → 1 := fun ⟨him, hinter⟩ ↦
    continuous_of_tail_compact_closed_image_and_iInter
      (fun K hK hKne ↦ (him K hK hKne).isClosed) hinter
  tfae_finish

/-- **Jachymski--Gajek--Pokarowski Continuity Theorem** (bundled hyperspace formulation on
`NonemptyCloseds` and `NonemptyCompacts`): for countably compact, sequential, Hausdorff spaces $X$
and $Y$ and any map $f : X \to Y$, continuity of $f$ is equivalent to (2) closed-set image lifting
plus closed fibres, (3) closed-set image lifting plus commutation with decreasing sequences in
`NonemptyCloseds X`, and (4) compact-set image lifting plus commutation with decreasing sequences
in `NonemptyCompacts X`. -/
theorem continuous_bundled_tfae_of_countablyCompact_sequential :
    [Continuous f,
      (∀ A : NonemptyCloseds X, ∃ B : NonemptyCloseds Y, (B : Set Y) = f '' A) ∧
        ∀ y : Y, IsClosed (f ⁻¹' {y}),
      (∀ A : NonemptyCloseds X, ∃ B : NonemptyCloseds Y, (B : Set Y) = f '' A) ∧
        ∀ A : ℕ → NonemptyCloseds X, Antitone A →
          f '' (⋂ n, (A n : Set X)) = ⋂ n, f '' (A n : Set X),
      (∀ A : NonemptyCompacts X, ∃ B : NonemptyCompacts Y, (B : Set Y) = f '' A) ∧
        ∀ A : ℕ → NonemptyCompacts X, Antitone A →
          f '' (⋂ n, (A n : Set X)) = ⋂ n, f '' (A n : Set X)].TFAE := by
  have him_cl : (∀ A : NonemptyCloseds X, ∃ B : NonemptyCloseds Y, (B : Set Y) = f '' A) ↔
      ∀ A : Set X, IsClosed A → A.Nonempty → IsClosed (f '' A) :=
    ⟨fun h A hAcl hAne ↦ let ⟨B, hB⟩ := h ⟨⟨A, hAcl⟩, hAne⟩; hB ▸ B.isClosed,
      fun h A ↦ ⟨⟨⟨f '' A, h A A.isClosed A.nonempty⟩, A.nonempty.image f⟩, rfl⟩⟩
  have him_co : (∀ A : NonemptyCompacts X, ∃ B : NonemptyCompacts Y, (B : Set Y) = f '' A) ↔
      ∀ A : Set X, IsCompact A → A.Nonempty → IsCompact (f '' A) :=
    ⟨fun h A hAco hAne ↦ let ⟨B, hB⟩ := h ⟨⟨A, hAco⟩, hAne⟩; hB ▸ B.isCompact,
      fun h A ↦ ⟨⟨⟨f '' A, h A A.isCompact A.nonempty⟩, A.nonempty.image f⟩, rfl⟩⟩
  have hint_cl : (∀ A : ℕ → NonemptyCloseds X, Antitone A →
        f '' (⋂ n, (A n : Set X)) = ⋂ n, f '' (A n : Set X)) ↔
      ∀ A : ℕ → Set X, (∀ n, IsClosed (A n)) → (∀ n, (A n).Nonempty) → Antitone A →
        f '' (⋂ n, A n) = ⋂ n, f '' A n :=
    ⟨fun h A hAcl hAne hAa ↦ h (fun n ↦ ⟨⟨A n, hAcl n⟩, hAne n⟩) hAa,
      fun h A hAa ↦ h (fun n ↦ A n) (fun n ↦ (A n).isClosed) (fun n ↦ (A n).nonempty) hAa⟩
  have hint_co : (∀ A : ℕ → NonemptyCompacts X, Antitone A →
        f '' (⋂ n, (A n : Set X)) = ⋂ n, f '' (A n : Set X)) ↔
      ∀ A : ℕ → Set X, (∀ n, IsCompact (A n)) → (∀ n, (A n).Nonempty) → Antitone A →
        f '' (⋂ n, A n) = ⋂ n, f '' A n :=
    ⟨fun h A hAco hAne hAa ↦ h (fun n ↦ ⟨⟨A n, hAco n⟩, hAne n⟩) hAa,
      fun h A hAa ↦ h (fun n ↦ A n) (fun n ↦ (A n).isCompact) (fun n ↦ (A n).nonempty) hAa⟩
  tfae_have 1 ↔ 2 := by rw [him_cl]; exact continuous_tfae_of_countablyCompact_sequential.out 1 2
  tfae_have 1 ↔ 3 := by
    rw [him_cl, hint_cl]; exact continuous_tfae_of_countablyCompact_sequential.out 1 3
  tfae_have 1 ↔ 4 := by
    rw [him_co, hint_co]; exact continuous_tfae_of_countablyCompact_sequential.out 1 4
  tfae_finish

/-- Pairwise equivalence (a) $\leftrightarrow$ (b) in raw set form. -/
theorem continuous_iff_isClosed_image_and_isClosed_fiber :
    Continuous f ↔
      (∀ A : Set X, IsClosed A → A.Nonempty → IsClosed (f '' A)) ∧
        ∀ y : Y, IsClosed (f ⁻¹' {y}) :=
  continuous_tfae_of_countablyCompact_sequential.out 1 2

/-- Pairwise equivalence (a) $\leftrightarrow$ (c) in raw set form. -/
theorem continuous_iff_isClosed_image_and_antitone_closed_iInter :
    Continuous f ↔
      (∀ A : Set X, IsClosed A → A.Nonempty → IsClosed (f '' A)) ∧
        ∀ A : ℕ → Set X, (∀ n, IsClosed (A n)) → (∀ n, (A n).Nonempty) → Antitone A →
          f '' (⋂ n, A n) = ⋂ n, f '' A n :=
  continuous_tfae_of_countablyCompact_sequential.out 1 3

/-- Pairwise equivalence (a) $\leftrightarrow$ (d) in raw set form. -/
theorem continuous_iff_isCompact_image_and_antitone_compact_iInter :
    Continuous f ↔
      (∀ A : Set X, IsCompact A → A.Nonempty → IsCompact (f '' A)) ∧
        ∀ A : ℕ → Set X, (∀ n, IsCompact (A n)) → (∀ n, (A n).Nonempty) → Antitone A →
          f '' (⋂ n, A n) = ⋂ n, f '' A n :=
  continuous_tfae_of_countablyCompact_sequential.out 1 4

/-- Pairwise equivalence (a) $\leftrightarrow$ (b) in bundled `NonemptyCloseds` form. -/
theorem continuous_iff_nonemptyCloseds_and_isClosed_fiber :
    Continuous f ↔
      (∀ A : NonemptyCloseds X, ∃ B : NonemptyCloseds Y, (B : Set Y) = f '' A) ∧
        ∀ y : Y, IsClosed (f ⁻¹' {y}) :=
  continuous_bundled_tfae_of_countablyCompact_sequential.out 1 2

/-- Pairwise equivalence (a) $\leftrightarrow$ (c) in bundled `NonemptyCloseds` form. -/
theorem continuous_iff_nonemptyCloseds_and_antitone_iInter :
    Continuous f ↔
      (∀ A : NonemptyCloseds X, ∃ B : NonemptyCloseds Y, (B : Set Y) = f '' A) ∧
        ∀ A : ℕ → NonemptyCloseds X, Antitone A →
          f '' (⋂ n, (A n : Set X)) = ⋂ n, f '' (A n : Set X) :=
  continuous_bundled_tfae_of_countablyCompact_sequential.out 1 3

/-- Pairwise equivalence (a) $\leftrightarrow$ (d) in bundled `NonemptyCompacts` form. -/
theorem continuous_iff_nonemptyCompacts_and_antitone_iInter :
    Continuous f ↔
      (∀ A : NonemptyCompacts X, ∃ B : NonemptyCompacts Y, (B : Set Y) = f '' A) ∧
        ∀ A : ℕ → NonemptyCompacts X, Antitone A →
          f '' (⋂ n, (A n : Set X)) = ⋂ n, f '' (A n : Set X) :=
  continuous_bundled_tfae_of_countablyCompact_sequential.out 1 4

end JachymskiContinuity

/-! ### 5. Concrete sharpness counterexamples -/

section Sharpness

/-- Concrete step map on `[0, 1]` sending `0 ↦ 0` and `x ↦ 1` for `0 < x ≤ 1`, witnessing the
indispensability of closed fibres in the closed-image criterion for continuity. -/
noncomputable def unitIntervalStep (x : unitInterval) : unitInterval :=
  by classical exact if x = 0 then 0 else 1

/-- Explicit definitional unfolding of `unitIntervalStep`. -/
lemma unitIntervalStep_def (x : unitInterval) :
    unitIntervalStep x = (by classical exact if x = 0 then 0 else 1) := rfl

@[simp, grind =] theorem unitIntervalStep_zero : unitIntervalStep 0 = 0 := by
  classical simp [unitIntervalStep_def]

@[simp, grind =] theorem unitIntervalStep_of_ne_zero {x : unitInterval} (hx : x ≠ 0) :
    unitIntervalStep x = 1 := by
  classical simp [unitIntervalStep_def, hx]

/-- Every subset of `unitInterval` has finite (hence compact) image under `unitIntervalStep`. -/
theorem isCompact_image_unitIntervalStep (A : Set unitInterval) :
    IsCompact (unitIntervalStep '' A) := by
  refine ((Set.finite_singleton (0 : unitInterval)).insert 1).subset (fun y hy ↦ ?_) |>.isCompact
  rcases hy with ⟨x, _, rfl⟩
  by_cases hx : x = 0
  · rw [hx, unitIntervalStep_zero]; exact Or.inr rfl
  · rw [unitIntervalStep_of_ne_zero hx]; exact Or.inl rfl

/-- Every subset of `unitInterval` has closed image under `unitIntervalStep`. -/
theorem isClosed_image_unitIntervalStep (A : Set unitInterval) :
    IsClosed (unitIntervalStep '' A) := (isCompact_image_unitIntervalStep A).isClosed

private noncomputable def invSuccUnitInterval (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩

private lemma invSuccUnitInterval_ne_zero (n : ℕ) : invSuccUnitInterval n ≠ 0 := by
  intro h0
  have hval : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg Subtype.val h0
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The fibre `unitIntervalStep ⁻¹' {1} = {0}ᶜ` is not closed in `unitInterval`. -/
theorem not_isClosed_fiber_one_unitIntervalStep :
    ¬ IsClosed (unitIntervalStep ⁻¹' {(1 : unitInterval)}) := by
  intro hcl
  have hu_mem : ∀ n, invSuccUnitInterval n ∈ unitIntervalStep ⁻¹' {(1 : unitInterval)} :=
    fun n ↦ by simp [invSuccUnitInterval_ne_zero n]
  have hu_lim : Tendsto invSuccUnitInterval atTop (𝓝 (0 : unitInterval)) :=
    IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have h0_mem := hcl.mem_of_tendsto hu_lim (Eventually.of_forall hu_mem)
  simp at h0_mem

/-- `unitIntervalStep` is not continuous on `unitInterval`. -/
theorem not_continuous_unitIntervalStep : ¬ Continuous unitIntervalStep :=
  fun hf ↦ not_isClosed_fiber_one_unitIntervalStep (isClosed_singleton.preimage hf)

/-- `unitIntervalStep` fails to commute with the decreasing sequence
$A_n = [0, \frac{1}{n + 1}]$ of nonempty closed subsets of `unitInterval`. -/
theorem not_antitone_closed_iInter_unitIntervalStep :
    ∃ A : ℕ → NonemptyCloseds unitInterval, Antitone A ∧
      unitIntervalStep '' (⋂ n, (A n : Set unitInterval)) ≠
        ⋂ n, unitIntervalStep '' (A n : Set unitInterval) := by
  let S : ℕ → Set unitInterval := fun n ↦ {x : unitInterval | (x : ℝ) ≤ 1 / ((n : ℝ) + 1)}
  have hS0 : ∀ n, (0 : unitInterval) ∈ S n := fun n ↦ by
    change (0 : ℝ) ≤ 1 / ((n : ℝ) + 1); positivity
  let A : ℕ → NonemptyCloseds unitInterval := fun n ↦
    ⟨⟨S n, isClosed_le continuous_subtypeVal continuous_const⟩, ⟨0, hS0 n⟩⟩
  have hA_anti : Antitone A := fun m n hmn x (hx : (x : ℝ) ≤ 1 / ((n : ℝ) + 1)) ↦
    show (x : ℝ) ≤ 1 / ((m : ℝ) + 1) from hx.trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  refine ⟨A, hA_anti, fun heq ↦ ?_⟩
  have h1_rhs : (1 : unitInterval) ∈ ⋂ n, unitIntervalStep '' (A n : Set unitInterval) :=
    mem_iInter.mpr fun n ↦ ⟨invSuccUnitInterval n,
      show (invSuccUnitInterval n : ℝ) ≤ 1 / ((n : ℝ) + 1) from le_rfl,
      unitIntervalStep_of_ne_zero (invSuccUnitInterval_ne_zero n)⟩
  rw [← heq] at h1_rhs
  rcases h1_rhs with ⟨x, hx, hfx⟩
  have hx0 : x = 0 := Subtype.ext <| le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ mem_iInter.mp hx n) x.property.1
  rw [hx0, unitIntervalStep_zero] at hfx
  exact zero_ne_one hfx

/-- **Sharpness of closed fibres**: on the compact metric space `unitInterval`, there exists a map
sending every nonempty closed (and compact) set to a nonempty closed (and compact) set whose fibres
are not all closed, which fails to commute with decreasing closed intersections, and which is
discontinuous. -/
theorem exists_closed_image_not_isClosed_fiber_not_continuous_unitInterval :
    ∃ f : unitInterval → unitInterval,
      (∀ A : Set unitInterval, IsClosed A → A.Nonempty → IsClosed (f '' A)) ∧
      (∀ A : Set unitInterval, IsCompact A → A.Nonempty → IsCompact (f '' A)) ∧
      (¬ ∀ y : unitInterval, IsClosed (f ⁻¹' {y})) ∧
      (¬ ∀ A : ℕ → NonemptyCloseds unitInterval, Antitone A →
        f '' (⋂ n, (A n : Set unitInterval)) = ⋂ n, f '' (A n : Set unitInterval)) ∧
      ¬ Continuous f := by
  refine ⟨unitIntervalStep, fun A _ _ ↦ isClosed_image_unitIntervalStep A,
    fun A _ _ ↦ isCompact_image_unitIntervalStep A,
    fun h ↦ not_isClosed_fiber_one_unitIntervalStep (h 1), fun h ↦ ?_,
    not_continuous_unitIntervalStep⟩
  obtain ⟨A, hA_anti, hne⟩ := not_antitone_closed_iInter_unitIntervalStep
  exact hne (h A hA_anti)

/-- **Sharpness of domain countable compactness**: on the sequential Hausdorff non-countably-compact
space `ℝ`, the continuous constant map `fun _ : ℝ ↦ (0 : unitInterval)` sends every nonempty closed
set to `{0} ∈ NonemptyCloseds unitInterval`, yet fails to commute with the decreasing sequence
$A_n = [n, \infty)$ in `NonemptyCloseds ℝ`. -/
theorem exists_continuous_not_antitone_nonemptyCloseds_iInter_real :
    ¬ CountablyCompactSpace ℝ ∧
    ∃ (f : ℝ → unitInterval) (A : ℕ → NonemptyCloseds ℝ),
      Continuous f ∧
      (∀ B : NonemptyCloseds ℝ,
        ∃ C : NonemptyCloseds unitInterval, (C : Set unitInterval) = f '' B) ∧
      Antitone A ∧
      f '' (⋂ n, (A n : Set ℝ)) ≠ ⋂ n, f '' (A n : Set ℝ) := by
  refine ⟨fun hcc ↦ not_compactSpace_iff.mpr inferInstance
      ((Metric.compactSpace_tfae ℝ).out 3 1 |>.mp hcc),
    fun _ ↦ 0, fun n ↦ ⟨⟨Ici (n : ℝ), isClosed_Ici⟩, ⟨n, le_rfl⟩⟩, continuous_const,
    fun B ↦ ⟨NonemptyCloseds.singleton 0, Set.ext fun y ↦
      ⟨fun hy ↦ let ⟨x, hx⟩ := B.nonempty
        ⟨x, hx, by simpa [NonemptyCloseds.mem_singleton] using hy.symm⟩,
       fun ⟨_, _, hy⟩ ↦ by simpa [NonemptyCloseds.mem_singleton] using hy.symm⟩⟩,
    fun _ _ hmn ↦ Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn), fun heq ↦ ?_⟩
  have hemp : (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := Set.ext fun x ↦ by
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt x
  have h0_rhs : (0 : unitInterval) ∈ ⋂ n : ℕ, (fun _ : ℝ ↦ (0 : unitInterval)) '' Ici (n : ℝ) :=
    mem_iInter.mpr fun n ↦ ⟨n, le_rfl, rfl⟩
  have h0_lhs : (0 : unitInterval) ∈
      (fun _ : ℝ ↦ (0 : unitInterval)) '' (⋂ n : ℕ, Ici (n : ℝ)) := heq.symm ▸ h0_rhs
  rw [hemp, image_empty] at h0_lhs
  exact h0_lhs

end Sharpness

end TopologicalSpace

end
