module

public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Order.Partition.Finpartition

/-!
# Transversal Coalitions, Partitions, and Coalition Graphs

Reusable theory of transversal coalitions, transversal coalition partitions (`trc`-partitions),
transversal coalition numbers $C_\tau(H)$, and transversal coalition graphs $TCG(H, \pi)$ for
Mathlib's set-based simple hypergraphs `Hypergraph V` (and via `toHypergraph` for
`TauCeti.UniformHypergraph r V`), following Henning and Yeo (*Transversal coalitions in
hypergraphs*, *Discrete Math.* 348(2), 2025).

## Main declarations

- **Transversal coalitions**: `Hypergraph.IsTransversalCoalition`,
  `Hypergraph.isTransversalCoalition_def`, `Hypergraph.isTransversalCoalition_iff`,
  `Hypergraph.IsTransversalCoalition.disjoint_sets`,
  `Hypergraph.IsTransversalCoalition.not_isVertexCover_left`,
  `Hypergraph.IsTransversalCoalition.not_isVertexCover_right`,
  `Hypergraph.IsTransversalCoalition.isVertexCover_union`,
  `Hypergraph.IsTransversalCoalition.symm`, `Hypergraph.IsTransversalCoalition.ne`,
  `Hypergraph.IsTransversalCoalition.nonempty_left`,
  `Hypergraph.IsTransversalCoalition.nonempty_right`,
  `Hypergraph.Iso.isVertexCover_mapSet_iff`,
  `Hypergraph.Iso.isTransversalCoalition_mapSet_iff`.
- **Transversal coalition partitions (`trc`-partitions) & existence**:
  `Hypergraph.Iso.mapFinpartition`, `Hypergraph.Iso.mem_parts_mapFinpartition_iff`,
  `Hypergraph.Iso.card_parts_mapFinpartition`, `Hypergraph.Iso.symm_mapFinpartition`,
  `Hypergraph.IsTransversalCoalitionPartition`,
  `Hypergraph.isTransversalCoalitionPartition_def`,
  `Hypergraph.isTransversalCoalitionPartition_iff`,
  `Hypergraph.Iso.isTransversalCoalitionPartition_map_iff`,
  `Hypergraph.exists_isTransversalCoalitionPartition_iff`,
  `Hypergraph.exists_isTransversalCoalitionPartition_of_two_le_vertexCoverNum`.
- **Transversal coalition number $C_\tau(H)$ & coalition graphs**:
  `Hypergraph.transversalCoalitionNumber`, `Hypergraph.transversalCoalitionNumber_def`,
  `Hypergraph.exists_isTransversalCoalitionPartition_card_eq`,
  `Hypergraph.card_le_transversalCoalitionNumber`,
  `Hypergraph.transversalCoalitionNumber_le_order`,
  `Hypergraph.one_le_transversalCoalitionNumber`,
  `Hypergraph.two_le_transversalCoalitionNumber`,
  `Hypergraph.Iso.transversalCoalitionNumber_eq`,
  `Hypergraph.transversalCoalitionGraph`,
  `Hypergraph.transversalCoalitionGraph_adj_iff`,
  `Hypergraph.Iso.transversalCoalitionGraphIso`.
- **Obstruction & separation witnesses**: `Hypergraph.witnessTwoEdgesFinThree`,
  `Hypergraph.not_exists_isTransversalCoalitionPartition_witnessTwoEdgesFinThree`,
  `Hypergraph.witnessPairEdgesFinThree`,
  `Hypergraph.not_isTransversalCoalition_overlap_witness`.

## References

* Vrushali Shinde, Lata Kadam, *On the Transversal Coalition in r-Uniform Hypergraphs*,
  arXiv:2603.00664 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section TransversalCoalition

variable {V W : Type*}

/-- Two subsets `A` and `B` of vertices form a **transversal coalition** in `H` if they are
disjoint, neither `A` nor `B` is a vertex cover (transversal) of `H`, and `A ∪ B` is a vertex
cover of `H`. -/
def IsTransversalCoalition (H : Hypergraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ H.IsVertexCover A ∧ ¬ H.IsVertexCover B ∧ H.IsVertexCover (A ∪ B)

/-- Definitional unfolding of `Hypergraph.IsTransversalCoalition`. -/
lemma isTransversalCoalition_def (H : Hypergraph V) (A B : Set V) :
    H.IsTransversalCoalition A B ↔
      Disjoint A B ∧ ¬ H.IsVertexCover A ∧ ¬ H.IsVertexCover B ∧ H.IsVertexCover (A ∪ B) :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsTransversalCoalition`. -/
@[simp, grind =]
theorem isTransversalCoalition_iff {H : Hypergraph V} {A B : Set V} :
    H.IsTransversalCoalition A B ↔
      Disjoint A B ∧ ¬ H.IsVertexCover A ∧ ¬ H.IsVertexCover B ∧ H.IsVertexCover (A ∪ B) :=
  Iff.rfl

/-- The two sets in a transversal coalition are disjoint. -/
theorem IsTransversalCoalition.disjoint_sets {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : Disjoint A B :=
  h.1

/-- The left partner of a transversal coalition is not a vertex cover. -/
theorem IsTransversalCoalition.not_isVertexCover_left {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : ¬ H.IsVertexCover A :=
  h.2.1

/-- The right partner of a transversal coalition is not a vertex cover. -/
theorem IsTransversalCoalition.not_isVertexCover_right {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : ¬ H.IsVertexCover B :=
  h.2.2.1

/-- The union of two transversal coalition partners is a vertex cover. -/
theorem IsTransversalCoalition.isVertexCover_union {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : H.IsVertexCover (A ∪ B) :=
  h.2.2.2

/-- Symmetry of `Hypergraph.IsTransversalCoalition`. -/
theorem IsTransversalCoalition.symm {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : H.IsTransversalCoalition B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, Set.union_comm A B ▸ h.2.2.2⟩

/-- Transversal coalition partners are distinct. -/
theorem IsTransversalCoalition.ne {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : A ≠ B := by
  intro heq; subst heq; exact h.2.1 (by simpa using h.2.2.2)

/-- The left partner of a transversal coalition is nonempty. -/
theorem IsTransversalCoalition.nonempty_left {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : A.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact h.2.2.1 (by simpa [hemp] using h.2.2.2)

/-- The right partner of a transversal coalition is nonempty. -/
theorem IsTransversalCoalition.nonempty_right {H : Hypergraph V} {A B : Set V}
    (h : H.IsTransversalCoalition A B) : B.Nonempty :=
  h.symm.nonempty_left

/-- A hypergraph isomorphism preserves vertex covers under `Iso.mapSet`. -/
@[simp, grind =]
theorem Iso.isVertexCover_mapSet_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {T : Set V} : H₂.IsVertexCover (φ.mapSet T) ↔ H₁.IsVertexCover T := by
  constructor
  · intro hcov e he
    obtain ⟨w, hwE, hwT⟩ := hcov (φ.mapSet e) (φ.mapSet_mem_edgeSet he)
    obtain ⟨hwV, hwe⟩ := φ.mem_mapSet_iff.mp hwE
    obtain ⟨_, hwT'⟩ := φ.mem_mapSet_iff.mp hwT
    exact ⟨(φ.toEquiv.symm ⟨w, hwV⟩ : V), hwe, hwT'⟩
  · intro hcov f hf
    obtain ⟨w, hwE, hwT⟩ := hcov (φ.symm.mapSet f) (φ.symm_mapSet_mem_edgeSet hf)
    obtain ⟨hwV, hwf⟩ := φ.symm.mem_mapSet_iff.mp hwE
    let y : V(H₂) := φ.toEquiv ⟨w, hwV⟩
    refine ⟨y, hwf, ?_⟩
    rw [φ.mem_mapSet_iff]
    exact ⟨y.property, by simpa [y] using hwT⟩

/-- A hypergraph isomorphism preserves transversal coalitions of vertex subsets of `V(H₁)`. -/
theorem Iso.isTransversalCoalition_mapSet_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {A B : Set V} (hA : A ⊆ V(H₁)) :
    H₂.IsTransversalCoalition (φ.mapSet A) (φ.mapSet B) ↔ H₁.IsTransversalCoalition A B := by
  have hunion : φ.mapSet A ∪ φ.mapSet B = φ.mapSet (A ∪ B) := by
    ext w; simp [φ.mem_mapSet_iff, exists_or]
  simp only [isTransversalCoalition_iff, hunion, φ.isVertexCover_mapSet_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hdisj
    refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
    have hxV : x ∈ V(H₁) := hA hxA
    let u : V(H₁) := ⟨x, hxV⟩
    exact Set.disjoint_left.mp hdisj
      ((φ.apply_mem_mapSet_iff (u := u)).mpr hxA)
      ((φ.apply_mem_mapSet_iff (u := u)).mpr hxB)
  · intro hdisj
    refine Set.disjoint_left.mpr fun w hwA hwB ↦ ?_
    obtain ⟨_, hwa⟩ := φ.mem_mapSet_iff.mp hwA
    obtain ⟨_, hwb⟩ := φ.mem_mapSet_iff.mp hwB
    exact Set.disjoint_left.mp hdisj hwa hwb

end TransversalCoalition

section PartitionAndNumber

variable {V W : Type*}

private noncomputable def mapIsoFinset [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) (A : Finset V) : Finset W := by
  classical
  exact (A.subtype (· ∈ V(H₁))).image (fun v ↦ (φ.toEquiv v : W))

private lemma mem_mapIsoFinset_iff [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {A : Finset V} {w : W} :
    w ∈ mapIsoFinset φ A ↔ ∃ hw : w ∈ V(H₂), (φ.toEquiv.symm ⟨w, hw⟩ : V) ∈ A := by
  classical
  simp only [mapIsoFinset, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
  constructor
  · rintro ⟨v, hvV, hvA, rfl⟩
    refine ⟨(φ.toEquiv ⟨v, hvV⟩).property, ?_⟩
    simpa using hvA
  · rintro ⟨hw, hmem⟩
    let v := φ.toEquiv.symm ⟨w, hw⟩
    exact ⟨v.val, v.property, hmem, congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hw⟩)⟩

private lemma coe_mapIsoFinset_eq [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {A : Finset V} :
    ((mapIsoFinset φ A : Finset W) : Set W) = φ.mapSet (A : Set V) := by
  ext w
  rw [Finset.mem_coe, mem_mapIsoFinset_iff, φ.mem_mapSet_iff]
  rfl

private lemma mapIsoFinset_symm_map [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {A : Finset V} (hA : (A : Set V) ⊆ V(H₁)) :
    mapIsoFinset φ.symm (mapIsoFinset φ A) = A := by
  ext v
  rw [mem_mapIsoFinset_iff]
  refine ⟨fun ⟨hv, hmem⟩ ↦ ?_, fun hvA ↦ ⟨hA hvA, ?_⟩⟩
  · rw [mem_mapIsoFinset_iff] at hmem
    obtain ⟨_, hmem'⟩ := hmem
    simpa using hmem'
  · rw [mem_mapIsoFinset_iff]
    exact ⟨(φ.toEquiv ⟨v, hA hvA⟩).property, by simpa using hvA⟩

private lemma card_mapIsoFinset [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {A : Finset V} (hA : (A : Set V) ⊆ V(H₁)) :
    (mapIsoFinset φ A).card = A.card := by
  classical
  rw [mapIsoFinset, Finset.card_image_of_injective]
  · simp only [Finset.card_subtype]
    rw [Finset.filter_true_of_mem fun v hv ↦ hA hv]
  · intro x y hxy
    exact Subtype.ext (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext hxy)))

private lemma mapIsoFinset_injOn [DecidableEq W] {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) :
    Set.InjOn (mapIsoFinset φ) {A : Finset V | (A : Set V) ⊆ V(H₁)} := by
  classical
  intro A₁ hA₁ A₂ hA₂ heq
  have h1 := mapIsoFinset_symm_map φ hA₁
  have h2 := mapIsoFinset_symm_map φ hA₂
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Transport a vertex partition `π` of `s₁` (`(s₁ : Set V) = V(H₁)`) along a hypergraph
isomorphism `φ : H₁.Iso H₂` to a partition of `s₂` (`(s₂ : Set W) = V(H₂)`). -/
noncomputable def Iso.mapFinpartition [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    (π : Finpartition s₁) : Finpartition s₂ where
  parts := π.parts.image (mapIsoFinset φ)
  supIndep := by
    classical
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun heq ↦ hXY (by rw [heq])
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rw [mem_mapIsoFinset_iff] at hwA hwB
    obtain ⟨hwV, hwa⟩ := hwA
    obtain ⟨_, hwb⟩ := hwB
    exact Finset.disjoint_left.mp (π.disjoint hA hB hAB) hwa hwb
  sup_parts := by
    classical
    ext w
    rw [Finset.mem_sup]
    simp only [Finset.mem_image, id_eq, exists_exists_and_eq_and]
    constructor
    · rintro ⟨A, _, hwA⟩
      obtain ⟨hwV, _⟩ := (mem_mapIsoFinset_iff φ).mp hwA
      exact Finset.mem_coe.mp (hs₂ ▸ hwV)
    · intro hw2
      have hwV : w ∈ V(H₂) := hs₂ ▸ Finset.mem_coe.mpr hw2
      let v : V(H₁) := φ.toEquiv.symm ⟨w, hwV⟩
      have hv1 : v.val ∈ s₁ := Finset.mem_coe.mp (hs₁.symm ▸ v.property)
      obtain ⟨A, hA, hvA⟩ := π.exists_mem hv1
      exact ⟨A, hA, (mem_mapIsoFinset_iff φ).mpr ⟨hwV, hvA⟩⟩
  bot_notMem := by
    classical
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨A, hA, hemp⟩
    have hAsub : (A : Set V) ⊆ V(H₁) := hs₁ ▸ Finset.coe_subset.mpr (π.le hA)
    have hcard := card_mapIsoFinset φ hAsub
    rw [hemp, Finset.card_empty] at hcard
    exact π.ne_empty hA (Finset.card_eq_zero.mp hcard.symm)

private lemma Iso.parts_mapFinpartition [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    (π : Finpartition s₁) :
    (φ.mapFinpartition hs₁ hs₂ π).parts = π.parts.image (mapIsoFinset φ) := rfl

/-- Membership characterization for the parts of `Iso.mapFinpartition` in terms of `Iso.mapSet`. -/
@[simp]
theorem Iso.mem_parts_mapFinpartition_iff [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    (π : Finpartition s₁) (B : Finset W) :
    B ∈ (φ.mapFinpartition hs₁ hs₂ π).parts ↔
      ∃ A ∈ π.parts, (B : Set W) = φ.mapSet (A : Set V) := by
  rw [Iso.parts_mapFinpartition, Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, coe_mapIsoFinset_eq φ⟩
  · rintro ⟨A, hA, hB⟩
    refine ⟨A, hA, Finset.coe_injective ?_⟩
    rw [coe_mapIsoFinset_eq, hB]

/-- Mapping a partition along a hypergraph isomorphism preserves the number of parts. -/
theorem Iso.card_parts_mapFinpartition [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    (π : Finpartition s₁) :
    (φ.mapFinpartition hs₁ hs₂ π).parts.card = π.parts.card := by
  classical
  rw [Iso.parts_mapFinpartition, Finset.card_image_of_injOn]
  intro A₁ hA₁ A₂ hA₂ heq
  exact mapIsoFinset_injOn φ (hs₁ ▸ Finset.coe_subset.mpr (π.le hA₁))
    (hs₁ ▸ Finset.coe_subset.mpr (π.le hA₂)) heq

/-- Mapping a partition forward along `φ` and back along `φ.symm` recovers the original
partition. -/
theorem Iso.symm_mapFinpartition [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    (π : Finpartition s₁) :
    φ.symm.mapFinpartition hs₂ hs₁ (φ.mapFinpartition hs₁ hs₂ π) = π := by
  classical
  ext B
  simp only [Iso.parts_mapFinpartition, Finset.mem_image]
  refine ⟨?_, fun hB ↦ ⟨mapIsoFinset φ B, ⟨B, hB, rfl⟩,
    mapIsoFinset_symm_map φ (hs₁ ▸ Finset.coe_subset.mpr (π.le hB))⟩⟩
  rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  rwa [mapIsoFinset_symm_map φ (hs₁ ▸ Finset.coe_subset.mpr (π.le hA))]

/-- A finite vertex partition `π` of `s` (`(s : Set V) = V(H)`) is a **transversal coalition
partition** (`trc`-partition) of `H` if `(s : Set V) = V(H)`, every vertex-cover part of `π` is a
singleton, and every non-vertex-cover part of `π` forms a transversal coalition with some part of
`π`. -/
def IsTransversalCoalitionPartition (H : Hypergraph V) [DecidableEq V]
    {s : Finset V} (π : Finpartition s) : Prop :=
  (s : Set V) = V(H) ∧
  (∀ A ∈ π.parts, H.IsVertexCover (A : Set V) → A.card = 1) ∧
  (∀ A ∈ π.parts, ¬ H.IsVertexCover (A : Set V) →
    ∃ B ∈ π.parts, H.IsTransversalCoalition (A : Set V) (B : Set V))

/-- Definitional unfolding of `Hypergraph.IsTransversalCoalitionPartition`. -/
lemma isTransversalCoalitionPartition_def (H : Hypergraph V) [DecidableEq V]
    {s : Finset V} (π : Finpartition s) :
    H.IsTransversalCoalitionPartition π ↔
      (s : Set V) = V(H) ∧
      (∀ A ∈ π.parts, H.IsVertexCover (A : Set V) → A.card = 1) ∧
      (∀ A ∈ π.parts, ¬ H.IsVertexCover (A : Set V) →
        ∃ B ∈ π.parts, H.IsTransversalCoalition (A : Set V) (B : Set V)) :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsTransversalCoalitionPartition`. -/
@[simp, grind =]
theorem isTransversalCoalitionPartition_iff {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} {π : Finpartition s} :
    H.IsTransversalCoalitionPartition π ↔
      (s : Set V) = V(H) ∧
      (∀ A ∈ π.parts, H.IsVertexCover (A : Set V) → A.card = 1) ∧
      (∀ A ∈ π.parts, ¬ H.IsVertexCover (A : Set V) →
        ∃ B ∈ π.parts, H.IsTransversalCoalition (A : Set V) (B : Set V)) :=
  Iff.rfl

theorem IsTransversalCoalitionPartition.vertexSet_eq {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} {π : Finpartition s} (hπ : H.IsTransversalCoalitionPartition π) :
    (s : Set V) = V(H) :=
  hπ.1

theorem IsTransversalCoalitionPartition.card_eq_one_of_isVertexCover {H : Hypergraph V}
    [DecidableEq V] {s : Finset V} {π : Finpartition s}
    (hπ : H.IsTransversalCoalitionPartition π) {A : Finset V} (hA : A ∈ π.parts)
    (hcov : H.IsVertexCover (A : Set V)) : A.card = 1 :=
  hπ.2.1 A hA hcov

theorem IsTransversalCoalitionPartition.exists_isTransversalCoalition {H : Hypergraph V}
    [DecidableEq V] {s : Finset V} {π : Finpartition s}
    (hπ : H.IsTransversalCoalitionPartition π) {A : Finset V} (hA : A ∈ π.parts)
    (hncov : ¬ H.IsVertexCover (A : Set V)) :
    ∃ B ∈ π.parts, H.IsTransversalCoalition (A : Set V) (B : Set V) :=
  hπ.2.2 A hA hncov

private lemma isTransversalCoalitionPartition_map_imp [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    {π : Finpartition s₁} (hπ : H₁.IsTransversalCoalitionPartition π) :
    H₂.IsTransversalCoalitionPartition (φ.mapFinpartition hs₁ hs₂ π) := by
  classical
  refine ⟨hs₂, fun B hB hcovB ↦ ?_, fun B hB hncovB ↦ ?_⟩
  · rw [Iso.parts_mapFinpartition, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    have hAsub : (A : Set V) ⊆ V(H₁) := hs₁ ▸ Finset.coe_subset.mpr (π.le hA)
    rw [coe_mapIsoFinset_eq (φ := φ), φ.isVertexCover_mapSet_iff] at hcovB
    rw [card_mapIsoFinset φ hAsub]
    exact hπ.2.1 A hA hcovB
  · rw [Iso.parts_mapFinpartition, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    have hAsub : (A : Set V) ⊆ V(H₁) := hs₁ ▸ Finset.coe_subset.mpr (π.le hA)
    rw [coe_mapIsoFinset_eq (φ := φ), φ.isVertexCover_mapSet_iff] at hncovB
    obtain ⟨C, hC, hcoal⟩ := hπ.2.2 A hA hncovB
    refine ⟨mapIsoFinset φ C,
      (Iso.parts_mapFinpartition φ hs₁ hs₂ π).symm ▸ Finset.mem_image_of_mem _ hC, ?_⟩
    rw [coe_mapIsoFinset_eq (φ := φ), coe_mapIsoFinset_eq (φ := φ)]
    exact (φ.isTransversalCoalition_mapSet_iff hAsub).mpr hcoal

/-- A hypergraph isomorphism preserves and reflects `trc`-partitions. -/
theorem Iso.isTransversalCoalitionPartition_map_iff [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    (π : Finpartition s₁) :
    H₂.IsTransversalCoalitionPartition (φ.mapFinpartition hs₁ hs₂ π) ↔
      H₁.IsTransversalCoalitionPartition π :=
  ⟨fun h ↦ by
      simpa [φ.symm_mapFinpartition hs₁ hs₂ π] using
        isTransversalCoalitionPartition_map_imp φ.symm hs₂ hs₁ h,
    isTransversalCoalitionPartition_map_imp φ hs₁ hs₂⟩

private lemma merge_finpartition_exists [DecidableEq V] {s : Finset V} (σ : Finpartition s)
    {A B : Finset V} (hA : A ∈ σ.parts) (hB : B ∈ σ.parts) (hAB : A ≠ B) :
    ∃ σ' : Finpartition s,
      σ'.parts = insert (A ∪ B) ((σ.parts.erase A).erase B) ∧ σ'.parts.card < σ.parts.card := by
  have hdisjAB : Disjoint A B := σ.disjoint hA hB hAB
  have hneA : A.Nonempty := σ.nonempty_of_mem_parts hA
  have hnot : A ∪ B ∉ (σ.parts.erase A).erase B := by
    intro hmem
    have hmem' : A ∪ B ∈ σ.parts := Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem)
    have hne : A ∪ B ≠ A := fun heq ↦ σ.ne_empty hB <| by
      simpa [Finset.inter_eq_right.mpr (heq ▸ Finset.subset_union_right)] using
        Finset.disjoint_iff_inter_eq_empty.mp hdisjAB
    have hdisj : Disjoint (A ∪ B) A := σ.disjoint hmem' hA hne
    exact hneA.ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
      (Finset.disjoint_left.mp hdisj) (Finset.mem_union_left B hx) hx)
  refine ⟨{
    parts := insert (A ∪ B) ((σ.parts.erase A).erase B)
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro X hX Y hY hXY
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase,
        ne_eq] at hX hY
      rcases hX with rfl | ⟨hXB, hXA, hXσ⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hYσ⟩
      · exact absurd rfl hXY
      · exact Finset.disjoint_union_left.mpr
          ⟨σ.disjoint hA hYσ (Ne.symm hYA), σ.disjoint hB hYσ (Ne.symm hYB)⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨σ.disjoint hXσ hA hXA, σ.disjoint hXσ hB hXB⟩
      · exact σ.disjoint hXσ hYσ hXY
    sup_parts := by
      rw [Finset.sup_insert, id_eq]
      have hB' : B ∈ σ.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
      have hsupB : B ∪ ((σ.parts.erase A).erase B).sup id = (σ.parts.erase A).sup id := by
        simpa [id_eq] using (Finset.sup_insert (s := (σ.parts.erase A).erase B) (b := B)
          (f := id)).symm.trans (by rw [Finset.insert_erase hB'])
      have hsupA : A ∪ (σ.parts.erase A).sup id = s := by
        simpa [id_eq] using (Finset.sup_insert (s := σ.parts.erase A) (b := A)
          (f := id)).symm.trans (by rw [Finset.insert_erase hA, σ.sup_parts])
      change (A ∪ B) ∪ ((σ.parts.erase A).erase B).sup id = s
      rw [Finset.union_assoc, hsupB, hsupA]
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, ne_eq, not_or, not_and]
      exact ⟨fun heq ↦ hneA.ne_empty (Finset.subset_empty.mp (heq ▸ Finset.subset_union_left)),
        fun _ _ h ↦ σ.bot_notMem h⟩ }, rfl, ?_⟩
  rw [Finset.card_insert_of_notMem hnot]
  have hc1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩)
  have hc2 := Finset.card_erase_add_one hA
  omega

/-- **Henning–Yeo characterization of `trc`-partition existence.** A hypergraph `H` with finite
vertex set `s` (`(s : Set V) = V(H)`) admits a transversal coalition partition if and only if there
is no hyperedge `e ∈ E(H)` with `e ≠ V(H)` that is a subset of every hyperedge in `E(H)`. -/
theorem exists_isTransversalCoalitionPartition_iff {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} (hs : (s : Set V) = V(H)) :
    (∃ π : Finpartition s, H.IsTransversalCoalitionPartition π) ↔
      ¬ ∃ e ∈ E(H), e ≠ V(H) ∧ ∀ f ∈ E(H), e ⊆ f := by
  classical
  constructor
  · rintro ⟨π, -, hsing, hcoal⟩ ⟨e, he, hene, hsub⟩
    have hVsub : ∃ v ∈ V(H), v ∉ e := by
      by_contra hnone
      push Not at hnone
      exact hene (Set.Subset.antisymm (H.subset_vertexSet_of_mem_edgeSet he) hnone)
    obtain ⟨v, hvV, hve⟩ := hVsub
    have hvs : v ∈ s := Finset.mem_coe.mp (hs.symm ▸ hvV)
    obtain ⟨A, hA, hvA⟩ := π.exists_mem hvs
    by_cases hcovA : H.IsVertexCover (A : Set V)
    · have hcard : A.card = 1 := hsing A hA hcovA
      have hAsing : A = {v} := Finset.card_eq_one.mp hcard |> fun ⟨x, hx⟩ ↦ by
        rw [hx, Finset.mem_singleton] at hvA; rw [hx, hvA]
      obtain ⟨w, hwe, hwA⟩ := hcovA e he
      rw [hAsing, Finset.coe_singleton, Set.mem_singleton_iff] at hwA
      exact hve (hwA ▸ hwe)
    · obtain ⟨B, hB, hAB⟩ := hcoal A hA hcovA
      have hcover_f : ∀ T : Set V, (e ∩ T).Nonempty → H.IsVertexCover T :=
        fun T ⟨x, hxe, hxT⟩ f hf ↦ ⟨x, hsub f hf hxe, hxT⟩
      have hAe : ¬ (e ∩ (A : Set V)).Nonempty := fun h ↦ hcovA (hcover_f _ h)
      have hBe : ¬ (e ∩ (B : Set V)).Nonempty := fun h ↦
        hAB.not_isVertexCover_right (hcover_f _ h)
      obtain ⟨x, hxe, hxAB⟩ := hAB.isVertexCover_union e he
      rcases hxAB with hxA | hxB
      · exact hAe ⟨x, hxe, hxA⟩
      · exact hBe ⟨x, hxe, hxB⟩
  · intro hno
    let U : Finset V := s.filter fun u : V ↦ H.IsVertexCover ({u} : Set V)
    let R : Finset V := s \ U
    by_cases hR : R = ∅
    · refine ⟨⊥, hs, fun A hA _ ↦ ?_, fun A hA hnA ↦ ?_⟩
      · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
      · obtain ⟨u, hu, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        have huU : u ∈ U := by
          by_contra hu'
          exact Finset.notMem_empty u (hR ▸ Finset.mem_sdiff.mpr ⟨hu, hu'⟩)
        exact absurd (Finset.mem_filter.mp huU).2 (by simpa using hnA)
    · have hRcov : H.IsVertexCover (R : Set V) := by
        rw [isVertexCover_iff]
        intro e he
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty] at hdisj
        have heU : e ⊆ (U : Set V) := by
          intro x hxe
          have hxs : x ∈ s :=
            Finset.mem_coe.mp (hs.symm ▸ H.mem_vertexSet_of_mem_edgeSet he hxe)
          by_contra hxU
          have hxR : x ∈ (R : Set V) := Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hxs, hxU⟩)
          have hmem : x ∈ e ∩ (R : Set V) := ⟨hxe, hxR⟩
          rw [hdisj] at hmem
          exact hmem
        have hsub_all : ∀ f ∈ E(H), e ⊆ f := fun f hf x hxe ↦ by
          have hxU := Finset.mem_coe.mp (heU hxe)
          obtain ⟨y, hyf, hyx⟩ := (Finset.mem_filter.mp hxU).2 f hf
          rw [Set.mem_singleton_iff] at hyx
          exact hyx ▸ hyf
        have hne_V : e ≠ V(H) := by
          intro heV
          obtain ⟨r, hrR⟩ := Finset.ne_empty_iff_nonempty.mp hR
          have hrV : r ∈ V(H) := hs ▸ Finset.mem_coe.mpr (Finset.sdiff_subset hrR)
          have hrU := heU (heV.symm ▸ hrV)
          exact (Finset.mem_sdiff.mp hrR).2 (Finset.mem_coe.mp hrU)
        exact hno ⟨e, he, hne_V, hsub_all⟩
      let ℱ : Finset (Finpartition R) :=
        Finset.univ.filter fun σ : Finpartition R ↦
          ∀ A ∈ σ.parts, ¬ H.IsVertexCover (A : Set V)
      have hbotℱ : (⊥ : Finpartition R) ∈ ℱ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun A hA ↦ by
          obtain ⟨r, hrR, rfl⟩ := Finpartition.mem_bot_iff.mp hA
          intro hvc
          exact (Finset.mem_sdiff.mp hrR).2
            (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hrR, by simpa using hvc⟩)⟩
      obtain ⟨σ, hσℱ, hσmin⟩ :=
        ℱ.exists_min_image (fun τ : Finpartition R ↦ τ.parts.card) ⟨⊥, hbotℱ⟩
      have hσnondom : ∀ A ∈ σ.parts, ¬ H.IsVertexCover (A : Set V) := (Finset.mem_filter.mp hσℱ).2
      have hσcoal :
          ∀ A ∈ σ.parts, ∃ B ∈ σ.parts, H.IsTransversalCoalition (A : Set V) (B : Set V) := by
        intro A hA; by_contra hnone; push Not at hnone
        have h1 : σ.parts.card ≠ 1 := fun hc ↦ by
          obtain ⟨A', hA'⟩ := Finset.card_eq_one.mp hc
          exact hσnondom A' (by simp [hA']) ((by simpa [hA'] using σ.sup_parts : A' = R) ▸ hRcov)
        have hpos : 0 < σ.parts.card := Finset.card_pos.mpr ⟨A, hA⟩
        obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.parts.card)
        obtain ⟨B, hB, hBA⟩ : ∃ B ∈ σ.parts, B ≠ A :=
          if hXA : X = A then ⟨Y, hY, fun heq ↦ hXY (hXA.trans heq.symm)⟩ else ⟨X, hX, hXA⟩
        obtain ⟨σ', hσ'parts, hσ'lt⟩ := merge_finpartition_exists σ hA hB hBA.symm
        have hσ'ℱ : σ' ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC ↦ by
          rw [hσ'parts, Finset.mem_insert] at hC
          rcases hC with rfl | hC
          · simpa [Finset.coe_union] using fun hABcov ↦
              hnone B hB ⟨Finset.disjoint_coe.mpr (σ.disjoint hA hB hBA.symm),
                hσnondom A hA, hσnondom B hB, hABcov⟩
          · exact hσnondom C (Finset.erase_subset _ _ (Finset.erase_subset _ _ hC))⟩
        exact Nat.not_lt_of_ge (hσmin σ' hσ'ℱ) hσ'lt
      let partOf : Bool → Finset V | true => R | false => U
      let POf : ∀ b : Bool, Finpartition (partOf b) | true => σ | false => ⊥
      let π : Finpartition s :=
        (Finpartition.combine (I := (Finset.univ : Finset Bool)) POf (by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro b₁ _ b₂ _ hb
          cases b₁ <;> cases b₂
          · exact absurd rfl hb
          · exact disjoint_sdiff_self_left.symm
          · exact disjoint_sdiff_self_left
          · exact absurd rfl hb)).copy (by
          rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
            Finset.sup_insert, Finset.sup_singleton]
          exact Finset.sdiff_union_of_subset (Finset.filter_subset _ s))
      have hπmem : ∀ C : Finset V, C ∈ π.parts ↔ C ∈ σ.parts ∨ ∃ u ∈ U, {u} = C := by
        intro C
        simp only [π, Finpartition.copy_parts, Finpartition.combine_parts, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Bool.exists_bool, POf, Finpartition.mem_bot_iff, or_comm]
        exact Iff.rfl
      refine ⟨π, hs, fun C hC hcovC ↦ ?_, fun C hC hncovC ↦ ?_⟩
      · rcases (hπmem C).mp hC with hCσ | ⟨_, _, rfl⟩
        · exact absurd hcovC (hσnondom C hCσ)
        · simp
      · rcases (hπmem C).mp hC with hCσ | ⟨u, huU, rfl⟩
        · obtain ⟨B, hB, hcoal⟩ := hσcoal C hCσ; exact ⟨B, (hπmem B).mpr (Or.inl hB), hcoal⟩
        · exact absurd (Finset.mem_filter.mp huU).2 (by simpa using hncovC)

/-- **Henning–Yeo corollary.** Every finite hypergraph `H` with nonempty hyperedges and
`2 ≤ H.vertexCoverNum` admits a transversal coalition partition. -/
theorem exists_isTransversalCoalitionPartition_of_two_le_vertexCoverNum
    {H : Hypergraph V} [DecidableEq V] {s : Finset V} (hs : (s : Set V) = V(H))
    (hne : H.HasNonemptyEdges) (hτ : 2 ≤ H.vertexCoverNum) :
    ∃ π : Finpartition s, H.IsTransversalCoalitionPartition π := by
  rw [exists_isTransversalCoalitionPartition_iff hs]
  rintro ⟨e, he, _, hsub⟩
  obtain ⟨v, hve⟩ := hne e he
  have hcov : H.IsVertexCover ({v} : Set V) := fun f hf ↦ ⟨v, hsub f hf hve, Set.mem_singleton v⟩
  have hle : H.vertexCoverNum ≤ 1 := by simpa using hcov.vertexCoverNum_le_encard
  exact absurd (hτ.trans hle) (by decide)

/-- The **transversal coalition number** $C_\tau(H)$ of a hypergraph `H`: the maximum cardinality
of a transversal coalition partition of `V(H)` (equal to `0` if `V(H)` is infinite or `H` admits no
transversal coalition partition). -/
noncomputable def transversalCoalitionNumber (H : Hypergraph V) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ (s : Finset V) (π : Finpartition s),
    H.IsTransversalCoalitionPartition π ∧ π.parts.card = k}

/-- Definitional unfolding of `Hypergraph.transversalCoalitionNumber`. -/
lemma transversalCoalitionNumber_def (H : Hypergraph V) [DecidableEq V] :
    H.transversalCoalitionNumber =
      sSup {k : ℕ | ∃ (s : Finset V) (π : Finpartition s),
        H.IsTransversalCoalitionPartition π ∧ π.parts.card = k} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sSup ℕ _ {k : ℕ | ∃ (s : Finset V)
      (π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ s),
      @IsTransversalCoalitionPartition V H inst s π ∧ π.parts.card = k}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

private lemma bddAbove_transversalCoalitionPartition_card (H : Hypergraph V) [DecidableEq V]
    (hV : V(H).Finite) :
    BddAbove {k : ℕ | ∃ (s : Finset V) (π : Finpartition s),
      H.IsTransversalCoalitionPartition π ∧ π.parts.card = k} := by
  refine ⟨hV.toFinset.card, fun k ⟨s, π, hπ, hk⟩ ↦ ?_⟩
  have hs : s = hV.toFinset := Finset.coe_injective (hπ.1.trans hV.coe_toFinset.symm)
  subst hs
  rw [← hk]
  exact π.card_parts_le_card

/-- If `H` admits a transversal coalition partition on a finite vertex set `s`, then `H` admits a
transversal coalition partition of cardinality `H.transversalCoalitionNumber`. -/
theorem exists_isTransversalCoalitionPartition_card_eq {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} (hex : ∃ π : Finpartition s, H.IsTransversalCoalitionPartition π) :
    ∃ π : Finpartition s,
      H.IsTransversalCoalitionPartition π ∧ π.parts.card = H.transversalCoalitionNumber := by
  obtain ⟨π₀, hπ₀⟩ := hex
  have hV : V(H).Finite := hπ₀.1 ▸ s.finite_toSet
  have hne : {k : ℕ | ∃ (t : Finset V) (π : Finpartition t),
      H.IsTransversalCoalitionPartition π ∧ π.parts.card = k}.Nonempty :=
    ⟨π₀.parts.card, s, π₀, hπ₀, rfl⟩
  rw [transversalCoalitionNumber_def]
  obtain ⟨t, πt, hπt, hcard⟩ := Nat.sSup_mem hne (bddAbove_transversalCoalitionPartition_card H hV)
  have hts : t = s := Finset.coe_injective (hπt.1.trans hπ₀.1.symm)
  subst hts
  exact ⟨πt, hπt, hcard⟩

/-- Every transversal coalition partition `π` of `H` satisfies
`π.parts.card ≤ H.transversalCoalitionNumber`. -/
theorem card_le_transversalCoalitionNumber {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} {π : Finpartition s} (hπ : H.IsTransversalCoalitionPartition π) :
    π.parts.card ≤ H.transversalCoalitionNumber := by
  have hV : V(H).Finite := hπ.1 ▸ s.finite_toSet
  rw [transversalCoalitionNumber_def]
  exact le_csSup (bddAbove_transversalCoalitionPartition_card H hV) ⟨s, π, hπ, rfl⟩

/-- For any hypergraph `H` with finite vertex set, `H.transversalCoalitionNumber ≤ H.order`. -/
theorem transversalCoalitionNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.transversalCoalitionNumber ≤ H.order := by
  classical
  by_cases hex : ∃ π : Finpartition hV.toFinset, H.IsTransversalCoalitionPartition π
  · obtain ⟨π, hπ, hcard⟩ := exists_isTransversalCoalitionPartition_card_eq hex
    calc H.transversalCoalitionNumber = π.parts.card := hcard.symm
      _ ≤ hV.toFinset.card := π.card_parts_le_card
      _ = H.order := by rw [order_def, Set.ncard_eq_toFinset_card V(H) hV]
  · have hemp : {k : ℕ | ∃ (s : Finset V) (π : Finpartition s),
        H.IsTransversalCoalitionPartition π ∧ π.parts.card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s π hπ _
      have hs : s = hV.toFinset := Finset.coe_injective (by simp [hπ.1])
      subst hs
      exact hex ⟨π, hπ⟩
    rw [transversalCoalitionNumber_def, hemp, sSup_empty]
    exact Nat.zero_le _

/-- Every nonempty finite hypergraph admitting a transversal coalition partition satisfies
`1 ≤ H.transversalCoalitionNumber`. -/
theorem one_le_transversalCoalitionNumber {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} (hsne : s.Nonempty)
    (hex : ∃ π : Finpartition s, H.IsTransversalCoalitionPartition π) :
    1 ≤ H.transversalCoalitionNumber := by
  obtain ⟨π, hπ⟩ := hex
  have hs0 : s ≠ ∅ := hsne.ne_empty
  have hpos : 0 < π.parts.card := Finset.card_pos.mpr (π.parts_nonempty hs0)
  exact hpos.trans_le (card_le_transversalCoalitionNumber hπ)

/-- Every finite hypergraph on at least `2` vertices admitting a transversal coalition partition
satisfies `2 ≤ H.transversalCoalitionNumber`. -/
theorem two_le_transversalCoalitionNumber {H : Hypergraph V} [DecidableEq V]
    {s : Finset V} (hs2 : 2 ≤ s.card)
    (hex : ∃ π : Finpartition s, H.IsTransversalCoalitionPartition π) :
    2 ≤ H.transversalCoalitionNumber := by
  obtain ⟨π, hπ⟩ := hex
  have hs0 : s ≠ ∅ := fun h ↦ by simp [h] at hs2
  have hpos : 0 < π.parts.card := Finset.card_pos.mpr (π.parts_nonempty hs0)
  have hge2 : 2 ≤ π.parts.card := by
    by_contra hlt
    obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (by omega : π.parts.card = 1)
    have hAs : A = s := by simpa [hA] using π.sup_parts
    by_cases hcov : H.IsVertexCover (A : Set V)
    · have hc := hπ.2.1 A (by simp [hA]) hcov
      rw [hAs] at hc; omega
    · obtain ⟨B, hB, hcoal⟩ := hπ.2.2 A (by simp [hA]) hcov
      have hAB : B = A := by simpa [hA] using hB
      exact hcoal.ne (congrArg (fun X : Finset V ↦ (X : Set V)) hAB.symm)
  exact hge2.trans (card_le_transversalCoalitionNumber hπ)

/-- Isomorphic finite hypergraphs have equal transversal coalition numbers. -/
theorem Iso.transversalCoalitionNumber_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) (hV₁ : V(H₁).Finite) (hV₂ : V(H₂).Finite) :
    H₁.transversalCoalitionNumber = H₂.transversalCoalitionNumber := by
  classical
  have hs₁ : (hV₁.toFinset : Set V) = V(H₁) := hV₁.coe_toFinset
  have hs₂ : (hV₂.toFinset : Set W) = V(H₂) := hV₂.coe_toFinset
  rw [transversalCoalitionNumber_def, transversalCoalitionNumber_def]
  congr 1
  ext k
  constructor
  · rintro ⟨s, π, hπ, rfl⟩
    have hse : s = hV₁.toFinset := Finset.coe_injective (hπ.1.trans hs₁.symm)
    subst hse
    exact ⟨hV₂.toFinset, φ.mapFinpartition hs₁ hs₂ π,
      (φ.isTransversalCoalitionPartition_map_iff hs₁ hs₂ π).mpr hπ,
      φ.card_parts_mapFinpartition hs₁ hs₂ π⟩
  · rintro ⟨s, σ, hσ, rfl⟩
    have hse : s = hV₂.toFinset := Finset.coe_injective (hσ.1.trans hs₂.symm)
    subst hse
    exact ⟨hV₁.toFinset, φ.symm.mapFinpartition hs₂ hs₁ σ,
      (φ.symm.isTransversalCoalitionPartition_map_iff hs₂ hs₁ σ).mpr hσ,
      φ.symm.card_parts_mapFinpartition hs₂ hs₁ σ⟩

/-- The **transversal coalition graph** $TCG(H, \pi)$ of a vertex partition `π` of `H`: vertices are
parts of `π`, and two parts are adjacent iff they form a transversal coalition in `H`. -/
def transversalCoalitionGraph (H : Hypergraph V) [DecidableEq V]
    {s : Finset V} (π : Finpartition s) : SimpleGraph π.parts where
  Adj A B := H.IsTransversalCoalition (A.val : Set V) (B.val : Set V)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Adjacency characterization for `Hypergraph.transversalCoalitionGraph`. -/
@[simp, grind =]
theorem transversalCoalitionGraph_adj_iff (H : Hypergraph V) [DecidableEq V]
    {s : Finset V} (π : Finpartition s) (A B : π.parts) :
    (H.transversalCoalitionGraph π).Adj A B ↔
      H.IsTransversalCoalition (A.val : Set V) (B.val : Set V) :=
  Iff.rfl

/-- Hypergraph isomorphism induces a graph isomorphism of transversal coalition graphs. -/
noncomputable def Iso.transversalCoalitionGraphIso [DecidableEq V] [DecidableEq W]
    {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {s₁ : Finset V} (hs₁ : (s₁ : Set V) = V(H₁))
    {s₂ : Finset W} (hs₂ : (s₂ : Set W) = V(H₂))
    (π : Finpartition s₁) :
    H₁.transversalCoalitionGraph π ≃g
      H₂.transversalCoalitionGraph (φ.mapFinpartition hs₁ hs₂ π) where
  toFun A := ⟨mapIsoFinset φ A.val, by
    rw [Iso.parts_mapFinpartition]
    exact Finset.mem_image_of_mem _ A.property⟩
  invFun B := ⟨mapIsoFinset φ.symm B.val, by
    let X : Finset W := B.val
    have hB : X ∈ (φ.mapFinpartition hs₁ hs₂ π).parts := B.property
    rw [Iso.parts_mapFinpartition] at hB
    obtain ⟨A, hA, hAB⟩ := Finset.mem_image.mp hB
    change mapIsoFinset φ.symm X ∈ π.parts
    rw [← hAB, mapIsoFinset_symm_map φ (hs₁ ▸ Finset.coe_subset.mpr (π.le hA))]
    exact hA⟩
  left_inv A := Subtype.ext <| by
    dsimp only
    exact mapIsoFinset_symm_map φ (hs₁ ▸ Finset.coe_subset.mpr (π.le A.property))
  right_inv B := Subtype.ext <| by
    dsimp only
    let X : Finset W := B.val
    have hB : X ∈ (φ.mapFinpartition hs₁ hs₂ π).parts := B.property
    rw [Iso.parts_mapFinpartition] at hB
    obtain ⟨A, hA, hAB⟩ := Finset.mem_image.mp hB
    change mapIsoFinset φ (mapIsoFinset φ.symm X) = X
    rw [← hAB, mapIsoFinset_symm_map φ (hs₁ ▸ Finset.coe_subset.mpr (π.le hA))]
  map_rel_iff' {A B} := by
    simp only [transversalCoalitionGraph_adj_iff, Equiv.coe_fn_mk]
    rw [coe_mapIsoFinset_eq (φ := φ), coe_mapIsoFinset_eq (φ := φ)]
    exact φ.isTransversalCoalition_mapSet_iff
      (hs₁ ▸ Finset.coe_subset.mpr (π.le A.property))

end PartitionAndNumber

section Witnesses

/-- Obstruction hypergraph on `Fin 3` with hyperedges `{0, 1}` and `{0, 1, 2}`: the edge
`{0, 1} ≠ V(H)` is contained in every hyperedge of `H`, so no `trc`-partition exists. -/
def witnessTwoEdgesFinThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem witnessTwoEdgesFinThree_vertexSet : V(witnessTwoEdgesFinThree) = Set.univ := by
  unfold witnessTwoEdgesFinThree; rfl

@[simp]
theorem witnessTwoEdgesFinThree_edgeSet :
    E(witnessTwoEdgesFinThree) = {{0, 1}, {0, 1, 2}} := by
  unfold witnessTwoEdgesFinThree; rfl

/-- `witnessTwoEdgesFinThree` admits no transversal coalition partition. -/
theorem not_exists_isTransversalCoalitionPartition_witnessTwoEdgesFinThree :
    ¬ ∃ π : Finpartition (Finset.univ : Finset (Fin 3)),
      witnessTwoEdgesFinThree.IsTransversalCoalitionPartition π := by
  rw [exists_isTransversalCoalitionPartition_iff Finset.coe_univ]
  push Not
  refine ⟨{0, 1}, Or.inl rfl, ?_, fun f hf ↦ ?_⟩
  · intro h
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Set.mem_univ (2 : Fin 3)
    simp at h2
  · rcases hf with rfl | rfl
    · exact Set.Subset.rfl
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> tauto

/-- Hypergraph on `Fin 3` with edges `{0, 1}` and `{1, 2}`, realizing a positive transversal
coalition `({0}, {2})` and an overlapping non-coalition `({0, 1}, {1, 2})`. -/
def witnessPairEdgesFinThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem witnessPairEdgesFinThree_vertexSet : V(witnessPairEdgesFinThree) = Set.univ := by
  unfold witnessPairEdgesFinThree; rfl

@[simp]
theorem witnessPairEdgesFinThree_edgeSet :
    E(witnessPairEdgesFinThree) = {{0, 1}, {1, 2}} := by
  unfold witnessPairEdgesFinThree; rfl

/-- Negative witness on `Fin 3`: overlapping subsets `{0, 1}` and `{1, 2}` do not form a
transversal coalition in `witnessPairEdgesFinThree`. -/
theorem not_isTransversalCoalition_overlap_witness :
    ¬ witnessPairEdgesFinThree.IsTransversalCoalition ({0, 1} : Set (Fin 3)) {1, 2} := by
  intro h
  have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  have h2 : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
  exact Set.disjoint_left.mp h.disjoint_sets h1 h2

end Witnesses

end Hypergraph
