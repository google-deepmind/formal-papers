module

public import PaperLib.Topology.Coarse.MetricCover
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Topological Partitions, Cubes, Engelking's Partition Theorem, and Cubical Grid Replacement

Reusable theory of topological partitions and $\varepsilon$-partitions on pseudometric spaces,
Engelking's cube partition theorem via Brouwer's fixed-point theorem, the iterated
$\varepsilon$-partition theorem on $[0, B]^n$, and cubical grid subdivision and partition
replacement for codimension-filtered grid complexes in `Fin n → ℝ`.

## Main declarations

- `IsPartition`, `IsPartitionOn`, `isPartitionOn_univ_iff`, `isPartitionOn_empty`,
  `isPartitionOn_iff_isPartition_subtype`, `IsPartitionOn.preimage`, `IsPartitionOn.inter_left`.
- `Metric.IsEpsPartition`, `Metric.IsEpsPartitionOn`, `Metric.isScaleDisjointFamily_image_thicken`,
  `Metric.exists_epsPartitionOn_of_isScaleDisjointFamily`,
  `Metric.exists_isEpsPartitionOn_of_isScaleDisjointFamily`.
- `cubeSet`, `cubeFaceNeg`, `cubeFacePos`, `isCompact_cubeSet`, `convex_cubeSet`,
  `le_dist_of_mem_cubeFacePos_of_mem_cubeFaceNeg`.
- `exists_mem_cubeSet_of_forall_isPartitionOn`, `not_isPartitionOn_empty_cubeSet_one`,
  `Metric.exists_iterated_epsPartitionOn_cubeSet`.
- `cubeGridCell`, `cubeGridCellRelInt`, `cubeGridCellBoundary`, `isCompact_cubeGridCell`,
  `isConnected_cubeGridCell`, `dist_le_of_mem_cubeGridCell`,
  `eq_of_mem_cubeGridCellRelInt_of_mem_cubeGridCell`, `exists_isOpen_inter_eq_cubeGridCellRelInt`,
  `cubeSet_eq_biUnion_cubeGridCell`, `cubeGridCellBoundary_eq_biUnion`,
  `cubeGridCell_eq_biUnion_subdivide`, `exists_finset_cubeGridCell_cubeSet`,
  `exists_finset_cubeGridCell_of_biUnion_boundary`, `exists_finset_cubeGridCell_subdivide`,
  `Metric.exists_isPartitionOn_cubeGridBoundary`.

## References

* Yan Wu, Jingming Zhu, Taras Radul, *On metric spaces with given transfinite asymptotic
  dimensions*, arXiv:2007.07416 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set Filter Topology

section TopologicalPartitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $L \subseteq X$ is a **partition** of $X$ between $A$ and $B$ if there exist disjoint
open sets $U, W \subseteq X$ with $A \subseteq U$, $B \subseteq W$, and $L = (U \cup W)^c$. -/
def IsPartition (L A B : Set X) : Prop :=
  ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ A ⊆ U ∧ B ⊆ W ∧ Disjoint U W ∧ L = (U ∪ W)ᶜ

/-- Definitional formula for `IsPartition`. -/
theorem isPartition_def (L A B : Set X) :
    IsPartition L A B ↔
      ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ A ⊆ U ∧ B ⊆ W ∧ Disjoint U W ∧ L = (U ∪ W)ᶜ := .rfl

/-- A subset $L$ is a **partition on** $S \subseteq X$ between $A$ and $B$ if there exist open
sets $U, W \subseteq X$ covering $S \cap A$ and $S \cap B$, disjoint on $S$, with
$L = S \setminus (U \cup W)$. -/
def IsPartitionOn (S L A B : Set X) : Prop :=
  ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧
    S ∩ A ⊆ U ∧ S ∩ B ⊆ W ∧ Disjoint (S ∩ U) (S ∩ W) ∧ L = S \ (U ∪ W)

/-- Definitional formula for `IsPartitionOn`. -/
theorem isPartitionOn_def (S L A B : Set X) :
    IsPartitionOn S L A B ↔
      ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧
        S ∩ A ⊆ U ∧ S ∩ B ⊆ W ∧ Disjoint (S ∩ U) (S ∩ W) ∧ L = S \ (U ∪ W) := .rfl

/-- A partition on `Set.univ` is equivalent to `IsPartition`. -/
@[simp] theorem isPartitionOn_univ_iff (L A B : Set X) :
    IsPartitionOn (Set.univ : Set X) L A B ↔ IsPartition L A B := by
  simp only [IsPartitionOn, IsPartition, Set.univ_inter, Set.compl_eq_univ_sdiff]

/-- On the empty set, `IsPartitionOn ∅ L A B` holds iff `L = ∅`. -/
@[simp] theorem isPartitionOn_empty (L A B : Set X) :
    IsPartitionOn (∅ : Set X) L A B ↔ L = ∅ :=
  ⟨fun ⟨_, _, _, _, _, _, _, hL⟩ ↦ by simpa using hL, fun hL ↦ by
    rcases hL with rfl
    exact ⟨∅, ∅, isOpen_empty, isOpen_empty, by simp, by simp, by simp, by simp⟩⟩

/-- Equivalence between `IsPartitionOn S L A B` and `L ⊆ S` together with `IsPartition` on `↥S`. -/
theorem isPartitionOn_iff_isPartition_subtype (S L A B : Set X) :
    IsPartitionOn S L A B ↔
      L ⊆ S ∧
        IsPartition ((Subtype.val : S → X) ⁻¹' L) ((Subtype.val : S → X) ⁻¹' A)
          ((Subtype.val : S → X) ⁻¹' B) := by
  constructor
  · rintro ⟨U, W, hUo, hWo, hAU, hBW, hUW, rfl⟩
    refine ⟨sdiff_subset, (Subtype.val : S → X) ⁻¹' U, (Subtype.val : S → X) ⁻¹' W,
      hUo.preimage continuous_subtypeVal, hWo.preimage continuous_subtypeVal,
      fun x hx ↦ hAU ⟨x.property, hx⟩, fun x hx ↦ hBW ⟨x.property, hx⟩,
      Set.disjoint_left.mpr fun x hxU hxW ↦ Set.disjoint_left.mp hUW ⟨x.property, hxU⟩
          ⟨x.property, hxW⟩,
      by ext x; simp⟩
  · rintro ⟨hLS, U', W', hUo', hWo', hAU', hBW', hUW', hL'⟩
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hUo'
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hWo'
    refine ⟨U, W, hUo, hWo,
      fun x ⟨hxS, hxA⟩ ↦ hAU' (show (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' A from hxA),
      fun x ⟨hxS, hxB⟩ ↦ hBW' (show (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' B from hxB),
      Set.disjoint_left.mpr fun x ⟨hxS, hxU⟩ ⟨_, hxW⟩ ↦
        Set.disjoint_left.mp hUW' (show (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' U from hxU)
          (show (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' W from hxW), ?_⟩
    ext x
    refine ⟨fun hxL ↦ ⟨hLS hxL, by
        have hm : (⟨x, hLS hxL⟩ : S) ∈ ((Subtype.val ⁻¹' U) ∪ (Subtype.val ⁻¹' W))ᶜ :=
          hL' ▸ hxL
        simpa using hm⟩,
      fun ⟨hxS, hnot⟩ ↦ by
        have hm : (⟨x, hxS⟩ : S) ∈ ((Subtype.val ⁻¹' U) ∪ (Subtype.val ⁻¹' W))ᶜ := by
          simpa using hnot
        rw [← hL'] at hm
        exact hm⟩

/-- Symmetry of `IsPartitionOn` in its two separated sets. -/
theorem isPartitionOn_symm (S L A B : Set X) :
    IsPartitionOn S L A B ↔ IsPartitionOn S L B A :=
  ⟨fun ⟨U, W, hUo, hWo, hAU, hBW, hUW, hL⟩ ↦
      ⟨W, U, hWo, hUo, hBW, hAU, hUW.symm, by rwa [union_comm]⟩,
    fun ⟨W, U, hWo, hUo, hBW, hAU, hWU, hL⟩ ↦
      ⟨U, W, hUo, hWo, hAU, hBW, hWU.symm, by rwa [union_comm]⟩⟩

/-- Symmetry of `IsPartition` in its two separated sets. -/
theorem isPartition_symm (L A B : Set X) : IsPartition L A B ↔ IsPartition L B A := by
  simpa using isPartitionOn_symm Set.univ L A B

/-- A partition `L` of `X` is closed in `X`. -/
theorem IsPartition.isClosed {L A B : Set X} (h : IsPartition L A B) : IsClosed L := by
  rcases h with ⟨U, W, hUo, hWo, -, -, -, rfl⟩; exact (hUo.union hWo).isClosed_compl

/-- A partition on `S` is contained in `S`. -/
theorem IsPartitionOn.subset {S L A B : Set X} (h : IsPartitionOn S L A B) : L ⊆ S := by
  rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; exact sdiff_subset

/-- A partition on a closed set `S` is closed in `X`. -/
theorem IsPartitionOn.isClosed_of_isClosed {S L A B : Set X} (h : IsPartitionOn S L A B)
    (hS : IsClosed S) : IsClosed L := by
  rcases h with ⟨U, W, hUo, hWo, -, -, -, rfl⟩; exact hS.sdiff (hUo.union hWo)

/-- A partition on `S` between `A` and `B` is disjoint from `A`. -/
theorem IsPartitionOn.disjoint_left {S L A B : Set X} (h : IsPartitionOn S L A B) : Disjoint L A :=
  let ⟨_, _, _, _, hAU, _, _, hL⟩ := h
  Set.disjoint_left.mpr fun x hxL hxA ↦ by
    rw [hL] at hxL; exact hxL.2 (Or.inl (hAU ⟨hxL.1, hxA⟩))

/-- A partition on `S` between `A` and `B` is disjoint from `B`. -/
theorem IsPartitionOn.disjoint_right {S L A B : Set X} (h : IsPartitionOn S L A B) :
    Disjoint L B := ((isPartitionOn_symm S L A B).mp h).disjoint_left

/-- If `L` is a partition on `S` between `A` and `B`, then `S ∩ A` and `S ∩ B` are disjoint. -/
theorem IsPartitionOn.disjoint_inter {S L A B : Set X} (h : IsPartitionOn S L A B) :
    Disjoint (S ∩ A) (S ∩ B) :=
  let ⟨_, _, _, _, hAU, hBW, hUW, _⟩ := h
  hUW.mono (subset_inter inter_subset_left hAU) (subset_inter inter_subset_left hBW)

/-- A partition of `X` between `A` and `B` is disjoint from `A`. -/
theorem IsPartition.disjoint_left {L A B : Set X} (h : IsPartition L A B) : Disjoint L A :=
  ((isPartitionOn_univ_iff L A B).mpr h).disjoint_left

/-- A partition of `X` between `A` and `B` is disjoint from `B`. -/
theorem IsPartition.disjoint_right {L A B : Set X} (h : IsPartition L A B) : Disjoint L B :=
  ((isPartitionOn_univ_iff L A B).mpr h).disjoint_right

/-- If `L` is a partition of `X` between `A` and `B`, then `A` and `B` are disjoint. -/
theorem IsPartition.disjoint_inter {L A B : Set X} (h : IsPartition L A B) : Disjoint A B := by
  simpa using ((isPartitionOn_univ_iff L A B).mpr h).disjoint_inter

/-- Continuous preimage pulls back `IsPartitionOn`. -/
theorem IsPartitionOn.preimage {f : Y → X} (hf : Continuous f) {S L A B : Set X}
    (h : IsPartitionOn S L A B) : IsPartitionOn (f ⁻¹' S) (f ⁻¹' L) (f ⁻¹' A) (f ⁻¹' B) := by
  rcases h with ⟨U, W, hUo, hWo, hAU, hBW, hUW, rfl⟩
  exact ⟨f ⁻¹' U, f ⁻¹' W, hUo.preimage hf, hWo.preimage hf,
    fun _ ⟨hyS, hyA⟩ ↦ hAU ⟨hyS, hyA⟩, fun _ ⟨hyS, hyB⟩ ↦ hBW ⟨hyS, hyB⟩,
    Set.disjoint_left.mpr fun _ ⟨hyS, hyU⟩ ⟨_, hyW⟩ ↦
      Set.disjoint_left.mp hUW ⟨hyS, hyU⟩ ⟨hyS, hyW⟩, rfl⟩

/-- Restricting a partition on `S` to an intersection `S ∩ T`. -/
theorem IsPartitionOn.inter_left {S L A B : Set X} (h : IsPartitionOn S L A B) (T : Set X) :
    IsPartitionOn (S ∩ T) (L ∩ T) A B := by
  rcases h with ⟨U, W, hUo, hWo, hAU, hBW, hUW, rfl⟩
  refine ⟨U, W, hUo, hWo, fun _ ⟨hxST, hxA⟩ ↦ hAU ⟨hxST.1, hxA⟩,
    fun _ ⟨hxST, hxB⟩ ↦ hBW ⟨hxST.1, hxB⟩,
    hUW.mono (inter_subset_inter_left U inter_subset_left)
      (inter_subset_inter_left W inter_subset_left), by ext; simp; tauto⟩

/-- Weakening the separated sets in `IsPartitionOn`. -/
theorem IsPartitionOn.mono_sep {S L A A' B B' : Set X} (h : IsPartitionOn S L A' B')
    (hA : S ∩ A ⊆ S ∩ A') (hB : S ∩ B ⊆ S ∩ B') : IsPartitionOn S L A B := by
  rcases h with ⟨U, W, hUo, hWo, hAU, hBW, hUW, rfl⟩
  exact ⟨U, W, hUo, hWo, hA.trans hAU, hB.trans hBW, hUW, rfl⟩

end TopologicalPartitions

namespace Metric

section EpsPartitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $L \subseteq X$ is an **$\varepsilon$-partition** of $X$ between $A$ and $B$ if it is
a partition of $X$ between $A$ and $B$ with $\mathrm{dist}(x, a) > \varepsilon$ and
$\mathrm{dist}(x, b) > \varepsilon$ for all $x \in L$, $a \in A$, and $b \in B$. -/
def IsEpsPartition (ε : ℝ) (L A B : Set X) : Prop :=
  IsPartition L A B ∧ (∀ x ∈ L, ∀ a ∈ A, ε < dist x a) ∧ (∀ x ∈ L, ∀ b ∈ B, ε < dist x b)

/-- Definitional formula for `Metric.IsEpsPartition`. -/
theorem isEpsPartition_def (ε : ℝ) (L A B : Set X) :
    IsEpsPartition ε L A B ↔
      IsPartition L A B ∧
        (∀ x ∈ L, ∀ a ∈ A, ε < dist x a) ∧ (∀ x ∈ L, ∀ b ∈ B, ε < dist x b) := .rfl

/-- A subset $L$ is an **$\varepsilon$-partition on** $S \subseteq X$ between $A$ and $B$ if it
is a partition on $S$ between $A$ and $B$ with $\mathrm{dist}(x, a) > \varepsilon$ and
$\mathrm{dist}(x, b) > \varepsilon$ for all $x \in L$, $a \in S \cap A$, and $b \in S \cap B$. -/
def IsEpsPartitionOn (ε : ℝ) (S L A B : Set X) : Prop :=
  IsPartitionOn S L A B ∧
    (∀ x ∈ L, ∀ a ∈ S ∩ A, ε < dist x a) ∧ (∀ x ∈ L, ∀ b ∈ S ∩ B, ε < dist x b)

/-- Definitional formula for `Metric.IsEpsPartitionOn`. -/
theorem isEpsPartitionOn_def (ε : ℝ) (S L A B : Set X) :
    IsEpsPartitionOn ε S L A B ↔
      IsPartitionOn S L A B ∧
        (∀ x ∈ L, ∀ a ∈ S ∩ A, ε < dist x a) ∧ (∀ x ∈ L, ∀ b ∈ S ∩ B, ε < dist x b) := .rfl

/-- An $\varepsilon$-partition on `Set.univ` is equivalent to `Metric.IsEpsPartition`. -/
@[simp] theorem isEpsPartitionOn_univ_iff (ε : ℝ) (L A B : Set X) :
    IsEpsPartitionOn ε (Set.univ : Set X) L A B ↔ IsEpsPartition ε L A B := by
  simp [IsEpsPartitionOn, IsEpsPartition]

/-- On the empty set, `Metric.IsEpsPartitionOn ε ∅ L A B` holds iff `L = ∅`. -/
@[simp] theorem isEpsPartitionOn_empty (ε : ℝ) (L A B : Set X) :
    IsEpsPartitionOn ε (∅ : Set X) L A B ↔ L = ∅ :=
  ⟨fun h ↦ (isPartitionOn_empty L A B).mp h.1, fun h ↦ by
    rcases h with rfl
    exact ⟨(isPartitionOn_empty ∅ A B).mpr rfl, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩⟩

/-- Subspace characterization of `Metric.IsEpsPartitionOn`. -/
theorem isEpsPartitionOn_iff_isEpsPartition_subtype (ε : ℝ) (S L A B : Set X) :
    IsEpsPartitionOn ε S L A B ↔
      L ⊆ S ∧
        IsEpsPartition ε ((Subtype.val : S → X) ⁻¹' L) ((Subtype.val : S → X) ⁻¹' A)
          ((Subtype.val : S → X) ⁻¹' B) := by
  rw [isEpsPartitionOn_def, isEpsPartition_def, isPartitionOn_iff_isPartition_subtype]
  exact ⟨fun ⟨⟨hLS, hpart⟩, hA, hB⟩ ↦
      ⟨hLS, hpart, fun x hx a ha ↦ hA x.val hx a.val ⟨a.property, ha⟩,
        fun x hx b hb ↦ hB x.val hx b.val ⟨b.property, hb⟩⟩,
    fun ⟨hLS, hpart, hA, hB⟩ ↦
      ⟨⟨hLS, hpart⟩, fun x hx a ⟨haS, haA⟩ ↦ hA ⟨x, hLS hx⟩ hx ⟨a, haS⟩ haA,
        fun x hx b ⟨hbS, hbB⟩ ↦ hB ⟨x, hLS hx⟩ hx ⟨b, hbS⟩ hbB⟩⟩

/-- Every $\varepsilon$-partition on `S` is a partition on `S`. -/
theorem IsEpsPartitionOn.isPartitionOn {ε : ℝ} {S L A B : Set X}
    (h : IsEpsPartitionOn ε S L A B) : IsPartitionOn S L A B := h.1

/-- Every $\varepsilon$-partition of `X` is a partition of `X`. -/
theorem IsEpsPartition.isPartition {ε : ℝ} {L A B : Set X}
    (h : IsEpsPartition ε L A B) : IsPartition L A B := h.1

/-- Antitonicity of `Metric.IsEpsPartitionOn` in the separation radius $\varepsilon$. -/
theorem IsEpsPartitionOn.mono_radius {ε₁ ε₂ : ℝ} {S L A B : Set X}
    (h : IsEpsPartitionOn ε₂ S L A B) (hε : ε₁ ≤ ε₂) : IsEpsPartitionOn ε₁ S L A B :=
  ⟨h.1, fun x hx a ha ↦ lt_of_le_of_lt hε (h.2.1 x hx a ha),
    fun x hx b hb ↦ lt_of_le_of_lt hε (h.2.2 x hx b hb)⟩

/-- Symmetry of `Metric.IsEpsPartitionOn` in its separated sets. -/
theorem IsEpsPartitionOn.symm {ε : ℝ} {S L A B : Set X} (h : IsEpsPartitionOn ε S L A B) :
    IsEpsPartitionOn ε S L B A :=
  ⟨(isPartitionOn_symm S L A B).mp h.1, h.2.2, h.2.1⟩

/-- Lower bound on `dist x a` for `x ∈ L` and `a ∈ S ∩ A` from `Metric.IsEpsPartitionOn`. -/
theorem IsEpsPartitionOn.dist_gt_left {ε : ℝ} {S L A B : Set X}
    (h : IsEpsPartitionOn ε S L A B) {x a : X} (hx : x ∈ L) (ha : a ∈ S ∩ A) : ε < dist x a :=
  h.2.1 x hx a ha

/-- Lower bound on `dist x b` for `x ∈ L` and `b ∈ S ∩ B` from `Metric.IsEpsPartitionOn`. -/
theorem IsEpsPartitionOn.dist_gt_right {ε : ℝ} {S L A B : Set X}
    (h : IsEpsPartitionOn ε S L A B) {x b : X} (hx : x ∈ L) (hb : b ∈ S ∩ B) : ε < dist x b :=
  h.2.2 x hx b hb

/-- Thickening an `(r + 2 * s)`-disjoint family by closed radius `s` yields an `r`-disjoint
family. -/
theorem isScaleDisjointFamily_image_thicken {r s : ℝ} {𝒰 : Set (Set X)}
    (h : IsScaleDisjointFamily (r + 2 * s) 𝒰) : IsScaleDisjointFamily r (thicken s '' 𝒰) := by
  rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne x ⟨u, hu, hxu⟩ y ⟨v, hv, hyv⟩
  have hUV : U ≠ V := fun heq ↦ hne (congrArg (thicken s) heq)
  have huv : r + 2 * s < dist u v := h hU hV hUV u hu v hv
  have htri : dist u v ≤ dist u x + dist x y + dist y v := dist_triangle4 u x y v
  rw [dist_comm u x] at htri
  linarith

/-- **One-family $\varepsilon$-partition construction**: if `𝒱` is a uniformly `D`-bounded
`ε`-disjoint family (`ε > 0`, `0 ≤ D`) and `A, B ⊆ X` satisfy `D + 4 * ε < dist a b` for all
`a ∈ A` and `b ∈ B`, then there exist disjoint open sets `U, W ⊆ X` with `A ⊆ U`, `B ⊆ W` such
that for every `S ⊆ X`, `S \ (U ∪ W)` avoids `⋃₀ 𝒱` and stays at distance at least `(4 / 3) * ε`
from both `A` and `B`. -/
theorem exists_epsPartitionOn_of_isScaleDisjointFamily (S A B : Set X) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 ≤ D) {𝒱 : Set (Set X)} (hBdd : IsBoundedCover D 𝒱)
    (hDisj : IsScaleDisjointFamily ε 𝒱) (hSep : ∀ a ∈ A, ∀ b ∈ B, D + 4 * ε < dist a b) :
    ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ A ⊆ U ∧ B ⊆ W ∧ Disjoint U W ∧
      ∀ x ∈ S \ (U ∪ W),
        (∀ a ∈ A, (4 / 3 : ℝ) * ε ≤ dist x a) ∧
          (∀ b ∈ B, (4 / 3 : ℝ) * ε ≤ dist x b) ∧ x ∉ ⋃₀ 𝒱 := by
  classical
  let 𝒜 : Set (Set X) := {V ∈ 𝒱 | ∃ v ∈ V, ∃ a ∈ A, dist v a ≤ 2 * ε}
  let ℬ : Set (Set X) := {V ∈ 𝒱 | ¬ ∃ v ∈ V, ∃ a ∈ A, dist v a ≤ 2 * ε}
  let A₀ : Set X := ⋃ V ∈ 𝒜, ⋃ v ∈ V, Metric.ball v (ε / 3)
  let B₀ : Set X := ⋃ V ∈ ℬ, ⋃ v ∈ V, Metric.ball v (ε / 3)
  let U : Set X := A₀ ∪ ⋃ a ∈ A, Metric.ball a (4 * ε / 3)
  let W : Set X := B₀ ∪ ⋃ b ∈ B, Metric.ball b (4 * ε / 3)
  refine ⟨U, W,
    (isOpen_biUnion fun _ _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).union
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball),
    (isOpen_biUnion fun _ _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).union
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball),
    fun a ha ↦ Or.inr (Set.mem_biUnion ha (Metric.mem_ball_self (by positivity))),
    fun b hb ↦ Or.inr (Set.mem_biUnion hb (Metric.mem_ball_self (by positivity))),
    Set.disjoint_left.mpr ?_, ?_⟩
  · rintro x (hxA₀ | hxA) (hxB₀ | hxB)
    · simp only [A₀, B₀, Set.mem_iUnion, Metric.mem_ball, exists_prop] at hxA₀ hxB₀
      rcases hxA₀ with ⟨V₁, hV₁, v₁, hv₁, hxv₁⟩
      rcases hxB₀ with ⟨V₂, hV₂, v₂, hv₂, hxv₂⟩
      have h1 : ε < dist v₁ v₂ := hDisj hV₁.1 hV₂.1 (fun heq ↦ hV₂.2 (heq ▸ hV₁.2)) v₁ hv₁ v₂ hv₂
      have htri : dist v₁ v₂ ≤ dist v₁ x + dist x v₂ := dist_triangle v₁ x v₂
      rw [dist_comm v₁ x] at htri
      linarith
    · simp only [A₀, Set.mem_iUnion, Metric.mem_ball, exists_prop] at hxA₀ hxB
      rcases hxA₀ with ⟨V, hV, u, hu, hxu⟩; rcases hxB with ⟨b, hb, hxb⟩
      rcases hV.2 with ⟨v, hv, a, ha, hva⟩
      have h1 : D + 4 * ε < dist a b := hSep a ha b hb
      have h2 : dist v u ≤ D := hBdd V hV.1 v hv u hu
      linarith [dist_triangle a v b, dist_triangle v u b, dist_triangle u x b,
        dist_comm a v, dist_comm u x]
    · simp only [B₀, Set.mem_iUnion, Metric.mem_ball, exists_prop] at hxA hxB₀
      rcases hxA with ⟨a, ha, hxa⟩; rcases hxB₀ with ⟨V, hV, v, hv, hxv⟩
      have h1 : 2 * ε < dist v a := not_le.mp fun hle ↦ hV.2 ⟨v, hv, a, ha, hle⟩
      have htri : dist v a ≤ dist v x + dist x a := dist_triangle v x a
      rw [dist_comm v x] at htri
      linarith
    · simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hxA hxB
      rcases hxA with ⟨a, ha, hxa⟩; rcases hxB with ⟨b, hb, hxb⟩
      have h1 : D + 4 * ε < dist a b := hSep a ha b hb
      have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
      rw [dist_comm a x] at htri
      linarith
  · intro x ⟨_, hxUW⟩
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_, fun ⟨V, hV, hxV⟩ ↦ ?_⟩
    · by_contra! hlt
      exact hxUW (Or.inl (Or.inr (Set.mem_biUnion ha (Metric.mem_ball.mpr (by linarith)))))
    · by_contra! hlt
      exact hxUW (Or.inr (Or.inr (Set.mem_biUnion hb (Metric.mem_ball.mpr (by linarith)))))
    · by_cases hA : ∃ v ∈ V, ∃ a ∈ A, dist v a ≤ 2 * ε
      · exact hxUW (Or.inl (Or.inl (Set.mem_biUnion ⟨hV, hA⟩
          (Set.mem_biUnion hxV (Metric.mem_ball_self (by positivity))))))
      · exact hxUW (Or.inr (Or.inl (Set.mem_biUnion ⟨hV, hA⟩
          (Set.mem_biUnion hxV (Metric.mem_ball_self (by positivity))))))

/-- Partition form of `Metric.exists_epsPartitionOn_of_isScaleDisjointFamily`. -/
theorem exists_isEpsPartitionOn_of_isScaleDisjointFamily (S A B : Set X) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 ≤ D) {𝒱 : Set (Set X)} (hBdd : IsBoundedCover D 𝒱)
    (hDisj : IsScaleDisjointFamily ε 𝒱) (hSep : ∀ a ∈ A, ∀ b ∈ B, D + 4 * ε < dist a b) :
    ∃ L : Set X, L ⊆ S \ ⋃₀ 𝒱 ∧ IsEpsPartitionOn ε S L A B := by
  obtain ⟨U, W, hUo, hWo, hAU, hBW, hUW, hL⟩ :=
    exists_epsPartitionOn_of_isScaleDisjointFamily S A B hε hD hBdd hDisj hSep
  refine ⟨S \ (U ∪ W), fun x hx ↦ ⟨hx.1, (hL x hx).2.2⟩,
    ⟨U, W, hUo, hWo, inter_subset_right.trans hAU, inter_subset_right.trans hBW,
      hUW.mono inter_subset_right inter_subset_right, rfl⟩,
    fun x hx a ha ↦ by linarith [(hL x hx).1 a ha.2],
    fun x hx b hb ↦ by linarith [(hL x hx).2.1 b hb.2]⟩

end EpsPartitions

end Metric

section CubesAndEngelking

/-- The closed axis-aligned cube $[0, B]^n$ inside `Fin n → ℝ` (with the `ℓ^∞` metric). -/
def cubeSet (B : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) B}

/-- Definitional formula for `cubeSet`. -/
theorem cubeSet_def (B : ℝ) (n : ℕ) :
    cubeSet B n = {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) B} := rfl

/-- Membership characterization of `cubeSet`. -/
@[simp, grind =] theorem mem_cubeSet_iff {B : ℝ} {n : ℕ} {x : Fin n → ℝ} :
    x ∈ cubeSet B n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B := .rfl

/-- The lower `i`-th face $\{x \in [0, B]^n \mid x_i = 0\}$ of `cubeSet B n`. -/
def cubeFaceNeg (B : ℝ) (n : ℕ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x ∈ cubeSet B n | x i = 0}

/-- Definitional formula for `cubeFaceNeg`. -/
theorem cubeFaceNeg_def (B : ℝ) (n : ℕ) (i : Fin n) :
    cubeFaceNeg B n i = {x ∈ cubeSet B n | x i = 0} := rfl

/-- Membership characterization of `cubeFaceNeg`. -/
@[simp, grind =] theorem mem_cubeFaceNeg_iff {B : ℝ} {n : ℕ} {i : Fin n} {x : Fin n → ℝ} :
    x ∈ cubeFaceNeg B n i ↔ x ∈ cubeSet B n ∧ x i = 0 := .rfl

/-- The upper `i`-th face $\{x \in [0, B]^n \mid x_i = B\}$ of `cubeSet B n`. -/
def cubeFacePos (B : ℝ) (n : ℕ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x ∈ cubeSet B n | x i = B}

/-- Definitional formula for `cubeFacePos`. -/
theorem cubeFacePos_def (B : ℝ) (n : ℕ) (i : Fin n) :
    cubeFacePos B n i = {x ∈ cubeSet B n | x i = B} := rfl

/-- Membership characterization of `cubeFacePos`. -/
@[simp, grind =] theorem mem_cubeFacePos_iff {B : ℝ} {n : ℕ} {i : Fin n} {x : Fin n → ℝ} :
    x ∈ cubeFacePos B n i ↔ x ∈ cubeSet B n ∧ x i = B := .rfl

/-- Every lower face is contained in `cubeSet B n`. -/
theorem cubeFaceNeg_subset_cubeSet (B : ℝ) (n : ℕ) (i : Fin n) :
    cubeFaceNeg B n i ⊆ cubeSet B n := fun _ hx ↦ hx.1

/-- Every upper face is contained in `cubeSet B n`. -/
theorem cubeFacePos_subset_cubeSet (B : ℝ) (n : ℕ) (i : Fin n) :
    cubeFacePos B n i ⊆ cubeSet B n := fun _ hx ↦ hx.1

/-- For `0 ≤ B`, `cubeSet B n` is nonempty. -/
theorem cubeSet_nonempty {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : (cubeSet B n).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hB⟩⟩

/-- For `0 ≤ B`, every lower face `cubeFaceNeg B n i` is nonempty. -/
theorem cubeFaceNeg_nonempty {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (i : Fin n) :
    (cubeFaceNeg B n i).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, hB⟩, rfl⟩

/-- For `0 ≤ B`, every upper face `cubeFacePos B n i` is nonempty. -/
theorem cubeFacePos_nonempty {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (i : Fin n) :
    (cubeFacePos B n i).Nonempty := ⟨fun _ ↦ B, fun _ ↦ ⟨hB, le_rfl⟩, rfl⟩

private lemma cubeSet_eq_pi (B : ℝ) (n : ℕ) :
    cubeSet B n = Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) B := by
  ext; simp only [mem_cubeSet_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- `cubeSet B n` is closed in `Fin n → ℝ`. -/
theorem isClosed_cubeSet (B : ℝ) (n : ℕ) : IsClosed (cubeSet B n) :=
  cubeSet_eq_pi B n ▸ isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- `cubeSet B n` is compact in `Fin n → ℝ`. -/
theorem isCompact_cubeSet (B : ℝ) (n : ℕ) : IsCompact (cubeSet B n) :=
  cubeSet_eq_pi B n ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `cubeSet B n` is convex in `Fin n → ℝ`. -/
theorem convex_cubeSet (B : ℝ) (n : ℕ) : Convex ℝ (cubeSet B n) :=
  cubeSet_eq_pi B n ▸ convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) B

/-- Every lower face `cubeFaceNeg B n i` is closed in `Fin n → ℝ`. -/
theorem isClosed_cubeFaceNeg (B : ℝ) (n : ℕ) (i : Fin n) : IsClosed (cubeFaceNeg B n i) :=
  (isClosed_cubeSet B n).inter (isClosed_eq (continuous_apply i) continuous_const)

/-- Every upper face `cubeFacePos B n i` is closed in `Fin n → ℝ`. -/
theorem isClosed_cubeFacePos (B : ℝ) (n : ℕ) (i : Fin n) : IsClosed (cubeFacePos B n i) :=
  (isClosed_cubeSet B n).inter (isClosed_eq (continuous_apply i) continuous_const)

/-- Opposite faces `cubeFacePos B n i` and `cubeFaceNeg B n i` lie at distance at least `B`. -/
theorem le_dist_of_mem_cubeFacePos_of_mem_cubeFaceNeg {B : ℝ} {n : ℕ} {i : Fin n}
    {a b : Fin n → ℝ} (ha : a ∈ cubeFacePos B n i) (hb : b ∈ cubeFaceNeg B n i) :
    B ≤ dist a b := by
  have hB : 0 ≤ B := (ha.1 i).1.trans (ha.1 i).2
  have hdist : dist (a i) (b i) = B := by
    rw [ha.2, hb.2, Real.dist_eq, sub_zero, abs_of_nonneg hB]
  exact hdist ▸ dist_le_pi_dist a b i

/-- For `0 < B`, opposite faces `cubeFacePos B n i` and `cubeFaceNeg B n i` are disjoint. -/
theorem disjoint_cubeFacePos_cubeFaceNeg {B : ℝ} (hB : 0 < B) (n : ℕ) (i : Fin n) :
    Disjoint (cubeFacePos B n i) (cubeFaceNeg B n i) :=
  Set.disjoint_left.mpr fun _ ha hb ↦ hB.ne' (ha.2.symm.trans hb.2)

/-- **Engelking's cube partition theorem** (Lemma 1.8.14): if `0 < B` and
$L_0 = [0, B]^n \supseteq L_1 \supseteq \dots \supseteq L_n$ is a sequence of subsets such that
for every $k \in \mathrm{Fin}\,n$, $L_{k+1}$ is a partition on $L_k$ between the opposite faces
`cubeFacePos B n k` and `cubeFaceNeg B n k`, then $L_n$ is nonempty. -/
theorem exists_mem_cubeSet_of_forall_isPartitionOn {B : ℝ} (hB : 0 < B) (n : ℕ)
    (L : Fin (n + 1) → Set (Fin n → ℝ)) (hL₀ : L 0 = cubeSet B n)
    (hL : ∀ k : Fin n, IsPartitionOn (L k.castSucc) (L k.succ)
      (cubeFacePos B n k) (cubeFaceNeg B n k)) :
    (L (Fin.last n)).Nonempty := by
  have hL_closed : ∀ j : Fin (n + 1), IsClosed (L j) := fun ⟨m, hm⟩ ↦ by
    induction m with
    | zero => simpa [hL₀] using isClosed_cubeSet B n
    | succ m ih =>
      exact (hL ⟨m, Nat.lt_of_succ_lt_succ hm⟩).isClosed_of_isClosed (ih (Nat.lt_of_succ_lt hm))
  choose U W hUo hWo hAU hBW hUW hLsucc using fun k : Fin n ↦ hL k
  let P : Fin n → Set (Fin n → ℝ) := fun k ↦ cubeFaceNeg B n k ∪ (L k.castSucc \ U k)
  let Q : Fin n → Set (Fin n → ℝ) := fun k ↦ cubeFacePos B n k ∪ (L k.castSucc \ W k)
  have hP_closed : ∀ k, IsClosed (P k) := fun k ↦
    (isClosed_cubeFaceNeg B n k).union ((hL_closed k.castSucc).sdiff (hUo k))
  have hQ_closed : ∀ k, IsClosed (Q k) := fun k ↦
    (isClosed_cubeFacePos B n k).union ((hL_closed k.castSucc).sdiff (hWo k))
  have hP_ne : ∀ k, (P k).Nonempty := fun k ↦
    (cubeFaceNeg_nonempty hB.le n k).mono subset_union_left
  have hQ_ne : ∀ k, (Q k).Nonempty := fun k ↦
    (cubeFacePos_nonempty hB.le n k).mono subset_union_left
  have hneg_disj_Q : ∀ k, Disjoint (cubeFaceNeg B n k) (Q k) := fun k ↦
    Set.disjoint_left.mpr fun x hxNeg hxQ ↦ by
      rcases hxQ with hxPos | ⟨hxL, hxnW⟩
      · exact Set.disjoint_left.mp (disjoint_cubeFacePos_cubeFaceNeg hB n k) hxPos hxNeg
      · exact hxnW (hBW k ⟨hxL, hxNeg⟩)
  have hpos_disj_P : ∀ k, Disjoint (cubeFacePos B n k) (P k) := fun k ↦
    Set.disjoint_left.mpr fun x hxPos hxP ↦ by
      rcases hxP with hxNeg | ⟨hxL, hxnU⟩
      · exact Set.disjoint_left.mp (disjoint_cubeFacePos_cubeFaceNeg hB n k) hxPos hxNeg
      · exact hxnU (hAU k ⟨hxL, hxPos⟩)
  have hPQ_sub : ∀ k, P k ∩ Q k ⊆ L k.succ := fun k x ⟨hxP, hxQ⟩ ↦ by
    rcases hxP with hxNeg | ⟨hxL, hxnU⟩
    · exact (Set.disjoint_left.mp (hneg_disj_Q k) hxNeg hxQ).elim
    · rcases hxQ with hxPos | ⟨-, hxnW⟩
      · exact (Set.disjoint_left.mp (hpos_disj_P k) hxPos (Or.inr ⟨hxL, hxnU⟩)).elim
      · rw [hLsucc k]; exact ⟨hxL, fun hmem ↦ hmem.elim hxnU hxnW⟩
  let d : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ Metric.infDist x (P k) - Metric.infDist x (Q k)
  have hd_cont : ∀ k, Continuous (d k) := fun k ↦
    (Metric.continuous_infDist_pt (P k)).sub (Metric.continuous_infDist_pt (Q k))
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x k ↦ min B (max 0 (x k - d k x))
  have hT_cont : Continuous T := continuous_pi fun k ↦
    continuous_const.min (continuous_const.max ((continuous_apply k).sub (hd_cont k)))
  have hT_maps : MapsTo T (cubeSet B n) (cubeSet B n) := fun x _ k ↦
    ⟨le_min hB.le (le_max_left 0 _), min_le_left B _⟩
  let f : C(cubeSet B n, cubeSet B n) :=
    ⟨hT_maps.restrict T (cubeSet B n) (cubeSet B n),
      (hT_cont.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨⟨x, hx_cube⟩, hfx⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_cubeSet B n) (convex_cubeSet B n) (cubeSet_nonempty hB.le n) f
  have hx_fix : ∀ k : Fin n, min B (max 0 (x k - d k x)) = x k := fun k ↦
    congr_fun (congr_arg Subtype.val hfx) k
  have hd_zero : ∀ k : Fin n, d k x = 0 := fun k ↦ by
    rcases lt_trichotomy (d k x) 0 with hlt | heq | hgt
    · have hmax : max 0 (x k - d k x) = x k - d k x :=
        max_eq_right (by linarith [(hx_cube k).1])
      have hfixk := hx_fix k
      rw [hmax] at hfixk
      have hx_eq_B : x k = B := by
        rcases le_total B (x k - d k x) with hBle | hleB
        · rw [min_eq_left hBle] at hfixk; exact hfixk.symm
        · rw [min_eq_right hleB] at hfixk; linarith
      have hx_pos : x ∈ cubeFacePos B n k := ⟨hx_cube, hx_eq_B⟩
      have hq0 : Metric.infDist x (Q k) = 0 := Metric.infDist_zero_of_mem (Or.inl hx_pos)
      have hp_pos : 0 < Metric.infDist x (P k) :=
        ((hP_closed k).notMem_iff_infDist_pos (hP_ne k)).mp
          (fun hxP ↦ Set.disjoint_left.mp (hpos_disj_P k) hx_pos hxP)
      have hdk_pos : 0 < d k x := by dsimp only [d]; linarith
      linarith
    · exact heq
    · have hmin : min B (max 0 (x k - d k x)) = max 0 (x k - d k x) :=
        min_eq_right (max_le hB.le (by linarith [(hx_cube k).2]))
      have hfixk := hx_fix k
      rw [hmin] at hfixk
      have hx_eq_zero : x k = 0 := by
        rcases le_total 0 (x k - d k x) with h0le | hle0
        · rw [max_eq_right h0le] at hfixk; linarith
        · rw [max_eq_left hle0] at hfixk; exact hfixk.symm
      have hx_neg : x ∈ cubeFaceNeg B n k := ⟨hx_cube, hx_eq_zero⟩
      have hp0 : Metric.infDist x (P k) = 0 := Metric.infDist_zero_of_mem (Or.inl hx_neg)
      have hq_pos : 0 < Metric.infDist x (Q k) :=
        ((hQ_closed k).notMem_iff_infDist_pos (hQ_ne k)).mp
          (fun hxQ ↦ Set.disjoint_left.mp (hneg_disj_Q k) hx_neg hxQ)
      have hdk_neg : d k x < 0 := by dsimp only [d]; linarith
      linarith
  have hx_mem : ∀ m : ℕ, ∀ hm : m ≤ n, x ∈ L ⟨m, Nat.lt_succ_of_le hm⟩ := fun m ↦ by
    induction m with
    | zero => intro _; change x ∈ L 0; rwa [hL₀]
    | succ m ih =>
      intro hm
      let k : Fin n := ⟨m, hm⟩
      have hxm : x ∈ L k.castSucc := ih (Nat.le_of_lt hm)
      have hd_eq : Metric.infDist x (P k) = Metric.infDist x (Q k) := sub_eq_zero.mp (hd_zero k)
      have hxPQ : x ∈ P k ∨ x ∈ Q k := by
        by_cases hxU : x ∈ U k
        · exact Or.inr (Or.inr ⟨hxm, fun hxW ↦ Set.disjoint_left.mp (hUW k) ⟨hxm, hxU⟩ ⟨hxm, hxW⟩⟩)
        · exact Or.inl (Or.inr ⟨hxm, hxU⟩)
      refine hPQ_sub k ?_
      rcases hxPQ with hxP | hxQ
      · exact ⟨hxP, ((hQ_closed k).mem_iff_infDist_zero (hQ_ne k)).mpr
          (by rw [← hd_eq]; exact Metric.infDist_zero_of_mem hxP)⟩
      · exact ⟨((hP_closed k).mem_iff_infDist_zero (hP_ne k)).mpr
          (by rw [hd_eq]; exact Metric.infDist_zero_of_mem hxQ), hxQ⟩
  exact ⟨x, hx_mem n le_rfl⟩

/-- Nonemptiness witness in dimension `1`: the empty set is never a partition of `cubeSet B 1`
between its opposite faces for `0 < B`. -/
theorem not_isPartitionOn_empty_cubeSet_one {B : ℝ} (hB : 0 < B) :
    ¬ IsPartitionOn (cubeSet B 1) ∅ (cubeFacePos B 1 0) (cubeFaceNeg B 1 0) := fun h ↦ by
  let L : Fin 2 → Set (Fin 1 → ℝ) := ![cubeSet B 1, ∅]
  obtain ⟨x, hx⟩ := exists_mem_cubeSet_of_forall_isPartitionOn hB 1 L rfl fun k ↦ by
    fin_cases k; exact h
  exact hx

end CubesAndEngelking

namespace Metric

private noncomputable def faceEmbed {n : ℕ} (k : Fin n) (val : ℝ) (y : Fin k.val → ℝ) :
    Fin n → ℝ :=
  fun j ↦ if h : j.val < k.val then y ⟨j.val, h⟩ else if j = k then val else 0

private lemma continuous_faceEmbed {n : ℕ} (k : Fin n) (val : ℝ) : Continuous (faceEmbed k val) :=
  continuous_pi fun j ↦ by
    dsimp only [faceEmbed]; split_ifs with h1 _
    · exact continuous_apply (⟨j.val, h1⟩ : Fin k.val)
    · exact continuous_const
    · exact continuous_const

private lemma faceEmbed_mem_cubeSet {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (k : Fin n) {val : ℝ}
    (hval : 0 ≤ val ∧ val ≤ B) {y : Fin k.val → ℝ} (hy : y ∈ cubeSet B k.val) :
    faceEmbed k val y ∈ cubeSet B n := fun j ↦ by
  dsimp only [faceEmbed]; split_ifs <;> [exact hy _; exact hval; exact ⟨le_rfl, hB⟩]

private lemma exists_mem_iterated_face {B : ℝ} (hB : 0 < B) {n : ℕ} (k : Fin n)
    (U W : Fin n → Set (Fin n → ℝ)) (hUo : ∀ i, IsOpen (U i)) (hWo : ∀ i, IsOpen (W i))
    (hFU : ∀ i, cubeFacePos B n i ⊆ U i) (hFW : ∀ i, cubeFaceNeg B n i ⊆ W i)
    (hUW : ∀ i, Disjoint (U i) (W i)) (val : ℝ) (hval : 0 ≤ val ∧ val ≤ B)
    (L : Fin (n + 1) → Set (Fin n → ℝ)) (hL₀ : L 0 = cubeSet B n)
    (hLsucc : ∀ i : Fin n, L i.succ = L i.castSucc \ (U i ∪ W i)) :
    ∃ y ∈ cubeSet B k.val, faceEmbed k val y ∈ L k.castSucc := by
  let U' : Fin k.val → Set (Fin k.val → ℝ) :=
      fun r ↦ faceEmbed k val ⁻¹' U ⟨r.val, lt_trans r.isLt k.isLt⟩
  let W' : Fin k.val → Set (Fin k.val → ℝ) :=
      fun r ↦ faceEmbed k val ⁻¹' W ⟨r.val, lt_trans r.isLt k.isLt⟩
  let M : ℕ → Set (Fin k.val → ℝ) := fun m ↦ Nat.rec (cubeSet B k.val)
    (fun j prev ↦ if hj : j < k.val then prev \ (U' ⟨j, hj⟩ ∪ W' ⟨j, hj⟩) else prev) m
  let Mf : Fin (k.val + 1) → Set (Fin k.val → ℝ) := fun j ↦ M j.val
  have hMf_succ : ∀ r : Fin k.val, Mf r.succ = Mf r.castSucc \ (U' r ∪ W' r) := fun r ↦ by
    change M (r.val + 1) = M r.val \ (U' r ∪ W' r); simp only [M, r.isLt, ↓reduceDIte]
  have hMf_part : ∀ r : Fin k.val,
      IsPartitionOn (Mf r.castSucc) (Mf r.succ) (cubeFacePos B k.val r) (cubeFaceNeg B k.val r) :=
    fun r ↦ ⟨U' r, W' r, (hUo _).preimage (continuous_faceEmbed k val),
      (hWo _).preimage (continuous_faceEmbed k val),
      fun y ⟨_, hy⟩ ↦ hFU _ ⟨faceEmbed_mem_cubeSet hB.le k hval hy.1,
        by simp [faceEmbed, r.isLt, hy.2]⟩,
      fun y ⟨_, hy⟩ ↦ hFW _ ⟨faceEmbed_mem_cubeSet hB.le k hval hy.1,
        by simp [faceEmbed, r.isLt, hy.2]⟩,
      ((hUW _).preimage (faceEmbed k val)).mono inter_subset_right inter_subset_right, hMf_succ r⟩
  obtain ⟨y, hy⟩ := exists_mem_cubeSet_of_forall_isPartitionOn hB k.val Mf rfl hMf_part
  have hy_sub : ∀ m : ℕ, ∀ hm : m ≤ k.val, y ∈ M m →
      faceEmbed k val y ∈ L ⟨m, (lt_of_le_of_lt hm k.isLt).trans_le (Nat.le_succ n)⟩ := fun m ↦ by
    induction m with
    | zero =>
      intro _ hy0; change faceEmbed k val y ∈ L 0; rw [hL₀]
      exact faceEmbed_mem_cubeSet hB.le k hval hy0
    | succ m ih =>
      intro hm hym
      have hm_lt : m < k.val := hm
      have hym' : y ∈ M m \ (U' ⟨m, hm_lt⟩ ∪ W' ⟨m, hm_lt⟩) := by
        simpa only [M, hm_lt, ↓reduceDIte] using hym
      have hLprev : faceEmbed k val y ∈ L (⟨m, lt_trans hm_lt k.isLt⟩ : Fin n).castSucc :=
        ih (Nat.le_of_lt hm_lt) hym'.1
      change faceEmbed k val y ∈ L (⟨m, lt_trans hm_lt k.isLt⟩ : Fin n).succ
      rw [hLsucc ⟨m, lt_trans hm_lt k.isLt⟩]
      exact ⟨hLprev, hym'.2⟩
  have hy_cube : y ∈ cubeSet B k.val := by
    have hrec : ∀ m : ℕ, M m ⊆ cubeSet B k.val := fun m ↦ by
      induction m with
      | zero => exact Subset.rfl
      | succ m ih => dsimp only [M]; split_ifs <;> [exact sdiff_subset.trans ih; exact ih]
    exact hrec k.val hy
  exact ⟨y, hy_cube, hy_sub k.val le_rfl hy⟩

/-- **Iterated $\varepsilon$-partition theorem on `[0, B]^n`**: if $0 < B$,
$0 < \varepsilon < B / 6$, and $(\mathcal{U}_k)_{k \in \mathrm{Fin}\,n}$ are $\varepsilon$-disjoint
and $(B / 3)$-bounded families in `Fin n → ℝ`, then there exists a decreasing sequence
$L_0 = [0, B]^n \supseteq L_1 \supseteq \dots \supseteq L_n$ such that each $L_{k+1}$ is an
$\varepsilon$-partition on $L_k$ between `cubeFacePos B n k` and `cubeFaceNeg B n k` avoiding
$\bigcup \mathcal{U}_k$, both $L_k \cap F_k^+$ and $L_k \cap F_k^-$ are nonempty for all $k$, and
$L_n$ is nonempty. -/
theorem exists_iterated_epsPartitionOn_cubeSet {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hεB : 6 * ε < B) (n : ℕ) (𝒰 : Fin n → Set (Set (Fin n → ℝ)))
    (hDisj : ∀ k : Fin n, IsScaleDisjointFamily ε (𝒰 k))
    (hBdd : ∀ k : Fin n, IsBoundedCover (B / 3) (𝒰 k)) :
    ∃ L : Fin (n + 1) → Set (Fin n → ℝ),
      L 0 = cubeSet B n ∧
      (∀ k : Fin n,
        L k.succ ⊆ L k.castSucc \ ⋃₀ 𝒰 k ∧
        IsEpsPartitionOn ε (L k.castSucc) (L k.succ) (cubeFacePos B n k) (cubeFaceNeg B n k) ∧
        (L k.castSucc ∩ cubeFacePos B n k).Nonempty ∧
        (L k.castSucc ∩ cubeFaceNeg B n k).Nonempty) ∧
      (L (Fin.last n)).Nonempty := by
  have hsep : ∀ k : Fin n, ∀ a ∈ cubeFacePos B n k, ∀ b ∈ cubeFaceNeg B n k,
      B / 3 + 4 * ε < dist a b := fun k a ha b hb ↦ by
    linarith [le_dist_of_mem_cubeFacePos_of_mem_cubeFaceNeg ha hb]
  choose U W hUo hWo hFU hFW hUW hstep_prop using fun k : Fin n ↦
    exists_epsPartitionOn_of_isScaleDisjointFamily (cubeSet B n)
      (cubeFacePos B n k) (cubeFaceNeg B n k) hε (by positivity) (hBdd k) (hDisj k) (hsep k)
  let Lnat : ℕ → Set (Fin n → ℝ) := fun m ↦ Nat.rec (cubeSet B n)
    (fun j prev ↦ if hj : j < n then prev \ (U ⟨j, hj⟩ ∪ W ⟨j, hj⟩) else prev) m
  let L : Fin (n + 1) → Set (Fin n → ℝ) := fun j ↦ Lnat j.val
  have hL₀ : L 0 = cubeSet B n := rfl
  have hLsucc : ∀ k : Fin n, L k.succ = L k.castSucc \ (U k ∪ W k) := fun k ↦ by
    change Lnat (k.val + 1) = Lnat k.val \ (U k ∪ W k); simp only [Lnat, k.isLt, ↓reduceDIte]
  have hLsub : ∀ j : Fin (n + 1), L j ⊆ cubeSet B n := fun ⟨m, hm⟩ ↦ by
    induction m with
    | zero => exact Subset.rfl
    | succ m ih =>
      have hk := ih (Nat.lt_of_succ_lt hm)
      let km : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have heq : L km.succ = L km.castSucc \ (U km ∪ W km) := hLsucc km
      exact heq ▸ sdiff_subset.trans hk
  have hL_part : ∀ k : Fin n,
      IsPartitionOn (L k.castSucc) (L k.succ) (cubeFacePos B n k) (cubeFaceNeg B n k) := fun k ↦
    ⟨U k, W k, hUo k, hWo k, inter_subset_right.trans (hFU k),
      inter_subset_right.trans (hFW k), (hUW k).mono inter_subset_right inter_subset_right,
      hLsucc k⟩
  refine ⟨L, hL₀, fun k ↦ ?_, exists_mem_cubeSet_of_forall_isPartitionOn hB n L hL₀ hL_part⟩
  refine ⟨fun x hx ↦ ?_, ⟨hL_part k, fun x hx a ha ↦ ?_, fun x hx b hb ↦ ?_⟩, ?_, ?_⟩
  · have hx' : x ∈ L k.castSucc \ (U k ∪ W k) := hLsucc k ▸ hx
    exact ⟨hx'.1, (hstep_prop k x ⟨hLsub k.castSucc hx'.1, hx'.2⟩).2.2⟩
  · have hx' : x ∈ L k.castSucc \ (U k ∪ W k) := hLsucc k ▸ hx
    linarith [(hstep_prop k x ⟨hLsub k.castSucc hx'.1, hx'.2⟩).1 a ha.2]
  · have hx' : x ∈ L k.castSucc \ (U k ∪ W k) := hLsucc k ▸ hx
    linarith [(hstep_prop k x ⟨hLsub k.castSucc hx'.1, hx'.2⟩).2.1 b hb.2]
  · obtain ⟨y, hy_cube, hyL⟩ := exists_mem_iterated_face hB k U W hUo hWo hFU hFW hUW B
      ⟨hB.le, le_rfl⟩ L hL₀ hLsucc
    exact ⟨faceEmbed k B y, hyL, faceEmbed_mem_cubeSet hB.le k ⟨hB.le, le_rfl⟩ hy_cube,
      by simp [faceEmbed]⟩
  · obtain ⟨y, hy_cube, hyL⟩ := exists_mem_iterated_face hB k U W hUo hWo hFU hFW hUW 0
      ⟨le_rfl, hB.le⟩ L hL₀ hLsucc
    exact ⟨faceEmbed k 0 y, hyL, faceEmbed_mem_cubeSet hB.le k ⟨le_rfl, hB.le⟩ hy_cube,
      by simp [faceEmbed]⟩

end Metric

section CubicalGrid

/-- Closed cubical grid cell of step `h`, fixed coordinate set `I : Finset (Fin n)`, and integer
coordinates `c : Fin n → ℤ`: `x i = (c i : ℝ) * h` for `i ∈ I`, and
`x j ∈ [(c j : ℝ) * h, ((c j : ℝ) + 1) * h]` for `j ∉ I`. -/
def cubeGridCell {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ i ∈ I, x i = (c i : ℝ) * h) ∧
    (∀ j ∉ I, (c j : ℝ) * h ≤ x j ∧ x j ≤ ((c j : ℝ) + 1) * h)}

/-- Definitional formula for `cubeGridCell`. -/
theorem cubeGridCell_def {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    cubeGridCell h I c = {x : Fin n → ℝ | (∀ i ∈ I, x i = (c i : ℝ) * h) ∧
      (∀ j ∉ I, (c j : ℝ) * h ≤ x j ∧ x j ≤ ((c j : ℝ) + 1) * h)} := rfl

/-- Membership characterization of `cubeGridCell`. -/
@[simp, grind =] theorem mem_cubeGridCell_iff {n : ℕ} {h : ℝ} {I : Finset (Fin n)}
    {c : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ cubeGridCell h I c ↔
      (∀ i ∈ I, x i = (c i : ℝ) * h) ∧
        (∀ j ∉ I, (c j : ℝ) * h ≤ x j ∧ x j ≤ ((c j : ℝ) + 1) * h) := .rfl

/-- Relative interior of `cubeGridCell h I c`: `x i = (c i : ℝ) * h` for `i ∈ I`, and
`(c j : ℝ) * h < x j < ((c j : ℝ) + 1) * h` for `j ∉ I`. -/
def cubeGridCellRelInt {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ i ∈ I, x i = (c i : ℝ) * h) ∧
    (∀ j ∉ I, (c j : ℝ) * h < x j ∧ x j < ((c j : ℝ) + 1) * h)}

/-- Definitional formula for `cubeGridCellRelInt`. -/
theorem cubeGridCellRelInt_def {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    cubeGridCellRelInt h I c = {x : Fin n → ℝ | (∀ i ∈ I, x i = (c i : ℝ) * h) ∧
      (∀ j ∉ I, (c j : ℝ) * h < x j ∧ x j < ((c j : ℝ) + 1) * h)} := rfl

/-- Membership characterization of `cubeGridCellRelInt`. -/
@[simp, grind =] theorem mem_cubeGridCellRelInt_iff {n : ℕ} {h : ℝ} {I : Finset (Fin n)}
    {c : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ cubeGridCellRelInt h I c ↔
      (∀ i ∈ I, x i = (c i : ℝ) * h) ∧
        (∀ j ∉ I, (c j : ℝ) * h < x j ∧ x j < ((c j : ℝ) + 1) * h) := .rfl

/-- Relative boundary of `cubeGridCell h I c`, equal to
`cubeGridCell h I c \ cubeGridCellRelInt h I c`. -/
def cubeGridCellBoundary {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) : Set (Fin n → ℝ) :=
  cubeGridCell h I c \ cubeGridCellRelInt h I c

/-- Definitional formula for `cubeGridCellBoundary`. -/
theorem cubeGridCellBoundary_def {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    cubeGridCellBoundary h I c = cubeGridCell h I c \ cubeGridCellRelInt h I c := rfl

/-- Membership characterization of `cubeGridCellBoundary`. -/
@[simp, grind =] theorem mem_cubeGridCellBoundary_iff {n : ℕ} {h : ℝ} {I : Finset (Fin n)}
    {c : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ cubeGridCellBoundary h I c ↔
      x ∈ cubeGridCell h I c ∧ x ∉ cubeGridCellRelInt h I c := .rfl

/-- The relative interior of a grid cell is contained in the cell. -/
theorem cubeGridCellRelInt_subset_cubeGridCell {n : ℕ} (h : ℝ) (I : Finset (Fin n))
    (c : Fin n → ℤ) : cubeGridCellRelInt h I c ⊆ cubeGridCell h I c :=
  fun _ hx ↦ ⟨hx.1, fun j hj ↦ ⟨(hx.2 j hj).1.le, (hx.2 j hj).2.le⟩⟩

/-- The relative boundary of a grid cell is contained in the cell. -/
theorem cubeGridCellBoundary_subset_cubeGridCell {n : ℕ} (h : ℝ) (I : Finset (Fin n))
    (c : Fin n → ℤ) : cubeGridCellBoundary h I c ⊆ cubeGridCell h I c := sdiff_subset

/-- A `0`-dimensional grid cell (`I = Finset.univ`) has empty relative boundary. -/
@[simp] theorem cubeGridCellBoundary_univ {n : ℕ} (h : ℝ) (c : Fin n → ℤ) :
    cubeGridCellBoundary h Finset.univ c = ∅ := by
  ext x; simp [cubeGridCellBoundary, cubeGridCell, cubeGridCellRelInt]

private lemma cubeGridCell_eq_pi {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    cubeGridCell h I c = Set.univ.pi fun i : Fin n ↦
      if i ∈ I then {(c i : ℝ) * h} else Set.Icc ((c i : ℝ) * h) (((c i : ℝ) + 1) * h) := by
  ext x; simp only [mem_cubeGridCell_iff, Set.mem_univ_pi]
  refine ⟨fun ⟨hI, hnI⟩ i ↦ by by_cases hi : i ∈ I <;> simp [hi, hI, hnI], fun hx ↦ ⟨fun i hi ↦ ?_,
    fun j hj ↦ ?_⟩⟩
  · simpa [hi] using hx i
  · simpa [hj] using hx j

/-- Every cubical grid cell `cubeGridCell h I c` is closed in `Fin n → ℝ`. -/
theorem isClosed_cubeGridCell {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    IsClosed (cubeGridCell h I c) :=
  cubeGridCell_eq_pi h I c ▸ isClosed_set_pi fun _ _ ↦ by
    split_ifs <;> [exact isClosed_singleton; exact isClosed_Icc]

/-- Every cubical grid cell `cubeGridCell h I c` is compact in `Fin n → ℝ`. -/
theorem isCompact_cubeGridCell {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    IsCompact (cubeGridCell h I c) :=
  cubeGridCell_eq_pi h I c ▸ isCompact_univ_pi fun _ ↦ by
    split_ifs <;> [exact isCompact_singleton; exact isCompact_Icc]

/-- Every cubical grid cell `cubeGridCell h I c` is convex in `Fin n → ℝ`. -/
theorem convex_cubeGridCell {n : ℕ} (h : ℝ) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    Convex ℝ (cubeGridCell h I c) :=
  cubeGridCell_eq_pi h I c ▸ convex_pi fun _ _ ↦ by
    split_ifs <;> [exact convex_singleton _; exact convex_Icc _ _]

/-- For `0 ≤ h`, every cubical grid cell `cubeGridCell h I c` is nonempty. -/
theorem cubeGridCell_nonempty {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (I : Finset (Fin n)) (c : Fin n → ℤ) :
    (cubeGridCell h I c).Nonempty :=
  ⟨fun i ↦ (c i : ℝ) * h, fun _ _ ↦ rfl, fun j _ ↦ ⟨le_rfl, by nlinarith⟩⟩

/-- For `0 ≤ h`, every cubical grid cell `cubeGridCell h I c` is connected. -/
theorem isConnected_cubeGridCell {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (I : Finset (Fin n))
    (c : Fin n → ℤ) : IsConnected (cubeGridCell h I c) :=
  (convex_cubeGridCell h I c).isConnected (cubeGridCell_nonempty hh I c)

/-- In the `ℓ^∞` metric on `Fin n → ℝ`, any two points in `cubeGridCell h I c` (`0 ≤ h`) have
distance at most `h`. -/
theorem dist_le_of_mem_cubeGridCell {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {I : Finset (Fin n)}
    {c : Fin n → ℤ} {x y : Fin n → ℝ} (hx : x ∈ cubeGridCell h I c)
    (hy : y ∈ cubeGridCell h I c) : dist x y ≤ h := by
  refine (dist_pi_le_iff hh).mpr fun i ↦ ?_
  by_cases hi : i ∈ I
  · rw [hx.1 i hi, hy.1 i hi, dist_self]; exact hh
  · obtain ⟨hx1, hx2⟩ := hx.2 i hi; obtain ⟨hy1, hy2⟩ := hy.2 i hi
    rw [Real.dist_eq, abs_le]; constructor <;> linarith

/-- Distinct same-codimension grid cells of positive step `h` have relative interiors disjoint from
all other cells of the same codimension. -/
theorem eq_of_mem_cubeGridCellRelInt_of_mem_cubeGridCell {n : ℕ} {h : ℝ} (hh : 0 < h)
    {I₁ I₂ : Finset (Fin n)} {c₁ c₂ : Fin n → ℤ} (hcard : I₁.card = I₂.card)
    {x : Fin n → ℝ} (hx₁ : x ∈ cubeGridCellRelInt h I₁ c₁)
    (hx₂ : x ∈ cubeGridCell h I₂ c₂) : I₁ = I₂ ∧ c₁ = c₂ := by
  have hsub : I₂ ⊆ I₁ := fun i hi₂ ↦ by
    by_contra hni₁
    have hlt := hx₁.2 i hni₁
    rw [hx₂.1 i hi₂] at hlt
    have h1z : c₁ i < c₂ i := Int.cast_lt.mp (lt_of_mul_lt_mul_right hlt.1 hh.le)
    have h2z : c₂ i < c₁ i + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right hlt.2 hh.le
    omega
  have hI : I₁ = I₂ := (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  subst hI
  refine ⟨rfl, funext fun i ↦ ?_⟩
  by_cases hi : i ∈ I₁
  · exact Int.cast_injective (mul_right_cancel₀ hh.ne' ((hx₁.1 i hi).symm.trans (hx₂.1 i hi)))
  · have hlt := hx₁.2 i hi; have hle := hx₂.2 i hi
    have h1z : c₁ i < c₂ i + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt.1 hle.2) hh.le
    have h2z : c₂ i < c₁ i + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (lt_of_le_of_lt hle.1 hlt.2) hh.le
    omega

/-- In a finite union `K` of same-codimension grid cells of step `h > 0`, the relative interior of
every cell in `𝒬` is relatively open in `K`. -/
theorem exists_isOpen_inter_eq_cubeGridCellRelInt {n r : ℕ} {h : ℝ} (hh : 0 < h)
    (𝒬 : Finset (Finset (Fin n) × (Fin n → ℤ))) (hcard : ∀ q ∈ 𝒬, q.1.card = r)
    {q : Finset (Fin n) × (Fin n → ℤ)} (hq : q ∈ 𝒬) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧
      (⋃ p ∈ 𝒬, cubeGridCell h p.1 p.2) ∩ V = cubeGridCellRelInt h q.1 q.2 := by
  classical
  let B : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | ∀ j ∉ q.1, (q.2 j : ℝ) * h < x j ∧ x j < ((q.2 j : ℝ) + 1) * h}
  have hB_open : IsOpen B := by
    have heq : B = ⋂ j : {j : Fin n // j ∉ q.1},
        (fun x : Fin n → ℝ ↦ x j.val) ⁻¹'
          Set.Ioo ((q.2 j.val : ℝ) * h) (((q.2 j.val : ℝ) + 1) * h) := by ext; simp [B]
    exact heq ▸ isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (continuous_apply j.val)
  let F : Set (Fin n → ℝ) := ⋃ p ∈ 𝒬.erase q, cubeGridCell h p.1 p.2
  have hF_closed : IsClosed F := isClosed_biUnion_finset fun p _ ↦ isClosed_cubeGridCell h p.1 p.2
  refine ⟨B \ F, hB_open.sdiff hF_closed, ?_⟩
  ext x
  refine ⟨fun ⟨hxK, hxB, hxnF⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨p, hp𝒬, hxp⟩ := Set.mem_iUnion₂.mp hxK
    have hpq : p = q := by
      by_contra hne; exact hxnF (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_erase.mpr ⟨hne, hp𝒬⟩, hxp⟩)
    subst hpq; exact ⟨hxp.1, hxB⟩
  · refine ⟨Set.mem_iUnion₂.mpr ⟨q, hq, cubeGridCellRelInt_subset_cubeGridCell h q.1 q.2 hx⟩,
      hx.2, fun hxF ↦ ?_⟩
    obtain ⟨p, hp_er, hxp⟩ := Set.mem_iUnion₂.mp hxF
    obtain ⟨hne, hp𝒬⟩ := Finset.mem_erase.mp hp_er
    obtain ⟨h1, h2⟩ := eq_of_mem_cubeGridCellRelInt_of_mem_cubeGridCell hh
      ((hcard q hq).trans (hcard p hp𝒬).symm) hx hxp
    exact hne (Prod.ext h1.symm h2.symm)

private lemma exists_gridCoord_Icc {P : ℕ} (hP : 0 < P) {h t : ℝ} (hh : 0 < h)
    (ht0 : 0 ≤ t) (htP : t ≤ (P : ℝ) * h) :
    ∃ c : ℤ, 0 ≤ c ∧ c < P ∧ (c : ℝ) * h ≤ t ∧ t ≤ ((c : ℝ) + 1) * h := by
  by_cases htop : t = (P : ℝ) * h
  · exact ⟨(P : ℤ) - 1, by omega, by omega, by rw [htop]; push_cast; nlinarith,
      by rw [htop]; push_cast; nlinarith⟩
  · have htlt : t < (P : ℝ) * h := lt_of_le_of_ne htP htop
    refine ⟨⌊t / h⌋, Int.floor_nonneg.mpr (div_nonneg ht0 hh.le),
      Int.floor_lt.mpr (by rw [div_lt_iff₀ hh]; simpa using htlt),
      (le_div_iff₀ hh).mp (Int.floor_le (t / h)),
      ((div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t / h))).le⟩

/-- Exact cubical grid decomposition of `cubeSet ((P : ℝ) * h) n` (`0 < P`, `0 < h`) into
$0$-codimensional cells of step `h`. -/
theorem cubeSet_eq_biUnion_cubeGridCell {P : ℕ} (hP : 0 < P) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    cubeSet ((P : ℝ) * h) n =
      ⋃ c ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (0 : ℤ) P),
        cubeGridCell h ∅ c := by
  ext x
  simp only [mem_cubeSet_iff, Set.mem_iUnion, Fintype.mem_piFinset, Finset.mem_Ico,
    mem_cubeGridCell_iff, Finset.notMem_empty, false_implies, implies_true, true_and,
    exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc, hx⟩ i ↦ ?_⟩
  · choose c hc0 hcP hc_lo hc_hi using fun i ↦ exists_gridCoord_Icc hP hh (hx i).1 (hx i).2
    exact ⟨c, fun i ↦ ⟨hc0 i, hcP i⟩, fun i _ ↦ ⟨hc_lo i, hc_hi i⟩⟩
  · obtain ⟨hc0, hcP⟩ := hc i
    have h0' : (0 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hc0
    have hP' : (c i : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hcP
    exact ⟨le_trans (mul_nonneg h0' hh.le) (hx i not_false).1,
      (hx i not_false).2.trans (mul_le_mul_of_nonneg_right hP' hh.le)⟩

/-- Relative boundary decomposition of a grid cell (`0 ≤ h`) into `(I.card + 1)`-codimensional
cells. -/
theorem cubeGridCellBoundary_eq_biUnion {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (I : Finset (Fin n))
    (c : Fin n → ℤ) :
    cubeGridCellBoundary h I c = ⋃ j ∈ Finset.univ \ I,
      (cubeGridCell h (insert j I) c ∪
        cubeGridCell h (insert j I) (Function.update c j (c j + 1))) := by
  ext x
  constructor
  · rintro ⟨⟨hI, hnI⟩, hnotInt⟩
    have hex : ∃ j ∉ I, ¬ ((c j : ℝ) * h < x j ∧ x j < ((c j : ℝ) + 1) * h) := by
      by_contra hall; push Not at hall; exact hnotInt ⟨hI, hall⟩
    obtain ⟨j, hjI, hjnot⟩ := hex
    refine Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩) ?_
    obtain ⟨hj_lo, hj_hi⟩ := hnI j hjI
    have hcases : x j = (c j : ℝ) * h ∨ x j = ((c j : ℝ) + 1) * h := by
      by_contra hne; push Not at hne
      exact hjnot ⟨lt_of_le_of_ne hj_lo (Ne.symm hne.1), lt_of_le_of_ne hj_hi hne.2⟩
    rcases hcases with hleft | hright
    · exact Or.inl ⟨fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hleft) (hI i),
        fun k hk ↦ hnI k fun hkI ↦ hk (Finset.mem_insert_of_mem hkI)⟩
    · refine Or.inr ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiI
        · rw [Function.update_self, hright]; push_cast; ring
        · rw [Function.update_of_ne (fun heq : i = j ↦ hjI (heq ▸ hiI)), hI i hiI]
      · rw [Function.update_of_ne (fun heq : k = j ↦ hk (heq ▸ Finset.mem_insert_self j I))]
        exact hnI k fun hkI ↦ hk (Finset.mem_insert_of_mem hkI)
  · intro hx
    obtain ⟨j, hj_mem, hj_or⟩ := Set.mem_iUnion₂.mp hx
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj_mem).2
    rcases hj_or with ⟨hI', hnI'⟩ | ⟨hI', hnI'⟩
    · refine ⟨⟨fun i hi ↦ hI' i (Finset.mem_insert_of_mem hi), fun k hk ↦ ?_⟩, fun hxInt ↦ ?_⟩
      · by_cases hkj : k = j
        · subst hkj; have hxk := hI' k (Finset.mem_insert_self k I)
          exact ⟨hxk.ge, hxk.le.trans (by nlinarith)⟩
        · exact hnI' k fun hm ↦ (Finset.mem_insert.mp hm).elim hkj hk
      · have hxj := hI' j (Finset.mem_insert_self j I); linarith [(hxInt.2 j hjI).1]
    · refine ⟨⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩, fun hxInt ↦ ?_⟩
      · simpa [Function.update_of_ne (fun heq : i = j ↦ hjI (heq ▸ hi))] using
          hI' i (Finset.mem_insert_of_mem hi)
      · by_cases hkj : k = j
        · subst hkj
          have hxk : x k = ((c k : ℝ) + 1) * h := by
            have := hI' k (Finset.mem_insert_self k I)
            rw [Function.update_self] at this; push_cast at this; exact this
          exact ⟨by nlinarith, hxk.le⟩
        · simpa [Function.update_of_ne hkj] using
            hnI' k fun hm ↦ (Finset.mem_insert.mp hm).elim hkj hk
      · have hxj : x j = ((c j : ℝ) + 1) * h := by
          have := hI' j (Finset.mem_insert_self j I)
          rw [Function.update_self] at this; push_cast at this; exact this
        linarith [(hxInt.2 j hjI).2]

/-- Subdivision of a grid cell of step `(q : ℝ) * h'` (`0 < q`, `0 < h'`) into cells of step
`h'` with the exact same fixed coordinate set `I`. -/
theorem cubeGridCell_eq_biUnion_subdivide {n q : ℕ} (hq : 0 < q) {h' : ℝ} (hh' : 0 < h')
    (I : Finset (Fin n)) (c : Fin n → ℤ) :
    cubeGridCell ((q : ℝ) * h') I c =
      ⋃ d ∈ Fintype.piFinset (fun j : Fin n ↦
          if j ∈ I then ({0} : Finset ℤ) else Finset.Ico (0 : ℤ) q),
        cubeGridCell h' I (fun j ↦ (q : ℤ) * c j + d j) := by
  classical
  ext x
  simp only [mem_cubeGridCell_iff, Set.mem_iUnion, Fintype.mem_piFinset, exists_prop]
  constructor
  · rintro ⟨hI, hnI⟩
    have hcoord : ∀ j : Fin n, ∃ dj : ℤ,
        dj ∈ (if j ∈ I then ({0} : Finset ℤ) else Finset.Ico (0 : ℤ) q) ∧
        (j ∈ I → x j = ((q : ℤ) * c j + dj : ℝ) * h') ∧
        (j ∉ I → ((q : ℤ) * c j + dj : ℝ) * h' ≤ x j ∧
          x j ≤ (((q : ℤ) * c j + dj : ℝ) + 1) * h') := fun j ↦ by
      by_cases hj : j ∈ I
      · refine ⟨0, by simp [hj], fun _ ↦ ?_, fun hni ↦ (hni hj).elim⟩
        rw [hI j hj]; push_cast; ring
      · obtain ⟨hx_lo, hx_hi⟩ := hnI j hj
        obtain ⟨dj, hdj0, hdjq, hlo, hhi⟩ := exists_gridCoord_Icc hq hh'
          (show 0 ≤ x j - (q : ℝ) * (c j : ℝ) * h' by linarith)
          (show x j - (q : ℝ) * (c j : ℝ) * h' ≤ (q : ℝ) * h' by linarith)
        refine ⟨dj, by simpa [hj] using ⟨hdj0, hdjq⟩, fun hmem ↦ (hj hmem).elim, fun _ ↦ ?_⟩
        constructor <;> push_cast <;> linarith
    choose d hd_mem hdI hdnI using hcoord
    exact ⟨d, hd_mem, fun i hi ↦ by simpa using hdI i hi, fun j hj ↦ by simpa using hdnI j hj⟩
  · rintro ⟨d, hd, hI, hnI⟩
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hdi : d i = 0 := by simpa [hi] using hd i
      have hxi := hI i hi; rw [hdi, add_zero] at hxi; push_cast at hxi; linarith
    · have hdj : 0 ≤ d j ∧ d j < q := by simpa [hj] using hd j
      have hdj0 : (0 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hdj.1
      have hdjq : (d j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hdj.2
      obtain ⟨hlo, hhi⟩ := hnI j hj; push_cast at hlo hhi; constructor <;> nlinarith

/-- Packaged `Finset` cell representation of `cubeSet ((P : ℝ) * h) n` (`0 < P`, `0 < h`). -/
theorem exists_finset_cubeGridCell_cubeSet {P : ℕ} (hP : 0 < P) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ 𝒬 : Finset (Finset (Fin n) × (Fin n → ℤ)),
      (∀ q ∈ 𝒬, q.1.card = 0) ∧
      cubeSet ((P : ℝ) * h) n = ⋃ q ∈ 𝒬, cubeGridCell h q.1 q.2 := by
  let S := Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (0 : ℤ) P)
  refine ⟨S.image fun c ↦ ((∅ : Finset (Fin n)), c), fun q hq ↦ ?_, ?_⟩
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq; simp
  · rw [cubeSet_eq_biUnion_cubeGridCell hP hh n]; ext x; simp [S]

/-- Packaged `Finset` cell representation of a finite union of relative cell boundaries
(`0 ≤ h`). -/
theorem exists_finset_cubeGridCell_of_biUnion_boundary {n r : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (ℳ : Finset (Finset (Fin n) × (Fin n → ℤ))) (hcard : ∀ q ∈ ℳ, q.1.card = r) :
    ∃ 𝒬' : Finset (Finset (Fin n) × (Fin n → ℤ)),
      (∀ q ∈ 𝒬', q.1.card = r + 1) ∧
      (⋃ q ∈ ℳ, cubeGridCellBoundary h q.1 q.2) = ⋃ q ∈ 𝒬', cubeGridCell h q.1 q.2 := by
  classical
  let step : (Finset (Fin n) × (Fin n → ℤ)) → Finset (Finset (Fin n) × (Fin n → ℤ)) :=
    fun q ↦ (Finset.univ \ q.1).biUnion fun j ↦
      {(insert j q.1, q.2), (insert j q.1, Function.update q.2 j (q.2 j + 1))}
  refine ⟨ℳ.biUnion step, fun q' hq' ↦ ?_, ?_⟩
  · obtain ⟨q, hqℳ, hq'step⟩ := Finset.mem_biUnion.mp hq'
    obtain ⟨j, hj_mem, hq'pair⟩ := Finset.mem_biUnion.mp hq'step
    have hjI : j ∉ q.1 := (Finset.mem_sdiff.mp hj_mem).2
    rcases Finset.mem_insert.mp hq'pair with rfl | hsingle
    · rw [Finset.card_insert_of_notMem hjI, hcard q hqℳ]
    · rw [Finset.mem_singleton.mp hsingle, Finset.card_insert_of_notMem hjI, hcard q hqℳ]
  · ext x; simp only [Set.mem_iUnion, exists_prop, Finset.mem_biUnion, step]
    constructor
    · rintro ⟨q, hqℳ, hxb⟩
      rw [cubeGridCellBoundary_eq_biUnion hh q.1 q.2] at hxb
      obtain ⟨j, hj, hx0 | hx1⟩ := Set.mem_iUnion₂.mp hxb
      · exact ⟨(insert j q.1, q.2), ⟨q, hqℳ, j, hj, Finset.mem_insert_self _ _⟩, hx0⟩
      · exact ⟨(insert j q.1, Function.update q.2 j (q.2 j + 1)),
          ⟨q, hqℳ, j, hj, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hx1⟩
    · rintro ⟨q', ⟨q, hqℳ, j, hj, hq'pair⟩, hx⟩
      refine ⟨q, hqℳ, ?_⟩
      rw [cubeGridCellBoundary_eq_biUnion hh q.1 q.2]
      refine Set.mem_biUnion hj ?_
      rcases Finset.mem_insert.mp hq'pair with rfl | hsingle
      · exact Or.inl hx
      · rw [Finset.mem_singleton.mp hsingle] at hx; exact Or.inr hx

/-- Packaged `Finset` subdivision of a finite union of `r`-codimensional cells when
`h = (qNat : ℝ) * h'` (`0 < qNat`, `0 < h'`). -/
theorem exists_finset_cubeGridCell_subdivide {n r qNat : ℕ} (hqNat : 0 < qNat) {h' : ℝ}
    (hh' : 0 < h') (𝒬 : Finset (Finset (Fin n) × (Fin n → ℤ)))
    (hcard : ∀ q ∈ 𝒬, q.1.card = r) :
    ∃ 𝒬' : Finset (Finset (Fin n) × (Fin n → ℤ)),
      (∀ q ∈ 𝒬', q.1.card = r) ∧
      (⋃ q ∈ 𝒬, cubeGridCell ((qNat : ℝ) * h') q.1 q.2) =
        ⋃ q ∈ 𝒬', cubeGridCell h' q.1 q.2 := by
  classical
  let sub : (Finset (Fin n) × (Fin n → ℤ)) → Finset (Finset (Fin n) × (Fin n → ℤ)) :=
    fun q ↦ (Fintype.piFinset fun j : Fin n ↦
        if j ∈ q.1 then ({0} : Finset ℤ) else Finset.Ico (0 : ℤ) qNat).image
      fun d ↦ (q.1, fun j ↦ (qNat : ℤ) * q.2 j + d j)
  refine ⟨𝒬.biUnion sub, fun q' hq' ↦ ?_, ?_⟩
  · obtain ⟨q, hq𝒬, hq'sub⟩ := Finset.mem_biUnion.mp hq'
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hq'sub; exact hcard q hq𝒬
  · ext x; simp only [Set.mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_image, sub]
    constructor
    · rintro ⟨q, hq𝒬, hxq⟩
      rw [cubeGridCell_eq_biUnion_subdivide hqNat hh' q.1 q.2] at hxq
      obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.mp hxq
      exact ⟨(q.1, fun j ↦ (qNat : ℤ) * q.2 j + d j), ⟨q, hq𝒬, d, hd, rfl⟩, hxd⟩
    · rintro ⟨q', ⟨q, hq𝒬, d, hd, rfl⟩, hxd⟩
      refine ⟨q, hq𝒬, ?_⟩
      rw [cubeGridCell_eq_biUnion_subdivide hqNat hh' q.1 q.2]; exact Set.mem_biUnion hd hxd

end CubicalGrid

namespace Metric

/-- **Cubical grid partition replacement**: given a finite family `𝒬` of `r`-codimensional grid
cells of step `h > 0` with union `K = ⋃ q ∈ 𝒬, cubeGridCell h q.1 q.2` and an `ε`-partition `L`
on `K` between `A` and `B` with `h < ε`, filtering `𝒬` to the subfamily `ℳ ⊆ 𝒬` of cells meeting
`L` yields a boundary union `L' = ⋃ q ∈ ℳ, cubeGridCellBoundary h q.1 q.2` that is again a
partition on `K` between `A` and `B` and satisfies `∀ x ∈ L', ∃ y ∈ L, dist x y ≤ h`. -/
theorem exists_isPartitionOn_cubeGridBoundary {n r : ℕ} {h ε : ℝ} (hh : 0 < h) (hhε : h < ε)
    (𝒬 : Finset (Finset (Fin n) × (Fin n → ℤ))) (hcard : ∀ q ∈ 𝒬, q.1.card = r)
    {L A B : Set (Fin n → ℝ)}
    (hL : IsEpsPartitionOn ε (⋃ q ∈ 𝒬, cubeGridCell h q.1 q.2) L A B) :
    ∃ ℳ : Finset (Finset (Fin n) × (Fin n → ℤ)), ℳ ⊆ 𝒬 ∧
      let L' := ⋃ q ∈ ℳ, cubeGridCellBoundary h q.1 q.2
      IsPartitionOn (⋃ q ∈ 𝒬, cubeGridCell h q.1 q.2) L' A B ∧
      ∀ x ∈ L', ∃ y ∈ L, dist x y ≤ h := by
  classical
  let K : Set (Fin n → ℝ) := ⋃ q ∈ 𝒬, cubeGridCell h q.1 q.2
  let ℳ : Finset (Finset (Fin n) × (Fin n → ℤ)) :=
    𝒬.filter fun q ↦ (cubeGridCell h q.1 q.2 ∩ L).Nonempty
  have hℳ_sub : ℳ ⊆ 𝒬 := Finset.filter_subset _ 𝒬
  let M : Set (Fin n → ℝ) := ⋃ q ∈ ℳ, cubeGridCell h q.1 q.2
  let L' : Set (Fin n → ℝ) := ⋃ q ∈ ℳ, cubeGridCellBoundary h q.1 q.2
  have hM_closed : IsClosed M := isClosed_biUnion_finset fun q _ ↦ isClosed_cubeGridCell h q.1 q.2
  have hMK : M ⊆ K := fun x hx ↦ by
    obtain ⟨q, hqℳ, hxq⟩ := Set.mem_iUnion₂.mp hx; exact Set.mem_iUnion₂.mpr ⟨q, hℳ_sub hqℳ, hxq⟩
  have hL'_M : L' ⊆ M := fun x hx ↦ by
    obtain ⟨q, hqℳ, hxq⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨q, hqℳ, cubeGridCellBoundary_subset_cubeGridCell h q.1 q.2 hxq⟩
  obtain ⟨U₀, W₀, hU₀o, hW₀o, hAU₀, hBW₀, hUW₀, hLeq⟩ := hL.isPartitionOn
  choose V hVo hKV using fun q : {q // q ∈ 𝒬} ↦
    exists_isOpen_inter_eq_cubeGridCellRelInt hh 𝒬 hcard q.property
  let Ω : Set (Fin n → ℝ) := ⋃ q : ℳ, V ⟨q.val, hℳ_sub q.property⟩
  have hKΩ : K ∩ Ω = ⋃ q ∈ ℳ, cubeGridCellRelInt h q.1 q.2 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Ω]
    exact ⟨fun ⟨hxK, q, hxV⟩ ↦ ⟨q.val, q.property, hKV ⟨q.val, hℳ_sub q.property⟩ ▸ ⟨hxK, hxV⟩⟩,
      fun ⟨q, hqℳ, hxq⟩ ↦ let h := hKV ⟨q, hℳ_sub hqℳ⟩ ▸ hxq; ⟨h.1, ⟨q, hqℳ⟩, h.2⟩⟩
  let U : Set (Fin n → ℝ) := (U₀ \ M) ∪ Ω
  let W : Set (Fin n → ℝ) := W₀ \ M
  have hA_not_M : ∀ a ∈ K ∩ A, a ∉ M := fun a haK haM ↦ by
    obtain ⟨q, hqℳ, haq⟩ := Set.mem_iUnion₂.mp haM
    obtain ⟨y, hyq, hyL⟩ := (Finset.mem_filter.mp hqℳ).2
    linarith [hL.dist_gt_left hyL haK, dist_le_of_mem_cubeGridCell hh.le hyq haq]
  have hB_not_M : ∀ b ∈ K ∩ B, b ∉ M := fun b hbK hbM ↦ by
    obtain ⟨q, hqℳ, hbq⟩ := Set.mem_iUnion₂.mp hbM
    obtain ⟨y, hyq, hyL⟩ := (Finset.mem_filter.mp hqℳ).2
    linarith [hL.dist_gt_right hyL hbK, dist_le_of_mem_cubeGridCell hh.le hyq hbq]
  have hUW : Disjoint (K ∩ U) (K ∩ W) := Set.disjoint_left.mpr fun x ⟨hxK, hxU⟩ ⟨_, hxW, hxnM⟩ ↦ by
    rcases hxU with ⟨hxU₀, _⟩ | hxΩ
    · exact Set.disjoint_left.mp hUW₀ ⟨hxK, hxU₀⟩ ⟨hxK, hxW⟩
    · obtain ⟨q, hqℳ, hxq⟩ := Set.mem_iUnion₂.mp (hKΩ.subset ⟨hxK, hxΩ⟩)
      exact hxnM (Set.mem_iUnion₂.mpr
        ⟨q, hqℳ, cubeGridCellRelInt_subset_cubeGridCell h q.1 q.2 hxq⟩)
  have hL'_eq : L' = K \ (U ∪ W) := by
    ext x; constructor
    · intro hxL'; have hxM : x ∈ M := hL'_M hxL'; refine ⟨hMK hxM, fun hxUW ↦ ?_⟩
      rcases hxUW with (⟨-, hxnM⟩ | hxΩ) | ⟨-, hxnM⟩
      · exact hxnM hxM
      · obtain ⟨q₁, hq₁ℳ, hxq₁⟩ := Set.mem_iUnion₂.mp (hKΩ.subset ⟨hMK hxM, hxΩ⟩)
        obtain ⟨q₀, hq₀ℳ, hxq₀⟩ := Set.mem_iUnion₂.mp hxL'
        obtain ⟨h1, h2⟩ := eq_of_mem_cubeGridCellRelInt_of_mem_cubeGridCell hh
          ((hcard q₁ (hℳ_sub hq₁ℳ)).trans (hcard q₀ (hℳ_sub hq₀ℳ)).symm)
          hxq₁ (cubeGridCellBoundary_subset_cubeGridCell h q₀.1 q₀.2 hxq₀)
        have hqq : q₁ = q₀ := Prod.ext h1 h2
        subst hqq; exact hxq₀.2 hxq₁
      · exact hxnM hxM
    · rintro ⟨hxK, hxnUW⟩
      have hxM : x ∈ M := by
        by_contra hxnM
        have hxL : x ∈ L := hLeq ▸ ⟨hxK, fun hmem ↦ hmem.elim
          (fun hxU₀ ↦ hxnUW (Or.inl (Or.inl ⟨hxU₀, hxnM⟩)))
          (fun hxW₀ ↦ hxnUW (Or.inr ⟨hxW₀, hxnM⟩))⟩
        obtain ⟨q, hq𝒬, hxq⟩ := Set.mem_iUnion₂.mp hxK
        exact hxnM (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨hq𝒬, x, hxq, hxL⟩, hxq⟩)
      obtain ⟨q, hqℳ, hxq⟩ := Set.mem_iUnion₂.mp hxM
      refine Set.mem_iUnion₂.mpr ⟨q, hqℳ, hxq, fun hxqInt ↦ ?_⟩
      exact hxnUW (Or.inl (Or.inr (hKΩ.symm.subset (Set.mem_iUnion₂.mpr ⟨q, hqℳ, hxqInt⟩)).2))
  refine ⟨ℳ, hℳ_sub, ⟨U, W, (hU₀o.sdiff hM_closed).union (isOpen_iUnion fun q ↦ hVo _),
      hW₀o.sdiff hM_closed, fun a ha ↦ Or.inl ⟨hAU₀ ha, hA_not_M a ha⟩,
      fun b hb ↦ ⟨hBW₀ hb, hB_not_M b hb⟩, hUW, hL'_eq⟩, fun x hxL' ↦ ?_⟩
  obtain ⟨q, hqℳ, hxq⟩ := Set.mem_iUnion₂.mp hxL'
  obtain ⟨y, hyq, hyL⟩ := (Finset.mem_filter.mp hqℳ).2
  exact ⟨y, hyL, dist_le_of_mem_cubeGridCell hh.le
    (cubeGridCellBoundary_subset_cubeGridCell h q.1 q.2 hxq) hyq⟩

end Metric
