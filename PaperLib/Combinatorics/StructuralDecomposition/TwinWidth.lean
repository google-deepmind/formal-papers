module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Twin-Width of Simple Graphs via Contraction Sequences

This module defines the twin-width of finite simple graphs via vertex-partition contraction
sequences (`Bonnet, Kim, Thomassé, and Watrigant, J. ACM 2022`) on canonical `SimpleGraph V`
carriers over arbitrary universe-polymorphic vertex types `V : Type*`.

## Main declarations

- `SimpleGraph.IsMixedPair`, `SimpleGraph.partitionMixedNeighbors`,
  `SimpleGraph.partitionMixedDegree`, `SimpleGraph.partitionWidth`: mixed pairs of vertex subsets
  (having both an edge and a non-edge across the two parts) and the mixed-degree width of a
  finite vertex partition.
- `SimpleGraph.IsFinsetPartition`, `SimpleGraph.IsContractionStep`,
  `SimpleGraph.IsContractionChain`, `SimpleGraph.IsContractionSeq`,
  `SimpleGraph.contractionSeqWidth`: contraction sequences from singleton partitions to a single
  part and their width.
- `SimpleGraph.HasTwinWidthLe`, `SimpleGraph.twinWidth`: bounded twin-width predicate and
  minimum contraction-sequence width invariant.
- `SimpleGraph.Iso.hasTwinWidthLe_iff`, `SimpleGraph.Iso.twinWidth_eq`: isomorphism invariance.
- `SimpleGraph.HasTwinWidthLe.induce`, `SimpleGraph.twinWidth_induce_le`: hereditary monotonicity
  under induced subgraphs.
- `SimpleGraph.HasTwinWidthLe.of_areTwins`: twin-cloning invariance.
- `SimpleGraph.hasTwinWidthLe_bot`, `SimpleGraph.hasTwinWidthLe_top`,
  `SimpleGraph.IsCograph.hasTwinWidthLe_zero`, `SimpleGraph.IsCograph.twinWidth_eq_zero`,
  `SimpleGraph.twinWidth_pathGraph_four`: width-zero characterization on cographs and exact
  unit twin-width witness on `pathGraph 4`.

## References

* Cyriac Antony, Manuel Lafond, Angelo Monti, Blerina Sinaimeri, *Pairwise Compatibility Graphs
  of Unweighted Caterpillars*, arXiv:2610.14681 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Mixed Pairs and Partition Width -/

section MixedPairs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertex subsets `X, Y : Set V` form a **mixed pair** in `G` if the bipartite graph between
`X` and `Y` is neither empty nor complete, i.e., there is both an adjacent pair and a
nonadjacent pair across `X` and `Y`. -/
def IsMixedPair (G : SimpleGraph V) (X Y : Set V) : Prop :=
  (∃ x₁ ∈ X, ∃ y₁ ∈ Y, G.Adj x₁ y₁) ∧ (∃ x₂ ∈ X, ∃ y₂ ∈ Y, ¬ G.Adj x₂ y₂)

/-- Definitional unfolding of `SimpleGraph.IsMixedPair`. -/
lemma isMixedPair_def (G : SimpleGraph V) (X Y : Set V) :
    G.IsMixedPair X Y =
      ((∃ x₁ ∈ X, ∃ y₁ ∈ Y, G.Adj x₁ y₁) ∧ (∃ x₂ ∈ X, ∃ y₂ ∈ Y, ¬ G.Adj x₂ y₂)) := rfl

/-- Equivalence unfolding `SimpleGraph.IsMixedPair`. -/
@[grind =]
theorem isMixedPair_iff {X Y : Set V} :
    G.IsMixedPair X Y ↔
      (∃ x₁ ∈ X, ∃ y₁ ∈ Y, G.Adj x₁ y₁) ∧ (∃ x₂ ∈ X, ∃ y₂ ∈ Y, ¬ G.Adj x₂ y₂) := Iff.rfl

/-- Symmetry of `SimpleGraph.IsMixedPair`. -/
theorem IsMixedPair.symm {X Y : Set V} (h : G.IsMixedPair X Y) : G.IsMixedPair Y X :=
  ⟨let ⟨x, hx, y, hy, hadj⟩ := h.1; ⟨y, hy, x, hx, hadj.symm⟩,
   let ⟨x, hx, y, hy, hnot⟩ := h.2; ⟨y, hy, x, hx, fun hadj ↦ hnot hadj.symm⟩⟩

/-- Commutativity of `SimpleGraph.IsMixedPair`. -/
theorem isMixedPair_comm {X Y : Set V} : G.IsMixedPair X Y ↔ G.IsMixedPair Y X :=
  ⟨.symm, .symm⟩

/-- If every pair across `X` and `Y` is adjacent, then `(X, Y)` is not mixed. -/
theorem not_isMixedPair_of_forall_adj {X Y : Set V}
    (hall : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) : ¬ G.IsMixedPair X Y :=
  fun h ↦ let ⟨x, hx, y, hy, hnot⟩ := h.2; hnot (hall x hx y hy)

/-- If no pair across `X` and `Y` is adjacent, then `(X, Y)` is not mixed. -/
theorem not_isMixedPair_of_forall_not_adj {X Y : Set V}
    (hnone : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) : ¬ G.IsMixedPair X Y :=
  fun h ↦ let ⟨x, hx, y, hy, hadj⟩ := h.1; hnone x hx y hy hadj

/-- If `X` and `Y` are disjoint modules of `G`, then `(X, Y)` is not a mixed pair. -/
theorem not_isMixedPair_of_disjoint_isModule {X Y : Set V} (hdisj : Disjoint X Y)
    (hX : G.IsModule X) (hY : G.IsModule Y) : ¬ G.IsMixedPair X Y := by
  rintro ⟨⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
  have hy₁X : y₁ ∉ X := Set.disjoint_right.mp hdisj hy₁
  have hx₂Y : x₂ ∉ Y := Set.disjoint_left.mp hdisj hx₂
  have h1 : G.Adj y₁ x₂ := (hX hy₁X hx₁ hx₂).mp hadj.symm
  have h2 : G.Adj x₂ y₂ := (hY hx₂Y hy₁ hy₂).mp h1.symm
  exact hnot h2

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsMixedPair`. -/
theorem Iso.isMixedPair_iff (e : G ≃g H) (X Y : Set V) :
    G.IsMixedPair X Y ↔ H.IsMixedPair (e '' X) (e '' Y) := by
  constructor
  · rintro ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩
    exact ⟨⟨e x₁, ⟨x₁, hx₁, rfl⟩, e y₁, ⟨y₁, hy₁, rfl⟩, e.map_adj_iff.mpr h1⟩,
           ⟨e x₂, ⟨x₂, hx₂, rfl⟩, e y₂, ⟨y₂, hy₂, rfl⟩, mt e.map_adj_iff.mp h2⟩⟩
  · rintro ⟨⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, h1⟩,
           ⟨_, ⟨x₂, hx₂, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, h2⟩⟩
    exact ⟨⟨x₁, hx₁, y₁, hy₁, e.map_adj_iff.mp h1⟩,
           ⟨x₂, hx₂, y₂, hy₂, mt e.map_adj_iff.mpr h2⟩⟩

/-- Induced embeddings preserve and reflect `SimpleGraph.IsMixedPair`. -/
theorem Embedding.isMixedPair_iff (f : G ↪g H) (X Y : Set V) :
    G.IsMixedPair X Y ↔ H.IsMixedPair (f '' X) (f '' Y) := by
  constructor
  · rintro ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩
    exact ⟨⟨f x₁, ⟨x₁, hx₁, rfl⟩, f y₁, ⟨y₁, hy₁, rfl⟩, f.map_adj_iff.mpr h1⟩,
           ⟨f x₂, ⟨x₂, hx₂, rfl⟩, f y₂, ⟨y₂, hy₂, rfl⟩, mt f.map_adj_iff.mp h2⟩⟩
  · rintro ⟨⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, h1⟩,
           ⟨_, ⟨x₂, hx₂, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, h2⟩⟩
    exact ⟨⟨x₁, hx₁, y₁, hy₁, f.map_adj_iff.mp h1⟩,
           ⟨x₂, hx₂, y₂, hy₂, mt f.map_adj_iff.mpr h2⟩⟩

end MixedPairs

section PartitionWidth

variable {V : Type*} (G : SimpleGraph V)

/-- The finite set of parts `Y ∈ P` distinct from `X` that form a mixed pair with `X`. -/
noncomputable def partitionMixedNeighbors (P : Finset (Finset V)) (X : Finset V) :
    Finset (Finset V) := by
  classical
  exact P.filter (fun Y ↦ Y ≠ X ∧ G.IsMixedPair (X : Set V) (Y : Set V))

/-- Definitional unfolding of `SimpleGraph.partitionMixedNeighbors`. -/
lemma partitionMixedNeighbors_def (P : Finset (Finset V)) (X : Finset V) :
    G.partitionMixedNeighbors P X = by
      classical
      exact P.filter (fun Y ↦ Y ≠ X ∧ G.IsMixedPair (X : Set V) (Y : Set V)) := rfl

/-- Membership characterization for `SimpleGraph.partitionMixedNeighbors`. -/
@[simp, grind =]
theorem mem_partitionMixedNeighbors {P : Finset (Finset V)} {X Y : Finset V} :
    Y ∈ G.partitionMixedNeighbors P X ↔
      Y ∈ P ∧ Y ≠ X ∧ G.IsMixedPair (X : Set V) (Y : Set V) := by
  classical
  simp [partitionMixedNeighbors]

/-- The mixed degree of a part `X` inside a partition `P`. -/
noncomputable def partitionMixedDegree (P : Finset (Finset V)) (X : Finset V) : ℕ :=
  (G.partitionMixedNeighbors P X).card

/-- Definitional unfolding of `SimpleGraph.partitionMixedDegree`. -/
lemma partitionMixedDegree_def (P : Finset (Finset V)) (X : Finset V) :
    G.partitionMixedDegree P X = (G.partitionMixedNeighbors P X).card := rfl

/-- The width of a finite vertex partition `P`: the maximum mixed degree over all `X ∈ P` (and `0`
when `P = ∅`). -/
noncomputable def partitionWidth (P : Finset (Finset V)) : ℕ :=
  P.sup (G.partitionMixedDegree P)

/-- Definitional unfolding of `SimpleGraph.partitionWidth`. -/
lemma partitionWidth_def (P : Finset (Finset V)) :
    G.partitionWidth P = P.sup (G.partitionMixedDegree P) := rfl

/-- `G.partitionWidth P ≤ k` if and only if every part `X ∈ P` has mixed degree at most `k`. -/
theorem partitionWidth_le_iff {P : Finset (Finset V)} {k : ℕ} :
    G.partitionWidth P ≤ k ↔ ∀ X ∈ P, G.partitionMixedDegree P X ≤ k := by
  rw [partitionWidth_def, Finset.sup_le_iff]

/-- Every edgeless graph has partition width `0` on every partition. -/
@[simp]
theorem partitionWidth_bot (P : Finset (Finset V)) : (⊥ : SimpleGraph V).partitionWidth P = 0 := by
  rw [← Nat.le_zero, partitionWidth_le_iff]
  intro X _
  rw [partitionMixedDegree_def, Nat.le_zero, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro Y hY
  rw [mem_partitionMixedNeighbors] at hY
  exact not_isMixedPair_of_forall_not_adj (fun _ _ _ _ h ↦ h) hY.2.2

/-- Every complete graph has partition width `0` on every disjoint partition. -/
theorem partitionWidth_top_of_pairwiseDisjoint {P : Finset (Finset V)}
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) :
    (⊤ : SimpleGraph V).partitionWidth P = 0 := by
  rw [← Nat.le_zero, partitionWidth_le_iff]
  intro X hX
  rw [partitionMixedDegree_def, Nat.le_zero, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro Y hY
  rw [mem_partitionMixedNeighbors] at hY
  have hXY : Disjoint X Y := hdisj hX hY.1 hY.2.1.symm
  refine not_isMixedPair_of_forall_adj (fun x hx y hy ↦ ?_) hY.2.2
  rw [top_adj]
  exact fun hEq ↦ Finset.disjoint_left.mp hXY hx (hEq ▸ hy)

/-- Every singleton partition has width `0` in any graph. -/
@[simp]
theorem partitionWidth_singletons [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.partitionWidth (Finset.univ.image (fun v : V ↦ ({v} : Finset V))) = 0 := by
  rw [← Nat.le_zero, partitionWidth_le_iff]
  intro X hX
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
  rw [partitionMixedDegree_def, Nat.le_zero, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro Y hY
  rw [mem_partitionMixedNeighbors] at hY
  obtain ⟨hY_img, _, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩ := hY
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY_img
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx₁ hy₁ hx₂ hy₂
  subst hx₁; subst hy₁; subst hx₂; subst hy₂
  exact hnot hadj

end PartitionWidth

/-! ### 2. Contraction Sequences and Twin-Width -/

section ContractionSeq

variable {V : Type*}

/-- A finite collection `P : Finset (Finset V)` is a **set partition** of `Finset.univ` if its
elements are nonempty, pairwise disjoint, and cover `Finset.univ`. -/
def IsFinsetPartition [Fintype V] [DecidableEq V] (P : Finset (Finset V)) : Prop :=
  (∀ X ∈ P, X.Nonempty) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ

/-- Definitional unfolding of `SimpleGraph.IsFinsetPartition`. -/
lemma isFinsetPartition_def [Fintype V] [DecidableEq V] (P : Finset (Finset V)) :
    IsFinsetPartition P =
      ((∀ X ∈ P, X.Nonempty) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ) := rfl

/-- The singleton partition `Finset.univ.image singleton` is a valid partition. -/
theorem isFinsetPartition_singletons (V : Type*) [Fintype V] [DecidableEq V] :
    IsFinsetPartition (Finset.univ.image (fun v : V ↦ ({v} : Finset V))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    exact ⟨v, Finset.mem_singleton_self v⟩
  · intro X hX Y hY huv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
    have hne : u ≠ v := fun h ↦ huv (congrArg singleton h)
    exact Finset.disjoint_singleton.mpr hne
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩

/-- `P'` is obtained from `P` by a single **contraction step** if `P'` merges two distinct parts
`X, Y ∈ P` into `X ∪ Y`. -/
def IsContractionStep [DecidableEq V] (P P' : Finset (Finset V)) : Prop :=
  ∃ X ∈ P, ∃ Y ∈ P, X ≠ Y ∧
    ∀ Z : Finset V, Z ∈ P' ↔ Z = X ∪ Y ∨ (Z ∈ P ∧ Z ≠ X ∧ Z ≠ Y)

/-- Definitional unfolding of `SimpleGraph.IsContractionStep`. -/
lemma isContractionStep_def [DecidableEq V] (P P' : Finset (Finset V)) :
    IsContractionStep P P' =
      (∃ X ∈ P, ∃ Y ∈ P, X ≠ Y ∧
        ∀ Z : Finset V, Z ∈ P' ↔ Z = X ∪ Y ∨ (Z ∈ P ∧ Z ≠ X ∧ Z ≠ Y)) := rfl

/-- Constructive `insert`/`erase` witness for `SimpleGraph.IsContractionStep`. -/
theorem isContractionStep_insert_erase [DecidableEq V] {P : Finset (Finset V)} {X Y : Finset V}
    (hX : X ∈ P) (hY : Y ∈ P) (hne : X ≠ Y) :
    IsContractionStep P (insert (X ∪ Y) ((P.erase X).erase Y)) := by
  refine ⟨X, hX, Y, hY, hne, fun Z ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_erase]
  exact ⟨by rintro (rfl | ⟨hZY, hZX, hZP⟩)
            · exact Or.inl (rfl : X ∪ Y = X ∪ Y)
            · exact Or.inr ⟨hZP, hZX, hZY⟩,
         by rintro (rfl | ⟨hZP, hZX, hZY⟩)
            · exact Or.inl (rfl : X ∪ Y = X ∪ Y)
            · exact Or.inr ⟨hZY, hZX, hZP⟩⟩

/-- A contraction step preserves `SimpleGraph.IsFinsetPartition` and decreases cardinality
by `1`. -/
theorem IsFinsetPartition.of_isContractionStep [Fintype V] [DecidableEq V]
    {P P' : Finset (Finset V)} (hP : IsFinsetPartition P) (hstep : IsContractionStep P P') :
    IsFinsetPartition P' ∧ P'.card + 1 = P.card := by
  obtain ⟨hnonempty, hdisj, hcov⟩ := hP
  obtain ⟨X, hX, Y, hY, hne, hmem⟩ := hstep
  have hP'_eq : P' = insert (X ∪ Y) ((P.erase X).erase Y) := by
    ext Z; rw [hmem Z]; simp only [Finset.mem_insert, Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨hZP, hZX, hZY⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hZY, hZX, hZP⟩,
           by rintro (rfl | ⟨hZY, hZX, hZP⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hZP, hZX, hZY⟩⟩
  subst hP'_eq
  have hY' : Y ∈ P.erase X := Finset.mem_erase.mpr ⟨hne.symm, hY⟩
  have hXY_notMem : X ∪ Y ∉ (P.erase X).erase Y := by
    intro hm
    have hmemP : X ∪ Y ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hneX : X ∪ Y ≠ X := fun h ↦ by
      have hYX : Y ⊆ X := h ▸ Finset.subset_union_right
      obtain ⟨y, hy⟩ := hnonempty Y hY
      exact Finset.disjoint_left.mp (hdisj hX hY hne) (hYX hy) hy
    obtain ⟨x, hx⟩ := hnonempty X hX
    exact Finset.disjoint_left.mp (hdisj hmemP hX hneX) (Finset.mem_union_left Y hx) hx
  have hcard : (insert (X ∪ Y) ((P.erase X).erase Y)).card + 1 = P.card := by
    rw [Finset.card_insert_of_notMem hXY_notMem, Finset.card_erase_of_mem hY',
      Finset.card_erase_of_mem hX]
    have h2 : 2 ≤ P.card := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card (Finset.insert_subset hX (Finset.singleton_subset_iff.mpr hY))
    omega
  refine ⟨⟨?_, ?_, ?_⟩, hcard⟩
  · intro Z hZ
    rcases Finset.mem_insert.mp hZ with rfl | hZ'
    · exact (hnonempty X hX).mono Finset.subset_union_left
    · exact hnonempty Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ'))
  · intro Z₁ hZ₁ Z₂ hZ₂ hZne
    rcases Finset.mem_insert.mp hZ₁ with rfl | hZ₁' <;>
      rcases Finset.mem_insert.mp hZ₂ with rfl | hZ₂'
    · exact absurd rfl hZne
    · have hZ₂P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ₂')
      have hZ₂X : Z₂ ≠ X := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hZ₂')
      have hZ₂Y : Z₂ ≠ Y := Finset.ne_of_mem_erase hZ₂'
      exact Finset.disjoint_union_left.mpr ⟨hdisj hX hZ₂P hZ₂X.symm, hdisj hY hZ₂P hZ₂Y.symm⟩
    · have hZ₁P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ₁')
      have hZ₁X : Z₁ ≠ X := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hZ₁')
      have hZ₁Y : Z₁ ≠ Y := Finset.ne_of_mem_erase hZ₁'
      exact Finset.disjoint_union_right.mpr ⟨hdisj hZ₁P hX hZ₁X, hdisj hZ₁P hY hZ₁Y⟩
    · exact hdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ₁'))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ₂')) hZne
  · ext v
    rw [← hcov]
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨Z, rfl | ⟨_, _, hZP⟩, hv⟩
      · rcases Finset.mem_union.mp hv with hvX | hvY
        · exact ⟨X, hX, hvX⟩
        · exact ⟨Y, hY, hvY⟩
      · exact ⟨Z, hZP, hv⟩
    · rintro ⟨Z, hZP, hv⟩
      by_cases hZX : Z = X
      · subst hZX; exact ⟨Z ∪ Y, Or.inl (rfl : Z ∪ Y = Z ∪ Y), Finset.mem_union_left _ hv⟩
      · by_cases hZY : Z = Y
        · subst hZY; exact ⟨X ∪ Z, Or.inl (rfl : X ∪ Z = X ∪ Z), Finset.mem_union_right _ hv⟩
        · exact ⟨Z, Or.inr ⟨hZY, hZX, hZP⟩, hv⟩

/-- Adjacent-step chain predicate along a list of partitions. -/
def IsContractionChain [DecidableEq V] : List (Finset (Finset V)) → Prop
  | [] => True
  | [_] => True
  | P :: Q :: rest => IsContractionStep P Q ∧ IsContractionChain (Q :: rest)

@[simp] lemma isContractionChain_nil [DecidableEq V] :
    IsContractionChain ([] : List (Finset (Finset V))) := trivial

@[simp] lemma isContractionChain_singleton [DecidableEq V] (P : Finset (Finset V)) :
    IsContractionChain [P] := trivial

@[simp] lemma isContractionChain_cons_cons [DecidableEq V] (P Q : Finset (Finset V))
    (rest : List (Finset (Finset V))) :
    IsContractionChain (P :: Q :: rest) ↔
      IsContractionStep P Q ∧ IsContractionChain (Q :: rest) := Iff.rfl

/-- A **contraction sequence** of `V` is a nonempty list of set partitions starting at the
singleton partition, advancing by single contraction steps, and ending with at most one part. -/
def IsContractionSeq [Fintype V] [DecidableEq V] (seq : List (Finset (Finset V))) : Prop :=
  ∃ (h0 : seq ≠ []),
    seq.head h0 = Finset.univ.image (fun v : V ↦ ({v} : Finset V)) ∧
    (∀ P ∈ seq, IsFinsetPartition P) ∧
    IsContractionChain seq ∧
    (∀ P ∈ seq.getLast?, P.card ≤ 1)

/-- Definitional unfolding of `SimpleGraph.IsContractionSeq`. -/
lemma isContractionSeq_def [Fintype V] [DecidableEq V] (seq : List (Finset (Finset V))) :
    IsContractionSeq seq =
      (∃ (h0 : seq ≠ []),
        seq.head h0 = Finset.univ.image (fun v : V ↦ ({v} : Finset V)) ∧
        (∀ P ∈ seq, IsFinsetPartition P) ∧
        IsContractionChain seq ∧
        (∀ P ∈ seq.getLast?, P.card ≤ 1)) := rfl

/-- The width of a contraction sequence is the maximum partition width along the sequence. -/
noncomputable def contractionSeqWidth (G : SimpleGraph V) (seq : List (Finset (Finset V))) : ℕ :=
  seq.foldr (fun P acc ↦ max (G.partitionWidth P) acc) 0

/-- Definitional unfolding of `SimpleGraph.contractionSeqWidth`. -/
lemma contractionSeqWidth_def (G : SimpleGraph V) (seq : List (Finset (Finset V))) :
    G.contractionSeqWidth seq = seq.foldr (fun P acc ↦ max (G.partitionWidth P) acc) 0 := rfl

/-- `G.contractionSeqWidth seq ≤ k` iff every partition `P ∈ seq` has `G.partitionWidth P ≤ k`. -/
theorem contractionSeqWidth_le_iff {G : SimpleGraph V} {seq : List (Finset (Finset V))} {k : ℕ} :
    G.contractionSeqWidth seq ≤ k ↔ ∀ P ∈ seq, G.partitionWidth P ≤ k := by
  induction seq with
  | nil => simp [contractionSeqWidth_def]
  | cons P rest ih =>
    simp only [contractionSeqWidth_def, List.foldr_cons, Nat.max_le, List.mem_cons,
      forall_eq_or_imp] at ih ⊢
    exact and_congr_right fun _ ↦ ih

/-- `G.HasTwinWidthLe k` holds if `V` is finite and `G` admits a contraction sequence of width
at most `k`. -/
def HasTwinWidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (_ : Fintype V) (_ : DecidableEq V) (seq : List (Finset (Finset V))),
    IsContractionSeq seq ∧ G.contractionSeqWidth seq ≤ k

/-- Definitional unfolding of `SimpleGraph.HasTwinWidthLe`. -/
lemma hasTwinWidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasTwinWidthLe k =
      (∃ (_ : Fintype V) (_ : DecidableEq V) (seq : List (Finset (Finset V))),
        IsContractionSeq seq ∧ G.contractionSeqWidth seq ≤ k) := rfl

/-- `SimpleGraph.HasTwinWidthLe` is independent of the choice of `Fintype` and `DecidableEq`
instances. -/
theorem hasTwinWidthLe_iff_of_fintype (instF₀ : Fintype V) (instD₀ : DecidableEq V)
    {G : SimpleGraph V} {k : ℕ} :
    G.HasTwinWidthLe k ↔ ∃ seq : List (Finset (Finset V)),
      IsContractionSeq seq ∧ G.contractionSeqWidth seq ≤ k := by
  constructor
  · rintro ⟨instF, instD, seq, hseq, hw⟩
    exact ⟨seq, by convert hseq, hw⟩
  · rintro ⟨seq, hseq, hw⟩
    exact ⟨instF₀, instD₀, seq, hseq, hw⟩

/-- Monotonicity of `SimpleGraph.HasTwinWidthLe` in the bound `k`. -/
theorem HasTwinWidthLe.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (h : G.HasTwinWidthLe k₁)
    (hk : k₁ ≤ k₂) : G.HasTwinWidthLe k₂ :=
  let ⟨instF, instD, seq, hseq, hw⟩ := h
  ⟨instF, instD, seq, hseq, le_trans hw hk⟩

/-- Every finite set partition `P` admits a contraction chain ending with at most one part. -/
theorem IsFinsetPartition.exists_contractionChain [Fintype V] [DecidableEq V]
    {P : Finset (Finset V)} (hP : IsFinsetPartition P) :
    ∃ (seq : List (Finset (Finset V))) (h0 : seq ≠ []),
      seq.head h0 = P ∧ (∀ Q ∈ seq, IsFinsetPartition Q) ∧
      IsContractionChain seq ∧ (∀ Q ∈ seq.getLast?, Q.card ≤ 1) := by
  let rec build : ∀ (n : ℕ) (Q : Finset (Finset V)),
      IsFinsetPartition Q → Q.card = n →
      ∃ (seq : List (Finset (Finset V))) (h0 : seq ≠ []),
        seq.head h0 = Q ∧ (∀ R ∈ seq, IsFinsetPartition R) ∧
        IsContractionChain seq ∧ (∀ R ∈ seq.getLast?, R.card ≤ 1)
    | 0, Q, hQ, hcard => ⟨[Q], List.cons_ne_nil _ _, rfl, by simp [hQ], trivial, by simp [hcard]⟩
    | 1, Q, hQ, hcard => ⟨[Q], List.cons_ne_nil _ _, rfl, by simp [hQ], trivial, by simp [hcard]⟩
    | n + 2, Q, hQ, hcard => by
      have h1lt : 1 < Q.card := by omega
      obtain ⟨X, hX, Y, hY, hneXY⟩ := Finset.one_lt_card.mp h1lt
      let Q' := insert (X ∪ Y) ((Q.erase X).erase Y)
      have hstep : IsContractionStep Q Q' := isContractionStep_insert_erase hX hY hneXY
      obtain ⟨hQ', hcard'⟩ := hQ.of_isContractionStep hstep
      obtain ⟨seq, h0, hhead, hparts, hchain, hlast⟩ := build (n + 1) Q' hQ' (by omega)
      refine ⟨Q :: seq, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · intro R hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact hQ
        · exact hparts R hR'
      · cases seq with
        | nil => exact absurd rfl h0
        | cons R rest =>
          rw [List.head_cons] at hhead
          subst hhead
          exact ⟨hstep, hchain⟩
      · cases seq with
        | nil => exact absurd rfl h0
        | cons R rest => simpa using hlast
  exact build P.card P hP rfl

/-- The **twin-width** `G.twinWidth` of a simple graph `G`, defined as the minimum width of a
contraction sequence of `G` (and `0` on infinite graphs). -/
noncomputable def twinWidth (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasTwinWidthLe k}

/-- Definitional unfolding of `SimpleGraph.twinWidth`. -/
lemma twinWidth_def (G : SimpleGraph V) : G.twinWidth = sInf {k : ℕ | G.HasTwinWidthLe k} := rfl

/-- If `G.HasTwinWidthLe k`, then `G.twinWidth ≤ k`. -/
theorem HasTwinWidthLe.twinWidth_le {G : SimpleGraph V} {k : ℕ} (h : G.HasTwinWidthLe k) :
    G.twinWidth ≤ k :=
  Nat.sInf_le h

/-- On a finite graph, `G.twinWidth ≤ k` if and only if `G.HasTwinWidthLe k`. -/
theorem twinWidth_le_iff_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.twinWidth ≤ k ↔ G.HasTwinWidthLe k := by
  refine ⟨fun hle ↦ ?_, HasTwinWidthLe.twinWidth_le⟩
  have hne : {m : ℕ | G.HasTwinWidthLe m}.Nonempty := by
    let instF : Fintype V := Fintype.ofFinite V
    let instD : DecidableEq V := Classical.decEq V
    obtain ⟨seq, h0, hhead, hparts, hchain, hlast⟩ :=
      (@isFinsetPartition_singletons V instF instD).exists_contractionChain
    exact ⟨G.contractionSeqWidth seq,
      (hasTwinWidthLe_iff_of_fintype instF instD).mpr
        ⟨seq, ⟨h0, hhead, hparts, hchain, hlast⟩, le_rfl⟩⟩
  exact (Nat.sInf_mem hne).mono hle

end ContractionSeq

/-! ### 3. Isomorphism and Induced-Subgraph Invariance -/

section Invariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma iso_hasTwinWidthLe_mp {V₁ W₁ : Type*} {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
    (φ : G₁ ≃g H₁) {k : ℕ} (hG : G₁.HasTwinWidthLe k) : H₁.HasTwinWidthLe k := by
  classical
  obtain ⟨instFV, instDV, seq, hseq, hw⟩ := hG
  have hseq' : IsContractionSeq seq := by convert hseq
  obtain ⟨h0, hhead, hparts, hchain, hlast⟩ := hseq'
  have : Fintype W₁ := Fintype.ofEquiv V₁ φ.toEquiv
  let mapPart (X : Finset V₁) : Finset W₁ := X.image φ
  have hmapPart_inj : Function.Injective mapPart := fun X Y hXY ↦ by
    ext v
    have := Finset.ext_iff.mp hXY (φ v)
    simpa [mapPart, φ.injective.eq_iff] using this
  let mapP (P : Finset (Finset V₁)) : Finset (Finset W₁) := P.image mapPart
  have hmapP_part : ∀ P, IsFinsetPartition P → IsFinsetPartition (mapP P) := by
    rintro P ⟨hne, hdisj, hcov⟩
    refine ⟨?_, ?_, ?_⟩
    · intro Z hZ
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hZ
      exact (hne X hX).image φ
    · intro Z₁ hZ₁ Z₂ hZ₂ hneXY
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hZ₁
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hZ₂
      have hXY : X ≠ Y := fun h ↦ hneXY (congrArg mapPart h)
      change Disjoint (mapPart X) (mapPart Y)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hw2
      exact Finset.disjoint_left.mp (hdisj hX hY hXY) hx ((φ.injective hxy) ▸ hy)
    · ext w
      simp only [mapP, mapPart, Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ,
        iff_true]
      have hv : φ.symm w ∈ P.biUnion id := hcov ▸ Finset.mem_univ _
      rw [Finset.mem_biUnion] at hv
      obtain ⟨X, hXP, hvX⟩ := hv
      exact ⟨X.image φ, ⟨X, hXP, rfl⟩, Finset.mem_image.mpr ⟨φ.symm w, hvX, φ.apply_symm_apply w⟩⟩
  have hmapP_step : ∀ {P P'}, IsContractionStep P P' → IsContractionStep (mapP P) (mapP P') := by
    rintro P P' ⟨X, hX, Y, hY, hne, hmem⟩
    refine ⟨mapPart X, Finset.mem_image_of_mem _ hX, mapPart Y, Finset.mem_image_of_mem _ hY,
      hmapPart_inj.ne hne, fun Z ↦ ?_⟩
    simp only [mapP, mapPart, Finset.mem_image]
    constructor
    · rintro ⟨U, hU, rfl⟩
      rw [hmem] at hU
      rcases hU with rfl | ⟨hUP, hUX, hUY⟩
      · exact Or.inl (Finset.image_union _ _)
      · exact Or.inr ⟨⟨U, hUP, rfl⟩, hmapPart_inj.ne hUX, hmapPart_inj.ne hUY⟩
    · rintro (rfl | ⟨⟨U, hUP, rfl⟩, hZX, hZY⟩)
      · exact ⟨X ∪ Y, (hmem _).mpr (Or.inl rfl), Finset.image_union _ _⟩
      · exact ⟨U, (hmem _).mpr (Or.inr ⟨hUP, fun h ↦ hZX (congrArg mapPart h),
          fun h ↦ hZY (congrArg mapPart h)⟩), rfl⟩
  let rec hmapP_chain : ∀ l, IsContractionChain l → IsContractionChain (l.map mapP)
    | [], _ => trivial
    | [_], _ => trivial
    | _ :: _ :: _, hl => ⟨hmapP_step hl.1, hmapP_chain _ hl.2⟩
  have hmapP_width : ∀ P, H₁.partitionWidth (mapP P) ≤ G₁.partitionWidth P := by
    intro P
    rw [partitionWidth_le_iff]
    intro Z hZ
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hZ
    have hsub : H₁.partitionMixedNeighbors (mapP P) (mapPart X) ⊆
        (G₁.partitionMixedNeighbors P X).image mapPart := by
      intro W' hW'
      rw [mem_partitionMixedNeighbors] at hW'
      obtain ⟨hW'P, hneYX, hmix⟩ := hW'
      obtain ⟨Y, hYP, rfl⟩ := Finset.mem_image.mp hW'P
      rw [Finset.coe_image, Finset.coe_image, ← φ.isMixedPair_iff] at hmix
      exact Finset.mem_image_of_mem mapPart
        (G₁.mem_partitionMixedNeighbors.mpr ⟨hYP, fun h ↦ hneYX (congrArg mapPart h), hmix⟩)
    calc H₁.partitionMixedDegree (mapP P) (mapPart X)
        ≤ ((G₁.partitionMixedNeighbors P X).image mapPart).card := Finset.card_le_card hsub
      _ ≤ (G₁.partitionMixedNeighbors P X).card := Finset.card_image_le
      _ = G₁.partitionMixedDegree P X := rfl
      _ ≤ G₁.partitionWidth P := Finset.le_sup hX
  have hne_map : seq.map mapP ≠ [] := by cases seq <;> simp at h0 ⊢
  refine (hasTwinWidthLe_iff_of_fintype ‹Fintype W₁› (Classical.decEq W₁)).mpr
    ⟨seq.map mapP, ?_, ?_⟩
  · refine ⟨hne_map, ?_, ?_, hmapP_chain seq hchain, ?_⟩
    · obtain ⟨P, rest, rfl⟩ : ∃ P rest, seq = P :: rest :=
        match seq with | [] => absurd rfl h0 | P :: rest => ⟨P, rest, rfl⟩
      rw [List.head_cons] at hhead
      simp only [List.map_cons, List.head_cons]
      rw [hhead]
      ext Z
      simp only [mapP, mapPart, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨φ v, rfl⟩
      · rintro ⟨w, rfl⟩; exact ⟨{φ.symm w}, ⟨φ.symm w, rfl⟩, by simp⟩
    · intro Z hZ
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hZ
      exact hmapP_part P (hparts P hP)
    · intro Q hQ
      rw [List.getLast?_map] at hQ
      obtain ⟨P, hP, rfl⟩ := Option.mem_map.mp hQ
      exact Finset.card_image_le.trans (hlast P hP)
  · rw [contractionSeqWidth_le_iff] at hw ⊢
    intro Z hZ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hZ
    exact (hmapP_width P).trans (hw P hP)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasTwinWidthLe`. -/
theorem Iso.hasTwinWidthLe_iff (e : G ≃g H) (k : ℕ) :
    G.HasTwinWidthLe k ↔ H.HasTwinWidthLe k :=
  ⟨iso_hasTwinWidthLe_mp e, iso_hasTwinWidthLe_mp e.symm⟩

/-- Graph isomorphisms preserve `SimpleGraph.twinWidth`. -/
theorem Iso.twinWidth_eq (e : G ≃g H) : G.twinWidth = H.twinWidth := by
  simp only [twinWidth_def, e.hasTwinWidthLe_iff]

private noncomputable def collapseList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [P] => [P]
  | P :: Q :: rest => if P = Q then collapseList (Q :: rest) else P :: collapseList (Q :: rest)

private lemma collapseList_ne_nil {α : Type*} [DecidableEq α] :
    ∀ l : List α, l ≠ [] → collapseList l ≠ []
  | [], hl => absurd rfl hl
  | [_], _ => List.cons_ne_nil _ _
  | P :: Q :: rest, _ => by
    dsimp [collapseList]
    split_ifs
    · exact collapseList_ne_nil (Q :: rest) (List.cons_ne_nil _ _)
    · exact not_false

private lemma collapseList_head {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (hl : l ≠ []), (collapseList l).head (collapseList_ne_nil l hl) = l.head hl
  | [], hl => absurd rfl hl
  | [_], _ => rfl
  | P :: Q :: rest, _ => by
    dsimp [collapseList]
    split_ifs with hPQ
    · exact (collapseList_head (Q :: rest) (List.cons_ne_nil _ _)).trans hPQ.symm
    · rfl

private lemma collapseList_getLast? {α : Type*} [DecidableEq α] :
    ∀ l : List α, (collapseList l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | P :: Q :: rest => by
    dsimp [collapseList]
    split_ifs
    · exact collapseList_getLast? (Q :: rest)
    · rw [List.getLast?_cons_of_ne_nil (collapseList_ne_nil (Q :: rest) (List.cons_ne_nil _ _)),
        collapseList_getLast? (Q :: rest),
        List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]

private lemma mem_collapseList {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {P : α}, P ∈ collapseList l → P ∈ l
  | [], _, hP => by cases hP
  | [_], _, hP => by simpa [collapseList] using hP
  | A :: B :: r, P, hP => by
    dsimp [collapseList] at hP
    split_ifs at hP
    · exact List.mem_cons_of_mem _ (mem_collapseList hP)
    · rcases List.mem_cons.mp hP with rfl | hP'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_collapseList hP')

private def AdjOrStep {V : Type*} [DecidableEq V] : List (Finset (Finset V)) → Prop
  | [] => True
  | [_] => True
  | A :: B :: rest => (A = B ∨ IsContractionStep A B) ∧ AdjOrStep (B :: rest)

private lemma adjOrStep_collapseList {V : Type*} [DecidableEq V] :
    ∀ l : List (Finset (Finset V)), AdjOrStep l → IsContractionChain (collapseList l)
  | [], _ => trivial
  | [_], _ => trivial
  | A :: B :: r, hl => by
    dsimp [collapseList]
    split_ifs with hAB
    · exact adjOrStep_collapseList (B :: r) hl.2
    · have hstepAB : IsContractionStep A B := hl.1.resolve_left hAB
      have hch := adjOrStep_collapseList (B :: r) hl.2
      have hne := collapseList_ne_nil (B :: r) (List.cons_ne_nil _ _)
      have hhd := collapseList_head (B :: r) (List.cons_ne_nil _ _)
      cases hcol : collapseList (B :: r) with
      | nil => exact absurd hcol hne
      | cons C r' =>
        have hhd' : C = (B :: r).head (List.cons_ne_nil _ _) := by
          rw [← hhd]; simp [hcol]
        subst hhd'
        rw [hcol] at hch
        exact ⟨hstepAB, hch⟩

/-- Induced subgraphs inherit any twin-width upper bound `G.HasTwinWidthLe k`. -/
theorem HasTwinWidthLe.induce {k : ℕ} (h : G.HasTwinWidthLe k) (S : Set V) :
    (G.induce S).HasTwinWidthLe k := by
  classical
  obtain ⟨instFV, instDV, seq, hseq, hw⟩ := h
  have hseq' : IsContractionSeq seq := by convert hseq
  obtain ⟨h0, hhead, hparts, hchain, hlast⟩ := hseq'
  have : Fintype S := Subtype.fintype (fun x ↦ x ∈ S)
  let restrictPart (X : Finset V) : Finset S := Finset.univ.filter (fun s : S ↦ (s : V) ∈ X)
  let restrictP (P : Finset (Finset V)) : Finset (Finset S) :=
    (P.image restrictPart).filter Finset.Nonempty
  have hrestrict_part : ∀ P, IsFinsetPartition P → IsFinsetPartition (restrictP P) := by
    rintro P ⟨_, hdisj, hcov⟩
    refine ⟨?_, ?_, ?_⟩
    · intro A hA; exact (Finset.mem_filter.mp hA).2
    · intro A hA B hB hne
      obtain ⟨hA_img, _⟩ := Finset.mem_filter.mp hA
      obtain ⟨hB_img, _⟩ := Finset.mem_filter.mp hB
      obtain ⟨X, hXP, rfl⟩ := Finset.mem_image.mp hA_img
      obtain ⟨Y, hYP, rfl⟩ := Finset.mem_image.mp hB_img
      have hXY : X ≠ Y := fun h ↦ hne (congrArg restrictPart h)
      change Disjoint (restrictPart X) (restrictPart Y)
      rw [Finset.disjoint_left]
      intro s hsA hsB
      rw [Finset.mem_filter] at hsA hsB
      exact Finset.disjoint_left.mp (hdisj hXP hYP hXY) hsA.2 hsB.2
    · ext s
      simp only [restrictP, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
        id_eq, Finset.mem_univ, iff_true]
      have hs : (s : V) ∈ P.biUnion id := hcov ▸ Finset.mem_univ _
      rw [Finset.mem_biUnion] at hs
      obtain ⟨X, hXP, hsX⟩ := hs
      have hsX' : s ∈ restrictPart X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsX⟩
      exact ⟨restrictPart X, ⟨⟨X, hXP, rfl⟩, ⟨s, hsX'⟩⟩, hsX'⟩
  have hrestrict_width : ∀ P, (G.induce S).partitionWidth (restrictP P) ≤ G.partitionWidth P := by
    intro P
    rw [partitionWidth_le_iff]
    intro A hA
    obtain ⟨hA_img, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨X, hXP, rfl⟩ := Finset.mem_image.mp hA_img
    have hsub : (G.induce S).partitionMixedNeighbors (restrictP P) (restrictPart X) ⊆
        (G.partitionMixedNeighbors P X).image restrictPart := by
      intro B hB
      rw [mem_partitionMixedNeighbors] at hB
      obtain ⟨hBP, hneBA, hmix⟩ := hB
      obtain ⟨hB_img, _⟩ := Finset.mem_filter.mp hBP
      obtain ⟨Y, hYP, rfl⟩ := Finset.mem_image.mp hB_img
      have hXY : Y ≠ X := fun h ↦ hneBA (congrArg restrictPart h)
      have hmixV : G.IsMixedPair (X : Set V) (Y : Set V) := by
        obtain ⟨⟨a₁, ha₁, b₁, hb₁, hadj⟩, ⟨a₂, ha₂, b₂, hb₂, hnot⟩⟩ := hmix
        rw [Finset.mem_coe, Finset.mem_filter] at ha₁ hb₁ ha₂ hb₂
        exact ⟨⟨a₁, ha₁.2, b₁, hb₁.2, hadj⟩, ⟨a₂, ha₂.2, b₂, hb₂.2, hnot⟩⟩
      exact Finset.mem_image_of_mem restrictPart
        (G.mem_partitionMixedNeighbors.mpr ⟨hYP, hXY, hmixV⟩)
    calc (G.induce S).partitionMixedDegree (restrictP P) (restrictPart X)
        ≤ ((G.partitionMixedNeighbors P X).image restrictPart).card := Finset.card_le_card hsub
      _ ≤ (G.partitionMixedNeighbors P X).card := Finset.card_image_le
      _ = G.partitionMixedDegree P X := rfl
      _ ≤ G.partitionWidth P := Finset.le_sup hXP
  have hstep_or_eq : ∀ {P P'}, IsFinsetPartition P → IsContractionStep P P' →
      restrictP P = restrictP P' ∨ IsContractionStep (restrictP P) (restrictP P') := by
    intro P P' ⟨_, hdisjP, _⟩ ⟨X, hX, Y, hY, hneXY, hmem⟩
    have hP'_eq : P' = insert (X ∪ Y) ((P.erase X).erase Y) := by
      ext Z; rw [hmem Z]; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨by rintro (rfl | ⟨hZP, hZX, hZY⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨hZY, hZX, hZP⟩,
             by rintro (rfl | ⟨hZY, hZX, hZP⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨hZP, hZX, hZY⟩⟩
    subst hP'_eq
    by_cases hA : (restrictPart X).Nonempty <;> by_cases hB : (restrictPart Y).Nonempty
    · right
      have hAX : restrictPart X ∈ restrictP P :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hX, hA⟩
      have hBY : restrictPart Y ∈ restrictP P :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hY, hB⟩
      have hneAB : restrictPart X ≠ restrictPart Y := by
        obtain ⟨s, hs⟩ := hA
        intro hEq
        have hsB : s ∈ restrictPart Y := hEq ▸ hs
        rw [Finset.mem_filter] at hs hsB
        exact Finset.disjoint_left.mp (hdisjP hX hY hneXY) hs.2 hsB.2
      refine ⟨restrictPart X, hAX, restrictPart Y, hBY, hneAB, fun Z ↦ ?_⟩
      simp only [restrictP, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
        Finset.mem_erase]
      have hunion : restrictPart (X ∪ Y) = restrictPart X ∪ restrictPart Y := by
        ext s; simp only [restrictPart, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
      constructor
      · rintro ⟨⟨U, rfl | ⟨hUY, hUX, hUP⟩, rfl⟩, hZne⟩
        · exact Or.inl hunion
        · refine Or.inr ⟨⟨⟨U, hUP, rfl⟩, hZne⟩, ?_, ?_⟩
          · intro hEq
            obtain ⟨s, hs⟩ := hZne
            have hsX : s ∈ restrictPart X := hEq ▸ hs
            rw [Finset.mem_filter] at hs hsX
            exact Finset.disjoint_left.mp (hdisjP hUP hX hUX) hs.2 hsX.2
          · intro hEq
            obtain ⟨s, hs⟩ := hZne
            have hsB : s ∈ restrictPart Y := hEq ▸ hs
            rw [Finset.mem_filter] at hs hsB
            exact Finset.disjoint_left.mp (hdisjP hUP hY hUY) hs.2 hsB.2
      · rintro (rfl | ⟨⟨⟨U, hUP, rfl⟩, hZne⟩, hZX, hZY⟩)
        · exact ⟨⟨X ∪ Y, Or.inl rfl, hunion⟩, hA.mono Finset.subset_union_left⟩
        · have hUY : U ≠ Y := fun h ↦ hZY (congrArg restrictPart h)
          have hUX : U ≠ X := fun h ↦ hZX (congrArg restrictPart h)
          exact ⟨⟨U, Or.inr ⟨hUY, hUX, hUP⟩, rfl⟩, hZne⟩
    · left
      have hBemp : ∀ s : S, (s : V) ∉ Y := fun s hs ↦
        hB ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      have hunion : restrictPart (X ∪ Y) = restrictPart X := by
        ext s; simp [restrictPart, hBemp s]
      ext Z
      simp only [restrictP, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨U, hUP, rfl⟩, hZne⟩
        by_cases hUX : U = X
        · subst hUX; exact ⟨⟨U ∪ Y, Or.inl rfl, hunion⟩, hZne⟩
        · have hUY : U ≠ Y := fun h ↦ hB (h ▸ hZne)
          exact ⟨⟨U, Or.inr ⟨hUY, hUX, hUP⟩, rfl⟩, hZne⟩
      · rintro ⟨⟨U, rfl | ⟨_, _, hUP⟩, rfl⟩, hZne⟩
        · exact ⟨⟨X, hX, hunion.symm⟩, hZne⟩
        · exact ⟨⟨U, hUP, rfl⟩, hZne⟩
    · left
      have hAemp : ∀ s : S, (s : V) ∉ X := fun s hs ↦
        hA ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      have hunion : restrictPart (X ∪ Y) = restrictPart Y := by
        ext s; simp [restrictPart, hAemp s]
      ext Z
      simp only [restrictP, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨U, hUP, rfl⟩, hZne⟩
        by_cases hUY : U = Y
        · subst hUY; exact ⟨⟨X ∪ U, Or.inl rfl, hunion⟩, hZne⟩
        · have hUX : U ≠ X := fun h ↦ hA (h ▸ hZne)
          exact ⟨⟨U, Or.inr ⟨hUY, hUX, hUP⟩, rfl⟩, hZne⟩
      · rintro ⟨⟨U, rfl | ⟨_, _, hUP⟩, rfl⟩, hZne⟩
        · exact ⟨⟨Y, hY, hunion.symm⟩, hZne⟩
        · exact ⟨⟨U, hUP, rfl⟩, hZne⟩
    · left
      have hAemp : ∀ s : S, (s : V) ∉ X := fun s hs ↦
        hA ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      have hBemp : ∀ s : S, (s : V) ∉ Y := fun s hs ↦
        hB ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      have hunion : restrictPart (X ∪ Y) = ∅ := by
        ext s; simp [restrictPart, hAemp s, hBemp s]
      ext Z
      simp only [restrictP, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨U, hUP, rfl⟩, hZne⟩
        have hUX : U ≠ X := fun h ↦ hA (h ▸ hZne)
        have hUY : U ≠ Y := fun h ↦ hB (h ▸ hZne)
        exact ⟨⟨U, Or.inr ⟨hUY, hUX, hUP⟩, rfl⟩, hZne⟩
      · rintro ⟨⟨U, rfl | ⟨_, _, hUP⟩, rfl⟩, hZne⟩
        · exact absurd hunion (Finset.ne_empty_iff_nonempty.mpr hZne)
        · exact ⟨⟨U, hUP, rfl⟩, hZne⟩
  let rec hmap_rel : ∀ l : List (Finset (Finset V)),
      (∀ P ∈ l, IsFinsetPartition P) → IsContractionChain l → AdjOrStep (l.map restrictP)
    | [], _, _ => trivial
    | [_], _, _ => trivial
    | P :: Q :: r, hp, hc =>
      ⟨hstep_or_eq (hp P (List.mem_cons_self ..)) hc.1,
        hmap_rel (Q :: r) (fun X hX ↦ hp X (List.mem_cons_of_mem _ hX)) hc.2⟩
  have hmap_ne : seq.map restrictP ≠ [] := by cases seq <;> simp at h0 ⊢
  have hch_col : IsContractionChain (collapseList (seq.map restrictP)) :=
    adjOrStep_collapseList (seq.map restrictP) (hmap_rel seq hparts hchain)
  refine (hasTwinWidthLe_iff_of_fintype ‹Fintype S› inferInstance).mpr
    ⟨collapseList (seq.map restrictP), ?_, ?_⟩
  · refine ⟨collapseList_ne_nil (seq.map restrictP) hmap_ne, ?_, ?_, hch_col, ?_⟩
    · rw [collapseList_head (seq.map restrictP) hmap_ne]
      obtain ⟨P, rest, rfl⟩ : ∃ P rest, seq = P :: rest :=
        match seq with | [] => absurd rfl h0 | P :: rest => ⟨P, rest, rfl⟩
      rw [List.head_cons] at hhead
      simp only [List.map_cons, List.head_cons]
      rw [hhead]
      ext Z
      simp only [restrictP, restrictPart, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨_, ⟨v, rfl⟩, rfl⟩, ⟨s, hs⟩⟩
        rw [Finset.mem_filter, Finset.mem_singleton] at hs
        refine ⟨s, ?_⟩
        ext t; simp [hs.2, Subtype.ext_iff]
      · rintro ⟨s, rfl⟩
        refine ⟨⟨{(s : V)}, ⟨(s : V), rfl⟩, ?_⟩, ⟨s, Finset.mem_singleton_self s⟩⟩
        ext t; simp [Subtype.ext_iff]
    · intro A hA
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (mem_collapseList hA)
      exact hrestrict_part P (hparts P hP)
    · intro A hA
      rw [collapseList_getLast?, List.getLast?_map] at hA
      obtain ⟨P, hP, rfl⟩ := Option.mem_map.mp hA
      calc (restrictP P).card ≤ (P.image restrictPart).card := Finset.card_filter_le _ _
        _ ≤ P.card := Finset.card_image_le
        _ ≤ 1 := hlast P hP
  · rw [contractionSeqWidth_le_iff] at hw ⊢
    intro A hA
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (mem_collapseList hA)
    exact (hrestrict_width P).trans (hw P hP)

/-- Twin-width is monotone under induced subgraphs on finite graphs. -/
theorem twinWidth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).twinWidth ≤ G.twinWidth :=
  (twinWidth_le_iff_of_finite.mp le_rfl).induce S |>.twinWidth_le

end Invariance

/-! ### 4. Twin Cloning Invariance -/

section TwinCloning

variable {V : Type*} {G : SimpleGraph V}

/-- Cloning a twin vertex preserves any twin-width upper bound `k`. -/
theorem HasTwinWidthLe.of_areTwins {u v : V} (htw : G.AreTwins u v)
    {k : ℕ} (hk : (G.induce ({v}ᶜ : Set V)).HasTwinWidthLe k) : G.HasTwinWidthLe k := by
  classical
  obtain ⟨instF, instD, seq, hseq, hw⟩ := hk
  have hseq' : IsContractionSeq seq := by convert hseq
  obtain ⟨h0, hhead, hparts, hchain, hlast⟩ := hseq'
  have hfinV : Finite V :=
    Finite.of_equiv (Option ({v}ᶜ : Set V))
      { toFun := fun o ↦ o.elim v Subtype.val
        invFun := fun x ↦ if hx : x = v then none else some ⟨x, hx⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some s => simp [show (s : V) ≠ v from s.property]
        right_inv := fun x ↦ by by_cases hx : x = v <;> simp [hx] }
  have : Fintype V := Fintype.ofFinite V
  let u' : ({v}ᶜ : Set V) := ⟨u, htw.ne⟩
  let liftPart (A : Finset ({v}ᶜ : Set V)) : Finset V :=
    A.image Subtype.val ∪ if u' ∈ A then {v} else ∅
  have hliftPart_mem_coe : ∀ (A : Finset ({v}ᶜ : Set V)) (x : ({v}ᶜ : Set V)),
      (x : V) ∈ liftPart A ↔ x ∈ A := by
    intro A x
    simp only [liftPart, Finset.mem_union, Finset.mem_image, Subtype.coe_inj, exists_eq_right]
    constructor
    · rintro (hxA | hxv)
      · exact hxA
      · split_ifs at hxv
        · exact absurd (Finset.mem_singleton.mp hxv) x.property
        · cases hxv
    · intro hxA; exact Or.inl hxA
  have hliftPart_inj : Function.Injective liftPart := by
    intro A B hAB
    ext x
    rw [← hliftPart_mem_coe A x, hAB, hliftPart_mem_coe B x]
  have hliftPart_union : ∀ A B : Finset ({v}ᶜ : Set V),
      liftPart (A ∪ B) = liftPart A ∪ liftPart B := by
    intro A B
    ext z
    simp only [liftPart, Finset.image_union, Finset.mem_union, Finset.mem_image]
    by_cases huA : u' ∈ A <;> by_cases huB : u' ∈ B <;> simp [huA, huB] <;> tauto
  let liftP (Q : Finset (Finset ({v}ᶜ : Set V))) : Finset (Finset V) := Q.image liftPart
  have hliftP_part : ∀ Q, IsFinsetPartition Q → IsFinsetPartition (liftP Q) := by
    rintro Q ⟨hne, hdisj, hcov⟩
    refine ⟨?_, ?_, ?_⟩
    · intro Z hZ
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hZ
      obtain ⟨x, hx⟩ := hne A hA
      exact ⟨(x : V), (hliftPart_mem_coe A x).mpr hx⟩
    · intro Z₁ hZ₁ Z₂ hZ₂ hneAB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hZ₁
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hZ₂
      have hAB : A ≠ B := fun h ↦ hneAB (congrArg liftPart h)
      change Disjoint (liftPart A) (liftPart B)
      rw [Finset.disjoint_left]
      intro z hzA hzB
      by_cases hzv : z = v
      · have huA : u' ∈ A := by
          rw [hzv] at hzA
          simp only [liftPart, Finset.mem_union, Finset.mem_image] at hzA
          rcases hzA with ⟨x, _, hxv⟩ | hif
          · exact absurd hxv x.property
          · by_cases huA : u' ∈ A
            · exact huA
            · simp [huA] at hif
        have huB : u' ∈ B := by
          rw [hzv] at hzB
          simp only [liftPart, Finset.mem_union, Finset.mem_image] at hzB
          rcases hzB with ⟨x, _, hxv⟩ | hif
          · exact absurd hxv x.property
          · by_cases huB : u' ∈ B
            · exact huB
            · simp [huB] at hif
        exact Finset.disjoint_left.mp (hdisj hA hB hAB) huA huB
      · let x : ({v}ᶜ : Set V) := ⟨z, hzv⟩
        exact Finset.disjoint_left.mp (hdisj hA hB hAB)
          ((hliftPart_mem_coe A x).mp hzA) ((hliftPart_mem_coe B x).mp hzB)
    · ext z
      simp only [liftP, Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
      by_cases hzv : z = v
      · have huQ : u' ∈ Q.biUnion id := hcov ▸ Finset.mem_univ u'
        rw [Finset.mem_biUnion] at huQ
        obtain ⟨A, hAQ, huA⟩ := huQ
        dsimp [id] at huA
        refine ⟨liftPart A, ⟨A, hAQ, rfl⟩, ?_⟩
        simp [liftPart, huA, hzv]
      · let x : ({v}ᶜ : Set V) := ⟨z, hzv⟩
        have hxQ : x ∈ Q.biUnion id := hcov ▸ Finset.mem_univ x
        rw [Finset.mem_biUnion] at hxQ
        obtain ⟨A, hAQ, hxA⟩ := hxQ
        exact ⟨liftPart A, ⟨A, hAQ, rfl⟩, (hliftPart_mem_coe A x).mpr hxA⟩
  have hliftP_step : ∀ {Q Q'}, IsContractionStep Q Q' → IsContractionStep (liftP Q) (liftP Q') := by
    rintro Q Q' ⟨A, hA, B, hB, hne, hmem⟩
    refine ⟨liftPart A, Finset.mem_image_of_mem _ hA, liftPart B, Finset.mem_image_of_mem _ hB,
      hliftPart_inj.ne hne, fun Z ↦ ?_⟩
    simp only [liftP, Finset.mem_image]
    constructor
    · rintro ⟨U, hU, rfl⟩
      rw [hmem] at hU
      rcases hU with rfl | ⟨hUQ, hUA, hUB⟩
      · exact Or.inl (hliftPart_union A B)
      · exact Or.inr ⟨⟨U, hUQ, rfl⟩, hliftPart_inj.ne hUA, hliftPart_inj.ne hUB⟩
    · rintro (rfl | ⟨⟨U, hUQ, rfl⟩, hZA, hZB⟩)
      · exact ⟨A ∪ B, (hmem (A ∪ B)).mpr (Or.inl rfl), hliftPart_union A B⟩
      · exact ⟨U, (hmem U).mpr (Or.inr ⟨hUQ, fun h ↦ hZA (congrArg liftPart h),
          fun h ↦ hZB (congrArg liftPart h)⟩), rfl⟩
  let rec hliftP_chain : ∀ l, IsContractionChain l → IsContractionChain (l.map liftP)
    | [], _ => trivial
    | [_], _ => trivial
    | _ :: _ :: _, hl => ⟨hliftP_step hl.1, hliftP_chain _ hl.2⟩
  have hlift_mixed : ∀ {A B : Finset ({v}ᶜ : Set V)}, Disjoint A B →
      G.IsMixedPair (liftPart A : Set V) (liftPart B : Set V) →
      (G.induce ({v}ᶜ : Set V)).IsMixedPair (A : Set ({v}ᶜ : Set V)) (B : Set ({v}ᶜ : Set V)) := by
    intro A B hdisj hmix
    have hmap : ∀ z ∈ liftPart A, ∃ a ∈ A, ∀ y ∈ liftPart B, (G.Adj z y ↔ G.Adj (a : V) y) := by
      intro z hz
      by_cases hzv : z = v
      · have huA : u' ∈ A := by
          rw [hzv] at hz
          simp only [liftPart, Finset.mem_union, Finset.mem_image] at hz
          rcases hz with ⟨x, _, hxv⟩ | hif
          · exact absurd hxv x.property
          · by_cases huA : u' ∈ A
            · exact huA
            · simp [huA] at hif
        refine ⟨u', huA, fun y hy ↦ ?_⟩
        have hyv : y ≠ v := by
          intro hEq
          have huB : u' ∈ B := by
            rw [hEq] at hy
            simp only [liftPart, Finset.mem_union, Finset.mem_image] at hy
            rcases hy with ⟨x, _, hxv⟩ | hif
            · exact absurd hxv x.property
            · by_cases huB : u' ∈ B
              · exact huB
              · simp [huB] at hif
          exact Finset.disjoint_left.mp hdisj huA huB
        have hyu : y ≠ u := fun hEq ↦ by
          have hyu' : (u' : V) ∈ liftPart B := by dsimp [u']; rwa [← hEq]
          exact Finset.disjoint_left.mp hdisj huA ((hliftPart_mem_coe B u').mp hyu')
        rw [hzv]
        exact htw.symm.adj_iff hyv hyu
      · exact ⟨⟨z, hzv⟩, (hliftPart_mem_coe A ⟨z, hzv⟩).mp hz, fun _ _ ↦ Iff.rfl⟩
    have hmapR : ∀ y ∈ liftPart B, ∃ b ∈ B, ∀ a ∈ A, (G.Adj (a : V) y ↔ G.Adj (a : V) (b : V)) := by
      intro y hy
      by_cases hyv : y = v
      · have huB : u' ∈ B := by
          rw [hyv] at hy
          simp only [liftPart, Finset.mem_union, Finset.mem_image] at hy
          rcases hy with ⟨x, _, hxv⟩ | hif
          · exact absurd hxv x.property
          · by_cases huB : u' ∈ B
            · exact huB
            · simp [huB] at hif
        refine ⟨u', huB, fun a ha ↦ ?_⟩
        have hau : (a : V) ≠ u := fun hEq ↦
          Finset.disjoint_left.mp hdisj ha ((Subtype.ext hEq : a = u') ▸ huB)
        rw [hyv, adj_comm (u := (a : V)) (v := v), adj_comm (u := (a : V)) (v := (u' : V))]
        exact htw.symm.adj_iff a.property hau
      · exact ⟨⟨y, hyv⟩, (hliftPart_mem_coe B ⟨y, hyv⟩).mp hy, fun _ _ ↦ Iff.rfl⟩
    obtain ⟨⟨z₁, hz₁, y₁, hy₁, hadj⟩, ⟨z₂, hz₂, y₂, hy₂, hnot⟩⟩ := hmix
    obtain ⟨a₁, ha₁, hza₁⟩ := hmap z₁ hz₁
    obtain ⟨b₁, hb₁, hyb₁⟩ := hmapR y₁ hy₁
    obtain ⟨a₂, ha₂, hza₂⟩ := hmap z₂ hz₂
    obtain ⟨b₂, hb₂, hyb₂⟩ := hmapR y₂ hy₂
    exact ⟨⟨a₁, ha₁, b₁, hb₁, (hyb₁ a₁ ha₁).mp ((hza₁ y₁ hy₁).mp hadj)⟩,
           ⟨a₂, ha₂, b₂, hb₂, fun h ↦ hnot ((hza₂ y₂ hy₂).mpr ((hyb₂ a₂ ha₂).mpr h))⟩⟩
  have hliftP_width : ∀ Q, IsFinsetPartition Q →
      G.partitionWidth (liftP Q) ≤ (G.induce ({v}ᶜ : Set V)).partitionWidth Q := by
    intro Q ⟨_, hdisjQ, _⟩
    rw [partitionWidth_le_iff]
    intro Z hZ
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hZ
    have hsub : G.partitionMixedNeighbors (liftP Q) (liftPart A) ⊆
        ((G.induce ({v}ᶜ : Set V)).partitionMixedNeighbors Q A).image liftPart := by
      intro W' hW'
      rw [mem_partitionMixedNeighbors] at hW'
      obtain ⟨hW'P, hneBA, hmix⟩ := hW'
      obtain ⟨B, hBQ, rfl⟩ := Finset.mem_image.mp hW'P
      have hBA : B ≠ A := fun h ↦ hneBA (congrArg liftPart h)
      exact Finset.mem_image_of_mem liftPart
        ((G.induce ({v}ᶜ : Set V)).mem_partitionMixedNeighbors.mpr
          ⟨hBQ, hBA, hlift_mixed (hdisjQ hA hBQ hBA.symm) hmix⟩)
    calc G.partitionMixedDegree (liftP Q) (liftPart A)
        ≤ (((G.induce ({v}ᶜ : Set V)).partitionMixedNeighbors Q A).image liftPart).card :=
          Finset.card_le_card hsub
      _ ≤ ((G.induce ({v}ᶜ : Set V)).partitionMixedNeighbors Q A).card := Finset.card_image_le
      _ = (G.induce ({v}ᶜ : Set V)).partitionMixedDegree Q A := rfl
      _ ≤ (G.induce ({v}ᶜ : Set V)).partitionWidth Q := Finset.le_sup hA
  let P₀ : Finset (Finset V) := Finset.univ.image (fun x : V ↦ ({x} : Finset V))
  let P₁ : Finset (Finset V) := liftP (seq.head h0)
  have hP₁_eq : P₁ = insert {u, v} ((P₀.erase {u}).erase {v}) := by
    dsimp [P₁]
    rw [hhead]
    ext Z
    simp only [liftP, liftPart, P₀, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      by_cases hxu : x = u'
      · subst hxu
        left
        ext z; simp [u']
      · right
        have hlift_x : Finset.image Subtype.val {x} ∪ (if u' ∈ ({x} : Finset _) then {v} else ∅) =
            {x.val} := by ext z; simp [Ne.symm hxu]
        rw [hlift_x]
        refine ⟨?_, ?_, ⟨x.val, rfl⟩⟩
        · intro hEq; exact x.property (Finset.singleton_inj.mp hEq)
        · intro hEq; exact hxu (Subtype.ext (Finset.singleton_inj.mp hEq))
    · rintro (rfl | ⟨hZv, hZu, z, rfl⟩)
      · refine ⟨{u'}, ⟨u', rfl⟩, ?_⟩
        ext w; simp [u']
      · have hzv : z ≠ v := fun h ↦ hZv (congrArg singleton h)
        have hzu : z ≠ u := fun h ↦ hZu (congrArg singleton h)
        refine ⟨{⟨z, hzv⟩}, ⟨⟨z, hzv⟩, rfl⟩, ?_⟩
        have hne_u' : u' ≠ ⟨z, hzv⟩ := fun h ↦ hzu (congrArg Subtype.val h.symm)
        simp [hne_u']
  have hstep₀ : IsContractionStep P₀ P₁ := by
    rw [hP₁_eq]
    exact isContractionStep_insert_erase (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      (fun h ↦ htw.ne (Finset.singleton_inj.mp h))
  let seq' := P₀ :: seq.map liftP
  refine (hasTwinWidthLe_iff_of_fintype ‹Fintype V› (Classical.decEq V)).mpr ⟨seq', ?_, ?_⟩
  · refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP'
      · exact isFinsetPartition_singletons V
      · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP'
        exact hliftP_part Q (hparts Q hQ)
    · obtain ⟨hd, tl, rfl⟩ : ∃ hd tl, seq = hd :: tl :=
        match seq with | [] => absurd rfl h0 | hd :: tl => ⟨hd, tl, rfl⟩
      rw [List.head_cons] at hhead
      simp only [seq', List.map_cons]
      have hhd_eq : liftP hd = P₁ := rfl
      rw [hhd_eq]
      exact ⟨hstep₀, hliftP_chain (hd :: tl) hchain⟩
    · intro P hP
      have hne_map : seq.map liftP ≠ [] := by cases seq <;> simp at h0 ⊢
      rw [List.getLast?_cons_of_ne_nil hne_map, List.getLast?_map] at hP
      obtain ⟨Q, hQ, rfl⟩ := Option.mem_map.mp hP
      exact Finset.card_image_le.trans (hlast Q hQ)
  · rw [contractionSeqWidth_le_iff] at hw ⊢
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP'
    · rw [partitionWidth_singletons]; exact Nat.zero_le k
    · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP'
      exact (hliftP_width Q (hparts Q hQ)).trans (hw Q hQ)

end TwinCloning

/-! ### 5. Cographs and Exact Twin-Width Witnesses -/

section CographsAndWitnesses

variable {V : Type*}

/-- Every finite edgeless graph has twin-width `0`. -/
theorem hasTwinWidthLe_bot (V : Type*) [Finite V] : (⊥ : SimpleGraph V).HasTwinWidthLe 0 := by
  let instF : Fintype V := Fintype.ofFinite V
  let instD : DecidableEq V := Classical.decEq V
  obtain ⟨seq, h0, hhead, hparts, hchain, hlast⟩ :=
    (@isFinsetPartition_singletons V instF instD).exists_contractionChain
  exact (hasTwinWidthLe_iff_of_fintype instF instD).mpr
    ⟨seq, ⟨h0, hhead, hparts, hchain, hlast⟩, contractionSeqWidth_le_iff.mpr fun P _ ↦ by simp⟩

/-- `twinWidth (⊥ : SimpleGraph V) = 0`. -/
@[simp]
theorem twinWidth_bot (V : Type*) [Finite V] : (⊥ : SimpleGraph V).twinWidth = 0 :=
  Nat.le_zero.mp (hasTwinWidthLe_bot V).twinWidth_le

/-- Every finite complete graph has twin-width `0`. -/
theorem hasTwinWidthLe_top (V : Type*) [Finite V] : (⊤ : SimpleGraph V).HasTwinWidthLe 0 := by
  let instF : Fintype V := Fintype.ofFinite V
  let instD : DecidableEq V := Classical.decEq V
  obtain ⟨seq, h0, hhead, hparts, hchain, hlast⟩ :=
    (@isFinsetPartition_singletons V instF instD).exists_contractionChain
  refine (hasTwinWidthLe_iff_of_fintype instF instD).mpr
    ⟨seq, ⟨h0, hhead, hparts, hchain, hlast⟩, contractionSeqWidth_le_iff.mpr fun P hP ↦ ?_⟩
  rw [partitionWidth_top_of_pairwiseDisjoint (hparts P hP).2.1]

/-- `twinWidth (⊤ : SimpleGraph V) = 0`. -/
@[simp]
theorem twinWidth_top (V : Type*) [Finite V] : (⊤ : SimpleGraph V).twinWidth = 0 :=
  Nat.le_zero.mp (hasTwinWidthLe_top V).twinWidth_le

/-- Every finite cograph (`P₄`-free graph) has twin-width `0`. -/
theorem IsCograph.hasTwinWidthLe_zero [Finite V] {G : SimpleGraph V} (hG : G.IsCograph) :
    G.HasTwinWidthLe 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) (W : Type _) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsCograph → H.HasTwinWidthLe 0 from
    h (Fintype.card V) V G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard hH
    by_cases hn : n ≤ 1
    · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hbot : H = ⊥ := Subsingleton.elim H ⊥
      subst hbot
      exact hasTwinWidthLe_bot W
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, htw⟩ := hH.hasTwinPair
      have hcard' : Fintype.card ({v}ᶜ : Set W) < n := by
        rw [← hcard, Fintype.card_compl_set]
        have hv1 : Fintype.card ↑({v} : Set W) = 1 := Fintype.card_unique
        omega
      have hH' : (H.induce ({v}ᶜ : Set W)).IsCograph := hH.induce _
      exact (ih _ hcard' _ (H.induce ({v}ᶜ : Set W)) rfl hH').of_areTwins htw

/-- Every finite cograph has `G.twinWidth = 0`. -/
theorem IsCograph.twinWidth_eq_zero [Finite V] {G : SimpleGraph V} (hG : G.IsCograph) :
    G.twinWidth = 0 :=
  Nat.le_zero.mp hG.hasTwinWidthLe_zero.twinWidth_le

/-- The `4`-vertex path graph `pathGraph 4` does not have twin-width `0`. -/
theorem not_hasTwinWidthLe_zero_pathGraph_four : ¬ (pathGraph 4).HasTwinWidthLe 0 := by
  intro h0
  obtain ⟨seq, ⟨hne, hhead, _, hchain, hlast⟩, hw⟩ :=
    (hasTwinWidthLe_iff_of_fintype inferInstance inferInstance).mp h0
  cases seq with
  | nil => exact absurd rfl hne
  | cons P₀ rest =>
    rw [List.head_cons] at hhead
    cases rest with
    | nil =>
      have hcard := hlast P₀ (by simp)
      rw [hhead, Finset.card_image_of_injective _ Finset.singleton_injective,
        Finset.card_fin] at hcard
      omega
    | cons P₁ tl =>
      obtain ⟨X, hX, Y, hY, hneXY, hmem⟩ := hchain.1
      rw [hhead] at hX hY
      rw [Finset.mem_image] at hX hY
      obtain ⟨x, _, rfl⟩ := hX
      obtain ⟨y, _, rfl⟩ := hY
      have hxy : x ≠ y := fun h ↦ hneXY (congrArg singleton h)
      have hntw : ¬ (pathGraph 4).AreTwins x y := fun htw ↦
        not_hasTwinPair_pathGraph_four ⟨x, y, htw⟩
      rw [areTwins_iff, not_and_or] at hntw
      have hdiff := hntw.resolve_left (not_not.mpr hxy)
      push Not at hdiff
      obtain ⟨z, hzx, hzy, hadj⟩ := hdiff
      have hw₁ : (pathGraph 4).partitionWidth P₁ ≤ 0 :=
        contractionSeqWidth_le_iff.mp hw P₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hmemXY : ({x} ∪ {y} : Finset (Fin 4)) ∈ P₁ := (hmem _).mpr (Or.inl rfl)
      have hdeg := (pathGraph 4).partitionWidth_le_iff.mp hw₁ ({x} ∪ {y}) hmemXY
      have hmemZ : ({z} : Finset (Fin 4)) ∈ P₁ := by
        rw [hmem]
        refine Or.inr ⟨?_, fun h ↦ hzx (Finset.singleton_inj.mp h),
          fun h ↦ hzy (Finset.singleton_inj.mp h)⟩
        rw [hhead]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ z)
      have hneZXY : ({z} : Finset (Fin 4)) ≠ {x} ∪ {y} := by
        intro hEq
        have hzmem : z ∈ ({x} ∪ {y} : Finset (Fin 4)) := hEq ▸ Finset.mem_singleton_self z
        simp [hzx, hzy] at hzmem
      have hmix : (pathGraph 4).IsMixedPair (({x} ∪ {y} : Finset (Fin 4)) : Set (Fin 4))
          (({z} : Finset (Fin 4)) : Set (Fin 4)) := by
        rcases hadj with ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩
        · exact ⟨⟨x, by simp, z, by simp, hxz⟩, ⟨y, by simp, z, by simp, hyz⟩⟩
        · exact ⟨⟨y, by simp, z, by simp, hyz⟩, ⟨x, by simp, z, by simp, hxz⟩⟩
      have hpos : 0 < (pathGraph 4).partitionMixedDegree P₁ ({x} ∪ {y}) :=
        Finset.card_pos.mpr
          ⟨{z}, (pathGraph 4).mem_partitionMixedNeighbors.mpr ⟨hmemZ, hneZXY, hmix⟩⟩
      omega

/-- The `4`-vertex path graph `pathGraph 4` has twin-width at most `1`. -/
theorem hasTwinWidthLe_one_pathGraph_four : (pathGraph 4).HasTwinWidthLe 1 := by
  let P₀ : Finset (Finset (Fin 4)) :=
    Finset.univ.image (fun v : Fin 4 ↦ ({v} : Finset (Fin 4)))
  let P₁ : Finset (Finset (Fin 4)) := {{0, 1}, {2}, {3}}
  let P₂ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {3}}
  let P₃ : Finset (Finset (Fin 4)) := {{0, 1, 2, 3}}
  refine (hasTwinWidthLe_iff_of_fintype inferInstance inferInstance).mpr
    ⟨[P₀, P₁, P₂, P₃], ?_, ?_⟩
  · refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
    · intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact isFinsetPartition_singletons (Fin 4)
      · refine ⟨by decide, fun A hA B hB hne ↦ by
          rw [Finset.mem_coe] at hA hB; fin_cases hA <;> fin_cases hB <;> simp_all [Function.onFun],
          by decide⟩
      · refine ⟨by decide, fun A hA B hB hne ↦ by
          rw [Finset.mem_coe] at hA hB; fin_cases hA <;> fin_cases hB <;> simp_all [Function.onFun],
          by decide⟩
      · refine ⟨by decide, fun A hA B hB hne ↦ by
          rw [Finset.mem_coe] at hA hB; fin_cases hA; fin_cases hB; exact absurd rfl hne,
          by decide⟩
    · refine ⟨⟨{0}, by decide, {1}, by decide, by decide, fun Z ↦ by fin_cases Z <;> decide⟩,
        ⟨{0, 1}, by decide, {2}, by decide, by decide, fun Z ↦ by fin_cases Z <;> decide⟩,
        ⟨{0, 1, 2}, by decide, {3}, by decide, by decide, fun Z ↦ by fin_cases Z <;> decide⟩,
        trivial⟩
    · intro P hP
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hP
      subst hP; decide
  · rw [contractionSeqWidth_le_iff]
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · rw [partitionWidth_singletons (V := Fin 4)]; exact Nat.zero_le 1
    · rw [partitionWidth_le_iff]
      intro X hX
      have hsub : (pathGraph 4).partitionMixedNeighbors P₁ X ⊆
          P₁.filter (fun Y ↦ Y ≠ X ∧
            (∃ x₁ ∈ X, ∃ y₁ ∈ Y, (pathGraph 4).Adj x₁ y₁) ∧
            (∃ x₂ ∈ X, ∃ y₂ ∈ Y, ¬ (pathGraph 4).Adj x₂ y₂)) := by
        intro Y hY
        rw [mem_partitionMixedNeighbors] at hY
        rcases hY with ⟨hYP, hne, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
        exact Finset.mem_filter.mpr ⟨hYP, hne, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      fin_cases hX <;> decide
    · rw [partitionWidth_le_iff]
      intro X hX
      have hsub : (pathGraph 4).partitionMixedNeighbors P₂ X ⊆
          P₂.filter (fun Y ↦ Y ≠ X ∧
            (∃ x₁ ∈ X, ∃ y₁ ∈ Y, (pathGraph 4).Adj x₁ y₁) ∧
            (∃ x₂ ∈ X, ∃ y₂ ∈ Y, ¬ (pathGraph 4).Adj x₂ y₂)) := by
        intro Y hY
        rw [mem_partitionMixedNeighbors] at hY
        rcases hY with ⟨hYP, hne, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
        exact Finset.mem_filter.mpr ⟨hYP, hne, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      fin_cases hX <;> decide
    · rw [partitionWidth_le_iff]
      intro X hX
      have hsub : (pathGraph 4).partitionMixedNeighbors P₃ X ⊆
          P₃.filter (fun Y ↦ Y ≠ X ∧
            (∃ x₁ ∈ X, ∃ y₁ ∈ Y, (pathGraph 4).Adj x₁ y₁) ∧
            (∃ x₂ ∈ X, ∃ y₂ ∈ Y, ¬ (pathGraph 4).Adj x₂ y₂)) := by
        intro Y hY
        rw [mem_partitionMixedNeighbors] at hY
        rcases hY with ⟨hYP, hne, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
        exact Finset.mem_filter.mpr ⟨hYP, hne, ⟨x₁, hx₁, y₁, hy₁, hadj⟩, ⟨x₂, hx₂, y₂, hy₂, hnot⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      fin_cases hX; decide

/-- The `4`-vertex path graph `pathGraph 4` has twin-width exactly `1`. -/
@[simp]
theorem twinWidth_pathGraph_four : (pathGraph 4).twinWidth = 1 := by
  apply le_antisymm hasTwinWidthLe_one_pathGraph_four.twinWidth_le
  by_contra hlt
  have h0 : (pathGraph 4).twinWidth ≤ 0 := by omega
  exact not_hasTwinWidthLe_zero_pathGraph_four (twinWidth_le_iff_of_finite.mp h0)

end CographsAndWitnesses

end SimpleGraph
