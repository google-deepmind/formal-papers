module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Basic.Finite.Sum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Graphical Bell Invariants Under Complete Joins and Universal Vertices

This module establishes the multiplicative and additive laws for the graphical Stirling numbers
$S(G, k)$, graphical Bell number $\mathcal{B}(G)$, graphical $2$-Bell number $\mathcal{T}(G)$,
and average color count $\mathcal{A}(G)$ under the complete graph join `SimpleGraph.join` and at
universal (dominant) vertices.

## Main declarations

* `SimpleGraph.Partition.joinProdEquiv`: equivalence
  `(G.join H).Partition ≃ G.Partition × H.Partition`.
* `SimpleGraph.colorPartitionCount_join`, `SimpleGraph.graphicalBell_join`,
  `SimpleGraph.graphicalTwoBell_join`, `SimpleGraph.avgColorCount_join`: complete-join formulas
  $\mathcal{B}(G + H) = \mathcal{B}(G)\,\mathcal{B}(H)$,
  $\mathcal{T}(G + H) = \mathcal{T}(G)\,\mathcal{B}(H) + \mathcal{B}(G)\,\mathcal{T}(H)$, and
  $\mathcal{A}(G + H) = \mathcal{A}(G) + \mathcal{A}(H)$.
* `SimpleGraph.Iso.induceComplJoinTopUnitOfIsUniversal`: isomorphism
  `(G.induce ({v}ᶜ : Set V)).join (⊤ : SimpleGraph Unit) ≃g G` for a universal vertex `v`.
* `SimpleGraph.graphicalBell_of_isUniversal`, `SimpleGraph.graphicalTwoBell_of_isUniversal`,
  `SimpleGraph.avgColorCount_of_isUniversal`: dominant-vertex formulas
  $\mathcal{B}(G) = \mathcal{B}(G - v)$, $\mathcal{T}(G) = \mathcal{T}(G - v) + \mathcal{B}(G - v)$,
  and $\mathcal{A}(G) = \mathcal{A}(G - v) + 1$.

## Source correspondence

* `thm:sg_gb_join_and_universal`: `SimpleGraph.Partition.joinProdEquiv`,
  `SimpleGraph.colorPartitionCount_join`, `SimpleGraph.graphicalBell_join`,
  `SimpleGraph.graphicalTwoBell_join`, `SimpleGraph.avgColorCount_join`,
  `SimpleGraph.Iso.induceComplJoinTopUnitOfIsUniversal`,
  `SimpleGraph.graphicalBell_of_isUniversal`, `SimpleGraph.graphicalTwoBell_of_isUniversal`,
  `SimpleGraph.avgColorCount_of_isUniversal`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

private theorem part_nonempty' {V : Type*} {G : SimpleGraph V} {P : G.Partition} {s : Set V}
    (hs : s ∈ P.parts) : s.Nonempty :=
  Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)

namespace Partition

section JoinEquiv

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

private lemma mem_join_part_inl_of_mem {R : (G.join H).Partition} {b : Set (V ⊕ W)}
    (hb : b ∈ R.parts) {v : V} (hv : Sum.inl v ∈ b) {z : V ⊕ W} (hz : z ∈ b) :
    ∃ u : V, z = Sum.inl u := by
  cases z with
  | inl u => exact ⟨u, rfl⟩
  | inr w =>
    exact False.elim (R.independent b hb hv hz (by simp) (join_adj_inl_inr v w))

private lemma mem_join_part_inr_of_mem {R : (G.join H).Partition} {b : Set (V ⊕ W)}
    (hb : b ∈ R.parts) {w : W} (hw : Sum.inr w ∈ b) {z : V ⊕ W} (hz : z ∈ b) :
    ∃ y : W, z = Sum.inr y := by
  cases z with
  | inl v =>
    exact False.elim (R.independent b hb hw hz (by simp) (join_adj_inr_inl w v))
  | inr y => exact ⟨y, rfl⟩

private lemma eq_image_inl_preimage {R : (G.join H).Partition} {b : Set (V ⊕ W)}
    (hb : b ∈ R.parts) {v : V} (hv : Sum.inl v ∈ b) :
    Sum.inl '' (Sum.inl ⁻¹' b) = b := by
  ext z
  refine ⟨fun ⟨u, hu, hzu⟩ ↦ hzu ▸ hu, fun hz ↦ ?_⟩
  obtain ⟨u, rfl⟩ := mem_join_part_inl_of_mem G H hb hv hz
  exact ⟨u, hz, rfl⟩

private lemma eq_image_inr_preimage {R : (G.join H).Partition} {b : Set (V ⊕ W)}
    (hb : b ∈ R.parts) {w : W} (hw : Sum.inr w ∈ b) :
    Sum.inr '' (Sum.inr ⁻¹' b) = b := by
  ext z
  refine ⟨fun ⟨y, hy, hzy⟩ ↦ hzy ▸ hy, fun hz ↦ ?_⟩
  obtain ⟨y, rfl⟩ := mem_join_part_inr_of_mem G H hb hw hz
  exact ⟨y, hz, rfl⟩

private def joinFst (R : (G.join H).Partition) : G.Partition where
  parts := {s : Set V | Sum.inl '' s ∈ R.parts}
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun v ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, Set.image_empty] at h0
      exact R.isPartition.1 h0
    · let b := R.partOfVertex (Sum.inl v)
      have hb : b ∈ R.parts := R.partOfVertex_mem (Sum.inl v)
      have hv : Sum.inl v ∈ b := R.mem_partOfVertex (Sum.inl v)
      have heq : Sum.inl '' (Sum.inl ⁻¹' b) = b := eq_image_inl_preimage G H hb hv
      have hmem : Sum.inl ⁻¹' b ∈ {s : Set V | Sum.inl '' s ∈ R.parts} := by
        rw [Set.mem_ofPred_eq, heq]
        exact hb
      refine ⟨Sum.inl ⁻¹' b, ⟨hmem, hv⟩, ?_⟩
      rintro s ⟨hs, hvs⟩
      have hbs : Sum.inl '' s = b :=
        partOfVertex_eq_of_mem hs (Set.mem_image_of_mem Sum.inl hvs) |>.symm
      exact Set.image_injective.2 Sum.inl_injective (hbs.trans heq.symm)
  independent := fun s hs x hx y hy hxy hadj ↦
    R.independent (Sum.inl '' s) hs ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      (fun h ↦ hxy (Sum.inl_injective h)) ((join_adj_inl).2 hadj)

private def joinSnd (R : (G.join H).Partition) : H.Partition where
  parts := {t : Set W | Sum.inr '' t ∈ R.parts}
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun w ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, Set.image_empty] at h0
      exact R.isPartition.1 h0
    · let b := R.partOfVertex (Sum.inr w)
      have hb : b ∈ R.parts := R.partOfVertex_mem (Sum.inr w)
      have hw : Sum.inr w ∈ b := R.mem_partOfVertex (Sum.inr w)
      have heq : Sum.inr '' (Sum.inr ⁻¹' b) = b := eq_image_inr_preimage G H hb hw
      have hmem : Sum.inr ⁻¹' b ∈ {t : Set W | Sum.inr '' t ∈ R.parts} := by
        rw [Set.mem_ofPred_eq, heq]
        exact hb
      refine ⟨Sum.inr ⁻¹' b, ⟨hmem, hw⟩, ?_⟩
      rintro t ⟨ht, hwt⟩
      have hbt : Sum.inr '' t = b :=
        partOfVertex_eq_of_mem ht (Set.mem_image_of_mem Sum.inr hwt) |>.symm
      exact Set.image_injective.2 Sum.inr_injective (hbt.trans heq.symm)
  independent := fun t ht x hx y hy hxy hadj ↦
    R.independent (Sum.inr '' t) ht ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      (fun h ↦ hxy (Sum.inr_injective h)) ((join_adj_inr).2 hadj)

private def joinMk (P : G.Partition) (Q : H.Partition) : (G.join H).Partition where
  parts := (fun s : Set V ↦ Sum.inl '' s) '' P.parts ∪ (fun t : Set W ↦ Sum.inr '' t) '' Q.parts
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun z ↦ ?_⟩
    · rcases h0 with ⟨s, hs, hemp⟩ | ⟨t, ht, hemp⟩
      · exact ((part_nonempty' hs).image Sum.inl).ne_empty hemp
      · exact ((part_nonempty' ht).image Sum.inr).ne_empty hemp
    · cases z with
      | inl v =>
        refine ⟨Sum.inl '' P.partOfVertex v,
          ⟨Or.inl ⟨P.partOfVertex v, P.partOfVertex_mem v, rfl⟩,
            Set.mem_image_of_mem Sum.inl (P.mem_partOfVertex v)⟩, ?_⟩
        rintro _ ⟨⟨s, hs, rfl⟩ | ⟨t, _, rfl⟩, hmem⟩
        · obtain ⟨u, hu, hu_eq⟩ := hmem
          have huv : u = v := Sum.inl_injective hu_eq
          rw [partOfVertex_eq_of_mem hs (huv ▸ hu)]
        · obtain ⟨w, _, hw⟩ := hmem
          exact False.elim (Sum.inr_ne_inl hw)
      | inr w =>
        refine ⟨Sum.inr '' Q.partOfVertex w,
          ⟨Or.inr ⟨Q.partOfVertex w, Q.partOfVertex_mem w, rfl⟩,
            Set.mem_image_of_mem Sum.inr (Q.mem_partOfVertex w)⟩, ?_⟩
        rintro _ ⟨⟨s, _, rfl⟩ | ⟨t, ht, rfl⟩, hmem⟩
        · obtain ⟨v, _, hv⟩ := hmem
          exact False.elim (Sum.inl_ne_inr hv)
        · obtain ⟨y, hy, hy_eq⟩ := hmem
          have hyw : y = w := Sum.inr_injective hy_eq
          rw [partOfVertex_eq_of_mem ht (hyw ▸ hy)]
  independent := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩) _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    · exact P.independent s hs hx hy (fun h ↦ hne (congrArg Sum.inl h)) ((join_adj_inl).1 hadj)
    · exact Q.independent t ht hx hy (fun h ↦ hne (congrArg Sum.inr h)) ((join_adj_inr).1 hadj)

/-- Equivalence `(G.join H).Partition ≃ G.Partition × H.Partition`: every independent partition of
a complete join decomposes uniquely into independent partitions of the two factors. -/
noncomputable def joinProdEquiv : (G.join H).Partition ≃ G.Partition × H.Partition where
  toFun R := (joinFst G H R, joinSnd G H R)
  invFun pq := joinMk G H pq.1 pq.2
  left_inv R := ext <| Set.ext fun b ↦ by
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hs
      · exact ht
    · obtain ⟨z, hz⟩ := part_nonempty' hb
      cases z with
      | inl v =>
        have heq := eq_image_inl_preimage G H hb hz
        have hmem : Sum.inl ⁻¹' b ∈ {s : Set V | Sum.inl '' s ∈ R.parts} := by
          rw [Set.mem_ofPred_eq, heq]
          exact hb
        exact Or.inl ⟨Sum.inl ⁻¹' b, hmem, heq⟩
      | inr w =>
        have heq := eq_image_inr_preimage G H hb hz
        have hmem : Sum.inr ⁻¹' b ∈ {t : Set W | Sum.inr '' t ∈ R.parts} := by
          rw [Set.mem_ofPred_eq, heq]
          exact hb
        exact Or.inr ⟨Sum.inr ⁻¹' b, hmem, heq⟩
  right_inv pq := by
    rcases pq with ⟨P, Q⟩
    ext
    · simp only [joinFst, joinMk, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
      refine ⟨?_, fun hs ↦ Or.inl ⟨_, hs, rfl⟩⟩
      rintro (⟨s', hs', heq⟩ | ⟨t', ht', heq⟩)
      · rwa [← Set.image_injective.2 Sum.inl_injective heq]
      · obtain ⟨w, hw⟩ := part_nonempty' ht'
        have hmem : (Sum.inr w : V ⊕ W) ∈ (Sum.inr '' t' : Set (V ⊕ W)) := ⟨w, hw, rfl⟩
        rw [heq] at hmem
        obtain ⟨v, _, hv⟩ := hmem
        exact False.elim (Sum.inl_ne_inr hv)
    · simp only [joinSnd, joinMk, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
      refine ⟨?_, fun ht ↦ Or.inr ⟨_, ht, rfl⟩⟩
      rintro (⟨s', hs', heq⟩ | ⟨t', ht', heq⟩)
      · obtain ⟨v, hv⟩ := part_nonempty' hs'
        have hmem : (Sum.inl v : V ⊕ W) ∈ (Sum.inl '' s' : Set (V ⊕ W)) := ⟨v, hv, rfl⟩
        rw [heq] at hmem
        obtain ⟨w, _, hw⟩ := hmem
        exact False.elim (Sum.inr_ne_inl hw)
      · rwa [← Set.image_injective.2 Sum.inr_injective heq]

/-- Under `joinProdEquiv`, the number of blocks of `(P, Q)` in `G.join H` is
`Nat.card P.parts + Nat.card Q.parts`. -/
theorem card_parts_joinProdEquiv_symm [Finite V] [Finite W] (P : G.Partition) (Q : H.Partition) :
    Nat.card ((joinProdEquiv G H).symm (P, Q)).parts = Nat.card P.parts + Nat.card Q.parts := by
  classical
  have : Fintype P.parts := (Set.toFinite P.parts).fintype
  have : Fintype Q.parts := (Set.toFinite Q.parts).fintype
  have : Fintype ((joinProdEquiv G H).symm (P, Q)).parts :=
    (Set.toFinite ((joinProdEquiv G H).symm (P, Q)).parts).fintype
  let f : P.parts ⊕ Q.parts → ((joinProdEquiv G H).symm (P, Q)).parts :=
    Sum.elim
      (fun s ↦ ⟨Sum.inl '' s.val, Or.inl ⟨s.val, s.property, rfl⟩⟩)
      (fun t ↦ ⟨Sum.inr '' t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩)
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun b ↦ ?_⟩
    · rintro (s₁ | t₁) (s₂ | t₂) h
      · exact congrArg Sum.inl (Subtype.ext (Set.image_injective.2 Sum.inl_injective
          (Subtype.mk.inj h)))
      · obtain ⟨v, hv⟩ := part_nonempty' s₁.property
        have hmem : (Sum.inl v : V ⊕ W) ∈ Sum.inl '' s₁.val := ⟨v, hv, rfl⟩
        rw [Subtype.mk.inj h] at hmem
        obtain ⟨w, _, hw⟩ := hmem
        exact False.elim (Sum.inr_ne_inl hw)
      · obtain ⟨v, hv⟩ := part_nonempty' s₂.property
        have hmem : (Sum.inl v : V ⊕ W) ∈ Sum.inl '' s₂.val := ⟨v, hv, rfl⟩
        rw [← Subtype.mk.inj h] at hmem
        obtain ⟨w, _, hw⟩ := hmem
        exact False.elim (Sum.inr_ne_inl hw)
      · exact congrArg Sum.inr (Subtype.ext (Set.image_injective.2 Sum.inr_injective
          (Subtype.mk.inj h)))
    · rcases b.property with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
      · exact ⟨Sum.inl ⟨s, hs⟩, Subtype.ext heq⟩
      · exact ⟨Sum.inr ⟨t, ht⟩, Subtype.ext heq⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_sum]
  exact (Fintype.card_of_bijective hbij).symm

/-- Splitting a partition `R : (G.join H).Partition` along `joinProdEquiv` sums the block
counts of its two factors. -/
theorem card_parts_joinProdEquiv [Finite V] [Finite W] (R : (G.join H).Partition) :
    Nat.card R.parts =
      Nat.card (joinProdEquiv G H R).1.parts + Nat.card (joinProdEquiv G H R).2.parts := by
  have hc := card_parts_joinProdEquiv_symm G H (joinProdEquiv G H R).1 (joinProdEquiv G H R).2
  simpa using hc

end JoinEquiv

end Partition

section JoinInvariants

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- Graphical Stirling number of a complete join:
$S(G + H, k) = \sum_{i=0}^{k} S(G, i)\,S(H, k - i)$. -/
theorem colorPartitionCount_join [Finite V] [Finite W] (k : ℕ) :
    (G.join H).colorPartitionCount k =
      ∑ i ∈ Finset.range (k + 1), G.colorPartitionCount i * H.colorPartitionCount (k - i) := by
  classical
  let e := Partition.joinProdEquiv G H
  let invMap :
      (Σ i : Fin (k + 1),
        {P : G.Partition // Nat.card P.parts = i.val} ×
          {Q : H.Partition // Nat.card Q.parts = k - i.val}) →
      {R : (G.join H).Partition // Nat.card R.parts = k} :=
    fun ⟨i, P, Q⟩ ↦
      ⟨e.symm (P.val, Q.val), by
        have hlt := i.isLt
        rw [Partition.card_parts_joinProdEquiv_symm, P.property, Q.property]
        omega⟩
  have hbij : Function.Bijective invMap := by
    refine ⟨?_, fun ⟨R, hR⟩ ↦ ?_⟩
    · rintro ⟨i₁, ⟨P₁, hP₁⟩, ⟨Q₁, hQ₁⟩⟩ ⟨i₂, ⟨P₂, hP₂⟩, ⟨Q₂, hQ₂⟩⟩ h
      rcases Prod.mk.inj (e.symm.injective (Subtype.mk.inj h)) with ⟨rfl, rfl⟩
      have hi : i₁ = i₂ := Fin.ext (hP₁.symm.trans hP₂)
      cases hi
      rfl
    · have hc : Nat.card (e R).1.parts + Nat.card (e R).2.parts = k :=
        (Partition.card_parts_joinProdEquiv G H R).symm.trans hR
      let i : Fin (k + 1) := ⟨Nat.card (e R).1.parts, by omega⟩
      have hi : i.val = Nat.card (e R).1.parts := rfl
      refine ⟨⟨i, ⟨(e R).1, rfl⟩, ⟨(e R).2, by rw [hi]; omega⟩⟩,
        Subtype.ext (e.symm_apply_apply R)⟩
  have hequiv := Equiv.ofBijective invMap hbij
  have : Fintype {R : (G.join H).Partition // Nat.card R.parts = k} := Fintype.ofFinite _
  have : ∀ i : ℕ, Fintype {P : G.Partition // Nat.card P.parts = i} := fun _ ↦ Fintype.ofFinite _
  have : ∀ j : ℕ, Fintype {Q : H.Partition // Nat.card Q.parts = j} := fun _ ↦ Fintype.ofFinite _
  rw [colorPartitionCount_def, ← Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card
      ({P : G.Partition // Nat.card P.parts = i} ×
        {Q : H.Partition // Nat.card Q.parts = k - i})) (k + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    colorPartitionCount_def, colorPartitionCount_def]

/-- Multiplicativity of the graphical Bell number under complete join:
$\mathcal{B}(G + H) = \mathcal{B}(G)\,\mathcal{B}(H)$. -/
@[simp]
theorem graphicalBell_join [Finite V] [Finite W] :
    (G.join H).graphicalBell = G.graphicalBell * H.graphicalBell := by
  rw [graphicalBell_def, graphicalBell_def, graphicalBell_def,
    Nat.card_congr (Partition.joinProdEquiv G H), Nat.card_prod]

/-- Leibniz rule for the graphical $2$-Bell number under complete join:
$\mathcal{T}(G + H) = \mathcal{T}(G)\,\mathcal{B}(H) + \mathcal{B}(G)\,\mathcal{T}(H)$. -/
@[simp]
theorem graphicalTwoBell_join [Finite V] [Finite W] :
    (G.join H).graphicalTwoBell =
      G.graphicalTwoBell * H.graphicalBell + G.graphicalBell * H.graphicalTwoBell := by
  classical
  have : Fintype (G.join H).Partition := Fintype.ofFinite _
  have : Fintype G.Partition := Fintype.ofFinite _
  have : Fintype H.Partition := Fintype.ofFinite _
  let e := Partition.joinProdEquiv G H
  rw [graphicalTwoBell_def, graphicalTwoBell_def, graphicalTwoBell_def,
    graphicalBell_def, graphicalBell_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc
    ∑ R : (G.join H).Partition, Nat.card R.parts
        = ∑ R : (G.join H).Partition,
            (Nat.card (e R).1.parts + Nat.card (e R).2.parts) :=
          Finset.sum_congr rfl fun R _ ↦ Partition.card_parts_joinProdEquiv G H R
    _ = ∑ pq : G.Partition × H.Partition, (Nat.card pq.1.parts + Nat.card pq.2.parts) :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = (∑ pq : G.Partition × H.Partition, Nat.card pq.1.parts) +
          ∑ pq : G.Partition × H.Partition, Nat.card pq.2.parts := Finset.sum_add_distrib
    _ = (∑ P : G.Partition, Nat.card P.parts) * Nat.card H.Partition +
          Nat.card G.Partition * ∑ Q : H.Partition, Nat.card Q.parts := by
          simp [Fintype.sum_prod_type, Finset.sum_const, Nat.card_eq_fintype_card,
            ← Finset.sum_mul, mul_comm]

/-- Additivity of the average color count under complete join:
$\mathcal{A}(G + H) = \mathcal{A}(G) + \mathcal{A}(H)$. -/
@[simp]
theorem avgColorCount_join [Finite V] [Finite W] :
    (G.join H).avgColorCount = G.avgColorCount + H.avgColorCount := by
  rw [avgColorCount_def, avgColorCount_def, avgColorCount_def, graphicalBell_join,
    graphicalTwoBell_join]
  have hG : (G.graphicalBell : ℚ) ≠ 0 := Nat.cast_ne_zero.2 G.graphicalBell_ne_zero
  have hH : (H.graphicalBell : ℚ) ≠ 0 := Nat.cast_ne_zero.2 H.graphicalBell_ne_zero
  push_cast
  field_simp

end JoinInvariants

section UniqueAndUniversal

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- On a `Unique` vertex type (e.g. $K_1$), $S(H, k) = [k = 1]$. -/
@[simp]
theorem colorPartitionCount_unique [Unique W] (k : ℕ) :
    H.colorPartitionCount k = if k = 1 then 1 else 0 := by
  have hcard : Nat.card W = 1 := Nat.card_unique
  rcases eq_or_ne k 1 with rfl | hk
  · simp only [↓reduceIte]
    conv_lhs => rw [← hcard]
    exact colorPartitionCount_card_self (G := H)
  · simp only [hk, ↓reduceIte]
    rcases eq_or_ne k 0 with rfl | hk0
    · exact colorPartitionCount_zero_of_nonempty
    · exact colorPartitionCount_eq_zero_of_lt (by omega)

/-- On a `Unique` vertex type ($K_1$), $\mathcal{B}(H) = 1$. -/
@[simp]
theorem graphicalBell_unique [Unique W] : H.graphicalBell = 1 := by
  rw [graphicalBell_eq_sum_colorPartitionCount, Nat.card_unique]
  simp

/-- On a `Unique` vertex type ($K_1$), $\mathcal{T}(H) = 1$. -/
@[simp]
theorem graphicalTwoBell_unique [Unique W] : H.graphicalTwoBell = 1 := by
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_unique]
  simp

/-- On a `Unique` vertex type ($K_1$), $\mathcal{A}(H) = 1$. -/
@[simp]
theorem avgColorCount_unique [Unique W] : H.avgColorCount = 1 := by
  simp [avgColorCount_def]

/-- Joining a graph with a single vertex shifts graphical Stirling numbers by one:
$S(G + K_1, k) = S(G, k - 1)$ for $k \ge 1$ and $0$ for $k = 0$. -/
@[simp]
theorem colorPartitionCount_join_unique [Finite V] [Unique W] (k : ℕ) :
    (G.join H).colorPartitionCount k = if k = 0 then 0 else G.colorPartitionCount (k - 1) := by
  rw [colorPartitionCount_join]
  rcases k with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : ∀ i ∈ Finset.range (k + 2),
        G.colorPartitionCount i * H.colorPartitionCount (k + 1 - i) =
          if i = k then G.colorPartitionCount k else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [colorPartitionCount_unique (H := H)]
      split_ifs with h1 h2 h2
      · rw [mul_one, h2]
      · omega
      · omega
      · exact Nat.mul_zero _
    rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
    simp

/-- Canonical graph isomorphism between `(G.induce ({v}ᶜ : Set V)).join (⊤ : SimpleGraph Unit)`
and `G` when `v` is a universal (dominant) vertex of `G`. -/
@[expose] noncomputable def Iso.induceComplJoinTopUnitOfIsUniversal {v : V} (hv : G.IsUniversal v) :
    (G.induce ({v}ᶜ : Set V)).join (⊤ : SimpleGraph Unit) ≃g G where
  toFun := Sum.elim Subtype.val (fun _ ↦ v)
  invFun x := @dite _ (x = v) (Classical.propDecidable _)
    (fun _ ↦ Sum.inr ()) (fun hx ↦ Sum.inl ⟨x, hx⟩)
  left_inv := by
    rintro (⟨x, hx⟩ | ⟨⟩)
    · have hne : x ≠ v := hx
      simp [hne]
    · simp
  right_inv x := by
    by_cases hx : x = v <;> simp [hx]
  map_rel_iff' {x y} := by
    rcases x with ⟨x, hx⟩ | ⟨⟩ <;> rcases y with ⟨y, hy⟩ | ⟨⟩
    · simp
    · change G.Adj x v ↔ True
      exact iff_true_intro (hv fun h ↦ hx h.symm).symm
    · change G.Adj v y ↔ True
      exact iff_true_intro (hv fun h ↦ hy h.symm)
    · simp

/-- At a universal (dominant) vertex `v` of a finite graph `G`,
$\mathcal{B}(G) = \mathcal{B}(G - v)$. -/
theorem graphicalBell_of_isUniversal [Finite V] {v : V} (hv : G.IsUniversal v) :
    G.graphicalBell = (G.induce ({v}ᶜ : Set V)).graphicalBell := by
  have he := (Iso.induceComplJoinTopUnitOfIsUniversal G hv).graphicalBell_eq
  simpa using he.symm

/-- At a universal (dominant) vertex `v` of a finite graph `G`,
$\mathcal{T}(G) = \mathcal{T}(G - v) + \mathcal{B}(G - v)$. -/
theorem graphicalTwoBell_of_isUniversal [Finite V] {v : V} (hv : G.IsUniversal v) :
    G.graphicalTwoBell =
      (G.induce ({v}ᶜ : Set V)).graphicalTwoBell + (G.induce ({v}ᶜ : Set V)).graphicalBell := by
  have he := (Iso.induceComplJoinTopUnitOfIsUniversal G hv).graphicalTwoBell_eq
  simpa using he.symm

/-- At a universal (dominant) vertex `v` of a finite graph `G`,
$\mathcal{A}(G) = \mathcal{A}(G - v) + 1$. -/
theorem avgColorCount_of_isUniversal [Finite V] {v : V} (hv : G.IsUniversal v) :
    G.avgColorCount = (G.induce ({v}ᶜ : Set V)).avgColorCount + 1 := by
  have he := (Iso.induceComplJoinTopUnitOfIsUniversal G hv).avgColorCount_eq
  simpa using he.symm

end UniqueAndUniversal

end SimpleGraph
