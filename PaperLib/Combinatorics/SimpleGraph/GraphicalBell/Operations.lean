module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex Addition, Vertex Deletion, and Simplicial-Edge Monotonicity

This module proves the single-vertex addition recurrences for graphical Bell and $2$-Bell
numbers and establishes strict monotonicity of the average color count $\mathcal{A}(G)$ under
deleting vertices whose neighborhoods satisfy $\chi(G[N(v)]) \ge |N(v)| - 3$ (in particular,
vertices of degree at most $4$ or simplicial vertices) as well as deleting edges incident to
simplicial vertices.

## Main declarations

* `SimpleGraph.colorPartitionSubsetCount_neighborSet_add_one`: single-vertex recurrence
  $S_{N(v), i}(G, k + 1) = S_{N(v), i}(G - v, k) + (k + 1 - i)\,S_{N(v), i}(G - v, k + 1)$.
* `SimpleGraph.graphicalBell_eq_induce_compl_add_sum`,
  `SimpleGraph.graphicalTwoBell_eq_induce_compl_add_sum`: vertex-addition formulas expressing
  $\mathcal{B}(G)$ and $\mathcal{T}(G)$ in terms of $G - v$.
* `SimpleGraph.avgColorCount_induce_compl_lt_of_le_chromaticNumber`: strict decrease
  $\mathcal{A}(G - v) < \mathcal{A}(G)$ when $(|N(v)| - 3 : \mathbb{N}) \le \chi(G[N(v)])$.
* `SimpleGraph.avgColorCount_induce_compl_lt_of_ncard_neighborSet_le_four`,
  `SimpleGraph.avgColorCount_induce_compl_lt_of_degree_le_four`,
  `SimpleGraph.avgColorCount_induce_compl_lt_of_isSimplicial`: specializations to vertices of
  degree at most $4$ and simplicial vertices.
* `SimpleGraph.Iso.mergeVerticesInduceComplOfIsSimplicial`: canonical isomorphism
  $G_{|wv} \simeq_g G - v$ when `v` is simplicial and `G.Adj v w`.
* `SimpleGraph.avgColorCount_deleteEdges_lt_of_isSimplicial`: strict decrease
  $\mathcal{A}(G - vw) < \mathcal{A}(G)$ when `v` is simplicial and `G.Adj v w`.

## Source correspondence

* `lem:sg_gb_vertex_addition`: `SimpleGraph.colorPartitionSubsetCount_neighborSet_add_one`,
  `SimpleGraph.graphicalBell_eq_induce_compl_add_sum`,
  `SimpleGraph.graphicalTwoBell_eq_induce_compl_add_sum`.
* `thm:sg_gb_vertex_addition_strict`:
  `SimpleGraph.avgColorCount_induce_compl_lt_of_le_chromaticNumber`,
  `SimpleGraph.avgColorCount_induce_compl_lt_of_ncard_neighborSet_le_four`,
  `SimpleGraph.avgColorCount_induce_compl_lt_of_degree_le_four`,
  `SimpleGraph.avgColorCount_induce_compl_lt_of_isSimplicial`,
  `SimpleGraph.Iso.mergeVerticesInduceComplOfIsSimplicial`,
  `SimpleGraph.graphicalBell_deleteEdges_of_isSimplicial`,
  `SimpleGraph.graphicalTwoBell_deleteEdges_of_isSimplicial`,
  `SimpleGraph.avgColorCount_deleteEdges_lt_of_isSimplicial`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

private theorem part_nonempty_ops {V : Type*} {G : SimpleGraph V} {P : G.Partition} {s : Set V}
    (hs : s ∈ P.parts) : s.Nonempty :=
  Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)

section VertexAddition

variable {V : Type*} (G : SimpleGraph V) (v : V)

private def equivNeighborSet_compl :
    (G.neighborSet v) ≃ {x : ({v}ᶜ : Set V) // x.val ∈ G.neighborSet v} where
  toFun u := ⟨⟨u.val, (G.ne_of_adj u.property).symm⟩, u.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_preimage_neighborSet :
    Nat.card (Subtype.val ⁻¹' G.neighborSet v : Set ({v}ᶜ : Set V)) =
      Nat.card (G.neighborSet v) :=
  (Nat.card_congr (equivNeighborSet_compl G v)).symm

private lemma preimage_image_coe {v : V} {t : Set ({v}ᶜ : Set V)} :
    (Subtype.val ⁻¹' (Subtype.val '' t) : Set ({v}ᶜ : Set V)) = t :=
  Set.preimage_image_eq t Subtype.val_injective

private lemma preimage_insert_coe {v : V} {t : Set ({v}ᶜ : Set V)} :
    (Subtype.val ⁻¹' insert v (Subtype.val '' t) : Set ({v}ᶜ : Set V)) = t := by
  ext ⟨x, hx⟩
  have hne : x ≠ v := hx
  simp [hne]

private lemma singleton_notMem_image_coe {v : V} {t : Set ({v}ᶜ : Set V)} :
    Subtype.val '' t ≠ ({v} : Set V) := by
  intro h
  have hv : v ∈ ({v} : Set V) := rfl
  rw [← h] at hv
  obtain ⟨⟨y, hy⟩, _, hyx⟩ := hv
  exact hy hyx

private lemma insert_ne_singleton_of_nonempty {v : V} {t : Set ({v}ᶜ : Set V)}
    (ht : t.Nonempty) : insert v (Subtype.val '' t) ≠ ({v} : Set V) := by
  intro h
  obtain ⟨x, hx⟩ := ht
  have hxmem : x.val ∈ insert v (Subtype.val '' t) := Or.inr ⟨x, hx, rfl⟩
  rw [h, Set.mem_singleton_iff] at hxmem
  exact x.property hxmem

private def restrictSingletonPartition {G : SimpleGraph V} {v : V}
    (P : G.Partition) (hv : ({v} : Set V) ∈ P.parts) : (G.induce ({v}ᶜ : Set V)).Partition where
  parts := (fun s : Set V ↦ (Subtype.val ⁻¹' s : Set ({v}ᶜ : Set V))) '' (P.parts \ {{v}})
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨s, ⟨hs, hsne⟩, hemp⟩ := h0
      dsimp only at hemp
      obtain ⟨y, hy⟩ := part_nonempty_ops hs
      by_cases hyv : y = v
      · have hp : P.partOfVertex v = ({v} : Set V) := Partition.partOfVertex_eq_of_mem hv rfl
        have hs' : s = ({v} : Set V) :=
          (Partition.partOfVertex_eq_of_mem hs (hyv ▸ hy)).symm.trans hp
        exact hsne hs'
      · have hmem : (⟨y, hyv⟩ : ({v}ᶜ : Set V)) ∈ Subtype.val ⁻¹' s := hy
        rw [hemp] at hmem
        exact hmem
    · have hpv : P.partOfVertex x.val ≠ ({v} : Set V) := by
        intro h
        have hx := P.mem_partOfVertex x.val
        rw [h] at hx
        exact x.property hx
      refine ⟨(Subtype.val ⁻¹' P.partOfVertex x.val : Set ({v}ᶜ : Set V)),
        ⟨⟨P.partOfVertex x.val, ⟨P.partOfVertex_mem x.val, hpv⟩, rfl⟩,
          P.mem_partOfVertex x.val⟩, ?_⟩
      rintro _ ⟨⟨s, ⟨hs, _⟩, rfl⟩, hx⟩
      rw [Partition.partOfVertex_eq_of_mem hs hx]
  independent := by
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩ x hx y hy hne hadj
    exact P.independent s hs hx hy (Subtype.coe_ne_coe.mpr hne) hadj

private def extendSingletonPartition {G : SimpleGraph V} (v : V)
    (Q : (G.induce ({v}ᶜ : Set V)).Partition) : G.Partition where
  parts := insert ({v} : Set V) ((fun t : Set ({v}ᶜ : Set V) ↦ Subtype.val '' t) '' Q.parts)
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
    · rcases h0 with h | ⟨t, ht, hemp⟩
      · exact (Set.singleton_nonempty v).ne_empty h.symm
      · exact ((part_nonempty_ops ht).image Subtype.val).ne_empty hemp
    · by_cases hxv : x = v
      · refine ⟨{v}, ⟨Or.inl rfl, hxv⟩, ?_⟩
        rintro s ⟨rfl | ⟨t, _, rfl⟩, hx⟩
        · rfl
        · obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
          exact False.elim (hy hxv)
      · let x' : ({v}ᶜ : Set V) := ⟨x, hxv⟩
        refine ⟨Subtype.val '' Q.partOfVertex x',
          ⟨Or.inr ⟨Q.partOfVertex x', Q.partOfVertex_mem x', rfl⟩,
            ⟨x', Q.mem_partOfVertex x', rfl⟩⟩, ?_⟩
        rintro s ⟨rfl | ⟨t, ht, rfl⟩, hx⟩
        · exact False.elim (hxv hx)
        · obtain ⟨y, hy, hyx⟩ := hx
          have hy' : x' = y := Subtype.ext hyx.symm
          rw [Partition.partOfVertex_eq_of_mem ht (hy' ▸ hy)]
  independent := by
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · simp [IsAntichain]
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
      exact Q.independent t ht hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadj

private lemma mem_parts_restrictSingletonPartition {G : SimpleGraph V} {v : V}
    {P : G.Partition} (hv : ({v} : Set V) ∈ P.parts) (t : Set ({v}ᶜ : Set V)) :
    t ∈ (restrictSingletonPartition P hv).parts ↔
      Subtype.val '' t ∈ P.parts ∧ Subtype.val '' t ≠ ({v} : Set V) := by
  refine ⟨?_, fun h ↦ ⟨Subtype.val '' t, h, preimage_image_coe⟩⟩
  rintro ⟨s, ⟨hs, hsne⟩, rfl⟩
  have hvs : v ∉ s := fun hvm ↦ by
    have hp : P.partOfVertex v = ({v} : Set V) := Partition.partOfVertex_eq_of_mem hv rfl
    exact hsne ((Partition.partOfVertex_eq_of_mem hs hvm).symm.trans hp)
  have heq : Subtype.val '' (Subtype.val ⁻¹' s : Set ({v}ᶜ : Set V)) = s := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
    have hxv : x ≠ v := fun h ↦ hvs (h ▸ hx)
    exact ⟨⟨x, hxv⟩, hx, rfl⟩
  rw [heq]
  exact ⟨hs, hsne⟩

private def restrictNonSingletonPartition {G : SimpleGraph V} {v : V}
    (P : G.Partition) (hnv : ({v} : Set V) ∉ P.parts) : (G.induce ({v}ᶜ : Set V)).Partition where
  parts := (fun s : Set V ↦ (Subtype.val ⁻¹' s : Set ({v}ᶜ : Set V))) '' P.parts
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨s, hs, hemp⟩ := h0
      dsimp only at hemp
      have hsne : s ≠ ({v} : Set V) := fun h ↦ hnv (h ▸ hs)
      obtain ⟨y, hy⟩ := part_nonempty_ops hs
      by_cases hyv : y = v
      · obtain ⟨z, hz⟩ : ∃ z ∈ s, z ≠ v := by
          by_contra! hall
          apply hsne
          ext a
          exact ⟨fun ha ↦ hall a ha, fun ha ↦ (Set.mem_singleton_iff.1 ha ▸ hyv ▸ hy)⟩
        have hmem : (⟨z, hz.2⟩ : ({v}ᶜ : Set V)) ∈ Subtype.val ⁻¹' s := hz.1
        rw [hemp] at hmem
        exact hmem
      · have hmem : (⟨y, hyv⟩ : ({v}ᶜ : Set V)) ∈ Subtype.val ⁻¹' s := hy
        rw [hemp] at hmem
        exact hmem
    · refine ⟨(Subtype.val ⁻¹' P.partOfVertex x.val : Set ({v}ᶜ : Set V)),
        ⟨⟨P.partOfVertex x.val, P.partOfVertex_mem x.val, rfl⟩,
          P.mem_partOfVertex x.val⟩, ?_⟩
      rintro _ ⟨⟨s, hs, rfl⟩, hx⟩
      rw [Partition.partOfVertex_eq_of_mem hs hx]
  independent := by
    rintro _ ⟨s, hs, rfl⟩ x hx y hy hne hadj
    exact P.independent s hs hx hy (Subtype.coe_ne_coe.mpr hne) hadj

private noncomputable def extendNonSingletonPartition {G : SimpleGraph V} {v : V}
    (Q : (G.induce ({v}ᶜ : Set V)).Partition) (t₀ : Q.parts)
    (hdisj : ¬ (t₀.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty) : G.Partition where
  parts :=
    (fun t : Set ({v}ᶜ : Set V) ↦
      @ite (Set V) (t = t₀.val) (Classical.propDecidable _)
        (insert v (Subtype.val '' t)) (Subtype.val '' t)) '' Q.parts
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨t, ht, hemp⟩ := h0
      by_cases htt : t = t₀.val
      · simp only [htt, ↓reduceIte] at hemp
        have hmem : v ∈ insert v (Subtype.val '' t₀.val) := Set.mem_insert v _
        rw [hemp] at hmem
        exact hmem
      · simp only [htt, ↓reduceIte] at hemp
        exact ((part_nonempty_ops ht).image Subtype.val).ne_empty hemp
    · by_cases hxv : x = v
      · refine ⟨insert v (Subtype.val '' t₀.val),
          ⟨⟨t₀.val, t₀.property, by simp only [↓reduceIte]⟩,
            by rw [hxv]; exact Set.mem_insert v _⟩, ?_⟩
        rintro s ⟨⟨t, _, rfl⟩, hx⟩
        by_cases htt : t = t₀.val
        · simp only [htt, ↓reduceIte]
        · simp only [htt, ↓reduceIte] at hx
          obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
          exact False.elim (hy hxv)
      · let x' : ({v}ᶜ : Set V) := ⟨x, hxv⟩
        let tx := Q.partOfVertex x'
        let sx := @ite (Set V) (tx = t₀.val) (Classical.propDecidable _)
          (insert v (Subtype.val '' tx)) (Subtype.val '' tx)
        have hxmem : x ∈ sx := by
          dsimp only [sx]
          split_ifs
          · exact Or.inr ⟨x', Q.mem_partOfVertex x', rfl⟩
          · exact ⟨x', Q.mem_partOfVertex x', rfl⟩
        refine ⟨sx, ⟨⟨tx, Q.partOfVertex_mem x', rfl⟩, hxmem⟩, ?_⟩
        rintro s ⟨⟨t, ht, rfl⟩, hx⟩
        have hxpre : x' ∈ t := by
          by_cases htt : t = t₀.val
          · simp only [htt, ↓reduceIte] at hx
            rcases hx with rfl | ⟨y, hy, hyx⟩
            · exact False.elim (hxv rfl)
            · have hy' : y ∈ t := htt ▸ hy
              exact (Subtype.ext hyx : y = x') ▸ hy'
          · simp only [htt, ↓reduceIte] at hx
            obtain ⟨y, hy, hyx⟩ := hx
            exact (Subtype.ext hyx : y = x') ▸ hy
        have hteq : t = tx := (Partition.partOfVertex_eq_of_mem ht hxpre).symm
        dsimp only [sx]
        rw [hteq]
  independent := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases htt : t = t₀.val
    · subst htt
      simp only [↓reduceIte]
      intro x hx y hy hne hadj
      rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
      · exact hne rfl
      · exact hdisj ⟨y', hy', hadj⟩
      · exact hdisj ⟨x', hx', hadj.symm⟩
      · exact Q.independent t₀.val ht hx' hy' (fun h ↦ hne (congrArg Subtype.val h)) hadj
    · simp only [htt, ↓reduceIte]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
      exact Q.independent t ht hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadj

private lemma singleton_notMem_extendNonSingleton {G : SimpleGraph V} {v : V}
    (Q : (G.induce ({v}ᶜ : Set V)).Partition) (t₀ : Q.parts)
    (hdisj : ¬ (t₀.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty) :
    ({v} : Set V) ∉ (extendNonSingletonPartition Q t₀ hdisj).parts := by
  rintro ⟨t, ht, heq⟩
  dsimp only at heq
  by_cases htt : t = t₀.val
  · subst htt
    simp only [↓reduceIte] at heq
    exact insert_ne_singleton_of_nonempty (part_nonempty_ops ht) heq
  · simp only [htt, ↓reduceIte] at heq
    exact singleton_notMem_image_coe heq

private lemma partOfVertex_extendNonSingleton {G : SimpleGraph V} {v : V}
    (Q : (G.induce ({v}ᶜ : Set V)).Partition) (t₀ : Q.parts)
    (hdisj : ¬ (t₀.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty) :
    (extendNonSingletonPartition Q t₀ hdisj).partOfVertex v =
      insert v (Subtype.val '' t₀.val) := by
  refine Partition.partOfVertex_eq_of_mem ?_ (Set.mem_insert v _)
  exact ⟨t₀.val, t₀.property, by simp only [↓reduceIte]⟩

private lemma card_restrictSingletonPartition {G : SimpleGraph V} [Finite V] {v : V}
    (P : G.Partition) (hv : ({v} : Set V) ∈ P.parts) :
    Nat.card (restrictSingletonPartition P hv).parts + 1 = Nat.card P.parts := by
  classical
  have : Fintype P.parts := (Set.toFinite P.parts).fintype
  have : Fintype (restrictSingletonPartition P hv).parts := (Set.toFinite _).fintype
  let f : Option (restrictSingletonPartition P hv).parts → P.parts :=
    fun o ↦ match o with
      | none => ⟨{v}, hv⟩
      | some t =>
        ⟨Subtype.val '' t.val,
          ((mem_parts_restrictSingletonPartition hv t.val).1 t.property).1⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun s ↦ ?_⟩
    · rintro (_ | t₁) (_ | t₂) h
      · rfl
      · exact False.elim (singleton_notMem_image_coe (Subtype.mk.inj h).symm)
      · exact False.elim (singleton_notMem_image_coe (Subtype.mk.inj h))
      · exact congrArg some (Subtype.ext (Set.image_injective.2 Subtype.val_injective
          (Subtype.mk.inj h)))
    · by_cases hs : s.val = ({v} : Set V)
      · exact ⟨none, Subtype.ext hs.symm⟩
      · refine ⟨some ⟨Subtype.val ⁻¹' s.val, ⟨s.val, ⟨s.property, hs⟩, rfl⟩⟩, Subtype.ext ?_⟩
        have hvs : v ∉ s.val := fun hvm ↦
          hs ((Partition.partOfVertex_eq_of_mem s.property hvm).symm.trans
            (Partition.partOfVertex_eq_of_mem hv rfl))
        ext x
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
        have hxv : x ≠ v := fun h ↦ hvs (h ▸ hx)
        exact ⟨⟨x, hxv⟩, hx, rfl⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option]
  exact Fintype.card_of_bijective hbij

private lemma card_extendSingletonPartition {G : SimpleGraph V} [Finite V] (v : V)
    (Q : (G.induce ({v}ᶜ : Set V)).Partition) :
    Nat.card (extendSingletonPartition v Q).parts = Nat.card Q.parts + 1 := by
  classical
  have hv : ({v} : Set V) ∈ (extendSingletonPartition v Q).parts := Or.inl rfl
  have heq : restrictSingletonPartition (extendSingletonPartition v Q) hv = Q := by
    apply Partition.ext
    ext t
    rw [mem_parts_restrictSingletonPartition]
    refine ⟨?_, fun ht ↦ ⟨Or.inr ⟨t, ht, rfl⟩, singleton_notMem_image_coe⟩⟩
    rintro ⟨h' | ⟨t', ht', heq'⟩, hne⟩
    · exact False.elim (hne h')
    · rwa [← Set.image_injective.2 Subtype.val_injective heq']
  have hc := card_restrictSingletonPartition (extendSingletonPartition v Q) hv
  rwa [heq, eq_comm] at hc

private lemma card_intersect_restrictSingletonPartition {G : SimpleGraph V} {v : V}
    (P : G.Partition) (hv : ({v} : Set V) ∈ P.parts) :
    Nat.card {t : (restrictSingletonPartition P hv).parts //
        (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} =
      Nat.card {s : P.parts // (s.val ∩ G.neighborSet v).Nonempty} := by
  refine Nat.card_congr
    ⟨fun t ↦ ⟨⟨Subtype.val '' t.val.val,
        ((mem_parts_restrictSingletonPartition hv t.val.val).1 t.val.property).1⟩, by
        obtain ⟨x, hx1, hx2⟩ := t.property
        exact ⟨x.val, ⟨x, hx1, rfl⟩, hx2⟩⟩,
     fun s ↦ ⟨⟨Subtype.val ⁻¹' s.val.val, by
        have hsne : s.val.val ≠ ({v} : Set V) := by
          intro h
          obtain ⟨x, hx1, hx2⟩ := s.property
          rw [h, Set.mem_singleton_iff] at hx1
          exact G.loopless.irrefl v (hx1 ▸ hx2)
        exact ⟨s.val.val, ⟨s.val.property, hsne⟩, rfl⟩⟩, by
        obtain ⟨x, hx1, hx2⟩ := s.property
        exact ⟨⟨x, (G.ne_of_adj hx2).symm⟩, hx1, hx2⟩⟩,
     fun t ↦ Subtype.ext (Subtype.ext preimage_image_coe),
     fun s ↦ Subtype.ext (Subtype.ext (by
        obtain ⟨x, _, hx2⟩ := s.property
        have hne : s.val.val ≠ ({v} : Set V) := fun h ↦
          G.loopless.irrefl v ((Set.mem_singleton_iff.1 (h ▸ ‹x ∈ s.val.val›)) ▸ hx2)
        have hvs : v ∉ s.val.val := fun hvm ↦
          hne ((Partition.partOfVertex_eq_of_mem s.val.property hvm).symm.trans
            (Partition.partOfVertex_eq_of_mem hv rfl))
        ext y
        refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ?_⟩
        have hyv : y ≠ v := fun h ↦ hvs (h ▸ hy)
        exact ⟨⟨y, hyv⟩, hy, rfl⟩))⟩

private lemma card_intersect_extendSingletonPartition {G : SimpleGraph V} (v : V)
    (Q : (G.induce ({v}ᶜ : Set V)).Partition) :
    Nat.card {s : (extendSingletonPartition v Q).parts // (s.val ∩ G.neighborSet v).Nonempty} =
      Nat.card {t : Q.parts // (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} := by
  classical
  have hv : ({v} : Set V) ∈ (extendSingletonPartition v Q).parts := Or.inl rfl
  have heq : restrictSingletonPartition (extendSingletonPartition v Q) hv = Q := by
    apply Partition.ext
    ext t
    rw [mem_parts_restrictSingletonPartition]
    refine ⟨?_, fun ht ↦ ⟨Or.inr ⟨t, ht, rfl⟩, singleton_notMem_image_coe⟩⟩
    rintro ⟨h' | ⟨t', ht', heq'⟩, hne⟩
    · exact False.elim (hne h')
    · rwa [← Set.image_injective.2 Subtype.val_injective heq']
  have hc := card_intersect_restrictSingletonPartition (extendSingletonPartition v Q) hv
  rw [heq] at hc
  exact hc.symm

private lemma card_restrictNonSingletonPartition {G : SimpleGraph V} {v : V}
    (P : G.Partition) (hnv : ({v} : Set V) ∉ P.parts) :
    Nat.card (restrictNonSingletonPartition P hnv).parts = Nat.card P.parts := by
  refine Nat.card_congr
    ⟨fun t ↦ ⟨t.property.choose, t.property.choose_spec.1⟩,
     fun s ↦ ⟨Subtype.val ⁻¹' s.val, ⟨s.val, s.property, rfl⟩⟩,
     fun t ↦ Subtype.ext t.property.choose_spec.2,
     fun s ↦ Subtype.ext ?_⟩
  dsimp only
  have hspec : ∃ u ∈ P.parts,
      (Subtype.val ⁻¹' u : Set ({v}ᶜ : Set V)) = Subtype.val ⁻¹' s.val := ⟨s.val, s.property, rfl⟩
  let u := hspec.choose
  have hu : u ∈ P.parts := hspec.choose_spec.1
  have heq : (Subtype.val ⁻¹' u : Set ({v}ᶜ : Set V)) = Subtype.val ⁻¹' s.val :=
    hspec.choose_spec.2
  have hne : u ≠ ({v} : Set V) := fun h ↦ hnv (h ▸ hu)
  obtain ⟨y, hy⟩ := part_nonempty_ops hu
  obtain ⟨z, hzu, hzv⟩ : ∃ z ∈ u, z ≠ v := by
    by_cases hyv : y = v
    · by_contra! hall
      apply hne
      ext a
      exact ⟨fun ha ↦ hall a ha, fun ha ↦ (Set.mem_singleton_iff.1 ha ▸ hyv ▸ hy)⟩
    · exact ⟨y, hy, hyv⟩
  have hzs : z ∈ s.val :=
    show (⟨z, hzv⟩ : ({v}ᶜ : Set V)) ∈ Subtype.val ⁻¹' s.val from heq ▸ hzu
  by_contra hne_u
  exact Set.disjoint_left.1 (P.isPartition.pairwiseDisjoint hu s.property hne_u) hzu hzs

private lemma card_intersect_restrictNonSingletonPartition {G : SimpleGraph V} {v : V}
    (P : G.Partition) (hnv : ({v} : Set V) ∉ P.parts) :
    Nat.card {t : (restrictNonSingletonPartition P hnv).parts //
        (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} =
      Nat.card {s : P.parts // (s.val ∩ G.neighborSet v).Nonempty} := by
  refine Nat.card_congr
    ⟨fun t ↦ ⟨⟨t.val.property.choose, t.val.property.choose_spec.1⟩, by
        obtain ⟨x, hx1, hx2⟩ := t.property
        have hx1' : x.val ∈ t.val.property.choose :=
          (Set.ext_iff.1 t.val.property.choose_spec.2 x).2 hx1
        exact ⟨x.val, hx1', hx2⟩⟩,
     fun s ↦ ⟨⟨Subtype.val ⁻¹' s.val.val, ⟨s.val.val, s.val.property, rfl⟩⟩, by
        obtain ⟨x, hx1, hx2⟩ := s.property
        exact ⟨⟨x, (G.ne_of_adj hx2).symm⟩, hx1, hx2⟩⟩,
     fun t ↦ Subtype.ext (Subtype.ext t.val.property.choose_spec.2),
     fun s ↦ Subtype.ext (Subtype.ext (by
        dsimp only
        obtain ⟨x, hx1, hx2⟩ := s.property
        have hxv : x ≠ v := (G.ne_of_adj hx2).symm
        have hspec : ∃ u ∈ P.parts,
            (Subtype.val ⁻¹' u : Set ({v}ᶜ : Set V)) = Subtype.val ⁻¹' s.val.val :=
          ⟨s.val.val, s.val.property, rfl⟩
        have hxu : x ∈ hspec.choose := by
          change (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ Subtype.val ⁻¹' hspec.choose
          rw [hspec.choose_spec.2]
          exact hx1
        by_contra hne
        exact Set.disjoint_left.1
          (P.isPartition.pairwiseDisjoint hspec.choose_spec.1 s.val.property hne) hxu hx1))⟩

private lemma partOfVertex_compl_disjoint_neighborSet {G : SimpleGraph V} {v : V}
    (P : G.Partition) (_ : ({v} : Set V) ∉ P.parts) :
    ¬ ((Subtype.val ⁻¹' P.partOfVertex v : Set ({v}ᶜ : Set V)) ∩
        (Subtype.val ⁻¹' G.neighborSet v)).Nonempty := by
  rintro ⟨x, hx1, hx2⟩
  exact P.independent _ (P.partOfVertex_mem v) (P.mem_partOfVertex v) hx1
    (fun h ↦ x.property h.symm) hx2

private lemma extendNonSingleton_left_inv {G : SimpleGraph V} {v : V}
    (P : G.Partition) (hnv : ({v} : Set V) ∉ P.parts) :
    extendNonSingletonPartition (restrictNonSingletonPartition P hnv)
      ⟨Subtype.val ⁻¹' P.partOfVertex v, ⟨P.partOfVertex v, P.partOfVertex_mem v, rfl⟩⟩
      (partOfVertex_compl_disjoint_neighborSet P hnv) = P := by
  have hpv_eq :
      insert v (Subtype.val '' (Subtype.val ⁻¹' P.partOfVertex v : Set ({v}ᶜ : Set V))) =
        P.partOfVertex v := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (hxv | ⟨y, hy, rfl⟩)
      · rw [hxv]
        exact P.mem_partOfVertex v
      · exact hy
    · by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨⟨x, hxv⟩, hx, rfl⟩
  apply Partition.ext
  ext b
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    dsimp only
    by_cases hpre : (Subtype.val ⁻¹' s : Set ({v}ᶜ : Set V)) = Subtype.val ⁻¹' P.partOfVertex v
    · simp only [hpre, ↓reduceIte]
      rw [hpv_eq]
      exact P.partOfVertex_mem v
    · simp only [hpre, ↓reduceIte]
      have hsne : s ≠ P.partOfVertex v := fun h ↦ hpre (h ▸ rfl)
      have hvs : v ∉ s := fun hvm ↦ hsne (Partition.partOfVertex_eq_of_mem hs hvm).symm
      have heq : Subtype.val '' (Subtype.val ⁻¹' s : Set ({v}ᶜ : Set V)) = s := by
        ext x
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
        exact ⟨⟨x, fun h ↦ hvs (h ▸ hx)⟩, hx, rfl⟩
      rwa [heq]
  · intro hb
    refine ⟨(Subtype.val ⁻¹' b : Set ({v}ᶜ : Set V)), ⟨b, hb, rfl⟩, ?_⟩
    dsimp only
    by_cases hbpv : b = P.partOfVertex v
    · simp only [hbpv, ↓reduceIte]
      exact hpv_eq
    · have hpre : (Subtype.val ⁻¹' b : Set ({v}ᶜ : Set V)) ≠ Subtype.val ⁻¹' P.partOfVertex v := by
        intro hpre
        obtain ⟨y, hy⟩ := part_nonempty_ops hb
        by_cases hyv : y = v
        · exact hbpv (Partition.partOfVertex_eq_of_mem hb (hyv ▸ hy)).symm
        · have hy' : (⟨y, hyv⟩ : ({v}ᶜ : Set V)) ∈ Subtype.val ⁻¹' P.partOfVertex v := hpre ▸ hy
          exact hbpv ((Partition.partOfVertex_eq_of_mem hb hy).symm.trans
            (Partition.partOfVertex_eq_of_mem (P.partOfVertex_mem v) hy'))
      simp only [hpre, ↓reduceIte]
      have hvb : v ∉ b := fun hvm ↦ hbpv (Partition.partOfVertex_eq_of_mem hb hvm).symm
      ext x
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
      exact ⟨⟨x, fun h ↦ hvb (h ▸ hx)⟩, hx, rfl⟩

private lemma restrictNonSingleton_right_inv {G : SimpleGraph V} {v : V}
    (Q : (G.induce ({v}ᶜ : Set V)).Partition) (t₀ : Q.parts)
    (hdisj : ¬ (t₀.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty) :
    restrictNonSingletonPartition (extendNonSingletonPartition Q t₀ hdisj)
      (singleton_notMem_extendNonSingleton Q t₀ hdisj) = Q := by
  apply Partition.ext
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
    dsimp only
    split_ifs
    · rwa [preimage_insert_coe]
    · rwa [preimage_image_coe]
  · refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    dsimp only
    split_ifs
    · exact preimage_insert_coe
    · exact preimage_image_coe

private def restrictSingletonIntersectEquiv {G : SimpleGraph V} [Finite V] {v : V}
    (i k : ℕ) :
    {P : {P : G.Partition // Nat.card P.parts = k + 1 ∧
        Nat.card {s : P.parts // (s.val ∩ G.neighborSet v).Nonempty} = i} //
        ({v} : Set V) ∈ P.val.parts} ≃
      {Q : (G.induce ({v}ᶜ : Set V)).Partition // Nat.card Q.parts = k ∧
        Nat.card {t : Q.parts // (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} = i} where
  toFun P :=
    ⟨restrictSingletonPartition P.val.val P.property,
      by
        have h1 := card_restrictSingletonPartition P.val.val P.property
        have h2 := P.val.property.1
        omega,
      (card_intersect_restrictSingletonPartition P.val.val P.property).trans P.val.property.2⟩
  invFun Q :=
    ⟨⟨extendSingletonPartition v Q.val,
        (card_extendSingletonPartition v Q.val).trans (congrArg (· + 1) Q.property.1),
        (card_intersect_extendSingletonPartition v Q.val).trans Q.property.2⟩, Or.inl rfl⟩
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext; apply Partition.ext
    ext s
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro (rfl | ⟨_, ⟨s', ⟨hs', hsne⟩, rfl⟩, rfl⟩)
      · exact P.property
      · have hvs' : v ∉ s' := fun hvm ↦
          hsne ((Partition.partOfVertex_eq_of_mem hs' hvm).symm.trans
            (Partition.partOfVertex_eq_of_mem P.property rfl))
        have heq : Subtype.val '' (Subtype.val ⁻¹' s' : Set ({v}ᶜ : Set V)) = s' := by
          ext x
          refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
          exact ⟨⟨x, fun h ↦ hvs' (h ▸ hx)⟩, hx, rfl⟩
        dsimp only
        rwa [heq]
    · by_cases hsv : s = ({v} : Set V)
      · exact Or.inl hsv
      · refine Or.inr ⟨(Subtype.val ⁻¹' s : Set ({v}ᶜ : Set V)), ⟨s, ⟨hs, hsv⟩, rfl⟩, ?_⟩
        have hvs : v ∉ s := fun hvm ↦
          hsv ((Partition.partOfVertex_eq_of_mem hs hvm).symm.trans
            (Partition.partOfVertex_eq_of_mem P.property rfl))
        ext x
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
        exact ⟨⟨x, fun h ↦ hvs (h ▸ hx)⟩, hx, rfl⟩
  right_inv Q := by
    apply Subtype.ext; apply Partition.ext
    ext t
    rw [mem_parts_restrictSingletonPartition]
    refine ⟨?_, fun ht ↦ ⟨Or.inr ⟨t, ht, rfl⟩, singleton_notMem_image_coe⟩⟩
    rintro ⟨h' | ⟨t', ht', heq⟩, hne⟩
    · exact False.elim (hne h')
    · rwa [← Set.image_injective.2 Subtype.val_injective heq]

private lemma heq_nonemptyCompl_of_partition_eq {G : SimpleGraph V} {v : V}
    {Q₁ Q₂ : (G.induce ({v}ᶜ : Set V)).Partition} (hQ : Q₁ = Q₂)
    {a : {t : Q₁.parts // ¬ (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty}}
    {b : {t : Q₂.parts // ¬ (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty}}
    (hab : a.val.val = b.val.val) : HEq a b := by
  subst hQ
  exact heq_of_eq (Subtype.ext (Subtype.ext hab))

private noncomputable def restrictNonSingletonEquiv {G : SimpleGraph V} {v : V}
    (i k : ℕ) :
    {P : {P : G.Partition // Nat.card P.parts = k + 1 ∧
        Nat.card {s : P.parts // (s.val ∩ G.neighborSet v).Nonempty} = i} //
        ({v} : Set V) ∉ P.val.parts} ≃
      Σ Q : {Q : (G.induce ({v}ᶜ : Set V)).Partition // Nat.card Q.parts = k + 1 ∧
          Nat.card {t : Q.parts // (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} = i},
        {t : Q.val.parts // ¬ (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} where
  toFun P :=
    ⟨⟨restrictNonSingletonPartition P.val.val P.property,
        (card_restrictNonSingletonPartition P.val.val P.property).trans P.val.property.1,
        (card_intersect_restrictNonSingletonPartition P.val.val P.property).trans
          P.val.property.2⟩,
      ⟨⟨Subtype.val ⁻¹' P.val.val.partOfVertex v,
          ⟨P.val.val.partOfVertex v, P.val.val.partOfVertex_mem v, rfl⟩⟩,
        partOfVertex_compl_disjoint_neighborSet P.val.val P.property⟩⟩
  invFun Qt :=
    let Q := Qt.fst.val
    let t₀ := Qt.snd.val
    let hdisj := Qt.snd.property
    let P := extendNonSingletonPartition Q t₀ hdisj
    have hnv : ({v} : Set V) ∉ P.parts := singleton_notMem_extendNonSingleton Q t₀ hdisj
    have hrest : restrictNonSingletonPartition P hnv = Q :=
      restrictNonSingleton_right_inv Q t₀ hdisj
    ⟨⟨P,
      by
        have hc := card_restrictNonSingletonPartition P hnv
        rw [hrest] at hc
        exact hc.symm.trans Qt.fst.property.1,
      by
        have hi := card_intersect_restrictNonSingletonPartition P hnv
        rw [hrest] at hi
        exact hi.symm.trans Qt.fst.property.2⟩,
      hnv⟩
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext
    exact extendNonSingleton_left_inv P.val.val P.property
  right_inv Qt := by
    rcases Qt with ⟨⟨Q, hQk, hQi⟩, ⟨t₀, ht₀⟩⟩
    have hnv := singleton_notMem_extendNonSingleton Q t₀ ht₀
    have hrest : restrictNonSingletonPartition (extendNonSingletonPartition Q t₀ ht₀) hnv = Q :=
      restrictNonSingleton_right_inv Q t₀ ht₀
    apply Sigma.ext
    · exact Subtype.ext hrest
    · exact heq_nonemptyCompl_of_partition_eq hrest (by
        dsimp only
        rw [partOfVertex_extendNonSingleton Q t₀ ht₀, preimage_insert_coe])

/-- Single-vertex addition recurrence for neighbor-filtered graphical Stirling numbers:
$S_{N(v), i}(G, k + 1) = S_{N(v), i}(G - v, k) + (k + 1 - i)\,S_{N(v), i}(G - v, k + 1)$. -/
theorem colorPartitionSubsetCount_neighborSet_add_one [Finite V] (i k : ℕ) :
    G.colorPartitionSubsetCount (G.neighborSet v) i (k + 1) =
      (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
          (Subtype.val ⁻¹' G.neighborSet v) i k +
        (k + 1 - i) *
          (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
            (Subtype.val ⁻¹' G.neighborSet v) i (k + 1) := by
  classical
  let T := {P : G.Partition // Nat.card P.parts = k + 1 ∧
    Nat.card {s : P.parts // (s.val ∩ G.neighborSet v).Nonempty} = i}
  let A := {P : T // ({v} : Set V) ∈ P.val.parts}
  let B := {P : T // ({v} : Set V) ∉ P.val.parts}
  have hsplit : T ≃ A ⊕ B :=
    { toFun := fun P ↦
        if h : ({v} : Set V) ∈ P.val.parts then Sum.inl ⟨P, h⟩ else Sum.inr ⟨P, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun P ↦ by by_cases h : ({v} : Set V) ∈ P.val.parts <;> simp [h]
      right_inv := by
        rintro (⟨P, h⟩ | ⟨P, h⟩) <;> simp [h] }
  let eA := restrictSingletonIntersectEquiv (G := G) (v := v) i k
  let eB := restrictNonSingletonEquiv (G := G) (v := v) i k
  have : Fintype T := Fintype.ofFinite T
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have : Fintype {Q : (G.induce ({v}ᶜ : Set V)).Partition // Nat.card Q.parts = k ∧
      Nat.card {t : Q.parts // (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} = i} :=
    Fintype.ofFinite _
  have hAcard : Fintype.card A =
      (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
        (Subtype.val ⁻¹' G.neighborSet v) i k := by
    rw [Fintype.card_congr eA, colorPartitionSubsetCount_def, Nat.card_eq_fintype_card]
  have hBcard : Fintype.card B =
      (k + 1 - i) * (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
        (Subtype.val ⁻¹' G.neighborSet v) i (k + 1) := by
    let QType := {Q : (G.induce ({v}ᶜ : Set V)).Partition // Nat.card Q.parts = k + 1 ∧
      Nat.card {t : Q.parts // (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} = i}
    have : Fintype QType := Fintype.ofFinite QType
    have : ∀ Q : QType, Fintype
        {t : Q.val.parts // ¬ (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} :=
      fun _ ↦ Fintype.ofFinite _
    rw [Fintype.card_congr eB, Fintype.card_sigma]
    have hconst : ∀ Q : QType,
        Fintype.card {t : Q.val.parts // ¬ (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} =
          k + 1 - i := fun Q ↦ by
      have : Fintype Q.val.parts := (Set.toFinite Q.val.parts).fintype
      have : Fintype {t : Q.val.parts // (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty} :=
        Fintype.ofFinite _
      have hcomp := Fintype.card_subtype_compl
        (fun t : Q.val.parts ↦ (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty)
      rw [← Nat.card_eq_fintype_card (α := Q.val.parts), Q.property.1,
        ← Nat.card_eq_fintype_card
          (α := {t : Q.val.parts // (t.val ∩ (Subtype.val ⁻¹' G.neighborSet v)).Nonempty}),
        Q.property.2] at hcomp
      exact hcomp
    rw [Finset.sum_congr rfl (fun Q _ ↦ hconst Q), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, mul_comm, colorPartitionSubsetCount_def, Nat.card_eq_fintype_card]
  rw [colorPartitionSubsetCount_def, Nat.card_congr hsplit, Nat.card_eq_fintype_card,
    Fintype.card_sum, hAcard, hBcard]

private lemma card_compl_singleton_add_one [Finite V] (v : V) :
    Nat.card ({v}ᶜ : Set V) + 1 = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype ({v}ᶜ : Set V) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set ({v} : Set V)]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have h1 : Fintype.card ({v} : Set V) = 1 := by
    let : Unique ({v} : Set V) := ⟨⟨⟨v, rfl⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
    exact Fintype.card_unique
  rw [h1]
  omega

/-- Single-vertex addition formula for the graphical Bell number:
$\mathcal{B}(G) = \mathcal{B}(G - v) +
\sum_{k=0}^{|V|-1}\sum_{i=0}^{|N(v)|} (k - i)\,S_{N(v), i}(G - v, k)$. -/
theorem graphicalBell_eq_induce_compl_add_sum [Finite V] :
    G.graphicalBell =
      (G.induce ({v}ᶜ : Set V)).graphicalBell +
        ∑ k ∈ Finset.range (Nat.card V),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k - i) *
              (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
                (Subtype.val ⁻¹' G.neighborSet v) i k := by
  have : Nonempty V := ⟨v⟩
  let Gv := G.induce ({v}ᶜ : Set V)
  let Nv : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' G.neighborSet v
  let n := Nat.card V
  let d := Nat.card (G.neighborSet v)
  have hn_compl : Nat.card ({v}ᶜ : Set V) + 1 = n := card_compl_singleton_add_one v
  have hd_nv : Nat.card Nv = d := card_preimage_neighborSet G v
  have h1 : G.graphicalBell = ∑ k ∈ Finset.range n, G.colorPartitionCount (k + 1) := by
    rw [graphicalBell_eq_sum_colorPartitionCount,
      Finset.sum_range_succ' (fun k ↦ G.colorPartitionCount k) n,
      colorPartitionCount_zero_of_nonempty, add_zero]
  have h2 : ∀ k ∈ Finset.range n,
      G.colorPartitionCount (k + 1) =
        ∑ i ∈ Finset.range (d + 1),
          (Gv.colorPartitionSubsetCount Nv i k +
            (k + 1 - i) * Gv.colorPartitionSubsetCount Nv i (k + 1)) := fun k _ ↦ by
    rw [colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := G.neighborSet v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact colorPartitionSubsetCount_neighborSet_add_one G v i k
  have h3 :
      ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1), Gv.colorPartitionSubsetCount Nv i k =
        Gv.graphicalBell := by
    rw [Gv.graphicalBell_eq_sum_colorPartitionCount, hn_compl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Gv.colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := Nv), hd_nv]
  have h4 : ∀ i ∈ Finset.range (d + 1),
      ∑ k ∈ Finset.range n, (k + 1 - i) * Gv.colorPartitionSubsetCount Nv i (k + 1) =
        ∑ k ∈ Finset.range n, (k - i) * Gv.colorPartitionSubsetCount Nv i k := fun i hi ↦ by
    have htop : Gv.colorPartitionSubsetCount Nv i n = 0 := by
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hzero : Gv.colorPartitionCount n = 0 :=
        Gv.colorPartitionCount_eq_zero_of_lt (by omega)
      have hsum : ∑ j ∈ Finset.range (d + 1), Gv.colorPartitionSubsetCount Nv j n = 0 := by
        rw [← hd_nv, ← Gv.colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := Nv)]
        exact hzero
      exact Nat.eq_zero_of_le_zero
        (hsum ▸ Finset.single_le_sum (f := fun j ↦ Gv.colorPartitionSubsetCount Nv j n)
          (fun _ _ ↦ Nat.zero_le _) hi)
    have hshift :
        ∑ k ∈ Finset.range n, (k + 1 - i) * Gv.colorPartitionSubsetCount Nv i (k + 1) =
          ∑ k ∈ Finset.range (n + 1), (k - i) * Gv.colorPartitionSubsetCount Nv i k := by
      rw [Finset.sum_range_succ' (fun k ↦ (k - i) * Gv.colorPartitionSubsetCount Nv i k) n,
        Nat.zero_sub, zero_mul, add_zero]
    rw [hshift, Finset.sum_range_succ, htop, mul_zero, add_zero]
  rw [h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, h3]
  congr 1
  rw [Finset.sum_comm (s := Finset.range n),
    Finset.sum_congr rfl h4, Finset.sum_comm (s := Finset.range (d + 1))]

/-- Single-vertex addition formula for the graphical $2$-Bell number:
$\mathcal{T}(G) = \mathcal{T}(G - v) +
\sum_{k=0}^{|V|-1}\sum_{i=0}^{|N(v)|} (k(k - i) + 1)\,S_{N(v), i}(G - v, k)$. -/
theorem graphicalTwoBell_eq_induce_compl_add_sum [Finite V] :
    G.graphicalTwoBell =
      (G.induce ({v}ᶜ : Set V)).graphicalTwoBell +
        ∑ k ∈ Finset.range (Nat.card V),
          ∑ i ∈ Finset.range (Nat.card (G.neighborSet v) + 1),
            (k * (k - i) + 1) *
              (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
                (Subtype.val ⁻¹' G.neighborSet v) i k := by
  let Gv := G.induce ({v}ᶜ : Set V)
  let Nv : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' G.neighborSet v
  let n := Nat.card V
  let d := Nat.card (G.neighborSet v)
  have hn_compl : Nat.card ({v}ᶜ : Set V) + 1 = n := card_compl_singleton_add_one v
  have hd_nv : Nat.card Nv = d := card_preimage_neighborSet G v
  have h1 : G.graphicalTwoBell = ∑ k ∈ Finset.range n, (k + 1) * G.colorPartitionCount (k + 1) := by
    rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount,
      Finset.sum_range_succ' (fun k ↦ k * G.colorPartitionCount k) n, zero_mul, add_zero]
  have h2 : ∀ k ∈ Finset.range n,
      (k + 1) * G.colorPartitionCount (k + 1) =
        ∑ i ∈ Finset.range (d + 1),
          (k * Gv.colorPartitionSubsetCount Nv i k +
            ((k + 1) * (k + 1 - i) * Gv.colorPartitionSubsetCount Nv i (k + 1) +
              Gv.colorPartitionSubsetCount Nv i k)) := fun k _ ↦ by
    rw [colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := G.neighborSet v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [colorPartitionSubsetCount_neighborSet_add_one G v i k]
    ring
  have h3 :
      ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (d + 1),
          k * Gv.colorPartitionSubsetCount Nv i k =
        Gv.graphicalTwoBell := by
    rw [Gv.graphicalTwoBell_eq_sum_mul_colorPartitionCount, hn_compl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Gv.colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := Nv), hd_nv, Finset.mul_sum]
  have h4 : ∀ i ∈ Finset.range (d + 1),
      ∑ k ∈ Finset.range n,
          (k + 1) * (k + 1 - i) * Gv.colorPartitionSubsetCount Nv i (k + 1) =
        ∑ k ∈ Finset.range n, k * (k - i) * Gv.colorPartitionSubsetCount Nv i k := fun i hi ↦ by
    have htop : Gv.colorPartitionSubsetCount Nv i n = 0 := by
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hzero : Gv.colorPartitionCount n = 0 :=
        Gv.colorPartitionCount_eq_zero_of_lt (by omega)
      have hsum : ∑ j ∈ Finset.range (d + 1), Gv.colorPartitionSubsetCount Nv j n = 0 := by
        rw [← hd_nv, ← Gv.colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := Nv)]
        exact hzero
      exact Nat.eq_zero_of_le_zero
        (hsum ▸ Finset.single_le_sum (f := fun j ↦ Gv.colorPartitionSubsetCount Nv j n)
          (fun _ _ ↦ Nat.zero_le _) hi)
    have hshift :
        ∑ k ∈ Finset.range n, (k + 1) * (k + 1 - i) * Gv.colorPartitionSubsetCount Nv i (k + 1) =
          ∑ k ∈ Finset.range (n + 1), k * (k - i) * Gv.colorPartitionSubsetCount Nv i k := by
      rw [Finset.sum_range_succ' (fun k ↦ k * (k - i) * Gv.colorPartitionSubsetCount Nv i k) n,
        zero_mul, zero_mul, add_zero]
    rw [hshift, Finset.sum_range_succ, htop, mul_zero, add_zero]
  rw [h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, h3]
  congr 1
  rw [Finset.sum_comm (s := Finset.range n),
    Finset.sum_congr rfl h4, Finset.sum_comm (s := Finset.range (d + 1)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end VertexAddition

section StrictMonotonicity

variable {V : Type*} (G : SimpleGraph V) (v : V)

private lemma colorable_induce_neighborSet_of_pos {G : SimpleGraph V} [Finite V] {v : V} {i k : ℕ}
    (hpos : 0 < (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
      (Subtype.val ⁻¹' G.neighborSet v) i k) :
    (G.induce (G.neighborSet v)).Colorable i := by
  classical
  let Gv := G.induce ({v}ᶜ : Set V)
  let Nv : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' G.neighborSet v
  rw [colorPartitionSubsetCount_def] at hpos
  obtain ⟨P, _, hcard⟩ := Nat.card_pos_iff.1 hpos |>.1
  let I := {s : P.parts // (s.val ∩ Nv).Nonempty}
  have : Finite P.parts := (Set.toFinite P.parts).to_subtype
  have : Finite I := Subtype.finite
  let eI : I ≃ Fin i := Finite.equivFinOfCardEq hcard
  refine ⟨Coloring.mk (fun u ↦
    eI ⟨⟨P.partOfVertex ⟨u.val, (G.ne_of_adj u.property).symm⟩, P.partOfVertex_mem _⟩,
      ⟨⟨u.val, (G.ne_of_adj u.property).symm⟩, P.mem_partOfVertex _, u.property⟩⟩) ?_⟩
  intro u w huw hsame
  have hpeq : P.partOfVertex ⟨u.val, (G.ne_of_adj u.property).symm⟩ =
      P.partOfVertex ⟨w.val, (G.ne_of_adj w.property).symm⟩ :=
    congrArg (fun x : I ↦ x.val.val) (eI.injective hsame)
  have hmem : (⟨u.val, (G.ne_of_adj u.property).symm⟩ : ({v}ᶜ : Set V)) ∈
      P.partOfVertex ⟨w.val, (G.ne_of_adj w.property).symm⟩ := hpeq ▸ P.mem_partOfVertex _
  exact P.independent _ (P.partOfVertex_mem _) hmem (P.mem_partOfVertex _)
    (fun h ↦ huw.ne (Subtype.ext (Subtype.mk.inj h))) huw

private lemma le_of_colorPartitionSubsetCount_pos [Finite V]
    (hchi : ((Nat.card (G.neighborSet v) - 3 : ℕ) : ℕ∞) ≤
      (G.induce (G.neighborSet v)).chromaticNumber)
    {i k : ℕ}
    (hpos : 0 < (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
      (Subtype.val ⁻¹' G.neighborSet v) i k) :
    i ≤ k ∧ Nat.card (G.neighborSet v) - 3 ≤ i ∧ i ≤ Nat.card (G.neighborSet v) := by
  let Gv := G.induce ({v}ᶜ : Set V)
  let Nv : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' G.neighborSet v
  have hik : i ≤ k := by
    by_contra! hlt
    rw [Gv.colorPartitionSubsetCount_eq_zero_of_lt hlt] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hid : i ≤ Nat.card (G.neighborSet v) := by
    rw [← card_preimage_neighborSet G v]
    by_contra! hlt
    rw [Gv.colorPartitionSubsetCount_eq_zero_of_card_lt hlt] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hcol := colorable_induce_neighborSet_of_pos hpos
  have hle : ((Nat.card (G.neighborSet v) - 3 : ℕ) : ℕ∞) ≤ (i : ℕ∞) :=
    hchi.trans hcol.chromaticNumber_le
  exact ⟨hik, Nat.cast_le.1 hle, hid⟩

private lemma selfColoring_subset_count_pos [Finite V] :
    0 < (G.induce ({v}ᶜ : Set V)).colorPartitionSubsetCount
      (Subtype.val ⁻¹' G.neighborSet v) (Nat.card (G.neighborSet v)) (Nat.card V - 1) := by
  classical
  let Gv := G.induce ({v}ᶜ : Set V)
  let Nv : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' G.neighborSet v
  let P₀ := Gv.selfColoring.toPartition
  have hparts : Nat.card P₀.parts = Nat.card V - 1 := by
    rw [Partition.card_parts_selfColoring]
    have hc := card_compl_singleton_add_one v
    omega
  have hint :
      Nat.card {s : P₀.parts // (s.val ∩ Nv).Nonempty} = Nat.card (G.neighborSet v) := by
    rw [← card_preimage_neighborSet G v]
    refine Nat.card_congr
      ⟨fun s ↦ ⟨s.property.some, s.property.some_mem.2⟩,
       fun x ↦ ⟨⟨{x.val}, by rw [Partition.parts_selfColoring]; exact ⟨x.val, rfl⟩⟩,
         ⟨x.val, rfl, x.property⟩⟩,
       fun s ↦ Subtype.ext <| Subtype.ext ?_,
       fun x ↦ Subtype.ext <| ?_⟩
    · dsimp only
      let s₀ : Set ({v}ᶜ : Set V) := s.val.val
      have hs_mem : s₀ ∈ Gv.selfColoring.toPartition.parts := s.val.property
      rw [Partition.parts_selfColoring] at hs_mem
      obtain ⟨y, hy⟩ := hs_mem
      dsimp only at hy
      have hmem1 : s.property.some ∈ s₀ := s.property.some_mem.1
      rw [← hy, Set.mem_singleton_iff] at hmem1
      change ({s.property.some} : Set ({v}ᶜ : Set V)) = s₀
      rw [hmem1, hy]
    · dsimp only
      have hx : ({x.val} ∩ Nv).Nonempty := ⟨x.val, rfl, x.property⟩
      have hmem : hx.some ∈ ({x.val} : Set ({v}ᶜ : Set V)) := hx.some_mem.1
      exact Set.mem_singleton_iff.1 hmem
  rw [colorPartitionSubsetCount_def, Nat.card_pos_iff]
  exact ⟨⟨P₀, hparts, hint⟩, Subtype.finite⟩

private lemma quadratic_kernel_nonneg {k k' i i' : ℤ} (hii' : i - i' ≤ 3) (hi'i : i' - i ≤ 3) :
    0 ≤ (k - k') * (k - k') - (k - k') * (i - i') + 2 := by
  by_cases hle : k' ≤ k
  · have hk : k = k' ∨ k = k' + 1 ∨ k = k' + 2 ∨ k' + 3 ≤ k := by omega
    rcases hk with rfl | rfl | rfl | h3
    · simp
    · linarith
    · linarith
    · nlinarith
  · have hk : k' = k + 1 ∨ k' = k + 2 ∨ k + 3 ≤ k' := by omega
    rcases hk with rfl | rfl | h3
    · linarith
    · linarith
    · nlinarith

/-- Strict monotonicity of the average color count under single-vertex deletion: if
$\chi(G[N(v)]) \ge |N(v)| - 3$ (vacuously satisfied when $|N(v)| \le 3$), then
$\mathcal{A}(G - v) < \mathcal{A}(G)$. -/
theorem avgColorCount_induce_compl_lt_of_le_chromaticNumber [Finite V]
    (hchi : ((Nat.card (G.neighborSet v) - 3 : ℕ) : ℕ∞) ≤
      (G.induce (G.neighborSet v)).chromaticNumber) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount := by
  let Gv := G.induce ({v}ᶜ : Set V)
  let Nv : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' G.neighborSet v
  by_cases hemp : IsEmpty ({v}ᶜ : Set V)
  · have : Subsingleton V := ⟨fun a b ↦ by
      by_contra hne
      by_cases hav : a = v
      · exact hemp.false ⟨b, fun h ↦ hne (hav.trans h.symm)⟩
      · exact hemp.false ⟨a, hav⟩⟩
    have : Unique V := ⟨⟨v⟩, fun a ↦ Subsingleton.elim a v⟩
    rw [G.avgColorCount_unique, Gv.avgColorCount_of_isEmpty]
    exact zero_lt_one
  · rw [not_isEmpty_iff] at hemp
    let n := Nat.card V
    let d := Nat.card (G.neighborSet v)
    let S := Finset.range n ×ˢ Finset.range (d + 1)
    let c : ℕ × ℕ → ℚ := fun p ↦ (Gv.colorPartitionSubsetCount Nv p.2 p.1 : ℚ)
    have hcnonneg : ∀ p, 0 ≤ c p := fun p ↦ Nat.cast_nonneg _
    have hn_compl : Nat.card ({v}ᶜ : Set V) + 1 = n := card_compl_singleton_add_one v
    have hd_nv : Nat.card Nv = d := card_preimage_neighborSet G v
    have hGvB : (Gv.graphicalBell : ℚ) = ∑ p ∈ S, c p := by
      rw [Gv.graphicalBell_eq_sum_colorPartitionCount, hn_compl]
      push_cast
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Gv.colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := Nv), hd_nv]
      push_cast
      rfl
    have hGvT : (Gv.graphicalTwoBell : ℚ) = ∑ p ∈ S, (p.1 : ℚ) * c p := by
      rw [Gv.graphicalTwoBell_eq_sum_mul_colorPartitionCount, hn_compl]
      push_cast
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Gv.colorPartitionCount_eq_sum_colorPartitionSubsetCount (W := Nv), hd_nv]
      push_cast
      rw [Finset.mul_sum]
    have hb : (G.graphicalBell : ℚ) - (Gv.graphicalBell : ℚ) =
        ∑ p ∈ S, ((p.1 : ℚ) - (p.2 : ℚ)) * c p := by
      rw [graphicalBell_eq_induce_compl_add_sum G v]
      push_cast
      rw [add_sub_cancel_left, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hpos : 0 < Gv.colorPartitionSubsetCount Nv i k
      · obtain ⟨hik, _, _⟩ := le_of_colorPartitionSubsetCount_pos G v hchi hpos
        rw [Nat.cast_sub hik]
      · have h0 : Gv.colorPartitionSubsetCount Nv i k = 0 := Nat.eq_zero_of_not_pos hpos
        dsimp only [c, Gv, Nv] at h0 ⊢
        simp [h0]
    have ha : (G.graphicalTwoBell : ℚ) - (Gv.graphicalTwoBell : ℚ) =
        ∑ p ∈ S, ((p.1 : ℚ) * ((p.1 : ℚ) - (p.2 : ℚ)) + 1) * c p := by
      rw [graphicalTwoBell_eq_induce_compl_add_sum G v]
      push_cast
      rw [add_sub_cancel_left, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hpos : 0 < Gv.colorPartitionSubsetCount Nv i k
      · obtain ⟨hik, _, _⟩ := le_of_colorPartitionSubsetCount_pos G v hchi hpos
        rw [Nat.cast_sub hik]
      · have h0 : Gv.colorPartitionSubsetCount Nv i k = 0 := Nat.eq_zero_of_not_pos hpos
        dsimp only [c, Gv, Nv] at h0 ⊢
        simp [h0]
    have hnum_pos :
        0 < ((G.graphicalTwoBell : ℚ) - (Gv.graphicalTwoBell : ℚ)) * (Gv.graphicalBell : ℚ) -
          ((G.graphicalBell : ℚ) - (Gv.graphicalBell : ℚ)) * (Gv.graphicalTwoBell : ℚ) := by
      let term : ℕ × ℕ → ℕ × ℕ → ℚ := fun p q ↦
        c p * c q *
          (((p.1 : ℚ) - (q.1 : ℚ)) * (((p.1 : ℚ) - (q.1 : ℚ)) - ((p.2 : ℚ) - (q.2 : ℚ))) + 2)
      have hsymm :
          2 * (((G.graphicalTwoBell : ℚ) - (Gv.graphicalTwoBell : ℚ)) * (Gv.graphicalBell : ℚ) -
            ((G.graphicalBell : ℚ) - (Gv.graphicalBell : ℚ)) * (Gv.graphicalTwoBell : ℚ)) =
          ∑ p ∈ S, ∑ q ∈ S, term p q := by
        rw [ha, hb, hGvB, hGvT, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        have hLHS :
            ∑ p ∈ S,
              (((p.1 : ℚ) * ((p.1 : ℚ) - (p.2 : ℚ)) + 1) * c p * (∑ q ∈ S, c q) -
                ((p.1 : ℚ) - (p.2 : ℚ)) * c p * (∑ q ∈ S, (q.1 : ℚ) * c q)) =
            ∑ p ∈ S, ∑ q ∈ S,
              c p * c q * (((p.1 : ℚ) - (p.2 : ℚ)) * ((p.1 : ℚ) - (q.1 : ℚ)) + 1) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
        have hswap :
            ∑ p ∈ S, ∑ q ∈ S,
              c p * c q * (((p.1 : ℚ) - (p.2 : ℚ)) * ((p.1 : ℚ) - (q.1 : ℚ)) + 1) =
            ∑ p ∈ S, ∑ q ∈ S,
              c p * c q * (((q.1 : ℚ) - (q.2 : ℚ)) * ((q.1 : ℚ) - (p.1 : ℚ)) + 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          ring
        calc
          2 * ∑ p ∈ S,
              (((p.1 : ℚ) * ((p.1 : ℚ) - (p.2 : ℚ)) + 1) * c p * (∑ q ∈ S, c q) -
                ((p.1 : ℚ) - (p.2 : ℚ)) * c p * (∑ q ∈ S, (q.1 : ℚ) * c q))
              = (∑ p ∈ S, ∑ q ∈ S,
                    c p * c q * (((p.1 : ℚ) - (p.2 : ℚ)) * ((p.1 : ℚ) - (q.1 : ℚ)) + 1)) +
                  (∑ p ∈ S, ∑ q ∈ S,
                    c p * c q * (((q.1 : ℚ) - (q.2 : ℚ)) * ((q.1 : ℚ) - (p.1 : ℚ)) + 1)) := by
                rw [hLHS, ← hswap]; ring
          _ = ∑ p ∈ S, ∑ q ∈ S, term p q := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                dsimp only [term]
                ring
      have hterm_nonneg : ∀ p ∈ S, ∀ q ∈ S, 0 ≤ term p q := fun p _ q _ ↦ by
        dsimp only [term]
        by_cases hp : 0 < Gv.colorPartitionSubsetCount Nv p.2 p.1
        · by_cases hq : 0 < Gv.colorPartitionSubsetCount Nv q.2 q.1
          · obtain ⟨_, hpi, hpd⟩ := le_of_colorPartitionSubsetCount_pos G v hchi hp
            obtain ⟨_, hqi, hqd⟩ := le_of_colorPartitionSubsetCount_pos G v hchi hq
            have h1 : ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 3 := by omega
            have h2 : ((q.2 : ℤ) - (p.2 : ℤ)) ≤ 3 := by omega
            have hk := quadratic_kernel_nonneg (k := (p.1 : ℤ)) (k' := (q.1 : ℤ)) h1 h2
            have hkQ : (0 : ℚ) ≤
                ((p.1 : ℚ) - (q.1 : ℚ)) *
                  (((p.1 : ℚ) - (q.1 : ℚ)) - ((p.2 : ℚ) - (q.2 : ℚ))) + 2 := by
              have hcast : ((0 : ℤ) : ℚ) ≤
                  (((p.1 : ℤ) - (q.1 : ℤ)) * ((p.1 : ℤ) - (q.1 : ℤ)) -
                    ((p.1 : ℤ) - (q.1 : ℤ)) * ((p.2 : ℤ) - (q.2 : ℤ)) + 2 : ℤ) :=
                Int.cast_nonneg hk
              push_cast at hcast
              linarith
            exact mul_nonneg (mul_nonneg (hcnonneg p) (hcnonneg q)) hkQ
          · have h0 : Gv.colorPartitionSubsetCount Nv q.2 q.1 = 0 := Nat.eq_zero_of_not_pos hq
            simp [c, h0]
        · have h0 : Gv.colorPartitionSubsetCount Nv p.2 p.1 = 0 := Nat.eq_zero_of_not_pos hp
          simp [c, h0]
      let p₀ : ℕ × ℕ := (n - 1, d)
      have : Nonempty V := ⟨v⟩
      have hn_pos : 0 < n := Nat.card_pos
      have hd_le_n : d ≤ n - 1 := by
        let _ : Fintype V := Fintype.ofFinite V
        let _ : Fintype (G.neighborSet v) := Fintype.ofFinite _
        have hnot : v ∉ Set.range (Subtype.val : G.neighborSet v → V) := by
          rintro ⟨⟨x, hx⟩, hxv⟩
          exact G.loopless.irrefl v ((hxv : x = v) ▸ hx)
        have hlt : Fintype.card (G.neighborSet v) < Fintype.card V :=
          Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective hnot
        have hlt' : d < n := by
          simpa [d, n, Nat.card_eq_fintype_card] using hlt
        omega
      have hp₀S : p₀ ∈ S := by
        change (n - 1, d) ∈ Finset.range n ×ˢ Finset.range (d + 1)
        exact Finset.mem_product.2
          ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (Nat.lt_succ_self d)⟩
      have hp₀_pos : 0 < term p₀ p₀ := by
        dsimp only [term, p₀]
        have hcpos : 0 < c (n - 1, d) := by
          simpa [c, d, n] using (Nat.cast_pos (α := ℚ)).2 (selfColoring_subset_count_pos G v)
        nlinarith
      have hsum_pos : 0 < ∑ p ∈ S, ∑ q ∈ S, term p q :=
        Finset.sum_pos' (fun p hp ↦ Finset.sum_nonneg (fun q hq ↦ hterm_nonneg p hp q hq))
          ⟨p₀, hp₀S, Finset.sum_pos' (fun q hq ↦ hterm_nonneg p₀ hp₀S q hq) ⟨p₀, hp₀S, hp₀_pos⟩⟩
      linarith
    rw [avgColorCount_lt_avgColorCount_iff]
    have hmul :
        (Gv.graphicalTwoBell : ℚ) * (G.graphicalBell : ℚ) <
          (G.graphicalTwoBell : ℚ) * (Gv.graphicalBell : ℚ) := by linarith
    exact_mod_cast hmul

/-- Removing a vertex `v` with $|N(v)| \le 4$ strictly decreases $\mathcal{A}(G)$. -/
theorem avgColorCount_induce_compl_lt_of_ncard_neighborSet_le_four [Finite V]
    (hdeg : Nat.card (G.neighborSet v) ≤ 4) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount := by
  refine avgColorCount_induce_compl_lt_of_le_chromaticNumber G v ?_
  by_cases hle : Nat.card (G.neighborSet v) ≤ 3
  · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    exact zero_le
  · have h4 : Nat.card (G.neighborSet v) = 4 := by omega
    have : Nonempty (G.neighborSet v) := Nat.card_pos_iff.1 (by omega) |>.1
    have hc : (G.induce (G.neighborSet v)).Colorable
        ((G.induce (G.neighborSet v)).chromaticNumber.toNat) :=
      (G.induce (G.neighborSet v)).colorable_chromaticNumber_of_fintype
    have hpos : (1 : ℕ∞) ≤ (G.induce (G.neighborSet v)).chromaticNumber :=
      Order.one_le_iff_pos.2 hc.chromaticNumber_pos
    rw [h4]
    exact hpos

/-- Removing a vertex `v` of degree at most `4` strictly decreases $\mathcal{A}(G)$. -/
theorem avgColorCount_induce_compl_lt_of_degree_le_four [Fintype V] [DecidableRel G.Adj]
    (hdeg : G.degree v ≤ 4) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount := by
  refine avgColorCount_induce_compl_lt_of_ncard_neighborSet_le_four G v ?_
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact hdeg

/-- Removing a simplicial vertex `v` strictly decreases $\mathcal{A}(G)$. -/
theorem avgColorCount_induce_compl_lt_of_isSimplicial [Finite V]
    (hv : G.IsSimplicial v) :
    (G.induce ({v}ᶜ : Set V)).avgColorCount < G.avgColorCount := by
  refine avgColorCount_induce_compl_lt_of_le_chromaticNumber G v ?_
  have htop : G.induce (G.neighborSet v) = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun h ↦ h.ne, fun hne ↦ hv hx hy hne⟩
  have : Fintype (G.neighborSet v) := Fintype.ofFinite _
  rw [htop, chromaticNumber_top, Nat.card_eq_fintype_card]
  exact Nat.cast_le.2 (Nat.sub_le _ 3)

/-- When `v` is simplicial in `G` and `G.Adj v w`, identifying `w` and `v` yields a graph
isomorphic to `G - v`. -/
def Iso.mergeVerticesInduceComplOfIsSimplicial {w : V} (hv : G.IsSimplicial v)
    (hadj : G.Adj v w) :
    G.mergeVertices w v ≃g G.induce ({v}ᶜ : Set V) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have hwv : w ≠ v := (G.ne_of_adj hadj).symm
    by_cases hxw : x.val = w <;> by_cases hyw : y.val = w
    · have hxy : x = y := Subtype.ext (hxw.trans hyw.symm)
      subst hxy
      simp
    · rw [← show (⟨w, hwv⟩ : {z : V // z ≠ v}) = x from Subtype.ext hxw.symm,
        mergeVertices_adj_left hwv hyw]
      change G.Adj w y.val ↔ G.Adj w y.val ∨ G.Adj v y.val
      exact ⟨Or.inl, fun h ↦ h.elim id fun hvy ↦ hv hadj hvy fun h ↦ hyw h.symm⟩
    · rw [← show (⟨w, hwv⟩ : {z : V // z ≠ v}) = y from Subtype.ext hyw.symm,
        mergeVertices_adj_right hwv hxw]
      change G.Adj x.val w ↔ G.Adj x.val w ∨ G.Adj x.val v
      exact ⟨Or.inl, fun h ↦ h.elim id fun hxv ↦ hv hxv.symm hadj hxw⟩
    · rw [mergeVertices_adj_of_ne hxw hyw]
      rfl

/-- Removing an edge incident to a simplicial vertex `v` preserves simpliciality of `v`. -/
theorem IsSimplicial.deleteEdges_singleton {w : V} (hv : G.IsSimplicial v) :
    (G.deleteEdges {s(v, w)}).IsSimplicial v := by
  intro x hx y hy hxy
  rw [mem_neighborSet, deleteEdges_adj] at hx hy
  rw [deleteEdges_adj]
  refine ⟨hv hx.1 hy.1 hxy, ?_⟩
  intro h
  rcases Sym2.eq_iff.1 h with ⟨hxv, _⟩ | ⟨_, hyv⟩
  · exact G.loopless.irrefl v (hxv ▸ hx.1)
  · exact G.loopless.irrefl v (hyv ▸ hy.1)

/-- Deleting an edge `vw` incident to a simplicial vertex `v` adds $\mathcal{B}(G - v)$ to
$\mathcal{B}(G)$. -/
theorem graphicalBell_deleteEdges_of_isSimplicial [Finite V] {w : V} (hv : G.IsSimplicial v)
    (hadj : G.Adj v w) :
    (G.deleteEdges {s(v, w)}).graphicalBell =
      G.graphicalBell + (G.induce ({v}ᶜ : Set V)).graphicalBell := by
  have h1 := graphicalBell_add_mergeVertices_eq_deleteEdges G hadj.symm
  have h2 := (Iso.mergeVerticesInduceComplOfIsSimplicial G v hv hadj).graphicalBell_eq
  rw [Sym2.eq_swap] at h1
  omega

/-- Deleting an edge `vw` incident to a simplicial vertex `v` adds $\mathcal{T}(G - v)$ to
$\mathcal{T}(G)$. -/
theorem graphicalTwoBell_deleteEdges_of_isSimplicial [Finite V] {w : V} (hv : G.IsSimplicial v)
    (hadj : G.Adj v w) :
    (G.deleteEdges {s(v, w)}).graphicalTwoBell =
      G.graphicalTwoBell + (G.induce ({v}ᶜ : Set V)).graphicalTwoBell := by
  have h1 := graphicalTwoBell_add_mergeVertices_eq_deleteEdges G hadj.symm
  have h2 := (Iso.mergeVerticesInduceComplOfIsSimplicial G v hv hadj).graphicalTwoBell_eq
  rw [Sym2.eq_swap] at h1
  omega

/-- Deleting an edge incident to a simplicial vertex strictly decreases $\mathcal{A}(G)$. -/
theorem avgColorCount_deleteEdges_lt_of_isSimplicial [Finite V] {w : V} (hv : G.IsSimplicial v)
    (hadj : G.Adj v w) :
    (G.deleteEdges {s(v, w)}).avgColorCount < G.avgColorCount := by
  have hB := graphicalBell_deleteEdges_of_isSimplicial G v hv hadj
  have hT := graphicalTwoBell_deleteEdges_of_isSimplicial G v hv hadj
  have hlt := avgColorCount_induce_compl_lt_of_isSimplicial G v hv
  rw [avgColorCount_lt_avgColorCount_iff] at hlt ⊢
  rw [hB, hT]
  nlinarith

end StrictMonotonicity

end SimpleGraph
