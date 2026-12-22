module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphical Bell Invariants of Disjoint Unions

This module develops the enumerative and comparison theory of the graphical Stirling numbers
$S(G, k)$, graphical Bell number $\mathcal{B}(G)$, graphical $2$-Bell number $\mathcal{T}(G)$,
and average color count $\mathcal{A}(G)$ under the disjoint sum `SimpleGraph.sum` (`G ⊕g H`).

## Main declarations

* `SimpleGraph.colorPartitionCount_sum`: decomposition formula
  $S(G \oplus_g H, k) = \sum_{i=0}^{k}\sum_{j=0}^{i} \binom{i}{j}\binom{k - j}{i - j}(i - j)!\,
  S(G, i)\,S(H, k - j)$.
* `SimpleGraph.colorPartitionCount_sum_eq_sum_colorPartitionCount_sum_top`,
  `SimpleGraph.graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top`,
  `SimpleGraph.graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top`:
  clique-basis expansions in terms of $S(H, k)$ and $G \oplus_g K_k$.
* `SimpleGraph.avgColorCount_sum_top_strictMono`: strict monotonicity of
  $k \mapsto \mathcal{A}(G \oplus_g K_k)$.
* `SimpleGraph.avgColorCount_sum_lt_of_stirling_cross`: cross-product criterion comparing
  $\mathcal{A}(G \oplus_g H_2) < \mathcal{A}(G \oplus_g H_1)$ from Stirling determinant bounds.
* `SimpleGraph.avgColorCount_lt_of_eq_add_sum`: positive linear-combination comparison criterion
  for $\mathcal{A}$.
* `SimpleGraph.colorPartitionCount_sum_unique_succ`,
  `SimpleGraph.graphicalBell_sum_unique`: isolated-vertex recurrence for $G \oplus_g K_1$.

## Source correspondence

* `thm:sg_gb_disjoint_union_comparison`: `SimpleGraph.colorPartitionCount_sum`,
  `SimpleGraph.graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top`,
  `SimpleGraph.graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top`,
  `SimpleGraph.avgColorCount_sum_top_strictMono`,
  `SimpleGraph.avgColorCount_sum_lt_of_stirling_cross`,
  `SimpleGraph.avgColorCount_lt_of_eq_add_sum`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat Finset

namespace SimpleGraph

private theorem part_nonempty_sum {V : Type*} {G : SimpleGraph V} {P : G.Partition} {s : Set V}
    (hs : s ∈ P.parts) : s.Nonempty :=
  Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)

section SumStirlingFormula

variable {V W : Type*}

private def leftTrace {G : SimpleGraph V} {H : SimpleGraph W} (R : (G ⊕g H).Partition) :
    G.Partition where
  parts := ((fun b : Set (V ⊕ W) ↦ (Sum.inl ⁻¹' b : Set V)) '' R.parts) \ {∅}
  isPartition := by
    refine ⟨fun h ↦ h.2 rfl, fun v ↦ ?_⟩
    have hvmem : (Sum.inl v : V ⊕ W) ∈ R.partOfVertex (.inl v) := R.mem_partOfVertex (.inl v)
    have hne : (Sum.inl ⁻¹' R.partOfVertex (.inl v) : Set V) ≠ ∅ :=
      Set.Nonempty.ne_empty ⟨v, hvmem⟩
    refine ⟨Sum.inl ⁻¹' R.partOfVertex (.inl v),
      ⟨⟨⟨R.partOfVertex (.inl v), R.partOfVertex_mem (.inl v), rfl⟩, hne⟩, hvmem⟩, ?_⟩
    rintro s ⟨⟨⟨b, hb, rfl⟩, _⟩, hv⟩
    have hb_eq := Partition.partOfVertex_eq_of_mem hb hv
    rw [hb_eq]
  independent := by
    rintro _ ⟨⟨b, hb, rfl⟩, _⟩ x hx y hy hxy hadj
    exact R.independent b hb hx hy (fun h ↦ hxy (Sum.inl.inj h)) (sum_adj_inl.2 hadj)

private def rightTrace {G : SimpleGraph V} {H : SimpleGraph W} (R : (G ⊕g H).Partition) :
    H.Partition where
  parts := ((fun b : Set (V ⊕ W) ↦ (Sum.inr ⁻¹' b : Set W)) '' R.parts) \ {∅}
  isPartition := by
    refine ⟨fun h ↦ h.2 rfl, fun w ↦ ?_⟩
    have hwmem : (Sum.inr w : V ⊕ W) ∈ R.partOfVertex (.inr w) := R.mem_partOfVertex (.inr w)
    have hne : (Sum.inr ⁻¹' R.partOfVertex (.inr w) : Set W) ≠ ∅ :=
      Set.Nonempty.ne_empty ⟨w, hwmem⟩
    refine ⟨Sum.inr ⁻¹' R.partOfVertex (.inr w),
      ⟨⟨⟨R.partOfVertex (.inr w), R.partOfVertex_mem (.inr w), rfl⟩, hne⟩, hwmem⟩, ?_⟩
    rintro t ⟨⟨⟨b, hb, rfl⟩, _⟩, hw⟩
    have hb_eq := Partition.partOfVertex_eq_of_mem hb hw
    rw [hb_eq]
  independent := by
    rintro _ ⟨⟨b, hb, rfl⟩, _⟩ x hx y hy hxy hadj
    exact R.independent b hb hx hy (fun h ↦ hxy (Sum.inr.inj h)) (sum_adj_inr.2 hadj)

private lemma mem_leftTrace_iff {G : SimpleGraph V} {H : SimpleGraph W} (R : (G ⊕g H).Partition)
    (s : Set V) :
    s ∈ (leftTrace R).parts ↔ ∃ b ∈ R.parts, Sum.inl ⁻¹' b = s ∧ s.Nonempty := by
  simp only [leftTrace, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff,
    Set.ne_empty_iff_nonempty]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hs⟩
    exact ⟨b, hb, rfl, hs⟩
  · rintro ⟨b, hb, rfl, hs⟩
    exact ⟨⟨b, hb, rfl⟩, hs⟩

private lemma mem_rightTrace_iff {G : SimpleGraph V} {H : SimpleGraph W} (R : (G ⊕g H).Partition)
    (t : Set W) :
    t ∈ (rightTrace R).parts ↔ ∃ b ∈ R.parts, Sum.inr ⁻¹' b = t ∧ t.Nonempty := by
  simp only [rightTrace, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff,
    Set.ne_empty_iff_nonempty]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, ht⟩
    exact ⟨b, hb, rfl, ht⟩
  · rintro ⟨b, hb, rfl, ht⟩
    exact ⟨⟨b, hb, rfl⟩, ht⟩

private lemma block_decompose (b : Set (V ⊕ W)) :
    Sum.inl '' (Sum.inl ⁻¹' b) ∪ Sum.inr '' (Sum.inr ⁻¹' b) = b := by
  ext (v | w) <;> simp

private lemma block_of_leftTrace_mem {G : SimpleGraph V} {H : SimpleGraph W}
    (R : (G ⊕g H).Partition) (s : (leftTrace R).parts) :
    let b := R.partOfVertex (Sum.inl (part_nonempty_sum s.property).some)
    b ∈ R.parts ∧ Sum.inl ⁻¹' b = s.val := by
  let v := (part_nonempty_sum s.property).some
  have hv : v ∈ s.val := (part_nonempty_sum s.property).some_mem
  obtain ⟨b', hb', hpre, _⟩ := (mem_leftTrace_iff R s.val).1 s.property
  have hv_b' : Sum.inl v ∈ b' := by rw [← hpre] at hv; exact hv
  have hb_eq : R.partOfVertex (.inl v) = b' := Partition.partOfVertex_eq_of_mem hb' hv_b'
  exact ⟨R.partOfVertex_mem (.inl v), hb_eq.symm ▸ hpre⟩

private noncomputable def sumMkBlock {G : SimpleGraph V} {H : SimpleGraph W}
    {P₁ : G.Partition} {P₂ : H.Partition} (U : Finset P₁.parts)
    (f : {s : P₁.parts // s ∉ U} ↪ P₂.parts) :
    P₁.parts ⊕ {t : P₂.parts // t ∉ Set.range f} → Set (V ⊕ W)
  | Sum.inl s =>
    @dite _ (s ∈ U) (Classical.propDecidable _)
      (fun _ ↦ Sum.inl '' s.val)
      (fun hs ↦ Sum.inl '' s.val ∪ Sum.inr '' (f ⟨s, hs⟩).val)
  | Sum.inr t => Sum.inr '' t.val.val

private lemma preimage_inl_sumMkBlock {G : SimpleGraph V} {H : SimpleGraph W}
    {P₁ : G.Partition} {P₂ : H.Partition} (U : Finset P₁.parts)
    (f : {s : P₁.parts // s ∉ U} ↪ P₂.parts) :
    (∀ s : P₁.parts, Sum.inl ⁻¹' (sumMkBlock U f (.inl s)) = s.val) ∧
      (∀ t : {t : P₂.parts // t ∉ Set.range f}, Sum.inl ⁻¹' (sumMkBlock U f (.inr t)) = ∅) := by
  constructor
  · intro s
    dsimp only [sumMkBlock]
    split_ifs <;> ext v <;> simp
  · intro t
    ext v
    simp [sumMkBlock]

private lemma preimage_inr_sumMkBlock {G : SimpleGraph V} {H : SimpleGraph W}
    {P₁ : G.Partition} {P₂ : H.Partition} (U : Finset P₁.parts)
    (f : {s : P₁.parts // s ∉ U} ↪ P₂.parts) :
    (∀ (s : P₁.parts) (_ : s ∈ U), Sum.inr ⁻¹' (sumMkBlock U f (.inl s)) = ∅) ∧
      (∀ (s : P₁.parts) (hs : s ∉ U),
        Sum.inr ⁻¹' (sumMkBlock U f (.inl s)) = (f ⟨s, hs⟩).val) ∧
      (∀ t : {t : P₂.parts // t ∉ Set.range f},
        Sum.inr ⁻¹' (sumMkBlock U f (.inr t)) = t.val.val) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun t ↦ ?_⟩
  · simp only [sumMkBlock, dite_eq_left hs]
    ext w
    simp
  · simp only [sumMkBlock, dite_eq_right hs]
    ext w
    simp
  · ext w
    simp [sumMkBlock]

private lemma sumMkBlock_injective {G : SimpleGraph V} {H : SimpleGraph W}
    {P₁ : G.Partition} {P₂ : H.Partition} (U : Finset P₁.parts)
    (f : {s : P₁.parts // s ∉ U} ↪ P₂.parts) :
    Function.Injective (sumMkBlock U f) := by
  have hinl := (preimage_inl_sumMkBlock U f).1
  have hinl_r := (preimage_inl_sumMkBlock U f).2
  have hinr_r := (preimage_inr_sumMkBlock U f).2.2
  rintro (s₁ | t₁) (s₂ | t₂) h
  · have heq := congrArg (Set.preimage Sum.inl) h
    rw [hinl s₁, hinl s₂] at heq
    exact congrArg Sum.inl (Subtype.ext heq)
  · have heq := congrArg (Set.preimage Sum.inl) h
    rw [hinl s₁, hinl_r t₂] at heq
    exact False.elim ((part_nonempty_sum s₁.property).ne_empty heq)
  · have heq := congrArg (Set.preimage Sum.inl) h
    rw [hinl_r t₁, hinl s₂] at heq
    exact False.elim ((part_nonempty_sum s₂.property).ne_empty heq.symm)
  · have heq := congrArg (Set.preimage Sum.inr) h
    rw [hinr_r t₁, hinr_r t₂] at heq
    exact congrArg Sum.inr (Subtype.ext (Subtype.ext heq))

private noncomputable def sumMkPartition {G : SimpleGraph V} {H : SimpleGraph W}
    (P₁ : G.Partition) (P₂ : H.Partition) (U : Finset P₁.parts)
    (f : {s : P₁.parts // s ∉ U} ↪ P₂.parts) : (G ⊕g H).Partition where
  parts := Set.range (sumMkBlock U f)
  isPartition := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      rcases x with s | t
      · obtain ⟨v, hv⟩ := part_nonempty_sum s.property
        have hmem : v ∈ Sum.inl ⁻¹' sumMkBlock U f (.inl s) := by
          rw [(preimage_inl_sumMkBlock U f).1 s]
          exact hv
        rw [hx] at hmem
        exact hmem
      · obtain ⟨w, hw⟩ := part_nonempty_sum t.val.property
        have hmem : w ∈ Sum.inr ⁻¹' sumMkBlock U f (.inr t) := by
          rw [(preimage_inr_sumMkBlock U f).2.2 t]
          exact hw
        rw [hx] at hmem
        exact hmem
    · rintro (v | w)
      · let s : P₁.parts := ⟨P₁.partOfVertex v, P₁.partOfVertex_mem v⟩
        have hv : Sum.inl v ∈ sumMkBlock U f (.inl s) := by
          have : v ∈ Sum.inl ⁻¹' sumMkBlock U f (.inl s) := by
            rw [(preimage_inl_sumMkBlock U f).1 s]
            exact P₁.mem_partOfVertex v
          exact this
        refine ⟨sumMkBlock U f (.inl s), ⟨⟨.inl s, rfl⟩, hv⟩, ?_⟩
        rintro _ ⟨⟨x, rfl⟩, hxv⟩
        rcases x with s' | t'
        · have hvs' : v ∈ s'.val := by
            rw [← (preimage_inl_sumMkBlock U f).1 s']
            exact hxv
          have hs'eq : s' = s :=
              Subtype.ext (Partition.partOfVertex_eq_of_mem s'.property hvs').symm
          rw [hs'eq]
        · have hmem : v ∈ Sum.inl ⁻¹' sumMkBlock U f (.inr t') := hxv
          rw [(preimage_inl_sumMkBlock U f).2 t'] at hmem
          exact False.elim hmem
      · let t : P₂.parts := ⟨P₂.partOfVertex w, P₂.partOfVertex_mem w⟩
        have hmem_t : w ∈ t.val := P₂.mem_partOfVertex w
        by_cases hrange : t ∈ Set.range f
        · obtain ⟨⟨s, hsU⟩, hfs⟩ := hrange
          have hw : Sum.inr w ∈ sumMkBlock U f (.inl s) := by
            have : w ∈ Sum.inr ⁻¹' sumMkBlock U f (.inl s) := by
              rw [(preimage_inr_sumMkBlock U f).2.1 s hsU, hfs]
              exact hmem_t
            exact this
          refine ⟨sumMkBlock U f (.inl s), ⟨⟨.inl s, rfl⟩, hw⟩, ?_⟩
          rintro _ ⟨⟨x, rfl⟩, hxw⟩
          rcases x with s' | t'
          · by_cases hs'U : s' ∈ U
            · have hmem : w ∈ Sum.inr ⁻¹' sumMkBlock U f (.inl s') := hxw
              rw [(preimage_inr_sumMkBlock U f).1 s' hs'U] at hmem
              exact False.elim hmem
            · have hmem : w ∈ (f ⟨s', hs'U⟩).val := by
                rw [← (preimage_inr_sumMkBlock U f).2.1 s' hs'U]
                exact hxw
              have hfeq : f ⟨s', hs'U⟩ = f ⟨s, hsU⟩ := by
                rw [hfs]
                exact Subtype.ext (Partition.partOfVertex_eq_of_mem
                    (f ⟨s', hs'U⟩).property hmem).symm
              have hseq : s' = s := congrArg Subtype.val (f.injective hfeq)
              rw [hseq]
          · have hmem : w ∈ t'.val.val := by
              rw [← (preimage_inr_sumMkBlock U f).2.2 t']
              exact hxw
            have hteq : t'.val = t :=
              Subtype.ext (Partition.partOfVertex_eq_of_mem t'.val.property hmem).symm
            exact False.elim (t'.property (hteq ▸ ⟨⟨s, hsU⟩, hfs⟩))
        · refine ⟨sumMkBlock U f (.inr ⟨t, hrange⟩), ⟨⟨.inr ⟨t, hrange⟩, rfl⟩, ?_⟩, ?_⟩
          · exact ⟨w, hmem_t, rfl⟩
          · rintro _ ⟨⟨x, rfl⟩, hxw⟩
            rcases x with s' | t'
            · by_cases hs'U : s' ∈ U
              · have hmem : w ∈ Sum.inr ⁻¹' sumMkBlock U f (.inl s') := hxw
                rw [(preimage_inr_sumMkBlock U f).1 s' hs'U] at hmem
                exact False.elim hmem
              · have hmem : w ∈ (f ⟨s', hs'U⟩).val := by
                  rw [← (preimage_inr_sumMkBlock U f).2.1 s' hs'U]
                  exact hxw
                have hfeq : f ⟨s', hs'U⟩ = t :=
                  Subtype.ext (Partition.partOfVertex_eq_of_mem (f ⟨s', hs'U⟩).property hmem).symm
                exact False.elim (hrange ⟨⟨s', hs'U⟩, hfeq⟩)
            · have hmem : w ∈ t'.val.val := by
                rw [← (preimage_inr_sumMkBlock U f).2.2 t']
                exact hxw
              have hteq : t'.val = t :=
                Subtype.ext (Partition.partOfVertex_eq_of_mem t'.val.property hmem).symm
              have ht'eq : t' = ⟨t, hrange⟩ := Subtype.ext hteq
              rw [ht'eq]
  independent := by
    rintro _ ⟨x, rfl⟩ z₁ hz₁ z₂ hz₂ hne hadj
    rcases z₁ with v₁ | w₁ <;> rcases z₂ with v₂ | w₂
    · have hadjG : G.Adj v₁ v₂ := sum_adj_inl.1 hadj
      have hneG : v₁ ≠ v₂ := fun h ↦ hne (congrArg Sum.inl h)
      rcases x with s | t
      · have hv₁ : v₁ ∈ s.val := (preimage_inl_sumMkBlock U f).1 s ▸ hz₁
        have hv₂ : v₂ ∈ s.val := (preimage_inl_sumMkBlock U f).1 s ▸ hz₂
        exact P₁.independent s.val s.property hv₁ hv₂ hneG hadjG
      · have hv₁ : v₁ ∈ (∅ : Set V) := (preimage_inl_sumMkBlock U f).2 t ▸ hz₁
        exact False.elim hv₁
    · exact (not_adj_sum_inl_inr v₁ w₂) hadj
    · exact (not_adj_sum_inl_inr v₂ w₁) hadj.symm
    · have hadjH : H.Adj w₁ w₂ := sum_adj_inr.1 hadj
      have hneH : w₁ ≠ w₂ := fun h ↦ hne (congrArg Sum.inr h)
      rcases x with s | t
      · by_cases hsU : s ∈ U
        · have hw₁ : w₁ ∈ (∅ : Set W) := (preimage_inr_sumMkBlock U f).1 s hsU ▸ hz₁
          exact False.elim hw₁
        · have hw₁ : w₁ ∈ (f ⟨s, hsU⟩).val := (preimage_inr_sumMkBlock U f).2.1 s hsU ▸ hz₁
          have hw₂ : w₂ ∈ (f ⟨s, hsU⟩).val := (preimage_inr_sumMkBlock U f).2.1 s hsU ▸ hz₂
          exact P₂.independent _ (f ⟨s, hsU⟩).property hw₁ hw₂ hneH hadjH
      · have hw₁ : w₁ ∈ t.val.val := (preimage_inr_sumMkBlock U f).2.2 t ▸ hz₁
        have hw₂ : w₂ ∈ t.val.val := (preimage_inr_sumMkBlock U f).2.2 t ▸ hz₂
        exact P₂.independent _ t.val.property hw₁ hw₂ hneH hadjH

private noncomputable def sumToU {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    (R : (G ⊕g H).Partition) : Finset (leftTrace R).parts :=
  let _ : Fintype (leftTrace R).parts := (Set.toFinite _).fintype
  let _ : DecidablePred (fun s : (leftTrace R).parts ↦ Sum.inl '' s.val ∈ R.parts) :=
    Classical.decPred _
  Finset.univ.filter fun s ↦ Sum.inl '' s.val ∈ R.parts

private lemma mem_sumToU_iff {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    (R : (G ⊕g H).Partition) (s : (leftTrace R).parts) :
    s ∈ sumToU R ↔ Sum.inl '' s.val ∈ R.parts := by
  classical
  simp [sumToU]

private noncomputable def sumToEmb {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    (R : (G ⊕g H).Partition) :
    {s : (leftTrace R).parts // s ∉ sumToU R} ↪ (rightTrace R).parts where
  toFun := fun ⟨s, hs⟩ ↦
    ⟨Sum.inr ⁻¹' R.partOfVertex (Sum.inl (part_nonempty_sum s.property).some), by
      let b := R.partOfVertex (.inl (part_nonempty_sum s.property).some)
      have hb := block_of_leftTrace_mem R s
      rw [mem_rightTrace_iff]
      refine ⟨b, hb.1, rfl, ?_⟩
      rw [← Set.ne_empty_iff_nonempty]
      intro h0
      apply hs
      rw [mem_sumToU_iff]
      have hdec := block_decompose b
      rw [h0, Set.image_empty, Set.union_empty, hb.2] at hdec
      rw [hdec]
      exact hb.1⟩
  inj' := fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq ↦ by
    let b₁ := R.partOfVertex (Sum.inl (part_nonempty_sum s₁.property).some)
    let b₂ := R.partOfVertex (Sum.inl (part_nonempty_sum s₂.property).some)
    have hpre : Sum.inr ⁻¹' b₁ = Sum.inr ⁻¹' b₂ := Subtype.mk.inj heq
    have hne1 : (Sum.inr ⁻¹' b₁).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro h0
      apply hs₁
      rw [mem_sumToU_iff]
      have hb1 := block_of_leftTrace_mem R s₁
      have hdec := block_decompose b₁
      rw [h0, Set.image_empty, Set.union_empty, hb1.2] at hdec
      rw [hdec]
      exact hb1.1
    obtain ⟨w, hw1⟩ := hne1
    have hw2 : w ∈ Sum.inr ⁻¹' b₂ := hpre ▸ hw1
    have hb12 : b₁ = b₂ :=
      (Partition.partOfVertex_eq_of_mem (R.partOfVertex_mem _) hw1).symm.trans
        (Partition.partOfVertex_eq_of_mem (R.partOfVertex_mem _) hw2)
    have hb1 := (block_of_leftTrace_mem R s₁).2
    have hb2 := (block_of_leftTrace_mem R s₂).2
    dsimp only [b₁, b₂] at hb12
    have hs12 : s₁ = s₂ := Subtype.ext (hb1.symm.trans (hb12 ▸ hb2))
    subst hs12
    rfl

private lemma sumToEmb_coe_val {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    (R : (G ⊕g H).Partition) (s : (leftTrace R).parts) (hs : s ∉ sumToU R) :
    (sumToEmb R ⟨s, hs⟩).val =
        Sum.inr ⁻¹' R.partOfVertex (.inl (part_nonempty_sum s.property).some) :=
  rfl

private lemma sumPartitionEquiv_left_inv {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    (R : (G ⊕g H).Partition) :
    sumMkPartition (leftTrace R) (rightTrace R) (sumToU R) (sumToEmb R) = R := by
  refine Partition.ext (Set.ext fun b ↦ ⟨?_, ?_⟩)
  · rintro ⟨s | t, rfl⟩
    · dsimp only [sumMkBlock]
      split_ifs with hs
      · exact (mem_sumToU_iff R s).1 hs
      · let b₀ := R.partOfVertex (.inl (part_nonempty_sum s.property).some)
        have hb₀ := block_of_leftTrace_mem R s
        have hdec : Sum.inl '' s.val ∪ Sum.inr '' (Sum.inr ⁻¹' b₀) = b₀ := by
          rw [← hb₀.2]
          exact block_decompose b₀
        rw [sumToEmb_coe_val]
        change Sum.inl '' s.val ∪ Sum.inr '' (Sum.inr ⁻¹' b₀) ∈ R.parts
        rw [hdec]
        exact hb₀.1
    · obtain ⟨b₀, hb₀, hpre, _⟩ := (mem_rightTrace_iff R t.val.val).1 t.val.property
      have hinl0 : Sum.inl ⁻¹' b₀ = ∅ := by
        by_contra hne
        change Sum.inl ⁻¹' b₀ ≠ ∅ at hne
        rw [Set.ne_empty_iff_nonempty] at hne
        have hs_mem : (Sum.inl ⁻¹' b₀ : Set V) ∈ (leftTrace R).parts :=
          (mem_leftTrace_iff R _).2 ⟨b₀, hb₀, rfl, hne⟩
        let s : (leftTrace R).parts := ⟨Sum.inl ⁻¹' b₀, hs_mem⟩
        have hs_not : s ∉ sumToU R := fun hsU ↦ by
          rw [mem_sumToU_iff] at hsU
          obtain ⟨v, hv⟩ := hne
          have hinv : Sum.inl v ∈ b₀ := hv
          have hmem1 : Sum.inl v ∈ (Sum.inl '' s.val : Set (V ⊕ W)) := ⟨v, hv, rfl⟩
          have hbeq : b₀ = Sum.inl '' s.val :=
            (Partition.partOfVertex_eq_of_mem hb₀ hinv).symm.trans
              (Partition.partOfVertex_eq_of_mem hsU hmem1)
          obtain ⟨w, hw⟩ := part_nonempty_sum t.val.property
          have hw' : w ∈ t.val.val := hw
          have hw1 : w ∈ Sum.inr ⁻¹' b₀ := hpre.symm ▸ hw'
          have hw2 : Sum.inr w ∈ Sum.inl '' s.val := hbeq ▸ hw1
          obtain ⟨_, _, hw3⟩ := hw2
          exact Sum.inl_ne_inr hw3
        apply t.property
        refine ⟨⟨s, hs_not⟩, Subtype.ext ?_⟩
        rw [sumToEmb_coe_val]
        have hb_eq : R.partOfVertex (.inl (part_nonempty_sum s.property).some) = b₀ :=
          Partition.partOfVertex_eq_of_mem hb₀ (part_nonempty_sum s.property).some_mem
        rw [hb_eq]
        exact hpre
      have hdec : Sum.inr '' t.val.val = b₀ := by
        have hb_dec := block_decompose b₀
        rw [hinl0, Set.image_empty, Set.empty_union, hpre] at hb_dec
        exact hb_dec
      change Sum.inr '' t.val.val ∈ R.parts
      rw [hdec]
      exact hb₀
  · intro hb
    by_cases hinl : (Sum.inl ⁻¹' b).Nonempty
    · let s : (leftTrace R).parts :=
        ⟨Sum.inl ⁻¹' b, (mem_leftTrace_iff R _).2 ⟨b, hb, rfl, hinl⟩⟩
      by_cases hinr : (Sum.inr ⁻¹' b).Nonempty
      · have hs_not : s ∉ sumToU R := fun hsU ↦ by
          rw [mem_sumToU_iff] at hsU
          obtain ⟨v, hv⟩ := hinl
          have hbeq : b = Sum.inl '' s.val :=
            (Partition.partOfVertex_eq_of_mem hb hv).symm.trans
              (Partition.partOfVertex_eq_of_mem hsU ⟨v, hv, rfl⟩)
          obtain ⟨w, hw⟩ := hinr
          have hmem : (Sum.inr w : V ⊕ W) ∈ Sum.inl '' s.val := hbeq ▸ hw
          obtain ⟨_, _, hw3⟩ := hmem
          exact Sum.inl_ne_inr hw3
        refine ⟨.inl s, ?_⟩
        dsimp only [sumMkBlock]
        rw [dite_eq_right hs_not, sumToEmb_coe_val]
        have hb_eq : R.partOfVertex (.inl (part_nonempty_sum s.property).some) = b :=
          Partition.partOfVertex_eq_of_mem hb (part_nonempty_sum s.property).some_mem
        rw [hb_eq]
        exact block_decompose b
      · rw [Set.not_nonempty_iff_eq_empty] at hinr
        have hdec : Sum.inl '' s.val = b := by
          have := block_decompose b
          rwa [hinr, Set.image_empty, Set.union_empty] at this
        have hsU : s ∈ sumToU R := (mem_sumToU_iff R s).2 (hdec.symm ▸ hb)
        refine ⟨.inl s, ?_⟩
        dsimp only [sumMkBlock]
        rw [dite_eq_left hsU]
        exact hdec
    · rw [Set.not_nonempty_iff_eq_empty] at hinl
      have hinr : (Sum.inr ⁻¹' b).Nonempty := by
        obtain ⟨z, hz⟩ := part_nonempty_sum hb
        cases z with
        | inl v =>
          have hmem : v ∈ (∅ : Set V) := hinl ▸ hz
          exact False.elim hmem
        | inr w => exact ⟨w, hz⟩
      let t : (rightTrace R).parts :=
        ⟨Sum.inr ⁻¹' b, (mem_rightTrace_iff R _).2 ⟨b, hb, rfl, hinr⟩⟩
      have hnot : t ∉ Set.range (sumToEmb R) := by
        rintro ⟨⟨s, hs⟩, heq⟩
        have hpre := congrArg Subtype.val heq
        rw [sumToEmb_coe_val] at hpre
        let b₀ := R.partOfVertex (.inl (part_nonempty_sum s.property).some)
        change Sum.inr ⁻¹' b₀ = Sum.inr ⁻¹' b at hpre
        obtain ⟨w, hw⟩ := hinr
        have hw' : w ∈ Sum.inr ⁻¹' b := hw
        have hw0 : w ∈ Sum.inr ⁻¹' b₀ := hpre.symm ▸ hw'
        have hb_eq : b₀ = b :=
          (Partition.partOfVertex_eq_of_mem (R.partOfVertex_mem _) hw0).symm.trans
            (Partition.partOfVertex_eq_of_mem hb hw)
        have hv : (part_nonempty_sum s.property).some ∈ Sum.inl ⁻¹' b := by
          have := R.mem_partOfVertex (.inl (part_nonempty_sum s.property).some)
          change Sum.inl (part_nonempty_sum s.property).some ∈ b₀ at this
          rwa [hb_eq] at this
        rw [hinl] at hv
        exact hv
      refine ⟨.inr ⟨t, hnot⟩, ?_⟩
      have hb_dec := block_decompose b
      rw [hinl, Set.image_empty, Set.empty_union] at hb_dec
      exact hb_dec

private lemma sigma_partition_ext {G : SimpleGraph V} {H : SimpleGraph W}
    {P₁ P₁' : G.Partition} {P₂ P₂' : H.Partition}
    {U : Finset P₁.parts} {U' : Finset P₁'.parts}
    {f : {s : P₁.parts // s ∉ U} ↪ P₂.parts} {f' : {s : P₁'.parts // s ∉ U'} ↪ P₂'.parts}
    (h1 : P₁ = P₁') (h2 : P₂ = P₂')
    (hU : ∀ s, (hs : s ∈ P₁.parts) → (hs' : s ∈ P₁'.parts) →
      (⟨s, hs⟩ ∈ U ↔ ⟨s, hs'⟩ ∈ U'))
    (hf : ∀ s (hs : s ∈ P₁.parts) (hs' : s ∈ P₁'.parts)
      (hnu : ⟨s, hs⟩ ∉ U) (hnu' : ⟨s, hs'⟩ ∉ U'),
      (f ⟨⟨s, hs⟩, hnu⟩).val = (f' ⟨⟨s, hs'⟩, hnu'⟩).val) :
    (⟨P₁, P₂, U, f⟩ : Σ (A : G.Partition) (B : H.Partition) (U : Finset A.parts),
      ({s : A.parts // s ∉ U} ↪ B.parts)) = ⟨P₁', P₂', U', f'⟩ := by
  subst h1 h2
  have hUeq : U = U' := Finset.ext fun ⟨s, hs⟩ ↦ hU s hs hs
  subst hUeq
  have hfeq : f = f' := DFunLike.ext _ _ fun ⟨⟨s, hs⟩, hnu⟩ ↦
    Subtype.ext (hf s hs hs hnu hnu)
  subst hfeq
  rfl

private lemma sumPartitionEquiv_right_inv {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    (x : Σ (P₁ : G.Partition) (P₂ : H.Partition) (U : Finset P₁.parts),
      ({s : P₁.parts // s ∉ U} ↪ P₂.parts)) :
    (⟨leftTrace (sumMkPartition x.1 x.2.1 x.2.2.1 x.2.2.2),
      rightTrace (sumMkPartition x.1 x.2.1 x.2.2.1 x.2.2.2),
      sumToU (sumMkPartition x.1 x.2.1 x.2.2.1 x.2.2.2),
      sumToEmb (sumMkPartition x.1 x.2.1 x.2.2.1 x.2.2.2)⟩ :
        Σ (P₁ : G.Partition) (P₂ : H.Partition) (U : Finset P₁.parts),
          ({s : P₁.parts // s ∉ U} ↪ P₂.parts)) = x := by
  rcases x with ⟨P₁, P₂, U, f⟩
  dsimp only
  let R := sumMkPartition P₁ P₂ U f
  have hP1 : leftTrace R = P₁ := Partition.ext <| Set.ext fun s ↦ by
    rw [mem_leftTrace_iff]
    refine ⟨?_, fun hs ↦ ⟨sumMkBlock U f (.inl ⟨s, hs⟩),
      ⟨.inl ⟨s, hs⟩, rfl⟩, (preimage_inl_sumMkBlock U f).1 ⟨s, hs⟩, part_nonempty_sum hs⟩⟩
    rintro ⟨_, ⟨y, rfl⟩, rfl, hsne⟩
    rcases y with s' | t'
    · rw [(preimage_inl_sumMkBlock U f).1 s']
      exact s'.property
    · rw [(preimage_inl_sumMkBlock U f).2 t'] at hsne
      obtain ⟨_, h⟩ := hsne
      exact False.elim h
  have hP2 : rightTrace R = P₂ := Partition.ext <| Set.ext fun t ↦ by
    rw [mem_rightTrace_iff]
    refine ⟨?_, fun ht ↦ ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl, htne⟩
      rcases y with s' | t'
      · by_cases hs'U : s' ∈ U
        · rw [(preimage_inr_sumMkBlock U f).1 s' hs'U] at htne
          obtain ⟨_, h⟩ := htne
          exact False.elim h
        · rw [(preimage_inr_sumMkBlock U f).2.1 s' hs'U]
          exact (f ⟨s', hs'U⟩).property
      · rw [(preimage_inr_sumMkBlock U f).2.2 t']
        exact t'.val.property
    · by_cases hrange : (⟨t, ht⟩ : P₂.parts) ∈ Set.range f
      · obtain ⟨⟨s', hs'U⟩, hfs'⟩ := hrange
        refine ⟨sumMkBlock U f (.inl s'), ⟨.inl s', rfl⟩, ?_, part_nonempty_sum ht⟩
        rw [(preimage_inr_sumMkBlock U f).2.1 s' hs'U, hfs']
      · refine ⟨sumMkBlock U f (.inr ⟨⟨t, ht⟩, hrange⟩),
          ⟨.inr ⟨⟨t, ht⟩, hrange⟩, rfl⟩, ?_, part_nonempty_sum ht⟩
        exact (preimage_inr_sumMkBlock U f).2.2 ⟨⟨t, ht⟩, hrange⟩
  refine sigma_partition_ext hP1 hP2 (fun s hs hs' ↦ ?_) (fun s hs hs' _ hnu' ↦ ?_)
  · rw [mem_sumToU_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hsU ↦ ⟨.inl ⟨s, hs'⟩, by
      simp only [sumMkBlock, dite_eq_left hsU]⟩⟩
    rcases y with s' | t'
    · by_cases hs'U : s' ∈ U
      · simp only [sumMkBlock, dite_eq_left hs'U] at hy
        have heq := congrArg (Set.preimage Sum.inl) hy
        simp only [Set.preimage_image_eq _ Sum.inl_injective] at heq
        exact (Subtype.ext heq.symm : (⟨s, hs'⟩ : P₁.parts) = s') ▸ hs'U
      · simp only [sumMkBlock, dite_eq_right hs'U] at hy
        obtain ⟨w, hw⟩ := part_nonempty_sum (f ⟨s', hs'U⟩).property
        have hmem' : (Sum.inr w : V ⊕ W) ∈ Sum.inl '' s := hy ▸ Or.inr ⟨w, hw, rfl⟩
        obtain ⟨_, _, hne⟩ := hmem'
        exact False.elim (Sum.inl_ne_inr hne)
    · obtain ⟨w, hw⟩ := part_nonempty_sum t'.val.property
      have hmem' : (Sum.inr w : V ⊕ W) ∈ Sum.inl '' s := hy ▸ ⟨w, hw, rfl⟩
      obtain ⟨_, _, hne⟩ := hmem'
      exact False.elim (Sum.inl_ne_inr hne)
  · rw [sumToEmb_coe_val]
    have hv : (part_nonempty_sum hs).some ∈ s := (part_nonempty_sum hs).some_mem
    have hmem : Sum.inl (part_nonempty_sum hs).some ∈ sumMkBlock U f (.inl ⟨s, hs'⟩) := by
      dsimp only [sumMkBlock]
      rw [dite_eq_right hnu']
      exact Or.inl ⟨_, hv, rfl⟩
    have hbeq : R.partOfVertex (.inl (part_nonempty_sum hs).some) =
        sumMkBlock U f (.inl ⟨s, hs'⟩) :=
      Partition.partOfVertex_eq_of_mem ⟨.inl ⟨s, hs'⟩, rfl⟩ hmem
    rw [hbeq]
    exact (preimage_inr_sumMkBlock U f).2.1 ⟨s, hs'⟩ hnu'

private noncomputable def sumPartitionEquiv (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] :
    (G ⊕g H).Partition ≃
      Σ (P₁ : G.Partition) (P₂ : H.Partition) (U : Finset P₁.parts),
        ({s : P₁.parts // s ∉ U} ↪ P₂.parts) where
  toFun R := ⟨leftTrace R, rightTrace R, sumToU R, sumToEmb R⟩
  invFun := fun ⟨P₁, P₂, U, f⟩ ↦ sumMkPartition P₁ P₂ U f
  left_inv := sumPartitionEquiv_left_inv
  right_inv := sumPartitionEquiv_right_inv

private lemma card_parts_sumPartitionEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W]
    (P₁ : G.Partition) (P₂ : H.Partition) (U : Finset P₁.parts)
    (f : {s : P₁.parts // s ∉ U} ↪ P₂.parts) :
    Nat.card ((sumPartitionEquiv G H).symm ⟨P₁, P₂, U, f⟩).parts =
      Nat.card P₂.parts + #U := by
  classical
  let _ : Fintype P₁.parts := (Set.toFinite P₁.parts).fintype
  let _ : Fintype P₂.parts := (Set.toFinite P₂.parts).fintype
  have hrange : Set.range (sumMkBlock U f) =
      ((sumPartitionEquiv G H).symm ⟨P₁, P₂, U, f⟩).parts := rfl
  have hcard_block :
      Nat.card ((sumPartitionEquiv G H).symm ⟨P₁, P₂, U, f⟩).parts =
        Fintype.card P₁.parts + Fintype.card {t : P₂.parts // t ∉ Set.range f} := by
    rw [← hrange,
      Nat.card_congr (Equiv.ofInjective (sumMkBlock U f) (sumMkBlock_injective U f)).symm,
      Nat.card_eq_fintype_card, Fintype.card_sum]
  have hf_card : Fintype.card {t : P₂.parts // t ∈ Set.range f} =
      Fintype.card {s : P₁.parts // s ∉ U} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofInjective f f.injective).symm
  have hf_le : Fintype.card {t : P₂.parts // t ∈ Set.range f} ≤ Fintype.card P₂.parts :=
    Fintype.card_subtype_le _
  have hsplit1 := Fintype.card_subtype_compl (α := P₁.parts) (fun s ↦ s ∈ U)
  have hle1 := Fintype.card_subtype_le (α := P₁.parts) (fun s ↦ s ∈ U)
  have hsplit2 := Fintype.card_subtype_compl (α := P₂.parts) (fun t ↦ t ∈ Set.range f)
  have hU_card : Fintype.card {s : P₁.parts // s ∈ U} = #U := Fintype.card_coe U
  rw [hcard_block, hsplit2, hf_card, hsplit1, hU_card, Nat.card_eq_fintype_card]
  omega

/-- Graphical Stirling number of a disjoint union:
$S(G \oplus_g H, k) = \sum_{i=0}^{k}\sum_{j=0}^{i} \binom{i}{j}\binom{k-j}{i-j}(i-j)!\,
S(G, i)\,S(H, k-j)$. -/
theorem colorPartitionCount_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) :
    (G ⊕g H).colorPartitionCount k =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1),
        Nat.choose i j * Nat.choose (k - j) (i - j) * (i - j)! *
          G.colorPartitionCount i * H.colorPartitionCount (k - j) := by
  classical
  let _ : Fintype G.Partition := Fintype.ofFinite G.Partition
  let _ : Fintype H.Partition := Fintype.ofFinite H.Partition
  let _ (P : G.Partition) : Fintype P.parts := (Set.toFinite P.parts).fintype
  let _ (Q : H.Partition) : Fintype Q.parts := (Set.toFinite Q.parts).fintype
  let _ : Fintype {R : (G ⊕g H).Partition // Nat.card R.parts = k} := Fintype.ofFinite _
  let Cell (i j : ℕ) :=
    Σ (P₁ : {P : G.Partition // Nat.card P.parts = i})
      (P₂ : {Q : H.Partition // Nat.card Q.parts = k - j})
      (U : {U : Finset P₁.val.parts // #U = j}),
      ({s : P₁.val.parts // s ∉ U.val} ↪ P₂.val.parts)
  let Row (i : ℕ) := Σ (j : Fin (i + 1)), Cell i j.val
  let BigT := Σ (i : Fin (k + 1)), Row i.val
  let invMap : BigT → {R : (G ⊕g H).Partition // Nat.card R.parts = k} :=
    fun ⟨i, j, P₁, P₂, U, f⟩ ↦
      ⟨(sumPartitionEquiv G H).symm ⟨P₁.val, P₂.val, U.val, f⟩, by
        have hc := card_parts_sumPartitionEquiv_symm P₁.val P₂.val U.val f
        have hi := i.isLt
        have hj := j.isLt
        rw [P₂.property, U.property] at hc
        omega⟩
  have hbij : Function.Bijective invMap := by
    refine ⟨?_, fun ⟨R, hR⟩ ↦ ?_⟩
    · rintro ⟨i₁, j₁, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, ⟨U₁, hU₁⟩, f₁⟩
        ⟨i₂, j₂, ⟨P₁', hP₁'⟩, ⟨P₂', hP₂'⟩, ⟨U₂, hU₂⟩, f₂⟩ h
      have hs :
          (⟨P₁, P₂, U₁, f₁⟩ : Σ (A : G.Partition) (B : H.Partition) (U : Finset A.parts),
            ({s : A.parts // s ∉ U} ↪ B.parts)) = ⟨P₁', P₂', U₂, f₂⟩ :=
        (sumPartitionEquiv G H).symm.injective (Subtype.mk.inj h)
      have hP1 : P₁ = P₁' := congrArg Sigma.fst hs
      subst hP1
      have hi : i₁ = i₂ := Fin.ext (hP₁.symm.trans hP₁')
      subst hi
      have hs2 := eq_of_heq (Sigma.ext_iff.1 hs).2
      have hP2 : P₂ = P₂' := congrArg Sigma.fst hs2
      subst hP2
      have hs3 := eq_of_heq (Sigma.ext_iff.1 hs2).2
      have hU : U₁ = U₂ := congrArg Sigma.fst hs3
      subst hU
      have hj : j₁ = j₂ := Fin.ext (hU₁.symm.trans hU₂)
      subst hj
      have hs4 := eq_of_heq (Sigma.ext_iff.1 hs3).2
      subst hs4
      rfl
    · rcases h : (sumPartitionEquiv G H) R with ⟨P₁, P₂, U, f⟩
      have hc := card_parts_sumPartitionEquiv_symm P₁ P₂ U f
      have he_eq : (sumPartitionEquiv G H).symm ⟨P₁, P₂, U, f⟩ = R := by
        rw [← h, Equiv.symm_apply_apply]
      rw [he_eq, hR] at hc
      have hsplit1 := Fintype.card_subtype_compl (α := P₁.parts) (fun s ↦ s ∈ U)
      have hle1 := Fintype.card_subtype_le (α := P₁.parts) (fun s ↦ s ∈ U)
      have hU_card : Fintype.card {s : P₁.parts // s ∈ U} = #U := Fintype.card_coe U
      have hnotU_le : Fintype.card {s : P₁.parts // s ∉ U} ≤ Fintype.card P₂.parts :=
        Fintype.card_le_of_injective f f.injective
      have hc' : k = Fintype.card P₂.parts + #U := by
        rwa [← Nat.card_eq_fintype_card]
      have hP1_le_k : Fintype.card P₁.parts ≤ k := by omega
      let i : Fin (k + 1) := ⟨Fintype.card P₁.parts, by omega⟩
      let j : Fin (i.val + 1) := ⟨#U, by dsimp [i]; omega⟩
      have hP1_eq : Nat.card P₁.parts = i.val := Nat.card_eq_fintype_card
      have hP2_eq : Nat.card P₂.parts = k - j.val := by
        rw [Nat.card_eq_fintype_card]; dsimp [j]; omega
      exact ⟨⟨i, j, ⟨P₁, hP1_eq⟩, ⟨P₂, hP2_eq⟩, ⟨U, rfl⟩, f⟩, Subtype.ext he_eq⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [colorPartitionCount_def, Nat.card_eq_fintype_card, ← hcard]
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range fun i ↦ Fintype.card (Row i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range fun j ↦ Fintype.card (Cell i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Cell]
  rw [Fintype.card_sigma]
  have hP2_const :
      ∀ P₁ : {P : G.Partition // Nat.card P.parts = i},
        ∑ P₂ : {Q : H.Partition // Nat.card Q.parts = k - j},
          Fintype.card
            (Σ (U : {U : Finset P₁.val.parts // #U = j}),
              ({s : P₁.val.parts // s ∉ U.val} ↪ P₂.val.parts)) =
        (Nat.choose i j * Nat.choose (k - j) (i - j) * (i - j)!) * H.colorPartitionCount (k - j) :=
    fun P₁ ↦ by
      have hinner :
          ∀ P₂ : {Q : H.Partition // Nat.card Q.parts = k - j},
            Fintype.card
              (Σ (U : {U : Finset P₁.val.parts // #U = j}),
                ({s : P₁.val.parts // s ∉ U.val} ↪ P₂.val.parts)) =
              Nat.choose i j * Nat.choose (k - j) (i - j) * (i - j)! := fun P₂ ↦ by
        rw [Fintype.card_sigma]
        have hU_term :
            ∀ U : {U : Finset P₁.val.parts // #U = j},
              Fintype.card ({s : P₁.val.parts // s ∉ U.val} ↪ P₂.val.parts) =
                Nat.choose (k - j) (i - j) * (i - j)! := fun U ↦ by
          have hsp := Fintype.card_subtype_compl (α := P₁.val.parts) (fun s ↦ s ∈ U.val)
          have hle := Fintype.card_subtype_le (α := P₁.val.parts) (fun s ↦ s ∈ U.val)
          have hcU : Fintype.card {s : P₁.val.parts // s ∈ U.val} = #U.val := Fintype.card_coe U.val
          have hcP1 : Fintype.card P₁.val.parts = i := by
            rw [← Nat.card_eq_fintype_card]
            exact P₁.property
          have hcU' : #U.val = j := U.property
          have hc1 : Fintype.card {s : P₁.val.parts // s ∉ U.val} = i - j := by omega
          have hc2 : Fintype.card P₂.val.parts = k - j := by
            rw [← Nat.card_eq_fintype_card]
            exact P₂.property
          rw [Fintype.card_embedding_eq, hc1, hc2, Nat.descFactorial_eq_factorial_mul_choose,
            mul_comm]
        have hU_card :
            Fintype.card {U : Finset P₁.val.parts // #U = j} = Nat.choose i j := by
          let S := (Finset.univ : Finset P₁.val.parts).powersetCard j
          have heq : Fintype.card {U : Finset P₁.val.parts // #U = j} = #S := by
            rw [← Fintype.card_coe S]
            exact Fintype.card_congr
              ⟨fun U ↦ ⟨U.val, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, U.property⟩⟩,
               fun U ↦ ⟨U.val, (Finset.mem_powersetCard.1 U.property).2⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [heq, Finset.card_powersetCard, Finset.card_univ, ← Nat.card_eq_fintype_card,
              P₁.property]
        rw [Finset.sum_congr rfl fun U _ ↦ hU_term U, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, hU_card, ← mul_assoc]
      rw [Finset.sum_congr rfl fun P₂ _ ↦ hinner P₂, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Nat.card_eq_fintype_card, ← colorPartitionCount_def, mul_comm]
  rw [Finset.sum_congr rfl fun P₁ _ ↦ Fintype.card_sigma.trans (hP2_const P₁), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, ← colorPartitionCount_def]
  ring

end SumStirlingFormula

section CliqueBasis

variable {V W : Type*}

private def Iso.sumSupEdgeRight (G : SimpleGraph V) (H : SimpleGraph W) (u v : W) :
    (G ⊕g H) ⊔ edge (.inr u) (.inr v) ≃g G ⊕g (H ⊔ edge u v) where
  toEquiv := Equiv.refl (V ⊕ W)
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · simp [edge_adj]
    · simp [edge_adj]
    · simp [edge_adj]
    · simp [edge_adj]

private def Iso.sumMergeVerticesRight (G : SimpleGraph V) (H : SimpleGraph W) (u v : W) :
    (G ⊕g H).mergeVertices (.inr u) (.inr v) ≃g G ⊕g (H.mergeVertices u v) where
  toFun := fun
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, fun hb ↦ h (congrArg Sum.inr hb)⟩
  invFun := fun
    | Sum.inl a => ⟨Sum.inl a, Sum.inl_ne_inr⟩
    | Sum.inr b => ⟨Sum.inr b.val, fun hb ↦ b.property (Sum.inr.inj hb)⟩
  left_inv := by
    rintro ⟨a | b, h⟩ <;> rfl
  right_inv := by
    rintro (a | ⟨b, hb⟩) <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨a₁ | b₁, h₁⟩ <;> rcases y with ⟨a₂ | b₂, h₂⟩
    · have ha1 : (⟨Sum.inl a₁, h₁⟩ : {z : V ⊕ W // z ≠ .inr v}).val ≠ .inr u := Sum.inl_ne_inr
      have ha2 : (⟨Sum.inl a₂, h₂⟩ : {z : V ⊕ W // z ≠ .inr v}).val ≠ .inr u := Sum.inl_ne_inr
      simp [ha1, ha2]
    · refine ⟨fun h ↦ False.elim (by simp at h), fun h ↦ False.elim ?_⟩
      rw [mergeVertices_adj] at h
      rcases h with ⟨_, ⟨hx, _⟩ | ⟨_, hx | hx⟩ | ⟨_, _, hx⟩⟩
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
    · refine ⟨fun h ↦ False.elim (by simp at h), fun h ↦ False.elim ?_⟩
      rw [mergeVertices_adj] at h
      rcases h with ⟨_, ⟨_, hx | hx⟩ | ⟨hx, _⟩ | ⟨_, _, hx⟩⟩
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
    · change (G ⊕g H.mergeVertices u v).Adj
          (Sum.inr ⟨b₁, fun hb ↦ h₁ (congrArg Sum.inr hb)⟩)
          (Sum.inr ⟨b₂, fun hb ↦ h₂ (congrArg Sum.inr hb)⟩) ↔
        ((G ⊕g H).mergeVertices (.inr u) (.inr v)).Adj ⟨.inr b₁, h₁⟩ ⟨.inr b₂, h₂⟩
      rw [sum_adj_inr, mergeVertices_adj, mergeVertices_adj]
      simp only [ne_eq, Subtype.mk.injEq, Sum.inr.injEq, sum_adj_inr]

private lemma sum_eq_top_branch {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hH : H = ⊤) (m : ℕ) :
    (G ⊕g H).colorPartitionCount m =
      ∑ k ∈ Finset.range (Nat.card W + 1),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m := by
  subst hH
  let _ : Fintype W := Fintype.ofFinite W
  let eW : W ≃ Fin (Nat.card W) := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := W)).symm
  let isoW : (⊤ : SimpleGraph W) ≃g (⊤ : SimpleGraph (Fin (Nat.card W))) :=
    { toEquiv := eW
      map_rel_iff' := fun {_ _} ↦ eW.injective.ne_iff }
  have hL : (G ⊕g (⊤ : SimpleGraph W)).colorPartitionCount m =
      (G ⊕g (⊤ : SimpleGraph (Fin (Nat.card W)))).colorPartitionCount m :=
    (Iso.sumCongr Iso.refl isoW).colorPartitionCount_eq m
  have hR : ∀ k ∈ Finset.range (Nat.card W + 1),
      (⊤ : SimpleGraph W).colorPartitionCount k *
          (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m =
        if k = Nat.card W then (G ⊕g (⊤ : SimpleGraph (Fin (Nat.card W)))).colorPartitionCount m
        else 0 := fun k hk ↦ by
    split_ifs with hkn
    · subst hkn
      rw [colorPartitionCount_card_self, one_mul]
    · have hklt : k < Nat.card W := by
        have := Finset.mem_range.1 hk
        omega
      have hnc : ¬ (⊤ : SimpleGraph W).Colorable k := fun hc ↦ by
        have hle : Fintype.card W ≤ Fintype.card (Fin k) :=
          Fintype.card_le_of_injective hc.some (Hom.injective_of_top_hom hc.some)
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
        omega
      rw [colorPartitionCount_eq_zero_of_not_colorable hnc, zero_mul]
  rw [hL, Finset.sum_congr rfl hR, Finset.sum_ite_eq']
  simp

private lemma colorPartitionCount_sum_eq_aux :
    ∀ n d : ℕ, ∀ {V W : Type*} [Finite V] [Finite W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      Nat.card W = n →
      Nat.card {p : W × W // ¬ H.Adj p.1 p.2} = d →
      ∀ m : ℕ,
        (G ⊕g H).colorPartitionCount m =
          ∑ k ∈ Finset.range (Nat.card W + 1),
            H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro d
    induction d using Nat.strongRecOn with
    | ind d ihd =>
      intro V W _ _ G H hn hd m
      by_cases htop : H = ⊤
      · exact sum_eq_top_branch G H htop m
      · obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.1 htop
        have hsum_rec := colorPartitionCount_eq_sup_edge_add_mergeVertices (G ⊕g H)
          (u := Sum.inr u) (v := Sum.inr v) (fun h ↦ huv (Sum.inr.inj h))
          (by simp [hnadj]) m
        have hH_rec := colorPartitionCount_eq_sup_edge_add_mergeVertices H huv hnadj
        have hsup_eq : ((G ⊕g H) ⊔ edge (.inr u) (.inr v)).colorPartitionCount m =
            (G ⊕g (H ⊔ edge u v)).colorPartitionCount m :=
          (Iso.sumSupEdgeRight G H u v).colorPartitionCount_eq m
        have hmerge_eq : ((G ⊕g H).mergeVertices (.inr u) (.inr v)).colorPartitionCount m =
            (G ⊕g H.mergeVertices u v).colorPartitionCount m :=
          (Iso.sumMergeVerticesRight G H u v).colorPartitionCount_eq m
        let _ : Fintype W := Fintype.ofFinite W
        classical
        have hsub_lt :
            Nat.card {p : W × W // ¬ (H ⊔ edge u v).Adj p.1 p.2} < d := by
          rw [← hd, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype, Fintype.card_subtype]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, fun h ↦ hp.2 ((sup_adj ..).2 (.inl h))⟩
          · intro heq
            have hmem : (u, v) ∈ Finset.univ.filter (fun p : W × W ↦ ¬ H.Adj p.1 p.2) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hnadj⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact hmem.2 ((sup_adj ..).2 (.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)))
        have hIH_sup := ihd (Nat.card {p : W × W // ¬ (H ⊔ edge u v).Adj p.1 p.2}) hsub_lt
          G (H ⊔ edge u v) hn rfl m
        have hm1 : Nat.card {x : W // x ≠ v} + 1 = Nat.card W := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype_compl (fun x : W ↦ x = v), Fintype.card_subtype_eq v]
          have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨v⟩
          omega
        have hcard_merge : Nat.card {x : W // x ≠ v} < n := by omega
        let dm := Nat.card {p : {x : W // x ≠ v} × {x : W // x ≠ v} //
          ¬ (H.mergeVertices u v).Adj p.1 p.2}
        have hIH_merge := ihn (Nat.card {x : W // x ≠ v}) hcard_merge dm
          G (H.mergeVertices u v) rfl rfl m
        have hmerge_pad :
            ∑ k ∈ Finset.range (Nat.card {x : W // x ≠ v} + 1),
                (H.mergeVertices u v).colorPartitionCount k *
                  (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m =
              ∑ k ∈ Finset.range (Nat.card W + 1),
                (H.mergeVertices u v).colorPartitionCount k *
                  (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m := by
          rw [hm1, Finset.sum_range_succ]
          have hzero : (H.mergeVertices u v).colorPartitionCount (Nat.card W) = 0 :=
            colorPartitionCount_eq_zero_of_lt (by omega)
          rw [hzero, zero_mul, add_zero]
        rw [hsum_rec, hsup_eq, hmerge_eq, hIH_sup, hIH_merge, hmerge_pad, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hH_rec k, add_mul]

/-- Clique-basis expansion of $S(G \oplus_g H, m)$:
$S(G \oplus_g H, m) = \sum_{k=0}^{|W|} S(H, k)\,S(G \oplus_g K_k, m)$. -/
theorem colorPartitionCount_sum_eq_sum_colorPartitionCount_sum_top [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    (G ⊕g H).colorPartitionCount m =
      ∑ k ∈ Finset.range (Nat.card W + 1),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m :=
  colorPartitionCount_sum_eq_aux (Nat.card W)
    (Nat.card {p : W × W // ¬ H.Adj p.1 p.2}) G H rfl rfl m

/-- Clique-basis expansion of $\mathcal{B}(G \oplus_g H)$:
$\mathcal{B}(G \oplus_g H) = \sum_{k=0}^{|W|} S(H, k)\,\mathcal{B}(G \oplus_g K_k)$. -/
theorem graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).graphicalBell =
      ∑ k ∈ Finset.range (Nat.card W + 1),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalBell := by
  have hLHS : (G ⊕g H).graphicalBell =
      ∑ m ∈ Finset.range (Nat.card V + Nat.card W + 1), (G ⊕g H).colorPartitionCount m := by
    rw [graphicalBell_eq_sum_colorPartitionCount, Nat.card_sum]
  have hRHS : ∀ k ∈ Finset.range (Nat.card W + 1),
      (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalBell =
        ∑ m ∈ Finset.range (Nat.card V + Nat.card W + 1),
          (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m := fun k hk ↦ by
    have hk_le : k ≤ Nat.card W := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [graphicalBell_eq_sum_colorPartitionCount, Nat.card_sum, Nat.card_fin]
    have hsplit : Nat.card V + Nat.card W + 1 = (Nat.card V + k + 1) + (Nat.card W - k) := by
      omega
    have hzero : ∑ m ∈ Finset.range (Nat.card W - k),
        (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount (Nat.card V + k + 1 + m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ colorPartitionCount_eq_zero_of_lt (by
        rw [Nat.card_sum, Nat.card_fin]; omega)
    conv_rhs => rw [hsplit, Finset.sum_range_add, hzero, add_zero]
  rw [hLHS]
  simp_rw [colorPartitionCount_sum_eq_sum_colorPartitionCount_sum_top G H]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hRHS k hk, Finset.mul_sum]

/-- Clique-basis expansion of $\mathcal{T}(G \oplus_g H)$:
$\mathcal{T}(G \oplus_g H) = \sum_{k=0}^{|W|} S(H, k)\,\mathcal{T}(G \oplus_g K_k)$. -/
theorem graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).graphicalTwoBell =
      ∑ k ∈ Finset.range (Nat.card W + 1),
        H.colorPartitionCount k * (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalTwoBell := by
  have hLHS : (G ⊕g H).graphicalTwoBell =
      ∑ m ∈ Finset.range (Nat.card V + Nat.card W + 1), m * (G ⊕g H).colorPartitionCount m := by
    rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_sum]
  have hRHS : ∀ k ∈ Finset.range (Nat.card W + 1),
      (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalTwoBell =
        ∑ m ∈ Finset.range (Nat.card V + Nat.card W + 1),
          m * (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount m := fun k hk ↦ by
    have hk_le : k ≤ Nat.card W := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_sum, Nat.card_fin]
    have hsplit : Nat.card V + Nat.card W + 1 = (Nat.card V + k + 1) + (Nat.card W - k) := by
      omega
    have hzero : ∑ m ∈ Finset.range (Nat.card W - k),
        (Nat.card V + k + 1 + m) *
          (G ⊕g (⊤ : SimpleGraph (Fin k))).colorPartitionCount (Nat.card V + k + 1 + m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [colorPartitionCount_eq_zero_of_lt (by rw [Nat.card_sum, Nat.card_fin]; omega),
          mul_zero]
    conv_rhs => rw [hsplit, Finset.sum_range_add, hzero, add_zero]
  rw [hLHS]
  simp_rw [colorPartitionCount_sum_eq_sum_colorPartitionCount_sum_top G H, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hRHS k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

end CliqueBasis

section Comparisons

variable {V W₁ W₂ : Type*}

private def Iso.sumTopComplLast (G : SimpleGraph V) (k : ℕ) :
    ((G ⊕g (⊤ : SimpleGraph (Fin (k + 1)))).induce
      ({(Sum.inr (Fin.last k) : V ⊕ Fin (k + 1))}ᶜ : Set (V ⊕ Fin (k + 1)))) ≃g
      G ⊕g (⊤ : SimpleGraph (Fin k)) where
  toFun := fun
    | ⟨Sum.inl v, _⟩ => Sum.inl v
    | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j.val, by
        have hne : j ≠ Fin.last k := fun h ↦ hj (congrArg Sum.inr h)
        have hlt : j.val < k + 1 := j.isLt
        have hlast : (Fin.last k).val = k := Fin.val_last k
        have hval_ne : j.val ≠ k := fun h ↦ hne (Fin.ext (h.trans hlast.symm))
        omega⟩
  invFun := fun
    | Sum.inl v => ⟨Sum.inl v, Sum.inl_ne_inr⟩
    | Sum.inr j => ⟨Sum.inr j.castSucc, fun h ↦ by
        have h1 : j.castSucc = Fin.last k := Sum.inr.inj h
        exact (Fin.castSucc_lt_last j).ne h1⟩
  left_inv := by
    rintro ⟨v | j, hj⟩
    · rfl
    · apply Subtype.ext
      apply congrArg Sum.inr
      ext
      rfl
  right_inv := by
    rintro (v | j)
    · rfl
    · apply congrArg Sum.inr
      ext
      rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨x | x, hx⟩ <;> rcases y with ⟨y | y, hy⟩ <;> simp [Fin.ext_iff]

/-- Adding a clique vertex to `G ⊕g K_k` strictly increases $\mathcal{A}$:
$\mathcal{A}(G \oplus_g K_k) < \mathcal{A}(G \oplus_g K_{k + 1})$. -/
theorem avgColorCount_sum_top_succ_lt [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (G ⊕g (⊤ : SimpleGraph (Fin k))).avgColorCount <
      (G ⊕g (⊤ : SimpleGraph (Fin (k + 1)))).avgColorCount := by
  let H := G ⊕g (⊤ : SimpleGraph (Fin (k + 1)))
  let v₀ : V ⊕ Fin (k + 1) := Sum.inr (Fin.last k)
  have hv₀ : H.IsSimplicial v₀ := by
    rintro (x₁ | j₁) hx₁ (x₂ | j₂) hx₂ hne
    · simp only [H, v₀, mem_neighborSet] at hx₁
      simp at hx₁
    · simp only [H, v₀, mem_neighborSet] at hx₁
      simp at hx₁
    · simp only [H, v₀, mem_neighborSet] at hx₂
      simp at hx₂
    · exact sum_adj_inr.2 ((top_adj j₁ j₂).2 fun h ↦ hne (congrArg Sum.inr h))
  have hlt := avgColorCount_induce_compl_lt_of_isSimplicial H v₀ hv₀
  rwa [(Iso.sumTopComplLast G k).avgColorCount_eq] at hlt

/-- Strict monotonicity of $k \mapsto \mathcal{A}(G \oplus_g K_k)$ on $\mathbb{N}$. -/
theorem avgColorCount_sum_top_strictMono [Finite V] (G : SimpleGraph V) :
    StrictMono fun k : ℕ ↦ (G ⊕g (⊤ : SimpleGraph (Fin k))).avgColorCount :=
  strictMono_nat_of_lt_succ (avgColorCount_sum_top_succ_lt G)

/-- Stirling cross-product comparison criterion for disjoint unions: if
$S(H_1, k)\,S(H_2, k') \ge S(H_2, k)\,S(H_1, k')$ for all $k > k'$ with at least one strict pair,
then $\mathcal{A}(G \oplus_g H_2) < \mathcal{A}(G \oplus_g H_1)$. -/
theorem avgColorCount_sum_lt_of_stirling_cross [Finite V] [Finite W₁] [Finite W₂]
    (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (hle : ∀ ⦃k k' : ℕ⦄, k' < k →
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' ≤
        H₁.colorPartitionCount k * H₂.colorPartitionCount k')
    (hlt : ∃ k k' : ℕ, k' < k ∧
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' <
        H₁.colorPartitionCount k * H₂.colorPartitionCount k') :
    (G ⊕g H₂).avgColorCount < (G ⊕g H₁).avgColorCount := by
  let m := max (Nat.card W₁) (Nat.card W₂)
  let b1 : ℕ → ℤ := fun k ↦ (H₁.colorPartitionCount k : ℤ)
  let b2 : ℕ → ℤ := fun k ↦ (H₂.colorPartitionCount k : ℤ)
  let B : ℕ → ℤ := fun k ↦ ((G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalBell : ℤ)
  let T : ℕ → ℤ := fun k ↦ ((G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalTwoBell : ℤ)
  have hB1 : ((G ⊕g H₁).graphicalBell : ℤ) = ∑ k ∈ Finset.range (m + 1), b1 k * B k := by
    rw [graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top]
    push_cast
    have hsub : m + 1 = (Nat.card W₁ + 1) + (m - Nat.card W₁) := by omega
    have hzero : ∑ k ∈ Finset.range (m - Nat.card W₁),
        b1 (Nat.card W₁ + 1 + k) * B (Nat.card W₁ + 1 + k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [b1]
        rw [colorPartitionCount_eq_zero_of_lt (G := H₁) (by omega), Nat.cast_zero, zero_mul]
    conv_rhs => rw [hsub, Finset.sum_range_add, hzero, add_zero]
  have hB2 : ((G ⊕g H₂).graphicalBell : ℤ) = ∑ k ∈ Finset.range (m + 1), b2 k * B k := by
    rw [graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top]
    push_cast
    have hsub : m + 1 = (Nat.card W₂ + 1) + (m - Nat.card W₂) := by omega
    have hzero : ∑ k ∈ Finset.range (m - Nat.card W₂),
        b2 (Nat.card W₂ + 1 + k) * B (Nat.card W₂ + 1 + k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [b2]
        rw [colorPartitionCount_eq_zero_of_lt (G := H₂) (by omega), Nat.cast_zero, zero_mul]
    conv_rhs => rw [hsub, Finset.sum_range_add, hzero, add_zero]
  have hT1 : ((G ⊕g H₁).graphicalTwoBell : ℤ) = ∑ k ∈ Finset.range (m + 1), b1 k * T k := by
    rw [graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top]
    push_cast
    have hsub : m + 1 = (Nat.card W₁ + 1) + (m - Nat.card W₁) := by omega
    have hzero : ∑ k ∈ Finset.range (m - Nat.card W₁),
        b1 (Nat.card W₁ + 1 + k) * T (Nat.card W₁ + 1 + k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [b1]
        rw [colorPartitionCount_eq_zero_of_lt (G := H₁) (by omega), Nat.cast_zero, zero_mul]
    conv_rhs => rw [hsub, Finset.sum_range_add, hzero, add_zero]
  have hT2 : ((G ⊕g H₂).graphicalTwoBell : ℤ) = ∑ k ∈ Finset.range (m + 1), b2 k * T k := by
    rw [graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top]
    push_cast
    have hsub : m + 1 = (Nat.card W₂ + 1) + (m - Nat.card W₂) := by omega
    have hzero : ∑ k ∈ Finset.range (m - Nat.card W₂),
        b2 (Nat.card W₂ + 1 + k) * T (Nat.card W₂ + 1 + k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [b2]
        rw [colorPartitionCount_eq_zero_of_lt (G := H₂) (by omega), Nat.cast_zero, zero_mul]
    conv_rhs => rw [hsub, Finset.sum_range_add, hzero, add_zero]
  let term : ℕ → ℕ → ℤ := fun k k' ↦
    (b1 k * b2 k' - b2 k * b1 k') * (T k * B k' - T k' * B k)
  have hsymm :
      2 * (((G ⊕g H₁).graphicalTwoBell : ℤ) * (G ⊕g H₂).graphicalBell -
          ((G ⊕g H₂).graphicalTwoBell : ℤ) * (G ⊕g H₁).graphicalBell) =
        ∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1), term k k' := by
    rw [hT1, hB2, hT2, hB1]
    have hL :
        (∑ k ∈ Finset.range (m + 1), b1 k * T k) * (∑ k' ∈ Finset.range (m + 1), b2 k' * B k') -
            (∑ k ∈ Finset.range (m + 1), b2 k * T k) *
              (∑ k' ∈ Finset.range (m + 1), b1 k' * B k') =
          ∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1),
            (b1 k * b2 k' * (T k * B k') - b2 k * b1 k' * (T k * B k')) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      ring
    have hswap :
        ∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1),
            (b1 k * b2 k' * (T k * B k') - b2 k * b1 k' * (T k * B k')) =
          ∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1),
            (b1 k' * b2 k * (T k' * B k) - b2 k' * b1 k * (T k' * B k)) :=
      Finset.sum_comm
    calc
      2 * ((∑ k ∈ Finset.range (m + 1), b1 k * T k) * (∑ k' ∈ Finset.range (m + 1), b2 k' * B k') -
          (∑ k ∈ Finset.range (m + 1), b2 k * T k) *
            (∑ k' ∈ Finset.range (m + 1), b1 k' * B k'))
          = (∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1),
                (b1 k * b2 k' * (T k * B k') - b2 k * b1 k' * (T k * B k'))) +
              (∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1),
                (b1 k' * b2 k * (T k' * B k) - b2 k' * b1 k * (T k' * B k))) := by
            rw [hL, ← hswap]; ring
      _ = ∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1), term k k' := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k' _ ↦ ?_
            dsimp only [term]
            ring
  have hterm_nonneg : ∀ k k', 0 ≤ term k k' := fun k k' ↦ by
    rcases lt_trichotomy k' k with hlt' | rfl | hgt'
    · have h1 : 0 ≤ b1 k * b2 k' - b2 k * b1 k' := by
        have hnat := hle hlt'
        have hcast : ((H₂.colorPartitionCount k * H₁.colorPartitionCount k' : ℕ) : ℤ) ≤
            (H₁.colorPartitionCount k * H₂.colorPartitionCount k' : ℕ) := Int.ofNat_le.2 hnat
        push_cast at hcast
        dsimp only [b1, b2]
        linarith
      have h2 : 0 < T k * B k' - T k' * B k := by
        have havg := avgColorCount_sum_top_strictMono G hlt'
        rw [avgColorCount_lt_avgColorCount_iff] at havg
        have hcast :
            (((G ⊕g (⊤ : SimpleGraph (Fin k'))).graphicalTwoBell *
                (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalBell : ℕ) : ℤ) <
              ((G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalTwoBell *
                (G ⊕g (⊤ : SimpleGraph (Fin k'))).graphicalBell : ℕ) :=
          Int.ofNat_lt.2 havg
        push_cast at hcast
        dsimp only [B, T]
        linarith
      exact mul_nonneg h1 h2.le
    · simp [term]
    · have h1 : 0 ≤ b1 k' * b2 k - b2 k' * b1 k := by
        have hnat := hle hgt'
        have hcast : ((H₂.colorPartitionCount k' * H₁.colorPartitionCount k : ℕ) : ℤ) ≤
            (H₁.colorPartitionCount k' * H₂.colorPartitionCount k : ℕ) := Int.ofNat_le.2 hnat
        push_cast at hcast
        dsimp only [b1, b2]
        linarith
      have h2 : 0 < T k' * B k - T k * B k' := by
        have havg := avgColorCount_sum_top_strictMono G hgt'
        rw [avgColorCount_lt_avgColorCount_iff] at havg
        have hcast :
            (((G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalTwoBell *
                (G ⊕g (⊤ : SimpleGraph (Fin k'))).graphicalBell : ℕ) : ℤ) <
              ((G ⊕g (⊤ : SimpleGraph (Fin k'))).graphicalTwoBell *
                (G ⊕g (⊤ : SimpleGraph (Fin k))).graphicalBell : ℕ) := by
          exact Int.ofNat_lt.2 havg
        push_cast at hcast
        dsimp only [B, T]
        linarith
      have hprod := mul_nonneg h1 h2.le
      dsimp only [term]
      nlinarith
  obtain ⟨k₀, k₀', hk₀', hstrict⟩ := hlt
  have hk₀_le : k₀ ≤ m := by
    by_contra! hm_lt
    have h1 : H₁.colorPartitionCount k₀ = 0 := colorPartitionCount_eq_zero_of_lt (by omega)
    have h2 : H₂.colorPartitionCount k₀ = 0 := colorPartitionCount_eq_zero_of_lt (by omega)
    rw [h1, h2, zero_mul, zero_mul] at hstrict
    exact lt_irrefl 0 hstrict
  have hk₀'_le : k₀' ≤ m := by omega
  have hpos0 : 0 < term k₀ k₀' := by
    have h1 : 0 < b1 k₀ * b2 k₀' - b2 k₀ * b1 k₀' := by
      have hcast : ((H₂.colorPartitionCount k₀ * H₁.colorPartitionCount k₀' : ℕ) : ℤ) <
          (H₁.colorPartitionCount k₀ * H₂.colorPartitionCount k₀' : ℕ) := Int.ofNat_lt.2 hstrict
      push_cast at hcast
      dsimp only [b1, b2]
      linarith
    have h2 : 0 < T k₀ * B k₀' - T k₀' * B k₀ := by
      have havg := avgColorCount_sum_top_strictMono G hk₀'
      rw [avgColorCount_lt_avgColorCount_iff] at havg
      have hcast :
          (((G ⊕g (⊤ : SimpleGraph (Fin k₀'))).graphicalTwoBell *
              (G ⊕g (⊤ : SimpleGraph (Fin k₀))).graphicalBell : ℕ) : ℤ) <
            ((G ⊕g (⊤ : SimpleGraph (Fin k₀))).graphicalTwoBell *
              (G ⊕g (⊤ : SimpleGraph (Fin k₀'))).graphicalBell : ℕ) :=
        Int.ofNat_lt.2 havg
      push_cast at hcast
      dsimp only [B, T]
      linarith
    exact mul_pos h1 h2
  have hsum_pos :
      0 < ∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1), term k k' :=
    Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun k' _ ↦ hterm_nonneg k k')
      ⟨k₀, Finset.mem_range.2 (Nat.lt_succ_of_le hk₀_le),
        Finset.sum_pos' (fun k' _ ↦ hterm_nonneg k₀ k')
          ⟨k₀', Finset.mem_range.2 (Nat.lt_succ_of_le hk₀'_le), hpos0⟩⟩
  rw [avgColorCount_lt_avgColorCount_iff]
  have hZ : ((G ⊕g H₂).graphicalTwoBell : ℤ) * (G ⊕g H₁).graphicalBell <
      ((G ⊕g H₁).graphicalTwoBell : ℤ) * (G ⊕g H₂).graphicalBell := by linarith
  exact_mod_cast hZ

/-- Linear-combination comparison criterion for $\mathcal{A}$ over any ordered field `𝕜`:
if $\mathcal{B}(G) = \mathcal{B}(H) + \sum_{i \in s} \alpha_i \mathcal{B}(F_i)$ and
$\mathcal{T}(G) = \mathcal{T}(H) + \sum_{i \in s} \alpha_i \mathcal{T}(F_i)$ with $s$ nonempty,
$\alpha_i > 0$, and $\mathcal{A}(F_i) < \mathcal{A}(H)$ for all $i \in s$, then
$\mathcal{A}(G) < \mathcal{A}(H)$. -/
theorem avgColorCount_lt_of_eq_add_sum {V W ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Finite V] [Finite W] {U : ι → Type*} [∀ i, Finite (U i)]
    {G : SimpleGraph V} {H : SimpleGraph W} {F : ∀ i, SimpleGraph (U i)}
    {s : Finset ι} {α : ι → 𝕜} (hα : ∀ i ∈ s, 0 < α i) (hne : s.Nonempty)
    (hB : (G.graphicalBell : 𝕜) =
      (H.graphicalBell : 𝕜) + ∑ i ∈ s, α i * ((F i).graphicalBell : 𝕜))
    (hT : (G.graphicalTwoBell : 𝕜) =
      (H.graphicalTwoBell : 𝕜) + ∑ i ∈ s, α i * ((F i).graphicalTwoBell : 𝕜))
    (hlt : ∀ i ∈ s, ((F i).avgColorCount : 𝕜) < (H.avgColorCount : 𝕜)) :
    G.avgColorCount < H.avgColorCount := by
  have hterm : ∀ i ∈ s,
      α i * ((F i).graphicalTwoBell : 𝕜) * (H.graphicalBell : 𝕜) <
        (H.graphicalTwoBell : 𝕜) * (α i * ((F i).graphicalBell : 𝕜)) := fun i hi ↦ by
    have hltQ : (F i).avgColorCount < H.avgColorCount := Rat.cast_lt.1 (hlt i hi)
    rw [avgColorCount_lt_avgColorCount_iff] at hltQ
    have hnat : ((F i).graphicalTwoBell : 𝕜) * (H.graphicalBell : 𝕜) <
        (H.graphicalTwoBell : 𝕜) * ((F i).graphicalBell : 𝕜) := by exact_mod_cast hltQ
    have hmul := mul_lt_mul_of_pos_left hnat (hα i hi)
    nlinarith
  have hsum_lt :
      ∑ i ∈ s, α i * ((F i).graphicalTwoBell : 𝕜) * (H.graphicalBell : 𝕜) <
        ∑ i ∈ s, (H.graphicalTwoBell : 𝕜) * (α i * ((F i).graphicalBell : 𝕜)) :=
    Finset.sum_lt_sum_of_nonempty hne hterm
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_lt
  have hcross : (G.graphicalTwoBell : 𝕜) * (H.graphicalBell : 𝕜) <
      (H.graphicalTwoBell : 𝕜) * (G.graphicalBell : 𝕜) := by
    rw [hB, hT]
    linarith
  rw [avgColorCount_lt_avgColorCount_iff]
  exact_mod_cast hcross

end Comparisons

section UniqueSum

variable {V W : Type*}

/-- Adding an isolated vertex shifts graphical Stirling numbers via the Stirling recurrence:
$S(G \oplus_g K_1, k + 1) = S(G, k) + (k + 1)\,S(G, k + 1)$. -/
theorem colorPartitionCount_sum_unique_succ [Finite V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (G ⊕g H).colorPartitionCount (k + 1) =
      G.colorPartitionCount k + (k + 1) * G.colorPartitionCount (k + 1) := by
  rw [colorPartitionCount_sum]
  have hH : ∀ m : ℕ, H.colorPartitionCount m = if m = 1 then 1 else 0 :=
    colorPartitionCount_unique H
  have hrow : ∀ i ∈ Finset.range (k + 2),
      ∑ j ∈ Finset.range (i + 1),
        Nat.choose i j * Nat.choose (k + 1 - j) (i - j) * (i - j)! *
          G.colorPartitionCount i * H.colorPartitionCount (k + 1 - j) =
        if i = k then G.colorPartitionCount k
        else if i = k + 1 then (k + 1) * G.colorPartitionCount (k + 1)
        else 0 := fun i hi ↦ by
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj_term : ∀ j ∈ Finset.range (i + 1),
        Nat.choose i j * Nat.choose (k + 1 - j) (i - j) * (i - j)! *
            G.colorPartitionCount i * H.colorPartitionCount (k + 1 - j) =
          if j = k then
            Nat.choose i k * Nat.choose 1 (i - k) * (i - k)! * G.colorPartitionCount i
          else 0 := fun j _ ↦ by
      rw [hH]
      split_ifs with h1 h2 h2
      · subst h2
        rw [show j + 1 - j = 1 by omega, mul_one]
      · omega
      · omega
      · exact Nat.mul_zero _
    rw [Finset.sum_congr rfl hj_term, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    rcases lt_or_ge i k with hik_lt | hik_ge
    · simp [hik_lt.ne, show i ≠ k + 1 by omega, show ¬ k < i + 1 by omega]
    · have hik_eq : i = k ∨ i = k + 1 := by omega
      rcases hik_eq with rfl | rfl
      · split_ifs <;> first | omega | simp
      · split_ifs <;> first | omega | simp [Nat.choose_succ_self_right]
  rw [Finset.sum_congr rfl hrow, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlo : ∑ i ∈ Finset.range k,
      (if i = k then G.colorPartitionCount k
       else if i = k + 1 then (k + 1) * G.colorPartitionCount (k + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hik : i < k := Finset.mem_range.1 hi
      simp [hik.ne, show i ≠ k + 1 by omega]
  rw [hlo]
  simp

/-- Adding an isolated vertex gives
$\mathcal{B}(G \oplus_g K_1) = \mathcal{B}(G) + \mathcal{T}(G)$. -/
theorem graphicalBell_sum_unique [Finite V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).graphicalBell = G.graphicalBell + G.graphicalTwoBell := by
  have : Nonempty (V ⊕ W) := ⟨Sum.inr default⟩
  rw [graphicalBell_eq_sum_colorPartitionCount, Nat.card_sum, Nat.card_unique (α := W),
    Finset.sum_range_succ' _ (Nat.card V + 1), colorPartitionCount_zero_of_nonempty, add_zero]
  simp_rw [colorPartitionCount_sum_unique_succ]
  rw [Finset.sum_add_distrib, ← graphicalBell_eq_sum_colorPartitionCount,
    graphicalTwoBell_eq_sum_mul_colorPartitionCount,
    Finset.sum_range_succ' (fun k ↦ k * G.colorPartitionCount k) (Nat.card V),
    zero_mul, add_zero]
  have hzero : G.colorPartitionCount (Nat.card V + 1) = 0 :=
    colorPartitionCount_eq_zero_of_lt (by omega)
  have hstep : ∑ x ∈ Finset.range (Nat.card V + 1), (x + 1) * G.colorPartitionCount (x + 1) =
      ∑ x ∈ Finset.range (Nat.card V), (x + 1) * G.colorPartitionCount (x + 1) := by
    rw [Finset.sum_range_succ, hzero, mul_zero, add_zero]
  rw [hstep]

end UniqueSum

end SimpleGraph
