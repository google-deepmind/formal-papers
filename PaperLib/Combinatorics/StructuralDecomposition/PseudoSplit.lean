module

public import PaperLib.Combinatorics.StructuralDecomposition.Split

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Pseudo-Split Graphs, Balanced Split Partitions, and Unbalanced Split Graphs

This module develops the structural theory of pseudo-split simple graphs (`IsPseudoSplit`),
pseudo-split `(A, B, C)` vertex partitions (`IsPseudoSplitPartition`), balanced split graphs
(`IsBalancedSplit`), and unbalanced split graphs (`IsUnbalancedSplit`) on canonical `SimpleGraph`
carriers:

1. **Pseudo-split graphs (`def:sd_pseudo_split_and_balanced`)**: `SimpleGraph.IsPseudoSplit`
   (`(2K₂, C₄)`-free simple graphs) on arbitrary vertex types `V`, with self-complementarity
   (`isPseudoSplit_compl`), hereditary closure (`Embedding.isPseudoSplit`, `IsPseudoSplit.induce`),
   isomorphism invariance (`Iso.isPseudoSplit_iff`), base cases (`isPseudoSplit_bot`,
   `isPseudoSplit_top`), and split containment (`IsSplit.isPseudoSplit`).
2. **Pseudo-split `(A, B, C)` partitions (`def:sd_pseudo_split_and_balanced`,
   `thm:sd_pseudo_split_partition`)**: `SimpleGraph.IsPseudoSplitPartition`, complement swap
   (`IsPseudoSplitPartition.compl`), isomorphism transport (`Iso.isPseudoSplitPartition_iff`),
   unconditional soundness (`IsPseudoSplitPartition.isPseudoSplit`), and the Blázsik–Hujter–Pluhár–
   Tuza / Maffray–Preissmann theorem (`isPseudoSplit_iff_exists_isPseudoSplitPartition`).
3. **Balanced and unbalanced split graphs (`def:sd_pseudo_split_and_balanced`,
   `thm:sd_balanced_split_trichotomy`)**: `SimpleGraph.IsBalancedSplit` and
   `SimpleGraph.IsUnbalancedSplit`, complement/isomorphism invariance, the Hammer–Simeone / Golumbic
   / Cheng–Collins–Trenk trichotomy (`isSplitPartition_trichotomy`,
   `isSplitPartition_trichotomy_exclusive`), uniqueness (`IsSplitPartition.eq_of_balanced`),
   cardinality laws (`isBalancedSplit_iff_natCard_eq`, `isUnbalancedSplit_iff_natCard_add_one_eq`),
   extremal unbalanced partitions, and `isPseudoSplit_and_not_isBalancedSplit_iff`.
4. **Concrete `[Nontrivial]` witnesses (`rem:sd_pseudo_split_witnesses`)**:
   `isPseudoSplit_cycleGraph_five`, `isBalancedSplit_pathGraph_four`,
   `isUnbalancedSplit_top_fin_two`, `not_isPseudoSplit_cycleGraph_four`, and
   `not_isPseudoSplit_twoK2Graph`.

## Main declarations

- `SimpleGraph.IsPseudoSplit`, `SimpleGraph.isPseudoSplit_compl`,
  `SimpleGraph.Embedding.isPseudoSplit`, `SimpleGraph.IsPseudoSplit.induce`,
  `SimpleGraph.Iso.isPseudoSplit_iff`, `SimpleGraph.IsSplit.isPseudoSplit`
- `SimpleGraph.IsPseudoSplitPartition`, `SimpleGraph.IsPseudoSplitPartition.compl`,
  `SimpleGraph.Iso.isPseudoSplitPartition_iff`, `SimpleGraph.IsPseudoSplitPartition.isPseudoSplit`,
  `SimpleGraph.isPseudoSplit_iff_exists_isPseudoSplitPartition`
- `SimpleGraph.IsBalancedSplit`, `SimpleGraph.IsUnbalancedSplit`,
  `SimpleGraph.isBalancedSplit_compl`, `SimpleGraph.isUnbalancedSplit_compl`,
  `SimpleGraph.Iso.isBalancedSplit_iff`, `SimpleGraph.Iso.isUnbalancedSplit_iff`
- `SimpleGraph.isSplitPartition_trichotomy`, `SimpleGraph.isSplitPartition_trichotomy_exclusive`,
  `SimpleGraph.IsSplitPartition.eq_of_balanced`, `SimpleGraph.isBalancedSplit_iff_natCard_eq`,
  `SimpleGraph.isUnbalancedSplit_iff_natCard_add_one_eq`,
  `SimpleGraph.IsUnbalancedSplit.exists_isSplitPartition_cliqueNum_sub_one`,
  `SimpleGraph.IsUnbalancedSplit.exists_isSplitPartition_indepNum_sub_one`,
  `SimpleGraph.isPseudoSplit_and_not_isBalancedSplit_iff`
- `SimpleGraph.isPseudoSplit_cycleGraph_five`, `SimpleGraph.isBalancedSplit_pathGraph_four`,
  `SimpleGraph.isUnbalancedSplit_top_fin_two`, `SimpleGraph.not_isPseudoSplit_cycleGraph_four`,
  `SimpleGraph.not_isPseudoSplit_twoK2Graph`

## References

* Hany Ibrahim, *Characterizations for split graphs and unbalanced split graphs*,
  arXiv:2107.10660 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section PrivateHelpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma disjoint_image_of_injective {f : V → W} (hf : f.Injective) {A B : Set V}
    (h : Disjoint A B) : Disjoint (f '' A) (f '' B) :=
  Set.disjoint_left.mpr fun _ ⟨_, ha, hae⟩ ⟨_, hb, hbe⟩ ↦
    h.notMem_of_mem_left ha (hf (hae.trans hbe.symm) ▸ hb)

private lemma Iso.isSplitPartition {K S : Set V} (e : G ≃g H) (h : G.IsSplitPartition K S) :
    H.IsSplitPartition (e '' K) (e '' S) := by
  rw [isSplitPartition_iff]
  refine ⟨disjoint_image_of_injective e.injective h.disjoint, ?_, ?_, ?_⟩
  · rw [← Set.image_union, h.union_eq_univ, Set.image_univ_of_surjective e.surjective]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact e.map_adj_iff.mpr (h.isClique hx hy (e.injective.ne_iff.mp hne))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact h.isIndepSet hx hy (e.injective.ne_iff.mp hne) (e.map_adj_iff.mp hadj)

private def mkEmbeddingOfRel {W : Type*} {H : SimpleGraph W} [DecidableRel H.Adj]
    (fn : W → V) (hinj : ∀ x y, fn x = fn y → x = y)
    (hrel : ∀ x y, (H.Adj x y → G.Adj (fn x) (fn y)) ∧ (¬ H.Adj x y → ¬ G.Adj (fn x) (fn y))) :
    H ↪g G where
  toFun := fn
  inj' := hinj
  map_rel_iff' {x y} := by
    by_cases h : H.Adj x y
    · exact iff_of_true ((hrel x y).1 h) h
    · exact iff_of_false ((hrel x y).2 h) h

private def twoK2GraphEmbeddingOfEdges {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) :
    twoK2Graph ↪g G :=
  let fn : Fin 2 ⊕ Fin 2 → V | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
  have hac_ne : a ≠ c := fun h ↦ had (h ▸ hcd)
  have had_ne : a ≠ d := fun h ↦ hac (h ▸ hcd.symm)
  have hbc_ne : b ≠ c := fun h ↦ hbd (h ▸ hcd)
  have hbd_ne : b ≠ d := fun h ↦ hbc (h ▸ hcd.symm)
  mkEmbeddingOfRel fn
    (by
      rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact hab.ne | exact hab.ne.symm | exact hcd.ne | exact hcd.ne.symm
          | exact hac_ne | exact hac_ne.symm | exact had_ne | exact had_ne.symm
          | exact hbc_ne | exact hbc_ne.symm | exact hbd_ne | exact hbd_ne.symm))
    (fun x y ↦ by
      have hba := hab.symm; have hdc := hcd.symm
      have hca : ¬ G.Adj c a := fun h ↦ hac h.symm; have hda : ¬ G.Adj d a := fun h ↦ had h.symm
      have hcb : ¬ G.Adj c b := fun h ↦ hbc h.symm; have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
      have haa := G.loopless.irrefl a; have hbb := G.loopless.irrefl b
      have hcc := G.loopless.irrefl c; have hdd := G.loopless.irrefl d
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> dsimp [fn] <;>
        first
          | exact ⟨fun _ ↦ by assumption, fun h ↦ absurd (by decide) h⟩
          | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by assumption⟩)

private def cycleFourEmbeddingOfEdges {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    cycleGraph 4 ↪g G :=
  let fn : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  mkEmbeddingOfRel fn
    (fun i j heq ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [fn] at heq <;>
        first | rfl | exact absurd heq (by first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact h30.ne | exact h30.ne.symm
          | exact hne02 | exact hne02.symm | exact hne13 | exact hne13.symm))
    (fun i j ↦ by
      have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm; have h03 := h30.symm
      have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
      have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
      have h00 := G.loopless.irrefl v₀; have h11 := G.loopless.irrefl v₁
      have h22 := G.loopless.irrefl v₂; have h33 := G.loopless.irrefl v₃
      fin_cases i <;> fin_cases j <;> dsimp [fn] <;>
        first
          | exact ⟨fun _ ↦ by assumption, fun h ↦ absurd (by decide) h⟩
          | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by assumption⟩)

end PrivateHelpers

section PseudoSplit

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Pseudo-split graphs and basic closure properties -/

/-- A simple graph `G` is *pseudo-split* if neither `twoK2Graph` nor `cycleGraph 4` embeds into `G`
as an induced subgraph. -/
def IsPseudoSplit (G : SimpleGraph V) : Prop :=
  IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G)

/-- Definitional expansion of `SimpleGraph.IsPseudoSplit`. -/
lemma isPseudoSplit_def (G : SimpleGraph V) :
    G.IsPseudoSplit = (IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G)) := rfl

-- `@[simp]` omitted on `isPseudoSplit_iff` so `isPseudoSplit_compl`, `isPseudoSplit_bot`, and
-- `isPseudoSplit_top` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsPseudoSplit`. -/
@[grind =]
theorem isPseudoSplit_iff :
    G.IsPseudoSplit ↔ IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) := Iff.rfl

/-- A pseudo-split graph contains no induced copy of `twoK2Graph`. -/
theorem IsPseudoSplit.isEmpty_twoK2Graph_embedding (hG : G.IsPseudoSplit) :
    IsEmpty (twoK2Graph ↪g G) := hG.1

/-- A pseudo-split graph contains no induced copy of `cycleGraph 4`. -/
theorem IsPseudoSplit.isEmpty_cycleGraph_four_embedding (hG : G.IsPseudoSplit) :
    IsEmpty (cycleGraph 4 ↪g G) := hG.2

/-- The complement `Gᶜ` of any pseudo-split graph `G` is pseudo-split. -/
theorem IsPseudoSplit.compl (hG : G.IsPseudoSplit) : Gᶜ.IsPseudoSplit := by
  refine ⟨?_, isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mp
      hG.isEmpty_twoK2Graph_embedding⟩
  rw [isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl, compl_compl]
  exact hG.isEmpty_cycleGraph_four_embedding

/-- `Gᶜ` is pseudo-split if and only if `G` is pseudo-split. -/
@[simp]
theorem isPseudoSplit_compl : Gᶜ.IsPseudoSplit ↔ G.IsPseudoSplit :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsPseudoSplit.compl⟩

/-- Pulling back along an induced graph embedding `H ↪g G` preserves pseudo-splitness. -/
theorem Embedding.isPseudoSplit (f : H ↪g G) (hG : G.IsPseudoSplit) : H.IsPseudoSplit :=
  ⟨⟨fun g ↦ hG.isEmpty_twoK2Graph_embedding.false (f.comp g)⟩,
    ⟨fun g ↦ hG.isEmpty_cycleGraph_four_embedding.false (f.comp g)⟩⟩

/-- Pseudo-splitness is hereditary: every induced subgraph `G.induce S` of a pseudo-split graph `G`
is pseudo-split. -/
theorem IsPseudoSplit.induce (hG : G.IsPseudoSplit) (S : Set V) : (G.induce S).IsPseudoSplit :=
  (Embedding.induce S).isPseudoSplit hG

/-- Pseudo-splitness is invariant under graph isomorphism. -/
theorem Iso.isPseudoSplit_iff (e : G ≃g H) : G.IsPseudoSplit ↔ H.IsPseudoSplit :=
  ⟨e.symm.toEmbedding.isPseudoSplit, e.toEmbedding.isPseudoSplit⟩

/-- Every split graph is pseudo-split. -/
theorem IsSplit.isPseudoSplit (hG : G.IsSplit) : G.IsPseudoSplit :=
  ⟨hG.isEmpty_twoK2Graph_embedding, hG.isEmpty_cycleGraph_four_embedding⟩

/-- The edgeless graph `⊥` on any vertex type is pseudo-split. -/
@[simp]
theorem isPseudoSplit_bot : (⊥ : SimpleGraph V).IsPseudoSplit := isSplit_bot.isPseudoSplit

/-- The complete graph `⊤` on any vertex type is pseudo-split. -/
@[simp]
theorem isPseudoSplit_top : (⊤ : SimpleGraph V).IsPseudoSplit := isSplit_top.isPseudoSplit

end PseudoSplit

section PseudoSplitPartition

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Pseudo-split `(A, B, C)` partitions and characterization -/

/-- A triple `(A, B, C)` of vertex subsets is a *pseudo-split partition* of `G` if `A`, `B`, `C`
pairwise partition `Set.univ`, `A` is a clique, `B` is an independent set, `C` is either empty or
induces a copy of `cycleGraph 5`, `A` is complete to `C`, and `B` is anti-complete to `C`. -/
def IsPseudoSplitPartition (G : SimpleGraph V) (A B C : Set V) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
    G.IsClique A ∧ G.IsIndepSet B ∧
    (C = ∅ ∨ Nonempty (G.induce C ≃g cycleGraph 5)) ∧
    (∀ a ∈ A, ∀ c ∈ C, G.Adj a c) ∧
    (∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c)

/-- Definitional expansion of `SimpleGraph.IsPseudoSplitPartition`. -/
lemma isPseudoSplitPartition_def (G : SimpleGraph V) (A B C : Set V) :
    G.IsPseudoSplitPartition A B C =
      (Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        G.IsClique A ∧ G.IsIndepSet B ∧
        (C = ∅ ∨ Nonempty (G.induce C ≃g cycleGraph 5)) ∧
        (∀ a ∈ A, ∀ c ∈ C, G.Adj a c) ∧
        (∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c)) := rfl

-- `@[simp]` omitted on `isPseudoSplitPartition_iff` so `isPseudoSplitPartition_compl_iff` stays
-- in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsPseudoSplitPartition`. -/
@[grind =]
theorem isPseudoSplitPartition_iff {A B C : Set V} :
    G.IsPseudoSplitPartition A B C ↔
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        G.IsClique A ∧ G.IsIndepSet B ∧
        (C = ∅ ∨ Nonempty (G.induce C ≃g cycleGraph 5)) ∧
        (∀ a ∈ A, ∀ c ∈ C, G.Adj a c) ∧
        (∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c) :=
  Iff.rfl

/-- In a pseudo-split partition `(A, B, C)`, `A` and `B` are disjoint. -/
theorem IsPseudoSplitPartition.disjoint_AB {A B C : Set V} (h : G.IsPseudoSplitPartition A B C) :
    Disjoint A B := h.1

/-- In a pseudo-split partition `(A, B, C)`, `A` and `C` are disjoint. -/
theorem IsPseudoSplitPartition.disjoint_AC {A B C : Set V} (h : G.IsPseudoSplitPartition A B C) :
    Disjoint A C := h.2.1

/-- In a pseudo-split partition `(A, B, C)`, `B` and `C` are disjoint. -/
theorem IsPseudoSplitPartition.disjoint_BC {A B C : Set V} (h : G.IsPseudoSplitPartition A B C) :
    Disjoint B C := h.2.2.1

/-- In a pseudo-split partition `(A, B, C)`, the union `A ∪ B ∪ C` equals `Set.univ`. -/
theorem IsPseudoSplitPartition.union_eq_univ {A B C : Set V} (h : G.IsPseudoSplitPartition A B C) :
    A ∪ B ∪ C = Set.univ := h.2.2.2.1

/-- The first part `A` of a pseudo-split partition `(A, B, C)` is a clique in `G`. -/
theorem IsPseudoSplitPartition.isClique {A B C : Set V} (h : G.IsPseudoSplitPartition A B C) :
    G.IsClique A := h.2.2.2.2.1

/-- The second part `B` of a pseudo-split partition `(A, B, C)` is an independent set in `G`. -/
theorem IsPseudoSplitPartition.isIndepSet {A B C : Set V} (h : G.IsPseudoSplitPartition A B C) :
    G.IsIndepSet B := h.2.2.2.2.2.1

/-- The third part `C` of a pseudo-split partition `(A, B, C)` is either empty or induces a graph
isomorphic to `cycleGraph 5`. -/
theorem IsPseudoSplitPartition.eq_empty_or_nonempty_iso {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) :
    C = ∅ ∨ Nonempty (G.induce C ≃g cycleGraph 5) := h.2.2.2.2.2.2.1

/-- Every vertex in `A` is adjacent to every vertex in `C` in a pseudo-split partition
`(A, B, C)`. -/
theorem IsPseudoSplitPartition.adj_AC {A B C : Set V} (h : G.IsPseudoSplitPartition A B C)
    {a c : V} (ha : a ∈ A) (hc : c ∈ C) : G.Adj a c := h.2.2.2.2.2.2.2.1 a ha c hc

/-- No vertex in `B` is adjacent to any vertex in `C` in a pseudo-split partition `(A, B, C)`. -/
theorem IsPseudoSplitPartition.not_adj_BC {A B C : Set V} (h : G.IsPseudoSplitPartition A B C)
    {b c : V} (hb : b ∈ B) (hc : c ∈ C) : ¬ G.Adj b c := h.2.2.2.2.2.2.2.2 b hb c hc

/-- Every vertex belongs to `A`, `B`, or `C` in a pseudo-split partition `(A, B, C)`. -/
theorem IsPseudoSplitPartition.mem_or_mem_or_mem {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) (v : V) : v ∈ A ∨ v ∈ B ∨ v ∈ C := by
  have hv : v ∈ A ∪ B ∪ C := h.union_eq_univ.symm ▸ Set.mem_univ v
  rcases hv with (hvA | hvB) | hvC
  · exact .inl hvA
  · exact .inr (.inl hvB)
  · exact .inr (.inr hvC)

/-- Every split partition `(K, S)` extends to the pseudo-split partition `(K, S, ∅)`. -/
theorem IsSplitPartition.isPseudoSplitPartition {K S : Set V} (h : G.IsSplitPartition K S) :
    G.IsPseudoSplitPartition K S ∅ := by
  rw [isPseudoSplitPartition_iff]
  refine ⟨h.disjoint, disjoint_bot_right, disjoint_bot_right, ?_, h.isClique, h.isIndepSet,
    .inl rfl, fun _ _ _ hc ↦ hc.elim, fun _ _ _ hc ↦ hc.elim⟩
  rw [Set.union_empty, h.union_eq_univ]

/-- Swapping `(A, B, C) ↦ (B, A, C)` sends a pseudo-split partition of `G` to a pseudo-split
partition of `Gᶜ`. -/
theorem IsPseudoSplitPartition.compl {A B C : Set V} (h : G.IsPseudoSplitPartition A B C) :
    Gᶜ.IsPseudoSplitPartition B A C := by
  rw [isPseudoSplitPartition_iff]
  refine ⟨h.disjoint_AB.symm, h.disjoint_BC, h.disjoint_AC, ?_,
    G.isClique_compl.mpr h.isIndepSet, G.isIndepSet_compl.mpr h.isClique, ?_, ?_, ?_⟩
  · rw [Set.union_comm B A, h.union_eq_univ]
  · rcases h.eq_empty_or_nonempty_iso with rfl | hC5
    · exact .inl rfl
    · obtain ⟨e⟩ := hC5
      rw [G.induce_compl C]
      exact .inr ⟨cycleGraphFiveIsoCompl.symm.comp e.compl⟩
  · exact fun b hb c hc ↦ ⟨h.disjoint_BC.ne_of_mem hb hc, h.not_adj_BC hb hc⟩
  · exact fun a ha c hc hadj ↦ hadj.2 (h.adj_AC ha hc)

/-- `(B, A, C)` is a pseudo-split partition of `Gᶜ` if and only if `(A, B, C)` is a pseudo-split
partition of `G`. -/
@[simp]
theorem isPseudoSplitPartition_compl_iff {A B C : Set V} :
    Gᶜ.IsPseudoSplitPartition B A C ↔ G.IsPseudoSplitPartition A B C :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsPseudoSplitPartition.compl⟩

/-- Pushing forward a pseudo-split partition `(A, B, C)` along a graph isomorphism `e : G ≃g H`
gives a pseudo-split partition `(e '' A, e '' B, e '' C)` of `H`. -/
theorem Iso.isPseudoSplitPartition (e : G ≃g H) {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) :
    H.IsPseudoSplitPartition (e '' A) (e '' B) (e '' C) := by
  rw [isPseudoSplitPartition_iff]
  refine ⟨disjoint_image_of_injective e.injective h.disjoint_AB,
    disjoint_image_of_injective e.injective h.disjoint_AC,
    disjoint_image_of_injective e.injective h.disjoint_BC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Set.image_union, ← Set.image_union, h.union_eq_univ,
      Set.image_univ_of_surjective e.surjective]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact e.map_adj_iff.mpr (h.isClique hx hy (e.injective.ne_iff.mp hne))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact h.isIndepSet hx hy (e.injective.ne_iff.mp hne) (e.map_adj_iff.mp hadj)
  · rcases h.eq_empty_or_nonempty_iso with rfl | hC5
    · exact .inl (Set.image_empty e)
    · obtain ⟨ec⟩ := hC5
      exact .inr ⟨ec.comp (e.induce (e.injective.injOn.bijOn_image)).symm⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
    exact e.map_adj_iff.mpr (h.adj_AC ha hc)
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hadj
    exact h.not_adj_BC hb hc (e.map_adj_iff.mp hadj)

/-- `(e '' A, e '' B, e '' C)` is a pseudo-split partition of `H` if and only if `(A, B, C)` is a
pseudo-split partition of `G`. -/
theorem Iso.isPseudoSplitPartition_iff (e : G ≃g H) {A B C : Set V} :
    H.IsPseudoSplitPartition (e '' A) (e '' B) (e '' C) ↔ G.IsPseudoSplitPartition A B C := by
  refine ⟨fun h ↦ ?_, e.isPseudoSplitPartition⟩
  have he : G.IsPseudoSplitPartition (e.symm '' (e '' A)) (e.symm '' (e '' B))
      (e.symm '' (e '' C)) :=
    e.symm.isPseudoSplitPartition h
  simpa only [Set.image_image, RelIso.symm_apply_apply, Set.image_id'] using he

/-- When `C = ∅`, any pseudo-split partition `(A, B, C)` restricts to a split partition
`(A, B)`. -/
theorem IsPseudoSplitPartition.isSplitPartition_of_eq_empty {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) (hC : C = ∅) : G.IsSplitPartition A B := by
  rw [isSplitPartition_iff]
  refine ⟨h.disjoint_AB, ?_, h.isClique, h.isIndepSet⟩
  have huniv := h.union_eq_univ
  rwa [hC, Set.union_empty] at huniv

/-- When `C = ∅`, a graph admitting a pseudo-split partition `(A, B, C)` is split. -/
theorem IsPseudoSplitPartition.isSplit_of_eq_empty {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) (hC : C = ∅) : G.IsSplit :=
  ⟨A, B, h.isSplitPartition_of_eq_empty hC⟩

/-- Any graph on an arbitrary (possibly infinite) vertex type admitting a pseudo-split partition
`(A, B, C)` excludes `cycleGraph 4` as an induced subgraph. -/
theorem IsPseudoSplitPartition.isEmpty_cycleGraph_four_embedding {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) : IsEmpty (cycleGraph 4 ↪g G) := by
  rcases h.eq_empty_or_nonempty_iso with rfl | hC5
  · exact (h.isSplit_of_eq_empty rfl).isEmpty_cycleGraph_four_embedding
  obtain ⟨e⟩ := hC5
  refine ⟨fun f ↦ ?_⟩
  have hnotA : ∀ i : Fin 4, f i ∉ A := by
    intro i hiA
    have hn02 : ¬ (cycleGraph 4).Adj i (i + 2) := by fin_cases i <;> decide
    have hnadj02 : ¬ G.Adj (f i) (f (i + 2)) := mt f.map_adj_iff.mp hn02
    have hne02 : f i ≠ f (i + 2) := f.injective.ne (by fin_cases i <;> decide)
    have hnA2 : f (i + 2) ∉ A := fun hA2 ↦ hnadj02 (h.isClique hiA hA2 hne02)
    have hnC2 : f (i + 2) ∉ C := fun hC2 ↦ hnadj02 (h.adj_AC hiA hC2)
    have hB2 : f (i + 2) ∈ B := ((h.mem_or_mem_or_mem _).resolve_left hnA2).resolve_right hnC2
    have memA_of_adj {j : Fin 4} (hadj : (cycleGraph 4).Adj (i + 2) j) : f j ∈ A := by
      have hgadj : G.Adj (f (i + 2)) (f j) := f.map_adj_iff.mpr hadj
      have hne : f (i + 2) ≠ f j := hgadj.ne
      have hnB : f j ∉ B := fun hBj ↦ h.isIndepSet hB2 hBj hne hgadj
      have hnC : f j ∉ C := fun hCj ↦ h.not_adj_BC hB2 hCj hgadj
      exact (h.mem_or_mem_or_mem _).resolve_right (not_or.mpr ⟨hnB, hnC⟩)
    have hadj21 : (cycleGraph 4).Adj (i + 2) (i + 1) := by fin_cases i <;> decide
    have hadj23 : (cycleGraph 4).Adj (i + 2) (i + 3) := by fin_cases i <;> decide
    have hne13 : i + 1 ≠ i + 3 := by fin_cases i <;> decide
    have hn13 : ¬ (cycleGraph 4).Adj (i + 1) (i + 3) := by fin_cases i <;> decide
    exact hn13 (f.map_adj_iff.mp (h.isClique (memA_of_adj hadj21) (memA_of_adj hadj23)
      (f.injective.ne hne13)))
  have hnotB : ∀ i : Fin 4, f i ∉ B := by
    intro i hiB
    have hadj : (cycleGraph 4).Adj i (i + 1) := by fin_cases i <;> decide
    have hgadj : G.Adj (f i) (f (i + 1)) := f.map_adj_iff.mpr hadj
    have hnB1 : f (i + 1) ∉ B := fun hB1 ↦ h.isIndepSet hiB hB1 hgadj.ne hgadj
    have hnC1 : f (i + 1) ∉ C := fun hC1 ↦ h.not_adj_BC hiB hC1 hgadj
    exact (h.mem_or_mem_or_mem (f (i + 1))).elim (hnotA (i + 1)) (fun hBC ↦ hBC.elim hnB1 hnC1)
  have hC : ∀ i : Fin 4, f i ∈ C := fun i ↦
    ((h.mem_or_mem_or_mem (f i)).resolve_left (hnotA i)).resolve_left (hnotB i)
  let fC : cycleGraph 4 ↪g G.induce C :=
    { toFun := fun i ↦ ⟨f i, hC i⟩
      inj' := fun _ _ heq ↦ f.injective (congrArg Subtype.val heq)
      map_rel_iff' := f.map_adj_iff }
  exact isEmpty_cycleGraph_four_embedding_cycleGraph_five.false (e.toEmbedding.comp fC)

/-- Any graph on an arbitrary (possibly infinite) vertex type admitting a pseudo-split partition
`(A, B, C)` excludes `twoK2Graph` as an induced subgraph. -/
theorem IsPseudoSplitPartition.isEmpty_twoK2Graph_embedding {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) : IsEmpty (twoK2Graph ↪g G) :=
  isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mpr
    h.compl.isEmpty_cycleGraph_four_embedding

/-- Every graph on an arbitrary (possibly infinite) vertex type admitting a pseudo-split partition
`(A, B, C)` is pseudo-split. -/
theorem IsPseudoSplitPartition.isPseudoSplit {A B C : Set V}
    (h : G.IsPseudoSplitPartition A B C) : G.IsPseudoSplit :=
  ⟨h.isEmpty_twoK2Graph_embedding, h.isEmpty_cycleGraph_four_embedding⟩

private lemma exists_isPseudoSplitPartition_of_embedding_cycleFive
    (hPS : G.IsPseudoSplit) (f : cycleGraph 5 ↪g G) :
    ∃ A B C : Set V, G.IsPseudoSplitPartition A B C := by
  have h2K2 := hPS.isEmpty_twoK2Graph_embedding
  have hC4 := hPS.isEmpty_cycleGraph_four_embedding
  let C : Set V := Set.range f
  let A : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, G.Adj x c}
  let B : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, ¬ G.Adj x c}
  have huniv_or : ∀ x ∉ C, (∀ i : Fin 5, G.Adj x (f i)) ∨ (∀ i : Fin 5, ¬ G.Adj x (f i)) := by
    intro x hxC
    by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨hnotAll, hnotNone⟩
    push Not at hnotAll hnotNone
    obtain ⟨j, hnj⟩ := hnotAll
    obtain ⟨i, hi⟩ := hnotNone
    have hex_step : ∃ k : Fin 5, G.Adj x (f k) ∧ ¬ G.Adj x (f (k + 1)) := by
      by_contra hno
      push Not at hno
      have h1 : G.Adj x (f (i + 1)) := hno i hi
      have h2 : G.Adj x (f (i + 2)) := by simpa [add_assoc] using hno (i + 1) h1
      have h3 : G.Adj x (f (i + 3)) := by simpa [add_assoc] using hno (i + 2) h2
      have h4 : G.Adj x (f (i + 4)) := by simpa [add_assoc] using hno (i + 3) h3
      have hreach : ∀ m : Fin 5, G.Adj x (f (i + m)) := fun m ↦ by
        fin_cases m <;> simp only [Fin.zero_eta, Fin.isValue, add_zero, Fin.reduceFinMk]
        exacts [hi, h1, h2, h3, h4]
      exact hnj (add_sub_cancel i j ▸ hreach (j - i))
    obtain ⟨k, hxk, hnxk1⟩ := hex_step
    let u : Fin 5 → V := fun m ↦ f (k + m)
    have hu_adj {a b : Fin 5} : G.Adj (u a) (u b) ↔ (cycleGraph 5).Adj a b := by
      rw [f.map_adj_iff, cycleGraph_adj, cycleGraph_adj, add_sub_add_left_eq_sub,
        add_sub_add_left_eq_sub]
    have hx_ne : ∀ m : Fin 5, x ≠ u m := fun m hm ↦ hxC ⟨k + m, hm.symm⟩
    have hx0 : G.Adj x (u 0) := by simpa [u] using hxk
    have hnx1 : ¬ G.Adj x (u 1) := by simpa [u] using hnxk1
    have hne02 : u 0 ≠ u 2 := f.injective.ne ((add_right_injective k).ne (by decide))
    have hne03 : u 0 ≠ u 3 := f.injective.ne ((add_right_injective k).ne (by decide))
    have h01 : G.Adj (u 0) (u 1) := hu_adj.mpr (by decide)
    have h12 : G.Adj (u 1) (u 2) := hu_adj.mpr (by decide)
    have h23 : G.Adj (u 2) (u 3) := hu_adj.mpr (by decide)
    have h43 : G.Adj (u 4) (u 3) := hu_adj.mpr (by decide)
    have h04 : G.Adj (u 0) (u 4) := hu_adj.mpr (by decide)
    have hn02 : ¬ G.Adj (u 0) (u 2) := mt hu_adj.mp (by decide)
    have hn03 : ¬ G.Adj (u 0) (u 3) := mt hu_adj.mp (by decide)
    have hn41 : ¬ G.Adj (u 4) (u 1) := mt hu_adj.mp (by decide)
    have hn42 : ¬ G.Adj (u 4) (u 2) := mt hu_adj.mp (by decide)
    by_cases hx2 : G.Adj x (u 2)
    · exact hC4.false (cycleFourEmbeddingOfEdges (hx_ne 1) hne02 hx0 h01 h12 hx2.symm hnx1 hn02)
    · by_cases hx3 : G.Adj x (u 3)
      · by_cases hx4 : G.Adj x (u 4)
        · exact h2K2.false (twoK2GraphEmbeddingOfEdges hx4 h12 hnx1 hx2 hn41 hn42)
        · exact hC4.false
            (cycleFourEmbeddingOfEdges (hx_ne 4) hne03 hx0 h04 h43 hx3.symm hx4 hn03)
      · exact h2K2.false (twoK2GraphEmbeddingOfEdges hx0 h23 hx2 hx3 hn02 hn03)
  refine ⟨A, B, C, ?_⟩
  rw [isPseudoSplitPartition_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, .inr ⟨f.isoInduceRange.symm⟩, fun _ ha _ hc ↦ ha.2 _ hc,
    fun _ hb _ hc ↦ hb.2 _ hc⟩
  · rw [Set.disjoint_left]; exact fun _ hxA hxB ↦ hxB.2 (f 0) ⟨0, rfl⟩ (hxA.2 (f 0) ⟨0, rfl⟩)
  · rw [Set.disjoint_left]; exact fun _ hxA hxC ↦ hxA.1 hxC
  · rw [Set.disjoint_left]; exact fun _ hxB hxC ↦ hxB.1 hxC
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hxC : x ∈ C
    · exact .inr hxC
    · rcases huniv_or x hxC with hall | hnone
      · exact .inl (.inl ⟨hxC, fun c ⟨i, hi⟩ ↦ hi ▸ hall i⟩)
      · exact .inl (.inr ⟨hxC, fun c ⟨i, hi⟩ ↦ hi ▸ hnone i⟩)
  · intro a₁ ha₁ a₂ ha₂ hne
    by_contra hadj
    have h0 : G.Adj a₁ (f 0) := ha₁.2 (f 0) ⟨0, rfl⟩
    have h2 : G.Adj a₂ (f 2) := ha₂.2 (f 2) ⟨2, rfl⟩
    have h1 : G.Adj (f 0) a₂ := (ha₂.2 (f 0) ⟨0, rfl⟩).symm
    have h3 : G.Adj (f 2) a₁ := (ha₁.2 (f 2) ⟨2, rfl⟩).symm
    have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have hn02 : ¬ G.Adj (f 0) (f 2) := mt f.map_adj_iff.mp (by decide)
    exact hC4.false (cycleFourEmbeddingOfEdges hne hne02 h0 h1 h2 h3 hadj hn02)
  · intro b₁ hb₁ b₂ hb₂ _ hadj
    have h01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
    exact h2K2.false (twoK2GraphEmbeddingOfEdges hadj h01
      (hb₁.2 (f 0) ⟨0, rfl⟩) (hb₁.2 (f 1) ⟨1, rfl⟩)
      (hb₂.2 (f 0) ⟨0, rfl⟩) (hb₂.2 (f 1) ⟨1, rfl⟩))

/-- **Blázsik–Hujter–Pluhár–Tuza / Maffray–Preissmann Characterization**: a finite simple graph `G`
is pseudo-split (`(2K₂, C₄)`-free) if and only if it admits a pseudo-split partition `(A, B, C)`. -/
theorem isPseudoSplit_iff_exists_isPseudoSplitPartition [Finite V] :
    G.IsPseudoSplit ↔ ∃ A B C : Set V, G.IsPseudoSplitPartition A B C := by
  refine ⟨fun hPS ↦ ?_, fun ⟨A, B, C, h⟩ ↦ h.isPseudoSplit⟩
  by_cases hC5 : IsEmpty (cycleGraph 5 ↪g G)
  · obtain ⟨K, S, hKS⟩ :=
      isSplit_iff_isEmpty_twoK2_c4_c5.mpr
        ⟨hPS.isEmpty_twoK2Graph_embedding, hPS.isEmpty_cycleGraph_four_embedding, hC5⟩
    exact ⟨K, S, ∅, hKS.isPseudoSplitPartition⟩
  · rw [not_isEmpty_iff] at hC5
    obtain ⟨f⟩ := hC5
    exact exists_isPseudoSplitPartition_of_embedding_cycleFive hPS f

end PseudoSplitPartition

section BalancedAndUnbalancedSplit

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Balanced split graphs, unbalanced split graphs, and trichotomy -/

/-- A simple graph `G` is *balanced split* if it admits a split partition `(K, S)` in which
`K.ncard = G.cliqueNum` and `S.ncard = G.indepNum`. -/
def IsBalancedSplit (G : SimpleGraph V) : Prop :=
  ∃ K S : Set V, G.IsSplitPartition K S ∧ K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum

/-- Definitional expansion of `SimpleGraph.IsBalancedSplit`. -/
lemma isBalancedSplit_def (G : SimpleGraph V) :
    G.IsBalancedSplit =
      (∃ K S : Set V, G.IsSplitPartition K S ∧ K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum) :=
  rfl

-- `@[simp]` omitted on `isBalancedSplit_iff` so `isBalancedSplit_compl` stays in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsBalancedSplit`. -/
@[grind =]
theorem isBalancedSplit_iff :
    G.IsBalancedSplit ↔
      ∃ K S : Set V, G.IsSplitPartition K S ∧ K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum :=
  Iff.rfl

/-- A simple graph `G` is *unbalanced split* if it is a split graph that is not balanced split. -/
def IsUnbalancedSplit (G : SimpleGraph V) : Prop :=
  G.IsSplit ∧ ¬ G.IsBalancedSplit

/-- Definitional expansion of `SimpleGraph.IsUnbalancedSplit`. -/
lemma isUnbalancedSplit_def (G : SimpleGraph V) :
    G.IsUnbalancedSplit = (G.IsSplit ∧ ¬ G.IsBalancedSplit) := rfl

-- `@[simp]` omitted on `isUnbalancedSplit_iff` so `isUnbalancedSplit_compl` stays in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsUnbalancedSplit`. -/
@[grind =]
theorem isUnbalancedSplit_iff :
    G.IsUnbalancedSplit ↔ G.IsSplit ∧ ¬ G.IsBalancedSplit := Iff.rfl

/-- Every balanced split graph is a split graph. -/
theorem IsBalancedSplit.isSplit (hG : G.IsBalancedSplit) : G.IsSplit :=
  let ⟨K, S, hKS, _⟩ := hG; ⟨K, S, hKS⟩

/-- Every unbalanced split graph is a split graph. -/
theorem IsUnbalancedSplit.isSplit (hG : G.IsUnbalancedSplit) : G.IsSplit := hG.1

/-- An unbalanced split graph is not balanced split. -/
theorem IsUnbalancedSplit.not_isBalancedSplit (hG : G.IsUnbalancedSplit) : ¬ G.IsBalancedSplit :=
  hG.2

/-- The complement `Gᶜ` of a balanced split graph is balanced split. -/
theorem IsBalancedSplit.compl (hG : G.IsBalancedSplit) : Gᶜ.IsBalancedSplit := by
  obtain ⟨K, S, hKS, hK, hS⟩ := hG
  exact ⟨S, K, hKS.compl, hS.trans G.cliqueNum_compl.symm, hK.trans G.indepNum_compl.symm⟩

/-- `Gᶜ` is balanced split if and only if `G` is balanced split. -/
@[simp]
theorem isBalancedSplit_compl : Gᶜ.IsBalancedSplit ↔ G.IsBalancedSplit :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsBalancedSplit.compl⟩

/-- The complement `Gᶜ` of an unbalanced split graph is unbalanced split. -/
theorem IsUnbalancedSplit.compl (hG : G.IsUnbalancedSplit) : Gᶜ.IsUnbalancedSplit :=
  ⟨hG.isSplit.compl, fun hc ↦ hG.not_isBalancedSplit (isBalancedSplit_compl.mp hc)⟩

/-- `Gᶜ` is unbalanced split if and only if `G` is unbalanced split. -/
@[simp]
theorem isUnbalancedSplit_compl : Gᶜ.IsUnbalancedSplit ↔ G.IsUnbalancedSplit :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsUnbalancedSplit.compl⟩

/-- Being balanced split is invariant under graph isomorphism. -/
theorem Iso.isBalancedSplit_iff (e : G ≃g H) : G.IsBalancedSplit ↔ H.IsBalancedSplit := by
  refine ⟨fun ⟨K, S, hKS, hK, hS⟩ ↦ ⟨e '' K, e '' S, e.isSplitPartition hKS, ?_, ?_⟩,
    fun ⟨K, S, hKS, hK, hS⟩ ↦ ⟨e.symm '' K, e.symm '' S, e.symm.isSplitPartition hKS, ?_, ?_⟩⟩
  · rw [Set.ncard_image_of_injective K e.injective, hK, cliqueNum_congr e]
  · rw [Set.ncard_image_of_injective S e.injective, hS, indepNum_congr e]
  · rw [Set.ncard_image_of_injective K e.symm.injective, hK, cliqueNum_congr e.symm]
  · rw [Set.ncard_image_of_injective S e.symm.injective, hS, indepNum_congr e.symm]

/-- Being unbalanced split is invariant under graph isomorphism. -/
theorem Iso.isUnbalancedSplit_iff (e : G ≃g H) : G.IsUnbalancedSplit ↔ H.IsUnbalancedSplit :=
  and_congr e.isSplit_iff e.isBalancedSplit_iff.not

private lemma isSplitPartition_ncard_add_ncard [Finite V] {K S : Set V}
    (h : G.IsSplitPartition K S) : K.ncard + S.ncard = Nat.card V := by
  rw [← Set.ncard_union_eq h.disjoint (Set.toFinite K) (Set.toFinite S), h.union_eq_univ,
    Set.ncard_univ]

private lemma ncard_inter_le_one_of_isClique_isIndepSet [Finite V] {A B : Set V}
    (hA : G.IsClique A) (hB : G.IsIndepSet B) : (A ∩ B).ncard ≤ 1 := by
  rw [Set.ncard_le_one (Set.toFinite _)]
  intro u hu v hv
  by_contra hne
  exact hB hu.2 hv.2 hne (hA hu.1 hv.1 hne)

private lemma isSplitPartition_maxClique_split [Finite V] {K S : Set V}
    (h : G.IsSplitPartition K S) {K' : Finset V} (hK' : G.IsNClique G.cliqueNum K') :
    (K' : Set V) \ S ⊆ K ∧ ((K' : Set V) ∩ S).ncard ≤ 1 ∧
      ((K' : Set V) ∩ S).ncard + ((K' : Set V) \ S).ncard = G.cliqueNum := by
  refine ⟨fun _ hx ↦ (h.mem_or_mem _).resolve_right hx.2,
    ncard_inter_le_one_of_isClique_isIndepSet hK'.isClique h.isIndepSet, ?_⟩
  rw [Set.ncard_inter_add_ncard_sdiff_eq_ncard (K' : Set V) S (Set.toFinite _),
    Set.ncard_coe_finset, hK'.card_eq]

private lemma ncard_le_cliqueNum [Finite V] {s : Set V} (hs : G.IsClique s) :
    s.ncard ≤ G.cliqueNum := by
  have hfin := Set.toFinite s
  have hcl : G.IsClique (hfin.toFinset : Set V) := by
    simpa [Set.Finite.coe_toFinset] using hs
  simpa [Set.ncard_eq_toFinset_card s hfin] using hcl.card_le_cliqueNum

private lemma ncard_le_indepNum [Finite V] {s : Set V} (hs : G.IsIndepSet s) :
    s.ncard ≤ G.indepNum := by
  simpa only [G.cliqueNum_compl] using ncard_le_cliqueNum (G.isClique_compl.mpr hs)

private lemma isSplitPartition_clique_bounds [Finite V] {K S : Set V}
    (h : G.IsSplitPartition K S) : K.ncard ≤ G.cliqueNum ∧ G.cliqueNum ≤ K.ncard + 1 := by
  obtain ⟨K', hK'⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨hsub, hinter, hsum⟩ := isSplitPartition_maxClique_split h hK'
  have hsdiff : ((K' : Set V) \ S).ncard ≤ K.ncard := Set.ncard_le_ncard hsub (Set.toFinite K)
  exact ⟨ncard_le_cliqueNum h.isClique, by omega⟩

private lemma isSplitPartition_indep_bounds [Finite V] {K S : Set V}
    (h : G.IsSplitPartition K S) : S.ncard ≤ G.indepNum ∧ G.indepNum ≤ S.ncard + 1 := by
  simpa only [cliqueNum_compl] using isSplitPartition_clique_bounds h.compl

private lemma isSplitPartition_exists_mem_of_cliqueNum_eq_add_one [Finite V] {K S : Set V}
    (h : G.IsSplitPartition K S) (hK : K.ncard + 1 = G.cliqueNum) :
    ∃ K' : Finset V, G.IsNClique G.cliqueNum K' ∧ K ⊆ (K' : Set V) ∧
      ∃ s₀ ∈ S, s₀ ∈ K' := by
  obtain ⟨K', hK'⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨hsub, hinter, hsum⟩ := isSplitPartition_maxClique_split h hK'
  have hsdiff : ((K' : Set V) \ S).ncard ≤ K.ncard := Set.ncard_le_ncard hsub (Set.toFinite K)
  have hK_eq : (K' : Set V) \ S = K :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite K)
  obtain ⟨s₀, hs₀⟩ := (Set.ncard_pos (Set.toFinite ((K' : Set V) ∩ S))).mp (by omega)
  exact ⟨K', hK', hK_eq ▸ Set.sdiff_subset, s₀, hs₀.2, hs₀.1⟩

private lemma isSplitPartition_exists_mem_of_indepNum_eq_add_one [Finite V] {K S : Set V}
    (h : G.IsSplitPartition K S) (hS : S.ncard + 1 = G.indepNum) :
    ∃ S' : Finset V, G.IsNIndepSet G.indepNum S' ∧ S ⊆ (S' : Set V) ∧
      ∃ k₀ ∈ K, k₀ ∈ S' := by
  obtain ⟨S', hS', hsub, k₀, hk₀K, hk₀S'⟩ :=
    isSplitPartition_exists_mem_of_cliqueNum_eq_add_one h.compl
      (hS.trans G.cliqueNum_compl.symm)
  rw [G.cliqueNum_compl] at hS'
  exact ⟨S', G.isNClique_compl.mp hS', hsub, k₀, hk₀K, hk₀S'⟩

/-- **Hammer–Simeone / Golumbic / Cheng–Collins–Trenk Trichotomy**: for any split partition `(K, S)`
of a finite simple graph `G`, either `|K| = ω(G)` and `|S| = α(G)`, or `|K| + 1 = ω(G)` and
`|S| = α(G)`, or `|K| = ω(G)` and `|S| + 1 = α(G)`. -/
theorem isSplitPartition_trichotomy [Finite V] {K S : Set V} (h : G.IsSplitPartition K S) :
    (K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum) ∨
      (K.ncard + 1 = G.cliqueNum ∧ S.ncard = G.indepNum) ∨
      (K.ncard = G.cliqueNum ∧ S.ncard + 1 = G.indepNum) := by
  have hKb := isSplitPartition_clique_bounds h
  have hSb := isSplitPartition_indep_bounds h
  have hnot_both : ¬ (K.ncard + 1 = G.cliqueNum ∧ S.ncard + 1 = G.indepNum) := by
    rintro ⟨hK, hS⟩
    obtain ⟨K', hK', hKK', s₀, hs₀S, hs₀K'⟩ :=
      isSplitPartition_exists_mem_of_cliqueNum_eq_add_one h hK
    obtain ⟨S', hS', hSS', k₀, hk₀K, hk₀S'⟩ :=
      isSplitPartition_exists_mem_of_indepNum_eq_add_one h hS
    have hne : k₀ ≠ s₀ := h.disjoint.ne_of_mem hk₀K hs₀S
    exact hS'.isIndepSet hk₀S' (hSS' hs₀S) hne (hK'.isClique (hKK' hk₀K) hs₀K' hne)
  omega

/-- Mutual exclusivity of the three cases in `SimpleGraph.isSplitPartition_trichotomy`: no two of
the three cardinality relations can hold simultaneously. -/
theorem isSplitPartition_trichotomy_exclusive (G : SimpleGraph V) (K S : Set V) :
    (¬ ((K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum) ∧
          (K.ncard + 1 = G.cliqueNum ∧ S.ncard = G.indepNum))) ∧
      (¬ ((K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum) ∧
            (K.ncard = G.cliqueNum ∧ S.ncard + 1 = G.indepNum))) ∧
      (¬ ((K.ncard + 1 = G.cliqueNum ∧ S.ncard = G.indepNum) ∧
            (K.ncard = G.cliqueNum ∧ S.ncard + 1 = G.indepNum))) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> omega

private lemma isSplitPartition_sdiff_eq_inter {K₁ K₂ S₂ : Set V}
    (h₂ : G.IsSplitPartition K₂ S₂) : K₁ \ K₂ = K₁ ∩ S₂ := by
  ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]
  exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, (h₂.mem_or_mem x).resolve_left hx2⟩,
    fun ⟨hx1, hxS2⟩ ↦ ⟨hx1, fun hx2 ↦ h₂.disjoint.notMem_of_mem_left hx2 hxS2⟩⟩

/-- **Uniqueness of Balanced Split Partitions**: on a finite vertex type `V`, if `(K₁, S₁)` is a
balanced split partition of `G` (`K₁.ncard = G.cliqueNum` and `S₁.ncard = G.indepNum`), then any
split partition `(K₂, S₂)` of `G` equals `(K₁, S₁)`. -/
theorem IsSplitPartition.eq_of_balanced [Finite V] {K₁ S₁ K₂ S₂ : Set V}
    (h₁ : G.IsSplitPartition K₁ S₁) (h₂ : G.IsSplitPartition K₂ S₂)
    (hK₁ : K₁.ncard = G.cliqueNum) (hS₁ : S₁.ncard = G.indepNum) :
    K₁ = K₂ ∧ S₁ = S₂ := by
  have hsum1 := isSplitPartition_ncard_add_ncard h₁
  have hsum2 := isSplitPartition_ncard_add_ncard h₂
  have hKb2 := isSplitPartition_clique_bounds h₂
  have hSb2 := isSplitPartition_indep_bounds h₂
  have hK₂ : K₂.ncard = G.cliqueNum := by omega
  have hS₂ : S₂.ncard = G.indepNum := by omega
  have hsdiff1 : K₁ \ K₂ = K₁ ∩ S₂ := isSplitPartition_sdiff_eq_inter h₂
  have hsdiff2 : K₂ \ K₁ = K₂ ∩ S₁ := isSplitPartition_sdiff_eq_inter h₁
  have hcard1_le : (K₁ \ K₂).ncard ≤ 1 :=
    hsdiff1 ▸ ncard_inter_le_one_of_isClique_isIndepSet h₁.isClique h₂.isIndepSet
  have hcard2_le : (K₂ \ K₁).ncard ≤ 1 :=
    hsdiff2 ▸ ncard_inter_le_one_of_isClique_isIndepSet h₂.isClique h₁.isIndepSet
  have hsplit1 : (K₁ ∩ K₂).ncard + (K₁ \ K₂).ncard = K₁.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard K₁ K₂ (Set.toFinite _)
  have hsplit2 : (K₁ ∩ K₂).ncard + (K₂ \ K₁).ncard = K₂.ncard := by
    rw [Set.inter_comm K₁ K₂]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard K₂ K₁ (Set.toFinite _)
  have hKeq : K₁ = K₂ := by
    by_contra hne
    have hpos : 0 < (K₁ \ K₂).ncard := by
      by_contra hz
      have hzero : (K₁ \ K₂).ncard = 0 := by omega
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty] at hzero
      exact hne (Set.eq_of_subset_of_ncard_le hzero (by omega) (Set.toFinite _))
    have h1 : (K₁ \ K₂).ncard = 1 := by omega
    have h2 : (K₂ \ K₁).ncard = 1 := by omega
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite (K₁ \ K₂))).mp (by omega)
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite (K₂ \ K₁))).mp (by omega)
    have hdiff2_eq : K₂ \ K₁ = {y} :=
      (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hy)
        (by simp [h2]) (Set.toFinite _)).symm
    have hxS₂ : x ∈ S₂ := (hsdiff1 ▸ hx).2
    by_cases hadj : G.Adj x y
    · have hcl : G.IsClique (insert x K₂) := by
        rw [isClique_insert_of_notMem hx.2]
        refine ⟨h₂.isClique, fun z hz ↦ ?_⟩
        by_cases hz1 : z ∈ K₁
        · exact h₁.isClique hx.1 hz1 fun hxz ↦ hx.2 (hxz ▸ hz)
        · have hzy : z = y := by rw [← Set.mem_singleton_iff, ← hdiff2_eq]; exact ⟨hz, hz1⟩
          exact hzy ▸ hadj
      have hle := ncard_le_cliqueNum hcl
      rw [Set.ncard_insert_of_notMem hx.2 (Set.toFinite K₂), hK₂] at hle
      omega
    · have hxnotS₁ : x ∉ S₁ := h₁.disjoint.notMem_of_mem_left hx.1
      have hind : G.IsIndepSet (insert x S₁) := by
        rw [← G.isClique_compl, isClique_insert_of_notMem hxnotS₁]
        refine ⟨G.isClique_compl.mpr h₁.isIndepSet, fun z hz ↦ ?_⟩
        rw [compl_adj]
        have hxz : x ≠ z := fun h ↦ hxnotS₁ (h ▸ hz)
        refine ⟨hxz, ?_⟩
        by_cases hz2 : z ∈ S₂
        · exact h₂.isIndepSet hxS₂ hz2 hxz
        · have hzK2 : z ∈ K₂ := (h₂.mem_or_mem z).resolve_right hz2
          have hzy : z = y := by
            rw [← Set.mem_singleton_iff, ← hdiff2_eq]
            exact ⟨hzK2, h₁.disjoint.notMem_of_mem_right hz⟩
          exact hzy ▸ hadj
      have hle := ncard_le_indepNum hind
      rw [Set.ncard_insert_of_notMem hxnotS₁ (Set.toFinite S₁), hS₁] at hle
      omega
  exact ⟨hKeq, by rw [h₁.eq_compl_right, h₂.eq_compl_right, hKeq]⟩

/-- On a finite vertex type `V`, `G` is balanced split if and only if `G` is split and
`Nat.card V = G.cliqueNum + G.indepNum`. -/
theorem isBalancedSplit_iff_natCard_eq [Finite V] :
    G.IsBalancedSplit ↔ G.IsSplit ∧ Nat.card V = G.cliqueNum + G.indepNum := by
  refine ⟨fun ⟨K, S, hKS, hK, hS⟩ ↦ ⟨⟨K, S, hKS⟩, ?_⟩, fun ⟨⟨K, S, hKS⟩, hcard⟩ ↦ ?_⟩
  · rw [← isSplitPartition_ncard_add_ncard hKS, hK, hS]
  · have hsum := isSplitPartition_ncard_add_ncard hKS
    rcases isSplitPartition_trichotomy hKS with ⟨hK, hS⟩ | ⟨hK, hS⟩ | ⟨hK, hS⟩ <;>
      [exact ⟨K, S, hKS, hK, hS⟩; omega; omega]

/-- On a finite vertex type `V`, `G` is unbalanced split if and only if `G` is split and
`Nat.card V + 1 = G.cliqueNum + G.indepNum`. -/
theorem isUnbalancedSplit_iff_natCard_add_one_eq [Finite V] :
    G.IsUnbalancedSplit ↔ G.IsSplit ∧ Nat.card V + 1 = G.cliqueNum + G.indepNum := by
  rw [isUnbalancedSplit_iff, isBalancedSplit_iff_natCard_eq]
  refine ⟨fun ⟨⟨K, S, hKS⟩, hnot⟩ ↦ ⟨⟨K, S, hKS⟩, ?_⟩, fun ⟨hsplit, hcard⟩ ↦ ⟨hsplit, by omega⟩⟩
  have hsum := isSplitPartition_ncard_add_ncard hKS
  rcases isSplitPartition_trichotomy hKS with ⟨hK, hS⟩ | ⟨hK, hS⟩ | ⟨hK, hS⟩ <;>
    [exact (hnot ⟨⟨K, S, hKS⟩, by omega⟩).elim; omega; omega]

/-- Every finite unbalanced split graph admits a split partition `(K, S)` with
`K.ncard + 1 = G.cliqueNum` and `S.ncard = G.indepNum`. -/
theorem IsUnbalancedSplit.exists_isSplitPartition_cliqueNum_sub_one [Finite V]
    (hG : G.IsUnbalancedSplit) :
    ∃ K S : Set V, G.IsSplitPartition K S ∧ K.ncard + 1 = G.cliqueNum ∧ S.ncard = G.indepNum := by
  obtain ⟨K, S, hKS⟩ := hG.isSplit
  rcases isSplitPartition_trichotomy hKS with ⟨hK, hS⟩ | ⟨hK, hS⟩ | ⟨hK, hS⟩
  · exact (hG.not_isBalancedSplit ⟨K, S, hKS, hK, hS⟩).elim
  · exact ⟨K, S, hKS, hK, hS⟩
  · obtain ⟨S', hS', hSS', k₀, hk₀K, hk₀S'⟩ :=
      isSplitPartition_exists_mem_of_indepNum_eq_add_one hKS hS
    have hk₀notS : k₀ ∉ S := hKS.disjoint.notMem_of_mem_left hk₀K
    have hS'_eq : (S' : Set V) = insert k₀ S := by
      refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hk₀S' hSS') ?_
        (Set.toFinite (S' : Set V))).symm
      rw [Set.ncard_coe_finset, hS'.card_eq, Set.ncard_insert_of_notMem hk₀notS (Set.toFinite S),
        hS]
    refine ⟨K \ {k₀}, insert k₀ S, ?_, ?_, ?_⟩
    · rw [isSplitPartition_iff]
      refine ⟨?_, ?_, hKS.isClique.subset Set.sdiff_subset, hS'_eq ▸ hS'.isIndepSet⟩
      · rw [Set.disjoint_insert_right]
        exact ⟨fun h ↦ h.2 rfl, hKS.disjoint.mono_left Set.sdiff_subset⟩
      · ext v
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
          Set.mem_univ, iff_true]
        rcases hKS.mem_or_mem v with hvK | hvS
        · by_cases hvk : v = k₀
          · exact .inr (.inl hvk)
          · exact .inl ⟨hvK, hvk⟩
        · exact .inr (.inr hvS)
    · have hcardK := Set.ncard_sdiff_singleton_add_one hk₀K (Set.toFinite K)
      omega
    · rw [← hS'_eq, Set.ncard_coe_finset, hS'.card_eq]

/-- Every finite unbalanced split graph admits a split partition `(K, S)` with
`K.ncard = G.cliqueNum` and `S.ncard + 1 = G.indepNum`. -/
theorem IsUnbalancedSplit.exists_isSplitPartition_indepNum_sub_one [Finite V]
    (hG : G.IsUnbalancedSplit) :
    ∃ K S : Set V, G.IsSplitPartition K S ∧ K.ncard = G.cliqueNum ∧ S.ncard + 1 = G.indepNum := by
  obtain ⟨S, K, hSK, hS, hK⟩ := hG.compl.exists_isSplitPartition_cliqueNum_sub_one
  rw [G.cliqueNum_compl] at hS
  rw [G.indepNum_compl] at hK
  exact ⟨K, S, compl_compl G ▸ hSK.compl, hK, hS⟩

/-- A finite pseudo-split graph fails to be balanced split if and only if either it is unbalanced
split or it admits a pseudo-split partition `(A, B, C)` whose core `C` induces `cycleGraph 5`. -/
theorem isPseudoSplit_and_not_isBalancedSplit_iff [Finite V] :
    (G.IsPseudoSplit ∧ ¬ G.IsBalancedSplit) ↔
      G.IsUnbalancedSplit ∨ ∃ A B C : Set V,
        G.IsPseudoSplitPartition A B C ∧ Nonempty (G.induce C ≃g cycleGraph 5) := by
  refine ⟨fun ⟨hPS, hnb⟩ ↦ ?_, ?_⟩
  · obtain ⟨A, B, C, hABC⟩ := isPseudoSplit_iff_exists_isPseudoSplitPartition.mp hPS
    rcases hABC.eq_empty_or_nonempty_iso with rfl | hC5
    · exact .inl ⟨hABC.isSplit_of_eq_empty rfl, hnb⟩
    · exact .inr ⟨A, B, C, hABC, hC5⟩
  · rintro (hU | ⟨A, B, C, hABC, ⟨e⟩⟩)
    · exact ⟨hU.isSplit.isPseudoSplit, hU.not_isBalancedSplit⟩
    · refine ⟨hABC.isPseudoSplit, fun hbal ↦ ?_⟩
      exact hbal.isSplit.isEmpty_cycleGraph_five_embedding.false
        ((Embedding.induce C).comp e.symm.toEmbedding)

end BalancedAndUnbalancedSplit

section Witnesses

/-! ### Concrete `[Nontrivial]` separation witnesses -/

/-- `(∅, ∅, Set.univ)` is a pseudo-split partition of `cycleGraph 5`. -/
theorem isPseudoSplitPartition_cycleGraph_five :
    (cycleGraph 5).IsPseudoSplitPartition ∅ ∅ Set.univ := by
  rw [isPseudoSplitPartition_iff]
  exact ⟨disjoint_bot_left, disjoint_bot_left, disjoint_bot_left, by simp, isClique_empty,
    Set.pairwise_empty _, .inr ⟨induceUnivIso _⟩, fun _ hx _ _ ↦ hx.elim,
    fun _ hx _ _ ↦ hx.elim⟩

/-- The `5`-cycle `cycleGraph 5` is pseudo-split (witnessing strict containment of split graphs
inside pseudo-split graphs). -/
theorem isPseudoSplit_cycleGraph_five : (cycleGraph 5).IsPseudoSplit :=
  ⟨isEmpty_twoK2Graph_embedding_cycleGraph_five, isEmpty_cycleGraph_four_embedding_cycleGraph_five⟩

/-- The `5`-cycle `cycleGraph 5` is not balanced split. -/
theorem not_isBalancedSplit_cycleGraph_five : ¬ (cycleGraph 5).IsBalancedSplit :=
  fun h ↦ not_isSplit_cycleGraph_five h.isSplit

private def pathGraphFourComplIso : pathGraph 4 ≃g (pathGraph 4)ᶜ where
  toFun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  invFun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- The `4`-vertex path graph `pathGraph 4` is balanced split (`|K| = ω = 2`, `|S| = α = 2`). -/
theorem isBalancedSplit_pathGraph_four : (pathGraph 4).IsBalancedSplit := by
  have hcl : (pathGraph 4).cliqueNum = 2 := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := (pathGraph 4).exists_isNClique_cliqueNum
      rw [← hs.card_eq]
      by_contra! hgt
      obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      have hadj1 : (pathGraph 4).Adj a b := hs.isClique (hts (by simp)) (hts (by simp)) hab
      have hadj2 : (pathGraph 4).Adj a c := hs.isClique (hts (by simp)) (hts (by simp)) hac
      have hadj3 : (pathGraph 4).Adj b c := hs.isClique (hts (by simp)) (hts (by simp)) hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [pathGraph_adj]
    · have h2 : (pathGraph 4).IsClique (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
      simpa using h2.card_le_cliqueNum
  have hind : (pathGraph 4).indepNum = 2 := by
    rw [← (pathGraph 4).cliqueNum_compl, ← cliqueNum_congr pathGraphFourComplIso, hcl]
  refine ⟨{1, 2}, {0, 3}, isSplitPartition_pathGraph_four, ?_, ?_⟩
  · rw [hcl]; exact Set.ncard_pair (by decide)
  · rw [hind]; exact Set.ncard_pair (by decide)

/-- The complete graph `K₂` (`(⊤ : SimpleGraph (Fin 2))`) is unbalanced split. -/
theorem isUnbalancedSplit_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsUnbalancedSplit := by
  rw [isUnbalancedSplit_iff_natCard_add_one_eq]
  refine ⟨isSplit_top, ?_⟩
  rw [cliqueNum_top, ← cliqueNum_compl, compl_top, cliqueNum_bot]

/-- The `4`-cycle `cycleGraph 4` is not pseudo-split (witnessing necessity of excluding `C₄`). -/
theorem not_isPseudoSplit_cycleGraph_four : ¬ (cycleGraph 4).IsPseudoSplit :=
  fun h ↦ h.isEmpty_cycleGraph_four_embedding.false Embedding.refl

/-- The disjoint-edge graph `twoK2Graph` is not pseudo-split (witnessing necessity of excluding
`2K₂`). -/
theorem not_isPseudoSplit_twoK2Graph : ¬ twoK2Graph.IsPseudoSplit :=
  fun h ↦ h.isEmpty_twoK2Graph_embedding.false Embedding.refl

end Witnesses

end SimpleGraph
