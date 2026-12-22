module

public import PaperLib.Combinatorics.Digraph.QuasiTransitive.Decomposition
public import PaperLib.Combinatorics.Digraph.WeaklyQuasiTransitive.Defs

import Mathlib.Tactic.FinCases

/-!
# Modular Decomposition and Generative Characterization of Weakly Quasi-Transitive Digraphs

This module establishes the modular decomposition and inductive generative characterization of
finite weakly quasi-transitive digraphs (`Digraph.IsWeaklyQuasiTransitive`):

1. **Generative class (`Digraph.WeaklyQuasiTransitiveGen`, $\mathcal{W}$)**:
   the smallest class of digraphs (on arbitrary vertex types) containing all transitive oriented
   graphs, all semicomplete digraphs, and all symmetric digraphs, and closed under unconditional
   generalized digraph substitution `D.subst H` and digraph isomorphism `D.Iso E`; unconditional
   soundness (`WeaklyQuasiTransitiveGen.isWeaklyQuasiTransitive`), inclusion of
   `QuasiTransitiveGen` and extended semicomplete digraphs, arc-reversal and isomorphism closure,
   and empty/complete/subsingleton base cases.
2. **Nontrivial module theorem (`IsWeaklyQuasiTransitive.exists_isNontrivialModule`)**:
   every weakly quasi-transitive digraph (on an arbitrary, possibly infinite, vertex type) that is
   neither quasi-transitive nor symmetric (without requiring looplessness) admits a nontrivial
   module `S : Set V`, constructed across four regimes (`M₁` complement component inside the
   symmetric neighborhood, `M₂` and `M₄` oriented-path components of
   `D.asymPart.toSimpleGraphInclusive`, and `M₃` inductive closure).
3. **Finite characterization (`weaklyQuasiTransitiveGen_iff_isWeaklyQuasiTransitive`)**:
   on finite vertex types, a digraph belongs to `WeaklyQuasiTransitiveGen` if and only if it is
   weakly quasi-transitive, proved via `moduleContractIso` and strong vertex-count induction,
   together with concrete finite separation witnesses (`wqtStrictFinFive`, `cycleGraph 5`, and
   `directedCycle 4`).

## Main declarations

- `Digraph.WeaklyQuasiTransitiveGen`
- `Digraph.WeaklyQuasiTransitiveGen.isWeaklyQuasiTransitive`,
  `Digraph.QuasiTransitiveGen.weaklyQuasiTransitiveGen`,
  `Digraph.WeaklyQuasiTransitiveGen.reverse`, `Digraph.weaklyQuasiTransitiveGen_reverse_iff`,
  `Digraph.Iso.weaklyQuasiTransitiveGen_iff`
- `Digraph.IsTransitiveOriented.weaklyQuasiTransitiveGen`,
  `Digraph.IsSemicomplete.weaklyQuasiTransitiveGen`,
  `Digraph.IsSymmetric.weaklyQuasiTransitiveGen`,
  `Digraph.IsExtendedSemicomplete.weaklyQuasiTransitiveGen`,
  `Digraph.weaklyQuasiTransitiveGen_bot`, `Digraph.weaklyQuasiTransitiveGen_top`,
  `Digraph.weaklyQuasiTransitiveGen_of_subsingleton`
- `Digraph.IsWeaklyQuasiTransitive.exists_isNontrivialModule`
- `Digraph.IsWeaklyQuasiTransitive.weaklyQuasiTransitiveGen`,
  `Digraph.weaklyQuasiTransitiveGen_iff_isWeaklyQuasiTransitive`,
  `Digraph.exists_wqt_decomposition_witnesses`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation
open scoped Digraph

namespace Digraph

/-! ### 1. Inductive Class `WeaklyQuasiTransitiveGen` and Soundness -/

section WeaklyQuasiTransitiveGen
universe u
variable {V : Type u}

/-- The generative class `WeaklyQuasiTransitiveGen` ($\mathcal{W}$) of digraphs obtained from
transitive oriented graphs, semicomplete digraphs, and symmetric digraphs by closing under
unconditional generalized digraph substitution `D.subst H` and digraph isomorphism `D.Iso E`. -/
inductive WeaklyQuasiTransitiveGen : ∀ {V : Type u}, Digraph V → Prop
  | of_isTransitiveOriented {V : Type u} {D : Digraph V} (h : D.IsTransitiveOriented) :
      WeaklyQuasiTransitiveGen D
  | of_isSemicomplete {V : Type u} {D : Digraph V} (h : D.IsSemicomplete) :
      WeaklyQuasiTransitiveGen D
  | of_isSymmetric {V : Type u} {D : Digraph V} (h : D.IsSymmetric) :
      WeaklyQuasiTransitiveGen D
  | subst {I : Type u} {W : I → Type u} {D : Digraph I} {H : ∀ i, Digraph (W i)}
      (hD : WeaklyQuasiTransitiveGen D) (hH : ∀ i, WeaklyQuasiTransitiveGen (H i)) :
      WeaklyQuasiTransitiveGen (D.subst H)
  | of_iso {V W : Type u} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
      (hD : WeaklyQuasiTransitiveGen D) : WeaklyQuasiTransitiveGen E

/-- Every digraph in `Digraph.WeaklyQuasiTransitiveGen` is weakly quasi-transitive (on arbitrary,
possibly infinite, vertex types). -/
theorem WeaklyQuasiTransitiveGen.isWeaklyQuasiTransitive {D : Digraph V}
    (h : WeaklyQuasiTransitiveGen D) : D.IsWeaklyQuasiTransitive := by
  induction h with
  | of_isTransitiveOriented h => exact h.isWeaklyQuasiTransitive
  | of_isSemicomplete h => exact h.isWeaklyQuasiTransitive
  | of_isSymmetric h => exact h.isWeaklyQuasiTransitive
  | subst _ _ ihD ihH => exact subst_isWeaklyQuasiTransitive ihD ihH
  | of_iso φ _ ih => exact φ.isWeaklyQuasiTransitive_iff.mp ih

/-- Every digraph in `Digraph.QuasiTransitiveGen` belongs to `Digraph.WeaklyQuasiTransitiveGen`.
-/
theorem QuasiTransitiveGen.weaklyQuasiTransitiveGen {D : Digraph V}
    (h : QuasiTransitiveGen D) : WeaklyQuasiTransitiveGen D := by
  induction h with
  | of_isTransitiveOriented h => exact .of_isTransitiveOriented h
  | of_isSemicomplete h => exact .of_isSemicomplete h
  | subst _ _ _ _ ihD ihH => exact .subst ihD ihH
  | of_iso φ _ ih => exact .of_iso φ ih

/-- Arc reversal preserves membership in `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem WeaklyQuasiTransitiveGen.reverse {D : Digraph V} (h : WeaklyQuasiTransitiveGen D) :
    WeaklyQuasiTransitiveGen D.reverse := by
  induction h with
  | of_isTransitiveOriented h => exact .of_isTransitiveOriented h.reverse
  | of_isSemicomplete h => exact .of_isSemicomplete (isSemicomplete_reverse_iff.mpr h)
  | of_isSymmetric h => exact .of_isSymmetric (isSymmetric_reverse_iff.mpr h)
  | subst _ _ ihD ihH => rw [subst_reverse]; exact .subst ihD ihH
  | of_iso φ _ ih =>
    refine .of_iso { toEquiv := φ.toEquiv, map_rel_iff' := fun {_ _} ↦ ?_ } ih
    exact φ.map_rel_iff

/-- Arc reversal preserves and reflects membership in `Digraph.WeaklyQuasiTransitiveGen`. -/
@[simp] theorem weaklyQuasiTransitiveGen_reverse_iff {D : Digraph V} :
    WeaklyQuasiTransitiveGen D.reverse ↔ WeaklyQuasiTransitiveGen D :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, WeaklyQuasiTransitiveGen.reverse⟩

/-- Digraph isomorphisms preserve and reflect membership in `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem Iso.weaklyQuasiTransitiveGen_iff {W : Type u} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : WeaklyQuasiTransitiveGen D ↔ WeaklyQuasiTransitiveGen E :=
  ⟨fun h ↦ .of_iso φ h, fun h ↦ .of_iso φ.symm h⟩

/-- Every transitive oriented graph belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem IsTransitiveOriented.weaklyQuasiTransitiveGen {D : Digraph V}
    (h : D.IsTransitiveOriented) : WeaklyQuasiTransitiveGen D := .of_isTransitiveOriented h

/-- Every semicomplete digraph belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem IsSemicomplete.weaklyQuasiTransitiveGen {D : Digraph V} (h : D.IsSemicomplete) :
    WeaklyQuasiTransitiveGen D := .of_isSemicomplete h

/-- Every symmetric digraph belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem IsSymmetric.weaklyQuasiTransitiveGen {D : Digraph V} (h : D.IsSymmetric) :
    WeaklyQuasiTransitiveGen D := .of_isSymmetric h

/-- Every extended semicomplete digraph belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem IsExtendedSemicomplete.weaklyQuasiTransitiveGen {D : Digraph V}
    (h : D.IsExtendedSemicomplete) : WeaklyQuasiTransitiveGen D := by
  rw [isExtendedSemicomplete_def] at h
  obtain ⟨I, W, S, hS, ⟨φ⟩⟩ := h
  exact .of_iso φ.symm (.subst (.of_isSemicomplete hS) fun _ ↦ .of_isSymmetric isSymmetric_bot)

/-- The empty digraph belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
@[simp] theorem weaklyQuasiTransitiveGen_bot : WeaklyQuasiTransitiveGen (⊥ : Digraph V) :=
  .of_isSymmetric isSymmetric_bot

/-- The complete digraph belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
@[simp] theorem weaklyQuasiTransitiveGen_top : WeaklyQuasiTransitiveGen (⊤ : Digraph V) :=
  .of_isSymmetric isSymmetric_top

/-- Every digraph on a subsingleton vertex type belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem weaklyQuasiTransitiveGen_of_subsingleton [Subsingleton V] (D : Digraph V) :
    WeaklyQuasiTransitiveGen D :=
  .of_isSymmetric fun u v huv ↦ Subsingleton.elim u v ▸ huv

end WeaklyQuasiTransitiveGen

/-! ### 2. Nontrivial Module Existence -/

section NontrivialModule
variable {V : Type*}

private def symmNbhd (D : Digraph V) (v : V) : Set V := {y | y ≠ v ∧ D.Adj y v ∧ D.Adj v y}

private def inOnlyNbhd (D : Digraph V) (v : V) : Set V := {y | D.Adj y v ∧ ¬ D.Adj v y}

private def outOnlyNbhd (D : Digraph V) (v : V) : Set V := {y | D.Adj v y ∧ ¬ D.Adj y v}

private def asymNbhd (D : Digraph V) (v : V) : Set V :=
  {y | (D.Adj y v ∧ ¬ D.Adj v y) ∨ (D.Adj v y ∧ ¬ D.Adj y v)}

private def nbhdClosed (D : Digraph V) (v : V) : Set V := {y | y = v ∨ D.Adj y v ∨ D.Adj v y}

private lemma symmNbhd_reverse (D : Digraph V) (v : V) : symmNbhd D.reverse v = symmNbhd D v := by
  ext y; simp only [symmNbhd, Set.mem_ofPred_eq, reverse_adj, and_comm]

private lemma inOnlyNbhd_reverse (D : Digraph V) (v : V) :
    inOnlyNbhd D.reverse v = outOnlyNbhd D v := by
  ext y; simp only [inOnlyNbhd, outOnlyNbhd, Set.mem_ofPred_eq, reverse_adj]

private lemma asymNbhd_reverse (D : Digraph V) (v : V) : asymNbhd D.reverse v = asymNbhd D v := by
  ext y; simp only [asymNbhd, Set.mem_ofPred_eq, reverse_adj, or_comm]

private lemma nbhdClosed_reverse (D : Digraph V) (v : V) :
    nbhdClosed D.reverse v = nbhdClosed D v := by
  ext y; simp only [nbhdClosed, Set.mem_ofPred_eq, reverse_adj]; exact or_congr_right or_comm

private lemma symmPart_of_mem_symmNbhd {D : Digraph V} {v y : V} (hy : y ∈ symmNbhd D v) :
    D.symmPart.Adj y v :=
  (symmPart_adj D y v).mpr hy.2

private lemma ne_of_mem_asymNbhd {D : Digraph V} {v y : V} (hy : y ∈ asymNbhd D v) : y ≠ v := by
  rintro rfl
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1

private lemma asymPart_graph_of_mem_asymNbhd {D : Digraph V} {v y : V}
    (hy : y ∈ asymNbhd D v) : D.asymPart.toSimpleGraphInclusive.Adj y v := by
  rw [toSimpleGraphInclusive_adj]
  refine ⟨ne_of_mem_asymNbhd hy, ?_⟩
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ((asymPart_adj D y v).mpr ⟨h1, h2⟩)
  · exact .inr ((asymPart_adj D v y).mpr ⟨h1, h2⟩)

private lemma toSimpleGraphInclusive_adj_v_of_mem_symmNbhd {D : Digraph V} {v y : V}
    (hy : y ∈ symmNbhd D v) : D.toSimpleGraphInclusive.Adj v y :=
  (toSimpleGraphInclusive_adj D v y).mpr ⟨hy.1.symm, .inl hy.2.2⟩

private lemma toSimpleGraphInclusive_adj_v_of_mem_asymNbhd {D : Digraph V} {v y : V}
    (hy : y ∈ asymNbhd D v) : D.toSimpleGraphInclusive.Adj v y :=
  (toSimpleGraphInclusive_adj D v y).mpr
    ⟨(ne_of_mem_asymNbhd hy).symm, hy.elim (fun h ↦ .inr h.1) (fun h ↦ .inl h.1)⟩

private lemma not_mem_asymNbhd_of_mem_symmNbhd {D : Digraph V} {v y : V}
    (hy : y ∈ symmNbhd D v) : y ∉ asymNbhd D v := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact h hy.2.2; exact h hy.2.1]

private lemma symmNbhd_subset_nbhdClosed {D : Digraph V} {v : V} :
    symmNbhd D v ⊆ nbhdClosed D v :=
  fun _ hy ↦ .inr (.inl hy.2.1)

private lemma asymNbhd_subset_nbhdClosed {D : Digraph V} {v : V} :
    asymNbhd D v ⊆ nbhdClosed D v :=
  fun _ hy ↦ hy.elim (fun h ↦ .inr (.inl h.1)) (fun h ↦ .inr (.inr h.1))

private lemma not_adj_v_of_not_mem_nbhdClosed {D : Digraph V} {v y : V}
    (hy : y ∉ nbhdClosed D v) : ¬ D.toSimpleGraphInclusive.Adj y v := by
  intro hadj
  rcases ((toSimpleGraphInclusive_adj D y v).mp hadj).2 with h | h
  · exact hy (.inr (.inl h))
  · exact hy (.inr (.inr h))

private lemma nbhd_cases {D : Digraph V} {v y : V} (hy : y ∉ symmNbhd D v) :
    y = v ∨ y ∈ asymNbhd D v ∨ y ∉ nbhdClosed D v := by
  by_cases hyv : y = v
  · exact .inl hyv
  · by_cases hyc : y ∈ nbhdClosed D v
    · refine .inr (.inl ?_)
      rcases hyc with rfl | h1 | h2
      · exact (hyv rfl).elim
      · exact (Classical.em (D.Adj v y)).elim (fun h2 ↦ (hy ⟨hyv, h1, h2⟩).elim) (.inl ⟨h1, ·⟩)
      · exact (Classical.em (D.Adj y v)).elim (fun h1 ↦ (hy ⟨hyv, h1, h2⟩).elim) (.inr ⟨h2, ·⟩)
    · exact .inr (.inr hyc)

private lemma wqt_sync_of_nonAdj {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive) {a b c : V}
    (hab : D.toSimpleGraphInclusive.Adj a b) (hac : D.toSimpleGraphInclusive.Adj a c)
    (hbc : ¬ D.toSimpleGraphInclusive.Adj b c) : D.AreSyncNeighbors a b c := by
  by_contra hnsync
  exact hbc (hD ⟨hab, hac, hnsync⟩)

private lemma symmPart_of_areSync_symmPart {D : Digraph V} {a b c : V}
    (hsync : D.AreSyncNeighbors a b c) (hab : D.symmPart.Adj a b) : D.symmPart.Adj a c := by
  rw [areSyncNeighbors_iff_adj] at hsync
  rw [symmPart_adj] at hab ⊢
  exact ⟨hsync.2.2.mp hab.1, hsync.2.1.mp hab.2⟩

private lemma asymPart_of_areSync_out {D : Digraph V} {a b c : V}
    (hsync : D.AreSyncNeighbors a b c) (hab : D.asymPart.Adj a b) : D.asymPart.Adj a c := by
  rw [areSyncNeighbors_iff_adj] at hsync
  rw [asymPart_adj] at hab ⊢
  exact ⟨hsync.2.2.mp hab.1, fun h ↦ hab.2 (hsync.2.1.mpr h)⟩

private lemma wqt_adj_of_symm_asym {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {a b c : V} (hba : D.toSimpleGraphInclusive.Adj b a) (hba_symm : D.symmPart.Adj b a)
    (hbc : D.asymPart.toSimpleGraphInclusive.Adj b c) : D.toSimpleGraphInclusive.Adj a c := by
  have hbc' := (toSimpleGraphInclusive_adj D.asymPart b c).mp hbc
  refine hD ⟨hba, (toSimpleGraphInclusive_adj D b c).mpr ⟨hbc'.1, ?_⟩, fun hsync ↦ ?_⟩
  · exact hbc'.2.elim (fun h ↦ .inl ((asymPart_adj D b c).mp h).1)
      (fun h ↦ .inr ((asymPart_adj D c b).mp h).1)
  · rw [symmPart_adj] at hba_symm
    rw [areSyncNeighbors_iff_adj] at hsync
    rcases hbc'.2 with h1 | h2
    · exact ((asymPart_adj D b c).mp h1).2 (hsync.2.1.mp hba_symm.2)
    · exact ((asymPart_adj D c b).mp h2).2 (hsync.2.2.mp hba_symm.1)

private lemma wqt_adj_of_symmNbhd_asymNbhd {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v a b : V} (ha : a ∈ symmNbhd D v) (hb : b ∈ asymNbhd D v) :
    D.toSimpleGraphInclusive.Adj a b :=
  wqt_adj_of_symm_asym hD (toSimpleGraphInclusive_adj_v_of_mem_symmNbhd ha)
    (symmPart_of_mem_symmNbhd ha).symm (asymPart_graph_of_mem_asymNbhd hb).symm

private lemma wqt_symmPart_of_not_nbhdClosed_symmNbhd {D : Digraph V}
    (hD : D.IsWeaklyQuasiTransitive) {v a m : V} (ha : a ∉ nbhdClosed D v)
    (hm : m ∈ symmNbhd D v) (ham : D.toSimpleGraphInclusive.Adj a m) : D.symmPart.Adj a m := by
  have hsync : D.AreSyncNeighbors m a v :=
    wqt_sync_of_nonAdj hD ham.symm (toSimpleGraphInclusive_adj_v_of_mem_symmNbhd hm).symm
      (not_adj_v_of_not_mem_nbhdClosed ha)
  exact (symmPart_of_areSync_symmPart hsync.symm (symmPart_of_mem_symmNbhd hm)).symm

private lemma asymPart_graph_of_sg_not_symmPart {D : Digraph V} {a b : V}
    (hsg : D.toSimpleGraphInclusive.Adj a b) (hns : ¬ D.symmPart.Adj a b) :
    D.asymPart.toSimpleGraphInclusive.Adj a b := by
  rw [toSimpleGraphInclusive_adj]
  refine ⟨hsg.ne, ?_⟩
  rw [symmPart_adj] at hns
  rcases ((toSimpleGraphInclusive_adj D a b).mp hsg).2 with h1 | h2
  · exact .inl ((asymPart_adj D a b).mpr ⟨h1, fun h2 ↦ hns ⟨h1, h2⟩⟩)
  · exact .inr ((asymPart_adj D b a).mpr ⟨h2, fun h1 ↦ hns ⟨h1, h2⟩⟩)

private def m1Graph (D : Digraph V) (v : V) : SimpleGraph (symmNbhd D v) :=
  (D.induce (symmNbhd D v)).toSimpleGraphInclusiveᶜ

private def m1Set (D : Digraph V) (v u : V) (hu : u ∈ symmNbhd D v) : Set V :=
  Subtype.val '' ((m1Graph D v).connectedComponentMk ⟨u, hu⟩).supp

private lemma m1Set_subset {D : Digraph V} {v u : V} (hu : u ∈ symmNbhd D v) :
    m1Set D v u hu ⊆ symmNbhd D v := by
  rintro x ⟨⟨y, hy⟩, _, rfl⟩; exact hy

private lemma mem_m1Set_self {D : Digraph V} {v u : V} (hu : u ∈ symmNbhd D v) :
    u ∈ m1Set D v u hu :=
  ⟨⟨u, hu⟩, rfl, rfl⟩

private lemma mem_m1Set_of_nonAdj {D : Digraph V} {v u w : V} (hu : u ∈ symmNbhd D v)
    (hw : w ∈ symmNbhd D v) (hne : u ≠ w) (hnadj : ¬ D.toSimpleGraphInclusive.Adj u w) :
    w ∈ m1Set D v u hu := by
  refine ⟨⟨w, hw⟩,
    (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)).symm, rfl⟩
  rw [m1Graph, SimpleGraph.compl_adj, toSimpleGraphInclusive_induce, SimpleGraph.induce_adj]
  exact ⟨fun h ↦ hne (congrArg Subtype.val h), hnadj⟩

private lemma m1Set_reverse {D : Digraph V} {v u : V} (hu : u ∈ symmNbhd D v)
    (hu' : u ∈ symmNbhd D.reverse v) : m1Set D.reverse v u hu' = m1Set D v u hu := by
  have hstep : ∀ {a b : symmNbhd D v}, (m1Graph D v).Adj a b ↔
      (m1Graph D.reverse v).Adj ⟨a.val, (symmNbhd_reverse D v).symm ▸ a.property⟩
        ⟨b.val, (symmNbhd_reverse D v).symm ▸ b.property⟩ := fun {a b} ↦ by
    simp only [m1Graph, SimpleGraph.compl_adj, toSimpleGraphInclusive_induce,
      SimpleGraph.induce_adj, toSimpleGraphInclusive_reverse, ne_eq, Subtype.ext_iff]
  have hreach : ∀ {a b : symmNbhd D v}, (m1Graph D v).Reachable a b ↔
      (m1Graph D.reverse v).Reachable ⟨a.val, (symmNbhd_reverse D v).symm ▸ a.property⟩
        ⟨b.val, (symmNbhd_reverse D v).symm ▸ b.property⟩ := fun {a b} ↦ by
    let f : m1Graph D v →g m1Graph D.reverse v :=
      ⟨fun x ↦ ⟨x.val, (symmNbhd_reverse D v).symm ▸ x.property⟩, fun h ↦ hstep.mp h⟩
    let g : m1Graph D.reverse v →g m1Graph D v :=
      ⟨fun x ↦ ⟨x.val, (symmNbhd_reverse D v) ▸ x.property⟩, fun h ↦ hstep.mpr h⟩
    exact ⟨fun ⟨p⟩ ↦ ⟨p.map f⟩, fun ⟨p⟩ ↦ ⟨p.map g⟩⟩
  ext z
  simp only [m1Set, Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, Subtype.exists]
  constructor <;> rintro ⟨y, hy, hyu, rfl⟩
  · exact ⟨y, (symmNbhd_reverse D v) ▸ hy, (hreach (a := ⟨y, _⟩) (b := ⟨u, hu⟩)).mpr hyu, rfl⟩
  · exact ⟨y, (symmNbhd_reverse D v).symm ▸ hy,
      (hreach (a := ⟨y, hy⟩) (b := ⟨u, hu⟩)).mp hyu, rfl⟩

private lemma m1Set_sync_of_forall_adj {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u : V} (hu : u ∈ symmNbhd D v) {z : V}
    (hadj : ∀ m ∈ m1Set D v u hu, D.toSimpleGraphInclusive.Adj z m) :
    ∀ ⦃y₁ y₂ : V⦄, y₁ ∈ m1Set D v u hu → y₂ ∈ m1Set D v u hu → D.AreSyncNeighbors z y₁ y₂ := by
  intro y₁ y₂ hy₁ hy₂
  rcases hy₁ with ⟨⟨a, ha⟩, ha_mem, rfl⟩
  rcases hy₂ with ⟨⟨b, hb⟩, hb_mem, rfl⟩
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (ha_mem.trans hb_mem.symm)
  suffices hwalk : ∀ {p₁ p₂ : symmNbhd D v} (q : (m1Graph D v).Walk p₁ p₂),
      p₁.val ∈ m1Set D v u hu → D.AreSyncNeighbors z p₁.val p₂.val from
    hwalk p ⟨⟨a, ha⟩, ha_mem, rfl⟩
  intro p₁ p₂ q
  induction q with
  | @nil p₁ =>
    intro hp₁
    have hz := ((toSimpleGraphInclusive_adj D z p₁.val).mp (hadj p₁.val hp₁)).2
    exact (areSyncNeighbors_iff_adj (v := z) (u := p₁.val) (w := p₁.val)).mpr ⟨hz.symm, .rfl, .rfl⟩
  | @cons p₁ p₃ p₂ h₁₃ q ih =>
    intro hp₁
    have hp₃_mem : (m1Graph D v).connectedComponentMk p₃ =
        (m1Graph D v).connectedComponentMk ⟨u, hu⟩ :=
      (SimpleGraph.ConnectedComponent.sound h₁₃.reachable).symm.trans (by
        obtain ⟨⟨c, hc⟩, hc_mem, hc_eq⟩ := hp₁
        exact (Subtype.ext hc_eq : (⟨c, hc⟩ : symmNbhd D v) = p₁) ▸ hc_mem)
    have hp₃ : p₃.val ∈ m1Set D v u hu := ⟨p₃, hp₃_mem, rfl⟩
    rw [m1Graph, SimpleGraph.compl_adj, toSimpleGraphInclusive_induce,
      SimpleGraph.induce_adj] at h₁₃
    exact (wqt_sync_of_nonAdj hD (hadj p₁.val hp₁) (hadj p₃.val hp₃) h₁₃.2).trans (ih hp₃)

private lemma m1Set_sync_of_mem_asymNbhd {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u : V} (hu : u ∈ symmNbhd D v) {a : V} (ha : a ∈ asymNbhd D v) :
    ∀ ⦃y₁ y₂ : V⦄, y₁ ∈ m1Set D v u hu → y₂ ∈ m1Set D v u hu → D.AreSyncNeighbors a y₁ y₂ :=
  m1Set_sync_of_forall_adj hD hu fun _ hm ↦
    (wqt_adj_of_symmNbhd_asymNbhd hD (m1Set_subset hu hm) ha).symm

private lemma m1Set_isNontrivialModule_or_witness {D : Digraph V}
    (hD : D.IsWeaklyQuasiTransitive) {v u w : V} (hu : u ∈ symmNbhd D v)
    (hw : w ∈ m1Set D v u hu) (huw : u ≠ w) :
    D.IsNontrivialModule (m1Set D v u hu) ∨
      ∃ x y y', x ∉ nbhdClosed D v ∧ y ∈ m1Set D v u hu ∧ y' ∈ m1Set D v u hu ∧
        D.symmPart.Adj x y ∧ ¬ D.toSimpleGraphInclusive.Adj x y' := by
  by_cases hmod : D.IsModule (m1Set D v u hu)
  · refine .inl ⟨hmod, ⟨u, mem_m1Set_self hu, w, hw, huw⟩, fun huniv ↦ ?_⟩
    exact (m1Set_subset hu (huniv ▸ Set.mem_univ v)).1 rfl
  · refine .inr ?_
    rw [isModule_iff_syncNeighbors ⟨u, mem_m1Set_self hu⟩] at hmod
    obtain ⟨x, hx⟩ := Classical.not_forall.mp hmod
    obtain ⟨hx_not, hrest⟩ := not_imp.mp hx
    obtain ⟨hsome_adj, hnot_sync⟩ := not_or.mp hrest
    obtain ⟨y, hy⟩ := Classical.not_forall.mp hsome_adj
    obtain ⟨hy_mem, hxy_nn⟩ := not_imp.mp hy
    have hxy := not_not.mp hxy_nn
    have hxy'_ex : ∃ y' ∈ m1Set D v u hu, ¬ D.toSimpleGraphInclusive.Adj x y' := by
      by_contra hall; push Not at hall
      exact hnot_sync fun y₁ y₂ hy₁ hy₂ ↦ m1Set_sync_of_forall_adj hD hu hall hy₁ hy₂
    obtain ⟨y', hy', hxy'⟩ := hxy'_ex
    have hx_nclosed : x ∉ nbhdClosed D v := by
      have hx_ne_v : x ≠ v := by
        rintro rfl
        exact hxy' (toSimpleGraphInclusive_adj_v_of_mem_symmNbhd (m1Set_subset hu hy'))
      have hx_nsymm : x ∉ symmNbhd D v := by
        intro hx_symm
        apply hxy'
        obtain ⟨⟨y'', hy''⟩, hy''_mem, hy''_eq⟩ := hy'
        dsimp at hy''_eq; subst hy''_eq
        by_contra hnot
        apply hx_not
        refine ⟨⟨x, hx_symm⟩,
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)).trans hy''_mem,
          rfl⟩
        rw [m1Graph, SimpleGraph.compl_adj, toSimpleGraphInclusive_induce,
          SimpleGraph.induce_adj]
        exact ⟨fun heq ↦ by
          have hxy : x = y'' := Subtype.ext_iff.mp heq
          exact hx_not (hxy ▸ ⟨⟨y'', hy''⟩, hy''_mem, rfl⟩), hnot⟩
      have hx_nasym : x ∉ asymNbhd D v := fun hx_asym ↦
        hxy' (wqt_adj_of_symmNbhd_asymNbhd hD (m1Set_subset hu hy') hx_asym).symm
      rcases nbhd_cases hx_nsymm with rfl | h | h
      · exact (hx_ne_v rfl).elim
      · exact (hx_nasym h).elim
      · exact h
    exact ⟨x, y, y', hx_nclosed, hy_mem, hy',
      wqt_symmPart_of_not_nbhdClosed_symmNbhd hD hx_nclosed (m1Set_subset hu hy_mem) hxy, hxy'⟩

private theorem isModule_asymPart_connectedComponent {D : Digraph V}
    (hD : D.IsWeaklyQuasiTransitive) (K : D.asymPart.toSimpleGraphInclusive.ConnectedComponent) :
    D.IsModule K.supp := by
  refine (isModule_iff_syncNeighbors K.nonempty_supp).mpr fun z hz ↦ ?_
  by_cases hno : ∀ y ∈ K.supp, ¬ D.toSimpleGraphInclusive.Adj z y
  · exact .inl hno
  · push Not at hno
    obtain ⟨y₀, hy₀, hzy₀⟩ := hno
    have hsymm₀ : D.symmPart.Adj z y₀ := by
      by_contra hns
      exact hz ((SimpleGraph.ConnectedComponent.sound
        (asymPart_graph_of_sg_not_symmPart hzy₀ hns).reachable).trans hy₀)
    have hwalk : ∀ {a b : V}, D.asymPart.toSimpleGraphInclusive.Walk a b →
        a ∈ K.supp → D.symmPart.Adj z a → D.symmPart.Adj z b := by
      intro a b p
      induction p with
      | nil => exact fun _ h ↦ h
      | @cons a c _ hac _ ih =>
        intro ha hza
        have hc : c ∈ K.supp := (SimpleGraph.ConnectedComponent.sound hac.reachable).symm.trans ha
        have hzc_sg : D.toSimpleGraphInclusive.Adj z c :=
          wqt_adj_of_symm_asym hD ((toSimpleGraphInclusive_adj D a z).mpr
            ⟨fun h ↦ hz (h ▸ ha), .inl hza.2⟩) hza.symm hac
        have hzc : D.symmPart.Adj z c := by
          by_contra hns
          exact hz ((SimpleGraph.ConnectedComponent.sound
            (asymPart_graph_of_sg_not_symmPart hzc_sg hns).reachable).trans hc)
        exact ih hc hzc
    refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
    obtain ⟨p₁⟩ := SimpleGraph.ConnectedComponent.eq.mp (hy₀.trans hy₁.symm)
    obtain ⟨p₂⟩ := SimpleGraph.ConnectedComponent.eq.mp (hy₀.trans hy₂.symm)
    have hs₁ := hwalk p₁ hy₀ hsymm₀
    have hs₂ := hwalk p₂ hy₀ hsymm₀
    rw [areSyncNeighbors_iff_adj]
    exact ⟨.inl hs₁.2, iff_of_true hs₁.2 hs₂.2, iff_of_true hs₁.1 hs₂.1⟩

private lemma m2_walk_not_nbhdClosed_symmPart {D : Digraph V}
    (hD : D.IsWeaklyQuasiTransitive) {v u : V} (hu : u ∈ symmNbhd D v)
    (hall : ∀ a ∈ asymNbhd D v, ∀ m ∈ m1Set D v u hu, D.symmPart.Adj a m)
    {a : V} (p : D.asymPart.toSimpleGraphInclusive.Walk a v) (ha : a ∉ nbhdClosed D v) :
    ∀ m ∈ m1Set D v u hu, D.symmPart.Adj a m := by
  suffices h : ∀ {a c : V}, D.asymPart.toSimpleGraphInclusive.Walk a c → v = c →
      a ∉ nbhdClosed D v → ∀ m ∈ m1Set D v u hu, D.symmPart.Adj a m from h p rfl ha
  intro a c q
  induction q with
  | nil => rintro rfl ha; exact (ha (.inl rfl)).elim
  | @cons a b c hab _ ih =>
    rintro rfl ha
    have hb_ne_v : b ≠ v := by
      intro hbv; rw [hbv] at hab
      rcases ((toSimpleGraphInclusive_adj D.asymPart a v).mp hab).2 with h1 | h2
      · exact ha (.inr (.inl h1.1))
      · exact ha (.inr (.inr h2.1))
    have hb_nsymm : b ∉ symmNbhd D v := fun hb ↦
      not_adj_v_of_not_mem_nbhdClosed ha
        (wqt_adj_of_symm_asym hD (toSimpleGraphInclusive_adj_v_of_mem_symmNbhd hb).symm
          (symmPart_of_mem_symmNbhd hb) hab.symm).symm
    have hb_m1 : ∀ m ∈ m1Set D v u hu, D.symmPart.Adj b m := by
      rcases nbhd_cases hb_nsymm with rfl | hb_asym | hb_nc
      · exact (hb_ne_v rfl).elim
      · exact hall b hb_asym
      · exact ih rfl hb_nc
    intro m hm
    have hm_symm : m ∈ symmNbhd D v := m1Set_subset hu hm
    have hbm_sg : D.toSimpleGraphInclusive.Adj b m :=
      (toSimpleGraphInclusive_adj D b m).mpr
        ⟨fun h ↦ hb_nsymm (h ▸ hm_symm), .inl (hb_m1 m hm).1⟩
    exact wqt_symmPart_of_not_nbhdClosed_symmNbhd hD ha hm_symm
      (wqt_adj_of_symm_asym hD hbm_sg (hb_m1 m hm) hab.symm).symm

private inductive MemM3 (D : Digraph V) (v u : V) : V → Prop
  | base : MemM3 D v u u
  | symm_non {h m : V} : h ∈ symmNbhd D v → MemM3 D v u m →
      ¬ D.toSimpleGraphInclusive.Adj h m → MemM3 D v u h
  | nonsymm_symm {h m : V} : h ∉ symmNbhd D v → MemM3 D v u m →
      h ≠ m → D.symmPart.Adj h m → MemM3 D v u h

private lemma memM3_reverse {D : Digraph V} {v u h : V} (hm : MemM3 D v u h) :
    MemM3 D.reverse v u h := by
  induction hm with
  | base => exact .base
  | symm_non hh _ hna ih =>
    exact .symm_non ((symmNbhd_reverse D v).symm ▸ hh) ih
      (by simpa [toSimpleGraphInclusive_reverse] using hna)
  | nonsymm_symm hh _ hne hs ih =>
    exact .nonsymm_symm ((symmNbhd_reverse D v).symm ▸ hh) ih hne
      (by simpa [symmPart_reverse] using hs)

private lemma memM3_reverse_iff {D : Digraph V} {v u h : V} :
    MemM3 D.reverse v u h ↔ MemM3 D v u h :=
  ⟨fun hm ↦ reverse_reverse D ▸ memM3_reverse hm, memM3_reverse⟩

private lemma m1Set_subset_memM3 {D : Digraph V} {v u : V} (hu : u ∈ symmNbhd D v) :
    ∀ ⦃m : V⦄, m ∈ m1Set D v u hu → MemM3 D v u m := by
  rintro _ ⟨⟨m, hm⟩, hm_mem, rfl⟩
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hm_mem.symm
  suffices hwalk : ∀ {a b : symmNbhd D v}, (m1Graph D v).Walk a b →
      MemM3 D v u a.val → MemM3 D v u b.val from hwalk p .base
  intro a b q
  induction q with
  | nil => exact id
  | @cons a c _ hac _ ih =>
    intro ha
    rw [m1Graph, SimpleGraph.compl_adj, toSimpleGraphInclusive_induce,
      SimpleGraph.induce_adj] at hac
    exact ih (.symm_non c.property ha fun hadj ↦ hac.2 hadj.symm)

private lemma m3_asym_not_adj_x {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive) {v x y' h : V}
    (hx : x ∉ nbhdClosed D v) (hy' : y' ∈ symmNbhd D v)
    (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y') (hh : h ∈ asymNbhd D v)
    (hhy' : D.symmPart.Adj h y') : ¬ D.toSimpleGraphInclusive.Adj h x := by
  intro hhx
  have hsync : D.AreSyncNeighbors h x v :=
    wqt_sync_of_nonAdj hD hhx (toSimpleGraphInclusive_adj_v_of_mem_asymNbhd hh).symm
      (not_adj_v_of_not_mem_nbhdClosed hx)
  have hhv_notsymm : ¬ D.symmPart.Adj h v := by
    rw [symmPart_adj]; rintro ⟨h1, h2⟩
    rcases hh with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> [exact hbad h2; exact hbad h1]
  have hhx_asym : D.asymPart.toSimpleGraphInclusive.Adj h x :=
    asymPart_graph_of_sg_not_symmPart hhx fun hs ↦
      hhv_notsymm (symmPart_of_areSync_symmPart hsync hs)
  have hhy'_sg : D.toSimpleGraphInclusive.Adj h y' :=
    (toSimpleGraphInclusive_adj D h y').mpr
      ⟨fun heq ↦ not_mem_asymNbhd_of_mem_symmNbhd (heq ▸ hy') hh, .inl hhy'.1⟩
  exact hxy' (wqt_adj_of_symm_asym hD hhy'_sg hhy' hhx_asym).symm

private lemma m3_inOnly_asymPart {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u x y y' b : V} (hu : u ∈ symmNbhd D v) (hx : x ∉ nbhdClosed D v)
    (hy : y ∈ m1Set D v u hu) (hy' : y' ∈ m1Set D v u hu) (hxy : D.symmPart.Adj x y)
    (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y') (hb : b ∈ inOnlyNbhd D v)
    (hm₀ : ∃ m₀ ∈ m1Set D v u hu, ¬ D.symmPart.Adj b m₀) :
    D.asymPart.Adj b x ∧ ∀ m ∈ m1Set D v u hu, D.asymPart.Adj b m := by
  have hb_asym : b ∈ asymNbhd D v := .inl hb
  have hsync_m1 := m1Set_sync_of_mem_asymNbhd hD hu hb_asym
  obtain ⟨m₀, hm₀_mem, hm₀_ns⟩ := hm₀
  have hby_ns : ¬ D.symmPart.Adj b y := fun hsymm ↦
    hm₀_ns (symmPart_of_areSync_symmPart (hsync_m1 hy hm₀_mem) hsymm)
  have hby_sg : D.toSimpleGraphInclusive.Adj b y :=
    (wqt_adj_of_symmNbhd_asymNbhd hD (m1Set_subset hu hy) hb_asym).symm
  have hby_asym : D.asymPart.toSimpleGraphInclusive.Adj y b :=
    (asymPart_graph_of_sg_not_symmPart hby_sg hby_ns).symm
  have hyx_sg : D.toSimpleGraphInclusive.Adj y x :=
    (toSimpleGraphInclusive_adj D y x).mpr
      ⟨fun heq ↦ hx (symmNbhd_subset_nbhdClosed (heq ▸ m1Set_subset hu hy)), .inl hxy.2⟩
  have hbx_sg : D.toSimpleGraphInclusive.Adj b x :=
    (wqt_adj_of_symm_asym hD hyx_sg hxy.symm hby_asym).symm
  have hsync_xv : D.AreSyncNeighbors b v x :=
    (wqt_sync_of_nonAdj hD hbx_sg (toSimpleGraphInclusive_adj_v_of_mem_asymNbhd hb_asym).symm
      (not_adj_v_of_not_mem_nbhdClosed hx)).symm
  have hbx_asym : D.asymPart.Adj b x :=
    asymPart_of_areSync_out hsync_xv ((asymPart_adj D b v).mpr hb)
  have hby'_sg : D.toSimpleGraphInclusive.Adj b y' :=
    (wqt_adj_of_symmNbhd_asymNbhd hD (m1Set_subset hu hy') hb_asym).symm
  have hbx_asym' := asymPart_of_areSync_out
    (wqt_sync_of_nonAdj hD hbx_sg hby'_sg hxy') hbx_asym
  exact ⟨hbx_asym, fun m hm ↦ asymPart_of_areSync_out (hsync_m1 hy' hm) hbx_asym'⟩

private def m3Step (D : Digraph V) (v a b : V) : Prop :=
  (b ∈ symmNbhd D v → ¬ D.toSimpleGraphInclusive.Adj b a) ∧
  (b ∉ symmNbhd D v → b ≠ a ∧ D.symmPart.Adj b a)

private lemma m3Step_reverse_iff {D : Digraph V} {v a b : V} :
    m3Step D.reverse v a b ↔ m3Step D v a b := by
  simp only [m3Step, symmNbhd_reverse, toSimpleGraphInclusive_reverse, symmPart_reverse]

private def IsM3Chain (D : Digraph V) (v u b : V) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f n = b ∧ ∀ i < n, m3Step D v (f i) (f (i + 1))

private lemma isM3Chain_reverse_iff {D : Digraph V} {v u b : V} {n : ℕ} :
    IsM3Chain D.reverse v u b n ↔ IsM3Chain D v u b n := by
  simp only [IsM3Chain, m3Step_reverse_iff]

private lemma isM3Chain_snoc {D : Digraph V} {v u m h : V} {n : ℕ}
    (hc : IsM3Chain D v u m n) (hst : m3Step D v m h) : IsM3Chain D v u h (n + 1) := by
  obtain ⟨f, hf0, hfn, hfstep⟩ := hc
  refine ⟨fun i ↦ if i ≤ n then f i else h, by simp [hf0], by simp, fun i hi ↦ ?_⟩
  by_cases hin : i + 1 ≤ n
  · simpa [show i ≤ n by omega, hin] using hfstep i (by omega)
  · obtain rfl : i = n := by omega
    have hnot : ¬ i + 1 ≤ i := by omega
    simpa [hnot, hfn] using hst

private lemma memM3_iff_exists_isM3Chain {D : Digraph V} {v u b : V} :
    MemM3 D v u b ↔ ∃ n, IsM3Chain D v u b n := by
  constructor
  · intro hb
    induction hb with
    | base => exact ⟨0, fun _ ↦ u, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | @symm_non h m hh _ hna ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, isM3Chain_snoc hn ⟨fun _ ↦ hna, fun hmem ↦ (hmem hh).elim⟩⟩
    | @nonsymm_symm h m hh _ hne hs ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, isM3Chain_snoc hn ⟨fun hmem ↦ (hh hmem).elim, fun _ ↦ ⟨hne, hs⟩⟩⟩
  · rintro ⟨n, f, hf0, hfn, hfstep⟩
    suffices hpref : ∀ i ≤ n, MemM3 D v u (f i) from hfn ▸ hpref n le_rfl
    intro i
    induction i with
    | zero => intro _; exact hf0 ▸ .base
    | succ k ih =>
      intro hk
      have hstep := hfstep k (by omega)
      have hk_mem := ih (by omega)
      by_cases hmem : f (k + 1) ∈ symmNbhd D v
      · exact .symm_non hmem hk_mem (hstep.1 hmem)
      · exact .nonsymm_symm hmem hk_mem (hstep.2 hmem).1 (hstep.2 hmem).2

private lemma m3_not_mem_inOnlyNbhd_minimal {D : Digraph V}
    (hD : D.IsWeaklyQuasiTransitive) {v u x y y' b : V} (hu : u ∈ symmNbhd D v)
    (hx : x ∉ nbhdClosed D v) (hy : y ∈ m1Set D v u hu) (hy' : y' ∈ m1Set D v u hu)
    (hxy : D.symmPart.Adj x y) (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y')
    {n₀ : ℕ} (hb : b ∈ inOnlyNbhd D v) (hm₀ : ∃ m₀ ∈ m1Set D v u hu, ¬ D.symmPart.Adj b m₀)
    (hchain : IsM3Chain D v u b n₀)
    (hmin : ∀ n < n₀, ∀ b' ∈ asymNbhd D v,
      (∃ m₀ ∈ m1Set D v u hu, ¬ D.symmPart.Adj b' m₀) → ¬ IsM3Chain D v u b' n) :
    False := by
  classical
  obtain ⟨f, hf0, hfn, hfstep⟩ := hchain
  obtain ⟨hbx_asym, hb_m1_asym⟩ := m3_inOnly_asymPart hD hu hx hy hy' hxy hxy' hb hm₀
  have h1le : 1 ≤ n₀ := by
    by_contra hlt
    obtain rfl : n₀ = 0 := by omega
    exact not_mem_asymNbhd_of_mem_symmNbhd ((hf0.symm.trans hfn) ▸ hu) (.inl hb)
  have hb_nsymm : b ∉ symmNbhd D v := fun h ↦ not_mem_asymNbhd_of_mem_symmNbhd h (.inl hb)
  have hstep_last := by simpa [Nat.sub_add_cancel h1le, hfn] using hfstep (n₀ - 1) (by omega)
  obtain ⟨hb_ne_prev, hb_symm_prev⟩ := hstep_last.2 hb_nsymm
  have hprev_ne_v : f (n₀ - 1) ≠ v := fun h ↦ hb.2 (h ▸ hb_symm_prev).2
  have hprev_nc : f (n₀ - 1) ∈ nbhdClosed D v := by
    by_contra hnc
    have hsync := wqt_sync_of_nonAdj hD
      ((toSimpleGraphInclusive_adj D b _).mpr ⟨hb_ne_prev, .inl hb_symm_prev.1⟩)
      (toSimpleGraphInclusive_adj_v_of_mem_asymNbhd (.inl hb)).symm
      (not_adj_v_of_not_mem_nbhdClosed hnc)
    exact hb.2 (symmPart_of_areSync_symmPart hsync hb_symm_prev).2
  have hprev_nasym : f (n₀ - 1) ∉ asymNbhd D v := by
    intro hasym
    have hprev_chain : IsM3Chain D v u (f (n₀ - 1)) (n₀ - 1) :=
      ⟨f, hf0, rfl, fun i hi ↦ hfstep i (by omega)⟩
    have hprev_m1 : ∀ m ∈ m1Set D v u hu, D.symmPart.Adj (f (n₀ - 1)) m := by
      by_contra hnot; push Not at hnot
      exact hmin (n₀ - 1) (by omega) (f (n₀ - 1)) hasym hnot hprev_chain
    have hprev_nx := m3_asym_not_adj_x hD hx (m1Set_subset hu hy') hxy' hasym
      (hprev_m1 y' hy')
    have hbx_sg : D.toSimpleGraphInclusive.Adj b x :=
      (toSimpleGraphInclusive_adj D b x).mpr
        ⟨fun h ↦ hx (asymNbhd_subset_nbhdClosed (h ▸ .inl hb)), .inl hbx_asym.1⟩
    have hprev_sg : D.toSimpleGraphInclusive.Adj b (f (n₀ - 1)) :=
      (toSimpleGraphInclusive_adj D b _).mpr ⟨hb_ne_prev, .inl hb_symm_prev.1⟩
    exact hbx_asym.2 (symmPart_of_areSync_symmPart
      (wqt_sync_of_nonAdj hD hprev_sg hbx_sg hprev_nx) hb_symm_prev).2
  have hprev_symm : f (n₀ - 1) ∈ symmNbhd D v := by
    by_contra hns
    rcases nbhd_cases hns with h | h | h
    · exact hprev_ne_v h
    · exact hprev_nasym h
    · exact h hprev_nc
  have hprev_not_m1 : f (n₀ - 1) ∉ m1Set D v u hu := fun hmem ↦
    (hb_m1_asym (f (n₀ - 1)) hmem).2 hb_symm_prev.2
  have h2le : 2 ≤ n₀ := by
    by_contra hlt
    have hn1 : n₀ - 1 = 0 := by omega
    exact hprev_not_m1 (by rw [hn1, hf0]; exact mem_m1Set_self hu)
  have hprev_nadj_prev2 : ¬ D.toSimpleGraphInclusive.Adj (f (n₀ - 1)) (f (n₀ - 2)) := by
    have hst := hfstep (n₀ - 2) (by omega)
    rw [show n₀ - 2 + 1 = n₀ - 1 by omega] at hst
    exact hst.1 hprev_symm
  let S : Finset ℕ := (Finset.range (n₀ - 1)).filter fun i ↦ f i ∈ nbhdClosed D v
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hf0 ▸ symmNbhd_subset_nbhdClosed hu⟩⟩
  let k := S.max' hS_ne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hk_lt : k < n₀ - 1 := Finset.mem_range.mp hk_mem.1
  have hk_nc : f k ∈ nbhdClosed D v := hk_mem.2
  have hk_max : ∀ j, k < j → j < n₀ - 1 → f j ∉ nbhdClosed D v := fun j hkj hj_lt hmem ↦ by
    have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hmem⟩)
    change j ≤ k at hle; omega
  have hnot_adj_chain : ∀ d i, k < i → i + d = n₀ - 2 →
      ¬ D.toSimpleGraphInclusive.Adj b (f i) := by
    intro d
    induction d with
    | zero =>
      intro i hi_lo hi_eq
      obtain rfl : i = n₀ - 2 := by omega
      have hi_nc : f (n₀ - 2) ∉ nbhdClosed D v := hk_max (n₀ - 2) hi_lo (by omega)
      intro hbi
      have hbi_ns : ¬ D.symmPart.Adj b (f (n₀ - 2)) := fun hsym ↦ hb.2
        (symmPart_of_areSync_symmPart (wqt_sync_of_nonAdj hD hbi
          (toSimpleGraphInclusive_adj_v_of_mem_asymNbhd (.inl hb)).symm
          (not_adj_v_of_not_mem_nbhdClosed hi_nc)) hsym).2
      exact hbi_ns (symmPart_of_areSync_symmPart (wqt_sync_of_nonAdj hD
        ((toSimpleGraphInclusive_adj D b _).mpr ⟨hb_ne_prev, .inl hb_symm_prev.1⟩)
        hbi hprev_nadj_prev2) hb_symm_prev)
    | succ d ih =>
      intro i hi_lo hi_eq
      have hi1_nadj := ih (i + 1) (by omega) (by omega)
      have hi1_nc : f (i + 1) ∉ nbhdClosed D v := hk_max (i + 1) (by omega) (by omega)
      have hi_nc : f i ∉ nbhdClosed D v := hk_max i hi_lo (by omega)
      have hstep_i := (hfstep i (by omega)).2 fun h ↦ hi1_nc (symmNbhd_subset_nbhdClosed h)
      intro hbi
      have hbi_ns : ¬ D.symmPart.Adj b (f i) := fun hsym ↦ hb.2 (symmPart_of_areSync_symmPart
        (wqt_sync_of_nonAdj hD hbi (toSimpleGraphInclusive_adj_v_of_mem_asymNbhd (.inl hb)).symm
          (not_adj_v_of_not_mem_nbhdClosed hi_nc)) hsym).2
      have hbi_asym : D.asymPart.toSimpleGraphInclusive.Adj (f i) b :=
        (asymPart_graph_of_sg_not_symmPart hbi hbi_ns).symm
      have hii1_sg : D.toSimpleGraphInclusive.Adj (f i) (f (i + 1)) :=
        (toSimpleGraphInclusive_adj D _ _).mpr ⟨hstep_i.1.symm, .inl hstep_i.2.2⟩
      exact hi1_nadj (wqt_adj_of_symm_asym hD hii1_sg hstep_i.2.symm hbi_asym).symm
  have hk_symm : f k ∈ symmNbhd D v := by
    by_cases hk_eq : k = n₀ - 2
    · by_contra hns
      rcases nbhd_cases hns with h | h | h
      · exact hprev_nadj_prev2
          (hk_eq ▸ h.symm ▸ (toSimpleGraphInclusive_adj_v_of_mem_symmNbhd hprev_symm).symm)
      · exact hprev_nadj_prev2 (hk_eq ▸ wqt_adj_of_symmNbhd_asymNbhd hD hprev_symm h)
      · exact h hk_nc
    · have hk1_nc : f (k + 1) ∉ nbhdClosed D v := hk_max (k + 1) (by omega) (by omega)
      have hstep_k := (hfstep k (by omega)).2 fun h ↦ hk1_nc (symmNbhd_subset_nbhdClosed h)
      by_contra hns
      rcases nbhd_cases hns with h | h | h
      · exact hk1_nc (h ▸ .inr (.inl hstep_k.2.1))
      · have hk1_sg : D.toSimpleGraphInclusive.Adj (f k) (f (k + 1)) :=
          (toSimpleGraphInclusive_adj D _ _).mpr ⟨hstep_k.1.symm, .inl hstep_k.2.2⟩
        have hsync := wqt_sync_of_nonAdj hD hk1_sg
          (toSimpleGraphInclusive_adj_v_of_mem_asymNbhd h).symm
          (not_adj_v_of_not_mem_nbhdClosed hk1_nc)
        have hk_ns : ¬ D.symmPart.Adj (f k) v := by
          rw [symmPart_adj]; rintro ⟨h1, h2⟩
          rcases h with ⟨_, hbad⟩ | ⟨_, hbad⟩ <;> [exact hbad h2; exact hbad h1]
        exact hk_ns (symmPart_of_areSync_symmPart hsync hstep_k.2.symm)
      · exact h hk_nc
  have hb_ne_fk : b ≠ f k := fun h ↦ not_mem_asymNbhd_of_mem_symmNbhd (h ▸ hk_symm) (.inl hb)
  have hb_symm_fk : D.symmPart.Adj b (f k) := by
    have hbfk_sg : D.toSimpleGraphInclusive.Adj b (f k) :=
      (wqt_adj_of_symmNbhd_asymNbhd hD hk_symm (.inl hb)).symm
    by_cases hk_eq : k = n₀ - 2
    · rw [hk_eq] at hbfk_sg ⊢
      by_cases heq : f (n₀ - 1) = f (n₀ - 2)
      · exact heq ▸ hb_symm_prev
      · exact symmPart_of_areSync_symmPart (wqt_sync_of_nonAdj hD
          ((toSimpleGraphInclusive_adj D b _).mpr ⟨hb_ne_prev, .inl hb_symm_prev.1⟩)
          hbfk_sg hprev_nadj_prev2) hb_symm_prev
    · have hk1_nc : f (k + 1) ∉ nbhdClosed D v := hk_max (k + 1) (by omega) (by omega)
      have hstep_k := (hfstep k (by omega)).2 fun h ↦ hk1_nc (symmNbhd_subset_nbhdClosed h)
      have hbk1_nadj := hnot_adj_chain (n₀ - 2 - (k + 1)) (k + 1) (by omega) (by omega)
      have hk1_sg : D.toSimpleGraphInclusive.Adj (f k) (f (k + 1)) :=
        (toSimpleGraphInclusive_adj D _ _).mpr ⟨hstep_k.1.symm, .inl hstep_k.2.2⟩
      exact (symmPart_of_areSync_symmPart
        (wqt_sync_of_nonAdj hD hbfk_sg.symm hk1_sg hbk1_nadj).symm hstep_k.2.symm).symm
  exact hmin (k + 1) (by omega) b (.inl hb) hm₀
    (isM3Chain_snoc ⟨f, hf0, rfl, fun i hi ↦ hfstep i (by omega)⟩
      ⟨fun hmem ↦ (hb_nsymm hmem).elim, fun _ ↦ ⟨hb_ne_fk, hb_symm_fk⟩⟩)

private lemma m3_not_mem_asymNbhd {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u x y y' b : V} (hu : u ∈ symmNbhd D v) (hx : x ∉ nbhdClosed D v)
    (hy : y ∈ m1Set D v u hu) (hy' : y' ∈ m1Set D v u hu) (hxy : D.symmPart.Adj x y)
    (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y') (hb : b ∈ asymNbhd D v)
    (hm₀ : ∃ m₀ ∈ m1Set D v u hu, ¬ D.symmPart.Adj b m₀) : ¬ MemM3 D v u b := by
  classical
  intro hb_m3
  have hex : ∃ n : ℕ, ∃ b' ∈ asymNbhd D v,
      (∃ m₀ ∈ m1Set D v u hu, ¬ D.symmPart.Adj b' m₀) ∧ IsM3Chain D v u b' n := by
    obtain ⟨n, hn⟩ := memM3_iff_exists_isM3Chain.mp hb_m3
    exact ⟨n, b, hb, hm₀, hn⟩
  let n₀ := Nat.find hex
  obtain ⟨b', hb', hm₀', hchain⟩ := Nat.find_spec hex
  have hmin : ∀ n < n₀, ∀ b'' ∈ asymNbhd D v,
      (∃ m₀ ∈ m1Set D v u hu, ¬ D.symmPart.Adj b'' m₀) → ¬ IsM3Chain D v u b'' n :=
    fun n hn b'' hb'' hm₀'' hc ↦ Nat.find_min hex hn ⟨b'', hb'', hm₀'', hc⟩
  rcases hb' with hb_in | hb_out
  · exact m3_not_mem_inOnlyNbhd_minimal hD hu hx hy hy' hxy hxy' hb_in hm₀' hchain hmin
  · have hu' : u ∈ symmNbhd D.reverse v := (symmNbhd_reverse D v).symm ▸ hu
    exact m3_not_mem_inOnlyNbhd_minimal hD.reverse hu'
      ((nbhdClosed_reverse D v).symm ▸ hx) ((m1Set_reverse hu hu').symm ▸ hy)
      ((m1Set_reverse hu hu').symm ▸ hy') ((symmPart_reverse D).symm ▸ hxy)
      ((toSimpleGraphInclusive_reverse D) ▸ hxy') ((inOnlyNbhd_reverse D v).symm ▸ hb_out)
      (by simpa [m1Set_reverse hu hu', symmPart_reverse] using hm₀')
      (isM3Chain_reverse_iff.mpr hchain) fun n hn b'' hb'' hm₀'' hc ↦
        hmin n hn b'' (asymNbhd_reverse D v ▸ hb'')
          (by simpa [m1Set_reverse hu hu', symmPart_reverse] using hm₀'')
          (isM3Chain_reverse_iff.mp hc)

private lemma m3_asym_not_adj_x_of_mem {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u x y y' h : V} (hu : u ∈ symmNbhd D v) (hx : x ∉ nbhdClosed D v)
    (hy : y ∈ m1Set D v u hu) (hy' : y' ∈ m1Set D v u hu) (hxy : D.symmPart.Adj x y)
    (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y') (hh : h ∈ asymNbhd D v) (hm3 : MemM3 D v u h) :
    ¬ D.toSimpleGraphInclusive.Adj h x := by
  have hsymm : ∀ m₀ ∈ m1Set D v u hu, D.symmPart.Adj h m₀ := by
    by_contra hnot; push Not at hnot
    exact m3_not_mem_asymNbhd hD hu hx hy hy' hxy hxy' hh hnot hm3
  exact m3_asym_not_adj_x hD hx (m1Set_subset hu hy') hxy' hh (hsymm y' hy')

private lemma m3_inOnly_adj_all {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u x y y' z : V} (hu : u ∈ symmNbhd D v) (hx : x ∉ nbhdClosed D v)
    (hy : y ∈ m1Set D v u hu) (hy' : y' ∈ m1Set D v u hu) (hxy : D.symmPart.Adj x y)
    (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y') (hz_in : z ∈ inOnlyNbhd D v)
    (hz_not : ¬ MemM3 D v u z) : ∀ h, MemM3 D v u h → D.asymPart.Adj z h := by
  have hz_ns : ¬ D.symmPart.Adj z y := fun hsym ↦
    hz_not (.nonsymm_symm (fun h ↦ not_mem_asymNbhd_of_mem_symmNbhd h (.inl hz_in))
      (m1Set_subset_memM3 hu hy)
      (fun h ↦ not_mem_asymNbhd_of_mem_symmNbhd (h ▸ m1Set_subset hu hy) (.inl hz_in)) hsym)
  obtain ⟨hzx_asym, hzm1_asym⟩ :=
    m3_inOnly_asymPart hD hu hx hy hy' hxy hxy' hz_in ⟨y, hy, hz_ns⟩
  intro h hh
  induction hh with
  | base => exact hzm1_asym u (mem_m1Set_self hu)
  | @symm_non h m hh_sym hm_m3 hna ih =>
    by_cases hhm : h = m
    · exact hhm ▸ ih
    · exact asymPart_of_areSync_out (wqt_sync_of_nonAdj hD
        ((toSimpleGraphInclusive_adj D z m).mpr ⟨fun heq ↦ hz_not (heq ▸ hm_m3), .inl ih.1⟩)
        (wqt_adj_of_symmNbhd_asymNbhd hD hh_sym (.inl hz_in)).symm
        fun hadj ↦ hna hadj.symm) ih
  | @nonsymm_symm h m hh_nsym hm_m3 hne hs ih =>
    have hzh_sg : D.toSimpleGraphInclusive.Adj z h := (wqt_adj_of_symm_asym hD
      ((toSimpleGraphInclusive_adj D m h).mpr ⟨hne.symm, .inl hs.2⟩) hs.symm
      ((toSimpleGraphInclusive_adj _ m z).mpr ⟨fun heq ↦ hz_not (heq ▸ hm_m3), .inr ih⟩)).symm
    rcases nbhd_cases hh_nsym with hh_v | hh_asym | hh_nc
    · exact hh_v ▸ (asymPart_adj D z v).mpr hz_in
    · have hh_nx := m3_asym_not_adj_x_of_mem hD hu hx hy hy' hxy hxy' hh_asym
        (.nonsymm_symm hh_nsym hm_m3 hne hs)
      have hzx_sg : D.toSimpleGraphInclusive.Adj z x := (toSimpleGraphInclusive_adj D z x).mpr
        ⟨fun heq ↦ hx (asymNbhd_subset_nbhdClosed (heq ▸ .inl hz_in)), .inl hzx_asym.1⟩
      exact asymPart_of_areSync_out
        (wqt_sync_of_nonAdj hD hzx_sg hzh_sg fun hadj ↦ hh_nx hadj.symm) hzx_asym
    · exact asymPart_of_areSync_out (wqt_sync_of_nonAdj hD
        (toSimpleGraphInclusive_adj_v_of_mem_asymNbhd (.inl hz_in)).symm hzh_sg
        fun hadj ↦ not_adj_v_of_not_mem_nbhdClosed hh_nc hadj.symm)
        ((asymPart_adj D z v).mpr hz_in)

private lemma m3_symmNbhd_adj_all {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u x y y' z : V} (hu : u ∈ symmNbhd D v) (hx : x ∉ nbhdClosed D v)
    (hy : y ∈ m1Set D v u hu) (hy' : y' ∈ m1Set D v u hu) (hxy : D.symmPart.Adj x y)
    (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y') (hz_symm : z ∈ symmNbhd D v)
    (hz_not : ¬ MemM3 D v u z) : ∀ h, MemM3 D v u h → D.symmPart.Adj z h := by
  have hz_adj_m3 : ∀ h, MemM3 D v u h → D.toSimpleGraphInclusive.Adj z h := fun h hh ↦ by
    by_contra hna; exact hz_not (.symm_non hz_symm hh hna)
  have hx_m3 : MemM3 D v u x := .nonsymm_symm (fun h ↦ hx (symmNbhd_subset_nbhdClosed h))
    (m1Set_subset_memM3 hu hy)
    (fun heq ↦ hx (symmNbhd_subset_nbhdClosed (heq ▸ m1Set_subset hu hy))) hxy
  have hzx_symm : D.symmPart.Adj z x :=
    (wqt_symmPart_of_not_nbhdClosed_symmNbhd hD hx hz_symm (hz_adj_m3 x hx_m3).symm).symm
  have hzy'_symm : D.symmPart.Adj z y' := symmPart_of_areSync_symmPart
    (wqt_sync_of_nonAdj hD (hz_adj_m3 x hx_m3)
      (hz_adj_m3 y' (m1Set_subset_memM3 hu hy')) hxy') hzx_symm
  have hz_m1_symm : ∀ m ∈ m1Set D v u hu, D.symmPart.Adj z m := fun m hm ↦
    symmPart_of_areSync_symmPart (m1Set_sync_of_forall_adj hD hu
      (fun m hm ↦ hz_adj_m3 m (m1Set_subset_memM3 hu hm)) hy' hm) hzy'_symm
  intro h hh
  induction hh with
  | base => exact hz_m1_symm u (mem_m1Set_self hu)
  | @symm_non h m hh_sym hm_m3 hna ih =>
    by_cases hhm : h = m
    · exact hhm ▸ ih
    · exact symmPart_of_areSync_symmPart (wqt_sync_of_nonAdj hD (hz_adj_m3 m hm_m3)
        (hz_adj_m3 h (.symm_non hh_sym hm_m3 hna)) fun hadj ↦ hna hadj.symm) ih
  | @nonsymm_symm h m hh_nsym hm_m3 hne hs _ =>
    have hzh_sg := hz_adj_m3 h (.nonsymm_symm hh_nsym hm_m3 hne hs)
    rcases nbhd_cases hh_nsym with hh_v | hh_asym | hh_nc
    · exact hh_v ▸ symmPart_of_mem_symmNbhd hz_symm
    · have hh_nx := m3_asym_not_adj_x_of_mem hD hu hx hy hy' hxy hxy' hh_asym
        (.nonsymm_symm hh_nsym hm_m3 hne hs)
      exact symmPart_of_areSync_symmPart (wqt_sync_of_nonAdj hD (hz_adj_m3 x hx_m3) hzh_sg
        fun hadj ↦ hh_nx hadj.symm) hzx_symm
    · exact (wqt_symmPart_of_not_nbhdClosed_symmNbhd hD hh_nc hz_symm hzh_sg.symm).symm

private lemma m3_not_closed_nadj_all {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u z : V} (hu : u ∈ symmNbhd D v) (hz_nc : z ∉ nbhdClosed D v)
    (hz_not : ¬ MemM3 D v u z) : ∀ h, MemM3 D v u h → ¬ D.toSimpleGraphInclusive.Adj z h := by
  have hz_nsym : z ∉ symmNbhd D v := fun h ↦ hz_nc (symmNbhd_subset_nbhdClosed h)
  have hz_notsymm : ∀ {h : V}, MemM3 D v u h → ¬ D.symmPart.Adj z h := fun hh hsym ↦
    hz_not (.nonsymm_symm hz_nsym hh (fun heq ↦ hz_not (heq ▸ hh)) hsym)
  intro h hh
  induction hh with
  | base =>
    intro hzu
    exact hz_notsymm .base (wqt_symmPart_of_not_nbhdClosed_symmNbhd hD hz_nc hu hzu)
  | @symm_non h m hh_sym hm_m3 hna _ =>
    intro hzh
    exact hz_notsymm (.symm_non hh_sym hm_m3 hna)
      (wqt_symmPart_of_not_nbhdClosed_symmNbhd hD hz_nc hh_sym hzh)
  | @nonsymm_symm h m hh_nsym hm_m3 hne hs ih =>
    intro hzh
    have hzh_asym : D.asymPart.toSimpleGraphInclusive.Adj h z :=
      (asymPart_graph_of_sg_not_symmPart hzh
        (hz_notsymm (.nonsymm_symm hh_nsym hm_m3 hne hs))).symm
    have hhm_sg : D.toSimpleGraphInclusive.Adj h m :=
      (toSimpleGraphInclusive_adj D h m).mpr ⟨hne, .inl hs.1⟩
    exact ih (wqt_adj_of_symm_asym hD hhm_sg hs hzh_asym).symm

private lemma m3_isNontrivialModule {D : Digraph V} (hD : D.IsWeaklyQuasiTransitive)
    {v u w x y y' b₀ : V} (hu : u ∈ symmNbhd D v) (hw : w ∈ m1Set D v u hu) (huw : u ≠ w)
    (hx : x ∉ nbhdClosed D v) (hy : y ∈ m1Set D v u hu) (hy' : y' ∈ m1Set D v u hu)
    (hxy : D.symmPart.Adj x y) (hxy' : ¬ D.toSimpleGraphInclusive.Adj x y')
    (hb₀ : b₀ ∈ asymNbhd D v) (hm₀ : ∃ m₀ ∈ m1Set D v u hu, ¬ D.symmPart.Adj b₀ m₀) :
    D.IsNontrivialModule {h | MemM3 D v u h} := by
  refine ⟨(isModule_iff_syncNeighbors ⟨u, (MemM3.base : MemM3 D v u u)⟩).mpr fun z hz_not ↦ ?_,
    ⟨u, (MemM3.base : MemM3 D v u u), w, m1Set_subset_memM3 hu hw, huw⟩, fun huniv ↦ ?_⟩
  · have hv_mem : MemM3 D v u v := .nonsymm_symm (fun h ↦ h.1 rfl) .base hu.1.symm
      (symmPart_of_mem_symmNbhd hu).symm
    have hz_ne_v : z ≠ v := fun heq ↦ hz_not (heq ▸ hv_mem)
    by_cases hz_symm : z ∈ symmNbhd D v
    · refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
      have hs₁ := m3_symmNbhd_adj_all hD hu hx hy hy' hxy hxy' hz_symm hz_not y₁ hy₁
      have hs₂ := m3_symmNbhd_adj_all hD hu hx hy hy' hxy hxy' hz_symm hz_not y₂ hy₂
      rw [areSyncNeighbors_iff_adj]
      exact ⟨.inl hs₁.2, iff_of_true hs₁.2 hs₂.2, iff_of_true hs₁.1 hs₂.1⟩
    · rcases nbhd_cases hz_symm with rfl | hz_asym | hz_nc
      · exact (hz_ne_v rfl).elim
      · rcases hz_asym with hz_in | hz_out
        · refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
          have ha₁ := m3_inOnly_adj_all hD hu hx hy hy' hxy hxy' hz_in hz_not y₁ hy₁
          have ha₂ := m3_inOnly_adj_all hD hu hx hy hy' hxy hxy' hz_in hz_not y₂ hy₂
          rw [areSyncNeighbors_iff_adj]
          exact ⟨.inr ha₁.1, iff_of_false ha₁.2 ha₂.2, iff_of_true ha₁.1 ha₂.1⟩
        · refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
          have hu' : u ∈ symmNbhd D.reverse v := (symmNbhd_reverse D v).symm ▸ hu
          have ha := fun h hm ↦ m3_inOnly_adj_all hD.reverse hu'
            ((nbhdClosed_reverse D v).symm ▸ hx) ((m1Set_reverse hu hu').symm ▸ hy)
            ((m1Set_reverse hu hu').symm ▸ hy') ((symmPart_reverse D).symm ▸ hxy)
            ((toSimpleGraphInclusive_reverse D) ▸ hxy') ((inOnlyNbhd_reverse D v).symm ▸ hz_out)
            (fun hr ↦ hz_not (memM3_reverse_iff.mp hr)) h (memM3_reverse_iff.mpr hm)
          rw [areSyncNeighbors_iff_adj]
          exact ⟨.inl (ha y₁ hy₁).1, iff_of_true (ha y₁ hy₁).1 (ha y₂ hy₂).1,
            iff_of_false (ha y₁ hy₁).2 (ha y₂ hy₂).2⟩
      · exact .inl fun y₀ hy₀ ↦ m3_not_closed_nadj_all hD hu hz_nc hz_not y₀ hy₀
  · exact m3_not_mem_asymNbhd hD hu hx hy hy' hxy hxy' hb₀ hm₀
      (Set.eq_univ_iff_forall.mp huniv b₀)

/-- **Nontrivial module theorem**: every weakly quasi-transitive digraph (on an arbitrary,
possibly infinite, vertex type) that is neither quasi-transitive nor symmetric admits a nontrivial
module (with no looplessness or finiteness assumption). -/
theorem IsWeaklyQuasiTransitive.exists_isNontrivialModule {D : Digraph V}
    (hD : D.IsWeaklyQuasiTransitive) (hnqt : ¬ D.IsQuasiTransitive) (hns : ¬ D.IsSymmetric) :
    ∃ S : Set V, D.IsNontrivialModule S := by
  have hex_triple :
      ∃ u v w : V, D.Adj u v ∧ D.Adj v w ∧ u ≠ w ∧ ¬ D.Adj u w ∧ ¬ D.Adj w u := by
    by_contra hnone; apply hnqt
    intro u v w huv hvw huw; by_contra hnot; push Not at hnot
    exact hnone ⟨u, v, w, huv, hvw, huw, hnot.1, hnot.2⟩
  obtain ⟨u, v, w, huv, hvw, huw_ne, huw_nadj, hwu_nadj⟩ := hex_triple
  have huv_ne : u ≠ v := fun heq ↦ huw_nadj (heq ▸ hvw)
  have hvw_ne : v ≠ w := fun heq ↦ huw_nadj (heq ▸ huv)
  have huw_nsg : ¬ D.toSimpleGraphInclusive.Adj u w := fun h ↦
    ((toSimpleGraphInclusive_adj D u w).mp h).2.elim huw_nadj hwu_nadj
  have hsync_uw : D.AreSyncNeighbors v u w :=
    wqt_sync_of_nonAdj hD ((toSimpleGraphInclusive_adj D v u).mpr ⟨huv_ne.symm, .inr huv⟩)
      ((toSimpleGraphInclusive_adj D v w).mpr ⟨hvw_ne, .inl hvw⟩) huw_nsg
  rw [areSyncNeighbors_iff_adj] at hsync_uw
  have hu_symm : u ∈ symmNbhd D v := ⟨huv_ne, huv, hsync_uw.2.2.mpr hvw⟩
  have hw_symm : w ∈ symmNbhd D v := ⟨hvw_ne.symm, hsync_uw.2.1.mp huv, hvw⟩
  have hw_m1 : w ∈ m1Set D v u hu_symm := mem_m1Set_of_nonAdj hu_symm hw_symm huw_ne huw_nsg
  rcases m1Set_isNontrivialModule_or_witness hD hu_symm hw_m1 huw_ne with
    hm1 | ⟨x, y, y', hx, hy, hy', hxy, hxy'⟩
  · exact ⟨m1Set D v u hu_symm, hm1⟩
  · by_cases hasym : (asymNbhd D v).Nonempty
    · by_cases hall : ∀ a ∈ asymNbhd D v, ∀ m ∈ m1Set D v u hu_symm, D.symmPart.Adj a m
      · obtain ⟨a₀, ha₀⟩ := hasym
        let K := D.asymPart.toSimpleGraphInclusive.connectedComponentMk v
        refine ⟨K.supp, isModule_asymPart_connectedComponent hD K, ?_, fun huniv ↦ ?_⟩
        · exact ⟨v, rfl, a₀, SimpleGraph.ConnectedComponent.sound
            (asymPart_graph_of_mem_asymNbhd ha₀).reachable, (ne_of_mem_asymNbhd ha₀).symm⟩
        · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (huniv ▸ Set.mem_univ x : x ∈ K.supp)
          exact hxy' ((toSimpleGraphInclusive_adj D x y').mpr
            ⟨fun heq ↦ hx (symmNbhd_subset_nbhdClosed (heq ▸ m1Set_subset hu_symm hy')),
              .inl (m2_walk_not_nbhdClosed_symmPart hD hu_symm hall p hx y' hy').1⟩)
      · push Not at hall
        obtain ⟨b₀, hb₀, m₀, hm₀, hbm₀⟩ := hall
        exact ⟨{h | MemM3 D v u h},
          m3_isNontrivialModule hD hu_symm hw_m1 huw_ne hx hy hy' hxy hxy' hb₀ ⟨m₀, hm₀, hbm₀⟩⟩
    · have hex_asym : ∃ f g : V, D.asymPart.Adj f g := by
        by_contra hnone; apply hns; intro a b hab; by_contra hba; exact hnone ⟨a, b, hab, hba⟩
      obtain ⟨f, g, hfg⟩ := hex_asym
      have hfg_ne : f ≠ g := fun heq ↦ hfg.2 (heq ▸ hfg.1)
      have hfg_sg : D.asymPart.toSimpleGraphInclusive.Adj f g :=
        (toSimpleGraphInclusive_adj _ f g).mpr ⟨hfg_ne, .inl hfg⟩
      let K := D.asymPart.toSimpleGraphInclusive.connectedComponentMk f
      refine ⟨K.supp, isModule_asymPart_connectedComponent hD K, ?_, fun huniv ↦ ?_⟩
      · exact ⟨f, rfl, g, (SimpleGraph.ConnectedComponent.sound hfg_sg.reachable).symm, hfg_ne⟩
      · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (huniv ▸ Set.mem_univ v : v ∈ K.supp)
        cases p with
        | nil => exact hasym ⟨g, Or.symm ((toSimpleGraphInclusive_adj _ v g).mp hfg_sg).2⟩
        | @cons _ b _ hvb _ =>
          exact hasym ⟨b, Or.symm ((toSimpleGraphInclusive_adj _ v b).mp hvb).2⟩

end NontrivialModule

/-! ### 3. Complete Finite Generative Characterization and Witnesses -/

section Characterization
universe u
variable {V : Type u}

/-- Every finite weakly quasi-transitive digraph belongs to `Digraph.WeaklyQuasiTransitiveGen`. -/
theorem IsWeaklyQuasiTransitive.weaklyQuasiTransitiveGen [Finite V] {D : Digraph V}
    (hD : D.IsWeaklyQuasiTransitive) : WeaklyQuasiTransitiveGen D := by
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ E : Digraph W, E.IsWeaklyQuasiTransitive → WeaklyQuasiTransitiveGen E from
    h (Fintype.card V) rfl D hD
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hcard E hE
    by_cases hqt : E.IsQuasiTransitive
    · let H : W → Digraph PUnit.{u + 1} := fun i ↦ ⟨fun _ _ ↦ E.Adj i i⟩
      have hφ : E.Iso (E.loopless.subst H) :=
        { toFun := fun i ↦ ⟨i, PUnit.unit⟩
          invFun := fun p ↦ p.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, PUnit.unit⟩ ↦ rfl
          map_rel_iff' := by
            intro a b
            change (E.loopless.subst H).Adj ⟨a, PUnit.unit⟩ ⟨b, PUnit.unit⟩ ↔ E.Adj a b
            by_cases hab : a = b
            · subst hab; rw [subst_adj_same]
            · rw [subst_adj_of_ne E.loopless H hab, loopless_adj]; exact ⟨And.left, (⟨·, hab⟩)⟩ }
      exact .of_iso hφ.symm (.subst
        (hqt.loopless.quasiTransitiveGen (isLoopless_loopless E)).weaklyQuasiTransitiveGen
        fun _ ↦ .of_isSymmetric fun _ _ h ↦ h)
    · by_cases hsymm : E.IsSymmetric
      · exact .of_isSymmetric hsymm
      · obtain ⟨S, hS⟩ := hE.exists_isNontrivialModule hqt hsymm
        obtain ⟨s₀, hs₀⟩ := hS.nonempty
        let _ : Fintype ↥(insert s₀ Sᶜ) := Fintype.ofFinite _
        let _ : ∀ u : ↥(insert s₀ Sᶜ), Fintype ↥(moduleFiber S s₀ u) :=
          fun _ ↦ Fintype.ofFinite _
        exact .of_iso (E.moduleContractIso hS.1 hs₀).symm (.subst
          (ih _ (hcard ▸ card_quotient_lt_of_isNontrivialModule hS s₀) rfl _ (hE.induce _))
          fun u ↦ ih _ (hcard ▸ card_moduleFiber_lt_of_isNontrivialModule hS s₀ u) rfl _
            (hE.induce _))

/-- **Generative characterization of finite weakly quasi-transitive digraphs**: on finite vertex
types, a digraph belongs to `Digraph.WeaklyQuasiTransitiveGen` ($\mathcal{W}$) if and only if it
is weakly quasi-transitive. -/
theorem weaklyQuasiTransitiveGen_iff_isWeaklyQuasiTransitive [Finite V] {D : Digraph V} :
    WeaklyQuasiTransitiveGen D ↔ D.IsWeaklyQuasiTransitive :=
  ⟨WeaklyQuasiTransitiveGen.isWeaklyQuasiTransitive,
    IsWeaklyQuasiTransitive.weaklyQuasiTransitiveGen⟩

/-- Concrete decomposition and separation witnesses: `wqtStrictFinFive` belongs to
`WeaklyQuasiTransitiveGen` and admits `{0, 1, 2, 3}` as a nontrivial module despite being neither
quasi-transitive nor symmetric; `(SimpleGraph.cycleGraph 5).toDigraph` lies in
`WeaklyQuasiTransitiveGen` outside `QuasiTransitiveGen`; and `directedCycle 4` lies outside
`WeaklyQuasiTransitiveGen`. -/
theorem exists_wqt_decomposition_witnesses :
    (WeaklyQuasiTransitiveGen wqtStrictFinFive ∧
      wqtStrictFinFive.IsNontrivialModule ({0, 1, 2, 3} : Set (Fin 5)) ∧
      ¬ wqtStrictFinFive.IsQuasiTransitive ∧ ¬ wqtStrictFinFive.IsSymmetric) ∧
    (WeaklyQuasiTransitiveGen (SimpleGraph.cycleGraph 5).toDigraph ∧
      ¬ QuasiTransitiveGen (SimpleGraph.cycleGraph 5).toDigraph) ∧
    ¬ WeaklyQuasiTransitiveGen (directedCycle 4) := by
  have hw := exists_wqt_hierarchy_witnesses
  have hm : wqtStrictFinFive.IsNontrivialModule ({0, 1, 2, 3} : Set (Fin 5)) := by
    refine ⟨(isModule_iff_syncNeighbors ⟨0, by simp⟩).mpr fun x hx ↦ ?_,
      ⟨0, by simp, 1, by simp, by decide⟩,
      fun h ↦ absurd (h.symm ▸ Set.mem_univ (4 : Fin 5)) (by simp)⟩
    have hx4 : x = 4 := by fin_cases x <;> simp_all
    subst hx4
    refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
    rw [areSyncNeighbors_iff_adj]
    fin_cases y₁ <;> fin_cases y₂ <;> simp_all [wqtStrictFinFive_adj]
  refine ⟨⟨hw.1.2.1.weaklyQuasiTransitiveGen, hm, hw.1.2.2.1, hw.1.2.2.2.1⟩,
    ⟨(SimpleGraph.cycleGraph 5).isSymmetric_toDigraph.weaklyQuasiTransitiveGen,
      fun h ↦ hw.2.1.2.2.1 h.isQuasiTransitive⟩,
    fun h ↦ hw.2.2.2 h.isWeaklyQuasiTransitive⟩

end Characterization

end Digraph
