/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.IntervalEdgeColoring.Impropriety

import PaperLib.Combinatorics.GraphFactor.Multigraph
import PaperLib.Combinatorics.SimpleGraph.GraphFactor.OneTwoFactor
import PaperLib.Combinatorics.SimpleGraph.IntervalEdgeColoring.BoundedDegreeFour
import TauCeti.Combinatorics.Graph.Simple

/-!
# Improper Interval Edge Colorings of Graphs with Maximum Degree at Most 5

Every finite loopless multigraph (`Graph α β`) in which every vertex has degree at most `5` admits
a `2`-improper interval `3`-edge-coloring with colors in `Fin 3`: at every vertex, each color
appears on at most `2` incident edges, and whenever colors `0` and `2` both occur at a vertex,
color `1` also occurs at that vertex. Applying this to `Graph.ofSimpleGraph G` yields a
`2`-improper interval edge coloring for every finite simple graph with maximum degree at most `5`.

The proof proceeds unconditionally under standard Lean axioms by strong induction on `V(G).ncard`:
- When every vertex has degree at least `3`, the underlying simple graph `G.toSimpleGraph`
  satisfies the Akiyama–Avis–Era `[1, 2]`-factor condition `|I| ≤ 2 |N(I)|` for every independent
  set `I`, so a `[1, 2]`-factor lifts to a color-`1` edge set `F` whose complement
  `G.deleteEdges F` has maximum degree at most `4` and is colored with `{0, 2}` via
  `PaperLib.Graph.exists_edgeColor_bool_ncard_le_two_of_degree_le_four`.
- When some vertex has degree at most `2`, deleting or suppressing that vertex reduces `V(G).ncard`,
  and the coloring extends back from the smaller multigraph.

## Main results

In `namespace PaperLib.Graph`:
- `exists_edgeColor_finThree_improperInterval_of_degree_le_five`

In `namespace PaperLib.SimpleGraph`:
- `exists_edgeLabeling_finThree_improperInterval_of_forall_ncard_neighborSet_le_five`
- `exists_isImproperIntervalColoring_two_of_forall_ncard_neighborSet_le_five`

## References

* C. J. Casselgren and P. A. Petrosyan, *Improper interval edge colorings of graphs*,
  Discrete Applied Mathematics 305 (2021), 164–178, Theorem 1.
* J. Akiyama, D. Avis, and H. Era, *On a {1, 2}-factor of a graph*, TRU Math. 16 (1980), 97–102.
* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

universe u v

namespace PaperLib

open scoped _root_.Graph

namespace Graph

/-! ### Auxiliary multigraph incidence and coloring helpers -/

/-- Local validity of a `2`-improper interval `3`-edge-coloring `c : β → Fin 3` at a vertex `w`. -/
private def IsGoodAt {α : Type u} {β : Type v} (G : _root_.Graph α β) (c : β → Fin 3)
    (w : α) : Prop :=
  (∀ k : Fin 3, (G.incidenceSet w ∩ {e | c e = k}).ncard ≤ 2) ∧
  ((∃ e ∈ G.incidenceSet w, c e = 0) → (∃ e ∈ G.incidenceSet w, c e = 2) →
    ∃ e ∈ G.incidenceSet w, c e = 1)

/-- Strong-induction hypothesis on all finite loopless multigraphs with `V(G').ncard < n`. -/
private def HasGoodForSmaller {α : Type u} {β : Type v} (n : ℕ) : Prop :=
  ∀ (G' : _root_.Graph α β) [G'.Loopless] [Finite V(G')] [Finite E(G')],
    V(G').ncard < n → (∀ w ∈ V(G'), G'.degree w ≤ 5) →
    ∃ c : β → Fin 3, ∀ w ∈ V(G'), IsGoodAt G' c w

private lemma loopless_of_le {α : Type u} {β : Type v} {H G : _root_.Graph α β}
    [G.Loopless] (hHG : H ≤ G) : H.Loopless where
  not_isLoopAt e x h := G.not_isLoopAt e x (h.mono hHG)

private lemma finite_incidenceSet_of_finite {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [Finite E(G)] (v : α) : (G.incidenceSet v).Finite :=
  (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet v)

private lemma loopSet_eq_empty_of_loopless {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [G.Loopless] (v : α) : G.loopSet v = ∅ := by
  ext e
  simp only [_root_.Graph.mem_loopSet, Set.mem_empty_iff_false, iff_false]
  exact G.not_isLoopAt e v

private lemma ncard_incidenceSet_eq_degree {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [G.Loopless] [Finite E(G)] (v : α) : (G.incidenceSet v).ncard = G.degree v := by
  have hd := G.degree_eq_ncard_add_ncard (finite_incidenceSet_of_finite G v)
  rw [loopSet_eq_empty_of_loopless G v, Set.ncard_empty, add_zero] at hd
  exact hd.symm

private lemma incidenceSet_deleteVerts_singleton {α : Type u} {β : Type v} (G : _root_.Graph α β)
    {v x : α} (hxv : x ≠ v) :
    (G.deleteVerts {v}).incidenceSet x = G.incidenceSet x \ G.incidenceSet v := by
  ext e
  simp only [_root_.Graph.mem_incidenceSet, Set.mem_sdiff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨⟨y, hy⟩, hnv⟩ ↦ ?_⟩
  · rw [_root_.Graph.deleteVerts_isLink, Set.mem_singleton_iff, Set.mem_singleton_iff] at hy
    refine ⟨⟨y, hy.1⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    rcases hz.left_eq_or_eq hy.1 with rfl | rfl
    · exact hy.2.1 rfl
    · exact hy.2.2 rfl
  · refine ⟨y, (_root_.Graph.deleteVerts_isLink G {v}).mpr ⟨hy, hxv, fun hyv ↦ ?_⟩⟩
    exact hnv ⟨x, hyv ▸ hy.symm⟩

private lemma finite_vertexSet_deleteVerts {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [Finite V(G)] (X : Set α) : Finite V(G.deleteVerts X) :=
  ((Set.toFinite V(G)).subset (by
    rw [_root_.Graph.vertexSet_deleteVerts]; exact Set.sdiff_subset)).to_subtype

private lemma finite_edgeSet_deleteVerts {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [Finite E(G)] (X : Set α) : Finite E(G.deleteVerts X) :=
  ((Set.toFinite E(G)).subset fun _ he ↦ by
    rw [_root_.Graph.edgeSet_deleteVerts] at he
    obtain ⟨_, _, h, _⟩ := he
    exact h.edge_mem).to_subtype

private lemma ncard_deleteVerts_singleton_lt {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [Finite V(G)] {v : α} (hv : v ∈ V(G)) :
    V(G.deleteVerts {v}).ncard < V(G).ncard := by
  rw [_root_.Graph.vertexSet_deleteVerts]
  exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hv) (Set.toFinite V(G))

private lemma ncard_inter_finThree_sum {β : Type v} {S : Set β} (hS : S.Finite) (c : β → Fin 3) :
    (S ∩ {e | c e = 0}).ncard + (S ∩ {e | c e = 1}).ncard + (S ∩ {e | c e = 2}).ncard =
      S.ncard := by
  have h01 : Disjoint (S ∩ {e | c e = 0}) (S ∩ {e | c e = 1}) :=
    Set.disjoint_left.mpr fun e h0 h1 ↦ by
      have h0' : c e = 0 := h0.2
      have h1' : c e = 1 := h1.2
      omega
  have h012 : Disjoint (S ∩ {e | c e = 0} ∪ S ∩ {e | c e = 1}) (S ∩ {e | c e = 2}) :=
    Set.disjoint_left.mpr fun e h01e h2e ↦ by
      have h2' : c e = 2 := h2e.2
      rcases h01e with h0e | h1e
      · have h0' : c e = 0 := h0e.2; omega
      · have h1' : c e = 1 := h1e.2; omega
  have hun : (S ∩ {e | c e = 0} ∪ S ∩ {e | c e = 1}) ∪ S ∩ {e | c e = 2} = S := by
    ext e
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · rcases he with (h0 | h1) | h2
      · exact h0.1
      · exact h1.1
      · exact h2.1
    · have hc : c e = 0 ∨ c e = 1 ∨ c e = 2 := by
        have := (c e).isLt
        omega
      rcases hc with hc | hc | hc
      · exact Or.inl (Or.inl ⟨he, hc⟩)
      · exact Or.inl (Or.inr ⟨he, hc⟩)
      · exact Or.inr ⟨he, hc⟩
  conv_rhs => rw [← hun]
  rw [Set.ncard_union_eq h012 ((hS.subset Set.inter_subset_left).union
    (hS.subset Set.inter_subset_left)) (hS.subset Set.inter_subset_left)]
  rw [Set.ncard_union_eq h01 (hS.subset Set.inter_subset_left) (hS.subset Set.inter_subset_left)]

private lemma isGoodAt_of_bij {α : Type u} {β : Type v} {G G' : _root_.Graph α β}
    [Finite E(G')] {c : β → Fin 3} {c' : β → Fin 3} {z : α}
    (hc' : IsGoodAt G' c' z) (φ : β → β)
    (hmaps : Set.MapsTo φ (G.incidenceSet z) (G'.incidenceSet z))
    (hinj : Set.InjOn φ (G.incidenceSet z))
    (hsurj : ∀ e' ∈ G'.incidenceSet z, ∃ e ∈ G.incidenceSet z, φ e = e')
    (hcol : ∀ e ∈ G.incidenceSet z, c e = c' (φ e)) :
    IsGoodAt G c z := by
  have hfin' : (G'.incidenceSet z).Finite := finite_incidenceSet_of_finite G' z
  refine ⟨fun k ↦ ?_, fun ⟨e0, he0, hc0⟩ ⟨e2, he2, hc2⟩ ↦ ?_⟩
  · have hmaps_k : Set.MapsTo φ (G.incidenceSet z ∩ {e | c e = k})
        (G'.incidenceSet z ∩ {e' | c' e' = k}) := by
      intro e ⟨he_inc, he_col⟩
      refine ⟨hmaps he_inc, ?_⟩
      change c' (φ e) = k
      rw [← hcol e he_inc]
      exact he_col
    exact (Set.ncard_le_ncard_of_injOn φ hmaps_k (hinj.mono Set.inter_subset_left)
      (hfin'.subset Set.inter_subset_left)).trans (hc'.1 k)
  · obtain ⟨e1', he1', hc1'⟩ := hc'.2
      ⟨φ e0, hmaps he0, (hcol e0 he0).symm.trans hc0⟩
      ⟨φ e2, hmaps he2, (hcol e2 he2).symm.trans hc2⟩
    obtain ⟨e1, he1, rfl⟩ := hsurj e1' he1'
    exact ⟨e1, he1, (hcol e1 he1).trans hc1'⟩

private lemma isGoodAt_congr {α : Type u} {β : Type v} {G G' : _root_.Graph α β}
    [Finite E(G')] {c c' : β → Fin 3} {z : α} (hc' : IsGoodAt G' c' z)
    (hinc : G.incidenceSet z = G'.incidenceSet z)
    (hcol : ∀ e ∈ G.incidenceSet z, c e = c' e) :
    IsGoodAt G c z :=
  isGoodAt_of_bij hc' id (fun _ h ↦ hinc ▸ h) (fun _ _ _ _ h ↦ h)
    (fun e' h ↦ ⟨e', hinc.symm ▸ h, rfl⟩) hcol

private lemma not_mem_incidenceSet_of_isLink_ne {α : Type u} {β : Type v} {G : _root_.Graph α β}
    {e : β} {a b z : α} (h : G.IsLink e a b) (hza : z ≠ a) (hzb : z ≠ b) :
    e ∉ G.incidenceSet z := by
  intro ⟨y, hy⟩
  rcases hy.left_eq_or_eq h with rfl | rfl
  · exact hza rfl
  · exact hzb rfl

/-! ### Base case: minimum degree at least 3 -/

private lemma exists_goodColoring_of_min_deg_ge_three {α : Type u} {β : Type v}
    (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ v ∈ V(G), G.degree v ≤ 5) (hδ : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    ∃ c : β → Fin 3, ∀ v ∈ V(G), IsGoodAt G c v := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have hcond : ∀ I : Finset V(G),
      (I : Set V(G)).Pairwise (fun u w ↦ ¬ G.toSimpleGraph.Adj u w) →
      I.card ≤ 2 * (Finset.univ.filter fun w : V(G) ↦
        ∃ a ∈ I, G.toSimpleGraph.Adj a w).card := by
    intro I hI
    set N : Finset V(G) := Finset.univ.filter fun w : V(G) ↦ ∃ a ∈ I, G.toSimpleGraph.Adj a w
    let inc : V(G) → Finset β := fun a ↦ (finite_incidenceSet_of_finite G a.val).toFinset
    have hdisj : (I : Set V(G)).PairwiseDisjoint inc := by
      intro a ha b hb hab
      change Disjoint (inc a) (inc b)
      rw [Finset.disjoint_left]
      intro e hea heb
      have hea' : e ∈ G.incidenceSet a.val :=
        (finite_incidenceSet_of_finite G a.val).mem_toFinset.mp hea
      have heb' : e ∈ G.incidenceSet b.val :=
        (finite_incidenceSet_of_finite G b.val).mem_toFinset.mp heb
      obtain ⟨_, hy⟩ := (G.mem_incidenceSet a.val e).mp hea'
      obtain ⟨_, hz⟩ := (G.mem_incidenceSet b.val e).mp heb'
      have hlink : G.IsLink e a.val b.val := by
        rcases hy.left_eq_or_eq hz with heq | heq
        · exact (hab (Subtype.ext heq)).elim
        · exact heq ▸ hz.symm
      exact hI ha hb hab ((_root_.Graph.toSimpleGraph_adj_iff a b).mpr hlink.adj)
    have hsub : I.biUnion inc ⊆ N.biUnion inc := by
      intro e he
      rw [Finset.mem_biUnion] at he ⊢
      obtain ⟨a, haI, hea⟩ := he
      have hea' : e ∈ G.incidenceSet a.val :=
        (finite_incidenceSet_of_finite G a.val).mem_toFinset.mp hea
      obtain ⟨b, hb⟩ := (G.mem_incidenceSet a.val e).mp hea'
      have hadj : G.toSimpleGraph.Adj a ⟨b, hb.right_mem⟩ :=
        (_root_.Graph.toSimpleGraph_adj_iff a ⟨b, hb.right_mem⟩).mpr hb.adj
      exact ⟨⟨b, hb.right_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haI, hadj⟩,
        (finite_incidenceSet_of_finite G b).mem_toFinset.mpr hb.symm.inc_left⟩
    have hcard_inc : ∀ a : V(G), (inc a).card = G.degree a.val := fun a ↦ by
      rw [← Set.ncard_coe_finset, (finite_incidenceSet_of_finite G a.val).coe_toFinset,
        ncard_incidenceSet_eq_degree G a.val]
    have hlow : 3 * I.card ≤ (I.biUnion inc).card := by
      rw [Finset.card_biUnion hdisj]
      calc 3 * I.card = ∑ _a ∈ I, 3 := by simp [mul_comm]
        _ ≤ ∑ a ∈ I, G.degree a.val := Finset.sum_le_sum fun a _ ↦ hδ a.val a.property
        _ = ∑ a ∈ I, (inc a).card := Finset.sum_congr rfl fun a _ ↦ (hcard_inc a).symm
    have hhigh : (N.biUnion inc).card ≤ 5 * N.card := by
      calc (N.biUnion inc).card
          ≤ ∑ w ∈ N, (inc w).card := Finset.card_biUnion_le
        _ = ∑ w ∈ N, G.degree w.val := Finset.sum_congr rfl fun w _ ↦ hcard_inc w
        _ ≤ ∑ _w ∈ N, 5 := Finset.sum_le_sum fun w _ ↦ hΔ w.val w.property
        _ = 5 * N.card := by simp [mul_comm]
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨H, hH⟩ :=
    PaperLib.SimpleGraph.hasGFFactor_one_two_of_forall_indep_le_two_mul hcond
  rw [_root_.SimpleGraph.isGFFactor_iff_degree] at hH
  have hex_edge :
      ∀ s ∈ H.edgeFinset, ∃ e : β, ∀ x y : V(G), s = s(x, y) → G.IsLink e x.val y.val := by
    intro s hs
    induction s using Sym2.ind with | _ a b =>
    have hadj : G.toSimpleGraph.Adj a b := hH.1 (_root_.SimpleGraph.mem_edgeFinset.mp hs)
    obtain ⟨e, he⟩ := (_root_.Graph.toSimpleGraph_adj_iff a b).mp hadj
    refine ⟨e, fun x y hxy ↦ ?_⟩
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  let pick : {s // s ∈ H.edgeFinset} → β := fun s ↦ (hex_edge s.val s.property).choose
  have hpick_spec : ∀ (s : {s // s ∈ H.edgeFinset}) (x y : V(G)),
      s.val = s(x, y) → G.IsLink (pick s) x.val y.val :=
    fun s x y hxy ↦ (hex_edge s.val s.property).choose_spec x y hxy
  have hpick_inj : Function.Injective pick := by
    intro s₁ s₂ heq
    rcases s₁ with ⟨t₁, ht₁⟩
    rcases s₂ with ⟨t₂, ht₂⟩
    induction t₁ using Sym2.ind with | _ x₁ y₁ =>
    induction t₂ using Sym2.ind with | _ x₂ y₂ =>
    have h1 := hpick_spec ⟨s(x₁, y₁), ht₁⟩ x₁ y₁ rfl
    have h2 := hpick_spec ⟨s(x₂, y₂), ht₂⟩ x₂ y₂ rfl
    rw [heq] at h1
    have hsym := h1.isLink_iff_sym2_eq.mp h2
    rw [Sym2.eq_iff] at hsym
    refine Subtype.ext ?_
    rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [Subtype.ext hx, Subtype.ext hy]
    · simp [Subtype.ext hx, Subtype.ext hy, Sym2.eq_swap]
  let F : Set β := Set.range pick
  have hF_deg : ∀ v : V(G), (G.incidenceSet v.val ∩ F).ncard = H.degree v := by
    intro v
    rw [← H.card_incidenceFinset_eq_degree v, ← Set.ncard_coe_finset]
    refine (Set.ncard_congr
      (fun s hs ↦ pick ⟨s, _root_.SimpleGraph.mem_edgeFinset.mpr
        (_root_.SimpleGraph.mem_incidenceFinset.mp hs).1⟩) ?_ ?_ ?_).symm
    · intro s hs
      obtain ⟨hsE, hsv⟩ := _root_.SimpleGraph.mem_incidenceFinset.mp hs
      induction s using Sym2.ind with | _ a b =>
      have hl := hpick_spec ⟨s(a, b), _root_.SimpleGraph.mem_edgeFinset.mpr hsE⟩ a b rfl
      refine ⟨?_, ⟨⟨s(a, b), _root_.SimpleGraph.mem_edgeFinset.mpr hsE⟩, rfl⟩⟩
      rw [Sym2.mem_iff] at hsv
      rcases hsv with rfl | rfl
      · exact hl.inc_left
      · exact hl.inc_right
    · intro s₁ s₂ _ _ heq
      exact Subtype.ext_iff.mp (hpick_inj heq)
    · intro e ⟨he_inc, s, hs_eq⟩
      rcases s with ⟨t, ht⟩
      induction t using Sym2.ind with | _ a b =>
      have hl := hpick_spec ⟨s(a, b), ht⟩ a b rfl
      rw [← hs_eq] at he_inc
      obtain ⟨_, hy⟩ := (G.mem_incidenceSet v.val (pick ⟨s(a, b), ht⟩)).mp he_inc
      have hv_mem : v ∈ s(a, b) := by
        rw [Sym2.mem_iff]
        rcases hy.left_eq_or_eq hl with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      exact ⟨s(a, b), _root_.SimpleGraph.mem_incidenceFinset.mpr
        ⟨_root_.SimpleGraph.mem_edgeFinset.mp ht, hv_mem⟩, hs_eq⟩
  let R := G.deleteEdges F
  let _ := loopless_of_le (_root_.Graph.deleteEdges_le : R ≤ G)
  have : Finite V(R) :=
    (_root_.Graph.vertexSet_deleteEdges G F ▸ Set.toFinite V(G)).to_subtype
  have : Finite E(R) := ((Set.toFinite E(G)).subset (by
    rw [_root_.Graph.edgeSet_deleteEdges]; exact Set.sdiff_subset)).to_subtype
  have hR_deg : ∀ v ∈ V(R), R.degree v ≤ 4 := fun v hv ↦ by
    have hvG : v ∈ V(G) := _root_.Graph.vertexSet_deleteEdges G F ▸ hv
    have hd := G.degree_deleteEdges_add_ncard_inter F (finite_incidenceSet_of_finite G v)
    rw [loopSet_eq_empty_of_loopless G v, Set.empty_inter, Set.ncard_empty, add_zero,
      hF_deg ⟨v, hvG⟩] at hd
    change R.degree v + H.degree ⟨v, hvG⟩ = G.degree v at hd
    have h1 := (hH.2 ⟨v, hvG⟩).1
    have h5 := hΔ v hvG
    omega
  obtain ⟨cR, hcR⟩ := exists_edgeColor_bool_ncard_le_two_of_degree_le_four R hR_deg
  let c : β → Fin 3 := fun e ↦ if e ∈ F then 1 else if cR e then 2 else 0
  refine ⟨c, fun v hv ↦ ⟨?_, fun _ _ ↦ ?_⟩⟩
  · rintro ⟨_ | _ | _ | m, hm⟩
    · change (G.incidenceSet v ∩ {e | c e = 0}).ncard ≤ 2
      have heq : G.incidenceSet v ∩ {e | c e = 0} = R.incidenceSet v ∩ {e | cR e = false} := by
        ext e
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, R, _root_.Graph.incidenceSet_deleteEdges,
          Set.mem_sdiff, c]
        by_cases heF : e ∈ F <;> cases cR e <;> simp [heF]
      rw [heq]
      exact hcR v (_root_.Graph.vertexSet_deleteEdges G F ▸ hv) false
    · change (G.incidenceSet v ∩ {e | c e = 1}).ncard ≤ 2
      have heq : G.incidenceSet v ∩ {e | c e = 1} = G.incidenceSet v ∩ F := by
        ext e
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, c]
        by_cases heF : e ∈ F <;> cases cR e <;> simp [heF]
      rw [heq, hF_deg ⟨v, hv⟩]
      exact (hH.2 ⟨v, hv⟩).2
    · change (G.incidenceSet v ∩ {e | c e = 2}).ncard ≤ 2
      have heq : G.incidenceSet v ∩ {e | c e = 2} = R.incidenceSet v ∩ {e | cR e = true} := by
        ext e
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, R, _root_.Graph.incidenceSet_deleteEdges,
          Set.mem_sdiff, c]
        by_cases heF : e ∈ F <;> cases cR e <;> simp [heF]
      rw [heq]
      exact hcR v (_root_.Graph.vertexSet_deleteEdges G F ▸ hv) true
    · omega
  · have hpos : 0 < (G.incidenceSet v ∩ F).ncard := by
      rw [hF_deg ⟨v, hv⟩]
      exact (hH.2 ⟨v, hv⟩).1
    obtain ⟨e, he_inc, heF⟩ :=
      Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    exact ⟨e, he_inc, by simp [c, heF]⟩

/-! ### Inductive step cases for a vertex of degree at most 2 -/

private lemma exists_goodColoring_of_deg_zero {α : Type u} {β : Type v}
    (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ w ∈ V(G), G.degree w ≤ 5) {v : α} (hvV : v ∈ V(G)) (hv : G.degree v = 0)
    (ih : HasGoodForSmaller.{u, v} (α := α) (β := β) V(G).ncard) :
    ∃ c : β → Fin 3, ∀ w ∈ V(G), IsGoodAt G c w := by
  have hv_empty : G.incidenceSet v = ∅ :=
    (Set.ncard_eq_zero (finite_incidenceSet_of_finite G v)).mp
      ((ncard_incidenceSet_eq_degree G v).trans hv)
  let G' := G.deleteVerts {v}
  let _ := loopless_of_le (_root_.Graph.deleteVerts_le : G' ≤ G)
  let _ := finite_vertexSet_deleteVerts G {v}
  let _ := finite_edgeSet_deleteVerts G {v}
  have hinc_eq : ∀ w : α, w ≠ v → G'.incidenceSet w = G.incidenceSet w := fun w hwv ↦ by
    rw [incidenceSet_deleteVerts_singleton G hwv, hv_empty, Set.sdiff_empty]
  have hΔ' : ∀ w ∈ V(G'), G'.degree w ≤ 5 := fun w hw ↦ by
    have hwv : w ≠ v := (_root_.Graph.vertexSet_deleteVerts G {v} ▸ hw).2
    have hwG : w ∈ V(G) := (_root_.Graph.vertexSet_deleteVerts G {v} ▸ hw).1
    rw [← ncard_incidenceSet_eq_degree G' w, hinc_eq w hwv, ncard_incidenceSet_eq_degree G w]
    exact hΔ w hwG
  obtain ⟨c, hc⟩ := ih G' (ncard_deleteVerts_singleton_lt G hvV) hΔ'
  refine ⟨c, fun w hw ↦ ?_⟩
  by_cases hwv : w = v
  · subst hwv
    exact ⟨fun k ↦ by rw [hv_empty, Set.empty_inter, Set.ncard_empty]; exact Nat.zero_le 2,
      fun ⟨e, he, _⟩ _ ↦ by rw [hv_empty] at he; exact he.elim⟩
  · have hw' : w ∈ V(G') := _root_.Graph.vertexSet_deleteVerts G {v} ▸ ⟨hw, hwv⟩
    exact isGoodAt_congr (hc w hw') (hinc_eq w hwv).symm fun _ _ ↦ rfl

private lemma exists_goodColoring_of_deg_one {α : Type u} {β : Type v}
    (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ w ∈ V(G), G.degree w ≤ 5) {v : α} (hvV : v ∈ V(G)) (hv : G.degree v = 1)
    (ih : HasGoodForSmaller.{u, v} (α := α) (β := β) V(G).ncard) :
    ∃ c : β → Fin 3, ∀ w ∈ V(G), IsGoodAt G c w := by
  classical
  obtain ⟨e₀, hv_eq⟩ := Set.ncard_eq_one.mp ((ncard_incidenceSet_eq_degree G v).trans hv)
  have he₀_v : G.Inc e₀ v := (G.mem_incidenceSet v e₀).mp (hv_eq ▸ Set.mem_singleton e₀)
  obtain ⟨u, he₀⟩ := he₀_v
  have huv : u ≠ v := he₀.ne.symm
  have huV : u ∈ V(G) := he₀.right_mem
  let G' := G.deleteVerts {v}
  let _ := loopless_of_le (_root_.Graph.deleteVerts_le : G' ≤ G)
  let _ := finite_vertexSet_deleteVerts G {v}
  let _ := finite_edgeSet_deleteVerts G {v}
  have hinc_sdiff : ∀ w : α, w ≠ v → G'.incidenceSet w = G.incidenceSet w \ {e₀} := fun w hwv ↦ by
    rw [incidenceSet_deleteVerts_singleton G hwv, hv_eq]
  have hΔ' : ∀ w ∈ V(G'), G'.degree w ≤ 5 := fun w hw ↦ by
    have hwv : w ≠ v := (_root_.Graph.vertexSet_deleteVerts G {v} ▸ hw).2
    have hwG : w ∈ V(G) := (_root_.Graph.vertexSet_deleteVerts G {v} ▸ hw).1
    rw [← ncard_incidenceSet_eq_degree G' w, hinc_sdiff w hwv]
    exact (Set.ncard_le_ncard Set.sdiff_subset (finite_incidenceSet_of_finite G w)).trans
      ((ncard_incidenceSet_eq_degree G w).trans_le (hΔ w hwG))
  obtain ⟨c', hc'⟩ := ih G' (ncard_deleteVerts_singleton_lt G hvV) hΔ'
  have hu' : u ∈ V(G') := _root_.Graph.vertexSet_deleteVerts G {v} ▸ ⟨huV, huv⟩
  have he₀_u : e₀ ∈ G.incidenceSet u := he₀.symm.inc_left
  have hu_card : (G'.incidenceSet u).ncard + 1 = (G.incidenceSet u).ncard := by
    rw [hinc_sdiff u huv]
    exact Set.ncard_sdiff_singleton_add_one he₀_u (finite_incidenceSet_of_finite G u)
  let n : Fin 3 → ℕ := fun k ↦ (G'.incidenceSet u ∩ {e | c' e = k}).ncard
  have hn_le : ∀ j : Fin 3, n j ≤ 2 := fun j ↦ (hc' u hu').1 j
  have hn_sum : n 0 + n 1 + n 2 ≤ 4 := by
    have hsum := ncard_inter_finThree_sum (finite_incidenceSet_of_finite G' u) c'
    have h5 := (ncard_incidenceSet_eq_degree G u).trans_le (hΔ u huV)
    change n 0 + n 1 + n 2 = _ at hsum
    omega
  let k₀ : Fin 3 := if n 1 < 2 then 1 else if n 0 < 2 then 0 else 2
  have hk₀_lt : n k₀ < 2 := by
    dsimp only [k₀]
    split_ifs with h1 h0
    exacts [h1, h0, by have := hn_le 0; have := hn_le 1; omega]
  let c : β → Fin 3 := fun e ↦ if e = e₀ then k₀ else c' e
  refine ⟨c, fun w hw ↦ ?_⟩
  by_cases hwv : w = v
  · subst hwv
    refine ⟨fun k ↦ ?_, fun ⟨ea, hea, hca⟩ ⟨eb, heb, hcb⟩ ↦ ?_⟩
    · rw [hv_eq]
      exact (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton e₀)).trans
        (by rw [Set.ncard_singleton]; omega)
    · rw [hv_eq, Set.mem_singleton_iff] at hea heb
      subst hea; subst heb; rw [hca] at hcb; exact absurd hcb (by decide)
  · by_cases hwu : w = u
    · subst hwu
      have hu_union : G.incidenceSet w = insert e₀ (G'.incidenceSet w) := by
        rw [hinc_sdiff w huv, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he₀_u]
      have he₀_not : e₀ ∉ G'.incidenceSet w := by
        rw [hinc_sdiff w huv]; exact fun h ↦ h.2 rfl
      refine ⟨fun j ↦ ?_, fun _ _ ↦ ?_⟩
      · by_cases hkj : k₀ = j
        · have hinter_eq : G.incidenceSet w ∩ {e | c e = j} =
              insert e₀ (G'.incidenceSet w ∩ {e | c' e = j}) := by
            ext e
            simp only [hu_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq, c]
            by_cases he0 : e = e₀
            · subst he0; simp [hkj]
            · simp [he0]
          have hnot_sub : e₀ ∉ G'.incidenceSet w ∩ {e | c' e = j} := fun h ↦ he₀_not h.1
          rw [hinter_eq, Set.ncard_insert_of_notMem hnot_sub
            ((finite_incidenceSet_of_finite G' w).subset Set.inter_subset_left)]
          change n j + 1 ≤ 2
          rw [← hkj]
          exact Nat.succ_le_of_lt hk₀_lt
        · have hinter_eq : G.incidenceSet w ∩ {e | c e = j} =
              G'.incidenceSet w ∩ {e | c' e = j} := by
            ext e
            simp only [hu_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_ofPred_eq, c]
            by_cases he0 : e = e₀
            · subst he0; simp [hkj, he₀_not]
            · simp [he0]
          rw [hinter_eq]
          exact hn_le j
      · by_cases h1 : n 1 < 2
        · exact ⟨e₀, he₀_u, by simp [c, k₀, h1]⟩
        · obtain ⟨e, he_inc, he_col⟩ :=
            Set.nonempty_of_ncard_ne_zero (show n 1 ≠ 0 by omega)
          have hne0 : e ≠ e₀ := fun h ↦ he₀_not (h ▸ he_inc)
          have he_col' : c' e = 1 := he_col
          exact ⟨e, hu_union ▸ Set.mem_insert_of_mem e₀ he_inc, by simp [c, hne0, he_col']⟩
    · have hw' : w ∈ V(G') := _root_.Graph.vertexSet_deleteVerts G {v} ▸ ⟨hw, hwv⟩
      have he₀_not : e₀ ∉ G.incidenceSet w :=
        not_mem_incidenceSet_of_isLink_ne he₀ hwv hwu
      have hinc_w : G.incidenceSet w = G'.incidenceSet w := by
        rw [hinc_sdiff w hwv, Set.sdiff_singleton_eq_self he₀_not]
      refine isGoodAt_congr (hc' w hw') hinc_w fun e he ↦ ?_
      have hne0 : e ≠ e₀ := fun h ↦ he₀_not (h ▸ he)
      simp [c, hne0]

private lemma deg_two_parallel_aux (n0 n1 n2 : ℕ) (hn0 : n0 ≤ 2) (hn1 : n1 ≤ 2) (hn2 : n2 ≤ 2)
    (hsum : n0 + n1 + n2 ≤ 3) (j : Fin 3) :
    let ks : Fin 3 × Fin 3 :=
      if n1 = 0 then (1, 1)
      else if n1 = 1 then if n0 ≤ 1 then (1, 0) else (1, 2)
      else if n0 = 0 then (0, 0) else (2, 2)
    let nj : ℕ := if j = 0 then n0 else if j = 1 then n1 else n2
    (if ks.1 = j then 1 else 0) + (if ks.2 = j then 1 else 0) + nj ≤ 2 := by
  intro ks nj
  by_cases h1 : n1 = 0
  · have hks : ks = (1, 1) := by simp [ks, h1]
    rw [hks]; fin_cases j <;> simp [nj] <;> omega
  · by_cases h1' : n1 = 1
    · by_cases h0 : n0 ≤ 1
      · have hks : ks = (1, 0) := by simp [ks, h1', h0]
        rw [hks]; fin_cases j <;> simp [nj] <;> omega
      · have hks : ks = (1, 2) := by simp [ks, h1', h0]
        rw [hks]; fin_cases j <;> simp [nj] <;> omega
    · by_cases h0' : n0 = 0
      · have hks : ks = (0, 0) := by simp [ks, h1, h1', h0']
        rw [hks]; fin_cases j <;> simp [nj] <;> omega
      · have hks : ks = (2, 2) := by simp [ks, h1, h1', h0']
        rw [hks]; fin_cases j <;> simp [nj] <;> omega

private lemma exists_goodColoring_of_deg_two_parallel {α : Type u} {β : Type v}
    (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ w ∈ V(G), G.degree w ≤ 5) {v u : α} {e₁ e₂ : β}
    (hvV : v ∈ V(G)) (huV : u ∈ V(G)) (h12 : e₁ ≠ e₂) (huv : u ≠ v)
    (hv_eq : G.incidenceSet v = {e₁, e₂})
    (he₁ : G.IsLink e₁ v u) (he₂ : G.IsLink e₂ v u)
    (ih : HasGoodForSmaller.{u, v} (α := α) (β := β) V(G).ncard) :
    ∃ c : β → Fin 3, ∀ w ∈ V(G), IsGoodAt G c w := by
  classical
  let G' := G.deleteVerts {v}
  let _ := loopless_of_le (_root_.Graph.deleteVerts_le : G' ≤ G)
  let _ := finite_vertexSet_deleteVerts G {v}
  let _ := finite_edgeSet_deleteVerts G {v}
  have hinc_sdiff : ∀ w : α, w ≠ v → G'.incidenceSet w = G.incidenceSet w \ {e₁, e₂} :=
    fun w hwv ↦ by rw [incidenceSet_deleteVerts_singleton G hwv, hv_eq]
  have hΔ' : ∀ w ∈ V(G'), G'.degree w ≤ 5 := fun w hw ↦ by
    have hwv : w ≠ v := (_root_.Graph.vertexSet_deleteVerts G {v} ▸ hw).2
    have hwG : w ∈ V(G) := (_root_.Graph.vertexSet_deleteVerts G {v} ▸ hw).1
    rw [← ncard_incidenceSet_eq_degree G' w, hinc_sdiff w hwv]
    exact (Set.ncard_le_ncard Set.sdiff_subset (finite_incidenceSet_of_finite G w)).trans
      ((ncard_incidenceSet_eq_degree G w).trans_le (hΔ w hwG))
  obtain ⟨c', hc'⟩ := ih G' (ncard_deleteVerts_singleton_lt G hvV) hΔ'
  have hu' : u ∈ V(G') := _root_.Graph.vertexSet_deleteVerts G {v} ▸ ⟨huV, huv⟩
  have he₁_u : e₁ ∈ G.incidenceSet u := he₁.symm.inc_left
  have he₂_u : e₂ ∈ G.incidenceSet u := he₂.symm.inc_left
  have hpair_sub : {e₁, e₂} ⊆ G.incidenceSet u := by
    intro e he
    rcases he with rfl | rfl
    exacts [he₁_u, he₂_u]
  have hu_card : (G'.incidenceSet u).ncard + 2 = (G.incidenceSet u).ncard := by
    rw [hinc_sdiff u huv, ← Set.ncard_sdiff_add_ncard_of_subset hpair_sub
      (finite_incidenceSet_of_finite G u), Set.ncard_pair h12]
  let n : Fin 3 → ℕ := fun k ↦ (G'.incidenceSet u ∩ {e | c' e = k}).ncard
  have hn_le : ∀ j : Fin 3, n j ≤ 2 := fun j ↦ (hc' u hu').1 j
  have hn_sum : n 0 + n 1 + n 2 ≤ 3 := by
    have hsum := ncard_inter_finThree_sum (finite_incidenceSet_of_finite G' u) c'
    have h5 := (ncard_incidenceSet_eq_degree G u).trans_le (hΔ u huV)
    change n 0 + n 1 + n 2 = _ at hsum
    omega
  let ks : Fin 3 × Fin 3 :=
    if n 1 = 0 then (1, 1)
    else if n 1 = 1 then if n 0 ≤ 1 then (1, 0) else (1, 2)
    else if n 0 = 0 then (0, 0) else (2, 2)
  let c : β → Fin 3 := fun e ↦ if e = e₁ then ks.1 else if e = e₂ then ks.2 else c' e
  have hv_nogap : ¬ ((ks.1 = 0 ∧ ks.2 = 2) ∨ (ks.1 = 2 ∧ ks.2 = 0)) := by
    dsimp only [ks]; split_ifs <;> decide
  refine ⟨c, fun w hw ↦ ?_⟩
  by_cases hwv : w = v
  · subst hwv
    refine ⟨fun k ↦ ?_, fun ⟨ea, hea, hca⟩ ⟨eb, heb, hcb⟩ ↦ ?_⟩
    · rw [hv_eq]
      exact (Set.ncard_le_ncard Set.inter_subset_left
        ((Set.finite_singleton e₂).insert e₁)).trans
        ((Set.ncard_insert_le e₁ {e₂}).trans (by rw [Set.ncard_singleton]))
    · rw [hv_eq] at hea heb
      rcases hea with rfl | rfl <;> rcases heb with rfl | rfl
      · rw [hca] at hcb; exact absurd hcb (by decide)
      · simp only [c, ↓reduceIte, h12.symm] at hca hcb
        exact (hv_nogap (Or.inl ⟨hca, hcb⟩)).elim
      · simp only [c, ↓reduceIte, h12.symm] at hca hcb
        exact (hv_nogap (Or.inr ⟨hcb, hca⟩)).elim
      · rw [hca] at hcb; exact absurd hcb (by decide)
  · by_cases hwu : w = u
    · subst hwu
      have hu_union : G.incidenceSet w = {e₁, e₂} ∪ G'.incidenceSet w := by
        rw [hinc_sdiff w huv, Set.union_sdiff_self, Set.union_eq_right.mpr hpair_sub]
      have he₁_not : e₁ ∉ G'.incidenceSet w := by
        rw [hinc_sdiff w huv]; exact fun h ↦ h.2 (Or.inl rfl)
      have he₂_not : e₂ ∉ G'.incidenceSet w := by
        rw [hinc_sdiff w huv]; exact fun h ↦ h.2 (Or.inr rfl)
      refine ⟨fun j ↦ ?_, fun _ _ ↦ ?_⟩
      · let A : Set β := if ks.1 = j then {e₁} else ∅
        let B : Set β := if ks.2 = j then {e₂} else ∅
        have hsub_j : G.incidenceSet w ∩ {e | c e = j} ⊆
            (A ∪ B) ∪ (G'.incidenceSet w ∩ {e | c' e = j}) := by
          intro e ⟨he_inc, he_col⟩
          rw [hu_union] at he_inc
          rcases he_inc with (rfl | rfl) | he'
          · refine Or.inl (Or.inl ?_)
            have hk : ks.1 = j := by simpa [c] using he_col
            simp [A, hk]
          · refine Or.inl (Or.inr ?_)
            have hk : ks.2 = j := by simpa [c, h12.symm] using he_col
            simp [B, hk]
          · refine Or.inr ⟨he', ?_⟩
            have hne1 : e ≠ e₁ := fun h ↦ he₁_not (h ▸ he')
            have hne2 : e ≠ e₂ := fun h ↦ he₂_not (h ▸ he')
            simpa [c, hne1, hne2] using he_col
        have hA_fin : A.Finite := by by_cases h : ks.1 = j <;> simp [A, h]
        have hB_fin : B.Finite := by by_cases h : ks.2 = j <;> simp [B, h]
        have hG'_fin : (G'.incidenceSet w ∩ {e | c' e = j}).Finite :=
          (finite_incidenceSet_of_finite G' w).subset Set.inter_subset_left
        have hA_card : A.ncard ≤ if ks.1 = j then 1 else 0 := by
          by_cases h : ks.1 = j <;> simp [A, h]
        have hB_card : B.ncard ≤ if ks.2 = j then 1 else 0 := by
          by_cases h : ks.2 = j <;> simp [B, h]
        have hle := Set.ncard_le_ncard hsub_j ((hA_fin.union hB_fin).union hG'_fin)
        have hu1 := Set.ncard_union_le (A ∪ B) (G'.incidenceSet w ∩ {e | c' e = j})
        have hu2 := Set.ncard_union_le A B
        have hnj : (G'.incidenceSet w ∩ {e | c' e = j}).ncard = n j := rfl
        have hcard_j : (G.incidenceSet w ∩ {e | c e = j}).ncard ≤
            (if ks.1 = j then 1 else 0) + (if ks.2 = j then 1 else 0) + n j := by
          omega
        have hnj_eq : n j = if j = 0 then n 0 else if j = 1 then n 1 else n 2 := by
          fin_cases j <;> rfl
        have haux := deg_two_parallel_aux (n 0) (n 1) (n 2)
          (hn_le 0) (hn_le 1) (hn_le 2) hn_sum j
        dsimp only at haux
        rw [← hnj_eq] at haux
        exact hcard_j.trans haux
      · by_cases h1 : n 1 = 0
        · exact ⟨e₁, he₁_u, by simp [c, ks, h1]⟩
        · obtain ⟨e, he_inc, he_col⟩ :=
            Set.nonempty_of_ncard_ne_zero h1
          have hne1 : e ≠ e₁ := fun h ↦ he₁_not (h ▸ he_inc)
          have hne2 : e ≠ e₂ := fun h ↦ he₂_not (h ▸ he_inc)
          have he_col' : c' e = 1 := he_col
          exact ⟨e, hu_union ▸ Or.inr he_inc, by simp [c, hne1, hne2, he_col']⟩
    · have hw' : w ∈ V(G') := _root_.Graph.vertexSet_deleteVerts G {v} ▸ ⟨hw, hwv⟩
      have he₁_not : e₁ ∉ G.incidenceSet w :=
        not_mem_incidenceSet_of_isLink_ne he₁ hwv hwu
      have he₂_not : e₂ ∉ G.incidenceSet w :=
        not_mem_incidenceSet_of_isLink_ne he₂ hwv hwu
      have hinc_w : G.incidenceSet w = G'.incidenceSet w := by
        rw [hinc_sdiff w hwv]
        ext e
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ ⟨h, fun h1 ↦ he₁_not (h1 ▸ h), fun h2 ↦ he₂_not (h2 ▸ h)⟩, And.left⟩
      refine isGoodAt_congr (hc' w hw') hinc_w fun e he ↦ ?_
      have hne1 : e ≠ e₁ := fun h ↦ he₁_not (h ▸ he)
      have hne2 : e ≠ e₂ := fun h ↦ he₂_not (h ▸ he)
      simp [c, hne1, hne2]

private def suppressTwo {α : Type u} {β : Type v} (G : _root_.Graph α β)
    (v u w : α) (e₁ : β) (huV : u ∈ V(G)) (hwV : w ∈ V(G))
    (huv : u ≠ v) (hwv : w ≠ v) : _root_.Graph α β where
  vertexSet := V(G) \ {v}
  edgeSet := insert e₁ (E(G.deleteVerts {v}))
  IsLink e x y :=
    (e = e₁ ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) ∨
      (e ≠ e₁ ∧ (G.deleteVerts {v}).IsLink e x y)
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, h₁⟩ | ⟨hne₁, h₁⟩ <;> rcases h₂ with ⟨h2, h₂⟩ | ⟨hne₂, h₂⟩
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl]
    · exact (hne₂ rfl).elim
    · exact (hne₁ h2).elim
    · exact (G.deleteVerts {v}).eq_or_eq_of_isLink_of_isLink h₁ h₂
  edge_mem_iff_exists_isLink e := by
    by_cases he : e = e₁
    · subst he
      exact ⟨fun _ ↦ ⟨u, w, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, fun _ ↦ Set.mem_insert _ _⟩
    · simp only [Set.mem_insert_iff, he, false_or, ne_eq, not_false_eq_true, true_and,
        _root_.Graph.edge_mem_iff_exists_isLink]
      exact ⟨fun ⟨x, y, h⟩ ↦ ⟨x, y, Or.inr h⟩, fun ⟨x, y, h⟩ ↦ by
        rcases h with h' | h'
        · exact False.elim h'.1
        · exact ⟨x, y, h'⟩⟩
  left_mem_of_isLink e _ _ h := by
    rcases h with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, h⟩
    exacts [⟨huV, huv⟩, ⟨hwV, hwv⟩,
      _root_.Graph.vertexSet_deleteVerts G {v} ▸ (G.deleteVerts {v}).left_mem_of_isLink h]

private lemma exists_goodColoring_of_deg_two_suppress {α : Type u} {β : Type v}
    (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ w ∈ V(G), G.degree w ≤ 5) {v u w : α} {e₁ e₂ : β}
    (hvV : v ∈ V(G)) (huV : u ∈ V(G)) (hwV : w ∈ V(G))
    (h12 : e₁ ≠ e₂) (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w)
    (hv_eq : G.incidenceSet v = {e₁, e₂})
    (he₁ : G.IsLink e₁ v u) (he₂ : G.IsLink e₂ v w)
    (ih : HasGoodForSmaller.{u, v} (α := α) (β := β) V(G).ncard) :
    ∃ c : β → Fin 3, ∀ z ∈ V(G), IsGoodAt G c z := by
  classical
  let G' := suppressTwo G v u w e₁ huV hwV huv hwv
  have hG'_loop : G'.Loopless := ⟨fun e x h ↦ by
    rcases h with ⟨_, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | ⟨_, h⟩
    · exact huw h
    · exact huw h.symm
    · exact G.not_isLoopAt e x (h.mono _root_.Graph.deleteVerts_le)⟩
  have hG'_finV : Finite V(G') :=
    ((Set.toFinite V(G)).subset Set.sdiff_subset).to_subtype
  have hG'_finE : Finite E(G') := by
    have hsub : E(G') ⊆ insert e₁ E(G) := by
      intro e he
      rcases he with rfl | he
      · exact Set.mem_insert _ _
      · rw [_root_.Graph.edgeSet_deleteVerts] at he
        obtain ⟨_, _, hxy, _⟩ := he
        exact Set.mem_insert_of_mem _ hxy.edge_mem
    exact ((Set.toFinite E(G)).insert e₁ |>.subset hsub).to_subtype
  have hlt : V(G').ncard < V(G).ncard :=
    Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hvV) (Set.toFinite V(G))
  have he₁_not_w : e₁ ∉ G.incidenceSet w :=
    not_mem_incidenceSet_of_isLink_ne he₁ hwv huw.symm
  have he₂_not_u : e₂ ∉ G.incidenceSet u :=
    not_mem_incidenceSet_of_isLink_ne he₂ huv huw
  have hinc_u : G'.incidenceSet u = G.incidenceSet u := by
    ext e
    simp only [_root_.Graph.mem_incidenceSet]
    by_cases h1 : e = e₁
    · subst h1
      exact ⟨fun _ ↦ he₁.symm.inc_left,
        fun _ ↦ ⟨w, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    · have hG'e : G'.Inc e u ↔ (G.deleteVerts {v}).Inc e u := by
        constructor
        · rintro ⟨y, hy⟩
          rcases hy with ⟨he, _⟩ | ⟨_, hy⟩
          · exact (h1 he).elim
          · exact ⟨y, hy⟩
        · rintro ⟨y, hy⟩
          exact ⟨y, Or.inr ⟨h1, hy⟩⟩
      rw [hG'e]
      change e ∈ (G.deleteVerts {v}).incidenceSet u ↔ e ∈ G.incidenceSet u
      rw [incidenceSet_deleteVerts_singleton G huv, hv_eq]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨And.left, fun h ↦ ⟨h, h1, fun h2 ↦ he₂_not_u (h2 ▸ h)⟩⟩
  let φ : β → β := fun e ↦ if e = e₂ then e₁ else e
  have hinc_w_iff : ∀ e, e ∈ G'.incidenceSet w ↔
      e = e₁ ∨ (e ∈ G.incidenceSet w ∧ e ≠ e₂) := fun e ↦ by
    simp only [_root_.Graph.mem_incidenceSet]
    by_cases h1 : e = e₁
    · subst h1
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨u, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
    · have hG'e : G'.Inc e w ↔ (G.deleteVerts {v}).Inc e w := by
        constructor
        · rintro ⟨y, hy⟩
          rcases hy with ⟨he, _⟩ | ⟨_, hy⟩
          · exact (h1 he).elim
          · exact ⟨y, hy⟩
        · rintro ⟨y, hy⟩
          exact ⟨y, Or.inr ⟨h1, hy⟩⟩
      rw [hG'e]
      change e ∈ (G.deleteVerts {v}).incidenceSet w ↔ e = e₁ ∨ (e ∈ G.incidenceSet w ∧ e ≠ e₂)
      rw [incidenceSet_deleteVerts_singleton G hwv, hv_eq]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, h1, false_or, ne_eq]
  have hmaps_w : Set.MapsTo φ (G.incidenceSet w) (G'.incidenceSet w) := fun e he ↦ by
    rw [hinc_w_iff]
    by_cases h2 : e = e₂
    · exact Or.inl (by simp [φ, h2])
    · have hφ : φ e = e := by simp [φ, h2]
      rw [hφ]
      exact Or.inr ⟨he, h2⟩
  have hinj_w : Set.InjOn φ (G.incidenceSet w) := fun a ha b hb hab ↦ by
    dsimp only [φ] at hab
    split_ifs at hab with ha2 hb2
    exacts [ha2.trans hb2.symm, (he₁_not_w (hab ▸ hb)).elim,
      (he₁_not_w (hab.symm ▸ ha)).elim, hab]
  have hsurj_w : ∀ e' ∈ G'.incidenceSet w, ∃ e ∈ G.incidenceSet w, φ e = e' := fun e' he' ↦ by
    rw [hinc_w_iff] at he'
    rcases he' with rfl | ⟨he', hne2⟩
    · exact ⟨e₂, he₂.symm.inc_left, by simp [φ]⟩
    · exact ⟨e', he', by simp [φ, hne2]⟩
  have hinc_other : ∀ z : α, z ≠ v → z ≠ u → z ≠ w → G'.incidenceSet z = G.incidenceSet z :=
    fun z hzv hzu hzw ↦ by
    have he₁_not_z : e₁ ∉ G.incidenceSet z :=
      not_mem_incidenceSet_of_isLink_ne he₁ hzv hzu
    have he₂_not_z : e₂ ∉ G.incidenceSet z :=
      not_mem_incidenceSet_of_isLink_ne he₂ hzv hzw
    ext e
    by_cases h1 : e = e₁
    · subst h1
      have hnotL : e ∉ G'.incidenceSet z := fun ⟨y, hy⟩ ↦ by
        rcases hy with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hne, _⟩
        exacts [hzu rfl, hzw rfl, hne rfl]
      exact ⟨fun h ↦ (hnotL h).elim, fun h ↦ (he₁_not_z h).elim⟩
    · simp only [_root_.Graph.mem_incidenceSet]
      have hG'e : G'.Inc e z ↔ (G.deleteVerts {v}).Inc e z := by
        constructor
        · rintro ⟨y, hy⟩
          rcases hy with ⟨he, _⟩ | ⟨_, hy⟩
          · exact (h1 he).elim
          · exact ⟨y, hy⟩
        · rintro ⟨y, hy⟩
          exact ⟨y, Or.inr ⟨h1, hy⟩⟩
      rw [hG'e]
      change e ∈ (G.deleteVerts {v}).incidenceSet z ↔ e ∈ G.incidenceSet z
      rw [incidenceSet_deleteVerts_singleton G hzv, hv_eq]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨And.left, fun h ↦ ⟨h, h1, fun h2 ↦ he₂_not_z (h2 ▸ h)⟩⟩
  have hΔ' : ∀ z ∈ V(G'), G'.degree z ≤ 5 := fun z hz ↦ by
    have hzv : z ≠ v := hz.2
    have hzG : z ∈ V(G) := hz.1
    rw [← ncard_incidenceSet_eq_degree G' z]
    by_cases hzu : z = u
    · subst hzu
      rw [hinc_u, ncard_incidenceSet_eq_degree G z]
      exact hΔ z hzG
    · by_cases hzw : z = w
      · subst hzw
        have hnc : (G.incidenceSet z).ncard = (G'.incidenceSet z).ncard :=
          Set.ncard_congr (fun e _ ↦ φ e) (fun e he ↦ hmaps_w he)
            (fun a b ha hb h ↦ hinj_w ha hb h)
            (fun e' he' ↦ let ⟨e, he, h⟩ := hsurj_w e' he'; ⟨e, he, h⟩)
        rw [← hnc, ncard_incidenceSet_eq_degree G z]
        exact hΔ z hzG
      · rw [hinc_other z hzv hzu hzw, ncard_incidenceSet_eq_degree G z]
        exact hΔ z hzG
  obtain ⟨c', hc'⟩ := ih G' hlt hΔ'
  let c : β → Fin 3 := fun e ↦ c' (φ e)
  refine ⟨c, fun z hz ↦ ?_⟩
  by_cases hzv : z = v
  · subst hzv
    refine ⟨fun k ↦ ?_, fun ⟨ea, hea, hca⟩ ⟨eb, heb, hcb⟩ ↦ ?_⟩
    · rw [hv_eq]
      exact (Set.ncard_le_ncard Set.inter_subset_left
        ((Set.finite_singleton e₂).insert e₁)).trans
        ((Set.ncard_insert_le e₁ {e₂}).trans (by rw [Set.ncard_singleton]))
    · rw [hv_eq] at hea heb
      have hc_a : c ea = c' e₁ := by
        rcases hea with rfl | rfl <;> simp [c, φ, h12]
      have hc_b : c eb = c' e₁ := by
        rcases heb with rfl | rfl <;> simp [c, φ, h12]
      rw [hca] at hc_a
      rw [hcb] at hc_b
      rw [← hc_a] at hc_b
      exact absurd hc_b (by decide)
  · have hz' : z ∈ V(G') := ⟨hz, hzv⟩
    by_cases hzu : z = u
    · subst hzu
      refine isGoodAt_congr (hc' z hz') hinc_u.symm fun e he ↦ ?_
      have hne2 : e ≠ e₂ := fun h ↦ he₂_not_u (h ▸ he)
      simp [c, φ, hne2]
    · by_cases hzw : z = w
      · subst hzw
        exact isGoodAt_of_bij (hc' z hz') φ hmaps_w hinj_w hsurj_w fun _ _ ↦ rfl
      · refine isGoodAt_congr (hc' z hz') (hinc_other z hzv hzu hzw).symm fun e he ↦ ?_
        have hne2 : e ≠ e₂ := fun h ↦ not_mem_incidenceSet_of_isLink_ne he₂ hzv hzw (h ▸ he)
        simp [c, φ, hne2]

/-! ### Main theorems for multigraphs and simple graphs of maximum degree at most 5 -/

/-- Every finite loopless multigraph in which every vertex has degree at most `5` admits a
`2`-improper interval `3`-edge-coloring with colors in `Fin 3`. -/
theorem exists_edgeColor_finThree_improperInterval_of_degree_le_five
    {α : Type u} {β : Type v} (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ v ∈ V(G), G.degree v ≤ 5) :
    ∃ c : β → Fin 3,
      (∀ v ∈ V(G), ∀ k : Fin 3, (G.incidenceSet v ∩ {e | c e = k}).ncard ≤ 2) ∧
      (∀ v ∈ V(G),
        (∃ e ∈ G.incidenceSet v, c e = 0) → (∃ e ∈ G.incidenceSet v, c e = 2) →
          ∃ e ∈ G.incidenceSet v, c e = 1) := by
  suffices h : ∀ (n : ℕ) (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)],
      V(G).ncard = n → (∀ v ∈ V(G), G.degree v ≤ 5) →
      ∃ c : β → Fin 3, ∀ v ∈ V(G), IsGoodAt G c v by
    obtain ⟨c, hc⟩ := h V(G).ncard G rfl hΔ
    exact ⟨c, fun v hv k ↦ (hc v hv).1 k, fun v hv ↦ (hc v hv).2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ _ hn hΔ
    have ih' : HasGoodForSmaller.{u, v} (α := α) (β := β) V(G).ncard :=
      fun G' _ _ _ hlt hΔ' ↦ ih V(G').ncard (hn ▸ hlt) G' rfl hΔ'
    by_cases hδ : ∀ v ∈ V(G), 3 ≤ G.degree v
    · exact exists_goodColoring_of_min_deg_ge_three G hΔ hδ
    · push Not at hδ
      obtain ⟨v, hvV, hv_lt⟩ := hδ
      have hcases : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 := by omega
      rcases hcases with hv0 | hv1 | hv2
      · exact exists_goodColoring_of_deg_zero G hΔ hvV hv0 ih'
      · exact exists_goodColoring_of_deg_one G hΔ hvV hv1 ih'
      · obtain ⟨e₁, e₂, h12, hv_eq⟩ :=
          Set.ncard_eq_two.mp ((ncard_incidenceSet_eq_degree G v).trans hv2)
        have he₁_v : G.Inc e₁ v :=
          (G.mem_incidenceSet v e₁).mp (hv_eq ▸ Set.mem_insert e₁ _)
        have he₂_v : G.Inc e₂ v :=
          (G.mem_incidenceSet v e₂).mp
            (hv_eq ▸ Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))
        obtain ⟨u, he₁⟩ := he₁_v
        obtain ⟨w, he₂⟩ := he₂_v
        have huv : u ≠ v := he₁.ne.symm
        have hwv : w ≠ v := he₂.ne.symm
        have huV : u ∈ V(G) := he₁.right_mem
        have hwV : w ∈ V(G) := he₂.right_mem
        by_cases huw : u = w
        · subst huw
          exact exists_goodColoring_of_deg_two_parallel G hΔ hvV huV h12 huv hv_eq he₁ he₂ ih'
        · exact exists_goodColoring_of_deg_two_suppress G hΔ hvV huV hwV h12 huv hwv huw
            hv_eq he₁ he₂ ih'

end Graph

/-! ### Simple graphs of maximum degree at most 5 -/

namespace SimpleGraph

open _root_.SimpleGraph

private lemma graphOfSimpleGraph_loopless {V : Type u} (G : _root_.SimpleGraph V) :
    (_root_.Graph.ofSimpleGraph G).Loopless :=
  _root_.Graph.loopless_iff_forall_ne_of_adj.mpr fun _ _ h ↦
    ((_root_.Graph.ofSimpleGraph_adj_iff _ _).mp h).ne

/-- Every finite simple graph in which every vertex has at most `5` neighbors admits an edge
`3`-coloring in `Fin 3` in which each color appears on at most `2` edges incident to each vertex
and color `1` appears whenever both `0` and `2` appear. -/
theorem exists_edgeLabeling_finThree_improperInterval_of_forall_ncard_neighborSet_le_five
    {V : Type u} [Finite V] {G : _root_.SimpleGraph V}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ 5) :
    ∃ C : G.EdgeLabeling (Fin 3),
      (∀ (v : V) (k : Fin 3), (C.incidentColorNeighbors v k).ncard ≤ 2) ∧
      (∀ v : V, (0 : Fin 3) ∈ C.incidentColorSet v → (2 : Fin 3) ∈ C.incidentColorSet v →
        (1 : Fin 3) ∈ C.incidentColorSet v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Gg := _root_.Graph.ofSimpleGraph G
  let _ := graphOfSimpleGraph_loopless G
  have hΔg : ∀ v ∈ V(Gg), Gg.degree v ≤ 5 := fun v _ ↦ by
    have hdeg : Gg.degree v = G.degree v := _root_.Graph.degree_ofSimpleGraph G v
    have hnb : (G.neighborSet v).ncard = G.degree v := G.ncard_neighborSet v
    have := hΔ v
    omega
  obtain ⟨c, hc_mult, hc_gap⟩ :=
    PaperLib.Graph.exists_edgeColor_finThree_improperInterval_of_degree_le_five Gg hΔg
  let C : G.EdgeLabeling (Fin 3) :=
    EdgeLabeling.mk (fun u v _ ↦ c s(u, v)) (fun _ _ _ ↦ congrArg c Sym2.eq_swap)
  refine ⟨C, fun v k ↦ ?_, fun v h0 h2 ↦ ?_⟩
  · have hfin : (Gg.incidenceSet v ∩ {e | c e = k}).Finite := Set.toFinite _
    have hmaps : Set.MapsTo (fun u : V ↦ s(v, u)) (C.incidentColorNeighbors v k)
        (Gg.incidenceSet v ∩ {e | c e = k}) := by
      intro u hu
      obtain ⟨hadj, hcol⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu
      refine ⟨?_, ?_⟩
      · rw [_root_.Graph.mem_incidenceSet]
        exact ⟨u, rfl, G.mem_edgeSet.mpr hadj⟩
      · rw [← hcol, EdgeLabeling.get_eq]
        rfl
    have hinj : Set.InjOn (fun u : V ↦ s(v, u)) (C.incidentColorNeighbors v k) := by
      intro u₁ _ u₂ hu₂ heq
      obtain ⟨h₂, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu₂
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨hv, _⟩
      · exact h
      · exact (h₂.ne hv).elim
    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin).trans
      (hc_mult v (Set.mem_univ v) k)
  · obtain ⟨u₀, hu₀, hcol₀⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp h0
    obtain ⟨u₂, hu₂, hcol₂⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp h2
    have h0' : ∃ e ∈ Gg.incidenceSet v, c e = 0 :=
      ⟨s(v, u₀), (Gg.mem_incidenceSet v s(v, u₀)).mpr ⟨u₀, rfl, G.mem_edgeSet.mpr hu₀⟩,
        by rw [← hcol₀, EdgeLabeling.get_eq]; rfl⟩
    have h2' : ∃ e ∈ Gg.incidenceSet v, c e = 2 :=
      ⟨s(v, u₂), (Gg.mem_incidenceSet v s(v, u₂)).mpr ⟨u₂, rfl, G.mem_edgeSet.mpr hu₂⟩,
        by rw [← hcol₂, EdgeLabeling.get_eq]; rfl⟩
    obtain ⟨s, hs, hcs⟩ := hc_gap v (Set.mem_univ v) h0' h2'
    obtain ⟨y, hy⟩ := (Gg.mem_incidenceSet v s).mp hs
    have hy' : s = s(v, y) ∧ s ∈ G.edgeSet := by simpa [Gg] using hy
    have hadj : G.Adj v y := G.mem_edgeSet.mp (hy'.1 ▸ hy'.2)
    refine EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨y, hadj, ?_⟩
    rw [EdgeLabeling.get_eq]
    change c s(v, y) = 1
    exact hy'.1 ▸ hcs

/-- Every finite simple graph in which every vertex has at most `5` neighbors admits a
`2`-improper interval edge coloring. -/
theorem exists_isImproperIntervalColoring_two_of_forall_ncard_neighborSet_le_five
    {V : Type u} [Finite V] {G : _root_.SimpleGraph V}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ 5) :
    ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring 2 C := by
  obtain ⟨C, hC_mult, hC_gap⟩ :=
    exists_edgeLabeling_finThree_improperInterval_of_forall_ncard_neighborSet_le_five hΔ
  let g : Fin 3 → ℕ := fun k ↦ k.val + 1
  have hg : Function.Injective g := fun a b h ↦ Fin.ext (by dsimp only [g] at h; omega)
  let C' : G.EdgeLabeling ℕ := C.compRight g
  refine ⟨C', fun v ↦ ?_, fun v c ↦ ⟨C'.finite_incidentColorNeighbors_of_finite v c, ?_⟩⟩
  · rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    fin_cases a <;> fin_cases b <;> dsimp only [g] at hza hzb
    · exact ⟨0, ha, by simp [g]; omega⟩
    · rcases (by omega : z = 1 ∨ z = 2) with rfl | rfl; exacts [⟨0, ha, rfl⟩, ⟨1, hb, rfl⟩]
    · rcases (by omega : z = 1 ∨ z = 2 ∨ z = 3) with rfl | rfl | rfl
      exacts [⟨0, ha, rfl⟩, ⟨1, hC_gap v ha hb, rfl⟩, ⟨2, hb, rfl⟩]
    · omega
    · exact ⟨1, ha, by simp [g]; omega⟩
    · rcases (by omega : z = 2 ∨ z = 3) with rfl | rfl; exacts [⟨1, ha, rfl⟩, ⟨2, hb, rfl⟩]
    · omega
    · omega
    · exact ⟨2, ha, by simp [g]; omega⟩
  · by_cases hc : c ∈ Set.range g
    · obtain ⟨k, rfl⟩ := hc
      rw [C.incidentColorNeighbors_compRight_of_injective hg v k]; exact hC_mult v k
    · rw [C.incidentColorNeighbors_compRight_eq_empty g v hc, Set.ncard_empty]; exact Nat.zero_le 2

end SimpleGraph

end PaperLib
