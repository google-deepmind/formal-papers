module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.TensorPower
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Berge
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring
import TauCeti.Combinatorics.Graph.Matching.VertexCover
import TauCeti.Combinatorics.Graph.Simple

/-!
# Perfection of Lexicographic, Cartesian, and Tensor Graph Products

This module proves three foundational perfection theorems for graph products directly in Lean with
standard axioms (avoiding any appeal to the Strong Perfect Graph Theorem):

1. **Lexicographic product with an edgeless graph** (`\label{thm:sg_lex_prod_bot_perfect}`): for
   any graph `G` and nonempty type `W`, `G.lexProd (⊥ : SimpleGraph W)` is perfect if and only if
   `G` is perfect (`SimpleGraph.isPerfect_lexProd_bot_iff`).
2. **Cartesian product of complete graphs** (`\label{thm:sg_top_box_prod_top_perfect}`): for
   arbitrary types `α` and `β`, `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)` is perfect
   (`SimpleGraph.isPerfect_top_boxProd_top`), proved by realizing every finite induced subgraph as
   the line graph of a finite bipartite graph and applying Kőnig's edge-coloring theorem.
3. **Tensor product of complete graphs** (`\label{thm:sg_top_tensor_prod_top_perfect}`): for
   arbitrary types `α` and `β`, `(⊤ : SimpleGraph α).tensorProd (⊤ : SimpleGraph β)` is perfect
   (`SimpleGraph.isPerfect_top_tensorProd_top`), proved via Kőnig's vertex-cover / matching minimax
   theorem on the corresponding finite bipartite graph.

Concrete perfection witnesses (`K₄ □ K₄`, `K₄ × K₄`) and sharpness counterexamples (`K₃ × K₃ × K₃`,
`C₅ □ K₂`, empty-fiber `lexProd`) are established in `\label{prop:sg_perfect_prod_witnesses}`.

## Main declarations

* `SimpleGraph.isPerfect_lexProd_bot_iff`, `SimpleGraph.IsPerfect.lexProd_bot`: perfection of
  `G.lexProd (⊥ : SimpleGraph W)` for `[Nonempty W]`.
* `SimpleGraph.isPerfect_top_boxProd_top`, `SimpleGraph.isPerfect_completeGraph_boxProd`:
  perfection of `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)`.
* `SimpleGraph.isPerfect_top_tensorProd_top`, `SimpleGraph.isPerfect_completeGraph_tensorProd`:
  perfection of `(⊤ : SimpleGraph α).tensorProd (⊤ : SimpleGraph β)`.
* `SimpleGraph.isPerfect_top_fin_four_boxProd`, `SimpleGraph.isPerfect_top_fin_four_tensorProd`,
  `SimpleGraph.not_isPerfect_top_fin_three_tensorPow_three`,
  `SimpleGraph.not_isPerfect_cycleGraph_five_boxProd_top_fin_two`,
  `SimpleGraph.lexProd_empty_isPerfect_witness`: witnesses and sharpness counterexamples.
-/

@[expose] public section

namespace SimpleGraph

open scoped Graph

section LexProdBot

variable {V W : Type*}

/-- If `G : SimpleGraph V` is perfect, then `G.lexProd (⊥ : SimpleGraph W)` is perfect for any
vertex type `W` (no nonemptiness needed in the forward direction). -/
theorem IsPerfect.lexProd_bot {G : SimpleGraph V} (hG : G.IsPerfect) :
    (G.lexProd (⊥ : SimpleGraph W)).IsPerfect := by
  classical
  intro S hS
  let T : Set V := Prod.fst '' S
  have hT : T.Finite := hS.image Prod.fst
  have hGT : (G.induce T).chromaticNumber = (G.induce T).cliqueNum := hG hT
  have : Finite S := hS.to_subtype
  have : Finite T := hT.to_subtype
  obtain ⟨c, hc⟩ := (G.induce T).exists_isNClique_cliqueNum
  let k : ℕ := (G.induce T).cliqueNum
  have hcol_T : (G.induce T).Colorable k := by
    rw [← chromaticNumber_le_iff_colorable, hGT]
  obtain ⟨col⟩ := hcol_T
  let H := (G.lexProd (⊥ : SimpleGraph W)).induce S
  have hH_col : H.Colorable k := by
    refine ⟨⟨fun p ↦ col ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, fun {p q} hpq ↦ ?_⟩⟩
    apply col.valid
    rw [induce_adj] at hpq ⊢
    rcases lexProd_adj.mp hpq with hadj | ⟨_, hbot⟩
    · exact hadj
    · exact False.elim hbot
  have hchi_le : H.chromaticNumber ≤ k := hH_col.chromaticNumber_le
  have hchoose : ∀ x : T, ∃ w : W, (x.1, w) ∈ S := by
    rintro ⟨v, p, hp, rfl⟩
    exact ⟨p.2, hp⟩
  let lift : T → S := fun x ↦ ⟨(x.1, (hchoose x).choose), (hchoose x).choose_spec⟩
  have hlift_inj : Function.Injective lift := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : S ↦ z.1.1) hxy)
  let cS : Finset S := c.map ⟨lift, hlift_inj⟩
  have hcS_cl : H.IsClique (cS : Set S) := by
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg lift h)
    have hadj_T : (G.induce T).Adj x y := hc.isClique hx hy hxy
    rw [induce_adj] at hadj_T ⊢
    exact Or.inl hadj_T
  have hcard_cS : cS.card = k := by
    simpa [cS] using hc.card_eq
  have hk_le : (k : ℕ∞) ≤ H.cliqueNum := by
    have := hcS_cl.card_le_cliqueNum
    rw [hcard_cS] at this
    exact Nat.cast_le.mpr this
  exact le_antisymm (hchi_le.trans hk_le) H.cliqueNum_le_chromaticNumber

/-- **Perfection of Lexicographic Products with Empty Graphs**: for a nonempty type `W`,
`G.lexProd (⊥ : SimpleGraph W)` is perfect if and only if `G` is perfect. -/
theorem isPerfect_lexProd_bot_iff {G : SimpleGraph V} [Nonempty W] :
    (G.lexProd (⊥ : SimpleGraph W)).IsPerfect ↔ G.IsPerfect := by
  refine ⟨fun h ↦ ?_, IsPerfect.lexProd_bot⟩
  exact (Embedding.lexProdBase G (⊥ : SimpleGraph W) (Classical.arbitrary W)).isPerfect h

end LexProdBot

section BipartiteLineHelpers

/-- Bipartite simple graph on `A ⊕ B` corresponding to a finite subset `S : Set (α × β)`, where
`A = Prod.fst '' S` and `B = Prod.snd '' S` (represented via subtypes). -/
private def pairBipartite {α β : Type*} (S : Set (α × β)) :
    SimpleGraph ({a : α // ∃ p ∈ S, p.1 = a} ⊕ {b : β // ∃ p ∈ S, p.2 = b}) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inr b => (a.1, b.1) ∈ S
    | Sum.inr b, Sum.inl a => (a.1, b.1) ∈ S
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp_all⟩

private lemma pairBipartite_adj_inl_inr {α β : Type*} (S : Set (α × β))
    (a : {a : α // ∃ p ∈ S, p.1 = a}) (b : {b : β // ∃ p ∈ S, p.2 = b}) :
    (pairBipartite S).Adj (Sum.inl a) (Sum.inr b) ↔ (a.1, b.1) ∈ S :=
  Iff.rfl

private lemma exists_pair_of_edge {α β : Type*} {S : Set (α × β)}
    (e : (pairBipartite S).edgeSet) :
    ∃ p : S,
      e.1 = s(Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩) := by
  rcases e with ⟨⟨x, y⟩, he⟩
  cases x with
  | inl a =>
    cases y with
    | inl _ => simp [pairBipartite] at he
    | inr b =>
      have hmem : (a.1, b.1) ∈ S := he
      exact ⟨⟨(a.1, b.1), hmem⟩, rfl⟩
  | inr b =>
    cases y with
    | inl a =>
      have hmem : (a.1, b.1) ∈ S := he
      exact ⟨⟨(a.1, b.1), hmem⟩, Sym2.eq_swap⟩
    | inr _ => simp [pairBipartite] at he

private noncomputable def edgeToPair {α β : Type*} {S : Set (α × β)}
    (e : (pairBipartite S).edgeSet) : S := by
  classical
  exact (exists_pair_of_edge e).choose

private lemma edgeToPair_spec {α β : Type*} {S : Set (α × β)} (e : (pairBipartite S).edgeSet) :
    e.1 = s(Sum.inl ⟨(edgeToPair e).1.1, ⟨(edgeToPair e).1, (edgeToPair e).2, rfl⟩⟩,
      Sum.inr ⟨(edgeToPair e).1.2, ⟨(edgeToPair e).1, (edgeToPair e).2, rfl⟩⟩) := by
  classical
  exact (exists_pair_of_edge e).choose_spec

/-- Canonical bijection between elements of `S` and edges of `pairBipartite S`. -/
private noncomputable def pairEquivEdge {α β : Type*} (S : Set (α × β)) :
    S ≃ (pairBipartite S).edgeSet where
  toFun p :=
    ⟨s(Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩), p.2⟩
  invFun := edgeToPair
  left_inv p := by
    let e : (pairBipartite S).edgeSet :=
      ⟨s(Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩), p.2⟩
    have hs := edgeToPair_spec e
    have hinl : Sum.inl (⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩ : {a : α // ∃ q ∈ S, q.1 = a}) ∈
        (s(Sum.inl ⟨(edgeToPair e).1.1, ⟨(edgeToPair e).1, (edgeToPair e).2, rfl⟩⟩,
          Sum.inr ⟨(edgeToPair e).1.2, ⟨(edgeToPair e).1, (edgeToPair e).2, rfl⟩⟩) :
          Sym2 ({a : α // ∃ q ∈ S, q.1 = a} ⊕ {b : β // ∃ q ∈ S, q.2 = b})) := by
      rw [← hs]
      exact Sym2.mem_mk_left _ _
    have hinr : Sum.inr (⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩ : {b : β // ∃ q ∈ S, q.2 = b}) ∈
        (s(Sum.inl ⟨(edgeToPair e).1.1, ⟨(edgeToPair e).1, (edgeToPair e).2, rfl⟩⟩,
          Sum.inr ⟨(edgeToPair e).1.2, ⟨(edgeToPair e).1, (edgeToPair e).2, rfl⟩⟩) :
          Sym2 ({a : α // ∃ q ∈ S, q.1 = a} ⊕ {b : β // ∃ q ∈ S, q.2 = b})) := by
      rw [← hs]
      exact Sym2.mem_mk_right _ _
    simp only [Sym2.mem_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false,
      false_or] at hinl hinr
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val hinl).symm (congrArg Subtype.val hinr).symm
  right_inv e := Subtype.ext (edgeToPair_spec e).symm

private lemma pairEquivEdge_mem_iff {α β : Type*} {S : Set (α × β)} (p : S)
    (v : {a : α // ∃ q ∈ S, q.1 = a} ⊕ {b : β // ∃ q ∈ S, q.2 = b}) :
    v ∈ (pairEquivEdge S p).1 ↔
      v = Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩ ∨ v = Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩ :=
  Sym2.mem_iff

private lemma pairBipartite_isBipartition {α β : Type*} (S : Set (α × β))
    [Fintype {a : α // ∃ p ∈ S, p.1 = a}] [Fintype {b : β // ∃ p ∈ S, p.2 = b}]
    [DecidableEq V(Graph.ofSimpleGraph (pairBipartite S))] :
    (Graph.ofSimpleGraph (pairBipartite S)).IsBipartition
      (Finset.univ.image (fun a : {a : α // ∃ p ∈ S, p.1 = a} ↦
        (⟨Sum.inl a, by simp⟩ : V(Graph.ofSimpleGraph (pairBipartite S)))))
      (Finset.univ.image (fun b : {b : β // ∃ p ∈ S, p.2 = b} ↦
        (⟨Sum.inr b, by simp⟩ : V(Graph.ofSimpleGraph (pairBipartite S))))) where
  disjoint := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, hab⟩ := Finset.mem_image.mp hy
    cases hab
  mem_or_mem x := by
    rcases x with ⟨x | x, hx⟩
    · left; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    · right; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  isLink {e x y} he := by
    have hadj : (pairBipartite S).Adj x.1 y.1 :=
      (Graph.ofSimpleGraph_adj_iff (G := pairBipartite S) x.1 y.1).mp ⟨e, he⟩
    rcases x with ⟨a | b, hx⟩ <;> rcases y with ⟨a' | b', hy⟩
    · exact False.elim hadj
    · exact Or.inl ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩⟩
    · exact Or.inr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩⟩
    · exact False.elim hadj

end BipartiteLineHelpers

section BoxProdComplete

variable {α β : Type*}

/-- **Perfection of Cartesian Products of Complete Graphs**: for arbitrary vertex types `α` and
`β`, the Cartesian (box) product `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)` is perfect, proved in
standard Lean axioms via Kőnig's edge-coloring theorem. -/
theorem isPerfect_top_boxProd_top :
    ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).IsPerfect := by
  classical
  intro S hS
  have hS_fst : (Prod.fst '' S).Finite := hS.image Prod.fst
  have hS_snd : (Prod.snd '' S).Finite := hS.image Prod.snd
  have : Finite {a : α // ∃ p ∈ S, p.1 = a} := hS_fst.to_subtype
  have : Finite {b : β // ∃ p ∈ S, p.2 = b} := hS_snd.to_subtype
  let _ : Fintype {a : α // ∃ p ∈ S, p.1 = a} := Fintype.ofFinite _
  let _ : Fintype {b : β // ∃ p ∈ S, p.2 = b} := Fintype.ofFinite _
  have : Finite S := hS.to_subtype
  let _ : Fintype S := Fintype.ofFinite _
  let B := pairBipartite S
  let H := ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).induce S
  let iso : H ≃g B.lineGraph :=
    { toEquiv := pairEquivEdge S
      map_rel_iff' := by
        intro p q
        constructor
        · intro hline
          rw [lineGraph_adj_iff_exists] at hline
          rcases hline with ⟨hne, v, hv1, hv2⟩
          have hpq : p ≠ q := fun h ↦ hne (congrArg (pairEquivEdge S) h)
          change ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).Adj p.1 q.1
          simp only [boxProd_adj, top_adj, ne_eq]
          rw [pairEquivEdge_mem_iff] at hv1 hv2
          cases v with
          | inl a =>
            rcases hv1 with hv1 | hfalse; swap; · cases hfalse
            rcases hv2 with hv2 | hfalse; swap; · cases hfalse
            have heq1 : p.1.1 = q.1.1 :=
              (congrArg Subtype.val (Sum.inl.inj hv1)).symm.trans
                (congrArg Subtype.val (Sum.inl.inj hv2))
            exact Or.inr ⟨fun heq2 ↦ hpq (Subtype.ext (Prod.ext heq1 heq2)), heq1⟩
          | inr b =>
            rcases hv1 with hfalse | hv1; · cases hfalse
            rcases hv2 with hfalse | hv2; · cases hfalse
            have heq2 : p.1.2 = q.1.2 :=
              (congrArg Subtype.val (Sum.inr.inj hv1)).symm.trans
                (congrArg Subtype.val (Sum.inr.inj hv2))
            exact Or.inl ⟨fun heq1 ↦ hpq (Subtype.ext (Prod.ext heq1 heq2)), heq2⟩
        · intro hadj
          rw [induce_adj] at hadj
          have hpq : p ≠ q := fun h ↦ hadj.ne (congrArg Subtype.val h)
          have hne : pairEquivEdge S p ≠ pairEquivEdge S q :=
            fun h ↦ hpq ((pairEquivEdge S).injective h)
          rw [lineGraph_adj_iff_exists]
          refine ⟨hne, ?_⟩
          simp only [boxProd_adj, top_adj, ne_eq] at hadj
          rcases hadj with ⟨_, heq2⟩ | ⟨_, heq1⟩
          · refine ⟨Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩, ?_, ?_⟩
            · rw [pairEquivEdge_mem_iff]; exact Or.inr rfl
            · rw [pairEquivEdge_mem_iff]
              exact Or.inr (congrArg Sum.inr (Subtype.ext heq2))
          · refine ⟨Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, ?_, ?_⟩
            · rw [pairEquivEdge_mem_iff]; exact Or.inl rfl
            · rw [pairEquivEdge_mem_iff]
              exact Or.inl (congrArg Sum.inl (Subtype.ext heq1)) }
  have hkonig : B.lineGraph.chromaticNumber = B.maxDegree :=
    IsBipartite.chromaticIndex_eq_maxDegree
      ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {x y} h ↦ by
        cases x <;> cases y <;> first | exact False.elim h | simp⟩
  have hmax_le : B.maxDegree ≤ H.cliqueNum := by
    by_cases hV : Nonempty ({a : α // ∃ p ∈ S, p.1 = a} ⊕ {b : β // ∃ p ∈ S, p.2 = b})
    · obtain ⟨v, hv⟩ := B.exists_maximal_degree_vertex
      rw [hv]
      let mapW (w : {w // w ∈ B.neighborFinset v}) : S :=
        (pairEquivEdge S).symm ⟨s(v, w.1), B.mem_edgeSet.2 ((B.mem_neighborFinset v w.1).1 w.2)⟩
      have hmapW_inj : Function.Injective mapW := by
        intro w₁ w₂ hw
        have hsym := congrArg (fun x ↦ (pairEquivEdge S x).1) hw
        simp only [mapW, Equiv.apply_symm_apply] at hsym
        have hmem : w₂.1 ∈ s(v, w₁.1) := by rw [hsym]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hmem with hvw | hw12
        · exfalso
          have hbw : B.Adj v w₂.1 := (B.mem_neighborFinset v w₂.1).1 w₂.2
          exact hbw.ne hvw.symm
        · exact Subtype.ext hw12.symm
      let fset : Finset S := (B.neighborFinset v).attach.map ⟨mapW, hmapW_inj⟩
      have hcard_eq : fset.card = B.degree v := by
        simp [fset, B.card_neighborFinset_eq_degree]
      have hclique : H.IsClique (fset : Set S) := by
        intro x hx y hy hne
        rw [Finset.mem_coe, Finset.mem_map] at hx hy
        obtain ⟨w₁, _, rfl⟩ := hx
        obtain ⟨w₂, _, rfl⟩ := hy
        have h_edge_ne :
            (⟨s(v, w₁.1), B.mem_edgeSet.2 ((B.mem_neighborFinset v w₁.1).1 w₁.2)⟩ :
              B.edgeSet) ≠
            ⟨s(v, w₂.1), B.mem_edgeSet.2 ((B.mem_neighborFinset v w₂.1).1 w₂.2)⟩ := by
          intro h
          exact hne (congrArg (pairEquivEdge S).symm h)
        have hline : B.lineGraph.Adj
            (pairEquivEdge S (mapW w₁)) (pairEquivEdge S (mapW w₂)) := by
          simp only [mapW, Equiv.apply_symm_apply]
          rw [lineGraph_adj_iff_exists]
          refine ⟨h_edge_ne, v, ?_, ?_⟩ <;> exact Sym2.mem_mk_left _ _
        exact iso.map_rel_iff.mp hline
      simpa [hcard_eq] using hclique.card_le_cliqueNum
    · have : IsEmpty ({a : α // ∃ p ∈ S, p.1 = a} ⊕ {b : β // ∃ p ∈ S, p.2 = b}) :=
        not_nonempty_iff.mp hV
      have hdeg0 : B.maxDegree = 0 := by
        refine le_antisymm (B.maxDegree_le_of_forall_degree_le _ fun v ↦ isEmptyElim v)
          (Nat.zero_le _)
      rw [hdeg0]
      exact Nat.zero_le _
  have hle_chi : H.chromaticNumber ≤ (H.cliqueNum : ℕ∞) := by
    rw [chromaticNumber_congr iso, hkonig]
    exact Nat.cast_le.mpr hmax_le
  exact le_antisymm hle_chi H.cliqueNum_le_chromaticNumber

/-- Perfection of `(completeGraph α) □ (completeGraph β)`. -/
theorem isPerfect_completeGraph_boxProd :
    (completeGraph α □ completeGraph β).IsPerfect :=
  isPerfect_top_boxProd_top

end BoxProdComplete

section TensorProdComplete

variable {α β : Type*}

/-- **Perfection of Tensor Products of Complete Graphs**: for arbitrary vertex types `α` and `β`,
the tensor product `(⊤ : SimpleGraph α).tensorProd (⊤ : SimpleGraph β)` is perfect, proved under
standard Lean axioms via Kőnig's vertex-cover / matching theorem. -/
theorem isPerfect_top_tensorProd_top :
    ((⊤ : SimpleGraph α).tensorProd (⊤ : SimpleGraph β)).IsPerfect := by
  classical
  intro S hS
  have hS_fst : (Prod.fst '' S).Finite := hS.image Prod.fst
  have hS_snd : (Prod.snd '' S).Finite := hS.image Prod.snd
  have : Finite {a : α // ∃ p ∈ S, p.1 = a} := hS_fst.to_subtype
  have : Finite {b : β // ∃ p ∈ S, p.2 = b} := hS_snd.to_subtype
  let _ : Fintype {a : α // ∃ p ∈ S, p.1 = a} := Fintype.ofFinite _
  let _ : Fintype {b : β // ∃ p ∈ S, p.2 = b} := Fintype.ofFinite _
  have : Finite S := hS.to_subtype
  let _ : Fintype S := Fintype.ofFinite _
  let B := pairBipartite S
  let H := ((⊤ : SimpleGraph α).tensorProd (⊤ : SimpleGraph β)).induce S
  let G := Graph.ofSimpleGraph B
  have hLR := pairBipartite_isBipartition S
  let _ : Fintype B.edgeSet := inferInstance
  let _ : Fintype E(G) := Fintype.ofEquiv B.edgeSet (Graph.ofSimpleGraphEdgeSetEquiv B).symm
  obtain ⟨x, hxM, hxsum⟩ := hLR.exists_isCapacitatedMatching_sum_eq_vertexCoverNum
  have hmatch : G.IsMatching {e | x e = 1} := hxM.isMatching_setOf_eq_one
  obtain ⟨C, hCcard, hCcov⟩ := B.vertexCoverNum_exists
  have hCfin : C.Finite := Set.toFinite C
  let Cf : Finset ({a : α // ∃ p ∈ S, p.1 = a} ⊕ {b : β // ∃ p ∈ S, p.2 = b}) := hCfin.toFinset
  have hcol_H : H.Colorable Cf.card := by
    have hmem : ∀ p : S, ∃ c ∈ Cf,
        c = Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩ ∨ c = Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩ := by
      intro p
      have hadj : B.Adj (Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩) (Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩) :=
        p.2
      rcases hCcov hadj with ha | hb
      · exact ⟨_, hCfin.mem_toFinset.2 ha, Or.inl rfl⟩
      · exact ⟨_, hCfin.mem_toFinset.2 hb, Or.inr rfl⟩
    let equivCf := Cf.equivFin
    let col : S → Fin Cf.card := fun p ↦ equivCf ⟨(hmem p).choose, (hmem p).choose_spec.1⟩
    refine ⟨⟨col, fun {p q} hpq ↦ ?_⟩⟩
    intro heq
    have hce : (hmem p).choose = (hmem q).choose :=
      congrArg Subtype.val (equivCf.injective heq)
    rw [induce_adj] at hpq
    simp only [tensorProd_adj, top_adj, ne_eq] at hpq
    rcases (hmem p).choose_spec.2 with hp1 | hp2 <;>
      rcases (hmem q).choose_spec.2 with hq1 | hq2
    · exact hpq.1 (congrArg (fun v ↦ match v with
        | Sum.inl a => a.1
        | Sum.inr _ => p.1.1) (hp1.symm.trans (hce.trans hq1)))
    · cases hp1.symm.trans (hce.trans hq2)
    · cases hp2.symm.trans (hce.trans hq1)
    · exact hpq.2 (congrArg (fun v ↦ match v with
        | Sum.inr b => b.1
        | Sum.inl _ => p.1.2) (hp2.symm.trans (hce.trans hq2)))
  have hchi_le : H.chromaticNumber ≤ (Cf.card : ℕ∞) := hcol_H.chromaticNumber_le
  have hCf_eq : (Cf.card : ℕ∞) = B.vertexCoverNum := by
    rw [← hCcard, ← hCfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  have htoSimple : G.toSimpleGraph.vertexCoverNum = B.vertexCoverNum :=
    vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso B)
  let hmatch_fin : Finset E(G) := Finset.univ.filter fun e ↦ x e = 1
  have hmatch_card : hmatch_fin.card = ∑ e : E(G), x e := by
    have hsum1 : ∑ e : E(G), x e =
        ∑ _e ∈ hmatch_fin, 1 + ∑ _e ∈ Finset.univ \ hmatch_fin, 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ hmatch_fin), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        exact (Finset.mem_filter.mp he).2
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne1 : x e ≠ 1 := by
          intro h1
          exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        have hle1 := hxM.apply_le_one e
        omega
    simpa [hmatch_fin] using hsum1.symm
  let M_S : Finset S :=
    hmatch_fin.map ⟨fun e ↦ (pairEquivEdge S).symm ⟨e.1, e.2⟩, by
      intro e₁ e₂ h
      have := congrArg (fun p ↦ (pairEquivEdge S p).1) h
      simp only [Equiv.apply_symm_apply] at this
      exact Subtype.ext this⟩
  have hM_clique : H.IsClique (M_S : Set S) := by
    intro _ hp _ hq hne
    rw [Finset.mem_coe, Finset.mem_map] at hp hq
    obtain ⟨e₁, he₁, rfl⟩ := hp
    obtain ⟨e₂, he₂, rfl⟩ := hq
    have he₁_m : e₁ ∈ ({e | x e = 1} : Set E(G)) := (Finset.mem_filter.mp he₁).2
    have he₂_m : e₂ ∈ ({e | x e = 1} : Set E(G)) := (Finset.mem_filter.mp he₂).2
    have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg _ h)
    have hinc_pair (e : E(G)) :
        let p := (pairEquivEdge S).symm ⟨e.1, e.2⟩
        G.Inc e.1 (Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩) ∧
          G.Inc e.1 (Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩) := by
      intro p
      have he_eq : e.1 = (pairEquivEdge S p).1 := by
        simp [p]
      have hlink : G.IsLink e.1
          (Sum.inl ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩) (Sum.inr ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩) := by
        refine ⟨he_eq, ?_⟩
        rw [he_eq]
        exact (pairEquivEdge S p).2
      exact ⟨hlink.inc_left, hlink.inc_right⟩
    obtain ⟨h1L, h1R⟩ := hinc_pair e₁
    obtain ⟨h2L, h2R⟩ := hinc_pair e₂
    change ((⊤ : SimpleGraph α).tensorProd (⊤ : SimpleGraph β)).Adj _ _
    simp only [tensorProd_adj, top_adj, ne_eq]
    refine ⟨fun hfst ↦ ?_, fun hsnd ↦ ?_⟩
    · apply he_ne
      let p₁ := (pairEquivEdge S).symm ⟨e₁.1, e₁.2⟩
      let p₂ := (pairEquivEdge S).symm ⟨e₂.1, e₂.2⟩
      have hfst' : p₁.1.1 = p₂.1.1 := hfst
      have h2L' : G.Inc e₂.1 (Sum.inl ⟨p₁.1.1, ⟨p₁.1, p₁.2, rfl⟩⟩) := by
        simpa only [hfst'] using h2L
      exact hmatch.eq_of_inc he₁_m he₂_m h1L h2L'
    · apply he_ne
      let p₁ := (pairEquivEdge S).symm ⟨e₁.1, e₁.2⟩
      let p₂ := (pairEquivEdge S).symm ⟨e₂.1, e₂.2⟩
      have hsnd' : p₁.1.2 = p₂.1.2 := hsnd
      have h2R' : G.Inc e₂.1 (Sum.inr ⟨p₁.1.2, ⟨p₁.1, p₁.2, rfl⟩⟩) := by
        simpa only [hsnd'] using h2R
      exact hmatch.eq_of_inc he₁_m he₂_m h1R h2R'
  have hM_card : (M_S.card : ℕ∞) = B.vertexCoverNum := by
    rw [Finset.card_map, hmatch_card, ← htoSimple, ← hxsum]
  have hle_clique : B.vertexCoverNum ≤ H.cliqueNum := by
    rw [← hM_card]
    exact Nat.cast_le.mpr hM_clique.card_le_cliqueNum
  rw [hCf_eq] at hchi_le
  exact le_antisymm (hchi_le.trans hle_clique) H.cliqueNum_le_chromaticNumber

/-- Perfection of `(completeGraph α).tensorProd (completeGraph β)`. -/
theorem isPerfect_completeGraph_tensorProd :
    ((completeGraph α).tensorProd (completeGraph β)).IsPerfect :=
  isPerfect_top_tensorProd_top

end TensorProdComplete

section WitnessesAndSharpness

open PaperLib.SimpleGraph (not_isPerfect_cycleGraph_of_odd_five_le)

/-- Concrete perfection witness: `K₄ □ K₄` is perfect under standard Lean axioms. -/
theorem isPerfect_top_fin_four_boxProd :
    ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))).IsPerfect :=
  isPerfect_top_boxProd_top

/-- Concrete perfection witness: `K₄ × K₄` is perfect under standard Lean axioms. -/
theorem isPerfect_top_fin_four_tensorProd :
    ((⊤ : SimpleGraph (Fin 4)).tensorProd (⊤ : SimpleGraph (Fin 4))).IsPerfect :=
  isPerfect_top_tensorProd_top

/-- Non-perfection sharpness witness: `K₃ × K₃ × K₃` contains an induced `5`-cycle and is not
perfect. -/
theorem not_isPerfect_top_fin_three_tensorPow_three :
    ¬ ((⊤ : SimpleGraph (Fin 3)).tensorPow 3).IsPerfect := by
  intro hperf
  let emb : cycleGraph 5 ↪g (⊤ : SimpleGraph (Fin 3)).tensorPow 3 :=
    { toFun := fun
        | 0 => ![0, 0, 0]
        | 1 => ![1, 1, 1]
        | 2 => ![0, 2, 2]
        | 3 => ![1, 1, 0]
        | 4 => ![2, 2, 1]
      inj' := by decide
      map_rel_iff' := by decide }
  exact not_isPerfect_cycleGraph_of_odd_five_le (by decide) le_rfl (emb.isPerfect hperf)

/-- Non-perfection sharpness witness: `C₅ □ K₂` is not perfect. -/
theorem not_isPerfect_cycleGraph_five_boxProd_top_fin_two :
    ¬ (cycleGraph 5 □ (⊤ : SimpleGraph (Fin 2))).IsPerfect := by
  intro hperf
  exact not_isPerfect_cycleGraph_of_odd_five_le (by decide) le_rfl
    ((boxProdLeft (cycleGraph 5) (⊤ : SimpleGraph (Fin 2)) 0).isPerfect hperf)

/-- Sharpness of `[Nonempty W]` in `isPerfect_lexProd_bot_iff`: `(cycleGraph 5).lexProd (⊥ :
SimpleGraph Empty)` is perfect, whereas `cycleGraph 5` is not. -/
theorem lexProd_empty_isPerfect_witness :
    ((cycleGraph 5).lexProd (⊥ : SimpleGraph Empty)).IsPerfect ∧ ¬ (cycleGraph 5).IsPerfect := by
  refine ⟨?_, not_isPerfect_cycleGraph_of_odd_five_le (by decide) le_rfl⟩
  intro S _
  have : IsEmpty S := ⟨fun p ↦ p.1.2.elim⟩
  simp [chromaticNumber_eq_zero_of_isEmpty, cliqueNum_of_isEmpty]

end WitnessesAndSharpness

end SimpleGraph
