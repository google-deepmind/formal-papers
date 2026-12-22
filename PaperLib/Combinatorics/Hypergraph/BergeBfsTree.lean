module

public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Breadth-First Layers and Tree Collisions in Linear Uniform Hypergraphs

This module develops rainbow primal walk witnesses and Berge-cycle closure, minimum-degree
connected component reduction, breadth-first search (BFS) layer decomposition and sparse-layer
expansion bounds for graphs and linear `r`-uniform hypergraphs (`UniformHypergraph r V`), and the
BFS parent tree together with its sibling-only tree-edge witness collision characterization in
finite linear `3`-uniform hypergraphs.

## Main declarations

- `PaperLib.Combinatorics.Hypergraph.dartEdgeWitness`,
  `PaperLib.Combinatorics.Hypergraph.containsBerge_cycleGraph_of_isCycle`: rainbow primal walk
  witnesses and Berge-cycle closure.
- `PaperLib.Combinatorics.Hypergraph.induceSub`,
  `PaperLib.Combinatorics.Hypergraph.exists_connected_minDegree_subhypergraph_of_card_edges_gt`:
  connected minimum-degree subhypergraph extraction.
- `PaperLib.Combinatorics.Hypergraph.bfsLayer`,
  `PaperLib.Combinatorics.Hypergraph.exists_sparse_bfsLayer`,
  `PaperLib.Combinatorics.Hypergraph.exists_sparse_bfsLayer_of_isLinear`,
  `PaperLib.Combinatorics.Hypergraph.exists_sparse_bfsLayer_rpow_of_isLinear`,
  `PaperLib.Combinatorics.Hypergraph.incEdges_bfsLayer_subset`: BFS distance layers, sparse layer
  expansion bounds, and incident hyperedge trichotomy.
- `PaperLib.Combinatorics.Hypergraph.bfsParent`,
  `PaperLib.Combinatorics.Hypergraph.bfsTreeEdges`,
  `PaperLib.Combinatorics.Hypergraph.uniqueEdge_bfsParent_eq_iff`,
  `PaperLib.Combinatorics.Hypergraph.iterate_bfsParent_ne_root_of_lt`,
  `PaperLib.Combinatorics.Hypergraph.uniqueEdge_bfsParent_congr`: BFS parent tree and sibling
  collision characterization.
-/

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

namespace PaperLib.Combinatorics.Hypergraph

/-! ### Rainbow primal walks and Berge-cycle closure -/

section RainbowCycle

variable {r : ℕ} {V : Type*}

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj :
    ∀ {m : ℕ} [NeZero m] (_ : 2 ≤ m) {u v : Fin m},
      (cycleGraph m).Adj u v → v = u + 1 ∨ u = v + 1
  | 0, _, hm, _, _, _ => False.elim (by omega)
  | 1, _, hm, _, _, _ => False.elim (by omega)
  | _ + 2, _, _, u, v, hadj => by
    rcases (SimpleGraph.cycleGraph_adj).mp hadj with huv | hvu
    · exact Or.inr ((eq_add_of_sub_eq huv).trans (add_comm _ _))
    · exact Or.inl ((eq_add_of_sub_eq hvu).trans (add_comm _ _))

/-- The unique hyperedge witness `ψ_H(d.fst, d.snd) ∈ H.edges` of a dart `d` of `H.primalGraph` in
a linear `r`-uniform hypergraph `H`. -/
@[expose]
public noncomputable def dartEdgeWitness {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (d : H.primalGraph.Dart) : Finset V :=
  hlin.uniqueEdge d.adj

/-- Reversing a dart preserves `dartEdgeWitness`. -/
@[simp]
public theorem dartEdgeWitness_symm {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (d : H.primalGraph.Dart) :
    dartEdgeWitness hlin d.symm = dartEdgeWitness hlin d :=
  hlin.uniqueEdge_symm d.adj

/-- Every dart witness belongs to `H.edges`. -/
@[simp]
public theorem dartEdgeWitness_mem {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (d : H.primalGraph.Dart) :
    dartEdgeWitness hlin d ∈ H.edges :=
  hlin.uniqueEdge_mem d.adj

/-- Both endpoints of `d.edge` lie in `dartEdgeWitness hlin d`. -/
public theorem mem_dartEdgeWitness_of_mem_edge {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (d : H.primalGraph.Dart) {v : V} (hv : v ∈ d.edge) :
    v ∈ dartEdgeWitness hlin d := by
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hlin.left_mem_uniqueEdge d.adj
  · exact hlin.right_mem_uniqueEdge d.adj

/-- Mapping `dartEdgeWitness hlin` over a primal walk is invariant under `Walk.copy`. -/
public theorem darts_map_dartEdgeWitness_copy {H : UniformHypergraph r V} (hlin : H.IsLinear)
    {u v u' v' : V} (w : H.primalGraph.Walk u v) (hu : u = u') (hv : v = v') :
    (w.copy hu hv).darts.map (dartEdgeWitness hlin) = w.darts.map (dartEdgeWitness hlin) := by
  subst hu hv; rfl

/-- Reversing a primal walk reverses its list of hyperedge witnesses. -/
public theorem darts_map_dartEdgeWitness_reverse {H : UniformHypergraph r V} (hlin : H.IsLinear)
    {u v : V} (w : H.primalGraph.Walk u v) :
    w.reverse.darts.map (dartEdgeWitness hlin) =
      (w.darts.map (dartEdgeWitness hlin)).reverse := by
  rw [Walk.darts_reverse, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun d _ ↦ dartEdgeWitness_symm hlin d

/-- Appending two primal walks appends their lists of hyperedge witnesses. -/
public theorem darts_map_dartEdgeWitness_append {H : UniformHypergraph r V} (hlin : H.IsLinear)
    {u v z : V} (p : H.primalGraph.Walk u v) (q : H.primalGraph.Walk v z) :
    (p.append q).darts.map (dartEdgeWitness hlin) =
      p.darts.map (dartEdgeWitness hlin) ++ q.darts.map (dartEdgeWitness hlin) := by
  rw [Walk.darts_append, List.map_append]

/-- **Rainbow primal cycle to Berge-cycle closure**: if `H` is a linear `r`-uniform hypergraph and
`c : H.primalGraph.Walk u u` is a cycle of length `m ≥ 3` whose darts have pairwise distinct
hyperedge witnesses `(c.darts.map (dartEdgeWitness hlin)).Nodup`, then
`H.ContainsBerge (cycleGraph m)`. -/
public theorem containsBerge_cycleGraph_of_isCycle {H : UniformHypergraph r V}
    (hlin : H.IsLinear) {u : V} {c : H.primalGraph.Walk u u} {m : ℕ} (hm : 3 ≤ m)
    (hc : c.IsCycle) (hlen : c.length = m)
    (hrainbow : (c.darts.map (dartEdgeWitness hlin)).Nodup) :
    H.ContainsBerge (cycleGraph m) := by
  have : NeZero m := ⟨by omega⟩
  have hdlen : c.darts.length = m := by rw [Walk.length_darts, hlen]
  have helen : (c.darts.map (dartEdgeWitness hlin)).length = m := by rw [List.length_map, hdlen]
  have hvinj : Function.Injective (fun i : Fin m ↦ c.getVert i.val) := by
    intro i j hij
    ext
    exact hc.getVert_injOn' (by simp [hlen])
      (by simp [hlen]) hij
  have hex_idx : ∀ e : (cycleGraph m).edgeSet,
      ∃ i : Fin m, e.val = s(i, i + 1) := by
    rintro ⟨e, he⟩
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    have hadj : (cycleGraph m).Adj a b := (cycleGraph m).mem_edgeSet.mp hab
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj (by omega) hadj with rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨b, Sym2.eq_swap⟩
  choose idx hidx using hex_idx
  have hidx_inj : Function.Injective idx := by
    intro e₁ e₂ hEq
    apply Subtype.ext
    rw [hidx e₁, hidx e₂, hEq]
  have hdart_verts : ∀ i : Fin m,
      (c.darts[i.val]'(by omega)).fst = c.getVert i.val ∧
      (c.darts[i.val]'(by omega)).snd = c.getVert ((i + 1 : Fin m).val) := by
    intro i
    have hi_lt : i.val < c.darts.length := by omega
    have hfst : (c.darts[i.val]'hi_lt).fst = c.getVert i.val := by
      rw [Walk.fst_darts_getElem hi_lt, List.getElem_dropLast, Walk.getVert_eq_support_getElem]
      omega
    have hsnd : (c.darts[i.val]'hi_lt).snd = c.getVert (i.val + 1) := by
      rw [Walk.snd_darts_getElem hi_lt, List.getElem_tail, Walk.getVert_eq_support_getElem]
      omega
    refine ⟨hfst, hsnd.trans ?_⟩
    by_cases hlast : i.val + 1 = m
    · have h1 : (i + 1 : Fin m).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), hlast, Nat.mod_self]
      rw [h1, Walk.getVert_zero, hlast, ← hlen, Walk.getVert_length]
    · have hlt' : i.val + 1 < m := by omega
      have h1 : (i + 1 : Fin m).val = i.val + 1 := Fin.val_add_one_of_lt' hlt'
      rw [h1]
  refine containsBerge_iff.mpr ⟨{
    toVert := ⟨fun i : Fin m ↦ c.getVert i.val, hvinj⟩
    toEdge := ⟨fun e ↦ ⟨dartEdgeWitness hlin (c.darts[(idx e).val]'(by omega)),
        dartEdgeWitness_mem hlin _⟩,
      fun e₁ e₂ hEq ↦ by
        let f₁ : Fin (c.darts.map (dartEdgeWitness hlin)).length := ⟨(idx e₁).val, by omega⟩
        let f₂ : Fin (c.darts.map (dartEdgeWitness hlin)).length := ⟨(idx e₂).val, by omega⟩
        have hval : (c.darts.map (dartEdgeWitness hlin))[f₁.val] =
            (c.darts.map (dartEdgeWitness hlin))[f₂.val] := by
          simpa [f₁, f₂] using Subtype.mk.inj hEq
        have hfEq : f₁ = f₂ := (List.nodup_iff_injective_getElem.mp hrainbow) hval
        exact hidx_inj (Fin.ext (Fin.mk.inj hfEq))⟩
    mem_toEdge := fun e {w} hw ↦ by
      dsimp only [Function.Embedding.coeFn_mk]
      rw [hidx e] at hw
      rcases hdart_verts (idx e) with ⟨hfst, hsnd⟩
      let d := c.darts[(idx e).val]'(by omega)
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · rw [← hfst]
        exact hlin.left_mem_uniqueEdge d.adj
      · rw [← hsnd]
        exact hlin.right_mem_uniqueEdge d.adj }⟩

end RainbowCycle

/-! ### Minimum-degree connected component reduction -/

section MinDegreeComponent

variable {r : ℕ} {V W : Type*}

/-- The `r`-uniform hypergraph induced on the subtype `S : Finset V`, whose hyperedges are the
preimages under `Subtype.val` of hyperedges of `H` contained in `S`. -/
public def induceSub [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    UniformHypergraph r S where
  edges := (H.induce S).edges.attach.image fun e ↦
    S.attach.filter fun x ↦ x.val ∈ e.val
  edge_card f hf := by
    rcases mem_image.mp hf with ⟨⟨e, he⟩, _, rfl⟩
    rcases mem_induce_edges_iff.mp he with ⟨heH, heS⟩
    have hbij : #(S.attach.filter fun x ↦ x.val ∈ e) = #e :=
      card_bij (fun x _ ↦ x.val)
        (fun x hx ↦ (mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, heS hv⟩, mem_filter.mpr ⟨mem_attach _ _, hv⟩, rfl⟩)
    exact hbij.trans (H.edge_card e heH)

/-- Pushing `induceSub H S` forward along `Function.Embedding.subtype (· ∈ S)` recovers
`H.induce S`. -/
@[simp]
public theorem mapEmb_subtype_induceSub [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) :
    (induceSub H S).map (Function.Embedding.subtype (· ∈ S)) = H.induce S := by
  ext e
  simp only [mem_map_edges, induceSub, mem_image, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
    rcases mem_induce_edges_iff.mp he' with ⟨heH, heS⟩
    suffices hEq : (S.attach.filter fun x ↦ x.val ∈ e').map
        (Function.Embedding.subtype (· ∈ S)) = e' by
      rwa [hEq]
    ext v
    simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv, fun hv ↦ ⟨v, heS hv, hv, rfl⟩⟩
  · intro he
    refine ⟨S.attach.filter fun x ↦ x.val ∈ e, ⟨e, he, rfl⟩, ?_⟩
    rcases mem_induce_edges_iff.mp he with ⟨_, heS⟩
    ext v
    simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv, fun hv ↦ ⟨v, heS hv, hv, rfl⟩⟩

/-- Cardinality of `(induceSub H S).edges` equals `#(H.induce S).edges`. -/
@[simp]
public theorem card_edges_induceSub [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    #(induceSub H S).edges = #(H.induce S).edges := by
  rw [← card_edges_map (Function.Embedding.subtype (· ∈ S)), mapEmb_subtype_induceSub]

/-- Linearity is preserved by `induceSub`. -/
public theorem isLinear_induceSub [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (S : Finset V) : (induceSub H S).IsLinear := by
  rw [isLinear_iff_forall_ne_not_mem_both]
  intro e₁ he₁ e₂ he₂ hne u v huv hboth
  let ι : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hlin' : ((induceSub H S).map ι).IsLinear := by
    rw [mapEmb_subtype_induceSub]; exact hlin.induce S
  exact isLinear_iff_forall_ne_not_mem_both.mp hlin'
    (mem_map_edges.mpr ⟨e₁, he₁, rfl⟩)
    (mem_map_edges.mpr ⟨e₂, he₂, rfl⟩)
    (fun hEq ↦ hne (Finset.map_injective ι hEq))
    (fun hEq ↦ huv (ι.injective hEq))
    ⟨mem_map_of_mem ι hboth.1, mem_map_of_mem ι hboth.2.1,
     mem_map_of_mem ι hboth.2.2.1, mem_map_of_mem ι hboth.2.2.2⟩

/-- Berge-`F`-freeness is preserved by `induceSub`. -/
public theorem isBergeFree_induceSub [DecidableEq V] {H : UniformHypergraph r V}
    {F : SimpleGraph W} (hfree : H.IsBergeFree F) (S : Finset V) :
    (induceSub H S).IsBergeFree F := by
  rw [isBergeFree_iff]
  intro hcont
  have hcont' : (H.induce S).ContainsBerge F := by
    rw [← mapEmb_subtype_induceSub]
    exact hcont.mapEmb (Function.Embedding.subtype (· ∈ S))
  exact isBergeFree_iff.mp hfree
    (hcont'.mono_edges (by rw [edges_induce]; exact filter_subset _ _))

/-- Vertex degree in `induceSub H S` equals the degree in `H.induce S`. -/
@[simp]
public theorem degree_induceSub [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V)
    (x : S) :
    (induceSub H S).degree x = (H.induce S).degree x.val := by
  let ι : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hmap := mapEmb_subtype_induceSub H S
  rw [degree_def, degree_def, ← hmap]
  refine card_bij (fun e _ ↦ e.map ι) ?_ ?_ ?_
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heE, hx⟩
    exact mem_incEdges_iff.mpr ⟨mem_map_edges.mpr ⟨e, heE, rfl⟩, mem_map_of_mem ι hx⟩
  · intro _ _ _ _ hEq
    exact Finset.map_injective ι hEq
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heM, hx⟩
    rcases mem_map_edges.mp heM with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, mem_incEdges_iff.mpr ⟨he₀, (mem_map' ι).mp hx⟩, rfl⟩

/-- Primal adjacency in `induceSub H S` coincides with adjacency in `(H.induce S).primalGraph`. -/
public theorem primalGraph_induceSub_adj [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) (x y : S) :
    (induceSub H S).primalGraph.Adj x y ↔ (H.induce S).primalGraph.Adj x.val y.val := by
  let ι : S ↪ V := Function.Embedding.subtype (· ∈ S)
  rw [← mapEmb_subtype_induceSub H S]
  simp only [primalGraph_adj, ne_eq, Subtype.ext_iff, mem_map_edges]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨e, he, hx, hy⟩
    exact ⟨e.map ι, ⟨e, he, rfl⟩, mem_map_of_mem ι hx, mem_map_of_mem ι hy⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hx, hy⟩
    exact ⟨e, he, (mem_map' ι).mp hx, (mem_map' ι).mp hy⟩

private lemma exists_minDegree_subset_of_card_edges_gt [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 1 ≤ r) {d : ℕ} (hgt : d * Fintype.card V < #H.edges) :
    ∃ U : Finset V, U.Nonempty ∧ ∀ v ∈ U, d + 1 ≤ (H.induce U).degree v := by
  have hmain : ∀ m (U : Finset V), #U = m → d * #U < #(H.induce U).edges →
      ∃ W : Finset V, W.Nonempty ∧ ∀ v ∈ W, d + 1 ≤ (H.induce W).degree v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro U hcard hUgt
      have hUne : U.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        subst hemp
        have h0 : #(H.induce ∅).edges = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e he
          rcases mem_induce_edges_iff.mp he with ⟨heH, he0⟩
          rw [subset_empty] at he0
          subst he0
          have hc := H.edge_card ∅ heH
          simp at hc
          omega
        omega
      by_cases hall : ∀ v ∈ U, d + 1 ≤ (H.induce U).degree v
      · exact ⟨U, hUne, hall⟩
      · push Not at hall
        rcases hall with ⟨v, hvU, hvdeg⟩
        let U' := U.erase v
        have hcard' : #U' = m - 1 := by rw [card_erase_of_mem hvU, hcard]
        have hpos : 1 ≤ m := hcard ▸ card_pos.mpr hUne
        have hsub_edges :
            (H.induce U).edges \ (H.induce U).incEdges v ⊆ (H.induce U').edges := by
          intro e he
          rcases mem_sdiff.mp he with ⟨heU, hnot⟩
          rw [mem_incEdges_iff, not_and] at hnot
          have hnv : v ∉ e := hnot heU
          rcases mem_induce_edges_iff.mp heU with ⟨heH, heSub⟩
          exact mem_induce_edges_iff.mpr ⟨heH, fun x hx ↦
            mem_erase.mpr ⟨fun hxv ↦ hnv (hxv ▸ hx), heSub hx⟩⟩
        have hsdiff : #(H.induce U).edges ≤ #(H.induce U').edges + (H.induce U).degree v := by
          have h1 := card_sdiff_add_card_eq_card (s := (H.induce U).incEdges v)
            (t := (H.induce U).edges) (by rw [incEdges_def]; exact filter_subset _ _)
          have h2 := card_le_card hsub_edges
          rw [degree_def]
          omega
        have hU'gt : d * #U' < #(H.induce U').edges := by
          have hmul : d * #U = d * #U' + d := by
            rw [hcard, hcard', ← Nat.mul_add_one, Nat.sub_add_cancel hpos]
          omega
        exact ih #U' (by omega) U' rfl hU'gt
  refine hmain (Fintype.card V) univ card_univ ?_
  rwa [card_univ, induce_univ]

/-- **Minimum-degree connected component reduction**: if `H` is a finite linear Berge-`F`-free
`r`-uniform hypergraph (`1 ≤ r`) with `M * |V| < #H.edges` (`0 ≤ M`), then there exists a nonempty
subset `V₀ : Finset V` such that `H₀ := induceSub H V₀` is linear, Berge-`F`-free, has connected
primal `2`-section `H₀.primalGraph`, and satisfies `M < (H₀.degree v : ℝ)` for every `v : V₀`. -/
public theorem exists_connected_minDegree_subhypergraph_of_card_edges_gt
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} (hr : 1 ≤ r) (hlin : H.IsLinear)
    {F : SimpleGraph W} (hfree : H.IsBergeFree F) {M : ℝ} (hM : 0 ≤ M)
    (hgt : M * (Fintype.card V : ℝ) < (#H.edges : ℝ)) :
    ∃ V₀ : Finset V, ∃ _ : Nonempty V₀,
      (induceSub H V₀).IsLinear ∧
      (induceSub H V₀).IsBergeFree F ∧
      (induceSub H V₀).primalGraph.Connected ∧
      ∀ v : V₀, M < ((induceSub H V₀).degree v : ℝ) := by
  let d : ℕ := Nat.floor M
  have hd_le : (d : ℝ) ≤ M := Nat.floor_le hM
  have hlt_d1 : M < ((d + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one M
  have hd_gt : d * Fintype.card V < #H.edges := by
    have h1 : ((d * Fintype.card V : ℕ) : ℝ) ≤ M * (Fintype.card V : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg _)
    exact_mod_cast h1.trans_lt hgt
  rcases exists_minDegree_subset_of_card_edges_gt hr hd_gt with ⟨U, ⟨u₀, hu₀⟩, hUdeg⟩
  let H' := H.induce U
  let G' := H'.primalGraph
  classical
  let V₀ : Finset V := U.filter fun v ↦ G'.Reachable u₀ v
  have hu₀V₀ : u₀ ∈ V₀ := mem_filter.mpr ⟨hu₀, Reachable.rfl⟩
  have hV₀U : V₀ ⊆ U := filter_subset _ _
  have hedge_closed : ∀ e ∈ H'.edges, ∀ x ∈ V₀, x ∈ e → e ⊆ V₀ := by
    intro e he x hxV₀ hxe y hye
    have hxU : x ∈ U := hV₀U hxV₀
    have hxreach : G'.Reachable u₀ x := (mem_filter.mp hxV₀).2
    have hyU : y ∈ U := (mem_induce_edges_iff.mp he).2 hye
    by_cases hxy : x = y
    · subst hxy; exact hxV₀
    · have hadj : G'.Adj x y := primalGraph_adj.mpr ⟨hxy, e, he, hxe, hye⟩
      exact mem_filter.mpr ⟨hyU, hxreach.trans hadj.reachable⟩
  have hIndEq : ∀ x ∈ V₀, (H.induce V₀).incEdges x = H'.incEdges x := by
    intro x hxV₀
    ext e
    simp only [mem_incEdges_iff, mem_induce_edges_iff, H']
    refine ⟨fun ⟨⟨heH, heV₀⟩, hxe⟩ ↦ ⟨⟨heH, heV₀.trans hV₀U⟩, hxe⟩,
      fun ⟨⟨heH, heU⟩, hxe⟩ ↦ ⟨⟨heH, hedge_closed e (mem_induce_edges_iff.mpr ⟨heH, heU⟩)
        x hxV₀ hxe⟩, hxe⟩⟩
  have hNonempty : Nonempty V₀ := ⟨⟨u₀, hu₀V₀⟩⟩
  refine ⟨V₀, hNonempty, isLinear_induceSub hlin V₀, isBergeFree_induceSub hfree V₀, ?_, ?_⟩
  · refine ⟨fun x y ↦ ?_⟩
    suffices hto : ∀ z : V₀, (induceSub H V₀).primalGraph.Reachable ⟨u₀, hu₀V₀⟩ z from
      (hto x).symm.trans (hto y)
    rintro ⟨z, hzV₀⟩
    rcases (mem_filter.mp hzV₀).2 with ⟨p⟩
    have hwalk : ∀ {a b : V} (q : G'.Walk a b) (ha : a ∈ V₀),
        ∃ hb : b ∈ V₀, (induceSub H V₀).primalGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha; exact ⟨ha, Reachable.rfl⟩
      | @cons a b' c' hadj q' ih =>
        intro ha
        rcases primalGraph_adj.mp hadj with ⟨hab', e, he, hae, hbe⟩
        have heV₀ : e ⊆ V₀ := hedge_closed e he a ha hae
        have hb' : b' ∈ V₀ := heV₀ hbe
        have hadjV₀ : (H.induce V₀).primalGraph.Adj a b' :=
          primalGraph_adj.mpr ⟨hab', e,
            mem_induce_edges_iff.mpr ⟨(mem_induce_edges_iff.mp he).1, heV₀⟩, hae, hbe⟩
        have hadjSub : (induceSub H V₀).primalGraph.Adj ⟨a, ha⟩ ⟨b', hb'⟩ :=
          (primalGraph_induceSub_adj H V₀ ⟨a, ha⟩ ⟨b', hb'⟩).mpr hadjV₀
        rcases ih hb' with ⟨hc', hrc⟩
        exact ⟨hc', hadjSub.reachable.trans hrc⟩
    rcases hwalk p hu₀V₀ with ⟨_, hreach⟩
    exact hreach
  · intro ⟨v, hvV₀⟩
    rw [degree_induceSub]
    have hdeg_eq : (H.induce V₀).degree v = H'.degree v := by
      rw [degree_def, degree_def, hIndEq v hvV₀]
    rw [hdeg_eq]
    have hv_ge : d + 1 ≤ H'.degree v := hUdeg v (hV₀U hvV₀)
    exact hlt_d1.trans_le (by exact_mod_cast hv_ge)

end MinDegreeComponent

/-! ### Breadth-first distance layers and incident hyperedges -/

section BfsLayers

variable {V : Type*}

/-- The `j`-th breadth-first distance layer `L_j = {v : V | G.edist r₀ v = j}` of a simple graph
`G` rooted at `r₀ : V`. -/
public noncomputable def bfsLayer [Fintype V] (G : SimpleGraph V) (r₀ : V) (j : ℕ) :
    Finset V := by
  classical
  exact univ.filter fun v ↦ G.edist r₀ v = (j : ℕ∞)

/-- Membership in `bfsLayer G r₀ j`. -/
@[simp]
public theorem mem_bfsLayer_iff [Fintype V] {G : SimpleGraph V} {r₀ : V} {j : ℕ} {v : V} :
    v ∈ bfsLayer G r₀ j ↔ G.edist r₀ v = (j : ℕ∞) := by
  classical
  simp [bfsLayer]

/-- Distinct BFS layers are disjoint. -/
public theorem disjoint_bfsLayer [Fintype V] (G : SimpleGraph V) (r₀ : V) {i j : ℕ}
    (hne : i ≠ j) : Disjoint (bfsLayer G r₀ i) (bfsLayer G r₀ j) := by
  classical
  refine disjoint_left.mpr fun v hvi hvj ↦ ?_
  rw [mem_bfsLayer_iff] at hvi hvj
  exact hne (Nat.cast_injective (hvi.symm.trans hvj))

/-- The `0`-th BFS layer is `{r₀}` (expressed via membership). -/
public theorem mem_bfsLayer_zero_iff [Fintype V] {G : SimpleGraph V} {r₀ v : V} :
    v ∈ bfsLayer G r₀ 0 ↔ v = r₀ := by
  rw [mem_bfsLayer_iff, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Cardinality of `bfsLayer G r₀ 0` is `1`. -/
@[simp]
public theorem card_bfsLayer_zero [Fintype V] (G : SimpleGraph V) (r₀ : V) :
    #(bfsLayer G r₀ 0) = 1 := by
  classical
  have hEq : bfsLayer G r₀ 0 = {r₀} := by
    ext v
    rw [mem_bfsLayer_zero_iff, mem_singleton]
  rw [hEq, card_singleton]

/-- The `1`-st BFS layer equals the neighborhood `G.neighborFinset r₀`. -/
public theorem bfsLayer_one_eq_neighborFinset [Fintype V] (G : SimpleGraph V)
    (r₀ : V) [Fintype (G.neighborSet r₀)] :
    bfsLayer G r₀ 1 = G.neighborFinset r₀ := by
  ext v
  simp [mem_bfsLayer_iff, SimpleGraph.mem_neighborFinset]

/-- In a connected graph `G`, every vertex belongs to `bfsLayer G r₀ j` for some `j : ℕ`. -/
public theorem exists_mem_bfsLayer_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (r₀ v : V) :
    ∃ j : ℕ, v ∈ bfsLayer G r₀ j := by
  have hne : G.edist r₀ v ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r₀ v)
  exact ⟨(G.edist r₀ v).toNat,
    mem_bfsLayer_iff.mpr (ENat.natCast_toNat hne).symm⟩

/-- Adjacent vertices in `G` lie in BFS layers differing by at most `1`. -/
public theorem bfsLayer_adj_diff_le_one [Fintype V] {G : SimpleGraph V} {r₀ u v : V}
    {i j : ℕ} (hu : u ∈ bfsLayer G r₀ i) (hv : v ∈ bfsLayer G r₀ j) (hadj : G.Adj u v) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  rw [mem_bfsLayer_iff] at hu hv
  have h1 : G.edist r₀ u ≤ G.edist r₀ v + 1 := by
    calc G.edist r₀ u
        ≤ G.edist r₀ v + G.edist v u := SimpleGraph.edist_triangle
      _ = G.edist r₀ v + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm]
  have h2 : G.edist r₀ v ≤ G.edist r₀ u + 1 := by
    calc G.edist r₀ v
        ≤ G.edist r₀ u + G.edist u v := SimpleGraph.edist_triangle
      _ = G.edist r₀ u + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
  rw [hu, hv] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Sparse BFS layer selection** (general graph form): in a finite graph `G` on `V`, given
`k ≥ 2`, an expansion factor `α ≥ 1` with `(Fintype.card V : ℝ) ≤ α ^ k`, and a root `r₀ : V`
with `α < (G.degree r₀ : ℝ)`, there exists a layer index `i` with `1 ≤ i ≤ k - 1`,
`1 ≤ #(bfsLayer G r₀ i)`, `#(bfsLayer G r₀ (i - 1)) ≤ #(bfsLayer G r₀ i)`, and
`(#(bfsLayer G r₀ (i + 1)) : ℝ) ≤ α * (#(bfsLayer G r₀ i) : ℝ)`. -/
public theorem exists_sparse_bfsLayer [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 1 ≤ α) (hpow : (Fintype.card V : ℝ) ≤ α ^ k)
    (r₀ : V) [Fintype (G.neighborSet r₀)] (hdeg : α < (G.degree r₀ : ℝ)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧
      1 ≤ #(bfsLayer G r₀ i) ∧
      #(bfsLayer G r₀ (i - 1)) ≤ #(bfsLayer G r₀ i) ∧
      (#(bfsLayer G r₀ (i + 1)) : ℝ) ≤ α * (#(bfsLayer G r₀ i) : ℝ) := by
  let L := bfsLayer G r₀
  have hL0 : #(L 0) = 1 := card_bfsLayer_zero G r₀
  have hL1 : #(L 1) = G.degree r₀ := by
    change #(bfsLayer G r₀ 1) = G.degree r₀
    rw [bfsLayer_one_eq_neighborFinset G r₀, SimpleGraph.card_neighborFinset_eq_degree]
  have hL1_gt : α * (#(L 0) : ℝ) < (#(L 1) : ℝ) := by
    rw [hL0, hL1, Nat.cast_one, mul_one]
    exact hdeg
  classical
  have hex : ∃ j : ℕ, j ≤ k - 1 ∧ (#(L (j + 1)) : ℝ) ≤ α * (#(L j) : ℝ) := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ m : ℕ, m ≤ k → α ^ m < (#(L m) : ℝ) ∨ (m = 0 ∧ (#(L 0) : ℝ) = 1) := by
      intro m hm
      induction m with
      | zero => exact Or.inr ⟨rfl, by simp [hL0]⟩
      | succ t ih =>
        left
        rcases ih (by omega) with hlt | ⟨rfl, _⟩
        · have hstep := hall t (by omega)
          calc α ^ (t + 1) = α * α ^ t := pow_succ' α t
            _ < α * (#(L t) : ℝ) := mul_lt_mul_of_pos_left hlt (by linarith)
            _ < (#(L (t + 1)) : ℝ) := hstep
        · simpa [hL0] using hL1_gt
    rcases hgrow k le_rfl with hLk | ⟨hk0, _⟩
    · have hle : (#(L k) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ (L k)
      linarith
    · omega
  set i : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hik, hi_le⟩
  have hi_ne_zero : i ≠ 0 := fun hi0 ↦ by
    have h0 : (#(L (i + 1)) : ℝ) ≤ α * (#(L i) : ℝ) := hi_le
    rw [hi0] at h0
    linarith
  have hi1 : 1 ≤ i := by omega
  have hmin : ∀ j < i, α * (#(L j) : ℝ) < (#(L (j + 1)) : ℝ) := fun j hj ↦ by
    by_contra hnot
    push Not at hnot
    exact Nat.find_min hex hj ⟨by omega, hnot⟩
  have hmono : ∀ j ≤ i, 1 ≤ #(L j) := by
    intro j hj
    induction j with
    | zero => rw [hL0]
    | succ t ih =>
      have ht_pos : (1 : ℝ) ≤ (#(L t) : ℝ) := by exact_mod_cast ih (by omega)
      have hlt := hmin t (by omega)
      have hgt1 : (1 : ℝ) < (#(L (t + 1)) : ℝ) := by nlinarith
      have hnat : 1 < #(L (t + 1)) := by exact_mod_cast hgt1
      omega
  have hprev : #(L (i - 1)) ≤ #(L i) := by
    have hlt := hmin (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi1] at hlt
    have hnonneg : (0 : ℝ) ≤ (#(L (i - 1)) : ℝ) := Nat.cast_nonneg _
    have hleR : (#(L (i - 1)) : ℝ) ≤ (#(L i) : ℝ) := by nlinarith
    exact_mod_cast hleR
  exact ⟨i, hi1, hik, hmono i le_rfl, hprev, hi_le⟩

/-- **Sparse BFS layer selection** (linear `r`-uniform hypergraph form): in a finite linear
`r`-uniform hypergraph `H` (`2 ≤ r`) on `V`, given `k ≥ 2`, an expansion factor `α ≥ 1` with
`(Fintype.card V : ℝ) ≤ α ^ k`, and a root `r₀ : V` with `α < (r - 1 : ℕ) * H.degree r₀`,
there exists a layer index `i` with `1 ≤ i ≤ k - 1`, `1 ≤ #(bfsLayer H.primalGraph r₀ i)`,
`#(bfsLayer H.primalGraph r₀ (i - 1)) ≤ #(bfsLayer H.primalGraph r₀ i)`, and
`(#(bfsLayer H.primalGraph r₀ (i + 1)) : ℝ) ≤ α * (#(bfsLayer H.primalGraph r₀ i) : ℝ)`. -/
public theorem exists_sparse_bfsLayer_of_isLinear [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 1 ≤ α) (hpow : (Fintype.card V : ℝ) ≤ α ^ k)
    (r₀ : V) (hdeg : α < ((r - 1 : ℕ) : ℝ) * (H.degree r₀ : ℝ)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧
      1 ≤ #(bfsLayer H.primalGraph r₀ i) ∧
      #(bfsLayer H.primalGraph r₀ (i - 1)) ≤ #(bfsLayer H.primalGraph r₀ i) ∧
      (#(bfsLayer H.primalGraph r₀ (i + 1)) : ℝ) ≤
        α * (#(bfsLayer H.primalGraph r₀ i) : ℝ) := by
  have hdeg' : α < (H.primalGraph.degree r₀ : ℝ) := by
    rw [hlin.primalGraph_degree_eq (by omega) r₀, Nat.cast_mul]
    exact hdeg
  exact exists_sparse_bfsLayer hk hα hpow r₀ hdeg'

/-- **Sparse BFS layer selection** (`n ^ (1 / k)` specialization for linear `r`-uniform
hypergraphs): in a finite linear `r`-uniform hypergraph `H` (`2 ≤ r`) on `V` (`n₀ = Fintype.card V`)
with `k ≥ 2` and `(n₀ : ℝ) ^ (1 / (k : ℝ)) < (r - 1 : ℕ) * H.degree r₀`, there exists a layer
index `i` with `1 ≤ i ≤ k - 1`, `1 ≤ #(bfsLayer H.primalGraph r₀ i)`,
`#(bfsLayer H.primalGraph r₀ (i - 1)) ≤ #(bfsLayer H.primalGraph r₀ i)`, and
`(#(bfsLayer H.primalGraph r₀ (i + 1)) : ℝ) ≤
(n₀ : ℝ) ^ (1 / (k : ℝ)) * (#(bfsLayer H.primalGraph r₀ i) : ℝ)`. -/
public theorem exists_sparse_bfsLayer_rpow_of_isLinear [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    {k : ℕ} (hk : 2 ≤ k) (r₀ : V)
    (hdeg : (Fintype.card V : ℝ) ^ (1 / (k : ℝ)) < ((r - 1 : ℕ) : ℝ) * (H.degree r₀ : ℝ)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧
      1 ≤ #(bfsLayer H.primalGraph r₀ i) ∧
      #(bfsLayer H.primalGraph r₀ (i - 1)) ≤ #(bfsLayer H.primalGraph r₀ i) ∧
      (#(bfsLayer H.primalGraph r₀ (i + 1)) : ℝ) ≤
        (Fintype.card V : ℝ) ^ (1 / (k : ℝ)) * (#(bfsLayer H.primalGraph r₀ i) : ℝ) := by
  have hn₀_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r₀⟩
  have hα : 1 ≤ (Fintype.card V : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn₀_pos) (by positivity)
  have hpow : (Fintype.card V : ℝ) ≤ ((Fintype.card V : ℝ) ^ (1 / (k : ℝ))) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hk_ne, Real.rpow_one]
  exact exists_sparse_bfsLayer_of_isLinear hr hlin hk hα hpow r₀ hdeg

/-- **Layer-span trichotomy for incident hyperedges**: in a finite `r`-uniform hypergraph `H` with
connected primal graph `H.primalGraph`, every hyperedge `e ∈ H.edges` meeting
`bfsLayer H.primalGraph r₀ i` (`1 ≤ i`) is contained in `L_i`, in `L_{i-1} ∪ L_i` (meeting
`L_{i-1}`), or in `L_i ∪ L_{i+1}` (meeting `L_{i+1}`). -/
public theorem incEdges_bfsLayer_subset [Fintype V] [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} (hconn : H.primalGraph.Connected) (r₀ : V) {i : ℕ}
    (hi : 1 ≤ i) {e : Finset V} (he : e ∈ H.edges) {v : V} (hve : v ∈ e)
    (hvi : v ∈ bfsLayer H.primalGraph r₀ i) :
    e ⊆ bfsLayer H.primalGraph r₀ i ∨
      (e ⊆ bfsLayer H.primalGraph r₀ (i - 1) ∪ bfsLayer H.primalGraph r₀ i ∧
        (e ∩ bfsLayer H.primalGraph r₀ (i - 1)).Nonempty) ∨
      (e ⊆ bfsLayer H.primalGraph r₀ i ∪ bfsLayer H.primalGraph r₀ (i + 1) ∧
        (e ∩ bfsLayer H.primalGraph r₀ (i + 1)).Nonempty) := by
  have h3 : ∀ x ∈ e, x ∈ bfsLayer H.primalGraph r₀ (i - 1) ∨
      x ∈ bfsLayer H.primalGraph r₀ i ∨ x ∈ bfsLayer H.primalGraph r₀ (i + 1) := by
    intro x hxe
    by_cases hxv : x = v
    · subst hxv; exact Or.inr (Or.inl hvi)
    · rcases exists_mem_bfsLayer_of_connected hconn r₀ x with ⟨j, hj⟩
      have hadj : H.primalGraph.Adj x v := primalGraph_adj.mpr ⟨hxv, e, he, hxe, hve⟩
      rcases bfsLayer_adj_diff_le_one hj hvi hadj with ⟨h1, h2⟩
      rcases (by omega : j = i - 1 ∨ j = i ∨ j = i + 1) with rfl | rfl | rfl
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hj)
  have hno_both :
      ¬ ((e ∩ bfsLayer H.primalGraph r₀ (i - 1)).Nonempty ∧
         (e ∩ bfsLayer H.primalGraph r₀ (i + 1)).Nonempty) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rcases mem_inter.mp hx with ⟨hxe, hxi⟩
    rcases mem_inter.mp hy with ⟨hye, hyi⟩
    have hxy : x ≠ y := fun hEq ↦
      Finset.disjoint_left.mp
        (disjoint_bfsLayer H.primalGraph r₀ (i := i - 1) (j := i + 1) (by omega))
        hxi (hEq ▸ hyi)
    have hadj : H.primalGraph.Adj x y := primalGraph_adj.mpr ⟨hxy, e, he, hxe, hye⟩
    rcases bfsLayer_adj_diff_le_one hxi hyi hadj with ⟨_, hbad⟩
    omega
  by_cases hprev : (e ∩ bfsLayer H.primalGraph r₀ (i - 1)).Nonempty
  · right; left
    refine ⟨fun x hxe ↦ ?_, hprev⟩
    rcases h3 x hxe with h | h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ h
    · exact False.elim (hno_both ⟨hprev, ⟨x, mem_inter.mpr ⟨hxe, h⟩⟩⟩)
  · by_cases hnext : (e ∩ bfsLayer H.primalGraph r₀ (i + 1)).Nonempty
    · right; right
      refine ⟨fun x hxe ↦ ?_, hnext⟩
      rcases h3 x hxe with h | h | h
      · exact False.elim (hprev ⟨x, mem_inter.mpr ⟨hxe, h⟩⟩)
      · exact mem_union_left _ h
      · exact mem_union_right _ h
    · left
      intro x hxe
      rcases h3 x hxe with h | h | h
      · exact False.elim (hprev ⟨x, mem_inter.mpr ⟨hxe, h⟩⟩)
      · exact h
      · exact False.elim (hnext ⟨x, mem_inter.mpr ⟨hxe, h⟩⟩)

end BfsLayers

/-! ### BFS parent tree and sibling witness collisions -/

section BfsDetours

variable {V : Type*}

private lemma exists_bfs_parent {G : SimpleGraph V} {r₀ v : V} {m : ℕ}
    (hm : 1 ≤ m) (hv : G.edist r₀ v = (m : ℕ∞)) :
    ∃ p : V, G.Adj p v ∧ G.edist r₀ p = ((m - 1 : ℕ) : ℕ∞) := by
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hv
  have hnil : ¬ w.Nil := fun h ↦ by have := h.length_eq_zero; omega
  refine ⟨w.penultimate, w.adj_penultimate hnil, le_antisymm ?_ ?_⟩
  · simpa [Walk.length_dropLast, hw] using (w.dropLast.edist_le : G.edist r₀ w.penultimate ≤ _)
  · have htri : (m : ℕ∞) ≤ G.edist r₀ w.penultimate + 1 := by
      calc (m : ℕ∞) = G.edist r₀ v := hv.symm
        _ ≤ G.edist r₀ w.penultimate + G.edist w.penultimate v := SimpleGraph.edist_triangle
        _ = G.edist r₀ w.penultimate + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr (w.adj_penultimate hnil)]
    cases h : G.edist r₀ w.penultimate with
    | top => exact le_top
    | coe s =>
      rw [h] at htri
      have : m ≤ s + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : m - 1 ≤ s)

/-- Selected breadth-first parent `p(x)` of `x : V` in `G` with respect to root `r₀` (returning
`r₀` when `x = r₀` or `x` is unreachable from `r₀`). -/
public noncomputable def bfsParent (G : SimpleGraph V) (r₀ x : V) : V := by
  classical
  exact if h : ∃ m : ℕ, 1 ≤ m ∧ G.edist r₀ x = (m : ℕ∞) then
    (exists_bfs_parent h.choose_spec.1 h.choose_spec.2).choose
  else r₀

/-- Specification of `bfsParent G r₀ x` when `G.edist r₀ x = m` (`1 ≤ m`). -/
public theorem bfsParent_spec {G : SimpleGraph V} {r₀ x : V} {m : ℕ}
    (hm : 1 ≤ m) (hx : G.edist r₀ x = (m : ℕ∞)) :
    G.Adj (bfsParent G r₀ x) x ∧
      G.edist r₀ (bfsParent G r₀ x) = ((m - 1 : ℕ) : ℕ∞) := by
  classical
  have hex : ∃ t : ℕ, 1 ≤ t ∧ G.edist r₀ x = (t : ℕ∞) := ⟨m, hm, hx⟩
  have hdef : bfsParent G r₀ x =
      (exists_bfs_parent hex.choose_spec.1 hex.choose_spec.2).choose := by
    dsimp only [bfsParent]
    split_ifs
    rfl
  have heq : hex.choose = m := Nat.cast_injective (hex.choose_spec.2.symm.trans hx)
  rw [hdef]
  have hspec := (exists_bfs_parent hex.choose_spec.1 hex.choose_spec.2).choose_spec
  exact ⟨hspec.1, hspec.2.trans (by rw [heq])⟩

/-- At the root `r₀`, `bfsParent G r₀ r₀ = r₀`. -/
@[simp]
public theorem bfsParent_root (G : SimpleGraph V) (r₀ : V) :
    bfsParent G r₀ r₀ = r₀ := by
  classical
  have h0 : G.edist r₀ r₀ = 0 := SimpleGraph.edist_self
  have hnot : ¬ ∃ m : ℕ, 1 ≤ m ∧ G.edist r₀ r₀ = (m : ℕ∞) := by
    rintro ⟨m, hm, hEq⟩
    rw [h0] at hEq
    have : 0 = m := by exact_mod_cast hEq
    omega
  change (if h : ∃ m : ℕ, 1 ≤ m ∧ G.edist r₀ r₀ = (m : ℕ∞) then
    (exists_bfs_parent h.choose_spec.1 h.choose_spec.2).choose else r₀) = r₀
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- If `x ≠ r₀` in a connected graph `G`, `bfsParent G r₀ x` is adjacent to `x`. -/
public theorem bfsParent_adj_of_ne {G : SimpleGraph V} (hconn : G.Connected)
    {r₀ x : V} (hx : x ≠ r₀) :
    G.Adj (bfsParent G r₀ x) x := by
  have hne_top : G.edist r₀ x ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r₀ x)
  set m : ℕ := (G.edist r₀ x).toNat
  have hm_eq : G.edist r₀ x = (m : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hm_eq
    exact hx hm_eq.symm
  exact (bfsParent_spec hm1 hm_eq).1

/-- Iterating `bfsParent G r₀` `t` times from `x` at distance `m` (`t ≤ m`) reaches distance
`m - t`. -/
public theorem edist_iterate_bfsParent {G : SimpleGraph V} {r₀ x : V} {m : ℕ}
    (hx : G.edist r₀ x = (m : ℕ∞)) :
    ∀ {t : ℕ}, t ≤ m → G.edist r₀ ((bfsParent G r₀)^[t] x) = ((m - t : ℕ) : ℕ∞)
  | 0, _ => by simpa using hx
  | t + 1, ht => by
    rw [Function.iterate_succ_apply']
    have hprev := edist_iterate_bfsParent hx (t := t) (by omega)
    simpa [show m - t - 1 = m - (t + 1) by omega] using
      (bfsParent_spec (by omega : 1 ≤ m - t) hprev).2

/-- Iterating `bfsParent G r₀` `m` times from `x` at distance `m` reaches `r₀`. -/
public theorem iterate_bfsParent_eq_root {G : SimpleGraph V} {r₀ x : V} {m : ℕ}
    (hx : G.edist r₀ x = (m : ℕ∞)) :
    (bfsParent G r₀)^[m] x = r₀ := by
  have hed := edist_iterate_bfsParent hx le_rfl
  rw [Nat.sub_self, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hed
  exact hed.symm

/-- Each step `(bfsParent G r₀)^[t + 1] x ~ (bfsParent G r₀)^[t] x` (`t < m`) is an edge of `G`.
-/
public theorem adj_iterate_bfsParent {G : SimpleGraph V} {r₀ x : V} {m t : ℕ}
    (hx : G.edist r₀ x = (m : ℕ∞)) (ht : t < m) :
    G.Adj ((bfsParent G r₀)^[t + 1] x) ((bfsParent G r₀)^[t] x) := by
  rw [Function.iterate_succ_apply']
  exact (bfsParent_spec (by omega : 1 ≤ m - t) (edist_iterate_bfsParent hx (by omega))).1

/-- Any vertex reachable from `r₀` in `m` BFS steps stays strictly distinct from `r₀` during the
first `s < m` parent steps. -/
public theorem iterate_bfsParent_ne_root_of_lt {G : SimpleGraph V} {r₀ x : V} {m s : ℕ}
    (hx : G.edist r₀ x = (m : ℕ∞)) (hs : s < m) :
    (bfsParent G r₀)^[s] x ≠ r₀ := fun hEq ↦ by
  have hed := edist_iterate_bfsParent hx (t := s) (by omega)
  rw [hEq, SimpleGraph.edist_self] at hed
  have : 0 = m - s := by exact_mod_cast hed
  omega

/-- The finset `E_T = {ψ_H(p(x), x) | x ∈ V \ {r₀}} ⊆ H.edges` of witness hyperedges of all
BFS tree edges in a connected linear `r`-uniform hypergraph `H`. -/
public noncomputable def bfsTreeEdges [Fintype V] {r : ℕ} {H : UniformHypergraph r V}
    (hlin : H.IsLinear) (hconn : H.primalGraph.Connected) (r₀ : V) : Finset (Finset V) := by
  classical
  exact (univ.erase r₀).attach.image fun x ↦
    hlin.uniqueEdge (bfsParent_adj_of_ne hconn (ne_of_mem_erase x.property))

/-- Membership characterization of `bfsTreeEdges hlin hconn r₀`. -/
public theorem mem_bfsTreeEdges_iff [Fintype V] {r : ℕ} {H : UniformHypergraph r V}
    (hlin : H.IsLinear) (hconn : H.primalGraph.Connected) (r₀ : V) {e : Finset V} :
    e ∈ bfsTreeEdges hlin hconn r₀ ↔
      ∃ (x : V) (hx : x ≠ r₀), hlin.uniqueEdge (bfsParent_adj_of_ne hconn hx) = e := by
  classical
  simp only [bfsTreeEdges, mem_image, mem_attach, true_and, Subtype.exists, mem_erase, mem_univ,
    and_true]

/-- Every tree-edge witness belongs to `H.edges`. -/
public theorem bfsTreeEdges_subset_edges [Fintype V] {r : ℕ} {H : UniformHypergraph r V}
    (hlin : H.IsLinear) (hconn : H.primalGraph.Connected) (r₀ : V) :
    bfsTreeEdges hlin hconn r₀ ⊆ H.edges := by
  intro e he
  rcases (mem_bfsTreeEdges_iff hlin hconn r₀).mp he with ⟨x, hx, rfl⟩
  exact hlin.uniqueEdge_mem _

/-- **Sibling-only tree-edge collision characterization**: in a linear `3`-uniform hypergraph `H`
with connected primal graph `H.primalGraph`, two distinct non-root vertices `x₁ ≠ x₂` have the same
BFS tree-edge witness `ψ_H(p(x₁), x₁) = ψ_H(p(x₂), x₂)` if and only if they share the same BFS
parent `z := p(x₁) = p(x₂)` and their common witness hyperedge is `{z, x₁, x₂}`. -/
public theorem uniqueEdge_bfsParent_eq_iff [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.primalGraph.Connected)
    {r₀ x₁ x₂ : V} (hx₁ : x₁ ≠ r₀) (hx₂ : x₂ ≠ r₀) (hne : x₁ ≠ x₂) :
    hlin.uniqueEdge (bfsParent_adj_of_ne hconn hx₁) =
        hlin.uniqueEdge (bfsParent_adj_of_ne hconn hx₂) ↔
      bfsParent H.primalGraph r₀ x₁ = bfsParent H.primalGraph r₀ x₂ ∧
        hlin.uniqueEdge (bfsParent_adj_of_ne hconn hx₁) =
          ({bfsParent H.primalGraph r₀ x₁, x₁, x₂} : Finset V) := by
  constructor
  · intro hEq
    set h := hlin.uniqueEdge (bfsParent_adj_of_ne hconn hx₁)
    have hh_mem : h ∈ H.edges := hlin.uniqueEdge_mem _
    have hh_card : #h = 3 := H.edge_card h hh_mem
    have hp₁_mem : bfsParent H.primalGraph r₀ x₁ ∈ h := hlin.left_mem_uniqueEdge _
    have hx₁_mem : x₁ ∈ h := hlin.right_mem_uniqueEdge _
    have hp₂_mem : bfsParent H.primalGraph r₀ x₂ ∈ h := hEq ▸ hlin.left_mem_uniqueEdge _
    have hx₂_mem : x₂ ∈ h := hEq ▸ hlin.right_mem_uniqueEdge _
    have hne_top₁ : H.primalGraph.edist r₀ x₁ ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r₀ x₁)
    have hne_top₂ : H.primalGraph.edist r₀ x₂ ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r₀ x₂)
    set m₁ : ℕ := (H.primalGraph.edist r₀ x₁).toNat
    set m₂ : ℕ := (H.primalGraph.edist r₀ x₂).toNat
    have hm₁ : H.primalGraph.edist r₀ x₁ = (m₁ : ℕ∞) := (ENat.natCast_toNat hne_top₁).symm
    have hm₂ : H.primalGraph.edist r₀ x₂ = (m₂ : ℕ∞) := (ENat.natCast_toNat hne_top₂).symm
    have hm₁_pos : 1 ≤ m₁ := by
      by_contra h0
      have hm0 : m₁ = 0 := by omega
      rw [hm0, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hm₁
      exact hx₁ hm₁.symm
    have hm₂_pos : 1 ≤ m₂ := by
      by_contra h0
      have hm0 : m₂ = 0 := by omega
      rw [hm0, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hm₂
      exact hx₂ hm₂.symm
    have hp₁_ed : H.primalGraph.edist r₀ (bfsParent H.primalGraph r₀ x₁) =
        ((m₁ - 1 : ℕ) : ℕ∞) :=
      (bfsParent_spec hm₁_pos hm₁).2
    have hp₂_ed : H.primalGraph.edist r₀ (bfsParent H.primalGraph r₀ x₂) =
        ((m₂ - 1 : ℕ) : ℕ∞) :=
      (bfsParent_spec hm₂_pos hm₂).2
    have hm_eq : m₁ = m₂ := by
      have hle1 : m₁ ≤ m₂ := by
        by_cases heq1 : x₁ = bfsParent H.primalGraph r₀ x₂
        · rw [heq1] at hm₁
          have : m₁ = m₂ - 1 := Nat.cast_injective (hm₁.symm.trans hp₂_ed)
          omega
        · have hadj : H.primalGraph.Adj x₁ (bfsParent H.primalGraph r₀ x₂) :=
            primalGraph_adj.mpr ⟨heq1, h, hh_mem, hx₁_mem, hp₂_mem⟩
          have htri : (m₁ : ℕ∞) ≤ ((m₂ - 1 : ℕ) : ℕ∞) + 1 := by
            calc (m₁ : ℕ∞) = H.primalGraph.edist r₀ x₁ := hm₁.symm
              _ ≤ H.primalGraph.edist r₀ (bfsParent H.primalGraph r₀ x₂) +
                    H.primalGraph.edist (bfsParent H.primalGraph r₀ x₂) x₁ :=
                  SimpleGraph.edist_triangle
              _ = ((m₂ - 1 : ℕ) : ℕ∞) + 1 := by
                rw [hp₂_ed, SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm]
          have : m₁ ≤ (m₂ - 1) + 1 := by exact_mod_cast htri
          omega
      have hle2 : m₂ ≤ m₁ := by
        by_cases heq2 : x₂ = bfsParent H.primalGraph r₀ x₁
        · rw [heq2] at hm₂
          have : m₂ = m₁ - 1 := Nat.cast_injective (hm₂.symm.trans hp₁_ed)
          omega
        · have hadj : H.primalGraph.Adj x₂ (bfsParent H.primalGraph r₀ x₁) :=
            primalGraph_adj.mpr ⟨heq2, h, hh_mem, hx₂_mem, hp₁_mem⟩
          have htri : (m₂ : ℕ∞) ≤ ((m₁ - 1 : ℕ) : ℕ∞) + 1 := by
            calc (m₂ : ℕ∞) = H.primalGraph.edist r₀ x₂ := hm₂.symm
              _ ≤ H.primalGraph.edist r₀ (bfsParent H.primalGraph r₀ x₁) +
                    H.primalGraph.edist (bfsParent H.primalGraph r₀ x₁) x₂ :=
                  SimpleGraph.edist_triangle
              _ = ((m₁ - 1 : ℕ) : ℕ∞) + 1 := by
                rw [hp₁_ed, SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm]
          have : m₂ ≤ (m₁ - 1) + 1 := by exact_mod_cast htri
          omega
      omega
    have hp₁_ne_x₁ : bfsParent H.primalGraph r₀ x₁ ≠ x₁ :=
      (bfsParent_adj_of_ne hconn hx₁).ne
    have hp₁_ne_x₂ : bfsParent H.primalGraph r₀ x₁ ≠ x₂ := fun hEq' ↦ by
      rw [hEq'] at hp₁_ed
      have : m₁ - 1 = m₂ := Nat.cast_injective (hp₁_ed.symm.trans hm₂)
      omega
    have hsub : ({bfsParent H.primalGraph r₀ x₁, x₁, x₂} : Finset V) ⊆ h := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hp₁_mem
      · exact hx₁_mem
      · exact hx₂_mem
    have hcard3 : #({bfsParent H.primalGraph r₀ x₁, x₁, x₂} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hp₁_ne_x₁, hp₁_ne_x₂]),
        card_insert_of_notMem (by simp [hne]), card_singleton]
    have hh_eq : h = {bfsParent H.primalGraph r₀ x₁, x₁, x₂} :=
      (eq_of_subset_of_card_le hsub (by rw [hh_card, hcard3])).symm
    have hp_eq : bfsParent H.primalGraph r₀ x₁ = bfsParent H.primalGraph r₀ x₂ := by
      have hp₂_in :
          bfsParent H.primalGraph r₀ x₂ ∈ ({bfsParent H.primalGraph r₀ x₁, x₁, x₂} : Finset V) :=
        hh_eq ▸ hp₂_mem
      simp only [mem_insert, mem_singleton] at hp₂_in
      rcases hp₂_in with hEqP | hEq1 | hEq2
      · exact hEqP.symm
      · exfalso
        rw [hEq1] at hp₂_ed
        have : m₂ - 1 = m₁ := Nat.cast_injective (hp₂_ed.symm.trans hm₁)
        omega
      · exact False.elim ((bfsParent_adj_of_ne hconn hx₂).ne hEq2)
    exact ⟨hp_eq, hh_eq⟩
  · rintro ⟨hp_eq, hh_eq⟩
    symm
    apply hlin.uniqueEdge_eq_of_mem (bfsParent_adj_of_ne hconn hx₂) (hlin.uniqueEdge_mem _)
    · rw [hh_eq, ← hp_eq]; simp
    · rw [hh_eq]; simp

/-- Congruence of the BFS parent hyperedge witness under equal non-root vertices. -/
public theorem uniqueEdge_bfsParent_congr {r : ℕ} {H : UniformHypergraph r V}
    (hlin : H.IsLinear) (hconn : H.primalGraph.Connected) {r₀ z₁ z₂ : V}
    (hz₁ : z₁ ≠ r₀) (hz₂ : z₂ ≠ r₀) (hEq : z₁ = z₂) :
    hlin.uniqueEdge (bfsParent_adj_of_ne hconn hz₁) =
      hlin.uniqueEdge (bfsParent_adj_of_ne hconn hz₂) := by
  subst hEq
  rfl

end BfsDetours

end PaperLib.Combinatorics.Hypergraph
