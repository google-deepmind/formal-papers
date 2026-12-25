module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle

import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
import PaperLib.Topology.Path.Arc
import TauCeti.Topology.Path.Arc

/-!
# Elementary Outer-Cycle Graph Surgeries

This module develops outer-cycle planar drawing preservation under the three elementary graph
surgeries used in the Chen--Yu planar circumference proof:

* `addEdge`: adding a single undirected edge to a `SimpleGraph`.
* `block_outerCycle`: induced $2$-connected subgraphs inherit an outer-cycle drawing preserving
  parent outer-cycle vertices, edges, and exterior adjacencies.
* `degTwoReduce_outerCycle`: smoothing a degree-$2$ outer-cycle vertex with non-adjacent neighbors
  preserves the outer-cycle drawing with the exact same outer curve.
* `twoCutSplit_outerCycle`: splitting along a $2$-cut `{a, b}` on the outer cycle (both when `a`
  and `b` are non-adjacent, routing the new virtual edge along the complementary outer arc, and
  when `a` and `b` are adjacent, applying theta-curve crosscut decomposition).
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

/-! ### 1. Adding a single undirected edge -/

section AddEdge

variable {V : Type*}

/-- Add the undirected edge `s(a, b)` (if `a ≠ b`) to a simple graph `G`. -/
def addEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}

@[simp]
lemma addEdge_adj {G : SimpleGraph V} {a b u v : V} :
    (addEdge G a b).Adj u v ↔ G.Adj u v ∨ (s(u, v) = s(a, b) ∧ u ≠ v) := by
  simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, mem_singleton_iff]

lemma le_addEdge (G : SimpleGraph V) (a b : V) : G ≤ addEdge G a b :=
  le_sup_left

lemma addEdge_eq_self_of_adj {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    addEdge G a b = G := by
  ext u v
  simp only [addEdge_adj, or_iff_left_iff_imp]
  rintro ⟨heq, -⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

lemma addEdge_adj_self_pair {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    (addEdge G a b).Adj a b :=
  addEdge_adj.mpr (Or.inr ⟨rfl, hab⟩)

end AddEdge

/-! ### 2. Induced 2-connected subgraphs (`block_outerCycle`) -/

section BlockOuterCycle

variable {V : Type*}

lemma isSimpleCycle_map_val_of_induce {G : SimpleGraph V} {D : Set V} {C : List D}
    (hC : IsSimpleCycle (G.induce D) C) : IsSimpleCycle G (C.map Subtype.val) := by
  rcases hC with ⟨hnodup, hlen, hadj⟩
  refine ⟨hnodup.map Subtype.val_injective, by simpa using hlen, fun i hi ↦ ?_⟩
  have hi' : i < C.length := by simpa using hi
  have h : G.Adj (C[i]'hi').val (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))).val := hadj i hi'
  simpa only [List.getElem_map, List.length_map] using h

lemma cycleEdgeSet_map_val_iff {D : Set V} {C : List D} {x y : D} :
    s(x.val, y.val) ∈ cycleEdgeSet (C.map Subtype.val) ↔ s(x, y) ∈ cycleEdgeSet C := by
  constructor
  · rintro ⟨i, hi, heq⟩
    have hi' : i < C.length := by simpa using hi
    refine ⟨i, hi', ?_⟩
    simp only [List.length_map, List.getElem_map] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, by simpa using hi, ?_⟩
    simp only [List.length_map, List.getElem_map]
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]

lemma cycleCurve_induce_eq {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {D : Set V} (C : List D) :
    cycleCurve (ν ∘ Subtype.val) (fun _ _ (h : (G.induce D).Adj _ _) ↦ γ h) C =
      cycleCurve ν γ (C.map Subtype.val) := by
  ext z
  simp only [mem_cycleCurve_iff]
  constructor
  · rintro ⟨u, v, huv, he, hz⟩
    exact ⟨u.val, v.val, huv, cycleEdgeSet_map_val_iff.mpr he, hz⟩
  · rintro ⟨u, v, huv, he, hz⟩
    obtain ⟨i, hi, heq⟩ := he
    have hi' : i < C.length := by simpa using hi
    let a : D := C[i]
    let b : D := C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))
    have hab_eq : s(u, v) = s(a.val, b.val) := by
      simpa only [List.length_map, List.getElem_map] using heq
    rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, huv, ⟨i, hi', rfl⟩, hz⟩
    · refine ⟨b, a, huv, ⟨i, hi', Sym2.eq_swap⟩, hz⟩

/-- Every $2$-vertex-connected induced subgraph `D` of an outer-cycle drawing `(G, ν, γ, C)`
admits an outer-cycle drawing with outer cycle `C_D` preserving all parent outer-cycle vertices,
parent outer-cycle edges, and exterior adjacencies. -/
theorem block_outerCycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {D : Set V} (hD2 : (G.induce D).IsVertexConnected 2) :
    ∃ C_D : List D,
      IsOuterCycleDrawing (G.induce D) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D ∧
      (∀ x : D, x.val ∈ C → x ∈ C_D) ∧
      (∀ x y : D, s(x.val, y.val) ∈ cycleEdgeSet C → s(x, y) ∈ cycleEdgeSet C_D) ∧
      (∀ (x : D) (y : V), G.Adj x.val y →
        ν y ∈ jordanOutside (cycleCurve ν γ (C_D.map Subtype.val)) → x ∈ C_D) := by
  let f : Copy (G.induce D) G :=
    ⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩
  have hdrawD : (G.induce D).IsPlanarDrawing (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) :=
    h.drawing.comap_copy f
  obtain ⟨C_D, hOCD⟩ := exists_isOuterCycleDrawing hD2 hdrawD
  have hCD_G : IsSimpleCycle G (C_D.map Subtype.val) :=
    isSimpleCycle_map_val_of_induce hOCD.cycle
  have hcurve : cycleCurve (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D =
      cycleCurve ν γ (C_D.map Subtype.val) := cycleCurve_induce_eq C_D
  refine ⟨C_D, hOCD, ?_, ?_, ?_⟩
  · intro x hxC
    have hfh : ν x.val ∈ filledHull (cycleCurve ν γ (C_D.map Subtype.val)) :=
      hcurve ▸ hOCD.vertex_mem_filledHull x
    have hmem : x.val ∈ C_D.map Subtype.val :=
      h.mem_cycle_of_mem_parentCycle_of_mem_filledHull hCD_G hxC hfh
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    exact Subtype.ext hyx ▸ hy
  · intro x y heC
    have hxy : G.Adj x.val y.val := h.cycle.adj_of_mem_cycleEdgeSet heC
    have hsub : range (γ hxy) ⊆ filledHull (cycleCurve ν γ (C_D.map Subtype.val)) :=
      hcurve ▸ hOCD.edge_subset_filledHull (u := x) (v := y) hxy
    exact cycleEdgeSet_map_val_iff.mp
      (h.edge_mem_cycle_of_mem_parentCycle hCD_G hxy heC hsub)
  · intro x y hxy hy_out
    have hfh : ν x.val ∈ filledHull (cycleCurve ν γ (C_D.map Subtype.val)) :=
      hcurve ▸ hOCD.vertex_mem_filledHull x
    have hmem : x.val ∈ C_D.map Subtype.val :=
      IsPlanarDrawing.mem_cycle_of_adj_jordanOutside h.drawing hCD_G hxy hfh hy_out
    rw [List.mem_map] at hmem
    obtain ⟨z, hz, hzx⟩ := hmem
    exact Subtype.ext hzx ▸ hz

end BlockOuterCycle

/-! ### 3. Smoothing a degree-2 outer-cycle vertex (`degTwoReduce_outerCycle`) -/

section DegTwoReduce

variable {V : Type*}

private lemma image_Ioo_symm_eq {a b : ℂ} {p : _root_.Path a b} (hp : Injective p) :
    p.symm '' Ioo (0 : I) 1 = p '' Ioo (0 : I) 1 := by
  have h1 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo
    (_root_.Path.injective_symm_iff.mpr hp)
  have h2 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp
  rw [← h1, ← h2, _root_.Path.symm_range, pair_comm]

/-- Smoothing a degree-$2$ outer-cycle vertex `v` whose neighbors `u, x` are non-adjacent preserves
`IsOuterCycleDrawing` on `{w : V | w ≠ v}` with outer cycle obtained by dropping `v` from `C`. -/
theorem degTwoReduce_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {v u x : V} {rest : List V}
    (hC_eq : C = v :: x :: rest) (hrest : rest ≠ []) (hlast : rest.getLast hrest = u)
    (hnadj : ¬ G.Adj u x) (hlen : 4 ≤ C.length) :
    ∃ (hu : u ≠ v) (hx : x ≠ v) (C' : List ({w : V | w ≠ v} : Set V))
      (γ' : ∀ ⦃a b : ({w : V | w ≠ v} : Set V)⦄,
        (addEdge (G.induce {w : V | w ≠ v}) ⟨u, hu⟩ ⟨x, hx⟩).Adj a b →
          _root_.Path (ν a.val) (ν b.val)),
      IsOuterCycleDrawing (addEdge (G.induce {w : V | w ≠ v}) ⟨u, hu⟩ ⟨x, hx⟩)
        (ν ∘ Subtype.val) γ' C' ∧
      C'.map Subtype.val = x :: rest ∧
      s((⟨u, hu⟩ : ({w : V | w ≠ v} : Set V)), ⟨x, hx⟩) ∈ cycleEdgeSet C' := by
  classical
  have hC_len : C.length = rest.length + 2 := by simp [hC_eq]
  have hnodup : (v :: x :: rest).Nodup := hC_eq ▸ h.cycle.1
  rw [List.nodup_cons] at hnodup
  obtain ⟨hv_not, hxr_nodup⟩ := hnodup
  have hx_ne : x ≠ v := fun hEq ↦ hv_not (by simp [hEq])
  have hu_mem_xr : u ∈ x :: rest := List.mem_cons_of_mem x (hlast ▸ List.getLast_mem hrest)
  have hu_ne : u ≠ v := fun hEq ↦ hv_not (hEq ▸ hu_mem_xr)
  have hux_ne : u ≠ x := by
    intro hEq
    rw [List.nodup_cons] at hxr_nodup
    exact hxr_nodup.1 (hEq ▸ hlast ▸ List.getLast_mem hrest)
  have hC0 : C[0]'(by omega) = v := by simp [hC_eq]
  have hClast : C[C.length - 1]'(by omega) = u := by
    have hne : C ≠ [] := by simp [hC_eq]
    rw [← List.getLast_eq_getElem hne]
    simp [hC_eq, List.getLast_cons (List.cons_ne_nil x rest), List.getLast_cons hrest, hlast]
  have hvx : G.Adj v x := by
    have h0 := h.cycle.2.2 0 (by omega)
    have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at h0
    simpa [hC_eq] using h0
  have huv : G.Adj u v := by
    have hlast_idx : C.length - 1 < C.length := by omega
    have hlast_adj := h.cycle.2.2 (C.length - 1) hlast_idx
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod] at hlast_adj
    rwa [hC0, hClast] at hlast_adj
  let V' := ({w : V | w ≠ v} : Set V)
  let u' : V' := ⟨u, hu_ne⟩
  let x' : V' := ⟨x, hx_ne⟩
  let G' : SimpleGraph V' := addEdge (G.induce {w : V | w ≠ v}) u' x'
  let α : _root_.Path (ν u) (ν x) := (γ huv).trans (γ hvx)
  have hα_inj : Injective α := h.drawing.injective_trans_of_ne huv hvx hux_ne
  have hα_ioo : α '' Ioo (0 : I) 1 =
      (γ huv '' Ioo (0 : I) 1) ∪ {ν v} ∪ (γ hvx '' Ioo (0 : I) 1) :=
    h.drawing.image_Ioo_trans_of_ne huv hvx hux_ne
  let γ' : ∀ ⦃a b : V'⦄, G'.Adj a b → _root_.Path (ν a.val) (ν b.val) := fun a b hab ↦
    if hG : G.Adj a.val b.val then γ hG
    else if ha : a = u' ∧ b = x' then
      ha.1.symm ▸ ha.2.symm ▸ α
    else
      have hba : a = x' ∧ b = u' := by
        rcases addEdge_adj.mp hab with h1 | ⟨heq, -⟩
        · exact (hG h1).elim
        · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (ha ⟨h1, h2⟩).elim
          · exact ⟨h1, h2⟩
      hba.1.symm ▸ hba.2.symm ▸ α.symm
  have hγ'_old : ∀ ⦃a b : V'⦄ (hab : G'.Adj a b) (hG : G.Adj a.val b.val),
      γ' hab = γ hG := fun a b hab hG ↦ by simp only [γ', hG, ↓reduceDIte]
  have hγ'_new_range : ∀ ⦃a b : V'⦄ (hab : G'.Adj a b),
      ¬ G.Adj a.val b.val → range (γ' hab) = range α := fun a b hab hG ↦ by
    simp only [γ', hG, ↓reduceDIte]
    split_ifs with ha
    · rcases ha with ⟨rfl, rfl⟩; rfl
    · rcases addEdge_adj.mp hab with h1 | ⟨heq, -⟩
      · exact (hG h1).elim
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (ha ⟨h1, h2⟩).elim
        · subst h1; subst h2; exact _root_.Path.symm_range α
  have hγ'_new_ioo : ∀ ⦃a b : V'⦄ (hab : G'.Adj a b),
      ¬ G.Adj a.val b.val → γ' hab '' Ioo (0 : I) 1 = α '' Ioo (0 : I) 1 := fun a b hab hG ↦ by
    simp only [γ', hG, ↓reduceDIte]
    split_ifs with ha
    · rcases ha with ⟨rfl, rfl⟩; rfl
    · rcases addEdge_adj.mp hab with h1 | ⟨heq, -⟩
      · exact (hG h1).elim
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (ha ⟨h1, h2⟩).elim
        · subst h1; subst h2; exact image_Ioo_symm_eq hα_inj
  have hdraw' : G'.IsPlanarDrawing (ν ∘ Subtype.val) γ' := by
    rw [isPlanarDrawing_iff]
    refine ⟨h.drawing.injective_vertex.comp Subtype.val_injective, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases hG : G.Adj a.val b.val
      · rw [hγ'_old hab hG]; exact h.drawing.injective_arc hG
      · simp only [γ', hG, ↓reduceDIte]
        split_ifs with ha
        · rcases ha with ⟨rfl, rfl⟩; exact hα_inj
        · rcases addEdge_adj.mp hab with h1 | ⟨heq, -⟩
          · exact (hG h1).elim
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (ha ⟨h1, h2⟩).elim
            · subst h1; subst h2; exact _root_.Path.injective_symm_iff.mpr hα_inj
    · intro a b hab
      by_cases hG : G.Adj a.val b.val
      · rw [hγ'_old hab.symm hG.symm, hγ'_old hab hG]; exact h.drawing.range_symm hG
      · rw [hγ'_new_range hab.symm (fun hba ↦ hG hba.symm), hγ'_new_range hab hG]
    · intro a b hab w
      by_cases hG : G.Adj a.val b.val
      · rw [hγ'_old hab hG]; exact h.drawing.vertex_notMem_image_Ioo hG w.val
      · rw [hγ'_new_ioo hab hG, hα_ioo]
        rintro ((h1 | h2) | h3)
        · exact h.drawing.vertex_notMem_image_Ioo huv w.val h1
        · exact w.property (h.drawing.injective_vertex (mem_singleton_iff.mp h2))
        · exact h.drawing.vertex_notMem_image_Ioo hvx w.val h3
    · intro a b c d hab hcd hne
      by_cases hG1 : G.Adj a.val b.val
      · rw [hγ'_old hab hG1]
        by_cases hG2 : G.Adj c.val d.val
        · rw [hγ'_old hcd hG2]
          refine h.drawing.disjoint_image_Ioo hG1 hG2 fun heq ↦ hne ?_
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
        · rw [hγ'_new_ioo hcd hG2, hα_ioo]
          have hne1 : s(a.val, b.val) ≠ s(u, v) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩
            · exact b.property h2
            · exact a.property h1
          have hne2 : s(a.val, b.val) ≠ s(v, x) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact a.property h1
            · exact b.property h2
          exact ((h.drawing.disjoint_image_Ioo hG1 huv hne1).union_right
            (disjoint_singleton_right.mpr (h.drawing.vertex_notMem_image_Ioo hG1 v))).union_right
            (h.drawing.disjoint_image_Ioo hG1 hvx hne2)
      · rw [hγ'_new_ioo hab hG1, hα_ioo]
        by_cases hG2 : G.Adj c.val d.val
        · rw [hγ'_old hcd hG2]
          have hne1 : s(u, v) ≠ s(c.val, d.val) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨-, h2⟩
            · exact d.property h2.symm
            · exact c.property h2.symm
          have hne2 : s(v, x) ≠ s(c.val, d.val) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact c.property h1.symm
            · exact d.property h1.symm
          exact ((h.drawing.disjoint_image_Ioo huv hG2 hne1).union_left
            (disjoint_singleton_left.mpr (h.drawing.vertex_notMem_image_Ioo hG2 v))).union_left
            (h.drawing.disjoint_image_Ioo hvx hG2 hne2)
        · exfalso
          rcases addEdge_adj.mp hab with h1 | ⟨heq1, -⟩
          · exact hG1 h1
          · rcases addEdge_adj.mp hcd with h2 | ⟨heq2, -⟩
            · exact hG2 h2
            · exact hne (heq1.trans heq2.symm)
  let C' : List V' :=
    (x :: rest).attach.map fun ⟨w, hw⟩ ↦ ⟨w, fun hEq ↦ hv_not (hEq ▸ hw)⟩
  have hC'_map : C'.map Subtype.val = x :: rest := by
    simp [C']
  have hC'_len : C'.length = rest.length + 1 := by
    have := congrArg List.length hC'_map; simpa using this
  have hC'_get : ∀ (i : ℕ) (hi : i < C'.length), (C'[i]'hi).val = (x :: rest)[i]'(by
      simpa [hC'_len] using hi) := fun i hi ↦ by
    have h1 := congrArg (fun L ↦ L[i]?) hC'_map
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by simpa [hC'_len] using hi : i < (x :: rest).length),
      Option.map_some, Option.some.injEq] at h1
    exact h1
  have hC'_0 : C'[0]'(by omega) = x' := Subtype.ext (by rw [hC'_get 0 (by omega)]; rfl)
  have hC'_last : C'[C'.length - 1]'(by omega) = u' := Subtype.ext (by
    rw [hC'_get (C'.length - 1) (by omega)]
    have hne : x :: rest ≠ [] := List.cons_ne_nil x rest
    have hlen1 : C'.length - 1 = (x :: rest).length - 1 := by simp [hC'_len]
    simp only [hlen1, ← List.getLast_eq_getElem hne, List.getLast_cons hrest, hlast]
    rfl)
  have hC'_cyc : IsSimpleCycle G' C' := by
    refine ⟨List.Nodup.of_map Subtype.val (hC'_map ▸ hxr_nodup), by omega, fun i hi ↦ ?_⟩
    by_cases hlast_i : i = C'.length - 1
    · subst hlast_i
      have hmod : (C'.length - 1 + 1) % C'.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod, hC'_last, hC'_0]
      exact addEdge_adj_self_pair (fun hEq ↦ hux_ne (congrArg Subtype.val hEq))
    · have hi1 : i + 1 < C'.length := by omega
      have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt hi1
      simp only [hmod]
      apply le_addEdge
      change G.Adj (C'[i]'hi).val (C'[i + 1]'hi1).val
      rw [hC'_get i hi, hC'_get (i + 1) hi1]
      have hC_i : i + 1 < C.length := by omega
      have hC_adj := h.cycle.2.2 (i + 1) hC_i
      have hC_mod : (i + 1 + 1) % C.length = i + 2 := Nat.mod_eq_of_lt (by omega)
      simp only [hC_mod] at hC_adj
      simpa only [hC_eq, List.getElem_cons_succ] using hC_adj
  have hux_mem_C' : s(u', x') ∈ cycleEdgeSet C' := by
    refine ⟨C'.length - 1, by omega, ?_⟩
    have hmod : (C'.length - 1 + 1) % C'.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod, hC'_last, hC'_0]
  have hcurve_eq : cycleCurve (ν ∘ Subtype.val) γ' C' = cycleCurve ν γ C := by
    ext z
    simp only [mem_cycleCurve_iff]
    constructor
    · rintro ⟨a, b, hab, he, hz⟩
      by_cases hG : G.Adj a.val b.val
      · rw [hγ'_old hab hG] at hz
        obtain ⟨i, hi, heq⟩ := he
        by_cases hlast_i : i = C'.length - 1
        · subst hlast_i
          have hmod : (C'.length - 1 + 1) % C'.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [hmod, hC'_last, hC'_0] at heq
          exfalso
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnadj hG
          · exact hnadj hG.symm
        · have hi1 : i + 1 < C'.length := by omega
          have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt hi1
          simp only [hmod] at heq
          refine ⟨a.val, b.val, hG, ⟨i + 1, by omega, ?_⟩, hz⟩
          have hC_mod : (i + 1 + 1) % C.length = i + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hC_mod]
          have h1 : C[i + 1]'(by omega) = (C'[i]'hi).val := by
            rw [hC'_get i hi]; simp [hC_eq]
          have h2 : C[i + 2]'(by omega) = (C'[i + 1]'hi1).val := by
            rw [hC'_get (i + 1) hi1]; simp [hC_eq]
          rw [h1, h2]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
      · rw [hγ'_new_range hab hG] at hz
        rcases (_root_.Path.trans_range (γ huv) (γ hvx) ▸ hz) with hz1 | hz2
        · refine ⟨u, v, huv, ⟨C.length - 1, by omega, ?_⟩, hz1⟩
          have hmod : (C.length - 1 + 1) % C.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [hmod, hC0, hClast]
        · refine ⟨v, x, hvx, ⟨0, by omega, ?_⟩, hz2⟩
          have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          simp only [hC_eq, List.getElem_cons_zero, List.getElem_cons_succ]
    · rintro ⟨a, b, hab, ⟨i, hi, heq⟩, hz⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod] at heq
        simp only [hC_eq, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hzvx : z ∈ range (γ hvx) := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · rwa [h.drawing.range_symm] at hz
        have hux_adj : G'.Adj u' x' :=
          addEdge_adj_self_pair (fun hEq ↦ hux_ne (congrArg Subtype.val hEq))
        refine ⟨u', x', hux_adj, hux_mem_C', ?_⟩
        rw [hγ'_new_range hux_adj hnadj, _root_.Path.trans_range]
        exact Or.inr hzvx
      · by_cases hilast : i = C.length - 1
        · subst hilast
          have hmod : (C.length - 1 + 1) % C.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [hmod, hC0, hClast] at heq
          have hzuv : z ∈ range (γ huv) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz
            · rwa [h.drawing.range_symm] at hz
          have hux_adj : G'.Adj u' x' :=
            addEdge_adj_self_pair (fun hEq ↦ hux_ne (congrArg Subtype.val hEq))
          refine ⟨u', x', hux_adj, hux_mem_C', ?_⟩
          rw [hγ'_new_range hux_adj hnadj, _root_.Path.trans_range]
          exact Or.inl hzuv
        · have hj : i - 1 < C'.length := by omega
          have hj1 : i - 1 + 1 < C'.length := by omega
          have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmodC] at heq
          have hci : C[i]'hi = (C'[i - 1]'hj).val := by
            rw [hC'_get (i - 1) hj]
            cases i with
            | zero => exact (hi0 rfl).elim
            | succ k => simp only [hC_eq, Nat.add_sub_cancel, List.getElem_cons_succ]
          have hci1 : C[i + 1]'(by omega) = (C'[i - 1 + 1]'hj1).val := by
            rw [hC'_get (i - 1 + 1) hj1]
            cases i with
            | zero => exact (hi0 rfl).elim
            | succ k => simp only [hC_eq, Nat.add_sub_cancel, List.getElem_cons_succ]
          rw [hci, hci1] at heq
          let p1 : V' := C'[i - 1]'hj
          let p2 : V' := C'[i - 1 + 1]'hj1
          have hp_adj : G.Adj p1.val p2.val := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
          have hp_adj' : G'.Adj p1 p2 := le_addEdge _ _ _ hp_adj
          refine ⟨p1, p2, hp_adj', ⟨i - 1, hj, ?_⟩, ?_⟩
          · have hmod' : (i - 1 + 1) % C'.length = i - 1 + 1 := Nat.mod_eq_of_lt hj1
            simp only [hmod']
            rfl
          · rw [hγ'_old hp_adj' hp_adj]
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz
            · rwa [h.drawing.range_symm] at hz
  refine ⟨hu_ne, hx_ne, C', γ', ⟨hdraw', hC'_cyc, fun w ↦ ?_, fun a b hab ↦ ?_⟩,
    hC'_map, hux_mem_C'⟩
  · rw [hcurve_eq]; exact h.vertex_mem_filledHull w.val
  · rw [hcurve_eq]
    by_cases hG : G.Adj a.val b.val
    · rw [hγ'_old hab hG]; exact h.edge_subset_filledHull hG
    · rw [hγ'_new_range hab hG, _root_.Path.trans_range]
      exact union_subset (h.edge_subset_filledHull huv) (h.edge_subset_filledHull hvx)

end DegTwoReduce

/-! ### 4. Two-cut split (`twoCutSplit_outerCycle`) -/

section TwoCutSplit

variable {V : Type*}

private lemma path_cons_nil_of_mem_edges {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) (hab_mem : s(a, b) ∈ p.edges) :
    p.support.length = 2 ∧ ∀ e ∈ p.edges, e = s(a, b) := by
  cases p with
  | nil => simp at hab_mem
  | @cons _ c _ hac q =>
    have hnodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    obtain ⟨ha_not, hq_nodup⟩ := hnodup
    rw [Walk.edges_cons, List.mem_cons] at hab_mem
    have hcb : c = b := by
      rcases hab_mem with heq | hmem
      · rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2.symm
        · exact (hac.ne h1).elim
      · exact (ha_not (q.fst_mem_support_of_mem_edges hmem)).elim
    subst hcb
    cases q with
    | nil =>
      refine ⟨by simp, fun e he ↦ ?_⟩
      simpa using he
    | cons _ q' =>
      simp only [Walk.support_cons, List.nodup_cons] at hq_nodup
      exact (hq_nodup.1 q'.end_mem_support).elim

private lemma isSimpleCycle_of_path_addEdge {G : SimpleGraph V} {L : Set V}
    {a b : V} (haL : a ∈ L) (hbL : b ∈ L) (hab : a ≠ b)
    {pL : G.Walk a b} (hpL : pL.IsPath) (hpL_sub : ∀ x ∈ pL.support, x ∈ L)
    (hpL_len : 3 ≤ pL.support.length) :
    ∃ C_L : List L,
      C_L.map Subtype.val = pL.support ∧
      IsSimpleCycle (addEdge (G.induce L) ⟨a, haL⟩ ⟨b, hbL⟩) C_L ∧
      s((⟨a, haL⟩ : L), ⟨b, hbL⟩) ∈ cycleEdgeSet C_L ∧
      (∀ e : Sym2 V, (∃ x y : L, s(x, y) ∈ cycleEdgeSet C_L ∧ e = s(x.val, y.val)) ↔
        e ∈ pL.edges ∨ e = s(a, b)) := by
  let a' : L := ⟨a, haL⟩
  let b' : L := ⟨b, hbL⟩
  let G_L : SimpleGraph L := addEdge (G.induce L) a' b'
  let C_L : List L := pL.support.attach.map fun ⟨x, hx⟩ ↦ ⟨x, hpL_sub x hx⟩
  have hmap : C_L.map Subtype.val = pL.support := by
    simp [C_L]
  have hlen : C_L.length = pL.support.length := by
    have := congrArg List.length hmap; simpa using this
  have hget : ∀ (i : ℕ) (hi : i < C_L.length),
      (C_L[i]'hi).val = pL.support[i]'(hlen ▸ hi) := fun i hi ↦ by
    have h1 := congrArg (fun M ↦ M[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlen ▸ hi), Option.map_some, Option.some.injEq] at h1
    exact h1
  have h0 : C_L[0]'(by omega) = a' := Subtype.ext (by
    rw [hget 0 (by omega), ← List.head_eq_getElem_zero (Walk.support_ne_nil pL),
      Walk.head_support])
  have hlast : C_L[C_L.length - 1]'(by omega) = b' := Subtype.ext (by
    rw [hget (C_L.length - 1) (by omega)]
    have hne : pL.support ≠ [] := Walk.support_ne_nil pL
    have : pL.support[C_L.length - 1]'(by omega) = pL.support.getLast hne := by
      simp only [hlen, List.getLast_eq_getElem hne]
    rw [this, Walk.getLast_support])
  have hch : IsAdjChain G pL.support := isAdjChain_support pL
  have hcyc : IsSimpleCycle G_L C_L := by
    refine ⟨List.Nodup.of_map Subtype.val (hmap ▸ hpL.support_nodup), by omega, ?_⟩
    intro i hi
    by_cases hlast_i : i = C_L.length - 1
    · subst hlast_i
      have hmod : (C_L.length - 1 + 1) % C_L.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod, hlast, h0]
      exact (addEdge_adj_self_pair (fun hEq ↦ hab (congrArg Subtype.val hEq))).symm
    · have hi1 : i + 1 < C_L.length := by omega
      have hmod : (i + 1) % C_L.length = i + 1 := Nat.mod_eq_of_lt hi1
      simp only [hmod]
      apply le_addEdge
      change G.Adj (C_L[i]'hi).val (C_L[i + 1]'hi1).val
      rw [hget i hi, hget (i + 1) hi1]
      exact hch i (by omega)
  have hab_mem : s(a', b') ∈ cycleEdgeSet C_L := by
    refine ⟨C_L.length - 1, by omega, ?_⟩
    have hmod : (C_L.length - 1 + 1) % C_L.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod, hlast, h0, Sym2.eq_swap]
  have hedges : ∀ e : Sym2 V,
      (∃ x y : L, s(x, y) ∈ cycleEdgeSet C_L ∧ e = s(x.val, y.val)) ↔
        e ∈ pL.edges ∨ e = s(a, b) := fun e ↦ by
    constructor
    · rintro ⟨x, y, ⟨i, hi, heq⟩, rfl⟩
      by_cases hlast_i : i = C_L.length - 1
      · subst hlast_i
        have hmod : (C_L.length - 1 + 1) % C_L.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod, hlast, h0] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr Sym2.eq_swap
        · exact Or.inr rfl
      · have hi1 : i + 1 < C_L.length := by omega
        have hmod : (i + 1) % C_L.length = i + 1 := Nat.mod_eq_of_lt hi1
        simp only [hmod] at heq
        have he_eq : s(x.val, y.val) =
            s(pL.support[i]'(hlen ▸ hi), pL.support[i + 1]'(by omega)) := by
          rw [← hget i hi, ← hget (i + 1) hi1]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        rw [he_eq]
        left
        rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem]
        have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
            pL.support.length - 1 := by simp
        refine ⟨i, by omega, ?_⟩
        simp only [List.getElem_zipWith, List.getElem_tail]
    · rintro (he | rfl)
      · rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem] at he
        obtain ⟨i, hi_zip, hi_eq⟩ := he
        have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
            pL.support.length - 1 := by simp
        have hi : i < C_L.length := by omega
        have hi1 : i + 1 < C_L.length := by omega
        simp only [List.getElem_zipWith, List.getElem_tail] at hi_eq
        refine ⟨C_L[i]'hi, C_L[i + 1]'hi1, ⟨i, hi, ?_⟩, ?_⟩
        · have hmod : (i + 1) % C_L.length = i + 1 := Nat.mod_eq_of_lt hi1
          simp only [hmod]
        · rw [hget i hi, hget (i + 1) hi1, hi_eq]
      · exact ⟨a', b', hab_mem, rfl⟩
  exact ⟨C_L, hmap, hcyc, hab_mem, hedges⟩

/-- **Two-cut split outer-cycle preservation**: given an outer-cycle drawing `(G, ν, γ, C)` and a
pair `a, b ∈ C` splitting `C` into two simple paths `pL, pR : G.Walk a b` such that `L ⊆ V`
contains `pL.support`, meets `pR.support` only in `{a, b}`, and every vertex of `L \ {a, b}`
reaches an internal vertex of `pL` inside `L \ {a, b}`, the split graph
`addEdge (G.induce L) ⟨a, haL⟩ ⟨b, hbL⟩` admits an outer-cycle drawing with outer cycle
`pL.support` closed by the edge `s(a, b)`. -/
theorem twoCutSplit_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {a b : V} (hab : a ≠ b)
    {L : Set V} (haL : a ∈ L) (hbL : b ∈ L)
    {pL pR : G.Walk a b} (hpL : pL.IsPath) (hpR : pR.IsPath)
    (hinter : ∀ x, x ∈ pL.support → x ∈ pR.support → x = a ∨ x = b)
    (hC_edges : ∀ e : Sym2 V, e ∈ cycleEdgeSet C ↔ e ∈ pL.edges ∨ e ∈ pR.edges)
    (hpL_sub : ∀ x ∈ pL.support, x ∈ L)
    (hpR_inter : ∀ x ∈ pR.support, x ∈ L → x = a ∨ x = b)
    (hpL_len : 3 ≤ pL.support.length)
    (hreach : ∀ x ∈ L, x ≠ a → x ≠ b →
      ∃ w ∈ pL.support, w ≠ a ∧ w ≠ b ∧
        ∃ q : G.Walk x w, ∀ z ∈ q.support, z ∈ L ∧ z ≠ a ∧ z ≠ b) :
    ∃ (C_L : List L)
      (γL : ∀ ⦃u v : L⦄,
        (addEdge (G.induce L) ⟨a, haL⟩ ⟨b, hbL⟩).Adj u v → _root_.Path (ν u.val) (ν v.val)),
      IsOuterCycleDrawing (addEdge (G.induce L) ⟨a, haL⟩ ⟨b, hbL⟩)
        (ν ∘ Subtype.val) γL C_L ∧
      C_L.map Subtype.val = pL.support ∧
      s((⟨a, haL⟩ : L), ⟨b, hbL⟩) ∈ cycleEdgeSet C_L := by
  classical
  let a' : L := ⟨a, haL⟩
  let b' : L := ⟨b, hbL⟩
  let G_L : SimpleGraph L := addEdge (G.induce L) a' b'
  obtain ⟨C_L, hCL_map, hCL_cyc, hab_mem, hCL_edges⟩ :=
    isSimpleCycle_of_path_addEdge haL hbL hab hpL hpL_sub hpL_len
  have hC_curve : cycleCurve ν γ C = range (walkPath γ pL) ∪ range (walkPath γ pR) :=
    cycleCurve_eq_range_union h.drawing hab hC_edges
  by_cases hadj : G.Adj a b
  · -- Case 1: `G.Adj a b`, so `G_L = G.induce L` and no new edge arc is needed.
    have hG_L_eq : G_L = G.induce L := addEdge_eq_self_of_adj hadj
    have hG_L_adj : ∀ ⦃u v : L⦄, G_L.Adj u v → G.Adj u.val v.val := fun _ _ huv ↦
      (hG_L_eq ▸ huv : (G.induce L).Adj _ _)
    let γL : ∀ ⦃u v : L⦄, G_L.Adj u v → _root_.Path (ν u.val) (ν v.val) :=
      fun _ _ huv ↦ γ (hG_L_adj huv)
    have hdrawL : G_L.IsPlanarDrawing (ν ∘ Subtype.val) γL := by
      let f : Copy G_L G :=
        ⟨⟨Subtype.val, fun huv ↦ hG_L_adj huv⟩, Subtype.val_injective⟩
      exact h.drawing.comap_copy f
    have hCL_G : IsSimpleCycle G pL.support :=
      hCL_map ▸ isSimpleCycle_map_val_of_induce (hG_L_eq ▸ hCL_cyc)
    have hCL_curve : cycleCurve (ν ∘ Subtype.val) γL C_L = cycleCurve ν γ pL.support := by
      ext z
      simp only [mem_cycleCurve_iff]
      constructor
      · rintro ⟨u, v, huv, he, hz⟩
        exact ⟨u.val, v.val, hG_L_adj huv, hCL_map ▸ cycleEdgeSet_map_val_iff.mpr he, hz⟩
      · rintro ⟨u, v, huv, he, hz⟩
        obtain ⟨i, hi, heq⟩ := he
        have hi' : i < C_L.length := by
          have := congrArg List.length hCL_map; simp only [List.length_map] at this; omega
        let x : L := C_L[i]'hi'
        let y : L := C_L[(i + 1) % C_L.length]'(Nat.mod_lt _ (by omega))
        have hxy_eq : s(u, v) = s(x.val, y.val) := by
          simpa only [← hCL_map, List.length_map, List.getElem_map] using heq
        have hGxy : G.Adj x.val y.val := by
          rcases Sym2.eq_iff.mp hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        have hxy_adj : G_L.Adj x y := le_addEdge _ _ _ hGxy
        refine ⟨x, y, hxy_adj, ⟨i, hi', rfl⟩, ?_⟩
        rcases Sym2.eq_iff.mp hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rwa [h.drawing.range_symm] at hz
    by_cases heC : s(a, b) ∈ cycleEdgeSet C
    · -- Subcase 1a: `s(a, b)` is already on `C`, so `pR` is the single edge `ab` and `C_L = C`.
      have hpL_not_ab : s(a, b) ∉ pL.edges := fun hm ↦ by
        have := (path_cons_nil_of_mem_edges hpL hm).1; omega
      have hpR_ab : s(a, b) ∈ pR.edges := ((hC_edges _).mp heC).resolve_left hpL_not_ab
      have hpR_all_eq := (path_cons_nil_of_mem_edges hpR hpR_ab).2
      have hcurve_eq : cycleCurve ν γ pL.support = cycleCurve ν γ C := by
        ext z
        simp only [mem_cycleCurve_iff]
        constructor
        · rintro ⟨u, v, huv, he, hz⟩
          have he' : s(u, v) ∈ pL.edges ∨ s(u, v) = s(a, b) := by
            obtain ⟨i, hi, heq⟩ := he
            have hi' : i < C_L.length := by
              have := congrArg List.length hCL_map; simp only [List.length_map] at this; omega
            refine (hCL_edges s(u, v)).mp ⟨C_L[i]'hi',
              C_L[(i + 1) % C_L.length]'(Nat.mod_lt _ (by omega)), ⟨i, hi', rfl⟩, ?_⟩
            simpa only [← hCL_map, List.length_map, List.getElem_map] using heq
          rcases he' with hpl | heq
          · exact ⟨u, v, huv, (hC_edges _).mpr (Or.inl hpl), hz⟩
          · exact ⟨u, v, huv, heq ▸ heC, hz⟩
        · rintro ⟨u, v, huv, he, hz⟩
          have hmem_pL : s(u, v) ∈ cycleEdgeSet pL.support := by
            rcases (hC_edges _).mp he with hpl | hpr
            · obtain ⟨x, y, hxy, heq⟩ := (hCL_edges s(u, v)).mpr (Or.inl hpl)
              rw [heq, ← hCL_map]; exact cycleEdgeSet_map_val_iff.mpr hxy
            · obtain ⟨x, y, hxy, heq⟩ :=
                (hCL_edges s(u, v)).mpr (Or.inr (hpR_all_eq _ hpr))
              rw [heq, ← hCL_map]; exact cycleEdgeSet_map_val_iff.mpr hxy
          exact ⟨u, v, huv, hmem_pL, hz⟩
      refine ⟨C_L, γL, ⟨hdrawL, hCL_cyc, fun x ↦ ?_, fun u v huv ↦ ?_⟩,
        hCL_map, hab_mem⟩
      · rw [hCL_curve, hcurve_eq]; exact h.vertex_mem_filledHull x.val
      · rw [hCL_curve, hcurve_eq]; exact h.edge_subset_filledHull (hG_L_adj huv)
    · -- Subcase 1b: `s(a, b) ∉ cycleEdgeSet C`, so `γ hadj` is a crosscut of `C`.
      have hpR_len : 3 ≤ pR.support.length := by
        by_contra hlt
        push Not at hlt
        have hpR_ge2 : 2 ≤ pR.support.length := by
          cases pR with
          | nil => exact (hab rfl).elim
          | cons _ q =>
            simp only [Walk.support_cons, List.length_cons]
            have := List.length_pos_of_ne_nil q.support_ne_nil; omega
        have hpR_eq2 : pR.support.length = 2 := by omega
        cases pR with
        | nil => exact (hab rfl).elim
        | cons hadj' q =>
          cases q with
          | nil => exact heC ((hC_edges _).mpr (Or.inr (by simp)))
          | cons _ q' =>
            simp only [Walk.support_cons, List.length_cons] at hpR_eq2
            have := List.length_pos_of_ne_nil q'.support_ne_nil; omega
      have hCR_G : IsSimpleCycle G pR.support := by
        obtain ⟨C_R, hCR_map, hCR_cyc, -, -⟩ :=
          isSimpleCycle_of_path_addEdge (L := univ) trivial trivial hab hpR
            (fun _ _ ↦ trivial) hpR_len
        have hGR : addEdge (G.induce (univ : Set V)) ⟨a, trivial⟩ ⟨b, trivial⟩ =
            G.induce univ := addEdge_eq_self_of_adj hadj
        exact hCR_map ▸ isSimpleCycle_map_val_of_induce (hGR ▸ hCR_cyc)
      have hwp_ab_range : range (walkPath γ (Walk.cons hadj Walk.nil)) = range (γ hadj) := by
        ext z
        rw [mem_range_walkPath_iff_edges h.drawing]
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
        constructor
        · rintro (rfl | ⟨u, v, huv, heq, hz⟩)
          · exact (γ hadj).source_mem_range
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz
            · rwa [h.drawing.range_symm] at hz
        · intro hz; exact Or.inr ⟨a, b, hadj, rfl, hz⟩
      have htriad : IsThetaTriad (walkPath γ pL) (γ hadj) (walkPath γ pR) := by
        have hpL_not_ab : s(a, b) ∉ pL.edges := fun hm ↦ heC ((hC_edges _).mpr (Or.inl hm))
        have hpR_not_ab : s(a, b) ∉ pR.edges := fun hm ↦ heC ((hC_edges _).mpr (Or.inr hm))
        have hab_path : (Walk.cons hadj Walk.nil).IsPath := by simp [Walk.isPath_def, hab]
        have htri := IsPlanarDrawing.isThetaTriad_of_paths h.drawing hab hpL hab_path hpR
          (fun x _ hxM ↦ by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hxM; exact hxM)
          (fun x hxM _ ↦ by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hxM; exact hxM)
          hinter
          (fun e he1 he2 ↦ by
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he2
            exact hpL_not_ab (he2 ▸ he1))
          (fun e he1 he2 ↦ by
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he1
            exact hpR_not_ab (he1 ▸ he2))
          (fun e he1 he2 ↦ by
            refine Sym2.ind (fun u v he1 he2 ↦ ?_) e he1 he2
            have hu1 := pL.fst_mem_support_of_mem_edges he1
            have hv1 := pL.snd_mem_support_of_mem_edges he1
            have hu2 := pR.fst_mem_support_of_mem_edges he2
            have hv2 := pR.snd_mem_support_of_mem_edges he2
            have hne_uv : u ≠ v := (pL.adj_of_mem_edges he1).ne
            rcases hinter u hu1 hu2 with rfl | rfl <;>
              rcases hinter v hv1 hv2 with rfl | rfl
            · exact hne_uv rfl
            · exact hpL_not_ab he1
            · exact hpL_not_ab (Sym2.eq_swap ▸ he1)
            · exact hne_uv rfl)
        rw [isThetaTriad_iff] at htri ⊢
        rcases htri with ⟨hi1, -, hi3, h12, h23, h13⟩
        exact ⟨hi1, h.drawing.injective_arc hadj, hi3,
          hwp_ab_range ▸ h12, hwp_ab_range ▸ h23, h13⟩
      have hcross : γ hadj '' Ioo (0 : I) 1 ⊆
          jordanInside (range (walkPath γ pL) ∪ range (walkPath γ pR)) := by
        rw [← hC_curve]
        exact h.edge_image_Ioo_subset_jordanInside hadj heC
      have hCL_eq_union : cycleCurve ν γ pL.support =
          range (walkPath γ pL) ∪ range (γ hadj) := by
        have h1 : ∀ e : Sym2 V, e ∈ cycleEdgeSet pL.support ↔
            e ∈ pL.edges ∨ e ∈ (Walk.cons hadj Walk.nil).edges := fun e ↦ by
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
          rw [← hCL_edges e]
          constructor
          · rintro ⟨i, hi, heq⟩
            have hi' : i < C_L.length := by
              have := congrArg List.length hCL_map; simp only [List.length_map] at this; omega
            refine ⟨C_L[i]'hi', C_L[(i + 1) % C_L.length]'(Nat.mod_lt _ (by omega)),
              ⟨i, hi', rfl⟩, ?_⟩
            simpa only [← hCL_map, List.length_map, List.getElem_map] using heq
          · rintro ⟨x, y, hxy, rfl⟩
            rw [← hCL_map]; exact cycleEdgeSet_map_val_iff.mpr hxy
        rw [cycleCurve_eq_range_union h.drawing hab h1, hwp_ab_range]
      have hCR_eq_union : cycleCurve ν γ pR.support =
          range (γ hadj) ∪ range (walkPath γ pR) := by
        obtain ⟨C_R, hCR_map, -, -, hCR_edges⟩ :=
          isSimpleCycle_of_path_addEdge (L := univ) trivial trivial hab hpR
            (fun _ _ ↦ trivial) hpR_len
        have h1 : ∀ e : Sym2 V, e ∈ cycleEdgeSet pR.support ↔
            e ∈ (Walk.cons hadj Walk.nil).edges ∨ e ∈ pR.edges := fun e ↦ by
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
          rw [or_comm, ← hCR_edges e]
          constructor
          · rintro ⟨i, hi, heq⟩
            have hi' : i < C_R.length := by
              have := congrArg List.length hCR_map; simp only [List.length_map] at this; omega
            refine ⟨C_R[i]'hi', C_R[(i + 1) % C_R.length]'(Nat.mod_lt _ (by omega)),
              ⟨i, hi', rfl⟩, ?_⟩
            simpa only [← hCR_map, List.length_map, List.getElem_map] using heq
          · rintro ⟨x, y, hxy, rfl⟩
            rw [← hCR_map]; exact cycleEdgeSet_map_val_iff.mpr hxy
        rw [cycleCurve_eq_range_union h.drawing hab h1, hwp_ab_range]
      have hfh_union : filledHull (cycleCurve ν γ C) =
          filledHull (cycleCurve ν γ pL.support) ∪
            filledHull (cycleCurve ν γ pR.support) := by
        rw [hC_curve, hCL_eq_union, hCR_eq_union, union_comm (range (γ hadj))]
        rw [jordanInside_def] at hcross
        exact htriad.filledHull_eq_union_of_crosscut hcross
      have hL_out_CR : ∀ x ∈ L, x ≠ a → x ≠ b →
          ν x ∈ jordanOutside (cycleCurve ν γ pR.support) := fun x hxL hxa hxb ↦ by
        obtain ⟨w, hwL, hwa, hwb, q, hq⟩ := hreach x hxL hxa hxb
        have hwC : w ∈ C := by
          have hw_not_nil : ¬ pL.Nil := by
            cases pL with
            | nil => exact (hab rfl).elim
            | cons _ _ => intro hnil; cases hnil
          obtain ⟨e, he, hwe⟩ :=
            (Walk.mem_support_iff_exists_mem_edges_of_not_nil hw_not_nil).mp hwL
          refine Sym2.ind (fun u v he hwe ↦ ?_) e he hwe
          have hmem := mem_of_mem_cycleEdgeSet ((hC_edges s(u, v)).mpr (Or.inl he))
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact hmem.1
          · exact hmem.2
        have hw_not_CR : w ∉ pR.support := fun hwR ↦ (hinter w hwL hwR).elim hwa hwb
        have hw_out : ν w ∈ jordanOutside (cycleCurve ν γ pR.support) :=
          h.mem_jordanOutside_of_mem_parentCycle_of_notMem hCR_G hwC hw_not_CR
        have hq_avoid : ∀ z ∈ q.reverse.support, z ∉ pR.support := fun z hz hzR ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hz
          obtain ⟨hzL, hza, hzb⟩ := hq z hz
          exact (hpR_inter z hzR hzL).elim hza hzb
        exact IsPlanarDrawing.mem_jordanOutside_of_walk_avoiding h.drawing hCR_G
          q.reverse hw_out hq_avoid
      have hv_fh : ∀ x : L, ν x.val ∈ filledHull (cycleCurve ν γ pL.support) := fun x ↦ by
        by_cases hxa : x.val = a
        · rw [hxa]; exact subset_filledHull (hCL_G.vertex_mem_cycleCurve pL.start_mem_support)
        · by_cases hxb : x.val = b
          · rw [hxb]; exact subset_filledHull (hCL_G.vertex_mem_cycleCurve pL.end_mem_support)
          · have hmem : ν x.val ∈ filledHull (cycleCurve ν γ pL.support) ∪
                filledHull (cycleCurve ν γ pR.support) :=
              hfh_union ▸ h.vertex_mem_filledHull x.val
            exact hmem.resolve_right (mem_jordanOutside_iff.mp (hL_out_CR x.val x.property hxa hxb))
      refine ⟨C_L, γL, ⟨hdrawL, hCL_cyc, fun x ↦ hCL_curve ▸ hv_fh x,
        fun u v huv ↦ ?_⟩, hCL_map, hab_mem⟩
      rw [hCL_curve]
      have hGuv : G.Adj u.val v.val := hG_L_adj huv
      by_cases heCL : s(u.val, v.val) ∈ cycleEdgeSet pL.support
      · exact (edge_range_subset_cycleCurve hGuv heCL).trans subset_filledHull
      · have hnot_ab : ¬ (u.val = a ∧ v.val = b) ∧ ¬ (u.val = b ∧ v.val = a) := by
          have hmem_ab : s(a, b) ∈ cycleEdgeSet pL.support := by
            rw [← hCL_map]; exact cycleEdgeSet_map_val_iff.mpr hab_mem
          constructor
          · rintro ⟨rfl, rfl⟩; exact heCL hmem_ab
          · rintro ⟨rfl, rfl⟩; exact heCL (Sym2.eq_swap ▸ hmem_ab)
        have h_one_int : (u.val ≠ a ∧ u.val ≠ b) ∨ (v.val ≠ a ∧ v.val ≠ b) := by
          by_contra hnot
          push Not at hnot
          have hu_ne_v : u.val ≠ v.val := hGuv.ne
          by_cases hua : u.val = a
          · by_cases hva : v.val = a
            · exact hu_ne_v (hua.trans hva.symm)
            · exact hnot_ab.1 ⟨hua, hnot.2 hva⟩
          · have hub : u.val = b := hnot.1 hua
            by_cases hva : v.val = a
            · exact hnot_ab.2 ⟨hub, hva⟩
            · exact hu_ne_v (hub.trans (hnot.2 hva).symm)
        have hhe_not_CR : s(u.val, v.val) ∉ cycleEdgeSet pR.support := fun hmem ↦ by
          have hm := mem_of_mem_cycleEdgeSet hmem
          rcases h_one_int with ⟨hua, hub⟩ | ⟨hva, hvb⟩
          · exact (hpR_inter u.val hm.1 u.property).elim hua hub
          · exact (hpR_inter v.val hm.2 v.property).elim hva hvb
        have hJCR := IsPlanarDrawing.isJordanCurve_cycleCurve h.drawing hCR_G
        have hdisj := IsPlanarDrawing.disjoint_image_Ioo_cycleCurve h.drawing hGuv hhe_not_CR
        have hconn : IsPreconnected (γ hGuv '' Ioo (0 : I) 1) :=
          (isConnected_Ioo (by norm_num : (0 : I) < 1)).isPreconnected.image _
            (γ hGuv).continuous.continuousOn
        have hioo_out :
            γ hGuv '' Ioo (0 : I) 1 ⊆ jordanOutside (cycleCurve ν γ pR.support) := by
          rcases hJCR.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
          · exfalso
            rcases h_one_int with ⟨hua, hub⟩ | ⟨hva, hvb⟩
            · have hcl : ν u.val ∈ filledHull (cycleCurve ν γ pR.support) := by
                rw [← hJCR.closure_jordanInside]
                exact closure_mono hin
                  ((γ hGuv).closure_image_Ioo ▸ (γ hGuv).source_mem_range)
              exact mem_jordanOutside_iff.mp (hL_out_CR u.val u.property hua hub) hcl
            · have hcl : ν v.val ∈ filledHull (cycleCurve ν γ pR.support) := by
                rw [← hJCR.closure_jordanInside]
                exact closure_mono hin
                  ((γ hGuv).closure_image_Ioo ▸ (γ hGuv).target_mem_range)
              exact mem_jordanOutside_iff.mp (hL_out_CR v.val v.property hva hvb) hcl
          · exact hout
        rintro _ ⟨t, rfl⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b :=
            1) t.property with rfl | rfl | ht
        · rw [(γ hGuv).source]; exact hv_fh u
        · rw [(γ hGuv).target]; exact hv_fh v
        · have hmem : γ hGuv t ∈ filledHull (cycleCurve ν γ pL.support) ∪
              filledHull (cycleCurve ν γ pR.support) :=
            hfh_union ▸ h.edge_subset_filledHull hGuv (mem_range_self t)
          exact hmem.resolve_right (mem_jordanOutside_iff.mp (hioo_out ⟨t, ht, rfl⟩))
  · -- Case 2: `¬ G.Adj a b`, draw the virtual edge `ab` along `walkPath γ pR`.
    let α : _root_.Path (ν a) (ν b) := walkPath γ pR
    have hα_inj : Injective α := h.drawing.injective_walkPath hpR hab
    let γL : ∀ ⦃u v : L⦄, G_L.Adj u v → _root_.Path (ν u.val) (ν v.val) := fun u v huv ↦
      if hG : G.Adj u.val v.val then γ hG
      else if hu : u = a' ∧ v = b' then
        hu.1.symm ▸ hu.2.symm ▸ α
      else
        have hba : u = b' ∧ v = a' := by
          rcases addEdge_adj.mp huv with h1 | ⟨heq, -⟩
          · exact (hG h1).elim
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (hu ⟨h1, h2⟩).elim
            · exact ⟨h1, h2⟩
        hba.1.symm ▸ hba.2.symm ▸ α.symm
    have hγL_old : ∀ ⦃u v : L⦄ (huv : G_L.Adj u v) (hG : G.Adj u.val v.val),
        γL huv = γ hG := fun u v huv hG ↦ by simp only [γL, hG, ↓reduceDIte]
    have hγL_new_range : ∀ ⦃u v : L⦄ (huv : G_L.Adj u v),
        ¬ G.Adj u.val v.val → range (γL huv) = range α := fun u v huv hG ↦ by
      simp only [γL, hG, ↓reduceDIte]
      split_ifs with hu
      · rcases hu with ⟨rfl, rfl⟩; rfl
      · rcases addEdge_adj.mp huv with h1 | ⟨heq, -⟩
        · exact (hG h1).elim
        · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hu ⟨h1, h2⟩).elim
          · subst h1; subst h2; exact _root_.Path.symm_range α
    have hγL_new_ioo : ∀ ⦃u v : L⦄ (huv : G_L.Adj u v),
        ¬ G.Adj u.val v.val → γL huv '' Ioo (0 : I) 1 = α '' Ioo (0 : I) 1 := fun u v huv hG ↦ by
      simp only [γL, hG, ↓reduceDIte]
      split_ifs with hu
      · rcases hu with ⟨rfl, rfl⟩; rfl
      · rcases addEdge_adj.mp huv with h1 | ⟨heq, -⟩
        · exact (hG h1).elim
        · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hu ⟨h1, h2⟩).elim
          · subst h1; subst h2; exact image_Ioo_symm_eq hα_inj
    have hdrawL : G_L.IsPlanarDrawing (ν ∘ Subtype.val) γL := by
      rw [isPlanarDrawing_iff]
      refine ⟨h.drawing.injective_vertex.comp Subtype.val_injective, ?_, ?_, ?_, ?_⟩
      · intro u v huv
        by_cases hG : G.Adj u.val v.val
        · rw [hγL_old huv hG]; exact h.drawing.injective_arc hG
        · simp only [γL, hG, ↓reduceDIte]
          split_ifs with hu
          · rcases hu with ⟨rfl, rfl⟩; exact hα_inj
          · rcases addEdge_adj.mp huv with h1 | ⟨heq, -⟩
            · exact (hG h1).elim
            · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact (hu ⟨h1, h2⟩).elim
              · subst h1; subst h2; exact _root_.Path.injective_symm_iff.mpr hα_inj
      · intro u v huv
        by_cases hG : G.Adj u.val v.val
        · rw [hγL_old huv.symm hG.symm, hγL_old huv hG]; exact h.drawing.range_symm hG
        · rw [hγL_new_range huv.symm (fun hvu ↦ hG hvu.symm), hγL_new_range huv hG]
      · intro u v huv w
        by_cases hG : G.Adj u.val v.val
        · rw [hγL_old huv hG]; exact h.drawing.vertex_notMem_image_Ioo hG w.val
        · rw [hγL_new_ioo huv hG, h.drawing.mem_walkPath_image_Ioo_iff hpR hab]
          rintro (⟨z, hzR, hza, hzb, hEq⟩ | ⟨p, q, hpq, _, hioo⟩)
          · have hzw : w.val = z := h.drawing.injective_vertex hEq
            exact (hpR_inter z hzR (hzw ▸ w.property)).elim hza hzb
          · exact h.drawing.vertex_notMem_image_Ioo hpq w.val hioo
      · intro u v c d huv hcd hne
        by_cases hG1 : G.Adj u.val v.val
        · rw [hγL_old huv hG1]
          by_cases hG2 : G.Adj c.val d.val
          · rw [hγL_old hcd hG2]
            refine h.drawing.disjoint_image_Ioo hG1 hG2 fun heq ↦ hne ?_
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Subtype.ext h1, Subtype.ext h2]
            · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
          · rw [hγL_new_ioo hcd hG2]
            refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
            rw [h.drawing.mem_walkPath_image_Ioo_iff hpR hab] at hz2
            rcases hz2 with ⟨w, _, -, -, rfl⟩ | ⟨p, q, hpq, heR, hioo⟩
            · exact h.drawing.vertex_notMem_image_Ioo hG1 w hz1
            · have hne_uv_pq : s(u.val, v.val) ≠ s(p, q) := fun heq ↦ by
                have hp_mem : p ∈ pR.support := pR.fst_mem_support_of_mem_edges heR
                have hq_mem : q ∈ pR.support := pR.snd_mem_support_of_mem_edges heR
                have hpL' : p ∈ L := by
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact u.property
                  · exact v.property
                have hqL' : q ∈ L := by
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact v.property
                  · exact u.property
                have hne_pq : p ≠ q := hpq.ne
                rcases hpR_inter p hp_mem hpL' with rfl | rfl <;>
                  rcases hpR_inter q hq_mem hqL' with rfl | rfl
                · exact hne_pq rfl
                · exact hadj hpq
                · exact hadj hpq.symm
                · exact hne_pq rfl
              exact disjoint_left.mp (h.drawing.disjoint_image_Ioo hG1 hpq hne_uv_pq) hz1 hioo
        · rw [hγL_new_ioo huv hG1]
          by_cases hG2 : G.Adj c.val d.val
          · rw [hγL_old hcd hG2]
            refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
            rw [h.drawing.mem_walkPath_image_Ioo_iff hpR hab] at hz1
            rcases hz1 with ⟨w, _, -, -, rfl⟩ | ⟨p, q, hpq, heR, hioo⟩
            · exact h.drawing.vertex_notMem_image_Ioo hG2 w hz2
            · have hne_pq_cd : s(p, q) ≠ s(c.val, d.val) := fun heq ↦ by
                have hp_mem : p ∈ pR.support := pR.fst_mem_support_of_mem_edges heR
                have hq_mem : q ∈ pR.support := pR.snd_mem_support_of_mem_edges heR
                have hpL' : p ∈ L := by
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact c.property
                  · exact d.property
                have hqL' : q ∈ L := by
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact d.property
                  · exact c.property
                have hne_pq : p ≠ q := hpq.ne
                rcases hpR_inter p hp_mem hpL' with rfl | rfl <;>
                  rcases hpR_inter q hq_mem hqL' with rfl | rfl
                · exact hne_pq rfl
                · exact hadj hpq
                · exact hadj hpq.symm
                · exact hne_pq rfl
              exact disjoint_left.mp (h.drawing.disjoint_image_Ioo hpq hG2 hne_pq_cd) hioo hz2
          · exfalso
            rcases addEdge_adj.mp huv with h1 | ⟨heq1, -⟩
            · exact hG1 h1
            · rcases addEdge_adj.mp hcd with h2 | ⟨heq2, -⟩
              · exact hG2 h2
              · exact hne (heq1.trans heq2.symm)
    have hcurve_eq : cycleCurve (ν ∘ Subtype.val) γL C_L = cycleCurve ν γ C := by
      rw [hC_curve]
      ext z
      simp only [mem_cycleCurve_iff, mem_union]
      constructor
      · rintro ⟨u, v, huv, he, hz⟩
        by_cases hG : G.Adj u.val v.val
        · rw [hγL_old huv hG] at hz
          have hmem : s(u.val, v.val) ∈ pL.edges ∨ s(u.val, v.val) = s(a, b) :=
            (hCL_edges _).mp ⟨u, v, he, rfl⟩
          rcases hmem with hpl | heq
          · exact Or.inl ((mem_range_walkPath_iff_edges h.drawing pL).mpr
              (Or.inr ⟨u.val, v.val, hG, hpl, hz⟩))
          · exfalso
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj hG
            · exact hadj hG.symm
        · rw [hγL_new_range huv hG] at hz
          exact Or.inr hz
      · rintro (hzL | hzR)
        · rw [mem_range_walkPath_iff_edges h.drawing pL] at hzL
          rcases hzL with rfl | ⟨u, v, huv, heL, hz⟩
          · have hab_adj : G_L.Adj a' b' :=
              addEdge_adj_self_pair (fun hEq ↦ hab (congrArg Subtype.val hEq))
            refine ⟨a', b', hab_adj, hab_mem, ?_⟩
            rw [hγL_new_range hab_adj hadj]
            exact α.source_mem_range
          · obtain ⟨x, y, hxy, heq⟩ := (hCL_edges s(u, v)).mpr (Or.inl heL)
            have hGxy : G.Adj x.val y.val := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv
              · exact huv.symm
            have hG_Lxy : G_L.Adj x y := le_addEdge _ _ _ hGxy
            refine ⟨x, y, hG_Lxy, hxy, ?_⟩
            rw [hγL_old hG_Lxy hGxy]
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz
            · rwa [h.drawing.range_symm] at hz
        · have hab_adj : G_L.Adj a' b' :=
            addEdge_adj_self_pair (fun hEq ↦ hab (congrArg Subtype.val hEq))
          refine ⟨a', b', hab_adj, hab_mem, ?_⟩
          rw [hγL_new_range hab_adj hadj]
          exact hzR
    refine ⟨C_L, γL, ⟨hdrawL, hCL_cyc, fun x ↦ ?_, fun u v huv ↦ ?_⟩, hCL_map, hab_mem⟩
    · rw [hcurve_eq]; exact h.vertex_mem_filledHull x.val
    · rw [hcurve_eq]
      by_cases hG : G.Adj u.val v.val
      · rw [hγL_old huv hG]; exact h.edge_subset_filledHull hG
      · rw [hγL_new_range huv hG]; exact h.walkPath_range_subset_filledHull pR

end TwoCutSplit

end ChenYuPlanar
