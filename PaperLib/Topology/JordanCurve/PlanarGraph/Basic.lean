module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Path

import PaperLib.Topology.Path.Arc

/-!
# Topological Planar Graph Drawings and Permanence

This module introduces topological planar drawings of undirected simple graphs in `ℂ` via arbitrary
continuous injective edge arcs (requiring neither straight-line segments nor piecewise linearity),
develops pairwise arc-intersection and walk-concatenation infrastructure, and establishes permanence
of topological planarity under ambient planar homeomorphisms, subgraphs, graph isomorphisms, and
topological minors.

## Main declarations

- `SimpleGraph.IsPlanarDrawing`, `SimpleGraph.isPlanarDrawing_def`,
  `SimpleGraph.isPlanarDrawing_iff`, `SimpleGraph.IsPlanarDrawing.injective_vertex`,
  `SimpleGraph.IsPlanarDrawing.injective_arc`, `SimpleGraph.IsPlanarDrawing.range_symm`,
  `SimpleGraph.IsPlanarDrawing.image_Ioo_symm`,
  `SimpleGraph.IsPlanarDrawing.vertex_notMem_image_Ioo`,
  `SimpleGraph.IsPlanarDrawing.disjoint_image_Ioo`: topological planar drawings `(ν, γ)` of `G` in
  `ℂ` and their defining field accessors.
- `SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.isTopologicallyPlanar_def`,
  `SimpleGraph.isTopologicallyPlanar_iff`, `SimpleGraph.IsPlanarDrawing.isTopologicallyPlanar`:
  existence of a topological planar drawing in `ℂ`.
- `SimpleGraph.IsPlanarDrawing.vertex_notMem_range`,
  `SimpleGraph.IsPlanarDrawing.endpoints_of_mem_inter_range`,
  `SimpleGraph.IsPlanarDrawing.disjoint_image_Ioo_range_of_ne`,
  `SimpleGraph.IsPlanarDrawing.disjoint_range_of_disjoint_pair`,
  `SimpleGraph.IsPlanarDrawing.range_inter_eq_singleton`,
  `SimpleGraph.IsPlanarDrawing.injective_trans_of_ne`,
  `SimpleGraph.IsPlanarDrawing.image_Ioo_trans_of_ne`,
  `SimpleGraph.IsPlanarDrawing.range_trans_inter_eq_pair`: pairwise and two-edge arc-intersection
  lemmas and two-edge arc concatenation.
- `SimpleGraph.walkPath`, `SimpleGraph.walkPath_def`, `SimpleGraph.walkPath_nil`,
  `SimpleGraph.walkPath_cons_nil`, `SimpleGraph.walkPath_cons_cons`,
  `SimpleGraph.IsPlanarDrawing.injective_walkPath`,
  `SimpleGraph.IsPlanarDrawing.mem_walkPath_image_Ioo_iff`: concatenation of edge arcs along simple
  graph walks into injective paths in `ℂ` with explicit open-interior decomposition.
- `SimpleGraph.IsPlanarDrawing.map_homeomorph`, `SimpleGraph.IsPlanarDrawing.mono`,
  `SimpleGraph.IsPlanarDrawing.comap_copy`, `SimpleGraph.IsPlanarDrawing.of_unsymmetrized`,
  `SimpleGraph.IsTopologicallyPlanar.mono`, `SimpleGraph.Copy.isTopologicallyPlanar`,
  `SimpleGraph.IsContained.isTopologicallyPlanar`, `SimpleGraph.IsTopologicallyPlanar.induce`,
  `SimpleGraph.Iso.isTopologicallyPlanar_iff`,
  `SimpleGraph.IsTopologicalMinorModel.isTopologicallyPlanar`,
  `SimpleGraph.IsTopologicalMinor.isTopologicallyPlanar`: permanence under planar homeomorphisms,
  subgraphs, graph isomorphisms, and topological minors.

## References

* Guofei Zhou, *Some New Methods for Constructing 4-critical Planar Graphs*, arXiv:1508.07526
  (2015) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Complex Function Set

/-! ### 1. Topological planar drawings, pairwise arc intersections, and walk concatenation -/

section DefsAndArcs

variable {V : Type*}

/-- A **topological planar drawing** of an undirected simple graph `G` on `V` in `ℂ` consists of an
injective vertex placement `ν : V → ℂ` together with continuous paths `γ h : Path (ν u) (ν v)` for
every oriented adjacency `h : G.Adj u v` such that each `γ h` is injective on `unitInterval` and
reversal-symmetric in trace, no placed vertex lies in any open edge interior `γ h '' Set.Ioo 0 1`,
and distinct unoriented edges `s(u, v) ≠ s(u', v')` have disjoint open interiors. -/
def IsPlanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1)

/-- Explicit unfolding of `SimpleGraph.IsPlanarDrawing`. -/
theorem isPlanarDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.IsPlanarDrawing ν γ ↔
      Injective ν ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
        ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
          s(u, v) ≠ s(u', v') →
            Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1) :=
  Iff.rfl

/-- Point-free characterization of `SimpleGraph.IsPlanarDrawing`. -/
@[simp, grind =]
theorem isPlanarDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsPlanarDrawing ν γ ↔
      Injective ν ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
        ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
          s(u, v) ≠ s(u', v') →
            Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1) :=
  Iff.rfl

/-- Vertex placement injectivity in a planar drawing. -/
theorem IsPlanarDrawing.injective_vertex {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    Injective ν := hD.1

/-- Edge-arc injectivity in a planar drawing. -/
theorem IsPlanarDrawing.injective_arc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) : Injective (γ h) := hD.2.1 h

/-- Reversal symmetry of closed edge-arc traces in a planar drawing. -/
theorem IsPlanarDrawing.range_symm {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) : range (γ h.symm) = range (γ h) := hD.2.2.1 h

/-- Reversal symmetry of open edge-arc interiors in a planar drawing. -/
theorem IsPlanarDrawing.image_Ioo_symm {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) :
    γ h.symm '' Ioo (0 : unitInterval) 1 = γ h '' Ioo (0 : unitInterval) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h.symm),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h), hD.range_symm h,
    pair_comm]

/-- No placed vertex belongs to any open edge interior in a planar drawing. -/
theorem IsPlanarDrawing.vertex_notMem_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) (w : V) : ν w ∉ γ h '' Ioo (0 : unitInterval) 1 := hD.2.2.2.1 h w

/-- Distinct unoriented edges in a planar drawing have disjoint open interiors. -/
theorem IsPlanarDrawing.disjoint_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
    Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1) :=
  hD.2.2.2.2 h h' hne

/-- A simple graph `G` is **topologically planar** when it admits a topological planar drawing in
`ℂ`. -/
def IsTopologicallyPlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), G.IsPlanarDrawing ν γ

/-- Explicit unfolding of `SimpleGraph.IsTopologicallyPlanar`. -/
theorem isTopologicallyPlanar_def (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsPlanarDrawing ν γ := Iff.rfl

/-- Existential characterization of `SimpleGraph.IsTopologicallyPlanar`. -/
@[grind =]
theorem isTopologicallyPlanar_iff {G : SimpleGraph V} :
    G.IsTopologicallyPlanar ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsPlanarDrawing ν γ := Iff.rfl

/-- Every planar drawing witnesses topological planarity. -/
theorem IsPlanarDrawing.isTopologicallyPlanar {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    G.IsTopologicallyPlanar := ⟨ν, γ, hD⟩

private lemma mem_range_edge_breakdown {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) {z : ℂ} (hz : z ∈ range (γ h)) :
    z ∈ γ h '' Ioo (0 : unitInterval) 1 ∨ z = ν u ∨ z = ν v := by
  by_cases hzu : z = ν u
  · exact Or.inr (Or.inl hzu)
  · by_cases hzv : z = ν v
    · exact Or.inr (Or.inr hzv)
    · exact Or.inl ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h)) ▸
        ⟨hz, fun hm ↦ hm.elim hzu hzv⟩)

/-- A placed vertex `ν w` distinct from both endpoints `u` and `v` of an edge `h : G.Adj u v`
cannot lie on the closed edge trace `Set.range (γ h)`. -/
theorem IsPlanarDrawing.vertex_notMem_range {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v w : V} (h : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    ν w ∉ range (γ h) := fun hz ↦
  (mem_range_edge_breakdown hD h hz).elim (hD.vertex_notMem_image_Ioo h w)
    fun heq ↦ heq.elim (fun e ↦ hwu (hD.injective_vertex e)) (fun e ↦ hwv (hD.injective_vertex e))

/-- Any point common to the closed traces of two distinct unoriented edges `s(u, v) ≠ s(u', v')`
in a planar drawing must be a placed endpoint of both edges. -/
theorem IsPlanarDrawing.endpoints_of_mem_inter_range {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    {z : ℂ} (hz : z ∈ range (γ h)) (hz' : z ∈ range (γ h')) :
    (z = ν u ∨ z = ν v) ∧ (z = ν u' ∨ z = ν v') := by
  rcases mem_range_edge_breakdown hD h hz with hioo | rfl | rfl
  · rcases mem_range_edge_breakdown hD h' hz' with hioo' | rfl | rfl
    · exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hioo hioo').elim
    · exact (hD.vertex_notMem_image_Ioo h u' hioo).elim
    · exact (hD.vertex_notMem_image_Ioo h v' hioo).elim
  · rcases mem_range_edge_breakdown hD h' hz' with hioo' | heq | heq
    · exact (hD.vertex_notMem_image_Ioo h' u hioo').elim
    · exact ⟨Or.inl rfl, Or.inl heq⟩
    · exact ⟨Or.inl rfl, Or.inr heq⟩
  · rcases mem_range_edge_breakdown hD h' hz' with hioo' | heq | heq
    · exact (hD.vertex_notMem_image_Ioo h' v hioo').elim
    · exact ⟨Or.inr rfl, Or.inl heq⟩
    · exact ⟨Or.inr rfl, Or.inr heq⟩

/-- In a planar drawing, the open interior `γ h '' Set.Ioo 0 1` of an edge is disjoint from the
closed trace `Set.range (γ h')` of every distinct unoriented edge `s(u, v) ≠ s(x, y)`. -/
theorem IsPlanarDrawing.disjoint_image_Ioo_range_of_ne {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v x y : V} (h : G.Adj u v) (h' : G.Adj x y) (hne : s(u, v) ≠ s(x, y)) :
    Disjoint (γ h '' Ioo (0 : unitInterval) 1) (range (γ h')) := by
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rcases mem_range_edge_breakdown hD h' hz2 with h2_ioo | rfl | rfl
  · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hz1 h2_ioo
  · exact hD.vertex_notMem_image_Ioo h x hz1
  · exact hD.vertex_notMem_image_Ioo h y hz1

/-- Vertex-disjoint edges `{u, v} ∩ {u', v'} = ∅` in a planar drawing have disjoint closed traces
`Set.range (γ h)` and `Set.range (γ h')`. -/
theorem IsPlanarDrawing.disjoint_range_of_disjoint_pair {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v')
    (hdisj : Disjoint ({u, v} : Set V) {u', v'}) :
    Disjoint (range (γ h)) (range (γ h')) := by
  have hne : s(u, v) ≠ s(u', v') := fun heq ↦
    Set.disjoint_left.mp hdisj (mem_insert u {v})
      (by simpa [Sym2.mem_iff] using (heq ▸ Sym2.mem_mk_left u v : u ∈ s(u', v')))
  refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
  obtain ⟨rfl | rfl, heq | heq⟩ := hD.endpoints_of_mem_inter_range h h' hne hz hz'
  · exact Set.disjoint_left.mp hdisj (mem_insert u {v})
      (hD.injective_vertex heq ▸ mem_insert u' {v'})
  · exact Set.disjoint_left.mp hdisj (mem_insert u {v})
      (hD.injective_vertex heq ▸ mem_insert_of_mem u' rfl)
  · exact Set.disjoint_left.mp hdisj (mem_insert_of_mem u rfl)
      (hD.injective_vertex heq ▸ mem_insert u' {v'})
  · exact Set.disjoint_left.mp hdisj (mem_insert_of_mem u rfl)
      (hD.injective_vertex heq ▸ mem_insert_of_mem u' rfl)

/-- Two incident edges `u ~ v` and `v ~ w` with `u ≠ w` in a planar drawing meet exclusively at
their shared vertex `ν v`. -/
theorem IsPlanarDrawing.range_inter_eq_singleton {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) :
    range (γ huv) ∩ range (γ hvw) = {ν v} := by
  have hne : s(u, v) ≠ s(v, w) := fun heq ↦
    (Sym2.eq_iff.mp heq).elim (fun h ↦ huv.ne h.1) (fun h ↦ huw h.1)
  refine Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_
  · obtain ⟨rfl | rfl, heq | heq⟩ := hD.endpoints_of_mem_inter_range huv hvw hne hz1 hz2
    · exact (huv.ne (hD.injective_vertex heq)).elim
    · exact (huw (hD.injective_vertex heq)).elim
    · exact mem_singleton_iff.mpr rfl
    · exact mem_singleton_iff.mpr rfl
  · rintro _ rfl; exact ⟨(γ huv).target_mem_range, (γ hvw).source_mem_range⟩

private lemma trans_injective_of_inter_eq_singleton {X : Type*} [TopologicalSpace X]
    {x y z : X} {γ₁ : _root_.Path x y} {γ₂ : _root_.Path y z}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hinter : range γ₁ ∩ range γ₂ = {y}) :
    Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h := congrArg Subtype.val (hγ₁ hst); exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (s : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst.symm⟩⟩)
    have hs1 : 2 * (s : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have ht0 : 2 * (t : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.symm.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (t : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst⟩⟩)
    have ht1 : 2 * (t : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have hs0 : 2 * (s : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have h := congrArg Subtype.val (hγ₂ hst); exact Subtype.ext (by linarith)

/-- Concatenating two consecutive edge arcs `γ huv` and `γ hvw` with `u ≠ w` in a planar drawing
produces an injective path from `ν u` to `ν w`. -/
theorem IsPlanarDrawing.injective_trans_of_ne {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) :
    Injective ((γ huv).trans (γ hvw)) :=
  trans_injective_of_inter_eq_singleton (hD.injective_arc huv) (hD.injective_arc hvw)
    (hD.range_inter_eq_singleton huv hvw huw)

/-- Open-interior decomposition of a two-edge concatenation `(γ huv).trans (γ hvw)` (`u ≠ w`) in a
planar drawing: its `(0, 1)`-image equals `(γ huv '' (0, 1)) ∪ {ν v} ∪ (γ hvw '' (0, 1))`. -/
theorem IsPlanarDrawing.image_Ioo_trans_of_ne {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) :
    ((γ huv).trans (γ hvw)) '' Ioo (0 : unitInterval) 1 =
      γ huv '' Ioo (0 : unitInterval) 1 ∪ {ν v} ∪ γ hvw '' Ioo (0 : unitInterval) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_trans_of_ne huv hvw huw),
    _root_.Path.trans_range]
  ext z
  simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨hz1 | hz2, hzu, hzw⟩
    · rcases mem_range_edge_breakdown hD huv hz1 with h1 | rfl | rfl
      · exact Or.inl (Or.inl h1)
      · exact (hzu rfl).elim
      · exact Or.inl (Or.inr rfl)
    · rcases mem_range_edge_breakdown hD hvw hz2 with h2 | rfl | rfl
      · exact Or.inr h2
      · exact Or.inl (Or.inr rfl)
      · exact (hzw rfl).elim
  · rintro ((h1 | rfl) | h2)
    · exact ⟨Or.inl (image_subset_range _ _ h1),
        fun hzu ↦ hD.vertex_notMem_image_Ioo huv u (hzu ▸ h1),
        fun hzw ↦ hD.vertex_notMem_image_Ioo huv w (hzw ▸ h1)⟩
    · exact ⟨Or.inl (γ huv).target_mem_range,
        hD.injective_vertex.ne huv.ne.symm, hD.injective_vertex.ne hvw.ne⟩
    · exact ⟨Or.inr (image_subset_range _ _ h2),
        fun hzu ↦ hD.vertex_notMem_image_Ioo hvw u (hzu ▸ h2),
        fun hzw ↦ hD.vertex_notMem_image_Ioo hvw w (hzw ▸ h2)⟩

/-- Two two-edge paths `u - a - v` and `u - b - v` between `u` and `v` via distinct intermediate
vertices `a ≠ b` in a planar drawing meet exclusively at `{ν u, ν v}`. -/
theorem IsPlanarDrawing.range_trans_inter_eq_pair {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v a b : V} (hau : G.Adj u a) (hav : G.Adj a v) (hbu : G.Adj u b) (hbv : G.Adj b v)
    (hab : a ≠ b) :
    range ((γ hau).trans (γ hav)) ∩ range ((γ hbu).trans (γ hbv)) = {ν u, ν v} := by
  refine Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_
  · rw [_root_.Path.trans_range] at hz1 hz2
    have hne_au_bu : s(u, a) ≠ s(u, b) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hab e.2) (fun e ↦ hbu.ne e.1)
    have hne_au_bv : s(u, a) ≠ s(b, v) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hbu.ne e.1) (fun e ↦ hab e.2)
    have hne_av_bu : s(a, v) ≠ s(u, b) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hau.ne.symm e.1) (fun e ↦ hab e.1)
    have hne_av_bv : s(a, v) ≠ s(b, v) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hab e.1) (fun e ↦ hbv.ne e.2.symm)
    rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
    · obtain ⟨rfl | rfl, heq | heq⟩ :=
        hD.endpoints_of_mem_inter_range hau hbu hne_au_bu hz1 hz2
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact (hau.ne (hD.injective_vertex heq.symm)).elim
      · exact (hab (hD.injective_vertex heq)).elim
    · obtain ⟨rfl | rfl, heq | heq⟩ :=
        hD.endpoints_of_mem_inter_range hau hbv hne_au_bv hz1 hz2
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact (hab (hD.injective_vertex heq)).elim
      · exact (hav.ne (hD.injective_vertex heq)).elim
    · obtain ⟨rfl | rfl, heq | heq⟩ :=
        hD.endpoints_of_mem_inter_range hav hbu hne_av_bu hz1 hz2
      · exact (hau.ne (hD.injective_vertex heq.symm)).elim
      · exact (hab (hD.injective_vertex heq)).elim
      · exact Or.inr rfl
      · exact Or.inr rfl
    · obtain ⟨rfl | rfl, heq | heq⟩ :=
        hD.endpoints_of_mem_inter_range hav hbv hne_av_bv hz1 hz2
      · exact (hab (hD.injective_vertex heq)).elim
      · exact (hav.ne (hD.injective_vertex heq)).elim
      · exact Or.inr rfl
      · exact Or.inr rfl
  · rintro _ (rfl | rfl)
    · exact ⟨((γ hau).trans (γ hav)).source_mem_range, ((γ hbu).trans (γ hbv)).source_mem_range⟩
    · exact ⟨((γ hau).trans (γ hav)).target_mem_range, ((γ hbu).trans (γ hbv)).target_mem_range⟩

/-- Continuous path in `ℂ` obtained by concatenating the edge arcs `γ` along a combinatorial walk
`p : G.Walk u v`. -/
noncomputable def walkPath {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    ∀ {u v : V}, G.Walk u v → _root_.Path (ν u) (ν v)
  | _, _, .nil => _root_.Path.refl _
  | _, _, .cons h .nil => γ h
  | _, _, .cons h (.cons h' p) => (γ h).trans (walkPath γ (.cons h' p))

/-- Explicit structural specification of `SimpleGraph.walkPath`. -/
theorem walkPath_def {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u v : V} (p : G.Walk u v) :
    walkPath γ p =
      match p with
      | .nil => _root_.Path.refl _
      | .cons h .nil => γ h
      | .cons h (.cons h' q) => (γ h).trans (walkPath γ (.cons h' q)) := by
  cases p with
  | nil => rfl
  | cons _ q => cases q <;> rfl

/-- The walk path along the trivial walk `SimpleGraph.Walk.nil` at `u` is `Path.refl (ν u)`. -/
@[simp, grind =]
theorem walkPath_nil {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (u : V) :
    walkPath γ (.nil : G.Walk u u) = _root_.Path.refl (ν u) := by rfl

/-- The walk path along a single-edge walk `SimpleGraph.Walk.cons h .nil` is the edge arc
`γ h`. -/
@[simp, grind =]
theorem walkPath_cons_nil {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u v : V} (h : G.Adj u v) :
    walkPath γ (.cons h .nil) = γ h := by rfl

/-- The walk path along a multi-edge walk concatenates the leading edge arc `γ h` with the
remaining walk path. -/
@[simp, grind =]
theorem walkPath_cons_cons {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u v w x : V}
    (h : G.Adj u v) (h' : G.Adj v w) (p : G.Walk w x) :
    walkPath γ (.cons h (.cons h' p)) = (γ h).trans (walkPath γ (.cons h' p)) := by rfl

private lemma mem_range_walkPath_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ∀ {u v : V} (p : G.Walk u v) {z : ℂ},
      z ∈ range (walkPath γ p) ↔
        z = ν u ∨ ∃ (a b : V) (hab : G.Adj a b), s(a, b) ∈ p.edges ∧ z ∈ range (γ hab)
  | _, _, .nil, _ => by simp
  | u, w, .cons h .nil, z => by
    simp only [walkPath_cons_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun hz ↦ Or.inr ⟨u, w, h, rfl, hz⟩, ?_⟩
    rintro (rfl | ⟨a, b, hab, heq, hz⟩)
    · exact (γ h).source_mem_range
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · rwa [← hD.range_symm h]
  | u, _, .cons (v := w) h (.cons h' q), z => by
    rw [walkPath_cons_cons, _root_.Path.trans_range, mem_union,
      mem_range_walkPath_iff hD (.cons h' q)]
    simp only [Walk.edges_cons, List.mem_cons]
    refine ⟨?_, ?_⟩
    · rintro (hz | rfl | ⟨a, b, hab, he, hz⟩)
      · exact Or.inr ⟨u, w, h, Or.inl rfl, hz⟩
      · exact Or.inr ⟨u, w, h, Or.inl rfl, (γ h).target_mem_range⟩
      · exact Or.inr ⟨a, b, hab, Or.inr he, hz⟩
    · rintro (rfl | ⟨a, b, hab, heq | he, hz⟩)
      · exact Or.inl (γ h).source_mem_range
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hz
        · left; rwa [← hD.range_symm h]
      · exact Or.inr (Or.inr ⟨a, b, hab, he, hz⟩)

/-- Along any simple graph path `p : G.Walk u v` (`hp : p.IsPath`) with distinct endpoints `u ≠ v`
in a planar drawing, the concatenated arc `walkPath γ p` is injective on `unitInterval`. -/
theorem IsPlanarDrawing.injective_walkPath {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → u ≠ v → Injective (walkPath γ p)
  | _, _, .nil, _, huv => (huv rfl).elim
  | _, _, .cons h .nil, _, _ => hD.injective_arc h
  | u, v, .cons (v := w) h (.cons h' q), hp, _ => by
    rw [Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hp', hu_not_mem⟩
    have hwv : w ≠ v := fun hwv_eq ↦ by
      subst hwv_eq; exact ((Walk.cons_isPath_iff h' q).mp hp').2 (Walk.end_mem_support q)
    refine trans_injective_of_inter_eq_singleton (hD.injective_arc h)
      (hD.injective_walkPath hp' hwv) (Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_)
    · rw [mem_range_walkPath_iff hD] at hz2
      rcases hz2 with rfl | ⟨a, b, hab, he, hz_ab⟩
      · exact mem_singleton_iff.mpr rfl
      · have hne_edge : s(u, w) ≠ s(a, b) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu_not_mem ((Walk.cons h' q).fst_mem_support_of_mem_edges he)
          · exact hu_not_mem ((Walk.cons h' q).snd_mem_support_of_mem_edges he)
        obtain ⟨rfl | rfl, heq | heq⟩ :=
          hD.endpoints_of_mem_inter_range h hab hne_edge hz1 hz_ab
        · exact (hu_not_mem
            (hD.injective_vertex heq ▸ (Walk.cons h' q).fst_mem_support_of_mem_edges he)).elim
        · exact (hu_not_mem
            (hD.injective_vertex heq ▸ (Walk.cons h' q).snd_mem_support_of_mem_edges he)).elim
        · exact mem_singleton_iff.mpr rfl
        · exact mem_singleton_iff.mpr rfl
    · rintro _ rfl
      exact ⟨(γ h).target_mem_range, (mem_range_walkPath_iff hD _).mpr (Or.inl rfl)⟩

/-- Open-interior decomposition of `walkPath γ p` for a simple path `p : G.Walk u v` (`u ≠ v`) in a
planar drawing: `z ∈ walkPath γ p '' (0, 1)` iff `z` is an internal vertex `ν x` of `p` or belongs
to the open interior `γ hab '' (0, 1)` of an edge of `p`. -/
theorem IsPlanarDrawing.mem_walkPath_image_Ioo_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) {z : ℂ} :
    z ∈ walkPath γ p '' Ioo (0 : unitInterval) 1 ↔
      (∃ x ∈ p.support, x ≠ u ∧ x ≠ v ∧ z = ν x) ∨
        ∃ (a b : V) (hab : G.Adj a b),
          s(a, b) ∈ p.edges ∧ z ∈ γ hab '' Ioo (0 : unitInterval) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_walkPath hp huv),
    mem_sdiff, mem_range_walkPath_iff hD, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | ⟨a, b, hab, he, hz_ab⟩, hzu, hzv⟩
    · exact (hzu rfl).elim
    · rcases mem_range_edge_breakdown hD hab hz_ab with hioo | rfl | rfl
      · exact Or.inr ⟨a, b, hab, he, hioo⟩
      · exact Or.inl ⟨a, p.fst_mem_support_of_mem_edges he,
          fun hau ↦ hzu (congrArg ν hau), fun hav ↦ hzv (congrArg ν hav), rfl⟩
      · exact Or.inl ⟨b, p.snd_mem_support_of_mem_edges he,
          fun hbu ↦ hzu (congrArg ν hbu), fun hbv ↦ hzv (congrArg ν hbv), rfl⟩
  · rintro (⟨x, hx, hxu, hxv, rfl⟩ | ⟨a, b, hab, he, hioo⟩)
    · refine ⟨?_, hD.injective_vertex.ne hxu, hD.injective_vertex.ne hxv⟩
      cases p with
      | nil => exact (huv rfl).elim
      | cons h q =>
        obtain ⟨e, he, hxe⟩ :=
          (Walk.mem_support_iff_exists_mem_edges_of_not_nil Walk.not_nil_cons).mp hx
        refine Sym2.ind (fun a b he hxe ↦ ?_) e he hxe
        have hab : G.Adj a b := Walk.edges_subset_edgeSet (Walk.cons h q) he
        rcases Sym2.mem_iff.mp hxe with hxa | hxb
        · exact Or.inr ⟨a, b, hab, he, hxa ▸ (γ hab).source_mem_range⟩
        · exact Or.inr ⟨a, b, hab, he, hxb ▸ (γ hab).target_mem_range⟩
    · exact ⟨Or.inr ⟨a, b, hab, he, image_subset_range _ _ hioo⟩,
        fun hzu ↦ hD.vertex_notMem_image_Ioo hab u (hzu ▸ hioo),
        fun hzv ↦ hD.vertex_notMem_image_Ioo hab v (hzv ▸ hioo)⟩

end DefsAndArcs

/-! ### 2. Permanence of topological planarity under homeomorphisms, subgraphs, and minors -/

section Permanence

variable {W V : Type*}

/-- Pushing a planar drawing forward along an ambient homeomorphism `e : ℂ ≃ₜ ℂ` yields a planar
drawing. -/
theorem IsPlanarDrawing.map_homeomorph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    (e : ℂ ≃ₜ ℂ) :
    G.IsPlanarDrawing (e ∘ ν) (fun _ _ h ↦ (γ h).map e.continuous) := by
  refine ⟨e.injective.comp hD.injective_vertex,
    fun _ _ h ↦ (γ h).injective_map_of_injective (hD.injective_arc h) e.continuous e.injective,
    ?_, ?_, ?_⟩
  · intro u v h
    change range (e ∘ γ h.symm) = range (e ∘ γ h)
    rw [range_comp, range_comp, hD.range_symm h]
  · intro u v h w
    change e (ν w) ∉ (e ∘ γ h) '' Ioo 0 1
    rw [image_comp, e.injective.mem_set_image]
    exact hD.vertex_notMem_image_Ioo h w
  · intro u v u' v' h h' hne
    change Disjoint ((e ∘ γ h) '' Ioo 0 1) ((e ∘ γ h') '' Ioo 0 1)
    rw [image_comp, image_comp]
    exact Set.disjoint_image_of_injective e.injective (hD.disjoint_image_Ioo h h' hne)

/-- Restricting a planar drawing of `G` to a spanning subgraph `H ≤ G` yields a planar drawing of
`H`. -/
theorem IsPlanarDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc (hle h),
    fun _ _ h ↦ hD.range_symm (hle h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (hle h) w,
    fun _ _ _ _ h h' hne ↦ hD.disjoint_image_Ioo (hle h) (hle h') hne⟩

/-- Pulling a planar drawing of `G` back along a subgraph copy `f : Copy H G` yields a planar
drawing of `H`. -/
theorem IsPlanarDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) :
    H.IsPlanarDrawing (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) := by
  refine ⟨hD.injective_vertex.comp f.injective,
    fun _ _ h ↦ hD.injective_arc (f.toHom.map_adj h),
    fun _ _ h ↦ hD.range_symm (f.toHom.map_adj h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (f.toHom.map_adj h) (f w), ?_⟩
  intro u v u' v' h h' hne
  refine hD.disjoint_image_Ioo (f.toHom.map_adj h) (f.toHom.map_adj h') fun heq ↦ hne ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [f.injective h1, f.injective h2]
  · rw [f.injective h1, f.injective h2, Sym2.eq_swap]

private lemma image_Ioo_symm_of_injective {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) :
    α.symm '' Ioo (0 : unitInterval) 1 = α '' Ioo (0 : unitInterval) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (_root_.Path.injective_symm_iff.mpr hα),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα, _root_.Path.symm_range, pair_comm]

/-- Canonical symmetrization constructor for `SimpleGraph.IsTopologicallyPlanar`: given an injective
vertex placement `ν` and arbitrary directed injective edge arcs avoiding vertices on `(0, 1)` and
pairwise disjoint on `(0, 1)` across distinct unordered edges, orienting each unordered edge via
`Quot.out` produces a reversal-symmetric planar drawing. -/
theorem IsPlanarDrawing.of_unsymmetrized {G : SimpleGraph V} {ν : V → ℂ}
    (hν : Injective ν) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (hinj : ∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h))
    (havoid : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1)
    (hdisj : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1)) :
    G.IsTopologicallyPlanar := by
  classical
  let δ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    if (Quot.out s(u, v)).1 = u then γ h else (γ h.symm).symm
  have hδ_or : ∀ ⦃u v : V⦄ (h : G.Adj u v), δ h = γ h ∨ δ h = (γ h.symm).symm := fun u v h ↦ by
    dsimp [δ]; split_ifs <;> simp
  have hδ_ioo : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      δ h '' Ioo (0 : unitInterval) 1 = γ h '' Ioo (0 : unitInterval) 1 ∨
        δ h '' Ioo (0 : unitInterval) 1 = γ h.symm '' Ioo (0 : unitInterval) 1 := fun u v h ↦
    (hδ_or h).elim (fun h1 ↦ Or.inl (by rw [h1]))
      (fun h2 ↦ Or.inr (by rw [h2, image_Ioo_symm_of_injective (hinj h.symm)]))
  refine ⟨ν, δ, hν, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rcases hδ_or h with h1 | h2
    · rw [h1]; exact hinj h
    · rw [h2]; exact _root_.Path.injective_symm_iff.mpr (hinj h.symm)
  · intro u v h
    have hmem : (Quot.out s(u, v)).1 = u ∨ (Quot.out s(u, v)).1 = v :=
      Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, v))
    have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
    dsimp [δ]; rw [hcomm]
    rcases hmem with h1 | h2
    · rw [ite_eq_left h1, ite_eq_right (h1.trans_ne h.ne), _root_.Path.symm_range]
    · rw [ite_eq_left h2, ite_eq_right (h2.trans_ne h.ne.symm), _root_.Path.symm_range]
  · intro u v h w
    rcases hδ_ioo h with h1 | h2
    · rw [h1]; exact havoid h w
    · rw [h2]; exact havoid h.symm w
  · intro u v u' v' h h' hne
    rcases hδ_ioo h with h1 | h1 <;> rcases hδ_ioo h' with h2 | h2 <;> rw [h1, h2]
    · exact hdisj h h' hne
    · exact hdisj h h'.symm (by rwa [Sym2.eq_swap (a := v')])
    · exact hdisj h.symm h' (by rwa [Sym2.eq_swap (a := v)])
    · exact hdisj h.symm h'.symm (by rwa [Sym2.eq_swap (a := v), Sym2.eq_swap (a := v')])

/-- Topological planarity is hereditary with respect to spanning subgraphs `H ≤ G`. -/
theorem IsTopologicallyPlanar.mono {H G : SimpleGraph V} (hle : H ≤ G)
    (hG : G.IsTopologicallyPlanar) : H.IsTopologicallyPlanar :=
  let ⟨ν, _, hD⟩ := hG; ⟨ν, _, hD.mono hle⟩

/-- Topological planarity pulls back along subgraph copies `Copy H G`. -/
theorem Copy.isTopologicallyPlanar {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    (hG : G.IsTopologicallyPlanar) : H.IsTopologicallyPlanar :=
  let ⟨_, _, hD⟩ := hG; ⟨_, _, hD.comap_copy f⟩

/-- Subgraph containment `H ⊑ G` transfers topological planarity from `G` to `H`. -/
theorem IsContained.isTopologicallyPlanar {H : SimpleGraph W} {G : SimpleGraph V} (h : H ⊑ G)
    (hG : G.IsTopologicallyPlanar) : H.IsTopologicallyPlanar :=
  let ⟨f⟩ := h; f.isTopologicallyPlanar hG

/-- Every induced subgraph `G.induce s` of a topologically planar graph `G` is topologically
planar. -/
theorem IsTopologicallyPlanar.induce {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (s : Set V) : (G.induce s).IsTopologicallyPlanar :=
  (Copy.induce G s).isTopologicallyPlanar hG

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTopologicallyPlanar`. -/
theorem Iso.isTopologicallyPlanar_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    H.IsTopologicallyPlanar ↔ G.IsTopologicallyPlanar :=
  ⟨e.symm.toCopy.isTopologicallyPlanar, e.toCopy.isTopologicallyPlanar⟩

/-- **Topological-minor permanence (model form)**: if `f : W → V` extends to a topological minor
model of `H` in `G` and `G` is topologically planar, then `H` is topologically planar. -/
theorem IsTopologicalMinorModel.isTopologicallyPlanar {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : IsTopologicalMinorModel H G f) (hG : G.IsTopologicallyPlanar) :
    H.IsTopologicallyPlanar := by
  rcases hf with ⟨hf_inj, P, _, hP_path, hP_avoid, hP_disj⟩
  rcases hG with ⟨ν, γ, hD⟩
  refine IsPlanarDrawing.of_unsymmetrized (hD.injective_vertex.comp hf_inj)
    (fun _ _ h ↦ walkPath γ (P h))
    (fun _ _ h ↦ hD.injective_walkPath (hP_path h) (hf_inj.ne h.ne)) ?_ ?_
  · intro u v h w
    rw [hD.mem_walkPath_image_Ioo_iff (hP_path h) (hf_inj.ne h.ne)]
    rintro (⟨x, hx, hxu, hxv, heq⟩ | ⟨a, b, hab, _, hioo⟩)
    · obtain rfl := hD.injective_vertex heq
      exact (hP_avoid h w hx).elim (fun e ↦ hxu (congrArg f e)) (fun e ↦ hxv (congrArg f e))
    · exact hD.vertex_notMem_image_Ioo hab (f w) hioo
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [hD.mem_walkPath_image_Ioo_iff (hP_path h₁) (hf_inj.ne h₁.ne)] at hz₁
    rw [hD.mem_walkPath_image_Ioo_iff (hP_path h₂) (hf_inj.ne h₂.ne)] at hz₂
    rcases hz₁ with ⟨x₁, hx₁, hx₁u, hx₁v, rfl⟩ | ⟨a₁, b₁, hab₁, he₁, hioo₁⟩
    · rcases hz₂ with ⟨x₂, hx₂, _, _, heq⟩ | ⟨a₂, b₂, hab₂, _, hioo₂⟩
      · obtain rfl := hD.injective_vertex heq
        exact (hP_disj h₁ h₂ hne x₁ hx₁ hx₂).1.elim hx₁u hx₁v
      · exact hD.vertex_notMem_image_Ioo hab₂ x₁ hioo₂
    · rcases hz₂ with ⟨x₂, _, _, _, rfl⟩ | ⟨a₂, b₂, hab₂, he₂, hioo₂⟩
      · exact hD.vertex_notMem_image_Ioo hab₁ x₂ hioo₁
      · by_cases heq_edge : s(a₁, b₁) = s(a₂, b₂)
        · have he₂' : s(a₁, b₁) ∈ (P h₂).edges := heq_edge ▸ he₂
          obtain ⟨ha_end1, ha_end2⟩ := hP_disj h₁ h₂ hne a₁
            ((P h₁).fst_mem_support_of_mem_edges he₁) ((P h₂).fst_mem_support_of_mem_edges he₂')
          obtain ⟨hb_end1, hb_end2⟩ := hP_disj h₁ h₂ hne b₁
            ((P h₁).snd_mem_support_of_mem_edges he₁) ((P h₂).snd_mem_support_of_mem_edges he₂')
          have hpair : ∀ {x y : V}, (a₁ = x ∨ a₁ = y) → (b₁ = x ∨ b₁ = y) →
              s(a₁, b₁) = s(x, y) := by
            intro x y ha hb
            rcases ha with rfl | rfl <;> rcases hb with h | h
            · exact (hab₁.ne h.symm).elim
            · rw [h]
            · rw [h, Sym2.eq_swap]
            · exact (hab₁.ne h.symm).elim
          rcases Sym2.eq_iff.mp ((hpair ha_end1 hb_end1).symm.trans (hpair ha_end2 hb_end2)) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (by rw [hf_inj h1, hf_inj h2])
          · exact hne (by rw [hf_inj h1, hf_inj h2, Sym2.eq_swap])
        · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hab₁ hab₂ heq_edge) hioo₁ hioo₂

/-- **Topological-minor permanence**: every topological minor `H` of a topologically planar graph
`G` is topologically planar. -/
theorem IsTopologicalMinor.isTopologicallyPlanar {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : IsTopologicalMinor H G) (hG : G.IsTopologicallyPlanar) :
    H.IsTopologicallyPlanar :=
  let ⟨_, hf⟩ := hHG; hf.isTopologicallyPlanar hG

end Permanence

end SimpleGraph

end
