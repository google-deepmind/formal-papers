module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Straight-Line Graph Drawings, Segment Crossings, and Canonical Realizations

General-position straight-line drawings of undirected simple graphs in `EuclideanSpace ℝ (Fin 2)`
under standard Lean axioms, with open-segment edge crossings, closed-segment edge disjointness,
convex parabola drawings, two-parallel-lines bipartite drawings, and concrete witnesses.

## Main declarations

- **Straight-line drawings**: `SimpleGraph.IsGeneralPositionDrawing` (`_def`, `_iff`,
  `.injective_vertex`, `.notMem_affineSpan`, `.mono`, `.comap`, `.induce`, `.comap_copy`).
- **Crossings & disjointness**: `SimpleGraph.EdgesCross` (`_def`, `_iff`, `.symm`, `.ne`,
  `.mem_left`, `.mem_right`, `edgesCross_mk_iff`, `IsGeneralPositionDrawing.disjoint_of_edgesCross`,
  `IsGeneralPositionDrawing.edgesCross_mk_iff`,
  `IsGeneralPositionDrawing.edgesCross_mk_iff_segment_inter`) and `SimpleGraph.EdgesDisconnected`
  (`_def`, `_iff`, `.symm`, `.ne`, `.mem_left`, `.mem_right`, `.disjoint_endpoints`,
  `.not_edgesCross`, `IsGeneralPositionDrawing.edgesDisconnected_mk_iff_disjoint_segment`).
- **Parabola drawings**: `SimpleGraph.parabolaPoint` (`_def`, `_apply_zero`, `_apply_one`,
  `_injective`), `SimpleGraph.notMem_affineSpan_parabolaPoint`,
  `SimpleGraph.isGeneralPositionDrawing_parabolaPoint`, `SimpleGraph.edgesCross_parabolaPoint_iff`,
  `SimpleGraph.edgesDisconnected_parabolaPoint_iff`.
- **Two-line bipartite drawings**: `SimpleGraph.parallelLinePoint` (`_def`, `_apply_zero`,
  `_apply_one`), `SimpleGraph.twoLinePlacement` (`_def`, `_apply_of_mem`, `_apply_of_notMem`),
  `SimpleGraph.isGeneralPositionDrawing_twoLinePlacement`,
  `SimpleGraph.edgesCross_twoLinePlacement_iff`,
  `SimpleGraph.edgesDisconnected_twoLinePlacement_iff`.
- **Witnesses**: `SimpleGraph.isGeneralPositionDrawing_completeGraph_fin4_parabola`,
  `SimpleGraph.exists_completeGraph_fin4_parabola_witness`,
  `SimpleGraph.isGeneralPositionDrawing_completeBipartiteGraph_fin2_twoLine`,
  `SimpleGraph.exists_completeBipartiteGraph_fin2_twoLine_witness`,
  `SimpleGraph.exists_collinear_incident_edgesCross`.

## References

* Alberto Espuny Díaz, António Girão, Bertille Granet, Gal Kronenberg, *On $2$-factors of
  Hamiltonian graphs*, arXiv:2605.11288 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open scoped Affine

/-! ### 1. Straight-Line Drawings in the Euclidean Plane -/

section GeneralPositionDrawing

variable {V W : Type*}

/-- A **straight-line drawing** (in general position) of a simple graph `G` in
`EuclideanSpace ℝ (Fin 2)` is an injective vertex placement `ν` such that no third vertex lies on
the affine line spanned by the endpoints of any edge of `G`. -/
def IsGeneralPositionDrawing (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Injective ν ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v → ν w ∉ affineSpan ℝ {ν u, ν v}

/-- Definitional expansion of `SimpleGraph.IsGeneralPositionDrawing`. -/
theorem isGeneralPositionDrawing_def (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) :
    G.IsGeneralPositionDrawing ν = (Function.Injective ν ∧
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v → ν w ∉ affineSpan ℝ {ν u, ν v}) := rfl

@[simp, grind =]
theorem isGeneralPositionDrawing_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} :
    G.IsGeneralPositionDrawing ν ↔ Function.Injective ν ∧
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v → ν w ∉ affineSpan ℝ {ν u, ν v} := Iff.rfl

/-- Vertex placement injectivity in a straight-line drawing. -/
theorem IsGeneralPositionDrawing.injective_vertex {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν) : Function.Injective ν :=
  hD.1

/-- No third vertex lies on the affine line spanned by an edge in a straight-line drawing. -/
theorem IsGeneralPositionDrawing.notMem_affineSpan {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (h : G.Adj u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    ν w ∉ affineSpan ℝ {ν u, ν v} := hD.2 h w hwu hwv

/-- Restricting a straight-line drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsGeneralPositionDrawing.mono {G H : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hle : H ≤ G) (hD : G.IsGeneralPositionDrawing ν) : H.IsGeneralPositionDrawing ν :=
  ⟨hD.injective_vertex, fun _ _ h _ hwu hwv ↦ hD.notMem_affineSpan (hle h) hwu hwv⟩

/-- Pulling a straight-line drawing of `G` back along an injective vertex map `f : W → V`. -/
theorem IsGeneralPositionDrawing.comap {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) {f : W → V} (hf : Function.Injective f) :
    (G.comap f).IsGeneralPositionDrawing (ν ∘ f) :=
  ⟨hD.injective_vertex.comp hf, fun _ _ h _ hwu hwv ↦
    hD.notMem_affineSpan h (hf.ne hwu) (hf.ne hwv)⟩

/-- Restricting a straight-line drawing of `G` to an induced subgraph `G.induce s`. -/
theorem IsGeneralPositionDrawing.induce {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    (hD : G.IsGeneralPositionDrawing ν) (s : Set V) :
    (G.induce s).IsGeneralPositionDrawing (ν ∘ Subtype.val) := hD.comap Subtype.val_injective

/-- Pulling a straight-line drawing of `G` back along a subgraph copy `f : Copy H G`. -/
theorem IsGeneralPositionDrawing.comap_copy {G : SimpleGraph V} {H : SimpleGraph W}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (f : Copy H G) (hD : G.IsGeneralPositionDrawing ν) :
    H.IsGeneralPositionDrawing (ν ∘ f) :=
  (hD.comap f.injective).mono fun _ _ h ↦ f.toHom.map_adj h

end GeneralPositionDrawing

/-! ### 2. Crossing and Disconnected Edge Pairs -/

section EdgesCrossAndDisconnected

variable {V : Type*}

private lemma openSegment_eq_of_sym2_eq {ν : V → EuclideanSpace ℝ (Fin 2)}
    {u v a b : V} (h : s(u, v) = s(a, b)) :
    openSegment ℝ (ν u) (ν v) = openSegment ℝ (ν a) (ν b) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact openSegment_symm ℝ (ν u) (ν v)

private lemma mem_affineSpan_of_mem_segment {x p q : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ segment ℝ p q) : x ∈ affineSpan ℝ {p, q} := by
  rcases hx with ⟨a, b, _, _, hab, rfl⟩
  rw [show a = 1 - b by linarith, ← AffineMap.lineMap_apply_module]
  exact AffineMap.lineMap_mem_affineSpan_pair b p q

private lemma mem_openSegment_of_mem_segment_notMem {x p q : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hx : x ∈ segment ℝ p q) (hxs : x ∈ s)
    (hp : p ∉ s) (hq : q ∉ s) : x ∈ openSegment ℝ p q := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a, b, lt_of_le_of_ne ha fun h0 ↦ hq ?_, lt_of_le_of_ne hb fun h0 ↦ hp ?_, hab, rfl⟩
  · simpa [← h0, show b = 1 by linarith] using hxs
  · simpa [← h0, show a = 1 by linarith] using hxs

private lemma not_openSegment_inter_of_common_left {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν)
    {u v v' : V} (h : G.Adj u v) (hvv' : v ≠ v') (hvu : v' ≠ u)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x ∈ openSegment ℝ (ν u) (ν v)) (hx₂ : x ∈ openSegment ℝ (ν u) (ν v')) : False := by
  rcases hx₁ with ⟨a₁, b₁, _, _, hab₁, hxeq₁⟩
  rcases hx₂ with ⟨a₂, b₂, _, hb₂, hab₂, hxeq₂⟩
  have h12 : (1 - b₂) • ν u + b₂ • ν v' = (1 - b₁) • ν u + b₁ • ν v := by
    rw [show 1 - b₂ = a₂ by linarith, show 1 - b₁ = a₁ by linarith, hxeq₂, hxeq₁]
  have hdiff : b₂ • ν v' = (b₂ - b₁) • ν u + b₁ • ν v := by
    calc b₂ • ν v' = ((1 - b₂) • ν u + b₂ • ν v') - (1 - b₂) • ν u := by module
      _ = ((1 - b₁) • ν u + b₁ • ν v) - (1 - b₂) • ν u := by rw [h12]
      _ = (b₂ - b₁) • ν u + b₁ • ν v := by module
  have hcomb : ν v' = AffineMap.lineMap (ν u) (ν v) (b₁ / b₂) := by
    rw [AffineMap.lineMap_apply_module]
    calc ν v' = b₂⁻¹ • (b₂ • ν v') := by rw [← mul_smul, inv_mul_cancel₀ hb₂.ne', one_smul]
      _ = (b₂⁻¹ * (b₂ - b₁)) • ν u + (b₂⁻¹ * b₁) • ν v := by
          rw [hdiff, smul_add, mul_smul, mul_smul]
      _ = (1 - b₁ / b₂) • ν u + (b₁ / b₂) • ν v := by
          rw [show b₂⁻¹ * (b₂ - b₁) = 1 - b₁ / b₂ by field_simp [hb₂.ne'],
            show b₂⁻¹ * b₁ = b₁ / b₂ by ring]
  exact hD.notMem_affineSpan h hvu hvv'.symm
    (hcomb ▸ AffineMap.lineMap_mem_affineSpan_pair (b₁ / b₂) (ν u) (ν v))

/-- Two edges `e₁, e₂` of `G` **cross** under vertex placement `ν` if they are distinct edges of
`G` whose open straight-line segments intersect. -/
def EdgesCross (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ e₁ ≠ e₂ ∧
    ∃ u v u' v' : V, e₁ = s(u, v) ∧ e₂ = s(u', v') ∧
      ((openSegment ℝ (ν u) (ν v)) ∩ (openSegment ℝ (ν u') (ν v'))).Nonempty

/-- Definitional expansion of `SimpleGraph.EdgesCross`. -/
theorem edgesCross_def (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) :
    G.EdgesCross ν e₁ e₂ = (e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ e₁ ≠ e₂ ∧
      ∃ u v u' v' : V, e₁ = s(u, v) ∧ e₂ = s(u', v') ∧
        ((openSegment ℝ (ν u) (ν v)) ∩ (openSegment ℝ (ν u') (ν v'))).Nonempty) := rfl

@[simp, grind =]
theorem edgesCross_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} {e₁ e₂ : Sym2 V} :
    G.EdgesCross ν e₁ e₂ ↔ e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ e₁ ≠ e₂ ∧
      ∃ u v u' v' : V, e₁ = s(u, v) ∧ e₂ = s(u', v') ∧
        ((openSegment ℝ (ν u) (ν v)) ∩ (openSegment ℝ (ν u') (ν v'))).Nonempty := Iff.rfl

/-- Symmetry of `SimpleGraph.EdgesCross`. -/
theorem EdgesCross.symm {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesCross ν e₁ e₂) : G.EdgesCross ν e₂ e₁ := by
  rcases h with ⟨h₁, h₂, hne, u, v, u', v', he₁, he₂, hint⟩
  exact ⟨h₂, h₁, hne.symm, u', v', u, v, he₂, he₁, by rwa [Set.inter_comm]⟩

/-- Crossing edges are distinct. -/
theorem EdgesCross.ne {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesCross ν e₁ e₂) : e₁ ≠ e₂ := h.2.2.1

/-- The first edge of a crossing pair belongs to `G.edgeSet`. -/
theorem EdgesCross.mem_left {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesCross ν e₁ e₂) : e₁ ∈ G.edgeSet := h.1

/-- The second edge of a crossing pair belongs to `G.edgeSet`. -/
theorem EdgesCross.mem_right {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesCross ν e₁ e₂) : e₂ ∈ G.edgeSet := h.2.1

/-- Characterization of `EdgesCross` on explicit adjacent vertex pairs. -/
theorem edgesCross_mk_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') :
    G.EdgesCross ν s(u, v) s(u', v') ↔
      s(u, v) ≠ s(u', v') ∧
        ((openSegment ℝ (ν u) (ν v)) ∩ (openSegment ℝ (ν u') (ν v'))).Nonempty := by
  constructor
  · rintro ⟨-, -, hne, _, _, _, _, he₁, he₂, hint⟩
    exact ⟨hne, by rwa [openSegment_eq_of_sym2_eq he₁, openSegment_eq_of_sym2_eq he₂]⟩
  · exact fun ⟨hne, hint⟩ ↦ ⟨h, h', hne, u, v, u', v', rfl, rfl, hint⟩

/-- In a straight-line drawing, any two crossing edges have disjoint endpoint sets. -/
theorem IsGeneralPositionDrawing.disjoint_of_edgesCross {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν)
    {e₁ e₂ : Sym2 V} (hcross : G.EdgesCross ν e₁ e₂) (w : V) : ¬ (w ∈ e₁ ∧ w ∈ e₂) := by
  rintro ⟨hw₁, hw₂⟩
  rcases hcross with ⟨he₁, he₂, hne, u, v, u', v', rfl, rfl, x, hx₁, hx₂⟩
  have h₁ : G.Adj u v := he₁
  have h₂ : G.Adj u' v' := he₂
  rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
  · exact not_openSegment_inter_of_common_left hD h₁ (fun h ↦ hne (by rw [h]))
      (G.ne_of_adj h₂).symm hx₁ hx₂
  · exact not_openSegment_inter_of_common_left hD h₁ (fun h ↦ hne (by rw [h, Sym2.eq_swap]))
      (G.ne_of_adj h₂) hx₁ (openSegment_symm ℝ (ν u') (ν w) ▸ hx₂)
  · exact not_openSegment_inter_of_common_left hD h₁.symm (fun h ↦ hne (by rw [h, Sym2.eq_swap]))
      (G.ne_of_adj h₂).symm (openSegment_symm ℝ (ν u) (ν w) ▸ hx₁) hx₂
  · exact not_openSegment_inter_of_common_left hD h₁.symm (fun h ↦ hne (by rw [h]))
      (G.ne_of_adj h₂) (openSegment_symm ℝ (ν u) (ν w) ▸ hx₁)
      (openSegment_symm ℝ (ν u') (ν w) ▸ hx₂)

/-- Characterization of `EdgesCross` on explicit edges in a straight-line drawing: two edges
cross if and only if they have disjoint endpoints and intersecting open segments. -/
theorem IsGeneralPositionDrawing.edgesCross_mk_iff {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') :
    G.EdgesCross ν s(u, v) s(u', v') ↔
      (∀ w : V, ¬ (w ∈ s(u, v) ∧ w ∈ s(u', v'))) ∧
        ((openSegment ℝ (ν u) (ν v)) ∩ (openSegment ℝ (ν u') (ν v'))).Nonempty :=
  ⟨fun hc ↦ ⟨hD.disjoint_of_edgesCross hc, (SimpleGraph.edgesCross_mk_iff h h').mp hc |>.2⟩,
   fun ⟨hdisj, hint⟩ ↦ (SimpleGraph.edgesCross_mk_iff h h').mpr ⟨fun heq ↦
     hdisj u ⟨Sym2.mem_mk_left u v, heq ▸ Sym2.mem_mk_left u v⟩, hint⟩⟩

/-- For vertex-disjoint edges in a straight-line drawing, `EdgesCross` is equivalent to
nonempty intersection of the closed edge segments. -/
theorem IsGeneralPositionDrawing.edgesCross_mk_iff_segment_inter {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v')
    (hdisj : ∀ w : V, ¬ (w ∈ s(u, v) ∧ w ∈ s(u', v'))) :
    G.EdgesCross ν s(u, v) s(u', v') ↔
      ((segment ℝ (ν u) (ν v)) ∩ (segment ℝ (ν u') (ν v'))).Nonempty := by
  rw [hD.edgesCross_mk_iff h h', and_iff_right hdisj]
  refine ⟨fun ⟨x, hx₁, hx₂⟩ ↦ ⟨x, openSegment_subset_segment ℝ _ _ hx₁,
      openSegment_subset_segment ℝ _ _ hx₂⟩, fun ⟨x, hx₁, hx₂⟩ ↦ ?_⟩
  have hne : u ≠ u' ∧ u ≠ v' ∧ v ≠ u' ∧ v ≠ v' :=
    ⟨fun e ↦ hdisj u ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩,
     fun e ↦ hdisj u ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩,
     fun e ↦ hdisj v ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩,
     fun e ↦ hdisj v ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_right _ _⟩⟩
  exact ⟨x,
    mem_openSegment_of_mem_segment_notMem hx₁ (mem_affineSpan_of_mem_segment hx₂)
      (hD.notMem_affineSpan h' hne.1 hne.2.1) (hD.notMem_affineSpan h' hne.2.2.1 hne.2.2.2),
    mem_openSegment_of_mem_segment_notMem hx₂ (mem_affineSpan_of_mem_segment hx₁)
      (hD.notMem_affineSpan h hne.1.symm hne.2.2.1.symm)
      (hD.notMem_affineSpan h hne.2.1.symm hne.2.2.2.symm)⟩

/-- Two edges `e₁, e₂` of `G` are **disconnected** in a drawing `ν` if both belong to
`G.edgeSet`, they share no common vertex endpoint, and they do not cross under `ν`. -/
def EdgesDisconnected (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ (∀ w : V, ¬ (w ∈ e₁ ∧ w ∈ e₂)) ∧ ¬ G.EdgesCross ν e₁ e₂

/-- Definitional expansion of `SimpleGraph.EdgesDisconnected`. -/
theorem edgesDisconnected_def (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (e₁ e₂ : Sym2 V) :
    G.EdgesDisconnected ν e₁ e₂ = (e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧
      (∀ w : V, ¬ (w ∈ e₁ ∧ w ∈ e₂)) ∧ ¬ G.EdgesCross ν e₁ e₂) := rfl

@[simp, grind =]
theorem edgesDisconnected_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} :
    G.EdgesDisconnected ν e₁ e₂ ↔ e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧
      (∀ w : V, ¬ (w ∈ e₁ ∧ w ∈ e₂)) ∧ ¬ G.EdgesCross ν e₁ e₂ := Iff.rfl

/-- Symmetry of `SimpleGraph.EdgesDisconnected`. -/
theorem EdgesDisconnected.symm {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesDisconnected ν e₁ e₂) : G.EdgesDisconnected ν e₂ e₁ :=
  ⟨h.2.1, h.1, fun w ⟨hw₂, hw₁⟩ ↦ h.2.2.1 w ⟨hw₁, hw₂⟩, fun hc ↦ h.2.2.2 hc.symm⟩

/-- Disconnected edges are distinct. -/
theorem EdgesDisconnected.ne {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesDisconnected ν e₁ e₂) : e₁ ≠ e₂ := by
  intro heq
  induction e₁ using Sym2.ind with
  | _ u v => exact h.2.2.1 u ⟨Sym2.mem_mk_left u v, heq ▸ Sym2.mem_mk_left u v⟩

/-- The first edge of a disconnected pair belongs to `G.edgeSet`. -/
theorem EdgesDisconnected.mem_left {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesDisconnected ν e₁ e₂) : e₁ ∈ G.edgeSet := h.1

/-- The second edge of a disconnected pair belongs to `G.edgeSet`. -/
theorem EdgesDisconnected.mem_right {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesDisconnected ν e₁ e₂) : e₂ ∈ G.edgeSet := h.2.1

/-- Disconnected edges have disjoint endpoint sets. -/
theorem EdgesDisconnected.disjoint_endpoints {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesDisconnected ν e₁ e₂) : ∀ w : V, ¬ (w ∈ e₁ ∧ w ∈ e₂) := h.2.2.1

/-- Disconnected edges do not cross. -/
theorem EdgesDisconnected.not_edgesCross {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {e₁ e₂ : Sym2 V} (h : G.EdgesDisconnected ν e₁ e₂) : ¬ G.EdgesCross ν e₁ e₂ := h.2.2.2

/-- In a straight-line drawing, two edges are disconnected if and only if their closed
straight-line segments are disjoint. -/
theorem IsGeneralPositionDrawing.edgesDisconnected_mk_iff_disjoint_segment {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsGeneralPositionDrawing ν)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') :
    G.EdgesDisconnected ν s(u, v) s(u', v') ↔
      Disjoint (segment ℝ (ν u) (ν v)) (segment ℝ (ν u') (ν v')) := by
  constructor
  · intro hd
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hint ↦ hd.not_edgesCross
      ((hD.edgesCross_mk_iff_segment_inter h h' hd.disjoint_endpoints).mpr hint)
  · intro hseg
    have hdisj : ∀ w : V, ¬ (w ∈ s(u, v) ∧ w ∈ s(u', v')) := by
      rintro w ⟨hw₁, hw₂⟩
      have hmem {a b : V} (hw : w ∈ s(a, b)) : ν w ∈ segment ℝ (ν a) (ν b) := by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      exact Set.disjoint_left.mp hseg (hmem hw₁) (hmem hw₂)
    refine ⟨h, h', hdisj, fun hc ↦ ?_⟩
    obtain ⟨x, hx₁, hx₂⟩ := (hD.edgesCross_mk_iff_segment_inter h h' hdisj).mp hc
    exact Set.disjoint_left.mp hseg hx₁ hx₂

end EdgesCrossAndDisconnected

/-! ### 3. Parabola / Convex Straight-Line Drawings -/

section ParabolaDrawing

variable {V : Type*}

/-- Point `(t, t²)` on the standard parabola in `EuclideanSpace ℝ (Fin 2)`. -/
def parabolaPoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t ^ 2]

/-- Definitional expansion of `SimpleGraph.parabolaPoint`. -/
theorem parabolaPoint_def (t : ℝ) : parabolaPoint t = WithLp.toLp 2 ![t, t ^ 2] := rfl

@[simp]
theorem parabolaPoint_apply_zero (t : ℝ) : parabolaPoint t 0 = t := rfl

@[simp]
theorem parabolaPoint_apply_one (t : ℝ) : parabolaPoint t 1 = t ^ 2 := rfl

/-- `SimpleGraph.parabolaPoint` is injective. -/
theorem parabolaPoint_injective : Function.Injective parabolaPoint := fun _ _ h ↦ by
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h

/-- No three distinct points on the standard parabola are collinear. -/
theorem notMem_affineSpan_parabolaPoint {a b c : ℝ} (hca : c ≠ a) (hcb : c ≠ b) :
    parabolaPoint c ∉ affineSpan ℝ {parabolaPoint a, parabolaPoint b} := by
  intro hmem
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem with ⟨r, hr⟩
  rw [AffineMap.lineMap_apply_module] at hr
  have hc0 : (1 - r) * a + r * b = c := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hr
  have hc1 : (1 - r) * a ^ 2 + r * b ^ 2 = c ^ 2 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hr
  have hprod : r * (1 - r) * (b - a) ^ 2 = 0 := by
    calc r * (1 - r) * (b - a) ^ 2
        = ((1 - r) * a ^ 2 + r * b ^ 2) - ((1 - r) * a + r * b) ^ 2 := by ring
      _ = c ^ 2 - c ^ 2 := by rw [hc1, hc0]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hprod with hr1 | hba
  · rcases mul_eq_zero.mp hr1 with hr0 | hr_one
    · exact hca (by rw [hr0] at hc0; linarith)
    · exact hcb (by rw [show r = 1 by linarith] at hc0; linarith)
  · exact hcb (by rw [show a = b by linarith [sq_eq_zero_iff.mp hba]] at hc0; linarith)

/-- Any injective real coordinate assignment `f : V → ℝ` induces a straight-line drawing
`parabolaPoint ∘ f` of any simple graph `G` along the standard parabola. -/
theorem isGeneralPositionDrawing_parabolaPoint (G : SimpleGraph V) {f : V → ℝ}
    (hf : Function.Injective f) : G.IsGeneralPositionDrawing (parabolaPoint ∘ f) :=
  ⟨parabolaPoint_injective.comp hf, fun _ _ _ _ hwu hwv ↦
    notMem_affineSpan_parabolaPoint (hf.ne hwu) (hf.ne hwv)⟩

private lemma openSegment_parabolaPoint_inter_of_lt {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ < x₂) (h2 : x₂ < y₁) (h3 : y₁ < y₂) :
    ((openSegment ℝ (parabolaPoint x₁) (parabolaPoint y₁)) ∩
      (openSegment ℝ (parabolaPoint x₂) (parabolaPoint y₂))).Nonempty := by
  let D : ℝ := (x₂ + y₂) - (x₁ + y₁)
  have hD : 0 < D := by dsimp [D]; linarith
  let z : ℝ := (x₂ * y₂ - x₁ * y₁) / D
  have hDz : D * z = x₂ * y₂ - x₁ * y₁ := mul_div_cancel₀ _ hD.ne'
  have hz_gt_x₂ : x₂ < z := by
    have : D * (z - x₂) = (x₂ - x₁) * (y₁ - x₂) := by dsimp [D] at hDz ⊢; linarith
    nlinarith [mul_pos (show 0 < x₂ - x₁ by linarith) (show 0 < y₁ - x₂ by linarith)]
  have hz_lt_y₁ : z < y₁ := by
    have : D * (y₁ - z) = (y₂ - y₁) * (y₁ - x₂) := by dsimp [D] at hDz ⊢; linarith
    nlinarith [mul_pos (show 0 < y₂ - y₁ by linarith) (show 0 < y₁ - x₂ by linarith)]
  have hyx₁ : 0 < y₁ - x₁ := by linarith
  have hyx₂ : 0 < y₂ - x₂ := by linarith
  let s : ℝ := (z - x₁) / (y₁ - x₁)
  let t : ℝ := (z - x₂) / (y₂ - x₂)
  have hcomb_eq : (1 - s) • parabolaPoint x₁ + s • parabolaPoint y₁ =
      (1 - t) • parabolaPoint x₂ + t • parabolaPoint y₂ := by
    have hx₁ : (1 - s) * x₁ + s * y₁ = z := by dsimp [s]; field_simp [hyx₁.ne']; ring
    have hx₂ : (1 - t) * x₂ + t * y₂ = z := by dsimp [t]; field_simp [hyx₂.ne']; ring
    ext i; fin_cases i
    · simp [hx₁, hx₂]
    · simp only [Fin.mk_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        parabolaPoint_apply_one, smul_eq_mul]
      have hy₁ : (1 - s) * x₁ ^ 2 + s * y₁ ^ 2 = (x₁ + y₁) * z - x₁ * y₁ := by rw [← hx₁]; ring
      have hy₂ : (1 - t) * x₂ ^ 2 + t * y₂ ^ 2 = (x₂ + y₂) * z - x₂ * y₂ := by rw [← hx₂]; ring
      dsimp [D] at hDz; linarith
  refine ⟨(1 - s) • parabolaPoint x₁ + s • parabolaPoint y₁,
    ⟨1 - s, s, ?_, div_pos (by linarith) hyx₁, sub_add_cancel 1 s, rfl⟩,
    ⟨1 - t, t, ?_, div_pos (by linarith) hyx₂, sub_add_cancel 1 t, hcomb_eq.symm⟩⟩
  · rw [show 1 - s = (y₁ - z) / (y₁ - x₁) by dsimp [s]; field_simp [hyx₁.ne']; ring]
    exact div_pos (by linarith) hyx₁
  · rw [show 1 - t = (y₂ - z) / (y₂ - x₂) by dsimp [t]; field_simp [hyx₂.ne']; ring]
    exact div_pos (by linarith) hyx₂

private lemma lt_of_openSegment_parabolaPoint_inter {x₁ y₁ x₂ y₂ : ℝ}
    (hxy₁ : x₁ < y₁) (hxy₂ : x₂ < y₂) (hx₁₂ : x₁ < x₂) (hy₁₂ : y₁ ≠ y₂)
    (hint : ((openSegment ℝ (parabolaPoint x₁) (parabolaPoint y₁)) ∩
      (openSegment ℝ (parabolaPoint x₂) (parabolaPoint y₂))).Nonempty) :
    x₁ < x₂ ∧ x₂ < y₁ ∧ y₁ < y₂ := by
  rcases hint with ⟨p, ⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
  set z : ℝ := p 0
  have hz₁ : a₁ * x₁ + b₁ * y₁ = z := by
    simpa [z] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp₁
  have hz₂ : a₂ * x₂ + b₂ * y₂ = z := by
    simpa [z] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp₂
  have hw₁ : a₁ * x₁ ^ 2 + b₁ * y₁ ^ 2 = p 1 := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp₁
  have hw₂ : a₂ * x₂ ^ 2 + b₂ * y₂ ^ 2 = p 1 := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp₂
  have hz_gt_x₂ : x₂ < z := by
    have : a₂ * x₂ + b₂ * x₂ = x₂ := by rw [← add_mul, hab₂, one_mul]
    nlinarith
  have hz_lt_y₁ : z < y₁ := by
    have : a₁ * y₁ + b₁ * y₁ = y₁ := by rw [← add_mul, hab₁, one_mul]
    nlinarith
  have hy₁_eq : p 1 = (x₁ + y₁) * z - x₁ * y₁ := by
    have : a₁ * x₁ ^ 2 + b₁ * y₁ ^ 2 =
        (x₁ + y₁) * (a₁ * x₁ + b₁ * y₁) - (a₁ + b₁) * (x₁ * y₁) := by ring
    rw [← hw₁, this, hz₁, hab₁]; ring
  have hy₂_eq : p 1 = (x₂ + y₂) * z - x₂ * y₂ := by
    have : a₂ * x₂ ^ 2 + b₂ * y₂ ^ 2 =
        (x₂ + y₂) * (a₂ * x₂ + b₂ * y₂) - (a₂ + b₂) * (x₂ * y₂) := by ring
    rw [← hw₂, this, hz₂, hab₂]; ring
  let D : ℝ := (x₂ + y₂) - (x₁ + y₁)
  have hDz : D * z = x₂ * y₂ - x₁ * y₁ := by dsimp [D]; linarith [hy₁_eq.symm.trans hy₂_eq]
  have hD_pos : 0 < D := by
    have hprod : D * (z - x₂) = (x₂ - x₁) * (y₁ - x₂) := by dsimp [D] at hDz ⊢; linarith
    nlinarith [mul_pos (show 0 < x₂ - x₁ by linarith) (show 0 < y₁ - x₂ by linarith)]
  refine ⟨hx₁₂, lt_trans hz_gt_x₂ hz_lt_y₁, lt_of_le_of_ne ?_ hy₁₂⟩
  by_contra hgt
  push Not at hgt
  have hprod : D * (y₁ - z) = (y₂ - y₁) * (y₁ - x₂) := by dsimp [D] at hDz ⊢; linarith
  have hlhs : 0 < D * (y₁ - z) := mul_pos hD_pos (by linarith)
  have hrhs : (y₂ - y₁) * (y₁ - x₂) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

private lemma disjoint_sym2_of_lt_chain {f : V → ℝ} {a b c d : V}
    (h1 : f a < f b) (h2 : f b < f c) (h3 : f c < f d) :
    ∀ w : V, ¬ (w ∈ s(a, c) ∧ w ∈ s(b, d)) := by
  rintro w ⟨hw₁, hw₂⟩
  rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
    have hfeq := congrArg f h <;> linarith

/-- **Parabola crossing criterion**: for an injective coordinate map `f : V → ℝ` and edges
`u₁ v₁` and `u₂ v₂` oriented with `f u₁ < f v₁` and `f u₂ < f v₂`, their chords on the parabola
cross if and only if their `f`-intervals strictly interleave. -/
theorem edgesCross_parabolaPoint_iff {G : SimpleGraph V} {f : V → ℝ}
    (hf : Function.Injective f) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (huv₁ : f u₁ < f v₁) (huv₂ : f u₂ < f v₂) :
    G.EdgesCross (parabolaPoint ∘ f) s(u₁, v₁) s(u₂, v₂) ↔
      (f u₁ < f u₂ ∧ f u₂ < f v₁ ∧ f v₁ < f v₂) ∨
        (f u₂ < f u₁ ∧ f u₁ < f v₂ ∧ f v₂ < f v₁) := by
  rw [(isGeneralPositionDrawing_parabolaPoint G hf).edgesCross_mk_iff h₁ h₂]
  constructor
  · rintro ⟨hdisj, hint⟩
    have hu₁₂ : f u₁ ≠ f u₂ := hf.ne fun h ↦
      hdisj u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
    have hv₁₂ : f v₁ ≠ f v₂ := hf.ne fun h ↦
      hdisj v₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
    rcases lt_or_gt_of_ne hu₁₂ with hlt | hgt
    · exact Or.inl (lt_of_openSegment_parabolaPoint_inter huv₁ huv₂ hlt hv₁₂ hint)
    · exact Or.inr (lt_of_openSegment_parabolaPoint_inter huv₂ huv₁ hgt hv₁₂.symm
        (Set.inter_comm _ _ ▸ hint))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨disjoint_sym2_of_lt_chain h1 h2 h3, openSegment_parabolaPoint_inter_of_lt h1 h2 h3⟩
    · exact ⟨fun w ⟨hw₁, hw₂⟩ ↦ disjoint_sym2_of_lt_chain h1 h2 h3 w ⟨hw₂, hw₁⟩,
        Set.inter_comm _ _ ▸ openSegment_parabolaPoint_inter_of_lt h1 h2 h3⟩

/-- **Parabola disconnectedness criterion**: for an injective coordinate map `f : V → ℝ` and
edges `u₁ v₁` and `u₂ v₂` with `f u₁ < f v₁` and `f u₂ < f v₂`, the two edges are disconnected
in `parabolaPoint ∘ f` if and only if they share no endpoint and their `f`-intervals do not
strictly interleave. -/
theorem edgesDisconnected_parabolaPoint_iff {G : SimpleGraph V} {f : V → ℝ}
    (hf : Function.Injective f) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (huv₁ : f u₁ < f v₁) (huv₂ : f u₂ < f v₂) :
    G.EdgesDisconnected (parabolaPoint ∘ f) s(u₁, v₁) s(u₂, v₂) ↔
      (∀ w : V, ¬ (w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂))) ∧
        ¬ ((f u₁ < f u₂ ∧ f u₂ < f v₁ ∧ f v₁ < f v₂) ∨
          (f u₂ < f u₁ ∧ f u₁ < f v₂ ∧ f v₂ < f v₁)) := by
  rw [edgesDisconnected_iff, edgesCross_parabolaPoint_iff hf h₁ h₂ huv₁ huv₂]
  exact ⟨fun ⟨_, _, hd, hnc⟩ ↦ ⟨hd, hnc⟩, fun ⟨hd, hnc⟩ ↦ ⟨h₁, h₂, hd, hnc⟩⟩

end ParabolaDrawing

/-! ### 4. Two-Parallel-Lines Bipartite Straight-Line Drawings -/

section TwoLineDrawing

variable {V : Type*}

/-- Point `(x, y)` on a horizontal line in `EuclideanSpace ℝ (Fin 2)`. -/
def parallelLinePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional expansion of `SimpleGraph.parallelLinePoint`. -/
theorem parallelLinePoint_def (x y : ℝ) : parallelLinePoint x y = WithLp.toLp 2 ![x, y] := rfl

@[simp]
theorem parallelLinePoint_apply_zero (x y : ℝ) : parallelLinePoint x y 0 = x := rfl

@[simp]
theorem parallelLinePoint_apply_one (x y : ℝ) : parallelLinePoint x y 1 = y := rfl

/-- Bipartite vertex placement sending `A` to the line `y = 1` and `Aᶜ` to the line `y = 0`
with horizontal coordinates given by `f : V → ℝ`. -/
noncomputable def twoLinePlacement (A : Set V) (f : V → ℝ) (v : V) : EuclideanSpace ℝ (Fin 2) := by
  classical exact parallelLinePoint (f v) (if v ∈ A then 1 else 0)

/-- Definitional expansion of `SimpleGraph.twoLinePlacement`. -/
theorem twoLinePlacement_def (A : Set V) (f : V → ℝ) (v : V) [Decidable (v ∈ A)] :
    twoLinePlacement A f v = parallelLinePoint (f v) (if v ∈ A then 1 else 0) := by
  classical unfold twoLinePlacement; by_cases hv : v ∈ A <;> simp [hv]

@[simp]
theorem twoLinePlacement_apply_of_mem {A : Set V} (f : V → ℝ) {v : V} (hv : v ∈ A) :
    twoLinePlacement A f v = parallelLinePoint (f v) 1 := by
  classical simp [twoLinePlacement_def, hv]

@[simp]
theorem twoLinePlacement_apply_of_notMem {A : Set V} (f : V → ℝ) {v : V} (hv : v ∉ A) :
    twoLinePlacement A f v = parallelLinePoint (f v) 0 := by
  classical simp [twoLinePlacement_def, hv]

private lemma notMem_affineSpan_twoLine {A : Set V} {f : V → ℝ}
    (hfA : Set.InjOn f A) (hfAc : Set.InjOn f Aᶜ) {u v w : V}
    (hu : u ∈ A) (hv : v ∉ A) (hwu : w ≠ u) (hwv : w ≠ v) :
    twoLinePlacement A f w ∉ affineSpan ℝ {twoLinePlacement A f u, twoLinePlacement A f v} := by
  intro hmem
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem with ⟨r, hr⟩
  rw [AffineMap.lineMap_apply_module, twoLinePlacement_apply_of_mem f hu,
    twoLinePlacement_apply_of_notMem f hv] at hr
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hr
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hr
  by_cases hw : w ∈ A
  · rw [twoLinePlacement_apply_of_mem f hw] at h0 h1
    have hr0 : r = 0 := by simp at h1; linarith
    simp [hr0] at h0; exact hwu (hfA hw hu h0.symm)
  · rw [twoLinePlacement_apply_of_notMem f hw] at h0 h1
    have hr1 : r = 1 := by simp at h1; linarith
    simp [hr1] at h0; exact hwv (hfAc hw hv h0.symm)

/-- Placing the parts `A` and `Aᶜ` of a bipartite graph on the parallel lines `y = 1` and
`y = 0` via maps injective on each part produces a straight-line drawing. -/
theorem isGeneralPositionDrawing_twoLinePlacement {G : SimpleGraph V} {A : Set V} {f : V → ℝ}
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
    (hfA : Set.InjOn f A) (hfAc : Set.InjOn f Aᶜ) :
    G.IsGeneralPositionDrawing (twoLinePlacement A f) := by
  refine ⟨fun u v h ↦ ?_, fun u v hadj w hwu hwv ↦ ?_⟩
  · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact hfA hu hv (by simpa [twoLinePlacement_apply_of_mem f hu,
        twoLinePlacement_apply_of_mem f hv] using h0)
    · simp [twoLinePlacement_apply_of_mem f hu, twoLinePlacement_apply_of_notMem f hv] at h1
    · simp [twoLinePlacement_apply_of_notMem f hu, twoLinePlacement_apply_of_mem f hv] at h1
    · exact hfAc hu hv (by simpa [twoLinePlacement_apply_of_notMem f hu,
        twoLinePlacement_apply_of_notMem f hv] using h0)
  · rcases hbip hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact notMem_affineSpan_twoLine hfA hfAc hu hv hwu hwv
    · rw [Set.pair_comm]; exact notMem_affineSpan_twoLine hfA hfAc hv hu hwv hwu

/-- **Two-line crossing criterion**: for edges `u₁ v₁` and `u₂ v₂` with `u₁, u₂ ∈ A`,
`v₁, v₂ ∉ A`, and `f u₁ < f u₂`, the edges cross in `twoLinePlacement A f` if and only if
their bottom endpoints are inverted (`f v₂ < f v₁`). -/
theorem edgesCross_twoLinePlacement_iff {G : SimpleGraph V} {A : Set V} {f : V → ℝ}
    {u₁ u₂ v₁ v₂ : V} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hv₁ : v₁ ∉ A) (hv₂ : v₂ ∉ A)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hfu : f u₁ < f u₂) :
    G.EdgesCross (twoLinePlacement A f) s(u₁, v₁) s(u₂, v₂) ↔ f v₂ < f v₁ := by
  rw [edgesCross_mk_iff h₁ h₂]
  have hne : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨he, _⟩
    · exact lt_irrefl _ hfu
    · exact hv₂ (he ▸ hu₁)
  rw [and_iff_right hne]
  constructor
  · rintro ⟨p, ⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
    have hy₁ : a₁ = p 1 := by
      simpa [twoLinePlacement_apply_of_mem f hu₁, twoLinePlacement_apply_of_notMem f hv₁] using
        congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp₁
    have hy₂ : a₂ = p 1 := by
      simpa [twoLinePlacement_apply_of_mem f hu₂, twoLinePlacement_apply_of_notMem f hv₂] using
        congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp₂
    have hx₁ : a₁ * f u₁ + b₁ * f v₁ = p 0 := by
      simpa [twoLinePlacement_apply_of_mem f hu₁, twoLinePlacement_apply_of_notMem f hv₁] using
        congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp₁
    have hx₂ : a₂ * f u₂ + b₂ * f v₂ = p 0 := by
      simpa [twoLinePlacement_apply_of_mem f hu₂, twoLinePlacement_apply_of_notMem f hv₂] using
        congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp₂
    have ha_eq : a₁ = a₂ := hy₁.trans hy₂.symm
    have hb_eq : b₁ = b₂ := by linarith
    have hdiff : b₁ * (f v₁ - f v₂) = a₁ * (f u₂ - f u₁) := by
      rw [ha_eq, hb_eq] at hx₁ ⊢; linarith
    nlinarith [mul_pos ha₁ (show 0 < f u₂ - f u₁ by linarith)]
  · intro hfv
    let du : ℝ := f u₂ - f u₁
    let dv : ℝ := f v₁ - f v₂
    have hsum : 0 < du + dv := by dsimp [du, dv]; linarith
    let a : ℝ := dv / (du + dv)
    let b : ℝ := du / (du + dv)
    have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, add_comm, div_self hsum.ne']
    have hcomb : a • twoLinePlacement A f u₁ + b • twoLinePlacement A f v₁ =
        a • twoLinePlacement A f u₂ + b • twoLinePlacement A f v₂ := by
      rw [twoLinePlacement_apply_of_mem f hu₁, twoLinePlacement_apply_of_notMem f hv₁,
        twoLinePlacement_apply_of_mem f hu₂, twoLinePlacement_apply_of_notMem f hv₂]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          parallelLinePoint_apply_zero, smul_eq_mul]
        dsimp [a, b, du, dv]; field_simp [hsum.ne']; ring
      · simp
    exact ⟨a • twoLinePlacement A f u₁ + b • twoLinePlacement A f v₁,
      ⟨a, b, div_pos (by dsimp [dv]; linarith) hsum, div_pos (by dsimp [du]; linarith) hsum,
        hab, rfl⟩,
      ⟨a, b, div_pos (by dsimp [dv]; linarith) hsum, div_pos (by dsimp [du]; linarith) hsum,
        hab, hcomb.symm⟩⟩

/-- **Two-line disconnectedness criterion**: assuming `f` is injective on `Aᶜ`, edges
`u₁ v₁` and `u₂ v₂` with `u₁, u₂ ∈ A`, `v₁, v₂ ∉ A`, and `f u₁ < f u₂` are disconnected in
`twoLinePlacement A f` if and only if their bottom endpoints preserve order (`f v₁ < f v₂`). -/
theorem edgesDisconnected_twoLinePlacement_iff {G : SimpleGraph V} {A : Set V} {f : V → ℝ}
    (hfAc : Set.InjOn f Aᶜ) {u₁ u₂ v₁ v₂ : V}
    (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hv₁ : v₁ ∉ A) (hv₂ : v₂ ∉ A)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hfu : f u₁ < f u₂) :
    G.EdgesDisconnected (twoLinePlacement A f) s(u₁, v₁) s(u₂, v₂) ↔ f v₁ < f v₂ := by
  rw [edgesDisconnected_iff, edgesCross_twoLinePlacement_iff hu₁ hu₂ hv₁ hv₂ h₁ h₂ hfu]
  constructor
  · rintro ⟨_, _, hdisj, hnc⟩
    refine lt_of_le_of_ne (not_lt.mp hnc) fun heq ↦
      hdisj v₁ ⟨Sym2.mem_mk_right _ _, hfAc hv₁ hv₂ heq ▸ Sym2.mem_mk_right _ _⟩
  · intro hfv
    refine ⟨h₁, h₂, fun w ⟨hw₁, hw₂⟩ ↦ ?_, not_lt.mpr hfv.le⟩
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
    · exact lt_irrefl _ (h ▸ hfu)
    · exact hv₂ (h ▸ hu₁)
    · exact hv₁ (h.symm ▸ hu₂)
    · exact lt_irrefl _ (h ▸ hfv)

end TwoLineDrawing

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma fin4_cast_injective : Function.Injective (fun i : Fin 4 ↦ (i.val : ℝ)) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_injective h)

private lemma fin2_sum_injOn_compl :
    Set.InjOn (Sum.elim (fun i : Fin 2 ↦ (i.val : ℝ)) (fun j : Fin 2 ↦ (j.val : ℝ)))
      (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2))ᶜ := by
  rintro (_ | i) hi (_ | j) hj h
  · exact absurd ⟨_, rfl⟩ hi
  · exact absurd ⟨_, rfl⟩ hi
  · exact absurd ⟨_, rfl⟩ hj
  · exact congrArg Sum.inr (Fin.ext (by simpa using h))

/-- Concrete straight-line drawing of `K_4` (`completeGraph (Fin 4)`) along the parabola. -/
theorem isGeneralPositionDrawing_completeGraph_fin4_parabola :
    (completeGraph (Fin 4)).IsGeneralPositionDrawing
      (parabolaPoint ∘ fun i : Fin 4 ↦ (i.val : ℝ)) :=
  isGeneralPositionDrawing_parabolaPoint (completeGraph (Fin 4)) fin4_cast_injective

/-- Concrete non-vacuity witness on `K_4`: in the parabola drawing, diagonal edges `s(0, 2)` and
`s(1, 3)` cross while opposite edges `s(0, 1)` and `s(2, 3)` are disconnected. -/
theorem exists_completeGraph_fin4_parabola_witness :
    ∃ ν : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (completeGraph (Fin 4)).IsGeneralPositionDrawing ν ∧
        (completeGraph (Fin 4)).EdgesCross ν s(0, 2) s(1, 3) ∧
        (completeGraph (Fin 4)).EdgesDisconnected ν s(0, 1) s(2, 3) := by
  let f : Fin 4 → ℝ := fun i ↦ (i.val : ℝ)
  refine ⟨parabolaPoint ∘ f, isGeneralPositionDrawing_completeGraph_fin4_parabola, ?_, ?_⟩
  · rw [edgesCross_parabolaPoint_iff fin4_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    left; norm_num [f]
  · rw [edgesDisconnected_parabolaPoint_iff fin4_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    refine ⟨fun w ⟨hw₁, hw₂⟩ ↦ ?_, by norm_num [f]⟩
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
      exact absurd h (by decide)

/-- Concrete straight-line drawing of `K_{2,2}` (`completeBipartiteGraph (Fin 2) (Fin 2)`)
on two parallel lines `y = 1` and `y = 0`. -/
theorem isGeneralPositionDrawing_completeBipartiteGraph_fin2_twoLine :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsGeneralPositionDrawing
      (twoLinePlacement (Set.range Sum.inl)
        (Sum.elim (fun i : Fin 2 ↦ (i.val : ℝ)) (fun j : Fin 2 ↦ (j.val : ℝ)))) := by
  refine isGeneralPositionDrawing_twoLinePlacement ?_ ?_ fin2_sum_injOn_compl
  · rintro (i | _) (i' | _) h
    · simp at h
    · exact Or.inl ⟨⟨i, rfl⟩, by simp⟩
    · exact Or.inr ⟨by simp, ⟨i', rfl⟩⟩
    · simp at h
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg Sum.inl (Fin.ext (by simpa using h))

/-- Concrete non-vacuity witness on `K_{2,2}`: in the two-parallel-lines placement,
`s(.inl 0, .inr 1)` and `s(.inl 1, .inr 0)` cross while `s(.inl 0, .inr 0)` and
`s(.inl 1, .inr 1)` are disconnected. -/
theorem exists_completeBipartiteGraph_fin2_twoLine_witness :
    ∃ ν : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2),
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsGeneralPositionDrawing ν ∧
        (completeBipartiteGraph (Fin 2) (Fin 2)).EdgesCross ν
          s(.inl 0, .inr 1) s(.inl 1, .inr 0) ∧
        (completeBipartiteGraph (Fin 2) (Fin 2)).EdgesDisconnected ν
          s(.inl 0, .inr 0) s(.inl 1, .inr 1) := by
  let A : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
  let f : Fin 2 ⊕ Fin 2 → ℝ :=
    Sum.elim (fun i : Fin 2 ↦ (i.val : ℝ)) (fun j : Fin 2 ↦ (j.val : ℝ))
  refine ⟨twoLinePlacement A f, isGeneralPositionDrawing_completeBipartiteGraph_fin2_twoLine,
    ?_, ?_⟩
  · rw [edgesCross_twoLinePlacement_iff (⟨0, rfl⟩ : Sum.inl 0 ∈ A) (⟨1, rfl⟩ : Sum.inl 1 ∈ A)
      (by simp [A]) (by simp [A]) (by simp) (by simp) (by norm_num [f])]
    norm_num [f]
  · rw [edgesDisconnected_twoLinePlacement_iff fin2_sum_injOn_compl (⟨0, rfl⟩ : Sum.inl 0 ∈ A)
      (⟨1, rfl⟩ : Sum.inl 1 ∈ A) (by simp) (by simp) (by simp) (by simp)
      (by norm_num [f])]
    norm_num [f]

/-- Sharpness witness showing that vertex injectivity alone does not force crossing edges to be
vertex-disjoint: placing `0, 1, 2` collinearly at `(0, 0), (1, 0), (2, 0)` in `K_3` gives an
injective placement in which the incident edges `s(0, 2)` and `s(1, 2)` satisfy `EdgesCross`. -/
theorem exists_collinear_incident_edgesCross :
    ∃ ν : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Function.Injective ν ∧
        (completeGraph (Fin 3)).EdgesCross ν s(0, 2) s(1, 2) ∧
        (2 : Fin 3) ∈ s(0, 2) ∧ (2 : Fin 3) ∈ s(1, 2) := by
  let ν : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ parallelLinePoint (i.val : ℝ) 0
  refine ⟨ν, fun i j h ↦ Fin.ext
      (by simpa [ν] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h),
    ?_, Sym2.mem_mk_right 0 2, Sym2.mem_mk_right 1 2⟩
  rw [edgesCross_mk_iff (by decide) (by decide)]
  refine ⟨by decide, ⟨parallelLinePoint (3 / 2) 0,
    ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩⟩
  · ext k; fin_cases k
    · simp [ν]; norm_num
    · simp [ν]
  · ext k; fin_cases k
    · simp [ν]; norm_num
    · simp [ν]

end Witnesses

end SimpleGraph
