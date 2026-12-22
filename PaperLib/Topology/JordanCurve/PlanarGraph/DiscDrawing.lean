module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.CircleMap

import PaperLib.Topology.JordanCurve.ArcCrossing
import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Topological Closed-Disc Drawings and Boundary-Ordered Planarity

This module develops topological drawings of undirected simple graphs `G : SimpleGraph V` inside the
closed unit disc `Metric.closedBall (0 : ℂ) 1` with prescribed cyclic boundary vertex sequences on
`Metric.sphere (0 : ℂ) 1`:

1. **Closed-disc and boundary-ordered drawings**:
   - `PaperLib.SimpleGraph.IsClosedDiscDrawing G ν γ`: a planar drawing (`G.IsPlanarDrawing ν γ`)
     whose vertices `ν u` and closed edge traces `Set.range (γ h)` lie inside
     `Metric.closedBall (0 : ℂ) 1`;
   - `PaperLib.SimpleGraph.IsBoundaryDiscDrawing G B ν γ`: a closed-disc drawing together with an
     explicit cyclic witness `L : List Circle` (`PaperLib.Circle.IsStrictCyclicList L`) realizing
     `B.map ν` on the boundary circle `Metric.sphere (0 : ℂ) 1`;
   - `PaperLib.SimpleGraph.HasBoundaryDiscDrawing G B`: existential boundary-ordered disc
     planarity.
2. **Permanence and cyclic symmetries**:
   transport of closed-disc drawings along ambient homeomorphisms preserving `closedBall 0 1`
   (`PaperLib.SimpleGraph.IsClosedDiscDrawing.map_homeomorph`), underlying planarity
   (`PaperLib.SimpleGraph.HasBoundaryDiscDrawing.isTopologicallyPlanar`), monotonicity in `G`,
   restriction to boundary sublists `List.Sublist`, pullback along `Copy H G` and `H ≃g G`,
   invariance under cyclic rotation `B.rotate n` and boundary reversal `B.reverse` (via complex
   conjugation `starRingEnd ℂ`), base drawings of empty (`⊥`) graphs, and exact boundary placement
   on any given `L : List Circle` via `PaperLib.Circle.exists_homeomorph_norm_eq_map_cyclicList`.
3. **Alternating-walk crossing obstruction**:
   if `G` admits a boundary-ordered disc drawing with `[a, b, c, d]` as a sublist of `B`, then no
   walk from `a` to `c` can be vertex-disjoint from a walk from `b` to `d`
   (`PaperLib.SimpleGraph.IsBoundaryDiscDrawing.not_disjoint_walks_of_sublist`,
   `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.not_disjoint_walks_of_sublist`), proved via
   `TauCeti.IsJordanCurve.exists_eq_of_curveSeparates_of_subset_filledHull`.
4. **Explicit `Fin 4` witnesses**:
   straight-line boundary-disc drawing of $K_4$ minus one diagonal (`0 ~ 2`) on `[0, 1, 2, 3]`,
   contrasted with the impossibility of drawing $K_4$ in the disc with boundary `[0, 1, 2, 3]`.

## Main declarations

- `PaperLib.SimpleGraph.IsClosedDiscDrawing`, `PaperLib.SimpleGraph.isClosedDiscDrawing_def`,
  `PaperLib.SimpleGraph.isClosedDiscDrawing_iff`,
  `PaperLib.SimpleGraph.IsClosedDiscDrawing.isPlanarDrawing`,
  `PaperLib.SimpleGraph.IsClosedDiscDrawing.vertex_mem_closedBall`,
  `PaperLib.SimpleGraph.IsClosedDiscDrawing.range_subset_closedBall`,
  `PaperLib.SimpleGraph.IsClosedDiscDrawing.walkPath_range_subset_closedBall`,
  `PaperLib.SimpleGraph.IsClosedDiscDrawing.map_homeomorph`
- `PaperLib.SimpleGraph.IsBoundaryDiscDrawing`,
  `PaperLib.SimpleGraph.isBoundaryDiscDrawing_def`,
  `PaperLib.SimpleGraph.isBoundaryDiscDrawing_iff`, `PaperLib.SimpleGraph.HasBoundaryDiscDrawing`,
  `PaperLib.SimpleGraph.hasBoundaryDiscDrawing_def`,
  `PaperLib.SimpleGraph.hasBoundaryDiscDrawing_iff`
- `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.nodup`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.mono`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.of_sublist`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.rotate`,
  `PaperLib.SimpleGraph.hasBoundaryDiscDrawing_rotate_iff`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.reverse`,
  `PaperLib.SimpleGraph.hasBoundaryDiscDrawing_reverse_iff`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.comap_copy`,
  `PaperLib.SimpleGraph.Iso.hasBoundaryDiscDrawing_iff`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.exists_isBoundaryDiscDrawing_eq`,
  `PaperLib.SimpleGraph.hasBoundaryDiscDrawing_bot_of_nodup`
- `PaperLib.SimpleGraph.IsBoundaryDiscDrawing.not_disjoint_walks_of_sublist`,
  `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.not_disjoint_walks_of_sublist`
- `PaperLib.SimpleGraph.hasBoundaryDiscDrawing_completeGraph_deleteEdges_fin4`,
  `PaperLib.SimpleGraph.not_hasBoundaryDiscDrawing_completeGraph_fin4`

## References

* Paul Seymour, *Thomassen's theorem on the two-linkage problem in acyclic digraphs: a shorter
  proof*, arXiv:2409.09758 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph Complex Function Metric Set

/-! ### 1. Closed-disc and boundary-ordered topological drawings -/

section Defs

variable {W V : Type*}

/-- A **closed-disc planar drawing** of `G : SimpleGraph V` in `ℂ` is a topological planar drawing
`G.IsPlanarDrawing ν γ` whose placed vertices `ν u` and closed edge traces `Set.range (γ h)` all
lie inside the closed unit disc `Metric.closedBall (0 : ℂ) 1`. -/
def IsClosedDiscDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsPlanarDrawing ν γ ∧
    (∀ u : V, ν u ∈ closedBall (0 : ℂ) 1) ∧
    ∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h) ⊆ closedBall (0 : ℂ) 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsClosedDiscDrawing`. -/
theorem isClosedDiscDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsClosedDiscDrawing G ν γ ↔
      G.IsPlanarDrawing ν γ ∧
        (∀ u : V, ν u ∈ closedBall (0 : ℂ) 1) ∧
        ∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h) ⊆ closedBall (0 : ℂ) 1 :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsClosedDiscDrawing`. -/
@[grind =]
theorem isClosedDiscDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsClosedDiscDrawing G ν γ ↔
      G.IsPlanarDrawing ν γ ∧
        (∀ u : V, ν u ∈ closedBall (0 : ℂ) 1) ∧
        ∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h) ⊆ closedBall (0 : ℂ) 1 :=
  Iff.rfl

/-- Underlying planar drawing of a closed-disc drawing. -/
theorem IsClosedDiscDrawing.isPlanarDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsClosedDiscDrawing G ν γ) :
    G.IsPlanarDrawing ν γ :=
  hD.1

/-- Every vertex in a closed-disc drawing lies in `Metric.closedBall (0 : ℂ) 1`. -/
theorem IsClosedDiscDrawing.vertex_mem_closedBall {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsClosedDiscDrawing G ν γ)
    (u : V) : ν u ∈ closedBall (0 : ℂ) 1 :=
  hD.2.1 u

/-- Every edge arc in a closed-disc drawing has range inside `Metric.closedBall (0 : ℂ) 1`. -/
theorem IsClosedDiscDrawing.range_subset_closedBall {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsClosedDiscDrawing G ν γ)
    {u v : V} (h : G.Adj u v) : range (γ h) ⊆ closedBall (0 : ℂ) 1 :=
  hD.2.2 h

/-- Along any walk `p : G.Walk u v` in a closed-disc drawing, the concatenated path `walkPath γ p`
stays inside `Metric.closedBall (0 : ℂ) 1`. -/
theorem IsClosedDiscDrawing.walkPath_range_subset_closedBall {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsClosedDiscDrawing G ν γ) :
    ∀ {u v : V} (p : G.Walk u v), range (walkPath γ p) ⊆ closedBall (0 : ℂ) 1
  | u, _, .nil => by
    rw [walkPath_nil, _root_.Path.refl_range, singleton_subset_iff]
    exact hD.vertex_mem_closedBall u
  | _, _, .cons h .nil => by
    rw [walkPath_cons_nil]
    exact hD.range_subset_closedBall h
  | _, _, .cons h (.cons h' q) => by
    rw [walkPath_cons_cons, _root_.Path.trans_range]
    exact union_subset (hD.range_subset_closedBall h)
      (hD.walkPath_range_subset_closedBall (.cons h' q))

/-- A **boundary-ordered closed-disc drawing** of `G : SimpleGraph V` with boundary vertex list
`B : List V` is a closed-disc drawing `(ν, γ)` whose boundary placements `B.map ν` arise from a
strictly counterclockwise list `L : List Circle` (`PaperLib.Circle.IsStrictCyclicList L`) on the
unit circle. -/
def IsBoundaryDiscDrawing (G : SimpleGraph V) (B : List V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  IsClosedDiscDrawing G ν γ ∧
    ∃ L : List Circle,
      PaperLib.Circle.IsStrictCyclicList L ∧ B.map ν = L.map (fun z : Circle ↦ (z : ℂ))

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsBoundaryDiscDrawing`. -/
theorem isBoundaryDiscDrawing_def (G : SimpleGraph V) (B : List V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsBoundaryDiscDrawing G B ν γ ↔
      IsClosedDiscDrawing G ν γ ∧
        ∃ L : List Circle,
          PaperLib.Circle.IsStrictCyclicList L ∧ B.map ν = L.map (fun z : Circle ↦ (z : ℂ)) :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBoundaryDiscDrawing`. -/
@[grind =]
theorem isBoundaryDiscDrawing_iff {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsBoundaryDiscDrawing G B ν γ ↔
      IsClosedDiscDrawing G ν γ ∧
        ∃ L : List Circle,
          PaperLib.Circle.IsStrictCyclicList L ∧ B.map ν = L.map (fun z : Circle ↦ (z : ℂ)) :=
  Iff.rfl

/-- Underlying closed-disc drawing of a boundary-ordered disc drawing. -/
theorem IsBoundaryDiscDrawing.isClosedDiscDrawing {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) : IsClosedDiscDrawing G ν γ :=
  hD.1

/-- Underlying planar drawing of a boundary-ordered disc drawing. -/
theorem IsBoundaryDiscDrawing.isPlanarDrawing {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) : G.IsPlanarDrawing ν γ :=
  hD.1.isPlanarDrawing

/-- Every boundary vertex in `B` is placed on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem IsBoundaryDiscDrawing.vertex_mem_sphere {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) {u : V} (hu : u ∈ B) : ν u ∈ sphere (0 : ℂ) 1 := by
  obtain ⟨L, -, hBL⟩ := hD.2
  have hmem : ν u ∈ L.map (fun z : Circle ↦ (z : ℂ)) := hBL ▸ List.mem_map_of_mem hu
  obtain ⟨z, -, hz⟩ := List.mem_map.mp hmem
  exact hz ▸ z.property

/-- The boundary vertex list `B` of a boundary-ordered disc drawing has no duplicates. -/
theorem IsBoundaryDiscDrawing.nodup {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) : B.Nodup := by
  obtain ⟨L, hL, hBL⟩ := hD.2
  have hmap : (B.map ν).Nodup := by
    rw [hBL]
    exact hL.nodup.map Subtype.val_injective
  exact (List.nodup_map_iff hD.isPlanarDrawing.injective_vertex).mp hmap

/-- Existential predicate: `G` **admits a closed-disc drawing with boundary list `B` in order**. -/
def HasBoundaryDiscDrawing (G : SimpleGraph V) (B : List V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsBoundaryDiscDrawing G B ν γ

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasBoundaryDiscDrawing`. -/
theorem hasBoundaryDiscDrawing_def (G : SimpleGraph V) (B : List V) :
    HasBoundaryDiscDrawing G B ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsBoundaryDiscDrawing G B ν γ :=
  Iff.rfl

/-- Existential characterization of `PaperLib.SimpleGraph.HasBoundaryDiscDrawing`. -/
@[grind =]
theorem hasBoundaryDiscDrawing_iff {G : SimpleGraph V} {B : List V} :
    HasBoundaryDiscDrawing G B ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsBoundaryDiscDrawing G B ν γ :=
  Iff.rfl

/-- Every concrete `IsBoundaryDiscDrawing` witnesses `HasBoundaryDiscDrawing`. -/
theorem IsBoundaryDiscDrawing.hasBoundaryDiscDrawing {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) : HasBoundaryDiscDrawing G B :=
  ⟨ν, γ, hD⟩

/-- Every graph with a boundary-ordered disc drawing is topologically planar. -/
theorem HasBoundaryDiscDrawing.isTopologicallyPlanar {G : SimpleGraph V} {B : List V}
    (h : HasBoundaryDiscDrawing G B) : G.IsTopologicallyPlanar :=
  let ⟨_, _, hD⟩ := h; hD.isPlanarDrawing.isTopologicallyPlanar

/-- If `HasBoundaryDiscDrawing G B`, then `B.Nodup`. -/
theorem HasBoundaryDiscDrawing.nodup {G : SimpleGraph V} {B : List V}
    (h : HasBoundaryDiscDrawing G B) : B.Nodup :=
  let ⟨_, _, hD⟩ := h; hD.nodup

/-! ### 2. Permanence, cyclic symmetries, and boundary normalization -/

/-- Pushing a closed-disc drawing along an ambient homeomorphism `Φ : ℂ ≃ₜ ℂ` that maps
`closedBall 0 1` into `closedBall 0 1` produces a closed-disc drawing. -/
theorem IsClosedDiscDrawing.map_homeomorph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsClosedDiscDrawing G ν γ)
    (Φ : ℂ ≃ₜ ℂ) (hΦ : MapsTo Φ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    IsClosedDiscDrawing G (Φ ∘ ν) (fun _ _ h ↦ (γ h).map Φ.continuous) := by
  refine ⟨hD.isPlanarDrawing.map_homeomorph Φ, fun u ↦ hΦ (hD.vertex_mem_closedBall u), ?_⟩
  rintro u v h _ ⟨t, rfl⟩
  exact hΦ (hD.range_subset_closedBall h (mem_range_self t))

/-- Restricting a boundary-ordered disc drawing to a spanning subgraph `H ≤ G`. -/
theorem IsBoundaryDiscDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) :
    IsBoundaryDiscDrawing H B ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨⟨hD.isPlanarDrawing.mono hle, hD.1.vertex_mem_closedBall,
    fun _ _ h ↦ hD.1.range_subset_closedBall (hle h)⟩, hD.2⟩

/-- Boundary-ordered disc planarity is hereditary with respect to spanning subgraphs `H ≤ G`. -/
theorem HasBoundaryDiscDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {B : List V}
    (h : HasBoundaryDiscDrawing G B) : HasBoundaryDiscDrawing H B :=
  let ⟨_, _, hD⟩ := h; ⟨_, _, hD.mono hle⟩

/-- Any sublist `B'` of `B` inherits `IsBoundaryDiscDrawing`. -/
theorem IsBoundaryDiscDrawing.of_sublist {G : SimpleGraph V} {B' B : List V}
    (hsub : List.Sublist B' B) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) : IsBoundaryDiscDrawing G B' ν γ := by
  refine ⟨hD.1, ?_⟩
  obtain ⟨L, hL, hBL⟩ := hD.2
  let coeC : Circle → ℂ := fun z ↦ (z : ℂ)
  have hsub_map : List.Sublist (B'.map ν) (L.map coeC) := hBL ▸ hsub.map ν
  suffices ∀ {L₀ : List Circle} {C : List ℂ},
      List.Sublist C (L₀.map coeC) →
      ∃ L' : List Circle, List.Sublist L' L₀ ∧ C = L'.map coeC by
    obtain ⟨L', hL'_sub, hL'_eq⟩ := this hsub_map
    exact ⟨L', hL.of_sublist hL'_sub, hL'_eq⟩
  intro L₀ C hC
  induction L₀ generalizing C with
  | nil =>
    simp only [List.map_nil, List.sublist_nil] at hC
    exact ⟨[], List.Sublist.slnil, hC⟩
  | cons z L_tl ih =>
    simp only [List.map_cons] at hC
    cases hC with
    | cons _ hsub' =>
      obtain ⟨L', hL'_sub, hL'_eq⟩ := ih hsub'
      exact ⟨L', hL'_sub.cons z, hL'_eq⟩
    | cons_cons _ hsub' =>
      obtain ⟨L', hL'_sub, hL'_eq⟩ := ih hsub'
      exact ⟨z :: L', hL'_sub.cons_cons z, by simp [hL'_eq]⟩

/-- Boundary-ordered disc planarity is hereditary under `List.Sublist`. -/
theorem HasBoundaryDiscDrawing.of_sublist {G : SimpleGraph V} {B' B : List V}
    (hsub : List.Sublist B' B) (h : HasBoundaryDiscDrawing G B) : HasBoundaryDiscDrawing G B' :=
  let ⟨_, _, hD⟩ := h; ⟨_, _, hD.of_sublist hsub⟩

/-- Pulling a boundary-ordered disc drawing back along a subgraph copy `f : Copy H G`. -/
theorem IsBoundaryDiscDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {B : List W} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G (B.map f) ν γ) :
    IsBoundaryDiscDrawing H B (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) := by
  refine ⟨⟨hD.isPlanarDrawing.comap_copy f, fun u ↦ hD.1.vertex_mem_closedBall (f u),
    fun _ _ h ↦ hD.1.range_subset_closedBall (f.toHom.map_adj h)⟩, ?_⟩
  obtain ⟨L, hL, hBL⟩ := hD.2
  exact ⟨L, hL, by rwa [List.map_map] at hBL⟩

/-- Pulling `HasBoundaryDiscDrawing` back along `f : Copy H G`. -/
theorem HasBoundaryDiscDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {B : List W} (h : HasBoundaryDiscDrawing G (B.map f)) : HasBoundaryDiscDrawing H B :=
  let ⟨_, _, hD⟩ := h; ⟨_, _, hD.comap_copy f⟩

/-- Graph isomorphisms preserve and reflect `HasBoundaryDiscDrawing`. -/
theorem Iso.hasBoundaryDiscDrawing_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    {B : List W} : HasBoundaryDiscDrawing H B ↔ HasBoundaryDiscDrawing G (B.map e) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_copy e.toCopy⟩
  have hmap : (B.map e).map e.symm.toCopy = B := by
    rw [List.map_map]
    convert List.map_id B
    ext x
    exact e.symm_apply_apply x
  have h' : HasBoundaryDiscDrawing H ((B.map e).map e.symm.toCopy) := by
    rwa [hmap]
  exact h'.comap_copy e.symm.toCopy

/-- Cyclic rotation `B.rotate n` preserves `IsBoundaryDiscDrawing`. -/
theorem IsBoundaryDiscDrawing.rotate {G : SimpleGraph V} {B : List V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) (n : ℕ) :
    IsBoundaryDiscDrawing G (B.rotate n) ν γ := by
  obtain ⟨L, hL, hBL⟩ := hD.2
  let coeC : Circle → ℂ := fun z ↦ (z : ℂ)
  refine ⟨hD.1, L.rotate n, (PaperLib.Circle.isStrictCyclicList_rotate L n).mpr hL, ?_⟩
  change (B.rotate n).map ν = (L.rotate n).map coeC
  rw [List.map_rotate, List.map_rotate, hBL]

/-- Cyclic rotation `B.rotate n` preserves `HasBoundaryDiscDrawing`. -/
theorem HasBoundaryDiscDrawing.rotate {G : SimpleGraph V} {B : List V}
    (h : HasBoundaryDiscDrawing G B) (n : ℕ) : HasBoundaryDiscDrawing G (B.rotate n) :=
  let ⟨_, _, hD⟩ := h; ⟨_, _, hD.rotate n⟩

/-- Cyclic rotation `Iff` form for `HasBoundaryDiscDrawing`. -/
@[simp]
theorem hasBoundaryDiscDrawing_rotate_iff {G : SimpleGraph V} (B : List V) (n : ℕ) :
    HasBoundaryDiscDrawing G (B.rotate n) ↔ HasBoundaryDiscDrawing G B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rotate n⟩
  by_cases hlen : B.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hlen
    simpa using h
  · have hrot := h.rotate (B.length - n % B.length)
    rw [List.rotate_rotate, ← List.rotate_mod] at hrot
    have hmod : (n + (B.length - n % B.length)) % B.length = 0 := by
      have hlt : n % B.length < B.length := Nat.mod_lt n (Nat.pos_of_ne_zero hlen)
      have hdiv : B.length * (n / B.length) + n % B.length = n := Nat.div_add_mod n B.length
      have heq : n + (B.length - n % B.length) = B.length * (n / B.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [heq, Nat.mul_mod_right]
    rwa [hmod, List.rotate_zero] at hrot

/-- Reversing the boundary vertex order `B.reverse` preserves `HasBoundaryDiscDrawing` (by
reflecting the plane across the real axis via complex conjugation). -/
theorem HasBoundaryDiscDrawing.reverse {G : SimpleGraph V} {B : List V}
    (h : HasBoundaryDiscDrawing G B) : HasBoundaryDiscDrawing G B.reverse := by
  obtain ⟨ν, γ, hD, L, hL, hBL⟩ := h
  let conjHomeo : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  let coeC : Circle → ℂ := fun z ↦ (z : ℂ)
  have hmaps : MapsTo conjHomeo (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    simpa [conjHomeo] using hz
  refine ⟨conjHomeo ∘ ν, fun _ _ hadj ↦ (γ hadj).map conjHomeo.continuous,
    hD.map_homeomorph conjHomeo hmaps, L.reverse.map (·⁻¹),
    (PaperLib.Circle.isStrictCyclicList_reverse_inv L).mpr hL, ?_⟩
  change B.reverse.map (conjHomeo ∘ ν) = (L.reverse.map (·⁻¹)).map coeC
  calc
    B.reverse.map (conjHomeo ∘ ν)
        = (B.reverse.map ν).map conjHomeo := List.map_map.symm
    _ = (B.map ν).reverse.map conjHomeo := by rw [List.map_reverse]
    _ = (L.map coeC).reverse.map conjHomeo := by rw [hBL]
    _ = L.reverse.map (conjHomeo ∘ coeC) := by rw [← List.map_reverse, List.map_map]
    _ = L.reverse.map (coeC ∘ (·⁻¹)) :=
      List.map_congr_left fun z _ ↦ by
        change (starRingEnd ℂ) (z : ℂ) = ((z⁻¹ : Circle) : ℂ)
        exact (Circle.coe_inv_eq_conj z).symm
    _ = (L.reverse.map (·⁻¹)).map coeC := List.map_map.symm

/-- Boundary reversal `Iff` form for `HasBoundaryDiscDrawing`. -/
@[simp]
theorem hasBoundaryDiscDrawing_reverse_iff {G : SimpleGraph V} (B : List V) :
    HasBoundaryDiscDrawing G B.reverse ↔ HasBoundaryDiscDrawing G B :=
  ⟨fun h ↦ List.reverse_reverse B ▸ h.reverse, fun h ↦ h.reverse⟩

/-- **Boundary normalization**: if `HasBoundaryDiscDrawing G B`, then for any strictly cyclic list
`L : List Circle` of length `B.length`, there exists a closed-disc drawing `(ν, γ)` of `G` with
exact boundary placement `B.map ν = L.map (fun z : Circle ↦ (z : ℂ))`. -/
theorem HasBoundaryDiscDrawing.exists_isBoundaryDiscDrawing_eq {G : SimpleGraph V} {B : List V}
    (h : HasBoundaryDiscDrawing G B) {L : List Circle} (hL : PaperLib.Circle.IsStrictCyclicList L)
    (hlen : B.length = L.length) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsClosedDiscDrawing G ν γ ∧ B.map ν = L.map (fun z : Circle ↦ (z : ℂ)) := by
  obtain ⟨ν₀, γ₀, hD₀, L₀, hL₀, hBL₀⟩ := h
  let coeC : Circle → ℂ := fun z ↦ (z : ℂ)
  have hlen₀ : L₀.length = L.length := by
    have h1 := congrArg List.length hBL₀
    simp only [List.length_map] at h1
    omega
  obtain ⟨Φ, hΦ_norm, hΦ_list⟩ :=
    PaperLib.Circle.exists_homeomorph_norm_eq_map_cyclicList hL₀ hL hlen₀
  have hmaps : MapsTo Φ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz ⊢
    exact (hΦ_norm z).le.trans hz
  refine ⟨Φ ∘ ν₀, fun _ _ hadj ↦ (γ₀ hadj).map Φ.continuous,
    hD₀.map_homeomorph Φ hmaps, ?_⟩
  change B.map (Φ ∘ ν₀) = L.map coeC
  calc
    B.map (Φ ∘ ν₀) = (B.map ν₀).map Φ := List.map_map.symm
    _ = (L₀.map coeC).map Φ := by rw [hBL₀]
    _ = L₀.map (fun z : Circle ↦ Φ (z : ℂ)) := by rw [List.map_map]; rfl
    _ = L.map coeC := hΦ_list

/-- On a finite vertex type `V`, the empty graph `⊥` admits a boundary-ordered disc drawing with
boundary `B` whenever `B.Nodup`. -/
theorem hasBoundaryDiscDrawing_bot_of_nodup [Finite V] {B : List V} (hB : B.Nodup) :
    HasBoundaryDiscDrawing (⊥ : SimpleGraph V) B := by
  classical
  cases nonempty_fintype V
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n := B.length
  let θ : Fin n → ℝ := fun i ↦ (2 * Real.pi) * ((i : ℝ) / ((n : ℝ) + 1))
  have hθ_mono : StrictMono θ := by
    intro i j hij
    dsimp only [θ]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hpos)
      Real.two_pi_pos
  have hθ_rng : ∀ i : Fin n, θ i ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := fun i ↦ by
    dsimp only [θ]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hi_lt : (i : ℝ) < (n : ℝ) + 1 := by
      have hi : (i : ℕ) < n := i.isLt
      exact_mod_cast Nat.lt_succ_of_lt hi
    refine ⟨mul_nonneg Real.two_pi_pos.le (div_nonneg (Nat.cast_nonneg _) hpos.le), ?_⟩
    rw [zero_add]
    calc
      2 * Real.pi * ((i : ℝ) / ((n : ℝ) + 1)) < 2 * Real.pi * 1 :=
        mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hi_lt) Real.two_pi_pos
      _ = 2 * Real.pi := mul_one _
  let L : List Circle := List.ofFn (fun i : Fin n ↦ Circle.exp (θ i))
  have hL : PaperLib.Circle.IsStrictCyclicList L :=
    PaperLib.Circle.isStrictCyclicList_of_strictMono_exp hθ_mono hθ_rng
  let r : V → ℝ := fun v ↦ ((eV v : ℕ) : ℝ) / ((Fintype.card V : ℝ) + 2)
  let ν : V → ℂ := fun v ↦
    if hv : v ∈ B then
      (Circle.exp (θ ⟨B.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩) : ℂ)
    else
      (r v : ℂ)
  have hν_norm_lt {v : V} (hv : v ∉ B) : ‖ν v‖ < 1 := by
    simp only [ν, hv, dite_false]
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) + 2 := by positivity
    have hlt : ((eV v : ℕ) : ℝ) < (Fintype.card V : ℝ) + 2 := by
      have he : (eV v : ℕ) < Fintype.card V := (eV v).isLt
      exact_mod_cast (he.trans (by omega))
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]
    exact (div_lt_one hpos).mpr hlt
  have hν_inj : Injective ν := by
    intro u v huv
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · simp only [ν, hu, hv, dite_true] at huv
      have hcexp : Circle.exp (θ ⟨B.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩) =
          Circle.exp (θ ⟨B.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩) := Subtype.ext huv
      have hfin := hθ_mono.injective
        (Circle.exp_injOn_Ico (by linarith [Real.two_pi_pos]) (hθ_rng _) (hθ_rng _) hcexp)
      have hidx : B.idxOf u = B.idxOf v := congrArg Fin.val hfin
      exact (List.idxOf_inj (l := B) hu).mp hidx
    · exfalso
      have hu1 : ‖ν u‖ = 1 := by simp [ν, hu]
      exact (hν_norm_lt hv).ne (huv ▸ hu1)
    · exfalso
      have hv1 : ‖ν v‖ = 1 := by simp [ν, hv]
      exact (hν_norm_lt hu).ne (huv.symm ▸ hv1)
    · simp only [ν, hu, hv, dite_false] at huv
      have hr : r u = r v := Complex.ofReal_inj.mp huv
      have hpos : ((Fintype.card V : ℝ) + 2) ≠ 0 := by positivity
      have hcast : ((eV u : ℕ) : ℝ) = ((eV v : ℕ) : ℝ) := (div_left_inj₀ hpos).mp hr
      exact eV.injective (Fin.ext (Nat.cast_injective hcast))
  have hν_ball : ∀ v : V, ν v ∈ closedBall (0 : ℂ) 1 := fun v ↦ by
    rw [mem_closedBall_zero_iff]
    by_cases hv : v ∈ B
    · simp [ν, hv]
    · exact (hν_norm_lt hv).le
  have hplan : (⊥ : SimpleGraph V).IsPlanarDrawing ν (fun _ _ h ↦ h.elim) :=
    isPlanarDrawing_iff.mpr ⟨hν_inj, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim,
      fun _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim⟩
  refine ⟨ν, fun _ _ h ↦ h.elim, ⟨isClosedDiscDrawing_iff.mpr
    ⟨hplan, hν_ball, fun _ _ h ↦ h.elim⟩, L, hL, ?_⟩⟩
  refine List.ext_getElem (by simp [L, n]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < B.length := by simpa using hi₁
  have hmem : B[i] ∈ B := List.getElem_mem hi
  have hidx : B.idxOf B[i] = i := List.Nodup.idxOf_getElem hB i hi
  simp [L, ν, hmem, hidx]

end Defs

/-! ### 3. Alternating-walk crossing obstruction -/

section AlternatingWalks

variable {V : Type*}

private lemma mem_walk_support_of_mem_walkPath_range {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ∀ {u v : V} (p : G.Walk u v) {x : V}, ν x ∈ range (walkPath γ p) → x ∈ p.support
  | _, _, .nil, _, hx => by
    rw [walkPath_nil, _root_.Path.refl_range, mem_singleton_iff] at hx
    simpa using hD.injective_vertex hx
  | u, v, .cons h .nil, x, hx => by
    rw [walkPath_cons_nil] at hx
    by_cases hxu : x = u
    · simp [hxu]
    · by_cases hxv : x = v
      · simp [hxv]
      · exact (hD.vertex_notMem_range h hxu hxv hx).elim
  | u, _, .cons (v := w) h (.cons h' q), x, hx => by
    rw [walkPath_cons_cons, _root_.Path.trans_range, mem_union] at hx
    rcases hx with hx1 | hx2
    · by_cases hxu : x = u
      · simp [hxu]
      · by_cases hxw : x = w
        · simp [hxw]
        · exact (hD.vertex_notMem_range h hxu hxw hx1).elim
    · exact List.mem_cons_of_mem u (mem_walk_support_of_mem_walkPath_range hD (.cons h' q) hx2)

private lemma exists_shared_vertex_two_edges {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b c d : V} (h₁ : G.Adj a b) (h₂ : G.Adj c d) {z : ℂ}
    (hz₁ : z ∈ range (γ h₁)) (hz₂ : z ∈ range (γ h₂)) :
    ∃ x : V, (x = a ∨ x = b) ∧ (x = c ∨ x = d) := by
  by_cases heq : s(a, b) = s(c, d)
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨a, Or.inl rfl, Or.inr rfl⟩
  · obtain ⟨rfl | rfl, heq' | heq'⟩ := hD.endpoints_of_mem_inter_range h₁ h₂ heq hz₁ hz₂
    · exact ⟨a, Or.inl rfl, Or.inl (hD.injective_vertex heq')⟩
    · exact ⟨a, Or.inl rfl, Or.inr (hD.injective_vertex heq')⟩
    · exact ⟨b, Or.inr rfl, Or.inl (hD.injective_vertex heq')⟩
    · exact ⟨b, Or.inr rfl, Or.inr (hD.injective_vertex heq')⟩

private lemma exists_shared_vertex_edge_walk {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} (h₁ : G.Adj a b) :
    ∀ {u₂ v₂ : V} (q : G.Walk u₂ v₂) {z : ℂ},
      z ∈ range (γ h₁) → z ∈ range (walkPath γ q) →
      ∃ x : V, (x = a ∨ x = b) ∧ x ∈ q.support
  | u₂, _, .nil, z, hz₁, hz₂ => by
    rw [walkPath_nil, _root_.Path.refl_range, mem_singleton_iff] at hz₂
    subst hz₂
    have hmem := mem_walk_support_of_mem_walkPath_range hD (.cons h₁ .nil)
      (by simpa [walkPath_cons_nil] using hz₁)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    exact ⟨u₂, hmem, Walk.start_mem_support _⟩
  | _, _, .cons h₂ .nil, _, hz₁, hz₂ => by
    rw [walkPath_cons_nil] at hz₂
    obtain ⟨x, hx₁, hx₂⟩ := exists_shared_vertex_two_edges hD h₁ h₂ hz₁ hz₂
    refine ⟨x, hx₁, ?_⟩
    rcases hx₂ with rfl | rfl <;> simp
  | u₂, _, .cons h₂ (.cons h₂' q'), _, hz₁, hz₂ => by
    rw [walkPath_cons_cons, _root_.Path.trans_range, mem_union] at hz₂
    rcases hz₂ with hz₂ | hz₂
    · obtain ⟨x, hx₁, hx₂⟩ := exists_shared_vertex_two_edges hD h₁ h₂ hz₁ hz₂
      refine ⟨x, hx₁, ?_⟩
      rcases hx₂ with rfl | rfl <;> simp
    · obtain ⟨x, hx₁, hx₂⟩ := exists_shared_vertex_edge_walk hD h₁ (.cons h₂' q') hz₁ hz₂
      exact ⟨x, hx₁, List.mem_cons_of_mem u₂ hx₂⟩

private lemma exists_shared_vertex_of_walkPath_eq {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ∀ {u₁ v₁ : V} (p : G.Walk u₁ v₁) {u₂ v₂ : V} (q : G.Walk u₂ v₂) {z : ℂ},
      z ∈ range (walkPath γ p) → z ∈ range (walkPath γ q) →
      ∃ x : V, x ∈ p.support ∧ x ∈ q.support
  | u₁, _, .nil, _, _, q, z, hz₁, hz₂ => by
    rw [walkPath_nil, _root_.Path.refl_range, mem_singleton_iff] at hz₁
    subst hz₁
    exact ⟨u₁, Walk.start_mem_support _, mem_walk_support_of_mem_walkPath_range hD q hz₂⟩
  | _, _, .cons h₁ .nil, _, _, q, _, hz₁, hz₂ => by
    rw [walkPath_cons_nil] at hz₁
    obtain ⟨x, hx₁, hx₂⟩ := exists_shared_vertex_edge_walk hD h₁ q hz₁ hz₂
    refine ⟨x, ?_, hx₂⟩
    rcases hx₁ with rfl | rfl <;> simp
  | u₁, _, .cons h₁ (.cons h₁' p'), _, _, q, _, hz₁, hz₂ => by
    rw [walkPath_cons_cons, _root_.Path.trans_range, mem_union] at hz₁
    rcases hz₁ with hz₁ | hz₁
    · obtain ⟨x, hx₁, hx₂⟩ := exists_shared_vertex_edge_walk hD h₁ q hz₁ hz₂
      refine ⟨x, ?_, hx₂⟩
      rcases hx₁ with rfl | rfl <;> simp
    · obtain ⟨x, hx₁, hx₂⟩ := exists_shared_vertex_of_walkPath_eq hD (.cons h₁' p') q hz₁ hz₂
      exact ⟨x, List.mem_cons_of_mem u₁ hx₁, hx₂⟩

/-- **Alternating-walk crossing obstruction (concrete drawing form)**: if `(ν, γ)` is a
boundary-ordered closed-disc drawing of `G` with `[a, b, c, d]` a sublist of `B`, then any walk
`p : G.Walk a c` and any walk `q : G.Walk b d` share at least one vertex (`¬ p.support.Disjoint
q.support`). -/
theorem IsBoundaryDiscDrawing.not_disjoint_walks_of_sublist {G : SimpleGraph V} {B : List V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsBoundaryDiscDrawing G B ν γ) {a b c d : V} (hsub : List.Sublist [a, b, c, d] B)
    (p : G.Walk a c) (q : G.Walk b d) : ¬ List.Disjoint p.support q.support := by
  have hD4 := hD.of_sublist hsub
  obtain ⟨L, hL, hmap⟩ := hD4.2
  have hlen : L.length = 4 := by
    have hl := congrArg List.length hmap
    simpa using hl.symm
  obtain ⟨z₀, z₁, z₂, z₃, rfl⟩ : ∃ z₀ z₁ z₂ z₃ : Circle, L = [z₀, z₁, z₂, z₃] := by
    rcases L with _ | ⟨z₀, _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | _⟩⟩⟩⟩ <;> simp at hlen
    exact ⟨z₀, z₁, z₂, z₃, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
  rcases hmap with ⟨ha, hb, hc, hd⟩
  have hsep_circ : Circle.Separates z₀ z₂ z₁ z₃ :=
    hL.separates_of_sublist (List.Sublist.refl [z₀, z₁, z₂, z₃])
  have hsep_curve : TauCeti.CurveSeparates (sphere (0 : ℂ) 1) (ν a) (ν c) (ν b) (ν d) := by
    rw [ha, hb, hc, hd]
    have heq := TauCeti.curveSeparates_iff_circleSeparates Circle.homeomorphSphere.symm
      z₀.property z₂.property z₁.property z₃.property
    have hsymm (z : Circle) : Circle.homeomorphSphere.symm ⟨(z : ℂ), z.property⟩ = z := by ext; simp
    rw [hsymm z₀, hsymm z₂, hsymm z₁, hsymm z₃] at heq
    exact heq.mpr hsep_circ
  have hp_sub : range (walkPath γ p) ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) := by
    rw [TauCeti.filledHull_sphere 0 zero_le_one]
    exact hD.1.walkPath_range_subset_closedBall p
  have hq_sub : range (walkPath γ q) ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) := by
    rw [TauCeti.filledHull_sphere 0 zero_le_one]
    exact hD.1.walkPath_range_subset_closedBall q
  obtain ⟨s, t, hst⟩ :=
    (TauCeti.isJordanCurve_sphere 0 one_pos).exists_eq_of_curveSeparates_of_subset_filledHull
      hsep_curve hp_sub hq_sub
  obtain ⟨x, hxp, hxq⟩ := exists_shared_vertex_of_walkPath_eq hD.isPlanarDrawing p q
    (mem_range_self s) ⟨t, hst.symm⟩
  exact fun hdisj ↦ hdisj hxp hxq

/-- **Alternating-walk crossing obstruction**: if `HasBoundaryDiscDrawing G B` and `[a, b, c, d]`
is a sublist of `B`, then no walk from `a` to `c` is vertex-disjoint from a walk from `b` to `d`. -/
theorem HasBoundaryDiscDrawing.not_disjoint_walks_of_sublist {G : SimpleGraph V} {B : List V}
    (h : HasBoundaryDiscDrawing G B) {a b c d : V} (hsub : List.Sublist [a, b, c, d] B)
    (p : G.Walk a c) (q : G.Walk b d) : ¬ List.Disjoint p.support q.support :=
  let ⟨_, _, hD⟩ := h; hD.not_disjoint_walks_of_sublist hsub p q

end AlternatingWalks

/-! ### 4. Explicit `Fin 4` boundary-disc witnesses -/

section Witnesses

private lemma circle_exp_pi_div_two_coe :
    ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp

private lemma circle_exp_neg_pi_div_two_coe :
    ((Circle.exp (-Real.pi / 2) : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, neg_div]
  simp

private lemma segment_mem_closedBall {x y : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) 1)
    (hy : y ∈ Metric.closedBall (0 : ℂ) 1) (t : unitInterval) :
    _root_.Path.segment x y t ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hx hy ⊢
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  calc
    ‖(1 - (t : ℝ)) • x + (t : ℝ) • y‖
        ≤ ‖(1 - (t : ℝ)) • x‖ + ‖(t : ℝ) • y‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by nlinarith
    _ = 1 := by ring

private def fin4CircleVertex : Fin 4 → ℂ
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | 3 => -Complex.I

private lemma fin4CircleVertex_re_im (i : Fin 4) :
    (fin4CircleVertex i).re = (match i with | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0) ∧
      (fin4CircleVertex i).im = (match i with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1) := by
  fin_cases i <;> simp [fin4CircleVertex]

private lemma injective_fin4CircleVertex : Injective fin4CircleVertex := by
  intro i j hij
  have hre := (fin4CircleVertex_re_im i).1.symm.trans
    ((congrArg Complex.re hij).trans (fin4CircleVertex_re_im j).1)
  have him := (fin4CircleVertex_re_im i).2.symm.trans
    ((congrArg Complex.im hij).trans (fin4CircleVertex_re_im j).2)
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; linarith)

/-- **Positive `[Nontrivial]` witness**: $K_4$ minus one diagonal (`s(0, 2)`) admits an explicit
straight-chord closed-disc drawing with boundary `[0, 1, 2, 3]` in counterclockwise order. -/
theorem hasBoundaryDiscDrawing_completeGraph_deleteEdges_fin4 :
    HasBoundaryDiscDrawing ((completeGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 2)})
      [0, 1, 2, 3] := by
  let G4 := (completeGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 2)}
  have hcb : ∀ i : Fin 4, fin4CircleVertex i ∈ Metric.closedBall (0 : ℂ) 1 := fun i ↦ by
    fin_cases i <;> simp [fin4CircleVertex]
  have hne_02 {u v : Fin 4} (h : G4.Adj u v) : s(u, v) ≠ s((0 : Fin 4), 2) := by
    rw [deleteEdges_adj, Set.mem_singleton_iff] at h
    exact h.2
  have hplan : G4.IsPlanarDrawing fin4CircleVertex
      (fun u v _ ↦ _root_.Path.segment (fin4CircleVertex u) (fin4CircleVertex v)) := by
    refine isPlanarDrawing_iff.mpr ⟨injective_fin4CircleVertex,
      fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_fin4CircleVertex.ne h.ne),
      fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
    · intro u v h w ⟨t, ht, htw⟩
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      have hne02 : s(u, v) ≠ s((0 : Fin 4), 2) := hne_02 h
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
      have hre : (1 - (t : ℝ)) * (fin4CircleVertex u).re + (t : ℝ) * (fin4CircleVertex v).re =
          (fin4CircleVertex w).re := by simpa using congrArg Complex.re htw
      have him : (1 - (t : ℝ)) * (fin4CircleVertex u).im + (t : ℝ) * (fin4CircleVertex v).im =
          (fin4CircleVertex w).im := by simpa using congrArg Complex.im htw
      rw [(fin4CircleVertex_re_im u).1, (fin4CircleVertex_re_im v).1,
        (fin4CircleVertex_re_im w).1] at hre
      rw [(fin4CircleVertex_re_im u).2, (fin4CircleVertex_re_im v).2,
        (fin4CircleVertex_re_im w).2] at him
      fin_cases u <;> fin_cases v <;>
        first | exact h.ne rfl | exact hne02 (by decide) | (fin_cases w <;> linarith)
    · intro u v u' v' h h' hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
      have hs1 : (s : ℝ) < 1 := hs.2
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      have hne02 : s(u, v) ≠ s((0 : Fin 4), 2) := hne_02 h
      have hne02' : s(u', v') ≠ s((0 : Fin 4), 2) := hne_02 h'
      rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
        AffineMap.lineMap_apply_module] at hst
      have hre : (1 - (t : ℝ)) * (fin4CircleVertex u').re + (t : ℝ) * (fin4CircleVertex v').re =
          (1 - (s : ℝ)) * (fin4CircleVertex u).re + (s : ℝ) * (fin4CircleVertex v).re := by
        simpa using congrArg Complex.re hst
      have him : (1 - (t : ℝ)) * (fin4CircleVertex u').im + (t : ℝ) * (fin4CircleVertex v').im =
          (1 - (s : ℝ)) * (fin4CircleVertex u).im + (s : ℝ) * (fin4CircleVertex v).im := by
        simpa using congrArg Complex.im hst
      rw [(fin4CircleVertex_re_im u).1, (fin4CircleVertex_re_im v).1,
        (fin4CircleVertex_re_im u').1, (fin4CircleVertex_re_im v').1] at hre
      rw [(fin4CircleVertex_re_im u).2, (fin4CircleVertex_re_im v).2,
        (fin4CircleVertex_re_im u').2, (fin4CircleVertex_re_im v').2] at him
      fin_cases u <;> fin_cases v <;>
        first | exact h.ne rfl | exact hne02 (by decide) |
          (fin_cases u' <;> fin_cases v' <;>
            first | exact h'.ne rfl | exact hne02' (by decide) | exact hne (by decide) | linarith)
  have hseg_cb : ∀ ⦃u v : Fin 4⦄, G4.Adj u v →
      Set.range (_root_.Path.segment (fin4CircleVertex u) (fin4CircleVertex v)) ⊆
        Metric.closedBall (0 : ℂ) 1 := by
    rintro u v _ _ ⟨t, rfl⟩
    exact segment_mem_closedBall (hcb u) (hcb v) t
  refine ⟨fin4CircleVertex,
    fun u v _ ↦ _root_.Path.segment (fin4CircleVertex u) (fin4CircleVertex v),
    ⟨isClosedDiscDrawing_iff.mpr ⟨hplan, hcb, hseg_cb⟩,
      [1, Circle.exp (Real.pi / 2), -1, Circle.exp (-Real.pi / 2)],
      PaperLib.Circle.isStrictCyclicList_cardinal, ?_⟩⟩
  simp only [List.map_cons, List.map_nil, fin4CircleVertex, Circle.coe_one, Circle.coe_neg,
    circle_exp_pi_div_two_coe, circle_exp_neg_pi_div_two_coe]

/-- **Negative `[Nontrivial]` witness**: the complete graph $K_4$ (`completeGraph (Fin 4)`), though
planar in `ℂ`, admits no closed-disc drawing with boundary `[0, 1, 2, 3]`. -/
theorem not_hasBoundaryDiscDrawing_completeGraph_fin4 :
    ¬ HasBoundaryDiscDrawing (completeGraph (Fin 4)) [0, 1, 2, 3] := fun hD ↦ by
  let hp : (completeGraph (Fin 4)).Walk 0 2 := Walk.cons (by decide) Walk.nil
  let hq : (completeGraph (Fin 4)).Walk 1 3 := Walk.cons (by decide) Walk.nil
  have hdisj : List.Disjoint hp.support hq.support := by
    simp [hp, hq]
  exact hD.not_disjoint_walks_of_sublist (List.Sublist.refl _) hp hq hdisj

end Witnesses

end SimpleGraph

end PaperLib

end
