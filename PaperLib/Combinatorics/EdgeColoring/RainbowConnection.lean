module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Rainbow Walks, Rainbow-Connected Colorings, and Rainbow Connection Number

This module develops the foundational theory of rainbow walks, rainbow-connected edge colorings,
and the rainbow connection number $\mathrm{rc}(G)$ of simple graphs (`SimpleGraph V`), built
directly on Mathlib's `SimpleGraph.EdgeLabeling` (`G.edgeSet → α`) and `SimpleGraph.Walk`:

1. **Typed walk edge lists (`SimpleGraph.Walk.edgeList`)**: lifts `Walk.edges` into `List G.edgeSet`
   so edge labelings `c : G.EdgeLabeling α` evaluate directly along a walk without totalized
   fallback colors, with full `@[simp]` API for `nil`, `cons`, `copy`, `append`, `concat`,
   `reverse`, `map`, `mapLe`, `takeUntil`, `dropUntil`, `bypass`, and `toPath`.
2. **Rainbow walks (`SimpleGraph.Walk.IsRainbow`)**: a walk `p : G.Walk u v` is rainbow under
   `c : G.EdgeLabeling α` if `(p.edgeList.map (c ·)).Nodup`. Establishes the trail implication,
   closure under reversal, subwalks (`takeUntil`, `dropUntil`, `append` halves), path shortcutting
   (`bypass`, `toPath`), injective color relabeling (`compRight`), and pullback along graph
   homomorphisms (`map`, `mapLe`).
3. **Rainbow-connected edge colorings (`SimpleGraph.IsRainbowConnectedColoring`)**: an edge
   labeling `c : G.EdgeLabeling α` is rainbow-connected if every pair of distinct vertices is
   joined by a rainbow walk (equivalently, every pair of vertices is joined by a rainbow path).
   Establishes connectivity implications, supergraph monotonicity, injective color relabeling,
   isomorphism transport, and subsingleton vacuity.
4. **Rainbow connection number (`SimpleGraph.IsKRainbowConnected`,
   `SimpleGraph.rainbowConnectionNumber`)**: `ℕ∞`-valued infimum
   $\mathrm{rc}(G) = \inf \{k \in \mathbb{N} \mid G \text{ is } k\text{-rainbow-connected}\}$,
   mirroring `SimpleGraph.chromaticNumber` so disconnected graphs cleanly take value `⊤`. Proves
   palette monotonicity, threshold equivalences, subsingleton and disconnected evaluations, finite
   edge-count upper bound $\mathrm{rc}(G) \le |E(G)|$, supergraph antitonicity, isomorphism
   invariance, and the complete-graph characterization $\mathrm{rc}(G) = 1 \iff G = \top$ for
   nontrivial graphs.
5. **Exact evaluations and `[Nontrivial]` witnesses**: exact rainbow connection numbers for $K_2$,
   $K_3$, the $3$-vertex path $P_3$ ($\mathrm{rc}(P_3) = 2$), and the disconnected graph
   $\bot$ on `Fin 2` ($\mathrm{rc}(\bot) = \top$), together with positive and negative witnesses on
   nontrivial carriers.

## Main declarations

- `SimpleGraph.Walk.edgeList`, `SimpleGraph.Walk.edgeList_map_val`,
  `SimpleGraph.Walk.edgeList_toPath_sublist`
- `SimpleGraph.Walk.IsRainbow`, `SimpleGraph.Walk.IsRainbow.isTrail`,
  `SimpleGraph.Walk.IsRainbow.takeUntil`, `SimpleGraph.Walk.IsRainbow.dropUntil`,
  `SimpleGraph.Walk.IsRainbow.toPath`, `SimpleGraph.Walk.IsRainbow.compRight_of_injective`,
  `SimpleGraph.Walk.IsRainbow.mapLe`
- `SimpleGraph.IsRainbowConnectedColoring`,
  `SimpleGraph.isRainbowConnectedColoring_iff_forall`,
  `SimpleGraph.isRainbowConnectedColoring_iff_isPath`,
  `SimpleGraph.IsRainbowConnectedColoring.preconnected`,
  `SimpleGraph.IsRainbowConnectedColoring.connected`,
  `SimpleGraph.IsRainbowConnectedColoring.mono`,
  `SimpleGraph.IsRainbowConnectedColoring.compRight_of_injective`,
  `SimpleGraph.IsRainbowConnectedColoring.of_subsingleton`
- `SimpleGraph.IsKRainbowConnected`, `SimpleGraph.isKRainbowConnected_mono`,
  `SimpleGraph.rainbowConnectionNumber`,
  `SimpleGraph.rainbowConnectionNumber_le_iff_isKRainbowConnected`,
  `SimpleGraph.rainbowConnectionNumber_eq_zero_of_subsingleton`,
  `SimpleGraph.rainbowConnectionNumber_eq_top_of_not_preconnected`,
  `SimpleGraph.rainbowConnectionNumber_ne_top_iff_preconnected`,
  `SimpleGraph.rainbowConnectionNumber_eq_top_iff_not_preconnected`,
  `SimpleGraph.one_le_rainbowConnectionNumber`,
  `SimpleGraph.Connected.one_le_toNat_rainbowConnectionNumber`,
  `SimpleGraph.Preconnected.rainbowConnectionNumber_le_ncard_edgeSet`,
  `SimpleGraph.Connected.rainbowConnectionNumber_le_ncard_edgeSet`,
  `SimpleGraph.rainbowConnectionNumber_anti`, `SimpleGraph.Iso.rainbowConnectionNumber_eq`,
  `SimpleGraph.rainbowConnectionNumber_top_of_nontrivial`,
  `SimpleGraph.rainbowConnectionNumber_eq_one_iff`,
  `SimpleGraph.rainbowConnectionNumber_eq_one_iff_of_nontrivial`
- `SimpleGraph.rainbowConnectionNumber_top_fin_two`,
  `SimpleGraph.rainbowConnectionNumber_top_fin_three`,
  `SimpleGraph.isKRainbowConnected_pathGraph_three_two`,
  `SimpleGraph.not_isKRainbowConnected_pathGraph_three_one`,
  `SimpleGraph.rainbowConnectionNumber_pathGraph_three`,
  `SimpleGraph.rainbowConnectionNumber_bot_fin_two`,
  `SimpleGraph.exists_nontrivial_isRainbowConnectedColoring`,
  `SimpleGraph.exists_nontrivial_not_isRainbowConnectedColoring`,
  `SimpleGraph.exists_nontrivial_walk_isRainbow_separation`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Typed Walk Edge Lists -/

namespace Walk

section EdgeList

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The list of edges of a walk `p : G.Walk u v`, typed in `G.edgeSet` so that an edge labeling
`c : G.EdgeLabeling α` can be mapped directly over `p.edgeList`. -/
def edgeList {u v : V} (p : G.Walk u v) : List G.edgeSet :=
  p.darts.map fun d ↦ ⟨d.edge, d.edge_mem⟩

/-- Definitional expansion of `SimpleGraph.Walk.edgeList`. -/
lemma edgeList_def {u v : V} (p : G.Walk u v) :
    p.edgeList = p.darts.map fun d ↦ ⟨d.edge, d.edge_mem⟩ := rfl

@[simp, grind =]
theorem edgeList_nil {u : V} : (Walk.nil : G.Walk u u).edgeList = [] := rfl

@[simp, grind =]
theorem edgeList_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).edgeList = ⟨s(u, v), h⟩ :: p.edgeList := rfl

@[simp]
theorem edgeList_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edgeList = p.edgeList := by
  subst_vars
  rfl

@[grind =]
theorem edgeList_map_val {u v : V} (p : G.Walk u v) : p.edgeList.map Subtype.val = p.edges := by
  simp [edgeList, edges]

@[simp, grind =]
theorem length_edgeList {u v : V} (p : G.Walk u v) : p.edgeList.length = p.length := by
  simp [edgeList]

@[simp]
theorem edgeList_eq_nil {u v : V} {p : G.Walk u v} : p.edgeList = [] ↔ p.Nil := by
  simp [edgeList]

@[simp]
theorem edgeList_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).edgeList = p.edgeList ++ q.edgeList := by
  simp [edgeList]

@[simp]
theorem edgeList_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).edgeList = p.edgeList.concat ⟨s(v, w), h⟩ := by
  simp [edgeList]

@[simp]
theorem edgeList_reverse {u v : V} (p : G.Walk u v) : p.reverse.edgeList = p.edgeList.reverse := by
  simp only [edgeList, darts_reverse, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ ↦ Subtype.ext ?_
  simp

theorem mem_edgeList_iff {u v : V} {p : G.Walk u v} {e : G.edgeSet} :
    e ∈ p.edgeList ↔ (e : Sym2 V) ∈ p.edges := by
  rw [← edgeList_map_val]
  exact ⟨fun h ↦ List.mem_map_of_mem h, fun h ↦ by
    obtain ⟨e', he', heq⟩ := List.mem_map.mp h
    exact Subtype.ext heq ▸ he'⟩

@[simp]
theorem edgeList_map (f : G →g G') {u v : V} (p : G.Walk u v) :
    (p.map f).edgeList = p.edgeList.map f.mapEdgeSet := by
  simp only [edgeList, darts_map, List.map_map]
  refine List.map_congr_left fun d _ ↦ Subtype.ext ?_
  rfl

theorem edgeList_mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v) :
    (p.mapLe h).edgeList = p.edgeList.map (Hom.ofLE h).mapEdgeSet :=
  edgeList_map (Hom.ofLE h) p

theorem edgeList_takeUntil_prefix [DecidableEq V] {u v w : V} (p : G.Walk v w)
    (h : u ∈ p.support) : (p.takeUntil u h).edgeList <+: p.edgeList :=
  (p.darts_takeUntil_prefix_darts h).map _

theorem edgeList_dropUntil_suffix [DecidableEq V] {u v w : V} (p : G.Walk v w)
    (h : u ∈ p.support) : (p.dropUntil u h).edgeList <:+ p.edgeList :=
  (p.darts_dropUntil_suffix_darts h).map _

open List in
theorem edgeList_bypass_sublist [DecidableEq V] {u v : V} (p : G.Walk u v) :
    p.bypass.edgeList <+ p.edgeList :=
  p.darts_bypass_sublist_darts.map _

open List in
theorem edgeList_toPath_sublist [DecidableEq V] {u v : V} (p : G.Walk u v) :
    (p.toPath : G.Walk u v).edgeList <+ p.edgeList :=
  p.edgeList_bypass_sublist

end EdgeList

/-! ### Rainbow Walks -/

section IsRainbow

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A walk `p : G.Walk u v` is *rainbow* under an edge labeling `c : G.EdgeLabeling α` if the
colors assigned to the edges along `p` are pairwise distinct. -/
def IsRainbow {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) : Prop :=
  (p.edgeList.map (c ·)).Nodup

/-- Definitional expansion of `SimpleGraph.Walk.IsRainbow`. -/
lemma isRainbow_def {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.IsRainbow c = (p.edgeList.map (c ·)).Nodup := rfl

@[grind =]
theorem isRainbow_iff {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α} :
    p.IsRainbow c ↔ (p.edgeList.map (c ·)).Nodup := Iff.rfl

@[simp]
theorem isRainbow_nil {u : V} (c : G.EdgeLabeling α) :
    (Walk.nil : G.Walk u u).IsRainbow c := by
  simp [isRainbow_iff]

@[simp]
theorem isRainbow_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (c : G.EdgeLabeling α) :
    (Walk.cons h p).IsRainbow c ↔ c ⟨s(u, v), h⟩ ∉ p.edgeList.map (c ·) ∧ p.IsRainbow c := by
  simp [isRainbow_iff]

@[simp]
theorem isRainbow_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (c : G.EdgeLabeling α) : (p.copy hu hv).IsRainbow c ↔ p.IsRainbow c := by
  subst_vars
  rfl

theorem isRainbow_toWalk {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    h.toWalk.IsRainbow c := by
  simp [Adj.toWalk, isRainbow_iff]

theorem isRainbow_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (c : G.EdgeLabeling α) :
    (p.append q).IsRainbow c ↔
      p.IsRainbow c ∧ q.IsRainbow c ∧ (p.edgeList.map (c ·)).Disjoint (q.edgeList.map (c ·)) := by
  simp [isRainbow_iff, List.nodup_append']

theorem IsRainbow.of_append_left {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    {c : G.EdgeLabeling α} (h : (p.append q).IsRainbow c) : p.IsRainbow c :=
  ((isRainbow_append p q c).mp h).1

theorem IsRainbow.of_append_right {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    {c : G.EdgeLabeling α} (h : (p.append q).IsRainbow c) : q.IsRainbow c :=
  ((isRainbow_append p q c).mp h).2.1

theorem IsRainbow.reverse {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : p.reverse.IsRainbow c := by
  rw [isRainbow_iff, edgeList_reverse, List.map_reverse, List.nodup_reverse]
  exact h

@[simp]
theorem isRainbow_reverse_iff {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.reverse.IsRainbow c ↔ p.IsRainbow c :=
  ⟨fun h ↦ by simpa using h.reverse, IsRainbow.reverse⟩

/-- Every rainbow walk is a trail (it cannot repeat any edge). -/
theorem IsRainbow.isTrail {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : p.IsTrail := by
  rw [isTrail_def, ← edgeList_map_val, List.nodup_map_iff Subtype.val_injective]
  exact h.of_map

/-- Taking an initial segment up to a vertex preserves rainbow walks. -/
theorem IsRainbow.takeUntil [DecidableEq V] {u v w : V} {p : G.Walk v w} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) (hu : u ∈ p.support) : (p.takeUntil u hu).IsRainbow c :=
  h.sublist ((p.edgeList_takeUntil_prefix hu).sublist.map (c ·))

/-- Taking a terminal segment from a vertex preserves rainbow walks. -/
theorem IsRainbow.dropUntil [DecidableEq V] {u v w : V} {p : G.Walk v w} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) (hu : u ∈ p.support) : (p.dropUntil u hu).IsRainbow c :=
  h.sublist ((p.edgeList_dropUntil_suffix hu).sublist.map (c ·))

/-- Bypassing repeated vertices in a rainbow walk yields a rainbow path. -/
theorem IsRainbow.bypass [DecidableEq V] {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : p.bypass.IsRainbow c :=
  h.sublist (p.edgeList_bypass_sublist.map (c ·))

/-- Converting a rainbow walk to a path via `Walk.toPath` preserves rainbow-ness. -/
theorem IsRainbow.toPath [DecidableEq V] {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : (p.toPath : G.Walk u v).IsRainbow c :=
  h.bypass

/-- Post-composing an edge labeling with an injective color map preserves and reflects rainbow
walks. -/
@[simp]
theorem isRainbow_compRight_iff_of_injective {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α)
    {f : α → β} (hf : Function.Injective f) :
    p.IsRainbow (c.compRight f) ↔ p.IsRainbow c := by
  have hmap : p.edgeList.map (c.compRight f ·) = (p.edgeList.map (c ·)).map f := by
    rw [List.map_map]
    rfl
  rw [isRainbow_iff, isRainbow_iff, hmap, List.nodup_map_iff hf]

/-- Post-composing an edge labeling with an injective color map preserves rainbow walks. -/
theorem IsRainbow.compRight_of_injective {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) {f : α → β} (hf : Function.Injective f) :
    p.IsRainbow (c.compRight f) :=
  (isRainbow_compRight_iff_of_injective p c hf).mpr h

/-- A mapped walk `p.map f` is rainbow under `c` if and only if `p` is rainbow under the pullback
labeling `c.pullback f`. -/
@[simp]
theorem isRainbow_map_iff (f : G →g G') {u v : V} (p : G.Walk u v) (c : G'.EdgeLabeling α) :
    (p.map f).IsRainbow c ↔ p.IsRainbow (c.pullback f) := by
  have hmap : (p.map f).edgeList.map (c ·) = p.edgeList.map (c.pullback f ·) := by
    rw [edgeList_map, List.map_map]
    rfl
  rw [isRainbow_iff, isRainbow_iff, hmap]

/-- Mapping a rainbow walk along a graph homomorphism preserves rainbow-ness relative to the
pulled-back coloring. -/
theorem IsRainbow.map {f : G →g G'} {u v : V} {p : G.Walk u v} {c : G'.EdgeLabeling α}
    (h : p.IsRainbow (c.pullback f)) : (p.map f).IsRainbow c :=
  (isRainbow_map_iff f p c).mpr h

/-- A walk mapped into a supergraph `G ≤ H` is rainbow under `c` iff it is rainbow under
`c.pullback (.ofLE h)`. -/
theorem isRainbow_mapLe_iff {H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v)
    (c : H.EdgeLabeling α) : (p.mapLe h).IsRainbow c ↔ p.IsRainbow (c.pullback (.ofLE h)) :=
  isRainbow_map_iff (.ofLE h) p c

/-- Pushing a walk into a supergraph `G ≤ H` preserves rainbow-ness under
`c.pullback (.ofLE h)`. -/
theorem IsRainbow.mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} {p : G.Walk u v}
    {c : H.EdgeLabeling α} (hp : p.IsRainbow (c.pullback (.ofLE h))) : (p.mapLe h).IsRainbow c :=
  hp.map

/-- Every walk of a graph with injective edge labeling that is a trail is rainbow. -/
theorem IsTrail.isRainbow_of_injective {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    {c : G.EdgeLabeling α} (hc : Function.Injective (c ·)) : p.IsRainbow c := by
  rw [isRainbow_iff, List.nodup_map_iff hc, ← List.nodup_map_iff Subtype.val_injective,
    edgeList_map_val]
  exact hp.edges_nodup

/-- Under a constant (subsingleton-valued) edge labeling, any rainbow walk has length at most
`1`. -/
theorem IsRainbow.length_le_one_of_subsingleton [Subsingleton α] {u v : V} {p : G.Walk u v}
    {c : G.EdgeLabeling α} (hp : p.IsRainbow c) : p.length ≤ 1 := by
  cases p with
  | nil => simp
  | cons h₁ q =>
    cases q with
    | nil => simp
    | cons h₂ r =>
      exfalso
      have hnd := (isRainbow_cons h₁ (Walk.cons h₂ r) c).mp hp
      have heq : c ⟨s(_, _), h₁⟩ = c ⟨s(_, _), h₂⟩ := Subsingleton.elim _ _
      exact hnd.1 (by simp [heq])

end IsRainbow

end Walk

/-! ### Rainbow-Connected Edge Colorings -/

section RainbowConnectedColoring

variable {V W α β : Type*} {G H : SimpleGraph V}

/-- An edge labeling `c : G.EdgeLabeling α` is *rainbow-connected* if every pair of distinct
vertices `u ≠ v` is joined by a rainbow walk in `G`. -/
def IsRainbowConnectedColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsRainbow c

/-- Definitional expansion of `SimpleGraph.IsRainbowConnectedColoring`. -/
lemma isRainbowConnectedColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsRainbowConnectedColoring c =
      (∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsRainbow c) := rfl

@[grind =]
theorem isRainbowConnectedColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsRainbowConnectedColoring c ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsRainbow c :=
  Iff.rfl

/-- Equivalent characterization dropping the `u ≠ v` guard, since `Walk.nil` is vacuously
rainbow. -/
theorem isRainbowConnectedColoring_iff_forall {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsRainbowConnectedColoring c ↔ ∀ u v : V, ∃ p : G.Walk u v, p.IsRainbow c := by
  refine ⟨fun hc u v ↦ ?_, fun h u v _ ↦ h u v⟩
  by_cases huv : u = v
  · subst huv
    exact ⟨Walk.nil, Walk.isRainbow_nil c⟩
  · exact hc huv

/-- An edge labeling is rainbow-connected if and only if every pair of vertices is joined by a
rainbow simple path. -/
theorem isRainbowConnectedColoring_iff_isPath {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsRainbowConnectedColoring c ↔ ∀ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbow c := by
  classical
  rw [isRainbowConnectedColoring_iff_forall]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ let ⟨p, _, hp⟩ := h u v; ⟨p, hp⟩⟩
  obtain ⟨p, hp⟩ := h u v
  exact ⟨p.toPath, p.toPath.isPath, hp.toPath⟩

/-- Any graph admitting a rainbow-connected edge labeling is preconnected. -/
theorem IsRainbowConnectedColoring.preconnected {c : G.EdgeLabeling α}
    (hc : G.IsRainbowConnectedColoring c) : G.Preconnected := fun u v ↦
  let ⟨p, _⟩ := isRainbowConnectedColoring_iff_forall.mp hc u v
  ⟨p⟩

/-- Any graph on a nonempty vertex type admitting a rainbow-connected edge labeling is connected. -/
theorem IsRainbowConnectedColoring.connected [Nonempty V] {c : G.EdgeLabeling α}
    (hc : G.IsRainbowConnectedColoring c) : G.Connected :=
  ⟨hc.preconnected⟩

/-- Every edge labeling of a graph on a subsingleton vertex type is vacuously rainbow-connected. -/
theorem IsRainbowConnectedColoring.of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (c : G.EdgeLabeling α) : G.IsRainbowConnectedColoring c := fun u v huv ↦
  (huv (Subsingleton.elim u v)).elim

/-- If `G ≤ H` and `c.pullback (.ofLE h)` is rainbow-connected on `G`, then `c` is
rainbow-connected on `H`. -/
theorem IsRainbowConnectedColoring.mono (h : G ≤ H) {c : H.EdgeLabeling α}
    (hc : G.IsRainbowConnectedColoring (c.pullback (.ofLE h))) :
    H.IsRainbowConnectedColoring c := fun _ _ huv ↦
  let ⟨p, hp⟩ := hc huv
  ⟨p.mapLe h, hp.mapLe h⟩

/-- Extending a rainbow-connected edge labeling `c : G.EdgeLabeling α` to a supergraph `G ≤ H`
using any fallback color on the newly added edges yields a rainbow-connected edge labeling of
`H`. -/
theorem IsRainbowConnectedColoring.exists_of_le (h : G ≤ H) {c : G.EdgeLabeling α}
    (hc : G.IsRainbowConnectedColoring c) [Nonempty α] :
    ∃ c' : H.EdgeLabeling α, H.IsRainbowConnectedColoring c' := by
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  let c' : H.EdgeLabeling α := fun e ↦ if he : e.val ∈ G.edgeSet then c ⟨e.val, he⟩ else a₀
  refine ⟨c', IsRainbowConnectedColoring.mono h ?_⟩
  have hpb : c'.pullback (.ofLE h) = c := by
    funext ⟨e, he⟩
    change (if h' : Sym2.map id e ∈ G.edgeSet then c ⟨Sym2.map id e, h'⟩ else a₀) = c ⟨e, he⟩
    simp [he]
  rwa [hpb]

/-- Post-composing a rainbow-connected edge labeling with an injective color map preserves
rainbow-connectedness. -/
theorem IsRainbowConnectedColoring.compRight_of_injective {c : G.EdgeLabeling α}
    (hc : G.IsRainbowConnectedColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowConnectedColoring (c.compRight f) := fun _ _ huv ↦
  let ⟨p, hp⟩ := hc huv
  ⟨p, hp.compRight_of_injective hf⟩

/-- Post-composing with an injective color map preserves and reflects rainbow-connectedness. -/
@[simp]
theorem isRainbowConnectedColoring_compRight_iff_of_injective {c : G.EdgeLabeling α} {f : α → β}
    (hf : Function.Injective f) :
    G.IsRainbowConnectedColoring (c.compRight f) ↔ G.IsRainbowConnectedColoring c := by
  simp only [isRainbowConnectedColoring_iff, Walk.isRainbow_compRight_iff_of_injective _ _ hf]

/-- On a preconnected graph, any injective edge labeling is rainbow-connected. -/
theorem Preconnected.isRainbowConnectedColoring_of_injective (hG : G.Preconnected)
    {c : G.EdgeLabeling α} (hc : Function.Injective (c ·)) : G.IsRainbowConnectedColoring c := by
  rw [isRainbowConnectedColoring_iff_isPath]
  intro u v
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  exact ⟨p, hp, hp.isTrail.isRainbow_of_injective hc⟩

/-- Every edge labeling of the complete graph `⊤` is rainbow-connected (via one-edge walks). -/
theorem isRainbowConnectedColoring_top (c : (⊤ : SimpleGraph V).EdgeLabeling α) :
    (⊤ : SimpleGraph V).IsRainbowConnectedColoring c := fun u v huv ↦
  ⟨((top_adj u v).mpr huv).toWalk, Walk.isRainbow_toWalk _ c⟩

/-- Graph isomorphisms preserve and reflect rainbow-connected edge labelings under pullback. -/
theorem Iso.isRainbowConnectedColoring_pullback_iff {G' : SimpleGraph W} (e : G ≃g G')
    (c' : G'.EdgeLabeling α) :
    G.IsRainbowConnectedColoring (c'.pullback e.toHom) ↔ G'.IsRainbowConnectedColoring c' := by
  refine ⟨fun h u' v' huv' ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hne : e.symm u' ≠ e.symm v' := fun heq ↦ huv' (e.symm.injective heq)
    obtain ⟨p, hp⟩ := h hne
    refine ⟨(p.map e.toHom).copy (e.apply_symm_apply u') (e.apply_symm_apply v'), ?_⟩
    rw [Walk.isRainbow_copy]
    exact hp.map
  · obtain ⟨p, hp⟩ := h (e.injective.ne huv)
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_⟩
    rw [Walk.isRainbow_copy, Walk.isRainbow_map_iff]
    have hpb : (c'.pullback e.toHom).pullback e.symm.toHom = c' := by
      funext ⟨x, hx⟩
      change c' (e.mapEdgeSet (e.mapEdgeSet.symm ⟨x, hx⟩)) = c' ⟨x, hx⟩
      rw [Equiv.apply_symm_apply]
    rwa [hpb]

end RainbowConnectedColoring

/-! ### `k`-Rainbow-Connectedness and Rainbow Connection Number -/

section RainbowConnectionNumber

variable {V W : Type*} {G H : SimpleGraph V}

/-- A simple graph `G` is *`k`-rainbow-connected* if it admits a rainbow-connected edge labeling
using `Fin k` as its color palette. -/
def IsKRainbowConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), G.IsRainbowConnectedColoring c

/-- Definitional expansion of `SimpleGraph.IsKRainbowConnected`. -/
lemma isKRainbowConnected_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKRainbowConnected k =
      (∃ c : G.EdgeLabeling (Fin k), G.IsRainbowConnectedColoring c) := rfl

@[grind =]
theorem isKRainbowConnected_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKRainbowConnected k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsRainbowConnectedColoring c :=
  Iff.rfl

/-- Increasing the color budget preserves `k`-rainbow-connectedness. -/
theorem IsKRainbowConnected.mono {k l : ℕ} (hkl : k ≤ l) (h : G.IsKRainbowConnected k) :
    G.IsKRainbowConnected l :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hkl), hc.compRight_of_injective (Fin.castLE_injective hkl)⟩

/-- Monotonicity of `SimpleGraph.IsKRainbowConnected` in the color budget. -/
theorem isKRainbowConnected_mono {k l : ℕ} (hkl : k ≤ l) (h : G.IsKRainbowConnected k) :
    G.IsKRainbowConnected l :=
  h.mono hkl

/-- Every `k`-rainbow-connected graph is preconnected. -/
theorem IsKRainbowConnected.preconnected {k : ℕ} (h : G.IsKRainbowConnected k) :
    G.Preconnected :=
  let ⟨_, hc⟩ := h
  hc.preconnected

/-- Every `k`-rainbow-connected graph on a nonempty vertex type is connected. -/
theorem IsKRainbowConnected.connected [Nonempty V] {k : ℕ} (h : G.IsKRainbowConnected k) :
    G.Connected :=
  ⟨h.preconnected⟩

/-- On a subsingleton vertex type, every graph is `k`-rainbow-connected for every `k : ℕ`
(including `k = 0`, since `G.edgeSet` is empty). -/
theorem isKRainbowConnected_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    G.IsKRainbowConnected k := by
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact G.ne_of_adj he (Subsingleton.elim u v)⟩
  exact ⟨fun e ↦ isEmptyElim e, IsRainbowConnectedColoring.of_subsingleton G _⟩

/-- A graph is `0`-rainbow-connected if and only if its vertex type is a subsingleton. -/
@[simp]
theorem isKRainbowConnected_zero_iff : G.IsKRainbowConnected 0 ↔ Subsingleton V := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun u v ↦ ?_⟩, fun _ ↦ isKRainbowConnected_of_subsingleton G 0⟩
  by_contra huv
  obtain ⟨p, _⟩ := hc huv
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ => exact Fin.elim0 (c ⟨s(u, w), hadj⟩)

/-- A graph is `1`-rainbow-connected if and only if it is complete (`G = ⊤`). -/
@[simp]
theorem isKRainbowConnected_one_iff : G.IsKRainbowConnected 1 ↔ G = ⊤ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    simp only [top_adj]
    refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
    obtain ⟨p, hp⟩ := hc huv
    have hlen : p.length ≤ 1 := hp.length_le_one_of_subsingleton
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen with h0 | h1
    · exact (huv (Walk.eq_of_length_eq_zero h0)).elim
    · exact Walk.adj_of_length_eq_one h1
  · subst h
    exact ⟨fun _ ↦ 0, isRainbowConnectedColoring_top _⟩

/-- Any graph admitting a rainbow-connected labeling with a finite color type `α` is
`Fintype.card α`-rainbow-connected. -/
theorem IsRainbowConnectedColoring.isKRainbowConnected {α : Type*} [Fintype α]
    {c : G.EdgeLabeling α} (hc : G.IsRainbowConnectedColoring c) :
    G.IsKRainbowConnected (Fintype.card α) :=
  ⟨c.compRight (Fintype.equivFin α), hc.compRight_of_injective (Fintype.equivFin α).injective⟩

/-- Adding edges to a `k`-rainbow-connected graph preserves `k`-rainbow-connectedness. -/
theorem IsKRainbowConnected.mono_graph (h : G ≤ H) {k : ℕ} (hk : G.IsKRainbowConnected k) :
    H.IsKRainbowConnected k := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have : Subsingleton V := isKRainbowConnected_zero_iff.mp hk
    exact isKRainbowConnected_of_subsingleton H 0
  · have : Nonempty (Fin k) := ⟨⟨0, hpos⟩⟩
    obtain ⟨c, hc⟩ := hk
    exact hc.exists_of_le h

/-- Graph isomorphisms preserve `k`-rainbow-connectedness. -/
theorem Iso.isKRainbowConnected_iff {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} :
    G.IsKRainbowConnected k ↔ G'.IsKRainbowConnected k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.pullback e.symm.toHom, ?_⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c'.pullback e.toHom, (e.isRainbowConnectedColoring_pullback_iff c').mpr hc'⟩⟩
  exact (e.symm.isRainbowConnectedColoring_pullback_iff c).mpr hc

/-- The *rainbow connection number* $\mathrm{rc}(G) \in \mathbb{N}\cup\{\infty\}$ of a simple
graph `G`, defined as the infimum of all `k : ℕ` for which `G` is `k`-rainbow-connected
(taking value `⊤` when no finite rainbow-connected edge labeling exists, in particular when `G` is
not preconnected). -/
noncomputable def rainbowConnectionNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.IsKRainbowConnected, (n : ℕ∞)

/-- Definitional expansion of `SimpleGraph.rainbowConnectionNumber`. -/
lemma rainbowConnectionNumber_def (G : SimpleGraph V) :
    G.rainbowConnectionNumber = ⨅ n ∈ Set.ofPred G.IsKRainbowConnected, (n : ℕ∞) := rfl

/-- Characterization of `G.rainbowConnectionNumber = sInf {k | G.IsKRainbowConnected k}` whenever
`G` is `k`-rainbow-connected for some `k`. -/
theorem IsKRainbowConnected.rainbowConnectionNumber_eq_sInf {k : ℕ}
    (hk : G.IsKRainbowConnected k) :
    G.rainbowConnectionNumber = sInf {n : ℕ | G.IsKRainbowConnected n} := by
  rw [ENat.natCast_sInf ⟨k, hk⟩, rainbowConnectionNumber]

/-- A `k`-rainbow-connected graph satisfies `G.rainbowConnectionNumber ≤ k`. -/
theorem IsKRainbowConnected.rainbowConnectionNumber_le {k : ℕ}
    (hk : G.IsKRainbowConnected k) : G.rainbowConnectionNumber ≤ k := by
  rw [hk.rainbowConnectionNumber_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- `G.rainbowConnectionNumber` is finite iff `G` is `k`-rainbow-connected for some `k : ℕ`. -/
theorem rainbowConnectionNumber_ne_top_iff_exists :
    G.rainbowConnectionNumber ≠ ⊤ ↔ ∃ k : ℕ, G.IsKRainbowConnected k := by
  simp [rainbowConnectionNumber]

/-- Lower-bound characterization of `SimpleGraph.rainbowConnectionNumber`. -/
theorem le_rainbowConnectionNumber_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.rainbowConnectionNumber ↔ ∀ m : ℕ, G.IsKRainbowConnected m → k ≤ m := by
  simp [rainbowConnectionNumber]

/-- Upper-bound threshold characterization: `G.rainbowConnectionNumber ≤ k` if and only if
`G.IsKRainbowConnected k`. -/
theorem rainbowConnectionNumber_le_iff_isKRainbowConnected {k : ℕ} :
    G.rainbowConnectionNumber ≤ k ↔ G.IsKRainbowConnected k := by
  refine ⟨fun h ↦ ?_, IsKRainbowConnected.rainbowConnectionNumber_le⟩
  have hne : G.rainbowConnectionNumber ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := rainbowConnectionNumber_ne_top_iff_exists.mp hne
  rw [hm.rainbowConnectionNumber_eq_sInf, Nat.cast_le] at h
  have hmem : G.IsKRainbowConnected (sInf {n : ℕ | G.IsKRainbowConnected n}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | G.IsKRainbowConnected n}.Nonempty)
  exact hmem.mono h

/-- `G.rainbowConnectionNumber = k + 1` if and only if `G` is `(k + 1)`-rainbow-connected and not
`k`-rainbow-connected. -/
theorem rainbowConnectionNumber_eq_add_one_iff {k : ℕ} :
    G.rainbowConnectionNumber = k + 1 ↔
      G.IsKRainbowConnected (k + 1) ∧ ¬ G.IsKRainbowConnected k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    rainbowConnectionNumber_le_iff_isKRainbowConnected, ← Nat.cast_add_one,
    rainbowConnectionNumber_le_iff_isKRainbowConnected]

/-- `G.rainbowConnectionNumber = 0` if and only if `V` is a subsingleton. -/
@[simp]
theorem rainbowConnectionNumber_eq_zero_iff :
    G.rainbowConnectionNumber = 0 ↔ Subsingleton V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, rainbowConnectionNumber_le_iff_isKRainbowConnected,
    isKRainbowConnected_zero_iff]

/-- Every graph on a subsingleton vertex type has rainbow connection number `0`. -/
@[simp]
theorem rainbowConnectionNumber_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.rainbowConnectionNumber = 0 :=
  rainbowConnectionNumber_eq_zero_iff.mpr ‹Subsingleton V›

/-- Any graph that is not preconnected has rainbow connection number `⊤`. -/
theorem rainbowConnectionNumber_eq_top_of_not_preconnected (h : ¬ G.Preconnected) :
    G.rainbowConnectionNumber = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := rainbowConnectionNumber_ne_top_iff_exists.mp hne
  exact h hk.preconnected

/-- On a preconnected graph with finitely many edges, coloring all edges distinctly shows
`G.IsKRainbowConnected G.edgeSet.ncard`. -/
theorem Preconnected.isKRainbowConnected_ncard_edgeSet [Finite G.edgeSet] (hG : G.Preconnected) :
    G.IsKRainbowConnected G.edgeSet.ncard := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hc : G.IsRainbowConnectedColoring (id : G.EdgeLabeling G.edgeSet) :=
    hG.isRainbowConnectedColoring_of_injective Function.injective_id
  have hcard : Fintype.card G.edgeSet = G.edgeSet.ncard := Set.fintypeCard_eq_ncard G.edgeSet
  exact hcard ▸ hc.isKRainbowConnected

/-- On a preconnected graph with finitely many edges,
`G.rainbowConnectionNumber ≤ G.edgeSet.ncard`. -/
theorem Preconnected.rainbowConnectionNumber_le_ncard_edgeSet [Finite G.edgeSet]
    (hG : G.Preconnected) : G.rainbowConnectionNumber ≤ G.edgeSet.ncard :=
  hG.isKRainbowConnected_ncard_edgeSet.rainbowConnectionNumber_le

/-- On a connected graph with finitely many edges,
`G.rainbowConnectionNumber ≤ G.edgeSet.ncard`. -/
theorem Connected.rainbowConnectionNumber_le_ncard_edgeSet [Finite G.edgeSet]
    (hG : G.Connected) : G.rainbowConnectionNumber ≤ G.edgeSet.ncard :=
  hG.preconnected.rainbowConnectionNumber_le_ncard_edgeSet

/-- For a graph with finitely many edges, `G.rainbowConnectionNumber ≠ ⊤` iff `G.Preconnected`. -/
theorem rainbowConnectionNumber_ne_top_iff_preconnected [Finite G.edgeSet] :
    G.rainbowConnectionNumber ≠ ⊤ ↔ G.Preconnected :=
  ⟨fun hne ↦ by
      obtain ⟨k, hk⟩ := rainbowConnectionNumber_ne_top_iff_exists.mp hne
      exact hk.preconnected,
    fun hG ↦ (hG.rainbowConnectionNumber_le_ncard_edgeSet.trans_lt (ENat.natCast_lt_top _)).ne⟩

/-- For a graph with finitely many edges, `G.rainbowConnectionNumber = ⊤` iff `¬ G.Preconnected`. -/
theorem rainbowConnectionNumber_eq_top_iff_not_preconnected [Finite G.edgeSet] :
    G.rainbowConnectionNumber = ⊤ ↔ ¬ G.Preconnected := by
  rw [← not_iff_not, not_not]
  exact rainbowConnectionNumber_ne_top_iff_preconnected

/-- Every nontrivial graph has rainbow connection number at least `1`. -/
theorem one_le_rainbowConnectionNumber [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.rainbowConnectionNumber := by
  rw [Order.one_le_iff_pos, pos_iff_ne_zero]
  exact rainbowConnectionNumber_eq_zero_iff.not.mpr (not_subsingleton V)

/-- Any `k`-rainbow-connected graph admits a rainbow-connected coloring with
`G.rainbowConnectionNumber.toNat` colors. -/
theorem IsKRainbowConnected.isKRainbowConnected_toNat {k : ℕ} (hk : G.IsKRainbowConnected k) :
    G.IsKRainbowConnected G.rainbowConnectionNumber.toNat := by
  have hmem : G.IsKRainbowConnected (sInf {n : ℕ | G.IsKRainbowConnected n}) :=
    Nat.sInf_mem (⟨k, hk⟩ : {n : ℕ | G.IsKRainbowConnected n}.Nonempty)
  rwa [hk.rainbowConnectionNumber_eq_sInf, ENat.toNat_natCast]

/-- Whenever `G.rainbowConnectionNumber ≠ ⊤`, `G` is
`G.rainbowConnectionNumber.toNat`-rainbow-connected. -/
theorem isKRainbowConnected_toNat_of_ne_top (h : G.rainbowConnectionNumber ≠ ⊤) :
    G.IsKRainbowConnected G.rainbowConnectionNumber.toNat :=
  let ⟨_, hk⟩ := rainbowConnectionNumber_ne_top_iff_exists.mp h
  hk.isKRainbowConnected_toNat

/-- On a preconnected graph with finitely many edges, `G` admits a rainbow-connected edge labeling
using `G.rainbowConnectionNumber.toNat` colors. -/
theorem Preconnected.isKRainbowConnected_toNat [Finite G.edgeSet] (hG : G.Preconnected) :
    G.IsKRainbowConnected G.rainbowConnectionNumber.toNat :=
  hG.isKRainbowConnected_ncard_edgeSet.isKRainbowConnected_toNat

/-- On a connected graph with finitely many edges, `G` admits a rainbow-connected edge labeling
using `G.rainbowConnectionNumber.toNat` colors. -/
theorem Connected.isKRainbowConnected_toNat [Finite G.edgeSet] (hG : G.Connected) :
    G.IsKRainbowConnected G.rainbowConnectionNumber.toNat :=
  hG.preconnected.isKRainbowConnected_toNat

/-- On a connected graph with finitely many edges and a nontrivial vertex type, the natural-number
rainbow connection number `G.rainbowConnectionNumber.toNat` is at least `1`. -/
theorem Connected.one_le_toNat_rainbowConnectionNumber [Nontrivial V] [Finite G.edgeSet]
    (hG : G.Connected) : 1 ≤ G.rainbowConnectionNumber.toNat := by
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have h1 : (1 : ℕ∞) ≤ G.rainbowConnectionNumber := one_le_rainbowConnectionNumber G
  rw [← ENat.natCast_toNat hne, ← Nat.cast_one, Nat.cast_le] at h1
  exact h1

/-- Adding edges cannot increase the rainbow connection number: if `G ≤ H`, then
`H.rainbowConnectionNumber ≤ G.rainbowConnectionNumber`. -/
@[gcongr]
theorem rainbowConnectionNumber_anti (h : G ≤ H) :
    H.rainbowConnectionNumber ≤ G.rainbowConnectionNumber := by
  rw [rainbowConnectionNumber, rainbowConnectionNumber]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact (hk.mono_graph h).rainbowConnectionNumber_le

/-- Graph isomorphisms preserve the rainbow connection number. -/
theorem Iso.rainbowConnectionNumber_eq {G' : SimpleGraph W} (e : G ≃g G') :
    G.rainbowConnectionNumber = G'.rainbowConnectionNumber := by
  refine le_antisymm ?_ ?_
  · rw [rainbowConnectionNumber, rainbowConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isKRainbowConnected_iff.mpr hk).rainbowConnectionNumber_le
  · rw [rainbowConnectionNumber, rainbowConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isKRainbowConnected_iff.mp hk).rainbowConnectionNumber_le

/-- The complete graph `⊤` on any nontrivial vertex type has rainbow connection number `1`. -/
@[simp]
theorem rainbowConnectionNumber_top_of_nontrivial [Nontrivial V] :
    (⊤ : SimpleGraph V).rainbowConnectionNumber = 1 := by
  refine le_antisymm ?_ (one_le_rainbowConnectionNumber ⊤)
  rw [← Nat.cast_one, rainbowConnectionNumber_le_iff_isKRainbowConnected,
    isKRainbowConnected_one_iff]

/-- Unconditional characterization of `G.rainbowConnectionNumber = 1`: it holds if and only if
`G = ⊤` and `V` is nontrivial. -/
theorem rainbowConnectionNumber_eq_one_iff :
    G.rainbowConnectionNumber = 1 ↔ G = ⊤ ∧ Nontrivial V := by
  rw [show (1 : ℕ∞) = ((0 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff,
    isKRainbowConnected_one_iff, isKRainbowConnected_zero_iff, not_subsingleton_iff_nontrivial]

/-- On any nontrivial vertex type, `G.rainbowConnectionNumber = 1` if and only if `G = ⊤`. -/
theorem rainbowConnectionNumber_eq_one_iff_of_nontrivial [Nontrivial V] :
    G.rainbowConnectionNumber = 1 ↔ G = ⊤ := by
  rw [rainbowConnectionNumber_eq_one_iff]
  exact ⟨And.left, fun h ↦ ⟨h, inferInstance⟩⟩

end RainbowConnectionNumber

/-! ### Exact Evaluations and `[Nontrivial]` Witnesses -/

section Witnesses

/-- Complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`) has rainbow connection number `1`. -/
theorem rainbowConnectionNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).rainbowConnectionNumber = 1 :=
  rainbowConnectionNumber_top_of_nontrivial

/-- Complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) has rainbow connection number `1`. -/
theorem rainbowConnectionNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).rainbowConnectionNumber = 1 :=
  rainbowConnectionNumber_top_of_nontrivial

/-- The disconnected edgeless graph `⊥` on `Fin 2` has rainbow connection number `⊤`. -/
theorem rainbowConnectionNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).rainbowConnectionNumber = ⊤ :=
  rainbowConnectionNumber_eq_top_of_not_preconnected not_preconnected_bot

/-- Explicit `Fin 2`-coloring of `pathGraph 3` assigning color `0` to `{0, 1}` and color `1` to
`{1, 2}`. -/
private def pathGraphThreeColoring : (pathGraph 3).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if u = 0 ∨ v = 0 then 0 else 1) (by
    intro u v _
    simp [or_comm])

private lemma isRainbowConnectedColoring_pathGraphThreeColoring :
    (pathGraph 3).IsRainbowConnectedColoring pathGraphThreeColoring := by
  intro u v huv
  have h01 : (pathGraph 3).Adj (0 : Fin 3) 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj (1 : Fin 3) 2 := by simp [pathGraph_adj]
  have h02_walk : (Walk.cons h01 (Walk.cons h12 Walk.nil)).IsRainbow pathGraphThreeColoring := by
    rw [Walk.isRainbow_cons, Walk.isRainbow_cons]
    refine ⟨?_, ?_, Walk.isRainbow_nil pathGraphThreeColoring⟩
    · simp only [Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons, List.map_nil,
        List.mem_singleton]
      change pathGraphThreeColoring.get 0 1 h01 ≠ pathGraphThreeColoring.get 1 2 h12
      simp [pathGraphThreeColoring, EdgeLabeling.get_mk]
    · simp
  fin_cases u <;> fin_cases v
  · exact (huv rfl).elim
  · exact ⟨h01.toWalk, Walk.isRainbow_toWalk h01 _⟩
  · exact ⟨Walk.cons h01 (Walk.cons h12 Walk.nil), h02_walk⟩
  · exact ⟨h01.symm.toWalk, Walk.isRainbow_toWalk h01.symm _⟩
  · exact (huv rfl).elim
  · exact ⟨h12.toWalk, Walk.isRainbow_toWalk h12 _⟩
  · exact ⟨(Walk.cons h01 (Walk.cons h12 Walk.nil)).reverse, h02_walk.reverse⟩
  · exact ⟨h12.symm.toWalk, Walk.isRainbow_toWalk h12.symm _⟩
  · exact (huv rfl).elim

/-- The $3$-vertex path graph `pathGraph 3` is `2`-rainbow-connected. -/
theorem isKRainbowConnected_pathGraph_three_two :
    (pathGraph 3).IsKRainbowConnected 2 :=
  ⟨pathGraphThreeColoring, isRainbowConnectedColoring_pathGraphThreeColoring⟩

/-- The $3$-vertex path graph `pathGraph 3` is not `1`-rainbow-connected (vertices `0` and `2` are
non-adjacent). -/
theorem not_isKRainbowConnected_pathGraph_three_one :
    ¬ (pathGraph 3).IsKRainbowConnected 1 := by
  rw [isKRainbowConnected_one_iff]
  intro htop
  have h02 : (pathGraph 3).Adj (0 : Fin 3) 2 := by
    rw [htop]
    decide
  simp [pathGraph_adj] at h02

/-- Exact rainbow connection number of the $3$-vertex path graph:
`(pathGraph 3).rainbowConnectionNumber = 2`. -/
theorem rainbowConnectionNumber_pathGraph_three :
    (pathGraph 3).rainbowConnectionNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  exact ⟨isKRainbowConnected_pathGraph_three_two, not_isKRainbowConnected_pathGraph_three_one⟩

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsRainbowConnectedColoring` on
`pathGraph 3`. -/
theorem exists_nontrivial_isRainbowConnectedColoring :
    ∃ c : (pathGraph 3).EdgeLabeling (Fin 2),
      Nontrivial (Fin 3) ∧ (pathGraph 3).IsRainbowConnectedColoring c :=
  ⟨pathGraphThreeColoring, inferInstance, isRainbowConnectedColoring_pathGraphThreeColoring⟩

/-- Negative `[Nontrivial]` witness for `SimpleGraph.IsRainbowConnectedColoring` on `pathGraph 3`:
a monochromatic `Fin 2`-coloring fails to be rainbow-connected. -/
theorem exists_nontrivial_not_isRainbowConnectedColoring :
    ∃ c : (pathGraph 3).EdgeLabeling (Fin 2),
      Nontrivial (Fin 3) ∧ ¬ (pathGraph 3).IsRainbowConnectedColoring c := by
  let c₀ : (pathGraph 3).EdgeLabeling (Fin 1) := fun _ ↦ 0
  let f : Fin 1 → Fin 2 := Fin.castLE (by decide)
  refine ⟨c₀.compRight f, inferInstance, fun hc ↦ ?_⟩
  have h1 : (pathGraph 3).IsKRainbowConnected 1 :=
    ⟨c₀, (isRainbowConnectedColoring_compRight_iff_of_injective
      (Fin.castLE_injective (by decide))).mp hc⟩
  exact not_isKRainbowConnected_pathGraph_three_one h1

/-- Positive and negative `[Nontrivial]` walk witnesses for `SimpleGraph.Walk.IsRainbow` on
`pathGraph 3`: the unique length-$2$ path from `0` to `2` is rainbow under a $2$-coloring
separating `{0, 1}` and `{1, 2}`, and fails to be rainbow under the constant coloring. -/
theorem exists_nontrivial_walk_isRainbow_separation :
    ∃ (p : (pathGraph 3).Walk (0 : Fin 3) 2) (c₁ c₂ : (pathGraph 3).EdgeLabeling (Fin 2)),
      Nontrivial (Fin 3) ∧ p.IsRainbow c₁ ∧ ¬ p.IsRainbow c₂ := by
  have h01 : (pathGraph 3).Adj (0 : Fin 3) 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj (1 : Fin 3) 2 := by simp [pathGraph_adj]
  let p : (pathGraph 3).Walk (0 : Fin 3) 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  refine ⟨p, pathGraphThreeColoring, fun _ ↦ 0, inferInstance, ?_, ?_⟩
  · rw [Walk.isRainbow_cons, Walk.isRainbow_cons]
    refine ⟨?_, ?_, Walk.isRainbow_nil pathGraphThreeColoring⟩
    · simp only [Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons, List.map_nil,
        List.mem_singleton]
      change pathGraphThreeColoring.get 0 1 h01 ≠ pathGraphThreeColoring.get 1 2 h12
      simp [pathGraphThreeColoring, EdgeLabeling.get_mk]
    · simp
  · intro hp
    have hnd := (Walk.isRainbow_cons h01 (Walk.cons h12 Walk.nil) (fun _ ↦ (0 : Fin 2))).mp hp
    exact hnd.1 (by simp)

end Witnesses

end SimpleGraph
