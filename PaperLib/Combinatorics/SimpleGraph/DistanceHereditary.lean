module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Distance-Hereditary Graphs, Twin Vertices, Domination, and the Bandelt–Mulder Theorem

This module develops vertex domination, single-vertex twin existence (`HasTwin`), bridges between
`AreTwins` and `AreTrueTwins`/`AreFalseTwins`, distance-hereditary simple graphs, and the
Bandelt–Mulder pendant-or-twins theorem on canonical `Mathlib` and `PaperLib` `SimpleGraph`
carriers:

1. **Twins, vertex domination, and distance-hereditary graphs (`def:sg_dh_twins_dom`)**:
   - `SimpleGraph.HasTwin` and `SimpleGraph.areTwins_iff_areTrueTwins_or_areFalseTwins`, built
     directly upon `SimpleGraph.AreTwins`, `SimpleGraph.HasTwinPair` (from
     `PaperLib.Combinatorics.StructuralDecomposition.Twin`), `SimpleGraph.AreTrueTwins`, and
     `SimpleGraph.AreFalseTwins`.
   - `SimpleGraph.IsDominatedBy` and `SimpleGraph.IsDominated` via
     `SimpleGraph.closedNeighborSet`.
   - `SimpleGraph.IsDistanceHereditary`: preservation of extended distances in every connected
     induced subgraph `G.induce S`, together with its natural-number `dist` equivalence.
2. **Elementary properties and class inclusions (`prop:sg_dh_basic`)**:
   - Complementation swaps `AreTrueTwins` and `AreFalseTwins` and preserves `HasTwin`.
   - Dominated vertices are adjacent to their dominators; every non-isolated simplicial vertex and
     every pendant vertex is dominated.
   - `IsDistanceHereditary` is invariant under graph isomorphism, hereditary under induced
     subgraphs and embeddings, and holds for subsingleton graphs, edgeless graphs, complete
     graphs, cographs, and acyclic graphs (forests).
3. **The Bandelt–Mulder theorem (`thm:sg_bandelt_mulder`)**:
   - Every finite nontrivial (`2 ≤ Fintype.card V`) distance-hereditary graph contains either a
     pendant vertex (`G.degree v = 1`) or a twin pair
     (`IsDistanceHereditary.exists_isPendant_or_areTwins`).
4. **Positive and negative witnesses (`rem:sg_dh_witnesses`)**:
   - `pathGraph 4` is distance-hereditary with pendant vertex `0`; `cycleGraph 4` is
     distance-hereditary with false twins `0, 2`; `cycleGraph 5` is not distance-hereditary and
     has neither pendant vertices nor twins.

## Main declarations

- `SimpleGraph.areTwins_iff_areTrueTwins_or_areFalseTwins`, `SimpleGraph.HasTwin`
- `SimpleGraph.IsDominatedBy`, `SimpleGraph.IsDominated`
- `SimpleGraph.IsDistanceHereditary`, `SimpleGraph.isDistanceHereditary_iff_dist`
- `SimpleGraph.areTrueTwins_compl_iff`, `SimpleGraph.areFalseTwins_compl_iff`,
  `SimpleGraph.hasTwin_compl_iff`
- `SimpleGraph.IsDominatedBy.adj_of_ne`, `SimpleGraph.IsSimplicial.isDominated`,
  `SimpleGraph.IsPendant.isDominated`
- `SimpleGraph.Embedding.isDistanceHereditary`, `SimpleGraph.IsDistanceHereditary.induce`,
  `SimpleGraph.Iso.isDistanceHereditary_iff`, `SimpleGraph.isDistanceHereditary_of_subsingleton`,
  `SimpleGraph.isDistanceHereditary_bot`, `SimpleGraph.isDistanceHereditary_top`,
  `SimpleGraph.IsCograph.isDistanceHereditary`, `SimpleGraph.IsAcyclic.isDistanceHereditary`
- `SimpleGraph.IsDistanceHereditary.exists_isPendant_or_areTwins`
- `SimpleGraph.isDistanceHereditary_pathGraph_four`,
  `SimpleGraph.isDistanceHereditary_cycleGraph_four`,
  `SimpleGraph.not_isDistanceHereditary_cycleGraph_five`,
  `SimpleGraph.isPendant_pathGraph_four_zero`,
  `SimpleGraph.areFalseTwins_cycleGraph_four_zero_two`,
  `SimpleGraph.not_exists_isPendant_cycleGraph_five`,
  `SimpleGraph.not_exists_areTwins_cycleGraph_five`

## References

* Pierre Aboulker, Martin Milanič, Peter Muršič, Miguel A. Pizaña, *There are no nontrivial
  chordal square-complementary graphs*, arXiv:2609.28702 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Twins, Vertex Domination, and Distance-Hereditary Graphs -/

section Definitions

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Distinct vertices `u` and `v` are twins (`G.AreTwins u v`) if and only if `u ≠ v` and they
are either `AreTrueTwins` or `AreFalseTwins`. -/
theorem areTwins_iff_areTrueTwins_or_areFalseTwins {u v : V} :
    G.AreTwins u v ↔ u ≠ v ∧ (G.AreTrueTwins u v ∨ G.AreFalseTwins u v) := by
  rw [SimpleGraph.areTwins_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h w hwu hwv ↦ ?_⟩
  · by_cases hadj : G.Adj u v
    · exact Or.inl ((areTrueTwins_iff G u v).mpr ⟨hadj, h⟩)
    · refine Or.inr ((areFalseTwins_iff G u v).mpr ⟨hadj, fun w ↦ ?_⟩)
      by_cases hwu : w = u
      · subst hwu; exact iff_of_false (G.loopless.irrefl w) (fun h' ↦ hadj h'.symm)
      · by_cases hwv : w = v
        · subst hwv; exact iff_of_false hadj (G.loopless.irrefl w)
        · exact h w hwu hwv
  · rcases h with ht | hf
    · exact ht.adj_iff hwu hwv
    · exact hf.adj_iff w

/-- Distinct vertices `u` and `v` are true twins iff they are distinct and share closed
neighborhoods `G.closedNeighborSet u = G.closedNeighborSet v`. -/
theorem areTrueTwins_iff_closedNeighborSet_eq {u v : V} :
    G.AreTrueTwins u v ↔ u ≠ v ∧ G.closedNeighborSet u = G.closedNeighborSet v := by
  refine ⟨fun h ↦ ⟨h.ne, ?_⟩, fun ⟨hne, hEq⟩ ↦ ⟨?_, fun w hwu hwv ↦ ?_⟩⟩
  · ext w
    simp only [mem_closedNeighborSet]
    by_cases hwu : w = u
    · subst hwu; exact ⟨fun _ ↦ Or.inr h.adj.symm, fun _ ↦ Or.inl rfl⟩
    · by_cases hwv : w = v
      · subst hwv; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr h.adj⟩
      · exact ⟨fun hw ↦ Or.inr ((h.adj_iff hwu hwv).mp (hw.resolve_left hwu)),
          fun hw ↦ Or.inr ((h.adj_iff hwu hwv).mpr (hw.resolve_left hwv))⟩
  · have hu : u ∈ G.closedNeighborSet v := hEq ▸ G.self_mem_closedNeighborSet u
    exact ((G.mem_closedNeighborSet v u).mp hu).resolve_left hne |>.symm
  · have hmem := congrArg (w ∈ ·) hEq
    simpa only [mem_closedNeighborSet, hwu, hwv, false_or, eq_iff_iff] using hmem

/-- Distinct vertices `u` and `v` are distinct false twins iff `u ≠ v` and they share open
neighborhoods `G.neighborSet u = G.neighborSet v`. -/
theorem ne_and_areFalseTwins_iff_neighborSet_eq {u v : V} :
    u ≠ v ∧ G.AreFalseTwins u v ↔ u ≠ v ∧ G.neighborSet u = G.neighborSet v := by
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ Set.ext fun w ↦ h.adj_iff w, fun h ↦ ⟨?_, fun w ↦ Set.ext_iff.mp h w⟩⟩
  intro hadj
  have hmem : v ∈ G.neighborSet v := h ▸ (G.mem_neighborSet u v).mpr hadj
  exact G.loopless.irrefl v hmem

/-- A vertex `u` **has a twin** in `G` (`G.HasTwin u`) if there exists a vertex `v` forming a twin
pair with `u` (in particular, `v ≠ u`). -/
@[expose] def HasTwin (G : SimpleGraph V) (u : V) : Prop :=
  ∃ v : V, G.AreTwins u v

/-- Definitional unfolding of `SimpleGraph.HasTwin`. -/
lemma hasTwin_def (G : SimpleGraph V) (u : V) :
    G.HasTwin u = ∃ v : V, G.AreTwins u v := rfl

/-- Logical characterization of `SimpleGraph.HasTwin`. -/
@[grind =]
theorem hasTwin_iff {u : V} : G.HasTwin u ↔ ∃ v : V, G.AreTwins u v := Iff.rfl

/-- Graph isomorphisms preserve and reflect `AreTrueTwins`. -/
theorem Iso.areTrueTwins_iff (e : G ≃g H) {u v : V} :
    H.AreTrueTwins (e u) (e v) ↔ G.AreTrueTwins u v := by
  simp only [SimpleGraph.areTrueTwins_iff, e.map_adj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hwu hwv ↦ ?_, fun h w hwu hwv ↦ ?_⟩
  · simpa only [e.map_adj_iff] using
      h (e w) (e.injective.ne hwu) (e.injective.ne hwv)
  · have h' := h (e.symm w) (fun hs ↦ hwu (e.symm_apply_eq.mp hs))
      (fun hs ↦ hwv (e.symm_apply_eq.mp hs))
    simpa only [← e.map_adj_iff, e.apply_symm_apply] using h'

/-- Graph isomorphisms preserve and reflect `AreFalseTwins`. -/
theorem Iso.areFalseTwins_iff (e : G ≃g H) {u v : V} :
    H.AreFalseTwins (e u) (e v) ↔ G.AreFalseTwins u v := by
  simp only [SimpleGraph.areFalseTwins_iff, e.map_adj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · simpa only [e.map_adj_iff] using h (e w)
  · simpa only [← e.map_adj_iff, e.apply_symm_apply] using h (e.symm w)

/-- Graph isomorphisms preserve and reflect `HasTwin`. -/
theorem Iso.hasTwin_iff (e : G ≃g H) {u : V} :
    H.HasTwin (e u) ↔ G.HasTwin u := by
  simp only [SimpleGraph.hasTwin_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨e v, e.areTwins_iff.mpr hv⟩⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  exact ⟨v, e.areTwins_iff.mp hw⟩

/-- A vertex `x` is **dominated by** `y` in `G` (`G.IsDominatedBy x y`) if
`G.closedNeighborSet x ⊆ G.closedNeighborSet y`. -/
@[expose] def IsDominatedBy (G : SimpleGraph V) (x y : V) : Prop :=
  G.closedNeighborSet x ⊆ G.closedNeighborSet y

/-- Definitional unfolding of `SimpleGraph.IsDominatedBy`. -/
lemma isDominatedBy_def (G : SimpleGraph V) (x y : V) :
    G.IsDominatedBy x y = (G.closedNeighborSet x ⊆ G.closedNeighborSet y) := rfl

/-- Logical characterization of `SimpleGraph.IsDominatedBy`. -/
@[simp, grind =]
theorem isDominatedBy_iff {x y : V} :
    G.IsDominatedBy x y ↔ G.closedNeighborSet x ⊆ G.closedNeighborSet y := Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsDominatedBy`. -/
theorem Iso.isDominatedBy_iff (e : G ≃g H) {x y : V} :
    H.IsDominatedBy (e x) (e y) ↔ G.IsDominatedBy x y := by
  simp only [SimpleGraph.isDominatedBy_iff, ← e.image_closedNeighborSet]
  exact Set.image_subset_image_iff e.injective

/-- A vertex `x` is **dominated** in `G` (`G.IsDominated x`) if some vertex `y ≠ x` dominates
`x`. -/
@[expose] def IsDominated (G : SimpleGraph V) (x : V) : Prop :=
  ∃ y : V, x ≠ y ∧ G.IsDominatedBy x y

/-- Definitional unfolding of `SimpleGraph.IsDominated`. -/
lemma isDominated_def (G : SimpleGraph V) (x : V) :
    G.IsDominated x = ∃ y : V, x ≠ y ∧ G.IsDominatedBy x y := rfl

/-- Logical characterization of `SimpleGraph.IsDominated`. -/
@[simp, grind =]
theorem isDominated_iff {x : V} : G.IsDominated x ↔ ∃ y : V, x ≠ y ∧ G.IsDominatedBy x y :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsDominated`. -/
theorem Iso.isDominated_iff (e : G ≃g H) {x : V} :
    H.IsDominated (e x) ↔ G.IsDominated x := by
  simp only [SimpleGraph.isDominated_iff]
  refine ⟨fun ⟨w, hxw, hdom⟩ ↦ ⟨e.symm w, fun heq ↦ hxw ?_, ?_⟩,
    fun ⟨y, hxy, hdom⟩ ↦ ⟨e y, e.injective.ne hxy, e.isDominatedBy_iff.mpr hdom⟩⟩
  · simpa using congrArg e heq
  · simpa only [← e.isDominatedBy_iff, e.apply_symm_apply] using hdom

/-- A simple graph `G` is **distance-hereditary** if every connected induced subgraph `G.induce S`
preserves ambient graph distances: `(G.induce S).edist u v = G.edist u.1 v.1` for all
`u, v : S`. -/
@[expose] def IsDistanceHereditary (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (G.induce S).Connected → ∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val

/-- Definitional unfolding of `SimpleGraph.IsDistanceHereditary`. -/
lemma isDistanceHereditary_def (G : SimpleGraph V) :
    G.IsDistanceHereditary =
      ∀ S : Set V, (G.induce S).Connected →
          ∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val :=
  rfl

/-- Logical characterization of `SimpleGraph.IsDistanceHereditary`. -/
@[grind =]
theorem isDistanceHereditary_iff :
    G.IsDistanceHereditary ↔
      ∀ S : Set V, (G.induce S).Connected →
          ∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsDistanceHereditary` in terms of natural-number `dist`:
because `G.induce S` is connected, `(G.induce S).edist u v ≠ ⊤` and `G.edist u.1 v.1 ≠ ⊤`, so
extended distances agree iff `dist` agrees. -/
theorem isDistanceHereditary_iff_dist :
    G.IsDistanceHereditary ↔
      ∀ S : Set V, (G.induce S).Connected →
          ∀ u v : S, (G.induce S).dist u v = G.dist u.val v.val := by
  refine ⟨fun h S hS u v ↦ ?_, fun h S hS u v ↦ ?_⟩
  · simp only [SimpleGraph.dist, h S hS u v]
  · have hreachS : (G.induce S).Reachable u v := hS u v
    have hreachG : G.Reachable u.val v.val := hreachS.map (Embedding.induce S).toHom
    rw [← hreachS.coe_dist_eq_edist, ← hreachG.coe_dist_eq_edist, h S hS u v]

end Definitions

/-! ### 2. Elementary Properties and Class Inclusions -/

section ElementaryProperties

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Distinct vertices `u ≠ v` are true twins in `G` if and only if they are distinct false twins
in `Gᶜ`. -/
theorem areTrueTwins_iff_areFalseTwins_compl {u v : V} (hne : u ≠ v) :
    G.AreTrueTwins u v ↔ Gᶜ.AreFalseTwins u v := by
  simp only [SimpleGraph.areTrueTwins_iff, SimpleGraph.areFalseTwins_iff, compl_adj]
  refine ⟨fun ⟨hadj, hall⟩ ↦ ⟨fun h ↦ h.2 hadj, fun w ↦ ?_⟩,
    fun ⟨hnadj, hall⟩ ↦ ⟨not_not.mp fun h ↦ hnadj ⟨hne, h⟩, fun w hwu hwv ↦ ?_⟩⟩
  · by_cases hwu : w = u
    · subst hwu; exact iff_of_false (fun h ↦ h.1 rfl) (fun h ↦ h.2 hadj.symm)
    · by_cases hwv : w = v
      · subst hwv; exact iff_of_false (fun h ↦ h.2 hadj) (fun h ↦ h.1 rfl)
      · exact and_congr (by simp [Ne.symm hwu, Ne.symm hwv]) (not_congr (hall w hwu hwv))
  · have h' := hall w
    simp only [Ne.symm hwu, Ne.symm hwv, ne_eq, not_false_eq_true, true_and] at h'
    exact not_iff_not.mp h'

/-- Under graph complementation, `AreTrueTwins` in `Gᶜ` holds iff `u ≠ v ∧ G.AreFalseTwins u v`. -/
theorem areTrueTwins_compl_iff {u v : V} :
    Gᶜ.AreTrueTwins u v ↔ u ≠ v ∧ G.AreFalseTwins u v := by
  refine ⟨fun h ↦ ⟨h.ne, ?_⟩, fun ⟨hne, h⟩ ↦ ?_⟩
  · have h' := (areTrueTwins_iff_areFalseTwins_compl (G := Gᶜ) h.ne).mp h
    simpa only [compl_compl] using h'
  · have h' : Gᶜᶜ.AreFalseTwins u v := by simpa only [compl_compl] using h
    exact (areTrueTwins_iff_areFalseTwins_compl (G := Gᶜ) hne).mpr h'

/-- Under graph complementation, `u ≠ v ∧ Gᶜ.AreFalseTwins u v` holds iff `G.AreTrueTwins u v`. -/
theorem areFalseTwins_compl_iff {u v : V} :
    u ≠ v ∧ Gᶜ.AreFalseTwins u v ↔ G.AreTrueTwins u v :=
  ⟨fun ⟨hne, h⟩ ↦ (areTrueTwins_iff_areFalseTwins_compl hne).mpr h,
    fun h ↦ ⟨h.ne, (areTrueTwins_iff_areFalseTwins_compl h.ne).mp h⟩⟩

/-- Complementation preserves the existence of a twin vertex. -/
@[simp]
theorem hasTwin_compl_iff {u : V} : Gᶜ.HasTwin u ↔ G.HasTwin u := by
  simp only [SimpleGraph.hasTwin_iff, areTwins_compl]

/-- If `x` is dominated by `y` and `x ≠ y`, then `x` and `y` are adjacent in `G`. -/
theorem IsDominatedBy.adj_of_ne {x y : V} (hdom : G.IsDominatedBy x y) (hne : x ≠ y) :
    G.Adj x y := by
  have hx : x ∈ G.closedNeighborSet y := hdom (G.self_mem_closedNeighborSet x)
  exact (((G.mem_closedNeighborSet y x).mp hx).resolve_left hne).symm

/-- Every non-isolated simplicial vertex is dominated (by any of its neighbors). -/
theorem IsSimplicial.isDominated {x : V} (hsimp : G.IsSimplicial x)
    (hne : (G.neighborSet x).Nonempty) : G.IsDominated x := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨y, hy.ne, fun z hz ↦ ?_⟩
  rcases (G.mem_closedNeighborSet x z).mp hz with rfl | hxz
  · exact G.neighborSet_subset_closedNeighborSet y hy.symm
  · by_cases hzy : z = y
    · subst hzy; exact G.self_mem_closedNeighborSet z
    · exact G.neighborSet_subset_closedNeighborSet y (SimpleGraph.isSimplicial_iff.mp hsimp hy hxz
        (Ne.symm hzy))

/-- In a connected nontrivial graph, every simplicial vertex is dominated. -/
theorem IsSimplicial.isDominated_of_connected [Nontrivial V] (hconn : G.Connected) {x : V}
    (hsimp : G.IsSimplicial x) : G.IsDominated x := by
  obtain ⟨y, hne⟩ := exists_ne x
  obtain ⟨z, hxz⟩ := (hconn x y).nonempty_neighborSet_left hne.symm
  exact hsimp.isDominated ⟨z, hxz⟩

/-- Every pendant vertex in a finite graph is dominated (by its unique neighbor). -/
theorem IsPendant.isDominated [Fintype V] [DecidableRel G.Adj] {x : V} (hpend : G.IsPendant x) :
    G.IsDominated x := by
  obtain ⟨y, hxy, huniq⟩ := hpend.existsUnique_adj
  refine ⟨y, hxy.ne, fun z hz ↦ ?_⟩
  rcases (G.mem_closedNeighborSet x z).mp hz with rfl | hxz
  · exact G.neighborSet_subset_closedNeighborSet y hxy.symm
  · exact (huniq z hxz) ▸ G.self_mem_closedNeighborSet y

private noncomputable def embeddingInduceRangeComplIso (f : G ↪g H) (S : Set V) :
    G.induce S ≃g H.induce (f '' S) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨f x, x, hx, rfl⟩
      invFun := fun y ↦ ⟨Classical.choose y.property, (Classical.choose_spec y.property).1⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext
        exact f.injective (Classical.choose_spec (⟨x, hx, rfl⟩ : f x ∈ f '' S)).2
      right_inv := fun ⟨w, hw⟩ ↦ by
        ext
        exact (Classical.choose_spec hw).2 }
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact f.map_adj_iff

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves
distance-hereditariness. -/
theorem Embedding.isDistanceHereditary (f : G ↪g H) (hH : H.IsDistanceHereditary) :
    G.IsDistanceHereditary := by
  intro S hS u v
  let e : G.induce S ≃g H.induce (f '' S) := embeddingInduceRangeComplIso f S
  have hS' : (H.induce (f '' S)).Connected := e.connected_iff.mp hS
  have heq := hH (f '' S) hS' (e u) (e v)
  rw [e.edist_eq] at heq
  change (G.induce S).edist u v = H.edist (f u.val) (f v.val) at heq
  exact le_antisymm (heq ▸ f.toHom.edist_le u.val v.val) ((Embedding.induce S).toHom.edist_le u v)

/-- Hereditary closure: every induced subgraph of a distance-hereditary graph is
distance-hereditary. -/
theorem IsDistanceHereditary.induce (hG : G.IsDistanceHereditary) (S : Set V) :
    (G.induce S).IsDistanceHereditary :=
  (Embedding.induce S).isDistanceHereditary hG

/-- Graph isomorphisms preserve and reflect `IsDistanceHereditary`. -/
theorem Iso.isDistanceHereditary_iff (e : G ≃g H) :
    G.IsDistanceHereditary ↔ H.IsDistanceHereditary :=
  ⟨e.symm.toEmbedding.isDistanceHereditary, e.toEmbedding.isDistanceHereditary⟩

/-- Every simple graph on a subsingleton vertex type is distance-hereditary. -/
theorem isDistanceHereditary_of_subsingleton [Subsingleton V] : G.IsDistanceHereditary := by
  intro S _ u v
  have huv : u = v := Subsingleton.elim u v
  subst huv
  simp

/-- Every edgeless simple graph `⊥` is distance-hereditary. -/
@[simp]
theorem isDistanceHereditary_bot : (⊥ : SimpleGraph V).IsDistanceHereditary := by
  intro S hS u v
  have huv : u = v := by
    obtain ⟨p⟩ := hS u v
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  subst huv
  simp

/-- Every complete simple graph `⊤` is distance-hereditary. -/
@[simp]
theorem isDistanceHereditary_top : (⊤ : SimpleGraph V).IsDistanceHereditary := by
  intro S _ u v
  by_cases huv : u = v
  · subst huv; simp
  · have hne : u.val ≠ v.val := Subtype.coe_ne_coe.mpr huv
    rw [edist_eq_one_iff_adj.mpr (show (⊤ : SimpleGraph V).Adj u.val v.val from hne),
      edist_eq_one_iff_adj.mpr (show ((⊤ : SimpleGraph V).induce S).Adj u v from hne)]

private lemma ediam_le_two_of_isCograph_of_connected {W : Type*} {K : SimpleGraph W}
    (hK : K.IsCograph) (hconn : K.Connected) : K.ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_contra! hgt
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  have hlen : 3 ≤ p.length := by
    have hlt : 2 < (K.dist u v : ℕ∞) := by rwa [(hconn u v).coe_dist_eq_edist]
    rw [hp]
    exact Nat.lt_of_lt_of_le (Nat.cast_lt.mp hlt) le_rfl
  let a := p.getVert 0
  let b := p.getVert 1
  let c := p.getVert 2
  let d := p.getVert 3
  have hab : K.Adj a b := p.adj_getVert_succ (by omega)
  have hbc : K.Adj b c := p.adj_getVert_succ (by omega)
  have hcd : K.Adj c d := p.adj_getVert_succ (by omega)
  have hdist (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
      K.dist (p.getVert i) (p.getVert j) = j - i := by
    apply le_antisymm
    · have htake : ((p.drop i).take (j - i)).length ≤ j - i :=
        (Walk.take_length _ _).trans_le (min_le_left _ _)
      have heq : (p.drop i).getVert (j - i) = p.getVert j := by
        rw [p.drop_getVert i (j - i), Nat.add_sub_of_le hij]
      let q : K.Walk (p.getVert i) (p.getVert j) := ((p.drop i).take (j - i)).copy rfl heq
      exact (K.dist_le q).trans (by rw [Walk.length_copy]; exact htake)
    · have hp_len : p.length = K.dist u v := hp
      have h1 : K.dist u (p.getVert i) ≤ i :=
        (K.dist_le (p.take i)).trans ((Walk.take_length _ _).trans_le (min_le_left _ _))
      have h2 : K.dist (p.getVert j) v ≤ p.length - j := by
        simpa [Walk.drop_length] using K.dist_le (p.drop j)
      have htri1 : K.dist u v ≤ K.dist u (p.getVert i) + K.dist (p.getVert i) v :=
        hconn.dist_triangle
      have htri2 : K.dist (p.getVert i) v ≤
          K.dist (p.getVert i) (p.getVert j) + K.dist (p.getVert j) v :=
        hconn.dist_triangle
      omega
  have not_adj_of_dist_ge_two {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ p.length) :
      ¬ K.Adj (p.getVert i) (p.getVert j) := fun hadj ↦ by
    have hd1 : K.dist (p.getVert i) (p.getVert j) = 1 := by
      simp [SimpleGraph.dist, edist_eq_one_iff_adj.mpr hadj]
    have hdj := hdist i j (by omega) hj
    omega
  exact (isCograph_iff_forall_four.mp hK) a b c d
    ⟨hab, hbc, hcd,
      not_adj_of_dist_ge_two (by omega) (by omega),
      not_adj_of_dist_ge_two (by omega) (by omega),
      not_adj_of_dist_ge_two (by omega) (by omega)⟩

/-- Every cograph (`P₄`-free graph) is distance-hereditary. -/
theorem IsCograph.isDistanceHereditary (hG : G.IsCograph) : G.IsDistanceHereditary := by
  intro S hS u v
  have hS_cograph : (G.induce S).IsCograph := hG.induce S
  have hdiam : (G.induce S).ediam ≤ 2 := ediam_le_two_of_isCograph_of_connected hS_cograph hS
  have hind_le : (G.induce S).edist u v ≤ 2 := edist_le_ediam.trans hdiam
  have hle : G.edist u.val v.val ≤ (G.induce S).edist u v :=
    G.edist_le_edist_induce S u.property v.property
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hposG : 0 < G.edist u.val v.val := G.edist_pos_of_ne (Subtype.coe_ne_coe.mpr huv)
    have honeG : 1 ≤ G.edist u.val v.val := Order.one_le_iff_pos.mpr hposG
    have hle1 : G.edist u.val v.val ≤ 2 := hle.trans hind_le
    rcases le_or_gt (G.edist u.val v.val) 1 with hG1 | hG2
    · have hG_eq1 : G.edist u.val v.val = 1 := le_antisymm hG1 honeG
      have hadj : G.Adj u.val v.val := edist_eq_one_iff_adj.mp hG_eq1
      have hadjS : (G.induce S).Adj u v := hadj
      rw [hG_eq1, edist_eq_one_iff_adj.mpr hadjS]
    · have hG_eq2 : G.edist u.val v.val = 2 := by
        have : (2 : ℕ∞) ≤ G.edist u.val v.val := by
          have : ((1 : ℕ) : ℕ∞) + 1 ≤ G.edist u.val v.val := Order.add_one_le_of_lt hG2
          simpa [one_add_one_eq_two] using this
        exact le_antisymm hle1 this
      exact le_antisymm (hind_le.trans (le_of_eq hG_eq2.symm)) hle

/-- Every acyclic graph (forest) is distance-hereditary. -/
theorem IsAcyclic.isDistanceHereditary (hG : G.IsAcyclic) : G.IsDistanceHereditary := by
  intro S hS u v
  obtain ⟨q, hq⟩ := (hS u v).exists_walk_length_eq_edist
  have hq_path : q.IsPath :=
    Walk.isPath_of_length_eq_dist q (by rw [SimpleGraph.dist, ← hq, ENat.toNat_natCast])
  let f : G.induce S →g G := (Embedding.induce (G := G) S).toHom
  let p : G.Walk (f u) (f v) := q.map f
  have hp_path : p.IsPath := hq_path.map (Embedding.induce (G := G) S).injective
  obtain ⟨r, hr⟩ := ((hS u v).map f).exists_walk_length_eq_edist
  have hr_path : r.IsPath :=
    Walk.isPath_of_length_eq_dist r (by rw [SimpleGraph.dist, ← hr, ENat.toNat_natCast])
  have hp_eq_r : p = r :=
    Subtype.mk.inj <| hG.subsingleton_path (f u) (f v) |>.elim ⟨p, hp_path⟩ ⟨r, hr_path⟩
  rw [← hq, ← Walk.length_map f q]
  change (p.length : ℕ∞) = G.edist (f u) (f v)
  rw [hp_eq_r, hr]

end ElementaryProperties

/-! ### 3. The Bandelt–Mulder Theorem -/

section BandeltMulder

private lemma three_le_edist_of_forall_two_false {V : Type*} {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hno2 : ∀ w : V, G.Adj u w → ¬ G.Adj w v) : (3 : ℕ∞) ≤ G.edist u v := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by norm_num]
  refine Order.add_one_le_of_lt (G.two_lt_edist_iff.mpr ⟨hne, hnadj, ?_⟩)
  ext w
  simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
  intro huw hwv
  exact hno2 w huw hwv.symm

private lemma three_le_dist_of_forall_two_false {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hno2 : ∀ w : V, G.Adj u w → ¬ G.Adj w v) : 3 ≤ G.dist u v := by
  have h := three_le_edist_of_forall_two_false hne hnadj hno2
  rw [← (hconn u v).coe_dist_eq_edist] at h
  exact_mod_cast h

private lemma walk_length_takeUntil_add_dropUntil {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
  rw [← Walk.length_append, Walk.take_spec]

private lemma eq_end_of_mem_support_of_adj_dist {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u a z y : V} (p : G.Walk u a) (hp : p.length = G.dist u a)
    (hz : z ∈ p.support) (hzy : G.Adj z y) (hdist : G.dist u a + 1 ≤ G.dist u y) :
    z = a := by
  classical
  have htri : G.dist u y ≤ G.dist u z + 1 := by
    have := hconn.dist_triangle (u := u) (v := z) (w := y)
    have h1 : G.dist z y = 1 := by simp [SimpleGraph.dist, edist_eq_one_iff_adj.mpr hzy]
    omega
  have htake : p.length ≤ (p.takeUntil z hz).length := by
    have := G.dist_le (p.takeUntil z hz)
    omega
  have hsum := walk_length_takeUntil_add_dropUntil p hz
  have hdrop : (p.dropUntil z hz).length = 0 := by omega
  exact Walk.eq_of_length_eq_zero hdrop

private lemma exists_boundary_mem_support_of_map_induce {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u v : S} (q : (G.induce S).Walk u v) (P : Set V)
    (hu : u.val ∈ P) (hv : v.val ∉ P) :
    ∃ a b : S, a.val ∈ P ∧ b.val ∉ P ∧ G.Adj a.val b.val ∧ b ∈ q.support := by
  let w := q.map (Embedding.induce S).toHom
  obtain ⟨d, hd_mem, hd_in, hd_out⟩ :=
    w.exists_boundary_dart P (show (Embedding.induce S).toHom u ∈ P from hu)
      (show (Embedding.induce S).toHom v ∉ P from hv)
  have hd_fst : d.fst ∈ w.support := w.dart_fst_mem_support_of_mem_darts hd_mem
  have hd_snd : d.snd ∈ w.support := w.dart_snd_mem_support_of_mem_darts hd_mem
  dsimp only [w] at hd_fst hd_snd
  rw [Walk.support_map, List.mem_map] at hd_fst hd_snd
  obtain ⟨a, _, ha_eq⟩ := hd_fst
  obtain ⟨b, hb_mem, hb_eq⟩ := hd_snd
  change a.val = d.fst at ha_eq
  change b.val = d.snd at hb_eq
  exact ⟨a, b, ha_eq ▸ hd_in, hb_eq ▸ hd_out, ha_eq ▸ hb_eq ▸ d.adj, hb_mem⟩

private lemma bottleneck_entry_contradiction {V : Type*} {G : SimpleGraph V}
    (hG : G.IsDistanceHereditary) {S P : Set V} (hS_conn : (G.induce S).Connected)
    {u a v : V} (huP : u ∈ P) (huS : u ∈ S) (hvS : v ∈ S) (hvP : v ∉ P)
    (hav : a ≠ v) (huv_dist : G.dist u v ≤ G.dist u a)
    (h_entry : ∀ w ∈ S, w ∉ P → (∃ z ∈ P, G.Adj z w) → w = a) : False := by
  classical
  obtain ⟨q, hq⟩ := (hS_conn ⟨u, huS⟩ ⟨v, hvS⟩).exists_walk_length_eq_dist
  obtain ⟨x_in, x_out, hx_in, hx_out, hx_adj, hx_mem⟩ :=
    exists_boundary_mem_support_of_map_induce q P huP hvP
  have hx_eq : x_out.val = a := h_entry x_out.val x_out.property hx_out ⟨x_in.val, hx_in, hx_adj⟩
  have htake : G.dist u a ≤ (q.takeUntil x_out hx_mem).length := by
    have hd := G.dist_le ((q.takeUntil x_out hx_mem).map (Embedding.induce S).toHom)
    change G.dist u x_out.val ≤
      ((q.takeUntil x_out hx_mem).map (Embedding.induce S).toHom).length at hd
    rw [Walk.length_map] at hd
    rwa [hx_eq] at hd
  have hdrop : 1 ≤ (q.dropUntil x_out hx_mem).length := by
    by_contra! h0
    have hxv : x_out = ⟨v, hvS⟩ :=
      Walk.eq_of_length_eq_zero (p := q.dropUntil x_out hx_mem) (by omega)
    exact hav (hx_eq.symm.trans (congrArg Subtype.val hxv))
  have hsum := walk_length_takeUntil_add_dropUntil q hx_mem
  have heq_dh := (isDistanceHereditary_iff_dist.mp hG) S hS_conn ⟨u, huS⟩ ⟨v, hvS⟩
  change (G.induce S).dist ⟨u, huS⟩ ⟨v, hvS⟩ = G.dist u v at heq_dh
  have h_uv_len : G.dist u v = q.length := heq_dh.symm.trans hq.symm
  omega

private lemma cograph_of_all_adj_common {V : Type*} {G : SimpleGraph V}
    (hG : G.IsDistanceHereditary) {S : Set V} {x : V}
    (hS : ∀ a ∈ S, G.Adj x a) : (G.induce S).IsCograph := by
  rw [isCograph_iff_forall_four]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hne_ad : a ≠ d := by rintro rfl; exact hnac hcd.symm
  have h12 : (G.induce ({a, b, c, d} : Set V)).Adj ⟨a, by simp⟩ ⟨b, by simp⟩ := hab
  have h23 : (G.induce ({a, b, c, d} : Set V)).Adj ⟨b, by simp⟩ ⟨c, by simp⟩ := hbc
  have h34 : (G.induce ({a, b, c, d} : Set V)).Adj ⟨c, by simp⟩ ⟨d, by simp⟩ := hcd
  have hS4_conn : (G.induce ({a, b, c, d} : Set V)).Connected := by
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨a, by simp⟩⟩⟩
    have reach_a (z : ({a, b, c, d} : Set V)) :
        (G.induce ({a, b, c, d} : Set V)).Reachable ⟨a, by simp⟩ z := by
      rcases z with ⟨w, hw⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Reachable.rfl
      · exact h12.reachable
      · exact h12.reachable.trans h23.reachable
      · exact h12.reachable.trans (h23.reachable.trans h34.reachable)
    exact (reach_a u).symm.trans (reach_a v)
  have heq := hG {a, b, c, d} hS4_conn ⟨a, by simp⟩ ⟨d, by simp⟩
  have hG_edist : G.edist a d ≤ 2 := by
    simpa using (Walk.cons (hS a ha).symm (Walk.cons (hS d hd) Walk.nil) : G.Walk a d).edist_le
  have h4_edist : (3 : ℕ∞) ≤ (G.induce ({a, b, c, d} : Set V)).edist ⟨a, by simp⟩ ⟨d, by simp⟩ := by
    refine three_le_edist_of_forall_two_false (Subtype.coe_ne_coe.mp hne_ad) hnad ?_
    rintro ⟨w, hw⟩ haw hwd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwa | hwb | hwc | hwd'
    · exact G.loopless.irrefl w (hwa ▸ haw)
    · exact hnbd (hwb ▸ hwd)
    · exact hnac (hwc ▸ haw)
    · exact G.loopless.irrefl w (hwd' ▸ hwd)
  have : (3 : ℕ∞) ≤ 2 := h4_edist.trans (heq.symm ▸ hG_edist)
  exact absurd this (by decide)

private lemma adj_dist_diff_le_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u x y : V) (hxy : G.Adj x y) :
    G.dist u x ≤ G.dist u y + 1 ∧ G.dist u y ≤ G.dist u x + 1 := by
  have h1 : G.dist u x ≤ G.dist u y + G.dist y x := hconn.dist_triangle
  have h2 : G.dist u y ≤ G.dist u x + G.dist x y := hconn.dist_triangle
  have hd : G.dist x y = 1 := by simp [SimpleGraph.dist, edist_eq_one_iff_adj.mpr hxy]
  have hd' : G.dist y x = 1 := by simp [SimpleGraph.dist, edist_eq_one_iff_adj.mpr hxy.symm]
  omega

private lemma min_neighbor_dist_eq_sub_one {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (u : V) {i : ℕ} {x a : V} (hx : G.dist u x = i) (hax : G.Adj a x) :
    i - 1 ≤ G.dist u a := by
  have := (adj_dist_diff_le_one hconn u a x hax).2
  omega

private lemma exists_adj_dist_sub_one {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (u : V) {i : ℕ} (hi : 1 ≤ i) {x : V} (hx : G.dist u x = i) :
    ∃ a : V, G.dist u a = i - 1 ∧ G.Adj a x := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u x
  have hp_len : p.length = i := hp.trans hx
  have hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  refine ⟨p.penultimate, ?_, p.adj_penultimate hnp⟩
  have h_drop : (p.dropLast).length = i - 1 := by rw [Walk.length_dropLast]; omega
  have h_le : G.dist u p.penultimate ≤ i - 1 := by simpa [h_drop] using G.dist_le p.dropLast
  have h_ge := min_neighbor_dist_eq_sub_one hconn u hx (p.adj_penultimate hnp)
  omega

private lemma reachable_induce_of_takeUntil_list {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u a : V} (p : G.Walk u a) (hS : ∀ w ∈ p.support, w ∈ S)
    {w : V} (hw : w ∈ p.support) :
    (G.induce S).Reachable ⟨u, hS u p.start_mem_support⟩ ⟨w, hS w hw⟩ := by
  classical
  exact reachable_induce_iff.mpr ⟨p.takeUntil w hw,
    fun t ht ↦ hS t (p.support_takeUntil_subset_support hw ht)⟩

private lemma mk_induce_adj {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (h : G.Adj a b) : (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := h

private lemma one_le_dist_of_adj_dist_eq_sub_one {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u a x : V} {i : ℕ}
    (ha : G.dist u a = i - 1) (hx : G.dist u x = i) (hax : G.Adj a x) : 1 ≤ i := by
  by_contra! hlt
  have hi0 : i = 0 := by omega
  subst hi0
  have hua : u = a := hconn.dist_eq_zero_iff.mp ha
  have hux : u = x := hconn.dist_eq_zero_iff.mp hx
  exact hax.ne (hua.symm.trans hux)

private lemma layer_adj_prev_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsDistanceHereditary)
    (u : V) {i : ℕ} {x y : V} (hx : G.dist u x = i) (hy : G.dist u y = i)
    (hxy : G.Adj x y) (hconn : G.Connected) {a : V} (ha_dist : G.dist u a = i - 1)
    (hax : G.Adj a x) : G.Adj a y := by
  classical
  by_contra hnay
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u a
  have hp_dist : p.length = i - 1 := hp.trans ha_dist
  let S : Set V := {z | z ∈ p.support} ∪ {x, y}
  have hS_supp : ∀ w ∈ p.support, w ∈ S := fun _ hw ↦ Or.inl hw
  have haS : a ∈ S := hS_supp a p.end_mem_support
  have hxS : x ∈ S := Or.inr (Or.inl rfl)
  have hyS : y ∈ S := Or.inr (Or.inr rfl)
  have hS_conn : (G.induce S).Connected := by
    refine (connected_iff _).mpr ⟨fun v₁ v₂ ↦ ?_, ⟨⟨u, hS_supp u p.start_mem_support⟩⟩⟩
    have reach_u (z : S) : (G.induce S).Reachable ⟨u, hS_supp u p.start_mem_support⟩ z := by
      rcases z with ⟨w, hwp | rfl | rfl⟩
      · exact reachable_induce_of_takeUntil_list p hS_supp hwp
      · exact (reachable_induce_of_takeUntil_list p hS_supp p.end_mem_support).trans
          (mk_induce_adj haS hxS hax).reachable
      · exact (reachable_induce_of_takeUntil_list p hS_supp p.end_mem_support).trans
          ((mk_induce_adj haS hxS hax).reachable.trans (mk_induce_adj hxS hyS hxy).reachable)
    exact (reach_u v₁).symm.trans (reach_u v₂)
  have hu_dist_bound : ∀ z ∈ p.support, G.dist u z ≤ i - 1 := fun z hz ↦
    (G.dist_le (p.takeUntil z hz)).trans ((p.length_takeUntil_le_length hz).trans hp_dist.le)
  have hi1 : 1 ≤ i := one_le_dist_of_adj_dist_eq_sub_one hconn ha_dist hx hax
  have h_no_y : ∀ z ∈ p.support, ¬ G.Adj z y := fun z hz hzy ↦ by
    have hza := eq_end_of_mem_support_of_adj_dist hconn p hp hz hzy (by omega)
    exact hnay (hza ▸ hzy)
  refine bottleneck_entry_contradiction hG hS_conn (P := {z | z ∈ p.support}) (a := x) (v := y)
    p.start_mem_support (hS_supp u p.start_mem_support)
    (Or.inr (Or.inr rfl)) (fun hm ↦ by have hbm := hu_dist_bound y hm; omega)
    hxy.ne (by omega) ?_
  rintro w (hwp | rfl | rfl) hwP ⟨z, hzP, hzw⟩
  · exact absurd hwp hwP
  · rfl
  · exact absurd hzw (h_no_y z hzP)

private lemma areTwins_of_induce_areTwins {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (htw : (G.induce S).AreTwins ⟨a, ha⟩ ⟨b, hb⟩)
    (hnb : ∀ w : V, w ∉ S → (G.Adj a w ↔ G.Adj b w)) : G.HasTwinPair := by
  have hne : a ≠ b := fun h ↦ htw.ne (Subtype.ext h)
  refine hasTwinPair_iff.mpr ⟨a, b, areTwins_iff.mpr ⟨hne, fun w hwa hwb ↦ ?_⟩⟩
  by_cases hwS : w ∈ S
  · exact htw.adj_iff (w := ⟨w, hwS⟩) (Subtype.coe_ne_coe.mp hwa) (Subtype.coe_ne_coe.mp hwb)
  · exact hnb w hwS

private lemma connected_bm_aux_top_edge {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsDistanceHereditary) (hconn : G.Connected) (u : V) {k : ℕ} (hk : 1 ≤ k)
    (hk_max : ∀ v : V, G.dist u v ≤ k)
    {p q : V} (hp : G.dist u p = k) (hq : G.dist u q = k) (hpq : G.Adj p q) :
    G.HasTwinPair := by
  classical
  let Lk : Set V := {v | G.dist u v = k}
  let C : (G.induce Lk).ConnectedComponent := (G.induce Lk).connectedComponentMk ⟨p, hp⟩
  let S : Set V := {a | G.dist u a = k - 1 ∧ G.Adj a p}
  have hS_ne : S.Nonempty := exists_adj_dist_sub_one hconn u hk hp
  have hC_nt : Nontrivial C.supp := by
    have hp_mem : (⟨p, hp⟩ : Lk) ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
    have hq_mem : (⟨q, hq⟩ : Lk) ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp hp_mem (show (G.induce Lk).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq)
    have hpq_ne : (⟨p, hp⟩ : Lk) ≠ ⟨q, hq⟩ := fun h ↦ hpq.ne (congrArg Subtype.val h)
    exact ⟨⟨⟨p, hp⟩, hp_mem⟩, ⟨⟨q, hq⟩, hq_mem⟩, fun h ↦ hpq_ne (congrArg Subtype.val h)⟩
  have hC_sub_adj : ∀ z : C.supp, ∀ a : V, (G.dist u a = k - 1 ∧ G.Adj a z.val.val) ↔ a ∈ S := by
    intro z a
    have hreach : (G.induce Lk).Reachable ⟨p, hp⟩ z.val :=
      ConnectedComponent.eq.mp ((C.mem_supp_iff z.val).mp z.property).symm
    obtain ⟨w⟩ := hreach
    suffices ∀ {x y : Lk} (r : (G.induce Lk).Walk x y) (b : V),
        (G.dist u b = k - 1 ∧ G.Adj b x.val) ↔ (G.dist u b = k - 1 ∧ G.Adj b y.val) from
      (this w a).symm
    intro x y r b
    induction r with
    | nil => rfl
    | @cons x₁ x₂ x₃ hadj _ ih =>
      have heq : (G.dist u b = k - 1 ∧ G.Adj b x₁.val) ↔
          (G.dist u b = k - 1 ∧ G.Adj b x₂.val) :=
        ⟨fun ⟨hb1, hbx₁⟩ ↦ ⟨hb1, layer_adj_prev_eq hG u x₁.property x₂.property hadj hconn hb1
            hbx₁⟩,
         fun ⟨hb1, hbx₂⟩ ↦ ⟨hb1, layer_adj_prev_eq hG u x₂.property x₁.property hadj.symm hconn
             hb1 hbx₂⟩⟩
      exact heq.trans ih
  obtain ⟨a₀, ha₀_dist, ha₀_p⟩ := hS_ne
  let T : Set V := {z : V | ∃ hz : z ∈ Lk, (⟨z, hz⟩ : Lk) ∈ C.supp}
  have hT_cograph : (G.induce T).IsCograph :=
    cograph_of_all_adj_common hG
      fun a ⟨haLk, haC⟩ ↦ ((hC_sub_adj ⟨⟨a, haLk⟩, haC⟩ a₀).mpr ⟨ha₀_dist, ha₀_p⟩).2
  let e : (G.induce Lk).induce C.supp ≃g G.induce T :=
    { toEquiv :=
        { toFun := fun ⟨⟨z, hz⟩, hzC⟩ ↦ ⟨z, hz, hzC⟩
          invFun := fun z ↦
            let h : ∃ hz : z.val ∈ Lk, (⟨z.val, hz⟩ : Lk) ∈ C.supp := z.property
            ⟨⟨z.val, h.choose⟩, h.choose_spec⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hC_cograph : ((G.induce Lk).induce C.supp).IsCograph := (e.isCograph_iff).mpr hT_cograph
  obtain ⟨⟨⟨x₁, hx₁Lk⟩, hx₁C⟩, ⟨⟨x₂, hx₂Lk⟩, hx₂C⟩, htw⟩ :=
    hasTwinPair_iff.mp (@IsCograph.hasTwinPair _ _ hC_nt _ hC_cograph)
  have htwT : (G.induce T).AreTwins ⟨x₁, hx₁Lk, hx₁C⟩ ⟨x₂, hx₂Lk, hx₂C⟩ :=
    (e.areTwins_iff).mpr htw
  refine areTwins_of_induce_areTwins (S := T) ⟨hx₁Lk, hx₁C⟩ ⟨hx₂Lk, hx₂C⟩ htwT fun w hwT ↦ ?_
  have hw_bound := hk_max w
  by_cases hwLk : G.dist u w = k
  · have hwC : (⟨w, hwLk⟩ : Lk) ∉ C.supp := fun hmem ↦ hwT ⟨hwLk, hmem⟩
    exact iff_of_false
      (fun hadj ↦ hwC (C.mem_supp_of_adj_mem_supp hx₁C
        (show (G.induce Lk).Adj ⟨x₁, hx₁Lk⟩ ⟨w, hwLk⟩ from hadj)))
      (fun hadj ↦ hwC (C.mem_supp_of_adj_mem_supp hx₂C
        (show (G.induce Lk).Adj ⟨x₂, hx₂Lk⟩ ⟨w, hwLk⟩ from hadj)))
  · have hw_dist_or (x : V) (hx : G.dist u x = k) (hadj : G.Adj x w) : G.dist u w = k - 1 := by
      have := (adj_dist_diff_le_one hconn u x w hadj).1
      omega
    refine ⟨fun hxw ↦ ?_, fun hxw ↦ ?_⟩
    · have hwS : w ∈ S := (hC_sub_adj ⟨⟨x₁, hx₁Lk⟩, hx₁C⟩ w).mp
        ⟨hw_dist_or x₁ hx₁Lk hxw, hxw.symm⟩
      exact ((hC_sub_adj ⟨⟨x₂, hx₂Lk⟩, hx₂C⟩ w).mpr hwS).2.symm
    · have hwS : w ∈ S := (hC_sub_adj ⟨⟨x₂, hx₂Lk⟩, hx₂C⟩ w).mp
        ⟨hw_dist_or x₂ hx₂Lk hxw, hxw.symm⟩
      exact ((hC_sub_adj ⟨⟨x₁, hx₁Lk⟩, hx₁C⟩ w).mpr hwS).2.symm

private lemma indep_layer_claim_a {V : Type*} {G : SimpleGraph V} (hG : G.IsDistanceHereditary)
    (hconn : G.Connected) (u : V) {k : ℕ}
    {x : V} (hx : G.dist u x = k) {a b : V} (ha_dist : G.dist u a = k - 1)
    (hb_dist : G.dist u b = k - 1) (hxa : G.Adj x a) (hxb : G.Adj x b)
    {c : V} (hc_dist : G.dist u c = k - 2) (hca : G.Adj c a) : G.Adj c b := by
  classical
  by_contra hncb
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u c
  have hp_len : p.length = k - 2 := hp.trans hc_dist
  let S : Set V := {z | z ∈ p.support} ∪ {a, x, b}
  have hS_supp : ∀ w ∈ p.support, w ∈ S := fun _ hw ↦ Or.inl hw
  have hcS : c ∈ S := hS_supp c p.end_mem_support
  have haS : a ∈ S := Or.inr (Or.inl rfl)
  have hxS : x ∈ S := Or.inr (Or.inr (Or.inl rfl))
  have hbS : b ∈ S := Or.inr (Or.inr (Or.inr rfl))
  have hS_conn : (G.induce S).Connected := by
    refine (connected_iff _).mpr ⟨fun v₁ v₂ ↦ ?_, ⟨⟨u, hS_supp u p.start_mem_support⟩⟩⟩
    have reach_u (z : S) : (G.induce S).Reachable ⟨u, hS_supp u p.start_mem_support⟩ z := by
      rcases z with ⟨w, hwp | rfl | rfl | rfl⟩
      · exact reachable_induce_of_takeUntil_list p hS_supp hwp
      · exact (reachable_induce_of_takeUntil_list p hS_supp p.end_mem_support).trans
          (mk_induce_adj hcS haS hca).reachable
      · exact (reachable_induce_of_takeUntil_list p hS_supp p.end_mem_support).trans
          ((mk_induce_adj hcS haS hca).reachable.trans (mk_induce_adj haS hxS hxa.symm).reachable)
      · exact (reachable_induce_of_takeUntil_list p hS_supp p.end_mem_support).trans
          ((mk_induce_adj hcS haS hca).reachable.trans
            ((mk_induce_adj haS hxS hxa.symm).reachable.trans
              (mk_induce_adj hxS hbS hxb).reachable))
    exact (reach_u v₁).symm.trans (reach_u v₂)
  have hu_dist_bound : ∀ z ∈ p.support, G.dist u z ≤ k - 2 := fun z hz ↦
    (G.dist_le (p.takeUntil z hz)).trans ((p.length_takeUntil_le_length hz).trans hp_len.le)
  have hk2 : 2 ≤ k := by
    have h1 := one_le_dist_of_adj_dist_eq_sub_one hconn (i := k - 1) hc_dist ha_dist hca
    omega
  have hno_p : ∀ z ∈ p.support, ¬ G.Adj z x := fun z hz hzx ↦ by
    have := hu_dist_bound z hz; have := (adj_dist_diff_le_one hconn u z x hzx).2; omega
  have hno_pb : ∀ z ∈ p.support, ¬ G.Adj z b := fun z hz hzb ↦ by
    have hzc := eq_end_of_mem_support_of_adj_dist hconn p hp hz hzb (by omega)
    exact hncb (hzc ▸ hzb)
  refine bottleneck_entry_contradiction hG hS_conn (P := {z | z ∈ p.support}) (a := a) (v := b)
    p.start_mem_support (hS_supp u p.start_mem_support)
    (Or.inr (Or.inr (Or.inr rfl))) (fun hm ↦ by have hbm := hu_dist_bound b hm; omega)
    (fun hab ↦ hncb (hab ▸ hca)) (by omega) ?_
  rintro w (hwp | rfl | rfl | rfl) hwP ⟨z, hzP, hzw⟩
  · exact absurd hwp hwP
  · rfl
  · exact absurd hzw (hno_p z hzP)
  · exact absurd hzw (hno_pb z hzP)

private lemma indep_layer_claim_b {V : Type*} {G : SimpleGraph V} (hG : G.IsDistanceHereditary)
    (hconn : G.Connected) (u : V) {k : ℕ} (hk2 : 2 ≤ k)
    {x : V} (hx : G.dist u x = k) {a b z : V}
    (hb_dist : G.dist u b = k - 1) (hz_dist : G.dist u z = k - 1)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hnxz : ¬ G.Adj x z) (hza : G.Adj z a) :
    G.Adj z b := by
  classical
  by_contra hnzb
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u z
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u b
  have hp_len : p.length = k - 1 := hp.trans hz_dist
  have hq_len : q.length = k - 1 := hq.trans hb_dist
  let W : Set V := {w | w ∈ p.support} ∪ {w | w ∈ q.support}
  have hno_adj_W_x_except_b : ∀ w ∈ W, G.Adj w x → w = b := by
    rintro w (hm | hm) hwx
    · have hwz := eq_end_of_mem_support_of_adj_dist hconn p hp hm hwx (by omega)
      exact absurd (hwz ▸ hwx.symm) hnxz
    · exact eq_end_of_mem_support_of_adj_dist hconn q hq hm hwx (by omega)
  let S : Set V := insert x W
  have hxS : x ∈ S := Or.inl rfl
  have hbS : b ∈ S := Or.inr (Or.inr (Set.mem_ofPred_eq.mpr q.end_mem_support))
  have hS_conn : (G.induce S).Connected := by
    refine (connected_iff _).mpr ⟨fun v₁ v₂ ↦ ?_, ⟨⟨x, hxS⟩⟩⟩
    have reach_u (v : S) :
        (G.induce S).Reachable ⟨u, Or.inr (Or.inl p.start_mem_support)⟩ v := by
      rcases v with ⟨w, rfl | (hwp | hwq)⟩
      · refine (show (G.induce S).Reachable ⟨u, Or.inr (Or.inl p.start_mem_support)⟩ ⟨b, hbS⟩ from
          reachable_induce_iff.mpr ⟨q, fun t ht ↦ ?_⟩).trans
          (mk_induce_adj hbS hxS hxb.symm).reachable
        exact Set.mem_insert_of_mem _ (Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ht))
      · refine reachable_induce_iff.mpr ⟨p.takeUntil w hwp, fun t ht ↦ ?_⟩
        exact Set.mem_insert_of_mem _ (Set.mem_union_left _
          (Set.mem_ofPred_eq.mpr (p.support_takeUntil_subset_support hwp ht)))
      · refine reachable_induce_iff.mpr ⟨q.takeUntil w hwq, fun t ht ↦ ?_⟩
        exact Set.mem_insert_of_mem _ (Set.mem_union_right _
          (Set.mem_ofPred_eq.mpr (q.support_takeUntil_subset_support hwq ht)))
    exact (reach_u v₁).symm.trans (reach_u v₂)
  have h_zx_G : G.dist z x ≤ 2 := by
    have hed : G.edist z x ≤ 2 := by
      simpa using (Walk.cons hza (Walk.cons hxa.symm Walk.nil) : G.Walk z x).edist_le
    exact ENat.toNat_le_of_le_natCast hed
  have hne_zx : (⟨z, Or.inr (Or.inl p.end_mem_support)⟩ : S) ≠ ⟨x, Or.inl rfl⟩ := by
    rintro h
    have hzx : z = x := congrArg Subtype.val h
    rw [hzx, hx] at hz_dist
    omega
  have h_zx_S : 3 ≤ (G.induce S).dist ⟨z, Or.inr (Or.inl p.end_mem_support)⟩ ⟨x, Or.inl rfl⟩ := by
    refine three_le_dist_of_forall_two_false hS_conn hne_zx (fun h ↦ hnxz h.symm) ?_
    rintro ⟨y, rfl | hyW⟩ hzy hyx
    · exact hnxz hzy.symm
    · exact hnzb ((hno_adj_W_x_except_b y hyW hyx) ▸ hzy)
  have heq_dh := (isDistanceHereditary_iff_dist.mp hG) S hS_conn
    ⟨z, Or.inr (Or.inl p.end_mem_support)⟩ ⟨x, Or.inl rfl⟩
  change (G.induce S).dist ⟨z, Or.inr (Or.inl p.end_mem_support)⟩ ⟨x, Or.inl rfl⟩ =
    G.dist z x at heq_dh
  rw [heq_dh] at h_zx_S
  omega

private lemma indep_layer_claim_c_step {V : Type*} {G : SimpleGraph V}
    (hG : G.IsDistanceHereditary) (hconn : G.Connected) (u : V) {k : ℕ} (hk2 : 2 ≤ k)
    {x y : V} (hy : G.dist u y = k) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    {a b d : V} (ha_dist : G.dist u a = k - 1) (hb_dist : G.dist u b = k - 1)
    (hd_dist : G.dist u d = k - 1) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hnxd : ¬ G.Adj x d) (hya : G.Adj y a) (hnyb : ¬ G.Adj y b) (hyd : G.Adj y d)
    (h_claim_a : ∀ c : V, G.dist u c = k - 2 → G.Adj c a → G.Adj c b)
    (h_claim_b : ∀ z : V, G.dist u z = k - 1 → ¬ G.Adj x z → (G.Adj z a ↔ G.Adj z b)) :
    False := by
  classical
  by_cases hda : G.Adj d a
  · have hdb : G.Adj d b := (h_claim_b d hd_dist hnxd).mp hda
    let S : Set V := {x, b, d, y}
    have hxS : x ∈ S := by simp [S]
    have hbS : b ∈ S := by simp [S]
    have hdS : d ∈ S := by simp [S]
    have hyS : y ∈ S := by simp [S]
    have hS_conn : (G.induce S).Connected := by
      refine (connected_iff _).mpr ⟨fun v₁ v₂ ↦ ?_, ⟨⟨x, hxS⟩⟩⟩
      have reach_x (v : S) : (G.induce S).Reachable ⟨x, hxS⟩ v := by
        rcases v with ⟨w, hw⟩
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Reachable.rfl
        · exact (mk_induce_adj hxS hbS hxb).reachable
        · exact (mk_induce_adj hxS hbS hxb).reachable.trans
            (mk_induce_adj hbS hdS hdb.symm).reachable
        · exact (mk_induce_adj hxS hbS hxb).reachable.trans
            ((mk_induce_adj hbS hdS hdb.symm).reachable.trans
              (mk_induce_adj hdS hyS hyd.symm).reachable)
      exact (reach_x v₁).symm.trans (reach_x v₂)
    have h_xy_G : G.dist x y ≤ 2 := by
      have hed : G.edist x y ≤ 2 := by
        simpa using (Walk.cons hxa (Walk.cons hya.symm Walk.nil) : G.Walk x y).edist_le
      exact ENat.toNat_le_of_le_natCast hed
    have h_xy_S : 3 ≤ (G.induce S).dist ⟨x, by simp [S]⟩ ⟨y, by simp [S]⟩ := by
      refine three_le_dist_of_forall_two_false hS_conn (Subtype.coe_ne_coe.mp hxy)
        (fun hxy_adj ↦ hnxy hxy_adj) ?_
      rintro ⟨w, hw⟩ hxw hwy
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      change G.Adj x w at hxw
      change G.Adj w y at hwy
      rcases hw with hwx | hwb | hwd | hwy'
      · exact G.loopless.irrefl w (hwx ▸ hxw)
      · exact hnyb (hwb ▸ hwy).symm
      · exact hnxd (hwd ▸ hxw)
      · exact G.loopless.irrefl w (hwy' ▸ hwy)
    have heq_dh :=
      (isDistanceHereditary_iff_dist.mp hG) S hS_conn ⟨x, by simp [S]⟩ ⟨y, by simp [S]⟩
    change (G.induce S).dist ⟨x, by simp [S]⟩ ⟨y, by simp [S]⟩ = G.dist x y at heq_dh
    rw [heq_dh] at h_xy_S
    omega
  · have hndb : ¬ G.Adj d b := fun hdb ↦ hda ((h_claim_b d hd_dist hnxd).mpr hdb)
    obtain ⟨c, hc_dist, hca⟩ := exists_adj_dist_sub_one hconn u (by omega : 1 ≤ k - 1) ha_dist
    have hcb : G.Adj c b := h_claim_a c hc_dist hca
    have hcd : G.Adj c d := by
      by_contra hncd
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u c
      have hp_len : p.length = k - 2 := hp.trans hc_dist
      let S' : Set V := {w | w ∈ p.support} ∪ {a, y, d}
      have hS'_supp : ∀ w ∈ p.support, w ∈ S' := fun _ hw ↦ Or.inl hw
      have hcS' : c ∈ S' := hS'_supp c p.end_mem_support
      have haS' : a ∈ S' := Or.inr (Or.inl rfl)
      have hyS' : y ∈ S' := Or.inr (Or.inr (Or.inl rfl))
      have hdS' : d ∈ S' := Or.inr (Or.inr (Or.inr rfl))
      have hS'_conn : (G.induce S').Connected := by
        refine (connected_iff _).mpr ⟨fun v₁ v₂ ↦ ?_, ⟨⟨u, hS'_supp u p.start_mem_support⟩⟩⟩
        have reach_u (v : S') :
            (G.induce S').Reachable ⟨u, hS'_supp u p.start_mem_support⟩ v := by
          rcases v with ⟨w, hwp | rfl | rfl | rfl⟩
          · exact reachable_induce_of_takeUntil_list p hS'_supp hwp
          · exact (reachable_induce_of_takeUntil_list p hS'_supp p.end_mem_support).trans
              (mk_induce_adj hcS' haS' hca).reachable
          · exact (reachable_induce_of_takeUntil_list p hS'_supp p.end_mem_support).trans
              ((mk_induce_adj hcS' haS' hca).reachable.trans
                (mk_induce_adj haS' hyS' hya.symm).reachable)
          · exact (reachable_induce_of_takeUntil_list p hS'_supp p.end_mem_support).trans
              ((mk_induce_adj hcS' haS' hca).reachable.trans
                ((mk_induce_adj haS' hyS' hya.symm).reachable.trans
                  (mk_induce_adj hyS' hdS' hyd).reachable))
        exact (reach_u v₁).symm.trans (reach_u v₂)
      have hu_bound : ∀ w ∈ p.support, G.dist u w ≤ k - 2 := fun w hw ↦
        (G.dist_le (p.takeUntil w hw)).trans ((p.length_takeUntil_le_length hw).trans hp_len.le)
      have hno_py : ∀ w ∈ p.support, ¬ G.Adj w y := fun w hw hwy ↦ by
        have := hu_bound w hw; have := (adj_dist_diff_le_one hconn u w y hwy).2; omega
      have hno_pd : ∀ w ∈ p.support, ¬ G.Adj w d := fun w hw hwd ↦ by
        have hwc := eq_end_of_mem_support_of_adj_dist hconn p hp hw hwd (by omega)
        exact hncd (hwc ▸ hwd)
      refine bottleneck_entry_contradiction hG hS'_conn (P := {w | w ∈ p.support})
        (a := a) (v := d) p.start_mem_support (hS'_supp u p.start_mem_support)
        (Or.inr (Or.inr (Or.inr rfl))) (fun hm ↦ by have := hu_bound d hm; omega)
        (fun had ↦ hnxd (had ▸ hxa)) (by omega) ?_
      rintro w (hwp | rfl | rfl | rfl) hwP ⟨z, hzP, hzw⟩
      · exact absurd hwp hwP
      · rfl
      · exact absurd hzw (hno_py z hzP)
      · exact absurd hzw (hno_pd z hzP)
    let S5 : Set V := {b, x, a, y, d}
    have hb5 : b ∈ S5 := by simp [S5]
    have hx5 : x ∈ S5 := by simp [S5]
    have ha5 : a ∈ S5 := by simp [S5]
    have hy5 : y ∈ S5 := by simp [S5]
    have hd5 : d ∈ S5 := by simp [S5]
    have hS5_conn : (G.induce S5).Connected := by
      refine (connected_iff _).mpr ⟨fun v₁ v₂ ↦ ?_, ⟨⟨b, hb5⟩⟩⟩
      have reach_b (v : S5) : (G.induce S5).Reachable ⟨b, hb5⟩ v := by
        rcases v with ⟨w, hw⟩
        simp only [S5, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact Reachable.rfl
        · exact (mk_induce_adj hb5 hx5 hxb.symm).reachable
        · exact (mk_induce_adj hb5 hx5 hxb.symm).reachable.trans
            (mk_induce_adj hx5 ha5 hxa).reachable
        · exact (mk_induce_adj hb5 hx5 hxb.symm).reachable.trans
            ((mk_induce_adj hx5 ha5 hxa).reachable.trans
              (mk_induce_adj ha5 hy5 hya.symm).reachable)
        · exact (mk_induce_adj hb5 hx5 hxb.symm).reachable.trans
            ((mk_induce_adj hx5 ha5 hxa).reachable.trans
              ((mk_induce_adj ha5 hy5 hya.symm).reachable.trans
                (mk_induce_adj hy5 hd5 hyd).reachable))
      exact (reach_b v₁).symm.trans (reach_b v₂)
    have h_bd_G : G.dist b d ≤ 2 := by
      have hed : G.edist b d ≤ 2 := by
        simpa using (Walk.cons hcb.symm (Walk.cons hcd Walk.nil) : G.Walk b d).edist_le
      exact ENat.toNat_le_of_le_natCast hed
    have hne_bd : (⟨b, by simp [S5]⟩ : S5) ≠ ⟨d, by simp [S5]⟩ := by
      rintro h
      have hbd : b = d := congrArg Subtype.val h
      exact hnxd (hbd ▸ hxb)
    have h_bd_S5 : 3 ≤ (G.induce S5).dist ⟨b, by simp [S5]⟩ ⟨d, by simp [S5]⟩ := by
      refine three_le_dist_of_forall_two_false hS5_conn hne_bd (fun hbd ↦ hndb hbd.symm) ?_
      rintro ⟨w, hw⟩ hbw hwd
      simp only [S5, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      change G.Adj b w at hbw
      change G.Adj w d at hwd
      rcases hw with hwb | hwx | hwa | hwy | hwd'
      · exact G.loopless.irrefl w (hwb ▸ hbw)
      · exact hnxd (hwx ▸ hwd)
      · exact hda (hwa ▸ hwd).symm
      · exact hnyb (hwy ▸ hbw).symm
      · exact G.loopless.irrefl w (hwd' ▸ hwd)
    have heq_dh :=
      (isDistanceHereditary_iff_dist.mp hG) S5 hS5_conn ⟨b, by simp [S5]⟩ ⟨d, by simp [S5]⟩
    change (G.induce S5).dist ⟨b, by simp [S5]⟩ ⟨d, by simp [S5]⟩ = G.dist b d at heq_dh
    rw [heq_dh] at h_bd_S5
    omega

private lemma connected_bm_aux {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsDistanceHereditary) (hcard : 2 ≤ Fintype.card V) (hconn : G.Connected) :
    (∃ v : V, G.IsPendant v) ∨ G.HasTwinPair := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u : V := Classical.arbitrary V
  have hecc_ne_top : G.eccent u ≠ ⊤ := fun htop ↦ by
    obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
    have := edist_ne_top_iff_reachable.mpr (hconn u v)
    rw [hv, htop] at this
    exact this rfl
  let k : ℕ := (G.eccent u).toNat
  have hk_cast : (k : ℕ∞) = G.eccent u := ENat.natCast_toNat hecc_ne_top
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hk_pos : 1 ≤ k := by
    have h0 : G.eccent u ≠ 0 := eccent_ne_zero u
    by_contra! hlt
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk_cast
    exact h0 hk_cast.symm
  have hk_max : ∀ v : V, G.dist u v ≤ k := fun v ↦ by
    have h1 : G.edist u v ≤ G.eccent u := edist_le_eccent
    rw [← (hconn u v).coe_dist_eq_edist, ← hk_cast, Nat.cast_le] at h1
    exact h1
  by_cases hedge : ∃ p q : V, G.dist u p = k ∧ G.dist u q = k ∧ G.Adj p q
  · obtain ⟨p, q, hp, hq, hpq⟩ := hedge
    exact Or.inr (connected_bm_aux_top_edge hG hconn u hk_pos hk_max hp hq hpq)
  · push Not at hedge
    have h_Lk_ne : ∃ v : V, G.dist u v = k := by
      obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
      refine ⟨v, ?_⟩
      rw [← hk_cast, ← (hconn u v).coe_dist_eq_edist] at hv
      exact Nat.cast_injective hv
    by_cases hk1 : k = 1
    · obtain ⟨x, hx⟩ := h_Lk_ne
      refine Or.inl ⟨x, ?_⟩
      rw [isPendant_iff, ← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
      have hux : G.Adj u x := by
        rw [← edist_eq_one_iff_adj, ← (hconn u x).coe_dist_eq_edist, hx, hk1, Nat.cast_one]
      refine ⟨u, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(G.mem_neighborFinset x u).mpr hux.symm, fun w hw ↦ ?_⟩⟩
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
      have hwu_le : G.dist u w ≤ 1 := by simpa [hk1] using hk_max w
      by_contra hwu_ne
      have hwu_pos : 1 ≤ G.dist u w := (hconn u w).pos_dist_of_ne (Ne.symm hwu_ne)
      have hwu_eq : G.dist u w = 1 := by omega
      exact hedge x w hx (by rwa [hk1]) hxw
    · have hk2 : 2 ≤ k := by omega
      by_cases hpend : ∃ x : V, G.dist u x = k ∧ G.degree x = 1
      · obtain ⟨x, -, hxdeg⟩ := hpend
        exact Or.inl ⟨x, isPendant_iff.mpr hxdeg⟩
      · by_cases hft : ∃ x y : V, G.dist u x = k ∧ G.dist u y = k ∧ x ≠ y ∧
            G.neighborFinset x = G.neighborFinset y
        · obtain ⟨x, y, _, _, hxy, hnf⟩ := hft
          exact Or.inr (HasTwinPair.of_isFalseTwin
            (isFalseTwin_iff_neighborFinset_eq.mpr ⟨hxy, hnf⟩))
        · push Not at hpend hft
          have hdeg_ge2 : ∀ x : V, G.dist u x = k → 2 ≤ G.degree x := fun x hx ↦ by
            obtain ⟨a, _, hax⟩ := exists_adj_dist_sub_one hconn u hk_pos hx
            have h1 : 1 ≤ G.degree x := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset x a).mpr hax.symm⟩
            have hne1 := hpend x hx
            omega
          let Lk_fin : Finset V := Finset.univ.filter (fun v ↦ G.dist u v = k)
          have hLk_ne : Lk_fin.Nonempty := by
            obtain ⟨v, hv⟩ := h_Lk_ne
            exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
          obtain ⟨x, hx_fin, hxmin⟩ := Lk_fin.exists_min_image (fun v ↦ G.degree v) hLk_ne
          have hx : G.dist u x = k := (Finset.mem_filter.mp hx_fin).2
          have hx_deg2 : 2 ≤ G.degree x := hdeg_ge2 x hx
          let S : Set V := G.neighborSet x
          have hS_sub_prev : ∀ a ∈ S, G.dist u a = k - 1 := fun a ha ↦ by
            have hxa : G.Adj x a := ha
            have h1 := min_neighbor_dist_eq_sub_one hconn u hx hxa.symm
            have h2 := hk_max a
            have hne_k : G.dist u a ≠ k := fun ha_k ↦ hedge x a hx ha_k hxa
            omega
          have hS_card : 2 ≤ Nat.card S := by
            have hcoe : (G.neighborFinset x : Set V) = S := G.coe_neighborFinset x
            rw [Nat.card_coe_set_eq, ← hcoe, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
            exact hx_deg2
          have h_claim_a : ∀ a ∈ S, ∀ b ∈ S, ∀ c : V,
              G.dist u c = k - 2 → (G.Adj c a ↔ G.Adj c b) := fun a ha b hb c hc ↦
            ⟨fun hca ↦ indep_layer_claim_a hG hconn u hx (hS_sub_prev a ha) (hS_sub_prev b hb)
               ha hb hc hca,
             fun hcb ↦ indep_layer_claim_a hG hconn u hx (hS_sub_prev b hb) (hS_sub_prev a ha)
               hb ha hc hcb⟩
          have h_claim_b : ∀ a ∈ S, ∀ b ∈ S, ∀ z : V,
              G.dist u z = k - 1 → z ∉ S → (G.Adj z a ↔ G.Adj z b) := by
            intro a ha b hb z hz hnz
            have hnxz : ¬ G.Adj x z := fun h ↦ hnz h
            exact ⟨fun hza ↦ indep_layer_claim_b hG hconn u hk2 hx (hS_sub_prev b hb) hz
                     ha hb hnxz hza,
                   fun hzb ↦ indep_layer_claim_b hG hconn u hk2 hx (hS_sub_prev a ha) hz
                     hb ha hnxz hzb⟩
          have h_claim_c : ∀ a ∈ S, ∀ b ∈ S, ∀ y : V,
              G.dist u y = k → y ≠ x → (G.Adj y a ↔ G.Adj y b) := by
            intro a ha b hb y hy hyx
            have hle_deg : (G.neighborFinset x).card ≤ (G.neighborFinset y).card := by
              rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
              exact hxmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
            have hne_nf : G.neighborFinset x ≠ G.neighborFinset y := hft x y hx hy hyx.symm
            have hn_sub : ¬ G.neighborFinset y ⊆ G.neighborFinset x := fun hsub ↦
              hne_nf (Finset.eq_of_subset_of_card_le hsub hle_deg).symm
            rw [Finset.not_subset] at hn_sub
            obtain ⟨d, hd_y, hd_nx⟩ := hn_sub
            have hyd : G.Adj y d := (G.mem_neighborFinset y d).mp hd_y
            have hd_nxS : d ∉ S := fun hdS ↦ hd_nx ((G.mem_neighborFinset x d).mpr hdS)
            have hd_dist : G.dist u d = k - 1 := by
              have h1 := min_neighbor_dist_eq_sub_one hconn u hy hyd.symm
              have h2 := hk_max d
              have hne_k : G.dist u d ≠ k := fun hd_k ↦ hedge y d hy hd_k hyd
              omega
            refine ⟨fun hya ↦ by_contra fun hnyb ↦ ?_, fun hyb ↦ by_contra fun hnya ↦ ?_⟩
            · exact indep_layer_claim_c_step hG hconn u hk2 hy hyx.symm (hedge x y hx hy)
                (hS_sub_prev a ha) (hS_sub_prev b hb) hd_dist ha hb hd_nxS hya hnyb hyd
                (fun c hc hca ↦ (h_claim_a a ha b hb c hc).mp hca)
                (fun z hz hnxz ↦ h_claim_b a ha b hb z hz hnxz)
            · exact indep_layer_claim_c_step hG hconn u hk2 hy hyx.symm (hedge x y hx hy)
                (hS_sub_prev b hb) (hS_sub_prev a ha) hd_dist hb ha hd_nxS hyb hnya hyd
                (fun c hc hcb ↦ (h_claim_a a ha b hb c hc).mpr hcb)
                (fun z hz hnxz ↦ (h_claim_b a ha b hb z hz hnxz).symm)
          have hS_cog : (G.induce S).IsCograph :=
            cograph_of_all_adj_common hG fun _ ha ↦ ha
          have hS_nt : Nontrivial S := by
            let _ : Fintype S := Fintype.ofFinite S
            rw [Nat.card_eq_fintype_card] at hS_card
            exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, htw⟩ :=
            hasTwinPair_iff.mp (@IsCograph.hasTwinPair _ _ hS_nt _ hS_cog)
          refine Or.inr (areTwins_of_induce_areTwins ha hb htw fun w hwS ↦ ?_)
          have ha_dist : G.dist u a = k - 1 := hS_sub_prev a ha
          have hb_dist : G.dist u b = k - 1 := hS_sub_prev b hb
          by_cases hwk : G.dist u w = k
          · by_cases hwx : w = x
            · subst hwx; exact iff_of_true ha.symm hb.symm
            · exact ⟨fun haw ↦ (h_claim_c a ha b hb w hwk hwx).mp haw.symm |>.symm,
                fun hbw ↦ (h_claim_c a ha b hb w hwk hwx).mpr hbw.symm |>.symm⟩
          · by_cases hwkm1 : G.dist u w = k - 1
            · exact ⟨fun haw ↦ (h_claim_b a ha b hb w hwkm1 hwS).mp haw.symm |>.symm,
                fun hbw ↦ (h_claim_b a ha b hb w hwkm1 hwS).mpr hbw.symm |>.symm⟩
            · by_cases hwkm2 : G.dist u w = k - 2
              · exact ⟨fun haw ↦ (h_claim_a a ha b hb w hwkm2).mp haw.symm |>.symm,
                  fun hbw ↦ (h_claim_a a ha b hb w hwkm2).mpr hbw.symm |>.symm⟩
              · have hw_lt : G.dist u w < k - 2 := by have := hk_max w; omega
                exact iff_of_false
                  (fun haw ↦ by have := (adj_dist_diff_le_one hconn u w a haw.symm).2; omega)
                  (fun hbw ↦ by have := (adj_dist_diff_le_one hconn u w b hbw.symm).2; omega)

/-- **Bandelt–Mulder Pendant-or-Twins Theorem**: every finite nontrivial (`2 ≤ Fintype.card V`)
distance-hereditary simple graph contains either a pendant vertex or a twin pair. -/
theorem IsDistanceHereditary.exists_isPendant_or_areTwins {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDistanceHereditary)
    (hcard : 2 ≤ Fintype.card V) : (∃ v : V, G.IsPendant v) ∨ G.HasTwinPair := by
  classical
  by_cases hconn : G.Connected
  · exact connected_bm_aux hG hcard hconn
  · by_cases hall : ∀ C : G.ConnectedComponent, Fintype.card C.supp ≤ 1
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      have hdeg_zero : ∀ z : V, G.degree z = 0 := fun z ↦ by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj : G.Adj z w := (G.mem_neighborFinset z w).mp hw
        have : Subsingleton (G.connectedComponentMk z).supp :=
          Fintype.card_le_one_iff_subsingleton.mp (hall _)
        have hz_mem : z ∈ (G.connectedComponentMk z).supp :=
          ConnectedComponent.connectedComponentMk_mem
        have hw_mem : w ∈ (G.connectedComponentMk z).supp :=
          ((G.connectedComponentMk z).mem_supp_congr_adj hadj).mp hz_mem
        exact hadj.ne (congrArg Subtype.val (Subsingleton.elim ⟨z, hz_mem⟩ ⟨w, hw_mem⟩))
      have hnadj : ∀ x y : V, ¬ G.Adj x y := fun x y hadj ↦ by
        have hpos : 0 < (G.neighborFinset x).card :=
          Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩
        rw [G.card_neighborFinset_eq_degree, hdeg_zero x] at hpos
        exact Nat.not_lt_zero 0 hpos
      exact Or.inr (hasTwinPair_iff.mpr ⟨u, v, areTwins_iff.mpr
        ⟨huv, fun w _ _ ↦ iff_of_false (hnadj u w) (hnadj v w)⟩⟩)
    · push Not at hall
      obtain ⟨C, hC⟩ := hall
      have hC_dh : (G.induce C.supp).IsDistanceHereditary := hG.induce C.supp
      have hC_conn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
      rcases connected_bm_aux hC_dh hC hC_conn with ⟨⟨v, hvC⟩, hvpend⟩ | htwC
      · refine Or.inl ⟨v, ?_⟩
        rw [isPendant_iff, ← G.card_neighborFinset_eq_degree]
        rw [isPendant_iff, ← (G.induce C.supp).card_neighborFinset_eq_degree] at hvpend
        have hbij :
            ((G.induce C.supp).neighborFinset ⟨v, hvC⟩).card = (G.neighborFinset v).card := by
          refine Finset.card_bij (fun x _ ↦ x.val)
            (fun x hx ↦ (G.mem_neighborFinset v x.val).mpr
              (((G.induce C.supp).mem_neighborFinset ⟨v, hvC⟩ x).mp hx))
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
          have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
          exact ⟨⟨y, C.mem_supp_of_adj_mem_supp hvC hadj⟩,
            ((G.induce C.supp).mem_neighborFinset ⟨v, hvC⟩ _).mpr hadj, rfl⟩
        omega
      · obtain ⟨⟨p, hpC⟩, ⟨q, hqC⟩, htw⟩ := hasTwinPair_iff.mp htwC
        refine Or.inr (hasTwinPair_iff.mpr ⟨p, q, areTwins_iff.mpr
          ⟨Subtype.coe_ne_coe.mpr htw.ne, fun w hwp hwq ↦ ?_⟩⟩)
        by_cases hwC : w ∈ C.supp
        · exact htw.adj_iff (w := ⟨w, hwC⟩) (fun h ↦ hwp (congrArg Subtype.val h))
            (fun h ↦ hwq (congrArg Subtype.val h))
        · exact iff_of_false (fun hp ↦ hwC (C.mem_supp_of_adj_mem_supp hpC hp))
            (fun hq ↦ hwC (C.mem_supp_of_adj_mem_supp hqC hq))

end BandeltMulder

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- The `4`-vertex path graph `pathGraph 4` is distance-hereditary (as an acyclic graph). -/
theorem isDistanceHereditary_pathGraph_four : (pathGraph 4).IsDistanceHereditary :=
  (isAcyclic_pathGraph 4).isDistanceHereditary

/-- The `4`-cycle `cycleGraph 4` is distance-hereditary (as a cograph). -/
theorem isDistanceHereditary_cycleGraph_four : (cycleGraph 4).IsDistanceHereditary :=
  isCograph_cycleGraph_four.isDistanceHereditary

/-- The `5`-cycle `cycleGraph 5` is not distance-hereditary (deleting vertex `4` leaves a path
`0–1–2–3` with distance `3 > 2` between `0` and `3`). -/
theorem not_isDistanceHereditary_cycleGraph_five : ¬ (cycleGraph 5).IsDistanceHereditary := by
  intro hdh
  let S : Set (Fin 5) := {0, 1, 2, 3}
  have h01 : ((cycleGraph 5).induce S).Adj ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩ := by
    change (cycleGraph 5).Adj 0 1; decide
  have h12 : ((cycleGraph 5).induce S).Adj ⟨1, by simp [S]⟩ ⟨2, by simp [S]⟩ := by
    change (cycleGraph 5).Adj 1 2; decide
  have h23 : ((cycleGraph 5).induce S).Adj ⟨2, by simp [S]⟩ ⟨3, by simp [S]⟩ := by
    change (cycleGraph 5).Adj 2 3; decide
  have hS_conn : ((cycleGraph 5).induce S).Connected := by
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨0, by simp [S]⟩⟩⟩
    have reach_0 (z : S) : ((cycleGraph 5).induce S).Reachable ⟨0, by simp [S]⟩ z := by
      rcases z with ⟨w, hw⟩; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Reachable.rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    exact (reach_0 u).symm.trans (reach_0 v)
  have heq := hdh S hS_conn ⟨0, by simp [S]⟩ ⟨3, by simp [S]⟩
  have hG_edist : (cycleGraph 5).edist 0 3 ≤ 2 := by
    have h04 : (cycleGraph 5).Adj 0 4 := by decide
    have h43 : (cycleGraph 5).Adj 4 3 := by decide
    have hlen := (Walk.cons h04 (Walk.cons h43 Walk.nil) : (cycleGraph 5).Walk 0 3).edist_le
    simpa only [Walk.length_cons, Walk.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      zero_add, one_add_one_eq_two, Nat.cast_ofNat] using hlen
  have hS_edist :
      (3 : ℕ∞) ≤ ((cycleGraph 5).induce S).edist ⟨0, by simp [S]⟩ ⟨3, by simp [S]⟩ := by
    refine three_le_edist_of_forall_two_false (by decide)
      (by change ¬ (cycleGraph 5).Adj 0 3; decide) ?_
    rintro ⟨w, hw⟩ h0w hw3; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    change (cycleGraph 5).Adj 0 w at h0w; change (cycleGraph 5).Adj w 3 at hw3
    rcases hw with rfl | rfl | rfl | rfl <;> exact absurd (And.intro h0w hw3) (by decide)
  exact absurd (hS_edist.trans (heq.symm ▸ hG_edist)) (by decide)

/-- Vertex `0` of `pathGraph 4` is pendant (`degree = 1`). -/
theorem isPendant_pathGraph_four_zero : (pathGraph 4).IsPendant 0 := by
  rw [isPendant_iff, ← (pathGraph 4).card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [pathGraph_adj], fun w hw ↦ ?_⟩⟩
  rw [mem_neighborFinset, pathGraph_adj] at hw; fin_cases w <;> simp_all

/-- Vertices `0` and `2` of `cycleGraph 4` form a false twin pair. -/
theorem areFalseTwins_cycleGraph_four_zero_two : (cycleGraph 4).AreFalseTwins 0 2 :=
  (areFalseTwins_iff _ _ _).mpr ⟨by decide, fun w ↦ by fin_cases w <;> decide⟩

/-- The `5`-cycle `cycleGraph 5` has no pendant vertices. -/
theorem not_exists_isPendant_cycleGraph_five : ¬ ∃ v : Fin 5, (cycleGraph 5).IsPendant v := by
  have hdeg : ∀ v : Fin 5, (cycleGraph 5).degree v ≠ 1 := by decide
  exact fun ⟨v, hv⟩ ↦ hdeg v (isPendant_iff.mp hv)

/-- The `5`-cycle `cycleGraph 5` has no twin pair. -/
theorem not_exists_areTwins_cycleGraph_five : ¬ ∃ u v : Fin 5, (cycleGraph 5).AreTwins u v :=
  fun h ↦ not_hasTwinPair_cycleGraph_five (hasTwinPair_iff.mpr h)
end Witnesses
end SimpleGraph
