module

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting
import Mathlib.Tactic.FinCases

/-!
# Total Weightings and Total-Weight List Choosability of Simple Graphs

Foundational theory of total weightings (assigning weights simultaneously to vertices and edges),
total weighted degrees, neighbor-sum-distinguishing (vertex-coloring) total weightings, list
restrictions to induced subgraphs, componentwise gluing, and total-weight `(a, b)`-choosability on
finite simple graphs, proved in Lean under standard Lean axioms.

## Main declarations

- **Total weightings & weighted degrees**:
  `SimpleGraph.TotalWeighting`, `SimpleGraph.TotalWeighting.ofEdgeLabeling`,
  `SimpleGraph.TotalWeighting.pullback`, `SimpleGraph.TotalWeighting.glueComponents`,
  `SimpleGraph.TotalWeighting.weightedDegree`, `SimpleGraph.Iso.totalWeightedDegree_pullback`.
- **Vertex-coloring & list-membership predicates**:
  `SimpleGraph.TotalWeighting.IsVertexColoring`,
  `SimpleGraph.TotalWeighting.isVertexColoring_bot`,
  `SimpleGraph.TotalWeighting.isVertexColoring_ofEdgeLabeling_iff`,
  `SimpleGraph.Iso.totalIsVertexColoring_pullback_iff`,
  `SimpleGraph.TotalWeighting.IsFromLists`, `SimpleGraph.TotalWeighting.IsFromLists.mono`,
  `SimpleGraph.Iso.totalIsFromLists_pullback_iff`,
  `SimpleGraph.TotalWeighting.glueComponents_isFromLists`.
- **Finite total list weightings & `(a, b)`-choosability**:
  `SimpleGraph.HasTotalListWeighting`, `SimpleGraph.HasTotalListWeighting.mono`,
  `SimpleGraph.hasTotalListWeighting_bot`, `SimpleGraph.Iso.hasTotalListWeighting_iff`,
  `SimpleGraph.HasTotalListWeighting.of_hasVertexColoringWeighting`,
  `SimpleGraph.hasTotalListWeighting_iff_forall_connectedComponent`,
  `SimpleGraph.IsTotalListChoosable`, `SimpleGraph.IsTotalListChoosable.mono`,
  `SimpleGraph.Iso.isTotalListChoosable_iff`,
  `SimpleGraph.IsTotalListChoosable.of_injective_addMonoidHom`,
  `SimpleGraph.IsTotalListChoosable.nat_of_real`.
- **Induced list restriction & isolated-edge non-isomorphism**:
  `SimpleGraph.restrictVertexLists`, `SimpleGraph.restrictEdgeLists`,
  `SimpleGraph.HasNoIsolatedEdge.not_nonempty_iso_top_fin_two`.

## References

* Marcin Stawiski, *A note on the 1-2-3 Theorem for infinite graphs*, arXiv:2304.10208 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Total Weightings, Pullbacks, and Component Gluing -/

/-- A *total weighting* of `G` into `M` assigns a weight to every vertex and every edge. -/
@[ext]
structure TotalWeighting {V : Type*} (G : SimpleGraph V) (M : Type*) where
  /-- The weight assigned to each vertex. -/
  vertex : V → M
  /-- The weight labeling on edges. -/
  edge : G.EdgeLabeling M

namespace TotalWeighting

variable {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Promote an edge labeling `ω` to a total weighting by giving every vertex weight `1`. -/
def ofEdgeLabeling [One M] (ω : G.EdgeLabeling M) : G.TotalWeighting M :=
  ⟨fun _ ↦ 1, ω⟩

@[simp, grind =]
lemma ofEdgeLabeling_vertex [One M] (ω : G.EdgeLabeling M) (v : V) :
    (ofEdgeLabeling ω).vertex v = 1 :=
  rfl

@[simp, grind =]
lemma ofEdgeLabeling_edge [One M] (ω : G.EdgeLabeling M) :
    (ofEdgeLabeling ω).edge = ω :=
  rfl

/-- Pull back a total weighting on `H` along a graph homomorphism `f : G →g H`. -/
def pullback (ω : H.TotalWeighting M) (f : G →g H) : G.TotalWeighting M :=
  ⟨ω.vertex ∘ f, ω.edge.pullback f⟩

@[simp, grind =]
lemma pullback_vertex (ω : H.TotalWeighting M) (f : G →g H) (v : V) :
    (ω.pullback f).vertex v = ω.vertex (f v) :=
  rfl

@[simp, grind =]
lemma pullback_edge (ω : H.TotalWeighting M) (f : G →g H) :
    (ω.pullback f).edge = ω.edge.pullback f :=
  rfl

/-- Glue a family of total weightings defined on each connected component `G.induce c.supp` into a
global total weighting of `G`. -/
def glueComponents (ωc : ∀ c : G.ConnectedComponent, (G.induce c.supp).TotalWeighting M) :
    G.TotalWeighting M where
  vertex x := (ωc (G.connectedComponentMk x)).vertex ⟨x, rfl⟩
  edge := EdgeLabeling.mk
    (fun x y h ↦ (ωc (G.connectedComponentMk x)).edge.get ⟨x, rfl⟩
      ⟨y, (G.connectedComponentMk x).mem_supp_of_adj_mem_supp rfl h⟩ h)
    (fun x y h ↦ by
      have hc : G.connectedComponentMk y = G.connectedComponentMk x :=
        ConnectedComponent.sound h.symm.reachable
      have hcast : ∀ {c₁ c₂ : G.ConnectedComponent}, c₁ = c₂ → ∀ {a b : V}
          (ha₁ : a ∈ c₁.supp) (hb₁ : b ∈ c₁.supp) (ha₂ : a ∈ c₂.supp) (hb₂ : b ∈ c₂.supp)
          (hadj : G.Adj a b), (ωc c₁).edge.get ⟨a, ha₁⟩ ⟨b, hb₁⟩ hadj =
            (ωc c₂).edge.get ⟨a, ha₂⟩ ⟨b, hb₂⟩ hadj := by
        rintro c _ rfl _ _ _ _ _ _ _; rfl
      have hy_cx := (G.connectedComponentMk x).mem_supp_of_adj_mem_supp rfl h
      refine (hcast hc rfl _ hy_cx rfl h.symm).trans ?_
      exact EdgeLabeling.get_comm (C := (ωc (G.connectedComponentMk x)).edge) ⟨x, rfl⟩
        ⟨y, hy_cx⟩ (show (G.induce _).Adj _ _ from h.symm))

/-- Evaluating `TotalWeighting.glueComponents` on a vertex inside component `c`. -/
theorem glueComponents_vertex
    (ωc : ∀ c : G.ConnectedComponent, (G.induce c.supp).TotalWeighting M)
    (c : G.ConnectedComponent) (x : c.supp) :
    (ωc c).vertex x = (glueComponents ωc).vertex x.val := by
  have hcast : ∀ {c₁ c₂ : G.ConnectedComponent}, c₁ = c₂ → ∀ {a : V}
      (ha₁ : a ∈ c₁.supp) (ha₂ : a ∈ c₂.supp),
      (ωc c₁).vertex ⟨a, ha₁⟩ = (ωc c₂).vertex ⟨a, ha₂⟩ := by
    rintro _ _ rfl _ _ _; rfl
  exact hcast ((c.mem_supp_iff x.val).mp x.property).symm x.property rfl

/-- Evaluating `TotalWeighting.glueComponents` on an edge inside component `c`. -/
theorem glueComponents_edge_get
    (ωc : ∀ c : G.ConnectedComponent, (G.induce c.supp).TotalWeighting M)
    (c : G.ConnectedComponent) (x y : c.supp) (h : G.Adj x.val y.val) :
    (ωc c).edge.get x y h = (glueComponents ωc).edge.get x.val y.val h := by
  have hcast : ∀ {c₁ c₂ : G.ConnectedComponent}, c₁ = c₂ → ∀ {a b : V}
      (ha₁ : a ∈ c₁.supp) (hb₁ : b ∈ c₁.supp) (ha₂ : a ∈ c₂.supp) (hb₂ : b ∈ c₂.supp)
      (hadj : G.Adj a b), (ωc c₁).edge.get ⟨a, ha₁⟩ ⟨b, hb₁⟩ hadj =
        (ωc c₂).edge.get ⟨a, ha₂⟩ ⟨b, hb₂⟩ hadj := by
    rintro c' _ rfl _ _ _ _ _ _ _; rfl
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  dsimp only [glueComponents, EdgeLabeling.get_mk]
  exact hcast ((c.mem_supp_iff x).mp hx).symm hx hy rfl
    ((G.connectedComponentMk x).mem_supp_of_adj_mem_supp rfl h) h

/-- The *total weighted degree* of `v` under `ω : G.TotalWeighting M`. -/
def weightedDegree [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.TotalWeighting M) (v : V) : M :=
  ω.vertex v + ω.edge.weightedDegree v

lemma weightedDegree_def [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.TotalWeighting M) (v : V) :
    ω.weightedDegree v = ω.vertex v + ω.edge.weightedDegree v :=
  rfl

/-- `TotalWeighting.weightedDegree` is independent of `DecidableRel G.Adj`. -/
theorem weightedDegree_congr_decidable [Fintype V] [AddCommMonoid M] (ω : G.TotalWeighting M)
    (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @weightedDegree V M G _ d₁ _ ω v = @weightedDegree V M G _ d₂ _ ω v := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- The total weighted degree of `ofEdgeLabeling ω` at `v` equals `1 + ω.weightedDegree v`. -/
theorem weightedDegree_ofEdgeLabeling [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M] [One M]
    (ω : G.EdgeLabeling M) (v : V) :
    (ofEdgeLabeling ω).weightedDegree v = 1 + ω.weightedDegree v :=
  rfl

end TotalWeighting

/-- Graph isomorphisms intertwine `TotalWeighting.weightedDegree` with total-weighting pullback. -/
theorem Iso.totalWeightedDegree_pullback {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommMonoid M]
    (e : G ≃g H) (ω : H.TotalWeighting M) (v : V) :
    (ω.pullback e.toHom).weightedDegree v = ω.weightedDegree (e v) := by
  rw [TotalWeighting.weightedDegree_def, TotalWeighting.weightedDegree_def,
    TotalWeighting.pullback_vertex, TotalWeighting.pullback_edge, e.weightedDegree_pullback]
  rfl

/-! ### 2. Vertex-Coloring and List-Membership Predicates -/

namespace TotalWeighting

variable {V M : Type*} {G : SimpleGraph V}

/-- A total weighting `ω` is *vertex-coloring* if adjacent vertices have distinct total degrees. -/
def IsVertexColoring [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.TotalWeighting M) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v

lemma isVertexColoring_def [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.TotalWeighting M) :
    ω.IsVertexColoring = (∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v) :=
  rfl

@[simp, grind =]
lemma isVertexColoring_iff [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.TotalWeighting M} :
    ω.IsVertexColoring ↔ ∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v :=
  Iff.rfl

/-- `TotalWeighting.IsVertexColoring` is independent of `DecidableRel G.Adj`. -/
theorem isVertexColoring_congr_decidable [Fintype V] [AddCommMonoid M] (ω : G.TotalWeighting M)
    (d₁ d₂ : DecidableRel G.Adj) :
    @IsVertexColoring V M G _ d₁ _ ω ↔ @IsVertexColoring V M G _ d₂ _ ω := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma isVertexColoring_congr_inst [AddCommMonoid M] (ω : G.TotalWeighting M)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @IsVertexColoring V M G f₁ d₁ _ ω ↔ @IsVertexColoring V M G f₂ d₂ _ ω := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- Every total weighting of the edgeless graph `⊥` is vertex-coloring. -/
theorem isVertexColoring_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] [AddCommMonoid M]
    (ω : (⊥ : SimpleGraph V).TotalWeighting M) : ω.IsVertexColoring :=
  fun _ _ h ↦ False.elim h

/-- Adding constant vertex weight `1` preserves and reflects `IsVertexColoring`. -/
theorem isVertexColoring_ofEdgeLabeling_iff [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] [IsLeftCancelAdd M] [One M] (ω : G.EdgeLabeling M) :
    (ofEdgeLabeling ω).IsVertexColoring ↔ ω.IsVertexColoring := by
  refine ⟨fun h u v huv heq ↦ h huv ?_, fun h u v huv heq ↦ h huv ?_⟩
  · rw [weightedDegree_ofEdgeLabeling, weightedDegree_ofEdgeLabeling, heq]
  · rw [weightedDegree_ofEdgeLabeling, weightedDegree_ofEdgeLabeling] at heq
    exact add_left_cancel heq

end TotalWeighting

/-- Graph isomorphisms preserve and reflect `TotalWeighting.IsVertexColoring` under pullback. -/
theorem Iso.totalIsVertexColoring_pullback_iff {V W M : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [AddCommMonoid M] (e : G ≃g H) (ω : H.TotalWeighting M) :
    (ω.pullback e.toHom).IsVertexColoring ↔ ω.IsVertexColoring := by
  refine ⟨fun hG u v huv ↦ ?_, fun hH u v huv ↦ ?_⟩
  · simpa only [e.totalWeightedDegree_pullback, e.apply_symm_apply] using
      hG (e.symm.map_adj_iff.mpr huv)
  · simpa only [e.totalWeightedDegree_pullback] using hH (e.map_adj_iff.mpr huv)

namespace TotalWeighting

variable {V M : Type*} {G : SimpleGraph V}

/-- A total weighting `ω` is *chosen from the lists* `(L_V, L_E)`. -/
def IsFromLists (ω : G.TotalWeighting M) (L_V : V → Finset M) (L_E : G.edgeSet → Finset M) :
    Prop :=
  (∀ v, ω.vertex v ∈ L_V v) ∧ ∀ e, ω.edge e ∈ L_E e

lemma isFromLists_def (ω : G.TotalWeighting M) (L_V : V → Finset M) (L_E : G.edgeSet → Finset M) :
    ω.IsFromLists L_V L_E = ((∀ v, ω.vertex v ∈ L_V v) ∧ ∀ e, ω.edge e ∈ L_E e) :=
  rfl

@[simp, grind =]
lemma isFromLists_iff {ω : G.TotalWeighting M} {L_V : V → Finset M} {L_E : G.edgeSet → Finset M} :
    ω.IsFromLists L_V L_E ↔ (∀ v, ω.vertex v ∈ L_V v) ∧ ∀ e, ω.edge e ∈ L_E e :=
  Iff.rfl

/-- Monotonicity of `TotalWeighting.IsFromLists` under list inclusion. -/
theorem IsFromLists.mono {ω : G.TotalWeighting M} {L_V L_V' : V → Finset M}
    {L_E L_E' : G.edgeSet → Finset M} (h : ω.IsFromLists L_V L_E)
    (hV : ∀ v, L_V v ⊆ L_V' v) (hE : ∀ e, L_E e ⊆ L_E' e) : ω.IsFromLists L_V' L_E' :=
  ⟨fun v ↦ hV v (h.1 v), fun e ↦ hE e (h.2 e)⟩

/-- Gluing componentwise weightings chosen from restricted lists yields a global weighting chosen
from `(L_V, L_E)`. -/
theorem glueComponents_isFromLists {L_V : V → Finset M} {L_E : G.edgeSet → Finset M}
    (ωc : ∀ c : G.ConnectedComponent, (G.induce c.supp).TotalWeighting M)
    (hc : ∀ c, (ωc c).IsFromLists (fun v ↦ L_V v.val)
      (fun e ↦ L_E ((Embedding.induce c.supp).toHom.mapEdgeSet e))) :
    (glueComponents ωc).IsFromLists L_V L_E := by
  refine ⟨fun x ↦ (hc _).1 _, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact (hc (G.connectedComponentMk x)).2
      ⟨s(⟨x, rfl⟩, ⟨y, (G.connectedComponentMk x).mem_supp_of_adj_mem_supp rfl he⟩), he⟩

end TotalWeighting

/-- Graph isomorphisms preserve and reflect `TotalWeighting.IsFromLists` under pullback. -/
theorem Iso.totalIsFromLists_pullback_iff {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ω : H.TotalWeighting M) (L_V : W → Finset M) (L_E : H.edgeSet → Finset M) :
    (ω.pullback e.toHom).IsFromLists (fun v ↦ L_V (e v))
      (fun ed ↦ L_E (e.toHom.mapEdgeSet ed)) ↔ ω.IsFromLists L_V L_E := by
  refine ⟨fun hG ↦ ⟨fun w ↦ ?_, fun ed ↦ ?_⟩, fun hH ↦ ⟨fun v ↦ hH.1 (e v), fun ed ↦ hH.2 _⟩⟩
  · have h := hG.1 (e.symm w)
    dsimp only [TotalWeighting.pullback_vertex, Function.comp_apply] at h
    exact e.apply_symm_apply w ▸ h
  · have heq : e.toHom.mapEdgeSet (e.mapEdgeSet.symm ed) = ed := e.mapEdgeSet.apply_symm_apply ed
    simpa only [TotalWeighting.pullback_edge, EdgeLabeling.pullback_apply, heq] using
      hG.2 (e.mapEdgeSet.symm ed)

/-! ### 3. Finite Total List Weightings and `(a, b)`-Choosability -/

section FiniteListWeighting

variable {V W M : Type*}

/-- A finite simple graph `G` admits a *total list weighting* from `(L_V, L_E)`. -/
def HasTotalListWeighting (G : SimpleGraph V) [Finite V] [AddCommMonoid M]
    (L_V : V → Finset M) (L_E : G.edgeSet → Finset M) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ ω : G.TotalWeighting M, ω.IsFromLists L_V L_E ∧ ω.IsVertexColoring

lemma hasTotalListWeighting_def (G : SimpleGraph V) [Finite V] [AddCommMonoid M]
    (L_V : V → Finset M) (L_E : G.edgeSet → Finset M) :
    G.HasTotalListWeighting L_V L_E =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : DecidableRel G.Adj := Classical.decRel G.Adj
       ∃ ω : G.TotalWeighting M, ω.IsFromLists L_V L_E ∧ ω.IsVertexColoring) :=
  rfl

/-- Characterization of `HasTotalListWeighting` with arbitrary `Fintype` and `DecidableRel`. -/
theorem hasTotalListWeighting_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] {L_V : V → Finset M} {L_E : G.edgeSet → Finset M} :
    G.HasTotalListWeighting L_V L_E ↔
      ∃ ω : G.TotalWeighting M, ω.IsFromLists L_V L_E ∧ ω.IsVertexColoring :=
  exists_congr fun ω ↦ and_congr_right' (TotalWeighting.isVertexColoring_congr_inst ω _ _ _ _)

/-- Monotonicity of `HasTotalListWeighting` under enlarging the lists. -/
theorem HasTotalListWeighting.mono {G : SimpleGraph V} [Finite V] [AddCommMonoid M]
    {L_V L_V' : V → Finset M} {L_E L_E' : G.edgeSet → Finset M}
    (h : G.HasTotalListWeighting L_V L_E) (hV : ∀ v, L_V v ⊆ L_V' v)
    (hE : ∀ e, L_E e ⊆ L_E' e) : G.HasTotalListWeighting L_V' L_E' := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨ω, hlists, hcol⟩ := hasTotalListWeighting_iff.mp h
  exact hasTotalListWeighting_iff.mpr ⟨ω, hlists.mono hV hE, hcol⟩

/-- The edgeless graph `⊥` admits a total list weighting whenever every vertex list is nonempty. -/
theorem hasTotalListWeighting_bot [Finite V] [AddCommMonoid M]
    {L_V : V → Finset M} {L_E : (⊥ : SimpleGraph V).edgeSet → Finset M}
    (hV : ∀ v, (L_V v).Nonempty) : (⊥ : SimpleGraph V).HasTotalListWeighting L_V L_E := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  exact hasTotalListWeighting_iff.mpr
    ⟨⟨fun v ↦ (hV v).choose, fun e ↦ False.elim (by simpa using e.property)⟩,
      ⟨fun v ↦ (hV v).choose_spec, fun e ↦ False.elim (by simpa using e.property)⟩,
      TotalWeighting.isVertexColoring_bot _⟩

/-- Graph isomorphisms preserve and reflect `HasTotalListWeighting`. -/
theorem Iso.hasTotalListWeighting_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] [AddCommMonoid M] (e : G ≃g H)
    (L_V : W → Finset M) (L_E : H.edgeSet → Finset M) :
    G.HasTotalListWeighting (fun v ↦ L_V (e v)) (fun ed ↦ L_E (e.toHom.mapEdgeSet ed)) ↔
      H.HasTotalListWeighting L_V L_E := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [SimpleGraph.hasTotalListWeighting_iff (G := G),
    SimpleGraph.hasTotalListWeighting_iff (G := H)]
  constructor
  · rintro ⟨ω, hlists, hcol⟩
    refine ⟨ω.pullback e.symm.toHom, ⟨fun w ↦ ?_, fun ed ↦ ?_⟩,
      (e.symm.totalIsVertexColoring_pullback_iff ω).mpr hcol⟩
    · have h := hlists.1 (e.symm w); dsimp only at h
      change ω.vertex (e.symm w) ∈ L_V w; simpa only [e.apply_symm_apply] using h
    · have heq : e.toHom.mapEdgeSet (e.symm.toHom.mapEdgeSet ed) = ed :=
        e.mapEdgeSet.apply_symm_apply ed
      simpa only [TotalWeighting.pullback_edge, EdgeLabeling.pullback_apply, heq] using
        hlists.2 (e.symm.toHom.mapEdgeSet ed)
  · rintro ⟨ω, hlists, hcol⟩
    exact ⟨ω.pullback e.toHom, (e.totalIsFromLists_pullback_iff ω L_V L_E).mpr hlists,
      (e.totalIsVertexColoring_pullback_iff ω).mpr hcol⟩

/-- A vertex-coloring `k`-edge-weighting gives a total list weighting from `{1}` and `[1, k]`. -/
theorem HasTotalListWeighting.of_hasVertexColoringWeighting {G : SimpleGraph V} [Finite V]
    {k : ℕ} (h : G.HasVertexColoringWeighting k) :
    G.HasTotalListWeighting (fun _ ↦ ({1} : Finset ℕ)) (fun _ ↦ Finset.Icc 1 k) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨ω, hωk, hωc⟩ := hasVertexColoringWeighting_iff.mp h
  exact hasTotalListWeighting_iff.mpr ⟨TotalWeighting.ofEdgeLabeling ω,
    ⟨fun _ ↦ Finset.mem_singleton_self 1, fun e ↦ Finset.mem_Icc.mpr (hωk e)⟩,
    (TotalWeighting.isVertexColoring_ofEdgeLabeling_iff ω).mpr hωc⟩

private lemma totalWeighting_induce_component_weightedDegree {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M] (c : G.ConnectedComponent)
    [Fintype c.supp] (ω₁ : G.TotalWeighting M) (ω₂ : (G.induce c.supp).TotalWeighting M)
    (hvert : ∀ x : c.supp, ω₂.vertex x = ω₁.vertex x.val)
    (hedge : ∀ x y : c.supp, ∀ h : G.Adj x.val y.val, ω₂.edge.get x y h = ω₁.edge.get x.val y.val h)
    (x : c.supp) : ω₂.weightedDegree x = ω₁.weightedDegree x.val := by
  rw [TotalWeighting.weightedDegree_def, TotalWeighting.weightedDegree_def, hvert x]
  congr 1; rw [EdgeLabeling.weightedDegree_def, EdgeLabeling.weightedDegree_def]
  refine Finset.sum_bij
    (fun y _ ↦ ⟨y.val.val, (G.mem_neighborFinset x.val y.val.val).mpr
      (((G.induce c.supp).mem_neighborFinset x y.val).mp y.property)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ by simp only [Subtype.ext_iff] at h ⊢; exact h)
    (fun w _ ↦ ⟨⟨⟨w.val, c.mem_supp_of_adj_mem_supp x.property
        ((G.mem_neighborFinset x.val w.val).mp w.property)⟩,
        ((G.induce c.supp).mem_neighborFinset x _).mpr
            ((G.mem_neighborFinset x.val w.val).mp w.property)⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩)
    (fun y _ ↦ hedge x y.val (((G.induce c.supp).mem_neighborFinset x y.val).mp y.property))

/-- A finite simple graph admits a total list weighting iff each connected component does. -/
theorem hasTotalListWeighting_iff_forall_connectedComponent (G : SimpleGraph V) [Finite V]
    [AddCommMonoid M] (L_V : V → Finset M) (L_E : G.edgeSet → Finset M) :
    G.HasTotalListWeighting L_V L_E ↔
      ∀ c : G.ConnectedComponent,
        (G.induce c.supp).HasTotalListWeighting (fun v ↦ L_V v.val)
          (fun e ↦ L_E ((Embedding.induce c.supp).toHom.mapEdgeSet e)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG c ↦ ?_, fun hcomps ↦ ?_⟩
  · obtain ⟨ω, hlists, hcol⟩ := hasTotalListWeighting_iff.mp hG
    let _ : Fintype c.supp := Fintype.ofFinite c.supp
    let ωc := ω.pullback (Embedding.induce c.supp).toHom
    refine hasTotalListWeighting_iff.mpr ⟨ωc, ⟨fun x ↦ hlists.1 x.val, fun e ↦ hlists.2 _⟩,
      fun x y hxy ↦ ?_⟩
    rw [totalWeighting_induce_component_weightedDegree c ω ωc (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) x,
      totalWeighting_induce_component_weightedDegree c ω ωc (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) y]
    exact hcol hxy
  · have hcomp_ex : ∀ c : G.ConnectedComponent, let _ : Fintype c.supp := Fintype.ofFinite c.supp
        ∃ ωc : (G.induce c.supp).TotalWeighting M,
          ωc.IsFromLists (fun v ↦ L_V v.val)
            (fun e ↦ L_E ((Embedding.induce c.supp).toHom.mapEdgeSet e)) ∧
            ωc.IsVertexColoring := fun c ↦ by
      let _ : Fintype c.supp := Fintype.ofFinite c.supp
      exact hasTotalListWeighting_iff.mp (hcomps c)
    choose ωc hclists hccol using hcomp_ex
    let ω := TotalWeighting.glueComponents ωc
    refine hasTotalListWeighting_iff.mpr
      ⟨ω, TotalWeighting.glueComponents_isFromLists ωc hclists, ?_⟩
    intro x y hxy
    set c := G.connectedComponentMk x
    have hy : y ∈ c.supp := c.mem_supp_of_adj_mem_supp rfl hxy
    let _ : Fintype c.supp := Fintype.ofFinite c.supp
    rw [← totalWeighting_induce_component_weightedDegree c ω (ωc c)
          (TotalWeighting.glueComponents_vertex ωc c)
          (TotalWeighting.glueComponents_edge_get ωc c) ⟨x, rfl⟩,
      ← totalWeighting_induce_component_weightedDegree c ω (ωc c)
          (TotalWeighting.glueComponents_vertex ωc c)
          (TotalWeighting.glueComponents_edge_get ωc c) ⟨y, hy⟩]
    exact hccol c (u := ⟨x, rfl⟩) (v := ⟨y, hy⟩) hxy

/-- A finite graph `G` is *`(a, b)`-total-list-choosable* over `M` if every vertex-list
assignment of size `≥ a` and edge-list assignment of size `≥ b` admits a vertex-coloring total
weighting. -/
def IsTotalListChoosable (G : SimpleGraph V) [Finite V] (M : Type*) [AddCommMonoid M]
    (a b : ℕ) : Prop :=
  ∀ (L_V : V → Finset M) (L_E : G.edgeSet → Finset M),
    (∀ v, a ≤ (L_V v).card) → (∀ e, b ≤ (L_E e).card) → G.HasTotalListWeighting L_V L_E

lemma isTotalListChoosable_def (G : SimpleGraph V) [Finite V] (M : Type*) [AddCommMonoid M]
    (a b : ℕ) :
    G.IsTotalListChoosable M a b =
      (∀ (L_V : V → Finset M) (L_E : G.edgeSet → Finset M),
        (∀ v, a ≤ (L_V v).card) → (∀ e, b ≤ (L_E e).card) → G.HasTotalListWeighting L_V L_E) :=
  rfl

/-- Characterization of `IsTotalListChoosable` with arbitrary `Fintype` and `DecidableRel`. -/
theorem isTotalListChoosable_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (M : Type*) [AddCommMonoid M] (a b : ℕ) :
    G.IsTotalListChoosable M a b ↔
      ∀ (L_V : V → Finset M) (L_E : G.edgeSet → Finset M),
        (∀ v, a ≤ (L_V v).card) → (∀ e, b ≤ (L_E e).card) →
          ∃ ω : G.TotalWeighting M, ω.IsFromLists L_V L_E ∧ ω.IsVertexColoring := by
  simp only [isTotalListChoosable_def, hasTotalListWeighting_iff]

/-- Monotonicity of `IsTotalListChoosable` in the list-size lower bounds `a` and `b`. -/
theorem IsTotalListChoosable.mono {G : SimpleGraph V} [Finite V] {M : Type*} [AddCommMonoid M]
    {a a' b b' : ℕ} (h : G.IsTotalListChoosable M a b) (ha : a ≤ a') (hb : b ≤ b') :
    G.IsTotalListChoosable M a' b' :=
  fun L_V L_E hV hE ↦ h L_V L_E (fun v ↦ ha.trans (hV v)) (fun e ↦ hb.trans (hE e))

/-- Graph isomorphisms preserve and reflect `IsTotalListChoosable`. -/
theorem Iso.isTotalListChoosable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) (M : Type*) [AddCommMonoid M] (a b : ℕ) :
    G.IsTotalListChoosable M a b ↔ H.IsTotalListChoosable M a b := by
  constructor
  · intro hG L_V L_E hV hE; rw [← e.hasTotalListWeighting_iff L_V L_E]
    exact hG _ _ (fun v ↦ hV (e v)) (fun ed ↦ hE (e.toHom.mapEdgeSet ed))
  · intro hH L_V L_E hV hE; rw [← e.symm.hasTotalListWeighting_iff L_V L_E]
    exact hH _ _ (fun w ↦ hV (e.symm w)) (fun ed ↦ hE (e.symm.toHom.mapEdgeSet ed))

/-- An injective `AddMonoidHom` `φ : M →+ N` pulls back `(a, b)`-total-list choosability. -/
theorem IsTotalListChoosable.of_injective_addMonoidHom {G : SimpleGraph V} [Finite V]
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {a b : ℕ}
    (φ : M →+ N) (hφ : Function.Injective φ) (hN : G.IsTotalListChoosable N a b) :
    G.IsTotalListChoosable M a b := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro L_V L_E hV hE; let emb : M ↪ N := ⟨φ, hφ⟩
  obtain ⟨ω', hlists', hcol'⟩ := hasTotalListWeighting_iff.mp
    (hN (fun v ↦ (L_V v).map emb) (fun e ↦ (L_E e).map emb)
      (fun v ↦ by simpa using hV v) (fun e ↦ by simpa using hE e))
  have hv_ex : ∀ v : V, ∃ x ∈ L_V v, φ x = ω'.vertex v := fun v ↦ by simpa [emb] using hlists'.1 v
  have he_ex : ∀ e : G.edgeSet, ∃ x ∈ L_E e, φ x = ω'.edge e := fun e ↦ by
    simpa [emb] using hlists'.2 e
  let ω : G.TotalWeighting M := ⟨fun v ↦ (hv_ex v).choose, fun e ↦ (he_ex e).choose⟩
  refine hasTotalListWeighting_iff.mpr
    ⟨ω, ⟨fun v ↦ (hv_ex v).choose_spec.1, fun e ↦ (he_ex e).choose_spec.1⟩, fun x y hxy heq ↦ ?_⟩
  apply hcol' hxy
  have hmap : ∀ z : V, φ (ω.weightedDegree z) = ω'.weightedDegree z := fun z ↦ by
    rw [TotalWeighting.weightedDegree_def, TotalWeighting.weightedDegree_def, map_add,
      (hv_ex z).choose_spec.2, ← EdgeLabeling.weightedDegree_compRight]
    exact congrArg (_ + ·)
      (EdgeLabeling.weightedDegree_congr_of_get fun w hadj ↦ (he_ex ⟨s(z, w), hadj⟩).choose_spec.2)
  rw [← hmap x, ← hmap y, heq]

/-- Converting `(a, b)`-total-list choosability over `ℝ` to `ℕ` via `Nat.cast : ℕ →+ ℝ`. -/
theorem IsTotalListChoosable.nat_of_real {G : SimpleGraph V} [Finite V] {a b : ℕ}
    (hR : G.IsTotalListChoosable ℝ a b) : G.IsTotalListChoosable ℕ a b :=
  hR.of_injective_addMonoidHom (Nat.castAddMonoidHom ℝ) Nat.cast_injective

end FiniteListWeighting

/-! ### 4. Induced List Restriction and Isolated-Edge Non-Isomorphism -/

section Restriction

variable {V M : Type*}

/-- Restrict a vertex-list assignment `L_V` to an induced vertex subset `S`. -/
def restrictVertexLists (L_V : V → Finset M) (S : Set V) : S → Finset M :=
  fun v ↦ L_V v.val

lemma restrictVertexLists_def (L_V : V → Finset M) (S : Set V) :
    restrictVertexLists L_V S = fun v ↦ L_V v.val :=
  rfl

@[simp, grind =]
lemma restrictVertexLists_apply (L_V : V → Finset M) (S : Set V) (v : S) :
    restrictVertexLists L_V S v = L_V v.val :=
  rfl

/-- Restrict an edge-list assignment `L_E` on `G` to the induced subgraph `G.induce S`. -/
def restrictEdgeLists (G : SimpleGraph V) (L_E : G.edgeSet → Finset M) (S : Set V) :
    (G.induce S).edgeSet → Finset M :=
  fun e ↦ L_E ((Embedding.induce S).toHom.mapEdgeSet e)

lemma restrictEdgeLists_def (G : SimpleGraph V) (L_E : G.edgeSet → Finset M) (S : Set V) :
    restrictEdgeLists G L_E S = fun e ↦ L_E ((Embedding.induce S).toHom.mapEdgeSet e) :=
  rfl

@[simp, grind =]
lemma restrictEdgeLists_apply (G : SimpleGraph V) (L_E : G.edgeSet → Finset M)
    (S : Set V) (e : (G.induce S).edgeSet) :
    restrictEdgeLists G L_E S e = L_E ((Embedding.induce S).toHom.mapEdgeSet e) :=
  rfl

/-- A graph without isolated edges cannot be isomorphic to $K_2$. -/
theorem HasNoIsolatedEdge.not_nonempty_iso_top_fin_two {G : SimpleGraph V}
    (h : G.HasNoIsolatedEdge) : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj] at h
  rintro ⟨φ⟩
  have hfin : ∀ {i : Fin 2} {w : V}, w ≠ φ.symm i → (⊤ : SimpleGraph (Fin 2)).Adj (1 - i) (φ w) →
      False := fun {i w} hne hadj ↦ by
    have h0 : (φ w).val ≠ i.val := fun heq ↦
      hne (φ.injective ((Fin.ext heq).trans (φ.apply_symm_apply i).symm))
    have h1 : (φ w).val ≠ (1 - i).val := fun heq ↦ hadj.ne' (Fin.ext heq)
    have hlt := (φ w).isLt
    fin_cases i <;> simp at h0 h1 <;> omega
  rcases h (φ.symm 0) (φ.symm 1) (φ.symm.map_adj_iff.mpr (by decide)) with
    ⟨w, hw1, h0w⟩ | ⟨w, hw0, h1w⟩
  · exact hfin (i := 1) hw1 (by simpa using φ.map_adj_iff.mpr h0w)
  · exact hfin (i := 0) hw0 (by simpa using φ.map_adj_iff.mpr h1w)

end Restriction

end SimpleGraph
