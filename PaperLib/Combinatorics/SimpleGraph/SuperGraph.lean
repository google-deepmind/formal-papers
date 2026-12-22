module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Order.Setoid.Basic

import Mathlib.Tactic.FinCases

/-!
# Super-Graphs, Universal Vertices, and Reduced Simple Graphs

Universe-polymorphic structural and metric theory of equivalence-relation super-graphs, universal
(dominant) vertices, and reduced simple graphs on `Mathlib` `SimpleGraph` carriers (following
Dalal, Mukherjee, and Patra, *Discrete Mathematics* 347 (2024), 113728):

1. **Equivalence-relation super-graphs (`SimpleGraph.superGraph`)**: spanning subgraph inclusion
   `G ≤ G.superGraph s`, clique formation on `s`-classes, `s`-invariance of adjacency, monotonicity
   in both `G` and `s`, boundary evaluations at `⊥` and `⊤`, idempotence, connectedness and
   extended-metric monotonicity, and equivariant graph isomorphisms `SimpleGraph.Iso.superGraphIso`.
2. **Universal (dominant) vertices (`SimpleGraph.IsUniversal`, `SimpleGraph.universalVerts`)**:
   characterization by eccentricity `≤ 1` (`= 1` on nontrivial types), behavior on `⊤` and `⊥`,
   monotonicity, isomorphism invariance, preservation and `s`-class closure in `G.superGraph s`,
   and global connectedness and extended diameter `≤ 2` whenever a universal vertex exists.
3. **Reduced simple graphs (`SimpleGraph.ReducedVerts`, `SimpleGraph.reducedGraph`)**: induced
   subgraph on `{u : V // ¬ G.IsUniversal u}`, canonical graph embedding, canonical isomorphism
   `SimpleGraph.reducedGraphIsoDeleteUniversalVerts` with `G.deleteUniversalVerts.coe`, isomorphism
   functoriality `SimpleGraph.Iso.reducedGraphIso`, walk lifting `Walk.toReducedGraph` and exact
   distance preservation whenever shortest walks bypass `G.universalVerts`, ambient distance-`2`
   collapse in the presence of a universal vertex, and full isomorphism with `G` when
   `G.universalVerts = ∅`.
4. **Concrete finite witnesses**: separation and strict `superGraph` inclusions on
   `starGraph (0 : Fin 4)`, plus geodesic bypass with nonempty `universalVerts` on `Fin 5`.

## Main declarations

* **Super-graphs**: `SimpleGraph.superGraph`, `SimpleGraph.superGraph_def`,
  `SimpleGraph.superGraph_adj`, `SimpleGraph.superGraph_adj_iff_equiv_or_exists_adj`,
  `SimpleGraph.le_superGraph`, `SimpleGraph.isClique_superGraph_equivClass`,
  `SimpleGraph.superGraph_adj_of_equiv`, `SimpleGraph.superGraph_mono_graph`,
  `SimpleGraph.superGraph_mono_setoid`, `SimpleGraph.superGraph_bot_setoid`,
  `SimpleGraph.superGraph_top_setoid`, `SimpleGraph.superGraph_idem`,
  `SimpleGraph.Connected.superGraph`, `SimpleGraph.ediam_superGraph_le`,
  `SimpleGraph.Iso.superGraphIso`.
* **Universal (dominant) vertices**: `SimpleGraph.mem_universalVerts_iff`,
  `SimpleGraph.isUniversal_iff_eccent_le_one`, `SimpleGraph.isUniversal_iff_eccent_eq_one`,
  `SimpleGraph.IsUniversal.mono`, `SimpleGraph.Iso.isUniversal_iff`,
  `SimpleGraph.IsUniversal.superGraph_of_equiv`, `SimpleGraph.IsUniversal.superGraph`,
  `SimpleGraph.IsUniversal.ediam_le_two`, `SimpleGraph.universalVerts_mono`,
  `SimpleGraph.universalVerts_subset_superGraph`.
* **Reduced simple graphs**: `SimpleGraph.ReducedVerts`, `SimpleGraph.reducedGraph`,
  `SimpleGraph.reducedGraph_def`, `SimpleGraph.reducedGraph_adj`,
  `SimpleGraph.reducedGraphIsoDeleteUniversalVerts`, `SimpleGraph.Iso.reducedGraphIso`,
  `SimpleGraph.edist_le_edist_reducedGraph`, `SimpleGraph.Walk.toReducedGraph`,
  `SimpleGraph.edist_reducedGraph_eq_of_exists_walk_not_isUniversal`,
  `SimpleGraph.reducedGraphIsoOfUniversalVertsEmpty`.

## References

* Janko Bra ci c, Bojan Kuzma, *On the diameter of a super-order-commuting graph*,
  arXiv:2401.14335 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Equivalence-Relation Super-Graphs -/

section SuperGraph

variable {V W : Type*}

/-- The **equivalence-relation super-graph** of `G : SimpleGraph V` with respect to an equivalence
relation `s : Setoid V`: two distinct vertices `x ≠ y` are adjacent if and only if there exist
representatives `u, v : V` satisfying `s.r u x`, `s.r v y`, and either `u = v` or `G.Adj u v`. -/
def superGraph (G : SimpleGraph V) (s : Setoid V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ u v : V, s.r u x ∧ s.r v y ∧ (u = v ∨ G.Adj u v)
  symm.symm _ _ := fun ⟨hne, u, v, hux, hvy, hor⟩ ↦
    ⟨hne.symm, v, u, hvy, hux, hor.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.superGraph`. -/
theorem superGraph_def (G : SimpleGraph V) (s : Setoid V) :
    (G.superGraph s).Adj = fun x y ↦
      x ≠ y ∧ ∃ u v : V, s.r u x ∧ s.r v y ∧ (u = v ∨ G.Adj u v) := rfl

/-- Two vertices `x, y` are adjacent in `G.superGraph s` iff `x ≠ y` and some `s`-representatives
`u, v` of `x, y` are equal or adjacent in `G`. -/
@[simp, grind =]
theorem superGraph_adj {G : SimpleGraph V} {s : Setoid V} {x y : V} :
    (G.superGraph s).Adj x y ↔
      x ≠ y ∧ ∃ u v : V, s.r u x ∧ s.r v y ∧ (u = v ∨ G.Adj u v) := Iff.rfl

/-- Equivalent characterization of adjacency in `G.superGraph s`: distinct `x ≠ y` are adjacent iff
`s.r x y` or there exist `u, v` with `s.r u x`, `s.r v y`, and `G.Adj u v`. -/
theorem superGraph_adj_iff_equiv_or_exists_adj {G : SimpleGraph V} {s : Setoid V} {x y : V} :
    (G.superGraph s).Adj x y ↔
      x ≠ y ∧ (s.r x y ∨ ∃ u v : V, s.r u x ∧ s.r v y ∧ G.Adj u v) := by
  rw [superGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, v, hux, hvy, rfl | hadj⟩
    · exact Or.inl (s.iseqv.trans (s.iseqv.symm hux) hvy)
    · exact Or.inr ⟨u, v, hux, hvy, hadj⟩
  · rintro (hxy | ⟨u, v, hux, hvy, hadj⟩)
    · exact ⟨x, x, s.iseqv.refl x, hxy, Or.inl rfl⟩
    · exact ⟨u, v, hux, hvy, Or.inr hadj⟩

/-- Distinct `s`-equivalent vertices are adjacent in `G.superGraph s`. -/
theorem superGraph_adj_of_ne_of_equiv {G : SimpleGraph V} {s : Setoid V} {x y : V}
    (hne : x ≠ y) (hxy : s.r x y) : (G.superGraph s).Adj x y :=
  superGraph_adj_iff_equiv_or_exists_adj.mpr ⟨hne, Or.inl hxy⟩

/-- Every simple graph `G` is a spanning subgraph of `G.superGraph s`. -/
theorem le_superGraph (G : SimpleGraph V) (s : Setoid V) : G ≤ G.superGraph s :=
  fun x y hadj ↦ ⟨hadj.ne, x, y, s.iseqv.refl x, s.iseqv.refl y, Or.inr hadj⟩

/-- For every `x : V`, the `s`-equivalence class `{y : V | s.r y x}` is a clique in
`G.superGraph s`. -/
theorem isClique_superGraph_equivClass (G : SimpleGraph V) (s : Setoid V) (x : V) :
    (G.superGraph s).IsClique {y : V | s.r y x} :=
  fun _ hy₁ _ hy₂ hne ↦ ⟨hne, x, x, s.iseqv.symm hy₁, s.iseqv.symm hy₂, Or.inl rfl⟩

/-- Adjacency in `G.superGraph s` is invariant under replacing endpoints by `s`-equivalent distinct
vertices. -/
theorem superGraph_adj_of_equiv {G : SimpleGraph V} {s : Setoid V} {x₁ x₂ y₁ y₂ : V}
    (hx : s.r x₁ x₂) (hy : s.r y₁ y₂) (hne : x₂ ≠ y₂) (hadj : (G.superGraph s).Adj x₁ y₁) :
    (G.superGraph s).Adj x₂ y₂ := by
  obtain ⟨-, u, v, hux, hvy, hor⟩ := hadj
  exact ⟨hne, u, v, s.iseqv.trans hux hx, s.iseqv.trans hvy hy, hor⟩

/-- Monotonicity of `SimpleGraph.superGraph` in the underlying graph. -/
@[gcongr]
theorem superGraph_mono_graph {G G' : SimpleGraph V} {s : Setoid V} (h : G ≤ G') :
    G.superGraph s ≤ G'.superGraph s :=
  fun _ _ ⟨hne, u, v, hux, hvy, hor⟩ ↦ ⟨hne, u, v, hux, hvy, hor.imp_right (@h u v)⟩

/-- Monotonicity of `SimpleGraph.superGraph` in the equivalence relation. -/
@[gcongr]
theorem superGraph_mono_setoid {G : SimpleGraph V} {s₁ s₂ : Setoid V} (h : s₁ ≤ s₂) :
    G.superGraph s₁ ≤ G.superGraph s₂ :=
  fun _ _ ⟨hne, u, v, hux, hvy, hor⟩ ↦ ⟨hne, u, v, h hux, h hvy, hor⟩

/-- Joint monotonicity of `SimpleGraph.superGraph` in both the graph and the setoid. -/
theorem superGraph_mono {G G' : SimpleGraph V} {s₁ s₂ : Setoid V}
    (hG : G ≤ G') (hs : s₁ ≤ s₂) : G.superGraph s₁ ≤ G'.superGraph s₂ :=
  (superGraph_mono_graph hG).trans (superGraph_mono_setoid hs)

/-- At the discrete equivalence relation `⊥ : Setoid V` (equality), `G.superGraph ⊥ = G`. -/
@[simp]
theorem superGraph_bot_setoid (G : SimpleGraph V) : G.superGraph (⊥ : Setoid V) = G := by
  refine le_antisymm (fun x y ⟨hne, u, v, hux, hvy, hor⟩ ↦ ?_) (le_superGraph G ⊥)
  change u = x at hux; change v = y at hvy; subst hux hvy
  exact hor.resolve_left hne

/-- At the indiscrete equivalence relation `⊤ : Setoid V`, `G.superGraph ⊤ = ⊤`. -/
@[simp]
theorem superGraph_top_setoid (G : SimpleGraph V) : G.superGraph (⊤ : Setoid V) = ⊤ := by
  ext x y
  exact ⟨Adj.ne, fun hne ↦ ⟨hne, x, x, trivial, trivial, Or.inl rfl⟩⟩

/-- Any super-graph of the complete graph `⊤` is `⊤`. -/
@[simp]
theorem top_superGraph (s : Setoid V) : (⊤ : SimpleGraph V).superGraph s = ⊤ :=
  top_unique (le_superGraph ⊤ s)

/-- In `(⊥ : SimpleGraph V).superGraph s`, two vertices are adjacent iff they are distinct and
`s`-equivalent. -/
theorem bot_superGraph_adj {s : Setoid V} {x y : V} :
    ((⊥ : SimpleGraph V).superGraph s).Adj x y ↔ x ≠ y ∧ s.r x y := by
  rw [superGraph_adj_iff_equiv_or_exists_adj]
  simp

/-- Forming the `s`-super-graph is an idempotent closure operation on `SimpleGraph V`. -/
@[simp]
theorem superGraph_idem (G : SimpleGraph V) (s : Setoid V) :
    (G.superGraph s).superGraph s = G.superGraph s := by
  refine le_antisymm (fun x y ⟨hne, u, v, hux, hvy, hor⟩ ↦ ?_) (le_superGraph (G.superGraph s) s)
  exact hor.elim (fun h ↦ ⟨hne, u, u, hux, h ▸ hvy, Or.inl rfl⟩)
    (superGraph_adj_of_equiv hux hvy hne)

/-- Reachability in `G` implies reachability in `G.superGraph s`. -/
theorem Reachable.superGraph {G : SimpleGraph V} {s : Setoid V} {u v : V}
    (h : G.Reachable u v) : (G.superGraph s).Reachable u v :=
  h.elim fun p ↦ ⟨p.map (Hom.ofLE (le_superGraph G s))⟩

/-- Connectedness is preserved under passing from `G` to `G.superGraph s`. -/
theorem Connected.superGraph {G : SimpleGraph V} {s : Setoid V} (hG : G.Connected) :
    (G.superGraph s).Connected :=
  (G.superGraph s).connected_iff.mpr ⟨fun u v ↦ (hG u v).superGraph, hG.nonempty⟩

/-- Passing to `G.superGraph s` can only decrease extended shortest-path distances. -/
theorem edist_superGraph_le (G : SimpleGraph V) (s : Setoid V) (u v : V) :
    (G.superGraph s).edist u v ≤ G.edist u v :=
  edist_anti (le_superGraph G s)

/-- Any two `s`-equivalent vertices lie at extended distance at most `1` in `G.superGraph s`. -/
theorem edist_superGraph_le_one_of_equiv {G : SimpleGraph V} {s : Setoid V} {u v : V}
    (huv : s.r u v) : (G.superGraph s).edist u v ≤ 1 := by
  rw [edist_le_one_iff_adj_or_eq]
  exact (eq_or_ne u v).elim Or.inr fun hne ↦ Or.inl (superGraph_adj_of_ne_of_equiv hne huv)

/-- Passing to `G.superGraph s` can only decrease vertex eccentricities. -/
theorem eccent_superGraph_le (G : SimpleGraph V) (s : Setoid V) (u : V) :
    (G.superGraph s).eccent u ≤ G.eccent u :=
  iSup_mono fun v ↦ edist_superGraph_le G s u v

/-- Passing to `G.superGraph s` can only decrease the extended diameter. -/
theorem ediam_superGraph_le (G : SimpleGraph V) (s : Setoid V) :
    (G.superGraph s).ediam ≤ G.ediam :=
  ediam_anti (le_superGraph G s)

/-- An equivariant graph isomorphism `φ : G ≃g H` intertwining `s₁ : Setoid V` and `s₂ : Setoid W`
induces a graph isomorphism `G.superGraph s₁ ≃g H.superGraph s₂`. -/
def Iso.superGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {s₁ : Setoid V} {s₂ : Setoid W} (hφ : ∀ x y, s₁.r x y ↔ s₂.r (φ x) (φ y)) :
    G.superGraph s₁ ≃g H.superGraph s₂ where
  toEquiv := φ.toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, superGraph_adj]
    refine ⟨fun ⟨hne, u', v', hu', hv', hor⟩ ↦ ⟨fun hxy ↦ hne (congrArg φ hxy),
      φ.symm u', φ.symm v',
      (hφ (φ.symm u') x).mpr (by simpa [φ.apply_symm_apply] using hu'),
      (hφ (φ.symm v') y).mpr (by simpa [φ.apply_symm_apply] using hv'), ?_⟩,
      fun ⟨hne, u, v, hux, hvy, hor⟩ ↦
        ⟨φ.injective.ne hne, φ u, φ v, (hφ u x).mp hux, (hφ v y).mp hvy,
          hor.imp (congrArg φ) φ.map_adj_iff.mpr⟩⟩
    rcases hor with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hadj))

/-- Applying `Iso.superGraphIso` agrees with the underlying graph isomorphism `φ`. -/
@[simp]
theorem Iso.superGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {s₁ : Setoid V} {s₂ : Setoid W} (hφ : ∀ x y, s₁.r x y ↔ s₂.r (φ x) (φ y)) (x : V) :
    φ.superGraphIso hφ x = φ x := rfl

/-- Applying the inverse of `Iso.superGraphIso` agrees with `φ.symm`. -/
@[simp]
theorem Iso.superGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {s₁ : Setoid V} {s₂ : Setoid W} (hφ : ∀ x y, s₁.r x y ↔ s₂.r (φ x) (φ y)) (y : W) :
    (φ.superGraphIso hφ).symm y = φ.symm y := rfl

end SuperGraph

/-! ### 2. Universal (Dominant) Vertices and the Universal Vertex Set -/

section Universal

variable {V W : Type*}

/-- Membership in `G.universalVerts` is equivalent to `G.IsUniversal u` (also called a dominant
vertex in the super-graph literature). -/
theorem mem_universalVerts_iff {G : SimpleGraph V} {u : V} :
    u ∈ G.universalVerts ↔ G.IsUniversal u := Iff.rfl

/-- A vertex `u` is universal (dominant) in `G` if and only if its eccentricity satisfies
`G.eccent u ≤ 1`. -/
theorem isUniversal_iff_eccent_le_one {G : SimpleGraph V} {u : V} :
    G.IsUniversal u ↔ G.eccent u ≤ 1 := (eccent_le_one_iff u).symm

/-- On a nontrivial vertex type, `u` is universal in `G` if and only if `G.eccent u = 1`. -/
theorem isUniversal_iff_eccent_eq_one [Nontrivial V] {G : SimpleGraph V} {u : V} :
    G.IsUniversal u ↔ G.eccent u = 1 := (eccent_eq_one_iff u).symm

/-- Every vertex is universal in the complete graph `⊤`. -/
theorem isUniversal_top (u : V) : (⊤ : SimpleGraph V).IsUniversal u :=
  IsUniversal.top

/-- In the edgeless graph `⊥`, a vertex `u` is universal iff `V` is a subsingleton. -/
theorem isUniversal_bot_iff_subsingleton {u : V} :
    (⊥ : SimpleGraph V).IsUniversal u ↔ Subsingleton V := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ _ huv ↦ (huv (Subsingleton.elim u _)).elim⟩
  by_contra hxy
  exact (ne_or_eq u x).elim (fun hux ↦ h hux) fun hux ↦ h (hux ▸ hxy)

/-- On a nontrivial vertex type, no vertex is universal in `⊥`. -/
theorem not_isUniversal_bot [Nontrivial V] (u : V) : ¬ (⊥ : SimpleGraph V).IsUniversal u :=
  fun h ↦ not_subsingleton V (isUniversal_bot_iff_subsingleton.mp h)

/-- Universality (dominance) is monotone with respect to edge inclusion `G ≤ G'`. -/
theorem IsUniversal.mono {G G' : SimpleGraph V} {u : V} (h : G ≤ G') (hu : G.IsUniversal u) :
    G'.IsUniversal u :=
  fun _ hne ↦ h (hu hne)

/-- Graph isomorphisms preserve and reflect universal vertices. -/
theorem Iso.isUniversal_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {u : V} :
    H.IsUniversal (φ u) ↔ G.IsUniversal u := by
  refine ⟨fun h _ huv ↦ φ.map_adj_iff.mp (h (φ.injective.ne huv)), fun h w huw ↦ ?_⟩
  have hne : u ≠ φ.symm w := fun heq ↦ huw (by simp [heq])
  simpa [φ.apply_symm_apply] using φ.map_adj_iff.mpr (h hne)

/-- Equivalence-class closure of universality in `G.superGraph s`: if `u` is universal in `G` and
`s.r v u`, then `v` is universal in `G.superGraph s`. -/
theorem IsUniversal.superGraph_of_equiv {G : SimpleGraph V} {s : Setoid V} {u v : V}
    (hu : G.IsUniversal u) (hvu : s.r v u) : (G.superGraph s).IsUniversal v := by
  intro w hvw
  rcases eq_or_ne u w with rfl | huw
  · exact superGraph_adj_of_ne_of_equiv hvw hvu
  · exact ⟨hvw, u, w, s.iseqv.symm hvu, s.iseqv.refl w, Or.inr (hu huw)⟩

/-- Every universal vertex of `G` remains universal in `G.superGraph s`. -/
theorem IsUniversal.superGraph {G : SimpleGraph V} {s : Setoid V} {u : V}
    (hu : G.IsUniversal u) : (G.superGraph s).IsUniversal u :=
  hu.superGraph_of_equiv (s.iseqv.refl u)

/-- Any graph possessing a universal vertex is connected. -/
theorem IsUniversal.connected {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u) : G.Connected :=
  Connected.of_isUniversal hu

/-- Any graph possessing a universal vertex has extended diameter at most `2`. -/
theorem IsUniversal.ediam_le_two {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u) :
    G.ediam ≤ 2 := by
  have hecc : G.eccent u ≤ 1 := isUniversal_iff_eccent_le_one.mp hu
  refine ediam_le_of_edist_le fun v w ↦ ?_
  calc G.edist v w ≤ G.edist v u + G.edist u w := SimpleGraph.edist_triangle
    _ = G.edist u v + G.edist u w := by rw [edist_comm]
    _ ≤ 1 + 1 := add_le_add (edist_le_eccent.trans hecc) (edist_le_eccent.trans hecc)
    _ = 2 := rfl

/-- The universal vertex set of `⊤` is `Set.univ`. -/
theorem universalVerts_top : (⊤ : SimpleGraph V).universalVerts = Set.univ :=
  Set.eq_univ_of_forall isUniversal_top

/-- On a nontrivial vertex type, the universal vertex set of `⊥` is empty. -/
theorem universalVerts_bot_of_nontrivial [Nontrivial V] :
    (⊥ : SimpleGraph V).universalVerts = ∅ :=
  Set.eq_empty_of_forall_notMem not_isUniversal_bot

/-- Monotonicity of `SimpleGraph.universalVerts` under edge inclusion. -/
theorem universalVerts_mono {G G' : SimpleGraph V} (h : G ≤ G') :
    G.universalVerts ⊆ G'.universalVerts :=
  fun _ hu ↦ IsUniversal.mono h hu

/-- Passing to `G.superGraph s` preserves all universal vertices of `G`. -/
theorem universalVerts_subset_superGraph (G : SimpleGraph V) (s : Setoid V) :
    G.universalVerts ⊆ (G.superGraph s).universalVerts :=
  fun _ hu ↦ hu.superGraph

end Universal

/-! ### 3. Reduced Simple Graphs and Shortest-Path Reflection -/

section ReducedGraph

variable {V W : Type*}

/-- The subtype of non-universal (reduced) vertices of a simple graph `G`. -/
abbrev ReducedVerts (G : SimpleGraph V) : Type _ :=
  {u : V // ¬ G.IsUniversal u}

/-- The **reduced simple graph** of `G`, induced on its non-universal vertices
`{u : V | ¬ G.IsUniversal u}`. -/
def reducedGraph (G : SimpleGraph V) : SimpleGraph G.ReducedVerts :=
  G.induce {u : V | ¬ G.IsUniversal u}

/-- Definitional unfolding of `SimpleGraph.reducedGraph`. -/
theorem reducedGraph_def (G : SimpleGraph V) :
    G.reducedGraph = G.induce {u : V | ¬ G.IsUniversal u} := rfl

/-- Two reduced vertices are adjacent in `G.reducedGraph` iff they are adjacent in `G`. -/
@[simp, grind =]
theorem reducedGraph_adj {G : SimpleGraph V} {x y : G.ReducedVerts} :
    G.reducedGraph.Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- The canonical graph embedding `G.reducedGraph ↪g G` given by subtype coercion. -/
def reducedGraphEmbedding (G : SimpleGraph V) : G.reducedGraph ↪g G where
  toEmbedding := Function.Embedding.subtype _
  map_rel_iff' := Iff.rfl

/-- Coercion rule for `SimpleGraph.reducedGraphEmbedding`. -/
@[simp]
theorem reducedGraphEmbedding_apply (G : SimpleGraph V) (x : G.ReducedVerts) :
    G.reducedGraphEmbedding x = x.val := rfl

/-- Canonical graph isomorphism between `G.reducedGraph` and the `SimpleGraph` coerced from
`G.deleteUniversalVerts`. -/
def reducedGraphIsoDeleteUniversalVerts (G : SimpleGraph V) :
    G.reducedGraph ≃g G.deleteUniversalVerts.coe where
  toFun x := ⟨x.val, ⟨trivial, x.property⟩⟩
  invFun y := ⟨y.val, y.property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {x y} := by
    simp [mem_universalVerts_iff, x.property, y.property]

/-- Evaluation rule for `SimpleGraph.reducedGraphIsoDeleteUniversalVerts`. -/
@[simp]
theorem reducedGraphIsoDeleteUniversalVerts_apply (G : SimpleGraph V) (x : G.ReducedVerts) :
    G.reducedGraphIsoDeleteUniversalVerts x = ⟨x.val, ⟨trivial, x.property⟩⟩ := rfl

/-- Inverse evaluation rule for `SimpleGraph.reducedGraphIsoDeleteUniversalVerts`. -/
@[simp]
theorem reducedGraphIsoDeleteUniversalVerts_symm_apply (G : SimpleGraph V)
    (y : G.deleteUniversalVerts.verts) :
    G.reducedGraphIsoDeleteUniversalVerts.symm y = ⟨y.val, y.property.2⟩ := rfl

/-- Any graph isomorphism `φ : G ≃g H` restricts to a graph isomorphism
`G.reducedGraph ≃g H.reducedGraph` on non-universal vertices. -/
def Iso.reducedGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.reducedGraph ≃g H.reducedGraph where
  toFun x := ⟨φ x.val, fun hd ↦ x.property (φ.isUniversal_iff.mp hd)⟩
  invFun y := ⟨φ.symm y.val, fun hd ↦ y.property (φ.symm.isUniversal_iff.mp hd)⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.val)
  map_rel_iff' := φ.map_adj_iff

/-- Applying `Iso.reducedGraphIso` maps `x` to `⟨φ x.1, _⟩`. -/
@[simp]
theorem Iso.reducedGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (x : G.ReducedVerts) :
    φ.reducedGraphIso x = ⟨φ x.val, fun hd ↦ x.property (φ.isUniversal_iff.mp hd)⟩ := rfl

/-- Applying the inverse of `Iso.reducedGraphIso` maps `y` to `⟨φ.symm y.1, _⟩`. -/
@[simp]
theorem Iso.reducedGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (y : H.ReducedVerts) :
    φ.reducedGraphIso.symm y = ⟨φ.symm y.val, fun hd ↦ y.property (φ.symm.isUniversal_iff.mp hd)⟩ :=
      rfl

/-- Underlying vertex value of `φ.reducedGraphIso x`. -/
theorem Iso.reducedGraphIso_coe {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (x : G.ReducedVerts) : (φ.reducedGraphIso x : W) = φ x.val := rfl

/-- Underlying vertex value of `φ.reducedGraphIso.symm y`. -/
theorem Iso.reducedGraphIso_symm_coe {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (y : H.ReducedVerts) : (φ.reducedGraphIso.symm y : V) = φ.symm y.val := rfl

/-- Ambient extended distance in `G` never exceeds extended distance in `G.reducedGraph`. -/
theorem edist_le_edist_reducedGraph (G : SimpleGraph V) (x y : G.ReducedVerts) :
    G.edist x.val y.val ≤ G.reducedGraph.edist x y :=
  G.reducedGraphEmbedding.toHom.edist_le x y

/-- Distance at most `1` is preserved and reflected between `G.reducedGraph` and `G`. -/
theorem edist_reducedGraph_le_one_iff {G : SimpleGraph V} {x y : G.ReducedVerts} :
    G.reducedGraph.edist x y ≤ 1 ↔ G.edist x.val y.val ≤ 1 := by
  rw [edist_le_one_iff_adj_or_eq, edist_le_one_iff_adj_or_eq, reducedGraph_adj, Subtype.ext_iff]

/-- Distance equal to `1` is preserved and reflected between `G.reducedGraph` and `G`. -/
theorem edist_reducedGraph_eq_one_iff {G : SimpleGraph V} {x y : G.ReducedVerts} :
    G.reducedGraph.edist x y = 1 ↔ G.edist x.val y.val = 1 := by
  rw [edist_eq_one_iff_adj, edist_eq_one_iff_adj, reducedGraph_adj]

/-- Lift an ambient walk `p : G.Walk u v` whose support avoids universal vertices to a walk in
`G.reducedGraph` of the same length. -/
def Walk.toReducedGraph {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hu : ¬ G.IsUniversal u) (hv : ¬ G.IsUniversal v),
      (∀ z ∈ p.support, ¬ G.IsUniversal z) → G.reducedGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (u := a) (v := w) hadj q, _, hv, hsupp =>
    have hw : ¬ G.IsUniversal w :=
      hsupp w (Walk.support_cons hadj q ▸ List.mem_cons_of_mem a q.start_mem_support)
    .cons (reducedGraph_adj.mpr hadj) (q.toReducedGraph hw hv fun z hz ↦
      hsupp z (Walk.support_cons hadj q ▸ List.mem_cons_of_mem a hz))

/-- Lifting an ambient walk via `Walk.toReducedGraph` preserves walk length. -/
@[simp]
theorem Walk.length_toReducedGraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hu : ¬ G.IsUniversal u) (hv : ¬ G.IsUniversal v)
    (hsupp : ∀ z ∈ p.support, ¬ G.IsUniversal z) :
    (p.toReducedGraph hu hv hsupp).length = p.length := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih => simp [Walk.toReducedGraph, ih]

/-- Any ambient walk in `G` between `x.1` and `y.1` avoiding universal vertices bounds
`G.reducedGraph.edist x y` from above by its length. -/
theorem edist_reducedGraph_le_length_of_forall_not_isUniversal {G : SimpleGraph V}
    {x y : G.ReducedVerts} (p : G.Walk x.val y.val) (hp : ∀ z ∈ p.support, ¬ G.IsUniversal z) :
    G.reducedGraph.edist x y ≤ p.length := by
  have hlen := Walk.length_toReducedGraph p x.property y.property hp
  exact hlen ▸ (p.toReducedGraph x.property y.property hp).edist_le

/-- If `G` admits a shortest walk between `x.1` and `y.1` whose support avoids `G.universalVerts`,
then `G.reducedGraph.edist x y = G.edist x.1 y.1`. -/
theorem edist_reducedGraph_eq_of_exists_walk_not_isUniversal {G : SimpleGraph V}
    {x y : G.ReducedVerts}
    (h : ∃ p : G.Walk x.val y.val, (p.length : ℕ∞) = G.edist x.val y.val ∧
      ∀ z ∈ p.support, ¬ G.IsUniversal z) :
    G.reducedGraph.edist x y = G.edist x.val y.val := by
  obtain ⟨p, hlen, hp⟩ := h
  exact le_antisymm (hlen ▸ edist_reducedGraph_le_length_of_forall_not_isUniversal p hp)
    (G.edist_le_edist_reducedGraph x y)

/-- Distinct non-adjacent reduced vertices sharing a non-universal common neighbor lie at extended
distance `2` in both `G.reducedGraph` and `G`. -/
theorem edist_reducedGraph_eq_two_of_commonNeighbor_not_isUniversal {G : SimpleGraph V}
    {x y : G.ReducedVerts} (hne : x ≠ y) (hnadj : ¬ G.Adj x.val y.val)
    {w : V} (hw : ¬ G.IsUniversal w) (hxw : G.Adj x.val w) (hyw : G.Adj y.val w) :
    G.reducedGraph.edist x y = 2 ∧ G.edist x.val y.val = 2 :=
  ⟨edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨⟨w, hw⟩,
      G.reducedGraph.mem_commonNeighbors.mpr ⟨hxw, hyw⟩⟩⟩,
    edist_eq_two_iff.mpr ⟨mt Subtype.ext hne, hnadj,
      ⟨w, G.mem_commonNeighbors.mpr ⟨hxw, hyw⟩⟩⟩⟩

/-- Whenever `G` possesses a universal vertex `d`, any two distinct non-adjacent reduced vertices
satisfy `G.edist x.1 y.1 = 2` in the ambient graph `G`. -/
theorem edist_eq_two_of_isUniversal_of_not_adj {G : SimpleGraph V} {d : V} (hd : G.IsUniversal d)
    {x y : G.ReducedVerts} (hne : x ≠ y) (hnadj : ¬ G.Adj x.val y.val) :
    G.edist x.val y.val = 2 := by
  have hdx : d ≠ x.val := fun h ↦ x.property (h ▸ hd)
  have hdy : d ≠ y.val := fun h ↦ y.property (h ▸ hd)
  exact edist_eq_two_iff.mpr ⟨mt Subtype.ext hne, hnadj,
    ⟨d, G.mem_commonNeighbors.mpr ⟨(hd hdx).symm, (hd hdy).symm⟩⟩⟩

/-- When `G` has no universal vertices (`G.universalVerts = ∅`), subtype coercion is a graph
isomorphism `G.reducedGraph ≃g G`. -/
def reducedGraphIsoOfUniversalVertsEmpty {G : SimpleGraph V} (h : G.universalVerts = ∅) :
    G.reducedGraph ≃g G where
  toFun x := x.val
  invFun v := ⟨v, Set.eq_empty_iff_forall_notMem.mp h v⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Evaluation rule for `SimpleGraph.reducedGraphIsoOfUniversalVertsEmpty`. -/
@[simp]
theorem reducedGraphIsoOfUniversalVertsEmpty_apply {G : SimpleGraph V}
    (h : G.universalVerts = ∅) (x : G.ReducedVerts) :
    G.reducedGraphIsoOfUniversalVertsEmpty h x = x.val := rfl

/-- Inverse evaluation rule for `SimpleGraph.reducedGraphIsoOfUniversalVertsEmpty`. -/
@[simp]
theorem reducedGraphIsoOfUniversalVertsEmpty_symm_apply {G : SimpleGraph V}
    (h : G.universalVerts = ∅) (v : V) :
    (G.reducedGraphIsoOfUniversalVertsEmpty h).symm v =
      ⟨v, Set.eq_empty_iff_forall_notMem.mp h v⟩ := rfl

/-- When `G.universalVerts = ∅`, `G.reducedGraph` preserves all extended distances of `G`. -/
theorem edist_reducedGraph_eq_of_universalVerts_eq_empty {G : SimpleGraph V}
    (h : G.universalVerts = ∅) (x y : G.ReducedVerts) :
    G.reducedGraph.edist x y = G.edist x.val y.val :=
  ((G.reducedGraphIsoOfUniversalVertsEmpty h).edist_eq x y).symm

/-- When `G.universalVerts = ∅`, `G.reducedGraph` has the same extended diameter as `G`. -/
theorem ediam_reducedGraph_eq_of_universalVerts_eq_empty {G : SimpleGraph V}
    (h : G.universalVerts = ∅) : G.reducedGraph.ediam = G.ediam := by
  let φ := G.reducedGraphIsoOfUniversalVertsEmpty h
  exact le_antisymm (ediam_le_of_edist_le fun x y ↦ φ.edist_eq x y ▸ edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ φ.symm.edist_eq u v ▸ edist_le_ediam)

end ReducedGraph

/-! ### 4. Concrete Finite Separation and Bypass Witnesses -/

section Witnesses

/-- On `Fin 4`, the star graph centered at `0` has universal vertex set `{0}`. -/
theorem universalVerts_starGraph_fin_four :
    (starGraph (0 : Fin 4)).universalVerts = {0} := by
  ext u
  rw [mem_universalVerts_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hu _ huv ↦ starGraph_adj.mpr ⟨huv, Or.inl hu⟩⟩
  by_contra hu0
  rcases eq_or_ne u 1 with rfl | hu1
  · exact absurd (h (by decide : (1 : Fin 4) ≠ 2)) (by decide)
  · exact (starGraph_adj.mp (h hu1)).2.elim hu0 fun h10 ↦ absurd h10 (by decide)

/-- The reduced graph of `starGraph (0 : Fin 4)` on `{1, 2, 3}` is the edgeless graph `⊥`. -/
theorem reducedGraph_starGraph_fin_four_eq_bot :
    (starGraph (0 : Fin 4)).reducedGraph = ⊥ := by
  ext x y
  simp only [reducedGraph_adj, starGraph_adj, bot_adj, iff_false, not_and, not_or]
  have hx0 : x.val ≠ 0 := fun h ↦
    x.property (by rw [← mem_universalVerts_iff, universalVerts_starGraph_fin_four]; exact h)
  have hy0 : y.val ≠ 0 := fun h ↦
    y.property (by rw [← mem_universalVerts_iff, universalVerts_starGraph_fin_four]; exact h)
  exact fun _ ↦ ⟨hx0, hy0⟩

/-- The reduced graph of `starGraph (0 : Fin 4)` is disconnected. -/
theorem not_connected_reducedGraph_starGraph_fin_four :
    ¬ (starGraph (0 : Fin 4)).reducedGraph.Connected := by
  intro hconn
  have h1 : ¬ (starGraph (0 : Fin 4)).IsUniversal 1 := by
    rw [← mem_universalVerts_iff, universalVerts_starGraph_fin_four]; decide
  have h2 : ¬ (starGraph (0 : Fin 4)).IsUniversal 2 := by
    rw [← mem_universalVerts_iff, universalVerts_starGraph_fin_four]; decide
  have hr : (⊥ : SimpleGraph (starGraph (0 : Fin 4)).ReducedVerts).Reachable ⟨1, h1⟩ ⟨2, h2⟩ :=
    reducedGraph_starGraph_fin_four_eq_bot ▸ hconn ⟨1, h1⟩ ⟨2, h2⟩
  exact (show (1 : Fin 4) ≠ 2 by decide) (congrArg Subtype.val (reachable_bot.mp hr))

/-- In `starGraph (0 : Fin 4)`, leaves `1` and `2` lie at ambient distance `2` (through the
universal center `0`) while their reduced-graph distance is `⊤`. -/
theorem edist_lt_edist_reducedGraph_starGraph_fin_four :
    ∃ x y : (starGraph (0 : Fin 4)).ReducedVerts,
      (starGraph (0 : Fin 4)).edist x.val y.val = 2 ∧
      (starGraph (0 : Fin 4)).reducedGraph.edist x y = ⊤ := by
  have h0 : (starGraph (0 : Fin 4)).IsUniversal 0 := by
    rw [← mem_universalVerts_iff, universalVerts_starGraph_fin_four]; rfl
  have h1 : ¬ (starGraph (0 : Fin 4)).IsUniversal 1 := by
    rw [← mem_universalVerts_iff, universalVerts_starGraph_fin_four]; decide
  have h2 : ¬ (starGraph (0 : Fin 4)).IsUniversal 2 := by
    rw [← mem_universalVerts_iff, universalVerts_starGraph_fin_four]; decide
  have hne : (⟨1, h1⟩ : (starGraph (0 : Fin 4)).ReducedVerts) ≠ ⟨2, h2⟩ :=
    fun h ↦ (show (1 : Fin 4) ≠ 2 by decide) (congrArg Subtype.val h)
  have hnadj : ¬ (starGraph (0 : Fin 4)).Adj 1 2 := by decide
  refine ⟨⟨1, h1⟩, ⟨2, h2⟩, edist_eq_two_of_isUniversal_of_not_adj h0 hne hnadj, ?_⟩
  rw [reducedGraph_starGraph_fin_four_eq_bot]
  exact edist_bot_of_ne hne

/-- Nontrivial equivalence relation on `Fin 4` identifying `1` and `2` and keeping `0` and `3`
as singletons. -/
def finFourPairSetoid : Setoid (Fin 4) :=
  Setoid.ker fun i : Fin 4 ↦ if i = 2 then (1 : Fin 4) else i

/-- Passing to `superGraph` under `finFourPairSetoid` strictly enlarges `starGraph (0 : Fin 4)`. -/
theorem starGraph_lt_superGraph_fin_four :
    starGraph (0 : Fin 4) < (starGraph (0 : Fin 4)).superGraph finFourPairSetoid := by
  refine lt_of_le_of_ne (le_superGraph _ _) fun heq ↦ ?_
  have hadj : ((starGraph (0 : Fin 4)).superGraph finFourPairSetoid).Adj 1 2 :=
    superGraph_adj_of_ne_of_equiv (by decide) rfl
  rw [← heq] at hadj
  exact absurd hadj (by decide)

/-- The super-graph `(starGraph (0 : Fin 4)).superGraph finFourPairSetoid` is strictly smaller than
the complete graph `⊤` (vertices `1` and `3` remain non-adjacent). -/
theorem superGraph_starGraph_fin_four_lt_top :
    (starGraph (0 : Fin 4)).superGraph finFourPairSetoid < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hadj : ((starGraph (0 : Fin 4)).superGraph finFourPairSetoid).Adj 1 3 := by
    rw [heq]; decide
  rcases hadj with ⟨-, u, v, hu1, hv3, hor⟩
  change (if u = 2 then (1 : Fin 4) else u) = 1 at hu1
  change (if v = 2 then (1 : Fin 4) else v) = 3 at hv3
  have hv_eq : v = 3 := by fin_cases v <;> simp_all
  subst hv_eq
  have hu_cases : u = 1 ∨ u = 2 := by fin_cases u <;> simp_all
  rcases hu_cases with rfl | rfl <;> simp [starGraph_adj] at hor

/-- Simple graph on `Fin 5` with universal center `0` and an induced path `1 - 2 - 3` among
non-universal vertices (with `4` adjacent only to `0`). -/
def finFiveBypassGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j ↦ i = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

/-- The universal vertex set of `finFiveBypassGraph` is `{0}`. -/
theorem universalVerts_finFiveBypassGraph :
    finFiveBypassGraph.universalVerts = {0} := by
  ext u
  rw [mem_universalVerts_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · fin_cases u
    · rfl
    · exfalso; simpa [finFiveBypassGraph] using @h 3 (by decide)
    · exfalso; simpa [finFiveBypassGraph] using @h 4 (by decide)
    · exfalso; simpa [finFiveBypassGraph] using @h 1 (by decide)
    · exfalso; simpa [finFiveBypassGraph] using @h 1 (by decide)
  · rintro rfl _ huv
    simp [finFiveBypassGraph, huv]

/-- Even though `finFiveBypassGraph` has a universal vertex `0`, the non-universal common neighbor
`2` witnesses exact distance preservation `edist = 2` between `1` and `3` in `reducedGraph`. -/
theorem edist_reducedGraph_finFiveBypassGraph_one_three :
    ∃ x y : finFiveBypassGraph.ReducedVerts,
      x.val = 1 ∧ y.val = 3 ∧
      finFiveBypassGraph.reducedGraph.edist x y = 2 ∧
      finFiveBypassGraph.edist x.val y.val = 2 := by
  have h1 : ¬ finFiveBypassGraph.IsUniversal 1 := by
    rw [← mem_universalVerts_iff, universalVerts_finFiveBypassGraph]; decide
  have h2 : ¬ finFiveBypassGraph.IsUniversal 2 := by
    rw [← mem_universalVerts_iff, universalVerts_finFiveBypassGraph]; decide
  have h3 : ¬ finFiveBypassGraph.IsUniversal 3 := by
    rw [← mem_universalVerts_iff, universalVerts_finFiveBypassGraph]; decide
  have hne : (⟨1, h1⟩ : finFiveBypassGraph.ReducedVerts) ≠ ⟨3, h3⟩ :=
    fun h ↦ (show (1 : Fin 5) ≠ 3 by decide) (congrArg Subtype.val h)
  have hnadj : ¬ finFiveBypassGraph.Adj 1 3 := by simp [finFiveBypassGraph]
  have h12 : finFiveBypassGraph.Adj 1 2 := by simp [finFiveBypassGraph]
  have h32 : finFiveBypassGraph.Adj 3 2 := by simp [finFiveBypassGraph]
  obtain ⟨hr, ha⟩ :=
    edist_reducedGraph_eq_two_of_commonNeighbor_not_isUniversal hne hnadj h2 h12 h32
  exact ⟨⟨1, h1⟩, ⟨3, h3⟩, rfl, rfl, hr, ha⟩

end Witnesses

end SimpleGraph
