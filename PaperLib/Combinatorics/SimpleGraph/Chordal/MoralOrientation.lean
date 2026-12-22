module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Probability.GraphicalModel.DSeparation

/-!
# Moral Orientations of Chordal Graphs and Prescribed Clique Roots

This module develops moral (v-structure-free acyclic) orientations of undirected simple graphs and
proves the Dirac–Blair–Peyton–Meek–Maathuis–Kalisch–Bühlmann clique-root orientation theorem
characterizing finite chordal graphs:

1. **Moral orientations (`def:chordal-moral-orientation`)**:
   - `SimpleGraph.IsMoralOrientation G D`: `D` is an acyclic orientation of `G` with zero
     immoralities (`∀ u w v, ¬ D.IsImmorality u w v`), equivalently `D.IsOrientationOf G`,
     `D.IsAcyclic`, and `D.moralGraph = G` (`SimpleGraph.isMoralOrientation_iff_moralGraph_eq`).
   - Clique structure of in-neighborhoods, stability under induced subgraphs
     (`SimpleGraph.IsMoralOrientation.induce`) and graph isomorphisms
     (`SimpleGraph.Iso.isMoralOrientation_iff`), simpliciality of sinks
     (`SimpleGraph.IsMoralOrientation.isSimplicial_of_isSink`), and unconditional chordality on
     arbitrary vertex types (`SimpleGraph.IsMoralOrientation.isChordal`).
2. **Simplicial sink extension (`lem:chordal-simplicial-sink-extension`)**:
   - `SimpleGraph.sinkExtendDigraph G s D'` and
     `SimpleGraph.IsSimplicial.isMoralOrientation_sinkExtendDigraph`: extending a moral orientation
     on `{s}ᶜ` by directing all edges incident to a simplicial vertex `s` into `s` yields a moral
     orientation of `G` in which `s` is a sink with `D.inNeighborSet s = G.neighborSet s`.
3. **Clique-root moral orientation & chordality equivalence
   (`thm:chordal-clique-moral-orientation`)**:
   - `SimpleGraph.IsChordal.exists_isMoralOrientation_of_isClique`: every clique `C` of a finite
     chordal graph `G` can be made ancestral (`∀ x ∈ C, D.inNeighborSet x ⊆ C`) in a moral
     orientation `D` of `G`.
   - `SimpleGraph.IsChordal.exists_isMoralOrientation`,
     `SimpleGraph.isChordal_iff_exists_isMoralOrientation`,
     `SimpleGraph.IsChordal.exists_isMoralOrientation_inNeighborSet_eq`, and
     `SimpleGraph.IsChordal.exists_isMoralOrientation_adj`.
4. **Sharpness and concrete witnesses (`prop:chordal-moral-orientation-sharpness`)**:
   - `SimpleGraph.not_exists_isMoralOrientation_cycleGraph`,
     `SimpleGraph.not_exists_isMoralOrientation_cycleGraph_four`,
     `SimpleGraph.isMoralOrientation_top_fin_three`, and
     `SimpleGraph.exists_isMoralOrientation_and_not_isMoralOrientation_pathGraph_three`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `SimpleGraph.IsMoralOrientation`, `SimpleGraph.isMoralOrientation_iff_moralGraph_eq`,
  `SimpleGraph.IsMoralOrientation.induce`, `SimpleGraph.Iso.isMoralOrientation_iff`,
  `SimpleGraph.IsMoralOrientation.isSimplicial_of_isSink`,
  `SimpleGraph.IsMoralOrientation.isChordal`
- `SimpleGraph.sinkExtendDigraph`,
  `SimpleGraph.IsSimplicial.isMoralOrientation_sinkExtendDigraph`
- `SimpleGraph.IsChordal.exists_isMoralOrientation_of_isClique`,
  `SimpleGraph.IsChordal.exists_isMoralOrientation`,
  `SimpleGraph.isChordal_iff_exists_isMoralOrientation`,
  `SimpleGraph.IsChordal.exists_isMoralOrientation_inNeighborSet_eq`,
  `SimpleGraph.IsChordal.exists_isMoralOrientation_adj`
- `SimpleGraph.not_exists_isMoralOrientation_cycleGraph`,
  `SimpleGraph.not_exists_isMoralOrientation_cycleGraph_four`,
  `SimpleGraph.isMoralOrientation_top_fin_three`,
  `SimpleGraph.exists_isMoralOrientation_and_not_isMoralOrientation_pathGraph_three`

## References

* Christine W. Bang, Vanessa Didelez, *Do we become wiser with time? On causal equivalence with
  tiered background knowledge*, arXiv:2306.01638 (2023) (source licensed under CC BY 4.0).
-/

public section

open Relation

namespace SimpleGraph

section MoralOrientationBasic

variable {V W : Type*}

/-- A digraph `D` is a **moral orientation** (or v-structure-free acyclic orientation) of an
undirected simple graph `G` if `D` is an acyclic orientation of `G` containing no immoralities
(`u → w ← v` with `u ≠ v` non-adjacent). -/
def IsMoralOrientation (G : SimpleGraph V) (D : Digraph V) : Prop :=
  D.IsOrientationOf G ∧ D.IsAcyclic ∧ ∀ u w v : V, ¬ D.IsImmorality u w v

/-- Definitional unfolding of `SimpleGraph.IsMoralOrientation`. -/
lemma isMoralOrientation_def (G : SimpleGraph V) (D : Digraph V) :
    G.IsMoralOrientation D =
      (D.IsOrientationOf G ∧ D.IsAcyclic ∧ ∀ u w v : V, ¬ D.IsImmorality u w v) := by
  with_unfolding_all rfl

/-- Characterization of `SimpleGraph.IsMoralOrientation`. -/
@[simp, grind =] theorem isMoralOrientation_iff {G : SimpleGraph V} {D : Digraph V} :
    G.IsMoralOrientation D ↔
      D.IsOrientationOf G ∧ D.IsAcyclic ∧ ∀ u w v : V, ¬ D.IsImmorality u w v := by
  rw [isMoralOrientation_def]

/-- A moral orientation of `G` is an orientation of `G`. -/
theorem IsMoralOrientation.isOrientationOf {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) : D.IsOrientationOf G := h.1

/-- A moral orientation of `G` is an acyclic digraph. -/
theorem IsMoralOrientation.isAcyclic {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) : D.IsAcyclic := h.2.1

/-- A moral orientation contains no immoralities (unshielded colliders). -/
theorem IsMoralOrientation.not_isImmorality {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) (u w v : V) : ¬ D.IsImmorality u w v := h.2.2 u w v

/-- A moral orientation is an asymmetric (`IsOriented`) digraph. -/
theorem IsMoralOrientation.isOriented {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) : D.IsOriented := h.isOrientationOf.isOriented

/-- A moral orientation is loopless. -/
theorem IsMoralOrientation.isLoopless {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) : D.IsLoopless := h.isOrientationOf.isLoopless

/-- The moral graph of any moral orientation `D` of `G` coincides with `G`. -/
theorem IsMoralOrientation.moralGraph_eq {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) : D.moralGraph = G := by
  rw [← h.isOrientationOf.toSimpleGraphInclusive_eq,
    Digraph.moralGraph_eq_toSimpleGraphInclusive_iff]
  rintro ⟨u, w, v, himm⟩
  exact h.not_isImmorality u w v himm

/-- `D` is a moral orientation of `G` if and only if `D` is an acyclic orientation of `G` whose
moral graph equals `G`. -/
theorem isMoralOrientation_iff_moralGraph_eq {G : SimpleGraph V} {D : Digraph V} :
    G.IsMoralOrientation D ↔ D.IsOrientationOf G ∧ D.IsAcyclic ∧ D.moralGraph = G := by
  rw [isMoralOrientation_iff]
  refine and_congr_right fun hor ↦ and_congr_right fun _ ↦ ?_
  rw [← hor.toSimpleGraphInclusive_eq, Digraph.moralGraph_eq_toSimpleGraphInclusive_iff]
  push Not
  rfl

/-- In any moral orientation `D` of `G`, the in-neighborhood `D.inNeighborSet w` of every vertex
`w` is a clique in `G`. -/
theorem IsMoralOrientation.isClique_inNeighborSet {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) (w : V) : G.IsClique (D.inNeighborSet w) := by
  intro u hu v hv hne
  by_contra hnadj
  exact h.not_isImmorality u w v ⟨hne, hu, hv,
    fun huv ↦ hnadj (h.isOrientationOf.adj_of_adj huv),
    fun hvu ↦ hnadj (h.isOrientationOf.adj_of_adj hvu).symm⟩

/-- In any moral orientation `D` of `G`, the closed parent family `insert w (D.inNeighborSet w)` is
a clique in `G`. -/
theorem IsMoralOrientation.isClique_insert_inNeighborSet {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) (w : V) : G.IsClique (insert w (D.inNeighborSet w)) :=
  h.moralGraph_eq ▸ D.isClique_moralGraph_insert_inNeighborSet w

/-- The unique moral orientation of the empty simple graph `⊥` is the empty digraph `⊥`. -/
theorem isMoralOrientation_bot_iff {D : Digraph V} :
    (⊥ : SimpleGraph V).IsMoralOrientation D ↔ D = ⊥ := by
  rw [isMoralOrientation_iff, Digraph.isOrientationOf_bot_iff]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  exact ⟨rfl, Digraph.isAcyclic_bot, fun _ _ _ himm ↦ himm.2.1⟩

/-- The empty digraph `⊥` is a moral orientation of the empty simple graph `⊥`. -/
theorem isMoralOrientation_bot : (⊥ : SimpleGraph V).IsMoralOrientation (⊥ : Digraph V) :=
  isMoralOrientation_bot_iff.mpr rfl

/-- Pullback of a moral orientation along an induced-subgraph embedding `f : G ↪g H`. -/
private lemma isMoralOrientation_comap_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {D : Digraph W} (h : H.IsMoralOrientation D) :
    G.IsMoralOrientation ⟨fun u v ↦ D.Adj (f u) (f v)⟩ := by
  let D' : Digraph V := ⟨fun u v ↦ D.Adj (f u) (f v)⟩
  have hor : D'.IsOrientationOf G := by
    refine ⟨fun u v huv hvu ↦ h.isOriented huv hvu, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
    rw [← f.map_adj_iff]
    have hiff : H.Adj (f u) (f v) ↔
        f u ≠ f v ∧ (D.Adj (f u) (f v) ∨ D.Adj (f v) (f u)) := by
      simpa [Digraph.toSimpleGraphInclusive, fromRel_adj] using
        congrArg (fun K ↦ K.Adj (f u) (f v)) h.isOrientationOf.toSimpleGraphInclusive_eq.symm
    rw [hiff]
    exact ⟨fun ⟨hne, hadj⟩ ↦ ⟨f.injective.ne hne, hadj⟩,
      fun ⟨hne, hadj⟩ ↦ ⟨fun heq ↦ hne (congrArg f heq), hadj⟩⟩
  have hacyc : D'.IsAcyclic :=
    Digraph.Hom.isAcyclic_of_codomain ⟨f, fun hadj ↦ hadj⟩ h.isAcyclic
  refine ⟨hor, hacyc, fun u w v ⟨hne, huw, hvw, hnuv, hnvu⟩ ↦ ?_⟩
  exact h.not_isImmorality (f u) (f w) (f v) ⟨f.injective.ne hne, huw, hvw, hnuv, hnvu⟩

/-- Restricting a moral orientation `D` of `G` to any vertex subset `S : Set V` yields a moral
orientation `D.induce S` of the induced subgraph `G.induce S`. -/
theorem IsMoralOrientation.induce {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) (S : Set V) :
    (G.induce S).IsMoralOrientation (D.induce S) := by
  have hsub := isMoralOrientation_comap_embedding (Embedding.induce S) h
  have hind : D.induce S = ⟨fun u v : S ↦ D.Adj u.val v.val⟩ := by
    ext u v; exact Digraph.induce_adj
  rw [hind]
  exact hsub

private lemma isMoralOrientation_mapEquiv {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {D : Digraph V} (h : G.IsMoralOrientation D) :
    H.IsMoralOrientation (D.mapEquiv e.toEquiv) := by
  have heq : D.mapEquiv e.toEquiv = ⟨fun x y ↦ D.Adj (e.symm x) (e.symm y)⟩ := by
    ext x y; exact Digraph.mapEquiv_adj D e.toEquiv x y
  rw [heq]
  exact isMoralOrientation_comap_embedding e.symm.toEmbedding h

/-- Pushing a digraph forward along a graph isomorphism `e : G ≃g H` preserves and reflects
`SimpleGraph.IsMoralOrientation`. -/
theorem Iso.isMoralOrientation_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {D : Digraph V} :
    H.IsMoralOrientation (D.mapEquiv e.toEquiv) ↔ G.IsMoralOrientation D := by
  refine ⟨fun h ↦ ?_, isMoralOrientation_mapEquiv e⟩
  have h' := isMoralOrientation_mapEquiv e.symm h
  rwa [← Digraph.mapEquiv_trans, show e.toEquiv.trans e.symm.toEquiv = Equiv.refl V from
    Equiv.self_trans_symm e.toEquiv, Digraph.mapEquiv_refl] at h'

/-- Graph isomorphisms preserve and reflect the existence of a moral orientation. -/
theorem Iso.exists_isMoralOrientation_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (∃ D : Digraph V, G.IsMoralOrientation D) ↔ ∃ E : Digraph W, H.IsMoralOrientation E :=
  ⟨fun ⟨D, hD⟩ ↦ ⟨D.mapEquiv e.toEquiv, (e.isMoralOrientation_iff).mpr hD⟩,
    fun ⟨E, hE⟩ ↦ ⟨E.mapEquiv e.symm.toEquiv, (e.symm.isMoralOrientation_iff).mpr hE⟩⟩

/-- At any sink `s` of a moral orientation `D` of `G`, the directed in-neighborhood of `s` equals
the full undirected neighborhood `G.neighborSet s`. -/
theorem IsMoralOrientation.inNeighborSet_eq_neighborSet_of_isSink {G : SimpleGraph V}
    {D : Digraph V} (h : G.IsMoralOrientation D) {s : V} (hs : D.IsSink s) :
    D.inNeighborSet s = G.neighborSet s := by
  ext u
  simp only [Digraph.mem_inNeighborSet_iff, mem_neighborSet]
  refine ⟨fun hus ↦ (h.isOrientationOf.adj_of_adj hus).symm, fun hsu ↦ ?_⟩
  rcases h.isOrientationOf.adj_or_adj_of_adj hsu with hsu' | hus'
  · exact (hs.not_adj u hsu').elim
  · exact hus'

/-- Every sink `s` of a moral orientation `D` of `G` is a simplicial vertex of `G`. -/
theorem IsMoralOrientation.isSimplicial_of_isSink {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) {s : V} (hs : D.IsSink s) : G.IsSimplicial s := by
  rw [isSimplicial_iff, ← h.inNeighborSet_eq_neighborSet_of_isSink hs]
  exact h.isClique_inNeighborSet s

/-- Every simple graph (on an arbitrary, possibly infinite vertex type) admitting a moral
orientation is chordal. -/
theorem IsMoralOrientation.isChordal {G : SimpleGraph V} {D : Digraph V}
    (h : G.IsMoralOrientation D) : G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  have hcm : (cycleGraph m).IsMoralOrientation ⟨fun i j ↦ D.Adj (f i) (f j)⟩ :=
    isMoralOrientation_comap_embedding f h
  have hchord : (cycleGraph m).IsChordal := by
    refine ((cycleGraph m).tfae_isChordal.out 3 1).mp fun S hSne ↦ ?_
    have : Nonempty S := hSne.to_subtype
    obtain ⟨s, hs⟩ := (hcm.induce S).isAcyclic.exists_isSink
    exact ⟨s, (hcm.induce S).isSimplicial_of_isSink hs⟩
  exact ((cycleGraph m).isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hchord m hm).false
    Embedding.refl

end MoralOrientationBasic

section SimplicialSinkExtension

variable {V : Type*}

/-- Given a vertex `s : V` of `G : SimpleGraph V` and a digraph `D'` on `{s}ᶜ`, the **sink
extension** `G.sinkExtendDigraph s D'` is the digraph on `V` retaining the arcs of `D'` on `{s}ᶜ`
and directing every edge of `G` incident to `s` into `s` (`u → s`), making `s` a sink. -/
def sinkExtendDigraph (G : SimpleGraph V) (s : V) (D' : Digraph ({s}ᶜ : Set V)) : Digraph V where
  Adj u v := (v = s ∧ G.Adj u s) ∨ ∃ (hu : u ≠ s) (hv : v ≠ s), D'.Adj ⟨u, hu⟩ ⟨v, hv⟩

/-- Definitional unfolding of `SimpleGraph.sinkExtendDigraph`. -/
lemma sinkExtendDigraph_def (G : SimpleGraph V) (s : V) (D' : Digraph ({s}ᶜ : Set V)) :
    G.sinkExtendDigraph s D' =
      ⟨fun u v ↦ (v = s ∧ G.Adj u s) ∨
        ∃ (hu : u ≠ s) (hv : v ≠ s), D'.Adj ⟨u, hu⟩ ⟨v, hv⟩⟩ := by
  with_unfolding_all rfl

/-- Adjacency characterization for `SimpleGraph.sinkExtendDigraph`. -/
@[simp, grind =] theorem sinkExtendDigraph_adj (G : SimpleGraph V) (s : V)
    (D' : Digraph ({s}ᶜ : Set V)) (u v : V) :
    (G.sinkExtendDigraph s D').Adj u v ↔
      (v = s ∧ G.Adj u s) ∨ ∃ (hu : u ≠ s) (hv : v ≠ s), D'.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [sinkExtendDigraph_def]

/-- Arcs into `s` in `G.sinkExtendDigraph s D'` correspond to undirected edges incident to `s`. -/
theorem sinkExtendDigraph_adj_sink (G : SimpleGraph V) (s : V)
    (D' : Digraph ({s}ᶜ : Set V)) (u : V) :
    (G.sinkExtendDigraph s D').Adj u s ↔ G.Adj u s := by
  simp [sinkExtendDigraph_adj]

/-- On `{s}ᶜ`, adjacency in `G.sinkExtendDigraph s D'` agrees with `D'`. -/
theorem sinkExtendDigraph_adj_of_ne (G : SimpleGraph V) (s : V) (D' : Digraph ({s}ᶜ : Set V))
    {u v : V} (hu : u ≠ s) (hv : v ≠ s) :
    (G.sinkExtendDigraph s D').Adj u v ↔ D'.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp [sinkExtendDigraph_adj, hu, hv]

/-- The vertex `s` is a sink in `G.sinkExtendDigraph s D'`. -/
theorem isSink_sinkExtendDigraph (G : SimpleGraph V) (s : V) (D' : Digraph ({s}ᶜ : Set V)) :
    (G.sinkExtendDigraph s D').IsSink s := by
  rw [Digraph.isSink_iff]
  rintro w (⟨rfl, hss⟩ | ⟨hs, _, _⟩)
  · exact G.loopless.irrefl w hss
  · exact hs rfl

/-- The in-neighborhood of `s` in `G.sinkExtendDigraph s D'` equals `G.neighborSet s`. -/
@[simp] theorem inNeighborSet_sinkExtendDigraph_self (G : SimpleGraph V) (s : V)
    (D' : Digraph ({s}ᶜ : Set V)) :
    (G.sinkExtendDigraph s D').inNeighborSet s = G.neighborSet s := by
  ext u
  simp [adj_comm]

/-- For every `v ≠ s`, the in-neighborhood of `v` in `G.sinkExtendDigraph s D'` is the image under
`Subtype.val` of its in-neighborhood in `D'`. -/
theorem inNeighborSet_sinkExtendDigraph_of_ne (G : SimpleGraph V) (s : V)
    (D' : Digraph ({s}ᶜ : Set V)) {v : V} (hv : v ≠ s) :
    (G.sinkExtendDigraph s D').inNeighborSet v =
      Subtype.val '' D'.inNeighborSet ⟨v, hv⟩ := by
  ext u
  simp only [Digraph.mem_inNeighborSet_iff, sinkExtendDigraph_adj, hv, false_and, false_or,
    Set.mem_image, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hu, _, hadj⟩ ↦ ⟨u, hu, hadj, rfl⟩, fun ⟨w, hw, hadj, hwu⟩ ↦ hwu ▸ ⟨hw, hv, hadj⟩⟩

/-- Inducing `G.sinkExtendDigraph s D'` on `{s}ᶜ` recovers `D'`. -/
@[simp] theorem induce_compl_sinkExtendDigraph (G : SimpleGraph V) (s : V)
    (D' : Digraph ({s}ᶜ : Set V)) :
    (G.sinkExtendDigraph s D').induce ({s}ᶜ : Set V) = D' := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [Digraph.induce_adj]
  exact G.sinkExtendDigraph_adj_of_ne s D' hu hv

private lemma transGen_sinkExtendDigraph {G : SimpleGraph V} {s : V}
    {D' : Digraph ({s}ᶜ : Set V)} {a b : V} (ht : TransGen (G.sinkExtendDigraph s D').Adj a b) :
    a ≠ s ∧ ∀ (ha : a ≠ s) (hb : b ≠ s), TransGen D'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction ht with
  | @single b hab =>
    have ha : a ≠ s := by
      intro heq
      rw [heq] at hab
      exact (G.isSink_sinkExtendDigraph s D').not_adj b hab
    exact ⟨ha, fun ha' hb' ↦ .single ((G.sinkExtendDigraph_adj_of_ne s D' ha' hb').mp hab)⟩
  | @tail x b _ hxb ih =>
    have hx : x ≠ s := by
      intro heq
      rw [heq] at hxb
      exact (G.isSink_sinkExtendDigraph s D').not_adj b hxb
    exact ⟨ih.1, fun ha' hb' ↦
      (ih.2 ha' hx).tail ((G.sinkExtendDigraph_adj_of_ne s D' hx hb').mp hxb)⟩

/-- **Simplicial sink extension lemma**: if `s` is a simplicial vertex of `G` and `D'` is a moral
orientation of `G.induce ({s}ᶜ : Set V)`, then `G.sinkExtendDigraph s D'` is a moral orientation of
`G`. -/
theorem IsSimplicial.isMoralOrientation_sinkExtendDigraph {G : SimpleGraph V} {s : V}
    (hs : G.IsSimplicial s) {D' : Digraph ({s}ᶜ : Set V)}
    (hD' : (G.induce ({s}ᶜ : Set V)).IsMoralOrientation D') :
    G.IsMoralOrientation (G.sinkExtendDigraph s D') := by
  let D := G.sinkExtendDigraph s D'
  have hsink : D.IsSink s := G.isSink_sinkExtendDigraph s D'
  have hor : D.IsOrientationOf G := by
    refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
    · by_cases hu : u = s
      · exact hsink.not_adj v (hu ▸ huv)
      · by_cases hv : v = s
        · exact hsink.not_adj u (hv ▸ hvu)
        · exact hD'.isOriented ((G.sinkExtendDigraph_adj_of_ne s D' hu hv).mp huv)
            ((G.sinkExtendDigraph_adj_of_ne s D' hv hu).mp hvu)
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
      refine ⟨fun ⟨_, hadj⟩ ↦ ?_, fun huv ↦ ⟨huv.ne, ?_⟩⟩
      · have step : ∀ {x y : V}, D.Adj x y → G.Adj x y := by
          intro x y hxy
          rw [show D.Adj x y ↔ (y = s ∧ G.Adj x s) ∨
            ∃ (hx : x ≠ s) (hy : y ≠ s), D'.Adj ⟨x, hx⟩ ⟨y, hy⟩ from
              G.sinkExtendDigraph_adj s D' x y] at hxy
          rcases hxy with ⟨rfl, hxs⟩ | ⟨hx, hy, hxy'⟩
          · exact hxs
          · exact hD'.isOrientationOf.adj_of_adj hxy'
        exact hadj.elim step fun hvu ↦ (step hvu).symm
      · by_cases hv : v = s
        · exact .inl (by simp [D, hv, hv ▸ huv])
        · by_cases hu : u = s
          · exact .inr (by simp [D, hu, hu ▸ huv.symm])
          · rcases hD'.isOrientationOf.adj_or_adj_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv with
              h₁ | h₂
            · exact .inl ((G.sinkExtendDigraph_adj_of_ne s D' hu hv).mpr h₁)
            · exact .inr ((G.sinkExtendDigraph_adj_of_ne s D' hv hu).mpr h₂)
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hvv
    obtain ⟨hv, htr⟩ := transGen_sinkExtendDigraph hvv
    exact hD'.isAcyclic.not_transGen_self ⟨v, hv⟩ (htr hv hv)
  refine ⟨hor, hacyc, fun u w v ⟨hne, huw, hvw, hnuv, hnvu⟩ ↦ ?_⟩
  by_cases hw : w = s
  · have huw' : D.Adj u s := hw ▸ huw
    have hvw' : D.Adj v s := hw ▸ hvw
    have hus : G.Adj s u := ((G.sinkExtendDigraph_adj_sink s D' u).mp huw').symm
    have hvs : G.Adj s v := ((G.sinkExtendDigraph_adj_sink s D' v).mp hvw').symm
    have hus' : u ∈ G.neighborSet s := hus
    have hvs' : v ∈ G.neighborSet s := hvs
    have huv : G.Adj u v := hs hus' hvs' hne
    exact (hor.adj_or_adj_of_adj huv).elim hnuv hnvu
  · have hu : u ≠ s := by
      intro heq
      subst heq
      exact hsink.not_adj w huw
    have hv : v ≠ s := by
      intro heq
      subst heq
      exact hsink.not_adj w hvw
    exact hD'.not_isImmorality ⟨u, hu⟩ ⟨w, hw⟩ ⟨v, hv⟩
      ⟨Subtype.coe_ne_coe.mp hne,
        (G.sinkExtendDigraph_adj_of_ne s D' hu hw).mp huw,
        (G.sinkExtendDigraph_adj_of_ne s D' hv hw).mp hvw,
        fun h₁ ↦ hnuv ((G.sinkExtendDigraph_adj_of_ne s D' hu hv).mpr h₁),
        fun h₂ ↦ hnvu ((G.sinkExtendDigraph_adj_of_ne s D' hv hu).mpr h₂)⟩

end SimplicialSinkExtension

section CliqueRootMoralOrientation

variable {V : Type*}

/-- Base case `G = ⊤`: a 3-tier well-ordering places `S` before `C \ S` before `Cᶜ`, producing a
moral orientation of `⊤` where `S` and `C` are ancestral and every vertex in `C \ S` receives an
incoming arc from every vertex in `S`. -/
private lemma exists_isMoralOrientation_top_nested (S C : Set V) (hSC : S ⊆ C) :
    ∃ D : Digraph V, (⊤ : SimpleGraph V).IsMoralOrientation D ∧
      (∀ x ∈ S, D.inNeighborSet x ⊆ S) ∧
      (∀ x ∈ C, D.inNeighborSet x ⊆ C) ∧
      (∀ x ∈ C \ S, S ⊆ D.inNeighborSet x) := by
  classical
  let tier : V → ℕ := fun v ↦ if v ∈ S then 0 else if v ∈ C then 1 else 2
  let ltRel : V → V → Prop := fun u v ↦ tier u < tier v ∨ (tier u = tier v ∧ WellOrderingRel u v)
  have hlt_asymm : ∀ {u v : V}, ltRel u v → ¬ ltRel v u := by
    rintro u v (h₁ | ⟨heq, h₁⟩) (h₂ | ⟨_, h₂⟩)
    · omega
    · omega
    · omega
    · exact asymm h₁ h₂
  have hlt_trans : ∀ {u v w : V}, ltRel u v → ltRel v w → ltRel u w := by
    rintro u v w (h₁ | ⟨heq₁, h₁⟩) (h₂ | ⟨heq₂, h₂⟩)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨heq₁.trans heq₂, _root_.trans h₁ h₂⟩
  have hlt_total : ∀ {u v : V}, u ≠ v → ltRel u v ∨ ltRel v u := by
    intro u v hne
    rcases lt_trichotomy (tier u) (tier v) with hlt | heq | hgt
    · exact .inl (.inl hlt)
    · rcases trichotomous_of WellOrderingRel u v with hw | rfl | hw
      · exact .inl (.inr ⟨heq, hw⟩)
      · exact (hne rfl).elim
      · exact .inr (.inr ⟨heq.symm, hw⟩)
    · exact .inr (.inl hgt)
  let D : Digraph V := ⟨fun u v ↦ u ≠ v ∧ ltRel u v⟩
  have hor : D.IsOrientationOf (⊤ : SimpleGraph V) := by
    refine ⟨fun u v huv hvu ↦ hlt_asymm huv.2 hvu.2, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, top_adj]
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, (hlt_total hne).imp (⟨hne, ·⟩) (⟨hne.symm, ·⟩)⟩⟩
  have htr : ∀ {u v : V}, TransGen D.Adj u v → ltRel u v := by
    intro u v h
    induction h with
    | single hadj => exact hadj.2
    | tail _ hadj ih => exact hlt_trans ih hadj.2
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    exact fun v hvv ↦ hlt_asymm (htr hvv) (htr hvv)
  have hmo : (⊤ : SimpleGraph V).IsMoralOrientation D := by
    refine ⟨hor, hacyc, fun u w v ⟨hne, _, _, hnuv, hnvu⟩ ↦ ?_⟩
    exact (hor.adj_or_adj_of_adj hne).elim hnuv hnvu
  have htier_le : ∀ {u x : V}, D.Adj u x → tier u ≤ tier x := by
    rintro u x ⟨_, hlt | ⟨heq, _⟩⟩ <;> omega
  refine ⟨D, hmo, ?_, ?_, ?_⟩
  · intro x hx u hux
    have hx0 : tier x = 0 := ite_eq_left_iff.mpr fun h ↦ (h hx).elim
    have hu0 : tier u ≤ 0 := hx0 ▸ htier_le hux
    by_contra huS
    have : tier u = if u ∈ C then 1 else 2 := ite_eq_right_iff.mpr fun h ↦ (huS h).elim
    split_ifs at this <;> omega
  · intro x hx u hux
    have hx1 : tier x ≤ 1 := by
      dsimp [tier]; split_ifs with hxs
      · omega
      · omega
    have hu1 : tier u ≤ 1 := le_trans (htier_le hux) hx1
    by_contra huC
    have huS : u ∉ S := fun huS ↦ huC (hSC huS)
    have : tier u = 2 := by simp [tier, huS, huC]
    omega
  · rintro x ⟨hxC, hxS⟩ u huS
    have hne : u ≠ x := fun h ↦ hxS (h ▸ huS)
    have hu0 : tier u = 0 := ite_eq_left_iff.mpr fun h ↦ (h huS).elim
    have hx1 : tier x = 1 := by simp [tier, hxS, hxC]
    exact ⟨hne, .inl (by omega)⟩

/-- Strong induction on `Nat.card V` establishing simultaneous ancestrality for any nested pair
`S ⊆ C` inside a clique `C` of a finite chordal graph `G`. -/
private lemma exists_isMoralOrientation_nested_aux :
    ∀ (n : ℕ) {U : Type*} [Finite U] (_ : Nat.card U = n) {G : SimpleGraph U} (_ : G.IsChordal)
      {S C : Set U} (_ : S ⊆ C) (_ : G.IsClique C),
      ∃ D : Digraph U, G.IsMoralOrientation D ∧
        (∀ x ∈ S, D.inNeighborSet x ⊆ S) ∧
        (∀ x ∈ C, D.inNeighborSet x ⊆ C) ∧
        (∀ x ∈ C \ S, S ⊆ D.inNeighborSet x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U _ hn G hG S C hSC hC
    classical
    by_cases htop : G = ⊤
    · subst htop
      exact exists_isMoralOrientation_top_nested S C hSC
    · obtain ⟨s₁, s₂, hne12, hnadj12, hs₁, hs₂⟩ :=
        hG.exists_two_not_adj_isSimplicial_of_ne_top htop
      have hex : ∃ s : U, G.IsSimplicial s ∧ s ∉ C := by
        by_cases h1 : s₁ ∈ C
        · exact ⟨s₂, hs₂, fun h2 ↦ hnadj12 (hC h1 h2 hne12)⟩
        · exact ⟨s₁, hs₁, h1⟩
      obtain ⟨s, hs, hsC⟩ := hex
      let _ : Fintype U := Fintype.ofFinite U
      have hcard_lt : Nat.card ({s}ᶜ : Set U) < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ({s}ᶜ : Set U) → U)
          Subtype.val_injective (b := s) (by simp)
      let S' : Set ({s}ᶜ : Set U) := Subtype.val ⁻¹' S
      let C' : Set ({s}ᶜ : Set U) := Subtype.val ⁻¹' C
      have hSC' : S' ⊆ C' := fun x hx ↦ hSC hx
      have hC' : (G.induce ({s}ᶜ : Set U)).IsClique C' :=
        fun x hx y hy hne ↦ hC hx hy (Subtype.coe_ne_coe.mpr hne)
      obtain ⟨D', hmo', hS', hC_in', hdiff'⟩ :=
        ih (Nat.card ({s}ᶜ : Set U)) hcard_lt rfl (hG.induce _) hSC' hC'
      refine ⟨G.sinkExtendDigraph s D', hs.isMoralOrientation_sinkExtendDigraph hmo',
        ?_, ?_, ?_⟩
      · intro x hxS
        have hxs : x ≠ s := fun h ↦ hsC (hSC (h ▸ hxS))
        rw [G.inNeighborSet_sinkExtendDigraph_of_ne s D' hxs]
        rintro _ ⟨y, hy, rfl⟩
        exact hS' ⟨x, hxs⟩ hxS hy
      · intro x hxC
        have hxs : x ≠ s := fun h ↦ hsC (h ▸ hxC)
        rw [G.inNeighborSet_sinkExtendDigraph_of_ne s D' hxs]
        rintro _ ⟨y, hy, rfl⟩
        exact hC_in' ⟨x, hxs⟩ hxC hy
      · rintro x ⟨hxC, hxS⟩ u huS
        have hxs : x ≠ s := fun h ↦ hsC (h ▸ hxC)
        have hus : u ≠ s := fun h ↦ hsC (hSC (h ▸ huS))
        rw [G.inNeighborSet_sinkExtendDigraph_of_ne s D' hxs]
        exact ⟨⟨u, hus⟩, hdiff' ⟨x, hxs⟩ ⟨hxC, hxS⟩ huS, rfl⟩

/-- **Clique-root moral orientation theorem**: for every finite chordal graph `G` and every clique
`C` of `G`, there exists a moral orientation `D` of `G` in which `C` has no incoming arcs from
outside `C` (`∀ x ∈ C, D.inNeighborSet x ⊆ C`). -/
theorem IsChordal.exists_isMoralOrientation_of_isClique [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {C : Set V} (hC : G.IsClique C) :
    ∃ D : Digraph V, G.IsMoralOrientation D ∧ ∀ x ∈ C, D.inNeighborSet x ⊆ C := by
  obtain ⟨D, hD, _, hC_in, _⟩ :=
    exists_isMoralOrientation_nested_aux (Nat.card V) rfl hG (Set.empty_subset C) hC
  exact ⟨D, hD, hC_in⟩

/-- Every finite chordal graph admits a moral (v-structure-free acyclic) orientation. -/
theorem IsChordal.exists_isMoralOrientation [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    ∃ D : Digraph V, G.IsMoralOrientation D := by
  obtain ⟨D, hD, _⟩ := hG.exists_isMoralOrientation_of_isClique isClique_empty
  exact ⟨D, hD⟩

/-- Characterization of finite chordal graphs via moral orientations: a simple graph on a finite
vertex type is chordal if and only if it admits a moral orientation. -/
theorem isChordal_iff_exists_isMoralOrientation [Finite V] {G : SimpleGraph V} :
    G.IsChordal ↔ ∃ D : Digraph V, G.IsMoralOrientation D :=
  ⟨fun hG ↦ hG.exists_isMoralOrientation, fun ⟨_, hD⟩ ↦ hD.isChordal⟩

/-- **Prescribed parent-set realization**: for every vertex `x` of a finite chordal graph `G` and
every clique `S ⊆ G.neighborSet x`, there exists a moral orientation `D` of `G` in which the exact
parent set of `x` is `S` (`D.inNeighborSet x = S`) and `S` has no incoming arcs from outside `S`. -/
theorem IsChordal.exists_isMoralOrientation_inNeighborSet_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (x : V) {S : Set V} (hS_sub : S ⊆ G.neighborSet x)
    (hS_clique : G.IsClique S) :
    ∃ D : Digraph V, G.IsMoralOrientation D ∧ D.inNeighborSet x = S := by
  have hxS : x ∉ S := fun hx ↦ G.loopless.irrefl x (hS_sub hx)
  have hC : G.IsClique (insert x S) :=
    isClique_insert.mpr ⟨hS_clique, fun y hy _ ↦ hS_sub hy⟩
  obtain ⟨D, hD, _, hC_in, hdiff⟩ :=
    exists_isMoralOrientation_nested_aux (Nat.card V) rfl hG (Set.subset_insert x S) hC
  refine ⟨D, hD, Set.Subset.antisymm (fun u hux ↦ ?_) (hdiff x ⟨Set.mem_insert x S, hxS⟩)⟩
  rcases hC_in x (Set.mem_insert x S) hux with rfl | huS
  · exact (hD.isLoopless.not_adj_self u hux).elim
  · exact huS

/-- Every undirected edge `G.Adj u v` of a finite chordal graph `G` can be oriented in the
direction `u → v` within a moral orientation `D` of `G`. -/
theorem IsChordal.exists_isMoralOrientation_adj [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {u v : V} (huv : G.Adj u v) :
    ∃ D : Digraph V, G.IsMoralOrientation D ∧ D.Adj u v := by
  obtain ⟨D, hD, hin⟩ := hG.exists_isMoralOrientation_inNeighborSet_eq v
    (Set.singleton_subset_iff.mpr huv.symm) (isClique_singleton u)
  exact ⟨D, hD, Digraph.mem_inNeighborSet_iff.mp (hin ▸ Set.mem_singleton u)⟩

end CliqueRootMoralOrientation

section SharpnessAndWitnesses

/-- No cycle graph `cycleGraph m` of length `m ≥ 4` admits a moral orientation. -/
theorem not_exists_isMoralOrientation_cycleGraph {m : ℕ} (hm : 4 ≤ m) :
    ¬ ∃ D : Digraph (Fin m), (cycleGraph m).IsMoralOrientation D := by
  rintro ⟨D, hD⟩
  exact ((cycleGraph m).isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp
    hD.isChordal m hm).false Embedding.refl

/-- Sharpness of chordality: the 4-cycle `cycleGraph 4` admits no moral orientation. -/
theorem not_exists_isMoralOrientation_cycleGraph_four :
    ¬ ∃ D : Digraph (Fin 4), (cycleGraph 4).IsMoralOrientation D :=
  not_exists_isMoralOrientation_cycleGraph (by omega)

/-- Concrete positive witness on the triangle `⊤ : SimpleGraph (Fin 3)`: the strict linear order
tournament `u < v` is a moral orientation with `inNeighborSet 2 = {0, 1}`. -/
theorem isMoralOrientation_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsMoralOrientation ⟨fun u v ↦ u < v⟩ ∧
      (⟨fun u v ↦ u < v⟩ : Digraph (Fin 3)).inNeighborSet 2 = {0, 1} := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u < v⟩
  have hor : D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) := by
    refine ⟨fun u v huv hvu ↦ lt_asymm huv hvu, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, top_adj]
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, lt_or_gt_of_ne hne⟩⟩
  have htr : ∀ {u v : Fin 3}, TransGen D.Adj u v → u < v := by
    intro u v h
    induction h with
    | single hadj => exact hadj
    | tail _ hadj ih => exact lt_trans ih hadj
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    exact fun v hvv ↦ lt_irrefl v (htr hvv)
  refine ⟨⟨hor, hacyc, fun u w v ⟨hne, _, _, hnuv, hnvu⟩ ↦ (lt_or_gt_of_ne hne).elim hnuv hnvu⟩,
    ?_⟩
  ext u
  fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]

/-- Concrete separating witnesses on the 3-vertex path `pathGraph 3`: the directed chain
`0 → 1 → 2` is a moral orientation of `pathGraph 3`, whereas the inward collider `0 → 1 ← 2` is an
acyclic orientation of `pathGraph 3` that is not a moral orientation. -/
theorem exists_isMoralOrientation_and_not_isMoralOrientation_pathGraph_three :
    (pathGraph 3).IsMoralOrientation ⟨fun u v : Fin 3 ↦ u.val + 1 = v.val⟩ ∧
      ∃ E : Digraph (Fin 3), E.IsOrientationOf (pathGraph 3) ∧ E.IsAcyclic ∧
        ¬ (pathGraph 3).IsMoralOrientation E := by
  let D : Digraph (Fin 3) := ⟨fun u v : Fin 3 ↦ u.val + 1 = v.val⟩
  have horD : D.IsOrientationOf (pathGraph 3) := by
    refine ⟨fun u v huv hvu ↦ by dsimp [D] at huv hvu; omega, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, pathGraph_adj, D]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have htrD : ∀ {u v : Fin 3}, TransGen D.Adj u v → u.val < v.val := by
    intro u v h
    induction h with
    | single hadj => dsimp [D] at hadj; omega
    | tail _ hadj ih => dsimp [D] at hadj; omega
  have hacycD : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    exact fun v hvv ↦ Nat.lt_irrefl v.val (htrD hvv)
  have hmoD : (pathGraph 3).IsMoralOrientation D := by
    refine ⟨horD, hacycD, fun u w v ⟨hne, huw, hvw, _, _⟩ ↦ ?_⟩
    dsimp [D] at huw hvw
    exact hne (Fin.ext (by omega))
  let E : Digraph (Fin 3) := ⟨fun u v : Fin 3 ↦ (u = 0 ∨ u = 2) ∧ v = 1⟩
  have horE : E.IsOrientationOf (pathGraph 3) := by
    refine ⟨fun u v huv hvu ↦ by rcases huv with ⟨_, rfl⟩; rcases hvu with ⟨h, _⟩; revert h; decide,
      ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, pathGraph_adj, E]
    fin_cases u <;> fin_cases v <;> decide
  have htrE : ∀ {u v : Fin 3}, TransGen E.Adj u v → (u = 0 ∨ u = 2) ∧ v = 1 := by
    intro u v h
    induction h with
    | single hadj => exact hadj
    | tail _ hadj ih =>
      rcases ih with ⟨_, rfl⟩
      rcases hadj with ⟨h1, _⟩
      exfalso
      rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)
  have hacycE : E.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hvv
    rcases htrE hvv with ⟨h, rfl⟩
    rcases h with h | h <;> exact absurd h (by decide)
  have hnotE : ¬ (pathGraph 3).IsMoralOrientation E := by
    intro hE
    exact hE.not_isImmorality 0 1 2 ⟨by decide, ⟨.inl rfl, rfl⟩, ⟨.inr rfl, rfl⟩,
      by decide, by decide⟩
  exact ⟨hmoD, E, horE, hacycE, hnotE⟩

end SharpnessAndWitnesses

end SimpleGraph
