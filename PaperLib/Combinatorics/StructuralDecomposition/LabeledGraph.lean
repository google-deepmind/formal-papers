module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Vertex-Labeled Simple Graphs, Algebraic Operations, and Modular Plugging

This module develops vertex-labeled simple graphs `SimpleGraph.LabeledGraph V L` on arbitrary
vertex and label types, together with label-preserving isomorphisms, induced embeddings, induced
subgraphs, disjoint union (`par`), complete join (`tens`), complementation-involution duality
(`dual`), context plugging (`plug`), and modular composition (`compose`). It also provides an
algebraic isomorphism library for these operations and proves the modular plugging reconstruction
theorem identifying any labeled graph with a module `M` as the plugging of its induced subgraph
on `M` into the induced context on `Mᶜ`.

## Main declarations

* `SimpleGraph.LabeledGraph`, `SimpleGraph.LabeledGraph.IsSubgraph`,
  `SimpleGraph.LabeledGraph.induce`
* `SimpleGraph.LabeledGraph.Iso` (scoped notation `≃ₗg`),
  `SimpleGraph.LabeledGraph.Embedding` (scoped notation `↪ₗg`),
  `SimpleGraph.LabeledGraph.IsInducedSubgraph`
* `SimpleGraph.LabeledGraph.empty`, `SimpleGraph.LabeledGraph.single`,
  `SimpleGraph.LabeledGraph.par`, `SimpleGraph.LabeledGraph.tens`,
  `SimpleGraph.LabeledGraph.dual`, `SimpleGraph.LabeledGraph.plug`,
  `SimpleGraph.LabeledGraph.compose`
* `SimpleGraph.LabeledGraph.dual_dual`, `SimpleGraph.LabeledGraph.dual_par`,
  `SimpleGraph.LabeledGraph.dual_tens`, `SimpleGraph.LabeledGraph.dual_plug`,
  `SimpleGraph.LabeledGraph.dual_compose`
* `SimpleGraph.LabeledGraph.Iso.parCongr`, `SimpleGraph.LabeledGraph.Iso.parComm`,
  `SimpleGraph.LabeledGraph.Iso.parAssoc`, `SimpleGraph.LabeledGraph.Iso.parEmpty`,
  `SimpleGraph.LabeledGraph.Iso.emptyPar`, `SimpleGraph.LabeledGraph.Iso.tensCongr`,
  `SimpleGraph.LabeledGraph.Iso.tensComm`, `SimpleGraph.LabeledGraph.Iso.tensAssoc`,
  `SimpleGraph.LabeledGraph.Iso.tensEmpty`, `SimpleGraph.LabeledGraph.Iso.emptyTens`,
  `SimpleGraph.LabeledGraph.Iso.dual`, `SimpleGraph.LabeledGraph.Iso.plugCongr`,
  `SimpleGraph.LabeledGraph.Iso.plugEmpty`, `SimpleGraph.LabeledGraph.Iso.composeCongr`,
  `SimpleGraph.LabeledGraph.Iso.induceCongr`
* `SimpleGraph.LabeledGraph.isModule_plug_range_inr`,
  `SimpleGraph.LabeledGraph.plugIsoOfModule`,
  `SimpleGraph.LabeledGraph.isModule_compose_fiber`

## Source correspondence

* `def:lg_labeled_graph_morphisms`: `SimpleGraph.LabeledGraph`,
  `SimpleGraph.LabeledGraph.IsSubgraph`, `SimpleGraph.LabeledGraph.induce`,
  `SimpleGraph.LabeledGraph.Iso`, `SimpleGraph.LabeledGraph.Embedding`,
  `SimpleGraph.LabeledGraph.IsInducedSubgraph`
* `def:lg_operations`: `SimpleGraph.LabeledGraph.empty`, `SimpleGraph.LabeledGraph.single`,
  `SimpleGraph.LabeledGraph.par`, `SimpleGraph.LabeledGraph.tens`,
  `SimpleGraph.LabeledGraph.dual`, `SimpleGraph.LabeledGraph.plug`,
  `SimpleGraph.LabeledGraph.compose`
* `prop:lg_duality_identities`: `SimpleGraph.LabeledGraph.dual_dual`,
  `SimpleGraph.LabeledGraph.dual_par`, `SimpleGraph.LabeledGraph.dual_tens`,
  `SimpleGraph.LabeledGraph.dual_induce`, `SimpleGraph.LabeledGraph.plug_empty_set`,
  `SimpleGraph.LabeledGraph.plug_univ_set`, `SimpleGraph.LabeledGraph.dual_plug`,
  `SimpleGraph.LabeledGraph.dual_compose`
* `prop:lg_algebraic_isos`: `SimpleGraph.LabeledGraph.Iso.parCongr`,
  `SimpleGraph.LabeledGraph.Iso.parComm`, `SimpleGraph.LabeledGraph.Iso.parAssoc`,
  `SimpleGraph.LabeledGraph.Iso.parEmpty`, `SimpleGraph.LabeledGraph.Iso.emptyPar`,
  `SimpleGraph.LabeledGraph.Iso.tensCongr`, `SimpleGraph.LabeledGraph.Iso.tensComm`,
  `SimpleGraph.LabeledGraph.Iso.tensAssoc`, `SimpleGraph.LabeledGraph.Iso.tensEmpty`,
  `SimpleGraph.LabeledGraph.Iso.emptyTens`, `SimpleGraph.LabeledGraph.Iso.dual`,
  `SimpleGraph.LabeledGraph.Iso.plugCongr`, `SimpleGraph.LabeledGraph.Iso.plugEmpty`,
  `SimpleGraph.LabeledGraph.Iso.composeCongr`, `SimpleGraph.LabeledGraph.Iso.induceCongr`
* `thm:lg_module_plug_reconstruction`: `SimpleGraph.LabeledGraph.isModule_plug_range_inr`,
  `SimpleGraph.LabeledGraph.plugIsoOfModule`,
  `SimpleGraph.LabeledGraph.isModule_compose_fiber`

## References

* Matteo Acclavio, Ross Horne, Lutz Straßburger, *An Analytic Propositional Proof System on
  Graphs*, arXiv:2012.01102 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace SimpleGraph

/-- A vertex-labeled simple graph on vertex type `V` with labels in `L`. -/
@[ext]
structure LabeledGraph (V : Type u) (L : Type v) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The vertex labeling function. -/
  label : V → L

namespace LabeledGraph

/-! ### Subgraphs, induced subgraphs, isomorphisms, and embeddings -/

section Morphisms

variable {U V V' W W' L : Type*}
  {G : LabeledGraph V L} {H : LabeledGraph W L} {K : LabeledGraph U L}

/-- `G'` is a labeled subgraph of `G` on the same vertex type if `G'.graph ≤ G.graph` and both
graphs have the same vertex labeling. -/
def IsSubgraph (G' G : LabeledGraph V L) : Prop :=
  G'.graph ≤ G.graph ∧ G'.label = G.label

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.IsSubgraph`. -/
theorem isSubgraph_def (G' G : LabeledGraph V L) :
    IsSubgraph G' G = (G'.graph ≤ G.graph ∧ G'.label = G.label) := rfl

/-- Equivalence unfolding `SimpleGraph.LabeledGraph.IsSubgraph`. -/
@[grind =] theorem isSubgraph_iff {G' G : LabeledGraph V L} :
    IsSubgraph G' G ↔ G'.graph ≤ G.graph ∧ G'.label = G.label := Iff.rfl

theorem IsSubgraph.refl (G : LabeledGraph V L) : IsSubgraph G G := ⟨le_rfl, rfl⟩

theorem IsSubgraph.trans {G₁ G₂ G₃ : LabeledGraph V L}
    (h₁₂ : IsSubgraph G₁ G₂) (h₂₃ : IsSubgraph G₂ G₃) : IsSubgraph G₁ G₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

theorem IsSubgraph.antisymm {G₁ G₂ : LabeledGraph V L}
    (h₁₂ : IsSubgraph G₁ G₂) (h₂₁ : IsSubgraph G₂ G₁) : G₁ = G₂ :=
  LabeledGraph.ext (le_antisymm h₁₂.1 h₂₁.1) h₁₂.2

/-- The induced labeled subgraph of `G` on a vertex subset `S : Set V`. -/
def induce (G : LabeledGraph V L) (S : Set V) : LabeledGraph S L where
  graph := G.graph.induce S
  label := G.label ∘ Subtype.val

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.induce`. -/
theorem induce_def (G : LabeledGraph V L) (S : Set V) :
    G.induce S = ⟨G.graph.induce S, G.label ∘ Subtype.val⟩ := rfl

@[simp] theorem induce_graph (G : LabeledGraph V L) (S : Set V) :
    (G.induce S).graph = G.graph.induce S := rfl

theorem induce_label (G : LabeledGraph V L) (S : Set V) :
    (G.induce S).label = G.label ∘ Subtype.val := rfl

@[simp] theorem induce_label_apply (G : LabeledGraph V L) (S : Set V) (v : S) :
    (G.induce S).label v = G.label v.val := rfl

@[grind =] theorem induce_adj (G : LabeledGraph V L) (S : Set V) {u v : S} :
    (G.induce S).graph.Adj u v ↔ G.graph.Adj u.val v.val := Iff.rfl

/-- An isomorphism between two vertex-labeled simple graphs. -/
structure Iso (G : LabeledGraph V L) (H : LabeledGraph W L) where
  /-- The underlying isomorphism of simple graphs. -/
  toSimpleGraphIso : G.graph ≃g H.graph
  /-- Preservation of vertex labels. -/
  map_label' : ∀ v : V, H.label (toSimpleGraphIso v) = G.label v

/-- Scoped notation for isomorphisms of labeled graphs. -/
scoped infixl:25 " ≃ₗg " => SimpleGraph.LabeledGraph.Iso

/-- The underlying bijection on vertices of a labeled graph isomorphism. -/
def Iso.toEquiv (e : G ≃ₗg H) : V ≃ W := e.toSimpleGraphIso.toEquiv

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Iso.toEquiv`. -/
theorem Iso.toEquiv_def (e : G ≃ₗg H) : e.toEquiv = e.toSimpleGraphIso.toEquiv := rfl

instance instCoeFunIso : CoeFun (G ≃ₗg H) (fun _ ↦ V → W) :=
  ⟨fun e ↦ e.toSimpleGraphIso⟩

@[simp] theorem Iso.coe_toEquiv (e : G ≃ₗg H) (v : V) : e.toEquiv v = e v := rfl

@[ext] theorem Iso.ext {e₁ e₂ : G ≃ₗg H} (h : ∀ v, e₁ v = e₂ v) : e₁ = e₂ := by
  cases e₁; cases e₂; congr 1; exact RelIso.ext h

@[simp] theorem Iso.map_adj_iff (e : G ≃ₗg H) {u v : V} :
    H.graph.Adj (e u) (e v) ↔ G.graph.Adj u v := e.toSimpleGraphIso.map_adj_iff

@[simp] theorem Iso.map_label (e : G ≃ₗg H) (v : V) : H.label (e v) = G.label v :=
  e.map_label' v

theorem Iso.injective (e : G ≃ₗg H) : Function.Injective e := e.toSimpleGraphIso.injective

theorem Iso.surjective (e : G ≃ₗg H) : Function.Surjective e := e.toSimpleGraphIso.surjective

theorem Iso.bijective (e : G ≃ₗg H) : Function.Bijective e := e.toSimpleGraphIso.bijective

/-- Construct a labeled graph isomorphism from a vertex equivalence preserving adjacency and
labels. -/
def Iso.ofEquiv (e : V ≃ W)
    (hAdj : ∀ {u v : V}, H.graph.Adj (e u) (e v) ↔ G.graph.Adj u v)
    (hLabel : ∀ v : V, H.label (e v) = G.label v) : G ≃ₗg H where
  toSimpleGraphIso := ⟨e, hAdj⟩
  map_label' := hLabel

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Iso.ofEquiv`. -/
theorem Iso.ofEquiv_def (e : V ≃ W)
    (hAdj : ∀ {u v : V}, H.graph.Adj (e u) (e v) ↔ G.graph.Adj u v)
    (hLabel : ∀ v : V, H.label (e v) = G.label v) :
    Iso.ofEquiv e hAdj hLabel = ⟨⟨e, hAdj⟩, hLabel⟩ := rfl

@[simp] theorem Iso.ofEquiv_apply (e : V ≃ W)
    (hAdj : ∀ {u v : V}, H.graph.Adj (e u) (e v) ↔ G.graph.Adj u v)
    (hLabel : ∀ v : V, H.label (e v) = G.label v) (v : V) :
    Iso.ofEquiv e hAdj hLabel v = e v := rfl

/-- The identity isomorphism of a labeled graph. -/
def Iso.refl (G : LabeledGraph V L) : G ≃ₗg G where
  toSimpleGraphIso := SimpleGraph.Iso.refl
  map_label' _ := rfl

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Iso.refl`. -/
theorem Iso.refl_def (G : LabeledGraph V L) :
    Iso.refl G = ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩ := rfl

@[simp] theorem Iso.refl_apply (G : LabeledGraph V L) (v : V) : Iso.refl G v = v := rfl

/-- The inverse of a labeled graph isomorphism. -/
def Iso.symm (e : G ≃ₗg H) : H ≃ₗg G where
  toSimpleGraphIso := e.toSimpleGraphIso.symm
  map_label' w := by
    have h := e.map_label (e.toSimpleGraphIso.symm w)
    simpa using h.symm

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Iso.symm`. -/
theorem Iso.symm_toSimpleGraphIso (e : G ≃ₗg H) :
    e.symm.toSimpleGraphIso = e.toSimpleGraphIso.symm := rfl

@[simp] theorem Iso.symm_symm (e : G ≃ₗg H) : e.symm.symm = e := by
  ext v; exact e.toSimpleGraphIso.symm_symm ▸ rfl

@[simp] theorem Iso.symm_apply_apply (e : G ≃ₗg H) (v : V) : e.symm (e v) = v :=
  e.toSimpleGraphIso.symm_apply_apply v

@[simp] theorem Iso.apply_symm_apply (e : G ≃ₗg H) (w : W) : e (e.symm w) = w :=
  e.toSimpleGraphIso.apply_symm_apply w

theorem Iso.map_label_symm (e : G ≃ₗg H) (w : W) : G.label (e.symm w) = H.label w :=
  e.symm.map_label w

@[simp] theorem Iso.ofEquiv_symm_apply (e : V ≃ W)
    (hAdj : ∀ {u v : V}, H.graph.Adj (e u) (e v) ↔ G.graph.Adj u v)
    (hLabel : ∀ v : V, H.label (e v) = G.label v) (w : W) :
    (Iso.ofEquiv e hAdj hLabel).symm w = e.symm w := rfl

@[simp] theorem Iso.refl_symm (G : LabeledGraph V L) : (Iso.refl G).symm = Iso.refl G := by
  ext v; rfl

/-- Composition of labeled graph isomorphisms. -/
def Iso.trans (e₁ : G ≃ₗg H) (e₂ : H ≃ₗg K) : G ≃ₗg K where
  toSimpleGraphIso := e₁.toSimpleGraphIso.trans e₂.toSimpleGraphIso
  map_label' v := (e₂.map_label (e₁ v)).trans (e₁.map_label v)

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Iso.trans`. -/
theorem Iso.trans_toSimpleGraphIso (e₁ : G ≃ₗg H) (e₂ : H ≃ₗg K) :
    (e₁.trans e₂).toSimpleGraphIso = e₁.toSimpleGraphIso.trans e₂.toSimpleGraphIso := rfl

@[simp] theorem Iso.trans_apply (e₁ : G ≃ₗg H) (e₂ : H ≃ₗg K) (v : V) :
    (e₁.trans e₂) v = e₂ (e₁ v) := rfl

@[simp] theorem Iso.trans_symm (e₁ : G ≃ₗg H) (e₂ : H ≃ₗg K) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext u; rfl

@[simp] theorem Iso.refl_trans (e : G ≃ₗg H) : (Iso.refl G).trans e = e := by ext v; rfl

@[simp] theorem Iso.trans_refl (e : G ≃ₗg H) : e.trans (Iso.refl H) = e := by ext v; rfl

/-- An induced embedding between two vertex-labeled simple graphs. -/
structure Embedding (G : LabeledGraph V L) (H : LabeledGraph W L) where
  /-- The underlying induced embedding of simple graphs. -/
  toSimpleGraphEmbedding : G.graph ↪g H.graph
  /-- Preservation of vertex labels. -/
  map_label' : ∀ v : V, H.label (toSimpleGraphEmbedding v) = G.label v

/-- Scoped notation for induced embeddings of labeled graphs. -/
scoped infixl:25 " ↪ₗg " => SimpleGraph.LabeledGraph.Embedding

instance instCoeFunEmbedding : CoeFun (G ↪ₗg H) (fun _ ↦ V → W) :=
  ⟨fun f ↦ f.toSimpleGraphEmbedding⟩

@[ext] theorem Embedding.ext {f₁ f₂ : G ↪ₗg H} (h : ∀ v, f₁ v = f₂ v) : f₁ = f₂ := by
  cases f₁; cases f₂; congr 1; exact RelEmbedding.ext h

theorem Embedding.map_adj_iff (f : G ↪ₗg H) {u v : V} :
    H.graph.Adj (f u) (f v) ↔ G.graph.Adj u v := f.toSimpleGraphEmbedding.map_rel_iff

@[simp] theorem Embedding.map_label (f : G ↪ₗg H) (v : V) : H.label (f v) = G.label v :=
  f.map_label' v

theorem Embedding.injective (f : G ↪ₗg H) : Function.Injective f :=
  f.toSimpleGraphEmbedding.injective

/-- The identity embedding of a labeled graph. -/
def Embedding.refl (G : LabeledGraph V L) : G ↪ₗg G where
  toSimpleGraphEmbedding := SimpleGraph.Embedding.refl
  map_label' _ := rfl

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Embedding.refl`. -/
theorem Embedding.refl_def (G : LabeledGraph V L) :
    Embedding.refl G = ⟨SimpleGraph.Embedding.refl, fun _ ↦ rfl⟩ := rfl

@[simp] theorem Embedding.refl_apply (G : LabeledGraph V L) (v : V) :
    Embedding.refl G v = v := rfl

/-- Composition of induced embeddings of labeled graphs. -/
def Embedding.trans (f : G ↪ₗg H) (g : H ↪ₗg K) : G ↪ₗg K where
  toSimpleGraphEmbedding := f.toSimpleGraphEmbedding.trans g.toSimpleGraphEmbedding
  map_label' v := (g.map_label (f v)).trans (f.map_label v)

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Embedding.trans`. -/
theorem Embedding.trans_toSimpleGraphEmbedding (f : G ↪ₗg H) (g : H ↪ₗg K) :
    (f.trans g).toSimpleGraphEmbedding =
      f.toSimpleGraphEmbedding.trans g.toSimpleGraphEmbedding := rfl

@[simp] theorem Embedding.trans_apply (f : G ↪ₗg H) (g : H ↪ₗg K) (v : V) :
    (f.trans g) v = g (f v) := rfl

/-- Coerce a labeled graph isomorphism to an induced labeled graph embedding. -/
def Iso.toEmbedding (e : G ≃ₗg H) : G ↪ₗg H where
  toSimpleGraphEmbedding := e.toSimpleGraphIso.toEmbedding
  map_label' := e.map_label'

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Iso.toEmbedding`. -/
theorem Iso.toEmbedding_def (e : G ≃ₗg H) :
    e.toEmbedding = ⟨e.toSimpleGraphIso.toEmbedding, e.map_label'⟩ := rfl

@[simp] theorem Iso.toEmbedding_apply (e : G ≃ₗg H) (v : V) : e.toEmbedding v = e v := rfl

/-- Canonical induced embedding of `G.induce S` into `G`. -/
def Embedding.induce (G : LabeledGraph V L) (S : Set V) : G.induce S ↪ₗg G where
  toSimpleGraphEmbedding := SimpleGraph.Embedding.induce S
  map_label' _ := rfl

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.Embedding.induce`. -/
theorem Embedding.induce_def (G : LabeledGraph V L) (S : Set V) :
    Embedding.induce G S = ⟨SimpleGraph.Embedding.induce S, fun _ ↦ rfl⟩ := rfl

@[simp] theorem Embedding.induce_apply (G : LabeledGraph V L) (S : Set V) (v : S) :
    Embedding.induce G S v = v.val := rfl

/-- `H` is an induced labeled subgraph of `G` if there exists a labeled embedding `H ↪ₗg G`. -/
def IsInducedSubgraph (H : LabeledGraph W L) (G : LabeledGraph V L) : Prop :=
  Nonempty (H ↪ₗg G)

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.IsInducedSubgraph`. -/
theorem isInducedSubgraph_def (H : LabeledGraph W L) (G : LabeledGraph V L) :
    IsInducedSubgraph H G = Nonempty (H ↪ₗg G) := rfl

/-- Equivalence unfolding `SimpleGraph.LabeledGraph.IsInducedSubgraph`. -/
@[grind =] theorem isInducedSubgraph_iff {H : LabeledGraph W L} {G : LabeledGraph V L} :
    IsInducedSubgraph H G ↔ Nonempty (H ↪ₗg G) := Iff.rfl

theorem IsInducedSubgraph.refl (G : LabeledGraph V L) : IsInducedSubgraph G G :=
  ⟨Embedding.refl G⟩

theorem IsInducedSubgraph.trans (h₁ : IsInducedSubgraph G H) (h₂ : IsInducedSubgraph H K) :
    IsInducedSubgraph G K :=
  h₁.elim fun f ↦ h₂.elim fun g ↦ ⟨f.trans g⟩

theorem isInducedSubgraph_induce (G : LabeledGraph V L) (S : Set V) :
    IsInducedSubgraph (G.induce S) G := ⟨Embedding.induce G S⟩

end Morphisms

/-! ### Core labeled graph constructions and duality identities -/

section Constructions

variable {I V W L : Type*}

/-- The empty labeled graph on `PEmpty.{u + 1}` with label type `L`. -/
def empty : LabeledGraph PEmpty.{u + 1} L where
  graph := ⊥
  label := PEmpty.elim

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.empty`. -/
theorem empty_def : (empty : LabeledGraph PEmpty.{u + 1} L) = ⟨⊥, PEmpty.elim⟩ := rfl

@[simp] theorem empty_graph : (empty : LabeledGraph PEmpty.{u + 1} L).graph = ⊥ := rfl

theorem empty_label : (empty : LabeledGraph PEmpty.{u + 1} L).label = PEmpty.elim := rfl

theorem empty_adj (u v : PEmpty.{u + 1}) :
    (empty : LabeledGraph PEmpty.{u + 1} L).graph.Adj u v ↔ False := Iff.rfl

/-- The single-vertex labeled graph on `PUnit.{u + 1}` with vertex label `l`. -/
def single (l : L) : LabeledGraph PUnit.{u + 1} L where
  graph := ⊥
  label := fun _ ↦ l

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.single`. -/
theorem single_def (l : L) : (single l : LabeledGraph PUnit.{u + 1} L) = ⟨⊥, fun _ ↦ l⟩ := rfl

@[simp] theorem single_graph (l : L) : (single l : LabeledGraph PUnit.{u + 1} L).graph = ⊥ := rfl

theorem single_label (l : L) :
    (single l : LabeledGraph PUnit.{u + 1} L).label = fun _ ↦ l := rfl

@[simp] theorem single_label_apply (l : L) (v : PUnit.{u + 1}) :
    (single l : LabeledGraph PUnit.{u + 1} L).label v = l := rfl

theorem single_adj (l : L) (u v : PUnit.{u + 1}) :
    (single l : LabeledGraph PUnit.{u + 1} L).graph.Adj u v ↔ False := Iff.rfl

/-- Parallel composition (disjoint union) of two labeled graphs. -/
def par (G : LabeledGraph V L) (H : LabeledGraph W L) : LabeledGraph (V ⊕ W) L where
  graph := G.graph ⊕g H.graph
  label := Sum.elim G.label H.label

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.par`. -/
theorem par_def (G : LabeledGraph V L) (H : LabeledGraph W L) :
    G.par H = ⟨G.graph ⊕g H.graph, Sum.elim G.label H.label⟩ := rfl

@[simp] theorem par_graph (G : LabeledGraph V L) (H : LabeledGraph W L) :
    (G.par H).graph = G.graph ⊕g H.graph := rfl

theorem par_label (G : LabeledGraph V L) (H : LabeledGraph W L) :
    (G.par H).label = Sum.elim G.label H.label := rfl

@[simp] theorem par_label_inl (G : LabeledGraph V L) (H : LabeledGraph W L) (v : V) :
    (G.par H).label (.inl v) = G.label v := rfl

@[simp] theorem par_label_inr (G : LabeledGraph V L) (H : LabeledGraph W L) (w : W) :
    (G.par H).label (.inr w) = H.label w := rfl

@[grind =] theorem par_adj_inl {G : LabeledGraph V L} {H : LabeledGraph W L} {u v : V} :
    (G.par H).graph.Adj (.inl u) (.inl v) ↔ G.graph.Adj u v := sum_adj_inl

@[grind =] theorem par_adj_inr {G : LabeledGraph V L} {H : LabeledGraph W L} {u v : W} :
    (G.par H).graph.Adj (.inr u) (.inr v) ↔ H.graph.Adj u v := sum_adj_inr

theorem not_par_adj_inl_inr (G : LabeledGraph V L) (H : LabeledGraph W L) (u : V) (w : W) :
    ¬ (G.par H).graph.Adj (.inl u) (.inr w) := not_adj_sum_inl_inr u w

theorem not_par_adj_inr_inl (G : LabeledGraph V L) (H : LabeledGraph W L) (w : W) (u : V) :
    ¬ (G.par H).graph.Adj (.inr w) (.inl u) := fun h ↦ not_adj_sum_inl_inr u w h.symm

/-- Case-split characterization of adjacency in `G.par H`. -/
theorem par_adj {G : LabeledGraph V L} {H : LabeledGraph W L} {x y : V ⊕ W} :
    (G.par H).graph.Adj x y ↔
      (∃ u v : V, x = .inl u ∧ y = .inl v ∧ G.graph.Adj u v) ∨
      (∃ u v : W, x = .inr u ∧ y = .inr v ∧ H.graph.Adj u v) := by
  cases x <;> cases y <;> simp

/-- Tensor (series / complete join) composition of two labeled graphs. -/
def tens (G : LabeledGraph V L) (H : LabeledGraph W L) : LabeledGraph (V ⊕ W) L where
  graph := G.graph.join H.graph
  label := Sum.elim G.label H.label

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.tens`. -/
theorem tens_def (G : LabeledGraph V L) (H : LabeledGraph W L) :
    G.tens H = ⟨G.graph.join H.graph, Sum.elim G.label H.label⟩ := rfl

@[simp] theorem tens_graph (G : LabeledGraph V L) (H : LabeledGraph W L) :
    (G.tens H).graph = G.graph.join H.graph := rfl

theorem tens_label (G : LabeledGraph V L) (H : LabeledGraph W L) :
    (G.tens H).label = Sum.elim G.label H.label := rfl

@[simp] theorem tens_label_inl (G : LabeledGraph V L) (H : LabeledGraph W L) (v : V) :
    (G.tens H).label (.inl v) = G.label v := rfl

@[simp] theorem tens_label_inr (G : LabeledGraph V L) (H : LabeledGraph W L) (w : W) :
    (G.tens H).label (.inr w) = H.label w := rfl

@[grind =] theorem tens_adj_inl {G : LabeledGraph V L} {H : LabeledGraph W L} {u v : V} :
    (G.tens H).graph.Adj (.inl u) (.inl v) ↔ G.graph.Adj u v := Iff.rfl

@[grind =] theorem tens_adj_inr {G : LabeledGraph V L} {H : LabeledGraph W L} {u v : W} :
    (G.tens H).graph.Adj (.inr u) (.inr v) ↔ H.graph.Adj u v := Iff.rfl

@[grind .] theorem tens_adj_inl_inr (G : LabeledGraph V L) (H : LabeledGraph W L)
    (u : V) (w : W) : (G.tens H).graph.Adj (.inl u) (.inr w) := trivial

@[grind .] theorem tens_adj_inr_inl (G : LabeledGraph V L) (H : LabeledGraph W L)
    (w : W) (u : V) : (G.tens H).graph.Adj (.inr w) (.inl u) := trivial

/-- Case-split characterization of adjacency in `G.tens H`. -/
theorem tens_adj {G : LabeledGraph V L} {H : LabeledGraph W L} {x y : V ⊕ W} :
    (G.tens H).graph.Adj x y ↔
      (∃ u v : V, x = .inl u ∧ y = .inl v ∧ G.graph.Adj u v) ∨
      (∃ u v : W, x = .inr u ∧ y = .inr v ∧ H.graph.Adj u v) ∨
      (∃ u : V, ∃ w : W, x = .inl u ∧ y = .inr w) ∨
      (∃ w : W, ∃ u : V, x = .inr w ∧ y = .inl u) := join_adj

/-- Dualization of a labeled graph by complementing its edges and transforming labels via `inv`. -/
def dual (inv : L → L) (G : LabeledGraph V L) : LabeledGraph V L where
  graph := G.graphᶜ
  label := inv ∘ G.label

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.dual`. -/
theorem dual_def (inv : L → L) (G : LabeledGraph V L) :
    G.dual inv = ⟨G.graphᶜ, inv ∘ G.label⟩ := rfl

@[simp] theorem dual_graph (inv : L → L) (G : LabeledGraph V L) :
    (G.dual inv).graph = G.graphᶜ := rfl

theorem dual_label (inv : L → L) (G : LabeledGraph V L) :
    (G.dual inv).label = inv ∘ G.label := rfl

@[simp] theorem dual_label_apply (inv : L → L) (G : LabeledGraph V L) (v : V) :
    (G.dual inv).label v = inv (G.label v) := rfl

@[grind =] theorem dual_adj (inv : L → L) (G : LabeledGraph V L) {u v : V} :
    (G.dual inv).graph.Adj u v ↔ u ≠ v ∧ ¬ G.graph.Adj u v := compl_adj G.graph u v

/-- Dualizing twice with an involutive label map recovers the original labeled graph. -/
theorem dual_dual {inv : L → L} (hinv : Function.Involutive inv) (G : LabeledGraph V L) :
    (G.dual inv).dual inv = G := by
  ext u v
  · simp
  · exact hinv (G.label u)

@[simp] theorem dual_par (inv : L → L) (G : LabeledGraph V L) (H : LabeledGraph W L) :
    (G.par H).dual inv = (G.dual inv).tens (H.dual inv) := by
  apply LabeledGraph.ext
  · exact compl_sum_eq_join_compl G.graph H.graph
  · funext x; cases x <;> rfl

@[simp] theorem dual_tens (inv : L → L) (G : LabeledGraph V L) (H : LabeledGraph W L) :
    (G.tens H).dual inv = (G.dual inv).par (H.dual inv) := by
  apply LabeledGraph.ext
  · exact compl_join_eq_sum_compl G.graph H.graph
  · funext x; cases x <;> rfl

@[simp] theorem dual_induce (inv : L → L) (G : LabeledGraph V L) (S : Set V) :
    (G.induce S).dual inv = (G.dual inv).induce S := by
  apply LabeledGraph.ext
  · ext u v; simp [Subtype.ext_iff]
  · rfl

/-- Context plugging `C.plug R M`: attaches `M` to the context `C` by joining every vertex of `M`
to precisely the vertices of `C` lying in the attachment set `R : Set V`. -/
def plug (C : LabeledGraph V L) (R : Set V) (M : LabeledGraph W L) :
    LabeledGraph (V ⊕ W) L where
  graph :=
    { Adj
        | .inl u, .inl v => C.graph.Adj u v
        | .inr u, .inr v => M.graph.Adj u v
        | .inl v, .inr _ => v ∈ R
        | .inr _, .inl v => v ∈ R
      symm.symm
        | .inl _, .inl _ => C.graph.adj_symm
        | .inr _, .inr _ => M.graph.adj_symm
        | .inl _, .inr _ => id
        | .inr _, .inl _ => id
      loopless.irrefl
        | .inl u => C.graph.loopless.irrefl u
        | .inr w => M.graph.loopless.irrefl w }
  label := Sum.elim C.label M.label

/-- Definitional unfolding of adjacency in `SimpleGraph.LabeledGraph.plug`. -/
theorem plug_adj_def (C : LabeledGraph V L) (R : Set V) (M : LabeledGraph W L) :
    (C.plug R M).graph.Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => C.graph.Adj u v
      | .inr u, .inr v => M.graph.Adj u v
      | .inl v, .inr _ => v ∈ R
      | .inr _, .inl v => v ∈ R := rfl

theorem plug_label (C : LabeledGraph V L) (R : Set V) (M : LabeledGraph W L) :
    (C.plug R M).label = Sum.elim C.label M.label := rfl

@[simp] theorem plug_label_inl (C : LabeledGraph V L) (R : Set V) (M : LabeledGraph W L) (v : V) :
    (C.plug R M).label (.inl v) = C.label v := rfl

@[simp] theorem plug_label_inr (C : LabeledGraph V L) (R : Set V) (M : LabeledGraph W L) (w : W) :
    (C.plug R M).label (.inr w) = M.label w := rfl

@[simp, grind =] theorem plug_adj_inl_inl {C : LabeledGraph V L} {R : Set V}
    {M : LabeledGraph W L} {u v : V} :
    (C.plug R M).graph.Adj (.inl u) (.inl v) ↔ C.graph.Adj u v := Iff.rfl

@[simp, grind =] theorem plug_adj_inr_inr {C : LabeledGraph V L} {R : Set V}
    {M : LabeledGraph W L} {u v : W} :
    (C.plug R M).graph.Adj (.inr u) (.inr v) ↔ M.graph.Adj u v := Iff.rfl

@[simp, grind =] theorem plug_adj_inl_inr {C : LabeledGraph V L} {R : Set V}
    {M : LabeledGraph W L} {v : V} {w : W} :
    (C.plug R M).graph.Adj (.inl v) (.inr w) ↔ v ∈ R := Iff.rfl

@[simp, grind =] theorem plug_adj_inr_inl {C : LabeledGraph V L} {R : Set V}
    {M : LabeledGraph W L} {w : W} {v : V} :
    (C.plug R M).graph.Adj (.inr w) (.inl v) ↔ v ∈ R := Iff.rfl

/-- Full case-split characterization of adjacency in `C.plug R M`. -/
@[grind =]
theorem plug_adj {C : LabeledGraph V L} {R : Set V} {M : LabeledGraph W L} {x y : V ⊕ W} :
    (C.plug R M).graph.Adj x y ↔
      (∃ u v : V, x = .inl u ∧ y = .inl v ∧ C.graph.Adj u v) ∨
      (∃ u v : W, x = .inr u ∧ y = .inr v ∧ M.graph.Adj u v) ∨
      (∃ v : V, ∃ w : W, x = .inl v ∧ y = .inr w ∧ v ∈ R) ∨
      (∃ w : W, ∃ v : V, x = .inr w ∧ y = .inl v ∧ v ∈ R) := by
  cases x <;> cases y <;> simp

/-- Plugging with empty attachment set coincides with disjoint union (`par`). -/
@[simp] theorem plug_empty_set (C : LabeledGraph V L) (M : LabeledGraph W L) :
    C.plug ∅ M = C.par M := by
  apply LabeledGraph.ext
  · ext (u | w) (u' | w') <;> simp
  · rfl

/-- Plugging with universal attachment set coincides with complete join (`tens`). -/
@[simp] theorem plug_univ_set (C : LabeledGraph V L) (M : LabeledGraph W L) :
    C.plug Set.univ M = C.tens M := by
  apply LabeledGraph.ext
  · ext (u | w) (u' | w') <;> simp
  · rfl

/-- Dualization commutes with plugging by complementing the attachment set `R`. -/
@[simp] theorem dual_plug (inv : L → L) (C : LabeledGraph V L) (R : Set V)
    (M : LabeledGraph W L) :
    (C.plug R M).dual inv = (C.dual inv).plug Rᶜ (M.dual inv) := by
  apply LabeledGraph.ext
  · ext (u | w) (u' | w') <;> simp [compl_adj]
  · funext x; cases x <;> rfl

/-- Modular substitution (composition) of a family of labeled graphs `H i` into a quotient graph
`Q : SimpleGraph I`. -/
def compose {W : I → Type*} (Q : SimpleGraph I) (H : ∀ i : I, LabeledGraph (W i) L) :
    LabeledGraph (Σ i, W i) L where
  graph := Q.subst (fun i ↦ (H i).graph)
  label x := (H x.1).label x.2

/-- Definitional unfolding of `SimpleGraph.LabeledGraph.compose`. -/
theorem compose_def {W : I → Type*} (Q : SimpleGraph I) (H : ∀ i : I, LabeledGraph (W i) L) :
    compose Q H = ⟨Q.subst (fun i ↦ (H i).graph), fun x ↦ (H x.1).label x.2⟩ := rfl

@[simp] theorem compose_graph {W : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i : I, LabeledGraph (W i) L) :
    (compose Q H).graph = Q.subst (fun i ↦ (H i).graph) := rfl

theorem compose_label {W : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i : I, LabeledGraph (W i) L) :
    (compose Q H).label = fun x ↦ (H x.1).label x.2 := rfl

@[simp] theorem compose_label_mk {W : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i : I, LabeledGraph (W i) L) (i : I) (u : W i) :
    (compose Q H).label ⟨i, u⟩ = (H i).label u := rfl

/-- Adjacency characterization in the labeled composition `compose Q H`. -/
theorem compose_adj {W : I → Type*} {Q : SimpleGraph I} {H : ∀ i : I, LabeledGraph (W i) L}
    {x y : Σ i, W i} :
    (compose Q H).graph.Adj x y ↔
      (∃ h : x.1 = y.1, (H x.1).graph.Adj x.2 (h ▸ y.2)) ∨ (x.1 ≠ y.1 ∧ Q.Adj x.1 y.1) :=
  Iff.rfl

theorem compose_adj_mk_same {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i : I, LabeledGraph (W i) L} {i : I} {u v : W i} :
    (compose Q H).graph.Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (H i).graph.Adj u v :=
  subst_adj_mk_same (Q := Q) (H := fun j ↦ (H j).graph)

theorem compose_adj_mk_of_ne {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i : I, LabeledGraph (W i) L} {i j : I} (hij : i ≠ j) {u : W i} {v : W j} :
    (compose Q H).graph.Adj ⟨i, u⟩ ⟨j, v⟩ ↔ Q.Adj i j :=
  subst_adj_mk_of_ne (Q := Q) (H := fun k ↦ (H k).graph) hij

/-- Dualization commutes with modular composition by complementing the quotient graph `Q` and
dualizing every fiber graph `H i`. -/
@[simp] theorem dual_compose {W : I → Type*} (inv : L → L) (Q : SimpleGraph I)
    (H : ∀ i : I, LabeledGraph (W i) L) :
    (compose Q H).dual inv = compose Qᶜ (fun i ↦ (H i).dual inv) := by
  apply LabeledGraph.ext
  · ext ⟨i, u⟩ ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [compl_adj]
    · simp [compl_adj, hij]
  · rfl

end Constructions

/-! ### Algebraic isomorphism library -/

section AlgebraicIsos

variable {U V V' W W' I I' L : Type*}
  {C : LabeledGraph V L} {C' : LabeledGraph V' L}
  {G : LabeledGraph V L} {G' : LabeledGraph V' L}
  {H : LabeledGraph W L} {H' : LabeledGraph W' L}
  {M : LabeledGraph W L} {M' : LabeledGraph W' L}
  {K : LabeledGraph U L}

/-- Congruence isomorphism `G.par H ≃ₗg G'.par H'` from isomorphisms on the factors. -/
def Iso.parCongr (eG : G ≃ₗg G') (eH : H ≃ₗg H') : G.par H ≃ₗg G'.par H' where
  toSimpleGraphIso := SimpleGraph.Iso.sumCongr eG.toSimpleGraphIso eH.toSimpleGraphIso
  map_label' | .inl v => eG.map_label v | .inr w => eH.map_label w

@[simp] theorem Iso.parCongr_apply_inl (eG : G ≃ₗg G') (eH : H ≃ₗg H') (v : V) :
    Iso.parCongr eG eH (.inl v) = .inl (eG v) := rfl

@[simp] theorem Iso.parCongr_apply_inr (eG : G ≃ₗg G') (eH : H ≃ₗg H') (w : W) :
    Iso.parCongr eG eH (.inr w) = .inr (eH w) := rfl

@[simp] theorem Iso.parCongr_symm (eG : G ≃ₗg G') (eH : H ≃ₗg H') :
    (Iso.parCongr eG eH).symm = Iso.parCongr eG.symm eH.symm := by ext (v | w) <;> rfl

/-- Commutativity isomorphism `G.par H ≃ₗg H.par G`. -/
def Iso.parComm : G.par H ≃ₗg H.par G where
  toSimpleGraphIso := SimpleGraph.Iso.sumComm
  map_label' | .inl _ => rfl | .inr _ => rfl

@[simp] theorem Iso.parComm_apply_inl (v : V) :
    (Iso.parComm : G.par H ≃ₗg H.par G) (.inl v) = .inr v := rfl

@[simp] theorem Iso.parComm_apply_inr (w : W) :
    (Iso.parComm : G.par H ≃ₗg H.par G) (.inr w) = .inl w := rfl

@[simp] theorem Iso.parComm_symm :
    (Iso.parComm : G.par H ≃ₗg H.par G).symm = Iso.parComm := by ext (v | w) <;> rfl

/-- Associativity isomorphism `(G.par H).par K ≃ₗg G.par (H.par K)`. -/
def Iso.parAssoc : (G.par H).par K ≃ₗg G.par (H.par K) where
  toSimpleGraphIso := SimpleGraph.Iso.sumAssoc
  map_label' | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

@[simp] theorem Iso.parAssoc_apply_inl_inl (v : V) :
    (Iso.parAssoc : (G.par H).par K ≃ₗg G.par (H.par K)) (.inl (.inl v)) = .inl v := rfl

@[simp] theorem Iso.parAssoc_apply_inl_inr (w : W) :
    (Iso.parAssoc : (G.par H).par K ≃ₗg G.par (H.par K)) (.inl (.inr w)) = .inr (.inl w) := rfl

@[simp] theorem Iso.parAssoc_apply_inr (u : U) :
    (Iso.parAssoc : (G.par H).par K ≃ₗg G.par (H.par K)) (.inr u) = .inr (.inr u) := rfl

@[simp] theorem Iso.parAssoc_symm_apply_inl (v : V) :
    (Iso.parAssoc : (G.par H).par K ≃ₗg G.par (H.par K)).symm (.inl v) = .inl (.inl v) := rfl

@[simp] theorem Iso.parAssoc_symm_apply_inr_inl (w : W) :
    (Iso.parAssoc : (G.par H).par K ≃ₗg G.par (H.par K)).symm (.inr (.inl w)) =
      .inl (.inr w) := rfl

@[simp] theorem Iso.parAssoc_symm_apply_inr_inr (u : U) :
    (Iso.parAssoc : (G.par H).par K ≃ₗg G.par (H.par K)).symm (.inr (.inr u)) = .inr u := rfl

/-- Right identity isomorphism `G.par empty ≃ₗg G`. -/
def Iso.parEmpty (G : LabeledGraph V L) :
    G.par (empty : LabeledGraph PEmpty.{w + 1} L) ≃ₗg G :=
  Iso.ofEquiv (Equiv.sumEmpty V PEmpty.{w + 1})
    (fun {x y} ↦ match x, y with | .inl _, .inl _ => by simp)
    (fun x ↦ match x with | .inl _ => rfl)

@[simp] theorem Iso.parEmpty_apply_inl (G : LabeledGraph V L) (v : V) :
    Iso.parEmpty.{w} G (.inl v) = v := rfl

@[simp] theorem Iso.parEmpty_symm_apply (G : LabeledGraph V L) (v : V) :
    (Iso.parEmpty.{w} G).symm v = .inl v := rfl

/-- Left identity isomorphism `empty.par G ≃ₗg G`. -/
def Iso.emptyPar (G : LabeledGraph V L) :
    (empty : LabeledGraph PEmpty.{w + 1} L).par G ≃ₗg G :=
  Iso.parComm.trans (Iso.parEmpty.{w} G)

@[simp] theorem Iso.emptyPar_apply_inr (G : LabeledGraph V L) (v : V) :
    Iso.emptyPar.{w} G (.inr v) = v := rfl

@[simp] theorem Iso.emptyPar_symm_apply (G : LabeledGraph V L) (v : V) :
    (Iso.emptyPar.{w} G).symm v = .inr v := rfl

/-- Congruence isomorphism `G.tens H ≃ₗg G'.tens H'` from isomorphisms on the factors. -/
def Iso.tensCongr (eG : G ≃ₗg G') (eH : H ≃ₗg H') : G.tens H ≃ₗg G'.tens H' where
  toSimpleGraphIso := SimpleGraph.Iso.joinCongr eG.toSimpleGraphIso eH.toSimpleGraphIso
  map_label' | .inl v => eG.map_label v | .inr w => eH.map_label w

@[simp] theorem Iso.tensCongr_apply_inl (eG : G ≃ₗg G') (eH : H ≃ₗg H') (v : V) :
    Iso.tensCongr eG eH (.inl v) = .inl (eG v) := rfl

@[simp] theorem Iso.tensCongr_apply_inr (eG : G ≃ₗg G') (eH : H ≃ₗg H') (w : W) :
    Iso.tensCongr eG eH (.inr w) = .inr (eH w) := rfl

@[simp] theorem Iso.tensCongr_symm (eG : G ≃ₗg G') (eH : H ≃ₗg H') :
    (Iso.tensCongr eG eH).symm = Iso.tensCongr eG.symm eH.symm := by ext (v | w) <;> rfl

/-- Commutativity isomorphism `G.tens H ≃ₗg H.tens G`. -/
def Iso.tensComm : G.tens H ≃ₗg H.tens G where
  toSimpleGraphIso := SimpleGraph.Iso.joinComm
  map_label' | .inl _ => rfl | .inr _ => rfl

@[simp] theorem Iso.tensComm_apply_inl (v : V) :
    (Iso.tensComm : G.tens H ≃ₗg H.tens G) (.inl v) = .inr v := rfl

@[simp] theorem Iso.tensComm_apply_inr (w : W) :
    (Iso.tensComm : G.tens H ≃ₗg H.tens G) (.inr w) = .inl w := rfl

@[simp] theorem Iso.tensComm_symm :
    (Iso.tensComm : G.tens H ≃ₗg H.tens G).symm = Iso.tensComm := by ext (v | w) <;> rfl

/-- Associativity isomorphism `(G.tens H).tens K ≃ₗg G.tens (H.tens K)`. -/
def Iso.tensAssoc : (G.tens H).tens K ≃ₗg G.tens (H.tens K) where
  toSimpleGraphIso := SimpleGraph.Iso.joinAssoc
  map_label' | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

@[simp] theorem Iso.tensAssoc_apply_inl_inl (v : V) :
    (Iso.tensAssoc : (G.tens H).tens K ≃ₗg G.tens (H.tens K)) (.inl (.inl v)) = .inl v := rfl

@[simp] theorem Iso.tensAssoc_apply_inl_inr (w : W) :
    (Iso.tensAssoc : (G.tens H).tens K ≃ₗg G.tens (H.tens K)) (.inl (.inr w)) = .inr (.inl w) :=
  rfl

@[simp] theorem Iso.tensAssoc_apply_inr (u : U) :
    (Iso.tensAssoc : (G.tens H).tens K ≃ₗg G.tens (H.tens K)) (.inr u) = .inr (.inr u) := rfl

@[simp] theorem Iso.tensAssoc_symm_apply_inl (v : V) :
    (Iso.tensAssoc : (G.tens H).tens K ≃ₗg G.tens (H.tens K)).symm (.inl v) = .inl (.inl v) := rfl

@[simp] theorem Iso.tensAssoc_symm_apply_inr_inl (w : W) :
    (Iso.tensAssoc : (G.tens H).tens K ≃ₗg G.tens (H.tens K)).symm (.inr (.inl w)) =
      .inl (.inr w) := rfl

@[simp] theorem Iso.tensAssoc_symm_apply_inr_inr (u : U) :
    (Iso.tensAssoc : (G.tens H).tens K ≃ₗg G.tens (H.tens K)).symm (.inr (.inr u)) = .inr u := rfl

/-- Right identity isomorphism `G.tens empty ≃ₗg G`. -/
def Iso.tensEmpty (G : LabeledGraph V L) :
    G.tens (empty : LabeledGraph PEmpty.{w + 1} L) ≃ₗg G :=
  Iso.ofEquiv (Equiv.sumEmpty V PEmpty.{w + 1})
    (fun {x y} ↦ match x, y with | .inl _, .inl _ => by simp)
    (fun x ↦ match x with | .inl _ => rfl)

@[simp] theorem Iso.tensEmpty_apply_inl (G : LabeledGraph V L) (v : V) :
    Iso.tensEmpty.{w} G (.inl v) = v := rfl

@[simp] theorem Iso.tensEmpty_symm_apply (G : LabeledGraph V L) (v : V) :
    (Iso.tensEmpty.{w} G).symm v = .inl v := rfl

/-- Left identity isomorphism `empty.tens G ≃ₗg G`. -/
def Iso.emptyTens (G : LabeledGraph V L) :
    (empty : LabeledGraph PEmpty.{w + 1} L).tens G ≃ₗg G :=
  Iso.tensComm.trans (Iso.tensEmpty.{w} G)

@[simp] theorem Iso.emptyTens_apply_inr (G : LabeledGraph V L) (v : V) :
    Iso.emptyTens.{w} G (.inr v) = v := rfl

@[simp] theorem Iso.emptyTens_symm_apply (G : LabeledGraph V L) (v : V) :
    (Iso.emptyTens.{w} G).symm v = .inr v := rfl

/-- Functoriality of dualization on labeled graph isomorphisms. -/
def Iso.dual (inv : L → L) (e : G ≃ₗg H) : G.dual inv ≃ₗg H.dual inv :=
  Iso.ofEquiv e.toEquiv
    (fun {u v} ↦ by simp [compl_adj, e.injective.eq_iff])
    (fun v ↦ by simp)

@[simp] theorem Iso.dual_apply (inv : L → L) (e : G ≃ₗg H) (v : V) :
    Iso.dual inv e v = e v := rfl

@[simp] theorem Iso.dual_symm (inv : L → L) (e : G ≃ₗg H) :
    (Iso.dual inv e).symm = Iso.dual inv e.symm := by ext w; rfl

/-- Congruence isomorphism for context plugging `C.plug R M ≃ₗg C'.plug R' M'`. -/
def Iso.plugCongr (eC : C ≃ₗg C') (eM : M ≃ₗg M') {R : Set V} {R' : Set V'}
    (hR : ∀ v : V, v ∈ R ↔ eC v ∈ R') : C.plug R M ≃ₗg C'.plug R' M' :=
  Iso.ofEquiv (eC.toEquiv.sumCongr eM.toEquiv)
    (fun {x y} ↦ by cases x <;> cases y <;> simp [hR])
    (fun x ↦ by cases x <;> simp)

@[simp] theorem Iso.plugCongr_apply_inl (eC : C ≃ₗg C') (eM : M ≃ₗg M') {R : Set V} {R' : Set V'}
    (hR : ∀ v : V, v ∈ R ↔ eC v ∈ R') (v : V) :
    Iso.plugCongr eC eM hR (.inl v) = .inl (eC v) := rfl

@[simp] theorem Iso.plugCongr_apply_inr (eC : C ≃ₗg C') (eM : M ≃ₗg M') {R : Set V} {R' : Set V'}
    (hR : ∀ v : V, v ∈ R ↔ eC v ∈ R') (w : W) :
    Iso.plugCongr eC eM hR (.inr w) = .inr (eM w) := rfl

@[simp] theorem Iso.plugCongr_symm_apply_inl (eC : C ≃ₗg C') (eM : M ≃ₗg M') {R : Set V}
    {R' : Set V'} (hR : ∀ v : V, v ∈ R ↔ eC v ∈ R') (v' : V') :
    (Iso.plugCongr eC eM hR).symm (.inl v') = .inl (eC.symm v') := rfl

@[simp] theorem Iso.plugCongr_symm_apply_inr (eC : C ≃ₗg C') (eM : M ≃ₗg M') {R : Set V}
    {R' : Set V'} (hR : ∀ v : V, v ∈ R ↔ eC v ∈ R') (w' : W') :
    (Iso.plugCongr eC eM hR).symm (.inr w') = .inr (eM.symm w') := rfl

/-- Plugging the empty labeled graph into any context `C` yields a graph isomorphic to `C`. -/
def Iso.plugEmpty (C : LabeledGraph V L) (R : Set V) :
    C.plug R (empty : LabeledGraph PEmpty.{w + 1} L) ≃ₗg C :=
  Iso.ofEquiv (Equiv.sumEmpty V PEmpty.{w + 1})
    (fun {x y} ↦ match x, y with | .inl _, .inl _ => by simp)
    (fun x ↦ match x with | .inl _ => rfl)

@[simp] theorem Iso.plugEmpty_apply_inl (C : LabeledGraph V L) (R : Set V) (v : V) :
    Iso.plugEmpty.{w} C R (.inl v) = v := rfl

@[simp] theorem Iso.plugEmpty_symm_apply (C : LabeledGraph V L) (R : Set V) (v : V) :
    (Iso.plugEmpty.{w} C R).symm v = .inl v := rfl

/-- Congruence isomorphism for modular composition `compose Q H ≃ₗg compose Q' H'`. -/
def Iso.composeCongr {W : I → Type*} {W' : I' → Type*}
    {Q : SimpleGraph I} {Q' : SimpleGraph I'}
    {H : ∀ i : I, LabeledGraph (W i) L} {H' : ∀ i' : I', LabeledGraph (W' i') L}
    (eQ : Q ≃g Q') (eH : ∀ i : I, H i ≃ₗg H' (eQ i)) :
    compose Q H ≃ₗg compose Q' H' :=
  Iso.ofEquiv (Equiv.sigmaCongr eQ.toEquiv (fun i ↦ (eH i).toEquiv))
    (fun {x y} ↦ by
      rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      change (compose Q' H').graph.Adj ⟨eQ i, eH i u⟩ ⟨eQ j, eH j v⟩ ↔ _
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have hij' : eQ i ≠ eQ j := fun h ↦ hij (eQ.injective h)
        simp [hij, hij', eQ.map_adj_iff])
    (fun ⟨i, u⟩ ↦ by
      change (H' (eQ i)).label (eH i u) = (H i).label u
      exact (eH i).map_label u)

@[simp] theorem Iso.composeCongr_apply {W : I → Type*} {W' : I' → Type*}
    {Q : SimpleGraph I} {Q' : SimpleGraph I'}
    {H : ∀ i : I, LabeledGraph (W i) L} {H' : ∀ i' : I', LabeledGraph (W' i') L}
    (eQ : Q ≃g Q') (eH : ∀ i : I, H i ≃ₗg H' (eQ i)) (i : I) (u : W i) :
    Iso.composeCongr eQ eH ⟨i, u⟩ = ⟨eQ i, eH i u⟩ := rfl

@[simp] theorem Iso.composeCongr_symm_apply {W : I → Type*} {W' : I' → Type*}
    {Q : SimpleGraph I} {Q' : SimpleGraph I'}
    {H : ∀ i : I, LabeledGraph (W i) L} {H' : ∀ i' : I', LabeledGraph (W' i') L}
    (eQ : Q ≃g Q') (eH : ∀ i : I, H i ≃ₗg H' (eQ i)) (i' : I') (u' : W' i') :
    (Iso.composeCongr eQ eH).symm ⟨i', u'⟩ =
      ⟨eQ.symm i', (eH (eQ.symm i')).symm ((eQ.apply_symm_apply i').symm ▸ u')⟩ := rfl

/-- Congruence isomorphism for induced labeled subgraphs `G.induce S ≃ₗg H.induce S'`. -/
def Iso.induceCongr (e : G ≃ₗg H) {S : Set V} {S' : Set W}
    (hS : ∀ v : V, v ∈ S ↔ e v ∈ S') : G.induce S ≃ₗg H.induce S' :=
  Iso.ofEquiv (Equiv.subtypeEquiv e.toEquiv hS)
    (fun {u v} ↦ by
      change H.graph.Adj (e u.val) (e v.val) ↔ G.graph.Adj u.val v.val
      exact e.map_adj_iff)
    (fun u ↦ by
      change H.label (e u.val) = G.label u.val
      exact e.map_label u.val)

@[simp] theorem Iso.induceCongr_apply (e : G ≃ₗg H) {S : Set V} {S' : Set W}
    (hS : ∀ v : V, v ∈ S ↔ e v ∈ S') (u : S) :
    (Iso.induceCongr e hS u : W) = e u.val := rfl

@[simp] theorem Iso.induceCongr_symm_apply (e : G ≃ₗg H) {S : Set V} {S' : Set W}
    (hS : ∀ v : V, v ∈ S ↔ e v ∈ S') (w : S') :
    ((Iso.induceCongr e hS).symm w : V) = e.symm w.val := rfl

end AlgebraicIsos

/-! ### Modules and plugging reconstruction -/

section ModularPlugging

variable {I V W L : Type*}

/-- The plugged subgraph `Set.range Sum.inr` is always a module of `(C.plug R M).graph`. -/
theorem isModule_plug_range_inr (C : LabeledGraph V L) (R : Set V) (M : LabeledGraph W L) :
    (C.plug R M).graph.IsModule (Set.range Sum.inr) := by
  rintro (v | w) hx _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
  · simp
  · exact (hx ⟨w, rfl⟩).elim

/-- Every fiber `Set.range (Sigma.mk i)` is a module of `(compose Q H).graph`. -/
theorem isModule_compose_fiber {W : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i : I, LabeledGraph (W i) L) (i : I) :
    (compose Q H).graph.IsModule (Set.range (Sigma.mk i)) :=
  isModule_subst_fiber Q (fun j ↦ (H j).graph) i

/-- Modular plugging reconstruction: for any module `M` of `G.graph`, the labeled graph `G` is
isomorphic to plugging `G.induce M` into `G.induce Mᶜ` along the attachment set of vertices outside
`M` adjacent to every vertex of `M`. -/
noncomputable def plugIsoOfModule (G : LabeledGraph V L) {M : Set V} (hM : G.graph.IsModule M) :
    G ≃ₗg (G.induce Mᶜ).plug {v : ↥Mᶜ | ∀ x ∈ M, G.graph.Adj v.val x} (G.induce M) := by
  classical
  refine Iso.ofEquiv ((Equiv.sumCompl (· ∈ M)).symm.trans (Equiv.sumComm _ _)) ?_ ?_
  · intro u v
    by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
    · simp [Equiv.sumCompl_symm_apply_of_pos, hu, hv]
    · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hu,
        Equiv.sumCompl_symm_apply_of_neg hv, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
        plug_adj_inr_inl, Set.mem_ofPred_eq]
      exact ⟨fun hall ↦ (hall u hu).symm, fun hadj x hx ↦ (hM hv hu hx).mp hadj.symm⟩
    · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hu,
        Equiv.sumCompl_symm_apply_of_pos hv, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
        plug_adj_inl_inr, Set.mem_ofPred_eq]
      exact ⟨fun hall ↦ hall v hv, fun hadj x hx ↦ (hM hu hv hx).mp hadj⟩
    · simp [Equiv.sumCompl_symm_apply_of_neg, hu, hv]
  · intro v
    by_cases hv : v ∈ M
    · simp [Equiv.sumCompl_symm_apply_of_pos, hv]
    · simp [Equiv.sumCompl_symm_apply_of_neg, hv]

/-- Action of `plugIsoOfModule` on a vertex outside the module `M`. -/
theorem plugIsoOfModule_apply_of_not_mem (G : LabeledGraph V L) {M : Set V}
    (hM : G.graph.IsModule M) {v : V} (hv : v ∉ M) :
    plugIsoOfModule G hM v = .inl ⟨v, hv⟩ := by
  classical
  dsimp only [plugIsoOfModule, Iso.ofEquiv]
  simp [Equiv.sumCompl_symm_apply_of_neg hv]

/-- Action of `plugIsoOfModule` on a vertex inside the module `M`. -/
theorem plugIsoOfModule_apply_of_mem (G : LabeledGraph V L) {M : Set V}
    (hM : G.graph.IsModule M) {v : V} (hv : v ∈ M) :
    plugIsoOfModule G hM v = .inr ⟨v, hv⟩ := by
  classical
  dsimp only [plugIsoOfModule, Iso.ofEquiv]
  simp [Equiv.sumCompl_symm_apply_of_pos hv]

@[simp] theorem plugIsoOfModule_symm_apply_inl (G : LabeledGraph V L) {M : Set V}
    (hM : G.graph.IsModule M) (v : ↥Mᶜ) :
    (plugIsoOfModule G hM).symm (.inl v) = v.val := by
  classical
  dsimp only [plugIsoOfModule, Iso.ofEquiv, Iso.symm]
  simp

@[simp] theorem plugIsoOfModule_symm_apply_inr (G : LabeledGraph V L) {M : Set V}
    (hM : G.graph.IsModule M) (v : ↥M) :
    (plugIsoOfModule G hM).symm (.inr v) = v.val := by
  classical
  dsimp only [plugIsoOfModule, Iso.ofEquiv, Iso.symm]
  simp

end ModularPlugging

end LabeledGraph

end SimpleGraph
