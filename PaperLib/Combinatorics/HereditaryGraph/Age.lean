module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import Mathlib.Order.WellQuasiOrder

import PaperLib.Order.WellQuasiOrder.Basic

/-!
# Graph Ages and Labeled Well-Quasi-Ordering of Graph Classes

Foundational infrastructure for ages of possibly infinite simple graphs and $L$-labeled /
$k$-labeled well-quasi-ordering of graph classes:

1. **Graph ages**: `SimpleGraph.age` associates to any simple graph $G$ (on an arbitrary, possibly
   infinite vertex type $W$) the class $\mathrm{Age}(G)$ of all finite simple graphs admitting an
   induced subgraph embedding into $G$. We establish the finite-induced-subgraph isomorphism
   characterization, membership of finite induced subgraphs, isomorphism closure and hereditariness
   of $\mathrm{Age}(G)$, functoriality under host isomorphisms and induced embeddings, and the
   equivalence between induced-$F$-freeness of $\mathrm{Age}(G)$ and of $G$ for finite forbidden
   graphs $F$ (together with a counterexample when finiteness of $F$ is omitted).
2. **Finite $L$-labeled graphs and $k$-well-quasi-ordering**: `SimpleGraph.FinLabeledGraph` bundles
   finite graphs on `Fin card` belonging to a graph class $\mathcal{X}$ together with a vertex
   labeling into $L$, ordered by label-preserving induced subgraph embeddings. We define
   `SimpleGraph.GraphClass.IsInitLabeledWqo`, `SimpleGraph.GraphClass.IsKWqo`, and
   `SimpleGraph.GraphClass.IsTwoWqo`, prove downward monotonicity in the graph class and label
   alphabet, closure under binary class union, the characterization on sequences of graphs over
   arbitrary finite vertex types (for isomorphism-closed classes), anti-wqo sequence criteria, the
   Dickson-based positive benchmark for cliques and independent sets, and the negative benchmark on
   cycles and the class of all graphs.

## Main declarations

- **Graph ages**: `SimpleGraph.age`, `SimpleGraph.age_def`, `SimpleGraph.age_apply`,
  `SimpleGraph.age_iff_nonempty_embedding`, `SimpleGraph.age_iff_exists_finite_induce_iso`,
  `SimpleGraph.induce_mem_age`, `SimpleGraph.induce_finset_mem_age`, `SimpleGraph.self_mem_age`,
  `SimpleGraph.isGraphClass_age`, `SimpleGraph.isHereditaryGraphClass_age`,
  `SimpleGraph.Iso.age_eq`, `SimpleGraph.Embedding.age_subset`,
  `SimpleGraph.IsIndContained.age_subset`, `SimpleGraph.age_compl_iff`,
  `SimpleGraph.age_isInducedSubgraphFree_iff`, `SimpleGraph.age_subset_freeGraphClass_iff`,
  `SimpleGraph.exists_infinite_not_age_isInducedSubgraphFree_iff`.
- **Finite $L$-labeled graphs**: `SimpleGraph.FinLabeledGraph`,
  `SimpleGraph.FinLabeledGraph.mkOfMem`, `SimpleGraph.FinLabeledGraph.graph_mem_class`,
  `SimpleGraph.FinLabeledGraph.instPreorder`, `SimpleGraph.FinLabeledGraph.le_def`,
  `SimpleGraph.FinLabeledGraph.le_iff`, `SimpleGraph.FinLabeledGraph.mapClass`,
  `SimpleGraph.FinLabeledGraph.mapLabel`.
- **$L$-labeled and $k$-labeled well-quasi-ordering**:
  `SimpleGraph.GraphClass.IsInitLabeledWqo`, `SimpleGraph.GraphClass.IsKWqo`,
  `SimpleGraph.GraphClass.IsTwoWqo`, `SimpleGraph.GraphClass.IsInitLabeledWqo.mono_class`,
  `SimpleGraph.GraphClass.IsInitLabeledWqo.of_embedding_label`,
  `SimpleGraph.GraphClass.IsInitLabeledWqo.congr_label`,
  `SimpleGraph.GraphClass.IsInitLabeledWqo.union`, `SimpleGraph.GraphClass.IsKWqo.mono_class`,
  `SimpleGraph.GraphClass.IsKWqo.mono_label`, `SimpleGraph.GraphClass.IsKWqo.union`,
  `SimpleGraph.GraphClass.IsTwoWqo.mono_class`, `SimpleGraph.GraphClass.IsTwoWqo.union`,
  `SimpleGraph.GraphClass.isInitLabeledWqo_iff_forall_seq`,
  `SimpleGraph.GraphClass.not_isInitLabeledWqo_of_seq`,
  `SimpleGraph.GraphClass.not_isTwoWqo_of_seq`.
- **Benchmarks**: `SimpleGraph.GraphClass.isInitLabeledWqo_cliqueOrIndepClass`,
  `SimpleGraph.GraphClass.isKWqo_cliqueOrIndepClass`,
  `SimpleGraph.GraphClass.isTwoWqo_cliqueOrIndepClass`,
  `SimpleGraph.isInducedSubgraphFree_cycleGraph_of_ne`,
  `SimpleGraph.GraphClass.not_isKWqo_one_of_forall_cycleGraph`,
  `SimpleGraph.GraphClass.not_isKWqo_one_univ`, `SimpleGraph.GraphClass.not_isTwoWqo_univ`.

## References

* Robert Brignall, *Hereditary pattern-free classes are not always 2-wqo*, arXiv:2607.22921
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Graph Ages -/

section Age

/-- The **age** $\mathrm{Age}(G)$ of a simple graph `G` (over a possibly infinite vertex type `W`):
the class of all finite simple graphs `H` that embed into `G` as an induced subgraph (`H ⊴ G`). -/
def age {W : Type*} (G : SimpleGraph W) : GraphClass :=
  fun ⦃V : Type⦄ (H : SimpleGraph V) ↦ Finite V ∧ (H ⊴ G)

/-- Definitional unfolding of `SimpleGraph.age`. -/
lemma age_def {W : Type*} (G : SimpleGraph W) :
    G.age = fun ⦃V : Type⦄ (H : SimpleGraph V) ↦ Finite V ∧ (H ⊴ G) := rfl

@[simp, grind =]
lemma age_apply {W : Type*} (G : SimpleGraph W) {V : Type} (H : SimpleGraph V) :
    G.age H ↔ Finite V ∧ (H ⊴ G) := Iff.rfl

/-- A graph `H` on vertex type `V` belongs to `G.age` if and only if `V` is finite and there exists
an induced subgraph embedding `H ↪g G`. -/
lemma age_iff_nonempty_embedding {W : Type*} (G : SimpleGraph W) {V : Type} (H : SimpleGraph V) :
    G.age H ↔ Finite V ∧ Nonempty (H ↪g G) := Iff.rfl

/-- A simple graph `H` belongs to `G.age` if and only if `H` is isomorphic to `G.induce s` for some
finite subset `s` of vertices of `G`. -/
theorem age_iff_exists_finite_induce_iso {W : Type*} (G : SimpleGraph W) {V : Type}
    (H : SimpleGraph V) :
    G.age H ↔ ∃ s : Set W, s.Finite ∧ Nonempty (H ≃g G.induce s) := by
  refine ⟨fun ⟨hfin, ⟨f⟩⟩ ↦ ?_, fun ⟨s, hs, ⟨e⟩⟩ ↦ ?_⟩
  · have : Finite V := hfin
    exact ⟨Set.range f, Set.finite_range f, ⟨f.isoInduceRange⟩⟩
  · have : Finite s := hs.to_subtype
    exact ⟨Finite.of_equiv s e.toEquiv.symm, ⟨(Embedding.induce s).comp e.toEmbedding⟩⟩

/-- For every finite vertex subset `s : Set W`, the induced subgraph `G.induce s` belongs to
`G.age`. -/
theorem induce_mem_age {W : Type} (G : SimpleGraph W) {s : Set W} (hs : s.Finite) :
    G.age (G.induce s) :=
  ⟨hs.to_subtype, ⟨Embedding.induce s⟩⟩

/-- For every finite vertex set `s : Finset W`, the induced subgraph `G.induce (s : Set W)` belongs
to `G.age`. -/
theorem induce_finset_mem_age {W : Type} (G : SimpleGraph W) (s : Finset W) :
    G.age (G.induce (s : Set W)) :=
  G.induce_mem_age s.finite_toSet

/-- Every finite simple graph belongs to its own age. -/
theorem self_mem_age {V : Type} [Finite V] (G : SimpleGraph V) : G.age G :=
  ⟨inferInstance, IsIndContained.refl G⟩

/-- The age `G.age` of any simple graph `G` is closed under graph isomorphism. -/
theorem isGraphClass_age {W : Type*} (G : SimpleGraph W) : IsGraphClass G.age := by
  rw [isGraphClass_def]
  intro V₁ V₂ H₁ H₂ e ⟨hfin, hcont⟩
  have : Finite V₁ := hfin
  exact ⟨Finite.of_equiv V₁ e.toEquiv, e.symm.isIndContained.trans hcont⟩

/-- The age `G.age` of any simple graph `G` is a hereditary graph class. -/
theorem isHereditaryGraphClass_age {W : Type*} (G : SimpleGraph W) :
    IsHereditaryGraphClass G.age := by
  rw [isHereditaryGraphClass_def]
  refine ⟨isGraphClass_age G, fun V H s ⟨hfin, hcont⟩ ↦ ?_⟩
  have : Finite V := hfin
  exact ⟨Subtype.finite, (Embedding.induce s).isIndContained.trans hcont⟩

/-- Isomorphic host graphs have identical ages. -/
theorem Iso.age_eq {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    G₁.age = G₂.age := by
  funext V H
  exact propext ⟨fun ⟨hfin, h⟩ ↦ ⟨hfin, h.trans e.isIndContained⟩,
    fun ⟨hfin, h⟩ ↦ ⟨hfin, h.trans e.symm.isIndContained⟩⟩

/-- An induced embedding `G₁ ↪g G₂` induces an inclusion `G₁.age.Subset G₂.age` of ages. -/
theorem Embedding.age_subset {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (f : G₁ ↪g G₂) : G₁.age.Subset G₂.age := by
  rw [GraphClass.subset_def]
  exact fun _ _ ⟨hfin, h⟩ ↦ ⟨hfin, h.trans f.isIndContained⟩

/-- Induced-subgraph containment `G₁ ⊴ G₂` induces an inclusion `G₁.age.Subset G₂.age` of ages. -/
theorem IsIndContained.age_subset {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (h : G₁ ⊴ G₂) : G₁.age.Subset G₂.age :=
  let ⟨f⟩ := h; f.age_subset

/-- Complementation commutes with membership in `SimpleGraph.age`. -/
@[grind =]
lemma age_compl_iff {W : Type*} (G : SimpleGraph W) {V : Type} (H : SimpleGraph V) :
    Gᶜ.age Hᶜ ↔ G.age H := by
  simp only [age_apply, compl_isIndContained_compl]

/-- For a finite simple graph `F`, every graph in `G.age` is induced-`F`-free if and only if `G`
itself is induced-`F`-free. -/
theorem age_isInducedSubgraphFree_iff {W U : Type*} [Finite U] (G : SimpleGraph W)
    (F : SimpleGraph U) :
    (∀ ⦃V : Type⦄ (H : SimpleGraph V), G.age H → H.IsInducedSubgraphFree F) ↔
      G.IsInducedSubgraphFree F := by
  refine ⟨fun hall ↦ ?_, fun hG _ _ ⟨_, ⟨g⟩⟩ ↦ hG.of_embedding g⟩
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin U
  let H : SimpleGraph (Fin n) := F.comap e.symm
  let eFH : F ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by simp [H] }
  have hmem : G.age H := ⟨inferInstance, ⟨f.comp eFH.symm.toEmbedding⟩⟩
  exact hall H hmem ⟨eFH.toEmbedding⟩

/-- For a family `F` consisting of finite simple graphs, `G.age` is contained in `FreeGraphClass F`
if and only if `G` belongs to `FreeGraphClass F`. -/
theorem age_subset_freeGraphClass_iff {W : Type} (G : SimpleGraph W) (F : GraphClass)
    (hfin : ∀ ⦃U : Type⦄ (P : SimpleGraph U), F P → Finite U) :
    G.age.Subset (FreeGraphClass F) ↔ FreeGraphClass F G := by
  rw [GraphClass.subset_def, freeGraphClass_apply]
  refine ⟨fun h U P hP ↦ ?_, fun hG V H hH ↦ freeGraphClass_apply F H |>.mpr fun U P hP ↦ ?_⟩
  · have : Finite U := hfin P hP
    exact (age_isInducedSubgraphFree_iff G P).mp
      (fun V H hH ↦ (freeGraphClass_apply F H).mp (h H hH) P hP)
  · have : Finite U := hfin P hP
    exact (age_isInducedSubgraphFree_iff G P).mpr (hG P hP) H hH

/-- Sharpness of `[Finite U]` in `SimpleGraph.age_isInducedSubgraphFree_iff`: for the infinite
complete graph $K_{\mathbb{N}}$, every member of its age is induced-$K_{\mathbb{N}}$-free even
though $K_{\mathbb{N}}$ itself is not induced-$K_{\mathbb{N}}$-free. -/
theorem exists_infinite_not_age_isInducedSubgraphFree_iff :
    ∃ (G F : SimpleGraph ℕ),
      (∀ ⦃V : Type⦄ (H : SimpleGraph V), G.age H → H.IsInducedSubgraphFree F) ∧
        ¬ G.IsInducedSubgraphFree F := by
  refine ⟨⊤, ⊤, fun V H ⟨hfin, _⟩ ⟨f⟩ ↦ ?_, fun hfree ↦ hfree (IsIndContained.refl _)⟩
  have : Finite V := hfin
  have : Finite ℕ := Finite.of_injective f f.injective
  exact not_finite ℕ

end Age

/-! ### 2. Finite `L`-Labeled Graphs and `k`-Well-Quasi-Ordering -/

/-- A finite `L`-labeled graph belonging to a graph class `X`, consisting of a vertex count
`card : ℕ`, a graph `graph : labeledGraphsInClass X card` on `Fin card`, and a vertex labeling
`label : Fin card → L`. -/
structure FinLabeledGraph (X : GraphClass) (L : Type*) where
  /-- The number of vertices of the labeled graph. -/
  card : ℕ
  /-- The underlying simple graph on `Fin card` paired with its membership proof in `X`. -/
  graph : labeledGraphsInClass X card
  /-- The vertex-labeling map assigning an element of `L` to each vertex in `Fin card`. -/
  label : Fin card → L

namespace FinLabeledGraph

/-- Underlying graph-class membership `X H.graph.1` for a finite labeled graph `H`. -/
lemma graph_mem_class {X : GraphClass} {L : Type*} (H : FinLabeledGraph X L) : X H.graph.val :=
  mem_labeledGraphsInClass.mp H.graph.property

/-- Construct a finite `L`-labeled member of `X` from a graph `G : SimpleGraph (Fin n)`, a witness
`hG : X G`, and a vertex labeling `c : Fin n → L`. -/
def mkOfMem {X : GraphClass} {L : Type*} {n : ℕ} (G : SimpleGraph (Fin n)) (hG : X G)
    (c : Fin n → L) : FinLabeledGraph X L where
  card := n
  graph := ⟨G, mem_labeledGraphsInClass.mpr hG⟩
  label := c

@[simp, grind =]
lemma mkOfMem_card {X : GraphClass} {L : Type*} {n : ℕ} (G : SimpleGraph (Fin n)) (hG : X G)
    (c : Fin n → L) : (mkOfMem G hG c).card = n := rfl

@[simp, grind =]
lemma mkOfMem_graph_coe {X : GraphClass} {L : Type*} {n : ℕ} (G : SimpleGraph (Fin n)) (hG : X G)
    (c : Fin n → L) : (mkOfMem G hG c).graph.val = G := rfl

@[simp, grind =]
lemma mkOfMem_label {X : GraphClass} {L : Type*} {n : ℕ} (G : SimpleGraph (Fin n)) (hG : X G)
    (c : Fin n → L) (i : Fin n) : (mkOfMem G hG c).label i = c i := rfl

/-- Preorder on `FinLabeledGraph X L` defined by label-preserving induced subgraph embeddings. -/
instance instPreorder {X : GraphClass} {L : Type*} : Preorder (FinLabeledGraph X L) where
  le H₁ H₂ := ∃ f : H₁.graph.val ↪g H₂.graph.val, ∀ i : Fin H₁.card, H₂.label (f i) = H₁.label i
  le_refl H := ⟨Embedding.refl, fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦
    ⟨g.comp f, fun i ↦ (hg (f i)).trans (hf i)⟩

/-- Definitional characterization of `≤` on `FinLabeledGraph X L`. -/
lemma le_def {X : GraphClass} {L : Type*} (H₁ H₂ : FinLabeledGraph X L) :
    H₁ ≤ H₂ ↔ ∃ f : H₁.graph.val ↪g H₂.graph.val, ∀ i : Fin H₁.card, H₂.label (f i) = H₁.label i :=
  Iff.rfl

/-- Characterization of `H₁ ≤ H₂` on `FinLabeledGraph X L` via label-preserving induced
embeddings. -/
@[grind =]
theorem le_iff {X : GraphClass} {L : Type*} {H₁ H₂ : FinLabeledGraph X L} :
    H₁ ≤ H₂ ↔ ∃ f : H₁.graph.val ↪g H₂.graph.val, ∀ i : Fin H₁.card, H₂.label (f i) = H₁.label i :=
  Iff.rfl

/-- Order embedding `FinLabeledGraph X L ↪o FinLabeledGraph Y L` induced by an inclusion
`X.Subset Y` of graph classes. -/
def mapClass {X Y : GraphClass} {L : Type*} (hXY : X.Subset Y) :
    FinLabeledGraph X L ↪o FinLabeledGraph Y L where
  toFun H := mkOfMem H.graph.val ((GraphClass.subset_def X Y).mp hXY H.graph.val H.graph_mem_class)
    H.label
  inj' H₁ H₂ h := by
    cases H₁ with | mk n₁ g₁ c₁ =>
    cases H₂ with | mk n₂ g₂ c₂ =>
    dsimp only [mkOfMem] at h
    injection h with hn hg hc
    subst hn
    have hg_eq : (⟨g₁.val, _⟩ : labeledGraphsInClass Y n₁) = ⟨g₂.val, _⟩ := eq_of_heq hg
    have hg' : g₁ = g₂ := Subtype.ext (Subtype.mk.inj hg_eq)
    subst hg'
    have hc' : c₁ = c₂ := eq_of_heq hc
    subst hc'
    rfl
  map_rel_iff' := Iff.rfl

/-- Order embedding `FinLabeledGraph X L₁ ↪o FinLabeledGraph X L₂` induced by an injective map
`ι : L₁ ↪ L₂` on vertex labels. -/
def mapLabel {X : GraphClass} {L₁ L₂ : Type*} (ι : L₁ ↪ L₂) :
    FinLabeledGraph X L₁ ↪o FinLabeledGraph X L₂ where
  toFun H := ⟨H.card, H.graph, ι ∘ H.label⟩
  inj' H₁ H₂ h := by
    cases H₁ with | mk n₁ g₁ c₁ =>
    cases H₂ with | mk n₂ g₂ c₂ =>
    dsimp only at h
    injection h with hn hg hc
    subst hn
    have hg' : g₁ = g₂ := eq_of_heq hg
    subst hg'
    have hc' : ι ∘ c₁ = ι ∘ c₂ := eq_of_heq hc
    have hc'' : c₁ = c₂ := funext fun i ↦ ι.injective (congrFun hc' i)
    subst hc''
    rfl
  map_rel_iff' {H₁ H₂} := by
    change (∃ f : H₁.graph.val ↪g H₂.graph.val, ∀ i : Fin H₁.card,
      ι (H₂.label (f i)) = ι (H₁.label i)) ↔ H₁ ≤ H₂
    simp only [le_iff, ι.injective.eq_iff]

end FinLabeledGraph

namespace GraphClass

/-- A graph class `X` is **`L`-init-well-quasi-ordered** if `FinLabeledGraph X L` is
well-quasi-ordered under label-preserving induced subgraph embeddings. -/
def IsInitLabeledWqo (X : GraphClass) (L : Type*) : Prop :=
  WellQuasiOrderedLE (FinLabeledGraph X L)

/-- Definitional unfolding of `GraphClass.IsInitLabeledWqo`. -/
lemma isInitLabeledWqo_def (X : GraphClass) (L : Type*) :
    X.IsInitLabeledWqo L ↔ WellQuasiOrderedLE (FinLabeledGraph X L) := Iff.rfl

/-- Characterization of `GraphClass.IsInitLabeledWqo` via `WellQuasiOrderedLE`. -/
@[grind =]
lemma isInitLabeledWqo_iff {X : GraphClass} {L : Type*} :
    X.IsInitLabeledWqo L ↔ WellQuasiOrderedLE (FinLabeledGraph X L) := Iff.rfl

/-- For `k : ℕ`, a graph class `X` is **`k`-well-quasi-ordered** ($k$-wqo) if it is
`(Fin k)`-init-well-quasi-ordered. -/
def IsKWqo (X : GraphClass) (k : ℕ) : Prop :=
  X.IsInitLabeledWqo (Fin k)

/-- Definitional unfolding of `GraphClass.IsKWqo`. -/
lemma isKWqo_def (X : GraphClass) (k : ℕ) :
    X.IsKWqo k ↔ X.IsInitLabeledWqo (Fin k) := Iff.rfl

/-- Characterization of `GraphClass.IsKWqo` in terms of `GraphClass.IsInitLabeledWqo`. -/
@[grind =]
lemma isKWqo_iff {X : GraphClass} {k : ℕ} :
    X.IsKWqo k ↔ X.IsInitLabeledWqo (Fin k) := Iff.rfl

/-- A graph class `X` is **`2`-well-quasi-ordered** ($2$-wqo) if it is $k$-wqo for $k = 2$. -/
def IsTwoWqo (X : GraphClass) : Prop :=
  X.IsKWqo 2

/-- Definitional unfolding of `GraphClass.IsTwoWqo`. -/
lemma isTwoWqo_def (X : GraphClass) :
    X.IsTwoWqo ↔ X.IsKWqo 2 := Iff.rfl

/-- Characterization of `GraphClass.IsTwoWqo` as `IsKWqo 2`. -/
@[grind =]
lemma isTwoWqo_iff {X : GraphClass} :
    X.IsTwoWqo ↔ X.IsKWqo 2 := Iff.rfl

/-- `L`-init-well-quasi-ordering is downward closed under inclusion of graph classes. -/
theorem IsInitLabeledWqo.mono_class {X Y : GraphClass} {L : Type*} (hXY : X.Subset Y)
    (hY : Y.IsInitLabeledWqo L) : X.IsInitLabeledWqo L := by
  have : WellQuasiOrderedLE (FinLabeledGraph Y L) := hY
  exact (FinLabeledGraph.mapClass hXY).wellQuasiOrderedLE

/-- `L`-init-well-quasi-ordering pulls back along any injection `L₁ ↪ L₂` of label alphabets. -/
theorem IsInitLabeledWqo.of_embedding_label {X : GraphClass} {L₁ L₂ : Type*} (ι : L₁ ↪ L₂)
    (h : X.IsInitLabeledWqo L₂) : X.IsInitLabeledWqo L₁ := by
  have : WellQuasiOrderedLE (FinLabeledGraph X L₂) := h
  exact (FinLabeledGraph.mapLabel ι).wellQuasiOrderedLE

/-- Bijections between label alphabets preserve and reflect `IsInitLabeledWqo`. -/
theorem IsInitLabeledWqo.congr_label {X : GraphClass} {L₁ L₂ : Type*} (e : L₁ ≃ L₂) :
    X.IsInitLabeledWqo L₁ ↔ X.IsInitLabeledWqo L₂ :=
  ⟨of_embedding_label e.symm.toEmbedding, of_embedding_label e.toEmbedding⟩

/-- The union of two `L`-init-well-quasi-ordered graph classes is `L`-init-well-quasi-ordered. -/
theorem IsInitLabeledWqo.union {X Y : GraphClass} {L : Type*} (hX : X.IsInitLabeledWqo L)
    (hY : Y.IsInitLabeledWqo L) : (X.union Y).IsInitLabeledWqo L := by
  have : WellQuasiOrderedLE (FinLabeledGraph X L) := hX
  have : WellQuasiOrderedLE (FinLabeledGraph Y L) := hY
  let φ : FinLabeledGraph X L ⊕ FinLabeledGraph Y L → FinLabeledGraph (X.union Y) L :=
    Sum.elim (FinLabeledGraph.mapClass (subset_union_left X Y))
      (FinLabeledGraph.mapClass (subset_union_right X Y))
  have hmono : Monotone φ := by
    rintro _ _ (hab | hab)
    · exact (FinLabeledGraph.mapClass (subset_union_left X Y)).monotone hab
    · exact (FinLabeledGraph.mapClass (subset_union_right X Y)).monotone hab
  have hsurj : Function.Surjective φ := fun H ↦ by
    rcases H with ⟨n, ⟨G, hG⟩, c⟩
    rcases (union_apply X Y G).mp (mem_labeledGraphsInClass.mp hG) with hGX | hGY
    · exact ⟨Sum.inl (FinLabeledGraph.mkOfMem G hGX c), rfl⟩
    · exact ⟨Sum.inr (FinLabeledGraph.mkOfMem G hGY c), rfl⟩
  exact hmono.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective hsurj

/-- `k`-well-quasi-ordering is downward closed under inclusion of graph classes. -/
theorem IsKWqo.mono_class {X Y : GraphClass} {k : ℕ} (hXY : X.Subset Y) (hY : Y.IsKWqo k) :
    X.IsKWqo k :=
  IsInitLabeledWqo.mono_class hXY hY

/-- `k`-well-quasi-ordering is monotone downward in the number `k` of available labels. -/
theorem IsKWqo.mono_label {X : GraphClass} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : X.IsKWqo k₂) :
    X.IsKWqo k₁ :=
  IsInitLabeledWqo.of_embedding_label ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ h

/-- The union of two `k`-well-quasi-ordered graph classes is `k`-well-quasi-ordered. -/
theorem IsKWqo.union {X Y : GraphClass} {k : ℕ} (hX : X.IsKWqo k) (hY : Y.IsKWqo k) :
    (X.union Y).IsKWqo k :=
  IsInitLabeledWqo.union hX hY

/-- `2`-well-quasi-ordering is downward closed under inclusion of graph classes. -/
theorem IsTwoWqo.mono_class {X Y : GraphClass} (hXY : X.Subset Y) (hY : Y.IsTwoWqo) :
    X.IsTwoWqo :=
  IsKWqo.mono_class hXY hY

/-- The union of two `2`-well-quasi-ordered graph classes is `2`-well-quasi-ordered. -/
theorem IsTwoWqo.union {X Y : GraphClass} (hX : X.IsTwoWqo) (hY : Y.IsTwoWqo) :
    (X.union Y).IsTwoWqo :=
  IsKWqo.union hX hY

/-- For an isomorphism-closed graph class `X`, `X` is `L`-init-well-quasi-ordered if and only if
every sequence of finite graphs in `X` over arbitrary `Type`-level vertex sets equipped with
`L`-labelings admits indices `i < j` and a label-preserving induced subgraph embedding
`G i ↪g G j`. -/
theorem isInitLabeledWqo_iff_forall_seq {X : GraphClass} (hX : IsGraphClass X) (L : Type*) :
    X.IsInitLabeledWqo L ↔
      ∀ (V : ℕ → Type), (∀ n, Finite (V n)) → ∀ (G : ∀ n, SimpleGraph (V n)),
        (∀ n, X (G n)) → ∀ (c : ∀ n, V n → L),
        ∃ i j : ℕ, i < j ∧ ∃ f : G i ↪g G j, ∀ v : V i, c j (f v) = c i v := by
  rw [isInitLabeledWqo_iff, Order.wellQuasiOrderedLE_iff_forall_isGoodSeq]
  refine ⟨fun hwqo V hfin G hG c ↦ ?_, fun hseq seq ↦ ?_⟩
  · have hex (n : ℕ) : ∃ m : ℕ, Nonempty (V n ≃ Fin m) :=
      @Finite.exists_equiv_fin (V n) (hfin n)
    let m (n : ℕ) : ℕ := (hex n).choose
    let e (n : ℕ) : V n ≃ Fin (m n) := (hex n).choose_spec.some
    let G' (n : ℕ) : SimpleGraph (Fin (m n)) := (G n).comap (e n).symm
    let iso (n : ℕ) : G n ≃g G' n :=
      { toEquiv := e n
        map_rel_iff' := fun {u v} ↦ by simp [G'] }
    let seq (n : ℕ) : FinLabeledGraph X L :=
      FinLabeledGraph.mkOfMem (G' n) (hX.of_iso (iso n) (hG n)) (fun k ↦ c n ((e n).symm k))
    obtain ⟨i, j, hij, f', hf'⟩ := hwqo seq
    refine ⟨i, j, hij, (iso j).symm.toEmbedding.comp (f'.comp (iso i).toEmbedding), fun v ↦ ?_⟩
    have hlabel : c j ((e j).symm (f' (e i v))) = c i ((e i).symm (e i v)) := hf' (e i v)
    rw [Equiv.symm_apply_apply] at hlabel
    exact hlabel
  · exact hseq (fun n ↦ Fin (seq n).card) (fun _ ↦ inferInstance) (fun n ↦ (seq n).graph.val)
      (fun n ↦ (seq n).graph_mem_class) (fun n ↦ (seq n).label)

/-- Anti-wqo sequence criterion: if an isomorphism-closed graph class `X` contains a sequence of
finite `L`-labeled graphs admitting no label-preserving induced embedding from an earlier member
into a later member, then `X` is not `L`-init-well-quasi-ordered. -/
theorem not_isInitLabeledWqo_of_seq {X : GraphClass} {L : Type*} (hX : IsGraphClass X)
    (V : ℕ → Type) [∀ n, Finite (V n)] (G : ∀ n, SimpleGraph (V n)) (hG : ∀ n, X (G n))
    (c : ∀ n, V n → L)
    (hbad : ∀ i j : ℕ, i < j → ∀ f : G i ↪g G j, ¬ ∀ v : V i, c j (f v) = c i v) :
    ¬ X.IsInitLabeledWqo L := by
  intro hwqo
  obtain ⟨i, j, hij, f, hf⟩ :=
    (isInitLabeledWqo_iff_forall_seq hX L).mp hwqo V (fun _ ↦ inferInstance) G hG c
  exact hbad i j hij f hf

/-- Anti-`2`-wqo sequence criterion: if an isomorphism-closed graph class `X` contains a sequence
of finite `(Fin 2)`-labeled graphs admitting no label-preserving induced embedding from an earlier
member into a later member, then `X` is not `2`-well-quasi-ordered. -/
theorem not_isTwoWqo_of_seq {X : GraphClass} (hX : IsGraphClass X)
    (V : ℕ → Type) [∀ n, Finite (V n)] (G : ∀ n, SimpleGraph (V n)) (hG : ∀ n, X (G n))
    (c : ∀ n, V n → Fin 2)
    (hbad : ∀ i j : ℕ, i < j → ∀ f : G i ↪g G j, ¬ ∀ v : V i, c j (f v) = c i v) :
    ¬ X.IsTwoWqo :=
  not_isInitLabeledWqo_of_seq hX V G hG c hbad

/-! ### 3. Positive and Negative Well-Quasi-Ordering Benchmarks -/

private lemma exists_label_preserving_embedding_of_fiber_card_le {L : Type*} {m n : ℕ}
    (c₁ : Fin m → L) (c₂ : Fin n → L) [DecidableEq L]
    (hcard : ∀ ℓ : L,
      (Finset.univ.filter (fun u : Fin m ↦ c₁ u = ℓ)).card ≤
        (Finset.univ.filter (fun v : Fin n ↦ c₂ v = ℓ)).card) :
    ∃ φ : Fin m ↪ Fin n, ∀ u : Fin m, c₂ (φ u) = c₁ u := by
  have hfib (ℓ : L) : ∃ g : {u : Fin m // c₁ u = ℓ} ↪ {v : Fin n // c₂ v = ℓ}, True := by
    have hle : Fintype.card {u : Fin m // c₁ u = ℓ} ≤ Fintype.card {v : Fin n // c₂ v = ℓ} := by
      simpa only [Fintype.card_subtype] using hcard ℓ
    exact ⟨(Fintype.equivFin _).toEmbedding.trans
      ((⟨Fin.castLE hle, Fin.castLE_injective hle⟩ : Fin _ ↪ Fin _).trans
        (Fintype.equivFin _).symm.toEmbedding), trivial⟩
  choose g _ using hfib
  let φ : Fin m ↪ Fin n :=
    (Equiv.sigmaFiberEquiv c₁).symm.toEmbedding.trans
      ((Function.Embedding.sigmaMap (Function.Embedding.refl L) g).trans
        (Equiv.sigmaFiberEquiv c₂).toEmbedding)
  exact ⟨φ, fun u ↦ (g (c₁ u) ⟨u, rfl⟩).property⟩

/-- For every finite label type `L`, the hereditary class `cliqueOrIndepClass` of complete and
edgeless graphs is `L`-init-well-quasi-ordered. -/
theorem isInitLabeledWqo_cliqueOrIndepClass (L : Type*) [Finite L] :
    cliqueOrIndepClass.IsInitLabeledWqo L := by
  classical
  rw [isInitLabeledWqo_iff, Order.wellQuasiOrderedLE_iff_forall_isGoodSeq]
  intro seq
  let code (n : ℕ) : Bool × (L → ℕ) :=
    (decide ((seq n).graph.val = ⊤),
      fun ℓ ↦ (Finset.univ.filter (fun u : Fin (seq n).card ↦ (seq n).label u = ℓ)).card)
  obtain ⟨i, j, hij, htag, hcnt⟩ := Order.exists_lt_fst_eq_and_snd_le_of_finite code
  obtain ⟨φ, hφ⟩ := exists_label_preserving_embedding_of_fiber_card_le
    (seq i).label (seq j).label hcnt
  refine ⟨i, j, hij, ?_⟩
  by_cases htop : (seq i).graph.val = ⊤
  · have htop_j : (seq j).graph.val = ⊤ :=
      of_decide_eq_true (htag.symm.trans (decide_eq_true htop))
    refine ⟨⟨φ, fun {u v} ↦ ?_⟩, hφ⟩
    rw [htop, htop_j, top_adj, top_adj, φ.injective.ne_iff]
  · have hnot_j : (seq j).graph.val ≠ ⊤ := fun hj ↦
      htop (of_decide_eq_true (htag.trans (decide_eq_true hj)))
    have hbot_i : (seq i).graph.val = ⊥ :=
      ((cliqueOrIndepClass_apply _).mp (seq i).graph_mem_class).resolve_left htop
    have hbot_j : (seq j).graph.val = ⊥ :=
      ((cliqueOrIndepClass_apply _).mp (seq j).graph_mem_class).resolve_left hnot_j
    refine ⟨⟨φ, fun {u v} ↦ ?_⟩, hφ⟩
    rw [hbot_i, hbot_j, bot_adj, bot_adj]

/-- For every `k : ℕ`, the class `cliqueOrIndepClass` of complete and edgeless graphs is `k`-wqo. -/
theorem isKWqo_cliqueOrIndepClass (k : ℕ) : cliqueOrIndepClass.IsKWqo k :=
  isInitLabeledWqo_cliqueOrIndepClass (Fin k)

/-- The class `cliqueOrIndepClass` of complete and edgeless graphs is `2`-well-quasi-ordered. -/
theorem isTwoWqo_cliqueOrIndepClass : cliqueOrIndepClass.IsTwoWqo :=
  isKWqo_cliqueOrIndepClass 2

end GraphClass

/-- Distinct cycles of length at least `3` do not embed into one another as induced subgraphs:
for `m ≠ n`, `cycleGraph (n + 3)` is induced-`cycleGraph (m + 3)`-free. -/
theorem isInducedSubgraphFree_cycleGraph_of_ne {m n : ℕ} (hmn : m ≠ n) :
    (cycleGraph (n + 3)).IsInducedSubgraphFree (cycleGraph (m + 3)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hstep (x : Fin (n + 3)) (hx : x ∈ Set.range f) : x + 1 ∈ Set.range f := by
      rcases hx with ⟨u, rfl⟩
      have hadj_sub : (cycleGraph (m + 3)).Adj u (u - 1) := by simp [cycleGraph_adj]
      have hadj_add : (cycleGraph (m + 3)).Adj u (u + 1) := by simp [cycleGraph_adj]
      have hne_u : u - 1 ≠ u + 1 := by
        have hdeg : (cycleGraph (m + 3)).degree u = 2 := cycleGraph_degree_three_le
        rw [cycleGraph_degree_two_le] at hdeg
        intro heq
        rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hdeg
        omega
      have hmem1 : f (u - 1) ∈ (cycleGraph (n + 3)).neighborSet (f u) :=
        f.map_rel_iff.mpr hadj_sub
      have hmem2 : f (u + 1) ∈ (cycleGraph (n + 3)).neighborSet (f u) :=
        f.map_rel_iff.mpr hadj_add
      rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1 hmem2
      have hne_f : f (u - 1) ≠ f (u + 1) := f.injective.ne hne_u
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_f
      · exact ⟨u + 1, h2⟩
      · exact ⟨u - 1, h1⟩
      · exact absurd (h1.trans h2.symm) hne_f
    have hiter (k : ℕ) (hk : k < n + 3) : f 0 + ⟨k, hk⟩ ∈ Set.range f := by
      induction k with
      | zero =>
        have h0 : (⟨0, hk⟩ : Fin (n + 3)) = 0 := rfl
        simp [h0]
      | succ k ih =>
        have hk' : k < n + 3 := Nat.lt_of_succ_lt hk
        have hsucc : f 0 + (⟨k + 1, hk⟩ : Fin (n + 3)) = (f 0 + ⟨k, hk'⟩) + 1 := by
          rw [add_assoc]
          congr 1
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt hk]
        rw [hsucc]
        exact hstep _ (ih hk')
    have hsurj : Function.Surjective f := fun y ↦ by
      have hy := hiter (y - f 0).val (y - f 0).isLt
      simpa [add_sub_cancel] using hy
    have hcard := Fintype.card_le_of_surjective f hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  · exact hmn rfl
  · have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard
    omega

namespace GraphClass

/-- Any graph class containing all cycles `cycleGraph (n + 3)` ($n \in \mathbb{N}$) fails to be
`1`-well-quasi-ordered. -/
theorem not_isKWqo_one_of_forall_cycleGraph {X : GraphClass}
    (hcyc : ∀ n : ℕ, X (cycleGraph (n + 3))) : ¬ X.IsKWqo 1 := by
  rw [isKWqo_iff, isInitLabeledWqo_iff, Order.wellQuasiOrderedLE_iff_forall_isGoodSeq]
  intro hwqo
  let seq (n : ℕ) : FinLabeledGraph X (Fin 1) :=
    FinLabeledGraph.mkOfMem (cycleGraph (n + 3)) (hcyc n) (fun _ ↦ 0)
  obtain ⟨i, j, hij, f, _⟩ := hwqo seq
  exact isInducedSubgraphFree_cycleGraph_of_ne (Nat.ne_of_lt hij) ⟨f⟩

/-- The universal graph class `(fun ⦃_⦄ _ ↦ True)` is not `1`-well-quasi-ordered (witnessed by the
antichain of cycles `cycleGraph (n + 3)`). -/
theorem not_isKWqo_one_univ : ¬ IsKWqo (fun ⦃_⦄ _ ↦ True) 1 :=
  not_isKWqo_one_of_forall_cycleGraph (X := fun ⦃_⦄ _ ↦ True) fun _ ↦ trivial

/-- The universal graph class `(fun ⦃_⦄ _ ↦ True)` is not `2`-well-quasi-ordered. -/
theorem not_isTwoWqo_univ : ¬ IsTwoWqo (fun ⦃_⦄ _ ↦ True) :=
  fun h ↦ not_isKWqo_one_univ (IsKWqo.mono_label (k₁ := 1) (by decide) h)

end GraphClass

end SimpleGraph
