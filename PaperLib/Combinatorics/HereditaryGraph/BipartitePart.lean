module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Bipartite Graphs with Distinguished Parts

Foundational Layer 3 library for bipartite graphs $G = (A, B, \mathcal{E})$ equipped with a
distinguished top part $A$, bottom part $B$, and edge set $\mathcal{E} \subseteq A \times B$,
together with part-preserving induced subgraph embeddings, canonical matching and oriented-star
families, neighborhood-difference characterizations, and joined/co-joined vertex-subset pairs.

## Main declarations

- `BipartiteGraph`: structure for bipartite graphs with distinguished parts, with `Adj`, `ofAdj`,
  `emptyGraph`, `completeGraph`, `compl`, `swap`, `induce`, `comap`, `betweenParts`,
  `toSimpleGraph`, `disjUnion`, `multiple`, `topNeighborSet`, and `botNeighborSet`.
- `BipartiteGraph.Embedding`, `BipartiteGraph.Iso`: part-preserving induced embeddings and
  isomorphisms, with functorial bridges `Embedding.toSimpleGraph` and `Iso.toSimpleGraph`.
- `BipartiteGraph.IsInducedSubgraph`, `BipartiteGraph.IsInducedSubgraphFree`: part-preserving
  induced subgraph containment and freeness, closed under complementation, part transposition,
  induced subgraphs, and isomorphisms.
- `BipartiteGraph.matching`, `BipartiteGraph.coMatching`, `BipartiteGraph.lambdaStar`,
  `BipartiteGraph.upsilonStar`, `BipartiteGraph.nLambda`, `BipartiteGraph.nUpsilon`: canonical
  matchings, co-matchings, and oriented stars, with swap isomorphisms, $n\Lambda_1 \cong n K_2$,
  $n\varUpsilon_1 \cong n K_2$, and monotonicity embeddings.
- `BipartiteGraph.isInducedSubgraphFree_nLambda_two_iff`,
  `BipartiteGraph.isInducedSubgraphFree_nUpsilon_two_iff`,
  `BipartiteGraph.isInducedSubgraphFree_nLambda_two_two_mul_sub_one_iff`,
  `BipartiteGraph.isInducedSubgraphFree_nUpsilon_two_two_mul_sub_one_iff`,
  `BipartiteGraph.isInducedSubgraphFree_matching_two_iff`: neighborhood-difference
  characterizations of $2\Lambda_s$-free, $2\varUpsilon_s$-free, and $2 K_2$-free (chain)
  bipartite graphs.
- `BipartiteGraph.IsJoined`, `BipartiteGraph.IsCojoined`: complete and anticomplete bipartite pairs
  with complement/swap dualities and non-vacuity witnesses on `matching 2`, `coMatching 2`, and
  `nLambda 2 2`.
-/

@[expose] public section

/-- A bipartite graph $G = (A, B, \mathcal{E})$ with a distinguished top part $A$, bottom part $B$,
and edge set $\mathcal{E} \subseteq A \times B$. -/
@[ext]
structure BipartiteGraph (A B : Type*) where
  /-- The set of edges $\mathcal{E} \subseteq A \times B$ between the top part $A$ and the bottom
  part $B$. -/
  edgeSet : Set (A × B)

namespace BipartiteGraph

section Basic

variable {A B A₁ B₁ A₂ B₂ : Type*}

/-- Two vertices `a : A` (in the top part) and `b : B` (in the bottom part) are adjacent in a
bipartite graph `G` if `(a, b) ∈ G.edgeSet`. -/
def Adj (G : BipartiteGraph A B) (a : A) (b : B) : Prop := (a, b) ∈ G.edgeSet

@[simp, grind =] lemma mem_edgeSet_iff (G : BipartiteGraph A B) (a : A) (b : B) :
    (a, b) ∈ G.edgeSet ↔ G.Adj a b := Iff.rfl

/-- Two bipartite graphs on the same top and bottom parts are equal if they have the same
adjacency relation. -/
lemma ext_adj {G H : BipartiteGraph A B} (h : ∀ a b, G.Adj a b ↔ H.Adj a b) : G = H := by
  ext ⟨a, b⟩
  exact h a b

/-- Construct a bipartite graph on parts `A` and `B` from an adjacency relation `A → B → Prop`. -/
def ofAdj (adj : A → B → Prop) : BipartiteGraph A B where
  edgeSet := {p : A × B | adj p.1 p.2}

@[simp, grind =] lemma ofAdj_adj (adj : A → B → Prop) (a : A) (b : B) :
    (ofAdj adj).Adj a b ↔ adj a b := Iff.rfl

/-- Decidable adjacency for a bipartite graph constructed via `BipartiteGraph.ofAdj`. -/
instance instDecidableRelOfAdj (adj : A → B → Prop) [DecidableRel adj] :
    DecidableRel (ofAdj adj).Adj := fun a b ↦ ‹DecidableRel adj› a b

/-- The empty (edgeless) bipartite graph on parts `A` and `B`. -/
def emptyGraph (A B : Type*) : BipartiteGraph A B := ofAdj (fun _ _ ↦ False)

/-- The complete bipartite graph on parts `A` and `B` in which every `a : A` is adjacent to every
`b : B`. -/
def completeGraph (A B : Type*) : BipartiteGraph A B := ofAdj (fun _ _ ↦ True)

@[simp] lemma not_emptyGraph_adj (a : A) (b : B) : ¬ (emptyGraph A B).Adj a b := id

@[simp] lemma completeGraph_adj (a : A) (b : B) : (completeGraph A B).Adj a b := trivial

/-- The bipartite complement $\overline{G}^{\mathrm{bip}} = (A, B, (A \times B) \setminus
\mathcal{E})$ of a bipartite graph $G = (A, B, \mathcal{E})$. -/
def compl (G : BipartiteGraph A B) : BipartiteGraph A B := ofAdj (fun a b ↦ ¬ G.Adj a b)

/-- Decidable adjacency on the bipartite complement `G.compl`. -/
instance instDecidableRelCompl (G : BipartiteGraph A B) [DecidableRel G.Adj] :
    DecidableRel G.compl.Adj := fun _ _ ↦ instDecidableNot

@[simp, grind =] lemma compl_adj (G : BipartiteGraph A B) (a : A) (b : B) :
    G.compl.Adj a b ↔ ¬ G.Adj a b := Iff.rfl

@[simp] lemma compl_compl (G : BipartiteGraph A B) : G.compl.compl = G :=
  ext_adj (fun _ _ ↦ by simp)

@[simp] lemma compl_emptyGraph : (emptyGraph A B).compl = completeGraph A B :=
  ext_adj (fun _ _ ↦ by simp)

@[simp] lemma compl_completeGraph : (completeGraph A B).compl = emptyGraph A B :=
  ext_adj (fun _ _ ↦ by simp)

/-- The dual bipartite graph $G^{\mathrm{swap}} = (B, A, \mathcal{E}^{-1})$ obtained by swapping the
top part $A$ and the bottom part $B$. -/
def swap (G : BipartiteGraph A B) : BipartiteGraph B A := ofAdj (fun b a ↦ G.Adj a b)

/-- Decidable adjacency on the transposed bipartite graph `G.swap`. -/
instance instDecidableRelSwap (G : BipartiteGraph A B) [DecidableRel G.Adj] :
    DecidableRel G.swap.Adj := fun b a ↦ ‹DecidableRel G.Adj› a b

@[simp, grind =] lemma swap_adj (G : BipartiteGraph A B) (b : B) (a : A) :
    G.swap.Adj b a ↔ G.Adj a b := Iff.rfl

@[simp] lemma swap_swap (G : BipartiteGraph A B) : G.swap.swap = G := rfl

@[simp] lemma swap_compl (G : BipartiteGraph A B) : G.compl.swap = G.swap.compl := rfl

@[simp] lemma swap_emptyGraph : (emptyGraph A B).swap = emptyGraph B A := rfl

@[simp] lemma swap_completeGraph : (completeGraph A B).swap = completeGraph B A := rfl

/-- The induced bipartite subgraph $G[A', B'] = (A', B', \mathcal{E} \cap (A' \times B'))$ on vertex
subsets $A' \subseteq A$ and $B' \subseteq B$. -/
def induce (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) : BipartiteGraph A' B' :=
  ofAdj (fun a b ↦ G.Adj a.val b.val)

@[simp, grind =] lemma induce_adj (G : BipartiteGraph A B) (A' : Set A) (B' : Set B)
    (a : A') (b : B') : (G.induce A' B').Adj a b ↔ G.Adj a.val b.val := Iff.rfl

@[simp] lemma induce_compl (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.compl.induce A' B' = (G.induce A' B').compl := rfl

@[simp] lemma induce_swap (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.swap.induce B' A' = (G.induce A' B').swap := rfl

/-- Pullback of a bipartite graph $G = (A_2, B_2, \mathcal{E})$ along maps $f : A_1 \to A_2$ and
$g : B_1 \to B_2$. -/
def comap (G : BipartiteGraph A₂ B₂) (f : A₁ → A₂) (g : B₁ → B₂) : BipartiteGraph A₁ B₁ :=
  ofAdj (fun a b ↦ G.Adj (f a) (g b))

@[simp, grind =] lemma comap_adj (G : BipartiteGraph A₂ B₂) (f : A₁ → A₂) (g : B₁ → B₂)
    (a : A₁) (b : B₁) : (G.comap f g).Adj a b ↔ G.Adj (f a) (g b) := Iff.rfl

@[simp] lemma comap_compl (G : BipartiteGraph A₂ B₂) (f : A₁ → A₂) (g : B₁ → B₂) :
    G.compl.comap f g = (G.comap f g).compl := rfl

@[simp] lemma comap_swap (G : BipartiteGraph A₂ B₂) (f : A₁ → A₂) (g : B₁ → B₂) :
    G.swap.comap g f = (G.comap f g).swap := rfl

/-- Given a simple graph $G$ on vertex type $V$ and two subsets $A, B \subseteq V$,
`BipartiteGraph.betweenParts G A B` is the bipartite graph $(A, B, \mathcal{E})$ whose edges are the
pairs $(a, b) \in A \times B$ adjacent in $G$. -/
def betweenParts {V : Type*} (G : SimpleGraph V) (A B : Set V) : BipartiteGraph A B :=
  ofAdj (fun a b ↦ G.Adj a.val b.val)

@[simp, grind =] lemma betweenParts_adj {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (a : A) (b : B) : (betweenParts G A B).Adj a b ↔ G.Adj a.val b.val := Iff.rfl

@[simp] lemma betweenParts_swap {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (betweenParts G A B).swap = betweenParts G B A := ext_adj (fun _ _ ↦ G.adj_comm _ _)

/-- When $A$ and $B$ are disjoint vertex subsets of $G$, the bipartite graph induced between $A$ and
$B$ in the complement graph $G^c$ is the bipartite complement of `betweenParts G A B`. -/
lemma betweenParts_compl {V : Type*} (G : SimpleGraph V) {A B : Set V} (hAB : Disjoint A B) :
    betweenParts Gᶜ A B = (betweenParts G A B).compl := by
  refine ext_adj (fun a b ↦ ?_)
  simp only [betweenParts_adj, SimpleGraph.compl_adj, compl_adj, ne_eq, and_iff_right_iff_imp]
  intro _ heq
  exact Set.disjoint_left.mp hAB a.property (heq ▸ b.property)

/-- The underlying simple graph on $A \oplus B$ associated with a bipartite graph
$G = (A, B, \mathcal{E})$, having edges only between `Sum.inl a` and `Sum.inr b` when
`G.Adj a b`. -/
def toSimpleGraph (G : BipartiteGraph A B) : SimpleGraph (A ⊕ B) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inr b => G.Adj a b
    | Sum.inr b, Sum.inl a => G.Adj a b
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp, grind =] lemma toSimpleGraph_adj_inl_inr (G : BipartiteGraph A B) (a : A) (b : B) :
    G.toSimpleGraph.Adj (Sum.inl a) (Sum.inr b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =] lemma toSimpleGraph_adj_inr_inl (G : BipartiteGraph A B) (b : B) (a : A) :
    G.toSimpleGraph.Adj (Sum.inr b) (Sum.inl a) ↔ G.Adj a b := Iff.rfl

@[simp] lemma toSimpleGraph_adj_inl_inl (G : BipartiteGraph A B) (a₁ a₂ : A) :
    ¬ G.toSimpleGraph.Adj (Sum.inl a₁) (Sum.inl a₂) := id

@[simp] lemma toSimpleGraph_adj_inr_inr (G : BipartiteGraph A B) (b₁ b₂ : B) :
    ¬ G.toSimpleGraph.Adj (Sum.inr b₁) (Sum.inr b₂) := id

/-- The disjoint union of two bipartite graphs $G_1 = (A_1, B_1, \mathcal{E}_1)$ and
$G_2 = (A_2, B_2, \mathcal{E}_2)$ on parts $A_1 \oplus A_2$ and $B_1 \oplus B_2$. -/
def disjUnion (G₁ : BipartiteGraph A₁ B₁) (G₂ : BipartiteGraph A₂ B₂) :
    BipartiteGraph (A₁ ⊕ A₂) (B₁ ⊕ B₂) :=
  ofAdj (fun a b ↦
    match a, b with
    | Sum.inl a₁, Sum.inl b₁ => G₁.Adj a₁ b₁
    | Sum.inr a₂, Sum.inr b₂ => G₂.Adj a₂ b₂
    | Sum.inl _, Sum.inr _ => False
    | Sum.inr _, Sum.inl _ => False)

@[simp, grind =] lemma disjUnion_adj_inl_inl (G₁ : BipartiteGraph A₁ B₁)
    (G₂ : BipartiteGraph A₂ B₂) (a₁ : A₁) (b₁ : B₁) :
    (G₁.disjUnion G₂).Adj (Sum.inl a₁) (Sum.inl b₁) ↔ G₁.Adj a₁ b₁ := Iff.rfl

@[simp, grind =] lemma disjUnion_adj_inr_inr (G₁ : BipartiteGraph A₁ B₁)
    (G₂ : BipartiteGraph A₂ B₂) (a₂ : A₂) (b₂ : B₂) :
    (G₁.disjUnion G₂).Adj (Sum.inr a₂) (Sum.inr b₂) ↔ G₂.Adj a₂ b₂ := Iff.rfl

@[simp] lemma not_disjUnion_adj_inl_inr (G₁ : BipartiteGraph A₁ B₁) (G₂ : BipartiteGraph A₂ B₂)
    (a₁ : A₁) (b₂ : B₂) : ¬ (G₁.disjUnion G₂).Adj (Sum.inl a₁) (Sum.inr b₂) := id

@[simp] lemma not_disjUnion_adj_inr_inl (G₁ : BipartiteGraph A₁ B₁) (G₂ : BipartiteGraph A₂ B₂)
    (a₂ : A₂) (b₁ : B₁) : ¬ (G₁.disjUnion G₂).Adj (Sum.inr a₂) (Sum.inl b₁) := id

/-- The $n$-fold disjoint union $n H$ of a bipartite graph $H = (A, B, \mathcal{E})$, with top part
$\mathrm{Fin}\,n \times A$ and bottom part $\mathrm{Fin}\,n \times B$. -/
def multiple (n : ℕ) (H : BipartiteGraph A B) : BipartiteGraph (Fin n × A) (Fin n × B) :=
  ofAdj (fun p q ↦ p.1 = q.1 ∧ H.Adj p.2 q.2)

@[simp, grind =] lemma multiple_adj (n : ℕ) (H : BipartiteGraph A B) (p : Fin n × A)
    (q : Fin n × B) : (multiple n H).Adj p q ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

@[simp] lemma multiple_swap (n : ℕ) (H : BipartiteGraph A B) :
    (multiple n H).swap = multiple n H.swap := ext_adj (fun _ _ ↦ by simp [eq_comm])

/-- The neighborhood $N_G(a) = \{b \in B \mid (a, b) \in \mathcal{E}\} \subseteq B$ of a top-part
vertex $a \in A$ in a bipartite graph $G = (A, B, \mathcal{E})$. -/
def topNeighborSet (G : BipartiteGraph A B) (a : A) : Set B := {b : B | G.Adj a b}

/-- The neighborhood $N_G(b) = \{a \in A \mid (a, b) \in \mathcal{E}\} \subseteq A$ of a bottom-part
vertex $b \in B$ in a bipartite graph $G = (A, B, \mathcal{E})$. -/
def botNeighborSet (G : BipartiteGraph A B) (b : B) : Set A := {a : A | G.Adj a b}

@[simp, grind =] lemma mem_topNeighborSet (G : BipartiteGraph A B) (a : A) (b : B) :
    b ∈ G.topNeighborSet a ↔ G.Adj a b := Iff.rfl

@[simp, grind =] lemma mem_botNeighborSet (G : BipartiteGraph A B) (b : B) (a : A) :
    a ∈ G.botNeighborSet b ↔ G.Adj a b := Iff.rfl

@[simp] lemma topNeighborSet_compl (G : BipartiteGraph A B) (a : A) :
    G.compl.topNeighborSet a = (G.topNeighborSet a)ᶜ := rfl

@[simp] lemma botNeighborSet_compl (G : BipartiteGraph A B) (b : B) :
    G.compl.botNeighborSet b = (G.botNeighborSet b)ᶜ := rfl

@[simp] lemma topNeighborSet_swap (G : BipartiteGraph A B) (b : B) :
    G.swap.topNeighborSet b = G.botNeighborSet b := rfl

@[simp] lemma botNeighborSet_swap (G : BipartiteGraph A B) (a : A) :
    G.swap.botNeighborSet a = G.topNeighborSet a := rfl

end Basic

section EmbeddingAndIso

variable {A B A₁ B₁ A₂ B₂ A₃ B₃ : Type*}

/-- A part-preserving induced bipartite subgraph embedding from $H = (A_1, B_1, \mathcal{E}_H)$ into
$G = (A_2, B_2, \mathcal{E}_G)$, consisting of injective maps $f_A : A_1 \hookrightarrow A_2$ and
$f_B : B_1 \hookrightarrow B_2$ such that $G.\mathrm{Adj}(f_A(a), f_B(b)) \leftrightarrow
H.\mathrm{Adj}(a, b)$ for all $a \in A_1$ and $b \in B_1$. -/
@[ext]
structure Embedding (H : BipartiteGraph A₁ B₁) (G : BipartiteGraph A₂ B₂) where
  /-- The injective map on the top parts $A_1 \hookrightarrow A_2$. -/
  topEmbedding : A₁ ↪ A₂
  /-- The injective map on the bottom parts $B_1 \hookrightarrow B_2$. -/
  botEmbedding : B₁ ↪ B₂
  /-- The embeddings preserve and reflect adjacency between the top and bottom parts. -/
  map_rel_iff' : ∀ {a : A₁} {b : B₁}, G.Adj (topEmbedding a) (botEmbedding b) ↔ H.Adj a b

namespace Embedding

variable {H : BipartiteGraph A₁ B₁} {G : BipartiteGraph A₂ B₂} {K : BipartiteGraph A₃ B₃}

@[simp, grind =] lemma map_rel_iff (f : H.Embedding G) {a : A₁} {b : B₁} :
    G.Adj (f.topEmbedding a) (f.botEmbedding b) ↔ H.Adj a b := f.map_rel_iff'

/-- The identity embedding of a bipartite graph `G` into itself. -/
def refl (G : BipartiteGraph A B) : G.Embedding G where
  topEmbedding := Function.Embedding.refl A
  botEmbedding := Function.Embedding.refl B
  map_rel_iff' := Iff.rfl

@[simp] lemma refl_topEmbedding (G : BipartiteGraph A B) :
    (refl G).topEmbedding = Function.Embedding.refl A := rfl

@[simp] lemma refl_botEmbedding (G : BipartiteGraph A B) :
    (refl G).botEmbedding = Function.Embedding.refl B := rfl

/-- Composition of part-preserving bipartite graph embeddings. -/
def trans (f : H.Embedding G) (g : G.Embedding K) : H.Embedding K where
  topEmbedding := f.topEmbedding.trans g.topEmbedding
  botEmbedding := f.botEmbedding.trans g.botEmbedding
  map_rel_iff' := by simp

@[simp] lemma trans_topEmbedding (f : H.Embedding G) (g : G.Embedding K) :
    (f.trans g).topEmbedding = f.topEmbedding.trans g.topEmbedding := rfl

@[simp] lemma trans_botEmbedding (f : H.Embedding G) (g : G.Embedding K) :
    (f.trans g).botEmbedding = f.botEmbedding.trans g.botEmbedding := rfl

/-- Bipartite complementation of a bipartite graph embedding `H.Embedding G` to
`H.compl.Embedding G.compl`. -/
def compl (f : H.Embedding G) : H.compl.Embedding G.compl where
  topEmbedding := f.topEmbedding
  botEmbedding := f.botEmbedding
  map_rel_iff' := not_congr f.map_rel_iff

@[simp] lemma compl_topEmbedding (f : H.Embedding G) : f.compl.topEmbedding = f.topEmbedding := rfl

@[simp] lemma compl_botEmbedding (f : H.Embedding G) : f.compl.botEmbedding = f.botEmbedding := rfl

/-- Bipartite complementation of an embedding between bipartite complements `H.compl` and `G.compl`
back to `H.Embedding G`. -/
def ofCompl (f : H.compl.Embedding G.compl) : H.Embedding G where
  topEmbedding := f.topEmbedding
  botEmbedding := f.botEmbedding
  map_rel_iff' := not_iff_not.mp f.map_rel_iff

@[simp] lemma ofCompl_topEmbedding (f : H.compl.Embedding G.compl) :
    f.ofCompl.topEmbedding = f.topEmbedding := rfl

@[simp] lemma ofCompl_botEmbedding (f : H.compl.Embedding G.compl) :
    f.ofCompl.botEmbedding = f.botEmbedding := rfl

/-- Part-transposition of a bipartite graph embedding `H.Embedding G` to
`H.swap.Embedding G.swap`. -/
def swap (f : H.Embedding G) : H.swap.Embedding G.swap where
  topEmbedding := f.botEmbedding
  botEmbedding := f.topEmbedding
  map_rel_iff' := f.map_rel_iff

@[simp] lemma swap_topEmbedding (f : H.Embedding G) : f.swap.topEmbedding = f.botEmbedding := rfl

@[simp] lemma swap_botEmbedding (f : H.Embedding G) : f.swap.botEmbedding = f.topEmbedding := rfl

/-- The canonical part-preserving embedding of an induced bipartite subgraph `G.induce A' B'` into
`G`. -/
def induce (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) : (G.induce A' B').Embedding G where
  topEmbedding := Function.Embedding.subtype _
  botEmbedding := Function.Embedding.subtype _
  map_rel_iff' := Iff.rfl

@[simp] lemma induce_topEmbedding_apply (G : BipartiteGraph A B) (A' : Set A) (B' : Set B)
    (a : A') : (induce G A' B').topEmbedding a = a.val := rfl

@[simp] lemma induce_botEmbedding_apply (G : BipartiteGraph A B) (A' : Set A) (B' : Set B)
    (b : B') : (induce G A' B').botEmbedding b = b.val := rfl

/-- Inclusion of vertex subsets $A_1 \subseteq A_2 \subseteq A$ and $B_1 \subseteq B_2 \subseteq B$
induces a bipartite embedding `(G.induce A₁ B₁).Embedding (G.induce A₂ B₂)`. -/
def induceMono (G : BipartiteGraph A B) {A₁ A₂ : Set A} {B₁ B₂ : Set B}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : (G.induce A₁ B₁).Embedding (G.induce A₂ B₂) where
  topEmbedding := ⟨Set.inclusion hA, Set.inclusion_injective hA⟩
  botEmbedding := ⟨Set.inclusion hB, Set.inclusion_injective hB⟩
  map_rel_iff' := Iff.rfl

/-- A part-preserving bipartite graph embedding `H.Embedding G` induces a simple graph embedding
`H.toSimpleGraph ↪g G.toSimpleGraph`. -/
def toSimpleGraph (f : H.Embedding G) : H.toSimpleGraph ↪g G.toSimpleGraph where
  toEmbedding := Function.Embedding.sumMap f.topEmbedding f.botEmbedding
  map_rel_iff' {x y} := by cases x <;> cases y <;> first | exact Iff.rfl | exact f.map_rel_iff

@[simp] lemma toSimpleGraph_apply_inl (f : H.Embedding G) (a : A₁) :
    f.toSimpleGraph (Sum.inl a) = Sum.inl (f.topEmbedding a) := rfl

@[simp] lemma toSimpleGraph_apply_inr (f : H.Embedding G) (b : B₁) :
    f.toSimpleGraph (Sum.inr b) = Sum.inr (f.botEmbedding b) := rfl

end Embedding

/-- A part-preserving isomorphism between bipartite graphs $H = (A_1, B_1, \mathcal{E}_H)$ and
$G = (A_2, B_2, \mathcal{E}_G)$, consisting of bijections $e_A : A_1 \simeq A_2$ and
$e_B : B_1 \simeq B_2$ such that $G.\mathrm{Adj}(e_A(a), e_B(b)) \leftrightarrow
H.\mathrm{Adj}(a, b)$ for all $a \in A_1$ and $b \in B_1$. -/
@[ext]
structure Iso (H : BipartiteGraph A₁ B₁) (G : BipartiteGraph A₂ B₂) where
  /-- The bijection between the top parts $A_1 \simeq A_2$. -/
  topEquiv : A₁ ≃ A₂
  /-- The bijection between the bottom parts $B_1 \simeq B_2$. -/
  botEquiv : B₁ ≃ B₂
  /-- The bijections preserve and reflect adjacency between the top and bottom parts. -/
  map_rel_iff' : ∀ {a : A₁} {b : B₁}, G.Adj (topEquiv a) (botEquiv b) ↔ H.Adj a b

namespace Iso

variable {H : BipartiteGraph A₁ B₁} {G : BipartiteGraph A₂ B₂} {K : BipartiteGraph A₃ B₃}

@[simp, grind =] lemma map_rel_iff (e : H.Iso G) {a : A₁} {b : B₁} :
    G.Adj (e.topEquiv a) (e.botEquiv b) ↔ H.Adj a b := e.map_rel_iff'

/-- Convert a bipartite graph isomorphism `H.Iso G` into a bipartite graph embedding
`H.Embedding G`. -/
def toEmbedding (e : H.Iso G) : H.Embedding G where
  topEmbedding := e.topEquiv.toEmbedding
  botEmbedding := e.botEquiv.toEmbedding
  map_rel_iff' := e.map_rel_iff

@[simp] lemma toEmbedding_topEmbedding (e : H.Iso G) :
    e.toEmbedding.topEmbedding = e.topEquiv.toEmbedding := rfl

@[simp] lemma toEmbedding_botEmbedding (e : H.Iso G) :
    e.toEmbedding.botEmbedding = e.botEquiv.toEmbedding := rfl

/-- The identity isomorphism of a bipartite graph `G`. -/
def refl (G : BipartiteGraph A B) : G.Iso G where
  topEquiv := Equiv.refl A
  botEquiv := Equiv.refl B
  map_rel_iff' := Iff.rfl

@[simp] lemma refl_topEquiv (G : BipartiteGraph A B) : (refl G).topEquiv = Equiv.refl A := rfl

@[simp] lemma refl_botEquiv (G : BipartiteGraph A B) : (refl G).botEquiv = Equiv.refl B := rfl

/-- The inverse of a bipartite graph isomorphism. -/
def symm (e : H.Iso G) : G.Iso H where
  topEquiv := e.topEquiv.symm
  botEquiv := e.botEquiv.symm
  map_rel_iff' {a b} := by
    simpa using (e.map_rel_iff (a := e.topEquiv.symm a) (b := e.botEquiv.symm b)).symm

@[simp] lemma symm_topEquiv (e : H.Iso G) : e.symm.topEquiv = e.topEquiv.symm := rfl

@[simp] lemma symm_botEquiv (e : H.Iso G) : e.symm.botEquiv = e.botEquiv.symm := rfl

/-- Composition of bipartite graph isomorphisms. -/
def trans (e₁ : H.Iso G) (e₂ : G.Iso K) : H.Iso K where
  topEquiv := e₁.topEquiv.trans e₂.topEquiv
  botEquiv := e₁.botEquiv.trans e₂.botEquiv
  map_rel_iff' := by simp

@[simp] lemma trans_topEquiv (e₁ : H.Iso G) (e₂ : G.Iso K) :
    (e₁.trans e₂).topEquiv = e₁.topEquiv.trans e₂.topEquiv := rfl

@[simp] lemma trans_botEquiv (e₁ : H.Iso G) (e₂ : G.Iso K) :
    (e₁.trans e₂).botEquiv = e₁.botEquiv.trans e₂.botEquiv := rfl

/-- Bipartite complementation of a bipartite graph isomorphism `H.Iso G` to
`H.compl.Iso G.compl`. -/
def compl (e : H.Iso G) : H.compl.Iso G.compl where
  topEquiv := e.topEquiv
  botEquiv := e.botEquiv
  map_rel_iff' := not_congr e.map_rel_iff

@[simp] lemma compl_topEquiv (e : H.Iso G) : e.compl.topEquiv = e.topEquiv := rfl

@[simp] lemma compl_botEquiv (e : H.Iso G) : e.compl.botEquiv = e.botEquiv := rfl

/-- Part-transposition of a bipartite graph isomorphism `H.Iso G` to `H.swap.Iso G.swap`. -/
def swap (e : H.Iso G) : H.swap.Iso G.swap where
  topEquiv := e.botEquiv
  botEquiv := e.topEquiv
  map_rel_iff' := e.map_rel_iff

@[simp] lemma swap_topEquiv (e : H.Iso G) : e.swap.topEquiv = e.botEquiv := rfl

@[simp] lemma swap_botEquiv (e : H.Iso G) : e.swap.botEquiv = e.topEquiv := rfl

/-- A part-preserving bipartite graph isomorphism `H.Iso G` induces a simple graph isomorphism
`H.toSimpleGraph ≃g G.toSimpleGraph`. -/
def toSimpleGraph (e : H.Iso G) : H.toSimpleGraph ≃g G.toSimpleGraph where
  toEquiv := Equiv.sumCongr e.topEquiv e.botEquiv
  map_rel_iff' {x y} := by cases x <;> cases y <;> first | exact Iff.rfl | exact e.map_rel_iff

@[simp] lemma toSimpleGraph_apply_inl (e : H.Iso G) (a : A₁) :
    e.toSimpleGraph (Sum.inl a) = Sum.inl (e.topEquiv a) := rfl

@[simp] lemma toSimpleGraph_apply_inr (e : H.Iso G) (b : B₁) :
    e.toSimpleGraph (Sum.inr b) = Sum.inr (e.botEquiv b) := rfl

end Iso

/-- A bipartite graph $H = (A_1, B_1, \mathcal{E}_H)$ is an induced bipartite subgraph of
$G = (A_2, B_2, \mathcal{E}_G)$ (respecting the top and bottom parts) if there exists a
part-preserving embedding `H.Embedding G`. -/
def IsInducedSubgraph (H : BipartiteGraph A₁ B₁) (G : BipartiteGraph A₂ B₂) : Prop :=
  Nonempty (Embedding H G)

@[grind =] lemma isInducedSubgraph_iff {H : BipartiteGraph A₁ B₁} {G : BipartiteGraph A₂ B₂} :
    H.IsInducedSubgraph G ↔ Nonempty (Embedding H G) := Iff.rfl

lemma IsInducedSubgraph.refl (G : BipartiteGraph A B) : G.IsInducedSubgraph G :=
  ⟨Embedding.refl G⟩

lemma IsInducedSubgraph.trans {H : BipartiteGraph A₁ B₁} {G : BipartiteGraph A₂ B₂}
    {K : BipartiteGraph A₃ B₃} (h₁ : H.IsInducedSubgraph G) (h₂ : G.IsInducedSubgraph K) :
    H.IsInducedSubgraph K := by
  rcases h₁ with ⟨f⟩
  rcases h₂ with ⟨g⟩
  exact ⟨f.trans g⟩

@[simp] lemma isInducedSubgraph_swap_iff {H : BipartiteGraph A₁ B₁} {G : BipartiteGraph A₂ B₂} :
    H.swap.IsInducedSubgraph G.swap ↔ H.IsInducedSubgraph G :=
  ⟨fun ⟨f⟩ ↦ ⟨f.swap⟩, fun ⟨f⟩ ↦ ⟨f.swap⟩⟩

@[simp] lemma isInducedSubgraph_compl_iff {H : BipartiteGraph A₁ B₁} {G : BipartiteGraph A₂ B₂} :
    H.compl.IsInducedSubgraph G.compl ↔ H.IsInducedSubgraph G :=
  ⟨fun ⟨f⟩ ↦ ⟨f.ofCompl⟩, fun ⟨f⟩ ↦ ⟨f.compl⟩⟩

/-- A bipartite graph $G = (A_2, B_2, \mathcal{E}_G)$ is induced-$H$-free if there is no
part-preserving embedding of $H = (A_1, B_1, \mathcal{E}_H)$ into $G$. -/
def IsInducedSubgraphFree (G : BipartiteGraph A₂ B₂) (H : BipartiteGraph A₁ B₁) : Prop :=
  ¬ H.IsInducedSubgraph G

lemma isInducedSubgraphFree_def (G : BipartiteGraph A₂ B₂) (H : BipartiteGraph A₁ B₁) :
    G.IsInducedSubgraphFree H ↔ ¬ H.IsInducedSubgraph G := Iff.rfl

@[grind =] lemma isInducedSubgraphFree_iff (G : BipartiteGraph A₂ B₂) (H : BipartiteGraph A₁ B₁) :
    G.IsInducedSubgraphFree H ↔ IsEmpty (H.Embedding G) := by
  rw [isInducedSubgraphFree_def, isInducedSubgraph_iff, not_nonempty_iff]

lemma IsInducedSubgraphFree.elim {G : BipartiteGraph A₂ B₂} {H : BipartiteGraph A₁ B₁}
    (h : G.IsInducedSubgraphFree H) (f : H.Embedding G) : False := h ⟨f⟩

lemma not_isInducedSubgraphFree_of_embedding {G : BipartiteGraph A₂ B₂}
    {H : BipartiteGraph A₁ B₁} (f : H.Embedding G) : ¬ G.IsInducedSubgraphFree H :=
  fun h ↦ h.elim f

@[simp, grind =] lemma isInducedSubgraphFree_compl_iff (G : BipartiteGraph A₂ B₂)
    (H : BipartiteGraph A₁ B₁) :
    G.compl.IsInducedSubgraphFree H.compl ↔ G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_def, isInducedSubgraphFree_def, isInducedSubgraph_compl_iff]

@[simp, grind =] lemma isInducedSubgraphFree_swap_iff (G : BipartiteGraph A₂ B₂)
    (H : BipartiteGraph A₁ B₁) :
    G.swap.IsInducedSubgraphFree H.swap ↔ G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_def, isInducedSubgraphFree_def, isInducedSubgraph_swap_iff]

lemma IsInducedSubgraphFree.of_embedding {G₁ : BipartiteGraph A₁ B₁} {G₂ : BipartiteGraph A₂ B₂}
    {H : BipartiteGraph A₃ B₃} (hG₂ : G₂.IsInducedSubgraphFree H) (f : G₁.Embedding G₂) :
    G₁.IsInducedSubgraphFree H := fun ⟨g⟩ ↦ hG₂ ⟨g.trans f⟩

lemma IsInducedSubgraphFree.mono_right {G : BipartiteGraph A₃ B₃} {H₁ : BipartiteGraph A₁ B₁}
    {H₂ : BipartiteGraph A₂ B₂} (hG : G.IsInducedSubgraphFree H₁) (h : H₁.IsInducedSubgraph H₂) :
    G.IsInducedSubgraphFree H₂ := fun h₂ ↦ hG (h.trans h₂)

lemma IsInducedSubgraphFree.induce {G : BipartiteGraph A₂ B₂} {H : BipartiteGraph A₁ B₁}
    (h : G.IsInducedSubgraphFree H) (A' : Set A₂) (B' : Set B₂) :
    (G.induce A' B').IsInducedSubgraphFree H := h.of_embedding (Embedding.induce G A' B')

lemma IsInducedSubgraphFree.induce_mono {G : BipartiteGraph A₂ B₂} {H : BipartiteGraph A₁ B₁}
    {A₁' A₂' : Set A₂} {B₁' B₂' : Set B₂}
    (h : (G.induce A₂' B₂').IsInducedSubgraphFree H) (hA : A₁' ⊆ A₂') (hB : B₁' ⊆ B₂') :
    (G.induce A₁' B₁').IsInducedSubgraphFree H := h.of_embedding (Embedding.induceMono G hA hB)

lemma Iso.isInducedSubgraphFree_iff_left {G₁ : BipartiteGraph A₁ B₁} {G₂ : BipartiteGraph A₂ B₂}
    (e : G₁.Iso G₂) (H : BipartiteGraph A₃ B₃) :
    G₁.IsInducedSubgraphFree H ↔ G₂.IsInducedSubgraphFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

lemma Iso.isInducedSubgraphFree_iff_right {H₁ : BipartiteGraph A₁ B₁} {H₂ : BipartiteGraph A₂ B₂}
    (e : H₁.Iso H₂) (G : BipartiteGraph A₃ B₃) :
    G.IsInducedSubgraphFree H₁ ↔ G.IsInducedSubgraphFree H₂ :=
  ⟨fun h ↦ h.mono_right ⟨e.toEmbedding⟩, fun h ↦ h.mono_right ⟨e.symm.toEmbedding⟩⟩

end EmbeddingAndIso

section CanonicalFamilies

variable {A B : Type*}

/-- The bipartite matching $n K_2$ on top part $\mathrm{Fin}\,n$ and bottom part $\mathrm{Fin}\,n$,
in which vertex $i$ is adjacent to vertex $j$ if and only if $i = j$. -/
def matching (n : ℕ) : BipartiteGraph (Fin n) (Fin n) := ofAdj (fun i j ↦ i = j)

@[simp, grind =] lemma matching_adj (n : ℕ) (i j : Fin n) : (matching n).Adj i j ↔ i = j := Iff.rfl

@[simp] lemma matching_swap (n : ℕ) : (matching n).swap = matching n :=
  ext_adj (fun _ _ ↦ by simp [eq_comm])

/-- Canonical part-preserving isomorphism `(matching n).swap.Iso (matching n)`. -/
def matchingSwapIso (n : ℕ) : (matching n).swap.Iso (matching n) where
  topEquiv := Equiv.refl (Fin n)
  botEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by simp

@[simp] lemma matchingSwapIso_topEquiv (n : ℕ) :
    (matchingSwapIso n).topEquiv = Equiv.refl (Fin n) := rfl

@[simp] lemma matchingSwapIso_botEquiv (n : ℕ) :
    (matchingSwapIso n).botEquiv = Equiv.refl (Fin n) := rfl

/-- The bipartite co-matching $\overline{n K_2}^{\mathrm{bip}}$ on top part $\mathrm{Fin}\,n$ and
bottom part $\mathrm{Fin}\,n$, defined as the bipartite complement of `matching n`. -/
def coMatching (n : ℕ) : BipartiteGraph (Fin n) (Fin n) := (matching n).compl

lemma coMatching_eq_compl_matching (n : ℕ) : coMatching n = (matching n).compl := rfl

@[simp, grind =] lemma coMatching_adj (n : ℕ) (i j : Fin n) :
    (coMatching n).Adj i j ↔ i ≠ j := Iff.rfl

@[simp] lemma coMatching_compl (n : ℕ) : (coMatching n).compl = matching n :=
  compl_compl (matching n)

@[simp] lemma matching_compl (n : ℕ) : (matching n).compl = coMatching n := rfl

@[simp] lemma coMatching_swap (n : ℕ) : (coMatching n).swap = coMatching n :=
  ext_adj (fun _ _ ↦ by simp [ne_comm])

/-- The oriented star $\Lambda_k = (\{a\}, B, \{a\} \times B)$ with $1$ vertex in the top part
(`Unit`) and $k$ leaves in the bottom part (`Fin k`). -/
def lambdaStar (k : ℕ) : BipartiteGraph Unit (Fin k) := ofAdj (fun _ _ ↦ True)

/-- The oriented star $\varUpsilon_k = (A, \{b\}, A \times \{b\})$ with $k$ leaves in the top part
(`Fin k`) and $1$ vertex in the bottom part (`Unit`). -/
def upsilonStar (k : ℕ) : BipartiteGraph (Fin k) Unit := ofAdj (fun _ _ ↦ True)

@[simp] lemma lambdaStar_adj (k : ℕ) (u : Unit) (j : Fin k) : (lambdaStar k).Adj u j := trivial

@[simp] lemma upsilonStar_adj (k : ℕ) (i : Fin k) (u : Unit) : (upsilonStar k).Adj i u := trivial

@[simp] lemma lambdaStar_swap (k : ℕ) : (lambdaStar k).swap = upsilonStar k := rfl

@[simp] lemma upsilonStar_swap (k : ℕ) : (upsilonStar k).swap = lambdaStar k := rfl

/-- Canonical part-preserving isomorphism `(lambdaStar k).swap.Iso (upsilonStar k)`. -/
def lambdaStarSwapIsoUpsilonStar (k : ℕ) : (lambdaStar k).swap.Iso (upsilonStar k) where
  topEquiv := Equiv.refl (Fin k)
  botEquiv := Equiv.refl Unit
  map_rel_iff' := Iff.rfl

@[simp] lemma lambdaStarSwapIsoUpsilonStar_topEquiv (k : ℕ) :
    (lambdaStarSwapIsoUpsilonStar k).topEquiv = Equiv.refl (Fin k) := rfl

@[simp] lemma lambdaStarSwapIsoUpsilonStar_botEquiv (k : ℕ) :
    (lambdaStarSwapIsoUpsilonStar k).botEquiv = Equiv.refl Unit := rfl

/-- The disjoint union $n\Lambda_k$ of $n$ copies of the oriented star $\Lambda_k$, with top part
$\mathrm{Fin}\,n \times \mathrm{Unit}$ and bottom part $\mathrm{Fin}\,n \times \mathrm{Fin}\,k$. -/
def nLambda (n k : ℕ) : BipartiteGraph (Fin n × Unit) (Fin n × Fin k) := multiple n (lambdaStar k)

/-- The disjoint union $n\varUpsilon_k$ of $n$ copies of the oriented star $\varUpsilon_k$, with top
part $\mathrm{Fin}\,n \times \mathrm{Fin}\,k$ and bottom part
$\mathrm{Fin}\,n \times \mathrm{Unit}$. -/
def nUpsilon (n k : ℕ) : BipartiteGraph (Fin n × Fin k) (Fin n × Unit) := multiple n (upsilonStar k)

@[simp, grind =] lemma nLambda_adj (n k : ℕ) (p : Fin n × Unit) (q : Fin n × Fin k) :
    (nLambda n k).Adj p q ↔ p.1 = q.1 := by simp [nLambda, lambdaStar]

@[simp, grind =] lemma nUpsilon_adj (n k : ℕ) (p : Fin n × Fin k) (q : Fin n × Unit) :
    (nUpsilon n k).Adj p q ↔ p.1 = q.1 := by simp [nUpsilon, upsilonStar]

@[simp] lemma nLambda_swap (n k : ℕ) : (nLambda n k).swap = nUpsilon n k :=
  ext_adj (fun _ _ ↦ by simp [eq_comm])

@[simp] lemma nUpsilon_swap (n k : ℕ) : (nUpsilon n k).swap = nLambda n k :=
  ext_adj (fun _ _ ↦ by simp [eq_comm])

/-- Canonical part-preserving isomorphism `(nLambda n k).swap.Iso (nUpsilon n k)`. -/
def nLambdaSwapIsoNUpsilon (n k : ℕ) : (nLambda n k).swap.Iso (nUpsilon n k) where
  topEquiv := Equiv.refl (Fin n × Fin k)
  botEquiv := Equiv.refl (Fin n × Unit)
  map_rel_iff' := by simp

@[simp] lemma nLambdaSwapIsoNUpsilon_topEquiv (n k : ℕ) :
    (nLambdaSwapIsoNUpsilon n k).topEquiv = Equiv.refl (Fin n × Fin k) := rfl

@[simp] lemma nLambdaSwapIsoNUpsilon_botEquiv (n k : ℕ) :
    (nLambdaSwapIsoNUpsilon n k).botEquiv = Equiv.refl (Fin n × Unit) := rfl

/-- Canonical part-preserving isomorphism between $n\Lambda_1$ and the matching $n K_2$. -/
def nLambdaOneIsoMatching (n : ℕ) : (nLambda n 1).Iso (matching n) where
  topEquiv := Equiv.prodPUnit (Fin n)
  botEquiv :=
    { toFun := Prod.fst
      invFun := fun i ↦ (i, 0)
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by simp

@[simp] lemma nLambdaOneIsoMatching_topEquiv_apply (n : ℕ) (p : Fin n × Unit) :
    (nLambdaOneIsoMatching n).topEquiv p = p.1 := rfl

@[simp] lemma nLambdaOneIsoMatching_botEquiv_apply (n : ℕ) (q : Fin n × Fin 1) :
    (nLambdaOneIsoMatching n).botEquiv q = q.1 := rfl

/-- Canonical part-preserving isomorphism between $n\varUpsilon_1$ and the matching $n K_2$. -/
def nUpsilonOneIsoMatching (n : ℕ) : (nUpsilon n 1).Iso (matching n) where
  topEquiv :=
    { toFun := Prod.fst
      invFun := fun i ↦ (i, 0)
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2)
      right_inv := fun _ ↦ rfl }
  botEquiv := Equiv.prodPUnit (Fin n)
  map_rel_iff' := by simp

@[simp] lemma nUpsilonOneIsoMatching_topEquiv_apply (n : ℕ) (p : Fin n × Fin 1) :
    (nUpsilonOneIsoMatching n).topEquiv p = p.1 := rfl

@[simp] lemma nUpsilonOneIsoMatching_botEquiv_apply (n : ℕ) (q : Fin n × Unit) :
    (nUpsilonOneIsoMatching n).botEquiv q = q.1 := rfl

lemma isInducedSubgraphFree_nLambda_one_iff (n : ℕ) (G : BipartiteGraph A B) :
    G.IsInducedSubgraphFree (nLambda n 1) ↔ G.IsInducedSubgraphFree (matching n) :=
  (nLambdaOneIsoMatching n).isInducedSubgraphFree_iff_right G

lemma isInducedSubgraphFree_nUpsilon_one_iff (n : ℕ) (G : BipartiteGraph A B) :
    G.IsInducedSubgraphFree (nUpsilon n 1) ↔ G.IsInducedSubgraphFree (matching n) :=
  (nUpsilonOneIsoMatching n).isInducedSubgraphFree_iff_right G

lemma isInducedSubgraphFree_compl_nLambda_one_iff (n : ℕ) (G : BipartiteGraph A B) :
    G.IsInducedSubgraphFree (nLambda n 1).compl ↔ G.IsInducedSubgraphFree (coMatching n) :=
  (nLambdaOneIsoMatching n).compl.isInducedSubgraphFree_iff_right G

lemma isInducedSubgraphFree_compl_nUpsilon_one_iff (n : ℕ) (G : BipartiteGraph A B) :
    G.IsInducedSubgraphFree (nUpsilon n 1).compl ↔ G.IsInducedSubgraphFree (coMatching n) :=
  (nUpsilonOneIsoMatching n).compl.isInducedSubgraphFree_iff_right G

/-- Monotonicity embedding `(matching m).Embedding (matching n)` for `m ≤ n`. -/
def matchingEmbeddingOfLe {m n : ℕ} (h : m ≤ n) : (matching m).Embedding (matching n) where
  topEmbedding := Fin.castLEEmb h
  botEmbedding := Fin.castLEEmb h
  map_rel_iff' := by simp [Fin.ext_iff]

@[simp] lemma matchingEmbeddingOfLe_topEmbedding_apply {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    (matchingEmbeddingOfLe h).topEmbedding i = Fin.castLE h i := rfl

@[simp] lemma matchingEmbeddingOfLe_botEmbedding_apply {m n : ℕ} (h : m ≤ n) (j : Fin m) :
    (matchingEmbeddingOfLe h).botEmbedding j = Fin.castLE h j := rfl

/-- Monotonicity embedding `(nLambda m k).Embedding (nLambda n l)` for `m ≤ n` and `k ≤ l`. -/
def nLambdaEmbeddingOfLe {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l) :
    (nLambda m k).Embedding (nLambda n l) where
  topEmbedding := Function.Embedding.prodMap (Fin.castLEEmb hmn) (Function.Embedding.refl Unit)
  botEmbedding := Function.Embedding.prodMap (Fin.castLEEmb hmn) (Fin.castLEEmb hkl)
  map_rel_iff' := by simp [Fin.ext_iff]

@[simp] lemma nLambdaEmbeddingOfLe_topEmbedding_apply {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l)
    (p : Fin m × Unit) :
    (nLambdaEmbeddingOfLe hmn hkl).topEmbedding p = (Fin.castLE hmn p.1, p.2) := rfl

@[simp] lemma nLambdaEmbeddingOfLe_botEmbedding_apply {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l)
    (q : Fin m × Fin k) :
    (nLambdaEmbeddingOfLe hmn hkl).botEmbedding q = (Fin.castLE hmn q.1, Fin.castLE hkl q.2) := rfl

/-- Monotonicity embedding `(nUpsilon m k).Embedding (nUpsilon n l)` for `m ≤ n` and `k ≤ l`. -/
def nUpsilonEmbeddingOfLe {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l) :
    (nUpsilon m k).Embedding (nUpsilon n l) where
  topEmbedding := Function.Embedding.prodMap (Fin.castLEEmb hmn) (Fin.castLEEmb hkl)
  botEmbedding := Function.Embedding.prodMap (Fin.castLEEmb hmn) (Function.Embedding.refl Unit)
  map_rel_iff' := by simp [Fin.ext_iff]

@[simp] lemma nUpsilonEmbeddingOfLe_topEmbedding_apply {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l)
    (p : Fin m × Fin k) :
    (nUpsilonEmbeddingOfLe hmn hkl).topEmbedding p = (Fin.castLE hmn p.1, Fin.castLE hkl p.2) := rfl

@[simp] lemma nUpsilonEmbeddingOfLe_botEmbedding_apply {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l)
    (q : Fin m × Unit) :
    (nUpsilonEmbeddingOfLe hmn hkl).botEmbedding q = (Fin.castLE hmn q.1, q.2) := rfl

end CanonicalFamilies

section NeighborhoodCharacterization

variable {A B : Type*}

private lemma fin2_if_injective {α : Type*} {x y : α} (hxy : x ≠ y) :
    Function.Injective (fun i : Fin 2 ↦ if i = 0 then x else y) := by
  intro i₁ i₂ heq
  fin_cases i₁ <;> fin_cases i₂
  · rfl
  · exact False.elim (hxy heq)
  · exact False.elim (hxy heq.symm)
  · rfl

private lemma exists_embedding_fin_of_le_ncard [Finite B] {S : Set B} {s : ℕ} (hs : s ≤ S.ncard) :
    ∃ e : Fin s ↪ B, ∀ j, e j ∈ S := by
  have hF : Fintype S := Fintype.ofFinite S
  have hcard : s ≤ Fintype.card S := by simpa [Set.ncard, Nat.card_eq_fintype_card] using hs
  let e0 : Fin s ↪ S := (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨e0.trans (Function.Embedding.subtype _), fun j ↦ (e0 j).property⟩

private lemma le_ncard_of_injective_fin [Finite B] {S : Set B} {s : ℕ} (e : Fin s → B)
    (hinj : Function.Injective e) (he : ∀ j, e j ∈ S) : s ≤ S.ncard := by
  have hsub : Set.range e ⊆ S := by
    rintro _ ⟨j, rfl⟩
    exact he j
  calc s = (Set.univ : Set (Fin s)).ncard := by simp
    _ = (e '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by simpa using hsub)

/-- A finite-bottom bipartite graph $G = (A, B, \mathcal{E})$ is $2\Lambda_s$-free (for $s \ge 1$)
if and only if for every pair of vertices $a_1, a_2 \in A$, either
$|N_G(a_1) \setminus N_G(a_2)| < s$ or $|N_G(a_2) \setminus N_G(a_1)| < s$. -/
theorem isInducedSubgraphFree_nLambda_two_iff [Finite B] {G : BipartiteGraph A B} {s : ℕ}
    (hs : 1 ≤ s) :
    G.IsInducedSubgraphFree (nLambda 2 s) ↔
      ∀ a₁ a₂ : A, (G.topNeighborSet a₁ \ G.topNeighborSet a₂).ncard < s ∨
        (G.topNeighborSet a₂ \ G.topNeighborSet a₁).ncard < s := by
  constructor
  · intro h a₁ a₂
    by_contra! hle
    obtain ⟨e₁, he₁⟩ := exists_embedding_fin_of_le_ncard hle.1
    obtain ⟨e₂, he₂⟩ := exists_embedding_fin_of_le_ncard hle.2
    have ha : a₁ ≠ a₂ := by
      rintro rfl
      exact (he₁ ⟨0, hs⟩).2 (he₁ ⟨0, hs⟩).1
    have hA_inj : Function.Injective (fun p : Fin 2 × Unit ↦ if p.1 = 0 then a₁ else a₂) := by
      rintro ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩ heq
      exact Prod.ext (fin2_if_injective ha heq) rfl
    have hB_inj :
        Function.Injective (fun q : Fin 2 × Fin s ↦ if q.1 = 0 then e₁ q.2 else e₂ q.2) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp at heq
      · exact Prod.ext rfl (e₁.injective heq)
      · exact False.elim ((he₁ j₁).2 (heq ▸ (he₂ j₂).1))
      · exact False.elim ((he₁ j₂).2 (heq.symm ▸ (he₂ j₁).1))
      · exact Prod.ext rfl (e₂.injective heq)
    refine h.elim ⟨⟨_, hA_inj⟩, ⟨_, hB_inj⟩, ?_⟩
    rintro ⟨i₁, ⟨⟩⟩ ⟨i₂, j⟩
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp <;> rw [nLambda_adj] <;> dsimp
    · exact iff_of_true (he₁ j).1 rfl
    · exact iff_of_false (he₂ j).2 (by decide)
    · exact iff_of_false (he₁ j).2 (by decide)
    · exact iff_of_true (he₂ j).1 rfl
  · intro h
    rintro ⟨f⟩
    have h₁ : s ≤ (G.topNeighborSet (f.topEmbedding (0, ())) \
        G.topNeighborSet (f.topEmbedding (1, ()))).ncard :=
      le_ncard_of_injective_fin (fun j ↦ f.botEmbedding (0, j))
        (fun _ _ heq ↦ by simpa using f.botEmbedding.injective heq)
        (fun j ↦ ⟨by simp [f.map_rel_iff], by simp [f.map_rel_iff]⟩)
    have h₂ : s ≤ (G.topNeighborSet (f.topEmbedding (1, ())) \
        G.topNeighborSet (f.topEmbedding (0, ()))).ncard :=
      le_ncard_of_injective_fin (fun j ↦ f.botEmbedding (1, j))
        (fun _ _ heq ↦ by simpa using f.botEmbedding.injective heq)
        (fun j ↦ ⟨by simp [f.map_rel_iff], by simp [f.map_rel_iff]⟩)
    rcases h (f.topEmbedding (0, ())) (f.topEmbedding (1, ())) with hlt | hlt <;> omega

/-- A finite-top bipartite graph $G = (A, B, \mathcal{E})$ is $2\varUpsilon_s$-free (for $s \ge 1$)
if and only if for every pair of vertices $b_1, b_2 \in B$, either
$|N_G(b_1) \setminus N_G(b_2)| < s$ or $|N_G(b_2) \setminus N_G(b_1)| < s$. -/
theorem isInducedSubgraphFree_nUpsilon_two_iff [Finite A] {G : BipartiteGraph A B} {s : ℕ}
    (hs : 1 ≤ s) :
    G.IsInducedSubgraphFree (nUpsilon 2 s) ↔
      ∀ b₁ b₂ : B, (G.botNeighborSet b₁ \ G.botNeighborSet b₂).ncard < s ∨
        (G.botNeighborSet b₂ \ G.botNeighborSet b₁).ncard < s := by
  rw [← isInducedSubgraphFree_swap_iff, nUpsilon_swap]
  exact isInducedSubgraphFree_nLambda_two_iff hs

/-- For $k \ge 1$, a finite-bottom bipartite graph $G = (A, B, \mathcal{E})$ is
$2\Lambda_{2k-1}$-free if and only if for any two vertices $a_1, a_2 \in A$, the neighborhood of one
contains all but at most $2k - 2$ neighbors of the other. -/
theorem isInducedSubgraphFree_nLambda_two_two_mul_sub_one_iff [Finite B] {G : BipartiteGraph A B}
    {k : ℕ} (hk : 1 ≤ k) :
    G.IsInducedSubgraphFree (nLambda 2 (2 * k - 1)) ↔
      ∀ a₁ a₂ : A, (G.topNeighborSet a₁ \ G.topNeighborSet a₂).ncard ≤ 2 * k - 2 ∨
        (G.topNeighborSet a₂ \ G.topNeighborSet a₁).ncard ≤ 2 * k - 2 := by
  rw [isInducedSubgraphFree_nLambda_two_iff (by omega)]
  exact forall₂_congr (fun _ _ ↦ by omega)

/-- For $k \ge 1$, a finite-top bipartite graph $G = (A, B, \mathcal{E})$ is
$2\varUpsilon_{2k-1}$-free if and only if for any two vertices $b_1, b_2 \in B$, the neighborhood of
one contains all but at most $2k - 2$ neighbors of the other. -/
theorem isInducedSubgraphFree_nUpsilon_two_two_mul_sub_one_iff [Finite A] {G : BipartiteGraph A B}
    {k : ℕ} (hk : 1 ≤ k) :
    G.IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1)) ↔
      ∀ b₁ b₂ : B, (G.botNeighborSet b₁ \ G.botNeighborSet b₂).ncard ≤ 2 * k - 2 ∨
        (G.botNeighborSet b₂ \ G.botNeighborSet b₁).ncard ≤ 2 * k - 2 := by
  rw [isInducedSubgraphFree_nUpsilon_two_iff (by omega)]
  exact forall₂_congr (fun _ _ ↦ by omega)

/-- Chain-graph characterization: a bipartite graph $G = (A, B, \mathcal{E})$ is $2 K_2$-free
(`G.IsInducedSubgraphFree (matching 2)`) if and only if the top neighborhoods
$N_G(a)$ ($a \in A$) are pairwise comparable under inclusion. -/
theorem isInducedSubgraphFree_matching_two_iff {G : BipartiteGraph A B} :
    G.IsInducedSubgraphFree (matching 2) ↔
      ∀ a₁ a₂ : A, G.topNeighborSet a₁ ⊆ G.topNeighborSet a₂ ∨
        G.topNeighborSet a₂ ⊆ G.topNeighborSet a₁ := by
  constructor
  · intro h a₁ a₂
    by_contra! hnc
    rcases Set.not_subset.mp hnc.1 with ⟨b₁, hb₁₁, hb₁₂⟩
    rcases Set.not_subset.mp hnc.2 with ⟨b₂, hb₂₂, hb₂₁⟩
    have ha : a₁ ≠ a₂ := fun heq ↦ hb₁₂ (heq ▸ hb₁₁)
    have hb : b₁ ≠ b₂ := fun heq ↦ hb₂₁ (heq ▸ hb₁₁)
    refine h.elim ⟨⟨_, fin2_if_injective ha⟩, ⟨_, fin2_if_injective hb⟩, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp <;> rw [matching_adj]
    · exact iff_of_true hb₁₁ rfl
    · exact iff_of_false hb₂₁ (by decide)
    · exact iff_of_false hb₁₂ (by decide)
    · exact iff_of_true hb₂₂ rfl
  · intro h
    rintro ⟨f⟩
    have hb₀ : f.botEmbedding 0 ∈ G.topNeighborSet (f.topEmbedding 0) := f.map_rel_iff.mpr rfl
    have hb₀' : f.botEmbedding 0 ∉ G.topNeighborSet (f.topEmbedding 1) := by simp [f.map_rel_iff]
    have hb₁ : f.botEmbedding 1 ∈ G.topNeighborSet (f.topEmbedding 1) := f.map_rel_iff.mpr rfl
    have hb₁' : f.botEmbedding 1 ∉ G.topNeighborSet (f.topEmbedding 0) := by simp [f.map_rel_iff]
    rcases h (f.topEmbedding 0) (f.topEmbedding 1) with hsub | hsub
    · exact hb₀' (hsub hb₀)
    · exact hb₁' (hsub hb₁)

/-- Dual chain-graph characterization: a bipartite graph $G = (A, B, \mathcal{E})$ is $2 K_2$-free
if and only if the bottom neighborhoods $N_G(b)$ ($b \in B$) are pairwise comparable under
inclusion. -/
theorem isInducedSubgraphFree_matching_two_bot_iff {G : BipartiteGraph A B} :
    G.IsInducedSubgraphFree (matching 2) ↔
      ∀ b₁ b₂ : B, G.botNeighborSet b₁ ⊆ G.botNeighborSet b₂ ∨
        G.botNeighborSet b₂ ⊆ G.botNeighborSet b₁ := by
  rw [← isInducedSubgraphFree_swap_iff, matching_swap]
  exact isInducedSubgraphFree_matching_two_iff

end NeighborhoodCharacterization

section JoinedAndWitnesses

variable {A B : Type*}

/-- Two vertex subsets $A' \subseteq A$ and $B' \subseteq B$ are joined (complete to each other) in
a bipartite graph $G = (A, B, \mathcal{E})$ if every $a \in A'$ is adjacent to every $b \in B'$. -/
def IsJoined (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) : Prop :=
  ∀ a ∈ A', ∀ b ∈ B', G.Adj a b

/-- Two vertex subsets $A' \subseteq A$ and $B' \subseteq B$ are co-joined (anticomplete to each
other) in a bipartite graph $G = (A, B, \mathcal{E})$ if no $a \in A'$ is adjacent to any
$b \in B'$. -/
def IsCojoined (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) : Prop :=
  ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj a b

lemma isJoined_def (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.IsJoined A' B' ↔ ∀ a ∈ A', ∀ b ∈ B', G.Adj a b := Iff.rfl

lemma isCojoined_def (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.IsCojoined A' B' ↔ ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj a b := Iff.rfl

@[simp, grind =] lemma isJoined_compl_iff (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.compl.IsJoined A' B' ↔ G.IsCojoined A' B' := Iff.rfl

@[simp, grind =] lemma isCojoined_compl_iff (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.compl.IsCojoined A' B' ↔ G.IsJoined A' B' := by simp [isCojoined_def, isJoined_def]

@[simp, grind =] lemma isJoined_swap_iff (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.swap.IsJoined B' A' ↔ G.IsJoined A' B' :=
  ⟨fun h a ha b hb ↦ h b hb a ha, fun h b hb a ha ↦ h a ha b hb⟩

@[simp, grind =] lemma isCojoined_swap_iff (G : BipartiteGraph A B) (A' : Set A) (B' : Set B) :
    G.swap.IsCojoined B' A' ↔ G.IsCojoined A' B' :=
  ⟨fun h a ha b hb ↦ h b hb a ha, fun h b hb a ha ↦ h a ha b hb⟩

lemma IsJoined.mono {G : BipartiteGraph A B} {A₁ A₂ : Set A} {B₁ B₂ : Set B}
    (h : G.IsJoined A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : G.IsJoined A₁ B₁ :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

lemma IsCojoined.mono {G : BipartiteGraph A B} {A₁ A₂ : Set A} {B₁ B₂ : Set B}
    (h : G.IsCojoined A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : G.IsCojoined A₁ B₁ :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

@[simp] lemma isJoined_empty_left (G : BipartiteGraph A B) (B' : Set B) : G.IsJoined ∅ B' :=
  fun _ ha ↦ False.elim ha

@[simp] lemma isJoined_empty_right (G : BipartiteGraph A B) (A' : Set A) : G.IsJoined A' ∅ :=
  fun _ _ _ hb ↦ False.elim hb

@[simp] lemma isCojoined_empty_left (G : BipartiteGraph A B) (B' : Set B) : G.IsCojoined ∅ B' :=
  fun _ ha ↦ False.elim ha

@[simp] lemma isCojoined_empty_right (G : BipartiteGraph A B) (A' : Set A) : G.IsCojoined A' ∅ :=
  fun _ _ _ hb ↦ False.elim hb

/-- Non-vacuity witness for `IsInducedSubgraphFree`: `matching 2` is induced-$2\Lambda_2$-free. -/
theorem isInducedSubgraphFree_matching_two_nLambda_two_two :
    (matching 2).IsInducedSubgraphFree (nLambda 2 2) := by
  rw [isInducedSubgraphFree_nLambda_two_iff (by omega)]
  intro a₁ a₂
  left
  have hsub : (matching 2).topNeighborSet a₁ \ (matching 2).topNeighborSet a₂ ⊆ {a₁} :=
    fun _ hb ↦ hb.1.symm
  calc ((matching 2).topNeighborSet a₁ \ (matching 2).topNeighborSet a₂).ncard
      ≤ ({a₁} : Set (Fin 2)).ncard := Set.ncard_le_ncard hsub
    _ = 1 := Set.ncard_singleton a₁
    _ < 2 := by omega

/-- Non-vacuity witness for `IsInducedSubgraphFree`: `coMatching 2` is induced-$2\Lambda_2$-free. -/
theorem isInducedSubgraphFree_coMatching_two_nLambda_two_two :
    (coMatching 2).IsInducedSubgraphFree (nLambda 2 2) := by
  rw [isInducedSubgraphFree_nLambda_two_iff (by omega)]
  intro a₁ a₂
  left
  have hsub : (coMatching 2).topNeighborSet a₁ \ (coMatching 2).topNeighborSet a₂ ⊆ {a₂} := by
    intro b hb
    have hnot : ¬ a₂ ≠ b := hb.2
    push Not at hnot
    exact hnot.symm
  calc ((coMatching 2).topNeighborSet a₁ \ (coMatching 2).topNeighborSet a₂).ncard
      ≤ ({a₂} : Set (Fin 2)).ncard := Set.ncard_le_ncard hsub
    _ = 1 := Set.ncard_singleton a₂
    _ < 2 := by omega

/-- Non-tautology witness for `IsInducedSubgraphFree`: `nLambda 2 2` is not induced-$2 K_2$-free. -/
theorem not_isInducedSubgraphFree_nLambda_two_two_matching_two :
    ¬ (nLambda 2 2).IsInducedSubgraphFree (matching 2) := by
  rw [← isInducedSubgraphFree_nLambda_one_iff]
  exact not_isInducedSubgraphFree_of_embedding (nLambdaEmbeddingOfLe le_rfl (by omega))

/-- Non-vacuity witness for `IsJoined` on `matching 2`: `{0}` and `{0}` are joined. -/
theorem isJoined_matching_two_singleton :
    (matching 2).IsJoined ({(0 : Fin 2)}) ({(0 : Fin 2)}) := by
  intro a ha b hb
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  exact rfl

/-- Non-tautology witness for `IsJoined` on `matching 2`: `Set.univ` and `Set.univ` are not
joined. -/
theorem not_isJoined_matching_two_univ :
    ¬ (matching 2).IsJoined Set.univ Set.univ := by
  intro h
  have h01 : (0 : Fin 2) = 1 := (matching_adj 2 0 1).mp (h 0 trivial 1 trivial)
  exact absurd h01 (by decide)

/-- Non-vacuity witness for `IsCojoined` on `coMatching 2`: `{0}` and `{0}` are co-joined. -/
theorem isCojoined_coMatching_two_singleton :
    (coMatching 2).IsCojoined ({(0 : Fin 2)}) ({(0 : Fin 2)}) := by
  intro a ha b hb
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, coMatching_adj]
  decide

/-- Non-tautology witness for `IsCojoined` on `coMatching 2`: `Set.univ` and `Set.univ` are not
co-joined. -/
theorem not_isCojoined_coMatching_two_univ :
    ¬ (coMatching 2).IsCojoined Set.univ Set.univ := by
  intro h
  exact h 0 trivial 1 trivial ((coMatching_adj 2 0 1).mpr (by decide))

end JoinedAndWitnesses

end BipartiteGraph
