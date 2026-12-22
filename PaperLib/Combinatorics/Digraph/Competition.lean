module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Competition Graphs, Common-Enemy Graphs, and Degree-Bounded Digraphs

Competition graphs, competition-common enemy (CCE) graphs, and degree-bounded (general and
acyclic) digraphs on arbitrary universe-polymorphic vertex types, building on
`PaperLib.Combinatorics.Digraph.{Basic, Acyclic, Copy}` and
`Mathlib.Combinatorics.SimpleGraph.Sum`:

1. **Competition graphs (`Digraph.competitionGraph`)**: undirected graph on `V` joining distinct
   vertices with a common out-neighbor, with monotonicity, empty/subsingleton vanishing,
   isomorphism transport, disjoint-union compatibility, sink isolation, and induced inclusion.
2. **CCE graphs (`Digraph.cceGraph`)**: undirected graph joining distinct vertices with both a
   common out-neighbor and a common in-neighbor, equal to
   `D.competitionGraph ⊓ D.reverse.competitionGraph`, with converse invariance, isomorphism
   transport, disjoint-union compatibility, and sink/source isolation.
3. **Degree-bounded digraphs (`Digraph.IsDegreeBounded`, `Digraph.IsAcyclicDegreeBounded`)**:
   loopless digraphs with finite in- and out-neighborhoods of sizes `≤ i` and `≤ j`, with
   `[Fintype V]` degree characterizations, downward closure, bound monotonicity, converse duality,
   induced subdigraphs, disjoint unions, isomorphism invariance, and `≤ 1` collapse.
4. **Simple-graph realization classes**: `SimpleGraph.IsBoundedCompetitionGraph`,
   `SimpleGraph.IsAcyclicCompetitionGraph`, `SimpleGraph.IsBoundedCCEGraph`, and
   `SimpleGraph.IsAcyclicCCEGraph`, with `≃g`-existence characterizations, isomorphism invariance,
   disjoint sums, CCE symmetry, and concrete separation witnesses on `Fin 2`, `Fin 3`, and `Fin 4`.

## Main declarations

- `Digraph.competitionGraph`, `Digraph.cceGraph`, `Digraph.IsDegreeBounded`,
  `Digraph.IsAcyclicDegreeBounded`
- `Digraph.Iso.competitionGraph`, `Digraph.Iso.cceGraph`, `Digraph.competitionGraph_sum`,
  `Digraph.cceGraph_sum`, `Digraph.isDegreeBounded_iff_degree`,
  `Digraph.isDegreeBounded_reverse_iff`, `Digraph.isDegreeBounded_sum_iff`
- `SimpleGraph.IsBoundedCompetitionGraph`, `SimpleGraph.IsAcyclicCompetitionGraph`,
  `SimpleGraph.IsBoundedCCEGraph`, `SimpleGraph.IsAcyclicCCEGraph`
- `SimpleGraph.isBoundedCCEGraph_iff_exists_iso`, `SimpleGraph.isAcyclicCCEGraph_iff_exists_iso`,
  `SimpleGraph.not_isBoundedCCEGraph_top_fin_two_one_one`,
  `SimpleGraph.exists_fin_four_nontrivial_isAcyclicCCEGraph`

## References

* Myungho Choi, Hojin Chu, Suh-Ryung Kim, *Competition-common enemy graphs of degree-bounded
  digraphs*, arXiv:2405.13363 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Digraph
section CompetitionAndCCE
variable {V W : Type*}

/-- The competition graph of `D`, joining distinct vertices with a common out-neighbor. -/
def competitionGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x : V, D.Adj u x ∧ D.Adj v x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Digraph.competitionGraph`. -/
lemma competitionGraph_def (D : Digraph V) :
    D.competitionGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ x : V, D.Adj u x ∧ D.Adj v x
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

/-- Adjacency characterization for `Digraph.competitionGraph`. -/
@[grind =] theorem competitionGraph_adj (D : Digraph V) (u v : V) :
    D.competitionGraph.Adj u v ↔ u ≠ v ∧ ∃ x : V, D.Adj u x ∧ D.Adj v x := .rfl

/-- Passing to competition graphs is monotone under spanning subdigraph inclusion. -/
@[gcongr, mono] theorem competitionGraph_mono : Monotone (competitionGraph (V := V)) :=
  fun _ _ h _ _ ⟨hne, x, hu, hv⟩ ↦ ⟨hne, x, h hu, h hv⟩

/-- The competition graph of the empty digraph `⊥` is `⊥`. -/
@[simp] theorem competitionGraph_bot : (⊥ : Digraph V).competitionGraph = ⊥ := by
  ext u v; simp [competitionGraph_adj]

/-- Every digraph on a subsingleton vertex type has empty competition graph. -/
theorem competitionGraph_eq_bot_of_subsingleton [Subsingleton V] (D : Digraph V) :
    D.competitionGraph = ⊥ := by
  ext u v; rw [competitionGraph_adj, SimpleGraph.bot_adj]; simp [Subsingleton.elim u v]

/-- A digraph isomorphism induces a graph isomorphism between competition graphs. -/
def Iso.competitionGraph {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.competitionGraph ≃g E.competitionGraph where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [competitionGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨y, huy, hvy⟩ ↦ ?_, fun ⟨x, hux, hvx⟩ ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := φ.surjective y
      exact ⟨x, φ.map_rel_iff.mp huy, φ.map_rel_iff.mp hvy⟩
    · exact ⟨φ x, φ.map_rel_iff.mpr hux, φ.map_rel_iff.mpr hvx⟩

/-- Forward evaluation of `Digraph.Iso.competitionGraph`. -/
@[simp] theorem Iso.competitionGraph_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (v : V) : φ.competitionGraph v = φ v := (rfl)

/-- Inverse evaluation of `Digraph.Iso.competitionGraph`. -/
@[simp] theorem Iso.competitionGraph_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (w : W) : φ.competitionGraph.symm w = φ.symm w := (rfl)

/-- The competition graph of `D₁.sum D₂` is the disjoint sum of the competition graphs. -/
@[simp] theorem competitionGraph_sum (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.sum D₂).competitionGraph = D₁.competitionGraph ⊕g D₂.competitionGraph := by
  ext x y
  rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
  · simp only [competitionGraph_adj, ne_eq, Sum.inl.injEq, SimpleGraph.sum_adj_inl]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨z, h₁, h₂⟩ ↦ by rcases z with u | w; exacts [⟨u, h₁, h₂⟩, h₁.elim],
        fun ⟨u, h₁, h₂⟩ ↦ ⟨.inl u, h₁, h₂⟩⟩
  · simp only [competitionGraph_adj, ne_eq, Sum.inl_ne_inr, not_false_eq_true, true_and,
      SimpleGraph.sum_adj, iff_false, not_exists, not_and]
    rintro (u | w) h₁ h₂ <;> [exact h₂; exact h₁]
  · simp only [competitionGraph_adj, ne_eq, Sum.inr_ne_inl, not_false_eq_true, true_and,
      SimpleGraph.sum_adj, iff_false, not_exists, not_and]
    rintro (u | w) h₁ h₂ <;> [exact h₁; exact h₂]
  · simp only [competitionGraph_adj, ne_eq, Sum.inr.injEq, SimpleGraph.sum_adj_inr]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨z, h₁, h₂⟩ ↦ by rcases z with u | w; exacts [h₁.elim, ⟨w, h₁, h₂⟩],
        fun ⟨w, h₁, h₂⟩ ↦ ⟨.inr w, h₁, h₂⟩⟩

/-- A sink vertex has no neighbors in `D.competitionGraph`. -/
theorem IsSink.not_adj_competitionGraph {D : Digraph V} {u : V} (h : D.IsSink u) (v : V) :
    ¬ D.competitionGraph.Adj u v := fun ⟨_, _, hux, _⟩ ↦ h _ hux

/-- The competition graph of an induced subdigraph embeds in the induced competition graph. -/
theorem competitionGraph_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).competitionGraph ≤ D.competitionGraph.induce S := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨hne, ⟨x, hx⟩, hux, hvx⟩
  exact ⟨fun heq ↦ hne (Subtype.ext heq), x, induce_adj.mp hux, induce_adj.mp hvx⟩

/-- The CCE graph of `D`, joining distinct vertices sharing both a common out-neighbor and a
common in-neighbor. -/
def cceGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (∃ x : V, D.Adj u x ∧ D.Adj v x) ∧ (∃ y : V, D.Adj y u ∧ D.Adj y v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩,
    h.2.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Digraph.cceGraph`. -/
lemma cceGraph_def (D : Digraph V) :
    D.cceGraph =
      { Adj := fun u v ↦
          u ≠ v ∧ (∃ x : V, D.Adj u x ∧ D.Adj v x) ∧ (∃ y : V, D.Adj y u ∧ D.Adj y v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩,
          h.2.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

/-- Adjacency characterization for `Digraph.cceGraph`. -/
@[grind =] theorem cceGraph_adj (D : Digraph V) (u v : V) :
    D.cceGraph.Adj u v ↔
      u ≠ v ∧ (∃ x : V, D.Adj u x ∧ D.Adj v x) ∧ (∃ y : V, D.Adj y u ∧ D.Adj y v) := .rfl

/-- The CCE graph equals `D.competitionGraph ⊓ D.reverse.competitionGraph`. -/
theorem cceGraph_eq_competitionGraph_inf_reverse (D : Digraph V) :
    D.cceGraph = D.competitionGraph ⊓ D.reverse.competitionGraph := by
  ext u v; simp only [cceGraph_adj, SimpleGraph.inf_adj, competitionGraph_adj, reverse_adj]; tauto

/-- Every CCE graph is a spanning subgraph of the competition graph. -/
theorem cceGraph_le_competitionGraph (D : Digraph V) : D.cceGraph ≤ D.competitionGraph := by
  rw [cceGraph_eq_competitionGraph_inf_reverse]; exact inf_le_left

/-- Every CCE graph is a spanning subgraph of the converse competition graph. -/
theorem cceGraph_le_competitionGraph_reverse (D : Digraph V) :
    D.cceGraph ≤ D.reverse.competitionGraph := by
  rw [cceGraph_eq_competitionGraph_inf_reverse]; exact inf_le_right

/-- Passing to CCE graphs is monotone under spanning subdigraph inclusion. -/
@[gcongr, mono] theorem cceGraph_mono : Monotone (cceGraph (V := V)) := fun _ _ h ↦ by
  rw [cceGraph_eq_competitionGraph_inf_reverse, cceGraph_eq_competitionGraph_inf_reverse]
  exact inf_le_inf (competitionGraph_mono h) (competitionGraph_mono (reverse_mono h))

/-- The CCE graph of the empty digraph `⊥` is `⊥`. -/
@[simp] theorem cceGraph_bot : (⊥ : Digraph V).cceGraph = ⊥ := by
  simp [cceGraph_eq_competitionGraph_inf_reverse]

/-- Every digraph on a subsingleton vertex type has empty CCE graph. -/
theorem cceGraph_eq_bot_of_subsingleton [Subsingleton V] (D : Digraph V) : D.cceGraph = ⊥ := by
  rw [cceGraph_eq_competitionGraph_inf_reverse, competitionGraph_eq_bot_of_subsingleton,
    competitionGraph_eq_bot_of_subsingleton, bot_inf_eq]

/-- Reversing all arcs preserves the CCE graph of a digraph. -/
@[simp] theorem cceGraph_reverse (D : Digraph V) : D.reverse.cceGraph = D.cceGraph := by
  rw [cceGraph_eq_competitionGraph_inf_reverse, cceGraph_eq_competitionGraph_inf_reverse,
    reverse_reverse, inf_comm]

/-- A digraph isomorphism induces a graph isomorphism between CCE graphs. -/
def Iso.cceGraph {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : D.cceGraph ≃g E.cceGraph where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    rw [cceGraph_eq_competitionGraph_inf_reverse, cceGraph_eq_competitionGraph_inf_reverse]
    simp only [SimpleGraph.inf_adj]
    let φrev : D.reverse.Iso E.reverse := ⟨φ.toEquiv, fun {_ _} ↦ φ.map_rel_iff⟩
    exact and_congr φ.competitionGraph.map_rel_iff φrev.competitionGraph.map_rel_iff

/-- Forward evaluation of `Digraph.Iso.cceGraph`. -/
@[simp] theorem Iso.cceGraph_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    φ.cceGraph v = φ v := (rfl)

/-- Inverse evaluation of `Digraph.Iso.cceGraph`. -/
@[simp] theorem Iso.cceGraph_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (w : W) :
    φ.cceGraph.symm w = φ.symm w := (rfl)

/-- The CCE graph of `D₁.sum D₂` is the disjoint sum of the CCE graphs. -/
@[simp] theorem cceGraph_sum (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.sum D₂).cceGraph = D₁.cceGraph ⊕g D₂.cceGraph := by
  have hrev : (D₁.sum D₂).reverse = D₁.reverse.sum D₂.reverse := by
    ext x y; cases x <;> cases y <;> simp
  rw [cceGraph_eq_competitionGraph_inf_reverse, hrev, competitionGraph_sum, competitionGraph_sum,
    cceGraph_eq_competitionGraph_inf_reverse, cceGraph_eq_competitionGraph_inf_reverse]
  ext x y; cases x <;> cases y <;> simp [SimpleGraph.sum_adj]

/-- A sink vertex has no neighbors in `D.cceGraph`. -/
theorem IsSink.not_adj_cceGraph {D : Digraph V} {u : V} (h : D.IsSink u) (v : V) :
    ¬ D.cceGraph.Adj u v :=
  fun hadj ↦ h.not_adj_competitionGraph v (D.cceGraph_le_competitionGraph hadj)

/-- A source vertex has no neighbors in `D.cceGraph`. -/
theorem IsSource.not_adj_cceGraph {D : Digraph V} {u : V} (h : D.IsSource u) (v : V) :
    ¬ D.cceGraph.Adj u v := by
  rw [← D.cceGraph_reverse]
  exact fun hadj ↦ (isSink_reverse_iff.mpr h).not_adj_competitionGraph v
    (D.reverse.cceGraph_le_competitionGraph hadj)

/-- The CCE graph of an induced subdigraph is a subgraph of the induced CCE graph. -/
theorem cceGraph_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).cceGraph ≤ D.cceGraph.induce S := by
  rw [cceGraph_eq_competitionGraph_inf_reverse, cceGraph_eq_competitionGraph_inf_reverse,
    reverse_induce]
  intro u v ⟨h₁, h₂⟩
  exact ⟨competitionGraph_induce_le D S h₁, competitionGraph_induce_le D.reverse S h₂⟩

end CompetitionAndCCE

section DegreeBounded
variable {V W : Type*}

/-- A digraph `D` is `(i, j)`-degree-bounded if it is loopless and every vertex has finite
in-neighborhood of cardinality `≤ i` and finite out-neighborhood of cardinality `≤ j`. -/
def IsDegreeBounded (i j : ℕ) (D : Digraph V) : Prop :=
  D.IsLoopless ∧
    ∀ v : V,
      (D.inNeighborSet v).Finite ∧ (D.inNeighborSet v).ncard ≤ i ∧
        (D.outNeighborSet v).Finite ∧ (D.outNeighborSet v).ncard ≤ j

/-- Definitional unfolding of `Digraph.IsDegreeBounded`. -/
lemma isDegreeBounded_def (i j : ℕ) (D : Digraph V) :
    D.IsDegreeBounded i j =
      (D.IsLoopless ∧
        ∀ v : V,
          (D.inNeighborSet v).Finite ∧ (D.inNeighborSet v).ncard ≤ i ∧
            (D.outNeighborSet v).Finite ∧ (D.outNeighborSet v).ncard ≤ j) := (rfl)

/-- Characterization of `Digraph.IsDegreeBounded`. -/
@[grind =] theorem isDegreeBounded_iff {i j : ℕ} {D : Digraph V} :
    D.IsDegreeBounded i j ↔
      D.IsLoopless ∧
        ∀ v : V,
          (D.inNeighborSet v).Finite ∧ (D.inNeighborSet v).ncard ≤ i ∧
            (D.outNeighborSet v).Finite ∧ (D.outNeighborSet v).ncard ≤ j := .rfl

/-- On a finite vertex type, `(i, j)`-degree-boundedness coincides with looplessness and
`inDegree v ≤ i` and `outDegree v ≤ j` for every vertex `v`. -/
theorem isDegreeBounded_iff_degree [Fintype V] {i j : ℕ} {D : Digraph V} :
    D.IsDegreeBounded i j ↔ D.IsLoopless ∧ ∀ v : V, D.inDegree v ≤ i ∧ D.outDegree v ≤ j := by
  simp only [isDegreeBounded_iff, inDegree_def, outDegree_def]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ ⟨(h v).2.1, (h v).2.2.2⟩,
      fun h v ↦ ⟨Set.toFinite _, (h v).1, Set.toFinite _, (h v).2⟩⟩

/-- A degree-bounded digraph is loopless. -/
theorem IsDegreeBounded.isLoopless {i j : ℕ} {D : Digraph V} (h : D.IsDegreeBounded i j) :
    D.IsLoopless := h.1

/-- Every vertex in a degree-bounded digraph has finite in-neighborhood. -/
theorem IsDegreeBounded.inNeighborSet_finite {i j : ℕ} {D : Digraph V}
    (h : D.IsDegreeBounded i j) (v : V) : (D.inNeighborSet v).Finite := (h.2 v).1

/-- Every vertex in an `(i, j)`-degree-bounded digraph has at most `i` in-neighbors. -/
theorem IsDegreeBounded.ncard_inNeighborSet_le {i j : ℕ} {D : Digraph V}
    (h : D.IsDegreeBounded i j) (v : V) : (D.inNeighborSet v).ncard ≤ i := (h.2 v).2.1

/-- Every vertex in a degree-bounded digraph has finite out-neighborhood. -/
theorem IsDegreeBounded.outNeighborSet_finite {i j : ℕ} {D : Digraph V}
    (h : D.IsDegreeBounded i j) (v : V) : (D.outNeighborSet v).Finite := (h.2 v).2.2.1

/-- Every vertex in an `(i, j)`-degree-bounded digraph has at most `j` out-neighbors. -/
theorem IsDegreeBounded.ncard_outNeighborSet_le {i j : ℕ} {D : Digraph V}
    (h : D.IsDegreeBounded i j) (v : V) : (D.outNeighborSet v).ncard ≤ j := (h.2 v).2.2.2

/-- On a finite vertex type, `D.inDegree v ≤ i`. -/
theorem IsDegreeBounded.inDegree_le [Fintype V] {i j : ℕ} {D : Digraph V}
    (h : D.IsDegreeBounded i j) (v : V) : D.inDegree v ≤ i :=
  ((isDegreeBounded_iff_degree.mp h).2 v).1

/-- On a finite vertex type, `D.outDegree v ≤ j`. -/
theorem IsDegreeBounded.outDegree_le [Fintype V] {i j : ℕ} {D : Digraph V}
    (h : D.IsDegreeBounded i j) (v : V) : D.outDegree v ≤ j :=
  ((isDegreeBounded_iff_degree.mp h).2 v).2

/-- Degree-boundedness is downward closed under spanning subdigraph inclusion. -/
theorem IsDegreeBounded.anti {D₁ D₂ : Digraph V} {i j : ℕ} (hle : D₁ ≤ D₂)
    (h : D₂.IsDegreeBounded i j) : D₁.IsDegreeBounded i j := by
  refine ⟨h.isLoopless.anti hle, fun v ↦ ?_⟩
  have hin : D₁.inNeighborSet v ⊆ D₂.inNeighborSet v := fun _ hu ↦ hle hu
  have hout : D₁.outNeighborSet v ⊆ D₂.outNeighborSet v := fun _ hw ↦ hle hw
  exact ⟨(h.inNeighborSet_finite v).subset hin,
    (Set.ncard_le_ncard hin (h.inNeighborSet_finite v)).trans (h.ncard_inNeighborSet_le v),
    (h.outNeighborSet_finite v).subset hout,
    (Set.ncard_le_ncard hout (h.outNeighborSet_finite v)).trans (h.ncard_outNeighborSet_le v)⟩

/-- Increasing the degree bounds preserves degree-boundedness. -/
theorem IsDegreeBounded.mono_bounds {D : Digraph V} {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂)
    (hj : j₁ ≤ j₂) (h : D.IsDegreeBounded i₁ j₁) : D.IsDegreeBounded i₂ j₂ :=
  ⟨h.isLoopless, fun v ↦ ⟨h.inNeighborSet_finite v, (h.ncard_inNeighborSet_le v).trans hi,
    h.outNeighborSet_finite v, (h.ncard_outNeighborSet_le v).trans hj⟩⟩

/-- Arc reversal swaps the in-degree and out-degree bounds. -/
@[simp] theorem isDegreeBounded_reverse_iff {D : Digraph V} {i j : ℕ} :
    D.reverse.IsDegreeBounded i j ↔ D.IsDegreeBounded j i := by
  simp only [isDegreeBounded_iff, isLoopless_reverse_iff, inNeighborSet_reverse,
    outNeighborSet_reverse]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ ⟨(h v).2.2.1, (h v).2.2.2, (h v).1, (h v).2.1⟩,
      fun h v ↦ ⟨(h v).2.2.1, (h v).2.2.2, (h v).1, (h v).2.1⟩⟩

/-- Reversing an `(i, j)`-degree-bounded digraph yields a `(j, i)`-degree-bounded digraph. -/
theorem IsDegreeBounded.reverse {D : Digraph V} {i j : ℕ} (h : D.IsDegreeBounded i j) :
    D.reverse.IsDegreeBounded j i := isDegreeBounded_reverse_iff.mpr h

/-- Induced subdigraphs inherit `(i, j)`-degree-boundedness. -/
theorem IsDegreeBounded.induce {D : Digraph V} {i j : ℕ} (h : D.IsDegreeBounded i j)
    (S : Set V) : (D.induce S).IsDegreeBounded i j := by
  refine ⟨h.isLoopless.induce S, fun v ↦ ?_⟩
  have hin : Subtype.val '' (D.induce S).inNeighborSet v ⊆ D.inNeighborSet v.val := by
    rintro _ ⟨u, hu, rfl⟩; exact induce_adj.mp hu
  have hout : Subtype.val '' (D.induce S).outNeighborSet v ⊆ D.outNeighborSet v.val := by
    rintro _ ⟨w, hw, rfl⟩; exact induce_adj.mp hw
  refine ⟨((h.inNeighborSet_finite v.val).subset hin).of_finite_image
      Subtype.val_injective.injOn, ?_,
    ((h.outNeighborSet_finite v.val).subset hout).of_finite_image
      Subtype.val_injective.injOn, ?_⟩
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hin (h.inNeighborSet_finite v.val)).trans
        (h.ncard_inNeighborSet_le v.val)
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hout (h.outNeighborSet_finite v.val)).trans
      (h.ncard_outNeighborSet_le v.val)

private theorem isLoopless_sum_iff {D₁ : Digraph V} {D₂ : Digraph W} :
    (D₁.sum D₂).IsLoopless ↔ D₁.IsLoopless ∧ D₂.IsLoopless :=
  ⟨fun h ↦ ⟨fun u hu ↦ h (.inl u) hu, fun w hw ↦ h (.inr w) hw⟩,
    fun ⟨h₁, h₂⟩ x ↦ by cases x with | inl u => exact h₁ u | inr w => exact h₂ w⟩

/-- A disjoint union `D₁.sum D₂` is `(i, j)`-degree-bounded iff both summands are. -/
@[simp] theorem isDegreeBounded_sum_iff {D₁ : Digraph V} {D₂ : Digraph W} {i j : ℕ} :
    (D₁.sum D₂).IsDegreeBounded i j ↔ D₁.IsDegreeBounded i j ∧ D₂.IsDegreeBounded i j := by
  have hinL : ∀ u : V, (D₁.sum D₂).inNeighborSet (.inl u) = Sum.inl '' D₁.inNeighborSet u :=
    fun u ↦ by ext x; cases x <;> simp
  have hinR : ∀ w : W, (D₁.sum D₂).inNeighborSet (.inr w) = Sum.inr '' D₂.inNeighborSet w :=
    fun w ↦ by ext x; cases x <;> simp
  have houtL : ∀ u : V, (D₁.sum D₂).outNeighborSet (.inl u) = Sum.inl '' D₁.outNeighborSet u :=
    fun u ↦ by ext x; cases x <;> simp
  have houtR : ∀ w : W, (D₁.sum D₂).outNeighborSet (.inr w) = Sum.inr '' D₂.outNeighborSet w :=
    fun w ↦ by ext x; cases x <;> simp
  rw [isDegreeBounded_iff (D := D₁.sum D₂), isDegreeBounded_iff (D := D₁),
    isDegreeBounded_iff (D := D₂), isLoopless_sum_iff]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hd⟩ ↦ ⟨⟨h₁, fun u ↦ ?_⟩, ⟨h₂, fun w ↦ ?_⟩⟩,
    fun ⟨⟨h₁, hd₁⟩, ⟨h₂, hd₂⟩⟩ ↦ ⟨⟨h₁, h₂⟩, fun x ↦ ?_⟩⟩
  · simpa [hinL, houtL, Set.finite_image_iff Sum.inl_injective.injOn,
      Set.ncard_image_of_injective _ Sum.inl_injective] using hd (.inl u)
  · simpa [hinR, houtR, Set.finite_image_iff Sum.inr_injective.injOn,
      Set.ncard_image_of_injective _ Sum.inr_injective] using hd (.inr w)
  · cases x with
    | inl u => simpa [hinL, houtL, Set.finite_image_iff Sum.inl_injective.injOn,
        Set.ncard_image_of_injective _ Sum.inl_injective] using hd₁ u
    | inr w => simpa [hinR, houtR, Set.finite_image_iff Sum.inr_injective.injOn,
        Set.ncard_image_of_injective _ Sum.inr_injective] using hd₂ w

/-- Disjoint unions preserve `(i, j)`-degree-boundedness. -/
theorem IsDegreeBounded.sum {D₁ : Digraph V} {D₂ : Digraph W} {i j : ℕ}
    (h₁ : D₁.IsDegreeBounded i j) (h₂ : D₂.IsDegreeBounded i j) :
    (D₁.sum D₂).IsDegreeBounded i j := isDegreeBounded_sum_iff.mpr ⟨h₁, h₂⟩

/-- The empty digraph `⊥` is `(i, j)`-degree-bounded for all `i, j : ℕ`. -/
@[simp] theorem isDegreeBounded_bot (i j : ℕ) : (⊥ : Digraph V).IsDegreeBounded i j :=
  ⟨isLoopless_bot, fun _ ↦ ⟨Set.finite_empty, by simp, Set.finite_empty, by simp⟩⟩

/-- Digraph isomorphisms preserve and reflect `(i, j)`-degree-boundedness. -/
theorem Iso.isDegreeBounded_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {i j : ℕ} :
    D.IsDegreeBounded i j ↔ E.IsDegreeBounded i j := by
  have hin : ∀ v : V, E.inNeighborSet (φ v) = φ '' D.inNeighborSet v := fun v ↦ by
    ext y; refine ⟨fun hy ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu⟩
    obtain ⟨u, rfl⟩ := φ.surjective y; exact ⟨u, φ.map_rel_iff.mp hy, rfl⟩
  have hout : ∀ v : V, E.outNeighborSet (φ v) = φ '' D.outNeighborSet v := fun v ↦ by
    ext y; refine ⟨fun hy ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu⟩
    obtain ⟨u, rfl⟩ := φ.surjective y; exact ⟨u, φ.map_rel_iff.mp hy, rfl⟩
  rw [Digraph.isDegreeBounded_iff, Digraph.isDegreeBounded_iff, φ.isLoopless_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    simpa [hin, hout, Set.finite_image_iff φ.injective.injOn,
      Set.ncard_image_of_injective _ φ.injective] using h v
  · simpa [hin, hout, Set.finite_image_iff φ.injective.injOn,
      Set.ncard_image_of_injective _ φ.injective] using h (φ v)

/-- Any digraph with in-degree bound `i ≤ 1` has empty competition graph. -/
theorem IsDegreeBounded.competitionGraph_eq_bot_of_le_one {D : Digraph V} {i j : ℕ}
    (h : D.IsDegreeBounded i j) (hi : i ≤ 1) : D.competitionGraph = ⊥ := by
  ext u v; simp only [competitionGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
  intro hne x hux hvx
  exact hne ((Set.ncard_le_one_iff (h.inNeighborSet_finite x)).mp
    ((h.ncard_inNeighborSet_le x).trans hi) hux hvx)

/-- Any `(i, j)`-degree-bounded digraph with `i ≤ 1` or `j ≤ 1` has empty CCE graph. -/
theorem IsDegreeBounded.cceGraph_eq_bot_of_le_one {D : Digraph V} {i j : ℕ}
    (h : D.IsDegreeBounded i j) (hij : i ≤ 1 ∨ j ≤ 1) : D.cceGraph = ⊥ := by
  rcases hij with hi | hj
  · exact le_bot_iff.mp ((D.cceGraph_le_competitionGraph).trans_eq
      (h.competitionGraph_eq_bot_of_le_one hi))
  · rw [← D.cceGraph_reverse]
    exact le_bot_iff.mp ((D.reverse.cceGraph_le_competitionGraph).trans_eq
      (h.reverse.competitionGraph_eq_bot_of_le_one hj))

/-- A digraph `D` is acyclic `(i, j)`-degree-bounded if it is acyclic and `(i, j)`-degree-bounded.
-/
def IsAcyclicDegreeBounded (i j : ℕ) (D : Digraph V) : Prop :=
  D.IsAcyclic ∧ D.IsDegreeBounded i j

/-- Definitional unfolding of `Digraph.IsAcyclicDegreeBounded`. -/
lemma isAcyclicDegreeBounded_def (i j : ℕ) (D : Digraph V) :
    D.IsAcyclicDegreeBounded i j = (D.IsAcyclic ∧ D.IsDegreeBounded i j) := (rfl)

/-- Characterization of `Digraph.IsAcyclicDegreeBounded`. -/
@[grind =] theorem isAcyclicDegreeBounded_iff {i j : ℕ} {D : Digraph V} :
    D.IsAcyclicDegreeBounded i j ↔ D.IsAcyclic ∧ D.IsDegreeBounded i j := .rfl

/-- An acyclic degree-bounded digraph is acyclic. -/
theorem IsAcyclicDegreeBounded.isAcyclic {i j : ℕ} {D : Digraph V}
    (h : D.IsAcyclicDegreeBounded i j) : D.IsAcyclic := h.1

/-- An acyclic degree-bounded digraph is degree-bounded. -/
theorem IsAcyclicDegreeBounded.isDegreeBounded {i j : ℕ} {D : Digraph V}
    (h : D.IsAcyclicDegreeBounded i j) : D.IsDegreeBounded i j := h.2

/-- An acyclic degree-bounded digraph is loopless. -/
theorem IsAcyclicDegreeBounded.isLoopless {i j : ℕ} {D : Digraph V}
    (h : D.IsAcyclicDegreeBounded i j) : D.IsLoopless := h.2.isLoopless

/-- Acyclic degree-boundedness is downward closed under spanning subdigraph inclusion. -/
theorem IsAcyclicDegreeBounded.anti {D₁ D₂ : Digraph V} {i j : ℕ} (hle : D₁ ≤ D₂)
    (h : D₂.IsAcyclicDegreeBounded i j) : D₁.IsAcyclicDegreeBounded i j :=
  ⟨h.isAcyclic.anti hle, h.isDegreeBounded.anti hle⟩

/-- Increasing the degree bounds preserves acyclic degree-boundedness. -/
theorem IsAcyclicDegreeBounded.mono_bounds {D : Digraph V} {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂)
    (hj : j₁ ≤ j₂) (h : D.IsAcyclicDegreeBounded i₁ j₁) : D.IsAcyclicDegreeBounded i₂ j₂ :=
  ⟨h.isAcyclic, h.isDegreeBounded.mono_bounds hi hj⟩

/-- Arc reversal preserves acyclicity and swaps the degree bounds. -/
@[simp] theorem isAcyclicDegreeBounded_reverse_iff {D : Digraph V} {i j : ℕ} :
    D.reverse.IsAcyclicDegreeBounded i j ↔ D.IsAcyclicDegreeBounded j i := by
  simp only [isAcyclicDegreeBounded_iff, isAcyclic_reverse_iff, isDegreeBounded_reverse_iff]

/-- Reversing an acyclic `(i, j)`-degree-bounded digraph yields an acyclic
`(j, i)`-degree-bounded digraph. -/
theorem IsAcyclicDegreeBounded.reverse {D : Digraph V} {i j : ℕ}
    (h : D.IsAcyclicDegreeBounded i j) : D.reverse.IsAcyclicDegreeBounded j i :=
  isAcyclicDegreeBounded_reverse_iff.mpr h

/-- Induced subdigraphs inherit acyclic `(i, j)`-degree-boundedness. -/
theorem IsAcyclicDegreeBounded.induce {D : Digraph V} {i j : ℕ}
    (h : D.IsAcyclicDegreeBounded i j) (S : Set V) : (D.induce S).IsAcyclicDegreeBounded i j :=
  ⟨h.isAcyclic.induce S, h.isDegreeBounded.induce S⟩

/-- A disjoint union `D₁.sum D₂` is acyclic `(i, j)`-degree-bounded iff both summands are. -/
@[simp] theorem isAcyclicDegreeBounded_sum_iff {D₁ : Digraph V} {D₂ : Digraph W} {i j : ℕ} :
    (D₁.sum D₂).IsAcyclicDegreeBounded i j ↔
      D₁.IsAcyclicDegreeBounded i j ∧ D₂.IsAcyclicDegreeBounded i j := by
  simp only [isAcyclicDegreeBounded_iff, isAcyclic_sum_iff, isDegreeBounded_sum_iff]; tauto

/-- Disjoint unions preserve acyclic `(i, j)`-degree-boundedness. -/
theorem IsAcyclicDegreeBounded.sum {D₁ : Digraph V} {D₂ : Digraph W} {i j : ℕ}
    (h₁ : D₁.IsAcyclicDegreeBounded i j) (h₂ : D₂.IsAcyclicDegreeBounded i j) :
    (D₁.sum D₂).IsAcyclicDegreeBounded i j := isAcyclicDegreeBounded_sum_iff.mpr ⟨h₁, h₂⟩

/-- The empty digraph `⊥` is acyclic `(i, j)`-degree-bounded for all `i, j : ℕ`. -/
@[simp] theorem isAcyclicDegreeBounded_bot (i j : ℕ) :
    (⊥ : Digraph V).IsAcyclicDegreeBounded i j := ⟨isAcyclic_bot, isDegreeBounded_bot i j⟩

/-- Digraph isomorphisms preserve and reflect acyclic `(i, j)`-degree-boundedness. -/
theorem Iso.isAcyclicDegreeBounded_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {i j : ℕ} :
    D.IsAcyclicDegreeBounded i j ↔ E.IsAcyclicDegreeBounded i j :=
  and_congr φ.isAcyclic_iff φ.isDegreeBounded_iff

end DegreeBounded
end Digraph

namespace SimpleGraph
section GraphClasses
variable {V W : Type*}

/-- A simple graph `G` is an `(i, j)`-bounded competition graph if `G = D.competitionGraph` for
some `(i, j)`-degree-bounded digraph `D` on `V`. -/
def IsBoundedCompetitionGraph (i j : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsDegreeBounded i j ∧ D.competitionGraph = G

/-- Definitional unfolding of `SimpleGraph.IsBoundedCompetitionGraph`. -/
lemma isBoundedCompetitionGraph_def (i j : ℕ) (G : SimpleGraph V) :
    G.IsBoundedCompetitionGraph i j =
      (∃ D : Digraph V, D.IsDegreeBounded i j ∧ D.competitionGraph = G) := (rfl)

/-- Characterization of `SimpleGraph.IsBoundedCompetitionGraph`. -/
@[grind =] theorem isBoundedCompetitionGraph_iff {i j : ℕ} {G : SimpleGraph V} :
    G.IsBoundedCompetitionGraph i j ↔
      ∃ D : Digraph V, D.IsDegreeBounded i j ∧ D.competitionGraph = G := .rfl

/-- A simple graph `G` is an `(i, j)`-acyclic competition graph if `G = D.competitionGraph` for
some acyclic `(i, j)`-degree-bounded digraph `D` on `V`. -/
def IsAcyclicCompetitionGraph (i j : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ D.competitionGraph = G

/-- Definitional unfolding of `SimpleGraph.IsAcyclicCompetitionGraph`. -/
lemma isAcyclicCompetitionGraph_def (i j : ℕ) (G : SimpleGraph V) :
    G.IsAcyclicCompetitionGraph i j =
      (∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ D.competitionGraph = G) := (rfl)

/-- Characterization of `SimpleGraph.IsAcyclicCompetitionGraph`. -/
@[grind =] theorem isAcyclicCompetitionGraph_iff {i j : ℕ} {G : SimpleGraph V} :
    G.IsAcyclicCompetitionGraph i j ↔
      ∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ D.competitionGraph = G := .rfl

/-- A simple graph `G` is an `(i, j)`-bounded CCE graph if `G = D.cceGraph` for some
`(i, j)`-degree-bounded digraph `D` on `V`. -/
def IsBoundedCCEGraph (i j : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsDegreeBounded i j ∧ D.cceGraph = G

/-- Definitional unfolding of `SimpleGraph.IsBoundedCCEGraph`. -/
lemma isBoundedCCEGraph_def (i j : ℕ) (G : SimpleGraph V) :
    G.IsBoundedCCEGraph i j =
      (∃ D : Digraph V, D.IsDegreeBounded i j ∧ D.cceGraph = G) := (rfl)

/-- Characterization of `SimpleGraph.IsBoundedCCEGraph`. -/
@[grind =] theorem isBoundedCCEGraph_iff {i j : ℕ} {G : SimpleGraph V} :
    G.IsBoundedCCEGraph i j ↔
      ∃ D : Digraph V, D.IsDegreeBounded i j ∧ D.cceGraph = G := .rfl

/-- A simple graph `G` is an `(i, j)`-acyclic CCE graph if `G = D.cceGraph` for some acyclic
`(i, j)`-degree-bounded digraph `D` on `V`. -/
def IsAcyclicCCEGraph (i j : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ D.cceGraph = G

/-- Definitional unfolding of `SimpleGraph.IsAcyclicCCEGraph`. -/
lemma isAcyclicCCEGraph_def (i j : ℕ) (G : SimpleGraph V) :
    G.IsAcyclicCCEGraph i j =
      (∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ D.cceGraph = G) := (rfl)

/-- Characterization of `SimpleGraph.IsAcyclicCCEGraph`. -/
@[grind =] theorem isAcyclicCCEGraph_iff {i j : ℕ} {G : SimpleGraph V} :
    G.IsAcyclicCCEGraph i j ↔
      ∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ D.cceGraph = G := .rfl

/-- Every `(i, j)`-acyclic competition graph is an `(i, j)`-bounded competition graph. -/
theorem IsAcyclicCompetitionGraph.isBoundedCompetitionGraph {i j : ℕ} {G : SimpleGraph V}
    (h : G.IsAcyclicCompetitionGraph i j) : G.IsBoundedCompetitionGraph i j := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D, hD.isDegreeBounded, rfl⟩

/-- Increasing degree bounds preserves `IsBoundedCompetitionGraph`. -/
theorem IsBoundedCompetitionGraph.mono_bounds {i₁ i₂ j₁ j₂ : ℕ} {G : SimpleGraph V}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h : G.IsBoundedCompetitionGraph i₁ j₁) :
    G.IsBoundedCompetitionGraph i₂ j₂ := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D, hD.mono_bounds hi hj, rfl⟩

/-- Increasing degree bounds preserves `IsAcyclicCompetitionGraph`. -/
theorem IsAcyclicCompetitionGraph.mono_bounds {i₁ i₂ j₁ j₂ : ℕ} {G : SimpleGraph V}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h : G.IsAcyclicCompetitionGraph i₁ j₁) :
    G.IsAcyclicCompetitionGraph i₂ j₂ := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D, hD.mono_bounds hi hj, rfl⟩

/-- Every `(i, j)`-acyclic CCE graph is an `(i, j)`-bounded CCE graph. -/
theorem IsAcyclicCCEGraph.isBoundedCCEGraph {i j : ℕ} {G : SimpleGraph V}
    (h : G.IsAcyclicCCEGraph i j) : G.IsBoundedCCEGraph i j := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D, hD.isDegreeBounded, rfl⟩

/-- Increasing degree bounds preserves `IsBoundedCCEGraph`. -/
theorem IsBoundedCCEGraph.mono_bounds {i₁ i₂ j₁ j₂ : ℕ} {G : SimpleGraph V}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h : G.IsBoundedCCEGraph i₁ j₁) :
    G.IsBoundedCCEGraph i₂ j₂ := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D, hD.mono_bounds hi hj, rfl⟩

/-- Increasing degree bounds preserves `IsAcyclicCCEGraph`. -/
theorem IsAcyclicCCEGraph.mono_bounds {i₁ i₂ j₁ j₂ : ℕ} {G : SimpleGraph V}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h : G.IsAcyclicCCEGraph i₁ j₁) :
    G.IsAcyclicCCEGraph i₂ j₂ := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D, hD.mono_bounds hi hj, rfl⟩

/-- The empty graph `⊥` is an `(i, j)`-bounded competition graph for all `i, j : ℕ`. -/
@[simp] theorem isBoundedCompetitionGraph_bot (i j : ℕ) :
    (⊥ : SimpleGraph V).IsBoundedCompetitionGraph i j :=
  ⟨⊥, Digraph.isDegreeBounded_bot i j, Digraph.competitionGraph_bot⟩

/-- The empty graph `⊥` is an `(i, j)`-acyclic competition graph for all `i, j : ℕ`. -/
@[simp] theorem isAcyclicCompetitionGraph_bot (i j : ℕ) :
    (⊥ : SimpleGraph V).IsAcyclicCompetitionGraph i j :=
  ⟨⊥, Digraph.isAcyclicDegreeBounded_bot i j, Digraph.competitionGraph_bot⟩

/-- The empty graph `⊥` is an `(i, j)`-bounded CCE graph for all `i, j : ℕ`. -/
@[simp] theorem isBoundedCCEGraph_bot (i j : ℕ) :
    (⊥ : SimpleGraph V).IsBoundedCCEGraph i j :=
  ⟨⊥, Digraph.isDegreeBounded_bot i j, Digraph.cceGraph_bot⟩

/-- The empty graph `⊥` is an `(i, j)`-acyclic CCE graph for all `i, j : ℕ`. -/
@[simp] theorem isAcyclicCCEGraph_bot (i j : ℕ) :
    (⊥ : SimpleGraph V).IsAcyclicCCEGraph i j :=
  ⟨⊥, Digraph.isAcyclicDegreeBounded_bot i j, Digraph.cceGraph_bot⟩

/-- Disjoint sums preserve `IsBoundedCompetitionGraph`. -/
theorem IsBoundedCompetitionGraph.sum {i j : ℕ} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsBoundedCompetitionGraph i j) (h₂ : G₂.IsBoundedCompetitionGraph i j) :
    (G₁ ⊕g G₂).IsBoundedCompetitionGraph i j := by
  rcases h₁ with ⟨D₁, hD₁, rfl⟩; rcases h₂ with ⟨D₂, hD₂, rfl⟩
  exact ⟨D₁.sum D₂, hD₁.sum hD₂, Digraph.competitionGraph_sum D₁ D₂⟩

/-- Disjoint sums preserve `IsAcyclicCompetitionGraph`. -/
theorem IsAcyclicCompetitionGraph.sum {i j : ℕ} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsAcyclicCompetitionGraph i j) (h₂ : G₂.IsAcyclicCompetitionGraph i j) :
    (G₁ ⊕g G₂).IsAcyclicCompetitionGraph i j := by
  rcases h₁ with ⟨D₁, hD₁, rfl⟩; rcases h₂ with ⟨D₂, hD₂, rfl⟩
  exact ⟨D₁.sum D₂, hD₁.sum hD₂, Digraph.competitionGraph_sum D₁ D₂⟩

/-- Disjoint sums preserve `IsBoundedCCEGraph`. -/
theorem IsBoundedCCEGraph.sum {i j : ℕ} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsBoundedCCEGraph i j) (h₂ : G₂.IsBoundedCCEGraph i j) :
    (G₁ ⊕g G₂).IsBoundedCCEGraph i j := by
  rcases h₁ with ⟨D₁, hD₁, rfl⟩; rcases h₂ with ⟨D₂, hD₂, rfl⟩
  exact ⟨D₁.sum D₂, hD₁.sum hD₂, Digraph.cceGraph_sum D₁ D₂⟩

/-- Disjoint sums preserve `IsAcyclicCCEGraph`. -/
theorem IsAcyclicCCEGraph.sum {i j : ℕ} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsAcyclicCCEGraph i j) (h₂ : G₂.IsAcyclicCCEGraph i j) :
    (G₁ ⊕g G₂).IsAcyclicCCEGraph i j := by
  rcases h₁ with ⟨D₁, hD₁, rfl⟩; rcases h₂ with ⟨D₂, hD₂, rfl⟩
  exact ⟨D₁.sum D₂, hD₁.sum hD₂, Digraph.cceGraph_sum D₁ D₂⟩

/-- Reversing a witnessing digraph swaps the bounds `(i, j)` in `IsBoundedCCEGraph`. -/
theorem IsBoundedCCEGraph.symm {i j : ℕ} {G : SimpleGraph V} (h : G.IsBoundedCCEGraph i j) :
    G.IsBoundedCCEGraph j i := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D.reverse, hD.reverse, D.cceGraph_reverse⟩

/-- Being an `(i, j)`-bounded CCE graph is symmetric in `i` and `j`. -/
theorem isBoundedCCEGraph_comm {i j : ℕ} {G : SimpleGraph V} :
    G.IsBoundedCCEGraph i j ↔ G.IsBoundedCCEGraph j i :=
  ⟨IsBoundedCCEGraph.symm, IsBoundedCCEGraph.symm⟩

/-- Reversing a witnessing digraph swaps the bounds `(i, j)` in `IsAcyclicCCEGraph`. -/
theorem IsAcyclicCCEGraph.symm {i j : ℕ} {G : SimpleGraph V} (h : G.IsAcyclicCCEGraph i j) :
    G.IsAcyclicCCEGraph j i := by
  rcases h with ⟨D, hD, rfl⟩; exact ⟨D.reverse, hD.reverse, D.cceGraph_reverse⟩

/-- Being an `(i, j)`-acyclic CCE graph is symmetric in `i` and `j`. -/
theorem isAcyclicCCEGraph_comm {i j : ℕ} {G : SimpleGraph V} :
    G.IsAcyclicCCEGraph i j ↔ G.IsAcyclicCCEGraph j i :=
  ⟨IsAcyclicCCEGraph.symm, IsAcyclicCCEGraph.symm⟩

private def pullDigraph {V W : Type*} (D : Digraph W) (e : V ≃ W) : Digraph V where
  Adj u v := D.Adj (e u) (e v)

private def pullDigraphIso {V W : Type*} (D : Digraph W) (e : V ≃ W) :
    (pullDigraph D e).Iso D where toEquiv := e; map_rel_iff' := .rfl

private theorem pullDigraph_competitionGraph_eq {V W : Type*} {D : Digraph W}
    {G : SimpleGraph V} (φ : D.competitionGraph ≃g G) :
    (pullDigraph D φ.symm.toEquiv).competitionGraph = G := by
  ext u v
  have hcomp := (pullDigraphIso D φ.symm.toEquiv).competitionGraph.map_rel_iff (a := u) (b := v)
  simpa using hcomp.symm.trans (φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)).symm

private theorem pullDigraph_cceGraph_eq {V W : Type*} {D : Digraph W}
    {G : SimpleGraph V} (φ : D.cceGraph ≃g G) :
    (pullDigraph D φ.symm.toEquiv).cceGraph = G := by
  ext u v
  have hcce := (pullDigraphIso D φ.symm.toEquiv).cceGraph.map_rel_iff (a := u) (b := v)
  simpa using hcce.symm.trans (φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)).symm

/-- Transport `IsBoundedCompetitionGraph` along `D.competitionGraph ≃g G`. -/
theorem isBoundedCompetitionGraph_of_iso {i j : ℕ} {G : SimpleGraph V} {D : Digraph W}
    (hD : D.IsDegreeBounded i j) (φ : D.competitionGraph ≃g G) :
    G.IsBoundedCompetitionGraph i j :=
  ⟨pullDigraph D φ.symm.toEquiv,
    (pullDigraphIso D φ.symm.toEquiv).isDegreeBounded_iff.mpr hD,
    pullDigraph_competitionGraph_eq φ⟩

/-- Transport `IsAcyclicCompetitionGraph` along `D.competitionGraph ≃g G`. -/
theorem isAcyclicCompetitionGraph_of_iso {i j : ℕ} {G : SimpleGraph V} {D : Digraph W}
    (hD : D.IsAcyclicDegreeBounded i j) (φ : D.competitionGraph ≃g G) :
    G.IsAcyclicCompetitionGraph i j :=
  ⟨pullDigraph D φ.symm.toEquiv,
    (pullDigraphIso D φ.symm.toEquiv).isAcyclicDegreeBounded_iff.mpr hD,
    pullDigraph_competitionGraph_eq φ⟩

/-- Transport `IsBoundedCCEGraph` along `D.cceGraph ≃g G`. -/
theorem isBoundedCCEGraph_of_iso {i j : ℕ} {G : SimpleGraph V} {D : Digraph W}
    (hD : D.IsDegreeBounded i j) (φ : D.cceGraph ≃g G) : G.IsBoundedCCEGraph i j :=
  ⟨pullDigraph D φ.symm.toEquiv,
    (pullDigraphIso D φ.symm.toEquiv).isDegreeBounded_iff.mpr hD,
    pullDigraph_cceGraph_eq φ⟩

/-- Transport `IsAcyclicCCEGraph` along `D.cceGraph ≃g G`. -/
theorem isAcyclicCCEGraph_of_iso {i j : ℕ} {G : SimpleGraph V} {D : Digraph W}
    (hD : D.IsAcyclicDegreeBounded i j) (φ : D.cceGraph ≃g G) : G.IsAcyclicCCEGraph i j :=
  ⟨pullDigraph D φ.symm.toEquiv,
    (pullDigraphIso D φ.symm.toEquiv).isAcyclicDegreeBounded_iff.mpr hD,
    pullDigraph_cceGraph_eq φ⟩

/-- Graph isomorphisms preserve and reflect `IsBoundedCompetitionGraph`. -/
theorem Iso.isBoundedCompetitionGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {i j : ℕ} :
    G.IsBoundedCompetitionGraph i j ↔ H.IsBoundedCompetitionGraph i j :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact isBoundedCompetitionGraph_of_iso hD φ,
    by rintro ⟨D, hD, rfl⟩; exact isBoundedCompetitionGraph_of_iso hD φ.symm⟩

/-- Graph isomorphisms preserve and reflect `IsAcyclicCompetitionGraph`. -/
theorem Iso.isAcyclicCompetitionGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {i j : ℕ} :
    G.IsAcyclicCompetitionGraph i j ↔ H.IsAcyclicCompetitionGraph i j :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact isAcyclicCompetitionGraph_of_iso hD φ,
    by rintro ⟨D, hD, rfl⟩; exact isAcyclicCompetitionGraph_of_iso hD φ.symm⟩

/-- Graph isomorphisms preserve and reflect `IsBoundedCCEGraph`. -/
theorem Iso.isBoundedCCEGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {i j : ℕ} : G.IsBoundedCCEGraph i j ↔ H.IsBoundedCCEGraph i j :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact isBoundedCCEGraph_of_iso hD φ,
    by rintro ⟨D, hD, rfl⟩; exact isBoundedCCEGraph_of_iso hD φ.symm⟩

/-- Graph isomorphisms preserve and reflect `IsAcyclicCCEGraph`. -/
theorem Iso.isAcyclicCCEGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {i j : ℕ} : G.IsAcyclicCCEGraph i j ↔ H.IsAcyclicCCEGraph i j :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact isAcyclicCCEGraph_of_iso hD φ,
    by rintro ⟨D, hD, rfl⟩; exact isAcyclicCCEGraph_of_iso hD φ.symm⟩

/-- `G` is an `(i, j)`-bounded competition graph iff it is isomorphic to the competition graph
of some `(i, j)`-degree-bounded digraph on `V`. -/
theorem isBoundedCompetitionGraph_iff_exists_iso {i j : ℕ} {G : SimpleGraph V} :
    G.IsBoundedCompetitionGraph i j ↔
      ∃ D : Digraph V, D.IsDegreeBounded i j ∧ Nonempty (D.competitionGraph ≃g G) :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact ⟨D, hD, ⟨SimpleGraph.Iso.refl⟩⟩,
    fun ⟨_, hD, ⟨φ⟩⟩ ↦ isBoundedCompetitionGraph_of_iso hD φ⟩

/-- `G` is an `(i, j)`-acyclic competition graph iff it is isomorphic to the competition graph
of some acyclic `(i, j)`-degree-bounded digraph on `V`. -/
theorem isAcyclicCompetitionGraph_iff_exists_iso {i j : ℕ} {G : SimpleGraph V} :
    G.IsAcyclicCompetitionGraph i j ↔
      ∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ Nonempty (D.competitionGraph ≃g G) :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact ⟨D, hD, ⟨SimpleGraph.Iso.refl⟩⟩,
    fun ⟨_, hD, ⟨φ⟩⟩ ↦ isAcyclicCompetitionGraph_of_iso hD φ⟩

/-- `G` is an `(i, j)`-bounded CCE graph iff it is isomorphic to the CCE graph of some
`(i, j)`-degree-bounded digraph on `V`. -/
theorem isBoundedCCEGraph_iff_exists_iso {i j : ℕ} {G : SimpleGraph V} :
    G.IsBoundedCCEGraph i j ↔
      ∃ D : Digraph V, D.IsDegreeBounded i j ∧ Nonempty (D.cceGraph ≃g G) :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact ⟨D, hD, ⟨SimpleGraph.Iso.refl⟩⟩,
    fun ⟨_, hD, ⟨φ⟩⟩ ↦ isBoundedCCEGraph_of_iso hD φ⟩

/-- `G` is an `(i, j)`-acyclic CCE graph iff it is isomorphic to the CCE graph of some acyclic
`(i, j)`-degree-bounded digraph on `V`. -/
theorem isAcyclicCCEGraph_iff_exists_iso {i j : ℕ} {G : SimpleGraph V} :
    G.IsAcyclicCCEGraph i j ↔
      ∃ D : Digraph V, D.IsAcyclicDegreeBounded i j ∧ Nonempty (D.cceGraph ≃g G) :=
  ⟨by rintro ⟨D, hD, rfl⟩; exact ⟨D, hD, ⟨SimpleGraph.Iso.refl⟩⟩,
    fun ⟨_, hD, ⟨φ⟩⟩ ↦ isAcyclicCCEGraph_of_iso hD φ⟩

/-- Any `(i, j)`-bounded competition graph with `i ≤ 1` is `⊥`. -/
theorem IsBoundedCompetitionGraph.eq_bot_of_le_one {i j : ℕ} {G : SimpleGraph V}
    (h : G.IsBoundedCompetitionGraph i j) (hi : i ≤ 1) : G = ⊥ := by
  rcases h with ⟨D, hD, rfl⟩; exact hD.competitionGraph_eq_bot_of_le_one hi

/-- Any `(i, j)`-bounded CCE graph with `i ≤ 1` or `j ≤ 1` is `⊥`. -/
theorem IsBoundedCCEGraph.eq_bot_of_le_one {i j : ℕ} {G : SimpleGraph V}
    (h : G.IsBoundedCCEGraph i j) (hij : i ≤ 1 ∨ j ≤ 1) : G = ⊥ := by
  rcases h with ⟨D, hD, rfl⟩; exact hD.cceGraph_eq_bot_of_le_one hij

end GraphClasses

section Witnesses

/-- Concrete `(0, 0)`-acyclic CCE witness: `⊥ : SimpleGraph (Fin 2)`. -/
theorem isAcyclicCCEGraph_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).IsAcyclicCCEGraph 0 0 :=
  isAcyclicCCEGraph_bot 0 0

/-- No loopless digraph on `Fin 2` has `⊤` as its competition graph. -/
theorem not_isBoundedCompetitionGraph_top_fin_two (i j : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsBoundedCompetitionGraph i j := by
  rintro ⟨D, hD, htop⟩
  have hadj : D.competitionGraph.Adj 0 1 := by rw [htop]; exact Fin.zero_ne_one
  rcases hadj.2 with ⟨x, h0x, h1x⟩
  fin_cases x <;> [exact hD.isLoopless 0 h0x; exact hD.isLoopless 1 h1x]

/-- No loopless digraph on `Fin 2` has `⊤` as its CCE graph. -/
theorem not_isBoundedCCEGraph_top_fin_two (i j : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsBoundedCCEGraph i j := by
  rintro ⟨D, hD, htop⟩
  exact not_isBoundedCompetitionGraph_top_fin_two i j
    ⟨D, hD, eq_top_iff.mpr (htop ▸ D.cceGraph_le_competitionGraph)⟩

/-- Separation witness on `Fin 2`: `⊤` is not a `(1, 1)`-bounded CCE graph. -/
theorem not_isBoundedCCEGraph_top_fin_two_one_one :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsBoundedCCEGraph 1 1 :=
  not_isBoundedCCEGraph_top_fin_two 1 1

/-- Separation witness on `Fin 3` between competition graphs and CCE graphs via `0 → 2, 1 → 2`. -/
theorem exists_fin_three_isAcyclicCompetitionGraph_and_not_cce :
    ∃ D : Digraph (Fin 3), D.IsAcyclicDegreeBounded 2 1 ∧
      D.competitionGraph ≠ ⊥ ∧ D.cceGraph = ⊥ := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩
  let : DecidableRel D.Adj := fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∨ u = 1) ∧ v = 2))
  have hacyc : D.IsAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun u v ⟨hu, hv⟩ ↦ by rcases hu with rfl | rfl <;> rw [hv] <;> decide⟩
  have hdeg : D.IsDegreeBounded 2 1 := by
    rw [Digraph.isDegreeBounded_iff_degree]
    refine ⟨hacyc.isLoopless, fun v ↦ ⟨?_, ?_⟩⟩
    · rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide
    · rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
  refine ⟨D, ⟨hacyc, hdeg⟩, ?_, hdeg.cceGraph_eq_bot_of_le_one (.inr le_rfl)⟩
  intro hbot
  have hadj : D.competitionGraph.Adj 0 1 := ⟨Fin.zero_ne_one, 2, ⟨.inl rfl, rfl⟩, ⟨.inr rfl, rfl⟩⟩
  rw [hbot] at hadj; exact hadj

/-- Nontrivial positive witness on `Fin 4` of an acyclic `(2, 2)`-CCE graph with an edge, via
`0 → 1, 0 → 2, 1 → 3, 2 → 3`. -/
theorem exists_fin_four_nontrivial_isAcyclicCCEGraph :
    ∃ G : SimpleGraph (Fin 4), G ≠ ⊥ ∧ G.IsAcyclicCCEGraph 2 2 := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)⟩
  let : DecidableRel D.Adj := fun u v ↦
    inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)))
  have hacyc : D.IsAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun u v h ↦ by
      rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide⟩
  have hdeg : D.IsDegreeBounded 2 2 := by
    rw [Digraph.isDegreeBounded_iff_degree]
    refine ⟨hacyc.isLoopless, fun v ↦ ⟨?_, ?_⟩⟩
    · rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide
    · rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
  refine ⟨D.cceGraph, ?_, ⟨D, ⟨hacyc, hdeg⟩, rfl⟩⟩
  intro hbot
  have hadj : D.cceGraph.Adj 1 2 :=
    ⟨by decide, ⟨3, .inr ⟨.inl rfl, rfl⟩, .inr ⟨.inr rfl, rfl⟩⟩,
      ⟨0, .inl ⟨rfl, .inl rfl⟩, .inl ⟨rfl, .inr rfl⟩⟩⟩
  rw [hbot] at hadj; exact hadj

end Witnesses
end SimpleGraph
