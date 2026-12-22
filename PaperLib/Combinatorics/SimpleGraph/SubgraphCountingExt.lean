module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Edge-Induced Subgraph Components and Bounded-Degree Subgraph Counting

Finite edge-induced subgraph infrastructure and bounded-degree subgraph counting via a
deterministic stack depth-first search (DFS) bitstring encoding:

1. **Active vertices and edge-induced graphs (`SimpleGraph.activeVerts`,
   `SimpleGraph.edgeSetGraph`)**: incident vertices of `E`,
   `SimpleGraph.fromEdgeSet (E : Set (Sym2 V))`, monotonicity,
   and `SimpleGraph.edgeFinset_edgeSetGraph`.
2. **Active connected components and vertex-edge bounds (`SimpleGraph.activeComponentCount`,
   `SimpleGraph.componentEdgeSet`)**: partitioning `E` across connected components of
   `(edgeSetGraph E).induce (activeVerts E : Set V)` to obtain `activeComponentCount E ≤ E.card`,
   `SimpleGraph.card_activeVerts_le_card_add_one`, and
   `SimpleGraph.card_activeVerts_le_card_add_activeComponentCount`.
3. **Deterministic stack DFS encoding (`SimpleGraph.card_connected_subgraph_rooted_le_choose`)**:
   in max-degree `≤ Δ`, connected `t`-edge subgraphs rooted at `r` inject into `t`-subsets of
   `Fin (Δ * t)`, giving at most `(Δ * t).choose t`.
4. **Component-count upper bound (`SimpleGraph.card_subgraph_components_le_real`)**: summing over
   `c` component roots and positive edge-count compositions bounds `t`-edge subgraphs with `c`
   active components by `(2 * Δ * Real.exp 1) ^ t * (Fintype.card V).choose c`.
5. **Concrete finite witnesses**: exact component-count and bound witnesses on `Fin 4`,
   `cycleGraph 4`, and `⊤ : SimpleGraph (Fin 2)`.

## Main declarations

- `SimpleGraph.activeVerts`, `SimpleGraph.activeVerts_def`, `SimpleGraph.mem_activeVerts_iff`,
  `SimpleGraph.activeVerts_empty`, `SimpleGraph.activeVerts_mono`
- `SimpleGraph.edgeSetGraph`, `SimpleGraph.edgeSetGraph_def`, `SimpleGraph.edgeSetGraph_adj`,
  `SimpleGraph.edgeSetGraph_mono`, `SimpleGraph.edgeSetGraph_le_of_subset`,
  `SimpleGraph.edgeFinset_edgeSetGraph`
- `SimpleGraph.activeComponentCount`, `SimpleGraph.activeComponentCount_def`,
  `SimpleGraph.activeComponentCount_empty`, `SimpleGraph.activeComponentCount_eq_one_iff`,
  `SimpleGraph.one_le_activeComponentCount`
- `SimpleGraph.componentEdgeSet`, `SimpleGraph.componentEdgeSet_def`,
  `SimpleGraph.mem_componentEdgeSet_iff`, `SimpleGraph.componentEdgeSet_subset`,
  `SimpleGraph.mem_activeVerts_componentEdgeSet_iff`, `SimpleGraph.componentEdgeSet_nonempty`,
  `SimpleGraph.pairwise_disjoint_componentEdgeSet`, `SimpleGraph.biUnion_componentEdgeSet`,
  `SimpleGraph.sum_card_componentEdgeSet`, `SimpleGraph.activeComponentCount_le_card`,
  `SimpleGraph.activeComponentCount_componentEdgeSet`,
  `SimpleGraph.card_activeVerts_le_card_add_one`,
  `SimpleGraph.card_activeVerts_le_card_add_activeComponentCount`
- `SimpleGraph.card_connected_subgraph_rooted_le_choose`,
  `SimpleGraph.card_subgraph_components_le_real`
- `SimpleGraph.activeComponentCount_two_disjoint_edges`,
  `SimpleGraph.card_activeVerts_eq_add_activeComponentCount_witness`,
  `SimpleGraph.card_connected_subgraph_rooted_cycleFour_witness`,
  `SimpleGraph.card_connected_subgraph_rooted_completeTwo_sharp`

## References

* Tolson Bell, Alan Frieze, *Rainbow powers of a Hamilton cycle in G n,p*, arXiv:2210.08534
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Active Vertices and Edge-Induced Graphs -/

section EdgeSetGraph

variable {V : Type*}

/-- The finset of vertices incident to at least one pair in `E`. -/
def activeVerts [DecidableEq V] (E : Finset (Sym2 V)) : Finset V :=
  E.biUnion (Sym2.lift ⟨fun a b ↦ {a, b}, fun _ _ ↦ Finset.pair_comm ..⟩)

theorem activeVerts_def [DecidableEq V] (E : Finset (Sym2 V)) :
    activeVerts E =
      E.biUnion (Sym2.lift ⟨fun a b ↦ {a, b}, fun _ _ ↦ Finset.pair_comm ..⟩) := rfl

@[simp, grind =]
theorem mem_activeVerts_iff [DecidableEq V] {E : Finset (Sym2 V)} {v : V} :
    v ∈ activeVerts E ↔ ∃ e ∈ E, v ∈ e := by
  simp only [activeVerts, Finset.mem_biUnion]
  constructor <;>
    · rintro ⟨e, he, hv⟩; refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with | _ a b => simpa [Sym2.mem_iff] using hv

@[simp]
theorem activeVerts_empty [DecidableEq V] : activeVerts (∅ : Finset (Sym2 V)) = ∅ := by
  simp [activeVerts]

theorem activeVerts_mono [DecidableEq V] {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    activeVerts E₁ ⊆ activeVerts E₂ := Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- The simple graph on `V` spanned by a finite edge set `E`. -/
def edgeSetGraph (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

theorem edgeSetGraph_def (E : Finset (Sym2 V)) :
    edgeSetGraph E = SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) := rfl

@[simp, grind =]
theorem edgeSetGraph_adj {E : Finset (Sym2 V)} {u v : V} :
    (edgeSetGraph E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := Iff.rfl

instance instDecidableRelEdgeSetGraphAdj [DecidableEq V] (E : Finset (Sym2 V)) :
    DecidableRel (edgeSetGraph E).Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ E ∧ u ≠ v) edgeSetGraph_adj.symm

instance instFintypeEdgeSetEdgeSetGraph [DecidableEq V] (E : Finset (Sym2 V)) :
    Fintype (edgeSetGraph E).edgeSet := by rw [edgeSetGraph_def]; infer_instance

theorem edgeSetGraph_mono {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeSetGraph E₁ ≤ edgeSetGraph E₂ :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)

theorem edgeSetGraph_le_of_subset {G : SimpleGraph V} [Fintype G.edgeSet]
    {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) : edgeSetGraph E ≤ G := by
  rw [edgeSetGraph_def, SimpleGraph.fromEdgeSet_le]
  exact fun e he ↦ G.mem_edgeFinset.mp (hE he.1)

theorem edgeFinset_edgeSetGraph {E : Finset (Sym2 V)} [Fintype (edgeSetGraph E).edgeSet]
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : (edgeSetGraph E).edgeFinset = E := by
  apply Finset.coe_injective
  rw [SimpleGraph.coe_edgeFinset, edgeSetGraph_def, SimpleGraph.edgeSet_fromEdgeSet,
    sdiff_eq_left]
  exact Set.disjoint_left.mpr fun e he hdiag ↦ hE e he hdiag

theorem mem_activeVerts_of_edgeSetGraph_adj [DecidableEq V] {E : Finset (Sym2 V)} {u v : V}
    (h : (edgeSetGraph E).Adj u v) : u ∈ activeVerts E ∧ v ∈ activeVerts E := by
  rw [edgeSetGraph_adj] at h
  exact ⟨mem_activeVerts_iff.mpr ⟨s(u, v), h.1, Sym2.mem_mk_left u v⟩,
    mem_activeVerts_iff.mpr ⟨s(u, v), h.1, Sym2.mem_mk_right u v⟩⟩

end EdgeSetGraph

/-! ### 2. Active Connected Components and Vertex-Edge Bounds -/

section ActiveComponents

variable {V : Type*}

/-- The number of connected components of `edgeSetGraph E` restricted to `activeVerts E`. -/
noncomputable def activeComponentCount [DecidableEq V] (E : Finset (Sym2 V)) : ℕ :=
  Fintype.card (((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent)

theorem activeComponentCount_def [DecidableEq V] (E : Finset (Sym2 V)) :
    activeComponentCount E =
      Fintype.card (((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent) := rfl

@[simp, grind =]
theorem activeComponentCount_empty [DecidableEq V] :
    activeComponentCount (∅ : Finset (Sym2 V)) = 0 := by
  rw [activeComponentCount_def]
  have hempty : IsEmpty ↥(activeVerts (∅ : Finset (Sym2 V)) : Set V) := by simp
  have hcomp : IsEmpty (((edgeSetGraph (∅ : Finset (Sym2 V))).induce
      (activeVerts (∅ : Finset (Sym2 V)) : Set V)).ConnectedComponent) := Quot.instIsEmpty
  exact Fintype.card_eq_zero

theorem activeComponentCount_eq_one_iff [DecidableEq V] {E : Finset (Sym2 V)} :
    activeComponentCount E = 1 ↔ ((edgeSetGraph E).induce (activeVerts E : Set V)).Connected := by
  rw [activeComponentCount_def, ← Nat.card_eq_fintype_card,
    SimpleGraph.card_connectedComponent_eq_one_iff]

theorem one_le_activeComponentCount [DecidableEq V] {E : Finset (Sym2 V)}
    (hne : E.Nonempty) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) : 1 ≤ activeComponentCount E := by
  rw [activeComponentCount_def]
  have hefn : (edgeSetGraph E).edgeFinset.Nonempty := by
    rw [edgeFinset_edgeSetGraph hdiag]; exact hne
  obtain ⟨e, he⟩ := hefn
  induction e using Sym2.ind with | _ u v =>
    have hadj : (edgeSetGraph E).Adj u v :=
      (edgeSetGraph E).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
    exact @Fintype.card_pos _ _
      ⟨((edgeSetGraph E).induce (activeVerts E : Set V)).connectedComponentMk
        ⟨u, (mem_activeVerts_of_edgeSetGraph_adj hadj).1⟩⟩

/-- The finset of edges of `E` whose incident vertices lie in component `C`. -/
noncomputable def componentEdgeSet [DecidableEq V] (E : Finset (Sym2 V))
    (C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent) :
    Finset (Sym2 V) := by
  classical
  exact E.filter (fun e ↦ ∀ (v : V) (hv : v ∈ activeVerts E), v ∈ e →
    ((edgeSetGraph E).induce (activeVerts E : Set V)).connectedComponentMk ⟨v, hv⟩ = C)

theorem componentEdgeSet_def [DecidableEq V] (E : Finset (Sym2 V))
    (C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent) :
    componentEdgeSet E C = by
      classical
      exact E.filter (fun e ↦ ∀ (v : V) (hv : v ∈ activeVerts E), v ∈ e →
        ((edgeSetGraph E).induce (activeVerts E : Set V)).connectedComponentMk ⟨v, hv⟩ = C) :=
  rfl

@[simp, grind =]
theorem mem_componentEdgeSet_iff [DecidableEq V] {E : Finset (Sym2 V)}
    {C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent} {e : Sym2 V} :
    e ∈ componentEdgeSet E C ↔
      e ∈ E ∧ ∀ (v : V) (hv : v ∈ activeVerts E), v ∈ e →
        ((edgeSetGraph E).induce (activeVerts E : Set V)).connectedComponentMk ⟨v, hv⟩ = C := by
  classical simp [componentEdgeSet]

theorem componentEdgeSet_subset [DecidableEq V] {E : Finset (Sym2 V)}
    {C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent} :
    componentEdgeSet E C ⊆ E := fun _ he ↦ (mem_componentEdgeSet_iff.mp he).1

private lemma sym2_eq_mk_of_mem {a b : V} {e : Sym2 V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    e = s(a, b) := by
  induction e using Sym2.ind with | _ x y =>
    rw [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

private lemma mem_componentEdgeSet_of_mem_of_mem [DecidableEq V] {E : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ E) {u : V} (hu : u ∈ e) (hu' : u ∈ activeVerts E) :
    e ∈ componentEdgeSet E
      (((edgeSetGraph E).induce (activeVerts E : Set V)).connectedComponentMk ⟨u, hu'⟩) := by
  rw [mem_componentEdgeSet_iff]; refine ⟨he, fun v hv hve ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; rfl
  · have hadj : ((edgeSetGraph E).induce (activeVerts E : Set V)).Adj ⟨u, hu'⟩ ⟨v, hv⟩ := by
      rw [SimpleGraph.induce_adj, edgeSetGraph_adj]
      exact ⟨sym2_eq_mk_of_mem hu hve huv ▸ he, huv⟩
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm

theorem mem_activeVerts_componentEdgeSet_iff [DecidableEq V] {E : Finset (Sym2 V)}
    {C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent} {v : V} :
    v ∈ activeVerts (componentEdgeSet E C) ↔
      ∃ hv : v ∈ activeVerts E,
        ((edgeSetGraph E).induce (activeVerts E : Set V)).connectedComponentMk ⟨v, hv⟩ = C := by
  rw [mem_activeVerts_iff]; constructor
  · rintro ⟨e, he, hve⟩
    have hv : v ∈ activeVerts E :=
      activeVerts_mono componentEdgeSet_subset (mem_activeVerts_iff.mpr ⟨e, he, hve⟩)
    exact ⟨hv, (mem_componentEdgeSet_iff.mp he).2 v hv hve⟩
  · rintro ⟨hv, hC⟩; obtain ⟨e, he, hve⟩ := mem_activeVerts_iff.mp hv
    exact ⟨e, hC ▸ mem_componentEdgeSet_of_mem_of_mem he hve hv, hve⟩

theorem componentEdgeSet_nonempty [DecidableEq V] {E : Finset (Sym2 V)}
    (C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent) :
    (componentEdgeSet E C).Nonempty := by
  obtain ⟨⟨v, hv⟩, hC⟩ := C.nonempty_supp; rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hC
  obtain ⟨e, he, _⟩ := mem_activeVerts_iff.mp (mem_activeVerts_componentEdgeSet_iff.mpr ⟨hv, hC⟩)
  exact ⟨e, he⟩

theorem pairwise_disjoint_componentEdgeSet [DecidableEq V] (E : Finset (Sym2 V)) :
    Pairwise (fun C₁ C₂ : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent ↦
      Disjoint (componentEdgeSet E C₁) (componentEdgeSet E C₂)) := by
  intro C₁ C₂ hne; rw [Finset.disjoint_left]; intro e he₁ he₂
  obtain ⟨heE, h1⟩ := mem_componentEdgeSet_iff.mp he₁
  have h2 := (mem_componentEdgeSet_iff.mp he₂).2
  induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ activeVerts E := mem_activeVerts_iff.mpr ⟨s(a, b), heE, Sym2.mem_mk_left a b⟩
    exact hne ((h1 a ha (Sym2.mem_mk_left a b)).symm.trans (h2 a ha (Sym2.mem_mk_left a b)))

theorem biUnion_componentEdgeSet [DecidableEq V] (E : Finset (Sym2 V)) :
    Finset.univ.biUnion (componentEdgeSet E) = E := by
  ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, he⟩ ↦ componentEdgeSet_subset he, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ activeVerts E := mem_activeVerts_iff.mpr ⟨s(a, b), he, Sym2.mem_mk_left a b⟩
    exact ⟨_, mem_componentEdgeSet_of_mem_of_mem he (Sym2.mem_mk_left a b) ha⟩

theorem sum_card_componentEdgeSet [DecidableEq V] (E : Finset (Sym2 V)) :
    ∑ C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent,
      (componentEdgeSet E C).card = E.card := by
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ pairwise_disjoint_componentEdgeSet E hne),
    biUnion_componentEdgeSet]

theorem activeComponentCount_le_card [DecidableEq V] (E : Finset (Sym2 V)) :
    activeComponentCount E ≤ E.card := by
  rw [activeComponentCount_def, ← Finset.card_univ, Finset.card_eq_sum_ones,
    ← sum_card_componentEdgeSet E]
  exact Finset.sum_le_sum fun C _ ↦ Finset.card_pos.mpr (componentEdgeSet_nonempty C)

theorem activeComponentCount_componentEdgeSet [DecidableEq V] {E : Finset (Sym2 V)}
    (C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent) :
    activeComponentCount (componentEdgeSet E C) = 1 := by
  rw [activeComponentCount_eq_one_iff]
  have hiso : ((edgeSetGraph (componentEdgeSet E C)).induce
      (activeVerts (componentEdgeSet E C) : Set V)) ≃g C.toSimpleGraph :=
    { toFun := fun v ↦
        let hv := mem_activeVerts_componentEdgeSet_iff.mp v.property
        ⟨⟨v.val, hv.1⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hv.2⟩
      invFun := fun v ↦ ⟨v.val.val, mem_activeVerts_componentEdgeSet_iff.mpr
        ⟨v.val.property, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v.property⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        simp only [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.induce_adj,
          edgeSetGraph_adj, Equiv.coe_fn_mk]
        refine ⟨fun ⟨he, huv⟩ ↦ ?_, fun ⟨he, huv⟩ ↦ ⟨componentEdgeSet_subset he, huv⟩⟩
        have hu' := (mem_activeVerts_componentEdgeSet_iff.mp hu).1
        have hCu := (mem_activeVerts_componentEdgeSet_iff.mp hu).2
        exact ⟨hCu ▸ mem_componentEdgeSet_of_mem_of_mem he (Sym2.mem_mk_left u v) hu', huv⟩ }
  exact hiso.symm.connected_iff.mp C.connected_toSimpleGraph

theorem card_activeVerts_le_card_add_one [DecidableEq V] {E : Finset (Sym2 V)}
    (hconn : activeComponentCount E = 1) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    (activeVerts E).card ≤ E.card + 1 := by
  have hbound := (activeComponentCount_eq_one_iff.mp hconn).card_vert_le_card_edgeSet_add_one
  have hv : Nat.card ↥(activeVerts E : Set V) = (activeVerts E).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let f : ((edgeSetGraph E).induce (activeVerts E : Set V)).edgeSet →
      (edgeSetGraph E).edgeSet :=
    fun e ↦ ⟨Sym2.map Subtype.val e.val, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind; exact he⟩
  have hf : Function.Injective f := fun e₁ e₂ h ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have he : Nat.card ((edgeSetGraph E).induce (activeVerts E : Set V)).edgeSet ≤ E.card :=
    (Nat.card_le_card_of_injective f hf).trans_eq <| by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        edgeFinset_edgeSetGraph hdiag]
  omega

theorem card_activeVerts_le_card_add_activeComponentCount [DecidableEq V] {E : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) : (activeVerts E).card ≤ E.card + activeComponentCount E := by
  have hpart : (Finset.univ.biUnion (fun C ↦ activeVerts (componentEdgeSet E C))) =
      activeVerts E := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_activeVerts_componentEdgeSet_iff]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩
  have hdisj : Pairwise
      (fun C₁ C₂ : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent ↦
        Disjoint (activeVerts (componentEdgeSet E C₁))
          (activeVerts (componentEdgeSet E C₂))) := by
    intro C₁ C₂ hne; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    exact hne ((mem_activeVerts_componentEdgeSet_iff.mp hv₁).2.symm.trans
      (mem_activeVerts_componentEdgeSet_iff.mp hv₂).2)
  calc (activeVerts E).card
      = ∑ C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent,
          (activeVerts (componentEdgeSet E C)).card := by
        conv_lhs => rw [← hpart]
        exact Finset.card_biUnion (fun _ _ _ _ hne ↦ hdisj hne)
    _ ≤ ∑ C : ((edgeSetGraph E).induce (activeVerts E : Set V)).ConnectedComponent,
          ((componentEdgeSet E C).card + 1) :=
        Finset.sum_le_sum fun C _ ↦ card_activeVerts_le_card_add_one
          (activeComponentCount_componentEdgeSet C)
          (fun e he ↦ hdiag e (componentEdgeSet_subset he))
    _ = E.card + activeComponentCount E := by
        rw [Finset.sum_add_distrib, sum_card_componentEdgeSet, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, mul_one, activeComponentCount_def]

end ActiveComponents

/-! ### 3. Deterministic Stack DFS Encoding -/

section RootedDfs

variable {V : Type*}

private def vertLe [Fintype V] (a b : V) : Prop := Fintype.equivFin V a ≤ Fintype.equivFin V b

private noncomputable def sortedNbrs (S : SimpleGraph V) [Fintype V] [DecidableRel S.Adj]
    (u : V) : List V :=
  @Finset.sort V (S.neighborFinset u) vertLe
    (fun a b ↦ inferInstanceAs (Decidable (Fintype.equivFin V a ≤ Fintype.equivFin V b)))
    ⟨fun _ _ _ ↦ le_trans⟩
    ⟨fun _ _ h₁ h₂ ↦ (Fintype.equivFin V).injective (le_antisymm h₁ h₂)⟩
    ⟨fun a b ↦ le_total (Fintype.equivFin V a) (Fintype.equivFin V b)⟩

private lemma mem_sortedNbrs_iff (S : SimpleGraph V) [Fintype V] [DecidableRel S.Adj] {u w : V} :
    w ∈ sortedNbrs S u ↔ S.Adj u w := by
  rw [sortedNbrs, Finset.mem_sort, SimpleGraph.mem_neighborFinset]

private lemma length_sortedNbrs (S : SimpleGraph V) [Fintype V] [DecidableRel S.Adj] (u : V) :
    (sortedNbrs S u).length = S.degree u := by
  rw [sortedNbrs, Finset.length_sort, SimpleGraph.card_neighborFinset_eq_degree]

private abbrev DfsState (V : Type*) := Finset V × Finset (Sym2 V) × List (V × List V)

private noncomputable def initDfsState (S : SimpleGraph V) [Fintype V] [DecidableRel S.Adj]
    (r : V) : DfsState V := ({r}, ∅, [(r, sortedNbrs S r)])

private noncomputable def dfsBranch (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] (seenV : Finset V) (seenE : Finset (Sym2 V)) (u w : V) (ws : List V)
    (rest : List (V × List V)) (b : Bool) : DfsState V :=
  if b then
    let seenE' := insert s(u, w) seenE
    if w ∈ seenV then (seenV, seenE', (u, ws) :: rest)
    else (insert w seenV, seenE', (w, sortedNbrs S w) :: (u, ws) :: rest)
  else (seenV, seenE, (u, ws) :: rest)

private noncomputable def encodeLoop (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] (E : Finset (Sym2 V)) (t : ℕ) :
    ℕ → DfsState V → List Bool × Finset (Sym2 V)
  | 0, (_, seenE, _) => ([], seenE)
  | fuel + 1, (seenV, seenE, stack) =>
    if t ≤ seenE.card then ([], seenE)
    else match stack with
      | [] => ([], seenE)
      | (_, []) :: rest => encodeLoop S E t fuel (seenV, seenE, rest)
      | (u, w :: ws) :: rest =>
        if s(u, w) ∈ seenE then encodeLoop S E t fuel (seenV, seenE, (u, ws) :: rest)
        else
          let b := decide (s(u, w) ∈ E)
          let res := encodeLoop S E t fuel (dfsBranch S seenV seenE u w ws rest b)
          (b :: res.1, res.2)

private noncomputable def decodeLoop (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] (t : ℕ) : ℕ → List Bool → DfsState V → Finset (Sym2 V)
  | 0, _, (_, seenE, _) => seenE
  | fuel + 1, bits, (seenV, seenE, stack) =>
    if t ≤ seenE.card then seenE
    else match stack with
      | [] => seenE
      | (_, []) :: rest => decodeLoop S t fuel bits (seenV, seenE, rest)
      | (u, w :: ws) :: rest =>
        if s(u, w) ∈ seenE then decodeLoop S t fuel bits (seenV, seenE, (u, ws) :: rest)
        else match bits with
          | [] => seenE
          | b :: bits' => decodeLoop S t fuel bits' (dfsBranch S seenV seenE u w ws rest b)

private lemma card_seenE_dfsBranchTrue (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] {seenV : Finset V} {seenE : Finset (Sym2 V)} {u w : V} {ws : List V}
    {rest : List (V × List V)} (hmem : s(u, w) ∉ seenE) :
    (dfsBranch S seenV seenE u w ws rest true).2.1.card = seenE.card + 1 := by
  by_cases hw : w ∈ seenV <;> simp [dfsBranch, hw, Finset.card_insert_of_notMem hmem]

private lemma decodeLoop_append (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] (E : Finset (Sym2 V)) (t : ℕ) :
    ∀ (fuel : ℕ) (st : DfsState V) (extra : List Bool),
      (encodeLoop S E t fuel st).2.card = t →
      decodeLoop S t fuel ((encodeLoop S E t fuel st).1 ++ extra) st =
        (encodeLoop S E t fuel st).2
  | 0, _, _, _ => rfl
  | fuel + 1, (seenV, seenE, stack), extra, hcard => by
    simp only [encodeLoop, decodeLoop] at hcard ⊢
    by_cases hstop : t ≤ seenE.card
    · simp [hstop]
    · simp only [hstop, ↓reduceIte] at hcard ⊢
      cases stack with
      | nil => simp at hcard; omega
      | cons hd rest =>
        rcases hd with ⟨u, ws⟩; cases ws with
        | nil => exact decodeLoop_append S E t fuel (seenV, seenE, rest) extra hcard
        | cons w ws =>
          by_cases hmem : s(u, w) ∈ seenE
          · simp only [hmem, ↓reduceIte] at hcard ⊢
            exact decodeLoop_append S E t fuel (seenV, seenE, (u, ws) :: rest) extra hcard
          · simp only [hmem, ↓reduceIte, List.cons_append] at hcard ⊢
            exact decodeLoop_append S E t fuel
              (dfsBranch S seenV seenE u w ws rest (decide (s(u, w) ∈ E))) extra hcard

private lemma count_true_encodeLoop (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] (E : Finset (Sym2 V)) (t : ℕ) :
    ∀ (fuel : ℕ) (st : DfsState V),
      (encodeLoop S E t fuel st).1.count true + st.2.1.card = (encodeLoop S E t fuel st).2.card
  | 0, _ => by simp [encodeLoop]
  | fuel + 1, (seenV, seenE, stack) => by
    simp only [encodeLoop]
    by_cases hstop : t ≤ seenE.card
    · simp [hstop]
    · simp only [hstop, ↓reduceIte]
      cases stack with
      | nil => simp
      | cons hd rest =>
        rcases hd with ⟨u, ws⟩; cases ws with
        | nil => exact count_true_encodeLoop S E t fuel (seenV, seenE, rest)
        | cons w ws =>
          by_cases hmem : s(u, w) ∈ seenE
          · simp only [hmem, ↓reduceIte]
            exact count_true_encodeLoop S E t fuel (seenV, seenE, (u, ws) :: rest)
          · simp only [hmem, ↓reduceIte]
            by_cases he : s(u, w) ∈ E
            · have ih := count_true_encodeLoop S E t fuel
                (dfsBranch S seenV seenE u w ws rest true)
              rw [card_seenE_dfsBranchTrue S hmem] at ih
              rw [decide_eq_true he, List.count_cons_self]; omega
            · have ih := count_true_encodeLoop S E t fuel
                (dfsBranch S seenV seenE u w ws rest false)
              simp only [dfsBranch, Bool.false_eq_true, ↓reduceIte] at ih
              rw [decide_eq_false he, List.count_cons_of_ne (by decide)]; exact ih

private def stackLen {V : Type*} (stack : List (V × List V)) : ℕ :=
  (stack.map (fun p ↦ p.2.length)).sum

private lemma length_encodeLoop_le (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] {Δ : ℕ} (hΔ : ∀ v, S.degree v ≤ Δ) (E : Finset (Sym2 V)) (t : ℕ) :
    ∀ (fuel : ℕ) (st : DfsState V), st.2.1.card < t →
      (encodeLoop S E t fuel st).1.length ≤ stackLen st.2.2 + Δ * (t - 1 - st.2.1.card)
  | 0, _, _ => by simp [encodeLoop]
  | fuel + 1, (seenV, seenE, stack), hlt => by
    have hstop : ¬ t ≤ seenE.card := Nat.not_le.mpr hlt
    simp only [encodeLoop, hstop, ↓reduceIte]
    cases stack with
    | nil => simp
    | cons hd rest =>
      rcases hd with ⟨u, ws⟩; cases ws with
      | nil => simpa [stackLen] using length_encodeLoop_le S hΔ E t fuel (seenV, seenE, rest) hlt
      | cons w ws =>
        have hsl : stackLen ((u, w :: ws) :: rest) = stackLen ((u, ws) :: rest) + 1 := by
          simp only [stackLen, List.map_cons, List.sum_cons, List.length_cons]; omega
        by_cases hmem : s(u, w) ∈ seenE
        · simp only [hmem, ↓reduceIte]
          have ih := length_encodeLoop_le S hΔ E t fuel (seenV, seenE, (u, ws) :: rest) hlt
          dsimp only at ih; omega
        · simp only [hmem, ↓reduceIte, List.length_cons]
          by_cases he : s(u, w) ∈ E
          · rw [decide_eq_true he]
            have hcard_ins := card_seenE_dfsBranchTrue S (seenV := seenV) (ws := ws)
              (rest := rest) hmem
            by_cases hlast : seenE.card + 1 = t
            · have hzero : (encodeLoop S E t fuel
                  (dfsBranch S seenV seenE u w ws rest true)).1 = [] := by
                have hge : t ≤ (dfsBranch S seenV seenE u w ws rest true).2.1.card := by omega
                cases fuel with
                | zero => rfl
                | succ fuel' =>
                  rcases heq : dfsBranch S seenV seenE u w ws rest true with ⟨sV', sE', stk'⟩
                  rw [heq] at hge; simp only [encodeLoop, hge, ↓reduceIte]
              rw [hzero, List.length_nil]; omega
            · have hlt' : (dfsBranch S seenV seenE u w ws rest true).2.1.card < t := by
                dsimp only at hlt; omega
              have hmul : Δ * (t - 1 - seenE.card) = Δ + Δ * (t - 1 - (seenE.card + 1)) := by
                have hsub : t - 1 - seenE.card = (t - 1 - (seenE.card + 1)) + 1 := by
                  dsimp only at hlt; omega
                rw [hsub, Nat.mul_add, Nat.mul_one, Nat.add_comm]
              have ih := length_encodeLoop_le S hΔ E t fuel
                (dfsBranch S seenV seenE u w ws rest true) hlt'
              rw [hcard_ins] at ih
              by_cases hw : w ∈ seenV
              · have hst' : stackLen (dfsBranch S seenV seenE u w ws rest true).2.2 =
                    stackLen ((u, ws) :: rest) := by simp only [dfsBranch, hw, ↓reduceIte]
                rw [hst'] at ih; rw [hsl, hmul]; omega
              · have hst' : stackLen (dfsBranch S seenV seenE u w ws rest true).2.2 =
                    S.degree w + stackLen ((u, ws) :: rest) := by
                  simp only [dfsBranch, hw, ↓reduceIte, stackLen, List.map_cons, List.sum_cons,
                    length_sortedNbrs]
                have hdeg := hΔ w; rw [hst'] at ih; rw [hsl, hmul]; omega
          · have ih := length_encodeLoop_le S hΔ E t fuel
              (dfsBranch S seenV seenE u w ws rest false) hlt
            rw [decide_eq_false he]
            simp only [dfsBranch, Bool.false_eq_true, ↓reduceIte] at ih ⊢; omega

private def dfsMeasure (V : Type*) [Fintype V] (st : DfsState V) : ℕ :=
  (Fintype.card V - st.1.card) * (Fintype.card V + 1) + st.2.2.length + stackLen st.2.2

private structure DfsInv {V : Type*} (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] (E : Finset (Sym2 V)) (r : V) (st : DfsState V) : Prop where
  r_mem : r ∈ st.1
  seenE_sub : st.2.1 ⊆ E
  seenV_sub : st.1 ⊆ activeVerts E
  verts_closed : ∀ e ∈ st.2.1, ∀ v ∈ e, v ∈ st.1
  stack_mem : ∀ p ∈ st.2.2, p.1 ∈ st.1 ∧ ∀ w ∈ p.2, S.Adj p.1 w
  exhausted : ∀ u ∈ st.1, ∀ w : V, s(u, w) ∈ E →
    s(u, w) ∈ st.2.1 ∨ ∃ p ∈ st.2.2, p.1 = u ∧ w ∈ p.2

private lemma dfsInv_init (S : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel S.Adj]
    {E : Finset (Sym2 V)} (hES : E ⊆ S.edgeFinset) {r : V} (hr : r ∈ activeVerts E) :
    DfsInv S E r (initDfsState S r) where
  r_mem := Finset.mem_singleton_self r
  seenE_sub := Finset.empty_subset E
  seenV_sub := Finset.singleton_subset_iff.mpr hr
  verts_closed _ he := False.elim (Finset.notMem_empty _ he)
  stack_mem p hp := by
    simp only [initDfsState, List.mem_singleton] at hp; subst hp
    exact ⟨Finset.mem_singleton_self r, fun w hw ↦ (mem_sortedNbrs_iff S).mp hw⟩
  exhausted u hu w he := by
    rw [initDfsState] at hu ⊢; rw [Finset.mem_singleton.mp hu] at he ⊢
    exact Or.inr ⟨(r, sortedNbrs S r), List.mem_singleton_self _, rfl,
      (mem_sortedNbrs_iff S).mpr (S.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp (hES he)))⟩

private lemma dfsInv_popEmpty (S : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel S.Adj]
    {E : Finset (Sym2 V)} {r u : V} {seenV : Finset V} {seenE : Finset (Sym2 V)}
    {rest : List (V × List V)} (hinv : DfsInv S E r (seenV, seenE, (u, []) :: rest)) :
    DfsInv S E r (seenV, seenE, rest) :=
  ⟨hinv.r_mem, hinv.seenE_sub, hinv.seenV_sub, hinv.verts_closed,
    fun p hp ↦ hinv.stack_mem p (List.mem_cons_of_mem _ hp), fun a ha w he ↦ by
      rcases hinv.exhausted a ha w he with h | ⟨p, hp, hpa, hpw⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hp with rfl | hp'
        · simp at hpw
        · exact Or.inr ⟨p, hp', hpa, hpw⟩⟩

private lemma dfsInv_skipTail (S : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel S.Adj]
    {E : Finset (Sym2 V)} {r u w : V} {ws : List V} {seenV : Finset V} {seenE : Finset (Sym2 V)}
    {rest : List (V × List V)} (hinv : DfsInv S E r (seenV, seenE, (u, w :: ws) :: rest))
    (hstep : ∀ u' ∈ seenV, ∀ w', s(u', w') ∈ E → u' = u → w' = w → s(u, w) ∈ seenE) :
    DfsInv S E r (seenV, seenE, (u, ws) :: rest) :=
  ⟨hinv.r_mem, hinv.seenE_sub, hinv.seenV_sub, hinv.verts_closed, fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hm := hinv.stack_mem (u, w :: ws) (List.mem_cons_self ..)
      exact ⟨hm.1, fun x hx ↦ hm.2 x (List.mem_cons_of_mem _ hx)⟩
    · exact hinv.stack_mem p (List.mem_cons_of_mem _ hp'), fun a ha b he ↦ by
    rcases hinv.exhausted a ha b he with h | ⟨p, hp, hpa, hpb⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp hp with rfl | hp'
      · rcases List.mem_cons.mp hpb with hbw | hbws
        · exact Or.inl (by rw [← hpa, hbw]; exact hstep a ha b he hpa.symm hbw)
        · exact Or.inr ⟨(u, ws), List.mem_cons_self .., hpa, hbws⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp', hpa, hpb⟩⟩

private lemma dfsInv_branchTrue (S : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel S.Adj]
    {E : Finset (Sym2 V)} (hES : E ⊆ S.edgeFinset) {r u w : V} {ws : List V}
    {seenV : Finset V} {seenE : Finset (Sym2 V)} {rest : List (V × List V)}
    (hinv : DfsInv S E r (seenV, seenE, (u, w :: ws) :: rest)) (heuw : s(u, w) ∈ E) :
    DfsInv S E r (dfsBranch S seenV seenE u w ws rest true) := by
  have hu_seen : u ∈ seenV := (hinv.stack_mem (u, w :: ws) (List.mem_cons_self ..)).1
  have hsubE : insert s(u, w) seenE ⊆ E := Finset.insert_subset_iff.mpr ⟨heuw, hinv.seenE_sub⟩
  have hclosed : ∀ e ∈ insert s(u, w) seenE, ∀ v ∈ e, v ∈ insert w seenV := by
    intro e he v hv; rcases Finset.mem_insert.mp he with rfl | he'
    · rcases Sym2.mem_iff.mp hv with hvu | hvw
      · exact hvu ▸ Finset.mem_insert_of_mem hu_seen
      · exact hvw ▸ Finset.mem_insert_self w seenV
    · exact Finset.mem_insert_of_mem (hinv.verts_closed e he' v hv)
  have hexh_old : ∀ a ∈ seenV, ∀ b : V, s(a, b) ∈ E →
      s(a, b) ∈ insert s(u, w) seenE ∨ ∃ p ∈ (u, ws) :: rest, p.1 = a ∧ b ∈ p.2 := by
    intro a ha b he; rcases hinv.exhausted a ha b he with h | ⟨p, hp, hpa, hpb⟩
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · rcases List.mem_cons.mp hp with rfl | hp'
      · rcases List.mem_cons.mp hpb with hbw | hbws
        · exact Or.inl (hpa ▸ hbw ▸ Finset.mem_insert_self _ _)
        · exact Or.inr ⟨(u, ws), List.mem_cons_self .., hpa, hbws⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp', hpa, hpb⟩
  by_cases hw : w ∈ seenV
  · simp only [dfsBranch, ↓reduceIte, hw]
    exact
      { r_mem := hinv.r_mem, seenE_sub := hsubE, seenV_sub := hinv.seenV_sub
        verts_closed := fun e he v hv ↦ by
          simpa [Finset.insert_eq_of_mem hw] using hclosed e he v hv
        stack_mem := fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hu_seen, fun x hx ↦ (hinv.stack_mem _ (List.mem_cons_self ..)).2 x
              (List.mem_cons_of_mem _ hx)⟩
          · exact hinv.stack_mem p (List.mem_cons_of_mem _ hp')
        exhausted := hexh_old }
  · simp only [dfsBranch, ↓reduceIte, hw]
    have hwE : w ∈ activeVerts E := mem_activeVerts_iff.mpr ⟨s(u, w), heuw, Sym2.mem_mk_right u w⟩
    exact
      { r_mem := Finset.mem_insert_of_mem hinv.r_mem, seenE_sub := hsubE
        seenV_sub := Finset.insert_subset_iff.mpr ⟨hwE, hinv.seenV_sub⟩, verts_closed := hclosed
        stack_mem := fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨Finset.mem_insert_self w seenV, fun x hx ↦ (mem_sortedNbrs_iff S).mp hx⟩
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · exact ⟨Finset.mem_insert_of_mem hu_seen, fun x hx ↦
                (hinv.stack_mem _ (List.mem_cons_self ..)).2 x (List.mem_cons_of_mem _ hx)⟩
            · have hm := hinv.stack_mem p (List.mem_cons_of_mem _ hp'')
              exact ⟨Finset.mem_insert_of_mem hm.1, hm.2⟩
        exhausted := fun a ha b he ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Or.inr ⟨(a, sortedNbrs S a), List.mem_cons_self .., rfl,
              (mem_sortedNbrs_iff S).mpr (S.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp
                (hES he)))⟩
          · rcases hexh_old a ha' b he with h | ⟨p, hp, hpa, hpb⟩
            · exact Or.inl h
            · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpa, hpb⟩ }

private lemma dfsInv_nil_eq (S : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel S.Adj]
    {E : Finset (Sym2 V)} {r : V} {seenV : Finset V} {seenE : Finset (Sym2 V)}
    (hinv : DfsInv S E r (seenV, seenE, [])) (hconn : activeComponentCount E = 1) : seenE = E := by
  apply Finset.Subset.antisymm hinv.seenE_sub; intro e he
  have hc := activeComponentCount_eq_one_iff.mp hconn
  have walk_seen : ∀ {x y : ↥(activeVerts E : Set V)},
      ((edgeSetGraph E).induce (activeVerts E : Set V)).Walk x y → x.val ∈ seenV → y.val ∈ seenV :=
    fun p ↦ by
      induction p with
      | nil => exact id
      | @cons a b c hadj _ ih =>
        intro ha
        rcases hinv.exhausted a.val ha b.val (edgeSetGraph_adj.mp hadj).1 with h | ⟨_, hp', _⟩
        · exact ih (hinv.verts_closed s(a.val, b.val) h b.val (Sym2.mem_mk_right a.val b.val))
        · cases hp'
  induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ activeVerts E := mem_activeVerts_iff.mpr ⟨s(a, b), he, Sym2.mem_mk_left a b⟩
    obtain ⟨p⟩ := hc.preconnected ⟨r, hinv.seenV_sub hinv.r_mem⟩ ⟨a, ha⟩
    rcases hinv.exhausted a (walk_seen p hinv.r_mem) b he with h | ⟨_, hp', _⟩
    · exact h
    · cases hp'

private lemma encodeLoop_snd_eq (S : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel S.Adj]
    {E : Finset (Sym2 V)} (hES : E ⊆ S.edgeFinset) (hconn : activeComponentCount E = 1)
    {r : V} {t : ℕ} (ht : E.card = t) :
    ∀ (fuel : ℕ) (st : DfsState V), DfsInv S E r st → dfsMeasure V st ≤ fuel →
      (encodeLoop S E t fuel st).2 = E
  | 0, (_, _, stack), hinv, hm => by
    have hstk : stack = [] := by rw [dfsMeasure] at hm; cases stack <;> simp_all
    subst hstk; exact dfsInv_nil_eq S hinv hconn
  | fuel + 1, (seenV, seenE, stack), hinv, hm => by
    simp only [encodeLoop]
    by_cases hstop : t ≤ seenE.card
    · simp only [hstop, ↓reduceIte]
      exact Finset.eq_of_subset_of_card_le hinv.seenE_sub (ht ▸ hstop)
    · simp only [hstop, ↓reduceIte]
      cases stack with
      | nil => exact dfsInv_nil_eq S hinv hconn
      | cons hd rest =>
        rcases hd with ⟨u, ws⟩; cases ws with
        | nil =>
          have hm' : dfsMeasure V (seenV, seenE, rest) ≤ fuel := by
            simp only [dfsMeasure, List.length_cons, stackLen, List.map_cons, List.sum_cons,
              List.length_nil] at hm ⊢; omega
          exact encodeLoop_snd_eq S hES hconn ht fuel _ (dfsInv_popEmpty S hinv) hm'
        | cons w ws =>
          have hm_drop : dfsMeasure V (seenV, seenE, (u, ws) :: rest) ≤ fuel := by
            simp only [dfsMeasure, List.length_cons, stackLen, List.map_cons, List.sum_cons,
              List.length_cons] at hm ⊢; omega
          by_cases hmem : s(u, w) ∈ seenE
          · simp only [hmem, ↓reduceIte]
            exact encodeLoop_snd_eq S hES hconn ht fuel _ (dfsInv_skipTail S hinv (u := u) (w := w)
              fun _ _ _ _ h1 h2 ↦ by subst h1 h2; exact hmem) hm_drop
          · simp only [hmem, ↓reduceIte]
            by_cases he : s(u, w) ∈ E
            · rw [decide_eq_true he]
              have hm' : dfsMeasure V (dfsBranch S seenV seenE u w ws rest true) ≤ fuel := by
                by_cases hw : w ∈ seenV
                · simp only [dfsBranch, ↓reduceIte, hw]; exact hm_drop
                · simp only [dfsBranch, ↓reduceIte, hw]
                  have hltV : seenV.card < Fintype.card V := Finset.card_lt_card
                    (Finset.ssubset_univ_iff.mpr fun h ↦ hw (h ▸ Finset.mem_univ w))
                  have hdeg : S.degree w < Fintype.card V := S.degree_lt_card_verts w
                  have hsub_mul : (Fintype.card V - (insert w seenV).card) * (Fintype.card V + 1) +
                      (Fintype.card V + 1) =
                      (Fintype.card V - seenV.card) * (Fintype.card V + 1) := by
                    rw [Finset.card_insert_of_notMem hw, ← Nat.succ_mul]; congr 1; omega
                  simp only [dfsMeasure, List.length_cons, stackLen, List.map_cons, List.sum_cons,
                    length_sortedNbrs] at hm ⊢; omega
              exact encodeLoop_snd_eq S hES hconn ht fuel _
                (dfsInv_branchTrue S hES hinv he) hm'
            · rw [decide_eq_false he]; simp only [dfsBranch, Bool.false_eq_true, ↓reduceIte]
              exact encodeLoop_snd_eq S hES hconn ht fuel _
                (dfsInv_skipTail S hinv (u := u) (w := w) fun _ _ _ he' h1 h2 ↦
                  False.elim (he (by subst h1 h2; exact he'))) hm_drop

private def bitsToFinset (m : ℕ) (bits : List Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m ↦ bits[i.val]? = some true)

private def finsetToBits (m : ℕ) (A : Finset (Fin m)) : List Bool :=
  (List.finRange m).map (fun i ↦ decide (i ∈ A))

private lemma card_bitsToFinset :
    ∀ (bits : List Bool) (m : ℕ), bits.length ≤ m → (bitsToFinset m bits).card = bits.count true
  | [], _, _ => by simp [bitsToFinset]
  | b :: bs, m, hlen => by
    cases m with
    | zero => simp at hlen
    | succ m' =>
      have ih := card_bitsToFinset bs m' (by simp only [List.length_cons] at hlen; omega)
      rw [bitsToFinset, Finset.card_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ]
      have hsum : (∑ x : Fin m', if bs[x.val]? = some true then 1 else 0) =
          (bitsToFinset m' bs).card := (Finset.card_filter _ _).symm
      rw [hsum, ih, List.count_cons]; cases b <;> simp [Nat.add_comm]

private lemma finsetToBits_bitsToFinset {m : ℕ} {bits : List Bool} (hlen : bits.length ≤ m) :
    finsetToBits m (bitsToFinset m bits) = bits ++ List.replicate (m - bits.length) false := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < m
  · have hfin : (List.finRange m)[k]? = some ⟨k, hk⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_finRange]; rfl
    rw [finsetToBits, List.getElem?_map, hfin, Option.map_some]
    simp only [bitsToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkb : k < bits.length
    · rw [List.getElem?_append_left hkb, List.getElem?_eq_getElem hkb]; cases bits[k] <;> simp
    · have hkge : bits.length ≤ k := Nat.not_lt.mp hkb
      rw [List.getElem?_append_right hkge, List.getElem?_replicate]
      simp only [show k - bits.length < m - bits.length by omega, ↓reduceIte]
      rw [List.getElem?_eq_none hkge]; simp
  · have hkm : m ≤ k := Nat.not_lt.mp hk
    rw [List.getElem?_eq_none (by simpa [finsetToBits] using hkm),
      List.getElem?_eq_none (by simp only [List.length_append, List.length_replicate]; omega)]

private lemma dfsMeasure_init_le (S : SimpleGraph V) [Fintype V] [DecidableRel S.Adj] (r : V) :
    dfsMeasure V (initDfsState S r) ≤ (Fintype.card V + 1) * (Fintype.card V + 2) := by
  have hdeg : S.degree r < Fintype.card V := S.degree_lt_card_verts r
  simp only [dfsMeasure, initDfsState, Finset.card_singleton, List.length_singleton, stackLen,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, length_sortedNbrs]
  nlinarith [Nat.sub_le (Fintype.card V) 1]

private lemma length_encodeLoop_init_le (S : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel S.Adj] {Δ : ℕ} (hΔ : ∀ v, S.degree v ≤ Δ) (E : Finset (Sym2 V)) {t : ℕ}
    (ht : 0 < t) (fuel : ℕ) (r : V) :
    (encodeLoop S E t fuel (initDfsState S r)).1.length ≤ Δ * t := by
  have hle := length_encodeLoop_le S hΔ E t fuel (initDfsState S r)
    (by simpa [initDfsState] using ht)
  simp only [initDfsState, stackLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, length_sortedNbrs, Finset.card_empty, Nat.sub_zero] at hle
  have hdeg := hΔ r; obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hsub : t'.succ - 1 = t' := by omega
  rw [hsub] at hle
  change (encodeLoop S E t'.succ fuel (initDfsState S r)).1.length ≤ S.degree r + Δ * t' at hle
  change (encodeLoop S E t'.succ fuel (initDfsState S r)).1.length ≤ Δ * (t' + 1); nlinarith

/-- For a graph `S` of maximum degree at most `Δ`, the number of connected `t`-edge subgraphs of
`S` containing vertex `r` is at most `(Δ * t).choose t`. -/
theorem card_connected_subgraph_rooted_le_choose {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] {Δ : ℕ} (hΔ : ∀ v, S.degree v ≤ Δ) (t : ℕ) (r : V) :
    ((S.edgeFinset.powersetCard t).filter
      (fun E ↦ activeComponentCount E = 1 ∧ r ∈ activeVerts E)).card ≤ (Δ * t).choose t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hempty : (S.edgeFinset.powersetCard 0).filter
        (fun E ↦ activeComponentCount E = 1 ∧ r ∈ activeVerts E) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro E hE
      rw [Finset.mem_powersetCard] at hE; simp [Finset.card_eq_zero.mp hE.2]
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · let fuel := (Fintype.card V + 1) * (Fintype.card V + 2)
    let enc : Finset (Sym2 V) → Finset (Fin (Δ * t)) :=
      fun E ↦ bitsToFinset (Δ * t) (encodeLoop S E t fuel (initDfsState S r)).1
    have hdec : ∀ E ∈ (S.edgeFinset.powersetCard t).filter
        (fun E ↦ activeComponentCount E = 1 ∧ r ∈ activeVerts E),
        decodeLoop S t fuel (finsetToBits (Δ * t) (enc E)) (initDfsState S r) = E := by
      intro E hE; rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
      have hsnd := encodeLoop_snd_eq S hE.1.1 hE.2.1 hE.1.2 fuel (initDfsState S r)
        (dfsInv_init S hE.1.1 hE.2.2) (dfsMeasure_init_le S r)
      dsimp only [enc]
      rw [finsetToBits_bitsToFinset (length_encodeLoop_init_le S hΔ E ht_pos fuel r),
        decodeLoop_append S E t fuel (initDfsState S r) _ (by rw [hsnd, hE.1.2]), hsnd]
    rw [← show ((Finset.univ : Finset (Fin (Δ * t))).powersetCard t).card = (Δ * t).choose t by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_le_card_of_injOn enc ?_ fun E₁ hE₁ E₂ hE₂ heq ↦ by
      rw [← hdec E₁ hE₁, ← hdec E₂ hE₂, heq]
    intro E hE; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hE
    rcases hE with ⟨⟨hES, hEt⟩, hconn, hr⟩
    have hsnd := encodeLoop_snd_eq S hES hconn hEt fuel (initDfsState S r)
      (dfsInv_init S hES hr) (dfsMeasure_init_le S r)
    have hlen := length_encodeLoop_init_le S hΔ E ht_pos fuel r
    have hc := count_true_encodeLoop S E t fuel (initDfsState S r)
    change _ + (∅ : Finset (Sym2 V)).card = _ at hc
    rw [Finset.card_empty, Nat.add_zero, hsnd, hEt] at hc
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [card_bitsToFinset _ (Δ * t) hlen, hc]⟩

end RootedDfs

/-! ### 4. Bounded-Degree Subgraph Component Counting -/

section SubgraphComponentCount

private lemma pow_div_exp_le_factorial (n : ℕ) :
    (n : ℝ) ^ n / Real.exp 1 ^ n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n _ =>
    cases n with
    | zero =>
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa using inv_le_one_of_one_le₀ h1
    | succ m =>
      set k : ℕ := m + 1; have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hexp : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        calc (1 + 1 / (k : ℝ)) ^ k
            ≤ (Real.exp (1 / (k : ℝ))) ^ k := by
              gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
          _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
      have hexp_div : (1 + 1 / (k : ℝ)) ^ k / Real.exp 1 ≤ 1 :=
        (div_le_one (Real.exp_pos 1)).mpr hexp
      have halg : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / Real.exp 1 ^ (k + 1) =
          ((k + 1 : ℕ) : ℝ) * (((1 + 1 / (k : ℝ)) ^ k / Real.exp 1) *
            ((k : ℝ) ^ k / Real.exp 1 ^ k)) := by
        have hk0 : (k : ℝ) ≠ 0 := hk.ne'; have hexp0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h1 : (1 + 1 / (k : ℝ)) ^ k = ((k + 1 : ℕ) : ℝ) ^ k / (k : ℝ) ^ k := by
          rw [← div_pow]; congr 1; field_simp; push_cast; ring
        rw [h1, pow_succ ((k + 1 : ℕ) : ℝ) k, pow_succ (Real.exp 1) k]; field_simp
      rw [halg, Nat.factorial_succ, Nat.cast_mul]
      calc ((k + 1 : ℕ) : ℝ) * (((1 + 1 / (k : ℝ)) ^ k / Real.exp 1) *
              ((k : ℝ) ^ k / Real.exp 1 ^ k))
          ≤ ((k + 1 : ℕ) : ℝ) * (1 * (k.factorial : ℝ)) := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by rw [one_mul]

private lemma mul_choose_le_mul_exp_pow (Δ m : ℕ) :
    (((Δ * m).choose m : ℕ) : ℝ) ≤ ((Δ : ℝ) * Real.exp 1) ^ m := by
  calc (((Δ * m).choose m : ℕ) : ℝ)
      ≤ ((Δ * m : ℕ) : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m (Δ * m)
    _ = (Δ : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [Nat.cast_mul, mul_pow, mul_div_assoc]
    _ ≤ (Δ : ℝ) ^ m * Real.exp 1 ^ m := by
        gcongr; have h := pow_div_exp_le_factorial m
        rw [div_le_iff₀ (by positivity)] at h ⊢; linarith
    _ = ((Δ : ℝ) * Real.exp 1) ^ m := by rw [mul_pow]

private def compSizes {V : Type*} [DecidableEq V] (R : Finset V) (t : ℕ) : Finset (↥R → ℕ) :=
  (Fintype.piFinset fun _ : ↥R ↦ Finset.Icc 1 t).filter (fun sz ↦ ∑ r : ↥R, sz r = t)

private def finCompSizes (c t : ℕ) : Finset (Fin c → ℕ) :=
  (Fintype.piFinset fun _ : Fin c ↦ Finset.Icc 1 t).filter (fun a ↦ ∑ i : Fin c, a i = t)

private lemma sum_Icc_two_pow_sub_lt (t : ℕ) : ∑ k ∈ Finset.Icc 1 t, 2 ^ (t - k) < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc 1 (t + 1) =
        insert 1 ((Finset.Icc 1 t).map ⟨(· + 1), Nat.succ_injective⟩) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨_, _⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_succ, Nat.sub_zero]
    rw [pow_succ]; omega

private lemma card_finCompSizes_le_two_pow : ∀ (c t : ℕ), 1 ≤ c → (finCompSizes c t).card ≤ 2 ^ t
  | 0, _, hc => by omega
  | 1, t, _ => by
    have hsub : finCompSizes 1 t ⊆ {fun _ : Fin 1 ↦ t} := fun a ha ↦ by
      rw [finCompSizes, Finset.mem_filter] at ha; simp only [Finset.mem_singleton]
      funext i; fin_cases i; simpa using ha.2
    exact ((Finset.card_le_card hsub).trans_eq (by simp)).trans Nat.one_le_two_pow
  | c + 2, t, _ => by
    let split : (Fin (c + 2) → ℕ) → Σ k : ℕ, (Fin (c + 1) → ℕ) :=
      fun a ↦ ⟨a 0, fun i ↦ a i.succ⟩
    have hmaps : Set.MapsTo split (finCompSizes (c + 2) t)
        ((Finset.Icc 1 t).sigma fun k ↦ finCompSizes (c + 1) (t - k)) := by
      intro a ha
      simp only [finCompSizes, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc] at ha
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, finCompSizes,
        Finset.mem_filter, Fintype.mem_piFinset, split]
      have hsum : a 0 + ∑ i : Fin (c + 1), a i.succ = t := by simpa [Fin.sum_univ_succ] using ha.2
      refine ⟨ha.1 0, fun i ↦ ⟨(ha.1 i.succ).1, ?_⟩, by omega⟩
      have hle : a i.succ ≤ ∑ j : Fin (c + 1), a j.succ :=
        Finset.single_le_sum (f := fun j : Fin (c + 1) ↦ a j.succ)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hinj : Function.Injective split := fun a b heq ↦ by
      funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact congrArg Sigma.fst heq
      · exact congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) j
    calc (finCompSizes (c + 2) t).card
        ≤ ((Finset.Icc 1 t).sigma fun k ↦ finCompSizes (c + 1) (t - k)).card :=
          Finset.card_le_card_of_injOn split hmaps hinj.injOn
      _ = ∑ k ∈ Finset.Icc 1 t, (finCompSizes (c + 1) (t - k)).card := by rw [Finset.card_sigma]
      _ ≤ ∑ k ∈ Finset.Icc 1 t, 2 ^ (t - k) :=
          Finset.sum_le_sum fun k _ ↦ card_finCompSizes_le_two_pow (c + 1) (t - k) (by omega)
      _ ≤ 2 ^ t := (sum_Icc_two_pow_sub_lt t).le

private lemma card_compSizes_le_two_pow {V : Type*} [DecidableEq V] {R : Finset V} {t : ℕ}
    (h1 : 1 ≤ R.card) : (compSizes R t).card ≤ 2 ^ t := by
  let e : ↥R ≃ Fin R.card := R.equivFinOfCardEq rfl
  let mapFn : (↥R → ℕ) → (Fin R.card → ℕ) := fun sz i ↦ sz (e.symm i)
  have hmaps : Set.MapsTo mapFn (compSizes R t) (finCompSizes R.card t) := fun sz hsz ↦ by
    simp only [compSizes, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc] at hsz
    simp only [finCompSizes, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc, mapFn]
    exact ⟨fun i ↦ hsz.1 (e.symm i),
      (Fintype.sum_equiv e.symm (fun i ↦ sz (e.symm i)) sz (fun _ ↦ rfl)).trans hsz.2⟩
  have hinj : (compSizes R t : Set (↥R → ℕ)).InjOn mapFn := fun _ _ _ _ heq ↦ by
    funext r; simpa [mapFn] using congrFun heq (e r)
  exact (Finset.card_le_card_of_injOn mapFn hmaps hinj).trans
    (card_finCompSizes_le_two_pow R.card t h1)

/-- For a finite graph `S` of maximum degree at most `Δ`, the number of `t`-edge subgraphs of `S`
having `c` active connected components is at most
`(2 * Δ * Real.exp 1) ^ t * (Fintype.card V).choose c`. -/
theorem card_subgraph_components_le_real {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] {Δ : ℕ} (hΔ : ∀ v, S.degree v ≤ Δ) (t c : ℕ) :
    (((S.edgeFinset.powersetCard t).filter (fun E ↦ activeComponentCount E = c)).card : ℝ) ≤
      (2 * (Δ : ℝ) * Real.exp 1) ^ t * ((Fintype.card V).choose c : ℝ) := by
  let filt := (S.edgeFinset.powersetCard t).filter (fun E ↦ activeComponentCount E = c)
  by_cases h00 : t = 0 ∧ c = 0
  · rcases h00 with ⟨rfl, rfl⟩
    have hsub : filt ⊆ {∅} := fun E hE ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hE; simp [Finset.card_eq_zero.mp hE.1.2]
    calc (filt.card : ℝ)
        ≤ (({∅} : Finset (Finset (Sym2 V))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (2 * (Δ : ℝ) * Real.exp 1) ^ 0 * ((Fintype.card V).choose 0 : ℝ) := by simp
  · by_cases hct : 1 ≤ c ∧ c ≤ t
    · rcases hct with ⟨hc1, hct⟩
      let rooted : V → ℕ → Finset (Finset (Sym2 V)) := fun r k ↦
        (S.edgeFinset.powersetCard k).filter
          (fun E ↦ activeComponentCount E = 1 ∧ r ∈ activeVerts E)
      let fam : (R : Finset V) → (↥R → ℕ) → Finset (Finset (Sym2 V)) :=
        fun R sz ↦ (Fintype.piFinset fun r : ↥R ↦ rooted r.val (sz r)).image
          (fun f ↦ Finset.univ.biUnion f)
      let cover : Finset (Finset (Sym2 V)) :=
        ((Finset.univ : Finset V).powersetCard c).biUnion fun R ↦
          (compSizes R t).biUnion fun sz ↦ fam R sz
      have hcover : filt ⊆ cover := by
        intro E hE; simp only [filt, Finset.mem_filter, Finset.mem_powersetCard] at hE
        rcases hE with ⟨⟨hES, hEt⟩, hEc⟩
        let H := (edgeSetGraph E).induce (activeVerts E : Set V)
        let R : Finset V := Finset.univ.image (fun C : H.ConnectedComponent ↦ C.out.val)
        have hR_card : R.card = c := by
          rw [Finset.card_image_of_injective]
          · simpa [activeComponentCount_def] using hEc
          · intro C₁ C₂ heq; rw [← C₁.out_eq, ← C₂.out_eq]
            exact congrArg H.connectedComponentMk (Subtype.ext heq)
        have hr_active : ∀ r, r ∈ R → r ∈ activeVerts E := fun r hr ↦ by
          obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hr; exact C.out.property
        let compOfR : ↥R → H.ConnectedComponent :=
          fun r ↦ H.connectedComponentMk ⟨r.val, hr_active r.val r.property⟩
        have hrep : ∀ r : ↥R, (compOfR r).out.val = r.val := fun r ↦ by
          obtain ⟨C, _, hC⟩ := Finset.mem_image.mp r.property
          have hcr : compOfR r = C := by
            have hout : (⟨r.val, hr_active r.val r.property⟩ : ↥(activeVerts E : Set V)) = C.out :=
              Subtype.ext hC.symm
            dsimp only [compOfR]; rw [hout]; exact C.out_eq
          rw [hcr, hC]
        have hcomp_bij : Function.Bijective compOfR :=
          ⟨fun r₁ r₂ heq ↦ Subtype.ext (by rw [← hrep r₁, heq, hrep r₂]),
            fun C ↦ ⟨⟨C.out.val, Finset.mem_image.mpr ⟨C, Finset.mem_univ C, rfl⟩⟩, C.out_eq⟩⟩
        let f : ↥R → Finset (Sym2 V) := fun r ↦ componentEdgeSet E (compOfR r)
        let sz : ↥R → ℕ := fun r ↦ (f r).card
        have hsum_sz : ∑ r : ↥R, sz r = t :=
          (Fintype.sum_equiv (Equiv.ofBijective compOfR hcomp_bij) _
            (fun C ↦ (componentEdgeSet E C).card) (fun _ ↦ rfl)).trans
            ((sum_card_componentEdgeSet E).trans hEt)
        have hsz_mem : sz ∈ compSizes R t := by
          simp only [compSizes, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          exact ⟨fun r ↦ ⟨Finset.card_pos.mpr (componentEdgeSet_nonempty _),
            hsum_sz ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)⟩, hsum_sz⟩
        have hf_mem : f ∈ Fintype.piFinset fun r : ↥R ↦ rooted r.val (sz r) := by
          rw [Fintype.mem_piFinset]; intro r
          simp only [rooted, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨componentEdgeSet_subset.trans hES, rfl⟩, activeComponentCount_componentEdgeSet _,
            mem_activeVerts_componentEdgeSet_iff.mpr ⟨hr_active r.val r.property, rfl⟩⟩
        have hbi : Finset.univ.biUnion f = E := by
          ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨fun ⟨_, her⟩ ↦ componentEdgeSet_subset her, fun he ↦ ?_⟩
          obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp ((biUnion_componentEdgeSet E).symm ▸ he)
          obtain ⟨r, rfl⟩ := hcomp_bij.2 C; exact ⟨r, hC⟩
        exact Finset.mem_biUnion.mpr
          ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR_card⟩,
            Finset.mem_biUnion.mpr ⟨sz, hsz_mem, Finset.mem_image.mpr ⟨f, hf_mem, hbi⟩⟩⟩
      have hcard_fam : ∀ (R : Finset V) (sz : ↥R → ℕ), sz ∈ compSizes R t →
          ((fam R sz).card : ℝ) ≤ ((Δ : ℝ) * Real.exp 1) ^ t := fun R sz hsz ↦ by
        have hle1 : ((fam R sz).card : ℝ) ≤ ∏ r : ↥R, ((rooted r.val (sz r)).card : ℝ) := by
          exact_mod_cast (Finset.card_image_le).trans_eq (Fintype.card_piFinset _)
        calc ((fam R sz).card : ℝ)
            ≤ ∏ r : ↥R, (((Δ * sz r).choose (sz r) : ℕ) : ℝ) :=
              hle1.trans (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun r _ ↦ by
                exact_mod_cast card_connected_subgraph_rooted_le_choose S hΔ (sz r) r.val)
          _ ≤ ∏ r : ↥R, ((Δ : ℝ) * Real.exp 1) ^ sz r :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun r _ ↦
                mul_choose_le_mul_exp_pow Δ (sz r)
          _ = ((Δ : ℝ) * Real.exp 1) ^ t := by
              rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.mp hsz).2]
      calc (filt.card : ℝ)
          ≤ ∑ R ∈ (Finset.univ : Finset V).powersetCard c,
              ∑ sz ∈ compSizes R t, ((fam R sz).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcover).trans
              (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        _ ≤ ∑ R ∈ (Finset.univ : Finset V).powersetCard c,
              ∑ _sz ∈ compSizes R t, ((Δ : ℝ) * Real.exp 1) ^ t :=
            Finset.sum_le_sum fun R _ ↦ Finset.sum_le_sum fun sz hsz ↦ hcard_fam R sz hsz
        _ = ∑ R ∈ (Finset.univ : Finset V).powersetCard c,
              ((compSizes R t).card : ℝ) * ((Δ : ℝ) * Real.exp 1) ^ t := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _R ∈ (Finset.univ : Finset V).powersetCard c,
              ((2 : ℝ) ^ t) * ((Δ : ℝ) * Real.exp 1) ^ t :=
            Finset.sum_le_sum fun R hR ↦ by
              have hsz_le : ((compSizes R t).card : ℝ) ≤ (2 : ℝ) ^ t := by
                exact_mod_cast card_compSizes_le_two_pow ((Finset.mem_powersetCard.mp hR).2 ▸ hc1)
              gcongr
        _ = (2 * (Δ : ℝ) * Real.exp 1) ^ t * ((Fintype.card V).choose c : ℝ) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]; ring
    · have hempty : filt = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro E hE hEc; rw [Finset.mem_powersetCard] at hE
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · rw [Finset.card_eq_zero.mp hE.2, activeComponentCount_empty] at hEc
          exact h00 ⟨rfl, hEc.symm⟩
        · have hE_ne : E.Nonempty := Finset.card_pos.mp (hE.2 ▸ ht_pos)
          have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ S.not_isDiag_of_mem_edgeFinset (hE.1 he)
          exact hct ⟨hEc ▸ one_le_activeComponentCount hE_ne hdiag,
            hEc ▸ hE.2 ▸ activeComponentCount_le_card E⟩
      change (filt.card : ℝ) ≤ _; rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity

end SubgraphComponentCount

/-! ### 5. Concrete Finite Witnesses -/

section Witnesses

private lemma edgeSetGraph_induce_adj_of_mem {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}
    {u v : V} (hu : u ∈ activeVerts E) (hv : v ∈ activeVerts E) (he : s(u, v) ∈ E)
    (huv : u ≠ v) :
    ((edgeSetGraph E).induce (activeVerts E : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [SimpleGraph.induce_adj, edgeSetGraph_adj]; exact ⟨he, huv⟩

/-- Concrete two-component edge set `{s(0, 1), s(2, 3)}` on `Fin 4` has `activeComponentCount = 2`.
-/
theorem activeComponentCount_two_disjoint_edges :
    activeComponentCount ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) = 2 := by
  let E : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}
  have h0 : (0 : Fin 4) ∈ activeVerts E :=
    mem_activeVerts_iff.mpr ⟨s(0, 1), by simp [E], Sym2.mem_mk_left 0 1⟩
  have h2 : (2 : Fin 4) ∈ activeVerts E :=
    mem_activeVerts_iff.mpr ⟨s(2, 3), by simp [E], Sym2.mem_mk_left 2 3⟩
  let H := (edgeSetGraph E).induce (activeVerts E : Set (Fin 4))
  let cls : ↥(activeVerts E : Set (Fin 4)) → Bool := fun v ↦ decide (v.val.val ≥ 2)
  have hcls : ∀ (u v : ↥(activeVerts E : Set (Fin 4))) (p : H.Walk u v),
      p.IsPath → cls u = cls v := by
    intro u v p hp; induction p with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      have hab := (edgeSetGraph_adj.mp hadj).1
      have hstep : cls a = cls b := by
        rcases Finset.mem_insert.mp hab with h1 | h2'
        · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            · change a.val = _ at ha; change b.val = _ at hb; simp [cls, ha, hb]
        · rw [Finset.mem_singleton, Sym2.eq_iff] at h2'; rcases h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            · change a.val = _ at ha; change b.val = _ at hb; simp [cls, ha, hb]
      exact hstep.trans (ih hp.of_cons)
  let toBool : H.ConnectedComponent → Bool := SimpleGraph.ConnectedComponent.lift cls hcls
  let ofBool : Bool → H.ConnectedComponent := fun b ↦
    if b then H.connectedComponentMk ⟨2, h2⟩ else H.connectedComponentMk ⟨0, h0⟩
  have hequiv : H.ConnectedComponent ≃ Bool :=
    { toFun := toBool, invFun := ofBool
      left_inv := fun C ↦ C.ind fun ⟨v, hv⟩ ↦ by
        change ofBool (cls ⟨v, hv⟩) = H.connectedComponentMk ⟨v, hv⟩
        fin_cases v
        · simp [ofBool, cls]
        · simpa [ofBool, cls] using SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (edgeSetGraph_induce_adj_of_mem h0 hv (by simp [E]) (by decide))
        · simp [ofBool, cls]
        · simpa [ofBool, cls] using SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (edgeSetGraph_induce_adj_of_mem h2 hv (by simp [E]) (by decide))
      right_inv := fun b ↦ by cases b <;> simp [ofBool, toBool, cls] }
  rw [activeComponentCount_def, Fintype.card_congr hequiv, Fintype.card_bool]

/-- Sharpness witness for `card_activeVerts_le_card_add_activeComponentCount`: `{s(0, 1), s(2, 3)}`
on `Fin 4` achieves equality `4 = 2 + 2`. -/
theorem card_activeVerts_eq_add_activeComponentCount_witness :
    let E : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}
    (activeVerts E).card = E.card + activeComponentCount E ∧
      (activeVerts E).card ≤ E.card + activeComponentCount E := by
  intro E
  have hcount : activeComponentCount E = 2 := activeComponentCount_two_disjoint_edges
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | h2
    · decide
    · rw [Finset.mem_singleton.mp h2]; decide
  have hle := card_activeVerts_le_card_add_activeComponentCount hdiag
  have hv : (activeVerts E).card = 4 := by decide
  have he : E.card = 2 := by decide
  exact ⟨by omega, hle⟩

/-- Non-vacuity and bound witness on `cycleGraph 4` (`Δ = 2`, `t = 2`, `r = 0`): the rooted
connected `2`-edge subgraph family is nonempty and satisfies `card ≤ (2 * 2).choose 2 = 6`. -/
theorem card_connected_subgraph_rooted_cycleFour_witness :
    let F := ((SimpleGraph.cycleGraph 4).edgeFinset.powersetCard 2).filter
      (fun E ↦ activeComponentCount E = 1 ∧ (0 : Fin 4) ∈ activeVerts E)
    1 ≤ F.card ∧ F.card ≤ (2 * 2).choose 2 := by
  intro F
  have hΔ : ∀ v : Fin 4, (SimpleGraph.cycleGraph 4).degree v ≤ 2 := fun v ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le]
  have hle := card_connected_subgraph_rooted_le_choose (SimpleGraph.cycleGraph 4) hΔ 2 0
  let E₀ : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 1), s((1 : Fin 4), 2)}
  have hE₀_0 : (0 : Fin 4) ∈ activeVerts E₀ :=
    mem_activeVerts_iff.mpr ⟨s(0, 1), by simp [E₀], Sym2.mem_mk_left 0 1⟩
  have hE₀_1 : (1 : Fin 4) ∈ activeVerts E₀ :=
    mem_activeVerts_iff.mpr ⟨s(0, 1), by simp [E₀], Sym2.mem_mk_right 0 1⟩
  have hE₀_conn : activeComponentCount E₀ = 1 := by
    rw [activeComponentCount_eq_one_iff, SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, hE₀_0⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    have h01 :=
      (edgeSetGraph_induce_adj_of_mem hE₀_0 hE₀_1 (by simp [E₀]) (by decide)).reachable
    fin_cases v
    · rfl
    · exact h01
    · exact h01.trans
        (edgeSetGraph_induce_adj_of_mem hE₀_1 hv (by simp [E₀]) (by decide)).reachable
    · exfalso; exact (by decide : (3 : Fin 4) ∉ activeVerts E₀) hv
  have hmem : E₀ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨by decide, by decide⟩, hE₀_conn, hE₀_0⟩
  exact ⟨Finset.card_pos.mpr ⟨E₀, hmem⟩, hle⟩

/-- Sharpness witness on `⊤ : SimpleGraph (Fin 2)` (`Δ = 1`, `t = 1`, `r = 0`): equality holds
in `card_connected_subgraph_rooted_le_choose` with cardinality `1 = (1 * 1).choose 1`. -/
theorem card_connected_subgraph_rooted_completeTwo_sharp :
    let F := (((⊤ : SimpleGraph (Fin 2)).edgeFinset).powersetCard 1).filter
      (fun E ↦ activeComponentCount E = 1 ∧ (0 : Fin 2) ∈ activeVerts E)
    F.card = (1 * 1).choose 1 := by
  intro F
  have hΔ : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1 := fun v ↦ by
    fin_cases v <;> decide
  have hle : F.card ≤ (1 * 1).choose 1 :=
    card_connected_subgraph_rooted_le_choose (⊤ : SimpleGraph (Fin 2)) hΔ 1 0
  let E₀ : Finset (Sym2 (Fin 2)) := {s((0 : Fin 2), 1)}
  have hE₀_0 : (0 : Fin 2) ∈ activeVerts E₀ :=
    mem_activeVerts_iff.mpr ⟨s(0, 1), by simp [E₀], Sym2.mem_mk_left 0 1⟩
  have hE₀_conn : activeComponentCount E₀ = 1 := by
    rw [activeComponentCount_eq_one_iff, SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, hE₀_0⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    fin_cases v
    · rfl
    · exact (edgeSetGraph_induce_adj_of_mem hE₀_0 hv (by simp [E₀]) (by decide)).reachable
  have hmem : E₀ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨by decide, by decide⟩, hE₀_conn, hE₀_0⟩
  have hge : 1 ≤ F.card := Finset.card_pos.mpr ⟨E₀, hmem⟩
  have hchoose : (1 * 1).choose 1 = 1 := by simp
  omega

end Witnesses

end SimpleGraph
