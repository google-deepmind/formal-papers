module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Copy

/-!
# Semicomplete Digraphs, Linear Condensation, Camion's Theorem, and Moon's Subtournament Theorem

This module develops the structural and Hamiltonian theory of semicomplete digraphs
(`Digraph.IsSemicomplete`, loopless digraphs in which every pair of distinct vertices is joined by
at least one directed arc) on arbitrary and finite vertex types, building on
`PaperLib.Combinatorics.Digraph.{Basic, Tournament, Connectivity, Components, Copy}`:

1. **Semicomplete digraphs, Boolean and simple-graph bridges, and spanning tournaments**:
   `Digraph.IsSemicomplete` with characterizations via `Digraph.toSimpleGraphInclusive` and
   `D ⊔ D.reverse = (⊤ : SimpleGraph V).toDigraph`; exact relation to `Digraph.IsTournament` via
   `Digraph.IsOriented`; closure under `Digraph.reverse`, `Digraph.induce`, `Digraph.Iso`, and
   loopless spanning superdigraphs; existence of spanning tournaments on arbitrary types via
   well-ordering (`IsSemicomplete.exists_spanning_isTournament`), Rédei's Hamiltonian chains and
   paths, kings, and finite degree / arc-count lower bounds.
2. **Linear condensation of strongly connected components**:
   totality of the reachability partial order on `D.SCC` (`IsSemicomplete.toSCC_le_or_le`),
   complete one-way adjacency between distinct components
   (`IsSemicomplete.adj_and_not_adj_of_toSCC_lt`), canonical linear order
   `IsSemicomplete.sccLinearOrder`, and strictly monotone finite component indexing
   (`IsSemicomplete.exists_scc_equiv_fin_strictMono`,
   `IsSemicomplete.exists_scc_equiv_fin_card_strictMono`).
3. **Camion's theorem (1959), spanning strongly connected tournaments, and vertex-pancyclicity**:
   inductive cycle extension yielding simple Hamiltonian cycles through every vertex in strongly
   connected semicomplete digraphs on `2 ≤ Fintype.card V` and `3 ≤ Fintype.card V`
   (`IsSemicomplete.exists_hamiltonian_cycle_at`,
   `IsSemicomplete.exists_hamiltonian_cycle_of_two_le_card`,
   `IsSemicomplete.exists_hamiltonian_cycle`), existence of a spanning strongly connected
   tournament for `3 ≤ Fintype.card V`
   (`IsSemicomplete.exists_spanning_isTournament_isStronglyConnected`), and vertex-pancyclicity
   (`IsSemicomplete.exists_isCycle_of_isStronglyConnected`).
4. **Moon's subtournament theorem (1966)**:
   strongly connected induced subtournaments of every size `3 ≤ k ≤ Fintype.card V` in strongly
   connected finite tournaments (`IsTournament.exists_finset_induce_isStronglyConnected_mem`,
   `IsTournament.exists_finset_induce_isStronglyConnected`), strongly connected induced
   semicomplete subdigraphs (`IsSemicomplete.exists_finset_induce_isStronglyConnected`), and copies
   of strongly connected `k`-tournaments inside strongly connected semicomplete digraphs
   (`IsSemicomplete.exists_tournament_containsCopy_isStronglyConnected`).
5. **Finite separation and boundary witnesses**:
   sharpness of `3 ≤ Fintype.card V` on `Fin 2`, symmetric and mixed strongly connected
   non-tournament semicomplete digraphs on `Fin 3`, and a non-strongly-connected transitive
   semicomplete digraph on `Fin 4`.

## Main declarations

- `Digraph.IsSemicomplete`, `Digraph.isSemicomplete_def`, `Digraph.isSemicomplete_iff`,
  `Digraph.isSemicomplete_iff_isLoopless_and_top_le_toSimpleGraphInclusive`,
  `Digraph.isTournament_iff_isSemicomplete_and_isOriented`,
  `Digraph.IsSemicomplete.exists_spanning_isTournament`,
  `Digraph.IsSemicomplete.exists_hamiltonian_path`, `Digraph.IsSemicomplete.exists_isKing`
- `Digraph.IsSemicomplete.toSCC_le_or_le`, `Digraph.IsSemicomplete.adj_and_not_adj_of_toSCC_lt`,
  `Digraph.IsSemicomplete.sccLinearOrder`,
  `Digraph.IsSemicomplete.exists_scc_equiv_fin_strictMono`,
  `Digraph.IsSemicomplete.exists_scc_equiv_fin_card_strictMono`
- `Digraph.IsSemicomplete.exists_hamiltonian_cycle_at`,
  `Digraph.IsSemicomplete.exists_hamiltonian_cycle_of_two_le_card`,
  `Digraph.IsSemicomplete.exists_hamiltonian_cycle`,
  `Digraph.IsSemicomplete.isStronglyConnected_iff_exists_hamiltonian_cycle`,
  `Digraph.IsSemicomplete.exists_spanning_isTournament_isStronglyConnected`,
  `Digraph.IsSemicomplete.exists_isCycle_of_isStronglyConnected`
- `Digraph.IsTournament.exists_finset_induce_isStronglyConnected_mem`,
  `Digraph.IsTournament.exists_finset_induce_isStronglyConnected`,
  `Digraph.IsSemicomplete.exists_finset_induce_isStronglyConnected`,
  `Digraph.IsSemicomplete.exists_tournament_containsCopy_isStronglyConnected`

## References

* Daniel Iľkovič, *$L_2$ Turán Problems for Small Tournaments and Stability*, arXiv:2609.05042
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Semicomplete Digraphs, Characterizations, Closure, and Spanning Tournaments -/

section SemicompleteBasic
variable {V : Type*}

/-- A digraph `D` on `V` is semicomplete if it is loopless and every pair of distinct vertices is
joined by at least one directed arc. -/
def IsSemicomplete (D : Digraph V) : Prop :=
  D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u

/-- Definitional unfolding of `Digraph.IsSemicomplete`. -/
lemma isSemicomplete_def (D : Digraph V) :
    D.IsSemicomplete = (D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u) := rfl

/-- Characterization of `Digraph.IsSemicomplete` by looplessness and arc totality on distinct
vertices. -/
@[grind =] theorem isSemicomplete_iff {D : Digraph V} :
    D.IsSemicomplete ↔ D.IsLoopless ∧ ∀ ⦃u v : V⦄, u ≠ v → D.Adj u v ∨ D.Adj v u := .rfl

/-- Every semicomplete digraph is loopless. -/
theorem IsSemicomplete.isLoopless {D : Digraph V} (hD : D.IsSemicomplete) : D.IsLoopless := hD.1

/-- Between any two distinct vertices of a semicomplete digraph, at least one directed arc is
present. -/
theorem IsSemicomplete.adj_or_adj {D : Digraph V} (hD : D.IsSemicomplete) {u v : V}
    (hne : u ≠ v) : D.Adj u v ∨ D.Adj v u := hD.2 hne

/-- In a semicomplete digraph, if `u ≠ v` and `(v, u)` is not an arc, then `(u, v)` is an arc. -/
theorem IsSemicomplete.adj_of_not_adj {D : Digraph V} (hD : D.IsSemicomplete) {u v : V}
    (hne : u ≠ v) (hnvu : ¬ D.Adj v u) : D.Adj u v :=
  (hD.adj_or_adj hne).resolve_right hnvu

/-- A digraph `D` is semicomplete if and only if `D` is loopless and its inclusive underlying
simple graph contains `⊤ : SimpleGraph V`. -/
theorem isSemicomplete_iff_isLoopless_and_top_le_toSimpleGraphInclusive {D : Digraph V} :
    D.IsSemicomplete ↔ D.IsLoopless ∧ (⊤ : SimpleGraph V) ≤ D.toSimpleGraphInclusive :=
  and_congr_right' ⟨fun h _ _ huv ↦ ⟨huv.ne, h huv.ne⟩, fun h _ _ hne ↦ (h hne).2⟩

/-- The inclusive underlying simple graph of a semicomplete digraph is the complete simple graph
`⊤ : SimpleGraph V`. -/
theorem IsSemicomplete.toSimpleGraphInclusive_eq_top {D : Digraph V} (hD : D.IsSemicomplete) :
    D.toSimpleGraphInclusive = ⊤ :=
  top_le_iff.mp (isSemicomplete_iff_isLoopless_and_top_le_toSimpleGraphInclusive.mp hD).2

/-- Boolean converse-union characterization: `D` is semicomplete if and only if
`D ⊔ D.reverse = (⊤ : SimpleGraph V).toDigraph`. -/
theorem isSemicomplete_iff_sup_reverse_eq_top_toDigraph {D : Digraph V} :
    D.IsSemicomplete ↔ D ⊔ D.reverse = (⊤ : SimpleGraph V).toDigraph := by
  refine ⟨fun hD ↦ ?_, fun hsup ↦ ?_⟩
  · ext u v
    simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.elim hD.isLoopless.ne_of_adj fun hvu ↦ (hD.isLoopless.ne_of_adj hvu).symm,
      fun hne ↦ hD.adj_or_adj hne⟩
  · refine ⟨fun v hvv ↦ ?_, fun u v hne ↦ ?_⟩
    · have htop : (⊤ : SimpleGraph V).toDigraph.Adj v v :=
        hsup ▸ (.inl hvv : (D ⊔ D.reverse).Adj v v)
      exact htop rfl
    · have htop : (⊤ : SimpleGraph V).toDigraph.Adj u v := hne
      exact (hsup.symm ▸ htop : (D ⊔ D.reverse).Adj u v)

/-- Every tournament is semicomplete. -/
theorem IsTournament.isSemicomplete {D : Digraph V} (hD : D.IsTournament) : D.IsSemicomplete :=
  ⟨hD.isLoopless, fun _ _ hne ↦ hD.adj_or_adj hne⟩

/-- A digraph is a tournament if and only if it is both semicomplete and oriented (asymmetric). -/
theorem isTournament_iff_isSemicomplete_and_isOriented {D : Digraph V} :
    D.IsTournament ↔ D.IsSemicomplete ∧ D.IsOriented := by
  rw [isTournament_iff_inf_reverse_and_sup_reverse,
    isSemicomplete_iff_sup_reverse_eq_top_toDigraph, isOriented_iff_inf_reverse_eq_bot, and_comm]

/-- The loopless complete bidirected digraph `(⊤ : SimpleGraph V).toDigraph` is semicomplete. -/
@[simp] theorem isSemicomplete_toDigraph_top :
    (⊤ : SimpleGraph V).toDigraph.IsSemicomplete :=
  ⟨SimpleGraph.isLoopless_toDigraph ⊤, fun _ _ hne ↦ .inl hne⟩

/-- Arc reversal preserves and reflects semicompleteness. -/
@[simp] theorem isSemicomplete_reverse_iff {D : Digraph V} :
    D.reverse.IsSemicomplete ↔ D.IsSemicomplete :=
  ⟨fun h ↦ ⟨isLoopless_reverse_iff.mp h.1, fun _ _ hne ↦ (h.2 hne).symm⟩,
    fun h ↦ ⟨isLoopless_reverse_iff.mpr h.1, fun _ _ hne ↦ (h.2 hne).symm⟩⟩

/-- Induced subdigraphs of a semicomplete digraph are semicomplete. -/
theorem IsSemicomplete.induce {D : Digraph V} (hD : D.IsSemicomplete) (S : Set V) :
    (D.induce S).IsSemicomplete :=
  ⟨hD.isLoopless.induce S, fun _ _ hne ↦
    (hD.adj_or_adj (Subtype.val_injective.ne hne)).imp induce_adj.mpr induce_adj.mpr⟩

/-- Digraph isomorphisms preserve and reflect semicompleteness. -/
theorem Iso.isSemicomplete_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsSemicomplete ↔ E.IsSemicomplete := by
  rw [Digraph.isSemicomplete_iff, Digraph.isSemicomplete_iff, φ.isLoopless_iff]
  refine and_congr_right' ⟨fun h x y hne ↦ ?_,
    fun h u v hne ↦ (h (φ.injective.ne hne)).imp φ.map_rel_iff.mp φ.map_rel_iff.mp⟩
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  exact (h fun huv ↦ hne (congrArg φ huv)).imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr

/-- Semicompleteness is upward closed among loopless spanning superdigraphs. -/
theorem IsSemicomplete.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (hloop : D₂.IsLoopless)
    (h₁ : D₁.IsSemicomplete) : D₂.IsSemicomplete :=
  ⟨hloop, fun _ _ hne ↦ (h₁.adj_or_adj hne).imp (@hle _ _) (@hle _ _)⟩

/-- Every semicomplete digraph on an arbitrary vertex type contains a spanning tournament,
constructed by breaking opposite-arc pairs via a well-ordering of `V`. -/
theorem IsSemicomplete.exists_spanning_isTournament {D : Digraph V} (hD : D.IsSemicomplete) :
    ∃ T : Digraph V, T ≤ D ∧ T.IsTournament := by
  refine ⟨⟨fun u v ↦ D.Adj u v ∧ (¬ D.Adj v u ∨ WellOrderingRel u v)⟩, fun _ _ h ↦ h.1, ?_⟩
  rw [isTournament_iff_isSemicomplete_and_isOriented]
  refine ⟨⟨fun v ⟨hvv, _⟩ ↦ hD.isLoopless.not_adj_self v hvv, fun u v hne ↦ ?_⟩,
    fun u v ⟨huv, hor₁⟩ ⟨hvu, hor₂⟩ ↦
      asymm (hor₁.resolve_left (not_not.mpr hvu)) (hor₂.resolve_left (not_not.mpr huv))⟩
  by_cases huv : D.Adj u v
  · by_cases hvu : D.Adj v u
    · rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
      exacts [.inl ⟨huv, .inr hlt⟩, (hne rfl).elim, .inr ⟨hvu, .inr hgt⟩]
    · exact .inl ⟨huv, .inl hvu⟩
  · exact .inr ⟨hD.adj_of_not_adj hne.symm huv, .inl huv⟩

/-- **Rédei's Hamiltonian chain theorem for semicomplete digraphs**: every finite semicomplete
digraph admits a duplicate-free spanning list with consecutive vertices adjacent in `D`. -/
theorem IsSemicomplete.exists_hamiltonian_chain [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) :
    ∃ l : List V, l.Nodup ∧ (∀ v : V, v ∈ l) ∧ l.length = Fintype.card V ∧ l.IsChain D.Adj := by
  obtain ⟨T, hTD, hT⟩ := hD.exists_spanning_isTournament
  obtain ⟨l, hnodup, hmem, hlen, hchain⟩ := hT.exists_hamiltonian_chain
  exact ⟨l, hnodup, hmem, hlen, hchain.imp fun _ _ h ↦ hTD h⟩

/-- **Rédei's Hamiltonian path theorem for semicomplete digraphs**: every semicomplete digraph on a
finite nonempty vertex type admits a simple directed Hamiltonian path. -/
theorem IsSemicomplete.exists_hamiltonian_path [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsSemicomplete) :
    ∃ (s t : V) (p : TauCeti.ArrowWalk D.AdjHom s t),
      p.IsPath ∧ (∀ v : V, v ∈ p.vertices) ∧ p.length + 1 = Fintype.card V := by
  obtain ⟨T, hTD, hT⟩ := hD.exists_spanning_isTournament
  obtain ⟨s, t, p, hp, hmem, hlen⟩ := hT.exists_hamiltonian_path
  let φ : T.Hom D := (Copy.ofLE hTD).toHom
  have hv : (φ.mapArrowWalk p).vertices = p.vertices :=
    (Hom.vertices_mapArrowWalk φ p).trans (List.map_id _)
  exact ⟨s, t, φ.mapArrowWalk p,
    (TauCeti.ArrowWalk.isPath_def _).mpr (hv ▸ (TauCeti.ArrowWalk.isPath_def p).mp hp),
    fun v ↦ hv ▸ hmem v, (congrArg (· + 1) (Hom.length_mapArrowWalk φ p)).trans hlen⟩

/-- Every semicomplete digraph on a finite nonempty vertex type possesses a king. -/
theorem IsSemicomplete.exists_isKing [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsSemicomplete) : ∃ v : V, D.IsKing v := by
  obtain ⟨T, hTD, hT⟩ := hD.exists_spanning_isTournament
  obtain ⟨v, hv⟩ := hT.exists_isKing
  refine ⟨v, isKing_iff.mpr fun w ↦ ?_⟩
  rcases isKing_iff.mp hv w with rfl | hvw | ⟨u, hvu, huw⟩
  exacts [.inl rfl, .inr (.inl (hTD hvw)), .inr (.inr ⟨u, hTD hvu, hTD huw⟩)]

/-- Every vertex `v` of a finite semicomplete digraph satisfies
`Fintype.card V - 1 ≤ D.outDegree v + D.inDegree v`. -/
theorem IsSemicomplete.card_sub_one_le_outDegree_add_inDegree [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (v : V) :
    Fintype.card V - 1 ≤ D.outDegree v + D.inDegree v := by
  obtain ⟨T, hTD, hT⟩ := hD.exists_spanning_isTournament
  rw [← hT.outDegree_add_inDegree v]
  exact Nat.add_le_add (outDegree_mono hTD v) (inDegree_mono hTD v)

/-- Every finite semicomplete digraph on `V` has at least `(Fintype.card V).choose 2` directed
arcs. -/
theorem IsSemicomplete.choose_two_le_arcCount [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) : (Fintype.card V).choose 2 ≤ D.arcCount := by
  obtain ⟨T, hTD, hT⟩ := hD.exists_spanning_isTournament
  rw [← hT.arcCount_eq_choose_two]
  exact arcCount_mono hTD

end SemicompleteBasic

/-! ### 2. Linear Condensation of Strongly Connected Components -/

section LinearCondensation
variable {V : Type*}

/-- In a semicomplete digraph, any two strongly connected components are comparable in the
directed reachability partial order. -/
theorem IsSemicomplete.toSCC_le_or_le {D : Digraph V} (hD : D.IsSemicomplete) (C₁ C₂ : D.SCC) :
    C₁ ≤ C₂ ∨ C₂ ≤ C₁ := by
  obtain ⟨u, rfl⟩ := D.toSCC_surjective C₁; obtain ⟨v, rfl⟩ := D.toSCC_surjective C₂
  by_cases huv : u = v
  exacts [.inl (huv ▸ le_rfl), (hD.adj_or_adj huv).imp toSCC_le_of_adj toSCC_le_of_adj]

/-- In a semicomplete digraph, whenever `D.toSCC u < D.toSCC v`, there is a forward arc `(u, v)`
and no backward arc `(v, u)`. -/
theorem IsSemicomplete.adj_and_not_adj_of_toSCC_lt {D : Digraph V} (hD : D.IsSemicomplete)
    {u v : V} (hlt : D.toSCC u < D.toSCC v) : D.Adj u v ∧ ¬ D.Adj v u := by
  have hnvu : ¬ D.Adj v u := fun hvu ↦ not_le_of_gt hlt (toSCC_le_of_adj hvu)
  exact ⟨hD.adj_of_not_adj (fun heq ↦ hlt.ne (congrArg D.toSCC heq)) hnvu, hnvu⟩

/-- The canonical linear order on `D.SCC` extending the condensation reachability partial order of
a semicomplete digraph `D`. -/
@[instance_reducible]
noncomputable def IsSemicomplete.sccLinearOrder {D : Digraph V} (hD : D.IsSemicomplete) :
    LinearOrder D.SCC := by
  classical
  exact { (inferInstance : PartialOrder D.SCC) with
    le_total := hD.toSCC_le_or_le, toDecidableLE := Classical.decRel _ }

/-- Non-strict comparison under `hD.sccLinearOrder` agrees with the reachability order on `D.SCC`.
-/
@[simp] theorem IsSemicomplete.sccLinearOrder_le {D : Digraph V} (hD : D.IsSemicomplete)
    (C₁ C₂ : D.SCC) : @LE.le D.SCC hD.sccLinearOrder.toLE C₁ C₂ ↔ C₁ ≤ C₂ := .rfl

/-- Strict comparison under `hD.sccLinearOrder` agrees with strict reachability order on `D.SCC`. -/
@[simp] theorem IsSemicomplete.sccLinearOrder_lt {D : Digraph V} (hD : D.IsSemicomplete)
    (C₁ C₂ : D.SCC) : @LT.lt D.SCC hD.sccLinearOrder.toLT C₁ C₂ ↔ C₁ < C₂ := .rfl

/-- **Linear condensation of finite semicomplete digraphs (`Fintype D.SCC` form)**: there exists an
order-preserving bijection `e : Fin (Fintype.card D.SCC) ≃ D.SCC` such that every earlier component
dominates every later component completely in one direction. -/
theorem IsSemicomplete.exists_scc_equiv_fin_card_strictMono {D : Digraph V} [Fintype D.SCC]
    (hD : D.IsSemicomplete) :
    ∃ e : Fin (Fintype.card D.SCC) ≃ D.SCC,
      (∀ i j : Fin (Fintype.card D.SCC), i ≤ j ↔ e i ≤ e j) ∧
      (∀ ⦃i j : Fin (Fintype.card D.SCC)⦄, i < j →
        ∀ ⦃u : V⦄, u ∈ (e i).carrier → ∀ ⦃v : V⦄, v ∈ (e j).carrier →
          D.Adj u v ∧ ¬ D.Adj v u) := by
  let iso := @Fintype.orderIsoFinOfCardEq D.SCC hD.sccLinearOrder _ (Fintype.card D.SCC) rfl
  refine ⟨iso.toEquiv, fun i j ↦ iso.map_rel_iff.symm, fun i j hij u hu v hv ↦ ?_⟩
  refine hD.adj_and_not_adj_of_toSCC_lt ?_
  rw [SCC.mem_carrier.mp hu, SCC.mem_carrier.mp hv]
  exact lt_of_le_of_ne (iso.map_rel_iff.mpr hij.le) (iso.injective.ne hij.ne)

/-- **Linear condensation of finite semicomplete digraphs**: on any finite vertex type `V`, there
exists `p : ℕ` and an order-preserving bijection `e : Fin p ≃ D.SCC` such that for all `i < j`,
`u ∈ (e i).carrier`, and `v ∈ (e j).carrier`, `D.Adj u v ∧ ¬ D.Adj v u`. -/
theorem IsSemicomplete.exists_scc_equiv_fin_strictMono [Finite V] {D : Digraph V}
    (hD : D.IsSemicomplete) :
    ∃ (p : ℕ) (e : Fin p ≃ D.SCC),
      (∀ i j : Fin p, i ≤ j ↔ e i ≤ e j) ∧
      (∀ ⦃i j : Fin p⦄, i < j →
        ∀ ⦃u : V⦄, u ∈ (e i).carrier → ∀ ⦃v : V⦄, v ∈ (e j).carrier →
          D.Adj u v ∧ ¬ D.Adj v u) := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  obtain ⟨e, hle, hadj⟩ := hD.exists_scc_equiv_fin_card_strictMono
  exact ⟨Fintype.card D.SCC, e, hle, hadj⟩

end LinearCondensation

/-! ### 3. Camion's Theorem and Spanning Strongly Connected Tournaments -/

section CamionAndSpanningTournament
variable {V : Type*}

/-- Package a base vertex `v` and interior list `xs` into a `TauCeti.ArrowWalk` cycle at `v`. -/
private lemma exists_isCycle_of_base_list_semicomplete {D : Digraph V} {v : V} {xs : List V}
    (hnodup : (v :: xs).Nodup) (hchain : (v :: (xs ++ [v])).IsChain D.Adj) :
    ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = (v :: xs).length := by
  let L : List V := v :: (xs ++ [v])
  have hlast : L.getLast? = some v := List.getLast?_concat (l := v :: xs)
  let c : TauCeti.ArrowWalk D.AdjHom v v := (D.arrowWalkEquiv v v).symm ⟨L, hchain, rfl, hlast⟩
  have hcv : c.vertices = L := vertices_arrowWalkEquiv_symm_apply _
  have hvlen : c.vertices.length = c.length + 1 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
  have hlen : c.length = (v :: xs).length := by
    rw [hcv] at hvlen
    simp only [L, List.length_cons, List.length_append, List.length_nil] at hvlen ⊢
    omega
  exact ⟨c, (TauCeti.ArrowWalk.isCycle_def c).mpr ⟨hlen ▸ Nat.succ_pos _,
    hcv ▸ (List.perm_append_singleton v xs).nodup_iff.mpr hnodup⟩, hlen⟩

/-- Insert an external vertex `w` into `a :: (ys ++ [b])` where `D.Adj a w` and some vertex of
`ys ++ [b]` fails `D.Adj · w`, using semicompleteness at the first transition. -/
private lemma insert_between_adj_not_adj_semicomplete {D : Digraph V} (hD : D.IsSemicomplete)
    {w b : V} :
    ∀ {a : V} (ys : List V), (a :: (ys ++ [b])).IsChain D.Adj →
      (∀ u ∈ a :: (ys ++ [b]), u ≠ w) → D.Adj a w → (∃ u ∈ ys ++ [b], ¬ D.Adj u w) →
      ∃ ys' : List V, ys'.Perm (w :: ys) ∧ (a :: (ys' ++ [b])).IsChain D.Adj
  | a, [], _, hne, haw, ⟨u, hu, hnuw⟩ => by
    obtain rfl : u = b := by simpa using hu
    exact ⟨[w], .refl _, List.isChain_cons_cons.mpr ⟨haw, List.isChain_cons_cons.mpr
      ⟨hD.adj_of_not_adj (hne u (by simp)).symm hnuw, List.isChain_singleton u⟩⟩⟩
  | a, y :: rest, hchain, hne, haw, ⟨u, hu, hnuw⟩ => by
    obtain ⟨hay, hrest⟩ := List.isChain_cons_cons.mp hchain
    by_cases hyw : D.Adj y w
    · obtain ⟨rest', hperm, hchain'⟩ := insert_between_adj_not_adj_semicomplete hD rest hrest
        (fun z hz ↦ hne z (List.mem_cons_of_mem a hz)) hyw
        ⟨u, (List.mem_cons.mp hu).resolve_left fun huy ↦ hnuw (huy ▸ hyw), hnuw⟩
      exact ⟨y :: rest', (hperm.cons y).trans (List.Perm.swap w y rest),
        List.isChain_cons_cons.mpr ⟨hay, hchain'⟩⟩
    · exact ⟨w :: y :: rest, .refl _, List.isChain_cons_cons.mpr ⟨haw, List.isChain_cons_cons.mpr
        ⟨hD.adj_of_not_adj (hne y (by simp)).symm hyw, hrest⟩⟩⟩

/-- In a strongly connected semicomplete digraph on at least `2` vertices, every vertex `v` lies on
a simple cycle of length `2` or `3`. -/
private lemma exists_short_base_cycle_semicomplete [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (hcard : 2 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected)
    (v : V) :
    ∃ xs : List V, 2 ≤ (v :: xs).length ∧ (v :: xs).length ≤ Fintype.card V ∧
      (v :: xs).Nodup ∧ (v :: (xs ++ [v])).IsChain D.Adj := by
  by_cases h2 : ∃ x : V, D.Adj v x ∧ D.Adj x v
  · obtain ⟨x, hvx, hxv⟩ := h2
    refine ⟨[x], le_rfl, hcard, List.nodup_cons.mpr ⟨by simp [hD.isLoopless.ne_of_adj hvx],
      List.nodup_singleton x⟩, List.isChain_cons_cons.mpr ⟨hvx, List.isChain_cons_cons.mpr
        ⟨hxv, List.isChain_singleton v⟩⟩⟩
  · push Not at h2
    have hex_ne : ∃ u : V, u ≠ v := by
      by_contra hall; push Not at hall
      have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm; omega
    obtain ⟨u, huv_ne⟩ := hex_ne
    obtain ⟨b₀, hb₀_ne, y₀, hy₀_nc, hb₀y₀⟩ :=
      hstrong.exists_adj_mem_notMem (S := ({v} : Set V)ᶜ) ⟨u, huv_ne⟩
        fun hall ↦ (Set.mem_compl_singleton_iff.mp (hall ▸ Set.mem_univ v)) rfl
    obtain rfl : y₀ = v := Classical.not_not.mp hy₀_nc
    have hb₀_notMem : b₀ ∉ insert y₀ (D.outNeighborSet y₀) := by
      rintro (rfl | hvb₀); exacts [hb₀_ne rfl, h2 b₀ hvb₀ hb₀y₀]
    obtain ⟨x, hx_mem, y, hy_notMem, hxy⟩ :=
      hstrong.exists_adj_mem_notMem (S := insert y₀ (D.outNeighborSet y₀))
        ⟨y₀, Set.mem_insert y₀ _⟩ fun hall ↦ hb₀_notMem (hall ▸ Set.mem_univ b₀)
    have hvx : D.Adj y₀ x := hx_mem.resolve_left fun hxv ↦ hy_notMem (.inr (hxv ▸ hxy))
    have hyv_ne : y ≠ y₀ := fun heq ↦ hy_notMem (by rw [heq]; exact Set.mem_insert y₀ _)
    have hyv : D.Adj y y₀ := hD.adj_of_not_adj hyv_ne fun hvy ↦ hy_notMem (.inr hvy)
    have hnodup : ([y₀, x, y] : List V).Nodup := List.nodup_cons.mpr
      ⟨by simp [hD.isLoopless.ne_of_adj hvx, hyv_ne.symm], List.nodup_cons.mpr
        ⟨by simp [hD.isLoopless.ne_of_adj hxy], List.nodup_singleton y⟩⟩
    have hcard3 : 3 ≤ Fintype.card V := by
      classical
      have h3 : #([y₀, x, y] : List V).toFinset = 3 := List.toFinset_card_of_nodup hnodup
      exact h3 ▸ (Finset.card_le_univ ([y₀, x, y] : List V).toFinset).trans_eq Finset.card_univ
    exact ⟨[x, y], by simp, hcard3, hnodup, List.isChain_cons_cons.mpr ⟨hvx,
      List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hyv,
        List.isChain_singleton y₀⟩⟩⟩⟩

/-- Extend a base-`v` cycle of length `2 ≤ k < Fintype.card V` to length `k + 1` in a strongly
connected semicomplete digraph `D`. -/
private lemma extend_base_cycle_semicomplete [Fintype V] {D : Digraph V} (hD : D.IsSemicomplete)
    (hstrong : D.IsStronglyConnected) {v : V} {xs : List V}
    (hk₂ : 2 ≤ (v :: xs).length) (hlt : (v :: xs).length < Fintype.card V)
    (hnodup : (v :: xs).Nodup) (hchain : (v :: (xs ++ [v])).IsChain D.Adj) :
    ∃ xs' : List V, (v :: xs').length = (v :: xs).length + 1 ∧
      (v :: xs').Nodup ∧ (v :: (xs' ++ [v])).IsChain D.Adj := by
  classical
  let U : Set V := {u | u ∈ v :: xs}
  have hex_out : ∃ w₀, w₀ ∉ U := by
    by_contra hall; push Not at hall
    have hle : Fintype.card V ≤ (v :: xs).length := by
      rw [← Finset.card_univ, ← List.toFinset_card_of_nodup hnodup]
      exact Finset.card_le_card fun x _ ↦ List.mem_toFinset.mpr (hall x)
    omega
  obtain ⟨w₀, hw₀⟩ := hex_out
  have hnodup_insert {w : V} (hwU : w ∉ U) : (v :: w :: xs).Nodup :=
    List.nodup_cons.mpr ⟨fun hmem ↦ (List.mem_cons.mp hmem).elim
        (fun hvw_eq ↦ hwU (hvw_eq ▸ List.mem_cons_self)) (List.nodup_cons.mp hnodup).1,
      List.nodup_cons.mpr ⟨fun hw_xs ↦ hwU (List.mem_cons_of_mem v hw_xs),
        (List.nodup_cons.mp hnodup).2⟩⟩
  by_cases hmixed : ∃ w ∉ U, (∃ u ∈ U, D.Adj u w) ∧ (∃ u' ∈ U, D.Adj w u')
  · obtain ⟨w, hwU, ⟨u, huU, huw⟩, ⟨u', hu'U, hwu'⟩⟩ := hmixed
    by_cases hall_beat : ∀ z ∈ U, D.Adj z w
    · rcases List.mem_cons.mp hu'U with hu'v | hu'_xs
      · subst u'
        have hxs_ne : xs ≠ [] := by intro hnil; simp [hnil] at hk₂
        let init : List V := xs.dropLast
        let z : V := xs.getLast hxs_ne
        have hxs_eq : init ++ [z] = xs := List.dropLast_append_getLast hxs_ne
        have hzU : z ∈ U := List.mem_cons_of_mem v (List.getLast_mem hxs_ne)
        have hperm : (init ++ [z, w]).Perm (w :: xs) := by
          rw [← hxs_eq]; simpa [List.append_assoc] using List.perm_append_singleton w (init ++ [z])
        refine ⟨init ++ [z, w], by rw [← hxs_eq]; simp,
          (hperm.cons v).nodup_iff.mpr (hnodup_insert hwU), ?_⟩
        have hsplit : v :: (xs ++ [v]) = (v :: init) ++ [z, v] := by
          rw [← hxs_eq]; simp [List.append_assoc]
        rw [hsplit] at hchain
        obtain ⟨hchain₁, _, hbound⟩ := List.isChain_append.mp hchain
        have hsplit' : v :: ((init ++ [z, w]) ++ [v]) = (v :: init) ++ [z, w, v] := by
          simp [List.append_assoc]
        rw [hsplit']
        exact List.isChain_append.mpr ⟨hchain₁, List.isChain_cons_cons.mpr ⟨hall_beat z hzU,
          List.isChain_cons_cons.mpr ⟨hwu', List.isChain_singleton v⟩⟩,
          fun a ha b hb ↦ hbound a ha b (by simpa using hb)⟩
      · obtain ⟨xs₁, xs₂, rfl⟩ := List.append_of_mem hu'_xs
        have hperm : (xs₁ ++ w :: u' :: xs₂).Perm (w :: (xs₁ ++ u' :: xs₂)) := List.perm_middle
        refine ⟨xs₁ ++ w :: u' :: xs₂, by simp; omega,
          (hperm.cons v).nodup_iff.mpr (hnodup_insert hwU), ?_⟩
        have hsplit : v :: ((xs₁ ++ u' :: xs₂) ++ [v]) = (v :: xs₁) ++ (u' :: (xs₂ ++ [v])) := by
          simp [List.append_assoc]
        rw [hsplit] at hchain
        obtain ⟨hchain₁, hchain₂, _⟩ := List.isChain_append.mp hchain
        have hp_last : (v :: xs₁).getLast? = some ((v :: xs₁).getLast (List.cons_ne_nil v xs₁)) :=
          List.getLast?_eq_some_getLast (List.cons_ne_nil v xs₁)
        have hpU : (v :: xs₁).getLast (List.cons_ne_nil v xs₁) ∈ U := by
          rcases List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil v xs₁)) with hp_eq | hp_xs₁
          · rw [hp_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem v (List.mem_append_left _ hp_xs₁)
        have hsplit' :
            v :: ((xs₁ ++ w :: u' :: xs₂) ++ [v]) = (v :: xs₁) ++ (w :: u' :: (xs₂ ++ [v])) := by
          simp [List.append_assoc]
        rw [hsplit']
        exact List.isChain_append.mpr ⟨hchain₁, List.isChain_cons_cons.mpr ⟨hwu', hchain₂⟩,
          fun a ha b hb ↦ by
            rw [hp_last] at ha; injection ha with hap
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            exact hap ▸ hb ▸ hall_beat _ hpU⟩
    · push Not at hall_beat
      obtain ⟨z₀, hz₀U, hnz₀w⟩ := hall_beat
      have hne_all : ∀ z ∈ v :: (xs ++ [v]), z ≠ w := by
        intro z hz heq; subst heq
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hwU List.mem_cons_self
        · rcases List.mem_append.mp hz' with hz_xs | hzv
          exacts [hwU (List.mem_cons_of_mem v hz_xs),
            hwU ((List.mem_singleton.mp hzv) ▸ List.mem_cons_self)]
      by_cases hvw : D.Adj v w
      · have hz₀_xs : z₀ ∈ xs ++ [v] := List.mem_append_left _ <|
          (List.mem_cons.mp hz₀U).resolve_left fun hzv_eq ↦ hnz₀w (hzv_eq ▸ hvw)
        obtain ⟨xs', hperm, hchain'⟩ :=
          insert_between_adj_not_adj_semicomplete hD xs hchain hne_all hvw ⟨z₀, hz₀_xs, hnz₀w⟩
        exact ⟨xs', by simp [hperm.length_eq],
          (hperm.cons v).nodup_iff.mpr (hnodup_insert hwU), hchain'⟩
      · have hu_xs : u ∈ xs := (List.mem_cons.mp huU).resolve_left fun huv_eq ↦ hvw (huv_eq ▸ huw)
        obtain ⟨xs₁, xs₂, rfl⟩ := List.append_of_mem hu_xs
        have hsplit : v :: ((xs₁ ++ u :: xs₂) ++ [v]) = (v :: xs₁) ++ (u :: (xs₂ ++ [v])) := by
          simp [List.append_assoc]
        rw [hsplit] at hchain
        obtain ⟨hchain₁, hchain₂, hbound⟩ := List.isChain_append.mp hchain
        obtain ⟨xs₂', hperm₂, hchain₂'⟩ := insert_between_adj_not_adj_semicomplete hD xs₂ hchain₂
          (fun z hz ↦ hne_all z (by rw [hsplit]; exact List.mem_append_right _ hz))
          huw ⟨v, by simp, hvw⟩
        let xs' := xs₁ ++ u :: xs₂'
        have hmid : (xs₁ ++ u :: w :: xs₂).Perm (w :: (xs₁ ++ u :: xs₂)) := by
          simpa [List.append_assoc] using List.perm_middle (l₁ := xs₁ ++ [u]) (a := w) (l₂ := xs₂)
        have hperm : xs'.Perm (w :: (xs₁ ++ u :: xs₂)) :=
          ((hperm₂.cons u).append_left xs₁).trans hmid
        have hchain' : (v :: (xs' ++ [v])).IsChain D.Adj := by
          have hsplit' : v :: (xs' ++ [v]) = (v :: xs₁) ++ (u :: (xs₂' ++ [v])) := by
            simp [xs', List.append_assoc]
          rw [hsplit']; exact List.isChain_append.mpr ⟨hchain₁, hchain₂', hbound⟩
        exact ⟨xs', by simp [hperm.length_eq],
          (hperm.cons v).nodup_iff.mpr (hnodup_insert hwU), hchain'⟩
  · have hdich : ∀ w ∉ U, ((∀ u ∈ U, D.Adj w u) ∧ (∀ u ∈ U, ¬ D.Adj u w)) ∨
        ((∀ u ∈ U, D.Adj u w) ∧ (∀ u ∈ U, ¬ D.Adj w u)) := fun w hwU ↦ by
      by_cases hex_in : ∃ u ∈ U, D.Adj u w
      · have hno : ∀ u' ∈ U, ¬ D.Adj w u' := fun u' hu'U hwu' ↦
          hmixed ⟨w, hwU, hex_in, ⟨u', hu'U, hwu'⟩⟩
        exact .inr ⟨fun u' hu'U ↦ hD.adj_of_not_adj (fun heq ↦ hwU (heq ▸ hu'U)) (hno u' hu'U), hno⟩
      · push Not at hex_in
        exact .inl ⟨fun u huU ↦ hD.adj_of_not_adj (fun heq ↦ hwU (heq ▸ huU)) (hex_in u huU),
          hex_in⟩
    let Win : Set V := {w | w ∉ U ∧ (∀ u ∈ U, D.Adj w u) ∧ (∀ u ∈ U, ¬ D.Adj u w)}
    let Wout : Set V := {w | w ∉ U ∧ (∀ u ∈ U, D.Adj u w) ∧ (∀ u ∈ U, ¬ D.Adj w u)}
    have hvU : v ∈ U := List.mem_cons_self
    obtain ⟨u₁, hu₁U, y₀, hy₀U, hu₁y₀⟩ :=
      hstrong.exists_adj_mem_notMem (S := U) ⟨v, hvU⟩ fun hall ↦ hw₀ (hall ▸ Set.mem_univ w₀)
    have hy₀_out : y₀ ∈ Wout := ⟨hy₀U, (hdich y₀ hy₀U).resolve_left fun h ↦ h.2 u₁ hu₁U hu₁y₀⟩
    obtain ⟨x₀, hx₀U, u₂, hu₂_nc, hx₀u₂⟩ :=
      hstrong.exists_adj_mem_notMem (S := Uᶜ) ⟨w₀, hw₀⟩ fun hall ↦
        (hall ▸ Set.mem_univ v : v ∈ Uᶜ) hvU
    have hx₀_in : x₀ ∈ Win := ⟨hx₀U, (hdich x₀ hx₀U).resolve_right fun h ↦
      h.2 u₂ (Classical.not_not.mp hu₂_nc) hx₀u₂⟩
    have hy₀_not_in : y₀ ∈ Winᶜ := fun hy_in ↦ hy_in.2.2 v hvU (hy₀_out.2.1 v hvU)
    obtain ⟨y, hy_not_in, x, hx_not_compl, hyx⟩ :=
      hstrong.exists_adj_mem_notMem (S := Winᶜ) ⟨y₀, hy₀_not_in⟩ fun hall ↦
        (hall ▸ Set.mem_univ x₀ : x₀ ∈ Winᶜ) hx₀_in
    have hx_in : x ∈ Win := Classical.not_not.mp hx_not_compl
    have hy_not_U : y ∉ U := fun hyU ↦ hx_in.2.2 y hyU hyx
    have hy_out : y ∈ Wout :=
      ⟨hy_not_U, (hdich y hy_not_U).resolve_left fun h ↦ hy_not_in ⟨hy_not_U, h⟩⟩
    rcases xs with _ | ⟨c₁, _ | ⟨c₂, rest'⟩⟩
    · simp at hk₂
    · refine ⟨[y, x], rfl, List.nodup_cons.mpr
        ⟨fun hmem ↦ (List.mem_cons.mp hmem).elim (fun hvy ↦ hy_out.1 (hvy ▸ hvU))
          (fun hvx_eq ↦ hx_in.1 ((List.mem_singleton.mp hvx_eq) ▸ hvU)),
          List.nodup_cons.mpr ⟨fun hyx_mem ↦
            hD.isLoopless.not_adj_self y ((List.mem_singleton.mp hyx_mem) ▸ hyx),
            List.nodup_singleton x⟩⟩,
        List.isChain_cons_cons.mpr ⟨hy_out.2.1 v hvU, List.isChain_cons_cons.mpr ⟨hyx,
          List.isChain_cons_cons.mpr ⟨hx_in.2.1 v hvU, List.isChain_singleton v⟩⟩⟩⟩
    · refine ⟨y :: x :: c₂ :: rest', by simp, ?_, ?_⟩
      · have hsub_nodup : (v :: c₂ :: rest').Nodup :=
          hnodup.sublist (List.cons_sublist_cons.mpr (List.sublist_cons_self c₁ (c₂ :: rest')))
        have hc₂_sub : ∀ z ∈ c₂ :: rest', z ∈ U :=
          fun z hz ↦ List.mem_cons_of_mem v (List.mem_cons_of_mem c₁ hz)
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, fun hx_rest ↦ hx_in.1 (hc₂_sub x hx_rest),
          (List.nodup_cons.mp hsub_nodup).2⟩
        · intro hv_mem
          rcases List.mem_cons.mp hv_mem with rfl | hv_mem'
          · exact hy_out.1 hvU
          · rcases List.mem_cons.mp hv_mem' with rfl | hv_rest
            exacts [hx_in.1 hvU, (List.nodup_cons.mp hsub_nodup).1 hv_rest]
        · intro hy_mem
          rcases List.mem_cons.mp hy_mem with rfl | hy_rest
          exacts [hD.isLoopless.not_adj_self y hyx, hy_out.1 (hc₂_sub y hy_rest)]
      · have hc₂U : c₂ ∈ U := List.mem_cons_of_mem v (List.mem_cons_of_mem c₁ List.mem_cons_self)
        exact List.isChain_cons_cons.mpr ⟨hy_out.2.1 v hvU, List.isChain_cons_cons.mpr ⟨hyx,
          List.isChain_cons_cons.mpr ⟨hx_in.2.1 c₂ hc₂U,
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).2⟩⟩⟩

/-- Build a Hamiltonian base-`v` cycle list of length `Fintype.card V` in a strongly connected
semicomplete digraph with `2 ≤ Fintype.card V`. -/
private lemma exists_hamiltonian_base_list [Fintype V] {D : Digraph V} (hD : D.IsSemicomplete)
    (hcard : 2 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected) (v : V) :
    ∃ xs : List V, (v :: xs).length = Fintype.card V ∧
      (v :: xs).Nodup ∧ (v :: (xs ++ [v])).IsChain D.Adj := by
  have hstep : ∀ d : ℕ, (∃ xs : List V, (v :: xs).length + d = Fintype.card V ∧
      2 ≤ (v :: xs).length ∧ (v :: xs).Nodup ∧ (v :: (xs ++ [v])).IsChain D.Adj) →
      ∃ xs : List V, (v :: xs).length = Fintype.card V ∧
        (v :: xs).Nodup ∧ (v :: (xs ++ [v])).IsChain D.Adj := by
    intro d; induction d with
    | zero => rintro ⟨xs, hlen, -, hnodup, hchain⟩; exact ⟨xs, hlen, hnodup, hchain⟩
    | succ d ih =>
      rintro ⟨xs, hlen, hk₂, hnodup, hchain⟩
      obtain ⟨xs', hlen', hnodup', hchain'⟩ :=
        extend_base_cycle_semicomplete hD hstrong hk₂ (by omega) hnodup hchain
      exact ih ⟨xs', by omega, by omega, hnodup', hchain'⟩
  obtain ⟨xs₀, hk₂, hle, hnodup₀, hchain₀⟩ :=
    exists_short_base_cycle_semicomplete hD hcard hstrong v
  exact hstep (Fintype.card V - (v :: xs₀).length) ⟨xs₀, by omega, hk₂, hnodup₀, hchain₀⟩

/-- **Camion's theorem (rooted `2 ≤ Fintype.card V` form)**: in a strongly connected finite
semicomplete digraph on at least `2` vertices, every vertex `v` belongs to a simple directed
Hamiltonian cycle of length `Fintype.card V`. -/
theorem IsSemicomplete.exists_hamiltonian_cycle_at [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (hcard : 2 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected)
    (v : V) :
    ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = Fintype.card V := by
  obtain ⟨xs, hlen, hnodup, hchain⟩ := exists_hamiltonian_base_list hD hcard hstrong v
  obtain ⟨c, hc, hclen⟩ := exists_isCycle_of_base_list_semicomplete hnodup hchain
  exact ⟨c, hc, hclen.trans hlen⟩

/-- **Camion's theorem (`2 ≤ Fintype.card V` form)**: every strongly connected finite semicomplete
digraph on at least `2` vertices admits a simple directed Hamiltonian cycle. -/
theorem IsSemicomplete.exists_hamiltonian_cycle_of_two_le_card [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (hcard : 2 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = Fintype.card V := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact ⟨v, hD.exists_hamiltonian_cycle_at hcard hstrong v⟩

/-- **Camion's theorem (`3 ≤ Fintype.card V` form)**: every strongly connected finite semicomplete
digraph on at least `3` vertices admits a simple directed Hamiltonian cycle. -/
theorem IsSemicomplete.exists_hamiltonian_cycle [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (hcard : 3 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = Fintype.card V :=
  hD.exists_hamiltonian_cycle_of_two_le_card (by omega) hstrong

/-- Any finite digraph admitting a simple directed Hamiltonian cycle is strongly connected. -/
private lemma isStronglyConnected_of_exists_hamiltonian_cycle [Fintype V] {D : Digraph V}
    {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle)
    (hlen : c.length = Fintype.card V) : D.IsStronglyConnected := by
  classical
  have hmem_all : ∀ w : V, w ∈ c.vertices := by
    have hvlen : c.vertices.length = c.length + 1 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
    have htail_len : c.vertices.tail.length = Fintype.card V := by
      rw [List.length_tail, hvlen, hlen]; omega
    have hfinset : c.vertices.tail.toFinset = Finset.univ := Finset.eq_univ_of_card _
      ((List.toFinset_card_of_nodup ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2).trans htail_len)
    exact fun w ↦ List.mem_of_mem_tail (List.mem_toFinset.mp (hfinset.symm ▸ Finset.mem_univ w))
  refine isStronglyConnected_iff_quiver.mpr ((@Quiver.isStronglyConnected_iff V ⟨D.AdjHom⟩).mpr
    fun x y ↦ ?_)
  obtain ⟨_, p₂, -⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v v c x (hmem_all x)
  obtain ⟨q₁, _, -⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v v c y (hmem_all y)
  exact ⟨TauCeti.ArrowWalk.comp (Q := D.AdjHom) p₂ q₁⟩

/-- **Camion's equivalence (`2 ≤ Fintype.card V` form)**: a finite semicomplete digraph on at least
`2` vertices is strongly connected if and only if it contains a simple directed Hamiltonian cycle.
-/
theorem IsSemicomplete.isStronglyConnected_iff_exists_hamiltonian_cycle_of_two_le_card [Fintype V]
    {D : Digraph V} (hD : D.IsSemicomplete) (hcard : 2 ≤ Fintype.card V) :
    D.IsStronglyConnected ↔
      ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = Fintype.card V :=
  ⟨hD.exists_hamiltonian_cycle_of_two_le_card hcard,
    fun ⟨_, _, hc, hlen⟩ ↦ isStronglyConnected_of_exists_hamiltonian_cycle hc hlen⟩

/-- **Camion's equivalence (`3 ≤ Fintype.card V` form)**: a finite semicomplete digraph on at least
`3` vertices is strongly connected if and only if it contains a simple directed Hamiltonian cycle.
-/
theorem IsSemicomplete.isStronglyConnected_iff_exists_hamiltonian_cycle [Fintype V]
    {D : Digraph V} (hD : D.IsSemicomplete) (hcard : 3 ≤ Fintype.card V) :
    D.IsStronglyConnected ↔
      ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = Fintype.card V :=
  hD.isStronglyConnected_iff_exists_hamiltonian_cycle_of_two_le_card (by omega)

/-- **Spanning strongly connected tournament theorem**: every strongly connected finite semicomplete
digraph on at least `3` vertices contains a spanning strongly connected tournament `T ≤ D`. -/
theorem IsSemicomplete.exists_spanning_isTournament_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (hcard : 3 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected) :
    ∃ T : Digraph V, T ≤ D ∧ T.IsTournament ∧ T.IsStronglyConnected := by
  classical
  let n : ℕ := Fintype.card V
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨xs, hlen, hnodup, hchain⟩ := exists_hamiltonian_base_list hD (by omega) hstrong v₀
  let cyc : List V := v₀ :: xs
  have hcyc_len : cyc.length = n := hlen
  let f : Fin n → V := fun i ↦ cyc[i.val]'(i.isLt.trans_eq hcyc_len.symm)
  have hf_inj : Injective f := fun i j hij ↦ Fin.ext (Fin.mk.inj
    ((List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.val, i.isLt.trans_eq hcyc_len.symm⟩) (a₂ :=
          ⟨j.val, j.isLt.trans_eq hcyc_len.symm⟩) hij))
  let σ : Fin n ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, Fintype.card_fin n⟩)
  have hσ_apply : ∀ i : Fin n, σ i = cyc[i.val]'(i.isLt.trans_eq hcyc_len.symm) := fun _ ↦ rfl
  let next : Fin n → Fin n := fun i ↦ if hi : i.val + 1 < n then ⟨i.val + 1, hi⟩ else ⟨0, by omega⟩
  have hchain_cyc : (cyc ++ [v₀]).IsChain D.Adj := hchain
  have hlen_app : (cyc ++ [v₀]).length = n + 1 := by simp [hcyc_len]
  have hcyc_next_adj : ∀ i : Fin n, D.Adj (σ i) (σ (next i)) := fun i ↦ by
    have hget := List.isChain_iff_getElem.mp hchain_cyc i.val (by omega)
    have hleft : (cyc ++ [v₀])[i.val]'(by omega) = σ i := by
      rw [List.getElem_append_left (i.isLt.trans_eq hcyc_len.symm), hσ_apply]
    by_cases hi : i.val + 1 < n
    · have hright : (cyc ++ [v₀])[i.val + 1]'(by omega) = σ (next i) := by
        simp only [next, hi, ↓reduceDIte]
        rw [List.getElem_append_left (hi.trans_eq hcyc_len.symm), hσ_apply]
      rwa [hleft, hright] at hget
    · have hright : (cyc ++ [v₀])[i.val + 1]'(by omega) = σ (next i) := by
        simp only [next, hi, ↓reduceDIte]; rw [List.getElem_append_right (by omega)]
        simp [hσ_apply, cyc]
      rwa [hleft, hright] at hget
  let CAdj : V → V → Prop := fun x y ↦ next (σ.symm x) = σ.symm y
  have hCAdj_le : ∀ {x y : V}, CAdj x y → D.Adj x y := fun {x y} hxy ↦ by
    have h := hcyc_next_adj (σ.symm x); rwa [hxy, σ.apply_symm_apply, σ.apply_symm_apply] at h
  have hCAdj_asymm : ∀ {x y : V}, CAdj x y → ¬ CAdj y x := fun {x y} hxy hyx ↦ by
    have h1 : (next (σ.symm x)).val = (σ.symm y).val := congrArg Fin.val hxy
    have h2 : (next (σ.symm y)).val = (σ.symm x).val := congrArg Fin.val hyx
    have hi := (σ.symm x).isLt; have hj := (σ.symm y).isLt
    dsimp only [next] at h1 h2; split_ifs at h1 h2 <;> simp only at h1 h2 <;> omega
  let T : Digraph V := ⟨fun x y ↦ CAdj x y ∨
    (¬ CAdj x y ∧ ¬ CAdj y x ∧ D.Adj x y ∧ (¬ D.Adj y x ∨ σ.symm x < σ.symm y))⟩
  have hTD : T ≤ D := fun _ _ h ↦ h.elim hCAdj_le fun h' ↦ h'.2.2.1
  have hT_tour : T.IsTournament := by
    rw [isTournament_iff_isSemicomplete_and_isOriented]
    refine ⟨⟨hD.isLoopless.anti hTD, fun x y hne ↦ ?_⟩, fun x y hxy hyx ↦ ?_⟩
    · by_cases hcxy : CAdj x y
      · exact .inl (.inl hcxy)
      · by_cases hcyx : CAdj y x
        · exact .inr (.inl hcyx)
        · by_cases hdxy : D.Adj x y
          · by_cases hdyx : D.Adj y x
            · exact (lt_or_gt_of_ne (σ.symm.injective.ne hne)).imp
                (fun hlt ↦ .inr ⟨hcxy, hcyx, hdxy, .inr hlt⟩)
                (fun hgt ↦ .inr ⟨hcyx, hcxy, hdyx, .inr hgt⟩)
            · exact .inl (.inr ⟨hcxy, hcyx, hdxy, .inl hdyx⟩)
          · exact .inr (.inr ⟨hcyx, hcxy, hD.adj_of_not_adj hne.symm hdxy, .inl hdxy⟩)
    · rcases hxy with hcxy | ⟨_, hncyx, hdxy, hor₁⟩
      · rcases hyx with hcyx | ⟨_, hncxy', _⟩
        exacts [hCAdj_asymm hcxy hcyx, hncxy' hcxy]
      · rcases hyx with hcyx | ⟨_, _, hdyx, hor₂⟩
        exacts [hncyx hcyx, lt_asymm (hor₁.resolve_left (not_not.mpr hdyx))
          (hor₂.resolve_left (not_not.mpr hdxy))]
  have hC_le_T : ∀ i : Fin n, T.Adj (σ i) (σ (next i)) := fun _ ↦ .inl (by simp [CAdj])
  have hreach_fwd : ∀ k : ℕ, ∀ hk : k < n, ReflTransGen T.Adj (σ ⟨0, by omega⟩) (σ ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).tail (by simpa only [next, hk, ↓reduceDIte] using hC_le_T ⟨k, by omega⟩)
  have hreach_back : ∀ d : ℕ, ∀ m : ℕ, ∀ hm : m < n, m + d = n →
      ReflTransGen T.Adj (σ ⟨m, hm⟩) (σ ⟨0, by omega⟩) := by
    intro d; induction d with
    | zero => intro m hm hmd; omega
    | succ d ih =>
      intro m hm hmd
      by_cases hd : d = 0
      · have hnlt : ¬ m + 1 < n := by omega
        simpa only [next, hnlt, ↓reduceDIte] using ReflTransGen.single (hC_le_T ⟨m, hm⟩)
      · have hlt : m + 1 < n := by omega
        exact ReflTransGen.head
          (by simpa only [next, hlt, ↓reduceDIte] using hC_le_T ⟨m, hm⟩)
          (ih (m + 1) hlt (by omega))
  refine ⟨T, hTD, hT_tour, fun x y ↦ ?_⟩
  rw [← σ.apply_symm_apply x, ← σ.apply_symm_apply y]
  exact (hreach_back (n - (σ.symm x).val) (σ.symm x).val (σ.symm x).isLt (by omega)).trans
    (hreach_fwd (σ.symm y).val (σ.symm y).isLt)

/-- **Vertex-pancyclicity of strongly connected semicomplete digraphs**: in a strongly connected
finite semicomplete digraph on at least `3` vertices, every vertex `v` belongs to a simple directed
cycle of every length `3 ≤ k ≤ Fintype.card V`. -/
theorem IsSemicomplete.exists_isCycle_of_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (hcard : 3 ≤ Fintype.card V) (hstrong : D.IsStronglyConnected)
    (v : V) {k : ℕ} (hk₃ : 3 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = k := by
  obtain ⟨T, hTD, hT, hTstrong⟩ :=
    hD.exists_spanning_isTournament_isStronglyConnected hcard hstrong
  obtain ⟨c, hc, hlen⟩ := hT.exists_isCycle_of_isStronglyConnected hcard
    (isStronglyConnected_iff_quiver.mp hTstrong) v hk₃ hkV
  let φ : T.Hom D := (Copy.ofLE hTD).toHom
  have hv : (φ.mapArrowWalk c).vertices = c.vertices :=
    (Hom.vertices_mapArrowWalk φ c).trans (List.map_id _)
  have hc_def := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  exact ⟨φ.mapArrowWalk c,
    (TauCeti.ArrowWalk.isCycle_def _).mpr
      ⟨(Hom.length_mapArrowWalk φ c).symm ▸ hc_def.1, hv ▸ hc_def.2⟩,
    (Hom.length_mapArrowWalk φ c).trans hlen⟩

end CamionAndSpanningTournament

/-! ### 4. Moon's Subtournament Theorem -/

section MoonSubtournament
variable {V : Type*}

/-- Extract a strongly connected `k`-element vertex subset containing `v` from a simple cycle of
length `k` based at `v`. -/
private lemma finset_induce_isStronglyConnected_of_isCycle {D : Digraph V}
    {v : V} {k : ℕ} {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) (hlen : c.length = k) :
    ∃ S : Finset V, v ∈ S ∧ #S = k ∧ (D.induce (S : Set V)).IsStronglyConnected := by
  classical
  obtain ⟨hc_pos, htail_nodup⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  have hc_pos' : 0 < @Quiver.Path.length V ⟨D.AdjHom⟩ v v c := hc_pos
  have hlen' : @Quiver.Path.length V ⟨D.AdjHom⟩ v v c = k := hlen
  let S : Finset V := c.vertices.tail.toFinset
  have hvlen : c.vertices.length = @Quiver.Path.length V ⟨D.AdjHom⟩ v v c + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
  have htail_len : c.vertices.tail.length = k := by rw [List.length_tail, hvlen, hlen']; omega
  have hcard : #S = k := (List.toFinset_card_of_nodup htail_nodup).trans htail_len
  have hne : c.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v v c
  have hv_tail : v ∈ c.vertices.tail := by
    have hlast_eq := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v v c hne
    cases hlist : c.vertices with
    | nil => exact (hne hlist).elim
    | cons a tail =>
      have hnil : tail ≠ [] := fun ht ↦ by
        have hlen1 : c.vertices.length = 1 := by simp [hlist, ht]
        omega
      have hlast_cons : (a :: tail).getLast (List.cons_ne_nil a tail) = v := by
        simpa [hlist] using hlast_eq
      rw [List.getLast_cons hnil] at hlast_cons
      exact hlast_cons ▸ List.getLast_mem hnil
  have hvS : v ∈ S := List.mem_toFinset.mpr hv_tail
  have hmem_c : ∀ w ∈ c.vertices, w ∈ (S : Set V) := fun w hw ↦ by
    rw [← List.cons_head_tail hne, @Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v v c hne] at hw
    exact (List.mem_cons.mp hw).elim (fun h ↦ h ▸ Finset.mem_coe.mpr hvS)
      fun hwt ↦ Finset.mem_coe.mpr (List.mem_toFinset.mpr hwt)
  refine ⟨S, hvS, hcard, fun x y ↦ ?_⟩
  obtain ⟨p₁, p₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v v c x.val
    (List.mem_of_mem_tail (List.mem_toFinset.mp x.property))
  have hsub₂ : ∀ w ∈ TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p₂, w ∈ (S : Set V) := fun w hw ↦
    hmem_c w (by
      rw [hp, TauCeti.ArrowWalk.vertices_comp (Q := D.AdjHom) p₁ p₂]
      exact List.mem_append_right _ hw)
  obtain ⟨q₁, r₂, hq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v v c y.val
    (List.mem_of_mem_tail (List.mem_toFinset.mp y.property))
  have hsub₁ : ∀ w ∈ TauCeti.ArrowWalk.vertices (Q := D.AdjHom) q₁, w ∈ (S : Set V) := fun w hw ↦ by
    have hw_split : w ∈ (@Quiver.Path.vertices V ⟨D.AdjHom⟩ v y.val q₁).dropLast ++ [y.val] := by
      rw [@Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ v y.val q₁]; exact hw
    refine hmem_c w ?_; rw [hq, TauCeti.ArrowWalk.vertices_comp (Q := D.AdjHom) q₁ r₂]
    exact (List.mem_append.mp hw_split).elim (List.mem_append_left _) fun hy' ↦
      List.mem_append_right _ ((List.mem_singleton.mp hy') ▸
        @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ y.val v r₂)
  refine reflTransGen_induce_iff.mpr ⟨TauCeti.ArrowWalk.comp (Q := D.AdjHom) p₂ q₁, fun w hw ↦ ?_⟩
  rw [TauCeti.ArrowWalk.vertices_comp (Q := D.AdjHom)] at hw
  exact (List.mem_append.mp hw).elim (fun hw₂ ↦ hsub₂ w (List.dropLast_subset _ hw₂)) (hsub₁ w)

/-- **Moon's subtournament theorem (vertex-rooted form)**: in a strongly connected finite
tournament `D`, for every vertex `v` and every `3 ≤ k ≤ Fintype.card V`, there exists a `k`-element
subset `S : Finset V` containing `v` whose induced subdigraph is a strongly connected tournament.
-/
theorem IsTournament.exists_finset_induce_isStronglyConnected_mem [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hstrong : D.IsStronglyConnected) (v : V) {k : ℕ}
    (hk₃ : 3 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ S : Finset V, v ∈ S ∧ S.card = k ∧
      (D.induce (S : Set V)).IsTournament ∧ (D.induce (S : Set V)).IsStronglyConnected := by
  obtain ⟨c, hc, hlen⟩ := hD.exists_isCycle_of_isStronglyConnected (hk₃.trans hkV)
    (isStronglyConnected_iff_quiver.mp hstrong) v hk₃ hkV
  obtain ⟨S, hvS, hcard, hS_strong⟩ := finset_induce_isStronglyConnected_of_isCycle hc hlen
  exact ⟨S, hvS, hcard, hD.induce (S : Set V), hS_strong⟩

/-- **Moon's subtournament theorem (1966)**: in a strongly connected finite tournament `D`, for
every `3 ≤ k ≤ Fintype.card V`, there exists `S : Finset V` with `S.card = k` such that
`D.induce (S : Set V)` is a strongly connected tournament. -/
theorem IsTournament.exists_finset_induce_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hstrong : D.IsStronglyConnected) {k : ℕ}
    (hk₃ : 3 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧
      (D.induce (S : Set V)).IsTournament ∧ (D.induce (S : Set V)).IsStronglyConnected := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, -, hcard, hT, hS⟩ := hD.exists_finset_induce_isStronglyConnected_mem hstrong v hk₃ hkV
  exact ⟨S, hcard, hT, hS⟩

/-- In a strongly connected finite semicomplete digraph `D`, for every `v : V` and every
`3 ≤ k ≤ Fintype.card V`, there exists `S : Finset V` containing `v` with `S.card = k` whose
induced subdigraph is a strongly connected semicomplete digraph. -/
theorem IsSemicomplete.exists_finset_induce_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsSemicomplete) (hstrong : D.IsStronglyConnected) (v : V) {k : ℕ}
    (hk₃ : 3 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ S : Finset V, v ∈ S ∧ S.card = k ∧
      (D.induce (S : Set V)).IsSemicomplete ∧ (D.induce (S : Set V)).IsStronglyConnected := by
  obtain ⟨c, hc, hlen⟩ := hD.exists_isCycle_of_isStronglyConnected (hk₃.trans hkV) hstrong v hk₃ hkV
  obtain ⟨S, hvS, hcard, hS_strong⟩ := finset_induce_isStronglyConnected_of_isCycle hc hlen
  exact ⟨S, hvS, hcard, hD.induce (S : Set V), hS_strong⟩

/-- **Strongly connected `k`-tournament containment in semicomplete digraphs**: every strongly
connected finite semicomplete digraph `D` contains a copy of some strongly connected tournament `H`
on `Fin k` for every `3 ≤ k ≤ Fintype.card V`. -/
theorem IsSemicomplete.exists_tournament_containsCopy_isStronglyConnected [Fintype V]
    {D : Digraph V} (hD : D.IsSemicomplete) (hstrong : D.IsStronglyConnected) {k : ℕ}
    (hk₃ : 3 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ H : Digraph (Fin k), H.IsTournament ∧ H.IsStronglyConnected ∧ H.ContainsCopy D := by
  classical
  obtain ⟨T, hTD, hT, hTstrong⟩ :=
    hD.exists_spanning_isTournament_isStronglyConnected (hk₃.trans hkV) hstrong
  obtain ⟨S, hcard, hTS_tour, hTS_strong⟩ :=
    hT.exists_finset_induce_isStronglyConnected hTstrong hk₃ hkV
  let e : (S : Set V) ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hcard)
  let H : Digraph (Fin k) := (T.induce (S : Set V)).mapEquiv e
  exact ⟨H, ((T.induce (S : Set V)).isoMapEquiv e).isTournament_iff.mp hTS_tour,
    isStronglyConnected_mapEquiv_iff.mpr hTS_strong,
    ⟨((Copy.ofLE hTD).comp (Copy.induce T (S : Set V))).comp
      (Copy.ofIso ((T.induce (S : Set V)).isoMapEquiv e).symm)⟩⟩

end MoonSubtournament

/-! ### 5. Concrete Finite Separation and Boundary Witnesses -/

section Witnesses

/-- Sharpness of `3 ≤ Fintype.card V` on `Fin 2`: `(⊤ : SimpleGraph (Fin 2)).toDigraph` is
semicomplete and strongly connected, yet no tournament on `Fin 2` is strongly connected. -/
theorem exists_fin_two_semicomplete_isStronglyConnected_no_tournament :
    (∃ D : Digraph (Fin 2), D.IsSemicomplete ∧ D.IsStronglyConnected) ∧
      ¬ ∃ T : Digraph (Fin 2), T.IsTournament ∧ T.IsStronglyConnected := by
  refine ⟨⟨(⊤ : SimpleGraph (Fin 2)).toDigraph, isSemicomplete_toDigraph_top, fun u v ↦
    if huv : u = v then huv ▸ .refl else .single huv⟩, ?_⟩
  rintro ⟨T, hT, hstrong⟩
  have hpath : ∀ {a b : Fin 2}, ReflTransGen T.Adj a b → a ≠ b → T.Adj a b := by
    intro a b hab; induction hab with
    | refl => exact fun hne ↦ (hne rfl).elim
    | @tail x y _ hxy _ =>
      intro hne; have hxy_ne := hT.isLoopless.ne_of_adj hxy
      by_cases hax : a = x
      · exact hax ▸ hxy
      · exfalso; fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all
  exact hT.isOriented.not_adj_symm (hpath (hstrong 0 1) Fin.zero_ne_one)
    (hpath (hstrong 1 0) Fin.zero_ne_one.symm)

/-- Positive benchmark on `Fin 3`: `(⊤ : SimpleGraph (Fin 3)).toDigraph` is semicomplete and
strongly connected, yet is not a tournament. -/
theorem exists_fin_three_semicomplete_isStronglyConnected_not_isTournament :
    (⊤ : SimpleGraph (Fin 3)).toDigraph.IsSemicomplete ∧
      (⊤ : SimpleGraph (Fin 3)).toDigraph.IsStronglyConnected ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).toDigraph.IsTournament :=
  ⟨isSemicomplete_toDigraph_top, fun u v ↦ if huv : u = v then huv ▸ .refl else .single huv,
    fun hT ↦ hT.isOriented.not_adj_symm (u := 0) (v := 1) Fin.zero_ne_one Fin.zero_ne_one.symm⟩

/-- The mixed semicomplete digraph on `Fin 3` obtained by adjoining the reverse arc `(1, 0)` to the
cyclic `3`-tournament `0 → 1 → 2 → 0`. -/
def mixedSemicompleteFinThree : Digraph (Fin 3) := cycTournamentFinThree.insertArc 1 0

/-- Definitional unfolding of `Digraph.mixedSemicompleteFinThree`. -/
lemma mixedSemicompleteFinThree_def :
    mixedSemicompleteFinThree = cycTournamentFinThree.insertArc 1 0 := rfl

/-- Adjacency characterization for `Digraph.mixedSemicompleteFinThree`. -/
@[simp, grind =] theorem mixedSemicompleteFinThree_adj (u v : Fin 3) :
    mixedSemicompleteFinThree.Adj u v ↔
      cycTournamentFinThree.Adj u v ∨ (u = 1 ∧ v = 0) := .rfl

/-- Separation witness on `Fin 3`: `mixedSemicompleteFinThree` is semicomplete and strongly
connected, yet is neither a tournament nor symmetric. -/
theorem exists_fin_three_semicomplete_mixed_isStronglyConnected :
    mixedSemicompleteFinThree.IsSemicomplete ∧
      mixedSemicompleteFinThree.IsStronglyConnected ∧
      ¬ mixedSemicompleteFinThree.IsTournament ∧
      ¬ mixedSemicompleteFinThree.IsSymmetric := by
  have hle := cycTournamentFinThree.le_insertArc 1 0
  have hloop : mixedSemicompleteFinThree.IsLoopless := fun v hvv ↦
    hvv.elim (isTournament_cycTournamentFinThree.isLoopless.not_adj_self v)
      fun ⟨hv1, hv0⟩ ↦ absurd (hv1.symm.trans hv0) (by decide)
  refine ⟨isTournament_cycTournamentFinThree.isSemicomplete.mono hle hloop,
    (isStronglyConnected_iff_quiver.mpr isStronglyConnected_cycTournamentFinThree).mono hle,
    fun hT ↦ hT.isOriented.not_adj_symm (u := 0) (v := 1) (.inl (by decide)) (.inr ⟨rfl, rfl⟩),
    fun hsymm ↦ ?_⟩
  rcases hsymm (u := 1) (v := 2) (.inl (by decide)) with hcyc | ⟨h2, _⟩
  · revert hcyc; decide
  · exact absurd h2 (by decide)

/-- Non-strongly-connected benchmark on `Fin 4`: the transitive tournament `ofLinearOrder` on
`Fin 4` is semicomplete (and a tournament) yet is not strongly connected. -/
theorem exists_fin_four_semicomplete_not_isStronglyConnected :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).IsSemicomplete ∧
      ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).IsStronglyConnected := by
  refine ⟨(isTournament_ofLinearOrder _).isSemicomplete, fun hstrong ↦ ?_⟩
  have hmono : ∀ {a b : Fin 4},
      ReflTransGen (ofLinearOrder (inferInstance : LinearOrder (Fin 4))).Adj a b → a ≤ b := by
    intro a b hab
    induction hab with | refl => exact le_rfl | tail _ hxy ih => exact ih.trans hxy.le
  exact absurd (hmono (hstrong 3 0)) (by decide)

end Witnesses

end Digraph
