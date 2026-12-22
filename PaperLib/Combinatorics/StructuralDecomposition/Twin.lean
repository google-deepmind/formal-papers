module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Graph Twins and Hereditary Twin Characterization of Cographs

This module develops true twins, false twins, and twin pairs in simple graphs `SimpleGraph V` over
arbitrary vertex types `V : Type*`, establishes their neighborhood, module, complement-duality,
induced-subgraph, disjoint-sum, and complete-join API, proves non-primality of graphs of order at
least `3` possessing twins, and establishes the hereditary twin characterization of finite cographs
together with vertex-cloning invariance on arbitrary vertex types.

1. **False twins, true twins, and twin pairs (`def:sd_twin`)**:
   - `SimpleGraph.IsFalseTwin`: distinct nonadjacent vertices `u ≠ v` sharing identical adjacencies
     outside `{u, v}`.
   - `SimpleGraph.IsTrueTwin`: adjacent vertices `u` and `v` sharing identical adjacencies outside
     `{u, v}`.
   - `SimpleGraph.AreTwins`: distinct vertices `u ≠ v` (`IsFalseTwin` or `IsTrueTwin`) sharing
     identical adjacencies outside `{u, v}`.
   - `SimpleGraph.HasTwinPair`: existence of at least one pair of twins in `G`.
2. **Neighborhoods, modules, complement duality, and structural closure
   (`prop:sd_twin_duality_modules`)**:
   - Open and closed neighborhood characterizations (`SimpleGraph.isFalseTwin_iff_neighborSet_eq`,
     `SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq`, and finite `neighborFinset` counterparts).
   - Equivalence with `2`-vertex modules (`SimpleGraph.areTwins_iff_ne_and_isModule`) and
     non-primality of graphs on `3 ≤ Nat.card V` with twins
     (`SimpleGraph.HasTwinPair.not_isPrimeGraph_of_three_le`).
   - Exact complement duality swapping false and true twins (`SimpleGraph.isFalseTwin_compl`,
     `SimpleGraph.isTrueTwin_compl`, `SimpleGraph.areTwins_compl`, `SimpleGraph.hasTwinPair_compl`),
     base cases on `⊥` and `⊤`, isomorphism invariance, induced inheritance, module lifting
     (`SimpleGraph.IsModule.hasTwinPair_of_induce`), and preservation under disjoint sums `⊕g` and
     complete joins `join`.
3. **Hereditary twin characterization of cographs and vertex cloning (`thm:sd_twin_cograph`)**:
   - Twin-deletion invariance of `P₄`-freeness on arbitrary vertex types
     (`SimpleGraph.AreTwins.isCograph_iff_induce_compl_singleton`).
   - Every finite nontrivial cograph has a twin pair (`SimpleGraph.IsCograph.hasTwinPair`), and a
     finite simple graph is a cograph if and only if every nontrivial induced subgraph `G.induce S`
     has a pair of twins (`SimpleGraph.isCograph_iff_forall_induce_hasTwinPair`).
4. **Concrete `[Nontrivial]` separation witnesses (`rem:sd_twin_witnesses`)**:
   - Positive false-twin witness on `cycleGraph 4` (`SimpleGraph.hasTwinPair_cycleGraph_four`),
     positive true-twin witness on `cycleGraph 3`
     (`SimpleGraph.isTrueTwin_cycleGraph_three_zero_one`), and negative twin-free witnesses on
     `pathGraph 4` (`SimpleGraph.not_hasTwinPair_pathGraph_four`) and `cycleGraph 5`
     (`SimpleGraph.not_hasTwinPair_cycleGraph_five`).

## Main declarations

* `SimpleGraph.IsFalseTwin`, `SimpleGraph.IsTrueTwin`, `SimpleGraph.AreTwins`,
  `SimpleGraph.HasTwinPair`
* `SimpleGraph.isFalseTwin_iff_neighborSet_eq`,
  `SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq`,
  `SimpleGraph.areTwins_iff_ne_and_isModule`,
  `SimpleGraph.HasTwinPair.not_isPrimeGraph_of_three_le`
* `SimpleGraph.isFalseTwin_compl`, `SimpleGraph.isTrueTwin_compl`,
  `SimpleGraph.areTwins_compl`, `SimpleGraph.hasTwinPair_compl`,
  `SimpleGraph.IsModule.hasTwinPair_of_induce`
* `SimpleGraph.AreTwins.isCograph_iff_induce_compl_singleton`,
  `SimpleGraph.IsCograph.hasTwinPair`, `SimpleGraph.isCograph_iff_forall_induce_hasTwinPair`
* `SimpleGraph.hasTwinPair_cycleGraph_four`, `SimpleGraph.isTrueTwin_cycleGraph_three_zero_one`,
  `SimpleGraph.not_hasTwinPair_pathGraph_four`, `SimpleGraph.not_hasTwinPair_cycleGraph_five`

## References

* Mahesh Ramani, *Cographs and Minimum Diamond-Generating Edge Sets in Boolean Lattices*,
  arXiv:2607.19048 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

namespace SimpleGraph

/-! ### Definitions and basic twin API -/

section Definitions

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Two vertices `u, v : V` of a simple graph `G` are *false twins* if they are distinct,
nonadjacent, and have the same adjacencies to all vertices `w ∉ {u, v}`. -/
def IsFalseTwin (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Definitional expansion of `SimpleGraph.IsFalseTwin`. -/
lemma isFalseTwin_def (G : SimpleGraph V) (u v : V) :
    G.IsFalseTwin u v =
      (u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := rfl

-- `@[simp]` omitted so `@[simp]` lemmas on `ᶜ`, `⊥`, `⊤` remain in `simpNF`.
/-- Equivalence unfolding `SimpleGraph.IsFalseTwin`. -/
@[grind =]
theorem isFalseTwin_iff :
    G.IsFalseTwin u v ↔ u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) :=
  Iff.rfl

/-- Decidability of `SimpleGraph.IsFalseTwin` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableIsFalseTwin [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Decidable (G.IsFalseTwin u v) :=
  decidable_of_iff' _ isFalseTwin_iff

/-- Two vertices `u, v : V` of a simple graph `G` are *true twins* if they are adjacent (hence
distinct) and have the same adjacencies to all vertices `w ∉ {u, v}`. -/
def IsTrueTwin (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Definitional expansion of `SimpleGraph.IsTrueTwin`. -/
lemma isTrueTwin_def (G : SimpleGraph V) (u v : V) :
    G.IsTrueTwin u v = (G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := rfl

/-- Equivalence unfolding `SimpleGraph.IsTrueTwin`. -/
@[grind =]
theorem isTrueTwin_iff :
    G.IsTrueTwin u v ↔ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) :=
  Iff.rfl

/-- Decidability of `SimpleGraph.IsTrueTwin` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableIsTrueTwin [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Decidable (G.IsTrueTwin u v) :=
  decidable_of_iff' _ isTrueTwin_iff

/-- Two vertices `u, v : V` of a simple graph `G` are *twins* if they are distinct and have the
same adjacencies to all vertices `w ∉ {u, v}` (covering both false twins and true twins). -/
def AreTwins (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Definitional expansion of `SimpleGraph.AreTwins`. -/
lemma areTwins_def (G : SimpleGraph V) (u v : V) :
    G.AreTwins u v = (u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := rfl

/-- Equivalence unfolding `SimpleGraph.AreTwins`. -/
@[grind =]
theorem areTwins_iff :
    G.AreTwins u v ↔ u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) :=
  Iff.rfl

/-- Decidability of `SimpleGraph.AreTwins` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableAreTwins [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Decidable (G.AreTwins u v) :=
  decidable_of_iff' _ areTwins_iff

/-- A simple graph `G : SimpleGraph V` *has a twin pair* (`G.HasTwinPair`) if there exist two
distinct vertices `u, v : V` that are twins in `G`. -/
def HasTwinPair (G : SimpleGraph V) : Prop :=
  ∃ u v : V, G.AreTwins u v

/-- Definitional expansion of `SimpleGraph.HasTwinPair`. -/
lemma hasTwinPair_def (G : SimpleGraph V) : G.HasTwinPair = ∃ u v : V, G.AreTwins u v := rfl

/-- Equivalence unfolding `SimpleGraph.HasTwinPair`. -/
@[grind =]
theorem hasTwinPair_iff : G.HasTwinPair ↔ ∃ u v : V, G.AreTwins u v := Iff.rfl

/-- Decidability of `SimpleGraph.HasTwinPair` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableHasTwinPair [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable G.HasTwinPair :=
  decidable_of_iff' _ hasTwinPair_iff

/-- False twins are distinct vertices. -/
theorem IsFalseTwin.ne (h : G.IsFalseTwin u v) : u ≠ v := h.1

/-- False twins are nonadjacent in `G`. -/
theorem IsFalseTwin.not_adj (h : G.IsFalseTwin u v) : ¬ G.Adj u v := h.2.1

/-- False twins share the same adjacency to every external vertex `w ∉ {u, v}`. -/
theorem IsFalseTwin.adj_iff (h : G.IsFalseTwin u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    G.Adj u w ↔ G.Adj v w :=
  h.2.2 w hwu hwv

/-- Symmetry of `SimpleGraph.IsFalseTwin`. -/
theorem IsFalseTwin.symm (h : G.IsFalseTwin u v) : G.IsFalseTwin v u :=
  ⟨h.ne.symm, fun hadj ↦ h.not_adj hadj.symm, fun _ hwv hwu ↦ (h.adj_iff hwu hwv).symm⟩

/-- Commutativity of `SimpleGraph.IsFalseTwin`. -/
theorem isFalseTwin_comm : G.IsFalseTwin u v ↔ G.IsFalseTwin v u := ⟨.symm, .symm⟩

@[simp]
theorem not_isFalseTwin_self : ¬ G.IsFalseTwin u u := fun h ↦ h.ne rfl

/-- Every false-twin pair is a twin pair (`SimpleGraph.AreTwins`). -/
theorem IsFalseTwin.areTwins (h : G.IsFalseTwin u v) : G.AreTwins u v := ⟨h.1, h.2.2⟩

/-- True twins are adjacent in `G`. -/
theorem IsTrueTwin.adj (h : G.IsTrueTwin u v) : G.Adj u v := h.1

/-- True twins are distinct vertices. -/
theorem IsTrueTwin.ne (h : G.IsTrueTwin u v) : u ≠ v := h.1.ne

/-- True twins share the same adjacency to every external vertex `w ∉ {u, v}`. -/
theorem IsTrueTwin.adj_iff (h : G.IsTrueTwin u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    G.Adj u w ↔ G.Adj v w :=
  h.2 w hwu hwv

/-- Symmetry of `SimpleGraph.IsTrueTwin`. -/
theorem IsTrueTwin.symm (h : G.IsTrueTwin u v) : G.IsTrueTwin v u :=
  ⟨h.adj.symm, fun _ hwv hwu ↦ (h.adj_iff hwu hwv).symm⟩

/-- Commutativity of `SimpleGraph.IsTrueTwin`. -/
theorem isTrueTwin_comm : G.IsTrueTwin u v ↔ G.IsTrueTwin v u := ⟨.symm, .symm⟩

@[simp]
theorem not_isTrueTwin_self : ¬ G.IsTrueTwin u u := fun h ↦ h.ne rfl

/-- Every true-twin pair is a twin pair (`SimpleGraph.AreTwins`). -/
theorem IsTrueTwin.areTwins (h : G.IsTrueTwin u v) : G.AreTwins u v := ⟨h.ne, h.2⟩

/-- Twins are distinct vertices. -/
theorem AreTwins.ne (h : G.AreTwins u v) : u ≠ v := h.1

/-- Twins share the same adjacency to every external vertex `w ∉ {u, v}`. -/
theorem AreTwins.adj_iff (h : G.AreTwins u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    G.Adj u w ↔ G.Adj v w :=
  h.2 w hwu hwv

/-- Symmetry of `SimpleGraph.AreTwins`. -/
theorem AreTwins.symm (h : G.AreTwins u v) : G.AreTwins v u :=
  ⟨h.ne.symm, fun _ hwv hwu ↦ (h.adj_iff hwu hwv).symm⟩

/-- Commutativity of `SimpleGraph.AreTwins`. -/
theorem areTwins_comm : G.AreTwins u v ↔ G.AreTwins v u := ⟨.symm, .symm⟩

@[simp]
theorem not_areTwins_self : ¬ G.AreTwins u u := fun h ↦ h.ne rfl

/-- No two vertices are simultaneously false twins and true twins in `G`. -/
theorem not_isFalseTwin_and_isTrueTwin : ¬ (G.IsFalseTwin u v ∧ G.IsTrueTwin u v) :=
  fun ⟨hf, ht⟩ ↦ hf.not_adj ht.adj

/-- Two vertices are twins in `G` if and only if they are false twins or true twins. -/
theorem areTwins_iff_isFalseTwin_or_isTrueTwin :
    G.AreTwins u v ↔ G.IsFalseTwin u v ∨ G.IsTrueTwin u v :=
  ⟨fun h ↦ by
    by_cases hadj : G.Adj u v
    · exact Or.inr ⟨hadj, h.2⟩
    · exact Or.inl ⟨h.ne, hadj, h.2⟩,
   fun h ↦ h.elim IsFalseTwin.areTwins IsTrueTwin.areTwins⟩

/-- Every twin pair is either a false-twin pair or a true-twin pair. -/
theorem AreTwins.isFalseTwin_or_isTrueTwin (h : G.AreTwins u v) :
    G.IsFalseTwin u v ∨ G.IsTrueTwin u v :=
  areTwins_iff_isFalseTwin_or_isTrueTwin.mp h

/-- Any twin pair witnesses `G.HasTwinPair`. -/
theorem HasTwinPair.of_areTwins (h : G.AreTwins u v) : G.HasTwinPair := ⟨u, v, h⟩

/-- Any false-twin pair witnesses `G.HasTwinPair`. -/
theorem HasTwinPair.of_isFalseTwin (h : G.IsFalseTwin u v) : G.HasTwinPair := ⟨u, v, h.areTwins⟩

/-- Any true-twin pair witnesses `G.HasTwinPair`. -/
theorem HasTwinPair.of_isTrueTwin (h : G.IsTrueTwin u v) : G.HasTwinPair := ⟨u, v, h.areTwins⟩

/-- A graph has a twin pair if and only if it contains a false-twin pair or a true-twin pair. -/
theorem hasTwinPair_iff_exists_isFalseTwin_or_isTrueTwin :
    G.HasTwinPair ↔ (∃ u v : V, G.IsFalseTwin u v) ∨ (∃ u v : V, G.IsTrueTwin u v) := by
  simp only [hasTwinPair_iff, areTwins_iff_isFalseTwin_or_isTrueTwin]
  exact ⟨fun ⟨u, v, h⟩ ↦ h.elim (fun hf ↦ Or.inl ⟨u, v, hf⟩) (fun ht ↦ Or.inr ⟨u, v, ht⟩),
    fun h ↦ h.elim (fun ⟨u, v, hf⟩ ↦ ⟨u, v, Or.inl hf⟩) (fun ⟨u, v, ht⟩ ↦ ⟨u, v, Or.inr ht⟩)⟩

/-- Any graph admitting a twin pair has a nontrivial vertex type. -/
theorem HasTwinPair.nontrivial (h : G.HasTwinPair) : Nontrivial V := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨⟨u, v, huv.ne⟩⟩

end Definitions

/-! ### Neighborhood characterizations, modules, and duality -/

section NeighborhoodsAndModules

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u v : V}

/-- Two vertices `u` and `v` are false twins in `G` if and only if `u ≠ v` and they have the same
open neighborhood `G.neighborSet u = G.neighborSet v`. -/
theorem isFalseTwin_iff_neighborSet_eq :
    G.IsFalseTwin u v ↔ u ≠ v ∧ G.neighborSet u = G.neighborSet v := by
  refine ⟨fun h ↦ ⟨h.ne, Set.ext fun w ↦ ?_⟩, fun ⟨hne, hN⟩ ↦ ⟨hne, fun hadj ↦ ?_, fun w _ _ ↦ ?_⟩⟩
  · by_cases hwu : w = u
    · subst hwu
      exact ⟨fun hadj ↦ (G.irrefl hadj).elim, fun hadj ↦ (h.not_adj hadj.symm).elim⟩
    · by_cases hwv : w = v
      · subst hwv
        exact ⟨fun hadj ↦ (h.not_adj hadj).elim, fun hadj ↦ (G.irrefl hadj).elim⟩
      · simp only [mem_neighborSet]; exact h.adj_iff hwu hwv
  · exact G.irrefl ((Set.ext_iff.mp hN v).mp hadj)
  · simpa only [mem_neighborSet] using Set.ext_iff.mp hN w

/-- Two vertices `u` and `v` are true twins in `G` if and only if `u ≠ v` and they have the same
closed neighborhood `insert u (G.neighborSet u) = insert v (G.neighborSet v)`. -/
theorem isTrueTwin_iff_insert_neighborSet_eq :
    G.IsTrueTwin u v ↔ u ≠ v ∧ insert u (G.neighborSet u) = insert v (G.neighborSet v) := by
  refine ⟨fun h ↦ ⟨h.ne, Set.ext fun w ↦ ?_⟩, fun ⟨hne, hN⟩ ↦ ⟨?_, fun w hwu hwv ↦ ?_⟩⟩
  · by_cases hwu : w = u
    · subst hwu; simp [h.adj.symm]
    · by_cases hwv : w = v
      · subst hwv; simp [h.adj]
      · simp [hwu, hwv, h.adj_iff hwu hwv]
  · have hu : u ∈ insert v (G.neighborSet v) := (Set.ext_iff.mp hN u).mp (Or.inl rfl)
    rcases hu with rfl | hadj
    · exact (hne rfl).elim
    · exact hadj.symm
  · have hw := Set.ext_iff.mp hN w
    simpa [hwu, hwv] using hw

/-- Finite `neighborFinset` characterization of `SimpleGraph.IsFalseTwin`. -/
theorem isFalseTwin_iff_neighborFinset_eq [Fintype V] [DecidableRel G.Adj] :
    G.IsFalseTwin u v ↔ u ≠ v ∧ G.neighborFinset u = G.neighborFinset v := by
  rw [isFalseTwin_iff_neighborSet_eq, and_congr_right_iff]
  intro _
  simp [Set.ext_iff, Finset.ext_iff]

/-- Finite `neighborFinset` characterization of `SimpleGraph.IsTrueTwin`. -/
theorem isTrueTwin_iff_insert_neighborFinset_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.IsTrueTwin u v ↔ u ≠ v ∧ insert u (G.neighborFinset u) = insert v (G.neighborFinset v) := by
  rw [isTrueTwin_iff_insert_neighborSet_eq, and_congr_right_iff]
  intro _
  simp [Set.ext_iff, Finset.ext_iff]

/-- Two vertices `u` and `v` are twins in `G` if and only if `u ≠ v` and `{u, v}` is a module
of `G`. -/
theorem areTwins_iff_ne_and_isModule : G.AreTwins u v ↔ u ≠ v ∧ G.IsModule {u, v} := by
  refine ⟨fun h ↦ ⟨h.ne, fun x hx a b ha hb ↦ ?_⟩, fun ⟨hne, hM⟩ ↦ ⟨hne, fun w hwu hwv ↦ ?_⟩⟩
  · have hxu : x ≠ u := fun heq ↦ hx (heq ▸ Or.inl rfl)
    have hxv : x ≠ v := fun heq ↦ hx (heq ▸ Or.inr rfl)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · rw [ha, hb]; exact (G.adj_comm x u).trans ((h.adj_iff hxu hxv).trans (G.adj_comm v x))
    · rw [ha, hb]; exact (G.adj_comm x v).trans ((h.adj_iff hxu hxv).symm.trans (G.adj_comm u x))
    · rw [ha, hb]
  · have hw : w ∉ ({u, v} : Set V) := fun hm ↦ hm.elim hwu hwv
    exact (G.adj_comm u w).trans ((hM.adj_iff hw (Or.inl rfl) (Or.inr rfl)).trans (G.adj_comm w v))

/-- Any pair of twins forms a `2`-element module in `G`. -/
theorem AreTwins.isModule (h : G.AreTwins u v) : G.IsModule {u, v} :=
  (areTwins_iff_ne_and_isModule.mp h).2

/-- Any false-twin pair forms a `2`-element module in `G`. -/
theorem IsFalseTwin.isModule (h : G.IsFalseTwin u v) : G.IsModule {u, v} :=
  h.areTwins.isModule

/-- Any true-twin pair forms a `2`-element module in `G`. -/
theorem IsTrueTwin.isModule (h : G.IsTrueTwin u v) : G.IsModule {u, v} :=
  h.areTwins.isModule

/-- A graph on a vertex type satisfying `3 ≤ Nat.card V` (equivalently, finite with at least `3`
vertices) admitting a twin pair cannot be prime with respect to modular decomposition. -/
theorem HasTwinPair.not_isPrimeGraph_of_three_le {G : SimpleGraph V}
    (hG : G.HasTwinPair) (hcard : 3 ≤ Nat.card V) : ¬ G.IsPrimeGraph := by
  obtain ⟨u, v, huv⟩ := hG
  refine not_isPrimeGraph_iff.mpr ⟨{u, v}, huv.isModule, fun huniv ↦ ?_,
    ⟨u, Or.inl rfl, v, Or.inr rfl, huv.ne⟩⟩
  have hle : ({u, v} : Set V).ncard ≤ 2 := by
    rw [Set.ncard_pair huv.ne]
  have huniv_card : (Set.univ : Set V).ncard = Nat.card V := Set.ncard_univ V
  rw [huniv, huniv_card] at hle
  omega

/-- Complementing `G` turns true twins into false twins. -/
@[simp]
theorem isFalseTwin_compl : Gᶜ.IsFalseTwin u v ↔ G.IsTrueTwin u v := by
  refine ⟨fun h ↦ ⟨?_, fun w hwu hwv ↦ ?_⟩, fun h ↦ ⟨h.ne, fun hcomp ↦ hcomp.2 h.adj, ?_⟩⟩
  · by_contra hnadj
    exact h.not_adj ⟨h.ne, hnadj⟩
  · have hxu : u ≠ w := hwu.symm
    have hxv : v ≠ w := hwv.symm
    have heq := h.adj_iff hwu hwv
    rw [compl_adj, compl_adj, and_iff_right hxu, and_iff_right hxv, not_iff_not] at heq
    exact heq
  · intro w hwu hwv
    rw [compl_adj, compl_adj, and_iff_right hwu.symm, and_iff_right hwv.symm, not_iff_not]
    exact h.adj_iff hwu hwv

/-- Complementing `G` turns false twins into true twins. -/
@[simp]
theorem isTrueTwin_compl : Gᶜ.IsTrueTwin u v ↔ G.IsFalseTwin u v := by
  rw [← isFalseTwin_compl, compl_compl]

/-- Twins are invariant under graph complementation. -/
@[simp]
theorem areTwins_compl : Gᶜ.AreTwins u v ↔ G.AreTwins u v := by
  simp only [areTwins_iff_isFalseTwin_or_isTrueTwin, isFalseTwin_compl, isTrueTwin_compl, or_comm]

/-- Possession of a twin pair is invariant under graph complementation. -/
@[simp]
theorem hasTwinPair_compl : Gᶜ.HasTwinPair ↔ G.HasTwinPair := by
  simp only [hasTwinPair_iff, areTwins_compl]

@[simp]
theorem isFalseTwin_bot_iff : (⊥ : SimpleGraph V).IsFalseTwin u v ↔ u ≠ v := by
  simp [isFalseTwin_iff]

@[simp]
theorem not_isTrueTwin_bot : ¬ (⊥ : SimpleGraph V).IsTrueTwin u v := by
  simp [isTrueTwin_iff]

@[simp]
theorem areTwins_bot_iff : (⊥ : SimpleGraph V).AreTwins u v ↔ u ≠ v := by
  simp [areTwins_iff]

@[simp]
theorem hasTwinPair_bot_iff : (⊥ : SimpleGraph V).HasTwinPair ↔ Nontrivial V := by
  simp [hasTwinPair_iff, nontrivial_iff]

@[simp]
theorem isTrueTwin_top_iff : (⊤ : SimpleGraph V).IsTrueTwin u v ↔ u ≠ v := by
  rw [← isFalseTwin_compl, compl_top, isFalseTwin_bot_iff]

@[simp]
theorem not_isFalseTwin_top : ¬ (⊤ : SimpleGraph V).IsFalseTwin u v := by
  rw [← isTrueTwin_compl, compl_top]; exact not_isTrueTwin_bot

@[simp]
theorem areTwins_top_iff : (⊤ : SimpleGraph V).AreTwins u v ↔ u ≠ v := by
  rw [← areTwins_compl, compl_top, areTwins_bot_iff]

@[simp]
theorem hasTwinPair_top_iff : (⊤ : SimpleGraph V).HasTwinPair ↔ Nontrivial V := by
  rw [← hasTwinPair_compl, compl_top, hasTwinPair_bot_iff]

/-- Graph isomorphisms preserve and reflect false twins. -/
theorem Iso.isFalseTwin_iff (e : G ≃g H) :
    H.IsFalseTwin (e u) (e v) ↔ G.IsFalseTwin u v := by
  refine ⟨fun h ↦ ⟨e.injective.ne_iff.mp h.ne, fun hadj ↦ h.not_adj (e.map_adj_iff.mpr hadj),
    fun w hwu hwv ↦ ?_⟩, fun h ↦ ⟨e.injective.ne h.ne, fun hadj ↦ h.not_adj (e.map_adj_iff.mp hadj),
    fun y hyu hyv ↦ ?_⟩⟩
  · simpa only [e.map_adj_iff] using
      h.adj_iff (e.injective.ne hwu) (e.injective.ne hwv)
  · obtain ⟨w, rfl⟩ := e.surjective y
    simpa only [e.map_adj_iff] using
      h.adj_iff (e.injective.ne_iff.mp hyu) (e.injective.ne_iff.mp hyv)

/-- Graph isomorphisms preserve and reflect true twins. -/
theorem Iso.isTrueTwin_iff (e : G ≃g H) :
    H.IsTrueTwin (e u) (e v) ↔ G.IsTrueTwin u v := by
  simpa only [← isFalseTwin_compl, Iso.compl_apply] using e.compl.isFalseTwin_iff (u := u) (v := v)

/-- Graph isomorphisms preserve and reflect twin pairs on vertices. -/
theorem Iso.areTwins_iff (e : G ≃g H) :
    H.AreTwins (e u) (e v) ↔ G.AreTwins u v := by
  simp only [areTwins_iff_isFalseTwin_or_isTrueTwin, e.isFalseTwin_iff, e.isTrueTwin_iff]

/-- Graph isomorphisms preserve and reflect `HasTwinPair`. -/
theorem Iso.hasTwinPair_iff (e : G ≃g H) : H.HasTwinPair ↔ G.HasTwinPair := by
  refine ⟨fun ⟨u', v', h⟩ ↦ ?_, fun ⟨a, b, h⟩ ↦ ⟨e a, e b, e.areTwins_iff.mpr h⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective u'
  obtain ⟨b, rfl⟩ := e.surjective v'
  exact ⟨a, b, e.areTwins_iff.mp h⟩

/-- No graph on a subsingleton vertex type admits a twin pair. -/
theorem not_hasTwinPair_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : ¬ G.HasTwinPair :=
  fun h ↦ not_nontrivial V h.nontrivial

/-- Any two distinct vertices of a `2`-element graph form a twin pair. -/
theorem areTwins_of_card_eq_two [Finite V] (G : SimpleGraph V) (hV : Nat.card V = 2)
    {u v : V} (huv : u ≠ v) : G.AreTwins u v := by
  refine ⟨huv, fun w hwu hwv ↦ ?_⟩
  exfalso
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hV
  have hle : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
  have h3 : ({u, v, w} : Finset V).card = 3 := by
    have hwu' : w ≠ u := hwu
    have hwv' : w ≠ v := hwv
    rw [Finset.card_insert_of_notMem (by simp [huv, hwu'.symm]),
      Finset.card_insert_of_notMem (by simp [hwv'.symm]), Finset.card_singleton]
  omega

/-- Every `2`-vertex simple graph has a twin pair. -/
theorem hasTwinPair_of_card_eq_two [Finite V] (G : SimpleGraph V) (hV : Nat.card V = 2) :
    G.HasTwinPair := by
  let _ : Fintype V := Fintype.ofFinite V
  have : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card, hV]; omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨u, v, G.areTwins_of_card_eq_two hV huv⟩

/-- False twins belonging to `S` remain false twins in the induced subgraph `G.induce S`. -/
theorem IsFalseTwin.induce {S : Set V} (hu : u ∈ S) (hv : v ∈ S) (h : G.IsFalseTwin u v) :
    (G.induce S).IsFalseTwin ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨Subtype.coe_ne_coe.mp h.ne, h.not_adj,
    fun _ hwu hwv ↦ h.adj_iff (Subtype.coe_ne_coe.mpr hwu) (Subtype.coe_ne_coe.mpr hwv)⟩

/-- True twins belonging to `S` remain true twins in the induced subgraph `G.induce S`. -/
theorem IsTrueTwin.induce {S : Set V} (hu : u ∈ S) (hv : v ∈ S) (h : G.IsTrueTwin u v) :
    (G.induce S).IsTrueTwin ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨h.adj, fun _ hwu hwv ↦ h.adj_iff (Subtype.coe_ne_coe.mpr hwu) (Subtype.coe_ne_coe.mpr hwv)⟩

/-- Twins belonging to `S` remain twins in the induced subgraph `G.induce S`. -/
theorem AreTwins.induce {S : Set V} (hu : u ∈ S) (hv : v ∈ S) (h : G.AreTwins u v) :
    (G.induce S).AreTwins ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨Subtype.coe_ne_coe.mp h.ne,
    fun _ hwu hwv ↦ h.adj_iff (Subtype.coe_ne_coe.mpr hwu) (Subtype.coe_ne_coe.mpr hwv)⟩

/-- Twins inside a graph module `M` lift back to twins of the ambient graph `G`. -/
theorem IsModule.areTwins_of_induce {M : Set V} (hM : G.IsModule M) {u v : M}
    (h : (G.induce M).AreTwins u v) : G.AreTwins u.val v.val := by
  refine ⟨Subtype.coe_ne_coe.mpr h.ne, fun w hwu hwv ↦ ?_⟩
  by_cases hw : w ∈ M
  · exact h.adj_iff (w := ⟨w, hw⟩) (fun he ↦ hwu (congrArg Subtype.val he))
      (fun he ↦ hwv (congrArg Subtype.val he))
  · exact hM.adj_iff_left hw u.property v.property

/-- False twins inside a graph module `M` lift back to false twins of the ambient graph `G`. -/
theorem IsModule.isFalseTwin_of_induce {M : Set V} (hM : G.IsModule M) {u v : M}
    (h : (G.induce M).IsFalseTwin u v) : G.IsFalseTwin u.val v.val :=
  ⟨Subtype.coe_ne_coe.mpr h.ne, h.not_adj, (hM.areTwins_of_induce h.areTwins).2⟩

/-- True twins inside a graph module `M` lift back to true twins of the ambient graph `G`. -/
theorem IsModule.isTrueTwin_of_induce {M : Set V} (hM : G.IsModule M) {u v : M}
    (h : (G.induce M).IsTrueTwin u v) : G.IsTrueTwin u.val v.val :=
  ⟨h.adj, (hM.areTwins_of_induce h.areTwins).2⟩

/-- If an induced subgraph `G.induce M` on a module `M` of `G` has a twin pair, then `G` has a
twin pair. -/
theorem IsModule.hasTwinPair_of_induce {M : Set V} (hM : G.IsModule M)
    (h : (G.induce M).HasTwinPair) : G.HasTwinPair := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u.val, v.val, hM.areTwins_of_induce huv⟩

/-- Twins in `G` map to twins in the left summand of a disjoint union `G ⊕g H`. -/
theorem AreTwins.sum_inl (h : G.AreTwins u v) :
    (G ⊕g H).AreTwins (Sum.inl u) (Sum.inl v) := by
  refine ⟨Sum.inl_injective.ne h.ne, fun z hzu hzv ↦ ?_⟩
  rcases z with w | w
  · simpa only [sum_adj_inl] using
      h.adj_iff (fun heq ↦ hzu (congrArg Sum.inl heq)) (fun heq ↦ hzv (congrArg Sum.inl heq))
  · simp

/-- Twins in `H` map to twins in the right summand of a disjoint union `G ⊕g H`. -/
theorem AreTwins.sum_inr {w₁ w₂ : W} (h : H.AreTwins w₁ w₂) :
    (G ⊕g H).AreTwins (Sum.inr w₁) (Sum.inr w₂) := by
  refine ⟨Sum.inr_injective.ne h.ne, fun z hzw₁ hzw₂ ↦ ?_⟩
  rcases z with u' | w'
  · simp
  · simpa only [sum_adj_inr] using
      h.adj_iff (fun heq ↦ hzw₁ (congrArg Sum.inr heq)) (fun heq ↦ hzw₂ (congrArg Sum.inr heq))

/-- Twins in `G` map to twins in the left summand of a complete join `G.join H`. -/
theorem AreTwins.join_inl (h : G.AreTwins u v) :
    (G.join H).AreTwins (Sum.inl u) (Sum.inl v) := by
  rw [← areTwins_compl, compl_join_eq_sum_compl]
  exact (areTwins_compl.mpr h).sum_inl

/-- Twins in `H` map to twins in the right summand of a complete join `G.join H`. -/
theorem AreTwins.join_inr {w₁ w₂ : W} (h : H.AreTwins w₁ w₂) :
    (G.join H).AreTwins (Sum.inr w₁) (Sum.inr w₂) := by
  rw [← areTwins_compl, compl_join_eq_sum_compl]
  exact (areTwins_compl.mpr h).sum_inr

end NeighborhoodsAndModules

/-! ### Hereditary twin characterization of cographs and vertex cloning -/

section CographsAndTwins

private lemma clopen_split_hasTwinPair {V : Type*} (H : SimpleGraph V) (A : Set V)
    (hno : ∀ ⦃x y : V⦄, x ∈ A → y ∉ A → ¬ H.Adj x y) :
    (H.IsModule A ∧ H.IsModule Aᶜ) ∧
      (∀ _ : Subsingleton A, ∀ _ : Subsingleton ↥Aᶜ, A.Nonempty → Aᶜ.Nonempty → H.HasTwinPair) := by
  have hMA : H.IsModule A := fun x hx u v hu _ ↦ by
    have hxu : ¬ H.Adj x u := fun hadj ↦ hno hu hx hadj.symm
    have hxv : ¬ H.Adj x v := fun hadj ↦ hno (‹v ∈ A›) hx hadj.symm
    simp [hxu, hxv]
  have hMAc : H.IsModule Aᶜ := fun x hx u v hu hv ↦ by
    have hxA : x ∈ A := by by_contra hnx; exact hx hnx
    have hxu : ¬ H.Adj x u := hno hxA hu
    have hxv : ¬ H.Adj x v := hno hxA hv
    simp [hxu, hxv]
  refine ⟨⟨hMA, hMAc⟩, fun hsubA hsubAc ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a, b, fun hab ↦ hb (hab ▸ ha), ?_⟩⟩
  intro w hwa hwb
  exfalso
  by_cases hwA : w ∈ A
  · exact hwa (congrArg Subtype.val (hsubA.elim ⟨w, hwA⟩ ⟨a, ha⟩))
  · exact hwb (congrArg Subtype.val (hsubAc.elim ⟨w, hwA⟩ ⟨b, hb⟩))

private lemma hasTwinPair_of_isCograph_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W], Fintype.card W = n → [Nontrivial W] →
      ∀ {G : SimpleGraph W}, G.IsCograph → G.HasTwinPair := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ hcard _ G hG
    classical
    have handle_not_preconn {H : SimpleGraph W} (hH : H.IsCograph) (hdisc : ¬ H.Preconnected) :
        H.HasTwinPair := by
      simp only [Preconnected, not_forall] at hdisc
      obtain ⟨u₀, v₀, hnr⟩ := hdisc
      let A : Set W := {w | H.Reachable u₀ w}
      have hAne : A.Nonempty := ⟨u₀, Reachable.rfl⟩
      have hAcne : Aᶜ.Nonempty := ⟨v₀, hnr⟩
      have hno : ∀ ⦃x y : W⦄, x ∈ A → y ∉ A → ¬ H.Adj x y :=
        fun _ _ hx hy hadj ↦ hy (hx.trans hadj.reachable)
      obtain ⟨⟨hMA, hMAc⟩, hboth_sub⟩ := clopen_split_hasTwinPair H A hno
      by_cases hNA : Nontrivial A
      · have hltA : Fintype.card A < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → W)
            Subtype.coe_injective (b := v₀) fun ⟨x, hxv⟩ ↦ hnr (hxv ▸ x.property)
        exact hMA.hasTwinPair_of_induce (@ih _ hltA A _ rfl hNA (H.induce A) (hH.induce A))
      · by_cases hNAc : Nontrivial ↥Aᶜ
        · have hltAc : Fintype.card ↥Aᶜ < n := by
            subst hcard
            exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → W)
              Subtype.coe_injective (b := u₀) fun ⟨x, hxu⟩ ↦ x.property (hxu ▸ Reachable.rfl)
          exact hMAc.hasTwinPair_of_induce
            (@ih _ hltAc (↥Aᶜ) _ rfl hNAc (H.induce Aᶜ) (hH.induce Aᶜ))
        · exact hboth_sub (not_nontrivial_iff_subsingleton.mp hNA)
            (not_nontrivial_iff_subsingleton.mp hNAc) hAne hAcne
    rcases hG.not_preconnected_or_not_preconnected_compl with hdisc | hdiscC
    · exact handle_not_preconn hG hdisc
    · exact hasTwinPair_compl.mp (handle_not_preconn hG.compl hdiscC)

/-- Every finite cograph on at least two vertices (`[Nontrivial V]`) contains a pair of twins. -/
theorem IsCograph.hasTwinPair {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsCograph) : G.HasTwinPair := by
  let _ : Fintype V := Fintype.ofFinite V
  exact hasTwinPair_of_isCograph_aux (Fintype.card V) rfl hG

/-- The `4`-vertex path graph `pathGraph 4` has no pair of twins. -/
theorem not_hasTwinPair_pathGraph_four : ¬ (pathGraph 4).HasTwinPair := by
  decide

/-- Hereditary twin characterization of finite cographs: a finite simple graph `G` is a cograph
if and only if every induced subgraph `G.induce S` with at least two vertices (`S.Nontrivial`)
contains a pair of twins. -/
theorem isCograph_iff_forall_induce_hasTwinPair {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsCograph ↔ ∀ S : Set V, S.Nontrivial → (G.induce S).HasTwinPair := by
  refine ⟨fun hG S hS ↦ ?_, fun h ↦ ⟨fun e ↦ ?_⟩⟩
  · have : Nontrivial S := Set.nontrivial_coe_sort.mpr hS
    exact (hG.induce S).hasTwinPair
  · let S : Set V := Set.range e
    have hS : S.Nontrivial := ⟨e 0, ⟨0, rfl⟩, e 1, ⟨1, rfl⟩, e.injective.ne (by decide)⟩
    have ht : (G.induce S).HasTwinPair := h S hS
    exact not_hasTwinPair_pathGraph_four (e.isoInduceRange.hasTwinPair_iff.mp ht)

/-- Vertex cloning preserves cographs on arbitrary vertex types: if `u, v` are twins in `G` and
`G.induce {v}ᶜ` is a cograph, then `G` is a cograph. -/
theorem isCograph_of_areTwins_induce_compl_singleton {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.AreTwins u v) (hdel : (G.induce ({v}ᶜ : Set V)).IsCograph) : G.IsCograph := by
  refine ⟨fun e ↦ ?_⟩
  by_cases hv : v ∈ Set.range e
  · obtain ⟨kv, hkv⟩ := hv
    by_cases hu : u ∈ Set.range e
    · obtain ⟨ku, hku⟩ := hu
      have ht : (G.induce (Set.range e)).HasTwinPair :=
        ⟨_, _, huv.induce (⟨ku, hku⟩ : u ∈ Set.range e) (⟨kv, hkv⟩ : v ∈ Set.range e)⟩
      exact not_hasTwinPair_pathGraph_four (e.isoInduceRange.hasTwinPair_iff.mp ht)
    · classical
      let f : Fin 4 → ({v}ᶜ : Set V) := fun i ↦
        if hi : i = kv then ⟨u, huv.ne⟩ else ⟨e i, fun h ↦ hi (e.injective (h.trans hkv.symm))⟩
      have hf_val (i : Fin 4) : (f i : V) = if i = kv then u else e i := by
        by_cases hi : i = kv <;> simp [f, hi]
      have hf_inj : Injective f := fun i j hij ↦ by
        have hv_eq : (f i : V) = (f j : V) := congrArg Subtype.val hij
        rw [hf_val i, hf_val j] at hv_eq
        by_cases hi : i = kv <;> by_cases hj : j = kv
        · exact hi.trans hj.symm
        · simp only [hi, ↓reduceIte, hj] at hv_eq; exact (hu ⟨j, hv_eq.symm⟩).elim
        · simp only [hi, ↓reduceIte, hj] at hv_eq; exact (hu ⟨i, hv_eq⟩).elim
        · simp only [hi, ↓reduceIte, hj] at hv_eq; exact e.injective hv_eq
      have hf_adj {i j : Fin 4} :
          (G.induce ({v}ᶜ : Set V)).Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
        change G.Adj (f i : V) (f j : V) ↔ (pathGraph 4).Adj i j
        rw [hf_val i, hf_val j]
        by_cases hi : i = kv <;> by_cases hj : j = kv
        · subst hi hj; simp
        · simp only [hi, ↓reduceIte, hj]
          have hne_u : e j ≠ u := fun h ↦ hu ⟨j, h⟩
          have hne_v : e j ≠ v := fun h ↦ hj (e.injective (h.trans hkv.symm))
          rw [huv.adj_iff hne_u hne_v, ← hkv, e.map_adj_iff]
        · simp only [hi, ↓reduceIte, hj]
          have hne_u : e i ≠ u := fun h ↦ hu ⟨i, h⟩
          have hne_v : e i ≠ v := fun h ↦ hi (e.injective (h.trans hkv.symm))
          rw [G.adj_comm, huv.adj_iff hne_u hne_v, G.adj_comm, ← hkv, e.map_adj_iff]
        · simp only [hi, ↓reduceIte, hj, e.map_adj_iff]
      exact hdel.false ⟨⟨f, hf_inj⟩, hf_adj⟩
  · refine hdel.false ⟨⟨fun i ↦ ⟨e i, fun h ↦ hv ⟨i, h⟩⟩,
      fun i j hij ↦ e.injective (congrArg Subtype.val hij)⟩, fun {i j} ↦ e.map_adj_iff⟩

/-- If `u` and `v` are twins in `G`, then `G` is a cograph if and only if `G.induce {v}ᶜ` is a
cograph. -/
theorem AreTwins.isCograph_iff_induce_compl_singleton {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.AreTwins u v) : G.IsCograph ↔ (G.induce ({v}ᶜ : Set V)).IsCograph :=
  ⟨fun hG ↦ hG.induce {v}ᶜ, isCograph_of_areTwins_induce_compl_singleton huv⟩

end CographsAndTwins

/-! ### Concrete `[Nontrivial]` separation witnesses -/

section Witnesses

/-- In `cycleGraph 4`, vertices `0` and `2` are false twins. -/
theorem isFalseTwin_cycleGraph_four_zero_two : (cycleGraph 4).IsFalseTwin 0 2 := by
  decide

/-- Positive witness: `cycleGraph 4` contains a twin pair (it is a nontrivial false-twin
cograph). -/
theorem hasTwinPair_cycleGraph_four : (cycleGraph 4).HasTwinPair :=
  .of_isFalseTwin isFalseTwin_cycleGraph_four_zero_two

/-- Positive true-twin witness: in `cycleGraph 3` (`K₃`), vertices `0` and `1` are true twins. -/
theorem isTrueTwin_cycleGraph_three_zero_one : (cycleGraph 3).IsTrueTwin 0 1 := by
  decide

/-- Negative twin-free prime witness: `cycleGraph 5` has no pair of twins. -/
theorem not_hasTwinPair_cycleGraph_five : ¬ (cycleGraph 5).HasTwinPair := fun h ↦
  h.not_isPrimeGraph_of_three_le (by simp) (isPrimeGraph_cycleGraph_of_five_le (by omega))

end Witnesses

end SimpleGraph
