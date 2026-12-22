module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Vertex Sets, Rooted Invariants, and Standard Graph Families

Foundational combinatorial theory of connected vertex sets of simple graphs, their unrooted and
rooted counts, total sizes, average sizes, and normalized densities, double-counting identities,
induced-subgraph lifting, disjoint-sum additivity, closed-form evaluations on edgeless, complete,
and path graphs, and concrete witnesses for the failure of edge-addition monotonicity of `A(G)`.

## Main declarations

- **Core predicates and invariants**: `PaperLib.SimpleGraph.IsConnectedSet`,
  `PaperLib.SimpleGraph.connectedSets`, `PaperLib.SimpleGraph.connectedSetCount`,
  `PaperLib.SimpleGraph.connectedSetSizeSum`, `PaperLib.SimpleGraph.averageConnectedSetSize`,
  `PaperLib.SimpleGraph.connectedSetDensity`, `PaperLib.SimpleGraph.rootedConnectedSets`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount`,
  `PaperLib.SimpleGraph.rootedConnectedSetSizeSum`,
  `PaperLib.SimpleGraph.rootedAverageConnectedSetSize`.
- **Isomorphisms, bounds, induced lifting, and double counting**:
  `PaperLib.SimpleGraph.Iso.connectedSetsEquiv`,
  `PaperLib.SimpleGraph.Iso.rootedConnectedSetsEquiv`,
  `PaperLib.SimpleGraph.card_le_connectedSetCount`,
  `PaperLib.SimpleGraph.card_le_connectedSetSizeSum`,
  `PaperLib.SimpleGraph.induce_induce_connected_iff`,
  `PaperLib.SimpleGraph.induce_connected_iff_of_subset`,
  `PaperLib.SimpleGraph.connectedSetsInduceEquiv`,
  `PaperLib.SimpleGraph.rootedConnectedSetsInduceEquiv`,
  `PaperLib.SimpleGraph.connectedSetCount_sum`,
  `PaperLib.SimpleGraph.connectedSetSizeSum_sum`,
  `PaperLib.SimpleGraph.sum_rootedConnectedSetCount_eq_connectedSetSizeSum`,
  `PaperLib.SimpleGraph.sum_rootedConnectedSetSizeSum_eq_sum_card_sq`.
- **Standard families (`⊥`, `⊤`, `pathGraph n`)**:
  `PaperLib.SimpleGraph.mem_connectedSets_bot_iff`,
  `PaperLib.SimpleGraph.connectedSetCount_bot`,
  `PaperLib.SimpleGraph.mem_connectedSets_top_iff`,
  `PaperLib.SimpleGraph.connectedSetCount_top`,
  `PaperLib.SimpleGraph.connectedSetSizeSum_top`,
  `PaperLib.SimpleGraph.two_mul_rootedConnectedSetSizeSum_top`,
  `PaperLib.SimpleGraph.mem_connectedSets_pathGraph_iff`,
  `PaperLib.SimpleGraph.connectedSetCount_pathGraph`,
  `PaperLib.SimpleGraph.connectedSetSizeSum_pathGraph`,
  `PaperLib.SimpleGraph.averageConnectedSetSize_pathGraph`,
  `PaperLib.SimpleGraph.connectedSetDensity_pathGraph`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_pathGraph`,
  `PaperLib.SimpleGraph.two_mul_rootedConnectedSetSizeSum_pathGraph`,
  `PaperLib.SimpleGraph.rootedAverageConnectedSetSize_pathGraph`.
- **Edge-addition non-monotonicity**: `PaperLib.SimpleGraph.starFourGraph`,
  `PaperLib.SimpleGraph.pawFourGraph`,
  `PaperLib.SimpleGraph.averageConnectedSetSize_pawFourGraph_lt_starFourGraph`,
  `PaperLib.SimpleGraph.exists_connected_le_and_averageConnectedSetSize_lt`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- R. E. Jamison, *On the average number of nodes in a subtree of a tree*, J. Combin. Theory Ser. B
  35 (1983), 207–223, DOI `10.1016/0095-8956(83)90049-7`.
- L. A. Székely and H. Wang, *On subtrees of trees*, Adv. in Appl. Math. 34 (2005), 138–155,
  DOI `10.1016/j.aam.2004.07.002`.
- J. Haslegrave, *Extremal results on average subtree density of series-reduced trees*, J. Combin.
  Theory Ser. B 107 (2014), 26–41, DOI `10.1016/j.jctb.2014.02.003`.
* Andrew Vince, *The Average Size of a Connected Vertex Set of a $k$-connected Graph*,
  arXiv:2105.12565 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Core Definitions -/

section CoreDefs
variable {V : Type*}

/-- A subset `U : Set V` is a connected vertex set of `G` if `G.induce U` is connected. -/
def IsConnectedSet (G : SimpleGraph V) (U : Set V) : Prop := (G.induce U).Connected

theorem isConnectedSet_def (G : SimpleGraph V) (U : Set V) :
    (IsConnectedSet G) U = (G.induce U).Connected := by rfl

@[simp, grind =] theorem isConnectedSet_iff {G : SimpleGraph V} {U : Set V} :
    (IsConnectedSet G) U ↔ (G.induce U).Connected := by rfl

/-- Every connected vertex set is nonempty. -/
theorem IsConnectedSet.nonempty {G : SimpleGraph V} {U : Set V} (h : IsConnectedSet G U) :
    U.Nonempty := Set.nonempty_coe_sort.mp (Connected.nonempty h)

/-- Connected vertex sets are preserved under adding edges (`G ≤ H`). -/
theorem IsConnectedSet.mono {G H : SimpleGraph V} {U : Set V} (hle : G ≤ H)
    (h : IsConnectedSet G U) : IsConnectedSet H U := Connected.mono (comap_monotone _ hle) h

/-- Every singleton `{v}` is a connected vertex set of `G`. -/
theorem isConnectedSet_singleton (G : SimpleGraph V) (v : V) : IsConnectedSet G {v} := by simp

private def induceSetUnivIso (G : SimpleGraph V) : G.induce (Set.univ : Set V) ≃g G :=
  { toEquiv := Equiv.Set.univ V, map_rel_iff' := by rfl }
end CoreDefs

section FiniteInvariants
variable {V : Type*} [Fintype V]

/-- The finite family `𝒞(G)` of connected vertex sets of a finite simple graph `G`. -/
noncomputable def connectedSets (G : SimpleGraph V) : Finset (Finset V) :=
  @Finset.filter _ (fun U : Finset V ↦ (G.induce (U : Set V)).Connected)
    (Classical.decPred _) Finset.univ

theorem connectedSets_def (G : SimpleGraph V) :
    (connectedSets G) = @Finset.filter _ (fun U : Finset V ↦ (G.induce (U : Set V)).Connected)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_connectedSets {G : SimpleGraph V} {U : Finset V} :
    U ∈ connectedSets G ↔ (G.induce (U : Set V)).Connected := by simp [connectedSets_def]

theorem mem_connectedSets_iff_isConnectedSet {G : SimpleGraph V} {U : Finset V} :
    U ∈ connectedSets G ↔ IsConnectedSet G (U : Set V) := by simp

/-- Every `U ∈ G.connectedSets` is nonempty. -/
theorem nonempty_of_mem_connectedSets {G : SimpleGraph V} {U : Finset V}
    (hU : U ∈ connectedSets G) : U.Nonempty :=
  Finset.coe_nonempty.mp (mem_connectedSets_iff_isConnectedSet.mp hU).nonempty

/-- Every `U ∈ G.connectedSets` has strictly positive cardinality. -/
theorem card_pos_of_mem_connectedSets {G : SimpleGraph V} {U : Finset V}
    (hU : U ∈ connectedSets G) : 0 < U.card := (nonempty_of_mem_connectedSets hU).card_pos

/-- The empty vertex subset is never in `G.connectedSets`. -/
theorem empty_notMem_connectedSets (G : SimpleGraph V) : (∅ : Finset V) ∉ connectedSets G :=
  fun h ↦ Finset.not_nonempty_empty (nonempty_of_mem_connectedSets h)

theorem univ_mem_connectedSets_iff {G : SimpleGraph V} :
    Finset.univ ∈ connectedSets G ↔ G.Connected := by
  rw [mem_connectedSets, Finset.coe_univ]; exact (induceSetUnivIso G).connected_iff

/-- The number `N(G) = |𝒞(G)|` of connected vertex sets of `G`. -/
noncomputable def connectedSetCount (G : SimpleGraph V) : ℕ := (connectedSets G).card

theorem connectedSetCount_def (G : SimpleGraph V) :
    connectedSetCount G = (connectedSets G).card := by rfl

/-- The total size `S(G) = ∑_{U ∈ 𝒞(G)} |U|` of all connected vertex sets of `G`. -/
noncomputable def connectedSetSizeSum (G : SimpleGraph V) : ℕ := ∑ U ∈ connectedSets G, U.card

theorem connectedSetSizeSum_def (G : SimpleGraph V) :
    (connectedSetSizeSum G) = ∑ U ∈ connectedSets G, U.card := by rfl

/-- The average connected vertex set size `A(G) = S(G) / N(G)` of `G` (`0` when `V` is empty). -/
noncomputable def averageConnectedSetSize (G : SimpleGraph V) : ℝ :=
  (connectedSetSizeSum G : ℝ) / (connectedSetCount G : ℝ)

theorem averageConnectedSetSize_def (G : SimpleGraph V) :
    (averageConnectedSetSize G) = (connectedSetSizeSum G : ℝ) / (connectedSetCount G : ℝ) := by rfl

/-- The normalized connected vertex set density `D(G) = A(G) / |V|` (`0` when `V` is empty). -/
noncomputable def connectedSetDensity (G : SimpleGraph V) : ℝ :=
  (averageConnectedSetSize G) / (Fintype.card V : ℝ)

theorem connectedSetDensity_def (G : SimpleGraph V) :
    (connectedSetDensity G) = averageConnectedSetSize G / (Fintype.card V : ℝ) := by rfl

/-- Unfolded single-ratio expression `D(G) = S(G) / (|V| * N(G))`. -/
theorem connectedSetDensity_eq_div_mul (G : SimpleGraph V) :
    (connectedSetDensity G) =
      (connectedSetSizeSum G : ℝ) / ((Fintype.card V : ℝ) * (connectedSetCount G : ℝ)) := by
  rw [connectedSetDensity_def, averageConnectedSetSize_def, div_div, mul_comm]

@[simp] theorem connectedSets_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : connectedSets G = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hU ↦
    let ⟨v, _⟩ := nonempty_of_mem_connectedSets hU; IsEmpty.false v

@[simp] theorem connectedSetCount_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    (connectedSetCount G) = 0 := by simp [connectedSetCount_def]

@[simp] theorem connectedSetSizeSum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    (connectedSetSizeSum G) = 0 := by simp [connectedSetSizeSum_def]

@[simp] theorem averageConnectedSetSize_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    (averageConnectedSetSize G) = 0 := by simp [averageConnectedSetSize_def]

@[simp] theorem connectedSetDensity_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    (connectedSetDensity G) = 0 := by simp [connectedSetDensity_def]

/-- The finite family `𝒞(G, i) = {U ∈ 𝒞(G) : i ∈ U}` of connected vertex sets rooted at `i`. -/
noncomputable def rootedConnectedSets (G : SimpleGraph V) (i : V) : Finset (Finset V) :=
  @Finset.filter _ (i ∈ ·) (Classical.decPred _) (connectedSets G)

theorem rootedConnectedSets_def (G : SimpleGraph V) (i : V) :
    rootedConnectedSets G i =
      @Finset.filter _ (i ∈ ·) (Classical.decPred _) (connectedSets G) := by rfl

@[simp, grind =] theorem mem_rootedConnectedSets {G : SimpleGraph V} {i : V} {U : Finset V} :
    U ∈ rootedConnectedSets G i ↔ (G.induce (U : Set V)).Connected ∧ i ∈ U := by
  simp [rootedConnectedSets_def]

theorem mem_rootedConnectedSets_iff_mem_connectedSets {G : SimpleGraph V} {i : V} {U : Finset V} :
    U ∈ rootedConnectedSets G i ↔ U ∈ connectedSets G ∧ i ∈ U := by simp

/-- The number `N(G, i) = |𝒞(G, i)|` of connected vertex sets of `G` containing `i`. -/
noncomputable def rootedConnectedSetCount (G : SimpleGraph V) (i : V) : ℕ :=
  (rootedConnectedSets G i).card

theorem rootedConnectedSetCount_def (G : SimpleGraph V) (i : V) :
    (rootedConnectedSetCount G) i = (rootedConnectedSets G i).card := by rfl

/-- The total size `S(G, i) = ∑_{U ∈ 𝒞(G, i)} |U|` of connected vertex sets containing `i`. -/
noncomputable def rootedConnectedSetSizeSum (G : SimpleGraph V) (i : V) : ℕ :=
  ∑ U ∈ rootedConnectedSets G i, U.card

theorem rootedConnectedSetSizeSum_def (G : SimpleGraph V) (i : V) :
    (rootedConnectedSetSizeSum G) i = ∑ U ∈ rootedConnectedSets G i, U.card := by rfl

/-- The rooted average connected vertex set size `A(G, i) = S(G, i) / N(G, i)` at `i`. -/
noncomputable def rootedAverageConnectedSetSize (G : SimpleGraph V) (i : V) : ℝ :=
  (rootedConnectedSetSizeSum G i : ℝ) / (rootedConnectedSetCount G i : ℝ)

theorem rootedAverageConnectedSetSize_def (G : SimpleGraph V) (i : V) :
    (rootedAverageConnectedSetSize G) i =
      (rootedConnectedSetSizeSum G i : ℝ) / (rootedConnectedSetCount G i : ℝ) := by rfl
end FiniteInvariants

/-! ### 2. Isomorphisms, Singleton Bounds, Induced Lifting, and Double Counting -/

namespace Iso
section Equiv
variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A graph isomorphism `φ : G ≃g G'` induces a bijection between connected vertex set families. -/
noncomputable def connectedSetsEquiv (φ : G ≃g G') : connectedSets G ≃ (connectedSets G') where
  toFun U := ⟨U.val.map φ.toEquiv.toEmbedding, by
    let f : {x : V // x ∈ (U.val : Set V)} →
        {y : V' // y ∈ ((U.val.map φ.toEquiv.toEmbedding : Finset V') : Set V')} :=
      fun x ↦ ⟨φ x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ x.property)⟩
    have hf : Function.Bijective f := ⟨fun _ _ h ↦ Subtype.ext (φ.injective (Subtype.ext_iff.mp h)),
      fun ⟨_, hy⟩ ↦ let ⟨a, ha, h⟩ := Finset.mem_map.mp hy; ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
    exact mem_connectedSets.mpr ((_root_.SimpleGraph.Iso.connected_iff
      { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := φ.map_rel_iff }).mp
        (mem_connectedSets.mp U.property))⟩
  invFun U := ⟨U.val.map φ.symm.toEquiv.toEmbedding, by
    let f : {y : V' // y ∈ (U.val : Set V')} →
        {x : V // x ∈ ((U.val.map φ.symm.toEquiv.toEmbedding : Finset V) : Set V)} :=
      fun y ↦ ⟨φ.symm y.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ y.property)⟩
    have hf : Function.Bijective f :=
      ⟨fun _ _ h ↦ Subtype.ext (φ.symm.injective (Subtype.ext_iff.mp h)),
        fun ⟨_, hx⟩ ↦ let ⟨a, ha, h⟩ := Finset.mem_map.mp hx; ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
    exact mem_connectedSets.mpr ((_root_.SimpleGraph.Iso.connected_iff
      { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := φ.symm.map_rel_iff }).mp
        (mem_connectedSets.mp U.property))⟩
  left_inv U := by
    ext x; simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
        rw [← hzy, RelIso.symm_apply_apply] at hyx; exact hyx ▸ hz,
      fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, RelIso.symm_apply_apply φ x⟩⟩
  right_inv U := by
    ext y; simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
        rw [← hzy, RelIso.apply_symm_apply] at hyx; exact hyx ▸ hz,
      fun hy ↦ ⟨φ.symm y, ⟨y, hy, rfl⟩, RelIso.apply_symm_apply φ y⟩⟩

@[simp] theorem connectedSetsEquiv_apply (φ : G ≃g G') (U : connectedSets G) :
    (Iso.connectedSetsEquiv φ U).val = U.val.map φ.toEquiv.toEmbedding := by rfl

@[simp] theorem connectedSetsEquiv_symm_apply (φ : G ≃g G') (U : connectedSets G') :
    ((Iso.connectedSetsEquiv φ).symm U).val = U.val.map φ.symm.toEquiv.toEmbedding := by rfl

theorem card_connectedSetsEquiv (φ : G ≃g G') (U : connectedSets G) :
    (Iso.connectedSetsEquiv φ U).val.card = U.val.card := Finset.card_map _

/-- A graph isomorphism `φ : G ≃g G'` induces a bijection between rooted connected vertex set
families at `i` and at `φ i`. -/
noncomputable def rootedConnectedSetsEquiv (φ : G ≃g G') (i : V) :
    (rootedConnectedSets G) i ≃ (rootedConnectedSets G') (φ i) where
  toFun U := ⟨U.val.map φ.toEquiv.toEmbedding, by
    obtain ⟨hconn, hi⟩ := mem_rootedConnectedSets_iff_mem_connectedSets.mp U.property
    exact mem_rootedConnectedSets_iff_mem_connectedSets.mpr
      ⟨(Iso.connectedSetsEquiv φ ⟨U.val, hconn⟩).property, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩⟩
  invFun U := ⟨U.val.map φ.symm.toEquiv.toEmbedding, by
    obtain ⟨hconn, hi⟩ := mem_rootedConnectedSets_iff_mem_connectedSets.mp U.property
    exact mem_rootedConnectedSets_iff_mem_connectedSets.mpr
      ⟨(Iso.connectedSetsEquiv φ.symm ⟨U.val, hconn⟩).property, Finset.mem_map.mpr ⟨φ i, hi,
        φ.left_inv i⟩⟩⟩
  left_inv U := by
    ext x; simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
        rw [← hzy, RelIso.symm_apply_apply] at hyx; exact hyx ▸ hz,
      fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, RelIso.symm_apply_apply φ x⟩⟩
  right_inv U := by
    ext y; simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
        rw [← hzy, RelIso.apply_symm_apply] at hyx; exact hyx ▸ hz,
      fun hy ↦ ⟨φ.symm y, ⟨y, hy, rfl⟩, RelIso.apply_symm_apply φ y⟩⟩

@[simp] theorem rootedConnectedSetsEquiv_apply (φ : G ≃g G') (i : V) (U : rootedConnectedSets G i) :
    (Iso.rootedConnectedSetsEquiv φ i U).val = U.val.map φ.toEquiv.toEmbedding := by rfl

@[simp] theorem rootedConnectedSetsEquiv_symm_apply (φ : G ≃g G') (i : V)
    (U : rootedConnectedSets G' (φ i)) :
    ((Iso.rootedConnectedSetsEquiv φ i).symm U).val = U.val.map φ.symm.toEquiv.toEmbedding := by rfl

theorem card_rootedConnectedSetsEquiv (φ : G ≃g G') (i : V) (U : rootedConnectedSets G i) :
    (Iso.rootedConnectedSetsEquiv φ i U).val.card = U.val.card := Finset.card_map _

/-- Isomorphic finite graphs have equal connected vertex set counts. -/
theorem connectedSetCount_eq (φ : G ≃g G') : connectedSetCount G = connectedSetCount G' := by
  simpa [connectedSetCount_def, ← Fintype.card_coe] using
    Fintype.card_congr (Iso.connectedSetsEquiv φ)

/-- Isomorphic finite graphs have equal total connected vertex set sizes. -/
theorem connectedSetSizeSum_eq (φ : G ≃g G') : connectedSetSizeSum G = connectedSetSizeSum G' := by
  rw [connectedSetSizeSum_def, connectedSetSizeSum_def,
    ← Finset.sum_coe_sort (connectedSets G), ← Finset.sum_coe_sort (connectedSets G')]
  exact (((Iso.connectedSetsEquiv φ).sum_comp (fun U ↦ U.val.card)).symm.trans
    (Fintype.sum_congr _ _ fun U ↦ (card_connectedSetsEquiv φ) U)).symm

/-- Isomorphic finite graphs have equal average connected vertex set sizes. -/
theorem averageConnectedSetSize_eq (φ : G ≃g G') :
    (averageConnectedSetSize G) = averageConnectedSetSize G' := by
  simp [averageConnectedSetSize_def, Iso.connectedSetSizeSum_eq φ, Iso.connectedSetCount_eq φ]

/-- Isomorphic finite graphs have equal connected vertex set densities. -/
theorem connectedSetDensity_eq (φ : G ≃g G') : connectedSetDensity G = connectedSetDensity G' := by
  simp [connectedSetDensity_def, Iso.averageConnectedSetSize_eq φ, Fintype.card_congr φ.toEquiv]

/-- Isomorphic finite graphs have equal rooted connected vertex set counts. -/
theorem rootedConnectedSetCount_eq (φ : G ≃g G') (i : V) :
    (rootedConnectedSetCount G) i = rootedConnectedSetCount G' (φ i) := by
  simpa [rootedConnectedSetCount_def, ← Fintype.card_coe] using
    Fintype.card_congr (Iso.rootedConnectedSetsEquiv φ i)

/-- Isomorphic finite graphs have equal rooted connected vertex set size sums. -/
theorem rootedConnectedSetSizeSum_eq (φ : G ≃g G') (i : V) :
    (rootedConnectedSetSizeSum G) i = rootedConnectedSetSizeSum G' (φ i) := by
  rw [rootedConnectedSetSizeSum_def, rootedConnectedSetSizeSum_def,
    ← Finset.sum_coe_sort (rootedConnectedSets G i),
    ← Finset.sum_coe_sort (rootedConnectedSets G' (φ i))]
  exact (((Iso.rootedConnectedSetsEquiv φ i).sum_comp (fun U ↦ U.val.card)).symm.trans
    (Fintype.sum_congr _ _ fun U ↦ (card_rootedConnectedSetsEquiv φ) i U)).symm

/-- Isomorphic finite graphs have equal rooted average connected vertex set sizes. -/
theorem rootedAverageConnectedSetSize_eq (φ : G ≃g G') (i : V) :
    (rootedAverageConnectedSetSize G) i = rootedAverageConnectedSetSize G' (φ i) := by
  simp [rootedAverageConnectedSetSize_def, Iso.rootedConnectedSetSizeSum_eq φ i,
    (Iso.rootedConnectedSetCount_eq φ) i]

/-- Isomorphic finite graphs have equal second moments `∑_{U ∈ 𝒞(G)} |U|²`. -/
theorem sum_connectedSets_card_sq_eq (φ : G ≃g G') :
    ∑ U ∈ connectedSets G, U.card ^ 2 = ∑ U ∈ connectedSets G', U.card ^ 2 := by
  rw [← Finset.sum_coe_sort (connectedSets G), ← Finset.sum_coe_sort (connectedSets G')]
  exact (((Iso.connectedSetsEquiv φ).sum_comp (fun U ↦ U.val.card ^ 2)).symm.trans
    (Fintype.sum_congr _ _ fun U ↦ by rw [(card_connectedSetsEquiv φ) U])).symm
end Equiv
end Iso

section SingletonBoundsAndRatios
variable {V : Type*} [Fintype V]

/-- Every singleton `{v}` belongs to `G.connectedSets`. -/
theorem singleton_mem_connectedSets (G : SimpleGraph V) (v : V) : {v} ∈ connectedSets G := by
  rw [mem_connectedSets, Finset.coe_singleton]; exact isConnectedSet_singleton G v

/-- Every singleton `{i}` belongs to `G.rootedConnectedSets i`. -/
theorem singleton_mem_rootedConnectedSets_self (G : SimpleGraph V) (i : V) :
    {i} ∈ rootedConnectedSets G i :=
  mem_rootedConnectedSets_iff_mem_connectedSets.mpr
    ⟨singleton_mem_connectedSets G i, Finset.mem_singleton_self i⟩

/-- At least one connected vertex set (`{i}`) contains `i`. -/
theorem one_le_rootedConnectedSetCount (G : SimpleGraph V) (i : V) :
    1 ≤ rootedConnectedSetCount G i :=
  Finset.one_le_card.mpr ⟨{i}, singleton_mem_rootedConnectedSets_self G i⟩

/-- `N(G, i) > 0` for every vertex `i`. -/
theorem rootedConnectedSetCount_pos (G : SimpleGraph V) (i : V) :
    0 < rootedConnectedSetCount G i := one_le_rootedConnectedSetCount G i

/-- `S(G, i) ≥ 1` for every vertex `i`. -/
theorem one_le_rootedConnectedSetSizeSum (G : SimpleGraph V) (i : V) :
    1 ≤ rootedConnectedSetSizeSum G i := by
  rw [rootedConnectedSetSizeSum_def]
  exact (Finset.card_singleton i).symm.le.trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (singleton_mem_rootedConnectedSets_self G i))

/-- Every finite graph has at least `|V|` connected vertex sets (namely the singletons). -/
theorem card_le_connectedSetCount (G : SimpleGraph V) : Fintype.card V ≤ connectedSetCount G := by
  let emb : V ↪ Finset V := ⟨fun v ↦ {v}, Finset.singleton_injective⟩
  have hsub : Finset.univ.map emb ⊆ (connectedSets G) := fun U hU ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hU; exact singleton_mem_connectedSets G v
  simpa [emb, connectedSetCount_def] using Finset.card_le_card hsub

/-- Every finite graph has total connected vertex set size at least `|V|`. -/
theorem card_le_connectedSetSizeSum (G : SimpleGraph V) :
    Fintype.card V ≤ connectedSetSizeSum G := by
  refine (card_le_connectedSetCount G).trans ?_
  rw [connectedSetCount_def, connectedSetSizeSum_def, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ hU ↦ card_pos_of_mem_connectedSets hU

@[simp] theorem connectedSetCount_pos_iff {G : SimpleGraph V} :
    0 < connectedSetCount G ↔ Nonempty V := by
  refine ⟨fun hpos ↦ ?_, fun _ ↦ Fintype.card_pos.trans_le (card_le_connectedSetCount G)⟩
  by_contra hemp; have : IsEmpty V := not_nonempty_iff.mp hemp; simp at hpos

/-- For a nonempty vertex type, `N(G) > 0`. -/
theorem connectedSetCount_pos [Nonempty V] (G : SimpleGraph V) : 0 < connectedSetCount G :=
  connectedSetCount_pos_iff.mpr ‹Nonempty V›

/-- For a nonempty vertex type, `S(G) > 0`. -/
theorem connectedSetSizeSum_pos [Nonempty V] (G : SimpleGraph V) : 0 < connectedSetSizeSum G :=
  Fintype.card_pos.trans_le (card_le_connectedSetSizeSum G)

theorem le_averageConnectedSetSize_iff [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    c ≤ averageConnectedSetSize G ↔
      c * (connectedSetCount G : ℝ) ≤ (connectedSetSizeSum G : ℝ) := by
  rw [averageConnectedSetSize_def, le_div_iff₀ (Nat.cast_pos.mpr (connectedSetCount_pos G))]

theorem averageConnectedSetSize_le_iff [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    (averageConnectedSetSize G) ≤ c ↔
      (connectedSetSizeSum G : ℝ) ≤ c * (connectedSetCount G : ℝ) := by
  rw [averageConnectedSetSize_def, div_le_iff₀ (Nat.cast_pos.mpr (connectedSetCount_pos G))]

theorem averageConnectedSetSize_eq_iff [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    (averageConnectedSetSize G) = c ↔
      (connectedSetSizeSum G : ℝ) = c * (connectedSetCount G : ℝ) := by
  rw [averageConnectedSetSize_def, div_eq_iff (Nat.cast_ne_zero.mpr (connectedSetCount_pos G).ne')]

theorem le_connectedSetDensity_iff [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    c ≤ connectedSetDensity G ↔
      c * ((Fintype.card V : ℝ) * (connectedSetCount G : ℝ)) ≤ (connectedSetSizeSum G : ℝ) := by
  rw [connectedSetDensity_eq_div_mul, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (connectedSetCount_pos G)))]

theorem lt_connectedSetDensity_iff [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    c < connectedSetDensity G ↔
      c * ((Fintype.card V : ℝ) * (connectedSetCount G : ℝ)) < (connectedSetSizeSum G : ℝ) := by
  rw [connectedSetDensity_eq_div_mul, lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (connectedSetCount_pos G)))]

private lemma connectedSetSizeSum_le_card_mul (G : SimpleGraph V) :
    (connectedSetSizeSum G) ≤ Fintype.card V * connectedSetCount G := by
  rw [connectedSetSizeSum_def, connectedSetCount_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun U _ ↦ Finset.card_le_univ U

/-- The average connected vertex set size never exceeds `|V|`. -/
theorem averageConnectedSetSize_le_card (G : SimpleGraph V) :
    (averageConnectedSetSize G) ≤ (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · simp
  · rw [averageConnectedSetSize_le_iff]; exact_mod_cast connectedSetSizeSum_le_card_mul G

/-- The normalized connected vertex set density satisfies `D(G) ≤ 1`. -/
theorem connectedSetDensity_le_one (G : SimpleGraph V) : connectedSetDensity G ≤ 1 := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · simp
  · rw [connectedSetDensity_def]
    exact div_le_one_of_le₀ (averageConnectedSetSize_le_card G) (Nat.cast_nonneg _)

theorem le_rootedAverageConnectedSetSize_iff {G : SimpleGraph V} {i : V} {c : ℝ} :
    c ≤ rootedAverageConnectedSetSize G i ↔
      c * (rootedConnectedSetCount G i : ℝ) ≤ (rootedConnectedSetSizeSum G i : ℝ) := by
  rw [rootedAverageConnectedSetSize_def,
    le_div_iff₀ (Nat.cast_pos.mpr (rootedConnectedSetCount_pos G i))]

theorem rootedAverageConnectedSetSize_eq_iff {G : SimpleGraph V} {i : V} {c : ℝ} :
    (rootedAverageConnectedSetSize G) i = c ↔
      (rootedConnectedSetSizeSum G i : ℝ) = c * (rootedConnectedSetCount G i : ℝ) := by
  rw [rootedAverageConnectedSetSize_def,
    div_eq_iff (Nat.cast_ne_zero.mpr (rootedConnectedSetCount_pos G i).ne')]
end SingletonBoundsAndRatios

section InducedLiftingAndSum

/-- Iterated vertex induction `(G.induce W).induce U` is connected iff `G.induce (Subtype.val '' U)`
is connected. -/
theorem induce_induce_connected_iff {V : Type*} {G : SimpleGraph V} {W : Set V} {U : Set W} :
    ((G.induce W).induce U).Connected ↔ (G.induce (Subtype.val '' U)).Connected :=
  _root_.SimpleGraph.Iso.connected_iff
    { toEquiv := Equiv.Set.image Subtype.val U Subtype.val_injective, map_rel_iff' := by rfl }

/-- For `U ⊆ W`, `G.induce U` is connected iff `(G.induce W).induce (Subtype.val ⁻¹' U)` is
connected. -/
theorem induce_connected_iff_of_subset {V : Type*} {G : SimpleGraph V} {U W : Set V}
    (hUW : U ⊆ W) :
    (G.induce U).Connected ↔ ((G.induce W).induce (Subtype.val ⁻¹' U)).Connected := by
  rw [induce_induce_connected_iff,
    Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hUW)]

section InduceEquiv
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (W : Set V) [Fintype W]

/-- Connected vertex sets of `G.induce W` correspond bijectively to those of `G` inside `W`. -/
noncomputable def connectedSetsInduceEquiv :
    (connectedSets (G.induce W)) ≃ {U : Finset V // U ∈ connectedSets G ∧ (U : Set V) ⊆ W} where
  toFun U := ⟨U.val.map (Function.Embedding.subtype _), by
    refine ⟨?_, fun x hx ↦ by obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hx; exact w.property⟩
    rw [mem_connectedSets, Finset.coe_map, Function.Embedding.coe_subtype,
      ← induce_induce_connected_iff]
    exact mem_connectedSets.mp U.property⟩
  invFun U := ⟨@Finset.filter W (fun w ↦ w.val ∈ U.val) (Classical.decPred _) Finset.univ, by
    have hcoe : ((@Finset.filter W (fun w ↦ w.val ∈ U.val) (Classical.decPred _) Finset.univ :
        Finset W) : Set W) = Subtype.val ⁻¹' (U.val : Set V) := by ext w; simp
    rw [mem_connectedSets, hcoe, ← induce_connected_iff_of_subset U.property.2]
    exact mem_connectedSets.mp U.property.1⟩
  left_inv U := by ext w; simp
  right_inv U := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ⟨⟨x, U.property.2 hx⟩, hx, rfl⟩⟩

@[simp] theorem connectedSetsInduceEquiv_apply_coe (U : connectedSets (G.induce W)) :
    (connectedSetsInduceEquiv G W U).val = U.val.map (Function.Embedding.subtype _) := by rfl

theorem card_connectedSetsInduceEquiv (U : connectedSets (G.induce W)) :
    (connectedSetsInduceEquiv G W U).val.card = U.val.card := Finset.card_map _

/-- Rooted connected vertex sets of `G.induce W` at `i : W` lift to those of `G` inside `W`. -/
noncomputable def rootedConnectedSetsInduceEquiv (i : W) :
    (rootedConnectedSets (G.induce W)) i ≃
      {U : Finset V // U ∈ rootedConnectedSets G i.val ∧ (U : Set V) ⊆ W} where
  toFun U := ⟨U.val.map (Function.Embedding.subtype _), by
    obtain ⟨hconn, hi⟩ := mem_rootedConnectedSets_iff_mem_connectedSets.mp U.property
    have hlift := (connectedSetsInduceEquiv G W ⟨U.val, hconn⟩).property
    exact ⟨mem_rootedConnectedSets_iff_mem_connectedSets.mpr
      ⟨hlift.1, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩, hlift.2⟩⟩
  invFun U := ⟨@Finset.filter W (fun w ↦ w.val ∈ U.val) (Classical.decPred _) Finset.univ, by
    obtain ⟨hconn, hi⟩ := mem_rootedConnectedSets_iff_mem_connectedSets.mp U.property.1
    exact mem_rootedConnectedSets_iff_mem_connectedSets.mpr
      ⟨((connectedSetsInduceEquiv G W).symm ⟨U.val, hconn, U.property.2⟩).property, by simp [hi]⟩⟩
  left_inv U := by ext w; simp
  right_inv U := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ⟨⟨x, U.property.2 hx⟩, hx, rfl⟩⟩

@[simp] theorem rootedConnectedSetsInduceEquiv_apply_coe (i : W)
    (U : rootedConnectedSets (G.induce W) i) :
    (rootedConnectedSetsInduceEquiv G W i U).val = U.val.map (Function.Embedding.subtype _) := by
      rfl

theorem card_rootedConnectedSetsInduceEquiv (i : W) (U : rootedConnectedSets (G.induce W) i) :
    (rootedConnectedSetsInduceEquiv G W i U).val.card = U.val.card := Finset.card_map _
end InduceEquiv

private noncomputable def mapInduceIso {A B : Type*} (e : A ↪ B) {G : SimpleGraph A}
    {H : SimpleGraph B} (hadj : ∀ x y, H.Adj (e x) (e y) ↔ G.Adj x y) (U : Finset A) :
    G.induce (U : Set A) ≃g H.induce ((U.map e : Finset B) : Set B) :=
  let f : {x : A // x ∈ (U : Set A)} → {z : B // z ∈ ((U.map e : Finset B) : Set B)} :=
    fun x ↦ ⟨e x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ x.property)⟩
  { toEquiv := Equiv.ofBijective f ⟨fun _ _ h ↦ Subtype.ext (e.injective (Subtype.ext_iff.mp h)),
      fun ⟨_, hz⟩ ↦ let ⟨a, ha, h⟩ := Finset.mem_map.mp hz; ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
    map_rel_iff' := fun {x y} ↦ hadj x.val y.val }

private lemma connectedSets_sum_disjUnion {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    let emb₁ : Finset V₁ ↪ Finset (V₁ ⊕ V₂) := ⟨Finset.map .inl, Finset.map_injective _⟩
    let emb₂ : Finset V₂ ↪ Finset (V₁ ⊕ V₂) := ⟨Finset.map .inr, Finset.map_injective _⟩
    ∃ hdisj : Disjoint ((connectedSets G₁).map emb₁) ((connectedSets G₂).map emb₂),
      (connectedSets (G₁ ⊕g G₂)) =
        ((connectedSets G₁).map emb₁).disjUnion ((connectedSets G₂).map emb₂) hdisj := by
  classical
  intro emb₁ emb₂
  have hno : ∀ {U : Finset (V₁ ⊕ V₂)}, U ∈ connectedSets (G₁ ⊕g G₂) →
      ∀ {x : V₁} {y : V₂}, Sum.inl x ∈ U → Sum.inr y ∈ U → False :=
    fun {_} hU {_ _} hx hy ↦ not_reachable_sum_inl_inr _ _
      (((mem_connectedSets.mp hU) ⟨_, hx⟩ ⟨_, hy⟩).map (Embedding.induce _).toHom)
  refine ⟨Finset.disjoint_left.mpr fun U h1 h2 ↦ ?_, Finset.ext fun U ↦ ?_⟩
  · obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨U₂, _, h12⟩ := Finset.mem_map.mp h2
    obtain ⟨v, hv⟩ := nonempty_of_mem_connectedSets hU₁
    have hmem : (Sum.inl v : V₁ ⊕ V₂) ∈ U₂.map .inr := by
      dsimp [emb₁, emb₂] at h12; rw [h12]; exact Finset.mem_map_of_mem _ hv
    simp at hmem
  · rw [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
    refine ⟨fun hU ↦ ?_, ?_⟩
    · obtain ⟨x₀ | y₀, hz₀⟩ := nonempty_of_mem_connectedSets hU
      · have hmap : (Finset.univ.filter fun x : V₁ ↦ Sum.inl x ∈ U).map .inl = U := by
          ext (x | y); · simp
          exact ⟨fun hz ↦ by simp at hz, fun hy ↦ (hno hU hz₀ hy).elim⟩
        refine Or.inl ⟨_, ?_, hmap⟩
        rw [mem_connectedSets, (mapInduceIso .inl (H := G₁ ⊕g G₂) (by simp) _).connected_iff, hmap]
        exact mem_connectedSets.mp hU
      · have hmap : (Finset.univ.filter fun y : V₂ ↦ Sum.inr y ∈ U).map .inr = U := by
          ext (x | y)
          · exact ⟨fun hz ↦ by simp at hz, fun hx ↦ (hno hU hx hz₀).elim⟩
          · simp
        refine Or.inr ⟨_, ?_, hmap⟩
        rw [mem_connectedSets, (mapInduceIso .inr (H := G₁ ⊕g G₂) (by simp) _).connected_iff, hmap]
        exact mem_connectedSets.mp hU
    · rintro (⟨U₁, hU₁, rfl⟩ | ⟨U₂, hU₂, rfl⟩)
      · exact mem_connectedSets.mpr
          ((mapInduceIso .inl (H := G₁ ⊕g G₂) (by simp) U₁).connected_iff.mp
            (mem_connectedSets.mp hU₁))
      · exact mem_connectedSets.mpr
          ((mapInduceIso .inr (H := G₁ ⊕g G₂) (by simp) U₂).connected_iff.mp
            (mem_connectedSets.mp hU₂))

/-- Connected vertex set count is additive across disjoint graph sums `G₁ ⊕g G₂`. -/
theorem connectedSetCount_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (connectedSetCount (G₁ ⊕g G₂)) = connectedSetCount G₁ + connectedSetCount G₂ := by
  obtain ⟨hdisj, heq⟩ := connectedSets_sum_disjUnion G₁ G₂
  rw [connectedSetCount_def, heq, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
    ← connectedSetCount_def, ← connectedSetCount_def]

/-- Total connected vertex set size is additive across disjoint graph sums `G₁ ⊕g G₂`. -/
theorem connectedSetSizeSum_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (connectedSetSizeSum (G₁ ⊕g G₂)) = connectedSetSizeSum G₁ + connectedSetSizeSum G₂ := by
  obtain ⟨hdisj, heq⟩ := connectedSets_sum_disjUnion G₁ G₂
  rw [connectedSetSizeSum_def, heq, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  simp [connectedSetSizeSum_def]
end InducedLiftingAndSum

section DoubleCounting
variable {V : Type*} [Fintype V]

/-- First double-counting identity: `∑_{i ∈ V} N(G, i) = S(G)`. -/
theorem sum_rootedConnectedSetCount_eq_connectedSetSizeSum (G : SimpleGraph V) :
    ∑ i : V, rootedConnectedSetCount G i = connectedSetSizeSum G := by
  classical
  have hpoint : ∀ i : V,
      (rootedConnectedSetCount G) i = ∑ U ∈ connectedSets G, if i ∈ U then 1 else 0 := fun i ↦ by
    rw [rootedConnectedSetCount_def, rootedConnectedSets_def]
    convert Finset.card_filter (i ∈ ·) (connectedSets G)
  simp_rw [hpoint]; rw [Finset.sum_comm, connectedSetSizeSum_def]
  refine Finset.sum_congr rfl fun U _ ↦ ?_; rw [← Finset.card_filter]; congr 1; ext i; simp

/-- Second double-counting identity: `∑_{i ∈ V} S(G, i) = ∑_{U ∈ 𝒞(G)} |U|²`. -/
theorem sum_rootedConnectedSetSizeSum_eq_sum_card_sq (G : SimpleGraph V) :
    ∑ i : V, rootedConnectedSetSizeSum G i = ∑ U ∈ connectedSets G, U.card ^ 2 := by
  classical
  have hpoint : ∀ i : V,
      (rootedConnectedSetSizeSum G) i = ∑ U ∈ connectedSets G, if i ∈ U then U.card else 0 :=
    fun i ↦ by
      rw [rootedConnectedSetSizeSum_def, rootedConnectedSets_def]
      convert Finset.sum_filter (i ∈ ·) (fun U : Finset V ↦ U.card)
  simp_rw [hpoint]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hfilter : (∑ i : V, if i ∈ U then U.card else 0) = ∑ _i ∈ U, U.card := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [hfilter, Finset.sum_const, smul_eq_mul, sq]
end DoubleCounting

/-! ### 3. Closed-Form Evaluations on Standard Graph Families -/

section EdgelessGraph
variable {V : Type*} [Fintype V]

/-- On the edgeless graph `⊥`, the connected vertex sets are precisely the singletons `{v}`. -/
theorem mem_connectedSets_bot_iff {U : Finset V} :
    U ∈ connectedSets (⊥ : SimpleGraph V) ↔ ∃ v : V, U = {v} := by
  rw [mem_connectedSets, induce_bot, connected_bot_iff, ← Finset.card_eq_one]
  refine ⟨fun ⟨hsub, ⟨⟨v, hv⟩⟩⟩ ↦ Finset.card_eq_one.mpr ⟨v, Finset.ext fun x ↦
    ⟨fun hx ↦ Finset.mem_singleton.mpr (congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨v, hv⟩)),
      fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hv⟩⟩, fun h1 ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
  exact ⟨⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.property).trans
    (Finset.mem_singleton.mp b.property).symm)⟩, ⟨⟨v, Finset.mem_singleton_self v⟩⟩⟩

private lemma connectedSets_bot_eq_map :
    (connectedSets (⊥ : SimpleGraph V)) =
      Finset.univ.map ⟨fun v : V ↦ ({v} : Finset V), Finset.singleton_injective⟩ := by
  ext U; rw [mem_connectedSets_bot_iff, Finset.mem_map]; simp [eq_comm]

@[simp] theorem connectedSetCount_bot : connectedSetCount (⊥ : SimpleGraph V) = Fintype.card V := by
  rw [connectedSetCount_def, connectedSets_bot_eq_map, Finset.card_map, Finset.card_univ]

@[simp] theorem connectedSetSizeSum_bot :
    (connectedSetSizeSum (⊥ : SimpleGraph V)) = Fintype.card V := by
  rw [connectedSetSizeSum_def, connectedSets_bot_eq_map, Finset.sum_map]; simp

/-- For a nonempty vertex type, `A(⊥) = 1`. -/
theorem averageConnectedSetSize_bot [Nonempty V] :
    (averageConnectedSetSize (⊥ : SimpleGraph V)) = 1 := by
  rw [averageConnectedSetSize_eq_iff, connectedSetSizeSum_bot, connectedSetCount_bot, one_mul]

/-- For a nonempty vertex type, `D(⊥) = 1 / |V|`. -/
theorem connectedSetDensity_bot [Nonempty V] :
    (connectedSetDensity (⊥ : SimpleGraph V)) = 1 / (Fintype.card V : ℝ) := by
  rw [connectedSetDensity_def, averageConnectedSetSize_bot]

private lemma rootedConnectedSets_bot_eq_singleton (i : V) :
    (rootedConnectedSets (⊥ : SimpleGraph V)) i = {{i}} := by
  ext U; rw [mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets_bot_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨⟨v, hv⟩, hi⟩ ↦ by subst hv; rw [Finset.mem_singleton.mp hi],
    fun h ↦ by subst h; exact ⟨⟨i, rfl⟩, Finset.mem_singleton_self i⟩⟩

@[simp] theorem rootedConnectedSetCount_bot (i : V) :
    (rootedConnectedSetCount (⊥ : SimpleGraph V)) i = 1 := by
  rw [rootedConnectedSetCount_def, rootedConnectedSets_bot_eq_singleton, Finset.card_singleton]

@[simp] theorem rootedConnectedSetSizeSum_bot (i : V) :
    (rootedConnectedSetSizeSum (⊥ : SimpleGraph V)) i = 1 := by
  rw [rootedConnectedSetSizeSum_def, rootedConnectedSets_bot_eq_singleton, Finset.sum_singleton,
    Finset.card_singleton]

@[simp] theorem rootedAverageConnectedSetSize_bot (i : V) :
    (rootedAverageConnectedSetSize (⊥ : SimpleGraph V)) i = 1 := by
  simp [rootedAverageConnectedSetSize_def]
end EdgelessGraph

section CompleteGraph
variable {V : Type*} [Fintype V]

/-- On the complete graph `⊤`, the connected vertex sets are precisely all nonempty subsets. -/
theorem mem_connectedSets_top_iff {U : Finset V} :
    U ∈ connectedSets (⊤ : SimpleGraph V) ↔ U.Nonempty := by
  rw [mem_connectedSets, induce_top, connected_top_iff, Set.nonempty_coe_sort, Finset.coe_nonempty]

@[simp] theorem connectedSetCount_top :
    (connectedSetCount (⊤ : SimpleGraph V)) = 2 ^ Fintype.card V - 1 := by
  classical
  have heq : connectedSets (⊤ : SimpleGraph V) = Finset.univ.erase ∅ := by
    ext U; rw [mem_connectedSets_top_iff, Finset.mem_erase, ← Finset.ne_empty_iff_nonempty]; simp
  rw [connectedSetCount_def, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset]

private lemma rootedConnectedSets_top_eq_image {i : V} [DecidableEq V] :
    (rootedConnectedSets (⊤ : SimpleGraph V)) i =
      (Finset.univ.erase i).powerset.image (insert i) := by
  ext U; rw [mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets_top_iff,
    Finset.mem_image]
  exact ⟨fun ⟨_, hi⟩ ↦ ⟨U.erase i, Finset.mem_powerset.mpr fun x hx ↦
    Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩, Finset.insert_erase hi⟩,
    fun ⟨W, _, hW⟩ ↦ hW ▸ ⟨⟨i, Finset.mem_insert_self i W⟩, Finset.mem_insert_self i W⟩⟩

private lemma injOn_insert_powerset_erase (i : V) [DecidableEq V] :
    Set.InjOn (insert i) (((Finset.univ : Finset V).erase i).powerset : Set (Finset V)) := by
  intro A hA B hB hAB
  have hiA : i ∉ A := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hA h)).1 rfl
  have hiB : i ∉ B := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).1 rfl
  simpa [Finset.erase_insert hiA, Finset.erase_insert hiB] using
    congrArg (fun S : Finset V ↦ S.erase i) hAB

@[simp] theorem rootedConnectedSetCount_top (i : V) :
    (rootedConnectedSetCount (⊤ : SimpleGraph V)) i = 2 ^ (Fintype.card V - 1) := by
  classical
  rw [rootedConnectedSetCount_def, rootedConnectedSets_top_eq_image,
    Finset.card_image_of_injOn (injOn_insert_powerset_erase i), Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

@[simp] theorem connectedSetSizeSum_top :
    (connectedSetSizeSum (⊤ : SimpleGraph V)) = Fintype.card V * 2 ^ (Fintype.card V - 1) := by
  rw [← sum_rootedConnectedSetCount_eq_connectedSetSizeSum]; simp

/-- For a nonempty vertex type, `A(⊤) = |V| * 2 ^ (|V| - 1) / (2 ^ |V| - 1)`. -/
theorem averageConnectedSetSize_top [Nonempty V] :
    (averageConnectedSetSize (⊤ : SimpleGraph V)) =
      ((Fintype.card V : ℝ) * 2 ^ (Fintype.card V - 1)) / ((2 : ℝ) ^ Fintype.card V - 1) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : 1 ≤ 2 ^ Fintype.card V := Nat.one_le_pow _ _ (by norm_num)
  have hden : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V - 1 := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ Fintype.card V := Nat.pow_le_pow_right (by norm_num) hn
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := by exact_mod_cast this
    linarith
  rw [averageConnectedSetSize_eq_iff, connectedSetSizeSum_top, connectedSetCount_top,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hpow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, div_mul_cancel₀ _ hden.ne']

/-- For a nonempty vertex type, `D(⊤) = 2 ^ (|V| - 1) / (2 ^ |V| - 1)`. -/
theorem connectedSetDensity_top [Nonempty V] :
    (connectedSetDensity (⊤ : SimpleGraph V)) =
      (2 : ℝ) ^ (Fintype.card V - 1) / ((2 : ℝ) ^ Fintype.card V - 1) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [connectedSetDensity_def, averageConnectedSetSize_top]; field_simp [hcard]

/-- For a nonempty vertex type, `D(⊤) > 1 / 2`. -/
theorem one_half_lt_connectedSetDensity_top [Nonempty V] :
    (1 / 2 : ℝ) < connectedSetDensity (⊤ : SimpleGraph V) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow2 : (2 : ℝ) ^ Fintype.card V = 2 * (2 : ℝ) ^ (Fintype.card V - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    ring
  have hden : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card V - 1) := one_le_pow₀ (by norm_num)
    linarith
  rw [connectedSetDensity_top, div_lt_div_iff₀ (by norm_num) hden]; linarith

/-- Twice the rooted size sum on `⊤` satisfies `2 * S(⊤, i) = (|V| + 1) * 2 ^ (|V| - 1)`. -/
theorem two_mul_rootedConnectedSetSizeSum_top (i : V) :
    2 * rootedConnectedSetSizeSum (⊤ : SimpleGraph V) i =
      (Fintype.card V + 1) * 2 ^ (Fintype.card V - 1) := by
  classical
  let S : Finset V := Finset.univ.erase i
  have hScard : S.card = Fintype.card V - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsum : rootedConnectedSetSizeSum (⊤ : SimpleGraph V) i =
      ∑ W ∈ S.powerset, (W.card + 1) := by
    rw [rootedConnectedSetSizeSum_def, rootedConnectedSets_top_eq_image,
      Finset.sum_image (injOn_insert_powerset_erase i)]
    exact Finset.sum_congr rfl fun W hW ↦ Finset.card_insert_of_notMem
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hW h)).1 rfl)
  have hrev : ∑ W ∈ S.powerset, (W.card + 1) = ∑ W ∈ S.powerset, ((S \ W).card + 1) :=
    Finset.sum_bij (fun W _ ↦ S \ W) (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun A hA B hB hAB ↦ by simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA),
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)] using congrArg (S \ ·) hAB)
      (fun B hB ↦ ⟨S \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)⟩)
      (fun W hW ↦ by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW)])
  calc
    2 * rootedConnectedSetSizeSum (⊤ : SimpleGraph V) i
        = ∑ W ∈ S.powerset, (W.card + 1) + ∑ W ∈ S.powerset, ((S \ W).card + 1) := by
          rw [two_mul, hsum]; nth_rw 2 [hrev]
    _ = ∑ W ∈ S.powerset, ((W.card + 1) + ((S \ W).card + 1)) := Finset.sum_add_distrib.symm
    _ = ∑ _W ∈ S.powerset, (Fintype.card V + 1) := Finset.sum_congr rfl fun W hW ↦ by
          have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hW); omega
    _ = (Fintype.card V + 1) * 2 ^ (Fintype.card V - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset, hScard, mul_comm]

/-- For `|V| ≥ 2`, `S(⊤, i) = (|V| + 1) * 2 ^ (|V| - 2)`. -/
theorem rootedConnectedSetSizeSum_top_of_two_le (h : 2 ≤ Fintype.card V) (i : V) :
    (rootedConnectedSetSizeSum (⊤ : SimpleGraph V)) i =
      (Fintype.card V + 1) * 2 ^ (Fintype.card V - 2) := by
  have h2 := two_mul_rootedConnectedSetSizeSum_top (V := V) i
  have hsub : Fintype.card V - 1 = (Fintype.card V - 2) + 1 := by omega
  have hmul : 2 * rootedConnectedSetSizeSum (⊤ : SimpleGraph V) i =
      2 * ((Fintype.card V + 1) * 2 ^ (Fintype.card V - 2)) := by rw [h2, hsub, pow_succ]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

@[simp] theorem rootedAverageConnectedSetSize_top (i : V) :
    (rootedAverageConnectedSetSize (⊤ : SimpleGraph V)) i = (Fintype.card V + 1 : ℝ) / 2 := by
  rw [rootedAverageConnectedSetSize_eq_iff, rootedConnectedSetCount_top, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2 : (2 : ℝ) * (rootedConnectedSetSizeSum (⊤ : SimpleGraph V) i : ℝ) =
      ((Fintype.card V : ℝ) + 1) * (2 : ℝ) ^ (Fintype.card V - 1) := by
    exact_mod_cast two_mul_rootedConnectedSetSizeSum_top (V := V) i
  linarith
end CompleteGraph

section PathGraph

private lemma reachable_induce_Icc_pathGraph {n : ℕ} {a b : Fin n} :
    ∀ (k : ℕ) {x y : Fin n} (hx : x ∈ Finset.Icc a b) (hy : y ∈ Finset.Icc a b),
      x ≤ y → y.val - x.val = k →
      ((pathGraph n).induce (Finset.Icc a b : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩
  | 0, x, y, hx, _, hxy, hk => by
      have hval : x.val ≤ y.val := hxy
      have heq : x = y := Fin.ext (by omega); subst heq; exact Reachable.rfl
  | k + 1, x, y, hx, hy, _, hk => by
      have hy_lt : y.val < n := y.isLt
      let x' : Fin n := ⟨x.val + 1, by omega⟩
      have hx'val : x'.val = x.val + 1 := by rfl
      have hax : a.val ≤ x.val := (Finset.mem_Icc.mp hx).1
      have hyb : y.val ≤ b.val := (Finset.mem_Icc.mp hy).2
      have hx' : x' ∈ Finset.Icc a b := Finset.mem_Icc.mpr
        ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega)⟩
      have hadj : ((pathGraph n).induce (Finset.Icc a b : Set (Fin n))).Adj ⟨x, hx⟩ ⟨x', hx'⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      exact hadj.reachable.trans
        (reachable_induce_Icc_pathGraph k hx' hy (Fin.le_iff_val_le_val.mpr (by omega)) (by omega))

private lemma connected_induce_Icc_pathGraph {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    ((pathGraph n).induce (Finset.Icc a b : Set (Fin n))).Connected where
  preconnected u v := (le_total u.val v.val).elim
    (fun huv ↦ reachable_induce_Icc_pathGraph (v.val.val - u.val.val) u.property v.property huv rfl)
    (fun hvu ↦ (reachable_induce_Icc_pathGraph (u.val.val -
      v.val.val) v.property u.property hvu rfl).symm)
  nonempty := ⟨⟨a, Finset.left_mem_Icc.mpr hab⟩⟩

/-- On `pathGraph n`, the connected vertex sets are the intervals `Finset.Icc a b` (`a ≤ b`). -/
theorem mem_connectedSets_pathGraph_iff {n : ℕ} {U : Finset (Fin n)} :
    U ∈ connectedSets (pathGraph n) ↔ ∃ a b : Fin n, a ≤ b ∧ U = Finset.Icc a b := by
  refine ⟨fun hU ↦ ?_,
    fun ⟨a, b, hab, h⟩ ↦ h ▸ mem_connectedSets.mpr (connected_induce_Icc_pathGraph hab)⟩
  have hne : U.Nonempty := nonempty_of_mem_connectedSets hU
  let a : Fin n := U.min' hne; let b : Fin n := U.max' hne
  refine ⟨a, b, U.min'_le b (U.max'_mem hne),
    Finset.ext fun k ↦ ⟨fun hk ↦ Finset.mem_Icc.mpr ⟨U.min'_le k hk, U.le_max' k hk⟩, fun hk ↦ ?_⟩⟩
  obtain ⟨hak, hkb⟩ := Finset.mem_Icc.mp hk
  obtain ⟨w⟩ := (mem_connectedSets.mp hU) ⟨a, U.min'_mem hne⟩ ⟨b, U.max'_mem hne⟩
  have hmem : k ∈ (w.map (Embedding.induce _).toHom).support :=
    Walk.mem_support_hasse_of_ge_of_le (w.map (Embedding.induce _).toHom) hak hkb
  rw [Walk.support_map] at hmem; obtain ⟨u, -, rfl⟩ := List.mem_map.mp hmem; exact u.property

theorem mem_rootedConnectedSets_pathGraph_iff {n : ℕ} {i : Fin n} {U : Finset (Fin n)} :
    U ∈ rootedConnectedSets (pathGraph n) i ↔
      ∃ a b : Fin n, a ≤ i ∧ i ≤ b ∧ U = Finset.Icc a b := by
  rw [mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets_pathGraph_iff]
  exact ⟨fun ⟨⟨a, b, _, h⟩, hi⟩ ↦ by
      rw [h] at hi; exact ⟨a, b, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, h⟩,
    fun ⟨a, b, hai, hib, h⟩ ↦ ⟨⟨a, b, hai.trans hib, h⟩, h ▸ Finset.mem_Icc.mpr ⟨hai, hib⟩⟩⟩

private lemma fin_Icc_eq_iff_of_le {n : ℕ} {a b a' b' : Fin n} (hab : a ≤ b) (ha'b' : a' ≤ b') :
    Finset.Icc a b = Finset.Icc a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have ha : a ∈ Finset.Icc a' b' := h ▸ Finset.left_mem_Icc.mpr hab
  have ha' : a' ∈ Finset.Icc a b := h.symm ▸ Finset.left_mem_Icc.mpr ha'b'
  have hb : b ∈ Finset.Icc a' b' := h ▸ Finset.right_mem_Icc.mpr hab
  have hb' : b' ∈ Finset.Icc a b := h.symm ▸ Finset.right_mem_Icc.mpr ha'b'
  exact ⟨le_antisymm (Finset.mem_Icc.mp ha').1 (Finset.mem_Icc.mp ha).1,
    le_antisymm (Finset.mem_Icc.mp hb).2 (Finset.mem_Icc.mp hb').2⟩

private lemma card_Icc_fin {n : ℕ} (a b : Fin n) :
    (Finset.Icc a b).card = b.val + 1 - a.val := by
  have hmap : (Finset.Icc a b).map Fin.valEmbedding = Finset.Icc a.val b.val := by
    ext k; simp only [Finset.mem_map, Finset.mem_Icc, Fin.valEmbedding_apply, Fin.le_iff_val_le_val]
    exact ⟨fun ⟨_, hk, hxk⟩ ↦ hxk ▸ hk,
      fun ⟨hak, hkb⟩ ↦ ⟨⟨k, lt_of_le_of_lt hkb b.isLt⟩, ⟨hak, hkb⟩, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Icc]

private lemma rootedConnectedSets_pathGraph_eq_image {n : ℕ} (i : Fin n) :
    (rootedConnectedSets (pathGraph n)) i =
      (Finset.Iic i ×ˢ Finset.Ici i).image (fun p : Fin n × Fin n ↦ Finset.Icc p.1 p.2) := by
  ext U; rw [mem_rootedConnectedSets_pathGraph_iff, Finset.mem_image]
  exact ⟨fun ⟨a, b, hai, hib, h⟩ ↦
      ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hai, Finset.mem_Ici.mpr hib⟩, h.symm⟩,
    fun ⟨⟨a, b⟩, hp, h⟩ ↦
      ⟨a, b, Finset.mem_Iic.mp (Finset.mem_product.mp hp).1,
        Finset.mem_Ici.mp (Finset.mem_product.mp hp).2, h.symm⟩⟩

private lemma injOn_Icc_product_pathGraph {n : ℕ} (i : Fin n) :
    Set.InjOn (fun p : Fin n × Fin n ↦ Finset.Icc p.1 p.2)
      ((Finset.Iic i ×ˢ Finset.Ici i : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
  have hab : a ≤ b := (Finset.mem_Iic.mp (Finset.mem_product.mp hp).1).trans
    (Finset.mem_Ici.mp (Finset.mem_product.mp hp).2)
  have ha'b' : a' ≤ b' := (Finset.mem_Iic.mp (Finset.mem_product.mp hp').1).trans
    (Finset.mem_Ici.mp (Finset.mem_product.mp hp').2)
  obtain ⟨rfl, rfl⟩ := (fin_Icc_eq_iff_of_le hab ha'b').mp h; rfl

@[simp] theorem rootedConnectedSetCount_pathGraph {n : ℕ} (i : Fin n) :
    (rootedConnectedSetCount (pathGraph n)) i = (i.val + 1) * (n - i.val) := by
  rw [rootedConnectedSetCount_def, rootedConnectedSets_pathGraph_eq_image,
    Finset.card_image_of_injOn (injOn_Icc_product_pathGraph i), Finset.card_product,
    Fin.card_Iic, Fin.card_Ici]

/-- At the endpoint `0` of `pathGraph (n + 1)`, there are `n + 1` rooted connected vertex sets. -/
theorem rootedConnectedSetCount_pathGraph_zero (n : ℕ) :
    (rootedConnectedSetCount (pathGraph (n + 1))) 0 = n + 1 := by
  simp [rootedConnectedSetCount_pathGraph]

/-- Twice the rooted size sum on `pathGraph n` at `i` satisfies
`2 * S(P_n, i) = (n + 1) * (i + 1) * (n - i)`. -/
theorem two_mul_rootedConnectedSetSizeSum_pathGraph {n : ℕ} (i : Fin n) :
    2 * rootedConnectedSetSizeSum (pathGraph n) i =
      (n + 1) * (i.val + 1) * (n - i.val) := by
  have hi_lt : i.val < n := i.isLt
  let Q : Finset (ℕ × ℕ) := Finset.range (i.val + 1) ×ˢ Finset.Ico i.val n
  have hsum : rootedConnectedSetSizeSum (pathGraph n) i = ∑ p ∈ Q, (p.2 + 1 - p.1) := by
    rw [rootedConnectedSetSizeSum_def, rootedConnectedSets_pathGraph_eq_image,
      Finset.sum_image (injOn_Icc_product_pathGraph i)]
    refine Finset.sum_bij (fun p _ ↦ (p.1.val, p.2.val)) (fun p hp ↦ ?_)
      (fun a _ b _ h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
      (fun ⟨x, y⟩ hxy ↦ ?_) (fun p _ ↦ card_Icc_fin p.1 p.2)
    · have h1 := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp (Finset.mem_product.mp hp).1)
      have h2 := Fin.le_iff_val_le_val.mp (Finset.mem_Ici.mp (Finset.mem_product.mp hp).2)
      have := p.2.isLt
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr (by omega)⟩
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      rw [Finset.mem_range] at hx; rw [Finset.mem_Ico] at hy
      exact ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), Finset.mem_product.mpr
        ⟨Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr (show x ≤ i.val by omega)),
          Finset.mem_Ici.mpr (Fin.le_iff_val_le_val.mpr (show i.val ≤ y by omega))⟩, rfl⟩
  let rev : ℕ × ℕ → ℕ × ℕ := fun p ↦ (i.val - p.1, n - 1 + i.val - p.2)
  have hrev_mem : ∀ p ∈ Q, rev p ∈ Q := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; dsimp [rev]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr (by omega)⟩
  have hrev_inv : ∀ p ∈ Q, rev (rev p) = p := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; ext <;> dsimp [rev] <;> omega
  have hrev_sum : ∑ p ∈ Q, (p.2 + 1 - p.1) = ∑ p ∈ Q, ((rev p).2 + 1 - (rev p).1) :=
    Finset.sum_bij (fun p _ ↦ rev p) hrev_mem
      (fun a ha b hb h ↦ by simpa [hrev_inv a ha, hrev_inv b hb] using congrArg rev h)
      (fun b hb ↦ ⟨rev b, hrev_mem b hb, hrev_inv b hb⟩) (fun p hp ↦ by rw [hrev_inv p hp])
  calc
    2 * rootedConnectedSetSizeSum (pathGraph n) i
        = ∑ p ∈ Q, (p.2 + 1 - p.1) + ∑ p ∈ Q, ((rev p).2 + 1 - (rev p).1) := by
          rw [two_mul, hsum]; nth_rw 2 [hrev_sum]
    _ = ∑ p ∈ Q, ((p.2 + 1 - p.1) + ((rev p).2 + 1 - (rev p).1)) := Finset.sum_add_distrib.symm
    _ = ∑ _p ∈ Q, (n + 1) := Finset.sum_congr rfl fun p hp ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; dsimp [rev]; omega
    _ = (n + 1) * (i.val + 1) * (n - i.val) := by
          rw [Finset.sum_const, smul_eq_mul]; simp [Q, Nat.card_Ico]; ring

/-- At the endpoint `0` of `pathGraph (n + 1)`, `S(P_{n + 1}, 0) = (n + 1) * (n + 2) / 2`. -/
theorem rootedConnectedSetSizeSum_pathGraph_zero (n : ℕ) :
    (rootedConnectedSetSizeSum (pathGraph (n + 1))) 0 = (n + 1) * (n + 2) / 2 := by
  have h2 := two_mul_rootedConnectedSetSizeSum_pathGraph (0 : Fin (n + 1))
  have h2' : 2 * rootedConnectedSetSizeSum (pathGraph (n + 1)) 0 = (n + 1) * (n + 2) := by
    simp only [Fin.val_zero, zero_add, tsub_zero, mul_one] at h2; linarith
  rw [← h2', Nat.mul_div_right _ (by norm_num)]

@[simp] theorem rootedAverageConnectedSetSize_pathGraph {n : ℕ} (i : Fin n) :
    (rootedAverageConnectedSetSize (pathGraph n)) i = (n + 1 : ℝ) / 2 := by
  rw [rootedAverageConnectedSetSize_eq_iff, rootedConnectedSetCount_pathGraph]
  have h2 : (2 : ℝ) * (rootedConnectedSetSizeSum (pathGraph n) i : ℝ) =
      ((n : ℝ) + 1) * ((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) := by
    have := congrArg (Nat.cast (R := ℝ)) (two_mul_rootedConnectedSetSizeSum_pathGraph i)
    simpa [Nat.cast_sub i.isLt.le] using this
  have hcnt : (((i.val + 1) * (n - i.val) : ℕ) : ℝ) =
      ((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) := by simp [Nat.cast_sub i.isLt.le]
  rw [hcnt]; linarith

/-- At the endpoint `0` of `pathGraph (n + 1)`, `A(P_{n + 1}, 0) = (n + 2) / 2`. -/
theorem rootedAverageConnectedSetSize_pathGraph_zero (n : ℕ) :
    (rootedAverageConnectedSetSize (pathGraph (n + 1))) 0 = (n + 2 : ℝ) / 2 := by
  rw [rootedAverageConnectedSetSize_pathGraph]; push_cast; ring

private lemma map_succEmb_Icc {n : ℕ} (a₀ b₀ : Fin n) :
    (Finset.Icc a₀ b₀).map (Fin.succEmb n) = Finset.Icc a₀.succ b₀.succ := by
  ext x; refine Fin.cases ?_ ?_ x; · simp [Fin.succ_ne_zero]
  intro k; simp

private lemma connectedSets_pathGraph_succ_disjUnion (n : ℕ) :
    let emb : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨Finset.map (Fin.succEmb n), Finset.map_injective _⟩
    ∃ hdisj : Disjoint (rootedConnectedSets (pathGraph (n + 1)) 0)
        ((connectedSets (pathGraph n)).map emb),
      (connectedSets (pathGraph (n + 1))) =
        (rootedConnectedSets (pathGraph (n + 1)) 0).disjUnion
          ((connectedSets (pathGraph n)).map emb) hdisj := by
  intro emb
  refine ⟨Finset.disjoint_left.mpr fun U h0 hsucc ↦ ?_, Finset.ext fun U ↦ ?_⟩
  · have hz : (0 : Fin (n + 1)) ∈ U := (mem_rootedConnectedSets.mp h0).2
    obtain ⟨U₀, _, rfl⟩ := Finset.mem_map.mp hsucc; simp [emb] at hz
  · rw [Finset.mem_disjUnion, Finset.mem_map]
    by_cases h0 : (0 : Fin (n + 1)) ∈ U
    · refine ⟨fun hU ↦ Or.inl (mem_rootedConnectedSets_iff_mem_connectedSets.mpr ⟨hU, h0⟩), ?_⟩
      rintro (hroot | ⟨U₀, _, rfl⟩)
      · exact (mem_rootedConnectedSets_iff_mem_connectedSets.mp hroot).1
      · simp [emb] at h0
    · refine ⟨fun hU ↦ ?_, ?_⟩
      · obtain ⟨a, b, hab, rfl⟩ := mem_connectedSets_pathGraph_iff.mp hU
        have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ Finset.left_mem_Icc.mpr hab)
        have hb0 : b ≠ 0 := fun h ↦ ha0 (le_antisymm (h ▸ hab) (Fin.zero_le a))
        obtain ⟨a₀, rfl⟩ := Fin.eq_succ_of_ne_zero ha0
        obtain ⟨b₀, rfl⟩ := Fin.eq_succ_of_ne_zero hb0
        exact Or.inr ⟨Finset.Icc a₀ b₀,
          mem_connectedSets_pathGraph_iff.mpr ⟨a₀, b₀, Fin.succ_le_succ_iff.mp hab, rfl⟩,
          map_succEmb_Icc a₀ b₀⟩
      · rintro (hroot | ⟨U₀, hU₀, rfl⟩)
        · exact (h0 (mem_rootedConnectedSets.mp hroot).2).elim
        · obtain ⟨a₀, b₀, ha₀b₀, rfl⟩ := mem_connectedSets_pathGraph_iff.mp hU₀
          change (Finset.Icc a₀ b₀).map (Fin.succEmb n) ∈ connectedSets (pathGraph (n + 1))
          rw [map_succEmb_Icc]
          exact mem_connectedSets_pathGraph_iff.mpr
            ⟨a₀.succ, b₀.succ, Fin.succ_le_succ_iff.mpr ha₀b₀, rfl⟩

@[simp] theorem connectedSetCount_pathGraph (n : ℕ) :
    (connectedSetCount (pathGraph n)) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      obtain ⟨hdisj, heq⟩ := connectedSets_pathGraph_succ_disjUnion n
      rw [connectedSetCount_def, heq, Finset.card_disjUnion, Finset.card_map,
        ← rootedConnectedSetCount_def, ← connectedSetCount_def,
        rootedConnectedSetCount_pathGraph_zero, ih, Nat.choose_succ_succ (n + 1) 1,
        Nat.choose_one_right, add_comm]

/-- Closed-form polynomial ratio `N(P_n) = n * (n + 1) / 2`. -/
theorem connectedSetCount_pathGraph_eq_div (n : ℕ) :
    (connectedSetCount (pathGraph n)) = n * (n + 1) / 2 := by
  rw [connectedSetCount_pathGraph, Nat.choose_two_right, add_tsub_cancel_right, mul_comm]

private lemma two_mul_choose_two_succ (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, mul_add, ih]; ring

@[simp] theorem connectedSetSizeSum_pathGraph (n : ℕ) :
    (connectedSetSizeSum (pathGraph n)) = (n + 2).choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
      obtain ⟨hdisj, heq⟩ := connectedSets_pathGraph_succ_disjUnion n
      have hc2 : (n + 2).choose 2 = (n + 1) * (n + 2) / 2 := by
        rw [← two_mul_choose_two_succ (n + 1), Nat.mul_div_right _ (by norm_num)]
      rw [connectedSetSizeSum_def, heq, Finset.sum_disjUnion, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Finset.card_map]
      rw [← rootedConnectedSetSizeSum_def, ← connectedSetSizeSum_def,
        rootedConnectedSetSizeSum_pathGraph_zero, ← hc2, ih, Nat.choose_succ_succ (n + 2) 2]

private lemma six_mul_choose_three (n : ℕ) :
    6 * (n + 2).choose 3 = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        6 * (n + 3).choose 3 = 3 * (2 * (n + 2).choose 2) + 6 * (n + 2).choose 3 := by
          rw [Nat.choose_succ_succ (n + 2) 2]; ring
        _ = (n + 1) * (n + 2) * (n + 3) := by rw [two_mul_choose_two_succ (n + 1), ih]; ring

/-- Closed-form polynomial ratio `S(P_n) = n * (n + 1) * (n + 2) / 6`. -/
theorem connectedSetSizeSum_pathGraph_eq_div (n : ℕ) :
    (connectedSetSizeSum (pathGraph n)) = n * (n + 1) * (n + 2) / 6 := by
  rw [connectedSetSizeSum_pathGraph, ← six_mul_choose_three n, Nat.mul_div_right _ (by norm_num)]

/-- For `n ≥ 1`, the path graph satisfies `A(P_n) = (n + 2) / 3`. -/
theorem averageConnectedSetSize_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (averageConnectedSetSize (pathGraph n)) = (n + 2 : ℝ) / 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [averageConnectedSetSize_eq_iff, connectedSetSizeSum_pathGraph, connectedSetCount_pathGraph]
  have hcnt : (2 : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_choose_two_succ n
  have hsum : (6 : ℝ) * (((n + 2).choose 3 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by exact_mod_cast six_mul_choose_three n
  have hrel : (6 : ℝ) * (((n + 2).choose 3 : ℕ) : ℝ) -
      ((n : ℝ) + 2) * ((2 : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ)) = 0 := by rw [hsum, hcnt]; ring
  linarith

/-- For `n ≥ 1`, the path graph satisfies `D(P_n) = (n + 2) / (3 * n)`. -/
theorem connectedSetDensity_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (connectedSetDensity (pathGraph n)) = (n + 2 : ℝ) / (3 * n) := by
  rw [connectedSetDensity_def, averageConnectedSetSize_pathGraph hn, Fintype.card_fin, div_div]

/-- For `n ≥ 1`, the path graph has connected vertex set density strictly greater than `1 / 3`. -/
theorem one_third_lt_connectedSetDensity_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (1 / 3 : ℝ) < connectedSetDensity (pathGraph n) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [connectedSetDensity_pathGraph hn, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
end PathGraph

/-! ### 4. Monotonicity of Counts and Failure of Edge-Addition Monotonicity for Averages -/

section MonotonicityAndCounterexample
section Mono
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- Enlarging the edge set (`G ≤ H`) enlarges the family of connected vertex sets. -/
theorem connectedSets_mono (hle : G ≤ H) : connectedSets G ⊆ (connectedSets H) :=
  fun _ hU ↦ mem_connectedSets_iff_isConnectedSet.mpr
    ((mem_connectedSets_iff_isConnectedSet.mp hU).mono hle)

/-- Enlarging the edge set (`G ≤ H`) can only increase `N(G)`. -/
theorem connectedSetCount_mono (hle : G ≤ H) : connectedSetCount G ≤ connectedSetCount H :=
  Finset.card_le_card (connectedSets_mono hle)

/-- Enlarging the edge set (`G ≤ H`) can only increase `S(G)`. -/
theorem connectedSetSizeSum_mono (hle : G ≤ H) : connectedSetSizeSum G ≤ connectedSetSizeSum H :=
  Finset.sum_le_sum_of_subset (connectedSets_mono hle)
end Mono

/-- The `4`-vertex star graph `K_{1, 3}` on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def starFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

@[simp, grind =] theorem starFourGraph_adj (u v : Fin 4) :
    starFourGraph.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by rfl

/-- The `4`-vertex paw graph on `Fin 4` obtained from `starFourGraph` by adding the edge `1–2`. -/
def pawFourGraph : SimpleGraph (Fin 4) where
  Adj u v := starFourGraph.Adj u v ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ h.elim (Or.inl ∘ starFourGraph.adj_symm) fun h' ↦
    Or.inr (h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact starFourGraph.loopless.irrefl u h
    · exact absurd h (by decide)
    · exact absurd h (by decide)⟩

@[simp, grind =] theorem pawFourGraph_adj (u v : Fin 4) :
    pawFourGraph.Adj u v ↔ starFourGraph.Adj u v ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

/-- `starFourGraph` is a spanning subgraph of `pawFourGraph`. -/
theorem starFourGraph_le_pawFourGraph : starFourGraph ≤ pawFourGraph := fun _ _ h ↦ Or.inl h

private lemma connected_induce_of_starFourGraph_le {G : SimpleGraph (Fin 4)}
    (hle : starFourGraph ≤ G) {U : Finset (Fin 4)} (h0 : (0 : Fin 4) ∈ U) :
    (G.induce (U : Set (Fin 4))).Connected := by
  refine IsConnectedSet.mono hle ?_
  rw [isConnectedSet_iff, connected_iff_exists_forall_reachable]
  refine ⟨⟨0, h0⟩, fun ⟨v, _⟩ ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; exact Reachable.rfl
  · exact Adj.reachable (Or.inl ⟨rfl, hv0⟩)

/-- `starFourGraph` is connected. -/
theorem connected_starFourGraph : starFourGraph.Connected := by
  rw [← univ_mem_connectedSets_iff, mem_connectedSets]
  exact connected_induce_of_starFourGraph_le le_rfl (Finset.mem_univ 0)

/-- `pawFourGraph` is connected. -/
theorem connected_pawFourGraph : pawFourGraph.Connected :=
  connected_starFourGraph.mono starFourGraph_le_pawFourGraph

private lemma rootedConnectedSets_zero_eq_top_of_starFourGraph_le {G : SimpleGraph (Fin 4)}
    (hle : starFourGraph ≤ G) :
    (rootedConnectedSets G) 0 = rootedConnectedSets (⊤ : SimpleGraph (Fin 4)) 0 := by
  ext U; rw [mem_rootedConnectedSets, mem_rootedConnectedSets_iff_mem_connectedSets,
    mem_connectedSets_top_iff]
  exact ⟨fun ⟨_, h0⟩ ↦ ⟨⟨0, h0⟩, h0⟩,
    fun ⟨_, h0⟩ ↦ ⟨connected_induce_of_starFourGraph_le hle h0, h0⟩⟩

private lemma connectedSets_disjUnion_zero {G : SimpleGraph (Fin 4)} :
    ∃ hdisj : Disjoint (rootedConnectedSets G 0) ((connectedSets G).filter (0 ∉ ·)),
      (connectedSets G) =
        (rootedConnectedSets G 0).disjUnion ((connectedSets G).filter (0 ∉ ·)) hdisj := by
  refine ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (mem_rootedConnectedSets.mp h1).2, Finset.ext fun U ↦ ?_⟩
  rw [Finset.mem_disjUnion, mem_rootedConnectedSets_iff_mem_connectedSets, Finset.mem_filter]
  by_cases h0 : (0 : Fin 4) ∈ U <;> simp [h0]

private lemma connectedSetCount_of_starFourGraph_le {G : SimpleGraph (Fin 4)}
    (hle : starFourGraph ≤ G) :
    (connectedSetCount G) = 8 + ((connectedSets G).filter (0 ∉ ·)).card := by
  obtain ⟨hdisj, heq⟩ := connectedSets_disjUnion_zero (G := G)
  have hroot : (rootedConnectedSets G 0).card = 8 := by
    rw [rootedConnectedSets_zero_eq_top_of_starFourGraph_le hle, ← rootedConnectedSetCount_def,
      rootedConnectedSetCount_top, Fintype.card_fin]; norm_num
  conv_lhs => rw [connectedSetCount_def, heq]
  rw [Finset.card_disjUnion, hroot]

private lemma connectedSetSizeSum_of_starFourGraph_le {G : SimpleGraph (Fin 4)}
    (hle : starFourGraph ≤ G) :
    (connectedSetSizeSum G) = 20 + ∑ U ∈ (connectedSets G).filter (0 ∉ ·), U.card := by
  obtain ⟨hdisj, heq⟩ := connectedSets_disjUnion_zero (G := G)
  have hroot : (∑ U ∈ rootedConnectedSets G 0, U.card) = 20 := by
    rw [rootedConnectedSets_zero_eq_top_of_starFourGraph_le hle, ← rootedConnectedSetSizeSum_def,
      rootedConnectedSetSizeSum_top_of_two_le (by simp), Fintype.card_fin]; norm_num
  conv_lhs => rw [connectedSetSizeSum_def, heq]
  rw [Finset.sum_disjUnion, hroot]

private lemma filter_notMem_zero_starFourGraph :
    (connectedSets starFourGraph).filter (0 ∉ ·) = ({{1}, {2}, {3}} : Finset (Finset (Fin 4))) := by
  ext U; rw [Finset.mem_filter]
  refine ⟨fun ⟨hU, h0⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hbot : starFourGraph.induce (U : Set (Fin 4)) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, starFourGraph_adj, bot_adj, iff_false, not_or, not_and]
      exact ⟨fun hu0 _ ↦ h0 (hu0 ▸ hu), fun hv0 _ ↦ h0 (hv0 ▸ hv)⟩
    have hUbot : U ∈ connectedSets (⊥ : SimpleGraph (Fin 4)) := by
      rw [mem_connectedSets, induce_bot, ← hbot]; exact mem_connectedSets.mp hU
    obtain ⟨v, rfl⟩ := mem_connectedSets_bot_iff.mp hUbot
    fin_cases v <;> first | exact (h0 (Finset.mem_singleton_self 0)).elim | simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact ⟨singleton_mem_connectedSets _ _, by decide⟩

/-- The `4`-vertex star graph has `N(K_{1, 3}) = 11` connected vertex sets. -/
theorem connectedSetCount_starFourGraph : connectedSetCount starFourGraph = 11 := by
  rw [connectedSetCount_of_starFourGraph_le le_rfl, filter_notMem_zero_starFourGraph]; decide

/-- The `4`-vertex star graph has total connected vertex set size `S(K_{1, 3}) = 23`. -/
theorem connectedSetSizeSum_starFourGraph : connectedSetSizeSum starFourGraph = 23 := by
  rw [connectedSetSizeSum_of_starFourGraph_le le_rfl, filter_notMem_zero_starFourGraph]; decide

/-- The `4`-vertex star graph has average connected vertex set size `A(K_{1, 3}) = 23 / 11`. -/
theorem averageConnectedSetSize_starFourGraph :
    (averageConnectedSetSize starFourGraph) = 23 / 11 := by
  rw [averageConnectedSetSize_def, connectedSetSizeSum_starFourGraph,
    connectedSetCount_starFourGraph]; norm_num

private lemma filter_notMem_zero_pawFourGraph :
    (connectedSets pawFourGraph).filter (0 ∉ ·) =
      ({{1}, {2}, {3}, {1, 2}} : Finset (Finset (Fin 4))) := by
  ext U; rw [Finset.mem_filter]
  refine ⟨fun ⟨hU, h0⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · by_cases h3 : (3 : Fin 4) ∈ U
    · have hU3 : U = {3} := Finset.ext fun v ↦
        ⟨fun hv ↦ Finset.mem_singleton.mpr (by
          by_contra hv3
          obtain ⟨w⟩ := (mem_connectedSets.mp hU) ⟨3, h3⟩ ⟨v, hv⟩
          cases w with
          | nil => exact hv3 rfl
          | @cons _ y _ hadj _ =>
              have hpaw : pawFourGraph.Adj 3 y.val := hadj
              rcases hpaw with (⟨h, _⟩ | ⟨hy, _⟩) | ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h (by decide)
              · exact h0 (hy ▸ y.property)
              · exact absurd h (by decide)
              · exact absurd h (by decide)),
          fun hv ↦ (Finset.mem_singleton.mp hv) ▸ h3⟩
      simp [hU3]
    · have hsub : U ⊆ ({1, 2} : Finset (Fin 4)) := fun x hx ↦ by
        fin_cases x <;> first | exact (h0 hx).elim | exact (h3 hx).elim | simp
      have hpow : ({{1}, {2}, {1, 2}} : Finset (Finset (Fin 4))) =
          ({1, 2} : Finset (Fin 4)).powerset.erase ∅ := by decide
      have hmem12 : U ∈ ({{1}, {2}, {1, 2}} : Finset (Finset (Fin 4))) := by
        rw [hpow, Finset.mem_erase, Finset.mem_powerset]
        exact ⟨Finset.ne_empty_iff_nonempty.mpr (nonempty_of_mem_connectedSets hU), hsub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem12 ⊢
      rcases hmem12 with rfl | rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨singleton_mem_connectedSets _ 1, by decide⟩
    · exact ⟨singleton_mem_connectedSets _ 2, by decide⟩
    · exact ⟨singleton_mem_connectedSets _ 3, by decide⟩
    · refine ⟨mem_connectedSets.mpr ?_, by decide⟩
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨1, by decide⟩, fun ⟨v, hv⟩ ↦ ?_⟩
      fin_cases v <;>
        first | exact Reachable.rfl | exact Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩)) | simp at hv

/-- The `4`-vertex paw graph has `N(pawFourGraph) = 12` connected vertex sets. -/
theorem connectedSetCount_pawFourGraph : connectedSetCount pawFourGraph = 12 := by
  rw [connectedSetCount_of_starFourGraph_le starFourGraph_le_pawFourGraph,
    filter_notMem_zero_pawFourGraph]; decide

/-- The `4`-vertex paw graph has total connected vertex set size `S(pawFourGraph) = 25`. -/
theorem connectedSetSizeSum_pawFourGraph : connectedSetSizeSum pawFourGraph = 25 := by
  rw [connectedSetSizeSum_of_starFourGraph_le starFourGraph_le_pawFourGraph,
    filter_notMem_zero_pawFourGraph]; decide

/-- The `4`-vertex paw graph has average connected vertex set size `A(pawFourGraph) = 25 / 12`. -/
theorem averageConnectedSetSize_pawFourGraph : averageConnectedSetSize pawFourGraph = 25 / 12 := by
  rw [averageConnectedSetSize_def, connectedSetSizeSum_pawFourGraph, connectedSetCount_pawFourGraph]
  norm_num

/-- Adding the edge `1–2` to `starFourGraph` strictly decreases `A(G)` (`25 / 12 < 23 / 11`). -/
theorem averageConnectedSetSize_pawFourGraph_lt_starFourGraph :
    (averageConnectedSetSize pawFourGraph) < averageConnectedSetSize starFourGraph := by
  rw [averageConnectedSetSize_pawFourGraph, averageConnectedSetSize_starFourGraph]; norm_num

/-- There exist connected graphs `G ≤ H` on `Fin 4` such that `A(H) < A(G)`. -/
theorem exists_connected_le_and_averageConnectedSetSize_lt :
    ∃ G H : SimpleGraph (Fin 4),
      G.Connected ∧ H.Connected ∧ G ≤ H ∧ averageConnectedSetSize H < averageConnectedSetSize G :=
  ⟨starFourGraph, pawFourGraph, connected_starFourGraph, connected_pawFourGraph,
    starFourGraph_le_pawFourGraph, averageConnectedSetSize_pawFourGraph_lt_starFourGraph⟩
end MonotonicityAndCounterexample

end PaperLib.SimpleGraph
