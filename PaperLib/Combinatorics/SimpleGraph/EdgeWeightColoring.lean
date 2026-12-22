module

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic

/-!
# Induced-Weight Bridges and Characterizations for `HasNoIsolatedEdge`

Extensions to the canonical vertex-coloring $k$-edge-weighting API of
`PaperLib.Combinatorics.SimpleGraph.EdgeWeighting` (the 1-2-3 Conjecture setting of Karoński,
Łuczak, and Thomason, *Edge weights and vertex colors*, J. Combin. Theory Ser. B 91 (2004),
151–157), bridging `SimpleGraph.inducedWeight`
(`PaperLib.Combinatorics.SimpleGraph.LocalAntimagic`) with
`SimpleGraph.EdgeLabeling.weightedDegree` and supplying additional characterizations of
`SimpleGraph.HasNoIsolatedEdge` under standard Lean axioms.

## Main declarations

- **Bridges and constant-weight formulas**: `SimpleGraph.inducedWeight_eq_weightedDegree`,
  `SimpleGraph.hasVertexColoringWeighting_iff_inducedWeight`,
  `SimpleGraph.inducedWeight_const_nsmul`, `SimpleGraph.inducedWeight_const`,
  `SimpleGraph.EdgeLabeling.IsKWeighting.pos`, `SimpleGraph.EdgeLabeling.isKWeighting_const`,
  `SimpleGraph.EdgeLabeling.isKWeighting_of_edgeSet_empty`,
  `SimpleGraph.EdgeLabeling.isKWeighting_bot`,
  `SimpleGraph.hasVertexColoringWeighting_of_edgeSet_empty`.
- **Characterizations of `HasNoIsolatedEdge`**:
  `SimpleGraph.hasNoIsolatedEdge_iff_forall_component_ncard_ne_two`,
  `SimpleGraph.hasNoIsolatedEdge_iff_forall_component_one_or_three_le`,
  `SimpleGraph.hasNoIsolatedEdge_iff_forall_component_not_iso_completeGraph_fin2`,
  `SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_three_le_degree_add`,
  `SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_two_le_max_degree`,
  `SimpleGraph.hasNoIsolatedEdge_tfae`, `SimpleGraph.Connected.hasNoIsolatedEdge_iff`,
  `SimpleGraph.Connected.hasNoIsolatedEdge_of_three_le_card`,
  `SimpleGraph.hasNoIsolatedEdge_of_edgeSet_empty`, `SimpleGraph.hasNoIsolatedEdge_bot`.
- **Path witness**: `SimpleGraph.hasNoIsolatedEdge_pathGraph_three` and
  `SimpleGraph.hasVertexColoringWeighting_pathGraph_three_one`.

## References

* Ralph Keusch, *A solution to the 1-2-3 conjecture*, arXiv:2303.02611 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced-Weight Bridges and `IsKWeighting` Helpers -/

section BridgesAndKWeighting

variable {V M : Type*} {G : SimpleGraph V}

/-- On finite graphs with decidable adjacency, `SimpleGraph.inducedWeight` coincides with
`SimpleGraph.EdgeLabeling.weightedDegree`. -/
theorem inducedWeight_eq_weightedDegree [AddCommMonoid M] [Fintype V] [DecidableRel G.Adj]
    (ω : G.EdgeLabeling M) (v : V) :
    G.inducedWeight ω v = ω.weightedDegree v := by
  rw [inducedWeight_eq_sum_neighborFinset, EdgeLabeling.weightedDegree_def]
  rfl

/-- Characterization of `SimpleGraph.HasVertexColoringWeighting` directly in terms of
`SimpleGraph.inducedWeight` without requiring a `[DecidableRel G.Adj]` instance. -/
theorem hasVertexColoringWeighting_iff_inducedWeight [Finite V] {k : ℕ} :
    G.HasVertexColoringWeighting k ↔
      ∃ ω : G.EdgeLabeling ℕ,
        ω.IsKWeighting k ∧ ∀ ⦃u v : V⦄, G.Adj u v → G.inducedWeight ω u ≠ G.inducedWeight ω v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [hasVertexColoringWeighting_iff]
  refine exists_congr fun ω ↦ and_congr Iff.rfl ?_
  simp only [EdgeLabeling.isVertexColoring_iff, inducedWeight_eq_weightedDegree]

/-- The induced weight of a constant edge labeling `fun _ ↦ c` at `v` equals `G.degree v • c`. -/
theorem inducedWeight_const_nsmul [AddCommMonoid M] [Finite G.edgeSet] (c : M) (v : V)
    [Fintype (G.neighborSet v)] :
    G.inducedWeight (fun _ ↦ c) v = G.degree v • c := by
  rw [inducedWeight_eq_sum_neighborFinset (f := (fun _ ↦ c : G.EdgeLabeling M))]
  simp [Finset.sum_const, G.card_neighborFinset_eq_degree]

/-- The induced weight of a constant `ℕ`-edge labeling `fun _ ↦ c` at `v` equals
`c * G.degree v`. -/
theorem inducedWeight_const [Finite G.edgeSet] (c : ℕ) (v : V) [Fintype (G.neighborSet v)] :
    G.inducedWeight (fun _ ↦ c : G.EdgeLabeling ℕ) v = c * G.degree v := by
  rw [inducedWeight_const_nsmul, smul_eq_mul, mul_comm]

/-- Every edge weight of a `k`-edge-weighting is strictly positive. -/
lemma EdgeLabeling.IsKWeighting.pos {k : ℕ} {ω : G.EdgeLabeling ℕ}
    (hω : ω.IsKWeighting k) (e : G.edgeSet) : 0 < ω e :=
  hω.one_le e

/-- A constant edge weighting `fun _ ↦ c` is a `k`-edge-weighting when `1 ≤ c ≤ k`. -/
theorem EdgeLabeling.isKWeighting_const {c k : ℕ} (hc1 : 1 ≤ c) (hck : c ≤ k) :
    EdgeLabeling.IsKWeighting (G := G) (fun _ ↦ c) k :=
  fun _ ↦ ⟨hc1, hck⟩

/-- Any `ℕ`-edge labeling is a `k`-edge-weighting when `G.edgeSet = ∅`. -/
theorem EdgeLabeling.isKWeighting_of_edgeSet_empty (he : G.edgeSet = ∅) (k : ℕ)
    (ω : G.EdgeLabeling ℕ) : ω.IsKWeighting k := fun ⟨_, hemem⟩ ↦
  False.elim (by rw [he] at hemem; exact hemem)

/-- Every `ℕ`-edge labeling of the edgeless graph `⊥` is a `k`-edge-weighting. -/
theorem EdgeLabeling.isKWeighting_bot (k : ℕ) (ω : (⊥ : SimpleGraph V).EdgeLabeling ℕ) :
    ω.IsKWeighting k :=
  EdgeLabeling.isKWeighting_of_edgeSet_empty edgeSet_bot k ω

/-- Every finite edgeless graph (`G.edgeSet = ∅`) admits a vertex-coloring `k`-edge-weighting for
all `k : ℕ`. -/
theorem hasVertexColoringWeighting_of_edgeSet_empty [Finite V] (he : G.edgeSet = ∅) (k : ℕ) :
    G.HasVertexColoringWeighting k :=
  hasVertexColoringWeighting_iff_inducedWeight.mpr
    ⟨fun _ ↦ 0, EdgeLabeling.isKWeighting_of_edgeSet_empty he k _, fun u v huv ↦ by
      have : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr huv
      rw [he] at this
      exact False.elim this⟩

end BridgesAndKWeighting

/-! ### 2. Additional Characterizations of `HasNoIsolatedEdge` -/

section NoIsolatedEdgeCharacterizations

variable {V : Type*} {G : SimpleGraph V}

private lemma adj_of_supp_eq_pair {C : G.ConnectedComponent} {u v : V} (huv : u ≠ v)
    (hC : C.supp = {u, v}) : G.Adj u v := by
  have huC : u ∈ C.supp := hC ▸ Set.mem_insert u {v}
  have hvC : v ∈ C.supp := hC ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  obtain ⟨p⟩ := C.reachable_of_mem_supp huC hvC
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ huw _ =>
    have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp huC huw
    rw [hC] at hwC
    rcases hwC with rfl | rfl
    · exact absurd rfl huw.ne
    · exact huw

private lemma ncard_supp_eq_two_iff_nonempty_iso_top_fin2 (C : G.ConnectedComponent) :
    C.supp.ncard = 2 ↔ Nonempty (G.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  constructor
  · intro h2
    obtain ⟨u, v, huv, hC⟩ := Set.ncard_eq_two.mp h2
    have huC : u ∈ C.supp := hC ▸ Set.mem_insert u {v}
    have hvC : v ∈ C.supp := hC ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
    have hadj : G.Adj u v := adj_of_supp_eq_pair huv hC
    let e : C.supp ≃ Fin 2 :=
      { toFun := fun x ↦ if x.val = u then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨u, huC⟩ else ⟨v, hvC⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          have hx' : x = u ∨ x = v := by simpa [hC] using hx
          rcases hx' with rfl | rfl
          · simp
          · simp [huv.symm]
        right_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [huv.symm] }
    refine ⟨⟨e, ?_⟩⟩
    intro x y
    change e x ≠ e y ↔ G.Adj x.val y.val
    rw [e.injective.ne_iff]
    constructor
    · intro hxy
      have hx' : x.val = u ∨ x.val = v := by simpa [hC] using x.property
      have hy' : y.val = u ∨ y.val = v := by simpa [hC] using y.property
      have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      rcases hx' with hx | hx <;> rcases hy' with hy | hy
      · exact absurd (hx.trans hy.symm) hne
      · rw [hx, hy]; exact hadj
      · rw [hx, hy]; exact hadj.symm
      · exact absurd (hx.trans hy.symm) hne
    · intro hxy h
      exact hxy.ne (congrArg Subtype.val h)
  · rintro ⟨φ⟩
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ.toEquiv]
    simp

/-- Unconditional `Set.ncard` characterization of `SimpleGraph.HasNoIsolatedEdge` (valid on
arbitrary, possibly infinite, graphs since `Set.ncard` assigns `0 ≠ 2` to infinite components). -/
theorem hasNoIsolatedEdge_iff_forall_component_ncard_ne_two :
    G.HasNoIsolatedEdge ↔ ∀ C : G.ConnectedComponent, C.supp.ncard ≠ 2 := by
  simp only [hasNoIsolatedEdge_iff, ne_eq, ncard_supp_eq_two_iff_nonempty_iso_top_fin2]

/-- On a finite vertex type, `G.HasNoIsolatedEdge` holds if and only if every connected component
has size `1` or at least `3`. -/
theorem hasNoIsolatedEdge_iff_forall_component_one_or_three_le [Finite V] :
    G.HasNoIsolatedEdge ↔ ∀ C : G.ConnectedComponent, C.supp.ncard = 1 ∨ 3 ≤ C.supp.ncard := by
  rw [hasNoIsolatedEdge_iff_forall_component_ncard_ne_two]
  refine ⟨fun h C ↦ ?_, fun h C h2 ↦ ?_⟩
  · have hpos : 0 < C.supp.ncard := C.nonempty_supp.ncard_pos C.supp.toFinite
    have hne : C.supp.ncard ≠ 2 := h C
    omega
  · rcases h C with h1 | h3 <;> omega

/-- Isomorphism characterization using `completeGraph (Fin 2)`. -/
theorem hasNoIsolatedEdge_iff_forall_component_not_iso_completeGraph_fin2 :
    G.HasNoIsolatedEdge ↔
      ∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin 2)) :=
  hasNoIsolatedEdge_iff

private lemma exists_other_adj_iff_three_le_degree_add (G : SimpleGraph V) [G.LocallyFinite]
    {u v : V} (huv : G.Adj u v) :
    ((∃ w, w ≠ v ∧ G.Adj u w) ∨ (∃ w, w ≠ u ∧ G.Adj v w)) ↔ 3 ≤ G.degree u + G.degree v := by
  classical
  have hu_pos : 1 ≤ G.degree u := huv.degree_pos_left
  have hv_pos : 1 ≤ G.degree v := huv.degree_pos_right
  constructor
  · rintro (⟨w, hwv, huw⟩ | ⟨w, hwu, hvw⟩)
    · have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (G.mem_neighborFinset u x).mpr huv
        · rw [Finset.mem_singleton.mp hx]
          exact (G.mem_neighborFinset u w).mpr huw
      have hcard : 2 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact (Finset.card_pair hwv.symm).symm.le.trans (Finset.card_le_card hsub)
      omega
    · have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (G.mem_neighborFinset v x).mpr huv.symm
        · rw [Finset.mem_singleton.mp hx]
          exact (G.mem_neighborFinset v w).mpr hvw
      have hcard : 2 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact (Finset.card_pair hwu.symm).symm.le.trans (Finset.card_le_card hsub)
      omega
  · intro hdeg
    have h2 : 2 ≤ G.degree u ∨ 2 ≤ G.degree v := by omega
    rcases h2 with hu2 | hv2
    · have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have hcard_erase : 1 ≤ ((G.neighborFinset u).erase v).card := by
        have h := Finset.card_erase_add_one hmem
        rw [G.card_neighborFinset_eq_degree] at h
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_erase
      rw [Finset.mem_erase, G.mem_neighborFinset] at hw
      exact Or.inl ⟨w, hw.1, hw.2⟩
    · have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
      have hcard_erase : 1 ≤ ((G.neighborFinset v).erase u).card := by
        have h := Finset.card_erase_add_one hmem
        rw [G.card_neighborFinset_eq_degree] at h
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_erase
      rw [Finset.mem_erase, G.mem_neighborFinset] at hw
      exact Or.inr ⟨w, hw.1, hw.2⟩

/-- Degree-sum characterization on locally finite graphs: `G.HasNoIsolatedEdge` holds if and only
if `3 ≤ G.degree u + G.degree v` for every edge `{u, v}`. -/
theorem hasNoIsolatedEdge_iff_forall_adj_three_le_degree_add [G.LocallyFinite] :
    G.HasNoIsolatedEdge ↔ ∀ ⦃u v : V⦄, G.Adj u v → 3 ≤ G.degree u + G.degree v := by
  rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  exact ⟨fun h u v huv ↦ (exists_other_adj_iff_three_le_degree_add G huv).mp (h u v huv),
    fun h u v huv ↦ (exists_other_adj_iff_three_le_degree_add G huv).mpr (h huv)⟩

/-- Max-degree characterization on locally finite graphs: `G.HasNoIsolatedEdge` holds if and only
if `2 ≤ max (G.degree u) (G.degree v)` for every edge `{u, v}`. -/
theorem hasNoIsolatedEdge_iff_forall_adj_two_le_max_degree [G.LocallyFinite] :
    G.HasNoIsolatedEdge ↔ ∀ ⦃u v : V⦄, G.Adj u v → 2 ≤ max (G.degree u) (G.degree v) := by
  rw [hasNoIsolatedEdge_iff_forall_adj_three_le_degree_add]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have := h huv; omega
  · have := huv.degree_pos_left; have := huv.degree_pos_right; have := h huv; omega

/-- Five-way `TFAE` characterization of `G.HasNoIsolatedEdge` on finite graphs:
no isolated edge, every component has size `1` or `≥ 3`, every edge has a third adjacent vertex,
every edge has degree sum `≥ 3`, and every edge has max degree `≥ 2`. -/
theorem hasNoIsolatedEdge_tfae [Fintype V] [DecidableRel G.Adj] :
    List.TFAE
      [G.HasNoIsolatedEdge,
       ∀ C : G.ConnectedComponent, C.supp.ncard = 1 ∨ 3 ≤ C.supp.ncard,
       ∀ u v : V, G.Adj u v → (∃ w, w ≠ v ∧ G.Adj u w) ∨ (∃ w, w ≠ u ∧ G.Adj v w),
       ∀ ⦃u v : V⦄, G.Adj u v → 3 ≤ G.degree u + G.degree v,
       ∀ ⦃u v : V⦄, G.Adj u v → 2 ≤ max (G.degree u) (G.degree v)] := by
  tfae_have 1 ↔ 2 := hasNoIsolatedEdge_iff_forall_component_one_or_three_le
  tfae_have 1 ↔ 3 := hasNoIsolatedEdge_iff_forall_adj_exists_other_adj G
  tfae_have 1 ↔ 4 := hasNoIsolatedEdge_iff_forall_adj_three_le_degree_add
  tfae_have 1 ↔ 5 := hasNoIsolatedEdge_iff_forall_adj_two_le_max_degree
  tfae_finish

/-- A connected graph has no isolated edge if and only if `Nat.card V ≠ 2`. -/
theorem Connected.hasNoIsolatedEdge_iff (hG : G.Connected) :
    G.HasNoIsolatedEdge ↔ Nat.card V ≠ 2 := by
  rw [hasNoIsolatedEdge_iff_forall_component_ncard_ne_two]
  have _ : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  have _ : Nonempty G.ConnectedComponent := nonempty_connectedComponent_iff.mpr hG.nonempty
  have hsupp : ∀ C : G.ConnectedComponent, C.supp = Set.univ := fun C ↦ by
    ext v
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  refine ⟨fun h ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨C⟩ := ‹Nonempty G.ConnectedComponent›
    have hnc := h C
    rwa [hsupp C, Set.ncard_univ] at hnc
  · rwa [hsupp C, Set.ncard_univ]

/-- Any connected graph on at least `3` vertices (`3 ≤ Nat.card V`) has no isolated edge. -/
theorem Connected.hasNoIsolatedEdge_of_three_le_card (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) : G.HasNoIsolatedEdge :=
  hG.hasNoIsolatedEdge_iff.mpr (by omega)

/-- Any graph with empty edge set (`G.edgeSet = ∅`) has no isolated edge. -/
theorem hasNoIsolatedEdge_of_edgeSet_empty (he : G.edgeSet = ∅) : G.HasNoIsolatedEdge := by
  rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  intro u v huv
  have : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr huv
  rw [he] at this
  exact False.elim this

/-- The edgeless graph `⊥` has no isolated edge. -/
theorem hasNoIsolatedEdge_bot : (⊥ : SimpleGraph V).HasNoIsolatedEdge :=
  hasNoIsolatedEdge_of_edgeSet_empty edgeSet_bot

end NoIsolatedEdgeCharacterizations

/-! ### 3. Concrete Path Witness -/

section PathWitness

/-- The `3`-vertex path `P₃ = pathGraph 3` has no isolated edge. -/
theorem hasNoIsolatedEdge_pathGraph_three : (pathGraph 3).HasNoIsolatedEdge :=
  (connected_pathGraph_add_one 2).hasNoIsolatedEdge_of_three_le_card (by simp)

/-- `P₃ = pathGraph 3` admits a vertex-coloring `1`-edge-weighting (and hence a vertex-coloring
`k`-edge-weighting for every `1 ≤ k`). -/
theorem hasVertexColoringWeighting_pathGraph_three_one :
    (pathGraph 3).HasVertexColoringWeighting 1 := by
  rw [hasVertexColoringWeighting_iff_inducedWeight]
  refine ⟨fun _ ↦ 1, EdgeLabeling.isKWeighting_const le_rfl le_rfl, fun u v huv ↦ ?_⟩
  rw [inducedWeight_const, inducedWeight_const, one_mul, one_mul]
  fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

end PathWitness

end SimpleGraph
