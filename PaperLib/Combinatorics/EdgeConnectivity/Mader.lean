module

public import Mathlib.Data.Rat.Init
public import TauCeti.Combinatorics.Network.MinimumCut.Graph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Local and Upper Edge Connectivity, Cut-Tree Bridges, and Mader's Theorem

This module develops local edge reachability `SimpleGraph.edgeReachability`, upper edge
connectivity `SimpleGraph.upperEdgeConnectivity`, their bridges to Layer 2 multigraph edge
reachability and Gomory–Hu cut trees, the degree-deficiency sum `SimpleGraph.degreeDeficiencySum`,
and Mader's theorem bounding the number of edges of a graph with bounded upper edge connectivity,
together with concrete separation and sharpness witnesses.

## Main declarations

* `SimpleGraph.edgeReachability`: local edge connectivity `λ(u, v) : ℕ∞` between two vertices `u`
  and `v`, defined as the supremum of natural thresholds `k` at which `u` and `v` are
  `k`-edge-reachable.
* `SimpleGraph.edgeReachability_def`: definitional expansion of `SimpleGraph.edgeReachability`.
* `SimpleGraph.upperEdgeConnectivity`: upper edge connectivity `λ⁺(G) : ℕ∞`, the supremum of
  `G.edgeReachability u v` over all pairs of distinct vertices `u ≠ v`.
* `SimpleGraph.upperEdgeConnectivity_def`,
  `SimpleGraph.upperEdgeConnectivity_eq_zero_of_subsingleton`,
  `SimpleGraph.edgeReachability_le_upperEdgeConnectivity`,
  `SimpleGraph.le_upperEdgeConnectivity_iff_exists_isEdgeReachable`,
  `SimpleGraph.le_upperEdgeConnectivity_iff_exists_isEdgeReachable_of_nontrivial`,
  `SimpleGraph.upperEdgeConnectivity_le_maxDegree`,
  `SimpleGraph.edgeConnectivity_le_upperEdgeConnectivity`,
  `SimpleGraph.upperEdgeConnectivity_mono`, `SimpleGraph.Iso.upperEdgeConnectivity_eq`,
  `SimpleGraph.upperEdgeConnectivity_top`, `SimpleGraph.upperEdgeConnectivity_bot`: core API,
  monotonicity, isomorphism invariance, and extremal evaluations.
* `SimpleGraph.unitPairCapacity`, `SimpleGraph.unitPairCapacity_def`,
  `SimpleGraph.edgeCutCapacity_one_ofSimpleGraph_eq_pairCutCapacity`,
  `SimpleGraph.edgeReachability_eq_pairMinimumValue`,
  `SimpleGraph.edgeReachability_le_iff_pairMinimumValue_le`,
  `SimpleGraph.exists_cutTree_edgeReachability`: bridge from `SimpleGraph.edgeReachability` to
  `TauCeti.TerminalCut.pairMinimumValue` and Gomory–Hu cut trees (`TauCeti.TerminalCut.IsCutTree`).
* `SimpleGraph.degreeDeficiencySum`, `SimpleGraph.degreeDeficiencySum_def`,
  `SimpleGraph.degreeDeficiencySum_eq_sum_filter`, `SimpleGraph.degreeDeficiencySum_zero`,
  `SimpleGraph.add_degreeDeficiencySum_eq_sum_max`: the degree-deficiency sum
  `σ_k(G) = ∑_{d(x) ≤ k} (k - d(x))` and its identity `2 |E(G)| + σ_k(G) = ∑_x max(k, d(x))`.
* `SimpleGraph.sum_max_degree_le_of_upperEdgeConnectivity_le`,
  `SimpleGraph.le_upperEdgeConnectivity_of_degreeDeficiencySum`,
  `SimpleGraph.le_upperEdgeConnectivity_of_mul_lt_two_mul_card_edgeFinset`,
  `SimpleGraph.le_upperEdgeConnectivity_of_degreeDeficiencySum_rat`: Mader's theorem in
  contrapositive, integer, edge-only, and rational (`ℚ`) forms.
* `SimpleGraph.upperEdgeConnectivity_top_fin_four`,
  `SimpleGraph.upperEdgeConnectivity_cycleGraph_four`,
  `SimpleGraph.edgeConnectivity_pathGraph_three`,
  `SimpleGraph.upperEdgeConnectivity_pathGraph_three`,
  `SimpleGraph.upperEdgeConnectivity_bot_fin_three`, `SimpleGraph.chordedCycleFourGraph`,
  `SimpleGraph.mader_sharpness_cycleGraph_four_and_chordedCycleFourGraph`: non-vacuity and
  sharpness witnesses.
-/

@[expose] public section

open Finset TauCeti

namespace SimpleGraph

/-! ### Local edge reachability -/

section EdgeReachability

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Definitional expansion of `SimpleGraph.edgeReachability`. -/
theorem edgeReachability_def (G : SimpleGraph V) (u v : V) :
    G.edgeReachability u v = ⨆ (k : ℕ) (_ : G.IsEdgeReachable k u v), (k : ℕ∞) :=
  le_antisymm (edgeReachability_le_iff.mpr fun k hk ↦ le_iSup₂_of_le k hk le_rfl)
    (iSup₂_le fun _ hk ↦ isEdgeReachable_iff_le_edgeReachability.mp hk)

end EdgeReachability

/-! ### Upper edge connectivity -/

section UpperEdgeConnectivity

variable {V W : Type*} {G H : SimpleGraph V}

variable (G) in
/-- The upper edge connectivity `λ⁺(G)` of a simple graph `G`: the supremum in `ℕ∞` of the local
edge reachabilities `G.edgeReachability u v` over all pairs of distinct vertices `u ≠ v`. On a
subsingleton vertex type it is `0`. -/
noncomputable def upperEdgeConnectivity : ℕ∞ :=
  ⨆ (u : V) (v : V) (_ : u ≠ v), G.edgeReachability u v

/-- Definitional expansion of `SimpleGraph.upperEdgeConnectivity`. -/
theorem upperEdgeConnectivity_def (G : SimpleGraph V) :
    G.upperEdgeConnectivity = ⨆ (u : V) (v : V) (_ : u ≠ v), G.edgeReachability u v := rfl

/-- On a subsingleton vertex type, upper edge connectivity is `0`. -/
@[simp, grind =]
theorem upperEdgeConnectivity_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.upperEdgeConnectivity = 0 :=
  le_antisymm (iSup₂_le fun u v ↦ iSup_le fun hne ↦ absurd (Subsingleton.elim u v) hne) bot_le

/-- Local edge reachability between distinct vertices is at most upper edge connectivity. -/
theorem edgeReachability_le_upperEdgeConnectivity {u v : V} (hne : u ≠ v) :
    G.edgeReachability u v ≤ G.upperEdgeConnectivity :=
  le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le hne le_rfl))

/-- For a positive natural threshold `k` on a finite vertex type, `k ≤ G.upperEdgeConnectivity`
holds if and only if some pair of distinct vertices is `k`-edge-reachable. -/
theorem le_upperEdgeConnectivity_iff_exists_isEdgeReachable [Finite V] {k : ℕ} (hk : 0 < k) :
    (k : ℕ∞) ≤ G.upperEdgeConnectivity ↔ ∃ u v : V, u ≠ v ∧ G.IsEdgeReachable k u v := by
  have := Fintype.ofFinite V
  constructor
  · intro hle
    have hlt : ((k - 1 : ℕ) : ℕ∞) < G.upperEdgeConnectivity :=
      lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hk Nat.one_pos) hle
    rw [upperEdgeConnectivity_def] at hlt
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hlt
    obtain ⟨v, hv⟩ := lt_iSup_iff.mp hu
    obtain ⟨hne, huv⟩ := lt_iSup_iff.mp hv
    refine ⟨u, v, hne, isEdgeReachable_iff_le_edgeReachability.mpr ?_⟩
    have hle' : ((k - 1 : ℕ) : ℕ∞) + 1 ≤ G.edgeReachability u v := Order.add_one_le_of_lt huv
    rwa [show ((k - 1 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) by exact_mod_cast Nat.sub_add_cancel hk] at hle'
  · rintro ⟨u, v, hne, hreach⟩
    exact (isEdgeReachable_iff_le_edgeReachability.mp hreach).trans
      (edgeReachability_le_upperEdgeConnectivity hne)

/-- On a finite nontrivial vertex type, `k ≤ G.upperEdgeConnectivity` holds for any natural `k`
if and only if some pair of distinct vertices is `k`-edge-reachable. -/
theorem le_upperEdgeConnectivity_iff_exists_isEdgeReachable_of_nontrivial [Finite V] [Nontrivial V]
    (k : ℕ) :
    (k : ℕ∞) ≤ G.upperEdgeConnectivity ↔ ∃ u v : V, u ≠ v ∧ G.IsEdgeReachable k u v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨u, v, hne⟩ := exists_pair_ne V
    exact ⟨fun _ ↦ ⟨u, v, hne, .zero⟩, fun _ ↦ bot_le⟩
  · exact le_upperEdgeConnectivity_iff_exists_isEdgeReachable hk

/-- Upper edge connectivity is at most the maximum degree. -/
theorem upperEdgeConnectivity_le_maxDegree [Fintype V] [DecidableRel G.Adj] :
    G.upperEdgeConnectivity ≤ G.maxDegree :=
  iSup₂_le fun u _ ↦ iSup_le fun hne ↦
    (edgeReachability_le_degree hne).trans (Nat.cast_le.mpr (G.degree_le_maxDegree u))

/-- On a nontrivial vertex type, global edge connectivity is at most upper edge connectivity:
`λ(G) ≤ λ⁺(G)`. -/
theorem edgeConnectivity_le_upperEdgeConnectivity [Nontrivial V] (G : SimpleGraph V) :
    G.edgeConnectivity ≤ G.upperEdgeConnectivity := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  exact (G.edgeConnectivity_le_edgeReachability u v).trans
    (edgeReachability_le_upperEdgeConnectivity hne)

/-- Upper edge connectivity is monotone in the graph. -/
@[gcongr]
theorem upperEdgeConnectivity_mono (hGH : G ≤ H) :
    G.upperEdgeConnectivity ≤ H.upperEdgeConnectivity :=
  iSup₂_mono fun u v ↦ iSup_mono fun _ ↦ edgeReachability_mono hGH u v

/-- Graph isomorphisms preserve upper edge connectivity. -/
theorem Iso.upperEdgeConnectivity_eq {H : SimpleGraph W} (e : G ≃g H) :
    H.upperEdgeConnectivity = G.upperEdgeConnectivity := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
    have heq := e.edgeReachability_eq (e.symm x) (e.symm y)
    simp only [RelIso.apply_symm_apply] at heq
    rw [heq]
    exact edgeReachability_le_upperEdgeConnectivity (fun h ↦ hxy (e.symm.injective h))
  · refine iSup₂_le fun u v ↦ iSup_le fun huv ↦ ?_
    rw [← e.edgeReachability_eq u v]
    exact edgeReachability_le_upperEdgeConnectivity (fun h ↦ huv (e.injective h))

/-- The complete graph on a finite nontrivial vertex type has upper edge connectivity `|V| - 1`. -/
@[simp]
theorem upperEdgeConnectivity_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).upperEdgeConnectivity = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm (upperEdgeConnectivity_le_maxDegree.trans (by simp)) ?_
  calc
    ((Fintype.card V - 1 : ℕ) : ℕ∞) = (⊤ : SimpleGraph V).vertexConnectivity := by
      rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card, ENat.natCast_sub, Nat.cast_one]
    _ ≤ (⊤ : SimpleGraph V).edgeConnectivity := vertexConnectivity_le_edgeConnectivity
    _ ≤ (⊤ : SimpleGraph V).upperEdgeConnectivity := edgeConnectivity_le_upperEdgeConnectivity ⊤

/-- The edgeless graph `⊥` has upper edge connectivity `0`. -/
@[simp]
theorem upperEdgeConnectivity_bot [Finite V] :
    (⊥ : SimpleGraph V).upperEdgeConnectivity = 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact upperEdgeConnectivity_eq_zero_of_subsingleton ⊥
  · have := Fintype.ofFinite V
    classical
    exact le_antisymm (upperEdgeConnectivity_le_maxDegree.trans (by simp)) bot_le

end UpperEdgeConnectivity

/-! ### Cut-capacity and Gomory–Hu cut-tree bridges -/

section CutTreeBridge

variable {V : Type*} (G : SimpleGraph V)

/-- The unit pair-capacity function on unordered vertex pairs associated to a simple graph `G`:
it assigns `1` to edges of `G` and `0` to non-edges. -/
noncomputable def unitPairCapacity (p : Sym2 V) : ℕ :=
  by classical exact if p ∈ G.edgeSet then 1 else 0

/-- Definitional formula for `SimpleGraph.unitPairCapacity`. -/
theorem unitPairCapacity_def (p : Sym2 V) [Decidable (p ∈ G.edgeSet)] :
    G.unitPairCapacity p = if p ∈ G.edgeSet then 1 else 0 := by
  classical
  unfold unitPairCapacity
  split_ifs <;> rfl

/-- `SimpleGraph.unitPairCapacity` equals `1` on edges of `G`. -/
@[simp]
theorem unitPairCapacity_of_mem {p : Sym2 V} (hp : p ∈ G.edgeSet) :
    G.unitPairCapacity p = 1 := by
  classical
  simp [unitPairCapacity_def, hp]

/-- `SimpleGraph.unitPairCapacity` equals `0` off edges of `G`. -/
@[simp]
theorem unitPairCapacity_of_notMem {p : Sym2 V} (hp : p ∉ G.edgeSet) :
    G.unitPairCapacity p = 0 := by
  classical
  simp [unitPairCapacity_def, hp]

/-- `SimpleGraph.unitPairCapacity` evaluated on `s(u, v)` is `1` if `G.Adj u v` and `0`
otherwise. -/
theorem unitPairCapacity_mk [DecidableRel G.Adj] (u v : V) :
    G.unitPairCapacity s(u, v) = if G.Adj u v then 1 else 0 := by
  by_cases h : G.Adj u v <;> simp [mem_edgeSet, h]

private theorem ofSimpleGraphCapacity_unitPairCapacity :
    G.ofSimpleGraphCapacity G.unitPairCapacity = fun _ ↦ (1 : ℕ) := by
  funext e
  rw [ofSimpleGraphCapacity_apply, unitPairCapacity_of_mem G]
  simpa [Graph.edgeSet_ofSimpleGraph] using e.property

/-- The multigraph unit-capacity cut function of `Graph.ofSimpleGraph G` agrees with
`TauCeti.pairCutCapacity G.unitPairCapacity`. -/
theorem edgeCutCapacity_one_ofSimpleGraph_eq_pairCutCapacity [Fintype V] (S : Finset V) :
    (Graph.ofSimpleGraph G).edgeCutCapacity (fun _ ↦ (1 : ℕ)) (G.toOfSimpleGraphFinset S) =
      TauCeti.pairCutCapacity G.unitPairCapacity S := by
  rw [← G.ofSimpleGraphCapacity_unitPairCapacity]
  exact G.edgeCutCapacity_eq_pairCutCapacity G.unitPairCapacity
    (fun _ _ hp ↦ G.unitPairCapacity_of_notMem hp) S

/-- For distinct vertices of a finite simple graph, local edge reachability equals the minimum
unit pair-cut value between them, viewed in `ℕ∞`. -/
theorem edgeReachability_eq_pairMinimumValue [Fintype V] {u v : V} (hne : u ≠ v) :
    G.edgeReachability u v =
      ((TauCeti.TerminalCut.pairMinimumValue
        (TauCeti.pairCutCapacity G.unitPairCapacity) u v : ℕ) : ℕ∞) := by
  let eV : V ≃ (Graph.ofSimpleGraph G).vertexSet := G.ofSimpleGraphVertexEquiv
  have hfg : ∀ S : Finset V,
      (Graph.ofSimpleGraph G).edgeCutCapacity (fun _ ↦ (1 : ℕ)) (S.map eV.toEmbedding) =
        TauCeti.pairCutCapacity G.unitPairCapacity S := by
    intro S
    rw [← G.toOfSimpleGraphFinset_eq_map S]
    exact G.edgeCutCapacity_one_ofSimpleGraph_eq_pairCutCapacity S
  have hne' : eV u ≠ eV v := eV.injective.ne hne
  have hmin :
      TauCeti.TerminalCut.pairMinimumValue
          ((Graph.ofSimpleGraph G).edgeCutCapacity fun _ ↦ (1 : ℕ)) (eV u) (eV v) =
        TauCeti.TerminalCut.pairMinimumValue
          (TauCeti.pairCutCapacity G.unitPairCapacity) u v := by
    rw [TauCeti.TerminalCut.pairMinimumValue_of_ne _ hne',
      TauCeti.TerminalCut.pairMinimumValue_of_ne _ hne]
    simpa [eV] using TauCeti.TerminalCut.minimumValue_map eV hfg (A := {u}) (B := {v})
      (Finset.disjoint_singleton.mpr hne)
  rw [← Graph.edgeReachability_ofSimpleGraph G u v]
  have hgraph := (Graph.ofSimpleGraph G).edgeReachability_eq_pairMinimumValue
    (s := eV u) (t := eV v) hne'
  rw [G.ofSimpleGraphVertexEquiv_apply_val, G.ofSimpleGraphVertexEquiv_apply_val] at hgraph
  rw [hgraph, hmin]

/-- For a finite simple graph, local edge reachability between distinct vertices is at most `k`
if and only if their unit pair-cut minimum value is at most `k`. -/
theorem edgeReachability_le_iff_pairMinimumValue_le [Fintype V] {u v : V} (hne : u ≠ v) (k : ℕ) :
    G.edgeReachability u v ≤ k ↔
      TauCeti.TerminalCut.pairMinimumValue
        (TauCeti.pairCutCapacity G.unitPairCapacity) u v ≤ k := by
  rw [G.edgeReachability_eq_pairMinimumValue hne, Nat.cast_le]

/-- Every finite simple graph on a nonempty vertex type admits a Gomory–Hu cut tree `(T, w)`
whose edge weights record local edge reachability: for every `a ≠ b`, `w s(a, b)` equals the
minimum unit cut value `(G.edgeReachability a b).toNat`, and deleting any tree edge `s(a, b)`
leaves a minimum `a`–`b` cut `T.edgeSide a b` of capacity `w s(a, b)`. -/
theorem exists_cutTree_edgeReachability [Fintype V] [Nonempty V] :
    ∃ (T : SimpleGraph V) (w : Sym2 V → ℕ),
      TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity G.unitPairCapacity) T w ∧
      (∀ ⦃a b : V⦄, T.Adj a b →
        (w s(a, b) : ℕ∞) = G.edgeReachability a b ∧
        TauCeti.pairCutCapacity G.unitPairCapacity (T.edgeSide a b) = w s(a, b)) := by
  obtain ⟨T, w, hT⟩ := TauCeti.TerminalCut.exists_isCutTree_pairCutCapacity G.unitPairCapacity
    (fun _ _ _ ↦ Nat.zero_le _)
  refine ⟨T, w, hT, fun a b hab ↦ ⟨?_, hT.apply_edgeSide hab⟩⟩
  rw [hT.weight_eq hab, ← G.edgeReachability_eq_pairMinimumValue hab.ne]

end CutTreeBridge

/-! ### Degree-deficiency sum -/

section DegreeDeficiency

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The `k`-degree-deficiency sum of a finite simple graph `G`:
`σ_k(G) = ∑_{x ∈ V, d(x) ≤ k} (k - d(x))`. -/
def degreeDeficiencySum (k : ℕ) : ℕ :=
  ∑ x : V, if G.degree x ≤ k then k - G.degree x else 0

/-- Definitional expansion of `SimpleGraph.degreeDeficiencySum`. -/
theorem degreeDeficiencySum_def (k : ℕ) :
    G.degreeDeficiencySum k = ∑ x : V, if G.degree x ≤ k then k - G.degree x else 0 := rfl

/-- `SimpleGraph.degreeDeficiencySum` equals the sum of `k - G.degree x` filtered to vertices of
degree at most `k`. -/
theorem degreeDeficiencySum_eq_sum_filter (k : ℕ) :
    G.degreeDeficiencySum k = ∑ x ∈ Finset.univ.filter (fun x : V ↦ G.degree x ≤ k),
      (k - G.degree x) := by
  rw [degreeDeficiencySum_def, Finset.sum_filter]

/-- Adding the `k`-degree-deficiency sum to twice the number of edges gives the sum of
`max k (G.degree x)` over all vertices:
`2 * #G.edgeFinset + G.degreeDeficiencySum k = ∑ x : V, max k (G.degree x)`. -/
theorem add_degreeDeficiencySum_eq_sum_max (k : ℕ) :
    2 * #G.edgeFinset + G.degreeDeficiencySum k = ∑ x : V, max k (G.degree x) := by
  rw [← G.sum_degrees_eq_twice_card_edges, degreeDeficiencySum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : G.degree x ≤ k
  · simp only [h, ↓reduceIte, max_eq_left h]
    omega
  · simp only [h, ↓reduceIte, add_zero, max_eq_right (le_of_not_ge h)]

/-- The `0`-degree-deficiency sum of any finite simple graph vanishes. -/
@[simp, grind =]
theorem degreeDeficiencySum_zero : G.degreeDeficiencySum 0 = 0 := by
  simp [degreeDeficiencySum_def]

end DegreeDeficiency

/-! ### Mader's theorem -/

section MaderHelpers

private theorem finset_inter_union_sdiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    s ∩ t ∪ s \ t = s := by
  rw [Finset.union_comm, Finset.sdiff_union_inter]

private theorem card_eq_card_erase_add_ite {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    #s = #(s.erase a) + if a ∈ s then 1 else 0 := by
  by_cases h : a ∈ s
  · simp only [h, ↓reduceIte]
    exact (Finset.card_erase_add_one h).symm
  · simp only [h, ↓reduceIte, Finset.erase_eq_of_notMem h, add_zero]

private theorem pairCutCapacity_unitPairCapacity_eq_sum_deg_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    TauCeti.pairCutCapacity G.unitPairCapacity A =
      ∑ x ∈ A, #(G.neighborFinset x ∩ Aᶜ) := by
  classical
  have h1 :
      TauCeti.pairCutCapacity G.unitPairCapacity A =
        #((Finset.univ : Finset (Sym2 V)).filter
          (fun p : Sym2 V ↦ p ∈ G.edgeSet ∧ p.Crosses (A : Set V))) := by
    rw [TauCeti.pairCutCapacity_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hc : p.Crosses (A : Set V)
    · by_cases he : p ∈ G.edgeSet <;> simp [hc, he]
    · simp [hc]
  have h2 :
      #((Finset.univ : Finset (Sym2 V)).filter
          (fun p : Sym2 V ↦ p ∈ G.edgeSet ∧ p.Crosses (A : Set V))) =
        #(A.biUnion fun x ↦ (G.neighborFinset x ∩ Aᶜ).image fun y ↦ (x, y)) := by
    symm
    refine Finset.card_bij (fun (p : V × V) _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
        Finset.mem_compl] at hp
      obtain ⟨x, hxA, y, ⟨hxy, hyA⟩, rfl⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSet, Sym2.crosses_mk_iff,
        Finset.mem_coe]
      exact ⟨hxy, .inl ⟨hxA, hyA⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
        Finset.mem_compl] at hp₁ hp₂
      obtain ⟨x₁, hx₁A, y₁, ⟨_, _⟩, rfl⟩ := hp₁
      obtain ⟨x₂, _, y₂, ⟨_, hy₂A⟩, rfl⟩ := hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hx₁A hy₂A
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨heG, hcross⟩ := he
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeSet] at heG
        rw [Sym2.crosses_mk_iff, Finset.mem_coe, Finset.mem_coe] at hcross
        rcases hcross with ⟨hxA, hyA⟩ | ⟨hyA, hxA⟩
        · exact ⟨(x, y), by
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
              Finset.mem_compl]
            exact ⟨x, hxA, y, ⟨heG, hyA⟩, rfl⟩, rfl⟩
        · exact ⟨(y, x), by
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_neighborFinset,
              Finset.mem_compl]
            exact ⟨y, hyA, x, ⟨heG.symm, hxA⟩, rfl⟩, Sym2.eq_swap⟩
  have h3 :
      #(A.biUnion fun x ↦ (G.neighborFinset x ∩ Aᶜ).image fun y ↦ (x, y)) =
        ∑ x ∈ A, #(G.neighborFinset x ∩ Aᶜ) := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [h1, h2, h3]

private theorem pairCutCapacity_unitPairCapacity_eq_sum_compl_deg
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    TauCeti.pairCutCapacity G.unitPairCapacity A =
      ∑ y ∈ Aᶜ, #(G.neighborFinset y ∩ A) := by
  rw [← TauCeti.pairCutCapacity_compl, pairCutCapacity_unitPairCapacity_eq_sum_deg_compl,
    compl_compl]

private theorem degree_eq_card_inter_add_card_inter_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (A : Finset V) :
    G.degree x = #(G.neighborFinset x ∩ A) + #(G.neighborFinset x ∩ Aᶜ) := by
  have hunion : G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ Aᶜ = G.neighborFinset x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hdisj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset x ∩ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hy₂).2) (Finset.mem_inter.mp hy₁).2
  calc
    G.degree x = #(G.neighborFinset x) := (G.card_neighborFinset_eq_degree x).symm
    _ = #(G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ Aᶜ) := congrArg Finset.card hunion.symm
    _ = #(G.neighborFinset x ∩ A) + #(G.neighborFinset x ∩ Aᶜ) :=
      Finset.card_union_of_disjoint hdisj

private theorem card_neighborFinset_inter_le_card_sub_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {x : V} (hx : x ∈ A) :
    #(G.neighborFinset x ∩ A) ≤ #A - 1 := by
  have hsub : G.neighborFinset x ∩ A ⊆ A.erase x := by
    intro y hy
    obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ G.notMem_neighborFinset_self x (hEq ▸ hyN), hyA⟩
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx)

/-- The simple graph obtained from `G` by contracting `A` to `none : Option (Aᶜ : Finset V)`,
preserving edges inside `Aᶜ` and joining `none` to `some y` iff `y` has a neighbor in `A`. -/
private def contractSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    SimpleGraph (Option (Aᶜ : Finset V)) where
  Adj p q :=
    match p, q with
    | none, none => False
    | none, some y => ∃ x ∈ A, G.Adj x y.val
    | some y, none => ∃ x ∈ A, G.Adj y.val x
    | some y₁, some y₂ => G.Adj y₁.val y₂.val
  symm := ⟨fun p q h ↦ by
    cases p <;> cases q
    · exact h
    · obtain ⟨x, hxA, hxy⟩ := h; exact ⟨x, hxA, hxy.symm⟩
    · obtain ⟨x, hxA, hyx⟩ := h; exact ⟨x, hxA, hyx.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun p ↦ by
    cases p with
    | none => exact id
    | some y => exact G.loopless.irrefl y.val⟩

private theorem contractSet_adj_none_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) : ¬ (contractSet G A).Adj none none := id

private theorem contractSet_adj_none_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (y : (Aᶜ : Finset V)) :
    (contractSet G A).Adj none (some y) ↔ ∃ x ∈ A, G.Adj x y.val := Iff.rfl

private theorem contractSet_adj_some_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (y : (Aᶜ : Finset V)) :
    (contractSet G A).Adj (some y) none ↔ ∃ x ∈ A, G.Adj y.val x := Iff.rfl

private theorem contractSet_adj_some_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (y₁ y₂ : (Aᶜ : Finset V)) :
    (contractSet G A).Adj (some y₁) (some y₂) ↔ G.Adj y₁.val y₂.val := Iff.rfl

private theorem degree_contractSet_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (contractSet G A).Adj] :
    (contractSet G A).degree none = #(Aᶜ.filter fun y ↦ ∃ x ∈ A, G.Adj x y) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (p : Option (Aᶜ : Finset V)) hp ↦
    match p, hp with
    | some y, _ => y.val
    | none, hp => absurd ((mem_neighborFinset _ _ _).mp hp) (contractSet_adj_none_none G A))
    ?_ ?_ ?_
  · intro p hp
    cases p with
    | none => exact absurd ((mem_neighborFinset _ _ _).mp hp) (contractSet_adj_none_none G A)
    | some y =>
      exact Finset.mem_filter.mpr ⟨y.property,
        (contractSet_adj_none_some G A y).mp ((mem_neighborFinset _ _ _).mp hp)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    cases p₁ with
    | none => exact absurd ((mem_neighborFinset _ _ _).mp hp₁) (contractSet_adj_none_none G A)
    | some y₁ =>
      cases p₂ with
      | none => exact absurd ((mem_neighborFinset _ _ _).mp hp₂) (contractSet_adj_none_none G A)
      | some y₂ => exact congrArg some (Subtype.ext heq)
  · intro y hy
    obtain ⟨hyc, hex⟩ := Finset.mem_filter.mp hy
    exact ⟨some ⟨y, hyc⟩,
      (mem_neighborFinset _ _ _).mpr ((contractSet_adj_none_some G A ⟨y, hyc⟩).mpr hex), rfl⟩

private theorem degree_contractSet_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (contractSet G A).Adj] (y : (Aᶜ : Finset V)) :
    (contractSet G A).degree (some y) =
      #(G.neighborFinset y.val ∩ Aᶜ) + if ∃ x ∈ A, G.Adj x y.val then 1 else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let N := (contractSet G A).neighborFinset (some y)
  have hmem_none : none ∈ N ↔ ∃ x ∈ A, G.Adj x y.val := by
    rw [mem_neighborFinset, contractSet_adj_some_none]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ G.adj_comm y.val x
  have herase : #(N.erase none) = #(G.neighborFinset y.val ∩ Aᶜ) := by
    refine Finset.card_bij (fun (p : Option (Aᶜ : Finset V)) hp ↦
      match p, hp with
      | some z, _ => z.val
      | none, hp => absurd rfl (Finset.mem_erase.mp hp).1) ?_ ?_ ?_
    · intro p hp
      cases p with
      | none => exact absurd rfl (Finset.mem_erase.mp hp).1
      | some z =>
        have hmem := (contractSet_adj_some_some G A y z).mp
          ((mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hp).2)
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y.val z.val).mpr hmem, z.property⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁ with
      | none => exact absurd rfl (Finset.mem_erase.mp hp₁).1
      | some z₁ =>
        cases p₂ with
        | none => exact absurd rfl (Finset.mem_erase.mp hp₂).1
        | some z₂ => exact congrArg some (Subtype.ext heq)
    · intro z hz
      obtain ⟨hzN, hzc⟩ := Finset.mem_inter.mp hz
      refine ⟨some ⟨z, hzc⟩, Finset.mem_erase.mpr ⟨Option.some_ne_none _, ?_⟩, rfl⟩
      exact (mem_neighborFinset _ _ _).mpr
        ((contractSet_adj_some_some G A y ⟨z, hzc⟩).mpr ((G.mem_neighborFinset y.val z).mp hzN))
  rw [card_eq_card_erase_add_ite N none, herase]
  simp only [hmem_none]

private theorem degree_le_degree_contractSet_some_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (contractSet G A).Adj] (y : (Aᶜ : Finset V)) :
    G.degree y.val + (if ∃ x ∈ A, G.Adj x y.val then 1 else 0) =
      (contractSet G A).degree (some y) + #(G.neighborFinset y.val ∩ A) := by
  rw [degree_contractSet_some, degree_eq_card_inter_add_card_inter_compl G y.val A]
  omega

/-- Lifting a set `C ⊇ A` to `Option (Aᶜ : Finset V)` by sending `A` to `none` and `C ∩ Aᶜ` to
`some`. -/
private def liftCut {V : Type*} [Fintype V] [DecidableEq V] (A C : Finset V) :
    Finset (Option (Aᶜ : Finset V)) :=
  insert none (((Finset.univ : Finset (Aᶜ : Finset V)).filter (fun y ↦ y.val ∈ C)).image some)

private theorem mem_liftCut_some {V : Type*} [Fintype V] [DecidableEq V] (A C : Finset V)
    (y : (Aᶜ : Finset V)) : some y ∈ liftCut A C ↔ y.val ∈ C := by
  simp [liftCut]

private theorem pairCutCapacity_contractSet_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A C : Finset V) (hAC : A ⊆ C) :
    TauCeti.pairCutCapacity (contractSet G A).unitPairCapacity (liftCut A C) ≤
      TauCeti.pairCutCapacity G.unitPairCapacity C := by
  classical
  let G' := contractSet G A
  let S' := liftCut A C
  rw [pairCutCapacity_unitPairCapacity_eq_sum_compl_deg G' S',
    pairCutCapacity_unitPairCapacity_eq_sum_compl_deg G C]
  have hsum_eq :
      ∑ p ∈ S'ᶜ, #(G'.neighborFinset p ∩ S') =
        ∑ y ∈ Cᶜ, if hy : y ∈ Aᶜ then #(G'.neighborFinset (some ⟨y, hy⟩) ∩ S') else 0 := by
    refine Finset.sum_bij (fun p hp ↦
      match p, hp with
      | some y, _ => y.val
      | none, hp => absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp)) ?_ ?_ ?_ ?_
    · intro p hp
      cases p with
      | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp)
      | some y =>
        rw [Finset.mem_compl] at hp ⊢
        exact mt (mem_liftCut_some A C y).mpr hp
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁ with
      | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp₁)
      | some y₁ =>
        cases p₂ with
        | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp₂)
        | some y₂ => exact congrArg some (Subtype.ext heq)
    · intro y hy
      have hyA : y ∈ Aᶜ := Finset.mem_compl.mpr fun hA ↦ (Finset.mem_compl.mp hy) (hAC hA)
      refine ⟨some ⟨y, hyA⟩, ?_, rfl⟩
      rw [Finset.mem_compl, mem_liftCut_some]
      exact Finset.mem_compl.mp hy
    · intro p hp
      cases p with
      | none => exact absurd (Finset.mem_insert_self none _) (Finset.mem_compl.mp hp)
      | some y => simp [y.property]
  rw [hsum_eq]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hyA : y ∈ Aᶜ := Finset.mem_compl.mpr fun hA ↦ (Finset.mem_compl.mp hy) (hAC hA)
  simp only [hyA, ↓reduceDIte]
  let N' := G'.neighborFinset (some ⟨y, hyA⟩) ∩ S'
  have h1 : #(N'.erase none) ≤ #(G.neighborFinset y ∩ (C \ A)) := by
    refine Finset.card_le_card_of_injOn (fun p ↦ match p with | none => y | some z => z.val) ?_ ?_
    · intro p hp
      cases p with
      | none => exact absurd rfl (Finset.mem_erase.mp hp).1
      | some z =>
        obtain ⟨hpN, hpS'⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hp).2
        have hadj := (contractSet_adj_some_some G A ⟨y, hyA⟩ z).mp
          ((G'.mem_neighborFinset _ _).mp hpN)
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z.val).mpr hadj,
          Finset.mem_sdiff.mpr ⟨(mem_liftCut_some A C z).mp hpS', Finset.mem_compl.mp z.property⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁ with
      | none => exact absurd rfl (Finset.mem_erase.mp hp₁).1
      | some z₁ =>
        cases p₂ with
        | none => exact absurd rfl (Finset.mem_erase.mp hp₂).1
        | some z₂ => exact congrArg some (Subtype.ext heq)
  have h2 : (if none ∈ N' then 1 else 0) ≤ #(G.neighborFinset y ∩ A) := by
    split_ifs with h
    · obtain ⟨x, hxA, hyx⟩ :=
        (contractSet_adj_some_none G A ⟨y, hyA⟩).mp
          ((G'.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hyx, hxA⟩⟩
    · exact Nat.zero_le _
  have hunion : G.neighborFinset y ∩ (C \ A) ∪ G.neighborFinset y ∩ A = G.neighborFinset y ∩ C := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hz ↦ hz.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, hAC h.2⟩),
      fun ⟨h1, h2⟩ ↦ by by_cases hzA : z ∈ A <;> [exact .inr ⟨h1, hzA⟩; exact .inl ⟨h1, h2, hzA⟩]⟩
  have hdisj : Disjoint (G.neighborFinset y ∩ (C \ A)) (G.neighborFinset y ∩ A) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz₁).2).2 (Finset.mem_inter.mp hz₂).2
  rw [← hunion, Finset.card_union_of_disjoint hdisj, card_eq_card_erase_add_ite N' none]
  exact add_le_add h1 h2

private theorem pairCutCapacity_contractSet_singleton_none_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    TauCeti.pairCutCapacity (contractSet G A).unitPairCapacity {none} ≤
      TauCeti.pairCutCapacity G.unitPairCapacity A := by
  classical
  let G' := contractSet G A
  have hcap : TauCeti.pairCutCapacity G'.unitPairCapacity {none} = G'.degree none := by
    rw [pairCutCapacity_unitPairCapacity_eq_sum_deg_compl, Finset.sum_singleton,
      ← card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl, Finset.mem_singleton,
      and_iff_left_iff_imp]
    intro hz heq
    exact G'.loopless.irrefl none (heq ▸ hz)
  rw [hcap, degree_contractSet_none, pairCutCapacity_unitPairCapacity_eq_sum_compl_deg]
  calc
    #(Aᶜ.filter fun y ↦ ∃ x ∈ A, G.Adj x y)
      = ∑ _y ∈ Aᶜ.filter (fun y ↦ ∃ x ∈ A, G.Adj x y), 1 := by simp
    _ ≤ ∑ y ∈ Aᶜ.filter (fun y ↦ ∃ x ∈ A, G.Adj x y), #(G.neighborFinset y ∩ A) := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      obtain ⟨x, hxA, hxy⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.card_pos.mpr
        ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxA⟩⟩
    _ ≤ ∑ y ∈ Aᶜ, #(G.neighborFinset y ∩ A) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem upperEdgeConnectivity_contractSet_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {T : SimpleGraph V} {w : Sym2 V → ℕ}
    (hT : TauCeti.TerminalCut.IsCutTree (TauCeti.pairCutCapacity G.unitPairCapacity) T w)
    {a b : V} (hab : T.Adj a b) {k : ℕ}
    (hk : G.upperEdgeConnectivity ≤ k) :
    (contractSet G (T.edgeSide a b)).upperEdgeConnectivity ≤ k := by
  classical
  let A := T.edgeSide a b
  let G' := contractSet G A
  have hT_edge_le : ∀ ⦃x y : V⦄, T.Adj x y → w s(x, y) ≤ k := by
    intro x y hxy
    have hle := (edgeReachability_le_upperEdgeConnectivity hxy.ne).trans hk
    rw [G.edgeReachability_eq_pairMinimumValue hxy.ne, Nat.cast_le] at hle
    rwa [hT.weight_eq hxy]
  have hdeg_le : TauCeti.pairCutCapacity G'.unitPairCapacity {none} ≤ k :=
    (pairCutCapacity_contractSet_singleton_none_le G A).trans
      (by rw [hT.apply_edgeSide hab]; exact hT_edge_le hab)
  refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
  rw [G'.edgeReachability_le_iff_pairMinimumValue_le hpq]
  cases p with
  | none =>
    exact (TauCeti.TerminalCut.pairMinimumValue_le _ (Finset.mem_singleton_self none)
      (by simpa using hpq.symm)).trans hdeg_le
  | some y₁ =>
    cases q with
    | none =>
      exact (TauCeti.TerminalCut.pairMinimumValue_le
        (S := ({none}ᶜ : Finset (Option (Aᶜ : Finset V)))) _ (by simp) (by simp)).trans
        (by rwa [TauCeti.pairCutCapacity_compl])
    | some y₂ =>
      have hne12 : y₁.val ≠ y₂.val := fun h ↦ hpq (congrArg some (Subtype.ext h))
      obtain ⟨path, hpath, -⟩ := hT.isTree.existsUnique_path y₁.val y₂.val
      obtain ⟨e, he_mem, -⟩ := hT.exists_weight_eq hne12 hpath
      induction e using Sym2.ind with | _ c d =>
        have hcd : T.Adj c d := path.adj_of_mem_edges he_mem
        have hsep : ∃ c' d' : V, T.Adj c' d' ∧ y₁.val ∈ T.edgeSide c' d' ∧
            y₂.val ∉ T.edgeSide c' d' ∧
            TauCeti.pairCutCapacity G.unitPairCapacity (T.edgeSide c' d') ≤ k := by
          have hside := (hT.isTree.connected.preconnected c y₁.val).mem_edgeSide_or_mem_edgeSide
            (v := d)
          rcases hside with hy1 | hy1
          · exact ⟨c, d, hcd, hy1,
              (hpath.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hy1).mp he_mem,
              by rw [hT.apply_edgeSide hcd]; exact hT_edge_le hcd⟩
          · have he_swap : s(d, c) ∈ path.edges := by rwa [Sym2.eq_swap]
            exact ⟨d, c, hcd.symm, hy1,
              (hpath.mem_edges_iff_notMem_edgeSide hT.isTree.isAcyclic hy1).mp he_swap,
              by rw [hT.apply_edgeSide hcd.symm]; exact hT_edge_le hcd.symm⟩
        obtain ⟨c', d', hcd', hy1D, hy2D, hcutD⟩ := hsep
        let D := T.edgeSide c' d'
        have hy1D' : y₁.val ∈ D := hy1D
        have hy2D' : y₂.val ∉ D := hy2D
        have hAD_or : A ⊆ D ∨ A ⊆ Dᶜ := by
          by_contra hneither
          push Not at hneither
          obtain ⟨⟨x₁, hx₁A, hx₁D⟩, ⟨x₂, hx₂A, hx₂Dc⟩⟩ := by
            simpa [Finset.not_subset] using hneither
          exact hT.isTree.not_crosses_edgeSide hab hcd' (Finset.crosses_def.mpr
            ⟨⟨x₂, hx₂A, hx₂Dc⟩, ⟨x₁, hx₁A, hx₁D⟩,
              ⟨y₁.val, hy1D', Finset.mem_compl.mp y₁.property⟩,
              ⟨y₂.val, Finset.mem_compl.mp y₂.property, hy2D'⟩⟩)
        rcases hAD_or with hAD | hADc
        · exact (TauCeti.TerminalCut.pairMinimumValue_le _ ((mem_liftCut_some A D y₁).mpr hy1D')
            (mt (mem_liftCut_some A D y₂).mp hy2D')).trans
              ((pairCutCapacity_contractSet_le G A D hAD).trans hcutD)
        · have hs1 : some y₁ ∈ (liftCut A Dᶜ)ᶜ := by simp [mem_liftCut_some, hy1D']
          have hs2 : some y₂ ∉ (liftCut A Dᶜ)ᶜ := by simp [mem_liftCut_some, hy2D']
          exact (TauCeti.TerminalCut.pairMinimumValue_le _ hs1 hs2).trans (by
            rw [TauCeti.pairCutCapacity_compl]
            exact (pairCutCapacity_contractSet_le G A Dᶜ hADc).trans
              (by rwa [TauCeti.pairCutCapacity_compl]))

private theorem exists_edgeSide_inter_card_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : 2 ≤ #S) :
    ∃ a b : V, T.Adj a b ∧ #(T.edgeSide a b ∩ S) = 1 := by
  classical
  let E : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter fun p ↦ T.Adj p.1 p.2 ∧ (T.edgeSide p.1 p.2 ∩ S).Nonempty
  have hEne : E.Nonempty := by
    obtain ⟨u, huS, v, _, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
    obtain ⟨p, -, -⟩ := hT.existsUnique_path u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ huw _ =>
      exact ⟨(u, w), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huw, ⟨u, Finset.mem_inter.mpr ⟨self_mem_edgeSide T u w, huS⟩⟩⟩⟩
  obtain ⟨⟨a, b⟩, habE, hmin⟩ := E.exists_min_image (fun p ↦ #(T.edgeSide p.1 p.2)) hEne
  obtain ⟨hab, hASne⟩ := (Finset.mem_filter.mp habE).2
  refine ⟨a, b, hab, ?_⟩
  by_contra hne1
  have hge1 : 1 ≤ #(T.edgeSide a b ∩ S) := Finset.card_pos.mpr hASne
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #(T.edgeSide a b ∩ S))
  obtain ⟨huA, huS⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvA, hvS⟩ := Finset.mem_inter.mp hv
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path u v
  cases hpc : p with
  | nil => exact absurd rfl huv
  | @cons _ w _ huw _ =>
    have hbr_ab := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
    have hbr_uw := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huw
    have hbr_wu := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huw.symm
    have hb_not_A : b ∉ T.edgeSide a b := hbr_ab.notMem_edgeSide
    have hv_not_uw : v ∉ T.edgeSide u w :=
      (hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic (self_mem_edgeSide T u w)).mp
        (by rw [hpc, Walk.edges_cons]; exact List.mem_cons_self)
    have hv_wu : v ∈ T.edgeSide w u := by
      rw [← hbr_uw.compl_edgeSide hT.connected.preconnected, Finset.mem_compl]
      exact hv_not_uw
    rcases (hT.connected.preconnected u b).mem_edgeSide_or_mem_edgeSide (v := w) with hb_uw | hb_wu
    · have hb_not_wu : b ∉ T.edgeSide w u := Finset.disjoint_left.mp hbr_uw.disjoint_edgeSide hb_uw
      have hu_not_wu : u ∉ T.edgeSide w u := hbr_wu.notMem_edgeSide
      have hsub : T.edgeSide w u ⊆ T.edgeSide a b := fun z hz ↦ by
        by_contra hzA
        exact hT.not_crosses_edgeSide hab huw.symm (Finset.crosses_def.mpr
          ⟨⟨v, hvA, hv_wu⟩, ⟨u, huA, hu_not_wu⟩, ⟨z, hz, hzA⟩, ⟨b, hb_not_A, hb_not_wu⟩⟩)
      have hssub : T.edgeSide w u ⊂ T.edgeSide a b :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hu_not_wu (heq ▸ huA)⟩
      exact (Finset.card_lt_card hssub).not_ge (hmin (w, u) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huw.symm, ⟨v, Finset.mem_inter.mpr ⟨hv_wu, hvS⟩⟩⟩))
    · have hb_not_uw : b ∉ T.edgeSide u w := Finset.disjoint_right.mp hbr_uw.disjoint_edgeSide hb_wu
      have hsub : T.edgeSide u w ⊆ T.edgeSide a b := fun z hz ↦ by
        by_contra hzA
        exact hT.not_crosses_edgeSide hab huw (Finset.crosses_def.mpr
          ⟨⟨u, huA, self_mem_edgeSide T u w⟩, ⟨v, hvA, hv_not_uw⟩,
            ⟨z, hz, hzA⟩, ⟨b, hb_not_A, hb_not_uw⟩⟩)
      have hssub : T.edgeSide u w ⊂ T.edgeSide a b :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hv_not_uw (heq ▸ hvA)⟩
      exact (Finset.card_lt_card hssub).not_ge (hmin (u, w) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huw, ⟨u, Finset.mem_inter.mpr ⟨self_mem_edgeSide T u w, huS⟩⟩⟩))

/-- Direct arithmetic bound for the small-complement subcase `#Aᶜ ≤ k` in Mader's theorem. -/
private theorem sum_max_degree_compl_le_small
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} {A S : Finset V} {u : V}
    (hS_def : S = Finset.univ.filter fun v : V ↦ k + 1 ≤ H.degree v)
    (huA : u ∈ A) (hS2 : 2 ≤ #S) (hAS1 : #(A ∩ S) = 1)
    (hm_le : TauCeti.pairCutCapacity H.unitPairCapacity A ≤ k)
    (hB_le : #Aᶜ ≤ k) :
    #(H.neighborFinset u ∩ Aᶜ) + ∑ y ∈ Aᶜ, max k (H.degree y) ≤ #Aᶜ * (k + 1) := by
  let BS := Aᶜ ∩ S
  let mS := ∑ y ∈ BS, #(H.neighborFinset y ∩ A)
  have hdeg_le_of_notMem : ∀ x : V, x ∉ S → max k (H.degree x) = k := by
    intro x hx
    rw [hS_def, Finset.mem_filter] at hx
    exact max_eq_left (Nat.lt_succ_iff.mp (not_le.mp (fun h ↦ hx ⟨Finset.mem_univ _, h⟩)))
  have hdisj_BS : Disjoint BS (Aᶜ \ S) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact (Finset.mem_sdiff.mp hy₂).2 (Finset.mem_inter.mp hy₁).2
  have ht_pos : 1 ≤ #BS := by
    have hS_split : #(A ∩ S) + #BS = #S := by
      have hu : A ∩ S ∪ BS = S := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, BS, Finset.mem_compl]; tauto
      rw [← Finset.card_union_of_disjoint, hu]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx₂).1) (Finset.mem_inter.mp hx₁).1
    omega
  have hsum_B : ∑ y ∈ Aᶜ, max k (H.degree y) + #BS * (k + 1 - #Aᶜ) ≤ #Aᶜ * k + mS := by
    have hB_split :
        ∑ y ∈ Aᶜ, max k (H.degree y) =
          (∑ y ∈ BS, max k (H.degree y)) + ∑ y ∈ Aᶜ \ S, max k (H.degree y) := by
      rw [← Finset.sum_union hdisj_BS, finset_inter_union_sdiff]
    have hB_notS : ∑ y ∈ Aᶜ \ S, max k (H.degree y) = #(Aᶜ \ S) * k := by
      calc
        ∑ y ∈ Aᶜ \ S, max k (H.degree y) = ∑ _y ∈ Aᶜ \ S, k :=
          Finset.sum_congr rfl fun y hy ↦ hdeg_le_of_notMem y (Finset.mem_sdiff.mp hy).2
        _ = #(Aᶜ \ S) * k := by rw [Finset.sum_const, smul_eq_mul]
    have hB_inS : ∑ y ∈ BS, max k (H.degree y) + #BS * (k + 1 - #Aᶜ) ≤ #BS * k + mS := by
      have hpt : ∀ y ∈ BS,
          max k (H.degree y) + (k + 1 - #Aᶜ) ≤ k + #(H.neighborFinset y ∩ A) := by
        intro y hy
        obtain ⟨hyB, hyS⟩ := Finset.mem_inter.mp hy
        have hdy_ge : k + 1 ≤ H.degree y := by
          rw [hS_def] at hyS; exact (Finset.mem_filter.mp hyS).2
        have hdy_split : H.degree y ≤ (#Aᶜ - 1) + #(H.neighborFinset y ∩ A) := by
          have hdeg := degree_eq_card_inter_add_card_inter_compl H y Aᶜ
          rw [compl_compl] at hdeg
          rw [hdeg]
          exact Nat.add_le_add_right (card_neighborFinset_inter_le_card_sub_one H hyB) _
        have hB_pos : 1 ≤ #Aᶜ := Finset.card_pos.mpr ⟨y, hyB⟩
        rw [max_eq_right (by omega)]
        omega
      calc
        ∑ y ∈ BS, max k (H.degree y) + #BS * (k + 1 - #Aᶜ)
          = ∑ y ∈ BS, (max k (H.degree y) + (k + 1 - #Aᶜ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ BS, (k + #(H.neighborFinset y ∩ A)) := Finset.sum_le_sum hpt
        _ = #BS * k + mS := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hcard_B_split : #BS + #(Aᶜ \ S) = #Aᶜ := by
      rw [← Finset.card_union_of_disjoint hdisj_BS, finset_inter_union_sdiff]
    rw [hB_split, hB_notS]
    nlinarith
  have hdu_B_le :
      #(H.neighborFinset u ∩ Aᶜ) + mS ≤ #BS + TauCeti.pairCutCapacity H.unitPairCapacity A := by
    have hNB_split :
        #(H.neighborFinset u ∩ Aᶜ) =
          #(H.neighborFinset u ∩ BS) + #(H.neighborFinset u ∩ (Aᶜ \ S)) := by
      have hdisj : Disjoint (H.neighborFinset u ∩ BS) (H.neighborFinset u ∩ (Aᶜ \ S)) := by
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy₂).2).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp hy₁).2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
        finset_inter_union_sdiff]
    have h1 : #(H.neighborFinset u ∩ BS) ≤ #BS := Finset.card_le_card Finset.inter_subset_right
    have h2 : #(H.neighborFinset u ∩ (Aᶜ \ S)) ≤ ∑ y ∈ Aᶜ \ S, #(H.neighborFinset y ∩ A) := by
      calc
        #(H.neighborFinset u ∩ (Aᶜ \ S)) = ∑ _y ∈ H.neighborFinset u ∩ (Aᶜ \ S), 1 := by simp
        _ ≤ ∑ y ∈ H.neighborFinset u ∩ (Aᶜ \ S), #(H.neighborFinset y ∩ A) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have huy := (H.mem_neighborFinset u y).mp (Finset.mem_inter.mp hy).1
          exact Finset.card_pos.mpr
            ⟨u, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y u).mpr huy.symm, huA⟩⟩
        _ ≤ ∑ y ∈ Aᶜ \ S, #(H.neighborFinset y ∩ A) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have hm_split :
        mS + ∑ y ∈ Aᶜ \ S, #(H.neighborFinset y ∩ A) =
          TauCeti.pairCutCapacity H.unitPairCapacity A := by
      rw [pairCutCapacity_unitPairCapacity_eq_sum_compl_deg H A, ← Finset.sum_union hdisj_BS,
        finset_inter_union_sdiff]
    omega
  have h1 : #BS + (k + 1 - #Aᶜ) ≤ #BS * (k + 1 - #Aᶜ) + 1 := by
    have hpos : 1 ≤ k + 1 - #Aᶜ := by omega
    nlinarith
  have h2 : #Aᶜ * k + TauCeti.pairCutCapacity H.unitPairCapacity A + 1 ≤
      #Aᶜ * (k + 1) + (k + 1 - #Aᶜ) := by
    zify [show #Aᶜ ≤ k + 1 by omega]
    nlinarith
  omega

/-- Lifting the induction bound from the contracted graph `contractSet H A` back to `Aᶜ`. -/
private theorem sum_max_degree_compl_le_of_contractSet_ih
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} {A : Finset V} {u : V} [DecidableRel (contractSet H A).Adj]
    (huA : u ∈ A) (hm_le : TauCeti.pairCutCapacity H.unitPairCapacity A ≤ k)
    (hIH : ∑ p : Option (Aᶜ : Finset V), max k ((contractSet H A).degree p) ≤ (k + 1) * #Aᶜ) :
    #(H.neighborFinset u ∩ Aᶜ) + ∑ y ∈ Aᶜ, max k (H.degree y) ≤ (k + 1) * #Aᶜ := by
  classical
  have hm_eq : TauCeti.pairCutCapacity H.unitPairCapacity A =
      ∑ y ∈ Aᶜ, #(H.neighborFinset y ∩ A) :=
    pairCutCapacity_unitPairCapacity_eq_sum_compl_deg H A
  have hdeg_none_eq : (contractSet H A).degree none = #(Aᶜ.filter fun y ↦ ∃ x ∈ A, H.Adj x y) :=
    degree_contractSet_none H A
  have hdeg_none_le_m : (contractSet H A).degree none ≤
      TauCeti.pairCutCapacity H.unitPairCapacity A := by
    rw [hdeg_none_eq, hm_eq]
    calc
      #(Aᶜ.filter fun y ↦ ∃ x ∈ A, H.Adj x y)
        = ∑ _y ∈ Aᶜ.filter (fun y ↦ ∃ x ∈ A, H.Adj x y), 1 := by simp
      _ ≤ ∑ y ∈ Aᶜ.filter (fun y ↦ ∃ x ∈ A, H.Adj x y), #(H.neighborFinset y ∩ A) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        obtain ⟨x, hxA, hxy⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.card_pos.mpr
          ⟨x, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y x).mpr hxy.symm, hxA⟩⟩
      _ ≤ ∑ y ∈ Aᶜ, #(H.neighborFinset y ∩ A) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hIH' : k + ∑ y : (Aᶜ : Finset V), max k ((contractSet H A).degree (some y)) ≤
      (k + 1) * #Aᶜ := by
    have hopt : max k ((contractSet H A).degree none) +
        ∑ y : (Aᶜ : Finset V), max k ((contractSet H A).degree (some y)) ≤ (k + 1) * #Aᶜ := by
      simpa [Fintype.sum_option] using hIH
    rwa [max_eq_left (hdeg_none_le_m.trans hm_le)] at hopt
  have hsum_B_le :
      ∑ y ∈ Aᶜ, max k (H.degree y) + (contractSet H A).degree none ≤
        (∑ y : (Aᶜ : Finset V), max k ((contractSet H A).degree (some y))) +
          TauCeti.pairCutCapacity H.unitPairCapacity A := by
    have hpt : ∀ y : (Aᶜ : Finset V),
        max k (H.degree y.val) + (if ∃ x ∈ A, H.Adj x y.val then 1 else 0) ≤
          max k ((contractSet H A).degree (some y)) + #(H.neighborFinset y.val ∩ A) := by
      intro y
      have hdeg := degree_le_degree_contractSet_some_add H A y
      by_cases hex : ∃ x ∈ A, H.Adj x y.val
      · simp only [hex, ↓reduceIte] at hdeg ⊢
        obtain ⟨x, hxA, hxy⟩ := hex
        have hpos : 1 ≤ #(H.neighborFinset y.val ∩ A) := Finset.card_pos.mpr
          ⟨x, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y.val x).mpr hxy.symm, hxA⟩⟩
        rcases le_total k (H.degree y.val) with h1 | h1
        · rw [max_eq_right h1]; have := le_max_right k ((contractSet H A).degree (some y)); omega
        · rw [max_eq_left h1]; have := le_max_left k ((contractSet H A).degree (some y)); omega
      · simp only [hex, ↓reduceIte] at hdeg ⊢
        have hzero : #(H.neighborFinset y.val ∩ A) = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨hxy, hxA⟩ := Finset.mem_inter.mp hx
          exact hex ⟨x, hxA, ((H.mem_neighborFinset y.val x).mp hxy).symm⟩
        rw [hzero, add_zero, add_zero] at hdeg ⊢
        rw [hdeg]
    have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Aᶜ : Finset V)))
      fun y _ ↦ hpt y
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
    have hl1 : ∑ y : (Aᶜ : Finset V), max k (H.degree y.val) = ∑ y ∈ Aᶜ, max k (H.degree y) :=
      Finset.sum_coe_sort Aᶜ (fun y ↦ max k (H.degree y))
    have hl2 :
        (∑ y : (Aᶜ : Finset V), if ∃ x ∈ A, H.Adj x y.val then 1 else 0) =
          (contractSet H A).degree none := by
      rw [Finset.sum_coe_sort Aᶜ (fun y ↦ if ∃ x ∈ A, H.Adj x y then 1 else 0),
        ← Finset.card_filter, hdeg_none_eq]
    have hr2 :
        ∑ y : (Aᶜ : Finset V), #(H.neighborFinset y.val ∩ A) =
          TauCeti.pairCutCapacity H.unitPairCapacity A := by
      rw [Finset.sum_coe_sort Aᶜ (fun y ↦ #(H.neighborFinset y ∩ A)), hm_eq]
    rwa [hl1, hl2, hr2] at hsum_pt
  have hdu_le_none : #(H.neighborFinset u ∩ Aᶜ) ≤ (contractSet H A).degree none := by
    rw [hdeg_none_eq]
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨huy, hyB⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨hyB, u, huA, (H.mem_neighborFinset u y).mp huy⟩
  omega

end MaderHelpers

section MaderTheorem

private theorem sum_max_degree_le_fin {k : ℕ} :
    ∀ n : ℕ, k + 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.upperEdgeConnectivity ≤ k →
      ∑ x : Fin n, max k (G.degree x) ≤ (k + 1) * (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn H _ hkH
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ H.degree v
    have hdeg_le_of_notMem : ∀ x : Fin n, x ∉ S → max k (H.degree x) = k := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      exact max_eq_left (Nat.lt_succ_iff.mp hx)
    by_cases hS0 : #S = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hsum : ∑ x : Fin n, max k (H.degree x) = n * k := by
        calc
          ∑ x : Fin n, max k (H.degree x) = ∑ _x : Fin n, k :=
            Finset.sum_congr rfl fun x _ ↦ hdeg_le_of_notMem x (by simp [hSempty])
          _ = n * k := by simp
      rw [hsum]
      zify [show 1 ≤ n by omega]
      nlinarith
    · by_cases hS1 : #S = 1
      · obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp hS1
        have hsplit :
            ∑ x : Fin n, max k (H.degree x) =
              max k (H.degree u) + ∑ x ∈ Finset.univ.erase u, max k (H.degree x) :=
          (Finset.add_sum_erase Finset.univ (fun x ↦ max k (H.degree x)) (Finset.mem_univ u)).symm
        have herase : ∑ x ∈ Finset.univ.erase u, max k (H.degree x) = (n - 1) * k := by
          calc
            ∑ x ∈ Finset.univ.erase u, max k (H.degree x) = ∑ _x ∈ Finset.univ.erase u, k := by
              refine Finset.sum_congr rfl fun x hx ↦ hdeg_le_of_notMem x ?_
              rw [hSu, Finset.mem_singleton]
              exact (Finset.mem_erase.mp hx).1
            _ = (n - 1) * k := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
        have hu_le : max k (H.degree u) ≤ n - 1 := by
          have hdu := H.degree_lt_card_verts u
          rw [Fintype.card_fin] at hdu
          omega
        rw [hsplit, herase]
        nlinarith
      · have hS2 : 2 ≤ #S := by omega
        have : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega)
        obtain ⟨T, w, hT, hTw⟩ := H.exists_cutTree_edgeReachability
        obtain ⟨a, b, hab, hAS1⟩ := exists_edgeSide_inter_card_eq_one hT.isTree hS2
        let A := T.edgeSide a b
        have hAS1' : #(A ∩ S) = 1 := hAS1
        have hm_le : TauCeti.pairCutCapacity H.unitPairCapacity A ≤ k := by
          have h3 : H.edgeReachability a b ≤ k :=
            (edgeReachability_le_upperEdgeConnectivity hab.ne).trans hkH
          rw [← (hTw hab).1, Nat.cast_le] at h3
          exact (hTw hab).2.trans_le h3
        obtain ⟨u, hASu⟩ := Finset.card_eq_one.mp hAS1'
        have huA : u ∈ A := (Finset.mem_inter.mp (hASu ▸ Finset.mem_singleton_self u)).1
        have huS : u ∈ S := (Finset.mem_inter.mp (hASu ▸ Finset.mem_singleton_self u)).2
        have hdu_gt : k + 1 ≤ H.degree u := (Finset.mem_filter.mp huS).2
        have hAB_card : #A + #Aᶜ = n := by simp
        have hdu_split : H.degree u ≤ (#A - 1) + #(H.neighborFinset u ∩ Aᶜ) := by
          rw [degree_eq_card_inter_add_card_inter_compl H u A]
          exact Nat.add_le_add_right (card_neighborFinset_inter_le_card_sub_one H huA) _
        have hdu_le_m :
            #(H.neighborFinset u ∩ Aᶜ) ≤ TauCeti.pairCutCapacity H.unitPairCapacity A := by
          rw [pairCutCapacity_unitPairCapacity_eq_sum_deg_compl H A]
          exact Finset.single_le_sum (f := fun x ↦ #(H.neighborFinset x ∩ Aᶜ))
            (fun _ _ ↦ Nat.zero_le _) huA
        have hA_ge2 : 2 ≤ #A := by omega
        have hsum_split :
            ∑ x : Fin n, max k (H.degree x) =
              (∑ x ∈ A, max k (H.degree x)) + ∑ y ∈ Aᶜ, max k (H.degree y) :=
          (Finset.sum_add_sum_compl A (fun x ↦ max k (H.degree x))).symm
        have hsum_A :
            ∑ x ∈ A, max k (H.degree x) ≤ (k + 1) * (#A - 1) + #(H.neighborFinset u ∩ Aᶜ) := by
          have hA_split :
              ∑ x ∈ A, max k (H.degree x) =
                max k (H.degree u) + ∑ x ∈ A.erase u, max k (H.degree x) :=
            (Finset.add_sum_erase A (fun x ↦ max k (H.degree x)) huA).symm
          have hA_erase : ∑ x ∈ A.erase u, max k (H.degree x) = (#A - 1) * k := by
            calc
              ∑ x ∈ A.erase u, max k (H.degree x) = ∑ _x ∈ A.erase u, k := by
                refine Finset.sum_congr rfl fun x hx ↦ hdeg_le_of_notMem x fun hxS ↦ ?_
                have hx_inter : x ∈ A ∩ S := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2, hxS⟩
                rw [hASu, Finset.mem_singleton] at hx_inter
                exact (Finset.mem_erase.mp hx).1 hx_inter
              _ = (#A - 1) * k := by
                rw [Finset.sum_const, Finset.card_erase_of_mem huA, smul_eq_mul]
          rw [hA_split, hA_erase, max_eq_right (by omega)]
          nlinarith
        have hmul_eq : (k + 1) * (#A - 1) + (k + 1) * #Aᶜ = (k + 1) * (n - 1) := by
          zify [show 1 ≤ #A by omega, show 1 ≤ n by omega]
          have hABz : (#A : ℤ) + (#Aᶜ : ℤ) = (n : ℤ) := by exact_mod_cast hAB_card
          rw [← hABz]
          ring
        have hB_bound :
            #(H.neighborFinset u ∩ Aᶜ) + ∑ y ∈ Aᶜ, max k (H.degree y) ≤ (k + 1) * #Aᶜ := by
          by_cases hB_le : #Aᶜ ≤ k
          · simpa [Nat.mul_comm] using
              sum_max_degree_compl_le_small H rfl huA hS2 hAS1' hm_le hB_le
          · let G' := contractSet H A
            have hcard' : Fintype.card (Option (Aᶜ : Finset (Fin n))) = #Aᶜ + 1 := by
              rw [Fintype.card_option, Fintype.card_coe]
            let iso := G'.overFinIso hcard'
            have hk_fin : (G'.overFin hcard').upperEdgeConnectivity ≤ k := by
              rw [iso.upperEdgeConnectivity_eq]
              exact upperEdgeConnectivity_contractSet_le H hT hab hkH
            have hIH_fin := ih (#Aᶜ + 1) (by omega) (by omega) (G'.overFin hcard') hk_fin
            have hIH : ∑ p : Option (Aᶜ : Finset (Fin n)), max k (G'.degree p) ≤ (k + 1) * #Aᶜ := by
              have hsum_iso :
                  ∑ p : Option (Aᶜ : Finset (Fin n)), max k (G'.degree p) =
                    ∑ x : Fin (#Aᶜ + 1), max k ((G'.overFin hcard').degree x) :=
                Fintype.sum_equiv iso.toEquiv _ _ fun p ↦ by simp
              rw [hsum_iso]
              simpa using hIH_fin
            exact sum_max_degree_compl_le_of_contractSet_ih H huA hm_le hIH
        omega

/-- Contrapositive form of Mader's theorem: if a finite simple graph `G` on `n ≥ k + 2` vertices
has upper edge connectivity at most `k`, then `∑ x : V, max k (G.degree x) ≤ (k + 1) * (n - 1)`. -/
theorem sum_max_degree_le_of_upperEdgeConnectivity_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : k + 2 ≤ Fintype.card V) (hk : G.upperEdgeConnectivity ≤ k) :
    ∑ x : V, max k (G.degree x) ≤ (k + 1) * (Fintype.card V - 1) := by
  classical
  let iso := G.overFinIso (rfl : Fintype.card V = Fintype.card V)
  have hk' : (G.overFin rfl).upperEdgeConnectivity ≤ k := by rwa [iso.upperEdgeConnectivity_eq]
  have hsum : ∑ x : V, max k (G.degree x) =
      ∑ x : Fin (Fintype.card V), max k ((G.overFin rfl).degree x) :=
    Fintype.sum_equiv iso.toEquiv _ _ fun x ↦ by simp
  rw [hsum]
  exact sum_max_degree_le_fin (Fintype.card V) hn (G.overFin rfl) hk'

/-- **Mader's theorem** (integer form with degree-deficiency sum): if a finite simple graph `G`
on `n ≥ k + 2` vertices satisfies `(k + 1) * (n - 1) < 2 * #G.edgeFinset + G.degreeDeficiencySum k`,
then `G` has upper edge connectivity at least `k + 1`. -/
theorem le_upperEdgeConnectivity_of_degreeDeficiencySum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : k + 2 ≤ Fintype.card V)
    (he : (k + 1) * (Fintype.card V - 1) < 2 * #G.edgeFinset + G.degreeDeficiencySum k) :
    ((k + 1 : ℕ) : ℕ∞) ≤ G.upperEdgeConnectivity := by
  by_contra hlt
  push Not at hlt
  have hle : G.upperEdgeConnectivity ≤ k := Order.le_of_lt_add_one (by simpa using hlt)
  have hbound := sum_max_degree_le_of_upperEdgeConnectivity_le G hn hle
  rw [← G.add_degreeDeficiencySum_eq_sum_max k] at hbound
  omega

/-- **Mader's theorem** (edge-count corollary): if a finite simple graph `G` on `n ≥ k + 2`
vertices satisfies `(k + 1) * (n - 1) < 2 * #G.edgeFinset`, then its upper edge connectivity is at
least `k + 1`. -/
theorem le_upperEdgeConnectivity_of_mul_lt_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : k + 2 ≤ Fintype.card V)
    (he : (k + 1) * (Fintype.card V - 1) < 2 * #G.edgeFinset) :
    ((k + 1 : ℕ) : ℕ∞) ≤ G.upperEdgeConnectivity :=
  le_upperEdgeConnectivity_of_degreeDeficiencySum G hn (lt_of_lt_of_le he (Nat.le_add_right _ _))

/-- **Mader's theorem** (rational form): if a finite simple graph `G` on `n ≥ k + 2` vertices
satisfies `((k + 1 : ℚ) / 2) * (n - 1) - (G.degreeDeficiencySum k : ℚ) / 2 < #G.edgeFinset`, then
its upper edge connectivity is at least `k + 1`. -/
theorem le_upperEdgeConnectivity_of_degreeDeficiencySum_rat {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : k + 2 ≤ Fintype.card V)
    (he : ((k + 1 : ℚ) / 2) * ((Fintype.card V : ℚ) - 1) - (G.degreeDeficiencySum k : ℚ) / 2 <
      (#G.edgeFinset : ℚ)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ G.upperEdgeConnectivity := by
  refine le_upperEdgeConnectivity_of_degreeDeficiencySum G hn ?_
  have h1 : 1 ≤ Fintype.card V := by omega
  have hq :
      (((k + 1) * (Fintype.card V - 1) : ℕ) : ℚ) <
        ((2 * #G.edgeFinset + G.degreeDeficiencySum k : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub h1]
    linarith
  exact_mod_cast hq

end MaderTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The complete graph on `Fin 4` has upper edge connectivity `3`. -/
theorem upperEdgeConnectivity_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).upperEdgeConnectivity = 3 := by
  simp

/-- The `4`-cycle `cycleGraph 4` has upper edge connectivity `2`. -/
theorem upperEdgeConnectivity_cycleGraph_four :
    (cycleGraph 4).upperEdgeConnectivity = 2 := by
  refine le_antisymm ?_ ?_
  · calc
      (cycleGraph 4).upperEdgeConnectivity ≤ ((cycleGraph 4).maxDegree : ℕ∞) :=
        upperEdgeConnectivity_le_maxDegree
      _ = 2 := by
        have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
          fun _ ↦ cycleGraph_degree_three_le (n := 1)
        rw [hreg.maxDegree_eq]; rfl
  · have h01 : (0 : Fin 4) ≠ 1 := by decide
    have hcut : ∀ S : Finset (Fin 4), (0 : Fin 4) ∈ S → (1 : Fin 4) ∉ S →
        2 ≤ ∑ x ∈ S, #((cycleGraph 4).neighborFinset x ∩ Sᶜ) := by decide
    obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum
      (TauCeti.pairCutCapacity (cycleGraph 4).unitPairCapacity) (Finset.disjoint_singleton.mpr h01)
    obtain ⟨h0S, h1S⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS.admissible
    have h2 : (2 : ℕ∞) ≤ (cycleGraph 4).edgeReachability 0 1 := by
      rw [(cycleGraph 4).edgeReachability_eq_pairMinimumValue h01, hS.pairMinimumValue_eq,
        pairCutCapacity_unitPairCapacity_eq_sum_deg_compl]
      exact Nat.cast_le.mpr (hcut S h0S h1S)
    exact h2.trans (edgeReachability_le_upperEdgeConnectivity h01)

/-- The `3`-vertex path `pathGraph 3` has global edge connectivity `1`. -/
theorem edgeConnectivity_pathGraph_three :
    (pathGraph 3).edgeConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
    simpa [hdeg0] using (pathGraph 3).edgeConnectivity_le_degree 0
  · exact isEdgeConnected_iff_le_edgeConnectivity.mp
      (isEdgeConnected_one.mpr (preconnected_pathGraph 3))

/-- The `3`-vertex path `pathGraph 3` has upper edge connectivity `1`. -/
theorem upperEdgeConnectivity_pathGraph_three :
    (pathGraph 3).upperEdgeConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · have hcut : ∀ u v : Fin 3, u ≠ v → ∃ S : Finset (Fin 3), u ∈ S ∧ v ∉ S ∧
        ∑ x ∈ S, #((pathGraph 3).neighborFinset x ∩ Sᶜ) ≤ 1 := by decide
    refine iSup₂_le fun u v ↦ iSup_le fun huv ↦ ?_
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
      (pathGraph 3).edgeReachability_le_iff_pairMinimumValue_le huv 1]
    obtain ⟨S, huS, hvS, hle⟩ := hcut u v huv
    exact (TauCeti.TerminalCut.pairMinimumValue_le _ huS hvS).trans
      (by rwa [pairCutCapacity_unitPairCapacity_eq_sum_deg_compl])
  · calc
      (1 : ℕ∞) = (pathGraph 3).edgeConnectivity := edgeConnectivity_pathGraph_three.symm
      _ ≤ (pathGraph 3).upperEdgeConnectivity :=
        edgeConnectivity_le_upperEdgeConnectivity (pathGraph 3)

/-- The edgeless graph on `Fin 3` has upper edge connectivity `0`. -/
theorem upperEdgeConnectivity_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).upperEdgeConnectivity = 0 :=
  upperEdgeConnectivity_bot

/-- The `4`-cycle with one chord `s(0, 2)` on `Fin 4`, i.e., `K₄` minus a single edge. -/
def chordedCycleFourGraph : SimpleGraph (Fin 4) :=
  cycleGraph 4 ⊔ fromEdgeSet {s((0 : Fin 4), 2)}

/-- Definitional expansion of `SimpleGraph.chordedCycleFourGraph`. -/
theorem chordedCycleFourGraph_def :
    chordedCycleFourGraph = cycleGraph 4 ⊔ fromEdgeSet {s((0 : Fin 4), 2)} := rfl

instance instDecidableRelChordedCycleFourGraphAdj : DecidableRel chordedCycleFourGraph.Adj := by
  intro u v
  unfold chordedCycleFourGraph
  infer_instance

/-- Adjacency characterization of `SimpleGraph.chordedCycleFourGraph`. -/
@[simp, grind =]
theorem chordedCycleFourGraph_adj (u v : Fin 4) :
    chordedCycleFourGraph.Adj u v ↔
      (cycleGraph 4).Adj u v ∨ s(u, v) = s((0 : Fin 4), 2) := by
  simp only [chordedCycleFourGraph_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  refine or_congr_right ⟨And.left, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
  subst heq
  have : ¬ s(u, u) = s((0 : Fin 4), 2) := by fin_cases u <;> decide
  exact this h

/-- Sharpness witness for Mader's theorem at `k = 2`, `n = 4`:
- `cycleGraph 4` has `4` edges, `degreeDeficiencySum 2 = 0`, `2 * 4 + 0 = 8 ≤ 3 * 3 = 9`, and
  `upperEdgeConnectivity = 2 < 3`;
- adding the single chord `s(0, 2)` gives `chordedCycleFourGraph` with `5` edges,
  `degreeDeficiencySum 2 = 0`, `2 * 5 + 0 = 10 > 9`, and `upperEdgeConnectivity = 3`. -/
theorem mader_sharpness_cycleGraph_four_and_chordedCycleFourGraph :
    #((cycleGraph 4).edgeFinset) = 4 ∧
      (cycleGraph 4).degreeDeficiencySum 2 = 0 ∧
      2 * #((cycleGraph 4).edgeFinset) + (cycleGraph 4).degreeDeficiencySum 2 ≤
        (2 + 1) * (Fintype.card (Fin 4) - 1) ∧
      (cycleGraph 4).upperEdgeConnectivity = 2 ∧
      #(chordedCycleFourGraph.edgeFinset) = 5 ∧
      chordedCycleFourGraph.degreeDeficiencySum 2 = 0 ∧
      (2 + 1) * (Fintype.card (Fin 4) - 1) <
        2 * #(chordedCycleFourGraph.edgeFinset) + chordedCycleFourGraph.degreeDeficiencySum 2 ∧
      chordedCycleFourGraph.upperEdgeConnectivity = 3 := by
  have hc4_e : #((cycleGraph 4).edgeFinset) = 4 := by decide
  have hc4_s : (cycleGraph 4).degreeDeficiencySum 2 = 0 := by decide
  have hch_e : #(chordedCycleFourGraph.edgeFinset) = 5 := by decide
  have hch_s : chordedCycleFourGraph.degreeDeficiencySum 2 = 0 := by decide
  have hch_mader : ((2 + 1 : ℕ) : ℕ∞) ≤ chordedCycleFourGraph.upperEdgeConnectivity :=
    le_upperEdgeConnectivity_of_degreeDeficiencySum chordedCycleFourGraph (k := 2) (by decide)
      (by rw [hch_e, hch_s]; decide)
  have hch_le : chordedCycleFourGraph.upperEdgeConnectivity ≤ 3 := by
    calc
      chordedCycleFourGraph.upperEdgeConnectivity ≤ (chordedCycleFourGraph.maxDegree : ℕ∞) :=
        upperEdgeConnectivity_le_maxDegree
      _ = 3 := by
        have hmax : chordedCycleFourGraph.maxDegree = 3 := by decide
        rw [hmax]; rfl
  refine ⟨hc4_e, hc4_s, by rw [hc4_e, hc4_s]; decide, upperEdgeConnectivity_cycleGraph_four,
    hch_e, hch_s, by rw [hch_e, hch_s]; decide, le_antisymm hch_le hch_mader⟩

end Witnesses

end SimpleGraph
