module

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.TotalDomination.Basic

import Mathlib.Tactic.FinCases

/-!
# Open Packings and Efficient Open Domination in Simple Graphs

Reusable theory for open packings (`SimpleGraph.IsOpenPacking`), the open packing number
$\rho_o(G)$ (`SimpleGraph.openPackingNumber`), the structural partition of an open packing into
isolated vertices and paired $K_2$-components with its pairing involution
(`SimpleGraph.openPackingIsolated`, `SimpleGraph.openPackingPaired`,
`SimpleGraph.openPackingPartner`), weak duality $\rho(G) \le \rho_o(G) \le \gamma_t(G)$, efficient
open domination (`SimpleGraph.IsEfficientOpenDomination`), and cycle benchmarks on $C_3$ and $C_4$
under standard Lean axioms.

## Main declarations

- **Open packings**: `SimpleGraph.IsOpenPacking`, `SimpleGraph.isOpenPacking_def`,
  `SimpleGraph.isOpenPacking_iff`, `SimpleGraph.isOpenPacking_empty`,
  `SimpleGraph.isOpenPacking_singleton`, `SimpleGraph.IsOpenPacking.subset`,
  `SimpleGraph.IsOpenPacking.anti`, `SimpleGraph.IsTwoPacking.isOpenPacking`,
  `SimpleGraph.Iso.isOpenPacking_image_iff`, `SimpleGraph.decidableIsOpenPackingCoe`,
  `SimpleGraph.IsOpenPacking.eq_of_adj`.
- **Isolated / paired partition and pairing involution**:
  `SimpleGraph.openPackingIsolated`, `SimpleGraph.openPackingPaired`,
  `SimpleGraph.openPackingIsolated_def`, `SimpleGraph.openPackingPaired_def`,
  `SimpleGraph.mem_openPackingIsolated`, `SimpleGraph.mem_openPackingPaired`,
  `SimpleGraph.openPackingIsolatedFinset`, `SimpleGraph.openPackingPairedFinset`,
  `SimpleGraph.coe_openPackingIsolatedFinset`, `SimpleGraph.coe_openPackingPairedFinset`,
  `SimpleGraph.mem_openPackingIsolatedFinset`, `SimpleGraph.mem_openPackingPairedFinset`,
  `SimpleGraph.openPackingIsolated_union_openPackingPaired`,
  `SimpleGraph.disjoint_openPackingIsolated_openPackingPaired`,
  `SimpleGraph.openPackingIsolatedFinset_union_openPackingPairedFinset`,
  `SimpleGraph.disjoint_openPackingIsolatedFinset_openPackingPairedFinset`,
  `SimpleGraph.openPackingPaired_eq_empty_iff_isTwoPacking`,
  `SimpleGraph.openPackingPartner`, `SimpleGraph.adj_openPackingPartner`,
  `SimpleGraph.openPackingPartner_mem_set`, `SimpleGraph.openPackingPartner_mem`,
  `SimpleGraph.eq_openPackingPartner_of_adj`,
  `SimpleGraph.openPackingPartner_openPackingPartner`,
  `SimpleGraph.openPackingPartner_ne`, `SimpleGraph.sum_add_openPackingPartner_eq_two_mul`.
- **Open packing number and duality**: `SimpleGraph.openPackingNumber`,
  `SimpleGraph.openPackingNumber_def`,
  `SimpleGraph.exists_isOpenPacking_card_eq_openPackingNumber`,
  `SimpleGraph.openPackingNumber_le_of_isOpenPacking`, `SimpleGraph.openPackingNumber_le_card`,
  `SimpleGraph.one_le_openPackingNumber_of_nonempty`,
  `SimpleGraph.openPackingNumber_of_isEmpty`, `SimpleGraph.openPackingNumber_eq_zero_iff`,
  `SimpleGraph.openPackingNumber_anti`, `SimpleGraph.packingNumber_le_openPackingNumber`,
  `SimpleGraph.card_le_card_of_isOpenPacking_of_isTotalDominatingSet`,
  `SimpleGraph.HasNoIsolatedVertices.openPackingNumber_le_totalDominationNumber`,
  `SimpleGraph.Iso.openPackingNumber_eq`.
- **Efficient open domination**: `SimpleGraph.IsEfficientOpenDominatingSet`,
  `SimpleGraph.isEfficientOpenDominatingSet_def`, `SimpleGraph.isEfficientOpenDominatingSet_iff`,
  `SimpleGraph.isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint`,
  `SimpleGraph.IsEfficientOpenDominatingSet.isDominatingSet`,
  `SimpleGraph.Iso.isEfficientOpenDominatingSet_image_iff`,
  `SimpleGraph.decidableIsEfficientOpenDominatingSetCoe`,
  `SimpleGraph.IsEfficientOpenDominatingSet.hasNoIsolatedVertices`,
  `SimpleGraph.IsEfficientOpenDominatingSet.isOpenPacking`,
  `SimpleGraph.IsEfficientOpenDominatingSet.openPackingPaired_eq_self`,
  `SimpleGraph.IsEfficientOpenDominatingSet.card_eq_totalDominationNumber_eq_openPackingNumber`,
  `SimpleGraph.IsEfficientOpenDominatingSet.isEfficientOpenDomination`,
  `SimpleGraph.IsEfficientOpenDomination`, `SimpleGraph.isEfficientOpenDomination_def`,
  `SimpleGraph.isEfficientOpenDomination_iff_exists_isEfficientOpenDominatingSet`,
  `SimpleGraph.isEfficientOpenDomination_iff_existsUnique_adj`,
  `SimpleGraph.IsEfficientOpenDomination.hasNoIsolatedVertices`,
  `SimpleGraph.IsEfficientOpenDomination.isOpenPacking`,
  `SimpleGraph.IsEfficientOpenDomination.openPackingPaired_eq_self`,
  `SimpleGraph.IsEfficientOpenDomination.card_eq_totalDominationNumber_eq_openPackingNumber`,
  `SimpleGraph.IsEfficientOpenDomination.totalDominationNumber_eq_openPackingNumber`,
  `SimpleGraph.Iso.isEfficientOpenDomination_iff`.
- **Cycle witnesses**: `SimpleGraph.isEfficientOpenDominatingSet_cycleGraph_four_zero_one`,
  `SimpleGraph.isEfficientOpenDomination_cycleGraph_four`,
  `SimpleGraph.openPackingNumber_cycleGraph_four`,
  `SimpleGraph.not_isEfficientOpenDomination_cycleGraph_three`,
  `SimpleGraph.openPackingNumber_cycleGraph_three`.

## References

* A. Cabrera Martinez, C. Garcia-Gomez, J. A. Rodriguez-Velazquez, *Perfect domination, Roman
  domination and perfect Roman domination in lexicographic product graphs*, arXiv:2101.02023
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Open Packings -/

section OpenPacking

variable {V W : Type*}

/-- A vertex set `S` is an **open packing** in `G` if any two distinct vertices in `S` have
disjoint open neighborhoods in `G`. -/
@[expose]
def IsOpenPacking (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Pairwise fun u v ↦ Disjoint (G.neighborSet u) (G.neighborSet v)

/-- Definitional expansion of `SimpleGraph.IsOpenPacking`. -/
lemma isOpenPacking_def (G : SimpleGraph V) (S : Set V) :
    G.IsOpenPacking S =
      S.Pairwise fun u v ↦ Disjoint (G.neighborSet u) (G.neighborSet v) := rfl

/-- Pairwise open-neighborhood disjointness characterization of `SimpleGraph.IsOpenPacking`. -/
@[simp, grind =]
lemma isOpenPacking_iff (G : SimpleGraph V) (S : Set V) :
    G.IsOpenPacking S ↔
      S.Pairwise fun u v ↦ Disjoint (G.neighborSet u) (G.neighborSet v) := Iff.rfl

@[simp 1100]
lemma isOpenPacking_empty (G : SimpleGraph V) : G.IsOpenPacking ∅ := by simp

@[simp 1100]
lemma isOpenPacking_singleton (G : SimpleGraph V) (v : V) : G.IsOpenPacking {v} := by simp

/-- Every subset of an open packing in `G` is again an open packing in `G`. -/
lemma IsOpenPacking.subset {G : SimpleGraph V} {S T : Set V} (hTS : T ⊆ S)
    (hS : G.IsOpenPacking S) : G.IsOpenPacking T := hS.mono hTS

/-- Open packings are antitone under spanning subgraph inclusions. -/
lemma IsOpenPacking.anti {G H : SimpleGraph V} {S : Set V} (hGH : G ≤ H)
    (hS : H.IsOpenPacking S) : G.IsOpenPacking S := by
  rw [isOpenPacking_iff] at hS ⊢
  exact hS.imp fun {u v} hdisj ↦ hdisj.mono (fun _ hw ↦ hGH hw) (fun _ hw ↦ hGH hw)

/-- Every closed-neighborhood `2`-packing in `G` is an open packing in `G`. -/
lemma IsTwoPacking.isOpenPacking {G : SimpleGraph V} {S : Set V} (hS : G.IsTwoPacking S) :
    G.IsOpenPacking S := by
  rw [isTwoPacking_iff] at hS
  rw [isOpenPacking_iff]
  exact hS.imp fun {u v} hdisj ↦
    hdisj.mono (G.neighborSet_subset_closedNeighborSet u)
      (G.neighborSet_subset_closedNeighborSet v)

/-- Graph isomorphisms preserve and reflect open packings. -/
lemma Iso.isOpenPacking_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsOpenPacking (e '' S) ↔ G.IsOpenPacking S := by
  simp only [isOpenPacking_iff]
  constructor
  · intro h u hu v hv hne
    have hd := h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ fun heq ↦ hne (e.injective heq)
    dsimp only at hd
    rwa [← e.image_neighborSet, ← e.image_neighborSet,
      Set.disjoint_image_iff e.injective] at hd
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    rw [← e.image_neighborSet, ← e.image_neighborSet,
      Set.disjoint_image_iff e.injective]
    exact h hu hv fun heq ↦ hne (congrArg e heq)

/-- Decidability of the open-packing property for a finset in a finite decidable graph. -/
instance decidableIsOpenPackingCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsOpenPacking (S : Set V)) :=
  decidable_of_iff'
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (G.neighborFinset u) (G.neighborFinset v))
    (by
      rw [isOpenPacking_iff, Set.Pairwise]
      simp only [Finset.mem_coe, ← Finset.disjoint_coe, coe_neighborFinset])

/-- In an open packing `S`, any two vertices of `S` sharing a neighbor in `G` are equal. -/
lemma IsOpenPacking.eq_of_adj {G : SimpleGraph V} {S : Set V} (hS : G.IsOpenPacking S)
    {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (huw : G.Adj u w) (hvw : G.Adj v w) : u = v := by
  by_contra hne
  exact Set.disjoint_left.mp ((isOpenPacking_iff G S).mp hS hu hv hne) huw hvw

end OpenPacking

/-! ### 2. Partition into Isolated and Paired Vertices and Pairing Involution -/

section PartitionAndInvolution

variable {V : Type*}

/-- The set of vertices in `S` having no neighbor in `S`. -/
@[expose]
def openPackingIsolated (G : SimpleGraph V) (S : Set V) : Set V :=
  {u ∈ S | Disjoint (G.neighborSet u) S}

/-- The set of vertices in `S` having at least one neighbor in `S`. -/
@[expose]
def openPackingPaired (G : SimpleGraph V) (S : Set V) : Set V :=
  {u ∈ S | (G.neighborSet u ∩ S).Nonempty}

/-- Definitional expansion of `SimpleGraph.openPackingIsolated`. -/
lemma openPackingIsolated_def (G : SimpleGraph V) (S : Set V) :
    G.openPackingIsolated S = {u ∈ S | Disjoint (G.neighborSet u) S} := rfl

/-- Definitional expansion of `SimpleGraph.openPackingPaired`. -/
lemma openPackingPaired_def (G : SimpleGraph V) (S : Set V) :
    G.openPackingPaired S = {u ∈ S | (G.neighborSet u ∩ S).Nonempty} := rfl

@[simp, grind =]
lemma mem_openPackingIsolated (G : SimpleGraph V) (S : Set V) (u : V) :
    u ∈ G.openPackingIsolated S ↔ u ∈ S ∧ Disjoint (G.neighborSet u) S := Iff.rfl

@[simp, grind =]
lemma mem_openPackingPaired (G : SimpleGraph V) (S : Set V) (u : V) :
    u ∈ G.openPackingPaired S ↔ u ∈ S ∧ (G.neighborSet u ∩ S).Nonempty := Iff.rfl

/-- The finset of vertices in `S` having no neighbor in `S`. -/
@[expose]
noncomputable def openPackingIsolatedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact S.filter fun u ↦ Disjoint (G.neighborFinset u) S

/-- The finset of vertices in `S` having at least one neighbor in `S`. -/
@[expose]
noncomputable def openPackingPairedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact S.filter fun u ↦ (G.neighborFinset u ∩ S).Nonempty

@[simp, norm_cast]
lemma coe_openPackingIsolatedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.openPackingIsolatedFinset S : Set V) = G.openPackingIsolated S := by
  classical
  ext u
  simp only [openPackingIsolatedFinset, Finset.coe_filter, Set.mem_ofPred_eq,
    Finset.mem_coe, mem_openPackingIsolated, ← Finset.disjoint_coe, coe_neighborFinset]

@[simp, norm_cast]
lemma coe_openPackingPairedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.openPackingPairedFinset S : Set V) = G.openPackingPaired S := by
  classical
  ext u
  simp only [openPackingPairedFinset, Finset.coe_filter, Set.mem_ofPred_eq,
    Finset.mem_coe, mem_openPackingPaired, Finset.Nonempty, Finset.mem_inter,
    mem_neighborFinset, Set.nonempty_def, Set.mem_inter_iff, mem_neighborSet]

@[simp, grind =]
lemma mem_openPackingIsolatedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (u : V) :
    u ∈ G.openPackingIsolatedFinset S ↔ u ∈ S ∧ Disjoint (G.neighborSet u) S := by
  simp only [← Finset.mem_coe, coe_openPackingIsolatedFinset, mem_openPackingIsolated]

@[simp, grind =]
lemma mem_openPackingPairedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (u : V) :
    u ∈ G.openPackingPairedFinset S ↔ u ∈ S ∧ (G.neighborSet u ∩ S).Nonempty := by
  simp only [← Finset.mem_coe, coe_openPackingPairedFinset, mem_openPackingPaired]

/-- Every vertex set `S` is covered by its isolated and paired subsets. -/
lemma openPackingIsolated_union_openPackingPaired (G : SimpleGraph V) (S : Set V) :
    G.openPackingIsolated S ∪ G.openPackingPaired S = S := by
  ext u
  simp only [Set.mem_union, mem_openPackingIsolated, mem_openPackingPaired,
    Set.disjoint_iff_inter_eq_empty, ← Set.ne_empty_iff_nonempty]
  tauto

/-- The isolated and paired subsets of `S` are disjoint. -/
lemma disjoint_openPackingIsolated_openPackingPaired (G : SimpleGraph V) (S : Set V) :
    Disjoint (G.openPackingIsolated S) (G.openPackingPaired S) := by
  rw [Set.disjoint_left]
  rintro u ⟨_, hdisj⟩ ⟨_, ⟨v, hvn, hvS⟩⟩
  exact Set.disjoint_left.mp hdisj hvn hvS

/-- Every vertex finset `S` is the union of its isolated and paired subfinsets. -/
lemma openPackingIsolatedFinset_union_openPackingPairedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    G.openPackingIsolatedFinset S ∪ G.openPackingPairedFinset S = S := by
  rw [← Finset.coe_inj, Finset.coe_union, coe_openPackingIsolatedFinset,
    coe_openPackingPairedFinset, openPackingIsolated_union_openPackingPaired]

/-- The isolated and paired subfinsets of `S` are disjoint. -/
lemma disjoint_openPackingIsolatedFinset_openPackingPairedFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    Disjoint (G.openPackingIsolatedFinset S) (G.openPackingPairedFinset S) := by
  rw [← Finset.disjoint_coe, coe_openPackingIsolatedFinset, coe_openPackingPairedFinset]
  exact G.disjoint_openPackingIsolated_openPackingPaired S

/-- An open packing `S` in `G` is a closed-neighborhood `2`-packing if and only if it has no
paired vertices. -/
theorem openPackingPaired_eq_empty_iff_isTwoPacking {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOpenPacking S) :
    G.openPackingPaired S = ∅ ↔ G.IsTwoPacking S := by
  constructor
  · intro hempty
    rw [isTwoPacking_iff]
    intro u hu v hv hne
    rw [Set.disjoint_left]
    intro w hwu hwv
    rcases (G.mem_closedNeighborSet u w).mp hwu with rfl | huw
    · rcases (G.mem_closedNeighborSet v w).mp hwv with rfl | hvw
      · exact hne rfl
      · have hv_paired : v ∈ G.openPackingPaired S := ⟨hv, ⟨w, hvw, hu⟩⟩
        rw [hempty] at hv_paired
        exact hv_paired
    · rcases (G.mem_closedNeighborSet v w).mp hwv with rfl | hvw
      · have hu_paired : u ∈ G.openPackingPaired S := ⟨hu, ⟨w, huw, hv⟩⟩
        rw [hempty] at hu_paired
        exact hu_paired
      · exact hne (hS.eq_of_adj hu hv huw hvw)
  · intro h2
    have hindep : G.IsIndepSet S := h2.isIndepSet
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u ⟨hu, ⟨v, huv, hv⟩⟩
    exact hindep hu hv huv.ne huv

/-- Given a vertex `u` in an open packing `S` with at least one neighbor in `S`,
`openPackingPartner G S u` selects its unique neighbor in `S` (defaulting to `u` otherwise). -/
@[expose]
noncomputable def openPackingPartner (G : SimpleGraph V) (S : Set V) (u : V) : V := by
  classical
  exact if h : (G.neighborSet u ∩ S).Nonempty then h.some else u

/-- Every vertex `u ∈ G.openPackingPaired S` is adjacent to `G.openPackingPartner S u`. -/
lemma adj_openPackingPartner {G : SimpleGraph V} {S : Set V} {u : V}
    (hu : u ∈ G.openPackingPaired S) :
    G.Adj u (G.openPackingPartner S u) := by
  classical
  obtain ⟨_, hne⟩ := (mem_openPackingPaired G S u).mp hu
  have hmem : G.openPackingPartner S u ∈ G.neighborSet u ∩ S := by
    simpa [openPackingPartner, hne] using hne.some_mem
  exact hmem.1

/-- For `u ∈ G.openPackingPaired S`, `G.openPackingPartner S u` belongs to `S`. -/
lemma openPackingPartner_mem_set {G : SimpleGraph V} {S : Set V} {u : V}
    (hu : u ∈ G.openPackingPaired S) :
    G.openPackingPartner S u ∈ S := by
  classical
  obtain ⟨_, hne⟩ := (mem_openPackingPaired G S u).mp hu
  have hmem : G.openPackingPartner S u ∈ G.neighborSet u ∩ S := by
    simpa [openPackingPartner, hne] using hne.some_mem
  exact hmem.2

/-- For `u ∈ G.openPackingPaired S`, `G.openPackingPartner S u` belongs to
`G.openPackingPaired S`. -/
lemma openPackingPartner_mem {G : SimpleGraph V} {S : Set V} {u : V}
    (hu : u ∈ G.openPackingPaired S) :
    G.openPackingPartner S u ∈ G.openPackingPaired S :=
  (mem_openPackingPaired G S _).mpr
    ⟨G.openPackingPartner_mem_set hu,
      ⟨u, (G.adj_openPackingPartner hu).symm, ((mem_openPackingPaired G S u).mp hu).1⟩⟩

/-- In an open packing `S`, any neighbor `v ∈ S` of `u ∈ G.openPackingPaired S` equals
`G.openPackingPartner S u`. -/
lemma eq_openPackingPartner_of_adj {G : SimpleGraph V} {S : Set V} (hS : G.IsOpenPacking S)
    {u v : V} (hu : u ∈ G.openPackingPaired S) (hv : v ∈ S) (huv : G.Adj u v) :
    v = G.openPackingPartner S u :=
  hS.eq_of_adj hv (G.openPackingPartner_mem_set hu) huv.symm
    (G.adj_openPackingPartner hu).symm

/-- On `G.openPackingPaired S` for an open packing `S`, `G.openPackingPartner S` is an
involution. -/
lemma openPackingPartner_openPackingPartner {G : SimpleGraph V} {S : Set V}
    (hS : G.IsOpenPacking S) {u : V} (hu : u ∈ G.openPackingPaired S) :
    G.openPackingPartner S (G.openPackingPartner S u) = u :=
  (G.eq_openPackingPartner_of_adj hS (G.openPackingPartner_mem hu)
    ((mem_openPackingPaired G S u).mp hu).1 (G.adj_openPackingPartner hu).symm).symm

/-- Every vertex `u ∈ G.openPackingPaired S` is distinct from its partner. -/
lemma openPackingPartner_ne {G : SimpleGraph V} {S : Set V} {u : V}
    (hu : u ∈ G.openPackingPaired S) :
    G.openPackingPartner S u ≠ u :=
  (G.adj_openPackingPartner hu).ne.symm

/-- Summing `φ u + φ (G.openPackingPartner S u)` over the paired vertices of a finite open
packing `S` equals `2 * ∑ u ∈ G.openPackingPairedFinset S, φ u`. -/
theorem sum_add_openPackingPartner_eq_two_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsOpenPacking (S : Set V)) (φ : V → ℕ) :
    ∑ u ∈ G.openPackingPairedFinset S, (φ u + φ (G.openPackingPartner (S : Set V) u)) =
      2 * ∑ u ∈ G.openPackingPairedFinset S, φ u := by
  rw [Finset.sum_add_distrib]
  have hpartner :
      ∑ u ∈ G.openPackingPairedFinset S, φ (G.openPackingPartner (S : Set V) u) =
        ∑ u ∈ G.openPackingPairedFinset S, φ u := by
    refine Finset.sum_bij (fun u _ ↦ G.openPackingPartner (S : Set V) u)
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    · rw [← Finset.mem_coe, coe_openPackingPairedFinset] at hu ⊢
      exact G.openPackingPartner_mem hu
    · rw [← Finset.mem_coe, coe_openPackingPairedFinset] at hu₁ hu₂
      have h1 := G.openPackingPartner_openPackingPartner hS hu₁
      have h2 := G.openPackingPartner_openPackingPartner hS hu₂
      rw [heq] at h1
      exact h1.symm.trans h2
    · rw [← Finset.mem_coe, coe_openPackingPairedFinset] at hv
      refine ⟨G.openPackingPartner (S : Set V) v, ?_,
        G.openPackingPartner_openPackingPartner hS hv⟩
      rw [← Finset.mem_coe, coe_openPackingPairedFinset]
      exact G.openPackingPartner_mem hv
  rw [hpartner, ← two_mul]

end PartitionAndInvolution

/-! ### 3. Open Packing Number and Duality Inequalities -/

section OpenPackingNumber

variable {V W : Type*}

/-- The **open packing number** $\rho_o(G)$ of a finite graph `G`: the maximum cardinality of an
open packing in `G`. -/
@[expose]
noncomputable def openPackingNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsOpenPacking (S : Set V) ∧ S.card = k}

/-- Unbounded-form characterization of `SimpleGraph.openPackingNumber`. -/
lemma openPackingNumber_def [Fintype V] (G : SimpleGraph V) :
    G.openPackingNumber =
      sSup {k | ∃ S : Finset V, G.IsOpenPacking (S : Set V) ∧ S.card = k} := by
  rw [openPackingNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits an open packing finset achieving its open packing number. -/
theorem exists_isOpenPacking_card_eq_openPackingNumber [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsOpenPacking (S : Set V) ∧ S.card = G.openPackingNumber := by
  rw [openPackingNumber_def]
  exact Nat.sSup_mem
    (s := {k | ∃ S : Finset V, G.IsOpenPacking (S : Set V) ∧ S.card = k})
    ⟨0, ∅, by simp, Finset.card_empty⟩
    ⟨Fintype.card V, fun _ ⟨S, _, hc⟩ ↦ hc ▸ S.card_le_univ⟩

/-- The cardinality of any open packing finset is at most the open packing number. -/
lemma openPackingNumber_le_of_isOpenPacking [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsOpenPacking (S : Set V)) : S.card ≤ G.openPackingNumber := by
  rw [openPackingNumber_def]
  exact le_csSup ⟨Fintype.card V, fun _ ⟨T, _, hc⟩ ↦ hc ▸ T.card_le_univ⟩ ⟨S, hS, rfl⟩

/-- The open packing number of a finite graph is at most its vertex cardinality. -/
lemma openPackingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.openPackingNumber ≤ Fintype.card V := by
  obtain ⟨S, _, hcard⟩ := G.exists_isOpenPacking_card_eq_openPackingNumber
  exact hcard ▸ S.card_le_univ

/-- Every nonempty finite graph has open packing number at least `1`. -/
lemma one_le_openPackingNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.openPackingNumber := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using G.openPackingNumber_le_of_isOpenPacking (S := {v}) (by simp)

@[simp]
lemma openPackingNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.openPackingNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.openPackingNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
lemma openPackingNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.openPackingNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_openPackingNumber_of_nonempty; omega, fun _ ↦ G.openPackingNumber_of_isEmpty⟩

/-- Open packing number is antitone under spanning subgraph inclusions. -/
theorem openPackingNumber_anti [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    H.openPackingNumber ≤ G.openPackingNumber := by
  obtain ⟨S, hS, hcard⟩ := H.exists_isOpenPacking_card_eq_openPackingNumber
  exact hcard ▸ G.openPackingNumber_le_of_isOpenPacking (hS.anti h)

/-- Every finite graph satisfies $\rho(G) \le \rho_o(G)$. -/
theorem packingNumber_le_openPackingNumber [Fintype V] (G : SimpleGraph V) :
    G.packingNumber ≤ G.openPackingNumber := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  exact hcard ▸ G.openPackingNumber_le_of_isOpenPacking hP.isOpenPacking

/-- **Weak open packing / total domination duality (set level)**: every open packing finset has
cardinality at most every total dominating finset. -/
theorem card_le_card_of_isOpenPacking_of_isTotalDominatingSet
    {G : SimpleGraph V} {S T : Finset V}
    (hS : G.IsOpenPacking (S : Set V))
    (hT : IsTotalDominatingSet G (T : Set V)) : S.card ≤ T.card := by
  classical
  have hwit : ∀ s ∈ S, ∃ t ∈ T, G.Adj s t := fun s _ ↦ hT s
  let f : V → V := fun s ↦ if hs : s ∈ S then (hwit s hs).choose else s
  refine Finset.card_le_card_of_injOn f (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
  · have hs' : s ∈ S := Finset.mem_coe.mp hs
    simpa [f, hs'] using (hwit s hs').choose_spec.1
  · have hs₁' : s₁ ∈ S := Finset.mem_coe.mp hs₁
    have hs₂' : s₂ ∈ S := Finset.mem_coe.mp hs₂
    have h₁ : G.Adj s₁ (f s₁) := by
      simpa [f, hs₁'] using (hwit s₁ hs₁').choose_spec.2
    have h₂ : G.Adj s₂ (f s₁) := by
      have h₂' : G.Adj s₂ (f s₂) := by
        simpa [f, hs₂'] using (hwit s₂ hs₂').choose_spec.2
      rwa [← heq] at h₂'
    exact hS.eq_of_adj hs₁ hs₂ h₁ h₂

/-- **Weak open packing / total domination duality**: every finite graph `G` without isolated
vertices satisfies $\rho_o(G) \le \gamma_t(G)$. -/
theorem HasNoIsolatedVertices.openPackingNumber_le_totalDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.openPackingNumber ≤ totalDominationNumber G := by
  obtain ⟨S, hS, hcS⟩ := G.exists_isOpenPacking_card_eq_openPackingNumber
  obtain ⟨T, hT, hcT⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  rw [← hcS, ← hcT]
  exact card_le_card_of_isOpenPacking_of_isTotalDominatingSet hS hT

/-- Graph isomorphisms preserve the open packing number. -/
theorem Iso.openPackingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.openPackingNumber = H.openPackingNumber := by
  rw [openPackingNumber_def, openPackingNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isOpenPacking_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isOpenPacking_image_iff (T : Set W)).mpr hT

end OpenPackingNumber

/-! ### 4. Efficient Open Domination -/

section EfficientOpenDomination

variable {V W : Type*}

/-- A vertex set `D` is an **efficient open dominating set** (total $1$-perfect code) of `G` if
every vertex in `G` has a unique open neighbor in `D`. -/
@[expose]
def IsEfficientOpenDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v, ∃! d, d ∈ D ∧ G.Adj v d

/-- Definitional expansion of `SimpleGraph.IsEfficientOpenDominatingSet`. -/
lemma isEfficientOpenDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    G.IsEfficientOpenDominatingSet D = ∀ v, ∃! d, d ∈ D ∧ G.Adj v d := rfl

/-- Unique-neighbor characterization of `SimpleGraph.IsEfficientOpenDominatingSet`. -/
@[grind =]
lemma isEfficientOpenDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    G.IsEfficientOpenDominatingSet D ↔ ∀ v, ∃! d, d ∈ D ∧ G.Adj v d := Iff.rfl

/-- Partition characterization of `SimpleGraph.IsEfficientOpenDominatingSet`: `D` is an efficient
open dominating set of `G` iff `{G.neighborSet u}_{u ∈ D}` covers `Set.univ` and is pairwise
disjoint. -/
theorem isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint
    (G : SimpleGraph V) (D : Set V) :
    G.IsEfficientOpenDominatingSet D ↔
      ((⋃ u ∈ D, G.neighborSet u) = Set.univ ∧ D.PairwiseDisjoint G.neighborSet) := by
  refine ⟨fun h ↦ ⟨Set.eq_univ_iff_forall.mpr fun v ↦ ?_, ?_⟩, fun ⟨hcov, hdisj⟩ v ↦ ?_⟩
  · obtain ⟨u, ⟨hu, hvu⟩, _⟩ := h v
    exact Set.mem_biUnion hu hvu.symm
  · intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨u, _, huniq⟩ := h v
    exact hne ((huniq u₁ ⟨hu₁, hv₁.symm⟩).trans (huniq u₂ ⟨hu₂, hv₂.symm⟩).symm)
  · have hv : v ∈ ⋃ u ∈ D, G.neighborSet u := hcov.symm ▸ Set.mem_univ v
    obtain ⟨u, hu, huv⟩ := Set.mem_iUnion₂.mp hv
    refine ⟨u, ⟨hu, huv.symm⟩, fun u' ⟨hu', huv'⟩ ↦ by_contra fun hne ↦ ?_⟩
    exact Set.disjoint_left.mp (hdisj hu' hu hne) huv'.symm huv

/-- Every efficient open dominating set is a dominating set. -/
theorem IsEfficientOpenDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) : G.IsDominatingSet D :=
  isDominatingSet_iff.mpr fun v ↦ Or.inr (hD v).exists

/-- Graph isomorphisms preserve and reflect efficient open dominating sets. -/
theorem Iso.isEfficientOpenDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    H.IsEfficientOpenDominatingSet (e '' D) ↔ G.IsEfficientOpenDominatingSet D := by
  simp only [isEfficientOpenDominatingSet_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨y, ⟨⟨d, hdD, rfl⟩, hadj⟩, huniq⟩ := h (e v)
    exact ⟨d, ⟨hdD, e.map_adj_iff.mp hadj⟩, fun d' ⟨hd'D, hadj'⟩ ↦
      e.injective (huniq (e d') ⟨⟨d', hd'D, rfl⟩, e.map_adj_iff.mpr hadj'⟩)⟩
  · obtain ⟨d, ⟨hdD, hadj⟩, huniq⟩ := h (e.symm w)
    refine ⟨e d, ⟨⟨d, hdD, rfl⟩, by simpa using e.map_adj_iff.mpr hadj⟩, ?_⟩
    rintro _ ⟨⟨d', hd'D, rfl⟩, hadj'⟩; congr 1
    exact huniq d' ⟨hd'D, e.map_adj_iff.mp (by simpa using hadj')⟩

/-- Decidability of `IsEfficientOpenDominatingSet` for a finset in a finite decidable graph. -/
instance decidableIsEfficientOpenDominatingSetCoe [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    Decidable (G.IsEfficientOpenDominatingSet (D : Set V)) :=
  decidable_of_iff' (∀ v : V, (D.filter fun d ↦ G.Adj v d).card = 1) <| by
    rw [isEfficientOpenDominatingSet_iff]
    refine forall_congr' fun v ↦ ?_
    rw [Finset.card_eq_one]
    refine ⟨fun ⟨d, hd, huniq⟩ ↦ ⟨d, Finset.ext fun x ↦ ?_⟩, fun ⟨d, hflt⟩ ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hxD, hxv⟩ ↦ huniq x ⟨hxD, hxv⟩, fun hxd ↦ hxd ▸ hd⟩
    · have hd := Finset.mem_filter.mp (hflt ▸ Finset.mem_singleton_self d)
      refine ⟨d, hd, fun x ⟨hxD, hxv⟩ ↦ ?_⟩
      simpa [hflt] using Finset.mem_filter.mpr ⟨hxD, hxv⟩

/-- A graph admitting an efficient open dominating set has no isolated vertices. -/
theorem IsEfficientOpenDominatingSet.hasNoIsolatedVertices {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) : G.HasNoIsolatedVertices := fun v ↦
  let ⟨u, ⟨_, hadj⟩, _⟩ := hD v
  ⟨u, hadj⟩

/-- Every efficient open dominating set `D` in `G` is an open packing in `G`. -/
lemma IsEfficientOpenDominatingSet.isOpenPacking {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) : G.IsOpenPacking D :=
  ((isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint
    G D).mp hD).2

/-- Every vertex of an efficient open dominating set `D` has a neighbor in `D`, so the paired
subset of `D` equals `D` itself. -/
theorem IsEfficientOpenDominatingSet.openPackingPaired_eq_self {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) : G.openPackingPaired D = D := by
  ext u
  simp only [mem_openPackingPaired, and_iff_left_iff_imp]
  intro _
  obtain ⟨w, hw, huw⟩ := hD u |>.exists
  exact ⟨w, huw, hw⟩

/-- In a finite graph `G`, any efficient open dominating finset `D` simultaneously achieves both
the total domination number and the open packing number: $|D| = \gamma_t(G) = \rho_o(G)$. -/
theorem IsEfficientOpenDominatingSet.card_eq_totalDominationNumber_eq_openPackingNumber
    [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsEfficientOpenDominatingSet (D : Set V)) :
    D.card = totalDominationNumber G ∧ totalDominationNumber G = G.openPackingNumber := by
  have hcov : (⋃ u ∈ (D : Set V), G.neighborSet u) = Set.univ :=
    ((isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint
      G (D : Set V)).mp hD).1
  have hdom : IsTotalDominatingSet G (D : Set V) :=
    (isTotalDominatingSet_iff_setNeighborSet_eq_univ G (D : Set V)).mpr hcov
  have h1 : totalDominationNumber G ≤ D.card :=
    totalDominationNumber_le_of_isTotalDominatingSet hdom
  have h2 : D.card ≤ G.openPackingNumber :=
    G.openPackingNumber_le_of_isOpenPacking hD.isOpenPacking
  have h3 : G.openPackingNumber ≤ totalDominationNumber G :=
    hD.hasNoIsolatedVertices.openPackingNumber_le_totalDominationNumber
  omega

/-- A graph `G` has **efficient open domination** (or admits a **total perfect code**) if there
exists an efficient open dominating set `D` of `G`. -/
@[expose]
def IsEfficientOpenDomination (G : SimpleGraph V) : Prop :=
  ∃ D : Set V, G.IsEfficientOpenDominatingSet D

/-- Any efficient open dominating set witnesses efficient open domination. -/
lemma IsEfficientOpenDominatingSet.isEfficientOpenDomination {G : SimpleGraph V} {D : Set V}
    (hD : G.IsEfficientOpenDominatingSet D) : G.IsEfficientOpenDomination :=
  ⟨D, hD⟩

/-- Partition characterization of `SimpleGraph.IsEfficientOpenDomination`: `G` has efficient open
domination iff there exists `D : Set V` whose open neighborhoods `{G.neighborSet u}_{u ∈ D}`
partition `Set.univ`. -/
lemma isEfficientOpenDomination_def (G : SimpleGraph V) :
    G.IsEfficientOpenDomination =
      ∃ D : Set V, (⋃ u ∈ D, G.neighborSet u) = Set.univ ∧
        D.PairwiseDisjoint G.neighborSet :=
  propext (exists_congr fun D ↦
    isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint G D)

/-- Equivalence between `SimpleGraph.IsEfficientOpenDomination` and existence of an
efficient open dominating set. -/
lemma isEfficientOpenDomination_iff_exists_isEfficientOpenDominatingSet (G : SimpleGraph V) :
    G.IsEfficientOpenDomination ↔ ∃ D : Set V, G.IsEfficientOpenDominatingSet D :=
  Iff.rfl

/-- Unique-neighbor characterization of `SimpleGraph.IsEfficientOpenDomination`: `G` has efficient
open domination iff there exists `D : Set V` such that every vertex `v : V` is adjacent to a unique
vertex `u ∈ D`. -/
theorem isEfficientOpenDomination_iff_existsUnique_adj (G : SimpleGraph V) :
    G.IsEfficientOpenDomination ↔ ∃ D : Set V, ∀ v : V, ∃! u ∈ D, G.Adj v u :=
  Iff.rfl

/-- Every graph admitting efficient open domination has no isolated vertices. -/
theorem IsEfficientOpenDomination.hasNoIsolatedVertices {G : SimpleGraph V}
    (hG : G.IsEfficientOpenDomination) : G.HasNoIsolatedVertices :=
  let ⟨_, hD⟩ := hG
  hD.hasNoIsolatedVertices

/-- Every efficient open dominating set `D` in `G` is an open packing in `G`. -/
lemma IsEfficientOpenDomination.isOpenPacking {G : SimpleGraph V} {D : Set V}
    (hD : (⋃ u ∈ D, G.neighborSet u) = Set.univ ∧ D.PairwiseDisjoint G.neighborSet) :
    G.IsOpenPacking D :=
  ((isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint
    G D).mpr hD).isOpenPacking

/-- Every vertex of an efficient open dominating set `D` has a neighbor in `D`, so the paired
subset of `D` equals `D` itself. -/
theorem IsEfficientOpenDomination.openPackingPaired_eq_self {G : SimpleGraph V} {D : Set V}
    (hD : (⋃ u ∈ D, G.neighborSet u) = Set.univ ∧ D.PairwiseDisjoint G.neighborSet) :
    G.openPackingPaired D = D :=
  ((isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint
    G D).mpr hD).openPackingPaired_eq_self

/-- In a finite graph `G`, any efficient open dominating finset `D` simultaneously achieves both
the total domination number and the open packing number: $|D| = \gamma_t(G) = \rho_o(G)$. -/
theorem IsEfficientOpenDomination.card_eq_totalDominationNumber_eq_openPackingNumber
    [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (hD : (⋃ u ∈ (D : Set V), G.neighborSet u) = Set.univ ∧
      (D : Set V).PairwiseDisjoint G.neighborSet) :
    D.card = totalDominationNumber G ∧ totalDominationNumber G = G.openPackingNumber :=
  ((isEfficientOpenDominatingSet_iff_biUnion_neighborSet_eq_univ_and_pairwiseDisjoint
    G (D : Set V)).mpr hD).card_eq_totalDominationNumber_eq_openPackingNumber

/-- Every finite graph with efficient open domination satisfies
$\gamma_t(G) = \rho_o(G)$. -/
theorem IsEfficientOpenDomination.totalDominationNumber_eq_openPackingNumber
    [Fintype V] {G : SimpleGraph V} (hG : G.IsEfficientOpenDomination) :
    totalDominationNumber G = G.openPackingNumber := by
  classical
  obtain ⟨D, hD⟩ := hG
  exact (IsEfficientOpenDominatingSet.card_eq_totalDominationNumber_eq_openPackingNumber
    (D := D.toFinset) (by simpa using hD)).2

/-- Graph isomorphisms preserve and reflect efficient open domination. -/
theorem Iso.isEfficientOpenDomination_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsEfficientOpenDomination ↔ H.IsEfficientOpenDomination :=
  ⟨fun ⟨D, hD⟩ ↦ ⟨e '' D, (e.isEfficientOpenDominatingSet_image_iff D).mpr hD⟩,
   fun ⟨E, hE⟩ ↦ ⟨e.symm '' E, (e.symm.isEfficientOpenDominatingSet_image_iff E).mpr hE⟩⟩

end EfficientOpenDomination

/-! ### 5. Positive and Negative Cycle Witnesses -/

section CycleWitnesses

/-- Positive witness: `{0, 1}` is an efficient open dominating set of `cycleGraph 4`. -/
theorem isEfficientOpenDominatingSet_cycleGraph_four_zero_one :
    (cycleGraph 4).IsEfficientOpenDominatingSet (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
  decide

/-- Positive witness: the `4`-cycle `cycleGraph 4` has efficient open domination (witnessed by
`{0, 1}`). -/
theorem isEfficientOpenDomination_cycleGraph_four : (cycleGraph 4).IsEfficientOpenDomination :=
  isEfficientOpenDominatingSet_cycleGraph_four_zero_one.isEfficientOpenDomination

/-- Positive witness: the `4`-cycle `cycleGraph 4` has open packing number `2`. -/
theorem openPackingNumber_cycleGraph_four : (cycleGraph 4).openPackingNumber = 2 := by
  have h :=
    isEfficientOpenDominatingSet_cycleGraph_four_zero_one
      |>.card_eq_totalDominationNumber_eq_openPackingNumber
  exact h.2.symm.trans h.1.symm

/-- Negative witness: the `3`-cycle `cycleGraph 3` has open packing number `1`. -/
theorem openPackingNumber_cycleGraph_three : (cycleGraph 3).openPackingNumber = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := (cycleGraph 3).exists_isOpenPacking_card_eq_openPackingNumber
    rw [← hcard, Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    have hdisj := (isOpenPacking_iff _ _).mp hS hu hv hne
    have hinter : ∃ w : Fin 3,
        w ∈ (cycleGraph 3).neighborSet u ∧ w ∈ (cycleGraph 3).neighborSet v := by
      simp only [mem_neighborSet]
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
    obtain ⟨w, hwu, hwv⟩ := hinter
    exact Set.disjoint_left.mp hdisj hwu hwv
  · simpa using (cycleGraph 3).openPackingNumber_le_of_isOpenPacking (S := {0}) (by simp)

/-- Negative witness: the `3`-cycle `cycleGraph 3` does not have efficient open domination. -/
theorem not_isEfficientOpenDomination_cycleGraph_three :
    ¬ (cycleGraph 3).IsEfficientOpenDomination := by
  classical
  rintro ⟨D, hD⟩
  have h := IsEfficientOpenDominatingSet.card_eq_totalDominationNumber_eq_openPackingNumber
    (D := D.toFinset) (by simpa using hD)
  have hDcard : D.toFinset.card = 1 := by
    rw [h.1, h.2, openPackingNumber_cycleGraph_three]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hDcard
  obtain ⟨x, ⟨hxD, hux⟩, _⟩ := hD u
  have hx_fin : x ∈ D.toFinset := Set.mem_toFinset.mpr hxD
  rw [hu, Finset.mem_singleton] at hx_fin
  exact (cycleGraph 3).loopless.irrefl _ (hx_fin ▸ hux)

end CycleWitnesses

end SimpleGraph
