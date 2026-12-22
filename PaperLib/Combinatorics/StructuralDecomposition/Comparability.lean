module

public import PaperLib.Combinatorics.SimpleGraph.EdgeCover
public import PaperLib.Combinatorics.StructuralDecomposition.Unipolar
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic

import PaperLib.Combinatorics.SetFamily.Sperner
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# Comparability Graphs, Generalized Split Coverings, and Closed-Interval Obstructions

This module develops comparability graphs (`SimpleGraph.IsComparability`) on arbitrary and finite
vertex types, proves Berge perfection of comparability graphs via Mirsky's chain-antichain
decomposition, establishes the Gyárfás–Marits–Tóth (2024) two-comparability edge covering theorem
for generalized split graphs, constructs closed-interval intersection graphs on ordered pairs as
chordal perfect graphs with arbitrarily large comparability covering number via `3`-uniform
hypergraph Ramsey theory, and supplies concrete separation witnesses (`C₄`, `C₅`, and the
`6`-vertex net graph `PaperLib.Combinatorics.IntervalGraph.netGraph` from
`PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic`):

1. **Comparability graphs and closure API (`def:sd_comparability`, `prop:sd_comparability_basic`)**:
   `SimpleGraph.IsComparability`, induced embedding pullback, induced subgraphs, isomorphism
   invariance, `⊥`, `⊤`, bipartite graphs, complete multipartite graphs, and cluster graphs.
2. **Perfection via Mirsky's theorem (`thm:sd_comparability_perfection`)**:
   `SimpleGraph.IsComparability.chromaticNumber_eq_cliqueNum` and
   `SimpleGraph.IsComparability.isPerfect`.
3. **Gyárfás–Marits–Tóth generalized split coverings (`thm:sd_gsp_comparability_cover`)**:
   `SimpleGraph.IsUnipolar.edgeCoveringNumber_isComparability_le_two`,
   `SimpleGraph.IsCoUnipolar.edgeCoveringNumber_isComparability_le_two`,
   `SimpleGraph.IsGeneralizedSplit.isEdgeCovering_isComparability_two`, and
   `SimpleGraph.IsGeneralizedSplit.edgeCoveringNumber_isComparability_le_two`.
4. **Closed-interval graphs and unbounded comparability covering number
   (`thm:sd_perfect_unbounded_comparability_cover`)**:
   `SimpleGraph.ClosedIntervalPair`, `SimpleGraph.closedIntervalPairGraph`, chordality and
   perfection, `3`-uniform Ramsey lower bound
   `SimpleGraph.lt_edgeCoveringNumber_isComparability_closedIntervalPairGraph`, and
   `SimpleGraph.exists_isPerfect_le_edgeCoveringNumber_isComparability`.
5. **Concrete separation witnesses (`rem:sd_comparability_witnesses`)**:
   `SimpleGraph.isComparability_cycleGraph_four`,
   `SimpleGraph.not_isComparability_cycleGraph_five`, and perfection vs. non-comparability of the
   `6`-vertex chordal net graph (`SimpleGraph.isPerfect_netGraph`,
   `SimpleGraph.not_isComparability_netGraph`).

## Main declarations

- `SimpleGraph.IsComparability`, `SimpleGraph.isComparability_def`,
  `SimpleGraph.isComparability_iff`, `SimpleGraph.Embedding.isComparability`,
  `SimpleGraph.IsComparability.induce`, `SimpleGraph.Iso.isComparability_iff`,
  `SimpleGraph.isComparability_bot`, `SimpleGraph.isComparability_top`,
  `SimpleGraph.IsBipartiteWith.isComparability`, `SimpleGraph.IsBipartite.isComparability`,
  `SimpleGraph.IsCompleteMultipartite.isComparability`,
  `SimpleGraph.IsClusterGraph.isComparability`.
- `SimpleGraph.IsComparability.chromaticNumber_eq_cliqueNum`,
  `SimpleGraph.IsComparability.isPerfect`.
- `SimpleGraph.IsUnipolar.edgeCoveringNumber_isComparability_le_two`,
  `SimpleGraph.IsCoUnipolar.edgeCoveringNumber_isComparability_le_two`,
  `SimpleGraph.IsGeneralizedSplit.isEdgeCovering_isComparability_two`,
  `SimpleGraph.IsGeneralizedSplit.edgeCoveringNumber_isComparability_le_two`.
- `SimpleGraph.ClosedIntervalPair`, `SimpleGraph.closedIntervalPairGraph`,
  `SimpleGraph.closedIntervalPairGraph_def`, `SimpleGraph.closedIntervalPairGraph_adj`,
  `SimpleGraph.isChordal_closedIntervalPairGraph`,
  `SimpleGraph.isPerfect_closedIntervalPairGraph`,
  `SimpleGraph.lt_edgeCoveringNumber_isComparability_closedIntervalPairGraph`,
  `SimpleGraph.exists_isPerfect_le_edgeCoveringNumber_isComparability`.
- `SimpleGraph.isComparability_cycleGraph_four`,
  `SimpleGraph.not_isComparability_cycleGraph_five`, `SimpleGraph.isPerfect_netGraph`,
  `SimpleGraph.not_isComparability_netGraph`.

## References

* Márton Marits, *Cover numbers by certain graph families*, arXiv:2412.08980 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open PaperLib.Combinatorics.IntervalGraph (netGraph isChordal_netGraph)

/-! ### 1. Comparability Graphs and Closure API -/

section ComparabilityAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G : SimpleGraph V` is a **comparability graph** if there exists a partial
order `r` on `V` such that two vertices are adjacent in `G` if and only if they are strictly
comparable under `r`. -/
def IsComparability (G : SimpleGraph V) : Prop :=
  ∃ r : PartialOrder V, ∀ u v : V, G.Adj u v ↔ r.lt u v ∨ r.lt v u

/-- Definitional expansion of `SimpleGraph.IsComparability`. -/
lemma isComparability_def (G : SimpleGraph V) :
    G.IsComparability =
      (∃ r : PartialOrder V, ∀ u v : V, G.Adj u v ↔ r.lt u v ∨ r.lt v u) := by
  rfl

-- `@[simp]` omitted on `isComparability_iff` so `isComparability_bot` and `isComparability_top`
-- stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsComparability`. -/
@[grind =]
theorem isComparability_iff :
    G.IsComparability ↔ ∃ r : PartialOrder V, ∀ u v : V, G.Adj u v ↔ r.lt u v ∨ r.lt v u :=
  Iff.rfl

private lemma isComparability_of_strict {G : SimpleGraph V} (lt : V → V → Prop)
    (hirrefl : ∀ x, ¬ lt x x) (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hadj : ∀ u v, G.Adj u v ↔ lt u v ∨ lt v u) : G.IsComparability := by
  have hasymm : ∀ ⦃x y⦄, lt x y → ¬ lt y x := fun x y hxy hyx ↦ hirrefl x (htrans hxy hyx)
  let r : PartialOrder V :=
    { le := fun x y ↦ x = y ∨ lt x y
      lt := lt
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr (htrans hxy hyz)
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | hxy
        · rfl
        · rcases hyx with rfl | hyx
          · rfl
          · exact (hasymm hxy hyx).elim
      lt_iff_le_not_ge := fun x y ↦ by
        refine ⟨fun hxy ↦ ⟨Or.inr hxy, fun hyx ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rcases hyx with rfl | hyx
          · exact hirrefl _ hxy
          · exact hasymm hxy hyx
        · exact h1.resolve_left fun hxy ↦ h2 (Or.inl hxy.symm) }
  exact isComparability_iff.mpr ⟨r, hadj⟩

private lemma ne_iff_wellOrderingRel_or {α : Type*} {x y : α} :
    x ≠ y ↔ WellOrderingRel x y ∨ WellOrderingRel y x := by
  refine ⟨fun hne ↦ ?_, fun h ↦ h.elim (fun hxy heq ↦ ?_) (fun hyx heq ↦ ?_)⟩
  · rcases trichotomous_of WellOrderingRel x y with hxy | rfl | hyx
    · exact .inl hxy
    · exact (hne rfl).elim
    · exact .inr hyx
  · exact irrefl_of WellOrderingRel x (heq ▸ hxy)
  · exact irrefl_of WellOrderingRel y (heq ▸ hyx)

/-- Pulling back along an induced graph embedding `H ↪g G` preserves comparability. -/
theorem Embedding.isComparability (f : H ↪g G) (hG : G.IsComparability) : H.IsComparability := by
  obtain ⟨r, hr⟩ := isComparability_iff.mp hG
  let r' : PartialOrder W :=
    { le := fun x y ↦ r.le (f x) (f y)
      lt := fun x y ↦ r.lt (f x) (f y)
      le_refl := fun x ↦ r.le_refl (f x)
      le_trans := fun _ _ _ hxy hyz ↦ r.le_trans _ _ _ hxy hyz
      le_antisymm := fun _ _ hxy hyx ↦ f.injective (r.le_antisymm _ _ hxy hyx)
      lt_iff_le_not_ge := fun x y ↦ r.lt_iff_le_not_ge (f x) (f y) }
  refine isComparability_iff.mpr ⟨r', fun u v ↦ ?_⟩
  rw [← f.map_adj_iff]
  exact hr (f u) (f v)

/-- Comparability is hereditary: every induced subgraph `G.induce S` of a comparability graph is
a comparability graph. -/
theorem IsComparability.induce (hG : G.IsComparability) (S : Set V) :
    (G.induce S).IsComparability :=
  (Embedding.induce S).isComparability hG

/-- Being a comparability graph is invariant under graph isomorphism. -/
theorem Iso.isComparability_iff (e : G ≃g H) : G.IsComparability ↔ H.IsComparability :=
  ⟨e.symm.toEmbedding.isComparability, e.toEmbedding.isComparability⟩

/-- The edgeless graph `⊥` on any vertex type is a comparability graph. -/
@[simp]
theorem isComparability_bot : (⊥ : SimpleGraph V).IsComparability :=
  isComparability_of_strict (fun _ _ ↦ False) (fun _ h ↦ h) (fun _ _ _ h _ ↦ h)
    fun _ _ ↦ ⟨fun h ↦ ((bot_adj _ _).mp h).elim, fun h ↦ h.elim False.elim False.elim⟩

/-- The complete graph `⊤` on any vertex type is a comparability graph. -/
@[simp]
theorem isComparability_top : (⊤ : SimpleGraph V).IsComparability :=
  isComparability_of_strict WellOrderingRel (irrefl_of WellOrderingRel)
    (fun _ _ _ ↦ trans_of WellOrderingRel)
    fun u v ↦ (top_adj u v).trans ne_iff_wellOrderingRel_or

/-- Every graph bipartite in sets `s` and `t` (`G.IsBipartiteWith s t`) is a comparability
graph. -/
theorem IsBipartiteWith.isComparability {s t : Set V} (h : G.IsBipartiteWith s t) :
    G.IsComparability := by
  refine isComparability_of_strict (fun x y ↦ x ∈ s ∧ y ∈ t ∧ G.Adj x y)
    (fun x hx ↦ hx.2.2.ne rfl)
    (fun _ _ _ hxy hyz ↦ (h.disjoint.le_bot ⟨hyz.1, hxy.2.1⟩).elim) fun u v ↦ ⟨fun huv ↦ ?_, ?_⟩
  · rcases h.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · exact Or.inl ⟨hus, hvt, huv⟩
    · exact Or.inr ⟨hvs, hut, huv.symm⟩
  · rintro (huv | hvu)
    · exact huv.2.2
    · exact hvu.2.2.symm

/-- Every bipartite graph is a comparability graph. -/
theorem IsBipartite.isComparability (hG : G.IsBipartite) : G.IsComparability :=
  let ⟨_, _, hst⟩ := hG.exists_isBipartiteWith
  hst.isComparability

/-- Every complete multipartite graph is a comparability graph. -/
theorem IsCompleteMultipartite.isComparability (hG : G.IsCompleteMultipartite) :
    G.IsComparability := by
  let S := hG.setoid
  refine isComparability_of_strict (fun x y ↦ WellOrderingRel (Quotient.mk S x) (Quotient.mk S y))
    (fun x ↦ irrefl_of WellOrderingRel _)
    (fun _ _ _ ↦ trans_of WellOrderingRel) fun u v ↦ ?_
  have hmk : Quotient.mk S u ≠ Quotient.mk S v ↔ G.Adj u v := by
    rw [ne_eq, Quotient.eq]
    change ¬ ¬ G.Adj u v ↔ G.Adj u v
    exact not_not
  rw [← hmk]
  exact ne_iff_wellOrderingRel_or

/-- Every cluster graph is a comparability graph. -/
theorem IsClusterGraph.isComparability (hG : G.IsClusterGraph) : G.IsComparability := by
  let S := hG.sameClusterSetoid
  refine isComparability_of_strict (fun x y ↦ S.r x y ∧ WellOrderingRel x y)
    (fun x h ↦ irrefl_of WellOrderingRel x h.2)
    (fun _ _ _ hxy hyz ↦ ⟨S.trans hxy.1 hyz.1, trans_of WellOrderingRel hxy.2 hyz.2⟩)
    fun u v ↦ ⟨fun hadj ↦ ?_, fun hlt ↦ ?_⟩
  · have hru : S.r u v := hG.sameClusterSetoid_r.mpr (Or.inr hadj)
    have hrv : S.r v u := hG.sameClusterSetoid_r.mpr (Or.inr hadj.symm)
    rcases ne_iff_wellOrderingRel_or.mp hadj.ne with huv | hvu
    · exact Or.inl ⟨hru, huv⟩
    · exact Or.inr ⟨hrv, hvu⟩
  · rcases hlt with ⟨hru, huv⟩ | ⟨hrv, hvu⟩
    · have hne : u ≠ v := fun heq ↦ irrefl_of WellOrderingRel u (heq ▸ huv)
      exact (hG.sameClusterSetoid_r.mp hru).resolve_left hne
    · have hne : v ≠ u := fun heq ↦ irrefl_of WellOrderingRel v (heq ▸ hvu)
      exact ((hG.sameClusterSetoid_r.mp hrv).resolve_left hne).symm

end ComparabilityAPI

/-! ### 2. Perfection of Comparability Graphs via Mirsky's Theorem -/

section Perfection

variable {V : Type*} {G : SimpleGraph V}

private lemma colorable_cliqueNum_of_partialOrder [Finite V] [PartialOrder V]
    (hr : ∀ u v : V, G.Adj u v ↔ u < v ∨ v < u) :
    G.Colorable G.cliqueNum := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  have hcf : ((Finset.univ : Finset V) : Set V).IsChainFree G.cliqueNum := by
    rw [Set.isChainFree_iff]
    intro f hf
    exfalso
    let s : Finset V := Finset.univ.image f
    have hcl : G.IsClique (s : Set V) := by
      intro x hx y hy hxy
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact (hr (f i) (f j)).mpr (Or.inl (hf hlt))
      · exact (hij heq).elim
      · exact (hr (f i) (f j)).mpr (Or.inr (hf hgt))
    have hcard : s.card = G.cliqueNum + 1 := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    have hle := hcl.card_le_cliqueNum
    omega
  obtain ⟨A, _, hanti, hunion⟩ :=
    Finset.isChainFree_coe_iff_exists_antichain_partition.mp hcf
  have hex : ∀ v : V, ∃ i : Fin G.cliqueNum, v ∈ A i := by
    intro v
    have hv : v ∈ Finset.univ.biUnion A := by
      rw [hunion]
      exact Finset.mem_univ v
    simpa [Finset.mem_biUnion] using hv
  choose c hc using hex
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv heq
  have hu : u ∈ A (c u) := hc u
  have hv : v ∈ A (c u) := heq ▸ hc v
  rcases (hr u v).mp huv with hlt | hlt
  · exact (hanti (c u)).not_lt hu hv hlt
  · exact (hanti (c u)).not_lt hv hu hlt

/-- On a finite vertex type, the chromatic number of any comparability graph equals its clique
number (proved via Mirsky's chain-antichain decomposition). -/
theorem IsComparability.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsComparability) :
    G.chromaticNumber = G.cliqueNum := by
  obtain ⟨r, hr⟩ := isComparability_iff.mp hG
  exact le_antisymm (@colorable_cliqueNum_of_partialOrder V G _ r hr).chromaticNumber_le
    G.cliqueNum_le_chromaticNumber

/-- **Berge Perfection of Comparability Graphs**: every comparability graph on an arbitrary vertex
type is perfect. -/
theorem IsComparability.isPerfect (hG : G.IsComparability) : G.IsPerfect := fun S hS ↦ by
  have hfin : Finite S := hS.to_subtype
  exact (hG.induce S).chromaticNumber_eq_cliqueNum

end Perfection

/-! ### 3. Gyárfás–Marits–Tóth Generalized Split Covering Theorem -/

section GeneralizedSplitCovering

variable {V : Type*} {G : SimpleGraph V}

private lemma isEdgeCovering_two_of_comparability {H₁ H₂ : SimpleGraph V}
    (h₁ : H₁.IsComparability) (h₂ : H₂.IsComparability) (hsup : H₁ ⊔ H₂ = G) :
    G.IsEdgeCovering IsComparability 2 := by
  refine (isEdgeCovering_iff _ _ _).mpr ⟨![H₁, H₂], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
  · rw [← hsup]
    ext u v
    simp only [iSup_adj, sup_adj, Fin.exists_fin_two]
    rfl

/-- Every unipolar graph is edge-covered by at most `2` comparability subgraphs. -/
theorem IsUnipolar.edgeCoveringNumber_isComparability_le_two (hG : G.IsUnipolar) :
    G.edgeCoveringNumber IsComparability ≤ 2 := by
  obtain ⟨A, B, hAB⟩ := isUnipolar_iff.mp hG
  let H₁ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let H₂ : SimpleGraph V := G.between A B
  have h₁_cluster : H₁.IsClusterGraph := by
    rw [isClusterGraph_iff_adj_trans]
    intro a b c hab hbc
    rcases hab.2 with ⟨haA, hbA⟩ | ⟨haB, hbB⟩
    · have hbB : b ∉ B := hAB.disjoint.notMem_of_mem_left hbA
      rcases hbc.2 with ⟨_, hcA⟩ | ⟨hbB', _⟩
      · rcases eq_or_ne a c with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr ⟨hAB.isClique haA hcA hne, Or.inl ⟨haA, hcA⟩⟩
      · exact (hbB hbB').elim
    · have hbA : b ∉ A := hAB.disjoint.notMem_of_mem_right hbB
      rcases hbc.2 with ⟨hbA', _⟩ | ⟨_, hcB⟩
      · exact (hbA hbA').elim
      · have h1 : (G.induce B).Adj ⟨a, haB⟩ ⟨b, hbB⟩ := hab.1
        have h2 : (G.induce B).Adj ⟨b, hbB⟩ ⟨c, hcB⟩ := hbc.1
        rcases (isClusterGraph_iff_adj_trans.mp hAB.isClusterGraph_induce) h1 h2 with heq | hadj
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr ⟨hadj, Or.inr ⟨haB, hcB⟩⟩
  have h₁_comp : H₁.IsComparability := h₁_cluster.isComparability
  have h₂_comp : H₂.IsComparability := (between_isBipartite hAB.disjoint).isComparability
  have hsup : H₁ ⊔ H₂ = G := by
    ext u v
    simp only [sup_adj, H₁, H₂, between_adj]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro (h | h) <;> exact h.1
    · rcases hAB.mem_or_mem u with huA | huB <;> rcases hAB.mem_or_mem v with hvA | hvB
      · exact Or.inl ⟨hadj, Or.inl ⟨huA, hvA⟩⟩
      · exact Or.inr ⟨hadj, Or.inl ⟨huA, hvB⟩⟩
      · exact Or.inr ⟨hadj, Or.inr ⟨huB, hvA⟩⟩
      · exact Or.inl ⟨hadj, Or.inr ⟨huB, hvB⟩⟩
  exact (isEdgeCovering_two_of_comparability h₁_comp h₂_comp hsup).edgeCoveringNumber_le

/-- Every co-unipolar graph is edge-covered by at most `2` comparability subgraphs. -/
theorem IsCoUnipolar.edgeCoveringNumber_isComparability_le_two (hG : G.IsCoUnipolar) :
    G.edgeCoveringNumber IsComparability ≤ 2 := by
  obtain ⟨A, B, hAB⟩ := isUnipolar_iff.mp (isCoUnipolar_iff.mp hG)
  have hA_indep : G.IsIndepSet A := G.isClique_compl.mp hAB.isClique
  have hB_cm : (G.induce B).IsCompleteMultipartite := by
    have hc := hAB.isClusterGraph_induce
    rwa [induce_compl, compl_isClusterGraph_iff] at hc
  let H₁ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ u ∈ B ∧ v ∈ B
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let H₂ : SimpleGraph V := G.between A B
  let S := hB_cm.setoid
  let lt₁ : V → V → Prop := fun u v ↦
    ∃ (hu : u ∈ B) (hv : v ∈ B), WellOrderingRel (Quotient.mk S ⟨u, hu⟩) (Quotient.mk S ⟨v, hv⟩)
  have h₁_comp : H₁.IsComparability := by
    refine isComparability_of_strict lt₁
      (fun _ ⟨_, _, h⟩ ↦ irrefl_of WellOrderingRel _ h)
      (fun _ _ _ ⟨hx, _, h1⟩ ⟨_, hz, h2⟩ ↦ ⟨hx, hz, trans_of WellOrderingRel h1 h2⟩)
      fun u v ↦ ⟨fun ⟨hadj, hu, hv⟩ ↦ ?_, fun hlt ↦ ?_⟩
    · have hne : Quotient.mk S ⟨u, hu⟩ ≠ Quotient.mk S ⟨v, hv⟩ := by
        rw [ne_eq, Quotient.eq]
        change ¬ ¬ (G.induce B).Adj ⟨u, hu⟩ ⟨v, hv⟩
        exact not_not.mpr hadj
      rcases ne_iff_wellOrderingRel_or.mp hne with huv | hvu
      · exact Or.inl ⟨hu, hv, huv⟩
      · exact Or.inr ⟨hv, hu, hvu⟩
    · rcases hlt with ⟨hu, hv, huv⟩ | ⟨hv, hu, hvu⟩
      · have hne : Quotient.mk S ⟨u, hu⟩ ≠ Quotient.mk S ⟨v, hv⟩ :=
          fun heq ↦ irrefl_of WellOrderingRel _ (heq ▸ huv)
        rw [ne_eq, Quotient.eq] at hne
        change ¬ ¬ (G.induce B).Adj ⟨u, hu⟩ ⟨v, hv⟩ at hne
        exact ⟨not_not.mp hne, hu, hv⟩
      · have hne : Quotient.mk S ⟨v, hv⟩ ≠ Quotient.mk S ⟨u, hu⟩ :=
          fun heq ↦ irrefl_of WellOrderingRel _ (heq ▸ hvu)
        rw [ne_eq, Quotient.eq] at hne
        change ¬ ¬ (G.induce B).Adj ⟨v, hv⟩ ⟨u, hu⟩ at hne
        exact ⟨(not_not.mp hne).symm, hu, hv⟩
  have h₂_comp : H₂.IsComparability := (between_isBipartite hAB.disjoint).isComparability
  have hsup : H₁ ⊔ H₂ = G := by
    ext u v
    simp only [sup_adj, H₁, H₂, between_adj]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro (h | h) <;> exact h.1
    · rcases hAB.mem_or_mem u with huA | huB <;> rcases hAB.mem_or_mem v with hvA | hvB
      · exact (hA_indep huA hvA hadj.ne hadj).elim
      · exact Or.inr ⟨hadj, Or.inl ⟨huA, hvB⟩⟩
      · exact Or.inr ⟨hadj, Or.inr ⟨huB, hvA⟩⟩
      · exact Or.inl ⟨hadj, huB, hvB⟩
  exact (isEdgeCovering_two_of_comparability h₁_comp h₂_comp hsup).edgeCoveringNumber_le

/-- **Gyárfás–Marits–Tóth (2024) Theorem 4**: every generalized split graph has comparability
edge-covering number at most `2`. -/
theorem IsGeneralizedSplit.edgeCoveringNumber_isComparability_le_two (hG : G.IsGeneralizedSplit) :
    G.edgeCoveringNumber IsComparability ≤ 2 :=
  (isGeneralizedSplit_iff.mp hG).elim IsUnipolar.edgeCoveringNumber_isComparability_le_two
    IsCoUnipolar.edgeCoveringNumber_isComparability_le_two

/-- Every generalized split graph admits a `2`-edge covering by comparability subgraphs. -/
theorem IsGeneralizedSplit.isEdgeCovering_isComparability_two (hG : G.IsGeneralizedSplit) :
    G.IsEdgeCovering IsComparability 2 :=
  (edgeCoveringNumber_le_coe_iff_of_bot isComparability_bot).mp
    hG.edgeCoveringNumber_isComparability_le_two

end GeneralizedSplitCovering

/-! ### 4. Closed-Interval Shift Graphs and Unbounded Comparability Covering Number -/

section ClosedIntervalShift

/-- Ordered endpoint pairs `p.1 < p.2` in `Fin n`, representing non-degenerate closed intervals
`[p.1, p.2]`. -/
abbrev ClosedIntervalPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The closed-interval intersection graph on `ClosedIntervalPair n`, joining distinct intervals
`[a, b]` and `[c, d]` iff `max a c ≤ min b d`. -/
def closedIntervalPairGraph (n : ℕ) : SimpleGraph (ClosedIntervalPair n) where
  Adj p q := p ≠ q ∧ max p.val.1 q.val.1 ≤ min p.val.2 q.val.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [max_comm, min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `SimpleGraph.closedIntervalPairGraph`. -/
instance instDecidableRelClosedIntervalPairGraphAdj (n : ℕ) :
    DecidableRel (closedIntervalPairGraph n).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p ≠ q ∧ max p.val.1 q.val.1 ≤ min p.val.2 q.val.2))

/-- Definitional expansion of `SimpleGraph.closedIntervalPairGraph`. -/
lemma closedIntervalPairGraph_def (n : ℕ) :
    closedIntervalPairGraph n =
      { Adj := fun p q : ClosedIntervalPair n ↦
          p ≠ q ∧ max p.val.1 q.val.1 ≤ min p.val.2 q.val.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [max_comm, min_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization of `SimpleGraph.closedIntervalPairGraph`. -/
@[simp, grind =]
theorem closedIntervalPairGraph_adj {n : ℕ} {p q : ClosedIntervalPair n} :
    (closedIntervalPairGraph n).Adj p q ↔ p ≠ q ∧ max p.val.1 q.val.1 ≤ min p.val.2 q.val.2 :=
  Iff.rfl

/-- Every closed-interval intersection graph `closedIntervalPairGraph n` is chordal. -/
theorem isChordal_closedIntervalPairGraph (n : ℕ) : (closedIntervalPairGraph n).IsChordal := by
  rw [isChordal_iff]
  intro u c hc hlen hcl
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.range c.length)
    (fun i ↦ (c.getVert i).val.2) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hk_lt : k < c.length := Finset.mem_range.mp hk_mem
  let i₁ : ℕ := if k = 0 then c.length - 1 else k - 1
  let i₂ : ℕ := if k + 1 = c.length then 0 else k + 1
  have hi₁_lt : i₁ < c.length := by
    dsimp [i₁]
    split_ifs <;> omega
  have hi₂_lt : i₂ < c.length := by
    dsimp [i₂]
    split_ifs <;> omega
  have hadj_left : (closedIntervalPairGraph n).Adj (c.getVert k) (c.getVert i₁) := by
    dsimp [i₁]
    split_ifs with hk0
    · subst hk0
      have hadj := c.adj_getVert_succ (i := c.length - 1) (by omega)
      rw [show c.length - 1 + 1 = c.length by omega, c.getVert_length] at hadj
      rw [c.getVert_zero]
      exact hadj.symm
    · have hadj := c.adj_getVert_succ (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at hadj
      exact hadj.symm
  have hadj_right : (closedIntervalPairGraph n).Adj (c.getVert k) (c.getVert i₂) := by
    dsimp [i₂]
    split_ifs with hkl
    · have hadj := c.adj_getVert_succ hk_lt
      rw [hkl, c.getVert_length] at hadj
      rw [c.getVert_zero]
      exact hadj
    · exact c.adj_getVert_succ hk_lt
  have hi_ne : i₁ ≠ i₂ := by
    dsimp [i₁, i₂]
    split_ifs <;> omega
  have hne₁₂ : c.getVert i₁ ≠ c.getVert i₂ := fun heq ↦
    hi_ne (hc.getVert_injOn' (by simp; omega) (by simp; omega) heq)
  have hmin₁ : (c.getVert k).val.2 ≤ (c.getVert i₁).val.2 :=
    hk_min i₁ (Finset.mem_range.mpr hi₁_lt)
  have hmin₂ : (c.getVert k).val.2 ≤ (c.getVert i₂).val.2 :=
    hk_min i₂ (Finset.mem_range.mpr hi₂_lt)
  have hleft_le : (c.getVert i₁).val.1 ≤ (c.getVert k).val.2 := by
    have h := (closedIntervalPairGraph_adj.mp hadj_left).2
    exact (le_max_right _ _).trans (h.trans (min_le_left _ _))
  have hright_le : (c.getVert i₂).val.1 ≤ (c.getVert k).val.2 := by
    have h := (closedIntervalPairGraph_adj.mp hadj_right).2
    exact (le_max_right _ _).trans (h.trans (min_le_left _ _))
  have hadj₁₂ : (closedIntervalPairGraph n).Adj (c.getVert i₁) (c.getVert i₂) :=
    closedIntervalPairGraph_adj.mpr ⟨hne₁₂,
      (max_le hleft_le hright_le).trans (le_min hmin₁ hmin₂)⟩
  obtain ⟨m, hm_lt, heq⟩ := c.mk_mem_edges_iff_exists.mp
    (hcl.mem_edges (c.getVert_mem_support i₁) (c.getVert_mem_support i₂) hadj₁₂)
  let m' : ℕ := if m + 1 = c.length then 0 else m + 1
  have hm'_lt : m' < c.length := by
    dsimp [m']
    split_ifs <;> omega
  have hm'_vert : c.getVert (m + 1) = c.getVert m' := by
    dsimp [m']
    split_ifs with hml
    · rw [hml, c.getVert_length, c.getVert_zero]
    · rfl
  rw [hm'_vert] at heq
  rcases Sym2.eq_iff.mp heq with ⟨hmi₁, hm'i₂⟩ | ⟨hmi₂, hm'i₁⟩
  · have hm_eq := hc.getVert_injOn' (by simp; omega) (by simp; omega) hmi₁
    have hm'_eq := hc.getVert_injOn' (by simp; omega) (by simp; omega) hm'i₂
    dsimp [i₁, i₂, m'] at hm_eq hm'_eq
    split_ifs at hm_eq hm'_eq <;> omega
  · have hm_eq := hc.getVert_injOn' (by simp; omega) (by simp; omega) hmi₂
    have hm'_eq := hc.getVert_injOn' (by simp; omega) (by simp; omega) hm'i₁
    dsimp [i₁, i₂, m'] at hm_eq hm'_eq
    split_ifs at hm_eq hm'_eq <;> omega

/-- Every closed-interval intersection graph `closedIntervalPairGraph n` is perfect. -/
theorem isPerfect_closedIntervalPairGraph (n : ℕ) : (closedIntervalPairGraph n).IsPerfect :=
  (isChordal_closedIntervalPairGraph n).isPerfect

private lemma orderEmbOfFin_three_eq {N : ℕ} {e : Finset (Fin N)} (he : e.card = 3)
    {x y z : Fin N} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e) (hxy : x < y) (hyz : y < z) :
    e.orderEmbOfFin he 0 = x ∧ e.orderEmbOfFin he 1 = y ∧ e.orderEmbOfFin he 2 = z := by
  have hsub : ({x, y, z} : Finset (Fin N)) ⊆ e := by
    simp [Finset.insert_subset_iff, hx, hy, hz]
  have hcard : ({x, y, z} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
    simp [hxy.ne, (hxy.trans hyz).ne]
  have heq : e = {x, y, z} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, he])).symm
  have hmem (i : Fin 3) : e.orderEmbOfFin he i ∈ ({x, y, z} : Finset (Fin N)) :=
    heq ▸ Finset.orderEmbOfFin_mem e he i
  have h0 := hmem 0
  have h1 := hmem 1
  have h2 := hmem 2
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  have h01 := (e.orderEmbOfFin he).strictMono (by decide : (0 : Fin 3) < 1)
  have h12 := (e.orderEmbOfFin he).strictMono (by decide : (1 : Fin 3) < 2)
  rw [Fin.lt_def] at hxy hyz h01 h12
  simp only [Fin.ext_iff] at h0 h1 h2 ⊢
  omega

/-- Lower bound for comparability edge coverings of closed-interval graphs via `3`-uniform
hypergraph Ramsey theory: for every `c : ℕ`, there exists `N : ℕ` such that
`closedIntervalPairGraph N` has comparability edge-covering number strictly greater than `c`. -/
theorem lt_edgeCoveringNumber_isComparability_closedIntervalPairGraph (c : ℕ) :
    ∃ N : ℕ, (c : ℕ∞) < (closedIntervalPairGraph N).edgeCoveringNumber IsComparability := by
  classical
  let N := Finset.hypergraphRamsey 3 (fun _ : Fin c × Bool ↦ 4)
  refine ⟨N, ?_⟩
  let G := closedIntervalPairGraph N
  have hN_ge_three : 3 ≤ N := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have : IsEmpty (Fin 0 × Bool) := inferInstance
      have hN3 : N = 3 := Finset.hypergraphRamsey_isEmpty 3 (fun _ : Fin 0 × Bool ↦ 4)
      omega
    · have : Nonempty (Fin c × Bool) := ⟨(⟨0, hc⟩, false)⟩
      obtain ⟨_, hi⟩ := Finset.exists_le_of_isHypergraphRamsey
        (Finset.isHypergraphRamsey_hypergraphRamsey 3 (fun _ : Fin c × Bool ↦ 4))
      omega
  have hne_bot : G ≠ ⊥ := by
    let p₀ : ClosedIntervalPair N := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.lt_def.mpr (by simp)⟩
    let p₁ : ClosedIntervalPair N := ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), Fin.lt_def.mpr (by simp)⟩
    have hadj : G.Adj p₀ p₁ := by
      refine closedIntervalPairGraph_adj.mpr ⟨fun h ↦ ?_, ?_⟩
      · have hv := congrArg (fun p : ClosedIntervalPair N ↦ p.val.1.val) h
        simp [p₀, p₁] at hv
      · simp [p₀, p₁, Fin.le_def]
    intro hbot
    rw [hbot] at hadj
    exact hadj
  rw [← not_le, edgeCoveringNumber_le_coe_iff_of_ne_bot hne_bot]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [isEdgeCovering_zero_iff]
    exact hne_bot
  · intro hcov
    obtain ⟨H, hH_comp, hH_sup⟩ := (isEdgeCovering_iff _ _ _).mp hcov
    choose r hr using fun i : Fin c ↦ isComparability_iff.mp (hH_comp i)
    let p₁Of (e : {e : Finset (Fin N) // e.card = 3}) : ClosedIntervalPair N :=
      ⟨(e.val.orderEmbOfFin e.property 0, e.val.orderEmbOfFin e.property 1),
        (e.val.orderEmbOfFin e.property).strictMono (by decide : (0 : Fin 3) < 1)⟩
    let p₂Of (e : {e : Finset (Fin N) // e.card = 3}) : ClosedIntervalPair N :=
      ⟨(e.val.orderEmbOfFin e.property 1, e.val.orderEmbOfFin e.property 2),
        (e.val.orderEmbOfFin e.property).strictMono (by decide : (1 : Fin 3) < 2)⟩
    have hex_i : ∀ e : {e : Finset (Fin N) // e.card = 3},
        ∃ i : Fin c, (H i).Adj (p₁Of e) (p₂Of e) := by
      intro e
      have hadjG : G.Adj (p₁Of e) (p₂Of e) := by
        have h01 := (e.val.orderEmbOfFin e.property).strictMono (by decide : (0 : Fin 3) < 1)
        have h12 := (e.val.orderEmbOfFin e.property).strictMono (by decide : (1 : Fin 3) < 2)
        refine closedIntervalPairGraph_adj.mpr ⟨fun heq ↦ ?_, ?_⟩
        · have hfst := congrArg (fun p : ClosedIntervalPair N ↦ p.val.1) heq
          exact h01.ne hfst
        · exact (max_le h01.le le_rfl).trans (le_min le_rfl h12.le)
      rw [← hH_sup, iSup_adj] at hadjG
      exact hadjG
    let col : {e : Finset (Fin N) // e.card = 3} → Fin c × Bool := fun e ↦
      let i := (hex_i e).choose
      (i, decide ((r i).lt (p₁Of e) (p₂Of e)))
    obtain ⟨⟨i, dir⟩, S, hScard, hSmono⟩ :=
      Finset.isHypergraphRamsey_iff.mp
        (Finset.isHypergraphRamsey_hypergraphRamsey 3 (fun _ : Fin c × Bool ↦ 4)) col
    let g := S.orderEmbOfFin hScard
    let a := g 0
    let b := g 1
    let c' := g 2
    let d := g 3
    have hab : a < b := g.strictMono (by decide : (0 : Fin 4) < 1)
    have hbc : b < c' := g.strictMono (by decide : (1 : Fin 4) < 2)
    have hcd : c' < d := g.strictMono (by decide : (2 : Fin 4) < 3)
    have haS : a ∈ S := Finset.orderEmbOfFin_mem S hScard 0
    have hbS : b ∈ S := Finset.orderEmbOfFin_mem S hScard 1
    have hcS : c' ∈ S := Finset.orderEmbOfFin_mem S hScard 2
    have hdS : d ∈ S := Finset.orderEmbOfFin_mem S hScard 3
    let I₁ : ClosedIntervalPair N := ⟨(a, b), hab⟩
    let I₂ : ClosedIntervalPair N := ⟨(b, c'), hbc⟩
    let I₃ : ClosedIntervalPair N := ⟨(c', d), hcd⟩
    have step_triple {x y z : Fin N} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
        (hxy : x < y) (hyz : y < z) :
        (H i).Adj ⟨(x, y), hxy⟩ ⟨(y, z), hyz⟩ ∧
          decide ((r i).lt ⟨(x, y), hxy⟩ ⟨(y, z), hyz⟩) = dir := by
      let e : Finset (Fin N) := {x, y, z}
      have he_card : e.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
        simp [hxy.ne, (hxy.trans hyz).ne]
      have he_sub : e ⊆ S := by
        simp [e, Finset.insert_subset_iff, hx, hy, hz]
      have hcol := (Finset.isUniformMono_iff.mp hSmono) e he_card he_sub
      obtain ⟨h0, h1, h2⟩ := orderEmbOfFin_three_eq he_card
        (by simp [e]) (by simp [e]) (by simp [e]) hxy hyz
      have hp1 : p₁Of ⟨e, he_card⟩ = ⟨(x, y), hxy⟩ := Subtype.ext (Prod.ext h0 h1)
      have hp2 : p₂Of ⟨e, he_card⟩ = ⟨(y, z), hyz⟩ := Subtype.ext (Prod.ext h1 h2)
      have hi_eq : (hex_i ⟨e, he_card⟩).choose = i := congrArg Prod.fst hcol
      have hdir_eq : decide ((r i).lt ⟨(x, y), hxy⟩ ⟨(y, z), hyz⟩) = dir := by
        have h2' := congrArg Prod.snd hcol
        dsimp [col] at h2'
        rwa [hi_eq, hp1, hp2] at h2'
      have hadj_e := (hex_i ⟨e, he_card⟩).choose_spec
      rw [hi_eq, hp1, hp2] at hadj_e
      exact ⟨hadj_e, hdir_eq⟩
    obtain ⟨hadj₁₂, hdir₁₂⟩ := step_triple haS hbS hcS hab hbc
    obtain ⟨hadj₂₃, hdir₂₃⟩ := step_triple hbS hcS hdS hbc hcd
    have hcomp₁₃ : (r i).lt I₁ I₃ ∨ (r i).lt I₃ I₁ := by
      cases hdir : dir
      · rw [hdir, decide_eq_false_iff_not] at hdir₁₂ hdir₂₃
        have h₂₁ : (r i).lt I₂ I₁ := ((hr i I₁ I₂).mp hadj₁₂).resolve_left hdir₁₂
        have h₃₂ : (r i).lt I₃ I₂ := ((hr i I₂ I₃).mp hadj₂₃).resolve_left hdir₂₃
        exact Or.inr (@lt_trans _ (r i).toPreorder _ _ _ h₃₂ h₂₁)
      · rw [hdir, decide_eq_true_eq] at hdir₁₂ hdir₂₃
        exact Or.inl (@lt_trans _ (r i).toPreorder _ _ _ hdir₁₂ hdir₂₃)
    have hadj₁₃_H : (H i).Adj I₁ I₃ := (hr i I₁ I₃).mpr hcomp₁₃
    have hadj₁₃_G : G.Adj I₁ I₃ := by
      rw [← hH_sup]
      exact le_iSup H i hadj₁₃_H
    have hmax := (closedIntervalPairGraph_adj.mp hadj₁₃_G).2
    have hle : c' ≤ b := (le_max_right a c').trans (hmax.trans (min_le_left b d))
    exact hbc.not_ge hle

/-- **Gyárfás–Marits–Tóth (2024) Theorem 8**: for every `k : ℕ`, there exists a finite perfect
simple graph `H` on `Fin n` with comparability edge-covering number at least `k`. -/
theorem exists_isPerfect_le_edgeCoveringNumber_isComparability (k : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.IsPerfect ∧ (k : ℕ∞) ≤ H.edgeCoveringNumber IsComparability := by
  obtain ⟨N, hlt⟩ := lt_edgeCoveringNumber_isComparability_closedIntervalPairGraph k
  let G := closedIntervalPairGraph N
  let e : ClosedIntervalPair N ≃ Fin (Fintype.card (ClosedIntervalPair N)) :=
    Fintype.equivFin (ClosedIntervalPair N)
  let H : SimpleGraph (Fin (Fintype.card (ClosedIntervalPair N))) := G.comap e.symm
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by simp [H] }
  have hH_perf : H.IsPerfect := (iso.isPerfect_iff).mp (isPerfect_closedIntervalPairGraph N)
  have hcov_eq : G.edgeCoveringNumber IsComparability = H.edgeCoveringNumber IsComparability :=
    iso.edgeCoveringNumber_eq
      (fun K _ hK ↦ Embedding.isComparability
        (⟨⟨iso.symm, iso.symm.injective⟩, fun {_ _} ↦ Iff.rfl⟩ : K.comap iso.symm ↪g K) hK)
      (fun K _ hK ↦ Embedding.isComparability
        (⟨⟨iso, iso.injective⟩, fun {_ _} ↦ Iff.rfl⟩ : K.comap iso ↪g K) hK)
  refine ⟨Fintype.card (ClosedIntervalPair N), H, hH_perf, ?_⟩
  rw [← hcov_eq]
  exact hlt.le

end ClosedIntervalShift

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- Positive witness: the `4`-cycle `cycleGraph 4` is a comparability graph (being bipartite). -/
theorem isComparability_cycleGraph_four : (cycleGraph 4).IsComparability := by
  have hbip : (cycleGraph 4).IsBipartite := by
    refine ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv heq
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | exact absurd heq (by decide)
  exact hbip.isComparability

/-- Negative witness: the `5`-cycle `cycleGraph 5` is not a comparability graph (failing Berge
perfection). -/
theorem not_isComparability_cycleGraph_five : ¬ (cycleGraph 5).IsComparability :=
  fun h ↦ not_isPerfect_cycleGraph_five h.isPerfect

/-- The net graph `PaperLib.Combinatorics.IntervalGraph.netGraph` is perfect. -/
theorem isPerfect_netGraph : netGraph.IsPerfect :=
  isChordal_netGraph.isPerfect

private lemma not_middle_of_netGraph_leaf {r : PartialOrder (Fin 6)}
    (hr : ∀ u v : Fin 6, netGraph.Adj u v ↔ r.lt u v ∨ r.lt v u)
    {a b c w : Fin 6} (hab : r.lt a b) (hbc : r.lt b c)
    (hbw : netGraph.Adj b w) (haw : ¬ netGraph.Adj a w) (hcw : ¬ netGraph.Adj c w) : False := by
  rcases (hr b w).mp hbw with hlt | hlt
  · exact haw ((hr a w).mpr (Or.inl (@lt_trans _ r.toPreorder _ _ _ hab hlt)))
  · exact hcw ((hr c w).mpr (Or.inr (@lt_trans _ r.toPreorder _ _ _ hlt hbc)))

/-- Negative witness: `PaperLib.Combinatorics.IntervalGraph.netGraph` is a `6`-vertex chordal
(hence perfect) graph that is not a comparability graph. -/
theorem not_isComparability_netGraph : ¬ netGraph.IsComparability := by
  rintro ⟨r, hr⟩
  have h01 : netGraph.Adj 0 1 := by decide
  have h12 : netGraph.Adj 1 2 := by decide
  have h02 : netGraph.Adj 0 2 := by decide
  rcases (hr 0 1).mp h01 with r01 | r10 <;>
    rcases (hr 1 2).mp h12 with r12 | r21 <;>
      rcases (hr 0 2).mp h02 with r02 | r20
  · exact not_middle_of_netGraph_leaf hr r01 r12 (by decide : netGraph.Adj 1 4)
      (by decide) (by decide)
  · exact @lt_irrefl _ r.toPreorder _ (@lt_trans _ r.toPreorder _ _ _ r01
      (@lt_trans _ r.toPreorder _ _ _ r12 r20))
  · exact not_middle_of_netGraph_leaf hr r02 r21 (by decide : netGraph.Adj 2 5)
      (by decide) (by decide)
  · exact not_middle_of_netGraph_leaf hr r20 r01 (by decide : netGraph.Adj 0 3)
      (by decide) (by decide)
  · exact not_middle_of_netGraph_leaf hr r10 r02 (by decide : netGraph.Adj 0 3)
      (by decide) (by decide)
  · exact not_middle_of_netGraph_leaf hr r12 r20 (by decide : netGraph.Adj 2 5)
      (by decide) (by decide)
  · exact @lt_irrefl _ r.toPreorder _ (@lt_trans _ r.toPreorder _ _ _ r21
      (@lt_trans _ r.toPreorder _ _ _ r10 r02))
  · exact not_middle_of_netGraph_leaf hr r21 r10 (by decide : netGraph.Adj 1 4)
      (by decide) (by decide)

end Witnesses

end SimpleGraph
