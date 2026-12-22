module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.SimpleGraph.CoverGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.DPColoring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bipartite List Coloring, Maximal List-Covers, and Alon--Krivelevich Conjectures

Develops foundational exact list-assignment equivalences, greedy choosability bounds, canonical
reductions between list coloring and independent transversals of maximal list-covers / minimal
covered graphs, and the canonical open conjecture hierarchy of Alon--Krivelevich (1998) for
bipartite list coloring under standard Lean axioms:

1. **Exact list-assignment equivalence and greedy choosability**: characterization of
   `SimpleGraph.IsChoosable` via uniform-cardinality lists (`isChoosable_iff_forall_card_eq`),
   the greedy bound `χ_ℓ(G) ≤ Δ(G) + 1` (`isChoosable_maxDegree_add_one`,
   `listChromaticNumber_le_maxDegree_add_one`), and isomorphism invariance
   (`Iso.listChromaticNumber_eq`).
2. **List coloring, maximal list-covers, and minimal covered graph degree bounds**: equivalence of
   `L₀`-list-colorability with independent transversals of `G.maximalListCoverGraph L₀`
   (`maximalListCoverGraph_hasIndepTransversal_iff_isListColorable`), preservation of
   `IsBipartiteCoverGraph` under maximal list-covers and `minCoveredGraph`, transfer from general
   list-cover graphs to maximal list-covers
   (`IsListCoverGraph.exists_maximalListCoverGraph_hasIndepTransversal_imp`), and the matching
   degree inequalities `Δ(H) ≤ Δ(minCoveredGraph H L) ≤ k · Δ(H)` for correspondence- and
   partition-covers.
3. **Alon--Krivelevich (1998) conjectures and unconditional base cases**: the original `O(log₂ Δ)`
   and asymptotic `(1 + ε) log₂ Δ` bipartite choosability conjectures, the cover-graph reduction
   (`AlonKrivelevichReduxConjecture`), and the colour-degree generalizations
   (`AlonKrivelevichColourDegreeConjecture`, `AlonKrivelevichColourDegreeAsymptoticConjecture`),
   together with their equivalences (`alonKrivelevichConjecture_iff_redux`,
   `alonKrivelevichConjecture_iff_colourDegree`,
   `alonKrivelevichAsymptoticConjecture_iff_colourDegree`), unconditional acyclic bounds, and
   sharpness on `cycleGraph 4` (`K_{2,2}`).

## Main declarations

* Exact choosability & greedy bounds: `SimpleGraph.isChoosable_iff_forall_card_eq`,
  `SimpleGraph.isChoosable_succ_of_forall_degree_le`, `SimpleGraph.isChoosable_maxDegree_add_one`,
  `SimpleGraph.listChromaticNumber_le_maxDegree_add_one`,
  `SimpleGraph.Iso.listChromaticNumber_eq`.
* Cover-graph reductions & degree bounds: `SimpleGraph.ncard_listCoverPartition`,
  `SimpleGraph.maximalListCoverGraph_hasIndepTransversal_iff_isListColorable`,
  `SimpleGraph.maximalListCoverGraph_isBipartiteCoverGraph`,
  `SimpleGraph.IsCoverGraph.isCoverGraph_minCoveredGraph`,
  `SimpleGraph.IsListCoverGraph.isListCoverGraph_minCoveredGraph`,
  `SimpleGraph.IsBipartiteCoverGraph.isBipartiteCoverGraph_minCoveredGraph`,
  `SimpleGraph.IsListCoverGraph.exists_maximalListCoverGraph_hasIndepTransversal_imp`,
  `SimpleGraph.IsCorrespondenceCoverGraph.degree_le_minCoveredGraph_degree`,
  `SimpleGraph.IsCorrespondenceCoverGraph.maxDegree_le_minCoveredGraph_maxDegree`,
  `SimpleGraph.minCoveredGraph_maxDegree_le`.
* Alon--Krivelevich conjectures & equivalences: `SimpleGraph.AlonKrivelevichConjectureWith`,
  `SimpleGraph.AlonKrivelevichConjecture`, `SimpleGraph.AlonKrivelevichAsymptoticWith`,
  `SimpleGraph.AlonKrivelevichAsymptoticConjecture`,
  `SimpleGraph.AlonKrivelevichReduxConjectureWith`, `SimpleGraph.AlonKrivelevichReduxConjecture`,
  `SimpleGraph.AlonKrivelevichColourDegreeConjectureWith`,
  `SimpleGraph.AlonKrivelevichColourDegreeConjecture`,
  `SimpleGraph.AlonKrivelevichColourDegreeAsymptoticWith`,
  `SimpleGraph.AlonKrivelevichColourDegreeAsymptoticConjecture`,
  `SimpleGraph.alonKrivelevichConjectureWith_iff_fin`,
  `SimpleGraph.alonKrivelevichConjecture_iff_redux`,
  `SimpleGraph.alonKrivelevichConjecture_iff_colourDegree`,
  `SimpleGraph.alonKrivelevichAsymptoticConjecture_iff_colourDegree`.
* Base cases & witnesses: `SimpleGraph.IsAcyclic.listChromaticNumber_le_two`,
  `SimpleGraph.IsAcyclic.listChromaticNumber_le_two_mul_logb`,
  `SimpleGraph.IsAcyclic.hasIndepTransversal_of_isListCoverGraph`,
  `SimpleGraph.alonKrivelevich_witness_cycleGraph_four`,
  `SimpleGraph.two_le_of_alonKrivelevichConjectureWith`.

## References

* Stijn Cambie, Penny Haxell, Ross J. Kang, Ronen Wdowinski, *A precise condition for
  independent transversals in bipartite covers*, arXiv:2308.14778 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Exact List-Assignment Equivalence and Greedy Choosability -/

section ExactAndGreedy

variable {V W : Type*}

/-- A simple graph `G` is `k`-choosable if and only if it is `L`-list-colorable for every
list assignment `L` whose lists all have cardinality exactly `k`. -/
theorem isChoosable_iff_forall_card_eq (G : SimpleGraph V) (k : ℕ) :
    G.IsChoosable k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = k) → G.IsListColorable L := by
  classical
  constructor
  · intro hG L hL
    exact hG L fun v ↦ (hL v).ge
  · intro h L hL
    have hex : ∀ v : V, ∃ S ⊆ L v, S.card = k :=
      fun v ↦ Finset.exists_subset_card_eq (hL v)
    obtain ⟨c, hc_mem, hc_adj⟩ :=
      h (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
    exact ⟨c, fun v ↦ (hex v).choose_spec.1 (hc_mem v), hc_adj⟩

private lemma degree_induce_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.val := by
  classical
  rw [← (G.induce S).ncard_neighborSet, ← G.ncard_neighborSet]
  refine (Set.ncard_image_of_injective ((G.induce S).neighborSet v)
    Subtype.val_injective).symm.trans_le ?_
  exact Set.ncard_le_ncard (fun x ⟨y, hy, hyx⟩ ↦ hyx ▸ hy) (Set.toFinite _)

private lemma isChoosable_succ_of_forall_degree_le_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      Fintype.card V = n → (∀ v : V, G.degree v ≤ d) → G.IsChoosable (d + 1)
  | 0, V, _, G, _, _, hn, _ => fun _ _ ↦ by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    exact ⟨isEmptyElim, fun v ↦ isEmptyElim v, fun {u _} _ ↦ isEmptyElim u⟩
  | m + 1, V, _, G, _, d, hn, hdeg => by
    classical
    have hpos : 0 < Fintype.card V := hn ▸ Nat.succ_pos m
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    have hcard : Fintype.card ({v₀}ᶜ : Set V) = m := by
      have hadd := Set.ncard_add_ncard_compl ({v₀} : Set V)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hn] at hadd
      omega
    have hsub : ∀ x : ({v₀}ᶜ : Set V), (G.induce ({v₀}ᶜ : Set V)).degree x ≤ d :=
      fun x ↦ (degree_induce_le ({v₀}ᶜ : Set V) x).trans (hdeg x.val)
    exact isChoosable_succ_of_degree_le (hdeg v₀)
      (isChoosable_succ_of_forall_degree_le_aux m (G.induce ({v₀}ᶜ : Set V)) d hcard hsub)

/-- Every finite simple graph whose vertex degrees are all at most `d` is `(d + 1)`-choosable
via greedy list coloring. -/
theorem isChoosable_succ_of_forall_degree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) : G.IsChoosable (d + 1) :=
  isChoosable_succ_of_forall_degree_le_aux (Fintype.card V) G d rfl hdeg

/-- Every finite simple graph `G` is `(G.maxDegree + 1)`-choosable. -/
theorem isChoosable_maxDegree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsChoosable (G.maxDegree + 1) :=
  G.isChoosable_succ_of_forall_degree_le G.degree_le_maxDegree

/-- Every finite simple graph `G` satisfies `G.listChromaticNumber ≤ G.maxDegree + 1`. -/
theorem listChromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.listChromaticNumber ≤ G.maxDegree + 1 :=
  (G.listChromaticNumber_le_iff (G.maxDegree + 1)).mpr G.isChoosable_maxDegree_add_one

/-- Graph isomorphisms preserve the list chromatic number `SimpleGraph.listChromaticNumber`. -/
private theorem Iso.listChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.listChromaticNumber = H.listChromaticNumber := by
  simp only [listChromaticNumber_def]
  congr 1
  ext k
  exact e.isChoosable_iff

end ExactAndGreedy

/-! ### 2. Maximal List-Covers and Minimal Covered Graph Degree Bounds -/

section CoverReductions

variable {V W : Type*}

/-- Every fiber `listCoverPartition L₀ v` has cardinality `(L₀ v).card`. -/
theorem ncard_listCoverPartition (L₀ : V → Finset ℕ) (v : V) :
    (listCoverPartition L₀ v).ncard = (L₀ v).card := by
  let e : L₀ v ≃ listCoverPartition L₀ v :=
    { toFun := fun x ↦ ⟨⟨v, x⟩, mem_listCoverPartition.mpr rfl⟩
      invFun := fun p ↦ ⟨(p.val.2 : ℕ), by
        rcases p with ⟨⟨u, x⟩, hu⟩
        have huv : u = v := mem_listCoverPartition.mp hu
        subst huv
        exact x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨u, x⟩, hu⟩
        have huv : u = v := mem_listCoverPartition.mp hu
        subst huv
        rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- When all lists `L₀ v` are nonempty, `G.maximalListCoverGraph L₀` admits an independent
transversal for `listCoverPartition L₀` if and only if `G` is `L₀`-list-colorable. -/
theorem maximalListCoverGraph_hasIndepTransversal_iff_isListColorable {G : SimpleGraph V}
    {L₀ : V → Finset ℕ} (hne : ∀ v : V, (L₀ v).Nonempty) :
    (G.maximalListCoverGraph L₀).HasIndepTransversal (listCoverPartition L₀) ↔
      G.IsListColorable L₀ := by
  rw [hasIndepTransversal_iff_exists_choice
    (isPartitionMap_listCoverPartition hne).pairwiseDisjoint]
  constructor
  · rintro ⟨f, hf_mem, hf_indep⟩
    refine ⟨fun v ↦ ((f v).2 : ℕ), fun v ↦ ?_, fun u v huv heq ↦ ?_⟩
    · have hv : (f v).1 = v := mem_listCoverPartition.mp (hf_mem v)
      exact (congrArg (fun u ↦ ((f v).2 : ℕ) ∈ L₀ u) hv).mp (f v).2.property
    · have hu : (f u).1 = u := mem_listCoverPartition.mp (hf_mem u)
      have hv : (f v).1 = v := mem_listCoverPartition.mp (hf_mem v)
      have huv' : G.Adj (f u).1 (f v).1 := by rwa [hu, hv]
      exact hf_indep (maximalListCoverGraph_adj.mpr ⟨huv', heq⟩)
  · rintro ⟨c, hc_mem, hc_adj⟩
    refine ⟨fun v ↦ ⟨v, ⟨c v, hc_mem v⟩⟩, fun v ↦ mem_listCoverPartition.mpr rfl,
      fun u v hadj ↦ ?_⟩
    rw [maximalListCoverGraph_adj] at hadj
    exact hc_adj hadj.1 hadj.2

/-- If `(A_G, B_G)` is a complete bipartition of `G` and all lists `L₀ v` are nonempty, then
`G.maximalListCoverGraph L₀` is a bipartite-cover graph of `G` with lifted parts
`{p | p.1 ∈ A_G}` and `{p | p.1 ∈ B_G}`. -/
theorem maximalListCoverGraph_isBipartiteCoverGraph {G : SimpleGraph V} {A_G B_G : Set V}
    (hbip : G.IsBipartiteWith A_G B_G) (hcov : A_G ∪ B_G = Set.univ)
    {L₀ : V → Finset ℕ} (hne : ∀ v : V, (L₀ v).Nonempty) :
    (G.maximalListCoverGraph L₀).IsBipartiteCoverGraph G A_G B_G
      {p | p.1 ∈ A_G} {p | p.1 ∈ B_G} (listCoverPartition L₀) := by
  refine isBipartiteCoverGraph_iff.mpr
    ⟨(maximalListCoverGraph_isListCoverGraph G hne).isCoverGraph, hbip, hcov,
      ⟨Set.disjoint_left.mpr fun p hpA hpB ↦ Set.disjoint_left.mp hbip.disjoint hpA hpB,
        fun p q hadj ↦ hbip.mem_of_adj (maximalListCoverGraph_adj.mp hadj).1⟩,
      ?_, fun v hv p hp ↦ ?_, fun w hw p hp ↦ ?_⟩
  · ext p
    have hp : p.1 ∈ A_G ∪ B_G := by rw [hcov]; trivial
    simpa using hp
  · exact show p.1 ∈ A_G from (mem_listCoverPartition.mp hp).symm ▸ hv
  · exact show p.1 ∈ B_G from (mem_listCoverPartition.mp hp).symm ▸ hw

/-- Every cover graph `H` of `G` via `L` is also a cover graph of `minCoveredGraph H L`. -/
theorem IsCoverGraph.isCoverGraph_minCoveredGraph {H : SimpleGraph W} {G : SimpleGraph V}
    {L : V → Set W} (h : H.IsCoverGraph G L) :
    H.IsCoverGraph (minCoveredGraph H L) L := by
  refine isCoverGraph_iff.mpr ⟨h.isPartitionMap, fun u v hnot x hx y hy hadj ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    exact (isCoverGraph_iff.mp h).2 (G.loopless.irrefl u) x hx y hy hadj
  · exact hnot (minCoveredGraph_adj.mpr ⟨huv, x, hx, y, hy, hadj⟩)

/-- Every list-cover graph `H` of `G` via `L` is a list-cover graph of `minCoveredGraph H L`. -/
theorem IsListCoverGraph.isListCoverGraph_minCoveredGraph {H : SimpleGraph W} {G : SimpleGraph V}
    {L : V → Set W} (h : H.IsListCoverGraph G L) :
    H.IsListCoverGraph (minCoveredGraph H L) L :=
  let ⟨hcov, col, hcol⟩ := isListCoverGraph_iff.mp h
  isListCoverGraph_iff.mpr ⟨hcov.isCoverGraph_minCoveredGraph, col, hcol⟩

/-- Every bipartite-cover graph `H` of `G` via `L` remains a bipartite-cover graph over
`minCoveredGraph H L` with the same vertex partitions. -/
theorem IsBipartiteCoverGraph.isBipartiteCoverGraph_minCoveredGraph {H : SimpleGraph W}
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (h : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) :
    H.IsBipartiteCoverGraph (minCoveredGraph H L) A_G B_G A_H B_H L := by
  have hraw := isBipartiteCoverGraph_iff.mp h
  exact isBipartiteCoverGraph_iff.mpr
    ⟨h.isCoverGraph.isCoverGraph_minCoveredGraph, h.minCoveredGraph_isBipartiteWith,
      hraw.2.2⟩

/-- Any finite list-cover `H.IsListCoverGraph G L` reduces to an explicit list assignment
`L₀ : V → Finset ℕ` matching the part sizes `(L₀ v).card = (L v).ncard`, so that an independent
transversal of `G.maximalListCoverGraph L₀` yields an independent transversal of `H`. -/
theorem IsListCoverGraph.exists_maximalListCoverGraph_hasIndepTransversal_imp
    [Finite W] {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (h : H.IsListCoverGraph G L) :
    ∃ L₀ : V → Finset ℕ, (∀ v : V, (L₀ v).Nonempty) ∧
      (∀ v : V, (L₀ v).card = (L v).ncard) ∧
      ((G.maximalListCoverGraph L₀).HasIndepTransversal (listCoverPartition L₀) →
        H.HasIndepTransversal L) := by
  classical
  obtain ⟨hcov, col, hinj, hcol⟩ := isListCoverGraph_iff.mp h
  let L₀ : V → Finset ℕ := fun v ↦ (Set.toFinite (L v)).toFinset.image col
  refine ⟨L₀, fun v ↦ ?_, fun v ↦ ?_, fun hIT ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hcov.isPartitionMap.nonempty v
    exact ⟨col x, Finset.mem_image_of_mem col ((Set.Finite.mem_toFinset _).mpr hx)⟩
  · rw [Finset.card_image_of_injOn (fun x hx y hy ↦
        hinj v ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy)),
      ← Set.ncard_eq_toFinset_card (L v) (Set.toFinite (L v))]
  · have hne : ∀ v : V, (L₀ v).Nonempty := fun v ↦ by
      obtain ⟨x, hx⟩ := hcov.isPartitionMap.nonempty v
      exact ⟨col x, Finset.mem_image_of_mem col ((Set.Finite.mem_toFinset _).mpr hx)⟩
    obtain ⟨c, hc_mem, hc_adj⟩ :=
      (maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mp hIT
    have hex : ∀ v : V, ∃ x ∈ L v, col x = c v := fun v ↦ by
      obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp (hc_mem v)
      exact ⟨x, (Set.Finite.mem_toFinset _).mp hx, hcx⟩
    rw [hasIndepTransversal_iff_exists_choice hcov.isPartitionMap.pairwiseDisjoint]
    refine ⟨fun v ↦ (hex v).choose, fun v ↦ (hex v).choose_spec.1, fun u v hadj ↦ ?_⟩
    have huv : G.Adj u v :=
      hcov.adj_of_adj (hex u).choose_spec.1 (hex v).choose_spec.1 hadj
    exact hc_adj huv ((hex u).choose_spec.2.symm.trans
      ((hcol hadj).trans (hex v).choose_spec.2))

/-- In a correspondence-cover graph `H` of `G` with respect to `L`, every vertex `x ∈ L v` has
`H.degree x ≤ (minCoveredGraph H L).degree v`. -/
theorem IsCorrespondenceCoverGraph.degree_le_minCoveredGraph_degree [Fintype V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} {L : V → Set W}
    (h : H.IsCorrespondenceCoverGraph G L) [DecidableRel (minCoveredGraph H L).Adj]
    {v : V} {x : W} (hx : x ∈ L v) :
    H.degree x ≤ (minCoveredGraph H L).degree v := by
  classical
  have hpart := h.isCoverGraph.isPartitionMap
  let proj : W → V := fun y ↦ (hpart.existsUnique_mem y).choose
  have hproj_mem : ∀ y : W, y ∈ L (proj y) := fun y ↦ (hpart.existsUnique_mem y).choose_spec.1
  rw [← H.card_neighborFinset_eq_degree, ← (minCoveredGraph H L).card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn proj (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
  · have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy
    have hne : v ≠ proj y := fun hveq ↦
      (isCoverGraph_iff.mp h.isCoverGraph).2 (G.loopless.irrefl v) x hx y
        (hveq ▸ hproj_mem y) hxy
    exact ((minCoveredGraph H L).mem_neighborFinset v (proj y)).mpr
      (minCoveredGraph_adj.mpr ⟨hne, x, hx, y, hproj_mem y, hxy⟩)
  · have hxy₁ : H.Adj x y₁ := (H.mem_neighborFinset x y₁).mp hy₁
    have hxy₂ : H.Adj x y₂ := (H.mem_neighborFinset x y₂).mp hy₂
    have hne : v ≠ proj y₁ := fun hveq ↦
      (isCoverGraph_iff.mp h.isCoverGraph).2 (G.loopless.irrefl v) x hx y₁
        (hveq ▸ hproj_mem y₁) hxy₁
    exact (isCorrespondenceCoverGraph_iff.mp h).2 hne x hx y₁ (hproj_mem y₁) y₂
      (heq ▸ hproj_mem y₂) hxy₁ hxy₂

/-- In a correspondence-cover graph `H` of `G` with respect to `L`,
`H.maxDegree ≤ (minCoveredGraph H L).maxDegree`. -/
theorem IsCorrespondenceCoverGraph.maxDegree_le_minCoveredGraph_maxDegree [Fintype V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} {L : V → Set W}
    (h : H.IsCorrespondenceCoverGraph G L) [DecidableRel (minCoveredGraph H L).Adj] :
    H.maxDegree ≤ (minCoveredGraph H L).maxDegree := by
  refine H.maxDegree_le_of_forall_degree_le _ fun x ↦ ?_
  obtain ⟨v, hv, _⟩ := h.isCoverGraph.isPartitionMap.existsUnique_mem x
  exact (h.degree_le_minCoveredGraph_degree hv).trans
    ((minCoveredGraph H L).degree_le_maxDegree v)

/-- If `L` is a partition map with parts of size at most `k` and `H.maxDegree ≤ D`, then
`(minCoveredGraph H L).maxDegree ≤ k * D`. -/
theorem minCoveredGraph_maxDegree_le [Fintype V] [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {L : V → Set W} (hpart : IsPartitionMap L)
    [DecidableRel (minCoveredGraph H L).Adj] {k D : ℕ}
    (hsize : ∀ v : V, (L v).ncard ≤ k) (hdeg : H.maxDegree ≤ D) :
    (minCoveredGraph H L).maxDegree ≤ k * D :=
  (minCoveredGraph H L).maxDegree_le_of_forall_degree_le (k * D) fun v ↦
    minCoveredGraph_degree_le hpart (hsize v) fun x _ ↦ (H.degree_le_maxDegree x).trans hdeg

end CoverReductions

/-! ### 3. Alon--Krivelevich (1998) Conjectures, Equivalences, and Base Cases -/

section Conjectures

universe u

/-- Parametric **Alon--Krivelevich Conjecture** (Alon--Krivelevich 1998) with constant `C`:
every finite bipartite simple graph `G` with `2 ≤ G.maxDegree` satisfies
`(G.listChromaticNumber : ℝ) ≤ C * Real.logb 2 G.maxDegree`. -/
def AlonKrivelevichConjectureWith (C : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → 2 ≤ G.maxDegree →
      (G.listChromaticNumber : ℝ) ≤ C * Real.logb 2 G.maxDegree

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichConjectureWith`. -/
theorem alonKrivelevichConjectureWith_def (C : ℝ) :
    AlonKrivelevichConjectureWith.{u} C =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsBipartite → 2 ≤ G.maxDegree →
          (G.listChromaticNumber : ℝ) ≤ C * Real.logb 2 G.maxDegree) := by
  unfold AlonKrivelevichConjectureWith
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichConjectureWith`. -/
@[simp, grind =]
theorem alonKrivelevichConjectureWith_iff {C : ℝ} :
    AlonKrivelevichConjectureWith.{u} C ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsBipartite → 2 ≤ G.maxDegree →
          (G.listChromaticNumber : ℝ) ≤ C * Real.logb 2 G.maxDegree := by
  unfold AlonKrivelevichConjectureWith
  rfl

/-- **Alon--Krivelevich Conjecture** (Alon--Krivelevich 1998): there exists `C ≥ 1` such that
every finite bipartite simple graph `G` with `2 ≤ G.maxDegree` has
`χ_ℓ(G) ≤ C · log₂ Δ(G)`. -/
def AlonKrivelevichConjecture : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichConjectureWith.{u} C

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichConjecture`. -/
theorem alonKrivelevichConjecture_def :
    AlonKrivelevichConjecture.{u} =
      (∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichConjectureWith.{u} C) := by
  unfold AlonKrivelevichConjecture
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichConjecture`. -/
@[simp, grind =]
theorem alonKrivelevichConjecture_iff :
    AlonKrivelevichConjecture.{u} ↔
      ∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichConjectureWith.{u} C := by
  unfold AlonKrivelevichConjecture
  rfl

/-- Parametric asymptotic **Alon--Krivelevich Conjecture** with slack `ε` above threshold `Δ₀`:
every finite bipartite simple graph `G` with `Δ₀ ≤ G.maxDegree` satisfies
`(G.listChromaticNumber : ℝ) ≤ (1 + ε) * Real.logb 2 G.maxDegree`. -/
def AlonKrivelevichAsymptoticWith (ε : ℝ) (Δ₀ : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → Δ₀ ≤ G.maxDegree →
      (G.listChromaticNumber : ℝ) ≤ (1 + ε) * Real.logb 2 G.maxDegree

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichAsymptoticWith`. -/
theorem alonKrivelevichAsymptoticWith_def (ε : ℝ) (Δ₀ : ℕ) :
    AlonKrivelevichAsymptoticWith.{u} ε Δ₀ =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsBipartite → Δ₀ ≤ G.maxDegree →
          (G.listChromaticNumber : ℝ) ≤ (1 + ε) * Real.logb 2 G.maxDegree) := by
  unfold AlonKrivelevichAsymptoticWith
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichAsymptoticWith`. -/
@[simp, grind =]
theorem alonKrivelevichAsymptoticWith_iff {ε : ℝ} {Δ₀ : ℕ} :
    AlonKrivelevichAsymptoticWith.{u} ε Δ₀ ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsBipartite → Δ₀ ≤ G.maxDegree →
          (G.listChromaticNumber : ℝ) ≤ (1 + ε) * Real.logb 2 G.maxDegree := by
  unfold AlonKrivelevichAsymptoticWith
  rfl

/-- **Asymptotic Alon--Krivelevich Conjecture**: for every `ε > 0`, there exists `Δ₀ ≥ 2` such
that every finite bipartite graph with `Δ₀ ≤ G.maxDegree` satisfies
`χ_ℓ(G) ≤ (1 + ε) · log₂ Δ(G)`. -/
def AlonKrivelevichAsymptoticConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, 2 ≤ Δ₀ ∧ AlonKrivelevichAsymptoticWith.{u} ε Δ₀

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichAsymptoticConjecture`. -/
theorem alonKrivelevichAsymptoticConjecture_def :
    AlonKrivelevichAsymptoticConjecture.{u} =
      (∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, 2 ≤ Δ₀ ∧ AlonKrivelevichAsymptoticWith.{u} ε Δ₀) := by
  unfold AlonKrivelevichAsymptoticConjecture
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichAsymptoticConjecture`. -/
@[simp, grind =]
theorem alonKrivelevichAsymptoticConjecture_iff :
    AlonKrivelevichAsymptoticConjecture.{u} ↔
      ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, 2 ≤ Δ₀ ∧ AlonKrivelevichAsymptoticWith.{u} ε Δ₀ := by
  unfold AlonKrivelevichAsymptoticConjecture
  rfl

/-- Parametric cover-graph reformulation (`Redux`) of the Alon--Krivelevich conjecture with
constant `C`: every bipartite list-cover `H` of a finite bipartite graph `G` (`2 ≤ G.maxDegree`)
whose parts have size `⌈C * Real.logb 2 G.maxDegree⌉₊` admits an independent transversal. -/
def AlonKrivelevichReduxConjectureWith (C : ℝ) : Prop :=
  ∀ {V W : Type u} [Fintype V] [Finite W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
    G.IsBipartite → 2 ≤ G.maxDegree →
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
      (∀ v : V, (L v).ncard = ⌈C * Real.logb 2 G.maxDegree⌉₊) → H.HasIndepTransversal L

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichReduxConjectureWith`. -/
theorem alonKrivelevichReduxConjectureWith_def (C : ℝ) :
    AlonKrivelevichReduxConjectureWith.{u} C =
      (∀ {V W : Type u} [Fintype V] [Finite W] {G : SimpleGraph V} [DecidableRel G.Adj]
        {H : SimpleGraph W} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
        G.IsBipartite → 2 ≤ G.maxDegree →
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
          (∀ v : V, (L v).ncard = ⌈C * Real.logb 2 G.maxDegree⌉₊) →
          H.HasIndepTransversal L) := by
  unfold AlonKrivelevichReduxConjectureWith
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichReduxConjectureWith`. -/
@[simp, grind =]
theorem alonKrivelevichReduxConjectureWith_iff {C : ℝ} :
    AlonKrivelevichReduxConjectureWith.{u} C ↔
      ∀ {V W : Type u} [Fintype V] [Finite W] {G : SimpleGraph V} [DecidableRel G.Adj]
        {H : SimpleGraph W} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
        G.IsBipartite → 2 ≤ G.maxDegree →
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
          (∀ v : V, (L v).ncard = ⌈C * Real.logb 2 G.maxDegree⌉₊) →
          H.HasIndepTransversal L := by
  unfold AlonKrivelevichReduxConjectureWith
  rfl

/-- **Cover-Graph Redux of the Alon--Krivelevich Conjecture**: there exists `C ≥ 1` such that
`AlonKrivelevichReduxConjectureWith C` holds. -/
def AlonKrivelevichReduxConjecture : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichReduxConjectureWith.{u} C

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichReduxConjecture`. -/
theorem alonKrivelevichReduxConjecture_def :
    AlonKrivelevichReduxConjecture.{u} =
      (∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichReduxConjectureWith.{u} C) := by
  unfold AlonKrivelevichReduxConjecture
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichReduxConjecture`. -/
@[simp, grind =]
theorem alonKrivelevichReduxConjecture_iff :
    AlonKrivelevichReduxConjecture.{u} ↔
      ∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichReduxConjectureWith.{u} C := by
  unfold AlonKrivelevichReduxConjecture
  rfl

/-- Parametric **Colour-Degree Alon--Krivelevich Conjecture** with constant `C`: every bipartite
list-cover graph `H` with `H.maxDegree = D ≥ 2` and parts of size `⌈C * Real.logb 2 D⌉₊`
admits an independent transversal. -/
def AlonKrivelevichColourDegreeConjectureWith (C : ℝ) : Prop :=
  ∀ D : ℕ, 2 ≤ D →
    ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
      [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
        H.maxDegree = D → (∀ v : V, (L v).ncard = ⌈C * Real.logb 2 D⌉₊) →
        H.HasIndepTransversal L

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichColourDegreeConjectureWith`. -/
theorem alonKrivelevichColourDegreeConjectureWith_def (C : ℝ) :
    AlonKrivelevichColourDegreeConjectureWith.{u} C =
      (∀ D : ℕ, 2 ≤ D →
        ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
          [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
            H.maxDegree = D → (∀ v : V, (L v).ncard = ⌈C * Real.logb 2 D⌉₊) →
            H.HasIndepTransversal L) := by
  unfold AlonKrivelevichColourDegreeConjectureWith
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichColourDegreeConjectureWith`. -/
@[simp, grind =]
theorem alonKrivelevichColourDegreeConjectureWith_iff {C : ℝ} :
    AlonKrivelevichColourDegreeConjectureWith.{u} C ↔
      ∀ D : ℕ, 2 ≤ D →
        ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
          [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
            H.maxDegree = D → (∀ v : V, (L v).ncard = ⌈C * Real.logb 2 D⌉₊) →
            H.HasIndepTransversal L := by
  unfold AlonKrivelevichColourDegreeConjectureWith
  rfl

/-- **Colour-Degree Alon--Krivelevich Conjecture**: there exists `C ≥ 1` such that every
bipartite list-cover graph of maximum degree `D ≥ 2` with part sizes `⌈C · log₂ D⌉` admits an
independent transversal. -/
def AlonKrivelevichColourDegreeConjecture : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichColourDegreeConjectureWith.{u} C

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichColourDegreeConjecture`. -/
theorem alonKrivelevichColourDegreeConjecture_def :
    AlonKrivelevichColourDegreeConjecture.{u} =
      (∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichColourDegreeConjectureWith.{u} C) := by
  unfold AlonKrivelevichColourDegreeConjecture
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichColourDegreeConjecture`. -/
@[simp, grind =]
theorem alonKrivelevichColourDegreeConjecture_iff :
    AlonKrivelevichColourDegreeConjecture.{u} ↔
      ∃ C : ℝ, 1 ≤ C ∧ AlonKrivelevichColourDegreeConjectureWith.{u} C := by
  unfold AlonKrivelevichColourDegreeConjecture
  rfl

/-- Parametric asymptotic **Colour-Degree Alon--Krivelevich Conjecture** with slack `ε` above
threshold `D₀`. -/
def AlonKrivelevichColourDegreeAsymptoticWith (ε : ℝ) (D₀ : ℕ) : Prop :=
  ∀ D : ℕ, D₀ ≤ D →
    ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
      [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
        H.maxDegree = D → (∀ v : V, (L v).ncard = ⌈(1 + ε) * Real.logb 2 D⌉₊) →
        H.HasIndepTransversal L

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichColourDegreeAsymptoticWith`. -/
theorem alonKrivelevichColourDegreeAsymptoticWith_def (ε : ℝ) (D₀ : ℕ) :
    AlonKrivelevichColourDegreeAsymptoticWith.{u} ε D₀ =
      (∀ D : ℕ, D₀ ≤ D →
        ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
          [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
            H.maxDegree = D → (∀ v : V, (L v).ncard = ⌈(1 + ε) * Real.logb 2 D⌉₊) →
            H.HasIndepTransversal L) := by
  unfold AlonKrivelevichColourDegreeAsymptoticWith
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichColourDegreeAsymptoticWith`. -/
@[simp, grind =]
theorem alonKrivelevichColourDegreeAsymptoticWith_iff {ε : ℝ} {D₀ : ℕ} :
    AlonKrivelevichColourDegreeAsymptoticWith.{u} ε D₀ ↔
      ∀ D : ℕ, D₀ ≤ D →
        ∀ {V W : Type u} [Finite V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
          [DecidableRel H.Adj] {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
          H.IsBipartiteCoverGraph G A_G B_G A_H B_H L → H.IsListCoverGraph G L →
            H.maxDegree = D → (∀ v : V, (L v).ncard = ⌈(1 + ε) * Real.logb 2 D⌉₊) →
            H.HasIndepTransversal L := by
  unfold AlonKrivelevichColourDegreeAsymptoticWith
  rfl

/-- **Asymptotic Colour-Degree Alon--Krivelevich Conjecture**: for every `ε > 0`, there exists
`D₀ ≥ 2` such that every bipartite list-cover graph of maximum degree `D ≥ D₀` with part sizes
`⌈(1 + ε) · log₂ D⌉` admits an independent transversal. -/
def AlonKrivelevichColourDegreeAsymptoticConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 2 ≤ D₀ ∧ AlonKrivelevichColourDegreeAsymptoticWith.{u} ε D₀

/-- Definitional expansion of `SimpleGraph.AlonKrivelevichColourDegreeAsymptoticConjecture`. -/
theorem alonKrivelevichColourDegreeAsymptoticConjecture_def :
    AlonKrivelevichColourDegreeAsymptoticConjecture.{u} =
      (∀ ε : ℝ, 0 < ε →
        ∃ D₀ : ℕ, 2 ≤ D₀ ∧ AlonKrivelevichColourDegreeAsymptoticWith.{u} ε D₀) := by
  unfold AlonKrivelevichColourDegreeAsymptoticConjecture
  rfl

/-- Logical characterization of `SimpleGraph.AlonKrivelevichColourDegreeAsymptoticConjecture`. -/
@[simp, grind =]
theorem alonKrivelevichColourDegreeAsymptoticConjecture_iff :
    AlonKrivelevichColourDegreeAsymptoticConjecture.{u} ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ D₀ : ℕ, 2 ≤ D₀ ∧ AlonKrivelevichColourDegreeAsymptoticWith.{u} ε D₀ := by
  unfold AlonKrivelevichColourDegreeAsymptoticConjecture
  rfl

private lemma one_le_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 n := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

private lemma exists_isBipartiteWith_union_eq_univ {V : Type*} {G : SimpleGraph V}
    (h : G.IsBipartite) : ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ := by
  obtain ⟨c⟩ := h
  have htwo : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  refine ⟨{v | c v = 0}, {v | c v = 1}, ⟨Set.disjoint_left.mpr fun v h0 h1 ↦ ?_, ?_⟩, ?_⟩
  · change c v = 0 at h0; change c v = 1 at h1; rw [h0] at h1; cases h1
  · intro u v huv
    have hne : c u ≠ c v := c.valid huv
    rcases htwo (c u) with hu | hu <;> rcases htwo (c v) with hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (hne (hu.trans hv.symm)).elim
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact htwo (c v)

private lemma iso_isBipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

/-- `AlonKrivelevichConjectureWith.{u} C` is equivalent to its restriction to graphs on
`Fin n`. -/
theorem alonKrivelevichConjectureWith_iff_fin {C : ℝ} :
    AlonKrivelevichConjectureWith.{u} C ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsBipartite → 2 ≤ G.maxDegree →
          (G.listChromaticNumber : ℝ) ≤ C * Real.logb 2 G.maxDegree := by
  classical
  constructor
  · intro h n G _ hbip hΔ
    let iso : G.comap Equiv.ulift.{u} ≃g G :=
      { toEquiv := Equiv.ulift.{u}, map_rel_iff' := Iff.rfl }
    have h1 := h (G.comap Equiv.ulift.{u}) ((iso_isBipartite_iff iso).mpr hbip)
      (iso.maxDegree_eq.symm ▸ hΔ)
    rwa [iso.listChromaticNumber_eq, iso.maxDegree_eq] at h1
  · intro h V _ G _ hbip hΔ
    let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
    have h1 := h (Fintype.card V) (G.comap e.symm) ((iso_isBipartite_iff iso).mpr hbip)
      (iso.maxDegree_eq.symm ▸ hΔ)
    rwa [iso.listChromaticNumber_eq, iso.maxDegree_eq] at h1

/-- `AlonKrivelevichConjectureWith` is independent of the universe level `u`. -/
theorem alonKrivelevichConjectureWith_iff_univ.{v} {C : ℝ} :
    AlonKrivelevichConjectureWith.{u} C ↔ AlonKrivelevichConjectureWith.{v} C :=
  alonKrivelevichConjectureWith_iff_fin.trans alonKrivelevichConjectureWith_iff_fin.symm

/-- `AlonKrivelevichConjecture` is independent of the universe level `u`. -/
theorem alonKrivelevichConjecture_iff_univ.{v} :
    AlonKrivelevichConjecture.{u} ↔ AlonKrivelevichConjecture.{v} := by
  simp only [alonKrivelevichConjecture_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ alonKrivelevichConjectureWith_iff_univ

/-- For `1 ≤ C`, `AlonKrivelevichReduxConjectureWith C` holds if and only if every finite
bipartite graph `G` with `2 ≤ G.maxDegree` has
`G.listChromaticNumber ≤ ⌈C * Real.logb 2 G.maxDegree⌉₊`. -/
theorem alonKrivelevichReduxConjectureWith_iff_listChromaticNumber_le_ceil {C : ℝ} (hC : 1 ≤ C) :
    AlonKrivelevichReduxConjectureWith.{u} C ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsBipartite → 2 ≤ G.maxDegree →
          G.listChromaticNumber ≤ ⌈C * Real.logb 2 G.maxDegree⌉₊ := by
  constructor
  · intro h V _ G _ hbip hΔ
    rw [G.listChromaticNumber_le_iff, G.isChoosable_iff_forall_card_eq]
    intro L₀ hL₀
    have hk_pos : 1 ≤ ⌈C * Real.logb 2 G.maxDegree⌉₊ :=
      Nat.one_le_ceil_iff.mpr (by
        have hlog := one_le_logb_two_of_two_le hΔ
        nlinarith)
    have hne : ∀ v : V, (L₀ v).Nonempty := fun v ↦ Finset.card_pos.mp (by rw [hL₀ v]; omega)
    obtain ⟨A_G, B_G, hAG, hcov⟩ := exists_isBipartiteWith_union_eq_univ hbip
    have hIT := h hbip hΔ (maximalListCoverGraph_isBipartiteCoverGraph hAG hcov hne)
      (maximalListCoverGraph_isListCoverGraph G hne)
      (fun v ↦ (ncard_listCoverPartition L₀ v).trans (hL₀ v))
    exact (maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mp hIT
  · intro h V W _ _ G _ H A_G B_G A_H B_H L hbip hΔ _ hlist hcard
    have hchi := h G hbip hΔ
    rw [G.listChromaticNumber_le_iff] at hchi
    obtain ⟨L₀, hne, hL₀, himp⟩ := hlist.exists_maximalListCoverGraph_hasIndepTransversal_imp
    have hcol : G.IsListColorable L₀ := hchi L₀ fun v ↦ (hL₀ v).trans (hcard v) |>.ge
    exact himp ((maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mpr hcol)

/-- For any `1 ≤ C`, `AlonKrivelevichConjectureWith C` implies
`AlonKrivelevichReduxConjectureWith C`. -/
theorem AlonKrivelevichConjectureWith.redux {C : ℝ} (hC : 1 ≤ C)
    (h : AlonKrivelevichConjectureWith.{u} C) : AlonKrivelevichReduxConjectureWith.{u} C := by
  refine (alonKrivelevichReduxConjectureWith_iff_listChromaticNumber_le_ceil hC).mpr
    fun G _ hbip hΔ ↦ ?_
  have hreal : (G.listChromaticNumber : ℝ) ≤ (⌈C * Real.logb 2 G.maxDegree⌉₊ : ℝ) :=
    (h G hbip hΔ).trans (Nat.le_ceil _)
  exact Nat.cast_le.mp hreal

/-- For any `1 ≤ C`, `AlonKrivelevichReduxConjectureWith C` implies
`AlonKrivelevichConjectureWith (C + 1)`. -/
theorem AlonKrivelevichReduxConjectureWith.conjectureWith_add_one {C : ℝ} (hC : 1 ≤ C)
    (h : AlonKrivelevichReduxConjectureWith.{u} C) :
    AlonKrivelevichConjectureWith.{u} (C + 1) := by
  intro V _ G _ hbip hΔ
  have hchi := (alonKrivelevichReduxConjectureWith_iff_listChromaticNumber_le_ceil hC).mp h
    G hbip hΔ
  have hlog : (1 : ℝ) ≤ Real.logb 2 G.maxDegree := one_le_logb_two_of_two_le hΔ
  have hnn : 0 ≤ C * Real.logb 2 G.maxDegree := by nlinarith
  have hceil : (⌈C * Real.logb 2 G.maxDegree⌉₊ : ℝ) ≤ C * Real.logb 2 G.maxDegree + 1 :=
    (Nat.ceil_lt_add_one hnn).le
  have hle : (G.listChromaticNumber : ℝ) ≤ (⌈C * Real.logb 2 G.maxDegree⌉₊ : ℝ) := by
    exact_mod_cast hchi
  nlinarith

/-- Equivalence of the Alon--Krivelevich conjecture and its cover-graph redux formulation. -/
theorem alonKrivelevichConjecture_iff_redux :
    AlonKrivelevichConjecture.{u} ↔ AlonKrivelevichReduxConjecture.{u} :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, h.redux hC⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C + 1, by linarith, h.conjectureWith_add_one hC⟩⟩

private lemma poly_le_one_two_eight_pow : ∀ m : ℕ, 1 ≤ m → 36 * m ^ 2 ≤ 128 ^ m
  | 0, hm => by omega
  | 1, _ => by decide
  | m + 1, hm => by
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have ih := poly_le_one_two_eight_pow m hm1
      have hsq : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
      calc 36 * (m + 1) ^ 2 ≤ 4 * (36 * m ^ 2) := by omega
        _ ≤ 4 * 128 ^ m := Nat.mul_le_mul_left 4 ih
        _ ≤ 128 ^ (m + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by decide)

private lemma nine_sq_le_two_pow_seven {y : ℝ} (hy : 1 ≤ y) :
    9 * y ^ 2 ≤ (2 : ℝ) ^ (7 * y) := by
  let m : ℕ := ⌊y⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hy)
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have hy_le : y ≤ 2 * (m : ℝ) := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have h1 : 9 * y ^ 2 ≤ 36 * (m : ℝ) ^ 2 := by nlinarith
  have h2 : (36 : ℝ) * (m : ℝ) ^ 2 ≤ (128 : ℝ) ^ m := by
    exact_mod_cast poly_le_one_two_eight_pow m hm1
  have h3 : (128 : ℝ) ^ m = (2 : ℝ) ^ (7 * (m : ℝ)) := by
    have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [h128, ← pow_mul, ← Real.rpow_natCast]
    push_cast
    rfl
  have h4 : (2 : ℝ) ^ (7 * (m : ℝ)) ≤ (2 : ℝ) ^ (7 * y) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- For `1 ≤ C`, `AlonKrivelevichConjectureWith C` implies the colour-degree version
`AlonKrivelevichColourDegreeConjectureWith (8 * C ^ 2)`. -/
theorem AlonKrivelevichConjectureWith.colourDegreeWith {C : ℝ} (hC : 1 ≤ C)
    (h : AlonKrivelevichConjectureWith.{u} C) :
    AlonKrivelevichColourDegreeConjectureWith.{u} (8 * C ^ 2) := by
  classical
  intro D hD V W _ _ G H _ A_G B_G A_H B_H L hbip hlist hmax hcard
  cases nonempty_fintype V
  let G' := minCoveredGraph H L
  have hbip' := hbip.isBipartiteCoverGraph_minCoveredGraph
  have hlist' := hlist.isListCoverGraph_minCoveredGraph
  have hG'bip : G'.IsBipartite := (isBipartiteCoverGraph_iff.mp hbip').2.1.isBipartite
  have hD_le : D ≤ G'.maxDegree :=
    hmax ▸ hlist.isCorrespondenceCoverGraph.maxDegree_le_minCoveredGraph_maxDegree
  have hG'Δ : 2 ≤ G'.maxDegree := hD.trans hD_le
  let k : ℕ := ⌈(8 * C ^ 2) * Real.logb 2 D⌉₊
  have hlogD : (1 : ℝ) ≤ Real.logb 2 D := one_le_logb_two_of_two_le hD
  have hk_pos : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by nlinarith [sq_nonneg (C - 1)])
  have hG'max : G'.maxDegree ≤ k * D :=
    minCoveredGraph_maxDegree_le hlist.isCoverGraph.isPartitionMap
      (fun v ↦ (hcard v).le) hmax.le
  have hchi : (G'.listChromaticNumber : ℝ) ≤ C * Real.logb 2 G'.maxDegree :=
    h G' hG'bip hG'Δ
  have hlog_le : Real.logb 2 G'.maxDegree ≤ Real.logb 2 ((k * D : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hG'max)
  have hbound : C * Real.logb 2 ((k * D : ℕ) : ℝ) ≤ (k : ℝ) := by
    rw [← le_div_iff₀' (by linarith : 0 < C), Real.logb_le_iff_le_rpow (by norm_num)
      (by positivity)]
    let x : ℝ := Real.logb 2 D
    let y : ℝ := C * x
    have hx : 1 ≤ x := hlogD
    have hy : 1 ≤ y := by nlinarith
    have hDx : (D : ℝ) = (2 : ℝ) ^ x :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    have hk_ge : 8 * C ^ 2 * x ≤ (k : ℝ) := Nat.le_ceil _
    have hk_div : x + 7 * y ≤ (k : ℝ) / C := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hk_lt : (k : ℝ) < 8 * C ^ 2 * x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk_le9 : (k : ℝ) ≤ 9 * y ^ 2 := by
      have hCsq : 1 ≤ C ^ 2 := by nlinarith
      have h1 : 8 * C ^ 2 * x + 1 ≤ 9 * C ^ 2 * x := by nlinarith
      have h2 : 9 * C ^ 2 * x ≤ 9 * (C * x) ^ 2 := by nlinarith
      linarith
    calc ((k * D : ℕ) : ℝ) = (k : ℝ) * (D : ℝ) := by push_cast; rfl
      _ ≤ 9 * y ^ 2 * (D : ℝ) := mul_le_mul_of_nonneg_right hk_le9 (by positivity)
      _ ≤ (2 : ℝ) ^ (7 * y) * (2 : ℝ) ^ x := by
          rw [← hDx]
          exact mul_le_mul_of_nonneg_right (nine_sq_le_two_pow_seven hy) (by positivity)
      _ = (2 : ℝ) ^ (x + 7 * y) := by
          rw [add_comm, ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((k : ℝ) / C) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_div
  have hchi_le : G'.listChromaticNumber ≤ k :=
    Nat.cast_le.mp (hchi.trans ((mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans hbound))
  rw [G'.listChromaticNumber_le_iff] at hchi_le
  obtain ⟨L₀, hne, hL₀, himp⟩ := hlist'.exists_maximalListCoverGraph_hasIndepTransversal_imp
  have hcol : G'.IsListColorable L₀ := hchi_le L₀ fun v ↦ (hL₀ v).trans (hcard v) |>.ge
  exact himp ((maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mpr hcol)

private def sumGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl u, .inl v => G₁.Adj u v
    | .inr u, .inr v => G₂.Adj u v
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by rintro (a | a) h <;> simp_all⟩

private lemma sumGraph_neighborSet_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u : V₁) :
    (sumGraph G₁ G₂).neighborSet (.inl u) = Sum.inl '' G₁.neighborSet u := by
  ext (x | x) <;> simp [sumGraph]

private lemma sumGraph_neighborSet_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (w : V₂) :
    (sumGraph G₁ G₂).neighborSet (.inr w) = Sum.inr '' G₂.neighborSet w := by
  ext (x | x) <;> simp [sumGraph]

private lemma isChoosable_of_forall_bipartiteListCover_hasIndepTransversal
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hGbip : G.IsBipartite) (hΔ : 2 ≤ G.maxDegree) {k : ℕ} (hk : 1 ≤ k)
    (hcov : ∀ {V' W' : Type u} [Finite V'] [Fintype W']
      {G' : SimpleGraph V'} {H' : SimpleGraph W'} [DecidableRel H'.Adj]
      {A_G B_G : Set V'} {A_H B_H : Set W'} {L : V' → Set W'},
      H'.IsBipartiteCoverGraph G' A_G B_G A_H B_H L → H'.IsListCoverGraph G' L →
      H'.maxDegree = G.maxDegree → (∀ v : V', (L v).ncard = k) → H'.HasIndepTransversal L) :
    G.IsChoosable k := by
  classical
  rw [G.isChoosable_iff_forall_card_eq]
  intro L₀ hL₀
  let Δ := G.maxDegree
  let S := Fin 1 ⊕ Fin Δ
  let Kstar : SimpleGraph S := completeBipartiteGraph (Fin 1) (Fin Δ)
  let G' : SimpleGraph (V ⊕ S) := sumGraph G Kstar
  let L' : V ⊕ S → Finset ℕ := Sum.elim L₀ fun _ ↦ Finset.range k
  have hL'_card : ∀ v : V ⊕ S, (L' v).card = k := by
    rintro (v | w)
    · exact hL₀ v
    · simp [L']
  have hne : ∀ v : V ⊕ S, (L' v).Nonempty :=
    fun v ↦ Finset.card_pos.mp (by rw [hL'_card v]; omega)
  let H' := G'.maximalListCoverGraph L'
  obtain ⟨A_G, B_G, hAG, hcovG⟩ := exists_isBipartiteWith_union_eq_univ hGbip
  let A_S : Set S := Set.range Sum.inl
  let B_S : Set S := Set.range Sum.inr
  have hAS : Kstar.IsBipartiteWith A_S B_S := IsBipartiteWith.completeBipartiteGraph _ _
  have hcovS : A_S ∪ B_S = Set.univ := by
    ext (i | j) <;> simp [A_S, B_S]
  let A' : Set (V ⊕ S) := Sum.inl '' A_G ∪ Sum.inr '' A_S
  let B' : Set (V ⊕ S) := Sum.inl '' B_G ∪ Sum.inr '' B_S
  have hG'bip : G'.IsBipartiteWith A' B' := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro (u | u) huA huB
      · rcases huA with ⟨v, hvA, hvu⟩ | ⟨v, _, hvu⟩
        · rcases huB with ⟨w, hwB, hwu⟩ | ⟨w, _, hwu⟩
          · exact Set.disjoint_left.mp hAG.disjoint
              (Sum.inl.inj hvu ▸ hvA) (Sum.inl.inj hwu ▸ hwB)
          · cases hwu
        · cases hvu
      · rcases huA with ⟨v, _, hvu⟩ | ⟨v, hvA, hvu⟩
        · cases hvu
        · rcases huB with ⟨w, _, hwu⟩ | ⟨w, hwB, hwu⟩
          · cases hwu
          · exact Set.disjoint_left.mp hAS.disjoint
              (Sum.inr.inj hvu ▸ hvA) (Sum.inr.inj hwu ▸ hwB)
    · rintro (u | u) (v | v) huv
      · rcases hAG.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨Or.inl ⟨u, hu, rfl⟩, Or.inl ⟨v, hv, rfl⟩⟩
        · exact Or.inr ⟨Or.inl ⟨u, hu, rfl⟩, Or.inl ⟨v, hv, rfl⟩⟩
      · cases huv
      · cases huv
      · rcases hAS.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨Or.inr ⟨u, hu, rfl⟩, Or.inr ⟨v, hv, rfl⟩⟩
        · exact Or.inr ⟨Or.inr ⟨u, hu, rfl⟩, Or.inr ⟨v, hv, rfl⟩⟩
  have hcov' : A' ∪ B' = Set.univ := by
    ext (v | w)
    · have hv : v ∈ A_G ∪ B_G := by rw [hcovG]; trivial
      rcases hv with hv | hv <;> simp [A', B', hv]
    · have hw : w ∈ A_S ∪ B_S := by rw [hcovS]; trivial
      rcases hw with hw | hw <;> simp [A', B', hw]
  have hH'max : H'.maxDegree = G.maxDegree := by
    refine le_antisymm (H'.maxDegree_le_of_forall_degree_le G.maxDegree fun p ↦ ?_) ?_
    · have hp_deg : H'.degree p ≤ G'.degree p.1 := by
        rw [← H'.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn Sigma.fst (fun q hq ↦ ?_)
          (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        · have hadj := maximalListCoverGraph_adj.mp ((H'.mem_neighborFinset p q).mp hq)
          exact (G'.mem_neighborFinset p.1 q.1).mpr hadj.1
        · have hadj₁ := maximalListCoverGraph_adj.mp ((H'.mem_neighborFinset p q₁).mp hq₁)
          have hadj₂ := maximalListCoverGraph_adj.mp ((H'.mem_neighborFinset p q₂).mp hq₂)
          rcases q₁ with ⟨u₁, c₁⟩; rcases q₂ with ⟨u₂, c₂⟩
          dsimp at heq; subst heq
          congr 1; apply Subtype.ext; exact hadj₁.2.symm.trans hadj₂.2
      refine hp_deg.trans ?_
      rcases p.1 with u | (i | j)
      · have hdeg : G'.degree (.inl u) = G.degree u := by
          rw [← G'.ncard_neighborSet, ← G.ncard_neighborSet, sumGraph_neighborSet_inl,
            Set.ncard_image_of_injective _ Sum.inl_injective]
        exact hdeg ▸ G.degree_le_maxDegree u
      · have hdeg : G'.degree (.inr (.inl i)) = Δ := by
          rw [← G'.ncard_neighborSet, sumGraph_neighborSet_inr,
            Set.ncard_image_of_injective _ Sum.inr_injective]
          have hns : Kstar.neighborSet (.inl i) = Set.range Sum.inr := by
            ext (a | b) <;> simp [Kstar]
          rw [hns, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
        exact hdeg.le
      · have hdeg : G'.degree (.inr (.inr j)) = 1 := by
          rw [← G'.ncard_neighborSet, sumGraph_neighborSet_inr,
            Set.ncard_image_of_injective _ Sum.inr_injective]
          have hns : Kstar.neighborSet (.inr j) = {Sum.inl 0} := by
            ext (a | b)
            · simp [Kstar, Fin.eq_zero a]
            · simp [Kstar]
          rw [hns, Set.ncard_singleton]
        rw [hdeg]; omega
    · let p₀ : Σ v : V ⊕ S, L' v :=
        ⟨Sum.inr (Sum.inl 0), ⟨0, Finset.mem_range.mpr hk⟩⟩
      let f : Fin Δ → Σ v : V ⊕ S, L' v :=
        fun j ↦ ⟨Sum.inr (Sum.inr j), ⟨0, Finset.mem_range.mpr hk⟩⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
        Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst h))
      have hcard : Δ ≤ (H'.neighborFinset p₀).card :=
        (Fintype.card_fin Δ).symm.trans_le
          (Finset.card_le_card_of_injOn f (fun j _ ↦ ?_) (fun j₁ _ j₂ _ heq ↦ hf_inj heq))
      · exact hcard.trans
          ((H'.card_neighborFinset_eq_degree p₀).symm ▸ H'.degree_le_maxDegree p₀)
      · exact (H'.mem_neighborFinset p₀ (f j)).mpr
          (maximalListCoverGraph_adj.mpr ⟨by simp [G', sumGraph, Kstar, p₀, f], rfl⟩)
  have hIT := hcov (maximalListCoverGraph_isBipartiteCoverGraph hG'bip hcov' hne)
    (maximalListCoverGraph_isListCoverGraph G' hne) hH'max
    (fun v ↦ (ncard_listCoverPartition L' v).trans (hL'_card v))
  obtain ⟨c', hc'_mem, hc'_adj⟩ :=
    (maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mp hIT
  exact ⟨c' ∘ Sum.inl, fun v ↦ hc'_mem (.inl v), fun u v huv ↦ hc'_adj huv⟩

/-- For any `1 ≤ C`, `AlonKrivelevichColourDegreeConjectureWith C` implies
`AlonKrivelevichConjectureWith (C + 1)`. -/
theorem AlonKrivelevichColourDegreeConjectureWith.conjectureWith_add_one {C : ℝ} (hC : 1 ≤ C)
    (h : AlonKrivelevichColourDegreeConjectureWith.{u} C) :
    AlonKrivelevichConjectureWith.{u} (C + 1) := by
  intro V _ G _ hbip hΔ
  let k : ℕ := ⌈C * Real.logb 2 G.maxDegree⌉₊
  have hlog : (1 : ℝ) ≤ Real.logb 2 G.maxDegree := one_le_logb_two_of_two_le hΔ
  have hk_pos : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by nlinarith)
  have hchoos : G.IsChoosable k :=
    isChoosable_of_forall_bipartiteListCover_hasIndepTransversal G hbip hΔ hk_pos
      fun hbc hlc hmax hcard ↦ h G.maxDegree hΔ hbc hlc hmax hcard
  have hchi : G.listChromaticNumber ≤ k := (G.listChromaticNumber_le_iff k).mpr hchoos
  have hceil : (k : ℝ) ≤ C * Real.logb 2 G.maxDegree + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have hle : (G.listChromaticNumber : ℝ) ≤ (k : ℝ) := by exact_mod_cast hchi
  nlinarith

/-- Equivalence of the Alon--Krivelevich conjecture and its colour-degree generalization. -/
theorem alonKrivelevichConjecture_iff_colourDegree :
    AlonKrivelevichConjecture.{u} ↔ AlonKrivelevichColourDegreeConjecture.{u} :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨8 * C ^ 2, by nlinarith [sq_nonneg (C - 1)], h.colourDegreeWith hC⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C + 1, by linarith, h.conjectureWith_add_one hC⟩⟩

/-- Equivalence of the asymptotic Alon--Krivelevich conjecture and its asymptotic colour-degree
generalization. -/
theorem alonKrivelevichAsymptoticConjecture_iff_colourDegree :
    AlonKrivelevichAsymptoticConjecture.{u} ↔
      AlonKrivelevichColourDegreeAsymptoticConjecture.{u} := by
  classical
  constructor
  · intro h ε' hε'
    obtain ⟨Δ₀, hΔ₀, hAsym⟩ := h (ε' / 2) (by linarith)
    let δ : ℝ := (ε' / 2) / (1 + ε' / 2)
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    have hc_pos : 0 < Real.log 2 / (2 + ε') := div_pos (Real.log_pos (by norm_num)) (by linarith)
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_atTop hδ).bound hc_pos)
    refine ⟨max Δ₀ (max 2 ⌈X₀⌉₊), le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
    intro D hD V W _ _ G H _ A_G B_G A_H B_H L hbip hlist hmax hcard
    cases nonempty_fintype V
    have hD2 : 2 ≤ D := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hD
    have hDΔ₀ : Δ₀ ≤ D := (le_max_left _ _).trans hD
    have hDX₀ : X₀ ≤ (D : ℝ) :=
      (Nat.le_ceil X₀).trans (by exact_mod_cast (le_trans (le_max_right _ _)
        (le_max_right _ _)).trans hD)
    let G' := minCoveredGraph H L
    have hG'bip : G'.IsBipartite :=
      (isBipartiteCoverGraph_iff.mp hbip.isBipartiteCoverGraph_minCoveredGraph).2.1.isBipartite
    have hD_le : D ≤ G'.maxDegree :=
      hmax ▸ hlist.isCorrespondenceCoverGraph.maxDegree_le_minCoveredGraph_maxDegree
    have hG'Δ : Δ₀ ≤ G'.maxDegree := hDΔ₀.trans hD_le
    let k : ℕ := ⌈(1 + ε') * Real.logb 2 D⌉₊
    have hlogD : (1 : ℝ) ≤ Real.logb 2 D := one_le_logb_two_of_two_le hD2
    have hG'max : G'.maxDegree ≤ k * D :=
      minCoveredGraph_maxDegree_le hlist.isCoverGraph.isPartitionMap
        (fun v ↦ (hcard v).le) hmax.le
    have hchi : (G'.listChromaticNumber : ℝ) ≤ (1 + ε' / 2) * Real.logb 2 G'.maxDegree :=
      hAsym G' hG'bip hG'Δ
    have hk_le_rpow : (k : ℝ) ≤ (D : ℝ) ^ δ := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
      have hrpow_nn : 0 ≤ (D : ℝ) ^ δ := Real.rpow_nonneg hD_pos.le _
      have hb := hX₀ (D : ℝ) hDX₀
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hb
      have hlogb_le : (2 + ε') * Real.logb 2 D ≤ (D : ℝ) ^ δ := by
        rw [Real.logb, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
        calc (2 + ε') * Real.log (D : ℝ)
            ≤ (2 + ε') * ((Real.log 2 / (2 + ε')) * (D : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hb (by linarith)
          _ = (D : ℝ) ^ δ * Real.log 2 := by field_simp
      have hk_lt : (k : ℝ) < (1 + ε') * Real.logb 2 D + 1 :=
        Nat.ceil_lt_add_one (by nlinarith)
      linarith
    have hlog_le : Real.logb 2 G'.maxDegree ≤ (1 + δ) * Real.logb 2 D := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : Real.logb 2 G'.maxDegree ≤ Real.logb 2 ((k * D : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast hG'max)
      have h2 : ((k * D : ℕ) : ℝ) ≤ (D : ℝ) ^ (1 + δ) := by
        calc ((k * D : ℕ) : ℝ) = (k : ℝ) * (D : ℝ) := by push_cast; rfl
          _ ≤ (D : ℝ) ^ δ * (D : ℝ) := mul_le_mul_of_nonneg_right hk_le_rpow hD_pos.le
          _ = (D : ℝ) ^ (1 + δ) := by
              rw [add_comm, Real.rpow_add hD_pos, Real.rpow_one]
      have hk_pos : 0 < k := Nat.one_le_ceil_iff.mpr (by nlinarith)
      have h3 : Real.logb 2 ((k * D : ℕ) : ℝ) ≤ Real.logb 2 ((D : ℝ) ^ (1 + δ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      have h4 : Real.logb 2 ((D : ℝ) ^ (1 + δ)) = (1 + δ) * Real.logb 2 D :=
        Real.logb_rpow_eq_mul_logb_of_pos hD_pos
      linarith
    have hprod : (1 + ε' / 2) * (1 + δ) = 1 + ε' := by dsimp [δ]; field_simp; ring
    have hchi_le : G'.listChromaticNumber ≤ k := by
      refine Nat.cast_le.mp (hchi.trans ?_)
      calc (1 + ε' / 2) * Real.logb 2 G'.maxDegree
          ≤ (1 + ε' / 2) * ((1 + δ) * Real.logb 2 D) :=
            mul_le_mul_of_nonneg_left hlog_le (by linarith)
        _ = (1 + ε') * Real.logb 2 D := by rw [← mul_assoc, hprod]
        _ ≤ (k : ℝ) := Nat.le_ceil _
    rw [G'.listChromaticNumber_le_iff] at hchi_le
    obtain ⟨L₀, hne, hL₀, himp⟩ :=
      hlist.isListCoverGraph_minCoveredGraph.exists_maximalListCoverGraph_hasIndepTransversal_imp
    exact himp ((maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mpr
      (hchi_le L₀ fun v ↦ ((hL₀ v).trans (hcard v)).ge))
  · intro h ε' hε'
    obtain ⟨D₀, hD₀, hCD⟩ := h (ε' / 2) (by linarith)
    let m : ℕ := ⌈2 / ε'⌉₊
    refine ⟨max D₀ (2 ^ m), le_trans hD₀ (le_max_left _ _), ?_⟩
    intro V _ G _ hbip hΔ
    have hD₀_le : D₀ ≤ G.maxDegree := (le_max_left _ _).trans hΔ
    have h2m_le : 2 ^ m ≤ G.maxDegree := (le_max_right _ _).trans hΔ
    have hΔ2 : 2 ≤ G.maxDegree := hD₀.trans hD₀_le
    have hlog_ge : 2 / ε' ≤ Real.logb 2 G.maxDegree := by
      have hm_le : (m : ℝ) ≤ Real.logb 2 G.maxDegree := by
        have hpow : ((2 : ℕ) ^ m : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast h2m_le
        have h1 : Real.logb 2 ((2 : ℝ) ^ m) ≤ Real.logb 2 G.maxDegree :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
      exact (Nat.le_ceil _).trans hm_le
    let k : ℕ := ⌈(1 + ε' / 2) * Real.logb 2 G.maxDegree⌉₊
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 G.maxDegree := one_le_logb_two_of_two_le hΔ2
    have hk_pos : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by nlinarith)
    have hchoos : G.IsChoosable k :=
      isChoosable_of_forall_bipartiteListCover_hasIndepTransversal G hbip hΔ2 hk_pos
        fun hbc hlc hmax hcard ↦ hCD G.maxDegree hD₀_le hbc hlc hmax hcard
    have hchi : (G.listChromaticNumber : ℝ) ≤ (k : ℝ) :=
      by exact_mod_cast (G.listChromaticNumber_le_iff k).mpr hchoos
    have hk_lt : (k : ℝ) < (1 + ε' / 2) * Real.logb 2 G.maxDegree + 1 :=
      Nat.ceil_lt_add_one (by nlinarith)
    have hone_le : 1 ≤ (ε' / 2) * Real.logb 2 G.maxDegree := by
      rw [← div_le_iff₀' (by linarith : 0 < ε' / 2), one_div, inv_div]
      exact hlog_ge
    nlinarith

end Conjectures

section BaseCasesAndSharpness

variable {V W : Type*}

/-- Every finite acyclic simple graph (forest) has list chromatic number at most `2`. -/
theorem IsAcyclic.listChromaticNumber_le_two [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.listChromaticNumber ≤ 2 :=
  (G.listChromaticNumber_le_iff 2).mpr hG.isChoosable_two

/-- Every finite acyclic simple graph (forest) with `2 ≤ G.maxDegree` satisfies the `C = 2`
Alon--Krivelevich bound unconditionally. -/
theorem IsAcyclic.listChromaticNumber_le_two_mul_logb [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (hΔ : 2 ≤ G.maxDegree) :
    (G.listChromaticNumber : ℝ) ≤ 2 * Real.logb 2 G.maxDegree := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 G.maxDegree := one_le_logb_two_of_two_le hΔ
  have h2 : (G.listChromaticNumber : ℝ) ≤ 2 := by exact_mod_cast hG.listChromaticNumber_le_two
  linarith

/-- Every list-cover graph `H` over a finite forest `G` with all parts of size at least `2`
admits an independent transversal. -/
theorem IsAcyclic.hasIndepTransversal_of_isListCoverGraph [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {L : V → Set W} (hG : G.IsAcyclic)
    (hcov : H.IsListCoverGraph G L) (hsize : ∀ v : V, 2 ≤ (L v).ncard) :
    H.HasIndepTransversal L := by
  obtain ⟨L₀, hne, hL₀, himp⟩ := hcov.exists_maximalListCoverGraph_hasIndepTransversal_imp
  exact himp ((maximalListCoverGraph_hasIndepTransversal_iff_isListColorable hne).mpr
    (hG.isChoosable_two L₀ fun v ↦ (hsize v).trans_eq (hL₀ v).symm))

private def isoCycleFourK22 : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
  invFun
    | .inl 0 => 0
    | .inr 0 => 1
    | .inl 1 => 2
    | .inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with x | x <;> fin_cases x <;> rfl
  map_rel_iff' {a b} := by
    rw [completeBipartiteGraph_adj, cycleGraph_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- Sharpness witness on `C₄ = K_{2,2}` (`cycleGraph 4` and
`completeBipartiteGraph (Fin 2) (Fin 2)`): `C₄` is bipartite with maximum degree `2` and
`listChromaticNumber = 2 = 2 · log₂(2)`. -/
theorem alonKrivelevich_witness_cycleGraph_four :
    (cycleGraph 4).IsBipartite ∧ (cycleGraph 4).maxDegree = 2 ∧
      (cycleGraph 4).listChromaticNumber = 2 ∧
      ((cycleGraph 4).listChromaticNumber : ℝ) = 2 * Real.logb 2 (cycleGraph 4).maxDegree ∧
      Nonempty (cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsBipartite ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).listChromaticNumber = 2 ∧
      ∀ [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj],
        (completeBipartiteGraph (Fin 2) (Fin 2)).maxDegree = 2 := by
  have hK22_bip : (completeBipartiteGraph (Fin 2) (Fin 2)).IsBipartite :=
    IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2)
  have hC4_bip : (cycleGraph 4).IsBipartite :=
    (iso_isBipartite_iff isoCycleFourK22).mpr hK22_bip
  have hC4_reg : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦
    cycleGraph_degree_three_le (n := 1) (v := v)
  have hC4_deg : (cycleGraph 4).maxDegree = 2 := hC4_reg.maxDegree_eq
  have hC4_ch : (cycleGraph 4).listChromaticNumber = 2 := listChromaticNumber_cycleGraph_four
  have hK22_ch : (completeBipartiteGraph (Fin 2) (Fin 2)).listChromaticNumber = 2 :=
    isoCycleFourK22.listChromaticNumber_eq.symm.trans hC4_ch
  refine ⟨hC4_bip, hC4_deg, hC4_ch, ?_, ⟨isoCycleFourK22⟩, hK22_bip, hK22_ch, fun {_} ↦
    isoCycleFourK22.maxDegree_eq.symm.trans hC4_deg⟩
  rw [hC4_ch, hC4_deg]
  norm_num [Real.logb_self_eq_one]

/-- Any constant `C` satisfying `AlonKrivelevichConjectureWith C` must satisfy `2 ≤ C`
(witnessed by `cycleGraph 4 ≃g K_{2,2}`). -/
theorem two_le_of_alonKrivelevichConjectureWith.{u} {C : ℝ}
    (h : AlonKrivelevichConjectureWith.{u} C) : 2 ≤ C := by
  have hfin := alonKrivelevichConjectureWith_iff_fin.mp h
  obtain ⟨hbip, hdeg, hch, _, _⟩ := alonKrivelevich_witness_cycleGraph_four
  have hbound := hfin 4 (cycleGraph 4) hbip (by omega)
  rw [hch, hdeg] at hbound
  norm_num [Real.logb_self_eq_one] at hbound
  exact hbound

/-- `AlonKrivelevichConjectureWith 1` is false (`cycleGraph 4` requires `C ≥ 2`). -/
theorem not_alonKrivelevichConjectureWith_one.{u} : ¬ AlonKrivelevichConjectureWith.{u} 1 :=
  fun h ↦ by linarith [two_le_of_alonKrivelevichConjectureWith h]

end BaseCasesAndSharpness

end SimpleGraph
