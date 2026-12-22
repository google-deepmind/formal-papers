module

import PaperLib.Statistics.Causal.AridClosureReachability
import PaperLib.Statistics.Causal.AridDistrictTelescoping
import PaperLib.Statistics.Causal.NestedKernelReconstruction
public import PaperLib.Statistics.Causal.PairwiseNestedConstraints

/-!
# Maximal Arid Equivalence of Discrete Nested Markov Models

This module proves the maximal arid equivalence theorem
`ProbabilityTheory.MixedGraph.isNestedMarkov_aridProjection_iff` for finite acyclic directed mixed
graphs under standard Lean axioms, derives its directional consequences for nested Markov
membership and pairwise nested constraints, and establishes the acyclicity-sharpness
counterexample `ProbabilityTheory.MixedGraph.cyclicBowGraphFinTwo_sharpness`.

## Main definitions

- `ProbabilityTheory.MixedGraph.cyclicBowGraphFinTwo`

## Main results

- `ProbabilityTheory.MixedGraph.isNestedMarkov_aridProjection_iff`,
  `ProbabilityTheory.MixedGraph.IsNestedMarkov.aridProjection`,
  `ProbabilityTheory.MixedGraph.IsNestedMarkov.of_aridProjection`,
  `ProbabilityTheory.MixedGraph.IsADMG.hasNestedConstraint_iff_not_aridProjection_adj`,
  `ProbabilityTheory.MixedGraph.IsADMG.hasNestedConstraint_iff_not_denselyConnected`
- `ProbabilityTheory.MixedGraph.aridProjection_eq_self_of_bidir_eq_bot`,
  `ProbabilityTheory.MixedGraph.isNestedMarkov_aridProjection_iff_of_bidir_eq_bot`,
  `ProbabilityTheory.MixedGraph.cyclicBowGraphFinTwo_sharpness`

## References

* I. Shpitser, R. J. Evans, and T. S. Richardson, "Acyclic Linear SEMs Obey the Nested Markov
  Property", *Proceedings of the 34th Conference on Uncertainty in Artificial Intelligence*
  (UAI 2018), AUAI Press, pp. 735–745, 2018, Theorem 1.
* T. S. Richardson, R. J. Evans, J. M. Robins, and I. Shpitser, "Nested Markov Properties for
  Acyclic Directed Mixed Graphs", *The Annals of Statistics*, vol. 51, no. 1, pp. 334–361, 2023,
  doi:10.1214/22-AOS2253.
* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set
open scoped BigOperators

namespace ProbabilityTheory

namespace MixedGraph

section MaximalAridEquivalence
variable {V : Type*} {α : V → Type*}

private lemma isNestedMarkov_of_aridProjection' [Fintype V] [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] {G : MixedGraph V} (hG : G.IsADMG) {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hnm : G.aridProjection.IsNestedMarkov p) : G.IsNestedMarkov p := by
  classical
  obtain ⟨hne, q, hq_univ, hkern, hstep, hfac⟩ := isNestedMarkov_iff.mp hnm
  let _ := hne
  refine isNestedMarkov_iff.mpr ⟨hne, q, hq_univ, ?_, ?_, ?_⟩
  · intro R hR
    have hR' := PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.aridProjection hR
    refine ⟨?_, (hkern hR').2.mono ?_⟩
    · by_cases hRu : R = Set.univ
      · exact hRu ▸ hq_univ ▸ (isCADMGKernel_univ_iff.mpr hp)
      · exact (hkern hR').1
    · rw [PaperLib.ProbabilityTheory.MixedGraph.aridProjection_parentSet_eq_of_isReachableSet hR]
  · intro S hS r hfix x
    have hs := hstep
      (PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.aridProjection hS)
      (PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.isFixableIn_aridProjection hS hfix) x
    rwa [← PaperLib.ProbabilityTheory.MixedGraph.markovBlanket_fixSet_compl_aridProjection_eq
      hS hfix] at hs
  · intro R hR x
    have hqR := hfac (PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.aridProjection hR) x
    rw [PaperLib.ProbabilityTheory.MixedGraph.inducedDistricts_aridProjection_eq_biUnion hR,
      Finset.prod_biUnion (fun D₁ h₁ D₂ h₂ hne' ↦
        PaperLib.ProbabilityTheory.MixedGraph.disjoint_inducedDistricts_aridProjection_of_ne
          h₁ h₂ hne')] at hqR
    rw [hqR]
    exact Finset.prod_congr rfl fun D hD ↦
      (hfac (PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.aridProjection
        (hG.isReachableSet_of_mem_inducedDistricts hR hD)) x).symm

private lemma multiset_prod_map_sum {ι β : Type*} [CommMonoid β]
    (s : Finset ι) (m : ι → Multiset (Set V)) (f : Set V → β) :
    ((∑ i ∈ s, m i).map f).prod = ∏ i ∈ s, ((m i).map f).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, ih]

private lemma bidir_reachable_fixSet_compl_of_isBidirectedConnected {G : MixedGraph V}
    {C : Set V} (hconn : G.IsBidirectedConnected C) {r u : V} (hr : r ∈ C) (hu : u ∈ C) :
    (G.fixSet Cᶜ).bidir.Reachable r u := by
  rw [isBidirectedConnected_iff] at hconn
  obtain ⟨p⟩ := hconn.2 hr hu
  suffices ∀ {a b : C}, (G.bidir.induce C).Walk a b →
      (G.fixSet Cᶜ).bidir.Reachable a.val b.val from this p
  intro a b q
  induction q with
  | nil => exact .refl _
  | @cons a b _ hadj _ ih =>
    have h : (G.fixSet Cᶜ).bidir.Adj a.val b.val :=
      (G.bidir_fixSet_adj Cᶜ a.val b.val).mpr
        ⟨notMem_compl_iff.mpr a.property, notMem_compl_iff.mpr b.property, hadj⟩
    exact h.reachable.trans ih

private lemma isNestedMarkov_aridProjection_of_pos' [Fintype V] [∀ v, Fintype (α v)]
    {G : MixedGraph V} (hG : G.IsADMG) {p : (∀ v, α v) → ℝ}
    (hnm : G.IsNestedMarkov p) (hp_pos : ∀ x, 0 < p x) : G.aridProjection.IsNestedMarkov p := by
  classical
  obtain ⟨hne, q, hq_univ, hkern, hstep, hfac⟩ := isNestedMarkov_iff.mp hnm
  have hq_pos : ∀ ⦃R : Set V⦄, G.IsReachableSet R → ∀ x, 0 < q R x := by
    intro R hR x
    obtain ⟨seq, hseq⟩ := isReachableSet_iff.mp hR
    exact (IsNestedMarkov.eq_fixSeqKernel_of_pos hp_pos hq_univ hstep hseq).2 x
  have hq_mprod : ∀ ⦃R : Set V⦄, G.IsReachableSet R → ∀ x,
      ((G.inducedDistricts R).val.map (fun A ↦ q A x)).prod = q R x := by
    intro R hR x
    rw [← Finset.prod_eq_multiset_prod, ← hfac hR x]
  let qIntr : Set V → (∀ v, α v) → ℝ := fun D x ↦ q (G.closure D) x / q (G.closure D \ D) x
  refine PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isNestedMarkov_of_intrinsicKernels
    hG.aridProjection qIntr ?_ ?_ ?_ ?_
  · intro D hD x
    exact div_pos
      (hq_pos (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_closure_of_arid
        hG hD).isReachableSet x)
      (hq_pos (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff
        hG hD) x)
  · intro D hD
    let C := G.closure D
    have hC_reach :=
      (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_closure_of_arid
        hG hD).isReachableSet
    have hCs_reach :=
      PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff hG hD
    have hC_eq :=
      PaperLib.ProbabilityTheory.MixedGraph.IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hD
    have hsub : C ∪ G.parentSet C ⊆ D ∪ G.aridProjection.parentSet D := by
      intro u hu
      rcases hu with huC | hupa
      · dsimp only [C] at huC
        rw [hC_eq, Set.mem_iUnion₂] at huC
        obtain ⟨d, hdD, hud⟩ := huC
        by_cases heq : u = d
        · exact .inl (heq ▸ hdD)
        · exact .inr (mem_parentSet_iff.mpr ⟨d, hdD, (aridProjection_dir_adj G u d).mpr
            (PaperLib.ProbabilityTheory.MixedGraph.parentSet_vertexClosure_of_mem_ne hud heq)⟩)
      · obtain ⟨c, hcC, huc⟩ := mem_parentSet_iff.mp hupa
        dsimp only [C] at hcC
        rw [hC_eq, Set.mem_iUnion₂] at hcC
        obtain ⟨d, hdD, hcd⟩ := hcC
        exact .inr (mem_parentSet_iff.mpr ⟨d, hdD, (aridProjection_dir_adj G u d).mpr
          (mem_parentSet_iff.mpr ⟨c, hcd, huc⟩)⟩)
    have hqC_dep : DependsOn (q C) (D ∪ G.aridProjection.parentSet D) :=
      (hkern hC_reach).2.mono hsub
    have hqCs_dep : DependsOn (q (C \ D)) (D ∪ G.aridProjection.parentSet D) :=
      (hkern hCs_reach).2.mono
        ((Set.union_subset_union Set.sdiff_subset (G.parentSet_mono Set.sdiff_subset)).trans hsub)
    intro x y hxy
    dsimp only [qIntr]
    rw [hqC_dep hxy, hqCs_dep hxy]
  · intro D hD r hr hsink x
    let C := G.closure D
    have hC_eq :=
      PaperLib.ProbabilityTheory.MixedGraph.IsADMG.closure_eq_biUnion_vertexClosure_of_arid hG hD
    have hC_intr :=
      PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_closure_of_arid hG hD
    have hC_reach := hC_intr.isReachableSet
    have hCs_reach :=
      PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff hG hD
    have hr_no_child : ∀ z ∈ C, ¬ G.dir.Adj r z :=
      fun _ hz ↦ PaperLib.ProbabilityTheory.MixedGraph.not_dir_adj_closure_of_sink_aridProjection
        hC_eq hsink hz
    have hqCs_compl : DependsOn (q (C \ D)) ({r}ᶜ) := by
      refine (hkern hCs_reach).2.mono fun v hv hvr ↦ ?_
      rcases hv with hvCs | hvpa
      · exact hvCs.2 (hvr ▸ hr)
      · obtain ⟨z, hzCs, hvz⟩ := mem_parentSet_iff.mp hvpa
        exact hr_no_child z hzCs.1 (hvr ▸ hvz)
    have hupd : ∀ b : α r, q (C \ D) (Function.update x r b) = q (C \ D) x := fun b ↦
      hqCs_compl fun v hv ↦ Function.update_of_ne (Set.mem_compl_singleton_iff.mp hv) _ _
    have hsum_div : (∑ b : α r, qIntr D (Function.update x r b)) =
        (∑ b : α r, q C (Function.update x r b)) / q (C \ D) x := by
      dsimp only [qIntr]
      simp_rw [show ∀ b : α r, q (G.closure D \ D) (Function.update x r b) = q (C \ D) x from hupd]
      rw [← Finset.sum_div]
    have hrC : r ∈ C := G.subset_closure D hr
    have hfix_r : G.IsFixableIn C r := isFixableIn_of_forall_not_adj hrC hr_no_child
    have hstep_r := hstep hC_reach hfix_r x
    have hdist_eq : (G.fixSet Cᶜ).district r = C := by
      refine Subset.antisymm (fun u hu ↦ by
        rcases (mem_district_iff.mp hu).symm with ⟨p⟩
        cases p with
        | nil => exact hrC
        | @cons _ w _ hadj _ => exact notMem_compl_iff.mp ((G.bidir_fixSet_adj Cᶜ u w).mp hadj).1)
        fun u hu ↦ mem_district_iff.mpr
          (bidir_reachable_fixSet_compl_of_isBidirectedConnected
            hC_intr.isBidirectedConnected hrC hu)
    have hU₁ : Cᶜ ∪ insert r ((G.fixSet Cᶜ).markovBlanket r) = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff, Set.mem_insert_iff,
        mem_markovBlanket_iff, hdist_eq]
      by_cases hvr : v = r
      · exact .inr (.inl hvr)
      · by_cases hvC : v ∈ C
        · exact .inr (.inr ⟨.inl hvC, hvr⟩)
        · exact .inl hvC
    have hU₂ : Cᶜ ∪ (G.fixSet Cᶜ).markovBlanket r = {r}ᶜ := by
      ext v
      simp only [Set.mem_union, Set.mem_compl_iff, mem_markovBlanket_iff, hdist_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro (hvC | ⟨_, hvr⟩) hvr'
        · exact hvC (hvr'.symm ▸ hrC)
        · exact hvr hvr'
      · intro hvr
        by_cases hvC : v ∈ C
        · exact .inr ⟨.inl hvC, hvr⟩
        · exact .inl hvC
    rw [hU₁, hU₂, cylinderMarginal_univ,
      PaperLib.ProbabilityTheory.cylinderMarginal_eq_cylinderMarginal_sum_update (q C)
        (A := ({r}ᶜ : Set V)) (r := r) (by simp)] at hstep_r
    have hU₃ : insert r ({r}ᶜ : Set V) = Set.univ := by
      ext v; by_cases hvr : v = r <;> simp [hvr]
    rw [hU₃, cylinderMarginal_univ] at hstep_r
    have hsum_C : (∑ b : α r, q C (Function.update x r b)) = q (C \ {r}) x :=
      mul_right_cancel₀ (hq_pos hC_reach x).ne' (by linarith)
    rw [hsum_div, hsum_C]
    have hR : G.aridProjection.IsReachableSet (D \ {r}) :=
      hD.isReachableSet.sdiff_singleton (isFixableIn_of_forall_not_adj hr hsink)
    have hm := congrArg (fun m : Multiset (Set V) ↦ (m.map (fun A ↦ q A x)).prod)
      (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.multiset_inducedDistricts_sink_aridProjection
        hG hD hr hsink)
    simp only [Multiset.map_add, Multiset.prod_add, multiset_prod_map_sum] at hm
    rw [hq_mprod (hC_reach.sdiff_singleton hfix_r) x, hq_mprod hCs_reach x] at hm
    have hprod_eq : (∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}), q (G.closure E \ E) x) =
        ∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}),
          ((G.inducedDistricts (G.closure E \ E)).val.map (fun A ↦ q A x)).prod :=
      Finset.prod_congr rfl fun E hE ↦
        (hq_mprod (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff hG
          (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hE)) x).symm
    have hprod_eq₂ : (∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}), q (G.closure E) x) =
        ∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}),
          ((G.inducedDistricts (G.closure E)).val.map (fun A ↦ q A x)).prod :=
      Finset.prod_congr rfl fun E hE ↦
        (hq_mprod (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_closure_of_arid hG
          (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hE)).isReachableSet x).symm
    rw [← hprod_eq, ← hprod_eq₂] at hm
    have hden_pos : 0 < ∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}),
        q (G.closure E \ E) x :=
      Finset.prod_pos fun E hE ↦ hq_pos
        (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff hG
          (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hR hE)) x
    have hqCs_pos := hq_pos hCs_reach x
    have hdiv_prod : (∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}), qIntr E x) =
        (∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}), q (G.closure E) x) /
          ∏ E ∈ G.aridProjection.inducedDistricts (D \ {r}), q (G.closure E \ E) x := by
      dsimp only [qIntr]; rw [Finset.prod_div_distrib]
    rw [hdiv_prod, div_eq_div_iff hqCs_pos.ne' hden_pos.ne']
    exact hm.trans (mul_comm _ _)
  · intro x
    rw [PaperLib.ProbabilityTheory.MixedGraph.inducedDistricts_aridProjection_eq_biUnion
        G.isReachableSet_univ,
      Finset.prod_biUnion (fun D₁ h₁ D₂ h₂ hne' ↦
        PaperLib.ProbabilityTheory.MixedGraph.disjoint_inducedDistricts_aridProjection_of_ne
          h₁ h₂ hne')]
    have hW_eq : ∀ W ∈ G.inducedDistricts Set.univ,
        (∏ E ∈ G.aridProjection.inducedDistricts W, qIntr E x) = q W x := by
      intro W hW
      have hW_reach : G.IsReachableSet W :=
        hG.isReachableSet_of_mem_inducedDistricts G.isReachableSet_univ hW
      have hW_arid := PaperLib.ProbabilityTheory.MixedGraph.IsReachableSet.aridProjection hW_reach
      have hm := congrArg (fun m : Multiset (Set V) ↦ (m.map (fun A ↦ q A x)).prod)
        (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.multiset_inducedDistricts_univ_aridProjection
          hG hW)
      simp only [Multiset.map_add, Multiset.prod_add, multiset_prod_map_sum] at hm
      rw [hq_mprod hW_reach x] at hm
      have hprod_eq₁ : (∏ E ∈ G.aridProjection.inducedDistricts W, q (G.closure E \ E) x) =
          ∏ E ∈ G.aridProjection.inducedDistricts W,
            ((G.inducedDistricts (G.closure E \ E)).val.map (fun A ↦ q A x)).prod :=
        Finset.prod_congr rfl fun E hE ↦
          (hq_mprod (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff hG
            (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hW_arid hE)) x).symm
      have hprod_eq₂ : (∏ E ∈ G.aridProjection.inducedDistricts W, q (G.closure E) x) =
          ∏ E ∈ G.aridProjection.inducedDistricts W,
            ((G.inducedDistricts (G.closure E)).val.map (fun A ↦ q A x)).prod :=
        Finset.prod_congr rfl fun E hE ↦
          (hq_mprod (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_closure_of_arid hG
            (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts
              hW_arid hE)).isReachableSet x).symm
      rw [← hprod_eq₁, ← hprod_eq₂] at hm
      have hden_pos : 0 < ∏ E ∈ G.aridProjection.inducedDistricts W, q (G.closure E \ E) x :=
        Finset.prod_pos fun E hE ↦ hq_pos
          (PaperLib.ProbabilityTheory.MixedGraph.IsADMG.isReachableSet_closure_sdiff hG
            (hG.aridProjection.isIntrinsicSet_of_mem_inducedDistricts hW_arid hE)) x
      have hdiv_prod : (∏ E ∈ G.aridProjection.inducedDistricts W, qIntr E x) =
          (∏ E ∈ G.aridProjection.inducedDistricts W, q (G.closure E) x) /
            ∏ E ∈ G.aridProjection.inducedDistricts W, q (G.closure E \ E) x := by
        dsimp only [qIntr]; rw [Finset.prod_div_distrib]
      rw [hdiv_prod, div_eq_iff hden_pos.ne']
      exact hm.symm
    rw [Finset.prod_congr rfl hW_eq, ← hfac G.isReachableSet_univ x, hq_univ]

/-- Maximal arid equivalence of discrete nested Markov models (Shpitser, Evans, and Richardson
2018, *Proc. 34th UAI*, pp. 735–745, Theorem 1; Richardson, Evans, Robins, and Shpitser 2023,
*Ann. Statist.* 51(1):334–361): for every finite acyclic directed mixed graph `G` and every
strictly positive probability distribution `p` on `∀ v, α v`, `p` belongs to the discrete nested
Markov model of `G` if and only if `p` belongs to the discrete nested Markov model of its maximal
arid projection `G.aridProjection`. -/
theorem isNestedMarkov_aridProjection_iff [Fintype V] [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] {G : MixedGraph V} (hG : G.IsADMG) {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    G.IsNestedMarkov p ↔ G.aridProjection.IsNestedMarkov p :=
  ⟨fun h ↦ isNestedMarkov_aridProjection_of_pos' hG h hp_pos,
    fun h ↦ isNestedMarkov_of_aridProjection' hG hp h⟩

/-- Forward direction of maximal arid equivalence for strictly positive nested Markov models. -/
theorem IsNestedMarkov.aridProjection [Fintype V] [∀ v, Fintype (α v)]
    {G : MixedGraph V} (hG : G.IsADMG) {p : (∀ v, α v) → ℝ}
    (hnm : G.IsNestedMarkov p) (hp_pos : ∀ x, 0 < p x) :
    G.aridProjection.IsNestedMarkov p := by
  classical exact (isNestedMarkov_aridProjection_iff hG hnm.isProbDist hp_pos).mp hnm

/-- Reverse direction of maximal arid equivalence for strictly positive distributions. -/
theorem IsNestedMarkov.of_aridProjection [Fintype V] [∀ v, Fintype (α v)]
    {G : MixedGraph V} (hG : G.IsADMG) {p : (∀ v, α v) → ℝ}
    (hnm : G.aridProjection.IsNestedMarkov p) (hp_pos : ∀ x, 0 < p x) :
    G.IsNestedMarkov p := by
  classical exact (isNestedMarkov_aridProjection_iff hG hnm.isProbDist hp_pos).mpr hnm

/-- Graphical characterization of pairwise nested Markov constraints for general ADMGs: for every
finite ADMG `G` and `v ≠ w`, `G.HasNestedConstraint v w ↔ ¬ G.aridProjection.Adj v w`. -/
theorem IsADMG.hasNestedConstraint_iff_not_aridProjection_adj [Fintype V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    G.HasNestedConstraint v w ↔ ¬ G.aridProjection.Adj v w := by
  classical
  refine ⟨fun h hc ↦ ?_, hG.hasNestedConstraint_of_not_aridProjection_adj hne⟩
  obtain ⟨_, p_vw, hp, hpos, hnot⟩ := hasNestedConstraint_iff.mp h
  exact hnot ((isNestedMarkov_aridProjection_iff hG (isProbDist_indepPairDist hne hp)
    (indepPairDist_pos v w hpos)).mpr (hG.aridProjection.isNestedMarkov_indepPairDist_of_adj hc hp))

/-- Dense-connectivity form of the pairwise nested Markov constraint characterization. -/
theorem IsADMG.hasNestedConstraint_iff_not_denselyConnected [Fintype V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    G.HasNestedConstraint v w ↔ ¬ G.DenselyConnected v w := by
  rw [hG.hasNestedConstraint_iff_not_aridProjection_adj hne,
    G.aridProjection_adj_iff_denselyConnected]

example : ∃ (G : MixedGraph (Fin 5)) (p : (Fin 5 → Bool) → ℝ),
    G.IsADMG ∧ ¬ G.IsArid ∧ ¬ G.IsMaximal ∧ G ≠ G.aridProjection ∧
      IsProbDist p ∧ (∀ x, 0 < p x) ∧
      G.IsNestedMarkov p ∧ G.aridProjection.IsNestedMarkov p := by
  have hprop := nonAridGraphFinFive_properties
  have hne : nonAridGraphFinFive ≠ nonAridGraphFinFive.aridProjection := fun h ↦
    hprop.2.2.1 (h ▸ isArid_aridProjection _)
  exact ⟨nonAridGraphFinFive, uniformConfigDist, hprop.1, hprop.2.2.1, hprop.2.2.2.1, hne,
    isProbDist_uniformConfigDist, uniformConfigDist_pos,
    nonAridGraphFinFive.isNestedMarkov_uniformConfigDist,
    (isNestedMarkov_aridProjection_iff hprop.1 isProbDist_uniformConfigDist
      uniformConfigDist_pos).mp nonAridGraphFinFive.isNestedMarkov_uniformConfigDist⟩

end MaximalAridEquivalence

section AcyclicitySharpness

/-- Every purely directed mixed graph (`G.bidir = ⊥`, in particular every DAG `ofDigraph D`) is
already both arid and maximal, hence is a fixed point of `aridProjection`. -/
theorem aridProjection_eq_self_of_bidir_eq_bot {V : Type*} {G : MixedGraph V}
    (hbi : G.bidir = ⊥) : G.aridProjection = G := by
  have harid : G.IsArid := isArid_iff.mpr fun v ↦ Set.Subset.antisymm
    (fun u hu ↦ by
      have hd := mem_district_iff.mp (G.vertexClosure_subset_district v hu)
      rw [hbi, SimpleGraph.reachable_bot] at hd
      exact Set.mem_singleton_iff.mpr hd.symm)
    (Set.singleton_subset_iff.mpr (G.self_mem_vertexClosure v))
  have hmax : G.IsMaximal := isMaximal_iff.mpr fun a b hd ↦ by
    rcases denselyConnected_iff.mp hd with ⟨hne, h1 | h2 | hconn⟩
    · rw [harid.vertexClosure_eq b, parentSet_singleton, mem_parents_iff] at h1
      exact adj_iff.mpr ⟨hne, .inl h1⟩
    · rw [harid.vertexClosure_eq a, parentSet_singleton, mem_parents_iff] at h2
      exact adj_iff.mpr ⟨hne, .inr (.inl h2)⟩
    · rcases (isBidirectedConnected_iff.mp hconn).2 (G.subset_closure {a, b} (.inl rfl))
        (G.subset_closure {a, b} (.inr rfl)) with ⟨p⟩
      cases p with
      | nil => exact False.elim (hne rfl)
      | @cons _ w _ hadj _ =>
        have hadj' : G.bidir.Adj a w.val := hadj
        rw [hbi] at hadj'; exact False.elim hadj'
  exact aridProjection_eq_self_of_isArid_of_isMaximal harid hmax

/-- Purely directed base case of maximal arid equivalence (standard Lean axioms): when
`G.bidir = ⊥` (no hidden bidirected edges), `G.IsNestedMarkov p ↔ G.aridProjection.IsNestedMarkov p`
holds unconditionally for every `p`. -/
theorem isNestedMarkov_aridProjection_iff_of_bidir_eq_bot {V : Type*} {α : V → Type*}
    [Fintype V] [∀ v, Fintype (α v)] {G : MixedGraph V} (hbi : G.bidir = ⊥)
    (p : (∀ v, α v) → ℝ) :
    G.IsNestedMarkov p ↔ G.aridProjection.IsNestedMarkov p := by
  rw [aridProjection_eq_self_of_bidir_eq_bot hbi]

/-- Cyclic mixed graph on `Fin 2` (`0 → 1`, `1 → 0`, `0 ↔ 1`) showing `G.IsADMG` is indispensable
in `isNestedMarkov_aridProjection_iff`. -/
def cyclicBowGraphFinTwo : MixedGraph (Fin 2) where
  directed := ⟨fun u v ↦ u ≠ v⟩
  bidirected := ⊤

@[simp] private lemma cyclicBowGraphFinTwo_dir_adj (u v : Fin 2) :
    cyclicBowGraphFinTwo.dir.Adj u v ↔ u ≠ v := Iff.rfl

@[simp] private lemma cyclicBowGraphFinTwo_bidir_adj (u v : Fin 2) :
    cyclicBowGraphFinTwo.bidir.Adj u v ↔ u ≠ v := Iff.rfl

private lemma correlatedFinTwoDist_eq_indepPairDist :
    correlatedFinTwoDist = indepPairDist (0 : Fin 2) 1 correlatedBoolPairDist := by
  ext x; simp [correlatedFinTwoDist_apply, indepPairDist_apply, correlatedBoolPairDist_apply]

private lemma correlatedFinTwoDist_pos (x : Fin 2 → Bool) : 0 < correlatedFinTwoDist x := by
  rw [correlatedFinTwoDist_eq_indepPairDist]
  exact indepPairDist_pos 0 1 correlatedBoolPairDist_pos x

private lemma isProbDist_correlatedFinTwoDist : IsProbDist correlatedFinTwoDist := by
  rw [correlatedFinTwoDist_eq_indepPairDist]
  exact isProbDist_indepPairDist (by decide) isProbDist_correlatedBoolPairDist

private lemma induce_dir_adj {G : MixedGraph (Fin 2)} {S : Set (Fin 2)} {x y : S} :
    (G.induce S).dir.Adj x y ↔ G.dir.Adj x.val y.val := by rw [dir_induce, Digraph.induce_adj]

private lemma induce_bidir_adj {G : MixedGraph (Fin 2)} {S : Set (Fin 2)} {x y : S} :
    (G.induce S).bidir.Adj x y ↔ G.bidir.Adj x.val y.val := by rw [bidir_induce]; rfl

/-- Hypothesis-sharpness counterexample (standard Lean axioms): omitting `G.IsADMG` refutes
`isNestedMarkov_aridProjection_iff`, even when `IsProbDist p` and `∀ x, 0 < p x` both hold. -/
theorem cyclicBowGraphFinTwo_sharpness :
    ¬ cyclicBowGraphFinTwo.IsADMG ∧
      IsProbDist correlatedFinTwoDist ∧
      (∀ x, 0 < correlatedFinTwoDist x) ∧
      cyclicBowGraphFinTwo.IsNestedMarkov correlatedFinTwoDist ∧
      ¬ cyclicBowGraphFinTwo.aridProjection.IsNestedMarkov correlatedFinTwoDist ∧
      ¬ (cyclicBowGraphFinTwo.IsNestedMarkov correlatedFinTwoDist ↔
          cyclicBowGraphFinTwo.aridProjection.IsNestedMarkov correlatedFinTwoDist) := by
  have hnot_admg : ¬ cyclicBowGraphFinTwo.IsADMG := by
    rw [isADMG_iff, Digraph.isAcyclic_iff]
    exact fun h ↦ h 0 (.head (by simp) (.single (by simp : cyclicBowGraphFinTwo.dir.Adj 1 0)))
  have hp_dist : IsProbDist correlatedFinTwoDist := isProbDist_correlatedFinTwoDist
  have hp_pos : ∀ x, 0 < correlatedFinTwoDist x := correlatedFinTwoDist_pos
  have hno_fix : ∀ r : Fin 2, ¬ cyclicBowGraphFinTwo.IsFixable r := fun r hfix ↦ by
    fin_cases r
    · exact absurd (isFixable_iff_forall.mp hfix 1
        (SimpleGraph.Adj.reachable (by simp)) (.single (by simp))) (by decide)
    · exact absurd (isFixable_iff_forall.mp hfix 0
        (SimpleGraph.Adj.reachable (by simp)) (.single (by simp))) (by decide)
  have hreach_G (R : Set (Fin 2)) : cyclicBowGraphFinTwo.IsReachableSet R ↔ R = Set.univ :=
    ⟨fun hR ↦ by
      obtain ⟨seq, hseq⟩ := isReachableSet_iff.mp hR
      cases seq with
      | nil => exact isFixingSeq_nil.mp hseq
      | cons r _ => exact False.elim (hno_fix r (isFixingSeq_cons.mp hseq).1),
      fun h ↦ h ▸ cyclicBowGraphFinTwo.isReachableSet_univ⟩
  have hconn_G : cyclicBowGraphFinTwo.IsBidirectedConnected Set.univ :=
    isBidirectedConnected_iff.mpr ⟨⟨0, trivial⟩, fun u _ v _ ↦ by
      by_cases huv : u = v
      · subst huv; exact .refl _
      · exact SimpleGraph.Adj.reachable (by simp [huv])⟩
  have hnm_G : cyclicBowGraphFinTwo.IsNestedMarkov correlatedFinTwoDist := by
    refine isNestedMarkov_iff.mpr ⟨⟨fun _ ↦ false⟩, fun _ ↦ correlatedFinTwoDist, rfl, ?_, ?_, ?_⟩
    · intro R hR; rw [(hreach_G R).mp hR]
      exact ⟨(isCADMGKernel_univ_iff (q := correlatedFinTwoDist)).mpr hp_dist, fun _ _ hxy ↦
        congrArg correlatedFinTwoDist (funext fun u ↦ hxy u (.inl trivial))⟩
    · intro S hS r hfix; rw [(hreach_G S).mp hS, isFixableIn_univ_iff] at hfix
      exact False.elim (hno_fix r hfix)
    · intro R hR x
      rw [(hreach_G R).mp hR, inducedDistricts_eq_singleton_of_isBidirectedConnected hconn_G,
        Finset.prod_singleton]
  have hvcl (v : Fin 2) : cyclicBowGraphFinTwo.vertexClosure v = Set.univ := by
    rw [vertexClosure_def]
    refine Set.eq_univ_of_univ_subset (subset_closure_of_isDistAncClosed (isDistAncClosed_iff.mpr
      ⟨Set.subset_univ _, fun x _ ↦ ⟨v, rfl, trivial, ?_⟩, fun x _ ↦ ⟨v, rfl, trivial, ?_⟩⟩))
    · by_cases hxv : x = v
      · subst hxv; exact .refl _
      · exact (induce_bidir_adj.mpr (by simp [hxv])).reachable
    · by_cases hxv : x = v
      · subst hxv; exact .refl
      · exact .single (induce_dir_adj.mpr (by simp [hxv]))
  let H := cyclicBowGraphFinTwo.aridProjection
  have hH_bidir : H.bidir = ⊥ := by
    ext a b; simp only [H, aridProjection_bidir_adj, SimpleGraph.bot_adj, iff_false]
    exact fun ⟨hab, _, hna, _⟩ ↦
      hna (mem_parentSet_iff.mpr ⟨b, by rw [hvcl b]; trivial, by simp [hab]⟩)
  have hH_dist (v : Fin 2) : H.district v = {v} := by
    ext u; simp only [mem_district_iff, hH_bidir, Set.mem_singleton_iff]
    refine ⟨fun ⟨w⟩ ↦ ?_, fun h ↦ h ▸ .refl _⟩
    cases w with
    | nil => rfl
    | @cons _ _ _ hadj _ => exact False.elim hadj
  have hH_fix (r : Fin 2) : H.IsFixableIn Set.univ r :=
    isFixableIn_univ_iff.mpr (isFixable_iff_forall.mpr fun _ hbi _ ↦
      Set.mem_singleton_iff.mp (hH_dist r ▸ mem_district_iff.mpr hbi))
  have hH_mb (r s : Fin 2) (hrs : r ≠ s) :
      (H.fixSet (Set.univ : Set (Fin 2))ᶜ).markovBlanket r = {s} := by
    rw [Set.compl_univ, fixSet_empty]; ext u
    rw [mem_markovBlanket_iff, hH_dist r, parentSet_singleton, mem_parents_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hur⟩ ↦ by fin_cases r <;> fin_cases s <;> fin_cases u <;> simp_all, fun h ↦ ?_⟩
    subst u
    exact ⟨.inr (aridProjection_dir_adj _ _ _ |>.mpr
      (mem_parentSet_iff.mpr ⟨r, by rw [hvcl r]; trivial, by simp [hrs.symm]⟩)), hrs.symm⟩
  have hnot_H : ¬ H.IsNestedMarkov correlatedFinTwoDist := by
    intro hHnm
    obtain ⟨_, q, hq_univ, _, hstep, hfac⟩ := isNestedMarkov_iff.mp hHnm
    let x₀ : Fin 2 → Bool := fun _ ↦ true
    have hmarg (i : Fin 2) : cylinderMarginal correlatedFinTwoDist {i} x₀ = 1 / 2 := by
      rw [cylinderMarginal_eq_sum]
      let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun y ↦ (y 0, y 1)
          invFun := fun b j ↦ if j = 0 then b.1 else b.2
          left_inv := fun y ↦ funext fun j ↦ by fin_cases j <;> simp
          right_inv := fun ⟨_, _⟩ ↦ by simp }
      rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
      fin_cases i <;> simp [e2, x₀, correlatedFinTwoDist_apply] <;> norm_num
    have hq_val (r s : Fin 2) (hrs : r ≠ s) : q {s} x₀ = 1 / 2 := by
      have hs := hstep H.isReachableSet_univ (hH_fix r) x₀
      rw [hq_univ, hH_mb r s hrs] at hs
      have hU : (Set.univ : Set (Fin 2))ᶜ ∪ insert r {s} = Set.univ := by
        ext u; fin_cases r <;> fin_cases s <;> fin_cases u <;> simp_all
      have hD : (Set.univ \ {r} : Set (Fin 2)) = {s} := by
        ext u; fin_cases r <;> fin_cases s <;> fin_cases u <;> simp_all
      rw [hU, Set.compl_univ, Set.empty_union, hD, cylinderMarginal_univ, hmarg s] at hs
      exact mul_right_cancel₀ (hp_pos x₀).ne' (by linarith)
    have hinds : H.inducedDistricts Set.univ = {{0}, {1}} := by
      ext D; simp only [mem_inducedDistricts_iff, Set.compl_univ, fixSet_empty, Set.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hD ↦ ?_⟩
      · fin_cases v
        exacts [.inl (hv.symm.trans (hH_dist 0)), .inr (hv.symm.trans (hH_dist 1))]
      · rcases hD with rfl | rfl
        exacts [⟨0, hH_dist 0⟩, ⟨1, hH_dist 1⟩]
    have h01_ne : ({0} : Set (Fin 2)) ≠ {1} := fun heq ↦
      absurd (Set.mem_singleton_iff.mp (heq ▸ rfl : (0 : Fin 2) ∈ ({1} : Set (Fin 2)))) (by decide)
    have hprod := hfac H.isReachableSet_univ x₀
    rw [hq_univ, hinds, Finset.prod_pair h01_ne, hq_val 1 0 (by decide),
      hq_val 0 1 (by decide)] at hprod
    have hpx₀ : correlatedFinTwoDist x₀ = 3 / 8 := by simp [correlatedFinTwoDist_apply, x₀]
    linarith
  exact ⟨hnot_admg, hp_dist, hp_pos, hnm_G, hnot_H, fun hiff ↦ hnot_H (hiff.mp hnm_G)⟩

end AcyclicitySharpness

end MixedGraph

end ProbabilityTheory
