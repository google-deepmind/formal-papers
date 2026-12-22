module

public import PaperLib.Combinatorics.Graphing.Basic
public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall

import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring

/-!
# Mass Transport Principle, Rooted Ball Measurability, and Benjamini–Schramm Local Convergence

Measure preservation of Borel partial bijections, the Mass Transport Principle for bounded-degree
Borel graphings on standard Borel spaces, measurability of rooted `r`-ball isomorphism classes, and
Benjamini–Schramm local convergence of finite graphs to graphings, following Lovász (*Large
Networks and Graph Limits*, AMS, 2012, Chapter 18):

1. **Measure preservation of Borel partial bijections (Lovász Lemma 18.18)**:
   `Graphing.measure_image_eq_of_isBorelPartialBijection` and
   `Graphing.measure_symm_image_eq_of_isBorelPartialBijection`, proved via coordinate-swap
   invariance `Graphing.unnormEdgeMeasure_preimage_swap` applied to `C.graphOn φ`.
2. **Component-relation decomposition and Mass Transport Principle (Lovász Proposition 18.49)**:
   countable partition `Graphing.exists_equivRelSet_partition` of `G.graph.equivRelSet` into
   pairwise disjoint measure-preserving Borel partial bijections generated from finite words in
   `SimpleGraph.borelEdgeBijection`, yielding `Graphing.measurable_tsum_reachableComponent` and
   `Graphing.massTransportPrinciple`.
3. **Rooted closed `r`-ball classes and vertex cardinality**:
   `SimpleGraph.ballClass`, `SimpleGraph.ballClass_eq_iff`, `RootedCountableClass.vertCard`,
   `SimpleGraph.vertCard_ballClass_eq_encard`, `SimpleGraph.vertCard_ballClass_ne_top`,
   `SimpleGraph.vertCard_ballClass_pos`, `SimpleGraph.vertCard_ballClass_le_pow`, and the finite
   bounded-degree ball class family `SimpleGraph.finiteBallClassesOfDegreeLe`.
4. **Measurability of `ballClass` on a graphing**:
   `Graphing.ballClass` and `Graphing.measurableSet_ballClass_eq` via bounded-section
   Lusin–Novikov section maps `Descriptive.borelSectionFn` and finite isomorphism-pattern fibers.
5. **Ball distributions and Benjamini–Schramm local convergence**:
   `Graphing.ballProb`, `Graphing.sum_ballProb_eq_one`, `SimpleGraph.finiteBallProb`,
   `SimpleGraph.finiteBallProb_eq_ofFiniteGraph_ballProb`, `SimpleGraph.sum_finiteBallProb_eq_one`,
   `SimpleGraph.LocallyConvergesTo`, `SimpleGraph.locallyConvergesTo_const`, and concrete positive
   and negative witnesses on `K₂` (`completeTwoGraphing`) and `P₃` (`pathThreeGraphing`).

## Main declarations

- `SimpleGraph.Graphing.nonempty`,
  `SimpleGraph.Graphing.measure_image_eq_of_isBorelPartialBijection`,
  `SimpleGraph.Graphing.measure_symm_image_eq_of_isBorelPartialBijection`.
- `SimpleGraph.Graphing.exists_equivRelSet_partition`,
  `SimpleGraph.Graphing.measurable_tsum_reachableComponent`,
  `SimpleGraph.Graphing.massTransportPrinciple`.
- `SimpleGraph.ballClass`, `SimpleGraph.ballClass_eq_iff`,
  `SimpleGraph.RootedCountableClass.vertCard`, `SimpleGraph.RootedCountableClass.vertCard_mk`,
  `SimpleGraph.vertCard_ballClass_eq_encard`, `SimpleGraph.vertCard_ballClass_ne_top`,
  `SimpleGraph.vertCard_ballClass_pos`, `SimpleGraph.vertCard_ballClass_le_pow`,
  `SimpleGraph.finiteBallClassesOfDegreeLe`, `SimpleGraph.finite_finiteBallClassesOfDegreeLe`,
  `SimpleGraph.ballClass_mem_finiteBallClassesOfDegreeLe`.
- `SimpleGraph.Graphing.isLocallyFinite`, `SimpleGraph.Graphing.ballClass`,
  `SimpleGraph.Graphing.measurableSet_ballClass_eq`, `SimpleGraph.Graphing.ballProb`,
  `SimpleGraph.Graphing.ballProb_nonneg`, `SimpleGraph.Graphing.ballProb_le_one`,
  `SimpleGraph.Graphing.ballProb_eq_zero_of_notMem`, `SimpleGraph.Graphing.sum_ballProb_eq_one`.
- `SimpleGraph.finiteBallProb`, `SimpleGraph.finiteBallProb_nonneg`,
  `SimpleGraph.finiteBallProb_le_one`, `SimpleGraph.finiteBallProb_eq_ofFiniteGraph_ballProb`,
  `SimpleGraph.sum_finiteBallProb_eq_one`, `SimpleGraph.LocallyConvergesTo`,
  `SimpleGraph.locallyConvergesTo_const`, `SimpleGraph.locallyConvergesTo_completeTwoGraphing`,
  `SimpleGraph.not_locallyConvergesTo_completeTwo_pathThreeGraphing`.

## References

* László Lovász, *The matroid of a graphing*, arXiv:2311.03868 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SimpleGraph

/-! ### Measure preservation of Borel partial bijections -/

namespace Graphing

section PartialBijectionMP

private lemma image_eq_target_inter_symm_preimage {J : Type*} {φ : PartialEquiv J J} {C : Set J}
    (hCsub : C ⊆ φ.source) : φ '' C = φ.target ∩ φ.symm ⁻¹' C := by
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxC, rfl⟩
    have hx := hCsub hxC
    exact ⟨φ.map_source hx, by rwa [φ.left_inv hx]⟩
  · rintro ⟨hy, hsy⟩
    exact ⟨φ.symm y, hsy, φ.right_inv hy⟩

variable {J : Type*} [MeasurableSpace J]

/-- The underlying vertex space of any graphing is nonempty (since `G.measure` is a probability
measure). -/
theorem nonempty (G : Graphing J) : Nonempty J := by
  by_contra h
  have _ : IsEmpty J := not_nonempty_iff.mp h
  have hemp : (Set.univ : Set J) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  have h1 : G.measure Set.univ = 1 := measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

variable [StandardBorelSpace J]

private lemma measurableSet_graphOn_of_measurable {φ : J → J} (hφ : Measurable φ)
    {C : Set J} (hC : MeasurableSet C) : MeasurableSet (C.graphOn φ) := by
  have heq : C.graphOn φ = (Prod.fst ⁻¹' C) ∩ {p : J × J | φ p.1 = p.2} := by
    ext ⟨x, y⟩; simp [Set.mem_graphOn]
  rw [heq]
  exact (measurable_fst hC).inter
    ((hφ.comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd)

private lemma unnormEdgeMeasure_graphOn_eq (G : Graphing J) {φ : J → J} (hφ : Measurable φ)
    {C : Set J} (hC : MeasurableSet C) (hsub : C.graphOn φ ⊆ G.graph.adjSet) :
    G.unnormEdgeMeasure (C.graphOn φ) = G.measure C := by
  rw [G.unnormEdgeMeasure_apply (measurableSet_graphOn_of_measurable hφ hC),
    Set.inter_eq_left.mpr hsub, ← lintegral_indicator_one hC]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ C
  · have hsec : Descriptive.verticalSection (C.graphOn φ) x = {φ x} := by
      ext y; simp [Descriptive.mem_verticalSection, Set.mem_graphOn, hx, eq_comm]
    rw [hsec, Set.encard_singleton, ENat.toENNReal_one, Set.indicator_of_mem hx, Pi.one_apply]
  · have hsec : Descriptive.verticalSection (C.graphOn φ) x = ∅ := by
      ext y; simp [Descriptive.mem_verticalSection, Set.mem_graphOn, hx]
    rw [hsec, Set.encard_empty, ENat.toENNReal_zero, Set.indicator_of_notMem hx]

/-- **Lovász Lemma 18.18**: every Borel partial bijection `φ` of a graphing `G` on a standard Borel
space preserves `G.measure` on measurable subsets `C ⊆ φ.source`. -/
theorem measure_image_eq_of_isBorelPartialBijection (G : Graphing J)
    {φ : PartialEquiv J J} (hφ : G.graph.IsBorelPartialBijection φ)
    {C : Set J} (hC : MeasurableSet C) (hCsub : C ⊆ φ.source) :
    G.measure (φ '' C) = G.measure C := by
  have hS_meas : MeasurableSet (C.graphOn φ) :=
    measurableSet_graphOn_of_measurable hφ.measurable hC
  have hS_sub : C.graphOn φ ⊆ G.graph.adjSet := by
    rintro p hp
    obtain ⟨hxC, hp_eq⟩ := Set.mem_graphOn.mp hp
    rw [SimpleGraph.mem_adjSet, ← hp_eq]
    exact hφ.adj (hCsub hxC)
  have hImg_meas : MeasurableSet (φ '' C) := by
    rw [image_eq_target_inter_symm_preimage hCsub]
    exact hφ.measurableSet_target.inter (hφ.measurable_symm hC)
  have hswap : Prod.swap ⁻¹' (C.graphOn φ) = (φ '' C).graphOn φ.symm := by
    ext ⟨y, x⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_graphOn, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxC, rfl⟩
      exact ⟨⟨x, hxC, rfl⟩, φ.left_inv (hCsub hxC)⟩
    · rintro ⟨⟨x', hx'C, rfl⟩, hsymm⟩
      rw [φ.left_inv (hCsub hx'C)] at hsymm
      subst hsymm
      exact ⟨hx'C, rfl⟩
  have hImg_sub : (φ '' C).graphOn φ.symm ⊆ G.graph.adjSet := by
    rintro ⟨y, x⟩ hyx
    rw [← hswap] at hyx
    exact (hS_sub hyx).symm
  calc G.measure (φ '' C)
      = G.unnormEdgeMeasure ((φ '' C).graphOn φ.symm) :=
        (G.unnormEdgeMeasure_graphOn_eq hφ.measurable_symm hImg_meas hImg_sub).symm
    _ = G.unnormEdgeMeasure (Prod.swap ⁻¹' (C.graphOn φ)) := by rw [hswap]
    _ = G.unnormEdgeMeasure (C.graphOn φ) := G.unnormEdgeMeasure_preimage_swap hS_meas
    _ = G.measure C := G.unnormEdgeMeasure_graphOn_eq hφ.measurable hC hS_sub

/-- Dual form of **Lovász Lemma 18.18**: every Borel partial bijection `φ` of a graphing `G` on a
standard Borel space satisfies `G.measure (φ.symm '' C') = G.measure C'` for measurable
`C' ⊆ φ.target`. -/
theorem measure_symm_image_eq_of_isBorelPartialBijection (G : Graphing J)
    {φ : PartialEquiv J J} (hφ : G.graph.IsBorelPartialBijection φ)
    {C' : Set J} (hC' : MeasurableSet C') (hC'sub : C' ⊆ φ.target) :
    G.measure (φ.symm '' C') = G.measure C' :=
  G.measure_image_eq_of_isBorelPartialBijection hφ.symm hC' hC'sub

end PartialBijectionMP

/-! ### Component-relation partition and Mass Transport Principle -/

section MassTransportHelpers

variable {J : Type*} [MeasurableSpace J]

private def IsMPBorelEquiv (G : Graphing J) (ψ : PartialEquiv J J) : Prop :=
  MeasurableSet ψ.source ∧ MeasurableSet ψ.target ∧ Measurable ψ ∧ Measurable ψ.symm ∧
    (∀ x ∈ ψ.source, G.graph.Reachable x (ψ x)) ∧
    ∀ ⦃C : Set J⦄, MeasurableSet C → C ⊆ ψ.source → G.measure (ψ '' C) = G.measure C

private lemma isMPBorelEquiv_refl (G : Graphing J) : IsMPBorelEquiv G (PartialEquiv.refl J) :=
  ⟨MeasurableSet.univ, MeasurableSet.univ, measurable_id, measurable_id,
    fun x _ ↦ Reachable.refl x, fun _ _ _ ↦ by simp⟩

private lemma isMPBorelEquiv_trans {G : Graphing J} {ψ₁ ψ₂ : PartialEquiv J J}
    (h₁ : IsMPBorelEquiv G ψ₁) (h₂ : IsMPBorelEquiv G ψ₂) :
    IsMPBorelEquiv G (ψ₁.trans ψ₂) := by
  refine ⟨h₁.1.inter (h₁.2.2.1 h₂.1), h₂.2.1.inter (h₂.2.2.2.1 h₁.2.1),
    h₂.2.2.1.comp h₁.2.2.1, h₁.2.2.2.1.comp h₂.2.2.2.1, ?_, ?_⟩
  · intro x hx
    exact (h₁.2.2.2.2.1 x hx.1).trans (h₂.2.2.2.2.1 (ψ₁ x) hx.2)
  · intro C hC hCsub
    have hC1 : C ⊆ ψ₁.source := hCsub.trans Set.inter_subset_left
    have hImg_meas : MeasurableSet (ψ₁ '' C) := by
      rw [image_eq_target_inter_symm_preimage hC1]
      exact h₁.2.1.inter (h₁.2.2.2.1 hC)
    have hImg_sub : ψ₁ '' C ⊆ ψ₂.source := by
      rintro _ ⟨x, hxC, rfl⟩
      exact (hCsub hxC).2
    calc G.measure ((ψ₁.trans ψ₂) '' C)
        = G.measure (ψ₂ '' (ψ₁ '' C)) := by rw [← Set.image_comp]; rfl
      _ = G.measure (ψ₁ '' C) := h₂.2.2.2.2.2 hImg_meas hImg_sub
      _ = G.measure C := h₁.2.2.2.2.2 hC hC1

private lemma isMPBorelEquiv_restr {G : Graphing J} {ψ : PartialEquiv J J}
    (hψ : IsMPBorelEquiv G ψ) {S : Set J} (hS : MeasurableSet S) :
    IsMPBorelEquiv G (ψ.restr S) :=
  ⟨hψ.1.inter hS, hψ.2.1.inter (hψ.2.2.2.1 hS), hψ.2.2.1, hψ.2.2.2.1,
    fun x hx ↦ hψ.2.2.2.2.1 x hx.1,
    fun _ hC hCsub ↦ hψ.2.2.2.2.2 hC (hCsub.trans Set.inter_subset_left)⟩

private lemma map_restrict_eq_restrict_target (G : Graphing J) {ψ : PartialEquiv J J}
    (hs : MeasurableSet ψ.source) (hψ : Measurable ψ)
    (hmp : ∀ ⦃C : Set J⦄, MeasurableSet C → C ⊆ ψ.source → G.measure (ψ '' C) = G.measure C) :
    (G.measure.restrict ψ.source).map ψ = G.measure.restrict ψ.target := by
  ext A hA
  rw [Measure.map_apply hψ hA, Measure.restrict_apply (hψ hA), Measure.restrict_apply hA]
  have hC_meas : MeasurableSet (ψ ⁻¹' A ∩ ψ.source) := (hψ hA).inter hs
  have hImg : ψ '' (ψ ⁻¹' A ∩ ψ.source) = A ∩ ψ.target := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxA, hxs⟩, rfl⟩
      exact ⟨hxA, ψ.map_source hxs⟩
    · rintro ⟨hyA, hyt⟩
      exact ⟨ψ.symm y, ⟨by rwa [ψ.right_inv hyt], ψ.map_target hyt⟩, ψ.right_inv hyt⟩
  rw [← hmp hC_meas Set.inter_subset_right, hImg]

private lemma lintegral_indicator_eq_symm (G : Graphing J) {ψ : PartialEquiv J J}
    (hs : MeasurableSet ψ.source) (ht : MeasurableSet ψ.target)
    (hψ : Measurable ψ) (hψs : Measurable ψ.symm)
    (hmp : ∀ ⦃C : Set J⦄, MeasurableSet C → C ⊆ ψ.source → G.measure (ψ '' C) = G.measure C)
    {f : J × J → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ψ.source.indicator (fun x ↦ f (x, ψ x)) x ∂G.measure =
      ∫⁻ y, ψ.target.indicator (fun y ↦ f (ψ.symm y, y)) y ∂G.measure := by
  have hfm : Measurable fun y : J ↦ f (ψ.symm y, y) := hf.comp (hψs.prodMk measurable_id)
  rw [lintegral_indicator hs, lintegral_indicator ht,
    ← map_restrict_eq_restrict_target G hs hψ hmp, lintegral_map hfm hψ]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  rw [ψ.left_inv hx]

private lemma tsum_reachableComponent_eq_tsum_indicator {G : Graphing J}
    {θ : ℕ → PartialEquiv J J}
    (hdisj : Pairwise fun m n ↦
      Disjoint ((θ m).source.graphOn (θ m)) ((θ n).source.graphOn (θ n)))
    (hcov : (⋃ n : ℕ, (θ n).source.graphOn (θ n)) = G.graph.equivRelSet)
    (f : J × J → ℝ≥0∞) (x : J) :
    (∑' y : G.graph.reachableComponent x, f (x, y.val)) =
      ∑' n : ℕ, (θ n).source.indicator (fun z ↦ f (z, θ n z)) x := by
  have hmem_comp : ∀ n : {n : ℕ // x ∈ (θ n).source}, θ n.val x ∈ G.graph.reachableComponent x :=
    fun n ↦ by
      have hpair : (x, θ n.val x) ∈ G.graph.equivRelSet := by
        rw [← hcov, Set.mem_iUnion]
        exact ⟨n.val, Set.mem_graphOn.mpr ⟨n.property, rfl⟩⟩
      exact hpair
  let efun : {n : ℕ // x ∈ (θ n).source} → G.graph.reachableComponent x :=
    fun n ↦ ⟨θ n.val x, hmem_comp n⟩
  have hefun_bij : Function.Bijective efun := by
    refine ⟨fun m n hmn ↦ ?_, fun y ↦ ?_⟩
    · have hval : θ m.val x = θ n.val x := congrArg Subtype.val hmn
      by_contra hne
      have hne' : m.val ≠ n.val := fun h ↦ hne (Subtype.ext h)
      exact Set.disjoint_iff.mp (hdisj hne')
        ⟨⟨x, m.property, rfl⟩, ⟨x, n.property, Prod.ext rfl hval.symm⟩⟩
    · have hpair : (x, y.val) ∈ ⋃ n : ℕ, (θ n).source.graphOn (θ n) := hcov.symm ▸ y.property
      rcases Set.mem_iUnion.mp hpair with ⟨n, hmem⟩
      obtain ⟨hxn, hny⟩ := Set.mem_graphOn.mp hmem
      exact ⟨⟨n, hxn⟩, Subtype.ext hny⟩
  let e := Equiv.ofBijective efun hefun_bij
  have hind : (fun n : ℕ ↦ (θ n).source.indicator (fun z ↦ f (z, θ n z)) x) =
      {n : ℕ | x ∈ (θ n).source}.indicator (fun n ↦ f (x, θ n x)) := by
    ext n
    by_cases hn : x ∈ (θ n).source
    · simp [hn]
    · simp [hn]
  rw [hind, ← tsum_subtype {n : ℕ | x ∈ (θ n).source} (fun n ↦ f (x, θ n x)), ← e.tsum_eq]
  rfl

end MassTransportHelpers

section MassTransport

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private lemma isMPBorelEquiv_of_isBorelPartialBijection (G : Graphing J) {φ : PartialEquiv J J}
    (hφ : G.graph.IsBorelPartialBijection φ) : IsMPBorelEquiv G φ :=
  ⟨hφ.measurableSet_source, hφ.measurableSet_target, hφ.measurable, hφ.measurable_symm,
    fun _ hx ↦ (hφ.adj hx).reachable,
    fun _ hC hCsub ↦ G.measure_image_eq_of_isBorelPartialBijection hφ hC hCsub⟩

private noncomputable def letterEquiv (G : Graphing J) (D : ℕ) (a : Fin (D * D) × Bool) :
    PartialEquiv J J :=
  if a.2 then G.graph.borelEdgeBijection D a.1 else (G.graph.borelEdgeBijection D a.1).symm

private noncomputable def wordEquiv (G : Graphing J) (D : ℕ) :
    List (Fin (D * D) × Bool) → PartialEquiv J J
  | [] => PartialEquiv.refl J
  | a :: w => (letterEquiv G D a).trans (wordEquiv G D w)

private lemma isMPBorelEquiv_wordEquiv (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (w : List (Fin (D * D) × Bool)) :
    IsMPBorelEquiv G (wordEquiv G D w) := by
  induction w with
  | nil => exact isMPBorelEquiv_refl G
  | cons a w ih =>
    have hbij : G.graph.IsBorelPartialBijection (letterEquiv G D a) := by
      rcases a with ⟨k, b⟩
      cases b
      · exact (G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k).symm
      · exact G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k
    exact isMPBorelEquiv_trans (isMPBorelEquiv_of_isBorelPartialBijection G hbij) ih

private lemma exists_wordEquiv_of_walk (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) {x y : J} (p : G.graph.Walk x y) :
    ∃ w : List (Fin (D * D) × Bool),
      x ∈ (wordEquiv G D w).source ∧ wordEquiv G D w x = y := by
  induction p with
  | nil => exact ⟨[], Set.mem_univ _, rfl⟩
  | @cons u v z hadj q ih =>
    obtain ⟨w, hvw, hwz⟩ := ih
    have huv : (u, v) ∈ G.graph.adjSet := hadj
    rw [← SimpleGraph.iUnion_graphOn_union_symm_borelEdgeBijection hD, Set.mem_iUnion] at huv
    obtain ⟨k, hfwd | hinv⟩ := huv
    · obtain ⟨hu, huv_eq⟩ := Set.mem_graphOn.mp hfwd
      refine ⟨(k, true) :: w, ⟨hu, ?_⟩, ?_⟩
      · change G.graph.borelEdgeBijection D k u ∈ (wordEquiv G D w).source
        rwa [huv_eq]
      · change wordEquiv G D w (G.graph.borelEdgeBijection D k u) = z
        rw [huv_eq, hwz]
    · obtain ⟨hu, huv_eq⟩ := Set.mem_graphOn.mp hinv
      refine ⟨(k, false) :: w, ⟨hu, ?_⟩, ?_⟩
      · change (G.graph.borelEdgeBijection D k).symm u ∈ (wordEquiv G D w).source
        rwa [huv_eq]
      · change wordEquiv G D w ((G.graph.borelEdgeBijection D k).symm u) = z
        rw [huv_eq, hwz]

/-- Every bounded-degree Borel graphing on a standard Borel space admits a countable family of
pairwise disjoint measure-preserving Borel partial bijections whose graphs partition
`G.graph.equivRelSet`. -/
theorem exists_equivRelSet_partition (G : Graphing J) :
    ∃ θ : ℕ → PartialEquiv J J,
      (∀ n, MeasurableSet (θ n).source ∧ MeasurableSet (θ n).target ∧
        Measurable (θ n) ∧ Measurable (θ n).symm) ∧
      (∀ n, ∀ ⦃C : Set J⦄, MeasurableSet C → C ⊆ (θ n).source →
        G.measure (θ n '' C) = G.measure C) ∧
      Pairwise (fun m n ↦
        Disjoint ((θ m).source.graphOn (θ m)) ((θ n).source.graphOn (θ n))) ∧
      (⋃ n : ℕ, (θ n).source.graphOn (θ n)) = G.graph.equivRelSet := by
  classical
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  have _ : Nonempty (List (Fin (D * D) × Bool)) := ⟨[]⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List (Fin (D * D) × Bool))
  let ψ : ℕ → PartialEquiv J J := fun n ↦ wordEquiv G D (enum n)
  have hψ : ∀ n, IsMPBorelEquiv G (ψ n) := fun n ↦ isMPBorelEquiv_wordEquiv G hD (enum n)
  let S : ℕ → Set J := fun n ↦
    (ψ n).source ∩ ⋂ (m : ℕ) (_ : m < n), ((ψ m).source ∩ {x : J | ψ m x = ψ n x})ᶜ
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (hψ n).1.inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      ((hψ m).1.inter ((hψ m).2.2.1.measurableSet_eq_of_standardBorel (hψ n).2.2.1)).compl)
  let θ : ℕ → PartialEquiv J J := fun n ↦ (ψ n).restr (S n)
  have hθ : ∀ n, IsMPBorelEquiv G (θ n) := fun n ↦ isMPBorelEquiv_restr (hψ n) (hS_meas n)
  refine ⟨θ, fun n ↦ ⟨(hθ n).1, (hθ n).2.1, (hθ n).2.2.1, (hθ n).2.2.2.1⟩,
    fun n C hC hCsub ↦ (hθ n).2.2.2.2.2 hC hCsub, ?_, ?_⟩
  · intro m n hne
    rw [Set.disjoint_iff]
    rintro ⟨x, y⟩ ⟨hm, hn⟩
    obtain ⟨hxm, hmy⟩ := Set.mem_graphOn.mp hm
    obtain ⟨hxn, hny⟩ := Set.mem_graphOn.mp hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot := Set.mem_iInter₂.mp hxn.2.2 m hlt
      exact hnot ⟨hxm.1, hmy.trans hny.symm⟩
    · have hnot := Set.mem_iInter₂.mp hxm.2.2 n hgt
      exact hnot ⟨hxn.1, hny.trans hmy.symm⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_graphOn, SimpleGraph.mem_equivRelSet]
    refine ⟨?_, fun hreach ↦ ?_⟩
    · rintro ⟨n, hxn, rfl⟩
      exact (hθ n).2.2.2.2.1 x hxn
    · obtain ⟨p⟩ := hreach
      obtain ⟨w, hxw, hwy⟩ := exists_wordEquiv_of_walk G hD p
      obtain ⟨n₀, hn₀⟩ := henum w
      have hex : ∃ n : ℕ, x ∈ (ψ n).source ∧ ψ n x = y :=
        ⟨n₀, by simpa [ψ, hn₀] using ⟨hxw, hwy⟩⟩
      let n := Nat.find hex
      have hn : x ∈ (ψ n).source ∧ ψ n x = y := Nat.find_spec hex
      refine ⟨n, ⟨hn.1, hn.1, ?_⟩, hn.2⟩
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      intro m hmn ⟨hxm, hmeq⟩
      exact Nat.find_min hex hmn ⟨hxm, hmeq.trans hn.2⟩

/-- For any measurable function `f : J × J → ℝ≥0∞` on a graphing `G` over a standard Borel space,
the component sum `x ↦ ∑' y : G.graph.reachableComponent x, f (x, y.1)` is measurable. -/
theorem measurable_tsum_reachableComponent (G : Graphing J) {f : J × J → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun x ↦ ∑' y : G.graph.reachableComponent x, f (x, y.val) := by
  obtain ⟨θ, hθm, _, hdisj, hcov⟩ := G.exists_equivRelSet_partition
  have heq : (fun x ↦ ∑' y : G.graph.reachableComponent x, f (x, y.val)) =
      fun x ↦ ∑' n : ℕ, (θ n).source.indicator (fun z ↦ f (z, θ n z)) x :=
    funext fun x ↦ tsum_reachableComponent_eq_tsum_indicator hdisj hcov f x
  rw [heq]
  exact Measurable.tsum fun n ↦
    (hf.comp (measurable_id.prodMk (hθm n).2.2.1)).indicator (hθm n).1

/-- **Mass Transport Principle for Graphings (Lovász Proposition 18.49)**: for every measurable mass
transport function `f : J × J → ℝ≥0∞` on a graphing `G` over a standard Borel space, the expected
mass sent out by a random vertex equals the expected mass received by a random vertex. -/
theorem massTransportPrinciple (G : Graphing J) {f : J × J → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (∑' y : G.graph.reachableComponent x, f (x, y.val)) ∂G.measure =
      ∫⁻ y, (∑' x : G.graph.reachableComponent y, f (x.val, y)) ∂G.measure := by
  obtain ⟨θ, hθm, hθmp, hdisj, hcov⟩ := G.exists_equivRelSet_partition
  have hdisj_symm : Pairwise fun m n ↦
      Disjoint ((θ m).symm.source.graphOn (θ m).symm) ((θ n).symm.source.graphOn (θ n).symm) := by
    intro m n hne
    change Disjoint ((θ m).target.graphOn (θ m).symm) ((θ n).target.graphOn (θ n).symm)
    rw [PartialEquiv.target_graphOn_symm, PartialEquiv.target_graphOn_symm]
    exact (hdisj hne).image Prod.swap_injective.injOn (Set.subset_univ _) (Set.subset_univ _)
  have hcov_symm : (⋃ n : ℕ, (θ n).symm.source.graphOn (θ n).symm) = G.graph.equivRelSet := by
    change (⋃ n : ℕ, (θ n).target.graphOn (θ n).symm) = G.graph.equivRelSet
    simp_rw [PartialEquiv.target_graphOn_symm, ← Set.image_iUnion, hcov]
    ext ⟨y, x⟩
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
      SimpleGraph.mem_equivRelSet]
    exact ⟨by rintro ⟨a, b, hab, rfl, rfl⟩; exact hab.symm,
      fun hyx ↦ ⟨x, y, hyx.symm, rfl, rfl⟩⟩
  have hlhs : (fun x ↦ ∑' y : G.graph.reachableComponent x, f (x, y.val)) =
      fun x ↦ ∑' n : ℕ, (θ n).source.indicator (fun z ↦ f (z, θ n z)) x :=
    funext fun x ↦ tsum_reachableComponent_eq_tsum_indicator hdisj hcov f x
  have hrhs : (fun y ↦ ∑' x : G.graph.reachableComponent y, f (x.val, y)) =
      fun y ↦ ∑' n : ℕ, (θ n).target.indicator (fun z ↦ f ((θ n).symm z, z)) y :=
    funext fun y ↦ tsum_reachableComponent_eq_tsum_indicator hdisj_symm hcov_symm
      (fun p ↦ f (p.2, p.1)) y
  have hm_lhs : ∀ n : ℕ,
      AEMeasurable (fun x : J ↦ (θ n).source.indicator (fun z ↦ f (z, θ n z)) x) G.measure :=
    fun n ↦ ((hf.comp (measurable_id.prodMk (hθm n).2.2.1)).indicator (hθm n).1).aemeasurable
  have hm_rhs : ∀ n : ℕ,
      AEMeasurable (fun y : J ↦ (θ n).target.indicator (fun z ↦ f ((θ n).symm z, z)) y) G.measure :=
    fun n ↦ ((hf.comp ((hθm n).2.2.2.prodMk measurable_id)).indicator (hθm n).2.1).aemeasurable
  rw [hlhs, hrhs, lintegral_tsum hm_lhs, lintegral_tsum hm_rhs]
  refine tsum_congr fun n ↦ ?_
  exact lintegral_indicator_eq_symm G (hθm n).1 (hθm n).2.1 (hθm n).2.2.1 (hθm n).2.2.2
    (hθmp n) hf

end MassTransport

end Graphing

/-! ### Rooted closed `r`-ball classes, cardinality, and finite bounded-degree families -/

section RootedBallClasses

/-- The rooted isomorphism class in `RootedCountableClass` of the closed `r`-ball around `v` in a
locally finite simple graph `H`. -/
noncomputable def ballClass {V : Type*} (H : SimpleGraph V) (hH : H.IsLocallyFinite)
    (r : ℕ) (v : V) : RootedCountableClass :=
  RootedCountableClass.mk
    (@RootedCountableGraph.ofCountable (H.closedBallSet v r)
      (hH.finite_closedBallSet v r).countable.to_subtype
      (H.closedBallGraph v r) (H.connected_closedBallGraph v r) (H.closedBallRoot v r))

theorem ballClass_def {V : Type*} (H : SimpleGraph V) (hH : H.IsLocallyFinite) (r : ℕ) (v : V) :
    H.ballClass hH r v =
      RootedCountableClass.mk
        (@RootedCountableGraph.ofCountable (H.closedBallSet v r)
          (hH.finite_closedBallSet v r).countable.to_subtype
          (H.closedBallGraph v r) (H.connected_closedBallGraph v r) (H.closedBallRoot v r)) := rfl

/-- Two rooted closed balls have equal `SimpleGraph.ballClass` if and only if they are
pointed-isomorphic. -/
theorem ballClass_eq_iff {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (hH₁ : H₁.IsLocallyFinite) (hH₂ : H₂.IsLocallyFinite) {r₁ r₂ : ℕ} {v₁ : V} {v₂ : W} :
    H₁.ballClass hH₁ r₁ v₁ = H₂.ballClass hH₂ r₂ v₂ ↔
      IsPointedIso (H₁.closedBallGraph v₁ r₁) (H₁.closedBallRoot v₁ r₁)
        (H₂.closedBallGraph v₂ r₂) (H₂.closedBallRoot v₂ r₂) := by
  let _ : Countable (H₁.closedBallSet v₁ r₁) :=
    (hH₁.finite_closedBallSet v₁ r₁).countable.to_subtype
  let _ : Countable (H₂.closedBallSet v₂ r₂) :=
    (hH₂.finite_closedBallSet v₂ r₂).countable.to_subtype
  rw [ballClass_def, ballClass_def, RootedCountableClass.mk_eq_iff, RootedCountableGraph.isIso_iff]
  have e₁ := RootedCountableGraph.ofCountablePointedIso (H₁.closedBallGraph v₁ r₁)
    (H₁.connected_closedBallGraph v₁ r₁) (H₁.closedBallRoot v₁ r₁)
  have e₂ := RootedCountableGraph.ofCountablePointedIso (H₂.closedBallGraph v₂ r₂)
    (H₂.connected_closedBallGraph v₂ r₂) (H₂.closedBallRoot v₂ r₂)
  exact ⟨fun h ↦ (IsPointedIso.of_iso e₁).trans (h.trans (IsPointedIso.of_iso e₂).symm),
    fun h ↦ (IsPointedIso.of_iso e₁).symm.trans (h.trans (IsPointedIso.of_iso e₂))⟩

namespace RootedCountableClass

/-- Extended vertex cardinality `x.verts.encard : ℕ∞` lifted to `RootedCountableClass`. -/
noncomputable def vertCard : RootedCountableClass → ℕ∞ :=
  lift (fun x ↦ x.verts.encard) fun x y h ↦ h.elim fun e ↦ by
    rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
    exact ENat.card_congr e.toIso.toEquiv

theorem vertCard_def :
    vertCard = lift (fun x ↦ x.verts.encard) (fun x y h ↦ h.elim fun e ↦ by
      rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
      exact ENat.card_congr e.toIso.toEquiv) := rfl

@[simp, grind =]
theorem vertCard_mk (x : RootedCountableGraph) : (mk x).vertCard = x.verts.encard := rfl

end RootedCountableClass

/-- The vertex cardinality of `H.ballClass hH r v` equals `(H.closedBallSet v r).encard`. -/
theorem vertCard_ballClass_eq_encard {V : Type*} (H : SimpleGraph V) (hH : H.IsLocallyFinite)
    (r : ℕ) (v : V) : (H.ballClass hH r v).vertCard = (H.closedBallSet v r).encard := by
  let _ : Countable (H.closedBallSet v r) := (hH.finite_closedBallSet v r).countable.to_subtype
  rw [ballClass_def, RootedCountableClass.vertCard_mk, ← ENat.card_coe_set_eq,
    ← ENat.card_coe_set_eq]
  exact ENat.card_congr (RootedCountableGraph.ofCountablePointedIso (H.closedBallGraph v r)
    (H.connected_closedBallGraph v r) (H.closedBallRoot v r)).toIso.toEquiv.symm

/-- The vertex cardinality of any locally finite closed `r`-ball class is finite (`≠ ⊤`). -/
theorem vertCard_ballClass_ne_top {V : Type*} (H : SimpleGraph V) (hH : H.IsLocallyFinite)
    (r : ℕ) (v : V) : (H.ballClass hH r v).vertCard ≠ ⊤ := by
  rw [vertCard_ballClass_eq_encard]
  exact (hH.finite_closedBallSet v r).encard_lt_top.ne

/-- Every closed `r`-ball class has strictly positive vertex cardinality (it contains the root). -/
theorem vertCard_ballClass_pos {V : Type*} (H : SimpleGraph V) (hH : H.IsLocallyFinite)
    (r : ℕ) (v : V) : 0 < (H.ballClass hH r v).vertCard := by
  rw [vertCard_ballClass_eq_encard]
  exact Set.Nonempty.encard_pos ⟨v, by simp⟩

/-- In a graph of bounded degree `D`, every closed `r`-ball class has at most `(D + 1) ^ r`
vertices. -/
theorem vertCard_ballClass_le_pow {V : Type*} (H : SimpleGraph V) (hH : H.IsLocallyFinite)
    {D : ℕ} (hD : H.HasBoundedDegree D) (r : ℕ) (v : V) :
    (H.ballClass hH r v).vertCard ≤ ((D + 1) ^ r : ℕ) := by
  rw [vertCard_ballClass_eq_encard]
  exact H.encard_verticalSection_edist_le_pow hD.encard_neighborSet_le r v

/-- Finite set of rooted isomorphism classes of finite connected graphs with at most `(D + 1) ^ r`
vertices. -/
def finiteBallClassesOfDegreeLe (D r : ℕ) : Set RootedCountableClass :=
  {c : RootedCountableClass |
    ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = c ∧ x.verts.Finite ∧ x.verts.ncard ≤ (D + 1) ^ r}

theorem finiteBallClassesOfDegreeLe_def (D r : ℕ) :
    finiteBallClassesOfDegreeLe D r =
      {c : RootedCountableClass |
        ∃ x : RootedCountableGraph,
          RootedCountableClass.mk x = c ∧ x.verts.Finite ∧ x.verts.ncard ≤ (D + 1) ^ r} := rfl

@[simp, grind =]
theorem mem_finiteBallClassesOfDegreeLe_iff {D r : ℕ} {c : RootedCountableClass} :
    c ∈ finiteBallClassesOfDegreeLe D r ↔
      ∃ x : RootedCountableGraph,
        RootedCountableClass.mk x = c ∧ x.verts.Finite ∧ x.verts.ncard ≤ (D + 1) ^ r := Iff.rfl

/-- For every `D, r : ℕ`, `finiteBallClassesOfDegreeLe D r` is finite. -/
theorem finite_finiteBallClassesOfDegreeLe (D r : ℕ) :
    (finiteBallClassesOfDegreeLe D r).Finite :=
  finite_rootedCountableClass_card_le ((D + 1) ^ r)

/-- Every closed `r`-ball class of a graph of bounded degree `D` belongs to
`finiteBallClassesOfDegreeLe D r`. -/
theorem ballClass_mem_finiteBallClassesOfDegreeLe {V : Type*} (H : SimpleGraph V)
    (hH : H.IsLocallyFinite) {D : ℕ} (hD : H.HasBoundedDegree D) (r : ℕ) (v : V) :
    H.ballClass hH r v ∈ finiteBallClassesOfDegreeLe D r := by
  let _ : Countable (H.closedBallSet v r) := (hH.finite_closedBallSet v r).countable.to_subtype
  let x := RootedCountableGraph.ofCountable (H.closedBallGraph v r)
    (H.connected_closedBallGraph v r) (H.closedBallRoot v r)
  have hcard : x.verts.encard ≤ ((D + 1) ^ r : ℕ) := by
    have heq : x.verts.encard = (H.ballClass hH r v).vertCard := rfl
    rw [heq]
    exact H.vertCard_ballClass_le_pow hH hD r v
  exact ⟨x, rfl, Set.encard_le_coe_iff_finite_ncard_le.mp hcard⟩

end RootedBallClasses

/-! ### Measurability of `ballClass` and ball distributions on graphings -/

namespace Graphing

section BallMeasurability

variable {J : Type*} [MeasurableSpace J]

/-- The underlying graph of a graphing is locally finite (`SimpleGraph.IsLocallyFinite`). -/
theorem isLocallyFinite (G : Graphing J) : G.graph.IsLocallyFinite :=
  SimpleGraph.isLocallyFinite_iff.mpr G.isLocallyFiniteBorelGraph.finite_neighborSet

/-- Rooted isomorphism class of the closed `r`-ball around `x : J` in a graphing `G`. -/
noncomputable def ballClass (G : Graphing J) (r : ℕ) (x : J) : RootedCountableClass :=
  G.graph.ballClass G.isLocallyFinite r x

theorem ballClass_def (G : Graphing J) (r : ℕ) (x : J) :
    G.ballClass r x = G.graph.ballClass G.isLocallyFinite r x := rfl

/-- If `G.graph` has bounded degree `D`, every `G.ballClass r x` belongs to
`finiteBallClassesOfDegreeLe D r`. -/
theorem ballClass_mem_finiteBallClassesOfDegreeLe (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (r : ℕ) (x : J) :
    G.ballClass r x ∈ finiteBallClassesOfDegreeLe D r :=
  G.graph.ballClass_mem_finiteBallClassesOfDegreeLe G.isLocallyFinite hD r x

/-- Probability that a random vertex of `G` has closed `r`-ball in the rooted isomorphism class `c`.
-/
noncomputable def ballProb (G : Graphing J) (r : ℕ) (c : RootedCountableClass) : ℝ :=
  (G.measure {x : J | G.ballClass r x = c}).toReal

theorem ballProb_def (G : Graphing J) (r : ℕ) (c : RootedCountableClass) :
    G.ballProb r c = (G.measure {x : J | G.ballClass r x = c}).toReal := rfl

/-- Every ball probability `G.ballProb r c` is nonnegative. -/
theorem ballProb_nonneg (G : Graphing J) (r : ℕ) (c : RootedCountableClass) :
    0 ≤ G.ballProb r c :=
  ENNReal.toReal_nonneg

/-- Every ball probability `G.ballProb r c` is at most `1`. -/
theorem ballProb_le_one (G : Graphing J) (r : ℕ) (c : RootedCountableClass) :
    G.ballProb r c ≤ 1 := by
  rw [ballProb_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)

/-- Under a degree bound `D`, every rooted isomorphism class outside
`finiteBallClassesOfDegreeLe D r` has ball probability `0`. -/
theorem ballProb_eq_zero_of_notMem (G : Graphing J) {D : ℕ} (hD : G.graph.HasBoundedDegree D)
    (r : ℕ) {c : RootedCountableClass} (hc : c ∉ finiteBallClassesOfDegreeLe D r) :
    G.ballProb r c = 0 := by
  have hemp : {x : J | G.ballClass r x = c} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hxc
    exact hc (hxc ▸ G.ballClass_mem_finiteBallClassesOfDegreeLe hD r x)
  rw [ballProb_def, hemp, measure_empty, ENNReal.toReal_zero]

variable [StandardBorelSpace J]

/-- On a standard Borel space, the locus `{x : J | G.ballClass r x = c}` of vertices whose closed
`r`-ball belongs to a given rooted isomorphism class `c` is measurable. -/
theorem measurableSet_ballClass_eq (G : Graphing J) (r : ℕ) (c : RootedCountableClass) :
    MeasurableSet {x : J | G.ballClass r x = c} := by
  classical
  have _ : Nonempty J := G.nonempty
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  let M : ℕ := (D + 1) ^ r
  have hR_meas : MeasurableSet (G.graph.distRelSet r) :=
    G.isBorelGraph.measurableSet_edist_le hD.encard_neighborSet_le r
  have hR_sec : ∀ x : J, (Descriptive.verticalSection (G.graph.distRelSet r) x).encard ≤ M :=
    G.graph.encard_verticalSection_edist_le_pow hD.encard_neighborSet_le r
  let g : Fin M → J → J := fun i ↦ Descriptive.borelSectionFn (G.graph.distRelSet r) M i
  have hg_meas : ∀ i : Fin M, Measurable (g i) :=
    fun i ↦ hR_meas.measurable_borelSectionFn hR_sec i
  have hrange : ∀ x : J, Set.range (fun i : Fin M ↦ g i x) = G.graph.closedBallSet x r := fun x ↦ by
    have hx : x ∈ Prod.fst '' G.graph.distRelSet r := ⟨(x, x), by simp, rfl⟩
    exact Descriptive.range_borelSectionFn_eq_verticalSection hR_sec hx
  let P := (Fin M × Fin M → Bool) × (Fin M × Fin M → Bool) × (Fin M → Bool)
  let pat : J → P := fun x ↦
    (fun q ↦ decide (g q.1 x = g q.2 x),
     fun q ↦ decide (G.graph.Adj (g q.1 x) (g q.2 x)),
     fun i ↦ decide (g i x = x))
  have hpat_meas : ∀ p : P, MeasurableSet {x : J | pat x = p} := by
    rintro ⟨eqB, adjB, rootB⟩
    have heq : {x : J | pat x = (eqB, adjB, rootB)} =
        (⋂ q : Fin M × Fin M,
          if eqB q then {x : J | g q.1 x = g q.2 x} else {x : J | g q.1 x = g q.2 x}ᶜ) ∩
        ((⋂ q : Fin M × Fin M,
          if adjB q then {x : J | G.graph.Adj (g q.1 x) (g q.2 x)}
          else {x : J | G.graph.Adj (g q.1 x) (g q.2 x)}ᶜ) ∩
        (⋂ i : Fin M,
          if rootB i then {x : J | g i x = x} else {x : J | g i x = x}ᶜ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      dsimp only [pat]
      rw [Prod.mk.injEq, Prod.mk.injEq, funext_iff, funext_iff, funext_iff]
      refine and_congr (forall_congr' fun q ↦ ?_)
        (and_congr (forall_congr' fun q ↦ ?_) (forall_congr' fun i ↦ ?_))
      · cases eqB q <;> simp
      · cases adjB q <;> simp
      · cases rootB i <;> simp
    rw [heq]
    refine (MeasurableSet.iInter fun q ↦ ?_).inter
      ((MeasurableSet.iInter fun q ↦ ?_).inter (MeasurableSet.iInter fun i ↦ ?_))
    · have hm : MeasurableSet {x : J | g q.1 x = g q.2 x} :=
        (hg_meas q.1).measurableSet_eq_of_standardBorel (hg_meas q.2)
      cases eqB q
      · exact hm.compl
      · exact hm
    · have hm : MeasurableSet {x : J | G.graph.Adj (g q.1 x) (g q.2 x)} :=
        ((hg_meas q.1).prodMk (hg_meas q.2)) G.isBorelGraph.measurableSet_adj
      cases adjB q
      · exact hm.compl
      · exact hm
    · have hm : MeasurableSet {x : J | g i x = x} :=
        (hg_meas i).measurableSet_eq_of_standardBorel measurable_id
      cases rootB i
      · exact hm.compl
      · exact hm
  have hpat_eq : ∀ {x y : J}, pat x = pat y → G.ballClass r x = G.ballClass r y := by
    intro x y hxy
    have heqB : ∀ i j : Fin M, g i x = g j x ↔ g i y = g j y := fun i j ↦ by
      have h := congrFun (congrArg Prod.fst hxy) (i, j)
      simpa [pat] using h
    have hadjB : ∀ i j : Fin M, G.graph.Adj (g i x) (g j x) ↔ G.graph.Adj (g i y) (g j y) :=
      fun i j ↦ by
        have h := congrFun (congrArg (fun p ↦ p.2.1) hxy) (i, j)
        simpa [pat] using h
    have hrootB : ∀ i : Fin M, g i x = x ↔ g i y = y := fun i ↦ by
      have h := congrFun (congrArg (fun p ↦ p.2.2) hxy) i
      simpa [pat] using h
    have hmemX : ∀ u : G.graph.closedBallSet x r, ∃ i : Fin M, g i x = u.val := fun u ↦ by
      rw [← Set.mem_range, hrange x]; exact u.property
    have hmemY : ∀ v : G.graph.closedBallSet y r, ∃ i : Fin M, g i y = v.val := fun v ↦ by
      rw [← Set.mem_range, hrange y]; exact v.property
    let idxX : G.graph.closedBallSet x r → Fin M := fun u ↦ (hmemX u).choose
    have hidxX : ∀ u : G.graph.closedBallSet x r, g (idxX u) x = u.val :=
      fun u ↦ (hmemX u).choose_spec
    let idxY : G.graph.closedBallSet y r → Fin M := fun v ↦ (hmemY v).choose
    have hidxY : ∀ v : G.graph.closedBallSet y r, g (idxY v) y = v.val :=
      fun v ↦ (hmemY v).choose_spec
    let toF : G.graph.closedBallSet x r → G.graph.closedBallSet y r :=
      fun u ↦ ⟨g (idxX u) y, by rw [← hrange y]; exact ⟨idxX u, rfl⟩⟩
    let invF : G.graph.closedBallSet y r → G.graph.closedBallSet x r :=
      fun v ↦ ⟨g (idxY v) x, by rw [← hrange x]; exact ⟨idxY v, rfl⟩⟩
    let iso : G.graph.closedBallGraph x r ≃g G.graph.closedBallGraph y r :=
      { toEquiv :=
          ⟨toF, invF,
            fun u ↦ Subtype.ext (((heqB (idxY (toF u)) (idxX u)).mpr (hidxY (toF u))).trans
              (hidxX u)),
            fun v ↦ Subtype.ext (((heqB (idxX (invF v)) (idxY v)).mp (hidxX (invF v))).trans
              (hidxY v))⟩
        map_rel_iff' := fun {u₁ u₂} ↦ by
          change G.graph.Adj (g (idxX u₁) y) (g (idxX u₂) y) ↔ G.graph.Adj u₁.val u₂.val
          rw [← hadjB (idxX u₁) (idxX u₂), hidxX u₁, hidxX u₂] }
    rw [ballClass_def, ballClass_def, SimpleGraph.ballClass_eq_iff]
    exact ⟨⟨iso, Subtype.ext ((hrootB (idxX (G.graph.closedBallRoot x r))).mp
      (hidxX (G.graph.closedBallRoot x r)))⟩⟩
  let Q : Set P := {p : P | ∃ x : J, pat x = p ∧ G.ballClass r x = c}
  have hunion : {x : J | G.ballClass r x = c} = ⋃ p ∈ Q, {x : J | pat x = p} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Q]
    exact ⟨fun hx ↦ ⟨pat x, ⟨x, rfl, hx⟩, rfl⟩,
      fun ⟨_, ⟨y, hyp, hyc⟩, hxp⟩ ↦ (hpat_eq (hxp.trans hyp.symm)).trans hyc⟩
  rw [hunion]
  exact MeasurableSet.biUnion (Set.to_countable Q) fun p _ ↦ hpat_meas p

/-- On a standard Borel space, the closed `r`-ball probabilities of a graphing of bounded degree `D`
sum to `1` over `(finite_finiteBallClassesOfDegreeLe D r).toFinset`. -/
theorem sum_ballProb_eq_one (G : Graphing J) {D : ℕ} (hD : G.graph.HasBoundedDegree D) (r : ℕ) :
    ∑ c ∈ (finite_finiteBallClassesOfDegreeLe D r).toFinset, G.ballProb r c = 1 := by
  let S := (finite_finiteBallClassesOfDegreeLe D r).toFinset
  have hdisj : Set.PairwiseDisjoint (S : Set RootedCountableClass)
      (fun c ↦ {x : J | G.ballClass r x = c}) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨h1, h2⟩
    exact hne (h1.symm.trans h2)
  have hunion : (⋃ c ∈ S, {x : J | G.ballClass r x = c}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S,
      Set.Finite.mem_toFinset]
    exact ⟨G.ballClass r x, G.ballClass_mem_finiteBallClassesOfDegreeLe hD r x, rfl⟩
  have hsum : ∑ c ∈ S, G.measure {x : J | G.ballClass r x = c} = 1 := by
    rw [← measure_biUnion_finset hdisj (fun c _ ↦ G.measurableSet_ballClass_eq r c),
      hunion, measure_univ]
  simp only [ballProb_def]
  rw [← ENNReal.toReal_sum fun c _ ↦ measure_ne_top G.measure _, hsum, ENNReal.toReal_one]

end BallMeasurability

end Graphing

/-! ### Finite graph ball distributions and Benjamini–Schramm local convergence -/

section LocalConvergence

/-- Empirical probability that a uniformly random vertex of a finite simple graph `H` has closed
`r`-ball in the rooted isomorphism class `c`. -/
noncomputable def finiteBallProb {V : Type*} [Fintype V] (H : SimpleGraph V)
    (r : ℕ) (c : RootedCountableClass) : ℝ :=
  ({v : V | H.ballClass (IsLocallyFinite.of_finite H) r v = c}.ncard : ℝ) / (Fintype.card V : ℝ)

theorem finiteBallProb_def {V : Type*} [Fintype V] (H : SimpleGraph V)
    (r : ℕ) (c : RootedCountableClass) :
    H.finiteBallProb r c =
      ({v : V | H.ballClass (IsLocallyFinite.of_finite H) r v = c}.ncard : ℝ) /
        (Fintype.card V : ℝ) := rfl

/-- Every finite-graph ball probability `H.finiteBallProb r c` is nonnegative. -/
theorem finiteBallProb_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V)
    (r : ℕ) (c : RootedCountableClass) : 0 ≤ H.finiteBallProb r c :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every finite-graph ball probability `H.finiteBallProb r c` is at most `1`. -/
theorem finiteBallProb_le_one {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (r : ℕ) (c : RootedCountableClass) : H.finiteBallProb r c ≤ 1 := by
  rw [finiteBallProb_def, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact Nat.cast_le.mpr
    ((Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))

/-- The empirical ball distribution `H.finiteBallProb r c` agrees with the graphing ball
distribution `(Graphing.ofFiniteGraph H).ballProb r c`. -/
theorem finiteBallProb_eq_ofFiniteGraph_ballProb {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (H : SimpleGraph V)
    (r : ℕ) (c : RootedCountableClass) :
    H.finiteBallProb r c = (Graphing.ofFiniteGraph H).ballProb r c := by
  rw [finiteBallProb_def, Graphing.ballProb_def, Graphing.ofFiniteGraph_measure]
  let A : Set V := {v : V | H.ballClass (IsLocallyFinite.of_finite H) r v = c}
  have hset : {v : V | (Graphing.ofFiniteGraph H).ballClass r v = c} = A := rfl
  rw [hset]
  change (A.ncard : ℝ) / (Fintype.card V : ℝ) =
    (((Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count) A).toReal
  rw [smul_apply, smul_eq_mul, Measure.count_apply (MeasurableSet.of_discrete (s := A)),
    ← (Set.toFinite A).cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The empirical closed `r`-ball probabilities of a finite graph `H` of bounded degree `D` sum to
`1` over `(finite_finiteBallClassesOfDegreeLe D r).toFinset`. -/
theorem sum_finiteBallProb_eq_one {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V)
    {D : ℕ} (hD : H.HasBoundedDegree D) (r : ℕ) :
    ∑ c ∈ (finite_finiteBallClassesOfDegreeLe D r).toFinset, H.finiteBallProb r c = 1 := by
  classical
  let S := (finite_finiteBallClassesOfDegreeLe D r).toFinset
  simp only [finiteBallProb_def]
  rw [← Finset.sum_div]
  have hcard : ∀ c ∈ S,
      ({v : V | H.ballClass (IsLocallyFinite.of_finite H) r v = c}.ncard : ℝ) =
        ((Finset.univ.filter fun v : V ↦
          H.ballClass (IsLocallyFinite.of_finite H) r v = c).card : ℝ) := fun c _ ↦ by
    congr 1
    have heq : {v : V | H.ballClass (IsLocallyFinite.of_finite H) r v = c} =
        ((Finset.univ.filter fun v : V ↦
          H.ballClass (IsLocallyFinite.of_finite H) r v = c : Finset V) : Set V) := by
      ext v; simp
    rw [heq, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl hcard, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := fun v : V ↦
      H.ballClass (IsLocallyFinite.of_finite H) r v)
      (fun v _ ↦ (finite_finiteBallClassesOfDegreeLe D r).mem_toFinset.mpr
        (H.ballClass_mem_finiteBallClassesOfDegreeLe (IsLocallyFinite.of_finite H) hD r v)),
    Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Benjamini–Schramm local convergence**: a sequence of finite simple graphs `(H n)` locally
converges to a graphing `G` (`LocallyConvergesTo H G`) if for every radius `r ≥ 1` and every
rooted isomorphism class `c`, the empirical closed `r`-ball probabilities `(H n).finiteBallProb r c`
converge to `G.ballProb r c`. -/
def LocallyConvergesTo {J : Type*} [MeasurableSpace J] {V : ℕ → Type*}
    [∀ n, Fintype (V n)] (H : ∀ n, SimpleGraph (V n))
    (G : Graphing J) : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ c : RootedCountableClass,
    Tendsto (fun n ↦ (H n).finiteBallProb r c) atTop (nhds (G.ballProb r c))

theorem locallyConvergesTo_def {J : Type*} [MeasurableSpace J] {V : ℕ → Type*}
    [∀ n, Fintype (V n)] (H : ∀ n, SimpleGraph (V n)) (G : Graphing J) :
    LocallyConvergesTo H G =
      (∀ (r : ℕ), 1 ≤ r → ∀ c : RootedCountableClass,
        Tendsto (fun n ↦ (H n).finiteBallProb r c) atTop (nhds (G.ballProb r c))) := rfl

@[simp, grind =]
theorem locallyConvergesTo_iff {J : Type*} [MeasurableSpace J] {V : ℕ → Type*}
    [∀ n, Fintype (V n)] {H : ∀ n, SimpleGraph (V n)} {G : Graphing J} :
    LocallyConvergesTo H G ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ c : RootedCountableClass,
        Tendsto (fun n ↦ (H n).finiteBallProb r c) atTop (nhds (G.ballProb r c)) := Iff.rfl

/-- Every constant sequence of copies of a finite simple graph `H` locally converges to its
canonical uniform graphing `Graphing.ofFiniteGraph H`. -/
theorem locallyConvergesTo_const {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (H : SimpleGraph V) :
    LocallyConvergesTo (V := fun _ ↦ V) (fun _ ↦ H) (Graphing.ofFiniteGraph H) := by
  intro r _ c
  rw [← H.finiteBallProb_eq_ofFiniteGraph_ballProb r c]
  exact tendsto_const_nhds

end LocalConvergence

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses

/-- Positive witness: the constant sequence of `K₂` graphs locally converges to
`completeTwoGraphing`. -/
theorem locallyConvergesTo_completeTwoGraphing :
    LocallyConvergesTo (V := fun _ ↦ Fin 2) (fun _ ↦ (⊤ : SimpleGraph (Fin 2)))
      completeTwoGraphing :=
  locallyConvergesTo_const (⊤ : SimpleGraph (Fin 2))

/-- Negative witness: the constant sequence of `K₂` graphs does not locally converge to
`pathThreeGraphing`, separated by the `1`-ball class of `K₂` (which has probability `1` in `K₂`
and probability at most `2 / 3` in `P₃` since the middle vertex of `P₃` has a `3`-vertex
`1`-ball). -/
theorem not_locallyConvergesTo_completeTwo_pathThreeGraphing :
    ¬ LocallyConvergesTo (V := fun _ ↦ Fin 2) (fun _ ↦ (⊤ : SimpleGraph (Fin 2)))
        pathThreeGraphing := by
  intro hconv
  let K2 : SimpleGraph (Fin 2) := ⊤
  let hK2 : K2.IsLocallyFinite := IsLocallyFinite.of_finite K2
  let c : RootedCountableClass := K2.ballClass hK2 1 0
  have hballK2 : ∀ v : Fin 2, K2.ballClass hK2 1 v = c := fun v ↦ by
    fin_cases v
    · rfl
    · rw [ballClass_eq_iff]
      let sw : K2 ≃g K2 :=
        { toEquiv := Equiv.swap (0 : Fin 2) 1
          map_rel_iff' := fun {a b} ↦ by
            simp only [K2, top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
      exact ⟨(PointedIso.mk sw (Equiv.swap_apply_right 0 1)).restrictClosedBall 1⟩
  have hprobK2 : K2.finiteBallProb 1 c = 1 := by
    have huniv : {v : Fin 2 | K2.ballClass hK2 1 v = c} = Set.univ :=
      Set.eq_univ_of_forall hballK2
    rw [finiteBallProb_def, huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  have hc_card : c.vertCard = 2 := by
    rw [vertCard_ballClass_eq_encard]
    have huniv : K2.closedBallSet 0 1 = Set.univ := by
      ext x; rw [closedBallSet_one]; fin_cases x <;> simp [K2]
    rw [huniv, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have hmid_ne :
      Graphing.pathThreeGraph.ballClass (IsLocallyFinite.of_finite Graphing.pathThreeGraph) 1 1 ≠
        c := by
    intro heq
    have hcard3 :
        (Graphing.pathThreeGraph.ballClass (IsLocallyFinite.of_finite Graphing.pathThreeGraph)
          1 1).vertCard = 3 := by
      rw [vertCard_ballClass_eq_encard]
      have huniv : Graphing.pathThreeGraph.closedBallSet 1 1 = Set.univ := by
        ext x; rw [closedBallSet_one]; fin_cases x <;> simp
      rw [huniv, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    rw [heq, hc_card] at hcard3
    norm_num at hcard3
  have hprobP3 : pathThreeGraphing.ballProb 1 c ≤ 2 / 3 := by
    rw [pathThreeGraphing_def,
      ← Graphing.pathThreeGraph.finiteBallProb_eq_ofFiniteGraph_ballProb 1 c, finiteBallProb_def]
    have hsub : {v : Fin 3 |
        Graphing.pathThreeGraph.ballClass (IsLocallyFinite.of_finite Graphing.pathThreeGraph)
          1 v = c} ⊆ ({0, 2} : Set (Fin 3)) := by
      intro v hv
      fin_cases v
      · exact Set.mem_insert 0 _
      · exact False.elim (hmid_ne hv)
      · exact Set.mem_insert_of_mem 0 (Set.mem_singleton 2)
    have hle : ({v : Fin 3 |
        Graphing.pathThreeGraph.ballClass (IsLocallyFinite.of_finite Graphing.pathThreeGraph)
          1 v = c}.ncard : ℝ) ≤ 2 := by
      have hnc : {v : Fin 3 |
          Graphing.pathThreeGraph.ballClass (IsLocallyFinite.of_finite Graphing.pathThreeGraph)
            1 v = c}.ncard ≤ 2 :=
        (Set.ncard_le_ncard hsub ((Set.finite_singleton (2 : Fin 3)).insert 0)).trans_eq
          (Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2))
      exact_mod_cast hnc
    calc ({v : Fin 3 |
            Graphing.pathThreeGraph.ballClass (IsLocallyFinite.of_finite Graphing.pathThreeGraph)
              1 v = c}.ncard : ℝ)
          / (Fintype.card (Fin 3) : ℝ)
        ≤ 2 / (Fintype.card (Fin 3) : ℝ) := by gcongr
      _ = 2 / 3 := by norm_num
  have htend : Tendsto (fun _ : ℕ ↦ K2.finiteBallProb 1 c) atTop
      (nhds (pathThreeGraphing.ballProb 1 c)) := hconv 1 le_rfl c
  simp only [hprobK2] at htend
  have heq1 : (1 : ℝ) = pathThreeGraphing.ballProb 1 c :=
    tendsto_nhds_unique tendsto_const_nhds htend
  linarith

end Witnesses

end SimpleGraph
