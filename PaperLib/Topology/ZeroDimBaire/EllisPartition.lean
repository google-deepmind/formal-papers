module

public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Dimension.TotallyNormal
public import PaperLib.Topology.Instances.SequenceMetric

import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Topology.LocallyFinite

/-!
# Ellis's Clopen Refinement Theorem for Ultranormal Paracompact Spaces

This module proves Ellis's theorem (1954): every open covering of an ultranormal paracompact space
(in particular, any ultranormal metrizable or pseudometrizable space, via Stone's theorem
`TopologicalSpace.PseudoMetrizableSpace.toParacompactSpace`) admits both a precise
pairwise-disjoint clopen refinement and a pairwise-disjoint refinement by nonempty clopen subsets
indexed by a type `J : Type u` admitting an injection into `X`. As a metric specialization, every
ultranormal metrizable space equipped with a compatible metric admits, for every `ε > 0`, a
pairwise-disjoint cover by nonempty bounded clopen subsets of diameter at most `ε`. Positive
witnesses on `Bool`, `ℕ`, and Cantor space `ℕ → Bool`, together with a negative witness on `ℝ`,
demonstrate non-vacuity and sharpness of ultranormality.

## Main declarations

- `UltranormalSpace.exists_precise_pairwiseDisjoint_isClopen_refinement`: precise
  pairwise-disjoint clopen refinement indexed on the same type `ι`.
- `UltranormalSpace.exists_pairwiseDisjoint_isClopen_refinement`: pairwise-disjoint refinement by
  nonempty clopen sets indexed by `J : Type u` with `Nonempty (J ↪ X)`.
- `UltranormalSpace.exists_pairwiseDisjoint_isClopen_cover_of_pseudoMetric`,
  `UltranormalSpace.exists_pairwiseDisjoint_isClopen_cover_of_metric`,
  `UltranormalSpace.exists_pairwiseDisjoint_isClopen_cover_of_metricSpace`:
  diameter-`ε` pairwise-disjoint nonempty clopen covers for ultranormal (pseudo)metrizable spaces.
- `UltranormalSpace.exists_pairwiseDisjoint_isClopen_refinement_bool`,
  `UltranormalSpace.exists_pairwiseDisjoint_isClopen_refinement_nat`,
  `UltranormalSpace.exists_pairwiseDisjoint_isClopen_cover_cantor`,
  `UltranormalSpace.not_exists_pairwiseDisjoint_isClopen_refinement_real`: positive and negative
  witnesses.

## References

* Yoshito Ishiki, *Strongly rigid metrics in spaces of metrics*, arXiv:2210.02170 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Function Order Set TopologicalSpace Topology

universe u

namespace UltranormalSpace

section ClopenRefinement

variable {X : Type u} [TopologicalSpace X] [UltranormalSpace X]

/-- **Ellis's clopen refinement theorem** (precise same-index form): every open covering
`(U i)_{i ∈ ι}` of an ultranormal paracompact space admits a pairwise-disjoint clopen refinement
`(D i)_{i ∈ ι}` with `D i ⊆ U i` and `⋃ i, D i = Set.univ`. -/
theorem exists_precise_pairwiseDisjoint_isClopen_refinement [ParacompactSpace X] {ι : Type*}
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ) :
    ∃ D : ι → Set X,
      (∀ i, IsClopen (D i)) ∧
      Pairwise (Disjoint on D) ∧
      (⋃ i, D i) = Set.univ ∧
      (∀ i, D i ⊆ U i) := by
  classical
  obtain ⟨V, hVo, hVc, hVlf, hVU⟩ := precise_refinement U hUo hUc
  obtain ⟨W, hWo, _, hWc, -, hWcl⟩ :=
    exists_pointFinite_open_closure_subset hVo hVlf.pointFinite hVc
  have hcl_sub_C : ∀ i : ι,
      ∃ C : Set X, IsClopen C ∧ closure (W i) ⊆ C ∧ C ⊆ V i := by
    intro i
    obtain ⟨C, hCc, hWC, hCV⟩ := UltranormalSpace.exists_isClopen_of_disjoint
      isClosed_closure (hVo i).isClosed_compl (disjoint_compl_right_iff_subset.mpr (hWcl i))
    exact ⟨C, hCc, hWC, disjoint_compl_right_iff_subset.mp hCV⟩
  choose C hCc hWC hCV using hcl_sub_C
  have hClf : LocallyFinite C := hVlf.subset hCV
  obtain ⟨_, hwf⟩ := exists_wellFoundedLT ι
  let D : ι → Set X := fun i ↦ C i \ ⋃ (j : ι) (_ : j < i), C j
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro i
    have hlt_closed : IsClosed (⋃ (j : ι) (_ : j < i), C j) := by
      have heq : (⋃ (j : ι) (_ : j < i), C j) = ⋃ (j : {j : ι // j < i}), C j.val := by
        ext x
        simp
      rw [heq]
      exact (hClf.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ (hCc j.val).isClosed
    have hlt_open : IsOpen (⋃ (j : ι) (_ : j < i), C j) :=
      isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hCc j).isOpen
    exact (hCc i).diff ⟨hlt_closed, hlt_open⟩
  · intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hx₂.2 (mem_iUnion₂.mpr ⟨i₁, hlt, hx₁.1⟩)
    · exact hx₁.2 (mem_iUnion₂.mpr ⟨i₂, hlt, hx₂.1⟩)
  · refine eq_univ_of_forall fun x ↦ ?_
    have hne : {i : ι | x ∈ C i}.Nonempty := by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hWc ▸ mem_univ x)
      exact ⟨i, hWC i (subset_closure hxi)⟩
    let i₀ := hwf.min {i : ι | x ∈ C i} hne
    have hxi₀ : x ∈ C i₀ := hwf.min_mem {i : ι | x ∈ C i} hne
    refine mem_iUnion.mpr ⟨i₀, hxi₀, fun hxlt ↦ ?_⟩
    obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.mp hxlt
    exact hwf.not_lt_min {i : ι | x ∈ C i} hxj hjlt
  · intro i
    exact Set.sdiff_subset.trans ((hCV i).trans (hVU i))

/-- **Ellis's clopen refinement theorem** (nonempty-block form): every open covering
`(U i)_{i ∈ ι}` of an ultranormal paracompact space `X : Type u` admits a refinement `(O j)_{j ∈ J}`
into pairwise-disjoint nonempty clopen sets covering `X`, indexed by `J : Type u` with
`Nonempty (J ↪ X)`. -/
theorem exists_pairwiseDisjoint_isClopen_refinement [ParacompactSpace X] {ι : Type*}
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ) :
    ∃ (J : Type u) (O : J → Set X),
      Nonempty (J ↪ X) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, ∃ i, O j ⊆ U i) := by
  classical
  obtain ⟨D, hDc, hDdisj, hDcov, hDU⟩ :=
    exists_precise_pairwiseDisjoint_isClopen_refinement U hUo hUc
  let J : Type u := {S : Set X // ∃ i : ι, S = D i ∧ S.Nonempty}
  let O : J → Set X := Subtype.val
  have hemb : Nonempty (J ↪ X) := by
    let f : J → X := fun j ↦ j.property.choose_spec.2.some
    have hf_inj : Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      have hSne : j₁.val ≠ j₂.val := fun h ↦ hne (Subtype.ext h)
      obtain ⟨i₁, hi₁, hne₁⟩ := j₁.property
      obtain ⟨i₂, hi₂, hne₂⟩ := j₂.property
      have hine : i₁ ≠ i₂ := fun h ↦ hSne (hi₁.trans (h ▸ hi₂.symm))
      have hdisj : Disjoint j₁.val j₂.val := hi₁ ▸ hi₂ ▸ hDdisj hine
      have hm₁ : f j₁ ∈ j₁.val := j₁.property.choose_spec.2.some_mem
      have hm₂ : f j₁ ∈ j₂.val := heq ▸ j₂.property.choose_spec.2.some_mem
      exact Set.disjoint_left.mp hdisj hm₁ hm₂
    exact ⟨⟨f, hf_inj⟩⟩
  refine ⟨J, O, hemb, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi, _⟩ := j.property
    dsimp [O]
    rw [hi]
    exact hDc i
  · intro j
    exact j.property.choose_spec.2
  · intro j₁ j₂ hne
    have hSne : j₁.val ≠ j₂.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨i₁, hi₁, _⟩ := j₁.property
    obtain ⟨i₂, hi₂, _⟩ := j₂.property
    have hine : i₁ ≠ i₂ := fun h ↦ hSne (hi₁.trans (h ▸ hi₂.symm))
    dsimp [O, Function.onFun]
    rw [hi₁, hi₂]
    exact hDdisj hine
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hDcov ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨⟨D i, i, rfl, ⟨x, hxi⟩⟩, hxi⟩
  · intro j
    obtain ⟨i, hi, _⟩ := j.property
    refine ⟨i, ?_⟩
    dsimp [O]
    rw [hi]
    exact hDU i

end ClopenRefinement

section MetricRefinement

private lemma isBounded_and_diam_le_of_subset_ball {X : Type*} [PseudoMetricSpace X]
    {O : Set X} {x : X} {ε : ℝ} (hε : 0 < ε) (hsub : O ⊆ Metric.ball x (ε / 2)) :
    Bornology.IsBounded O ∧ Metric.diam O ≤ ε := by
  have hball_bdd : Bornology.IsBounded (Metric.ball x (ε / 2)) := Metric.isBounded_ball
  have hObdd : Bornology.IsBounded O := hball_bdd.subset hsub
  have hdiam_ball : Metric.diam (Metric.ball x (ε / 2)) ≤ 2 * (ε / 2) :=
    Metric.diam_ball (half_pos hε).le
  have hdiam : Metric.diam O ≤ ε :=
    ((Metric.diam_mono hsub hball_bdd).trans hdiam_ball).trans_eq (by ring)
  exact ⟨hObdd, hdiam⟩

private lemma isOpen_ball_of_eq {X : Type*} [t : TopologicalSpace X] (m : PseudoMetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = t) (x : X) (r : ℝ) :
    IsOpen (@Metric.ball X m x r) := by
  have ho : @IsOpen X m.toUniformSpace.toTopologicalSpace (@Metric.ball X m x r) :=
    @Metric.isOpen_ball X m x r
  rwa [hm] at ho

private lemma mem_ball_self_of_pos {X : Type*} (m : PseudoMetricSpace X) (x : X) {r : ℝ}
    (hr : 0 < r) : x ∈ @Metric.ball X m x r :=
  @Metric.mem_ball_self X m x r hr

/-- Pseudometric mesh cover: in an ultranormal pseudometrizable space `X` equipped with a
compatible pseudometric `m`, every `ε > 0` admits a pairwise-disjoint cover by nonempty bounded
clopen subsets of diameter at most `ε`, indexed by `J : Type u` with `Nonempty (J ↪ X)`. -/
theorem exists_pairwiseDisjoint_isClopen_cover_of_pseudoMetric
    {X : Type u} [t : TopologicalSpace X] [UltranormalSpace X] [PseudoMetrizableSpace X]
    (m : PseudoMetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type u) (O : J → Set X),
      Nonempty (J ↪ X) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, @Bornology.IsBounded X m.toBornology (O j) ∧
        @Metric.diam X m (O j) ≤ ε) := by
  let _ : ParacompactSpace X := TopologicalSpace.PseudoMetrizableSpace.toParacompactSpace
  let B : X → Set X := fun x ↦ @Metric.ball X m x (ε / 2)
  have hBo : ∀ x : X, IsOpen (B x) := fun x ↦ isOpen_ball_of_eq m hm x (ε / 2)
  have hBc : (⋃ x : X, B x) = Set.univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_ball_self_of_pos m x (half_pos hε)⟩
  obtain ⟨J, O, hemb, hOc, hOne, hOdisj, hOcov, hOB⟩ :=
    exists_pairwiseDisjoint_isClopen_refinement B hBo hBc
  refine ⟨J, O, hemb, hOc, hOne, hOdisj, hOcov, fun j ↦ ?_⟩
  obtain ⟨x, hx⟩ := hOB j
  exact @isBounded_and_diam_le_of_subset_ball X m (O j) x ε hε hx

/-- Metric mesh cover: in an ultranormal metrizable space `X` equipped with a compatible metric `m`,
every `ε > 0` admits a pairwise-disjoint cover by nonempty bounded clopen subsets of diameter at
most `ε`, indexed by `J : Type u` with `Nonempty (J ↪ X)`. -/
theorem exists_pairwiseDisjoint_isClopen_cover_of_metric
    {X : Type u} [t : TopologicalSpace X] [UltranormalSpace X] [MetrizableSpace X]
    (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type u) (O : J → Set X),
      Nonempty (J ↪ X) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, @Bornology.IsBounded X m.toPseudoMetricSpace.toBornology (O j) ∧
        @Metric.diam X m.toPseudoMetricSpace (O j) ≤ ε) :=
  exists_pairwiseDisjoint_isClopen_cover_of_pseudoMetric m.toPseudoMetricSpace hm hε

/-- Metric mesh cover for a space already carrying a `[MetricSpace X]` instance. -/
theorem exists_pairwiseDisjoint_isClopen_cover_of_metricSpace
    {X : Type u} [MetricSpace X] [UltranormalSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type u) (O : J → Set X),
      Nonempty (J ↪ X) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, Bornology.IsBounded (O j) ∧ Metric.diam (O j) ≤ ε) :=
  exists_pairwiseDisjoint_isClopen_cover_of_metric ‹MetricSpace X› rfl hε

end MetricRefinement

section Witnesses

/-- Positive witness: every open cover of `Bool` admits a pairwise-disjoint nonempty clopen
refinement. -/
theorem exists_pairwiseDisjoint_isClopen_refinement_bool {ι : Type*}
    (U : ι → Set Bool) (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ) :
    ∃ (J : Type) (O : J → Set Bool),
      Nonempty (J ↪ Bool) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, ∃ i, O j ⊆ U i) :=
  exists_pairwiseDisjoint_isClopen_refinement U hUo hUc

/-- Positive witness: every open cover of discrete `ℕ` admits a pairwise-disjoint nonempty clopen
refinement. -/
theorem exists_pairwiseDisjoint_isClopen_refinement_nat {ι : Type*}
    (U : ι → Set ℕ) (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ) :
    ∃ (J : Type) (O : J → Set ℕ),
      Nonempty (J ↪ ℕ) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, ∃ i, O j ⊆ U i) :=
  exists_pairwiseDisjoint_isClopen_refinement U hUo hUc

/-- Positive non-discrete witness: Cantor space `ℕ → Bool` is compact, ultranormal, and metrizable,
so for every `ε > 0` it admits a pairwise-disjoint nonempty bounded clopen cover of diameter at
most `ε` under `PiNat.invFirstDiffMetricSpace Bool`. -/
theorem exists_pairwiseDisjoint_isClopen_cover_cantor {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Type) (O : J → Set (ℕ → Bool)),
      Nonempty (J ↪ (ℕ → Bool)) ∧
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      Pairwise (Disjoint on O) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j,
        @Bornology.IsBounded (ℕ → Bool)
          (PiNat.invFirstDiffMetricSpace Bool).toPseudoMetricSpace.toBornology (O j) ∧
        @Metric.diam (ℕ → Bool)
          (PiNat.invFirstDiffMetricSpace Bool).toPseudoMetricSpace (O j) ≤ ε) :=
  let _ : UltranormalSpace (ℕ → Bool) := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  let _ : MetrizableSpace (ℕ → Bool) :=
    @EMetricSpace.metrizableSpace (ℕ → Bool) (PiNat.invFirstDiffMetricSpace Bool).toEMetricSpace
  exists_pairwiseDisjoint_isClopen_cover_of_metric (PiNat.invFirstDiffMetricSpace Bool) rfl hε

/-- Negative sharpness witness: on paracompact metrizable `ℝ` (which is not ultranormal), the
open cover `![Set.Iio (1 : ℝ), Set.Ioi (0 : ℝ)]` admits no pairwise-disjoint refinement by
nonempty clopen subsets. -/
theorem not_exists_pairwiseDisjoint_isClopen_refinement_real :
    ¬ ∃ (J : Type) (O : J → Set ℝ),
      (∀ j, IsClopen (O j)) ∧
      (∀ j, (O j).Nonempty) ∧
      (⋃ j, O j) = Set.univ ∧
      (∀ j, ∃ i : Fin 2, O j ⊆ ![Set.Iio (1 : ℝ), Set.Ioi (0 : ℝ)] i) := by
  rintro ⟨J, O, hOc, hOne, hOcov, hOsub⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hOcov ▸ mem_univ (0 : ℝ))
  rcases isClopen_iff.mp (hOc j) with hem | huniv
  · exact (hOne j).ne_empty hem
  · obtain ⟨i, hi⟩ := hOsub j
    rw [huniv] at hi
    fin_cases i
    · have : (1 : ℝ) ∈ Set.Iio (1 : ℝ) := hi (mem_univ 1)
      linarith [mem_Iio.mp this]
    · have : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := hi (mem_univ 0)
      linarith [mem_Ioi.mp this]

end Witnesses

end UltranormalSpace
