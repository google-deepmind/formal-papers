module

public import PaperLib.Analysis.Infratype.Basic
public import PaperLib.Probability.Independence.HoffmannJorgensenMoments
public import Mathlib.Probability.ProductMeasure

import PaperLib.Analysis.BanachLocalTheory.Khintchine
import PaperLib.Probability.Independence.KolmogorovStrongLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Type-`p` Moment Bounds and Beck's Strong Law of Large Numbers in Banach Spaces

Separable-subspace reduction, Giné--Zinn Rademacher type-`p` moment and maximal inequalities,
Woyczyński's type-`p` one-series theorem and strong law of large numbers, and Beck's strong law
of large numbers and geometric characterization of `B`-convexity for mutually independent random
vectors in arbitrary (not necessarily separable) real Banach spaces under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.memLp_maxPartialNorm_of_memLp`: $\mathcal{L}^p$ integrability of
  `maxPartialNorm Z` in arbitrary Borel normed spaces via closed separable-subspace reduction.
* `PaperLib.ProbabilityTheory.integral_norm_sum_rpow_le_of_symm_hasType`,
  `PaperLib.ProbabilityTheory.integral_norm_sum_rpow_le_of_hasType`,
  `PaperLib.ProbabilityTheory.integral_rpow_maxPartialNorm_le_of_hasType`: symmetric and centered
  Giné--Zinn / Woyczyński Rademacher type-$p$ moment and maximal inequalities ($1 \le p \le 2$).
* `PaperLib.ProbabilityTheory.ae_exists_tendsto_sum_range_of_hasType`,
  `PaperLib.ProbabilityTheory.strong_law_ae_of_hasType`,
  `PaperLib.ProbabilityTheory.strong_law_ae_sub_mean_of_hasType`,
  `PaperLib.ProbabilityTheory.strong_law_ae_of_hasType_of_bdd_moment`: Woyczyński's type-$p$
  one-series almost-sure convergence theorem and strong law of large numbers in real Banach spaces.
* `PaperLib.ProbabilityTheory.strong_law_ae_of_isBConvex_of_bdd_second_moment`,
  `PaperLib.ProbabilityTheory.strong_law_ae_sub_mean_of_isBConvex_of_bdd_variance`,
  `PaperLib.ProbabilityTheory.strong_law_ae_of_isBConvex_of_uniform_bdd`,
  `PaperLib.ProbabilityTheory.strong_law_ae_sub_mean_of_isBConvex_of_uniform_bdd`: Beck's strong
  law of large numbers in $B$-convex real Banach spaces under uniformly bounded second moments,
  variances, or almost-sure norm bounds.
* `PaperLib.ProbabilityTheory.exists_indep_bounded_mean_zero_not_tendsto_zero_of_not_isBConvex`,
  `PaperLib.ProbabilityTheory.isBConvex_iff_strong_law_uniform_bdd`: Beck's converse
  block-Rademacher construction and complete equivalence between $B$-convexity and the strong law
  of large numbers for uniformly bounded centered independent random vectors on the Rademacher
  product space.
* `PaperLib.ProbabilityTheory.exists_indep_bounded_mean_zero_not_tendsto_zero_lp_one`,
  `PaperLib.ProbabilityTheory.exists_indep_unit_norm_mean_zero_tendsto_zero_lp_two`: concrete
  sharpness counterexample on $\ell_1(\mathbb{N}, \mathbb{R})$ with unit sample-average norms and
  infinite-dimensional positive witness on $\ell_2(\mathbb{N}, \mathbb{R})$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open PaperLib Infratype

/-! ### 1. Separable-Subspace Reduction for Countable Families -/

section SeparableSubspace

private lemma isSeparable_closure {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : TopologicalSpace.IsSeparable s) : TopologicalSpace.IsSeparable (closure s) := by
  rcases hs with ⟨d, hd_cnt, hs_sub⟩
  exact ⟨d, hd_cnt, closure_minimal hs_sub isClosed_closure⟩

private lemma borelSpace_submodule {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (S : Submodule ℝ E) : BorelSpace S :=
  ⟨by rw [borel_comap, ← BorelSpace.measurable_eq (α := E)]; rfl⟩

private def closedSeparableSpan {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) : Submodule ℝ E :=
  (Submodule.span ℝ (⋃ i : ι, (hX i).isSeparable_ae_range.choose)).topologicalClosure

private lemma isClosed_closedSeparableSpan {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) :
    IsClosed (closedSeparableSpan hX : Set E) :=
  Submodule.isClosed_topologicalClosure _

private lemma secondCountableTopology_closedSeparableSpan {ι Ω E : Type*} [Countable ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → Ω → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ) :
    SecondCountableTopology (closedSeparableSpan hX) := by
  have hU : TopologicalSpace.IsSeparable (⋃ i : ι, (hX i).isSeparable_ae_range.choose) :=
    TopologicalSpace.IsSeparable.iUnion fun i ↦ (hX i).isSeparable_ae_range.choose_spec.1
  have hcl : TopologicalSpace.IsSeparable (closedSeparableSpan hX : Set E) := by
    rw [closedSeparableSpan, Submodule.topologicalClosure_coe]
    exact isSeparable_closure hU.span
  have : TopologicalSpace.SeparableSpace (closedSeparableSpan hX) := hcl.separableSpace
  exact UniformSpace.secondCountable_of_separable _

private def projClosedSeparableSpan {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (i : ι) (ω : Ω) : closedSeparableSpan hX := by
  classical
  exact if h : (hX i).mk (X i) ω ∈ closedSeparableSpan hX then ⟨(hX i).mk (X i) ω, h⟩ else 0

private lemma coe_projClosedSeparableSpan_eq_indicator {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (i : ι) :
    (fun ω ↦ (projClosedSeparableSpan hX i ω : E)) =
      ((hX i).mk (X i) ⁻¹' (closedSeparableSpan hX : Set E)).indicator ((hX i).mk (X i)) := by
  classical
  ext ω
  by_cases h : (hX i).mk (X i) ω ∈ closedSeparableSpan hX <;>
    simp [projClosedSeparableSpan, h]

private lemma measurable_projClosedSeparableSpan {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : ι → Ω → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ) (i : ι) :
    Measurable (projClosedSeparableSpan hX i) := by
  have hgm : Measurable ((hX i).mk (X i)) := (hX i).stronglyMeasurable_mk.measurable
  have hY : MeasurableSet (closedSeparableSpan hX : Set E) :=
    (isClosed_closedSeparableSpan hX).measurableSet
  have hind : Measurable (fun ω ↦ (projClosedSeparableSpan hX i ω : E)) := by
    rw [coe_projClosedSeparableSpan_eq_indicator]
    exact hgm.indicator (hY.preimage hgm)
  exact hind.subtype_mk

private lemma coe_projClosedSeparableSpan_ae_eq {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (i : ι) :
    (fun ω ↦ (projClosedSeparableSpan hX i ω : E)) =ᵐ[μ] X i := by
  have hmem_X : ∀ᵐ ω ∂μ, X i ω ∈ (closedSeparableSpan hX : Set E) := by
    filter_upwards [(hX i).isSeparable_ae_range.choose_spec.2] with ω hω
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_iUnion.mpr ⟨i, hω⟩))
  filter_upwards [hmem_X, (hX i).ae_eq_mk.symm] with ω hω h_eq
  have hmem_mk : ω ∈ (hX i).mk (X i) ⁻¹' (closedSeparableSpan hX : Set E) := by
    change (hX i).mk (X i) ω ∈ (closedSeparableSpan hX : Set E); rwa [h_eq]
  rw [funext_iff.mp (coe_projClosedSeparableSpan_eq_indicator hX i) ω,
    indicator_of_mem hmem_mk, h_eq]

private lemma iIndepFun_projClosedSeparableSpan {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {X : ι → Ω → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hind : iIndepFun X μ) : iIndepFun (projClosedSeparableSpan hX) μ := by
  have hcoe : iIndepFun (fun i ω ↦ (projClosedSeparableSpan hX i ω : E)) μ :=
    hind.congr fun i ↦ (coe_projClosedSeparableSpan_ae_eq hX i).symm
  simpa only [iIndepFun, Kernel.iIndepFun, Subtype.instMeasurableSpace,
    MeasurableSpace.comap_comp, Function.comp_def] using hcoe

private lemma map_projClosedSeparableSpan_eq_neg {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : ι → Ω → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ) (i : ι)
    (hsymm : μ.map (X i) = μ.map (-X i)) :
    μ.map (projClosedSeparableSpan hX i) = μ.map (-projClosedSeparableSpan hX i) := by
  let Y := closedSeparableSpan hX
  have hemb : MeasurableEmbedding (Subtype.val : Y → E) :=
    MeasurableEmbedding.subtypeVal (isClosed_closedSeparableSpan hX).measurableSet
  have hm : Measurable (projClosedSeparableSpan hX i) := measurable_projClosedSeparableSpan hX i
  have hm_neg : Measurable (-projClosedSeparableSpan hX i) := by
    have : BorelSpace Y := borelSpace_submodule Y
    exact continuous_neg.measurable.comp hm
  apply hemb.map_injective
  rw [Measure.map_map hemb.measurable hm, Measure.map_map hemb.measurable hm_neg]
  have h1 : μ.map (Subtype.val ∘ projClosedSeparableSpan hX i) = μ.map (X i) :=
    Measure.map_congr (coe_projClosedSeparableSpan_ae_eq hX i)
  have h2 : μ.map (Subtype.val ∘ (-projClosedSeparableSpan hX i)) = μ.map (-X i) := by
    refine Measure.map_congr ?_
    filter_upwards [coe_projClosedSeparableSpan_ae_eq hX i] with ω hω
    simpa using congrArg Neg.neg hω
  rw [h1, h2, hsymm]

private lemma memLp_projClosedSeparableSpan {ι Ω E : Type*} [Countable ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {p : ℝ≥0∞} {X : ι → Ω → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (i : ι) (hLp : MemLp (X i) p μ) :
    MemLp (projClosedSeparableSpan hX i) p μ := by
  let Y := closedSeparableSpan hX
  have : SecondCountableTopology Y := secondCountableTopology_closedSeparableSpan hX
  have : BorelSpace Y := borelSpace_submodule Y
  refine hLp.of_le_eNorm (measurable_projClosedSeparableSpan hX i).aestronglyMeasurable ?_
  filter_upwards [coe_projClosedSeparableSpan_ae_eq hX i] with ω hω
  exact (congrArg eNorm hω).le

private lemma integral_projClosedSeparableSpan_eq_zero {ι Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (i : ι) (hmean : ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, projClosedSeparableSpan hX i ω ∂μ = 0 := by
  let Y := closedSeparableSpan hX
  have : CompleteSpace Y := (isClosed_closedSeparableSpan hX).completeSpace_coe
  apply Subtype.ext
  change Y.subtypeₗᵢ (∫ ω, projClosedSeparableSpan hX i ω ∂μ) = 0
  rw [← Y.subtypeₗᵢ.integral_comp_comm]
  exact (integral_congr_ae (coe_projClosedSeparableSpan_ae_eq hX i)).trans hmean

private lemma norm_rpow_projClosedSeparableSpan_ae_eq {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (i : ι) (q : ℝ) :
    (fun ω ↦ ‖projClosedSeparableSpan hX i ω‖ ^ q) =ᵐ[μ] fun ω ↦ ‖X i ω‖ ^ q := by
  filter_upwards [coe_projClosedSeparableSpan_ae_eq hX i] with ω hω
  exact congrArg (fun t : ℝ ↦ t ^ q) (congrArg norm hω)

private lemma norm_sum_rpow_projClosedSeparableSpan_ae_eq {m : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Fin m → Ω → E} (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (q : ℝ) :
    (fun ω ↦ ‖∑ i : Fin m, projClosedSeparableSpan hZ i ω‖ ^ q) =ᵐ[μ]
      fun ω ↦ ‖∑ i : Fin m, Z i ω‖ ^ q := by
  filter_upwards [eventually_all.mpr fun i ↦ coe_projClosedSeparableSpan_ae_eq hZ i] with ω hω
  congr 1
  rw [← LinearIsometry.norm_map (closedSeparableSpan hZ).subtypeₗᵢ, map_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ hω i

private lemma maxPartialNorm_projClosedSeparableSpan_ae_eq {m : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Fin m → Ω → E} (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) :
    maxPartialNorm (projClosedSeparableSpan hZ) =ᵐ[μ] maxPartialNorm Z := by
  filter_upwards [eventually_all.mpr fun i ↦ coe_projClosedSeparableSpan_ae_eq hZ i] with ω hω
  simp only [maxPartialNorm_def]
  congr 1; ext k
  rw [← LinearIsometry.norm_map (closedSeparableSpan hZ).subtypeₗᵢ, map_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ hω i

/-- In any Borel real normed space (without assuming second countability), if each coordinate
of a finite family $Z : \mathrm{Fin}\,m \to \Omega \to E$ belongs to $\mathcal{L}^p(\mu)$, then
`maxPartialNorm Z` belongs to $\mathcal{L}^p(\mu)$. -/
theorem memLp_maxPartialNorm_of_memLp {m : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {Z : Fin m → Ω → E} (hLp : ∀ i, MemLp (Z i) p μ) :
    MemLp (maxPartialNorm Z) p μ := by
  let hZ : ∀ i, AEStronglyMeasurable (Z i) μ := fun i ↦ (hLp i).aestronglyMeasurable
  let Y := closedSeparableSpan hZ
  have : SecondCountableTopology Y := secondCountableTopology_closedSeparableSpan hZ
  have : BorelSpace Y := borelSpace_submodule Y
  exact (memLp_maxPartialNorm (fun i ↦ (measurable_projClosedSeparableSpan hZ i).aemeasurable)
    fun i ↦ memLp_projClosedSeparableSpan hZ i (hLp i)).ae_eq
    (maxPartialNorm_projClosedSeparableSpan_ae_eq hZ)

end SeparableSubspace

/-! ### 2. Type-`p` Rademacher Symmetrization Moment and Maximal Inequalities -/

section TypePMoments

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rademacher_expect_norm_sum_rpow_le {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    (u : Fin m → E) :
    (𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • u i‖ ^ p.toReal) ≤
      (C : ℝ) ^ p.toReal * ∑ i : Fin m, ‖u i‖ ^ p.toReal := by
  set q : ℝ := p.toReal
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hq1 : 1 ≤ q := by simpa using ENNReal.toReal_mono hp_ne_top hp1
  have hq2 : q ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hmom_le : TauCeti.rademacherMomentKhintchine q u ≤ (C : ℝ) * ‖WithLp.toLp p u‖ :=
    (TauCeti.rademacherMoment_mono hq_pos hq2 u).trans
      ((TauCeti.rademacherMoment_two_eq_rademacherSecondMoment u).trans_le
        ((TauCeti.hasType_iff.1 hT) m u))
  have hpiLp_pow : ‖WithLp.toLp p u‖ ^ q = ∑ i : Fin m, ‖u i‖ ^ q := by
    rw [PiLp.norm_eq_sum hq_pos,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  calc (𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • u i‖ ^ q)
      = TauCeti.rademacherMomentKhintchine q u ^ q :=
        (TauCeti.rademacherMoment_rpow_khintchine hq_pos.ne' u).symm
    _ ≤ ((C : ℝ) * ‖WithLp.toLp p u‖) ^ q :=
        Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg_khintchine q u) hmom_le hq_pos.le
    _ = (C : ℝ) ^ q * ∑ i : Fin m, ‖u i‖ ^ q := by
        rw [Real.mul_rpow C.coe_nonneg (PiLp.norm_nonneg' _), hpiLp_pow]

private lemma measurePreserving_units_smul_of_symm {Y : Type*} [SeminormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} (hsymm : ν.map Neg.neg = ν) (u : ℤˣ) :
    MeasurePreserving (fun y : Y ↦ u • y) ν ν := by
  have hu : u = 1 ∨ u = -1 := by simpa [TauCeti.univ_units_int] using (Finset.mem_univ u)
  rcases hu with rfl | rfl
  · simp only [one_smul]; exact MeasurePreserving.id ν
  · have hneg : (fun y : Y ↦ (-1 : ℤˣ) • y) = Neg.neg := by ext y; simp [Units.smul_def]
    rw [hneg]; exact ⟨continuous_neg.measurable, hsymm⟩

private lemma exponent_bounds_of_Icc {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    p ≠ 0 ∧ p ≠ ∞ ∧ 1 ≤ p.toReal ∧ 0 < p.toReal ∧ ENNReal.ofReal p.toReal = p := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_ne_top hp1
  exact ⟨hp_ne_zero, hp_ne_top, hq1, lt_of_lt_of_le zero_lt_one hq1,
    ENNReal.ofReal_toReal hp_ne_top⟩

private lemma integral_norm_sum_rpow_le_of_symm_secondCountable {m : ℕ} {Ω Y : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {p : ℝ≥0∞} {C : ℝ≥0}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType Y p C)
    {Z : Fin m → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hLp : ∀ i, MemLp (Z i) p μ) (hsymm : ∀ i, μ.map (Z i) = μ.map (-Z i)) :
    ∫ ω, ‖∑ i : Fin m, Z i ω‖ ^ p.toReal ∂μ ≤
      (C : ℝ) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ := by
  set q : ℝ := p.toReal
  obtain ⟨hp_ne_zero, hp_ne_top, _, hq_pos, _⟩ := exponent_bounds_of_Icc hp1 hp2
  let ν : Fin m → Measure Y := fun i ↦ μ.map (Z i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hZ i).aemeasurable).mpr inferInstance
  have hν_symm : ∀ i, (ν i).map Neg.neg = ν i := fun i ↦ by
    dsimp only [ν]; rw [Measure.map_map continuous_neg.measurable (hZ i)]; exact (hsymm i).symm
  have hmp_Z : MeasurePreserving (fun ω (i : Fin m) ↦ Z i ω) μ (Measure.pi ν) :=
    ⟨Measurable.of_eval hZ, (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable).mp hind⟩
  let Φ : (Fin m → Y) → ℝ := fun x ↦ ‖∑ i : Fin m, x i‖ ^ q
  have hΦ_cont : Continuous Φ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).rpow_const
      fun _ ↦ Or.inr hq_pos.le
  have hcont_norm_q : Continuous (fun y : Y ↦ ‖y‖ ^ q) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le
  have hM_Lp : MemLp (maxPartialNorm Z) p μ :=
    memLp_maxPartialNorm (fun i ↦ (hZ i).aemeasurable) hLp
  have hnorm_meas : AEMeasurable (fun ω ↦ ‖∑ i : Fin m, Z i ω‖) μ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable
      |>.comp_aemeasurable hmp_Z.measurable.aemeasurable
  have hS_Lp : MemLp (fun ω ↦ ‖∑ i : Fin m, Z i ω‖) p μ :=
    hM_Lp.mono' hnorm_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_le_maxPartialNorm Z ω)
  have hΦ_comp_int : Integrable (fun ω ↦ Φ (fun i ↦ Z i ω)) μ :=
    (hS_Lp.integrable_norm_rpow hp_ne_zero hp_ne_top).congr
      (Eventually.of_forall fun _ ↦ by simp only [Φ, q, Real.norm_of_nonneg (norm_nonneg _)])
  have hΦ_pi_int : Integrable Φ (Measure.pi ν) := by
    rw [← hmp_Z.map_eq]
    exact (integrable_map_measure hΦ_cont.measurable.aestronglyMeasurable
      hmp_Z.measurable.aemeasurable).mpr hΦ_comp_int
  have h_eq_pi : ∫ ω, ‖∑ i : Fin m, Z i ω‖ ^ q ∂μ = ∫ x, Φ x ∂(Measure.pi ν) := by
    rw [← hmp_Z.map_eq, integral_map hmp_Z.measurable.aemeasurable
      hΦ_cont.measurable.aestronglyMeasurable]
  have hmp_ε : ∀ ε : Fin m → ℤˣ,
      MeasurePreserving (fun (x : Fin m → Y) (i : Fin m) ↦ ε i • x i)
        (Measure.pi ν) (Measure.pi ν) :=
    fun ε ↦ measurePreserving_pi ν ν fun i ↦ measurePreserving_units_smul_of_symm (hν_symm i) (ε i)
  have h_eps_eq : ∀ ε : Fin m → ℤˣ,
      ∫ x, Φ x ∂(Measure.pi ν) = ∫ x, ‖∑ i : Fin m, ε i • x i‖ ^ q ∂(Measure.pi ν) := fun ε ↦ by
    conv_lhs => rw [← (hmp_ε ε).map_eq]
    exact integral_map (hmp_ε ε).measurable.aemeasurable hΦ_cont.measurable.aestronglyMeasurable
  have h_eps_int : ∀ ε : Fin m → ℤˣ,
      Integrable (fun x : Fin m → Y ↦ ‖∑ i : Fin m, ε i • x i‖ ^ q) (Measure.pi ν) := fun ε ↦
    (integrable_map_measure hΦ_cont.measurable.aestronglyMeasurable
      (hmp_ε ε).measurable.aemeasurable).mp ((hmp_ε ε).map_eq.symm ▸ hΦ_pi_int)
  have h_coord_int : ∀ i : Fin m,
      Integrable (fun x : Fin m → Y ↦ ‖x i‖ ^ q) (Measure.pi ν) := fun i ↦ by
    have hmp_i := measurePreserving_eval ν i
    have hνi_int : Integrable (fun y : Y ↦ ‖y‖ ^ q) (ν i) :=
      (integrable_map_measure hcont_norm_q.measurable.aestronglyMeasurable
        (hZ i).aemeasurable).mpr ((hLp i).integrable_norm_rpow hp_ne_zero hp_ne_top)
    exact (integrable_map_measure hcont_norm_q.measurable.aestronglyMeasurable
      hmp_i.measurable.aemeasurable).mp (hmp_i.map_eq.symm ▸ hνi_int)
  have h_avg : ∫ x, Φ x ∂(Measure.pi ν) =
      ∫ x, (𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • x i‖ ^ q) ∂(Measure.pi ν) := by
    calc ∫ x, Φ x ∂(Measure.pi ν)
        = 𝔼 ε : Fin m → ℤˣ, ∫ x, ‖∑ i : Fin m, ε i • x i‖ ^ q ∂(Measure.pi ν) :=
            (Finset.expect_const Finset.univ_nonempty _).symm.trans
              (Finset.expect_congr rfl fun ε _ ↦ h_eps_eq ε)
      _ = ∫ x, (𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • x i‖ ^ q) ∂(Measure.pi ν) := by
            simp only [Finset.expect_eq_sum_div_card, integral_div,
              integral_sum_finset Finset.univ fun ε _ ↦ h_eps_int ε]
  have h_coord_eq : ∀ i : Fin m,
      ∫ x : Fin m → Y, ‖x i‖ ^ q ∂(Measure.pi ν) = ∫ ω, ‖Z i ω‖ ^ q ∂μ := fun i ↦ by
    calc ∫ x : Fin m → Y, ‖x i‖ ^ q ∂(Measure.pi ν)
        = ∫ y : Y, ‖y‖ ^ q ∂((Measure.pi ν).map fun x : Fin m → Y ↦ x i) :=
            (integral_map (f := fun y : Y ↦ ‖y‖ ^ q) (φ := fun x : Fin m → Y ↦ x i)
              (measurable_pi_apply i).aemeasurable
              hcont_norm_q.measurable.aestronglyMeasurable).symm
      _ = ∫ y : Y, ‖y‖ ^ q ∂(ν i) := by rw [(measurePreserving_eval ν i).map_eq]
      _ = ∫ ω, ‖Z i ω‖ ^ q ∂μ :=
            integral_map (hZ i).aemeasurable hcont_norm_q.measurable.aestronglyMeasurable
  calc ∫ ω, ‖∑ i : Fin m, Z i ω‖ ^ q ∂μ
      = ∫ x, (𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • x i‖ ^ q) ∂(Measure.pi ν) :=
          h_eq_pi.trans h_avg
    _ ≤ ∫ x, ((C : ℝ) ^ q * ∑ i : Fin m, ‖x i‖ ^ q) ∂(Measure.pi ν) :=
          integral_mono (by simp only [Finset.expect_eq_sum_div_card]; exact
            (integrable_sum_finset Finset.univ fun ε _ ↦ h_eps_int ε).div_const _)
            ((integrable_sum_finset Finset.univ fun i _ ↦ h_coord_int i).const_mul _)
            fun x ↦ rademacher_expect_norm_sum_rpow_le hp1 hp2 hT x
    _ = (C : ℝ) ^ q * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ q ∂μ := by
          rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦ h_coord_int i]
          simp_rw [h_coord_eq]

/-- **Symmetric Type-$p$ Moment Inequality**: in any Borel real normed space $E$ of Rademacher type
$p \in [1, 2]$ with constant $C$ (without assuming second countability or completeness), mutually
independent symmetric random vectors $Z_0, \dots, Z_{m - 1} \in \mathcal{L}^p(\mu; E)$ satisfy
$\int \|\sum_{i < m} Z_i\|^p\,\mathrm{d}\mu \le C^p \sum_{i < m} \int \|Z_i\|^p\,\mathrm{d}\mu$. -/
theorem integral_norm_sum_rpow_le_of_symm_hasType {m : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {Z : Fin m → Ω → E} (hind : iIndepFun Z μ) (hLp : ∀ i, MemLp (Z i) p μ)
    (hsymm : ∀ i, μ.map (Z i) = μ.map (-Z i)) :
    ∫ ω, ‖∑ i : Fin m, Z i ω‖ ^ p.toReal ∂μ ≤
      (C : ℝ) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ := by
  let hZ : ∀ i, AEStronglyMeasurable (Z i) μ := fun i ↦ (hLp i).aestronglyMeasurable
  let Y := closedSeparableSpan hZ
  have : SecondCountableTopology Y := secondCountableTopology_closedSeparableSpan hZ
  have : BorelSpace Y := borelSpace_submodule Y
  have hbound := integral_norm_sum_rpow_le_of_symm_secondCountable hp1 hp2
    (hT.of_linearIsometry Y.subtypeₗᵢ) (fun i ↦ measurable_projClosedSeparableSpan hZ i)
    (iIndepFun_projClosedSeparableSpan hZ hind)
    (fun i ↦ memLp_projClosedSeparableSpan hZ i (hLp i))
    fun i ↦ map_projClosedSeparableSpan_eq_neg hZ i (hsymm i)
  have hlhs := integral_congr_ae (norm_sum_rpow_projClosedSeparableSpan_ae_eq hZ p.toReal)
  have hrhs : ∀ i : Fin m, ∫ ω, ‖projClosedSeparableSpan hZ i ω‖ ^ p.toReal ∂μ =
      ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ :=
    fun i ↦ integral_congr_ae (norm_rpow_projClosedSeparableSpan_ae_eq hZ i p.toReal)
  simpa only [hlhs, hrhs] using hbound

private lemma measurePreserving_prod_pi_to_pi_prod {m : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Fin m → Measure Y) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun (z : (Fin m → Y) × (Fin m → Y)) (i : Fin m) ↦ (z.1 i, z.2 i))
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi fun i ↦ (ν i).prod (ν i)) := by
  let mp1 := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ Measure.pi ν)).symm
  let mp2 := (TauCeti.measurePreserving_piCurry (X := fun (_ : Fin 2) (_ : Fin m) ↦ Y)
    (fun (_ : Fin 2) (i : Fin m) ↦ ν i)).symm
  let eSwap : (_ : Fin 2) × Fin m ≃ (_ : Fin m) × Fin 2 :=
    ⟨fun p ↦ ⟨p.2, p.1⟩, fun q ↦ ⟨q.2, q.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let mp3 := measurePreserving_piCongrLeft (α := fun _ : (_ : Fin m) × Fin 2 ↦ Y)
    (μ := fun q : (_ : Fin m) × Fin 2 ↦ ν q.1) eSwap
  let mp4 := TauCeti.measurePreserving_piCurry (X := fun (_ : Fin m) (_ : Fin 2) ↦ Y)
    (fun (i : Fin m) (_ : Fin 2) ↦ ν i)
  let mp5 := measurePreserving_pi (fun i : Fin m ↦ Measure.pi fun _ : Fin 2 ↦ ν i)
    (fun i : Fin m ↦ (ν i).prod (ν i))
    fun i ↦ measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν i)
  have hcomp := mp5.comp (mp4.comp (mp3.comp (mp2.comp mp1)))
  have hfun : (⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Y) ∘ ·) ∘
      ⇑(MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin 2) ↦ Y) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin m) × Fin 2 ↦ Y) eSwap) ∘
      ⇑(MeasurableEquiv.piCurry fun (_ : Fin 2) (_ : Fin m) ↦ Y).symm ∘
      ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Fin m → Y).symm =
      fun (z : (Fin m → Y) × (Fin m → Y)) (i : Fin m) ↦ (z.1 i, z.2 i) := by
    ext z i <;> rfl
  simpa only [Function.comp_assoc] using hfun ▸ hcomp

private lemma iIndepFun_prod_pair {m : ℕ} {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Y] {Z : Fin m → Ω → Y}
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    iIndepFun (fun i (z : Ω × Ω) ↦ (Z i z.1, Z i z.2)) (μ.prod μ) := by
  let ν : Fin m → Measure Y := fun i ↦ μ.map (Z i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hZ i).aemeasurable).mpr inferInstance
  have hmp_Z : MeasurePreserving (fun ω (i : Fin m) ↦ Z i ω) μ (Measure.pi ν) :=
    ⟨Measurable.of_eval hZ, (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable).mp hind⟩
  have hmp_pair := (measurePreserving_prod_pi_to_pi_prod ν).comp (hmp_Z.prod hmp_Z)
  have hm_pair : ∀ i : Fin m, Measurable (fun z : Ω × Ω ↦ (Z i z.1, Z i z.2)) :=
    fun i ↦ ((hZ i).comp measurable_fst).prodMk ((hZ i).comp measurable_snd)
  have hmap_i : ∀ i : Fin m, (μ.prod μ).map (fun z : Ω × Ω ↦ (Z i z.1, Z i z.2)) =
      (ν i).prod (ν i) := fun i ↦
    ((MeasurePreserving.mk (hZ i) rfl).prod (MeasurePreserving.mk (hZ i) rfl)).map_eq
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hm_pair i).aemeasurable]
  simp only [hmap_i]; exact hmp_pair.map_eq

private lemma rpow_add_le_two_rpow_mul_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hconv := (convexOn_rpow hq).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hmid, Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have hmul := mul_le_mul_of_nonneg_left hconv h2q.le
  have hlhs : 2 ^ q * ((a + b) ^ q / 2 ^ q) = (a + b) ^ q := mul_div_cancel₀ _ h2q.ne'
  have hpow : (2 : ℝ) ^ q * (1 / 2 : ℝ) = 2 ^ (q - 1) := by
    rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos, ← sub_eq_add_neg]
  have hrhs : 2 ^ q * (1 / 2 * a ^ q + 1 / 2 * b ^ q) = 2 ^ (q - 1) * (a ^ q + b ^ q) := by
    calc 2 ^ q * (1 / 2 * a ^ q + 1 / 2 * b ^ q)
        = (2 ^ q * (1 / 2)) * (a ^ q + b ^ q) := by ring
      _ = 2 ^ (q - 1) * (a ^ q + b ^ q) := by rw [hpow]
  linarith

private lemma integral_rpow_le_prod_of_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {G : Ω × Ω → ℝ} {q : ℝ}
    (hq1 : 1 ≤ q) (hF_nn : ∀ ω, 0 ≤ F ω) (hG_nn : ∀ z, 0 ≤ G z)
    (hF_int : Integrable (fun ω ↦ (F ω) ^ q) μ)
    (hG_int1 : Integrable G (μ.prod μ))
    (hG_intq : Integrable (fun z ↦ (G z) ^ q) (μ.prod μ))
    (hle : ∀ ω, F ω ≤ ∫ ω', G (ω, ω') ∂μ) :
    ∫ ω, (F ω) ^ q ∂μ ≤ ∫ z, (G z) ^ q ∂(μ.prod μ) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hcont_rpow : ContinuousOn (fun t : ℝ ↦ t ^ q) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq_pos.le
  have hae_le : (fun ω ↦ (F ω) ^ q) ≤ᵐ[μ] fun ω ↦ ∫ ω', (G (ω, ω')) ^ q ∂μ := by
    filter_upwards [hG_int1.prod_right_ae, hG_intq.prod_right_ae] with ω h1 hq_slice
    exact (Real.rpow_le_rpow (hF_nn ω) (hle ω) hq_pos.le).trans
      ((convexOn_rpow hq1).map_integral_le hcont_rpow isClosed_Ici
        (Eventually.of_forall fun ω' ↦ mem_Ici.mpr (hG_nn (ω, ω'))) h1 hq_slice)
  exact (integral_mono_ae hF_int hG_intq.integral_prod_left hae_le).trans
    (integral_prod _ hG_intq).symm.le

private lemma symm_moments_secondCountable {m : ℕ} {Ω Y : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {p : ℝ≥0∞} {C : ℝ≥0}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType Y p C)
    {Z : Fin m → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (hLp : ∀ i, MemLp (Z i) p μ) (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) :
    (∫ ω, ‖∑ i : Fin m, Z i ω‖ ^ p.toReal ∂μ ≤
      (2 * (C : ℝ)) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ) ∧
    (∫ ω, (maxPartialNorm Z ω) ^ p.toReal ∂μ ≤
      2 * (2 * (C : ℝ)) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ) := by
  set q : ℝ := p.toReal
  obtain ⟨hp_ne_zero, hp_ne_top, hq1, hq_pos, hofReal_q⟩ := exponent_bounds_of_Icc hp1 hp2
  let P : Measure (Ω × Ω) := μ.prod μ
  let W : Fin m → Ω × Ω → Y := fun i z ↦ Z i z.1 - Z i z.2
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦
    continuous_sub.measurable.comp (((hZ i).comp measurable_fst).prodMk
      ((hZ i).comp measurable_snd))
  have hW_Lp : ∀ i, MemLp (W i) p P := fun i ↦
    ((hLp i).comp_measurePreserving measurePreserving_fst).sub
      ((hLp i).comp_measurePreserving measurePreserving_snd)
  have hW_ind : iIndepFun W P :=
    (iIndepFun_prod_pair hZ hind).comp (fun _ (u : Y × Y) ↦ u.1 - u.2)
      fun _ ↦ continuous_sub.measurable
  have hW_symm : ∀ i, P.map (W i) = P.map (-W i) := fun i ↦ by
    have hneg_eq : -W i = W i ∘ Prod.swap := by ext z; simp [W, neg_sub]
    rw [hneg_eq, ← Measure.map_map (hW_meas i) measurable_swap,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).map_eq]
  have hW_sum_bound : ∫ z, ‖∑ i : Fin m, W i z‖ ^ q ∂P ≤
      (2 * (C : ℝ)) ^ q * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ q ∂μ := by
    have hWi_bound : ∀ i : Fin m, ∫ z, ‖W i z‖ ^ q ∂P ≤ 2 ^ q * ∫ ω, ‖Z i ω‖ ^ q ∂μ := fun i ↦ by
      have hWi_int : Integrable (fun z : Ω × Ω ↦ ‖W i z‖ ^ q) P :=
        (hW_Lp i).integrable_norm_rpow hp_ne_zero hp_ne_top
      have hZ1_int : Integrable (fun z : Ω × Ω ↦ ‖Z i z.1‖ ^ q) P :=
        ((hLp i).comp_measurePreserving
          (measurePreserving_fst (μ := μ) (ν := μ))).integrable_norm_rpow hp_ne_zero hp_ne_top
      have hZ2_int : Integrable (fun z : Ω × Ω ↦ ‖Z i z.2‖ ^ q) P :=
        ((hLp i).comp_measurePreserving
          (measurePreserving_snd (μ := μ) (ν := μ))).integrable_norm_rpow hp_ne_zero hp_ne_top
      have hcont : Continuous (fun y : Y ↦ ‖y‖ ^ q) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le
      have hZ1_eq : ∫ z : Ω × Ω, ‖Z i z.1‖ ^ q ∂P = ∫ ω, ‖Z i ω‖ ^ q ∂μ := by
        rw [← (measurePreserving_fst (μ := μ) (ν := μ)).map_eq]
        exact (integral_map measurable_fst.aemeasurable
          (hcont.measurable.comp (hZ i)).aestronglyMeasurable).symm
      have hZ2_eq : ∫ z : Ω × Ω, ‖Z i z.2‖ ^ q ∂P = ∫ ω, ‖Z i ω‖ ^ q ∂μ := by
        rw [← (measurePreserving_snd (μ := μ) (ν := μ)).map_eq]
        exact (integral_map measurable_snd.aemeasurable
          (hcont.measurable.comp (hZ i)).aestronglyMeasurable).symm
      have h2pow : (2 : ℝ) ^ (q - 1) * 2 = 2 ^ q := by
        rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
      calc ∫ z, ‖W i z‖ ^ q ∂P
          ≤ ∫ z, (2 ^ (q - 1) * (‖Z i z.1‖ ^ q + ‖Z i z.2‖ ^ q)) ∂P :=
            integral_mono hWi_int ((hZ1_int.add hZ2_int).const_mul _) fun z ↦
              (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq_pos.le).trans
                (rpow_add_le_two_rpow_mul_add (norm_nonneg _) (norm_nonneg _) hq1)
        _ = 2 ^ (q - 1) * (∫ ω, ‖Z i ω‖ ^ q ∂μ + ∫ ω, ‖Z i ω‖ ^ q ∂μ) := by
            rw [integral_const_mul, integral_add hZ1_int hZ2_int, hZ1_eq, hZ2_eq]
        _ = (2 ^ (q - 1) * 2) * ∫ ω, ‖Z i ω‖ ^ q ∂μ := by ring
        _ = 2 ^ q * ∫ ω, ‖Z i ω‖ ^ q ∂μ := by rw [h2pow]
    calc ∫ z, ‖∑ i : Fin m, W i z‖ ^ q ∂P
        ≤ (C : ℝ) ^ q * ∑ i : Fin m, ∫ z, ‖W i z‖ ^ q ∂P :=
          integral_norm_sum_rpow_le_of_symm_secondCountable hp1 hp2 hT hW_meas hW_ind hW_Lp
            hW_symm
      _ ≤ (C : ℝ) ^ q * ∑ i : Fin m, (2 ^ q * ∫ ω, ‖Z i ω‖ ^ q ∂μ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hWi_bound i)
            (Real.rpow_nonneg C.coe_nonneg _)
      _ = (2 * (C : ℝ)) ^ q * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ q ∂μ := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((C : ℝ) ^ q) (2 ^ q),
            ← Real.mul_rpow zero_le_two C.coe_nonneg]
  have hMZ_Lp : MemLp (maxPartialNorm Z) p μ :=
    memLp_maxPartialNorm (fun i ↦ (hZ i).aemeasurable) hLp
  have hMW_Lp : MemLp (maxPartialNorm W) p P :=
    memLp_maxPartialNorm (fun i ↦ (hW_meas i).aemeasurable) hW_Lp
  have hSZ_Lp : MemLp (fun ω ↦ ‖∑ i : Fin m, Z i ω‖) p μ :=
    hMZ_Lp.mono' (continuous_norm.measurable.comp
      ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).measurable.comp
        (Measurable.of_eval hZ))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_le_maxPartialNorm Z ω)
  have hSW_Lp : MemLp (fun z ↦ ‖∑ i : Fin m, W i z‖) p P :=
    hMW_Lp.mono' (continuous_norm.measurable.comp
      ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).measurable.comp
        (Measurable.of_eval hW_meas))).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_le_maxPartialNorm W z)
  have h_partial_le : ∀ (ω : Ω) (s : Finset (Fin m)),
      ‖∑ i ∈ s, Z i ω‖ ≤ ∫ ω', ‖∑ i ∈ s, W i (ω, ω')‖ ∂μ := fun ω s ↦ by
    have hZ_int : ∀ i, Integrable (Z i) μ := fun i ↦ (hLp i).integrable hp1
    have hdiff_int : ∀ i, Integrable (fun ω' ↦ Z i ω - Z i ω') μ :=
      fun i ↦ (integrable_const (Z i ω)).sub (hZ_int i)
    have hsum_eq : ∑ i ∈ s, Z i ω = ∫ ω', (∑ i ∈ s, W i (ω, ω')) ∂μ := by
      simp only [W]; rw [integral_sum_finset s fun i _ ↦ hdiff_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_sub (integrable_const (Z i ω)) (hZ_int i), hmean i, sub_zero,
        integral_const, probReal_univ, one_smul]
    rw [hsum_eq]; exact norm_integral_le_integral_norm _
  have hMZ_le : ∀ ω : Ω, maxPartialNorm Z ω ≤ ∫ ω', maxPartialNorm W (ω, ω') ∂μ := fun ω ↦ by
    rw [maxPartialNorm_le_iff]; intro k hk
    have hWi_int : ∀ i, Integrable (fun ω' ↦ W i (ω, ω')) μ :=
      fun i ↦ show Integrable (fun ω' ↦ Z i ω - Z i ω') μ from
        (integrable_const (Z i ω)).sub ((hLp i).integrable hp1)
    have hM_slice_Lp : MemLp (fun ω' ↦ maxPartialNorm (fun i ω' ↦ W i (ω, ω')) ω') 1 μ :=
      memLp_maxPartialNorm (fun i ↦ ((hZ i).const_sub (Z i ω)).aemeasurable)
        fun i ↦ memLp_one_iff_integrable.mpr (hWi_int i)
    have hslice_int : Integrable (fun ω' ↦ maxPartialNorm W (ω, ω')) μ :=
      (memLp_one_iff_integrable.mp hM_slice_Lp).congr
        (Eventually.of_forall fun ω' ↦ by simp only [maxPartialNorm_def])
    exact (h_partial_le ω (Finset.univ.filter fun i : Fin m ↦ i.val < k)).trans
      (integral_mono (integrable_sum_finset _ fun i _ ↦ hWi_int i).norm hslice_int
        fun ω' ↦ norm_sum_lt_le_maxPartialNorm W (ω, ω') hk)
  have hSZ_intq : Integrable (fun ω ↦ ‖∑ i : Fin m, Z i ω‖ ^ q) μ :=
    (hSZ_Lp.integrable_norm_rpow hp_ne_zero hp_ne_top).congr
      (Eventually.of_forall fun _ ↦ by simp only [q, Real.norm_of_nonneg (norm_nonneg _)])
  have hSW_intq : Integrable (fun z ↦ ‖∑ i : Fin m, W i z‖ ^ q) P :=
    (hSW_Lp.integrable_norm_rpow hp_ne_zero hp_ne_top).congr
      (Eventually.of_forall fun _ ↦ by simp only [q, Real.norm_of_nonneg (norm_nonneg _)])
  have hMZ_intq : Integrable (fun ω ↦ (maxPartialNorm Z ω) ^ q) μ :=
    (hMZ_Lp.integrable_norm_rpow hp_ne_zero hp_ne_top).congr
      (Eventually.of_forall fun ω ↦ by
        simp only [q, Real.norm_of_nonneg (maxPartialNorm_nonneg Z ω)])
  have hMW_intq : Integrable (fun z ↦ (maxPartialNorm W z) ^ q) P :=
    (hMW_Lp.integrable_norm_rpow hp_ne_zero hp_ne_top).congr
      (Eventually.of_forall fun z ↦ by
        simp only [q, Real.norm_of_nonneg (maxPartialNorm_nonneg W z)])
  have hMW_Lp_q : ∀ i, MemLp (W i) (ENNReal.ofReal q) P := by rw [hofReal_q]; exact hW_Lp
  have hlevy := integral_rpow_maxPartialNorm_le_two_mul hq_pos
    (fun i ↦ (hW_meas i).aemeasurable) hW_ind hW_symm hMW_Lp_q
  refine ⟨(integral_rpow_le_prod_of_le_integral hq1 (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _) hSZ_intq (hSW_Lp.integrable hp1) hSW_intq
      fun ω ↦ h_partial_le ω Finset.univ).trans hW_sum_bound, ?_⟩
  calc ∫ ω, (maxPartialNorm Z ω) ^ q ∂μ
      ≤ ∫ z, (maxPartialNorm W z) ^ q ∂P :=
        integral_rpow_le_prod_of_le_integral hq1 (maxPartialNorm_nonneg Z)
          (maxPartialNorm_nonneg W) hMZ_intq (hMW_Lp.integrable hp1) hMW_intq hMZ_le
    _ ≤ 2 * ∫ z, ‖∑ i : Fin m, W i z‖ ^ q ∂P := hlevy
    _ ≤ 2 * (2 * (C : ℝ)) ^ q * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ q ∂μ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hW_sum_bound zero_le_two

private lemma moments_of_hasType_pair {m : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {Z : Fin m → Ω → E} (hind : iIndepFun Z μ) (hLp : ∀ i, MemLp (Z i) p μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) :
    (∫ ω, ‖∑ i : Fin m, Z i ω‖ ^ p.toReal ∂μ ≤
      (2 * (C : ℝ)) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ) ∧
    (∫ ω, (maxPartialNorm Z ω) ^ p.toReal ∂μ ≤
      2 * (2 * (C : ℝ)) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ) := by
  let hZ : ∀ i, AEStronglyMeasurable (Z i) μ := fun i ↦ (hLp i).aestronglyMeasurable
  let Y := closedSeparableSpan hZ
  have : CompleteSpace Y := (isClosed_closedSeparableSpan hZ).completeSpace_coe
  have : SecondCountableTopology Y := secondCountableTopology_closedSeparableSpan hZ
  have : BorelSpace Y := borelSpace_submodule Y
  have hpair := symm_moments_secondCountable hp1 hp2 (hT.of_linearIsometry Y.subtypeₗᵢ)
    (fun i ↦ measurable_projClosedSeparableSpan hZ i) (iIndepFun_projClosedSeparableSpan hZ hind)
    (fun i ↦ memLp_projClosedSeparableSpan hZ i (hLp i))
    fun i ↦ integral_projClosedSeparableSpan_eq_zero hZ i (hmean i)
  have hlhs1 := integral_congr_ae (norm_sum_rpow_projClosedSeparableSpan_ae_eq hZ p.toReal)
  have hlhs2 : ∫ ω, (maxPartialNorm (projClosedSeparableSpan hZ) ω) ^ p.toReal ∂μ =
      ∫ ω, (maxPartialNorm Z ω) ^ p.toReal ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [maxPartialNorm_projClosedSeparableSpan_ae_eq hZ] with ω hω
    exact congrArg (fun t : ℝ ↦ t ^ p.toReal) hω
  have hrhs : ∀ i : Fin m, ∫ ω, ‖projClosedSeparableSpan hZ i ω‖ ^ p.toReal ∂μ =
      ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ :=
    fun i ↦ integral_congr_ae (norm_rpow_projClosedSeparableSpan_ae_eq hZ i p.toReal)
  simpa only [hlhs1, hlhs2, hrhs] using hpair

/-- **Giné--Zinn / Woyczyński Type-$p$ Moment Inequality**: in any real Banach space $E$ of
Rademacher type $p \in [1, 2]$ with constant $C$ (without assuming separability), mutually
independent centered random vectors $Z_0, \dots, Z_{m - 1} \in \mathcal{L}^p(\mu; E)$ satisfy
$\int \|\sum_{i < m} Z_i\|^p\,\mathrm{d}\mu \le
(2 C)^p \sum_{i < m} \int \|Z_i\|^p\,\mathrm{d}\mu$. -/
theorem integral_norm_sum_rpow_le_of_hasType {m : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {Z : Fin m → Ω → E} (hind : iIndepFun Z μ) (hLp : ∀ i, MemLp (Z i) p μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) :
    ∫ ω, ‖∑ i : Fin m, Z i ω‖ ^ p.toReal ∂μ ≤
      (2 * (C : ℝ)) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ :=
  (moments_of_hasType_pair hp1 hp2 hT hind hLp hmean).1

/-- **Type-$p$ Maximal Moment Inequality**: in any real Banach space $E$ of Rademacher type
$p \in [1, 2]$ with constant $C$ (without assuming separability), mutually independent centered
random vectors $Z_0, \dots, Z_{m - 1} \in \mathcal{L}^p(\mu; E)$ satisfy
$\int (\max_{k \le m} \|\sum_{i < k} Z_i\|)^p\,\mathrm{d}\mu \le
2 (2 C)^p \sum_{i < m} \int \|Z_i\|^p\,\mathrm{d}\mu$. -/
theorem integral_rpow_maxPartialNorm_le_of_hasType {m : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {Z : Fin m → Ω → E} (hind : iIndepFun Z μ) (hLp : ∀ i, MemLp (Z i) p μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0) :
    ∫ ω, (maxPartialNorm Z ω) ^ p.toReal ∂μ ≤
      2 * (2 * (C : ℝ)) ^ p.toReal * ∑ i : Fin m, ∫ ω, ‖Z i ω‖ ^ p.toReal ∂μ :=
  (moments_of_hasType_pair hp1 hp2 hT hind hLp hmean).2

end TypePMoments

/-! ### 3. Woyczyński's Type-`p` One-Series Theorem and Strong Law of Large Numbers -/

section TypePStrongLaw

private lemma sum_fin_lt_eq_sum_range {α : Type*} [AddCommMonoid α] {L k : ℕ} (hk : k ≤ L)
    (f : ℕ → α) :
    (∑ i : Fin L with i.val < k, f i.val) = ∑ j ∈ Finset.range k, f j := by
  refine Finset.sum_bij (fun (i : Fin L) _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Woyczyński's Type-$p$ One-Series Theorem**: in any real Banach space $E$ of Rademacher type
$p \in [1, 2]$ (without assuming separability), if $(X_k)_{k \in \mathbb{N}}$ are mutually
independent centered random vectors in $\mathcal{L}^p(\mu; E)$ satisfying
$\sum_{k = 0}^\infty \int_\Omega \|X_k\|^p\,\mathrm{d}\mu < \infty$, then the partial sums
$\sum_{k < N} X_k(\omega)$ converge almost surely in $E$. -/
theorem ae_exists_tendsto_sum_range_of_hasType {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) p μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    (hsum : Summable fun k : ℕ ↦ ∫ ω, ‖X k ω‖ ^ p.toReal ∂μ) :
    ∀ᵐ ω ∂μ, ∃ S : E, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, X k ω) atTop (𝓝 S) := by
  set q : ℝ := p.toReal
  obtain ⟨hp_ne_zero, hp_ne_top, _, hq_pos, _⟩ := exponent_bounds_of_Icc hp1 hp2
  let a : ℕ → ℝ := fun k ↦ ∫ ω, ‖X k ω‖ ^ q ∂μ
  let K : ℝ := 2 * (2 * (C : ℝ)) ^ q
  have hK_nn : 0 ≤ K := by positivity
  have htail_null : ∀ {ε : ℝ}, 0 < ε →
      μ (⋂ n : ℕ, {ω : Ω | ∃ k : ℕ, ε ≤ ‖∑ j ∈ Finset.range k, X (n + j) ω‖}) = 0 := by
    intro ε hε
    let F : ℕ → Set Ω := fun n ↦ {ω : Ω | ∃ k : ℕ, ε ≤ ‖∑ j ∈ Finset.range k, X (n + j) ω‖}
    have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
    have hreal_zero : μ.real (⋂ n : ℕ, F n) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      rw [zero_add]
      let δ : ℝ := ε ^ q * η / (K + 1)
      have hδ_pos : 0 < δ := by positivity
      have htend := hsum.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend (δ / 2) (half_pos hδ_pos)
      let E_L : ℕ → Set Ω :=
        fun L ↦ {ω : Ω | ∃ k ≤ L, ε ≤ ‖∑ j ∈ Finset.range k, X (N + j) ω‖}
      have hmono : Monotone E_L := fun _ _ h12 _ ⟨k, hk, hnorm⟩ ↦ ⟨k, hk.trans h12, hnorm⟩
      have hiUnion : (⋃ L : ℕ, E_L L) = F N := by
        ext ω; simp only [mem_iUnion, E_L, F, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩⟩
      have hEL_bound : ∀ L : ℕ, ε ^ q * μ.real (E_L L) ≤ K * δ := fun L ↦ by
        let B : Fin L → Ω → E := fun i ω ↦ X (N + i.val) ω
        have hB_ind : iIndepFun B μ :=
          hind.precomp fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)
        have hB_Lp : ∀ i, MemLp (B i) p μ := fun i ↦ hLp (N + i.val)
        have hB_mean : ∀ i, ∫ ω, B i ω ∂μ = 0 := fun i ↦ hmean (N + i.val)
        have hMB_intq : Integrable (fun ω ↦ (maxPartialNorm B ω) ^ q) μ :=
          ((memLp_maxPartialNorm_of_memLp hB_Lp).integrable_norm_rpow hp_ne_zero hp_ne_top).congr
            (Eventually.of_forall fun ω ↦ by
              simp [q, Real.norm_of_nonneg (maxPartialNorm_nonneg B ω)])
        have hset_eq : E_L L = {ω : Ω | ε ^ q ≤ (maxPartialNorm B ω) ^ q} := by
          ext ω; simp only [E_L, Set.mem_ofPred_eq]
          rw [Real.rpow_le_rpow_iff hε.le (maxPartialNorm_nonneg B ω) hq_pos,
            le_maxPartialNorm_iff]
          exact ⟨fun ⟨k, hk, hle⟩ ↦
              ⟨k, hk, (sum_fin_lt_eq_sum_range hk (fun j ↦ X (N + j) ω)).symm ▸ hle⟩,
            fun ⟨k, hk, hle⟩ ↦
              ⟨k, hk, sum_fin_lt_eq_sum_range hk (fun j ↦ X (N + j) ω) ▸ hle⟩⟩
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (maxPartialNorm_nonneg B ω) q)
          hMB_intq (ε ^ q)
        rw [← hset_eq] at hmarkov
        have hsum_tail : ∑ i : Fin L, a (N + i.val) ≤ δ := by
          have hfin_eq : ∑ i : Fin L, a (N + i.val) =
              ∑ k ∈ Finset.range (N + L), a k - ∑ k ∈ Finset.range N, a k := by
            rw [Finset.sum_range_add, add_sub_cancel_left]
            exact Fin.sum_univ_eq_sum_range (fun j ↦ a (N + j)) L
          have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hN (N + L) (Nat.le_add_right N L))
          have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
          linarith
        exact hmarkov.trans ((integral_rpow_maxPartialNorm_le_of_hasType hp1 hp2 hT hB_ind
          hB_Lp hB_mean).trans (mul_le_mul_of_nonneg_left hsum_tail hK_nn))
      have htend_meas : Tendsto (fun L : ℕ ↦ ε ^ q * μ.real (E_L L)) atTop
          (𝓝 (ε ^ q * μ.real (F N))) := by
        rw [← hiUnion]
        exact tendsto_const_nhds.mul
          ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
            (tendsto_measure_iUnion_atTop hmono))
      have hmul_inter : ε ^ q * μ.real (⋂ n : ℕ, F n) ≤ K * (ε ^ q * η / (K + 1)) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono (iInter_subset F N)) hεq_pos.le).trans
          (le_of_tendsto' htend_meas hEL_bound)
      have hK_div : K / (K + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hrhs_le : K * (ε ^ q * η / (K + 1)) ≤ ε ^ q * η := by
        calc K * (ε ^ q * η / (K + 1))
            = (K / (K + 1)) * (ε ^ q * η) := by ring
          _ ≤ 1 * (ε ^ q * η) := mul_le_mul_of_nonneg_right hK_div (by positivity)
          _ = ε ^ q * η := one_mul _
      exact le_of_mul_le_mul_left (hmul_inter.trans hrhs_le) hεq_pos
    exact (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp hreal_zero
  have h_all : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ n : ℕ, ∀ k : ℕ,
      ‖∑ j ∈ Finset.range k, X (n + j) ω‖ < ((m : ℝ) + 1)⁻¹ := by
    rw [ae_all_iff]; intro m
    filter_upwards [compl_mem_ae_iff.mpr
      (by simpa only [compl_compl] using
        htail_null (ε := ((m : ℝ) + 1)⁻¹) (by positivity))] with ω hω
    rw [mem_compl_iff, mem_iInter, not_forall] at hω; obtain ⟨n, hn⟩ := hω
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hn; exact ⟨n, hn⟩
  filter_upwards [h_all] with ω hω
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h_inv_lt : ((m : ℝ) + 1)⁻¹ < ε := by
    rw [← one_div, div_lt_iff₀ hm_pos]; linarith [(div_lt_iff₀ hε).mp hm]
  obtain ⟨n, hn⟩ := hω m; refine ⟨n, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
  have hk_eq : k = n + (k - n) := (Nat.add_sub_of_le hk).symm
  rw [show (∑ i ∈ Finset.range k, X i ω) - (∑ i ∈ Finset.range n, X i ω) =
      ∑ j ∈ Finset.range (k - n), X (n + j) ω by
    conv_lhs => rw [hk_eq, Finset.sum_range_add, add_sub_cancel_left]]
  exact (hn (k - n)).trans h_inv_lt

/-- **Woyczyński's Strong Law of Large Numbers** in real Banach spaces of Rademacher type
$p \in [1, 2]$ (without assuming separability): if $(X_k)_{k \in \mathbb{N}}$ are mutually
independent centered random vectors in $\mathcal{L}^p(\mu; E)$ satisfying
$\sum_{k = 0}^\infty (k + 1)^{-p} \int_\Omega \|X_k\|^p\,\mathrm{d}\mu < \infty$, then
$n^{-1} \sum_{k < n} X_k(\omega) \to 0$ almost surely. -/
theorem strong_law_ae_of_hasType {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) p μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    (hsum : Summable fun k : ℕ ↦ (∫ ω, ‖X k ω‖ ^ p.toReal ∂μ) / ((k : ℝ) + 1) ^ p.toReal) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  set q : ℝ := p.toReal
  let Z : ℕ → Ω → E := fun k ω ↦ ((k : ℝ) + 1)⁻¹ • X k ω
  have hZ_ind : iIndepFun Z μ :=
    hind.comp (fun k (v : E) ↦ ((k : ℝ) + 1)⁻¹ • v)
      fun k ↦ (continuous_const_smul (((k : ℝ) + 1)⁻¹)).measurable
  have hZ_Lp : ∀ k, MemLp (Z k) p μ := fun k ↦ (hLp k).const_smul (((k : ℝ) + 1)⁻¹)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    simp only [Z, integral_smul, hmean k, smul_zero]
  have hZ_q : ∀ k, ∫ ω, ‖Z k ω‖ ^ q ∂μ = (∫ ω, ‖X k ω‖ ^ q ∂μ) / ((k : ℝ) + 1) ^ q := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpt : (fun ω ↦ ‖Z k ω‖ ^ q) = fun ω ↦ (((k : ℝ) + 1) ^ q)⁻¹ * ‖X k ω‖ ^ q := by
      ext ω; simp only [Z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      rw [Real.mul_rpow (inv_nonneg.mpr hk_pos.le) (norm_nonneg _), Real.inv_rpow hk_pos.le]
    rw [hpt, integral_const_mul, div_eq_inv_mul]
  have hZ_sum : Summable fun k : ℕ ↦ ∫ ω, ‖Z k ω‖ ^ q ∂μ := by simpa only [hZ_q] using hsum
  filter_upwards [ae_exists_tendsto_sum_range_of_hasType hp1 hp2 hT hZ_ind hZ_Lp hZ_mean hZ_sum]
    with ω ⟨_, hS⟩
  exact tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul hS

/-- Centered non-zero-mean form of **Woyczyński's Strong Law of Large Numbers** in real Banach
spaces of Rademacher type $p \in [1, 2]$: if
$\sum_{k = 0}^\infty (k + 1)^{-p} \int_\Omega \|X_k - \mathbb{E}[X_k]\|^p\,\mathrm{d}\mu < \infty$,
then $n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_sub_mean_of_hasType {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) p μ)
    (hsum : Summable fun k : ℕ ↦
      (∫ ω, ‖X k ω - ∫ ω', X k ω' ∂μ‖ ^ p.toReal ∂μ) / ((k : ℝ) + 1) ^ p.toReal) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  let Z : ℕ → Ω → E := fun k ω ↦ X k ω - ∫ ω', X k ω' ∂μ
  have hZ_ind : iIndepFun Z μ :=
    hind.comp (fun k (v : E) ↦ v - ∫ ω', X k ω' ∂μ)
      fun _ ↦ (continuous_id.sub continuous_const).measurable
  have hZ_Lp : ∀ k, MemLp (Z k) p μ := fun k ↦ (hLp k).sub (memLp_const _)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    simp only [Z]
    rw [integral_sub ((hLp k).integrable hp1) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  exact strong_law_ae_of_hasType hp1 hp2 hT hZ_ind hZ_Lp hZ_mean hsum

private lemma summable_const_div_nat_succ_rpow (M : ℝ) {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℕ ↦ M / ((k : ℝ) + 1) ^ q := by
  have h1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q) := by
    refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hq)).congr fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  exact (h1.mul_left M).congr fun k ↦ by rw [div_eq_mul_inv, Real.rpow_neg (by positivity)]

/-- Uniformly bounded $p$-th moment corollary of **Woyczyński's Strong Law** in real Banach spaces
of nontrivial Rademacher type $p \in (1, 2]$: if $\int_\Omega \|X_k\|^p\,\mathrm{d}\mu \le M$ for
all $k$, then $n^{-1} \sum_{k < n} X_k(\omega) \to 0$ almost surely. -/
theorem strong_law_ae_of_hasType_of_bdd_moment {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 < p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) p μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {M : ℝ} (hbdd : ∀ k, ∫ ω, ‖X k ω‖ ^ p.toReal ∂μ ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hq1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp1
  refine strong_law_ae_of_hasType hp1.le hp2 hT hind hLp hmean ?_
  exact Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by positivity))
    (fun k ↦ div_le_div_of_nonneg_right (hbdd k) (by positivity))
    (summable_const_div_nat_succ_rpow M hq1)

end TypePStrongLaw

/-! ### 4. Beck's Strong Law of Large Numbers and Characterization of `B`-Convexity -/

section BeckStrongLaw

private lemma rpow_le_one_add_sq {u q : ℝ} (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    u ^ q ≤ 1 + u ^ 2 := by
  by_cases h1 : u ≤ 1
  · linarith [(Real.rpow_le_rpow hu h1 hq0).trans_eq (Real.one_rpow q), sq_nonneg u]
  · push Not at h1
    linarith [(Real.rpow_le_rpow_of_exponent_le h1.le hq2).trans_eq (Real.rpow_two u)]

/-- **Beck's Strong Law of Large Numbers** under uniformly bounded second moments: in any
$B$-convex real Banach space $E$ (without assuming separability), if $(X_k)_{k \in \mathbb{N}}$ are
mutually independent, centered, and square-integrable with
$\int_\Omega \|X_k\|^2\,\mathrm{d}\mu \le V$ for all $k$, then
$n^{-1} \sum_{k < n} X_k(\omega) \to 0$ almost surely. -/
theorem strong_law_ae_of_isBConvex_of_bdd_second_moment {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (hB : IsBConvex ℝ E)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {V : ℝ} (hbdd : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  obtain ⟨p, hp1, hp2, C, hT⟩ := hB.exists_hasType
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hLp_p : ∀ k, MemLp (X k) p μ := fun k ↦ (hLp k).mono_exponent hp2
  refine strong_law_ae_of_hasType_of_bdd_moment hp1 hp2 hT hind hLp_p hmean (M := 1 + V) fun k ↦ ?_
  have hq_int := (hLp_p k).integrable_norm_rpow hp_ne_zero hp_ne_top
  have h2_int : Integrable (fun ω ↦ ‖X k ω‖ ^ 2) μ := (hLp k).integrable_norm_pow (by norm_num)
  calc ∫ ω, ‖X k ω‖ ^ p.toReal ∂μ
      ≤ ∫ ω, (1 + ‖X k ω‖ ^ 2) ∂μ :=
        integral_mono hq_int ((integrable_const 1).add h2_int)
          fun _ ↦ rpow_le_one_add_sq (norm_nonneg _) ENNReal.toReal_nonneg hq2
    _ = 1 + ∫ ω, ‖X k ω‖ ^ 2 ∂μ := by
        rw [integral_add (integrable_const 1) h2_int, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
    _ ≤ 1 + V := add_le_add_right (hbdd k) 1

/-- Centered non-zero-mean form of **Beck's Strong Law of Large Numbers** under uniformly bounded
variances in any $B$-convex real Banach space $E$: if
$\int_\Omega \|X_k - \mathbb{E}[X_k]\|^2\,\mathrm{d}\mu \le V$ for all $k$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_sub_mean_of_isBConvex_of_bdd_variance {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (hB : IsBConvex ℝ E)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    {V : ℝ} (hbdd : ∀ k, ∫ ω, ‖X k ω - ∫ ω', X k ω' ∂μ‖ ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  let Z : ℕ → Ω → E := fun k ω ↦ X k ω - ∫ ω', X k ω' ∂μ
  have hZ_ind : iIndepFun Z μ :=
    hind.comp (fun k (v : E) ↦ v - ∫ ω', X k ω' ∂μ)
      fun _ ↦ (continuous_id.sub continuous_const).measurable
  have hZ_Lp : ∀ k, MemLp (Z k) 2 μ := fun k ↦ (hLp k).sub (memLp_const _)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    simp only [Z]
    rw [integral_sub ((hLp k).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  exact strong_law_ae_of_isBConvex_of_bdd_second_moment hB hZ_ind hZ_Lp hZ_mean hbdd

/-- **Beck's Strong Law of Large Numbers** for uniformly bounded centered random vectors: in any
$B$-convex real Banach space $E$, mutually independent, almost-everywhere strongly measurable,
centered random vectors satisfying $\|X_k(\omega)\| \le M$ almost surely for all $k$ satisfy
$n^{-1} \sum_{k < n} X_k(\omega) \to 0$ almost surely. -/
theorem strong_law_ae_of_isBConvex_of_uniform_bdd {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (hB : IsBConvex ℝ E)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hX : ∀ k, AEStronglyMeasurable (X k) μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {M : ℝ} (hbdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  let B : ℝ := max M 0
  have hLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    MemLp.of_bound (hX k) B
      (by filter_upwards [hbdd k] with ω hω; exact hω.trans (le_max_left M 0))
  refine strong_law_ae_of_isBConvex_of_bdd_second_moment hB hind hLp hmean (V := B ^ 2) fun k ↦ ?_
  calc ∫ ω, ‖X k ω‖ ^ 2 ∂μ
      ≤ ∫ _ω, B ^ 2 ∂μ :=
        integral_mono_ae ((hLp k).integrable_norm_pow (by norm_num)) (integrable_const (B ^ 2))
          (by filter_upwards [hbdd k] with ω hω
              exact pow_le_pow_left₀ (norm_nonneg _) (hω.trans (le_max_left M 0)) 2)
    _ = B ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- General-mean **Beck's Strong Law of Large Numbers** for uniformly bounded random vectors in any
$B$-convex real Banach space $E$: if $\|X_k(\omega)\| \le M$ almost surely for all $k$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_sub_mean_of_isBConvex_of_uniform_bdd {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (hB : IsBConvex ℝ E)
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hX : ∀ k, AEStronglyMeasurable (X k) μ)
    {M : ℝ} (hbdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  let B : ℝ := max M 0
  have hLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    MemLp.of_bound (hX k) B
      (by filter_upwards [hbdd k] with ω hω; exact hω.trans (le_max_left M 0))
  refine strong_law_ae_sub_mean_of_isBConvex_of_bdd_variance hB hind hLp (V := (2 * B) ^ 2)
    fun k ↦ ?_
  have hmean_norm : ‖∫ ω', X k ω' ∂μ‖ ≤ B := by
    calc ‖∫ ω', X k ω' ∂μ‖
        ≤ ∫ ω', ‖X k ω'‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω', B ∂μ :=
          integral_mono_ae ((hLp k).integrable one_le_two).norm (integrable_const B)
            (by filter_upwards [hbdd k] with ω hω; exact hω.trans (le_max_left M 0))
      _ = B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hZ2_int : Integrable (fun ω ↦ ‖X k ω - ∫ ω', X k ω' ∂μ‖ ^ 2) μ :=
    ((hLp k).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  calc ∫ ω, ‖X k ω - ∫ ω', X k ω' ∂μ‖ ^ 2 ∂μ
      ≤ ∫ _ω, (2 * B) ^ 2 ∂μ := by
        refine integral_mono_ae hZ2_int (integrable_const _) ?_
        filter_upwards [hbdd k] with ω hω
        have hle : ‖X k ω - ∫ ω', X k ω' ∂μ‖ ≤ 2 * B :=
          (norm_sub_le _ _).trans
            ((add_le_add (hω.trans (le_max_left M 0)) hmean_norm).trans_eq (by ring))
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (2 * B) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-! ### 5. Beck's Converse Block Construction and Classical `ℓ¹` / `ℓ²` Witnesses -/

private def clampUnit (x : ℝ) : ℝ := max (-1 : ℝ) (min 1 x)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clampUnit_le_one (x : ℝ) : |clampUnit x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_neg_one : clampUnit (-1) = -1 := by simp [clampUnit]

private lemma clampUnit_one : clampUnit 1 = 1 := by simp [clampUnit]

private lemma integral_clampUnit_eval_infinitePi (k : ℕ) :
    ∫ ω, clampUnit (ω k)
      ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) = 0 := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    continuous_clampUnit.measurable.aestronglyMeasurable,
    Measure.infinitePi_map_eval, TauCeti.Probability.integral_rademacherMeasure,
    clampUnit_neg_one, clampUnit_one]
  norm_num

private lemma ae_eval_eq_one_or_neg_one_infinitePi :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)),
      ∀ k : ℕ, ω k = 1 ∨ ω k = -1 := by
  rw [ae_all_iff]; intro k
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k)

private lemma rademacher_smul_seq_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {u : ℕ → E} (hu : ∀ k, ‖u k‖ ≤ 1) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    let X : ℕ → (ℕ → ℝ) → E := fun k ω ↦ clampUnit (ω k) • u k
    iIndepFun X μ ∧ (∀ k, AEStronglyMeasurable (X k) μ) ∧ (∀ k, MemLp (X k) 2 μ) ∧
      (∀ k, Integrable (X k) μ) ∧ (∀ k ω, ‖X k ω‖ ≤ 1) ∧ (∀ k, ∫ ω, X k ω ∂μ = 0) := by
  intro μ X
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (X := fun (k : ℕ) (x : ℝ) ↦ clampUnit x • u k)
      fun k ↦ (continuous_clampUnit.smul continuous_const).measurable
  have haesm : ∀ k, AEStronglyMeasurable (X k) μ := fun k ↦
    (continuous_clampUnit.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable.smul_const
      (u k)
  have hbdd : ∀ k ω, ‖X k ω‖ ≤ 1 := fun k ω ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_clampUnit_le_one (ω k)) (hu k) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    MemLp.of_bound (haesm k) 1 (Eventually.of_forall (hbdd k))
  have hint : ∀ k, Integrable (X k) μ := fun k ↦ (hLp k).integrable one_le_two
  have hmean : ∀ k, ∫ ω, X k ω ∂μ = 0 := fun k ↦ by
    let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (u k)
    have hscalar_int : Integrable (fun ω : ℕ → ℝ ↦ clampUnit (ω k)) μ :=
      (MemLp.of_bound (continuous_clampUnit.measurable.comp
        (measurable_pi_apply k)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_clampUnit_le_one (ω k))).integrable one_le_two
    change ∫ ω, L (clampUnit (ω k)) ∂μ = 0
    rw [L.integral_comp_comm hscalar_int]
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, μ]
    rw [integral_clampUnit_eval_infinitePi, zero_smul]
  exact ⟨hind, haesm, hLp, hint, hbdd, hmean⟩

private def beckBlockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => 5 * beckBlockStart m + 2

private def beckBlockLen (m : ℕ) : ℕ := 4 * beckBlockStart m + 2

private lemma beckBlockStart_succ (m : ℕ) :
    beckBlockStart (m + 1) = beckBlockStart m + beckBlockLen m := by
  simp only [beckBlockStart, beckBlockLen]; omega

private lemma two_le_beckBlockLen (m : ℕ) : 2 ≤ beckBlockLen m := by
  simp only [beckBlockLen]; omega

private lemma strictMono_beckBlockStart : StrictMono beckBlockStart :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [beckBlockStart_succ, beckBlockLen]; omega

private lemma beckBlock_unique {m₁ m₂ : ℕ} {j₁ : Fin (beckBlockLen m₁)}
    {j₂ : Fin (beckBlockLen m₂)}
    (h : beckBlockStart m₁ + j₁.val = beckBlockStart m₂ + j₂.val) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hle : beckBlockStart (m₁ + 1) ≤ beckBlockStart m₂ :=
      strictMono_beckBlockStart.monotone (by omega)
    have hj : beckBlockStart m₁ + j₁.val < beckBlockStart (m₁ + 1) := by
      rw [beckBlockStart_succ]; exact Nat.add_lt_add_left j₁.isLt _
    omega
  · rfl
  · have hle : beckBlockStart (m₂ + 1) ≤ beckBlockStart m₁ :=
      strictMono_beckBlockStart.monotone (by omega)
    have hj : beckBlockStart m₂ + j₂.val < beckBlockStart (m₂ + 1) := by
      rw [beckBlockStart_succ]; exact Nat.add_lt_add_left j₂.isLt _
    omega

/-- **Beck's Converse Theorem**: if a real Banach space $E$ is not $B$-convex, then on the infinite
Rademacher product space there exists a mutually independent, centered, strongly measurable
sequence $X : \mathbb{N} \to (\mathbb{N} \to \mathbb{R}) \to E$ bounded pointwise by
$\|X_k(\omega)\| \le 1$ whose sample averages fail to converge to $0$ almost surely. -/
theorem exists_indep_bounded_mean_zero_not_tendsto_zero_of_not_isBConvex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (hnotB : ¬ IsBConvex ℝ E) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    ∃ X : ℕ → (ℕ → ℝ) → E,
      iIndepFun X μ ∧ (∀ k, AEStronglyMeasurable (X k) μ) ∧ (∀ k, Integrable (X k) μ) ∧
        (∀ k ω, ‖X k ω‖ ≤ 1) ∧ (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
        (∀ᵐ ω ∂μ, ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0)) ∧
        ¬ ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  classical
  intro μ
  rw [isBConvex_iff_exists_units_norm_sum_le] at hnotB
  push Not at hnotB
  have hex_block : ∀ m : ℕ, ∃ v : Fin (beckBlockLen m) → E, (∀ j, ‖v j‖ ≤ 1) ∧
      ∀ θ : Fin (beckBlockLen m) → ℤˣ,
        (beckBlockLen m : ℝ) * (1 - 1 / 4) < ‖∑ j : Fin (beckBlockLen m), θ j • v j‖ :=
    fun m ↦ hnotB (beckBlockLen m) (two_le_beckBlockLen m) (1 / 4) (by norm_num)
  let v : (m : ℕ) → Fin (beckBlockLen m) → E := fun m ↦ (hex_block m).choose
  have hv_norm : ∀ m j, ‖v m j‖ ≤ 1 := fun m ↦ (hex_block m).choose_spec.1
  have hv_sum : ∀ (m : ℕ) (θ : Fin (beckBlockLen m) → ℤˣ),
      (beckBlockLen m : ℝ) * (3 / 4) < ‖∑ j : Fin (beckBlockLen m), θ j • v m j‖ := by
    intro m θ; have h := (hex_block m).choose_spec.2 θ; linarith
  let u : ℕ → E := fun k ↦
    if h : ∃ m : ℕ, ∃ j : Fin (beckBlockLen m), beckBlockStart m + j.val = k then
      v h.choose h.choose_spec.choose
    else 0
  have hu_norm : ∀ k, ‖u k‖ ≤ 1 := fun k ↦ by
    dsimp only [u]; split_ifs with h
    · exact hv_norm _ _
    · simp
  have hu_block : ∀ (m : ℕ) (j : Fin (beckBlockLen m)), u (beckBlockStart m + j.val) = v m j := by
    intro m j
    dsimp only [u]
    split_ifs with h
    · have hspec := h.choose_spec.choose_spec
      have hm_eq : h.choose = m := beckBlock_unique hspec
      have heq : ∀ (m' : ℕ) (j' : Fin (beckBlockLen m')),
          m' = m → beckBlockStart m' + j'.val = beckBlockStart m + j.val → v m' j' = v m j := by
        rintro m' j' rfl hjj; exact congrArg (v m') (Fin.ext (Nat.add_left_cancel hjj))
      exact heq h.choose h.choose_spec.choose hm_eq hspec
    · exact absurd ⟨m, j, rfl⟩ h
  let X : ℕ → (ℕ → ℝ) → E := fun k ω ↦ clampUnit (ω k) • u k
  obtain ⟨hind, hX_aesm, _, hX_int, hX_bdd, hX_mean⟩ := rademacher_smul_seq_props hu_norm
  have hnot_tendsto_ae : ∀ᵐ ω ∂μ,
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
    filter_upwards [ae_eval_eq_one_or_neg_one_infinitePi] with ω hsign hT
    have hTnorm : Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖)
        atTop (𝓝 0) := by simpa using hT.norm
    rw [Metric.tendsto_atTop] at hTnorm
    obtain ⟨N, hN⟩ := hTnorm (1 / 5) (by norm_num)
    have hM_ge : N ≤ beckBlockStart (N + 1) :=
      (Nat.le_succ N).trans (strictMono_beckBlockStart.id_le (N + 1))
    let s := beckBlockStart N
    let L := beckBlockLen N
    let M := beckBlockStart (N + 1)
    have hM_eq : M = s + L := beckBlockStart_succ N
    let θ : Fin L → ℤˣ := fun j ↦ if ω (s + j.val) = 1 then 1 else -1
    have hblock_eq : ∑ j ∈ Finset.range L, X (s + j) ω = ∑ j : Fin L, θ j • v N j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [X, θ]; rw [hu_block N j]
      rcases hsign (s + j.val) with h1 | hneg1
      · simp [h1, clampUnit_one]
      · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hneg1, hne1, clampUnit_neg_one, Units.smul_def]
    have hblock_gt : (L : ℝ) * (3 / 4) < ‖∑ j ∈ Finset.range L, X (s + j) ω‖ :=
      hblock_eq ▸ hv_sum N θ
    have hprefix_le : ‖∑ k ∈ Finset.range s, X k ω‖ ≤ (s : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hX_bdd k ω).trans_eq (by simp))
    have htotal_ge : (2 * (s : ℝ) + 3 / 2) ≤ ‖∑ k ∈ Finset.range M, X k ω‖ := by
      have hsplit : ∑ k ∈ Finset.range M, X k ω =
          (∑ j ∈ Finset.range L, X (s + j) ω) + ∑ k ∈ Finset.range s, X k ω := by
        rw [hM_eq, Finset.sum_range_add, add_comm]
      have htri := norm_add_le (∑ k ∈ Finset.range M, X k ω) (-∑ k ∈ Finset.range s, X k ω)
      rw [hsplit, add_neg_cancel_right, norm_neg] at htri
      have hL_eq : (L : ℝ) = 4 * (s : ℝ) + 2 := by simp [L, s, beckBlockLen]
      rw [← hsplit] at htri; linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : 2 ≤ M := by rw [hM_eq]; linarith [two_le_beckBlockLen N]
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) this)
    have havg_ge : (1 / 5 : ℝ) ≤ ‖(M : ℝ)⁻¹ • ∑ k ∈ Finset.range M, X k ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), le_inv_mul_iff₀ hM_pos]
      have hM_real : (M : ℝ) = 5 * (s : ℝ) + 2 := by simp [M, s, beckBlockStart]
      linarith [Nat.cast_nonneg (α := ℝ) s]
    have hlt := hN M hM_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith
  have hnot_ae : ¬ ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
    intro hae
    have hfalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hae, hnot_tendsto_ae] with _ h1 h2; exact h2 h1
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hfalse
    exact one_ne_zero hfalse
  exact ⟨X, hind, hX_aesm, hX_int, hX_bdd, hX_mean, hnot_tendsto_ae, hnot_ae⟩

/-- **Beck's Geometric Characterization of the Strong Law of Large Numbers**: a real Banach space
$E$ (without assuming separability) is $B$-convex if and only if on the infinite Rademacher product
space every mutually independent, almost-everywhere strongly measurable, centered, uniformly
bounded sequence satisfies the strong law of large numbers. -/
theorem isBConvex_iff_strong_law_uniform_bdd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] :
    IsBConvex ℝ E ↔
      let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      ∀ {X : ℕ → (ℕ → ℝ) → E} {M : ℝ},
        iIndepFun X μ → (∀ k, AEStronglyMeasurable (X k) μ) →
        (∀ k, ∫ ω, X k ω ∂μ = 0) → (∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ M) →
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  dsimp only
  constructor
  · intro hB X M hind hX hmean hbdd
    exact strong_law_ae_of_isBConvex_of_uniform_bdd hB hind hX hmean hbdd
  · intro hslln
    by_contra hnotB
    obtain ⟨X, hind, hX_aesm, _, hX_bdd, hX_mean, _, hnot_ae⟩ :=
      exists_indep_bounded_mean_zero_not_tendsto_zero_of_not_isBConvex hnotB
    exact hnot_ae (hslln hind hX_aesm hX_mean fun k ↦ Eventually.of_forall (hX_bdd k))

private lemma norm_lp_single_one (p : ℝ≥0∞) (hp : 0 < p.toReal) (k : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) p k (1 : ℝ)‖ = 1 := by
  rw [lp.norm_eq_tsum_rpow hp, tsum_eq_single k]
  · simp
  · intro j hj
    rw [lp.single_apply, Pi.single_eq_of_ne hj, norm_zero, Real.zero_rpow hp.ne']

/-- Concrete sharpness counterexample on $\ell_1(\mathbb{N}, \mathbb{R})$ (equipped with its Borel
$\sigma$-algebra): on the infinite Rademacher product space, the coordinate-basis sequence
$X_k(\omega) = c(\omega_k) e_k$ in $\ell_1(\mathbb{N}, \mathbb{R})$ is mutually independent,
integrable, centered, and has unit norm almost surely, yet for almost every $\omega$ every sample
average ($n \ge 1$) has exact $\ell_1$-norm $1$ and therefore does not converge to $0$. -/
theorem exists_indep_bounded_mean_zero_not_tendsto_zero_lp_one :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := borel (lp (fun _ : ℕ ↦ ℝ) 1)
    let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    ∃ X : ℕ → (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 1,
      iIndepFun X μ ∧ (∀ k, Integrable (X k) μ) ∧ (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
        (∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ = 1) ∧
        (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n →
          ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ = 1) ∧
        (∀ᵐ ω ∂μ, ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω)
          atTop (𝓝 0)) := by
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := borel (lp (fun _ : ℕ ↦ ℝ) 1)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 1) := ⟨rfl⟩
  let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun k ↦ lp.single 1 k (1 : ℝ)
  have he_norm : ∀ k, ‖e k‖ = 1 := fun k ↦ norm_lp_single_one 1 (by norm_num) k
  let X : ℕ → (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 1 := fun k ω ↦ clampUnit (ω k) • e k
  obtain ⟨hind, _, _, hX_int, _, hX_mean⟩ :=
    rademacher_smul_seq_props (u := e) fun k ↦ (he_norm k).le
  have hX_unit : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ = 1 := fun k ↦ by
    filter_upwards [ae_eval_eq_one_or_neg_one_infinitePi] with ω hsign
    rw [norm_smul, Real.norm_eq_abs, he_norm k, mul_one]
    rcases hsign k with h1 | hneg1
    · simp [h1, clampUnit_one]
    · simp [hneg1, clampUnit_neg_one]
  have havg_unit : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n →
      ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ = 1 := by
    filter_upwards [ae_eval_eq_one_or_neg_one_infinitePi] with ω hsign n hn
    have hp : 0 < (1 : ℝ≥0∞).toReal := by norm_num
    have hsum_norm : ‖∑ k ∈ Finset.range n, X k ω‖ = (n : ℝ) := by
      rw [lp.norm_eq_tsum_rpow hp]
      simp only [ENNReal.toReal_one, one_div_one, Real.rpow_one]
      rw [tsum_eq_sum (s := Finset.range n)]
      · have hcoord : ∀ j ∈ Finset.range n, ‖(∑ k ∈ Finset.range n, X k ω) j‖ = 1 := by
          intro j hj
          rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · simp only [X, e, FunLike.coe_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul,
              mul_one, Real.norm_eq_abs]
            rcases hsign j with h1 | hneg1
            · simp [h1, clampUnit_one]
            · simp [hneg1, clampUnit_neg_one]
          · intro k _ hkj
            simp only [X, e, FunLike.coe_smul, Pi.smul_apply, lp.single_apply,
              Pi.single_eq_of_ne hkj.symm, smul_zero]
          · intro hj_not; exact absurd hj hj_not
        calc ∑ j ∈ Finset.range n, ‖(∑ k ∈ Finset.range n, X k ω) j‖
            = ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl hcoord
          _ = (n : ℝ) := by simp
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj
        rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_zero]
        · exact norm_zero
        · intro k hk
          have hne : j ≠ k := Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)
          simp only [X, e, FunLike.coe_smul, Pi.smul_apply, lp.single_apply,
            Pi.single_eq_of_ne hne, smul_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), hsum_norm,
      inv_mul_cancel₀ hn_pos.ne']
  have hnot_tendsto : ∀ᵐ ω ∂μ,
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
    filter_upwards [havg_unit] with ω hunit hT
    have hnorm0 : Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖)
        atTop (𝓝 0) := by simpa using hT.norm
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      hnorm0.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hunit n hn)
    exact one_ne_zero (tendsto_const_nhds_iff.mp hconst)
  exact ⟨X, hind, hX_int, hX_mean, hX_unit, havg_unit, hnot_tendsto⟩

/-- Infinite-dimensional non-vacuity witness on $\ell_2(\mathbb{N}, \mathbb{R})$ (equipped with its
Borel $\sigma$-algebra): the same coordinate-basis Rademacher sequence
$X_k(\omega) = c(\omega_k) e_k$ in the $B$-convex Hilbert space $\ell_2(\mathbb{N}, \mathbb{R})$
has unit norm almost surely, is mutually independent and centered, and satisfies
$n^{-1} \sum_{k < n} X_k(\omega) \to 0$ almost surely. -/
theorem exists_indep_unit_norm_mean_zero_tendsto_zero_lp_two :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    IsBConvex ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ X : ℕ → (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2,
        iIndepFun X μ ∧ (∀ k, MemLp (X k) 2 μ) ∧ (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
          (∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ = 1) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω)
            atTop (𝓝 0)) := by
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  refine ⟨isBConvex_lp_two, ?_⟩
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  have he_norm : ∀ k, ‖e k‖ = 1 := fun k ↦ norm_lp_single_one 2 (by norm_num) k
  let X : ℕ → (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ω ↦ clampUnit (ω k) • e k
  obtain ⟨hind, hX_aesm, hX_Lp, _, hX_bdd, hX_mean⟩ :=
    rademacher_smul_seq_props (u := e) fun k ↦ (he_norm k).le
  have hX_unit : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ = 1 := fun k ↦ by
    filter_upwards [ae_eval_eq_one_or_neg_one_infinitePi] with ω hsign
    rw [norm_smul, Real.norm_eq_abs, he_norm k, mul_one]
    rcases hsign k with h1 | hneg1
    · simp [h1, clampUnit_one]
    · simp [hneg1, clampUnit_neg_one]
  have hslln := strong_law_ae_of_isBConvex_of_uniform_bdd isBConvex_lp_two
    hind hX_aesm hX_mean fun k ↦ Eventually.of_forall (hX_bdd k)
  exact ⟨X, hind, hX_Lp, hX_mean, hX_unit, hslln⟩

end BeckStrongLaw

end PaperLib.ProbabilityTheory

end
