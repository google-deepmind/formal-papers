module

public import PaperLib.Optimization.ChanceConstrained.TrimmingAmbiguity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Aggregate Pushforward Comparison and Boundary-Alignment Equality for Trimmings Sets

Reusable theory for coordinatewise aggregate pushforwards of trimmings-based 1-Wasserstein
ambiguity sets in `ChanceConstrained`:

1. **Aggregate coordinate map**: `ChanceConstrained.aggCoordMap` with continuity, measurability,
   and `1`-Lipschitzness.
2. **Aggregate pushforward comparison and boundary-alignment equality**:
   `ChanceConstrained.map_aggCoordMap_mem_trimmingsWassersteinBall`,
   `ChanceConstrained.minTransportBudget_aggCoordMap_le`,
   `ChanceConstrained.sSup_integral_aggCoordMap_le`,
   `ChanceConstrained.minTransportBudget_aggCoordMap_eq_of_aligned`,
   `ChanceConstrained.trimmingsWassersteinBall_agg_eq_map_of_aligned`, and
   `ChanceConstrained.sSup_integral_aggCoordMap_eq_of_aligned`.
3. **Non-vacuity and strict-gap counterexample witness**:
   `ChanceConstrained.trimmings_aggregate_strict_gap_witness`.

## Main declarations

- `ChanceConstrained.aggCoordMap`, `ChanceConstrained.aggCoordMap_def`,
  `ChanceConstrained.aggCoordMap_apply`, `ChanceConstrained.continuous_aggCoordMap`,
  `ChanceConstrained.measurable_aggCoordMap`, `ChanceConstrained.lipschitzWith_aggCoordMap`.
- `ChanceConstrained.map_aggCoordMap_mem_trimmingsWassersteinBall`,
  `ChanceConstrained.minTransportBudget_aggCoordMap_le`,
  `ChanceConstrained.sSup_integral_aggCoordMap_le`,
  `ChanceConstrained.minTransportBudget_aggCoordMap_eq_of_aligned`,
  `ChanceConstrained.trimmingsWassersteinBall_agg_eq_map_of_aligned`,
  `ChanceConstrained.sSup_integral_aggCoordMap_eq_of_aligned`,
  `ChanceConstrained.trimmings_aggregate_strict_gap_witness`.

## References

* Adrián Esteban-Pérez, Juan M. Morales, *Distributionally Robust Optimal Power Flow with
  Contextual Information*, arXiv:2109.07896 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
namespace ChanceConstrained
open MeasureTheory ProbabilityTheory Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology Matrix
/-! ### Private distance and measure helpers -/
private abbrev VecPt (Z ι : Type*) := WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))

private abbrev AggPt (Z : Type*) := WithLp 1 (Z × ℝ)

private lemma prod_dist_eq_add_L1 {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : WithLp 1 (α × β)) : dist x y = dist x.fst y.fst + dist x.snd y.snd := by
  rw [WithLp.prod_dist_eq_add (by simp)]; simp

private lemma abs_clamp_sub_le {l u ω y : ℝ} (hl : l ≤ u) (hy : y ∈ Set.Icc l u) :
    |max l (min ω u) - ω| ≤ |y - ω| := by
  rw [abs_le]; rcases lt_or_ge ω l with h1 | h1
  · rw [max_eq_left ((min_le_left _ _).trans h1.le), abs_of_nonneg (by linarith [hy.1])]
    exact ⟨by linarith [hy.1], by linarith [hy.1]⟩
  · rcases lt_or_ge u ω with h2 | h2
    · rw [min_eq_right h2.le, max_eq_right hl, abs_of_nonpos (by linarith [hy.2])]
      exact ⟨by linarith [hy.2], by linarith [hy.2]⟩
    · rw [min_eq_left h2, max_eq_right h1, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

private lemma integrable_of_continuous_compact_supp {Ξ : Type*} [TopologicalSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] {K : Set Ξ} (hK : IsCompact K)
    {Q : Measure Ξ} [IsFiniteMeasure Q] (hQK : Q Kᶜ = 0) {g : Ξ → ℝ} (hg : Continuous g) :
    Integrable g Q := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp [Measure.measure_univ_eq_zero.mp (by simpa using hQK)]
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound hg.measurable.aestronglyMeasurable C
      (by filter_upwards [mem_ae_iff.mpr hQK] with y hy; exact hC y hy)

private lemma map_univ_sum_measure {ι X Y : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i : ι, μ i).map f = ∑ i : ι, (μ i).map f := by classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf, ih]

private lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X]
    (t : Finset ι) (μ : ι → Measure X) (s : Set X) : (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i r hi ih => simp only [Finset.sum_insert hi, add_apply, ih]

private lemma isCompact_aggSupport {Z : Type*} [TopologicalSpace Z] (zStar : Z) (l u : ℝ) :
    IsCompact {y : AggPt Z | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} := by
  rw [show {y : AggPt Z | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} =
      WithLp.toLp 1 '' ({zStar} ×ˢ Set.Icc l u) from by
    ext y; simp only [mem_ofPred_eq, mem_image, mem_prod, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(zStar, y.snd), ⟨rfl, h2⟩, by cases y; cases h1; rfl⟩,
      fun ⟨⟨z, w⟩, ⟨hz, hw⟩, hy⟩ ↦ by subst hy; exact ⟨hz, hw⟩⟩]
  exact (isCompact_singleton.prod isCompact_Icc).image (WithLp.prod_continuous_toLp 1 Z ℝ)

/-! ### 1. Aggregate pushforward comparison, boundary-alignment equality, and strict gap -/
/-- Coordinatewise aggregation map `(z, ω) ↦ (z, ∑ r, ω r)` from `WithLp 1 (Z × PiLp 1 (fun _ : ι
↦ ℝ))` to `WithLp 1 (Z × ℝ)`. -/
def aggCoordMap {Z ι : Type*} [Fintype ι]
    (x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) : WithLp 1 (Z × ℝ) :=
  WithLp.toLp 1 (x.fst, ∑ r, x.snd r)

/-- Definitional unfolding of `ChanceConstrained.aggCoordMap`. -/
theorem aggCoordMap_def {Z ι : Type*} [Fintype ι] :
    (aggCoordMap : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) → WithLp 1 (Z × ℝ)) =
      fun x ↦ WithLp.toLp 1 (x.fst, ∑ r, x.snd r) := rfl

/-- Evaluation of `ChanceConstrained.aggCoordMap`. -/
@[simp, grind =] theorem aggCoordMap_apply {Z ι : Type*} [Fintype ι]
    (x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :
    aggCoordMap x = WithLp.toLp 1 (x.fst, ∑ r, x.snd r) := rfl

/-- `ChanceConstrained.aggCoordMap` is continuous whenever `Z` is a topological space. -/
@[continuity, fun_prop]
theorem continuous_aggCoordMap {Z ι : Type*} [TopologicalSpace Z] [Fintype ι] :
    Continuous (aggCoordMap (Z := Z) (ι := ι)) :=
  (WithLp.prod_continuous_toLp 1 Z ℝ).comp ((WithLp.continuous_fst 1 Z _).prodMk
    (continuous_finsetSum Finset.univ fun r _ ↦
      (PiLp.continuous_apply 1 (fun _ : ι ↦ ℝ) r).comp (WithLp.continuous_snd 1 Z _)))

/-- `ChanceConstrained.aggCoordMap` is measurable whenever `Z` is a measurable space. -/
@[fun_prop] theorem measurable_aggCoordMap {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] :
    Measurable (aggCoordMap (Z := Z) (ι := ι)) :=
  (WithLp.measurable_toLp 1 (Z × ℝ)).comp ((measurable_fst.comp (WithLp.measurable_ofLp 1 _)).prodMk
    (Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_pi_apply r).comp
      ((WithLp.measurable_ofLp 1 _).comp (measurable_snd.comp (WithLp.measurable_ofLp 1 _)))))

/-- `ChanceConstrained.aggCoordMap` is `1`-Lipschitz. -/
theorem lipschitzWith_aggCoordMap {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι] :
    LipschitzWith 1 (aggCoordMap (Z := Z) (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, prod_dist_eq_add_L1, prod_dist_eq_add_L1]
  simp only [aggCoordMap_apply, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, PiLp.dist_eq_of_L1]
  refine add_le_add le_rfl ?_; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _

private lemma isClosed_vecBoxSupport {Z ι : Type*} [MetricSpace Z] (zStar : Z) (l u : ι → ℝ) :
    IsClosed {x : VecPt Z ι |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} :=
  (isClosed_singleton.preimage (WithLp.continuous_fst 1 Z _)).inter
    ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
      ((PiLp.continuous_ofLp 1 (fun _ : ι ↦ ℝ)).comp (WithLp.continuous_snd 1 Z _)))

private lemma isClosed_aggIntervalSupport {Z : Type*} [MetricSpace Z] (zStar : Z) (L U : ℝ) :
    IsClosed {y : AggPt Z | y.fst = zStar ∧ y.snd ∈ Set.Icc L U} :=
  (isClosed_singleton.preimage (WithLp.continuous_fst 1 Z ℝ)).inter
    (isClosed_Icc.preimage (WithLp.continuous_snd 1 Z ℝ))

private lemma isCompact_vecBoxSupport {Z ι : Type*} [TopologicalSpace Z] (zStar : Z) (l u : ι → ℝ) :
    IsCompact {x : VecPt Z ι |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} := by
  let e : Z × (ι → ℝ) → VecPt Z ι := fun p ↦ WithLp.toLp 1 (p.1, WithLp.toLp 1 p.2)
  have he_cont : Continuous e := (WithLp.prod_continuous_toLp 1 Z _).comp
    (continuous_fst.prodMk ((PiLp.continuous_toLp 1 (fun _ : ι ↦ ℝ)).comp continuous_snd))
  rw [show {x : VecPt Z ι | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦
      Set.Icc (l r) (u r)} = e '' ({zStar} ×ˢ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) from by
    ext x; simp only [e, mem_ofPred_eq, mem_image, mem_prod, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(zStar, WithLp.ofLp x.snd), ⟨rfl, h2⟩, by
      cases x; simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h1 ⊢; subst h1; rfl⟩,
      fun ⟨⟨z, w⟩, ⟨hz, hw⟩, hx⟩ ↦ by subst hx; exact ⟨hz, hw⟩⟩]
  exact (isCompact_singleton.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image he_cont

/-- **Aggregate pushforward inclusion**: pushing any distribution in the vector trimmings-based
1-Wasserstein ball forward along `ChanceConstrained.aggCoordMap` lands in the univariate aggregate
trimmings-based 1-Wasserstein ball. -/
theorem map_aggCoordMap_mem_trimmingsWassersteinBall
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Fintype ι] {N : ℕ} (α : ℝ) (zStar : Z) (l u : ι → ℝ)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (ρ : ℝ)
    {Q : Measure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))} (hQ : Q ∈ trimmingsWassersteinBall α
      {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} ξ ρ) :
    Q.map aggCoordMap ∈ trimmingsWassersteinBall α
      {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)} (aggCoordMap ∘ ξ) ρ := by
  obtain ⟨hρ0, hQ_prob, hQS, B, ⟨b, hb, rfl⟩, hW⟩ := hQ
  have hsupp : (Q.map aggCoordMap)
      {y : AggPt Z | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)}ᶜ = 0 := by
    rw [Measure.map_apply measurable_aggCoordMap
      (isClosed_aggIntervalSupport zStar (∑ r, l r) (∑ r, u r)).measurableSet.compl]
    refine measure_mono_null (fun x hx ↦ ?_) hQS
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, aggCoordMap_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, mem_Icc, mem_univ_pi] at hx ⊢
    rintro ⟨h1, h2⟩
    exact hx ⟨h1, Finset.sum_le_sum fun r _ ↦ (h2 r).1, Finset.sum_le_sum fun r _ ↦ (h2 r).2⟩
  have hB_prob : IsProbabilityMeasure (finiteProbMeasure ξ b) :=
    isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec
  have hW_map : TauCeti.wassersteinEDist 1
      (finiteProbMeasure (aggCoordMap ∘ ξ) b) (Q.map aggCoordMap) ≤ ENNReal.ofReal ρ := by
    rw [← map_finiteProbMeasure ξ b measurable_aggCoordMap]
    exact (TauCeti.wassersteinEDist_map_le_mul measurable_edist measurable_aggCoordMap
      lipschitzWith_aggCoordMap _ _).trans (by simpa using hW)
  exact ⟨hρ0, (Measure.isProbabilityMeasure_map_iff measurable_aggCoordMap.aemeasurable).2 hQ_prob,
    hsupp, finiteProbMeasure (aggCoordMap ∘ ξ) b, ⟨b, hb, rfl⟩, hW_map⟩

/-- **Aggregate minimum transportation budget domination**: for `0 < N`, `0 < α ≤ 1`, and `∀ r, l
r ≤ u r`, the minimum transport budget of the aggregated samples is at most that of the vector
samples. -/
theorem minTransportBudget_aggCoordMap_le
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Fintype ι] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (zStar : Z) {l u : ι → ℝ} (hl : ∀ r, l r ≤ u r)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) : minTransportBudget α (aggCoordMap ∘ ξ)
        {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)} ≤ minTransportBudget α ξ
        {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let S_vec : Set (VecPt Z ι) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)}
  have hE_ne : {r : ℝ | 0 ≤ r ∧ ∃ B ∈ empiricalTrimmingSet α ξ, ∃ Q : Measure (VecPt Z ι),
      IsProbabilityMeasure Q ∧ Q S_vecᶜ = 0 ∧ TauCeti.wassersteinEDist 1 B Q ≤
        ENNReal.ofReal r}.Nonempty := by
    let B : Measure (VecPt Z ι) := (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure _)
    have hB_mem : B ∈ empiricalTrimmingSet α ξ :=
      empiricalFiniteMeasure_mem_empiricalTrimmingSet hN hα0 hα1 ξ
    let y₀ : VecPt Z ι := WithLp.toLp 1 (zStar, WithLp.toLp 1 l)
    have hy₀ : y₀ ∈ S_vec := by refine ⟨rfl, fun r _ ↦ ?_⟩; dsimp only [y₀]; simp [hl r]
    have hQ_supp : Measure.dirac y₀ S_vecᶜ = 0 := by
      rw [Measure.dirac_apply' _ (isClosed_vecBoxSupport zStar l u).measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy₀)]
    have hW_ne_top : TauCeti.wassersteinEDist 1 B (Measure.dirac y₀) ≠ ⊤ := by
      have hB_fin : TauCeti.HasFiniteMoment 1 B := by
        obtain ⟨b, hb, hBeq⟩ := hB_mem; rw [hBeq]
        exact hb.isWeightVec.hasFiniteMoment_finiteProbMeasure ξ 1
      have := isProbabilityMeasure_of_mem_empiricalTrimmingSet hB_mem
      exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hB_fin).mp (TauCeti.hasFiniteMoment_dirac 1 y₀)
    exact ⟨(TauCeti.wassersteinEDist 1 B (Measure.dirac y₀)).toReal, ENNReal.toReal_nonneg, B,
      hB_mem, Measure.dirac y₀, inferInstance, hQ_supp, by rw [ENNReal.ofReal_toReal hW_ne_top]⟩
  refine le_csInf hE_ne fun r ⟨hr0, B, hB, Q, hQ_prob, hQS, hW⟩ ↦ ?_
  obtain ⟨_, hQ'_prob, hQ'S, B', hB', hW'⟩ :=
    map_aggCoordMap_mem_trimmingsWassersteinBall α zStar l u ξ r ⟨hr0, hQ_prob, hQS, B, hB, hW⟩
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr0, B', hB', Q.map aggCoordMap, hQ'_prob, hQ'S, hW'⟩

/-- **Aggregate worst-case expectation comparison**: whenever the vector ambiguity set is nonempty
and `h : ℝ → ℝ` is Borel measurable and bounded on `[∑ r, l r, ∑ r, u r]`, the worst-case
expectation of `h (∑ r, ω r)` over the vector ambiguity ball is at most the worst-case expectation
of `h Ω` over the aggregate ambiguity ball. -/
theorem sSup_integral_aggCoordMap_le
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Fintype ι] {N : ℕ} (α : ℝ) (zStar : Z) (l u : ι → ℝ)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (ρ : ℝ)
    (hne : (trimmingsWassersteinBall α {x | x.fst = zStar ∧
      WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} ξ ρ).Nonempty)
    {h : ℝ → ℝ} (hm : Measurable h)
    {C : ℝ} (hbdd : ∀ Ω ∈ Set.Icc (∑ r, l r) (∑ r, u r), |h Ω| ≤ C) :
    sSup ((fun Q ↦ ∫ x, h (∑ r, x.snd r) ∂Q) '' trimmingsWassersteinBall α
        {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} ξ ρ) ≤
      sSup ((fun Q' ↦ ∫ y, h y.snd ∂Q') '' trimmingsWassersteinBall α
        {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)} (aggCoordMap ∘ ξ) ρ) := by
  let S_agg : Set (AggPt Z) := {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)}
  have hbdd_rhs : BddAbove ((fun Q' ↦ ∫ y, h y.snd ∂Q') ''
      trimmingsWassersteinBall α S_agg (aggCoordMap ∘ ξ) ρ) := by
    refine ⟨C, ?_⟩; rintro _ ⟨Q', ⟨_, _, hQ'S, _⟩, rfl⟩
    have hsm : Measurable (fun y : AggPt Z ↦ h y.snd) :=
      hm.comp (measurable_snd.comp (WithLp.measurable_ofLp 1 _))
    have hint : Integrable (fun y : AggPt Z ↦ h y.snd) Q' := Integrable.of_bound
      hsm.aestronglyMeasurable C (by
        filter_upwards [mem_ae_iff.mpr hQ'S] with y hy
        simpa [Real.norm_eq_abs] using hbdd y.snd hy.2)
    have hae : (fun y : AggPt Z ↦ h y.snd) ≤ᵐ[Q'] fun _ ↦ C := by
      filter_upwards [mem_ae_iff.mpr hQ'S] with y hy; exact (le_abs_self _).trans (hbdd y.snd hy.2)
    simpa using integral_mono_ae hint (integrable_const C) hae
  refine csSup_le (hne.image _) ?_; rintro _ ⟨Q, hQ, rfl⟩; dsimp only
  have hQ_map := map_aggCoordMap_mem_trimmingsWassersteinBall α zStar l u ξ ρ hQ
  have hsm : AEStronglyMeasurable (fun y : AggPt Z ↦ h y.snd) (Q.map aggCoordMap) :=
    (hm.comp (measurable_snd.comp (WithLp.measurable_ofLp 1 _))).aestronglyMeasurable
  rw [show ∫ x, h (∑ r, x.snd r) ∂Q = ∫ y, h y.snd ∂(Q.map aggCoordMap) from by
    rw [integral_map measurable_aggCoordMap.aemeasurable hsm]; rfl]
  exact le_csSup hbdd_rhs ⟨Q.map aggCoordMap, hQ_map, rfl⟩

private lemma infDist_vecBoxSupport_eq {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι]
    (zStar : Z) {l u : ι → ℝ} (hl : ∀ r, l r ≤ u r) (x : VecPt Z ι) : Metric.infDist x
        {y | y.fst = zStar ∧ WithLp.ofLp y.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} =
      dist x.fst zStar + ∑ r : ι, |max (l r) (min (x.snd r) (u r)) - x.snd r| := by
  let xProj : VecPt Z ι :=
    WithLp.toLp 1 (zStar, WithLp.toLp 1 fun r ↦ max (l r) (min (x.snd r) (u r)))
  have hxProj_mem : xProj ∈ {y : VecPt Z ι | y.fst = zStar ∧
      WithLp.ofLp y.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} :=
    ⟨rfl, fun r _ ↦ ⟨le_max_left _ _, max_le (hl r) (min_le_right _ _)⟩⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hxProj_mem).trans_eq ?_; dsimp only [xProj]
    simp only [prod_dist_eq_add_L1, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.dist_eq_of_L1,
      Real.dist_eq]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ abs_sub_comm _ _
  · refine (Metric.le_infDist ⟨xProj, hxProj_mem⟩).mpr fun y hy ↦ ?_
    rw [prod_dist_eq_add_L1, hy.1, PiLp.dist_eq_of_L1]
    exact add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ by
      rw [Real.dist_eq, abs_sub_comm (x.snd r)]
      exact abs_clamp_sub_le (hl r) (hy.2 r (mem_univ r)))

private lemma infDist_aggIntervalSupport_eq {Z : Type*} [PseudoMetricSpace Z]
    (zStar : Z) {L U : ℝ} (hLU : L ≤ U) (y : AggPt Z) :
    Metric.infDist y {w | w.fst = zStar ∧ w.snd ∈ Set.Icc L U} =
      dist y.fst zStar + |max L (min y.snd U) - y.snd| := by
  let yProj : AggPt Z := WithLp.toLp 1 (zStar, max L (min y.snd U))
  have hyProj_mem : yProj ∈ {w : AggPt Z | w.fst = zStar ∧ w.snd ∈ Set.Icc L U} :=
    ⟨rfl, le_max_left _ _, max_le hLU (min_le_right _ _)⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hyProj_mem).trans_eq ?_; dsimp only [yProj]
    simp only [prod_dist_eq_add_L1, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, abs_sub_comm]
  · refine (Metric.le_infDist ⟨yProj, hyProj_mem⟩).mpr fun w hw ↦ ?_
    rw [prod_dist_eq_add_L1, hw.1, Real.dist_eq, abs_sub_comm y.snd]
    exact add_le_add le_rfl (abs_clamp_sub_le hLU hw.2)

private lemma infDist_aggCoordMap_eq_of_aligned {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι]
    (zStar : Z) {l u : ι → ℝ} (hl : ∀ r, l r ≤ u r) {x : VecPt Z ι}
    (halign : (WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∨
      (∀ r, x.snd r ≤ l r) ∨ (∀ r, u r ≤ x.snd r)) :
    Metric.infDist (aggCoordMap x) {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)} =
      Metric.infDist x
        {y | y.fst = zStar ∧ WithLp.ofLp y.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} := by
  have hLU : ∑ r, l r ≤ ∑ r, u r := Finset.sum_le_sum fun r _ ↦ hl r
  rw [infDist_aggIntervalSupport_eq zStar hLU, infDist_vecBoxSupport_eq zStar hl]
  simp only [aggCoordMap_apply, WithLp.toLp_fst, WithLp.toLp_snd]; congr 1
  rcases halign with hbox | hlo | hhi
  · have hmem : ∑ r, x.snd r ∈ Set.Icc (∑ r, l r) (∑ r, u r) :=
      ⟨Finset.sum_le_sum fun r _ ↦ (hbox r (mem_univ r)).1,
        Finset.sum_le_sum fun r _ ↦ (hbox r (mem_univ r)).2⟩
    rw [min_eq_left hmem.2, max_eq_right hmem.1, sub_self, abs_zero]; symm
    exact Finset.sum_eq_zero fun r _ ↦ by
      have hr := hbox r (mem_univ r); rw [mem_Icc] at hr
      rw [min_eq_left hr.2, max_eq_right hr.1, sub_self, abs_zero]
  · have hsum_le : ∑ r, x.snd r ≤ ∑ r, l r := Finset.sum_le_sum fun r _ ↦ hlo r
    rw [min_eq_left (hsum_le.trans hLU), max_eq_left hsum_le,
      abs_of_nonneg (sub_nonneg.mpr hsum_le)]; symm; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [min_eq_left ((hlo r).trans (hl r)), max_eq_left (hlo r),
        abs_of_nonneg (sub_nonneg.mpr (hlo r))]
  · have hsum_ge : ∑ r, u r ≤ ∑ r, x.snd r := Finset.sum_le_sum fun r _ ↦ hhi r
    rw [min_eq_right hsum_ge, max_eq_right hLU, abs_of_nonpos (sub_nonpos.mpr hsum_ge), neg_sub]
    symm; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [min_eq_right (hhi r), max_eq_right (hl r),
        abs_of_nonpos (sub_nonpos.mpr (hhi r)), neg_sub]

/-- **Boundary-alignment minimum transportation budget equality**: when every sample `ξ i` either
lies in the box or violates all coordinate bounds in the same direction, aggregation preserves the
minimum transportation budget exactly. -/
theorem minTransportBudget_aggCoordMap_eq_of_aligned
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype ι] {N : ℕ} (α : ℝ) (zStar : Z) {l u : ι → ℝ} (hl : ∀ r, l r ≤ u r)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))
    (halign : ∀ i, (WithLp.ofLp (ξ i).snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∨
      (∀ r, (ξ i).snd r ≤ l r) ∨ (∀ r, u r ≤ (ξ i).snd r)) :
    minTransportBudget α (aggCoordMap ∘ ξ)
        {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)} = minTransportBudget α ξ
        {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} := by
  let S_vec : Set (VecPt Z ι) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)}
  let S_agg : Set (AggPt Z) := {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)}
  by_cases hdom : 0 < N ∧ 0 < α ∧ α ≤ 1
  · obtain ⟨hN, hα0, hα1⟩ := hdom
    have hS_vec_ne : S_vec.Nonempty :=
      ⟨WithLp.toLp 1 (zStar, WithLp.toLp 1 l), rfl, fun r _ ↦ ⟨le_rfl, hl r⟩⟩
    have hS_agg_ne : S_agg.Nonempty :=
      ⟨WithLp.toLp 1 (zStar, ∑ r, l r), rfl, le_rfl, Finset.sum_le_sum fun r _ ↦ hl r⟩
    change minTransportBudget α (aggCoordMap ∘ ξ) S_agg = minTransportBudget α ξ S_vec
    rw [minTransportBudget_eq_formula hN hα0 hα1 (aggCoordMap ∘ ξ) hS_agg_ne
        (isClosed_aggIntervalSupport zStar (∑ r, l r) (∑ r, u r)).measurableSet,
      minTransportBudget_eq_formula hN hα0 hα1 ξ hS_vec_ne
        (isClosed_vecBoxSupport zStar l u).measurableSet]
    have hdist_eq : (fun i ↦ Metric.infDist ((aggCoordMap ∘ ξ) i) S_agg) =
        fun i ↦ Metric.infDist (ξ i) S_vec :=
      funext fun i ↦ infDist_aggCoordMap_eq_of_aligned zStar hl (halign i)
    rw [minTransportBudgetFormula_def, minTransportBudgetFormula_def, hdist_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hdist_eq _]
  · simp [minTransportBudget_def,
      show ∀ B, B ∉ empiricalTrimmingSet α ξ from fun B ⟨b, hb, _⟩ ↦ hdom hb.domain_pos_le,
      show ∀ B, B ∉ empiricalTrimmingSet α (aggCoordMap ∘ ξ) from
        fun B ⟨b, hb, _⟩ ↦ hdom hb.domain_pos_le]

private noncomputable def coordLiftBox {ι : Type*} [Fintype ι] (l u w0 : ι → ℝ) (Ω : ℝ) :
    PiLp 1 (fun _ : ι ↦ ℝ) :=
  let L := ∑ r, l r; let U := ∑ r, u r; let W0 := ∑ r, w0 r
  let tPos := if W0 < U then max (Ω - W0) 0 / (U - W0) else 0
  let tNeg := if L < W0 then max (W0 - Ω) 0 / (W0 - L) else 0
  WithLp.toLp 1 fun r ↦ w0 r + tPos * (u r - w0 r) + tNeg * (l r - w0 r)

private noncomputable def coordLift {ι : Type*} [Fintype ι] (l u w0 : ι → ℝ) (Ω : ℝ) :
    PiLp 1 (fun _ : ι ↦ ℝ) :=
  let L := ∑ r, l r; let U := ∑ r, u r
  if L = U then WithLp.toLp 1 l
  else if ∀ r, w0 r ∈ Set.Icc (l r) (u r) then coordLiftBox l u w0 Ω
  else WithLp.toLp 1 fun r ↦ ((U - Ω) / (U - L)) * l r + ((Ω - L) / (U - L)) * u r

private lemma continuous_coordLift {ι : Type*} [Fintype ι] (l u w0 : ι → ℝ) :
    Continuous (coordLift l u w0) := by classical
  by_cases hLU : ∑ r, l r = ∑ r, u r
  · rw [show coordLift l u w0 = fun _ ↦ WithLp.toLp 1 l from
      funext fun _ ↦ by simp only [coordLift, eq_true hLU, ↓reduceIte]]; exact continuous_const
  · by_cases hbox : ∀ r, w0 r ∈ Set.Icc (l r) (u r)
    · rw [show coordLift l u w0 = coordLiftBox l u w0 from
        funext fun _ ↦ by simp only [coordLift, eq_false hLU, eq_true hbox, ↓reduceIte]]
      unfold coordLiftBox
      by_cases hWU : ∑ r, w0 r < ∑ r, u r <;> by_cases hLW : ∑ r, l r < ∑ r, w0 r <;>
        simp only [hWU, hLW, ↓reduceIte] <;>
        exact (PiLp.continuous_toLp 1 _).comp (continuous_pi fun _ ↦ by fun_prop)
    · rw [show coordLift l u w0 = fun Ω ↦ WithLp.toLp 1 fun r ↦
          ((∑ r, u r - Ω) / (∑ r, u r - ∑ r, l r)) * l r +
          ((Ω - ∑ r, l r) / (∑ r, u r - ∑ r, l r)) * u r from
        funext fun _ ↦ by simp only [coordLift, eq_false hLU, eq_false hbox, ↓reduceIte]]
      exact (PiLp.continuous_toLp 1 _).comp (continuous_pi fun _ ↦ by fun_prop)

private lemma coordLiftBox_spec {ι : Type*} [Fintype ι] {l u w0 : ι → ℝ}
    (hbox : ∀ r, w0 r ∈ Set.Icc (l r) (u r)) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (∑ r, l r) (∑ r, u r)) :
    (WithLp.ofLp (coordLiftBox l u w0 Ω) ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∧
      ∑ r, coordLiftBox l u w0 Ω r = Ω ∧
      dist (coordLiftBox l u w0 Ω) (WithLp.toLp 1 w0) = |Ω - ∑ r, w0 r| := by
  dsimp only [coordLiftBox]
  set tPos := if ∑ r, w0 r < ∑ r, u r then max (Ω - ∑ r, w0 r) 0 / (∑ r, u r - ∑ r, w0 r) else 0
  set tNeg := if ∑ r, l r < ∑ r, w0 r then max (∑ r, w0 r - Ω) 0 / (∑ r, w0 r - ∑ r, l r) else 0
  have h01 : ∀ {a d : ℝ}, a ≤ d → 0 ≤ d → max a 0 / d ∈ Set.Icc (0 : ℝ) 1 := fun {a d} had hd ↦ by
    rcases eq_or_lt_of_le hd with rfl | hp; · simp
    · exact ⟨div_nonneg (le_max_right _ _) hp.le, (div_le_one hp).mpr (max_le had hp.le)⟩
  have htPos_01 : tPos ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [tPos]; split_ifs with h
    · exact h01 (sub_le_sub_right hΩ.2 _) (sub_pos.mpr h).le
    · exact ⟨le_rfl, zero_le_one⟩
  have htNeg_01 : tNeg ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [tNeg]; split_ifs with h
    · exact h01 (sub_le_sub_left hΩ.1 _) (sub_pos.mpr h).le
    · exact ⟨le_rfl, zero_le_one⟩
  have hLW0 : ∑ r, l r ≤ ∑ r, w0 r := Finset.sum_le_sum fun r _ ↦ (hbox r).1
  have hW0U : ∑ r, w0 r ≤ ∑ r, u r := Finset.sum_le_sum fun r _ ↦ (hbox r).2
  rcases le_total (∑ r, w0 r) Ω with hle | hge
  · have htNeg0 : tNeg = 0 := by dsimp only [tNeg]; split_ifs <;> simp [sub_nonpos.mpr hle]
    have hpos_mul : tPos * (∑ r, u r - ∑ r, w0 r) = Ω - ∑ r, w0 r := by
      dsimp only [tPos]; split_ifs with hWU
      · rw [max_eq_left (sub_nonneg.mpr hle), div_mul_cancel₀ _ (sub_pos.mpr hWU).ne']
      · linarith [le_antisymm hW0U (not_lt.mp hWU), hΩ.2]
    refine ⟨fun r _ ↦ ?_, ?_, ?_⟩
    · simp only [htNeg0, zero_mul, add_zero, mem_Icc]
      exact ⟨by linarith [mul_nonneg htPos_01.1 (sub_nonneg.mpr (hbox r).2), (hbox r).1],
        by linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hbox r).2) htPos_01.2]⟩
    · simp only [htNeg0, zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]; linarith
    · have hterm : ∀ r, |w0 r + tPos * (u r - w0 r) + tNeg * (l r - w0 r) - w0 r| =
          tPos * (u r - w0 r) := fun r ↦ by
        rw [htNeg0, zero_mul, add_zero, add_sub_cancel_left]
        exact abs_of_nonneg (mul_nonneg htPos_01.1 (sub_nonneg.mpr (hbox r).2))
      rw [PiLp.dist_eq_of_L1]; simp only [Real.dist_eq, hterm, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hpos_mul]; exact (abs_of_nonneg (sub_nonneg.mpr hle)).symm
  · have htPos0 : tPos = 0 := by dsimp only [tPos]; split_ifs <;> simp [sub_nonpos.mpr hge]
    have hneg_mul : tNeg * (∑ r, w0 r - ∑ r, l r) = ∑ r, w0 r - Ω := by
      dsimp only [tNeg]; split_ifs with hLW
      · rw [max_eq_left (sub_nonneg.mpr hge), div_mul_cancel₀ _ (sub_pos.mpr hLW).ne']
      · linarith [le_antisymm (not_lt.mp hLW) hLW0, hΩ.1]
    refine ⟨fun r _ ↦ ?_, ?_, ?_⟩
    · simp only [htPos0, zero_mul, add_zero, mem_Icc]
      exact ⟨by linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hbox r).1) htNeg_01.2],
        by linarith [mul_nonneg htNeg_01.1 (sub_nonneg.mpr (hbox r).1), (hbox r).2]⟩
    · simp only [htPos0, zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]; linarith
    · have hterm : ∀ r, |w0 r + tPos * (u r - w0 r) + tNeg * (l r - w0 r) - w0 r| =
          tNeg * (w0 r - l r) := fun r ↦ by
        rw [htPos0, zero_mul, add_zero, add_sub_cancel_left, abs_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos htNeg_01.1 (sub_nonpos.mpr (hbox r).1))]; ring
      rw [PiLp.dist_eq_of_L1]; simp only [Real.dist_eq, hterm, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hneg_mul]; rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]

private lemma coordLift_spec {ι : Type*} [Fintype ι] {l u w0 : ι → ℝ} (hl : ∀ r, l r ≤ u r)
    (halign : (w0 ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∨ (∀ r, w0 r ≤ l r) ∨
      (∀ r, u r ≤ w0 r)) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc (∑ r, l r) (∑ r, u r)) :
    (WithLp.ofLp (coordLift l u w0 Ω) ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∧
      ∑ r, coordLift l u w0 Ω r = Ω ∧ dist (coordLift l u w0 Ω) (WithLp.toLp 1 w0) =
        |Ω - ∑ r, w0 r| := by classical
  have hLU : ∑ r, l r ≤ ∑ r, u r := Finset.sum_le_sum fun r _ ↦ hl r
  rcases eq_or_lt_of_le hLU with hEq | hLt
  · have hΩ_eq : Ω = ∑ r, l r := le_antisymm (hΩ.2.trans_eq hEq.symm) hΩ.1
    have hlu_eq : ∀ r, l r = u r := fun r ↦ by
      have h0 : ∑ s : ι, (u s - l s) = 0 := by rw [Finset.sum_sub_distrib, hEq, sub_self]
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sub_nonneg.mpr (hl s)).mp h0 r
        (Finset.mem_univ r)]
    rw [show coordLift l u w0 Ω = WithLp.toLp 1 l by simp only [coordLift, eq_true hEq, ↓reduceIte]]
    refine ⟨fun r _ ↦ ⟨le_rfl, hl r⟩, by simp [hΩ_eq], ?_⟩
    rw [PiLp.dist_eq_of_L1]; simp only [Real.dist_eq]
    rcases halign with hbox | hlo | hhi
    · simp [fun r ↦ show w0 r = l r from by
        have hr := hbox r (mem_univ r); rw [mem_Icc] at hr; linarith [hlu_eq r], hΩ_eq]
    · have hW0 : ∑ r, w0 r ≤ ∑ r, l r := Finset.sum_le_sum fun r _ ↦ hlo r
      rw [Finset.sum_congr rfl fun r _ ↦ abs_of_nonneg (sub_nonneg.mpr (hlo r)),
        Finset.sum_sub_distrib, hΩ_eq, abs_of_nonneg (sub_nonneg.mpr hW0)]
    · have hW0 : ∑ r, u r ≤ ∑ r, w0 r := Finset.sum_le_sum fun r _ ↦ hhi r
      rw [Finset.sum_congr rfl fun r _ ↦ by
        rw [hlu_eq r, abs_of_nonpos (sub_nonpos.mpr (hhi r)), neg_sub],
        Finset.sum_sub_distrib, hΩ_eq, hEq, abs_of_nonpos (sub_nonpos.mpr hW0), neg_sub]
  · have hUL_pos : 0 < ∑ r, u r - ∑ r, l r := sub_pos.mpr hLt
    by_cases hbox : ∀ r, w0 r ∈ Set.Icc (l r) (u r)
    · rw [show coordLift l u w0 Ω = coordLiftBox l u w0 Ω by
        simp only [coordLift, eq_false hLt.ne, eq_true hbox, ↓reduceIte]]
      exact coordLiftBox_spec hbox hΩ
    · have hside := halign.resolve_left (fun h ↦ hbox fun r ↦ h r (mem_univ r))
      set s := (∑ r, u r - Ω) / (∑ r, u r - ∑ r, l r)
      set t := (Ω - ∑ r, l r) / (∑ r, u r - ∑ r, l r)
      rw [show coordLift l u w0 Ω = WithLp.toLp 1 fun r ↦ s * l r + t * u r by
        simp only [coordLift, eq_false hLt.ne, eq_false hbox, ↓reduceIte, s, t]]
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hΩ.2) hUL_pos.le
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hΩ.1) hUL_pos.le
      have hst : s + t = 1 := by dsimp [s, t]; field_simp [hUL_pos.ne']; ring
      have hsum_Ω : s * ∑ r, l r + t * ∑ r, u r = Ω := by
        dsimp [s, t]; field_simp [hUL_pos.ne']; ring
      have hcoord_box : ∀ r, s * l r + t * u r ∈ Set.Icc (l r) (u r) := fun r ↦
        ⟨by linarith [mul_le_mul_of_nonneg_left (hl r) ht0,
            show s * l r + t * l r = l r by rw [← add_mul, hst, one_mul]],
          by linarith [mul_le_mul_of_nonneg_left (hl r) hs0,
            show s * u r + t * u r = u r by rw [← add_mul, hst, one_mul]]⟩
      have hcoord_sum : ∑ r, (WithLp.toLp 1 fun r ↦ s * l r + t * u r) r = Ω := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; exact hsum_Ω
      refine ⟨fun r _ ↦ hcoord_box r, hcoord_sum, ?_⟩
      rw [PiLp.dist_eq_of_L1]; simp only [Real.dist_eq]
      rcases hside with hlo | hhi
      · have hW0 : ∑ r, w0 r ≤ Ω := (Finset.sum_le_sum fun r _ ↦ hlo r).trans hΩ.1
        rw [Finset.sum_congr rfl fun r _ ↦ abs_of_nonneg (sub_nonneg.mpr
          ((hlo r).trans (hcoord_box r).1)), Finset.sum_sub_distrib, hcoord_sum,
          abs_of_nonneg (sub_nonneg.mpr hW0)]
      · have hW0 : Ω ≤ ∑ r, w0 r := hΩ.2.trans (Finset.sum_le_sum fun r _ ↦ hhi r)
        rw [Finset.sum_congr rfl fun r _ ↦ by
          rw [abs_of_nonpos (sub_nonpos.mpr ((hcoord_box r).2.trans (hhi r))), neg_sub],
          Finset.sum_sub_distrib, hcoord_sum, abs_of_nonpos (sub_nonpos.mpr hW0), neg_sub]

private lemma split_coupling_over_samples {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] {N : ℕ} (ξ : Fin N → Ξ) {b : Fin N → ℝ} (hb : IsWeightVec b)
    {Q : Measure Ξ} {π : Measure (Ξ × Ξ)} (hπ : TauCeti.IsCoupling π (finiteProbMeasure ξ b) Q) :
    ∃ π_comp : Fin N → Measure (Ξ × Ξ), (∑ i, π_comp i = π) ∧
      (∀ i, π_comp i Set.univ = ENNReal.ofReal (b i)) ∧
      (∀ i, π_comp i ({ξ i}ᶜ ×ˢ Set.univ) = 0) := by classical
  let SX : Ξ → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ ξ i = a), b i
  have hSX_nonneg : ∀ a, 0 ≤ SX a := fun a ↦ Finset.sum_nonneg fun i _ ↦ hb.nonneg i
  have hSX_ge : ∀ i, b i ≤ SX (ξ i) := fun i ↦ Finset.single_le_sum (fun j _ ↦ hb.nonneg j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  let π_comp : Fin N → Measure (Ξ × Ξ) := fun i ↦
    ENNReal.ofReal (b i / SX (ξ i)) • (π.restrict ({ξ i} ×ˢ Set.univ))
  have hm_prod : ∀ a : Ξ, MeasurableSet ({a} ×ˢ (Set.univ : Set Ξ)) := fun a ↦
    (measurableSet_singleton a).prod MeasurableSet.univ
  have hfst_a : ∀ a : Ξ, π ({a} ×ˢ Set.univ) = ENNReal.ofReal (SX a) := fun a ↦ by
    rw [hπ.measure_prod_univ (measurableSet_singleton a),
      finiteProbMeasure_apply_of_measurableSingletonClass,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hb.nonneg i, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : ξ i = a <;> simp [h]
  have hfib_sum : ∀ a ∈ Finset.univ.image ξ,
      ∑ i ∈ Finset.univ.filter (fun i ↦ ξ i = a), π_comp i = π.restrict ({a} ×ˢ Set.univ) := by
    intro a _; rw [show ∑ i ∈ Finset.univ.filter (fun i ↦ ξ i = a), π_comp i =
        (∑ i ∈ Finset.univ.filter (fun i ↦ ξ i = a), ENNReal.ofReal (b i / SX a)) •
          π.restrict ({a} ×ˢ Set.univ) from by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [π_comp, (Finset.mem_filter.mp hi).2]]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hb.nonneg i) (hSX_nonneg a),
      ← Finset.sum_div]
    by_cases hSX0 : SX a = 0
    · simp [Measure.restrict_eq_zero.mpr (by rw [hfst_a a, hSX0, ENNReal.ofReal_zero])]
    · rw [div_self hSX0, ENNReal.ofReal_one, one_smul]
  refine ⟨π_comp, Measure.ext fun s hs ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have himg_null : π (((Finset.univ.image ξ : Finset Ξ) : Set Ξ) ×ˢ Set.univ)ᶜ = 0 := by
      rw [show (((Finset.univ.image ξ : Finset Ξ) : Set Ξ) ×ˢ (Set.univ : Set Ξ))ᶜ =
          ((Finset.univ.image ξ : Finset Ξ) : Set Ξ)ᶜ ×ˢ Set.univ from by ext ⟨x, y⟩; simp,
        hπ.measure_prod_univ (Finset.univ.image ξ).measurableSet.compl,
        finiteProbMeasure_apply_of_measurableSingletonClass]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator_of_notMem]
    have hdisj : Set.PairwiseDisjoint (Finset.univ.image ξ : Set Ξ)
        (fun a ↦ s ∩ ({a} ×ˢ Set.univ : Set (Ξ × Ξ))) := fun a _ b _ hab ↦ by
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, _⟩ ⟨_, hxa, _⟩ ⟨_, hxb, _⟩; exact hab (hxa.symm.trans hxb)
    have hunion : (⋃ a ∈ Finset.univ.image ξ, s ∩ ({a} ×ˢ Set.univ : Set (Ξ × Ξ))) =
        s ∩ (((Finset.univ.image ξ : Finset Ξ) : Set Ξ) ×ˢ Set.univ) := by
      ext ⟨x, y⟩; simp [and_left_comm, eq_comm]
    calc (∑ i, π_comp i) s = ∑ i, π_comp i s := finset_sum_measure_apply _ π_comp s
      _ = ∑ a ∈ Finset.univ.image ξ, ∑ i ∈ Finset.univ.filter (fun i ↦ ξ i = a), π_comp i s :=
          (Finset.sum_fiberwise_of_maps_to (g := ξ) (t := Finset.univ.image ξ)
            (fun i _ ↦ Finset.mem_image_of_mem ξ (Finset.mem_univ i))
            (f := fun i ↦ π_comp i s)).symm
      _ = ∑ a ∈ Finset.univ.image ξ, π (s ∩ ({a} ×ˢ Set.univ)) := Finset.sum_congr rfl fun a ha ↦
          by rw [← finset_sum_measure_apply, hfib_sum a ha, Measure.restrict_apply hs]
      _ = π s := by
          rw [← measure_biUnion_finset hdisj fun a _ ↦ hs.inter (hm_prod a), hunion,
            ← Measure.restrict_apply hs,
            Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr himg_null)]
  · simp only [π_comp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply' (hm_prod (ξ i)), Set.univ_inter, hfst_a (ξ i)]
    by_cases hSX0 : SX (ξ i) = 0
    · simp [le_antisymm (hSX0 ▸ hSX_ge i) (hb.nonneg i), hSX0]
    · rw [← ENNReal.ofReal_mul (div_nonneg (hb.nonneg i) (hSX_nonneg _)), div_mul_cancel₀ _ hSX0]
  · simp only [π_comp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply' (hm_prod (ξ i))]
    rw [show ({ξ i}ᶜ ×ˢ (Set.univ : Set Ξ)) ∩ ({ξ i} ×ˢ Set.univ) = ∅ by ext ⟨x, y⟩; simp,
      measure_empty, mul_zero]

private lemma exists_lift_coupling_approx {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] [Fintype ι] {N : ℕ} {α : ℝ} (zStar : Z)
    {l u : ι → ℝ} (hl : ∀ r, l r ≤ u r) (ξ : Fin N → VecPt Z ι)
    (halign : ∀ i, (WithLp.ofLp (ξ i).snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∨
      (∀ r, (ξ i).snd r ≤ l r) ∨ (∀ r, u r ≤ (ξ i).snd r))
    {b : Fin N → ℝ} (hb : IsEmpiricalTrimmingWeights α b)
    {Q' : Measure (AggPt Z)}
    (hQ'S : Q' {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)}ᶜ = 0)
    {ρ : ℝ} (hW : TauCeti.wassersteinEDist 1 (finiteProbMeasure (aggCoordMap ∘ ξ) b) Q' ≤
      ENNReal.ofReal ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Q : Measure (VecPt Z ι)) (π : Measure (VecPt Z ι × VecPt Z ι)), IsProbabilityMeasure Q ∧
      Q {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)}ᶜ = 0 ∧
      Q.map aggCoordMap = Q' ∧ TauCeti.IsCoupling π (finiteProbMeasure ξ b) Q ∧ π (Set.range ξ ×ˢ
        {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)})ᶜ = 0 ∧
      ∫⁻ p, edist p.1 p.2 ∂π ≤ ENNReal.ofReal (max ρ 0 + ε) := by classical
  let S_vec : Set (VecPt Z ι) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)}
  let S_agg : Set (AggPt Z) := {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)}
  obtain ⟨π', hπ', hπ'_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp (hW.trans_lt (by
    rw [show ENNReal.ofReal ρ = ENNReal.ofReal (max ρ 0) by
      rcases le_total 0 ρ with h | h <;> simp [h]]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)))
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hπ'_lt
  simp_rw [eNorm_eq_self] at hπ'_lt
  obtain ⟨π'_comp, hπ'_sum, hπ'_univ, hπ'_fst⟩ :=
    split_coupling_over_samples (aggCoordMap ∘ ξ) hb.isWeightVec hπ'
  let Q'_comp : Fin N → Measure (AggPt Z) := fun i ↦ (π'_comp i).map Prod.snd
  have hQ'_comp_fin : ∀ i, IsFiniteMeasure (Q'_comp i) := fun i ↦ by
    have : IsFiniteMeasure (π'_comp i) := ⟨by rw [hπ'_univ i]; exact ENNReal.ofReal_lt_top⟩
    dsimp [Q'_comp]; infer_instance
  have hQ'_comp_sum : ∑ i, Q'_comp i = Q' := by
    rw [← map_univ_sum_measure _ measurable_snd, hπ'_sum]; exact hπ'.snd_eq
  have hQ'_comp_univ : ∀ i, Q'_comp i Set.univ = ENNReal.ofReal (b i) := fun i ↦ by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, hπ'_univ i]
  have hQ'_comp_supp : ∀ i, Q'_comp i S_aggᶜ = 0 := fun i ↦ by
    have hle : Q'_comp i S_aggᶜ ≤ (∑ j, Q'_comp j) S_aggᶜ := by
      rw [finset_sum_measure_apply]; exact Finset.single_le_sum
        (f := fun j ↦ Q'_comp j S_aggᶜ) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    rw [hQ'_comp_sum, hQ'S] at hle; exact nonpos_iff_eq_zero.mp hle
  let Ψ : Fin N → AggPt Z → VecPt Z ι := fun i y ↦
    WithLp.toLp 1 (y.fst, coordLift l u (WithLp.ofLp (ξ i).snd) y.snd)
  have hΨ_meas : ∀ i, Measurable (Ψ i) := fun i ↦ ((WithLp.prod_continuous_toLp 1 Z _).comp
    ((WithLp.continuous_fst 1 Z ℝ).prodMk ((continuous_coordLift l u _).comp
      (WithLp.continuous_snd 1 Z ℝ)))).measurable
  have hΨ_mem : ∀ i y, y ∈ S_agg → Ψ i y ∈ S_vec :=
    fun i y hy ↦ ⟨hy.1, (coordLift_spec hl (halign i) hy.2).1⟩
  have hΨ_agg : ∀ i y, y ∈ S_agg → aggCoordMap (Ψ i y) = y := fun i y hy ↦ by
    apply (WithLp.equiv 1 _).injective; ext <;> [rfl; exact (coordLift_spec hl (halign i) hy.2).2.1]
  have hΨ_edist : ∀ i y, y ∈ S_agg → edist (ξ i) (Ψ i y) = edist (aggCoordMap (ξ i)) y :=
    fun i y hy ↦ by
      simp only [edist_dist]; congr 1; rw [prod_dist_eq_add_L1, prod_dist_eq_add_L1]
      simp only [aggCoordMap_apply, WithLp.toLp_fst, WithLp.toLp_snd, Ψ]; congr 1
      rw [dist_comm (ξ i).snd, (coordLift_spec hl (halign i) hy.2).2.2, Real.dist_eq, abs_sub_comm]
  let Q_comp : Fin N → Measure (VecPt Z ι) := fun i ↦ (Q'_comp i).map (Ψ i)
  let Q := ∑ i, Q_comp i; let π := ∑ i, (Measure.dirac (ξ i)).prod (Q_comp i)
  have hQ_comp_fin : ∀ i, IsFiniteMeasure (Q_comp i) := fun i ↦ by dsimp [Q_comp]; infer_instance
  have hQ_comp_univ : ∀ i, Q_comp i Set.univ = ENNReal.ofReal (b i) := fun i ↦ by
    rw [Measure.map_apply (hΨ_meas i) MeasurableSet.univ, Set.preimage_univ, hQ'_comp_univ i]
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [finset_sum_measure_apply]; simp_rw [hQ_comp_univ]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hb.nonneg i, hb.sum_eq_one, ENNReal.ofReal_one]⟩
  have hQS : Q S_vecᶜ = 0 := by
    rw [finset_sum_measure_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Measure.map_apply (hΨ_meas i) (isClosed_vecBoxSupport zStar l u).measurableSet.compl]
      exact measure_mono_null (t := S_aggᶜ) (fun y hy hyS ↦ hy (hΨ_mem i y hyS)) (hQ'_comp_supp i)
  have hQ_map : Q.map aggCoordMap = Q' := by
    rw [map_univ_sum_measure _ measurable_aggCoordMap]; calc
      _ = ∑ i, (Q'_comp i).map (aggCoordMap ∘ Ψ i) :=
          Finset.sum_congr rfl fun i _ ↦ Measure.map_map measurable_aggCoordMap (hΨ_meas i)
      _ = ∑ i, Q'_comp i := Finset.sum_congr rfl fun i _ ↦ by
          have hae : aggCoordMap ∘ Ψ i =ᵐ[Q'_comp i] id := by
            filter_upwards [mem_ae_iff.mpr (hQ'_comp_supp i)] with y hy; exact hΨ_agg i y hy
          rw [Measure.map_congr hae, Measure.map_id]
      _ = Q' := hQ'_comp_sum
  have hπ_coup : TauCeti.IsCoupling π (finiteProbMeasure ξ b) Q := by
    refine ⟨Measure.ext fun s hs ↦ ?_, Measure.ext fun s hs ↦ ?_⟩
    · rw [Measure.fst, Measure.map_apply measurable_fst hs, finset_sum_measure_apply,
        finiteProbMeasure_apply _ _ hs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; have := hQ_comp_fin i
      rw [show (Prod.fst : VecPt Z ι × VecPt Z ι → VecPt Z ι) ⁻¹' s = s ×ˢ Set.univ by
        ext ⟨x, y⟩; simp, Measure.prod_prod, hQ_comp_univ i, mul_comm, Measure.dirac_apply' _ hs]
    · rw [Measure.snd, Measure.map_apply measurable_snd hs, finset_sum_measure_apply,
        finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; have := hQ_comp_fin i
      rw [show (Prod.snd : VecPt Z ι × VecPt Z ι → VecPt Z ι) ⁻¹' s = Set.univ ×ˢ s by
        ext ⟨x, y⟩; simp, Measure.prod_prod, Measure.dirac_apply_of_mem (mem_univ _), one_mul]
  have hπ_supp : π (Set.range ξ ×ˢ S_vec)ᶜ = 0 := by
    have hsub : (Set.range ξ ×ˢ S_vec)ᶜ ⊆ ((Set.range ξ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ S_vecᶜ) := by
      rintro ⟨x, y⟩ h
      simpa only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_univ, true_and, and_true]
        using h
    refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq ?_))
    rw [hπ_coup.measure_prod_univ (Set.finite_range ξ).measurableSet.compl,
      hπ_coup.measure_univ_prod (isClosed_vecBoxSupport zStar l u).measurableSet.compl, hQS,
      add_zero, finiteProbMeasure_apply_of_measurableSingletonClass]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator_of_notMem]
  have hπ_cost : ∫⁻ p, edist p.1 p.2 ∂π ≤ ENNReal.ofReal (max ρ 0 + ε) := by
    rw [show ∫⁻ p, edist p.1 p.2 ∂π = ∫⁻ p, edist p.1 p.2 ∂π' from by
      rw [lintegral_finsetSum_measure]
      have hlhs : ∑ i : Fin N, ∫⁻ p, edist p.1 p.2 ∂(Measure.dirac (ξ i)).prod (Q_comp i) =
          ∑ i : Fin N, ∫⁻ y, edist (aggCoordMap (ξ i)) y ∂Q'_comp i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; have := hQ_comp_fin i
        rw [lintegral_prod _ measurable_edist.aemeasurable, lintegral_dirac]
        have hm1 : Measurable (fun y : VecPt Z ι ↦ edist (ξ i) y) :=
          measurable_edist.comp (measurable_const.prodMk measurable_id)
        dsimp only [Q_comp]; rw [lintegral_map hm1 (hΨ_meas i)]
        exact lintegral_congr_ae
          (by filter_upwards [mem_ae_iff.mpr (hQ'_comp_supp i)] with y hy; exact hΨ_edist i y hy)
      have hrhs : ∫⁻ p, edist p.1 p.2 ∂π' =
          ∑ i : Fin N, ∫⁻ y, edist (aggCoordMap (ξ i)) y ∂Q'_comp i := by
        calc _ = ∫⁻ p, edist p.1 p.2 ∂(∑ i, π'_comp i) := by rw [hπ'_sum]
          _ = ∑ i, ∫⁻ p, edist p.1 p.2 ∂π'_comp i := lintegral_finsetSum_measure _ _ _
          _ = ∑ i, ∫⁻ p, edist (aggCoordMap (ξ i)) p.2 ∂π'_comp i := Finset.sum_congr rfl fun i _ ↦
              lintegral_congr_ae (by
                have hae : ∀ᵐ p ∂π'_comp i, p.1 = aggCoordMap (ξ i) := mem_ae_iff.mpr
                  (measure_mono_null (t := {aggCoordMap (ξ i)}ᶜ ×ˢ Set.univ)
                    (fun p hp ↦ ⟨hp, Set.mem_univ p.2⟩) (hπ'_fst i))
                filter_upwards [hae] with p hp; rw [hp])
          _ = ∑ i, ∫⁻ y, edist (aggCoordMap (ξ i)) y ∂Q'_comp i := Finset.sum_congr rfl fun i _ ↦
              (lintegral_map (measurable_edist.comp (measurable_const.prodMk measurable_id))
                measurable_snd).symm
      rw [hlhs, hrhs]]
    exact hπ'_lt.le
  exact ⟨Q, π, hQ_prob, hQS, hQ_map, hπ_coup, hπ_supp, hπ_cost⟩

/-- **Boundary-alignment exact pushforward equality**: when every sample `ξ i` either lies in the
box or violates all coordinate bounds in the same direction, the pushforward under
`ChanceConstrained.aggCoordMap` maps the vector trimmings-based 1-Wasserstein ball surjectively
onto the univariate aggregate trimmings-based 1-Wasserstein ball. -/
theorem trimmingsWassersteinBall_agg_eq_map_of_aligned
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Fintype ι] {N : ℕ} (α : ℝ) (zStar : Z) {l u : ι → ℝ} (hl : ∀ r, l r ≤ u r)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (ρ : ℝ)
    (halign : ∀ i, (WithLp.ofLp (ξ i).snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∨
      (∀ r, (ξ i).snd r ≤ l r) ∨ (∀ r, u r ≤ (ξ i).snd r)) : trimmingsWassersteinBall α
        {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)} (aggCoordMap ∘ ξ) ρ =
      (·.map aggCoordMap) '' trimmingsWassersteinBall α
        {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} ξ ρ := by
  classical
  let S_vec : Set (VecPt Z ι) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)}
  refine Subset.antisymm ?_ ?_
  · rintro Q' ⟨hρ0, hQ'_prob, hQ'S, B', ⟨b, hb, rfl⟩, hW⟩
    have : IsProbabilityMeasure (finiteProbMeasure ξ b) :=
      isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec
    let K : Set (VecPt Z ι × VecPt Z ι) := Set.range ξ ×ˢ S_vec
    have hK : IsCompact K := (Set.finite_range ξ).isCompact.prod (isCompact_vecBoxSupport zStar l u)
    obtain ⟨R, hR⟩ := (show K.Nonempty from ⟨(ξ ⟨0, hb.domain_pos_le.1⟩,
      WithLp.toLp 1 (zStar, WithLp.toLp 1 l)), ⟨_, rfl⟩, rfl, fun r _ ↦ ⟨le_rfl, hl r⟩⟩) |>
      fun _ ↦ hK.exists_bound_of_continuousOn continuous_dist.continuousOn
    let R0 : ℝ := max R 0; have hR0 : 0 ≤ R0 := le_max_right _ _
    have hR_le : ∀ p ∈ K, dist p.1 p.2 ≤ R0 := fun p hp ↦
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hR p hp)).trans (le_max_left _ _)
    let d_bnd : BoundedContinuousFunction (VecPt Z ι × VecPt Z ι) ℝ :=
      { toFun := fun p ↦ min (dist p.1 p.2) R0
        continuous_toFun := continuous_dist.min continuous_const
        map_bounded' := ⟨R0, fun x y ↦ by
          rw [Real.dist_eq, abs_sub_le_iff]; constructor <;>
            linarith [le_min (dist_nonneg (x := x.1) (y := x.2)) hR0,
              le_min (dist_nonneg (x := y.1) (y := y.2)) hR0,
              min_le_right (dist x.1 x.2) R0, min_le_right (dist y.1 y.2) R0]⟩ }
    have hchoose : ∀ k : ℕ, ∃ π_k : Measure (VecPt Z ι × VecPt Z ι),
        IsProbabilityMeasure π_k ∧ π_k Kᶜ = 0 ∧ π_k.fst = finiteProbMeasure ξ b ∧
        (π_k.snd).map aggCoordMap = Q' ∧ ∫ p, d_bnd p ∂π_k ≤ max ρ 0 + ((k : ℝ) + 1)⁻¹ :=
      fun k ↦ by
        obtain ⟨Qk, πk, _, _, hQk_map, hπk_coup, hπk_supp, hπk_cost⟩ := exists_lift_coupling_approx
          zStar hl ξ halign hb hQ'S hW (((k : ℝ) + 1)⁻¹) (by positivity)
        have := hπk_coup.isProbabilityMeasure
        refine ⟨πk, this, hπk_supp, hπk_coup.fst_eq, hπk_coup.snd_eq ▸ hQk_map, ?_⟩
        have hlint_le : ∫⁻ p : VecPt Z ι × VecPt Z ι, ENNReal.ofReal (d_bnd p) ∂πk ≤
            ∫⁻ p : VecPt Z ι × VecPt Z ι, edist p.1 p.2 ∂πk := lintegral_mono fun p ↦ by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
        have hlint_le' := hlint_le.trans hπk_cost; rw [← ofReal_integral_eq_lintegral_ofReal
          (d_bnd.integrable _) (.of_forall fun p ↦ le_min dist_nonneg hR0),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlint_le'; exact hlint_le'
    choose π_seq_m hπ_prob hπ_K hπ_fst hπ_snd_map hπ_int using hchoose
    let π_seq : ℕ → ProbabilityMeasure (VecPt Z ι × VecPt Z ι) := fun k ↦ ⟨π_seq_m k, hπ_prob k⟩
    have hC_compact : IsCompact {π : ProbabilityMeasure (VecPt Z ι × VecPt Z ι) |
        (π : Measure _) Kᶜ = 0} := by
      rw [show {π : ProbabilityMeasure (VecPt Z ι × VecPt Z ι) | (π : Measure _) Kᶜ = 0} =
          {π | ∀ _n : ℕ, π Kᶜ ≤ (0 : ℝ≥0)} from by
        ext π; simp [ProbabilityMeasure.null_iff_toMeasure_null]]
      exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
        (E := VecPt Z ι × VecPt Z ι) (u := fun _ ↦ (0 : ℝ≥0)) tendsto_const_nhds
        (fun _ ↦ hK) (Or.inr fun _ _ _ ↦ le_rfl)
    let ℱ : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
    obtain ⟨π_lim, hπ_lim_K, htend⟩ := hC_compact.ultrafilter_le_nhds' (ℱ.map π_seq) (by
      rw [Ultrafilter.mem_map]; exact Filter.Eventually.of_forall fun k ↦ hπ_K k)
    let B_pm : ProbabilityMeasure (VecPt Z ι) := ⟨finiteProbMeasure ξ b, inferInstance⟩
    let Q'_pm : ProbabilityMeasure (AggPt Z) := ⟨Q', hQ'_prob⟩
    have hlim_fst : π_lim.map Prod.fst = B_pm := by
      have ht1 : Filter.Tendsto (fun k ↦ (π_seq k).map Prod.fst) (ℱ : Filter ℕ)
          (𝓝 (π_lim.map Prod.fst)) :=
        ((ProbabilityMeasure.continuous_map continuous_fst).tendsto π_lim).comp htend
      rw [show (fun k ↦ (π_seq k).map Prod.fst) = fun _ ↦ B_pm from funext fun k ↦ by
        apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
        exact hπ_fst k] at ht1; exact tendsto_nhds_unique ht1 tendsto_const_nhds
    have hlim_agg : (π_lim.map Prod.snd).map aggCoordMap = Q'_pm := by
      have ht1 : Filter.Tendsto (fun k ↦ ((π_seq k).map Prod.snd).map aggCoordMap)
          (ℱ : Filter ℕ) (𝓝 ((π_lim.map Prod.snd).map aggCoordMap)) :=
        (((ProbabilityMeasure.continuous_map continuous_aggCoordMap).comp
          (ProbabilityMeasure.continuous_map continuous_snd)).tendsto π_lim).comp htend
      rw [show (fun k ↦ ((π_seq k).map Prod.snd).map aggCoordMap) = fun _ ↦ Q'_pm from
        funext fun k ↦ by
          apply ProbabilityMeasure.toMeasure_injective
          rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
          exact hπ_snd_map k] at ht1; exact tendsto_nhds_unique ht1 tendsto_const_nhds
    let Q : Measure (VecPt Z ι) := (π_lim.map Prod.snd : Measure _)
    have hQS : Q S_vecᶜ = 0 := by
      dsimp only [Q]; rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd
        (isClosed_vecBoxSupport zStar l u).measurableSet.compl]
      exact measure_mono_null (t := Kᶜ) (fun p hp hpK ↦ hp hpK.2) hπ_lim_K
    have hπ_coup : TauCeti.IsCoupling (π_lim : Measure _) (finiteProbMeasure ξ b) Q :=
      ⟨by dsimp only [B_pm] at hlim_fst; simpa [Measure.fst, ProbabilityMeasure.toMeasure_map]
          using congrArg ProbabilityMeasure.toMeasure hlim_fst, rfl⟩
    have hW_lim : TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ b) Q ≤ ENNReal.ofReal ρ := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0))
      have htend_rhs : Filter.Tendsto (fun k : ℕ ↦ max ρ 0 + ((k : ℝ) + 1)⁻¹)
          (ℱ : Filter ℕ) (𝓝 (max ρ 0)) := by
        simpa using ((tendsto_const_nhds (x := max ρ 0)).add h1).mono_left
          (Ultrafilter.of_le Filter.atTop)
      have hle_real := le_of_tendsto_of_tendsto'
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend d_bnd)
        htend_rhs (fun k ↦ hπ_int k)
      have hlint_eq : ∫⁻ p : VecPt Z ι × VecPt Z ι, edist p.1 p.2 ∂(π_lim : Measure _) =
          ENNReal.ofReal (∫ p, d_bnd p ∂(π_lim : Measure _)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (d_bnd.integrable _)
          (.of_forall fun p ↦ le_min dist_nonneg hR0)]
        refine lintegral_congr_ae ?_; filter_upwards [mem_ae_iff.mpr hπ_lim_K] with p hp
        rw [edist_dist]; exact congrArg ENNReal.ofReal (min_eq_left (hR_le p hp)).symm
      refine (TauCeti.wassersteinEDist_le hπ_coup 1).trans ?_
      rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      simp_rw [eNorm_eq_self]; rw [hlint_eq]
      rw [show ENNReal.ofReal ρ = ENNReal.ofReal (max ρ 0) by
        rcases le_total 0 ρ with h | h <;> simp [h]]
      exact ENNReal.ofReal_le_ofReal hle_real
    refine ⟨Q, ⟨hρ0, (π_lim.map Prod.snd).prop, hQS, finiteProbMeasure ξ b, ⟨b, hb, rfl⟩, hW_lim⟩,
      ?_⟩
    dsimp only [Q'_pm] at hlim_agg
    simpa [Q, ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hlim_agg
  · rintro _ ⟨Q, hQ, rfl⟩; exact map_aggCoordMap_mem_trimmingsWassersteinBall α zStar l u ξ ρ hQ

/-- **Boundary-alignment worst-case expectation equality**: under sample boundary alignment, the
suprema of expected values of `h (∑ r, ω r)` over the vector ambiguity ball and `h Ω` over the
aggregate ambiguity ball coincide for every measurable `h : ℝ → ℝ`. -/
theorem sSup_integral_aggCoordMap_eq_of_aligned
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Fintype ι] {N : ℕ} (α : ℝ) (zStar : Z) {l u : ι → ℝ} (hl : ∀ r, l r ≤ u r)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (ρ : ℝ)
    (halign : ∀ i, (WithLp.ofLp (ξ i).snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)) ∨
      (∀ r, (ξ i).snd r ≤ l r) ∨ (∀ r, u r ≤ (ξ i).snd r)) {h : ℝ → ℝ} (hm : Measurable h) :
    sSup ((fun Q ↦ ∫ x, h (∑ r, x.snd r) ∂Q) '' trimmingsWassersteinBall α
        {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} ξ ρ) =
      sSup ((fun Q' ↦ ∫ y, h y.snd ∂Q') '' trimmingsWassersteinBall α
        {y | y.fst = zStar ∧ y.snd ∈ Set.Icc (∑ r, l r) (∑ r, u r)} (aggCoordMap ∘ ξ) ρ) := by
  rw [trimmingsWassersteinBall_agg_eq_map_of_aligned α zStar hl ξ ρ halign]
  rw [show ((fun Q' ↦ ∫ y, h y.snd ∂Q') '' ((·.map aggCoordMap) '' trimmingsWassersteinBall α
      {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} ξ ρ)) =
      ((fun Q ↦ ∫ x, h (∑ r, x.snd r) ∂Q) '' trimmingsWassersteinBall α
      {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun r ↦ Set.Icc (l r) (u r)} ξ ρ) from by
    ext v; simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun Q ↦ and_congr_right fun _ ↦ ?_
    have hsm : AEStronglyMeasurable (fun y : AggPt Z ↦ h y.snd) (Q.map aggCoordMap) :=
      (hm.comp (measurable_snd.comp (WithLp.measurable_ofLp 1 _))).aestronglyMeasurable
    rw [integral_map measurable_aggCoordMap.aemeasurable hsm]; rfl]

/-! ### 2. Non-vacuity and strict-gap counterexample witness -/
/-- **Concrete strict-gap counterexample under opposite-bound violations**: for `Z = ℝ`,
`ι = Fin 2`, `l = 0`, `u = 1`, `N = 1`, `α = 1`, `zStar = 0`, and `ξ 0 = (0, ![-1, 2])`:
(1) `minTransportBudget_agg = 0 < 2 = minTransportBudget_vec`; (2) at `ρ = 1`, the vector ball is
empty while the aggregate ball is nonempty; (3) at `ρ = 2`, both are nonempty with gap `1 < 2`. -/
theorem trimmings_aggregate_strict_gap_witness :
    let ξ : Fin 1 → WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
      fun _ ↦ WithLp.toLp 1 ((0 : ℝ), WithLp.toLp 1 (![-1, 2] : Fin 2 → ℝ))
    let S_vec : Set (WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :=
      {x | x.fst = 0 ∧ WithLp.ofLp x.snd ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1}
    let S_agg : Set (WithLp 1 (ℝ × ℝ)) :=
      {y | y.fst = 0 ∧ y.snd ∈ Set.Icc (∑ _ : Fin 2, (0 : ℝ)) (∑ _ : Fin 2, (1 : ℝ))}
    minTransportBudget 1 (aggCoordMap ∘ ξ) S_agg = 0 ∧ minTransportBudget 1 ξ S_vec = 2 ∧
      minTransportBudget 1 (aggCoordMap ∘ ξ) S_agg < minTransportBudget 1 ξ S_vec ∧
      trimmingsWassersteinBall 1 S_vec ξ 1 = ∅ ∧
      (trimmingsWassersteinBall 1 S_agg (aggCoordMap ∘ ξ) 1).Nonempty ∧
      sSup ((fun Q ↦ ∫ x, (∑ r : Fin 2, x.snd r) ∂Q) ''
          trimmingsWassersteinBall 1 S_vec ξ 2) = 1 ∧ sSup ((fun Q' ↦ ∫ y, y.snd ∂Q') ''
          trimmingsWassersteinBall 1 S_agg (aggCoordMap ∘ ξ) 2) = 2 ∧
      sSup ((fun Q ↦ ∫ x, (∑ r : Fin 2, x.snd r) ∂Q) '' trimmingsWassersteinBall 1 S_vec ξ 2) <
        sSup ((fun Q' ↦ ∫ y, y.snd ∂Q') ''
          trimmingsWassersteinBall 1 S_agg (aggCoordMap ∘ ξ) 2) := by
  intro ξ S_vec S_agg
  have hS_agg_eq : S_agg = {y : AggPt ℝ | y.fst = 0 ∧ y.snd ∈ Set.Icc (0 : ℝ) 2} := by simp [S_agg]
  have hagg0 : (aggCoordMap ∘ ξ) 0 = WithLp.toLp 1 ((0 : ℝ), (1 : ℝ)) := by
    simp [aggCoordMap_apply, ξ, Fin.sum_univ_two]; norm_num
  have hagg_mem : (aggCoordMap ∘ ξ) 0 ∈ S_agg := by
    rw [hS_agg_eq, hagg0]; exact ⟨rfl, by norm_num, by norm_num⟩
  have hmt_agg : minTransportBudget 1 (aggCoordMap ∘ ξ) S_agg = 0 := by
    rw [minTransportBudget_eq_formula one_pos zero_lt_one le_rfl (aggCoordMap ∘ ξ) ⟨_, hagg_mem⟩
      (isClosed_aggIntervalSupport _ _ _).measurableSet, minTransportBudgetFormula_one,
      Fin.sum_univ_one, Metric.infDist_zero_of_mem hagg_mem]; norm_num
  have hinf_vec : Metric.infDist (ξ 0) S_vec = 2 := by
    rw [infDist_vecBoxSupport_eq 0 (fun _ ↦ zero_le_one), Fin.sum_univ_two]; dsimp only [ξ]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, dist_self, zero_add]; norm_num
  have hmt_vec : minTransportBudget 1 ξ S_vec = 2 := by
    let xzero : VecPt ℝ (Fin 2) := WithLp.toLp 1 (0, WithLp.toLp 1 (0 : Fin 2 → ℝ))
    have hxzero_mem : xzero ∈ S_vec := by refine ⟨rfl, fun _ _ ↦ ?_⟩; dsimp only [xzero]; simp
    rw [minTransportBudget_eq_formula one_pos zero_lt_one le_rfl ξ ⟨xzero, hxzero_mem⟩
      (isClosed_vecBoxSupport 0 _ _).measurableSet, minTransportBudgetFormula_one, Fin.sum_univ_one,
      hinf_vec]; norm_num
  have hempty : trimmingsWassersteinBall 1 S_vec ξ 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro Q ⟨_, hQ_prob, hQS, B, hB, hW⟩
    have hle : minTransportBudget 1 ξ S_vec ≤ 1 := by
      rw [minTransportBudget_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, B, hB, Q, hQ_prob, hQS, hW⟩
    linarith
  have hBagg_eq : (TauCeti.Probability.empiricalFiniteMeasure (aggCoordMap ∘ ξ) :
      Measure (AggPt ℝ)) = Measure.dirac ((aggCoordMap ∘ ξ) 0) := by
    rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]; simp
  have hBvec_eq : (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (VecPt ℝ (Fin 2))) =
      Measure.dirac (ξ 0) := by rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]; simp
  have hne_agg : (trimmingsWassersteinBall 1 S_agg (aggCoordMap ∘ ξ) 1).Nonempty :=
    ⟨Measure.dirac ((aggCoordMap ∘ ξ) 0), by norm_num, inferInstance,
      by rw [Measure.dirac_apply' _ (isClosed_aggIntervalSupport _ _ _).measurableSet.compl,
           Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hagg_mem)],
      (TauCeti.Probability.empiricalFiniteMeasure (aggCoordMap ∘ ξ) : Measure _),
      empiricalFiniteMeasure_mem_empiricalTrimmingSet one_pos zero_lt_one le_rfl _, by
        rw [hBagg_eq, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
        exact zero_le⟩
  have hsup_vec : sSup ((fun Q ↦ ∫ x, (∑ r : Fin 2, x.snd r) ∂Q) ''
      trimmingsWassersteinBall 1 S_vec ξ 2) = 1 := by
    let x0 : VecPt ℝ (Fin 2) := WithLp.toLp 1 ((0 : ℝ), WithLp.toLp 1 (![0, 1] : Fin 2 → ℝ))
    have hx0_mem : x0 ∈ S_vec := by
      refine ⟨rfl, fun r _ ↦ ?_⟩; fin_cases r <;> dsimp only [x0] <;> simp
    have hQ0_mem : Measure.dirac x0 ∈ trimmingsWassersteinBall 1 S_vec ξ 2 :=
      ⟨by norm_num, inferInstance, by
        rw [Measure.dirac_apply' _ (isClosed_vecBoxSupport 0 _ _).measurableSet.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx0_mem)],
        (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure _),
        empiricalFiniteMeasure_mem_empiricalTrimmingSet one_pos zero_lt_one le_rfl ξ, by
        rw [hBvec_eq, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
          prod_dist_eq_add_L1, PiLp.dist_eq_of_L1, Fin.sum_univ_two]; dsimp only [ξ, x0]
        simp [Real.dist_eq]; norm_num⟩
    have hcont_sum : Continuous (fun x : VecPt ℝ (Fin 2) ↦ ∑ r : Fin 2, x.snd r) :=
      continuous_finsetSum Finset.univ fun r _ ↦
        (PiLp.continuous_apply 1 (fun _ : Fin 2 ↦ ℝ) r).comp (WithLp.continuous_snd 1 ℝ _)
    refine IsGreatest.csSup_eq ⟨⟨Measure.dirac x0, hQ0_mem, by
      dsimp only; rw [integral_dirac' _ _ hcont_sum.measurable.stronglyMeasurable]
      dsimp only [x0]; simp [Fin.sum_univ_two]⟩, ?_⟩
    rintro _ ⟨Q, ⟨_, _, hQS, B, hB, hW⟩, rfl⟩
    have hB_eq : B = Measure.dirac (ξ 0) := by
      rw [empiricalTrimmingSet_one one_pos] at hB; rw [mem_singleton_iff.mp hB, hBvec_eq]
    have hcont_dist : Continuous (fun x : VecPt ℝ (Fin 2) ↦ dist (ξ 0) x) :=
      continuous_const.dist continuous_id
    have hdist_int : ∫ x, dist (ξ 0) x ∂Q ≤ 2 := by
      have hlip : LipschitzWith 1 (fun x : VecPt ℝ (Fin 2) ↦ dist (ξ 0) x) :=
        lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm (ξ 0) x, dist_comm (ξ 0) y]
          exact abs_dist_sub_le x y (ξ 0)
      have hKR := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
        (integrable_of_continuous_compact_supp (isCompact_vecBoxSupport 0 _ _) hQS hcont_dist)
        (integrable_of_continuous_compact_supp (isCompact_singleton (x := ξ 0))
          (Q := Measure.dirac (ξ 0)) (by rw [Measure.dirac_apply' _
            isClosed_singleton.measurableSet.compl, Set.indicator_of_notMem (by simp)]) hcont_dist)
      have hle : ENNReal.ofReal (∫ x, dist (ξ 0) x ∂Q - ∫ x, dist (ξ 0) x ∂Measure.dirac (ξ 0)) ≤
          ENNReal.ofReal 2 :=
        hKR.trans (by rw [TauCeti.wassersteinEDist_comm measurable_edist, ← hB_eq]; exact hW)
      rw [integral_dirac' (fun x : VecPt ℝ (Fin 2) ↦ dist (ξ 0) x) (ξ 0)
        hcont_dist.measurable.stronglyMeasurable, dist_self, sub_zero] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
    have hint2 : Integrable (fun x : VecPt ℝ (Fin 2) ↦ dist (ξ 0) x) Q :=
      integrable_of_continuous_compact_supp (isCompact_vecBoxSupport 0 _ _) hQS hcont_dist
    have hae : (fun x : VecPt ℝ (Fin 2) ↦ ∑ r : Fin 2, x.snd r) ≤ᵐ[Q]
        fun x ↦ dist (ξ 0) x - 1 := by
      filter_upwards [mem_ae_iff.mpr hQS] with x hx
      have hx0 := hx.2 0 (mem_univ 0); have hx1 := hx.2 1 (mem_univ 1)
      rw [Fin.sum_univ_two, prod_dist_eq_add_L1, PiLp.dist_eq_of_L1, Fin.sum_univ_two]
      simp only [ξ, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.dist_eq]
      have ha0 : |(-1 : ℝ) - x.snd 0| = 1 + x.snd 0 := by
        rw [abs_of_nonpos (by linarith [hx0.1])]; ring
      rw [ha0, abs_of_nonneg (show 0 ≤ (2 : ℝ) - x.snd 1 by linarith [hx1.2])]
      linarith [abs_nonneg ((0 : ℝ) - x.fst), hx1.2]
    have hmono := integral_mono_ae
      (integrable_of_continuous_compact_supp (isCompact_vecBoxSupport 0 _ _) hQS hcont_sum)
      (hint2.sub (integrable_const 1)) hae
    change ∫ x, (∑ r : Fin 2, x.snd r) ∂Q ≤ ∫ x, (dist (ξ 0) x - 1) ∂Q at hmono
    rw [integral_sub hint2 (integrable_const 1), integral_const] at hmono
    simp only [smul_eq_mul, mul_one, Measure.real_def, measure_univ, ENNReal.toReal_one] at hmono
    linarith
  have hsup_agg : sSup ((fun Q' ↦ ∫ y, y.snd ∂Q') ''
      trimmingsWassersteinBall 1 S_agg (aggCoordMap ∘ ξ) 2) = 2 := by
    let y0 : AggPt ℝ := WithLp.toLp 1 ((0 : ℝ), (2 : ℝ))
    have hy0_mem : y0 ∈ S_agg := by
      rw [hS_agg_eq]; dsimp only [y0]; exact ⟨rfl, by norm_num, by norm_num⟩
    have hQ'0_mem : Measure.dirac y0 ∈ trimmingsWassersteinBall 1 S_agg (aggCoordMap ∘ ξ) 2 :=
      ⟨by norm_num, inferInstance, by
        rw [Measure.dirac_apply' _ (isClosed_aggIntervalSupport _ _ _).measurableSet.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy0_mem)],
        (TauCeti.Probability.empiricalFiniteMeasure (aggCoordMap ∘ ξ) : Measure _),
        empiricalFiniteMeasure_mem_empiricalTrimmingSet one_pos zero_lt_one le_rfl _, by
        rw [hBagg_eq, hagg0, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
          prod_dist_eq_add_L1]; dsimp only [y0]; simp [Real.dist_eq]; norm_num⟩
    refine IsGreatest.csSup_eq ⟨⟨Measure.dirac y0, hQ'0_mem, by
      dsimp only
      rw [integral_dirac' _ _ (WithLp.continuous_snd 1 ℝ ℝ).measurable.stronglyMeasurable]
      dsimp only [y0]; simp⟩, ?_⟩
    rintro _ ⟨Q', ⟨_, _, hQ'S, _⟩, rfl⟩
    have hint := integrable_of_continuous_compact_supp (isCompact_aggSupport 0 _ _)
      (hS_agg_eq ▸ hQ'S) (WithLp.continuous_snd 1 ℝ ℝ)
    simpa using integral_mono_ae hint (integrable_const 2) (by
      filter_upwards [mem_ae_iff.mpr hQ'S] with y hy; rw [hS_agg_eq] at hy; exact hy.2.2)
  refine ⟨hmt_agg, hmt_vec, by linarith, hempty, hne_agg, hsup_vec, hsup_agg, by linarith⟩

end ChanceConstrained
