module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet $f$-Divergences, Convexity, and Proportional Minimization

This module specializes measure-theoretic Csiszár / Ali–Silvey $f$-divergences (`fDiv`) to
probability mass functions (`PMF V`), establishing discrete sum representations, U-shape
monotonicity and convexity of `fDivShifted`, first-argument mixture convexity, strict zero
characterization via strict supporting lines at unity, continuity and compact sublevel sets on
supported simplex faces, and subset Jensen inequalities with proportional equality criteria.

## Main declarations

* `InformationTheory.pmfFDiv`, `InformationTheory.pmfFDiv_def`, `InformationTheory.pmfFDiv_self`,
  `InformationTheory.pmfFDiv_of_not_support_subset`, `InformationTheory.pmfFDiv_eq_fDiv`,
  `InformationTheory.pmfFDiv_mul_log_eq_klDiv`,
  `InformationTheory.pmfFDiv_mul_log_eq_klDiv_toMeasure`: `PMF` $f$-divergence and KL bridges.
* `InformationTheory.pmfFDiv_eq_sum_fDivShifted`, `InformationTheory.pmfFDiv_eq_sum_fDivIntegrand`,
  `InformationTheory.pmfFDiv_real_sum_nonneg`, `InformationTheory.pmfFDiv_eq_ofReal_sum`:
  finite-sum representations and nonnegativity.
* `InformationTheory.antitoneOn_fDivShifted_Icc_zero_one`,
  `InformationTheory.monotoneOn_fDivShifted_Ici_one`, `InformationTheory.fDivShifted_convexOn_Ici`,
  `InformationTheory.pmfFDiv_le_of_between`, `InformationTheory.pmfFDiv_mix_le`: monotonicity,
  convexity, and betweenness contraction.
* `InformationTheory.HasStrictSupportingLineAtOne`,
  `InformationTheory.hasStrictSupportingLineAtOne_of_strictConvexOn`,
  `InformationTheory.pmfFDiv_eq_zero_iff`: strict supporting line and zero characterization.
* `InformationTheory.pmfFDiv_toPMF_eq_sum`, `InformationTheory.continuousOn_pmfFDiv_probDist`,
  `InformationTheory.isCompact_pmfFDiv_sublevel`: continuity and compact sublevels on `IsProbDist`.
* `InformationTheory.strictConvexOn_Ici_of_convexOn_Ici_of_strictConvexOn_Ioi`,
  `InformationTheory.sum_mul_f_div_le`, `InformationTheory.sum_mul_f_div_eq_iff`,
  `InformationTheory.sum_mul_fDivShifted_le`: subset Jensen inequalities and proportionality.
* `InformationTheory.pmfFDiv_sub_one_sq_fin_two_witness`,
  `InformationTheory.exists_bool_pmfFDiv_pos_lt_top`,
  `InformationTheory.exists_fin_three_proportional_min_witness`: concrete finite witnesses.

## References

* Yongchang Hao, Lili Mou, *Cactus: Accelerating Auto-Regressive Decoding with Constrained
  Acceptance Speculative Sampling*, arXiv:2604.04987 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

/-! ### Discrete `PMF` $f$-divergence and basic API -/

section BasicAPI

private lemma pmf_ac_iff_support_subset {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (p q : PMF V) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢; intro hqx; apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0; rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]; rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma pmf_lintegral_eq_tsum {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    (q : PMF V) (g : V → ℝ≥0∞) : ∫⁻ x, g x ∂q.toMeasure = ∑' x, q x * g x := by
  rw [← q.restrict_toMeasure_support, lintegral_countable g q.support_countable,
    show (∑' x : q.support, g x * q.toMeasure {x.val}) = ∑' x : q.support, q x.val * g x.val from
      tsum_congr fun x ↦ by
        rw [q.toMeasure_apply_singleton x.val (measurableSet_singleton x.val), mul_comm]]
  exact tsum_subtype_eq_of_support_subset (f := fun x ↦ q x * g x) fun x hx ↦ by
    rw [Function.mem_support] at hx
    exact (q.mem_support_iff x).2 fun hqx ↦ hx (by rw [hqx, zero_mul])

private lemma pmf_rnDeriv_toReal_eq_div {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {p q : PMF V} {x : V} (hqx : q x ≠ 0) :
    (p.toMeasure.rnDeriv q.toMeasure x).toReal = (p x).toReal / (q x).toReal := by
  have hq_meas : q.toMeasure {x} ≠ 0 := by
    rwa [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
  rw [Measure.rnDeriv_eq_measure_singleton_div hq_meas (measure_ne_top _ _),
    p.toMeasure_apply_singleton x (measurableSet_singleton x),
    q.toMeasure_apply_singleton x (measurableSet_singleton x), ENNReal.toReal_div]

private lemma fDiv_pmf_eq_tsum_of_subset {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (f : ℝ → ℝ) {p q : PMF V} (hsub : p.support ⊆ q.support) :
    fDiv f p.toMeasure q.toMeasure =
      ∑' x : V, q x * fDivIntegrand f ((p x).toReal / (q x).toReal) := by
  rw [fDiv_of_ac f ((pmf_ac_iff_support_subset p q).2 hsub), pmf_lintegral_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hqx : q x = 0 <;> [simp [hqx]; rw [pmf_rnDeriv_toReal_eq_div hqx]]

/-- Csiszár / Ali–Silvey $f$-divergence `D_f(p ‖ q)` between probability mass functions `p` and `q`
on an arbitrary type `V`, defined via the discrete measurable space `⊤`. -/
noncomputable def pmfFDiv {V : Type*} (f : ℝ → ℝ) (p q : PMF V) : ℝ≥0∞ :=
  @fDiv V ⊤ f (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q)

/-- Definitional unfolding of `pmfFDiv`. -/
theorem pmfFDiv_def {V : Type*} (f : ℝ → ℝ) (p q : PMF V) :
    pmfFDiv f p q = @fDiv V ⊤ f (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q) := by rfl

/-- Self-divergence vanishes for any probability mass function when `f 1 = 0`. -/
@[simp, grind =]
theorem pmfFDiv_self {V : Type*} {f : ℝ → ℝ} (hf1 : f 1 = 0) (p : PMF V) :
    pmfFDiv f p p = 0 := by
  let _ : MeasurableSpace V := ⊤; exact fDiv_self hf1 p.toMeasure

/-- When `p.support` is not contained in `q.support`, `pmfFDiv f p q = ⊤`. -/
@[simp, grind =]
theorem pmfFDiv_of_not_support_subset {V : Type*} (f : ℝ → ℝ) {p q : PMF V}
    (h : ¬ p.support ⊆ q.support) : pmfFDiv f p q = ⊤ := by
  let _ : MeasurableSpace V := ⊤; have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  rw [pmfFDiv_def, fDiv_of_not_ac f (mt (pmf_ac_iff_support_subset p q).1 h)]

/-- Series representation of `pmfFDiv` in terms of `fDivIntegrand` whenever
`p.support ⊆ q.support`. -/
theorem pmfFDiv_eq_tsum_fDivIntegrand {V : Type*} (f : ℝ → ℝ) {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    pmfFDiv f p q = ∑' x : V, q x * fDivIntegrand f ((p x).toReal / (q x).toReal) := by
  let _ : MeasurableSpace V := ⊤; have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  exact fDiv_pmf_eq_tsum_of_subset f hsub

/-- On any measurable singleton space, `pmfFDiv f p q` agrees with
`fDiv f p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_eq_fDiv {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    (f : ℝ → ℝ) (p q : PMF V) : pmfFDiv f p q = fDiv f p.toMeasure q.toMeasure := by
  by_cases hsub : p.support ⊆ q.support
  · rw [pmfFDiv_eq_tsum_fDivIntegrand f hsub, fDiv_pmf_eq_tsum_of_subset f hsub]
  · rw [pmfFDiv_of_not_support_subset f hsub,
      fDiv_of_not_ac f (mt (pmf_ac_iff_support_subset p q).1 hsub)]

/-- **Kullback–Leibler bridge for `PMF`**: `pmfFDiv (fun t ↦ t * Real.log t) p q` coincides with
`@klDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q)`. -/
theorem pmfFDiv_mul_log_eq_klDiv {V : Type*} (p q : PMF V) :
    pmfFDiv (fun t ↦ t * Real.log t) p q =
      @klDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q) := by
  let _ : MeasurableSpace V := ⊤; exact fDiv_mul_log p.toMeasure q.toMeasure

/-- **Kullback–Leibler bridge on measurable singleton spaces**:
`pmfFDiv (fun t ↦ t * Real.log t) p q = klDiv p.toMeasure q.toMeasure`. -/
theorem pmfFDiv_mul_log_eq_klDiv_toMeasure {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (p q : PMF V) :
    pmfFDiv (fun t ↦ t * Real.log t) p q = klDiv p.toMeasure q.toMeasure := by
  rw [pmfFDiv_eq_fDiv, fDiv_mul_log]

end BasicAPI

/-! ### Sum representations on discrete and finite alphabets -/

section FiniteSums

/-- Series representation of `pmfFDiv` in terms of `fDivShifted f a` for any subgradient `a` at `1`
whenever `p.support ⊆ q.support`. -/
theorem pmfFDiv_eq_tsum_fDivShifted {V : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    pmfFDiv f p q = ∑' x : V, q x * fDivShifted f a ((p x).toReal / (q x).toReal) := by
  let _ : MeasurableSpace V := ⊤; have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  rw [pmfFDiv_def, fDiv_eq_lintegral_of_subgrad hf hf1 ha ((pmf_ac_iff_support_subset p q).2 hsub),
    pmf_lintegral_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hqx : q x = 0 <;> [simp [hqx]; rw [pmf_rnDeriv_toReal_eq_div hqx]]

/-- **Finite-sum representation with shifted integrand**: on a finite alphabet `V`, whenever
`p.support ⊆ q.support`, `pmfFDiv f p q` equals
`∑ x : V, q x * fDivShifted f a ((p x).toReal / (q x).toReal)`. -/
theorem pmfFDiv_eq_sum_fDivShifted {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    {p q : PMF V} (hsub : p.support ⊆ q.support) :
    pmfFDiv f p q = ∑ x : V, q x * fDivShifted f a ((p x).toReal / (q x).toReal) := by
  rw [pmfFDiv_eq_tsum_fDivShifted hf hf1 ha hsub, tsum_fintype]

/-- **Finite-sum representation with canonical integrand**: on a finite alphabet `V`, whenever
`p.support ⊆ q.support`, `pmfFDiv f p q` equals
`∑ x : V, q x * fDivIntegrand f ((p x).toReal / (q x).toReal)`. -/
theorem pmfFDiv_eq_sum_fDivIntegrand {V : Type*} [Fintype V] (f : ℝ → ℝ) {p q : PMF V}
    (hsub : p.support ⊆ q.support) :
    pmfFDiv f p q = ∑ x : V, q x * fDivIntegrand f ((p x).toReal / (q x).toReal) := by
  rw [pmfFDiv_eq_tsum_fDivIntegrand f hsub, tsum_fintype]

private lemma pmf_fDivShifted_sum_ofReal_data {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF V} (hsub : p.support ⊆ q.support) :
    let a := fDivSubgrad f
    let g : V → ℝ := fun x ↦ if q x = 0 then 0 else
      (q x).toReal * f ((p x).toReal / (q x).toReal) - a * ((p x).toReal - (q x).toReal)
    (∀ x, 0 ≤ g x ∧ q x * fDivShifted f a ((p x).toReal / (q x).toReal) = ENNReal.ofReal (g x)) ∧
      (∑ x, g x = ∑ x, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal)) := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hc : Continuous (fun t : ℝ ↦ a * (t - 1)) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ f t - a * (t - 1)) (𝓝[>] 0) (𝓝 (f 0 - a * (0 - 1))) :=
    hcont0.sub ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have h0_nn : 0 ≤ f 0 - a * (0 - 1) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (ha t ht))
  have h0_eq : fDivShifted f a 0 = ENNReal.ofReal (f 0 - a * (0 - 1)) := tendsto_nhds_unique
    (((continuousOn_fDivShifted hf hf1 ha 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ fDivShifted_of_pos f a ht))
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hlim)
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only
    by_cases hqx : q x = 0
    · simp [hqx]
    · rw [ite_eq_right hqx]
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hr_term : 0 ≤ f ((p x).toReal / (q x).toReal) - a * ((p x).toReal / (q x).toReal - 1) ∧
          fDivShifted f a ((p x).toReal / (q x).toReal) = ENNReal.ofReal
            (f ((p x).toReal / (q x).toReal) - a * ((p x).toReal / (q x).toReal - 1)) := by
        rcases (div_nonneg ENNReal.toReal_nonneg hq_pos.le).eq_or_lt with hr0 | hr_pos
        · rw [← hr0]; exact ⟨h0_nn, h0_eq⟩
        · exact ⟨sub_nonneg.mpr (ha _ hr_pos), fDivShifted_of_pos f a hr_pos⟩
      have hid : (q x).toReal * (f ((p x).toReal / (q x).toReal) -
          a * ((p x).toReal / (q x).toReal - 1)) =
          (q x).toReal * f ((p x).toReal / (q x).toReal) - a * ((p x).toReal - (q x).toReal) := by
        have := hq_pos.ne'; field_simp
      refine ⟨hid ▸ mul_nonneg hq_pos.le hr_term.1, ?_⟩
      rw [hr_term.2]; conv_lhs => enter [1]; rw [← ENNReal.ofReal_toReal (q.apply_ne_top x)]
      rw [← ENNReal.ofReal_mul hq_pos.le, hid]
  · have hcancel : (∑ x : V, if q x = 0 then 0 else a * ((p x).toReal - (q x).toReal)) = 0 := by
      have hpt : ∀ x : V, (if q x = 0 then 0 else a * ((p x).toReal - (q x).toReal)) =
          a * ((p x).toReal - (q x).toReal) := fun x ↦ by
        by_cases hqx : q x = 0
        · have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
          simp [hqx, hpx]
        · simp [hqx]
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
        sub_self, mul_zero]
    rw [← add_zero (∑ x, _), ← hcancel, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

/-- **Nonnegativity of the finite-alphabet $f$-divergence sum**: when `f` is convex on `(0, ∞)`
with `f 1 = 0` and finite right-hand limit `f 0` at `0`, the unshifted finite sum is nonnegative
whenever `p.support ⊆ q.support` (proved via subgradient cancellation). -/
theorem pmfFDiv_real_sum_nonneg {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF V} (hsub : p.support ⊆ q.support) :
    0 ≤ ∑ x : V, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal) := by
  obtain ⟨hpt, hsum⟩ := pmf_fDivShifted_sum_ofReal_data hf hf1 hcont0 hsub
  exact hsum ▸ Finset.sum_nonneg fun x _ ↦ (hpt x).1

/-- **Direct unshifted finite-sum formula**: on a finite alphabet `V`, when `f` is convex on
`(0, ∞)` with `f 1 = 0` and right-hand limit `f 0` at `0`, and `p.support ⊆ q.support`,
`pmfFDiv f p q` equals
`ENNReal.ofReal (∑ x : V, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal))`.
-/
theorem pmfFDiv_eq_ofReal_sum {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF V} (hsub : p.support ⊆ q.support) :
    pmfFDiv f p q = ENNReal.ofReal
      (∑ x : V, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal)) := by
  obtain ⟨hpt, hsum⟩ := pmf_fDivShifted_sum_ofReal_data hf hf1 hcont0 hsub
  rw [pmfFDiv_eq_sum_fDivShifted hf hf1 (fun t ht ↦ fDivSubgrad_spec hf hf1 ht) hsub,
    Finset.sum_congr rfl fun x _ ↦ (hpt x).2, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hpt x).1,
    hsum]

/-- Real-valued finite-alphabet $f$-divergence formula when `f` has right-hand limit `f 0` at `0`
and `p.support ⊆ q.support`. -/
theorem toReal_pmfFDiv_eq_sum {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p q : PMF V} (hsub : p.support ⊆ q.support) :
    (pmfFDiv f p q).toReal =
      ∑ x : V, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal) := by
  rw [pmfFDiv_eq_ofReal_sum hf hf1 hcont0 hsub,
    ENNReal.toReal_ofReal (pmfFDiv_real_sum_nonneg hf hf1 hcont0 hsub)]

end FiniteSums

/-! ### U-shape monotonicity, convexity of `fDivShifted`, and betweenness contraction -/

section MonotonicityAndConvexity

private lemma convexOn_sub_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ f t - a * (t - 1)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hfx := hf.2 hx hy hu hv huv; simp only [smul_eq_mul] at hfx ⊢
  have hlin : u * (a * (x - 1)) + v * (a * (y - 1)) = a * (u * x + v * y - 1) := by
    linear_combination -a * huv
  linarith

private lemma antitoneOn_sub_subgrad_Ioc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    AntitoneOn (fun t ↦ f t - a * (t - 1)) (Set.Ioc 0 1) := by
  set g : ℝ → ℝ := fun t ↦ f t - a * (t - 1)
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht ↦ sub_nonneg.mpr (ha t ht)
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · change g 1 ≤ g s; rw [hg1]; exact hg_nn s hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr (hlt.trans ht1)
  have hineq := (convexOn_sub_subgrad hf a).2 hs.1 zero_lt_one
    (div_nonneg (sub_nonneg.mpr ht1.le) hs1.le) (div_nonneg (sub_nonneg.mpr hlt.le) hs1.le)
    (by field_simp [hs1.ne']; ring)
  rw [show ((1 - t) / (1 - s)) • s + ((t - s) / (1 - s)) • (1 : ℝ) = t by
    simp only [smul_eq_mul]; field_simp [hs1.ne']; ring] at hineq
  change g t ≤ g s; change g t ≤ ((1 - t) / (1 - s)) • g s + ((t - s) / (1 - s)) • g 1 at hineq
  rw [hg1] at hineq; simp only [smul_eq_mul, mul_zero, add_zero] at hineq
  exact hineq.trans (mul_le_of_le_one_left (hg_nn s hs.1) (by rw [div_le_one hs1]; linarith))

/-- **Left-branch monotonicity of `fDivShifted`**: for `f` convex on `(0, ∞)` with `f 1 = 0` and
subgradient `a` at `1`, `fDivShifted f a` is antitone on `[0, 1]`. -/
theorem antitoneOn_fDivShifted_Icc_zero_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    AntitoneOn (fDivShifted f a) (Set.Icc 0 1) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [fDivShifted_one hf1]
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact le_rfl
      · rw [fDivShifted_of_nonpos f a le_rfl, fDivShifted_of_pos f a ht_pos]
        exact le_iSup
          (fun u : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f u - a * (u - 1))) ⟨t, ht_pos, ht1⟩
  · have ht_pos : 0 < t := hs_pos.trans_le hst
    rw [fDivShifted_of_pos f a hs_pos, fDivShifted_of_pos f a ht_pos]
    exact ENNReal.ofReal_le_ofReal
      (antitoneOn_sub_subgrad_Ioc hf hf1 ha ⟨hs_pos, hs.2⟩ ⟨ht_pos, ht.2⟩ hst)

/-- **Right-branch monotonicity of `fDivShifted`**: for `f` convex on `(0, ∞)` with `f 1 = 0` and
subgradient `a` at `1`, `fDivShifted f a` is monotone on `[1, ∞)`. -/
theorem monotoneOn_fDivShifted_Ici_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    MonotoneOn (fDivShifted f a) (Set.Ici 1) := by
  set g : ℝ → ℝ := fun t ↦ f t - a * (t - 1)
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht ↦ sub_nonneg.mpr (ha t ht)
  intro s hs t ht hst
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [fDivShifted_of_pos f a hs_pos, fDivShifted_of_pos f a ht_pos]
  apply ENNReal.ofReal_le_ofReal
  rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le hs with rfl | hs1
  · change g 1 ≤ g t; rw [hg1]; exact hg_nn t ht_pos
  · have hsl := (convexOn_sub_subgrad hf a).slope_mono_adjacent zero_lt_one ht_pos hs1 hlt
    have hs_ge0 : 0 ≤ (g s - g 1) / (s - 1) :=
      div_nonneg (by rw [hg1, sub_zero]; exact hg_nn s hs_pos) (sub_pos.mpr hs1).le
    have hmul := mul_nonneg (hs_ge0.trans hsl) (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith

private lemma fDivShifted_convexOn_Ici_zero_left {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {t u v : ℝ} (ht : 0 < t)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpos : ∀ {x : ℝ}, 0 < x → fDivShifted f a (u * x + v * t) ≤
      ENNReal.ofReal u * fDivShifted f a x + ENNReal.ofReal v * fDivShifted f a t) :
    fDivShifted f a (u * 0 + v * t) ≤
      ENNReal.ofReal u * fDivShifted f a 0 + ENNReal.ofReal v * fDivShifted f a t := by
  have hcont := continuousOn_fDivShifted hf hf1 ha
  have hlhs : Tendsto (fun x : ℝ ↦ fDivShifted f a (u * x + v * t)) (𝓝[>] 0)
      (𝓝 (fDivShifted f a (u * 0 + v * t))) :=
    (hcont _ (mem_Ici.mpr (by positivity))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((show Continuous fun x : ℝ ↦ u * x + v * t by fun_prop).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx ↦
          mem_Ici.mpr (add_nonneg (mul_nonneg hu hx.le) (mul_nonneg hv ht.le))))
  have hrhs : Tendsto (fun x : ℝ ↦
        ENNReal.ofReal u * fDivShifted f a x + ENNReal.ofReal v * fDivShifted f a t) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal u * fDivShifted f a 0 + ENNReal.ofReal v * fDivShifted f a t)) :=
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _ |>.comp
      ((hcont 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs (eventually_nhdsWithin_of_forall fun x hx ↦ hpos hx)

/-- **Convexity of `fDivShifted` on `[0, ∞)`**: for `f` convex on `(0, ∞)` with `f 1 = 0`,
subgradient `a` at `1`, `0 ≤ s, t`, and `0 ≤ u, v` with `u + v = 1`,
`fDivShifted f a (u * s + v * t) ≤
ENNReal.ofReal u * fDivShifted f a s + ENNReal.ofReal v * fDivShifted f a t`. -/
theorem fDivShifted_convexOn_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    fDivShifted f a (u * s + v * t) ≤
      ENNReal.ofReal u * fDivShifted f a s + ENNReal.ofReal v * fDivShifted f a t := by
  have hpos : ∀ {x y a' b' : ℝ}, 0 ≤ a' → 0 ≤ b' → a' + b' = 1 → 0 < x → 0 < y →
      fDivShifted f a (a' * x + b' * y) ≤
        ENNReal.ofReal a' * fDivShifted f a x + ENNReal.ofReal b' * fDivShifted f a y := by
    intro x y a' b' ha' hb' hab' hx hy
    rcases ha'.eq_or_lt with rfl | ha'_pos
    · have hb1 : b' = 1 := by linarith
      subst hb1; simp
    rcases hb'.eq_or_lt with rfl | hb'_pos
    · have ha1 : a' = 1 := by linarith
      subst ha1; simp
    have hxy : 0 < a' * x + b' * y := add_pos (mul_pos ha'_pos hx) (mul_pos hb'_pos hy)
    rw [fDivShifted_of_pos f a hxy, fDivShifted_of_pos f a hx, fDivShifted_of_pos f a hy,
      ← ENNReal.ofReal_mul ha', ← ENNReal.ofReal_mul hb',
      ← ENNReal.ofReal_add (mul_nonneg ha' (sub_nonneg.mpr (ha x hx)))
        (mul_nonneg hb' (sub_nonneg.mpr (ha y hy)))]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [smul_eq_mul] using (convexOn_sub_subgrad hf a).2 hx hy ha' hb' hab')
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [mul_zero, add_zero, ← add_mul, ← ENNReal.ofReal_add hu hv, huv,
        ENNReal.ofReal_one, one_mul, le_rfl]
    · exact fDivShifted_convexOn_Ici_zero_left hf hf1 ha ht_pos hu hv
        fun hx ↦ hpos hu hv huv hx ht_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [add_comm (u * s) (v * 0), add_comm (ENNReal.ofReal u * _) (ENNReal.ofReal v * _)]
      exact fDivShifted_convexOn_Ici_zero_left hf hf1 ha hs_pos hv hu
        fun hx ↦ hpos hv hu (by linarith) hx hs_pos
    · exact hpos hu hv huv hs_pos ht_pos

/-- **Pointwise-betweenness contraction**: if `r` lies pointwise between `p` and `q`, i.e.,
`min (p x).toReal (q x).toReal ≤ (r x).toReal ≤ max (p x).toReal (q x).toReal` for all `x`, then
`pmfFDiv f r q ≤ pmfFDiv f p q`. -/
theorem pmfFDiv_le_of_between {V : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {p q r : PMF V}
    (hbtwn : ∀ x : V, min (p x).toReal (q x).toReal ≤ (r x).toReal ∧
      (r x).toReal ≤ max (p x).toReal (q x).toReal) :
    pmfFDiv f r q ≤ pmfFDiv f p q := by
  by_cases hsub : p.support ⊆ q.support; swap
  · rw [pmfFDiv_of_not_support_subset f hsub]; exact le_top
  have hr_sub : r.support ⊆ q.support := fun x hx ↦ by
    by_contra hqx
    have hq0 : q x = 0 := (q.apply_eq_zero_iff x).2 hqx
    have hp0 : p x = 0 := (p.apply_eq_zero_iff x).2 fun hp ↦ hqx (hsub hp)
    obtain ⟨hlo, hhi⟩ := hbtwn x
    simp only [hq0, hp0, ENNReal.toReal_zero, min_self, max_self] at hlo hhi
    exact ((r.mem_support_iff x).1 hx)
      (((ENNReal.toReal_eq_zero_iff (r x)).1 (le_antisymm hhi hlo)).resolve_right
        (r.apply_ne_top x))
  rw [pmfFDiv_eq_tsum_fDivIntegrand f hr_sub, pmfFDiv_eq_tsum_fDivIntegrand f hsub]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hqx : q x = 0; · simp [hqx]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [fDivIntegrand_def]
  have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
  set u := (p x).toReal / (q x).toReal; set v := (r x).toReal / (q x).toReal
  obtain ⟨hlo, hhi⟩ := hbtwn x
  have hmin : min u 1 ≤ v := by
    have h := div_le_div_of_nonneg_right hlo hq_pos.le
    rwa [← min_div_div_right hq_pos.le, div_self hq_pos.ne'] at h
  have hmax : v ≤ max u 1 := by
    have h := div_le_div_of_nonneg_right hhi hq_pos.le
    rwa [← max_div_div_right hq_pos.le, div_self hq_pos.ne'] at h
  have ha : ∀ t > 0, fDivSubgrad f * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  rcases le_total u 1 with hu1 | h1u
  · rw [min_eq_left hu1] at hmin; rw [max_eq_right hu1] at hmax
    exact antitoneOn_fDivShifted_Icc_zero_one hf hf1 ha
      ⟨div_nonneg ENNReal.toReal_nonneg hq_pos.le, hu1⟩
      ⟨div_nonneg ENNReal.toReal_nonneg hq_pos.le, hmax⟩ hmin
  · rw [min_eq_right h1u] at hmin; rw [max_eq_left h1u] at hmax
    exact monotoneOn_fDivShifted_Ici_one hf hf1 ha hmin h1u hmax

end MonotonicityAndConvexity

/-! ### First-argument mixture convexity and strict zero characterization -/

section MixtureAndZeroCharacterization

/-- **Convexity in the first argument**: for `f` convex on `(0, ∞)` with `f 1 = 0`,
`pmfFDiv f (p₁.mix hab p₂) q ≤ (a : ℝ≥0∞) * pmfFDiv f p₁ q + (b : ℝ≥0∞) * pmfFDiv f p₂ q`. -/
theorem pmfFDiv_mix_le {V : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ q : PMF V) :
    pmfFDiv f (p₁.mix hab p₂) q ≤
      (a : ℝ≥0∞) * pmfFDiv f p₁ q + (b : ℝ≥0∞) * pmfFDiv f p₂ q := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hab
    subst hb1; rw [show p₁.mix hab p₂ = p₂ by ext x; simp]; simp
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; rw [show p₁.mix hab p₂ = p₁ by ext x; simp]; simp
  by_cases hsub₁ : p₁.support ⊆ q.support; swap
  · rw [pmfFDiv_of_not_support_subset f hsub₁, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha0),
      top_add]; exact le_top
  by_cases hsub₂ : p₂.support ⊆ q.support; swap
  · rw [pmfFDiv_of_not_support_subset f hsub₂, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hb0),
      add_top]; exact le_top
  have hsub_mix : (p₁.mix hab p₂).support ⊆ q.support := by
    rw [PMF.support_mix (pos_iff_ne_zero.2 ha0) (pos_iff_ne_zero.2 hb0) hab]
    exact Set.union_subset hsub₁ hsub₂
  rw [pmfFDiv_eq_tsum_fDivIntegrand f hsub_mix, pmfFDiv_eq_tsum_fDivIntegrand f hsub₁,
    pmfFDiv_eq_tsum_fDivIntegrand f hsub₂, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← tsum_add]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hqx : q x = 0; · simp [hqx]
  have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
  have hmix_real : (p₁.mix hab p₂ x).toReal / (q x).toReal =
      (a : ℝ) * ((p₁ x).toReal / (q x).toReal) +
        (b : ℝ) * ((p₂ x).toReal / (q x).toReal) := by
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₂.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]; ring
  have hcvx := fDivShifted_convexOn_Ici hf hf1 (fun t ht ↦ fDivSubgrad_spec hf hf1 ht)
    (s := (p₁ x).toReal / (q x).toReal) (t := (p₂ x).toReal / (q x).toReal)
    (div_nonneg ENNReal.toReal_nonneg hq_pos.le) (div_nonneg ENNReal.toReal_nonneg hq_pos.le)
    a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
  rw [← hmix_real] at hcvx
  simp only [fDivIntegrand_def]
  refine (mul_le_mul_of_nonneg_left hcvx zero_le).trans_eq ?_
  simp only [mul_add, ENNReal.ofReal_coe_nnreal]; ring

/-- Predicate asserting that `f` admits a supporting affine line `t ↦ a * (t - 1)` at `t = 1`
that lies strictly below `f t` for every `t > 0` with `t ≠ 1`. -/
def HasStrictSupportingLineAtOne (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, ∀ t > 0, t ≠ 1 → a * (t - 1) < f t

/-- Definitional unfolding of `HasStrictSupportingLineAtOne`. -/
theorem hasStrictSupportingLineAtOne_def (f : ℝ → ℝ) :
    HasStrictSupportingLineAtOne f = ∃ a : ℝ, ∀ t > 0, t ≠ 1 → a * (t - 1) < f t := by rfl

/-- Characterization of `HasStrictSupportingLineAtOne`. -/
@[simp, grind =]
theorem hasStrictSupportingLineAtOne_iff (f : ℝ → ℝ) :
    HasStrictSupportingLineAtOne f ↔ ∃ a : ℝ, ∀ t > 0, t ≠ 1 → a * (t - 1) < f t := Iff.rfl

/-- Any function strictly convex on `(0, ∞)` with `f 1 = 0` has a strict supporting line at `1`. -/
theorem hasStrictSupportingLineAtOne_of_strictConvexOn {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    HasStrictSupportingLineAtOne f := by
  refine ⟨fDivSubgrad f, fun t ht ht1 ↦ ?_⟩
  set a := fDivSubgrad f
  have hspec : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf.convexOn hf1 hu
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · set s := (t + 1) / 2
    have hts : t < s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    have hsec := hf.secant_strict_mono zero_lt_one ht (ht.trans hts) ht1 hs1.ne hts
    rw [hf1, sub_zero, sub_zero] at hsec
    exact (div_lt_iff_of_neg (sub_neg.mpr hlt)).1
      (hsec.trans_le ((div_le_iff_of_neg (sub_neg.mpr hs1)).2 (hspec s (ht.trans hts))))
  · set s := (1 + t) / 2
    have h1s : 1 < s := by dsimp [s]; linarith
    have hst : s < t := by dsimp [s]; linarith
    have hsec := hf.secant_strict_mono zero_lt_one (zero_lt_one.trans h1s) ht h1s.ne' ht1 hst
    rw [hf1, sub_zero, sub_zero] at hsec
    exact (lt_div_iff₀ (sub_pos.mpr hgt)).1
      (((le_div_iff₀ (sub_pos.mpr h1s)).2 (hspec s (zero_lt_one.trans h1s))).trans_lt hsec)

/-- The relative-entropy generator `t ↦ t * Real.log t` has a strict supporting line at `1`
(with slope `1`). -/
theorem hasStrictSupportingLineAtOne_mul_log :
    HasStrictSupportingLineAtOne (fun t : ℝ ↦ t * Real.log t) := by
  refine ⟨1, fun t ht ht1 ↦ ?_⟩
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht) (inv_ne_one.mpr ht1)
  rw [Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog ht
  rw [mul_sub, mul_one, mul_inv_cancel₀ ht.ne'] at hmul; linarith

/-- The total-variation generator `t ↦ |t - 1| / 2` has a strict supporting line at `1`
(with slope `0`). -/
theorem hasStrictSupportingLineAtOne_abs_sub_one_div_two :
    HasStrictSupportingLineAtOne (fun t : ℝ ↦ |t - 1| / 2) :=
  ⟨0, fun _ _ ht1 ↦ by rw [zero_mul]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr ht1)) two_pos⟩

/-- **Strict zero characterization**: for `f` convex on `(0, ∞)` with `f 1 = 0` and a strict
supporting line at `1`, `pmfFDiv f p q = 0` if and only if `p = q`. -/
theorem pmfFDiv_eq_zero_iff {V : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hstrict : HasStrictSupportingLineAtOne f) {p q : PMF V} :
    pmfFDiv f p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ pmfFDiv_self hf1 q⟩
  have hsub : p.support ⊆ q.support := by
    by_contra hnsub
    rw [pmfFDiv_of_not_support_subset f hnsub] at h0; exact ENNReal.top_ne_zero h0
  obtain ⟨a, ha⟩ := hstrict
  have ha_le : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ by
    rcases eq_or_ne t 1 with rfl | ht1
    · simp [hf1]
    · exact (ha t ht ht1).le
  rw [pmfFDiv_eq_tsum_fDivShifted hf hf1 ha_le hsub, tsum_eq_zero_iff] at h0
  have h0_half : 0 < fDivShifted f a 0 := by
    rw [fDivShifted_of_nonpos f a le_rfl]
    exact (ENNReal.ofReal_pos.2 (sub_pos.mpr (ha (1 / 2) (by norm_num) (by norm_num)))).trans_le
      (le_iSup (fun s : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f s - a * (s - 1)))
        ⟨1 / 2, by norm_num, by norm_num⟩)
  ext x
  by_cases hqx : q x = 0
  · have hpx : p x = 0 := by by_contra hne; exact (hsub ((p.mem_support_iff x).2 hne)) hqx
    rw [hpx, hqx]
  · have hterm := h0 x
    rw [mul_eq_zero, or_iff_right hqx] at hterm
    have hr_pos : 0 < (p x).toReal / (q x).toReal :=
      lt_of_le_of_ne (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) fun hr0 ↦ by
        rw [← hr0] at hterm; rw [hterm] at h0_half; exact lt_irrefl 0 h0_half
    rw [fDivShifted_of_pos f a hr_pos, ENNReal.ofReal_eq_zero, sub_nonpos] at hterm
    have hr1 : (p x).toReal / (q x).toReal = 1 := by
      by_contra hne; exact not_lt_of_ge hterm (ha _ hr_pos hne)
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).1
      ((div_eq_one_iff_eq hq_pos.ne').1 hr1)

end MixtureAndZeroCharacterization

/-! ### Continuity and compact sublevel sets on supported simplex faces -/

section ContinuityAndCompactness

/-- Explicit finite-sum formula for `pmfFDiv f hp.toPMF q` on `p : V → ℝ` satisfying
`IsProbDist p` and `∀ x, q x = 0 → p x = 0`. -/
theorem pmfFDiv_toPMF_eq_sum {V : Type*} [Fintype V] (f : ℝ → ℝ) {p : V → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {q : PMF V} (hsupp : ∀ x, q x = 0 → p x = 0) :
    pmfFDiv f hp.toPMF q = ∑ x : V, q x * fDivIntegrand f (p x / (q x).toReal) := by
  have hsub : hp.toPMF.support ⊆ q.support := fun x hx ↦ by
    rw [PMF.mem_support_iff, hp.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hx
    rw [PMF.mem_support_iff]; intro hqx; linarith [hsupp x hqx]
  rw [pmfFDiv_eq_sum_fDivIntegrand f hsub]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hp.toReal_toPMF_apply]

/-- **Continuity on the supported simplex face**: for `f` convex on `(0, ∞)` with `f 1 = 0`, the
$f$-divergence functional `p ↦ ∑ x : V, q x * fDivIntegrand f (p x / (q x).toReal)` is continuous
on `{p : V → ℝ | IsProbDist p ∧ ∀ x, q x = 0 → p x = 0}` valued in `ℝ≥0∞`. -/
theorem continuousOn_pmfFDiv_probDist {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (q : PMF V) :
    ContinuousOn (fun p : V → ℝ ↦ ∑ x : V, q x * fDivIntegrand f (p x / (q x).toReal))
      {p : V → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ x, q x = 0 → p x = 0} := by
  have hf_cont : ContinuousOn (fDivIntegrand f) (Set.Ici 0) := by
    rw [show fDivIntegrand f = fDivShifted f (fDivSubgrad f) from funext (fDivIntegrand_def f)]
    exact continuousOn_fDivShifted hf hf1 fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  refine continuousOn_finsetSum Finset.univ fun x _ ↦ ?_
  exact (ENNReal.continuous_const_mul (q.apply_ne_top x)).continuousOn.comp
    (hf_cont.comp ((continuous_apply x).div_const _).continuousOn
      fun p hp ↦ div_nonneg (hp.1.nonneg x) ENNReal.toReal_nonneg) (Set.mapsTo_univ _ _)

/-- **Compactness of sublevel sets**: for `f` convex on `(0, ∞)` with `f 1 = 0`, any `q : PMF V`
on a finite type `V`, and any `δ : ℝ≥0∞`, the supported sublevel set
`{p : V → ℝ | ∃ (hp : IsProbDist p), (∀ x, q x = 0 → p x = 0) ∧ pmfFDiv f hp.toPMF q ≤ δ}` is
compact. -/
theorem isCompact_pmfFDiv_sublevel {V : Type*} [Fintype V] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (q : PMF V) (δ : ℝ≥0∞) :
    IsCompact {p : V → ℝ | ∃ (hp : ProbabilityTheory.IsProbDist p),
      (∀ x, q x = 0 → p x = 0) ∧ pmfFDiv f hp.toPMF q ≤ δ} := by
  set Sq : Set (V → ℝ) := {p : V → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ x, q x = 0 → p x = 0}
  have hprob_cpt : IsCompact {p : V → ℝ | ProbabilityTheory.IsProbDist p} := by
    rw [show {p : V → ℝ | ProbabilityTheory.IsProbDist p} =
      Set.range (fun t : Convexity.StdSimplex ℝ V ↦ (t.weights : V → ℝ)) from
        Set.ext fun _ ↦ isProbDist_iff_mem_stdSimplex]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous
  have hsupp_closed : IsClosed {p : V → ℝ | ∀ x, q x = 0 → p x = 0} := by
    rw [show {p : V → ℝ | ∀ x, q x = 0 → p x = 0} =
      ⋂ x : V, ⋂ _ : q x = 0, {p : V → ℝ | p x = 0} from Set.ext fun _ ↦ by simp]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply x) continuous_const
  have hSq_cpt : IsCompact Sq := hprob_cpt.inter_right hsupp_closed
  set g : (V → ℝ) → ℝ≥0∞ := fun p ↦ ∑ x : V, q x * fDivIntegrand f (p x / (q x).toReal)
  have hsub_eq : {p : V → ℝ | ∃ (hp : ProbabilityTheory.IsProbDist p),
      (∀ x, q x = 0 → p x = 0) ∧ pmfFDiv f hp.toPMF q ≤ δ} =
      Subtype.val '' {p : Sq | g p.val ≤ δ} := by
    ext p; constructor
    · rintro ⟨hp, hsupp, hle⟩
      exact ⟨⟨p, hp, hsupp⟩, by simpa [g, pmfFDiv_toPMF_eq_sum f hp hsupp] using hle, rfl⟩
    · rintro ⟨⟨p, hp, hsupp⟩, hle, rfl⟩
      exact ⟨hp, hsupp, by simpa [g, pmfFDiv_toPMF_eq_sum f hp hsupp] using hle⟩
  rw [hsub_eq]
  have _ : CompactSpace Sq := isCompact_iff_compactSpace.mp hSq_cpt
  have hg_cont : Continuous (Sq.domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_pmfFDiv_probDist hf hf1 q)
  exact (isClosed_Iic.preimage hg_cont).isCompact.image continuous_subtypeVal

end ContinuityAndCompactness

/-! ### Subset Jensen inequalities and proportional minimization infrastructure -/

section SubsetJensenAndProportionality

/-- Extending strict convexity from `(0, ∞)` to `[0, ∞)` whenever convexity holds on `[0, ∞)`. -/
theorem strictConvexOn_Ici_of_convexOn_Ici_of_strictConvexOn_Ioi {f : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) f) (hscvx : StrictConvexOn ℝ (Set.Ioi 0) f) :
    StrictConvexOn ℝ (Set.Ici 0) f := by
  refine LinearOrder.strictConvexOn_of_lt (convex_Ici (0 : ℝ)) fun x hx y hy hxy a b ha hb hab ↦ ?_
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · set z := a * 0 + b * y; set w := (z + y) / 2
    have hz_eq : z = b * y := by simp [z]
    have hyz_eq : y - z = a * y := by rw [hz_eq]; linear_combination -y * hab
    have hz_pos : 0 < z := hz_eq ▸ mul_pos hb hxy
    have hz_lt_y : z < y := by nlinarith
    have hzw : z < w := by dsimp [w]; linarith
    have hwy : w < y := by dsimp [w]; linarith
    have hsl₁ := hcvx.slope_mono_adjacent (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (hz_pos.trans hzw).le) hz_pos hzw
    have hsl₂ := hscvx.slope_strict_mono_adjacent hz_pos hxy hzw hwy
    have h1 := mul_le_mul_of_nonneg_right hsl₁ (sub_pos.mpr hzw).le
    have h2 := mul_lt_mul_of_pos_right (hsl₁.trans_lt hsl₂) (sub_pos.mpr hwy)
    rw [sub_zero, div_mul_cancel₀ _ (sub_pos.mpr hzw).ne'] at h1
    rw [sub_zero, div_mul_cancel₀ _ (sub_pos.mpr hwy).ne'] at h2
    have hmul := mul_lt_mul_of_pos_left (show (f z - f 0) / z * (y - z) < f y - f z by linarith) hb
    have hLHS : b * ((f z - f 0) / z * (y - z)) = a * (f z - f 0) := by
      have hcoef : b / z * (y - z) = a := by rw [hyz_eq, hz_eq]; field_simp [hb.ne', hxy.ne']
      linear_combination (f z - f 0) * hcoef
    have hsum : a * f z + b * f z = f z := by linear_combination f z * hab
    linarith
  · exact hscvx.2 hx_pos (hx_pos.trans hxy) hxy.ne ha hb hab

/-- **Subset Jensen perspective inequality**: for `f` convex on `[0, ∞)` and nonnegative weights
`q, h` on `S : Finset V` with `q i = 0 → h i = 0` on `S` and `0 < ∑ i ∈ S, q i`,
`(∑ i ∈ S, q i) * f ((∑ i ∈ S, h i) / ∑ i ∈ S, q i) ≤ ∑ i ∈ S, q i * f (h i / q i)`. -/
theorem sum_mul_f_div_le {V : Type*} {f : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) f)
    (S : Finset V) {q h : V → ℝ} (hq : ∀ i ∈ S, 0 ≤ q i) (hh : ∀ i ∈ S, 0 ≤ h i)
    (hsupp : ∀ i ∈ S, q i = 0 → h i = 0) (hQ : 0 < ∑ i ∈ S, q i) :
    (∑ i ∈ S, q i) * f ((∑ i ∈ S, h i) / ∑ i ∈ S, q i) ≤ ∑ i ∈ S, q i * f (h i / q i) := by
  have hj := hcvx.map_centerMass_le hq hQ
    (p := fun i ↦ h i / q i) (fun i hi ↦ mem_Ici.mpr (div_nonneg (hh i hi) (hq i hi)))
  have hcm : S.centerMass q (fun i ↦ h i / q i) = (∑ i ∈ S, h i) / ∑ i ∈ S, q i := by
    rw [Finset.centerMass, smul_eq_mul, inv_mul_eq_div]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [smul_eq_mul]
    by_cases hqi : q i = 0 <;> [simp [hqi, hsupp i hi hqi]; exact mul_div_cancel₀ _ hqi]
  rw [hcm, Finset.centerMass, smul_eq_mul, inv_mul_eq_div] at hj
  exact (mul_le_mul_of_nonneg_left hj hQ.le).trans_eq (mul_div_cancel₀ _ hQ.ne')

/-- **Proportionality equality criterion for subset Jensen**: for `f` strictly convex on `[0, ∞)`,
equality holds in `sum_mul_f_div_le` if and only if `h i = ((∑ j ∈ S, h j) / ∑ j ∈ S, q j) * q i`
for all `i ∈ S`. -/
theorem sum_mul_f_div_eq_iff {V : Type*} {f : ℝ → ℝ} (hscvx : StrictConvexOn ℝ (Set.Ici 0) f)
    (S : Finset V) {q h : V → ℝ} (hq : ∀ i ∈ S, 0 ≤ q i) (hh : ∀ i ∈ S, 0 ≤ h i)
    (hsupp : ∀ i ∈ S, q i = 0 → h i = 0) (hQ : 0 < ∑ i ∈ S, q i) :
    (∑ i ∈ S, q i) * f ((∑ i ∈ S, h i) / ∑ i ∈ S, q i) = ∑ i ∈ S, q i * f (h i / q i) ↔
      ∀ i ∈ S, h i = ((∑ j ∈ S, h j) / ∑ j ∈ S, q j) * q i := by
  set Q := ∑ i ∈ S, q i; set H := ∑ i ∈ S, h i
  let w : V → ℝ := fun i ↦ q i / Q; let p : V → ℝ := fun i ↦ h i / q i
  have hw0 : ∀ i ∈ S, 0 ≤ w i := fun i hi ↦ div_nonneg (hq i hi) hQ.le
  have hw1 : ∑ i ∈ S, w i = 1 := by dsimp [w]; rw [← Finset.sum_div, div_self hQ.ne']
  have hmem : ∀ i ∈ S, p i ∈ Set.Ici 0 := fun i hi ↦ mem_Ici.mpr (div_nonneg (hh i hi) (hq i hi))
  have hwp : ∑ i ∈ S, w i • p i = H / Q := by
    simp only [w, p, smul_eq_mul]
    rw [show (∑ i ∈ S, q i / Q * (h i / q i)) = (∑ i ∈ S, q i * (h i / q i)) / Q from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hqi : q i = 0 <;> [simp [hqi, hsupp i hi hqi]; exact mul_div_cancel₀ _ hqi]
  have hwf : ∑ i ∈ S, w i • f (p i) = (∑ i ∈ S, q i * f (h i / q i)) / Q := by
    simp only [w, p, smul_eq_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show (Q * f (H / Q) = ∑ i ∈ S, q i * f (h i / q i)) ↔
    f (∑ i ∈ S, w i • p i) = ∑ i ∈ S, w i • f (p i) by
    rw [hwp, hwf, eq_div_iff hQ.ne', mul_comm _ Q], hscvx.map_sum_eq_iff' hw0 hw1 hmem, hwp]
  refine ⟨fun hprop i hi ↦ ?_, fun hprop i hi hwi ↦ ?_⟩
  · by_cases hqi : q i = 0
    · simp [hqi, hsupp i hi hqi]
    · exact (div_eq_iff hqi).1 (hprop i hi (div_ne_zero hqi hQ.ne'))
  · exact (div_eq_iff fun h0 ↦ hwi (by simp [w, h0])).2 (hprop i hi)

/-- Ratio-form proportionality equality criterion for subset Jensen on `{i ∈ S | 0 < q i}`. -/
theorem sum_mul_f_div_eq_iff_div {V : Type*} {f : ℝ → ℝ}
    (hscvx : StrictConvexOn ℝ (Set.Ici 0) f) (S : Finset V) {q h : V → ℝ}
    (hq : ∀ i ∈ S, 0 ≤ q i) (hh : ∀ i ∈ S, 0 ≤ h i) (hsupp : ∀ i ∈ S, q i = 0 → h i = 0)
    (hQ : 0 < ∑ i ∈ S, q i) :
    (∑ i ∈ S, q i) * f ((∑ i ∈ S, h i) / ∑ i ∈ S, q i) = ∑ i ∈ S, q i * f (h i / q i) ↔
      ∀ i ∈ S, 0 < q i → h i / q i = (∑ j ∈ S, h j) / ∑ j ∈ S, q j := by
  rw [sum_mul_f_div_eq_iff hscvx S hq hh hsupp hQ]
  refine ⟨fun hp i hi hqi ↦ by rw [hp i hi, mul_div_cancel_right₀ _ hqi.ne'], fun hp i hi ↦ ?_⟩
  rcases eq_or_lt_of_le (hq i hi) with hqi | hqi
  · simp [← hqi, hsupp i hi hqi.symm]
  · rw [← hp i hi hqi, div_mul_cancel₀ _ hqi.ne']

/-- **Extended subset Jensen inequality for `fDivShifted`**: valid for any `f` convex on `(0, ∞)`
with `f 1 = 0` and subgradient `a` at `1`, including when `fDivShifted f a 0 = ⊤`. -/
theorem sum_mul_fDivShifted_le {V : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) (S : Finset V) {q h : V → ℝ}
    (hq : ∀ i ∈ S, 0 ≤ q i) (hh : ∀ i ∈ S, 0 ≤ h i) (hsupp : ∀ i ∈ S, q i = 0 → h i = 0)
    (hQ : 0 < ∑ i ∈ S, q i) :
    ENNReal.ofReal (∑ i ∈ S, q i) * fDivShifted f a ((∑ i ∈ S, h i) / ∑ i ∈ S, q i) ≤
      ∑ i ∈ S, ENNReal.ofReal (q i) * fDivShifted f a (h i / q i) := by
  rcases (Finset.sum_nonneg hh).eq_or_lt with hH0 | hH_pos
  · have hh0 : ∀ i ∈ S, h i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hh).1 hH0.symm
    rw [← hH0, zero_div, ENNReal.ofReal_sum_of_nonneg hq, Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun i hi ↦ by simp [hh0 i hi])
  · by_cases htop : fDivShifted f a 0 = ⊤
    · by_cases hzero : ∃ i ∈ S, 0 < q i ∧ h i = 0
      · obtain ⟨i₀, hi₀, hqi₀, hhi₀⟩ := hzero
        have hterm : ENNReal.ofReal (q i₀) * fDivShifted f a (h i₀ / q i₀) = ⊤ := by
          rw [hhi₀, zero_div, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hqi₀).ne']
        exact le_top.trans_eq (top_unique (hterm ▸ Finset.single_le_sum
          (f := fun i ↦ ENNReal.ofReal (q i) * fDivShifted f a (h i / q i))
          (fun _ _ ↦ zero_le) hi₀)).symm
      · push Not at hzero; classical
        set S' := S.filter (fun i ↦ 0 < q i)
        have hq_sum : ∑ i ∈ S', q i = ∑ i ∈ S, q i := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i hi ↦ by
            split_ifs with hqi <;> [rfl; exact (le_antisymm (not_lt.1 hqi) (hq i hi)).symm]
        have hh_sum : ∑ i ∈ S', h i = ∑ i ∈ S, h i := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i hi ↦ by
            split_ifs with hqi <;>
              [rfl; exact (hsupp i hi (le_antisymm (not_lt.1 hqi) (hq i hi))).symm]
        have hpos_mem : ∀ i ∈ S', 0 < h i / q i := fun i hi ↦
          div_pos (lt_of_le_of_ne (hh i (Finset.filter_subset _ _ hi))
            (Ne.symm (hzero i (Finset.filter_subset _ _ hi) (Finset.mem_filter.1 hi).2)))
            (Finset.mem_filter.1 hi).2
        have hcm := (convexOn_sub_subgrad hf a).map_centerMass_le
          (fun i hi ↦ (Finset.mem_filter.1 hi).2.le) (hq_sum.symm ▸ hQ) hpos_mem
        have hcm_eq : S'.centerMass q (fun i ↦ h i / q i) = (∑ i ∈ S, h i) / ∑ i ∈ S, q i := by
          rw [Finset.centerMass, smul_eq_mul, inv_mul_eq_div, hq_sum, ← hh_sum]
          exact congrArg (· / _) (Finset.sum_congr rfl fun i hi ↦ by
            rw [smul_eq_mul, mul_div_cancel₀ _ (Finset.mem_filter.1 hi).2.ne'])
        rw [hcm_eq, Finset.centerMass, smul_eq_mul, inv_mul_eq_div, hq_sum] at hcm
        have hreal := (mul_le_mul_of_nonneg_left hcm hQ.le).trans_eq (mul_div_cancel₀ _ hQ.ne')
        simp only [Function.comp_def, smul_eq_mul] at hreal
        rw [fDivShifted_of_pos f a (div_pos hH_pos hQ), ← ENNReal.ofReal_mul hQ.le]
        refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hq i (Finset.filter_subset _ _ hi))
            (sub_nonneg.mpr (ha _ (hpos_mem i hi))), Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        split_ifs with hqi
        · rw [fDivShifted_of_pos f a (div_pos (lt_of_le_of_ne (hh i hi)
            (Ne.symm (hzero i hi hqi))) hqi), ENNReal.ofReal_mul hqi.le]
        · simp [le_antisymm (not_lt.1 hqi) (hq i hi)]
    · have hfin : ∀ {t : ℝ}, 0 ≤ t → fDivShifted f a t ≠ ⊤ := fun {t} ht0 ↦ by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · exact htop
        · rw [fDivShifted_of_pos f a ht_pos]; exact ENNReal.ofReal_ne_top
      have hf₀_cvx : ConvexOn ℝ (Set.Ici 0) (fun t ↦ (fDivShifted f a t).toReal) := by
        refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩; simp only [smul_eq_mul]
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin hx),
           ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin hy)⟩)
          (fDivShifted_convexOn_Ici hf hf1 ha (mem_Ici.mp hx) (mem_Ici.mp hy) hu hv huv)
        rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin hx))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin hy)), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv] at htr
      have hof : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal (fDivShifted f a t).toReal = fDivShifted f a t :=
        fun {t} ht0 ↦ ENNReal.ofReal_toReal (hfin ht0)
      rw [← hof (div_nonneg (Finset.sum_nonneg hh) hQ.le), ← ENNReal.ofReal_mul hQ.le]
      refine (ENNReal.ofReal_le_ofReal (sum_mul_f_div_le hf₀_cvx S hq hh hsupp hQ)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hq i hi) ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ENNReal.ofReal_mul (hq i hi), hof (div_nonneg (hh i hi) (hq i hi))]

end SubsetJensenAndProportionality

/-! ### Concrete finite-alphabet witnesses on `Fin 2`, `Bool`, and `Fin 3` -/

section Witnesses

/-- **Concrete `Fin 2` divergence witnesses**: for `f(t) = (t - 1)^2` and binary priors
`p = (1/4, 3/4)` and `q = (1/2, 1/2)` on `Fin 2`, `pmfFDiv f p p = 0`, `pmfFDiv f p q = 1/4`,
`0 < pmfFDiv f p q < ⊤`, and disjoint point masses satisfy
`pmfFDiv f (PMF.pure (0 : Fin 2)) (PMF.pure 1) = ⊤`. -/
theorem pmfFDiv_sub_one_sq_fin_two_witness :
    let p : PMF (Fin 2) :=
      (isProbDist_binaryPrior (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).toPMF
    let q : PMF (Fin 2) :=
      (isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    pmfFDiv f p p = 0 ∧ pmfFDiv f p q = 1 / 4 ∧ 0 < pmfFDiv f p q ∧ pmfFDiv f p q < ⊤ ∧
      pmfFDiv f (PMF.pure (0 : Fin 2)) (PMF.pure 1) = ⊤ := by
  let hp := isProbDist_binaryPrior (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  let hq := isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let p : PMF (Fin 2) := hp.toPMF; let q : PMF (Fin 2) := hq.toPMF
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  have hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ by
      have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
        (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
      simp only [smul_eq_mul] at h ⊢
      rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h⟩
  have hf1 : f 1 = 0 := by simp [f]
  have hq0 : q 0 = 1 / 2 := by
    change hq.toPMF 0 = 1 / 2
    rw [IsProbDist.toPMF_apply, binaryPrior_zero]; norm_num [ENNReal.ofReal_div_of_pos]
  have hq1 : q 1 = 1 / 2 := by
    change hq.toPMF 1 = 1 / 2
    rw [IsProbDist.toPMF_apply, binaryPrior_one]; norm_num [ENNReal.ofReal_div_of_pos]
  have hpq : pmfFDiv f p q = 1 / 4 := by
    rw [pmfFDiv_eq_ofReal_sum hf_cvx hf1
      (((show Continuous f by fun_prop).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      fun i _ ↦ by fin_cases i <;> simp [PMF.mem_support_iff, hq0, hq1], Fin.sum_univ_two,
      ite_eq_right (by rw [hq0]; norm_num), ite_eq_right (by rw [hq1]; norm_num),
      show (p 0).toReal = 1 / 4 by simp [p], show (p 1).toReal = 3 / 4 by simp [p]; norm_num,
      show (q 0).toReal = 1 / 2 by simp [q], show (q 1).toReal = 1 / 2 by simp [q]; norm_num]
    norm_num [f, ENNReal.ofReal_div_of_pos]
  refine ⟨pmfFDiv_self hf1 p, hpq, by rw [hpq]; exact ENNReal.div_pos one_ne_zero (by norm_num),
    by rw [hpq]; exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num),
    pmfFDiv_of_not_support_subset f fun h ↦ by
      have : (0 : Fin 2) ∈ (PMF.pure (1 : Fin 2)).support := h (by simp); simp at this⟩

/-- **Boolean interior non-vacuity witness**: on `Bool`, comparing `PMF.pure true` and
`PMF.uniformFintype Bool` under `f(t) = t * Real.log t` gives
`0 < pmfFDiv f p q = ENNReal.ofReal (Real.log 2) < ⊤`. -/
theorem exists_bool_pmfFDiv_pos_lt_top :
    ∃ (p q : PMF Bool), pmfFDiv (fun t ↦ t * Real.log t) p p = 0 ∧
      pmfFDiv (fun t ↦ t * Real.log t) p q = ENNReal.ofReal (Real.log 2) ∧
      0 < pmfFDiv (fun t ↦ t * Real.log t) p q ∧
      pmfFDiv (fun t ↦ t * Real.log t) p q < ⊤ := by
  let p : PMF Bool := PMF.pure true; let q : PMF Bool := PMF.uniformFintype Bool
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : (fun t : ℝ ↦ t * Real.log t) 1 = 0 := by simp
  have hcont0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 ((0 : ℝ) * Real.log 0)) := by
    simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpq : pmfFDiv (fun t ↦ t * Real.log t) p q = ENNReal.ofReal (Real.log 2) := by
    rw [pmfFDiv_eq_ofReal_sum hcvx hf1 hcont0 (by simp [p, q]), Fintype.sum_bool,
      ite_eq_right (by simp [q]), ite_eq_right (by simp [q]),
      show (q false).toReal = 1 / 2 by simp [q, ENNReal.toReal_inv],
      show (q true).toReal = 1 / 2 by simp [q, ENNReal.toReal_inv],
      show (p false).toReal = 0 by simp [p], show (p true).toReal = 1 by simp [p]]
    norm_num [Real.log_inv]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 / 2)) 2, h2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine ⟨p, q, pmfFDiv_self hf1 p, hpq,
    by rw [hpq, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num),
    by rw [hpq]; exact ENNReal.ofReal_lt_top⟩

/-- **Proportional allocation minimization witness on `Fin 3`**: on `S = {0, 1}` with reference
weights `q = (1/4, 1/4, 1/2)` and quadratic generator `f(t) = (t - 1)^2`, the proportional
allocation `h' = (1/3, 1/3, 1/3)` achieves subset Jensen equality while the non-proportional
allocation `h = (1/6, 1/2, 1/3)` with the same mass on `S` incurs strictly larger divergence. -/
theorem exists_fin_three_proportional_min_witness :
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let S : Finset (Fin 3) := {0, 1}
    let q : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 4 else if i = 1 then 1 / 4 else 1 / 2
    let h' : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let h : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 6 else if i = 1 then 1 / 2 else 1 / 3
    ProbabilityTheory.IsProbDist q ∧ ProbabilityTheory.IsProbDist h' ∧
      ProbabilityTheory.IsProbDist h ∧
      (∑ i ∈ S, q i) * f ((∑ i ∈ S, h' i) / ∑ i ∈ S, q i) = ∑ i ∈ S, q i * f (h' i / q i) ∧
      (∑ i ∈ S, q i) * f ((∑ i ∈ S, h i) / ∑ i ∈ S, q i) < ∑ i ∈ S, q i * f (h i / q i) := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2; let S : Finset (Fin 3) := {0, 1}
  let q : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 4 else if i = 1 then 1 / 4 else 1 / 2
  let h' : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let h : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 6 else if i = 1 then 1 / 2 else 1 / 3
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [q], by rw [Fin.sum_univ_three]; norm_num [q]⟩,
    ⟨fun i ↦ by norm_num [h'], by rw [Fin.sum_univ_three]; norm_num [h']⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [h], by rw [Fin.sum_univ_three]; norm_num [h]⟩, ?_, ?_⟩
  · rw [Finset.sum_pair (by decide)]; norm_num [q, h', f]
  · rw [Finset.sum_pair (by decide)]; norm_num [q, h, f]

end Witnesses

end InformationTheory
