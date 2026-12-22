module

public import PaperLib.Probability.StochasticCalculus.CagladVariation
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backward Time-Averages and Stieltjes Convergence for Càglàd Bounded-Variation Paths

This module develops the deterministic backward-mollification calculus for real-valued càglàd
locally-bounded-variation trajectories $f \in \mathcal{D}^l_{\mathrm{BV}, 0}$ vanishing at zero
(`ProbabilityTheory.IsCagladBVZero`), proved under standard Lean axioms. For $\varepsilon > 0$,
the backward time-average
$\bar f_\varepsilon(s) = \varepsilon^{-1} \int_{(s - \varepsilon)_+}^s f(u)\,du$ is continuous in
$s$, bounded by $V_f(T)$ on $[0, T]$, converges pointwise to $f(s)$ as $\varepsilon \downarrow 0$,
and satisfies the Stieltjes-plus-jump convergence theorem against
$w'(y_s + \bar f_\varepsilon(s))$ for any continuous $y$ and $w \in C^1(\mathbb{R})$.

## Main declarations

- `ProbabilityTheory.cagladBackwardAvg`, `ProbabilityTheory.cagladBackwardAvg_def`,
  `ProbabilityTheory.cagladBackwardAvg_apply`, `ProbabilityTheory.cagladBackwardAvg_zero`:
  backward time-average $\bar f_\varepsilon(s)$ and basic identities.
- `ProbabilityTheory.continuous_cagladBackwardAvg`, `ProbabilityTheory.abs_cagladBackwardAvg_le`,
  `ProbabilityTheory.cagladBackwardAvg_eq_sub`,
  `ProbabilityTheory.cagladBackwardAvg_eq_integral_Ioc_diff`: continuity, uniform variation bound,
  and difference-quotient integral representation.
- `ProbabilityTheory.tendsto_cagladBackwardAvg`: pointwise convergence
  $\bar f_\varepsilon(s) \to f(s)$ as $\varepsilon \downarrow 0$.
- `ProbabilityTheory.tendsto_integral_deriv_mul_cagladBackwardDiff`: Stieltjes-plus-jump
  convergence of backward difference quotients against $w'(y_s + \bar f_\varepsilon(s))$.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section DeterministicBackwardAvg

/-- Any continuous function $g : \mathbb{R} \to \mathbb{R}$ admits a nonnegative uniform bound
on $[-B, B]$. -/
lemma exists_bound_abs_Icc {g : ℝ → ℝ} (hg : Continuous g) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (-B) B, |g x| ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      (continuous_abs.comp hg).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hC x hx : |g x| ≤ C).trans (le_max_left _ _)⟩

/-- Backward time-average $\bar f_\varepsilon(s) = \varepsilon^{-1}
\int_{(s - \varepsilon)_+}^s f(u)\,du$ of a trajectory $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$. -/
def cagladBackwardAvg (f : ℝ≥0 → ℝ) (ε s : ℝ≥0) : ℝ :=
  (ε : ℝ)⁻¹ * ∫ u in ((s - ε : ℝ≥0) : ℝ)..(s : ℝ), f u.toNNReal

/-- Definitional formula for `ProbabilityTheory.cagladBackwardAvg`. -/
theorem cagladBackwardAvg_def (f : ℝ≥0 → ℝ) :
    cagladBackwardAvg f = fun (ε s : ℝ≥0) ↦
      (ε : ℝ)⁻¹ * ∫ u in ((s - ε : ℝ≥0) : ℝ)..(s : ℝ), f u.toNNReal := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.cagladBackwardAvg`. -/
@[simp, grind =]
theorem cagladBackwardAvg_apply (f : ℝ≥0 → ℝ) (ε s : ℝ≥0) :
    cagladBackwardAvg f ε s =
      (ε : ℝ)⁻¹ * ∫ u in ((s - ε : ℝ≥0) : ℝ)..(s : ℝ), f u.toNNReal := by rfl

/-- The backward time-average vanishes at $s = 0$. -/
theorem cagladBackwardAvg_zero (f : ℝ≥0 → ℝ) (ε : ℝ≥0) :
    cagladBackwardAvg f ε 0 = 0 := by simp [cagladBackwardAvg_apply]

private lemma coe_tsub_eq_max (s ε : ℝ≥0) :
    ((s - ε : ℝ≥0) : ℝ) = max 0 ((s : ℝ) - (ε : ℝ)) := by
  by_cases h : ε ≤ s
  · rw [NNReal.coe_sub h, max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
  · have hlt := (lt_of_not_ge h).le
    rw [tsub_eq_zero_of_le hlt, NNReal.coe_zero,
      max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hlt))]

/-- Every trajectory $f \in \mathcal{D}^l_{\mathrm{BV}, 0}$ is Borel measurable. -/
lemma measurable_of_isCagladBVZero {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    Measurable f := by
  rw [show f = fun t ↦ cagladPosPart f t - cagladNegPart f t from
    funext fun t ↦ (cagladPosPart_sub_cagladNegPart f t).symm]
  exact (monotone_cagladPosPart hf.locallyBoundedVariationOn).measurable.sub
    (monotone_cagladNegPart hf.locallyBoundedVariationOn).measurable

/-- Any shifted trajectory $u \mapsto f(u_+ - \varepsilon)$ of
$f \in \mathcal{D}^l_{\mathrm{BV}, 0}$ is locally Lebesgue integrable on $\mathbb{R}$. -/
lemma locallyIntegrable_toNNReal_sub {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (ε : ℝ≥0) :
    LocallyIntegrable (fun u : ℝ ↦ f (u.toNNReal - ε)) volume := by
  have hm := (measurable_of_isCagladBVZero hf).comp
    ((continuous_id.sub continuous_const : Continuous (fun t : ℝ≥0 ↦ t - ε)).measurable.comp
      measurable_real_toNNReal)
  rw [locallyIntegrable_iff]; intro k hk
  obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hk.isBounded
  refine IntegrableOn.of_bound hk.measure_lt_top hm.aestronglyMeasurable
    (cagladTotalVar f (max B 0).toNNReal) ((ae_restrict_mem hk.measurableSet).mono fun u hu ↦ ?_)
  have hu_le : |u| ≤ max B 0 :=
    (by simpa [Real.dist_eq] using hB hu : |u| ≤ B).trans (le_max_left _ _)
  simpa [Real.norm_eq_abs] using hf.abs_le_cagladTotalVar
    (tsub_le_self.trans (Real.toNNReal_le_toNNReal ((le_abs_self u).trans hu_le)))

private lemma intervalIntegrable_toNNReal {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (ε : ℝ≥0) (a b : ℝ) : IntervalIntegrable (fun u : ℝ ↦ f (u.toNNReal - ε)) volume a b :=
  ((locallyIntegrable_toNNReal_sub hf ε).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma intervalIntegrable_toNNReal_zero {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (a b : ℝ) : IntervalIntegrable (fun u : ℝ ↦ f u.toNNReal) volume a b := by
  simpa only [tsub_zero] using intervalIntegrable_toNNReal hf 0 a b

/-- Difference-of-primitives representation of `ProbabilityTheory.cagladBackwardAvg`. -/
lemma cagladBackwardAvg_eq_sub {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (ε s : ℝ≥0) :
    cagladBackwardAvg f ε s = (ε : ℝ)⁻¹ * ((∫ u in (0 : ℝ)..(s : ℝ), f u.toNNReal) -
      ∫ u in (0 : ℝ)..((s - ε : ℝ≥0) : ℝ), f u.toNNReal) := by
  rw [cagladBackwardAvg_apply]; congr 1
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_toNNReal_zero hf 0 _) (intervalIntegrable_toNNReal_zero hf _ s)))

/-- For every $\varepsilon \ge 0$ and $f \in \mathcal{D}^l_{\mathrm{BV}, 0}$, the backward
time-average $s \mapsto \bar f_\varepsilon(s)$ is continuous on $\mathbb{R}_{\ge 0}$. -/
lemma continuous_cagladBackwardAvg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (ε : ℝ≥0) :
    Continuous (cagladBackwardAvg f ε) := by
  have hc := intervalIntegral.continuous_primitive (intervalIntegrable_toNNReal_zero hf) 0
  rw [show cagladBackwardAvg f ε = fun s ↦ _ from funext (cagladBackwardAvg_eq_sub hf ε)]
  exact ((hc.comp NNReal.continuous_coe).sub
    (hc.comp (NNReal.continuous_coe.comp (continuous_id.sub continuous_const)))).const_mul _

/-- Multiplying an `nnvolume`-integrable function on $(0, t]$ by a bounded measurable factor
preserves `IntegrableOn`. -/
lemma integrableOn_bdd_mul_Ioc {g h : ℝ≥0 → ℝ} {t : ℝ≥0} {M : ℝ}
    (hgm : AEStronglyMeasurable g (nnvolume.restrict (Ioc 0 t))) (hg : ∀ s ∈ Ioc 0 t, |g s| ≤ M)
    (hh : IntegrableOn h (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ g s * h s) (Ioc 0 t) nnvolume :=
  (hh.norm.const_mul M).mono' (hgm.mul hh.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hg s hs) (abs_nonneg _))

/-- For $\varepsilon > 0$ and $f \in \mathcal{D}^l_{\mathrm{BV}, 0}$, the backward difference
quotient $(f(s) - f((s - \varepsilon)_+)) / \varepsilon$ is `nnvolume`-integrable on $(0, T]$. -/
lemma integrableOn_cagladBackwardDiff {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    {ε : ℝ≥0} (hε : 0 < ε) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ (f s - f (s - ε)) / (ε : ℝ)) (Ioc 0 T) nnvolume :=
  IntegrableOn.of_bound (measure_Ioc_lt_top.trans_le le_top)
    (((measurable_of_isCagladBVZero hf).sub ((measurable_of_isCagladBVZero hf).comp
      (continuous_id.sub continuous_const).measurable)).div_const _).aestronglyMeasurable
    (2 * cagladTotalVar f T / (ε : ℝ)) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (NNReal.coe_pos.mpr hε)]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans ((add_le_add
        (hf.abs_le_cagladTotalVar hs.2) (hf.abs_le_cagladTotalVar
          (tsub_le_self.trans hs.2))).trans_eq (two_mul _).symm)) ε.coe_nonneg)

/-- Uniform variation bound $|\bar f_\varepsilon(s)| \le V_f(T)$ for $0 \le s \le T$ and
$\varepsilon > 0$. -/
lemma abs_cagladBackwardAvg_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    {ε s T : ℝ≥0} (hε : 0 < ε) (hs : s ≤ T) :
    |cagladBackwardAvg f ε s| ≤ cagladTotalVar f T := by
  have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hle : ((s - ε : ℝ≥0) : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr tsub_le_self
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := ((s - ε : ℝ≥0) : ℝ))
    (b := (s : ℝ)) (f := fun u ↦ f u.toNNReal) fun u hu ↦ by
      rw [Set.uIoc_of_le hle] at hu
      simpa [Real.norm_eq_abs] using hf.abs_le_cagladTotalVar
        (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (NNReal.coe_le_coe.mpr hs)))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hint
  have hsub : (s : ℝ) - ((s - ε : ℝ≥0) : ℝ) ≤ (ε : ℝ) := by
    rw [coe_tsub_eq_max]; linarith [le_max_right (0 : ℝ) ((s : ℝ) - (ε : ℝ))]
  rw [cagladBackwardAvg_apply, abs_mul, abs_of_pos (inv_pos.mpr hεr)]
  exact (mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left hsub
    (cagladTotalVar_nonneg f T))) (inv_nonneg.mpr hεr.le)).trans_eq (by field_simp)

private lemma abs_inv_mul_integral_sub_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    {a b c ρ : ℝ} (hab : a < b) (hbd : ∀ u ∈ Set.uIoc a b, |f u.toNNReal - c| ≤ ρ) :
    |(b - a)⁻¹ * (∫ u in a..b, f u.toNNReal) - c| ≤ ρ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : (b - a)⁻¹ * (∫ u in a..b, f u.toNNReal) - c =
      (b - a)⁻¹ * ∫ u in a..b, (f u.toNNReal - c) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_toNNReal_zero hf a b)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_sub]
    field_simp
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u ↦ f u.toNNReal - c) (a := a) (b := b) fun u hu ↦ by
      simpa [Real.norm_eq_abs] using hbd u hu
  rw [Real.norm_eq_abs, abs_of_nonneg hba.le] at h1
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hba)]
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hba.le)).trans_eq (by field_simp)

private lemma abs_cagladBackwardAvg_sub_le_of_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    {ε s : ℝ≥0} (hε : 0 < ε) (hεs : ε ≤ s) {c ρ : ℝ}
    (hbd : ∀ u ∈ Set.uIoc ((s - ε : ℝ≥0) : ℝ) (s : ℝ), |f u.toNNReal - c| ≤ ρ) :
    |cagladBackwardAvg f ε s - c| ≤ ρ := by
  have hsub : (s : ℝ) - ((s - ε : ℝ≥0) : ℝ) = (ε : ℝ) := by rw [NNReal.coe_sub hεs]; ring
  have h := abs_inv_mul_integral_sub_le hf (sub_pos.mp (hsub.symm ▸ NNReal.coe_pos.mpr hε)) hbd
  rwa [hsub] at h

/-- Pointwise convergence of the backward average $\bar f_\varepsilon(s) \to f(s)$ as
$\varepsilon \downarrow 0$ for every $s \ge 0$ and every
$f \in \mathcal{D}^l_{\mathrm{BV}, 0}$. -/
theorem tendsto_cagladBackwardAvg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (s : ℝ≥0) :
    Tendsto (fun ε : ℝ≥0 ↦ cagladBackwardAvg f ε s) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f s)) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [hf.apply_zero]
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
    obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hf.isCaglad.isLeftContinuous s).tendsto (δ / 2) (half_pos hδ)
    refine ⟨min (s : ℝ) r, lt_min (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)) hr_pos,
      fun {ε} hε_pos hε_dist ↦ ?_⟩
    have hε_lt : (ε : ℝ) < min (s : ℝ) r := by
      simpa [NNReal.dist_eq, abs_of_nonneg ε.coe_nonneg] using hε_dist
    have hε_s : ε < s := NNReal.coe_lt_coe.mp (hε_lt.trans_le (min_le_left _ _))
    refine (abs_cagladBackwardAvg_sub_le_of_le hf hε_pos hε_s.le fun u hu ↦ ?_).trans_lt
      (half_lt_self hδ)
    rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr tsub_le_self), NNReal.coe_sub hε_s.le] at hu
    rcases eq_or_lt_of_le (Real.toNNReal_le_iff_le_coe.mpr hu.2) with rfl | hlt
    · simp [(half_pos hδ).le]
    · have hdist : dist u.toNNReal s < r := by
        rw [NNReal.dist_eq, Real.coe_toNNReal u
          (le_trans (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hε_s.le)) hu.1.le),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
        linarith [hu.1, hε_lt.trans_le (min_le_right _ _)]
      exact (by simpa [Real.dist_eq] using hr hlt hdist : |f u.toNNReal - f s| < δ / 2).le

private lemma tendsto_cagladRightAvg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (r : ℝ≥0) :
    Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ * ∫ v in (r : ℝ)..((r : ℝ) + (h : ℝ)), f v.toNNReal)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (Function.rightLim f r)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hf.isCaglad.tendsto_nhdsGT_rightLim r) (δ / 2) (half_pos hδ)
  refine ⟨η, hη_pos, fun {h} hh_pos hh_dist ↦ ?_⟩
  have hh_lt : (h : ℝ) < η := by
    simpa [NNReal.dist_eq, abs_of_nonneg h.coe_nonneg] using hh_dist
  have h1 := abs_inv_mul_integral_sub_le hf
    (lt_add_of_pos_right (r : ℝ) (NNReal.coe_pos.mpr hh_pos)) fun v hv ↦ by
      rw [Set.uIoc_of_le (le_add_of_nonneg_right h.coe_nonneg)] at hv
      have hdist : dist v.toNNReal r < η := by
        rw [NNReal.dist_eq, Real.coe_toNNReal v (le_trans r.coe_nonneg hv.1.le),
          abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
        linarith [hv.2, hh_lt]
      exact (by simpa [Real.dist_eq] using hη (Real.lt_toNNReal_iff_coe_lt.mpr hv.1) hdist :
        |f v.toNNReal - Function.rightLim f r| < δ / 2).le
  rw [add_sub_cancel_left] at h1; exact (Real.dist_eq _ _ ▸ h1).trans_lt (half_lt_self hδ)

private lemma tendsto_nhdsGT_mul_const (c : ℝ≥0) (hc : 0 < c) :
    Tendsto (fun ε : ℝ≥0 ↦ ε * c) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ≥0)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa only [zero_mul] using
        ((continuous_mul_const c : Continuous (fun ε : ℝ≥0 ↦ ε * c)).tendsto 0).mono_left
          nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun _ hε ↦ mul_pos hε hc⟩

private lemma tendsto_cagladBackwardAvg_add_mul {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (r : ℝ≥0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ≥0 ↦ cagladBackwardAvg f ε (r + ε * u.toNNReal))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (f r + u * cagladJump f r)) := by
  have hu_nn : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1.le
  have h1u_coe : ((1 - u).toNNReal : ℝ) = 1 - u :=
    Real.coe_toNNReal (1 - u) (sub_pos.mpr hu.2).le
  have hR_lim : Tendsto (fun ε : ℝ≥0 ↦
      u * ((ε : ℝ) * u)⁻¹ * ∫ v in (r : ℝ)..((r : ℝ) + (ε : ℝ) * u), f v.toNNReal)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (u * Function.rightLim f r)) :=
    (((tendsto_cagladRightAvg hf r).comp
        (tendsto_nhdsGT_mul_const u.toNNReal (Real.toNNReal_pos.mpr hu.1))).const_mul u).congr'
      (eventually_nhdsWithin_of_forall fun ε _ ↦ by
        rw [Function.comp_apply, NNReal.coe_mul, hu_nn, ← mul_assoc])
  by_cases hr0 : r = 0
  · subst hr0
    rw [show f (0 : ℝ≥0) + u * cagladJump f 0 = u * Function.rightLim f 0 by
      rw [hf.apply_zero, cagladJump_apply, hf.apply_zero, sub_zero, zero_add]]
    refine hR_lim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hle : ε * u.toNNReal ≤ ε := mul_le_of_le_one_right ε.coe_nonneg
      (NNReal.coe_le_coe.mp (by rw [hu_nn]; exact hu.2.le))
    dsimp only [cagladBackwardAvg]
    rw [NNReal.coe_zero, zero_add, zero_add, tsub_eq_zero_of_le hle, NNReal.coe_zero,
      NNReal.coe_mul, hu_nn]; field_simp [hu.1.ne', (NNReal.coe_pos.mpr hε).ne']
  · have hsum_lim := (((tendsto_cagladBackwardAvg hf r).comp (tendsto_nhdsGT_mul_const
      (1 - u).toNNReal (Real.toNNReal_pos.mpr (sub_pos.mpr hu.2)))).const_mul (1 - u)).add
      hR_lim
    rw [show (1 - u) * f r + u * Function.rightLim f r = f r + u * cagladJump f r by
      rw [cagladJump_apply]; ring] at hsum_lim
    refine hsum_lim.congr' (Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (pos_iff_ne_zero.mpr hr0)) fun ε hε ↦ ?_)
    have hε1u_le : ε * (1 - u).toNNReal ≤ r := le_trans (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, h1u_coe]
      nlinarith [ε.coe_nonneg, hu.1.le]) hε.2.le
    have hε_sub : (r + ε * u.toNNReal) - ε = r - ε * (1 - u).toNNReal := by
      apply NNReal.coe_injective
      have hle1 : ε ≤ r + ε * u.toNNReal := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, hu_nn]
        nlinarith [NNReal.coe_le_coe.mpr hε.2.le, ε.coe_nonneg, hu.1.le]
      rw [NNReal.coe_sub hle1, NNReal.coe_add, NNReal.coe_mul, hu_nn,
        NNReal.coe_sub hε1u_le, NNReal.coe_mul, h1u_coe]; ring
    dsimp only [cagladBackwardAvg, Function.comp_def]
    rw [hε_sub, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hu_nn,
      ← intervalIntegral.integral_add_adjacent_intervals (b := (r : ℝ))
        (intervalIntegrable_toNNReal_zero hf ((r - ε * (1 - u).toNNReal : ℝ≥0) : ℝ) r)
        (intervalIntegrable_toNNReal_zero hf (r : ℝ) ((r : ℝ) + (ε : ℝ) * u)), mul_add]
    congr 1
    · rw [h1u_coe]; field_simp [(sub_pos.mpr hu.2).ne', (NNReal.coe_pos.mpr hε.1).ne']
    · field_simp [hu.1.ne', (NNReal.coe_pos.mpr hε.1).ne']

private lemma setIntegral_nnvolume_Ioc_eq_intervalIntegral {g : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (hab : a ≤ b) (hg : Measurable g) :
    ∫ s in Ioc a b, g s ∂nnvolume = ∫ u in (a : ℝ)..(b : ℝ), g u.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hmap : ∫ u in Ioc (a : ℝ) (b : ℝ), g u.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫ s in (((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ)), g (s : ℝ).toNNReal ∂nnvolume :=
    setIntegral_map measurableSet_Ioc (hg.comp measurable_real_toNNReal).aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable
  rw [map_coe_nnvolume] at hmap
  change ∫ u, g u.toNNReal ∂((volume.restrict (Ici 0)).restrict (Ioc (a : ℝ) (b : ℝ))) = _ at hmap
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr fun (x : ℝ) (hx : x ∈ Ioc (a : ℝ) (b : ℝ)) ↦ le_trans a.coe_nonneg hx.1.le,
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b by
      ext s; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]] at hmap
  rw [hmap]; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp

private lemma exists_bound_deriv_cagladBackwardAvg {f y : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (hy : Continuous y) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ε s : ℝ≥0}, 0 < ε → s ≤ T →
      |deriv w (y s + cagladBackwardAvg f ε s)| ≤ M := by
  obtain ⟨By, hBy⟩ := (isCompact_Icc.image (continuous_abs.comp hy)).bddAbove
  obtain ⟨M, hM, hMw⟩ :=
    exists_bound_abs_Icc (hw.continuous_deriv le_rfl) (max By 0 + cagladTotalVar f T)
  exact ⟨M, hM, fun {ε s} hε hs ↦ hMw _ (abs_le.mp ((abs_add_le _ _).trans (add_le_add
    ((hBy ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left By 0))
    (abs_cagladBackwardAvg_le hf hε hs))))⟩

private lemma setIntegral_Ioc_ite_sub_le (g : ℝ≥0 → ℝ) (ε r T : ℝ≥0) :
    ∫ s in Ioc 0 T, (if s - ε ≤ r ∧ r < s then g s else 0) ∂nnvolume =
      ∫ s in Ioc r (min T (r + ε)), g s ∂nnvolume := by
  have hsub : Ioc r (min T (r + ε)) ⊆ Ioc 0 T :=
    fun s hs ↦ ⟨lt_of_le_of_lt zero_le hs.1, hs.2.trans (min_le_left _ _)⟩
  refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans
    (by rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub])
  by_cases hmem : s ∈ Ioc r (min T (r + ε))
  · rw [indicator_of_mem hmem,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨tsub_le_iff_right.mpr (hmem.2.trans (min_le_right _ _)),
        hmem.1⟩ h]
  · rw [indicator_of_notMem hmem,
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2, le_min hs.2 (tsub_le_iff_right.mp h.1)⟩ hmem]

private lemma abs_inv_mul_setIntegral_Ioc_le {g : ℝ≥0 → ℝ} {ε r T : ℝ≥0} {M : ℝ}
    (hε : 0 < ε) (hr : r ≤ T) (hM : 0 ≤ M)
    (hbd : ∀ s ∈ Ioc r (min T (r + ε)), |g s| ≤ M) :
    (ε : ℝ)⁻¹ * |∫ s in Ioc r (min T (r + ε)), g s ∂nnvolume| ≤ M := by
  have hint := norm_setIntegral_le_of_norm_le_const (f := g) (s := Ioc r (min T (r + ε)))
    (measure_Ioc_lt_top (μ := nnvolume)) fun s hs ↦ by simpa [Real.norm_eq_abs] using hbd s hs
  rw [Real.norm_eq_abs, Measure.real_def] at hint
  have hvol : (nnvolume (Ioc r (min T (r + ε)))).toReal ≤ (ε : ℝ) := by
    rw [nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub (le_min hr le_self_add)]
    have h1 := NNReal.coe_le_coe.mpr (min_le_right T (r + ε))
    rw [NNReal.coe_add] at h1; linarith
  have hε0 := (NNReal.coe_pos.mpr hε).ne'
  exact (mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left hvol hM))
    (inv_nonneg.mpr ε.coe_nonneg)).trans_eq (by field_simp)

/-- Any continuous Stieltjes function on $\mathbb{R}_{\ge 0}$ induces an atomless measure. -/
lemma nullSingletonClass_of_continuous_stieltjes (L : StieltjesFunction ℝ≥0)
    (hL : Continuous L) : NullSingletonClass L.measure :=
  ⟨fun t ↦ by
    rw [StieltjesFunction.measure_singleton, hL.continuousAt.continuousWithinAt.leftLim_eq,
      sub_self, ENNReal.ofReal_zero]⟩

private lemma tendsto_integral_stieltjes_backwardDiff
    {f y : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (hy : Continuous y) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (L : StieltjesFunction ℝ≥0) (hL_cont : Continuous L) (T : ℝ≥0) :
    Tendsto (fun ε : ℝ≥0 ↦ ∫ s in Ioc 0 T,
        deriv w (y s + cagladBackwardAvg f ε s) * ((L s - L (s - ε)) / (ε : ℝ)) ∂nnvolume)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (∫ s in Ioc 0 T, deriv w (y s + f s) ∂L.measure)) := by
  have hw'_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  obtain ⟨M, hM0, hg_bd⟩ := exists_bound_deriv_cagladBackwardAvg hf hy hw T
  let g (ε s : ℝ≥0) : ℝ := deriv w (y s + cagladBackwardAvg f ε s)
  have hnull := nullSingletonClass_of_continuous_stieltjes L hL_cont
  have hL_fin (S : Set ℝ≥0) (hS : S ⊆ Icc 0 T) : L.measure S < ⊤ := (measure_mono hS).trans_lt
    (by rw [StieltjesFunction.measure_Icc]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (L.measure.restrict (Ico (0 : ℝ≥0) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hL_fin _ Ico_subset_Icc_self⟩
  have : IsFiniteMeasure (nnvolume.restrict (Ioc (0 : ℝ≥0) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (L.measure.restrict (Ioo (0 : ℝ≥0) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hL_fin _ Ioo_subset_Icc_self⟩
  have hfub (ε : ℝ≥0) (hε : 0 < ε) :
      ∫ s in Ioc 0 T, g ε s * ((L s - L (s - ε)) / (ε : ℝ)) ∂nnvolume =
        ∫ r in Ico 0 T,
          ((ε : ℝ)⁻¹ * ∫ s in Ioc r (min T (r + ε)), g ε s ∂nnvolume) ∂L.measure := by
    let F : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦
      g ε p.1 * (ε : ℝ)⁻¹ * (if p.1 - ε ≤ p.2 ∧ p.2 < p.1 then (1 : ℝ) else 0)
    have hF_meas : Measurable F :=
      (((hw'_cont.comp (hy.add (continuous_cagladBackwardAvg hf ε))).measurable.comp
        measurable_fst).mul_const _).mul (Measurable.ite ((measurableSet_le
        (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)) measurable_const measurable_const)
    have hF_int : Integrable F
        ((nnvolume.restrict (Ioc 0 T)).prod (L.measure.restrict (Ico 0 T))) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable (M * (ε : ℝ)⁻¹)
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
          fun ⟨s, r⟩ hs ↦ by
            dsimp only [F, g]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr ε.coe_nonneg)]
            have h1 : |if s - ε ≤ r ∧ r < s then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
            simpa [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_right (hg_bd hε hs.2)
              (inv_nonneg.mpr ε.coe_nonneg)) h1 (abs_nonneg _) (by positivity))
    have hL_side : (∫ s in Ioc 0 T, (∫ r in Ico 0 T, F (s, r) ∂L.measure) ∂nnvolume) =
        ∫ s in Ioc 0 T, g ε s * ((L s - L (s - ε)) / (ε : ℝ)) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hsub : Ico (s - ε) s ⊆ Ico 0 T := fun r hr ↦ ⟨zero_le, hr.2.trans_le hs.2⟩
        rw [show (fun r : ℝ≥0 ↦ F (s, r)) =
            fun r ↦ (g ε s * (ε : ℝ)⁻¹) * (Ico (s - ε) s).indicator (fun _ ↦ (1 : ℝ)) r from by
          ext r; dsimp only [F]; split_ifs with hr <;>
            [rw [indicator_of_mem hr, mul_one]; rw [indicator_of_notMem hr, mul_zero]],
          integral_const_mul, setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          StieltjesFunction.measure_Ico, hL_cont.continuousAt.continuousWithinAt.leftLim_eq,
          hL_cont.continuousAt.continuousWithinAt.leftLim_eq,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (L.mono tsub_le_self)), div_eq_mul_inv]; ring
    have hR_side : (∫ r in Ico 0 T, (∫ s in Ioc 0 T, F (s, r) ∂nnvolume) ∂L.measure) =
        ∫ r in Ico 0 T,
          ((ε : ℝ)⁻¹ * ∫ s in Ioc r (min T (r + ε)), g ε s ∂nnvolume) ∂L.measure :=
      setIntegral_congr_fun measurableSet_Ico fun r _ ↦ by
        rw [show (fun s : ℝ≥0 ↦ F (s, r)) =
            fun s ↦ if s - ε ≤ r ∧ r < s then g ε s * (ε : ℝ)⁻¹ else 0 from by
          ext s; dsimp only [F]; split_ifs <;> simp,
          setIntegral_Ioc_ite_sub_le (fun s ↦ g ε s * (ε : ℝ)⁻¹) ε r T,
          integral_mul_const, mul_comm]
    rw [← hL_side, ← integral_prod F hF_int, integral_prod_symm F hF_int, hR_side]
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := L.measure)).symm]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrableOn_const (hs := (hL_fin _ Ioo_subset_Icc_self).ne) (hC := by simp)) ?_).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      ((hfub ε hε).trans (setIntegral_congr_set Ioo_ae_eq_Ico.symm)).symm)
  · refine eventually_nhdsWithin_of_forall fun ε _ ↦ ?_
    let Φ : ℝ≥0 → ℝ≥0 → ℝ := fun r s ↦ if s - ε ≤ r ∧ r < s then g ε s else 0
    have hΦ_meas : Measurable (Function.uncurry Φ) :=
      Measurable.ite
        ((measurableSet_le (measurable_snd.sub measurable_const) measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_snd))
        ((hw'_cont.comp (hy.add (continuous_cagladBackwardAvg hf ε))).measurable.comp
          measurable_snd) measurable_const
    rw [show (fun r : ℝ≥0 ↦ (ε : ℝ)⁻¹ * ∫ s in Ioc r (min T (r + ε)), g ε s ∂nnvolume) =
        fun r : ℝ≥0 ↦ (ε : ℝ)⁻¹ * ∫ s in Ioc 0 T, Φ r s ∂nnvolume from
      funext fun r ↦ by rw [setIntegral_Ioc_ite_sub_le (g ε) ε r T]]
    exact (hΦ_meas.stronglyMeasurable.integral_prod_right'.measurable.const_mul
      _).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ (ae_restrict_mem measurableSet_Ioo).mono
      fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε))]
        exact abs_inv_mul_setIntegral_Ioc_le hε hr.2.le hM0 fun s hs ↦
          hg_bd hε (hs.2.trans (min_le_left _ _))
  · let J : Set ℝ≥0 := {r : ℝ≥0 | r < T ∧ cagladJump f r ≠ 0}
    have hnotJ : ∀ᵐ r ∂(L.measure.restrict (Ioo 0 T)), r ∉ J := by
      rw [ae_iff, show {a : ℝ≥0 | ¬ a ∉ J} = J by ext; simp,
        Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null inter_subset_left (((summable_ite_lt_abs_cagladJump
        hf T).countable_support.mono fun r hr ↦ by
          simp [Function.mem_support, hr.1, hr.2]).measure_zero L.measure)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnotJ] with r hr hrJ
    have hj0 : cagladJump f r = 0 := by_contra fun hne ↦ hrJ ⟨hr.2, hne⟩
    have hcont_f : ContinuousAt f r := continuousAt_iff_continuous_left'_right'.mpr
      ⟨hf.isCaglad.isLeftContinuous r, by
        have hr_lim := hf.isCaglad.tendsto_nhdsGT_rightLim r
        rwa [show Function.rightLim f r = f r from
          sub_eq_zero.mp (by rwa [← cagladJump_apply])] at hr_lim⟩
    rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ :=
      Metric.continuousAt_iff.mp (hw'_cont.continuousAt (x := y r + f r)) (δ / 2) (half_pos hδ)
    obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
      Metric.continuousAt_iff.mp (hy.continuousAt (x := r)) (ρ₁ / 2) (half_pos hρ₁_pos)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp hcont_f (ρ₁ / 3) (by positivity)
    refine ⟨min (min η₁ η₂) (min (r : ℝ) ((T : ℝ) - (r : ℝ))), lt_min (lt_min hη₁_pos hη₂_pos)
      (lt_min (NNReal.coe_pos.mpr hr.1) (sub_pos.mpr (NNReal.coe_lt_coe.mpr hr.2))),
      fun {ε} hε_pos hε_dist ↦ ?_⟩
    have hε_η : (ε : ℝ) < min (min η₁ η₂) (min (r : ℝ) ((T : ℝ) - (r : ℝ))) := by
      simpa [NNReal.dist_eq, abs_of_nonneg ε.coe_nonneg] using hε_dist
    have hε_r : ε < r := NNReal.coe_lt_coe.mp
      (hε_η.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hrε_le_T : r + ε ≤ T := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add]
      linarith [hε_η.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
    have hg_int : IntegrableOn (fun s ↦ g ε s) (Ioc r (r + ε)) nnvolume :=
      IntegrableOn.of_bound (measure_Ioc_lt_top.trans_le le_top)
        (hw'_cont.comp
          (hy.add (continuous_cagladBackwardAvg hf ε))).measurable.aestronglyMeasurable
        M ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hg_bd hε_pos (hs.2.trans hrε_le_T))
    have hdiff : (ε : ℝ)⁻¹ * ∫ s in Ioc r (r + ε), g ε s ∂nnvolume - deriv w (y r + f r) =
        (ε : ℝ)⁻¹ * ∫ s in Ioc r (r + ε), (g ε s - deriv w (y r + f r)) ∂nnvolume := by
      rw [integral_sub hg_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
        add_tsub_cancel_left, ENNReal.coe_toReal, mul_sub]
      have hε0 := (NNReal.coe_pos.mpr hε_pos).ne'; field_simp
    have hle_bd := abs_inv_mul_setIntegral_Ioc_le hε_pos hr.2.le (M := δ / 2) (half_pos hδ).le
      (g := fun s ↦ g ε s - deriv w (y r + f r)) fun s hs ↦ by
      rw [min_eq_right hrε_le_T] at hs
      have h1 := NNReal.coe_le_coe.mpr hs.2; rw [NNReal.coe_add] at h1
      have hsr_dist : dist s r < η₁ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
        exact (by linarith : (s : ℝ) - (r : ℝ) ≤ (ε : ℝ)).trans_lt
          (hε_η.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have havg_le : |cagladBackwardAvg f ε s - f r| ≤ ρ₁ / 3 := by
        refine abs_cagladBackwardAvg_sub_le_of_le hf hε_pos (hε_r.le.trans hs.1.le) fun u hu ↦ ?_
        rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr tsub_le_self)] at hu
        have hur : dist u.toNNReal r < η₂ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal u (le_trans (s - ε).coe_nonneg hu.1.le), abs_lt]
          have hlo : (r : ℝ) - (ε : ℝ) ≤ ((s - ε : ℝ≥0) : ℝ) := by
            rw [coe_tsub_eq_max]
            exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hs.1.le) _).trans (le_max_right _ _)
          have hε2 := hε_η.trans_le ((min_le_left _ _).trans (min_le_right _ _))
          constructor <;> linarith [hu.1, hu.2]
        exact (by simpa [Real.dist_eq] using hη₂ hur : |f u.toNNReal - f r| < ρ₁ / 3).le
      have hy_bd : |y s - y r| < ρ₁ / 2 := by simpa [Real.dist_eq] using hη₁ hsr_dist
      have htot : dist (y s + cagladBackwardAvg f ε s) (y r + f r) < ρ₁ := by
        rw [Real.dist_eq, show (y s + cagladBackwardAvg f ε s) - (y r + f r) =
          (y s - y r) + (cagladBackwardAvg f ε s - f r) by ring]
        exact (abs_add_le _ _).trans_lt (by linarith [havg_le, hρ₁_pos])
      exact (by simpa [Real.dist_eq] using hρ₁ htot :
        |deriv w (y s + cagladBackwardAvg f ε s) - deriv w (y r + f r)| < δ / 2).le
    rw [min_eq_right hrε_le_T] at hle_bd ⊢
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε_pos))]
    exact hle_bd.trans_lt (half_lt_self hδ)

private lemma tendsto_integral_jumps_backwardDiff
    {f y : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (hy : Continuous y)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (T : ℝ≥0) :
    Tendsto (fun ε : ℝ≥0 ↦ ∫ s in Ioc 0 T,
        deriv w (y s + cagladBackwardAvg f ε s) *
          ((∑' r : ℝ≥0, if s - ε ≤ r ∧ r < s then cagladJump f r else 0) / (ε : ℝ)) ∂nnvolume)
      (𝓝[>] (0 : ℝ≥0))
      (𝓝 (∑' r : ℝ≥0, if r < T then w (y r + Function.rightLim f r) - w (y r + f r) else 0)) := by
  have hw'_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  obtain ⟨M, hM0, hg_bd⟩ := exists_bound_deriv_cagladBackwardAvg hf hy hw T
  let g (ε s : ℝ≥0) : ℝ := deriv w (y s + cagladBackwardAvg f ε s)
  let J : Set ℝ≥0 := {r : ℝ≥0 | r < T ∧ cagladJump f r ≠ 0}
  have : Countable J := ((summable_ite_lt_abs_cagladJump hf T).countable_support.mono
    fun r hr ↦ by simp [Function.mem_support, hr.1, hr.2]).to_subtype
  have hJ_sum : Summable (fun r : J ↦ |cagladJump f r.val|) :=
    ((summable_ite_lt_abs_cagladJump hf T).comp_injective
      (Subtype.coe_injective (p := (· ∈ J)))).congr fun r ↦ by simp [Function.comp, r.property.1]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc (0 : ℝ≥0) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have heq_ε (ε : ℝ≥0) (hε : 0 < ε) :
      (∫ s in Ioc 0 T, g ε s *
          ((∑' r : ℝ≥0, if s - ε ≤ r ∧ r < s then cagladJump f r else 0) / (ε : ℝ)) ∂nnvolume) =
        ∑' r : J, cagladJump f r.val *
          ((ε : ℝ)⁻¹ * ∫ s in Ioc r.val (min T (r.val + ε)), g ε s ∂nnvolume) := by
    let F : J → ℝ≥0 → ℝ := fun r s ↦
      if s - ε ≤ r.val ∧ r.val < s then g ε s * (ε : ℝ)⁻¹ * cagladJump f r.val else 0
    have hF_int (r : J) : Integrable (F r) (nnvolume.restrict (Ioc 0 T)) :=
      Integrable.of_bound (Measurable.ite ((measurableSet_le (measurable_id.sub measurable_const)
          measurable_const).inter (measurableSet_lt measurable_const measurable_id))
          (((hw'_cont.comp (hy.add (continuous_cagladBackwardAvg hf ε))).measurable.mul_const
            _).mul_const _) measurable_const).aestronglyMeasurable
        (M * (ε : ℝ)⁻¹ * |cagladJump f r.val|)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          dsimp only [F]; rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr ε.coe_nonneg)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg_bd hε hs.2)
              (inv_nonneg.mpr ε.coe_nonneg)) (abs_nonneg _)
          · rw [abs_zero]; positivity)
    have hF_norm (r : J) : ∫ s in Ioc 0 T, ‖F r s‖ ∂nnvolume ≤ M * |cagladJump f r.val| := by
      rw [show (fun s : ℝ≥0 ↦ ‖F r s‖) = fun s ↦
          if s - ε ≤ r.val ∧
            r.val < s then |g ε s| * (ε : ℝ)⁻¹ * |cagladJump f r.val| else 0 from by
        ext s; dsimp only [F]; rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr ε.coe_nonneg)]
        · rw [abs_zero], setIntegral_Ioc_ite_sub_le, integral_mul_const, integral_mul_const]
      have hle_M := abs_inv_mul_setIntegral_Ioc_le hε r.property.1.le hM0 (g := fun s ↦ |g ε s|)
        fun s hs ↦ by rw [abs_abs]; exact hg_bd hε (hs.2.trans (min_le_left _ _))
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)] at hle_M
      rw [mul_comm (∫ _ in _, _ ∂nnvolume) (ε : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_right hle_M (abs_nonneg (cagladJump f r.val))
    have hpt : (fun s : ℝ≥0 ↦ g ε s *
          ((∑' r : ℝ≥0, if s - ε ≤ r ∧ r < s then cagladJump f r else 0) / (ε : ℝ))) =ᵐ[
          nnvolume.restrict (Ioc 0 T)] fun s ↦ ∑' r : J, F r s :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hsupp : Function.support
            (fun r : ℝ≥0 ↦ if s - ε ≤ r ∧ r < s then cagladJump f r else 0) ⊆ J := by
          intro r hr; by_contra hnr; apply hr; dsimp only
          by_cases hc : s - ε ≤ r ∧ r < s
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
              (by_contra fun hne ↦ hnr ⟨hc.2.trans_le hs.2, hne⟩ : cagladJump f r = 0)]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h hc
        dsimp only; rw [← tsum_subtype_eq_of_support_subset hsupp, div_eq_mul_inv,
          mul_comm (g ε s) _, mul_assoc, ← tsum_mul_right]
        congr 1 with r; dsimp only [F]; split_ifs <;> ring
    rw [integral_congr_ae hpt, ← integral_tsum_of_summable_integral_norm hF_int
      ((hJ_sum.mul_left M).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hF_norm)]
    congr 1 with r
    rw [show (fun s : ℝ≥0 ↦ F r s) = fun s ↦
          if s - ε ≤ r.val ∧ r.val < s then g ε s * (ε : ℝ)⁻¹ * cagladJump f r.val else 0 from rfl,
      setIntegral_Ioc_ite_sub_le, integral_mul_const, integral_mul_const]; ring
  have hJ_lim : Tendsto (fun ε : ℝ≥0 ↦ ∑' r : J, cagladJump f r.val *
        ((ε : ℝ)⁻¹ * ∫ s in Ioc r.val (min T (r.val + ε)), g ε s ∂nnvolume))
      (𝓝[>] (0 : ℝ≥0))
      (𝓝 (∑' r : J, (w (y r.val + Function.rightLim f r.val) - w (y r.val + f r.val)))) := by
    refine tendsto_tsum_of_dominated_convergence (hJ_sum.mul_left M) (fun r ↦ ?_) ?_
    · have hTr : 0 < (T - r.val : ℝ≥0) := tsub_pos_of_lt r.property.1
      have hscale : Tendsto (fun ε : ℝ≥0 ↦ ∫ u in (0 : ℝ)..1, g ε (r.val + ε * u.toNNReal))
          (𝓝[>] (0 : ℝ≥0))
          (𝓝 (∫ u in (0 : ℝ)..1, deriv w (y r.val + (f r.val + u * cagladJump f r.val)))) := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hTr) fun ε _ ↦
            ((hw'_cont.comp (hy.add (continuous_cagladBackwardAvg hf ε))).comp
              (continuous_const.fun_add (continuous_const.fun_mul
                continuous_real_toNNReal))).aestronglyMeasurable)
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hTr) fun ε hε ↦
            (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
              rw [Real.norm_eq_abs]
              exact hg_bd hε.1 ((add_le_add le_rfl (mul_le_of_le_one_right ε.coe_nonneg
                ((Real.coe_toNNReal u hu.1.le).trans_le hu.2))).trans
                ((le_tsub_iff_left r.property.1.le).mp hε.2.le)))
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        have hn1 : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), u ≠ 1 := by
          rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]; simp only [ne_eq, not_not]
          exact measure_mono_null inter_subset_left (Real.volume_singleton (a := (1 : ℝ)))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hn1] with u hu hu1
        have h0 : Tendsto (fun ε : ℝ≥0 ↦ r.val + ε * u.toNNReal) (𝓝[>] (0 : ℝ≥0)) (𝓝 r.val) := by
          simpa only [zero_mul, add_zero] using
            ((continuous_const.fun_add (continuous_id.fun_mul continuous_const) :
              Continuous fun ε : ℝ≥0 ↦ r.val + ε * u.toNNReal).tendsto 0).mono_left
                nhdsWithin_le_nhds
        exact (hw'_cont.tendsto _).comp (((hy.tendsto r.val).comp h0).add
          (tendsto_cagladBackwardAvg_add_mul hf r.val ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩))
      have hscale' : Tendsto (fun ε : ℝ≥0 ↦
            (ε : ℝ)⁻¹ * ∫ s in Ioc r.val (min T (r.val + ε)), g ε s ∂nnvolume)
          (𝓝[>] (0 : ℝ≥0))
          (𝓝 (∫ u in (0 : ℝ)..1, deriv w (y r.val + (f r.val + u * cagladJump f r.val)))) :=
        hscale.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hTr) fun ε hε ↦ by
          dsimp only
          rw [min_eq_right ((le_tsub_iff_left r.property.1.le).mp hε.2.le),
            setIntegral_nnvolume_Ioc_eq_intervalIntegral (g := g ε) le_self_add
              (hw'_cont.comp (hy.add (continuous_cagladBackwardAvg hf ε))).measurable,
            show ∫ u in (0 : ℝ)..1, g ε (r.val + ε * u.toNNReal) =
                ∫ u in (0 : ℝ)..1, g ε (((ε : ℝ) * u + (r.val : ℝ)).toNNReal) from
              intervalIntegral.integral_congr fun u hu ↦ by
                rw [Set.uIcc_of_le zero_le_one] at hu; congr 1; apply NNReal.coe_injective
                rw [Real.coe_toNNReal _
                    (add_nonneg (mul_nonneg ε.coe_nonneg hu.1) r.val.coe_nonneg),
                  NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal u hu.1]; ring,
            intervalIntegral.integral_comp_mul_add (fun x ↦ g ε x.toNNReal)
              (NNReal.coe_pos.mpr hε.1).ne' (r.val : ℝ)]
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one, add_comm (r.val : ℝ) (ε : ℝ),
            NNReal.coe_add])
      have hftc : cagladJump f r.val *
            (∫ u in (0 : ℝ)..1, deriv w (y r.val + (f r.val + u * cagladJump f r.val))) =
          w (y r.val + Function.rightLim f r.val) - w (y r.val + f r.val) := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ by
          simpa only [Function.comp_def, id_eq, one_mul, add_assoc] using
            (hw.differentiable one_ne_zero _).hasDerivAt.comp u
              (((hasDerivAt_id u).mul_const (cagladJump f r.val)).const_add (y r.val + f r.val)))
          (((hw'_cont.comp (continuous_const.fun_add (continuous_const.fun_add
            (continuous_mul_const (cagladJump f r.val))))).mul_const _).intervalIntegrable 0 1)
        dsimp only [Function.comp_def] at h1
        simp only [one_mul, zero_mul, add_zero] at h1
        rw [show f r.val + cagladJump f r.val = Function.rightLim f r.val by
          rw [cagladJump_apply]; ring] at h1
        rw [← h1, intervalIntegral.integral_mul_const, mul_comm]
      simpa only [hftc] using hscale'.const_mul (cagladJump f r.val)
    · refine eventually_nhdsWithin_of_forall fun ε hε r ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε)),
        mul_comm M _]
      exact mul_le_mul_of_nonneg_left
        (abs_inv_mul_setIntegral_Ioc_le hε r.property.1.le hM0 fun s hs ↦
        hg_bd hε (hs.2.trans (min_le_left _ _))) (abs_nonneg _)
  have hsupp2 : Function.support (fun r : ℝ≥0 ↦
      if r < T then w (y r + Function.rightLim f r) - w (y r + f r) else 0) ⊆ J := by
    intro r hr; by_contra hnr; apply hr; dsimp only
    by_cases hrt : r < T
    · have hj : cagladJump f r = 0 := by_contra fun hne ↦ hnr ⟨hrt, hne⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrt h,
        show Function.rightLim f r = f r from sub_eq_zero.mp (by rwa [← cagladJump_apply]),
        sub_self]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hrt
  have htsum_eq : (∑' r : J, (w (y r.val + Function.rightLim f r.val) - w (y r.val + f r.val))) =
      ∑' r : ℝ≥0, if r < T then w (y r + Function.rightLim f r) - w (y r + f r) else 0 :=
    (by congr 1 with r; simp [r.property.1] :
      (∑' r : J, (w (y r.val + Function.rightLim f r.val) - w (y r.val + f r.val))) =
        ∑' r : J, if r.val < T then
          w (y r.val + Function.rightLim f r.val) - w (y r.val + f r.val) else 0).trans
      (tsum_subtype_eq_of_support_subset hsupp2)
  rw [← htsum_eq]
  exact hJ_lim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (heq_ε ε hε).symm)

/-- Deterministic Stieltjes-plus-jump convergence of backward-mollified Riemann–Stieltjes sums
for $f \in \mathcal{D}^l_{\mathrm{BV}, 0}$, continuous $y$, and $w \in C^1(\mathbb{R})$. -/
theorem tendsto_integral_deriv_mul_cagladBackwardDiff
    {f y : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (hy : Continuous y)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (T : ℝ≥0) :
    Tendsto (fun ε : ℝ≥0 ↦ ∫ s in Ioc 0 T,
        deriv w (y s + cagladBackwardAvg f ε s) * ((f s - f (s - ε)) / (ε : ℝ)) ∂nnvolume)
      (𝓝[>] (0 : ℝ≥0))
      (𝓝 (∫ s in Ioc 0 T, deriv w (y s + f s) ∂(cagladContPosStieltjes f hf).measure -
        ∫ s in Ioc 0 T, deriv w (y s + f s) ∂(cagladContNegStieltjes f hf).measure +
        ∑' s : ℝ≥0, if s < T then
          w (y s + Function.rightLim f s) - w (y s + f s) else 0)) := by
  have h1 := tendsto_integral_stieltjes_backwardDiff hf hy hw (cagladContPosStieltjes f hf)
    ((continuous_cagladContPos hf).congr fun t ↦ (cagladContPosStieltjes_apply f hf t).symm) T
  have h2 := tendsto_integral_stieltjes_backwardDiff hf hy hw (cagladContNegStieltjes f hf)
    ((continuous_cagladContNeg hf).congr fun t ↦ (cagladContNegStieltjes_apply f hf t).symm) T
  refine ((h1.sub h2).add (tendsto_integral_jumps_backwardDiff hf hy hw T)).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  simp only [cagladContPosStieltjes_apply, cagladContNegStieltjes_apply]
  let g (s : ℝ≥0) : ℝ := deriv w (y s + cagladBackwardAvg f ε s)
  have hg_cont : Continuous g :=
    (hw.continuous_deriv le_rfl).comp (hy.add (continuous_cagladBackwardAvg hf ε))
  obtain ⟨M, _, hg_bd⟩ := exists_bound_deriv_cagladBackwardAvg hf hy hw T
  have hint_c {c : ℝ≥0 → ℝ} (hc : Continuous c) :
      IntegrableOn (fun s ↦ g s * ((c s - c (s - ε)) / (ε : ℝ))) (Ioc 0 T) nnvolume :=
    (hg_cont.mul (((hc.sub (hc.comp (continuous_id.sub continuous_const)))).div_const
      _)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_pos := hint_c (continuous_cagladContPos hf)
  have hint_neg := hint_c (continuous_cagladContNeg hf)
  have hint_f := integrableOn_bdd_mul_Ioc hg_cont.aestronglyMeasurable
    (fun s hs ↦ hg_bd hε hs.2) (integrableOn_cagladBackwardDiff hf hε T)
  have heq_sum : (fun s : ℝ≥0 ↦ g s * ((f s - f (s - ε)) / (ε : ℝ))) =
      fun s : ℝ≥0 ↦ (g s * ((cagladContPos f s - cagladContPos f (s - ε)) / (ε : ℝ)) -
        g s * ((cagladContNeg f s - cagladContNeg f (s - ε)) / (ε : ℝ))) +
        g s * ((∑' r : ℝ≥0, if s - ε ≤ r ∧ r < s then cagladJump f r else 0) / (ε : ℝ)) := by
    ext s
    have hsub_tsum : (∑' r : ℝ≥0, if r < s then cagladJump f r else 0) -
          (∑' r : ℝ≥0, if r < s - ε then cagladJump f r else 0) =
        ∑' r : ℝ≥0, if s - ε ≤ r ∧ r < s then cagladJump f r else 0 := by
      rw [← (summable_ite_lt_cagladJump hf s).tsum_sub (summable_ite_lt_cagladJump hf (s - ε))]
      congr 1 with r; by_cases h1 : r < s <;> by_cases h2 : r < s - ε
      · simp [h1, h2, not_le.mpr h2]
      · simp [h1, h2, le_of_not_gt h2]
      · exact False.elim (h1 (h2.trans_le tsub_le_self))
      · simp [h1, h2]
    rw [eq_cagladContPos_sub_cagladContNeg_add_tsum hf s,
      eq_cagladContPos_sub_cagladContNeg_add_tsum hf (s - ε), ← hsub_tsum]; ring
  have hint_jump : IntegrableOn (fun s ↦ g s *
      ((∑' r : ℝ≥0, if s - ε ≤ r ∧ r < s then cagladJump f r else 0) / (ε : ℝ)))
      (Ioc 0 T) nnvolume := by
    rw [show (fun s : ℝ≥0 ↦ g s * ((∑' r : ℝ≥0, if s - ε ≤ r ∧ r < s then cagladJump f r else 0) /
        (ε : ℝ))) = fun s : ℝ≥0 ↦ g s * ((f s - f (s - ε)) / (ε : ℝ)) -
        (g s * ((cagladContPos f s - cagladContPos f (s - ε)) / (ε : ℝ)) -
         g s * ((cagladContNeg f s - cagladContNeg f (s - ε)) / (ε : ℝ))) from
      funext fun s ↦ by rw [congrFun heq_sum s]; ring]
    exact hint_f.sub (hint_pos.sub hint_neg)
  have hadd := integral_add (hint_pos.sub hint_neg) hint_jump
  have hsub := integral_sub hint_pos hint_neg
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrFun heq_sum s, hadd, hsub]

/-- Integral of the backward difference quotient over $(0, t]$ equals the backward average
$\bar f_\varepsilon(t)$ for $f \in \mathcal{D}^l_{\mathrm{BV}, 0}$ and $\varepsilon > 0$. -/
lemma cagladBackwardAvg_eq_integral_Ioc_diff {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    {ε : ℝ≥0} (_hε : 0 < ε) (t : ℝ≥0) :
    cagladBackwardAvg f ε t = ∫ s in Ioc 0 t, (f s - f (s - ε)) / (ε : ℝ) ∂nnvolume := by
  rw [setIntegral_nnvolume_Ioc_eq_intervalIntegral zero_le
    (g := fun s ↦ (f s - f (s - ε)) / (ε : ℝ))
    (((measurable_of_isCagladBVZero hf).sub ((measurable_of_isCagladBVZero hf).comp
      (continuous_id.fun_sub continuous_const).measurable)).div_const _), NNReal.coe_zero]
  simp_rw [div_eq_inv_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (intervalIntegrable_toNNReal_zero hf 0 (t : ℝ))
    (intervalIntegrable_toNNReal hf ε 0 (t : ℝ))]
  have hsub_int : ∫ u in (0 : ℝ)..(t : ℝ), f (u.toNNReal - ε) =
      ∫ v in (0 : ℝ)..((t - ε : ℝ≥0) : ℝ), f v.toNNReal := by
    by_cases hte : t ≤ ε
    · rw [tsub_eq_zero_of_le hte, NNReal.coe_zero, intervalIntegral.integral_same,
        intervalIntegral.integral_of_le t.coe_nonneg]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [tsub_eq_zero_of_le ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hte), hf.apply_zero]
    · have het := lt_of_not_ge hte
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_toNNReal hf ε 0 (ε : ℝ))
          (intervalIntegrable_toNNReal hf ε (ε : ℝ) (t : ℝ)),
        show ∫ u in (0 : ℝ)..(ε : ℝ), f (u.toNNReal - ε) = 0 from by
          rw [intervalIntegral.integral_of_le ε.coe_nonneg]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            rw [tsub_eq_zero_of_le (Real.toNNReal_le_iff_le_coe.mpr hu.2), hf.apply_zero],
        zero_add,
        show ∫ u in (ε : ℝ)..(t : ℝ), f (u.toNNReal - ε) =
            ∫ u in (ε : ℝ)..(t : ℝ), f (u - (ε : ℝ)).toNNReal from
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr het.le)] at hu
            congr 1; apply NNReal.coe_injective
            rw [coe_tsub_eq_max, Real.coe_toNNReal u (le_trans ε.coe_nonneg hu.1),
              Real.coe_toNNReal _ (sub_nonneg.mpr hu.1), max_eq_right (sub_nonneg.mpr hu.1)],
        intervalIntegral.integral_comp_sub_right (fun v : ℝ ↦ f v.toNNReal) (ε : ℝ),
        sub_self, ← NNReal.coe_sub het.le]
  rw [hsub_int, cagladBackwardAvg_eq_sub hf]

end DeterministicBackwardAvg

end ProbabilityTheory

end
end
