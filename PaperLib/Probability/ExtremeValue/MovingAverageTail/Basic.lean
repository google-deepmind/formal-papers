module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Moving Average Tails: Summability, Fractional Moments, and Chernoff–Potter Bounds

Foundational extreme-value theory for countable infinite linear series
$Z(\omega) = \sum_{u \in \iota} \psi_u \xi_u(\omega)$ driven by identically distributed (and
mutually independent) real-valued innovations $(\xi_u)_{u \in \iota}$ whose two-sided tail
$t \mapsto \mathbb{P}(|\xi_{u_0}| > t)$ is regularly varying of index $-\alpha < 0$
(Cline 1983; Embrechts–Kluppelberg–Mikosch 1997; Mikosch–Samorodnitsky 2000; Resnick 2007):

1. **Summability hierarchy and fractional moments**: deterministic
   $\ell^\delta \subseteq \ell^\beta$ inclusion (`ProbabilityTheory.summable_abs_rpow_of_le`),
   fractional moment integrability `Integrable (fun ω ↦ |X ω| ^ δ) P` for $0 < \delta < \alpha$
   (`ProbabilityTheory.integrable_abs_rpow_of_regularlyVarying`), and almost-sure absolute
   convergence of $\sum_{u \in \iota} |\psi_u \xi_u(\omega)|$ when
   $\sum_{u \in \iota} |\psi_u|^\delta < \infty$ for $0 < \delta < \alpha$, $\delta \le 1$
   (`ProbabilityTheory.ae_summable_mul_of_regularlyVarying`,
   `ProbabilityTheory.ae_summable_linearSeries_of_regularlyVarying`).
2. **Uniform Chernoff–Potter tail bound across all $\alpha > 0$**: eventual upper boundedness
   (`ProbabilityTheory.isBoundedUnder_abs_tsum_tail_div`), explicit asymptotic upper bound on
   $\mathbb{P}(\sum_{u \in \iota} |\psi_u \xi_u| > \varepsilon x) / \mathbb{P}(|\xi_{u_0}| > x)$
   uniformly in unit-bounded weights $|\psi_u| \le 1$
   (`ProbabilityTheory.limsup_abs_tsum_tail_div_le`), and finite-truncation remainder vanishing
   along the filter of finite subsets of $\iota$
   (`ProbabilityTheory.tendsto_limsup_tail_tsum_div_nhds_zero`).

## Main declarations

- `ProbabilityTheory.summable_abs_rpow_of_le`,
  `ProbabilityTheory.integrable_abs_rpow_of_regularlyVarying`,
  `ProbabilityTheory.ae_summable_mul_of_regularlyVarying`,
  `ProbabilityTheory.ae_summable_linearSeries_of_regularlyVarying`.
- `ProbabilityTheory.isBoundedUnder_abs_tsum_tail_div`,
  `ProbabilityTheory.limsup_abs_tsum_tail_div_le`,
  `ProbabilityTheory.tendsto_limsup_tail_tsum_div_nhds_zero`.

## Source correspondence

Developed for the extreme-value theory of infinite moving averages and linear random fields of
Cline (1983), Embrechts–Kluppelberg–Mikosch (1997), Mikosch–Samorodnitsky (2000), and
Resnick (2007).

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Coefficient Hierarchy, Fractional Moments, and Almost-Sure Absolute Summability -/

section SummabilityAndMoments

/-- Deterministic $\ell^\delta \subseteq \ell^\beta$ inclusion: if $0 < \delta \le \beta$ and
$\sum_{u \in \iota} |\psi_u|^\delta < \infty$, then $\sum_{u \in \iota} |\psi_u|^\beta < \infty$. -/
theorem summable_abs_rpow_of_le {ι : Type*} {ψ : ι → ℝ} {δ β : ℝ}
    (hδ : 0 < δ) (hδβ : δ ≤ β) (hψ : Summable (fun u ↦ |ψ u| ^ δ)) :
    Summable (fun u ↦ |ψ u| ^ β) := by
  have hβ : 0 < β := hδ.trans_le hδβ
  have hcof : ∀ᶠ u in cofinite, |ψ u| ^ δ < 1 :=
    hψ.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually hψ (hcof.mono fun u hu ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_lt_of_le (abs_nonneg (ψ u)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hβ.ne', Real.zero_rpow hδ.ne']
  · have hle1 : |ψ u| ≤ 1 := by
      by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hδβ

private lemma summable_abs_of_summable_rpow {ι : Type*} {a : ι → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ha : Summable (fun u ↦ |a u| ^ δ)) :
    Summable (fun u ↦ |a u|) := by
  simpa only [Real.rpow_one] using summable_abs_rpow_of_le hδ0 hδ1 ha

private lemma measurable_tail_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) :
    Measurable (fun t : ℝ ↦ P.real {ω | t < |X ω|}) :=
  (show Antitone (fun t : ℝ ↦ P.real {ω | t < |X ω|}) from fun _ _ hst ↦
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt hst hω).measurable

/-- If $X : \Omega \to \mathbb{R}$ is almost everywhere measurable and
$t \mapsto \mathbb{P}(|X| > t)$ is regularly varying of index $-\alpha$ ($\alpha > 0$), then
$|X|^\delta$ is $P$-integrable for every $\delta \in (0, \alpha)$. -/
theorem integrable_abs_rpow_of_regularlyVarying {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {α δ : ℝ} (hδ0 : 0 < δ) (hδα : δ < α)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |X ω|}) (-α)) :
    Integrable (fun ω ↦ |X ω| ^ δ) P := by
  let g : ℝ → ℝ := fun t ↦ P.real {ω | t < |X ω|}
  have hL : Asymptotics.IsSlowlyVarying (fun t ↦ t ^ α * g t) := by
    simpa only [neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h_rv
  have hdecay := hL.tendsto_rpow_neg_mul_nhds_zero
    ((measurable_id.pow_const α).mul (measurable_tail_prob P X))
    (show 0 < (α - δ) / 2 by linarith)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds zero_lt_one))
  let T : ℝ := max 1 T₀
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left 1 T₀)
  have hg_le : ∀ t ≥ T, g t ≤ t ^ (-(α + δ) / 2) := fun t ht ↦ by
    have ht0 : 0 < t := hT_pos.trans_le ht
    have hlt := hT₀ t ((le_max_right 1 T₀).trans ht)
    rw [← mul_assoc, ← Real.rpow_add ht0, show -((α - δ) / 2) + α = (α + δ) / 2 by ring] at hlt
    calc g t ≤ 1 / t ^ ((α + δ) / 2) := (le_div_iff₀' (Real.rpow_pos_of_pos ht0 _)).mpr hlt.le
      _ = t ^ (-(α + δ) / 2) := by rw [one_div, ← Real.rpow_neg ht0.le, neg_div]
  let S : ℝ := T ^ δ
  have hS_pos : 0 < S := Real.rpow_pos_of_pos hT_pos δ
  have hf_meas : AEMeasurable (fun ω ↦ |X ω| ^ δ) P :=
    (continuous_abs.measurable.comp_aemeasurable hX).pow_const δ
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ),
    lintegral_eq_lintegral_meas_lt P
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ) hf_meas,
    (Ioc_union_Ioi_eq_Ioi hS_pos.le).symm]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · calc ∫⁻ s in Ioc 0 S, P {ω | s < |X ω| ^ δ}
        ≤ ∫⁻ _ in Ioc 0 S, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = ENNReal.ofReal S := by simp [Real.volume_Ioc]
      _ < ⊤ := ENNReal.ofReal_lt_top
  · let β : ℝ := (α + δ) / (2 * δ)
    have hβ : -β < -1 := by
      dsimp only [β]; rw [neg_lt_neg_iff, one_lt_div (by positivity)]; linarith
    have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-β)) (Ioi S) volume :=
      integrableOn_Ioi_rpow_of_lt hβ hS_pos
    have hbound : ∫⁻ s in Ioi S, P {ω | s < |X ω| ^ δ} ≤
        ∫⁻ s in Ioi S, ENNReal.ofReal (s ^ (-β)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := hS_pos.trans hs
      have hset : {ω | s < |X ω| ^ δ} = {ω | s ^ (1 / δ) < |X ω|} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        rcases eq_or_lt_of_le (abs_nonneg (X ω)) with h0 | hxpos
        · rw [← h0, Real.zero_rpow hδ0.ne']
          exact ⟨fun h ↦ absurd h hs_pos.not_gt,
            fun h ↦ absurd h (Real.rpow_pos_of_pos hs_pos _).not_gt⟩
        · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · calc s ^ (1 / δ) < (|X ω| ^ δ) ^ (1 / δ) :=
                  Real.rpow_lt_rpow hs_pos.le h (one_div_pos.mpr hδ0)
              _ = |X ω| := by
                rw [← Real.rpow_mul hxpos.le, mul_one_div_cancel hδ0.ne', Real.rpow_one]
          · calc s = (s ^ (1 / δ)) ^ δ := by
                  rw [← Real.rpow_mul hs_pos.le, one_div_mul_cancel hδ0.ne', Real.rpow_one]
              _ < |X ω| ^ δ := Real.rpow_lt_rpow (Real.rpow_nonneg hs_pos.le _) h hδ0
      rw [hset, ← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsT : T ≤ s ^ (1 / δ) := by
        have hST : T = S ^ (1 / δ) := by
          dsimp only [S]; rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hδ0.ne', Real.rpow_one]
        exact hST.trans_le (Real.rpow_le_rpow hS_pos.le hs.le (one_div_pos.mpr hδ0).le)
      calc g (s ^ (1 / δ)) ≤ (s ^ (1 / δ)) ^ (-(α + δ) / 2) := hg_le _ hsT
        _ = s ^ (-β) := by rw [← Real.rpow_mul hs_pos.le]; congr 1; dsimp only [β]; ring
    have henorm : ∫⁻ s in Ioi S, ENNReal.ofReal (s ^ (-β)) ≤ ∫⁻ s in Ioi S, ‖s ^ (-β)‖ₑ :=
      setLIntegral_mono' measurableSet_Ioi fun s hs ↦ by
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hS_pos.trans hs).le _)]
    exact lt_of_le_of_lt (hbound.trans henorm) hint.2

/-- Almost-sure absolute convergence of a countable linear series
$\sum_{u \in \iota} |\psi_u \xi_u|$ when $(\xi_u)_{u \in \iota}$ are identically distributed with
regularly varying two-sided tail of index $-\alpha < 0$ and $\sum_{u \in \iota} |\psi_u|^\delta <
\infty$ for some $\delta \in (0, \alpha) \cap (0, 1]$. -/
theorem ae_summable_mul_of_regularlyVarying {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ}
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ}
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    ∀ᵐ ω ∂P, Summable (fun u ↦ |ψ u * ξ u ω|) := by
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ
  have hint₀ : Integrable (fun ω ↦ |ξ u₀ ω| ^ δ) P :=
    integrable_abs_rpow_of_regularlyVarying (h_ident u₀).aemeasurable_snd hδ0 hδα h_rv
  have hmeas_abs : ∀ u : ι, AEMeasurable (fun ω ↦ |ξ u ω|) P :=
    fun u ↦ continuous_abs.measurable.comp_aemeasurable (h_ident u).aemeasurable_fst
  have hmeas_term : ∀ u : ι, AEMeasurable (fun ω ↦ ENNReal.ofReal (|ψ u * ξ u ω| ^ δ)) P :=
    fun u ↦ ((continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_const.mul (h_ident u).aemeasurable_fst)).pow_const δ).ennreal_ofReal
  have htsum_lt : ∫⁻ ω, (∑' u : ι, ENNReal.ofReal (|ψ u * ξ u ω| ^ δ)) ∂P < ⊤ := by
    rw [lintegral_tsum hmeas_term]
    have hterm_eq : ∀ u : ι, ∫⁻ ω, ENNReal.ofReal (|ψ u * ξ u ω| ^ δ) ∂P =
        ENNReal.ofReal (|ψ u| ^ δ) * ∫⁻ ω, ENNReal.ofReal (|ξ u₀ ω| ^ δ) ∂P := fun u ↦ by
      have heq_fn : (fun ω ↦ ENNReal.ofReal (|ψ u * ξ u ω| ^ δ)) =
          fun ω ↦ ENNReal.ofReal (|ψ u| ^ δ) * ENNReal.ofReal (|ξ u ω| ^ δ) := funext fun ω ↦ by
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
          ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [heq_fn, lintegral_const_mul'' _ (((hmeas_abs u).pow_const δ).ennreal_ofReal)]
      congr 1
      exact ((h_ident u).comp
        ((continuous_abs.measurable.pow_const δ).ennreal_ofReal)).lintegral_eq
    simp_rw [hterm_eq, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_
      ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ)).mp hint₀.2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hψδ]
    exact ENNReal.ofReal_lt_top
  refine (ae_lt_top' (AEMeasurable.tsum hmeas_term) htsum_lt.ne).mono fun ω hω ↦
    summable_abs_of_summable_rpow hδ0 hδ1 ?_
  refine summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (c := (∑' u : ι, ENNReal.ofReal (|ψ u * ξ u ω| ^ δ)).toReal) fun s ↦ ?_
  have htoR := ENNReal.toReal_mono hω.ne
    (sum_le_tsum s : ∑ u ∈ s, ENNReal.ofReal (|ψ u * ξ u ω| ^ δ) ≤ _)
  rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    Finset.sum_congr rfl fun _ _ ↦
      ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] at htoR

/-- Almost-sure convergence of the signed linear series $\sum_{u \in \iota} \psi_u \xi_u$ under the
same fractional summability condition. -/
theorem ae_summable_linearSeries_of_regularlyVarying {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ}
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ}
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    ∀ᵐ ω ∂P, Summable (fun u ↦ ψ u * ξ u ω) :=
  (ae_summable_mul_of_regularlyVarying h_ident h_rv hψ).mono fun _ h ↦ h.of_abs

private lemma exists_measurable_iid_ae_eq {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P) :
    ∃ ξ' : ι → Ω → ℝ, (∀ u, Measurable (ξ' u)) ∧ iIndepFun ξ' P ∧
      (∀ u, IdentDistrib (ξ' u) (ξ' u₀) P P) ∧ IdentDistrib (ξ' u₀) (ξ u₀) P P ∧
      (∀ᵐ ω ∂P, ∀ u, ξ u ω = ξ' u ω) :=
  ⟨fun u ↦ (h_ident u).aemeasurable_fst.mk (ξ u),
    fun u ↦ (h_ident u).aemeasurable_fst.measurable_mk,
    h_indep.congr fun u ↦ (h_ident u).aemeasurable_fst.ae_eq_mk,
    fun u ↦ (((h_ident u).aemeasurable_fst.identDistrib_mk.symm).trans (h_ident u)).trans
      (h_ident u₀).aemeasurable_fst.identDistrib_mk,
    (h_ident u₀).aemeasurable_fst.identDistrib_mk.symm,
    ae_all_iff.mpr fun u ↦ (h_ident u).aemeasurable_fst.ae_eq_mk⟩

private lemma measureReal_congr_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) : P.real s = P.real t := by
  rw [measureReal_def, measureReal_def, measure_congr (eventuallyEqSet_iff.mpr h)]

private lemma measureReal_preimage_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = P.real (Y ⁻¹' s) :=
  congr_arg ENNReal.toReal (h.measure_mem_eq hs)

end SummabilityAndMoments

/-! ### 2. Uniform Chernoff–Potter Tail Bound Across All Positive Indices -/

section ChernoffPotterTailBound

private lemma exp_sub_one_le_exp_one_mul_rpow {t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ1 : δ ≤ 1) :
    Real.exp t - 1 ≤ Real.exp 1 * t ^ δ := by
  have h1 : (-t + 1) * Real.exp t ≤ 1 := by
    calc (-t + 1) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      _ = 1 := by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne']
  have h2 : Real.exp t - 1 ≤ Real.exp 1 * t := by
    linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht1) ht0]
  have h3 : t ≤ t ^ δ := by
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · exact Real.rpow_nonneg le_rfl δ
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos ht1 hδ1
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le)

private lemma exists_potter_mul_tail_bound {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α δ : ℝ} (hδ0 : 0 < δ) (hδα : δ < α)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α)) :
    ∃ T ≥ (1 : ℝ), (∀ x ≥ T, 0 < P.real {ω | x < |ξ u₀ ω|}) ∧
      ∀ {c : ℝ}, |c| ≤ 1 → ∀ u : ι, ∀ z ≥ T,
        P.real {ω | z < |c * ξ u ω|} ≤ 2 * |c| ^ δ * P.real {ω | z < |ξ u₀ ω|} := by
  let g : ℝ → ℝ := fun t ↦ P.real {ω | t < |ξ u₀ ω|}
  have hL : Asymptotics.IsSlowlyVarying (fun t ↦ t ^ α * g t) := by
    simpa only [neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h_rv
  obtain ⟨T₀, _, hpos_L, hpot⟩ := hL.exists_potter_bound
    ((measurable_id.pow_const α).mul (measurable_tail_prob P (ξ u₀)))
    one_lt_two (sub_pos.mpr hδα)
  let T : ℝ := max 1 T₀
  have hT1 : 1 ≤ T := le_max_left 1 T₀
  have hpos_g : ∀ x ≥ T, 0 < g x := fun x hx ↦
    pos_of_mul_pos_right (hpos_L x ((le_max_right 1 T₀).trans hx))
      (Real.rpow_nonneg (zero_lt_one.trans_le (hT1.trans hx)).le α)
  refine ⟨T, hT1, hpos_g, fun {c} hc1 u z hz ↦ ?_⟩
  have hz_pos : 0 < z := (zero_lt_one.trans_le hT1).trans_le hz
  rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
  · have hc_eq : c = 0 := abs_eq_zero.mp hc0.symm
    subst hc_eq
    have hempty : {ω : Ω | z < |(0 : ℝ) * ξ u ω|} = ∅ := by ext; simp [hz_pos.not_gt]
    rw [hempty, measureReal_empty, abs_zero, Real.zero_rpow hδ0.ne', mul_zero, zero_mul]
  · let y : ℝ := z / |c|
    have hyz : 1 ≤ y / z := by
      dsimp only [y]; rw [div_right_comm, div_self hz_pos.ne']; exact (one_le_div hc_pos).mpr hc1
    have hy_ge_z : z ≤ y := (one_le_div hz_pos).mp hyz
    have hy_pos : 0 < y := hz_pos.trans_le hy_ge_z
    have hset : P.real {ω | z < |c * ξ u ω|} = g y := by
      have heq_set : {ω | z < |c * ξ u ω|} = (abs ∘ ξ u) ⁻¹' Ioi y := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Ioi, abs_mul, y]
        exact (div_lt_iff₀' hc_pos).symm
      rw [heq_set, measureReal_preimage_eq_of_identDistrib
        ((h_ident u).comp continuous_abs.measurable) measurableSet_Ioi]
      rfl
    rw [hset]
    have hstep := hpot z ((le_max_right 1 T₀).trans hz) y
      (((le_max_right 1 T₀).trans hz).trans hy_ge_z)
    rw [Asymptotics.max_rpow_eq_of_one_le hyz (sub_pos.mpr hδα)] at hstep
    have hLz_pos : 0 < z ^ α * g z := mul_pos (Real.rpow_pos_of_pos hz_pos α) (hpos_g z hz)
    have hmul := (div_le_iff₀ hLz_pos).mp hstep
    have hyα_pos : 0 < y ^ α := Real.rpow_pos_of_pos hy_pos α
    have hpow_id : (y / z) ^ (α - δ) * (z ^ α * g z) / y ^ α = |c| ^ δ * g z := by
      have hyz_eq : y / z = |c|⁻¹ := by dsimp only [y]; field_simp [hz_pos.ne', hc_pos.ne']
      rw [hyz_eq, show y = z * |c|⁻¹ by dsimp only [y]; ring,
        Real.mul_rpow hz_pos.le (inv_nonneg.mpr hc_pos.le),
        Real.inv_rpow hc_pos.le, Real.inv_rpow hc_pos.le,
        ← Real.rpow_neg hc_pos.le, ← Real.rpow_neg hc_pos.le]
      have hcy : |c| ^ (-(α - δ)) / |c| ^ (-α) = |c| ^ δ := by
        rw [← Real.rpow_sub hc_pos, show -(α - δ) - (-α) = δ by ring]
      calc |c| ^ (-(α - δ)) * (z ^ α * g z) / (z ^ α * |c| ^ (-α))
          = (z ^ α / z ^ α) * (|c| ^ (-(α - δ)) / |c| ^ (-α)) * g z := by ring
        _ = |c| ^ δ * g z := by rw [div_self (Real.rpow_pos_of_pos hz_pos α).ne', one_mul, hcy]
    calc g y = (y ^ α * g y) / y ^ α := (mul_div_cancel_left₀ _ hyα_pos.ne').symm
      _ ≤ (2 * (y / z) ^ (α - δ) * (z ^ α * g z)) / y ^ α := by
          simpa only [mul_assoc] using (div_le_div_iff_of_pos_right hyα_pos).mpr hmul
      _ = 2 * ((y / z) ^ (α - δ) * (z ^ α * g z) / y ^ α) := by ring
      _ = 2 * |c| ^ δ * g z := by rw [hpow_id, mul_assoc]

private lemma chernoff_truncated_tsum_le {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_meas : ∀ u, Measurable (ξ u)) (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hint₀ : Integrable (fun ω ↦ |ξ u₀ ω| ^ δ) P)
    {ψ : ι → ℝ} (hψ : Summable (fun u ↦ |ψ u| ^ δ))
    {x lam : ℝ} (hx_pos : 0 < x) (hlam_pos : 0 < lam)
    (hpot_inv : ∀ u : ι,
      P.real {ω | 1 / lam < |ψ u * ξ u ω|} ≤
        2 * |ψ u| ^ δ * P.real {ω | 1 / lam < |ξ u₀ ω|}) :
    Real.exp (lam * x) *
      P.real {ω | x < ∑' u : ι, if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0} ≤
      Real.exp ((∑' u : ι, |ψ u| ^ δ) *
        (Real.exp 1 * lam ^ δ * (∫ ω, |ξ u₀ ω| ^ δ ∂P) +
          2 * Real.exp (lam * (x / 8)) * P.real {ω | 1 / lam < |ξ u₀ ω|})) := by
  classical
  let Mδ : ℝ := ∫ ω, |ξ u₀ ω| ^ δ ∂P
  have hMδ_nn : 0 ≤ Mδ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ
  let κ : ℝ :=
    Real.exp 1 * lam ^ δ * Mδ + 2 * Real.exp (lam * (x / 8)) * P.real {ω | 1 / lam < |ξ u₀ ω|}
  have hκ_nn : 0 ≤ κ := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) measureReal_nonneg)
  let W : ι → Ω → ℝ := fun u ω ↦ if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0
  let φ : ι → ℝ → ℝ≥0∞ := fun u y ↦
    ENNReal.ofReal (Real.exp (lam * (if |ψ u * y| ≤ x / 8 then |ψ u * y| else 0)))
  have hφ_meas : ∀ u, Measurable (φ u) := fun u ↦
    (Real.continuous_exp.measurable.comp (measurable_const.mul (Measurable.ite
      (measurableSet_le (continuous_abs.measurable.comp (measurable_const.mul measurable_id))
        measurable_const)
      (continuous_abs.measurable.comp (measurable_const.mul measurable_id))
      measurable_const))).ennreal_ofReal
  let Z_enn : ι → Ω → ℝ≥0∞ := fun u ↦ φ u ∘ ξ u
  have hZ_meas : ∀ u, Measurable (Z_enn u) := fun u ↦ (hφ_meas u).comp (h_meas u)
  have hZ_ge1 : ∀ u ω, 1 ≤ Z_enn u ω := fun u ω ↦ by
    dsimp only [Z_enn, φ, Function.comp_apply]
    have hW_nn : 0 ≤ if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0 := by
      split_ifs <;> positivity
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hlam_pos.le hW_nn))
  let F_sup : Finset ι → Ω → ℝ≥0∞ := fun s ω ↦ ∏ u ∈ s, Z_enn u ω
  have hF_meas : ∀ s : Finset ι, Measurable (F_sup s) :=
    fun s ↦ s.measurable_fun_prod fun u _ ↦ hZ_meas u
  have hF_dir : Directed (· ≤ ·) F_sup := fun s₁ s₂ ↦
    ⟨s₁ ∪ s₂, fun ω ↦ Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
      (fun u _ _ ↦ hZ_ge1 u ω),
      fun ω ↦ Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_right
      (fun u _ _ ↦ hZ_ge1 u ω)⟩
  have h_sub_markov : {ω | x < ∑' u : ι, W u ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (lam * x)) ≤ ⨆ s : Finset ι, F_sup s ω} := by
    intro ω (hω : x < ∑' u : ι, W u ω)
    have hsum_W : Summable (fun u ↦ W u ω) := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hω; exact hx_pos.not_gt hω
    obtain ⟨s, hs⟩ := (hsum_W.hasSum.eventually (lt_mem_nhds hω)).exists
    simp only [Set.mem_ofPred_eq]
    refine le_iSup_of_le s ?_
    calc ENNReal.ofReal (Real.exp (lam * x))
        ≤ ENNReal.ofReal (Real.exp (lam * ∑ u ∈ s, W u ω)) :=
          ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.le hlam_pos.le))
      _ = F_sup s ω := by
          dsimp only [F_sup, Z_enn, φ, Function.comp_apply, W]
          rw [Finset.mul_sum, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have h_unit : ∀ u : ι, ∫⁻ ω, Z_enn u ω ∂P ≤ ENNReal.ofReal (Real.exp (|ψ u| ^ δ * κ)) :=
    fun u ↦ by
      have hm_pow : Measurable (fun ω ↦ ENNReal.ofReal (|ξ u ω| ^ δ)) := by
        have := h_meas u; fun_prop
      have h_pt : ∀ ω : Ω, Z_enn u ω ≤
          1 + ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ) * ENNReal.ofReal (|ξ u ω| ^ δ) +
          ({ω | 1 / lam < |ψ u * ξ u ω|}).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (lam * (x / 8)))) ω := fun ω ↦ by
        dsimp only [Z_enn, φ, Function.comp_apply]
        set w : ℝ := if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0
        have hw_nn : 0 ≤ w := by dsimp only [w]; split_ifs <;> positivity
        have hw_le_x8 : w ≤ x / 8 := by
          dsimp only [w]; split_ifs with h; · exact h
          · positivity
        have hw_le_abs : w ≤ |ψ u * ξ u ω| := by
          dsimp only [w]; split_ifs; · exact le_rfl
          · exact abs_nonneg _
        have hge1 : 1 ≤ Real.exp (lam * w) := Real.one_le_exp (mul_nonneg hlam_pos.le hw_nn)
        rw [show ENNReal.ofReal (Real.exp (lam * w)) =
            1 + ENNReal.ofReal (Real.exp (lam * w) - 1) by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hge1),
            add_sub_cancel]]
        rcases le_or_gt w (1 / lam) with hw_small | hw_big
        · have hstep := exp_sub_one_le_exp_one_mul_rpow (mul_nonneg hlam_pos.le hw_nn)
            ((le_div_iff₀' hlam_pos).mp hw_small) hδ1
          have hrpow_le : (lam * w) ^ δ ≤ lam ^ δ * |ψ u| ^ δ * |ξ u ω| ^ δ := by
            rw [Real.mul_rpow hlam_pos.le hw_nn]
            calc lam ^ δ * w ^ δ ≤ lam ^ δ * |ψ u * ξ u ω| ^ δ :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw_nn hw_le_abs hδ0.le)
                    (Real.rpow_nonneg hlam_pos.le δ)
              _ = lam ^ δ * |ψ u| ^ δ * |ξ u ω| ^ δ := by
                  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
          have h_ofR : ENNReal.ofReal (Real.exp (lam * w) - 1) ≤
              ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ) *
                ENNReal.ofReal (|ξ u ω| ^ δ) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal (hstep.trans ?_)
            calc Real.exp 1 * (lam * w) ^ δ
                ≤ Real.exp 1 * (lam ^ δ * |ψ u| ^ δ * |ξ u ω| ^ δ) :=
                  mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 1).le
              _ = Real.exp 1 * lam ^ δ * |ψ u| ^ δ * |ξ u ω| ^ δ := by ring
          exact (add_le_add le_rfl h_ofR).trans le_self_add
        · rw [indicator_of_mem (hw_big.trans_le hw_le_abs)]
          have hexp_le : ENNReal.ofReal (Real.exp (lam * w) - 1) ≤
              ENNReal.ofReal (Real.exp (lam * (x / 8))) :=
            ENNReal.ofReal_le_ofReal (by
              linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_le_x8 hlam_pos.le)])
          calc 1 + ENNReal.ofReal (Real.exp (lam * w) - 1)
              ≤ 1 + 0 + ENNReal.ofReal (Real.exp (lam * (x / 8))) := by
                rw [add_zero]; exact add_le_add le_rfl hexp_le
            _ ≤ 1 + ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ) *
                  ENNReal.ofReal (|ξ u ω| ^ δ) +
                ENNReal.ofReal (Real.exp (lam * (x / 8))) := by gcongr; exact zero_le
      have hm1 : Measurable (fun ω ↦ 1 + ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ) *
          ENNReal.ofReal (|ξ u ω| ^ δ)) := measurable_const.add (measurable_const.mul hm_pow)
      have hset_m : MeasurableSet {ω | 1 / lam < |ψ u * ξ u ω|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_const.mul (h_meas u)))
      calc ∫⁻ ω, Z_enn u ω ∂P
          ≤ ∫⁻ ω, (1 + ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ) *
              ENNReal.ofReal (|ξ u ω| ^ δ) +
              ({ω | 1 / lam < |ψ u * ξ u ω|}).indicator
                (fun _ ↦ ENNReal.ofReal (Real.exp (lam * (x / 8)))) ω) ∂P := lintegral_mono h_pt
        _ = 1 + ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ) *
              (∫⁻ ω, ENNReal.ofReal (|ξ u₀ ω| ^ δ) ∂P) +
              ENNReal.ofReal (Real.exp (lam * (x / 8))) * P {ω | 1 / lam < |ψ u * ξ u ω|} := by
            rw [lintegral_add_left hm1, lintegral_add_left measurable_const, lintegral_const,
              measure_univ, mul_one, lintegral_const_mul _ hm_pow, lintegral_indicator_const hset_m]
            congr 3
            exact ((h_ident u).comp
              ((continuous_abs.measurable.pow_const δ).ennreal_ofReal)).lintegral_eq
        _ ≤ ENNReal.ofReal (1 + |ψ u| ^ δ * κ) := by
            have hint_eq : ∫⁻ ω, ENNReal.ofReal (|ξ u₀ ω| ^ δ) ∂P = ENNReal.ofReal Mδ := by
              dsimp only [Mδ]
              rw [integral_eq_lintegral_of_nonneg_ae
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ)
                hint₀.aestronglyMeasurable, ENNReal.ofReal_toReal
                ((hasFiniteIntegral_iff_ofReal
                  (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ)).mp hint₀.2).ne]
            have hP_le : P {ω | 1 / lam < |ψ u * ξ u ω|} ≤
                ENNReal.ofReal (2 * |ψ u| ^ δ * P.real {ω | 1 / lam < |ξ u₀ ω|}) := by
              rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hpot_inv u)
            rw [hint_eq, ← ENNReal.ofReal_mul (by positivity)]
            calc 1 + ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ * Mδ) +
                  ENNReal.ofReal (Real.exp (lam * (x / 8))) * P {ω | 1 / lam < |ψ u * ξ u ω|}
                ≤ ENNReal.ofReal 1 + ENNReal.ofReal (Real.exp 1 * lam ^ δ * |ψ u| ^ δ * Mδ) +
                    ENNReal.ofReal (Real.exp (lam * (x / 8))) *
                      ENNReal.ofReal (2 * |ψ u| ^ δ * P.real {ω | 1 / lam < |ξ u₀ ω|}) := by
                  rw [ENNReal.ofReal_one]; gcongr
              _ = ENNReal.ofReal (1 + |ψ u| ^ δ * κ) := by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
                    ← ENNReal.ofReal_add zero_le_one (by positivity),
                    ← ENNReal.ofReal_add (by positivity)
                      (mul_nonneg (Real.exp_pos _).le
                        (mul_nonneg (by positivity) measureReal_nonneg))]
                  congr 1; dsimp only [κ]; ring
        _ ≤ ENNReal.ofReal (Real.exp (|ψ u| ^ δ * κ)) :=
            ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (|ψ u| ^ δ * κ)])
  have h_enn : ENNReal.ofReal (Real.exp (lam * x)) * P {ω | x < ∑' u : ι, W u ω} ≤
      ENNReal.ofReal (Real.exp ((∑' u : ι, |ψ u| ^ δ) * κ)) := by
    calc ENNReal.ofReal (Real.exp (lam * x)) * P {ω | x < ∑' u : ι, W u ω}
        ≤ ENNReal.ofReal (Real.exp (lam * x)) *
            P {ω | ENNReal.ofReal (Real.exp (lam * x)) ≤ ⨆ s : Finset ι, F_sup s ω} :=
          mul_le_mul_right (measure_mono h_sub_markov) _
      _ ≤ ∫⁻ ω, (⨆ s : Finset ι, F_sup s ω) ∂P :=
          mul_meas_ge_le_lintegral (Measurable.iSup hF_meas) _
      _ = ⨆ s : Finset ι, ∫⁻ ω, F_sup s ω ∂P :=
          lintegral_iSup_directed_of_measurable hF_meas hF_dir
      _ ≤ ENNReal.ofReal (Real.exp ((∑' u : ι, |ψ u| ^ δ) * κ)) := by
          refine iSup_le fun s ↦ ?_
          rw [lintegral_prod_eq_prod_lintegral_of_indepFun s Z_enn (h_indep.comp φ hφ_meas) hZ_meas]
          calc ∏ u ∈ s, ∫⁻ ω, Z_enn u ω ∂P
              ≤ ∏ u ∈ s, ENNReal.ofReal (Real.exp (|ψ u| ^ δ * κ)) :=
                Finset.prod_le_prod fun u _ ↦ h_unit u
            _ = ENNReal.ofReal (Real.exp ((∑ u ∈ s, |ψ u| ^ δ) * κ)) := by
                rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
                  ← Real.exp_sum, Finset.sum_mul]
            _ ≤ ENNReal.ofReal (Real.exp ((∑' u : ι, |ψ u| ^ δ) * κ)) :=
                ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_right
                    (hψ.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) δ) hκ_nn))
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def] at hto

private lemma tendsto_truncated_tsum_tail_div_zero {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_meas : ∀ u, Measurable (ξ u)) (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α δ : ℝ} (hδ0 : 0 < δ) (hδα : δ < α) (hδ1 : δ ≤ 1)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ} (hψ : Summable (fun u ↦ |ψ u| ^ δ)) (hψ_le : ∀ u, |ψ u| ≤ 1) :
    Tendsto
      (fun x : ℝ ↦
        P.real {ω | x < ∑' u : ι, if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0} /
          P.real {ω | x < |ξ u₀ ω|})
      atTop (𝓝 0) := by
  have hα : 0 < α := hδ0.trans hδα
  let g : ℝ → ℝ := fun t ↦ P.real {ω | t < |ξ u₀ ω|}
  have hg_ant : Antitone g := fun _ _ hst ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hst hω
  have hL : Asymptotics.IsSlowlyVarying (fun t ↦ t ^ α * g t) := by
    simpa only [neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h_rv
  have hL_meas : Measurable (fun t : ℝ ↦ t ^ α * g t) :=
    (measurable_id.pow_const α).mul hg_ant.measurable
  obtain ⟨T, _, hpos_g, hpot_mul⟩ := exists_potter_mul_tail_bound h_ident hδ0 hδα h_rv
  have hint₀ : Integrable (fun ω ↦ |ξ u₀ ω| ^ δ) P :=
    integrable_abs_rpow_of_regularlyVarying (h_meas u₀).aemeasurable hδ0 hδα h_rv
  have hg_zero : Tendsto g atTop (𝓝 0) :=
    (hL.tendsto_rpow_neg_mul_nhds_zero hL_meas hα).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul])
  have hg_low : ∀ᶠ x in atTop, x ^ (-(3 * α / 2)) ≤ g x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (hL.tendsto_rpow_mul_atTop hL_meas (half_pos hα)).eventually_ge_atTop 1] with x hx hge
    rw [← mul_assoc, ← Real.rpow_add hx, show α / 2 + α = 3 * α / 2 by ring] at hge
    calc x ^ (-(3 * α / 2)) = 1 / x ^ (3 * α / 2) := by rw [one_div, Real.rpow_neg hx.le]
      _ ≤ g x := (div_le_iff₀' (Real.rpow_pos_of_pos hx _)).mpr hge
  have hg_up_34 : ∀ᶠ y in atTop, g y ≤ y ^ (-(3 * α / 4)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (hL.tendsto_rpow_neg_mul_nhds_zero hL_meas (show 0 < α / 4 by positivity)).eventually
        (gt_mem_nhds zero_lt_one)] with y hy hlt
    rw [← mul_assoc, ← Real.rpow_add hy, show -(α / 4) + α = 3 * α / 4 by ring] at hlt
    calc g y ≤ 1 / y ^ (3 * α / 4) := (le_div_iff₀' (Real.rpow_pos_of_pos hy _)).mpr hlt.le
      _ = y ^ (-(3 * α / 4)) := by rw [one_div, Real.rpow_neg hy.le]
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hg_up_34
  let lam : ℝ → ℝ := fun x ↦ (2 / x) * Real.log (1 / g x)
  have hlog_sub1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hlog_sub14 : Tendsto (fun x : ℝ ↦ (3 * α * Real.log x) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
      |>.const_mul (3 * α)
    rw [mul_zero] at h
    exact h.congr fun x ↦ (mul_div_assoc (3 * α) _ _).symm
  have h_log_bound : ∀ᶠ x in atTop, 0 < g x ∧ 0 < lam x ∧ 1 / g x ≤ x ^ (3 * α / 2) ∧
      Real.log (1 / g x) ≤ (3 * α / 2) * Real.log x := by
    filter_upwards [eventually_ge_atTop (max 2 T), hg_low,
      hg_zero.eventually (gt_mem_nhds (Real.exp_pos (-1)))] with x hx hlow hlt_e
    have hx_pos : 0 < x := by linarith [le_max_left 2 T]
    have hgx_pos : 0 < g x := hpos_g x ((le_max_right 2 T).trans hx)
    have h1gx : 1 < 1 / g x := (one_lt_div hgx_pos).mpr (hlt_e.trans_le
      (by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)))
    have hle_pow : 1 / g x ≤ x ^ (3 * α / 2) := by
      rw [div_le_iff₀ hgx_pos]; rw [Real.rpow_neg hx_pos.le, ← one_div] at hlow
      exact (div_le_iff₀' (Real.rpow_pos_of_pos hx_pos (3 * α / 2))).mp hlow
    exact ⟨hgx_pos, mul_pos (div_pos two_pos hx_pos) (Real.log_pos h1gx), hle_pow,
      (Real.log_le_log (one_div_pos.mpr hgx_pos) hle_pow).trans (Real.log_rpow hx_pos _).le⟩
  have hlam_zero : Tendsto lam atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hlog_sub1.const_mul (3 * α))
    filter_upwards [eventually_ge_atTop (2 : ℝ), h_log_bound] with x hx2 ⟨_, hlam_pos, _, hlog_le⟩
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_of_nonneg hlam_pos.le]
    calc (2 / x) * Real.log (1 / g x)
        ≤ (2 / x) * ((3 * α / 2) * Real.log x) :=
          mul_le_mul_of_nonneg_left hlog_le (div_pos two_pos hx_pos).le
      _ = 3 * α * (Real.log x / x) := by ring
  have h_inv_lam_ge : ∀ᶠ x in atTop, x ^ (3 / 4 : ℝ) ≤ 1 / lam x ∧ 0 < lam x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), h_log_bound,
      hlog_sub14.eventually (gt_mem_nhds zero_lt_one)] with x hx2 ⟨_, hlam_pos, _, hlog_le⟩ hsmall
    have hx_pos : 0 < x := by linarith
    refine ⟨?_, hlam_pos⟩
    have h3 : 3 * α * Real.log x ≤ x ^ (1 / 4 : ℝ) := by
      simpa only [one_mul] using
        ((div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos (1 / 4))).mp hsmall).le
    have hlam_le : lam x ≤ x ^ (-3 / 4 : ℝ) := by
      calc lam x ≤ (3 * α * Real.log x) / x := by
            dsimp only [lam]
            calc (2 / x) * Real.log (1 / g x) ≤ (2 / x) * ((3 * α / 2) * Real.log x) :=
                  mul_le_mul_of_nonneg_left hlog_le (div_pos two_pos hx_pos).le
              _ = (3 * α * Real.log x) / x := by ring
        _ ≤ x ^ (1 / 4 : ℝ) / x ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact div_le_div_of_nonneg_right h3 hx_pos.le
        _ = x ^ (-3 / 4 : ℝ) := by rw [← Real.rpow_sub hx_pos]; norm_num
    calc x ^ (3 / 4 : ℝ) = 1 / x ^ (-3 / 4 : ℝ) := by
          rw [one_div, ← Real.rpow_neg hx_pos.le]; norm_num
      _ ≤ 1 / lam x := one_div_le_one_div_of_le hlam_pos hlam_le
  have h_prod_tail_zero :
      Tendsto (fun x : ℝ ↦ Real.exp (lam x * (x / 8)) * g (1 / lam x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (show 0 < 3 * α / 16 by positivity))
    filter_upwards [eventually_ge_atTop (2 : ℝ), h_log_bound, h_inv_lam_ge,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop (max 1 Y₀)]
      with x hx2 ⟨hgx_pos, _, hle_pow, _⟩ ⟨hinv_ge, _⟩ hx34
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
    have hexp_eq : Real.exp (lam x * (x / 8)) ≤ x ^ (3 * α / 8) := by
      have harg : lam x * (x / 8) = Real.log (1 / g x) * (1 / 4) := by
        dsimp only [lam]; field_simp [hx_pos.ne']; ring
      rw [harg, ← Real.rpow_def_of_pos (one_div_pos.mpr hgx_pos)]
      calc (1 / g x) ^ (1 / 4 : ℝ) ≤ (x ^ (3 * α / 2)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (one_div_pos.mpr hgx_pos).le hle_pow (by norm_num)
        _ = x ^ (3 * α / 8) := by rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hg_inv_le : g (1 / lam x) ≤ x ^ (-(9 * α / 16)) := by
      calc g (1 / lam x) ≤ g (x ^ (3 / 4 : ℝ)) := hg_ant hinv_ge
        _ ≤ (x ^ (3 / 4 : ℝ)) ^ (-(3 * α / 4)) := hY₀ _ ((le_max_right 1 Y₀).trans hx34)
        _ = x ^ (-(9 * α / 16)) := by rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    calc Real.exp (lam x * (x / 8)) * g (1 / lam x)
        ≤ x ^ (3 * α / 8) * x ^ (-(9 * α / 16)) :=
          mul_le_mul hexp_eq hg_inv_le measureReal_nonneg (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ (-(3 * α / 16)) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
  let Sκ : ℝ → ℝ := fun x ↦ (∑' u : ι, |ψ u| ^ δ) *
    (Real.exp 1 * (lam x) ^ δ * (∫ ω, |ξ u₀ ω| ^ δ ∂P) +
      2 * Real.exp (lam x * (x / 8)) * g (1 / lam x))
  have hSκ_zero : Tendsto Sκ atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun x ↦ Real.exp 1 * (lam x) ^ δ * (∫ ω, |ξ u₀ ω| ^ δ ∂P)) atTop (𝓝 0) := by
      have hr : Tendsto (fun x ↦ (lam x) ^ δ) atTop (𝓝 0) := by
        simpa only [Real.zero_rpow hδ0.ne'] using hlam_zero.rpow_const (Or.inr hδ0.le)
      simpa using (hr.const_mul (Real.exp 1)).mul_const (∫ ω, |ξ u₀ ω| ^ δ ∂P)
    have h2 : Tendsto (fun x ↦ 2 * Real.exp (lam x * (x / 8)) * g (1 / lam x)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_assoc] using h_prod_tail_zero.const_mul 2
    have hsum := (h1.add h2).const_mul (∑' u : ι, |ψ u| ^ δ)
    rwa [add_zero, mul_zero] at hsum
  refine squeeze_zero_norm' ?_ (by simpa using hg_zero.mul_const (Real.exp 1))
  filter_upwards [eventually_ge_atTop (2 : ℝ), h_log_bound, h_inv_lam_ge,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop T,
    hSκ_zero.eventually (gt_mem_nhds zero_lt_one)]
    with x hx2 ⟨hgx_pos, _, _, _⟩ ⟨hinv_ge, hlam_pos⟩ hx34T hSκ_lt
  have hx_pos : 0 < x := by linarith
  rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg hgx_pos.le)]
  have hcher := chernoff_truncated_tsum_le h_meas h_indep h_ident hδ0 hδ1 hint₀ hψ hx_pos hlam_pos
    fun u ↦ hpot_mul (hψ_le u) u (1 / lam x) (hx34T.trans hinv_ge)
  have hexp_lam : Real.exp (lam x * x) = 1 / (g x) ^ 2 := by
    have harg : lam x * x = Real.log (1 / g x) + Real.log (1 / g x) := by
      dsimp only [lam]; field_simp [hx_pos.ne']; ring
    rw [harg, Real.exp_add, Real.exp_log (one_div_pos.mpr hgx_pos), sq]; ring
  have hle_e1 : Real.exp (lam x * x) *
      P.real {ω | x < ∑' u : ι, if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0} ≤
      Real.exp 1 := hcher.trans (Real.exp_le_exp.mpr hSκ_lt.le)
  rw [hexp_lam] at hle_e1
  have hP_le : P.real {ω | x < ∑' u : ι, if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0} ≤
      (g x) ^ 2 * Real.exp 1 := by
    have := mul_le_mul_of_nonneg_left hle_e1 (sq_pos_of_pos hgx_pos).le
    rwa [← mul_assoc, mul_one_div_cancel (sq_pos_of_pos hgx_pos).ne', one_mul] at this
  calc P.real {ω | x < ∑' u : ι, if |ψ u * ξ u ω| ≤ x / 8 then |ψ u * ξ u ω| else 0} / g x
      ≤ ((g x) ^ 2 * Real.exp 1) / g x := div_le_div_of_nonneg_right hP_le hgx_pos.le
    _ = g x * Real.exp 1 := by rw [sq]; field_simp [hgx_pos.ne']

private lemma eventually_abs_tsum_tail_div_le {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α δ ε : ℝ} (hδ0 : 0 < δ) (hδα : δ < α) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ} (hψ : Summable (fun u ↦ |ψ u| ^ δ)) (hψ_le : ∀ u, |ψ u| ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in atTop,
      P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ u ω|} / P.real {ω | x < |ξ u₀ ω|} ≤
        2 * (8 / ε) ^ α * (∑' u : ι, |ψ u| ^ δ) + η := by
  obtain ⟨ξ', hmeas', hindep', hident', hid₀', hae'⟩ := exists_measurable_iid_ae_eq h_indep h_ident
  let g : ℝ → ℝ := fun t ↦ P.real {ω | t < |ξ u₀ ω|}
  have hg_eq' : ∀ t : ℝ, P.real {ω | t < |ξ' u₀ ω|} = g t := fun _ ↦
    measureReal_preimage_eq_of_identDistrib (hid₀'.comp continuous_abs.measurable) measurableSet_Ioi
  have h_rv' : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ' u₀ ω|}) (-α) := by
    simpa only [hg_eq'] using h_rv
  obtain ⟨T, _, _, hpot_mul'⟩ := exists_potter_mul_tail_bound hident' hδ0 hδα h_rv'
  have htrunc := (tendsto_truncated_tsum_tail_div_zero hmeas' hindep' hident' hδ0 hδα hδ1
    h_rv' hψ hψ_le).comp (tendsto_id.const_mul_atTop hε)
  have hg_eight : Tendsto (fun x : ℝ ↦ g ((ε / 8) * x) / g x) atTop (𝓝 ((8 / ε) ^ α)) := by
    have h1 := h_rv.tendsto_div (div_pos hε (by norm_num : (0 : ℝ) < 8))
    rwa [Real.rpow_neg (div_pos hε (by norm_num)).le, ← Real.inv_rpow (div_pos hε (by norm_num)).le,
      inv_div] at h1
  let Sψ : ℝ := ∑' u : ι, |ψ u| ^ δ
  have hSψ_nn : 0 ≤ Sψ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ
  have hbig_lim : Tendsto (fun x : ℝ ↦ 2 * Sψ * (g ((ε / 8) * x) / g x)) atTop
      (𝓝 (2 * (8 / ε) ^ α * Sψ)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hg_eight.const_mul (2 * Sψ)
  have htrunc_prod : Tendsto
      (fun x : ℝ ↦
        (P.real {ω | ε * x < ∑' u : ι, if |ψ u * ξ' u ω| ≤ ε * x / 8 then |ψ u * ξ' u ω| else 0} /
          g (ε * x)) * (g (ε * x) / g x))
      atTop (𝓝 0) := by simpa [hg_eq'] using htrunc.mul (h_rv.tendsto_div hε)
  filter_upwards [eventually_ge_atTop (8 * T / ε), h_rv.eventually_pos,
    (tendsto_id.const_mul_atTop hε).eventually h_rv.eventually_pos,
    hbig_lim.eventually (gt_mem_nhds
      (by linarith : 2 * (8 / ε) ^ α * Sψ < 2 * (8 / ε) ^ α * Sψ + η / 2)),
    htrunc_prod.eventually (gt_mem_nhds (half_pos hη))]
    with x hxT hgx_pos hgεx_pos hbig_lt htr_lt
  have hεx8_ge_T : T ≤ (ε / 8) * x := by linarith [(div_le_iff₀ hε).mp hxT]
  rw [measureReal_congr_ae_eq (hae'.mono fun ω hω ↦
    show ω ∈ {ω | ε * x < ∑' u : ι, |ψ u * ξ u ω|} ↔
        ω ∈ {ω | ε * x < ∑' u : ι, |ψ u * ξ' u ω|} by
      simp only [Set.mem_ofPred_eq, hω])]
  have hsub : {ω | ε * x < ∑' u : ι, |ψ u * ξ' u ω|} ⊆
      (⋃ u : ι, {ω | (ε / 8) * x < |ψ u * ξ' u ω|}) ∪
        {ω | ε * x < ∑' u : ι, if |ψ u * ξ' u ω| ≤ ε * x / 8 then |ψ u * ξ' u ω| else 0} := by
    intro ω (hω : ε * x < ∑' u : ι, |ψ u * ξ' u ω|)
    by_cases hex : ∃ u : ι, (ε / 8) * x < |ψ u * ξ' u ω|
    · exact Or.inl (mem_iUnion.mpr hex)
    · push Not at hex; refine Or.inr ?_; simp only [Set.mem_ofPred_eq]
      have heq_w : (fun u ↦ if |ψ u * ξ' u ω| ≤ ε * x / 8 then |ψ u * ξ' u ω| else 0) =
          fun u ↦ |ψ u * ξ' u ω| := funext fun u ↦ ite_eq_left (by linarith [hex u])
      rwa [heq_w]
  have hunion_le : P.real (⋃ u : ι, {ω | (ε / 8) * x < |ψ u * ξ' u ω|}) ≤
      2 * Sψ * g ((ε / 8) * x) := by
    have henn : P (⋃ u : ι, {ω | (ε / 8) * x < |ψ u * ξ' u ω|}) ≤
        ENNReal.ofReal (2 * Sψ * g ((ε / 8) * x)) := by
      calc P (⋃ u : ι, {ω | (ε / 8) * x < |ψ u * ξ' u ω|})
          ≤ ∑' u : ι, P {ω | (ε / 8) * x < |ψ u * ξ' u ω|} := measure_iUnion_le _
        _ ≤ ∑' u : ι, ENNReal.ofReal (2 * |ψ u| ^ δ * g ((ε / 8) * x)) := by
            gcongr with u; rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal
              (hg_eq' _ ▸ hpot_mul' (hψ_le u) u ((ε / 8) * x) hεx8_ge_T)
        _ = ENNReal.ofReal (2 * Sψ * g ((ε / 8) * x)) := by
            have hsum_scaled : Summable (fun u : ι ↦ 2 * |ψ u| ^ δ * g ((ε / 8) * x)) := by
              simpa [mul_assoc] using (hψ.mul_left 2).mul_right (g ((ε / 8) * x))
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg _) δ))
                measureReal_nonneg) hsum_scaled]
            congr 1
            have : (fun u : ι ↦ 2 * |ψ u| ^ δ * g ((ε / 8) * x)) =
                fun u : ι ↦ (2 * g ((ε / 8) * x)) * |ψ u| ^ δ := funext fun _ ↦ by ring
            rw [this, tsum_mul_left]; dsimp only [Sψ]; ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg zero_le_two hSψ_nn) measureReal_nonneg), ← measureReal_def] at hto
  have hle_num : P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ' u ω|} ≤
      2 * Sψ * g ((ε / 8) * x) +
        P.real {ω | ε * x <
          ∑' u : ι, if |ψ u * ξ' u ω| ≤ ε * x / 8 then |ψ u * ξ' u ω| else 0} :=
    ((measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)).trans (by gcongr)
  have hP_split : P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ' u ω|} / g x ≤
      2 * Sψ * (g ((ε / 8) * x) / g x) +
        (P.real {ω | ε * x < ∑' u : ι, if |ψ u * ξ' u ω| ≤ ε * x / 8 then |ψ u * ξ' u ω| else 0} /
          g (ε * x)) * (g (ε * x) / g x) := by
    calc P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ' u ω|} / g x
        ≤ (2 * Sψ * g ((ε / 8) * x) + P.real {ω | ε * x <
            ∑' u : ι, if |ψ u * ξ' u ω| ≤ ε * x / 8 then |ψ u * ξ' u ω| else 0}) / g x :=
          div_le_div_of_nonneg_right hle_num hgx_pos.le
      _ = _ := by
          rw [add_div, mul_div_assoc]; congr 1
          have hgεx_ne : g (ε * x) ≠ 0 := (by simpa using hgεx_pos : 0 < g (ε * x)).ne'
          exact (div_mul_div_cancel₀ hgεx_ne).symm
  linarith

/-- Eventual upper boundedness of the infinite-series tail ratio
$\mathbb{P}(\sum_{u \in \iota} |\psi_u \xi_u| > \varepsilon x) / \mathbb{P}(|\xi_{u_0}| > x)$ along
`atTop` under fractional coefficient summability. -/
theorem isBoundedUnder_abs_tsum_tail_div {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ} (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ))
    {ε : ℝ} (hε : 0 < ε) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun x : ℝ ↦ P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ u ω|} /
        P.real {ω | x < |ξ u₀ ω|}) := by
  classical
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ
  have hfin : {u : ι | 1 ≤ |ψ u| ^ δ}.Finite := by
    simpa only [eventually_cofinite, not_lt] using
      hψδ.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  let M : ℝ := 1 + ∑ u ∈ hfin.toFinset, |ψ u|
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ abs_nonneg (ψ u))
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let ψ' : ι → ℝ := fun u ↦ ψ u / M
  have hψ'_le : ∀ u : ι, |ψ' u| ≤ 1 := fun u ↦ by
    dsimp only [ψ']; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    by_cases hu : 1 ≤ |ψ u| ^ δ
    · exact (Finset.single_le_sum (fun v _ ↦ abs_nonneg (ψ v))
        (hfin.mem_toFinset.mpr hu)).trans (le_add_of_nonneg_left zero_le_one)
    · push Not at hu
      have hle1 : |ψ u| ≤ 1 := by
        by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hδ0]
      exact hle1.trans hM1
  have hψ'δ : Summable (fun u ↦ |ψ' u| ^ δ) := by
    have heq : (fun u ↦ |ψ' u| ^ δ) = fun u ↦ (M ^ δ)⁻¹ * |ψ u| ^ δ := funext fun u ↦ by
      dsimp only [ψ']; rw [abs_div, abs_of_pos hM_pos, Real.div_rpow (abs_nonneg _) hM_pos.le,
        div_eq_inv_mul]
    rw [heq]; exact hψδ.mul_left _
  have hev := eventually_abs_tsum_tail_div_le h_indep h_ident hδ0 hδα hδ1 (div_pos hε hM_pos)
    h_rv hψ'δ hψ'_le zero_lt_one
  refine ⟨2 * (8 / (ε / M)) ^ α * (∑' u : ι, |ψ' u| ^ δ) + 1, hev.mono fun x hx ↦ ?_⟩
  dsimp only
  have hset_eq : {ω | ε * x < ∑' u : ι, |ψ u * ξ u ω|} =
      {ω | (ε / M) * x < ∑' u : ι, |ψ' u * ξ u ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, ψ']
    have htsum_div : (∑' u : ι, |ψ u / M * ξ u ω|) = (∑' u : ι, |ψ u * ξ u ω|) / M := by
      have : (fun u : ι ↦ |ψ u / M * ξ u ω|) = fun u : ι ↦ M⁻¹ * |ψ u * ξ u ω| := funext fun u ↦ by
        rw [div_mul_eq_mul_div, abs_div, abs_of_pos hM_pos, div_eq_inv_mul]
      rw [this, tsum_mul_left, inv_mul_eq_div]
    rw [htsum_div, div_mul_eq_mul_div]
    exact ⟨fun h ↦ div_lt_div_of_pos_right h hM_pos,
      fun h ↦ (div_lt_div_iff_of_pos_right hM_pos).mp h⟩
  rwa [hset_eq]

/-- Uniform Chernoff–Potter asymptotic tail bound: when $|\psi_u| \le 1$ for all $u \in \iota$ and
$\sum_{u \in \iota} |\psi_u|^\delta < \infty$ for $\delta \in (0, \alpha) \cap (0, 1]$, the
asymptotic upper tail ratio of $\sum_{u \in \iota} |\psi_u \xi_u|$ at threshold $\varepsilon x$ is
at most $2 (8 / \varepsilon)^\alpha \sum_{u \in \iota} |\psi_u|^\delta$. -/
theorem limsup_abs_tsum_tail_div_le {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α δ ε : ℝ} (hδ0 : 0 < δ) (hδα : δ < α) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ} (hψ : Summable (fun u ↦ |ψ u| ^ δ)) (hψ_le : ∀ u, |ψ u| ≤ 1) :
    limsup
      (fun x : ℝ ↦ P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ u ω|} /
        P.real {ω | x < |ξ u₀ ω|}) atTop ≤
      2 * (8 / ε) ^ α * ∑' u : ι, |ψ u| ^ δ := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun x : ℝ ↦ P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ u ω|} /
        P.real {ω | x < |ξ u₀ ω|}) := by
    refine ⟨0, fun b hb ↦ ?_⟩
    have hnn : ∀ᶠ x in atTop,
        0 ≤ P.real {ω | ε * x < ∑' u : ι, |ψ u * ξ u ω|} / P.real {ω | x < |ξ u₀ ω|} :=
      h_rv.eventually_pos.mono fun _ hx ↦ div_nonneg measureReal_nonneg hx.le
    obtain ⟨_, h0, hbx⟩ := (hnn.and (eventually_map.mp hb)).exists
    exact h0.trans hbx
  exact le_of_forall_pos_le_add fun _ hη ↦ limsup_le_of_le hcobdd
    (eventually_abs_tsum_tail_div_le h_indep h_ident hδ0 hδα hδ1 hε h_rv hψ hψ_le hη)

private lemma tsum_eq_finset_sum_add_compl {ι : Type*} [DecidableEq ι] {f : ι → ℝ}
    (hf : Summable f) (F : Finset ι) :
    (∑' u : ι, f u) = (∑ u ∈ F, f u) + ∑' u : ι, if u ∈ F then 0 else f u := by
  have h1 : Summable (fun u : ι ↦ if u ∈ F then f u else 0) :=
    summable_of_ne_finset_zero fun _ hu ↦ ite_eq_right hu
  have h2 : Summable (fun u : ι ↦ if u ∈ F then 0 else f u) :=
    Summable.of_abs <| hf.abs.of_norm_bounded fun u ↦ by
      split_ifs
      · simp
      · rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hadd := h1.tsum_add h2
  have hpt : (fun u : ι ↦ (if u ∈ F then f u else 0) + (if u ∈ F then 0 else f u)) = f :=
    funext fun u ↦ by split_ifs <;> simp
  rw [hpt, tsum_eq_sum fun _ hu ↦ ite_eq_right hu,
    Finset.sum_congr rfl fun _ hu ↦ ite_eq_left hu] at hadd
  exact hadd

/-- Finite-truncation remainder tail vanishing: for every $\varepsilon > 0$, the asymptotic upper
tail ratio of $\sum_{u \notin F} |\psi_u \xi_u|$ tends to $0$ along the filter `atTop` of finite
subsets $F \subseteq \iota$. -/
theorem tendsto_limsup_tail_tsum_div_nhds_zero {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {u₀ : ι} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ u, IdentDistrib (ξ u) (ξ u₀) P P)
    {α : ℝ} (h_rv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ P.real {ω | t < |ξ u₀ ω|}) (-α))
    {ψ : ι → ℝ} (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun F : Finset ι ↦ limsup
        (fun x : ℝ ↦
          P.real {ω | ε * x < ∑' u : {u : ι // u ∉ F}, |ψ u * ξ u ω|} /
            P.real {ω | x < |ξ u₀ ω|}) atTop)
      atTop (𝓝 0) := by
  classical
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ
  have hfin : {u : ι | 1 ≤ |ψ u| ^ δ}.Finite := by
    simpa only [eventually_cofinite, not_lt] using
      hψδ.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  let F₀ : Finset ι := hfin.toFinset
  have hrem_zero : Tendsto
      (fun F : Finset ι ↦ 2 * (8 / ε) ^ α * (∑' u : ι, if u ∈ F then 0 else |ψ u| ^ δ))
      atTop (𝓝 0) := by
    have htsum_sub : ∀ F : Finset ι,
        (∑' u : ι, if u ∈ F then 0 else |ψ u| ^ δ) =
          (∑' u : ι, |ψ u| ^ δ) - ∑ u ∈ F, |ψ u| ^ δ := fun F ↦ by
      linarith [tsum_eq_finset_sum_add_compl hψδ F]
    simp_rw [htsum_sub]
    have hdiff : Tendsto (fun F : Finset ι ↦ (∑' u : ι, |ψ u| ^ δ) - ∑ u ∈ F, |ψ u| ^ δ)
        atTop (𝓝 0) := by
      simpa only [sub_self, SummationFilter.unconditional_filter] using
        (tendsto_const_nhds (x := ∑' u : ι, |ψ u| ^ δ)).sub hψδ.hasSum
    simpa using hdiff.const_mul (2 * (8 / ε) ^ α)
  refine squeeze_zero_norm' ?_ hrem_zero
  filter_upwards [eventually_ge_atTop F₀] with F hF₀
  let ψF : ι → ℝ := fun u ↦ if u ∈ F then 0 else ψ u
  have hψF_le : ∀ u, |ψF u| ≤ 1 := fun u ↦ by
    dsimp only [ψF]; split_ifs with hu; · simp
    have hlt : |ψ u| ^ δ < 1 := not_le.mp fun hle ↦ hu (hF₀ (hfin.mem_toFinset.mpr hle))
    by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hδ0]
  have hψFδ_eq : (fun u : ι ↦ |ψF u| ^ δ) = fun u : ι ↦ if u ∈ F then 0 else |ψ u| ^ δ :=
    funext fun u ↦ by dsimp only [ψF]; split_ifs <;> simp [Real.zero_rpow hδ0.ne']
  have hψFδ : Summable (fun u ↦ |ψF u| ^ δ) := by
    rw [hψFδ_eq]
    exact hψδ.of_norm_bounded fun u ↦ by
      split_ifs
      · simpa using Real.rpow_nonneg (abs_nonneg (ψ u)) δ
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) δ)]
  have hsub_tsum : ∀ ω : Ω,
      (∑' u : {u : ι // u ∉ F}, |ψ u * ξ u ω|) = ∑' u : ι, |ψF u * ξ u ω| := fun ω ↦ by
    change (∑' u : ((F : Set ι)ᶜ : Set ι), |ψ u * ξ u ω|) = _
    rw [tsum_subtype (s := (F : Set ι)ᶜ) (f := fun u ↦ |ψ u * ξ u ω|)]
    congr 1; ext u; dsimp only [ψF]; by_cases hu : u ∈ F <;> simp [hu]
  simp_rw [hsub_tsum]
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun x : ℝ ↦ P.real {ω | ε * x < ∑' u : ι, |ψF u * ξ u ω|} /
        P.real {ω | x < |ξ u₀ ω|}) :=
    isBoundedUnder_abs_tsum_tail_div h_indep h_ident h_rv ⟨δ, hδ0, hδα, hδ1, hψFδ⟩ hε
  have hls_nn : 0 ≤ limsup
      (fun x : ℝ ↦ P.real {ω | ε * x < ∑' u : ι, |ψF u * ξ u ω|} /
        P.real {ω | x < |ξ u₀ ω|}) atTop := by
    refine le_limsup_of_le hbdd fun b hb ↦ ?_
    have hnn : ∀ᶠ x in atTop,
        0 ≤ P.real {ω | ε * x < ∑' u : ι, |ψF u * ξ u ω|} / P.real {ω | x < |ξ u₀ ω|} :=
      h_rv.eventually_pos.mono fun _ hx ↦ div_nonneg measureReal_nonneg hx.le
    obtain ⟨_, h0, hbx⟩ := (hnn.and hb).exists
    exact h0.trans hbx
  rw [Real.norm_of_nonneg hls_nn]
  simpa only [hψFδ_eq] using
    limsup_abs_tsum_tail_div_le h_indep h_ident hδ0 hδα hδ1 hε h_rv hψFδ hψF_le

end ChernoffPotterTailBound

end ProbabilityTheory
