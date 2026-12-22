module

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Finite-Alphabet $f$-Divergences and Asymptotic Range Bounds

This module specializes measure-theoretic Csiszár $f$-divergences (`InformationTheory.fDiv`) to
finite measurable singleton spaces, establishes the universal asymptotic upper bound
`InformationTheory.fDivMax` ($\mathsf{D}_m(f) = f(0^+) + \lim_{t \to \infty} f(t) / t$), and proves
strict interior containment $D_f(\mu \Vert \nu) < \mathsf{D}_m(f)$ for absolutely continuous
distributions on finite alphabets whenever $\mathsf{D}_m(f) > 0$.

## Main declarations

* `InformationTheory.fDivAsymptoticSlope`, `InformationTheory.fDivMaxEReal`,
  `InformationTheory.fDivMax`: asymptotic slope $\lim_{t \to \infty} (f(t) - f(1)) / (t - 1)$ and
  upper range bound $\mathsf{D}_m(f) = f(0^+) + \lim_{t \to \infty} f(t) / t$ in `EReal` and
  `ℝ≥0∞`.
* `InformationTheory.fDivMax_eq_of_tendsto`, `InformationTheory.fDivMax_eq_top_of_tendsto`: exact
  evaluation of `fDivMax f` from the right-hand limit at `0` and linear growth rate at `∞`.
* `InformationTheory.fDiv_le_fDivMax`: universal upper bound
  $D_f(\mu \Vert \nu) \le \mathsf{D}_m(f)$ for all probability measures $\mu \ll \nu$ on any
  measurable space.
* `InformationTheory.fDiv_eq_ofReal_sum_of_ac`, `InformationTheory.fDiv_lt_top_of_ac`,
  `InformationTheory.fDiv_PMF_eq_ofReal_sum`: exact finite-alphabet summation formulas and
  finiteness for continuous convex generators on $[0, \infty)$.
* `InformationTheory.fDiv_lt_fDivMax_of_pos`: strict inequality
  $D_f(\mu \Vert \nu) < \mathsf{D}_m(f)$ on finite alphabets whenever $\mathsf{D}_m(f) > 0$.

## References

* Hamidreza Abin, Amin Gohari, *On the Subadditivity of Mutual f-Information*, arXiv:2610.21231
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

section AsymptoticBound

/-- Asymptotic secant slope $\sup_{t > 1} (f(t) - f(1)) / (t - 1)$ in `EReal`. -/
noncomputable def fDivAsymptoticSlope (f : ℝ → ℝ) : EReal :=
  ⨆ t : Set.Ioi (1 : ℝ), (((f t - f 1) / ((t : ℝ) - 1) : ℝ) : EReal)

/-- Definitional unfolding of `fDivAsymptoticSlope`. -/
theorem fDivAsymptoticSlope_def (f : ℝ → ℝ) :
    fDivAsymptoticSlope f =
      ⨆ t : Set.Ioi (1 : ℝ), (((f t - f 1) / ((t : ℝ) - 1) : ℝ) : EReal) := by rfl

/-- Asymptotic secant slope of a constant generator vanishes. -/
@[simp]
theorem fDivAsymptoticSlope_const (c : ℝ) :
    fDivAsymptoticSlope (fun _ ↦ c) = 0 := by
  rw [fDivAsymptoticSlope_def]
  simp

/-- Asymptotic secant slope of the zero generator vanishes. -/
@[simp]
theorem fDivAsymptoticSlope_zero : fDivAsymptoticSlope 0 = 0 :=
  fDivAsymptoticSlope_const 0

/-- Extended-real asymptotic range bound
$\mathsf{D}_m(f) = f(0^+) + \sup_{t > 1} (f(t) - f(1)) / (t - 1)$ in `EReal`. -/
noncomputable def fDivMaxEReal (f : ℝ → ℝ) : EReal :=
  fDivAtZero f + fDivAsymptoticSlope f

/-- Definitional unfolding of `fDivMaxEReal`. -/
theorem fDivMaxEReal_def (f : ℝ → ℝ) :
    fDivMaxEReal f = fDivAtZero f + fDivAsymptoticSlope f := by rfl

/-- Extended-real asymptotic range bound of a constant generator. -/
@[simp]
theorem fDivMaxEReal_const (c : ℝ) :
    fDivMaxEReal (fun _ ↦ c) = (c : EReal) := by
  have htend : Tendsto (fun _ : ℝ ↦ (c : EReal)) (𝓝[>] 0) (𝓝 (c : EReal)) :=
    tendsto_const_nhds
  have hat0 : fDivAtZero (fun _ ↦ c) = (c : EReal) := by
    rw [fDivAtZero_def]
    exact htend.limUnder_eq
  rw [fDivMaxEReal_def, hat0, fDivAsymptoticSlope_const, add_zero]

/-- Extended-real asymptotic range bound of the zero generator vanishes. -/
@[simp]
theorem fDivMaxEReal_zero : fDivMaxEReal 0 = 0 :=
  fDivMaxEReal_const 0

/-- Extended-nonnegative asymptotic range bound $\mathsf{D}_m(f) \in [0, \infty]$ of a convex
$f$-divergence generator. -/
noncomputable def fDivMax (f : ℝ → ℝ) : ℝ≥0∞ :=
  (fDivMaxEReal f).toENNReal

/-- Definitional unfolding of `fDivMax`. -/
theorem fDivMax_def (f : ℝ → ℝ) :
    fDivMax f = (fDivMaxEReal f).toENNReal := by rfl

/-- Asymptotic range bound of a constant generator. -/
@[simp]
theorem fDivMax_const (c : ℝ) :
    fDivMax (fun _ ↦ c) = ENNReal.ofReal c := by
  rw [fDivMax_def, fDivMaxEReal_const, EReal.real_coe_toENNReal]

/-- Asymptotic range bound of the zero generator vanishes. -/
@[simp]
theorem fDivMax_zero : fDivMax 0 = 0 := by
  rw [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, fDivMax_const, ENNReal.ofReal_zero]

private lemma monotoneOn_secant_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    MonotoneOn (fun t : ℝ ↦ (f t - f 1) / (t - 1)) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
  have hy0 : (0 : ℝ) < y := zero_lt_one.trans hy
  have hsl := hf.slope_mono (x := 1) zero_lt_one ⟨hx0, hx.ne'⟩ ⟨hy0, hy.ne'⟩ hxy
  simpa only [slope_def_field] using hsl

private lemma tendsto_fDivAsymptoticSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Tendsto (fun t : ℝ ↦ (((f t - f 1) / (t - 1) : ℝ) : EReal)) atTop
      (𝓝 (fDivAsymptoticSlope f)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [fDivAsymptoticSlope_def] at ha
    obtain ⟨y, ⟨⟨t₀, ht₀⟩, rfl⟩, hay⟩ := lt_sSup_iff.mp ha
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hay.trans_le (EReal.coe_le_coe_iff.mpr
      (monotoneOn_secant_one hf ht₀ (ht₀.trans_le ht) ht))
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hle : (((f t - f 1) / (t - 1) : ℝ) : EReal) ≤ fDivAsymptoticSlope f :=
      le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ (((f s - f 1) / ((s : ℝ) - 1) : ℝ) : EReal)) ⟨t, ht⟩
    exact hle.trans_lt hb

private lemma tendsto_div_id_eq_asymptoticSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) :
    Tendsto (fun t : ℝ ↦ ((f t / t : ℝ) : EReal)) atTop (𝓝 (fDivAsymptoticSlope f)) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 - 1 / t : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.sub h0
  have h1' : Tendsto (fun t : ℝ ↦ (((1 - 1 / t : ℝ) : EReal))) atTop (𝓝 (1 : EReal)) :=
    continuous_coe_real_ereal.tendsto 1 |>.comp h1
  have hmul : Tendsto (fun t : ℝ ↦
      (((f t - f 1) / (t - 1) : ℝ) : EReal) * (((1 - 1 / t : ℝ) : EReal))) atTop
      (𝓝 (fDivAsymptoticSlope f * 1)) :=
    EReal.Tendsto.mul (tendsto_fDivAsymptoticSlope hf) h1'
      (Or.inr (EReal.coe_ne_bot 1)) (Or.inr (EReal.coe_ne_top 1))
      (Or.inr one_ne_zero) (Or.inr one_ne_zero)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [← EReal.coe_mul]
  congr 1
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have ht1 : t - 1 ≠ 0 := (sub_pos.mpr ht).ne'
  rw [hf1, sub_zero]
  field_simp

/-- Evaluation of `fDivMax f` when `f t → f₀` as `t ↓ 0` and `f t / t → L` as `t → ∞`. -/
theorem fDivMax_eq_of_tendsto {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {f₀ L : ℝ} (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hL : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 L)) :
    fDivMax f = ENNReal.ofReal (f₀ + L) := by
  have hat0 : fDivAtZero f = (f₀ : EReal) :=
    tendsto_nhds_unique (tendsto_fDivAtZero hf) (continuous_coe_real_ereal.tendsto f₀ |>.comp hf₀)
  have haslope : fDivAsymptoticSlope f = (L : EReal) :=
    tendsto_nhds_unique (tendsto_div_id_eq_asymptoticSlope hf hf1)
      (continuous_coe_real_ereal.tendsto L |>.comp hL)
  rw [fDivMax_def, fDivMaxEReal_def, hat0, haslope, ← EReal.coe_add, EReal.real_coe_toENNReal]

/-- Evaluation `fDivMax f = ⊤` when `f t / t → ∞` as `t → ∞`. -/
theorem fDivMax_eq_top_of_tendsto {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (htop : Tendsto (fun t : ℝ ↦ f t / t) atTop atTop) :
    fDivMax f = ⊤ := by
  have haslope : fDivAsymptoticSlope f = ⊤ :=
    tendsto_nhds_unique (tendsto_div_id_eq_asymptoticSlope hf hf1)
      (EReal.tendsto_coe_atTop.comp htop)
  rw [fDivMax_def, fDivMaxEReal_def, haslope, EReal.add_top_of_ne_bot (fDivAtZero_ne_bot hf)]
  simp

private lemma fDivAsymptoticSlope_ne_bot (f : ℝ → ℝ) :
    fDivAsymptoticSlope f ≠ ⊥ := by
  have hle : (((f 2 - f 1) / ((2 : ℝ) - 1) : ℝ) : EReal) ≤ fDivAsymptoticSlope f :=
    le_iSup (fun t : Set.Ioi (1 : ℝ) ↦ (((f t - f 1) / ((t : ℝ) - 1) : ℝ) : EReal))
      ⟨2, one_lt_two⟩
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hle)

private lemma subgrad_le_asymptoticSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {L : ℝ} (hL : fDivAsymptoticSlope f = (L : EReal)) :
    fDivSubgrad f ≤ L := by
  have h1 : fDivSubgrad f ≤ (f 2 - f 1) / (2 - 1) := by
    have hspec := fDivSubgrad_spec hf hf1 (t := 2) zero_lt_two
    linarith
  have h2 : (((f 2 - f 1) / ((2 : ℝ) - 1) : ℝ) : EReal) ≤ (L : EReal) := by
    rw [← hL]
    exact le_iSup (fun t : Set.Ioi (1 : ℝ) ↦ (((f t - f 1) / ((t : ℝ) - 1) : ℝ) : EReal))
      ⟨2, one_lt_two⟩
  exact h1.trans (EReal.coe_le_coe_iff.mp h2)

private lemma le_asymptoticSlope_of_one_lt {f : ℝ → ℝ}
    {L : ℝ} (hL : fDivAsymptoticSlope f = (L : EReal)) {t : ℝ} (ht : 1 < t) :
    (f t - f 1) / (t - 1) ≤ L := by
  have hle : (((f t - f 1) / (t - 1) : ℝ) : EReal) ≤ (L : EReal) := by
    rw [← hL]
    exact le_iSup (fun s : Set.Ioi (1 : ℝ) ↦ (((f s - f 1) / ((s : ℝ) - 1) : ℝ) : EReal))
      ⟨t, ht⟩
  exact EReal.coe_le_coe_iff.mp hle

private lemma convex_le_zero_one_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {f₀ : ℝ} (hf₀ : fDivAtZero f = (f₀ : EReal))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    f t ≤ (1 - t) * f₀ := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp [hf1]
  have htend0 : Tendsto f (𝓝[>] 0) (𝓝 f₀) := by
    have ht0' := tendsto_fDivAtZero hf
    rw [hf₀] at ht0'
    exact EReal.tendsto_coe.mp ht0'
  have hle : ∀ u ∈ Set.Ioo (0 : ℝ) t,
      f t ≤ ((1 - t) / (1 - u)) * f u + ((t - u) / (1 - u)) * f 1 := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr (hu.2.trans hlt)
    have ha_nn : 0 ≤ (1 - t) / (1 - u) := div_nonneg (sub_nonneg.mpr hlt.le) h1u.le
    have hb_nn : 0 ≤ (t - u) / (1 - u) := div_nonneg (sub_nonneg.mpr hu.2.le) h1u.le
    have hab : (1 - t) / (1 - u) + (t - u) / (1 - u) = 1 := by
      rw [← add_div, show (1 - t) + (t - u) = 1 - u by ring, div_self h1u.ne']
    have hcomb : ((1 - t) / (1 - u)) * u + ((t - u) / (1 - u)) * 1 = t := by
      field_simp [h1u.ne']
      ring
    have hconv := hf.2 hu.1 zero_lt_one ha_nn hb_nn hab
    simp only [smul_eq_mul] at hconv
    rwa [hcomb] at hconv
  have htend_rhs : Tendsto (fun u : ℝ ↦ ((1 - t) / (1 - u)) * f u + ((t - u) / (1 - u)) * f 1)
      (𝓝[>] 0) (𝓝 ((1 - t) * f₀ + t * f 1)) := by
    have hc1 : ContinuousAt (fun u : ℝ ↦ (1 - t) / (1 - u)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hc2 : ContinuousAt (fun u : ℝ ↦ (t - u) / (1 - u)) 0 :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using ((hc1.tendsto.mono_left nhdsWithin_le_nhds).mul htend0).add
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).mul_const (f 1))
  have hlim := ge_of_tendsto htend_rhs (eventually_nhdsWithin_iff.mpr
    (eventually_of_mem (Iio_mem_nhds ht0) fun u hu_lt hu_pos ↦ hle u ⟨hu_pos, hu_lt⟩))
  simpa [hf1] using hlim

private lemma convex_linear_growth_bound {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {f₀ L : ℝ} (hf₀ : fDivAtZero f = (f₀ : EReal))
    (hL : fDivAsymptoticSlope f = (L : EReal)) {t : ℝ} (ht : 0 < t) :
    f t ≤ f₀ + L * t := by
  have ha_le : fDivSubgrad f ≤ L := subgrad_le_asymptoticSlope hf hf1 hL
  have h0_nn : 0 ≤ f₀ + fDivSubgrad f := by
    have ht0' : Tendsto f (𝓝[>] 0) (𝓝 f₀) := by
      have ht0 := tendsto_fDivAtZero hf
      rw [hf₀] at ht0
      exact EReal.tendsto_coe.mp ht0
    have hc : ContinuousAt (fun s : ℝ ↦ fDivSubgrad f * (s - 1)) 0 := by fun_prop
    have htend : Tendsto (fun s : ℝ ↦ f s - fDivSubgrad f * (s - 1))
        (𝓝[>] 0) (𝓝 (f₀ + fDivSubgrad f)) := by
      simpa using ht0'.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦
      sub_nonneg.mpr (fDivSubgrad_spec hf hf1 hs))
  have hf₀L_nn : 0 ≤ f₀ + L := by linarith
  rcases le_or_gt t 1 with ht1 | ht1
  · have hch := convex_le_zero_one_chord hf hf1 hf₀ ht ht1
    nlinarith
  · have hsl := le_asymptoticSlope_of_one_lt hL ht1
    have ht1_pos : 0 < t - 1 := sub_pos.mpr ht1
    have hmul := mul_le_mul_of_nonneg_right hsl ht1_pos.le
    rw [div_mul_cancel₀ _ ht1_pos.ne', hf1, sub_zero] at hmul
    linarith

private lemma convex_linear_growth_strict {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {f₀ L : ℝ} (hf₀ : fDivAtZero f = (f₀ : EReal))
    (hL : fDivAsymptoticSlope f = (L : EReal)) (hpos : 0 < f₀ + L) {t : ℝ} (ht : 0 < t) :
    f t < f₀ + L * t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hch := convex_le_zero_one_chord hf hf1 hf₀ ht ht1
    nlinarith
  · have hsl := le_asymptoticSlope_of_one_lt hL ht1
    have ht1_pos : 0 < t - 1 := sub_pos.mpr ht1
    have hmul := mul_le_mul_of_nonneg_right hsl ht1_pos.le
    rw [div_mul_cancel₀ _ ht1_pos.ne', hf1, sub_zero] at hmul
    linarith

private lemma fDivIntegrand_zero_eq_of_atZero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {f₀ : ℝ} (hf₀ : fDivAtZero f = (f₀ : EReal)) :
    fDivIntegrand f 0 = ENNReal.ofReal (f₀ + fDivSubgrad f) := by
  set a : ℝ := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  rw [fDivIntegrand_def]
  have htend1 : Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) :=
    ((continuousOn_fDivShifted hf hf1 ha).continuousWithinAt le_rfl).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have ht0 : Tendsto f (𝓝[>] 0) (𝓝 f₀) := by
    have ht0' := tendsto_fDivAtZero hf
    rw [hf₀] at ht0'
    exact EReal.tendsto_coe.mp ht0'
  have htend2 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (f₀ + a))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ a * (t - 1)) 0 := by fun_prop
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using ht0.sub (hc.tendsto.mono_left nhdsWithin_le_nhds))
  have hev : fDivShifted f a =ᶠ[𝓝[>] 0] fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fDivShifted_of_pos f a ht
  exact tendsto_nhds_unique (htend1.congr' hev) htend2

/-- **Universal asymptotic upper bound on $f$-divergence**: for any generator `f` convex on
`(0, ∞)` with `f 1 = 0` and any probability measures `μ ≪ ν` on an arbitrary measurable space,
`fDiv f μ ν ≤ fDivMax f`. -/
theorem fDiv_le_fDivMax {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv f μ ν ≤ fDivMax f := by
  by_cases htop : fDivMax f = ⊤
  · rw [htop]; exact le_top
  have hne_top_ereal : fDivMaxEReal f ≠ ⊤ := by
    intro h; apply htop; rw [fDivMax_def, h]; simp
  have hat0_ne_top : fDivAtZero f ≠ ⊤ := by
    intro h; apply hne_top_ereal
    rw [fDivMaxEReal_def, h, EReal.top_add_of_ne_bot (fDivAsymptoticSlope_ne_bot f)]
  have haslope_ne_top : fDivAsymptoticSlope f ≠ ⊤ := by
    intro h; apply hne_top_ereal
    rw [fDivMaxEReal_def, h, EReal.add_top_of_ne_bot (fDivAtZero_ne_bot hf)]
  set f₀ : ℝ := (fDivAtZero f).toReal
  set L : ℝ := (fDivAsymptoticSlope f).toReal
  have hf₀ : fDivAtZero f = (f₀ : EReal) :=
    (EReal.coe_toReal hat0_ne_top (fDivAtZero_ne_bot hf)).symm
  have hL : fDivAsymptoticSlope f = (L : EReal) :=
    (EReal.coe_toReal haslope_ne_top (fDivAsymptoticSlope_ne_bot f)).symm
  set a : ℝ := fDivSubgrad f
  have ha_le : a ≤ L := subgrad_le_asymptoticSlope hf hf1 hL
  have h0_nn : 0 ≤ f₀ + a := by
    have ht0 : Tendsto f (𝓝[>] 0) (𝓝 f₀) := EReal.tendsto_coe.mp (hf₀ ▸ tendsto_fDivAtZero hf)
    have hc : ContinuousAt (fun t : ℝ ↦ a * (t - 1)) 0 := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦ f t - a * (t - 1)) (𝓝[>] 0) (𝓝 (f₀ + a)) := by
      simpa using ht0.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦
      sub_nonneg.mpr (fDivSubgrad_spec hf hf1 ht))
  have h0_eq : fDivIntegrand f 0 = ENNReal.ofReal (f₀ + a) :=
    fDivIntegrand_zero_eq_of_atZero hf hf1 hf₀
  have hpt : ∀ t : ℝ, 0 ≤ t →
      fDivIntegrand f t ≤ ENNReal.ofReal (f₀ + a) + ENNReal.ofReal (L - a) * ENNReal.ofReal t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [h0_eq]
    · rw [fDivIntegrand_def, fDivShifted_of_pos f a ht_pos,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr ha_le),
        ← ENNReal.ofReal_add h0_nn (mul_nonneg (sub_nonneg.mpr ha_le) ht_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgb := convex_linear_growth_bound hf hf1 hf₀ hL ht_pos
      have hid : (f₀ + a) + (L - a) * t = (f₀ + L * t) - a * (t - 1) := by ring
      linarith
  rw [fDiv_of_ac f hμν]
  have hrn_meas : Measurable (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) :=
    ENNReal.measurable_ofReal.comp (μ.measurable_rnDeriv ν).ennreal_toReal
  have hrn_int : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal) ∂ν = 1 := by
    have hae : (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) =ᵐ[ν] μ.rnDeriv ν := by
      filter_upwards [μ.rnDeriv_ne_top ν] with x hx using ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hμν, measure_univ]
  calc
    ∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal (f₀ + a) +
            ENNReal.ofReal (L - a) * ENNReal.ofReal ((μ.rnDeriv ν x).toReal) ∂ν :=
          lintegral_mono fun x ↦ hpt _ ENNReal.toReal_nonneg
    _ = ENNReal.ofReal (f₀ + a) + ENNReal.ofReal (L - a) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hrn_meas, hrn_int, mul_one]
    _ = ENNReal.ofReal (f₀ + L) := by
          rw [← ENNReal.ofReal_add h0_nn (sub_nonneg.mpr ha_le)]
          congr 1; ring
    _ = fDivMax f := by
          rw [fDivMax_def, fDivMaxEReal_def, hf₀, hL, ← EReal.coe_add, EReal.real_coe_toENNReal]

end AsymptoticBound

section FiniteSum

private lemma ennreal_sum_lt_sum {α : Type*} (s : Finset α) {f g : α → ℝ≥0∞}
    (hle : ∀ x ∈ s, f x ≤ g x) (hg_top : ∀ x ∈ s, g x ≠ ⊤)
    {x₀ : α} (hx₀ : x₀ ∈ s) (hlt : f x₀ < g x₀) :
    ∑ x ∈ s, f x < ∑ x ∈ s, g x := by
  classical
  rw [← Finset.add_sum_erase s f hx₀, ← Finset.add_sum_erase s g hx₀]
  exact ENNReal.add_lt_add_of_lt_of_le
    (ENNReal.sum_ne_top.mpr fun y hy ↦
      ne_top_of_le_ne_top (hg_top y (Finset.mem_of_mem_erase hy))
        (hle y (Finset.mem_of_mem_erase hy)))
    hlt (Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy))

section FintypeSum

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Finite-alphabet summation formula for $f$-divergence**: for probability measures `μ ≪ ν` on
a finite measurable singleton space and a generator `f` convex on `(0, ∞)` with `f 1 = 0` and
continuous from the right at `0`, `fDiv f μ ν` equals
`ENNReal.ofReal (∑ x, if ν {x} = 0 then 0 else ν.real {x} * f (μ.real {x} / ν.real {x}))`. -/
theorem fDiv_eq_ofReal_sum_of_ac {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : ContinuousWithinAt f (Set.Ici 0) 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv f μ ν =
      ENNReal.ofReal
        (∑ x : α, if ν {x} = 0 then 0 else ν.real {x} * f (μ.real {x} / ν.real {x})) := by
  set a : ℝ := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have ht0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hcont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hf₀ : fDivAtZero f = (f 0 : EReal) :=
    tendsto_nhds_unique (tendsto_fDivAtZero hf)
      (continuous_coe_real_ereal.tendsto (f 0) |>.comp ht0)
  have h0_eq : fDivShifted f a 0 = ENNReal.ofReal (f 0 + a) := by
    simpa [fDivIntegrand_def] using fDivIntegrand_zero_eq_of_atZero hf hf1 hf₀
  have h0_nn : 0 ≤ f 0 + a := by
    have hc : ContinuousAt (fun t : ℝ ↦ a * (t - 1)) 0 := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦ f t - a * (t - 1)) (𝓝[>] 0) (𝓝 (f 0 + a)) := by
      simpa using ht0.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (ha t ht))
  have hterm_nn : ∀ x : α,
      0 ≤ (if ν {x} = 0 then 0 else ν.real {x} * (f (μ.real {x} / ν.real {x}) -
        a * (μ.real {x} / ν.real {x} - 1))) := by
    intro x
    split_ifs with hνx
    · exact le_rfl
    · have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hνx (measure_ne_top ν _)
      rcases eq_or_lt_of_le (div_nonneg (measureReal_nonneg (μ := μ) (s := {x})) hν_pos.le) with
        hr0 | hr_pos
      · have hr0' : μ.real {x} / ν.real {x} = 0 := hr0.symm
        rw [hr0']
        simpa using mul_nonneg hν_pos.le h0_nn
      · exact mul_nonneg hν_pos.le (sub_nonneg.mpr (ha _ hr_pos))
  have hpt : ∀ x : α,
      fDivShifted f a (μ.rnDeriv ν x).toReal * ν {x} =
        ENNReal.ofReal (if ν {x} = 0 then 0 else ν.real {x} * (f (μ.real {x} / ν.real {x}) -
          a * (μ.real {x} / ν.real {x} - 1))) := by
    intro x
    by_cases hνx : ν {x} = 0
    · simp [hνx]
    · rw [ite_eq_right hνx, Measure.rnDeriv_eq_measure_singleton_div hνx (measure_ne_top ν _),
        ENNReal.toReal_div]
      change fDivShifted f a (μ.real {x} / ν.real {x}) * ν {x} = _
      have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hνx (measure_ne_top ν _)
      have hν_eq : ν {x} = ENNReal.ofReal (ν.real {x}) :=
        (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      rw [hν_eq]
      rcases eq_or_lt_of_le (div_nonneg (measureReal_nonneg (μ := μ) (s := {x})) hν_pos.le) with
        hr0 | hr_pos
      · have hr0' : μ.real {x} / ν.real {x} = 0 := hr0.symm
        rw [hr0', h0_eq, ← ENNReal.ofReal_mul h0_nn]
        congr 1; simp; ring
      · rw [fDivShifted_of_pos f a hr_pos, ← ENNReal.ofReal_mul (sub_nonneg.mpr (ha _ hr_pos))]
        congr 1; ring
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha hμν, lintegral_fintype]
  simp_rw [hpt]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hterm_nn x]
  congr 1
  have hsum_diff :
      (∑ x : α, if ν {x} = 0 then 0 else ν.real {x} * (f (μ.real {x} / ν.real {x}) -
        a * (μ.real {x} / ν.real {x} - 1))) =
      (∑ x : α, if ν {x} = 0 then 0 else ν.real {x} * f (μ.real {x} / ν.real {x})) -
      a * ((∑ x : α, μ.real {x}) - (∑ x : α, ν.real {x})) := by
    have hterm_eq : ∀ x : α,
        (if ν {x} = 0 then 0 else ν.real {x} * (f (μ.real {x} / ν.real {x}) -
          a * (μ.real {x} / ν.real {x} - 1))) =
        (if ν {x} = 0 then 0 else ν.real {x} * f (μ.real {x} / ν.real {x})) -
          a * (μ.real {x} - ν.real {x}) := by
      intro x
      split_ifs with hνx
      · have hμx : μ {x} = 0 := hμν (measure_mono_null (Set.singleton_subset_iff.mpr rfl) hνx)
        simp [Measure.real, hνx, hμx]
      · have hν_pos : 0 < ν.real {x} := ENNReal.toReal_pos hνx (measure_ne_top ν _)
        field_simp [hν_pos.ne']
    rw [Finset.sum_congr rfl fun x _ ↦ hterm_eq x, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  have hsum_μ : ∑ x : α, μ.real {x} = 1 := by
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ _, sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  have hsum_ν : ∑ x : α, ν.real {x} = 1 := by
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum fun x _ ↦ measure_ne_top ν _, sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  rw [hsum_diff, hsum_μ, hsum_ν, sub_self, mul_zero, sub_zero]

/-- **PMF finite-alphabet summation formula for $f$-divergence**: for probability mass functions
`p, q : PMF α` with `∀ x, q x = 0 → p x = 0`, `fDiv f p.toMeasure q.toMeasure` equals
`ENNReal.ofReal (∑ x, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal))`. -/
theorem fDiv_PMF_eq_ofReal_sum {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : ContinuousWithinAt f (Set.Ici 0) 0) (p q : PMF α)
    (hpq : ∀ x : α, q x = 0 → p x = 0) :
    fDiv f p.toMeasure q.toMeasure =
      ENNReal.ofReal
        (∑ x : α, if q x = 0 then 0 else (q x).toReal * f ((p x).toReal / (q x).toReal)) := by
  have hac : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hqx : q.toMeasure {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    rw [PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)] at hqx
    rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
    exact hpq x hqx
  rw [fDiv_eq_ofReal_sum_of_ac hf hf1 hcont0 hac]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun x _ ↦ ?_)
  have hp_real : p.toMeasure.real {x} = (p x).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
  have hq_real : q.toMeasure.real {x} = (q x).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]
  have hq_eq : (q.toMeasure {x} = 0) ↔ (q x = 0) := by
    rw [PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]
  simp only [hq_eq, hp_real, hq_real]

end FintypeSum

variable {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- On a finite measurable singleton space, `fDiv f μ ν < ⊤` whenever `μ ≪ ν` and `f` is convex on
`(0, ∞)` with `f 1 = 0` and continuous from the right at `0`. -/
theorem fDiv_lt_top_of_ac {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : ContinuousWithinAt f (Set.Ici 0) 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv f μ ν < ⊤ := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [fDiv_eq_ofReal_sum_of_ac hf hf1 hcont0 hμν]
  exact ENNReal.ofReal_lt_top

/-- **Strict interior containment on finite alphabets**: for `f` convex on `(0, ∞)` with `f 1 = 0`,
`fDivAtZero f ≠ ⊤`, and `0 < fDivMax f`, every pair of probability measures `μ ≪ ν` on a finite
measurable singleton space satisfies `fDiv f μ ν < fDivMax f`. -/
theorem fDiv_lt_fDivMax_of_pos {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hat0_top : fDivAtZero f ≠ ⊤) (hpos : 0 < fDivMax f)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv f μ ν < fDivMax f := by
  let _ : Fintype α := Fintype.ofFinite α
  set f₀ : ℝ := (fDivAtZero f).toReal
  have hf₀ : fDivAtZero f = (f₀ : EReal) :=
    (EReal.coe_toReal hat0_top (fDivAtZero_ne_bot hf)).symm
  set a : ℝ := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hcont_sh : ContinuousOn (fDivShifted f a) (Set.Ici 0) :=
    continuousOn_fDivShifted hf hf1 ha
  by_cases htop : fDivMax f = ⊤
  · rw [htop]
    have hne : Nonempty α := Measure.nonempty_of_neZero μ
    let R : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ max 0 (R x))
    have hM_nn : 0 ≤ M := (le_max_left 0 (R (Classical.arbitrary α))).trans
      (Finset.le_sup' (fun x ↦ max 0 (R x)) (Finset.mem_univ _))
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
      IsCompact.exists_isMaxOn isCompact_Icc ⟨0, left_mem_Icc.mpr hM_nn⟩
        (hcont_sh.mono Icc_subset_Ici_self)
    have hlt_top : fDivIntegrand f y₀ < ⊤ := by
      rcases eq_or_lt_of_le (mem_Icc.mp hy₀_mem).1 with rfl | hy₀_pos
      · rw [fDivIntegrand_zero_eq_of_atZero hf hf1 hf₀]; exact ENNReal.ofReal_lt_top
      · rw [fDivIntegrand_def, fDivShifted_of_pos f a hy₀_pos]; exact ENNReal.ofReal_lt_top
    rw [fDiv_of_ac f hμν, lintegral_fintype]
    refine lt_of_le_of_lt
      (Finset.sum_le_sum (g := fun x ↦ fDivIntegrand f y₀ * ν {x}) fun x _ ↦ ?_) ?_
    · have hx_mem : R x ∈ Set.Icc 0 M := ⟨ENNReal.toReal_nonneg,
        (le_max_right 0 (R x)).trans (Finset.le_sup' (fun z ↦ max 0 (R z)) (Finset.mem_univ x))⟩
      have hle_y₀ : fDivIntegrand f (μ.rnDeriv ν x).toReal ≤ fDivIntegrand f y₀ := by
        rw [fDivIntegrand_def, fDivIntegrand_def]
        exact hy₀_max hx_mem
      exact mul_le_mul_of_nonneg_right hle_y₀ zero_le
    · rw [← Finset.mul_sum, sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
      exact hlt_top
  have hne_top_ereal : fDivMaxEReal f ≠ ⊤ := by
    intro h; apply htop; rw [fDivMax_def, h]; simp
  have haslope_ne_top : fDivAsymptoticSlope f ≠ ⊤ := by
    intro h; apply hne_top_ereal
    rw [fDivMaxEReal_def, h, EReal.add_top_of_ne_bot (fDivAtZero_ne_bot hf)]
  set L : ℝ := (fDivAsymptoticSlope f).toReal
  have hL : fDivAsymptoticSlope f = (L : EReal) :=
    (EReal.coe_toReal haslope_ne_top (fDivAsymptoticSlope_ne_bot f)).symm
  have ha_le : a ≤ L := subgrad_le_asymptoticSlope hf hf1 hL
  have h0_nn : 0 ≤ f₀ + a := by
    have ht0 : Tendsto f (𝓝[>] 0) (𝓝 f₀) := EReal.tendsto_coe.mp (hf₀ ▸ tendsto_fDivAtZero hf)
    have hc : ContinuousAt (fun t : ℝ ↦ a * (t - 1)) 0 := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦ f t - a * (t - 1)) (𝓝[>] 0) (𝓝 (f₀ + a)) := by
      simpa using ht0.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (ha t ht))
  have hf₀L_pos : 0 < f₀ + L := by
    rw [fDivMax_def, fDivMaxEReal_def, hf₀, hL, ← EReal.coe_add, EReal.real_coe_toENNReal,
      ENNReal.ofReal_pos] at hpos
    exact hpos
  have h0_eq : fDivIntegrand f 0 = ENNReal.ofReal (f₀ + a) :=
    fDivIntegrand_zero_eq_of_atZero hf hf1 hf₀
  have hpt_le : ∀ t : ℝ, 0 ≤ t →
      fDivIntegrand f t ≤ ENNReal.ofReal (f₀ + a) + ENNReal.ofReal (L - a) * ENNReal.ofReal t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [h0_eq]
    · rw [fDivIntegrand_def, fDivShifted_of_pos f a ht_pos,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr ha_le),
        ← ENNReal.ofReal_add h0_nn (mul_nonneg (sub_nonneg.mpr ha_le) ht_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgb := convex_linear_growth_bound hf hf1 hf₀ hL ht_pos
      linarith
  have hpt_lt : ∀ t : ℝ, 0 < t →
      fDivIntegrand f t < ENNReal.ofReal (f₀ + a) + ENNReal.ofReal (L - a) * ENNReal.ofReal t := by
    intro t ht_pos
    have hgs := convex_linear_growth_strict hf hf1 hf₀ hL hf₀L_pos ht_pos
    have ha_t := sub_nonneg.mpr (ha t ht_pos)
    have hrhs_pos : 0 < (f₀ + a) + (L - a) * t := by linarith
    rw [fDivIntegrand_def, fDivShifted_of_pos f a ht_pos,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr ha_le),
      ← ENNReal.ofReal_add h0_nn (mul_nonneg (sub_nonneg.mpr ha_le) ht_pos.le),
      ENNReal.ofReal_lt_ofReal_iff hrhs_pos]
    linarith
  obtain ⟨x₀, hx₀_pos⟩ : ∃ x₀ : α, 0 < μ {x₀} := by
    by_contra! hnot
    have h0 : (∑ x : α, μ {x}) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ nonpos_iff_eq_zero.mp (hnot x)
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ] at h0
    exact one_ne_zero h0
  have hνx₀_pos : 0 < ν {x₀} := by
    by_contra! hle
    exact hx₀_pos.ne' (hμν (measure_mono_null (Set.singleton_subset_iff.mpr rfl)
      (nonpos_iff_eq_zero.mp hle)))
  have hrn_pos : 0 < (μ.rnDeriv ν x₀).toReal := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hνx₀_pos.ne' (measure_ne_top ν _),
      ENNReal.toReal_div]
    exact div_pos (ENNReal.toReal_pos hx₀_pos.ne' (measure_ne_top μ _))
      (ENNReal.toReal_pos hνx₀_pos.ne' (measure_ne_top ν _))
  have hterm_lt :
      fDivIntegrand f (μ.rnDeriv ν x₀).toReal * ν {x₀} <
        (ENNReal.ofReal (f₀ + a) +
          ENNReal.ofReal (L - a) * ENNReal.ofReal ((μ.rnDeriv ν x₀).toReal)) * ν {x₀} :=
    ENNReal.mul_lt_mul_left hνx₀_pos.ne' (measure_ne_top ν _) (hpt_lt _ hrn_pos)
  have hsum_lt :
      (∑ x : α, fDivIntegrand f (μ.rnDeriv ν x).toReal * ν {x}) <
        ∑ x : α, (ENNReal.ofReal (f₀ + a) +
          ENNReal.ofReal (L - a) * ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) * ν {x} :=
    ennreal_sum_lt_sum Finset.univ
      (fun x _ ↦ mul_le_mul_of_nonneg_right (hpt_le _ ENNReal.toReal_nonneg) zero_le)
      (fun x _ ↦ ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) (measure_ne_top ν _))
      (Finset.mem_univ x₀) hterm_lt
  have hrn_meas : Measurable (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) :=
    ENNReal.measurable_ofReal.comp (μ.measurable_rnDeriv ν).ennreal_toReal
  have hrn_int : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal) ∂ν = 1 := by
    have hae : (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) =ᵐ[ν] μ.rnDeriv ν := by
      filter_upwards [μ.rnDeriv_ne_top ν] with x hx using ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hμν, measure_univ]
  rw [fDiv_of_ac f hμν, lintegral_fintype]
  refine hsum_lt.trans_eq ?_
  calc
    ∑ x : α, (ENNReal.ofReal (f₀ + a) +
        ENNReal.ofReal (L - a) * ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) * ν {x}
        = ∫⁻ x, ENNReal.ofReal (f₀ + a) +
            ENNReal.ofReal (L - a) * ENNReal.ofReal ((μ.rnDeriv ν x).toReal) ∂ν :=
          (lintegral_fintype _).symm
    _ = ENNReal.ofReal (f₀ + a) + ENNReal.ofReal (L - a) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hrn_meas, hrn_int, mul_one]
    _ = ENNReal.ofReal (f₀ + L) := by
          rw [← ENNReal.ofReal_add h0_nn (sub_nonneg.mpr ha_le)]
          congr 1; ring
    _ = fDivMax f := by
          rw [fDivMax_def, fDivMaxEReal_def, hf₀, hL, ← EReal.coe_add, EReal.real_coe_toENNReal]

end FiniteSum

end InformationTheory



