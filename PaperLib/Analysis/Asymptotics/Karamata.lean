module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Karamata's Representation, Integration, and Discrete Power-Sum Theorems

Building on `PaperLib.Analysis.Asymptotics.RegularVariation`, this module proves Karamata's
integral representation characterization of Borel measurable slowly varying functions together with
Karamata's direct ($\alpha > -1$), tail ($\alpha < -1$), and discrete power-sum ($\beta > -1$)
asymptotic integration theorems.

## Main declarations

- `Asymptotics.IsKaramataRepresentation`, `Asymptotics.HasKaramataRepresentation`,
  `Asymptotics.IsKaramataRepresentation.isSlowlyVarying`,
  `Asymptotics.HasKaramataRepresentation.isSlowlyVarying`,
  `Asymptotics.IsSlowlyVarying.hasKaramataRepresentation`,
  `Asymptotics.isSlowlyVarying_iff_hasKaramataRepresentation`: Karamata's representation theorem.
- `Asymptotics.IsSlowlyVarying.isEquivalent_integral_rpow_mul`,
  `Asymptotics.IsSlowlyVarying.exists_isEquivalent_integral_rpow_mul`,
  `Asymptotics.IsSlowlyVarying.eventually_integrableOn_Ioi_rpow_mul`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_setIntegral_Ioi_rpow_mul`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_sum_Icc_rpow_mul`: Karamata's direct ($\alpha > -1$),
  tail ($\alpha < -1$), and discrete power-sum ($\beta > -1$) theorems.

## References

* Azam Imomov, *On conditioned limit structure of the Markov branching process without finite
  second moment*, arXiv:2201.01941 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 3. Karamata's Representation Theorem -/

/-- Explicit Karamata integral representation data for $L : \mathbb{R} \to \mathbb{R}$ above
threshold $x_0 > 0$: $c(x) \to c_0 > 0$, $\varepsilon$ is Borel measurable, bounded in absolute
value on $[x_0, \infty)$, and tends to $0$ at $+\infty$, and
$L(x) = c(x) \exp(\int_{x_0}^x (\varepsilon(t) / t)\,dt)$ for all $x \ge x_0$. -/
def IsKaramataRepresentation (L c ε : ℝ → ℝ) (x₀ c₀ : ℝ) : Prop :=
  0 < x₀ ∧ 0 < c₀ ∧ Tendsto c atTop (𝓝 c₀) ∧ Measurable ε ∧
    BddAbove ((fun t ↦ |ε t|) '' Ici x₀) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ x ≥ x₀, L x = c x * Real.exp (∫ t in x₀..x, ε t / t)

/-- Characterization of `IsKaramataRepresentation L c ε x₀ c₀` by its explicit representation
conditions. -/
@[simp, grind =]
lemma isKaramataRepresentation_iff {L c ε : ℝ → ℝ} {x₀ c₀ : ℝ} :
    IsKaramataRepresentation L c ε x₀ c₀ ↔
      0 < x₀ ∧ 0 < c₀ ∧ Tendsto c atTop (𝓝 c₀) ∧ Measurable ε ∧
        BddAbove ((fun t ↦ |ε t|) '' Ici x₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ x ≥ x₀, L x = c x * Real.exp (∫ t in x₀..x, ε t / t) := Iff.rfl

/-- Definitional unfolding of `IsKaramataRepresentation L c ε x₀ c₀`. -/
lemma isKaramataRepresentation_def (L c ε : ℝ → ℝ) (x₀ c₀ : ℝ) :
    IsKaramataRepresentation L c ε x₀ c₀ =
      (0 < x₀ ∧ 0 < c₀ ∧ Tendsto c atTop (𝓝 c₀) ∧ Measurable ε ∧
        BddAbove ((fun t ↦ |ε t|) '' Ici x₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ x ≥ x₀, L x = c x * Real.exp (∫ t in x₀..x, ε t / t)) := rfl

/-- Existential predicate asserting that $L : \mathbb{R} \to \mathbb{R}$ admits a Karamata integral
representation on $[x_0, \infty)$ for some $x_0 > 0$ and $c_0 > 0$. -/
def HasKaramataRepresentation (L : ℝ → ℝ) : Prop :=
  ∃ c ε x₀ c₀, IsKaramataRepresentation L c ε x₀ c₀

/-- Characterization of `HasKaramataRepresentation L` by the existence of explicit Karamata
representation data. -/
@[simp, grind =]
lemma hasKaramataRepresentation_iff {L : ℝ → ℝ} :
    HasKaramataRepresentation L ↔ ∃ c ε x₀ c₀, IsKaramataRepresentation L c ε x₀ c₀ := Iff.rfl

/-- Definitional unfolding of `HasKaramataRepresentation L`. -/
lemma hasKaramataRepresentation_def (L : ℝ → ℝ) :
    HasKaramataRepresentation L = (∃ c ε x₀ c₀, IsKaramataRepresentation L c ε x₀ c₀) := rfl

private lemma intervalIntegrable_div_of_bddAbove {ε : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hmeas : Measurable ε) (hbdd : BddAbove ((fun t ↦ |ε t|) '' Ici x₀))
    {a b : ℝ} (ha : x₀ ≤ a) (hb : x₀ ≤ b) :
    IntervalIntegrable (fun t ↦ ε t / t) volume a b := by
  obtain ⟨M, hM⟩ := hbdd
  refine intervalIntegrable_iff.mpr (IntegrableOn.mono_set ?_ uIoc_subset_uIcc)
  refine (integrableOn_const (C := max M 0 / x₀) (hs := measure_Icc_lt_top.ne)).mono'
    (hmeas.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht_x₀ : x₀ ≤ t := (le_min ha hb).trans ht.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx₀.trans_le ht_x₀)]
  exact div_le_div₀ (le_max_right M 0)
    ((hM (mem_image_of_mem _ ht_x₀)).trans (le_max_left M 0)) hx₀ ht_x₀

/-- Sufficiency in Karamata's representation theorem: any function admitting an explicit Karamata
representation is slowly varying at $+\infty$. -/
theorem IsKaramataRepresentation.isSlowlyVarying {L c ε : ℝ → ℝ} {x₀ c₀ : ℝ}
    (hK : IsKaramataRepresentation L c ε x₀ c₀) : IsSlowlyVarying L := by
  rcases hK with ⟨hx₀, hc₀, hc_lim, hε_meas, hε_bdd, hε_lim, hrep⟩
  refine ⟨?_, fun k hk ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop x₀, hc_lim.eventually (lt_mem_nhds hc₀)] with x hx hcx
    rw [hrep x hx]; exact mul_pos hcx (Real.exp_pos _)
  · have hc_div : Tendsto (fun x ↦ c (k * x) / c x) atTop (𝓝 1) := by
      have h : Tendsto (fun x ↦ c (k * x) / c x) atTop (𝓝 (c₀ / c₀)) :=
        Tendsto.div (f := fun x ↦ c (k * x)) (g := c)
          (hc_lim.comp (tendsto_id.const_mul_atTop hk)) hc_lim hc₀.ne'
      rwa [div_self hc₀.ne'] at h
    have hint_lim : Tendsto (fun x ↦ ∫ t in x..(k * x), ε t / t) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      let m : ℝ := min 1 k
      have hm_pos : 0 < m := lt_min zero_lt_one hk
      let M : ℝ := |k - 1| + 1
      have hM_pos : 0 < M := by positivity
      let η : ℝ := δ * m / M
      have hη_pos : 0 < η := div_pos (mul_pos hδ hm_pos) hM_pos
      obtain ⟨u₀, hu₀⟩ := Metric.tendsto_atTop.mp hε_lim η hη_pos
      refine ⟨max x₀ (u₀ / m), fun x hx ↦ ?_⟩
      have hx0 : 0 < x := hx₀.trans_le ((le_max_left _ _).trans hx)
      have hxu₀ : u₀ ≤ m * x := by
        rw [mul_comm]; exact (div_le_iff₀ hm_pos).mp ((le_max_right _ _).trans hx)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x) (b := k * x) (C := η / (m * x)) (f := fun t ↦ ε t / t) fun t ht ↦ by
          have ht_ge : m * x ≤ t :=
            (le_min (by nlinarith [min_le_left 1 k]) (by nlinarith [min_le_right 1 k])).trans
              (uIoc_subset_uIcc ht).1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos ((mul_pos hm_pos hx0).trans_le ht_ge)]
          exact div_le_div₀ hη_pos.le
            (by simpa [dist_zero_right, Real.norm_eq_abs] using (hu₀ t (hxu₀.trans ht_ge)).le)
            (mul_pos hm_pos hx0) ht_ge
      rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul, abs_of_pos hx0] at hle
      have hprod : η / (m * x) * (|k - 1| * x) = δ / M * |k - 1| := by
        dsimp only [η]; field_simp [hm_pos.ne', hx0.ne']
      have hlt : δ / M * |k - 1| < δ := by
        calc δ / M * |k - 1| < δ / M * M :=
              mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) (div_pos hδ hM_pos)
          _ = δ := div_mul_cancel₀ δ hM_pos.ne'
      rw [Real.dist_eq, sub_zero]; linarith
    have hexp_lim : Tendsto (fun x ↦ Real.exp (∫ t in x..(k * x), ε t / t)) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hint_lim
      rwa [Real.exp_zero] at h
    have hprod := hc_div.mul hexp_lim
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max x₀ (x₀ / k))] with x hx
    have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hkx_x₀ : x₀ ≤ k * x := by
      rw [mul_comm]; exact (div_le_iff₀ hk).mp ((le_max_right _ _).trans hx)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_div_of_bddAbove hx₀ hε_meas hε_bdd le_rfl hx_x₀)
      (intervalIntegrable_div_of_bddAbove hx₀ hε_meas hε_bdd hx_x₀ hkx_x₀)
    change c (k * x) / c x * Real.exp (∫ t in x..(k * x), ε t / t) = L (k * x) / L x
    rw [hrep (k * x) hkx_x₀, hrep x hx_x₀, ← hadj, Real.exp_add]
    field_simp [(Real.exp_pos (∫ t in x₀..x, ε t / t)).ne']

/-- Every function admitting a Karamata representation is slowly varying at $+\infty$. -/
theorem HasKaramataRepresentation.isSlowlyVarying {L : ℝ → ℝ}
    (hK : HasKaramataRepresentation L) : IsSlowlyVarying L := by
  rcases hK with ⟨_, _, _, _, hK⟩; exact hK.isSlowlyVarying

/-- Necessity in Karamata's representation theorem: every Borel measurable slowly varying function
admits a Karamata representation via logarithmic unit-interval averaging $g(u) = \log L(e^u)$. -/
theorem IsSlowlyVarying.hasKaramataRepresentation {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : HasKaramataRepresentation L := by
  let g : ℝ → ℝ := fun u ↦ Real.log (L (Real.exp u))
  have hg_meas : Measurable g := Real.measurable_log.comp (hmeas.comp Real.measurable_exp)
  have h_unif := hL.tendstoUniformlyOn_log_exp_sub hmeas 1
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_unif 1 zero_lt_one)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL.1
  let x₀ : ℝ := max 1 (max T₀ (Real.exp U₁))
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le (le_max_left _ _)
  let u₀ : ℝ := Real.log x₀
  have hu₀_U₁ : U₁ ≤ u₀ := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁) ((le_max_right _ _).trans (le_max_right _ _))
  have h_unit : ∀ u ≥ u₀, ∀ s ∈ Icc (0 : ℝ) 1, |g (u + s) - g u| ≤ 1 := fun u hu s hs ↦ by
    have hd := hU₁ u (hu₀_U₁.trans hu) s ⟨by linarith [hs.1], hs.2⟩
    rw [Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
  have hg_int_on : ∀ b ≥ u₀, IntegrableOn g (Icc u₀ b) volume := fun b _ ↦ by
    refine (integrableOn_const (C := |g u₀| + (⌊b - u₀⌋₊ + 1 : ℕ))
      (hs := measure_Icc_lt_top.ne)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs]
    have habs := abs_sub_le_nat_add_of_unit_bound
      (fun w hw ↦ h_unit w hw 1 ⟨zero_le_one, le_rfl⟩) h_unit le_rfl hu.1
    have hk_le : (⌊u - u₀⌋₊ : ℝ) + 1 ≤ (⌊b - u₀⌋₊ + 1 : ℕ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.floor_mono (by linarith [hu.2])) 1
    linarith [abs_sub_abs_le_abs_sub (g u) (g u₀)]
  let δ : ℝ → ℝ := fun u ↦ g u - ∫ v in u..(u + 1), g v
  let ε : ℝ → ℝ := fun t ↦ g (Real.log t + 1) - g (Real.log t)
  let c₀ : ℝ := Real.exp (∫ v in u₀..(u₀ + 1), g v)
  let c : ℝ → ℝ := fun x ↦ c₀ * Real.exp (δ (Real.log x))
  have hε_meas : Measurable ε :=
    (hg_meas.comp (Real.measurable_log.add measurable_const)).sub (hg_meas.comp Real.measurable_log)
  have hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici x₀) :=
    ⟨1, by
      rintro _ ⟨t, ht, rfl⟩
      exact h_unit _ (Real.log_le_log hx₀_pos ht) 1 ⟨zero_le_one, le_rfl⟩⟩
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    refine (Tendsto.comp (f := Real.log) (g := fun u ↦ g (u + 1) - g u) ?_ Real.tendsto_log_atTop)
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨U, hU⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_unif η hη)
    exact ⟨U, fun u hu ↦ by simpa [dist_comm] using hU u hu 1 ⟨by norm_num, le_rfl⟩⟩
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨U, hU⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp h_unif (η / 2) (half_pos hη))
    refine ⟨max u₀ U, fun u hu ↦ ?_⟩
    have hu_u₀ : u₀ ≤ u := (le_max_left _ _).trans hu
    have hint_g : IntervalIntegrable g volume u (u + 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        ((hg_int_on (u + 1) (by linarith)).mono_set (Icc_subset_Icc hu_u₀ le_rfl))
    have h_diff : δ u = ∫ v in u..(u + 1), (g u - g v) := by
      dsimp only [δ]
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_g,
        intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    rw [Real.dist_eq, sub_zero, h_diff, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + 1)
      (C := η / 2) (f := fun v ↦ g u - g v) fun v hv ↦ by
        rw [uIoc_of_le (by linarith)] at hv
        have hd := hU u ((le_max_right _ _).trans hu) (v - u)
          ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [add_sub_cancel, Real.dist_eq, zero_sub, abs_neg, abs_sub_comm] at hd
        rw [Real.norm_eq_abs]; exact hd.le
    rw [show |u + 1 - u| = 1 by ring_nf; exact abs_one, mul_one] at hle; linarith
  have hc_lim : Tendsto c atTop (𝓝 c₀) := by
    have h := (Real.continuous_exp.tendsto 0).comp (hδ_lim.comp Real.tendsto_log_atTop)
    rw [Real.exp_zero] at h
    have hm : Tendsto (fun x ↦ c₀ * Real.exp (δ (Real.log x))) atTop (𝓝 (c₀ * 1)) :=
      tendsto_const_nhds.mul h
    rwa [mul_one] at hm
  refine ⟨c, ε, x₀, c₀, hx₀_pos, Real.exp_pos _, hc_lim, hε_meas, hε_bdd, hε_lim, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx₀_pos.trans_le hx
  have hu_ge : u₀ ≤ Real.log x := Real.log_le_log hx₀_pos hx
  have h_cov : ∫ t in x₀..x, ε t / t = ∫ s in u₀..Real.log x, (g (s + 1) - g s) := by
    have hcont : ContinuousOn Real.log (uIcc x₀ x) := by
      rw [uIcc_of_le hx]; exact Real.continuousOn_log.mono fun t ht ↦ (hx₀_pos.trans_le ht.1).ne'
    have hderiv : ∀ t ∈ Ioo (min x₀ x) (max x₀ x), HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
      rw [min_eq_left hx] at ht; exact Real.hasDerivAt_log (hx₀_pos.trans ht.1).ne'
    have hnonneg : ∀ t ∈ Ioo (min x₀ x) (max x₀ x), 0 ≤ t⁻¹ := fun t ht ↦ by
      rw [min_eq_left hx] at ht; exact inv_nonneg.mpr (hx₀_pos.trans ht.1).le
    simpa only [ε, div_eq_mul_inv, Function.comp_apply, u₀] using
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hcont hderiv hnonneg
        (g := fun s ↦ g (s + 1) - g s)
  have h_all : IntegrableOn g (Icc u₀ (Real.log x + 1)) volume := hg_int_on _ (by linarith)
  have hint_g : ∀ a b, u₀ ≤ a → a ≤ b → b ≤ Real.log x + 1 → IntervalIntegrable g volume a b :=
    fun a b ha hab hb ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (h_all.mono_set (Icc_subset_Icc ha hb))
  have h1 : IntervalIntegrable (fun s ↦ g (s + 1)) volume u₀ (Real.log x) := by
    simpa only [add_sub_cancel_right] using
      (hint_g (u₀ + 1) (Real.log x + 1) (by linarith) (by linarith) le_rfl).comp_add_right 1
  have h_avg : ∫ s in u₀..Real.log x, (g (s + 1) - g s) =
      (∫ v in Real.log x..(Real.log x + 1), g v) - (∫ v in u₀..(u₀ + 1), g v) := by
    rw [intervalIntegral.integral_sub h1 (hint_g u₀ _ le_rfl hu_ge (by linarith)),
      intervalIntegral.integral_comp_add_right]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint_g u₀ (Real.log x) le_rfl hu_ge (by linarith))
      (hint_g (Real.log x) (Real.log x + 1) hu_ge (by linarith) le_rfl),
      intervalIntegral.integral_add_adjacent_intervals
      (hint_g u₀ (u₀ + 1) le_rfl (by linarith) (by linarith))
      (hint_g (u₀ + 1) (Real.log x + 1) (by linarith) (by linarith) le_rfl)]
  have hLx_pos : 0 < L x := hT₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  dsimp only [c, c₀, δ]
  rw [h_cov, h_avg, ← Real.exp_add, ← Real.exp_add,
    show (∫ v in u₀..(u₀ + 1), g v) +
      (g (Real.log x) - ∫ v in Real.log x..(Real.log x + 1), g v) +
      ((∫ v in Real.log x..(Real.log x + 1), g v) - ∫ v in u₀..(u₀ + 1), g v) = g (Real.log x)
      by ring]
  dsimp only [g]; rw [Real.exp_log hx_pos, Real.exp_log hLx_pos]

/-- Karamata's Representation Theorem: a Borel measurable function $L : \mathbb{R} \to \mathbb{R}$
is slowly varying at $+\infty$ if and only if it admits a Karamata integral representation. -/
theorem isSlowlyVarying_iff_hasKaramataRepresentation {L : ℝ → ℝ} (hmeas : Measurable L) :
    IsSlowlyVarying L ↔ HasKaramataRepresentation L :=
  ⟨fun hL ↦ hL.hasKaramataRepresentation hmeas, HasKaramataRepresentation.isSlowlyVarying⟩

/-- Non-vacuity witness for `IsKaramataRepresentation`. -/
theorem exists_isKaramataRepresentation :
    ∃ (L c ε : ℝ → ℝ) (x₀ c₀ : ℝ), IsKaramataRepresentation L c ε x₀ c₀ := by
  obtain ⟨c, ε, x₀, c₀, hK⟩ := isSlowlyVarying_log.hasKaramataRepresentation Real.measurable_log
  exact ⟨Real.log, c, ε, x₀, c₀, hK⟩

/-- Non-tautology witness for `IsKaramataRepresentation`. -/
theorem exists_not_isKaramataRepresentation :
    ∃ (L c ε : ℝ → ℝ) (x₀ c₀ : ℝ), ¬ IsKaramataRepresentation L c ε x₀ c₀ :=
  ⟨Real.exp, fun _ ↦ 1, fun _ ↦ 0, 1, 1, fun h ↦ not_isSlowlyVarying_exp h.isSlowlyVarying⟩

/-- Non-vacuity witness for `HasKaramataRepresentation`. -/
theorem exists_hasKaramataRepresentation : ∃ L : ℝ → ℝ, HasKaramataRepresentation L :=
  ⟨Real.log, isSlowlyVarying_log.hasKaramataRepresentation Real.measurable_log⟩

/-- Non-tautology witness for `HasKaramataRepresentation`. -/
theorem exists_not_hasKaramataRepresentation : ∃ L : ℝ → ℝ, ¬ HasKaramataRepresentation L :=
  ⟨Real.exp, fun h ↦ not_isSlowlyVarying_exp h.isSlowlyVarying⟩

/-! ### 4. Karamata's Integration and Discrete Power-Sum Theorems -/

private lemma isEquivalent_of_tendsto_div_inv {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : Tendsto (fun x ↦ f x / g x) l (𝓝 (1 / c))) :
    f ~[l] (fun x ↦ g x / c) := by
  refine isEquivalent_of_tendsto_one ?_
  have h_one := h.mul_const c
  rw [one_div_mul_cancel hc] at h_one
  exact h_one.congr fun x ↦ by
    change f x / g x * c = f x / (g x / c)
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Direct Karamata Integration Theorem ($\alpha > -1$): if $L$ is Borel measurable and slowly
varying at $+\infty$, $x_0 > 0$, and $t \mapsto t^\alpha L(t)$ is locally integrable on
$[x_0, \infty)$, then
$\int_{x_0}^x t^\alpha L(t)\,dt \sim \frac{x^{\alpha + 1} L(x)}{\alpha + 1}$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.isEquivalent_integral_rpow_mul {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {α x₀ : ℝ} (hα : -1 < α) (hx₀ : 0 < x₀)
    (hloc : LocallyIntegrableOn (fun t ↦ t ^ α * L t) (Ici x₀) volume) :
    (fun x ↦ ∫ t in x₀..x, t ^ α * L t) ~[atTop] (fun x ↦ x ^ (α + 1) * L x / (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  let δ : ℝ := (α + 1) / 2
  have hδ : 0 < δ := half_pos hα1
  obtain ⟨T, _, hpos_T, hpot_T⟩ := hL.exists_potter_bound hmeas one_lt_two hδ
  let X₀ : ℝ := max x₀ T
  have hX₀_pos : 0 < X₀ := hx₀.trans_le (le_max_left _ _)
  have h_tail : Tendsto (fun x ↦ (∫ t in X₀..x, t ^ α * L t) / (x ^ (α + 1) * L x))
      atTop (𝓝 (1 / (α + 1))) := by
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let F : ℝ → ℝ → ℝ := fun x u ↦
      (Ioc (X₀ / x) 1).indicator (fun u ↦ u ^ α * (L (x * u) / L x)) u
    let bound : ℝ → ℝ := fun u ↦ 2 * u ^ (α - δ)
    have h_bound_int : Integrable bound μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by dsimp only [δ]; linarith))).const_mul 2
    have hF_meas : ∀ᶠ x in atTop, AEStronglyMeasurable (F x) μ :=
      (eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
        (((measurable_id.pow_const α).mul ((hmeas.comp (measurable_const.mul
          measurable_id)).div_const (L x))).aestronglyMeasurable).indicator measurableSet_Ioc
    have hF_le : ∀ᶠ x in atTop, ∀ᵐ u ∂μ, ‖F x u‖ ≤ bound u := by
      filter_upwards [eventually_ge_atTop X₀] with x hx
      have hx_T : T ≤ x := (le_max_right _ _).trans hx
      have hx_pos : 0 < x := hX₀_pos.trans_le hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      dsimp only [F, bound]
      by_cases h_mem : u ∈ Ioc (X₀ / x) 1
      · rw [indicator_of_mem h_mem]
        have hxu_T : T ≤ x * u := by
          have := (div_lt_iff₀ hx_pos).mp h_mem.1; linarith [le_max_right x₀ T]
        have hstep := hpot_T x hx_T (x * u) hxu_T
        rw [mul_div_cancel_left₀ u hx_pos.ne', max_rpow_eq_of_le_one hu.1 h_mem.2 hδ] at hstep
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le α)
          (div_pos (hpos_T _ hxu_T) (hpos_T x hx_T)).le)]
        calc u ^ α * (L (x * u) / L x) ≤ u ^ α * (2 * u ^ (-δ)) :=
              mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hu.1.le α)
          _ = 2 * u ^ (α - δ) := by
              rw [show u ^ α * (2 * u ^ (-δ)) = 2 * (u ^ α * u ^ (-δ)) by ring,
                ← Real.rpow_add hu.1, sub_eq_add_neg]
      · rw [indicator_of_notMem h_mem, norm_zero]
        exact mul_nonneg two_pos.le (Real.rpow_nonneg hu.1.le _)
    have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun x ↦ F x u) atTop (𝓝 (u ^ α)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h_prod : Tendsto (fun x ↦ u ^ α * (L (x * u) / L x)) atTop (𝓝 (u ^ α)) := by
        simpa only [mul_one] using tendsto_const_nhds.mul (hL.tendsto_div_mul_right hu.1)
      refine h_prod.congr' ?_
      filter_upwards [(tendsto_const_nhds.div_atTop tendsto_id).eventually
        (gt_mem_nhds hu.1)] with x hx_lt
      exact (indicator_of_mem (s := Ioc (X₀ / x) 1)
        (f := fun u ↦ u ^ α * (L (x * u) / L x)) (Set.mem_Ioc.mpr ⟨hx_lt, hu.2⟩)).symm
    have h_dct :=
      tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int hF_lim
    have h_int_eval : ∫ u, u ^ α ∂μ = 1 / (α + 1) := by
      change ∫ u in Ioc (0 : ℝ) 1, u ^ α = 1 / (α + 1)
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hα),
        Real.one_rpow, Real.zero_rpow hα1.ne', sub_zero]
    rw [h_int_eval] at h_dct
    refine h_dct.congr' ?_
    filter_upwards [eventually_ge_atTop X₀] with x hx
    have hx_pos : 0 < x := hX₀_pos.trans_le hx
    have hLx_ne : L x ≠ 0 := (hpos_T x ((le_max_right _ _).trans hx)).ne'
    change ∫ u in Ioc (0 : ℝ) 1, F x u = (∫ t in X₀..x, t ^ α * L t) / (x ^ (α + 1) * L x)
    symm
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (f := fun t ↦ t ^ α * L t) (a := X₀ / x) (b := 1) x
    rw [mul_div_cancel₀ X₀ hx_pos.ne', mul_one] at hcomp
    rw [← hcomp, smul_eq_mul, intervalIntegral.integral_of_le ((div_le_one hx_pos).mpr hx)]
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left (div_pos hX₀_pos hx_pos).le)]
    have h_eq : ∫ u in Ioc (X₀ / x) 1, (x * u) ^ α * L (x * u) =
        ∫ u in Ioc (X₀ / x) 1, (x ^ α * L x) * (u ^ α * (L (x * u) / L x)) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [Real.mul_rpow hx_pos.le ((div_pos hX₀_pos hx_pos).trans hu.1).le]; field_simp [hLx_ne]
    rw [h_eq, MeasureTheory.integral_const_mul, ← mul_assoc,
      show x * (x ^ α * L x) = x ^ (α + 1) * L x by rw [Real.rpow_add_one hx_pos.ne']; ring]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (Real.rpow_pos_of_pos hx_pos _).ne' hLx_ne)
  have h_sum := (tendsto_const_nhds (x := ∫ t in x₀..X₀, t ^ α * L t) |>.div_atTop
    (hL.tendsto_rpow_mul_atTop hmeas hα1)).add h_tail
  rw [zero_add] at h_sum
  refine isEquivalent_of_tendsto_div_inv hα1.ne' (h_sum.congr' ?_)
  filter_upwards [eventually_ge_atTop X₀] with x hx
  have hint_head : IntervalIntegrable (fun t ↦ t ^ α * L t) volume x₀ X₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left x₀ T)).mpr
      ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  have hint_tail : IntervalIntegrable (fun t ↦ t ^ α * L t) volume X₀ x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      ((hloc.mono_set (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (le_max_left x₀ T)))).integrableOn_isCompact isCompact_Icc)
  rw [← add_div, intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail]

/-- Unconditional threshold form of Karamata's Direct Integration Theorem ($\alpha > -1$). -/
theorem IsSlowlyVarying.exists_isEquivalent_integral_rpow_mul {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {α : ℝ} (hα : -1 < α) :
    ∃ T > 0, LocallyIntegrableOn (fun t ↦ t ^ α * L t) (Ici T) volume ∧
      ((fun x ↦ ∫ t in T..x, t ^ α * L t) ~[atTop] (fun x ↦ x ^ (α + 1) * L x / (α + 1))) := by
  obtain ⟨T, hT_pos, hpos_T, hpot_T⟩ := hL.exists_potter_bound hmeas one_lt_two zero_lt_one
  have hloc : LocallyIntegrableOn (fun t ↦ t ^ α * L t) (Ici T) volume := fun y hy ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ 2 * L T * (t / T) * t ^ α) (Icc T (y + 1)) :=
      ((continuousOn_const.mul (continuousOn_id.div_const T)).mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hT_pos.trans_le ht.1).ne'))
    refine ⟨Icc T (y + 1), mem_nhdsWithin.mpr ⟨Iio (y + 1), isOpen_Iio,
      mem_Iio.mpr (by linarith), fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩,
      hcont.integrableOn_Icc.mono' ((measurable_id.pow_const α).mul hmeas).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht_pos : 0 < t := hT_pos.trans_le ht.1
    have hstep := hpot_T T le_rfl t ht.1
    rw [max_rpow_eq_of_one_le ((one_le_div hT_pos).mpr ht.1) zero_lt_one, Real.rpow_one] at hstep
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos α) (hpos_T t ht.1))]
    calc t ^ α * L t ≤ t ^ α * (2 * L T * (t / T)) := mul_le_mul_of_nonneg_left
          (by linarith [(div_le_iff₀ (hpos_T T le_rfl)).mp hstep]) (Real.rpow_nonneg ht_pos.le α)
      _ = 2 * L T * (t / T) * t ^ α := by ring
  exact ⟨T, hT_pos, hloc, hL.isEquivalent_integral_rpow_mul hmeas hα hT_pos hloc⟩

/-- Eventual tail integrability for Karamata's Tail Integration Theorem ($\alpha < -1$). -/
theorem IsSlowlyVarying.eventually_integrableOn_Ioi_rpow_mul {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {α : ℝ} (hα : α < -1) :
    ∀ᶠ x in atTop, IntegrableOn (fun t ↦ t ^ α * L t) (Ioi x) volume := by
  let δ : ℝ := (-α - 1) / 2
  have hδ : 0 < δ := half_pos (by linarith)
  obtain ⟨T, hT_pos, hpos_T, hpot_T⟩ := hL.exists_potter_bound hmeas one_lt_two hδ
  filter_upwards [eventually_ge_atTop T] with x hx
  have h_dom : IntegrableOn (fun t : ℝ ↦ (2 * L T * T ^ (-δ)) * t ^ (α + δ)) (Ioi x) volume :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp only [δ]; linarith) (hT_pos.trans_le hx)).const_mul _
  refine h_dom.mono' ((measurable_id.pow_const α).mul hmeas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_T : T ≤ t := hx.trans ht.le
  have ht_pos : 0 < t := (hT_pos.trans_le hx).trans ht
  have hstep := hpot_T T le_rfl t ht_T
  rw [max_rpow_eq_of_one_le ((one_le_div hT_pos).mpr ht_T) hδ,
    Real.div_rpow ht_pos.le hT_pos.le] at hstep
  have hLt_le : L t ≤ 2 * L T * T ^ (-δ) * t ^ δ := by
    rw [Real.rpow_neg hT_pos.le]
    linarith [(div_le_iff₀ (hpos_T T le_rfl)).mp hstep,
      show 2 * (t ^ δ / T ^ δ) * L T = 2 * L T * (T ^ δ)⁻¹ * t ^ δ by ring]
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos α) (hpos_T t ht_T))]
  calc t ^ α * L t ≤ t ^ α * (2 * L T * T ^ (-δ) * t ^ δ) :=
        mul_le_mul_of_nonneg_left hLt_le (Real.rpow_nonneg ht_pos.le α)
    _ = (2 * L T * T ^ (-δ)) * t ^ (α + δ) := by
        rw [show t ^ α * (2 * L T * T ^ (-δ) * t ^ δ) = (2 * L T * T ^ (-δ)) * (t ^ α * t ^ δ)
          by ring, ← Real.rpow_add ht_pos]

/-- Tail Karamata Integration Theorem ($\alpha < -1$): if $L$ is Borel measurable and slowly
varying at $+\infty$ and $\alpha < -1$, then
$\int_x^\infty t^\alpha L(t)\,dt \sim \frac{x^{\alpha + 1} L(x)}{-\alpha - 1}$ as
$x \to +\infty$. -/
theorem IsSlowlyVarying.isEquivalent_setIntegral_Ioi_rpow_mul {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {α : ℝ} (hα : α < -1) :
    (fun x ↦ ∫ t in Ioi x, t ^ α * L t) ~[atTop] (fun x ↦ x ^ (α + 1) * L x / (-α - 1)) := by
  have hα1 : 0 < -α - 1 := by linarith
  let δ : ℝ := (-α - 1) / 2
  have hδ : 0 < δ := half_pos hα1
  obtain ⟨T, hT_pos, hpos_T, hpot_T⟩ := hL.exists_potter_bound hmeas one_lt_two hδ
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x u ↦ u ^ α * (L (x * u) / L x)
  let bound : ℝ → ℝ := fun u ↦ 2 * u ^ (α + δ)
  have h_bound_int : Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp only [δ]; linarith) zero_lt_one).const_mul 2
  have hF_meas : ∀ᶠ x in atTop, AEStronglyMeasurable (F x) μ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ((measurable_id.pow_const α).mul
      ((hmeas.comp (measurable_const.mul measurable_id)).div_const (L x))).aestronglyMeasurable
  have hF_le : ∀ᶠ x in atTop, ∀ᵐ u ∂μ, ‖F x u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop T] with x hx
    have hx_pos : 0 < x := hT_pos.trans_le hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hxu_T : T ≤ x * u := hx.trans (by nlinarith [(mem_Ioi.mp hu).le])
    have hstep := hpot_T x hx (x * u) hxu_T
    rw [mul_div_cancel_left₀ u hx_pos.ne', max_rpow_eq_of_one_le (mem_Ioi.mp hu).le hδ] at hstep
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu_pos α)
      (div_pos (hpos_T _ hxu_T) (hpos_T x hx)))]
    calc u ^ α * (L (x * u) / L x) ≤ u ^ α * (2 * u ^ δ) :=
          mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hu_pos.le α)
      _ = 2 * u ^ (α + δ) := by
          rw [show u ^ α * (2 * u ^ δ) = 2 * (u ^ α * u ^ δ) by ring, ← Real.rpow_add hu_pos]
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun x ↦ F x u) atTop (𝓝 (u ^ α)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [F, mul_one] using
      tendsto_const_nhds.mul (hL.tendsto_div_mul_right (zero_lt_one.trans hu))
  have h_dct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int hF_lim
  have h_int_eval : ∫ u, u ^ α ∂μ = 1 / (-α - 1) := by
    change ∫ u in Ioi (1 : ℝ), u ^ α = 1 / (-α - 1)
    rw [integral_Ioi_rpow_of_lt hα zero_lt_one, Real.one_rpow,
      show -α - 1 = -(α + 1) by ring, div_neg, neg_div]
  rw [h_int_eval] at h_dct
  refine isEquivalent_of_tendsto_div_inv hα1.ne' (h_dct.congr' ?_)
  filter_upwards [eventually_ge_atTop T] with x hx
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hLx_ne : L x ≠ 0 := (hpos_T x hx).ne'
  change ∫ u in Ioi (1 : ℝ), F x u = (∫ t in Ioi x, t ^ α * L t) / (x ^ (α + 1) * L x)
  symm
  have hcomp := integral_comp_mul_left_Ioi' (g := fun t ↦ t ^ α * L t) 1 hx_pos
  rw [mul_one, smul_eq_mul] at hcomp; rw [← hcomp]
  have h_eq : ∫ u in Ioi (1 : ℝ), (x * u) ^ α * L (x * u) =
      ∫ u in Ioi (1 : ℝ), (x ^ α * L x) * (u ^ α * (L (x * u) / L x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [Real.mul_rpow hx_pos.le (zero_lt_one.trans hu).le]; field_simp [hLx_ne]
  rw [h_eq, MeasureTheory.integral_const_mul, ← mul_assoc,
    show x * (x ^ α * L x) = x ^ (α + 1) * L x by rw [Real.rpow_add_one hx_pos.ne']; ring]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (Real.rpow_pos_of_pos hx_pos _).ne' hLx_ne)

private lemma exists_unit_cell_rpow_mul_err {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) (β : ℝ) {T η : ℝ} (hη : 0 < η) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ T ≤ K₀ ∧
      ∀ k ≥ K₀, ∀ t ∈ Icc (k : ℝ) (k + 1 : ℕ),
        |(k : ℝ) ^ β * L k - t ^ β * L t| ≤ η * (t ^ β * L t) := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ (-β) * p.2⁻¹) (1, 1) :=
    (ContinuousAt.rpow_const (x := ((1 : ℝ), (1 : ℝ))) (p := -β)
      continuousAt_fst (Or.inl one_ne_zero)).mul (continuousAt_snd.inv₀ one_ne_zero)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
  rw [show (1 : ℝ) ^ (-β) * (1 : ℝ)⁻¹ = 1 by simp] at hδ
  obtain ⟨X_u, hX_u⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div_mul_right hmeas zero_lt_one (b := 2)) (δ / 2) (half_pos hδ_pos))
  obtain ⟨X_p, hX_p⟩ := eventually_atTop.mp hL.1
  let R₀ : ℝ := max 2 (max T (max X_u (max X_p (3 / δ))))
  let K₀ : ℕ := ⌈R₀⌉₊ + 1
  have hR₀_le : R₀ < K₀ := (Nat.le_ceil R₀).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  have hK₀_2 : 2 ≤ K₀ := by
    have : (2 : ℝ) < K₀ := (le_max_left _ _).trans_lt hR₀_le; exact_mod_cast this.le
  have hK₀_T : T ≤ K₀ := ((le_max_left _ _).trans (le_max_right 2 _)).trans hR₀_le.le
  have hK₀_Xu : X_u ≤ K₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 2 _))).trans hR₀_le.le
  have hK₀_Xp : X_p ≤ K₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right 2 _)))).trans hR₀_le.le
  have hK₀_δ : 3 / δ < K₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right 2 _)))).trans_lt hR₀_le
  refine ⟨K₀, hK₀_2, hK₀_T, fun k hk t ht ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ht_pos : 0 < t := hk_pos.trans_le ht.1
  have hLt_pos : 0 < L t := hX_p t ((hK₀_Xp.trans (by exact_mod_cast hk)).trans ht.1)
  have hc_mem : t / k ∈ Icc (1 : ℝ) 2 :=
    ⟨(one_le_div hk_pos).mpr ht.1,
     (div_le_iff₀ hk_pos).mpr (ht.2.trans (by exact_mod_cast (by omega : k + 1 ≤ 2 * k)))⟩
  have h_u := hX_u k (hK₀_Xu.trans (by exact_mod_cast hk)) (t / k) hc_mem
  rw [mul_div_cancel₀ t hk_pos.ne'] at h_u
  have hd_pair : dist (t / k, L t / L k) (1, 1) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by rw [dist_comm]; exact h_u.trans (half_lt_self hδ_pos)⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_mem.1)]
    have ht_sub : t - k ≤ 1 := by
      have ht2 : t ≤ (k : ℝ) + 1 := by exact_mod_cast ht.2
      linarith
    have h_le : t / k - 1 ≤ 1 / (k : ℝ) := by
      rw [div_sub_one hk_pos.ne']; exact div_le_div_of_nonneg_right ht_sub hk_pos.le
    have hk_δ : 3 / δ < k := hK₀_δ.trans_le (by exact_mod_cast hk)
    have h_inv_lt : 1 / (k : ℝ) < δ / 3 := by
      rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [(div_lt_iff₀ hδ_pos).mp hk_δ]
    linarith
  have h_close := hδ hd_pair
  dsimp only at h_close; rw [Real.dist_eq] at h_close
  have h_ident : (t / k) ^ (-β) * (L t / L k)⁻¹ - 1 =
      ((k : ℝ) ^ β * L k - t ^ β * L t) / (t ^ β * L t) := by
    rw [Real.rpow_neg (div_pos ht_pos hk_pos).le, ← Real.inv_rpow (div_pos ht_pos hk_pos).le,
      inv_div, inv_div, Real.div_rpow hk_pos.le ht_pos.le]
    field_simp [(Real.rpow_pos_of_pos ht_pos β).ne', hLt_pos.ne']
  rw [h_ident, abs_div, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos β) hLt_pos)] at h_close
  exact ((div_lt_iff₀ (mul_pos (Real.rpow_pos_of_pos ht_pos β) hLt_pos)).mp h_close).le

/-- Discrete Karamata Power-Sum Theorem ($\beta > -1$): for Borel measurable slowly varying $L$ and
$\beta > -1$, $\sum_{k=1}^n k^\beta L(k) \sim \frac{n^{\beta + 1} L(n)}{\beta + 1}$ as
$n \to \infty$. -/
theorem IsSlowlyVarying.isEquivalent_sum_Icc_rpow_mul {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {β : ℝ} (hβ : -1 < β) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β * L k) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β + 1) * L n / (β + 1)) := by
  have hβ1 : 0 < β + 1 := by linarith
  obtain ⟨T, _, hloc, h_int⟩ := hL.exists_isEquivalent_integral_rpow_mul hmeas hβ
  have h_sv_succ : Tendsto (fun n : ℕ ↦ L (n + 1 : ℕ) / L n) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hL.tendstoUniformlyOn_div_mul_right hmeas zero_lt_one (b := 2)) ε hε)
    refine ⟨max 1 ⌈X⌉₊, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_left 1 ⌈X⌉₊).trans hn
    have hc : ((n + 1 : ℕ) : ℝ) / n ∈ Icc (1 : ℝ) 2 :=
      ⟨(one_le_div hn_pos).mpr (by exact_mod_cast n.le_succ), (div_le_iff₀ hn_pos).mpr
        (by exact_mod_cast (by have := (le_max_left 1 ⌈X⌉₊).trans hn; omega : n + 1 ≤ 2 * n))⟩
    have hstep := hX n
      ((Nat.le_ceil X).trans (by exact_mod_cast (le_max_right 1 ⌈X⌉₊).trans hn)) _ hc
    rwa [mul_div_cancel₀ _ hn_pos.ne', dist_comm] at hstep
  have h_shift1 : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (β + 1) * L (n + 1 : ℕ) / (β + 1)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β + 1) * L n / (β + 1)) := by
    refine isEquivalent_of_tendsto_one ?_
    have h1n : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1n
    have h_rat := (h1n.rpow_const (p := β + 1) (Or.inl one_ne_zero)).mul h_sv_succ
    rw [Real.one_rpow, mul_one] at h_rat
    refine h_rat.congr' ?_
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually hL.1]
      with n hn hLn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ((n + 1 : ℕ) : ℝ) / n = 1 + (n : ℝ)⁻¹ := by push_cast; field_simp [hn_pos.ne']
    change (1 + (n : ℝ)⁻¹) ^ (β + 1) * (L (n + 1 : ℕ) / L n) =
      (((n + 1 : ℕ) : ℝ) ^ (β + 1) * L (n + 1 : ℕ) / (β + 1)) /
        ((n : ℝ) ^ (β + 1) * L n / (β + 1))
    rw [← h1, Real.div_rpow (by positivity) hn_pos.le]
    field_simp [hβ1.ne', (Real.rpow_pos_of_pos hn_pos (β + 1)).ne', hLn.ne']
  have h_In1 : (fun n : ℕ ↦ ∫ t in T..(n + 1 : ℕ), t ^ β * L t) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (β + 1) * L n / (β + 1)) :=
    (h_int.comp_tendsto (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).trans h_shift1
  have h_In1_top : Tendsto (fun n : ℕ ↦ ∫ t in T..(n + 1 : ℕ), t ^ β * L t) atTop atTop := by
    have h_rhs_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β + 1) * L n / (β + 1)) atTop atTop :=
      ((hL.tendsto_rpow_mul_atTop hmeas hβ1).comp tendsto_natCast_atTop_atTop).atTop_div_const hβ1
    have h_ne := h_rhs_top.eventually_ne_atTop 0
    refine tendsto_atTop_mono' atTop ?_ (h_rhs_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2⁻¹))
    filter_upwards [h_rhs_top.eventually_gt_atTop 0,
      ((isEquivalent_iff_tendsto_one h_ne).mp h_In1).eventually
        (lt_mem_nhds (by norm_num : (2⁻¹ : ℝ) < 1))] with n h_pos h_gt
    exact (le_div_iff₀ h_pos).mp h_gt.le
  suffices h_eq_int : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β * L k) ~[atTop]
      (fun n : ℕ ↦ ∫ t in T..(n + 1 : ℕ), t ^ β * L t) from h_eq_int.trans h_In1
  rw [IsEquivalent, isLittleO_iff]; intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨K₀, hK₀_2, hK₀_T, h_pt⟩ := exists_unit_cell_rpow_mul_err hL hmeas β (T := T) hη
  let I₀ : ℝ := ∫ t in T..(K₀ : ℝ), t ^ β * L t
  let C_head : ℝ := |∑ k ∈ Finset.Ico 1 K₀, (k : ℝ) ^ β * L k - I₀| + η * |I₀|
  filter_upwards [eventually_gt_atTop K₀,
    h_In1_top.eventually_ge_atTop (max 1 (C_head / η))] with n hn hIn_ge
  have hIn_pos : 0 < ∫ t in T..(n + 1 : ℕ), t ^ β * L t :=
    zero_lt_one.trans_le ((le_max_left _ _).trans hIn_ge)
  have hint_sub : ∀ a b : ℝ, T ≤ a → a ≤ b → IntervalIntegrable (fun t ↦ t ^ β * L t) volume a b :=
    fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hloc.mono_set (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).integrableOn_isCompact
        isCompact_Icc)
  have h_sum_split : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β * L k =
      (∑ k ∈ Finset.Ico 1 K₀, (k : ℝ) ^ β * L k) +
        ∑ k ∈ Finset.Ico K₀ (n + 1), (k : ℝ) ^ β * L k := by
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp,
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ K₀) (by omega : K₀ ≤ n + 1)]
  have h_int_split : (∫ t in T..(n + 1 : ℕ), t ^ β * L t) =
      I₀ + ∑ k ∈ Finset.Ico K₀ (n + 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t := by
    have h_adj := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ ↦ (k : ℝ))
      (m := K₀) (n := n + 1) (by omega) fun k hk ↦
        hint_sub k (k + 1 : ℕ) (hK₀_T.trans (by exact_mod_cast hk.1)) (by exact_mod_cast k.le_succ)
    rw [h_adj]
    have h_K_le : (K₀ : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : K₀ ≤ n + 1)
    exact (intervalIntegral.integral_add_adjacent_intervals (hint_sub T K₀ le_rfl hK₀_T)
      (hint_sub K₀ (n + 1 : ℕ) hK₀_T h_K_le)).symm
  have h_unit_err : ∀ k ∈ Finset.Ico K₀ (n + 1),
      |(k : ℝ) ^ β * L k - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t| ≤
        η * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t := fun k hk ↦ by
    have hk_ge : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_le : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast k.le_succ
    have hint_k := hint_sub k (k + 1 : ℕ) (hK₀_T.trans (by exact_mod_cast hk_ge)) hk_le
    have h_diff_eq : (k : ℝ) ^ β * L k - (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t) =
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k : ℝ) ^ β * L k - t ^ β * L t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_k,
        intervalIntegral.integral_const,
        show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring, one_smul]
    rw [h_diff_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm hk_le).trans <|
      intervalIntegral.integral_mono_on hk_le
        (intervalIntegrable_const.sub hint_k).norm (hint_k.const_mul η)
        fun t ht ↦ by rw [Real.norm_eq_abs]; exact h_pt k hk_ge t ht
  have h_tail_err : |(∑ k ∈ Finset.Ico K₀ (n + 1), (k : ℝ) ^ β * L k) -
      ∑ k ∈ Finset.Ico K₀ (n + 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t| ≤
      η * ((∫ t in T..(n + 1 : ℕ), t ^ β * L t) + |I₀|) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Ico K₀ (n + 1), ((k : ℝ) ^ β * L k -
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t)|
        ≤ ∑ k ∈ Finset.Ico K₀ (n + 1), |(k : ℝ) ^ β * L k -
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico K₀ (n + 1), η * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t :=
          Finset.sum_le_sum h_unit_err
      _ = η * ((∫ t in T..(n + 1 : ℕ), t ^ β * L t) - I₀) := by
          rw [← Finset.mul_sum, show (∑ k ∈ Finset.Ico K₀ (n + 1),
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t) =
            (∫ t in T..(n + 1 : ℕ), t ^ β * L t) - I₀ by linarith [h_int_split]]
      _ ≤ η * ((∫ t in T..(n + 1 : ℕ), t ^ β * L t) + |I₀|) := by nlinarith [neg_abs_le I₀]
  have h_c_le : C_head ≤ η * ∫ t in T..(n + 1 : ℕ), t ^ β * L t := by
    linarith [(div_le_iff₀ hη).mp ((le_max_right _ _).trans hIn_ge)]
  dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hIn_pos,
    show (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β * L k) - (∫ t in T..(n + 1 : ℕ), t ^ β * L t) =
      ((∑ k ∈ Finset.Ico 1 K₀, (k : ℝ) ^ β * L k) - I₀) +
        ((∑ k ∈ Finset.Ico K₀ (n + 1), (k : ℝ) ^ β * L k) -
          ∑ k ∈ Finset.Ico K₀ (n + 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t) by
      rw [h_sum_split, h_int_split]; ring]
  have h_tri := abs_add_le ((∑ k ∈ Finset.Ico 1 K₀, (k : ℝ) ^ β * L k) - I₀)
    ((∑ k ∈ Finset.Ico K₀ (n + 1), (k : ℝ) ^ β * L k) -
      ∑ k ∈ Finset.Ico K₀ (n + 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ β * L t)
  dsimp only [C_head, η] at *
  linarith

end Asymptotics
