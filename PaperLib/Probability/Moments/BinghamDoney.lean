module

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
public import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
public import PaperLib.Probability.Moments.LaplaceMoments

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bingham–Doney Tauberian and Abelian Theorems for Probability Tails and Laplace Transforms

This module develops the Bingham–Doney (1974, Theorem A) and Bingham–Goldie–Teugels
(Theorem 8.1.6) Abelian and Tauberian theorems for nonnegative probability measures on $\mathbb{R}$
with regularly varying right tails, together with the Karamata logarithmic integral theorem
covering both convergent and divergent cases.

## Main declarations

- **Slowly varying logarithmic integral**:
  `Asymptotics.isSlowlyVarying_integral_one_div_and_tendsto_div_zero`.
- **Bingham–Doney Theorem A ($\alpha \in (0, 1)$, $\alpha = 1$, $\alpha \in (1, 2)$,
  $\alpha = 2$)**:
  `ProbabilityTheory.isEquivalent_one_sub_laplace_of_tail_rpow`,
  `ProbabilityTheory.isEquivalent_integral_pow_mul_exp_of_tail_rpow`,
  `ProbabilityTheory.isEquivalent_tail_rpow_of_one_sub_laplace`,
  `ProbabilityTheory.isEquivalent_setIntegral_Iic_id_of_tail_inv`,
  `ProbabilityTheory.isEquivalent_integral_tail_inv_of_divergent`,
  `ProbabilityTheory.isEquivalent_integral_sq_mul_exp_of_tail_rpow_neg_two`,
  `ProbabilityTheory.isEquivalent_integral_two_mul_tail_of_divergent`,
  `ProbabilityTheory.isEquivalent_tail_rpow_of_laplace_sub_linear`.

## Source correspondence

- Bingham and Doney (1974), *Asymptotic properties of supercritical branching processes I: The
  Galton–Watson process*, Adv. Appl. Probab. 6, 711–731, Theorem A.
- Bingham, Goldie, and Teugels (1987), *Regular Variation*, Cambridge University Press,
  Proposition 1.5.9a and Theorem 8.1.6.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal

/-! ### 1. Slowly Varying Logarithmic Integral (Convergent and Divergent Cases) -/

namespace Asymptotics

private lemma isSlowlyVarying_integral_of_equiv_div_aux {g ℓ : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hmeas : Measurable ℓ) (hℓ : IsSlowlyVarying ℓ)
    (hg_loc : LocallyIntegrableOn g (Ici x₀) volume)
    (hg_nn : ∀ t > x₀, 0 ≤ g t)
    {x₁ : ℝ} (hx₁ : x₀ ≤ x₁) (hpos₁ : 0 < ∫ t in x₀..x₁, g t)
    (heq : g ~[atTop] (fun t ↦ ℓ t / t)) :
    IsSlowlyVarying (fun x ↦ ∫ t in x₀..x, g t) ∧
      Tendsto (fun x ↦ ℓ x / ∫ t in x₀..x, g t) atTop (𝓝 0) := by
  let M : ℝ → ℝ := fun x ↦ ∫ t in x₀..x, g t
  have hint_g : ∀ a b, x₀ ≤ a → a ≤ b → IntervalIntegrable g volume a b := fun a b ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      hg_loc.integrableOn_compact_subset (fun t ht ↦ ha.trans ht.1) isCompact_Icc
  have hmono : MonotoneOn M (Ici x₀) := fun a ha b hb hab ↦ by
    dsimp only [M]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_g x₀ a le_rfl ha) (hint_g a b ha hab)
    have hge : 0 ≤ ∫ t in a..b, g t := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hg_nn t ((ha : x₀ ≤ a).trans_lt ht.1)
    linarith
  have hdiv_pos : ∀ᶠ t : ℝ in atTop, 0 < ℓ t / t :=
    (eventually_gt_atTop (0 : ℝ)).and hℓ.1 |>.mono fun _ ⟨ht, hℓt⟩ ↦ div_pos hℓt ht
  have hlim1 := (isEquivalent_iff_tendsto_one (hdiv_pos.mono fun _ h ↦ h.ne')).mp heq
  have hgt_half : ∀ᶠ t in atTop, (1 / 2) * (ℓ t / t) ≤ g t :=
    (hdiv_pos.and (hlim1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).mono
      fun _ ⟨hpos, hrat⟩ ↦ (le_div_iff₀ hpos).mp hrat.le
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hgt_half.and (eventually_ge_atTop (max 1 x₀)))
  have hX₁_x₀ : x₀ ≤ X₁ := (le_max_right 1 x₀).trans (hX₁ X₁ le_rfl).2
  have h_lower (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      ∀ᶠ x in atTop, (1 / 4) * ℓ x * Real.log (b / a) ≤ ∫ t in (a * x)..(b * x), g t := by
    have huct := Metric.tendstoUniformlyOn_iff.mp
      (hℓ.tendstoUniformlyOn_div hmeas (a := a) (b := b) ha) (1 / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop (max 1 (X₁ / a)), hℓ.1, huct] with x hx hℓx hux
    have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
    have hax : X₁ ≤ a * x := by
      rw [mul_comm]; exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)
    have habx : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab hx0.le
    have hmono_int := intervalIntegral.integral_mono_on habx
      (((continuousOn_inv₀.mono fun t (ht : t ∈ Icc (a * x) (b * x)) ↦
        ((mul_pos ha hx0).trans_le ht.1).ne').intervalIntegrable_of_Icc habx).const_mul
        ((1 / 4) * ℓ x))
      (hint_g (a * x) (b * x) (hX₁_x₀.trans hax) habx) fun t ht ↦ by
        have ht0 : 0 < t := (mul_pos ha hx0).trans_le ht.1
        have hd := hux (t / x) ⟨(le_div_iff₀ hx0).mpr ht.1, (div_le_iff₀ hx0).mpr ht.2⟩
        rw [div_mul_cancel₀ t hx0.ne', Real.dist_eq] at hd
        have h1 : (1 / 2) * ℓ x ≤ ℓ t := (le_div_iff₀ hℓx).mp (by linarith [(abs_lt.mp hd).2])
        calc ((1 / 4) * ℓ x) * t⁻¹ = (1 / 2) * (((1 / 2) * ℓ x) / t) := by ring
          _ ≤ (1 / 2) * (ℓ t / t) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 ht0.le) (by norm_num)
          _ ≤ g t := (hX₁ t (hax.trans ht.1)).1
    rwa [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (mul_pos ha hx0) (mul_pos (ha.trans_le hab) hx0),
      mul_div_mul_right b a hx0.ne'] at hmono_int
  by_cases hbdd : BddAbove (M '' Ici x₀)
  · obtain ⟨C, hC_lim⟩ : ∃ C : ℝ, Tendsto M atTop (𝓝 C) := by
      refine ⟨sSup (M '' Ici x₀), ?_⟩
      have hne : (M '' Ici x₀).Nonempty := ⟨M x₀, x₀, le_rfl, rfl⟩
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨y, ⟨x, hx, rfl⟩, hay⟩ := (lt_csSup_iff hbdd hne).mp ha
        filter_upwards [eventually_ge_atTop x] with t ht
        exact hay.trans_le (hmono hx (hx.trans ht) ht)
      · filter_upwards [eventually_ge_atTop x₀] with t ht
        exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hb
    have hC_pos : 0 < C := hpos₁.trans_le <| ge_of_tendsto hC_lim <|
      (eventually_ge_atTop x₁).mono fun x hx ↦ hmono hx₁ (hx₁.trans hx) hx
    have hdiff_zero : Tendsto (fun x ↦ ∫ t in x..(2 * x), g t) atTop (𝓝 0) := by
      have hsub := (hC_lim.comp (tendsto_id.const_mul_atTop two_pos)).sub hC_lim
      rw [sub_self] at hsub
      refine hsub.congr' ((eventually_ge_atTop (max 1 x₀)).mono fun x hx ↦ ?_)
      have hxx₀ : x₀ ≤ x := (le_max_right 1 x₀).trans hx
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_g x₀ x le_rfl hxx₀)
        (hint_g x (2 * x) hxx₀ (by linarith [(le_max_left 1 x₀).trans hx]))
      dsimp only [Function.comp_apply, id_eq, M]; linarith
    have hℓ_zero : Tendsto ℓ atTop (𝓝 0) := by
      refine squeeze_zero' (hℓ.1.mono fun _ h ↦ h.le) ?_
        (by simpa only [zero_div] using hdiff_zero.div_const ((1 / 4) * Real.log 2))
      filter_upwards [h_lower 1 2 zero_lt_one one_le_two] with x hx
      rw [one_mul, div_one] at hx
      exact (le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos one_lt_two))).mpr (by linarith)
    refine ⟨IsSlowlyVarying.of_tendsto_nhds hC_pos hC_lim, ?_⟩
    have hdiv := hℓ_zero.div hC_lim hC_pos.ne'; rwa [zero_div] at hdiv
  · have hdiv : Tendsto M atTop atTop := by
      rw [tendsto_atTop_atTop]; intro R
      rw [bddAbove_def] at hbdd; push Not at hbdd
      obtain ⟨y, ⟨x, hx, rfl⟩, hRy⟩ := hbdd R
      exact ⟨x, fun t ht ↦ hRy.le.trans (hmono hx (hx.trans ht) ht)⟩
    have h_ratio_zero : Tendsto (fun x ↦ ℓ x / M x) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let c : ℝ := Real.exp (8 / ε)
      have hc_gt : 1 < c := Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hε)
      have hc_pos : 0 < c := zero_lt_one.trans hc_gt
      obtain ⟨X, hX⟩ := eventually_atTop.mp <| (eventually_ge_atTop (c * max 1 x₀)).and <|
        (hdiv.eventually_gt_atTop 0).and <| hℓ.1.and
          (h_lower c⁻¹ 1 (inv_pos.mpr hc_pos) (inv_le_one_of_one_le₀ hc_gt.le))
      refine ⟨X, fun x hx ↦ ?_⟩
      obtain ⟨hx_c, hMx, hℓx, hlow⟩ := hX x hx
      rw [one_mul, div_inv_eq_mul, one_mul, Real.log_exp] at hlow
      have hxc_ge : x₀ ≤ c⁻¹ * x := by
        rw [inv_mul_eq_div]
        exact (le_max_right 1 x₀).trans ((le_div_iff₀ hc_pos).mpr (by linarith))
      have hxc_le : c⁻¹ * x ≤ x := by
        have hx0 : 0 < x :=
          (mul_pos hc_pos (zero_lt_one.trans_le (le_max_left 1 x₀))).trans_le hx_c
        nlinarith [inv_le_one_of_one_le₀ hc_gt.le]
      have h_le_M : ∫ t in (c⁻¹ * x)..x, g t ≤ M x := by
        dsimp only [M]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_g x₀ (c⁻¹ * x) le_rfl hxc_ge) (hint_g (c⁻¹ * x) x hxc_ge hxc_le)
        have hhead : 0 ≤ ∫ t in x₀..(c⁻¹ * x), g t := by
          rw [intervalIntegral.integral_of_le hxc_ge]
          exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hg_nn t ht.1
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hℓx hMx), div_lt_iff₀ hMx]
      have hmul := mul_le_mul_of_nonneg_right (hlow.trans h_le_M) hε.le
      rw [show (1 / 4) * ℓ x * (8 / ε) * ε = 2 * ℓ x by field_simp [hε.ne']; ring] at hmul
      linarith
    refine ⟨⟨hdiv.eventually_gt_atTop 0, fun c hc ↦ ?_⟩, h_ratio_zero⟩
    have hlt_two : ∀ᶠ t in atTop, g t ≤ 2 * (ℓ t / t) := by
      filter_upwards [hdiv_pos, hlim1.eventually (gt_mem_nhds one_lt_two)] with t hpos hrat
      exact (div_le_iff₀ hpos).mp hrat.le
    obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hlt_two.and (eventually_ge_atTop (max 1 (x₀ + 1))))
    let a : ℝ := min 1 c; let b : ℝ := max 1 c
    have ha : 0 < a := lt_min zero_lt_one hc
    have huct := Metric.tendstoUniformlyOn_iff.mp
      (hℓ.tendstoUniformlyOn_div hmeas (a := a) (b := b) ha) 1 zero_lt_one
    have h_diff_zero : Tendsto (fun x ↦ (∫ t in x..(c * x), g t) / M x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa only [mul_zero] using h_ratio_zero.const_mul (4 * |Real.log c|))
      filter_upwards [eventually_ge_atTop (max 1 (X₂ / a)), hdiv.eventually_gt_atTop 0, hℓ.1, huct]
        with x hx hMx hℓx hux
      have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
      have hax : X₂ ≤ a * x := by
        rw [mul_comm]; exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)
      have hX₂_x₀ : x₀ < X₂ := lt_of_lt_of_le (lt_add_one x₀)
        ((le_max_right 1 (x₀ + 1)).trans (hX₂ X₂ le_rfl).2)
      have habx : a * x ≤ b * x := mul_le_mul_of_nonneg_right min_le_max hx0.le
      have h_ab : |∫ t in (a * x)..(b * x), g t| ≤ 4 * ℓ x * Real.log (b / a) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm habx).trans ?_
        have hmono_int := intervalIntegral.integral_mono_on habx
          (hint_g (a * x) (b * x) (hX₂_x₀.le.trans hax) habx).norm
          (((continuousOn_inv₀.mono fun t (ht : t ∈ Icc (a * x) (b * x)) ↦
            ((mul_pos ha hx0).trans_le ht.1).ne').intervalIntegrable_of_Icc habx).const_mul
            (4 * ℓ x))
          fun t ht ↦ by
            have ht0 : 0 < t := (mul_pos ha hx0).trans_le ht.1
            have hd := hux (t / x) ⟨(le_div_iff₀ hx0).mpr ht.1, (div_le_iff₀ hx0).mpr ht.2⟩
            rw [div_mul_cancel₀ t hx0.ne', Real.dist_eq, abs_sub_comm] at hd
            have hℓt : ℓ t ≤ 2 * ℓ x := by
              have h1 : |ℓ t / ℓ x| ≤ 2 := by
                have := abs_sub_abs_le_abs_sub (ℓ t / ℓ x) 1; rw [abs_one] at this; linarith
              exact (div_le_iff₀ hℓx).mp ((le_abs_self _).trans h1)
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn t (hX₂_x₀.trans_le (hax.trans ht.1)))]
            calc g t ≤ 2 * (ℓ t / t) := (hX₂ t (hax.trans ht.1)).1
              _ ≤ 2 * ((2 * ℓ x) / t) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hℓt ht0.le) two_pos.le
              _ = (4 * ℓ x) * t⁻¹ := by ring
        rwa [intervalIntegral.integral_const_mul,
          integral_inv_of_pos (mul_pos ha hx0) (mul_pos (ha.trans_le min_le_max) hx0),
          mul_div_mul_right b a hx0.ne'] at hmono_int
      have h_xc : |∫ t in x..(c * x), g t| ≤ 4 * ℓ x * |Real.log c| := by
        rcases le_total 1 c with hc1 | hc1
        · simpa [a, b, min_eq_left hc1, max_eq_right hc1,
            abs_of_nonneg (Real.log_nonneg hc1)] using h_ab
        · rw [intervalIntegral.integral_symm, abs_neg]
          simpa [a, b, min_eq_right hc1, max_eq_left hc1, Real.log_inv,
            abs_of_nonpos (Real.log_nonpos hc.le hc1)] using h_ab
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hMx]
      calc |∫ t in x..(c * x), g t| / M x
          ≤ (4 * ℓ x * |Real.log c|) / M x := div_le_div_of_nonneg_right h_xc hMx.le
        _ = 4 * |Real.log c| * (ℓ x / M x) := by ring
    have h1 : Tendsto (fun x ↦ 1 + (∫ t in x..(c * x), g t) / M x) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add h_diff_zero
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (max x₀ (x₀ / c))),
      hdiv.eventually_gt_atTop 0] with x hx hMx
    have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hcx_x₀ : x₀ ≤ c * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
    have hint_xc : IntervalIntegrable g volume x (c * x) := by
      rcases le_total x (c * x) with h | h
      · exact hint_g x (c * x) hx_x₀ h
      · exact (hint_g (c * x) x hcx_x₀ h).symm
    dsimp only [M] at hMx ⊢
    rw [← div_self hMx.ne', ← add_div,
      intervalIntegral.integral_add_adjacent_intervals (hint_g x₀ x le_rfl hx_x₀) hint_xc]

/-- Karamata's log-integral theorem for $\ell^*(x) = \int_1^x (\ell(t) / t)\,\mathrm{d}t$ covering
both the divergent and convergent cases: if $\ell$ is Borel measurable and slowly varying at
$+\infty$, nonnegative on $(1, \infty)$ with $\int_1^{x_0} (\ell(t)/t)\,\mathrm{d}t > 0$ for some
$x_0 \ge 1$, and $t \mapsto \ell(t)/t$ is locally integrable on $[1, \infty)$, then $\ell^*$ is
slowly varying at $+\infty$ and $\ell(x) / \ell^*(x) \to 0$ as $x \to +\infty$. -/
theorem isSlowlyVarying_integral_one_div_and_tendsto_div_zero {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : IsSlowlyVarying ℓ)
    (hnn : ∀ t > (1 : ℝ), 0 ≤ ℓ t)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (hpos₀ : 0 < ∫ t in (1 : ℝ)..x₀, ℓ t / t)
    (hloc : LocallyIntegrableOn (fun t ↦ ℓ t / t) (Ici 1) volume) :
    IsSlowlyVarying (fun x ↦ ∫ t in (1 : ℝ)..x, ℓ t / t) ∧
      Tendsto (fun x ↦ ℓ x / ∫ t in (1 : ℝ)..x, ℓ t / t) atTop (𝓝 0) :=
  isSlowlyVarying_integral_of_equiv_div_aux zero_le_one hmeas hℓ hloc
    (fun t ht ↦ div_nonneg (hnn t ht) (zero_lt_one.trans ht).le) hx₀ hpos₀ IsEquivalent.refl

end Asymptotics

namespace ProbabilityTheory

/-! ### 2. Bingham–Doney Theorem A: Abelian and Tauberian Relations -/

private lemma antitone_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (fun t : ℝ ↦ μ.real (Ioi t)) :=
  fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

private lemma locallyIntegrableOn_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    LocallyIntegrableOn (fun t : ℝ ↦ μ.real (Ioi t)) (Ici 0) volume :=
  (antitone_measureReal_Ioi μ).locallyIntegrable.locallyIntegrableOn _

private lemma measureReal_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : Set ℝ) :
    μ.real s ≤ 1 := by
  calc μ.real s ≤ μ.real univ := measureReal_mono (subset_univ s)
    _ = 1 := probReal_univ

private lemma integrableOn_mul_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} {s : Set ℝ} (hh : IntegrableOn h s volume) :
    IntegrableOn (fun t ↦ h t * μ.real (Ioi t)) s volume := by
  refine hh.norm.mono' (hh.aestronglyMeasurable.mul
    (antitone_measureReal_Ioi μ).measurable.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (measureReal_le_one μ _)

private lemma integrableOn_exp_neg_mul_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * μ.real (Ioi t)) (Ioi 0) volume :=
  integrableOn_mul_measureReal_Ioi (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0)

private lemma isEquivalent_of_tendsto_div_const {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) :
    f ~[l] (fun x ↦ c * g x) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h1 := h.div_const c; rw [div_self hc] at h1
  exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [div_div, mul_comm (g x) c]

private lemma locallyIntegrableOn_pow_mul_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℕ) :
    LocallyIntegrableOn (fun t : ℝ ↦ t ^ m * μ.real (Ioi t)) (Ici 0) volume := fun y _ ↦
  ⟨Icc 0 (y + 1), mem_nhdsWithin.mpr ⟨Iio (y + 1), isOpen_Iio,
    mem_Iio.mpr (by linarith), fun _ hz ↦ ⟨hz.2, hz.1.le⟩⟩,
    integrableOn_mul_measureReal_Ioi (continuous_pow m).continuousOn.integrableOn_Icc⟩

private lemma integrableOn_exp_neg_mul_pow_mul_measureReal_Ioi (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (m : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * (t ^ m * μ.real (Ioi t))) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * t ^ m) (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1)
      (by positivity) hu).congr_fun
      (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm, neg_mul])
      measurableSet_Ioi
  exact (integrableOn_mul_measureReal_Ioi (μ := μ) hdom).congr_fun
    (fun t _ ↦ by ring) measurableSet_Ioi

private lemma isEquivalent_integral_pow_mul_exp_of_tail_rpow_aux {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hneg : μ (Iio 0) = 0) {α : ℝ} (hα0 : 0 < α) {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-α) * ℓ x))
    {k : ℕ} (hk : 1 ≤ k) (hαk : α < (k : ℝ)) :
    (fun u : ℝ ↦ ∫ x, x ^ k * Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ α * Real.Gamma ((k : ℝ) - α) * u ^ (α - (k : ℝ)) * ℓ u⁻¹) := by
  have hkα : 0 < (k : ℝ) - α := sub_pos.mpr hαk
  have h_eq_m (m : ℕ) : (fun t : ℝ ↦ t ^ m * μ.real (Ioi t)) ~[atTop]
      (fun t : ℝ ↦ t ^ ((m : ℝ) - α) * ℓ t) :=
    ((Asymptotics.IsEquivalent.refl (u := fun t : ℝ ↦ t ^ m) (l := atTop)).mul htail).trans
      (EventuallyEq.isEquivalent <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [Pi.mul_apply]
        rw [← mul_assoc, ← Real.rpow_natCast t m, ← Real.rpow_add ht, sub_eq_add_neg])
  have h_abel_m (m : ℕ) (hm : -1 < (m : ℝ) - α) :
      Tendsto (fun u : ℝ ↦
        (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * (t ^ m * μ.real (Ioi t))) /
          (u ^ (-((m : ℝ) - α + 1)) * ℓ u⁻¹))
        (𝓝[>] 0) (𝓝 (Real.Gamma ((m : ℝ) - α + 1))) := by
    have hg_ne : ∀ᶠ t : ℝ in atTop, t ^ ((m : ℝ) - α) * ℓ t ≠ 0 :=
      (eventually_gt_atTop (0 : ℝ)).and hℓ.eventually_ne_zero |>.mono fun _ ⟨ht, hℓt⟩ ↦
        mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hℓt
    simpa only [one_mul] using Asymptotics.IsSlowlyVarying.tendsto_integral_exp_neg_mul_div
      hℓ hmeas hm (locallyIntegrableOn_pow_mul_measureReal_Ioi μ m)
      ((Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp (h_eq_m m))
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hlim1 : Tendsto (fun u : ℝ ↦
      ((k : ℝ) * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * (t ^ (k - 1) * μ.real (Ioi t))) /
        (u ^ (α - (k : ℝ)) * ℓ u⁻¹))
      (𝓝[>] 0) (𝓝 ((k : ℝ) * Real.Gamma ((k : ℝ) - α))) := by
    have h1 := (h_abel_m (k - 1) (by rw [hkm1]; linarith)).const_mul (k : ℝ)
    rw [hkm1, show (k : ℝ) - 1 - α + 1 = (k : ℝ) - α by ring] at h1
    exact h1.congr fun u ↦ by rw [show -((k : ℝ) - α) = α - (k : ℝ) by ring, mul_div_assoc]
  have hlim2 : Tendsto (fun u : ℝ ↦
      (u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * (t ^ k * μ.real (Ioi t))) /
        (u ^ (α - (k : ℝ)) * ℓ u⁻¹))
      (𝓝[>] 0) (𝓝 (Real.Gamma ((k : ℝ) - α + 1))) :=
    (h_abel_m k (by linarith)).congr' <| eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ by
      have hpow : u ^ (-((k : ℝ) - α + 1)) = u⁻¹ * u ^ (α - (k : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu]; congr 1; ring
      rw [hpow, mul_assoc]; field_simp [hu.ne']
  have hdiff := hlim1.sub hlim2
  rw [show (k : ℝ) * Real.Gamma ((k : ℝ) - α) - Real.Gamma ((k : ℝ) - α + 1) =
    α * Real.Gamma ((k : ℝ) - α) by rw [Real.Gamma_add_one hkα.ne']; ring] at hdiff
  have hlim : Tendsto (fun u : ℝ ↦
      (∫ x, x ^ k * Real.exp (-u * x) ∂μ) / (u ^ (α - (k : ℝ)) * ℓ u⁻¹))
      (𝓝[>] 0) (𝓝 (α * Real.Gamma ((k : ℝ) - α))) :=
    hdiff.congr' <| eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ by
      dsimp only
      rw [integral_pow_mul_exp_neg_mul_eq hneg hu hk, ← sub_div, ← integral_const_mul,
        ← integral_const_mul,
        ← integral_sub ((integrableOn_exp_neg_mul_pow_mul_measureReal_Ioi μ (k - 1) hu).const_mul _)
          ((integrableOn_exp_neg_mul_pow_mul_measureReal_Ioi μ k hu).const_mul u)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  exact (isEquivalent_of_tendsto_div_const
    (mul_pos hα0 (Real.Gamma_pos_of_pos hkα)).ne' hlim).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring)

private lemma isEquivalent_integral_tail_of_divergent_aux {g ℓ : ℝ → ℝ}
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume)
    (hℓ_loc : LocallyIntegrableOn (fun t ↦ ℓ t / t) (Ici 1) volume)
    (hℓ_pos : ∀ᶠ t in atTop, 0 < ℓ t)
    (hdiv : Tendsto (fun x ↦ ∫ t in (1 : ℝ)..x, ℓ t / t) atTop atTop)
    (heq : g ~[atTop] (fun t ↦ ℓ t / t)) :
    (fun x ↦ ∫ t in (0 : ℝ)..x, g t) ~[atTop] (fun x ↦ ∫ t in (1 : ℝ)..x, ℓ t / t) := by
  have hint_g : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := fun a b ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      hg_loc.integrableOn_compact_subset (fun t ht ↦ ha.trans ht.1) isCompact_Icc
  have hint_ℓ : ∀ a b, 1 ≤ a → a ≤ b → IntervalIntegrable (fun t ↦ ℓ t / t) volume a b :=
    fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      hℓ_loc.integrableOn_compact_subset (fun t ht ↦ ha.trans ht.1) isCompact_Icc
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop (1 : ℝ)).and <| hℓ_pos.and <|
    (Asymptotics.isLittleO_iff.mp heq hε2)
  let T : ℝ := max 1 T₀
  have hT1 : 1 ≤ T := le_max_left 1 T₀
  let C₀ : ℝ := |(∫ t in (0 : ℝ)..T, g t) - ∫ t in (1 : ℝ)..T, ℓ t / t| +
    (ε / 2) * |∫ t in (1 : ℝ)..T, ℓ t / t|
  filter_upwards [eventually_ge_atTop T,
    hdiv.eventually_ge_atTop (max 1 (C₀ / (ε / 2)))] with x hx hIx
  have hIx_pos : 0 < ∫ t in (1 : ℝ)..x, ℓ t / t :=
    zero_lt_one.trans_le ((le_max_left _ _).trans hIx)
  have hsplit_g := intervalIntegral.integral_add_adjacent_intervals
    (hint_g 0 T le_rfl (zero_le_one.trans hT1)) (hint_g T x (zero_le_one.trans hT1) hx)
  have hsplit_ℓ := intervalIntegral.integral_add_adjacent_intervals
    (hint_ℓ 1 T le_rfl hT1) (hint_ℓ T x hT1 hx)
  have hdiff_tail : |(∫ t in T..x, g t) - ∫ t in T..x, ℓ t / t| ≤
      (ε / 2) * ∫ t in T..x, ℓ t / t := by
    rw [← intervalIntegral.integral_sub (hint_g T x (zero_le_one.trans hT1) hx)
      (hint_ℓ T x hT1 hx), ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hx).trans <|
      intervalIntegral.integral_mono_on hx
        ((hint_g T x (zero_le_one.trans hT1) hx).sub (hint_ℓ T x hT1 hx)).norm
        ((hint_ℓ T x hT1 hx).const_mul (ε / 2)) fun t ht ↦ ?_
    obtain ⟨ht1, hℓt, herr⟩ := hT₀ t ((le_max_right 1 T₀).trans ht.1)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hℓt (zero_lt_one.trans_le ht1))] at herr
  have hC_le : C₀ ≤ (ε / 2) * ∫ t in (1 : ℝ)..x, ℓ t / t := by
    rw [mul_comm]; exact (div_le_iff₀ hε2).mp ((le_max_right _ _).trans hIx)
  dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hIx_pos,
    show (∫ t in (0 : ℝ)..x, g t) - (∫ t in (1 : ℝ)..x, ℓ t / t) =
      ((∫ t in (0 : ℝ)..T, g t) - ∫ t in (1 : ℝ)..T, ℓ t / t) +
      ((∫ t in T..x, g t) - ∫ t in T..x, ℓ t / t) by linarith [hsplit_g, hsplit_ℓ]]
  have htri := abs_add_le ((∫ t in (0 : ℝ)..T, g t) - ∫ t in (1 : ℝ)..T, ℓ t / t)
    ((∫ t in T..x, g t) - ∫ t in T..x, ℓ t / t)
  dsimp only [C₀] at hC_le
  nlinarith [neg_abs_le (∫ t in (1 : ℝ)..T, ℓ t / t)]

private lemma isSlowlyVarying_integral_zero_and_tendsto_div_zero {g ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume) (hg_nn : ∀ t > (0 : ℝ), 0 ≤ g t)
    (heq : g ~[atTop] (fun t ↦ ℓ t / t)) :
    Asymptotics.IsSlowlyVarying (fun x ↦ ∫ t in (0 : ℝ)..x, g t) ∧
      Tendsto (fun x ↦ ℓ x / ∫ t in (0 : ℝ)..x, g t) atTop (𝓝 0) := by
  have hint_g : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := fun a b ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      hg_loc.integrableOn_compact_subset (fun t ht ↦ ha.trans ht.1) isCompact_Icc
  have hdiv_pos : ∀ᶠ t : ℝ in atTop, 0 < ℓ t / t :=
    (eventually_gt_atTop (0 : ℝ)).and hℓ.1 |>.mono fun _ ⟨ht, hℓt⟩ ↦ div_pos hℓt ht
  have hgt_pos : ∀ᶠ t in atTop, 0 < g t :=
    (hdiv_pos.and (((Asymptotics.isEquivalent_iff_tendsto_one
      (hdiv_pos.mono fun _ h ↦ h.ne')).mp heq).eventually (lt_mem_nhds zero_lt_one))).mono
      fun _ ⟨hpos, hrat⟩ ↦ (div_pos_iff_of_pos_right hpos).mp hrat
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hgt_pos.and (eventually_ge_atTop (1 : ℝ)))
  have hT₀_nn : 0 ≤ T₀ := zero_le_one.trans (hT₀ T₀ le_rfl).2
  have hpos₁ : 0 < ∫ t in (0 : ℝ)..(T₀ + 1), g t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_g 0 T₀ le_rfl hT₀_nn) (hint_g T₀ (T₀ + 1) hT₀_nn (by linarith))
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..T₀, g t := by
      rw [intervalIntegral.integral_of_le hT₀_nn]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hg_nn t ht.1
    have h2 : 0 < ∫ t in T₀..(T₀ + 1), g t := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (integral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (hT₀ t ht.1.le).1.le)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          (hint_g T₀ (T₀ + 1) hT₀_nn (by linarith)))).mpr ?_
      rw [Measure.restrict_apply' measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc T₀ (T₀ + 1) ⊆ Function.support g from
          fun t ht ↦ (hT₀ t ht.1.le).1.ne'),
        Real.volume_Ioc, add_sub_cancel_left]
      exact ENNReal.ofReal_pos.mpr zero_lt_one
    linarith
  exact Asymptotics.isSlowlyVarying_integral_of_equiv_div_aux le_rfl hmeas hℓ hg_loc hg_nn
    (by linarith) hpos₁ heq

private lemma isEquivalent_laplace_of_slowlyVarying_integral {g : ℝ → ℝ}
    (hg_loc : LocallyIntegrableOn g (Ici 0) volume) (hg_nn : ∀ t > (0 : ℝ), 0 ≤ g t)
    (hM_sv : Asymptotics.IsSlowlyVarying (fun x ↦ ∫ t in (0 : ℝ)..x, g t))
    (hg_meas : Measurable (fun x ↦ ∫ t in (0 : ℝ)..x, g t)) :
    (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ ∫ t in (0 : ℝ)..u⁻¹, g t) := by
  have heq_M : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g t) ~[atTop]
      (fun T ↦ (1 / Real.Gamma (0 + 1)) * T ^ (0 : ℝ) * ∫ t in (0 : ℝ)..T, g t) :=
    EventuallyEq.isEquivalent <| Eventually.of_forall fun T ↦ by
      dsimp only; rw [zero_add, Real.Gamma_one, div_one, Real.rpow_zero, one_mul, one_mul]
  have hiff := hM_sv.integrableOn_and_isEquivalent_laplace_iff_isEquivalent_integral
    hg_meas le_rfl zero_lt_one hg_loc hg_nn
  refine (hiff.mpr heq_M).2.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [self_mem_nhdsWithin] with u (_ : 0 < u)
  rw [neg_zero, Real.rpow_zero, one_mul, one_mul]

/-- **Bingham–Doney Theorem A (Abelian part, $\alpha < 1$)**: if $\mu$ is a probability
measure on $[0, \infty)$ with $\mu((x, \infty)) \sim x^{-\alpha} \ell(x)$ as $x \to +\infty$
for $\alpha < 1$ and Borel measurable slowly varying $\ell$, then
$1 - \int \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) \sim \Gamma(1 - \alpha) u^\alpha \ell(u^{-1})$ as
$u \to 0^+$. -/
theorem isEquivalent_one_sub_laplace_of_tail_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {α : ℝ} (hα1 : α < 1) {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-α) * ℓ x)) :
    (fun u : ℝ ↦ 1 - ∫ x, Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ Real.Gamma (1 - α) * u ^ α * ℓ u⁻¹) := by
  have hlap := Asymptotics.IsSlowlyVarying.isEquivalent_integral_exp_neg_mul hℓ hmeas
    (by linarith : -1 < -α) (locallyIntegrableOn_measureReal_Ioi μ) htail
  have hmul := (Asymptotics.IsEquivalent.refl (u := id) (l := 𝓝[>] (0 : ℝ))).mul hlap
  refine (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun _ hu ↦
    one_sub_integral_exp_neg_mul_eq hneg hu)).trans (hmul.trans (EventuallyEq.isEquivalent ?_))
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  dsimp only [Pi.mul_apply, id_eq]
  rw [show -α + 1 = 1 - α by ring,
    show u * (Real.Gamma (1 - α) * u ^ (-(1 - α)) * ℓ u⁻¹) =
      Real.Gamma (1 - α) * (u ^ (1 : ℝ) * u ^ (-(1 - α))) * ℓ u⁻¹ by rw [Real.rpow_one]; ring,
    ← Real.rpow_add hu, show (1 : ℝ) + -(1 - α) = α by ring]

/-- **Bingham–Doney Theorem A (higher Laplace moments, $\alpha \in (0, 1)$)**: if $\mu$ is a
probability measure on $[0, \infty)$ with $\mu((x, \infty)) \sim x^{-\alpha} \ell(x)$ as
$x \to +\infty$ for $\alpha \in (0, 1)$ and Borel measurable slowly varying $\ell$, then for every
$k \ge 1$, $\int x^k \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) \sim
\alpha \Gamma(k - \alpha) u^{\alpha - k} \ell(u^{-1})$ as $u \to 0^+$. -/
theorem isEquivalent_integral_pow_mul_exp_of_tail_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-α) * ℓ x))
    {k : ℕ} (hk : 1 ≤ k) :
    (fun u : ℝ ↦ ∫ x, x ^ k * Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ α * Real.Gamma ((k : ℝ) - α) * u ^ (α - (k : ℝ)) * ℓ u⁻¹) :=
  isEquivalent_integral_pow_mul_exp_of_tail_rpow_aux hneg hα0 hmeas hℓ htail hk
    (hα1.trans_le (by exact_mod_cast hk))

/-- **Bingham–Doney Theorem A (Tauberian part, $\alpha < 1$)**: if $\mu$ is a probability
measure on $[0, \infty)$ such that
$1 - \int \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) \sim c u^\alpha \ell(u^{-1})$ as $u \to 0^+$ with
$\alpha < 1$, $c > 0$, and slowly varying $\ell$, then
$\mu((x, \infty)) \sim (c / \Gamma(1 - \alpha)) x^{-\alpha} \ell(x)$ as $x \to +\infty$. -/
theorem isEquivalent_tail_rpow_of_one_sub_laplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {α c : ℝ} (hα1 : α < 1) (hc : 0 < c) {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hlap : (fun u : ℝ ↦ 1 - ∫ x, Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ c * u ^ α * ℓ u⁻¹)) :
    (fun x : ℝ ↦ μ.real (Ioi x)) ~[atTop]
      (fun x ↦ (c / Real.Gamma (1 - α)) * x ^ (-α) * ℓ x) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlap_tail : (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * μ.real (Ioi t)) ~[𝓝[>] 0]
      (fun u ↦ c * u ^ (-(1 - α)) * ℓ u⁻¹) :=
    (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ by
      dsimp only [Pi.mul_apply]; rw [one_sub_integral_exp_neg_mul_eq hneg hu,
        inv_mul_cancel_left₀ hu.ne'])).trans <|
    ((Asymptotics.IsEquivalent.refl (u := Inv.inv) (l := 𝓝[>] (0 : ℝ))).mul hlap).trans
      (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ by
        dsimp only [Pi.mul_apply]
        have hpow : u⁻¹ * u ^ α = u ^ (-(1 - α)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hu]; congr 1; ring
        rw [show u⁻¹ * (c * u ^ α * ℓ u⁻¹) = c * (u⁻¹ * u ^ α) * ℓ u⁻¹ by ring, hpow]))
  have hprim := hℓ.isEquivalent_integral_of_isEquivalent_laplace h1α.le hc
    (locallyIntegrableOn_measureReal_Ioi μ)
    (fun _ hu ↦ integrableOn_exp_neg_mul_measureReal_Ioi μ hu)
    (fun _ _ ↦ measureReal_nonneg) hlap_tail
  refine (hℓ.isEquivalent_of_integral_isEquivalent_of_monotone
    (div_pos hc (Real.Gamma_pos_of_pos (by linarith))) h1α
    (Or.inr ((antitone_measureReal_Ioi μ).antitoneOn _))
    (locallyIntegrableOn_measureReal_Ioi μ) hprim).trans
    (EventuallyEq.isEquivalent <| (eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
      rw [Real.Gamma_add_one h1α.ne', show (1 - α) - 1 = -α by ring]
      field_simp [h1α.ne', (Real.Gamma_pos_of_pos h1α).ne'])

private lemma isEquivalent_truncated_and_laplace_of_tail_neg_nat {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hneg : μ (Iio 0) = 0) {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : Asymptotics.IsSlowlyVarying ℓ) {n : ℕ} (hn : 1 ≤ n)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-(n : ℝ)) * ℓ x)) :
    let m : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (n : ℝ) * t ^ (n - 1) * μ.real (Ioi t)
    Asymptotics.IsSlowlyVarying m ∧
      Tendsto (fun x ↦ ℓ x / m x) atTop (𝓝 0) ∧
      ((fun x ↦ ∫ t in Iic x, t ^ n ∂μ) ~[atTop] m) ∧
      ((fun u : ℝ ↦ ∫ x, x ^ n * Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)] (fun u ↦ m u⁻¹)) := by
  intro m
  let g : ℝ → ℝ := fun t ↦ (n : ℝ) * t ^ (n - 1) * μ.real (Ioi t)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hg_loc : LocallyIntegrableOn g (Ici 0) volume := fun y hy ↦ by
    obtain ⟨s, hs, hint⟩ := locallyIntegrableOn_pow_mul_measureReal_Ioi μ (n - 1) y hy
    refine ⟨s, hs, (hint.const_mul (n : ℝ)).congr (ae_of_all _ fun t ↦ ?_)⟩
    dsimp only [g]; ring
  have hg_nn : ∀ t > (0 : ℝ), 0 ≤ g t := fun t ht ↦
    mul_nonneg (mul_nonneg hn_pos.le (pow_nonneg ht.le _)) measureReal_nonneg
  have hg_eq : g ~[atTop] (fun t ↦ ((n : ℝ) * ℓ t) / t) := by
    have h1 := (Asymptotics.IsEquivalent.refl
      (u := fun t : ℝ ↦ (n : ℝ) * t ^ (n - 1)) (l := atTop)).mul htail
    refine h1.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.mul_apply, g]
    have hpow : t ^ (n - 1) * t ^ (-(n : ℝ)) = t⁻¹ := by
      rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht, hnm1,
        show (n : ℝ) - 1 + -(n : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [show (n : ℝ) * t ^ (n - 1) * (t ^ (-(n : ℝ)) * ℓ t) =
      (n : ℝ) * (t ^ (n - 1) * t ^ (-(n : ℝ))) * ℓ t by ring, hpow]; ring
  have ⟨hm_sv, hnℓ_div_m⟩ := isSlowlyVarying_integral_zero_and_tendsto_div_zero
    (measurable_const.mul hmeas) (hℓ.const_mul hn_pos) hg_loc hg_nn hg_eq
  have hℓ_div_m : Tendsto (fun x ↦ ℓ x / m x) atTop (𝓝 0) := by
    have h := hnℓ_div_m.div_const (n : ℝ)
    rw [zero_div] at h
    exact h.congr fun x ↦ by
      dsimp only [m, g, Pi.mul_apply]
      field_simp [hn_pos.ne']
  have hm_meas : Measurable m := by
    have hint_all : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
      (antitone_measureReal_Ioi μ).intervalIntegrable.continuousOn_mul
        (continuous_const.mul (continuous_pow (n - 1))).continuousOn
    exact (intervalIntegral.continuous_primitive hint_all 0).measurable
  have hpow_eq : (fun x : ℝ ↦ x ^ n * μ.real (Ioi x)) ~[atTop] ℓ := by
    have h1 := (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ x ^ n) (l := atTop)).mul htail
    refine h1.trans
      (EventuallyEq.isEquivalent <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.rpow_natCast x n, ← Real.rpow_add hx, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have htrunc : (fun x ↦ ∫ t in Iic x, t ^ n ∂μ) ~[atTop] m := by
    have htail_o : Tendsto (fun x ↦ x ^ n * μ.real (Ioi x) / m x) atTop (𝓝 0) := by
      have hprod := ((Asymptotics.isEquivalent_iff_tendsto_one hℓ.eventually_ne_zero).mp
        hpow_eq).mul hℓ_div_m
      rw [one_mul] at hprod
      exact hprod.congr' (hℓ.eventually_ne_zero.mono fun x hℓx ↦ by
        dsimp only [Pi.div_apply]; field_simp [hℓx])
    have h1 : Tendsto (fun x ↦ 1 - x ^ n * μ.real (Ioi x) / m x) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htail_o
    refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hm_sv.1] with x hx hmx
    dsimp only [Pi.div_apply, m, g] at hmx ⊢
    rw [setIntegral_Iic_pow_eq hneg hx hn, sub_div, div_self hmx.ne']
  have hlap_g : (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t) ~[𝓝[>] 0]
      (fun u ↦ m u⁻¹) :=
    isEquivalent_laplace_of_slowlyVarying_integral hg_loc hg_nn hm_sv hm_meas
  have hpow_lap : (fun u : ℝ ↦ ∫ x, x ^ n * Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ m u⁻¹) := by
    have hu_tail : Tendsto (fun u : ℝ ↦
        (u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * (t ^ n * μ.real (Ioi t))) / m u⁻¹)
        (𝓝[>] 0) (𝓝 0) := by
      have h_eq0 : (fun t : ℝ ↦ t ^ n * μ.real (Ioi t)) ~[atTop] (fun t ↦ t ^ (0 : ℝ) * ℓ t) :=
        hpow_eq.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun t ↦ by
          dsimp only; rw [Real.rpow_zero, one_mul])
      have hab := Asymptotics.IsSlowlyVarying.isEquivalent_integral_exp_neg_mul hℓ hmeas
        (by norm_num : (-1 : ℝ) < 0) (locallyIntegrableOn_pow_mul_measureReal_Ioi μ n) h_eq0
      have hrat := (Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [self_mem_nhdsWithin,
          tendsto_inv_nhdsGT_zero.eventually hℓ.eventually_ne_zero] with u (hu : 0 < u) hℓu
        rw [zero_add, Real.Gamma_one, one_mul, Real.rpow_neg_one]
        exact mul_ne_zero (inv_pos.mpr hu).ne' hℓu)).mp hab
      have hprod := hrat.mul (hℓ_div_m.comp tendsto_inv_nhdsGT_zero)
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        tendsto_inv_nhdsGT_zero.eventually hℓ.eventually_ne_zero] with u (hu : 0 < u) hℓu
      dsimp only [Pi.div_apply, Function.comp_apply]
      rw [zero_add, Real.Gamma_one, one_mul, Real.rpow_neg_one]; field_simp [hu.ne', hℓu]
    have hlap_rat := (Asymptotics.isEquivalent_iff_tendsto_one
      (tendsto_inv_nhdsGT_zero.eventually hm_sv.eventually_ne_zero)).mp hlap_g
    have hlap_rat' : Tendsto (fun u ↦
        (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t) / m u⁻¹) (𝓝[>] 0) (𝓝 1) :=
      hlap_rat.congr fun _ ↦ rfl
    have hsub : Tendsto (fun u ↦
        (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t) / m u⁻¹ -
        (u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * (t ^ n * μ.real (Ioi t))) / m u⁻¹)
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using hlap_rat'.sub hu_tail
    refine Asymptotics.isEquivalent_of_tendsto_one (hsub.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Pi.div_apply]; rw [integral_pow_mul_exp_neg_mul_eq hneg hu hn]
    have hsplit : ∫ t in Ioi (0 : ℝ),
        ((n : ℝ) * t ^ (n - 1) - u * t ^ n) * Real.exp (-u * t) * μ.real (Ioi t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * g t) -
        u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * (t ^ n * μ.real (Ioi t)) := by
      have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * g t) (Ioi 0) volume :=
        IntegrableOn.congr_fun
          ((integrableOn_exp_neg_mul_pow_mul_measureReal_Ioi μ (n - 1) hu).const_mul (n : ℝ))
          (fun t _ ↦ by dsimp only [g]; ring) measurableSet_Ioi
      have hint2 := (integrableOn_exp_neg_mul_pow_mul_measureReal_Ioi μ n hu).const_mul u
      rw [← integral_const_mul, ← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [g]; ring
    rw [hsplit, sub_div]
  exact ⟨hm_sv, hℓ_div_m, htrunc, hpow_lap⟩

/-- **Bingham–Doney Theorem A ($\alpha = 1$)**: if $\mu$ is a probability measure on $[0, \infty)$
with $\mu((x, \infty)) \sim x^{-1} \ell(x)$ as $x \to +\infty$ for Borel measurable slowly varying
$\ell$, then for $m_1(x) = \int_0^x \mu((t, \infty))\,\mathrm{d}t$:
1. $m_1$ is slowly varying at $+\infty$ and $\ell(x) / m_1(x) \to 0$;
2. $\int_{(-\infty, x]} t\,\mathrm{d}\mu(t) \sim m_1(x)$ as $x \to +\infty$;
3. $1 - \int \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) \sim u m_1(u^{-1})$ as $u \to 0^+$;
4. $\int x \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) \sim m_1(u^{-1})$ as $u \to 0^+$;
5. for every $k \ge 2$, $\int x^k \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) \sim
   \Gamma(k - 1) u^{1 - k} \ell(u^{-1})$ as $u \to 0^+$. -/
theorem isEquivalent_setIntegral_Iic_id_of_tail_inv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {ℓ : ℝ → ℝ} (hmeas : Measurable ℓ) (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-1 : ℝ) * ℓ x)) :
    let m₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, μ.real (Ioi t)
    Asymptotics.IsSlowlyVarying m₁ ∧
      Tendsto (fun x ↦ ℓ x / m₁ x) atTop (𝓝 0) ∧
      ((fun x ↦ ∫ t in Iic x, t ∂μ) ~[atTop] m₁) ∧
      ((fun u : ℝ ↦ 1 - ∫ x, Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)] (fun u ↦ u * m₁ u⁻¹)) ∧
      ((fun u : ℝ ↦ ∫ x, x * Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)] (fun u ↦ m₁ u⁻¹)) ∧
      (∀ k : ℕ, 2 ≤ k →
        (fun u : ℝ ↦ ∫ x, x ^ k * Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)]
          (fun u ↦ Real.Gamma ((k : ℝ) - 1) * u ^ (1 - (k : ℝ)) * ℓ u⁻¹)) := by
  intro m₁
  have hcore := isEquivalent_truncated_and_laplace_of_tail_neg_nat hneg hmeas hℓ (n := 1) le_rfl
    (by simpa only [Nat.cast_one] using htail)
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, pow_one] at hcore
  obtain ⟨hm₁_sv, hℓ_div_m₁, htrunc, hfirst_lap⟩ := hcore
  have hm₁_meas : Measurable m₁ :=
    (intervalIntegral.continuous_primitive
      (fun _ _ ↦ (antitone_measureReal_Ioi μ).intervalIntegrable) 0).measurable
  have hlap_tail : (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * μ.real (Ioi t)) ~[𝓝[>] 0]
      (fun u ↦ m₁ u⁻¹) :=
    isEquivalent_laplace_of_slowlyVarying_integral (locallyIntegrableOn_measureReal_Ioi μ)
      (fun _ _ ↦ measureReal_nonneg) hm₁_sv hm₁_meas
  have hone_sub : (fun u : ℝ ↦ 1 - ∫ x, Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ u * m₁ u⁻¹) :=
    (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun _ hu ↦
      one_sub_integral_exp_neg_mul_eq hneg hu)).trans
      ((Asymptotics.IsEquivalent.refl (u := id) (l := 𝓝[>] (0 : ℝ))).mul hlap_tail)
  refine ⟨hm₁_sv, hℓ_div_m₁, htrunc, hone_sub, hfirst_lap, fun k hk ↦ ?_⟩
  have haux := isEquivalent_integral_pow_mul_exp_of_tail_rpow_aux hneg zero_lt_one hmeas hℓ htail
    (by omega : 1 ≤ k) (by exact_mod_cast (by omega : 1 < k))
  simpa only [one_mul] using haux

/-- Divergent-mean specialization for $\alpha = 1$: under the tail equivalence
$\mu((x, \infty)) \sim x^{-1} \ell(x)$, if $\int_1^x (\ell(t) / t)\,\mathrm{d}t \to +\infty$,
then $\int_0^x \mu((t, \infty))\,\mathrm{d}t \sim \int_1^x (\ell(t) / t)\,\mathrm{d}t$. -/
theorem isEquivalent_integral_tail_inv_of_divergent {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hloc : LocallyIntegrableOn (fun t ↦ ℓ t / t) (Ici 1) volume)
    (hdiv : Tendsto (fun x ↦ ∫ t in (1 : ℝ)..x, ℓ t / t) atTop atTop)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-1 : ℝ) * ℓ x)) :
    (fun x ↦ ∫ t in (0 : ℝ)..x, μ.real (Ioi t)) ~[atTop]
      (fun x ↦ ∫ t in (1 : ℝ)..x, ℓ t / t) :=
  isEquivalent_integral_tail_of_divergent_aux (locallyIntegrableOn_measureReal_Ioi μ) hloc
    hℓ.1 hdiv <| htail.trans (EventuallyEq.isEquivalent <|
      (eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by
        dsimp only; rw [Real.rpow_neg_one, inv_mul_eq_div])

/-- **Bingham–Doney Theorem A ($\alpha = 2$)**: if $\mu$ is a probability measure on $[0, \infty)$
with $\mu((x, \infty)) \sim x^{-2} \ell(x)$ as $x \to +\infty$ for Borel measurable slowly varying
$\ell$, then for $m_2(x) = \int_0^x 2 t \mu((t, \infty))\,\mathrm{d}t$:
1. $m_2$ is slowly varying at $+\infty$ and $\ell(x) / m_2(x) \to 0$;
2. $\int_{(-\infty, x]} t^2\,\mathrm{d}\mu(t) \sim m_2(x)$ as $x \to +\infty$;
3. $\int x^2 \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) \sim m_2(u^{-1})$ as $u \to 0^+$. -/
theorem isEquivalent_integral_sq_mul_exp_of_tail_rpow_neg_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hneg : μ (Iio 0) = 0) {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-2 : ℝ) * ℓ x)) :
    let m₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, 2 * t * μ.real (Ioi t)
    Asymptotics.IsSlowlyVarying m₂ ∧
      Tendsto (fun x ↦ ℓ x / m₂ x) atTop (𝓝 0) ∧
      ((fun x ↦ ∫ t in Iic x, t ^ 2 ∂μ) ~[atTop] m₂) ∧
      ((fun u : ℝ ↦ ∫ x, x ^ 2 * Real.exp (-u * x) ∂μ) ~[𝓝[>] (0 : ℝ)] (fun u ↦ m₂ u⁻¹)) := by
  simpa only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one] using
    isEquivalent_truncated_and_laplace_of_tail_neg_nat hneg hmeas hℓ (n := 2) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using htail)

/-- Divergent-second-moment specialization for $\alpha = 2$: under the tail equivalence
$\mu((x, \infty)) \sim x^{-2} \ell(x)$, if $\int_1^x (\ell(t) / t)\,\mathrm{d}t \to +\infty$,
then $\int_0^x 2 t \mu((t, \infty))\,\mathrm{d}t \sim
2 \int_1^x (\ell(t) / t)\,\mathrm{d}t$. -/
theorem isEquivalent_integral_two_mul_tail_of_divergent {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hloc : LocallyIntegrableOn (fun t ↦ ℓ t / t) (Ici 1) volume)
    (hdiv : Tendsto (fun x ↦ ∫ t in (1 : ℝ)..x, ℓ t / t) atTop atTop)
    (htail : (fun x ↦ μ.real (Ioi x)) ~[atTop] (fun x ↦ x ^ (-2 : ℝ) * ℓ x)) :
    (fun x ↦ ∫ t in (0 : ℝ)..x, 2 * t * μ.real (Ioi t)) ~[atTop]
      (fun x ↦ 2 * ∫ t in (1 : ℝ)..x, ℓ t / t) := by
  have hg_loc : LocallyIntegrableOn (fun t : ℝ ↦ t * μ.real (Ioi t)) (Ici 0) volume := by
    simpa only [pow_one] using locallyIntegrableOn_pow_mul_measureReal_Ioi μ 1
  have hg_eq : (fun t : ℝ ↦ t * μ.real (Ioi t)) ~[atTop] (fun t ↦ ℓ t / t) :=
    ((Asymptotics.IsEquivalent.refl (u := id) (l := atTop)).mul htail).trans
      (EventuallyEq.isEquivalent <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [Pi.mul_apply, id_eq]
        rw [← mul_assoc, show t * t ^ (-2 : ℝ) = t⁻¹ by
          rw [show t * t ^ (-2 : ℝ) = t ^ (1 : ℝ) * t ^ (-2 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add ht, show (1 : ℝ) + (-2 : ℝ) = -1 by ring, Real.rpow_neg_one],
          inv_mul_eq_div])
  have h1 := isEquivalent_integral_tail_of_divergent_aux hg_loc hloc hℓ.1 hdiv hg_eq
  refine (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ by
    dsimp only [Pi.mul_apply]; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring)).trans
    ((Asymptotics.IsEquivalent.refl (u := fun _ ↦ (2 : ℝ)) (l := atTop)).mul h1)

private lemma setIntegral_Ioi_exp_neg_mul_tail_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) (hint_id : Integrable id μ) {u : ℝ} (hu : 0 < u) :
    let F : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, μ.real (Ioi s)
    IntegrableOn (fun t ↦ Real.exp (-u * t) * F t) (Ioi 0) volume ∧
      (∫ x, Real.exp (-u * x) ∂μ) - 1 + (∫ x, x ∂μ) * u =
        u ^ 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * F t := by
  intro F
  have htail_int : IntegrableOn (fun s ↦ μ.real (Ioi s)) (Ioi 0) volume :=
    PaperLib.MeasureTheory.Measure.integrableOn_Ioi_measureReal_Ioi hint_id.norm 0
  have hmean_eq : ∫ s in Ioi (0 : ℝ), μ.real (Ioi s) = ∫ x, x ∂μ :=
    PaperLib.MeasureTheory.Measure.setIntegral_Ioi_zero_measureReal_Ioi hneg hint_id.norm
  have hF_anti : AntitoneOn F (Ici 0) := fun a ha _ _ hab ↦
    setIntegral_mono_set (htail_int.mono_set (Ioi_subset_Ioi ha))
      (ae_of_all _ fun _ ↦ measureReal_nonneg) (Eventually.of_forall (Ioi_subset_Ioi hab))
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    have hcont : Continuous (fun t : ℝ ↦ (∫ x, x ∂μ) - ∫ s in (0 : ℝ)..t, μ.real (Ioi s)) :=
      continuous_const.sub (intervalIntegral.continuous_primitive
        (fun _ _ ↦ (antitone_measureReal_Ioi μ).intervalIntegrable) 0)
    refine hcont.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
    have hunion := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (htail_int.mono_set Ioc_subset_Ioi_self) (htail_int.mono_set (Ioi_subset_Ioi ht.le))
    rw [Ioc_union_Ioi_eq_Ioi ht.le, hmean_eq, ← intervalIntegral.integral_of_le ht.le] at hunion
    dsimp only [F]; linarith
  have hF_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ F t := fun _ _ ↦
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg
  have hF_int : IntegrableOn (fun t ↦ Real.exp (-u * t) * F t) (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).const_mul (∫ x, x ∂μ)).mono'
      (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hF_meas)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (hF_nonneg t ht.le), mul_comm (∫ x, x ∂μ)]
    exact mul_le_mul_of_nonneg_left (hmean_eq ▸ hF_anti le_rfl ht.le ht.le) (Real.exp_nonneg _)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let g : ℝ → ℝ → ℝ := fun t s ↦ if t < s then Real.exp (-u * t) * μ.real (Ioi s) else 0
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (ν.prod ν) := by
    rw [show Function.uncurry g =
        T.indicator (fun p ↦ Real.exp (-u * p.1) * μ.real (Ioi p.2)) by
      ext ⟨t, s⟩; by_cases h : t < s <;> simp [g, T, h]]
    exact (((continuous_const.mul continuous_fst).rexp.aestronglyMeasurable).mul
      ((antitone_measureReal_Ioi μ).measurable.comp measurable_snd).aestronglyMeasurable).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have h_sec_s (t : ℝ) : (fun s : ℝ ↦ g t s) =
      (Ioi t).indicator (fun s ↦ Real.exp (-u * t) * μ.real (Ioi s)) := by
    ext s; by_cases h : t < s <;> simp [g, h]
  have h_inner_s (t : ℝ) (ht : 0 < t) : ∫ s, g t s ∂ν = Real.exp (-u * t) * F t := by
    rw [h_sec_s t, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht.le),
      integral_const_mul]
  have h_inner_t (s : ℝ) (hs : 0 < s) :
      ∫ t, g t s ∂ν = (1 - Real.exp (-u * s)) / u * μ.real (Ioi s) := by
    rw [show (fun t : ℝ ↦ g t s) = (Iio s).indicator (fun t ↦ Real.exp (-u * t) * μ.real (Ioi s))
        by ext t; by_cases h : t < s <;> simp [g, h],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_mul_const]
    have hd : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun r : ℝ ↦ -Real.exp (-u * r) / u) (Real.exp (-u * t)) t := fun t _ ↦ by
      convert ((by simpa using (hasDerivAt_id t).const_mul (-u) :
        HasDerivAt (fun r : ℝ ↦ -u * r) (-u) t).exp.neg.div_const u) using 1
      field_simp [hu.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).rexp.intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hg_int : Integrable (Function.uncurry g) (ν.prod ν) := by
    refine (integrable_prod_iff hg_meas).mpr
      ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_,
      hF_int.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)⟩
    · dsimp only [Function.uncurry]
      rw [h_sec_s t, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht.le)]
      exact (htail_int.mono_set (Ioi_subset_Ioi ht.le)).const_mul _
    · change ‖Real.exp (-u * t) * F t‖ = ∫ s, ‖g t s‖ ∂ν
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hF_nonneg t ht.le)),
        ← h_inner_s t ht]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only [g]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
      · exact norm_zero.symm
  have hswap := integral_integral_swap hg_int
  rw [setIntegral_congr_fun measurableSet_Ioi h_inner_s,
    setIntegral_congr_fun measurableSet_Ioi h_inner_t,
    show ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-u * s)) / u * μ.real (Ioi s) =
      ((∫ s in Ioi (0 : ℝ), μ.real (Ioi s)) -
        ∫ s in Ioi (0 : ℝ), Real.exp (-u * s) * μ.real (Ioi s)) / u by
      rw [← integral_sub htail_int (integrableOn_exp_neg_mul_measureReal_Ioi μ hu),
        ← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring,
    hmean_eq, Measure.setIntegral_Ioi_exp_neg_mul_measureReal_Ioi hneg hu] at hswap
  refine ⟨hF_int, ?_⟩; rw [hswap]; field_simp [hu.ne']; ring

private lemma isEquivalent_of_setIntegral_Ioi_isEquivalent_of_antitone {L u : ℝ → ℝ}
    {c ρ : ℝ} (hL : Asymptotics.IsSlowlyVarying L) (hc : 0 < c) (hρ : 0 < ρ)
    (hanti : AntitoneOn u (Ici 0)) (hint : IntegrableOn u (Ioi 0) volume)
    (heq : (fun x ↦ ∫ t in Ioi x, u t) ~[atTop] (fun x ↦ c * x ^ (-ρ) * L x)) :
    u ~[atTop] (fun x ↦ c * ρ * x ^ (-ρ - 1) * L x) := by
  let U : ℝ → ℝ := fun x ↦ ∫ t in Ioi x, u t
  have hU_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : U a - U b = ∫ t in a..b, u t := by
    dsimp only [U]
    have hunion := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set fun t ht ↦ ha.trans_lt ht.1) (hint.mono_set (Ioi_subset_Ioi (ha.trans hab)))
    rw [Ioc_union_Ioi_eq_Ioi hab] at hunion
    rw [intervalIntegral.integral_of_le hab]; linarith
  have hU_lim : Tendsto (fun x ↦ U x / (x ^ (-ρ) * L x)) atTop (𝓝 c) := by
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).and hL.eventually_ne_zero |>.mono fun _ ⟨hx, hLx⟩ ↦
        mul_ne_zero (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hx (-ρ)).ne') hLx)).mp
      heq).const_mul c
    rw [mul_one] at h1
    exact h1.congr fun x ↦ by dsimp only [Pi.div_apply, U]; field_simp [hc.ne']
  have hdiff (s : ℝ) (hs : 0 < s) :
      Tendsto (fun x ↦ (U x - U (s * x)) / (x ^ (-ρ) * L x)) atTop (𝓝 (c * (1 - s ^ (-ρ)))) := by
    have hUs : Tendsto (fun x ↦ U (s * x) / (x ^ (-ρ) * L x)) atTop (𝓝 (c * s ^ (-ρ))) := by
      have hmul := (((hU_lim.comp (tendsto_id.const_mul_atTop hs)).mul_const (s ^ (-ρ))).mul
        (hL.tendsto_div hs))
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero,
        (tendsto_id.const_mul_atTop hs).eventually hL.eventually_ne_zero] with x hx hLx hLsx
      dsimp only [Function.comp_apply, id_eq] at hLsx ⊢
      rw [Real.mul_rpow hs.le hx.le]
      field_simp [(Real.rpow_pos_of_pos hs (-ρ)).ne',
        (Real.rpow_pos_of_pos hx (-ρ)).ne', hLx, hLsx]
    simpa only [mul_sub, mul_one, sub_div] using hU_lim.sub hUs
  have hslope : Tendsto (fun s : ℝ ↦ c * ((1 - s ^ (-ρ)) / (s - 1)))
      (𝓝[≠] (1 : ℝ)) (𝓝 (c * ρ)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ (-ρ))) ρ 1 := by
      simpa using (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -ρ) (Or.inl one_ne_zero)).fun_neg
    exact ((hasDerivAt_iff_tendsto_slope.mp hd).const_mul c).congr fun s ↦ by
      simp only [slope_def_field, Real.one_rpow, sub_neg_eq_add, neg_add_eq_sub]
  have hlim : Tendsto (fun x ↦ u x / (x ^ (-ρ - 1) * L x)) atTop (𝓝 (c * ρ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r, hr_ball, hr_Ioo⟩ := ((hslope.mono_left
      (nhdsWithin_mono 1 (s := Iio 1) fun _ ht ↦ ht.ne)).eventually
      (Metric.ball_mem_nhds _ hε) |>.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    obtain ⟨s, hs_ball, hs_gt⟩ := ((hslope.mono_left
      (nhdsWithin_mono 1 (s := Ioi 1) fun _ ht ↦ ht.ne')).eventually
      (Metric.ball_mem_nhds _ hε) |>.and self_mem_nhdsWithin).exists
    have hre : |c * ((1 - r ^ (-ρ)) / (r - 1)) - c * ρ| < ε := by
      simpa [Real.dist_eq] using hr_ball
    have hse : |c * ((1 - s ^ (-ρ)) / (s - 1)) - c * ρ| < ε := by
      simpa [Real.dist_eq] using hs_ball
    let Ar : ℝ → ℝ := fun x ↦ (U x - U (r * x)) / (x ^ (-ρ) * L x) / (r - 1)
    let Bs : ℝ → ℝ := fun x ↦ (U x - U (s * x)) / (x ^ (-ρ) * L x) / (s - 1)
    have hAr : Tendsto Ar atTop (𝓝 (c * ((1 - r ^ (-ρ)) / (r - 1)))) := by
      simpa only [mul_div_assoc] using (hdiff r hr_Ioo.1).div_const (r - 1)
    have hBs : Tendsto Bs atTop (𝓝 (c * ((1 - s ^ (-ρ)) / (s - 1)))) := by
      simpa only [mul_div_assoc] using (hdiff s (zero_lt_one.trans hs_gt)).div_const (s - 1)
    obtain ⟨X, hX⟩ := eventually_atTop.mp <| (eventually_gt_atTop (0 : ℝ)).and <| hL.1.and <|
      (hBs.eventually (Ioi_mem_nhds (by linarith [(abs_lt.mp hse).1] :
        c * ρ - ε < c * ((1 - s ^ (-ρ)) / (s - 1))))).and <|
      (hAr.eventually (Iio_mem_nhds (by linarith [(abs_lt.mp hre).2] :
        c * ((1 - r ^ (-ρ)) / (r - 1)) < c * ρ + ε)))
    refine ⟨X, fun x hx ↦ ?_⟩
    obtain ⟨hx0, hLx, hBx, hAx⟩ := hX x hx
    have hpow : x ^ (-ρ - 1) * x = x ^ (-ρ) := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_mul_cancel₀ _ hx0.ne']
    have hden : 0 < x ^ (-ρ - 1) * L x := mul_pos (Real.rpow_pos_of_pos hx0 _) hLx
    have hrx_le : r * x ≤ x := by nlinarith [hr_Ioo.2]
    have hxs_le : x ≤ s * x := by nlinarith [hs_gt]
    have hlow_int : U x - U (s * x) ≤ (s - 1) * x * u x := by
      rw [hU_sub x (s * x) hx0.le hxs_le]
      have hI := intervalIntegral.integral_mono_on hxs_le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxs_le).mpr
          (hint.mono_set fun t ht ↦ hx0.trans ht.1))
        intervalIntegrable_const fun t ht ↦ hanti hx0.le (hx0.le.trans ht.1) ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
    have hhigh_int : (1 - r) * x * u x ≤ U (r * x) - U x := by
      rw [hU_sub (r * x) x (mul_pos hr_Ioo.1 hx0).le hrx_le]
      have hI := intervalIntegral.integral_mono_on hrx_le intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrx_le).mpr
          (hint.mono_set fun t ht ↦ (mul_pos hr_Ioo.1 hx0).trans ht.1))
        fun t ht ↦ hanti ((mul_pos hr_Ioo.1 hx0).le.trans ht.1) hx0.le ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
    have hlow : Bs x ≤ u x / (x ^ (-ρ - 1) * L x) := by
      rw [show Bs x = (U x - U (s * x)) / ((s - 1) * x * (x ^ (-ρ - 1) * L x)) by
        dsimp only [Bs]; rw [← hpow]; field_simp [(sub_pos.mpr hs_gt).ne', hden.ne', hx0.ne'],
        div_le_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr hs_gt) hx0) hden) hden]
      nlinarith [mul_le_mul_of_nonneg_right hlow_int hden.le]
    have hhigh : u x / (x ^ (-ρ - 1) * L x) ≤ Ar x := by
      rw [show Ar x = (U (r * x) - U x) / ((1 - r) * x * (x ^ (-ρ - 1) * L x)) by
        dsimp only [Ar]; rw [← hpow]
        field_simp [(sub_pos.mpr hr_Ioo.2).ne', (sub_neg.mpr hr_Ioo.2).ne, hden.ne', hx0.ne']; ring,
        div_le_div_iff₀ hden (mul_pos (mul_pos (sub_pos.mpr hr_Ioo.2) hx0) hden)]
      nlinarith [mul_le_mul_of_nonneg_right hhigh_int hden.le]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact (isEquivalent_of_tendsto_div_const (mul_pos hc hρ).ne' hlim).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring)

/-- **Bingham–Doney Theorem A (Tauberian part, $\alpha \in (1, 2)$)**: if $\mu$ is a probability
measure on $[0, \infty)$ with finite mean (`Integrable id μ`), $1 < \alpha < 2$, $c > 0$,
$\ell$ is slowly varying at $+\infty$, and
$(\int \mathrm{e}^{-u x}\,\mathrm{d}\mu(x)) - 1 + (\int x\,\mathrm{d}\mu(x)) u \sim
c u^\alpha \ell(u^{-1})$ as $u \to 0^+$, then
$\mu((x, \infty)) \sim (c / (-\Gamma(1 - \alpha))) x^{-\alpha} \ell(x)$ as $x \to +\infty$. -/
theorem isEquivalent_tail_rpow_of_laplace_sub_linear {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c)
    (hint_id : Integrable id μ) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hlap : (fun u : ℝ ↦ (∫ x, Real.exp (-u * x) ∂μ) - 1 + (∫ x, x ∂μ) * u) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ c * u ^ α * ℓ u⁻¹)) :
    (fun x : ℝ ↦ μ.real (Ioi x)) ~[atTop]
      (fun x ↦ (c / (-Real.Gamma (1 - α))) * x ^ (-α) * ℓ x) := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, μ.real (Ioi s)
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα1
  have htail_int : IntegrableOn (fun s ↦ μ.real (Ioi s)) (Ioi 0) volume :=
    PaperLib.MeasureTheory.Measure.integrableOn_Ioi_measureReal_Ioi hint_id.norm 0
  have hmean_eq : ∫ s in Ioi (0 : ℝ), μ.real (Ioi s) = ∫ x, x ∂μ :=
    PaperLib.MeasureTheory.Measure.setIntegral_Ioi_zero_measureReal_Ioi hneg hint_id.norm
  have hF_anti : AntitoneOn F (Ici 0) := fun a ha _ _ hab ↦
    setIntegral_mono_set (htail_int.mono_set (Ioi_subset_Ioi ha))
      (ae_of_all _ fun _ ↦ measureReal_nonneg) (Eventually.of_forall (Ioi_subset_Ioi hab))
  have hF_loc : LocallyIntegrableOn F (Ici 0) volume := by
    have hcont : Continuous (fun t : ℝ ↦ (∫ x, x ∂μ) - ∫ s in (0 : ℝ)..t, μ.real (Ioi s)) :=
      continuous_const.sub (intervalIntegral.continuous_primitive
        (fun _ _ ↦ (antitone_measureReal_Ioi μ).intervalIntegrable) 0)
    refine hcont.continuousOn.locallyIntegrableOn measurableSet_Ici |>.congr
      ((ae_restrict_mem measurableSet_Ici).mono fun t (ht : 0 ≤ t) ↦ ?_)
    dsimp only [F]
    have hunion := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (htail_int.mono_set Ioc_subset_Ioi_self) (htail_int.mono_set (Ioi_subset_Ioi ht))
    rw [Ioc_union_Ioi_eq_Ioi ht, hmean_eq, ← intervalIntegral.integral_of_le ht] at hunion; linarith
  have hF_lap : (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * F t) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ c * u ^ (-(2 - α)) * ℓ u⁻¹) := by
    have hmul := (Asymptotics.IsEquivalent.refl (u := fun u : ℝ ↦ (u ^ 2)⁻¹)
      (l := 𝓝[>] (0 : ℝ))).mul hlap
    refine (EventuallyEq.isEquivalent ?_).trans (hmul.trans (EventuallyEq.isEquivalent ?_))
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp only [Pi.mul_apply]
      rw [(setIntegral_Ioi_exp_neg_mul_tail_integral hneg hint_id hu).2,
        inv_mul_cancel_left₀ (pow_pos hu 2).ne']
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp only [Pi.mul_apply]
      have hpow : (u ^ 2)⁻¹ * u ^ α = u ^ (-(2 - α)) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]
        congr 1; norm_num; ring
      rw [show (u ^ 2)⁻¹ * (c * u ^ α * ℓ u⁻¹) = c * ((u ^ 2)⁻¹ * u ^ α) * ℓ u⁻¹ by ring, hpow]
  have hF_prim := hℓ.isEquivalent_integral_of_isEquivalent_laplace h2α.le hc hF_loc
    (fun _ hu ↦ (setIntegral_Ioi_exp_neg_mul_tail_integral hneg hint_id hu).1)
    (fun _ _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg) hF_lap
  have hF_clean : F ~[atTop] (fun x ↦ (c / Real.Gamma (2 - α)) * x ^ (-(α - 1)) * ℓ x) :=
    (hℓ.isEquivalent_of_integral_isEquivalent_of_monotone
      (div_pos hc (Real.Gamma_pos_of_pos (by linarith))) h2α (Or.inr hF_anti) hF_loc hF_prim).trans
      (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by
        rw [Real.Gamma_add_one h2α.ne', show (2 - α) - 1 = -(α - 1) by ring]
        field_simp [h2α.ne', (Real.Gamma_pos_of_pos h2α).ne'])
  refine (isEquivalent_of_setIntegral_Ioi_isEquivalent_of_antitone hℓ
    (div_pos hc (Real.Gamma_pos_of_pos h2α)) hαm1
    ((antitone_measureReal_Ioi μ).antitoneOn _) htail_int hF_clean).trans
    (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ ?_)
  have hΓ : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    have h := Real.Gamma_add_one (s := 1 - α) (by linarith)
    rwa [show (1 - α) + 1 = 2 - α by ring] at h
  have hΓ_neg : -Real.Gamma (1 - α) ≠ 0 := fun h0 ↦ by
    have hpos := Real.Gamma_pos_of_pos h2α
    rw [hΓ, show Real.Gamma (1 - α) = 0 by linarith, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [show -(α - 1) - 1 = -α by ring, hΓ]
  field_simp [hαm1.ne', hΓ_neg, (by linarith : 1 - α ≠ 0)]; ring

end ProbabilityTheory
