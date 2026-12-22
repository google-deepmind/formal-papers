module

public import PaperLib.InformationTheory.Renyi.Divergence

import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Order Monotonicity, Limiting Regimes, and Concentration Inequalities for Rényi Divergence

Global order monotonicity of extended-order Rényi divergence $D_\alpha(\mu \Vert \nu)$ on
$[0, \infty]$, quantitative subcritical equivalence on $(0, 1)$, Rényi–Pinsker, Bretagnolle–Huber,
subcritical total-variation, and multiplicative event-concentration bounds, boundary limits at $0$,
$1$, and $\infty$, and sharpness of local supercritical finiteness at order $1$.

## Main declarations

* `renyiDiv_mono`, `renyiDiv_le_renyiDiv`, `renyiDiv_ofReal_le_mul_renyiDiv_ofReal`.
* `etvDist_sq_le_two_mul_renyiDiv`, `etvDist_div_two_sq_add_exp_neg_renyiDiv_le_one`,
  `mul_etvDist_div_two_sq_le_renyiDiv_ofReal`, `measure_rpow_le_measure_rpow_mul_hellingerIntegral`.
* `tendsto_renyiDiv_ofReal_nhdsGT_zero`, `tendsto_renyiDiv_nhdsGT_zero`,
  `tendsto_renyiDiv_ofReal_nhdsLT_one`, `tendsto_renyiDiv_nhdsLT_one`,
  `tendsto_renyiDiv_ofReal_nhdsGT_one`, `tendsto_renyiDiv_nhdsGT_one`,
  `tendsto_renyiDiv_ofReal_atTop`, `tendsto_renyiDiv_nhdsLT_top`.
* `exists_nat_klDiv_lt_top_forall_one_lt_renyiDiv_eq_top`,
  `exists_bool_renyiDiv_half_lt_renyiDiv_two`.

## References

* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace InformationTheory
section Helpers
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
private lemma ofReal_inv_mul_le_of_le_mul {c x : ℝ} {y : ℝ≥0∞} (hc : 0 < c) (h : ENNReal.ofReal x ≤
    ENNReal.ofReal c * y) : ENNReal.ofReal (c⁻¹ * x) ≤ y := by
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  exact (mul_le_mul_of_nonneg_left h zero_le).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul])

private lemma le_ofReal_inv_mul_of_mul_le {c x : ℝ} {y : ℝ≥0∞} (hc : 0 < c) (h : ENNReal.ofReal c *
    y ≤ ENNReal.ofReal x) : y ≤ ENNReal.ofReal (c⁻¹ * x) := by
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  exact (le_of_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul])).trans
      (mul_le_mul_of_nonneg_left h zero_le)

private lemma subcritical_log_le {A B : ℝ≥0∞} {c θ : ℝ} (h : A ≤ B ^ θ) (hc : 0 < c) :
    (((c * θ : ℝ) : EReal) * (-ENNReal.log B)).toENNReal ≤
      ((c : EReal) * (-ENNReal.log A)).toENNReal := by
  have hlog := EReal.neg_le_neg_iff.2 (ENNReal.log_monotone h)
  rw [ENNReal.log_rpow, ← mul_neg] at hlog
  have h1 := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 hc.le)
  rw [← mul_assoc, ← EReal.coe_mul] at h1; exact EReal.toENNReal_le_toENNReal h1

private lemma supercritical_log_le {A B : ℝ≥0∞} {c θ : ℝ} (h : A ≤ B ^ θ) (hc : 0 < c) :
    ((c : EReal) * ENNReal.log A).toENNReal ≤
      (((c * θ : ℝ) : EReal) * ENNReal.log B).toENNReal := by
  have hlog := ENNReal.log_monotone h; rw [ENNReal.log_rpow] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 hc.le)
  rw [← mul_assoc, ← EReal.coe_mul] at hmul; exact EReal.toENNReal_le_toENNReal hmul

private lemma renyiDiv_ofReal_eq_sub_one_inv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (μ ν : Measure X) :
    renyiDiv (ENNReal.ofReal α) μ ν = ((((1 - α)⁻¹ : ℝ) : EReal) * (-ENNReal.log (hellingerIntegral
    α μ ν))).toENNReal := by
  rw [renyiDiv_ofReal hα₀ hα₁.ne, show ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) by
    rw [← inv_neg, neg_sub], EReal.coe_neg, neg_mul, ← mul_neg]

private lemma renyiDiv_ofReal_eq_ofReal_of_lt_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hne0 : hellingerIntegral α μ ν ≠ 0) : renyiDiv
    (ENNReal.ofReal α) μ ν = ENNReal.ofReal ((1 - α)⁻¹ * (-Real.log (hellingerIntegral α μ
    ν).toReal)) := by
  have htop := ((hellingerIntegral_le_one (μ := μ) (ν := ν) hα₁.le).trans_lt ENNReal.one_lt_top).ne
  rw [renyiDiv_ofReal_eq_sub_one_inv hα₀ hα₁, ENNReal.log_pos_real hne0 htop, ← EReal.coe_neg, ←
    EReal.coe_mul, EReal.real_coe_toENNReal]

private lemma renyiDiv_ofReal_eq_ofReal_of_one_lt [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) (htop : hellingerIntegral α μ ν ≠ ∞) : renyiDiv (ENNReal.ofReal α) μ ν =
    ENNReal.ofReal ((α - 1)⁻¹ * Real.log (hellingerIntegral α μ ν).toReal) := by
  have hne0 := (zero_lt_one.trans_le (one_le_hellingerIntegral (μ := μ) (ν := ν) hα)).ne'
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', ENNReal.log_pos_real hne0 htop, ←
    EReal.coe_mul, EReal.real_coe_toENNReal]

private lemma renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top {α : ℝ} (hα : 1 < α) (htop :
    hellingerIntegral α μ ν = ∞) : renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', htop, ENNReal.log_top, EReal.coe_mul_top_of_pos
    (inv_pos.2 (sub_pos.2 hα)), EReal.toENNReal_top]

private lemma tilted_klFun_ineq {t α Z : ℝ} (ht : 0 ≤ t) (hα : 0 < α) (hZ : 0 < Z) : 0 ≤ (1 - α) *
    klFun t + t ^ α / Z + t * Real.log Z - (1 - α) - α * t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [klFun_zero, Real.zero_rpow hα.ne']
  · let u : ℝ := t ^ (α - 1) / Z; have hu : 0 < u := div_pos (Real.rpow_pos_of_pos ht_pos _) hZ
    have hlog : Real.log u = (α - 1) * Real.log t - Real.log Z := by
      dsimp [u]; rw [Real.log_div (Real.rpow_pos_of_pos ht_pos _).ne' hZ.ne', Real.log_rpow ht_pos]
    have htu : t * u = t ^ α / Z := by
      dsimp [u]; rw [← mul_div_assoc, ← Real.rpow_one_add' ht_pos.le (by linarith), add_sub_cancel]
    rw [klFun_apply]; nlinarith [hlog, htu, mul_nonneg ht_pos.le
      (by linarith [Real.log_le_sub_one_of_pos hu] : 0 ≤ u - 1 - Real.log u)]

private lemma lintegral_ofReal_add (ν : Measure X) {f g : X → ℝ} (hf_meas : Measurable f) (hf : ∀ x,
    0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : ∫⁻ x, ENNReal.ofReal (f x + g x) ∂ν = (∫⁻ x, ENNReal.ofReal (f x)
    ∂ν) + ∫⁻ x, ENNReal.ofReal (g x) ∂ν :=
  (lintegral_congr fun x ↦ ENNReal.ofReal_add (hf x) (hg x)).trans
    (lintegral_add_left hf_meas.ennreal_ofReal _)

private lemma lintegral_ofReal_rnDeriv_mul_const [IsProbabilityMeasure μ] [SigmaFinite ν] (hμν : μ ≪
    ν) (c : ℝ) : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal * c) ∂ν = ENNReal.ofReal c := by
  have hae : (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal * c)) =ᵐ[ν] fun x ↦ μ.rnDeriv ν x *
      ENNReal.ofReal c := by
    filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  rw [lintegral_congr_ae hae, lintegral_mul_const _ (Measure.measurable_rnDeriv μ ν),
    Measure.lintegral_rnDeriv hμν, measure_univ, one_mul]

private lemma lintegral_ofReal_rnDeriv_linear [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν
    : μ ≪ ν) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal * a
    + b) ∂ν = ENNReal.ofReal (a + b) := by
  rw [lintegral_ofReal_add ν (f := fun x ↦ (μ.rnDeriv ν x).toReal * a) (g := fun _ ↦ b)
    (by fun_prop) (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ha) (fun _ ↦ hb),
    lintegral_ofReal_rnDeriv_mul_const hμν a, lintegral_const, measure_univ, mul_one, ←
    ENNReal.ofReal_add ha hb]

private lemma lintegral_const_mul_klFun [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪
    ν) {c : ℝ} (hc : 0 ≤ c) : ∫⁻ x, ENNReal.ofReal (c * klFun (μ.rnDeriv ν x).toReal) ∂ν =
    ENNReal.ofReal c * klDiv μ ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac hμν, ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul hc

private lemma tilted_klDiv_master [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) {r
    : ℝ} (hr : 0 < r) (hZ_pos : 0 < ∫⁻ x, μ.rnDeriv ν x ^ r ∂ν) (hZ_top : ∫⁻ x, μ.rnDeriv ν x ^ r ∂ν
    ≠ ∞) : ENNReal.ofReal (max (r - 1) 0) * klDiv μ ν + ENNReal.ofReal (max (-Real.log (∫⁻ x,
    μ.rnDeriv ν x ^ r ∂ν).toReal) 0 + r + max (1 - r) 0) ≤ ENNReal.ofReal (max (1 - r) 0) * klDiv μ
    ν + ENNReal.ofReal (max (Real.log (∫⁻ x, μ.rnDeriv ν x ^ r ∂ν).toReal) 0 + max (r - 1) 0 + 1)
    := by
  let Z : ℝ≥0∞ := ∫⁻ x, μ.rnDeriv ν x ^ r ∂ν
  have hZr_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_top
  let ap := max (1 - r) 0; let am := max (r - 1) 0
  let lp := max (Real.log Z.toReal) 0; let lm := max (-Real.log Z.toReal) 0
  have hlhs : ∫⁻ x, ENNReal.ofReal (am * klFun (μ.rnDeriv ν x).toReal + ((μ.rnDeriv ν x).toReal *
      (lm + r) + ap)) ∂ν = ENNReal.ofReal am * klDiv μ ν + ENNReal.ofReal (lm + r + ap) := by
    rw [lintegral_ofReal_add ν (by fun_prop) (fun _ ↦ mul_nonneg (le_max_right _ _) (klFun_nonneg
      ENNReal.toReal_nonneg)) (fun _ ↦ add_nonneg (mul_nonneg ENNReal.toReal_nonneg (add_nonneg
      (le_max_right _ _) hr.le)) (le_max_right _ _)), lintegral_const_mul_klFun hμν (le_max_right _
      _), lintegral_ofReal_rnDeriv_linear hμν (add_nonneg (le_max_right _ _) hr.le) (le_max_right _
      _)]
  have hrpow : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ r / Z.toReal) ∂ν = 1 := by
    have hae := (Measure.rnDeriv_ne_top μ ν).mono fun x hx ↦ show
      ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ r / Z.toReal) =
        μ.rnDeriv ν x ^ r * ENNReal.ofReal Z.toReal⁻¹ by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _), ←
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le, ENNReal.ofReal_toReal hx]
    rw [lintegral_congr_ae hae,
      lintegral_mul_const _ ((Measure.measurable_rnDeriv μ ν).pow_const r),
      show Z * ENNReal.ofReal Z.toReal⁻¹ = ENNReal.ofReal Z.toReal * ENNReal.ofReal Z.toReal⁻¹ by
        rw [ENNReal.ofReal_toReal hZ_top],
      ← ENNReal.ofReal_mul hZr_pos.le, mul_inv_cancel₀ hZr_pos.ne', ENNReal.ofReal_one]
  have hrhs : ∫⁻ x, ENNReal.ofReal (ap * klFun (μ.rnDeriv ν x).toReal + (((μ.rnDeriv ν x).toReal *
      lp + am) + (μ.rnDeriv ν x).toReal ^ r / Z.toReal)) ∂ν = ENNReal.ofReal ap * klDiv μ ν +
      ENNReal.ofReal (lp + am + 1) := by
    rw [lintegral_ofReal_add ν (by fun_prop) (fun _ ↦ mul_nonneg (le_max_right _ _) (klFun_nonneg
      ENNReal.toReal_nonneg)) (fun _ ↦ add_nonneg (add_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (le_max_right _ _)) (le_max_right _ _)) (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      hZr_pos.le)), lintegral_ofReal_add ν (by fun_prop) (fun _ ↦ add_nonneg (mul_nonneg
      ENNReal.toReal_nonneg (le_max_right _ _)) (le_max_right _ _)) (fun _ ↦ div_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) hZr_pos.le), lintegral_const_mul_klFun hμν
      (le_max_right _ _), lintegral_ofReal_rnDeriv_linear hμν (le_max_right _ _) (le_max_right _ _),
      hrpow, add_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _)
      (le_max_right _ _)) zero_le_one, ← add_assoc]
  refine hlhs.symm.trans_le ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq hrhs)
  have ha_diff : ap - am = 1 - r := by
    simpa only [ap, am, posPart_def, negPart_def, neg_sub] using posPart_sub_negPart (1 - r)
  have hl_diff : lp - lm = Real.log Z.toReal := posPart_sub_negPart (Real.log Z.toReal)
  have h1 := congrArg (· * klFun (μ.rnDeriv ν x).toReal) ha_diff
  have h2 := congrArg ((μ.rnDeriv ν x).toReal * ·) hl_diff
  linarith [tilted_klFun_ineq ENNReal.toReal_nonneg hr hZr_pos (t := (μ.rnDeriv ν x).toReal), h1,
    h2, ha_diff]

private lemma tendsto_renyiDiv_of_tendsto_ofReal {l : Filter ℝ≥0∞} {l' : Filter ℝ} {L : ℝ≥0∞} (hlim
    : Tendsto (fun r : ℝ ↦ renyiDiv (ENNReal.ofReal r) μ ν) l' (nhds L)) (htr : Tendsto
    ENNReal.toReal l l') (hfin : ∀ᶠ α in l, α ≠ ∞) : Tendsto (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) l (nhds
    L) :=
  (hlim.comp htr).congr' (hfin.mono fun α hα ↦ by
    dsimp only [Function.comp_apply]; rw [ENNReal.ofReal_toReal hα])

private lemma tendsto_renyiDiv_nhdsGT_of_ofReal {a b L : ℝ≥0∞} (hab : a < b) (hb : b ≠ ∞) (hlim :
    Tendsto (fun r : ℝ ↦ renyiDiv (ENNReal.ofReal r) μ ν) (nhdsWithin a.toReal (Set.Ioi a.toReal))
    (nhds L)) : Tendsto (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) (nhdsWithin a (Set.Ioi a)) (nhds L) := by
  have ha := (hab.trans (lt_top_iff_ne_top.2 hb)).ne
  have htr := (ENNReal.continuousAt_toReal ha).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi
    a))
  refine tendsto_renyiDiv_of_tendsto_ofReal hlim
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htr ?_) ?_
  · filter_upwards [Ioo_mem_nhdsGT hab] with α ⟨h1, h2⟩
    exact (ENNReal.toReal_lt_toReal ha (h2.trans (lt_top_iff_ne_top.2 hb)).ne).2 h1
  · filter_upwards [Ioo_mem_nhdsGT hab] with α ⟨_, h2⟩
    exact (h2.trans (lt_top_iff_ne_top.2 hb)).ne

private lemma lintegral_rnDeriv_rpow_interp [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : 0 < 1 - θ) :
    ∫⁻ x, μ.rnDeriv ν x ^ (θ * r + (1 - θ)) ∂ν ≤ (∫⁻ x, μ.rnDeriv ν x ^ r ∂ν) ^ θ := by
  have hae : (fun x ↦ μ.rnDeriv ν x ^ (θ * r + (1 - θ))) =ᵐ[ν] fun x ↦ (μ.rnDeriv ν x ^ r) ^ θ *
      μ.rnDeriv ν x ^ (1 - θ) := (Measure.rnDeriv_ne_top μ ν).mono fun x hx ↦ by
      dsimp; rcases eq_or_ne (μ.rnDeriv ν x) 0 with hx0 | hx0
      · simp [hx0, ENNReal.zero_rpow_of_pos (add_pos (mul_pos hθ₀ hr) hθ₁), ENNReal.zero_rpow_of_pos
          hr, ENNReal.zero_rpow_of_pos hθ₀]
      · rw [← ENNReal.rpow_mul, mul_comm r θ, ← ENNReal.rpow_add _ _ hx0 hx]
  have hf_le : (∫⁻ x, μ.rnDeriv ν x ∂ν) ^ (1 - θ) ≤ 1 := (ENNReal.rpow_le_rpow
    (Measure.lintegral_rnDeriv_le.trans_eq measure_univ) hθ₁.le).trans_eq (ENNReal.one_rpow _)
  exact (lintegral_congr_ae hae).trans_le <| (ENNReal.lintegral_mul_norm_pow_le
    ((Measure.measurable_rnDeriv μ ν).pow_const r).aemeasurable (Measure.measurable_rnDeriv μ
    ν).aemeasurable hθ₀.le hθ₁.le (add_sub_cancel θ 1)).trans ((mul_le_mul_of_nonneg_left hf_le
    zero_le).trans_eq (mul_one _))

private lemma renyiDiv_ofReal_mono_Ioo [IsProbabilityMeasure μ] {α β : ℝ} (hα₀ : 0 < α)
    (hαβ : α < β) (hβ₁ : β < 1) :
    renyiDiv (ENNReal.ofReal α) μ ν ≤ renyiDiv (ENNReal.ofReal β) μ ν := by
  have hβ₀ := hα₀.trans hαβ; have h1α := sub_pos.2 (hαβ.trans hβ₁); have h1β := sub_pos.2 hβ₁
  let θ : ℝ := (1 - β) / (1 - α); have hθ₀ : 0 < θ := div_pos h1β h1α
  have hholder : hellingerIntegral β μ ν ≤ hellingerIntegral α μ ν ^ θ := by
    rw [hellingerIntegral_of_pos_of_le_one hβ₀ hβ₁.le,
      hellingerIntegral_of_pos_of_le_one hα₀ (hαβ.trans hβ₁).le,
      show β = θ * α + (1 - θ) by dsimp [θ]; field_simp [h1α.ne']; ring]
    exact lintegral_rnDeriv_rpow_interp hα₀ hθ₀ (sub_pos.2 ((div_lt_one h1α).2 (by linarith)))
  rw [renyiDiv_ofReal_eq_sub_one_inv hα₀ (hαβ.trans hβ₁), renyiDiv_ofReal_eq_sub_one_inv hβ₀ hβ₁]
  simpa [show (1 - β)⁻¹ * θ = (1 - α)⁻¹ by dsimp [θ]; field_simp [h1α.ne', h1β.ne']] using
    subcritical_log_le hholder (inv_pos.2 h1β)

private lemma renyiDiv_ofReal_mono_Ioi [IsProbabilityMeasure μ] {α β : ℝ} (hα : 1 < α)
    (hαβ : α < β) : renyiDiv
    (ENNReal.ofReal α) μ ν ≤ renyiDiv (ENNReal.ofReal β) μ ν := by
  have hβ := hα.trans hαβ; have ha_sub := sub_pos.2 hα; have hb_sub := sub_pos.2 hβ
  by_cases hμν : μ ≪ ν; swap
  · rw [renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top hβ (hellingerIntegral_of_one_lt_of_not_ac
      hβ hμν)]; exact le_top
  let θ : ℝ := (α - 1) / (β - 1); have hθ₀ : 0 < θ := div_pos ha_sub hb_sub
  have hholder : hellingerIntegral α μ ν ≤ hellingerIntegral β μ ν ^ θ := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hμν, hellingerIntegral_of_one_lt_of_ac hβ hμν,
      show α = θ * β + (1 - θ) by dsimp [θ]; field_simp [hb_sub.ne']; ring]
    exact lintegral_rnDeriv_rpow_interp (zero_lt_one.trans hβ) hθ₀ (sub_pos.2 ((div_lt_one hb_sub).2
      (by linarith)))
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', renyiDiv_ofReal (zero_lt_one.trans hβ) hβ.ne']
  exact (supercritical_log_le hholder (inv_pos.2 ha_sub)).trans_eq
    (by rw [show (α - 1)⁻¹ * θ = (β - 1)⁻¹ by dsimp [θ]; field_simp [ha_sub.ne', hb_sub.ne']])
end Helpers
/-! ### Zero-order limit and global monotonicity in order -/
section ZeroLimitAndMonotonicity
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
/-- Zero-order limit $\lim_{\alpha \downarrow 0} D_\alpha(\mu \Vert \nu) = D_0(\mu \Vert \nu)$. -/
theorem tendsto_renyiDiv_ofReal_nhdsGT_zero : Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) μ ν)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (renyiDiv 0 μ ν)) := by
  rcases eq_or_ne (hellingerIntegral 0 μ ν) 0 with h0 | h0
  · have hsing : μ ⟂ₘ ν := (hellingerIntegral_eq_zero_iff le_rfl zero_le_one).1 h0
    rw [(renyiDiv_eq_top_iff_mutuallySingular zero_lt_one).2 hsing]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    exact ((renyiDiv_eq_top_iff_mutuallySingular (ENNReal.ofReal_lt_one.2 hα.2)).2 hsing).symm
  · have htop0 := ((hellingerIntegral_le_one (μ := μ) (ν := ν) zero_le_one).trans_lt
      ENNReal.one_lt_top).ne
    have hpos0 := ENNReal.toReal_pos h0 htop0
    have hH : Tendsto (fun α : ℝ ↦ hellingerIntegral α μ ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds
        (hellingerIntegral 0 μ ν)) := by
      let S : Set X := {x | 0 < μ.rnDeriv ν x}
      have hS := measurableSet_lt (f := fun _ : X ↦ (0 : ℝ≥0∞)) measurable_const
        (Measure.measurable_rnDeriv μ ν)
      have hdom : ∫⁻ x, (1 + μ.rnDeriv ν x) ∂ν ≠ ∞ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
        exact ((add_le_add le_rfl (Measure.lintegral_rnDeriv_le.trans_eq measure_univ)).trans_lt
          (by norm_num)).ne
      rw [hellingerIntegral_zero, ← one_mul (ν S), ← Measure.restrict_apply_univ,
        ← lintegral_const (1 : ℝ≥0∞), ← lintegral_indicator hS]
      have hmeas : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), Measurable (fun x ↦ μ.rnDeriv ν x ^ α) :=
        Eventually.of_forall fun α ↦ (Measure.measurable_rnDeriv μ ν).pow_const α
      refine (tendsto_lintegral_filter_of_dominated_convergence (fun x ↦ 1 + μ.rnDeriv ν x)
        hmeas ?_ hdom ?_).congr' ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα₀, hα₁⟩
        exact Eventually.of_forall fun x ↦ by
          rcases le_or_gt (μ.rnDeriv ν x) 1 with hz | hz
          · exact ((ENNReal.rpow_le_rpow hz hα₀.le).trans_eq (ENNReal.one_rpow _)).trans le_self_add
          · exact ((ENNReal.rpow_le_rpow_of_exponent_le hz.le hα₁.le).trans_eq (ENNReal.rpow_one
              _)).trans le_add_self
      · filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx
        rcases eq_or_ne (μ.rnDeriv ν x) 0 with hx0 | hx0
        · rw [indicator_of_notMem (by simp [hx0])]; refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with α hα
          simp [hx0, ENNReal.zero_rpow_of_pos (mem_Ioi.1 hα)]
        · rw [indicator_of_mem (pos_iff_ne_zero.2 hx0)]; have hxr := ENNReal.toReal_pos hx0 hx
          have hcont : Continuous (fun α : ℝ ↦ μ.rnDeriv ν x ^ α) := by
            rw [show (fun α : ℝ ↦ μ.rnDeriv ν x ^ α) = fun α ↦
              ENNReal.ofReal (Real.exp (Real.log (μ.rnDeriv ν x).toReal * α)) by
                ext α; rw [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_rpow_of_pos hxr,
                  ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.rpow_def_of_pos hxr]]
            exact ENNReal.continuous_ofReal.comp (by fun_prop)
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
        exact (hellingerIntegral_of_pos_of_le_one hα.1 hα.2.le μ ν).symm
    rw [renyiDiv_zero, ENNReal.log_pos_real h0 htop0, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    have h1 : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (((continuous_const.sub continuous_id : Continuous fun α : ℝ ↦ 1 - α).tendsto
        0).inv₀ (by norm_num)).mono_left nhdsWithin_le_nhds
    have hlim_real : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * (-Real.log (hellingerIntegral α μ ν).toReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log (hellingerIntegral 0 μ ν).toReal)) := by
      simpa using h1.mul (((Real.continuousAt_log hpos0.ne').tendsto.comp
        ((ENNReal.continuousAt_toReal htop0).tendsto.comp hH)).neg)
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hlim_real).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hH.eventually (isOpen_ne.mem_nhds h0)] with α ⟨hα₀,
      hα₁⟩ hα_ne0
    exact (renyiDiv_ofReal_eq_ofReal_of_lt_one hα₀ hα₁ hα_ne0).symm

/-- **Zero-order right-continuity** of `α ↦ renyiDiv α μ ν` along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem tendsto_renyiDiv_nhdsGT_zero : Tendsto (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) (nhdsWithin 0
    (Set.Ioi 0)) (nhds (renyiDiv 0 μ ν)) :=
  tendsto_renyiDiv_nhdsGT_of_ofReal (zero_lt_one : (0 : ℝ≥0∞) < 1) ENNReal.one_ne_top
    (by simpa using tendsto_renyiDiv_ofReal_nhdsGT_zero)

private lemma renyiDiv_zero_le_ofReal {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) : renyiDiv 0 μ ν ≤
    renyiDiv (ENNReal.ofReal β) μ ν :=
  le_of_tendsto tendsto_renyiDiv_ofReal_nhdsGT_zero
    (by filter_upwards [Ioo_mem_nhdsGT hβ₀] with α hα; exact renyiDiv_ofReal_mono_Ioo hα.1 hα.2 hβ₁)

private lemma renyiDiv_ofReal_le_klDiv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : renyiDiv
    (ENNReal.ofReal α) μ ν ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [klDiv_of_not_ac hμν]; exact le_top
  have hc := sub_pos.2 hα₁; have hH_le := hellingerIntegral_le_one (μ := μ) (ν := ν) hα₁.le
  have hH_ne0 : hellingerIntegral α μ ν ≠ 0 := fun h0 ↦ by
    obtain ⟨S, _, hμS, hνSc⟩ := (hellingerIntegral_eq_zero_iff hα₀.le hα₁.le).1 h0
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans (union_compl_self S ▸ measure_union_null
      hμS (hμν hνSc)))
  let Z : ℝ≥0∞ := ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν
  have hZ_eq : hellingerIntegral α μ ν = Z := hellingerIntegral_of_pos_of_le_one hα₀ hα₁.le μ ν
  have hZ_pos : 0 < Z := pos_iff_ne_zero.2 (hZ_eq ▸ hH_ne0)
  have hZ_top : Z ≠ ∞ := hZ_eq ▸ (hH_le.trans_lt ENNReal.one_lt_top).ne
  have hlog_np := Real.log_nonpos (ENNReal.toReal_pos hZ_pos.ne' hZ_top).le
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hZ_eq ▸ hH_le))
  have hm := tilted_klDiv_master hμν hα₀ hZ_pos hZ_top
  rw [max_eq_right (sub_neg.2 hα₁).le, max_eq_left hc.le, max_eq_left (neg_nonneg.2 hlog_np),
    max_eq_right hlog_np, ENNReal.ofReal_zero, zero_mul, zero_add, add_assoc, add_sub_cancel,
    ENNReal.ofReal_add (neg_nonneg.2 hlog_np) zero_le_one, zero_add, zero_add,
    ENNReal.ofReal_one] at hm; rw [renyiDiv_ofReal_eq_ofReal_of_lt_one hα₀ hα₁ hH_ne0, hZ_eq]
  exact ofReal_inv_mul_le_of_le_mul hc ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hm)

private lemma klDiv_le_renyiDiv_ofReal {β : ℝ} (hβ : 1 < β) : klDiv μ ν ≤ renyiDiv (ENNReal.ofReal
    β) μ ν := by
  have hc := sub_pos.2 hβ; by_cases hμν : μ ≪ ν; swap
  · rw [renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top hβ (hellingerIntegral_of_one_lt_of_not_ac
      hβ hμν)]; exact le_top
  let Z : ℝ≥0∞ := ∫⁻ x, μ.rnDeriv ν x ^ β ∂ν
  have hZ_eq : hellingerIntegral β μ ν = Z := hellingerIntegral_of_one_lt_of_ac hβ hμν
  by_cases hZ_top : Z = ∞
  · rw [renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top hβ (hZ_eq.trans hZ_top)]; exact le_top
  have hZ_ge1 : 1 ≤ Z := hZ_eq ▸ one_le_hellingerIntegral hβ
  have hlog_nn := Real.log_nonneg (by simpa using ENNReal.toReal_mono hZ_top hZ_ge1)
  have hm := tilted_klDiv_master hμν (zero_lt_one.trans hβ) (zero_lt_one.trans_le hZ_ge1) hZ_top
  rw [max_eq_left hc.le, max_eq_right (sub_neg.2 hβ).le, max_eq_right (neg_nonpos.2 hlog_nn),
    max_eq_left hlog_nn, ENNReal.ofReal_zero, zero_mul, zero_add, zero_add, add_zero, add_assoc,
    sub_add_cancel, ENNReal.ofReal_add hlog_nn (zero_lt_one.trans hβ).le] at hm
  rw [renyiDiv_ofReal_eq_ofReal_of_one_lt hβ (hZ_eq ▸ hZ_top), hZ_eq]
  exact le_ofReal_inv_mul_of_mul_le hc ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hm)

private lemma renyiDiv_ofReal_le_maxDiv {α : ℝ} (hα : 1 < α) : renyiDiv (ENNReal.ofReal α) μ ν ≤
    maxDiv μ ν := by
  by_cases hc : maxDiv μ ν = ∞
  · rw [hc]; exact le_top
  have hμν : μ ≪ ν := by by_contra hnot; exact hc (maxDiv_of_not_ac hnot)
  let M : ℝ≥0∞ := EReal.exp (maxDiv μ ν : EReal); have hdom := (maxDiv_le_iff hc).1 le_rfl
  have hae : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ M := ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv μ ν) fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans ((hdom
    s).trans_eq (by simp [M, _root_.smul_apply, smul_eq_mul]))
  have hα₀ := zero_lt_one.trans hα; have hsub := sub_pos.2 hα
  have hH_le : hellingerIntegral α μ ν ≤ M ^ (α - 1) := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hμν]
    have hae_pow : ∀ᵐ x ∂ν, μ.rnDeriv ν x ^ α ≤ M ^ (α - 1) * μ.rnDeriv ν x := by
      filter_upwards [hae, Measure.rnDeriv_ne_top μ ν] with x hx ht
      rcases eq_or_ne (μ.rnDeriv ν x) 0 with hx0 | hx0
      · simp [hx0, ENNReal.zero_rpow_of_pos hα₀]
      · nth_rw 1 [show α = (α - 1) + 1 by ring]; rw [ENNReal.rpow_add _ _ hx0 ht, ENNReal.rpow_one]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx hsub.le) zero_le
    exact (lintegral_mono_ae hae_pow).trans_eq (by
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv μ ν), Measure.lintegral_rnDeriv hμν,
        measure_univ, mul_one])
  rw [renyiDiv_ofReal hα₀ hα.ne']; exact (supercritical_log_le hH_le (inv_pos.2 hsub)).trans_eq
    (by rw [inv_mul_cancel₀ hsub.ne', EReal.coe_one, one_mul, EReal.log_exp, EReal.toENNReal_coe])

/-- **Global order monotonicity**: $\alpha \mapsto D_\alpha(\mu \Vert \nu)$ is monotone. -/
theorem renyiDiv_mono : Monotone (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) := by
  intro α β hαβ; dsimp only; rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact le_rfl
  have h1_le : ∀ γ : ℝ≥0∞, 1 ≤ γ → klDiv μ ν ≤ renyiDiv γ μ ν := fun γ hγ ↦ by
    rcases eq_or_lt_of_le hγ with rfl | hγ1
    · simp
    · by_cases hγtop : γ = ∞
      · rw [hγtop, renyiDiv_top]; exact (klDiv_le_renyiDiv_ofReal one_lt_two).trans
          (renyiDiv_ofReal_le_maxDiv one_lt_two)
      · rw [← ENNReal.ofReal_toReal hγtop]; exact klDiv_le_renyiDiv_ofReal
          (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hγtop).2 hγ1)
  by_cases hα₀ : α = 0
  · subst hα₀; rcases lt_or_ge β 1 with hβ₁ | hβ₁
    · have hβtop := (hβ₁.trans ENNReal.one_lt_top).ne
      simpa [ENNReal.ofReal_toReal hβtop] using renyiDiv_zero_le_ofReal (ENNReal.toReal_pos hlt.ne'
        hβtop) (by simpa using (ENNReal.toReal_lt_toReal hβtop ENNReal.one_ne_top).2 hβ₁)
    · exact (renyiDiv_zero_le_ofReal (β := 1 / 2) (by norm_num) (by norm_num)).trans
        ((renyiDiv_ofReal_le_klDiv (by norm_num) (by norm_num)).trans (h1_le β hβ₁))
  have hαtop := (hlt.trans_le le_top).ne; rcases lt_trichotomy α 1 with hα₁ | rfl | hα₁
  · have hα_pos := ENNReal.toReal_pos hα₀ hαtop
    have hα_lt1 : α.toReal < 1 :=
      ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal hαtop ENNReal.one_ne_top).2 hα₁
    rcases lt_or_ge β 1 with hβ₁ | hβ₁
    · have hβtop := (hβ₁.trans ENNReal.one_lt_top).ne
      simpa [ENNReal.ofReal_toReal hαtop, ENNReal.ofReal_toReal hβtop] using
        renyiDiv_ofReal_mono_Ioo hα_pos ((ENNReal.toReal_lt_toReal hαtop hβtop).2 hlt)
        (by simpa using (ENNReal.toReal_lt_toReal hβtop ENNReal.one_ne_top).2 hβ₁)
    · exact (by simpa [ENNReal.ofReal_toReal hαtop] using
        renyiDiv_ofReal_le_klDiv hα_pos hα_lt1 : renyiDiv α μ ν ≤ klDiv μ ν).trans (h1_le β hβ₁)
  · rw [renyiDiv_one]; exact h1_le β hlt.le
  · have hg : 1 < α.toReal :=
      ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hαtop).2 hα₁
    by_cases hβtop : β = ∞
    · rw [hβtop, renyiDiv_top, ← ENNReal.ofReal_toReal hαtop]; exact renyiDiv_ofReal_le_maxDiv hg
    · simpa [ENNReal.ofReal_toReal hαtop, ENNReal.ofReal_toReal hβtop] using
        renyiDiv_ofReal_mono_Ioi hg ((ENNReal.toReal_lt_toReal hαtop hβtop).2 hlt)

/-- Order monotonicity $D_\alpha(\mu \Vert \nu) \le D_\beta(\mu \Vert \nu)$ ($\alpha \le \beta$). -/
theorem renyiDiv_le_renyiDiv {α β : ℝ≥0∞} (hαβ : α ≤ β) : renyiDiv α μ ν ≤ renyiDiv β μ ν :=
  renyiDiv_mono hαβ

/-- **Subcritical mutual equivalence**: for $0 < \alpha \le \beta < 1$,
$D_\beta(\mu \Vert \nu) \le \frac{\beta(1 - \alpha)}{\alpha(1 - \beta)} D_\alpha(\mu \Vert \nu)$. -/
theorem renyiDiv_ofReal_le_mul_renyiDiv_ofReal {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    renyiDiv (ENNReal.ofReal β) μ ν ≤ ENNReal.ofReal (β * (1 - α) / (α * (1 - β))) * renyiDiv
    (ENNReal.ofReal α) μ ν := by
  have hβ₀ := hα.trans_le hαβ; have h1α := sub_pos.2 (hαβ.trans_lt hβ); have h1β := sub_pos.2 hβ
  have hmono : renyiDiv (ENNReal.ofReal (1 - β)) ν μ ≤ renyiDiv (ENNReal.ofReal (1 - α)) ν μ :=
    renyiDiv_mono (ENNReal.ofReal_le_ofReal (sub_le_sub_left hαβ 1))
  have hmul : ENNReal.ofReal (1 - β) * renyiDiv (ENNReal.ofReal β) μ ν ≤ ENNReal.ofReal (β * (1 - α)
      / α) * renyiDiv (ENNReal.ofReal α) μ ν := by
    rw [mul_renyiDiv_one_sub hβ₀ hβ, show β * (1 - α) / α = (β / α) * (1 - α) by ring,
      ENNReal.ofReal_mul (div_nonneg hβ₀.le hα.le), mul_assoc,
      mul_renyiDiv_one_sub hα (hαβ.trans_lt hβ), ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hβ₀.le hα.le), div_mul_cancel₀ _ hα.ne']
    exact mul_le_mul_of_nonneg_left hmono zero_le
  rw [show β * (1 - α) / (α * (1 - β)) = (1 - β)⁻¹ * (β * (1 - α) / α) by
    field_simp [hα.ne', h1β.ne'], ENNReal.ofReal_mul (inv_nonneg.2 h1β.le), mul_assoc]
  exact (le_of_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 h1β.le),
    inv_mul_cancel₀ h1β.ne', ENNReal.ofReal_one, one_mul])).trans
      (mul_le_mul_of_nonneg_left hmul zero_le)
end ZeroLimitAndMonotonicity
/-! ### Total-variation and event-concentration bounds -/
section PinskerBounds
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
/-- **Rényi–Pinsker inequality**: $\mathrm{etvDist}(\mu, \nu)^2 \le 2 D_\alpha(\mu \Vert \nu)$. -/
theorem etvDist_sq_le_two_mul_renyiDiv {α : ℝ≥0∞} (h : 1 ≤ α) :
    etvDist μ ν ^ 2 ≤ 2 * renyiDiv α μ ν := TauCeti.etvDist_sq_le_two_mul_klDiv.trans
  (by rw [← renyiDiv_one]; exact mul_le_mul_of_nonneg_left (renyiDiv_mono h) zero_le)

/-- Bretagnolle–Huber: $(\mathrm{etvDist}(\mu, \nu)/2)^2 + \exp(-D_\alpha(\mu \Vert \nu)) \le 1$. -/
theorem etvDist_div_two_sq_add_exp_neg_renyiDiv_le_one {α : ℝ≥0∞} (hα : 1 / 2 ≤ α) : (etvDist μ ν /
    2) ^ 2 + EReal.exp (-(renyiDiv α μ ν : EReal)) ≤ 1 := by
  let a := ehellingerAffinity μ ν
  have ha_le := (ehellingerAffinity_def μ ν).trans_le (hellingerIntegral_le_one (by norm_num))
  have hexp_half : EReal.exp (-(renyiDiv (1 / 2) μ ν : EReal)) = a ^ 2 := by
    have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) (α := 1 / 2) (by simp) (by norm_num) (by simp)
    rw [show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, ← ehellingerAffinity_def,
      show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, EReal.coe_neg, neg_mul, ← mul_neg] at hexp
    change _ = ehellingerAffinity μ ν ^ 2
    rw [← ENNReal.rpow_two, ← hexp, ← ENNReal.exp_log (EReal.exp _ ^ (2 : ℝ)), ENNReal.log_rpow,
      EReal.log_exp, ← mul_assoc, ← EReal.coe_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, EReal.coe_one, one_mul]
  have htv_le : (etvDist μ ν / 2) ^ 2 ≤ 1 - a ^ 2 := by
    calc (etvDist μ ν / 2) ^ 2 = etvDist μ ν ^ 2 * 4⁻¹ := by
          rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]; norm_num
      _ ≤ (4 * (1 - a ^ 2)) * 4⁻¹ := mul_le_mul_of_nonneg_right
          (etvDist_sq_le_four_mul_one_sub_ehellingerAffinity_sq (μ := μ) (ν := ν)) zero_le
      _ = 1 - a ^ 2 := by rw [mul_comm 4, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  have hexp_le : EReal.exp (-(renyiDiv α μ ν : EReal)) ≤ a ^ 2 := hexp_half ▸ EReal.exp_monotone
    (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (renyiDiv_mono hα)))
  exact (add_le_add htv_le hexp_le).trans_eq (tsub_add_cancel_of_le ((pow_le_pow_left ha_le
    2).trans_eq (one_pow 2)))

/-- Subcritical bound ($0 < \alpha \le \frac{1}{2}$):
$\frac{\alpha}{1 - \alpha} (\mathrm{etvDist}(\mu, \nu) / 2)^2 \le D_\alpha(\mu \Vert \nu)$. -/
theorem mul_etvDist_div_two_sq_le_renyiDiv_ofReal {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) :
    ENNReal.ofReal (α / (1 - α)) * (etvDist μ ν / 2) ^ 2 ≤ renyiDiv (ENNReal.ofReal α) μ ν := by
  have h1α : 0 < 1 - α := by linarith
  have hbh := etvDist_div_two_sq_add_exp_neg_renyiDiv_le_one (μ := μ) (ν := ν) (le_rfl : (1 / 2 :
    ℝ≥0∞) ≤ 1 / 2)
  have h1_sub_exp : ∀ d : ℝ≥0∞, 1 - EReal.exp (-(d : EReal)) ≤ d := fun d ↦ by
    by_cases hd : d = ∞
    · rw [hd]; exact le_top
    · rw [← ENNReal.ofReal_toReal hd, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ←
        EReal.coe_neg, EReal.exp_coe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos
        _).le]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-d.toReal)])
  have htv_le_half : (etvDist μ ν / 2) ^ 2 ≤ renyiDiv (1 / 2) μ ν := (ENNReal.le_sub_of_add_le_right
    (((le_add_self.trans hbh).trans_lt ENNReal.one_lt_top).ne) hbh).trans (h1_sub_exp _)
  have hsub := renyiDiv_ofReal_le_mul_renyiDiv_ofReal (μ := μ) (ν := ν) hα₀ hα₁ (by norm_num)
  rw [show ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
    show (1 / 2 : ℝ) * (1 - α) / (α * (1 - 1 / 2)) = (1 - α) / α by
      field_simp [hα₀.ne']; ring] at hsub
  exact (mul_le_mul_of_nonneg_left (htv_le_half.trans hsub) zero_le).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hα₀.le h1α.le), div_mul_div_cancel₀ h1α.ne',
      div_self hα₀.ne', ENNReal.ofReal_one, one_mul])
end PinskerBounds
section EventConcentration
variable {X : Type*} [MeasurableSpace X]
/-- Event concentration ($\mu \ll \nu$, $\alpha > 1$):
$\mu(A)^\alpha \le \nu(A)^{\alpha - 1} H_\alpha(\mu \Vert \nu)$. -/
theorem measure_rpow_le_measure_rpow_mul_hellingerIntegral {μ ν : Measure X} [SigmaFinite μ]
    [IsFiniteMeasure ν] {α : ℝ} (hα : 1 < α) (hμν : μ ≪ ν) {A : Set X} (hA : MeasurableSet A) : μ A
    ^ α ≤ ν A ^ (α - 1) * hellingerIntegral α μ ν := by
  have hα₀ := zero_lt_one.trans hα; rcases eq_or_ne (ν A) 0 with hν0 | hν0
  · rw [hμν hν0, hν0, ENNReal.zero_rpow_of_pos hα₀, ENNReal.zero_rpow_of_pos (sub_pos.2 hα),
      zero_mul]
  rw [hellingerIntegral_of_one_lt_of_ac hα hμν]
  have h_holder : μ A ≤ (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) ^ α⁻¹ * ν A ^ (1 - α⁻¹) := by
    have h1α := sub_pos.2 (inv_lt_one_of_one_lt₀ hα)
    rw [← Measure.setLIntegral_rnDeriv' hμν hA, ← lintegral_indicator hA,
      lintegral_congr fun x ↦ show A.indicator (μ.rnDeriv ν) x =
        (A.indicator (μ.rnDeriv ν) x ^ α) ^ α⁻¹ *
          (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^ (1 - α⁻¹) by
          by_cases hx : x ∈ A
          · simp [hx, ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne']
          · simp [hx, ENNReal.zero_rpow_of_pos hα₀, ENNReal.zero_rpow_of_pos (inv_pos.2 hα₀),
              ENNReal.zero_rpow_of_pos h1α]]
    have hind_le : ∫⁻ x, A.indicator (μ.rnDeriv ν) x ^ α ∂ν ≤ ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν :=
      lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (indicator_le_self A (μ.rnDeriv ν) x) hα₀.le
    refine (ENNReal.lintegral_mul_norm_pow_le (((Measure.measurable_rnDeriv μ ν).indicator
      hA).pow_const α).aemeasurable ((measurable_const : Measurable (fun _ : X ↦ (1 :
      ℝ≥0∞))).indicator hA).aemeasurable (inv_nonneg.2 hα₀.le) h1α.le (add_sub_cancel α⁻¹ 1)).trans
      ?_
    rw [lintegral_indicator hA]; simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hind_le (inv_nonneg.2 hα₀.le)) zero_le
  refine (ENNReal.rpow_le_rpow h_holder hα₀.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀
    hα₀.ne', ENNReal.rpow_one, mul_comm]; congr 2; field_simp [hα₀.ne']
end EventConcentration
/-! ### Boundary order limits at $1$ and $\infty$ -/
section OrderLimits
private noncomputable def secantKL (α t : ℝ) : ℝ := (t ^ α - t) / (α - 1) + 1 - t

private lemma secantKL_mono {t α β : ℝ} (ht : 0 ≤ t) (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hβ₁ : β ≠ 1) (hαβ
    : α ≤ β) : secantKL α t ≤ secantKL β t := by
  have hβ₀ := hα₀.trans_le hαβ; rcases ht.eq_or_lt with rfl | ht_pos
  · simp [secantKL, Real.zero_rpow hα₀.ne', Real.zero_rpow hβ₀.ne']
  · have hconv : ConvexOn ℝ univ (fun u : ℝ ↦ t ^ u) := by
      rw [show (fun u : ℝ ↦ t ^ u) = Real.exp ∘ (LinearMap.mulRight ℝ (Real.log t)) by
        ext u; simp [Real.rpow_def_of_pos ht_pos, mul_comm]]
      exact convexOn_exp.comp_linearMap _
    have hsec := hconv.secant_mono (mem_univ 1) (mem_univ α) (mem_univ β) hα₁ hβ₁ hαβ
    simp only [Real.rpow_one] at hsec; dsimp [secantKL]; linarith

private lemma secantKL_nonneg {t α : ℝ} (ht : 0 ≤ t) (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    0 ≤ secantKL α t := by
  have hlt : ∀ {s : ℝ}, 0 < s → s < 1 → 0 ≤ secantKL s t := fun {s} hs0 hs1 ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hs0.le (sub_pos.2 hs1).le ht zero_le_one
      (add_sub_cancel s 1)
    rw [show secantKL s t = (s * t + (1 - s) - t ^ s) / (1 - s) by
      dsimp [secantKL]; field_simp [(sub_ne_zero.2 hs1.ne), (sub_pos.2 hs1).ne']; ring]
    exact div_nonneg (sub_nonneg.2 (by simpa using hgm)) (sub_pos.2 hs1).le
  rcases hα₁.lt_or_gt with h1 | h1
  · exact hlt hα₀ h1
  · exact (hlt (s := 1 / 2) (by norm_num) (by norm_num)).trans (secantKL_mono ht (by norm_num)
      (by norm_num) hα₁ ((by norm_num : (1 / 2 : ℝ) < 1).trans h1).le)

private lemma tendsto_secantKL {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun α ↦ secantKL α t) (nhdsWithin 1
    ({1}ᶜ)) (nhds (klFun t)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with α hα
    simp [secantKL, klFun_zero, Real.zero_rpow (mem_Ioi.1 hα).ne']
  · have hderiv : HasDerivAt (fun α : ℝ ↦ t ^ α) (t * Real.log t) 1 := by
      rw [show (fun α : ℝ ↦ t ^ α) = fun α ↦ Real.exp (α * Real.log t) by
        ext α; rw [Real.rpow_def_of_pos ht_pos, mul_comm]]
      have h1 : HasDerivAt (fun α : ℝ ↦ α * Real.log t) (Real.log t) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (Real.log t)
      convert h1.exp using 1; rw [one_mul, Real.exp_log ht_pos]
    rw [klFun_apply]; exact ((hderiv.tendsto_slope.add_const 1).sub_const t).congr'
      (Eventually.of_forall fun _ ↦ by simp [secantKL, slope_def_field])
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
private lemma secantKL_master (hμν : μ ≪ ν) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≠ 1) : ENNReal.ofReal
    (max (1 - r) 0) * (∫⁻ x, ENNReal.ofReal (secantKL r (μ.rnDeriv ν x).toReal) ∂ν) +
    hellingerIntegral r μ ν + ENNReal.ofReal (max (r - 1) 0) = ENNReal.ofReal (max (r - 1) 0) * (∫⁻
    x, ENNReal.ofReal (secantKL r (μ.rnDeriv ν x).toReal) ∂ν) + ENNReal.ofReal (r + max (1 - r) 0)
    := by
  let ap := max (1 - r) 0; let am := max (r - 1) 0
  let F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (secantKL r (μ.rnDeriv ν x).toReal)
  have hF_meas : Measurable F := by dsimp [F, secantKL]; fun_prop
  rw [hellingerIntegral_of_pos_of_ac hr₀ hμν, ← lintegral_const_mul _ hF_meas, ← lintegral_const_mul
    _ hF_meas, ← lintegral_add_left (by fun_prop), ← lintegral_ofReal_rnDeriv_linear hμν hr₀.le
    (le_max_right _ _), ← lintegral_add_left (by fun_prop)]
  conv_lhs => arg 2; rw [show ENNReal.ofReal am = ∫⁻ _, ENNReal.ofReal am ∂ν by simp]
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_congr_ae ((Measure.rnDeriv_ne_top μ ν).mono fun x hx ↦ ?_)
  dsimp [F]; rw [← ENNReal.ofReal_mul (le_max_right _ _), ← ENNReal.ofReal_mul (le_max_right _ _),
    ← ENNReal.ofReal_toReal hx, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr₀.le,
    ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _)
      (secantKL_nonneg ENNReal.toReal_nonneg hr₀ hr₁)) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (le_max_right _ _)
      (secantKL_nonneg ENNReal.toReal_nonneg hr₀ hr₁)) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (le_max_right _ _),
    ← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _)
      (secantKL_nonneg ENNReal.toReal_nonneg hr₀ hr₁))
      (add_nonneg (mul_nonneg ENNReal.toReal_nonneg hr₀.le) (le_max_right _ _))]
  congr 1; dsimp [ap, am, secantKL]; rcases hr₁.lt_or_gt with h | h
  · rw [max_eq_left (sub_pos.2 h).le, max_eq_right (sub_neg.2 h).le]
    field_simp [(sub_ne_zero.2 hr₁)]; ring
  · rw [max_eq_right (sub_neg.2 h).le, max_eq_left (sub_pos.2 h).le]
    field_simp [(sub_ne_zero.2 hr₁)]; ring

private lemma tendsto_renyiDiv_nhdsLT_one_of_not_ac (hμν : ¬ μ ≪ ν) : Tendsto (fun α : ℝ ↦ renyiDiv
    (ENNReal.ofReal α) μ ν) (nhdsWithin 1 (Set.Iio 1)) (nhds ∞) := by
  obtain ⟨c, hc0, hc_lt⟩ := exists_between (pos_iff_ne_zero.2 (mt renyiDiv_zero_eq_zero_iff.1 hμν))
  have hc_top := (hc_lt.trans_le le_top).ne; have hcr_pos := ENNReal.toReal_pos hc0.ne' hc_top
  have hc_sub : Continuous (fun α : ℝ ↦ 1 - α) := continuous_const.sub continuous_id
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hc_sub.tendsto 1).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hα ↦ sub_pos.2 (mem_Iio.1 hα))
  have hatTop := (Tendsto.inv_tendsto_nhdsGT_zero hsub).atTop_mul_const (mul_pos
    (by norm_num : (0 : ℝ) < 1 / 2) hcr_pos)
  refine ENNReal.tendsto_nhds_top fun m ↦ ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1), hatTop.eventually_gt_atTop (m :
    ℝ)] with α ⟨hα_gt, hα₁⟩ hm_lt
  have hα₀ : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans hα_gt; have h1α := sub_pos.2 hα₁
  have hle : ENNReal.ofReal (1 / 2 * c.toReal) ≤ ENNReal.ofReal (1 - α) * renyiDiv (ENNReal.ofReal
      α) μ ν := by
    rw [mul_renyiDiv_one_sub (μ := μ) (ν := ν) hα₀ hα₁, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hc_top]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hα_gt.le) (hc_lt.le.trans (renyiDiv_mono zero_le))
      zero_le zero_le
  rw [← ENNReal.ofReal_natCast]
  exact ((ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg m).trans_lt hm_lt)).2 hm_lt).trans_le
    (ofReal_inv_mul_le_of_le_mul h1α hle)

/-- Left KL limit: $\lim_{\alpha \uparrow 1} D_\alpha(\mu \Vert \nu) =
D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem tendsto_renyiDiv_ofReal_nhdsLT_one : Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) μ ν)
    (nhdsWithin 1 (Set.Iio 1)) (nhds (klDiv μ ν)) := by
  by_cases hμν : μ ≪ ν; swap
  · rw [klDiv_of_not_ac hμν]; exact tendsto_renyiDiv_nhdsLT_one_of_not_ac hμν
  let a : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have ha_pos : ∀ n, 0 < a n := fun n ↦ sub_pos.2 (inv_lt_one_of_one_lt₀
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have ha_lt1 : ∀ n, a n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have ha_mono : Monotone a := fun _ _ _ ↦ sub_le_sub_left (inv_anti₀ (by positivity) (by gcongr)) 1
  have ha_nhds : Tendsto a atTop (nhdsWithin 1 ({1}ᶜ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
      (Eventually.of_forall fun n ↦ (ha_lt1 n).ne)
  let F : ℕ → X → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (secantKL (a n) (μ.rnDeriv ν x).toReal)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦ by dsimp [F, secantKL]; fun_prop
  have hF_mono : Monotone F := fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (secantKL_mono
    ENNReal.toReal_nonneg (ha_pos m) (ha_lt1 m).ne (ha_lt1 n).ne (ha_mono hmn))
  have hI_lim : Tendsto (fun n ↦ ∫⁻ x, F n x ∂ν) atTop (nhds (klDiv μ ν)) := by
    rw [show klDiv μ ν = ⨆ n, ∫⁻ x, F n x ∂ν from (klDiv_eq_lintegral_klFun_of_ac hμν).trans
      ((lintegral_congr fun x ↦ (tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hF_mono hmn
      x) ((ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_secantKL ENNReal.toReal_nonneg).comp
      ha_nhds))).symm).trans (lintegral_iSup hF_meas hF_mono))]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono fun x ↦ hF_mono hmn x
  have hI_le : ∀ n, ∫⁻ x, F n x ∂ν ≤ renyiDiv (ENNReal.ofReal (a n)) μ ν := fun n ↦ by
    have hc := sub_pos.2 (ha_lt1 n)
    have hsum : ENNReal.ofReal (1 - a n) * (∫⁻ x, F n x ∂ν) + hellingerIntegral (a n) μ ν = 1 := by
      have hm := secantKL_master hμν (ha_pos n) (ha_lt1 n).ne
      rwa [max_eq_left hc.le, max_eq_right (sub_neg.2 (ha_lt1 n)).le, ENNReal.ofReal_zero, add_zero,
        zero_mul, zero_add, add_sub_cancel, ENNReal.ofReal_one] at hm
    let H := hellingerIntegral (a n) μ ν; rcases eq_or_ne H 0 with hH0 | hH0
    · rw [(renyiDiv_eq_top_iff_mutuallySingular (ENNReal.ofReal_lt_one.2 (ha_lt1 n))).2
        ((hellingerIntegral_eq_zero_iff (ha_pos n).le (ha_lt1 n).le).1 hH0)]; exact le_top
    · have hH_le : H ≤ 1 := hellingerIntegral_le_one (ha_lt1 n).le
      have hH_top : H ≠ ∞ := (hH_le.trans_lt ENNReal.one_lt_top).ne
      have hnn := neg_nonneg.2 (Real.log_nonpos (ENNReal.toReal_pos hH0 hH_top).le
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hH_le))
      rw [renyiDiv_ofReal_eq_ofReal_of_lt_one (ha_pos n) (ha_lt1 n) hH0]
      refine le_ofReal_inv_mul_of_mul_le hc ((ENNReal.add_le_add_iff_right hH_top).1 (hsum.trans_le
        ?_))
      have hlog := Real.log_le_sub_one_of_pos (ENNReal.toReal_pos hH0 hH_top)
      conv_rhs => arg 2; rw [← ENNReal.ofReal_toReal hH_top]
      rw [← ENNReal.ofReal_add hnn ENNReal.toReal_nonneg, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hseq := tendsto_of_tendsto_of_tendsto_of_le_of_le hI_lim tendsto_const_nhds hI_le fun n ↦
    renyiDiv_ofReal_le_klDiv (ha_pos n) (ha_lt1 n)
  refine tendsto_order.2 ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hseq.eventually (Ioi_mem_nhds hm)).exists
    filter_upwards [Ioo_mem_nhdsLT (ha_lt1 n)] with α ⟨hα_gt, _⟩
    exact hn.trans_le (renyiDiv_mono (ENNReal.ofReal_le_ofReal hα_gt.le))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α ⟨hα₀, hα₁⟩
    exact (renyiDiv_ofReal_le_klDiv hα₀ hα₁).trans_lt hu

/-- **Left KL continuity** of `α ↦ renyiDiv α μ ν` along `nhdsWithin 1 (Set.Iio 1)`. -/
theorem tendsto_renyiDiv_nhdsLT_one : Tendsto (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) (nhdsWithin 1 (Set.Iio
    1)) (nhds (renyiDiv 1 μ ν)) := by
  rw [renyiDiv_one]; have htr := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))
  refine tendsto_renyiDiv_of_tendsto_ofReal tendsto_renyiDiv_ofReal_nhdsLT_one
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htr ?_) ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ≥0∞) < 1)] with α ⟨_, h1⟩
    simpa using (ENNReal.toReal_lt_toReal (h1.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 h1
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ≥0∞) < 1)] with α ⟨_, h1⟩
    exact (h1.trans ENNReal.one_lt_top).ne

/-- Right KL limit $\lim_{\alpha \downarrow 1} D_\alpha(\mu \Vert \nu) =
D_{\mathrm{KL}}(\mu \Vert \nu)$ when $D_{\alpha_0}(\mu \Vert \nu) < \infty$ ($\alpha_0 > 1$). -/
theorem tendsto_renyiDiv_ofReal_nhdsGT_one {α₀ : ℝ} (hα₀ : 1 < α₀) (hfin : renyiDiv (ENNReal.ofReal
    α₀) μ ν ≠ ∞) : Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) μ ν) (nhdsWithin 1 (Set.Ioi 1))
    (nhds (klDiv μ ν)) := by
  have hH₀_top : hellingerIntegral α₀ μ ν ≠ ∞ := fun htop ↦ hfin
    (renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top hα₀ htop)
  have hμν : μ ≪ ν := by by_contra h; exact hH₀_top (hellingerIntegral_of_one_lt_of_not_ac hα₀ h)
  let G : ℝ → X → ℝ≥0∞ := fun α x ↦ ENNReal.ofReal (secantKL α (μ.rnDeriv ν x).toReal)
  have hG_meas : ∀ α, Measurable (G α) := fun α ↦ by dsimp [G, secantKL]; fun_prop
  have hJ_ident : ∀ {α : ℝ}, 1 < α → ENNReal.ofReal (α - 1) * (∫⁻ x, G α x ∂ν) + 1 =
      hellingerIntegral α μ ν := fun {α} hα ↦ by
    have hc := sub_pos.2 hα; have hm := secantKL_master hμν (zero_lt_one.trans hα) hα.ne'
    rw [max_eq_right (sub_neg.2 hα).le, max_eq_left hc.le, ENNReal.ofReal_zero, zero_mul, zero_add,
      add_zero, show ENNReal.ofReal α = 1 + ENNReal.ofReal (α - 1) by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hc.le, add_sub_cancel],
      ← add_assoc] at hm
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 hm.symm
  have hJ0_top : ∫⁻ x, G α₀ x ∂ν ≠ ∞ := fun htop ↦ hH₀_top <| by
    have hid0 := hJ_ident hα₀; rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hα₀)).ne',
      top_add] at hid0; exact hid0.symm
  have hJ_lim : Tendsto (fun α : ℝ ↦ ∫⁻ x, G α x ∂ν) (nhdsWithin 1 (Set.Ioi 1)) (nhds (klDiv μ ν))
      := by
    rw [klDiv_eq_lintegral_klFun_of_ac hμν]
    refine tendsto_lintegral_filter_of_dominated_convergence (G α₀)
      (Eventually.of_forall hG_meas) ?_ hJ0_top
      (Eventually.of_forall fun x ↦ (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_secantKL ENNReal.toReal_nonneg).mono_left (nhdsGT_le_nhdsNE 1)))
    filter_upwards [Ioo_mem_nhdsGT hα₀] with α ⟨hα₁, hα_lt⟩
    exact Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (secantKL_mono ENNReal.toReal_nonneg
      (zero_lt_one.trans hα₁) hα₁.ne' hα₀.ne' hα_lt.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJ_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α hα; exact klDiv_le_renyiDiv_ofReal (mem_Ioi.1 hα)
  · filter_upwards [Ioo_mem_nhdsGT hα₀] with α ⟨hα₁, hα_lt⟩
    have hJ_top : ∫⁻ x, G α x ∂ν ≠ ∞ := ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (secantKL_mono ENNReal.toReal_nonneg (zero_lt_one.trans hα₁) hα₁.ne' hα₀.ne'
      hα_lt.le)).trans_lt (lt_top_iff_ne_top.2 hJ0_top)).ne
    let H := hellingerIntegral α μ ν
    have hH_eq : H = ENNReal.ofReal (α - 1) * (∫⁻ x, G α x ∂ν) + 1 := (hJ_ident hα₁).symm
    have hH_top : H ≠ ∞ := hH_eq ▸ (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.2 hJ_top), ENNReal.one_lt_top⟩).ne
    have hHr_pos : 0 < H.toReal := zero_lt_one.trans_le
      (by simpa using ENNReal.toReal_mono hH_top (one_le_hellingerIntegral (μ := μ) (ν := ν) hα₁))
    have htr := congrArg ENNReal.toReal hH_eq
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ_top) ENNReal.one_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.2 hα₁).le, ENNReal.toReal_one] at htr
    rw [renyiDiv_ofReal_eq_ofReal_of_one_lt hα₁ hH_top, ← ENNReal.ofReal_toReal hJ_top]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos
      hHr_pos).trans_eq (by linarith : H.toReal - 1 = (α - 1) * (∫⁻ x, G α x ∂ν).toReal))
      (inv_nonneg.2 (sub_pos.2 hα₁).le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.2 hα₁).ne', one_mul]))

/-- Right KL continuity of `α ↦ renyiDiv α μ ν` along `nhdsWithin 1 (Ioi 1)`. -/
theorem tendsto_renyiDiv_nhdsGT_one {α₀ : ℝ≥0∞} (hα₀ : 1 < α₀) (htop : α₀ ≠ ∞) (hfin : renyiDiv α₀ μ
    ν ≠ ∞) : Tendsto (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) (nhdsWithin 1 (Set.Ioi 1)) (nhds (renyiDiv 1 μ
    ν)) := by
  have hr : 1 < α₀.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hα₀
  have h1 := tendsto_renyiDiv_ofReal_nhdsGT_one (μ := μ) (ν := ν) hr
    (by rwa [ENNReal.ofReal_toReal htop])
  rw [renyiDiv_one]
  exact tendsto_renyiDiv_nhdsGT_of_ofReal (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
    (by simpa using h1)

/-- Limit $\lim_{\alpha \to \infty} D_\alpha(\mu \Vert \nu) = D_\infty(\mu \Vert \nu)$. -/
theorem tendsto_renyiDiv_ofReal_atTop : Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) μ ν)
    Filter.atTop (nhds (maxDiv μ ν)) := by
  refine tendsto_order.2 ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hμν : μ ≪ ν; swap
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      rw [renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top hα
        (hellingerIntegral_of_one_lt_of_not_ac hα hμν)]; exact hm.trans_le le_top
    obtain ⟨c, hmc, hc⟩ := exists_between hm; have hc_top := (hc.trans_le le_top).ne
    have hnot_le : ¬ μ ≤ EReal.exp (c : EReal) • ν := mt (maxDiv_le_iff hc_top).2 (not_le.2 hc)
    rw [Measure.le_iff] at hnot_le; push Not at hnot_le; obtain ⟨A, hA, hA_gt⟩ := hnot_le
    simp only [_root_.smul_apply, smul_eq_mul] at hA_gt
    have hνA_ne0 : ν A ≠ 0 := fun h0 ↦ by simp [h0, hμν h0] at hA_gt
    have hνA_top : ν A ≠ ∞ := measure_ne_top ν A; let cr : ℝ := c.toReal
    have hexp_c : EReal.exp (c : EReal) = ENNReal.ofReal (Real.exp cr) := by
      dsimp [cr]; conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal hc_top]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.exp_coe]
    rw [hexp_c] at hA_gt
    have hbound : ∀ {α : ℝ}, 1 < α → ENNReal.ofReal ((α * cr + Real.log (ν A).toReal) / (α - 1)) ≤
        renyiDiv (ENNReal.ofReal α) μ ν := fun {α} hα ↦ by
      by_cases hH : hellingerIntegral α μ ν = ∞
      · rw [renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top hα hH]; exact le_top
      have hα₀ := zero_lt_one.trans hα; have hsub := sub_pos.2 hα
      have hνr_pos := ENNReal.toReal_pos hνA_ne0 hνA_top
      have hHr_pos := ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_hellingerIntegral (μ := μ) (ν
        := ν) hα)).ne' hH
      have h_ineq : (Real.exp cr * (ν A).toReal) ^ α ≤ (ν A).toReal ^ (α - 1) * (hellingerIntegral α
          μ ν).toReal := by
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hsub.le
          hνA_top) hH) ((ENNReal.rpow_le_rpow hA_gt.le hα₀.le).trans
          (measure_rpow_le_measure_rpow_mul_hellingerIntegral hα hμν hA))
        simpa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos
          cr).le] using htr
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos cr) hνr_pos) _)
        h_ineq
      rw [Real.log_rpow (mul_pos (Real.exp_pos cr) hνr_pos), Real.log_mul (Real.exp_pos cr).ne'
        hνr_pos.ne', Real.log_exp, Real.log_mul (Real.rpow_pos_of_pos hνr_pos _).ne' hHr_pos.ne',
        Real.log_rpow hνr_pos] at hlog
      rw [renyiDiv_ofReal_eq_ofReal_of_one_lt hα hH, div_eq_inv_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2
        hsub.le))
    have hinv : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
      (tendsto_id.atTop_add tendsto_const_nhds)
    have hsum_lim : Tendsto (fun α : ℝ ↦ cr + (cr + Real.log (ν A).toReal) * (α - 1)⁻¹) atTop (nhds
        cr) := by
      simpa using (tendsto_const_nhds (x := cr)).add (hinv.const_mul (cr + Real.log (ν A).toReal))
    have hlim_r : Tendsto (fun α : ℝ ↦ (α * cr + Real.log (ν A).toReal) / (α - 1)) atTop (nhds cr)
        := by
      refine hsum_lim.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      field_simp [(sub_pos.2 hα).ne']; ring
    have hlim_enn : Tendsto (fun α : ℝ ↦ ENNReal.ofReal ((α * cr + Real.log (ν A).toReal) / (α -
      1))) atTop (nhds c) := (ENNReal.ofReal_toReal hc_top) ▸ (ENNReal.continuous_ofReal.tendsto
      cr).comp hlim_r
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlim_enn.eventually (Ioi_mem_nhds hmc)] with α hα
      hgt; exact hgt.trans_le (hbound hα)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (renyiDiv_ofReal_le_maxDiv hα).trans_lt hu

/-- **Infinite-order left-continuity** of `α ↦ renyiDiv α μ ν` along `nhdsWithin ∞ (Set.Iio ∞)`. -/
theorem tendsto_renyiDiv_nhdsLT_top : Tendsto (fun α : ℝ≥0∞ ↦ renyiDiv α μ ν) (nhdsWithin ∞ (Set.Iio
    ∞)) (nhds (renyiDiv ∞ μ ν)) := by
  rw [renyiDiv_top]; refine tendsto_renyiDiv_of_tendsto_ofReal tendsto_renyiDiv_ofReal_atTop
    (tendsto_atTop.2 fun b ↦ ?_)
    (eventually_mem_nhdsWithin.mono fun _ hα ↦ (mem_Iio.1 hα).ne)
  filter_upwards [Ioo_mem_nhdsLT (ENNReal.ofReal_lt_top : ENNReal.ofReal (max b 0) < ∞)] with α
    ⟨hgt, hlt⟩
  exact (le_max_left b 0).trans ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    ((ENNReal.ofReal_toReal hlt.ne).symm ▸ hgt.le))
end OrderLimits
/-! ### Sharpness of local supercritical finiteness and non-vacuity witnesses -/
section CounterexampleAndWitnesses
private lemma tilted_exp_cancel {p S t : ℝ} (hS : S ≠ 0) : (S⁻¹ * (p * Real.exp (-t))) * (S *
    Real.exp t) = p := by
  rw [show (S⁻¹ * (p * Real.exp (-t))) * (S * Real.exp t) =
    (S⁻¹ * S) * p * (Real.exp (-t) * Real.exp t) by ring,
    inv_mul_cancel₀ hS, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma klFun_tilted_exp_le {p S t : ℝ} (hp : 0 < p) (hS₀ : 0 < S) (hS₁ : S ≤ 1) : (S⁻¹ * (p *
    Real.exp (-t))) * klFun (S * Real.exp t) ≤ p * t + S⁻¹ * (p * Real.exp (-t)) := by
  rw [klFun_apply, Real.log_mul hS₀.ne' (Real.exp_pos t).ne', Real.log_exp]
  have hstep : (S⁻¹ * (p * Real.exp (-t))) * (S * Real.exp t * (Real.log S + t) + 1 - S * Real.exp
      t) = p * Real.log S + p * t + S⁻¹ * (p * Real.exp (-t)) - p := by
    linear_combination (Real.log S + t - 1) * tilted_exp_cancel (p := p) (t := t) hS₀.ne'
  nlinarith [hstep, Real.log_nonpos hS₀.le hS₁]

/-- Sharpness on $\mathbb{N}$: $\mu \ll \nu$ with $D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$ and
$\forall \alpha > 1, D_\alpha(\mu \Vert \nu) = \infty$. -/
theorem exists_nat_klDiv_lt_top_forall_one_lt_renyiDiv_eq_top : ∃ μ ν : Measure ℕ,
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≪ ν ∧ klDiv μ ν < ∞ ∧ ∀ α : ℝ, 1 < α →
    renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
  let p : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)
  let w : ℕ → ℝ := fun n ↦ p n * Real.exp (-((3 / 2 : ℝ) ^ n))
  have hp_pos : ∀ n, 0 < p n := fun n ↦ pow_pos (by norm_num) _
  have hw_pos : ∀ n, 0 < w n := fun n ↦ mul_pos (hp_pos n) (Real.exp_pos _)
  have hp_ofReal : ∀ n, ENNReal.ofReal (p n) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    dsimp [p]; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  have hp_tsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
  let S : ℝ≥0∞ := ∑' n, ENNReal.ofReal (w n); have hS_le1 : S ≤ 1 := (tsum_le_tsum fun n ↦ by
    rw [← hp_ofReal n]; exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hp_pos n).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))).trans_eq hp_tsum
  have hS_ne0 : S ≠ 0 := ((ENNReal.ofReal_pos.2 (hw_pos 0)).trans_le
    (le_tsum (fun n ↦ ENNReal.ofReal (w n)) 0)).ne'
  have hS_top := (hS_le1.trans_lt ENNReal.one_lt_top).ne
  have hSr_pos := ENNReal.toReal_pos hS_ne0 hS_top
  have hSr_le1 : S.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hS_le1
  let q : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (S.toReal⁻¹ * w n)
  let f : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (S.toReal * Real.exp ((3 / 2 : ℝ) ^ n))
  have hq_tsum : ∑' n, q n = 1 := by
    simp_rw [show ∀ n, q n = S⁻¹ * ENNReal.ofReal (w n) from fun n ↦ by
      dsimp [q]; rw [ENNReal.ofReal_mul (inv_nonneg.2 hSr_pos.le),
        ENNReal.ofReal_inv_of_pos hSr_pos, ENNReal.ofReal_toReal hS_top]]
    rw [ENNReal.tsum_mul_left, ENNReal.inv_mul_cancel hS_ne0 hS_top]
  let ν : Measure ℕ := Measure.count.withDensity q; let μ : Measure ℕ := ν.withDensity f
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, hq_tsum]⟩
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_count]
    simp_rw [show ∀ n, (q * f) n = (2⁻¹ : ℝ≥0∞) ^ (n + 1) from fun n ↦ by
      dsimp [q, f, w]; rw [← ENNReal.ofReal_mul (mul_pos (inv_pos.2 hSr_pos) (hw_pos n)).le,
        tilted_exp_cancel hSr_pos.ne', hp_ofReal]]; exact hp_tsum⟩
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous ν f; have hkl_fin : klDiv μ ν < ∞ := by
    have hae_kl : (fun n ↦ ENNReal.ofReal (klFun (μ.rnDeriv ν n).toReal)) =ᵐ[ν]
        fun n ↦ ENNReal.ofReal (klFun (f n).toReal) :=
      (Measure.rnDeriv_withDensity₀ ν (f := f) (by fun_prop)).mono fun _ hn ↦ by dsimp; rw [hn]
    rw [klDiv_eq_lintegral_klFun_of_ac hμν, lintegral_congr_ae hae_kl,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_count]
    have hle : ∀ n : ℕ, (q * fun k ↦ ENNReal.ofReal (klFun (f k).toReal)) n ≤ (3 / 4 : ℝ≥0∞) ^ n + q
        n := fun n ↦ by
      dsimp [q, f]; rw [ENNReal.toReal_ofReal (mul_pos hSr_pos (Real.exp_pos _)).le,
        ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 hSr_pos) (hw_pos n)).le,
        show (3 / 4 : ℝ≥0∞) ^ n = ENNReal.ofReal ((3 / 4 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_add (by positivity) (mul_pos (inv_pos.2 hSr_pos) (hw_pos n)).le]
      refine ENNReal.ofReal_le_ofReal ((klFun_tilted_exp_le (hp_pos n) hSr_pos hSr_le1).trans ?_)
      have hp_32 : p n * (3 / 2 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n := by
        dsimp [p]; rw [pow_succ (2⁻¹ : ℝ) n, mul_comm ((2⁻¹ : ℝ) ^ n), mul_assoc, ← mul_pow,
          show (2⁻¹ : ℝ) * (3 / 2) = 3 / 4 by norm_num]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
      dsimp [w]; linarith
    refine (tsum_le_tsum hle).trans_lt ?_; rw [tsum_add, ENNReal.tsum_geometric, hq_tsum]
    refine ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (ENNReal.inv_ne_top.2 ?_), ENNReal.one_lt_top⟩
    rw [show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 (by norm_num))).ne'
  refine ⟨μ, ν, hμ_prob, hν_prob, hμν, hkl_fin, fun α hα ↦
    renyiDiv_ofReal_eq_top_of_hellingerIntegral_eq_top hα ?_⟩
  rw [hellingerIntegral_withDensity (by fun_prop) (zero_lt_one.trans hα),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_count]
  have hc_pos : 0 < S.toReal ^ (α - 1) * ((α - 1) ^ 2 / 8) := mul_pos (Real.rpow_pos_of_pos hSr_pos
    _) (by positivity)
  refine eq_top_iff.2 <| (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2
    hc_pos).ne').symm.trans_le (tsum_le_tsum fun n ↦ ?_)
  dsimp [q, f]; rw [ENNReal.ofReal_rpow_of_pos (mul_pos hSr_pos (Real.exp_pos _)),
    ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 hSr_pos) (hw_pos n)).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hSr_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
  let u : ℝ := (α - 1) * (3 / 2 : ℝ) ^ n; have hexp_sq : (u / 2) ^ 2 ≤ Real.exp u := by
    have hu_nn : 0 ≤ u / 2 := div_nonneg (mul_nonneg (sub_pos.2 hα).le (by positivity)) zero_le_two
    have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    exact (pow_le_pow_left₀ hu_nn h1 2).trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  have hrw : (S.toReal⁻¹ * w n) * (S.toReal ^ α * Real.exp ((3 / 2 : ℝ) ^ n * α)) =
      S.toReal ^ (α - 1) * (p n * Real.exp u) := by
    have hSp : S.toReal⁻¹ * S.toReal ^ α = S.toReal ^ (α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hSr_pos]; congr 1; ring
    dsimp [w, u]; rw [show (S.toReal⁻¹ * (p n * Real.exp (-((3 / 2 : ℝ) ^ n)))) *
      (S.toReal ^ α * Real.exp ((3 / 2 : ℝ) ^ n * α)) = (S.toReal⁻¹ * S.toReal ^ α) *
        (p n * (Real.exp (-((3 / 2 : ℝ) ^ n)) * Real.exp ((3 / 2 : ℝ) ^ n * α))) by ring,
      hSp, ← Real.exp_add]; congr 3; ring
  rw [hrw]; refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hSr_pos _).le
  have h98 : (2⁻¹ : ℝ) ^ n * ((3 / 2 : ℝ) ^ n) ^ 2 = (9 / 8 : ℝ) ^ n := by
    rw [sq, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
  have hprod : p n * (u / 2) ^ 2 = ((α - 1) ^ 2 / 8) * (9 / 8 : ℝ) ^ n := by
    dsimp [p, u]; rw [pow_succ' (2⁻¹ : ℝ) n]; linear_combination ((α - 1) ^ 2 / 8) * h98
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9 / 8))).trans
    (hprod.symm.le.trans (mul_le_mul_of_nonneg_left hexp_sq (hp_pos n).le))

/-- Witness on `Bool` with $0 < D_{1/2}(\mu \Vert \nu) < D_2(\mu \Vert \nu) < \infty$. -/
theorem exists_bool_renyiDiv_half_lt_renyiDiv_two : ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧
    IsProbabilityMeasure ν ∧ 0 < renyiDiv (1 / 2) μ ν ∧ renyiDiv (1 / 2) μ ν < renyiDiv 2 μ ν ∧
    renyiDiv 2 μ ν < ∞ := by
  let ν : Measure Bool := ENNReal.ofReal (4 / 5) • Measure.dirac true + ENNReal.ofReal (1 / 5) •
    Measure.dirac false
  let f : Bool → ℝ≥0∞ := fun b ↦ if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal 4
  let μ : Measure Bool := ν.withDensity f; let hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _
      MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hH : ∀ {r : ℝ}, 0 < r → hellingerIntegral r μ ν = ENNReal.ofReal ((1 / 4 : ℝ) ^ r * (4 / 5) +
      (4 : ℝ) ^ r * (1 / 5)) := fun {r} hr ↦ by
    rw [hellingerIntegral_withDensity (by fun_prop) hr, lintegral_fintype, Fintype.sum_bool,
      show ν {true} = ENNReal.ofReal (4 / 5) by simp [ν],
      show ν {false} = ENNReal.ofReal (1 / 5) by simp [ν]]
    dsimp [f]; rw [ENNReal.ofReal_rpow_of_pos (by norm_num),
      ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  let hμ : IsProbabilityMeasure μ := ⟨by
    have h1 := hellingerIntegral_withDensity (ν := ν) (f := f) (by fun_prop) zero_lt_one
    simp only [ENNReal.rpow_one] at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← h1, hH zero_lt_one]
    norm_num⟩
  have hd_half : renyiDiv (1 / 2) μ ν = ENNReal.ofReal (Real.log (25 / 16)) := by
    have haff : ehellingerAffinity μ ν = ENNReal.ofReal (4 / 5) := by
      rw [ehellingerAffinity_def, hH (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
    rw [renyiDiv_half, haff, ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_neg,
      EReal.real_coe_toENNReal, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; rw [show (25 / 16 : ℝ) = ((4 / 5 : ℝ)⁻¹) ^ (2 : ℕ) by norm_num, Real.log_pow,
      Real.log_inv]; ring
  have hd_two : renyiDiv 2 μ ν = ENNReal.ofReal (Real.log (13 / 4)) := by
    rw [renyiDiv_of_ne two_ne_zero (by norm_num) ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, hH zero_lt_two,
      show (1 / 4 : ℝ) ^ (2 : ℝ) * (4 / 5) + (4 : ℝ) ^ (2 : ℝ) * (1 / 5) = 13 / 4 by norm_num,
      ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_mul, EReal.real_coe_toENNReal]; norm_num
  refine ⟨μ, ν, hμ, hν, ?_⟩
  exact ⟨hd_half ▸ ENNReal.ofReal_pos.2 (Real.log_pos (by norm_num)),
    hd_half ▸ hd_two ▸ (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).2
      (Real.log_lt_log (by norm_num) (by norm_num)), hd_two ▸ ENNReal.ofReal_lt_top⟩
end CounterexampleAndWitnesses
end InformationTheory
end
