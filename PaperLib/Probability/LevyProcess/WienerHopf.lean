module

public import PaperLib.Probability.LevyProcess.ScaleFunction
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.LevyProcess.BallotSpitzer
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous-Time Wiener–Hopf Factorization, Spitzer's Identity, and Overflow at Zero

Analyticity of Laplace exponents and negative Wiener–Hopf factors, continuous-time Wiener–Hopf
factorization at an independent `Exp(q)` horizon via dyadic limits of
`PaperLib.Probability.discrete_wienerHopf_factorization`,
continuous-time Spitzer expectation identities,
analytic continuation of the negative Wiener–Hopf factor for spectrally negative Lévy processes,
and unified `u = 0` overflow theorems (infinite-variation and driftless-subordinator Takács).

## Main declarations

- `HasLaplaceExponent.analyticOnNhd_psi`, `IsLevyProcess.analyticOnNhd_laplace_sInf_exp`,
  `IsLevyProcess.identDistrib_sub_sSup_eq_sInf`, `IsLevyProcess.wienerHopf_bounded_factorization`,
  `IsLevyProcess.wienerHopf_charFun_factorization`,
  `HasLaplaceExponent.integrable_exp_mul_sSup_Icc`,
  `HasLaplaceExponent.integral_exp_neg_exp_mul_sSup_eq`,
  `HasLaplaceExponent.wienerHopf_exp_factorization`, `spitzer_expectation_exp_of_bound`,
  `spitzer_expectation_exp_of_subordinator`, `HasLaplaceExponent.laplace_sInf_exp_mul_psi_sub_eq`,
  `HasLaplaceExponent.laplace_sInf_exp_eq`,
  `HasLaplaceExponent.integral_exp_neg_prob_sInf_eq_zero_of_tendsto_atTop`,
  `HasLaplaceExponent.integral_exp_neg_prob_sInf_eq_zero`,
  `prob_sSup_sub_id_pos_of_tendsto_psi_div`, `probReal_sSup_sub_id_pos_of_tendsto_psi_div`,
  `prob_sSup_sub_id_pos_of_zeroDriftSubordinator`, `laplace_sInf_exp_linearDrift_witness`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory PaperLib.Probability Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L X : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-! ### Section 1: Running-Extrema Helpers and Analyticity on `(0, ∞)` -/

private lemma continuousWithinAt_Ici_of_cadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  let t₀ : ℝ≥0 := Real.toNNReal t
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici t₀) t₀ :=
    (Ioi_union_left (a := t₀)) ▸ continuousWithinAt_union.mpr
      ⟨hf.isRightContinuous t₀, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, t₀, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private lemma bdd_image_Icc_of_cadlag (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    BddAbove ((L · ω) '' Icc 0 t) ∧ BddBelow ((L · ω) '' Icc 0 t) := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact (h.isCadlag ω)
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun s : ℝ≥0 ↦ L (s : ℝ) ω) '' Icc 0 ⟨t, ht⟩ = (L · ω) '' Icc 0 t from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.val_nonneg, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd
  exact ⟨hbdd.bddAbove, hbdd.bddBelow⟩

private lemma sSup_Icc_nonneg (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    0 ≤ sSup ((L · ω) '' Icc 0 t) :=
  (h.zero_apply ω).symm.trans_le
    (le_csSup (bdd_image_Icc_of_cadlag h ht ω).1 ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

private lemma sInf_Icc_nonpos (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    sInf ((L · ω) '' Icc 0 t) ≤ 0 :=
  (csInf_le (bdd_image_Icc_of_cadlag h ht ω).2 ⟨0, ⟨le_rfl, ht⟩, rfl⟩).trans_eq (h.zero_apply ω)

private lemma sSup_Icc_mono (h : IsLevyProcess P L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    sSup ((L · ω) '' Icc 0 s) ≤ sSup ((L · ω) '' Icc 0 t) :=
  csSup_le_csSup (bdd_image_Icc_of_cadlag h (hs.trans hst) ω).1
    ⟨L 0 ω, ⟨0, ⟨le_rfl, hs⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right hst))

private lemma sInf_Icc_eq_neg_sSup (f : ℝ → ℝ) (t : ℝ) :
    sInf (f '' Icc 0 t) = -sSup ((fun s ↦ -f s) '' Icc 0 t) := by
  open scoped Pointwise in
  rw [show (fun s ↦ -f s) '' Icc 0 t = -(f '' Icc 0 t) by
    ext y; simp [mem_image, Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, neg_neg]

private lemma pow_two_inv_lt {η : ℝ} {N n : ℕ} (hη : 0 < η) (hN : 1 / η < (N : ℝ)) (hn : N ≤ n) :
    ((2 : ℝ) ^ n)⁻¹ < η := by
  rw [inv_lt_comm₀ (by positivity) hη, ← one_div]
  have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith [Nat.cast_le (α := ℝ).mpr hn]

private lemma dyadic_floor_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t - ((2 : ℝ) ^ n)⁻¹ < (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * ((2 : ℝ) ^ n)⁻¹ ∧
      (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ t := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨?_, (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
    (mul_inv_cancel_right₀ h2n.ne' t)⟩
  have h1 : (t * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ <
      ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ := by gcongr; exact Nat.lt_floor_add_one _
  rw [mul_inv_cancel_right₀ h2n.ne', add_mul, one_mul] at h1; linarith

private lemma measurable_sSup_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (max p.2 0))) := by
  let idx (k : ℕ) (s : ℝ) : ℕ := ⌊(2 : ℝ) ^ k * max s 0⌋₊
  let d (k : ℕ) (s : ℝ) : ℝ := ((idx k s : ℝ) + 1) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k p ↦ sSup ((L · p.1) '' Icc 0 (d k p.2)))
    (fun k U hU ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨ω, s⟩ ↦ ?_)
  · have hidx : Measurable (idx k) :=
      Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const))
    rw [show (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (d k p.2))) ⁻¹' U =
        ⋃ m : ℕ, ((fun ω ↦ sSup ((L · ω) '' Icc 0 (((m : ℝ) + 1) / (2 : ℝ) ^ k))) ⁻¹' U) ×ˢ
          (idx k ⁻¹' {m}) by
      ext ⟨ω, s⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun hm ↦ ⟨idx k s, hm, rfl⟩, fun ⟨m, hm, hme⟩ ↦ by simpa [d, ← hme] using hm⟩]
    exact MeasurableSet.iUnion fun m ↦
      (h.measurable_sSup_Icc (by positivity) hU).prod (hidx (measurableSet_singleton m))
  · set t := max s 0; have ht : 0 ≤ t := le_max_right s 0
    have hd_gt (k : ℕ) : t < d k s := by
      rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
    have hd_le (k : ℕ) : d k s ≤ t + ((2 : ℝ) ^ k)⁻¹ := by
      have hfl : (idx k s : ℝ) / (2 : ℝ) ^ k ≤ t :=
        (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
      simpa [d, add_div, one_div] using add_le_add_right hfl (((2 : ℝ) ^ k)⁻¹)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω) ht)
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun k hk ↦ ?_⟩
    have hbdd_t := (bdd_image_Icc_of_cadlag h ht ω).1
    have hle_eps : sSup ((L · ω) '' Icc 0 (d k s)) ≤ sSup ((L · ω) '' Icc 0 t) + ε / 2 :=
      csSup_le ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.trans (hd_gt k).le⟩, rfl⟩⟩ fun _ ⟨u, ⟨hu0, hud⟩, hu⟩ ↦ by
        rw [← hu]; rcases le_total u t with hut | htu
        · exact (le_csSup hbdd_t ⟨u, ⟨hu0, hut⟩, rfl⟩).trans (by linarith)
        · have hd := hc htu (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]
                                linarith [hd_le k, pow_two_inv_lt hδ hN hk])
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2, le_csSup hbdd_t ⟨t, ⟨ht, le_rfl⟩, rfl⟩]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (sSup_Icc_mono h ht (hd_gt k).le ω))]; linarith

private lemma measurable_sInf_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0))) := by
  convert (measurable_sSup_uncurry (isLevyProcess_neg h)).neg using 1
  exact funext fun p ↦ sInf_Icc_eq_neg_sSup (L · p.1) (max p.2 0)

private lemma mul_exp_neg_le_inv {c x : ℝ} (hc : 0 < c) : x * Real.exp (-(c * x)) ≤ c⁻¹ := by
  have h2 : c * x * Real.exp (-(c * x)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show c * x ≤ Real.exp (c * x) by
      linarith [Real.add_one_le_exp (c * x)]) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  rw [inv_eq_one_div, le_div_iff₀' hc]; linarith

private lemma integrableOn_exp_neg_const {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q

private lemma probReal_le_one [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma integrableOn_exp_neg_integral_of_bound [IsProbabilityMeasure P] {q C : ℝ} (hq : 0 < q)
    {F : Ω × ℝ → ℝ} (hFm : Measurable F) (hFbd : ∀ p, |F p| ≤ C) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * ∫ ω, F (ω, t) ∂P) (Ioi 0) volume := by
  have hprod : Integrable (fun p : Ω × ℝ ↦ q * Real.exp (-q * p.2) * F p)
      (P.prod (volume.restrict (Ioi 0))) :=
    ((integrable_const (μ := P) C).mul_prod (integrableOn_exp_neg_const hq)).mono'
      (((by fun_prop : Measurable fun p : Ω × ℝ ↦ q * Real.exp (-q * p.2)).mul
        hFm).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hq.le (Real.exp_nonneg _))]
        nlinarith [hFbd p, mul_nonneg hq.le (Real.exp_nonneg (-q * p.2))])
  exact IntegrableOn.congr_fun hprod.integral_prod_right
    (fun _ _ ↦ by simp only [integral_const_mul]) measurableSet_Ioi

private lemma measurable_integral_of_nonneg [IsProbabilityMeasure P] {F : Ω × ℝ → ℝ}
    (hFm : Measurable F) (hFnn : ∀ p, 0 ≤ F p) (hFint : ∀ t, Integrable (fun ω ↦ F (ω, t)) P) :
    Measurable (fun t : ℝ ↦ ∫ ω, F (ω, t) ∂P) := by
  have hm := (ENNReal.measurable_ofReal.comp hFm).lintegral_prod_left' (μ := P)
  convert hm.ennreal_toReal using 1; ext t; dsimp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (hFint t) (ae_of_all _ fun ω ↦ hFnn (ω, t)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hFnn (ω, t))]

private lemma aestronglyMeasurable_exp_neg_integral [IsProbabilityMeasure P] (q : ℝ)
    {F : Ω × ℝ → ℝ} (hFm : Measurable F) (hFnn : ∀ p, 0 ≤ F p)
    (hFint : ∀ t, Integrable (fun ω ↦ F (ω, t)) P)
    {G : ℝ → ℝ} (hFG : ∀ t > 0, ∫ ω, F (ω, t) ∂P = G t) :
    AEStronglyMeasurable (fun t : ℝ ↦ q * Real.exp (-q * t) * G t) (volume.restrict (Ioi 0)) :=
  ((by fun_prop : Measurable fun t : ℝ ↦ q * Real.exp (-q * t)).mul
    (measurable_integral_of_nonneg hFm hFnn hFint)).aestronglyMeasurable.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.mul_apply]; rw [hFG t ht])

private lemma re_dist_lt_of_mem_ball {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.ball z₀ r) :
    |z.re - z₀.re| < r := by
  simpa [Complex.sub_re] using
    (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)

private lemma analyticOnNhd_re_ofReal_Ioi {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re}) :
    AnalyticOnNhd ℝ (fun w : ℝ ↦ (F w).re) (Ioi 0) :=
  ((hF.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono
    (by rintro _ ⟨w, hw, rfl⟩; exact hw)).re_ofReal

/-- The Laplace exponent `ψ` of a spectrally negative Lévy process is real-analytic on `(0, ∞)`. -/
theorem HasLaplaceExponent.analyticOnNhd_psi (h : HasLaplaceExponent P L ψ) :
    AnalyticOnNhd ℝ ψ (Ioi 0) := by
  let F : ℂ → ℂ := fun z ↦ ∫ ω, Complex.exp (z * (L 1 ω : ℂ)) ∂P
  have hLc : Measurable (fun ω ↦ (L 1 ω : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (h.isLevyProcess.measurable_eval zero_le_one)
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := fun z₀ hz₀ ↦ by
    have hz₀_pos : 0 < z₀.re := hz₀; have ha : 0 < z₀.re / 4 := by positivity
    have h_meas (z : ℂ) : AEStronglyMeasurable (fun ω ↦ Complex.exp (z * (L 1 ω : ℂ))) P :=
      (Complex.continuous_exp.measurable.comp (measurable_const.mul hLc)).aestronglyMeasurable
    have h_deriv_le : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball z₀ (z₀.re / 2),
        ‖(L 1 ω : ℂ) * Complex.exp (z * (L 1 ω : ℂ))‖ ≤
          (z₀.re / 4)⁻¹ * (Real.exp ((z₀.re / 4) * L 1 ω) + Real.exp ((2 * z₀.re) * L 1 ω)) :=
      ae_of_all _ fun ω z hz ↦ by
        have hre := abs_lt.mp (re_dist_lt_of_mem_ball hz)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (z * (L 1 ω : ℂ)).re = z.re * L 1 ω by simp]
        have haux {y d c : ℝ} (hy : 0 ≤ y) (hd : z₀.re / 4 ≤ d) :
            y * Real.exp (c - d * y) ≤ (z₀.re / 4)⁻¹ * Real.exp c := by
          rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp c), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) hy).trans (mul_exp_neg_le_inv ha))
            (Real.exp_nonneg _)
        rcases le_total 0 (L 1 ω) with hx | hx
        · rw [abs_of_nonneg hx,
            show z.re * L 1 ω = 2 * z₀.re * L 1 ω - (2 * z₀.re - z.re) * L 1 ω by ring]
          have h2 := haux (c := 2 * z₀.re * L 1 ω) (d := 2 * z₀.re - z.re) hx (by linarith)
          nlinarith [Real.exp_pos ((z₀.re / 4) * L 1 ω), inv_pos.mpr ha]
        · rw [abs_of_nonpos hx,
            show z.re * L 1 ω = z₀.re / 4 * L 1 ω - (z.re - z₀.re / 4) * (-L 1 ω) by ring]
          have h2 := haux (c := z₀.re / 4 * L 1 ω) (d := z.re - z₀.re / 4)
            (neg_nonneg.mpr hx) (by linarith)
          nlinarith [Real.exp_pos ((2 * z₀.re) * L 1 ω), inv_pos.mpr ha]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ (half_pos hz₀_pos)) (Eventually.of_forall h_meas)
      ((h.integrable_exp zero_le_one hz₀_pos.le).mono' (h_meas z₀)
        (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp]))
      (hLc.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul hLc))).aestronglyMeasurable h_deriv_le
      (((h.integrable_exp zero_le_one ha.le).add
        (h.integrable_exp zero_le_one (by positivity : (0 : ℝ) ≤ 2 * z₀.re))).const_mul _)
      (ae_of_all _ fun ω z _ ↦ by simpa [mul_comm] using
        ((hasDerivAt_id z).mul_const (L 1 ω : ℂ)).cexp)).2.differentiableAt.differentiableWithinAt
  have hre_eq : ∀ w ∈ Ioi (0 : ℝ), (F w).re = Real.exp (ψ w) := fun w hw ↦ by
    rw [show F w = ((∫ ω, Real.exp (w * L 1 ω) ∂P : ℝ) : ℂ) from (integral_congr_ae
        (ae_of_all _ fun _ ↦ by simp [Complex.ofReal_exp])).trans integral_ofReal,
      Complex.ofReal_re, h.integral_exp_eq zero_le_one hw.le, one_mul]
  exact ((analyticOnNhd_re_ofReal_Ioi hF_diff).log fun w hw ↦
    (hre_eq w hw).symm ▸ Real.exp_pos _).congr isOpen_Ioi fun w hw ↦ by
      rw [hre_eq w hw, Real.log_exp]

/-- For any real càdlàg Lévy process `L` and `q > 0`, the Laplace transform of the running infimum
at an independent `Exp(q)` horizon is real-analytic on `(0, ∞)`. -/
theorem IsLevyProcess.analyticOnNhd_laplace_sInf_exp (h : IsLevyProcess P L) {q : ℝ} (hq : 0 < q) :
    AnalyticOnNhd ℝ
      (fun w : ℝ ↦ ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ∂P) (Ioi 0) := by
  have hP := h.isProbabilityMeasure
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ)); let μ : Measure (ℝ × Ω) := μt.prod P
  let I : ℝ × Ω → ℝ := fun p ↦ sInf ((L · p.2) '' Icc 0 (max p.1 0))
  have hI_m : Measurable I := (measurable_sInf_uncurry h).comp measurable_swap
  have hIc : Measurable (fun p ↦ (I p : ℂ)) := Complex.continuous_ofReal.measurable.comp hI_m
  have hqt_m : Measurable (fun p : ℝ × Ω ↦ ((q * Real.exp (-q * p.1) : ℝ) : ℂ)) := by fun_prop
  have hI0 (p : ℝ × Ω) : I p ≤ 0 := sInf_Icc_nonpos h (le_max_right p.1 0) p.2
  let G (z : ℂ) (p : ℝ × Ω) : ℂ := ((q * Real.exp (-q * p.1) : ℝ) : ℂ) * Complex.exp (z * (I p : ℂ))
  have hqt_int : Integrable (fun t : ℝ ↦ q * Real.exp (-q * t)) μt := integrableOn_exp_neg_const hq
  have hF_diff : DifferentiableOn ℂ (fun z ↦ ∫ p, G z p ∂μ) {z : ℂ | 0 < z.re} := fun z₀ hz₀ ↦ by
    have hz₀_pos : 0 < z₀.re := hz₀; have hr : 0 < z₀.re / 2 := half_pos hz₀_pos
    have h_meas (z : ℂ) : AEStronglyMeasurable (G z) μ :=
      (hqt_m.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul hIc))).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
      (Eventually.of_forall h_meas)
      ((hqt_int.mul_prod (integrable_const (1 : ℝ))).mono' (h_meas z₀) (ae_of_all _ fun p ↦ by
        simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, mul_one,
          abs_of_pos hq, abs_of_pos (Real.exp_pos _),
          show (z₀ * (I p : ℂ)).re = z₀.re * I p by simp]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz₀_pos.le (hI0 p)))))
      (hqt_m.mul (hIc.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul hIc)))).aestronglyMeasurable
      (ae_of_all _ fun p z hz ↦ by
        have hz_lo : z₀.re / 2 < z.re := by linarith [(abs_lt.mp (re_dist_lt_of_mem_ball hz)).1]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq.le (Real.exp_nonneg _)),
          abs_of_nonpos (hI0 p), Complex.norm_exp, show (z * (I p : ℂ)).re = z.re * I p by simp]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [hI0 p])) (neg_nonneg.mpr (hI0 p))).trans (mul_exp_neg_le_inv hr))
          (by positivity))
      (hqt_int.mul_prod (integrable_const (z₀.re / 2)⁻¹))
      (ae_of_all _ fun p z _ ↦ ((by simpa [mul_comm] using
        ((hasDerivAt_id z).mul_const (I p : ℂ)).cexp : HasDerivAt
          (fun w : ℂ ↦ Complex.exp (w * (I p : ℂ)))
          ((I p : ℂ) * Complex.exp (z * (I p : ℂ))) z).const_mul _))).2.differentiableAt
      |>.differentiableWithinAt
  refine (analyticOnNhd_re_ofReal_Ioi hF_diff).congr isOpen_Ioi fun w hw ↦ ?_
  have hreal_int : Integrable (fun p : ℝ × Ω ↦ q * Real.exp (-q * p.1) * Real.exp (w * I p)) μ :=
    (hqt_int.mul_prod (integrable_const (1 : ℝ))).mono'
      (((by fun_prop : Measurable fun p : ℝ × Ω ↦ q * Real.exp (-q * p.1)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hI_m))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity), mul_one]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw.le (hI0 p))))
  rw [show (∫ p, G w p ∂μ) = ((∫ p, q * Real.exp (-q * p.1) * Real.exp (w * I p) ∂μ : ℝ) : ℂ) from
      (integral_congr_ae (ae_of_all _ fun p ↦ by
        simp [G, ← Complex.ofReal_mul, ← Complex.ofReal_exp])).trans integral_ofReal,
    Complex.ofReal_re, integral_prod _ hreal_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    simp only [I, max_eq_left ht.le, integral_const_mul]

/-! ### Section 2: Dyadic Approximation and Continuous Wiener–Hopf Factorization -/

/-- **Time-reversal duality for drawdown and running infimum**: for any real càdlàg Lévy process `L`
and `t ≥ 0`, `L t - sSup ((L · ω) '' [0, t])` has the same distribution as
`sInf ((L · ω) '' [0, t])`. -/
theorem IsLevyProcess.identDistrib_sub_sSup_eq_sInf (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ L t ω - sSup ((L · ω) '' Icc 0 t))
      (fun ω ↦ sInf ((L · ω) '' Icc 0 t)) P P := by
  convert ((isLevyProcess_neg h).identDistrib_sSup_sub_eq_sSup ht).comp measurable_neg using 1
  · ext ω; simp only [Function.comp_def]
    have hbdd := (bdd_image_Icc_of_cadlag h ht ω).1
    have hne : ((L · ω) '' Icc 0 t).Nonempty := ⟨L 0 ω, 0, ⟨le_rfl, ht⟩, rfl⟩
    rw [show (fun s ↦ -L t ω - -L s ω) '' Icc 0 t = (fun y ↦ y - L t ω) '' ((L · ω) '' Icc 0 t) by
      ext z; simp only [sub_neg_eq_add, mem_image, mem_Icc, exists_exists_and_eq_and]
      exact ⟨fun ⟨x, hx, h1⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h1⟩ ↦ ⟨x, hx, by linarith⟩⟩,
      show sSup ((fun y ↦ y - L t ω) '' ((L · ω) '' Icc 0 t)) = sSup ((L · ω) '' Icc 0 t) - L t ω
        from le_antisymm (csSup_le (hne.image _) fun _ ⟨_, hy, h1⟩ ↦
            h1 ▸ sub_le_sub_right (le_csSup hbdd hy) _)
          (sub_le_iff_le_add.mpr (csSup_le hne fun y hy ↦ by
            rw [← sub_le_iff_le_add]; obtain ⟨M, hM⟩ := hbdd
            exact le_csSup ⟨M - L t ω, fun _ ⟨_, hu, h1⟩ ↦ h1 ▸ sub_le_sub_right (hM hu) _⟩
              ⟨y, hy, rfl⟩))]
    ring
  · ext ω; simp [sInf_Icc_eq_neg_sSup]

private def dyadicInc (L : ℝ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  L (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω - L ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω

private lemma walkSum_dyadicInc (h : IsLevyProcess P L) (n k : ℕ) (ω : Ω) :
    walkSum (dyadicInc L n) k ω = L ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω := by
  induction k with
  | zero => simp [h.zero_apply ω]
  | succ m ih => simp [walkSum_succ, ih, dyadicInc]

private lemma measurable_walkMax_dyadicInc (h : IsLevyProcess P L) (n k : ℕ) :
    Measurable (walkMax (dyadicInc L n) k) := by
  induction k with
  | zero => exact (show walkMax (dyadicInc L n) 0 = fun _ ↦ 0 by ext; simp) ▸ measurable_const
  | succ m ih =>
    exact (show walkMax (dyadicInc L n) (m + 1) =
        fun ω ↦ max (walkMax (dyadicInc L n) m ω) (walkSum (dyadicInc L n) (m + 1) ω) by
          ext; simp) ▸ ih.sup (Finset.measurable_sum _ fun _ _ ↦
            (h.measurable_eval (by positivity)).sub (h.measurable_eval (by positivity)))

private lemma iIndepFun_dyadicInc (h : IsLevyProcess P L) (n : ℕ) :
    iIndepFun (dyadicInc L n) P := by
  have hP := h.isProbabilityMeasure; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets; let M : ℕ := S.sup id + 1; let δ : ℝ := ((2 : ℝ) ^ n)⁻¹
  let τ : Fin (M + 1) → ℝ≥0 := fun j ↦ ⟨(j.val : ℝ) * δ, by positivity⟩
  let S' : Finset (Fin M) := S.attach.map
    ⟨fun x ↦ ⟨x.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) x.property)⟩,
      fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)⟩
  have hS' := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (h.hasIndepIncrements M τ
    fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity))) S'
    (sets := fun i ↦ sets i.val) fun i hi ↦ by
      rcases Finset.mem_map.mp hi with ⟨x, _, rfl⟩; exact hsets x.val x.property
  simp_rw [show ∀ i : Fin M, (fun ω ↦ L (τ i.succ : ℝ) ω - L (τ i.castSucc : ℝ) ω) =
      dyadicInc L n i.val from fun i ↦ by ext ω; simp [τ, dyadicInc, δ, Nat.cast_add]; rfl] at hS'
  rw [show (⋂ i ∈ S, dyadicInc L n i ⁻¹' sets i) = ⋂ i ∈ S', dyadicInc L n i.val ⁻¹' sets i.val by
        ext ω; simp only [mem_iInter, mem_preimage, S', Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists, forall_exists_index]
        exact ⟨fun h1 _ x hx hfx ↦ hfx ▸ h1 x hx, fun h1 x hx ↦ h1 _ x hx rfl⟩,
      show ∏ i ∈ S, P (dyadicInc L n i ⁻¹' sets i) =
          ∏ i ∈ S', P (dyadicInc L n i.val ⁻¹' sets i.val)
        by rw [Finset.prod_map]; exact (Finset.prod_attach S _).symm, hS']

private lemma identDistrib_dyadicInc (h : IsLevyProcess P L) (n k : ℕ) :
    IdentDistrib (dyadicInc L n k) (dyadicInc L n 0) P P := by
  let δ : ℝ := ((2 : ℝ) ^ n)⁻¹
  have h1 := h.identDistrib_sub (s := (k : ℝ) * δ) (t := ((k + 1 : ℕ) : ℝ) * δ)
    (by positivity) (by push_cast; linarith [show (0 : ℝ) ≤ δ by positivity])
  rw [show ((k + 1 : ℕ) : ℝ) * δ - (k : ℝ) * δ = δ by push_cast; ring] at h1
  rwa [show dyadicInc L n 0 = L δ by ext ω; simp [dyadicInc, δ, h.zero_apply ω]]

private lemma walkMax_dyadic_le_sSup (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (ω : Ω) :
    walkMax (dyadicInc L n) ⌊t * (2 : ℝ) ^ n⌋₊ ω ≤ sSup ((L · ω) '' Icc 0 t) :=
  Finset.sup'_le _ _ fun j hj ↦ by
    rw [walkSum_dyadicInc h n j ω]
    exact le_csSup (bdd_image_Icc_of_cadlag h ht ω).1 ⟨_, ⟨by positivity,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (by positivity)).trans (dyadic_floor_bounds ht n).2⟩, rfl⟩

private lemma tendsto_walkMax_dyadic (h : IsLevyProcess P L) {t : ℝ} (ht : 0 < t) {ω : Ω}
    (hcont : ContinuousAt (L · ω) t) :
    Tendsto (fun n : ℕ ↦ walkMax (dyadicInc L n) ⌊t * (2 : ℝ) ^ n⌋₊ ω) atTop
      (𝓝 (sSup ((L · ω) '' Icc 0 t))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨s, ⟨hs0, hst⟩, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
    (s := (L · ω) '' Icc 0 t) ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩ (sub_lt_self _ (half_pos hε))
  have hfin (n j : ℕ) (hj : j ≤ ⌊t * (2 : ℝ) ^ n⌋₊)
      (hL : dist (L ((j : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω) (L s ω) < ε / 2) :
      dist (walkMax (dyadicInc L n) ⌊t * (2 : ℝ) ^ n⌋₊ ω) (sSup ((L · ω) '' Icc 0 t)) < ε := by
    rw [Real.dist_eq] at hL
    have hge := (walkSum_dyadicInc h n j ω).symm.trans_le (walkSum_le_walkMax _ hj ω)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (walkMax_dyadic_le_sSup h ht.le n ω))]
    linarith [(abs_lt.mp hL).1]
  rcases eq_or_lt_of_le hst with rfl | hslt
  · obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    exact ⟨N, fun n hn ↦ hfin n _ le_rfl (hc (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (dyadic_floor_bounds ht.le n).2)]
      linarith [(dyadic_floor_bounds ht.le n).1, pow_two_inv_lt hδ hN hn]))⟩
  · obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω) hs0) (ε / 2)
      (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ (t - s)); refine ⟨N, fun n hn ↦ ?_⟩
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hstep := pow_two_inv_lt (lt_min hδ (sub_pos.mpr hslt)) hN hn
    have hbd := dyadic_floor_bounds hs0 n; set j : ℕ := ⌊s * (2 : ℝ) ^ n⌋₊ + 1
    have hs_lt : s < (j : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by simp [j, add_mul]; linarith [hbd.1]
    have hj_le : (j : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ s + ((2 : ℝ) ^ n)⁻¹ := by
      simp [j, add_mul]; linarith [hbd.2]
    refine hfin n j (Nat.le_floor ?_) (hc hs_lt.le (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lt.le)]
      linarith [min_le_left δ (t - s)]))
    have h1 : (j : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n ≤ t * (2 : ℝ) ^ n := by
      gcongr; linarith [min_le_right δ (t - s)]
    rwa [inv_mul_cancel_right₀ h2n.ne'] at h1

private lemma pairwise_disjoint_dyadic {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Disjoint on fun k : ℕ ↦ Ico ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) ∧
      Pairwise (Disjoint on fun k : ℕ ↦ Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) := by
  have haux {i j : ℕ} (hij : i < j) : (((i + 1 : ℕ) : ℝ) * δ) ≤ (j : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) hδ.le
  have hdisj {I : ℕ → Set ℝ} (hsep : ∀ {i j x}, i < j → x ∈ I i → x ∈ I j → False) :
      Pairwise (Disjoint on I) := fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
    hij.lt_or_gt.elim (fun h ↦ hsep h hi hj) (fun h ↦ hsep h hj hi)
  exact ⟨hdisj fun h hi hj ↦ by linarith [hi.2, hj.1, haux h],
    hdisj fun h hi hj ↦ by linarith [hi.2, hj.1, haux h]⟩

private lemma integral_exp_step_eq_tsum {q δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * a ⌊t / δ⌋₊) (Ioi 0) volume) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * a ⌊t / δ⌋₊ =
      (1 - Real.exp (-q * δ)) * ∑' k : ℕ, Real.exp (-q * δ) ^ k * a k := by
  have hpart : Ici (0 : ℝ) = ⋃ k : ℕ, Ico ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Ico]
    exact ⟨fun ht ↦ ⟨⌊t / δ⌋₊, (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
        hδ.le).trans_eq (div_mul_cancel₀ t hδ.ne'), (div_mul_cancel₀ t hδ.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right (by push_cast; exact Nat.lt_floor_add_one _) hδ)⟩,
      fun ⟨_, hk, _⟩ ↦ le_trans (by positivity) hk⟩
  rw [setIntegral_congr_set Ioi_ae_eq_Ici, hpart, integral_iUnion (fun _ ↦ measurableSet_Ico)
    (pairwise_disjoint_dyadic hδ).1 (hpart ▸ (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hint),
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [setIntegral_congr_fun (g := fun t ↦ q * Real.exp (-q * t) * a k) measurableSet_Ico
      (fun t ht ↦ by
        congr 2; rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hδ.le)]
        exact ⟨(le_div_iff₀ hδ).mpr ht.1, (div_lt_iff₀ hδ).mpr (by push_cast at ht; exact ht.2)⟩),
    integral_mul_const, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by push_cast; nlinarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -Real.exp (-q * s))
      (fun t _ ↦ (((hasDerivAt_id t).const_mul (-q)).exp.neg).congr_deriv (by dsimp [id]; ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ q * Real.exp (-q * t)).intervalIntegrable _ _),
    ← Real.exp_natCast_mul,
    show Real.exp (-q * ((k : ℝ) * δ)) = Real.exp ((k : ℝ) * (-q * δ)) by congr 1; ring,
    show Real.exp (-q * (((k + 1 : ℕ) : ℝ) * δ)) =
      Real.exp ((k : ℝ) * (-q * δ)) * Real.exp (-q * δ) by
        rw [← Real.exp_add]; congr 1; push_cast; ring]
  ring

private lemma tendsto_geom_tsum_dyadic [IsProbabilityMeasure P] {q C : ℝ} (hq : 0 < q)
    {U : ℕ → ℕ → Ω → ℝ} {V : ℝ → Ω → ℝ}
    (hUm : ∀ n k, Measurable (U n k)) (hUbd : ∀ n k ω, |U n k ω| ≤ C)
    (hlim : ∀ t ∈ Ioi (0 : ℝ), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ U n ⌊t * (2 : ℝ) ^ n⌋₊ ω) atTop (𝓝 (V t ω))) :
    Tendsto (fun n : ℕ ↦ (1 - Real.exp (-q * ((2 : ℝ) ^ n)⁻¹)) *
        ∑' k : ℕ, Real.exp (-q * ((2 : ℝ) ^ n)⁻¹) ^ k * ∫ ω, U n k ω ∂P) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, V t ω ∂P)) := by
  have hm (n : ℕ) : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, U n ⌊t / ((2 : ℝ) ^ n)⁻¹⌋₊ ω ∂P) :=
    (by fun_prop : Measurable fun t : ℝ ↦ q * Real.exp (-q * t)).mul
      ((Measurable.of_discrete (f := fun k : ℕ ↦ ∫ ω, U n k ω ∂P)).comp
        (Nat.measurable_floor.comp (measurable_id.div_const _)))
  have hbd (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖q * Real.exp (-q * t) * ∫ ω, U n ⌊t / ((2 : ℝ) ^ n)⁻¹⌋₊ ω ∂P‖ ≤
        q * Real.exp (-q * t) * C := ae_of_all _ fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hq.le (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
      ((integral_mono (Integrable.of_bound (hUm n _).aestronglyMeasurable C
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hUbd n _ ω)).abs (integrable_const C)
        (fun ω ↦ hUbd n _ ω)).trans (by simp))) (by positivity)
  have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * C) (Ioi 0) volume :=
    (integrableOn_exp_neg_const hq).mul_const C
  refine (tendsto_integral_of_dominated_convergence _ (fun n ↦ (hm n).aestronglyMeasurable) hdom
    hbd ?_).congr fun n ↦ integral_exp_step_eq_tsum (q := q) (by positivity)
      (a := fun k ↦ ∫ ω, U n k ω ∂P) (hdom.mono' (hm n).aestronglyMeasurable (hbd n))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine Tendsto.const_mul _ ?_; simp_rw [div_inv_eq_mul]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hUm n _).aestronglyMeasurable) (integrable_const C)
    (fun n ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hUbd n _ ω) (hlim t ht)

/-- **Continuous-time Wiener–Hopf factorization for bounded continuous test functions**: for any
real càdlàg Lévy process `L`, `q > 0`, and bounded continuous `f, g : ℝ → ℝ`, at an independent
`Exp(q)` horizon the running supremum `M` and drawdown `L - M` are independent, and `L - M` has
the same law as the running infimum `I`. -/
theorem IsLevyProcess.wienerHopf_bounded_factorization (h : IsLevyProcess P L) {q : ℝ} (hq : 0 < q)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (sSup ((L · ω) '' Icc 0 t)) * g (L t ω - sSup ((L · ω) '' Icc 0 t)) ∂P) =
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f (sSup ((L · ω) '' Icc 0 t)) ∂P) *
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, g (sInf ((L · ω) '' Icc 0 t)) ∂P) := by
  have hP := h.isProbabilityMeasure
  obtain ⟨Cf, hCf⟩ := hfb; obtain ⟨Cg, hCg⟩ := hgb
  let M_n (n k : ℕ) (ω : Ω) := walkMax (dyadicInc L n) k ω
  let D_n (n k : ℕ) (ω : Ω) := walkSum (dyadicInc L n) k ω - M_n n k ω
  let M (t : ℝ) (ω : Ω) := sSup ((L · ω) '' Icc 0 t); let D (t : ℝ) (ω : Ω) := L t ω - M t ω
  have hMm (n k : ℕ) : Measurable (M_n n k) := measurable_walkMax_dyadicInc h n k
  have hDm (n k : ℕ) : Measurable (D_n n k) :=
    ((by convert h.measurable_eval (t := (k : ℝ) * ((2 : ℝ) ^ n)⁻¹) (by positivity) using 1
         ext ω; exact walkSum_dyadicInc h n k ω : Measurable (walkSum (dyadicInc L n) k)).sub
      (hMm n k))
  have hlim {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {Cu Cv : ℝ}
      (hCu : ∀ x, |u x| ≤ Cu) (hCv : ∀ x, |v x| ≤ Cv) :=
    tendsto_geom_tsum_dyadic (P := P) hq (C := Cu * Cv)
      (U := fun n k ω ↦ u (M_n n k ω) * v (D_n n k ω)) (V := fun t ω ↦ u (M t ω) * v (D t ω))
      (fun n k ↦ (hu.measurable.comp (hMm n k)).mul (hv.measurable.comp (hDm n k)))
      (fun _ _ _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hCu _) (hCv _) (abs_nonneg _) ((abs_nonneg _).trans (hCu 0)))
      (fun t ht ↦ (h.ae_continuousAt ht).mono fun ω hω ↦
        (hu.continuousAt.tendsto.comp (tendsto_walkMax_dyadic h ht hω)).mul
          (hv.continuousAt.tendsto.comp ((show Tendsto
              (fun n : ℕ ↦ walkSum (dyadicInc L n) ⌊t * (2 : ℝ) ^ n⌋₊ ω) atTop (𝓝 (L t ω)) by
            simp_rw [walkSum_dyadicInc h]
            exact hω.tendsto.comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
              (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
                (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))))
              tendsto_const_nhds (fun n ↦ (dyadic_floor_bounds ht.le n).1.le)
              (fun n ↦ (dyadic_floor_bounds ht.le n).2))).sub (tendsto_walkMax_dyadic h ht hω))))
  have h1b : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hlim_F := by simpa only [mul_one] using hlim hf continuous_const hCf h1b
  have hlim_G := by simpa only [one_mul] using hlim continuous_const hg h1b hCg
  rw [tendsto_nhds_unique (hlim hf hg hCf hCg) ((hlim_F.mul hlim_G).congr fun n ↦ by
    have hδ : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
    exact (discrete_wienerHopf_factorization
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
      (iIndepFun_dyadicInc h n) (identDistrib_dyadicInc h n)
      hf.measurable hg.measurable ⟨Cf, hCf⟩ ⟨Cg, hCg⟩).symm)]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _
    ((h.identDistrib_sub_sSup_eq_sInf ht.le).comp hg.measurable).integral_eq

/-- **Continuous-time Wiener–Hopf characteristic function factorization**: for any real càdlàg Lévy
process `L`, `q > 0`, and `ξ : ℝ`, the characteristic function of `L` at an independent `Exp(q)`
horizon factors as the product of the characteristic functions of the running supremum and the
running infimum. -/
theorem IsLevyProcess.wienerHopf_charFun_factorization (h : IsLevyProcess P L) {q : ℝ} (hq : 0 < q)
    (ξ : ℝ) :
    (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (L t ω : ℂ)) ∂P) =
      (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * ((sSup ((L · ω) '' Icc 0 t) : ℝ) : ℂ)) ∂P) *
      (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * ((sInf ((L · ω) '' Icc 0 t) : ℝ) : ℂ)) ∂P) := by
  have hP := h.isProbabilityMeasure
  let B (u : ℝ → ℝ) : Prop := Continuous u ∧ ∀ x, |u x| ≤ 1
  let c (x : ℝ) := Real.cos (ξ * x); let s (x : ℝ) := Real.sin (ξ * x)
  have hc : B c := ⟨by fun_prop, fun _ ↦ Real.abs_cos_le_one _⟩
  have hs : B s := ⟨by fun_prop, fun _ ↦ Real.abs_sin_le_one _⟩
  let M (t : ℝ) (ω : Ω) := sSup ((L · ω) '' Icc 0 t); let D (t : ℝ) (ω : Ω) := L t ω - M t ω
  let I (t : ℝ) (ω : Ω) := sInf ((L · ω) '' Icc 0 t)
  let E (Y : ℝ → Ω → ℝ) (u : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, u (Y t ω) ∂P
  have hM_m := measurable_sSup_uncurry h; have hI_m := measurable_sInf_uncurry h
  have h_decomp {Y : ℝ → Ω → ℝ} (hYm : Measurable (fun p : Ω × ℝ ↦ Y (max p.2 0) p.1)) :
      (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (Y t ω : ℂ)) ∂P) =
      (E Y c : ℂ) + Complex.I * (E Y s : ℂ) := by
    have hω (t : ℝ) (ht : 0 ≤ t) {u : ℝ → ℝ} (hu : B u) :
        Integrable (fun ω ↦ ((u (Y t ω) : ℝ) : ℂ)) P :=
      Integrable.of_bound (Complex.continuous_ofReal.measurable.comp (hu.1.measurable.comp
        (by convert hYm.comp (measurable_id.prodMk (measurable_const (a := t))) using 1
            ext ω; simp [max_eq_left ht]))).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by simpa [Complex.norm_real] using hu.2 _)
    have ht_int {u : ℝ → ℝ} (hu : B u) :
        IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * ∫ ω, u (Y t ω) ∂P) (Ioi 0) volume :=
      (integrableOn_exp_neg_integral_of_bound (P := P) hq (hu.1.measurable.comp hYm)
        (fun _ ↦ hu.2 _)).congr_fun
        (fun _ ht ↦ by simp [max_eq_left ht.le]) measurableSet_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          have h1 : ∫ ω, ((c (Y t ω) : ℝ) : ℂ) ∂P = ((∫ ω, c (Y t ω) ∂P : ℝ) : ℂ) := integral_ofReal
          have h2 : ∫ ω, ((s (Y t ω) : ℝ) : ℂ) ∂P = ((∫ ω, s (Y t ω) ∂P : ℝ) : ℂ) := integral_ofReal
          rw [show (fun ω ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t ω : ℂ))) =
              fun ω ↦ ((c (Y t ω) : ℝ) : ℂ) + Complex.I * ((s (Y t ω) : ℝ) : ℂ) by
                ext ω; rw [show Complex.I * (ξ : ℂ) * (Y t ω : ℂ) =
                  ((ξ * Y t ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring,
            integral_add (hω t ht.le hc) ((hω t ht.le hs).const_mul _), integral_const_mul, h1, h2],
      show (fun t : ℝ ↦ ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        (((∫ ω, c (Y t ω) ∂P : ℝ) : ℂ) + Complex.I * ((∫ ω, s (Y t ω) ∂P : ℝ) : ℂ))) =
        fun t : ℝ ↦ ((q * Real.exp (-q * t) * ∫ ω, c (Y t ω) ∂P : ℝ) : ℂ) +
          Complex.I * ((q * Real.exp (-q * t) * ∫ ω, s (Y t ω) ∂P : ℝ) : ℂ) by ext; push_cast; ring,
      integral_add (Integrable.ofReal (ht_int hc)) ((Integrable.ofReal (ht_int hs)).const_mul _),
      integral_const_mul]
    have h3 : (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) * ∫ ω, c (Y t ω) ∂P : ℝ) : ℂ)) =
        (E Y c : ℂ) := integral_ofReal
    have h4 : (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) * ∫ ω, s (Y t ω) ∂P : ℝ) : ℂ)) =
        (E Y s : ℂ) := integral_ofReal
    rw [h3, h4]
  have h_trig {w u₁ v₁ u₂ v₂ : ℝ → ℝ} (ε : ℝ) (hu₁ : B u₁) (hv₁ : B v₁) (hu₂ : B u₂) (hv₂ : B v₂)
      (hpt : ∀ x y, w (x + y) = u₁ x * v₁ y + ε * (u₂ x * v₂ y)) :
      E L w = E M u₁ * E I v₁ + ε * (E M u₂ * E I v₂) := by
    dsimp only [E]
    rw [← h.wienerHopf_bounded_factorization hq hu₁.1 hv₁.1 ⟨1, hu₁.2⟩ ⟨1, hv₁.2⟩,
      ← h.wienerHopf_bounded_factorization hq hu₂.1 hv₂.1 ⟨1, hu₂.2⟩ ⟨1, hv₂.2⟩]
    have hmb {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
    have hpt_t {u v : ℝ → ℝ} (hu : B u) (hv : B v) :
        IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * ∫ ω, u (M t ω) * v (D t ω) ∂P)
          (Ioi 0) volume :=
      (integrableOn_exp_neg_integral_of_bound (P := P) hq
        ((hu.1.measurable.comp hM_m).mul (hv.1.measurable.comp (h.measurable_uncurry.sub hM_m)))
        (fun _ ↦ hmb (hu.2 _) (hv.2 _))).congr_fun
        (fun _ ht ↦ by simp [max_eq_left ht.le, M, D]) measurableSet_Ioi
    have hpt_ω {u v : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu : B u) (hv : B v) :
        Integrable (fun ω ↦ u (M t ω) * v (D t ω)) P :=
      Integrable.of_bound ((hu.1.measurable.comp (h.measurable_sSup_Icc ht)).mul
        (hv.1.measurable.comp ((h.measurable_eval ht).sub
          (h.measurable_sSup_Icc ht)))).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hmb (hu.2 _) (hv.2 _))
    rw [← integral_const_mul ε, ← integral_add (hpt_t hu₁ hv₁) ((hpt_t hu₂ hv₂).const_mul ε)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [show ε * (q * Real.exp (-q * t) * ∫ ω, u₂ (M t ω) * v₂ (D t ω) ∂P) =
          q * Real.exp (-q * t) * (ε * ∫ ω, u₂ (M t ω) * v₂ (D t ω) ∂P) by ring, ← mul_add,
      ← integral_const_mul ε,
      ← integral_add (hpt_ω ht.le hu₁ hv₁) ((hpt_ω ht.le hu₂ hv₂).const_mul ε)]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [show L t ω = M t ω + D t ω by dsimp only [M, D]; ring]; exact hpt _ _))
  rw [h_decomp (Y := L) h.measurable_uncurry, h_decomp (Y := M) hM_m, h_decomp (Y := I) hI_m,
    h_trig (-1) hc hc hs hs (fun _ _ ↦ by dsimp only [c, s]; rw [mul_add, Real.cos_add]; ring),
    h_trig 1 hs hc hc hs (fun _ _ ↦ by dsimp only [c, s]; rw [mul_add, Real.sin_add]; ring)]
  push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- If `L` has Laplace exponent `ψ` and `ψ θ = q > 0` with `0 ≤ w < θ`, then
`exp (w * sSup ((L · ω) '' [0, t]))` is integrable for every `t ≥ 0`. -/
theorem HasLaplaceExponent.integrable_exp_mul_sSup_Icc (h : HasLaplaceExponent P L ψ)
    {q θ w : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (hw0 : 0 ≤ w) (hwθ : w < θ)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (w * sSup ((L · ω) '' Icc 0 t))) P := by
  refine ⟨(Real.continuous_exp.measurable.comp
    (measurable_const.mul (h.isLevyProcess.measurable_sSup_Icc ht))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_nonneg _)).trans_lt ?_
  by_contra htop; push Not at htop; have heq := top_unique htop
  have hge (s : ℝ) (hs : s ∈ Ioi t) : ENNReal.ofReal (q * Real.exp (-q * s)) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (w * sSup ((L · ω) '' Icc 0 s))) ∂P) = ⊤ := by
    have hmono : ∫⁻ ω, ENNReal.ofReal (Real.exp (w * sSup ((L · ω) '' Icc 0 s))) ∂P = ⊤ :=
      top_unique (heq ▸ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sSup_Icc_mono h.isLevyProcess ht hs.le ω) hw0)))
    rw [hmono, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  have hI : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * s)) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (w * sSup ((L · ω) '' Icc 0 s))) ∂P) = ⊤ :=
    top_unique (((by rw [setLIntegral_const, Real.volume_Ioi, ENNReal.top_mul_top] :
      (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioi t, (⊤ : ℝ≥0∞)).trans
        (setLIntegral_congr_fun measurableSet_Ioi hge).symm).trans_le
      (lintegral_mono_set (Ioi_subset_Ioi ht)))
  rw [h.lintegral_exp_neg_exp_mul_sSup_eq hq hθ hψθ hw0 hwθ] at hI; exact ENNReal.ofReal_ne_top hI

private lemma integrableOn_exp_neg_exp_mul_sSup (h : HasLaplaceExponent P L ψ)
    {q θ w : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (hw0 : 0 ≤ w) (hwθ : w < θ) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, Real.exp (w * sSup ((L · ω) '' Icc 0 t)) ∂P) (Ioi 0) volume := by
  have hP := h.isProbabilityMeasure
  refine ⟨aestronglyMeasurable_exp_neg_integral q (Real.continuous_exp.measurable.comp
      ((measurable_const (a := w)).mul (measurable_sSup_uncurry h.isLevyProcess)))
      (fun _ ↦ Real.exp_nonneg _)
      (fun t ↦ h.integrable_exp_mul_sSup_Icc hq hθ hψθ hw0 hwθ (le_max_right t 0))
      (fun t ht ↦ by simp [max_eq_left ht.le]), ?_⟩
  rw [HasFiniteIntegral]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [Real.eNorm_eq_ofReal (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ Real.exp_nonneg _)), ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul_sSup_Icc hq hθ hψθ hw0 hwθ ht.le)
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]).trans_lt
    ((h.lintegral_exp_neg_exp_mul_sSup_eq hq hθ hψθ hw0 hwθ).trans_lt ENNReal.ofReal_lt_top)

/-- Bochner-integral exponential moment of the running supremum at an independent `Exp(q)` horizon:
for `ψ θ = q > 0` and `0 ≤ w < θ`, the value is `θ / (θ - w)`. -/
theorem HasLaplaceExponent.integral_exp_neg_exp_mul_sSup_eq (h : HasLaplaceExponent P L ψ)
    {q θ w : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (hw0 : 0 ≤ w) (hwθ : w < θ) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * sSup ((L · ω) '' Icc 0 t)) ∂P =
      θ / (θ - w) := by
  have hlin := h.lintegral_exp_neg_exp_mul_sSup_eq hq hθ hψθ hw0 hwθ
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (h.integrable_exp_mul_sSup_Icc hq hθ hψθ hw0 hwθ ht.le)
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_exp_mul_sSup h hq hθ hψθ hw0 hwθ)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _
          exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.exp_nonneg _))] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.exp_nonneg _))
    (div_nonneg hθ.le (sub_pos.mpr hwθ).le)).mp hlin

/-- **Continuous-time Wiener–Hopf exponential factorization**: for a spectrally negative Lévy
process with Laplace exponent `ψ`, `ψ θ = q > 0`, and `0 ≤ w < θ`, the exponential moment at an
independent `Exp(q)` horizon factors into the running-supremum and running-infimum moments. -/
theorem HasLaplaceExponent.wienerHopf_exp_factorization (h : HasLaplaceExponent P L ψ)
    {q θ w : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (hw0 : 0 ≤ w) (hwθ : w < θ) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, Real.exp (w * L t ω) ∂P) =
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * sSup ((L · ω) '' Icc 0 t)) ∂P) *
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ∂P) := by
  have hP := h.isProbabilityMeasure; have hM_m := measurable_sSup_uncurry h.isLevyProcess
  let M (t : ℝ) (ω : Ω) := sSup ((L · ω) '' Icc 0 t); let D (t : ℝ) (ω : Ω) := L t ω - M t ω
  let f (m : ℕ) (x : ℝ) := min (Real.exp (w * x)) ((m : ℝ) + 1)
  let g (y : ℝ) := Real.exp (w * min y 0)
  have hf_c (m : ℕ) : Continuous (f m) := by fun_prop
  have hg_c : Continuous g := by fun_prop
  have hg_le1 (y : ℝ) : g y ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw0 (min_le_right y 0))
  have hfac (m : ℕ) := h.isLevyProcess.wienerHopf_bounded_factorization hq (hf_c m) hg_c
    ⟨(m : ℝ) + 1, fun _ ↦ (abs_of_nonneg (le_min (Real.exp_nonneg _) (by positivity))).trans_le
      (min_le_right _ _)⟩ ⟨1, fun y ↦ (abs_of_nonneg (Real.exp_nonneg _)).trans_le (hg_le1 y)⟩
  have hlim_trunc {v : ℝ → ℝ} {V : ℝ → Ω → ℝ} (hv : Continuous v) (hvbd : ∀ y, 0 ≤ v y ∧ v y ≤ 1)
      (hVint : ∀ t ≥ 0, Integrable (V t) P)
      (hVexp : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * ∫ ω, V t ω ∂P) (Ioi 0) volume)
      (hVeq : ∀ t ≥ 0, ∀ ω, Real.exp (w * M t ω) * v (D t ω) = V t ω) :
      Tendsto (fun m : ℕ ↦ ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, f m (M t ω) * v (D t ω) ∂P) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, V t ω ∂P)) := by
    have hpt (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) : f m (M t ω) * v (D t ω) ≤ V t ω :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hvbd _).1).trans_eq (hVeq t ht ω)
    have hnn (m : ℕ) (t : ℝ) (ω : Ω) : 0 ≤ f m (M t ω) * v (D t ω) :=
      mul_nonneg (le_min (Real.exp_nonneg _) (by positivity)) (hvbd _).1
    have hint_ω (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : Integrable (fun ω ↦ f m (M t ω) * v (D t ω)) P :=
      (hVint t ht).mono' (((hf_c m).measurable.comp (h.isLevyProcess.measurable_sSup_Icc ht)).mul
        (hv.measurable.comp ((h.isLevyProcess.measurable_eval ht).sub
          (h.isLevyProcess.measurable_sSup_Icc ht)))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (hnn m t ω)).trans_le (hpt m ht ω))
    refine tendsto_integral_of_dominated_convergence _ (fun m ↦
      aestronglyMeasurable_exp_neg_integral q (((hf_c m).measurable.comp hM_m).mul
        (hv.measurable.comp (h.isLevyProcess.measurable_uncurry.sub hM_m)))
        (fun _ ↦ hnn m _ _) (fun t ↦ hint_ω m (le_max_right t 0))
        (fun t ht ↦ by simp [max_eq_left ht.le, M, D])) hVexp
      (fun m ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg (hnn m t)))]
                  exact mul_le_mul_of_nonneg_left
                    (integral_mono (hint_ω m ht.le) (hVint t ht.le) (hpt m ht.le)) (by positivity))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
            (F := fun m ω ↦ f m (M t ω) * v (D t ω)) (V t)
            (fun m ↦ (hint_ω m ht.le).aestronglyMeasurable) (hVint t ht.le)
            (fun m ↦ ae_of_all _ fun ω ↦
              (Real.norm_of_nonneg (hnn m t ω)).trans_le (hpt m ht.le ω))
            (ae_of_all _ fun ω ↦ ?_))
          obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (w * M t ω))
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
          dsimp only [f]
          rw [min_eq_left (by linarith [Nat.cast_le (α := ℝ).mpr hm]), hVeq t ht.le ω])
  have hlim_L := hlim_trunc hg_c (fun y ↦ ⟨Real.exp_nonneg _, hg_le1 y⟩)
    (fun t ht ↦ h.integrable_exp ht hw0) (IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (show -(q - ψ w) < 0 by
        linarith [h.psi_lt_of_lt hq hθ hψθ hw0 hwθ]) 0).const_mul q)
      (fun t ht ↦ by rw [h.integral_exp_eq ht.le hw0, mul_assoc, ← Real.exp_add]; congr 2; ring)
      measurableSet_Ioi) fun t ht ω ↦ by
      rw [show g (D t ω) = Real.exp (w * D t ω) by
        simp [g, D, M, min_eq_left (sub_nonpos.mpr
          (le_csSup (bdd_image_Icc_of_cadlag h.isLevyProcess ht ω).1 ⟨t, ⟨ht, le_rfl⟩, rfl⟩))],
        ← Real.exp_add]; dsimp only [M, D]; congr 1; ring
  have hlim_M : Tendsto (fun m : ℕ ↦ ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, f m (M t ω) ∂P) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, Real.exp (w * M t ω) ∂P)) := by
    simpa only [mul_one] using hlim_trunc continuous_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (fun t ht ↦ h.integrable_exp_mul_sSup_Icc hq hθ hψθ hw0 hwθ ht)
      (integrableOn_exp_neg_exp_mul_sSup h hq hθ hψθ hw0 hwθ) (fun _ _ _ ↦ mul_one _)
  rw [← show (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, g (sInf ((L · ω) '' Icc 0 t)) ∂P) =
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ∂P
      from setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ (integral_congr_ae
        (ae_of_all _ fun ω ↦ by simp [g, min_eq_left (sInf_Icc_nonpos h.isLevyProcess ht.le ω)]))]
  exact tendsto_nhds_unique hlim_L ((hlim_M.mul_const _).congr fun m ↦ (hfac m).symm)

/-! ### Section 3: Continuous-Time Spitzer Expectation Identities -/

private lemma integral_posPart_le_mul_of_Ioc (h : IsLevyProcess P L)
    (hint : ∀ t ≥ 0, Integrable (fun ω ↦ max 0 (L t ω)) P)
    {C : ℝ} (hC : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ ω, max 0 (L s ω) ∂P ≤ C * s) {s : ℝ} (hs : 0 < s) :
    ∫ ω, max 0 (L s ω) ∂P ≤ C * s := by
  let N : ℕ := ⌈s⌉₊; have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hs)
  let u : ℝ := s / (N : ℝ); have hu : 0 < u := div_pos hs hN
  let Δ (j : ℕ) (ω : Ω) := L (((j + 1 : ℕ) : ℝ) * u) ω - L ((j : ℝ) * u) ω
  have hid (j : ℕ) : IdentDistrib (Δ j) (L u) P P := by
    have h1 := h.identDistrib_sub (s := (j : ℝ) * u) (t := ((j + 1 : ℕ) : ℝ) * u)
      (by positivity) (by push_cast; linarith)
    rwa [show ((j + 1 : ℕ) : ℝ) * u - (j : ℝ) * u = u by push_cast; ring] at h1
  have hm : Measurable (fun x : ℝ ↦ max (0 : ℝ) x) := measurable_const.sup measurable_id
  have hi (j : ℕ) : Integrable (fun ω ↦ max 0 (Δ j ω)) P := by
    simpa [Function.comp_def] using ((hid j).comp hm).integrable_iff.mpr (hint u hu.le)
  calc ∫ ω, max 0 (L s ω) ∂P
      ≤ ∫ ω, ∑ j ∈ Finset.range N, max 0 (Δ j ω) ∂P :=
        integral_mono (hint s hs.le) (integrable_finsetSum _ fun j _ ↦ hi j) fun ω ↦ by
          rw [show L s ω = ∑ j ∈ Finset.range N, Δ j ω by
            rw [Finset.sum_range_sub (fun k ↦ L ((k : ℝ) * u) ω) N]
            simp [u, mul_div_cancel₀ s hN.ne', h.zero_apply ω]]
          exact max_le (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
            (Finset.sum_le_sum fun _ _ ↦ le_max_right _ _)
    _ = (N : ℝ) * ∫ ω, max 0 (L u ω) ∂P := by
        rw [integral_finsetSum _ fun j _ ↦ hi j, Finset.sum_congr rfl fun j _ ↦ by
            simpa [Function.comp_def] using ((hid j).comp hm).integral_eq,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (C * u) :=
        mul_le_mul_of_nonneg_left (hC u ⟨hu, (div_le_one hN).mpr (Nat.le_ceil s)⟩) hN.le
    _ = C * s := by dsimp only [u]; field_simp [hN.ne']

private lemma integral_right_riemann_eq_tsum {q δ : ℝ} (hδ : 0 < δ) {b : ℕ → ℝ}
    (hint : IntegrableOn (fun s : ℝ ↦ (Real.exp (-q * ((⌈s / δ⌉₊ : ℝ) * δ)) /
      ((⌈s / δ⌉₊ : ℝ) * δ)) * b ⌈s / δ⌉₊) (Ioi 0) volume) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-q * ((⌈s / δ⌉₊ : ℝ) * δ)) /
        ((⌈s / δ⌉₊ : ℝ) * δ)) * b ⌈s / δ⌉₊ =
      ∑' k : ℕ, (Real.exp (-q * δ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * b (k + 1) := by
  have hpart : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hk, _⟩ ↦ lt_of_le_of_lt (by positivity) hk⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (div_pos hs hδ)).ne'
    have h1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
    exact ⟨k, (mul_lt_mul_of_pos_right (by simpa using h1.1) hδ).trans_eq
        (div_mul_cancel₀ s hδ.ne'),
      (div_mul_cancel₀ s hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_right h1.2 hδ.le)⟩
  rw [hpart, integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_dyadic hδ).2
    (hpart ▸ hint)]
  refine tsum_congr fun k ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ hs ↦ by
        rw [(Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
          ⟨by simpa using (lt_div_iff₀ hδ).mpr hs.1, (div_le_iff₀ hδ).mpr hs.2⟩]),
    setIntegral_const, Measure.real_def, Real.volume_Ioc,
    show (((k + 1 : ℕ) : ℝ) * δ) - (k : ℝ) * δ = δ by push_cast; ring,
    ENNReal.toReal_ofReal hδ.le, smul_eq_mul, ← Real.exp_natCast_mul,
    show Real.exp (-q * (((k + 1 : ℕ) : ℝ) * δ)) = Real.exp (((k + 1 : ℕ) : ℝ) * (-q * δ)) by
      congr 1; ring]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hδ.ne', hk]

private lemma spitzer_expectation_exp_aux (h : IsLevyProcess P L) {q : ℝ} (hq : 0 < q)
    (hM_int : ∀ t ≥ 0, Integrable (fun ω ↦ sSup ((L · ω) '' Icc 0 t)) P)
    (hM_exp : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P) (Ioi 0) volume)
    {C : ℝ} (hC : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ ω, max 0 (L s ω) ∂P ≤ C * s) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P) =
      ∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P := by
  have hP := h.isProbabilityMeasure
  let M (t : ℝ) (ω : Ω) := sSup ((L · ω) '' Icc 0 t)
  let W (n k : ℕ) (ω : Ω) := walkMax (dyadicInc L n) k ω
  have hpos_int (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω ↦ max 0 (L t ω)) P :=
    (hM_int t ht).mono' ((measurable_const.sup (h.measurable_eval ht)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (le_max_left _ _)).trans_le (max_le
        (sSup_Icc_nonneg h ht ω)
        (le_csSup (bdd_image_Icc_of_cadlag h ht ω).1 ⟨t, ⟨ht, le_rfl⟩, rfl⟩)))
  have hC_all (s : ℝ) (hs : 0 < s) := integral_posPart_le_mul_of_Ioc h hpos_int hC hs
  have hC_nn : 0 ≤ C :=
    (integral_nonneg fun _ ↦ le_max_left _ _).trans (by simpa using hC_all 1 zero_lt_one)
  let δ (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹; let r (n : ℕ) (s : ℝ) : ℝ := (⌈s / δ n⌉₊ : ℝ) * δ n
  have hr_ge (n : ℕ) (s : ℝ) : s ≤ r n s := (div_mul_cancel₀ s (by positivity)).symm.trans_le
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have hr_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : r n s ≤ s + δ n :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)).trans_eq
      (by rw [add_mul, one_mul, div_mul_cancel₀ s (by positivity)])
  have hdom_r : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-q * s)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul C
  have hm_l (n : ℕ) : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t) * ∫ ω, W n ⌊t / δ n⌋₊ ω ∂P) :=
    (by fun_prop : Measurable fun t : ℝ ↦ q * Real.exp (-q * t)).mul
      ((Measurable.of_discrete (f := fun k : ℕ ↦ ∫ ω, W n k ω ∂P)).comp
        (Nat.measurable_floor.comp (measurable_id.div_const _)))
  have hm_r (n : ℕ) : Measurable (fun s : ℝ ↦
      (Real.exp (-q * r n s) / r n s) * ∫ ω, max 0 (L (r n s) ω) ∂P) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (Real.exp (-q * ((k : ℝ) * δ n)) /
      ((k : ℝ) * δ n)) * ∫ ω, max 0 (L ((k : ℝ) * δ n) ω) ∂P)).comp
      (Nat.measurable_ceil.comp (measurable_id.div_const _))
  have hl_le (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖q * Real.exp (-q * t) * ∫ ω, W n ⌊t / δ n⌋₊ ω ∂P‖ ≤
        q * Real.exp (-q * t) * ∫ ω, M t ω ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show t / δ n = t * (2 : ℝ) ^ n from div_inv_eq_mul _ _, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ walkMax_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (integral_mono ((hM_int t ht.le).mono'
      (measurable_walkMax_dyadicInc h n _).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (walkMax_nonneg _ _ _)]; exact walkMax_dyadic_le_sSup h ht.le n ω))
      (hM_int t ht.le) fun ω ↦ walkMax_dyadic_le_sSup h ht.le n ω) (by positivity)
  have hr_bd (n : ℕ) : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(Real.exp (-q * r n s) / r n s) * ∫ ω, max 0 (L (r n s) ω) ∂P‖ ≤ C * Real.exp (-q * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsr := hr_ge n s; have hrp : 0 < r n s := lt_of_lt_of_le hs hsr
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.exp_nonneg _) hrp.le)
      (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _))]
    exact ((mul_le_mul_of_nonneg_left (hC_all _ hrp)
      (div_nonneg (Real.exp_nonneg _) hrp.le)).trans_eq (by field_simp [hrp.ne'])).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC_nn)
  have hlim_l : Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, W n ⌊t / δ n⌋₊ ω ∂P) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, M t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (hm_l n).aestronglyMeasurable)
      hM_exp hl_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine Tendsto.const_mul _ ?_; simp_rw [δ, div_inv_eq_mul]
    exact tendsto_integral_of_dominated_convergence (M t)
      (fun n ↦ (measurable_walkMax_dyadicInc h n _).aestronglyMeasurable) (hM_int t ht.le)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (walkMax_nonneg _ _ _)]; exact walkMax_dyadic_le_sSup h ht.le n ω)
      ((h.ae_continuousAt ht).mono fun ω hω ↦ tendsto_walkMax_dyadic h ht hω)
  have hlim_r : Tendsto (fun n ↦ ∫ s in Ioi (0 : ℝ), (Real.exp (-q * r n s) / r n s) *
      ∫ ω, max 0 (L (r n s) ω) ∂P) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (hm_r n).aestronglyMeasurable)
      hdom_r hr_bd ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hr_lim : Tendsto (fun n ↦ r n s) atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa [δ] using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_add s)
      (fun n ↦ hr_ge n s) (fun n ↦ hr_le n hs'.le)
    refine ((Real.continuous_exp.continuousAt.tendsto.comp (hr_lim.const_mul (-q))).div hr_lim
      hs'.ne').mul (tendsto_integral_of_dominated_convergence (M (s + 1))
        (fun n ↦ (measurable_const.sup
          (h.measurable_eval (hs'.le.trans (hr_ge n s)))).aestronglyMeasurable)
        (hM_int (s + 1) (by linarith)) (fun n ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le (sSup_Icc_nonneg h (by linarith) ω) (le_csSup
            (bdd_image_Icc_of_cadlag h (by linarith) ω).1 ⟨r n s, ⟨hs'.le.trans (hr_ge n s),
              (hr_le n hs'.le).trans (by
                linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n))])
              ⟩, rfl⟩))
        (ae_of_all _ fun ω ↦ tendsto_const_nhds.max
          ((continuousWithinAt_Ici_of_cadlag (f := fun u ↦ L u ω) (h.isCadlag ω)
            hs'.le).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
              (Eventually.of_forall fun n ↦ hr_ge n s)))))
  refine tendsto_nhds_unique hlim_l (hlim_r.congr fun n ↦ ?_)
  have hδ : 0 < δ n := by positivity
  rw [integral_exp_step_eq_tsum (q := q) hδ (a := fun k ↦ ∫ ω, W n k ω ∂P)
        (hM_exp.mono' (hm_l n).aestronglyMeasurable (hl_le n)),
    integral_right_riemann_eq_tsum (q := q) hδ (b := fun k ↦ ∫ ω, max 0 (L ((k : ℝ) * δ n) ω) ∂P)
        (hdom_r.mono' (hm_r n).aestronglyMeasurable (hr_bd n)),
    spitzer_expectation_geom ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
      (iIndepFun_dyadicInc h n) (identDistrib_dyadicInc h n)
      (by rw [show dyadicInc L n 0 = L (δ n) by ext ω; simp [dyadicInc, δ, h.zero_apply ω]]
          exact hpos_int _ hδ.le)]
  exact tsum_congr fun k ↦ congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [walkSum_dyadicInc h n (k + 1) ω]))

private lemma integrable_posPart_sub_subordinator (hX : IsSubordinator P X) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ max 0 (t - X t ω)) P := by
  have hP := hX.isLevyProcess.isProbabilityMeasure
  exact Integrable.of_bound ((measurable_const (a := (0 : ℝ))).sup
    ((isLevyProcess_id_sub hX.isLevyProcess).measurable_eval ht)).aestronglyMeasurable t
    (ae_of_all _ fun ω ↦ by
      change ‖max 0 (t - X t ω)‖ ≤ t; rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le ht (by linarith [hX.nonneg ω ht]))

/-- **Continuous-time Spitzer expectation identity** for a spectrally negative Lévy process with
Laplace exponent `ψ` satisfying `ψ θ = q > 0` and a linear small-time bound on `𝔼[max 0 (L s)]`. -/
theorem spitzer_expectation_exp_of_bound (h : HasLaplaceExponent P L ψ)
    {q θ C : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q)
    (hC : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ ω, max 0 (L s ω) ∂P ≤ C * s) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P) =
      ∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P := by
  have hP := h.isProbabilityMeasure
  have hM_int (t : ℝ) (ht : 0 ≤ t) := h.integrable_sSup_Icc hq hθ hψθ ht
  refine spitzer_expectation_exp_aux h.isLevyProcess hq hM_int
    (((integrableOn_exp_neg_exp_mul_sSup h hq hθ hψθ (w := θ / 2) (by positivity)
      (by linarith)).const_mul (2 / θ)).mono'
      (aestronglyMeasurable_exp_neg_integral q (measurable_sSup_uncurry h.isLevyProcess)
        (fun p ↦ sSup_Icc_nonneg h.isLevyProcess (le_max_right p.2 0) p.1)
        (fun t ↦ hM_int _ (le_max_right t 0)) (fun t ht ↦ by simp [max_eq_left ht.le])) ?_) hC
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun ω ↦
    sSup_Icc_nonneg h.isLevyProcess ht.le ω))]
  have hi := integral_mono (hM_int t ht.le)
    ((h.integrable_exp_mul_sSup_Icc hq hθ hψθ (w := θ / 2) (by positivity)
      (by linarith) ht.le).const_mul (2 / θ)) fun ω ↦
    (show sSup ((L · ω) '' Icc 0 t) = (2 / θ) * (θ / 2 * sSup ((L · ω) '' Icc 0 t)) by
      field_simp [hθ.ne']).trans_le (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (θ / 2 * sSup ((L · ω) '' Icc 0 t))]) (by positivity))
  rw [integral_const_mul] at hi; nlinarith [mul_nonneg hq.le (Real.exp_nonneg (-q * t))]

/-- **Continuous-time Spitzer expectation identity for `t - X t`** where `X` is any subordinator
and `q > 0`. -/
theorem spitzer_expectation_exp_of_subordinator (hX : IsSubordinator P X) {q : ℝ} (hq : 0 < q) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, sSup ((fun s ↦ s - X s ω) '' Icc 0 t) ∂P) =
      ∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (s - X s ω) ∂P := by
  have hP := hX.isLevyProcess.isProbabilityMeasure
  have hL : IsLevyProcess P (fun t ω ↦ t - X t ω) := isLevyProcess_id_sub hX.isLevyProcess
  have hsup_le (t : ℝ) (ht : 0 ≤ t) (ω : Ω) : sSup ((fun s ↦ s - X s ω) '' Icc 0 t) ≤ t :=
    csSup_le ⟨0 - X 0 ω, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩ fun _ ⟨s, ⟨hs0, _⟩, hy⟩ ↦ by
      rw [← hy]; linarith [hX.nonneg ω hs0]
  have hM_int (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun ω ↦ sSup ((fun s ↦ s - X s ω) '' Icc 0 t)) P :=
    Integrable.of_bound (hL.measurable_sSup_Icc ht).aestronglyMeasurable t (ae_of_all _ fun ω ↦
      (Real.norm_of_nonneg (sSup_Icc_nonneg hL ht ω)).trans_le (hsup_le t ht ω))
  refine spitzer_expectation_exp_aux hL hq hM_int
    (((integrableOn_exp_mul_Ioi (show -(q / 2) < 0 by linarith) 0).const_mul (q * (q / 2)⁻¹)).mono'
      (aestronglyMeasurable_exp_neg_integral q (measurable_sSup_uncurry hL)
        (fun p ↦ sSup_Icc_nonneg hL (le_max_right p.2 0) p.1)
        (fun t ↦ hM_int _ (le_max_right t 0)) (fun t ht ↦ by simp [max_eq_left ht.le])) ?_)
    (C := 1) fun s hs ↦ by
      rw [one_mul]; exact (integral_mono (integrable_posPart_sub_subordinator hX hs.1.le)
        (integrable_const s) fun ω ↦ max_le hs.1.le (by linarith [hX.nonneg ω hs.1.le])).trans
        (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun ω ↦ sSup_Icc_nonneg hL ht.le ω))]
  have hle : ∫ ω, sSup ((fun s ↦ s - X s ω) '' Icc 0 t) ∂P ≤ t :=
    (integral_mono (hM_int t ht.le) (integrable_const t) (hsup_le t ht.le)).trans_eq (by simp)
  exact ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
    (show q * Real.exp (-q * t) * t = q * (t * Real.exp (-(q / 2 * t))) * Real.exp (-(q / 2) * t)
      by rw [show -q * t = -(q / 2 * t) + -(q / 2) * t by ring, Real.exp_add]; ring)).trans
    (by gcongr; exact mul_exp_neg_le_inv (half_pos hq))

/-! ### Section 4: Wiener–Hopf Negative Factor on `(0, ∞)` and `w → ∞` Limits -/

/-- **Polynomial-cleared negative Wiener–Hopf identity on `(0, ∞)`**: for a spectrally negative
Lévy process with Laplace exponent `ψ` diverging at `+∞` and `q > 0`,
`𝔼[exp (w * I_{e_q})] * (ψ w - q) = (q / Φ q) * (w - Φ q)` holds for ALL `w > 0`. -/
theorem HasLaplaceExponent.laplace_sInf_exp_mul_psi_sub_eq (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q w : ℝ} (hq : 0 < q) (hw : 0 < w) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ∂P) * (ψ w - q) =
      (q / laplaceRightInverse ψ q) * (w - laplaceRightInverse ψ q) := by
  set Φq : ℝ := laplaceRightInverse ψ q
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ : ψ Φq = q := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  refine ((h.isLevyProcess.analyticOnNhd_laplace_sInf_exp hq).mul
    (h.analyticOnNhd_psi.sub analyticOnNhd_const)).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)) isPreconnected_Ioi
    (half_pos hΦ_pos)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨half_pos hΦ_pos, half_lt_self hΦ_pos⟩)
      fun u hu ↦ ?_) hw
  have hfac := h.wienerHopf_exp_factorization hq hΦ_pos hψΦ hu.1.le hu.2
  have h1 : q - ψ u ≠ 0 := (sub_pos.mpr (h.psi_lt_of_lt hq hΦ_pos hψΦ hu.1.le hu.2)).ne'
  have h2 : Φq - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rw [show ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, Real.exp (u * L t ω) ∂P =
        q / (q - ψ u) by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [h.integral_exp_eq ht.le hu.1.le, mul_assoc, ← Real.exp_add,
          show -q * t + t * ψ u = -(q - ψ u) * t by ring],
        integral_const_mul, integral_exp_mul_Ioi (show -(q - ψ u) < 0 by
          linarith [h.psi_lt_of_lt hq hΦ_pos hψΦ hu.1.le hu.2]) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [h1],
    h.integral_exp_neg_exp_mul_sSup_eq hq hΦ_pos hψΦ hu.1.le hu.2] at hfac
  have h3 := congrArg (fun x ↦ x * ((q - ψ u) * (Φq - u) / Φq)) hfac
  dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]; field_simp [h1, h2, hΦ_pos.ne'] at h3 ⊢; linarith

/-- **Explicit negative Wiener–Hopf factor formula on `(0, ∞)`**: for a spectrally negative Lévy
process with Laplace exponent `ψ` diverging at `+∞`, `q > 0`, and any `w > 0` with `w ≠ Φ q`,
`𝔼[exp (w * I_{e_q})] = (q / Φ q) * ((w - Φ q) / (ψ w - q))`. -/
theorem HasLaplaceExponent.laplace_sInf_exp_eq (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q w : ℝ} (hq : 0 < q) (hw : 0 < w)
    (hne : w ≠ laplaceRightInverse ψ q) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ∂P) =
      (q / laplaceRightInverse ψ q) * ((w - laplaceRightInverse ψ q) / (ψ w - q)) := by
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  rw [← mul_div_assoc, eq_div_iff (hne.lt_or_gt.elim
    (fun hlt ↦ (sub_neg.mpr (h.psi_lt_of_lt hq hΦ_pos hψΦ hw.le hlt)).ne)
    (fun hgt ↦ (sub_pos.mpr (h.psi_gt_of_gt hq hΦ_pos hψΦ hgt)).ne'))]
  exact h.laplace_sInf_exp_mul_psi_sub_eq htop hq hw

private lemma tendsto_laplace_sInf_exp_atTop (h : IsLevyProcess P L) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun w : ℝ ↦ ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ∂P) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        P.real {ω | sInf ((L · ω) '' Icc 0 t) = 0})) := by
  have hP := h.isProbabilityMeasure
  have hexp_le {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (ω : Ω) :
      Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw (sInf_Icc_nonpos h ht ω))
  have hint_w {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
      Integrable (fun ω ↦ Real.exp (w * sInf ((L · ω) '' Icc 0 t))) P :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp
      ((measurable_const (a := w)).mul (h.measurable_sInf_Icc ht))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le (hexp_le hw ht ω))
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ q * Real.exp (-q * t))
    (eventually_atTop.mpr ⟨0, fun w hw ↦
      aestronglyMeasurable_exp_neg_integral q (Real.continuous_exp.measurable.comp
        ((measurable_const (a := w)).mul (measurable_sInf_uncurry h)))
        (fun _ ↦ Real.exp_nonneg _) (fun t ↦ hint_w hw (le_max_right t 0))
        (fun t ht ↦ by simp [max_eq_left ht.le])⟩)
    (eventually_atTop.mpr ⟨0, fun w hw ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (by positivity) ((integral_mono (hint_w hw ht.le)
        (integrable_const 1) (hexp_le hw ht.le)).trans (by simp))⟩)
    (integrableOn_exp_neg_const hq) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine Tendsto.const_mul _ ?_
  rw [show P.real {ω | sInf ((L · ω) '' Icc 0 t) = 0} =
      ∫ ω, ({ω | sInf ((L · ω) '' Icc 0 t) = 0}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
        rw [integral_indicator (measurableSet_eq_fun (h.measurable_sInf_Icc ht.le)
          measurable_const), setIntegral_const, smul_eq_mul, mul_one]]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (eventually_atTop.mpr ⟨0, fun w hw ↦ (hint_w hw ht.le).aestronglyMeasurable⟩)
    (eventually_atTop.mpr ⟨0, fun w hw ↦ ae_of_all _ fun ω ↦
      (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le (hexp_le hw ht.le ω)⟩)
    (integrable_const 1) (ae_of_all _ fun ω ↦ ?_)
  by_cases h0 : sInf ((L · ω) '' Icc 0 t) = 0
  · simp [h0]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | sInf ((L · ω) '' Icc 0 t) = 0} from h0)]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg
      (lt_of_le_of_ne (sInf_Icc_nonpos h ht.le ω) h0))

private lemma integral_exp_neg_prob_sInf_eq_of_tendsto (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q r : ℝ} (hq : 0 < q)
    (hr : Tendsto (fun w : ℝ ↦ (q / laplaceRightInverse ψ q) *
      ((1 - laplaceRightInverse ψ q / w) / (ψ w / w - q / w))) atTop (𝓝 r)) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        P.real {ω | sInf ((L · ω) '' Icc 0 t) = 0} = r := by
  set Φq : ℝ := laplaceRightInverse ψ q
  refine tendsto_nhds_unique (tendsto_laplace_sInf_exp_atTop h.isLevyProcess hq)
    (hr.congr' (eventually_atTop.mpr ⟨max 1 (Φq + 1), fun w hw ↦ ?_⟩))
  have hw1 := (le_max_left 1 (Φq + 1)).trans hw; have hwΦ := (le_max_right 1 (Φq + 1)).trans hw
  dsimp only; rw [h.laplace_sInf_exp_eq htop hq (by linarith) (ne_of_gt (by linarith))]
  dsimp only [Φq]; congr 1; field_simp [show w ≠ 0 by linarith]

/-- If `ψ w / w → +∞` as `w → +∞`, then `P(I_{e_q} = 0) = 0` for every `q > 0`. -/
theorem HasLaplaceExponent.integral_exp_neg_prob_sInf_eq_zero_of_tendsto_atTop
    (h : HasLaplaceExponent P L ψ) (hdiv : Tendsto (fun w : ℝ ↦ ψ w / w) atTop atTop)
    {q : ℝ} (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        P.real {ω | sInf ((L · ω) '' Icc 0 t) = 0} = 0 := by
  have hid : Tendsto (id : ℝ → ℝ) atTop atTop := tendsto_id
  refine integral_exp_neg_prob_sInf_eq_of_tendsto h (tendsto_atTop_mono' atTop (by
    filter_upwards [hdiv.eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ)] with w h0 h1
    exact (le_mul_of_one_le_right h0 h1).trans_eq (div_mul_cancel₀ _ (by linarith))) hdiv) hq ?_
  have hden : Tendsto (fun w : ℝ ↦ ψ w / w - q / w) atTop atTop := by
    simpa [sub_eq_add_neg] using hdiv.atTop_add (tendsto_const_nhds.div_atTop hid).neg
  simpa using ((by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hid) :
    Tendsto (fun w : ℝ ↦ 1 - laplaceRightInverse ψ q / w) atTop (𝓝 1)).div_atTop hden).const_mul
    (q / laplaceRightInverse ψ q)

/-- If `ψ w / w → c > 0` as `w → +∞`, then `P(I_{e_q} = 0) = q / (c * Φ q)` for every `q > 0`. -/
theorem HasLaplaceExponent.integral_exp_neg_prob_sInf_eq_zero
    (h : HasLaplaceExponent P L ψ) {c : ℝ} (hc : 0 < c)
    (hdiv : Tendsto (fun w : ℝ ↦ ψ w / w) atTop (𝓝 c)) {q : ℝ} (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        P.real {ω | sInf ((L · ω) '' Icc 0 t) = 0} = q / (c * laplaceRightInverse ψ q) := by
  have hid : Tendsto (id : ℝ → ℝ) atTop atTop := tendsto_id
  have htop : Tendsto ψ atTop atTop := (Tendsto.pos_mul_atTop hc hdiv hid).congr'
    (eventually_atTop.mpr ⟨1, fun w hw ↦ div_mul_cancel₀ _ (by linarith)⟩)
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  refine integral_exp_neg_prob_sInf_eq_of_tendsto h htop hq ?_
  convert ((by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hid) :
    Tendsto (fun w : ℝ ↦ 1 - laplaceRightInverse ψ q / w) atTop (𝓝 1)).div
    (by simpa using hdiv.sub ((tendsto_const_nhds (x := q)).div_atTop hid)) hc.ne').const_mul
    (q / laplaceRightInverse ψ q) using 1
  field_simp [hc.ne', hΦ_pos.ne']

/-! ### Section 5: Unified `u = 0` Overflow Theorems and Non-Vacuity Witness -/

private lemma probReal_sInf_eq_zero_antitone (h : IsLevyProcess P L) :
    AntitoneOn (fun t : ℝ ↦ P.real {ω | sInf ((L · ω) '' Icc 0 t) = 0}) (Ici 0) := by
  intro s hs t _ hst; have hP := h.isProbabilityMeasure
  refine measureReal_mono fun ω (hω : sInf ((L · ω) '' Icc 0 t) = 0) ↦
    le_antisymm (sInf_Icc_nonpos h hs ω) (hω.symm.trans_le ?_)
  rw [sInf_Icc_eq_neg_sSup, sInf_Icc_eq_neg_sSup, neg_le_neg_iff]
  exact sSup_Icc_mono (isLevyProcess_neg h) hs hst ω

private lemma measurable_probReal_sInf_eq_zero (h : IsLevyProcess P L) :
    Measurable (fun s : ℝ ↦ P.real {ω | sInf ((L · ω) '' Icc 0 (max s 0)) = 0}) := by
  have hP := h.isProbabilityMeasure
  convert (((measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_eq_fun
    (measurable_sInf_uncurry h) (measurable_const (a := (0 : ℝ))))).lintegral_prod_left'
      (μ := P)).ennreal_toReal using 1
  ext s
  rw [show (fun ω ↦ Set.indicator {p : Ω × ℝ | sInf ((L · p.1) '' Icc 0 (max p.2 0)) = 0}
      (fun _ ↦ (1 : ℝ≥0∞)) (ω, s)) =
      {ω | sInf ((L · ω) '' Icc 0 (max s 0)) = 0}.indicator (fun _ ↦ (1 : ℝ≥0∞)) from
        funext fun ω ↦ by by_cases hω : sInf ((L · ω) '' Icc 0 (max s 0)) = 0 <;> simp [hω],
    lintegral_indicator (measurableSet_eq_fun (h.measurable_sInf_Icc (le_max_right s 0))
      measurable_const), setLIntegral_const, one_mul]; rfl

private lemma sSup_pos_eq_compl_sInf_zero (h : IsLevyProcess P (fun t ω ↦ X t ω - t))
    {t : ℝ} (ht : 0 ≤ t) :
    {ω | 0 < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} =
      {ω | sInf ((fun s ↦ s - X s ω) '' Icc 0 t) = 0}ᶜ := by
  ext ω; simp only [mem_ofPred_eq, mem_compl_iff]
  rw [show sInf ((fun s ↦ s - X s ω) '' Icc 0 t) = -sSup ((fun s ↦ X s ω - s) '' Icc 0 t) by
    rw [sInf_Icc_eq_neg_sSup]; congr 2; ext u; simp, neg_eq_zero]
  exact ⟨fun hpos ↦ hpos.ne', fun hne ↦ lt_of_le_of_ne (sSup_Icc_nonneg h ht ω) (Ne.symm hne)⟩

/-- **Infinite-variation `u = 0` overflow theorem (`ENNReal`)**: if `X t - t` is a spectrally
positive Lévy process with negative Laplace exponent `ψ` satisfying `ψ w / w → +∞`, then for every
`t > 0`, `P {ω | 0 < sSup ((fun s ↦ X s ω - s) '' [0, t])} = 1`. -/
theorem prob_sSup_sub_id_pos_of_tendsto_psi_div
    (h : HasNegLaplaceExponent P (fun t ω ↦ X t ω - t) ψ)
    (hdiv : Tendsto (fun w : ℝ ↦ ψ w / w) atTop atTop) {t : ℝ} (ht : 0 < t) :
    P {ω | 0 < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} = 1 := by
  have hP := h.isLevyProcess.isProbabilityMeasure; let L : ℝ → Ω → ℝ := fun s ω ↦ s - X s ω
  have hL : HasLaplaceExponent P L ψ := by simpa [L, neg_sub] using h.hasLaplaceExponent_neg
  let f : ℝ → ℝ := fun s ↦ P.real {ω | sInf ((L · ω) '' Icc 0 s) = 0}
  have hae : (fun s : ℝ ↦ 1 * Real.exp (-1 * s) * f s) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦
      mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
        (((by fun_prop : Measurable fun s : ℝ ↦ 1 * Real.exp (-1 * s)).mul
          (measurable_probReal_sInf_eq_zero hL.isLevyProcess)).aestronglyMeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            simp only [Pi.mul_apply, max_eq_left hs.le]; rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
            rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)]
            exact mul_le_of_le_one_right (Real.exp_nonneg _) (probReal_le_one _)))).mp
      (hL.integral_exp_neg_prob_sInf_eq_zero_of_tendsto_atTop hdiv zero_lt_one)
  obtain ⟨s, hs, hfs⟩ : ∃ s ∈ Ioo (0 : ℝ) t, f s = 0 := by
    by_contra hall; push Not at hall
    have hnull : volume.restrict (Ioi (0 : ℝ)) (Ioo (0 : ℝ) t) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae); intro s hs h0
      exact hall s hs ((mul_eq_zero.mp h0).resolve_left (by positivity))
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      Real.volume_Ioo, sub_zero] at hnull
    exact (ENNReal.ofReal_pos.mpr ht).ne' hnull
  have hP0 : P {ω | sInf ((L · ω) '' Icc 0 t) = 0} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm
      ((probReal_sInf_eq_zero_antitone hL.isLevyProcess hs.1.le ht.le hs.2.le).trans_eq hfs)
      ENNReal.toReal_nonneg)).resolve_right (measure_ne_top P _)
  rw [sSup_pos_eq_compl_sInf_zero h.isLevyProcess ht.le, prob_compl_eq_one_sub
    (measurableSet_eq_fun (hL.isLevyProcess.measurable_sInf_Icc ht.le) measurable_const),
    hP0, tsub_zero]

/-- **Infinite-variation `u = 0` overflow theorem (`P.real`)**: under the hypotheses of
`prob_sSup_sub_id_pos_of_tendsto_psi_div`,
`P.real {ω | 0 < sSup ((fun s ↦ X s ω - s) '' [0, t])} = 1`. -/
theorem probReal_sSup_sub_id_pos_of_tendsto_psi_div
    (h : HasNegLaplaceExponent P (fun t ω ↦ X t ω - t) ψ)
    (hdiv : Tendsto (fun w : ℝ ↦ ψ w / w) atTop atTop) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 0 < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} = 1 := by
  rw [measureReal_def, prob_sSup_sub_id_pos_of_tendsto_psi_div h hdiv ht, ENNReal.toReal_one]

private lemma not_pos_on_Ioo_of_laplace_zero {h : ℝ → ℝ}
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-((1 : ℝ) * s)) * h s) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ s in Ioi (0 : ℝ), Real.exp (-((1 + (n : ℝ)) * s)) * h s = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hpos : ∀ s ∈ Ioo a b, 0 < h s) : False := by
  have hφ_ae := (setIntegral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    by_cases hs : s ∈ Ioo a b
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg a b _)) (hpos s hs).le
    · simp only [Pi.zero_apply, laplaceBump_exp_eq_zero_of_notMem_Ioo hab.le hs,
        mul_zero, zero_mul, le_refl])
    (integrableOn_exp_neg_mul_comp_exp_of_continuous (continuous_laplaceBump a b) hint)).mp
    (integral_exp_neg_mul_comp_exp_eq_zero_of_continuous (continuous_laplaceBump a b) hint hlap)
  have hnull : volume.restrict (Ioi (0 : ℝ)) (Ioo a b) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hφ_ae); intro s hs h0
    exact (mul_pos (mul_pos (Real.exp_pos _) (laplaceBump_exp_pos_of_mem_Ioo hs))
      (hpos s hs)).ne' h0
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left
    (show Ioo a b ⊆ Ioi 0 from fun _ hs ↦ ha.trans_lt hs.1), Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull

/-- **Takács `u = 0` overflow formula for driftless subordinators**: if `X` is a driftless
subordinator with Lévy measure `Q`, then for every `t > 0`,
`P.real {ω | 0 < sSup ((fun s ↦ X s ω - s) '' [0, t])} =
1 - t⁻¹ * ∫ x in (0 : ℝ)..t, P.real {ω | X t ω ≤ x}`. -/
theorem prob_sSup_sub_id_pos_of_zeroDriftSubordinator {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P X Q) {t : ℝ} (ht : 0 < t) :
    P.real {ω | 0 < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} =
      1 - t⁻¹ * ∫ x in (0 : ℝ)..t, P.real {ω | X t ω ≤ x} := by
  have hX : IsSubordinator P X := h.1; have hP := hX.isLevyProcess.isProbabilityMeasure
  let L : ℝ → Ω → ℝ := fun s ω ↦ s - X s ω
  let ψ : ℝ → ℝ := fun w ↦ w - ∫ x in Ioi 0, (1 - Real.exp (-w * x)) ∂Q
  have hL : HasLaplaceExponent P L ψ := hasLaplaceExponent_id_sub_of_hasZeroDriftSubordinatorLaw h
  have hdiv : Tendsto (fun w : ℝ ↦ ψ w / w) atTop (𝓝 1) :=
    tendsto_subordinator_laplaceExponent_div_atTop h.2.1
  have htop : Tendsto ψ atTop atTop :=
    (Tendsto.pos_mul_atTop zero_lt_one hdiv (tendsto_id : Tendsto id atTop atTop)).congr'
      (eventually_atTop.mpr ⟨1, fun w hw ↦ div_mul_cancel₀ _ (by linarith)⟩)
  let f (s : ℝ) := P.real {ω | sInf ((L · ω) '' Icc 0 (max s 0)) = 0}
  let g : ℝ → ℝ := (Ioi 0).indicator fun s ↦ s⁻¹ * ∫ ω, max 0 (L (max s 0) ω) ∂P
  have hint_u {v : ℝ → ℝ} (hvm : Measurable v) (hnn : ∀ s > 0, 0 ≤ v s) (hle : ∀ s > 0, v s ≤ 1)
      {q : ℝ} (hq : 0 < q) : IntegrableOn (fun s : ℝ ↦ Real.exp (-(q * s)) * v s) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).mono'
      ((by fun_prop : Measurable fun s : ℝ ↦ Real.exp (-(q * s))).mul hvm).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hnn s hs)), neg_mul]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (hle s hs))
  have hfi {q : ℝ} (hq : 0 < q) := hint_u (v := f) (measurable_probReal_sInf_eq_zero
    hL.isLevyProcess) (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ probReal_le_one _) hq
  have hgi {q : ℝ} (hq : 0 < q) := hint_u (v := g) (Measurable.indicator (measurable_id.inv.mul
      (measurable_integral_of_nonneg ((measurable_const (a := (0 : ℝ))).sup
        hL.isLevyProcess.measurable_uncurry) (fun _ ↦ le_max_left _ _)
        (fun s ↦ integrable_posPart_sub_subordinator hX (le_max_right s 0)))) measurableSet_Ioi)
    (fun s hs ↦ by
      simp only [g, Set.indicator_of_mem (mem_Ioi.mpr hs)]
      exact mul_nonneg (inv_nonneg.mpr hs.le) (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _))
    (fun s hs ↦ by
      simp only [g, Set.indicator_of_mem (mem_Ioi.mpr hs), max_eq_left hs.le, L]
      have hle : ∫ ω, max 0 (s - X s ω) ∂P ≤ s :=
        (integral_mono (integrable_posPart_sub_subordinator hX hs.le) (integrable_const s)
          fun ω ↦ max_le hs.le (by linarith [hX.nonneg ω hs.le])).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs.le)).trans_eq
        (inv_mul_cancel₀ hs.ne')) hq
  have hg_cont : ContinuousAt g t := by
    have hnb : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩
    exact ((continuousAt_inv₀ ht.ne').mul (tendsto_integral_filter_of_dominated_convergence
      (F := fun s ω ↦ max (0 : ℝ) (L s ω)) (fun _ ↦ t + 1)
      (Filter.eventually_of_mem hnb fun s hs ↦ ((measurable_const (a := (0 : ℝ))).sup
        (hL.isLevyProcess.measurable_eval (by linarith [hs.1]))).aestronglyMeasurable)
      (Filter.eventually_of_mem hnb fun s hs ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_left _ _)]; dsimp only [L]
        have hs0 : 0 ≤ s := by linarith [hs.1]
        exact max_le (by linarith [hs.2]) (by linarith [hs.2, hX.nonneg ω hs0]))
      (integrable_const (t + 1)) ((hX.isLevyProcess.ae_continuousAt ht).mono fun ω hω ↦
        tendsto_const_nhds.max (tendsto_id.sub hω.tendsto)))).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        simp [g, Set.indicator_of_mem (mem_Ioi.mpr hs), max_eq_left hs.le, L])
  have hlap_eq (q : ℝ) (hq : 0 < q) :
      ∫ s in Ioi (0 : ℝ), Real.exp (-(q * s)) * f s =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(q * s)) * g s := by
    have h1 := hL.integral_exp_neg_prob_sInf_eq_zero zero_lt_one hdiv hq; rw [one_mul] at h1
    rw [show ∫ s in Ioi (0 : ℝ), q * Real.exp (-q * s) * P.real {ω | sInf ((L · ω) '' Icc 0 s) = 0}
        = q * ∫ s in Ioi (0 : ℝ), Real.exp (-(q * s)) * f s by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        simp only [f, max_eq_left hs.le, neg_mul]; ring] at h1
    have h2 := spitzer_expectation_exp_of_subordinator hX hq
    rw [hL.integral_exp_neg_sSup_eq hq
      (laplaceRightInverse_pos_of_pos hL.continuousOn_psi hL.psi_zero htop hq)
      (psi_laplaceRightInverse_eq hL.continuousOn_psi hL.psi_zero htop hq.le), one_div] at h2
    rw [show ∫ s in Ioi (0 : ℝ), Real.exp (-(q * s)) * f s = (laplaceRightInverse ψ q)⁻¹ by
      simpa [div_eq_mul_inv, hq.ne'] using congrArg (fun x ↦ q⁻¹ * x) h1, h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      simp only [g, Set.indicator_of_mem hs, max_eq_left hs.le, L, neg_mul, div_eq_mul_inv]; ring
  have hint_d : IntegrableOn (fun s : ℝ ↦ Real.exp (-((1 : ℝ) * s)) * (f s - g s)) (Ioi 0) :=
    ((hfi zero_lt_one).sub (hgi zero_lt_one)).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hlap_d (n : ℕ) : ∫ s in Ioi (0 : ℝ), Real.exp (-((1 + (n : ℝ)) * s)) * (f s - g s) = 0 := by
    have hqn : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    rw [show (fun s : ℝ ↦ Real.exp (-((1 + (n : ℝ)) * s)) * (f s - g s)) = fun s ↦
          Real.exp (-((1 + (n : ℝ)) * s)) * f s - Real.exp (-((1 + (n : ℝ)) * s)) * g s by
        ext; ring, integral_sub (hfi hqn) (hgi hqn), hlap_eq _ hqn, sub_self]
  have hf_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : f b ≤ f a := by
    simpa [f, max_eq_left ha, max_eq_left (ha.trans hab)] using
      probReal_sInf_eq_zero_antitone hL.isLevyProcess ha (ha.trans hab) hab
  have hfg_t : f t = g t := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨δ, hδ, hgc⟩ := Metric.continuousAt_iff.mp hg_cont (g t - f t) (sub_pos.mpr hlt)
      refine not_pos_on_Ioo_of_laplace_zero (h := fun s ↦ g s - f s)
        (hint_d.neg.congr_fun (fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioi)
        (fun n ↦ by rw [show (fun s : ℝ ↦ Real.exp (-((1 + (n : ℝ)) * s)) * (g s - f s)) =
              fun s ↦ -(Real.exp (-((1 + (n : ℝ)) * s)) * (f s - g s)) by ext; ring,
            integral_neg, hlap_d n, neg_zero]) ht.le (lt_add_of_pos_right t hδ) fun s hs ↦ ?_
      have h1 := hgc (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2])
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1, hf_anti ht.le hs.1.le]
    · obtain ⟨δ, hδ, hgc⟩ := Metric.continuousAt_iff.mp hg_cont (f t - g t) (sub_pos.mpr hgt)
      refine not_pos_on_Ioo_of_laplace_zero hint_d hlap_d (a := max (t / 2) (t - δ / 2)) (b := t)
        (le_trans (half_pos ht).le (le_max_left _ _)) (max_lt (half_lt_self ht) (by linarith))
        fun s hs ↦ ?_
      have h1 := hgc (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le)]
                         linarith [(le_max_right (t / 2) (t - δ / 2)).trans_lt hs.1])
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2, hf_anti (((half_pos ht).le.trans (le_max_left _ _)).trans hs.1.le)
        hs.2.le]
  have htonelli : ∫ ω, max 0 (t - X t ω) ∂P = ∫ x in (0 : ℝ)..t, P.real {ω | X t ω ≤ x} := by
    let Φ (p : Ω × ℝ) : ℝ≥0∞ := ({p : Ω × ℝ | X t p.1 ≤ p.2}).indicator (fun _ ↦ 1) p
    have hswap := lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc 0 t))
      (f := fun ω x ↦ Φ (ω, x)) (measurable_const.indicator (measurableSet_le
        ((hX.isLevyProcess.measurable_eval ht.le).comp measurable_fst) measurable_snd)).aemeasurable
    simp_rw [show ∀ ω, ∫⁻ x in Ioc (0 : ℝ) t, Φ (ω, x) = ENNReal.ofReal (max 0 (t - X t ω)) from
      fun ω ↦ by
        have hI : MeasurableSet {x : ℝ | X t ω ≤ x} :=
          measurableSet_le measurable_const measurable_id
        have hvol : volume ({x : ℝ | X t ω ≤ x} ∩ Ioc 0 t) = ENNReal.ofReal (t - X t ω) :=
          le_antisymm ((measure_mono (s := {x : ℝ | X t ω ≤ x} ∩ Ioc 0 t) (t := Icc (X t ω) t)
              fun _ h ↦ ⟨h.1, h.2.2⟩).trans_eq Real.volume_Icc)
            (Real.volume_Ioc.symm.trans_le (measure_mono (s := Ioc (X t ω) t)
              (t := {x : ℝ | X t ω ≤ x} ∩ Ioc 0 t)
              fun _ h ↦ ⟨h.1.le, (hX.nonneg ω ht.le).trans_lt h.1, h.2⟩))
        rw [show (fun x ↦ Φ (ω, x)) = {x : ℝ | X t ω ≤ x}.indicator (fun _ ↦ 1) by
              ext x; by_cases hx : X t ω ≤ x <;> simp [Φ, hx],
          lintegral_indicator hI, Measure.restrict_restrict hI, setLIntegral_const, one_mul, hvol]
        rcases le_total 0 (t - X t ω) with hle | hle
        · simp [max_eq_right hle]
        · simp [max_eq_left hle, ENNReal.ofReal_of_nonpos hle],
      show ∀ x, ∫⁻ ω, Φ (ω, x) ∂P = P {ω | X t ω ≤ x} from fun x ↦ by
        rw [show (fun ω ↦ Φ (ω, x)) = {ω | X t ω ≤ x}.indicator (fun _ ↦ 1) by
              ext ω; by_cases hω : X t ω ≤ x <;> simp [Φ, hω],
          lintegral_indicator (measurableSet_le (hX.isLevyProcess.measurable_eval ht.le)
            measurable_const), setLIntegral_const, one_mul]] at hswap
    have hint_x : IntegrableOn (fun x : ℝ ↦ P.real {ω | X t ω ≤ x}) (Ioc 0 t) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
        (show Monotone fun x : ℝ ↦ P.real {ω | X t ω ≤ x} from fun _ _ hab ↦
          measureReal_mono fun _ hω ↦ hω.trans hab).measurable.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg measureReal_nonneg).trans_le (probReal_le_one _))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_posPart_sub_subordinator hX ht.le)
        (ae_of_all _ fun _ ↦ le_max_left _ _), setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm] at hswap
    simp_rw [← measureReal_def] at hswap
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ← intervalIntegral.integral_of_le ht.le] at hswap
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ le_max_left _ _)
      (by rw [intervalIntegral.integral_of_le ht.le]
          exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg)).mp hswap
  rw [sSup_pos_eq_compl_sInf_zero (isLevyProcess_sub_id hX.isLevyProcess) ht.le,
    probReal_compl_eq_one_sub
      (measurableSet_eq_fun (hL.isLevyProcess.measurable_sInf_Icc ht.le) measurable_const),
    show P.real {ω | sInf ((L · ω) '' Icc 0 t) = 0} = f t by simp [f, max_eq_left ht.le], hfg_t]
  simp [g, Set.indicator_of_mem (mem_Ioi.mpr ht), max_eq_left ht.le, L, htonelli]

/-- Concrete nontrivial witness: `HasLaplaceExponent.laplace_sInf_exp_eq` instantiated on
deterministic positive linear drift `L(t) = t * c` (`c > 0`) on `(Bool, Measure.dirac true)`. -/
theorem laplace_sInf_exp_linearDrift_witness {c q w : ℝ} (hc : 0 < c) (hq : 0 < q) (hw : 0 < w)
    (hne : w ≠ q / c) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ _ : Bool, Real.exp (w * sInf ((fun s ↦ s * c) '' Icc 0 t)) ∂(Measure.dirac true)) = 1 ∧
      (q / laplaceRightInverse (fun u ↦ u * c) q) *
        ((w - laplaceRightInverse (fun u ↦ u * c) q) / (w * c - q)) = 1 := by
  have hL : HasLaplaceExponent (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c)
      (fun u ↦ u * c) := hasLaplaceExponent_linearDrift_witness
  have htop : Tendsto (fun u : ℝ ↦ u * c) atTop atTop := tendsto_id.atTop_mul_const hc
  have hΦ : laplaceRightInverse (fun u ↦ u * c) q = q / c :=
    eq_div_of_mul_eq hc.ne' (psi_laplaceRightInverse_eq hL.continuousOn_psi hL.psi_zero htop hq.le)
  have hrhs : (q / laplaceRightInverse (fun u ↦ u * c) q) *
      ((w - laplaceRightInverse (fun u ↦ u * c) q) / (w * c - q)) = 1 := by
    have hsub : w * c - q ≠ 0 := fun h0 ↦ hne (eq_div_of_mul_eq hc.ne' (by linarith))
    have hsub' : c * w - q ≠ 0 := by rwa [mul_comm]
    rw [hΦ]; field_simp [hc.ne', hq.ne', hsub, hsub']
  exact ⟨(hL.laplace_sInf_exp_eq htop hq hw (hΦ.symm ▸ hne)).trans hrhs, hrhs⟩

end ProbabilityTheory
