/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.CalderonNormability
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lorentz Product Measurability, Lower Semicontinuity, and Weak-Type Multiplier Duality

Reusable Lorentz-space infrastructure on product and single measure spaces, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Product section measurability & `L^p` lower semicontinuity**: joint measurability of
   `(a, t) ↦ ν.decreasingRearrangement (fun b ↦ f (a, b)) t`, measurability and a.e. measurability
   of `a ↦ eLorentzNorm (fun b ↦ f (a, b)) p q ν`, and norm lower semicontinuity of
   `u ↦ eLorentzNorm u r s ν` on `Lp F p μ` for `ν ≪ μ`.
2. **Finite-measure `L^p` bound for weak `L^r`**: indicator `L^p` bound for weak-`L^r` functions
   (`0 < p < r`).
3. **Weak-`L^r` multiplier norming of `L^{q, p}`**: dyadic multiplier duality on
   `L^p(μ; L^{q, p}(ν))` and `L^{q, p}(ν)` for `0 < p, q, r < ∞` with `1 / q + 1 / r = 1 / p`.

## Main declarations

* `PaperLib.MeasureTheory.Measurable.decreasingRearrangement_prod_right`,
  `PaperLib.MeasureTheory.Measurable.eLorentzNorm_prod_right`,
  `PaperLib.MeasureTheory.AEStronglyMeasurable.aemeasurable_eLorentzNorm_prod_right`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_eLorentzNorm_Lp`,
  `PaperLib.MeasureTheory.AEStronglyMeasurable.aemeasurable_eLorentzNorm_Lp`: product section
  measurability and $L^p$ lower semicontinuity of decreasing rearrangements and Lorentz functionals.
* `PaperLib.MeasureTheory.eLpNorm_indicator_le_eLorentzNorm_top`: finite-measure $L^p$ indicator
  bound for weak-$L^r$ functions (`0 < p < r`).
* `PaperLib.MeasureTheory.eLpNorm_eLorentzNorm_le_iSup_mul_eLpNorm`,
  `PaperLib.MeasureTheory.eLpNorm_eLorentzNorm_le_iSup_essSup_mul`,
  `PaperLib.MeasureTheory.eLorentzNorm_le_iSup_mul_eLpNorm`: weak-$L^r$ multiplier norming on
  product and single measure spaces for `1 / q + 1 / r = 1 / p`.

## References

* R. O'Neil, *Convolution operators and $L(p, q)$ spaces*, Duke Math. J. **30** (1963), 129–142.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, Boston, MA, 1988.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., GTM 249, Springer, New York, 2014.
-/

public noncomputable section

open Filter Set Topology _root_.MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section SharedHelpers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β}

private lemma measurable_measure_prod_right [SFinite ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    Measurable fun a : α ↦ ν {b | (a, b) ∈ s} := by
  convert (measurable_const.indicator hs :
    Measurable fun z : α × β ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z).lintegral_prod_right' (ν := ν)
    with a
  exact (lintegral_indicator_one (hs.preimage measurable_prodMk_left)).symm

private lemma measurePreserving_prod_snd_dirac (ν : Measure β) [SFinite ν] :
    MeasurePreserving (Prod.snd : Unit × β → β) ((Measure.dirac ()).prod ν) ν :=
  ⟨measurable_snd, by
    ext s hs; rw [Measure.map_apply measurable_snd hs,
      show (Prod.snd : Unit × β → β) ⁻¹' s = univ ×ˢ s by ext ⟨⟨⟩, b⟩; simp, Measure.prod_prod]
    simp⟩

private lemma eLorentzNorm_mono_ae {E F : Type*} [ENorm E] [ENorm F] {f : β → E} {g : β → F}
    (h : ∀ᵐ b ∂ν, ‖f b‖ₑ ≤ ‖g b‖ₑ) (p q : ℝ≥0∞) :
    eLorentzNorm f p q ν ≤ eLorentzNorm g p q ν := by
  by_cases hp0 : p = 0; · simp [hp0]
  by_cases hq0 : q = 0; · simp [hq0]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right _ hp0 ν, eLorentzNorm_top_right _ hp0 ν]
    exact iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht
      (mul_le_mul_right (ν.decreasingRearrangement_mono_ae h t) _)
  · rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν,
      eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν]
    exact ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun t _ ↦
      mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right
        (ν.decreasingRearrangement_mono_ae h t) _) ENNReal.toReal_nonneg) _) ENNReal.toReal_nonneg

private lemma eLorentzNorm_rpow_eq {p q p' q' : ℝ≥0∞} {θ : ℝ} (hθ : 0 < θ)
    (hp0 : p ≠ 0) (hp'0 : p' ≠ 0) (hq0 : q ≠ 0) (hq'0 : q' ≠ 0)
    (hpr : (p'⁻¹).toReal = θ * (p⁻¹).toReal)
    (hqr : (q = ∞ ∧ q' = ∞) ∨ (q ≠ ∞ ∧ q' ≠ ∞ ∧ q'.toReal = q.toReal / θ))
    (u : β → ℝ≥0∞) (ν : Measure β) :
    eLorentzNorm (fun b ↦ u b ^ θ) p' q' ν = eLorentzNorm u p q ν ^ θ := by
  have hrearr : ∀ s : ℝ, ν.decreasingRearrangement (‖(fun b ↦ u b ^ θ) ·‖ₑ) s =
      ν.decreasingRearrangement (‖u ·‖ₑ) s ^ θ := fun s ↦ by
    simp only [eNorm_eq_self]; exact ν.decreasingRearrangement_rpow u hθ s
  rcases hqr with ⟨rfl, rfl⟩ | ⟨hqtop, hq'top, hqq'⟩
  · rw [eLorentzNorm_top_right _ hp'0 ν, eLorentzNorm_top_right _ hp0 ν]
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) ?_
    · rw [hrearr, hpr, mul_comm θ, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hθ.le]
      exact ENNReal.rpow_le_rpow (le_iSup₂_of_le s hs le_rfl) hθ.le
    · have hinv : (⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal *
          ν.decreasingRearrangement (‖u ·‖ₑ) s) ≤
          (⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p'⁻¹).toReal *
            ν.decreasingRearrangement (‖(fun b ↦ u b ^ θ) ·‖ₑ) s) ^ θ⁻¹ :=
        iSup₂_le fun s hs ↦ by
          have h1 : (ENNReal.ofReal s ^ (p⁻¹).toReal * ν.decreasingRearrangement (‖u ·‖ₑ) s) ^ θ ≤
              ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ (p'⁻¹).toReal *
                ν.decreasingRearrangement (‖(fun b ↦ u b ^ θ) ·‖ₑ) t := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul, mul_comm _ θ, ← hpr,
              ← hrearr]
            exact le_iSup₂_of_le s hs le_rfl
          have h2 := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hθ.le)
          rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one] at h2
      have h3 := ENNReal.rpow_le_rpow hinv hθ.le
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hθ.ne', ENNReal.rpow_one] at h3
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hq' : 0 < q'.toReal := ENNReal.toReal_pos hq'0 hq'top
    rw [eLorentzNorm_eq_lintegral_rpow _ hp'0 hq'0 hq'top ν,
      eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν, ← ENNReal.rpow_mul,
      show (q'⁻¹).toReal = (q⁻¹).toReal * θ by
        rw [ENNReal.toReal_inv, ENNReal.toReal_inv, hqq']; field_simp]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [hrearr, hpr, mul_comm θ, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
      ← ENNReal.rpow_mul, hqq', mul_div_cancel₀ _ hθ.ne']

private lemma eLorentzNorm_enorm_self {E : Type*} [ENorm E] (f : β → E) (p q : ℝ≥0∞) :
    eLorentzNorm (fun b ↦ ‖f b‖ₑ) p q ν = eLorentzNorm f p q ν :=
  (equimeasurableENorm_iff.2 fun _ ↦ by simp).eLorentzNorm_eq p q

private lemma ofReal_rpow_mul_inv {s a b : ℝ} (hs : 0 < s) :
    (ENNReal.ofReal s ^ a) ^ b * (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal (s ^ (a * b - 1)) := by
  rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_neg_one, ← Real.rpow_add hs,
    sub_eq_add_neg]

end SharedHelpers

/-! ### Section Measurability and Lower Semicontinuity -/

section MeasurabilityAndLSC

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Joint measurability of the section-wise decreasing rearrangement
`(a, t) ↦ ν.decreasingRearrangement (fun b ↦ f (a, b)) t` for an `s`-finite measure `ν` and a
jointly measurable function `f : α × β → ℝ≥0∞`. -/
theorem Measurable.decreasingRearrangement_prod_right [SFinite ν] {f : α × β → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun p : α × ℝ ↦ ν.decreasingRearrangement (fun b ↦ f (p.1, b)) p.2 := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hpre : (fun p : α × ℝ ↦ ν.decreasingRearrangement (fun b ↦ f (p.1, b)) p.2) ⁻¹' Ioi c =
      {p : α × ℝ | ENNReal.ofReal p.2 < ν {b : β | c < f (p.1, b)}} := by
    ext ⟨a, t⟩; exact ν.lt_decreasingRearrangement_iff
  rw [hpre]
  exact measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((measurable_measure_prod_right (measurableSet_lt measurable_const hf)).comp measurable_fst)

private lemma iSup_Ioi_mul_antitone_eq_rat {g : ℝ → ℝ≥0∞} (hg : Antitone g) (c : ℝ) :
    (⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ c * g s) =
      ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal (q.val : ℝ) ^ c * g (q.val : ℝ) := by
  refine le_antisymm (iSup₂_le fun s (hs : 0 < s) ↦ le_of_forall_lt fun b hb ↦ ?_)
    (iSup_le fun q ↦ le_iSup₂_of_le (q.val : ℝ) (mem_Ioi.2 (by exact_mod_cast q.property)) le_rfl)
  by_cases hgs : g s = 0; · simp [hgs] at hb
  rcases eq_or_ne (g s) ∞ with htop | htop
  · obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn hs
    have hgq : g (q : ℝ) = ∞ := top_le_iff.1 (htop ▸ hg hqs.le)
    have hle : ENNReal.ofReal (q : ℝ) ^ c * g (q : ℝ) = ∞ := by
      rw [hgq,
        ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hq0) ENNReal.ofReal_ne_top).ne']
    exact ((hb.trans_le le_top).trans_eq hle.symm).trans_le
      (le_iSup (fun r : {q : ℚ // 0 < q} ↦ ENNReal.ofReal (r.val : ℝ) ^ c * g (r.val : ℝ))
        ⟨q, by exact_mod_cast hq0⟩)
  · have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal t ^ c * g s) s :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_rpow_const (y := c)).continuousAt.comp
        ENNReal.continuous_ofReal.continuousAt) (Or.inr htop)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hb))
    obtain ⟨q, haq, hqs⟩ := exists_rat_btwn (max_lt (half_lt_self hs) (by linarith : s - δ / 2 < s))
    have hdist : dist (q : ℝ) s < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hqs), neg_sub]
      linarith [le_max_right (s / 2) (s - δ / 2)]
    exact ((hδ hdist).trans_le (mul_le_mul_right (hg hqs.le) _)).trans_le
      (le_iSup (fun r : {q : ℚ // 0 < q} ↦ ENNReal.ofReal (r.val : ℝ) ^ c * g (r.val : ℝ))
        ⟨q, by exact_mod_cast (lt_of_lt_of_le (half_pos hs) (le_max_left _ _)).trans haq⟩)

/-- Measurability of the slice-wise Lorentz functional `a ↦ eLorentzNorm (fun b ↦ f (a, b)) p q ν`
for an `s`-finite measure `ν` and a jointly measurable function `f : α × β → E`. -/
theorem Measurable.eLorentzNorm_prod_right [SFinite ν] {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : α × β → E}
    (hf : Measurable f) (p q : ℝ≥0∞) :
    Measurable fun a : α ↦ eLorentzNorm (fun b ↦ f (a, b)) p q ν := by
  by_cases hp0 : p = 0
  · subst hp0; simpa only [eLorentzNorm_exponent_zero_left] using measurable_const
  by_cases hq0 : q = 0
  · subst hq0; simpa only [eLorentzNorm_exponent_zero_right] using measurable_const
  have hrearr := Measurable.decreasingRearrangement_prod_right (ν := ν)
    (continuous_eNorm.measurable.comp hf)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp_rw [eLorentzNorm_top_right _ hp0 ν,
      iSup_Ioi_mul_antitone_eq_rat (ν.antitone_decreasingRearrangement _) _]
    exact Measurable.iSup fun _ ↦
      measurable_const.mul (hrearr.comp (measurable_id.prodMk measurable_const))
  · simp_rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν]
    exact ((((((ENNReal.measurable_ofReal.comp measurable_snd).pow_const _).mul
      hrearr).pow_const _).mul (ENNReal.measurable_ofReal.comp measurable_snd).fun_inv
      ).lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).pow_const _

/-- Almost-everywhere measurability of `a ↦ eLorentzNorm (fun b ↦ f (a, b)) p q ν` for any measure
`μ`, an `s`-finite measure `ν`, and a `(μ.prod ν)`-almost everywhere strongly measurable function
`f : α × β → E`. -/
theorem AEStronglyMeasurable.aemeasurable_eLorentzNorm_prod_right [SFinite ν]
    {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (p q : ℝ≥0∞) :
    AEMeasurable (fun a : α ↦ eLorentzNorm (fun b ↦ f (a, b)) p q ν) μ := by
  refine (Measurable.eLorentzNorm_prod_right (ν := ν)
    hf.stronglyMeasurable_mk.eNorm p q).aemeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with a ha
  exact (eLorentzNorm_enorm_self _ p q).trans
    (eLorentzNorm_congr_ae (Filter.EventuallyEq.symm ha) p q)

private lemma decreasingRearrangement_lim_le_liminf {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {u : ℕ → β → E} {v : β → E}
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) (t : ℝ) :
    ν.decreasingRearrangement (‖v ·‖ₑ) t ≤
      liminf (fun n ↦ ν.decreasingRearrangement (‖u n ·‖ₑ) t) atTop := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  rw [Measure.lt_decreasingRearrangement_iff] at hd
  have hmeas_le : ν {x | d < ‖v x‖ₑ} ≤ ν (⋃ N : ℕ, ⋂ n ≥ N, {x | d < ‖u n x‖ₑ}) :=
    measure_mono_ae (hlim.mono fun x hx hdx ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((continuous_eNorm.continuousAt.tendsto.comp hx).eventually (lt_mem_nhds hdx))
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩)
  rw [(show Monotone fun N : ℕ ↦ ⋂ n ≥ N, {x | d < ‖u n x‖ₑ} from
    fun _ _ hN _ hx ↦ mem_iInter₂.2 fun n hn ↦ mem_iInter₂.1 hx n (hN.trans hn)).measure_iUnion]
    at hmeas_le
  obtain ⟨N, hN⟩ := lt_iSup_iff.1 (hd.trans_le hmeas_le)
  exact hcd.trans_le (le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨N, fun n hn ↦
    (ν.lt_decreasingRearrangement_iff.2
      (hN.trans_le (measure_mono fun _ hx ↦ mem_iInter₂.1 hx n hn))).le⟩))

private lemma mul_liminf_le_liminf_mul {c : ℝ≥0∞} {f : ℕ → ℝ≥0∞} :
    c * liminf f atTop ≤ liminf (fun n ↦ c * f n) atTop := by
  refine le_of_forall_lt fun b hb ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0; · simp at hb
  rcases eq_or_ne c ∞ with rfl | hctop
  · have hpos : 0 < liminf f atTop := pos_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hb
    exact (hb.trans_le le_top).trans_le (le_liminf_of_le (by isBoundedDefault)
      ((eventually_lt_of_lt_liminf hpos).mono fun _ hn ↦ by rw [ENNReal.top_mul hn.ne']))
  · obtain ⟨d, hbd, hdf⟩ := exists_between
      ((ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).2 (mul_comm c _ ▸ hb))
    exact (mul_comm d c ▸ (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).1 hbd).trans_le
      (le_liminf_of_le (by isBoundedDefault)
        ((eventually_lt_of_lt_liminf hdf).mono fun _ hn ↦ mul_le_mul_right hn.le c))

private lemma rpow_liminf_le_liminf_rpow {p : ℝ} (hp : 0 < p) {f : ℕ → ℝ≥0∞} :
    (liminf f atTop) ^ p ≤ liminf (fun n ↦ f n ^ p) atTop := by
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨d, hbd, hdf⟩ := exists_between (show b ^ p⁻¹ < liminf f atTop by
    have h := (ENNReal.rpow_lt_rpow_iff (inv_pos.2 hp)).2 hb
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at h)
  have hpow : b < d ^ p := by
    have h := (ENNReal.rpow_lt_rpow_iff hp).2 hbd
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h
  exact hpow.trans_le (le_liminf_of_le (by isBoundedDefault)
    ((eventually_lt_of_lt_liminf hdf).mono fun _ hn ↦ ENNReal.rpow_le_rpow hn.le hp.le))

private lemma eLorentzNorm_lim_le_liminf {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {u : ℕ → β → E} {v : β → E}
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) (r s : ℝ≥0∞) :
    eLorentzNorm v r s ν ≤ liminf (fun n ↦ eLorentzNorm (u n) r s ν) atTop := by
  by_cases hr0 : r = 0; · subst hr0; simp
  by_cases hs0 : s = 0; · subst hs0; simp
  rcases eq_or_ne s ∞ with rfl | hstop
  · simp_rw [eLorentzNorm_top_right _ hr0 ν]
    refine iSup₂_le fun t (ht : 0 < t) ↦
      ((mul_le_mul_right (decreasingRearrangement_lim_le_liminf hlim t) _).trans
        mul_liminf_le_liminf_mul).trans (liminf_le_liminf (Eventually.of_forall fun _ ↦
          le_iSup₂_of_le t ht le_rfl) (by isBoundedDefault) (by isBoundedDefault))
  · have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
    have hsinv_pos : 0 < (s⁻¹).toReal := ENNReal.toReal_inv s ▸ inv_pos.2 hs_pos
    simp_rw [eLorentzNorm_eq_lintegral_rpow _ hr0 hs0 hstop ν]
    set F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
      (ENNReal.ofReal t ^ (r⁻¹).toReal * ν.decreasingRearrangement (‖u n ·‖ₑ) t) ^ s.toReal *
        (ENNReal.ofReal t)⁻¹
    have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
      (((ENNReal.measurable_ofReal.pow_const _).mul
        (ν.measurable_decreasingRearrangement _)).pow_const _).mul
          ENNReal.measurable_ofReal.fun_inv
    refine (ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_).trans
      (lintegral_liminf_le (f := F) hF_meas)) hsinv_pos.le).trans
      (rpow_liminf_le_liminf_rpow hsinv_pos)
    have h2 := (ENNReal.rpow_le_rpow ((mul_le_mul_right
      (decreasingRearrangement_lim_le_liminf hlim t) (ENNReal.ofReal t ^ (r⁻¹).toReal)).trans
      mul_liminf_le_liminf_mul) hs_pos.le).trans (rpow_liminf_le_liminf_rpow hs_pos)
    have h3 := (mul_le_mul_right h2 (ENNReal.ofReal t)⁻¹).trans mul_liminf_le_liminf_mul
    simpa only [F, mul_comm (ENNReal.ofReal t)⁻¹] using h3

/-- Norm lower semicontinuity of every Lorentz functional `u ↦ eLorentzNorm u r s ν` on `Lp F p μ`
for any `1 ≤ p ≤ ∞` and any measure `ν ≪ μ`. -/
theorem lowerSemicontinuous_eLorentzNorm_Lp {F : Type*} [NormedAddCommGroup F]
    {μ ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hν : ν ≪ μ) (r s : ℝ≥0∞) :
    LowerSemicontinuous (fun u : Lp F p μ ↦ eLorentzNorm u r s ν) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  refine fun c ↦ isSeqClosed_iff_isClosed.mp fun u v hu huv ↦ ?_
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  exact (eLorentzNorm_lim_le_liminf (hν.ae_le hk) r s).trans
    (liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu (k n)))

/-- Almost-everywhere measurability of `a ↦ eLorentzNorm (G a) r s ν` for an almost everywhere
strongly measurable family `G : γ → Lp F p μ` and any measure `ν ≪ μ`. -/
theorem AEStronglyMeasurable.aemeasurable_eLorentzNorm_Lp {γ F : Type*} [MeasurableSpace γ]
    [NormedAddCommGroup F] {μ ν : Measure α} {ρ : Measure γ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {G : γ → Lp F p μ} (hG : AEStronglyMeasurable G ρ) (hν : ν ≪ μ) (r s : ℝ≥0∞) :
    AEMeasurable (fun a ↦ eLorentzNorm (G a) r s ν) ρ := by
  borelize ↥(Lp F p μ)
  exact (lowerSemicontinuous_eLorentzNorm_Lp hν r s).measurable.comp_aemeasurable hG.aemeasurable

end MeasurabilityAndLSC

/-! ### Finite-Measure `L^p` Bound for Weak-`L^r` Functions -/

section FiniteMeasureWeakLp

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- **Finite-measure `L^p` bound for weak-`L^r` functions.** For `0 < p < r`, a measurable set
`s`, and an almost everywhere strongly measurable `g : β → E`,
`eLpNorm (s.indicator g) (ofReal p) ν ≤
  ofReal ((r / (r - p)) ^ (1 / p)) * ν s ^ (1 / p - 1 / r) * eLorentzNorm g (ofReal r) ∞ ν`. -/
theorem eLpNorm_indicator_le_eLorentzNorm_top {E : Type*} [SeminormedAddCommGroup E]
    {p r : ℝ} (hp : 0 < p) (hpr : p < r) {s : Set β} (hs : MeasurableSet s)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (s.indicator g) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal ((r / (r - p)) ^ (1 / p)) *
        ν s ^ (1 / p - 1 / r) *
        eLorentzNorm g (ENNReal.ofReal r) ∞ ν := by
  have hr : 0 < r := hp.trans hpr
  have hrp : 0 < r - p := sub_pos.2 hpr
  have hp₁_pos : 0 < r / (r - p) := div_pos hr hrp
  have hp₂_pos : 0 < r / p := div_pos hr hp
  set p₁ : ℝ≥0∞ := ENNReal.ofReal (r / (r - p))
  set p₂ : ℝ≥0∞ := ENNReal.ofReal (r / p)
  have hp_conj : p₁.HolderConjugate p₂ := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp₁_pos,
      ← ENNReal.ofReal_inv_of_pos hp₂_pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hp₁_pos.le) (inv_nonneg.2 hp₂_pos.le),
      show (r / (r - p))⁻¹ + (r / p)⁻¹ = 1 by field_simp; ring, ENNReal.ofReal_one]
  have hq_conj : (1 : ℝ≥0∞).HolderConjugate ∞ := by rw [ENNReal.holderConjugate_iff]; simp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hlhs : eLpNorm (s.indicator g) (ENNReal.ofReal p) ν ^ p =
      ∫⁻ b, ‖s.indicator (fun _ ↦ (1 : ℝ≥0∞)) b‖ₑ * ‖‖g b‖ₑ ^ p‖ₑ ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top (hg.indicator hs)]
    simp only [ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    exact lintegral_congr fun b ↦ by
      by_cases hb : b ∈ s <;> simp [hb, ENNReal.zero_rpow_of_pos hp]
  have hind_norm : eLorentzNorm (s.indicator fun _ : β ↦ (1 : ℝ≥0∞)) p₁ 1 ν =
      ENNReal.ofReal (r / (r - p)) * ν s ^ (1 - p / r) := by
    rw [eLorentzNorm_indicator s (1 : ℝ≥0∞) (ENNReal.ofReal_pos.2 hp₁_pos).ne'
      ENNReal.ofReal_ne_top one_ne_zero ENNReal.one_ne_top ν]
    simp only [ENNReal.toReal_one, div_one, inv_one, ENNReal.rpow_one, eNorm_eq_self, mul_one]
    rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp₁_pos.le, show (r / (r - p))⁻¹ = 1 - p / r by field_simp]
  have hgp_norm : eLorentzNorm (fun b ↦ ‖g b‖ₑ ^ p) p₂ ∞ ν =
      eLorentzNorm g (ENNReal.ofReal r) ∞ ν ^ p := by
    rw [eLorentzNorm_rpow_eq (p := ENNReal.ofReal r) (q := ∞) hp
      (ENNReal.ofReal_pos.2 hr).ne' (ENNReal.ofReal_pos.2 hp₂_pos).ne'
      ENNReal.top_ne_zero ENNReal.top_ne_zero
      (by rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp₂_pos.le,
        ENNReal.toReal_ofReal hr.le]; field_simp) (Or.inl ⟨rfl, rfl⟩),
      eLorentzNorm_enorm_self]
  have hpow : eLpNorm (s.indicator g) (ENNReal.ofReal p) ν ^ p ≤
      (ENNReal.ofReal ((r / (r - p)) ^ (1 / p)) * ν s ^ (1 / p - 1 / r) *
        eLorentzNorm g (ENNReal.ofReal r) ∞ ν) ^ p := by
    refine hlhs ▸ (lintegral_enorm_mul_le_eLorentzNorm_mul
      (p₁ := p₁) (p₂ := p₂) (q₁ := 1) (q₂ := ∞)
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).aestronglyMeasurable
      (hg.eNorm.pow_const p).aestronglyMeasurable).trans ?_
    rw [hind_norm, hgp_norm, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hp₁_pos.le _) hp.le,
      ← Real.rpow_mul hp₁_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one,
      ← ENNReal.rpow_mul, show (1 / p - 1 / r) * p = 1 - p / r by field_simp]
  have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hroot

end FiniteMeasureWeakLp

/-! ### Weak-`L^r` Multiplier Norming of `L^{q, p}` -/

section MultiplierDuality

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private lemma rpow_sub_rpow_le_rpow_sub_one_mul {x y p₀ : ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx0 : 0 < x) (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    x ^ p₀ - y ^ p₀ ≤ x ^ (p₀ - 1) * (x - y) := by
  have hyle : y ≤ y ^ p₀ * x ^ (1 - p₀) := by
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · rw [Real.zero_rpow hp0.ne', zero_mul]
    · have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hyx (sub_pos.2 hp1).le)
        (Real.rpow_nonneg hy0 p₀)
      rwa [← Real.rpow_add hypos, add_sub_cancel, Real.rpow_one] at h
  have hybound : x ^ (p₀ - 1) * y ≤ y ^ p₀ :=
    (mul_le_mul_of_nonneg_left hyle (Real.rpow_nonneg hx0.le _)).trans_eq <| by
      rw [mul_left_comm, ← Real.rpow_add hx0, show p₀ - 1 + (1 - p₀) = 0 by ring,
        Real.rpow_zero, mul_one]
  have hxp : x ^ (p₀ - 1) * x = x ^ p₀ := by
    rw [Real.rpow_sub hx0, Real.rpow_one, div_mul_cancel₀ _ hx0.ne']
  rw [mul_sub, hxp]; linarith

private lemma decreasingRearrangement_iSup_monotone {u : ℕ → β → ℝ≥0∞} (hmono : Monotone u)
    (t : ℝ) :
    ν.decreasingRearrangement (fun b ↦ ⨆ n, u n b) t =
      ⨆ n, ν.decreasingRearrangement (u n) t := by
  refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_)
    (iSup_le fun n ↦ ν.decreasingRearrangement_mono (fun b ↦ le_iSup (fun k ↦ u k b) n) t)
  rw [Measure.lt_decreasingRearrangement_iff,
    show {b | c < ⨆ n, u n b} = ⋃ n, {b | c < u n b} by ext b; simp [lt_iSup_iff],
    (show Monotone fun n ↦ {b | c < u n b} from
      fun _ _ hmn _ hb ↦ hb.trans_le (hmono hmn _)).measure_iUnion] at hc
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hc
  exact (ν.lt_decreasingRearrangement_iff.2 hn).trans_le
    (le_iSup (fun k ↦ ν.decreasingRearrangement (u k) t) n)

private lemma lintegral_biUnion_finset_le {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {ι : Type*} (S : Finset ι) (t : ι → Set γ) (f : γ → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ S, t i, f x ∂ρ ≤ ∑ i ∈ S, ∫⁻ x in t i, f x ∂ρ := by
  rw [← Finset.set_biUnion_coe, biUnion_eq_iUnion]
  exact (lintegral_iUnion_le (fun i : S ↦ t i.val) f).trans_eq
    (by rw [tsum_fintype]; exact Finset.sum_coe_sort S fun i ↦ ∫⁻ x in t i, f x ∂ρ)

private lemma eLorentzNorm_trunc_rpow_le_sum {u : β → ℝ} (hu_nonneg : ∀ b, 0 ≤ u b)
    {N : ℕ} (hu_sup : ∀ b, u b ≤ (2 : ℝ) ^ (N : ℤ))
    (hu_low : ∀ b, u b = 0 ∨ (2 : ℝ) ^ (-(N : ℤ)) ≤ u b)
    {p p₀ : ℝ} (hp : 0 < p) (hp0 : 0 < p₀) (hfin : ν {b | (2 : ℝ) ^ (-(N : ℤ)) ≤ u b} < ∞) :
    eLorentzNorm u (ENNReal.ofReal (p / p₀)) (ENNReal.ofReal p) ν ^ p ≤
      ENNReal.ofReal (2 ^ p / p₀) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ p *
            ((ν {b | (2 : ℝ) ^ k ≤ u b}).toReal ^ p₀ -
              (ν {b | (2 : ℝ) ^ (k + 1) ≤ u b}).toReal ^ p₀)) := by
  have hpp0 : 0 < p / p₀ := div_pos hp hp0
  rw [eLorentzNorm_eq_lintegral_rpow u (ENNReal.ofReal_pos.2 hpp0).ne'
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top ν, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpp0.le, inv_div]
  simp only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_inv, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  set M : ℤ → ℝ≥0∞ := fun k ↦ ν {b | (2 : ℝ) ^ k ≤ u b}
  have hM_fin : ∀ k : ℤ, -(N : ℤ) ≤ k → M k < ∞ := fun k hk ↦
    (measure_mono (s := {b | (2 : ℝ) ^ k ≤ u b}) (t := {b | (2 : ℝ) ^ (-(N : ℤ)) ≤ u b})
      fun b (hb : (2 : ℝ) ^ k ≤ u b) ↦ (zpow_le_zpow_right₀ one_le_two hk).trans hb).trans_lt hfin
  have hM_top : M ((N : ℤ) + 1) = 0 := by
    dsimp [M]
    rw [show {b | (2 : ℝ) ^ ((N : ℤ) + 1) ≤ u b} = ∅ from eq_empty_of_forall_notMem fun b hb ↦
      ((hu_sup b).trans_lt (zpow_lt_zpow_right₀ one_lt_two (lt_add_one _))).not_ge hb,
      measure_empty]
  have hrearr_zero : ∀ s : ℝ, (M (-(N : ℤ))).toReal < s →
      ν.decreasingRearrangement (‖u ·‖ₑ) s = 0 := fun s hs ↦
    le_antisymm (ν.decreasingRearrangement_le_iff.2
      ((measure_mono (s := {b | (0 : ℝ≥0∞) < ‖u b‖ₑ}) (t := {b | (2 : ℝ) ^ (-(N : ℤ)) ≤ u b})
        fun b (hb : (0 : ℝ≥0∞) < ‖u b‖ₑ) ↦
          (hu_low b).resolve_left fun h0 ↦ by simp [h0] at hb).trans
        ((ENNReal.ofReal_toReal hfin.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hs.le)))) zero_le
  have hrearr_Ioc : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∀ s ∈ Ioc (M (k + 1)).toReal (M k).toReal,
      ν.decreasingRearrangement (‖u ·‖ₑ) s ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) :=
    fun k hk s hs ↦ ν.decreasingRearrangement_le_iff.2 ((measure_mono fun b hb ↦ by
      simp only [mem_ofPred_eq, ← ofReal_norm, Real.norm_of_nonneg (hu_nonneg b),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (zpow_pos two_pos _).le] at hb; exact hb.le).trans
      ((ENNReal.ofReal_toReal
        (hM_fin (k + 1) (by linarith [(Finset.mem_Icc.1 hk).1])).ne).symm.trans_le
        (ENNReal.ofReal_le_ofReal hs.1.le)))
  have hcov : Ioc (0 : ℝ) (M (-(N : ℤ))).toReal ⊆
      ⋃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Ioc (M (k + 1)).toReal (M k).toReal :=
    fun s ⟨hs0, hsle⟩ ↦ by
      set F := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k ↦ s ≤ (M k).toReal)
      have hne : F.Nonempty :=
        ⟨-(N : ℤ), Finset.mem_filter.2 ⟨Finset.left_mem_Icc.2 (by omega), hsle⟩⟩
      set k := F.max' hne
      have hk_mem := Finset.mem_filter.1 (Finset.max'_mem F hne)
      refine mem_biUnion hk_mem.1 ⟨?_, hk_mem.2⟩
      by_cases htop : k = (N : ℤ)
      · change (M (k + 1)).toReal < s; rw [htop, hM_top, ENNReal.toReal_zero]; exact hs0
      · by_contra hnot; push Not at hnot
        have hle : k + 1 ≤ k := Finset.le_max' F (k + 1) (Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨by linarith [(Finset.mem_Icc.1 hk_mem.1).1], by
            have := (Finset.mem_Icc.1 hk_mem.1).2; omega⟩, hnot⟩)
        omega
  have hstep1 : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p₀ / p) * ν.decreasingRearrangement (‖u ·‖ₑ) s) ^ p *
        (ENNReal.ofReal s)⁻¹ =
      ∫⁻ s in Ioc (0 : ℝ) (M (-(N : ℤ))).toReal,
        ENNReal.ofReal (s ^ (p₀ - 1)) * ν.decreasingRearrangement (‖u ·‖ₑ) s ^ p := by
    rw [← Ioc_union_Ioi_eq_Ioi ENNReal.toReal_nonneg,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [hrearr_zero s hs, mul_zero, ENNReal.zero_rpow_of_pos hp, zero_mul],
      lintegral_zero, add_zero]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_right_comm, ofReal_rpow_mul_inv hs.1,
        div_mul_cancel₀ _ hp.ne']
  rw [hstep1, Finset.mul_sum]
  refine (lintegral_mono_set hcov).trans
    ((lintegral_biUnion_finset_le _ _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
  have hMk_le : (M (k + 1)).toReal ≤ (M k).toReal :=
    ENNReal.toReal_mono (hM_fin k (Finset.mem_Icc.1 hk).1).ne (measure_mono fun b
      (hb : (2 : ℝ) ^ (k + 1) ≤ u b) ↦ (zpow_le_zpow_right₀ one_le_two (by omega)).trans hb)
  have hbound : ∫⁻ s in Ioc (M (k + 1)).toReal (M k).toReal,
      ENNReal.ofReal (s ^ (p₀ - 1)) * ν.decreasingRearrangement (‖u ·‖ₑ) s ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ p *
        ∫⁻ s in Ioc (M (k + 1)).toReal (M k).toReal, ENNReal.ofReal (s ^ (p₀ - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact setLIntegral_mono' measurableSet_Ioc fun s hs ↦ by
      rw [mul_comm]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hrearr_Ioc k hk s hs) hp.le) _
  have hint_Ioc : ∫⁻ s in Ioc (M (k + 1)).toReal (M k).toReal, ENNReal.ofReal (s ^ (p₀ - 1)) =
      ENNReal.ofReal (((M k).toReal ^ p₀ - (M (k + 1)).toReal ^ p₀) / p₀) := by
    have hsplit : ∫⁻ s in Ioo (0 : ℝ) (M k).toReal, ENNReal.ofReal (s ^ (p₀ - 1)) =
        (∫⁻ s in Ioo (0 : ℝ) (M (k + 1)).toReal, ENNReal.ofReal (s ^ (p₀ - 1))) +
          ∫⁻ s in Ioo (M (k + 1)).toReal (M k).toReal, ENNReal.ofReal (s ^ (p₀ - 1)) := by
      simp_rw [setLIntegral_congr Ioo_ae_eq_Ioc]
      rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc ENNReal.toReal_nonneg hMk_le]
    rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ENNReal.toReal_nonneg,
      TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ENNReal.toReal_nonneg, sub_add_cancel]
      at hsplit
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ENNReal.sub_eq_of_eq_add_rev ENNReal.ofReal_ne_top hsplit,
      ← ENNReal.ofReal_sub _ (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hp0.le),
      sub_div]
  refine hbound.trans_eq ?_
  rw [hint_Ioc, ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow : ((2 : ℝ) ^ (k + 1)) ^ p = (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ p := by
    rw [zpow_add₀ two_ne_zero, zpow_one, Real.mul_rpow (zpow_pos two_pos _).le two_pos.le,
      mul_comm]
  rw [hpow]; dsimp [M]; ring

/-- **Product weak-`L^r` multiplier norming of `L^{q, p}`.** For `σ`-finite measures `μ` and `ν`,
exponents `0 < p, q, r < ∞` with `1 / q + 1 / r = 1 / p`, and a `(μ.prod ν)`-almost everywhere
strongly measurable function `v : α × β → E` into a real normed space `E`, the
`L^p(μ; L^{q, p}(ν))` norm of `v` is bounded by `2 * (q / p) ^ (1 / p)` times the supremum of
`eLpNorm (w • v) (ofReal p) (μ.prod ν)` over bounded, finite-measure-supported nonnegative
measurable multipliers `w : α × β → ℝ≥0` with `eLorentzNorm (w(a, ·)) (ofReal r) ∞ ν ≤ 1` for
every `a`. -/
theorem eLpNorm_eLorentzNorm_le_iSup_mul_eLpNorm [SigmaFinite μ] [SigmaFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / q + 1 / r = 1 / p)
    {v : α × β → E} (hv : AEStronglyMeasurable v (μ.prod ν)) :
    eLpNorm (fun a ↦ eLorentzNorm (fun b ↦ v (a, b)) (ENNReal.ofReal q) (ENNReal.ofReal p) ν)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * (q / p) ^ (1 / p)) *
        ⨆ (w : α × β → ℝ≥0) (_ : Measurable w)
          (_ : (∃ M : ℝ≥0, ∀ z, w z ≤ M) ∧
            (∃ A : Set α, ∃ B : Set β, MeasurableSet A ∧ MeasurableSet B ∧ μ A < ∞ ∧ ν B < ∞ ∧
              Function.support (fun z ↦ (w z : ℝ)) ⊆ A ×ˢ B) ∧
            ∀ a, eLorentzNorm (fun b ↦ ((w (a, b) : ℝ≥0) : ℝ))
              (ENNReal.ofReal r) ∞ ν ≤ (1 : ℝ≥0∞)),
          eLpNorm (fun z ↦ ((w z : ℝ≥0) : ℝ) • v z) (ENNReal.ofReal p) (μ.prod ν) := by
  classical
  set p₀ : ℝ := p / q
  have hp0 : 0 < p₀ := div_pos hp hq
  have hp1 : p₀ < 1 := by
    have hq_lt_p : 1 / q < 1 / p := by linarith [div_pos one_pos hr]
    exact (div_lt_one hq).2 ((one_div_lt_one_div hq hp).1 hq_lt_p)
  have hq_eq : q = p / p₀ := by dsimp [p₀]; field_simp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hC_pos : 0 < 2 * (q / p) ^ (1 / p) := by positivity
  set S : ℝ≥0∞ := ⨆ (w : α × β → ℝ≥0) (_ : Measurable w)
    (_ : (∃ M : ℝ≥0, ∀ z, w z ≤ M) ∧
      (∃ A : Set α, ∃ B : Set β, MeasurableSet A ∧ MeasurableSet B ∧ μ A < ∞ ∧ ν B < ∞ ∧
        Function.support (fun z ↦ (w z : ℝ)) ⊆ A ×ˢ B) ∧
      ∀ a, eLorentzNorm (fun b ↦ ((w (a, b) : ℝ≥0) : ℝ))
        (ENNReal.ofReal r) ∞ ν ≤ (1 : ℝ≥0∞)),
    eLpNorm (fun z ↦ ((w z : ℝ≥0) : ℝ) • v z) (ENNReal.ofReal p) (μ.prod ν)
  set v_rep : α × β → E := hv.mk v
  have hv_meas : Measurable fun z ↦ ‖v_rep z‖ := hv.stronglyMeasurable_mk.norm.measurable
  set u : ℕ → α × β → ℝ := fun N z ↦
    if z.1 ∈ spanningSets μ N ∧ z.2 ∈ spanningSets ν N ∧ (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖v_rep z‖ then
      min ‖v_rep z‖ ((2 : ℝ) ^ (N : ℤ)) else 0
  have hu_meas : ∀ N, Measurable (u N) := fun N ↦
    Measurable.ite (((measurableSet_spanningSets μ N).preimage measurable_fst).inter
      (((measurableSet_spanningSets ν N).preimage measurable_snd).inter
        (measurableSet_le measurable_const hv_meas))) (hv_meas.min measurable_const)
      measurable_const
  have hu_nn : ∀ N z, 0 ≤ u N z := fun N z ↦ by
    dsimp [u]; split_ifs; exacts [le_min (norm_nonneg _) (zpow_pos two_pos _).le, le_rfl]
  have hu_le : ∀ N z, u N z ≤ ‖v_rep z‖ := fun N z ↦ by
    dsimp [u]; split_ifs; exacts [min_le_left _ _, norm_nonneg _]
  have hu_mono : Monotone u := fun N₁ N₂ hN z ↦ by
    dsimp [u]; split_ifs with h1 h2
    · exact min_le_min_left _ (zpow_le_zpow_right₀ one_le_two (Int.ofNat_le.2 hN))
    · exact (h2 ⟨spanningSets_mono hN h1.1, spanningSets_mono hN h1.2.1,
        (zpow_le_zpow_right₀ one_le_two (neg_le_neg (Int.ofNat_le.2 hN))).trans h1.2.2⟩).elim
    · exact le_min (norm_nonneg _) (zpow_pos two_pos _).le
    · exact le_rfl
  have hu_iSup : ∀ z, ⨆ N, ENNReal.ofReal (u N z) = ‖v_rep z‖ₑ := fun z ↦ by
    refine le_antisymm (iSup_le fun N ↦ (ENNReal.ofReal_le_ofReal (hu_le N z)).trans_eq
      (ofReal_norm (v_rep z))) ?_
    by_cases h0 : v_rep z = 0; · simp [h0]
    have hpos : 0 < ‖v_rep z‖ := norm_pos_iff.2 h0
    obtain ⟨N₁, hN₁⟩ := mem_iUnion.1 (iUnion_spanningSets μ ▸ mem_univ z.1)
    obtain ⟨N₂, hN₂⟩ := mem_iUnion.1 (iUnion_spanningSets ν ▸ mem_univ z.2)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt ‖v_rep z‖
    obtain ⟨N₄, hN₄⟩ := exists_nat_gt ‖v_rep z‖⁻¹
    set N := max (max N₁ N₂) (max N₃ N₄)
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ (N : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hup : ‖v_rep z‖ ≤ (2 : ℝ) ^ (N : ℤ) :=
      hN₃.le.trans ((Nat.cast_le.2 (le_trans (le_max_left _ _) (le_max_right _ _))).trans h2N)
    have hlow : (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖v_rep z‖ := by
      rw [zpow_neg, inv_le_comm₀ (zpow_pos two_pos _) hpos]
      exact hN₄.le.trans
        ((Nat.cast_le.2 (le_trans (le_max_right _ _) (le_max_right _ _))).trans h2N)
    have huN : u N z = ‖v_rep z‖ := by
      dsimp [u]
      rw [ite_eq_left_iff.2 fun h ↦ (h ⟨spanningSets_mono (le_trans (le_max_left _ _)
        (le_max_left _ _)) hN₁, spanningSets_mono (le_trans (le_max_right _ _) (le_max_left _ _))
        hN₂, hlow⟩).elim, min_eq_left hup]
    rw [← ofReal_norm, ← huN]; exact le_iSup (fun k ↦ ENNReal.ofReal (u k z)) N
  have htrunc_bound : ∀ N : ℕ,
      ∫⁻ a, eLorentzNorm (fun b ↦ u N (a, b)) (ENNReal.ofReal (p / p₀))
          (ENNReal.ofReal p) ν ^ p ∂μ ≤
        ENNReal.ofReal (2 ^ p / p₀) * S ^ p := fun N ↦ by
    set M : ℤ → α → ℝ≥0∞ := fun k a ↦ ν {b | (2 : ℝ) ^ k ≤ u N (a, b)}
    have hM_meas : ∀ k : ℤ, Measurable (M k) := fun k ↦
      measurable_measure_prod_right (measurableSet_le measurable_const (hu_meas N))
    have hM_fin : ∀ k : ℤ, ∀ a, M k a < ∞ := fun k a ↦
      (measure_mono (s := {b | (2 : ℝ) ^ k ≤ u N (a, b)}) (t := spanningSets ν N)
        fun b (hb : (2 : ℝ) ^ k ≤ u N (a, b)) ↦ by
        by_contra hbB; exact (zpow_pos two_pos k).not_ge
          ((show u N (a, b) = 0 by dsimp [u]; simp [hbB]) ▸ hb)).trans_lt
        (measure_spanningSets_lt_top ν N)
    set c : ℤ → α → ℝ := fun k a ↦ if 0 < M k a then (M k a).toReal ^ (-(1 / r)) else 0
    have hc_meas : ∀ k : ℤ, Measurable (c k) := fun k ↦
      ((hM_meas k).ennreal_toReal.pow_const _).ite (measurableSet_lt measurable_const (hM_meas k))
        measurable_const
    have hc_nn : ∀ k a, 0 ≤ c k a := fun k a ↦ by
      dsimp [c]; split_ifs; exacts [Real.rpow_nonneg ENNReal.toReal_nonneg _, le_rfl]
    set E : ℤ → Set (α × β) := fun k ↦ {z | (2 : ℝ) ^ k ≤ u N z ∧ u N z < (2 : ℝ) ^ (k + 1)}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      (measurableSet_le measurable_const (hu_meas N)).inter
        (measurableSet_lt (hu_meas N) measurable_const)
    have hE_disj : ∀ k₁ k₂ : ℤ, k₁ ≠ k₂ → Disjoint (E k₁) (E k₂) := fun k₁ k₂ hne ↦
      Set.disjoint_left.2 fun _ h1 h2 ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h1.2.not_ge ((zpow_le_zpow_right₀ one_le_two (by omega)).trans h2.1)
        · exact h2.2.not_ge ((zpow_le_zpow_right₀ one_le_two (by omega)).trans h1.1)
    set wM : ℕ → α × β → ℝ≥0 := fun K z ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (E k).indicator (fun z ↦ Real.toNNReal (min (c k z.1) ((2 : ℝ) ^ K))) z
    have hwM_meas : ∀ K, Measurable (wM K) := fun K ↦ Finset.measurable_sum _ fun k _ ↦
      (((hc_meas k).comp measurable_fst).min measurable_const).real_toNNReal.indicator (hE_meas k)
    have hwM_val : ∀ K k, k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) → ∀ z ∈ E k,
        (wM K z : ℝ) = min (c k z.1) ((2 : ℝ) ^ K) := fun K k hk z hz ↦ by
      rw [show wM K z = Real.toNNReal (min (c k z.1) ((2 : ℝ) ^ K)) by
        dsimp [wM]; rw [Finset.sum_eq_single k (fun j _ hjk ↦ indicator_of_notMem
          (Set.disjoint_left.1 (hE_disj k j hjk.symm) hz) _) (fun h ↦ (h hk).elim),
          indicator_of_mem hz], Real.coe_toNNReal _ (le_min (hc_nn k z.1) (by positivity))]
    have hwM_le_S : ∀ K : ℕ,
        ∫⁻ z, (ENNReal.ofReal ((wM K z : ℝ) * u N z)) ^ p ∂(μ.prod ν) ≤ S ^ p := by
      intro K
      have hbdd : ∃ M₀ : ℝ≥0, ∀ z, wM K z ≤ M₀ := ⟨Real.toNNReal ((2 : ℝ) ^ K), fun z ↦ by
        by_cases hmem : ∃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), z ∈ E k
        · rcases hmem with ⟨k, hk, hz⟩
          rw [← NNReal.coe_le_coe, hwM_val K k hk z hz, Real.coe_toNNReal _ (by positivity)]
          exact min_le_right _ _
        · push Not at hmem
          rw [show wM K z = 0 from Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hmem k hk) _]
          exact bot_le⟩
      have hsupp : ∃ A₀ : Set α, ∃ B₀ : Set β, MeasurableSet A₀ ∧ MeasurableSet B₀ ∧
          μ A₀ < ∞ ∧ ν B₀ < ∞ ∧ Function.support (fun z ↦ (wM K z : ℝ)) ⊆ A₀ ×ˢ B₀ :=
        ⟨spanningSets μ N, spanningSets ν N, measurableSet_spanningSets μ N,
          measurableSet_spanningSets ν N, measure_spanningSets_lt_top μ N,
          measure_spanningSets_lt_top ν N, fun z hz ↦ by
            by_contra hnot
            have hu0 : u N z = 0 := ite_eq_right_iff.2 fun h ↦ (hnot ⟨h.1, h.2.1⟩).elim
            exact hz (by simp [show wM K z = 0 from Finset.sum_eq_zero fun k _ ↦
              indicator_of_notMem (fun (h : z ∈ E k) ↦ (zpow_pos two_pos k).not_ge (hu0 ▸ h.1)) _])⟩
      have hweak : ∀ a, eLorentzNorm (fun b ↦ ((wM K (a, b) : ℝ≥0) : ℝ))
          (ENNReal.ofReal r) ∞ ν ≤ (1 : ℝ≥0∞) := fun a ↦ by
        have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
        rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hr0 ENNReal.ofReal_ne_top ν]
        refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
        set S_t := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k ↦ t < min (c k a) ((2 : ℝ) ^ K))
        by_cases hne : S_t.Nonempty
        · set k₀ := S_t.min' hne
          have hk₀ := Finset.mem_filter.1 (Finset.min'_mem S_t hne)
          have hsub : {b | ENNReal.ofReal t < ‖(wM K (a, b) : ℝ)‖ₑ} ⊆
              {b | (2 : ℝ) ^ k₀ ≤ u N (a, b)} := fun b hb ↦ by
            simp only [mem_ofPred_eq, ← ofReal_norm, Real.norm_of_nonneg (NNReal.coe_nonneg _),
              ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at hb
            have hmem : ∃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (a, b) ∈ E k := by
              by_contra hno; push Not at hno
              have h0 : wM K (a, b) = 0 :=
                Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hno k hk) _
              simp [h0] at hb; linarith
            rcases hmem with ⟨k, hk, hzk⟩; rw [hwM_val K k hk (a, b) hzk] at hb
            exact (zpow_le_zpow_right₀ one_le_two
              (Finset.min'_le S_t k (Finset.mem_filter.2 ⟨hk, hb⟩))).trans hzk.1
          have ht_lt_c : t < c k₀ a := lt_of_lt_of_le hk₀.2 (min_le_left _ _)
          have hM_pos : 0 < M k₀ a := by by_contra h0; simp [c, h0] at ht_lt_c; linarith
          have hM_rp : 0 < (M k₀ a).toReal := ENNReal.toReal_pos hM_pos.ne' (hM_fin k₀ a).ne
          rw [show c k₀ a = (M k₀ a).toReal ^ (-(1 / r)) from
            ite_eq_left_iff.2 fun h ↦ (h hM_pos).elim] at ht_lt_c
          calc ENNReal.ofReal t * ν {b | ENNReal.ofReal t < ‖(wM K (a, b) : ℝ)‖ₑ} ^
                ((ENNReal.ofReal r)⁻¹).toReal
              ≤ ENNReal.ofReal t * (M k₀ a) ^ (1 / r) := by
                rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, one_div]
                exact mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity)) _
            _ = ENNReal.ofReal (t * (M k₀ a).toReal ^ (1 / r)) := by
                conv_lhs => rw [← ENNReal.ofReal_toReal (hM_fin k₀ a).ne]
                rw [ENNReal.ofReal_rpow_of_pos hM_rp, ← ENNReal.ofReal_mul ht.le]
            _ ≤ 1 := (ENNReal.ofReal_le_ofReal <| by
                have := mul_le_mul_of_nonneg_right ht_lt_c.le
                  (Real.rpow_nonneg hM_rp.le (1 / r))
                rwa [← Real.rpow_add hM_rp, neg_add_cancel, Real.rpow_zero] at this
                ).trans_eq ENNReal.ofReal_one
        · have hempty : {b | ENNReal.ofReal t < ‖(wM K (a, b) : ℝ)‖ₑ} = ∅ :=
            eq_empty_of_forall_notMem fun b hb ↦ by
              simp only [mem_ofPred_eq, ← ofReal_norm, Real.norm_of_nonneg (NNReal.coe_nonneg _),
                ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at hb
              by_cases hmem : ∃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (a, b) ∈ E k
              · rcases hmem with ⟨k, hk, hzk⟩; rw [hwM_val K k hk (a, b) hzk] at hb
                exact hne ⟨k, Finset.mem_filter.2 ⟨hk, hb⟩⟩
              · push Not at hmem
                have h0 : wM K (a, b) = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hmem k hk) _
                simp [h0] at hb; linarith
          rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos
            (ENNReal.toReal_inv _ ▸ inv_pos.2 (ENNReal.toReal_pos hr0 ENNReal.ofReal_ne_top)),
            mul_zero]; exact zero_le_one
      have hsm : AEStronglyMeasurable (fun z ↦ ((wM K z : ℝ≥0) : ℝ) • v z) (μ.prod ν) :=
        (measurable_coe_nnreal_real.comp (hwM_meas K)).aestronglyMeasurable.smul hv
      calc ∫⁻ z, (ENNReal.ofReal ((wM K z : ℝ) * u N z)) ^ p ∂(μ.prod ν)
          ≤ ∫⁻ z, ‖((wM K z : ℝ≥0) : ℝ) • v z‖ₑ ^ p ∂(μ.prod ν) :=
            lintegral_mono_ae (hv.ae_eq_mk.mono fun z hz ↦ ENNReal.rpow_le_rpow (by
              rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _), hz]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hu_le N z)
                (NNReal.coe_nonneg _))) hp.le)
        _ = eLpNorm (fun z ↦ ((wM K z : ℝ≥0) : ℝ) • v z) (ENNReal.ofReal p) (μ.prod ν) ^ p := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hsm]
            simp only [ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul,
              inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
        _ ≤ S ^ p := ENNReal.rpow_le_rpow (le_iSup_of_le (wM K) (le_iSup_of_le (hwM_meas K)
            (le_iSup_of_le ⟨hbdd, hsupp, hweak⟩ le_rfl))) hp.le
    have hK_mono : Monotone fun K : ℕ ↦ fun z : α × β ↦
        (ENNReal.ofReal ((wM K z : ℝ) * u N z)) ^ p := fun K₁ K₂ hK z ↦
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by
        by_cases hmem : ∃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), z ∈ E k
        · rcases hmem with ⟨k, hk, hzk⟩
          rw [hwM_val K₁ k hk z hzk, hwM_val K₂ k hk z hzk]
          exact min_le_min_left _ (pow_le_pow_right₀ one_le_two hK)
        · push Not at hmem
          simp [Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hmem k hk) _, wM])
        (hu_nn N z))) hp.le
    have hK_meas : ∀ K : ℕ, Measurable fun z : α × β ↦
        (ENNReal.ofReal ((wM K z : ℝ) * u N z)) ^ p := fun K ↦
      (ENNReal.measurable_ofReal.comp
        ((measurable_coe_nnreal_real.comp (hwM_meas K)).mul (hu_meas N))).pow_const _
    have hpt_lower : ∀ a,
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ p *
            ((M k a).toReal ^ p₀ - (M (k + 1) a).toReal ^ p₀)) ≤
        ∫⁻ b, ⨆ K : ℕ, (ENNReal.ofReal ((wM K (a, b) : ℝ) * u N (a, b))) ^ p ∂ν := fun a ↦ by
      set E_a : ℤ → Set β := fun k ↦ {b | (a, b) ∈ E k}
      have hEa_meas : ∀ k, MeasurableSet (E_a k) := fun k ↦
        (hE_meas k).preimage measurable_prodMk_left
      have hEa_disj : Set.PairwiseDisjoint (↑(Finset.Icc (-(N : ℤ)) (N : ℤ))) E_a :=
        fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.2 fun b (h1 : b ∈ E_a k₁) (h2 : b ∈ E_a k₂) ↦
          Set.disjoint_left.1 (hE_disj k₁ k₂ hne) h1 h2
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        ((lintegral_biUnion_finset (t := E_a) hEa_disj
          (fun k _ ↦ hEa_meas k) _).symm.trans_le (setLIntegral_le_lintegral _ _))
      have hM_le : M (k + 1) a ≤ M k a := measure_mono fun b (hb : (2 : ℝ) ^ (k + 1) ≤ u N (a, b)) ↦
        (zpow_le_zpow_right₀ one_le_two (by omega)).trans hb
      by_cases hM0 : M k a = 0
      · simp [hM0, nonpos_iff_eq_zero.1 (hM0 ▸ hM_le), Real.zero_rpow hp0.ne']
      have hMrp : 0 < (M k a).toReal := ENNReal.toReal_pos hM0 (hM_fin k a).ne
      have hEa_eq : ν (E_a k) = M k a - M (k + 1) a := by
        rw [show E_a k = {b | (2 : ℝ) ^ k ≤ u N (a, b)} \ {b | (2 : ℝ) ^ (k + 1) ≤ u N (a, b)} by
          ext b; simp [E_a, E]]
        exact measure_sdiff (fun b (hb : (2 : ℝ) ^ (k + 1) ≤ u N (a, b)) ↦
          (zpow_le_zpow_right₀ one_le_two (by omega)).trans hb)
          (measurableSet_le measurable_const
            ((hu_meas N).comp measurable_prodMk_left)).nullMeasurableSet
          (hM_fin (k + 1) a).ne
      have hstep : (M k a).toReal ^ p₀ - (M (k + 1) a).toReal ^ p₀ ≤
          (c k a) ^ p * ((M k a).toReal - (M (k + 1) a).toReal) := by
        have hc_pow : (c k a) ^ p = (M k a).toReal ^ (p₀ - 1) := by
          rw [show c k a = (M k a).toReal ^ (-(1 / r)) from
            ite_eq_left_iff.2 fun h ↦ (h (pos_iff_ne_zero.2 hM0)).elim,
            ← Real.rpow_mul hMrp.le]
          congr 1; dsimp [p₀]
          have hsub : -(1 / r) = 1 / q - 1 / p := by linarith
          rw [hsub, sub_mul, one_div_mul_cancel hp.ne', div_eq_mul_one_div p q, mul_comm p (1 / q)]
        exact hc_pow ▸ rpow_sub_rpow_le_rpow_sub_one_mul ENNReal.toReal_nonneg
          (ENNReal.toReal_mono (hM_fin k a).ne hM_le) hMrp hp0 hp1
      have hconst_le : ENNReal.ofReal (((2 : ℝ) ^ k) ^ p *
          ((M k a).toReal ^ p₀ - (M (k + 1) a).toReal ^ p₀)) ≤
          ENNReal.ofReal ((c k a * (2 : ℝ) ^ k) ^ p) * ν (E_a k) := by
        rw [hEa_eq, ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (hM_fin k a).ne),
          ENNReal.toReal_sub_of_le hM_le (hM_fin k a).ne,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (hc_nn k a)
            (zpow_pos two_pos _).le) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmp : (c k a * (2 : ℝ) ^ k) ^ p = ((2 : ℝ) ^ k) ^ p * (c k a) ^ p := by
          rw [Real.mul_rpow (hc_nn k a) (zpow_pos two_pos _).le, mul_comm]
        rw [hmp, mul_assoc]; exact mul_le_mul_of_nonneg_left hstep (by positivity)
      refine hconst_le.trans ?_
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hEa_meas k) fun b hb ↦ by
        obtain ⟨K, hK⟩ := exists_nat_gt (c k a)
        refine le_trans ?_ (le_iSup (fun K ↦
          (ENNReal.ofReal ((wM K (a, b) : ℝ) * u N (a, b))) ^ p) K)
        rw [hwM_val K k hk (a, b) hb, min_eq_left (hK.le.trans (by
            exact_mod_cast (Nat.lt_two_pow_self (n := K)).le)),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hc_nn k a) (hu_nn N (a, b))) hp.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hb.1 (hc_nn k a)) hp.le)
    have hsum_meas : Measurable fun a ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ p * ((M k a).toReal ^ p₀ - (M (k + 1) a).toReal ^ p₀)) :=
      Finset.measurable_sum _ fun k _ ↦ ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((hM_meas k).ennreal_toReal.pow_const _).sub
          ((hM_meas (k + 1)).ennreal_toReal.pow_const _)))
    calc ∫⁻ a, eLorentzNorm (fun b ↦ u N (a, b)) (ENNReal.ofReal (p / p₀))
          (ENNReal.ofReal p) ν ^ p ∂μ
        ≤ ∫⁻ a, ENNReal.ofReal (2 ^ p / p₀) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ p *
              ((M k a).toReal ^ p₀ - (M (k + 1) a).toReal ^ p₀)) ∂μ :=
          lintegral_mono fun a ↦ eLorentzNorm_trunc_rpow_le_sum (fun b ↦ hu_nn N (a, b))
            (fun b ↦ by dsimp [u]; split_ifs; exacts [min_le_right _ _, (zpow_pos two_pos _).le])
            (fun b ↦ by
              dsimp [u]; split_ifs with h
              · exact Or.inr (le_min h.2.2 (zpow_le_zpow_right₀ one_le_two (by omega)))
              · exact Or.inl rfl) hp hp0 (hM_fin (-(N : ℤ)) a)
      _ ≤ ENNReal.ofReal (2 ^ p / p₀) * ∫⁻ a, ∫⁻ b, ⨆ K : ℕ,
            (ENNReal.ofReal ((wM K (a, b) : ℝ) * u N (a, b))) ^ p ∂ν ∂μ := by
          rw [lintegral_const_mul _ hsum_meas]; exact mul_le_mul_right (lintegral_mono hpt_lower) _
      _ = ENNReal.ofReal (2 ^ p / p₀) * ∫⁻ z, ⨆ K : ℕ,
            (ENNReal.ofReal ((wM K z : ℝ) * u N z)) ^ p ∂(μ.prod ν) := by
          rw [lintegral_prod _ (Measurable.iSup hK_meas).aemeasurable]
      _ ≤ ENNReal.ofReal (2 ^ p / p₀) * S ^ p := by
          rw [lintegral_iSup hK_meas hK_mono]; exact mul_le_mul_right (iSup_le hwM_le_S) _
  have hlor_iSup : ∀ a,
      eLorentzNorm (fun b ↦ v_rep (a, b)) (ENNReal.ofReal (p / p₀)) (ENNReal.ofReal p) ν ^ p =
        ⨆ N, eLorentzNorm (fun b ↦ u N (a, b)) (ENNReal.ofReal (p / p₀))
          (ENNReal.ofReal p) ν ^ p := fun a ↦ by
    have hq0 : ENNReal.ofReal (p / p₀) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hp hp0)).ne'
    have hpp : ((ENNReal.ofReal p)⁻¹).toReal * p = 1 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, inv_mul_cancel₀ hp.ne']
    have hu_enorm_mono : Monotone fun N : ℕ ↦ fun b : β ↦ ‖u N (a, b)‖ₑ := fun N₁ N₂ hN b ↦ by
      dsimp only
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (hu_nn N₁ _),
        Real.norm_of_nonneg (hu_nn N₂ _)]
      exact ENNReal.ofReal_le_ofReal (hu_mono hN (a, b))
    rw [eLorentzNorm_eq_lintegral_rpow _ hq0 hp_ne0 ENNReal.ofReal_ne_top ν,
      ← ENNReal.rpow_mul, hpp, ENNReal.rpow_one, ENNReal.toReal_ofReal hp.le]
    simp_rw [eLorentzNorm_eq_lintegral_rpow _ hq0 hp_ne0 ENNReal.ofReal_ne_top ν,
      ← ENNReal.rpow_mul, hpp, ENNReal.rpow_one, ENNReal.toReal_ofReal hp.le]
    set g : ℕ → ℝ → ℝ≥0∞ := fun N s ↦
      (ENNReal.ofReal s ^ ((ENNReal.ofReal (p / p₀))⁻¹).toReal *
        ν.decreasingRearrangement (fun b ↦ ‖u N (a, b)‖ₑ) s) ^ p * (ENNReal.ofReal s)⁻¹
    have hg_meas : ∀ N, Measurable (g N) := fun _ ↦
      (((ENNReal.measurable_ofReal.pow_const _).mul
        (ν.measurable_decreasingRearrangement _)).pow_const _).mul ENNReal.measurable_ofReal.fun_inv
    rw [← lintegral_iSup (f := g) hg_meas
      (fun N₁ N₂ hN s ↦ mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right
        (ν.decreasingRearrangement_mono (hu_enorm_mono hN) s) _) hp.le) _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hfun : (fun b ↦ ‖v_rep (a, b)‖ₑ) = fun b ↦ ⨆ N, ‖u N (a, b)‖ₑ := by
      ext b; rw [← hu_iSup (a, b)]
      exact iSup_congr fun N ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hu_nn N (a, b))]
    rw [hfun, decreasingRearrangement_iSup_monotone hu_enorm_mono s,
      ENNReal.mul_iSup, ENNReal.iSup_rpow_of_nonneg hp.le, ENNReal.iSup_mul]
  have hlor_mono : Monotone fun N : ℕ ↦ fun a : α ↦
      eLorentzNorm (fun b ↦ u N (a, b)) (ENNReal.ofReal (p / p₀)) (ENNReal.ofReal p) ν ^ p :=
    fun N₁ N₂ hN a ↦ ENNReal.rpow_le_rpow (eLorentzNorm_mono_ae (ae_of_all _ fun b ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (hu_nn N₁ _),
        Real.norm_of_nonneg (hu_nn N₂ _)]
      exact ENNReal.ofReal_le_ofReal (hu_mono hN (a, b))) _ _) hp.le
  have hpow_final :
      eLpNorm (fun a ↦ eLorentzNorm (fun b ↦ v (a, b)) (ENNReal.ofReal q) (ENNReal.ofReal p) ν)
        (ENNReal.ofReal p) μ ^ p ≤ (ENNReal.ofReal (2 * (q / p) ^ (1 / p)) * S) ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (AEStronglyMeasurable.aemeasurable_eLorentzNorm_prod_right hv _ _).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp.ne', ENNReal.rpow_one, eNorm_eq_self, hq_eq]
    have hcongr : (fun a ↦ eLorentzNorm (fun b ↦ v (a, b)) (ENNReal.ofReal (p / p₀))
        (ENNReal.ofReal p) ν ^ p) =ᵐ[μ]
        fun a ↦ eLorentzNorm (fun b ↦ v_rep (a, b)) (ENNReal.ofReal (p / p₀))
          (ENNReal.ofReal p) ν ^ p :=
      (Measure.ae_ae_of_ae_prod hv.ae_eq_mk).mono fun a ha ↦ by
        dsimp only; rw [eLorentzNorm_congr_ae ha]
    rw [lintegral_congr_ae hcongr]
    simp_rw [hlor_iSup]
    rw [lintegral_iSup (fun N ↦ (Measurable.eLorentzNorm_prod_right (hu_meas N) _ _).pow_const _)
      hlor_mono]
    refine (iSup_le htrunc_bound).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← hq_eq, ← one_div,
      ENNReal.ofReal_rpow_of_nonneg hC_pos.le hp.le,
      Real.mul_rpow two_pos.le (Real.rpow_nonneg (div_pos hq hp).le _),
      ← Real.rpow_mul (div_pos hq hp).le, one_div_mul_cancel hp.ne', Real.rpow_one]
    congr 2; dsimp [p₀]; field_simp
  have hroot := ENNReal.rpow_le_rpow hpow_final (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hroot

/-- **Weak-`L^r` multiplier norming against `𝕜`-valued multipliers (`𝕜 = ℝ` or `ℂ`) with
`L^∞_a L^{r, ∞}_b` norm at most `1`.** -/
theorem eLpNorm_eLorentzNorm_le_iSup_essSup_mul [SigmaFinite μ] [SigmaFinite ν]
    (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / q + 1 / r = 1 / p)
    {v : α × β → E} (hv : AEStronglyMeasurable v (μ.prod ν)) :
    eLpNorm (fun a ↦ eLorentzNorm (fun b ↦ v (a, b)) (ENNReal.ofReal q) (ENNReal.ofReal p) ν)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * (q / p) ^ (1 / p)) *
        ⨆ (f : α × β → 𝕜) (_ : AEStronglyMeasurable f (μ.prod ν))
          (_ : eLpNormEssSup (fun a ↦ eLorentzNorm (fun b ↦ f (a, b))
            (ENNReal.ofReal r) ∞ ν) μ ≤ 1),
          eLpNorm (fun z ↦ f z • v z) (ENNReal.ofReal p) (μ.prod ν) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  refine (eLpNorm_eLorentzNorm_le_iSup_mul_eLpNorm hp hq hr hpqr hv).trans
    (mul_le_mul_right (iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun hcond ↦ ?_) _)
  have hf_meas : AEStronglyMeasurable (fun z ↦ (((w z : ℝ≥0) : ℝ) : 𝕜)) (μ.prod ν) :=
    (RCLike.continuous_ofReal.measurable.comp
      (measurable_coe_nnreal_real.comp hw)).aestronglyMeasurable
  refine le_iSup_of_le (fun z ↦ (((w z : ℝ≥0) : ℝ) : 𝕜))
    (le_iSup_of_le hf_meas (le_iSup_of_le ?_ le_rfl))
  rw [eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le 1 (ae_of_all _ fun a ↦ ?_)
  have heq : EquimeasurableENorm (fun b ↦ (((w (a, b) : ℝ≥0) : ℝ) : 𝕜)) ν
      (fun b ↦ ((w (a, b) : ℝ≥0) : ℝ)) ν :=
    equimeasurableENorm_iff.2 fun _ ↦ by
      congr 1; ext b; simp [← ofReal_norm]
  simpa only [eNorm_eq_self, heq.eLorentzNorm_eq] using hcond.2.2 a

/-- **Single-space weak-`L^r` multiplier norming of `L^{q, p}(ν)`.** For a `σ`-finite measure `ν`,
exponents `0 < p, q, r < ∞` with `1 / q + 1 / r = 1 / p`, and a `ν`-almost everywhere strongly
measurable `v : β → E` into a real normed space `E`, `eLorentzNorm v (ofReal q) (ofReal p) ν` is
bounded by `2 * (q / p) ^ (1 / p)` times the supremum of `eLpNorm (w • v) (ofReal p) ν` over
bounded, finite-measure-supported nonnegative measurable multipliers `w : β → ℝ≥0` with
`eLorentzNorm w (ofReal r) ∞ ν ≤ 1`. -/
theorem eLorentzNorm_le_iSup_mul_eLpNorm [SigmaFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / q + 1 / r = 1 / p)
    {v : β → E} (hv : AEStronglyMeasurable v ν) :
    eLorentzNorm v (ENNReal.ofReal q) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (2 * (q / p) ^ (1 / p)) *
        ⨆ (w : β → ℝ≥0) (_ : Measurable w)
          (_ : (∃ M : ℝ≥0, ∀ b, w b ≤ M) ∧
            (∃ B : Set β, MeasurableSet B ∧ ν B < ∞ ∧
              Function.support (fun b ↦ (w b : ℝ)) ⊆ B) ∧
            eLorentzNorm (fun b ↦ ((w b : ℝ≥0) : ℝ)) (ENNReal.ofReal r) ∞ ν ≤ (1 : ℝ≥0∞)),
          eLpNorm (fun b ↦ ((w b : ℝ≥0) : ℝ) • v b) (ENNReal.ofReal p) ν := by
  have hmp := measurePreserving_prod_snd_dirac ν
  have hmain := eLpNorm_eLorentzNorm_le_iSup_mul_eLpNorm (μ := Measure.dirac ()) (ν := ν)
    hp hq hr hpqr (hv.comp_measurePreserving hmp)
  dsimp only [Function.comp_apply] at hmain
  rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hp).ne' (by simp),
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _), Pi.one_apply,
    ENNReal.one_rpow, mul_one, eNorm_eq_self] at hmain
  refine hmain.trans (mul_le_mul_right (iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun hcond ↦ ?_) _)
  set w₀ : β → ℝ≥0 := fun b ↦ w ((), b)
  have hw₀ : Measurable w₀ := hw.comp measurable_prodMk_left
  have heq : eLpNorm (fun z : Unit × β ↦ ((w z : ℝ≥0) : ℝ) • v z.2)
        (ENNReal.ofReal p) ((Measure.dirac ()).prod ν) =
      eLpNorm (fun b ↦ ((w₀ b : ℝ≥0) : ℝ) • v b) (ENNReal.ofReal p) ν :=
    (show (fun z : Unit × β ↦ ((w z : ℝ≥0) : ℝ) • v z.2) =
        (fun b ↦ ((w₀ b : ℝ≥0) : ℝ) • v b) ∘ Prod.snd by ext ⟨⟨⟩, b⟩; rfl) ▸
      eLpNorm_comp_measurePreserving
        ((measurable_coe_nnreal_real.comp hw₀).aestronglyMeasurable.smul hv) hmp
  rw [heq]
  exact le_iSup_of_le w₀ (le_iSup_of_le hw₀ (le_iSup_of_le
    ⟨hcond.1.imp fun _ hM b ↦ hM ((), b),
      let ⟨_, B, _, hB, _, hνB, hsub⟩ := hcond.2.1; ⟨B, hB, hνB, fun b hb ↦ (hsub hb).2⟩,
      hcond.2.2 ()⟩ le_rfl))

end MultiplierDuality

end PaperLib.MeasureTheory
