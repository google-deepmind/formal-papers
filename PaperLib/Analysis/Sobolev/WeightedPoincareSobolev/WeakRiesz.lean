module

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average

/-!
# Claros--Alberico--Cianchi--Sbordone Weighted Weak Riesz Potential Inequality

This module establishes the weighted weak-type $(p, q_r)$ estimate for `TauCeti.rieszPotential` on
open cubes `openCube c R` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), for `0 < α < n`,
`1 ≤ p < n / α`, `1 ≤ r ≤ p`, `1 / p - 1 / q_r = α / (n * r)`, and `w ∈ A_r(ℝ^n)` with
induced weighted probability measure `μ_w = (ν Q)⁻¹ • ν.restrict Q`, `ν = volume.withDensity
(w ∘ WithLp.ofLp)`.

The proof uses Hedberg's ball-splitting into near dyadic shells (controlled by `A_p` maximal
averages and the non-doubling Besicovitch weak-`(1, 1)` inequality) and far dyadic shells
(controlled by the `A_r` Hölder comparison `setLIntegral_subset_enorm_le_of_muckenhouptAr`).

## Main declarations

* `MeasureTheory.eLorentzNorm_rieszPotential_openCube_le`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

section WeightedWeakRiesz

private lemma one_sub_two_rpow_neg_inv_le {n : ℕ} {x : ℝ} (hx0 : 0 < x) (hxn : x ≤ n) :
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-x)))⁻¹ ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1) / x) := by
  have hlog_pos : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have htwo_ge : 1 + x * Real.log 2 ≤ (2 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos two_pos]; linarith [Real.add_one_le_exp (Real.log 2 * x)]
  have htwo_neg : (2 : ℝ) ^ (-x) ≤ (1 + x * Real.log 2)⁻¹ := by
    rw [Real.rpow_neg zero_le_two]; exact inv_anti₀ (by positivity) htwo_ge
  have hsub_ge : x / (2 * ((n : ℝ) + 1)) ≤ 1 - (2 : ℝ) ^ (-x) := by
    have h1 : x * Real.log 2 / (1 + x * Real.log 2) ≤ 1 - (2 : ℝ) ^ (-x) := by
      have hpos1 : 0 < 1 + x * Real.log 2 := by positivity
      calc x * Real.log 2 / (1 + x * Real.log 2) = 1 - (1 + x * Real.log 2)⁻¹ := by
            field_simp; ring
        _ ≤ 1 - (2 : ℝ) ^ (-x) := sub_le_sub_left htwo_neg 1
    have hden : 1 + x * Real.log 2 ≤ (n : ℝ) + 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_lt1.le hx0.le]
    calc x / (2 * ((n : ℝ) + 1)) = (x * (1 / 2)) / ((n : ℝ) + 1) := by field_simp
      _ ≤ (x * Real.log 2) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_pos.le hx0.le) (by positivity)
      _ ≤ (x * Real.log 2) / (1 + x * Real.log 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ 1 - (2 : ℝ) ^ (-x) := h1
  have h2x_lt : (2 : ℝ) ^ (-x) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hx0)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.rpow_nonneg zero_le_two _),
    ← ENNReal.ofReal_inv_of_pos (sub_pos.2 h2x_lt)]
  exact ENNReal.ofReal_le_ofReal ((inv_anti₀ (by positivity) hsub_ge).trans_eq (inv_div _ _))

private lemma setLIntegral_ball_enorm_le_near {n : ℕ} {p r : ℝ} (hp : 1 ≤ p) (hr1 : 1 ≤ r)
    (hrp : r ≤ p) {w : (Fin n → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    let w_eucl := w ∘ WithLp.ofLp
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
    ∫⁻ y in ball x s, g y ^ (1 / p) ∂volume ≤
      ENNReal.ofReal (2 ^ n /
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)) *
        muckenhouptArConst volume r w ^ (1 / p) * volume (ball x s) *
        (⨍⁻ y in ball x s, g y ∂ν) ^ (1 / p) := by
  intro w_eucl ν
  have hwe : IsMuckenhouptArWeight (volume : Measure (EuclideanSpace ℝ (Fin n))) r w_eucl :=
    hw.comp_ofLp
  let ω : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  let κ : ℝ := 2 ^ n / ω
  have hκ_ge1 : 1 ≤ κ := (one_le_div hω_pos).2 (real_volume_ball_unit_le_two_pow n)
  have hconst_le : muckenhouptArConst volume r w_eucl ^ (1 / p) ≤
      ENNReal.ofReal κ * muckenhouptArConst volume r w ^ (1 / p) := by
    have h1 := ENNReal.rpow_le_rpow (muckenhouptArConst_comp_ofLp_le hr1 w)
      (by positivity : 0 ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at h1
    refine h1.trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_self_of_one_le hκ_ge1 ((div_le_one (zero_lt_one.trans_le hp)).2 hrp))
  have hB0 : 0 < volume (ball x s) := measure_ball_pos volume x hs
  have hBtop : volume (ball x s) < ∞ := measure_ball_lt_top
  have hνB0 : 0 < ν (ball x s) :=
    withDensity_ball_pos hwe.aemeasurable (hwe.ae_pos_lt_top.mono fun _ h ↦ h.1) hB0
  have hνBtop : ν (ball x s) < ∞ := by
    have : IsLocallyFiniteMeasure ν := hwe.isLocallyFiniteMeasure_withDensity
    exact measure_ball_lt_top
  let K_e := muckenhouptArConst volume r w_eucl
  have hK_top : K_e ≠ ∞ := hwe.muckenhouptArConst_lt_top.ne
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcore := setLIntegral_subset_enorm_le_of_muckenhouptAr (r := p) (p := p) hp hp le_rfl
    hwe.aemeasurable hwe.ae_pos_lt_top Subset.rfl Subset.rfl measurableSet_ball hB0 hBtop hνB0
    hνBtop K_e hK_top (fun hp1 ↦ by
      subst hp1
      obtain rfl : r = 1 := le_antisymm hrp hr1
      have hwe1 := (isMuckenhouptArWeight_one volume _).1 hwe
      filter_upwards [ae_restrict_of_ae (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
        hwe1.2.1), ae_restrict_mem measurableSet_ball] with y hy hyB
      rw [withDensity_apply _ measurableSet_ball, ← setLAverage_eq]
      have hle := TauCeti.setLAverage_le_uncenteredMaximalFunction volume w_eucl hyB
      simp only [eNorm_eq_self] at hle
      exact hle.trans (by simpa only [K_e, muckenhouptArConst_one] using hy))
    (fun hp1 ↦ by
      rw [withDensity_apply _ measurableSet_ball, ← setLAverage_eq,
        show (p - 1) / p = (p - 1) * (1 / p) by ring, ENNReal.rpow_mul,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      refine ENNReal.rpow_le_rpow
        ((mul_rpow_setLAverage_le_muckenhouptConst volume p w_eucl x hs).trans ?_)
        (by positivity)
      rcases hr1.eq_or_lt with rfl | hr_gt
      · dsimp only [K_e]; rw [muckenhouptArConst_one]
        refine le_sInf fun K hK ↦ ?_
        rcases eq_or_ne K ∞ with rfl | hKt; · exact le_top
        have hK' : IsMuckenhouptOneWith K.toNNReal volume w_eucl := by
          rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hKt]; exact hK
        simpa only [ENNReal.coe_toNNReal hKt] using
          muckenhouptConst_le_of_isMuckenhouptOneWith hK' hwe.ae_pos_lt_top hp1
      · dsimp only [K_e]; rw [muckenhouptArConst_of_one_lt hr_gt]
        exact muckenhouptConst_anti_exponent volume hr_gt hrp w_eucl) g
  rw [div_self hp0.ne', sub_self, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one] at hcore
  exact hcore.trans (by gcongr)

private lemma setLIntegral_inter_ball_enorm_le_far {n : ℕ} {p r : ℝ} (hp : 1 ≤ p) (hr1 : 1 ≤ r)
    (hrp : r ≤ p) (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {w : (Fin n → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w) {G : Type*} [ENorm G]
    (f : EuclideanSpace ℝ (Fin n) → G) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U) :
    let Q := openCube c R
    let w_eucl := w ∘ WithLp.ofLp
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
    ∫⁻ y in (Q : Set (EuclideanSpace ℝ (Fin n))) ∩ U, ‖f y‖ₑ ∂volume ≤
      muckenhouptArConst volume r w ^ (1 / p) *
        volume (Q : Set (EuclideanSpace ℝ (Fin n))) ^ (r / p) *
        volume U ^ (1 - r / p) *
        (⨍⁻ y in (Q : Set (EuclideanSpace ℝ (Fin n))), ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) := by
  intro Q w_eucl ν
  let Qs : Set (EuclideanSpace ℝ (Fin n)) := Q
  have hwe : IsMuckenhouptArWeight (volume : Measure (EuclideanSpace ℝ (Fin n))) r w_eucl :=
    hw.comp_ofLp
  have hQ0 : 0 < volume Qs := by
    rw [volume_openCube c hR]; exact ENNReal.ofReal_pos.2 (by positivity)
  have hQtop : volume Qs < ∞ := by rw [volume_openCube c hR]; exact ENNReal.ofReal_lt_top
  have hνQ0 : 0 < ν Qs := lt_of_lt_of_le
    (withDensity_ball_pos hwe.aemeasurable (hwe.ae_pos_lt_top.mono fun _ h ↦ h.1)
      (measure_ball_pos volume _ hR)) (measure_mono (ball_subset_openCube c R))
  have hνQtop : ν Qs < ∞ := by
    have : IsLocallyFiniteMeasure ν := hwe.isLocallyFiniteMeasure_withDensity
    exact (isBounded_openCube c R).measure_lt_top
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hνQ_eq : ν Qs = ∫⁻ z in ball c R, w z ∂volume := by
    rw [withDensity_apply _ Q.isOpen.measurableSet]; exact setLIntegral_comp_ofLp_openCube w c R
  have hvolQ_eq : volume Qs = volume (ball c R) := by
    rw [volume_openCube c hR, Real.volume_pi_ball c hR, Fintype.card_fin]
  have hcore := setLIntegral_subset_enorm_le_of_muckenhouptAr hp hr1 hrp hwe.aemeasurable
    hwe.ae_pos_lt_top inter_subset_left inter_subset_right (Q.isOpen.measurableSet.inter hU) hQ0
    hQtop hνQ0 hνQtop (muckenhouptArConst volume r w) hw.muckenhouptArConst_lt_top.ne
    (fun hr_eq ↦ by
      subst hr_eq; rw [muckenhouptArConst_one]
      have hw1 := (isMuckenhouptArWeight_one volume _).1 hw
      have havg_pi : ∀ᵐ z ∂volume.restrict (ball c R),
          ⨍⁻ y in ball c R, w y ∂volume ≤ muckenhouptOneConst volume w * w z := by
        filter_upwards [ae_restrict_of_ae (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
          hw1.2.1), ae_restrict_mem measurableSet_ball] with z hz hzB
        have hle := TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hzB
        simp only [eNorm_eq_self] at hle
        exact hle.trans hz
      rw [ae_restrict_iff' Q.isOpen.measurableSet]
      filter_upwards [(PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_ball).1 havg_pi)] with y hy hyQ
      rw [hνQ_eq, hvolQ_eq, ← setLAverage_eq]; exact hy hyQ)
    (fun hr_gt ↦ by
      rw [muckenhouptArConst_of_one_lt hr_gt, setLAverage_eq, hνQ_eq]
      dsimp only [w_eucl, Qs, Q]; simp only [Function.comp_apply]
      rw [setLIntegral_comp_ofLp_openCube (fun z ↦ w z ^ (-(1 / (r - 1)))) c R, hvolQ_eq,
        ← setLAverage_eq, ← setLAverage_eq, show (r - 1) / p = (r - 1) * (1 / p) by ring,
        ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      exact ENNReal.rpow_le_rpow (mul_rpow_setLAverage_le_muckenhouptConst volume r w c hR)
        (by positivity))
    (fun y ↦ ‖f y‖ₑ ^ p)
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using hcore

private lemma rieszPotential_indicator_le_tsum_shells {n : ℕ} [NeZero n] {α : ℝ} (hαn : α ≤ n)
    {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] (Q : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → G) (x : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x ≤
      ∑' k : ℤ, ENNReal.ofReal ((ρ * 2 ^ k) ^ (α - n)) *
        ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ k)) \ ball x (ρ * 2 ^ k)), ‖f y‖ₑ ∂volume := by
  have hnull : ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] univ := by
    simp [ae_eq_univ, measure_singleton]
  calc TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x
      = ∫⁻ y in {x}ᶜ, ‖x - y‖ₑ ^ (α - (n : ℝ)) *
          ‖(Q : Set _).indicator f y‖ₑ ∂volume := by
        rw [TauCeti.rieszPotential_def, setLIntegral_congr hnull, setLIntegral_univ,
          finrank_euclideanSpace_fin]
    _ ≤ ∫⁻ y in ⋃ k : ℤ, ball x (2 * (ρ * 2 ^ k)) \ ball x (ρ * 2 ^ k),
          ‖x - y‖ₑ ^ (α - (n : ℝ)) * ‖(Q : Set _).indicator f y‖ₑ ∂volume := by
        refine lintegral_mono_set fun y (hy : y ≠ x) ↦ ?_
        have hdyx : 0 < dist y x := dist_pos.2 hy
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        let k : ℤ := ⌊Real.log (dist y x / ρ) / Real.log 2⌋
        have hk_r : (k : ℝ) * Real.log 2 ≤ Real.log (dist y x / ρ) :=
          (le_div_iff₀ hlog2).1 (Int.floor_le _)
        have hlt_r : Real.log (dist y x / ρ) < ((k + 1 : ℤ) : ℝ) * Real.log 2 := by
          push_cast; exact (div_lt_iff₀ hlog2).1 (Int.lt_floor_add_one _)
        have h2k_le : ρ * (2 : ℝ) ^ k ≤ dist y x := by
          rw [mul_comm ρ, ← le_div_iff₀ hρ]
          calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
                rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, mul_comm]
            _ ≤ Real.exp (Real.log (dist y x / ρ)) := Real.exp_le_exp.2 hk_r
            _ = dist y x / ρ := Real.exp_log (div_pos hdyx hρ)
        have hlt_2k1 : dist y x < 2 * (ρ * (2 : ℝ) ^ k) := by
          rw [mul_left_comm 2 ρ, ← zpow_one_add₀ two_ne_zero, add_comm 1 k, mul_comm ρ,
            ← div_lt_iff₀ hρ]
          calc dist y x / ρ = Real.exp (Real.log (dist y x / ρ)) :=
                (Real.exp_log (div_pos hdyx hρ)).symm
            _ < Real.exp (((k + 1 : ℤ) : ℝ) * Real.log 2) := Real.exp_lt_exp.2 hlt_r
            _ = (2 : ℝ) ^ (k + 1) := by
                rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, mul_comm]
        exact mem_iUnion.2 ⟨k, mem_ball.2 hlt_2k1, fun h ↦ h2k_le.not_gt (mem_ball.1 h)⟩
    _ ≤ ∑' k : ℤ, ∫⁻ y in ball x (2 * (ρ * 2 ^ k)) \ ball x (ρ * 2 ^ k),
          ‖x - y‖ₑ ^ (α - (n : ℝ)) * ‖(Q : Set _).indicator f y‖ₑ ∂volume :=
        lintegral_iUnion_le _ _
    _ ≤ _ := tsum_le_tsum fun k ↦ by
        have hrk : 0 < ρ * 2 ^ k := by positivity
        let S := ball x (2 * (ρ * 2 ^ k)) \ ball x (ρ * 2 ^ k)
        calc ∫⁻ y in S, ‖x - y‖ₑ ^ (α - (n : ℝ)) * ‖(Q : Set _).indicator f y‖ₑ ∂volume
            ≤ ∫⁻ y in S, ENNReal.ofReal ((ρ * 2 ^ k) ^ (α - n)) *
                ‖(Q : Set _).indicator f y‖ₑ ∂volume := by
              refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
              have hy' : ρ * 2 ^ k ≤ ‖x - y‖ := by
                simpa [S, mem_ball', dist_eq_norm, norm_sub_rev] using hy.2
              gcongr
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hrk.trans_le hy')]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos hrk hy' (sub_nonpos.2 hαn))
          _ = ENNReal.ofReal ((ρ * 2 ^ k) ^ (α - n)) *
                ∫⁻ y in S, ‖(Q : Set _).indicator f y‖ₑ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal ((ρ * 2 ^ k) ^ (α - n)) *
                ∫⁻ y in (Q : Set _) ∩ S, ‖f y‖ₑ ∂volume := by
              congr 1
              rw [← lintegral_indicator (Q.isOpen.measurableSet.inter
                (measurableSet_ball.diff measurableSet_ball)),
                ← lintegral_indicator (measurableSet_ball.diff measurableSet_ball)]
              refine lintegral_congr fun y ↦ ?_
              by_cases hyS : y ∈ S
              · by_cases hyQ : y ∈ (Q : Set _)
                · have hyQS : y ∈ (Q : Set _) ∩ S := ⟨hyQ, hyS⟩
                  rw [indicator_of_mem hyQS, indicator_of_mem hyS, indicator_of_mem hyQ]
                · have hyQS : y ∉ (Q : Set _) ∩ S := fun h ↦ hyQ h.1
                  rw [indicator_of_notMem hyQS, indicator_of_mem hyS, indicator_of_notMem hyQ,
                    eNorm_zero]
              · have hyQS : y ∉ (Q : Set _) ∩ S := fun h ↦ hyS h.2
                rw [indicator_of_notMem hyQS, indicator_of_notMem hyS]

private lemma muckenhouptArConst_ne_zero {n : ℕ} {r : ℝ} (hr1 : 1 ≤ r)
    {w : (Fin n → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w) :
    muckenhouptArConst (volume : Measure (Fin n → ℝ)) r w ≠ 0 := by
  rcases hr1.eq_or_lt with rfl | hr_gt
  · rw [muckenhouptArConst_one]
    have hw1 := (isMuckenhouptArWeight_one volume _).1 hw
    intro hK0; have hae := ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw1.2.1
    rw [hK0] at hae; simp only [zero_mul] at hae
    have hne : (ball (0 : Fin n → ℝ) 1 ∩
        {z | TauCeti.uncenteredMaximalFunction volume w z ≤ 0 ∧ 0 < w z}).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hsub : ball (0 : Fin n → ℝ) 1 ⊆
          {z | ¬ (TauCeti.uncenteredMaximalFunction volume w z ≤ 0 ∧ 0 < w z)} :=
        fun z hz hb ↦ (eq_empty_iff_forall_notMem.1 hemp z) ⟨hz, hb⟩
      exact (measure_ball_pos (volume : Measure (Fin n → ℝ)) 0 one_pos).ne'
        (measure_mono_null hsub (ae_iff.1 (hae.and (hw1.2.1.mono fun _ h ↦ h.1))))
    obtain ⟨z, hzB, hz0, _⟩ := hne
    have havg0 : ⨍⁻ y in ball (0 : Fin n → ℝ) 1, w y ∂volume = 0 := le_antisymm
      ((TauCeti.setLAverage_le_uncenteredMaximalFunction volume w hzB).trans hz0) zero_le
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at havg0
    rcases havg0 with hint0 | htop
    · have hpos := withDensity_ball_pos hw1.1 (hw1.2.1.mono fun _ h ↦ h.1)
        (measure_ball_pos (volume : Measure (Fin n → ℝ)) 0 one_pos)
      rw [withDensity_apply _ measurableSet_ball] at hpos; exact hpos.ne' hint0
    · exact measure_ball_lt_top.ne htop
  · rw [muckenhouptArConst_of_one_lt hr_gt]
    exact (lt_of_lt_of_le zero_lt_one (one_le_muckenhouptConst hr_gt hw.aemeasurable
      one_pos (measure_ball_pos (volume : Measure (Fin n → ℝ)) 0 one_pos)
      measure_ball_lt_top (ae_restrict_of_ae hw.ae_pos_lt_top))).ne'

private lemma hedberg_openCube_pointwise {n : ℕ} [NeZero n] {α p r q_r : ℝ} (hα0 : 0 < α)
    (hαn : α < n) (hp1 : 1 ≤ p) (hp_lt : p < n / α) (hr1 : 1 ≤ r) (hrp : r ≤ p)
    (hqr : 1 / p - 1 / q_r = α / (n * r)) (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    {w : (Fin n → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w)
    {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    (f : EuclideanSpace ℝ (Fin n) → F) :
    let Q := openCube c R
    let w_eucl := w ∘ WithLp.ofLp
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
    let A := (⨍⁻ y in (Q : Set _), ‖f y‖ₑ ^ p ∂ν) ^ (1 / p)
    A ≠ 0 → A ≠ ∞ → ∀ (x : EuclideanSpace ℝ (Fin n)), x ∈ (Q : Set _) →
      TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x ≤
        ENNReal.ofReal ((2 ^ (2 * n + 2) * ((n : ℝ) + 1) * (Real.sqrt n) ^ n / α) *
          (n * p / (n - α * p)) * (2 * R) ^ α) * muckenhouptArConst volume r w ^ (1 / p) *
          A ^ (α * p / (n * r)) *
          TauCeti.maximalFunction ν (fun y ↦ ‖(Q : Set _).indicator f y‖ₑ ^ p) x ^ (1 / q_r) := by
  intro Q w_eucl ν A hA0 hAtop x hxQ
  have hwe : IsMuckenhouptArWeight (volume : Measure (EuclideanSpace ℝ (Fin n))) r w_eucl :=
    hw.comp_ofLp
  have : IsLocallyFiniteMeasure ν := hwe.isLocallyFiniteMeasure_withDensity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsqrt_ge : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos n)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hαp_lt : α * p < n := by rw [mul_comm]; exact (lt_div_iff₀ hα0).1 hp_lt
  have hden_pos : 0 < n - α * p := sub_pos.2 hαp_lt
  have hnr_pos : 0 < n * r := mul_pos hn_pos (zero_lt_one.trans_le hr1)
  let θ : ℝ := α * p / (n * r)
  have hθ0 : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 :=
    (div_lt_one hnr_pos).2 (hαp_lt.trans_le (le_mul_of_one_le_right hn_pos.le hr1))
  have hqr_inv : 1 / q_r = (1 - θ) / p := by
    have : 1 / q_r = 1 / p - α / (n * r) := by linarith
    dsimp only [θ]; rw [this]; field_simp [hp0.ne', hnr_pos.ne']
  let K : ℝ≥0∞ := muckenhouptArConst volume r w
  have hK_pos : K ≠ 0 := muckenhouptArConst_ne_zero hr1 hw
  let h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ‖(Q : Set _).indicator f y‖ₑ ^ p
  have hrpow_h : ∀ y, (h y) ^ (1 / p) = ‖(Q : Set _).indicator f y‖ₑ := fun y ↦ by
    dsimp only [h]; rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  let ω : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hω_le : ω ≤ 2 ^ n := real_volume_ball_unit_le_two_pow n
  let R₀ : ℝ := 2 * Real.sqrt n * R
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_ge : 2 * R ≤ R₀ := by nlinarith
  have hR₀_rpow : R₀ ^ α ≤ (Real.sqrt n) ^ n * (2 * R) ^ α := by
    dsimp only [R₀]; rw [show 2 * Real.sqrt n * R = Real.sqrt n * (2 * R) by ring,
      Real.mul_rpow (Real.sqrt_nonneg n) (by positivity)]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hsqrt_ge hαn.le).trans_eq (Real.rpow_natCast _ n)
  let C_fac : ℝ := (2 ^ (2 * n + 2) * ((n : ℝ) + 1) * (Real.sqrt n) ^ n / α) *
    (n * p / (n - α * p)) * (2 * R) ^ α
  have hC_fac_pos : 0 < C_fac := by positivity
  set M := TauCeti.maximalFunction ν h x; set B : ℝ≥0∞ := M ^ (1 / p)
  rw [show M ^ (1 / q_r) = B ^ (1 - θ) by
    dsimp only [B]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ← hqr_inv]]
  rcases eq_or_ne B ∞ with hBtop | hBtop
  · rw [hBtop, ENNReal.top_rpow_of_pos (sub_pos.2 hθ_lt1), ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hC_fac_pos).ne'
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK_pos) hw.muckenhouptArConst_lt_top.ne).ne')
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hAtop).ne'
  rcases eq_or_ne B 0 with hB0 | hB0
  · exfalso
    have hp_inv_pos : 0 < 1 / p := by positivity
    have hM0 : M = 0 :=
      (ENNReal.rpow_eq_zero_iff.1 hB0).elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.2 hp_inv_pos.not_gt)
    have havg0 : ⨍⁻ y in ball x R₀, h y ∂ν = 0 := le_antisymm
      ((TauCeti.setLAverage_le_maximalFunction ν h x hR₀_pos).trans_eq
        (by simpa only [eNorm_eq_self] using hM0)) zero_le
    have hνR₀_lt : ν (ball x R₀) < ∞ := measure_ball_lt_top
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at havg0
    rcases havg0 with hint0 | htop
    · have hQ_sub : (Q : Set _) ⊆ ball x R₀ := fun y hyQ ↦
        mem_ball.2 (dist_lt_of_mem_openCube hyQ hxQ)
      have hQ0' : ∫⁻ y in (Q : Set _), ‖f y‖ₑ ^ p ∂ν = 0 := le_antisymm
        ((setLIntegral_congr_fun Q.isOpen.measurableSet fun y hy ↦ by simp [h, hy]).trans_le
          ((lintegral_mono_set hQ_sub).trans_eq hint0)) zero_le
      exact hA0 (by dsimp only [A]; rw [setLAverage_eq, hQ0', ENNReal.zero_div,
        ENNReal.zero_rpow_of_pos (by positivity)])
    · exact hνR₀_lt.ne htop
  have hA_real : 0 < A.toReal := ENNReal.toReal_pos hA0 hAtop
  have hB_real : 0 < B.toReal := ENNReal.toReal_pos hB0 hBtop
  let ρ : ℝ := if B.toReal ≤ A.toReal then R₀ else R₀ * (A.toReal / B.toReal) ^ (p / (n * r))
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; split_ifs <;> positivity
  have hnear_sum : ∑' m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n)) *
      ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (-(m + 1 : ℤ)))) \
          ball x (ρ * 2 ^ (-(m + 1 : ℤ)))), ‖f y‖ₑ ∂volume ≤
      ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * ρ ^ α) * K ^ (1 / p) * B := by
    have hterm : ∀ m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n)) *
        ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (-(m + 1 : ℤ)))) \
            ball x (ρ * 2 ^ (-(m + 1 : ℤ)))), ‖f y‖ₑ ∂volume ≤
        ENNReal.ofReal (2 ^ (2 * n) * ρ ^ α) * K ^ (1 / p) * B *
          ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ m := fun m ↦ by
      let s : ℝ := 2 * (ρ * 2 ^ (-(m + 1 : ℤ)))
      have hs_pos : 0 < s := by positivity
      have hs_eq : s = ρ * (2 : ℝ) ^ (-(m : ℤ)) := by
        dsimp only [s]; rw [Int.neg_add, zpow_add₀ two_ne_zero]; norm_num; ring
      have hint_le : ∫⁻ y in (Q : Set _) ∩ (ball x s \ ball x (ρ * 2 ^ (-(m + 1 : ℤ)))),
          ‖f y‖ₑ ∂volume ≤ ∫⁻ y in ball x s, h y ^ (1 / p) ∂volume :=
        (setLIntegral_congr_fun (Q.isOpen.measurableSet.inter (measurableSet_ball.diff
          measurableSet_ball)) fun y hy ↦ by rw [hrpow_h, indicator_of_mem hy.1]).trans_le
          (lintegral_mono_set (inter_subset_right.trans sdiff_subset))
      have hM_ge : (⨍⁻ y in ball x s, h y ∂ν) ^ (1 / p) ≤ B := ENNReal.rpow_le_rpow
        (by simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_maximalFunction ν h x hs_pos)
        (by positivity)
      have hvol_ball : volume (ball x s) = ENNReal.ofReal (ω * s ^ n) := by
        rw [Measure.addHaar_ball_of_pos volume x hs_pos, finrank_euclideanSpace_fin,
          show volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω from
            (ENNReal.ofReal_toReal (measure_ball_lt_top
              (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne).symm,
          ← ENNReal.ofReal_mul (by positivity), mul_comm]
      have hker : (ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n) * ((2 ^ n / ω) * (ω * s ^ n)) ≤
          2 ^ (2 * n) * ρ ^ α * ((2 : ℝ) ^ (-α)) ^ m := by
        have hs_pos' : ρ * 2 ^ (-(m + 1 : ℤ)) = s / 2 := by linarith
        have h2pow : (2 : ℝ) ^ (α - n) = (2 : ℝ) ^ α / 2 ^ n := by
          rw [Real.rpow_sub two_pos, Real.rpow_natCast]
        have hsm : s ^ (α - n) * s ^ n = ρ ^ α * ((2 : ℝ) ^ (-α)) ^ m := by
          rw [← Real.rpow_natCast s n, ← Real.rpow_add hs_pos,
            show α - (n : ℝ) + n = α by ring, hs_eq, Real.mul_rpow hρ_pos.le (by positivity)]
          congr 1
          rw [← Real.rpow_intCast_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) m,
            ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
        have h2α : (2 : ℝ) ^ (-α) ≤ 1 :=
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα0)).le
        calc (ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n) * ((2 ^ n / ω) * (ω * s ^ n))
            = (s ^ (α - n) / ((2 : ℝ) ^ α / 2 ^ n)) * (2 ^ n * s ^ n) := by
              rw [hs_pos', Real.div_rpow hs_pos.le zero_le_two, h2pow,
                show (2 ^ n / ω) * (ω * s ^ n) = 2 ^ n * s ^ n by field_simp [hω_pos.ne']]
          _ = (2 ^ (2 * n) * (2 : ℝ) ^ (-α)) * (s ^ (α - n) * s ^ n) := by
              rw [Real.rpow_neg zero_le_two, two_mul, pow_add]; field_simp
          _ ≤ (2 ^ (2 * n) * 1) * (ρ ^ α * ((2 : ℝ) ^ (-α)) ^ m) := by
              rw [hsm]; gcongr
          _ = _ := by ring
      calc ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n)) *
            ∫⁻ y in (Q : Set _) ∩ (ball x s \ ball x (ρ * 2 ^ (-(m + 1 : ℤ)))), ‖f y‖ₑ ∂volume
          ≤ ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n)) *
              (ENNReal.ofReal (2 ^ n / ω) * K ^ (1 / p) * ENNReal.ofReal (ω * s ^ n) * B) :=
            mul_le_mul_right ((hint_le.trans (setLIntegral_ball_enorm_le_near hp1 hr1 hrp hw h x
              hs_pos)).trans (by rw [hvol_ball]; gcongr)) _
        _ = (ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n)) *
              (ENNReal.ofReal (2 ^ n / ω) * ENNReal.ofReal (ω * s ^ n))) * K ^ (1 / p) * B := by
            ring
        _ = ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n) *
              ((2 ^ n / ω) * (ω * s ^ n))) * K ^ (1 / p) * B := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2 ^ (2 * n) * ρ ^ α * ((2 : ℝ) ^ (-α)) ^ m) * K ^ (1 / p) * B := by
            gcongr
        _ = ENNReal.ofReal (2 ^ (2 * n) * ρ ^ α) * K ^ (1 / p) * B *
              ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ m := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]; ring
    calc _ ≤ ∑' m : ℕ, ENNReal.ofReal (2 ^ (2 * n) * ρ ^ α) * K ^ (1 / p) * B *
            ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ m := tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 ^ (2 * n) * ρ ^ α) * K ^ (1 / p) * B *
            (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ ≤ ENNReal.ofReal (2 ^ (2 * n) * ρ ^ α) * K ^ (1 / p) * B *
            ENNReal.ofReal (2 * ((n : ℝ) + 1) / α) := by
          gcongr; exact one_sub_two_rpow_neg_inv_le hα0 hαn.le
      _ = _ := by
          rw [mul_right_comm _ B, mul_right_comm _ (K ^ (1 / p)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 3; rw [pow_succ]; ring
  have hnear_bal : ENNReal.ofReal (ρ ^ α) * B ≤
      ENNReal.ofReal ((Real.sqrt n) ^ n * (2 * R) ^ α) * (A ^ θ * B ^ (1 - θ)) := by
    by_cases hBA : B.toReal ≤ A.toReal
    · have hρ_eq : ρ = R₀ := by dsimp only [ρ]; exact ite_eq_left hBA
      calc ENNReal.ofReal (ρ ^ α) * B
          = ENNReal.ofReal (R₀ ^ α * B.toReal) := by
            nth_rw 1 [← ENNReal.ofReal_toReal hBtop]
            rw [hρ_eq, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((Real.sqrt n) ^ n * (2 * R) ^ α *
              (A.toReal ^ θ * B.toReal ^ (1 - θ))) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul hR₀_rpow ?_ (by positivity) (by positivity))
            calc B.toReal = B.toReal ^ θ * B.toReal ^ (1 - θ) := by
                  rw [← Real.rpow_add hB_real, add_sub_cancel, Real.rpow_one]
              _ ≤ A.toReal ^ θ * B.toReal ^ (1 - θ) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hB_real.le hBA hθ0.le) (by positivity)
        _ = ENNReal.ofReal ((Real.sqrt n) ^ n * (2 * R) ^ α) * (A ^ θ * B ^ (1 - θ)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg hA_real.le hθ0.le,
              ← ENNReal.ofReal_rpow_of_nonneg hB_real.le (sub_nonneg.2 hθ_lt1.le),
              ENNReal.ofReal_toReal hAtop, ENNReal.ofReal_toReal hBtop, mul_assoc]
    · have hρ_eq : ρ = R₀ * (A.toReal / B.toReal) ^ (p / (n * r)) := by
        dsimp only [ρ]; exact ite_eq_right hBA
      have hbal : (A.toReal / B.toReal) ^ θ * B.toReal = A.toReal ^ θ * B.toReal ^ (1 - θ) := by
        rw [Real.div_rpow hA_real.le hB_real.le, Real.rpow_sub hB_real, Real.rpow_one]; field_simp
      have hreal_eq : ρ ^ α * B.toReal = R₀ ^ α * (A.toReal ^ θ * B.toReal ^ (1 - θ)) := by
        rw [hρ_eq, Real.mul_rpow hR₀_pos.le (by positivity), ← Real.rpow_mul (by positivity),
          show p / (n * r) * α = θ by dsimp only [θ]; ring, mul_assoc, hbal]
      calc ENNReal.ofReal (ρ ^ α) * B
          = ENNReal.ofReal (R₀ ^ α * (A.toReal ^ θ * B.toReal ^ (1 - θ))) := by
            nth_rw 1 [← ENNReal.ofReal_toReal hBtop]
            rw [← ENNReal.ofReal_mul (by positivity), hreal_eq]
        _ ≤ ENNReal.ofReal ((Real.sqrt n) ^ n * (2 * R) ^ α *
              (A.toReal ^ θ * B.toReal ^ (1 - θ))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hR₀_rpow (by positivity))
        _ = ENNReal.ofReal ((Real.sqrt n) ^ n * (2 * R) ^ α) * (A ^ θ * B ^ (1 - θ)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg hA_real.le hθ0.le,
              ← ENNReal.ofReal_rpow_of_nonneg hB_real.le (sub_nonneg.2 hθ_lt1.le),
              ENNReal.ofReal_toReal hAtop, ENNReal.ofReal_toReal hBtop, mul_assoc]
  let C_half := ENNReal.ofReal ((2 ^ (2 * n + 1) * ((n : ℝ) + 1) * (Real.sqrt n) ^ n / α) *
      (n * p / (n - α * p)) * (2 * R) ^ α) * K ^ (1 / p) * A ^ θ * B ^ (1 - θ)
  have hnear_full : ∑' m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n)) *
      ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (-(m + 1 : ℤ)))) \
          ball x (ρ * 2 ^ (-(m + 1 : ℤ)))), ‖f y‖ₑ ∂volume ≤ C_half := by
    have hnp_ge1 : 1 ≤ n * p / (n - α * p) :=
      (one_le_div hden_pos).2 (by nlinarith [le_mul_of_one_le_right hn_pos.le hp1])
    calc _ ≤ ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α) * K ^ (1 / p) *
            (ENNReal.ofReal (ρ ^ α) * B) := by
          refine hnear_sum.trans_eq ?_; rw [ENNReal.ofReal_mul (by positivity), mul_assoc]; ring
      _ ≤ ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α) * K ^ (1 / p) *
            (ENNReal.ofReal ((Real.sqrt n) ^ n * (2 * R) ^ α) * (A ^ θ * B ^ (1 - θ))) := by gcongr
      _ = ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * ((Real.sqrt n) ^ n * (2 * R) ^ α)) *
            (K ^ (1 / p) * (A ^ θ * B ^ (1 - θ))) := by
          rw [mul_assoc, mul_left_comm (K ^ (1 / p)), ← mul_assoc (ENNReal.ofReal _),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 ^ (2 * n + 1) * ((n : ℝ) + 1) * (Real.sqrt n) ^ n / α) *
            (n * p / (n - α * p)) * (2 * R) ^ α) * (K ^ (1 / p) * (A ^ θ * B ^ (1 - θ))) := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc 2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * ((Real.sqrt n) ^ n * (2 * R) ^ α)
              = 2 ^ (2 * n + 1) * ((n : ℝ) + 1) * (Real.sqrt n) ^ n / α * 1 * (2 * R) ^ α := by
                ring
            _ ≤ _ := by gcongr
      _ = C_half := by dsimp only [C_half]; ring
  have hfar_full : ∑' m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
      ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (m : ℤ))) \ ball x (ρ * 2 ^ (m : ℤ))),
        ‖f y‖ₑ ∂volume ≤ C_half := by
    by_cases hBA : B.toReal ≤ A.toReal
    · have hρ_eq : ρ = R₀ := by dsimp only [ρ]; exact ite_eq_left hBA
      have hterm0 : ∀ m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
          ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (m : ℤ))) \ ball x (ρ * 2 ^ (m : ℤ))),
            ‖f y‖ₑ ∂volume = 0 := fun m ↦ by
        have hemp : (Q : Set _) ∩
            (ball x (2 * (ρ * 2 ^ (m : ℤ))) \ ball x (ρ * 2 ^ (m : ℤ))) = ∅ := by
          ext y; simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
          intro hyQ _ hlt2
          have hdist : dist y x < R₀ := dist_lt_of_mem_openCube hyQ hxQ
          have h1 : (1 : ℝ) ≤ 2 ^ (m : ℤ) := by
            norm_cast; exact Nat.one_le_pow m 2 (by norm_num)
          exact False.elim (hlt2 (mem_ball.2 (hdist.trans_le (by
            rw [hρ_eq]; exact le_mul_of_one_le_right hR₀_pos.le h1))))
        rw [hemp, setLIntegral_empty, mul_zero]
      exact (tsum_eq_zero_iff.2 hterm0).le.trans zero_le
    · have hρ_eq : ρ = R₀ * (A.toReal / B.toReal) ^ (p / (n * r)) := by
        dsimp only [ρ]; exact ite_eq_right hBA
      have hexp_neg : α - n * r / p < 0 := by
        have : n / p ≤ n * r / p :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right hn_pos.le hr1) hp0.le
        have : α < n / p := (lt_div_iff₀ hp0).2 hαp_lt; linarith
      have h1rp_nonneg : 0 ≤ 1 - r / p := sub_nonneg.2 ((div_le_one hp0).2 hrp)
      have h1rp_le1 : 1 - r / p ≤ 1 := sub_le_self _ (by positivity)
      have h2n1 : (1 : ℝ) ≤ 2 ^ n := by norm_cast; exact Nat.one_le_pow n 2 (by norm_num)
      have hω_pow : ω ^ (1 - r / p) ≤ 2 ^ n :=
        (Real.rpow_le_rpow hω_pos.le hω_le h1rp_nonneg).trans
          (Real.rpow_le_self_of_one_le h2n1 h1rp_le1)
      have h2n_pow : (2 ^ n : ℝ) ^ (1 - r / p) ≤ 2 ^ n :=
        Real.rpow_le_self_of_one_le h2n1 h1rp_le1
      have hterm : ∀ m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
          ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (m : ℤ))) \ ball x (ρ * 2 ^ (m : ℤ))),
            ‖f y‖ₑ ∂volume ≤
          ENNReal.ofReal (2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) *
            K ^ (1 / p) * A * ENNReal.ofReal ((2 : ℝ) ^ (α - n * r / p)) ^ m := fun m ↦ by
        let s : ℝ := 2 * (ρ * 2 ^ (m : ℤ))
        have hs_pos : 0 < s := by positivity
        have hsub : (Q : Set _) ∩ (ball x s \ ball x (ρ * 2 ^ (m : ℤ))) ⊆
            (Q : Set _) ∩ ball x s := fun _ hy ↦ ⟨hy.1, hy.2.1⟩
        have hint_le := (lintegral_mono_set hsub).trans
          (setLIntegral_inter_ball_enorm_le_far hp1 hr1 hrp c hR hw f measurableSet_ball
            (U := ball x s))
        have hvolQ : volume (Q : Set (EuclideanSpace ℝ (Fin n))) ^ (r / p) =
            ENNReal.ofReal ((2 * R) ^ (n * r / p)) := by
          rw [volume_openCube c hR, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_natCast (2 * R) n, ← Real.rpow_mul (by positivity)]; congr 2; ring
        have hvolB : volume (ball x s) ^ (1 - r / p) ≤
            ENNReal.ofReal (2 ^ (2 * n) * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p))) := by
          rw [Measure.addHaar_ball_of_pos volume x hs_pos, finrank_euclideanSpace_fin,
            show volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω from
              (ENNReal.ofReal_toReal (measure_ball_lt_top
                (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne).symm,
            ← ENNReal.ofReal_mul (by positivity), mul_comm (s ^ n) ω,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow hω_pos.le (by positivity), show (s ^ n) ^ (1 - r / p) =
            (2 ^ n : ℝ) ^ (1 - r / p) * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p)) by
              dsimp only [s]; rw [mul_pow, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (ρ * 2 ^ (m : ℤ)) n, ← Real.rpow_mul (by positivity)],
            two_mul, pow_add]
          calc ω ^ (1 - r / p) * ((2 ^ n : ℝ) ^ (1 - r / p) *
                  (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p)))
              ≤ 2 ^ n * (2 ^ n * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p))) := by gcongr
            _ = _ := by ring
        have hpow_comb : (ρ * 2 ^ (m : ℤ)) ^ (α - n) *
            ((2 * R) ^ (n * r / p) * (2 ^ (2 * n) * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p)))) =
            2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p) *
              ((2 : ℝ) ^ (α - n * r / p)) ^ m := by
          have h1 : (ρ * 2 ^ (m : ℤ)) ^ (α - n) * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p)) =
              ρ ^ (α - n * r / p) * ((2 : ℝ) ^ (α - n * r / p)) ^ m := by
            rw [← Real.rpow_add (by positivity),
              show α - (n : ℝ) + n * (1 - r / p) = α - n * r / p by ring,
              Real.mul_rpow hρ_pos.le (by positivity), ← Real.rpow_intCast_mul zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ (α - n * r / p)) m, ← Real.rpow_mul zero_le_two]
            congr 2; push_cast; ring
          calc _ = (2 ^ (2 * n) * (2 * R) ^ (n * r / p)) *
                ((ρ * 2 ^ (m : ℤ)) ^ (α - n) * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p))) := by ring
            _ = _ := by rw [h1]; ring
        calc ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
              ∫⁻ y in (Q : Set _) ∩ (ball x s \ ball x (ρ * 2 ^ (m : ℤ))), ‖f y‖ₑ ∂volume
            ≤ ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
                (K ^ (1 / p) * volume (Q : Set (EuclideanSpace ℝ (Fin n))) ^ (r / p) *
                  volume (ball x s) ^ (1 - r / p) * A) :=
              mul_le_mul_right hint_le _
          _ ≤ ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
                (K ^ (1 / p) * ENNReal.ofReal ((2 * R) ^ (n * r / p)) *
                  ENNReal.ofReal (2 ^ (2 * n) * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p))) * A) := by
              rw [hvolQ]; gcongr
          _ = (ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
                (ENNReal.ofReal ((2 * R) ^ (n * r / p)) *
                  ENNReal.ofReal (2 ^ (2 * n) * (ρ * 2 ^ (m : ℤ)) ^ (n * (1 - r / p))))) *
                K ^ (1 / p) * A := by ring
          _ = ENNReal.ofReal (2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p) *
                ((2 : ℝ) ^ (α - n * r / p)) ^ m) * K ^ (1 / p) * A := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                hpow_comb]
          _ = ENNReal.ofReal (2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) *
                K ^ (1 / p) * A * ENNReal.ofReal ((2 : ℝ) ^ (α - n * r / p)) ^ m := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]; ring
      have hgeom_le : (1 - ENNReal.ofReal ((2 : ℝ) ^ (α - n * r / p)))⁻¹ ≤
          ENNReal.ofReal (2 * ((n : ℝ) + 1) / α * (n * p / (n - α * p))) := by
        let δ : ℝ := (n - α * p) / p
        have hδ_pos : 0 < δ := div_pos hden_pos hp0
        have hδ_le_n : δ ≤ n := by
          dsimp only [δ]; rw [div_le_iff₀ hp0]
          exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_right hn_pos.le hp1)
        have hratio : (2 : ℝ) ^ (α - n * r / p) ≤ (2 : ℝ) ^ (-δ) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          dsimp only [δ]
          calc α - n * r / p ≤ α - n / p :=
                sub_le_sub_left (div_le_div_of_nonneg_right
                  (le_mul_of_one_le_right hn_pos.le hr1) hp0.le) α
            _ = -((n - α * p) / p) := by field_simp [hp0.ne']; ring
        refine ((ENNReal.inv_le_inv.2
          (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hratio) 1)).trans
          (one_sub_two_rpow_neg_inv_le hδ_pos hδ_le_n)).trans (ENNReal.ofReal_le_ofReal ?_)
        dsimp only [δ]
        calc 2 * ((n : ℝ) + 1) / ((n - α * p) / p)
            = 2 * ((n : ℝ) + 1) / n * (n * p / (n - α * p)) := by
              field_simp [hn_pos.ne', hden_pos.ne']
          _ ≤ 2 * ((n : ℝ) + 1) / α * (n * p / (n - α * p)) := by gcongr
      have hfar_bal : ENNReal.ofReal ((2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) * A ≤
          ENNReal.ofReal ((2 * R) ^ α) * (A ^ θ * B ^ (1 - θ)) := by
        have hR_le : (2 * R) ^ (n * r / p) * R₀ ^ (α - n * r / p) ≤ (2 * R) ^ α :=
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hR₀_ge hexp_neg.le)
            (by positivity)).trans_eq (by rw [← Real.rpow_add (by positivity)]; ring_nf)
        have hbal_real : ((A.toReal / B.toReal) ^ (p / (n * r))) ^ (α - n * r / p) * A.toReal =
            A.toReal ^ θ * B.toReal ^ (1 - θ) := by
          rw [← Real.rpow_mul (by positivity),
            show p / (n * r) * (α - n * r / p) = θ - 1 by
              dsimp only [θ]; field_simp [hp0.ne', hnr_pos.ne'],
            Real.div_rpow hA_real.le hB_real.le, Real.rpow_sub hA_real, Real.rpow_one,
            Real.rpow_sub hB_real, Real.rpow_sub hB_real, Real.rpow_one]
          field_simp [hA_real.ne', hB_real.ne']
        have hreal_eq : (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p) * A.toReal =
            ((2 * R) ^ (n * r / p) * R₀ ^ (α - n * r / p)) *
              (A.toReal ^ θ * B.toReal ^ (1 - θ)) := by
          rw [hρ_eq, Real.mul_rpow hR₀_pos.le (by positivity), mul_assoc ((2 * R) ^ (n * r / p)),
            mul_assoc ((2 * R) ^ (n * r / p)), mul_assoc (R₀ ^ _), hbal_real]
        calc ENNReal.ofReal ((2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) * A
            = ENNReal.ofReal (((2 * R) ^ (n * r / p) * R₀ ^ (α - n * r / p)) *
                (A.toReal ^ θ * B.toReal ^ (1 - θ))) := by
              nth_rw 1 [← ENNReal.ofReal_toReal hAtop]
              rw [← ENNReal.ofReal_mul (by positivity), hreal_eq]
          _ ≤ ENNReal.ofReal ((2 * R) ^ α * (A.toReal ^ θ * B.toReal ^ (1 - θ))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hR_le (by positivity))
          _ = ENNReal.ofReal ((2 * R) ^ α) * (A ^ θ * B ^ (1 - θ)) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_rpow_of_nonneg hA_real.le hθ0.le,
                ← ENNReal.ofReal_rpow_of_nonneg hB_real.le (sub_nonneg.2 hθ_lt1.le),
                ENNReal.ofReal_toReal hAtop, ENNReal.ofReal_toReal hBtop]
      have hsqrt_pow_ge1 : (1 : ℝ) ≤ (Real.sqrt n) ^ n := one_le_pow₀ hsqrt_ge
      calc _ ≤ ∑' m : ℕ, ENNReal.ofReal
              (2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) *
              K ^ (1 / p) * A * ENNReal.ofReal ((2 : ℝ) ^ (α - n * r / p)) ^ m :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) *
              K ^ (1 / p) * A * (1 - ENNReal.ofReal ((2 : ℝ) ^ (α - n * r / p)))⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        _ ≤ ENNReal.ofReal (2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) *
              K ^ (1 / p) * A * ENNReal.ofReal (2 * ((n : ℝ) + 1) / α * (n * p / (n - α * p))) := by
            gcongr
        _ = (ENNReal.ofReal (2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) *
              ENNReal.ofReal (2 * ((n : ℝ) + 1) / α * (n * p / (n - α * p)))) *
              K ^ (1 / p) * A := by
            ring
        _ = ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * (n * p / (n - α * p))) *
              K ^ (1 / p) * (ENNReal.ofReal ((2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) * A) := by
            rw [← ENNReal.ofReal_mul (by positivity),
              show 2 ^ (2 * n) * (2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p) *
                  (2 * ((n : ℝ) + 1) / α * (n * p / (n - α * p))) =
                (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * (n * p / (n - α * p))) *
                  ((2 * R) ^ (n * r / p) * ρ ^ (α - n * r / p)) by rw [pow_succ]; ring,
              ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * (n * p / (n - α * p))) *
              K ^ (1 / p) * (ENNReal.ofReal ((2 * R) ^ α) * (A ^ θ * B ^ (1 - θ))) := by gcongr
        _ = (ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * (n * p / (n - α * p))) *
              ENNReal.ofReal ((2 * R) ^ α)) * (K ^ (1 / p) * (A ^ θ * B ^ (1 - θ))) := by ring
        _ = ENNReal.ofReal (2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * (n * p / (n - α * p)) *
              (2 * R) ^ α) * (K ^ (1 / p) * (A ^ θ * B ^ (1 - θ))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ C_half := by
            refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _).trans_eq
              (by dsimp only [C_half]; ring)
            calc 2 ^ (2 * n + 1) * ((n : ℝ) + 1) / α * (n * p / (n - α * p)) * (2 * R) ^ α
                = 2 ^ (2 * n + 1) * ((n : ℝ) + 1) * 1 / α * (n * p / (n - α * p)) *
                    (2 * R) ^ α := by ring
              _ ≤ _ := by gcongr
  calc TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x
      ≤ ∑' k : ℤ, ENNReal.ofReal ((ρ * 2 ^ k) ^ (α - n)) *
          ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ k)) \ ball x (ρ * 2 ^ k)),
            ‖f y‖ₑ ∂volume := rieszPotential_indicator_le_tsum_shells hαn.le Q f x hρ_pos
    _ = (∑' m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (m : ℤ)) ^ (α - n)) *
            ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (m : ℤ))) \ ball x (ρ * 2 ^ (m : ℤ))),
              ‖f y‖ₑ ∂volume) +
          (∑' m : ℕ, ENNReal.ofReal ((ρ * 2 ^ (-(m + 1 : ℤ))) ^ (α - n)) *
            ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (ρ * 2 ^ (-(m + 1 : ℤ)))) \
              ball x (ρ * 2 ^ (-(m + 1 : ℤ)))), ‖f y‖ₑ ∂volume) := by
        rw [← tsum_nat_add_neg_add_one CompleteLattice.summable, tsum_add]
    _ ≤ C_half + C_half := add_le_add hfar_full hnear_full
    _ = ENNReal.ofReal C_fac * K ^ (1 / p) * A ^ θ * B ^ (1 - θ) := by
        rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← mul_assoc, ← mul_assoc,
          ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 4; dsimp only [C_fac]; rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, pow_succ]; ring

/-- **Claros--Alberico--Cianchi--Sbordone weighted weak Riesz potential inequality on open
cubes.** -/
theorem eLorentzNorm_rieszPotential_openCube_le {n : ℕ} [NeZero n] :
    ∃ c_n : ℝ≥0, 0 < c_n ∧ ∀ {α p r q_r : ℝ}, 0 < α → α < n → 1 ≤ p → p < n / α → 1 ≤ r →
      r ≤ p → 1 / p - 1 / q_r = α / (n * r) → ∀ (c : Fin n → ℝ) {R : ℝ}, 0 < R →
      ∀ {w : (Fin n → ℝ) → ℝ≥0∞}, IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) r w →
      ∀ {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
        (f : EuclideanSpace ℝ (Fin n) → F),
      let Q := openCube c R
      let w_eucl := w ∘ WithLp.ofLp
      let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
      let μ_w := (ν (Q : Set (EuclideanSpace ℝ (Fin n))))⁻¹ •
        ν.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))
      eLorentzNorm (TauCeti.rieszPotential volume α ((Q : Set _).indicator f))
          (ENNReal.ofReal q_r) ∞ μ_w ≤
        ENNReal.ofReal ((c_n / α) * (n * p / (n - α * p)) * (2 * R) ^ α) *
          muckenhouptArConst volume r w ^ (1 / p) *
          (⨍⁻ x in (Q : Set _), ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let c₀ : ℝ := 5 ^ n * (2 ^ (2 * n + 2) * ((n : ℝ) + 1) * (Real.sqrt n) ^ n)
  have hc₀_pos : 0 < c₀ := by positivity
  let c_n : ℝ≥0 := ⟨c₀, hc₀_pos.le⟩
  refine ⟨c_n, hc₀_pos, ?_⟩
  intro α p r q_r hα0 hαn hp1 hp_lt hr1 hrp hqr c R hR w hw F _ _ f
  dsimp only
  set Q := openCube c R
  set w_eucl := w ∘ WithLp.ofLp
  set ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity w_eucl
  set μ_w := (ν (Q : Set (EuclideanSpace ℝ (Fin n))))⁻¹ •
    ν.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))
  have hwe : IsMuckenhouptArWeight (volume : Measure (EuclideanSpace ℝ (Fin n))) r w_eucl :=
    hw.comp_ofLp
  have : IsLocallyFiniteMeasure ν := hwe.isLocallyFiniteMeasure_withDensity
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hαp_lt : α * p < n := by rw [mul_comm]; exact (lt_div_iff₀ hα0).1 hp_lt
  have hden_pos : 0 < n - α * p := sub_pos.2 hαp_lt
  have hnr_pos : 0 < n * r := mul_pos hn_pos (zero_lt_one.trans_le hr1)
  have hθ0 : 0 < α * p / (n * r) := by positivity
  have hθ_lt1 : α * p / (n * r) < 1 :=
    (div_lt_one hnr_pos).2 (hαp_lt.trans_le (le_mul_of_one_le_right hn_pos.le hr1))
  have hqr_inv : 1 / q_r = (1 - α * p / (n * r)) / p := by
    have : 1 / q_r = 1 / p - α / (n * r) := by linarith
    rw [this]; field_simp [hp0.ne', hnr_pos.ne']
  have hqr_pos : 0 < q_r := one_div_pos.1 (by rw [hqr_inv]; exact div_pos (sub_pos.2 hθ_lt1) hp0)
  have hqr_ge1 : 1 ≤ q_r := hp1.trans (by
    rw [← one_div_le_one_div hqr_pos hp0, hqr_inv, div_le_iff₀ hp0, one_div_mul_cancel hp0.ne']
    linarith)
  let A : ℝ≥0∞ := (⨍⁻ x in (Q : Set _), ‖f x‖ₑ ^ p ∂ν) ^ (1 / p)
  let K : ℝ≥0∞ := muckenhouptArConst volume r w
  have hK_pos : K ≠ 0 := muckenhouptArConst_ne_zero hr1 hw
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hzero : ∀ x, TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x = 0 := fun x ↦ by
      refine le_antisymm ((rieszPotential_indicator_le_tsum_shells hαn.le Q f x one_pos).trans ?_)
        zero_le
      have hterm0 : ∀ k : ℤ, ENNReal.ofReal ((1 * 2 ^ k) ^ (α - n)) *
          ∫⁻ y in (Q : Set _) ∩ (ball x (2 * (1 * 2 ^ k)) \ ball x (1 * 2 ^ k)),
            ‖f y‖ₑ ∂volume = 0 := fun k ↦ by
        have hsub : (Q : Set _) ∩ (ball x (2 * (1 * 2 ^ k)) \ ball x (1 * 2 ^ k)) ⊆
            (Q : Set _) ∩ ball x (2 * (1 * 2 ^ k)) := fun _ hy ↦ ⟨hy.1, hy.2.1⟩
        have hle := (lintegral_mono_set hsub).trans
          (setLIntegral_inter_ball_enorm_le_far hp1 hr1 hrp c hR hw f measurableSet_ball
            (U := ball x (2 * (1 * 2 ^ k))))
        dsimp only [A] at hA0
        rw [hA0, mul_zero, nonpos_iff_eq_zero] at hle; rw [hle, mul_zero]
      exact (tsum_eq_zero_iff.2 hterm0).le
    rw [show TauCeti.rieszPotential volume α ((Q : Set _).indicator f) = 0 from funext hzero,
      show (⨍⁻ x in (Q : Set _), ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) = 0 from hA0,
      eLorentzNorm_zero, mul_zero]
  rcases eq_or_ne A ∞ with hAtop | hAtop
  · have hrhs_top : ENNReal.ofReal (((c_n : ℝ) / α) * (n * p / (n - α * p)) * (2 * R) ^ α) *
        K ^ (1 / p) * A = ∞ := by
      rw [hAtop, ENNReal.mul_top]
      have hcn_pos : (0 : ℝ) < c_n := hc₀_pos
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK_pos) hw.muckenhouptArConst_lt_top.ne).ne'
    simpa only [A, K, hrhs_top] using le_top
  let C_fac : ℝ := (2 ^ (2 * n + 2) * ((n : ℝ) + 1) * (Real.sqrt n) ^ n / α) *
    (n * p / (n - α * p)) * (2 * R) ^ α
  have hC_fac_pos : 0 < C_fac := by positivity
  let h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ‖(Q : Set _).indicator f y‖ₑ ^ p
  have hqr_ne0 : ENNReal.ofReal q_r ≠ 0 := (ENNReal.ofReal_pos.2 hqr_pos).ne'
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hqr_ne0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hqr_pos.le]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  let D : ℝ≥0∞ := ENNReal.ofReal C_fac * K ^ (1 / p) * A ^ (α * p / (n * r))
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hC_fac_pos).ne'
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK_pos) hw.muckenhouptArConst_lt_top.ne).ne')
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hAtop).ne'
  have hDtop : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hw.muckenhouptArConst_lt_top.ne))
    (ENNReal.rpow_ne_top_of_nonneg hθ0.le hAtop)
  let s_lvl : ℝ≥0∞ := (ENNReal.ofReal t / D) ^ q_r
  have hsub_lvl : {x | ENNReal.ofReal t <
        ‖TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x‖ₑ} ∩ (Q : Set _) ⊆
      {x ∈ (Q : Set _) | s_lvl < TauCeti.maximalFunction ν h x} := by
    intro x ⟨hx_lt, hxQ⟩; refine ⟨hxQ, ?_⟩
    simp only [mem_ofPred_eq, eNorm_eq_self] at hx_lt
    have hlt_D : ENNReal.ofReal t / D < TauCeti.maximalFunction ν h x ^ (1 / q_r) :=
      (ENNReal.div_lt_iff (.inl hD0) (.inl hDtop)).2 (by
        calc ENNReal.ofReal t
            < TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x := hx_lt
          _ ≤ ENNReal.ofReal C_fac * K ^ (1 / p) * A ^ (α * p / (n * r)) *
                TauCeti.maximalFunction ν h x ^ (1 / q_r) :=
              hedberg_openCube_pointwise hα0 hαn hp1 hp_lt hr1 hrp hqr c hR hw f
                hA0 hAtop x hxQ
          _ = TauCeti.maximalFunction ν h x ^ (1 / q_r) * D := by dsimp only [D]; ring)
    have hpow := (ENNReal.rpow_lt_rpow_iff hqr_pos).2 hlt_D
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne', ENNReal.rpow_one] at hpow
  have hbes := mul_measure_inter_lt_maximalFunction_indicator_le ν Q.isOpen.measurableSet h s_lvl
  have hind_h : (Q : Set _).indicator h = h := by
    ext y; by_cases hy : y ∈ (Q : Set _)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]; symm
      change ‖(Q : Set _).indicator f y‖ₑ ^ p = 0
      rw [indicator_of_notMem hy, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
  have hint_h : ∫⁻ y in (Q : Set _), ‖h y‖ₑ ∂ν = ∫⁻ y in (Q : Set _), ‖f y‖ₑ ^ p ∂ν :=
    setLIntegral_congr_fun Q.isOpen.measurableSet fun y hy ↦ by
      simp only [eNorm_eq_self, h, indicator_of_mem hy]
  rw [hind_h, hint_h, finrank_euclideanSpace_fin] at hbes
  have hμw_lvl : μ_w {x | ENNReal.ofReal t <
        ‖TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x‖ₑ} ≤
      (ν (Q : Set _))⁻¹ * ν {x ∈ (Q : Set _) | s_lvl < TauCeti.maximalFunction ν h x} := by
    dsimp only [μ_w]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply' Q.isOpen.measurableSet]
    exact mul_le_mul_right (measure_mono hsub_lvl) _
  have hs_lvl_mul : s_lvl * μ_w {x | ENNReal.ofReal t <
        ‖TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x‖ₑ} ≤ 5 ^ n * A ^ p := by
    calc s_lvl * μ_w _
        ≤ (ν (Q : Set _))⁻¹ *
            (s_lvl * ν {x ∈ (Q : Set _) | s_lvl < TauCeti.maximalFunction ν h x}) := by
          calc s_lvl * μ_w _ ≤ s_lvl * ((ν (Q : Set _))⁻¹ *
                  ν {x ∈ (Q : Set _) | s_lvl < TauCeti.maximalFunction ν h x}) :=
                mul_le_mul_right hμw_lvl _
            _ = _ := by ring
      _ ≤ (ν (Q : Set _))⁻¹ * (5 ^ n * ∫⁻ y in (Q : Set _), ‖f y‖ₑ ^ p ∂ν) := by gcongr
      _ = 5 ^ n * (⨍⁻ y in (Q : Set _), ‖f y‖ₑ ^ p ∂ν) := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul]; ring
      _ = 5 ^ n * A ^ p := by
          dsimp only [A]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hrpow_le := ENNReal.rpow_le_rpow hs_lvl_mul (by positivity : 0 ≤ 1 / q_r)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hqr_pos.ne', ENNReal.rpow_one] at hrpow_le
  have h5_le : ((5 : ℝ≥0∞) ^ n) ^ (1 / q_r) ≤ 5 ^ n := by
    rw [← ENNReal.rpow_natCast (5 : ℝ≥0∞) n, ← ENNReal.rpow_mul]
    have hexp : (n : ℝ) * (1 / q_r) ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n)
      ((div_le_one hqr_pos).2 hqr_ge1)
    exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq
      (by exact_mod_cast ENNReal.rpow_natCast (5 : ℝ≥0∞) n)
  have hA_comb : A ^ (α * p / (n * r)) * A ^ (p * (1 / q_r)) = A := by
    rw [← ENNReal.rpow_add _ _ hA0 hAtop]
    have hexp : α * p / (n * r) + p * (1 / q_r) = 1 := by
      rw [hqr_inv]; field_simp [hp0.ne', hnr_pos.ne']; ring
    rw [hexp, ENNReal.rpow_one]
  calc ENNReal.ofReal t * μ_w {x | ENNReal.ofReal t <
          ‖TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x‖ₑ} ^ q_r⁻¹
      = D * ((ENNReal.ofReal t / D) * μ_w {x | ENNReal.ofReal t <
          ‖TauCeti.rieszPotential volume α ((Q : Set _).indicator f) x‖ₑ} ^ (1 / q_r)) := by
        rw [one_div, ← mul_assoc, ENNReal.mul_div_cancel hD0 hDtop]
    _ ≤ D * (((5 : ℝ≥0∞) ^ n) ^ (1 / q_r) * (A ^ p) ^ (1 / q_r)) := by gcongr
    _ ≤ D * (5 ^ n * A ^ (p * (1 / q_r))) := by rw [← ENNReal.rpow_mul]; gcongr
    _ = (5 ^ n * ENNReal.ofReal C_fac) * K ^ (1 / p) *
          (A ^ (α * p / (n * r)) * A ^ (p * (1 / q_r))) := by
        dsimp only [D]; ring
    _ = ENNReal.ofReal (((c_n : ℝ) / α) * (n * p / (n - α * p)) * (2 * R) ^ α) *
          K ^ (1 / p) * A := by
        rw [hA_comb, show (5 : ℝ≥0∞) ^ n = ENNReal.ofReal (5 ^ n) by simp,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 3; dsimp only [C_fac]
        rw [show (c_n : ℝ) = c₀ from rfl]; dsimp only [c₀]; ring

end WeightedWeakRiesz

end MeasureTheory
