module

public import PaperLib.Analysis.Complex.HyperbolicDomain.Density

import PaperLib.Analysis.Complex.SchwarzianZero
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Nehari's Univalence Theorem and the Inner Radius of the Unit Disc

This module proves Nehari's Schwarzian univalence theorem on the open unit disc
`Metric.ball (0 : ℂ) 1` and combines it with Hille's upper bound to determine the exact inner
radius of univalence `Complex.innerRadius (Metric.ball (0 : ℂ) 1) = 2`, strictly under standard
Lean axioms.

## Main declarations

* `Complex.injOn_of_schwarzianNorm_le_two`: Nehari's univalence criterion — every locally
  univalent holomorphic function `f` on `Metric.ball (0 : ℂ) 1` with
  `schwarzianNorm f (Metric.ball (0 : ℂ) 1) ≤ 2` is globally injective on `Metric.ball (0 : ℂ) 1`.
* `Complex.innerRadius_ball_zero_one`: exact evaluation
  `innerRadius (Metric.ball (0 : ℂ) 1) = 2`.

## References

* Iason Efraimidis, Rodrigo Hernández, *Harmonic mappings, univalence criteria and a theorem of
  Lehtinen*, arXiv:2604.00269 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Real

namespace Complex

private noncomputable def moebiusBall (a z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

private lemma moebiusBall_mapsTo {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (moebiusBall a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha)

private lemma moebiusBall_differentiableOn {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (moebiusBall a) (ball (0 : ℂ) 1) :=
  TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha)

private lemma moebiusBall_bijOn {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    BijOn (moebiusBall a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hna : -a ∈ ball (0 : ℂ) 1 := by simpa using ha
  have hleft : LeftInvOn (moebiusBall (-a)) (moebiusBall a) (ball (0 : ℂ) 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha)
  have hright : RightInvOn (moebiusBall (-a)) (moebiusBall a) (ball (0 : ℂ) 1) := by
    have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -a) (mem_ball_zero_iff.mp hna)
    intro z hz
    simpa [moebiusBall] using h hz
  exact Set.InvOn.bijOn ⟨hleft, hright⟩ (moebiusBall_mapsTo ha) (moebiusBall_mapsTo hna)

private lemma moebiusBall_schwarzian {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : TauCeti.schwarzian (moebiusBall a) z = 0 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden1 : 1 - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha1.le ha1
  have hD : (1 : ℂ) * 1 - (-a) * (-starRingEnd ℂ a) ≠ 0 := by
    convert hden1 using 1
    ring
  have hden2 : (-starRingEnd ℂ a) * z + 1 ≠ 0 := by
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha1
    convert h using 1
    ring
  have hS := schwarzian_moebius_eq_zero hD hden2
  have heq : (fun w ↦ ((1 : ℂ) * w + -a) / ((-starRingEnd ℂ a) * w + 1)) = moebiusBall a := by
    ext w
    simp [moebiusBall, sub_eq_add_neg]
    ring_nf
  rwa [heq] at hS

private lemma schwarzian_comp_eq_zero {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g U)
    (hmaps : MapsTo g U V) (hdf : ∀ y ∈ V, deriv f y ≠ 0)
    (hSf : ∀ y ∈ V, TauCeti.schwarzian f y = 0)
    (hSg : ∀ x ∈ U, TauCeti.schwarzian g x = 0) {x : ℂ} (hx : x ∈ U) :
    TauCeti.schwarzian (f ∘ g) x = 0 := by
  have h := TauCeti.schwarzian_comp (hf.analyticAt (hV.mem_nhds (hmaps hx)))
    (hg.analyticAt (hU.mem_nhds hx)) (hdf (g x) (hmaps hx))
  rw [hSf (g x) (hmaps hx), hSg x hx] at h
  simpa using h

private lemma exists_discAut_symm_pair {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1)
    (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hne : z₁ ≠ z₂) :
    ∃ (Φ : ℂ → ℂ) (s : ℝ),
      0 < s ∧ s < 1 ∧
      DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) ∧
      BijOn Φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, TauCeti.schwarzian Φ w = 0) ∧
      (∀ w ∈ ball (0 : ℂ) 1, deriv Φ w ≠ 0) ∧
      Φ ((-s : ℝ) : ℂ) = z₁ ∧ Φ (s : ℂ) = z₂ := by
  have hnz₁ : -z₁ ∈ ball (0 : ℂ) 1 := by simpa using hz₁
  let w₂ : ℂ := moebiusBall z₁ z₂
  have hw₂_mem : w₂ ∈ ball (0 : ℂ) 1 := moebiusBall_mapsTo hz₁ hz₂
  have hinv_0 : moebiusBall (-z₁) 0 = z₁ := by simp [moebiusBall]
  have hinv_w₂ : moebiusBall (-z₁) w₂ = z₂ :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hz₁) hz₂
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    apply hne
    rw [← hinv_0, ← hinv_w₂, h0]
  let x : ℝ := ‖w₂‖
  have hx_pos : 0 < x := norm_pos_iff.mpr hw₂_ne
  have hx_lt : x < 1 := mem_ball_zero_iff.mp hw₂_mem
  let u : ℂ := w₂ / (x : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, div_self hx_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hux : u * (x : ℂ) = w₂ := by
    dsimp [u]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne')
  let s : ℝ := (1 - Real.sqrt (1 - x ^ 2)) / x
  have hx2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx2_pos
  have hsqrt_lt_one : Real.sqrt (1 - x ^ 2) < 1 := Real.sqrt_lt' one_pos |>.mpr (by nlinarith)
  have hs_pos : 0 < s := div_pos (by linarith) hx_pos
  have hs_lt : s < 1 := by
    have h1x_pos : 0 < 1 - x := by linarith
    have hsq : (1 - x) ^ 2 < 1 - x ^ 2 := by nlinarith
    have hlt : 1 - x < Real.sqrt (1 - x ^ 2) := by
      rw [← Real.sqrt_sq h1x_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    exact (div_lt_one hx_pos).mpr (by linarith)
  have h2s_eq : 2 * s / (1 + s ^ 2) = x := by
    have hrt : Real.sqrt (1 - x ^ 2) = 1 - s * x := by
      dsimp [s]
      rw [div_mul_cancel₀ _ hx_pos.ne']
      ring
    have hsq : (1 - s * x) ^ 2 = 1 - x ^ 2 := by
      rw [← hrt, Real.sq_sqrt hx2_pos.le]
    have hsq_sub : (1 - s * x) ^ 2 - (1 - x ^ 2) = 0 := sub_eq_zero.mpr hsq
    have hmul : x * (x * (1 + s ^ 2) - 2 * s) = 0 := by
      calc x * (x * (1 + s ^ 2) - 2 * s)
          = (1 - s * x) ^ 2 - (1 - x ^ 2) := by ring
        _ = 0 := hsq_sub
    have hzero : x * (1 + s ^ 2) - 2 * s = 0 := (mul_eq_zero.mp hmul).resolve_left hx_pos.ne'
    have hden : 0 < 1 + s ^ 2 := by positivity
    field_simp [hden.ne']
    linarith
  let rot : ℂ → ℂ := fun w ↦ u * w
  have hrot_maps : MapsTo rot (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    simpa [rot, norm_mul, hu_norm] using hw
  have hrot_inv_maps : MapsTo (fun w ↦ u⁻¹ * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      simpa [norm_mul, norm_inv, hu_norm] using hw
  have hrot_bij : BijOn rot (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    Set.InvOn.bijOn
      ⟨fun w _ ↦ by simp [rot, hu_ne], fun w _ ↦ by simp [rot, hu_ne]⟩
      hrot_maps hrot_inv_maps
  have hrot_diff : DifferentiableOn ℂ rot (ball (0 : ℂ) 1) :=
    (differentiable_id.const_mul u).differentiableOn
  have hrot_S : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.schwarzian rot w = 0 := fun w _ ↦ by
    simpa [rot] using TauCeti.schwarzian_affine u 0 w
  have hns_mem : (-(s : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact hs_lt
  let m₂ : ℂ → ℂ := moebiusBall (-(s : ℂ))
  have hm₂_bij : BijOn m₂ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := moebiusBall_bijOn hns_mem
  have hm₂_diff : DifferentiableOn ℂ m₂ (ball (0 : ℂ) 1) := moebiusBall_differentiableOn hns_mem
  have hm₂_S : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.schwarzian m₂ w = 0 := fun w hw ↦
    moebiusBall_schwarzian hns_mem hw
  have hψ₁_bij : BijOn (moebiusBall (-z₁)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    moebiusBall_bijOn hnz₁
  have hψ₁_diff : DifferentiableOn ℂ (moebiusBall (-z₁)) (ball (0 : ℂ) 1) :=
    moebiusBall_differentiableOn hnz₁
  have hψ₁_S : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.schwarzian (moebiusBall (-z₁)) w = 0 := fun w hw ↦
    moebiusBall_schwarzian hnz₁ hw
  have hψ₁_d : ∀ w ∈ ball (0 : ℂ) 1, deriv (moebiusBall (-z₁)) w ≠ 0 := fun w hw ↦
    TauCeti.deriv_ne_zero_of_injOn hψ₁_diff isOpen_ball hψ₁_bij.injOn hw
  have hrot_d : ∀ w ∈ ball (0 : ℂ) 1, deriv rot w ≠ 0 := fun w hw ↦
    TauCeti.deriv_ne_zero_of_injOn hrot_diff isOpen_ball hrot_bij.injOn hw
  let Φ₁ : ℂ → ℂ := rot ∘ m₂
  have hΦ₁_bij : BijOn Φ₁ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hrot_bij.comp hm₂_bij
  have hΦ₁_diff : DifferentiableOn ℂ Φ₁ (ball (0 : ℂ) 1) :=
    hrot_diff.comp hm₂_diff hm₂_bij.mapsTo
  have hΦ₁_S : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.schwarzian Φ₁ w = 0 := fun w hw ↦
    schwarzian_comp_eq_zero isOpen_ball isOpen_ball hrot_diff hm₂_diff hm₂_bij.mapsTo hrot_d
      hrot_S hm₂_S hw
  let Φ : ℂ → ℂ := moebiusBall (-z₁) ∘ Φ₁
  have hΦ_bij : BijOn Φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hψ₁_bij.comp hΦ₁_bij
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) :=
    hψ₁_diff.comp hΦ₁_diff hΦ₁_bij.mapsTo
  have hΦ_S : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.schwarzian Φ w = 0 := fun w hw ↦
    schwarzian_comp_eq_zero isOpen_ball isOpen_ball hψ₁_diff hΦ₁_diff hΦ₁_bij.mapsTo hψ₁_d
      hψ₁_S hΦ₁_S hw
  have hΦ_d : ∀ w ∈ ball (0 : ℂ) 1, deriv Φ w ≠ 0 := fun w hw ↦
    TauCeti.deriv_ne_zero_of_injOn hΦ_diff isOpen_ball hΦ_bij.injOn hw
  have hm₂_neg_s : m₂ ((-s : ℝ) : ℂ) = 0 := by
    simp [m₂, moebiusBall]
  have hm₂_pos_s : m₂ (s : ℂ) = (x : ℂ) := by
    have hden_ne : (1 : ℂ) + (s : ℂ) ^ 2 ≠ 0 := by
      have : 0 < 1 + s ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hreal : (m₂ (s : ℂ)) = ((2 * s / (1 + s ^ 2) : ℝ) : ℂ) := by
      simp only [m₂, moebiusBall, map_neg, Complex.conj_ofReal, neg_mul, sub_neg_eq_add]
      push_cast
      field_simp [hden_ne]
      ring
    rw [hreal, h2s_eq]
  refine ⟨Φ, s, hs_pos, hs_lt, hΦ_diff, hΦ_bij, hΦ_S, hΦ_d, ?_, ?_⟩
  · dsimp [Φ, Φ₁, rot]
    rw [hm₂_neg_s, mul_zero, hinv_0]
  · simp [Φ, Φ₁, hm₂_pos_s, rot, hux, hinv_w₂]

private lemma ofReal_mem_ball_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ht

private lemma uIcc_zero_subset_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    uIcc (0 : ℝ) t ⊆ Ioo (-1 : ℝ) 1 := by
  intro r hr
  rcases hr with ⟨hr1, hr2⟩
  refine ⟨lt_of_lt_of_le (lt_min (by norm_num) ht.1) hr1,
    lt_of_le_of_lt hr2 (max_lt (by norm_num) ht.2)⟩

private lemma nehari_symm_contradiction {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hF_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv F z ≠ 0)
    (hS_bound : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian F z‖ ≤ 2)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hFs : F ((-s : ℝ) : ℂ) = F (s : ℂ)) : False := by
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := hF_diff.analyticOnNhd isOpen_ball
  let P : ℂ → ℂ := logDeriv (deriv F)
  have hP_an : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℂ P z := fun z hz ↦ by
    have hPe : P = fun w ↦ deriv (deriv F) w / deriv F w := funext (logDeriv_apply _)
    rw [hPe]
    exact (hF_an z hz).deriv.deriv.div (hF_an z hz).deriv (hF_deriv z hz)
  have hP_contC : ContinuousOn P (ball (0 : ℂ) 1) := fun z hz ↦
    (hP_an z hz).continuousAt.continuousWithinAt
  have hP_contR : ContinuousOn (fun r : ℝ ↦ P (r : ℂ)) (Ioo (-1 : ℝ) 1) :=
    hP_contC.comp Complex.continuous_ofReal.continuousOn fun _ hr ↦
      ofReal_mem_ball_of_mem_Ioo hr
  let L : ℝ → ℂ := fun t ↦ ∫ r in (0 : ℝ)..t, P (r : ℂ)
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-(1 / 2 : ℂ) * L t)
  let u' : ℝ → ℂ := fun t ↦ -(1 / 2 : ℂ) * P (t : ℂ) * u t
  let y : ℝ → ℂ := fun t ↦ u t * (F (t : ℂ) - F ((-s : ℝ) : ℂ))
  let y' : ℝ → ℂ := fun t ↦ u' t * (F (t : ℂ) - F ((-s : ℝ) : ℂ)) + u t * deriv F (t : ℂ)
  let y'' : ℝ → ℂ := fun t ↦ -(1 / 2 : ℂ) * TauCeti.schwarzian F (t : ℂ) * y t
  let c : ℝ → ℝ := fun t ↦ t / (1 - t ^ 2)
  let c' : ℝ → ℝ := fun t ↦ (1 + t ^ 2) / (1 - t ^ 2) ^ 2
  let G : ℝ → ℝ := fun t ↦ (y' t * starRingEnd ℂ (y t)).re + c t * ‖y t‖ ^ 2
  let G' : ℝ → ℝ := fun t ↦
    ‖y' t + (c t : ℂ) * y t‖ ^ 2 +
      (((1 - t ^ 2) ^ 2)⁻¹ - (1 / 2 : ℝ) * (TauCeti.schwarzian F (t : ℂ)).re) * ‖y t‖ ^ 2
  have hL_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt L (P (t : ℂ)) t := fun t ht ↦ by
    have hint : IntervalIntegrable (fun r : ℝ ↦ P (r : ℂ)) volume 0 t :=
      (hP_contR.mono (uIcc_zero_subset_Ioo ht)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun r : ℝ ↦ P (r : ℂ)) (𝓝 t) volume :=
      hP_contR.stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hcont : ContinuousAt (fun r : ℝ ↦ P (r : ℂ)) t :=
      hP_contR.continuousAt (isOpen_Ioo.mem_nhds ht)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hu_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' t) t := fun t ht ↦ by
    have h1 := ((hL_deriv t ht).const_mul (-(1 / 2 : ℂ))).cexp
    convert h1 using 1
    dsimp [u']
    ring
  have hu'_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt u' (-(1 / 2 : ℂ) * TauCeti.schwarzian F (t : ℂ) * u t) t := fun t ht ↦ by
    have htb : (t : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_mem_ball_of_mem_Ioo ht
    have hPr : HasDerivAt (fun r : ℝ ↦ P (r : ℂ)) (deriv P (t : ℂ)) t :=
      (hP_an (t : ℂ) htb).differentiableAt.hasDerivAt.comp_ofReal
    have hmul := (hPr.const_mul (-(1 / 2 : ℂ))).mul (hu_deriv t ht)
    have hS := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hF_an (t : ℂ) htb)
      (hF_deriv (t : ℂ) htb)
    convert hmul using 1
    rw [hS]
    dsimp [P, u']
    ring
  have hy_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt y (y' t) t := fun t ht ↦ by
    have htb : (t : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_mem_ball_of_mem_Ioo ht
    have hFr : HasDerivAt (fun r : ℝ ↦ F (r : ℂ) - F ((-s : ℝ) : ℂ)) (deriv F (t : ℂ)) t :=
      ((hF_diff.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt.comp_ofReal).sub_const _
    exact (hu_deriv t ht).mul hFr
  have hy'_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt y' (y'' t) t := fun t ht ↦ by
    have htb : (t : ℂ) ∈ ball (0 : ℂ) 1 := ofReal_mem_ball_of_mem_Ioo ht
    have hFr : HasDerivAt (fun r : ℝ ↦ F (r : ℂ) - F ((-s : ℝ) : ℂ)) (deriv F (t : ℂ)) t :=
      ((hF_diff.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt.comp_ofReal).sub_const _
    have hdFr : HasDerivAt (fun r : ℝ ↦ deriv F (r : ℂ)) (deriv (deriv F) (t : ℂ)) t :=
      (hF_an (t : ℂ) htb).deriv.differentiableAt.hasDerivAt.comp_ofReal
    have h1 := ((hu'_deriv t ht).mul hFr).add ((hu_deriv t ht).mul hdFr)
    have hP_val : P (t : ℂ) * deriv F (t : ℂ) = deriv (deriv F) (t : ℂ) := by
      dsimp [P]
      rw [logDeriv_apply]
      exact div_mul_cancel₀ _ (hF_deriv (t : ℂ) htb)
    convert h1 using 1
    have hcancel : 2 * (-(1 / 2 : ℂ) * P (t : ℂ) * u t) * deriv F (t : ℂ) +
        u t * deriv (deriv F) (t : ℂ) = 0 := by
      linear_combination -u t * hP_val
    dsimp [y'', y, u']
    linear_combination -hcancel
  have hc_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt c (c' t) t := fun t ht ↦ by
    have hden_ne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
      · ext r; dsimp; ring
      · ring
    have hden : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-(2 * t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hp using 1
      ring
    have hd := (hasDerivAt_id' t).div hden hden_ne
    convert hd using 1
    dsimp [c']
    field_simp [hden_ne]
    ring
  have hG_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (G' t) t := fun t ht ↦ by
    have h1 := ((hy'_deriv t ht).mul (hy_deriv t ht).star)
    have h1re : HasDerivAt (fun r : ℝ ↦ (y' r * starRingEnd ℂ (y r)).re)
        (y'' t * starRingEnd ℂ (y t) + y' t * starRingEnd ℂ (y' t)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h2m := (hy_deriv t ht).mul (hy_deriv t ht).star
    have h2re : HasDerivAt (fun r : ℝ ↦ (y r * starRingEnd ℂ (y r)).re)
        (y' t * starRingEnd ℂ (y t) + y t * starRingEnd ℂ (y' t)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2m
    have h2norm : HasDerivAt (fun r : ℝ ↦ ‖y r‖ ^ 2)
        (2 * (y' t * starRingEnd ℂ (y t)).re) t := by
      have hfn : (fun r : ℝ ↦ ‖y r‖ ^ 2) = fun r : ℝ ↦ (y r * starRingEnd ℂ (y r)).re := by
        ext r
        simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hval : (y' t * starRingEnd ℂ (y t) + y t * starRingEnd ℂ (y' t)).re =
          2 * (y' t * starRingEnd ℂ (y t)).re := by
        simp [Complex.mul_re]
        ring
      rw [hfn, ← hval]
      exact h2re
    have h3 := (hc_deriv t ht).mul h2norm
    have hsum := h1re.add h3
    convert hsum using 1
    have hden_ne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hc_id : c' t - c t ^ 2 = ((1 - t ^ 2) ^ 2)⁻¹ := by
      dsimp [c, c']
      field_simp [hden_ne]
      ring
    have hnorm_sum : ‖y' t + (c t : ℂ) * y t‖ ^ 2 =
        ‖y' t‖ ^ 2 + 2 * c t * (y' t * starRingEnd ℂ (y t)).re + c t ^ 2 * ‖y t‖ ^ 2 := by
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hy'y'_re : (y' t * starRingEnd ℂ (y' t)).re = ‖y' t‖ ^ 2 := by
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hy''y_re : (y'' t * starRingEnd ℂ (y t)).re =
        -(1 / 2 : ℝ) * (TauCeti.schwarzian F (t : ℂ)).re * ‖y t‖ ^ 2 := by
      have hmul_conj : y t * starRingEnd ℂ (y t) = ((‖y t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrew : y'' t * starRingEnd ℂ (y t) =
          TauCeti.schwarzian F (t : ℂ) * ((-(1 / 2 : ℝ) * ‖y t‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [y'']
        rw [mul_assoc, hmul_conj]
        push_cast
        ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    dsimp [G']
    rw [hnorm_sum, hy'y'_re, hy''y_re, ← hc_id]
    ring
  have hIcc_sub : Icc (-s) s ⊆ Ioo (-1 : ℝ) 1 := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hG_cont : ContinuousOn G (Icc (-s) s) := fun t ht ↦
    (hG_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt
  have hG_wderiv : ∀ t ∈ interior (Icc (-s) s),
      HasDerivWithinAt G (G' t) (interior (Icc (-s) s)) t := fun t ht ↦
    (hG_deriv t (hIcc_sub (interior_subset ht))).hasDerivWithinAt
  have hG'_nonneg : ∀ t ∈ interior (Icc (-s) s), 0 ≤ G' t := fun t ht ↦ by
    have htb : (t : ℂ) ∈ ball (0 : ℂ) 1 :=
      ofReal_mem_ball_of_mem_Ioo (hIcc_sub (interior_subset ht))
    have hbd := hS_bound (t : ℂ) htb
    have hnorm_t : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_t] at hbd
    have ht_Ioo := hIcc_sub (interior_subset ht)
    have hden_pos : 0 < (1 - t ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [ht_Ioo.1, ht_Ioo.2])
    have hS_re_le : (TauCeti.schwarzian F (t : ℂ)).re ≤ 2 * ((1 - t ^ 2) ^ 2)⁻¹ := by
      calc (TauCeti.schwarzian F (t : ℂ)).re
          ≤ ‖TauCeti.schwarzian F (t : ℂ)‖ := Complex.re_le_norm _
        _ ≤ 2 * ((1 - t ^ 2) ^ 2)⁻¹ := by
            rw [le_mul_inv_iff₀ hden_pos, mul_comm]
            exact hbd
    have hdiff_nonneg :
        0 ≤ ((1 - t ^ 2) ^ 2)⁻¹ - (1 / 2 : ℝ) * (TauCeti.schwarzian F (t : ℂ)).re := by
      linarith
    dsimp [G']
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdiff_nonneg (sq_nonneg _))
  have hG_mono : MonotoneOn G (Icc (-s) s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-s) s) hG_cont hG_wderiv hG'_nonneg
  have hy_neg_s : y (-s) = 0 := by
    dsimp [y]
    rw [sub_self, mul_zero]
  have hy_pos_s : y s = 0 := by
    dsimp [y]
    rw [hFs, sub_self, mul_zero]
  have hG_neg_s : G (-s) = 0 := by simp [G, hy_neg_s]
  have hG_pos_s : G s = 0 := by simp [G, hy_pos_s]
  have hG_zero : ∀ t ∈ Icc (-s) s, G t = 0 := fun t ht ↦
    le_antisymm ((hG_mono ht (right_mem_Icc.mpr (by linarith)) ht.2).trans_eq hG_pos_s)
      (hG_neg_s ▸ hG_mono (left_mem_Icc.mpr (by linarith)) ht ht.1)
  have hG_w_neg : HasDerivWithinAt G (G' (-s)) (Icc (-s) s) (-s) :=
    (hG_deriv (-s) (hIcc_sub (left_mem_Icc.mpr (by linarith)))).hasDerivWithinAt
  have hG_w_zero : HasDerivWithinAt G 0 (Icc (-s) s) (-s) :=
    (hasDerivWithinAt_const (-s) (Icc (-s) s) (0 : ℝ)).congr hG_zero
      (hG_zero (-s) (left_mem_Icc.mpr (by linarith)))
  have huniq : UniqueDiffWithinAt ℝ (Icc (-s) s) (-s) :=
    uniqueDiffOn_Icc (by linarith : -s < s) (-s) (left_mem_Icc.mpr (by linarith))
  have hG'_neg_s : G' (-s) = 0 :=
    (hG_w_neg.derivWithin huniq).symm.trans (hG_w_zero.derivWithin huniq)
  have hnorm_y' : ‖y' (-s)‖ ^ 2 = 0 := by
    simpa [G', hy_neg_s] using hG'_neg_s
  have hy'_eq0 : y' (-s) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_y')
  have hy'_val : y' (-s) = u (-s) * deriv F ((-s : ℝ) : ℂ) := by
    simp [y']
  have hu_ne : u (-s) ≠ 0 := Complex.exp_ne_zero _
  have hdF_ne : deriv F ((-s : ℝ) : ℂ) ≠ 0 :=
    hF_deriv ((-s : ℝ) : ℂ) (ofReal_mem_ball_of_mem_Ioo ⟨by linarith, by linarith⟩)
  exact mul_ne_zero hu_ne hdF_ne (hy'_val.symm.trans hy'_eq0)

/-- **Nehari's univalence theorem**: a locally univalent holomorphic function `f` on the open unit
disc `Metric.ball (0 : ℂ) 1` whose hyperbolic Schwarzian norm satisfies
`schwarzianNorm f (Metric.ball (0 : ℂ) 1) ≤ 2` is globally injective on `Metric.ball (0 : ℂ) 1`.
-/
theorem injOn_of_schwarzianNorm_le_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hS : schwarzianNorm f (Metric.ball (0 : ℂ) 1) ≤ 2) :
    Set.InjOn f (Metric.ball (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  obtain ⟨Φ, s, hs0, hs1, hΦ_diff, hΦ_bij, hΦ_S, hΦ_d, hΦ_neg, hΦ_pos⟩ :=
    exists_discAut_symm_pair hz₁ hz₂ hne
  let F : ℂ → ℂ := f ∘ Φ
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) := hf.comp hΦ_diff hΦ_bij.mapsTo
  have hF_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv F z ≠ 0 := fun z hz ↦ by
    have hcomp := deriv_comp z
      (hf.differentiableAt (isOpen_ball.mem_nhds (hΦ_bij.mapsTo hz)))
      (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hz))
    change deriv (f ∘ Φ) z ≠ 0
    rw [hcomp]
    exact mul_ne_zero (hd (Φ z) (hΦ_bij.mapsTo hz)) (hΦ_d z hz)
  have hF_norm : schwarzianNorm F (ball (0 : ℂ) 1) ≤ 2 := by
    rw [schwarzianNorm_comp_bijOn isHyperbolicDomain_ball_zero_one
      isHyperbolicDomain_ball_zero_one hΦ_diff hΦ_bij hΦ_S hf]
    exact hS
  have hS_bound : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian F z‖ ≤ 2 :=
    (schwarzianNorm_ball_le_iff (by norm_num : (0 : ℝ) ≤ 2)).mp
      (by simpa using hF_norm)
  have hFs : F ((-s : ℝ) : ℂ) = F (s : ℂ) := by
    dsimp [F]
    rw [hΦ_neg, hΦ_pos, hfeq]
  exact nehari_symm_contradiction hF_diff hF_deriv hS_bound hs0 hs1 hFs

/-- The inner radius of univalence of the open unit disc `Metric.ball (0 : ℂ) 1` equals `2`. -/
theorem innerRadius_ball_zero_one : innerRadius (Metric.ball (0 : ℂ) 1) = 2 := by
  refine le_antisymm innerRadius_ball_zero_one_le_two ?_
  rw [innerRadius_def]
  refine le_iSup₂_of_le (2 : ℝ≥0) (fun f hf hd hS ↦ ?_) le_rfl
  exact injOn_of_schwarzianNorm_le_two hf hd (by simpa using hS)

end Complex
