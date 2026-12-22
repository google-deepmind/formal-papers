/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DegenerateWavefront.FirstOrderReduction
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Deriv.Endpoint

/-!
# Distributional & Kirchhoff Gluing and Backward Quadrature

Weak and Kirchhoff gluing across interior junctions and flat equilibria tails, and backward
quadrature reconstruction (`z ↦ φ`) with `EReal` domain characterization and finite-endpoint
integrability equivalence.

## Main declarations

* `ODE.integral_test_jump_of_isDegenerateTWSol_split`, `ODE.isDegenerateTWSol_glue_iff`,
  `ODE.isKirchhoffTWSol_glue_iff`, `ODE.isKirchhoffTWSol_const`,
  `ODE.isKirchhoffTWSol_glue_const_right`, `ODE.isKirchhoffTWSol_glue_const_left`
* `ODE.quadratureCoord`, `ODE.quadratureDomain`, `ODE.quadratureLeftEReal`,
  `ODE.quadratureRightEReal`, `ODE.profileOfFlux`,
  `ODE.bddAbove_quadratureDomain_iff_integrableOn`,
  `ODE.bddBelow_quadratureDomain_iff_integrableOn`,
  `ODE.isClassicalTWOn_profileOfFlux`, `ODE.isKirchhoffTWSol_profileOfFlux`,
  `ODE.isKirchhoffTWSol_profileOfFlux_extendRight`,
  `ODE.isKirchhoffTWSol_profileOfFlux_extendLeft`

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Wavefronts for degenerate diffusion-convection
  reaction equations with sign-changing diffusivity*, arXiv:2011.01034 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace ODE

/-! ### 1. Kirchhoff and Distributional Gluing at an Interior Junction -/

section Gluing

private lemma mem_Icc_of_split {a₀ b₀ : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξ₀ : ℝ}
    (hI : IsOpen I) (hξ : ξ₀ ∈ I) (hφc : ContinuousOn φ I)
    (hL : ∀ ξ ∈ I ∩ Iio ξ₀, φ ξ ∈ Icc a₀ b₀)
    (hR : ∀ ξ ∈ I ∩ Ioi ξ₀, φ ξ ∈ Icc a₀ b₀) : ∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀ := fun ξ hξI ↦ by
  rcases lt_trichotomy ξ ξ₀ with hlt | rfl | hgt
  · exact hL ξ ⟨hξI, hlt⟩
  · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hI ξ hξ
    exact isClosed_Icc.mem_of_tendsto
      ((hφc.continuousAt (hI.mem_nhds hξ)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self ξ hδ)) fun τ hτ ↦ hL τ ⟨hb (by
        rw [Real.ball_eq_Ioo]; exact ⟨hτ.1, hτ.2.trans (lt_add_of_pos_right ξ hδ)⟩), hτ.2⟩)
  · exact hR ξ ⟨hξI, hgt⟩

private lemma intervalIntegrable_left_of_lim {Z : ℝ → ℝ} {I : Set ℝ} {ξ₀ ℓL : ℝ}
    (hL_int : ∀ x y : ℝ, uIcc x y ⊆ I ∩ Iio ξ₀ → IntervalIntegrable Z volume x y)
    (hlimL : Tendsto Z (𝓝[<] ξ₀) (𝓝 ℓL)) :
    ∀ x : ℝ, x ≤ ξ₀ → Icc x ξ₀ ⊆ I → IntervalIntegrable Z volume x ξ₀ := fun x hx hsub ↦ by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact IntervalIntegrable.refl
  · obtain ⟨a₀, ha₀, hbdd⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hlimL.eventually (Metric.ball_mem_nhds ℓL zero_lt_one))
    let a := max x ((a₀ + ξ₀) / 2); have hxa : x ≤ a := le_max_left _ _
    have haξ : a < ξ₀ := max_lt hlt (by linarith [show a₀ < ξ₀ from ha₀])
    have ha₀a : a₀ < a := lt_max_of_lt_right (by linarith [show a₀ < ξ₀ from ha₀])
    have hInt_xa : IntervalIntegrable Z volume x a := hL_int x a fun τ hτ ↦ by
      rw [uIcc_of_le hxa] at hτ; exact ⟨hsub ⟨hτ.1, hτ.2.trans haξ.le⟩, hτ.2.trans_lt haξ⟩
    let b : ℕ → ℝ := fun n ↦ ξ₀ - (ξ₀ - a) / ((n : ℝ) + 2)
    have hb_mem : ∀ n : ℕ, b n ∈ Ioo a ξ₀ := fun n ↦ by
      have h1 := div_lt_self (sub_pos.mpr haξ) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      exact ⟨by dsimp [b]; linarith,
        by dsimp [b]; linarith [div_pos (sub_pos.mpr haξ) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hb_lim : Tendsto b atTop (𝓝 ξ₀) := by
      simpa only [b, sub_zero] using (tendsto_const_nhds (x := ξ₀)).sub
        ((tendsto_const_nhds (x := ξ₀ - a)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hfi : ∀ n : ℕ, IntegrableOn Z (Ioc a (b n)) := fun n ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb_mem n).1.le).mp <|
        hL_int a (b n) fun τ hτ ↦ by
          rw [uIcc_of_le (hb_mem n).1.le] at hτ
          exact ⟨hsub ⟨hxa.trans hτ.1, hτ.2.trans (hb_mem n).2.le⟩, hτ.2.trans_lt (hb_mem n).2⟩
    have hnorm : ∀ n : ℕ, (∫ τ in Ioc a (b n), ‖Z τ‖) ≤ (|ℓL| + 1) * (ξ₀ - a) := fun n ↦ by
      have hle : ∀ τ ∈ Ioc a (b n), ‖Z τ‖ ≤ |ℓL| + 1 := fun τ hτ ↦ by
        have hb := Metric.mem_ball.mp (hbdd ⟨ha₀a.trans hτ.1, hτ.2.trans_lt (hb_mem n).2⟩)
        rw [Real.dist_eq] at hb; rw [Real.norm_eq_abs]
        have h1 := abs_sub_abs_le_abs_sub (Z τ) ℓL; linarith
      have hm := setIntegral_mono_on (hfi n).norm
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (hb_mem n).1.le, mul_comm]
        at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (by linarith [(hb_mem n).2]) (by positivity))
    exact hInt_xa.trans ((intervalIntegrable_iff_integrableOn_Ioc_of_le haξ.le).mpr
      (integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hfi hb_lim
        (Eventually.of_forall hnorm)))

private lemma intervalIntegrable_flux_of_split {D : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    {ξ₀ ℓL ℓR : ℝ}
    (hL_int : ∀ x y : ℝ, uIcc x y ⊆ I ∩ Iio ξ₀ →
      IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y)
    (hR_int : ∀ x y : ℝ, uIcc x y ⊆ I ∩ Ioi ξ₀ →
      IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y)
    (hlimL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 ℓL))
    (hlimR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₀) (𝓝 ℓR)) :
    ∀ x y : ℝ, uIcc x y ⊆ I →
      IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y := by
  let Z : ℝ → ℝ := fun ξ ↦ D (φ ξ) * deriv φ ξ
  have hleft := intervalIntegrable_left_of_lim hL_int hlimL
  have hright : ∀ y : ℝ, ξ₀ ≤ y → Icc ξ₀ y ⊆ I → IntervalIntegrable Z volume ξ₀ y :=
    fun y hy hsub ↦ by
      have hL_r : ∀ a b : ℝ, uIcc a b ⊆ (Neg.neg ⁻¹' I) ∩ Iio (-ξ₀) →
          IntervalIntegrable (fun τ ↦ Z (-τ)) volume a b := fun a b hab ↦ by
        have h1 := hR_int (-b) (-a) fun τ hτ ↦ by
          have hm := hab (show -τ ∈ uIcc a b by
            simp only [mem_uIcc] at hτ ⊢; rcases hτ with h | h <;>
              [exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩])
          exact ⟨by simpa using hm.1, show ξ₀ < τ by linarith [show -τ < -ξ₀ from hm.2]⟩
        simpa only [neg_neg] using ((IntervalIntegrable.iff_comp_neg (f := Z) (a := -b) (b := -a)
          (h := eNorm_lt_top.ne)).mp h1).symm
      have h0 := intervalIntegrable_left_of_lim hL_r (hlimR.comp
        (by simpa only [neg_neg] using tendsto_neg_nhdsLT (a := -ξ₀))) (-y) (neg_le_neg hy)
        fun τ hτ ↦ hsub ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simpa only [neg_neg] using ((IntervalIntegrable.iff_comp_neg (f := fun τ ↦ Z (-τ))
        (a := -y) (b := -ξ₀) (h := eNorm_lt_top.ne)).mp h0).symm
  intro x y hxy; wlog hle : x ≤ y generalizing x y
  · exact (this y x (uIcc_comm x y ▸ hxy) (le_of_not_ge hle)).symm
  rw [uIcc_of_le hle] at hxy
  rcases lt_trichotomy y ξ₀ with hy_lt | rfl | hy_gt
  · exact hL_int x y fun τ hτ ↦ by rw [uIcc_of_le hle] at hτ; exact ⟨hxy hτ, hτ.2.trans_lt hy_lt⟩
  · exact hleft x hle hxy
  · rcases lt_trichotomy x ξ₀ with hx_lt | rfl | hx_gt
    · exact (hleft x hx_lt.le (Icc_subset_Icc le_rfl hy_gt.le |>.trans hxy)).trans
        (hright y hy_gt.le (Icc_subset_Icc hx_lt.le le_rfl |>.trans hxy))
    · exact hright y hy_gt.le hxy
    · exact hR_int x y fun τ hτ ↦ by rw [uIcc_of_le hle] at hτ; exact ⟨hxy hτ, hx_gt.trans_le hτ.1⟩

private lemma exists_Icc_subinterval_of_tsupport' {I : Set ℝ} {ψ : ℝ → ℝ} (hI : IsOpen I)
    (hIc : IsConnected I) (hsupp : tsupport ψ ⊆ I) (hψ0 : HasCompactSupport ψ) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I ∧ tsupport ψ ⊆ Ioo a b := by
  rcases (tsupport ψ).eq_empty_or_nonempty with hemp | hne
  · obtain ⟨x₀, hx₀⟩ := hIc.nonempty; obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hI x₀ hx₀
    exact ⟨x₀ - δ / 2, x₀ + δ / 2, by linarith, fun x hx ↦ hb (by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      by rw [hemp]; exact empty_subset _⟩
  · obtain ⟨m, hm_m, hm_min⟩ := hψ0.isCompact.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hM_m, hM_max⟩ := hψ0.isCompact.exists_isMaxOn hne continuousOn_id
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hI m (hsupp hm_m)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hI M (hsupp hM_m)
    let δ : ℝ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have h1 : m ≤ M := hm_min hM_m
    exact ⟨m - δ, M + δ, by linarith, hIc.isPreconnected.convex.ordConnected.out
      (hb₁ (by rw [Real.ball_eq_Ioo]; dsimp [δ] at hδ ⊢; exact
        ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂]⟩))
      (hb₂ (by rw [Real.ball_eq_Ioo]; dsimp [δ] at hδ ⊢; exact
        ⟨by linarith [min_le_right δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩)),
      fun x hx ↦ ⟨by have : m ≤ x := hm_min hx; linarith,
        by have : x ≤ M := hM_max hx; linarith⟩⟩

private lemma intervalIntegrable_K_mul {a₀ b₀ : ℝ} {f D : ℝ → ℝ} (c : ℝ) {I : Set ℝ}
    {φ : ℝ → ℝ} (hfc : ContinuousOn f (Icc a₀ b₀)) (hφc : ContinuousOn φ I)
    (hφ_mem : ∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀)
    (hZ_int : ∀ x y : ℝ, uIcc x y ⊆ I →
      IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Icc a b ⊆ I) {ζ : ℝ → ℝ} (hζc : ContinuousOn ζ (Icc a b)) :
    IntervalIntegrable (fun ξ ↦ (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * ζ ξ) volume a b := by
  have hfcφ : ContinuousOn (fun ξ ↦ -f (φ ξ) + c * φ ξ) (Icc a b) :=
    ((hfc.comp (hφc.mono hIcc) fun ξ hξ ↦ hφ_mem ξ (hIcc hξ)).neg).add
      (continuousOn_const.mul (hφc.mono hIcc))
  have hζ' : ContinuousOn ζ (uIcc a b) := by rwa [uIcc_of_le hab]
  exact (((hZ_int a b (by rwa [uIcc_of_le hab])).add (hfcφ.intervalIntegrable_of_Icc hab)
    ).mul_continuousOn hζ').congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; ring)

private lemma integrable_test_pairing {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} (c : ℝ) {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hIc : IsConnected I) (hfc : ContinuousOn f (Icc a₀ b₀))
    (hg : ContinuousOn g (Icc a₀ b₀)) (hφc : ContinuousOn φ I)
    (hφ_mem : ∀ ξ ∈ I, φ ξ ∈ Icc a₀ b₀)
    (hZ_int : ∀ x y : ℝ, uIcc x y ⊆ I →
      IntervalIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume x y)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ I) :
    Integrable (fun ξ : ℝ ↦
      ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ζ ξ - g (φ ξ) * ζ ξ)) := by
  obtain ⟨a, b, hab, hIcc, hsupp_ab⟩ := exists_Icc_subinterval_of_tsupport' hI hIc hζ_supp hζ_cpt
  have h1 := intervalIntegrable_K_mul c hfc hφc hφ_mem hZ_int hab.le hIcc
    (hζ.continuous_deriv (by simp)).continuousOn
  have h2 : IntervalIntegrable (fun ξ ↦ g (φ ξ) * ζ ξ) volume a b :=
    ((hg.comp (hφc.mono hIcc) fun ξ hξ ↦ hφ_mem ξ (hIcc hξ)).mul
      hζ.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (h1.sub h2)
    |>.integrable_indicator measurableSet_Ioc).congr (Eventually.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Ioc a b
  · simp [Set.indicator_of_mem hξ]
  · have hnot : ξ ∉ tsupport ζ := fun h ↦ hξ (Ioo_subset_Ioc_self (hsupp_ab h))
    simp [Set.indicator_of_notMem hξ, image_eq_zero_of_notMem_tsupport hnot,
      show deriv ζ ξ = 0 by simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]

private lemma integral_mul_nonneg_close {g f' : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b)
    (hf'c : ContinuousOn f' (Icc a b)) (hf'nn : ∀ x ∈ Icc a b, 0 ≤ f' x)
    (hf'int : ∫ x in a..b, f' x = 1) (hgi : IntervalIntegrable g volume a b)
    (hgL : ∀ x ∈ Icc a b, |g x - L| ≤ η) : |(∫ x in a..b, g x * f' x) - L| ≤ η := by
  have h1 : L - η ≤ ∫ x in a..b, g x * f' x := by
    rw [← mul_one (L - η), ← hf'int, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab ((hf'c.intervalIntegrable_of_Icc hab).const_mul _)
      (hgi.mul_continuousOn (by rw [uIcc_of_le hab]; exact hf'c))
      fun x hx ↦ mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hgL x hx)).1]) (hf'nn x hx)
  have h2 : ∫ x in a..b, g x * f' x ≤ L + η := by
    rw [← mul_one (L + η), ← hf'int, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab
      (hgi.mul_continuousOn (by rw [uIcc_of_le hab]; exact hf'c))
      ((hf'c.intervalIntegrable_of_Icc hab).const_mul _)
      fun x hx ↦ mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hgL x hx)).2]) (hf'nn x hx)
  rw [abs_le]; constructor <;> linarith

/-- **Exact jump formula at an interior junction `ξ₀ ∈ I`**. -/
theorem integral_test_jump_of_isDegenerateTWSol_split {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξ₀ ℓL ℓR : ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hξ : ξ₀ ∈ I) (hfc : ContinuousOn f (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφc : ContinuousOn φ I)
    (hL : IsDegenerateTWSol a₀ b₀ f D g c (I ∩ Iio ξ₀) φ)
    (hR : IsDegenerateTWSol a₀ b₀ f D g c (I ∩ Ioi ξ₀) φ)
    (hlimL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 ℓL))
    (hlimR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₀) (𝓝 ℓR))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ I) :
    ∫ ξ : ℝ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ - g (φ ξ) * ψ ξ) =
      (ℓL - ℓR) * ψ ξ₀ := by
  let Z : ℝ → ℝ := fun ξ ↦ D (φ ξ) * deriv φ ξ
  let K : ℝ → ℝ := fun ξ ↦ Z ξ - f (φ ξ) + c * φ ξ
  have hφ_mem := mem_Icc_of_split hI hξ hφc hL.2.1 hR.2.1
  have hZ_int := intervalIntegrable_flux_of_split hL.2.2.2.1 hR.2.2.2.1 hlimL hlimR
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hI ξ₀ hξ
  have hIcc₀ : Icc (ξ₀ - δ₀ / 2) (ξ₀ + δ₀ / 2) ⊆ I := fun ξ hξ' ↦
    hball (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hξ'.1], by linarith [hξ'.2]⟩)
  let H : ℝ → ℝ := fun ξ ↦ |K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ|
  have hH_base : IntervalIntegrable (fun ξ ↦ K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ) volume
      (ξ₀ - δ₀ / 2) (ξ₀ + δ₀ / 2) :=
    (intervalIntegrable_K_mul c hfc hφc hφ_mem hZ_int (by linarith) hIcc₀
      (hψ.continuous_deriv (by simp)).continuousOn).sub
      (((hg.comp (hφc.mono hIcc₀) fun ξ hξ' ↦ hφ_mem ξ (hIcc₀ hξ')).mul
        hψ.continuous.continuousOn).intervalIntegrable_of_Icc (by linarith))
  have hP_cont : ContinuousAt (fun t ↦ ∫ ξ in ξ₀..t, H ξ) ξ₀ := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hH_base.norm
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩ :
        ξ₀ ∈ uIcc (ξ₀ - δ₀ / 2) (ξ₀ + δ₀ / 2))
    rw [uIcc_of_le (by linarith)] at h1
    exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hφ_ca := hφc.continuousAt (hI.mem_nhds hξ)
  have hfφ_lim : Tendsto (fun ξ ↦ f (φ ξ)) (𝓝 ξ₀) (𝓝 (f (φ ξ₀))) :=
    (hfc (φ ξ₀) (hφ_mem ξ₀ hξ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_ca.tendsto
        (eventually_of_mem (hI.mem_nhds hξ) fun ξ hξ' ↦ hφ_mem ξ hξ'))
  have hKψ_L : Tendsto (fun ξ ↦ K ξ * ψ ξ) (𝓝[<] ξ₀) (𝓝 ((ℓL - f (φ ξ₀) + c * φ ξ₀) * ψ ξ₀)) :=
    ((hlimL.sub (hfφ_lim.mono_left nhdsWithin_le_nhds)).add
      (tendsto_const_nhds.mul (hφ_ca.tendsto.mono_left nhdsWithin_le_nhds))).mul
      (hψ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hKψ_R : Tendsto (fun ξ ↦ K ξ * ψ ξ) (𝓝[>] ξ₀) (𝓝 ((ℓR - f (φ ξ₀) + c * φ ξ₀) * ψ ξ₀)) :=
    ((hlimR.sub (hfφ_lim.mono_left nhdsWithin_le_nhds)).add
      (tendsto_const_nhds.mul (hφ_ca.tendsto.mono_left nhdsWithin_le_nhds))).mul
      (hψ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  let LL := (ℓL - f (φ ξ₀) + c * φ ξ₀) * ψ ξ₀; let LR := (ℓR - f (φ ξ₀) + c * φ ξ₀) * ψ ξ₀
  have hclose : ∀ η > 0, |(∫ ξ : ℝ, (K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ)) - (LL - LR)| ≤ 3 * η := by
    intro η hη
    obtain ⟨δ₁, hδ₁, hb₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hKψ_L.eventually (Metric.closedBall_mem_nhds LL hη))
    obtain ⟨δ₂, hδ₂, hb₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hKψ_R.eventually (Metric.closedBall_mem_nhds LR hη))
    obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.continuousAt_iff.mp hP_cont (η / 2) (half_pos hη)
    let ε := min (min (δ₀ / 2) (ξ₀ - δ₁)) (min (δ₂ - ξ₀) δ₃) / 2
    have hε_pos : 0 < ε := by
      have := sub_pos.mpr hδ₁; have := sub_pos.mpr hδ₂; positivity
    have hε_bnd : 2 * ε ≤ min (min (δ₀ / 2) (ξ₀ - δ₁)) (min (δ₂ - ξ₀) δ₃) := by dsimp [ε]; linarith
    have hε_δ₀ : ε ≤ δ₀ / 2 :=
      le_trans (by linarith) ((hε_bnd.trans (min_le_left _ _)).trans (min_le_left _ _))
    have hε_δ₁ : ε < ξ₀ - δ₁ :=
      lt_of_lt_of_le (by linarith) ((hε_bnd.trans (min_le_left _ _)).trans (min_le_right _ _))
    have hε_δ₂ : ε < δ₂ - ξ₀ :=
      lt_of_lt_of_le (by linarith) ((hε_bnd.trans (min_le_right _ _)).trans (min_le_left _ _))
    have hε_δ₃ : ε < δ₃ :=
      lt_of_lt_of_le (by linarith) ((hε_bnd.trans (min_le_right _ _)).trans (min_le_right _ _))
    let ηL : ℝ → ℝ := fun ξ ↦ Real.smoothTransition ((ξ₀ - ε / 2 - ξ) / (ε / 2))
    let ηR : ℝ → ℝ := fun ξ ↦ Real.smoothTransition ((ξ - (ξ₀ + ε / 2)) / (ε / 2))
    let χ : ℝ → ℝ := fun ξ ↦ 1 - ηL ξ - ηR ξ
    have hηL_c : ContDiff ℝ ∞ ηL :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
    have hηR_c : ContDiff ℝ ∞ ηR :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hχ_c : ContDiff ℝ ∞ χ := (contDiff_const.sub hηL_c).sub hηR_c
    have hηL0 : ∀ ξ, ξ₀ - ε / 2 ≤ ξ → ηL ξ = 0 := fun ξ _ ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hηR0 : ∀ ξ, ξ ≤ ξ₀ + ε / 2 → ηR ξ = 0 := fun ξ _ ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hχ_l0 : ∀ ξ, ξ ≤ ξ₀ - ε → χ ξ = 0 := fun ξ _ ↦ by
      dsimp only [χ, ηL]; rw [Real.smoothTransition.one_of_one_le
        ((one_le_div (half_pos hε_pos)).mpr (by linarith)), hηR0 ξ (by linarith)]; ring
    have hχ_r0 : ∀ ξ, ξ₀ + ε ≤ ξ → χ ξ = 0 := fun ξ _ ↦ by
      dsimp only [χ, ηR]; rw [hηL0 ξ (by linarith), Real.smoothTransition.one_of_one_le
        ((one_le_div (half_pos hε_pos)).mpr (by linarith))]; ring
    have hχ01 : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1 := fun ξ ↦ by
      dsimp only [χ]; rcases le_total ξ ξ₀ with _ | _
      · rw [hηR0 ξ (by linarith), sub_zero]
        exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
          sub_le_self _ (Real.smoothTransition.nonneg _)⟩
      · rw [hηL0 ξ (by linarith), sub_zero]
        exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
          sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    have hts_L : tsupport ηL ⊆ Iic (ξ₀ - ε / 2) := isClosed_Iic.closure_subset_iff.mpr
      fun x hx ↦ le_of_not_gt fun hgt ↦ hx (hηL0 x hgt.le)
    have hts_R : tsupport ηR ⊆ Ici (ξ₀ + ε / 2) := isClosed_Ici.closure_subset_iff.mpr
      fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hηR0 x hlt.le)
    have hts_χ : tsupport χ ⊆ Icc (ξ₀ - ε) (ξ₀ + ε) := isClosed_Icc.closure_subset_iff.mpr
      fun x hx ↦ ⟨le_of_not_gt fun hlt ↦ hx (hχ_l0 x hlt.le),
        le_of_not_gt fun hgt ↦ hx (hχ_r0 x hgt.le)⟩
    have hsupp_L : tsupport (ψ * ηL) ⊆ I ∩ Iio ξ₀ := fun ξ hξ' ↦
      ⟨hsupp (tsupport_mul_subset_left (f := ψ) (g := ηL) hξ'),
        (hts_L (tsupport_mul_subset_right (f := ψ) (g := ηL) hξ')).trans_lt (by linarith)⟩
    have hsupp_R : tsupport (ψ * ηR) ⊆ I ∩ Ioi ξ₀ := fun ξ hξ' ↦
      ⟨hsupp (tsupport_mul_subset_left (f := ψ) (g := ηR) hξ'),
        (by linarith : ξ₀ < ξ₀ + ε / 2).trans_le
          (hts_R (tsupport_mul_subset_right (f := ψ) (g := ηR) hξ'))⟩
    have hsupp_χ : tsupport (ψ * χ) ⊆ Icc (ξ₀ - ε) (ξ₀ + ε) :=
      (tsupport_mul_subset_right (f := ψ) (g := χ)).trans hts_χ
    let F_pair (ζ : ℝ → ℝ) : ℝ → ℝ := fun ξ ↦ (K ξ * deriv ζ ξ - g (φ ξ) * ζ ξ)
    have hInt_L := integrable_test_pairing c hI hIc hfc hg hφc hφ_mem hZ_int
      (hψ.mul hηL_c) hcpt.mul_right (hsupp_L.trans inter_subset_left)
    have hInt_R := integrable_test_pairing c hI hIc hfc hg hφc hφ_mem hZ_int
      (hψ.mul hηR_c) hcpt.mul_right (hsupp_R.trans inter_subset_left)
    have hInt_χ := integrable_test_pairing c hI hIc hfc hg hφc hφ_mem hZ_int (hψ.mul hχ_c)
      hcpt.mul_right (hsupp_χ.trans ((Icc_subset_Icc (by linarith) (by linarith)).trans hIcc₀))
    have hJ_split : ∫ ξ : ℝ, F_pair ψ ξ = ∫ ξ : ℝ, F_pair (ψ * χ) ξ := by
      have heq_sum : ψ * ηL + ψ * ηR + ψ * χ = ψ := by
        ext ξ; simp only [Pi.add_apply, Pi.mul_apply, χ]; ring
      have heq_f : ∀ ξ, F_pair ψ ξ = F_pair (ψ * ηL) ξ + F_pair (ψ * ηR) ξ +
          F_pair (ψ * χ) ξ := fun ξ ↦ by
        have hd := (((hψ.mul hηL_c).differentiable (by simp) ξ).hasDerivAt.add
          ((hψ.mul hηR_c).differentiable (by simp) ξ).hasDerivAt |>.add
          ((hψ.mul hχ_c).differentiable (by simp) ξ).hasDerivAt).deriv
        rw [show ((fun x ↦ ψ x * ηL x) + (fun x ↦ ψ x * ηR x)) + (fun x ↦ ψ x * χ x) = ψ
          from heq_sum] at hd
        change deriv ψ ξ = deriv (ψ * ηL) ξ + deriv (ψ * ηR) ξ + deriv (ψ * χ) ξ at hd
        have hval := congrFun heq_sum ξ; simp only [Pi.add_apply] at hval
        dsimp only [F_pair]; rw [hd, ← hval]; ring
      change Integrable (F_pair (ψ * ηL)) volume at hInt_L
      change Integrable (F_pair (ψ * ηR)) volume at hInt_R
      change Integrable (F_pair (ψ * χ)) volume at hInt_χ
      have h1 := integral_add (hInt_L.add hInt_R) hInt_χ; have h2 := integral_add hInt_L hInt_R
      simp only [Pi.add_apply] at h1 h2
      rw [integral_congr_ae (Eventually.of_forall heq_f), h1, h2,
        hL.2.2.2.2 (ψ * ηL) (hψ.mul hηL_c) hcpt.mul_right hsupp_L,
        hR.2.2.2.2 (ψ * ηR) (hψ.mul hηR_c) hcpt.mul_right hsupp_R, zero_add, zero_add]
    have hJ_Icc : ∫ ξ : ℝ, F_pair (ψ * χ) ξ =
        ∫ ξ in (ξ₀ - ε)..(ξ₀ + ε), F_pair (ψ * χ) ξ := by
      rw [intervalIntegral.integral_of_le (by linarith : ξ₀ - ε ≤ ξ₀ + ε),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ ξ : ℝ, ξ ≠ ξ₀ - ε)] with ξ hne
      by_cases hmem : ξ ∈ Ioc (ξ₀ - ε) (ξ₀ + ε)
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hnot : ξ ∉ tsupport (ψ * χ) := fun h ↦
          hmem ⟨lt_of_le_of_ne (hsupp_χ h).1 hne.symm, (hsupp_χ h).2⟩
        simp [F_pair, image_eq_zero_of_notMem_tsupport hnot, show deriv (ψ * χ) ξ = 0 by
          simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]
    have hIcc_ε : Icc (ξ₀ - ε) (ξ₀ + ε) ⊆ Icc (ξ₀ - δ₀ / 2) (ξ₀ + δ₀ / 2) :=
      Icc_subset_Icc (by linarith) (by linarith)
    let T1 : ℝ → ℝ := fun ξ ↦ (K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ) * χ ξ
    let T2 : ℝ → ℝ := fun ξ ↦ (K ξ * ψ ξ) * deriv χ ξ
    have hsplit_fun : F_pair (ψ * χ) = fun ξ ↦ T1 ξ + T2 ξ := by
      funext ξ; dsimp only [F_pair, T1, T2]
      rw [((hψ.differentiable (by simp) ξ).hasDerivAt.mul
        (hχ_c.differentiable (by simp) ξ).hasDerivAt).deriv]; simp only [Pi.mul_apply]; ring
    have hsub_uIcc : uIcc (ξ₀ - ε) (ξ₀ + ε) ⊆ uIcc (ξ₀ - δ₀ / 2) (ξ₀ + δ₀ / 2) := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact hIcc_ε
    have hKψ_int_ε : IntervalIntegrable (fun ξ ↦ K ξ * ψ ξ) volume (ξ₀ - ε) (ξ₀ + ε) :=
      intervalIntegrable_K_mul c hfc hφc hφ_mem hZ_int (by linarith) (hIcc_ε.trans hIcc₀)
        hψ.continuous.continuousOn
    have hT1_int : IntervalIntegrable T1 volume (ξ₀ - ε) (ξ₀ + ε) :=
      (hH_base.mono_set hsub_uIcc).mul_continuousOn hχ_c.continuous.continuousOn
    have hT2_int : IntervalIntegrable T2 volume (ξ₀ - ε) (ξ₀ + ε) :=
      hKψ_int_ε.mul_continuousOn (hχ_c.continuous_deriv (by simp)).continuousOn
    have hT1_bnd : |∫ ξ in (ξ₀ - ε)..(ξ₀ + ε), T1 ξ| ≤ η := by
      have h1 : ‖∫ ξ in (ξ₀ - ε)..(ξ₀ + ε), T1 ξ‖ ≤ ∫ ξ in (ξ₀ - ε)..(ξ₀ + ε), H ξ := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Eventually.of_forall fun ξ _ ↦ ?_) (hH_base.norm.mono_set hsub_uIcc)
        dsimp only [T1, H]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [(hχ01 ξ).1], (hχ01 ξ).2⟩)
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hH_base.norm.mono_set hsub_uIcc).mono_set (by
          rw [uIcc_of_le (by linarith : ξ₀ - ε ≤ ξ₀), uIcc_of_le (by linarith : ξ₀ - ε ≤ ξ₀ + ε)]
          exact Icc_subset_Icc le_rfl (by linarith)))
        ((hH_base.norm.mono_set hsub_uIcc).mono_set (by
          rw [uIcc_of_le (by linarith : ξ₀ ≤ ξ₀ + ε), uIcc_of_le (by linarith : ξ₀ - ε ≤ ξ₀ + ε)]
          exact Icc_subset_Icc (by linarith) le_rfl))
      have hR := hb₃ (show dist (ξ₀ + ε) ξ₀ < δ₃ by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]; exact hε_δ₃)
      have hL' := hb₃ (show dist (ξ₀ - ε) ξ₀ < δ₃ by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]; exact hε_δ₃)
      rw [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at hR hL'
      rw [intervalIntegral.integral_symm (ξ₀ - ε) ξ₀, abs_neg] at hL'
      simp only [Real.norm_eq_abs] at h1 hsp
      linarith [(abs_le.mp hR.le).2, (abs_le.mp hL'.le).2]
    have hχnn : ∀ ξ ≤ ξ₀, 0 ≤ deriv χ ξ := fun ξ hξ ↦ by
      have hev : χ =ᶠ[𝓝 ξ] fun τ ↦ 1 - ηL τ :=
        eventually_of_mem (Iio_mem_nhds (by linarith : ξ < ξ₀ + ε / 2)) fun τ hτ ↦ by
          dsimp only [χ]; rw [hηR0 τ hτ.le, sub_zero]
      rw [hev.deriv_eq]; exact Monotone.deriv_nonneg fun _ _ hxy ↦ sub_le_sub_left
        (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity)))
        1
    have hχnp : ∀ ξ, ξ₀ ≤ ξ → deriv χ ξ ≤ 0 := fun ξ hξ ↦ by
      have hev : χ =ᶠ[𝓝 ξ] fun τ ↦ 1 - ηR τ :=
        eventually_of_mem (Ioi_mem_nhds (by linarith : ξ₀ - ε / 2 < ξ)) fun τ hτ ↦ by
          dsimp only [χ]; rw [hηL0 τ hτ.le, sub_zero]
      rw [hev.deriv_eq]
      have h0 : 0 ≤ deriv (fun τ ↦ -(1 - ηR τ)) ξ := Monotone.deriv_nonneg fun _ _ hxy ↦
        neg_le_neg (sub_le_sub_left (Real.smoothTransition.monotone
          (div_le_div_of_nonneg_right (by linarith) (by positivity))) 1)
      rw [show (fun τ ↦ -(1 - ηR τ)) = -(fun τ ↦ 1 - ηR τ) from rfl, deriv.neg] at h0; linarith
    have hχintL : ∫ ξ in (ξ₀ - ε)..(ξ₀ - ε / 2), deriv χ ξ = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ξ _ ↦ (hχ_c.differentiable (by simp) ξ).hasDerivAt)
        ((hχ_c.continuous_deriv (by simp)).intervalIntegrable _ _)]
      rw [show χ (ξ₀ - ε / 2) = 1 from by dsimp [χ]; rw [hηL0 _ le_rfl, hηR0 _ (by linarith)]; ring,
        hχ_l0 _ le_rfl, sub_zero]
    have hχintR : ∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), deriv χ ξ = -1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ξ _ ↦ (hχ_c.differentiable (by simp) ξ).hasDerivAt)
        ((hχ_c.continuous_deriv (by simp)).intervalIntegrable _ _)]
      rw [hχ_r0 _ le_rfl,
        show χ (ξ₀ + ε / 2) = 1 from by dsimp [χ]; rw [hηL0 _ (by linarith), hηR0 _ le_rfl]; ring,
        zero_sub]
    have hKψ_sub : ∀ u v, ξ₀ - ε ≤ u → u ≤ v → v ≤ ξ₀ + ε →
        IntervalIntegrable (fun ξ ↦ K ξ * ψ ξ) volume u v := fun u v hu huv hv ↦
      hKψ_int_ε.mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le (by linarith : ξ₀ - ε ≤ ξ₀ + ε)]; exact Icc_subset_Icc hu hv)
    have hT2_sub : ∀ u v, ξ₀ - ε ≤ u → u ≤ v → v ≤ ξ₀ + ε →
        IntervalIntegrable T2 volume u v := fun u v hu huv hv ↦
      hT2_int.mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le (by linarith : ξ₀ - ε ≤ ξ₀ + ε)]; exact Icc_subset_Icc hu hv)
    have hT2L_bnd : |(∫ ξ in (ξ₀ - ε)..(ξ₀ - ε / 2), T2 ξ) - LL| ≤ η :=
      integral_mul_nonneg_close (by linarith) (hχ_c.continuous_deriv (by simp)).continuousOn
        (fun ξ hξ' ↦ hχnn ξ (by linarith [hξ'.2])) hχintL
        (hKψ_sub (ξ₀ - ε) (ξ₀ - ε / 2) le_rfl (by linarith) (by linarith)) fun ξ hξ' ↦ by
          have hb : dist (K ξ * ψ ξ) LL ≤ η :=
            hb₁ ⟨by linarith [hξ'.1, hε_δ₁], by linarith [hξ'.2, hε_pos]⟩
          rwa [Real.dist_eq] at hb
    have hT2M_zero : ∫ ξ in (ξ₀ - ε / 2)..(ξ₀ + ε / 2), T2 ξ = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : ξ₀ - ε / 2 ≤ ξ₀ + ε / 2),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ' ↦ ?_
      have hev : χ =ᶠ[𝓝 ξ] fun _ ↦ (1 : ℝ) := eventually_of_mem (Ioo_mem_nhds hξ'.1 hξ'.2)
        fun τ hτ ↦ by dsimp [χ]; rw [hηL0 τ hτ.1.le, hηR0 τ hτ.2.le]; ring
      simp [T2, hev.deriv_eq, deriv_const']
    have hT2R_bnd : |(∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), T2 ξ) + LR| ≤ η := by
      have h1 : |(∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), (K ξ * ψ ξ) * (-deriv χ ξ)) - LR| ≤ η :=
        integral_mul_nonneg_close (by linarith)
          ((hχ_c.continuous_deriv (by simp)).continuousOn.neg)
          (fun ξ hξ' ↦ neg_nonneg.mpr (hχnp ξ (by linarith [hξ'.1])))
          (by rw [intervalIntegral.integral_neg, hχintR, neg_neg])
          (hKψ_sub (ξ₀ + ε / 2) (ξ₀ + ε) (by linarith) (by linarith) le_rfl) fun ξ hξ' ↦ by
            have hb : dist (K ξ * ψ ξ) LR ≤ η :=
              hb₂ ⟨by linarith [hξ'.1, hε_pos], by linarith [hξ'.2, hε_δ₂]⟩
            rwa [Real.dist_eq] at hb
      have hneg : ∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), (K ξ * ψ ξ) * (-deriv χ ξ) =
          -(∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), T2 ξ) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp only [T2]; ring
      rw [hneg] at h1
      rwa [show -(∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), T2 ξ) - LR =
          -((∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), T2 ξ) + LR) by ring, abs_neg] at h1
    have hT2_sp1 := intervalIntegral.integral_add_adjacent_intervals
      (hT2_sub (ξ₀ - ε) (ξ₀ - ε / 2) le_rfl (by linarith) (by linarith))
      (hT2_sub (ξ₀ - ε / 2) (ξ₀ + ε) (by linarith) (by linarith) le_rfl)
    have hT2_sp2 := intervalIntegral.integral_add_adjacent_intervals
      (hT2_sub (ξ₀ - ε / 2) (ξ₀ + ε / 2) (by linarith) (by linarith) (by linarith))
      (hT2_sub (ξ₀ + ε / 2) (ξ₀ + ε) (by linarith) (by linarith) le_rfl)
    have htotal : ∫ ξ : ℝ, F_pair ψ ξ = (∫ ξ in (ξ₀ - ε)..(ξ₀ + ε), T1 ξ) +
        ((∫ ξ in (ξ₀ - ε)..(ξ₀ - ε / 2), T2 ξ) + (∫ ξ in (ξ₀ + ε / 2)..(ξ₀ + ε), T2 ξ)) := by
      rw [hJ_split, hJ_Icc, hsplit_fun, intervalIntegral.integral_add hT1_int hT2_int]; linarith
    rw [show (∫ ξ : ℝ, (K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ)) = ∫ ξ : ℝ, F_pair ψ ξ from rfl, htotal]
    rw [abs_le] at hT1_bnd hT2L_bnd hT2R_bnd ⊢; constructor <;> linarith
  have heq : ∫ ξ : ℝ, (K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ) = LL - LR := by
    by_contra hne
    have hpos : 0 < |(∫ ξ : ℝ, (K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ)) - (LL - LR)| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hclose (|(∫ ξ : ℝ, (K ξ * deriv ψ ξ - g (φ ξ) * ψ ξ)) - (LL - LR)| / 4)
      (by positivity)]
  convert heq using 1; dsimp only [LL, LR]; ring

/-- **Distributional gluing iff equality of left and right flux limits (`ℓL = ℓR`)**. -/
theorem isDegenerateTWSol_glue_iff {a₀ b₀ : ℝ} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξ₀ ℓL ℓR : ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hξ : ξ₀ ∈ I) (hfc : ContinuousOn f (Icc a₀ b₀)) (hg : ContinuousOn g (Icc a₀ b₀))
    (hφc : ContinuousOn φ I)
    (hL : IsDegenerateTWSol a₀ b₀ f D g c (I ∩ Iio ξ₀) φ)
    (hR : IsDegenerateTWSol a₀ b₀ f D g c (I ∩ Ioi ξ₀) φ)
    (hlimL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 ℓL))
    (hlimR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₀) (𝓝 ℓR)) :
    IsDegenerateTWSol a₀ b₀ f D g c I φ ↔ ℓL = ℓR := by
  constructor
  · intro hsol; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ₀ hξ
    let β : ContDiffBump ξ₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    have hsupp : tsupport (β : ℝ → ℝ) ⊆ I := by
      rw [β.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by dsimp [β]; linarith)).trans hball
    have h1 := integral_test_jump_of_isDegenerateTWSol_split hI hIc hξ hfc hg hφc hL hR hlimL hlimR
      β.contDiff β.hasCompactSupport hsupp
    rw [hsol.2.2.2.2 β β.contDiff β.hasCompactSupport hsupp,
      β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), mul_one] at h1
    linarith
  · intro heq
    have hae : ∀ᵐ ξ ∂volume.restrict I, DifferentiableAt ℝ φ ξ := by
      rw [ae_restrict_iff' hI.measurableSet]
      filter_upwards [(ae_restrict_iff' (hI.inter isOpen_Iio).measurableSet).mp hL.2.2.1,
        (ae_restrict_iff' (hI.inter isOpen_Ioi).measurableSet).mp hR.2.2.1,
        (by rw [ae_iff]; simp : ∀ᵐ ξ : ℝ, ξ ≠ ξ₀)] with ξ hLξ hRξ hne hξI
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hLξ ⟨hξI, hlt⟩
      · exact hRξ ⟨hξI, hgt⟩
    refine ⟨hφc, mem_Icc_of_split hI hξ hφc hL.2.1 hR.2.1, hae,
      intervalIntegrable_flux_of_split hL.2.2.2.1 hR.2.2.2.1 hlimL hlimR, fun ψ hψ hcpt hsupp ↦ ?_⟩
    rw [integral_test_jump_of_isDegenerateTWSol_split hI hIc hξ hfc hg hφc hL hR hlimL hlimR
      hψ hcpt hsupp, heq, sub_self, zero_mul]

/-- **Kirchhoff gluing iff equality of left and right flux limits (`ℓL = ℓR`)**. -/
theorem isKirchhoffTWSol_glue_iff {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ} {c : ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} {ξ₀ ℓL ℓR : ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    (hξ : ξ₀ ∈ I) (hfc : ContinuousOn f (Icc a₀ b₀)) (hD : ContinuousOn D (Icc a₀ b₀))
    (hg : ContinuousOn g (Icc a₀ b₀)) (hφc : ContinuousOn φ I)
    (hL : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Iio ξ₀) φ)
    (hR : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Ioi ξ₀) φ)
    (hlimL : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 ℓL))
    (hlimR : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₀) (𝓝 ℓR)) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I φ ↔ ℓL = ℓR := by
  have hZ_int := intervalIntegrable_flux_of_split hL.1.2.2.2.1 hR.1.2.2.2.1 hlimL hlimR
  let A := kirchhoffFlux a₀ b₀ hab D; have hA_cont := continuous_kirchhoffFlux hab hD
  have hleft_fl : ∀ x : ℝ, x ≤ ξ₀ → Icc x ξ₀ ⊆ I →
      A (φ ξ₀) - A (φ x) = ∫ ξ in x..ξ₀, D (φ ξ) * deriv φ ξ := fun x hx hsub ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · have hc := intervalIntegral.continuousOn_primitive_interval'
        (hZ_int x ξ₀ (by rw [uIcc_of_le hx]; exact hsub))
        (by rw [uIcc_of_le hx]; exact left_mem_Icc.mpr hx)
      rw [uIcc_of_le hx] at hc
      have ht_int := ((hc.continuousWithinAt (right_mem_Icc.mpr hx)).tendsto).mono_left
        (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Ioi x, isOpen_Ioi, hlt,
          fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩⟩) : 𝓝[<] ξ₀ ≤ 𝓝[Icc x ξ₀] ξ₀)
      have ht_lhs : Tendsto (fun t ↦ A (φ t) - A (φ x)) (𝓝[<] ξ₀) (𝓝 (A (φ ξ₀) - A (φ x))) :=
        ((hA_cont.continuousAt.tendsto.comp
          ((hφc.continuousAt (hI.mem_nhds hξ)).tendsto)).mono_left nhdsWithin_le_nhds).sub
          tendsto_const_nhds
      refine tendsto_nhds_unique (ht_lhs.congr' ?_) ht_int
      filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
      exact hL.2 x t fun τ hτ ↦ by
        rw [uIcc_of_le ht.1.le] at hτ; exact ⟨hsub ⟨hτ.1, hτ.2.trans ht.2.le⟩, hτ.2.trans_lt ht.2⟩
  have hright_fl : ∀ y : ℝ, ξ₀ ≤ y → Icc ξ₀ y ⊆ I →
      A (φ y) - A (φ ξ₀) = ∫ ξ in ξ₀..y, D (φ ξ) * deriv φ ξ := fun y hy hsub ↦ by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp
    · have hc := intervalIntegral.continuousOn_primitive_interval'
        (hZ_int ξ₀ y (by rw [uIcc_of_le hy]; exact hsub))
        (by rw [uIcc_of_le hy]; exact right_mem_Icc.mpr hy)
      rw [uIcc_of_le hy] at hc
      have ht_int : Tendsto (fun t ↦ ∫ ξ in t..y, D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₀)
          (𝓝 (∫ ξ in ξ₀..y, D (φ ξ) * deriv φ ξ)) := by
        have h1 := (((hc.continuousWithinAt (left_mem_Icc.mpr hy)).tendsto).mono_left
          (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Iio y, isOpen_Iio, hlt,
            fun _ ⟨h1, h2⟩ ↦ ⟨h2.le, h1.le⟩⟩) : 𝓝[>] ξ₀ ≤ 𝓝[Icc ξ₀ y] ξ₀)).mul
          (tendsto_const_nhds (x := (-1 : ℝ)))
        simpa only [mul_neg_one, ← intervalIntegral.integral_symm] using h1
      have ht_lhs : Tendsto (fun t ↦ A (φ y) - A (φ t)) (𝓝[>] ξ₀) (𝓝 (A (φ y) - A (φ ξ₀))) :=
        tendsto_const_nhds.sub ((hA_cont.continuousAt.tendsto.comp
          ((hφc.continuousAt (hI.mem_nhds hξ)).tendsto)).mono_left nhdsWithin_le_nhds)
      refine tendsto_nhds_unique (ht_lhs.congr' ?_) ht_int
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
      exact hR.2 t y fun τ hτ ↦ by
        rw [uIcc_of_le ht.2.le] at hτ; exact ⟨hsub ⟨ht.1.le.trans hτ.1, hτ.2⟩, ht.1.trans_le hτ.1⟩
  have hflux_all : ∀ x y : ℝ, uIcc x y ⊆ I →
      A (φ y) - A (φ x) = ∫ ξ in x..y, D (φ ξ) * deriv φ ξ := by
    intro x y hxy; wlog hle : x ≤ y generalizing x y
    · rw [intervalIntegral.integral_symm, ← neg_sub,
        ← this y x (uIcc_comm x y ▸ hxy) (le_of_not_ge hle), neg_sub]
    rw [uIcc_of_le hle] at hxy
    rcases lt_trichotomy y ξ₀ with hy_lt | rfl | hy_gt
    · exact hL.2 x y fun τ hτ ↦ by rw [uIcc_of_le hle] at hτ; exact ⟨hxy hτ, hτ.2.trans_lt hy_lt⟩
    · exact hleft_fl x hle hxy
    · rcases lt_trichotomy x ξ₀ with hx_lt | rfl | hx_gt
      · have hL' := hleft_fl x hx_lt.le (Icc_subset_Icc le_rfl hy_gt.le |>.trans hxy)
        have hR' := hright_fl y hy_gt.le (Icc_subset_Icc hx_lt.le le_rfl |>.trans hxy)
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hZ_int x ξ₀ (by
            rw [uIcc_of_le hx_lt.le]; exact Icc_subset_Icc le_rfl hy_gt.le |>.trans hxy))
          (hZ_int ξ₀ y (by
            rw [uIcc_of_le hy_gt.le]; exact Icc_subset_Icc hx_lt.le le_rfl |>.trans hxy))
        linarith
      · exact hright_fl y hy_gt.le hxy
      · exact hR.2 x y fun τ hτ ↦ by rw [uIcc_of_le hle] at hτ; exact ⟨hxy hτ, hx_gt.trans_le hτ.1⟩
  rw [isKirchhoffTWSol_iff, isDegenerateTWSol_glue_iff hI hIc hξ hfc hg hφc hL.1 hR.1 hlimL hlimR]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hflux_all⟩⟩

/-- **Flat constant solution**: `ξ ↦ p` at an equilibrium `g p = 0` with `p ∈ [a₀, b₀]`. -/
theorem isKirchhoffTWSol_const {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {f D g : ℝ → ℝ} {c p : ℝ}
    {I : Set ℝ} (hp : p ∈ Icc a₀ b₀) (hgp : g p = 0) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I (fun _ ↦ p) := by
  refine ⟨⟨continuousOn_const, fun _ _ ↦ hp, ae_of_all _ fun _ ↦ differentiableAt_const _,
    fun _ _ _ ↦ by simpa only [deriv_const', mul_zero] using intervalIntegrable_const,
    fun ψ hψ hcpt _ ↦ ?_⟩, fun _ _ _ ↦ by simp [deriv_const']⟩
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : ℝ); let R' := max R 0
  have hR' : tsupport ψ ⊆ Metric.closedBall 0 R' := hR.trans (Metric.closedBall_subset_closedBall
    (le_max_left R 0))
  have hRR' : -R' - 1 ≤ R' + 1 := by dsimp [R']; linarith [le_max_right R 0]
  have hψ_a : ψ (-R' - 1) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    have := mem_closedBall_zero_iff.mp (hR' h); rw [Real.norm_eq_abs, abs_le] at this; linarith
  have hψ_b : ψ (R' + 1) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    have := mem_closedBall_zero_iff.mp (hR' h); rw [Real.norm_eq_abs, abs_le] at this; linarith
  have h0 : ∫ ξ : ℝ, deriv ψ ξ = 0 := by
    have heq : ∫ ξ : ℝ, deriv ψ ξ = ∫ ξ in (-R' - 1)..(R' + 1), deriv ψ ξ := by
      rw [intervalIntegral.integral_of_le hRR', ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ Ioc (-R' - 1) (R' + 1)
      · rw [Set.indicator_of_mem hξ]
      · rw [Set.indicator_of_notMem hξ]
        have hnot : ξ ∉ tsupport ψ := fun h ↦ by
          have := mem_closedBall_zero_iff.mp (hR' h); rw [Real.norm_eq_abs, abs_le] at this
          exact hξ ⟨by linarith, by linarith⟩
        simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ ↦ (hψ.differentiable (by simp) ξ).hasDerivAt)
      ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _), hψ_b, hψ_a, sub_self]
  simp only [deriv_const', mul_zero, zero_sub, hgp, zero_mul, sub_zero, integral_const_mul, h0,
    mul_zero]

/-- **Flat constant right-tail gluing**: gluing `φ` on `I ∩ Iio ξ₀` with `φ(ξ₀⁻) = p` and
`(D(φ) φ')(ξ₀⁻) = 0` to constant `p` (`p ∈ [a₀, b₀]`, `g p = 0`) on `[ξ₀, +∞)`. -/
theorem isKirchhoffTWSol_glue_const_right {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ}
    {c p ξ₀ : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hIc : IsConnected I) (hξ : ξ₀ ∈ I)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hD : ContinuousOn D (Icc a₀ b₀))
    (hg : ContinuousOn g (Icc a₀ b₀)) (hp : p ∈ Icc a₀ b₀) (hgp : g p = 0)
    (hφ : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Iio ξ₀) φ)
    (hφ_lim : Tendsto φ (𝓝[<] ξ₀) (𝓝 p))
    (hflux_lim : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[<] ξ₀) (𝓝 0)) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I (fun ξ ↦ if ξ < ξ₀ then φ ξ else p) := by
  let φext : ℝ → ℝ := fun ξ ↦ if ξ < ξ₀ then φ ξ else p
  have hcont : ContinuousOn φext I := fun ξ hξI ↦ by
    rcases lt_trichotomy ξ ξ₀ with hlt | rfl | hgt
    · exact ((hφ.1.1.continuousAt ((hI.inter isOpen_Iio).mem_nhds ⟨hξI, hlt⟩)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hlt) fun τ hτ ↦ ite_eq_left hτ)).continuousWithinAt
    · rw [ContinuousWithinAt, hI.nhdsWithin_eq hξ]
      have h1 : Tendsto φext (𝓝[<] ξ) (𝓝 p) := hφ_lim.congr'
        (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ < ξ) ↦ by
          dsimp [φext]; rw [ite_eq_left hτ])
      have h2 : Tendsto φext (𝓝[≥] ξ) (𝓝 p) := tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : ξ ≤ τ) ↦ by
          dsimp [φext]; rw [ite_eq_right (not_lt.mpr hτ)])
      simpa only [φext, lt_irrefl, ↓reduceIte, ← nhdsLT_sup_nhdsGE] using h1.sup h2
    · exact (continuousAt_const.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt)
        fun τ hτ ↦ ite_eq_right hτ.not_gt)).continuousWithinAt
  have hL : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Iio ξ₀) φext :=
    hφ.congr_of_isOpen (hI.inter isOpen_Iio) fun τ hτ ↦ (ite_eq_left hτ.2).symm
  have hR : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Ioi ξ₀) φext :=
    (isKirchhoffTWSol_const hab hp hgp).congr_of_isOpen (hI.inter isOpen_Ioi)
      fun τ hτ ↦ (ite_eq_right hτ.2.not_gt).symm
  have hlimL : Tendsto (fun ξ ↦ D (φext ξ) * deriv φext ξ) (𝓝[<] ξ₀) (𝓝 0) :=
    hflux_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      have hev : φext =ᶠ[𝓝 τ] φ := eventually_of_mem (Iio_mem_nhds hτ) fun x hx ↦ ite_eq_left hx
      dsimp only; rw [show φext τ = φ τ from ite_eq_left hτ, hev.deriv_eq])
  have hlimR : Tendsto (fun ξ ↦ D (φext ξ) * deriv φext ξ) (𝓝[>] ξ₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      have hev : φext =ᶠ[𝓝 τ] fun _ ↦ p :=
        eventually_of_mem (Ioi_mem_nhds hτ) fun x hx ↦ ite_eq_right hx.not_gt
      dsimp only; rw [hev.deriv_eq, deriv_const', mul_zero])
  exact (isKirchhoffTWSol_glue_iff hI hIc hξ hfc hD hg hcont hL hR hlimL hlimR).mpr rfl

/-- **Flat constant left-tail gluing**: gluing constant `q` (`q ∈ [a₀, b₀]`, `g q = 0`) on
`(-∞, ξ₁]` to `φ` on `I ∩ Ioi ξ₁` with `φ(ξ₁⁺) = q` and `(D(φ) φ')(ξ₁⁺) = 0`. -/
theorem isKirchhoffTWSol_glue_const_left {a₀ b₀ : ℝ} {hab : a₀ ≤ b₀} {f D g : ℝ → ℝ}
    {c q ξ₁ : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I) (hIc : IsConnected I) (hξ : ξ₁ ∈ I)
    (hfc : ContinuousOn f (Icc a₀ b₀)) (hD : ContinuousOn D (Icc a₀ b₀))
    (hg : ContinuousOn g (Icc a₀ b₀)) (hq : q ∈ Icc a₀ b₀) (hgq : g q = 0)
    (hφ : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Ioi ξ₁) φ)
    (hφ_lim : Tendsto φ (𝓝[>] ξ₁) (𝓝 q))
    (hflux_lim : Tendsto (fun ξ ↦ D (φ ξ) * deriv φ ξ) (𝓝[>] ξ₁) (𝓝 0)) :
    IsKirchhoffTWSol a₀ b₀ hab f D g c I (fun ξ ↦ if ξ ≤ ξ₁ then q else φ ξ) := by
  let φext : ℝ → ℝ := fun ξ ↦ if ξ ≤ ξ₁ then q else φ ξ
  have hcont : ContinuousOn φext I := fun ξ hξI ↦ by
    rcases lt_trichotomy ξ ξ₁ with hlt | rfl | hgt
    · exact (continuousAt_const.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt)
        fun τ hτ ↦ ite_eq_left hτ.le)).continuousWithinAt
    · rw [ContinuousWithinAt, hI.nhdsWithin_eq hξ]
      have h1 : Tendsto φext (𝓝[≤] ξ) (𝓝 q) := tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ ≤ ξ) ↦ by
          dsimp [φext]; rw [ite_eq_left hτ])
      have h2 : Tendsto φext (𝓝[>] ξ) (𝓝 q) := hφ_lim.congr'
        (eventually_of_mem self_mem_nhdsWithin fun τ (hτ : ξ < τ) ↦ by
          dsimp [φext]; rw [ite_eq_right (not_le.mpr hτ)])
      simpa only [φext, le_rfl, ↓reduceIte, ← nhdsLE_sup_nhdsGT] using h1.sup h2
    · exact ((hφ.1.1.continuousAt ((hI.inter isOpen_Ioi).mem_nhds ⟨hξI, hgt⟩)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt) fun τ hτ ↦ ite_eq_right hτ.not_ge)).continuousWithinAt
  have hL : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Iio ξ₁) φext :=
    (isKirchhoffTWSol_const hab hq hgq).congr_of_isOpen (hI.inter isOpen_Iio)
      fun τ hτ ↦ (ite_eq_left hτ.2.le).symm
  have hR : IsKirchhoffTWSol a₀ b₀ hab f D g c (I ∩ Ioi ξ₁) φext :=
    hφ.congr_of_isOpen (hI.inter isOpen_Ioi) fun τ hτ ↦ (ite_eq_right hτ.2.not_ge).symm
  have hlimL : Tendsto (fun ξ ↦ D (φext ξ) * deriv φext ξ) (𝓝[<] ξ₁) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      have hev : φext =ᶠ[𝓝 τ] fun _ ↦ q :=
        eventually_of_mem (Iio_mem_nhds hτ) fun x hx ↦ ite_eq_left hx.le
      dsimp only; rw [hev.deriv_eq, deriv_const', mul_zero])
  have hlimR : Tendsto (fun ξ ↦ D (φext ξ) * deriv φext ξ) (𝓝[>] ξ₁) (𝓝 0) :=
    hflux_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
      have hev : φext =ᶠ[𝓝 τ] φ :=
        eventually_of_mem (Ioi_mem_nhds hτ) fun x hx ↦ ite_eq_right hx.not_ge
      dsimp only; rw [show φext τ = φ τ from ite_eq_right hτ.not_ge, hev.deriv_eq])
  exact (isKirchhoffTWSol_glue_iff hI hIc hξ hfc hD hg hcont hL hR hlimL hlimR).mpr rfl

end Gluing

/-! ### 2. Backward Quadrature (`z ↦ φ`) and Finite-Endpoint Integrability -/

section BackwardQuadrature

/-- Quadrature time coordinate `T(r) = ∫ s in (p + q) / 2..r, D s / z s`. -/
def quadratureCoord (D z : ℝ → ℝ) (p q r : ℝ) : ℝ := ∫ s in (p + q) / 2..r, D s / z s

theorem quadratureCoord_def (D z : ℝ → ℝ) (p q r : ℝ) :
    quadratureCoord D z p q r = ∫ s in (p + q) / 2..r, D s / z s := rfl

@[simp] theorem quadratureCoord_mid (D z : ℝ → ℝ) (p q : ℝ) :
    quadratureCoord D z p q ((p + q) / 2) = 0 := by simp [quadratureCoord]

/-- Open connected time domain `T(Ioo p q)` of the reconstructed profile. -/
def quadratureDomain (D z : ℝ → ℝ) (p q : ℝ) : Set ℝ := quadratureCoord D z p q '' Ioo p q

theorem quadratureDomain_def (D z : ℝ → ℝ) (p q : ℝ) :
    quadratureDomain D z p q = quadratureCoord D z p q '' Ioo p q := rfl

/-- Left `EReal` endpoint `inf T(Ioo p q)`. -/
def quadratureLeftEReal (D z : ℝ → ℝ) (p q : ℝ) : EReal := sInf ((↑) '' quadratureDomain D z p q)

theorem quadratureLeftEReal_def (D z : ℝ → ℝ) (p q : ℝ) :
    quadratureLeftEReal D z p q = sInf ((↑) '' quadratureDomain D z p q) := rfl

/-- Right `EReal` endpoint `sup T(Ioo p q)`. -/
def quadratureRightEReal (D z : ℝ → ℝ) (p q : ℝ) : EReal := sSup ((↑) '' quadratureDomain D z p q)

theorem quadratureRightEReal_def (D z : ℝ → ℝ) (p q : ℝ) :
    quadratureRightEReal D z p q = sSup ((↑) '' quadratureDomain D z p q) := rfl

/-- Reconstructed traveling-wave profile `φ = T⁻¹` on `quadratureDomain D z p q`. -/
def profileOfFlux (D z : ℝ → ℝ) (p q : ℝ) : ℝ → ℝ :=
  Function.invFunOn (quadratureCoord D z p q) (Ioo p q)

theorem profileOfFlux_def (D z : ℝ → ℝ) (p q : ℝ) :
    profileOfFlux D z p q = Function.invFunOn (quadratureCoord D z p q) (Ioo p q) := rfl

section
variable {h D g z : ℝ → ℝ} {c p q : ℝ}

private lemma continuousOn_div_flux (hD : ContinuousOn D (Icc p q))
    (hz : IsFirstOrderFluxSol h D g c p q z) : ContinuousOn (fun s ↦ D s / z s) (Ioo p q) :=
  (hD.mono Ioo_subset_Icc_self).div (hz.continuousOn.mono Ioo_subset_Icc_self)
    fun _ hr ↦ hz.ne_zero hr

theorem hasDerivAt_quadratureCoord (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hz : IsFirstOrderFluxSol h D g c p q z) {r : ℝ} (hr : r ∈ Ioo p q) :
    HasDerivAt (quadratureCoord D z p q) (D r / z r) r := by
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hc := continuousOn_div_flux hD hz
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (convex_Ioo p q |>.ordConnected.uIcc_subset hm hr)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt (Ioo_mem_nhds hr.1 hr.2))

theorem strictAntiOn_quadratureCoord (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) :
    StrictAntiOn (quadratureCoord D z p q) (Ioo p q) :=
  strictAntiOn_of_deriv_neg (convex_Ioo p q)
    (fun r hr ↦ (hasDerivAt_quadratureCoord hpq hD hz hr).continuousAt.continuousWithinAt)
    fun r hr ↦ by
      have hr' : r ∈ Ioo p q := by simpa only [interior_Ioo] using hr
      rw [(hasDerivAt_quadratureCoord hpq hD hz hr').deriv]
      exact div_neg_of_pos_of_neg (hD_pos r hr') (hz.neg hr')

theorem contDiffOn_one_quadratureCoord (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hz : IsFirstOrderFluxSol h D g c p q z) :
    ContDiffOn ℝ 1 (quadratureCoord D z p q) (Ioo p q) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr ↦
    (hasDerivAt_quadratureCoord hpq hD hz hr).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.2 ((continuousOn_div_flux hD hz).congr fun r hr ↦
      (hasDerivAt_quadratureCoord hpq hD hz hr).deriv)⟩

theorem isConnected_quadratureDomain (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hz : IsFirstOrderFluxSol h D g c p q z) : IsConnected (quadratureDomain D z p q) :=
  (isConnected_Ioo hpq).image _ fun _ hr ↦
    (hasDerivAt_quadratureCoord hpq hD hz hr).continuousAt.continuousWithinAt

theorem isOpen_quadratureDomain (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) :
    IsOpen (quadratureDomain D z p q) := by
  rw [Metric.isOpen_iff]; rintro _ ⟨r, hr, rfl⟩
  have hanti := strictAntiOn_quadratureCoord hpq hD hD_pos hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo r hr
  let a := r - δ / 2; let b := r + δ / 2
  have haI : a ∈ Ioo p q := hball (by rw [Real.ball_eq_Ioo]; dsimp [a]; constructor <;> linarith)
  have hbI : b ∈ Ioo p q := hball (by rw [Real.ball_eq_Ioo]; dsimp [b]; constructor <;> linarith)
  let T := quadratureCoord D z p q
  refine ⟨min (T a - T r) (T r - T b), lt_min (sub_pos.mpr (hanti haI hr (by dsimp [a]; linarith)))
    (sub_pos.mpr (hanti hr hbI (by dsimp [b]; linarith))), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc (by dsimp [a, b]; linarith) (ContinuousOn.neg
    (fun s hs ↦ (hasDerivAt_quadratureCoord hpq hD hz
      ((convex_Ioo p q).ordConnected.out haI hbI hs)).continuousAt.continuousWithinAt))
    (show -y ∈ Icc (-T a) (-T b) from ⟨by linarith [hy.2, min_le_left (T a - T r) (T r - T b)],
      by linarith [hy.1, min_le_right (T a - T r) (T r - T b)]⟩)
  dsimp at hsy; exact ⟨s, (convex_Ioo p q).ordConnected.out haI hbI hs, by linarith⟩

theorem zero_mem_quadratureDomain (hpq : p < q) : (0 : ℝ) ∈ quadratureDomain D z p q :=
  ⟨(p + q) / 2, ⟨by linarith, by linarith⟩, quadratureCoord_mid D z p q⟩

theorem quadratureRightEReal_lt_top_iff (hpq : p < q) :
    quadratureRightEReal D z p q < ⊤ ↔ BddAbove (quadratureDomain D z p q) := by
  constructor
  · intro hlt; have h0 : (0 : EReal) ≤ quadratureRightEReal D z p q :=
      le_sSup ⟨0, zero_mem_quadratureDomain hpq, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℝ, quadratureRightEReal D z p q = M := by
      cases h : quadratureRightEReal D z p q
      · exact False.elim (not_lt_of_ge h0 (h ▸ EReal.bot_lt_coe 0))
      · exact ⟨_, rfl⟩
      · exact False.elim (hlt.ne h)
    exact ⟨M, fun x hx ↦ EReal.coe_le_coe_iff.mp (hM ▸ le_sSup ⟨x, hx, rfl⟩)⟩
  · rintro ⟨M, hM⟩; refine lt_of_le_of_lt (sSup_le ?_) (EReal.coe_lt_top M)
    rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hM hx)

theorem bot_lt_quadratureLeftEReal_iff (hpq : p < q) :
    ⊥ < quadratureLeftEReal D z p q ↔ BddBelow (quadratureDomain D z p q) := by
  constructor
  · intro hlt; have h0 : quadratureLeftEReal D z p q ≤ (0 : EReal) :=
      sInf_le ⟨0, zero_mem_quadratureDomain hpq, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, quadratureLeftEReal D z p q = m := by
      cases h : quadratureLeftEReal D z p q
      · exact False.elim (hlt.ne' h)
      · exact ⟨_, rfl⟩
      · exact False.elim (not_lt_of_ge h0 (h ▸ EReal.coe_lt_top 0))
    exact ⟨m, fun x hx ↦ EReal.coe_le_coe_iff.mp (hm ▸ sInf_le ⟨x, hx, rfl⟩)⟩
  · rintro ⟨m, hm⟩; refine lt_of_lt_of_le (EReal.bot_lt_coe m) (le_sInf ?_)
    rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hm hx)

theorem mem_quadratureDomain_iff_ereal (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) {ξ : ℝ} :
    ξ ∈ quadratureDomain D z p q ↔
      quadratureLeftEReal D z p q < (ξ : EReal) ∧ (ξ : EReal) < quadratureRightEReal D z p q := by
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hc := isConnected_quadratureDomain hpq hD hz
  constructor
  · intro hξ; obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho ξ hξ
    have hL := hb (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
      abs_of_pos (half_pos hδ)]; linarith : ξ - δ / 2 ∈ Metric.ball ξ δ)
    have hR := hb (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hδ)]; linarith : ξ + δ / 2 ∈ Metric.ball ξ δ)
    exact ⟨(sInf_le ⟨_, hL, rfl⟩ : quadratureLeftEReal D z p q ≤ _).trans_lt
        (EReal.coe_lt_coe_iff.mpr (by linarith)),
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (le_sSup ⟨_, hR, rfl⟩)⟩
  · rintro ⟨hL, hR⟩
    have h1 : ∃ x ∈ quadratureDomain D z p q, x < ξ := by
      by_contra h; push Not at h
      exact hL.not_ge (le_sInf fun e ⟨x, hx, he⟩ ↦ he ▸ EReal.coe_le_coe_iff.mpr (h x hx))
    have h2 : ∃ y ∈ quadratureDomain D z p q, ξ < y := by
      by_contra h; push Not at h
      exact hR.not_ge (sSup_le fun e ⟨y, hy, he⟩ ↦ he ▸ EReal.coe_le_coe_iff.mpr (h y hy))
    obtain ⟨x, hx, hlt⟩ := h1; obtain ⟨y, hy, hgt⟩ := h2
    exact hc.Icc_subset hx hy ⟨hlt.le, hgt.le⟩

theorem bddAbove_quadratureDomain_iff_integrableOn (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) :
    BddAbove (quadratureDomain D z p q) ↔
      IntegrableOn (fun s ↦ D s / z s) (Ioc p ((p + q) / 2)) := by
  let m := (p + q) / 2; have hm : m ∈ Ioo p q := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hanti := strictAntiOn_quadratureCoord hpq hD hD_pos hz
  have hc := continuousOn_div_flux hD hz
  have hneg : ∀ s ∈ Ioc p m, D s / z s < 0 := fun s hs ↦
    div_neg_of_pos_of_neg (hD_pos s ⟨hs.1, hs.2.trans_lt hm.2⟩) (hz.neg ⟨hs.1, hs.2.trans_lt hm.2⟩)
  constructor
  · rintro ⟨C, hC⟩; let a : ℕ → ℝ := fun n ↦ p + (m - p) / ((n : ℝ) + 2)
    have ha_mem : ∀ n : ℕ, a n ∈ Ioo p m := fun n ↦ by
      have h1 := div_lt_self (sub_pos.mpr hm.1) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      exact ⟨lt_add_of_pos_right p (div_pos (sub_pos.mpr hm.1) (by positivity)),
        by dsimp [a]; linarith⟩
    have ha_lim : Tendsto a atTop (𝓝 p) := by
      simpa only [a, add_zero] using (tendsto_const_nhds (x := p)).add
        ((tendsto_const_nhds (x := m - p)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hfi : ∀ n : ℕ, IntegrableOn (fun s ↦ D s / z s) (Ioc (a n) m) := fun n ↦
      (hc.mono (Icc_subset_Ioo (ha_mem n).1 hm.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnorm : ∀ n : ℕ, (∫ s in Ioc (a n) m, ‖D s / z s‖) ≤ C := fun n ↦ by
      rw [← intervalIntegral.integral_of_le (ha_mem n).2.le]
      have heq : ∫ s in (a n)..m, ‖D s / z s‖ = quadratureCoord D z p q (a n) := by
        rw [quadratureCoord_def, intervalIntegral.integral_symm m (a n),
          ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_comm, uIcc_of_le (ha_mem n).2.le] at hs
          rw [Real.norm_eq_abs, abs_of_neg (hneg s ⟨(ha_mem n).1.trans_le hs.1, hs.2⟩), neg_neg]
      rw [heq]; exact hC ⟨a n, ⟨(ha_mem n).1, (ha_mem n).2.trans hm.2⟩, rfl⟩
    exact integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hfi ha_lim
      (Eventually.of_forall hnorm)
  · intro hint; refine ⟨∫ s in Ioc p m, ‖D s / z s‖, ?_⟩; rintro _ ⟨r, hr, rfl⟩
    rcases le_or_gt m r with hmr | hrm
    · exact (hanti.antitoneOn hm hr hmr).trans (by
        rw [quadratureCoord_mid]; exact integral_nonneg fun (_ : ℝ) ↦ norm_nonneg _)
    · rw [quadratureCoord_def, intervalIntegral.integral_symm r m, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le hrm.le]
      have h1 : (∫ s in Ioc r m, -(D s / z s)) = ∫ s in Ioc r m, ‖D s / z s‖ :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_neg (hneg s ⟨hr.1.trans hs.1, hs.2⟩)]
      rw [h1]; exact integral_mono_measure (Measure.restrict_mono (s := Ioc r m) (s' := Ioc p m)
        (fun s hs ↦ ⟨hr.1.trans hs.1, hs.2⟩) le_rfl) (ae_of_all _ fun _ ↦ norm_nonneg _) hint.norm

theorem bddBelow_quadratureDomain_iff_integrableOn (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) :
    BddBelow (quadratureDomain D z p q) ↔
      IntegrableOn (fun s ↦ D s / z s) (Ioc ((p + q) / 2) q) := by
  let m := (p + q) / 2; have hm : m ∈ Ioo p q := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hanti := strictAntiOn_quadratureCoord hpq hD hD_pos hz
  have hc := continuousOn_div_flux hD hz
  have hneg : ∀ s ∈ Ico m q, D s / z s < 0 := fun s hs ↦
    div_neg_of_pos_of_neg (hD_pos s ⟨hm.1.trans_le hs.1, hs.2⟩) (hz.neg ⟨hm.1.trans_le hs.1, hs.2⟩)
  constructor
  · rintro ⟨C, hC⟩; let b : ℕ → ℝ := fun n ↦ q - (q - m) / ((n : ℝ) + 2)
    have hb_mem : ∀ n : ℕ, b n ∈ Ioo m q := fun n ↦ by
      have h1 := div_lt_self (sub_pos.mpr hm.2) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      exact ⟨by dsimp [b]; linarith,
        by dsimp [b]; linarith [div_pos (sub_pos.mpr hm.2) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hb_lim : Tendsto b atTop (𝓝 q) := by
      simpa only [b, sub_zero] using (tendsto_const_nhds (x := q)).sub
        ((tendsto_const_nhds (x := q - m)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hfi : ∀ n : ℕ, IntegrableOn (fun s ↦ D s / z s) (Ioc m (b n)) := fun n ↦
      (hc.mono (Icc_subset_Ioo hm.1 (hb_mem n).2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnorm : ∀ n : ℕ, (∫ s in Ioc m (b n), ‖D s / z s‖) ≤ -C := fun n ↦ by
      rw [← intervalIntegral.integral_of_le (hb_mem n).1.le]
      have heq : ∫ s in m..(b n), ‖D s / z s‖ = -quadratureCoord D z p q (b n) := by
        rw [quadratureCoord_def, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (hb_mem n).1.le] at hs
          rw [Real.norm_eq_abs, abs_of_neg (hneg s ⟨hs.1, hs.2.trans_lt (hb_mem n).2⟩)]
      rw [heq]; linarith [hC ⟨b n, ⟨hm.1.trans (hb_mem n).1, (hb_mem n).2⟩, rfl⟩]
    exact integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hfi hb_lim
      (Eventually.of_forall hnorm)
  · intro hint; refine ⟨-∫ s in Ioc m q, ‖D s / z s‖, ?_⟩; rintro _ ⟨r, hr, rfl⟩
    rcases le_or_gt r m with hrm | hmr
    · have h0 : 0 ≤ quadratureCoord D z p q r := by
        rw [← quadratureCoord_mid D z p q]; exact hanti.antitoneOn hr hm hrm
      have hnn : 0 ≤ ∫ s in Ioc m q, ‖D s / z s‖ := integral_nonneg fun (_ : ℝ) ↦ norm_nonneg _
      linarith
    · rw [quadratureCoord_def]
      have h1 : -∫ s in m..r, D s / z s = ∫ s in Ioc m r, ‖D s / z s‖ := by
        rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hmr.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_neg (hneg s ⟨hs.1.le, hs.2.trans_lt hr.2⟩)]
      have h2 := integral_mono_measure (Measure.restrict_mono (s := Ioc m r) (s' := Ioc m q)
        (fun s hs ↦ ⟨hs.1, hs.2.trans hr.2.le⟩) le_rfl) (ae_of_all _ fun _ ↦ norm_nonneg _)
        hint.norm
      linarith

theorem profileOfFlux_mem_Ioo (D z : ℝ → ℝ) (p q : ℝ) {ξ : ℝ}
    (hξ : ξ ∈ quadratureDomain D z p q) : profileOfFlux D z p q ξ ∈ Ioo p q :=
  Function.invFunOn_mem hξ

theorem quadratureCoord_profileOfFlux (D z : ℝ → ℝ) (p q : ℝ) {ξ : ℝ}
    (hξ : ξ ∈ quadratureDomain D z p q) :
    quadratureCoord D z p q (profileOfFlux D z p q ξ) = ξ := Function.invFunOn_eq hξ

theorem profileOfFlux_quadratureCoord (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z)
    {r : ℝ} (hr : r ∈ Ioo p q) : profileOfFlux D z p q (quadratureCoord D z p q r) = r :=
  (strictAntiOn_quadratureCoord hpq hD hD_pos hz).injOn.leftInvOn_invFunOn hr

theorem continuousOn_profileOfFlux (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) :
    ContinuousOn (profileOfFlux D z p q) (quadratureDomain D z p q) :=
  continuousOn_invFunOn_of_strictAntiOn isOpen_Ioo (isOpen_quadratureDomain hpq hD hD_pos hz)
    (strictAntiOn_quadratureCoord hpq hD hD_pos hz) rfl

theorem hasDerivAt_profileOfFlux (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z)
    {ξ : ℝ} (hξ : ξ ∈ quadratureDomain D z p q) :
    HasDerivAt (profileOfFlux D z p q)
      (z (profileOfFlux D z p q ξ) / D (profileOfFlux D z p q ξ)) ξ := by
  have hd := hasDerivAt_invFunOn_of_deriv_neg isOpen_Ioo (isOpen_quadratureDomain hpq hD hD_pos hz)
    (fun r hr ↦ (hasDerivAt_quadratureCoord hpq hD hz hr).differentiableAt)
    (fun r hr ↦ by rw [(hasDerivAt_quadratureCoord hpq hD hz hr).deriv]
                   exact div_neg_of_pos_of_neg (hD_pos r hr) (hz.neg hr))
    (strictAntiOn_quadratureCoord hpq hD hD_pos hz) rfl hξ
  rw [← profileOfFlux_def] at hd
  rwa [(hasDerivAt_quadratureCoord hpq hD hz (profileOfFlux_mem_Ioo D z p q hξ)).deriv, inv_div]
    at hd

theorem deriv_profileOfFlux_neg (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z)
    {ξ : ℝ} (hξ : ξ ∈ quadratureDomain D z p q) : deriv (profileOfFlux D z p q) ξ < 0 := by
  rw [(hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ).deriv]
  exact div_neg_of_neg_of_pos (hz.neg (profileOfFlux_mem_Ioo D z p q hξ))
    (hD_pos _ (profileOfFlux_mem_Ioo D z p q hξ))

theorem mul_deriv_profileOfFlux_eq (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z)
    {ξ : ℝ} (hξ : ξ ∈ quadratureDomain D z p q) :
    D (profileOfFlux D z p q ξ) * deriv (profileOfFlux D z p q) ξ =
      z (profileOfFlux D z p q ξ) := by
  rw [(hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ).deriv]
  exact mul_div_cancel₀ _ (hD_pos _ (profileOfFlux_mem_Ioo D z p q hξ)).ne'

theorem contDiffOn_one_profileOfFlux (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) :
    ContDiffOn ℝ 1 (profileOfFlux D z p q) (quadratureDomain D z p q) := by
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen ho]
  exact ⟨fun ξ hξ ↦
    (hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.2 ((((hz.continuousOn.mono Ioo_subset_Icc_self).comp
      (continuousOn_profileOfFlux hpq hD hD_pos hz) fun _ hξ ↦ profileOfFlux_mem_Ioo D z p q hξ).div
      ((hD.mono Ioo_subset_Icc_self).comp (continuousOn_profileOfFlux hpq hD hD_pos hz)
        fun _ hξ ↦ profileOfFlux_mem_Ioo D z p q hξ)
      fun _ hξ ↦ (hD_pos _ (profileOfFlux_mem_Ioo D z p q hξ)).ne').congr
      fun ξ hξ ↦ (hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ).deriv)⟩

theorem contDiffOn_two_profileOfFlux (hpq : p < q) (hh : ContinuousOn h (Ioo p q))
    (hD1 : ContDiffOn ℝ 1 D (Ioo p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Ioo p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) :
    ContDiffOn ℝ 2 (profileOfFlux D z p q) (quadratureDomain D z p q) := by
  have hφ1 := contDiffOn_one_profileOfFlux hpq hD hD_pos hz
  have hz1 : ContDiffOn ℝ 1 z (Ioo p q) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ (hz.hasDerivAt hr).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.2 (((hh.sub continuousOn_const).sub
        (((hD.mono Ioo_subset_Icc_self).mul hg).div (hz.continuousOn.mono Ioo_subset_Icc_self)
          fun _ hr ↦ hz.ne_zero hr)).congr fun r hr ↦ (hz.hasDerivAt hr).deriv)⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen (isOpen_quadratureDomain hpq hD hD_pos hz)]
  have hmaps : MapsTo (profileOfFlux D z p q) (quadratureDomain D z p q) (Ioo p q) :=
    fun _ hξ ↦ profileOfFlux_mem_Ioo D z p q hξ
  exact ⟨hφ1.differentiableOn one_ne_zero, fun h ↦ by simp at h,
    ((hz1.comp hφ1 hmaps).div (hD1.comp hφ1 hmaps) fun _ hξ ↦
      (hD_pos _ (hmaps hξ)).ne').congr
      fun ξ hξ ↦ (hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ).deriv⟩

theorem isClassicalTWOn_profileOfFlux (hpq : p < q) (hh : ContinuousOn h (Ioo p q))
    (hD : ContinuousOn D (Icc p q)) (hg : ContinuousOn g (Ioo p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z) :
    IsClassicalTWOn p q h D g c (quadratureDomain D z p q) (profileOfFlux D z p q) := by
  let φ := profileOfFlux D z p q; let J := quadratureDomain D z p q
  have hφ_c := continuousOn_profileOfFlux hpq hD hD_pos hz
  have hZ_d : ∀ ξ ∈ J, HasDerivAt (fun τ ↦ D (φ τ) * deriv φ τ)
      (-((c - h (φ ξ)) * deriv φ ξ + g (φ ξ))) ξ := fun ξ hξ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_quadratureDomain hpq hD hD_pos hz) ξ hξ
    have hφξ := profileOfFlux_mem_Ioo D z p q hξ
    refine (((hz.hasDerivAt hφξ).comp ξ (hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ)).congr_deriv
      ?_).congr_of_eventuallyEq (eventually_of_mem (Metric.ball_mem_nhds ξ hδ)
        fun τ hτ ↦ mul_deriv_profileOfFlux_eq hpq hD hD_pos hz (hball hτ))
    rw [(hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ).deriv]
    have hz_ne := hz.ne_zero hφξ; have hD_ne := (hD_pos _ hφξ).ne'; field_simp; ring
  refine ⟨fun _ hξ ↦ Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q hξ),
    fun ξ hξ ↦ (hasDerivAt_profileOfFlux hpq hD hD_pos hz hξ).differentiableAt,
    fun x y hle hxy ↦ ?_, ae_restrict_of_forall_mem
      (isOpen_quadratureDomain hpq hD hD_pos hz).measurableSet hZ_d⟩
  have hxy' : uIcc x y ⊆ J := by rwa [uIcc_of_le hle]
  have hZ_c : ContinuousOn (fun τ ↦ D (φ τ) * deriv φ τ) (uIcc x y) :=
    ((hz.continuousOn.mono Ioo_subset_Icc_self).comp (hφ_c.mono hxy')
      fun _ hτ ↦ profileOfFlux_mem_Ioo D z p q (hxy' hτ)).congr fun τ hτ ↦ by
        rw [Function.comp_apply, mul_deriv_profileOfFlux_eq hpq hD hD_pos hz (hxy' hτ)]
  have hφ' : ContinuousOn (deriv φ) (uIcc x y) :=
    ((contDiffOn_one_profileOfFlux hpq hD hD_pos hz).continuousOn_derivWithin
      ((isOpen_quadratureDomain hpq hD hD_pos hz).uniqueDiffOn) le_rfl |>.mono hxy').congr
      fun τ hτ ↦ (derivWithin_of_isOpen
        (isOpen_quadratureDomain hpq hD hD_pos hz) (hxy' hτ)).symm
  have hR_c : ContinuousOn (fun τ ↦ -((c - h (φ τ)) * deriv φ τ + g (φ τ))) (uIcc x y) :=
    (((continuousOn_const.sub (hh.comp (hφ_c.mono hxy') fun _ hτ ↦
      profileOfFlux_mem_Ioo D z p q (hxy' hτ))).mul hφ').add
      (hg.comp (hφ_c.mono hxy') fun _ hτ ↦ profileOfFlux_mem_Ioo D z p q (hxy' hτ))).neg
  exact hZ_c.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
    (fun t ht ↦ hZ_d t (hxy (Ioo_subset_Icc_self (by simpa [hle] using ht.1))))
    hR_c.intervalIntegrable

theorem isKirchhoffTWSol_profileOfFlux (hpq : p < q) {f : ℝ → ℝ}
    (hf : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ) (hfc : ContinuousOn f (Icc p q))
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) :
    IsKirchhoffTWSol p q hpq.le f D g c (quadratureDomain D z p q) (profileOfFlux D z p q) := by
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  refine isKirchhoffTWSol_of_isClassicalTWOn hpq.le ho (isConnected_quadratureDomain hpq hD hz)
    hf hfc hh hD hg (isClassicalTWOn_profileOfFlux hpq (hh.mono Ioo_subset_Icc_self) hD
      (hg.mono Ioo_subset_Icc_self) hD_pos hz) fun x y hxy ↦ ?_
  exact (((contDiffOn_one_profileOfFlux hpq hD hD_pos hz).continuousOn_derivWithin ho.uniqueDiffOn
    le_rfl |>.mono hxy).congr fun τ hτ ↦
      (derivWithin_of_isOpen ho (hxy hτ)).symm).intervalIntegrable

theorem tendsto_profileOfFlux_nhdsLT_of_bddAbove (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hba : BddAbove (quadratureDomain D z p q)) :
    Tendsto (profileOfFlux D z p q) (𝓝[<] (sSup (quadratureDomain D z p q))) (𝓝 p) := by
  let T := quadratureCoord D z p q; let J := quadratureDomain D z p q
  have hanti := strictAntiOn_quadratureCoord hpq hD hD_pos hz
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hc := isConnected_quadratureDomain hpq hD hz
  have hlt_sup : ∀ {ξ}, ξ ∈ J → ξ < sSup J := fun hξ ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho _ hξ
    exact (lt_add_of_pos_right _ (half_pos hδ)).trans_le (le_csSup hba (hb (by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)))
  rw [Metric.tendsto_nhds]; intro ε hε
  let r₀ := min ((p + q) / 2) (p + ε / 2)
  have hr₀ : r₀ ∈ Ioo p q := ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩
  refine eventually_of_mem (Ioo_mem_nhdsLT (hlt_sup ⟨r₀, hr₀, rfl⟩)) fun ξ hξ ↦ ?_
  obtain ⟨y, hy, hgt⟩ := (lt_isLUB_iff (isLUB_csSup hc.nonempty hba)).mp hξ.2
  have hξJ : ξ ∈ J := hc.Icc_subset ⟨r₀, hr₀, rfl⟩ hy ⟨hξ.1.le, hgt.le⟩
  have hφξ := profileOfFlux_mem_Ioo D z p q hξJ
  have hlt_r₀ : profileOfFlux D z p q ξ < r₀ := by
    by_contra hge; push Not at hge
    exact hξ.1.not_ge ((quadratureCoord_profileOfFlux D z p q hξJ) ▸ hanti.antitoneOn hr₀ hφξ hge)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hφξ.1], by linarith [min_le_right ((p + q) / 2) (p + ε / 2)]⟩

theorem tendsto_profileOfFlux_nhdsGT_of_bddBelow (hpq : p < q) (hD : ContinuousOn D (Icc p q))
    (hD_pos : ∀ r ∈ Ioo p q, 0 < D r) (hz : IsFirstOrderFluxSol h D g c p q z)
    (hbb : BddBelow (quadratureDomain D z p q)) :
    Tendsto (profileOfFlux D z p q) (𝓝[>] (sInf (quadratureDomain D z p q))) (𝓝 q) := by
  let T := quadratureCoord D z p q; let J := quadratureDomain D z p q
  have hanti := strictAntiOn_quadratureCoord hpq hD hD_pos hz
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hc := isConnected_quadratureDomain hpq hD hz
  have hlt_inf : ∀ {ξ}, ξ ∈ J → sInf J < ξ := fun hξ ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho _ hξ
    exact (csInf_le hbb (hb (by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩))).trans_lt
      (sub_lt_self _ (half_pos hδ))
  rw [Metric.tendsto_nhds]; intro ε hε
  let r₀ := max ((p + q) / 2) (q - ε / 2)
  have hr₀ : r₀ ∈ Ioo p q := ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
  refine eventually_of_mem (Ioo_mem_nhdsGT (hlt_inf ⟨r₀, hr₀, rfl⟩)) fun ξ hξ ↦ ?_
  obtain ⟨y, hy, hlt⟩ := (isGLB_lt_iff (isGLB_csInf hc.nonempty hbb)).mp hξ.1
  have hξJ : ξ ∈ J := hc.Icc_subset hy ⟨r₀, hr₀, rfl⟩ ⟨hlt.le, hξ.2.le⟩
  have hφξ := profileOfFlux_mem_Ioo D z p q hξJ
  have hr₀_lt : r₀ < profileOfFlux D z p q ξ := by
    by_contra hle; push Not at hle
    exact hξ.2.not_ge ((quadratureCoord_profileOfFlux D z p q hξJ) ▸ hanti.antitoneOn hφξ hr₀ hle)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right ((p + q) / 2) (q - ε / 2)], by linarith [hφξ.2]⟩

/-- **Right-tail constant extension of the quadrature profile** when `∫_p^m D/z < ∞`, `z p = 0`,
and `g p = 0`. -/
theorem isKirchhoffTWSol_profileOfFlux_extendRight (hpq : p < q) {f : ℝ → ℝ}
    (hf : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ) (hfc : ContinuousOn f (Icc p q))
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hzp : z p = 0) (hgp : g p = 0)
    (hba : BddAbove (quadratureDomain D z p q)) :
    let ξp := sSup (quadratureDomain D z p q)
    let Iext := {ξ : ℝ | quadratureLeftEReal D z p q < (ξ : EReal)}
    IsKirchhoffTWSol p q hpq.le f D g c Iext
      (fun ξ ↦ if ξ < ξp then profileOfFlux D z p q ξ else p) := by
  intro ξp Iext
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hc := isConnected_quadratureDomain hpq hD hz
  have hlt := (quadratureRightEReal_lt_top_iff hpq).mpr hba
  have h0 : (0 : EReal) ≤ quadratureRightEReal D z p q :=
    le_sSup ⟨0, zero_mem_quadratureDomain hpq, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, quadratureRightEReal D z p q = M := by
    cases h : quadratureRightEReal D z p q
    · exact False.elim (not_lt_of_ge h0 (h ▸ EReal.bot_lt_coe 0))
    · exact ⟨_, rfl⟩
    · exact False.elim (hlt.ne h)
  have hMeq : M = ξp := le_antisymm
    (EReal.coe_le_coe_iff.mp (hM ▸ sSup_le fun e ⟨x, hx, he⟩ ↦
      he ▸ EReal.coe_le_coe_iff.mpr (le_csSup hba hx)))
    (csSup_le hc.nonempty fun x hx ↦ EReal.coe_le_coe_iff.mp (hM ▸ le_sSup ⟨x, hx, rfl⟩))
  have hR_eq : quadratureRightEReal D z p q = (ξp : EReal) := by rw [hM, hMeq]
  have hJ_eq : Iext ∩ Iio ξp = quadratureDomain D z p q := by
    ext ξ; simp only [Iext, mem_inter_iff, mem_ofPred_eq, mem_Iio,
      mem_quadratureDomain_iff_ereal hpq hD hD_pos hz, hR_eq, EReal.coe_lt_coe_iff]
  have h0_mem : (0 : ℝ) ∈ quadratureDomain D z p q :=
    zero_mem_quadratureDomain (D := D) (z := z) hpq
  have hL0 := ((mem_quadratureDomain_iff_ereal hpq hD hD_pos hz).mp h0_mem).1
  have h0_lt_ξp : 0 < ξp := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho 0 h0_mem
    exact (half_pos hδ).trans_le (le_csSup hba (hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)))
  have hIext_eq : (Iext = univ) ∨ ∃ a : ℝ, Iext = Ioi a := by
    cases hL : quadratureLeftEReal D z p q with
    | bot => exact Or.inl (by ext ξ; simp [Iext, hL, EReal.bot_lt_coe])
    | coe a => exact Or.inr ⟨a, by ext ξ; simp [Iext, hL, EReal.coe_lt_coe_iff]⟩
    | top => exact False.elim ((hL ▸ hL0).not_ge le_top)
  have hIext_open : IsOpen Iext := by
    rcases hIext_eq with h | ⟨a, h⟩ <;> [exact h ▸ isOpen_univ; exact h ▸ isOpen_Ioi]
  have hIext_conn : IsConnected Iext := by
    rcases hIext_eq with h | ⟨a, h⟩ <;> [exact h ▸ isConnected_univ; exact h ▸ isConnected_Ioi]
  have hφ' : IsKirchhoffTWSol p q hpq.le f D g c (Iext ∩ Iio ξp) (profileOfFlux D z p q) := by
    rw [hJ_eq]; exact isKirchhoffTWSol_profileOfFlux hpq hf hfc hh hD hg hD_pos hz
  have hφ_lim := tendsto_profileOfFlux_nhdsLT_of_bddAbove hpq hD hD_pos hz hba
  have hmem_Ioo : ∀ {ξ}, ξ ∈ Ioo 0 ξp → ξ ∈ quadratureDomain D z p q := fun hξ ↦ by
    obtain ⟨z₀, hz₀, hgt⟩ := (lt_isLUB_iff (isLUB_csSup hc.nonempty hba)).mp hξ.2
    exact hc.Icc_subset h0_mem hz₀ ⟨hξ.1.le, hgt.le⟩
  have hflux_lim : Tendsto (fun ξ ↦ D (profileOfFlux D z p q ξ) *
      deriv (profileOfFlux D z p q) ξ) (𝓝[<] ξp) (𝓝 0) := by
    rw [← hzp]
    refine ((hz.continuousOn.continuousWithinAt (left_mem_Icc.mpr hpq.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hφ_lim, eventually_of_mem (Ioo_mem_nhdsLT h0_lt_ξp)
        fun ξ hξ ↦ Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q (hmem_Ioo hξ))⟩)).congr' ?_
    exact eventually_of_mem (Ioo_mem_nhdsLT h0_lt_ξp) fun ξ hξ ↦
      (mul_deriv_profileOfFlux_eq hpq hD hD_pos hz (hmem_Ioo hξ)).symm
  exact isKirchhoffTWSol_glue_const_right hIext_open hIext_conn
    (hL0.trans (EReal.coe_lt_coe_iff.mpr h0_lt_ξp)) hfc hD hg (left_mem_Icc.mpr hpq.le) hgp hφ'
    hφ_lim hflux_lim

/-- **Left-tail constant extension of the quadrature profile** when `∫_m^q (-D/z) < ∞`, `z q = 0`,
and `g q = 0`. -/
theorem isKirchhoffTWSol_profileOfFlux_extendLeft (hpq : p < q) {f : ℝ → ℝ}
    (hf : ∀ ρ ∈ Icc p q, HasDerivWithinAt f (h ρ) (Icc p q) ρ) (hfc : ContinuousOn f (Icc p q))
    (hh : ContinuousOn h (Icc p q)) (hD : ContinuousOn D (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hD_pos : ∀ r ∈ Ioo p q, 0 < D r)
    (hz : IsFirstOrderFluxSol h D g c p q z) (hzq : z q = 0) (hgq : g q = 0)
    (hbb : BddBelow (quadratureDomain D z p q)) :
    let ξq := sInf (quadratureDomain D z p q)
    let Iext := {ξ : ℝ | (ξ : EReal) < quadratureRightEReal D z p q}
    IsKirchhoffTWSol p q hpq.le f D g c Iext
      (fun ξ ↦ if ξ ≤ ξq then q else profileOfFlux D z p q ξ) := by
  intro ξq Iext
  have ho := isOpen_quadratureDomain hpq hD hD_pos hz
  have hc := isConnected_quadratureDomain hpq hD hz
  have hlt := (bot_lt_quadratureLeftEReal_iff hpq).mpr hbb
  have h0 : quadratureLeftEReal D z p q ≤ (0 : EReal) :=
    sInf_le ⟨0, zero_mem_quadratureDomain hpq, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, quadratureLeftEReal D z p q = m := by
    cases h : quadratureLeftEReal D z p q
    · exact False.elim (hlt.ne' h)
    · exact ⟨_, rfl⟩
    · exact False.elim (not_lt_of_ge h0 (h ▸ EReal.coe_lt_top 0))
  have hmeq : m = ξq := le_antisymm
    (le_csInf hc.nonempty fun x hx ↦ EReal.coe_le_coe_iff.mp (hm ▸ sInf_le ⟨x, hx, rfl⟩))
    (EReal.coe_le_coe_iff.mp (hm ▸ le_sInf fun e ⟨x, hx, he⟩ ↦
      he ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbb hx)))
  have hL_eq : quadratureLeftEReal D z p q = (ξq : EReal) := by rw [hm, hmeq]
  have hJ_eq : Iext ∩ Ioi ξq = quadratureDomain D z p q := by
    ext ξ; simp only [Iext, mem_inter_iff, mem_ofPred_eq, mem_Ioi,
      mem_quadratureDomain_iff_ereal hpq hD hD_pos hz, hL_eq, EReal.coe_lt_coe_iff, and_comm]
  have h0_mem : (0 : ℝ) ∈ quadratureDomain D z p q :=
    zero_mem_quadratureDomain (D := D) (z := z) hpq
  have hR0 := ((mem_quadratureDomain_iff_ereal hpq hD hD_pos hz).mp h0_mem).2
  have hξq_lt_0 : ξq < 0 := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho 0 h0_mem
    exact (csInf_le hbb (hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith :
        -(δ / 2) ∈ Metric.ball 0 δ))).trans_lt (by linarith)
  have hIext_eq : (Iext = univ) ∨ ∃ b : ℝ, Iext = Iio b := by
    cases hR : quadratureRightEReal D z p q with
    | bot => exact False.elim ((hR ▸ hR0).not_ge bot_le)
    | coe b => exact Or.inr ⟨b, by ext ξ; simp [Iext, hR, EReal.coe_lt_coe_iff]⟩
    | top => exact Or.inl (by ext ξ; simp [Iext, hR, EReal.coe_lt_top])
  have hIext_open : IsOpen Iext := by
    rcases hIext_eq with h | ⟨b, h⟩ <;> [exact h ▸ isOpen_univ; exact h ▸ isOpen_Iio]
  have hIext_conn : IsConnected Iext := by
    rcases hIext_eq with h | ⟨b, h⟩ <;> [exact h ▸ isConnected_univ; exact h ▸ isConnected_Iio]
  have hφ' : IsKirchhoffTWSol p q hpq.le f D g c (Iext ∩ Ioi ξq) (profileOfFlux D z p q) := by
    rw [hJ_eq]; exact isKirchhoffTWSol_profileOfFlux hpq hf hfc hh hD hg hD_pos hz
  have hφ_lim := tendsto_profileOfFlux_nhdsGT_of_bddBelow hpq hD hD_pos hz hbb
  have hmem_Ioo : ∀ {ξ}, ξ ∈ Ioo ξq 0 → ξ ∈ quadratureDomain D z p q := fun hξ ↦ by
    obtain ⟨z₀, hz₀, hlt⟩ := (isGLB_lt_iff (isGLB_csInf hc.nonempty hbb)).mp hξ.1
    exact hc.Icc_subset hz₀ h0_mem ⟨hlt.le, hξ.2.le⟩
  have hflux_lim : Tendsto (fun ξ ↦ D (profileOfFlux D z p q ξ) *
      deriv (profileOfFlux D z p q) ξ) (𝓝[>] ξq) (𝓝 0) := by
    rw [← hzq]
    refine ((hz.continuousOn.continuousWithinAt (right_mem_Icc.mpr hpq.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hφ_lim, eventually_of_mem (Ioo_mem_nhdsGT hξq_lt_0)
        fun ξ hξ ↦ Ioo_subset_Icc_self (profileOfFlux_mem_Ioo D z p q (hmem_Ioo hξ))⟩)).congr' ?_
    exact eventually_of_mem (Ioo_mem_nhdsGT hξq_lt_0) fun ξ hξ ↦
      (mul_deriv_profileOfFlux_eq hpq hD hD_pos hz (hmem_Ioo hξ)).symm
  exact isKirchhoffTWSol_glue_const_left hIext_open hIext_conn
    ((EReal.coe_lt_coe_iff.mpr hξq_lt_0).trans hR0) hfc hD hg (right_mem_Icc.mpr hpq.le) hgq hφ'
    hφ_lim hflux_lim

end

end BackwardQuadrature

end ODE

end
