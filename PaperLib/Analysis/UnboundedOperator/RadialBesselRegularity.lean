/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.RadialBessel
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Elliptic Regularity for Adjoints of Minimal Radial Bessel Operators

Du Bois–Reymond elliptic regularity for the minimal radial Bessel operator
`h_0(σ) f(r) = -f''(r) - r⁻¹ f'(r) + (σ / r²) f(r)` on `L²((0, ∞), r dr; ℂ)` for real coupling
`σ : ℝ`: every weak deficiency vector in `ker((radialBesselPreOp σ)† - z I)` is represented almost
everywhere by a `C^2((0, ∞); ℂ)` classical solution of the radial Bessel ODE, and conversely.

## Main declarations

* `MeasureTheory.deficiencySubspace_radialBesselPreOp_iff`: du Bois–Reymond elliptic regularity
  characterization of `ker((radialBesselPreOp σ)† - z I)` as `C^2((0, ∞); ℂ)` classical ODE
  solutions in `L²((0, ∞), r dr; ℂ)`.

## References

* Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, R. G. G.
  Amorin, *Quantum motion of a point particle in the presence of the Aharonov--Bohm potential in
  curved space*, arXiv:1502.07151 (2015) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace LinearPMap Topology Real

namespace MeasureTheory

private abbrev ioiOpen : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩

private noncomputable abbrev ambientToLpRadial :
    𝓓(ioiOpen, ℂ) → Lp ℂ 2 radialWeightMeasure :=
  TestFunction.ambientToLp ℂ 2 radialWeightMeasure

private lemma coeFn_ambientToLpRadial (φ : 𝓓(ioiOpen, ℂ)) :
    (ambientToLpRadial φ : ℝ → ℂ) =ᵐ[radialWeightMeasure] φ :=
  TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := radialWeightMeasure) φ

private lemma inner_ambientToLp_left (χ : 𝓓(ioiOpen, ℂ)) (u : Lp ℂ 2 radialWeightMeasure) :
    ⟪ambientToLpRadial χ, u⟫_ℂ =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (χ r) * u r) := by
  rw [inner_radialWeightMeasure_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_radialWeightMeasure_iff.mp (coeFn_ambientToLpRadial χ)] with r hr
  rw [hr]

private lemma radialTest_exists_Ioo (φ : 𝓓(ioiOpen, ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport φ ⊆ Ioo a b := by
  have hc : IsCompact (tsupport φ) := φ.hasCompactSupport
  rcases eq_empty_or_nonempty (tsupport φ) with he | hne
  · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [he]⟩
  · obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hc.exists_isMinOn hne continuousOn_id
    obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := hc.exists_isMaxOn hne continuousOn_id
    have ha₀_pos : 0 < a₀ := φ.tsupport_subset ha₀_mem
    refine ⟨a₀ / 2, b₀ + 1, half_pos ha₀_pos, ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
    · linarith [show a₀ ≤ b₀ from ha₀_min hb₀_mem]
    · linarith [show a₀ ≤ r from ha₀_min hr]
    · linarith [show r ≤ b₀ from hb₀_max hr]

private lemma radialTest_eq_zero_of_notMem {φ : 𝓓(ioiOpen, ℂ)} {a b r : ℝ}
    (hs : tsupport φ ⊆ Ioo a b) (hr : r ∉ Ioo a b) : φ r = 0 ∧ deriv φ r = 0 := by
  have hrn : r ∉ tsupport φ := fun h ↦ hr (hs h)
  have hev : (φ : ℝ → ℂ) =ᶠ[𝓝 r] fun _ ↦ (0 : ℂ) :=
    notMem_tsupport_iff_eventuallyEq.mp hrn
  exact ⟨hev.eq_of_nhds, hev.deriv_eq.trans (deriv_const r 0)⟩

private lemma setIntegral_Ioi_eq_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ∀ r : ℝ, r ∉ Ioo a b → f r = 0) :
    ∫ r in Ioi (0 : ℝ), f r = ∫ r in a..b, f r := by
  rw [intervalIntegral.integral_of_le hab.le]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
    hf r fun h ↦ hr (ha.trans h.1)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun r hr ↦
      hf r fun h ↦ hr ⟨h.1, h.2.le⟩).symm

private lemma contDiff_testDeriv (φ : 𝓓(ioiOpen, ℂ)) : ContDiff ℝ ∞ (deriv φ) := by
  have heq : deriv φ = fun r : ℝ ↦ fderiv ℝ φ r 1 := by
    ext r; rw [fderiv_eq_smul_deriv, one_smul]
  rw [heq]
  exact ((φ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)

private lemma tsupport_radialBesselDiffExpr_subset (σ : ℝ) (φ : 𝓓(ioiOpen, ℂ)) :
    tsupport (radialBesselDiffExpr σ φ) ⊆ tsupport φ := by
  intro r hr
  by_contra hr_not
  have h0 : (φ : ℝ → ℂ) =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp hr_not
  have h1 : deriv φ =ᶠ[𝓝 r] 0 := h0.deriv.trans (by simp)
  have h2 : deriv (deriv φ) =ᶠ[𝓝 r] 0 := h1.deriv.trans (by simp)
  have hev : radialBesselDiffExpr σ φ =ᶠ[𝓝 r] 0 := by
    filter_upwards [h0, h1, h2] with s hs0 hs1 hs2
    simp only [radialBesselDiffExpr_apply, hs0, hs1, hs2, Pi.zero_apply, neg_zero, mul_zero,
      sub_zero, add_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hr

private lemma intervalIntegral_deriv_mul_integral {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo a b) {w : ℝ → ℂ}
    (hw : IntegrableOn w (Icc a b) volume) :
    ∫ r in a..b, (ψ r : ℂ) * w r =
      -∫ r in a..b, ((deriv ψ r : ℝ) : ℂ) * ∫ s in a..r, w s := by
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hψs h).2]
  have hw_Ioc : IntegrableOn w (Ioc a b) volume := hw.mono_set Ioc_subset_Icc_self
  have hψ_eq : ∀ r ∈ Ioc a b, -(ψ r : ℂ) =
      ∫ t in Ioc a b, if r < t then ((deriv ψ t : ℝ) : ℂ) else 0 := fun r hr ↦ by
    have hftc : ∫ t in r..b, ((deriv ψ t : ℝ) : ℂ) = (ψ b : ℂ) - (ψ r : ℂ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (ψ t : ℂ))
        (fun t _ ↦ ?_) ?_
      · exact (hψ.differentiable (by simp) t).hasDerivAt.ofReal_comp
      · exact (Complex.continuous_ofReal.comp (hψ.continuous_deriv (by simp))).intervalIntegrable
          r b
    rw [hψb, Complex.ofReal_zero, zero_sub] at hftc
    rw [← hftc, intervalIntegral.integral_of_le hr.2]
    have hset : Ioc r b = Ioc a b ∩ Ioi r := by
      ext t
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hr.1.trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩⟩
    rw [hset, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp [indicator_apply, mem_Ioi]
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let F : ℝ → ℝ → ℂ := fun r t ↦ if r < t then ((deriv ψ t : ℝ) : ℂ) * w r else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hm1 : Continuous fun p : ℝ × ℝ ↦ ((deriv ψ p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((hψ.continuous_deriv (by simp)).comp continuous_snd)
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1) (μ.prod μ) :=
      hw_Ioc.aestronglyMeasurable.comp_fst
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ((deriv ψ p.2 : ℝ) : ℂ) * w p.1) (μ.prod μ) :=
      hm1.aestronglyMeasurable.mul hm2
    have hopen : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet
    have heq : Function.uncurry F =
        {p : ℝ × ℝ | p.1 < p.2}.indicator
          (fun p ↦ ((deriv ψ p.2 : ℝ) : ℂ) * w p.1) := by
      ext ⟨r, t⟩; simp [F, indicator_apply]
    rw [heq]
    exact hm.indicator hopen
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ.continuous_deriv (by simp)).continuousOn
  have hdom : Integrable (fun p : ℝ × ℝ ↦ max C 0 * ‖w p.1‖) (μ.prod μ) := by
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    exact (hw_Ioc.norm.const_mul (max C 0)).comp_fst μ
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hdom.mono' hF_meas ?_
    have hmem : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioc a b ∧ p.2 ∈ Ioc a b := by
      change ∀ᵐ p ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))), _
      rw [Measure.prod_restrict]
      exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ hp
    filter_upwards [hmem] with ⟨r, t⟩ ⟨_, ht⟩
    dsimp only [Function.uncurry, F]
    split_ifs with hrt
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((hC t (Ioc_subset_Icc_self ht)).trans (le_max_left C 0))
        (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hstep1 : -∫ r in a..b, (ψ r : ℂ) * w r =
      ∫ r in Ioc a b, ∫ t in Ioc a b, F r t := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [← neg_mul, hψ_eq r hr, ← MeasureTheory.integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [F]
    split_ifs <;> simp
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hstep2 : ∫ t in Ioc a b, ∫ r in Ioc a b, F r t =
      ∫ t in a..b, ((deriv ψ t : ℝ) : ℂ) * ∫ s in a..t, w s := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have heqf : (fun r ↦ F r t) = fun r ↦ ((deriv ψ t : ℝ) : ℂ) * (Iio t).indicator w r := by
      ext r; simp [F, indicator_apply]
    rw [heqf, MeasureTheory.integral_const_mul]
    congr 1
    rw [setIntegral_indicator measurableSet_Iio]
    have hset : Ioc a b ∩ Iio t = Ioo a t := by
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans ht.2⟩, h2⟩⟩
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
  rw [← neg_neg (∫ r in a..b, (ψ r : ℂ) * w r), hstep1, hswap, hstep2]

private lemma contDiff_real_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (deriv ψ) := by
  have heq : deriv ψ = fun r : ℝ ↦ fderiv ℝ ψ r 1 := by
    ext r; rw [fderiv_eq_smul_deriv, one_smul]
  rw [heq]
  exact (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma ae_eq_affine_of_integral_deriv_deriv_mul_eq_zero {a b : ℝ} (hab : a < b)
    {F : ℝ → ℂ} (hF : LocallyIntegrableOn F (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ r : ℝ, deriv (deriv ψ) r • F r = 0) :
    ∃ c₀ c₁ : ℂ, F =ᵐ[volume.restrict (Ioo a b)] fun r : ℝ ↦ c₀ + (r : ℂ) * c₁ := by
  have hint : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      Integrable fun r : ℝ ↦ g r • F r := fun g hg hgc hgs ↦
    TestFunction.integrable_smul (Ω := ⟨Ioo a b, isOpen_Ioo⟩) ⟨g, hg, hgc, hgs⟩ hF
  let β : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hrOut : β.rOut = (b - a) / 4 := rfl
  let ρ : ℝ → ℝ := β.normed volume
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Ioo a b := by
    change tsupport (β.normed volume) ⊆ Ioo a b
    rw [β.tsupport_normed_eq, hrOut, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  have hρint : ∫ r : ℝ, ρ r = 1 := β.integral_normed
  have hdρ : ContDiff ℝ ∞ (deriv ρ) := contDiff_real_deriv hρ
  have hdρs : tsupport (deriv ρ) ⊆ Ioo a b := tsupport_deriv_subset.trans hρs
  have hdρc : HasCompactSupport (deriv ρ) :=
    hρc.of_isClosed_subset (isClosed_tsupport _) tsupport_deriv_subset
  have hibp : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo a b →
      ∫ r : ℝ, deriv χ r = 0 ∧ ∫ r : ℝ, r * deriv χ r = -∫ r : ℝ, χ r := fun χ hχ hχs ↦ by
    have hχa : χ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hχs h).1]
    have hχb : χ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hχs h).2]
    have hcsd : tsupport (deriv χ) ⊆ Ioo a b := tsupport_deriv_subset.trans hχs
    have h0 : ∫ r : ℝ, deriv χ r = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun r hr ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hr ⟨(hcsd h).1, (hcsd h).2.le⟩,
        ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ (hχ.differentiable (by simp) r).hasDerivAt)
          ((hχ.continuous_deriv (by simp)).intervalIntegrable a b),
        hχa, hχb, sub_zero]
    have h1 : ∫ r : ℝ, r * deriv χ r = -∫ r : ℝ, χ r := by
      have hset1 : ∫ r : ℝ, r * deriv χ r = ∫ r in a..b, r * deriv χ r := by
        rw [intervalIntegral.integral_of_le hab.le]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
        have hrn : r ∉ tsupport χ := fun h ↦ hr ⟨(hχs h).1, (hχs h).2.le⟩
        have hdn : deriv χ r = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hrn).deriv_eq.trans (deriv_const r 0)
        simp [hdn]
      have hset2 : ∫ r : ℝ, χ r = ∫ r in a..b, χ r := by
        rw [intervalIntegral.integral_of_le hab.le]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun r hr ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hr ⟨(hχs h).1, (hχs h).2.le⟩).symm
      have hftc : ∫ r in a..b, (1 * χ r + r * deriv χ r) = b * χ b - a * χ a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ (hasDerivAt_id r).mul (hχ.differentiable (by simp) r).hasDerivAt)
          ((continuous_const.mul hχ.continuous).add
            (continuous_id.mul (hχ.continuous_deriv (by simp))) |>.intervalIntegrable a b)
      simp only [one_mul, hχa, hχb, mul_zero, sub_zero] at hftc
      rw [intervalIntegral.integral_add (f := χ) (g := fun r ↦ r * deriv χ r)
        (hχ.continuous.intervalIntegrable a b)
        ((continuous_id.mul (hχ.continuous_deriv (by simp))).intervalIntegrable a b)] at hftc
      rw [hset1, hset2]
      linarith
    exact ⟨h0, h1⟩
  obtain ⟨hdρ_int0, hdρ_int1⟩ := hibp ρ hρ hρs
  rw [hρint] at hdρ_int1
  let m₁ : ℝ := ∫ s : ℝ, s * ρ s
  let ρ₀ : ℝ → ℝ := fun r ↦ ρ r + m₁ * deriv ρ r
  let ρ₁ : ℝ → ℝ := fun r ↦ -deriv ρ r
  have hρ₀ : ContDiff ℝ ∞ ρ₀ := hρ.add (contDiff_const.mul hdρ)
  have hρ₁ : ContDiff ℝ ∞ ρ₁ := hdρ.neg
  have hρ₀s : tsupport ρ₀ ⊆ Ioo a b :=
    (tsupport_add _ _).trans (union_subset hρs (tsupport_mul_subset_right.trans hdρs))
  have hρ₁s : tsupport ρ₁ ⊆ Ioo a b := by
    change tsupport (-deriv ρ) ⊆ Ioo a b
    rwa [tsupport_neg]
  have hρ₀c : HasCompactSupport ρ₀ := hρc.add (hdρc.mul_left)
  have hρ₁c : HasCompactSupport ρ₁ := hdρc.neg
  have hρ_int : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hmr_int : Integrable fun r : ℝ ↦ r * ρ r :=
    (continuous_id.mul hρ.continuous).integrable_of_hasCompactSupport hρc.mul_left
  have hdr_int : Integrable (deriv ρ) := hdρ.continuous.integrable_of_hasCompactSupport hdρc
  have hmdr_int : Integrable fun r : ℝ ↦ r * deriv ρ r :=
    (continuous_id.mul hdρ.continuous).integrable_of_hasCompactSupport hdρc.mul_left
  have hρ₀_int0 : ∫ r : ℝ, ρ₀ r = 1 := by
    change ∫ r : ℝ, (ρ r + m₁ * deriv ρ r) = 1
    rw [integral_add hρ_int (hdr_int.const_mul m₁), integral_const_mul, hρint, hdρ_int0,
      mul_zero, add_zero]
  have hρ₀_int1 : ∫ r : ℝ, r * ρ₀ r = 0 := by
    have heq : (fun r : ℝ ↦ r * ρ₀ r) = fun r ↦ r * ρ r + m₁ * (r * deriv ρ r) := by
      ext r; simp only [ρ₀]; ring
    rw [heq, integral_add hmr_int (hmdr_int.const_mul m₁), integral_const_mul, hdρ_int1]
    simp [m₁]
  have hρ₁_int0 : ∫ r : ℝ, ρ₁ r = 0 := by
    change ∫ r : ℝ, (-deriv ρ r) = 0
    rw [integral_neg, hdρ_int0, neg_zero]
  have hρ₁_int1 : ∫ r : ℝ, r * ρ₁ r = 1 := by
    have heq : (fun r : ℝ ↦ r * ρ₁ r) = fun r ↦ -(r * deriv ρ r) := by
      ext r; simp only [ρ₁]; ring
    rw [heq, integral_neg, hdρ_int1, neg_neg]
  let c₀ : ℂ := ∫ r : ℝ, ρ₀ r • F r
  let c₁ : ℂ := ∫ r : ℝ, ρ₁ r • F r
  have key : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
      ∫ r : ℝ, η r • (F r - (c₀ + (r : ℂ) * c₁)) = 0 := fun η hη hηc hηs ↦ by
    let α₀ : ℝ := ∫ r : ℝ, η r
    let α₁ : ℝ := ∫ r : ℝ, r * η r
    let φ : ℝ → ℝ := fun r ↦ η r - α₀ * ρ₀ r - α₁ * ρ₁ r
    have hφ : ContDiff ℝ ∞ φ := (hη.sub (contDiff_const.mul hρ₀)).sub (contDiff_const.mul hρ₁)
    have hφs : tsupport φ ⊆ Ioo a b :=
      (tsupport_sub _ _).trans (union_subset
        ((tsupport_sub _ _).trans (union_subset hηs (tsupport_mul_subset_right.trans hρ₀s)))
        (tsupport_mul_subset_right.trans hρ₁s))
    have hη_int : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
    have hrη_int : Integrable fun r : ℝ ↦ r * η r :=
      (continuous_id.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
    have hρ₀_int : Integrable ρ₀ := hρ₀.continuous.integrable_of_hasCompactSupport hρ₀c
    have hρ₁_int : Integrable ρ₁ := hρ₁.continuous.integrable_of_hasCompactSupport hρ₁c
    have hrρ₀_int : Integrable fun r : ℝ ↦ r * ρ₀ r :=
      (continuous_id.mul hρ₀.continuous).integrable_of_hasCompactSupport hρ₀c.mul_left
    have hrρ₁_int : Integrable fun r : ℝ ↦ r * ρ₁ r :=
      (continuous_id.mul hρ₁.continuous).integrable_of_hasCompactSupport hρ₁c.mul_left
    have hφ_int0 : ∫ r : ℝ, φ r = 0 := by
      change ∫ r : ℝ, (η r - α₀ * ρ₀ r - α₁ * ρ₁ r) = 0
      rw [integral_sub (f := fun r ↦ η r - α₀ * ρ₀ r) (g := fun r ↦ α₁ * ρ₁ r)
          (hη_int.sub (hρ₀_int.const_mul α₀)) (hρ₁_int.const_mul α₁),
        integral_sub (f := η) (g := fun r ↦ α₀ * ρ₀ r) hη_int (hρ₀_int.const_mul α₀),
        integral_const_mul, integral_const_mul, hρ₀_int0, hρ₁_int0]
      simp [α₀]
    have hφ_int1 : ∫ r : ℝ, r * φ r = 0 := by
      have heq : (fun r : ℝ ↦ r * φ r) = fun r ↦ r * η r - α₀ * (r * ρ₀ r) - α₁ * (r * ρ₁ r) := by
        ext r; simp only [φ]; ring
      rw [heq, integral_sub (f := fun r ↦ r * η r - α₀ * (r * ρ₀ r)) (g := fun r ↦ α₁ * (r * ρ₁ r))
          (hrη_int.sub (hrρ₀_int.const_mul α₀)) (hrρ₁_int.const_mul α₁),
        integral_sub (f := fun r ↦ r * η r) (g := fun r ↦ α₀ * (r * ρ₀ r))
          hrη_int (hrρ₀_int.const_mul α₀),
        integral_const_mul, integral_const_mul, hρ₀_int1, hρ₁_int1]
      simp [α₁]
    obtain ⟨χ, hχ, hχs, hχd⟩ := hφ.exists_contDiff_deriv_eq_of_integral_eq_zero hφs hφ_int0
    have hχ_int : ∫ r : ℝ, χ r = 0 := by
      have h1 := (hibp χ hχ hχs).2
      rw [hχd, hφ_int1] at h1
      linarith
    obtain ⟨ψ, hψ, hψs, hψd⟩ := hχ.exists_contDiff_deriv_eq_of_integral_eq_zero hχs hχ_int
    have hψd2 : deriv (deriv ψ) = φ := by rw [hψd, hχd]
    have h0 := h ψ hψ hψs
    rw [hψd2] at h0
    have hsub_eq : (fun r : ℝ ↦ φ r • F r) =
        fun r ↦ η r • F r - (α₀ • (ρ₀ r • F r) + α₁ • (ρ₁ r • F r)) := by
      ext r; simp only [φ]; module
    have hIη := hint η hη hηc hηs
    have hI0 := (hint ρ₀ hρ₀ hρ₀c hρ₀s).smul α₀
    have hI1 := (hint ρ₁ hρ₁ hρ₁c hρ₁s).smul α₁
    rw [hsub_eq, integral_sub (f := fun r ↦ η r • F r)
        (g := fun r ↦ α₀ • (ρ₀ r • F r) + α₁ • (ρ₁ r • F r)) hIη (hI0.add hI1),
      integral_add (f := fun r ↦ α₀ • (ρ₀ r • F r)) (g := fun r ↦ α₁ • (ρ₁ r • F r)) hI0 hI1,
      MeasureTheory.integral_smul, MeasureTheory.integral_smul, sub_eq_zero] at h0
    have ha0 : ∫ r : ℝ, η r • c₀ = α₀ • c₀ := _root_.integral_smul_const η c₀
    have ha1 : ∫ r : ℝ, η r • ((r : ℂ) * c₁) = α₁ • c₁ := by
      have heq : (fun r : ℝ ↦ η r • ((r : ℂ) * c₁)) = fun r ↦ (r * η r) • c₁ := by
        ext r; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [heq, _root_.integral_smul_const]
    have hconst : Integrable fun r : ℝ ↦ η r • (c₀ + (r : ℂ) * c₁) := by
      have heq : (fun r : ℝ ↦ η r • (c₀ + (r : ℂ) * c₁)) =
          fun r ↦ η r • c₀ + (r * η r) • c₁ := by
        ext r; rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [heq]
      exact (hη_int.smul_const c₀).add (hrη_int.smul_const c₁)
    have hint_split : ∫ r : ℝ, η r • (c₀ + (r : ℂ) * c₁) = α₀ • c₀ + α₁ • c₁ := by
      have heq : (fun r : ℝ ↦ η r • (c₀ + (r : ℂ) * c₁)) =
          fun r ↦ η r • c₀ + η r • ((r : ℂ) * c₁) := funext fun r ↦ smul_add _ _ _
      rw [heq, integral_add (hη_int.smul_const c₀) ((hrη_int.smul_const c₁).congr (by
        filter_upwards with r; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring)),
        ha0, ha1]
    have hsmul_sub : (fun r : ℝ ↦ η r • (F r - (c₀ + (r : ℂ) * c₁))) =
        fun r ↦ η r • F r - η r • (c₀ + (r : ℂ) * c₁) := funext fun r ↦ smul_sub _ _ _
    rw [hsmul_sub, integral_sub hIη hconst, hint_split, h0, sub_self]
  have hloc_aff : LocallyIntegrableOn (fun r : ℝ ↦ c₀ + (r : ℂ) * c₁) (Ioo a b) :=
    (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn.locallyIntegrableOn
      measurableSet_Ioo
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.sub hloc_aff) key
  refine ⟨c₀, c₁, ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hae] with r hr
  exact sub_eq_zero.mp hr

private lemma deficiencySubspace_radialBesselPreOp_on_Ioo (σ : ℝ) (z : ℂ)
    {u : Lp ℂ 2 radialWeightMeasure} (hu : u ∈ (radialBesselPreOp σ).deficiencySubspace z)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ f₀ : ℝ → ℂ, ContDiffOn ℝ 2 f₀ (Ioo a b) ∧
      (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] f₀ ∧
      ∀ r ∈ Ioo a b, radialBesselDiffExpr σ f₀ r = z * f₀ r := by
  have hsub_pos : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hr ↦ ha.trans_le hr.1
  have hmul_int : IntegrableOn (fun r : ℝ ↦ (r : ℂ) * u r) (Icc a b) volume :=
    (locallyIntegrableOn_mul_radialWeightMeasure u).integrableOn_compact_subset
      hsub_pos isCompact_Icc
  have hinv_cont : ContinuousOn (fun r : ℝ ↦ (r : ℂ)⁻¹) (Icc a b) :=
    Complex.continuous_ofReal.continuousOn.inv₀
      fun r hr ↦ Complex.ofReal_ne_zero.mpr (ha.trans_le hr.1).ne'
  have hu_int : IntegrableOn (u : ℝ → ℂ) (Icc a b) volume := by
    have hmul : IntegrableOn (fun r : ℝ ↦ (r : ℂ)⁻¹ * ((r : ℂ) * u r)) (Icc a b) volume := by
      refine hmul_int.bdd_mul (c := a⁻¹) (hinv_cont.aestronglyMeasurable measurableSet_Icc) ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ ?_
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (ha.trans_le hr.1).le]
      exact inv_anti₀ ha hr.1
    refine hmul.congr_fun (fun r hr ↦ ?_) measurableSet_Icc
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hr.1).ne'
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
  let w : ℝ → ℂ := fun r ↦ ((σ : ℂ) / (r : ℂ) - z * (r : ℂ)) * u r
  have hw_int : IntegrableOn w (Icc a b) volume := by
    let q : ℝ → ℂ := fun r ↦ (σ : ℂ) * ((r : ℂ)⁻¹) ^ 2 - z
    have hq_cont : ContinuousOn q (Icc a b) :=
      (continuousOn_const.mul (hinv_cont.pow 2)).sub continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
    have hmul : IntegrableOn (fun r : ℝ ↦ q r * ((r : ℂ) * u r)) (Icc a b) volume :=
      hmul_int.bdd_mul (c := max C 0) (hq_cont.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ (hC r hr).trans (le_max_left C 0))
    refine hmul.congr_fun (fun r hr ↦ ?_) measurableSet_Icc
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hr.1).ne'
    dsimp only [w, q]; rw [inv_pow]; field_simp [hr0]
  let V : ℝ → ℂ := fun r ↦ ∫ s in a..r, u s
  let W₁ : ℝ → ℂ := fun r ↦ ∫ s in a..r, w s
  let W₂ : ℝ → ℂ := fun r ↦ ∫ s in a..r, W₁ s
  have hV_cont : ContinuousOn V (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hab.le])
  have hW₁_cont : ContinuousOn W₁ (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hab.le])
  have hW₂_cont : ContinuousOn W₂ (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval
      (hW₁_cont.integrableOn_Icc.mono_set (uIcc_of_le hab.le).subset)
  have hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ r : ℝ, deriv (deriv ψ) r • ((r : ℂ) * u r - V r - W₂ r) = 0 := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hψs.trans Ioo_subset_Icc_self)
    let φ : 𝓓(ioiOpen, ℂ) :=
      ⟨fun r ↦ (ψ r : ℂ), Complex.ofRealCLM.contDiff.comp hψ, hψc.comp_left Complex.ofReal_zero,
        (closure_mono fun r hr ↦ by simpa using hr).trans (hψs.trans fun _ hr ↦ ha.trans hr.1)⟩
    have hφ_dom : ambientToLpRadial φ ∈ (radialBesselPreOp σ).domain :=
      (radialBesselPreOp_domain σ).symm ▸ (mem_radialBesselPreOpDomain_iff _).mpr ⟨φ, rfl⟩
    have horth : ⟪(radialBesselPreOp σ).smulSub (starRingEnd ℂ z)
        ⟨ambientToLpRadial φ, hφ_dom⟩, u⟫_ℂ = 0 := by
      rw [LinearPMap.deficiencySubspace_def] at hu
      exact (Submodule.mem_orthogonal _ u).mp hu _ (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    rw [LinearPMap.smulSub_apply, inner_sub_left, inner_smul_left, Complex.conj_conj,
      sub_eq_zero] at horth
    have hφd1 : ∀ r : ℝ, deriv φ r = ((deriv ψ r : ℝ) : ℂ) := fun r ↦ by
      change deriv (fun t : ℝ ↦ (ψ t : ℂ)) r = ((deriv ψ r : ℝ) : ℂ)
      exact (hψ.differentiable (by simp) r).hasDerivAt.ofReal_comp.deriv
    have hφd2 : ∀ r : ℝ, deriv (deriv φ) r = ((deriv (deriv ψ) r : ℝ) : ℂ) := fun r ↦ by
      have heq : deriv φ = fun t : ℝ ↦ ((deriv ψ t : ℝ) : ℂ) := funext hφd1
      rw [heq]
      exact ((contDiff_real_deriv hψ).differentiable (by simp) r).hasDerivAt.ofReal_comp.deriv
    have hφ_supp : tsupport φ ⊆ Ioo a b :=
      (closure_mono (show Function.support (φ : ℝ → ℂ) ⊆ Function.support ψ from fun r hr h0 ↦
        hr (by change (ψ r : ℂ) = 0; rw [h0, Complex.ofReal_zero]))).trans hψs
    have hlhs_eq : z * ⟪ambientToLpRadial φ, u⟫_ℂ =
        ∫ r in a..b, (r : ℂ) * (starRingEnd ℂ (φ r) * (z * u r)) := by
      rw [inner_ambientToLp_left, ← MeasureTheory.integral_const_mul]
      have hz0 : ∀ r : ℝ, r ∉ Ioo a b →
          z * ((r : ℂ) * (starRingEnd ℂ (φ r) * u r)) = 0 := fun r hr ↦ by
        have h0 : φ r = 0 := (radialTest_eq_zero_of_notMem hφ_supp hr).1
        rw [h0, map_zero, zero_mul, mul_zero, mul_zero]
      rw [setIntegral_Ioi_eq_intervalIntegral ha hab hz0]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    have hrhs_eq : ⟪radialBesselPreOp σ ⟨ambientToLpRadial φ, hφ_dom⟩, u⟫_ℂ =
        ∫ r in a..b, (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * u r) := by
      rw [inner_radialWeightMeasure_eq]
      have hae : ((radialBesselPreOp σ ⟨ambientToLpRadial φ, hφ_dom⟩ :
          Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
          radialBesselDiffExpr σ φ :=
        ae_radialWeightMeasure_iff.mp (radialBesselPreOp_apply_ae σ φ hφ_dom)
      have hcongr : ∫ r in Ioi (0 : ℝ),
            (r : ℂ) * (starRingEnd ℂ ((radialBesselPreOp σ ⟨ambientToLpRadial φ, hφ_dom⟩ :
              Lp ℂ 2 radialWeightMeasure) r) * u r) =
          ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * u r) :=
        integral_congr_ae (hae.mono fun r hr ↦ by dsimp only; rw [hr])
      rw [hcongr]
      refine setIntegral_Ioi_eq_intervalIntegral ha hab fun r hr ↦ ?_
      have h0 : radialBesselDiffExpr σ φ r = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hr (hφ_supp (tsupport_radialBesselDiffExpr_subset σ φ h))
      rw [h0, map_zero, zero_mul, mul_zero]
    rw [hlhs_eq, hrhs_eq] at horth
    have hbdd_int : ∀ {g : ℝ → ℝ} {h : ℝ → ℂ}, Continuous g →
        IntegrableOn h (Icc a b) volume →
        IntervalIntegrable (fun r ↦ (g r : ℂ) * h r) volume a b := fun {g h} hg hh ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (Complex.continuous_ofReal.comp hg).continuousOn
      have hbi : IntegrableOn (fun r : ℝ ↦ (g r : ℂ) * h r) (Icc a b) volume :=
        hh.bdd_mul (c := max C 0) (Complex.continuous_ofReal.comp hg).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
            (hC r hr).trans (le_max_left C 0))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
        (hbi.mono_set Ioc_subset_Icc_self)
    have ht1 : IntervalIntegrable (fun r : ℝ ↦ ((deriv (deriv ψ) r : ℝ) : ℂ) * ((r : ℂ) * u r))
        volume a b := hbdd_int ((contDiff_real_deriv hψ).continuous_deriv (by simp)) hmul_int
    have ht2 : IntervalIntegrable (fun r : ℝ ↦ ((deriv ψ r : ℝ) : ℂ) * u r) volume a b :=
      hbdd_int (hψ.continuous_deriv (by simp)) hu_int
    have ht3 : IntervalIntegrable (fun r : ℝ ↦ (ψ r : ℂ) * w r) volume a b :=
      hbdd_int hψ.continuous hw_int
    have hL_int : IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (φ r) * (z * u r)))
        volume a b := by
      refine (intervalIntegrable_congr (μ := volume) (a := a) (b := b) fun r _ ↦ ?_).mp
        (hbdd_int hψ.continuous (hmul_int.const_mul z))
      change (ψ r : ℂ) * (z * ((r : ℂ) * u r)) = (r : ℂ) * (starRingEnd ℂ (ψ r : ℂ) * (z * u r))
      rw [Complex.conj_ofReal]; ring
    have hD_eq : EqOn (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (φ r) * (z * u r)) -
          (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * u r))
        (fun r : ℝ ↦ ((deriv (deriv ψ) r : ℝ) : ℂ) * ((r : ℂ) * u r) +
          ((deriv ψ r : ℝ) : ℂ) * u r - (ψ r : ℂ) * w r) (uIcc a b) := fun r hr ↦ by
      rw [uIcc_of_le hab.le] at hr
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hr.1).ne'
      have hφr : φ r = (ψ r : ℂ) := rfl
      dsimp only
      rw [radialBesselDiffExpr_apply, hφr, hφd1, hφd2]
      simp only [map_add, map_sub, map_neg, map_mul, map_div₀, map_inv₀, Complex.conj_ofReal,
        map_pow]
      dsimp only [w]; field_simp [hr0]; ring
    have hR_int : IntervalIntegrable
        (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * u r)) volume a b := by
      refine (intervalIntegrable_congr (μ := volume) (a := a) (b := b) fun r hr ↦ ?_).mp
        (hL_int.sub ((ht1.add ht2).sub ht3))
      have h := hD_eq (uIoc_subset_uIcc hr)
      dsimp only [Pi.sub_apply, Pi.add_apply] at h ⊢
      rw [← h, sub_sub_cancel]
    have hdiff0 : ∫ r in a..b, (((deriv (deriv ψ) r : ℝ) : ℂ) * ((r : ℂ) * u r) +
        ((deriv ψ r : ℝ) : ℂ) * u r - (ψ r : ℂ) * w r) = 0 := by
      rw [← intervalIntegral.integral_congr hD_eq,
        intervalIntegral.integral_sub hL_int hR_int, horth, sub_self]
    have hI1 : ∫ r in a..b, ((deriv ψ r : ℝ) : ℂ) * u r =
        -∫ r in a..b, ((deriv (deriv ψ) r : ℝ) : ℂ) * V r :=
      intervalIntegral_deriv_mul_integral hab (contDiff_real_deriv hψ)
        (tsupport_deriv_subset.trans hψs) hu_int
    have hI2 : ∫ r in a..b, (ψ r : ℂ) * w r =
        ∫ r in a..b, ((deriv (deriv ψ) r : ℝ) : ℂ) * W₂ r := by
      rw [intervalIntegral_deriv_mul_integral hab hψ hψs hw_int,
        intervalIntegral_deriv_mul_integral hab (contDiff_real_deriv hψ)
          (tsupport_deriv_subset.trans hψs) hW₁_cont.integrableOn_Icc,
        neg_neg]
    have htV : IntervalIntegrable (fun r : ℝ ↦ ((deriv (deriv ψ) r : ℝ) : ℂ) * V r) volume a b :=
      hbdd_int ((contDiff_real_deriv hψ).continuous_deriv (by simp)) hV_cont.integrableOn_Icc
    have htW : IntervalIntegrable (fun r : ℝ ↦ ((deriv (deriv ψ) r : ℝ) : ℂ) * W₂ r) volume a b :=
      hbdd_int ((contDiff_real_deriv hψ).continuous_deriv (by simp)) hW₂_cont.integrableOn_Icc
    rw [intervalIntegral.integral_sub (ht1.add ht2) ht3,
      intervalIntegral.integral_add ht1 ht2, hI1, hI2] at hdiff0
    have hcomb : ∫ r in a..b,
        ((deriv (deriv ψ) r : ℝ) : ℂ) * ((r : ℂ) * u r - V r - W₂ r) = 0 := by
      have heq : (fun r : ℝ ↦ ((deriv (deriv ψ) r : ℝ) : ℂ) * ((r : ℂ) * u r - V r - W₂ r)) =
          fun r ↦ ((deriv (deriv ψ) r : ℝ) : ℂ) * ((r : ℂ) * u r) -
            ((deriv (deriv ψ) r : ℝ) : ℂ) * V r - ((deriv (deriv ψ) r : ℝ) : ℂ) * W₂ r := by
        ext r; ring
      rw [heq, intervalIntegral.integral_sub (ht1.sub htV) htW,
        intervalIntegral.integral_sub ht1 htV]
      simpa only [sub_eq_add_neg] using hdiff0
    rw [intervalIntegral.integral_of_le hab.le] at hcomb
    have hsmul : (fun r : ℝ ↦ ((deriv (deriv ψ) r : ℝ) : ℂ) * ((r : ℂ) * u r - V r - W₂ r)) =
        fun r : ℝ ↦ deriv (deriv ψ) r • ((r : ℂ) * u r - V r - W₂ r) := by
      ext r; rw [Complex.real_smul]
    rw [hsmul] at hcomb
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun r hr ↦ ?_, hcomb]
    have hd2_supp : tsupport (deriv (deriv ψ)) ⊆ Ioo a b :=
      tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hψs)
    have h0 : deriv (deriv ψ) r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hr ⟨(hd2_supp h).1, (hd2_supp h).2.le⟩
    simp [h0]
  have hF_loc : LocallyIntegrableOn (fun r : ℝ ↦ (r : ℂ) * u r - V r - W₂ r) (Ioo a b) := by
    have hF_Icc : IntegrableOn (fun r : ℝ ↦ (r : ℂ) * u r - V r - W₂ r) (Icc a b) volume :=
      (hmul_int.sub hV_cont.integrableOn_Icc).sub hW₂_cont.integrableOn_Icc
    exact fun x hx ↦ ⟨Icc a b, nhdsWithin_le_nhds (Icc_mem_nhds hx.1 hx.2), hF_Icc⟩
  obtain ⟨c₀, c₁, hF_ae⟩ := ae_eq_affine_of_integral_deriv_deriv_mul_eq_zero hab hF_loc hweak
  let f₀ : ℝ → ℂ := fun r ↦ (r : ℂ)⁻¹ * (V r + W₂ r + c₀) + c₁
  let w₀ : ℝ → ℂ := fun r ↦ ((σ : ℂ) / (r : ℂ) - z * (r : ℂ)) * f₀ r
  have hf₀_cont : ContinuousOn f₀ (Icc a b) :=
    (hinv_cont.mul ((hV_cont.add hW₂_cont).add continuousOn_const)).add continuousOn_const
  have hw₀_cont : ContinuousOn w₀ (Icc a b) := by
    have hcongr : EqOn w₀ (fun r : ℝ ↦ ((σ : ℂ) * (r : ℂ)⁻¹ - z * (r : ℂ)) * f₀ r) (Icc a b) :=
      fun r _ ↦ by dsimp only [w₀]; rw [div_eq_mul_inv]
    exact (((continuousOn_const.mul hinv_cont).sub
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).mul hf₀_cont).congr hcongr
  have hu_ae_Ioo : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] f₀ := by
    filter_upwards [hF_ae, ae_restrict_mem measurableSet_Ioo] with r hr hmem
    have hFeq : (r : ℂ) * u r - V r - W₂ r = c₀ + (r : ℂ) * c₁ := hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans hmem.1).ne'
    dsimp only [f₀]
    calc u r = (r : ℂ)⁻¹ * ((r : ℂ) * u r) := by rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
      _ = (r : ℂ)⁻¹ * (V r + W₂ r + c₀ + (r : ℂ) * c₁) := by
          congr 1; linear_combination hFeq
      _ = (r : ℂ)⁻¹ * (V r + W₂ r + c₀) + c₁ := by field_simp [hr0]
  have hu_ae_Icc : (u : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)] f₀ := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hw_ae_Icc : w =ᵐ[volume.restrict (Icc a b)] w₀ := by
    filter_upwards [hu_ae_Icc] with r hr
    dsimp only [w, w₀]; rw [hr]
  have hV_eq : ∀ s ∈ Icc a b, V s = ∫ t in a..s, f₀ t := fun s hs ↦ by
    dsimp only [V]
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
    exact setIntegral_congr_ae measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hu_ae_Icc))
  have hW₁_eq : ∀ s ∈ Icc a b, W₁ s = ∫ t in a..s, w₀ t := fun s hs ↦ by
    dsimp only [W₁]
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
    exact setIntegral_congr_ae measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hw_ae_Icc))
  have hf₀_d1 : ∀ r ∈ Ioo a b, HasDerivAt f₀ ((r : ℂ)⁻¹ * (c₁ + W₁ r)) r := fun r hr ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans hr.1).ne'
    have hV_ev : V =ᶠ[𝓝 r] fun s ↦ ∫ t in a..s, f₀ t := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hV_eq s (Ioo_subset_Icc_self hs)
    have hV_d : HasDerivAt V (f₀ r) r := by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((hf₀_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ((hf₀_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hf₀_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))).congr_of_eventuallyEq hV_ev
    have hW₂_d : HasDerivAt W₂ (W₁ r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hW₁_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ((hW₁_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hW₁_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hinv_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((r : ℂ) ^ 2)⁻¹) r :=
      ((hasDerivAt_id r).ofReal_comp.inv hr0).congr_deriv
        (by simp only [Complex.ofReal_one, id_eq]; ring)
    have hsum_d : HasDerivAt (fun s ↦ V s + W₂ s + c₀) (f₀ r + W₁ r) r :=
      ((hV_d.add hW₂_d).add_const c₀)
    have hf₀_d := (hinv_d.mul hsum_d).add_const c₁
    refine hf₀_d.congr_deriv ?_
    have hrel : V r + W₂ r + c₀ = (r : ℂ) * (f₀ r - c₁) := by
      dsimp only [f₀]; field_simp [hr0]; ring
    rw [hrel]; field_simp [hr0]; ring
  have hf₀_d2 : ∀ r ∈ Ioo a b,
      HasDerivAt (deriv f₀) (-(r : ℂ)⁻¹ * deriv f₀ r + ((σ : ℂ) / (r : ℂ) ^ 2 - z) * f₀ r)
        r := fun r hr ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans hr.1).ne'
    have hW₁_ev : W₁ =ᶠ[𝓝 r] fun s ↦ ∫ t in a..s, w₀ t := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hW₁_eq s (Ioo_subset_Icc_self hs)
    have hW₁_d : HasDerivAt W₁ (w₀ r) r := by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((hw₀_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ((hw₀_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hw₀_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))).congr_of_eventuallyEq hW₁_ev
    have hinv_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((r : ℂ) ^ 2)⁻¹) r :=
      ((hasDerivAt_id r).ofReal_comp.inv hr0).congr_deriv
        (by simp only [Complex.ofReal_one, id_eq]; ring)
    have hd_ev : deriv f₀ =ᶠ[𝓝 r] fun s ↦ (s : ℂ)⁻¹ * (c₁ + W₁ s) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact (hf₀_d1 s hs).deriv
    have hprod := (hinv_d.mul (hW₁_d.const_add c₁)).congr_of_eventuallyEq hd_ev
    refine hprod.congr_deriv ?_
    have hd_val : c₁ + W₁ r = (r : ℂ) * deriv f₀ r := by
      rw [(hf₀_d1 r hr).deriv]; field_simp [hr0]
    rw [hd_val]
    dsimp only [w₀]; field_simp [hr0]
  have hf₀_cd2 : ContDiffOn ℝ 2 f₀ (Ioo a b) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr ↦ (hf₀_d1 r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr ↦ (hf₀_d2 r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have hd2_eq : EqOn (deriv (deriv f₀))
        (fun r : ℝ ↦ -(r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * (c₁ + W₁ r)) +
          ((σ : ℂ) * ((r : ℂ)⁻¹) ^ 2 - z) * f₀ r) (Ioo a b) := fun r hr ↦ by
      rw [(hf₀_d2 r hr).deriv, (hf₀_d1 r hr).deriv]
      dsimp only
      rw [inv_pow, div_eq_mul_inv]
    refine ContinuousOn.congr ?_ hd2_eq
    exact (((hinv_cont.mono Ioo_subset_Icc_self).neg.mul
      ((hinv_cont.mono Ioo_subset_Icc_self).mul
        (continuousOn_const.add (hW₁_cont.mono Ioo_subset_Icc_self)))).add
      (((continuousOn_const.mul ((hinv_cont.mono Ioo_subset_Icc_self).pow 2)).sub
        continuousOn_const).mul (hf₀_cont.mono Ioo_subset_Icc_self)))
  refine ⟨f₀, hf₀_cd2, hu_ae_Ioo, fun r hr ↦ ?_⟩
  rw [radialBesselDiffExpr_apply, (hf₀_d2 r hr).deriv]
  ring

/-- **Elliptic regularity characterization of deficiency subspaces**: a function
`u ∈ L²((0, ∞), r dr; ℂ)` lies in `ker((radialBesselPreOp σ)† - z I)` iff `u` agrees almost
everywhere with a `C^2((0, ∞), ℂ)` classical solution of `-f'' - r⁻¹ f' + (σ / r²) f = z f`. -/
theorem deficiencySubspace_radialBesselPreOp_iff (σ : ℝ) (z : ℂ)
    (u : Lp ℂ 2 radialWeightMeasure) :
    u ∈ (radialBesselPreOp σ).deficiencySubspace z ↔
      ∃ f : ℝ → ℂ, ContDiffOn ℝ 2 f (Ioi (0 : ℝ)) ∧
        (u : ℝ → ℂ) =ᵐ[radialWeightMeasure] f ∧
        ∀ r : ℝ, 0 < r → radialBesselDiffExpr σ f r = z * f r := by
  constructor
  · intro hu
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by positivity
    have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
      have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have h2 : a n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
      linarith
    have hex_fn : ∀ n : ℕ, ∃ fₙ : ℝ → ℂ, ContDiffOn ℝ 2 fₙ (Ioo (a n) (b n)) ∧
        (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (a n) (b n))] fₙ ∧
        ∀ r ∈ Ioo (a n) (b n), radialBesselDiffExpr σ fₙ r = z * fₙ r := fun n ↦
      deficiencySubspace_radialBesselPreOp_on_Ioo σ z hu (ha_pos n) (hab n)
    choose fn hfn_cd hfn_ae hfn_ode using hex_fn
    have hI_mono : ∀ {m n : ℕ}, m ≤ n → Ioo (a m) (b m) ⊆ Ioo (a n) (b n) := fun {m n} hmn r hr ↦ by
      have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have ha_le : a n ≤ a m := one_div_le_one_div_of_le (by positivity) hmn'
      exact ⟨lt_of_le_of_lt ha_le hr.1, lt_of_lt_of_le hr.2 hmn'⟩
    have hagree : ∀ m n : ℕ, m ≤ n → EqOn (fn m) (fn n) (Ioo (a m) (b m)) := fun m n hmn ↦ by
      have hsub := hI_mono hmn
      have hae_n : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (a m) (b m))] fn n :=
        ae_restrict_of_ae_restrict_of_subset hsub (hfn_ae n)
      exact Measure.eqOn_open_of_ae_eq ((hfn_ae m).symm.trans hae_n) isOpen_Ioo
        (hfn_cd m).continuousOn (hfn_cd n |>.continuousOn.mono hsub)
    have hcov : ∀ r : ℝ, 0 < r → ∃ n : ℕ, r ∈ Ioo (a n) (b n) := fun r hr ↦ by
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hr
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt r
      let n : ℕ := max n₁ n₂
      refine ⟨n, ?_, ?_⟩
      · have h1 : a n < 1 / ((n₁ : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by
          have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
          linarith)
        exact h1.trans hn₁
      · have h2 : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
        linarith
    classical
    let f : ℝ → ℂ := fun r ↦ if hr : 0 < r then fn (Nat.find (hcov r hr)) r else 0
    have hEq_f : ∀ n : ℕ, EqOn f (fn n) (Ioo (a n) (b n)) := fun n r hr ↦ by
      have hr0 : 0 < r := (ha_pos n).trans hr.1
      let k := Nat.find (hcov r hr0)
      have hk : r ∈ Ioo (a k) (b k) := Nat.find_spec (hcov r hr0)
      have h1 := hagree k (max k n) (le_max_left k n) hk
      have h2 := hagree n (max k n) (le_max_right k n) hr
      dsimp only [f]
      split_ifs
      exact h1.trans h2.symm
    have hf_cd2 : ContDiffOn ℝ 2 f (Ioi (0 : ℝ)) := by
      intro r hr
      obtain ⟨n, hn⟩ := hcov r hr
      have hnhd : Ioo (a n) (b n) ∈ 𝓝 r := Ioo_mem_nhds hn.1 hn.2
      exact (((hfn_cd n r hn).contDiffAt hnhd).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhd fun s hs ↦ hEq_f n hs)).contDiffWithinAt
    have hf_ae_Ioi : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
      have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (a n) (b n) := by
        ext r; simp only [mem_Ioi, mem_iUnion]
        exact ⟨hcov r, fun ⟨n, hn⟩ ↦ (ha_pos n).trans hn.1⟩
      change ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), (u : ℝ → ℂ) r = f r
      rw [hU, ae_restrict_iUnion_iff]
      intro n
      filter_upwards [hfn_ae n, ae_restrict_mem measurableSet_Ioo] with r hru hrm
      exact hru.trans (hEq_f n hrm).symm
    have hf_ode : ∀ r : ℝ, 0 < r → radialBesselDiffExpr σ f r = z * f r := fun r hr ↦ by
      obtain ⟨n, hn⟩ := hcov r hr
      have hnhd : Ioo (a n) (b n) ∈ 𝓝 r := Ioo_mem_nhds hn.1 hn.2
      have hev : f =ᶠ[𝓝 r] fn n := Filter.eventuallyEq_of_mem hnhd fun s hs ↦ hEq_f n hs
      have hd1 : deriv f =ᶠ[𝓝 r] deriv (fn n) := hev.deriv
      have hd2 : deriv (deriv f) r = deriv (deriv (fn n)) r := hd1.deriv_eq
      rw [radialBesselDiffExpr_apply, hd2, hd1.eq_of_nhds, hev.eq_of_nhds]
      simpa only [radialBesselDiffExpr_apply] using hfn_ode n r hn
    exact ⟨f, hf_cd2, ae_radialWeightMeasure_iff.mpr hf_ae_Ioi, hf_ode⟩
  · rintro ⟨f, hf_cd2, huf_ae, hf_ode⟩
    rw [LinearPMap.deficiencySubspace_def]
    refine (Submodule.mem_orthogonal _ u).mpr fun v hv ↦ ?_
    rcases hv with ⟨⟨_, hx⟩, rfl⟩
    rcases (mem_radialBesselPreOpDomain_iff _).mp ((radialBesselPreOp_domain σ) ▸ hx) with ⟨φ, rfl⟩
    rw [LinearPMap.smulSub_apply]
    change ⟪(starRingEnd ℂ) z • ambientToLpRadial φ -
        radialBesselPreOp σ ⟨ambientToLpRadial φ, hx⟩, u⟫_ℂ = 0
    rw [inner_sub_left, inner_smul_left, Complex.conj_conj, inner_ambientToLp_left,
      inner_radialWeightMeasure_eq]
    obtain ⟨a, b, ha, hab, hφs⟩ := radialTest_exists_Ioo φ
    have hf_cd2' : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) f (Ioi 0) := hf_cd2
    have hf_d1 : DifferentiableOn ℝ f (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_cd2').1
    have hf_cd1 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (deriv f) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_cd2').2.2
    have hf_d2 : DifferentiableOn ℝ (deriv f) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_cd1).1
    have hcongr1 : ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (φ r) * u r) =
        ∫ r in a..b, (r : ℂ) * (starRingEnd ℂ (φ r) * f r) := by
      have hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f := ae_radialWeightMeasure_iff.mp huf_ae
      have hlhs : ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (φ r) * u r) =
          ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (φ r) * f r) :=
        integral_congr_ae (hae.mono fun r hr ↦ by dsimp only; rw [hr])
      rw [hlhs]
      refine setIntegral_Ioi_eq_intervalIntegral ha hab fun r hr ↦ ?_
      have h0 : φ r = 0 := (radialTest_eq_zero_of_notMem hφs hr).1
      rw [h0, map_zero, zero_mul, mul_zero]
    have hcongr2 : ∫ r in Ioi (0 : ℝ), (r : ℂ) *
          (starRingEnd ℂ
            ((radialBesselPreOp σ ⟨ambientToLpRadial φ, hx⟩ : Lp ℂ 2 radialWeightMeasure) r) *
            u r) =
        ∫ r in a..b, (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * f r) := by
      have hae_u : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f := ae_radialWeightMeasure_iff.mp huf_ae
      have hae_T : ((radialBesselPreOp σ ⟨ambientToLpRadial φ, hx⟩ :
          Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
          radialBesselDiffExpr σ φ :=
        ae_radialWeightMeasure_iff.mp (radialBesselPreOp_apply_ae σ φ hx)
      have hlhs : ∫ r in Ioi (0 : ℝ), (r : ℂ) *
            (starRingEnd ℂ
              ((radialBesselPreOp σ ⟨ambientToLpRadial φ, hx⟩ : Lp ℂ 2 radialWeightMeasure) r) *
              u r) =
          ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * f r) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_u, hae_T] with r hru hrT
        rw [hru, hrT]
      rw [hlhs]
      refine setIntegral_Ioi_eq_intervalIntegral ha hab fun r hr ↦ ?_
      have h0 : radialBesselDiffExpr σ φ r = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hr (hφs (tsupport_radialBesselDiffExpr_subset σ φ h))
      rw [h0, map_zero, zero_mul, mul_zero]
    rw [hcongr1, hcongr2]
    let B : ℝ → ℂ := fun r ↦
      (r : ℂ) * (starRingEnd ℂ (φ r) * deriv f r - starRingEnd ℂ (deriv φ r) * f r)
    let B' : ℝ → ℂ := fun r ↦
      (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * f r -
        starRingEnd ℂ (φ r) * (z * f r))
    have hB_deriv : ∀ r ∈ uIcc a b, HasDerivAt B (B' r) r := fun r hr ↦ by
      rw [uIcc_of_le hab.le] at hr
      have hr0 : 0 < r := ha.trans_le hr.1
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hf1 : HasDerivAt f (deriv f r) r := (hf_d1 r hr0).differentiableAt
        (isOpen_Ioi.mem_nhds hr0) |>.hasDerivAt
      have hf2 : HasDerivAt (deriv f) (deriv (deriv f) r) r := (hf_d2 r hr0).differentiableAt
        (isOpen_Ioi.mem_nhds hr0) |>.hasDerivAt
      have hφ1 : HasDerivAt φ (deriv φ r) r := (φ.contDiff.differentiable (by simp) r).hasDerivAt
      have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
        ((contDiff_testDeriv φ).differentiable (by simp) r).hasDerivAt
      have hc0 : HasDerivAt (fun t ↦ starRingEnd ℂ (φ t)) (starRingEnd ℂ (deriv φ r)) r := by
        simpa only [Complex.star_def] using hφ1.star
      have hc1 : HasDerivAt (fun t ↦ starRingEnd ℂ (deriv φ t))
          (starRingEnd ℂ (deriv (deriv φ) r)) r := by
        simpa only [Complex.star_def] using hφ2.star
      have hr_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
      have hprod := hr_d.mul ((hc0.mul hf2).sub (hc1.mul hf1))
      refine hprod.congr_deriv ?_
      have hode := hf_ode r hr0
      simp only [B', radialBesselDiffExpr_apply, Pi.sub_apply, Pi.mul_apply, map_add, map_sub,
        map_neg, map_mul, map_div₀, map_inv₀, Complex.conj_ofReal, map_pow] at hode ⊢
      rw [← hode]; field_simp [hrc]; ring
    have hIsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hr ↦ ha.trans_le hr.1
    have hf_cont : ContinuousOn f (Icc a b) := hf_cd2.continuousOn.mono hIsub
    have hd1_cont : Continuous (deriv φ) := (contDiff_testDeriv φ).continuous
    have hd2_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_testDeriv φ).continuous_deriv (by simp)
    have hinv_cont : ContinuousOn (fun r : ℝ ↦ (r : ℂ)⁻¹) (Icc a b) :=
      Complex.continuous_ofReal.continuousOn.inv₀
        fun r hr ↦ Complex.ofReal_ne_zero.mpr (ha.trans_le hr.1).ne'
    have hexpr_cont : ContinuousOn (radialBesselDiffExpr σ φ) (Icc a b) := by
      have hcongr : EqOn (radialBesselDiffExpr σ φ)
          (fun r : ℝ ↦ -deriv (deriv φ) r - (r : ℂ)⁻¹ * deriv φ r +
            ((σ : ℂ) * ((r : ℂ)⁻¹) ^ 2) * φ r) (Icc a b) := fun r _ ↦ by
        simp only [radialBesselDiffExpr_apply, div_eq_mul_inv, inv_pow]
      exact (((hd2_cont.continuousOn.neg).sub (hinv_cont.mul hd1_cont.continuousOn)).add
        ((continuousOn_const.mul (hinv_cont.pow 2)).mul φ.continuous.continuousOn)).congr
        hcongr
    have h1_cont : ContinuousOn (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (φ r) * (z * f r)))
        (Icc a b) :=
      Complex.continuous_ofReal.continuousOn.mul
        ((continuous_conj.comp φ.continuous).continuousOn.mul (continuousOn_const.mul hf_cont))
    have h2_cont : ContinuousOn
        (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * f r)) (Icc a b) :=
      Complex.continuous_ofReal.continuousOn.mul
        ((continuous_conj.comp_continuousOn hexpr_cont).mul hf_cont)
    have hB'_cont : ContinuousOn B' (Icc a b) := by
      have hcongr : EqOn B' (fun r : ℝ ↦
          (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * f r) -
            (r : ℂ) * (starRingEnd ℂ (φ r) * (z * f r))) (Icc a b) := fun r _ ↦ by
        dsimp only [B']; ring
      exact (h2_cont.sub h1_cont).congr hcongr
    rw [← intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable
        (fun r : ℝ ↦ z * ((r : ℂ) * (starRingEnd ℂ (φ r) * f r))) volume a b := by
      have h1'_cont : ContinuousOn
          (fun r : ℝ ↦ z * ((r : ℂ) * (starRingEnd ℂ (φ r) * f r))) (Icc a b) := by
        have hcongr : EqOn (fun r : ℝ ↦ z * ((r : ℂ) * (starRingEnd ℂ (φ r) * f r)))
            (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (φ r) * (z * f r))) (Icc a b) :=
          fun r _ ↦ by ring
        exact h1_cont.congr hcongr
      exact h1'_cont.intervalIntegrable_of_Icc hab.le
    have hint2 : IntervalIntegrable
        (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * f r)) volume a b :=
      h2_cont.intervalIntegrable_of_Icc hab.le
    have hsub_eq : EqOn
        (fun r : ℝ ↦ z * ((r : ℂ) * (starRingEnd ℂ (φ r) * f r)) -
          (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * f r))
        (fun r ↦ -B' r) (uIcc a b) := fun r _ ↦ by dsimp only [B']; ring
    rw [← intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_congr hsub_eq,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv
        (hB'_cont.intervalIntegrable_of_Icc hab.le)]
    have ha_b := radialTest_eq_zero_of_notMem hφs (a := a) (b := b) (r := a) (by simp)
    have hb_b := radialTest_eq_zero_of_notMem hφs (a := a) (b := b) (r := b) (by simp)
    simp [B, ha_b.1, ha_b.2, hb_b.1, hb_b.2]

end MeasureTheory

end
