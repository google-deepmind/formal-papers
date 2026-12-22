module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannPerronKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBlaschke
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Contour Shift and Good Horizontal Heights for the Hann Explicit Formula

This module establishes the finite-rectangle residue formula for the Hann–Perron integrand
`hannIntegrand L x s = x^s * (-ζ'/ζ(s)) * (Φ_L(s) / s)` on `[-1/2, 2] × [-T, T]`, together with
pigeonhole heights `T_k ∈ (k + 4, k + 5)` on which `‖ζ'/ζ(σ ± i T_k)‖ = O((k + 4)^3)`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace ExplicitPrimeAbundancy

public section

/-- The Hann–Perron contour integrand `x^s * (-ζ'/ζ(s)) * (Φ_L(s) / s)`. -/
noncomputable def hannIntegrand (L x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s * (-logDeriv riemannZeta s) * (hannLaplace L s / s)

theorem hannIntegrand_def (L x : ℝ) (s : ℂ) :
    hannIntegrand L x s = (x : ℂ) ^ s * (-logDeriv riemannZeta s) * (hannLaplace L s / s) := by
  rw [hannIntegrand]

theorem analyticAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
  analyticAt_const.cpow analyticAt_id (Or.inl (by simpa using hx))

theorem riemannZeta_ne_zero_of_neg_three_quarters_le_re_of_le_zero {s : ℂ}
    (hlo : -(3 / 4 : ℝ) ≤ s.re) (hhi : s.re ≤ 0) : riemannZeta s ≠ 0 := by
  intro h0
  have hntriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
      Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat, neg_zero,
      zero_mul, sub_zero] at hlo
    linarith
  have hmem := TauCeti.re_mem_Ioo_of_riemannZeta_eq_zero h0 hntriv
  linarith [hmem.1]

private lemma zetaEntireCompletion_analyticOrderAt_ne_top_aux (s : ℂ) :
    analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion s ≠ ⊤ := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hξ_an : AnalyticOnNhd ℂ ξ Set.univ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn.analyticOnNhd
      isOpen_univ
  intro htop
  have hglob := hξ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s) (analyticOrderAt_eq_top.mp htop)
  have h0' := hglob (Set.mem_univ (0 : ℂ))
  simp only [ξ, TauCeti.LFunctions.zetaEntireCompletion_zero] at h0'
  exact one_ne_zero h0'

theorem analyticOrderNatAt_zetaEntireCompletion_conj_aux (s : ℂ) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (conj s) =
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion s := by
  have h := TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
    |>.analyticOrderNatAt_dual_entireCompletion_conj s
  simpa only [TauCeti.LFunctions.riemannZetaData_dual,
    TauCeti.LFunctions.riemannZetaData_entireCompletion] using h

theorem zetaEntireCompletion_ne_zero_of_im_eq_zero_aux {s : ℂ} (hs : s.im = 0) :
    TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
  TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_im_eq_zero hs

private lemma meromorphicOrderAt_riemannZeta_eq_xi {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    meromorphicOrderAt riemannZeta ρ =
      ((analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℤ) : WithTop ℤ) := by
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at h1; exact lt_irrefl _ h1
  have hζ_an : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have hξ_ne_top := zetaEntireCompletion_analyticOrderAt_ne_top_aux ρ
  rw [hζ_an.meromorphicOrderAt_eq,
    ← TauCeti.LFunctions.analyticOrderAt_zetaEntireCompletion_eq_riemannZeta h0,
    ← Nat.cast_analyticOrderNatAt hξ_ne_top]
  simp

private lemma residue_mul_neg_logDeriv {f h : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hh : AnalyticAt ℂ h z₀) :
    TauCeti.Contour.residue (fun z ↦ h z * (-logDeriv f z)) z₀ = -(n : ℂ) * h z₀ := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hf hn
  have hlogg : AnalyticAt ℂ (logDeriv g) z₀ :=
    AnalyticAt.logDeriv hg_an hg_ne
  have hmero_ld : MeromorphicAt (logDeriv f) z₀ :=
    (((analyticAt_const (v := (n : ℂ))).meromorphicAt.mul
      (TauCeti.Contour.meromorphicAt_sub_inv z₀)).add hlogg.meromorphicAt).congr hgerm.symm
  have hmero : MeromorphicAt (fun z ↦ h z * (-logDeriv f z)) z₀ :=
    hh.meromorphicAt.mul hmero_ld.neg
  have htend : Tendsto (fun z : ℂ ↦ (z - z₀) * (h z * (-logDeriv f z))) (𝓝[≠] z₀)
      (𝓝 (-(n : ℂ) * h z₀)) := by
    have hcont : ContinuousAt
        (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * h z * logDeriv g z) z₀ :=
      ((continuousAt_const.mul hh.continuousAt).sub
        (((continuousAt_id.sub continuousAt_const).mul hh.continuousAt).mul hlogg.continuousAt))
    have hlim : Tendsto (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * h z * logDeriv g z) (𝓝[≠] z₀)
        (𝓝 (-(n : ℂ) * h z₀)) := by
      have h1 : Tendsto (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * h z * logDeriv g z) (𝓝[≠] z₀)
          (𝓝 (-(n : ℂ) * h z₀ - (z₀ - z₀) * h z₀ * logDeriv g z₀)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    refine hlim.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hzne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz]
    field_simp [hsub]
    ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend

private lemma residue_hannIntegrand_one {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    TauCeti.Contour.residue (hannIntegrand L x) 1 = (x : ℂ) * hannLaplace L 1 := by
  have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z * (hannLaplace L z / z)) 1 :=
    (analyticAt_ofReal_cpow hx 1).mul
      (((differentiable_hannLaplace hL).analyticAt 1).div analyticAt_id one_ne_zero)
  have heq : hannIntegrand L x =
      fun z : ℂ ↦ ((x : ℂ) ^ z * (hannLaplace L z / z)) * (-logDeriv riemannZeta z) := by
    ext z; unfold hannIntegrand; ring
  rw [heq, residue_mul_neg_logDeriv (TauCeti.meromorphic_riemannZeta 1)
    (n := -1) TauCeti.meromorphicOrderAt_riemannZeta_one hh]
  simp

private lemma residue_hannIntegrand_zero {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    TauCeti.Contour.residue (hannIntegrand L x) 0 = -logDeriv riemannZeta 0 := by
  have hζ0_an : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 zero_ne_one
  have hζ0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hld0_an : AnalyticAt ℂ (logDeriv riemannZeta) 0 :=
    AnalyticAt.logDeriv hζ0_an hζ0_ne
  have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦
      (x : ℂ) ^ z * (-logDeriv riemannZeta z) * hannLaplace L z) 0 :=
    ((analyticAt_ofReal_cpow hx 0).mul hld0_an.neg).mul
      ((differentiable_hannLaplace hL).analyticAt 0)
  have hmero : MeromorphicAt (hannIntegrand L x) 0 := by
    have heq : hannIntegrand L x = fun z : ℂ ↦
        ((x : ℂ) ^ z * (-logDeriv riemannZeta z) * hannLaplace L z) / z := by
      ext z; unfold hannIntegrand; ring
    rw [heq]
    exact hnum_an.meromorphicAt.div analyticAt_id.meromorphicAt
  have htend : Tendsto (fun z : ℂ ↦ (z - 0) * hannIntegrand L x z) (𝓝[≠] 0)
      (𝓝 (-logDeriv riemannZeta 0)) := by
    have hlim : Tendsto (fun z : ℂ ↦ (x : ℂ) ^ z * (-logDeriv riemannZeta z) * hannLaplace L z)
        (𝓝[≠] 0) (𝓝 (-logDeriv riemannZeta 0)) := by
      have h1 : Tendsto (fun z : ℂ ↦ (x : ℂ) ^ z * (-logDeriv riemannZeta z) * hannLaplace L z)
          (𝓝[≠] 0) (𝓝 ((x : ℂ) ^ (0 : ℂ) * (-logDeriv riemannZeta 0) * hannLaplace L 0)) :=
        hnum_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [hannLaplace_zero hL] using h1
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    unfold hannIntegrand
    rw [sub_zero]
    field_simp [hz0]
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend

private lemma residue_hannIntegrand_zero_xi {L x : ℝ} (hL : 0 < L) (hx : 0 < x)
    {ρ : ℂ} (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) :
    TauCeti.Contour.residue (hannIntegrand L x) ρ =
      -(analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
        ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ)) := by
  obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
  have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre0; exact lt_irrefl _ hre0
  have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z * (hannLaplace L z / z)) ρ :=
    (analyticAt_ofReal_cpow hx ρ).mul
      (((differentiable_hannLaplace hL).analyticAt ρ).div analyticAt_id hρ0)
  have heq : hannIntegrand L x =
      fun z : ℂ ↦ ((x : ℂ) ^ z * (hannLaplace L z / z)) * (-logDeriv riemannZeta z) := by
    ext z; unfold hannIntegrand; ring
  rw [heq, residue_mul_neg_logDeriv (TauCeti.meromorphic_riemannZeta ρ)
    (meromorphicOrderAt_riemannZeta_eq_xi hre0 hre1) hh]
  simp

/-- Finite-rectangle residue formula for `hannIntegrand` on `[-1/2, 2] × [-T, T]`. -/
theorem finite_rect_explicit_formula {L x T : ℝ} (hL : 0 < L) (hx : 0 < x) (hT : 1 ≤ T)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → |ρ.im| ≠ T) :
    (1 / (2 * (π : ℂ))) * (∫ y in (-T)..T, hannIntegrand L x ((2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) * (∫ y in (-T)..T, hannIntegrand L x (-(1 / 2 : ℂ) + (y : ℂ) * I)) +
      (1 / (2 * (π : ℂ) * I)) *
        (∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (1 / (2 * (π : ℂ) * I)) *
        (∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + (T : ℂ) * I)) =
      (x : ℂ) * hannLaplace L 1 - logDeriv riemannZeta 0 -
        ∑ ρ ∈ (finite_zeros_zetaEntireCompletion_strip T).toFinset,
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
            ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ)) := by
  classical
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  set z₀ : ℂ := -(1 / 2 : ℂ) - (T : ℂ) * I
  set w₀ : ℂ := (2 : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = -(1 / 2 : ℝ) := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = 2 := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  set U : Set ℂ := Ioo (-(3 / 4 : ℝ)) 3 ×ℂ Ioo (-(T + 1)) (T + 1)
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRU : Rectangle z₀ w₀ ⊆ U := by
    intro s hs
    simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
      uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2),
      uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hfinU := finite_zeros_zetaEntireCompletion_strip (T + 1)
  have hfinT := finite_zeros_zetaEntireCompletion_strip T
  set S_z : Finset ℂ := hfinU.toFinset
  set S : Finset ℂ := insert 0 (insert 1 S_z)
  have hS_avoid : ∀ s ∈ S, s ∉ frontier (Rectangle z₀ w₀) := by
    intro s hs hfr
    rw [Complex.frontier_rectangle] at hfr
    simp only [hz₀_re, hw₀_re, hz₀_im, hw₀_im,
      uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2),
      uIcc_of_le (by linarith : -T ≤ T)] at hfr
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · rcases hfr with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> simp at h <;> linarith
    · rcases Finset.mem_insert.mp hs' with rfl | hs''
      · rcases hfr with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> simp at h <;> linarith
      · have hξ0 : ξ s = 0 := (hfinU.mem_toFinset.mp hs'').1
        obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hξ0
        rcases hfr with ⟨_, h | h⟩ | ⟨h | h, _⟩
        · exact hno s hξ0 (by rw [h, abs_neg, abs_of_pos (by linarith)])
        · simp only [Set.mem_singleton_iff] at h
          exact hno s hξ0 (by rw [h, abs_of_pos (by linarith)])
        · linarith
        · simp only [Set.mem_singleton_iff] at h; linarith
  have hdiff : DifferentiableOn ℂ (hannIntegrand L x) (U \ (S : Set ℂ)) := by
    intro s ⟨hsU, hsS⟩
    have hs0 : s ≠ 0 := fun h ↦ hsS (by simp [S, h])
    have hs1 : s ≠ 1 := fun h ↦ hsS (by simp [S, h])
    have hζ_ne : riemannZeta s ≠ 0 := by
      intro hζ0
      by_cases hre : 0 < s.re
      · have hξ0 := zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero hζ0 hre
        have him : |s.im| ≤ T + 1 := abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩
        exact hsS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hfinU.mem_toFinset.mpr ⟨hξ0, him⟩))))
      · push Not at hre
        exact riemannZeta_ne_zero_of_neg_three_quarters_le_re_of_le_zero hsU.1.1.le hre hζ0
    have hld : DifferentiableAt ℂ (logDeriv riemannZeta) s :=
      (AnalyticAt.logDeriv
        (analyticOn_riemannZeta s hs1) hζ_ne).differentiableAt
    unfold hannIntegrand
    exact (((analyticAt_ofReal_cpow hx s).differentiableAt.mul hld.neg).mul
      (((differentiable_hannLaplace hL) s).div differentiableAt_id hs0)).differentiableWithinAt
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff
    (Complex.isPiecewiseC1On_rectBoundary z₀ w₀).absolutelyContinuousOnInterval
    (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ hmem ↦ hS_avoid _ (Finset.mem_coe.mp hmem) (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hcont_fr : ContinuousOn (hannIntegrand L x) (frontier (Rectangle z₀ w₀)) :=
    (hdiff.mono fun s hs ↦ ⟨hRU ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hs),
      fun hsS ↦ hS_avoid s (Finset.mem_coe.mp hsS) hs⟩).continuousOn
  rw [Complex.integral_rectBoundary hcont_fr, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hres
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
  set I_bot : ℂ := ∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + (T : ℂ) * I)
  set I_right : ℂ := ∫ y in (-T)..T, hannIntegrand L x ((2 : ℂ) + (y : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T)..T, hannIntegrand L x (-(1 / 2 : ℂ) + (y : ℂ) * I)
  have hres' : I_bot - I_top + I * I_right - I * I_left =
      2 * (π : ℂ) * I *
        ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
          TauCeti.Contour.residue (hannIntegrand L x) s := by
    simpa only [I_bot, I_top, I_right, I_left, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hres
  have hLHS :
      (1 / (2 * (π : ℂ))) * I_right - (1 / (2 * (π : ℂ))) * I_left +
        (1 / (2 * (π : ℂ) * I)) * I_bot - (1 / (2 * (π : ℂ) * I)) * I_top =
      (I_bot - I_top + I * I_right - I * I_left) / (2 * (π : ℂ) * I) := by
    field_simp [hpi, I_ne_zero]
    ring
  change (1 / (2 * (π : ℂ))) * I_right - (1 / (2 * (π : ℂ))) * I_left +
      (1 / (2 * (π : ℂ) * I)) * I_bot - (1 / (2 * (π : ℂ) * I)) * I_top = _
  rw [hLHS, hres', mul_div_cancel_left₀ _ h2piI]
  have h0_not : (0 : ℂ) ∉ insert (1 : ℂ) S_z := by
    intro h
    rcases Finset.mem_insert.mp h with h01 | h0z
    · exact zero_ne_one h01
    · have hξ0 : ξ 0 = 0 := (hfinU.mem_toFinset.mp h0z).1
      simp only [ξ, TauCeti.LFunctions.zetaEntireCompletion_zero] at hξ0
      exact one_ne_zero hξ0
  have h1_not : (1 : ℂ) ∉ S_z := by
    intro h1z
    have hξ1 : ξ 1 = 0 := (hfinU.mem_toFinset.mp h1z).1
    obtain ⟨_, hlt, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hξ1
    simp at hlt
  have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 0 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one
      ⟨⟨by simp [hz₀_re], by simp [hw₀_re]⟩,
        ⟨by simp [hz₀_im]; linarith, by simp [hw₀_im]; linarith⟩⟩
  have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 1 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one
      ⟨⟨by simp [hz₀_re]; norm_num, by simp [hw₀_re]⟩,
        ⟨by simp [hz₀_im]; linarith, by simp [hw₀_im]; linarith⟩⟩
  rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, hw0, hw1, one_mul, one_mul,
    residue_hannIntegrand_zero hL hx, residue_hannIntegrand_one hL hx]
  have hsum_z :
      ∑ ρ ∈ S_z, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ρ *
          TauCeti.Contour.residue (hannIntegrand L x) ρ =
        ∑ ρ ∈ hfinT.toFinset,
          -((analyticOrderNatAt ξ ρ : ℂ) * ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ))) := by
    have hsub : hfinT.toFinset ⊆ S_z := by
      intro ρ hρ
      rw [hfinT.mem_toFinset] at hρ
      exact hfinU.mem_toFinset.mpr ⟨hρ.1, by linarith [hρ.2]⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have ⟨hξ0, him⟩ := hfinT.mem_toFinset.mp hρ
      obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hξ0
      have him_lt : |ρ.im| < T := lt_of_le_of_ne him (hno ρ hξ0)
      have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ρ = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          ⟨⟨by rw [hz₀_re]; linarith, by rw [hw₀_re]; linarith⟩,
            ⟨by rw [hz₀_im]; linarith [(abs_lt.mp him_lt).1],
              by rw [hw₀_im]; linarith [(abs_lt.mp him_lt).2]⟩⟩
      rw [hwρ, one_mul, residue_hannIntegrand_zero_xi hL hx hξ0, neg_mul]
    · intro ρ hρS hρT
      have ⟨hξ0, _⟩ := hfinU.mem_toFinset.mp hρS
      have hgt : T < |ρ.im| := by
        by_contra hle
        push Not at hle
        exact hρT (hfinT.mem_toFinset.mpr ⟨hξ0, hle⟩)
      have hout : ρ ∉ Rectangle z₀ w₀ := by
        intro hmem
        simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
          uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2),
          uIcc_of_le (by linarith : -T ≤ T), mem_Icc] at hmem
        have := abs_le.mpr hmem.2
        linarith
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hout, zero_mul]
  rw [hsum_z, Finset.sum_neg_distrib]
  simp only [ξ]
  ring

/-! ### Pigeonhole heights and horizontal edge logDeriv bound -/

private noncomputable def xiPrefactorLogAux (s : ℂ) : ℂ :=
  Complex.log s + Complex.log (s - 1) + TauCeti.logGamma (s / 2) -
    (s / 2) * ((Real.log π : ℝ) : ℂ)

private noncomputable def xiPrefactorDerivAux (s : ℂ) : ℂ :=
  1 / s + 1 / (s - 1) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
    ((Real.log π / 2 : ℝ) : ℂ)

private lemma hasDerivAt_xiPrefactorLogAux {s : ℂ}
    (hs : s ∈ slitPlane) (hs1 : s - 1 ∈ slitPlane) (hs2 : s / 2 ∈ slitPlane) :
    HasDerivAt xiPrefactorLogAux (xiPrefactorDerivAux s) s := by
  have h1 : HasDerivAt Complex.log s⁻¹ s := Complex.hasDerivAt_log hs
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.log (z - 1)) (s - 1)⁻¹ s := by
    have h2' := ((hasDerivAt_id' s).sub_const (1 : ℂ)).clog hs1
    rwa [one_div] at h2'
  have h3 : HasDerivAt (fun z : ℂ ↦ TauCeti.logGamma (z / 2))
      (Complex.digamma (s / 2) * (1 / 2 : ℂ)) s := by
    have hlg : HasDerivAt TauCeti.logGamma (Complex.digamma (s / 2)) (s / 2) := by
      rw [← TauCeti.deriv_logGamma hs2]
      exact (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hs2)).hasDerivAt
    have hdiv : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id' s).div_const (2 : ℂ)
    exact hlg.comp s hdiv
  have h4 : HasDerivAt (fun z : ℂ ↦ (z / 2) * ((Real.log π : ℝ) : ℂ))
      (((Real.log π / 2 : ℝ) : ℂ)) s := by
    have hdiv : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id' s).div_const (2 : ℂ)
    convert hdiv.mul_const ((Real.log π : ℝ) : ℂ) using 1
    push_cast; ring
  unfold xiPrefactorLogAux xiPrefactorDerivAux
  convert ((h1.add h2).add h3).sub h4 using 1
  simp only [one_div]; ring

private lemma logDeriv_zetaEntireCompletion_eq_add_logDeriv_zeta_aux {s : ℂ}
    (hs_im : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      xiPrefactorDerivAux s + logDeriv riemannZeta s := by
  have hs : s ∈ slitPlane := Or.inr hs_im
  have hs1 : s - 1 ∈ slitPlane := Or.inr (by simp [hs_im])
  have hs2 : s / 2 ∈ slitPlane := Or.inr (by simp [hs_im])
  have hs1' : s ≠ 1 := sub_ne_zero.mp (Complex.slitPlane_ne_zero hs1)
  have hF_exp : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
      fun z : ℂ ↦ Complex.exp (xiPrefactorLogAux z) * riemannZeta z := by
    have hU : IsOpen {z : ℂ | z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z / 2 ∈ slitPlane} := by
      have h1 : IsOpen {z : ℂ | z - 1 ∈ slitPlane} :=
        Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
      have h2 : IsOpen {z : ℂ | z / 2 ∈ slitPlane} :=
        Complex.isOpen_slitPlane.preimage (continuous_id.div_const 2)
      exact Complex.isOpen_slitPlane.inter (h1.inter h2)
    filter_upwards [hU.mem_nhds ⟨hs, hs1, hs2⟩] with z ⟨hz, hz1, hz2⟩
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hz1' : z ≠ 1 := sub_ne_zero.mp (Complex.slitPlane_ne_zero hz1)
    have hGz : Gammaℝ z ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
        exact Complex.exp_ne_zero _
      · rw [← TauCeti.exp_logGamma hz2]; exact Complex.exp_ne_zero _
    have hexp : Complex.exp (xiPrefactorLogAux z) = z * (z - 1) * Gammaℝ z := by
      simp only [xiPrefactorLogAux, Gammaℝ_def]
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add,
        Complex.exp_log hz0, Complex.exp_log (Complex.slitPlane_ne_zero hz1),
        TauCeti.exp_logGamma hz2,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        Complex.ofReal_log Real.pi_pos.le, div_eq_mul_inv, ← Complex.exp_neg]
      have harg : -(z / 2 * Complex.log (π : ℂ)) = Complex.log (π : ℂ) * (-z / 2) := by ring
      rw [harg]
      ring
    rw [hexp, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1',
      riemannZeta_def_of_ne_zero hz0]
    field_simp [hGz]
  have hd_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp (xiPrefactorLogAux z))
      (Complex.exp (xiPrefactorLogAux s) * xiPrefactorDerivAux s) s :=
    (hasDerivAt_xiPrefactorLogAux hs hs1 hs2).cexp
  have hld_eq : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      logDeriv (fun z : ℂ ↦ Complex.exp (xiPrefactorLogAux z) * riemannZeta z) s := by
    simp only [logDeriv_apply, hF_exp.self_of_nhds, hF_exp.deriv_eq]
  rw [hld_eq, logDeriv_fun_mul (f := fun z : ℂ ↦ Complex.exp (xiPrefactorLogAux z))
    (g := riemannZeta) s (Complex.exp_ne_zero _) hζ
    hd_exp.differentiableAt (differentiableAt_riemannZeta hs1')]
  simp only [logDeriv_apply, hd_exp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

private lemma norm_xiPrefactorDerivAux_le {s : ℂ} (hre_lo : -(1 / 2 : ℝ) ≤ s.re)
    (hre_hi : s.re ≤ 2) (him : 4 ≤ |s.im|) :
    ‖xiPrefactorDerivAux s‖ ≤ |s.im| + 15 := by
  have hs_im_ne : s.im ≠ 0 := fun h ↦ by simp [h] at him; linarith
  have hns : 4 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
  have hns1 : 4 ≤ ‖s - 1‖ := by
    have : |(s - 1).im| = |s.im| := by simp
    rw [← this] at him
    exact him.trans (Complex.abs_im_le_norm (s - 1))
  have h1 : ‖(1 : ℂ) / s‖ ≤ 1 / 4 := by
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by norm_num) hns
  have h2 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / 4 := by
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by norm_num) hns1
  have h3 : ‖((Real.log π / 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by
      have := Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π); linarith)]
    have hlogpi : Real.log π ≤ 2 := by
      have : π ≤ Real.exp 2 := by
        have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.pi_lt_d2]
      exact (Real.log_le_iff_le_exp Real.pi_pos).mpr this
    linarith
  have h4 : ‖Complex.digamma (s / 2)‖ ≤ |s.im| + 15 := by
    set z : ℂ := s / 2
    have hz_im : |z.im| = |s.im| / 2 := by
      rw [show z.im = s.im / 2 by simp [z], abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hz_ne_neg : ∀ m : ℕ, z ≠ -(m : ℂ) := by
      intro m hm
      have := congrArg Complex.im hm
      simp only [z, Complex.div_ofNat_im, Complex.neg_im, Complex.natCast_im, neg_zero] at this
      exact hs_im_ne (by linarith)
    have hrec := Complex.digamma_apply_add_one z hz_ne_neg
    have hdig_eq : Complex.digamma z = Complex.digamma (z + 1) - z⁻¹ := by
      linear_combination -hrec
    set w : ℂ := z + 1
    have hw_re : 3 / 4 ≤ w.re := by simp [w, z]; linarith
    have hw_re_pos : 0 < w.re := by linarith
    have hnw_lo : 2 ≤ ‖w‖ := by
      have hw_im : |w.im| = |s.im| / 2 := by simp [w, z, abs_div]
      have := Complex.abs_im_le_norm w
      linarith
    have hnw_hi : ‖w‖ ≤ |s.im| / 2 + 2 := by
      have h1' := Complex.norm_le_abs_re_add_abs_im w
      have hw_re_abs : |w.re| ≤ 2 := by
        rw [show w.re = s.re / 2 + 1 by simp [w, z], abs_of_nonneg (by linarith)]
        linarith
      have hw_im : |w.im| = |s.im| / 2 := by simp [w, z, abs_div]
      linarith
    have hdg_w : ‖Complex.digamma w‖ ≤ |s.im| / 2 + 8 := by
      have hdg := Complex.norm_digamma_le_log_norm_add_const hw_re_pos.le (by linarith)
      have hlog : Real.log ‖w‖ ≤ ‖w‖ - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith [Real.pi_lt_four]
    have hz_inv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv, inv_eq_one_div]
      have hnz : 2 ≤ ‖z‖ := by
        have := Complex.abs_im_le_norm z; linarith
      exact (div_le_one (by linarith)).mpr (by linarith)
    rw [hdig_eq]
    calc ‖Complex.digamma w - z⁻¹‖ ≤ ‖Complex.digamma w‖ + ‖z⁻¹‖ := norm_sub_le _ _
      _ ≤ (|s.im| / 2 + 8) + 1 := add_le_add hdg_w hz_inv
      _ ≤ |s.im| + 15 := by linarith
  unfold xiPrefactorDerivAux
  have hhalf : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤ (|s.im| + 15) / 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  have htri1 := norm_add_le (1 / s + 1 / (s - 1)) ((1 / 2 : ℂ) * Complex.digamma (s / 2))
  have htri2 := norm_add_le (1 / s) (1 / (s - 1))
  calc ‖1 / s + 1 / (s - 1) + (1 / 2 : ℂ) * Complex.digamma (s / 2) - ((Real.log π / 2 : ℝ) : ℂ)‖
      ≤ ‖1 / s + 1 / (s - 1) + (1 / 2 : ℂ) * Complex.digamma (s / 2)‖ +
          ‖((Real.log π / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖1 / s + 1 / (s - 1)‖ + ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ +
          ‖((Real.log π / 2 : ℝ) : ℂ)‖ := by linarith
    _ ≤ ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ +
          ‖((Real.log π / 2 : ℝ) : ℂ)‖ := by linarith
    _ ≤ 1 / 4 + 1 / 4 + (|s.im| + 15) / 2 + 1 := by linarith
    _ ≤ |s.im| + 15 := by linarith

/-- Existence of pigeonhole heights `T ∈ (k + 4, k + 5)` avoiding zeros of `ξ` with
polynomial `O((k + 4)^3)` control of `‖ζ'/ζ(σ ± i T)‖` along `σ ∈ [-1/2, 2]`. -/
theorem exists_good_height_and_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ T : ℝ,
      (k : ℝ) + 4 < T ∧ T < (k : ℝ) + 5 ∧
      (∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → |ρ.im| ≠ T) ∧
      (∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3) := by
  classical
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  set cξ : ℝ := max 0 (-Real.log ‖ξ (1 / 2 : ℂ)‖)
  have hcξ_nn : 0 ≤ cξ := le_max_left _ _
  set B₀ : ℝ := (2 * 17 * (2 * 5) + 15 + cξ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB₀_pos : 0 < B₀ := by positivity
  set C : ℝ := 2 * (B₀ + 1) ^ 2 + 68 * B₀ + 20
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  set K : ℝ := (k : ℝ) + 4
  have hK4 : 4 ≤ K := by simp [K]
  have hKpos : 0 < K := by linarith
  set R₀ : ℝ := 5 * (K + 2)
  have hR₀4 : 4 ≤ R₀ := by linarith
  obtain ⟨R, S, hR_gt, hR_lt, hS_iff, _, _, _, hS_sum, hBlaschke⟩ :=
    exists_finite_blaschke_logDeriv_zetaEntireCompletion R₀ hR₀4
  have hR_pos : 0 < R := by linarith
  have hR_hi : 2 * R + 3 ≤ 17 * K := by
    have : R < 5 * K + 11 := by linarith
    linarith
  set M : ℕ := S.card + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set bucket : ℂ → ℕ := fun a ↦ ⌊(|a.im| - K) * (M : ℝ)⌋₊
  have hcard_lt : (S.image bucket).card < (Finset.range M).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt (Nat.lt_succ_self S.card)
  obtain ⟨j, hj_range, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hj_lt : j < M := Finset.mem_range.mp hj_range
  set T : ℝ := K + (2 * (j : ℝ) + 1) / (2 * (M : ℝ))
  have hT_gt : K < T := by
    have : 0 < (2 * (j : ℝ) + 1) / (2 * (M : ℝ)) := by positivity
    linarith
  have hT_lt : T < K + 1 := by
    have hj1 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
    have hfrac : (2 * (j : ℝ) + 1) / (2 * (M : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hT_sep : ∀ a ∈ S, 1 / (2 * (M : ℝ)) ≤ abs (T - |a.im|) := by
    intro a ha
    by_contra hlt
    push Not at hlt
    have h1 := (abs_lt.mp hlt).1
    have h2 := (abs_lt.mp hlt).2
    have hlo_a : (j : ℝ) < (|a.im| - K) * (M : ℝ) := by
      have : K + (j : ℝ) / (M : ℝ) < |a.im| := by
        have hT_sub : T - 1 / (2 * (M : ℝ)) = K + (j : ℝ) / (M : ℝ) := by
          simp only [T]; field_simp [hM_pos.ne']; ring
        linarith
      have hmul := mul_lt_mul_of_pos_right (show (j : ℝ) / (M : ℝ) < |a.im| - K by linarith) hM_pos
      rwa [div_mul_cancel₀ _ hM_pos.ne'] at hmul
    have hhi_a : (|a.im| - K) * (M : ℝ) < (j : ℝ) + 1 := by
      have : |a.im| < K + ((j : ℝ) + 1) / (M : ℝ) := by
        have hT_add : T + 1 / (2 * (M : ℝ)) = K + ((j : ℝ) + 1) / (M : ℝ) := by
          simp only [T]; field_simp [hM_pos.ne']; ring
        linarith
      have hmul := mul_lt_mul_of_pos_right
        (show |a.im| - K < ((j : ℝ) + 1) / (M : ℝ) by linarith) hM_pos
      rwa [div_mul_cancel₀ _ hM_pos.ne'] at hmul
    have hfl : bucket a = j :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hlo_a.le)).mpr ⟨hlo_a.le, hhi_a⟩
    exact hj_not (Finset.mem_image.mpr ⟨a, ha, hfl⟩)
  have hno : ∀ ρ : ℂ, ξ ρ = 0 → |ρ.im| ≠ T := by
    intro ρ hρ him
    obtain ⟨hre0, hre1, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
    set a : ℂ := ρ - (1 / 2 : ℂ)
    have ha_norm : ‖a‖ < R := by
      have ha_re : |a.re| ≤ 1 / 2 := by
        rw [show a.re = ρ.re - 1 / 2 by simp [a], abs_le]; constructor <;> linarith
      have ha_im : |a.im| = T := by simp [a, him]
      calc ‖a‖ ≤ |a.re| + |a.im| := Complex.norm_le_abs_re_add_abs_im a
        _ ≤ 1 / 2 + T := by linarith
        _ < R := by linarith
    have ha_mem : a ∈ S := (hS_iff a).mpr ⟨by simpa [a] using hρ, ha_norm⟩
    have hsep := hT_sep a ha_mem
    have ha_im : |a.im| = T := by simp [a, him]
    rw [ha_im, sub_self, abs_zero] at hsep
    linarith [show (0 : ℝ) < 1 / (2 * (M : ℝ)) by positivity]
  have hlog_bd : Real.log (2 * R + 3) ≤ 2 * 5 * Real.sqrt K := by
    have hpos2R : 0 < 2 * R + 3 := by linarith
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos2R)
    rw [Real.log_sqrt hpos2R.le] at h1
    have hsq : Real.sqrt (2 * R + 3) ≤ 5 * Real.sqrt K := by
      have hle25 : 2 * R + 3 ≤ 25 * K := by linarith
      calc Real.sqrt (2 * R + 3) ≤ Real.sqrt (25 * K) := Real.sqrt_le_sqrt hle25
        _ = Real.sqrt (5 ^ 2) * Real.sqrt K := by
            rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_mul (by norm_num)]
        _ = 5 * Real.sqrt K := by rw [Real.sqrt_sq (by norm_num)]
    linarith
  have hKsqrt_ge1 : 1 ≤ K * Real.sqrt K := by
    have h2sq : 2 ≤ Real.sqrt K := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt K := Real.sqrt_le_sqrt (by linarith only [hK4])
    nlinarith only [hK4, h2sq]
  have hsum_bd :
      (2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 - Real.log ‖ξ (1 / 2 : ℂ)‖) / Real.log 2 ≤
        B₀ * (K * Real.sqrt K) := by
    have hneg : -Real.log ‖ξ (1 / 2 : ℂ)‖ ≤ cξ := le_max_right _ _
    have hnum : 2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 - Real.log ‖ξ (1 / 2 : ℂ)‖ ≤
        (2 * 17 * (2 * 5) + 15 + cξ) * (K * Real.sqrt K) := by
      have hprod : 2 * (2 * R + 3) * Real.log (2 * R + 3) ≤
          2 * 17 * (2 * 5) * (K * Real.sqrt K) := by
        have hnn : 0 ≤ Real.log (2 * R + 3) := Real.log_nonneg (by linarith only [hR_pos])
        have hm1 : (2 * R + 3) * Real.log (2 * R + 3) ≤
            (17 * K) * (2 * 5 * Real.sqrt K) :=
          mul_le_mul hR_hi hlog_bd hnn (by positivity)
        linarith only [hm1]
      nlinarith only [hprod, hneg, hcξ_nn, hKsqrt_ge1]
    rw [show B₀ * (K * Real.sqrt K) =
        ((2 * 17 * (2 * 5) + 15 + cξ) * (K * Real.sqrt K)) / Real.log 2 by simp [B₀]; ring]
    exact div_le_div_of_nonneg_right hnum hlog2_pos.le
  have hS_sum_bd :
      (∑ a ∈ S, (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℝ)) ≤
        B₀ * (K * Real.sqrt K) := by
    refine hS_sum.trans ?_
    refine le_trans ?_ hsum_bd
    exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
  have hcard_le_sum : (S.card : ℝ) ≤
      ∑ a ∈ S, (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℝ) := by
    calc (S.card : ℝ) = ∑ _a ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ S, (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have hξa : ξ ((1 / 2 : ℂ) + a) = 0 := ((hS_iff a).mp ha).1
          have hsh_an : AnalyticOnNhd ℂ (fun z ↦ ξ ((1 / 2 : ℂ) + z)) Set.univ :=
            (TauCeti.LFunctions.differentiable_zetaEntireCompletion.comp
              (differentiable_const _ |>.add differentiable_id)).differentiableOn.analyticOnNhd
                isOpen_univ
          have hne_top : analyticOrderAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a ≠ ⊤ := by
            intro htop
            have hglob := hsh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              isPreconnected_univ (Set.mem_univ a) (analyticOrderAt_eq_top.mp htop)
            have h0' := hglob (Set.mem_univ (-(1 / 2 : ℂ)))
            simp only [add_neg_cancel, ξ, TauCeti.LFunctions.zetaEntireCompletion_zero] at h0'
            exact one_ne_zero h0'
          have hne0 : analyticOrderAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a ≠ 0 :=
            analyticOrderAt_ne_zero.mpr ⟨hsh_an a (Set.mem_univ a), hξa⟩
          have hnat : analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a ≠ 0 := by
            intro hz
            apply hne0
            rw [← Nat.cast_analyticOrderNatAt hne_top, hz, Nat.cast_zero]
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnat
  have hM_bd : (M : ℝ) ≤ (B₀ + 1) * (K * Real.sqrt K) := by
    have hM_eq : (M : ℝ) = (S.card : ℝ) + 1 := by simp [M]
    nlinarith only [hM_eq, hcard_le_sum, hS_sum_bd, hKsqrt_ge1]
  have hbound_sign : ∀ (σ t : ℝ), -(1 / 2 : ℝ) ≤ σ → σ ≤ 2 → |t| = T →
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * K ^ 3 := by
    intro σ t hσ_lo hσ_hi ht_abs
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs_im_ne : s.im ≠ 0 := by
      intro h; rw [hs_im] at h; rw [h, abs_zero] at ht_abs; linarith only [hT_gt, hKpos, ht_abs]
    have hξs_ne : ξ s ≠ 0 := fun h ↦ hno s h (by rw [hs_im, ht_abs])
    have hζs_ne : riemannZeta s ≠ 0 := by
      intro hζ0
      by_cases hre : 0 < s.re
      · exact hξs_ne (zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero hζ0 hre)
      · push Not at hre
        exact riemannZeta_ne_zero_of_neg_three_quarters_le_re_of_le_zero
          (by linarith only [hs_re, hσ_lo]) hre hζ0
    set w : ℂ := s - (1 / 2 : ℂ)
    have hsw : (1 / 2 : ℂ) + w = s := by ring
    have hw_norm : ‖w‖ ≤ R / 4 := by
      have hw_re : |w.re| ≤ 3 / 2 := by
        rw [show w.re = σ - 1 / 2 by simp [w, s], abs_le]
        constructor <;> linarith only [hσ_lo, hσ_hi]
      have hw_im : |w.im| = T := by simp [w, s, ht_abs]
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 3 / 2 + T := by linarith only [hw_re, hw_im]
        _ ≤ R₀ / 4 := by linarith only [hT_lt, show R₀ = 5 * (K + 2) from rfl, hK4]
        _ ≤ R / 4 := by linarith only [hR_gt]
    have hBl := hBlaschke w hw_norm (by rwa [hsw])
    rw [hsw] at hBl
    have hBl_err :
        68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 - Real.log ‖ξ (1 / 2 : ℂ)‖) *
          ‖w‖ / R ^ 2 ≤ 68 * B₀ * K ^ 3 := by
      have hnum_le : 2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 - Real.log ‖ξ (1 / 2 : ℂ)‖ ≤
          B₀ * (K * Real.sqrt K) := by
        have hlog2_le1 : Real.log 2 ≤ 1 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hsum_bd hlog2_pos.le
        rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
        have hBpos : 0 ≤ B₀ * (K * Real.sqrt K) := by positivity
        nlinarith only [hmul, hlog2_le1, hBpos]
      have hwR : ‖w‖ / R ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : ‖w‖ ≤ R := by linarith only [hw_norm, hR_pos]
        have h2 : R ≤ R ^ 2 := by nlinarith only [hR_gt, hR₀4]
        linarith only [h1, h2]
      have hKsq : K * Real.sqrt K ≤ K ^ 3 := by
        have hsqle : Real.sqrt K ≤ K :=
          Real.sqrt_le_iff.mpr ⟨hKpos.le, by nlinarith only [hK4]⟩
        have hK2 : K ≤ K ^ 2 := by nlinarith only [hK4]
        have hK3 : K * K ≤ K ^ 3 := by
          have hpow : K ^ 3 = K * K ^ 2 := by ring
          nlinarith only [hK4, hK2, hpow]
        nlinarith only [hsqle, hK4, hK3]
      calc 68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 - Real.log ‖ξ (1 / 2 : ℂ)‖) *
            ‖w‖ / R ^ 2
          = 68 * (2 * (2 * R + 3) * Real.log (2 * R + 3) + 15 - Real.log ‖ξ (1 / 2 : ℂ)‖) *
            (‖w‖ / R ^ 2) := by ring
        _ ≤ 68 * (B₀ * (K * Real.sqrt K)) * 1 :=
            mul_le_mul (by linarith only [hnum_le]) hwR (by positivity) (by positivity)
        _ ≤ 68 * B₀ * K ^ 3 := by nlinarith only [hKsq, hB₀_pos]
    have hsum_norm :
        ‖∑ a ∈ S, (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℂ) / (w - a)‖ ≤
          2 * (B₀ + 1) ^ 2 * K ^ 3 := by
      calc ‖∑ a ∈ S, (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℂ) / (w - a)‖
          ≤ ∑ a ∈ S, ‖(analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℂ) / (w - a)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ S, (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℝ) * (2 * (M : ℝ)) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            rw [norm_div, Complex.norm_natCast]
            have hwa : 1 / (2 * (M : ℝ)) ≤ ‖w - a‖ := by
              have h1 := hT_sep a ha
              have h2 : abs (T - |a.im|) ≤ |w.im - a.im| := by
                rw [← show |w.im| = T by simp [w, s, ht_abs]]
                exact abs_abs_sub_abs_le_abs_sub w.im a.im
              have h3 : |w.im - a.im| ≤ ‖w - a‖ := by
                simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - a)
              linarith only [h1, h2, h3]
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [inv_le_comm₀ (by linarith [show (0 : ℝ) < 1 / (2 * (M : ℝ)) by positivity])
              (by positivity), inv_eq_one_div]
            exact hwa
        _ = (∑ a ∈ S, (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℝ)) * (2 * (M : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (B₀ * (K * Real.sqrt K)) * (2 * ((B₀ + 1) * (K * Real.sqrt K))) :=
            mul_le_mul hS_sum_bd (by linarith only [hM_bd]) (by positivity) (by positivity)
        _ = 2 * B₀ * (B₀ + 1) * (K ^ 2 * (Real.sqrt K) ^ 2) := by ring
        _ = 2 * B₀ * (B₀ + 1) * K ^ 3 := by rw [Real.sq_sqrt hKpos.le]; ring
        _ ≤ 2 * (B₀ + 1) ^ 2 * K ^ 3 := by
            have hK3pos : 0 < K ^ 3 := pow_pos hKpos 3
            nlinarith only [hB₀_pos, hK3pos]
    have hxi_norm : ‖logDeriv ξ s‖ ≤ (2 * (B₀ + 1) ^ 2 + 68 * B₀) * K ^ 3 := by
      set Zs : ℂ := ∑ a ∈ S,
        (analyticOrderNatAt (fun z ↦ ξ ((1 / 2 : ℂ) + z)) a : ℂ) / (w - a)
      have htri : ‖logDeriv ξ s‖ ≤ ‖logDeriv ξ s - Zs‖ + ‖Zs‖ := by
        simpa only [sub_add_cancel] using norm_add_le (logDeriv ξ s - Zs) Zs
      linarith only [htri, hBl, hBl_err, hsum_norm]
    have hpref : ‖xiPrefactorDerivAux s‖ ≤ 20 * K ^ 3 := by
      have h1 := norm_xiPrefactorDerivAux_le (s := s) (by rw [hs_re]; exact hσ_lo)
        (by rw [hs_re]; exact hσ_hi) (by rw [hs_im, ht_abs]; linarith only [hT_gt, hK4])
      rw [hs_im, ht_abs] at h1
      have hK2 : 16 ≤ K ^ 2 := by nlinarith only [hK4]
      have hK3 : K + 16 ≤ 20 * K ^ 3 := by
        have hpow : K ^ 3 = K * K ^ 2 := by ring
        nlinarith only [hK4, hK2, hpow]
      linarith only [h1, hT_lt, hK3]
    have hrel := logDeriv_zetaEntireCompletion_eq_add_logDeriv_zeta_aux hs_im_ne hζs_ne
    have hrew : logDeriv riemannZeta s = logDeriv ξ s - xiPrefactorDerivAux s := by
      linear_combination -hrel
    rw [hrew]
    calc ‖logDeriv ξ s - xiPrefactorDerivAux s‖
        ≤ ‖logDeriv ξ s‖ + ‖xiPrefactorDerivAux s‖ := norm_sub_le _ _
      _ ≤ (2 * (B₀ + 1) ^ 2 + 68 * B₀) * K ^ 3 + 20 * K ^ 3 := add_le_add hxi_norm hpref
      _ = C * K ^ 3 := by simp [C]; ring
  exact ⟨T, hT_gt, by linarith only [hT_lt, show K = (k : ℝ) + 4 from rfl], hno,
    fun σ hlo hhi ↦
      ⟨hbound_sign σ T hlo hhi (abs_of_pos (by linarith only [hT_gt, hKpos])),
        hbound_sign σ (-T) hlo hhi
          (by rw [abs_neg, abs_of_pos (by linarith only [hT_gt, hKpos])])⟩⟩

end

end ExplicitPrimeAbundancy
