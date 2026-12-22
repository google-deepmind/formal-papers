/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.GonekLeftLine
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.GonekRightLine
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.GonekTopLine
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Contour Integration Proof of the Gonek–Landau Uniform Explicit Formula

This module completes the proof of Gonek's (1993) uniform explicit formula for
`∑_{0 < γ ≤ T} x ^ ρ` under standard Lean axioms by combining the right-vertical-line estimate
(`GonekRightLine`), the top horizontal line estimate (`GonekTopLine`), the left
vertical line estimate (`GonekLeftLine`), and the rectangular residue theorem
(`TauCeti.Contour.classicalResidueTheorem_nullHomologous`) on `[1 - c, c] × [t₀, T']`.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.gonek_rect_contour_identity`: exact rectangular contour residue
  identity for `logDeriv riemannZeta s * x^s` on `[1 - c, c] × [t₀, T']`.
* `PaperLib.ZetaDerivativeMoments.exists_gonek_landau_bottom_line_bound`: uniform `O(x)` bound
  along a zero-free bottom horizontal line `Im s = t₀` (`1 < t₀`).
* `PaperLib.ZetaDerivativeMoments.gonek_landau_explicit_formula_of_sep`: uniform Gonek–Landau
  explicit formula parameterized by a prime-power separation distance `d > 0`.

## References

* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemporary Mathematics **143** (1993), 395–413, Theorem 1.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer-Verlag (1980), Chapter 17.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped ArithmeticFunction Topology Interval

namespace PaperLib.ZetaDerivativeMoments

private lemma rpow_one_add_inv_log_three_mul_le {x : ℝ} (hx : 1 < x) :
    x ^ (1 + 1 / Real.log (3 * x)) ≤ Real.exp 1 * x := by
  have hx_pos : 0 < x := by linarith
  have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ Real.log (3 * x) := Real.log_le_log hx_pos (by linarith)
  rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos]
  have hexp : Real.exp (Real.log x * (1 / Real.log (3 * x))) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_one_div, div_le_one hlog3x_pos]
    exact hlogx_le
  nlinarith


private lemma analyticAt_logDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    AnalyticAt ℂ (logDeriv f) z := by
  have heq : logDeriv f = fun w ↦ deriv f w / f w := funext fun w ↦ logDeriv_apply f w
  rw [heq]
  exact hf.deriv.div hf hne

private lemma meromorphicAt_riemannZeta (z : ℂ) : MeromorphicAt riemannZeta z := by
  by_cases hz : z = 1
  · subst hz
    have hgerm : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] (fun w : ℂ ↦ (w - 1)⁻¹ * riemannZeta₁ w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact riemannZeta_eq_inv_sub_mul hw
    exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
      (RiemannZeta.analyticAt_riemannZeta₁ 1).meromorphicAt).congr hgerm.symm
  · exact (analyticOn_riemannZeta z hz).meromorphicAt

private lemma zetaZeroOrder_eq_zeroMultiplicity {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    RiemannZeta.zetaZeroOrder ρ = RiemannZeta.PairCorrelation.zeroMultiplicity ρ := by
  have hgerm : riemannZeta₁ =ᶠ[𝓝 ρ] ((fun z : ℂ ↦ z - 1) * riemannZeta) := by
    filter_upwards [eventually_ne_nhds hρ1] with z hz
    change riemannZeta₁ z = (z - 1) * riemannZeta z
    rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have hord : analyticOrderAt riemannZeta₁ ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hgerm, analyticOrderAt_mul hlin hζ,
      hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add]
  have h1 : (analyticOrderAt riemannZeta ρ).map ((↑) : ℕ → ℤ) =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    rw [← hord, ← (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicOrderAt_eq,
      RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq ρ]
  rw [RiemannZeta.PairCorrelation.zeroMultiplicity_def, analyticOrderNatAt]
  cases h : analyticOrderAt riemannZeta ρ with
  | top => simp [h] at h1
  | coe n =>
    simp [h] at h1
    exact h1.symm

private lemma exists_zero_free_height_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t₀ : ℝ, a < t₀ ∧ t₀ < b ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t₀ := by
  set S : Finset ℝ := (RiemannZeta.PairCorrelation.zetaZerosIoc b).image Complex.im
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨t₀, ht₀_Ioo, ht₀_not⟩ := (hinf.sdiff S.finite_toSet).nonempty
  refine ⟨t₀, ht₀_Ioo.1, ht₀_Ioo.2, fun ρ hζ him ↦ ht₀_not ?_⟩
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, ?_, him⟩)
  exact RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr
    ⟨hζ, by linarith [ht₀_Ioo.1], by linarith [ht₀_Ioo.2]⟩

private lemma exists_good_top_height {T : ℝ} (hT : 10 ≤ T) :
    ∃ T' : ℝ, T < T' ∧ T' < T + 1 ∧
      RiemannZeta.PairCorrelation.zetaZerosIoc T' = RiemannZeta.PairCorrelation.zetaZerosIoc T ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T' := by
  set diff : Finset ℂ :=
    RiemannZeta.PairCorrelation.zetaZerosIoc (T + 1) \
      RiemannZeta.PairCorrelation.zetaZerosIoc T
  by_cases hne : diff.Nonempty
  · set m : ℝ := (diff.image Complex.im).min' (hne.image Complex.im)
    have hm_mem : m ∈ diff.image Complex.im := Finset.min'_mem _ _
    obtain ⟨ρ₀, hρ₀_diff, hρ₀_im⟩ := Finset.mem_image.mp hm_mem
    obtain ⟨hρ₀_T1, hρ₀_notT⟩ := Finset.mem_sdiff.mp hρ₀_diff
    obtain ⟨hζ₀, him₀_pos, him₀_le⟩ := RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ₀_T1
    have hT_lt_m : T < m := by
      by_contra hle; push Not at hle
      exact hρ₀_notT (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr
        ⟨hζ₀, him₀_pos, hρ₀_im.symm ▸ hle⟩)
    set T' : ℝ := (T + m) / 2
    have hTT' : T < T' := by dsimp only [T']; linarith
    have hT'm : T' < m := by dsimp only [T']; linarith
    have hT'1 : T' < T + 1 := lt_of_lt_of_le hT'm (hρ₀_im ▸ him₀_le)
    refine ⟨T', hTT', hT'1, ?_, fun ρ hζ him ↦ ?_⟩
    · refine Finset.Subset.antisymm ?_ (RiemannZeta.PairCorrelation.zetaZerosIoc_mono hTT'.le)
      intro ρ hρ
      by_contra hnot
      have hmem : ρ ∈ diff := Finset.mem_sdiff.mpr
        ⟨RiemannZeta.PairCorrelation.zetaZerosIoc_mono hT'1.le hρ, hnot⟩
      have hm_le : m ≤ ρ.im := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
      have hle_T' := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ).2.2
      linarith
    · have hmem : ρ ∈ diff := Finset.mem_sdiff.mpr
        ⟨RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζ, by linarith, by linarith⟩,
          fun h ↦ by linarith [(RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp h).2.2]⟩
      have hm_le : m ≤ ρ.im := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    set T' : ℝ := T + 1 / 2
    refine ⟨T', by dsimp only [T']; linarith, by dsimp only [T']; linarith, ?_, fun ρ hζ him ↦ ?_⟩
    · refine Finset.Subset.antisymm ?_ (RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by
        dsimp only [T']; linarith))
      intro ρ hρ
      by_contra hnot
      have hmem : ρ ∈ diff := Finset.mem_sdiff.mpr
        ⟨RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by dsimp only [T']; linarith) hρ, hnot⟩
      rw [hne] at hmem; exact Finset.notMem_empty _ hmem
    · have hmem : ρ ∈ diff := Finset.mem_sdiff.mpr
        ⟨RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr
            ⟨hζ, by dsimp only [T'] at him; linarith, by dsimp only [T'] at him; linarith⟩,
          fun h ↦ by
            have := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp h).2.2
            dsimp only [T'] at him; linarith⟩
      rw [hne] at hmem; exact Finset.notMem_empty _ hmem

private lemma meromorphicAt_gonekIntegrand {x : ℝ} (hx : 0 < x) (z : ℂ) :
    MeromorphicAt (fun s : ℂ ↦ logDeriv riemannZeta s * (x : ℂ) ^ s) z :=
  (meromorphicAt_riemannZeta z).logDeriv.mul
    ((Differentiable.const_cpow differentiable_id
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt z).meromorphicAt

private lemma residue_gonekIntegrand_eq {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun s : ℂ ↦ logDeriv riemannZeta s * (x : ℂ) ^ s) ρ =
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_gonekIntegrand hx ρ) ?_
  have hord : meromorphicOrderAt riemannZeta ρ =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt
        (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt]
    have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
      rw [hinv_an.meromorphicOrderAt_eq,
        hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
      rfl
    rw [hinv0, zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart
      (meromorphicAt_riemannZeta ρ) hord
  have hlogg_an : AnalyticAt ℂ (logDeriv g) ρ := analyticAt_logDeriv hg_an hg_ne
  have hpow_cont : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z) ρ :=
    (Differentiable.const_cpow differentiable_id
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt
  have hf_cont : ContinuousAt
      (fun z : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z) * (x : ℂ) ^ z) ρ :=
    (continuousAt_const.add
      ((continuousAt_id.sub continuousAt_const).mul hlogg_an.continuousAt)).mul
      hpow_cont
  have hlim : Tendsto
      (fun z : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z) * (x : ℂ) ^ z)
      (𝓝[≠] ρ) (𝓝 ((RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ)) := by
    have h : Tendsto
        (fun z : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z) * (x : ℂ) ^ z)
        (𝓝[≠] ρ)
        (𝓝 (((RiemannZeta.zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ) * (x : ℂ) ^ ρ)) :=
      hf_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : ((RiemannZeta.zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ) * (x : ℂ) ^ ρ =
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ := by
      rw [zetaZeroOrder_eq_zeroMultiplicity hρ1]; ring
    rwa [hval] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hsubρ : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hgz' : logDeriv riemannZeta z =
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']
  field_simp [hsubρ]

/-- Exact rectangular contour residue identity for `F(s) = logDeriv riemannZeta s * x ^ s` on
`[1 - c, c] × [t₀, T']` (`1 < x`, `1 < t₀ < T'`) with zero-free horizontal sides. -/
theorem gonek_rect_contour_identity {x t₀ T' : ℝ} (hx : 1 < x)
    (ht₀1 : 1 < t₀) (ht₀T' : t₀ < T')
    (hno_t₀ : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t₀)
    (hno_T' : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T') :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    let F : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s * (x : ℂ) ^ s
    (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T' \
        RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F ((c : ℂ) + (t : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (T' : ℂ) * I)) := by
  have hx_pos : 0 < x := by linarith
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog3x_gt1)]
  set F : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s * (x : ℂ) ^ s
  set z_bl : ℂ := ((1 - c : ℝ) : ℂ) + (t₀ : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hz_re : z_bl.re = 1 - c := by simp [z_bl]
  have hz_im : z_bl.im = t₀ := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (1 - c - 1) (c + 1) ×ℂ Set.Ioo (t₀ / 2) (T' + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
      ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := RiemannZeta.PairCorrelation.zetaZerosIoc (T' + 1)
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro s ⟨hsU, hsS⟩
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im] at hsU; linarith [hsU.2.1]
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hsS (Finset.mem_coe.mpr
      (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr
        ⟨h0, by linarith [hsU.2.1], hsU.2.2.le⟩))
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) s :=
      analyticAt_logDeriv (analyticOn_riemannZeta s hs1) hζs
    have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
      Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr hx_pos.ne')) s
    exact (hlog_an.differentiableAt.mul hpow_diff).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    have hfr := Complex.frontier_rectangle z_bl w_tr
    rw [hfr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    have hs_mem := Finset.mem_coe.mp hmem
    obtain ⟨hζ, _, _⟩ := RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hs_mem
    have hre0 := RiemannZeta.PairCorrelation.re_pos_of_mem_zetaZerosIoc hs_mem
    have hre1 := RiemannZeta.PairCorrelation.re_lt_one_of_mem_zetaZerosIoc hs_mem
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
    · exact hno_t₀ s hζ him
    · exact hno_T' s hζ him
    · linarith
    · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsub : RiemannZeta.PairCorrelation.zetaZerosIoc T' \
      RiemannZeta.PairCorrelation.zetaZerosIoc t₀ ⊆ S_all := fun ρ hρ ↦
    RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by linarith) (Finset.mem_sdiff.mp hρ).1
  have hsum_res : ∑ ρ ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
        TauCeti.Contour.residue F ρ =
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T' \
        RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hρT', hnot_t₀⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨hζ, him_pos, him_le⟩ := RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρT'
      have hre0 := RiemannZeta.PairCorrelation.re_pos_of_mem_zetaZerosIoc hρT'
      have hre1 := RiemannZeta.PairCorrelation.re_lt_one_of_mem_zetaZerosIoc hρT'
      have him_gt : t₀ < ρ.im := by
        by_contra hle; push Not at hle
        exact hnot_t₀ (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζ, him_pos, hle⟩)
      have him_lt : ρ.im < T' := lt_of_le_of_ne him_le (hno_T' ρ hζ)
      have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, ⟨him_gt, him_lt⟩⟩)
      rw [hwρ, one_mul, residue_gonekIntegrand_eq hx_pos
        (RiemannZeta.PairCorrelation.ne_one_of_mem_zetaZerosIoc hρT')]
    · intro ρ hρ hnot
      obtain ⟨hζ, him_pos, _⟩ := RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ
      have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := by
        intro hmem
        rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
          Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
        have him_ne_t₀ := hno_t₀ ρ hζ
        have him_gt : t₀ < ρ.im := lt_of_le_of_ne hmem.2.1 him_ne_t₀.symm
        exact hnot (Finset.mem_sdiff.mpr
          ⟨RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζ, him_pos, hmem.2.2⟩,
            fun h ↦ by linarith [(RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp h).2.2]⟩)
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int] at hres
  simp only [smul_eq_mul] at hres
  rw [hsum_res] at hres
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hmul := congrArg (fun u ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * u) hres
  rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  rw [← hmul]
  have hI_cancel : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [mul_sub, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, hI_cancel]
  ring

/-- Uniform `O(x)` bound for a zero-free bottom horizontal contour integral along `Im s = t₀`
(`1 < t₀`). -/
theorem exists_gonek_landau_bottom_line_bound {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hno₀ : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t₀) :
    ∃ C > 0, ∀ {x : ℝ}, 1 < x →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      ‖∫ σ in (1 - c)..c,
          logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I) *
            (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ C * x := by
  have hbot_cont : ContinuousOn
      (fun σ : ℝ ↦ ‖logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)‖) (Set.Icc (-1 : ℝ) 2) := by
    refine ContinuousOn.norm fun σ _ ↦ ?_
    set s : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp [s] at this; linarith
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hno₀ s h0 (by simp [s])
    exact ((analyticAt_logDeriv (analyticOn_riemannZeta s hs1) hζs).continuousAt.comp
      (f := fun u : ℝ ↦ (u : ℂ) + (t₀ : ℂ) * I)
      (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hbot_cont
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  refine ⟨3 * Real.exp 1 * M, by positivity, fun {x} hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog3x_gt1)]
  have hc_lt2 : c < 2 := by
    have : 1 / Real.log (3 * x) < 1 := (div_lt_one (zero_lt_one.trans hlog3x_gt1)).mpr hlog3x_gt1
    dsimp only [c]; linarith
  have hxc_le : x ^ c ≤ Real.exp 1 * x := rpow_one_add_inv_log_three_mul_le hx1
  have hpt : ∀ σ ∈ Set.uIoc (1 - c) c,
      ‖logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤
        Real.exp 1 * M * x := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have h1 : ‖logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ M := by
      have h := hM₀ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left M₀ 1)
    have h2 : ‖(x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ Real.exp 1 * x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact (Real.rpow_le_rpow_of_exponent_le hx1.le hσ.2).trans hxc_le
    rw [norm_mul]
    calc _ ≤ M * (Real.exp 1 * x) := mul_le_mul h1 h2 (norm_nonneg _) hM_pos.le
      _ = Real.exp 1 * M * x := by ring
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |c - (1 - c)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc _ ≤ Real.exp 1 * M * x * |c - (1 - c)| := h1
    _ ≤ Real.exp 1 * M * x * 3 := by gcongr
    _ = 3 * Real.exp 1 * M * x := by ring

/-! ## Section 4: Main Theorem Assembly -/

/-- **Gonek–Landau uniform explicit formula** parameterized by a prime-power separation bound
`d > 0`: uniformly for `1 < x`, `2 ≤ T`, and any `d > 0` with `d ≤ |x - p ^ r|` for every
prime power `p ^ r ≠ x`,
`‖∑_{0 < γ ≤ T} m_ρ x^ρ + (T / 2π) Λ(x)‖ ≤
  C * (x log(2xT) log log(3x) + log x min(T, x / d) + log(2T) min(T, 1 / log x))`. -/
theorem gonek_landau_explicit_formula_of_sep :
    ∃ C > 0, ∀ {x T d : ℝ}, 1 < x → 2 ≤ T → 0 < d →
      (∀ (p r : ℕ), p.Prime → 1 ≤ r → ((p ^ r : ℕ) : ℝ) ≠ x →
        d ≤ |x - ((p ^ r : ℕ) : ℝ)|) →
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
        ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / d) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by
  obtain ⟨C_R, hC_R, hRight⟩ := exists_gonek_landau_right_line_bound
  obtain ⟨C_T, hC_T, hTop⟩ := exists_gonek_landau_top_line_bound
  obtain ⟨C_L, hC_L, hLeft⟩ := exists_gonek_landau_left_line_bound
  obtain ⟨t₀, ht₀1, ht₀2, hno_t₀⟩ := exists_zero_free_height_Ioo (a := 1) (b := 2)
    one_pos one_lt_two
  obtain ⟨C_bot, hC_bot, hBot⟩ := exists_gonek_landau_bottom_line_bound ht₀1 hno_t₀
  have hll3_pos : 0 < Real.log (Real.log 3) :=
    Real.log_pos (by
      have h : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  have hN10_nn : 0 ≤ RiemannZeta.PairCorrelation.zeroCount 10 :=
    RiemannZeta.PairCorrelation.zeroCount_nonneg 10
  have hN2_nn : 0 ≤ RiemannZeta.PairCorrelation.zeroCount 2 :=
    RiemannZeta.PairCorrelation.zeroCount_nonneg 2
  set K_small : ℝ := (RiemannZeta.PairCorrelation.zeroCount 10 + 10 / (2 * Real.pi)) /
      Real.log (Real.log 3)
  set K_close : ℝ := 2 * (1 / (2 * Real.pi) + 26)
  set K_bot : ℝ := (RiemannZeta.PairCorrelation.zeroCount 2 +
      C_bot / (2 * Real.pi)) / Real.log (Real.log 3)
  set C_main : ℝ := C_R + (C_L + C_T) / (2 * Real.pi) + K_bot
  set C_tot : ℝ := max (max K_small K_close) C_main + 1
  refine ⟨C_tot, by positivity, fun {x T d} hx1 hT hd hsep ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hll3x_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have hll3x_pos : 0 < Real.log (Real.log (3 * x)) := hll3_pos.trans_le hll3x_ge
  have h1_le_ll : 1 ≤ Real.log (Real.log (3 * x)) / Real.log (Real.log 3) :=
    (one_le_div hll3_pos).mpr hll3x_ge
  have hlog2xT_gt1 : 1 < Real.log (2 * x * T) := by
    have h : Real.exp 1 < 2 * x * T := by nlinarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hlog2T_gt1 : 1 < Real.log (2 * T) := by
    have h : Real.exp 1 < 2 * T := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hterm1_nn : 0 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by positivity
  have hterm2_nn : 0 ≤ Real.log x * min T (x / d) :=
    mul_nonneg hlogx_pos.le (le_min (by linarith) (by positivity))
  have hterm3_nn : 0 ≤ Real.log (2 * T) * min T (1 / Real.log x) :=
    mul_nonneg (zero_lt_one.trans hlog2T_gt1).le (le_min (by linarith) (by positivity))
  have hRHS_nn : 0 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
      Real.log x * min T (x / d) + Real.log (2 * T) * min T (1 / Real.log x) := by linarith
  -- Generic triangle bound for `‖∑_{0 < γ ≤ U} m_ρ x^ρ‖ ≤ x * zeroCount U`.
  have hsum_le_N : ∀ U : ℝ, ‖∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
      x * RiemannZeta.PairCorrelation.zeroCount U := by
    intro U
    calc ‖∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U, _‖
        ≤ ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U,
            ‖(RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc U,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * x := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
          have hre1 := RiemannZeta.PairCorrelation.re_lt_one_of_mem_zetaZerosIoc hρ
          have hpow : x ^ ρ.re ≤ x := by
            calc x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hre1.le
              _ = x := Real.rpow_one x
          exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = x * RiemannZeta.PairCorrelation.zeroCount U := by
          rw [← Finset.sum_mul, mul_comm, RiemannZeta.PairCorrelation.zeroCount_def]
  -- Regime 1: `2 ≤ T < 10`.
  by_cases hT10 : T < 10
  · have hΛ_le : RiemannZeta.DerivativeMoments.vonMangoldtReal x ≤ x := by
      have h1 : RiemannZeta.DerivativeMoments.vonMangoldtReal x ≤ Real.log x := by
        by_cases hnat : ∃ m : ℕ, (m : ℝ) = x
        · obtain ⟨m, hm⟩ := hnat
          rw [← hm, RiemannZeta.DerivativeMoments.vonMangoldtReal_natCast]
          exact ArithmeticFunction.vonMangoldt_le_log
        · rw [RiemannZeta.DerivativeMoments.vonMangoldtReal_of_not_exists_natCast hnat]
          exact hlogx_pos.le
      exact h1.trans (by linarith [Real.log_le_sub_one_of_pos hx_pos])
    have hNT_le : RiemannZeta.PairCorrelation.zeroCount T ≤
        RiemannZeta.PairCorrelation.zeroCount 10 :=
      RiemannZeta.PairCorrelation.zeroCount_mono hT10.le
    have htri : ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
          ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        (RiemannZeta.PairCorrelation.zeroCount 10 + 10 / (2 * Real.pi)) * x := by
      have hΛ_nn : 0 ≤ RiemannZeta.DerivativeMoments.vonMangoldtReal x := by
        by_cases hnat : ∃ m : ℕ, (m : ℝ) = x
        · obtain ⟨m, hm⟩ := hnat
          rw [← hm, RiemannZeta.DerivativeMoments.vonMangoldtReal_natCast]
          exact ArithmeticFunction.vonMangoldt_nonneg
        · rw [RiemannZeta.DerivativeMoments.vonMangoldtReal_of_not_exists_natCast hnat]
      calc _ ≤ ‖∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ +
            ‖((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ :=
          norm_add_le _ _
        _ ≤ x * RiemannZeta.PairCorrelation.zeroCount T +
            (T / (2 * Real.pi)) * RiemannZeta.DerivativeMoments.vonMangoldtReal x := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact add_le_add (hsum_le_N T) le_rfl
        _ ≤ x * RiemannZeta.PairCorrelation.zeroCount 10 + (10 / (2 * Real.pi)) * x := by
          gcongr
        _ = (RiemannZeta.PairCorrelation.zeroCount 10 + 10 / (2 * Real.pi)) * x := by ring
    have hK_le : (RiemannZeta.PairCorrelation.zeroCount 10 + 10 / (2 * Real.pi)) * x ≤
        K_small * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
      dsimp only [K_small]
      calc _ = (RiemannZeta.PairCorrelation.zeroCount 10 + 10 / (2 * Real.pi)) * (x * 1 * 1) := by
            ring
        _ ≤ (RiemannZeta.PairCorrelation.zeroCount 10 + 10 / (2 * Real.pi)) *
              (x * Real.log (2 * x * T) *
                (Real.log (Real.log (3 * x)) / Real.log (Real.log 3))) := by
            gcongr
        _ = _ := by ring
    have hC : K_small ≤ C_tot := by
      dsimp only [C_tot]; linarith [le_max_left K_small K_close,
        le_max_left (max K_small K_close) C_main]
    calc _ ≤ K_small * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) :=
          htri.trans hK_le
      _ ≤ C_tot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) :=
          mul_le_mul_of_nonneg_right hC hterm1_nn
      _ ≤ C_tot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log x * min T (x / d) + Real.log (2 * T) * min T (1 / Real.log x)) := by
          gcongr; linarith
  push Not at hT10
  -- Regime 2: `T ≥ 10` and `Real.log x ≤ 1 / T` (so `x < 2`, `Λ(x) = 0`, `min T (1/log x) = T`).
  by_cases hclose : Real.log x ≤ 1 / T
  · have hx_lt2 : x < 2 := by
      have h1 : Real.log x < Real.log 2 := by
        have h2 : (1 : ℝ) / T ≤ 1 / 10 := by gcongr
        have h3 : (1 / 10 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        linarith
      exact (Real.log_lt_log_iff hx_pos two_pos).mp h1
    have hΛ0 : RiemannZeta.DerivativeMoments.vonMangoldtReal x = 0 := by
      by_cases hnat : ∃ m : ℕ, (m : ℝ) = x
      · obtain ⟨m, hm⟩ := hnat
        have hm1 : 1 < m := by exact_mod_cast (hm.symm ▸ hx1 : (1 : ℝ) < (m : ℝ))
        have hm2 : m < 2 := by exact_mod_cast (hm.symm ▸ hx_lt2 : (m : ℝ) < (2 : ℝ))
        omega
      · exact RiemannZeta.DerivativeMoments.vonMangoldtReal_of_not_exists_natCast hnat
    have hNT : RiemannZeta.PairCorrelation.zeroCount T ≤
        (1 / (2 * Real.pi) + 26) * T * Real.log (2 * T) := by
      have hrv := (abs_le.mp (RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le hT10)).2
      have hlog_le : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log (2 * T) := by
        have h1 : 1 ≤ 2 * Real.pi * Real.exp 1 := by nlinarith [Real.two_le_pi, Real.exp_one_gt_d9]
        exact Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
      have hlogT_le : Real.log T ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
      have h1_le_T : 1 ≤ T * Real.log (2 * T) := by nlinarith
      have h4_22 : 4 * Real.log T + 22 ≤ 26 * T * Real.log (2 * T) := by nlinarith
      have hmain_le : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
          (1 / (2 * Real.pi)) * T * Real.log (2 * T) := by
        have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ T / (2 * Real.pi))
        linarith [show (T / (2 * Real.pi)) * Real.log (2 * T) =
          (1 / (2 * Real.pi)) * T * Real.log (2 * T) by ring]
      linarith
    have hmin_eq : min T (1 / Real.log x) = T :=
      min_eq_left ((le_div_iff₀ hlogx_pos).mpr (by
        have := (le_div_iff₀ (by linarith : 0 < T)).mp hclose; linarith))
    have hC : K_close ≤ C_tot := by
      dsimp only [C_tot]; linarith [le_max_right K_small K_close,
        le_max_left (max K_small K_close) C_main]
    rw [hΛ0, mul_zero, Complex.ofReal_zero, add_zero]
    calc ‖∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖
        ≤ x * RiemannZeta.PairCorrelation.zeroCount T := hsum_le_N T
      _ ≤ 2 * ((1 / (2 * Real.pi) + 26) * T * Real.log (2 * T)) := by
          gcongr
          exact RiemannZeta.PairCorrelation.zeroCount_nonneg T
      _ = K_close * (Real.log (2 * T) * min T (1 / Real.log x)) := by
          rw [hmin_eq]; dsimp only [K_close]; ring
      _ ≤ C_tot * (Real.log (2 * T) * min T (1 / Real.log x)) :=
          mul_le_mul_of_nonneg_right hC hterm3_nn
      _ ≤ C_tot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log x * min T (x / d) + Real.log (2 * T) * min T (1 / Real.log x)) := by
          gcongr; linarith
  -- Regime 3 (main regime): `T ≥ 10`.
  obtain ⟨T', hTT', hT'1, hzeros_eq, hno_T'⟩ := exists_good_top_height hT10
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog3x_gt1)]
  have hc_lt2 : c < 2 := by
    have : 1 / Real.log (3 * x) < 1 := (div_lt_one (zero_lt_one.trans hlog3x_gt1)).mpr hlog3x_gt1
    dsimp only [c]; linarith
  have hxc_le : x ^ c ≤ Real.exp 1 * x := rpow_one_add_inv_log_three_mul_le hx1
  have hrect := gonek_rect_contour_identity hx1 ht₀1 (by linarith) hno_t₀ hno_T'
  set F : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s * (x : ℂ) ^ s
  -- Split `zetaZerosIoc T = zetaZerosIoc T'` into `(zetaZerosIoc T' \ zetaZerosIoc t₀)` and `t₀`.
  have hsub_t₀ : RiemannZeta.PairCorrelation.zetaZerosIoc t₀ ⊆
      RiemannZeta.PairCorrelation.zetaZerosIoc T' :=
    RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by linarith)
  have hsum_split :
      (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) =
        (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T' \
            RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
        (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) := by
    rw [← hzeros_eq, ← Finset.sum_sdiff hsub_t₀]
  have halg :
      (∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
        ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F ((c : ℂ) + (t : ℂ) * I)) +
        ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (T' : ℂ) * I)) +
      ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)) +
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) := by
    rw [hsum_split, hrect]; ring
  -- Edge bounds.
  have hR_bd := hRight hx1 hT10 ht₀1.le ht₀2.le hTT'.le hT'1.le hd hsep
  have hL_bd := hLeft hx1 hT10 ht₀1.le ht₀2.le hTT'.le hT'1.le
  have hT_bd := hTop hx1 hT10 hTT'.le hT'1.le hno_T'
  have hbot_int_bd : ‖∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ C_bot * x :=
    hBot hx1
  have h2pi_norm : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2piI_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hbot_tot :
      ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)) +
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
      K_bot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
    have h1 : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)) +
          ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
        (RiemannZeta.PairCorrelation.zeroCount 2 + C_bot / (2 * Real.pi)) * x := by
      calc _ ≤ ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I))‖ +
            ‖∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ :=
            norm_add_le _ _
        _ ≤ (2 * Real.pi)⁻¹ * (C_bot * x) +
            x * RiemannZeta.PairCorrelation.zeroCount t₀ := by
            rw [norm_mul, h2piI_norm]
            exact add_le_add (mul_le_mul_of_nonneg_left hbot_int_bd (by positivity)) (hsum_le_N t₀)
        _ ≤ (2 * Real.pi)⁻¹ * (C_bot * x) +
            x * RiemannZeta.PairCorrelation.zeroCount 2 := by
            gcongr; exact RiemannZeta.PairCorrelation.zeroCount_mono ht₀2.le
        _ = (RiemannZeta.PairCorrelation.zeroCount 2 + C_bot / (2 * Real.pi)) * x := by ring
    refine h1.trans ?_
    dsimp only [K_bot]
    calc _ = (RiemannZeta.PairCorrelation.zeroCount 2 +
            C_bot / (2 * Real.pi)) * (x * 1 * 1) := by ring
      _ ≤ (RiemannZeta.PairCorrelation.zeroCount 2 + C_bot / (2 * Real.pi)) *
            (x * Real.log (2 * x * T) *
              (Real.log (Real.log (3 * x)) / Real.log (Real.log 3))) := by
          gcongr
      _ = _ := by ring
  -- Combine all 4 contour contributions.
  have htri4 :
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
        ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ ≤
      C_main * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
        Real.log x * min T (x / d) + Real.log (2 * T) * min T (1 / Real.log x)) := by
    rw [halg]
    have hstep1 :
        ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F ((c : ℂ) + (t : ℂ) * I)) +
            ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) -
          (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (T' : ℂ) * I)) +
          ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)) +
            ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
              (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ)‖ ≤
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F ((c : ℂ) + (t : ℂ) * I)) +
          ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)‖ +
        (2 * Real.pi)⁻¹ * ‖∫ t in t₀..T', F (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ +
        (2 * Real.pi)⁻¹ * ‖∫ σ in (1 - c)..c, F ((σ : ℂ) + (T' : ℂ) * I)‖ +
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)) +
          ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ := by
      have h1 := norm_add_le
        ((((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F ((c : ℂ) + (t : ℂ) * I)) +
            ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) -
          (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (T' : ℂ) * I)))
        ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (t₀ : ℂ) * I)) +
          ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
            (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ)
      have h2 := norm_sub_le
        ((((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F ((c : ℂ) + (t : ℂ) * I)) +
            ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)))
        ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - c)..c, F ((σ : ℂ) + (T' : ℂ) * I)))
      have h3 := norm_sub_le
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F ((c : ℂ) + (t : ℂ) * I)) +
          ((T / (2 * Real.pi) * RiemannZeta.DerivativeMoments.vonMangoldtReal x : ℝ) : ℂ))
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in t₀..T', F (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)))
      rw [norm_mul, h2piI_norm] at h2
      rw [norm_mul, h2pi_norm] at h3
      linarith
    have hL_scaled := mul_le_mul_of_nonneg_left hL_bd (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have hT_scaled := mul_le_mul_of_nonneg_left hT_bd (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have hsum_bd :
        C_R * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log x * min T (x / d)) +
        (2 * Real.pi)⁻¹ * (C_L * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log (2 * T) * min T (1 / Real.log x))) +
        (2 * Real.pi)⁻¹ * (C_T * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) +
        K_bot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) ≤
        C_main * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / d) + Real.log (2 * T) * min T (1 / Real.log x)) := by
      have hC_R_le : C_R ≤ C_main := by
        dsimp only [C_main]; linarith [show 0 ≤ (C_L + C_T) / (2 * Real.pi) + K_bot by positivity]
      have hC_L_le : (2 * Real.pi)⁻¹ * C_L ≤ C_main := by
        dsimp only [C_main]
        have : (2 * Real.pi)⁻¹ * C_L ≤ (C_L + C_T) / (2 * Real.pi) := by
          rw [div_eq_inv_mul]; gcongr; linarith
        linarith [show 0 ≤ C_R + K_bot by positivity]
      have hrew :
          C_R * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
              Real.log x * min T (x / d)) +
          (2 * Real.pi)⁻¹ * (C_L * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
              Real.log (2 * T) * min T (1 / Real.log x))) +
          (2 * Real.pi)⁻¹ * (C_T * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) +
          K_bot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) =
          C_main * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
          C_R * (Real.log x * min T (x / d)) +
          ((2 * Real.pi)⁻¹ * C_L) * (Real.log (2 * T) * min T (1 / Real.log x)) := by
        dsimp only [C_main]; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_right hC_R_le hterm2_nn
      have h2 := mul_le_mul_of_nonneg_right hC_L_le hterm3_nn
      linarith
    linarith
  have hC : C_main ≤ C_tot := by
    dsimp only [C_tot]; linarith [le_max_right (max K_small K_close) C_main]
  exact htri4.trans (mul_le_mul_of_nonneg_right hC hRHS_nn)

end PaperLib.ZetaDerivativeMoments
