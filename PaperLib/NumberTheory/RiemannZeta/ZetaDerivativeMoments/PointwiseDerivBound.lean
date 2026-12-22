/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PerronSquared
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.SelbergContour
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Conditional Pointwise Upper Bound for `deriv riemannZeta`

Assuming the Riemann hypothesis, this module proves the general Soundararajan–Milinovich–Kirila
pointwise upper bound for `‖deriv riemannZeta ρ‖` at critical-strip zeros
`ρ ∈ zetaZerosIoc (2 * T) \ zetaZerosIoc T` in terms of smoothed Dirichlet polynomials of length
`x ∈ [exp 2, T ^ 2]`, proved under standard Lean axioms.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.exists_norm_deriv_riemannZeta_le_exp_sum`: general RH pointwise
  bound on `‖deriv riemannZeta ρ‖` for any `exp 2 ≤ x ≤ T ^ 2`.

## References

* K. Soundararajan (2009), *Moments of the Riemann zeta function*, *Annals of Mathematics*
  170(2), 981–993, DOI: `10.4007/annals.2009.170.981`.
* S. Kirila (2020), *An upper bound for discrete moments of the derivative of the Riemann
  zeta-function*, *Mathematika* 66(2), 475–497, DOI: `10.1112/mtk.12008`, Lemma 5.1.

*:

 (`exists_norm_deriv_riemannZeta_le_exp_sum`).
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Metric Real
open scoped ArithmeticFunction Interval Topology

namespace PaperLib.ZetaDerivativeMoments

private lemma pointwise_contour_shift_bound (hRH : RiemannHypothesis)
    {C_hor C_left T x γ H₀ H σ₀ σ : ℝ}
    (hC_hor : 0 < C_hor) (hC_left : 0 < C_left)
    (hleft : ∀ t : ℝ, ‖logDeriv riemannZeta (-1 / 2 + (t : ℂ) * I)‖ ≤ C_left * Real.log (|t| + 2))
    (hT : 10 ≤ T) (hx_hi : x ≤ T ^ 2)
    (hγ_gt : T < γ) (hγ_le : γ ≤ 2 * T) (hγ_pos : 0 < γ)
    (hx_pos : 0 < x) (hx_ge4 : 4 ≤ x) (hlogx_ge2 : 2 ≤ Real.log x) (hlogx_pos : 0 < Real.log x)
    (hlogT_pos : 0 < Real.log T) (hσ₀_gt : 1 / 2 < σ₀) (hσ : σ ∈ Set.Icc σ₀ 2)
    (hH_gt_4T : 8 * T + 10 ≤ H) (hH_ge_x4 : x ^ 4 + 10 ≤ H)
    (hH_sub_γ : H / 2 ≤ H - γ) (hH_pos : 0 < H)
    (hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ H)
    (hhor_bd : ∀ u : ℝ, -1 / 2 ≤ u → u ≤ 3 →
      ‖logDeriv riemannZeta ((u : ℂ) + (H : ℂ) * I)‖ ≤ C_hor * Real.log H₀ ^ 2 ∧
      ‖logDeriv riemannZeta ((u : ℂ) - (H : ℂ) * I)‖ ≤ C_hor * Real.log H₀ ^ 2)
    (hx3_logH₀_div : x ^ 3 * Real.log H₀ ^ 2 / H ^ 2 ≤ 1) :
    (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (Λ n / (n : ℝ) ^ σ) * (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (γ * Real.log n)) -
      (∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
        (RiemannZeta.zetaZeroOrder ρ' : ℝ) *
          ((((x : ℂ) ^ (ρ' - ((σ : ℂ) + (γ : ℂ) * I)) - 1) /
            ((ρ' - ((σ : ℂ) + (γ : ℂ) * I)) ^ 2 * (Real.log x : ℂ)))).re) ≤
      (16 + 40 * C_hor + 64 * C_left + 1) + 16 * C_left * Real.log T / Real.log x := by
  set C_err : ℝ := 16 + 40 * C_hor + 64 * C_left + 1
  set Main : ℝ → ℝ := fun u ↦
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (Λ n / (n : ℝ) ^ u) * (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (γ * Real.log n)
  set Zsum : ℝ → ℝ := fun u ↦
    ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
      (RiemannZeta.zetaZeroOrder ρ' : ℝ) *
        ((((x : ℂ) ^ (ρ' - ((u : ℂ) + (γ : ℂ) * I)) - 1) /
          ((ρ' - ((u : ℂ) + (γ : ℂ) * I)) ^ 2 * (Real.log x : ℂ)))).re
  change (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re - Main σ - Zsum σ ≤
    C_err + 16 * C_left * Real.log T / Real.log x
  set s : ℂ := (σ : ℂ) + (γ : ℂ) * I
  set K₁ : ℂ → ℂ := fun w ↦ ((x : ℂ) ^ w - 1) / (w ^ 2 * (Real.log x : ℂ))
  set F : ℂ → ℂ := fun z ↦ -logDeriv riemannZeta z * K₁ (z - s)
  set z_bl : ℂ := (-1 / 2 : ℂ) - (H : ℂ) * I
  set w_tr : ℂ := (3 : ℂ) + (H : ℂ) * I
  have hz_re : z_bl.re = -1 / 2 := by simp [z_bl]
  have hz_im : z_bl.im = -H := by simp [z_bl]
  have hw_re : w_tr.re = 3 := by simp [w_tr]
  have hw_im : w_tr.im = H := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-1 : ℝ) 4 ×ℂ Set.Ioo (-(H + 1)) (H + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro z hz
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by rw [hz_re, hw_re]; norm_num),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hz
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hz.1.1, hz_re], by linarith [hz.1.2, hw_re]⟩,
      ⟨by linarith [hz.2.1, hz_im], by linarith [hz.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := insert s (insert 1 (RiemannZeta.zetaZerosInBox (-1) (H + 1)))
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = γ := by simp [s]
  have hK₁_mero : ∀ z : ℂ, MeromorphicAt (fun w : ℂ ↦ K₁ (w - s)) z := fun z ↦ by
    have hpow : AnalyticAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (w - s)) z :=
      (Differentiable.const_cpow (differentiable_id.sub_const s)
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).analyticAt z
    exact (hpow.sub analyticAt_const).meromorphicAt.div
      (((analyticAt_id.sub analyticAt_const).pow 2).mul analyticAt_const).meromorphicAt
  have hF_mero : ∀ z : ℂ, MeromorphicAt F z := fun z ↦
    (meromorphicAt_logDeriv_riemannZeta z).neg.mul (hK₁_mero z)
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro z hz
    obtain ⟨hzU, hzS⟩ := hz
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hzU
    have hzs : z ≠ s := fun h ↦
      hzS (Finset.mem_coe.mpr (by rw [h]; exact Finset.mem_insert_self _ _))
    have hz1 : z ≠ 1 := fun h ↦ hzS (Finset.mem_coe.mpr (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hζz : riemannZeta z ≠ 0 := by
      intro h0
      apply hzS
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      rw [RiemannZeta.mem_zetaZerosInBox]
      have hre1 : z.re ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact riemannZeta_ne_zero_of_one_le_re hgt.le h0
      exact ⟨h0, hzU.1.1.le, hre1, abs_le.mpr ⟨hzU.2.1.le, hzU.2.2.le⟩⟩
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) z :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta z hz1) hζz
    have hK₁_diff : DifferentiableAt ℂ (fun w : ℂ ↦ K₁ (w - s)) z := by
      have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (w - s)) z :=
        (Differentiable.const_cpow (differentiable_id.sub_const s)
          (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) z
      have hden_ne : (z - s) ^ 2 * (Real.log x : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hzs)) (ofReal_ne_zero.mpr hlogx_pos.ne')
      exact (hpow.sub_const 1).div
        (((differentiableAt_id.sub_const s).pow 2).mul_const _) hden_ne
    exact (hlog_an.differentiableAt.neg.mul hK₁_diff).differentiableWithinAt
  have hfront_off : ∀ z ∈ frontier (Complex.Rectangle z_bl w_tr), z ∉ (S_all : Set ℂ) := by
    intro z hz hmem
    have hfr := Complex.frontier_rectangle z_bl w_tr
    rw [hfr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hz
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert,
      RiemannZeta.mem_zetaZerosInBox] at hmem
    rcases hmem with rfl | rfl | ⟨hζ, hlo, hhi, _⟩
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, hs_re, hs_im] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [hσ.1, hσ.2]
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, one_re, one_im] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · have hre_strip : 0 < z.re ∧ z.re < 1 := by
        have hlt1 : z.re < 1 := by
          by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
        have hgt0 : 0 < z.re := by
          by_contra h; push Not at h
          exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
        exact ⟨hgt0, hlt1⟩
      have him_ne := hno_zero z hζ
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact him_ne (by rw [him, abs_neg, abs_of_pos hH_pos])
      · exact him_ne (by rw [him, abs_of_pos hH_pos])
      · linarith
      · linarith
  -- Apply the residue theorem on `[-1/2, 3] × [-H, H]`.
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  -- Compute the residues at `s`, `1`, and `ρ' ∈ zetaZerosInBox 0 H`.
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; rw [hs_im, one_im] at this; linarith
  have hζs_ne : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_half_lt_re hRH (by rw [hs_re]; linarith [hσ.1])
  have hres_s : TauCeti.Contour.residue F s = -logDeriv riemannZeta s := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hF_mero s) ?_
    have hlog_cont : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z) s :=
      (AnalyticAt.logDeriv (analyticOn_riemannZeta s hs_ne1) hζs_ne).neg.continuousAt
    have hder : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (z - s)) (Real.log x : ℂ) s := by
      have h1 := ((hasDerivAt_id s).sub_const s).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))
      simpa only [id_eq, sub_self, Complex.cpow_zero, one_mul, mul_one,
        Complex.ofReal_log hx_pos.le] using h1
    have hslope : Tendsto (fun z : ℂ ↦ ((x : ℂ) ^ (z - s) - 1) / (z - s))
        (𝓝[≠] s) (𝓝 (Real.log x : ℂ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hder).congr' (Filter.Eventually.of_forall fun z ↦ by
        rw [slope_def_field, sub_self, Complex.cpow_zero])
    have hquot : Tendsto
        (fun z : ℂ ↦ -logDeriv riemannZeta z * (((x : ℂ) ^ (z - s) - 1) / (z - s)) /
          (Real.log x : ℂ)) (𝓝[≠] s) (𝓝 (-logDeriv riemannZeta s)) := by
      have h1 := ((hlog_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hslope).div_const
        (Real.log x : ℂ)
      simpa only [mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hlogx_pos.ne')] using h1
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hzs : z ≠ s)
    have hsub : z - s ≠ 0 := sub_ne_zero.mpr hzs
    dsimp only [F, K₁]
    field_simp [hsub, ofReal_ne_zero.mpr hlogx_pos.ne']
  have hK₁_cont_of_ne : ∀ z : ℂ, z ≠ s → ContinuousAt (fun w : ℂ ↦ K₁ (w - s)) z := fun z hzs ↦ by
    have hpow : ContinuousAt (fun w : ℂ ↦ (x : ℂ) ^ (w - s)) z :=
      ((Differentiable.const_cpow (differentiable_id.sub_const s)
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) z).continuousAt
    exact (hpow.sub continuousAt_const).div
      (((continuousAt_id.sub continuousAt_const).pow 2).mul continuousAt_const)
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hzs)) (ofReal_ne_zero.mpr hlogx_pos.ne'))
  have hres_1 : TauCeti.Contour.residue F 1 = K₁ (1 - s) :=
    residue_neg_logDeriv_mul_one (hK₁_mero 1) (hK₁_cont_of_ne 1 hs_ne1.symm)
  have hsum_res : ∑ z ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 z *
        TauCeti.Contour.residue F z =
      -logDeriv riemannZeta s + K₁ (1 - s) -
        ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
          (RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s) := by
    have hs_not : s ∉ insert (1 : ℂ) (RiemannZeta.zetaZerosInBox (-1) (H + 1)) := by
      simp only [Finset.mem_insert, hs_ne1, false_or, RiemannZeta.mem_zetaZerosInBox]
      rintro ⟨hζ, _⟩; exact hζs_ne hζ
    have h1_not : (1 : ℂ) ∉ RiemannZeta.zetaZerosInBox (-1) (H + 1) := by
      simp only [RiemannZeta.mem_zetaZerosInBox]
      rintro ⟨hζ, _⟩; exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hζ
    rw [Finset.sum_insert hs_not, Finset.sum_insert h1_not]
    have hws : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, hs_re, hs_im]
        exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ⟨by linarith, by linarith⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [one_re, one_im, Set.mem_Ioo]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)
    rw [hws, hw1, one_mul, one_mul, hres_s, hres_1]
    have hsub_box : RiemannZeta.zetaZerosInBox 0 H ⊆ RiemannZeta.zetaZerosInBox (-1) (H + 1) := by
      intro ρ' hρ'
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ'
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hhi, by linarith⟩
    have hsum_zeros : ∑ ρ' ∈ RiemannZeta.zetaZerosInBox (-1) (H + 1),
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ' *
          TauCeti.Contour.residue F ρ' =
        ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
          -(RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s) := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ' hρ' ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ'
        obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ'
        have him_lt : |ρ'.im| < H := lt_of_le_of_ne him (hno_zero ρ' hζ)
        have hwρ' : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ' = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
            exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩)
        have hρ'1 : ρ' ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
        have hρ's : ρ' ≠ s := fun h ↦ by rw [h] at hζ; exact hζs_ne hζ
        rw [hwρ', one_mul,
          residue_neg_logDeriv_mul_zero_point hρ'1 (hK₁_mero ρ') (hK₁_cont_of_ne ρ' hρ's)]
      · intro ρ' hρ' hnot
        obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ'
        have hgt0 : 0 < ρ'.re := by
          by_contra h; push Not at h
          exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
        have him_gt : H < |ρ'.im| := by
          by_contra hle; push Not at hle
          exact hnot (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hhi, hle⟩)
        have hnotRect : ρ' ∉ Complex.Rectangle z_bl w_tr := by
          intro hmem
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hmem
          have : |ρ'.im| ≤ H := abs_le.mpr hmem.2
          linarith
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
    rw [hsum_zeros]
    have hneg_sum :
        ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
          -(RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s) =
        -(∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
          (RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg_sum]; ring
  -- Decompose the contour integral into the 4 rectangle edges.
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun z hz ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hz), hfront_off z hz⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int] at hres
  simp only [smul_eq_mul] at hres
  rw [hsum_res] at hres
  set I_bot : ℂ := ∫ u in (-1 / 2 : ℝ)..(3 : ℝ), F ((u : ℂ) + ((-H : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ u in (-1 / 2 : ℝ)..(3 : ℝ), F ((u : ℂ) + (H : ℂ) * I)
  set I_left : ℂ := ∫ y in (-H)..H, F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_right : ℂ := ∫ y in (-H)..H, F ((3 : ℂ) + (y : ℂ) * I)
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hdiv_res : -logDeriv riemannZeta s -
      ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H, (RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s) =
      ((2 * π : ℝ) : ℂ)⁻¹ * I_right +
      (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) - K₁ (1 - s) := by
    have hres' : I_bot - I_top + I * I_right - I * I_left =
        2 * (π : ℂ) * I * (-logDeriv riemannZeta s + K₁ (1 - s) -
          ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
            (RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s)) := by
      simpa only [I_bot, I_top, I_left, I_right, ofReal_neg, ofReal_div,
        ofReal_one, ofReal_ofNat] using hres
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hres'
    have hright_c : (2 * (π : ℂ) * I)⁻¹ * (I * I_right) = ((2 * π : ℝ) : ℂ)⁻¹ * I_right := by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
    have hsplit : (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top + I * I_right - I * I_left) =
        ((2 * π : ℝ) : ℂ)⁻¹ * I_right +
        (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) := by
      rw [← hright_c]; ring
    rw [hsplit] at hmul
    linear_combination -hmul
  set Main_C : ℂ := ((Real.log x : ℂ)⁻¹) *
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x / (n : ℝ)) : ℂ)
  have hMain_re : Main_C.re = Main σ := by
    dsimp only [Main_C, Main]
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1; positivity
    have hcpow : (n : ℂ) ^ (-s) =
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (((-(γ * Real.log n) : ℝ) : ℂ) * I) := by
      rw [← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; dsimp only [s]; push_cast; ring
    rw [hcpow, show (Λ n : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (((-(γ * Real.log n) : ℝ) : ℂ) * I)) * (Real.log (x / (n : ℝ)) : ℂ) =
        ((Λ n * (n : ℝ) ^ (-σ) * Real.log (x / (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((-(γ * Real.log n) : ℝ) : ℂ) * I) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.rpow_neg hn_pos.le]
    ring
  -- (1) Right edge via `norm_right_edge_perron_sq_sub_le` at `v = x` and `v = 1`.
  have hright_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C‖ ≤ 8 := by
    have hper_x := norm_right_edge_perron_sq_sub_le (v := x) (H := H) (by linarith)
      (by linarith [hσ.1, hσ₀_gt]) hσ.2 hγ_pos.le (by linarith [hγ_le, hH_gt_4T])
    have hper_1 := norm_right_edge_perron_sq_sub_le (v := 1) (H := H) le_rfl
      (by linarith [hσ.1, hσ₀_gt]) hσ.2 hγ_pos.le (by linarith [hγ_le, hH_gt_4T])
    have hmain1_zero : ∑ n ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊,
        ((Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (1 / (n : ℝ)) : ℂ)) = 0 := by
      have hfl1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
      rw [hfl1, Finset.Icc_self, Finset.sum_singleton]; simp
    rw [hmain1_zero, sub_zero, Real.one_rpow] at hper_1
    have hsplit_I : I_right =
        ((Real.log x : ℂ)⁻¹) *
          ((∫ y in (-H)..H, (-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) *
            ((x : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
              (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)) -
          (∫ y in (-H)..H, (-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) *
            ((1 : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
              (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2))) := by
      have hint_sub : ∀ y : ℝ, F ((3 : ℂ) + (y : ℂ) * I) =
          ((Real.log x : ℂ)⁻¹) *
            ((-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) *
              ((x : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2) -
            (-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) *
              ((1 : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)) := by
        intro y
        have hz_sub : (3 : ℂ) + (y : ℂ) * I - s = ((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I := by
          dsimp only [s]; push_cast; ring
        dsimp only [F, K₁]
        rw [hz_sub, Complex.one_cpow]
        field_simp [ofReal_ne_zero.mpr hlogx_pos.ne']
        ring
      have hcont_ld : Continuous fun y : ℝ ↦ -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) := by
        have h1 : ∀ y : ℝ, ContinuousAt (fun z ↦ -logDeriv riemannZeta z)
            ((3 : ℂ) + (y : ℂ) * I) := fun y ↦ by
          have hne1' : (3 : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
            have := congrArg Complex.re h; simp at this
          have hζ3 : riemannZeta ((3 : ℂ) + (y : ℂ) * I) ≠ 0 :=
            riemannZeta_ne_zero_of_one_le_re (by simp)
          exact (AnalyticAt.logDeriv (analyticOn_riemannZeta _ hne1') hζ3).neg.continuousAt
        exact continuous_iff_continuousAt.mpr fun y ↦
          (h1 y).comp_of_eq (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt rfl
      have hcont_w : Continuous fun y : ℝ ↦ ((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
            continuous_const)
      have hw_ne : ∀ y : ℝ, (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2 ≠ 0 := fun y h ↦ by
        have := congrArg Complex.re (sq_eq_zero_iff.mp h); simp at this; linarith [hσ.2]
      have hci1 : IntervalIntegrable
          (fun y : ℝ ↦ -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
            ((x : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
              (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)) volume (-H) H :=
        (hcont_ld.mul ((hcont_w.const_cpow (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).div
          (hcont_w.pow 2) hw_ne)).intervalIntegrable _ _
      have hci2 : IntervalIntegrable
          (fun y : ℝ ↦ -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
            ((1 : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
              (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)) volume (-H) H :=
        (hcont_ld.mul ((hcont_w.const_cpow (Or.inl one_ne_zero)).div
          (hcont_w.pow 2) hw_ne)).intervalIntegrable _ _
      dsimp only [I_right]
      simp_rw [hint_sub]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hci1 hci2]
    rw [hsplit_I]
    have hfact : ((2 * π : ℝ) : ℂ)⁻¹ *
          ((Real.log x : ℂ)⁻¹ *
            ((∫ y in (-H)..H, -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)) -
            (∫ y in (-H)..H, -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
              ((1 : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)))) - Main_C =
        (Real.log x : ℂ)⁻¹ *
          ((((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ y in (-H)..H, -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)) -
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x / (n : ℝ)) : ℂ)) -
          ((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ y in (-H)..H, -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
              ((1 : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2))) := by
      dsimp only [Main_C]; ring
    rw [hfact, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx_pos]
    have hlog_inv : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hx_pow_le : x ^ (3 - σ) ≤ x ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith [hσ.1, hσ₀_gt])
    have hx3_div : x ^ (3 - σ) / (H - γ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : x ^ (3 : ℕ) ≤ x ^ 4 / 2 := by
        have h1 : (2 : ℝ) ≤ x := by linarith
        calc x ^ (3 : ℕ) = x ^ 3 * 1 := by ring
          _ ≤ x ^ 3 * (x / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = x ^ 4 / 2 := by ring
      linarith
    have h1_div : (1 : ℝ) / (H - γ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    calc (Real.log x)⁻¹ *
          ‖(((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ y in (-H)..H, -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
              ((x : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2)) -
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x / (n : ℝ)) : ℂ)) -
          ((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ y in (-H)..H, -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) *
              ((1 : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) /
                (((3 - σ : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * I) ^ 2))‖
        ≤ 1 * (4 * x ^ (3 - σ) / (H - γ) + 4 * 1 / (H - γ)) := by
          refine mul_le_mul hlog_inv ((norm_sub_le _ _).trans (add_le_add hper_x hper_1))
            (norm_nonneg _) zero_le_one
      _ ≤ 8 := by
          have h1 : 4 * x ^ (3 - σ) / (H - γ) = 4 * (x ^ (3 - σ) / (H - γ)) := by ring
          have h2 : 4 * 1 / (H - γ) = 4 * (1 / (H - γ)) := by ring
          linarith
  -- (2) Pole at `z = 1`: `‖K₁ (1 - s)‖ ≤ 1`.
  have hpole1_bd : ‖K₁ (1 - s)‖ ≤ 1 := by
    dsimp only [K₁]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx_pos]
    have hnum : ‖(x : ℂ) ^ (1 - s) - 1‖ ≤ x ^ (1 / 2 : ℝ) + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_one]
      have hre : (1 - s).re = 1 - σ := by simp [s]
      rw [hre]
      have : x ^ (1 - σ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.1])
      linarith
    have hden : γ ≤ ‖1 - s‖ := by
      calc γ = |(1 - s).im| := by simp [s, abs_of_pos hγ_pos]
        _ ≤ ‖1 - s‖ := Complex.abs_im_le_norm _
    have hnum_le : x ^ (1 / 2 : ℝ) + 1 ≤ γ ^ 2 := by
      have hx12 : x ^ (1 / 2 : ℝ) ≤ T := by
        calc x ^ (1 / 2 : ℝ) ≤ (T ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hx_pos.le hx_hi (by norm_num)
          _ = T := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
      nlinarith only [hx12, hT, hγ_gt]
    rw [div_le_one (mul_pos (sq_pos_of_pos (lt_of_lt_of_le hγ_pos hden)) hlogx_pos)]
    calc ‖(x : ℂ) ^ (1 - s) - 1‖ ≤ γ ^ 2 := hnum.trans hnum_le
      _ ≤ ‖1 - s‖ ^ 2 := sq_le_sq' (by linarith) hden
      _ ≤ ‖1 - s‖ ^ 2 * Real.log x := le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  -- (3) Horizontal edges `I_top` and `I_bot`.
  have hhor_edge : ∀ y : ℝ, |y| = H →
      (∀ u : ℝ, -1 / 2 ≤ u → u ≤ 3 →
        ‖logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * Real.log H₀ ^ 2) →
      ‖∫ u in (-1 / 2 : ℝ)..(3 : ℝ), F ((u : ℂ) + (y : ℂ) * I)‖ ≤ 28 * C_hor := by
    intro y hy hld
    have hpt_h : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) 3,
        ‖F ((u : ℂ) + (y : ℂ) * I)‖ ≤ 8 * C_hor := by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num)] at hu
      dsimp only [F, K₁]
      rw [norm_mul, norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hlogx_pos]
      have hld_u := hld u hu.1.le hu.2
      have hnum : ‖(x : ℂ) ^ ((u : ℂ) + (y : ℂ) * I - s) - 1‖ ≤ 2 * x ^ 3 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_one]
        have hre : ((u : ℂ) + (y : ℂ) * I - s).re = u - σ := by simp [s]
        rw [hre]
        have h1 : x ^ (u - σ) ≤ x ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by norm_num; linarith [hu.2, hσ.1])
        have h2 : (1 : ℝ) ≤ x ^ (3 : ℕ) := one_le_pow₀ (by linarith)
        linarith
      have hden : H / 2 ≤ ‖(u : ℂ) + (y : ℂ) * I - s‖ := by
        have him : |((u : ℂ) + (y : ℂ) * I - s).im| = |y - γ| := by simp [s]
        have htri : H - γ ≤ |y - γ| := by
          have := abs_sub_abs_le_abs_sub y γ
          rw [hy, abs_of_pos hγ_pos] at this
          exact this
        calc H / 2 ≤ H - γ := hH_sub_γ
          _ ≤ |y - γ| := htri
          _ = |((u : ℂ) + (y : ℂ) * I - s).im| := him.symm
          _ ≤ ‖(u : ℂ) + (y : ℂ) * I - s‖ := Complex.abs_im_le_norm _
      have hden_sq : H ^ 2 / 4 ≤ ‖(u : ℂ) + (y : ℂ) * I - s‖ ^ 2 * Real.log x := by
        have hsq : H ^ 2 / 4 ≤ ‖(u : ℂ) + (y : ℂ) * I - s‖ ^ 2 := by
          have := sq_le_sq' (by linarith) hden
          linarith
        exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
      calc ‖logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * I)‖ *
            (‖(x : ℂ) ^ ((u : ℂ) + (y : ℂ) * I - s) - 1‖ /
              (‖(u : ℂ) + (y : ℂ) * I - s‖ ^ 2 * Real.log x))
          ≤ (C_hor * Real.log H₀ ^ 2) * (2 * x ^ 3 / (H ^ 2 / 4)) :=
            mul_le_mul hld_u
              (div_le_div₀ (by positivity) hnum (by positivity) hden_sq)
              (by positivity) (by positivity)
        _ = 8 * C_hor * (x ^ 3 * Real.log H₀ ^ 2 / H ^ 2) := by ring
        _ ≤ 8 * C_hor * 1 := by gcongr
        _ = 8 * C_hor := mul_one _
    have hlen : |(3 : ℝ) - (-1 / 2 : ℝ)| = 7 / 2 := by norm_num
    calc ‖∫ u in (-1 / 2 : ℝ)..(3 : ℝ), F ((u : ℂ) + (y : ℂ) * I)‖
        ≤ 8 * C_hor * |(3 : ℝ) - (-1 / 2 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt_h
      _ = 28 * C_hor := by rw [hlen]; ring
  have hI_top : ‖I_top‖ ≤ 28 * C_hor :=
    hhor_edge H (abs_of_pos hH_pos) fun u h1 h2 ↦ (hhor_bd u h1 h2).1
  have hI_bot : ‖I_bot‖ ≤ 28 * C_hor :=
    hhor_edge (-H) (by rw [abs_neg, abs_of_pos hH_pos]) fun u h1 h2 ↦ by
      have heq : (u : ℂ) + ((-H : ℝ) : ℂ) * I = (u : ℂ) - (H : ℂ) * I := by push_cast; ring
      rw [heq]; exact (hhor_bd u h1 h2).2
  -- (4) Left edge `I_left` along `Re z = -1/2` via `integral_log_div_sq_add_sq_le`.
  have hI_left : ‖I_left‖ ≤ 2 * π * (16 * C_left * Real.log T / Real.log x + 64 * C_left) := by
    have hpt_l : ∀ y : ℝ, y ∈ Set.Ioc (-H) H →
        ‖F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (2 * C_left / Real.log x) * (Real.log (|y| + 2) / (1 ^ 2 + (y - γ) ^ 2)) := by
      intro y _
      dsimp only [F, K₁]
      rw [norm_mul, norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hlogx_pos]
      have hld_l : ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          C_left * Real.log (|y| + 2) := by
        simpa using hleft y
      have hnum_l : ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s) - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_one]
        have hre : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s).re = -1 / 2 - σ := by simp [s]
        rw [hre]
        have : x ^ (-1 / 2 - σ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hσ.1])
        linarith
      have hden_l : 1 ^ 2 + (y - γ) ^ 2 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s).re = -1 / 2 - σ := by simp [s]
        have him : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s).im = y - γ := by simp [s]
        rw [hre, him]
        nlinarith only [hσ.1, hσ₀_gt]
      have hden_mul : (1 ^ 2 + (y - γ) ^ 2) * Real.log x ≤
          ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s‖ ^ 2 * Real.log x := by gcongr
      calc ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            (‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s) - 1‖ /
              (‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - s‖ ^ 2 * Real.log x))
          ≤ (C_left * Real.log (|y| + 2)) * (2 / ((1 ^ 2 + (y - γ) ^ 2) * Real.log x)) :=
            mul_le_mul hld_l
              (div_le_div₀ (by norm_num) hnum_l (by positivity) hden_mul)
              (by positivity)
              (mul_nonneg hC_left.le (Real.log_nonneg (by linarith [abs_nonneg y])))
        _ = (2 * C_left / Real.log x) * (Real.log (|y| + 2) / (1 ^ 2 + (y - γ) ^ 2)) := by
            field_simp [hlogx_pos.ne']
    have hcont_l : Continuous fun y : ℝ ↦
        (2 * C_left / Real.log x) * (Real.log (|y| + 2) / (1 ^ 2 + (y - γ) ^ 2)) :=
      continuous_const.mul
        (((continuous_abs.add continuous_const).log (fun y ↦ by dsimp; linarith [abs_nonneg y])).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun y ↦ by positivity))
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := -H) (b := H)
      (by linarith) (Filter.Eventually.of_forall hpt_l) (hcont_l.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    have hint_l := integral_log_div_sq_add_sq_le (a := 1) zero_lt_one le_rfl hH_pos.le γ
    have hlogγ : Real.log (|γ| + 2) ≤ 2 * Real.log T := by
      rw [abs_of_pos hγ_pos]
      calc Real.log (γ + 2) ≤ Real.log (T ^ 2) :=
            Real.log_le_log (by linarith) (by nlinarith only [hT, hγ_le])
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
    calc ‖I_left‖
        ≤ (2 * C_left / Real.log x) * ((π / 1) * Real.log (|γ| + 2) + 24 / 1 ^ 2) :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left hint_l (by positivity))
      _ ≤ (2 * C_left / Real.log x) * (π * (2 * Real.log T) + 24) := by
          rw [div_one, one_pow, div_one]; gcongr
      _ = 4 * π * C_left * Real.log T / Real.log x + 48 * C_left / Real.log x := by ring
      _ ≤ 2 * π * (16 * C_left * Real.log T / Real.log x + 64 * C_left) := by
          have h1 : 48 * C_left / Real.log x ≤ 24 * C_left := by
            rw [div_le_iff₀ hlogx_pos]; nlinarith only [hC_left, hlogx_ge2]
          have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
          have hnn : 0 ≤ C_left * Real.log T / Real.log x := by positivity
          have hrew1 : 4 * π * C_left * Real.log T / Real.log x =
              4 * π * (C_left * Real.log T / Real.log x) := by ring
          have hrew2 : 2 * π * (16 * C_left * Real.log T / Real.log x + 64 * C_left) =
              32 * π * (C_left * Real.log T / Real.log x) + 128 * π * C_left := by ring
          nlinarith only [h1, hpi3, hC_left, hnn, hrew1, hrew2]
  -- Combine `(1)–(4)` via `hdiv_res` and take real parts!
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hZsum_eq : (∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
      (RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s)).re = Zsum σ := by
    dsimp only [Zsum, K₁]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ' _ ↦ ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have hdiff_eq : (-logDeriv riemannZeta s).re - Main σ - Zsum σ =
      (((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C +
        (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) - K₁ (1 - s)).re := by
    have hsub := congrArg Complex.re (show (-logDeriv riemannZeta s -
        ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
          (RiemannZeta.zetaZeroOrder ρ' : ℂ) * K₁ (ρ' - s)) - Main_C =
        ((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C +
          (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) - K₁ (1 - s) by
      rw [hdiv_res]; ring)
    conv_lhs at hsub => rw [Complex.sub_re, Complex.sub_re]
    rw [hZsum_eq, hMain_re] at hsub
    linarith
  rw [hdiff_eq]
  calc (((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C +
          (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) - K₁ (1 - s)).re
      ≤ ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C +
          (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) - K₁ (1 - s)‖ := Complex.re_le_norm _
    _ ≤ ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C‖ +
          ‖(2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left)‖ + ‖K₁ (1 - s)‖ := by
        have h1 := norm_sub_le
          (((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C +
            (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left))
          (K₁ (1 - s))
        have h2 := norm_add_le
          (((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C)
          ((2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left))
        linarith
    _ ≤ 8 + (2 * π)⁻¹ * (28 * C_hor + 28 * C_hor +
          2 * π * (16 * C_left * Real.log T / Real.log x + 64 * C_left)) + 1 := by
        have hnorm_mid : ‖(2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left)‖ ≤
            (2 * π)⁻¹ * (28 * C_hor + 28 * C_hor +
              2 * π * (16 * C_left * Real.log T / Real.log x + 64 * C_left)) := by
          rw [norm_mul, hnorm_2piI]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := norm_sub_le (I_bot - I_top) (I * I_left)
          have h2 := norm_sub_le I_bot I_top
          rw [norm_mul, Complex.norm_I, one_mul] at h1
          linarith
        linarith
    _ ≤ C_err + 16 * C_left * Real.log T / Real.log x := by
        have h2pi_inv : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
        have h56 : (2 * π)⁻¹ * (28 * C_hor + 28 * C_hor) ≤ 40 * C_hor := by
          have h6 : (6 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
          have hinv6 : (2 * π)⁻¹ ≤ 1 / 6 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) h6
          nlinarith only [hinv6, hC_hor]
        have hsplit : (2 * π)⁻¹ * (28 * C_hor + 28 * C_hor +
            2 * π * (16 * C_left * Real.log T / Real.log x + 64 * C_left)) =
            (2 * π)⁻¹ * (28 * C_hor + 28 * C_hor) +
              (16 * C_left * Real.log T / Real.log x + 64 * C_left) := by
          rw [mul_add, ← mul_assoc, h2pi_inv, one_mul]
        dsimp only [C_err]
        linarith

/-- **General RH pointwise bound for `‖deriv riemannZeta ρ‖`**: assuming the Riemann hypothesis,
there exist absolute constants `C₁, C₂ > 0` such that for all `T ≥ 10`, `exp 2 ≤ x ≤ T ^ 2`, and
every critical-strip zero `ρ ∈ zetaZerosIoc (2 * T) \ zetaZerosIoc T`,
`‖deriv riemannZeta ρ‖ ≤ C₂ * log T * exp (C₁ * log T / log x + ∑_{2 ≤ n ≤ x} ...)`. -/
theorem exists_norm_deriv_riemannZeta_le_exp_sum (hRH : RiemannHypothesis) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {T x : ℝ}, 10 ≤ T → Real.exp 2 ≤ x → x ≤ T ^ 2 →
      ∀ {ρ : ℂ}, ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T →
        ‖deriv riemannZeta ρ‖ ≤
          C₂ * Real.log T *
            Real.exp (C₁ * Real.log T / Real.log x +
              ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
                (Λ n / ((n : ℝ) ^ (1 / 2 + 1 / Real.log x) * Real.log n)) *
                  (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (ρ.im * Real.log n)) := by
  obtain ⟨C_A, hC_A, hpartA⟩ := exists_norm_deriv_le_log_mul_norm_riemannZeta hRH
  obtain ⟨C_hor, hC_hor, hgood⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C_left, hC_left, hleft⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_half_le
  obtain ⟨C_lor, hC_lor, hlor⟩ := exists_sum_zetaZerosInBox_div_one_add_sq_le
  set C_err : ℝ := 16 + 40 * C_hor + 64 * C_left + 1
  set C₁ : ℝ := C_A + 4 * C_lor + 16 * C_left + C_err
  set C₂ : ℝ := 4 * Real.exp (2 + 2 * C_err)
  refine ⟨C₁, by positivity, C₂, by positivity, fun {T x} hT hx_lo hx_hi {ρ} hρ ↦ ?_⟩
  have hρ_2T : ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) := (Finset.mem_sdiff.mp hρ).1
  have hρ_nT : ρ ∉ RiemannZeta.PairCorrelation.zetaZerosIoc T := (Finset.mem_sdiff.mp hρ).2
  set γ : ℝ := ρ.im
  have hζρ : riemannZeta ρ = 0 := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).1
  have hγ_pos0 : 0 < γ := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).2.1
  have hγ_le : γ ≤ 2 * T := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).2.2
  have hγ_gt : T < γ := by
    by_contra hle; push Not at hle
    exact hρ_nT (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζρ, hγ_pos0, hle⟩)
  have hγ_pos : 0 < γ := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_lo
  have hx_ge4 : 4 ≤ x := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_two]
    linarith
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx_lo
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogT_ge2 : 2 ≤ Real.log T := by
    have hexp2 : Real.exp 2 ≤ 10 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (hexp2.trans hT)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogx_le : Real.log x ≤ 2 * Real.log T := by
    calc Real.log x ≤ Real.log (T ^ 2) := Real.log_le_log hx_pos hx_hi
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  set σ₀ : ℝ := 1 / 2 + 1 / Real.log x
  have hσ₀_gt : (1 / 2 : ℝ) < σ₀ := by dsimp only [σ₀]; linarith [div_pos one_pos hlogx_pos]
  have hσ₀_le1 : σ₀ ≤ 1 := by
    dsimp only [σ₀]
    have : 1 / Real.log x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlogx_ge2
    linarith
  -- Choose good contour height `H ≥ max (x ^ 4) (8 * T) + 10`.
  set H₀ : ℝ := max (x ^ 4) (8 * T) + 10
  have hH₀_ge2 : 2 ≤ H₀ := by dsimp only [H₀]; linarith [le_max_right (x ^ 4) (8 * T)]
  obtain ⟨H, hH_lo, hH_hi, hno_zero, hhor_bd⟩ := hgood H₀ hH₀_ge2
  have hH_gt_4T : 8 * T + 10 ≤ H := by
    have : 8 * T ≤ max (x ^ 4) (8 * T) := le_max_right _ _
    dsimp only [H₀] at hH_lo; linarith
  have hH_ge_x4 : x ^ 4 + 10 ≤ H := by
    have : x ^ 4 ≤ max (x ^ 4) (8 * T) := le_max_left _ _
    dsimp only [H₀] at hH_lo; linarith
  have hH_sub_γ : H / 2 ≤ H - γ := by linarith
  have hH_pos : 0 < H := by linarith
  have hx3_logH₀_div : x ^ 3 * Real.log H₀ ^ 2 / H ^ 2 ≤ 1 := by
    have hH₀_pos : 0 < H₀ := by linarith
    have hq : Real.log H₀ ≤ 4 * H₀ ^ (1 / 4 : ℝ) := by
      have h1 : Real.log (H₀ ^ (1 / 4 : ℝ)) ≤ H₀ ^ (1 / 4 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH₀_pos _)).trans (by linarith)
      rw [Real.log_rpow hH₀_pos] at h1
      linarith
    have hlog_nn : 0 ≤ Real.log H₀ := Real.log_nonneg (by linarith)
    have hsq : Real.log H₀ ^ 2 ≤ 16 * H₀ ^ (1 / 2 : ℝ) := by
      calc Real.log H₀ ^ 2 ≤ (4 * H₀ ^ (1 / 4 : ℝ)) ^ 2 := sq_le_sq' (by linarith) hq
        _ = 16 * (H₀ ^ (1 / 4 : ℝ) * H₀ ^ (1 / 4 : ℝ)) := by ring
        _ = 16 * H₀ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hH₀_pos]; norm_num
    have hsqrt_le : H₀ ^ (1 / 2 : ℝ) ≤ H ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hH₀_pos.le hH_lo (by norm_num)
    have hx6_le : x ^ 6 ≤ H ^ (3 / 2 : ℝ) := by
      calc x ^ 6 = (x ^ 4) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast x 6]
            norm_num
        _ ≤ H ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h16x3 : 16 * x ^ 3 ≤ x ^ 6 := by
      have h16 : (16 : ℝ) ≤ x ^ 3 := by
        calc (16 : ℝ) ≤ 4 ^ 3 := by norm_num
          _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge4 3
      calc 16 * x ^ 3 ≤ x ^ 3 * x ^ 3 := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = x ^ 6 := by ring
    rw [div_le_one (by positivity)]
    calc x ^ 3 * Real.log H₀ ^ 2
        ≤ x ^ 3 * (16 * H ^ (1 / 2 : ℝ)) := by gcongr; exact hsq.trans (by gcongr)
      _ = (16 * x ^ 3) * H ^ (1 / 2 : ℝ) := by ring
      _ ≤ H ^ (3 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by gcongr; exact h16x3.trans hx6_le
      _ = H ^ 2 := by
          rw [← Real.rpow_add hH_pos, ← Real.rpow_natCast]; norm_num
  -- Define `Main(σ)` and `Zsum(σ)` for `σ ∈ [σ₀, 2]`.
  set Main : ℝ → ℝ := fun σ ↦
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (Λ n / (n : ℝ) ^ σ) * (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (γ * Real.log n)
  set Zsum : ℝ → ℝ := fun σ ↦
    ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
      (RiemannZeta.zetaZeroOrder ρ' : ℝ) *
        ((((x : ℂ) ^ (ρ' - ((σ : ℂ) + (γ : ℂ) * I)) - 1) /
          ((ρ' - ((σ : ℂ) + (γ : ℂ) * I)) ^ 2 * (Real.log x : ℂ)))).re
  -- Step 1: Pointwise contour shift bound for each `σ ∈ [σ₀, 2]`:
  -- `(-logDeriv ζ (σ + iγ)).re - Main σ - Zsum σ ≤ C_err + 16 * C_left * log T / log x`.
  have hpt_bd : ∀ σ ∈ Set.Icc σ₀ 2,
      (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re - Main σ - Zsum σ ≤
        C_err + 16 * C_left * Real.log T / Real.log x :=
    fun σ hσ ↦ pointwise_contour_shift_bound hRH hC_hor hC_left hleft hT hx_hi
      hγ_gt hγ_le hγ_pos hx_pos hx_ge4 hlogx_ge2 hlogx_pos hlogT_pos hσ₀_gt hσ
      hH_gt_4T hH_ge_x4 hH_sub_γ hH_pos hno_zero hhor_bd hx3_logH₀_div
  -- Step 2: Integrate `(-logDeriv ζ (σ + iγ)).re ≤ Main σ + Zsum σ + B` over `σ ∈ [σ₀, 2]`.
  set B : ℝ := C_err + 16 * C_left * Real.log T / Real.log x
  have hne1_seg : ∀ σ ∈ Set.uIcc σ₀ 2, (σ : ℂ) + (γ : ℂ) * I ≠ 1 := fun σ _ h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hζ_seg : ∀ σ ∈ Set.uIcc σ₀ 2, riemannZeta ((σ : ℂ) + (γ : ℂ) * I) ≠ 0 := fun σ hσ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hσ
    exact riemannZeta_ne_zero_of_half_lt_re hRH (by simp; linarith [hσ.1])
  have hint_lhs := integral_neg_re_logDeriv_eq_log_norm_sub hne1_seg hζ_seg
  have hcont_lhs : ContinuousOn (fun σ : ℝ ↦ (-logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * I)).re)
      (Set.uIcc σ₀ 2) := by
    intro σ hσ
    have han := analyticOn_riemannZeta _ (hne1_seg σ hσ)
    have hld : ContinuousAt (fun z ↦ -logDeriv riemannZeta z) ((σ : ℂ) + (γ : ℂ) * I) :=
      (AnalyticAt.logDeriv han (hζ_seg σ hσ)).neg.continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (hld.comp_of_eq (Complex.continuous_ofReal.add continuous_const).continuousAt rfl)
      ).continuousWithinAt
  have hcont_Main : ContinuousOn Main (Set.uIcc σ₀ 2) := by
    refine continuousOn_finsetSum _ fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
    exact ((continuousOn_const.div
      ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hn_pos.ne').continuousOn)
      (fun σ _ ↦ (Real.rpow_pos_of_pos hn_pos σ).ne')).mul continuousOn_const).mul
        continuousOn_const
  have hcont_Zsum : ContinuousOn Zsum (Set.uIcc σ₀ 2) := by
    refine continuousOn_finsetSum _ fun ρ' hρ' ↦ ?_
    have hρ'_re : ρ'.re = 1 / 2 := by
      have hζ' := (RiemannZeta.mem_zetaZerosInBox.mp hρ').1
      have hgt0 := (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ').1
      exact re_eq_half_of_riemannZeta_eq_zero hRH hζ' hgt0
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    have hdiff : ContinuousOn (fun σ : ℝ ↦ ρ' - ((σ : ℂ) + (γ : ℂ) * I)) (Set.uIcc σ₀ 2) :=
      continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
    have hnum : ContinuousOn (fun σ : ℝ ↦ (x : ℂ) ^ (ρ' - ((σ : ℂ) + (γ : ℂ) * I)) - 1)
        (Set.uIcc σ₀ 2) :=
      (hdiff.const_cpow (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).sub continuousOn_const
    refine hnum.div ((hdiff.pow 2).mul continuousOn_const) fun σ hσ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hσ
    refine mul_ne_zero (pow_ne_zero 2 ?_) (ofReal_ne_zero.mpr hlogx_pos.ne')
    intro h0
    have hre := congrArg Complex.re h0
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re] at hre
    linarith [hσ.1]
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : σ₀ ≤ 2)
    hcont_lhs.intervalIntegrable
    ((hcont_Main.add hcont_Zsum).add (continuousOn_const (c := B))).intervalIntegrable
    (fun σ hσ ↦ by dsimp only [Pi.add_apply]; linarith [hpt_bd σ hσ])
  simp only [Pi.add_apply] at hint_mono
  rw [hint_lhs, intervalIntegral.integral_add
      (hcont_Main.intervalIntegrable.add hcont_Zsum.intervalIntegrable)
      (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_add hcont_Main.intervalIntegrable hcont_Zsum.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  -- Step 3: Evaluate `∫ σ in σ₀..2, Main σ`.
  have hint_Main : ∫ σ in σ₀..(2 : ℝ), Main σ ≤
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n)) + 2 := by
    dsimp only [Main]
    rw [intervalIntegral.integral_finsetSum fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
      exact (((continuousOn_const.div
        ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hn_pos.ne').continuousOn)
        (fun σ _ ↦ (Real.rpow_pos_of_pos hn_pos σ).ne')).mul continuousOn_const).mul
        continuousOn_const).intervalIntegrable]
    have h1_drop : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (∫ σ in σ₀..(2 : ℝ), (Λ n / (n : ℝ) ^ σ) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n)) =
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (∫ σ in σ₀..(2 : ℝ), (Λ n / (n : ℝ) ^ σ) * (Real.log (x / (n : ℝ)) / Real.log x) *
            Real.cos (γ * Real.log n)) := by
      have hsub : Finset.Icc 2 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      rw [← Finset.sum_subset hsub]
      intro n hn hnot
      rw [Finset.mem_Icc] at hn hnot
      have hn1 : n = 1 := by omega
      subst hn1; simp
    rw [h1_drop]
    have hterm_int : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (∫ σ in σ₀..(2 : ℝ), (Λ n / (n : ℝ) ^ σ) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n)) =
        (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n) -
        (Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hconst : (fun σ : ℝ ↦ (Λ n / (n : ℝ) ^ σ) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n)) =
          (fun σ : ℝ ↦ (Λ n * (Real.log (x / (n : ℝ)) / Real.log x) *
            Real.cos (γ * Real.log n)) * (n : ℝ) ^ (-σ)) := by
        ext σ; rw [Real.rpow_neg hn_pos.le]; ring
      rw [hconst, intervalIntegral.integral_const_mul]
      have hderiv : ∀ σ ∈ Set.uIcc σ₀ 2,
          HasDerivAt (fun v : ℝ ↦ -((n : ℝ) ^ (-v) / Real.log (n : ℝ))) ((n : ℝ) ^ (-σ)) σ := by
        intro σ _
        have h1 : HasDerivAt (fun v : ℝ ↦ (n : ℝ) ^ (-v))
            (Real.log (n : ℝ) * (-1) * (n : ℝ) ^ (-σ)) σ := by
          have heq : (fun v : ℝ ↦ (n : ℝ) ^ (-v)) = fun v ↦ Real.exp (Real.log (n : ℝ) * (-v)) :=
            funext fun v ↦ by rw [Real.rpow_def_of_pos hn_pos]
          rw [heq, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ) * (-1))]
          exact ((hasDerivAt_neg σ).const_mul (Real.log (n : ℝ))).exp
        convert (h1.div_const (Real.log (n : ℝ))).neg using 1
        field_simp [hlogn_pos.ne']
      have hcont : ContinuousOn (fun σ : ℝ ↦ (n : ℝ) ^ (-σ)) (Set.uIcc σ₀ 2) :=
        (continuous_const.rpow continuous_neg fun _ ↦ Or.inl hn_pos.ne').continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le,
        show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
      field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos σ₀).ne']
      ring
    rw [Finset.sum_congr rfl hterm_int, Finset.sum_sub_distrib]
    have hsq_bd : |∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
          Real.cos (γ * Real.log n)| ≤ 2 := by
      calc |∑ n ∈ Finset.Icc 2 ⌊x⌋₊, _|
          ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              |(Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
                Real.cos (γ * Real.log n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            obtain ⟨hn2, hnfl⟩ := Finset.mem_Icc.mp hn
            have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
            have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnfl).trans (Nat.floor_le hx_pos.le)
            have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
            have hΛ_le : Λ n / Real.log (n : ℝ) ≤ 1 :=
              (div_le_one hlogn_pos).mpr ArithmeticFunction.vonMangoldt_le_log
            have hlog_div : 0 ≤ Real.log (x / (n : ℝ)) / Real.log x ∧
                Real.log (x / (n : ℝ)) / Real.log x ≤ 1 := by
              refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le)) hlogx_pos.le,
                (div_le_one hlogx_pos).mpr (Real.log_le_log (div_pos hx_pos hn_pos)
                  (div_le_self hx_pos.le (by linarith)))⟩
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hlog_div.1]
            have h1 : Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n) ≤ 1 / (n : ℝ) ^ (2 : ℕ) := by
              rw [show Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n) =
                (Λ n / Real.log n) * (1 / (n : ℝ) ^ (2 : ℕ)) by ring]
              exact mul_le_of_le_one_left (by positivity) hΛ_le
            have h2 : (1 : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
              rw [show (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) =
                1 / (((n : ℝ) - 1) * (n : ℝ)) by
                  field_simp [hn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]; ring]
              exact one_div_le_one_div_of_le (mul_pos (by linarith) hn_pos)
                (by nlinarith only [hn_pos])
            calc (Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
                  |Real.cos (γ * Real.log n)|
                ≤ (1 / (n : ℝ) ^ (2 : ℕ)) * 1 * 1 :=
                  mul_le_mul (mul_le_mul h1 hlog_div.2 hlog_div.1 (by positivity))
                    (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = 1 / (n : ℝ) ^ (2 : ℕ) := by ring
              _ ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := h2
        _ ≤ 2 := by
            rcases lt_or_ge ⌊x⌋₊ 2 with hlt | hge
            · have : Finset.Icc 2 ⌊x⌋₊ = ∅ := Finset.Icc_eq_empty (by omega)
              rw [this, Finset.sum_empty]; norm_num
            · set m : ℕ := ⌊x⌋₊ - 1
              have htel : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
                  1 - 1 / (⌊x⌋₊ : ℝ) := by
                have hbij : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
                    ∑ i ∈ Finset.range m,
                      ((1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
                  refine Finset.sum_nbij (fun n ↦ n - 2) (fun n hn ↦ ?_) (fun a ha b hb hab ↦ ?_)
                    (fun i hi ↦ ⟨i + 2, ?_, by dsimp; omega⟩) (fun n hn ↦ ?_)
                  · simp only [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
                  · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega
                  · simp only [Finset.mem_coe, Finset.mem_range] at hi
                    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                  · simp only [Finset.mem_Icc] at hn
                    have h1 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
                      rw [Nat.cast_sub hn.1]; push_cast; ring
                    have h2 : (((n - 2) + 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
                      rw [Nat.cast_add, Nat.cast_sub hn.1]; push_cast; ring
                    rw [h1, h2]
                rw [hbij]
                have h := Finset.sum_range_sub' (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) m
                simp only [Nat.cast_zero, zero_add, div_one] at h
                rw [h]
                have hm : (m : ℝ) + 1 = (⌊x⌋₊ : ℝ) := by
                  dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ ⌊x⌋₊)]; push_cast; ring
                rw [hm]
              rw [htel]
              have : (0 : ℝ) ≤ 1 / (⌊x⌋₊ : ℝ) := by positivity
              linarith
    linarith [(abs_le.mp hsq_bd).1]
  -- Step 4: Bound `∫ σ in σ₀..2, Zsum σ ≤ 4 * C_lor * log T / log x`.
  have hint_Zsum : ∫ σ in σ₀..(2 : ℝ), Zsum σ ≤ 4 * C_lor * Real.log T / Real.log x := by
    dsimp only [Zsum]
    rw [intervalIntegral.integral_finsetSum (fun ρ' hρ' ↦ by
      have hρ'_re : ρ'.re = 1 / 2 :=
        re_eq_half_of_riemannZeta_eq_zero hRH (RiemannZeta.mem_zetaZerosInBox.mp hρ').1
          (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ').1
      have hdiff : ContinuousOn (fun σ : ℝ ↦ ρ' - ((σ : ℂ) + (γ : ℂ) * I)) (Set.uIcc σ₀ 2) :=
        continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
      have hnum : ContinuousOn (fun σ : ℝ ↦ (x : ℂ) ^ (ρ' - ((σ : ℂ) + (γ : ℂ) * I)) - 1)
          (Set.uIcc σ₀ 2) :=
        (hdiff.const_cpow (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).sub continuousOn_const
      refine (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (hnum.div ((hdiff.pow 2).mul continuousOn_const) fun σ hσ ↦ ?_))).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at hσ
      refine mul_ne_zero (pow_ne_zero 2 ?_) (ofReal_ne_zero.mpr hlogx_pos.ne')
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at hre
      linarith [hσ.1])]
    have hterm_z : ∀ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
        (∫ σ in σ₀..(2 : ℝ), (RiemannZeta.zetaZeroOrder ρ' : ℝ) *
          ((((x : ℂ) ^ (ρ' - ((σ : ℂ) + (γ : ℂ) * I)) - 1) /
            ((ρ' - ((σ : ℂ) + (γ : ℂ) * I)) ^ 2 * (Real.log x : ℂ)))).re) ≤
        (2 / Real.log x) * ((RiemannZeta.zetaZeroOrder ρ' : ℝ) / (1 + (γ - ρ'.im) ^ 2)) := by
      intro ρ' hρ'
      have hρ'_re : ρ'.re = 1 / 2 :=
        re_eq_half_of_riemannZeta_eq_zero hRH (RiemannZeta.mem_zetaZerosInBox.mp hρ').1
          (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ').1
      have harg : ∀ σ : ℝ, ρ' - ((σ : ℂ) + (γ : ℂ) * I) =
          -(((σ - 1 / 2 : ℝ) : ℂ) + ((γ - ρ'.im : ℝ) : ℂ) * I) := fun σ ↦ by
        apply Complex.ext <;> simp [hρ'_re]
      have hpull : ∀ σ : ℝ,
          ((((x : ℂ) ^ (ρ' - ((σ : ℂ) + (γ : ℂ) * I)) - 1) /
            ((ρ' - ((σ : ℂ) + (γ : ℂ) * I)) ^ 2 * (Real.log x : ℂ)))).re =
          (Real.log x)⁻¹ *
            (((x : ℂ) ^ (-(((σ - 1 / 2 : ℝ) : ℂ) + ((γ - ρ'.im : ℝ) : ℂ) * I)) - 1) /
              (((σ - 1 / 2 : ℝ) : ℂ) + ((γ - ρ'.im : ℝ) : ℂ) * I) ^ 2).re := fun σ ↦ by
        rw [harg σ, neg_sq, ← div_div, div_eq_inv_mul ((_ : ℂ) / _), ← Complex.ofReal_inv,
          Complex.re_ofReal_mul]
      simp_rw [hpull, ← mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      have hker := integral_zero_kernel_re_le (Δ := γ - ρ'.im) hx_lo
      calc (RiemannZeta.zetaZeroOrder ρ' : ℝ) * (Real.log x)⁻¹ *
            (∫ σ in σ₀..(2 : ℝ),
              (((x : ℂ) ^ (-(((σ - 1 / 2 : ℝ) : ℂ) + ((γ - ρ'.im : ℝ) : ℂ) * I)) - 1) /
                (((σ - 1 / 2 : ℝ) : ℂ) + ((γ - ρ'.im : ℝ) : ℂ) * I) ^ 2).re)
          ≤ (RiemannZeta.zetaZeroOrder ρ' : ℝ) * (Real.log x)⁻¹ * (2 / (1 + (γ - ρ'.im) ^ 2)) :=
            mul_le_mul_of_nonneg_left hker (by positivity)
        _ = (2 / Real.log x) * ((RiemannZeta.zetaZeroOrder ρ' : ℝ) / (1 + (γ - ρ'.im) ^ 2)) := by
            ring
    have hlogγ_le : Real.log (γ + 2) ≤ 2 * Real.log T := by
      calc Real.log (γ + 2) ≤ Real.log (T ^ 2) :=
            Real.log_le_log (by linarith) (by nlinarith only [hT, hγ_le])
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
    calc ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H, _
        ≤ ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
            (2 / Real.log x) * ((RiemannZeta.zetaZeroOrder ρ' : ℝ) / (1 + (γ - ρ'.im) ^ 2)) :=
          Finset.sum_le_sum hterm_z
      _ = (2 / Real.log x) * ∑ ρ' ∈ RiemannZeta.zetaZerosInBox 0 H,
            (RiemannZeta.zetaZeroOrder ρ' : ℝ) / (1 + (γ - ρ'.im) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / Real.log x) * (C_lor * Real.log (γ + 2)) := by
          gcongr; exact hlor hH_pos.le hγ_pos.le
      _ ≤ (2 / Real.log x) * (C_lor * (2 * Real.log T)) := by gcongr
      _ = 4 * C_lor * Real.log T / Real.log x := by ring
  -- Step 5: Combine with `‖ζ(2 + iγ)‖ ≤ 2` and Part A!
  have hζ2_le : ‖riemannZeta ((2 : ℂ) + (γ : ℂ) * I)‖ ≤ 2 := by
    have h := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (2 : ℂ) + (γ : ℂ) * I) (by simp)
    simp only [add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at h
    linarith [show (1 : ℝ) + 1 / (2 - 1) = 2 by norm_num]
  have hζ2_pos : 0 < ‖riemannZeta ((2 : ℂ) + (γ : ℂ) * I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))
  have hζσ₀_pos : 0 < ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_half_lt_re hRH (by simp; linarith))
  have hlog_ζ2 : Real.log ‖riemannZeta ((2 : ℂ) + (γ : ℂ) * I)‖ ≤ Real.log 2 :=
    Real.log_le_log hζ2_pos hζ2_le
  have hlog_σ₀ : Real.log ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ ≤
      Real.log 2 + (2 + 2 * C_err) +
        (4 * C_lor + 16 * C_left + C_err) * Real.log T / Real.log x +
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
            Real.cos (γ * Real.log n) := by
    have hlen_le2 : 2 - σ₀ ≤ 3 / 2 := by linarith
    have hC_err_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
    have h1 : (2 - σ₀) * C_err ≤ 2 * C_err := by nlinarith only [hlen_le2, hC_err_nn]
    have h2 : (2 - σ₀) * (16 * C_left * Real.log T / Real.log x) ≤
        24 * C_left * Real.log T / Real.log x := by
      have hnn : 0 ≤ C_left * Real.log T / Real.log x := by positivity
      calc (2 - σ₀) * (16 * C_left * Real.log T / Real.log x)
          = (2 - σ₀) * 16 * (C_left * Real.log T / Real.log x) := by ring
        _ ≤ (3 / 2) * 16 * (C_left * Real.log T / Real.log x) := by gcongr
        _ = 24 * C_left * Real.log T / Real.log x := by ring
    have h8 : 8 * C_left ≤ C_err := by dsimp only [C_err]; linarith
    have h3 : 24 * C_left * Real.log T / Real.log x ≤
        (16 * C_left + C_err) * Real.log T / Real.log x := by
      have hnn : 0 ≤ Real.log T / Real.log x := by positivity
      calc 24 * C_left * Real.log T / Real.log x
          = (16 * C_left + 8 * C_left) * (Real.log T / Real.log x) := by ring
        _ ≤ (16 * C_left + C_err) * (Real.log T / Real.log x) := by gcongr
        _ = (16 * C_left + C_err) * Real.log T / Real.log x := by ring
    have hB_bd : (2 - σ₀) * B ≤ 2 * C_err + (16 * C_left + C_err) * Real.log T / Real.log x := by
      dsimp only [B]; linarith
    have hdist : 4 * C_lor * Real.log T / Real.log x +
        (16 * C_left + C_err) * Real.log T / Real.log x =
        (4 * C_lor + 16 * C_left + C_err) * Real.log T / Real.log x := by ring
    simp only [Complex.ofReal_ofNat] at hint_mono
    linarith
  have hζσ₀_exp : ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ ≤
      2 * Real.exp (2 + 2 * C_err) *
        Real.exp ((4 * C_lor + 16 * C_left + C_err) * Real.log T / Real.log x +
          ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
              Real.cos (γ * Real.log n)) := by
    have hexp := Real.exp_le_exp.mpr hlog_σ₀
    rw [Real.exp_log hζσ₀_pos, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    simpa only [← Real.exp_add, mul_assoc, add_assoc] using hexp
  have hA := hpartA hT hx_lo hx_hi hρ
  calc ‖deriv riemannZeta ρ‖
      ≤ 2 * Real.log T * ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ *
          Real.exp (C_A * Real.log T / Real.log x) := hA
    _ ≤ 2 * Real.log T *
          (2 * Real.exp (2 + 2 * C_err) *
            Real.exp ((4 * C_lor + 16 * C_left + C_err) * Real.log T / Real.log x +
              ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
                (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
                  Real.cos (γ * Real.log n))) *
          Real.exp (C_A * Real.log T / Real.log x) := by gcongr
    _ = C₂ * Real.log T *
          Real.exp (C₁ * Real.log T / Real.log x +
            ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              (Λ n / ((n : ℝ) ^ σ₀ * Real.log n)) * (Real.log (x / (n : ℝ)) / Real.log x) *
                Real.cos (γ * Real.log n)) := by
        dsimp only [C₁, C₂]
        have h1 : ∀ a b c d : ℝ, 2 * a * (2 * b * Real.exp c) * Real.exp d =
            4 * b * a * Real.exp (c + d) := fun a b c d ↦ by rw [Real.exp_add]; ring
        rw [h1]
        congr 2; ring


end PaperLib.ZetaDerivativeMoments
