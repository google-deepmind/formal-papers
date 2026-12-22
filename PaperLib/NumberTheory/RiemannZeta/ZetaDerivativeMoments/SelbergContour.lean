/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PerronSquared
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Selberg Contour and MVT Toolbox for `deriv riemannZeta`

This module provides the shared meromorphicity and residue identities for `-logDeriv riemannZeta`,
the unified right-edge Perron-squared Dirichlet-series evaluation, the RH mean-value-theorem
reduction from `Re s = 1 / 2` to `σ₀ = 1 / 2 + 1 / log x`, and the exact cancellation bound for the
integrated Selberg zero kernel.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.meromorphicAt_riemannZeta`: meromorphicity of `riemannZeta`.
* `PaperLib.ZetaDerivativeMoments.meromorphicAt_logDeriv_riemannZeta`: meromorphicity of
  `logDeriv riemannZeta`.
* `PaperLib.ZetaDerivativeMoments.residue_neg_logDeriv_mul_one`: residue at `z = 1`.
* `PaperLib.ZetaDerivativeMoments.residue_neg_logDeriv_mul_zero_point`: residue at a zero `ρ ≠ 1`.
* `PaperLib.ZetaDerivativeMoments.norm_right_edge_perron_sq_sub_le`: right-edge Perron-squared
  Dirichlet-series evaluation on `Re z = 3`.
* `PaperLib.ZetaDerivativeMoments.exists_norm_deriv_le_log_mul_norm_riemannZeta`: RH MVT reduction
  from `1 / 2` to `1 / 2 + 1 / log x`.
* `PaperLib.ZetaDerivativeMoments.integral_zero_kernel_re_le`: exact cancellation bound for the
  integrated Selberg zero kernel.

## References

* K. Soundararajan (2009), *Moments of the Riemann zeta function*, *Annals of Mathematics*
  170(2), 981–993, DOI: `10.4007/annals.2009.170.981`.
* S. Kirila (2020), *An upper bound for discrete moments of the derivative of the Riemann
  zeta-function*, *Mathematika* 66(2), 475–497, DOI: `10.1112/mtk.12008`, Lemma 5.1.

*:

 (`norm_right_edge_perron_sq_sub_le`),
 (`exists_norm_deriv_le_log_mul_norm_riemannZeta`),
 (`integral_zero_kernel_re_le`).
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Metric Real
open scoped ArithmeticFunction ENNReal Interval Topology

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 1: Shared Meromorphicity, Residues, and Right-Edge Perron-Squared Evaluation -/

/-- `riemannZeta` is meromorphic at every complex point. -/
theorem meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

/-- `logDeriv riemannZeta` is meromorphic at every complex point. -/
theorem meromorphicAt_logDeriv_riemannZeta (s : ℂ) :
    MeromorphicAt (logDeriv riemannZeta) s := by
  have hm := meromorphicAt_riemannZeta s
  have hlog : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z := by
    ext z; exact logDeriv_apply riemannZeta z
  rw [hlog]
  exact hm.deriv.div hm

private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [logDeriv_apply, ← neg_div]
  simpa only [LSeries] using h

/-- Residue of `-logDeriv riemannZeta z * g z` at `z = 1` equals `g 1`. -/
theorem residue_neg_logDeriv_mul_one {g : ℂ → ℂ} (hgm : MeromorphicAt g 1)
    (hgc : ContinuousAt g 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * g z) 1 = g 1 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    ((meromorphicAt_logDeriv_riemannZeta 1).neg.mul hgm) ?_
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    AnalyticAt.logDeriv (RiemannZeta.analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * g z) 1 :=
    (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hlog1.continuousAt)).mul
      hgc
  have hlim : Tendsto (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * g z)
      (𝓝[≠] 1) (𝓝 (g 1)) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    simpa only [sub_self, zero_mul, sub_zero, one_mul] using h
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta₁ z ≠ 0 :=
    riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hne0] with z (hz1 : z ≠ 1) hζ₁
  have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hlog_eq : logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z := by
    rw [logDeriv_apply, logDeriv_apply,
      deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hsub1, hζ₁]
  rw [hlog_eq]
  field_simp [hsub1]
  ring

/-- Residue of `-logDeriv riemannZeta z * g z` at a zero `ρ ≠ 1` equals `-m_ρ * g ρ`. -/
theorem residue_neg_logDeriv_mul_zero_point {g : ℂ → ℂ} {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hgm : MeromorphicAt g ρ) (hgc : ContinuousAt g ρ) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * g z) ρ =
      -(RiemannZeta.zetaZeroOrder ρ : ℂ) * g ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    ((meromorphicAt_logDeriv_riemannZeta ρ).neg.mul hgm) ?_
  have hord :
      meromorphicOrderAt riemannZeta ρ = ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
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
  obtain ⟨h, hh_an, hh_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta ρ) hord
  have hlogh_an : AnalyticAt ℂ (logDeriv h) ρ := AnalyticAt.logDeriv hh_an hh_ne
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv h z)) * g z) ρ :=
    ((continuousAt_const.add
      ((continuousAt_id.sub continuousAt_const).mul hlogh_an.continuousAt)).neg).mul hgc
  have hlim : Tendsto
      (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv h z)) * g z)
      (𝓝[≠] ρ) (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ) * g ρ)) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ} : Set ℂ)ᶜ))
    simpa only [sub_self, zero_mul, add_zero] using h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hsubρ : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hgz' : logDeriv riemannZeta z =
      ((RiemannZeta.zetaZeroOrder ρ : ℂ)) * (z - ρ)⁻¹ + logDeriv h z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']
  field_simp [hsubρ]

private lemma tsum_vonMangoldt_div_cube_le :
    Summable (fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) ∧
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ) ≤ 2 := by
  have hdom : ∀ n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ) ≤
      if n = 0 then 0 else ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hΛ : Λ n ≤ (n : ℝ) := by
        calc Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      rw [show ((n : ℝ) ^ (2 : ℕ))⁻¹ = (n : ℝ) / (n : ℝ) ^ (3 : ℕ) by
        field_simp [hn_pos.ne'] ]
      exact div_le_div_of_nonneg_right hΛ (by positivity)
  have hsum_inv2 : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine h.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact hn (by simp [hne])
  have hsum : Summable (fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) :=
    Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      hdom hsum_inv2
  refine ⟨hsum, ?_⟩
  have hle : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ) ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
    hsum.tsum_le_tsum hdom hsum_inv2
  have hinv2_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 : ℕ))⁻¹) ≤ 2 := by
    have htsum_eq : (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (2 : ℕ))⁻¹) =
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
      rw [hsum_inv2.tsum_eq_zero_add]
      simp
    rw [htsum_eq]
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    rw [hshift.tsum_eq_zero_add]
    simp only [zero_add]
    have htail : ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ ≤ 1 := by
      have htel : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hpart : ∀ N : ℕ,
              ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
                1 - 1 / ((N : ℝ) + 1) := by
            intro N
            have h := Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) N
            convert h using 1
            · refine Finset.sum_congr rfl fun n _ ↦ ?_
              push_cast; ring
            · simp
          simp_rw [hpart]
          have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [sub_zero] using tendsto_const_nhds.sub h0
        · intro n
          have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by linarith))
      have hpt : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ ≤
          (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        intro n
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have heq : (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp [h1.ne', h2.ne']; ring
        rw [heq, ← one_div]
        push_cast
        exact one_div_le_one_div_of_le (mul_pos h1 h2) (by nlinarith)
      have hsum2 : Summable (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
        hshift.comp_injective Nat.succ_injective
      exact (hsum2.tsum_le_tsum hpt htel.summable).trans htel.tsum_eq.le
    linarith
  exact hle.trans hinv2_le

/-- **Unified right-edge Perron-squared evaluation**: for `v ≥ 1`, `σ ∈ (1/2, 2]`, `t ≥ 0`, and
`H ≥ 2 * t + 2`, integrating `-logDeriv riemannZeta (3 + y * I) * v ^ (3 - σ + (y - t) * I) /
(3 - σ + (y - t) * I) ^ 2` over `y ∈ [-H, H]` yields the smoothed prime-power Dirichlet polynomial
up to `O(v ^ (3 - σ) / (H - t))`. -/
theorem norm_right_edge_perron_sq_sub_le {v σ t H : ℝ} (hv : 1 ≤ v) (_hσ_lo : 1 / 2 < σ)
    (hσ_hi : σ ≤ 2) (ht : 0 ≤ t) (hH : 2 * t + 2 ≤ H) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ y in (-H)..H, (-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) *
          ((v : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I) /
            (((3 - σ : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I) ^ 2)) -
      ∑ n ∈ Finset.Icc 1 ⌊v⌋₊,
        ((Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) * (Real.log (v / (n : ℝ)) : ℂ))‖ ≤
      4 * v ^ (3 - σ) / (H - t) := by
  set c : ℝ := 3 - σ
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by linarith
  have hA : 0 < H + t := by linarith
  have hB : 0 < H - t := by linarith
  have hv_pos : 0 < v := by linarith
  have hH_pos : 0 < H := by linarith
  -- Rewrite `-logDeriv riemannZeta (3 + y * I)` as `LSeries (Λ ·) (3 + y * I)` and interchange.
  set K : ℝ → ℂ := fun y ↦
    (v : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) / ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) ^ 2
  have hK_cont : Continuous K := by
    have hline : Continuous fun y : ℝ ↦ (c : ℂ) + ((y - t : ℝ) : ℂ) * I :=
      continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)
    have hnum : Continuous fun y : ℝ ↦ (v : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) :=
      hline.const_cpow (Or.inl (ofReal_ne_zero.mpr hv_pos.ne'))
    have hne : ∀ y : ℝ, ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) ^ 2 ≠ 0 := fun y h ↦ by
      have h0 := sq_eq_zero_iff.mp h
      have hre := congrArg Complex.re h0
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, zero_re] at hre
      linarith
    exact hnum.div (hline.pow 2) hne
  have hK_bd : ∀ y : ℝ, ‖K y‖ ≤ v ^ c := fun y ↦ by
    dsimp only [K]
    rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos]
    have hre : ((c : ℂ) + ((y - t : ℝ) : ℂ) * I).re = c := by simp
    rw [hre]
    have hden : 1 ≤ ‖(c : ℂ) + ((y - t : ℝ) : ℂ) * I‖ := by
      calc (1 : ℝ) ≤ c := hc1
        _ = |((c : ℂ) + ((y - t : ℝ) : ℂ) * I).re| := by rw [hre, abs_of_pos hc_pos]
        _ ≤ ‖(c : ℂ) + ((y - t : ℝ) : ℂ) * I‖ := Complex.abs_re_le_norm _
    have hden2 : 1 ≤ ‖(c : ℂ) + ((y - t : ℝ) : ℂ) * I‖ ^ 2 := by nlinarith
    exact div_le_self (Real.rpow_nonneg hv_pos.le c) hden2
  have hterm_cont : ∀ n : ℕ,
      Continuous fun y : ℝ ↦ LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using continuous_const
    · have hline : Continuous fun y : ℝ ↦ (3 : ℂ) + (y : ℂ) * I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term_of_ne_zero hn]
      exact continuous_const.div (hline.const_cpow (Or.inl hn0)) fun y h ↦
        hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hsumΛ3 := tsum_vonMangoldt_div_cube_le
  have hlint_ne_top :
      ∑' n : ℕ, ∫⁻ y in Set.Ioc (-H) H,
        ‖LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y‖ₑ ≠ ∞ := by
    have hstep : ∀ n : ℕ, ∫⁻ y in Set.Ioc (-H) H,
        ‖LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y‖ₑ ≤
        ENNReal.ofReal (((Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * v ^ c) * ENNReal.ofReal (2 * H) := by
      intro n
      have hpt : ∀ y : ℝ,
          ‖LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y‖ₑ ≤
          ENNReal.ofReal (((Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * v ^ c) := by
        intro y
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, LSeries.norm_term_eq]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hre3 : ((3 : ℂ) + (y : ℂ) * I).re = 3 := by simp
          rw [hre3, show ((n : ℝ) ^ (3 : ℝ)) = (n : ℝ) ^ (3 : ℕ) by
            rw [← Real.rpow_natCast]; norm_num]
          exact mul_le_mul_of_nonneg_left (hK_bd y) (by positivity)
      calc ∫⁻ y in Set.Ioc (-H) H,
            ‖LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (-H) H,
              ENNReal.ofReal (((Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * v ^ c) := lintegral_mono hpt
        _ = ENNReal.ofReal (((Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * v ^ c) *
              ENNReal.ofReal (2 * H) := by
            rw [setLIntegral_const, Real.volume_Ioc, show H - -H = 2 * H by ring]
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hsumΛ3.1.mul_right (v ^ c))]
    exact ENNReal.ofReal_lt_top
  have hswap : (∫ y in (-H)..H, (-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) * K y) =
      ∑' n : ℕ, ∫ y in (-H)..H,
        LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y := by
    have heq1 : (∫ y in (-H)..H, (-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) * K y) =
        ∫ y in Set.Ioc (-H) H,
          (∑' n : ℕ, LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n) * K y := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      rw [← LSeries_vonMangoldt_eq_neg_logDeriv (by simp), LSeries]
    have heq2 : (∫ y in Set.Ioc (-H) H,
          (∑' n : ℕ, LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n) * K y) =
        ∫ y in Set.Ioc (-H) H,
          ∑' n : ℕ, (LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y) :=
      setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ tsum_mul_right.symm
    rw [heq1, heq2, MeasureTheory.integral_tsum
      (f := fun (n : ℕ) (y : ℝ) ↦ LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y)
      (fun n ↦ ((hterm_cont n).mul hK_cont).aestronglyMeasurable) hlint_ne_top]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
  -- Rewrite each term integral via change of variables `u = y - t` and Perron-squared formula.
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set g : ℕ → ℂ := fun n ↦
    ((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ y in (-H)..H, LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y)
  set main : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else
      if (n : ℝ) ≤ v then
        (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (v / (n : ℝ)) : ℂ)
      else 0
  have hterm_err : ∀ n : ℕ,
      ‖g n - main n‖ ≤ ((Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * (2 * v ^ c / (H - t)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g, main]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hterm_eq : ∀ y : ℝ,
          LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y =
          (Λ n : ℂ) * (n : ℂ) ^ (-s) *
            (((v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) /
              ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) ^ 2) := by
        intro y
        simp only [LSeries.term_of_ne_zero hn, K]
        have hvn : ((v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) =
            (v : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) *
              ((n : ℂ) ^ (-((c : ℂ) + ((y - t : ℝ) : ℂ) * I))) := by
          set w : ℂ := (c : ℂ) + ((y - t : ℝ) : ℂ) * I
          have hvn_pos : 0 < v / (n : ℝ) := div_pos hv_pos hn_pos
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hvn_pos.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv_pos.ne'),
            Complex.cpow_def_of_ne_zero hn_ne,
            ← Complex.ofReal_log hvn_pos.le, ← Complex.ofReal_log hv_pos.le,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
            Real.log_div hv_pos.ne' hn_pos.ne', Complex.ofReal_sub, ← Complex.exp_add]
          congr 1; ring
        have hpow_add : (n : ℂ) ^ (-s) * (n : ℂ) ^ (-((c : ℂ) + ((y - t : ℝ) : ℂ) * I)) =
            ((n : ℂ) ^ ((3 : ℂ) + (y : ℂ) * I))⁻¹ := by
          rw [← Complex.cpow_add _ _ hn_ne, ← Complex.cpow_neg]
          congr 1
          dsimp only [s, c]; push_cast; ring
        rw [hvn]
        calc (Λ n : ℂ) / (n : ℂ) ^ ((3 : ℂ) + (y : ℂ) * I) *
              ((v : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) /
                ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) ^ 2)
            = (Λ n : ℂ) * ((n : ℂ) ^ ((3 : ℂ) + (y : ℂ) * I))⁻¹ *
                ((v : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) /
                  ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) ^ 2) := by rw [div_eq_mul_inv]
          _ = (Λ n : ℂ) * ((n : ℂ) ^ (-s) * (n : ℂ) ^ (-((c : ℂ) + ((y - t : ℝ) : ℂ) * I))) *
                ((v : ℂ) ^ ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) /
                  ((c : ℂ) + ((y - t : ℝ) : ℂ) * I) ^ 2) := by rw [hpow_add]
          _ = _ := by ring
      have hint_shift :
          (∫ y in (-H)..H, LSeries.term (fun m ↦ (Λ m : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n * K y) =
          (Λ n : ℂ) * (n : ℂ) ^ (-s) *
            (∫ u in (-(H + t))..(H - t),
              (((v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
                ((c : ℂ) + (u : ℂ) * I) ^ 2)) := by
        simp_rw [hterm_eq]
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hch := intervalIntegral.integral_comp_sub_right
          (f := fun u : ℝ ↦ (((v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
            ((c : ℂ) + (u : ℂ) * I) ^ 2))
          (a := -H) (b := H) t
        have hlo : -H - t = -(H + t) := by ring
        rw [hlo] at hch
        exact hch
      have hper := norm_perron_sq_integral_sub_le (div_pos hv_pos hn_pos) hc_pos hA hB
      have hgn_sub : g n - main n =
          (Λ n : ℂ) * (n : ℂ) ^ (-s) *
            (((2 * π : ℝ) : ℂ)⁻¹ *
              (∫ u in (-(H + t))..(H - t),
                (((v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
                  ((c : ℂ) + (u : ℂ) * I) ^ 2)) -
              (if 1 ≤ v / (n : ℝ) then (Real.log (v / (n : ℝ)) : ℂ) else 0)) := by
        dsimp only [g, main]
        rw [hint_shift]
        simp only [hn, ↓reduceIte]
        have hiff : (1 ≤ v / (n : ℝ)) ↔ ((n : ℝ) ≤ v) := one_le_div hn_pos
        simp only [hiff]
        split_ifs <;> ring
      rw [hgn_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre_neg : (-s).re = -σ := by simp [s]
      rw [hre_neg]
      have hinv_sum : 1 / (H + t) + 1 / (H - t) ≤ 2 / (H - t) := by
        have h1 : 1 / (H + t) ≤ 1 / (H - t) := one_div_le_one_div_of_le hB (by linarith)
        have h2 : 1 / (H - t) + 1 / (H - t) = 2 / (H - t) := by ring
        linarith
      calc Λ n * (n : ℝ) ^ (-σ) *
            ‖((2 * π : ℝ) : ℂ)⁻¹ *
              (∫ u in (-(H + t))..(H - t),
                (((v / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) /
                  ((c : ℂ) + (u : ℂ) * I) ^ 2)) -
              (if 1 ≤ v / (n : ℝ) then (Real.log (v / (n : ℝ)) : ℂ) else 0)‖
          ≤ Λ n * (n : ℝ) ^ (-σ) * (((v / (n : ℝ)) ^ c / 2) * (1 / (H + t) + 1 / (H - t))) := by
            gcongr
        _ ≤ Λ n * (n : ℝ) ^ (-σ) * (((v / (n : ℝ)) ^ c / 2) * (2 / (H - t))) := by
            gcongr
        _ = (Λ n / (n : ℝ) ^ (3 : ℕ)) * (v ^ c / (H - t)) := by
            rw [Real.div_rpow hv_pos.le hn_pos.le, Real.rpow_neg hn_pos.le]
            have hnp : (n : ℝ) ^ σ * (n : ℝ) ^ c = (n : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_add hn_pos, show σ + c = (3 : ℕ) by dsimp only [c]; norm_num,
                Real.rpow_natCast]
            have hnp_ne : (n : ℝ) ^ (3 : ℕ) ≠ 0 := by positivity
            have hns_ne : (n : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            have hnc_ne : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            have hB_ne : H - t ≠ 0 := hB.ne'
            rw [← hnp]
            field_simp [hns_ne, hnc_ne, hB_ne]
        _ ≤ (Λ n / (n : ℝ) ^ (3 : ℕ)) * (2 * v ^ c / (H - t)) := by
            gcongr; linarith [Real.rpow_pos_of_pos hv_pos c]
  -- Sum `g n - main n` over `n : ℕ`.
  have hmain_supp : ∀ n : ℕ, n ∉ Finset.Icc 1 ⌊v⌋₊ → main n = 0 := by
    intro n hn
    dsimp only [main]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte]
      have hgt : v < (n : ℝ) := by
        rw [Finset.mem_Icc] at hn
        have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hgt_fl : ⌊v⌋₊ < n := by omega
        exact (Nat.lt_floor_add_one v).trans_le (by exact_mod_cast hgt_fl)
      simp [not_le.mpr hgt]
  have hmain_tsum : ∑' n : ℕ, main n =
      ∑ n ∈ Finset.Icc 1 ⌊v⌋₊,
        ((Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (v / (n : ℝ)) : ℂ)) := by
    rw [tsum_eq_sum hmain_supp]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, hnfl⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hnle : (n : ℝ) ≤ v := (Nat.cast_le.mpr hnfl).trans (Nat.floor_le hv_pos.le)
    simp [main, hn0, hnle]
  have hsum_main : Summable main := summable_of_ne_finset_zero hmain_supp
  have hsum_err_rhs :
      Summable fun n : ℕ ↦ ((Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * (2 * v ^ c / (H - t)) :=
    hsumΛ3.1.mul_right _
  have hsum_diff_norm : Summable fun n : ℕ ↦ ‖g n - main n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_err hsum_err_rhs
  have hsum_diff : Summable fun n : ℕ ↦ g n - main n := hsum_diff_norm.of_norm
  have hsum_g : Summable g := by
    simpa using hsum_diff.add hsum_main
  have htsum_g : ((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ y in (-H)..H, (-logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I)) * K y) =
      ∑' n : ℕ, g n := by
    rw [hswap, ← tsum_mul_left]
  rw [htsum_g, ← hmain_tsum, ← hsum_g.tsum_sub hsum_main]
  calc ‖∑' n : ℕ, (g n - main n)‖
      ≤ ∑' n : ℕ, ‖g n - main n‖ := norm_tsum_le_tsum_norm hsum_diff_norm
    _ ≤ ∑' n : ℕ, ((Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * (2 * v ^ c / (H - t)) :=
        hsum_diff_norm.tsum_le_tsum hterm_err hsum_err_rhs
    _ = (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 : ℕ)) * (2 * v ^ c / (H - t)) := tsum_mul_right
    _ ≤ 2 * (2 * v ^ c / (H - t)) := by gcongr; exact hsumΛ3.2
    _ = 4 * v ^ c / (H - t) := by ring

/-! ## Section 2: Part A — Mean Value Theorem from `Re s = 1 / 2` to `σ₀` -/

/-- Under the Riemann hypothesis, for `T ≥ 10`, `exp 2 ≤ x ≤ T ^ 2`, and a critical-strip zero
`ρ = 1 / 2 + iγ` with `T < γ ≤ 2 * T`, the derivative norm `‖deriv riemannZeta ρ‖` is bounded by
`2 * log T * ‖riemannZeta (σ₀ + iγ)‖ * exp (C_A * log T / log x)`, where `σ₀ = 1/2 + 1/log x`. -/
theorem exists_norm_deriv_le_log_mul_norm_riemannZeta (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T x : ℝ}, 10 ≤ T → Real.exp 2 ≤ x → x ≤ T ^ 2 →
      ∀ {ρ : ℂ}, ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T →
        ‖deriv riemannZeta ρ‖ ≤
          2 * Real.log T *
            ‖riemannZeta (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + (ρ.im : ℂ) * I)‖ *
            Real.exp (C * Real.log T / Real.log x) := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  refine ⟨2 * C₁ + 1, by positivity, fun {T x} hT hx_lo hx_hi {ρ} hρ ↦ ?_⟩
  set γ : ℝ := ρ.im
  set σ₀ : ℝ := 1 / 2 + 1 / Real.log x
  have hρ_2T : ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) := (Finset.mem_sdiff.mp hρ).1
  have hρ_nT : ρ ∉ RiemannZeta.PairCorrelation.zetaZerosIoc T := (Finset.mem_sdiff.mp hρ).2
  have hζρ : riemannZeta ρ = 0 := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).1
  have hγ_pos : 0 < γ := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).2.1
  have hγ_le : γ ≤ 2 * T := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_2T).2.2
  have hγ_gt : T < γ := by
    by_contra hle; push Not at hle
    exact hρ_nT (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζρ, hγ_pos, hle⟩)
  have hρ_re : ρ.re = 1 / 2 := by
    have hntriv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have him : (-2 * ((n : ℂ) + 1)).im = 0 := by simp
      linarith [show γ = (-2 * ((n : ℂ) + 1)).im from rfl]
    have hρ1 : ρ ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h; simp only [one_im] at him; linarith
    exact hRH ρ hζρ hntriv hρ1
  have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I := by
    apply Complex.ext <;> simp [hρ_re, γ]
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
    calc Real.log x ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith [Real.exp_pos 2]) hx_hi
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  have hσ₀_gt : (1 / 2 : ℝ) < σ₀ := by dsimp only [σ₀]; linarith [div_pos one_pos hlogx_pos]
  have hσ₀_le1 : σ₀ ≤ 1 := by
    dsimp only [σ₀]
    have : 1 / Real.log x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlogx_ge2
    linarith
  by_cases hd0 : deriv riemannZeta ρ = 0
  · rw [hd0, norm_zero]; positivity
  have hd_pos : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr hd0
  -- Define `F(σ) = log (‖ζ(σ + iγ)‖ / (σ - 1/2))` on `(1/2, σ₀]`, extended by `log ‖ζ'(ρ)‖`.
  let F : ℝ → ℝ := fun σ ↦
    if σ = 1 / 2 then Real.log ‖deriv riemannZeta ρ‖
    else Real.log (‖riemannZeta ((σ : ℂ) + (γ : ℂ) * I)‖ / (σ - 1 / 2))
  have hζ_ne : ∀ σ : ℝ, 1 / 2 < σ → riemannZeta ((σ : ℂ) + (γ : ℂ) * I) ≠ 0 := fun σ hσ ↦
    riemannZeta_ne_zero_of_half_lt_re hRH (by simpa using hσ)
  have hne1 : ∀ σ : ℝ, (σ : ℂ) + (γ : ℂ) * I ≠ 1 := fun σ h ↦ by
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add,
      add_zero, one_im] at him
    linarith
  -- Step 1: Continuity of `F` on `Icc (1/2) σ₀`.
  have hF_cont : ContinuousOn F (Set.Icc (1 / 2) σ₀) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with rfl | hgt
    · -- Continuity at `σ = 1/2` from the right via `HasDerivAt` of `riemannZeta` at `ρ`.
      have hdiff_ρ : HasDerivAt riemannZeta (deriv riemannZeta ρ) ρ :=
        (differentiableAt_riemannZeta (by rw [hρ_eq]; exact hne1 (1 / 2))).hasDerivAt
      have hline_deriv : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (γ : ℂ) * I) 1 (1 / 2) := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 / 2 : ℝ))).add_const ((γ : ℂ) * I)
      have hdiff_ρ' : HasDerivAt riemannZeta (deriv riemannZeta ρ)
          (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I) := by rwa [← hρ_eq]
      have hcomp : HasDerivAt (fun x : ℝ ↦ riemannZeta ((x : ℂ) + (γ : ℂ) * I))
          (deriv riemannZeta ρ) (1 / 2) := by
        have h := (hdiff_ρ'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (1 / 2) hline_deriv
        simpa [Function.comp_def, hρ_eq] using h
      have hslope : Tendsto (fun x : ℝ ↦ (x - 1 / 2)⁻¹ •
          (riemannZeta ((x : ℂ) + (γ : ℂ) * I) - riemannZeta ρ))
          (𝓝[≠] (1 / 2)) (𝓝 (deriv riemannZeta ρ)) :=
        (hasDerivAt_iff_tendsto_slope.mp hcomp).congr'
          (Eventually.of_forall fun x ↦ by rw [slope_def_module, hρ_eq])
      have hnorm_lim : Tendsto (fun x : ℝ ↦ ‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖ / (x - 1 / 2))
          (𝓝[>] (1 / 2)) (𝓝 ‖deriv riemannZeta ρ‖) := by
        have h1 := (hslope.norm).mono_left (nhdsWithin_mono (1 / 2)
          (s := Set.Ioi (1 / 2 : ℝ)) (t := {(1 / 2 : ℝ)}ᶜ)
          (fun x hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)))
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : (1 / 2 : ℝ) < x)
        rw [hζρ, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
          inv_mul_eq_div]
      have hlog_lim : Tendsto
          (fun x : ℝ ↦ Real.log (‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖ / (x - 1 / 2)))
          (𝓝[>] (1 / 2)) (𝓝 (Real.log ‖deriv riemannZeta ρ‖)) :=
        (Real.continuousAt_log hd_pos.ne').tendsto.comp hnorm_lim
      have hF_lim : Tendsto F (𝓝[Set.Icc (1 / 2) σ₀] (1 / 2)) (𝓝 (F (1 / 2))) := by
        have hF_half : F (1 / 2) = Real.log ‖deriv riemannZeta ρ‖ := by simp [F]
        rw [hF_half, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlog_lim ε hε
        refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · simp [F, hε]
        · have hx_ne : x ≠ 1 / 2 := ne_of_gt hlt
          simp only [F, hx_ne, ↓reduceIte]
          exact hδ hlt hdist
      exact hF_lim
    · -- Continuity at `σ ∈ (1/2, σ₀]`.
      have hne_half : σ ≠ 1 / 2 := ne_of_gt hgt
      have hF_ev : F =ᶠ[𝓝 σ] fun x ↦
          Real.log (‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖ / (x - 1 / 2)) := by
        filter_upwards [eventually_ne_nhds hne_half] with x hx
        simp only [F, hx, ↓reduceIte]
      have hcont_at : ContinuousAt
          (fun x : ℝ ↦ Real.log (‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖ / (x - 1 / 2))) σ := by
        have hζ_cont : ContinuousAt (fun x : ℝ ↦ riemannZeta ((x : ℂ) + (γ : ℂ) * I)) σ :=
          (differentiableAt_riemannZeta (hne1 σ)).continuousAt.comp_of_eq
            (Complex.continuous_ofReal.add continuous_const).continuousAt rfl
        have hq_cont : ContinuousAt
            (fun x : ℝ ↦ ‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖ / (x - 1 / 2)) σ :=
          hζ_cont.norm.div (continuousAt_id.sub continuousAt_const) (by linarith)
        have hq_pos : 0 < ‖riemannZeta ((σ : ℂ) + (γ : ℂ) * I)‖ / (σ - 1 / 2) :=
          div_pos (norm_pos_iff.mpr (hζ_ne σ hgt)) (by linarith)
        exact hq_cont.log hq_pos.ne'
      exact (hcont_at.congr hF_ev.symm).continuousWithinAt
  -- Step 2: Derivative of `F` on `Ioo (1/2) σ₀`.
  have hF_deriv : ∀ ξ ∈ Set.Ioo (1 / 2) σ₀,
      HasDerivAt F ((logDeriv riemannZeta ((ξ : ℂ) + (γ : ℂ) * I)).re - 1 / (ξ - 1 / 2)) ξ := by
    intro ξ hξ
    have hξ_gt : 1 / 2 < ξ := hξ.1
    have hF_ev : F =ᶠ[𝓝 ξ] fun x ↦
        Real.log ‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖ - Real.log (x - 1 / 2) := by
      filter_upwards [eventually_gt_nhds hξ_gt] with x hx
      have hx_ne : x ≠ 1 / 2 := ne_of_gt hx
      simp only [F, hx_ne, ↓reduceIte]
      rw [Real.log_div (norm_ne_zero_iff.mpr (hζ_ne x hx)) (by linarith)]
    have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (γ : ℂ) * I) 1 ξ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).add_const ((γ : ℂ) * I)
    have hζd : HasDerivAt riemannZeta (deriv riemannZeta ((ξ : ℂ) + (γ : ℂ) * I))
        ((ξ : ℂ) + (γ : ℂ) * I) :=
      (differentiableAt_riemannZeta (hne1 ξ)).hasDerivAt
    have hcomp := (hζd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ξ hline
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log ‖riemannZeta ((x : ℂ) + (γ : ℂ) * I)‖)
        (logDeriv riemannZeta ((ξ : ℂ) + (γ : ℂ) * I)).re ξ := by
      have h := hasDerivAt_log_norm_complex_of_re
        (by simpa [Function.comp_def] using hcomp) (hζ_ne ξ hξ_gt)
      simpa only [logDeriv_apply] using h
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1 / 2)) (1 / (ξ - 1 / 2)) ξ := by
      have hd : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 ξ := (hasDerivAt_id ξ).sub_const (1 / 2 : ℝ)
      simpa only [one_div] using hd.log (sub_ne_zero.mpr (ne_of_gt hξ_gt))
    exact (h1.sub h2).congr_of_eventuallyEq hF_ev
  -- Step 3: Apply the Mean Value Theorem on `[1/2, σ₀]`.
  obtain ⟨ξ, hξ_mem, hslope_eq⟩ := exists_hasDerivAt_eq_slope F
    (fun ξ ↦ (logDeriv riemannZeta ((ξ : ℂ) + (γ : ℂ) * I)).re - 1 / (ξ - 1 / 2))
    hσ₀_gt hF_cont hF_deriv
  -- Step 4: Lower bound `F'(ξ) ≥ -(2 * C₁ + 1) * log T` via partial fractions for `ζ'/ζ`.
  set s : ℂ := (ξ : ℂ) + (γ : ℂ) * I
  set c_ball : ℂ := (2 : ℂ) + (γ : ℂ) * I
  set S : Finset ℂ := RiemannZeta.zetaZerosInClosedBall c_ball 4
  have hs_ball : s ∈ closedBall c_ball 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have heq : s - c_ball = ((ξ - 2 : ℝ) : ℂ) := by simp only [s, c_ball]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hξ_mem.2])]
    linarith [hξ_mem.1]
  have hpf_s := hpf γ s hs_ball (hne1 ξ) (hζ_ne ξ hξ_mem.1)
  have hrem_re : (logDeriv riemannZeta s).re ≥
      -((s - 1)⁻¹).re +
        (∑ ρ' ∈ S, (RiemannZeta.zetaZeroOrder ρ' : ℂ) / (s - ρ')).re -
        C₁ * Real.log (|γ| + 2) := by
    have h1 := Complex.abs_re_le_norm
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ' ∈ S, (RiemannZeta.zetaZeroOrder ρ' : ℂ) / (s - ρ'))
    have h2 := (abs_le.mp (h1.trans hpf_s)).1
    simp only [sub_re, add_re] at h2
    linarith
  have hpole_bd : -((s - 1)⁻¹).re ≥ -1 := by
    have hnorm : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      calc (1 : ℝ) ≤ γ := by linarith
        _ = |(s - 1).im| := by simp [s, abs_of_pos (by linarith : 0 < γ)]
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).2
    linarith
  have hρ_mem_S : ρ ∈ S := by
    rw [RiemannZeta.mem_zetaZerosInClosedBall]
    refine ⟨?_, (RiemannZeta.riemannZeta₁_eq_zero_iff (by rw [hρ_eq]; exact hne1 (1 / 2))).mpr hζρ⟩
    rw [mem_closedBall, dist_eq_norm]
    have heq : ρ - c_ball = ((-3 / 2 : ℝ) : ℂ) := by
      rw [hρ_eq]; simp only [c_ball]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hsum_ge : (∑ ρ' ∈ S, (RiemannZeta.zetaZeroOrder ρ' : ℂ) / (s - ρ')).re ≥
      1 / (ξ - 1 / 2) := by
    rw [Complex.re_sum]
    have hnn : ∀ ρ' ∈ S, 0 ≤ ((RiemannZeta.zetaZeroOrder ρ' : ℂ) / (s - ρ')).re := by
      intro ρ' hρ'
      have hζ₁' : riemannZeta₁ ρ' = 0 := (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ').2
      have hre_le : ρ'.re ≤ 1 / 2 := by
        rcases le_or_gt ρ'.re 0 with hle0 | hgt0
        · linarith
        · have hne1' : ρ' ≠ 1 := fun h ↦ by
            rw [h, riemannZeta₁_one] at hζ₁'; exact one_ne_zero hζ₁'
          have hζ' : riemannZeta ρ' = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hne1').mp hζ₁'
          exact (re_eq_half_of_riemannZeta_eq_zero hRH hζ' hgt0).le
      rw [Complex.div_re]
      simp only [natCast_re, natCast_im, zero_mul, sub_re]
      have hdiff_pos : 0 < ξ - ρ'.re := by linarith [hξ_mem.1]
      have hs_re : s.re = ξ := by simp [s]
      rw [hs_re, zero_div, add_zero]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hdiff_pos.le) (Complex.normSq_nonneg _)
    have hterm_ρ : ((RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re ≥ 1 / (ξ - 1 / 2) := by
      have hord_pos : 1 ≤ RiemannZeta.zetaZeroOrder ρ :=
        RiemannZeta.zetaZeroOrder_pos_of_eq_zero hζρ (by rw [hρ_eq]; exact hne1 (1 / 2))
      have hsρ : s - ρ = ((ξ - 1 / 2 : ℝ) : ℂ) := by
        rw [hρ_eq]; simp only [s]; push_cast; ring
      rw [hsρ, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hord_pos) (by linarith [hξ_mem.1])
    exact hterm_ρ.trans (Finset.single_le_sum hnn hρ_mem_S)
  have hlogγ_le : Real.log (|γ| + 2) ≤ 2 * Real.log T := by
    rw [abs_of_pos (by linarith)]
    have hle : γ + 2 ≤ T ^ 2 := by nlinarith
    calc Real.log (γ + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hle
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  have hderiv_lb : (logDeriv riemannZeta s).re - 1 / (ξ - 1 / 2) ≥
      -(2 * C₁ + 1) * Real.log T := by
    have h1_le : (1 : ℝ) ≤ Real.log T := by linarith
    nlinarith
  -- Step 5: Unpack the MVT slope identity and exponentiate.
  have hF_diff : F (1 / 2) - F σ₀ ≤ (2 * C₁ + 1) * Real.log T / Real.log x := by
    have hmul : F σ₀ - F (1 / 2) =
        ((logDeriv riemannZeta s).re - 1 / (ξ - 1 / 2)) * (σ₀ - 1 / 2) := by
      have hne : σ₀ - 1 / 2 ≠ 0 := by linarith
      rw [hslope_eq, div_mul_cancel₀ _ hne]
    have hsub : σ₀ - 1 / 2 = 1 / Real.log x := by dsimp only [σ₀]; ring
    rw [hsub] at hmul
    have hrhs : (2 * C₁ + 1) * Real.log T / Real.log x =
        (2 * C₁ + 1) * Real.log T * (1 / Real.log x) := by ring
    nlinarith [div_pos one_pos hlogx_pos]
  have hF_half : F (1 / 2) = Real.log ‖deriv riemannZeta ρ‖ := by simp [F]
  have hF_σ₀ : F σ₀ = Real.log (‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ * Real.log x) := by
    have hne : σ₀ ≠ 1 / 2 := ne_of_gt hσ₀_gt
    simp only [F, hne, ↓reduceIte]
    have hsub : σ₀ - 1 / 2 = 1 / Real.log x := by dsimp only [σ₀]; ring
    rw [hsub, div_div_eq_mul_div, div_one]
  rw [hF_half, hF_σ₀] at hF_diff
  have hζσ₀_pos : 0 < ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ * Real.log x :=
    mul_pos (norm_pos_iff.mpr (hζ_ne σ₀ hσ₀_gt)) hlogx_pos
  have hexp := Real.exp_le_exp.mpr (show Real.log ‖deriv riemannZeta ρ‖ ≤
      Real.log (‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ * Real.log x) +
        (2 * C₁ + 1) * Real.log T / Real.log x by linarith)
  rw [Real.exp_log hd_pos, Real.exp_add, Real.exp_log hζσ₀_pos] at hexp
  calc ‖deriv riemannZeta ρ‖
      ≤ ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ * Real.log x *
          Real.exp ((2 * C₁ + 1) * Real.log T / Real.log x) := hexp
    _ ≤ ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ * (2 * Real.log T) *
          Real.exp ((2 * C₁ + 1) * Real.log T / Real.log x) := by gcongr
    _ = 2 * Real.log T * ‖riemannZeta ((σ₀ : ℂ) + (γ : ℂ) * I)‖ *
          Real.exp ((2 * C₁ + 1) * Real.log T / Real.log x) := by ring
where
  hasDerivAt_log_norm_complex_of_re {g : ℝ → ℂ} {g' : ℂ} {σ : ℝ}
      (hg : HasDerivAt g g' σ) (hg0 : g σ ≠ 0) :
      HasDerivAt (fun x : ℝ ↦ Real.log ‖g x‖) (g' / g σ).re σ := by
    have hre : HasDerivAt (fun x : ℝ ↦ (g x).re) g'.re σ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hg
    have him : HasDerivAt (fun x : ℝ ↦ (g x).im) g'.im σ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hg
    have hnsq : HasDerivAt (fun x : ℝ ↦ (g x).re ^ 2 + (g x).im ^ 2)
        (2 * (g σ).re * g'.re + 2 * (g σ).im * g'.im) σ := by
      have h1 := hre.pow 2
      have h2 := him.pow 2
      convert h1.add h2 using 1; ring
    have hnsq_pos : 0 < (g σ).re ^ 2 + (g σ).im ^ 2 := by
      have := Complex.normSq_pos.mpr hg0
      rwa [Complex.normSq_apply, ← sq, ← sq] at this
    have hlog := (hnsq.log hnsq_pos.ne').const_mul (1 / 2 : ℝ)
    have heq : (fun x : ℝ ↦ Real.log ‖g x‖) =
        (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((g x).re ^ 2 + (g x).im ^ 2)) := by
      ext x
      rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply, ← sq,
        ← sq]
      ring
    rw [heq]
    convert hlog using 1
    rw [Complex.div_re, Complex.normSq_apply, ← sq, ← sq]
    have hne' : (g σ).re ^ 2 + (g σ).im ^ 2 ≠ 0 := hnsq_pos.ne'
    field_simp [hne']

/-! ## Section 3: Part B — Selberg Contour Shift and General Pointwise Bound -/

/-- Exact cancellation bound for the zero-kernel integral over `u = σ - 1/2 ∈ [1/log x, 3/2]`:
the real part integrates to at most `2 / (1 + Δ ^ 2)`. -/
theorem integral_zero_kernel_re_le {x Δ : ℝ} (hx : Real.exp 2 ≤ x) :
    ∫ σ in (1 / 2 + 1 / Real.log x)..(2 : ℝ),
      (((x : ℂ) ^ (-(((σ - 1 / 2 : ℝ) : ℂ) + (Δ : ℂ) * I)) - 1) /
        (((σ - 1 / 2 : ℝ) : ℂ) + (Δ : ℂ) * I) ^ 2).re ≤
      2 / (1 + Δ ^ 2) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  set u₀ : ℝ := 1 / Real.log x
  have hu₀_pos : 0 < u₀ := div_pos one_pos hlogx_pos
  have hu₀_le : u₀ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlogx_ge2
  -- Shift variable `u = σ - 1/2` from `[1/2 + u₀, 2]` to `[u₀, 3/2]`.
  have hshift := intervalIntegral.integral_comp_sub_right
    (f := fun u : ℝ ↦ (((x : ℂ) ^ (-((u : ℂ) + (Δ : ℂ) * I)) - 1) /
      ((u : ℂ) + (Δ : ℂ) * I) ^ 2).re)
    (a := 1 / 2 + u₀) (b := 2) (1 / 2 : ℝ)
  have hlo : 1 / 2 + u₀ - 1 / 2 = u₀ := by ring
  have hhi : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [hlo, hhi] at hshift
  rw [hshift]
  -- Split into `x ^ (-(u + iΔ)) / (u + iΔ)^2` and `-1 / (u + iΔ)^2`.
  have hden_ne : ∀ u ∈ Set.uIcc u₀ (3 / 2), ((u : ℂ) + (Δ : ℂ) * I) ^ 2 ≠ 0 := by
    intro u hu h0
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hre := congrArg Complex.re (sq_eq_zero_iff.mp h0)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, zero_re] at hre
    linarith [hu.1]
  have hcont_lhs : ContinuousOn
      (fun u : ℝ ↦ (((x : ℂ) ^ (-((u : ℂ) + (Δ : ℂ) * I)) - 1) /
        ((u : ℂ) + (Δ : ℂ) * I) ^ 2).re) (Set.uIcc u₀ (3 / 2)) := by
    have hline : Continuous fun u : ℝ ↦ (u : ℂ) + (Δ : ℂ) * I :=
      Complex.continuous_ofReal.add continuous_const
    have hnum : Continuous fun u : ℝ ↦ (x : ℂ) ^ (-((u : ℂ) + (Δ : ℂ) * I)) - 1 :=
      (hline.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).sub continuous_const
    exact Complex.continuous_re.comp_continuousOn
      (hnum.continuousOn.div (hline.pow 2).continuousOn hden_ne)
  have hcont_rhs : ContinuousOn
      (fun u : ℝ ↦ x ^ (-u) / (u₀ ^ 2 + Δ ^ 2) + (Δ ^ 2 - u ^ 2) / (u ^ 2 + Δ ^ 2) ^ 2)
      (Set.uIcc u₀ (3 / 2)) := by
    have h1 : ContinuousOn (fun u : ℝ ↦ x ^ (-u) / (u₀ ^ 2 + Δ ^ 2)) (Set.uIcc u₀ (3 / 2)) :=
      ((continuous_const.rpow continuous_neg fun _ ↦ Or.inl hx_pos.ne').div_const _).continuousOn
    have h2 : ContinuousOn (fun u : ℝ ↦ (Δ ^ 2 - u ^ 2) / (u ^ 2 + Δ ^ 2) ^ 2)
        (Set.uIcc u₀ (3 / 2)) := by
      refine ((continuous_const.sub (continuous_pow 2)).continuousOn).div
        (((continuous_pow 2).add continuous_const).pow 2).continuousOn fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have : 0 < u ^ 2 + Δ ^ 2 := by nlinarith [hu.1, sq_nonneg Δ]
      positivity
    exact h1.add h2
  have hpt : ∀ u ∈ Set.Icc u₀ (3 / 2),
      (((x : ℂ) ^ (-((u : ℂ) + (Δ : ℂ) * I)) - 1) / ((u : ℂ) + (Δ : ℂ) * I) ^ 2).re ≤
      x ^ (-u) / (u₀ ^ 2 + Δ ^ 2) + (Δ ^ 2 - u ^ 2) / (u ^ 2 + Δ ^ 2) ^ 2 := by
    intro u hu
    rw [sub_div, Complex.sub_re]
    have h1 : (((x : ℂ) ^ (-((u : ℂ) + (Δ : ℂ) * I))) / ((u : ℂ) + (Δ : ℂ) * I) ^ 2).re ≤
        x ^ (-u) / (u₀ ^ 2 + Δ ^ 2) := by
      calc (((x : ℂ) ^ (-((u : ℂ) + (Δ : ℂ) * I))) / ((u : ℂ) + (Δ : ℂ) * I) ^ 2).re
          ≤ ‖((x : ℂ) ^ (-((u : ℂ) + (Δ : ℂ) * I))) / ((u : ℂ) + (Δ : ℂ) * I) ^ 2‖ :=
            Complex.re_le_norm _
        _ = x ^ (-u) / (u ^ 2 + Δ ^ 2) := by
            rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sq_norm,
              Complex.normSq_apply]
            have hre : (-((u : ℂ) + (Δ : ℂ) * I)).re = -u := by simp
            have hre2 : ((u : ℂ) + (Δ : ℂ) * I).re = u := by simp
            have him2 : ((u : ℂ) + (Δ : ℂ) * I).im = Δ := by simp
            rw [hre, hre2, him2, sq, sq]
        _ ≤ x ^ (-u) / (u₀ ^ 2 + Δ ^ 2) := by
            exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _)
              (by positivity) (by nlinarith [hu.1])
    have h2 : -((1 : ℂ) / ((u : ℂ) + (Δ : ℂ) * I) ^ 2).re =
        (Δ ^ 2 - u ^ 2) / (u ^ 2 + Δ ^ 2) ^ 2 := by
      rw [one_div, Complex.inv_re, map_pow, Complex.normSq_apply]
      have hre2 : (((u : ℂ) + (Δ : ℂ) * I) ^ 2).re = u ^ 2 - Δ ^ 2 := by
        rw [sq]; simp [mul_re]; ring
      have hre1 : ((u : ℂ) + (Δ : ℂ) * I).re = u := by simp
      have him1 : ((u : ℂ) + (Δ : ℂ) * I).im = Δ := by simp
      rw [hre2, hre1, him1, ← sq, ← sq]
      ring
    linarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    hcont_lhs.intervalIntegrable hcont_rhs.intervalIntegrable hpt
  -- Compute the RHS integral explicitly via FTC!
  have hderiv1 : ∀ u ∈ Set.uIcc u₀ (3 / 2),
      HasDerivAt (fun v : ℝ ↦ -(x ^ (-v) / Real.log x) / (u₀ ^ 2 + Δ ^ 2))
        (x ^ (-u) / (u₀ ^ 2 + Δ ^ 2)) u := by
    intro u _
    have h1 := (hasDerivAt_neg u).const_rpow hx_pos
    have h2 := (h1.div_const (Real.log x)).neg.div_const (u₀ ^ 2 + Δ ^ 2)
    convert h2 using 1
    field_simp [hlogx_pos.ne']
  have hderiv2 : ∀ u ∈ Set.uIcc u₀ (3 / 2),
      HasDerivAt (fun v : ℝ ↦ v / (v ^ 2 + Δ ^ 2))
        ((Δ ^ 2 - u ^ 2) / (u ^ 2 + Δ ^ 2) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hpos : 0 < u ^ 2 + Δ ^ 2 := by nlinarith [hu.1, sq_nonneg Δ]
    have hd : HasDerivAt (fun v : ℝ ↦ v / (v ^ 2 + Δ ^ 2))
        ((1 * (u ^ 2 + Δ ^ 2) - u * ((2 : ℕ) * u ^ (2 - 1) * 1)) / (u ^ 2 + Δ ^ 2) ^ 2) u :=
      (hasDerivAt_id u).div (((hasDerivAt_id u).pow 2).add_const (Δ ^ 2)) hpos.ne'
    convert hd using 1
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ (hderiv1 u hu).add (hderiv2 u hu)) hcont_rhs.intervalIntegrable
  refine hmono.trans ?_
  rw [hftc]
  dsimp only [Pi.add_apply]
  have hxu₀ : x ^ (-u₀) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hx_pos, show Real.log x * -u₀ = -1 by
      dsimp only [u₀]; field_simp [hlogx_pos.ne'] ]
  have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hneg_pos : 0 ≤ x ^ (-(3 / 2 : ℝ)) / Real.log x / (u₀ ^ 2 + Δ ^ 2) := by positivity
  have hcancel : (x ^ (-u₀) / Real.log x) / (u₀ ^ 2 + Δ ^ 2) - u₀ / (u₀ ^ 2 + Δ ^ 2) ≤ 0 := by
    rw [hxu₀]
    have h1 : Real.exp (-1) / Real.log x ≤ u₀ := by
      dsimp only [u₀]
      exact div_le_div_of_nonneg_right hexp_le1 hlogx_pos.le
    have h2 : (Real.exp (-1) / Real.log x) / (u₀ ^ 2 + Δ ^ 2) ≤ u₀ / (u₀ ^ 2 + Δ ^ 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  have h32 : (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + Δ ^ 2) ≤ 2 / (1 + Δ ^ 2) := by
    calc (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + Δ ^ 2)
        ≤ (3 / 2 : ℝ) / (1 + Δ ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ ≤ 2 / (1 + Δ ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  simp only [neg_div]
  linarith


end PaperLib.ZetaDerivativeMoments
