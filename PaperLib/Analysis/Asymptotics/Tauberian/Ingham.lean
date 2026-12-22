module

public import PaperLib.Analysis.Asymptotics.Tauberian.InghamCounterexample
public import PaperLib.Analysis.Asymptotics.Tauberian.InghamKernel
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Analysis.Asymptotics.Tauberian.InghamSaddle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Ingham's Tauberian Theorem for Exponential-Inverse Asymptotics

This module proves Ingham's 1941 Tauberian theorem for monotone nonnegative sequences whose
Laplace series $\sum_{n=0}^{\infty} R(n) \mathrm{e}^{-n z}$ (or power series at
$q = \mathrm{e}^{-z}$) exhibits exponential growth $\rho z^\tau \mathrm{e}^{\xi / z}$ uniformly
inside every Stolz sector $\Sigma_{\Delta}$ ($\Delta > 0$) as $z \to 0$. It builds on
`PaperLib.Analysis.Asymptotics.Tauberian.InghamKernel` (re-exporting `stolzSector` and
`fejerKernel`), `PaperLib.Analysis.Asymptotics.Tauberian.InghamSaddle`, and
`PaperLib.Analysis.Asymptotics.Tauberian.InghamCounterexample` (re-exporting
`inghamCounterexample` and its real-axis sharpness results).

## Main declarations

- `Asymptotics.isEquivalent_of_stolz_laplace_exp_inv`: Ingham's Tauberian theorem for Laplace
  series on Stolz sectors.
- `Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv`: power-series specialization at
  $q = \mathrm{e}^{-z}$.

## References

* Suverchla Arora, Meenakshi Rana, Shruti Sharma, Nilanjan Bag, *Colored Partitions and Minimal
  Excludants*, arXiv:2610.34155 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Upper Bound -/

private lemma tendsto_delta_div_sqrt_div {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ δ / Real.sqrt (ξ / N)) atTop atTop := by
  refine (tendsto_const_nhds.pos_mul_atTop hδ (tendsto_inv_nhdsGT_zero.comp ?_)).congr
    fun _ ↦ rfl
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hdiv : Tendsto (fun N : ℕ ↦ ξ / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsq := hdiv.sqrt
    rwa [Real.sqrt_zero] at hsq
  · exact eventually_atTop.mpr
      ⟨1, fun N hN ↦ Real.sqrt_pos.mpr (div_pos hξ (Nat.cast_pos.mpr hN))⟩

private lemma ingham_upper_window_le {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ : ℝ} (τ : ℝ) {ξ c δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hc_pos : 0 < c) (hδ : 0 < δ)
    {N : ℕ} (hN : 1 ≤ N) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    let a := (N : ℝ) + c * H
    let M_N := ⌊2 * c * H⌋₊
    (R N / inghamModel ρ τ ξ N) * Real.exp (-2 * c * δ) *
        (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) ≤
      Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) *
        ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) := by
  intro y H a M_N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hM_pos : 0 < inghamModel ρ τ ξ N := inghamModel_pos hρ hξ hN
  have h_sum_le : ∑ m ∈ Finset.range (M_N + 1),
        R N * Real.exp (-(N : ℝ) * y - 2 * c * δ) * fejerKernel ((m : ℝ) / H - c) ≤
      ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) := by
    have h_term : ∀ m ∈ Finset.range (M_N + 1),
        R N * Real.exp (-(N : ℝ) * y - 2 * c * δ) * fejerKernel ((m : ℝ) / H - c) ≤
          R (N + m) * Real.exp (-((N + m : ℕ) : ℝ) * y) *
            fejerKernel ((((N + m : ℕ) : ℝ) - a) / H) := fun m hm ↦ by
      have hm_le : (m : ℝ) ≤ 2 * c * H :=
        le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
          (Nat.floor_le (by positivity))
      have hk_eq : (((N + m : ℕ) : ℝ) - a) / H = (m : ℝ) / H - c := by
        dsimp only [a]; push_cast; field_simp [hH_pos.ne']; ring
      have hexp : Real.exp (-(N : ℝ) * y - 2 * c * δ) ≤
          Real.exp (-((N + m : ℕ) : ℝ) * y) := by
        refine Real.exp_le_exp.mpr ?_
        have hmy : (m : ℝ) * y ≤ 2 * c * δ := by
          calc (m : ℝ) * y ≤ (2 * c * H) * y := mul_le_mul_of_nonneg_right hm_le hy_pos.le
            _ = 2 * c * δ := by dsimp only [H]; field_simp [hy_pos.ne']
        push_cast; linarith
      rw [hk_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hR_mono (Nat.le_add_right N m)) hexp
        (Real.exp_pos _).le (hR_nonneg _)) (fejerKernel_nonneg _)
    have h_inj : Function.Injective (fun m : ℕ ↦ N + m) := fun _ _ h ↦ Nat.add_left_cancel h
    have hsum_full : Summable fun n : ℕ ↦
        R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) :=
      (hR_sum y hy_pos).of_nonneg_of_le
        (fun n ↦ mul_nonneg (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le) (fejerKernel_nonneg _))
        fun n ↦ mul_le_of_le_one_right (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le)
          (fejerKernel_le_one _)
    calc ∑ m ∈ Finset.range (M_N + 1),
          R N * Real.exp (-(N : ℝ) * y - 2 * c * δ) * fejerKernel ((m : ℝ) / H - c)
        ≤ ∑ m ∈ Finset.range (M_N + 1),
            R (N + m) * Real.exp (-((N + m : ℕ) : ℝ) * y) *
              fejerKernel ((((N + m : ℕ) : ℝ) - a) / H) := Finset.sum_le_sum h_term
      _ = ∑ n ∈ (Finset.range (M_N + 1)).image (fun m ↦ N + m),
            R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) :=
          (Finset.sum_image (f := fun n ↦ R n * Real.exp (-(n : ℝ) * y) *
            fejerKernel (((n : ℝ) - a) / H)) (fun _ _ _ _ h ↦ h_inj h)).symm
      _ ≤ ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) :=
          hsum_full.sum_le_tsum _ fun n _ ↦
            mul_nonneg (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le) (fejerKernel_nonneg _)
  have h_fac : ∑ m ∈ Finset.range (M_N + 1),
        R N * Real.exp (-(N : ℝ) * y - 2 * c * δ) * fejerKernel ((m : ℝ) / H - c) =
      R N * Real.exp (-(N : ℝ) * y) * Real.exp (-2 * c * δ) *
        ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sub_eq_add_neg, show -(2 * c * δ) = -2 * c * δ by ring, Real.exp_add]; ring
  have hexp_inv : Real.exp ((N : ℝ) * y) * Real.exp (-(N : ℝ) * y) = 1 := by
    rw [← Real.exp_add]; simp
  have h_eq : (R N / inghamModel ρ τ ξ N) * Real.exp (-2 * c * δ) *
        (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) =
      Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) *
        (R N * Real.exp (-(N : ℝ) * y) * Real.exp (-2 * c * δ) *
          ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) := by
    calc (R N / inghamModel ρ τ ξ N) * Real.exp (-2 * c * δ) *
          (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c))
        = (Real.exp ((N : ℝ) * y) * Real.exp (-(N : ℝ) * y)) *
            ((R N / inghamModel ρ τ ξ N) * Real.exp (-2 * c * δ) *
              (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c))) := by
          rw [hexp_inv, one_mul]
      _ = Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) *
            (R N * Real.exp (-(N : ℝ) * y) * Real.exp (-2 * c * δ) *
              ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) := by
          field_simp [hH_pos.ne', hM_pos.ne']
  rw [h_eq, ← h_fac]
  exact mul_le_mul_of_nonneg_left h_sum_le (by positivity)

private lemma ingham_upper_bound {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)) ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, R N ≤ (1 + η) * inghamModel ρ τ ξ N := by
  have h_eps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ (1 + ε) ^ 2 / (1 - ε) ≤ 1 + η := by
    let ε : ℝ := min (1 / 4) (η / 8)
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε ≤ 1 / 4 := min_le_left _ _
    have hε2 : ε ≤ η / 8 := min_le_right _ _
    refine ⟨ε, hε0, by linarith, (div_le_iff₀ (by linarith)).mpr ?_⟩
    nlinarith
  rcases h_eps with ⟨ε, hε0, hε_half, hε_bd⟩
  have h_int_tendsto : Tendsto (fun c : ℝ ↦ ∫ u in (-c)..c, fejerKernel u) atTop
      (𝓝 (2 * Real.pi)) := by
    rw [← integral_fejerKernel]
    exact intervalIntegral_tendsto_integral integrable_fejerKernel tendsto_neg_atTop_atBot
      tendsto_id
  rcases eventually_atTop.mp (h_int_tendsto.eventually
      (Ioi_mem_nhds (by nlinarith [Real.pi_pos] : 2 * Real.pi * (1 - ε) < 2 * Real.pi)))
    with ⟨c₀, hc₀⟩
  let c : ℝ := max 1 c₀
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₀)
  have hc_int : 2 * Real.pi * (1 - ε) < ∫ u in (-c)..c, fejerKernel u := hc₀ c (le_max_right 1 c₀)
  let δ : ℝ := Real.log (1 + ε) / (4 * c)
  have hδ : 0 < δ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have h_exp_bd : Real.exp (2 * c * δ) < 1 + ε := by
    rw [show 2 * c * δ = Real.log (1 + ε) / 2 by dsimp only [δ]; field_simp [hc_pos.ne']; ring]
    exact (Real.exp_lt_exp.mpr (half_lt_self (Real.log_pos (by linarith)))).trans_eq
      (Real.exp_log (by linarith))
  let y : ℕ → ℝ := fun N ↦ Real.sqrt (ξ / N)
  let H : ℕ → ℝ := fun N ↦ δ / y N
  have hH_top : Tendsto H atTop atTop := tendsto_delta_div_sqrt_div hξ hδ
  have h_sad := tendsto_saddle_integral hR_nonneg hR_sum hρ hξ hT hδ c
  have h_rie := tendsto_riemannSum_fejerKernel hH_top hc_pos
  filter_upwards [eventually_ge_atTop 1,
    h_sad.eventually (Iio_mem_nhds
      (by nlinarith [Real.pi_pos] : 2 * Real.pi < 2 * Real.pi * (1 + ε))),
    h_rie.eventually (Ioi_mem_nhds hc_int)] with N hN h_sad_N h_rie_N
  have hM_pos : 0 < inghamModel ρ τ ξ N := inghamModel_pos hρ hξ hN
  let M_N : ℕ := ⌊2 * c * H N⌋₊
  have h_lhs_le := ingham_upper_window_le hR_nonneg hR_mono hR_sum τ hρ hξ hc_pos hδ hN
  dsimp only [] at h_lhs_le
  have h_div_le : R N / inghamModel ρ τ ξ N ≤
      (2 * Real.pi * (1 + ε)) / (Real.exp (-2 * c * δ) * (2 * Real.pi * (1 - ε))) := by
    have hpi_pos : 0 < 2 * Real.pi * (1 - ε) := by nlinarith [Real.pi_pos]
    have h1 : (R N / inghamModel ρ τ ξ N) * (Real.exp (-2 * c * δ) * (2 * Real.pi * (1 - ε))) ≤
        (R N / inghamModel ρ τ ξ N) * (Real.exp (-2 * c * δ) *
          ((H N)⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H N - c))) := by
      gcongr; exact div_nonneg (hR_nonneg N) hM_pos.le
    have h2 : (R N / inghamModel ρ τ ξ N) * (Real.exp (-2 * c * δ) *
          ((H N)⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H N - c))) <
        2 * Real.pi * (1 + ε) := by
      calc _ = (R N / inghamModel ρ τ ξ N) * Real.exp (-2 * c * δ) *
              ((H N)⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H N - c)) := by ring
        _ ≤ _ := h_lhs_le
        _ < 2 * Real.pi * (1 + ε) := h_sad_N
    exact (le_div_iff₀ (mul_pos (Real.exp_pos _) hpi_pos)).mpr (lt_of_le_of_lt h1 h2).le
  have h_ratio_le : R N / inghamModel ρ τ ξ N ≤ 1 + η := by
    calc R N / inghamModel ρ τ ξ N
        ≤ (2 * Real.pi * (1 + ε)) / (Real.exp (-2 * c * δ) * (2 * Real.pi * (1 - ε))) := h_div_le
      _ = Real.exp (2 * c * δ) * (1 + ε) / (1 - ε) := by
          rw [show (-2 * c * δ : ℝ) = -(2 * c * δ) by ring, Real.exp_neg]
          field_simp [Real.pi_pos.ne']
      _ ≤ (1 + ε) * (1 + ε) / (1 - ε) := by gcongr; linarith
      _ = (1 + ε) ^ 2 / (1 - ε) := by ring
      _ ≤ 1 + η := hε_bd
  exact (div_le_iff₀ hM_pos).mp h_ratio_le

/-! ### 2. Lower Bound Helpers -/

private lemma sum_inv_sq_tail_le {H c : ℝ} (hH : 0 < H) (hc : 0 < c) (K : ℕ) :
    H⁻¹ * ∑ k ∈ Finset.Icc 1 K, 1 / (c + (k : ℝ) / H) ^ 2 ≤ 1 / c := by
  have hsum_eq : ∑ k ∈ Finset.Icc 1 K, 1 / (c + (k : ℝ) / H) ^ 2 =
      ∑ m ∈ Finset.range K, 1 / (c + ((m + 1 : ℕ) : ℝ) / H) ^ 2 := by
    have h_bij : ∑ k ∈ Finset.Icc 1 K, 1 / (c + (k : ℝ) / H) ^ 2 =
        ∑ m ∈ Finset.range K, 1 / (c + ((m + 1 : ℕ) : ℝ) / H) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have hk_eq : k = k - 1 + 1 := by omega
        rw [← hk_eq]
    exact h_bij
  rw [hsum_eq, Finset.mul_sum]
  have hint_fn : ContinuousOn (fun u : ℝ ↦ 1 / (c + u) ^ 2) (uIcc 0 ((K : ℝ) / H)) := by
    intro u hu
    rw [uIcc_of_le (by positivity)] at hu
    have hu_pos : c + u ≠ 0 := by linarith [hu.1]
    exact ((continuousAt_const.add continuousAt_id).pow 2).inv₀
      (pow_ne_zero 2 hu_pos) |>.continuousWithinAt.congr
      (fun _ _ ↦ one_div _) (one_div _)
  have hint_sub : ∀ m ∈ Finset.range K,
      IntervalIntegrable (fun u : ℝ ↦ 1 / (c + u) ^ 2) volume ((m : ℝ) / H)
        (((m + 1 : ℕ) : ℝ) / H) := fun m hm ↦ by
    refine ContinuousOn.intervalIntegrable (hint_fn.mono ?_)
    rw [uIcc_of_le (by gcongr; exact Nat.cast_le.mpr (Nat.le_succ m)),
      uIcc_of_le (by positivity)]
    intro u hu
    refine ⟨le_trans (by positivity) hu.1, hu.2.trans ?_⟩
    gcongr; exact Nat.cast_le.mpr (Finset.mem_range.mp hm)
  have h_term : ∀ m ∈ Finset.range K,
      H⁻¹ * (1 / (c + ((m + 1 : ℕ) : ℝ) / H) ^ 2) ≤
        ∫ u in ((m : ℝ) / H)..(((m + 1 : ℕ) : ℝ) / H), 1 / (c + u) ^ 2 := fun m hm ↦ by
    have hle : (m : ℝ) / H ≤ ((m + 1 : ℕ) : ℝ) / H := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ m)
    have hlen : (((m + 1 : ℕ) : ℝ) / H) - (m : ℝ) / H = H⁻¹ := by
      push_cast; field_simp [hH.ne']; ring
    calc H⁻¹ * (1 / (c + ((m + 1 : ℕ) : ℝ) / H) ^ 2)
        = ∫ _ in ((m : ℝ) / H)..(((m + 1 : ℕ) : ℝ) / H),
            (1 / (c + ((m + 1 : ℕ) : ℝ) / H) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      _ ≤ ∫ u in ((m : ℝ) / H)..(((m + 1 : ℕ) : ℝ) / H), 1 / (c + u) ^ 2 := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint_sub m hm)
            fun u hu ↦ ?_
          have hu_pos : 0 < c + u := by linarith [hu.1, show (0 : ℝ) ≤ (m : ℝ) / H by positivity]
          refine one_div_le_one_div_of_le (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le ?_ 2)
          linarith [hu.2]
  have h_adj := intervalIntegral.sum_integral_adjacent_intervals (f := fun u : ℝ ↦ 1 / (c + u) ^ 2)
    (a := fun m : ℕ ↦ (m : ℝ) / H) (n := K)
    (fun m hm ↦ hint_sub m (Finset.mem_range.mpr hm))
  simp only [Nat.cast_zero, zero_div] at h_adj
  have h_deriv : ∀ u ∈ uIcc (0 : ℝ) ((K : ℝ) / H),
      HasDerivAt (fun t : ℝ ↦ -(c + t)⁻¹) (1 / (c + u) ^ 2) u := fun u hu ↦ by
    rw [uIcc_of_le (by positivity)] at hu
    have hcu : c + u ≠ 0 := by linarith [hu.1]
    have hd := ((hasDerivAt_id' u).const_add c).inv hcu |>.fun_neg
    refine hd.congr_deriv ?_
    rw [neg_div, neg_neg, one_div]
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hint_fn.intervalIntegrable
  calc ∑ m ∈ Finset.range K, H⁻¹ * (1 / (c + ((m + 1 : ℕ) : ℝ) / H) ^ 2)
      ≤ ∑ m ∈ Finset.range K,
          ∫ u in ((m : ℝ) / H)..(((m + 1 : ℕ) : ℝ) / H), 1 / (c + u) ^ 2 :=
        Finset.sum_le_sum h_term
    _ = ∫ u in (0 : ℝ)..((K : ℝ) / H), 1 / (c + u) ^ 2 := h_adj
    _ = -(c + (K : ℝ) / H)⁻¹ - -(c + 0)⁻¹ := h_ftc
    _ ≤ 1 / c := by
        rw [add_zero, sub_neg_eq_add, one_div]
        linarith [inv_nonneg.mpr (show 0 ≤ c + (K : ℝ) / H by positivity)]

private lemma sqrt_mul_identity {ξ : ℝ} (hξ : 0 ≤ ξ) {N n : ℕ} (hN : 1 ≤ N) :
    2 * Real.sqrt (ξ * n) - (n : ℝ) * Real.sqrt (ξ / N) =
      2 * Real.sqrt (ξ * N) - (N : ℝ) * Real.sqrt (ξ / N) -
        Real.sqrt (ξ / N) * (Real.sqrt n - Real.sqrt N) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  rw [Real.sqrt_mul hξ, Real.sqrt_mul hξ, Real.sqrt_div hξ]
  apply mul_right_cancel₀ hsqN.ne'
  have h_eq1 : (n : ℝ) * (Real.sqrt ξ / Real.sqrt N) * Real.sqrt N =
      Real.sqrt ξ * Real.sqrt n ^ 2 := by
    rw [mul_assoc, div_mul_cancel₀ _ hsqN.ne', Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have h_eq2 : (N : ℝ) * (Real.sqrt ξ / Real.sqrt N) * Real.sqrt N =
      Real.sqrt ξ * Real.sqrt N ^ 2 := by
    rw [mul_assoc, div_mul_cancel₀ _ hsqN.ne', Real.sq_sqrt hN_pos.le]; ring
  have h_eq3 : Real.sqrt ξ / Real.sqrt N * (Real.sqrt n - Real.sqrt N) ^ 2 * Real.sqrt N =
      Real.sqrt ξ * (Real.sqrt n - Real.sqrt N) ^ 2 := by
    rw [mul_right_comm, div_mul_cancel₀ _ hsqN.ne']
  rw [sub_mul, sub_mul, sub_mul, h_eq1, h_eq2, h_eq3]
  ring

private lemma tsum_pow_succ_mul_exp_neg_le (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * Real.exp (-(2 * t) * n)) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-(2 * t) * n) ≤
        (k.factorial : ℝ) / t ^ k * Real.exp t * (1 + t⁻¹) := by
  let C : ℝ := (k.factorial : ℝ) / t ^ k * Real.exp t
  have hC : 0 ≤ C := by positivity
  have h_term : ∀ n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-(2 * t) * n) ≤
      C * Real.exp (-t * n) := fun n ↦ by
    have hpow := Real.pow_div_factorial_le_exp (t * ((n : ℝ) + 1)) (by positivity) k
    have hpow2 : ((n : ℝ) + 1) ^ k ≤
        (k.factorial : ℝ) / t ^ k * Real.exp (t * ((n : ℝ) + 1)) := by
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hpow
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht k)]
      linarith
    have hexp : Real.exp (t * ((n : ℝ) + 1)) * Real.exp (-(2 * t) * n) =
        Real.exp t * Real.exp (-t * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ((n : ℝ) + 1) ^ k * Real.exp (-(2 * t) * n)
        ≤ ((k.factorial : ℝ) / t ^ k * Real.exp (t * ((n : ℝ) + 1))) *
            Real.exp (-(2 * t) * n) := mul_le_mul_of_nonneg_right hpow2 (Real.exp_pos _).le
      _ = (k.factorial : ℝ) / t ^ k *
            (Real.exp (t * ((n : ℝ) + 1)) * Real.exp (-(2 * t) * n)) := by ring
      _ = C * Real.exp (-t * n) := by rw [hexp]; dsimp only [C]; ring
  have h_geom_sum : Summable fun n : ℕ ↦ Real.exp (-t * n) := by
    have h1 : (fun n : ℕ ↦ Real.exp (-t * n)) = fun n : ℕ ↦ (Real.exp (-t)) ^ n :=
      funext fun n ↦ by rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [h1]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have h_geom_val : ∑' n : ℕ, Real.exp (-t * n) ≤ 1 + t⁻¹ := by
    have h1 : (fun n : ℕ ↦ Real.exp (-t * n)) = fun n : ℕ ↦ (Real.exp (-t)) ^ n :=
      funext fun n ↦ by rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [h1, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))]
    have h_add : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h_den : t / (1 + t) ≤ 1 - Real.exp (-t) := by
      rw [Real.exp_neg]
      have hinv : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ (by linarith) h_add
      have heq : t / (1 + t) = 1 - (1 + t)⁻¹ := by
        field_simp [show 1 + t ≠ 0 by linarith]; ring
      linarith
    have h_inv_le := inv_anti₀ (div_pos ht (by linarith)) h_den
    rw [inv_div] at h_inv_le
    calc (1 - Real.exp (-t))⁻¹ ≤ (1 + t) / t := h_inv_le
      _ = 1 + t⁻¹ := by field_simp [ht.ne']; ring
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * Real.exp (-(2 * t) * n) :=
    (h_geom_sum.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) h_term
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-(2 * t) * n)
      ≤ ∑' n : ℕ, C * Real.exp (-t * n) :=
        hsum.tsum_le_tsum h_term (h_geom_sum.mul_left C)
    _ = C * ∑' n : ℕ, Real.exp (-t * n) := tsum_mul_left
    _ ≤ C * (1 + t⁻¹) := mul_le_mul_of_nonneg_left h_geom_val hC

private lemma tendsto_pow_mul_exp_neg_sqrt (m : ℕ) {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ m * Real.exp (-a * Real.sqrt (ξ * N))) atTop (𝓝 0) := by
  have hx_lim : Tendsto (fun x : ℝ ↦ x ^ (2 * m) * Real.exp (-a * x)) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun x : ℝ ↦ ((2 * m).factorial : ℝ) / (a / 2) ^ (2 * m) *
        Real.exp (-(a / 2) * x)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(a / 2) < 0))
      simpa using h1.const_mul (((2 * m).factorial : ℝ) / (a / 2) ^ (2 * m))
    refine squeeze_zero_norm' ?_ h_exp
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow := Real.pow_div_factorial_le_exp ((a / 2) * x) (by positivity) (2 * m)
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (2 * m).factorial_pos)] at hpow
    have hpow2 : x ^ (2 * m) ≤ ((2 * m).factorial : ℝ) / (a / 2) ^ (2 * m) *
        Real.exp ((a / 2) * x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos ha) _)]; linarith
    calc x ^ (2 * m) * Real.exp (-a * x)
        ≤ ((2 * m).factorial : ℝ) / (a / 2) ^ (2 * m) * Real.exp ((a / 2) * x) *
            Real.exp (-a * x) := mul_le_mul_of_nonneg_right hpow2 (Real.exp_pos _).le
      _ = ((2 * m).factorial : ℝ) / (a / 2) ^ (2 * m) * Real.exp (-(a / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hS : Tendsto (fun N : ℕ ↦ Real.sqrt (ξ * N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.pos_mul_atTop hξ tendsto_natCast_atTop_atTop)
  have h_comp := (hx_lim.comp hS).const_mul (ξ⁻¹ ^ m)
  rw [mul_zero] at h_comp
  refine h_comp.congr' (eventually_ge_atTop 1 |>.mono fun N _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [pow_mul, Real.sq_sqrt (by positivity), mul_pow, ← mul_assoc (ξ⁻¹ ^ m),
    ← mul_assoc (ξ⁻¹ ^ m), ← mul_pow, inv_mul_cancel₀ hξ.ne', one_pow, one_mul]

private lemma ingham_lower_exp_tail_lim {ξ δ C_inv C_pow R_ub : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (hC_inv : 0 < C_inv) (hC_pow : 0 < C_pow) (hR_ub : 0 ≤ R_ub) (N_ub k q : ℕ) :
    Tendsto (fun N : ℕ ↦
      let y := Real.sqrt (ξ / N)
      let H := δ / y
      (C_inv / H) * (N : ℝ) ^ q *
        ((N_ub : ℝ) * R_ub * Real.exp (-Real.sqrt (ξ * N)) +
         N * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) +
         C_pow * ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) *
           (1 + (y / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))))
      atTop (𝓝 0) := by
  let A1 : ℝ := (N_ub : ℝ) * R_ub
  let A2 : ℝ := C_pow * (2 : ℝ) ^ k
  let A3 : ℝ := C_pow * (k.factorial : ℝ) * (64 / Real.sqrt ξ) ^ k *
    Real.exp (Real.sqrt ξ / 64) * (1 + 64 / Real.sqrt ξ)
  let C₀ : ℝ := (C_inv * Real.sqrt ξ / δ) * (A1 + A2 + A3) + 1
  have h_poly : ∀ N : ℕ, 1 ≤ N →
      (C_inv / (δ / Real.sqrt (ξ / N))) * (N : ℝ) ^ q *
        ((N_ub : ℝ) * R_ub * Real.exp (-Real.sqrt (ξ * N)) +
         N * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) +
         C_pow * ((k.factorial : ℝ) / (Real.sqrt (ξ / N) / 64) ^ k *
           Real.exp (Real.sqrt (ξ / N) / 64) * (1 + (Real.sqrt (ξ / N) / 64)⁻¹)) *
           Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) ≤
        C₀ * (N : ℝ) ^ (q + k + 2) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
    intro N hN
    let yN := Real.sqrt (ξ / N)
    let HN := δ / yN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hy_pos : 0 < yN := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
    have hy_le : yN ≤ Real.sqrt ξ := Real.sqrt_le_sqrt (div_le_self hξ.le hN_ge1)
    have hrt_le : Real.sqrt (N : ℝ) ≤ N := by nlinarith [Real.sq_sqrt hN_pos.le, hN_ge1]
    have hy_inv_le : yN⁻¹ ≤ (N : ℝ) / Real.sqrt ξ := by
      rw [show yN⁻¹ = Real.sqrt N / Real.sqrt ξ by
        dsimp only [yN]; rw [Real.sqrt_div hξ.le, inv_div]]
      exact div_le_div_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
    have h_H_inv : C_inv / HN ≤ (C_inv * Real.sqrt ξ / δ) * N := by
      dsimp only [HN]
      rw [div_div_eq_mul_div, div_le_iff₀ hδ]
      have hy_le' : yN ≤ Real.sqrt ξ * N :=
        hy_le.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hN_ge1)
      calc C_inv * yN ≤ C_inv * (Real.sqrt ξ * N) := mul_le_mul_of_nonneg_left hy_le' hC_inv.le
        _ = C_inv * Real.sqrt ξ / δ * N * δ := by field_simp [hδ.ne']
    have h_exp1 : Real.exp (-Real.sqrt (ξ * N)) ≤ Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) :=
      Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (ξ * N)])
    have h_N1_pow : ((N : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
    have h_y_term : (k.factorial : ℝ) / (yN / 64) ^ k * Real.exp (yN / 64) *
          (1 + (yN / 64)⁻¹) ≤
        (k.factorial : ℝ) * (64 / Real.sqrt ξ) ^ k * Real.exp (Real.sqrt ξ / 64) *
          (1 + 64 / Real.sqrt ξ) * (N : ℝ) ^ (k + 1) := by
      have h1 : (yN / 64)⁻¹ ≤ 64 / Real.sqrt ξ * N := by
        rw [inv_div, div_eq_mul_inv (64 : ℝ), mul_comm 64 yN⁻¹]
        calc yN⁻¹ * 64 ≤ (N : ℝ) / Real.sqrt ξ * 64 :=
              mul_le_mul_of_nonneg_right hy_inv_le (by norm_num)
          _ = 64 / Real.sqrt ξ * N := by ring
      have h2 : ((yN / 64) ^ k)⁻¹ ≤ (64 / Real.sqrt ξ) ^ k * (N : ℝ) ^ k := by
        rw [← inv_pow, ← mul_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) h1 k
      have h3 : 1 + (yN / 64)⁻¹ ≤ (1 + 64 / Real.sqrt ξ) * N := by
        linarith [h1, show (1 : ℝ) ≤ 1 * N by linarith]
      have h4 : Real.exp (yN / 64) ≤ Real.exp (Real.sqrt ξ / 64) :=
        Real.exp_le_exp.mpr (by linarith)
      calc (k.factorial : ℝ) / (yN / 64) ^ k * Real.exp (yN / 64) * (1 + (yN / 64)⁻¹)
          = (k.factorial : ℝ) * ((yN / 64) ^ k)⁻¹ * Real.exp (yN / 64) * (1 + (yN / 64)⁻¹) := by
            rw [div_eq_mul_inv]
        _ ≤ (k.factorial : ℝ) * ((64 / Real.sqrt ξ) ^ k * (N : ℝ) ^ k) *
              Real.exp (Real.sqrt ξ / 64) * ((1 + 64 / Real.sqrt ξ) * N) := by gcongr
        _ = (k.factorial : ℝ) * (64 / Real.sqrt ξ) ^ k * Real.exp (Real.sqrt ξ / 64) *
              (1 + 64 / Real.sqrt ξ) * (N : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have ht1 : (N_ub : ℝ) * R_ub * Real.exp (-Real.sqrt (ξ * N)) ≤
        A1 * (N : ℝ) ^ (k + 1) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
      have hle : (N_ub : ℝ) * R_ub ≤ A1 * (N : ℝ) ^ (k + 1) := by
        dsimp only [A1]
        exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hR_ub) (one_le_pow₀ hN_ge1)
      exact mul_le_mul hle h_exp1 (Real.exp_pos _).le (by positivity)
    have ht2 : (N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k *
          Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) ≤
        A2 * (N : ℝ) ^ (k + 1) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
      calc (N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))
          ≤ (N : ℝ) * C_pow * ((2 : ℝ) ^ k * (N : ℝ) ^ k) *
              Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by gcongr
        _ = A2 * (N : ℝ) ^ (k + 1) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
            dsimp only [A2]; rw [pow_succ]; ring
    have ht3 : C_pow * ((k.factorial : ℝ) / (yN / 64) ^ k * Real.exp (yN / 64) *
          (1 + (yN / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) ≤
        A3 * (N : ℝ) ^ (k + 1) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
      calc C_pow * ((k.factorial : ℝ) / (yN / 64) ^ k * Real.exp (yN / 64) *
            (1 + (yN / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))
          ≤ C_pow * ((k.factorial : ℝ) * (64 / Real.sqrt ξ) ^ k * Real.exp (Real.sqrt ξ / 64) *
              (1 + 64 / Real.sqrt ξ) * (N : ℝ) ^ (k + 1)) *
              Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by gcongr
        _ = A3 * (N : ℝ) ^ (k + 1) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
            dsimp only [A3]; ring
    have h_sum_le : (N_ub : ℝ) * R_ub * Real.exp (-Real.sqrt (ξ * N)) +
          N * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) +
          C_pow * ((k.factorial : ℝ) / (yN / 64) ^ k * Real.exp (yN / 64) *
            (1 + (yN / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) ≤
        (A1 + A2 + A3) * (N : ℝ) ^ (k + 1) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
      linarith
    calc (C_inv / HN) * (N : ℝ) ^ q * _
        ≤ ((C_inv * Real.sqrt ξ / δ) * N) * (N : ℝ) ^ q *
            ((A1 + A2 + A3) * (N : ℝ) ^ (k + 1) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) := by
          gcongr
      _ = (C_inv * Real.sqrt ξ / δ) * (A1 + A2 + A3) * (N : ℝ) ^ (q + k + 2) *
            Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
          rw [show q + k + 2 = 1 + q + (k + 1) by omega, pow_add, pow_add, pow_one]; ring
      _ ≤ C₀ * (N : ℝ) ^ (q + k + 2) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
          dsimp only [C₀]; gcongr; linarith
  have h_lim_m := (tendsto_pow_mul_exp_neg_sqrt (q + k + 2)
    (by norm_num : (0 : ℝ) < 1 / 16) hξ).const_mul C₀
  rw [mul_zero] at h_lim_m
  refine squeeze_zero' ?_ ?_ (h_lim_m.congr fun N ↦ (mul_assoc _ _ _).symm)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hH : 0 < δ / Real.sqrt (ξ / N) :=
      div_pos hδ (Real.sqrt_pos.mpr (div_pos hξ (Nat.cast_pos.mpr hN)))
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact h_poly N hN

private lemma ingham_lower_mid_term {R : ℕ → ℝ} {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hδ : 0 < δ) {N n : ℕ} (hN : 1 ≤ N) (hn1 : N / 2 ≤ n) (hn2 : n ≤ 2 * N)
    (hN2 : 2 ≤ N) (hRn : R n ≤ 2 * inghamModel ρ τ ξ n) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    (Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)) * (R n * Real.exp (-(n : ℝ) * y)) ≤
      (2 * (3 : ℝ) ^ (|2 * τ + 3| / 4)) * H⁻¹ := by
  intro y H
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hM_pos : 0 < inghamModel ρ τ ξ N := inghamModel_pos hρ hξ hN
  have h_ratio_pow : (N : ℝ) ^ ((2 * τ + 3) / 4) / (n : ℝ) ^ ((2 * τ + 3) / 4) ≤
      (3 : ℝ) ^ (|2 * τ + 3| / 4) := by
    rw [← Real.div_rpow hN_pos.le hn_pos.le]
    have h_le3 : (N : ℝ) / n ≤ 3 := by
      rw [div_le_iff₀ hn_pos]; exact_mod_cast (by omega : N ≤ 3 * n)
    by_cases hexp : 0 ≤ (2 * τ + 3) / 4
    · calc ((N : ℝ) / n) ^ ((2 * τ + 3) / 4)
          ≤ (3 : ℝ) ^ ((2 * τ + 3) / 4) := Real.rpow_le_rpow (by positivity) h_le3 hexp
        _ ≤ (3 : ℝ) ^ (|2 * τ + 3| / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))
    · push Not at hexp
      have hpos_exp : 0 ≤ -((2 * τ + 3) / 4) := by linarith
      calc ((N : ℝ) / n) ^ ((2 * τ + 3) / 4)
          = (n / (N : ℝ)) ^ (-((2 * τ + 3) / 4)) := by
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        _ ≤ (3 : ℝ) ^ (-((2 * τ + 3) / 4)) :=
            Real.rpow_le_rpow (by positivity)
              (by rw [div_le_iff₀ hN_pos]; exact_mod_cast (by omega : n ≤ 3 * N)) hpos_exp
        _ ≤ (3 : ℝ) ^ (|2 * τ + 3| / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) (by norm_num))
  have hS_eq : (Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)) *
        (2 * inghamModel ρ τ ξ n * Real.exp (-(n : ℝ) * y)) =
      H⁻¹ * (2 * ((N : ℝ) ^ ((2 * τ + 3) / 4) / (n : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp ((2 * Real.sqrt (ξ * n) - (n : ℝ) * y) -
          (2 * Real.sqrt (ξ * N) - (N : ℝ) * y))) := by
    rw [inghamModel_eq, inghamModel_eq, Real.exp_sub, Real.exp_sub, Real.exp_sub,
      show -(n : ℝ) * y = -(y * (n : ℝ)) by ring, Real.exp_neg]
    field_simp [hH_pos.ne', hρ.ne', (Real.rpow_pos_of_pos hξ _).ne',
      (Real.rpow_pos_of_pos hN_pos _).ne', (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.pi_pos.ne', (Real.exp_pos _).ne']
  calc (Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)) * (R n * Real.exp (-(n : ℝ) * y))
      ≤ (Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)) *
          (2 * inghamModel ρ τ ξ n * Real.exp (-(n : ℝ) * y)) := by gcongr
    _ = H⁻¹ * (2 * ((N : ℝ) ^ ((2 * τ + 3) / 4) / (n : ℝ) ^ ((2 * τ + 3) / 4)) *
          Real.exp ((2 * Real.sqrt (ξ * n) - (n : ℝ) * y) -
            (2 * Real.sqrt (ξ * N) - (N : ℝ) * y))) := hS_eq
    _ ≤ H⁻¹ * (2 * (3 : ℝ) ^ (|2 * τ + 3| / 4) * 1) := by
        gcongr
        exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (by
          rw [show y = Real.sqrt (ξ / N) from rfl, sqrt_mul_identity hξ.le hN]
          linarith [mul_nonneg hy_pos.le (sq_nonneg (Real.sqrt n - Real.sqrt N))]))
    _ = (2 * (3 : ℝ) ^ (|2 * τ + 3| / 4)) * H⁻¹ := by ring

private lemma ingham_lower_B1_sum {H a c : ℝ} (hH_pos : 0 < H) (hc_pos : 0 < c)
    {N M_N : ℕ} (ha : a = (N : ℝ) - c * H) (hM_gt : 2 * c * H < (M_N : ℝ) + 1) :
    H⁻¹ * ∑ n ∈ Finset.Ico (N / 2) (N - M_N), fejerKernel (((n : ℝ) - a) / H) ≤
      4 / (c ^ 2 * H) + 4 / c := by
  let g : ℕ → ℝ := fun j ↦ if j = 0 then 4 / c ^ 2 else 4 / (c + (j : ℝ) / H) ^ 2
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ by dsimp only [g]; split_ifs <;> positivity
  have h_map : ∀ n ∈ Finset.Ico (N / 2) (N - M_N),
      (N - M_N - 1) - n ∈ Finset.range (N + 1) ∧
        fejerKernel (((n : ℝ) - a) / H) ≤ g ((N - M_N - 1) - n) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    set j := (N - M_N - 1) - n
    have hj_eq : (n : ℝ) = (N : ℝ) - (M_N : ℝ) - 1 - (j : ℝ) := by
      have : n + j + M_N + 1 = N := by omega
      have hcast : (n : ℝ) + (j : ℝ) + (M_N : ℝ) + 1 = N := by exact_mod_cast this
      linarith
    have hu_gt : c + (j : ℝ) / H < (a - (n : ℝ)) / H := by
      rw [lt_div_iff₀ hH_pos, ha, hj_eq]
      have : (c + (j : ℝ) / H) * H = c * H + j := by field_simp [hH_pos.ne']
      linarith
    have hcj_pos : 0 < c + (j : ℝ) / H := by positivity
    have hu_neg : (((n : ℝ) - a) / H) < -(c + (j : ℝ) / H) := by
      rw [show ((n : ℝ) - a) / H = -((a - (n : ℝ)) / H) by ring]; linarith
    have hu_ne : (((n : ℝ) - a) / H) ≠ 0 := ne_of_lt (lt_trans hu_neg (neg_lt_zero.mpr hcj_pos))
    have hsq : (c + (j : ℝ) / H) ^ 2 ≤ (((n : ℝ) - a) / H) ^ 2 := by
      have h_nonneg : -(abs (((n : ℝ) - a) / H)) ≤ c + (j : ℝ) / H := by
        linarith [abs_nonneg (c + (j : ℝ) / H), abs_nonneg (((n : ℝ) - a) / H)]
      rw [← sq_abs (c + (j : ℝ) / H), ← sq_abs (((n : ℝ) - a) / H)]
      refine sq_le_sq' ?_ ?_
      · linarith [abs_nonneg (c + (j : ℝ) / H), abs_nonneg (((n : ℝ) - a) / H)]
      · rw [abs_of_pos hcj_pos, abs_of_neg (lt_trans hu_neg (neg_lt_zero.mpr hcj_pos))]
        linarith
    have hfk := (fejerKernel_le_four_div_sq hu_ne).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hcj_pos) hsq)
    simp only [g]
    split_ifs with hj0
    · rw [hj0] at hfk; simpa using hfk
    · exact hfk
  have h_k : ∑ n ∈ Finset.Ico (N / 2) (N - M_N), fejerKernel (((n : ℝ) - a) / H) ≤
      ∑ j ∈ Finset.range (N + 1), g j := by
    calc ∑ n ∈ Finset.Ico (N / 2) (N - M_N), fejerKernel (((n : ℝ) - a) / H)
        ≤ ∑ n ∈ Finset.Ico (N / 2) (N - M_N), g ((N - M_N - 1) - n) :=
          Finset.sum_le_sum fun n hn ↦ (h_map n hn).2
      _ = ∑ j ∈ (Finset.Ico (N / 2) (N - M_N)).image (fun n ↦ (N - M_N - 1) - n), g j := by
          refine (Finset.sum_image fun n₁ hn₁ n₂ hn₂ heq ↦ ?_).symm
          rw [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
          omega
      _ ≤ ∑ j ∈ Finset.range (N + 1), g j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hg_nonneg j
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
          exact (h_map n hn).1
  rw [Finset.sum_range_succ'] at h_k
  have hg0 : g 0 = 4 / c ^ 2 := by simp [g]
  have h_tail_eq : ∑ j ∈ Finset.range N, g (j + 1) =
      4 * ∑ k ∈ Finset.Icc 1 N, 1 / (c + (k : ℝ) / H) ^ 2 := by
    have h_bij : ∑ k ∈ Finset.Icc 1 N, 1 / (c + (k : ℝ) / H) ^ 2 =
        ∑ j ∈ Finset.range N, 1 / (c + ((j + 1 : ℕ) : ℝ) / H) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have hk_eq : k = k - 1 + 1 := by omega
        rw [← hk_eq]
    rw [h_bij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, Nat.succ_ne_zero, ↓reduceIte]
    ring
  rw [hg0, h_tail_eq] at h_k
  calc H⁻¹ * ∑ n ∈ Finset.Ico (N / 2) (N - M_N), fejerKernel (((n : ℝ) - a) / H)
      ≤ H⁻¹ * (4 * ∑ k ∈ Finset.Icc 1 N, 1 / (c + (k : ℝ) / H) ^ 2 + 4 / c ^ 2) :=
        mul_le_mul_of_nonneg_left h_k (inv_nonneg.mpr hH_pos.le)
    _ = 4 * (H⁻¹ * ∑ k ∈ Finset.Icc 1 N, 1 / (c + (k : ℝ) / H) ^ 2) + 4 / (c ^ 2 * H) := by ring
    _ ≤ 4 * (1 / c) + 4 / (c ^ 2 * H) := by gcongr; exact sum_inv_sq_tail_le hH_pos hc_pos N
    _ = 4 / (c ^ 2 * H) + 4 / c := by ring

private lemma ingham_lower_B2_sum {H a c : ℝ} (hH_pos : 0 < H) (hc_pos : 0 < c)
    {N : ℕ} (ha : a = (N : ℝ) - c * H) :
    H⁻¹ * ∑ n ∈ Finset.Ioc N (2 * N), fejerKernel (((n : ℝ) - a) / H) ≤ 4 / c := by
  have h_bij : ∑ n ∈ Finset.Ioc N (2 * N), fejerKernel (((n : ℝ) - a) / H) =
      ∑ k ∈ Finset.Icc 1 N, fejerKernel (c + (k : ℝ) / H) := by
    refine Finset.sum_bij (fun n _ ↦ n - N) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_Icc]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      refine ⟨N + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; simp only [Finset.mem_Ioc] at hn
      congr 1; rw [Nat.cast_sub hn.1.le, ha]; field_simp [hH_pos.ne']; ring
  have h_k : ∑ n ∈ Finset.Ioc N (2 * N), fejerKernel (((n : ℝ) - a) / H) ≤
      4 * ∑ k ∈ Finset.Icc 1 N, 1 / (c + (k : ℝ) / H) ^ 2 := by
    rw [h_bij, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact (fejerKernel_le_four_div_sq (by positivity)).trans_eq (by ring)
  calc H⁻¹ * ∑ n ∈ Finset.Ioc N (2 * N), fejerKernel (((n : ℝ) - a) / H)
      ≤ H⁻¹ * (4 * ∑ k ∈ Finset.Icc 1 N, 1 / (c + (k : ℝ) / H) ^ 2) :=
        mul_le_mul_of_nonneg_left h_k (inv_nonneg.mpr hH_pos.le)
    _ = 4 * (H⁻¹ * ∑ k ∈ Finset.Icc 1 N, 1 / (c + (k : ℝ) / H) ^ 2) := by ring
    _ ≤ 4 * (1 / c) := by gcongr; exact sum_inv_sq_tail_le hH_pos hc_pos N
    _ = 4 / c := by ring

private lemma nat_mul_sqrt_div_eq {ξ : ℝ} (hξ : 0 ≤ ξ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.sqrt (ξ / N) = Real.sqrt (ξ * N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_div hξ, mul_div_assoc', Real.sqrt_mul hξ]
  field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
  rw [Real.sq_sqrt hN_pos.le]; ring

private lemma ingham_lower_L2_sum {R : ℕ → ℝ} {ξ C_pow : ℝ} (δ : ℝ)
    (hξ : 0 < ξ) (hC_pow : 0 < C_pow) {N N_ub k : ℕ} (hN1 : 1 ≤ N)
    (h_R_pow : ∀ {n : ℕ}, N_ub ≤ n → R n ≤ C_pow * ((n : ℝ) + 1) ^ k *
      Real.exp (2 * Real.sqrt (ξ * n))) (a : ℝ) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    ∑ n ∈ Finset.Ico N_ub (N / 2),
        R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) ≤
      (N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k *
        Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) := by
  intro y H
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have h_Ny_eq : (N : ℝ) * y = Real.sqrt (ξ * N) := nat_mul_sqrt_div_eq hξ.le hN1
  have h_sqrt2_lt : 1 / Real.sqrt 2 < 3 / 4 := by
    have h4 : (4 : ℝ) < 3 * Real.sqrt 2 := by
      have : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr two_pos) (by norm_num)]
    linarith
  have h_term : ∀ n ∈ Finset.Ico N_ub (N / 2),
      R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) ≤
        C_pow * ((N : ℝ) + 1) ^ k *
          Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn_lt_half : (n : ℝ) < (N : ℝ) / 2 := by
      have : 2 * n < N := by omega
      exact_mod_cast (by linarith [show (2 : ℝ) * n < N by exact_mod_cast this] : (n : ℝ) < N / 2)
    have hsq_diff : (1 / 16 : ℝ) * N ≤ (Real.sqrt n - Real.sqrt N) ^ 2 := by
      have h_n_rt : Real.sqrt n ≤ Real.sqrt N / Real.sqrt 2 := by
        rw [← Real.sqrt_div hN_pos.le]; exact Real.sqrt_le_sqrt hn_lt_half.le
      have h_diff : (1 / 4 : ℝ) * Real.sqrt N ≤ Real.sqrt N - Real.sqrt n := by
        have : Real.sqrt N / Real.sqrt 2 = (1 / Real.sqrt 2) * Real.sqrt N := by ring
        nlinarith [Real.sqrt_nonneg N]
      calc (1 / 16 : ℝ) * N = ((1 / 4 : ℝ) * Real.sqrt N) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hN_pos.le]; ring
        _ ≤ (Real.sqrt N - Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by positivity) h_diff 2
        _ = (Real.sqrt n - Real.sqrt N) ^ 2 := by ring
    have hexp : 2 * Real.sqrt (ξ * n) - (n : ℝ) * y ≤
        2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N) := by
      rw [show y = Real.sqrt (ξ / N) from rfl, sqrt_mul_identity hξ.le hN1]
      have hmul : (1 / 16 : ℝ) * Real.sqrt (ξ * N) ≤
          Real.sqrt (ξ / N) * (Real.sqrt n - Real.sqrt N) ^ 2 := by
        calc (1 / 16 : ℝ) * Real.sqrt (ξ * N) = (1 / 16 : ℝ) * ((N : ℝ) * Real.sqrt (ξ / N)) := by
              rw [show Real.sqrt (ξ / N) = y from rfl, h_Ny_eq]
          _ = Real.sqrt (ξ / N) * ((1 / 16 : ℝ) * N) := by ring
          _ ≤ Real.sqrt (ξ / N) * (Real.sqrt n - Real.sqrt N) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_diff (Real.sqrt_nonneg _)
      linarith
    have hpow : ((n : ℝ) + 1) ^ k ≤ ((N : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (by positivity)
        (by gcongr; exact (hn.2.trans_le (Nat.div_le_self N 2)).le) k
    calc R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)
        ≤ (C_pow * ((n : ℝ) + 1) ^ k * Real.exp (2 * Real.sqrt (ξ * n))) *
            Real.exp (-(n : ℝ) * y) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (h_R_pow hn.1) (Real.exp_pos _).le)
            (fejerKernel_le_one _) (fejerKernel_nonneg _) (by positivity)
      _ = C_pow * ((n : ℝ) + 1) ^ k * Real.exp (2 * Real.sqrt (ξ * n) - (n : ℝ) * y) := by
          rw [mul_one, mul_assoc, ← Real.exp_add, sub_eq_add_neg]; ring_nf
      _ ≤ C_pow * ((N : ℝ) + 1) ^ k *
            Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) := by
          gcongr
  have h_card : ((Finset.Ico N_ub (N / 2)).card : ℝ) ≤ N := by
    have : (Finset.Ico N_ub (N / 2)).card ≤ N := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  calc ∑ n ∈ Finset.Ico N_ub (N / 2),
        R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)
      ≤ ∑ _ ∈ Finset.Ico N_ub (N / 2), C_pow * ((N : ℝ) + 1) ^ k *
          Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) :=
        Finset.sum_le_sum h_term
    _ = ((Finset.Ico N_ub (N / 2)).card : ℝ) * (C_pow * ((N : ℝ) + 1) ^ k *
          Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k *
          Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) := by
        rw [mul_assoc (N : ℝ), mul_assoc (N : ℝ)]; gcongr

private lemma ingham_lower_R_tail_sum {R : ℕ → ℝ} {ξ δ C_pow : ℝ}
    (hξ : 0 < ξ) (hC_pow : 0 < C_pow)
    {N N_ub k : ℕ} (hN1 : 1 ≤ N) (hN_ub : N_ub ≤ N)
    (h_R_pow : ∀ {n : ℕ}, N_ub ≤ n → R n ≤ C_pow * ((n : ℝ) + 1) ^ k *
      Real.exp (2 * Real.sqrt (ξ * n))) (a : ℝ)
    (hsum_full : Summable fun n : ℕ ↦
      R n * Real.exp (-(n : ℝ) * Real.sqrt (ξ / N)) *
        fejerKernel (((n : ℝ) - a) / (δ / Real.sqrt (ξ / N)))) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    ∑' m : ℕ, R (m + (2 * N + 1)) * Real.exp (-((m + (2 * N + 1) : ℕ) : ℝ) * y) *
        fejerKernel ((((m + (2 * N + 1) : ℕ) : ℝ) - a) / H) ≤
      C_pow * Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) *
        ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) * (1 + (y / 64)⁻¹)) := by
  intro y H
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have h_Ny_eq : (N : ℝ) * y = Real.sqrt (ξ * N) := nat_mul_sqrt_div_eq hξ.le hN1
  have h_sqrt2_lt : 1 / Real.sqrt 2 < 3 / 4 := by
    have h4 : (4 : ℝ) < 3 * Real.sqrt 2 := by
      have : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr two_pos) (by norm_num)]
    linarith
  let E_N : ℝ := C_pow * Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y -
    (1 / 16) * Real.sqrt (ξ * N))
  have hE_N : 0 ≤ E_N := by positivity
  have h_tsum_bd := tsum_pow_succ_mul_exp_neg_le k (show 0 < y / 64 by positivity)
  have h_term : ∀ m : ℕ,
      R (m + (2 * N + 1)) * Real.exp (-((m + (2 * N + 1) : ℕ) : ℝ) * y) *
          fejerKernel ((((m + (2 * N + 1) : ℕ) : ℝ) - a) / H) ≤
        E_N * (((m + (2 * N + 1) : ℕ) : ℝ) + 1) ^ k *
          Real.exp (-(2 * (y / 64)) * ((m + (2 * N + 1) : ℕ) : ℝ)) := fun m ↦ by
    set n : ℕ := m + (2 * N + 1)
    have hn_gt : 2 * N < n := by omega
    have hn_ub : N_ub ≤ n := hN_ub.trans (by omega)
    have hn_ge2N : (2 * N : ℝ) ≤ n := by exact_mod_cast hn_gt.le
    have hsq_diff : (1 / 16 : ℝ) * n ≤ (Real.sqrt n - Real.sqrt N) ^ 2 := by
      have h_N_rt : Real.sqrt N ≤ Real.sqrt n / Real.sqrt 2 := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h_diff : (1 / 4 : ℝ) * Real.sqrt n ≤ Real.sqrt n - Real.sqrt N := by
        have : Real.sqrt n / Real.sqrt 2 = (1 / Real.sqrt 2) * Real.sqrt n := by ring
        nlinarith [Real.sqrt_nonneg n]
      calc (1 / 16 : ℝ) * n = ((1 / 4 : ℝ) * Real.sqrt n) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
        _ ≤ (Real.sqrt n - Real.sqrt N) ^ 2 := pow_le_pow_left₀ (by positivity) h_diff 2
    have hexp : 2 * Real.sqrt (ξ * n) - (n : ℝ) * y ≤
        2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N) -
          (2 * (y / 64)) * n := by
      rw [show y = Real.sqrt (ξ / N) from rfl, sqrt_mul_identity hξ.le hN1]
      have h_part1 : (1 / 16 : ℝ) * Real.sqrt (ξ * N) + (2 * (y / 64)) * n ≤
          y * ((1 / 16 : ℝ) * n) := by
        rw [← h_Ny_eq]; nlinarith [hy_pos]
      have h_part2 : y * ((1 / 16 : ℝ) * n) ≤ y * (Real.sqrt n - Real.sqrt N) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_diff hy_pos.le
      linarith
    calc R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)
        ≤ (C_pow * ((n : ℝ) + 1) ^ k * Real.exp (2 * Real.sqrt (ξ * n))) *
            Real.exp (-(n : ℝ) * y) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (h_R_pow hn_ub) (Real.exp_pos _).le)
            (fejerKernel_le_one _) (fejerKernel_nonneg _) (by positivity)
      _ = C_pow * ((n : ℝ) + 1) ^ k * Real.exp (2 * Real.sqrt (ξ * n) - (n : ℝ) * y) := by
          rw [mul_one, mul_assoc, ← Real.exp_add, sub_eq_add_neg]; ring_nf
      _ ≤ C_pow * ((n : ℝ) + 1) ^ k *
            Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N) -
              (2 * (y / 64)) * n) := by gcongr
      _ = E_N * ((n : ℝ) + 1) ^ k * Real.exp (-(2 * (y / 64)) * n) := by
          dsimp only [E_N]
          have hexp_split : Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y -
                (1 / 16) * Real.sqrt (ξ * N) - 2 * (y / 64) * n) =
              Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) *
                Real.exp (-(2 * (y / 64)) * n) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]; ring
  have h_tsum_sub : ∑' m : ℕ, R (m + (2 * N + 1)) * Real.exp (-((m + (2 * N + 1) : ℕ) : ℝ) * y) *
        fejerKernel ((((m + (2 * N + 1) : ℕ) : ℝ) - a) / H) ≤
      E_N * ∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-(2 * (y / 64)) * n) := by
    rw [← tsum_mul_left]
    have h_inj : Function.Injective (fun m : ℕ ↦ m + (2 * N + 1)) :=
      fun _ _ h ↦ Nat.add_right_cancel h
    have h_sum_shift := hsum_full.comp_injective h_inj
    have h_sum_E : Summable fun n : ℕ ↦
        E_N * (((n : ℝ) + 1) ^ k * Real.exp (-(2 * (y / 64)) * n)) :=
      h_tsum_bd.1.mul_left E_N
    have h_sum_E2 : Summable fun m : ℕ ↦
        E_N * (((m + (2 * N + 1) : ℕ) : ℝ) + 1) ^ k *
          Real.exp (-(2 * (y / 64)) * ((m + (2 * N + 1) : ℕ) : ℝ)) :=
      (h_sum_E.comp_injective h_inj).congr fun m ↦ by dsimp only [Function.comp_apply]; ring
    have h_ts1 : ∑' m : ℕ, R (m + (2 * N + 1)) * Real.exp (-((m + (2 * N + 1) : ℕ) : ℝ) * y) *
          fejerKernel ((((m + (2 * N + 1) : ℕ) : ℝ) - a) / H) ≤
        ∑' m : ℕ, E_N * (((m + (2 * N + 1) : ℕ) : ℝ) + 1) ^ k *
          Real.exp (-(2 * (y / 64)) * ((m + (2 * N + 1) : ℕ) : ℝ)) :=
      h_sum_shift.tsum_le_tsum h_term h_sum_E2
    have h_ts2 : ∑' m : ℕ, E_N * (((m + (2 * N + 1) : ℕ) : ℝ) + 1) ^ k *
          Real.exp (-(2 * (y / 64)) * ((m + (2 * N + 1) : ℕ) : ℝ)) ≤
        ∑' n : ℕ, E_N * (((n : ℝ) + 1) ^ k * Real.exp (-(2 * (y / 64)) * n)) :=
      h_sum_E2.tsum_le_tsum_of_inj (fun m ↦ m + (2 * N + 1)) h_inj
        (fun _ _ ↦ by positivity)
        (fun m ↦ le_of_eq (by ring)) h_sum_E
    exact h_ts1.trans h_ts2
  exact h_tsum_sub.trans (mul_le_mul_of_nonneg_left h_tsum_bd.2 hE_N)

private lemma ingham_lower_finish {r A B e1 e2 ε η R M : ℝ} (hM_pos : 0 < M)
    (hr_nonneg : 0 ≤ r) (hr_eq : r = R / M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) (hε_bd : 1 - η ≤ (1 - 2 * ε) / (1 + ε) ^ 2)
    (hA_pos : 0 < A) (hA_bd : A < 1 + ε) (hB_bd : B < 2 * Real.pi * (1 + ε))
    (he1 : e1 ≤ Real.pi * ε / 2) (he2 : e2 < Real.pi * ε / 2)
    (htot : 2 * Real.pi * (1 - ε) < r * A * B + (e1 + e2)) :
    (1 - η) * M ≤ R := by
  have hpi_eps : 0 < Real.pi * ε := mul_pos Real.pi_pos hε0
  have h_main : 2 * Real.pi * (1 - 2 * ε) ≤ r * (A * B) := by linarith
  have h_pos_lhs : 0 < 2 * Real.pi * (1 - 2 * ε) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (by linarith)
  have hB_pos : 0 < B := by
    by_contra hle
    push Not at hle
    have hprod_le : r * (A * B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr_nonneg (mul_nonpos_of_nonneg_of_nonpos hA_pos.le hle)
    linarith
  have hAB_lt : A * B < 2 * Real.pi * (1 + ε) ^ 2 := by
    calc A * B < (1 + ε) * (2 * Real.pi * (1 + ε)) :=
          mul_lt_mul hA_bd hB_bd.le hB_pos (by linarith)
      _ = 2 * Real.pi * (1 + ε) ^ 2 := by ring
  have hden_pos : 0 < 2 * Real.pi * (1 + ε) ^ 2 :=
    mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos (by linarith))
  have h1 : (2 * Real.pi * (1 - 2 * ε)) / (2 * Real.pi * (1 + ε) ^ 2) ≤ r := by
    rw [div_le_iff₀ hden_pos]
    exact h_main.trans (mul_le_mul_of_nonneg_left hAB_lt.le hr_nonneg)
  have h2 : (2 * Real.pi * (1 - 2 * ε)) / (2 * Real.pi * (1 + ε) ^ 2) =
      (1 - 2 * ε) / (1 + ε) ^ 2 := by
    field_simp [Real.pi_pos.ne']
  have h_ratio_ge : 1 - η ≤ R / M := hr_eq ▸ hε_bd.trans (h2 ▸ h1)
  exact (le_div_iff₀ hM_pos).mp h_ratio_ge

/-! ### 3. Lower Bound -/

private lemma tendsto_H_div_nat {ξ δ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun N : ℕ ↦ (δ / Real.sqrt (ξ / N)) / N) atTop (𝓝 0) := by
  have h_eq : ∀ᶠ N : ℕ in atTop, (δ / Real.sqrt (ξ / N)) / N = δ / Real.sqrt (ξ * N) :=
    eventually_ge_atTop (1 : ℕ) |>.mono fun N hN ↦ by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [Real.sqrt_div hξ.le, Real.sqrt_mul hξ.le]
      field_simp [(Real.sqrt_pos.mpr hξ).ne', (Real.sqrt_pos.mpr hN_pos).ne']
      rw [Real.sq_sqrt hN_pos.le]
  refine (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_const_nhds.pos_mul_atTop hξ tendsto_natCast_atTop_atTop))).congr'
    (h_eq.mono fun _ h ↦ h.symm)

private lemma ingham_lower_err_lim {ξ δ C_inv C_pow R_ub : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (hC_inv : 0 < C_inv) (hC_pow : 0 < C_pow) (hR_ub : 0 ≤ R_ub) (C_mid c : ℝ)
    (N_ub k q : ℕ) :
    Tendsto (fun N : ℕ ↦
      let y := Real.sqrt (ξ / N)
      let H := δ / y
      C_mid * (4 / (c ^ 2 * H)) +
        (C_inv / H) * (N : ℝ) ^ q *
          ((N_ub : ℝ) * R_ub * Real.exp (-Real.sqrt (ξ * N)) +
           N * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) +
           C_pow * ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) *
             (1 + (y / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ C_mid * (4 / (c ^ 2 * (δ / Real.sqrt (ξ / N)))))
      atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_delta_div_sqrt_div hξ hδ)
    have h_eq : Tendsto (fun N : ℕ ↦ (C_mid * 4 / c ^ 2) * (δ / Real.sqrt (ξ / N))⁻¹)
        atTop (𝓝 0) := by
      simpa using hinv.const_mul (C_mid * 4 / c ^ 2)
    exact h_eq.congr fun N ↦ by ring
  simpa only [add_zero] using
    h1.add (ingham_lower_exp_tail_lim hξ hδ hC_inv hC_pow hR_ub N_ub k q)

private lemma ingham_lower_M_N_le {c H : ℝ} {N : ℕ} (hc_pos : 0 < c) (hN_pos : (0 : ℝ) < N)
    (hH_pos : 0 < H) (hHN_div : H / N < 1 / (4 * c)) :
    ⌊2 * c * H⌋₊ ≤ N - N / 2 := by
  have h1 : (⌊2 * c * H⌋₊ : ℝ) ≤ 2 * c * H := Nat.floor_le (by positivity)
  have h2 : H < 1 / (4 * c) * N := (div_lt_iff₀ hN_pos).mp hHN_div
  have h3 : 2 * c * H < (N : ℝ) / 2 := by
    calc 2 * c * H < 2 * c * (1 / (4 * c) * N) := by gcongr
      _ = (N : ℝ) / 2 := by field_simp [hc_pos.ne']; ring
  have : (⌊2 * c * H⌋₊ : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self N 2)]
    linarith [Nat.cast_div_le (m := N) (n := 2) (α := ℝ)]
  exact Nat.cast_le.mp this

private lemma ingham_lower_fin_split (f : ℕ → ℝ) {N N_ub M_N : ℕ}
    (h12 : N_ub ≤ N / 2) (h23 : N / 2 ≤ N - M_N) :
    ∑ n ∈ Finset.range (2 * N + 1), f n =
      (∑ n ∈ Finset.range N_ub, f n) + (∑ n ∈ Finset.Ico N_ub (N / 2), f n) +
      (∑ n ∈ Finset.Ico (N / 2) (N - M_N), f n) + (∑ n ∈ Finset.Icc (N - M_N) N, f n) +
      (∑ n ∈ Finset.Ioc N (2 * N), f n) := by
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  have h34 : N - M_N ≤ N + 1 := by omega
  have h45 : N + 1 ≤ 2 * N + 1 := by omega
  rw [show Finset.Icc (N - M_N) N = Finset.Ico (N - M_N) (N + 1) from
      by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    show Finset.Ioc N (2 * N) = Finset.Ico (N + 1) (2 * N + 1) from
      by ext; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega]
  rw [Finset.sum_Ico_consecutive f (Nat.zero_le N_ub) h12,
    Finset.sum_Ico_consecutive f (Nat.zero_le (N / 2)) h23,
    Finset.sum_Ico_consecutive f (Nat.zero_le (N - M_N)) h34,
    Finset.sum_Ico_consecutive f (Nat.zero_le (N + 1)) h45]

private lemma ingham_lower_S_inv {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N) (q : ℕ) (hq : (2 * τ + 3) / 4 ≤ q) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    let C_inv := 2 * Real.sqrt Real.pi / (ρ * ξ ^ ((2 * τ + 1) / 4))
    Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) ≤
      (C_inv / H) * (N : ℝ) ^ q * Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N)) := by
  intro y H C_inv
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hpow : (N : ℝ) ^ ((2 * τ + 3) / 4) ≤ (N : ℝ) ^ q := by
    have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
    calc (N : ℝ) ^ ((2 * τ + 3) / 4)
        ≤ (N : ℝ) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1_real hq
      _ = (N : ℝ) ^ q := Real.rpow_natCast _ q
  have heq : Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N) =
      (C_inv / H) * (N : ℝ) ^ ((2 * τ + 3) / 4) *
        Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N)) := by
    dsimp only [C_inv]
    rw [inghamModel_eq, Real.exp_sub]
    field_simp [hH_pos.ne', hρ.ne', (Real.rpow_pos_of_pos hξ _).ne',
      (Real.rpow_pos_of_pos hN_pos _).ne', Real.pi_pos.ne', (Real.exp_pos _).ne']
  rw [heq]
  have hC_inv : 0 < C_inv := by positivity
  gcongr

private lemma ingham_lower_R_pow {R : ℕ → ℝ} {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    {N₁ N_ub k : ℕ} (hN_ub_ge1 : 1 ≤ N_ub) (hN₁_le : N₁ ≤ N_ub)
    (hN₁ : ∀ n, N₁ ≤ n → R n ≤ 2 * inghamModel ρ τ ξ n)
    (hk : -((2 * τ + 3) / 4) ≤ k) {n : ℕ} (hn : N_ub ≤ n) :
    let C_pow := 2 * ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi)
    R n ≤ C_pow * ((n : ℝ) + 1) ^ k * Real.exp (2 * Real.sqrt (ξ * n)) := by
  intro C_pow
  have hn1 : 1 ≤ n := le_trans hN_ub_ge1 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hpow : (n : ℝ) ^ (-((2 * τ + 3) / 4)) ≤ ((n : ℝ) + 1) ^ k := by
    calc (n : ℝ) ^ (-((2 * τ + 3) / 4))
        ≤ (n : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1_real hk
      _ = (n : ℝ) ^ k := Real.rpow_natCast _ k
      _ ≤ ((n : ℝ) + 1) ^ k := pow_le_pow_left₀ hn_pos.le (by linarith) k
  have hC_pow : 0 < C_pow := by positivity
  calc R n ≤ 2 * inghamModel ρ τ ξ n := hN₁ n (le_trans hN₁_le hn)
    _ = C_pow * (n : ℝ) ^ (-((2 * τ + 3) / 4)) * Real.exp (2 * Real.sqrt (ξ * n)) := by
        dsimp only [C_pow]
        rw [inghamModel_eq, Real.rpow_neg hn_pos.le]; ring
    _ ≤ C_pow * ((n : ℝ) + 1) ^ k * Real.exp (2 * Real.sqrt (ξ * n)) := by gcongr

private lemma ingham_lower_main_win {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hδ : 0 < δ) (c : ℝ)
    {N M_N : ℕ} (hN1 : 1 ≤ N) (hM_le_N : M_N ≤ N) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    let a := (N : ℝ) - c * H
    let S_N := Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)
    (M_N : ℝ) ≤ 2 * c * H →
    S_N * ∑ n ∈ Finset.Icc (N - M_N) N,
        (R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)) ≤
      (R N / inghamModel ρ τ ξ N) * Real.exp (2 * c * δ) *
        (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) := by
  intro y H a S_N hM_real
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hM_pos : 0 < inghamModel ρ τ ξ N := inghamModel_pos hρ hξ hN1
  have hS_N_pos : 0 < S_N := by positivity
  have h_bij : ∑ n ∈ Finset.Icc (N - M_N) N,
        R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) =
      ∑ m ∈ Finset.range (M_N + 1), R (N - m) * Real.exp (-((N - m : ℕ) : ℝ) * y) *
        fejerKernel ((((N - m : ℕ) : ℝ) - a) / H) := by
    refine Finset.sum_bij (fun n _ ↦ N - n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      refine ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; simp only [Finset.mem_Icc] at hn; rw [show N - (N - n) = n by omega]
  have h_term : ∀ m ∈ Finset.range (M_N + 1),
      R (N - m) * Real.exp (-((N - m : ℕ) : ℝ) * y) *
          fejerKernel ((((N - m : ℕ) : ℝ) - a) / H) ≤
        R N * Real.exp (-(N : ℝ) * y + 2 * c * δ) * fejerKernel ((m : ℝ) / H - c) := fun m hm ↦ by
    have hm_le : m ≤ M_N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hm_real : (m : ℝ) ≤ 2 * c * H := le_trans (Nat.cast_le.mpr hm_le) hM_real
    have hm_le_N : m ≤ N := le_trans hm_le hM_le_N
    have hk_eq : (((N - m : ℕ) : ℝ) - a) / H = -((m : ℝ) / H - c) := by
      rw [Nat.cast_sub hm_le_N]; dsimp only [a]; field_simp [hH_pos.ne']; ring
    have hexp : Real.exp (-((N - m : ℕ) : ℝ) * y) ≤
        Real.exp (-(N : ℝ) * y + 2 * c * δ) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Nat.cast_sub hm_le_N]
      have hmy : (m : ℝ) * y ≤ 2 * c * δ := by
        calc (m : ℝ) * y ≤ (2 * c * H) * y := mul_le_mul_of_nonneg_right hm_real hy_pos.le
          _ = 2 * c * δ := by dsimp only [H]; field_simp [hy_pos.ne']
      linarith
    rw [hk_eq, fejerKernel_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hR_mono (Nat.sub_le N m)) hexp
      (Real.exp_pos _).le (hR_nonneg _)) (fejerKernel_nonneg _)
  rw [h_bij]
  calc S_N * ∑ m ∈ Finset.range (M_N + 1), R (N - m) * Real.exp (-((N - m : ℕ) : ℝ) * y) *
          fejerKernel ((((N - m : ℕ) : ℝ) - a) / H)
      ≤ S_N * ∑ m ∈ Finset.range (M_N + 1),
          R N * Real.exp (-(N : ℝ) * y + 2 * c * δ) * fejerKernel ((m : ℝ) / H - c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_term) hS_N_pos.le
    _ = (R N / inghamModel ρ τ ξ N) * Real.exp (2 * c * δ) *
          (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) := by
        rw [← Finset.mul_sum]
        dsimp only [S_N]
        rw [Real.exp_add, show -(N : ℝ) * y = -((N : ℝ) * y) by ring, Real.exp_neg]
        field_simp [hH_pos.ne', hM_pos.ne', (Real.exp_pos ((N : ℝ) * y)).ne']

private lemma ingham_lower_mid_sum_le {R : ℕ → ℝ} {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hδ : 0 < δ) {N : ℕ} (hN1 : 1 ≤ N) (hN2 : 2 ≤ N)
    (h_ub : ∀ n, N / 2 ≤ n → n ≤ 2 * N → R n ≤ 2 * inghamModel ρ τ ξ n)
    (a : ℝ) (s : Finset ℕ) (hs : ∀ n ∈ s, N / 2 ≤ n ∧ n ≤ 2 * N) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    let S_N := Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)
    S_N * ∑ n ∈ s, (R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)) ≤
      (2 * (3 : ℝ) ^ (|2 * τ + 3| / 4)) * (H⁻¹ * ∑ n ∈ s, fejerKernel (((n : ℝ) - a) / H)) := by
  intro y H S_N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hM_pos : 0 < inghamModel ρ τ ξ N := inghamModel_pos hρ hξ hN1
  have hS_N_pos : 0 < S_N := by positivity
  let C_mid : ℝ := 2 * (3 : ℝ) ^ (|2 * τ + 3| / 4)
  have h_le : ∑ n ∈ s, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H) ≤
      (S_N⁻¹ * (C_mid * H⁻¹)) * ∑ n ∈ s, fejerKernel (((n : ℝ) - a) / H) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have h1 := ingham_lower_mid_term hρ hξ hδ hN1 (hs n hn).1 (hs n hn).2 hN2
      (h_ub n (hs n hn).1 (hs n hn).2)
    have h2 : R n * Real.exp (-(n : ℝ) * y) ≤ S_N⁻¹ * (C_mid * H⁻¹) := by
      rw [← div_eq_inv_mul, le_div_iff₀' hS_N_pos]; exact h1
    exact mul_le_mul_of_nonneg_right h2 (fejerKernel_nonneg _)
  calc S_N * ∑ n ∈ s, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)
      ≤ S_N * ((S_N⁻¹ * (C_mid * H⁻¹)) * ∑ n ∈ s, fejerKernel (((n : ℝ) - a) / H)) :=
        mul_le_mul_of_nonneg_left h_le hS_N_pos.le
    _ = C_mid * (H⁻¹ * ∑ n ∈ s, fejerKernel (((n : ℝ) - a) / H)) := by
        field_simp [hS_N_pos.ne']

private lemma ingham_lower_tails_le {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    {ρ τ ξ δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hδ : 0 < δ)
    {N₁ N_ub N : ℕ} (k q : ℕ) (hN_ub_ge1 : 1 ≤ N_ub) (hN₁_le : N₁ ≤ N_ub)
    (hN_ub_le : N_ub ≤ N) (hN₁ : ∀ n, N₁ ≤ n → R n ≤ 2 * inghamModel ρ τ ξ n)
    (hk : -((2 * τ + 3) / 4) ≤ k) (hq : (2 * τ + 3) / 4 ≤ q) (a : ℝ)
    (hsum_full : Summable fun n : ℕ ↦
      R n * Real.exp (-(n : ℝ) * Real.sqrt (ξ / N)) *
        fejerKernel (((n : ℝ) - a) / (δ / Real.sqrt (ξ / N)))) :
    let y := Real.sqrt (ξ / N)
    let H := δ / y
    let S_N := Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)
    let C_pow := 2 * ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi)
    let C_inv := 2 * Real.sqrt Real.pi / (ρ * ξ ^ ((2 * τ + 1) / 4))
    let f : ℕ → ℝ := fun n ↦ R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)
    S_N * (∑ n ∈ Finset.range N_ub, f n + ∑ n ∈ Finset.Ico N_ub (N / 2), f n +
        ∑' m : ℕ, f (m + (2 * N + 1))) ≤
      (C_inv / H) * (N : ℝ) ^ q *
        ((N_ub : ℝ) * R N_ub * Real.exp (-Real.sqrt (ξ * N)) +
         N * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) +
         C_pow * ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) *
           (1 + (y / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) := by
  intro y H S_N C_pow C_inv f
  have hN1 : 1 ≤ N := le_trans hN_ub_ge1 hN_ub_le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hC_pow : 0 < C_pow := by positivity
  have hC_inv : 0 < C_inv := by positivity
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦
    mul_nonneg (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le) (fejerKernel_nonneg _)
  have hS_inv := ingham_lower_S_inv hρ hξ hδ hN1 q hq
  dsimp only [] at hS_inv
  have h_R_pow : ∀ {n : ℕ}, N_ub ≤ n →
      R n ≤ C_pow * ((n : ℝ) + 1) ^ k * Real.exp (2 * Real.sqrt (ξ * n)) :=
    fun hn ↦ ingham_lower_R_pow hρ hξ hN_ub_ge1 hN₁_le hN₁ hk hn
  have h_Ny_eq : (N : ℝ) * y = Real.sqrt (ξ * N) := nat_mul_sqrt_div_eq hξ.le hN1
  have h_L1 : S_N * ∑ n ∈ Finset.range N_ub, f n ≤
      (C_inv / H) * (N : ℝ) ^ q * ((N_ub : ℝ) * R N_ub * Real.exp (-Real.sqrt (ξ * N))) := by
    have h_sum : ∑ n ∈ Finset.range N_ub, f n ≤ (N_ub : ℝ) * R N_ub := by
      calc ∑ n ∈ Finset.range N_ub, f n
          ≤ ∑ _ ∈ Finset.range N_ub, R N_ub := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hexp : Real.exp (-(n : ℝ) * y) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hy_pos])
            calc f n ≤ R n * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp (hR_nonneg n))
                  (fejerKernel_le_one _) (fejerKernel_nonneg _)
                  (mul_nonneg (hR_nonneg n) zero_le_one)
              _ ≤ R N_ub := by simpa using hR_mono (Finset.mem_range.mp hn).le
        _ = (N_ub : ℝ) * R N_ub := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc S_N * ∑ n ∈ Finset.range N_ub, f n
        ≤ ((C_inv / H) * (N : ℝ) ^ q * Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N))) *
            ((N_ub : ℝ) * R N_ub) :=
          mul_le_mul hS_inv h_sum (Finset.sum_nonneg fun _ _ ↦ hf_nonneg _) (by positivity)
      _ = (C_inv / H) * (N : ℝ) ^ q *
            ((N_ub : ℝ) * R N_ub * Real.exp (-Real.sqrt (ξ * N))) := by
          rw [show (N : ℝ) * y - 2 * Real.sqrt (ξ * N) = -Real.sqrt (ξ * N) by linarith]; ring
  have h_L2 : S_N * ∑ n ∈ Finset.Ico N_ub (N / 2), f n ≤
      (C_inv / H) * (N : ℝ) ^ q *
        ((N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) := by
    have h_sum := ingham_lower_L2_sum δ hξ hC_pow hN1 h_R_pow a
    dsimp only [] at h_sum
    have hexp_prod : Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N)) *
          Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) =
        Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc S_N * ∑ n ∈ Finset.Ico N_ub (N / 2), f n
        ≤ ((C_inv / H) * (N : ℝ) ^ q * Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N))) *
            ((N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k *
              Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N))) :=
          mul_le_mul hS_inv h_sum (Finset.sum_nonneg fun _ _ ↦ hf_nonneg _) (by positivity)
      _ = (C_inv / H) * (N : ℝ) ^ q * ((N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k *
            (Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N)) *
              Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y -
                (1 / 16) * Real.sqrt (ξ * N)))) := by ring
      _ = (C_inv / H) * (N : ℝ) ^ q *
            ((N : ℝ) * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) := by
          rw [hexp_prod]
  have h_R_tail : S_N * ∑' m : ℕ, f (m + (2 * N + 1)) ≤
      (C_inv / H) * (N : ℝ) ^ q *
        (C_pow * ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) *
          (1 + (y / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) := by
    have h_tsum_le := ingham_lower_R_tail_sum hξ hC_pow hN1 hN_ub_le
      h_R_pow a hsum_full
    dsimp only [] at h_tsum_le
    have hexp_prod : Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N)) *
          Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y - (1 / 16) * Real.sqrt (ξ * N)) =
        Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc S_N * ∑' m : ℕ, f (m + (2 * N + 1))
        ≤ ((C_inv / H) * (N : ℝ) ^ q * Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N))) *
            (C_pow * Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y -
              (1 / 16) * Real.sqrt (ξ * N)) *
              ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) * (1 + (y / 64)⁻¹))) :=
          mul_le_mul hS_inv h_tsum_le (tsum_nonneg fun _ ↦ hf_nonneg _) (by positivity)
      _ = (C_inv / H) * (N : ℝ) ^ q * (C_pow * ((k.factorial : ℝ) / (y / 64) ^ k *
            Real.exp (y / 64) * (1 + (y / 64)⁻¹)) *
            (Real.exp ((N : ℝ) * y - 2 * Real.sqrt (ξ * N)) *
              Real.exp (2 * Real.sqrt (ξ * N) - (N : ℝ) * y -
                (1 / 16) * Real.sqrt (ξ * N)))) := by ring
      _ = (C_inv / H) * (N : ℝ) ^ q *
            (C_pow * ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) *
              (1 + (y / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) := by
          rw [hexp_prod]
  calc S_N * (∑ n ∈ Finset.range N_ub, f n + ∑ n ∈ Finset.Ico N_ub (N / 2), f n +
          ∑' m : ℕ, f (m + (2 * N + 1)))
      = S_N * ∑ n ∈ Finset.range N_ub, f n + S_N * ∑ n ∈ Finset.Ico N_ub (N / 2), f n +
          S_N * ∑' m : ℕ, f (m + (2 * N + 1)) := by ring
    _ ≤ _ := (add_le_add (add_le_add h_L1 h_L2) h_R_tail).trans_eq (by ring)

private lemma ingham_lower_pointwise {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ τ ξ η ε c δ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) (hε_bd : 1 - η ≤ (1 - 2 * ε) / (1 + ε) ^ 2)
    (hc_pos : 0 < c) (hc_mid : 2 * (3 : ℝ) ^ (|2 * τ + 3| / 4) * (8 / c) ≤ Real.pi * ε / 2)
    (hδ : 0 < δ) (h_exp_bd : Real.exp (2 * c * δ) < 1 + ε)
    {N₁ N : ℕ} (hN₁ : ∀ n, N₁ ≤ n → R n ≤ 2 * inghamModel ρ τ ξ n)
    (hN : 2 * max 1 N₁ ≤ N) (hHN_div : (δ / Real.sqrt (ξ / N)) / N < 1 / (4 * c))
    (h_sad_N : 2 * Real.pi * (1 - ε) <
      let y := Real.sqrt (ξ / N)
      let H := δ / y
      let a := (N : ℝ) + (-c) * H
      (Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)) *
        ∑' n : ℕ, R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H))
    (h_rie_N :
      let H := δ / Real.sqrt (ξ / N)
      H⁻¹ * ∑ m ∈ Finset.range (⌊2 * c * H⌋₊ + 1), fejerKernel ((m : ℝ) / H - c) <
        2 * Real.pi * (1 + ε))
    (h_err_N :
      let y := Real.sqrt (ξ / N)
      let H := δ / y
      let k := Nat.ceil (max 0 (-((2 * τ + 3) / 4)))
      let q := Nat.ceil (max 0 ((2 * τ + 3) / 4))
      let C_pow := 2 * ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi)
      let C_inv := 2 * Real.sqrt Real.pi / (ρ * ξ ^ ((2 * τ + 1) / 4))
      2 * (3 : ℝ) ^ (|2 * τ + 3| / 4) * (4 / (c ^ 2 * H)) +
        (C_inv / H) * (N : ℝ) ^ q *
          (((max 1 N₁ : ℕ) : ℝ) * R (max 1 N₁) * Real.exp (-Real.sqrt (ξ * N)) +
           N * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) +
           C_pow * ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) *
             (1 + (y / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N))) <
        Real.pi * ε / 2) :
    (1 - η) * inghamModel ρ τ ξ N ≤ R N := by
  let N_ub : ℕ := max 1 N₁
  let C_mid : ℝ := 2 * (3 : ℝ) ^ (|2 * τ + 3| / 4)
  let y : ℝ := Real.sqrt (ξ / N)
  let H : ℝ := δ / y
  let a : ℝ := (N : ℝ) - c * H
  let k : ℕ := Nat.ceil (max 0 (-((2 * τ + 3) / 4)))
  let q : ℕ := Nat.ceil (max 0 ((2 * τ + 3) / 4))
  let C_pow : ℝ := 2 * ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi)
  let C_inv : ℝ := 2 * Real.sqrt Real.pi / (ρ * ξ ^ ((2 * τ + 1) / 4))
  have hC_mid : 0 < C_mid := by positivity
  have hN_ub_ge1 : 1 ≤ N_ub := le_max_left 1 N₁
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hξ hN_pos)
  have hH_pos : 0 < H := div_pos hδ hy_pos
  have hM_pos : 0 < inghamModel ρ τ ξ N := inghamModel_pos hρ hξ hN1
  let M_N : ℕ := ⌊2 * c * H⌋₊
  have hM_N_nat : M_N ≤ N - N / 2 := ingham_lower_M_N_le hc_pos hN_pos hH_pos hHN_div
  let f : ℕ → ℝ := fun n ↦
    R n * Real.exp (-(n : ℝ) * y) * fejerKernel (((n : ℝ) - a) / H)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦
    mul_nonneg (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le) (fejerKernel_nonneg _)
  have hsum_full : Summable f :=
    (hR_sum y hy_pos).of_nonneg_of_le hf_nonneg fun n ↦
      mul_le_of_le_one_right (mul_nonneg (hR_nonneg n) (Real.exp_pos _).le) (fejerKernel_le_one _)
  have h_split := hsum_full.sum_add_tsum_nat_add (2 * N + 1)
  have h_fin_eq := ingham_lower_fin_split f (by omega : N_ub ≤ N / 2) (by omega : N / 2 ≤ N - M_N)
  let S_N : ℝ := Real.exp ((N : ℝ) * y) / (H * inghamModel ρ τ ξ N)
  have h_main_win := ingham_lower_main_win (τ := τ) hR_nonneg hR_mono hρ hξ hδ c hN1
    (by omega : M_N ≤ N) (Nat.floor_le (by positivity) : (M_N : ℝ) ≤ 2 * c * H)
  have h_B1 : S_N * ∑ n ∈ Finset.Ico (N / 2) (N - M_N), f n ≤
      C_mid * (4 / (c ^ 2 * H) + 4 / c) :=
    (ingham_lower_mid_sum_le hρ hξ hδ hN1 hN2 (fun n _ _ ↦ hN₁ n (by omega)) a
      (Finset.Ico (N / 2) (N - M_N))
      fun n hn ↦ by rw [Finset.mem_Ico] at hn; exact ⟨hn.1, by omega⟩).trans
      (mul_le_mul_of_nonneg_left (ingham_lower_B1_sum hH_pos hc_pos rfl (Nat.lt_floor_add_one _))
        hC_mid.le)
  have h_B2 : S_N * ∑ n ∈ Finset.Ioc N (2 * N), f n ≤ C_mid * (4 / c) :=
    (ingham_lower_mid_sum_le hρ hξ hδ hN1 hN2 (fun n _ _ ↦ hN₁ n (by omega)) a
      (Finset.Ioc N (2 * N))
      fun n hn ↦ by rw [Finset.mem_Ioc] at hn; exact ⟨by omega, hn.2⟩).trans
      (mul_le_mul_of_nonneg_left (ingham_lower_B2_sum hH_pos hc_pos rfl) hC_mid.le)
  have h_tails := ingham_lower_tails_le hR_nonneg hR_mono hρ hξ hδ k q hN_ub_ge1
    (le_max_right 1 N₁) (by omega : N_ub ≤ N) hN₁
    (le_trans (le_max_right 0 _) (Nat.le_ceil _) : -((2 * τ + 3) / 4) ≤ k)
    (le_trans (le_max_right 0 _) (Nat.le_ceil _) : (2 * τ + 3) / 4 ≤ q) a hsum_full
  dsimp only [] at h_main_win h_tails
  let E_tail : ℝ := (C_inv / H) * (N : ℝ) ^ q *
    ((N_ub : ℝ) * R N_ub * Real.exp (-Real.sqrt (ξ * N)) +
     N * C_pow * ((N : ℝ) + 1) ^ k * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)) +
     C_pow * ((k.factorial : ℝ) / (y / 64) ^ k * Real.exp (y / 64) *
       (1 + (y / 64)⁻¹)) * Real.exp (-(1 / 16) * Real.sqrt (ξ * N)))
  have h_total_le : 2 * Real.pi * (1 - ε) <
      (R N / inghamModel ρ τ ξ N) * Real.exp (2 * c * δ) *
        (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) +
      (C_mid * (8 / c) + (C_mid * (4 / (c ^ 2 * H)) + E_tail)) := by
    calc 2 * Real.pi * (1 - ε)
        < S_N * ∑' n : ℕ, f n := by
          simpa only [S_N, f, y, H, a, sub_eq_add_neg, neg_mul] using h_sad_N
      _ = S_N * ∑ n ∈ Finset.Icc (N - M_N) N, f n +
            (S_N * ∑ n ∈ Finset.Ico (N / 2) (N - M_N), f n +
              S_N * ∑ n ∈ Finset.Ioc N (2 * N), f n) +
            S_N * (∑ n ∈ Finset.range N_ub, f n + ∑ n ∈ Finset.Ico N_ub (N / 2), f n +
              ∑' m : ℕ, f (m + (2 * N + 1))) := by
          rw [← h_split, h_fin_eq]; ring
      _ ≤ (R N / inghamModel ρ τ ξ N) * Real.exp (2 * c * δ) *
              (H⁻¹ * ∑ m ∈ Finset.range (M_N + 1), fejerKernel ((m : ℝ) / H - c)) +
            (C_mid * (4 / (c ^ 2 * H) + 4 / c) + C_mid * (4 / c)) + E_tail :=
          add_le_add (add_le_add h_main_win (add_le_add h_B1 h_B2)) h_tails
      _ = _ := by ring
  dsimp only [M_N, C_mid, E_tail, N_ub, H, y, k, q, C_pow, C_inv] at h_total_le
  exact ingham_lower_finish hM_pos (div_nonneg (hR_nonneg N) hM_pos.le) rfl hε0 hε1 hε_bd
    (Real.exp_pos _) h_exp_bd (by dsimp only at h_rie_N; exact h_rie_N) hc_mid
    (by dsimp only at h_err_N; exact h_err_N) h_total_le

private lemma ingham_lower_bound {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)) ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (1 - η) * inghamModel ρ τ ξ N ≤ R N := by
  by_cases hη_ge : 1 ≤ η
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (inghamModel_pos hρ hξ hN).le) (hR_nonneg N)
  have hη1 : η < 1 := lt_of_not_ge hη_ge
  let ε : ℝ := min (1 / 8) (η / 8)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 8 := min_le_left _ _
  have hε2 : ε ≤ η / 8 := min_le_right _ _
  have hε_bd : 1 - η ≤ (1 - 2 * ε) / (1 + ε) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hε_sq : ε ^ 2 ≤ ε / 8 := by nlinarith
    nlinarith
  let C_mid : ℝ := 2 * (3 : ℝ) ^ (|2 * τ + 3| / 4)
  have hC_mid : 0 < C_mid := by positivity
  let c : ℝ := max 1 (16 * C_mid / (Real.pi * ε))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_mid : C_mid * (8 / c) ≤ Real.pi * ε / 2 := by
    have hc_ge : 16 * C_mid / (Real.pi * ε) ≤ c := le_max_right _ _
    have hc_mul : 16 * C_mid ≤ c * (Real.pi * ε) := (div_le_iff₀ (by positivity)).mp hc_ge
    rw [mul_div_assoc', div_le_div_iff₀ hc_pos (by norm_num)]
    linarith
  let δ : ℝ := Real.log (1 + ε) / (4 * c)
  have hδ : 0 < δ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have h_exp_bd : Real.exp (2 * c * δ) < 1 + ε := by
    rw [show 2 * c * δ = Real.log (1 + ε) / 2 by dsimp only [δ]; field_simp [hc_pos.ne']; ring]
    exact (Real.exp_lt_exp.mpr (half_lt_self (Real.log_pos (by linarith)))).trans_eq
      (Real.exp_log (by linarith))
  have h_up := eventually_atTop.mp (ingham_upper_bound hR_nonneg hR_mono hR_sum hρ hξ hT one_pos)
  rcases h_up with ⟨N₁, hN₁⟩
  rw [show (1 + 1 : ℝ) = 2 by norm_num] at hN₁
  let N_ub : ℕ := max 1 N₁
  let y : ℕ → ℝ := fun N ↦ Real.sqrt (ξ / N)
  let H : ℕ → ℝ := fun N ↦ δ / y N
  have hH_top : Tendsto H atTop atTop := tendsto_delta_div_sqrt_div hξ hδ
  have h_H_div_N : Tendsto (fun N : ℕ ↦ H N / N) atTop (𝓝 0) := tendsto_H_div_nat hξ
  have h_sad := tendsto_saddle_integral hR_nonneg hR_sum hρ hξ hT hδ (-c)
  have h_rie := tendsto_riemannSum_fejerKernel hH_top hc_pos
  have h_int_le : ∫ u in (-c)..c, fejerKernel u ≤ 2 * Real.pi := by
    rw [← integral_fejerKernel, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral integrable_fejerKernel (ae_of_all _ fun _ ↦ fejerKernel_nonneg _)
  let k : ℕ := Nat.ceil (max 0 (-((2 * τ + 3) / 4)))
  let q : ℕ := Nat.ceil (max 0 ((2 * τ + 3) / 4))
  let C_pow : ℝ := 2 * ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi)
  have hC_pow : 0 < C_pow := by positivity
  let C_inv : ℝ := 2 * Real.sqrt Real.pi / (ρ * ξ ^ ((2 * τ + 1) / 4))
  have hC_inv : 0 < C_inv := by positivity
  have h_err_lim := ingham_lower_err_lim hξ hδ hC_inv hC_pow (hR_nonneg N_ub) C_mid c N_ub k q
  filter_upwards [eventually_ge_atTop (2 * N_ub),
    h_H_div_N.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (4 * c) by positivity)),
    h_sad.eventually (Ioi_mem_nhds
      (by nlinarith [Real.pi_pos] : 2 * Real.pi * (1 - ε) < 2 * Real.pi)),
    h_rie.eventually (Iio_mem_nhds
      (by nlinarith [Real.pi_pos, h_int_le] :
        ∫ u in (-c)..c, fejerKernel u < 2 * Real.pi * (1 + ε))),
    h_err_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi * ε / 2))]
    with N hN hHN_div h_sad_N h_rie_N h_err_N
  exact ingham_lower_pointwise hR_nonneg hR_mono hR_sum hρ hξ hε0 hε1 hε_bd hc_pos hc_mid hδ
    h_exp_bd hN₁ hN hHN_div h_sad_N h_rie_N
    (by dsimp only [C_mid, N_ub, k, q, C_pow, C_inv] at h_err_N ⊢; exact h_err_N)

/-! ### 4. Ingham's Tauberian Theorem -/

/-- **Ingham's Tauberian Theorem**:
If $R : \mathbb{N} \to \mathbb{R}$ is nonnegative and monotone, $\sum_{n=0}^{\infty} R(n)
\mathrm{e}^{-n y} < \infty$ for all $y > 0$, and the Laplace series $\sum_{n=0}^{\infty}
R(n) \mathrm{e}^{-n z} \sim \rho z^{\tau} \mathrm{e}^{\xi / z}$ as $z \to 0$ inside every
Stolz sector $\Sigma_{\Delta}$ ($\Delta > 0$) with $\rho, \xi > 0$, then
$$R(n) \sim \frac{\rho\,\xi^{(2\tau + 1)/4}}{2 \sqrt{\pi}\,n^{(2\tau + 3)/4}}\,
\mathrm{e}^{2\sqrt{\xi n}} \qquad (n \to \infty).$$ -/
theorem isEquivalent_of_stolz_laplace_exp_inv
    {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ R n * Real.exp (-(n : ℝ) * y))
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)) ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z))) :
    R ~[atTop] fun n : ℕ ↦
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (ξ * n)) := by
  have hM_eq : (fun n : ℕ ↦ ρ * ξ ^ ((2 * τ + 1) / 4) /
      (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
      Real.exp (2 * Real.sqrt (ξ * n))) = inghamModel ρ τ ξ :=
    funext fun n ↦ (inghamModel_eq ρ τ ξ n).symm
  rw [hM_eq]
  rw [isEquivalent_iff_tendsto_one (eventually_ge_atTop 1 |>.mono fun N hN ↦
    (inghamModel_pos hρ hξ hN).ne')]
  rw [Metric.tendsto_atTop]
  intro η hη
  have h_up := eventually_atTop.mp (ingham_upper_bound hR_nonneg hR_mono hR_sum hρ hξ hT
    (half_pos hη))
  have h_lo := eventually_atTop.mp (ingham_lower_bound hR_nonneg hR_mono hR_sum hρ hξ hT
    (half_pos hη))
  rcases h_up with ⟨N₁, hN₁⟩
  rcases h_lo with ⟨N₂, hN₂⟩
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hM_pos : 0 < inghamModel ρ τ ξ N := inghamModel_pos hρ hξ hN_ge1
  have h1 := (div_le_iff₀ hM_pos).mpr
    (hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN))
  have h2 := (le_div_iff₀ hM_pos).mpr
    (hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN))
  rw [Real.dist_eq, abs_lt]
  dsimp only [Pi.div_apply]
  constructor <;> linarith

/-- **Power-series form of Ingham's Tauberian Theorem**: If $R : \mathbb{N} \to \mathbb{R}$ is
nonnegative and monotone with $\sum_{n=0}^{\infty} R(n) r^n < \infty$ for all $r \in (0, 1)$,
and $\sum_{n=0}^{\infty} R(n) (\mathrm{e}^{-z})^n \sim \rho z^{\tau} \mathrm{e}^{\xi / z}$
as $z \to 0$ inside every Stolz sector $\Sigma_{\Delta}$ ($\Delta > 0$) with $\rho, \xi > 0$,
then
$$R(n) \sim \frac{\rho\,\xi^{(2\tau + 1)/4}}{2 \sqrt{\pi}\,n^{(2\tau + 3)/4}}\,
\mathrm{e}^{2\sqrt{\xi n}} \qquad (n \to \infty).$$ -/
theorem isEquivalent_of_stolz_powerSeries_exp_inv
    {R : ℕ → ℝ} (hR_nonneg : ∀ n, 0 ≤ R n) (hR_mono : Monotone R)
    (hR_sum : ∀ r ∈ Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ R n * r ^ n)
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n) ~[𝓝[stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z))) :
    R ~[atTop] fun n : ℕ ↦
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (ξ * n)) := by
  refine isEquivalent_of_stolz_laplace_exp_inv hR_nonneg hR_mono (fun y hy ↦ ?_) hρ hξ
    (fun Δ hΔ ↦ ?_)
  · have hmem : Real.exp (-y) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)⟩
    refine (hR_sum (Real.exp (-y)) hmem).congr fun n ↦ ?_
    rw [← Real.exp_natCast_mul]
    congr 2; ring
  · have h_eq : (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * Complex.exp (-(n : ℂ) * z)) =
        fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n := funext fun z ↦
      tsum_congr fun n ↦ by rw [← Complex.exp_natCast_mul]; congr 2; ring
    rw [h_eq]
    exact hT Δ hΔ

end Asymptotics
