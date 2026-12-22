module

public import PaperLib.Probability.Concentration.HartmanWintner.Bounds
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.ThreeLevelTruncation
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Normalized Hartman–Wintner Law of the Iterated Logarithm and Sharpness Witnesses

This module derives, unconditionally in Lean with standard axioms, the normalized `limsup = 1`
and `liminf = -1` forms of the Hartman–Wintner law of the iterated logarithm (in both `ℝ` and
`EReal`, for partial sums and empirical averages) from the eventual upper and frequent oscillation
bounds in `PaperLib.Probability.Concentration.HartmanWintner.Bounds`, together with canonical
positive and infinite-variance sharpness witnesses:

1. **Normalized `ℝ` and `EReal` `limsup`/`liminf` laws**: under `Var[X 0; μ] ≠ 0` (which
   automatically implies `MemLp (X 0) 2 μ` since Mathlib totalizes infinite variance to `0`),
   establishing almost-sure `ℝ`-boundedness (`IsBoundedUnder (· ≤ ·)` and
   `IsBoundedUnder (· ≥ ·)`) and exact `limsup = 1` and `liminf = -1` laws in both `ℝ` and `EReal`
   for partial sums and empirical averages.
2. **Rademacher positive witness and `L¹ \ L²` Pareto sharpness witness**: proving that coordinate
   projections on the infinite Rademacher product space attain `limsup = 1` and `liminf = -1`
   almost surely, whereas centered `Pareto(1, 3 / 2)` coordinates in `L¹ \ L²` violate every
   `C * √(n * log (log n))` upper bound infinitely often almost surely.

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_isBoundedUnder_sum_range_sub_div`,
  `ProbabilityTheory.iIndepFun.ae_isBoundedUnder_sum_range_div`,
  `ProbabilityTheory.iIndepFun.ae_limsup_sum_range_sub_div_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_sum_range_sub_div_eq_neg_one`,
  `ProbabilityTheory.iIndepFun.ae_limsup_sum_range_div_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_sum_range_div_eq_neg_one`,
  `ProbabilityTheory.iIndepFun.ae_limsup_ereal_sum_range_sub_div_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_ereal_sum_range_sub_div_eq_neg_one`,
  `ProbabilityTheory.iIndepFun.ae_limsup_ereal_sum_range_div_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_ereal_sum_range_div_eq_neg_one`: almost-sure
  `ℝ`-boundedness and exact `ℝ` and `EReal` `limsup = 1` / `liminf = -1` laws for partial sums.
- `ProbabilityTheory.iIndepFun.ae_isBoundedUnder_empiricalAvg_sub_div`,
  `ProbabilityTheory.iIndepFun.ae_limsup_empiricalAvg_sub_div_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_empiricalAvg_sub_div_eq_neg_one`,
  `ProbabilityTheory.iIndepFun.ae_limsup_ereal_empiricalAvg_sub_div_eq_one`,
  `ProbabilityTheory.iIndepFun.ae_liminf_ereal_empiricalAvg_sub_div_eq_neg_one`,
  `ProbabilityTheory.iIndepFun.ae_hartman_wintner`: empirical-average specializations and bundled
  Hartman–Wintner theorem.
- `ProbabilityTheory.ae_hartman_wintner_rademacher_infinitePi`,
  `ProbabilityTheory.ae_frequently_abs_sum_range_pareto_three_halves_gt`,
  `ProbabilityTheory.exists_nontrivial_hartman_wintner_infinite_variance_sharpness`: Rademacher
  positive witnesses and heavy-tailed `Pareto(1, 3 / 2)` sharpness witnesses.

## References

* Ashwin Ram, Aaditya Ramdas, *An Asymptotic Law of the Iterated Logarithm for
  $\mathrm{KL}_{\inf}$*, arXiv:2602.05259 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Normalized `limsup` and `liminf` laws (partial sums and empirical averages) -/

section HartmanWintnerLil

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma eventually_den_pos {X : ℕ → Ω → ℝ} (hvar_pos : 0 < Var[X 0; μ]) :
    ∀ᶠ n : ℕ in atTop,
      0 < Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  filter_upwards [eventually_ge_atTop 16] with n hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans zero_lt_one
    (one_lt_log_log_of_sixteen_le hn16)
  exact Real.sqrt_pos.mpr (by positivity)

private lemma ae_hartman_wintner_core {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ,
      limsup (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 ∧
      liminf (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = -1 ∧
      limsup (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
        atTop = 1 ∧
      liminf (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
        atTop = -1 ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hLp0 : MemLp (X 0) 2 μ :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar_ne
  have hvar_pos : 0 < Var[X 0; μ] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hvar_ne)
  let seq : Ω → ℕ → ℝ := fun ω n ↦
    (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))
  have h_upper_q : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      seq ω n ≤ 1 + (1 / ((k : ℝ) + 1)) := fun k ↦ by
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    filter_upwards [hind.ae_eventually_abs_sum_range_sub_le hident hLp0 hε] with ω hω
    filter_upwards [hω, eventually_den_pos (X := X) hvar_pos] with n hn hden
    exact (div_le_iff₀ hden).mpr ((le_abs_self _).trans hn)
  have h_lower_q : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      -(1 + (1 / ((k : ℝ) + 1))) ≤ seq ω n := fun k ↦ by
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    filter_upwards [hind.ae_eventually_abs_sum_range_sub_le hident hLp0 hε] with ω hω
    filter_upwards [hω, eventually_den_pos (X := X) hvar_pos] with n hn hden
    exact (le_div_iff₀ hden).mpr (by linarith [(abs_le.mp hn).1])
  have h_freq_pos_q : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      1 - (1 / ((k : ℝ) + 1)) ≤ seq ω n := fun k ↦ by
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    filter_upwards [hind.ae_frequently_sum_range_sub_ge hident hLp0 hε] with ω hω
    refine (hω.and_eventually (eventually_den_pos (X := X) hvar_pos)).mono fun n ⟨hge, hden⟩ ↦ ?_
    exact (le_div_iff₀ hden).mpr hge
  have h_freq_neg_q : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      seq ω n ≤ -(1 - (1 / ((k : ℝ) + 1))) := fun k ↦ by
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    filter_upwards [hind.ae_frequently_sum_range_sub_le_neg hident hLp0 hε] with ω hω
    refine (hω.and_eventually (eventually_den_pos (X := X) hvar_pos)).mono fun n ⟨hle, hden⟩ ↦ ?_
    exact (div_le_iff₀ hden).mpr hle
  filter_upwards [ae_all_iff.mpr h_upper_q, ae_all_iff.mpr h_lower_q,
    ae_all_iff.mpr h_freq_pos_q, ae_all_iff.mpr h_freq_neg_q] with ω h_uq h_lq h_fpq h_fnq
  have hb_le : atTop.IsBoundedUnder (· ≤ ·) (seq ω) :=
    ⟨2, Filter.eventually_map.mpr ((h_uq 0).mono fun n hn ↦ by norm_num at hn; exact hn)⟩
  have hb_ge : atTop.IsBoundedUnder (· ≥ ·) (seq ω) :=
    ⟨-2, Filter.eventually_map.mpr ((h_lq 0).mono fun n hn ↦ by norm_num at hn; exact hn)⟩
  have h_limsup_real : limsup (seq ω) atTop = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (limsup (seq ω) atTop - 1) / 2 by linarith)
      have hev : ∀ᶠ n : ℕ in atTop, seq ω n ≤ 1 + (limsup (seq ω) atTop - 1) / 2 :=
        (h_uq k).mono fun n hn ↦ by linarith
      have hle := limsup_le_of_le hb_ge.isCoboundedUnder_le hev
      linarith
    · by_contra! hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (1 - limsup (seq ω) atTop) / 2 by linarith)
      have hfreq : ∃ᶠ n : ℕ in atTop, 1 - (1 - limsup (seq ω) atTop) / 2 ≤ seq ω n :=
        (h_fpq k).mono fun n hn ↦ by linarith
      have hge := le_limsup_of_frequently_le hfreq hb_le
      linarith
  have h_liminf_real : liminf (seq ω) atTop = -1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (liminf (seq ω) atTop + 1) / 2 by linarith)
      have hfreq : ∃ᶠ n : ℕ in atTop, seq ω n ≤ -1 + (liminf (seq ω) atTop + 1) / 2 :=
        (h_fnq k).mono fun n hn ↦ by linarith
      have hle := liminf_le_of_frequently_le hfreq hb_ge
      linarith
    · by_contra! hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt
        (show 0 < (-1 - liminf (seq ω) atTop) / 2 by linarith)
      have hev : ∀ᶠ n : ℕ in atTop, -1 - (-1 - liminf (seq ω) atTop) / 2 ≤ seq ω n :=
        (h_lq k).mono fun n hn ↦ by linarith
      have hge := le_liminf_of_le hb_le.isCoboundedUnder_ge hev
      linarith
  have h_limsup_ereal : limsup (fun n : ℕ ↦ (seq ω n : EReal)) atTop = 1 := by
    set L : EReal := limsup (fun n : ℕ ↦ (seq ω n : EReal)) atTop
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      cases hL : L using EReal.rec with
      | bot =>
        rw [hL] at hgt
        exact absurd hgt (not_lt_of_ge bot_le)
      | coe y =>
        rw [hL, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff] at hgt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (y - 1) / 2 by linarith)
        have hev : ∀ᶠ n : ℕ in atTop, (seq ω n : EReal) ≤ ((1 + (y - 1) / 2 : ℝ) : EReal) :=
          (h_uq k).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by linarith)
        have hle : L ≤ ((1 + (y - 1) / 2 : ℝ) : EReal) :=
          limsup_le_of_le (by isBoundedDefault) hev
        rw [hL, EReal.coe_le_coe_iff] at hle
        linarith
      | top =>
        have hev : ∀ᶠ n : ℕ in atTop, (seq ω n : EReal) ≤ ((2 : ℝ) : EReal) :=
          (h_uq 0).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by norm_num at hn; linarith)
        have hle : L ≤ ((2 : ℝ) : EReal) := limsup_le_of_le (by isBoundedDefault) hev
        rw [hL] at hle
        exact absurd hle (not_le_of_gt (EReal.coe_lt_top 2))
    · by_contra! hlt
      cases hL : L using EReal.rec with
      | bot =>
        have hfreq : ∃ᶠ n : ℕ in atTop, ((0 : ℝ) : EReal) ≤ (seq ω n : EReal) :=
          (h_fpq 0).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by norm_num at hn; linarith)
        have hge : ((0 : ℝ) : EReal) ≤ L := le_limsup_of_frequently_le hfreq
        rw [hL] at hge
        exact absurd hge (not_le_of_gt (EReal.bot_lt_coe 0))
      | coe y =>
        rw [hL, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff] at hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (1 - y) / 2 by linarith)
        have hfreq : ∃ᶠ n : ℕ in atTop, ((1 - (1 - y) / 2 : ℝ) : EReal) ≤ (seq ω n : EReal) :=
          (h_fpq k).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by linarith)
        have hge : ((1 - (1 - y) / 2 : ℝ) : EReal) ≤ L := le_limsup_of_frequently_le hfreq
        rw [hL, EReal.coe_le_coe_iff] at hge
        linarith
      | top =>
        rw [hL] at hlt
        exact absurd hlt (not_lt_of_ge le_top)
  have h_liminf_ereal : liminf (fun n : ℕ ↦ (seq ω n : EReal)) atTop = -1 := by
    set L : EReal := liminf (fun n : ℕ ↦ (seq ω n : EReal)) atTop
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      cases hL : L using EReal.rec with
      | bot =>
        rw [hL] at hgt
        exact absurd hgt (not_lt_of_ge bot_le)
      | coe y =>
        rw [hL, show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff] at hgt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (y + 1) / 2 by linarith)
        have hfreq : ∃ᶠ n : ℕ in atTop, (seq ω n : EReal) ≤ ((-1 + (y + 1) / 2 : ℝ) : EReal) :=
          (h_fnq k).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by linarith)
        have hle : L ≤ ((-1 + (y + 1) / 2 : ℝ) : EReal) := liminf_le_of_frequently_le hfreq
        rw [hL, EReal.coe_le_coe_iff] at hle
        linarith
      | top =>
        have hfreq : ∃ᶠ n : ℕ in atTop, (seq ω n : EReal) ≤ ((0 : ℝ) : EReal) :=
          (h_fnq 0).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by norm_num at hn; linarith)
        have hle : L ≤ ((0 : ℝ) : EReal) := liminf_le_of_frequently_le hfreq
        rw [hL] at hle
        exact absurd hle (not_le_of_gt (EReal.coe_lt_top 0))
    · by_contra! hlt
      cases hL : L using EReal.rec with
      | bot =>
        have hev : ∀ᶠ n : ℕ in atTop, ((-2 : ℝ) : EReal) ≤ (seq ω n : EReal) :=
          (h_lq 0).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by norm_num at hn; linarith)
        have hge : ((-2 : ℝ) : EReal) ≤ L := le_liminf_of_le (by isBoundedDefault) hev
        rw [hL] at hge
        exact absurd hge (not_le_of_gt (EReal.bot_lt_coe (-2)))
      | coe y =>
        rw [hL, show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff] at hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (-1 - y) / 2 by linarith)
        have hev : ∀ᶠ n : ℕ in atTop, ((-1 - (-1 - y) / 2 : ℝ) : EReal) ≤ (seq ω n : EReal) :=
          (h_lq k).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (by linarith)
        have hge : ((-1 - (-1 - y) / 2 : ℝ) : EReal) ≤ L :=
          le_liminf_of_le (by isBoundedDefault) hev
        rw [hL, EReal.coe_le_coe_iff] at hge
        linarith
      | top =>
        rw [hL] at hlt
        exact absurd hlt (not_lt_of_ge le_top)
  exact ⟨h_limsup_real, h_liminf_real, h_limsup_ereal, h_liminf_ereal, hb_le, hb_ge⟩

/-- **Almost-sure `ℝ`-boundedness of the LIL-normalized partial sums (general form)**: when
`Var[X 0; μ] ≠ 0`, both `IsBoundedUnder (· ≤ ·)` and `IsBoundedUnder (· ≥ ·)` hold almost surely
along `atTop`. -/
theorem ae_isBoundedUnder_sum_range_sub_div {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ,
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
  (ae_hartman_wintner_core hind hident hvar_ne).mono fun _ h ↦ ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Almost-sure `ℝ`-boundedness of the LIL-normalized partial sums (centered form)**. -/
theorem ae_isBoundedUnder_sum_range_div {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean0 : ∫ ω, X 0 ω ∂μ = 0) (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ,
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, X i ω) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, X i ω) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  simpa only [hmean0, sub_zero] using
    hind.ae_isBoundedUnder_sum_range_sub_div hident hvar_ne

/-- **Hartman–Wintner `ℝ` `limsup = 1` law (general form)**: for mutually independent, identically
distributed real random variables `(X i)` with `Var[X 0; μ] ≠ 0`, almost surely
`limsup_{n → ∞} (∑ i < n, (X i ω - ∫ X 0 ∂μ)) / √(2 * Var[X 0; μ] * n * log (log n)) = 1` in `ℝ`. -/
theorem ae_limsup_sum_range_sub_div_eq_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 :=
  (ae_hartman_wintner_core hind hident hvar_ne).mono fun _ h ↦ h.1

/-- **Hartman–Wintner `ℝ` `liminf = -1` law (general form)**: for mutually independent, identically
distributed real random variables `(X i)` with `Var[X 0; μ] ≠ 0`, almost surely
`liminf_{n → ∞} (∑ i < n, (X i ω - ∫ X 0 ∂μ)) / √(2 * Var[X 0; μ] * n * log (log n)) = -1`
in `ℝ`. -/
theorem ae_liminf_sum_range_sub_div_eq_neg_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = -1 :=
  (ae_hartman_wintner_core hind hident hvar_ne).mono fun _ h ↦ h.2.1

/-- **Hartman–Wintner `ℝ` `limsup = 1` law (centered form)**. -/
theorem ae_limsup_sum_range_div_eq_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean0 : ∫ ω, X 0 ω ∂μ = 0) (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 := by
  simpa only [hmean0, sub_zero] using
    hind.ae_limsup_sum_range_sub_div_eq_one hident hvar_ne

/-- **Hartman–Wintner `ℝ` `liminf = -1` law (centered form)**. -/
theorem ae_liminf_sum_range_div_eq_neg_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean0 : ∫ ω, X 0 ω ∂μ = 0) (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = -1 := by
  simpa only [hmean0, sub_zero] using
    hind.ae_liminf_sum_range_sub_div_eq_neg_one hident hvar_ne

/-- **Hartman–Wintner `EReal` `limsup = 1` law (general form)**. -/
theorem ae_limsup_ereal_sum_range_sub_div_eq_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
      atTop = 1 :=
  (ae_hartman_wintner_core hind hident hvar_ne).mono fun _ h ↦ h.2.2.1

/-- **Hartman–Wintner `EReal` `liminf = -1` law (general form)**. -/
theorem ae_liminf_ereal_sum_range_sub_div_eq_neg_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
      atTop = -1 :=
  (ae_hartman_wintner_core hind hident hvar_ne).mono fun _ h ↦ h.2.2.2.1

/-- **Hartman–Wintner `EReal` `limsup = 1` law (centered form)**. -/
theorem ae_limsup_ereal_sum_range_div_eq_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean0 : ∫ ω, X 0 ω ∂μ = 0) (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, X i ω) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
      atTop = 1 := by
  simpa only [hmean0, sub_zero] using
    hind.ae_limsup_ereal_sum_range_sub_div_eq_one hident hvar_ne

/-- **Hartman–Wintner `EReal` `liminf = -1` law (centered form)**. -/
theorem ae_liminf_ereal_sum_range_div_eq_neg_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmean0 : ∫ ω, X 0 ω ∂μ = 0) (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, X i ω) /
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
      atTop = -1 := by
  simpa only [hmean0, sub_zero] using
    hind.ae_liminf_ereal_sum_range_sub_div_eq_neg_one hident hvar_ne

private lemma empiricalAvg_sub_div_eq_sum_range_sub_div (X : ℕ → Ω → ℝ) (ω : Ω) {n : ℕ}
    (hn : 1 ≤ n) :
    (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ) /
        Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ)) =
      (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnum : ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ =
      (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hden : Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ)) =
      Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) := by
    have h1 : 2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ) =
        (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  rw [hnum, hden, div_div_div_cancel_right₀ hn_pos.ne']

/-- **Hartman–Wintner `EReal` `limsup = 1` law for empirical averages**. -/
theorem ae_limsup_ereal_empiricalAvg_sub_div_eq_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦
      ((((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ) /
        Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ)) : EReal))
      atTop = 1 := by
  filter_upwards [hind.ae_limsup_ereal_sum_range_sub_div_eq_one hident hvar_ne] with ω hω
  refine (limsup_congr ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)).trans hω
  exact congrArg ((↑) : ℝ → EReal) (empiricalAvg_sub_div_eq_sum_range_sub_div X ω hn)

/-- **Hartman–Wintner `EReal` `liminf = -1` law for empirical averages**. -/
theorem ae_liminf_ereal_empiricalAvg_sub_div_eq_neg_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦
      ((((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ) /
        Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ)) : EReal))
      atTop = -1 := by
  filter_upwards [hind.ae_liminf_ereal_sum_range_sub_div_eq_neg_one hident hvar_ne] with ω hω
  refine (liminf_congr ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)).trans hω
  exact congrArg ((↑) : ℝ → EReal) (empiricalAvg_sub_div_eq_sum_range_sub_div X ω hn)

/-- **Almost-sure `ℝ`-boundedness of the LIL-normalized empirical averages**. -/
theorem ae_isBoundedUnder_empiricalAvg_sub_div {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ,
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ) /
          Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ) /
          Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
  filter_upwards [hind.ae_isBoundedUnder_sum_range_sub_div hident hvar_ne]
    with ω ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
  refine ⟨⟨M₁, Filter.eventually_map.mpr ?_⟩, ⟨M₂, Filter.eventually_map.mpr ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1, Filter.eventually_map.mp hM₁] with n hn hle
    rwa [empiricalAvg_sub_div_eq_sum_range_sub_div X ω hn]
  · filter_upwards [eventually_ge_atTop 1, Filter.eventually_map.mp hM₂] with n hn hge
    rwa [empiricalAvg_sub_div_eq_sum_range_sub_div X ω hn]

/-- **Hartman–Wintner `ℝ` `limsup = 1` law for empirical averages**. -/
theorem ae_limsup_empiricalAvg_sub_div_eq_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦
      (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ) /
        Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop = 1 := by
  filter_upwards [hind.ae_limsup_sum_range_sub_div_eq_one hident hvar_ne] with ω hω
  refine (limsup_congr ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)).trans hω
  exact empiricalAvg_sub_div_eq_sum_range_sub_div X ω hn

/-- **Hartman–Wintner `ℝ` `liminf = -1` law for empirical averages**. -/
theorem ae_liminf_empiricalAvg_sub_div_eq_neg_one {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦
      (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) - ∫ ω', X 0 ω' ∂μ) /
        Real.sqrt (2 * Var[X 0; μ] * Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop = -1 := by
  filter_upwards [hind.ae_liminf_sum_range_sub_div_eq_neg_one hident hvar_ne] with ω hω
  refine (liminf_congr ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)).trans hω
  exact empiricalAvg_sub_div_eq_sum_range_sub_div X ω hn

/-- **Bundled Hartman–Wintner Law of the Iterated Logarithm**: for an arbitrary mutually
independent and identically distributed real sequence `(X i)` with nonzero finite variance
`Var[X 0; μ] ≠ 0`, combines the exact `ℝ` and `EReal` `limsup = 1` / `liminf = -1` laws together
with almost-sure `ℝ`-boundedness. -/
theorem ae_hartman_wintner {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) :
    ∀ᵐ ω ∂μ,
      limsup (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 ∧
      liminf (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = -1 ∧
      limsup (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
        atTop = 1 ∧
      liminf (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : EReal))
        atTop = -1 ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)) /
          Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
  ae_hartman_wintner_core hind hident hvar_ne

end iIndepFun

end HartmanWintnerLil

/-! ### 2. Nontrivial positive and infinite-variance sharpness witnesses -/

section Witnesses

/-- **Rademacher infinite-product Hartman–Wintner law**: on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure))`, the coordinate
partial sums satisfy `limsup = 1` and `liminf = -1` almost surely in `ℝ`. -/
theorem ae_hartman_wintner_rademacher_infinitePi :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      limsup (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) /
        Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 ∧
      liminf (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) /
        Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = -1 := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    Measure.identDistrib_eval_infinitePi ρ i 0
  have hmap0 : Measure.map (X 0) μ = ρ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) 0
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := by
    change ∫ ω, id (X 0 ω) ∂μ = 0
    rw [← integral_map (hX_meas 0).aemeasurable measurable_id.aestronglyMeasurable, hmap0]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hvar0 : Var[X 0; μ] = 1 := by
    rw [variance_eq_integral (hX_meas 0).aemeasurable]
    simp only [hmean0, sub_zero]
    change ∫ ω, (fun x : ℝ ↦ x ^ 2) (X 0 ω) ∂μ = 1
    rw [← integral_map (hX_meas 0).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable, hmap0]
    exact (TauCeti.Probability.integral_pow_rademacherMeasure 2).trans (by norm_num)
  have hvar_ne : Var[X 0; μ] ≠ 0 := by rw [hvar0]; exact one_ne_zero
  filter_upwards [hind.ae_limsup_sum_range_div_eq_one hident hmean0 hvar_ne,
    hind.ae_liminf_sum_range_div_eq_neg_one hident hmean0 hvar_ne] with ω h1 h2
  rw [hvar0, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- **Nontrivial positive Hartman–Wintner witness**: there exists a `[Nontrivial]` probability
space carrying mutually independent and identically distributed measurable coordinates `(X i)`
with `∫ X 0 ∂μ = 0`, `Var[X 0; μ] = 1`, and almost-sure `limsup = 1` and `liminf = -1` in `ℝ`. -/
private theorem exists_nontrivial_hartman_wintner_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ) (_ : Nontrivial Ω),
      iIndepFun X μ ∧ (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧ (∀ i, Measurable (X i)) ∧
        (∫ ω, X 0 ω ∂μ = 0) ∧ (Var[X 0; μ] = 1) ∧
        (∀ᵐ ω ∂μ,
          limsup (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 ∧
          liminf (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = -1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    Measure.identDistrib_eval_infinitePi ρ i 0
  have hmap0 : Measure.map (X 0) μ = ρ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) 0
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := by
    change ∫ ω, id (X 0 ω) ∂μ = 0
    rw [← integral_map (hX_meas 0).aemeasurable measurable_id.aestronglyMeasurable, hmap0]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hvar0 : Var[X 0; μ] = 1 := by
    rw [variance_eq_integral (hX_meas 0).aemeasurable]
    simp only [hmean0, sub_zero]
    change ∫ ω, (fun x : ℝ ↦ x ^ 2) (X 0 ω) ∂μ = 1
    rw [← integral_map (hX_meas 0).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable, hmap0]
    exact (TauCeti.Probability.integral_pow_rademacherMeasure 2).trans (by norm_num)
  exact ⟨ℕ → ℝ, inferInstance, μ, inferInstance, X, inferInstance, hind, hident, hX_meas,
    hmean0, hvar0, ae_hartman_wintner_rademacher_infinitePi⟩

/-- **Heavy-tailed `Pareto(1, 3 / 2)` infinite-product sharpness**: on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ paretoMeasure 1 (3 / 2)))`, the centered coordinates
`ω i - 3` are integrable with expectation `0` (while lacking finite second moment), and for every
`C : ℝ`, almost surely `|∑ i < n, (ω i - 3)| > C * √(n * log (log n))` infinitely often. -/
theorem ae_frequently_abs_sum_range_pareto_three_halves_gt (C : ℝ) :
    have : IsProbabilityMeasure (paretoMeasure 1 (3 / 2)) :=
      isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ paretoMeasure 1 (3 / 2)),
      ∃ᶠ n : ℕ in atTop,
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) <
          |∑ i ∈ Finset.range n, (ω i - 3)| := by
  let ρ : Measure ℝ := paretoMeasure 1 (3 / 2)
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i - 3
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).sub_const 3
  have hind : iIndepFun X μ :=
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).comp (fun _ x ↦ x - 3)
      fun _ ↦ measurable_id.sub_const 3
  let K : ℝ := max C 1 + 1
  have hK_pos : 0 < K := by positivity
  let aSeq : ℕ → ℝ := fun n ↦
    Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log (((n + 1 : ℕ) : ℝ))))
  let thresh : ℕ → ℝ := fun n ↦ 3 * K * aSeq n + 3
  have h_pareto_tail : ∀ x : ℝ, 1 ≤ x → ρ.real (Ioi x) = x ^ (-(3 / 2 : ℝ)) := by
    intro x hx1
    have hc := TauCeti.Probability.cdf_paretoMeasure_eq (t := (1 : ℝ)) (r := (3 / 2 : ℝ))
      zero_lt_one (by norm_num) x
    rw [ite_eq_right (not_lt.mpr hx1)] at hc
    have h_compl : ρ.real (Ioi x) = 1 - ρ.real (Iic x) := by
      rw [show Ioi x = (Iic x)ᶜ from compl_Iic.symm, measureReal_compl measurableSet_Iic,
        probReal_univ]
    rw [h_compl, ← cdf_eq_real, hc]
    have hx_pos : 0 < x := by linarith
    rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le]
    ring
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | 3 * K * aSeq n < |X n ω|}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas n))
  have hE_pairwise : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ) := fun i j hij ↦ by
    have hind_ij : IndepFun (X i) (X j) μ := hind.indepFun hij
    rw [indepFun_iff_indepSet_preimage (hX_meas i) (hX_meas j)] at hind_ij
    exact hind_ij {x : ℝ | 3 * K * aSeq i < |x|} {x : ℝ | 3 * K * aSeq j < |x|}
      (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have h_not_summable : ¬ Summable (fun n ↦ μ.real (E n)) := by
    intro hsum
    have h_le : ∀ᶠ n : ℕ in atTop,
        (9 * K + 3) ^ (-(3 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(7 / 8 : ℝ))) ≤ μ.real (E n) := by
      filter_upwards [eventually_ge_atTop 16] with n hn16
      have hn1_ge16 : 16 ≤ n + 1 := by omega
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hll_ge1 : 1 ≤ Real.log (Real.log (((n + 1 : ℕ) : ℝ))) :=
        (one_lt_log_log_of_sixteen_le hn1_ge16).le
      have ha_ge1 : 1 ≤ aSeq n := by
        dsimp only [aSeq]
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by
          have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          nlinarith)
      have h_th_ge1 : 1 ≤ thresh n := by dsimp only [thresh]; nlinarith
      have h_th_le : thresh n ≤ (9 * K + 3) * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) := by
        have h_log_le : Real.log (((n + 1 : ℕ) : ℝ)) ≤
            6 * ((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
          have h1 := Real.log_le_rpow_div (x := ((n + 1 : ℕ) : ℝ)) (ε := (1 / 6 : ℝ))
            hn1_pos.le (by positivity)
          linarith
        have h_ll_le : Real.log (Real.log (((n + 1 : ℕ) : ℝ))) ≤
            Real.log (((n + 1 : ℕ) : ℝ)) := by
          have h_pos_log : 0 < Real.log (((n + 1 : ℕ) : ℝ)) :=
            lt_trans zero_lt_one (Real.lt_log_iff_exp_lt hn1_pos |>.mpr
              ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 16)).trans_le
                (by exact_mod_cast hn1_ge16)))
          linarith [Real.log_le_sub_one_of_pos h_pos_log]
        have h_ll_le6 : Real.log (Real.log (((n + 1 : ℕ) : ℝ))) ≤
            6 * ((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := h_ll_le.trans h_log_le
        have h_a_le : aSeq n ≤ Real.sqrt 6 * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) := by
          dsimp only [aSeq]
          have h_sq_le : ((n + 1 : ℕ) : ℝ) * Real.log (Real.log (((n + 1 : ℕ) : ℝ))) ≤
              6 * (((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ)) ^ 2 := by
            have hrp : (((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ)) ^ 2 =
                ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le,
                ← Real.rpow_one_add' hn1_pos.le (by norm_num)]
              norm_num
            rw [hrp]
            nlinarith [mul_le_mul_of_nonneg_left h_ll_le6 hn1_pos.le]
          calc Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log (((n + 1 : ℕ) : ℝ))))
              ≤ Real.sqrt (6 * (((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt h_sq_le
            _ = Real.sqrt 6 * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        have h_sqrt6_le : Real.sqrt 6 ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hn_rpow_ge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n + 1)) (by norm_num)
        dsimp only [thresh]
        calc 3 * K * aSeq n + 3
            ≤ 3 * K * (Real.sqrt 6 * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ)) + 3 := by gcongr
          _ ≤ 3 * K * (3 * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ)) +
                3 * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) := by
              nlinarith [mul_le_mul_of_nonneg_left h_sqrt6_le (by positivity : 0 ≤ 3 * K)]
          _ = (9 * K + 3) * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ) := by ring
      have h_sub : (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Ioi (thresh n) ⊆ E n := by
        intro ω hω
        rw [Set.mem_preimage, Set.mem_Ioi] at hω
        rw [Set.mem_ofPred_eq]
        dsimp only [thresh, X] at hω ⊢
        exact lt_of_lt_of_le (by linarith) (le_abs_self (ω n - 3))
      have hmap_n : Measure.map (fun ω : ℕ → ℝ ↦ ω n) μ = ρ :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) n
      have h_rho_le : ρ.real (Ioi (thresh n)) ≤ μ.real (E n) := by
        have h_eq_map :
            ρ.real (Ioi (thresh n)) = μ.real ((fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Ioi (thresh n)) := by
          rw [← hmap_n, measureReal_def,
            Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi, measureReal_def]
        rw [h_eq_map]
        exact measureReal_mono h_sub
      have h_tail_eq := h_pareto_tail (thresh n) h_th_ge1
      have h_rpow_ge :
          (9 * K + 3) ^ (-(3 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(7 / 8 : ℝ))) ≤
            (thresh n) ^ (-(3 / 2 : ℝ)) := by
        have h1 : ((9 * K + 3) * ((n + 1 : ℕ) : ℝ) ^ (7 / 12 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
            (thresh n) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h_th_le (by norm_num)
        refine le_trans ?_ h1
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn1_pos.le]
        norm_num
      exact h_rpow_ge.trans (h_tail_eq.symm.trans_le h_rho_le)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_le
    let c₀ : ℝ := (9 * K + 3) ^ (-(3 / 2 : ℝ))
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
    have h_p_sum : Summable (fun n : ℕ ↦ ((n + N₁ + 1 : ℕ) : ℝ) ^ (-(7 / 8 : ℝ))) := by
      have h_le_s : Summable (fun n : ℕ ↦ c₀ * ((n + N₁ + 1 : ℕ) : ℝ) ^ (-(7 / 8 : ℝ))) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun n ↦ hN₁ (n + N₁) (Nat.le_add_left N₁ n)) ((summable_nat_add_iff N₁).mpr hsum)
      simpa only [inv_mul_cancel_left₀ hc₀_pos.ne'] using h_le_s.mul_left c₀⁻¹
    have h_nat_sum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 8 : ℝ))) :=
      (summable_nat_add_iff (N₁ + 1)).mp (h_p_sum.congr fun n ↦ by congr 2)
    have h_inv_sum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (7 / 8 : ℝ))⁻¹) :=
      h_nat_sum.congr fun n ↦ Real.rpow_neg (Nat.cast_nonneg n) (7 / 8)
    have h_lt := Real.summable_nat_rpow_inv.mp h_inv_sum
    norm_num at h_lt
  have hE_limsup : μ (limsup E atTop) = 1 :=
    measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_pairwise h_not_summable
  have hE_limsup_meas : MeasurableSet (limsup E atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas i
  have h_ae_E : ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, ω ∈ E n := by
    have h_ae : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop :=
      ae_iff.mpr ((prob_compl_eq_zero_iff hE_limsup_meas).mpr hE_limsup)
    filter_upwards [h_ae] with ω hω
    simpa only [Filter.mem_limsup_iff_frequently_mem] using hω
  filter_upwards [h_ae_E] with ω hEω
  rw [frequently_atTop]
  intro N₀
  by_contra! h_all_le
  obtain ⟨n, hn, hEn⟩ := frequently_atTop.mp hEω (max N₀ 16)
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 16).trans hn
  have hSn : |∑ i ∈ Finset.range n, X i ω| ≤
      C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := h_all_le n hnN₀
  have hSn1 : |∑ i ∈ Finset.range (n + 1), X i ω| ≤
      C * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log (((n + 1 : ℕ) : ℝ)))) :=
    h_all_le (n + 1) (by omega)
  have hC_le_K : C ≤ K := by dsimp only [K]; linarith [le_max_left C 1]
  have h_an_le : Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ aSeq n :=
    monotone_lilScale (Nat.le_succ n)
  have h_Xn_gt : 3 * K * aSeq n < |X n ω| := hEn
  have h_tri : |X n ω| ≤
      |∑ i ∈ Finset.range (n + 1), X i ω| + |∑ i ∈ Finset.range n, X i ω| := by
    have hdiff : X n ω =
        ∑ i ∈ Finset.range (n + 1), X i ω - ∑ i ∈ Finset.range n, X i ω := by
      rw [Finset.sum_range_succ]; ring
    rw [hdiff]; exact abs_sub _ _
  have ha_nn : 0 ≤ aSeq n := Real.sqrt_nonneg _
  have h_sum_ub :
      |∑ i ∈ Finset.range (n + 1), X i ω| + |∑ i ∈ Finset.range n, X i ω| ≤ 2 * K * aSeq n := by
    have h1 : |∑ i ∈ Finset.range (n + 1), X i ω| ≤ K * aSeq n :=
      hSn1.trans (mul_le_mul_of_nonneg_right hC_le_K (Real.sqrt_nonneg _))
    have h2 : |∑ i ∈ Finset.range n, X i ω| ≤ K * aSeq n := by
      calc |∑ i ∈ Finset.range n, X i ω|
          ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := hSn
        _ ≤ K * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hC_le_K (Real.sqrt_nonneg _)
        _ ≤ K * aSeq n := mul_le_mul_of_nonneg_left h_an_le hK_pos.le
    linarith
  have h_lt : 3 * K * aSeq n < 2 * K * aSeq n := h_Xn_gt.trans_le (h_tri.trans h_sum_ub)
  nlinarith [mul_nonneg hK_pos.le ha_nn]

/-- **Infinite-variance sharpness witness (`L¹ \ L²`)**: there exists a `[Nontrivial]` probability
space carrying mutually independent and identically distributed centered integrable coordinates
`(X i)` (from `Pareto(1, 3 / 2)`) with `MemLp (X 0) 1 μ` and `¬ MemLp (X 0) 2 μ` such that for
every `C : ℝ`, almost surely `|∑ i < n, X i ω| > C * √(n * log (log n))` infinitely often. -/
theorem exists_nontrivial_hartman_wintner_infinite_variance_sharpness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ) (_ : Nontrivial Ω),
      iIndepFun X μ ∧ (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧ (∀ i, Measurable (X i)) ∧
        MemLp (X 0) 1 μ ∧ ¬ MemLp (X 0) 2 μ ∧ (∫ ω, X 0 ω ∂μ = 0) ∧
        (∀ C : ℝ, ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
          C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) <
            |∑ i ∈ Finset.range n, X i ω|) := by
  let ρ : Measure ℝ := paretoMeasure 1 (3 / 2)
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let Y0 : (ℕ → ℝ) → ℝ := fun ω ↦ ω 0
  have hY0_meas : Measurable Y0 := measurable_pi_apply 0
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i - 3
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).sub_const 3
  have hind : iIndepFun X μ :=
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).comp (fun _ x ↦ x - 3)
      fun _ ↦ measurable_id.sub_const 3
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    (Measure.identDistrib_eval_infinitePi ρ i 0).comp (measurable_id.sub_const 3)
  have hev0 : MeasurePreserving Y0 μ ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) 0
  have hmap0 : Measure.map Y0 μ = ρ := hev0.map_eq
  have h_pareto_int : Integrable id ρ :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by norm_num)).mpr
      (by norm_num)
  have h_pareto_mean : ∫ x : ℝ, x ∂ρ = 3 := by
    have h := TauCeti.Probability.integral_id_paretoMeasure zero_lt_one
      (by norm_num : (1 : ℝ) < 3 / 2)
    norm_num at h
    exact h
  have h_pareto_not_L2 : ¬ MemLp (fun x : ℝ ↦ x) 2 ρ := by
    intro h2
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) ρ := h2.integrable_sq
    rw [TauCeti.Probability.integrable_sq_paretoMeasure_iff zero_lt_one (by norm_num)] at hsq
    norm_num at hsq
  have hY0_Lp1 : MemLp Y0 1 μ :=
    (memLp_one_iff_integrable.mpr h_pareto_int).comp_measurePreserving hev0
  have hLp1 : MemLp (X 0) 1 μ := hY0_Lp1.sub (memLp_const 3)
  have hnotL2 : ¬ MemLp (X 0) 2 μ := by
    intro h2
    have h2' : MemLp Y0 2 μ := by
      have heq : Y0 = fun ω ↦ X 0 ω + 3 := by ext ω; simp [Y0, X]
      rw [heq]; exact h2.add (memLp_const 3)
    have h2_rho : MemLp (fun x : ℝ ↦ x) 2 ρ := by
      change MemLp id 2 ρ
      rw [← hmap0, memLp_map_measure_iff aestronglyMeasurable_id hY0_meas.aemeasurable]
      exact h2'
    exact h_pareto_not_L2 h2_rho
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := by
    have h_ev0 : ∫ ω, Y0 ω ∂μ = 3 := by
      change ∫ ω, id (Y0 ω) ∂μ = 3
      rw [← integral_map hY0_meas.aemeasurable measurable_id.aestronglyMeasurable, hmap0]
      exact h_pareto_mean
    have h_int0 : Integrable Y0 μ := memLp_one_iff_integrable.mp hY0_Lp1
    change ∫ ω, (Y0 ω - 3) ∂μ = 0
    rw [integral_sub h_int0 (integrable_const _), h_ev0]
    simp
  exact ⟨ℕ → ℝ, inferInstance, μ, inferInstance, X, inferInstance, hind, hident, hX_meas,
    hLp1, hnotL2, hmean0, ae_frequently_abs_sum_range_pareto_three_halves_gt⟩

end Witnesses

end ProbabilityTheory
