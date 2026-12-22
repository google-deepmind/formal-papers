module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Left-Line Nonvanishing, Horizontal Bounds, and Conditional RH Chebyshev Bound

This module establishes the left-line (`Re s = -1`) analytic estimates for `riemannZeta` and
`logDeriv riemannZeta`, extends the horizontal-line avoidance and `logDeriv riemannZeta` bound
uniformly to `σ ∈ [-1, 3]`, and proves the conditional Riemann Hypothesis bound
`|Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2` for `x ≥ 2`.

## Main declarations

- `RiemannZeta.riemannZeta_neg_one_add_mul_I_ne_zero`: nonvanishing of `riemannZeta` along the
  vertical line `Re s = -1`.
- `RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_one_to_neg_half_le`: uniform
  `O(log (|t| + 2))` upper bound on `‖logDeriv riemannZeta (σ + t * I)‖` for `-1 ≤ σ ≤ -1 / 2`.
- `RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_one_le`: `O(log (|t| + 2))` upper bound on
  `‖logDeriv riemannZeta (-1 + t * I)‖`.
- `RiemannZeta.exists_good_height_and_logDeriv_bound_neg_one`: pigeonhole heights `T' ∈ [T, T + 1]`
  avoiding all zero ordinates with uniform `O((log T)^2)` bounds on `logDeriv riemannZeta`
  across `σ ∈ [-1, 3]`.
- `Chebyshev.exists_abs_psi_sub_self_le_mul_sqrt_log_sq_of_riemannHypothesis`: conditional bound
  `|Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2` for all `x ≥ 2` assuming
  `RiemannHypothesis`.

## References

* William Banks, *The Generalized Riemann Hypothesis from zeros of the zeta function*,
  arXiv:2303.09510 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Set Finset Metric

namespace RiemannZeta

/-- The Riemann zeta function does not vanish on the vertical line `Re s = -1`. -/
theorem riemannZeta_neg_one_add_mul_I_ne_zero (t : ℝ) :
    riemannZeta (-1 + (t : ℂ) * I) ≠ 0 := by
  set w : ℂ := 2 - (t : ℂ) * I
  have hw_re : w.re = 2 := by simp [w]
  have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [hw_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne1 : w ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [hw_re, one_re] at hre
    norm_num at hre
  have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
  rw [show 1 - w = -1 + (t : ℂ) * I by simp only [w]; ring] at hfe
  rw [hfe]
  have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpow : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((π : ℂ) * w / 2) ≠ 0 := by
    intro h0
    rw [Complex.cos_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw_eq : w = 2 * (k : ℂ) + 1 := by
      have h1 : (π : ℂ) * w = (π : ℂ) * (2 * (k : ℂ) + 1) := by
        linear_combination 2 * hk
      exact mul_left_cancel₀ hpi h1
    have hre := congrArg Complex.re hw_eq
    simp only [hw_re, add_re, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero,
      sub_zero, one_re] at hre
    have hre_int : ((2 * k + 1 : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by
      push_cast; exact hre.symm
    have hk_int : 2 * k + 1 = 2 := Int.cast_injective hre_int
    omega
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓw) hcos) hζw

/-- Uniform logarithmic derivative bound on the vertical strip `-1 ≤ σ ≤ -1 / 2`:
`‖logDeriv riemannZeta (σ + t * I)‖ ≤ C * Real.log (|t| + 2)`. -/
theorem exists_norm_logDeriv_riemannZeta_neg_one_to_neg_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ t : ℝ), -1 ≤ σ → σ ≤ -1 / 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ + 2 * C₂ + 1 / Real.log 2, by positivity, fun σ t hσ_lo hσ_hi ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsc : s - c = ((σ - 2 : ℝ) : ℂ) := by simp only [s, c]; push_cast; ring
    rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs1 : s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [hs_re, one_re] at hre
    linarith
  have hζs : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) (by linarith)
  have h1 := hpf t s hs_ball hs1 hζs
  have h2 : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have hre : |(s - 1).re| = 1 - σ := by
      rw [sub_re, hs_re, one_re, abs_of_neg (by linarith)]
      ring
    calc (1 : ℝ) ≤ 1 - σ := by linarith
      _ = |(s - 1).re| := hre.symm
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
  have h3 : ‖∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤
      2 * C₂ * Real.log (|t| + 2) := by
    calc ‖∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, ‖(zetaZeroOrder ρ : ℂ) / (s - ρ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, 2 * (zetaZeroOrder ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have hζ₁ : riemannZeta₁ ρ = 0 := (mem_zetaZerosInClosedBall.mp hρ).2
            have hdist : (1 / 2 : ℝ) ≤ ‖s - ρ‖ := by
              have hre_le : |(s - ρ).re| ≤ ‖s - ρ‖ := Complex.abs_re_le_norm _
              rw [sub_re, hs_re] at hre_le
              rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁
                with hle | ⟨hgt, _⟩
              · have : (1 / 2 : ℝ) ≤ |σ - ρ.re| := by
                  rw [abs_of_nonneg (by linarith)]; linarith
                linarith
              · have : (1 / 2 : ℝ) ≤ |σ - ρ.re| := by
                  rw [abs_of_neg (by linarith)]; linarith
                linarith
            rw [norm_div, Complex.norm_natCast]
            calc (zetaZeroOrder ρ : ℝ) / ‖s - ρ‖ ≤ (zetaZeroOrder ρ : ℝ) / (1 / 2) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
              _ = 2 * (zetaZeroOrder ρ : ℝ) := by ring
      _ = 2 * ((∑ ρ ∈ zetaZerosInClosedBall c 4, zetaZeroOrder ρ : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ 2 * (C₂ * Real.log (|t| + 2)) := by gcongr; exact hcnt t
      _ = 2 * C₂ * Real.log (|t| + 2) := by ring
  have hlog_ge : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (|t| + 2) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  have htri : logDeriv riemannZeta s =
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)) -
      (s - 1)⁻¹ +
      ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ) := by ring
  rw [htri]
  have hna := norm_add_le
    ((logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹)
    (∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ))
  have hns := norm_sub_le
    (logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (s - ρ))
    (s - 1)⁻¹
  linarith

/-- Bound on `logDeriv riemannZeta` along the vertical line `Re s = -1`: there exists `C > 0`
such that `‖logDeriv riemannZeta (-1 + t * I)‖ ≤ C * Real.log (|t| + 2)` for all `t : ℝ`. -/
theorem exists_norm_logDeriv_riemannZeta_neg_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖logDeriv riemannZeta (-1 + (t : ℂ) * I)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_logDeriv_riemannZeta_neg_one_to_neg_half_le
  refine ⟨C, hC, fun t ↦ ?_⟩
  have h := hbd (-1) t le_rfl (by norm_num)
  simpa using h

/-- Horizontal line avoidance and `logDeriv` bound uniformly on `-1 ≤ σ ≤ 3`: for every
`T ≥ 2`, there exists `T' ∈ [T, T + 1]` avoiding all zero ordinates `|ρ.im|` with
`‖logDeriv riemannZeta (σ ± T' * I)‖ ≤ C * (Real.log T) ^ 2` for all `σ ∈ [-1, 3]`. -/
theorem exists_good_height_and_logDeriv_bound_neg_one :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') ∧
        ∀ σ : ℝ, -1 ≤ σ → σ ≤ 3 →
          ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2 ∧
          ‖logDeriv riemannZeta ((σ : ℂ) - (T' : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨C₀, hC₀, hgood⟩ := exists_good_height_and_logDeriv_bound
  obtain ⟨C₁, hC₁, hleft⟩ := exists_norm_logDeriv_riemannZeta_neg_one_to_neg_half_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max C₀ (3 * C₁ / Real.log 2), by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor⟩ := hgood T hT
  refine ⟨T', hT'lo, hT'hi, hno_zero, fun σ hσ_lo hσ_hi ↦ ?_⟩
  rcases le_or_gt (-1 / 2 : ℝ) σ with hge | hlt
  · obtain ⟨h1, h2⟩ := hhor σ hge hσ_hi
    have hle : C₀ * (Real.log T) ^ 2 ≤ max C₀ (3 * C₁ / Real.log 2) * (Real.log T) ^ 2 := by
      gcongr; exact le_max_left _ _
    exact ⟨h1.trans hle, h2.trans hle⟩
  · have hT'_pos : 0 < T' := by linarith
    have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT
    have hT3 : T' + 2 ≤ T ^ 3 := by
      have hT2 : 4 ≤ T ^ 2 := by nlinarith
      have : T ^ 3 = T * T ^ 2 := by ring
      nlinarith
    have hlog_y : Real.log (T' + 2) ≤ 3 * Real.log T := by
      calc Real.log (T' + 2) ≤ Real.log (T ^ 3) := Real.log_le_log (by positivity) hT3
        _ = 3 * Real.log T := by rw [Real.log_pow]; ring
    have h1_le : (1 : ℝ) ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr hlogT
    have hlog_sq : Real.log T ≤ (1 / Real.log 2) * (Real.log T) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1_le hlogT_pos.le
      calc Real.log T = 1 * Real.log T := (one_mul _).symm
        _ ≤ Real.log T / Real.log 2 * Real.log T := hmul
        _ = (1 / Real.log 2) * (Real.log T) ^ 2 := by ring
    have hbound : ∀ y : ℝ, |y| = T' →
        ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
          max C₀ (3 * C₁ / Real.log 2) * (Real.log T) ^ 2 := by
      intro y hy
      have hbd := hleft σ y hσ_lo hlt.le
      rw [hy] at hbd
      calc ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖
          ≤ C₁ * Real.log (T' + 2) := hbd
        _ ≤ C₁ * (3 * Real.log T) := by gcongr
        _ ≤ C₁ * (3 * ((1 / Real.log 2) * (Real.log T) ^ 2)) := by gcongr
        _ = (3 * C₁ / Real.log 2) * (Real.log T) ^ 2 := by ring
        _ ≤ max C₀ (3 * C₁ / Real.log 2) * (Real.log T) ^ 2 := by
            gcongr; exact le_max_right _ _
    refine ⟨hbound T' (abs_of_pos hT'_pos), ?_⟩
    rw [show (σ : ℂ) - (T' : ℂ) * I = (σ : ℂ) + ((-T' : ℝ) : ℂ) * I by push_cast; ring]
    exact hbound (-T') (by rw [abs_neg, abs_of_pos hT'_pos])

end RiemannZeta

namespace Chebyshev

/-- `Chebyshev.psi` is invariant under replacing `u` by `⌊u⌋₊ + 1 / 2`. -/
private lemma psi_floor_add_half_eq (u : ℝ) :
    Chebyshev.psi ((Nat.floor u : ℝ) + 1 / 2) = Chebyshev.psi u := by
  have hfl : Nat.floor ((Nat.floor u : ℝ) + 1 / 2) = Nat.floor u := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_psi_coe_floor u, hfl]

/-- Under `RiemannHypothesis`, every zero `ρ ∈ RiemannZeta.zetaZerosInBox 0 T'` lies on
`Re ρ = 1 / 2`. -/
private lemma re_eq_half_of_mem_zetaZerosInBox (hRH : RiemannHypothesis) {T' : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 T') : ρ.re = 1 / 2 := by
  have hζ : riemannZeta ρ = 0 := (RiemannZeta.mem_zetaZerosInBox.mp hρ).1
  obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  have htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
  exact hRH ρ hζ htriv hne1

/-- Partition upper bound for a nonnegative sum over `RiemannZeta.zetaZerosInBox 0 T'` into
`|ρ.im| ≤ 1` and unit strips `k < |ρ.im| ≤ k + 1` for `1 ≤ k < m` when `T' ≤ m`. -/
private lemma sum_zetaZerosInBox_le_add_sum_Ico {m : ℕ} {T' : ℝ} (hT'm : T' ≤ (m : ℝ))
    {f : ℂ → ℝ} (hf : ∀ ρ : ℂ, 0 ≤ f ρ) :
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', f ρ ≤
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1, f ρ) +
        ∑ k ∈ Finset.Ico 1 m,
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \
              RiemannZeta.zetaZerosInBox 0 (k : ℝ),
            f ρ := by
  let S₀ : Finset ℂ := RiemannZeta.zetaZerosInBox 0 1
  let S : ℕ → Finset ℂ := fun k ↦
    RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ)
  have hcov : RiemannZeta.zetaZerosInBox 0 T' ⊆
      S₀ ∪ (Finset.Ico 1 m).biUnion S := by
    intro ρ hρ
    obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases him1 : |ρ.im| ≤ 1
    · left
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him1⟩
    · push Not at him1
      right
      set k : ℕ := Nat.ceil |ρ.im| - 1
      have hceil_ge2 : 2 ≤ Nat.ceil |ρ.im| := by
        by_contra hlt
        push Not at hlt
        have h1 : Nat.ceil |ρ.im| ≤ 1 := by omega
        have hle1 : |ρ.im| ≤ (1 : ℕ) := Nat.ceil_le.mp h1
        norm_num at hle1
        linarith
      have hceil_le_m : Nat.ceil |ρ.im| ≤ m :=
        Nat.ceil_le.mpr (him.trans hT'm)
      have hk_mem : k ∈ Finset.Ico 1 m := by
        rw [Finset.mem_Ico]
        omega
      have hk_lt : (k : ℝ) < |ρ.im| := by
        have hlt_ceil : k < Nat.ceil |ρ.im| := by omega
        exact Nat.lt_ceil.mp hlt_ceil
      have hle_k1 : |ρ.im| ≤ (k : ℝ) + 1 := by
        have hle := Nat.le_ceil |ρ.im|
        have hcast : (Nat.ceil |ρ.im| : ℝ) = (k : ℝ) + 1 := by
          have : Nat.ceil |ρ.im| = k + 1 := by omega
          rw [this]; push_cast; rfl
        linarith
      refine ⟨k, hk_mem, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle_k1⟩
      · intro hmem
        have him_k := (RiemannZeta.mem_zetaZerosInBox.mp hmem).2.2.2
        linarith
  have hdisj₀ : Disjoint S₀ ((Finset.Ico 1 m).biUnion S) := by
    rw [Finset.disjoint_left]
    intro ρ hρ₀ hρU
    rw [Finset.mem_biUnion] at hρU
    rcases hρU with ⟨k, hk, hρk⟩
    have hm0 := (RiemannZeta.mem_zetaZerosInBox.mp hρ₀).2.2.2
    rw [Finset.mem_sdiff] at hρk
    rw [Finset.mem_Ico] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hmem := RiemannZeta.mem_zetaZerosInBox.mp hρk.1
    exact hρk.2 (RiemannZeta.mem_zetaZerosInBox.mpr
      ⟨hmem.1, hmem.2.1, hmem.2.2.1, hm0.trans hk1⟩)
  have hdisjS : (Finset.Ico 1 m : Set ℕ).PairwiseDisjoint S := by
    intro k₁ _ k₂ _ hne
    change Disjoint (S k₁) (S k₂)
    rw [Finset.disjoint_left]
    intro ρ hρ₁ hρ₂
    rw [Finset.mem_sdiff] at hρ₁ hρ₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have h1 := (RiemannZeta.mem_zetaZerosInBox.mp hρ₁.1).2.2.2
      have h2 := RiemannZeta.mem_zetaZerosInBox.mp hρ₂.1
      exact hρ₂.2 (RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨h2.1, h2.2.1, h2.2.2.1, h1.trans hk12⟩)
    · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have h2 := (RiemannZeta.mem_zetaZerosInBox.mp hρ₂.1).2.2.2
      have h1 := RiemannZeta.mem_zetaZerosInBox.mp hρ₁.1
      exact hρ₁.2 (RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨h1.1, h1.2.1, h1.2.2.1, h2.trans hk21⟩)
  calc ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', f ρ
      ≤ ∑ ρ ∈ S₀ ∪ (Finset.Ico 1 m).biUnion S, f ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun ρ _ _ ↦ hf ρ)
    _ = (∑ ρ ∈ S₀, f ρ) + ∑ k ∈ Finset.Ico 1 m, ∑ ρ ∈ S k, f ρ := by
        rw [Finset.sum_union hdisj₀, Finset.sum_biUnion hdisjS]

/-- Bound on `∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖` under `RiemannHypothesis`
when `T' ≤ m` and `4 ≤ m`. -/
private lemma sum_zetaZeroOrder_div_norm_le (hRH : RiemannHypothesis) {m : ℕ} (hm : 4 ≤ m)
    {T' C_u : ℝ} (hT'm : T' ≤ (m : ℝ))
    (hunit : ∀ T : ℝ, 0 ≤ T →
      ((RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T : ℕ) : ℝ) ≤
        C_u * Real.log (T + 2))
    (hC_u : 0 < C_u) :
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      2 * (RiemannZeta.zetaZeroCount 0 1 : ℝ) +
        2 * C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ)) := by
  let f : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
  let S₀ : Finset ℂ := RiemannZeta.zetaZerosInBox 0 1
  let S : ℕ → Finset ℂ := fun k ↦
    RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ)
  have hsum_le : ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', f ρ ≤
      (∑ ρ ∈ S₀, f ρ) + ∑ k ∈ Finset.Ico 1 m, ∑ ρ ∈ S k, f ρ :=
    sum_zetaZerosInBox_le_add_sum_Ico hT'm (fun ρ ↦ by dsimp only [f]; positivity)
  have hS₀_bd : ∑ ρ ∈ S₀, f ρ ≤ 2 * (RiemannZeta.zetaZeroCount 0 1 : ℝ) := by
    have hpt : ∀ ρ ∈ S₀, f ρ ≤ 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
      intro ρ hρ
      have hre : ρ.re = 1 / 2 := re_eq_half_of_mem_zetaZerosInBox hRH hρ
      have hnorm : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
        have h := Complex.abs_re_le_norm ρ
        rw [hre, abs_of_pos (by norm_num)] at h
        exact h
      dsimp only [f]
      calc (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
          ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 / 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hnorm
        _ = 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by ring
    have hsum_nat : ∑ ρ ∈ S₀, (RiemannZeta.zetaZeroOrder ρ : ℝ) =
        (RiemannZeta.zetaZeroCount 0 1 : ℝ) :=
      (Nat.cast_sum S₀ RiemannZeta.zetaZeroOrder).symm
    calc ∑ ρ ∈ S₀, f ρ
        ≤ ∑ ρ ∈ S₀, 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * ∑ ρ ∈ S₀, (RiemannZeta.zetaZeroOrder ρ : ℝ) := (Finset.mul_sum ..).symm
      _ = 2 * (RiemannZeta.zetaZeroCount 0 1 : ℝ) := by rw [hsum_nat]
  have hSk_bd : ∀ k ∈ Finset.Ico 1 m,
      ∑ ρ ∈ S k, f ρ ≤ C_u * Real.log ((m : ℝ) + 1) * (1 / (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hpt : ∀ ρ ∈ S k, f ρ ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) / (k : ℝ) := by
      intro ρ hρ
      rw [Finset.mem_sdiff] at hρ
      obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1
      have hlt_im : (k : ℝ) < |ρ.im| := by
        by_contra hle
        push Not at hle
        exact hρ.2 (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
      have hnorm : (k : ℝ) ≤ ‖ρ‖ := hlt_im.le.trans (Complex.abs_im_le_norm ρ)
      dsimp only [f]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos hnorm
    have hsub : RiemannZeta.zetaZerosInBox 0 (k : ℝ) ⊆
        RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) := by
      intro ρ hρ
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hdiff : ((∑ ρ ∈ S k, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) =
        ((RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) -
          RiemannZeta.zetaZeroCount 0 (k : ℝ) : ℕ) : ℝ) := by
      have hadd := Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsub
      have hadd' : ∑ ρ ∈ S k, RiemannZeta.zetaZeroOrder ρ +
          RiemannZeta.zetaZeroCount 0 (k : ℝ) =
          RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) := hadd
      have hnat : ∑ ρ ∈ S k, RiemannZeta.zetaZeroOrder ρ =
          RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) -
          RiemannZeta.zetaZeroCount 0 (k : ℝ) := by omega
      exact_mod_cast hnat
    have hu := hunit (k : ℝ) (Nat.cast_nonneg k)
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ Real.log ((m : ℝ) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk.2
      linarith
    calc ∑ ρ ∈ S k, f ρ
        ≤ ∑ ρ ∈ S k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / (k : ℝ) := Finset.sum_le_sum hpt
      _ = ((∑ ρ ∈ S k, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) / (k : ℝ) := by
            rw [← Finset.sum_div, Nat.cast_sum]
      _ = ((RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) -
            RiemannZeta.zetaZeroCount 0 (k : ℝ) : ℕ) : ℝ) / (k : ℝ) := by rw [hdiff]
      _ ≤ (C_u * Real.log ((k : ℝ) + 2)) / (k : ℝ) := by gcongr
      _ ≤ (C_u * Real.log ((m : ℝ) + 1)) / (k : ℝ) := by gcongr
      _ = C_u * Real.log ((m : ℝ) + 1) * (1 / (k : ℝ)) := by ring
  have hharm : ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    have hsub : Finset.Ico 1 m ⊆ Finset.Icc 1 m := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    calc ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = (harmonic m : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [one_div]
      _ ≤ 1 + Real.log (m : ℝ) := harmonic_le_one_add_log m
  have hlog_m1_nn : 0 ≤ Real.log ((m : ℝ) + 1) := by
    refine Real.log_nonneg ?_; linarith
  have hband_bd : ∑ k ∈ Finset.Ico 1 m, ∑ ρ ∈ S k, f ρ ≤
      2 * C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ)) := by
    calc ∑ k ∈ Finset.Ico 1 m, ∑ ρ ∈ S k, f ρ
        ≤ ∑ k ∈ Finset.Ico 1 m, C_u * Real.log ((m : ℝ) + 1) * (1 / (k : ℝ)) :=
          Finset.sum_le_sum hSk_bd
      _ = C_u * Real.log ((m : ℝ) + 1) * ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (k : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ)) := by gcongr
      _ ≤ 2 * C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ)) := by
          have hnn : 0 ≤ C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ)) := by
            have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
            positivity
          linarith
  linarith

/-- Bound on the truncated explicit-formula zero sum at `x₁` under `RiemannHypothesis`
when `4 ≤ x`, `4 ≤ m ≤ x`, `0 < x₁ ≤ 4 * x`, and `T' ≤ m`. -/
private lemma norm_sum_zetaZerosInBox_cpow_div_le (hRH : RiemannHypothesis) {m : ℕ}
    {x x₁ T' C_u : ℝ} (hx4 : 4 ≤ x) (hm4 : 4 ≤ m) (hm_le_x : (m : ℝ) ≤ x)
    (hx₁_pos : 0 < x₁) (hx₁_le_4x : x₁ ≤ 4 * x) (hT'_le_m : T' ≤ (m : ℝ)) (hC_u : 0 < C_u)
    (hunit : ∀ T : ℝ, 0 ≤ T →
      ((RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T : ℕ) : ℝ) ≤
        C_u * Real.log (T + 2)) :
    ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
      (4 * (RiemannZeta.zetaZeroCount 0 1 : ℝ) + 16 * C_u) *
        Real.sqrt x * (Real.log x) ^ 2 := by
  set N₁ : ℝ := (RiemannZeta.zetaZeroCount 0 1 : ℝ)
  have hx_pos : 0 < x := by linarith
  have hlog4_gt1 : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogx_ge1 : 1 ≤ Real.log x :=
    hlog4_gt1.le.trans (Real.log_le_log (by norm_num) hx4)
  have hlog2_le_x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hsqrt_x₁ : Real.sqrt x₁ ≤ 2 * Real.sqrt x := by
    calc Real.sqrt x₁ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hx₁_le_4x
      _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = 2 * Real.sqrt x := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hZ_sum := sum_zetaZeroOrder_div_norm_le hRH hm4 hT'_le_m hunit hC_u
  have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log x := by
    have hm1_2x : (m : ℝ) + 1 ≤ 2 * x := by
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith
    calc Real.log ((m : ℝ) + 1) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hm1_2x
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
      _ ≤ 2 * Real.log x := by linarith
  have h1_log_m : 1 + Real.log (m : ℝ) ≤ 2 * Real.log x := by
    have hm_le : Real.log (m : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le_x
    linarith
  have hsum_inv_bd :
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        (2 * N₁ + 8 * C_u) * (Real.log x) ^ 2 := by
    have h1_sq : (1 : ℝ) ≤ (Real.log x) ^ 2 := one_le_pow₀ hlogx_ge1
    have hprod : 2 * C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ)) ≤
        8 * C_u * (Real.log x) ^ 2 := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have h1_nn : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h2_nn : 0 ≤ 1 + Real.log (m : ℝ) := by
        have := Real.log_nonneg hm_r; linarith
      calc 2 * C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ))
          ≤ 2 * C_u * (2 * Real.log x) * (2 * Real.log x) := by gcongr
        _ = 8 * C_u * (Real.log x) ^ 2 := by ring
    have hN₁_nn : 0 ≤ 2 * N₁ := by dsimp only [N₁]; positivity
    have hN₁_bd : 2 * N₁ ≤ 2 * N₁ * (Real.log x) ^ 2 :=
      le_mul_of_one_le_right hN₁_nn h1_sq
    calc ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
        ≤ 2 * N₁ + 2 * C_u * Real.log ((m : ℝ) + 1) * (1 + Real.log (m : ℝ)) := hZ_sum
      _ ≤ 2 * N₁ * (Real.log x) ^ 2 + 8 * C_u * (Real.log x) ^ 2 :=
            add_le_add hN₁_bd hprod
      _ = (2 * N₁ + 8 * C_u) * (Real.log x) ^ 2 := by ring
  have hterm : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ =
        Real.sqrt x₁ * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := by
    intro ρ hρ
    have hre : ρ.re = 1 / 2 := re_eq_half_of_mem_zetaZerosInBox hRH hρ
    rw [norm_div, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos, hre, ← Real.sqrt_eq_rpow]
    ring
  have hsum_eq :
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ =
        Real.sqrt x₁ *
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  calc ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
    _ = Real.sqrt x₁ *
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
        hsum_eq
    _ ≤ (2 * Real.sqrt x) * ((2 * N₁ + 8 * C_u) * (Real.log x) ^ 2) := by gcongr
    _ = (4 * N₁ + 16 * C_u) * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Conditional `O(√x (log x)²)` bound on `|Chebyshev.psi x - x|` for `x ≥ 4` via the
truncated explicit formula and `RiemannHypothesis`. -/
private lemma exists_abs_psi_sub_self_le_of_four_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x →
      |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_u, hC_u, hunit⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  set N₁ : ℝ := (RiemannZeta.zetaZeroCount 0 1 : ℝ)
  set C_large : ℝ := 8 * C_exp + 4 * N₁ + 16 * C_u + 1
  refine ⟨C_large, by positivity, fun x hx4 ↦ ?_⟩
  set m : ℕ := Nat.floor x
  have hm4 : 4 ≤ m := Nat.le_floor (by exact_mod_cast hx4)
  have hm_ge2 : 2 ≤ m := by omega
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  set T : ℝ := (m : ℝ) - 1
  have hT_ge2 : 2 ≤ T := by
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    dsimp only [T]; linarith
  have hT1_le_m : T + 1 ≤ (m : ℝ) := by dsimp only [T]; linarith
  obtain ⟨T', _, hT'_hi, hform⟩ := hexp T hT_ge2
  have hform_m := hform m hm_ge2 hT1_le_m
  dsimp only at hform_m
  set x₁ : ℝ := (m : ℝ) + 1 / 2
  have hx₁_pos : 0 < x₁ := by
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    dsimp only [x₁]; linarith
  have hx_pos : 0 < x := by linarith
  have hlog4_gt1 : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogx_ge1 : 1 ≤ Real.log x :=
    hlog4_gt1.le.trans (Real.log_le_log (by norm_num) hx4)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog2_le_x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt x := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : Real.sqrt 4 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx4
    linarith
  have hx₁_le_2x : x₁ ≤ 2 * x := by
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    dsimp only [x₁]; linarith
  have hx₁_le_4x : x₁ ≤ 4 * x := by linarith
  have hlog_x₁ : Real.log x₁ ≤ 2 * Real.log x := by
    calc Real.log x₁ ≤ Real.log (2 * x) := Real.log_le_log hx₁_pos hx₁_le_2x
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
      _ ≤ 2 * Real.log x := by linarith
  have hlog_x₁_nn : 0 ≤ Real.log x₁ := Real.log_nonneg (by
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    dsimp only [x₁]; linarith)
  have hx₁_div_T : x₁ / T ≤ 3 / 2 := by
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hT_pos : 0 < T := by linarith
    rw [div_le_iff₀ hT_pos]
    dsimp only [x₁, T]
    linarith
  have hT'_le_m : T' ≤ (m : ℝ) := by dsimp only [T] at hT'_hi; linarith
  set Z : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ
  have hZ_norm : ‖Z‖ ≤ (4 * N₁ + 16 * C_u) * Real.sqrt x * (Real.log x) ^ 2 :=
    norm_sum_zetaZerosInBox_cpow_div_le hRH hx4 hm4 hm_le_x hx₁_pos hx₁_le_4x hT'_le_m hC_u hunit
  have hper1 : x₁ * (Real.log x₁) ^ 2 / T ≤ 6 * Real.sqrt x * (Real.log x) ^ 2 := by
    have hT_pos : 0 < T := by linarith only [hT_ge2]
    calc x₁ * (Real.log x₁) ^ 2 / T = (x₁ / T) * (Real.log x₁) ^ 2 := by ring
      _ ≤ (3 / 2) * (2 * Real.log x) ^ 2 := by gcongr
      _ = 6 * (Real.log x) ^ 2 := by ring
      _ ≤ 6 * (Real.sqrt x * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hsqrt_ge1)
              (by norm_num)
      _ = 6 * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hper2 : Real.log x₁ ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : Real.log x ≤ (Real.log x) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right hlogx_pos.le hlogx_ge1
    calc Real.log x₁ ≤ 2 * Real.log x := hlog_x₁
      _ ≤ 2 * (Real.log x) ^ 2 := by linarith only [h1]
      _ ≤ 2 * (Real.sqrt x * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hsqrt_ge1)
              (by norm_num)
      _ = 2 * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hform' : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ ≤
      8 * C_exp * Real.sqrt x * (Real.log x) ^ 2 := by
    calc ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖
        ≤ C_exp * (x₁ * (Real.log x₁) ^ 2 / T + Real.log x₁) := hform_m
      _ ≤ C_exp * (6 * Real.sqrt x * (Real.log x) ^ 2 + 2 * Real.sqrt x * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hper1 hper2) hC_exp.le
      _ = 8 * C_exp * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hpsi_x₁ : |Chebyshev.psi x₁ - x₁| ≤
      (8 * C_exp + 4 * N₁ + 16 * C_u) * Real.sqrt x * (Real.log x) ^ 2 := by
    have hnorm_eq : |Chebyshev.psi x₁ - x₁| = ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ ≤
        ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ + ‖Z‖ := by
      have h := norm_sub_le ((Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z) Z
      rwa [add_sub_cancel_right] at h
    linarith only [hnorm_eq, htri, hform', hZ_norm]
  have hx₁_sub : |x₁ - x| ≤ 1 * Real.sqrt x * (Real.log x) ^ 2 := by
    have habs : |x₁ - x| ≤ 1 := by
      dsimp only [x₁]
      exact abs_le.mpr ⟨by linarith only [hx_lt_m1], by linarith only [hm_le_x]⟩
    have h1_prod : (1 : ℝ) ≤ Real.sqrt x * (Real.log x) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hsqrt_ge1 (one_le_pow₀ hlogx_ge1)
    linarith only [habs, h1_prod]
  have htri : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x₁ - x₁| + |x₁ - x| := by
    rw [← psi_floor_add_half_eq x]
    have hid : Chebyshev.psi x₁ - x = (Chebyshev.psi x₁ - x₁) + (x₁ - x) := by ring
    rw [hid]
    exact abs_add_le _ _
  calc |Chebyshev.psi x - x|
      ≤ (8 * C_exp + 4 * N₁ + 16 * C_u + 1) * Real.sqrt x * (Real.log x) ^ 2 := by
        linarith only [htri, hpsi_x₁, hx₁_sub]
    _ = C_large * Real.sqrt x * (Real.log x) ^ 2 := by dsimp only [C_large]

/-- Under the Riemann Hypothesis, Chebyshev's second function satisfies
`|Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem exists_abs_psi_sub_self_le_mul_sqrt_log_sq_of_riemannHypothesis
    (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C_large, hC_large, hlarge⟩ := exists_abs_psi_sub_self_le_of_four_le hRH
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_small : ℝ := (Chebyshev.psi 4 + 4) / (Real.sqrt 2 * (Real.log 2) ^ 2)
  set C : ℝ := max C_large C_small
  refine ⟨C, lt_of_lt_of_le hC_large (le_max_left _ _), fun x hx2 ↦ ?_⟩
  rcases le_or_gt 4 x with hx4 | hx_lt4
  · calc |Chebyshev.psi x - x|
        ≤ C_large * Real.sqrt x * (Real.log x) ^ 2 := hlarge x hx4
      _ ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by gcongr; exact le_max_left _ _
  · have hpsi_ub : Chebyshev.psi x ≤ Chebyshev.psi 4 := Chebyshev.psi_mono hx_lt4.le
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs : |Chebyshev.psi x - x| ≤ Chebyshev.psi 4 + 4 := by
      rw [abs_le]; constructor <;> linarith
    have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx2
    have hlog_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    have h1_le :
        (1 : ℝ) ≤ (Real.sqrt x * (Real.log x) ^ 2) / (Real.sqrt 2 * (Real.log 2) ^ 2) := by
      rw [one_le_div (by positivity)]
      exact mul_le_mul hsqrt_le (pow_le_pow_left₀ hlog2_pos.le hlog_le 2) (by positivity)
        (Real.sqrt_nonneg _)
    calc |Chebyshev.psi x - x|
        ≤ (Chebyshev.psi 4 + 4) * 1 := by linarith
      _ ≤ (Chebyshev.psi 4 + 4) *
            ((Real.sqrt x * (Real.log x) ^ 2) / (Real.sqrt 2 * (Real.log 2) ^ 2)) := by
          gcongr
      _ = C_small * Real.sqrt x * (Real.log x) ^ 2 := by dsimp only [C_small]; ring
      _ ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by gcongr; exact le_max_right _ _

end Chebyshev
