/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Statistics.TimeSeries.MixingCovariance
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Billingsley's Fourth-Moment Bound and Bernstein Block Characteristic-Function Coupling

This module proves Billingsley's uniform $O(m^2)$ fourth-moment bound
(`ProbabilityTheory.IsStationaryProcess.integral_sum_range_pow_four_le_of_alphaMixing`) for centered
strictly stationary processes with $L^{12}$ marginals and polynomial mixing rate
$\alpha_X(n) = O(n^{-5})$, together with the separated big-block characteristic-function coupling
bound `ProbabilityTheory.norm_charFun_sum_blocks_sub_prod_le` used in Bernstein's block proof of
Billingsley's stationary $\alpha$-mixing Central Limit Theorem.

## Main declarations

- `ProbabilityTheory.IsStationaryProcess.integral_sum_range_pow_four_le_of_alphaMixing`:
  Billingsley's uniform fourth-moment bound $\mathbb{E}[(\sum_{i < m} X_i)^4] \le C_4 m^2$.
- `ProbabilityTheory.norm_charFun_sum_blocks_sub_prod_le`:
  iterated characteristic-function coupling error across `k` separated big blocks.
- `ProbabilityTheory.stationary_cov_add_eq`,
  `ProbabilityTheory.exists_natProcessAlphaMixing_rpow_bound`,
  `ProbabilityTheory.summable_natProcessAlphaMixing_rpow`: stationary covariance and mixing-rate
  helpers.

## References

* Heiko Gimperlein, Michael Oberguggenberger, *A pedestrian's approach to Bayesian methods for
  inverse problems*, arXiv:2610.18468 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Billingsley's Fourth-Moment Bound -/

section MeasureHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma abs_integral_le_integral_abs (f : Ω → ℝ) :
    |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private lemma integral_abs_eq_eLpNorm_one_toReal {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ ω, |f ω| ∂μ = (eLpNorm f 1 μ).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
      (hf.norm.congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))]
  congr 1; exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm

private lemma holderTriple_ofReal_inv_add {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q)
      (ENNReal.ofReal (1 / p + 1 / q)⁻¹) :=
  ⟨by rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
        ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (by positivity)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; simp [one_div]⟩

private lemma memLp_mul_bound {f g : Ω → ℝ} {p q : ℝ} (r : ℝ) {A B : ℝ}
    [ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r)]
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (hA : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ A)
    (hB : (eLpNorm g (ENNReal.ofReal q) μ).toReal ≤ B) :
    MemLp (f * g) (ENNReal.ofReal r) μ ∧
      (eLpNorm (f * g) (ENNReal.ofReal r) μ).toReal ≤ A * B := by
  refine ⟨hf.mul hg, ?_⟩
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm (φ := f) (f := g) (p := ENNReal.ofReal p)
      (q := ENNReal.ofReal q) (r := ENNReal.ofReal r)
      hf.aestronglyMeasurable hg.aestronglyMeasurable)
  rw [ENNReal.toReal_mul] at htr
  exact htr.trans (mul_le_mul hA hB ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hA))

end MeasureHelpers

section FourthMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma covariance_eq_integral_mul_sub_mul_integral {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    cov[f, g; μ] = (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  calc cov[f, g; μ]
      = ∫ ω, ((f ω * g ω - f ω * μ[g]) - (μ[f] * g ω - μ[f] * μ[g])) ∂μ := by
        rw [covariance]; congr 1 with ω; ring
    _ = (∫ ω, (f ω * g ω - f ω * μ[g]) ∂μ) - ∫ ω, (μ[f] * g ω - μ[f] * μ[g]) ∂μ :=
        integral_sub (hfg.sub (hf.mul_const _)) ((hg.const_mul _).sub (integrable_const _))
    _ = (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
        rw [integral_sub hfg (hf.mul_const _), integral_mul_const,
          integral_sub (hg.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]; ring

/-- Shift-invariance of lag covariance for stationary $L^2$ processes. -/
lemma stationary_cov_add_eq {X : ℕ → Ω → ℝ} (hX : IsStationaryProcess X μ)
    (hX2 : MemLp (X 0) 2 μ) (m k : ℕ) : cov[X m, X (m + k); μ] = cov[X 0, X k; μ] := by
  have h0 : Integrable (X 0) μ := hX2.integrable one_le_two
  rw [covariance_eq_integral_mul_sub_mul_integral ((hX.integrable_iff m).mpr h0)
      ((hX.integrable_iff _).mpr h0) (hX.integrable_mul_coord hX2 m (m + k)),
    covariance_eq_integral_mul_sub_mul_integral h0 ((hX.integrable_iff k).mpr h0)
      (hX.integrable_mul_coord hX2 0 k),
    hX.integral_eq m, hX.integral_eq (m + k), hX.integral_eq k]
  congr 1; simpa only [mul_comm] using hX.integral_mul_lag_eq m k

/-- Uniform $C_\\alpha n^{-5}$ bound for $\\alpha_X(n)$ when $\\alpha_X(n) = O(n^{-5})$. -/
lemma exists_natProcessAlphaMixing_rpow_bound {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n))
    (hα : (natProcessAlphaMixing X μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) :
    ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ n : ℕ, 1 ≤ n →
      natProcessAlphaMixing X μ n ≤ Cα * (n : ℝ) ^ (-5 : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hα
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC₀
  set B₀ : ℝ := max 0 (max C₀ ((1 / 4 : ℝ) * (max 1 N₀ : ℝ) ^ (5 : ℝ)))
  refine ⟨B₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hge : N₀ ≤ n
  · have h := hN₀ n hge
    rw [Real.norm_of_nonneg (natProcessAlphaMixing_nonneg X μ n),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ _).trans (le_max_right 0 _)) (Real.rpow_nonneg hn_pos.le _))
  · have hn_le : (n : ℝ) ≤ (max 1 N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ max 1 N₀)
    have hrpow : ((max 1 N₀ : ℝ)) ^ (-5 : ℝ) ≤ (n : ℝ) ^ (-5 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le hn_le (by norm_num))
    calc natProcessAlphaMixing X μ n ≤ 1 / 4 := natProcessAlphaMixing_le_quarter hmeas n
      _ = (1 / 4 : ℝ) * (max 1 (N₀ : ℝ) ^ (5 : ℝ) * max 1 (N₀ : ℝ) ^ (-5 : ℝ)) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < max 1 (N₀ : ℝ))]; norm_num
      _ = (1 / 4 : ℝ) * max 1 (N₀ : ℝ) ^ (5 : ℝ) * max 1 (N₀ : ℝ) ^ (-5 : ℝ) := by ring
      _ ≤ B₀ * (n : ℝ) ^ (-5 : ℝ) :=
          mul_le_mul ((le_max_right C₀ _).trans (le_max_right 0 _)) hrpow
            (Real.rpow_nonneg (by positivity) _) (le_max_left 0 _)

/-- Summability of $\\alpha_X(k)^{1 - 2/p}$ for $p > 5/2$ under $\\alpha_X(n) = O(n^{-5})$. -/
lemma summable_natProcessAlphaMixing_rpow {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n))
    (hα : (natProcessAlphaMixing X μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    {p : ℝ} (hp : (5 / 2 : ℝ) < p) :
    Summable fun k : ℕ ↦ (natProcessAlphaMixing X μ k) ^ (1 - 2 / p) := by
  obtain ⟨Cα, hCα_nn, hCα⟩ := exists_natProcessAlphaMixing_rpow_bound hmeas hα
  have hp0 : 0 < p := by linarith
  have hexp_pos : 0 ≤ 1 - 2 / p := by
    have : 2 / p < 1 := (div_lt_one hp0).mpr (by linarith)
    linarith
  have h5exp : (-5 : ℝ) * (1 - 2 / p) < -1 := by
    have hdiv : (1 / 5 : ℝ) < 1 - 2 / p := by
      have h2p : 2 / p < 4 / 5 := by
        rw [div_lt_div_iff₀ hp0 (by norm_num)]; linarith
      linarith
    nlinarith
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (natProcessAlphaMixing_nonneg X μ _) _) (fun k ↦ ?_)
    (((Real.summable_nat_rpow.mpr h5exp).comp_injective
      (add_left_injective 1)).mul_left (Cα ^ (1 - 2 / p)))
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  calc (natProcessAlphaMixing X μ (k + 1)) ^ (1 - 2 / p)
      ≤ (Cα * ((k + 1 : ℕ) : ℝ) ^ (-5 : ℝ)) ^ (1 - 2 / p) :=
        Real.rpow_le_rpow (natProcessAlphaMixing_nonneg X μ _)
          (hCα _ (Nat.succ_le_succ (Nat.zero_le k))) hexp_pos
    _ = Cα ^ (1 - 2 / p) * ((k + 1 : ℕ) : ℝ) ^ ((-5 : ℝ) * (1 - 2 / p)) := by
        rw [Real.mul_rpow hCα_nn (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le]

/-- **Billingsley's fourth-moment bound**: for a centered strictly stationary real process `X`
with measurable coordinates, `X 0 ∈ L^{12}(μ)`, and `α_X(n) = O(n^{-5})`, there exists
`C₄ ≥ 0` such that `∫ ω, (∑_{i < m} X_i(ω))^4 ∂μ ≤ C₄ * m^2` for all `m : ℕ`. -/
theorem IsStationaryProcess.integral_sum_range_pow_four_le_of_alphaMixing {X : ℕ → Ω → ℝ}
    (hX : IsStationaryProcess X μ) (hmeas : ∀ n, Measurable (X n))
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hLp12 : MemLp (X 0) 12 μ)
    (hα : (natProcessAlphaMixing X μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ m : ℕ,
      ∫ ω, (∑ i ∈ Finset.range m, X i ω) ^ 4 ∂μ ≤ C₄ * (m : ℝ) ^ 2 := by
  obtain ⟨Cα, hCα_nn, hCα⟩ := exists_natProcessAlphaMixing_rpow_bound hmeas hα
  have hLp12' : MemLp (X 0) (ENNReal.ofReal 12) μ :=
    (by norm_num : (12 : ℝ≥0∞) = ENNReal.ofReal 12) ▸ hLp12
  have hXn12 : ∀ n, MemLp (X n) (ENNReal.ofReal 12) μ := fun n ↦ (hX.memLp_iff n _).mpr hLp12'
  set M : ℝ := (eLpNorm (X 0) (ENNReal.ofReal 12) μ).toReal
  have hXn_norm12 : ∀ n, (eLpNorm (X n) (ENNReal.ofReal 12) μ).toReal = M := fun n ↦
    congrArg ENNReal.toReal ((hX.identDistrib_coord n).eLpNorm_eq (ENNReal.ofReal 12))
  have hXn_mean : ∀ n, ∫ ω, X n ω ∂μ = 0 := fun n ↦ (hX.integral_eq n).trans hmean
  have hcov_sum : Summable fun k : ℕ ↦ |cov[X 0, X k; μ]| :=
    IsStationaryProcess.summable_abs_covariance_of_alphaMixing hX hmeas (by norm_num) hLp12'
      (summable_natProcessAlphaMixing_rpow hmeas hα (by norm_num))
  set Scov : ℝ := ∑' k : ℕ, |cov[X 0, X k; μ]|
  have hScov_nn : 0 ≤ Scov := tsum_nonneg fun _ ↦ abs_nonneg _
  have hX2 : MemLp (X 0) 2 μ := hLp12'.mono_exponent
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have : ENNReal.HolderTriple (ENNReal.ofReal 12) (ENNReal.ofReal 12) (ENNReal.ofReal 6) := by
    rw [show (6 : ℝ) = (1 / (12 : ℝ) + 1 / 12)⁻¹ by norm_num]
    exact holderTriple_ofReal_inv_add (by norm_num) (by norm_num)
  have : ENNReal.HolderTriple (ENNReal.ofReal 6) (ENNReal.ofReal 12) (ENNReal.ofReal 4) := by
    rw [show (4 : ℝ) = (1 / (6 : ℝ) + 1 / 12)⁻¹ by norm_num]
    exact holderTriple_ofReal_inv_add (by norm_num) (by norm_num)
  have : ENNReal.HolderTriple (ENNReal.ofReal 4) (ENNReal.ofReal 12) (ENNReal.ofReal 3) := by
    rw [show (3 : ℝ) = (1 / (4 : ℝ) + 1 / 12)⁻¹ by norm_num]
    exact holderTriple_ofReal_inv_add (by norm_num) (by norm_num)
  have hprod2 : ∀ a b, MemLp (X a * X b) (ENNReal.ofReal 6) μ ∧
      (eLpNorm (X a * X b) (ENNReal.ofReal 6) μ).toReal ≤ M ^ 2 := fun a b ↦ by
    simpa only [sq] using
      memLp_mul_bound 6 (hXn12 a) (hXn12 b) (hXn_norm12 a).le (hXn_norm12 b).le
  have hprod3 : ∀ a b c, MemLp (X a * X b * X c) (ENNReal.ofReal 4) μ ∧
      (eLpNorm (X a * X b * X c) (ENNReal.ofReal 4) μ).toReal ≤ M ^ 3 := fun a b c ↦ by
    have h := memLp_mul_bound 4 (hprod2 a b).1 (hXn12 c) (hprod2 a b).2 (hXn_norm12 c).le
    exact ⟨h.1, h.2.trans_eq (by ring)⟩
  have hprod4 : ∀ a b c d, Integrable (fun ω ↦ X a ω * X b ω * X c ω * X d ω) μ ∧
      |∫ ω, X a ω * X b ω * X c ω * X d ω ∂μ| ≤ M ^ 4 := fun a b c d ↦ by
    have h := memLp_mul_bound 3 (hprod3 a b c).1 (hXn12 d) (hprod3 a b c).2 (hXn_norm12 d).le
    have h1le3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hmem1 := h.1.mono_exponent h1le3
    refine ⟨hmem1.integrable le_rfl, (abs_integral_le_integral_abs _).trans ?_⟩
    have h_eq : (∫ ω, |X a ω * X b ω * X c ω * X d ω| ∂μ) =
        ∫ ω, |(X a * X b * X c * X d) ω| ∂μ := rfl
    rw [h_eq, integral_abs_eq_eLpNorm_one_toReal hmem1.aestronglyMeasurable]
    exact (ENNReal.toReal_mono h.1.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h1le3)).trans
      (h.2.trans_eq (by ring))
  have hdav_lag : ∀ {t r : ℕ} {U V : Ω → ℝ} {p q B₁ B₂ : ℝ}, 1 < p → 1 < q →
      1 - 1 / p - 1 / q = 2 / 3 → StronglyMeasurable[natPastSigma X t] U →
      StronglyMeasurable[natFutureSigma X (t + r)] V →
      MemLp U (ENNReal.ofReal p) μ → MemLp V (ENNReal.ofReal q) μ →
      (eLpNorm U (ENNReal.ofReal p) μ).toReal ≤ B₁ →
      (eLpNorm V (ENNReal.ofReal q) μ).toReal ≤ B₂ → B₁ * B₂ = M ^ 4 →
      |cov[U, V; μ]| ≤ 10 * (natProcessAlphaMixing X μ r) ^ (2 / 3 : ℝ) * M ^ 4 := by
    intro t r U V p q B₁ B₂ hp hq hpq hUm hVm hU hV hB₁ hB₂ hBprod
    have hd := abs_covariance_le_ten_mul_alphaMixing_rpow
      (natPastSigma_le hmeas t) (natFutureSigma_le hmeas (t + r)) hp hq (by linarith) hUm hVm hU hV
    rw [hpq] at hd
    have hα_le : (alphaMixing (natPastSigma X t) (natFutureSigma X (t + r)) μ) ^ (2 / 3 : ℝ) ≤
        (natProcessAlphaMixing X μ r) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (alphaMixing_nonneg _ _ μ)
        (alphaMixing_natPastSigma_natFutureSigma_le X μ t r) (by norm_num)
    have hc_nn : 0 ≤ 10 * (natProcessAlphaMixing X μ r) ^ (2 / 3 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (natProcessAlphaMixing_nonneg X μ r) _)
    exact hd.trans ((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num))
      hB₁ ENNReal.toReal_nonneg hc_nn) hB₂ ENNReal.toReal_nonneg
      (mul_nonneg hc_nn (ENNReal.toReal_nonneg.trans hB₁))).trans_eq (by rw [mul_assoc, hBprod]))
  set K : ℝ := M ^ 4 + 10 * Cα ^ (2 / 3 : ℝ) * M ^ 4
  have hK_nn : 0 ≤ K := by positivity
  have hord_bound : ∀ {i j k l : ℕ}, i ≤ j → j ≤ k → k ≤ l →
      |∫ ω, X i ω * X j ω * X k ω * X l ω ∂μ| ≤
        |cov[X 0, X (j - i); μ]| * |cov[X 0, X (l - k); μ]| +
          K * ((max 1 (max (j - i) (max (k - j) (l - k))) : ℕ) : ℝ) ^ (-10 / 3 : ℝ) := by
    intro i j k l hij hjk hkl
    have hcov_ij : cov[X i, X j; μ] = cov[X 0, X (j - i); μ] :=
      (congrArg (fun u ↦ cov[X i, X u; μ]) (by omega : j = i + (j - i))).trans
        (stationary_cov_add_eq hX hX2 i (j - i))
    have hcov_kl : cov[X k, X l; μ] = cov[X 0, X (l - k); μ] :=
      (congrArg (fun u ↦ cov[X k, X u; μ]) (by omega : l = k + (l - k))).trans
        (stationary_cov_add_eq hX hX2 k (l - k))
    rw [← hcov_ij, ← hcov_kl]
    set r : ℕ := max (j - i) (max (k - j) (l - k))
    have hcov_nn : 0 ≤ |cov[X i, X j; μ]| * |cov[X k, X l; μ]| := by positivity
    by_cases hr0 : r = 0
    · simp only [hr0, Nat.max_zero, Nat.cast_one, Real.one_rpow, mul_one]
      have := (hprod4 i j k l).2
      dsimp only [K]; linarith [show 0 ≤ 10 * Cα ^ (2 / 3 : ℝ) * M ^ 4 by positivity]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      rw [max_eq_right hr1]
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hK_step : 10 * (natProcessAlphaMixing X μ r) ^ (2 / 3 : ℝ) * M ^ 4 ≤
          K * (r : ℝ) ^ (-10 / 3 : ℝ) := by
        have hα_r : (natProcessAlphaMixing X μ r) ^ (2 / 3 : ℝ) * M ^ 4 ≤
            Cα ^ (2 / 3 : ℝ) * M ^ 4 * (r : ℝ) ^ (-10 / 3 : ℝ) := by
          calc (natProcessAlphaMixing X μ r) ^ (2 / 3 : ℝ) * M ^ 4
              ≤ (Cα * (r : ℝ) ^ (-5 : ℝ)) ^ (2 / 3 : ℝ) * M ^ 4 :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (natProcessAlphaMixing_nonneg X μ r)
                  (hCα r hr1) (by norm_num)) (by positivity)
            _ = Cα ^ (2 / 3 : ℝ) * M ^ 4 * (r : ℝ) ^ (-10 / 3 : ℝ) := by
                rw [Real.mul_rpow hCα_nn (Real.rpow_nonneg hr_pos.le _),
                  ← Real.rpow_mul hr_pos.le, show (-5 : ℝ) * (2 / 3) = -10 / 3 by ring]; ring
        have h10 := mul_le_mul_of_nonneg_left hα_r (by norm_num : (0 : ℝ) ≤ 10)
        dsimp only [K]
        linarith [mul_nonneg (show 0 ≤ M ^ 4 by positivity)
          (Real.rpow_nonneg hr_pos.le (-10 / 3 : ℝ))]
      have hp4_1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      rcases le_total (max (k - j) (l - k)) (j - i) with hcase1 | hcase23
      · have hrd1 : r = j - i := max_eq_left hcase1
        have hdav := hdav_lag (t := i) (r := r) (p := 12) (q := 4) (B₁ := M) (B₂ := M ^ 3)
          (by norm_num) (by norm_num) (by ring)
          (measurable_natPastSigma_of_le X le_rfl).stronglyMeasurable
          (((measurable_natFutureSigma_of_le X (by omega : i + r ≤ j)).mul
            (measurable_natFutureSigma_of_le X (by omega : i + r ≤ k))).mul
            (measurable_natFutureSigma_of_le X (by omega : i + r ≤ l))).stronglyMeasurable
          (hXn12 i) (hprod3 j k l).1 (hXn_norm12 i).le (hprod3 j k l).2 (by ring)
        have heq1 : ∫ ω, X i ω * (X j * X k * X l) ω ∂μ =
            ∫ ω, X i ω * X j ω * X k ω * X l ω ∂μ :=
          integral_congr_ae (.of_forall fun _ ↦ by dsimp; ring)
        rw [covariance_eq_integral_mul_sub_mul_integral
            ((hX.integrable_iff i).mpr (hX2.integrable one_le_two))
            ((hprod3 j k l).1.integrable hp4_1)
            ((hprod4 i j k l).1.congr (.of_forall fun _ ↦ by dsimp; ring)),
          hXn_mean i, zero_mul, sub_zero, heq1] at hdav
        linarith
      · rcases le_total (l - k) (k - j) with hcase2 | hcase3
        · have hrd2 : r = k - j := (max_eq_right hcase23).trans (max_eq_left hcase2)
          have hdav := hdav_lag (t := j) (r := r) (p := 6) (q := 6) (B₁ := M ^ 2) (B₂ := M ^ 2)
            (by norm_num) (by norm_num) (by ring)
            ((measurable_natPastSigma_of_le X hij).mul
              (measurable_natPastSigma_of_le X le_rfl)).stronglyMeasurable
            ((measurable_natFutureSigma_of_le X (by omega : j + r ≤ k)).mul
              (measurable_natFutureSigma_of_le X (by omega : j + r ≤ l))).stronglyMeasurable
            (hprod2 i j).1 (hprod2 k l).1 (hprod2 i j).2 (hprod2 k l).2 (by ring)
          have hcov_pair : ∀ a b, ∫ ω, (X a * X b) ω ∂μ = cov[X a, X b; μ] := fun a b ↦ by
            simpa only [Pi.mul_apply, hXn_mean a, zero_mul, sub_zero] using
              (covariance_eq_integral_mul_sub_mul_integral
                ((hX.integrable_iff a).mpr (hX2.integrable one_le_two))
                ((hX.integrable_iff b).mpr (hX2.integrable one_le_two))
                (hX.integrable_mul_coord hX2 a b)).symm
          have hsplit := covariance_eq_integral_mul_sub_mul_integral
            (f := X i * X j) (g := X k * X l)
            (hX.integrable_mul_coord hX2 i j) (hX.integrable_mul_coord hX2 k l)
            ((hprod4 i j k l).1.congr (.of_forall fun _ ↦ by dsimp; ring))
          have hint_eq : ∫ ω, X i ω * X j ω * X k ω * X l ω ∂μ =
              cov[X i * X j, X k * X l; μ] + cov[X i, X j; μ] * cov[X k, X l; μ] := by
            have hmul4 : ∫ ω, (X i * X j) ω * (X k * X l) ω ∂μ =
                ∫ ω, X i ω * X j ω * X k ω * X l ω ∂μ :=
              integral_congr_ae (.of_forall fun _ ↦ by dsimp; ring)
            rw [hmul4, hcov_pair i j, hcov_pair k l] at hsplit; linarith
          rw [hint_eq]
          linarith [abs_add_le cov[X i * X j, X k * X l; μ]
            (cov[X i, X j; μ] * cov[X k, X l; μ]), abs_mul cov[X i, X j; μ] cov[X k, X l; μ]]
        · have hrd3 : r = l - k := (max_eq_right hcase23).trans (max_eq_right hcase3)
          have hdav := hdav_lag (t := k) (r := r) (p := 4) (q := 12) (B₁ := M ^ 3) (B₂ := M)
            (by norm_num) (by norm_num) (by ring)
            (((measurable_natPastSigma_of_le X (hij.trans hjk)).mul
              (measurable_natPastSigma_of_le X hjk)).mul
              (measurable_natPastSigma_of_le X le_rfl)).stronglyMeasurable
            (measurable_natFutureSigma_of_le X (by omega : k + r ≤ l)).stronglyMeasurable
            (hprod3 i j k).1 (hXn12 l) (hprod3 i j k).2 (hXn_norm12 l).le (by ring)
          have heq3 : ∫ ω, (X i * X j * X k) ω * X l ω ∂μ =
              ∫ ω, X i ω * X j ω * X k ω * X l ω ∂μ := rfl
          rw [covariance_eq_integral_mul_sub_mul_integral
              ((hprod3 i j k).1.integrable hp4_1)
              ((hX.integrable_iff l).mpr (hX2.integrable one_le_two))
              (hprod4 i j k l).1, hXn_mean l, mul_zero, sub_zero, heq3] at hdav
          linarith
  have htail_sum : Summable fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ 2 *
      ((max 1 r : ℕ) : ℝ) ^ (-10 / 3 : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      (((Real.summable_nat_rpow.mpr (by norm_num : (-4 / 3 : ℝ) < -1)).comp_injective
        (add_left_injective 1)).mul_left 4)
    rw [max_eq_right (Nat.succ_le_succ (Nat.zero_le r))]
    have hr_pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have hle2 : ((r + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((r + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact (mul_le_mul_of_nonneg_right hle2 (Real.rpow_nonneg hr_pos.le _)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hr_pos]; norm_num)
  set Stail : ℝ :=
    ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ 2 * ((max 1 r : ℕ) : ℝ) ^ (-10 / 3 : ℝ)
  have hStail_nn : 0 ≤ Stail := tsum_nonneg fun _ ↦ by positivity
  refine ⟨24 * (Scov ^ 2 + 3 * K * Stail), by positivity, fun m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
  simp_rw [show ∀ ω, (∑ i ∈ Finset.range m, X i ω) ^ 4 =
      ∑ t : Fin 4 → Fin m, (X (t 0) ω * X (t 1) ω * X (t 2) ω * X (t 3) ω) from fun ω ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) m, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Fin.prod_univ_four, mul_assoc, mul_assoc]]
  rw [integral_finsetSum _ fun t _ ↦ (hprod4 (t 0) (t 1) (t 2) (t 3)).1]
  let J : (Fin 4 → Fin m) → ℝ := fun t ↦
    |∫ ω, X (t 0) ω * X (t 1) ω * X (t 2) ω * X (t 3) ω ∂μ|
  have hJ_sort : ∀ t : Fin 4 → Fin m, J t = J (t ∘ Tuple.sort t) := fun t ↦ by
    dsimp only [J]; congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simpa only [Fin.prod_univ_four, Function.comp_apply, mul_assoc] using
      (Equiv.prod_comp (Tuple.sort t) (fun r : Fin 4 ↦ X (t r) ω)).symm
  let φ : (Fin 4 → Fin m) → Equiv.Perm (Fin 4) × {s : Fin 4 → Fin m // Monotone s} :=
    fun t ↦ (Tuple.sort t, ⟨t ∘ Tuple.sort t, Tuple.monotone_sort t⟩)
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
    have h1 : Tuple.sort t₁ = Tuple.sort t₂ := congrArg Prod.fst h
    have h2 : t₁ ∘ Tuple.sort t₁ = t₂ ∘ Tuple.sort t₂ := congrArg (Subtype.val ∘ Prod.snd) h
    calc t₁ = (t₁ ∘ Tuple.sort t₁) ∘ (Tuple.sort t₁).symm := by ext r; simp
      _ = (t₂ ∘ Tuple.sort t₂) ∘ (Tuple.sort t₂).symm := by rw [h2, h1]
      _ = t₂ := by ext r; simp
  have hcov_pair_le : ∑ s : {s : Fin 4 → Fin m // Monotone s},
        |cov[X 0, X ((s.val 1).val - (s.val 0).val); μ]| *
          |cov[X 0, X ((s.val 3).val - (s.val 2).val); μ]| ≤ (Scov * m) ^ 2 := by
    let ψ : {s : Fin 4 → Fin m // Monotone s} → (Fin m × Fin m) × (Fin m × Fin m) := fun s ↦
      ((s.val 0, ⟨(s.val 1).val - (s.val 0).val, by have := (s.val 1).isLt; omega⟩),
        (s.val 2, ⟨(s.val 3).val - (s.val 2).val, by have := (s.val 3).isLt; omega⟩))
    have hψ_inj : Function.Injective ψ := fun s₁ s₂ h ↦ by
      have := s₁.property (by decide : (0 : Fin 4) ≤ 1); have :=
          s₁.property (by decide : (2 : Fin 4) ≤ 3)
      have := s₂.property (by decide : (0 : Fin 4) ≤ 1); have :=
          s₂.property (by decide : (2 : Fin 4) ≤ 3)
      simp only [ψ, Prod.mk.injEq, Fin.ext_iff] at h
      refine Subtype.ext <| funext fun idx ↦ Fin.ext ?_
      fin_cases idx <;> dsimp <;> omega
    have hsub_le : ∑ p : Fin m × Fin m, |cov[X 0, X p.2; μ]| ≤ Scov * m := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Fin.sum_univ_eq_sum_range (fun j ↦ |cov[X 0, X j; μ]|) m, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hcov_sum.sum_le_tsum (Finset.range m) fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg m)
    calc ∑ s : {s : Fin 4 → Fin m // Monotone s},
          |cov[X 0, X ((s.val 1).val - (s.val 0).val); μ]| *
            |cov[X 0, X ((s.val 3).val - (s.val 2).val); μ]|
        = ∑ q ∈ Finset.univ.image ψ, |cov[X 0, X q.1.2; μ]| * |cov[X 0, X q.2.2; μ]| := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hψ_inj h]
      _ ≤ (∑ p : Fin m × Fin m, |cov[X 0, X p.2; μ]|) ^ 2 :=
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans_eq
            (by rw [sq, Fintype.sum_mul_sum, Fintype.sum_prod_type])
      _ ≤ (Scov * m) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsub_le 2
  have hgap_le : ∑ s : {s : Fin 4 → Fin m // Monotone s},
        K * ((max 1 (max ((s.val 1).val - (s.val 0).val)
          (max ((s.val 2).val - (s.val 1).val) ((s.val 3).val -
              (s.val 2).val))) : ℕ) : ℝ) ^ (-10 / 3 : ℝ) ≤
      3 * K * Stail * m := by
    let η : {s : Fin 4 → Fin m // Monotone s} → Fin m × ((ℕ × ℕ) × ℕ) := fun s ↦
      (s.val 0, (((s.val 1).val - (s.val 0).val, (s.val 2).val - (s.val 1).val), (s.val 3).val -
          (s.val 2).val))
    have hη_inj : Function.Injective η := fun s₁ s₂ h ↦ by
      have := s₁.property (by decide : (0 : Fin 4) ≤ 1); have :=
          s₁.property (by decide : (1 : Fin 4) ≤ 2)
      have := s₁.property (by decide : (2 : Fin 4) ≤ 3); have :=
          s₂.property (by decide : (0 : Fin 4) ≤ 1)
      have := s₂.property (by decide : (1 : Fin 4) ≤ 2); have :=
          s₂.property (by decide : (2 : Fin 4) ≤ 3)
      simp only [η, Prod.mk.injEq, Fin.ext_iff] at h
      refine Subtype.ext <| funext fun idx ↦ Fin.ext ?_
      fin_cases idx <;> dsimp <;> omega
    let r3 : (ℕ × ℕ) × ℕ → ℕ := fun d ↦ max d.1.1 (max d.1.2 d.2)
    set Dm : Finset ((ℕ × ℕ) × ℕ) := (Finset.range m ×ˢ Finset.range m) ×ˢ Finset.range m
    have hη_mem : ∀ s : {s : Fin 4 → Fin m // Monotone s},
        η s ∈ (Finset.univ : Finset (Fin m)) ×ˢ Dm := fun s ↦ by
      have := (s.val 1).isLt; have := (s.val 2).isLt; have := (s.val 3).isLt
      simp only [η, Dm, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]; omega
    have hcard_r : ∀ r : ℕ, ((Dm.filter fun d ↦ r3 d = r).card : ℝ) ≤
        3 * ((r + 1 : ℕ) : ℝ) ^ 2 := fun r ↦ by
      set R : Finset ℕ := Finset.range (r + 1)
      have hsub : Dm.filter (fun d ↦ r3 d = r) ⊆ (({r} ×ˢ R) ×ˢ R) ∪
          ((R ×ˢ {r}) ×ˢ R) ∪ ((R ×ˢ R) ×ˢ {r}) := fun d hd ↦ by
        obtain ⟨_, hr⟩ := Finset.mem_filter.mp hd
        simp only [R, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
        dsimp only [r3] at hr; omega
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans_eq (by
          simp only [R, Finset.card_product, Finset.card_singleton, Finset.card_range]; ring)))
    calc ∑ s : {s : Fin 4 → Fin m // Monotone s},
          K * ((max 1 (r3 (η s).2) : ℕ) : ℝ) ^ (-10 / 3 : ℝ)
        = ∑ q ∈ Finset.univ.image η, K * ((max 1 (r3 q.2) : ℕ) : ℝ) ^ (-10 / 3 : ℝ) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hη_inj h]
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin m)) ×ˢ Dm,
            K * ((max 1 (r3 q.2) : ℕ) : ℝ) ^ (-10 / 3 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun s _ ↦ hη_mem s) (fun _ _ _ ↦ by positivity)
      _ = (m : ℝ) * ∑ r ∈ Finset.range m, ∑ d ∈ Dm.filter (fun d ↦ r3 d = r),
            K * ((max 1 (r3 d) : ℕ) : ℝ) ^ (-10 / 3 : ℝ) := by
          simp_rw [Finset.sum_product]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            (Finset.sum_fiberwise_of_maps_to (s := Dm) (t := Finset.range m) (g := r3)
              (fun d hd ↦ by
                simp only [Dm, r3, Finset.mem_product, Finset.mem_range] at hd ⊢; omega) _)]
      _ ≤ 3 * K * (m : ℝ) * ∑ r ∈ Finset.range m,
            ((r + 1 : ℕ) : ℝ) ^ 2 * ((max 1 r : ℕ) : ℝ) ^ (-10 / 3 : ℝ) := by
          rw [show 3 * K * (m : ℝ) = (m : ℝ) * (3 * K) by ring, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
            Finset.sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (hcard_r r) (by positivity)).trans_eq (by ring)
      _ ≤ 3 * K * Stail * m :=
          (mul_le_mul_of_nonneg_left
            (htail_sum.sum_le_tsum (Finset.range m) fun _ _ ↦ by positivity)
            (by positivity)).trans_eq (by ring)
  calc ∑ t : Fin 4 → Fin m, ∫ ω, X (t 0) ω * X (t 1) ω * X (t 2) ω * X (t 3) ω ∂μ
      ≤ ∑ p ∈ Finset.univ.image φ, J p.2.val :=
        (Finset.sum_le_sum fun t _ ↦ le_abs_self _).trans_eq (by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h]
          exact Finset.sum_congr rfl fun t _ ↦ hJ_sort t)
    _ ≤ 24 * ∑ s : {s : Fin 4 → Fin m // Monotone s}, J s.val :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans_eq (by
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            show Nat.factorial 4 = 24 by decide, nsmul_eq_mul, Nat.cast_ofNat])
    _ ≤ 24 * ((Scov * m) ^ 2 + 3 * K * Stail * m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.sum_le_sum fun s _ ↦ hord_bound
          (s.property (by decide : (0 : Fin 4) ≤ 1)) (s.property (by decide : (1 : Fin 4) ≤ 2))
          (s.property (by decide : (2 : Fin 4) ≤ 3))).trans ?_
        rw [Finset.sum_add_distrib]; exact add_le_add hcov_pair_le hgap_le
    _ ≤ 24 * (Scov ^ 2 + 3 * K * Stail) * (m : ℝ) ^ 2 := by
        have hmul_m : 3 * K * Stail * (m : ℝ) ≤ 3 * K * Stail * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hm1]) (by positivity)
        have heq_sq : (Scov * (m : ℝ)) ^ 2 = Scov ^ 2 * (m : ℝ) ^ 2 := by ring
        linarith

end FourthMoment

/-! ### 2. Bernstein Big-Block/Small-Block Characteristic-Function Coupling and Mixing CLT -/

section MixingCLT

section CharFunCoupling

private lemma norm_integral_cexp_mul_sub_le_sixteen_mul_alphaMixing
    {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {U V : Ω → ℝ}
    (hU : StronglyMeasurable[mA] U) (hV : StronglyMeasurable[mB] V) :
    ‖(∫ ω, Complex.exp ((U ω : ℂ) * Complex.I) * Complex.exp ((V ω : ℂ) * Complex.I) ∂μ) -
      (∫ ω, Complex.exp ((U ω : ℂ) * Complex.I) ∂μ) *
        (∫ ω, Complex.exp ((V ω : ℂ) * Complex.I) ∂μ)‖ ≤
      16 * alphaMixing mA mB μ := by
  let cU : Ω → ℝ := fun ω ↦ Real.cos (U ω); let sU : Ω → ℝ := fun ω ↦ Real.sin (U ω)
  let cV : Ω → ℝ := fun ω ↦ Real.cos (V ω); let sV : Ω → ℝ := fun ω ↦ Real.sin (V ω)
  have hcU_sm : StronglyMeasurable[mA] cU := Real.continuous_cos.comp_stronglyMeasurable hU
  have hsU_sm : StronglyMeasurable[mA] sU := Real.continuous_sin.comp_stronglyMeasurable hU
  have hcV_sm : StronglyMeasurable[mB] cV := Real.continuous_cos.comp_stronglyMeasurable hV
  have hsV_sm : StronglyMeasurable[mB] sV := Real.continuous_sin.comp_stronglyMeasurable hV
  have hb_cos : ∀ f : Ω → ℝ, ∀ᵐ ω ∂μ, |Real.cos (f ω)| ≤ 1 :=
    fun f ↦ .of_forall fun ω ↦ Real.abs_cos_le_one (f ω)
  have hb_sin : ∀ f : Ω → ℝ, ∀ᵐ ω ∂μ, |Real.sin (f ω)| ≤ 1 :=
    fun f ↦ .of_forall fun ω ↦ Real.abs_sin_le_one (f ω)
  have hcU_int : Integrable cU μ := Integrable.of_bound (hcU_sm.mono hmA).aestronglyMeasurable 1
    (by simpa only [Real.norm_eq_abs] using hb_cos U)
  have hsU_int : Integrable sU μ := Integrable.of_bound (hsU_sm.mono hmA).aestronglyMeasurable 1
    (by simpa only [Real.norm_eq_abs] using hb_sin U)
  have hcV_int : Integrable cV μ := Integrable.of_bound (hcV_sm.mono hmB).aestronglyMeasurable 1
    (by simpa only [Real.norm_eq_abs] using hb_cos V)
  have hsV_int : Integrable sV μ := Integrable.of_bound (hsV_sm.mono hmB).aestronglyMeasurable 1
    (by simpa only [Real.norm_eq_abs] using hb_sin V)
  have hprod_int : ∀ {f g : Ω → ℝ}, @AEStronglyMeasurable Ω ℝ _ mΩ _ f μ →
      @AEStronglyMeasurable Ω ℝ _ mΩ _ g μ →
      (∀ᵐ ω ∂μ, |f ω| ≤ 1) → (∀ᵐ ω ∂μ, |g ω| ≤ 1) → Integrable (fun ω ↦ f ω * g ω) μ :=
    fun hf hg hbf hbg ↦ Integrable.of_bound (hf.mul hg) 1 (by
      filter_upwards [hbf, hbg] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hcc_int := hprod_int hcU_int.aestronglyMeasurable hcV_int.aestronglyMeasurable
    (hb_cos U) (hb_cos V)
  have hss_int := hprod_int hsU_int.aestronglyMeasurable hsV_int.aestronglyMeasurable
    (hb_sin U) (hb_sin V)
  have hsc_int := hprod_int hsU_int.aestronglyMeasurable hcV_int.aestronglyMeasurable
    (hb_sin U) (hb_cos V)
  have hcs_int := hprod_int hcU_int.aestronglyMeasurable hsV_int.aestronglyMeasurable
    (hb_cos U) (hb_sin V)
  have heuler : ∀ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := fun x ↦ by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hE_single : ∀ {c s : Ω → ℝ} (F : Ω → ℝ),
      (∀ ω, c ω = Real.cos (F ω)) → (∀ ω, s ω = Real.sin (F ω)) →
      Integrable c μ → Integrable s μ →
      ∫ ω, Complex.exp ((F ω : ℂ) * Complex.I) ∂μ =
        ((∫ ω, c ω ∂μ : ℝ) : ℂ) + ((∫ ω, s ω ∂μ : ℝ) : ℂ) * Complex.I := by
    intro c s F hc hs hci hsi
    simp_rw [heuler, ← hc, ← hs]
    change ∫ ω, (Complex.ofRealCLM (c ω) + Complex.ofRealCLM (s ω) * Complex.I) ∂μ = _
    rw [integral_add (Complex.ofRealCLM.integrable_comp hci)
        ((Complex.ofRealCLM.integrable_comp hsi).mul_const Complex.I),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hci,
      Complex.ofRealCLM.integral_comp_comm hsi]; rfl
  have hEU := hE_single U (fun _ ↦ rfl) (fun _ ↦ rfl) hcU_int hsU_int
  have hEV := hE_single V (fun _ ↦ rfl) (fun _ ↦ rfl) hcV_int hsV_int
  have hEUV : ∫ ω, Complex.exp ((U ω : ℂ) * Complex.I) * Complex.exp ((V ω : ℂ) * Complex.I) ∂μ =
      (((∫ ω, cU ω * cV ω ∂μ) - ∫ ω, sU ω * sV ω ∂μ : ℝ) : ℂ) +
        (((∫ ω, sU ω * cV ω ∂μ) + ∫ ω, cU ω * sV ω ∂μ : ℝ) : ℂ) * Complex.I := by
    have hpt : (fun ω ↦ Complex.exp ((U ω : ℂ) * Complex.I) *
          Complex.exp ((V ω : ℂ) * Complex.I)) =
        fun ω ↦ Complex.ofRealCLM (cU ω * cV ω - sU ω * sV ω) +
          Complex.ofRealCLM (sU ω * cV ω + cU ω * sV ω) * Complex.I := by
      ext ω; rw [heuler (U ω), heuler (V ω)]
      change ((cU ω : ℂ) + (sU ω : ℂ) * Complex.I) * ((cV ω : ℂ) + (sV ω : ℂ) * Complex.I) =
        ((cU ω * cV ω - sU ω * sV ω : ℝ) : ℂ) + ((sU ω * cV ω + cU ω * sV ω : ℝ) : ℂ) * Complex.I
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      calc ((cU ω : ℂ) + (sU ω : ℂ) * Complex.I) * ((cV ω : ℂ) + (sV ω : ℂ) * Complex.I)
          = ((cU ω : ℂ) * (cV ω : ℂ) + (sU ω : ℂ) * (sV ω : ℂ) * Complex.I ^ 2) +
              ((sU ω : ℂ) * (cV ω : ℂ) + (cU ω : ℂ) * (sV ω : ℂ)) * Complex.I := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have h1 : Integrable (fun ω ↦ cU ω * cV ω - sU ω * sV ω) μ := hcc_int.sub hss_int
    have h2 : Integrable (fun ω ↦ sU ω * cV ω + cU ω * sV ω) μ := hsc_int.add hcs_int
    rw [hpt, integral_add (Complex.ofRealCLM.integrable_comp h1)
        ((Complex.ofRealCLM.integrable_comp h2).mul_const Complex.I),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm h1,
      Complex.ofRealCLM.integral_comp_comm h2,
      integral_sub hcc_int hss_int, integral_add hsc_int hcs_int]; rfl
  have hdiff_eq :
      (∫ ω, Complex.exp ((U ω : ℂ) * Complex.I) * Complex.exp ((V ω : ℂ) * Complex.I) ∂μ) -
        (∫ ω, Complex.exp ((U ω : ℂ) * Complex.I) ∂μ) *
          (∫ ω, Complex.exp ((V ω : ℂ) * Complex.I) ∂μ) =
      ((cov[cU, cV; μ] - cov[sU, sV; μ] : ℝ) : ℂ) +
        ((cov[sU, cV; μ] + cov[cU, sV; μ] : ℝ) : ℂ) * Complex.I := by
    rw [hEUV, hEU, hEV,
      covariance_eq_integral_mul_sub_mul_integral hcU_int hcV_int hcc_int,
      covariance_eq_integral_mul_sub_mul_integral hsU_int hsV_int hss_int,
      covariance_eq_integral_mul_sub_mul_integral hsU_int hcV_int hsc_int,
      covariance_eq_integral_mul_sub_mul_integral hcU_int hsV_int hcs_int]
    set a := ∫ ω, cU ω * cV ω ∂μ; set b := ∫ ω, sU ω * sV ω ∂μ
    set c' := ∫ ω, sU ω * cV ω ∂μ; set d' := ∫ ω, cU ω * sV ω ∂μ
    set eu := ∫ ω, cU ω ∂μ; set fu := ∫ ω, sU ω ∂μ
    set ev := ∫ ω, cV ω ∂μ; set fv := ∫ ω, sV ω ∂μ
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    calc (((a : ℂ) - b) + ((c' : ℂ) + d') * Complex.I) -
          ((eu : ℂ) + fu * Complex.I) * ((ev : ℂ) + fv * Complex.I)
        = (((a : ℂ) - eu * ev) - ((b : ℂ) + fu * fv * Complex.I ^ 2)) +
          (((c' : ℂ) - fu * ev) + ((d' : ℂ) - eu * fv)) * Complex.I := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hb1 := (abs_covariance_le_four_mul_alphaMixing hmA hmB hcU_sm hcV_sm
    (hb_cos U) (hb_cos V)).trans_eq (mul_comm _ _)
  have hb2 := (abs_covariance_le_four_mul_alphaMixing hmA hmB hsU_sm hsV_sm
    (hb_sin U) (hb_sin V)).trans_eq (mul_comm _ _)
  have hb3 := (abs_covariance_le_four_mul_alphaMixing hmA hmB hsU_sm hcV_sm
    (hb_sin U) (hb_cos V)).trans_eq (mul_comm _ _)
  have hb4 := (abs_covariance_le_four_mul_alphaMixing hmA hmB hcU_sm hsV_sm
    (hb_cos U) (hb_sin V)).trans_eq (mul_comm _ _)
  rw [hdiff_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_sub cov[cU, cV; μ] cov[sU, sV; μ], abs_add_le cov[sU, cV; μ] cov[cU, sV; μ]]

/-- Characteristic-function coupling bound for separated Bernstein big-block sums. -/
lemma norm_charFun_sum_blocks_sub_prod_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (p q : ℕ) (t : ℝ) :
    ∀ k : ℕ,
      ‖charFun (μ.map (fun ω ↦ ∑ j ∈ Finset.range k,
          ∑ i ∈ Finset.range p, X (j * (p + q) + i) ω)) t -
        ∏ j ∈ Finset.range k,
          charFun (μ.map (fun ω ↦ ∑ i ∈ Finset.range p, X (j * (p + q) + i) ω)) t‖ ≤
      16 * ((k - 1 : ℕ) : ℝ) * natProcessAlphaMixing X μ q := by
  let B : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range p, X (j * (p + q) + i) ω
  have hB_meas : ∀ j, Measurable (B j) := fun j ↦
    Finset.measurable_sum _ fun i _ ↦ hmeas (j * (p + q) + i)
  have hchar_eq : ∀ {Y : Ω → ℝ}, Measurable Y →
      charFun (μ.map Y) t = ∫ ω, Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I) ∂μ := fun hY ↦ by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  intro k
  induction k with
  | zero => simp [charFun_apply_real]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero]
      have hchar0 : charFun (μ.map (fun _ : Ω ↦ (0 : ℝ))) t = 1 := by
        rw [hchar_eq measurable_const]; simp
      rw [hchar0, Finset.prod_const_one, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (natProcessAlphaMixing_nonneg X μ q)
    have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
    let S_k : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, B j ω
    have hSk_meas : Measurable S_k := Finset.measurable_sum _ fun j _ ↦ hB_meas j
    set t_cut : ℕ := (k - 1) * (p + q) + (p - 1)
    have hSk_past : StronglyMeasurable[natPastSigma X t_cut] (fun ω ↦ t * S_k ω) := by
      refine (measurable_const.mul (Finset.measurable_sum (Finset.range k) fun j hj ↦
        Finset.measurable_sum (Finset.range p) fun i hi ↦ ?_)).stronglyMeasurable
      have hj' : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
      have hi' : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
      exact measurable_natPastSigma_of_le X
        (by dsimp only [t_cut]; exact Nat.add_le_add (Nat.mul_le_mul_right (p + q) hj') hi')
    have hBk_fut : StronglyMeasurable[natFutureSigma X (t_cut + (q + 1))]
        (fun ω ↦ t * B k ω) := by
      refine (measurable_const.mul (Finset.measurable_sum (Finset.range p) fun i _ ↦
        ?_)).stronglyMeasurable
      have h1 : t_cut + (q + 1) = k * (p + q) := by
        dsimp only [t_cut]
        have : (k - 1 + 1) * (p + q) = k * (p + q) := by rw [Nat.sub_add_cancel hk_pos]
        linarith [Nat.sub_add_cancel hp_pos]
      exact measurable_natFutureSigma_of_le X (by omega)
    have hsum_succ : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), B j ω) = fun ω ↦ S_k ω + B k ω := by
      ext ω; exact Finset.sum_range_succ (fun j ↦ B j ω) k
    have hchar_succ : charFun (μ.map (fun ω ↦ ∑ j ∈ Finset.range (k + 1), B j ω)) t =
        ∫ ω, Complex.exp (((t * S_k ω : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * B k ω : ℝ) : ℂ) * Complex.I) ∂μ := by
      rw [hsum_succ, hchar_eq (hSk_meas.fun_add (hB_meas k))]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hstep1 : ‖charFun (μ.map (fun ω ↦ ∑ j ∈ Finset.range (k + 1), B j ω)) t -
          charFun (μ.map S_k) t * charFun (μ.map (B k)) t‖ ≤
        16 * natProcessAlphaMixing X μ q := by
      rw [hchar_succ, hchar_eq hSk_meas, hchar_eq (hB_meas k)]
      exact (norm_integral_cexp_mul_sub_le_sixteen_mul_alphaMixing
        (natPastSigma_le hmeas t_cut) (natFutureSigma_le hmeas (t_cut + (q + 1)))
        hSk_past hBk_fut).trans (mul_le_mul_of_nonneg_left
          ((alphaMixing_natPastSigma_natFutureSigma_le X μ t_cut (q + 1)).trans
            (natProcessAlphaMixing_anti X μ (Nat.le_succ q))) (by norm_num))
    have hstep2 : ‖charFun (μ.map S_k) t * charFun (μ.map (B k)) t -
          (∏ j ∈ Finset.range k, charFun (μ.map (B j)) t) * charFun (μ.map (B k)) t‖ ≤
        16 * ((k - 1 : ℕ) : ℝ) * natProcessAlphaMixing X μ q := by
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one t)).trans ih
    rw [Finset.prod_range_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (charFun (μ.map S_k) t * charFun (μ.map (B k)) t) _).trans ?_
    rw [show ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.add_sub_cancel, Nat.cast_sub hk_pos, Nat.cast_one]; ring]
    linarith

end CharFunCoupling


end MixingCLT

end ProbabilityTheory
