/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RademacherMenchov.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Rademacher–Menchov Almost-Everywhere Convergence Theorem

This file proves the Rademacher–Menchov almost-everywhere convergence theorem for orthogonal
series in `L²(μ)` over an arbitrary measure space `(D, μ)` (without `[SigmaFinite μ]`) and real
or complex scalars `[RCLike 𝕜]`.

Under the logarithmic weight condition
`Summable (fun k ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2)`, both the dyadic tail energies
`‖F - S_{2^j}‖_{L²}^2` and the dyadic block oscillations from `lintegral_dyadicMax_sq_le` are
summable over `j : ℕ`, giving `μ`-almost-everywhere convergence of the partial sums
`∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x` to `(∑' k, c k • ψ k : Lp 𝕜 2 μ) x`.

## Main declarations

* `MeasureTheory.rademacherMenchov_hasSum_Lp`: unconditional `L²(μ)` convergence of `∑ c_k • ψ_k`.
* `MeasureTheory.rademacherMenchov_ae_tendsto_tsum`, `MeasureTheory.rademacherMenchov_ae_tendsto`,
  `MeasureTheory.rademacherMenchov_ae_cauchySeq`,
  `MeasureTheory.rademacherMenchov_ae_eq_tsum_of_ae_tendsto`,
  `MeasureTheory.rademacherMenchov_ae_tendsto_of_hasSum_Lp`:
  Rademacher–Menchov almost-everywhere convergence under logarithmic weights.
* `MeasureTheory.orthonormal_toLp_iff`, `MeasureTheory.rademacherMenchov_ae_tendsto_tsum_of_memLp`,
  `MeasureTheory.rademacherMenchov_ae_tendsto_of_memLp`: raw-function versions for `MemLp` families.
* `MeasureTheory.summable_log_sq_mul_norm_sq_of_summable_nat_mul_sq`,
  `MeasureTheory.rademacherMenchov_ae_tendsto_of_summable_nat_mul_sq`,
  `MeasureTheory.rademacherMenchov_ae_cauchySeq_of_summable_nat_mul_sq`,
  `MeasureTheory.rademacherMenchov_ae_tendsto_of_summable_nat_mul_sq_of_memLp`,
  `MeasureTheory.rademacherMenchov_ae_tendsto_of_hasSum_Lp_of_summable_nat_mul_sq`:
  linear-weight corollaries under `Summable (fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)`.

## References

* Matthieu Dolbeault, David Krieg, Mario Ullrich, *A sharp upper bound for sampling numbers in
  $L_{2}$*, arXiv:2204.12621 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace MeasureTheory

/-- Elementary power bound for the logarithm: for `x ≥ 1` and `p > 0`,
`Real.log x ^ 2 ≤ (1 / p) ^ 2 * x ^ (2 * p)`. -/
lemma log_sq_le_of_pos {x p : ℝ} (hx : 1 ≤ x) (hp : 0 < p) :
    Real.log x ^ 2 ≤ (1 / p) ^ 2 * x ^ (2 * p) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow : Real.log x = (1 / p) * Real.log (x ^ p) := by
    rw [Real.log_rpow hxpos, one_div, inv_mul_cancel_left₀ hp.ne']
  have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
  have hle : Real.log x ≤ (1 / p) * x ^ p := by
    rw [hpow]
    gcongr
    exact (Real.log_le_sub_one_of_pos hxp_pos).trans (sub_le_self _ zero_le_one)
  calc
    Real.log x ^ 2 ≤ ((1 / p) * x ^ p) ^ 2 := pow_le_pow_left₀ hlog_nonneg hle 2
    _ = (1 / p) ^ 2 * (x ^ p) ^ 2 := by ring
    _ = (1 / p) ^ 2 * x ^ (2 * p) := by
      rw [← Real.rpow_natCast (x ^ p) 2, ← Real.rpow_mul hxpos.le]
      ring_nf

private lemma summable_norm_sq_of_log_sq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {c : ℕ → 𝕜}
    (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    Summable fun k : ℕ ↦ ‖c k‖ ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : ∀ k : ℕ, ‖c k‖ ^ 2 ≤
      (1 / Real.log 2 ^ 2) * (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
    intro k
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlogk : Real.log 2 ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log zero_lt_two hk2
    have hsq : Real.log 2 ^ 2 ≤ Real.log ((k : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hlog2.le hlogk 2
    calc
      ‖c k‖ ^ 2 = (1 / Real.log 2 ^ 2) * (Real.log 2 ^ 2 * ‖c k‖ ^ 2) := by
        field_simp [hlog2.ne']
      _ ≤ (1 / Real.log 2 ^ 2) * (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by gcongr
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (hc.mul_left _)

/-- **Unconditional `L²(μ)` Convergence:** whenever `ψ : ℕ → Lp 𝕜 2 μ` is orthonormal and
`Summable (fun k ↦ ‖c k‖ ^ 2)`, the series `∑ c_k • ψ_k` converges unconditionally in `Lp 𝕜 2 μ`. -/
theorem rademacherMenchov_hasSum_Lp {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜}
    (hc_sq : Summable fun k : ℕ ↦ ‖c k‖ ^ 2) :
    HasSum (fun k : ℕ ↦ c k • ψ k) (∑' k : ℕ, c k • ψ k) := by
  have hfam := hψ.orthogonalFamily
  have hsum : Summable fun k : ℕ ↦ c k • ψ k := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (hfam.summable_iff_norm_sq_summable c).2 hc_sq
  exact hsum.hasSum

private lemma enorm_tsum_sub_range_sq_le {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜}
    (hc_sq : Summable fun k : ℕ ↦ ‖c k‖ ^ 2) (n : ℕ) :
    ‖(∑' k : ℕ, c k • ψ k) - ∑ k ∈ Finset.range n, c k • ψ k‖ₑ ^ 2 ≤
      ∑' k : ℕ, if n ≤ k then ‖c k‖ₑ ^ 2 else 0 := by
  let F : Lp 𝕜 2 μ := ∑' k : ℕ, c k • ψ k
  have htend : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, c k • ψ k) atTop (𝓝 F) :=
    (rademacherMenchov_hasSum_Lp hψ hc_sq).tendsto_sum_nat
  have htend_norm :
      Tendsto (fun M : ℕ ↦ ‖(∑ k ∈ Finset.range M, c k • ψ k) -
        ∑ k ∈ Finset.range n, c k • ψ k‖ ^ 2) atTop
          (𝓝 (‖F - ∑ k ∈ Finset.range n, c k • ψ k‖ ^ 2)) :=
    ((htend.sub tendsto_const_nhds).norm.pow 2)
  have htail_sum : Summable fun k : ℕ ↦ if n ≤ k then ‖c k‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> simp)
      hc_sq
  have hbound : ∀ᶠ M in atTop,
      ‖(∑ k ∈ Finset.range M, c k • ψ k) - ∑ k ∈ Finset.range n, c k • ψ k‖ ^ 2 ≤
        ∑' k : ℕ, if n ≤ k then ‖c k‖ ^ 2 else 0 := by
    filter_upwards [Filter.eventually_ge_atTop n] with M hMn
    have hdiff :
        (∑ k ∈ Finset.range M, c k • ψ k) - ∑ k ∈ Finset.range n, c k • ψ k =
          ∑ k ∈ Finset.Ico n M, c k • ψ k := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      rw [← Finset.sum_Ico_consecutive (fun k ↦ c k • ψ k) (Nat.zero_le n) hMn,
        add_sub_cancel_left]
    rw [hdiff]
    have hnorm := hψ.orthogonalFamily.norm_sum c (Finset.Ico n M)
    simp only [LinearIsometry.toSpanSingleton_apply] at hnorm
    rw [hnorm]
    calc
      ∑ k ∈ Finset.Ico n M, ‖c k‖ ^ 2 =
          ∑ k ∈ Finset.Ico n M, (if n ≤ k then ‖c k‖ ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left (Finset.mem_Ico.mp hk).1]
      _ ≤ ∑' k : ℕ, if n ≤ k then ‖c k‖ ^ 2 else 0 :=
        htail_sum.sum_le_tsum _ (fun k _ ↦ by split_ifs <;> positivity)
  have hle_real : ‖F - ∑ k ∈ Finset.range n, c k • ψ k‖ ^ 2 ≤
      ∑' k : ℕ, if n ≤ k then ‖c k‖ ^ 2 else 0 :=
    le_of_tendsto htend_norm hbound
  have hcast := ENNReal.ofReal_le_ofReal hle_real
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) htail_sum] at hcast
  refine hcast.trans_eq ?_
  congr 1
  ext k
  split_ifs <;> simp [ENNReal.ofReal_pow, ofReal_norm]

private lemma lintegral_tsum_tail_dyadic_lt_top {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜}
    (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    ∑' j : ℕ, ∫⁻ x,
      ‖((∑' k : ℕ, c k • ψ k : Lp 𝕜 2 μ) : D → 𝕜) x -
        ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ < ∞ := by
  have hc_sq := summable_norm_sq_of_log_sq hc
  let F : Lp 𝕜 2 μ := ∑' k : ℕ, c k • ψ k
  have hj_le : ∀ j : ℕ,
      ∫⁻ x, ‖(F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ ≤
        ∑' k : ℕ, if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0 := by
    intro j
    let S : Lp 𝕜 2 μ := ∑ k ∈ Finset.range (2 ^ j), c k • ψ k
    have hae :
        (fun x ↦ ((F - S : Lp 𝕜 2 μ) : D → 𝕜) x) =ᵐ[μ]
          fun x ↦ (F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x := by
      have hsub := Lp.coeFn_sub F S
      have hsum := Lp.coeFn_fun_finsetSum (Finset.range (2 ^ j)) (fun k ↦ c k • ψ k)
      have hsmul : ∀ᵐ x ∂μ, ∀ k : ℕ, (c k • ψ k : Lp 𝕜 2 μ) x = c k * (ψ k : D → 𝕜) x :=
        ae_all_iff.mpr fun k ↦ by
          filter_upwards [Lp.coeFn_smul (c k) (ψ k)] with x hx
          simpa only [Pi.smul_apply, smul_eq_mul] using hx
      filter_upwards [hsub, hsum, hsmul] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hx3 k
    have hlin :
        ∫⁻ x, ‖(F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ =
          ∫⁻ x, ‖((F - S : Lp 𝕜 2 μ) : D → 𝕜) x‖ₑ ^ 2 ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [← hx]
    have hnorm2 : ∫⁻ x, ‖((F - S : Lp 𝕜 2 μ) : D → 𝕜) x‖ₑ ^ 2 ∂μ = ‖F - S‖ₑ ^ 2 := by
      have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := μ)
        (f := ((F - S : Lp 𝕜 2 μ) : D → 𝕜)) (p := (2 : ℝ≥0)) two_ne_zero
        (Lp.aestronglyMeasurable _)
      have hp' : (eLpNorm ((F - S : Lp 𝕜 2 μ) : D → 𝕜) 2 μ) ^ (2 : ℕ) =
          ∫⁻ x, ‖((F - S : Lp 𝕜 2 μ) : D → 𝕜) x‖ₑ ^ 2 ∂μ := by
        simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using hp
      rw [← hp', Lp.eNorm_def]
    rw [hlin, hnorm2]
    exact enorm_tsum_sub_range_sq_le hψ hc_sq (2 ^ j)
  have hsum_le :
      (∑' j : ℕ, ∫⁻ x, ‖(F : D → 𝕜) x -
          ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ) ≤
        ∑' k : ℕ, ∑' j : ℕ, (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0) := by
    calc
      (∑' j : ℕ, ∫⁻ x, ‖(F : D → 𝕜) x -
          ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ ^ 2 ∂μ)
          ≤ ∑' j : ℕ, ∑' k : ℕ, (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0) :=
        tsum_le_tsum hj_le
      _ = ∑' k : ℕ, ∑' j : ℕ, (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0) := tsum_comm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 2 / Real.log 2 ^ 2
  have hC : 0 ≤ C := by positivity
  have hinner : ∀ k : ℕ,
      ∑' j : ℕ, (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0) ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : ∀ j : ℕ, ¬ (2 ^ j ≤ 0) := fun j ↦ Nat.not_le.mpr (pow_pos zero_lt_two j)
      simp [h0]
    · have hsub : ∀ j : ℕ, 2 ^ j ≤ k → j ∈ Finset.range (Nat.log 2 k + 1) := by
        intro j hj
        rw [Finset.mem_range, Nat.lt_succ_iff]
        by_contra hgt
        have hlt : Nat.log 2 k + 1 ≤ j := Nat.lt_of_not_ge hgt
        have hpow_le : 2 ^ (Nat.log 2 k + 1) ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hlt
        have hlt_pow := Nat.lt_pow_succ_log_self one_lt_two k
        omega
      have htsum_le :
          ∑' j : ℕ, (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0) ≤
            ∑ j ∈ Finset.range (Nat.log 2 k + 1), ‖c k‖ₑ ^ 2 := by
        calc
          ∑' j : ℕ, (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0)
              = ∑ j ∈ Finset.range (Nat.log 2 k + 1),
                  (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0) := by
            refine tsum_eq_sum fun j hj ↦ ?_
            have hnot : ¬ (2 ^ j ≤ k) := fun h ↦ hj (hsub j h)
            simp only [hnot, ↓reduceIte]
          _ ≤ ∑ j ∈ Finset.range (Nat.log 2 k + 1), ‖c k‖ₑ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs <;> simp
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htsum_le
      have hpow_k : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by
        have hnat : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk.ne'
        exact_mod_cast hnat.trans (Nat.le_add_right k 2)
      have hlog_k : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log ((k : ℝ) + 2) := by
        have h1 := Real.log_le_log (by positivity) hpow_k
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h1
      have hlog2_k : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hlin_log : ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log ((k : ℝ) + 2) := by
        push_cast
        linarith
      have hsq_log : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ C * Real.log ((k : ℝ) + 2) ^ 2 := by
        have hnonneg_log : 0 ≤ Real.log ((k : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hmul := mul_le_mul hlin_log hlog2_k hlog2.le (by positivity)
        have hmul' : ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 ^ 2 ≤
            2 * Real.log ((k : ℝ) + 2) ^ 2 := by linarith [hnonneg_log]
        dsimp only [C]
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2 2)]
        linarith
      have hreal_mul : ((Nat.log 2 k + 1 : ℕ) : ℝ) * ‖c k‖ ^ 2 ≤
          C * (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
        calc
          ((Nat.log 2 k + 1 : ℕ) : ℝ) * ‖c k‖ ^ 2
              ≤ (C * Real.log ((k : ℝ) + 2) ^ 2) * ‖c k‖ ^ 2 := by gcongr
          _ = C * (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by ring
      have hof := ENNReal.ofReal_le_ofReal hreal_mul
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul hC] at hof
      exact htsum_le.trans hof
  refine hsum_le.trans_lt ?_
  calc
    ∑' k : ℕ, ∑' j : ℕ, (if 2 ^ j ≤ k then ‖c k‖ₑ ^ 2 else 0)
        ≤ ∑' k : ℕ, ENNReal.ofReal C * ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :=
      tsum_le_tsum hinner
    _ = ENNReal.ofReal C * ∑' k : ℕ, ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :=
      ENNReal.tsum_mul_left
    _ < ∞ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hc]
      exact ENNReal.ofReal_lt_top

private lemma lintegral_tsum_osc_dyadic_lt_top {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜}
    (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    ∑' j : ℕ, ∫⁻ x,
      (⨆ m ≤ 2 ^ j, ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ < ∞ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 4 / Real.log 2 ^ 2
  have hC : 0 ≤ C := by positivity
  have hj_le : ∀ j : ℕ,
      ∫⁻ x, (⨆ m ≤ 2 ^ j, ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m),
          c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ ≤
        ENNReal.ofReal C * ∑ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
          ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
    intro j
    have hmax := lintegral_dyadicMax_sq_le hψ c (2 ^ j) j
    rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring] at hmax
    have hterm : ∀ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
        ((j + 1 : ℝ≥0∞) ^ 2) * ‖c k‖ₑ ^ 2 ≤
          ENNReal.ofReal C * ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
      intro k hk
      have hpow_k : ((2 ^ j : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by
        have hnat : 2 ^ j ≤ k := (Finset.mem_Ico.mp hk).1
        exact_mod_cast hnat.trans (Nat.le_add_right k 2)
      have hlog_k : (j : ℝ) * Real.log 2 ≤ Real.log ((k : ℝ) + 2) := by
        have h1 := Real.log_le_log (by positivity) hpow_k
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h1
      have hlog2_k : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hlin : ((j + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log ((k : ℝ) + 2) := by
        push_cast
        linarith
      have hj_sq : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ C * Real.log ((k : ℝ) + 2) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlin 2
        have hsq' : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 ^ 2 ≤ 4 * Real.log ((k : ℝ) + 2) ^ 2 := by
          linarith
        dsimp only [C]
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2 2)]
        linarith
      have hreal : ((j + 1 : ℕ) : ℝ) ^ 2 * ‖c k‖ ^ 2 ≤
          C * (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
        calc
          ((j + 1 : ℕ) : ℝ) ^ 2 * ‖c k‖ ^ 2
              ≤ (C * Real.log ((k : ℝ) + 2) ^ 2) * ‖c k‖ ^ 2 := by gcongr
          _ = C * (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by ring
      have hof := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul hC] at hof
      exact hof
    calc
      ∫⁻ x, (⨆ m ≤ 2 ^ j, ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m),
          c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ
          ≤ ((j + 1 : ℝ≥0∞) ^ 2) * ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ‖c k‖ₑ ^ 2 := hmax
      _ = ∑ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
            ((j + 1 : ℝ≥0∞) ^ 2) * ‖c k‖ₑ ^ 2 :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
            ENNReal.ofReal C * ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :=
        Finset.sum_le_sum hterm
      _ = ENNReal.ofReal C * ∑ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
            ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
        rw [Finset.mul_sum]
  have hsum_dyadic :
      ∑' j : ℕ, ∑ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
          ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := by
    let g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2)
    have hdisj : ∀ J : ℕ,
        ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g k =
          ∑ k ∈ Finset.Ico 1 (2 ^ J), g k := by
      intro J
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Finset.sum_range_succ, ih]
        exact Finset.sum_Ico_consecutive g (Nat.one_le_pow J 2 zero_lt_two)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ J))
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun J ↦ ?_
    rw [hdisj J]
    exact sum_le_tsum (Finset.Ico 1 (2 ^ J))
  calc
    (∑' j : ℕ, ∫⁻ x, (⨆ m ≤ 2 ^ j, ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m),
        c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2 ∂μ)
        ≤ ∑' j : ℕ, ENNReal.ofReal C * ∑ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
            ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :=
      tsum_le_tsum hj_le
    _ = ENNReal.ofReal C * ∑' j : ℕ, ∑ k ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ),
          ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * ∑' k : ℕ, ENNReal.ofReal (Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :=
      by gcongr
    _ < ∞ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hc]
      exact ENNReal.ofReal_lt_top

private lemma tendsto_zero_of_tsum_sq_lt_top {f : ℕ → ℝ≥0∞} (hf : ∑' j : ℕ, f j ^ 2 < ∞) :
    Tendsto f atTop (𝓝 0) := by
  have hsq : Tendsto (fun j ↦ f j ^ 2) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hf.ne
  rw [ENNReal.tendsto_atTop_zero] at hsq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq (ε ^ 2) (by positivity)
  refine ⟨N, fun j hj ↦ ?_⟩
  have h := hN j hj
  by_contra hgt
  have hlt : ε < f j := lt_of_not_ge hgt
  have hsq_lt : ε ^ 2 < f j ^ 2 := ENNReal.pow_lt_pow_left two_ne_zero hlt
  exact not_lt_of_ge h hsq_lt

/-- **Rademacher–Menchov Almost-Everywhere Convergence (to `L²` sum):**
if `ψ : ℕ → Lp 𝕜 2 μ` is orthonormal and `Summable (fun k ↦ Real.log (k + 2) ^ 2 * ‖c k‖ ^ 2)`,
then the partial sums `∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x` converge `μ`-almost
everywhere to `(∑' k : ℕ, c k • ψ k : Lp 𝕜 2 μ) x`. Valid without `[SigmaFinite μ]`. -/
theorem rademacherMenchov_ae_tendsto_tsum {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜}
    (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x)
      atTop (𝓝 ((∑' k : ℕ, c k • ψ k : Lp 𝕜 2 μ) x)) := by
  let F : Lp 𝕜 2 μ := ∑' k : ℕ, c k • ψ k
  let tailErr : ℕ → D → ℝ≥0∞ := fun j x ↦
    ‖(F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ ^ 2
  let oscErr : ℕ → D → ℝ≥0∞ := fun j x ↦
    (⨆ m ≤ 2 ^ j, ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m), c k * (ψ k : D → 𝕜) x‖ₑ) ^ 2
  have htail_meas : ∀ j : ℕ, AEMeasurable (tailErr j) μ := fun j ↦
    ((Lp.aestronglyMeasurable F).sub
      (Finset.aestronglyMeasurable_fun_sum (Finset.range (2 ^ j))
        fun k _ ↦ (Lp.aestronglyMeasurable (ψ k)).const_mul (c k))).eNorm.pow_const 2
  have hosc_meas : ∀ j : ℕ, AEMeasurable (oscErr j) μ := fun j ↦ by
    have hm := (aestronglyMeasurable_iSup_norm_Ico ψ c (2 ^ j) (2 ^ j)).eNorm.pow_const 2
    refine hm.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [oscErr]
    rw [enorm_iSup_norm_Ico]
  have hae_tail : ∀ᵐ x ∂μ, ∑' j : ℕ, tailErr j x < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum htail_meas) ?_
    rw [lintegral_tsum htail_meas]
    exact (lintegral_tsum_tail_dyadic_lt_top hψ hc).ne
  have hae_osc : ∀ᵐ x ∂μ, ∑' j : ℕ, oscErr j x < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum hosc_meas) ?_
    rw [lintegral_tsum hosc_meas]
    exact (lintegral_tsum_osc_dyadic_lt_top hψ hc).ne
  filter_upwards [hae_tail, hae_osc] with x htx hox
  have htend_tail : Tendsto
      (fun j ↦ ‖(F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ)
      atTop (𝓝 0) :=
    tendsto_zero_of_tsum_sq_lt_top htx
  have htend_osc : Tendsto
      (fun j ↦ ⨆ m ≤ 2 ^ j, ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m), c k * (ψ k : D → 𝕜) x‖ₑ)
      atTop (𝓝 0) :=
    tendsto_zero_of_tsum_sq_lt_top hox
  have htend_log : Tendsto (fun N : ℕ ↦ Nat.log 2 N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨2 ^ K, fun N hN ↦ ?_⟩
    exact Nat.le_log_of_pow_le one_lt_two hN
  have hcomb : Tendsto
      (fun N : ℕ ↦
        ‖(F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ Nat.log 2 N), c k * (ψ k : D → 𝕜) x‖ₑ +
        ⨆ m ≤ 2 ^ Nat.log 2 N, ‖∑ k ∈ Finset.Ico (2 ^ Nat.log 2 N) (2 ^ Nat.log 2 N + m),
          c k * (ψ k : D → 𝕜) x‖ₑ)
      atTop (𝓝 (0 + 0)) :=
    (htend_tail.comp htend_log).add (htend_osc.comp htend_log)
  rw [zero_add, ENNReal.tendsto_nhds_zero] at hcomb
  simp_rw [eventually_atTop] at hcomb
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hcomb (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN0 : N₀ ≤ N := (le_max_left N₀ 1).trans hN
  set j : ℕ := Nat.log 2 N
  have hj1 : 2 ^ j ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hj2 : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have hm_le : N - 2 ^ j ≤ 2 ^ j := by
    have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    omega
  have hsplit :
      (∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x) =
        (∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x) +
          ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + (N - 2 ^ j)), c k * (ψ k : D → 𝕜) x := by
    rw [Nat.add_sub_of_le hj1, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le (2 ^ j)) hj1).symm
  have hle :
      ‖(∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x) - (F : D → 𝕜) x‖ₑ ≤
        ‖(F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x‖ₑ +
        ⨆ m ≤ 2 ^ j, ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m), c k * (ψ k : D → 𝕜) x‖ₑ := by
    have hsub :
        (∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x) - (F : D → 𝕜) x =
          -((F : D → 𝕜) x - ∑ k ∈ Finset.range (2 ^ j), c k * (ψ k : D → 𝕜) x) +
            ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + (N - 2 ^ j)), c k * (ψ k : D → 𝕜) x := by
      rw [hsplit]
      ring
    rw [hsub]
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_neg]
    gcongr
    exact le_iSup₂ (f := fun m (_ : m ≤ 2 ^ j) ↦
      ‖∑ k ∈ Finset.Ico (2 ^ j) (2 ^ j + m), c k * (ψ k : D → 𝕜) x‖ₑ) (N - 2 ^ j) hm_le
  have hof : ENNReal.ofReal ‖(∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x) - (F : D → 𝕜) x‖ ≤
      ENNReal.ofReal (ε / 2) := by
    rw [ofReal_norm]
    exact hle.trans (hN₀ N hN0)
  rw [dist_eq_norm]
  exact ((ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hof).trans_lt (half_lt_self hε)

/-- **Rademacher–Menchov Almost-Everywhere Convergence (existential limit):**
if `ψ : ℕ → Lp 𝕜 2 μ` is orthonormal and `Summable (fun k ↦ Real.log (k + 2) ^ 2 * ‖c k‖ ^ 2)`,
then `∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x` converges for `μ`-almost every `x : D`. -/
theorem rademacherMenchov_ae_tendsto {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜}
    (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, ∃ L : 𝕜, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x)
      atTop (𝓝 L) := by
  filter_upwards [rademacherMenchov_ae_tendsto_tsum hψ hc] with x hx
  exact ⟨_, hx⟩

/-- **Rademacher–Menchov Almost-Everywhere Cauchy Criterion:**
under the hypotheses of `rademacherMenchov_ae_tendsto`, the sequence of partial sums is `μ`-almost
everywhere Cauchy. -/
theorem rademacherMenchov_ae_cauchySeq {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D}
    {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜}
    (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x) := by
  filter_upwards [rademacherMenchov_ae_tendsto_tsum hψ hc] with x hx
  exact hx.cauchySeq

/-- Any `μ`-a.e. pointwise limit `L : D → 𝕜` of the Rademacher–Menchov partial sums coincides
`μ`-a.e. with `(∑' k : ℕ, c k • ψ k : Lp 𝕜 2 μ)`. -/
theorem rademacherMenchov_ae_eq_tsum_of_ae_tendsto {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ)
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2)
    {L : D → 𝕜}
    (hL : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x)
      atTop (𝓝 (L x))) :
    L =ᵐ[μ] (∑' k : ℕ, c k • ψ k : Lp 𝕜 2 μ) := by
  filter_upwards [hL, rademacherMenchov_ae_tendsto_tsum hψ hc] with x hxL hxF
  exact tendsto_nhds_unique hxL hxF

/-- If `f : Lp 𝕜 2 μ` has `L²` expansion `HasSum (fun k ↦ c k • ψ k) f` with Rademacher–Menchov
weights `hc`, then the partial sums converge `μ`-a.e. to `(f : D → 𝕜) x`. -/
theorem rademacherMenchov_ae_tendsto_of_hasSum_Lp {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ)
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2)
    {f : Lp 𝕜 2 μ} (hf : HasSum (fun k : ℕ ↦ c k • ψ k) f) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x)
      atTop (𝓝 ((f : D → 𝕜) x)) := by
  simpa only [hf.tsum_eq] using rademacherMenchov_ae_tendsto_tsum hψ hc

/-- **Orthonormality of `MemLp` Representatives:** a sequence `ψ : ℕ → D → 𝕜` of square-integrable
functions embeds as an orthonormal sequence in `Lp 𝕜 2 μ` if and only if each `ψ k` has unit `L²`
norm squared and distinct `ψ j`, `ψ k` have vanishing `L²` inner product integral. -/
theorem orthonormal_toLp_iff {D 𝕜 : Type*} [RCLike 𝕜] {mD : MeasurableSpace D} {μ : Measure D}
    {ψ : ℕ → D → 𝕜} (hψ_mem : ∀ k : ℕ, MemLp (ψ k) 2 μ) :
    Orthonormal 𝕜 (fun k : ℕ ↦ (hψ_mem k).toLp (ψ k)) ↔
      (∀ k : ℕ, ∫ x, ‖ψ k x‖ ^ 2 ∂μ = 1) ∧
        Pairwise (fun j k ↦ ∫ x, ⟪ψ j x, ψ k x⟫_𝕜 ∂μ = 0) := by
  have hinner : ∀ j k : ℕ,
      ⟪(hψ_mem j).toLp (ψ j), (hψ_mem k).toLp (ψ k)⟫_𝕜 = ∫ x, ⟪ψ j x, ψ k x⟫_𝕜 ∂μ := by
    intro j k
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hψ_mem j).coeFn_toLp, (hψ_mem k).coeFn_toLp] with x hj hk
    rw [hj, hk]
  have hnorm : ∀ k : ℕ, ‖(hψ_mem k).toLp (ψ k)‖ ^ 2 = ∫ x, ‖ψ k x‖ ^ 2 ∂μ := by
    intro k
    have hre := congrArg RCLike.re (hinner k k)
    rw [← norm_sq_eq_re_inner] at hre
    rw [hre]
    have hint : Integrable (fun x ↦ ⟪ψ k x, ψ k x⟫_𝕜) μ := by
      refine (L2.integrable_inner ((hψ_mem k).toLp (ψ k)) ((hψ_mem k).toLp (ψ k))).congr ?_
      filter_upwards [(hψ_mem k).coeFn_toLp] with x hx
      rw [hx]
    rw [← RCLike.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm RCLike.reCLM hint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [inner_self_eq_norm_sq_to_K]
  constructor
  · intro ho
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [← hnorm k, ho.norm_eq_one k, one_pow]
    · dsimp only
      rw [← hinner j k]
      exact ho.inner_eq_zero hjk
  · rintro ⟨h1, h0⟩
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · have hsq : ‖(hψ_mem k).toLp (ψ k)‖ ^ 2 = 1 ^ 2 := by rw [hnorm k, h1 k, one_pow]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    · dsimp only
      rw [hinner j k]
      exact h0 hjk

/-- **Rademacher–Menchov Almost-Everywhere Convergence (raw functions, `tsum` limit):**
raw-function version for `ψ : ℕ → D → 𝕜` satisfying `MemLp (ψ k) 2 μ` and `L²(μ)`
orthonormality, with limit `(∑' k : ℕ, c k • (hψ_mem k).toLp (ψ k) : Lp 𝕜 2 μ) x`. -/
theorem rademacherMenchov_ae_tendsto_tsum_of_memLp {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → D → 𝕜}
    (hψ_mem : ∀ k : ℕ, MemLp (ψ k) 2 μ)
    (hψ_norm : ∀ k : ℕ, ∫ x, ‖ψ k x‖ ^ 2 ∂μ = 1)
    (hψ_ortho : Pairwise (fun j k ↦ ∫ x, ⟪ψ j x, ψ k x⟫_𝕜 ∂μ = 0))
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * ψ k x)
      atTop (𝓝 ((∑' k : ℕ, c k • (hψ_mem k).toLp (ψ k) : Lp 𝕜 2 μ) x)) := by
  have ho : Orthonormal 𝕜 (fun k : ℕ ↦ (hψ_mem k).toLp (ψ k)) :=
    (orthonormal_toLp_iff hψ_mem).mpr ⟨hψ_norm, hψ_ortho⟩
  have hae_repr : ∀ᵐ x ∂μ, ∀ k : ℕ, ((hψ_mem k).toLp (ψ k) : D → 𝕜) x = ψ k x :=
    ae_all_iff.mpr fun k ↦ (hψ_mem k).coeFn_toLp
  filter_upwards [rademacherMenchov_ae_tendsto_tsum ho hc, hae_repr] with x hx hrepr
  have hfun :
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * ψ k x) =
        fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * ((hψ_mem k).toLp (ψ k) : D → 𝕜) x := by
    ext N
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrepr k]
  rwa [hfun]

/-- **Rademacher–Menchov Almost-Everywhere Convergence (raw functions, existential limit):**
raw-function version for `ψ : ℕ → D → 𝕜` satisfying `MemLp (ψ k) 2 μ` and `L²(μ)`
orthonormality. -/
theorem rademacherMenchov_ae_tendsto_of_memLp {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → D → 𝕜}
    (hψ_mem : ∀ k : ℕ, MemLp (ψ k) 2 μ)
    (hψ_norm : ∀ k : ℕ, ∫ x, ‖ψ k x‖ ^ 2 ∂μ = 1)
    (hψ_ortho : Pairwise (fun j k ↦ ∫ x, ⟪ψ j x, ψ k x⟫_𝕜 ∂μ = 0))
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, ∃ L : 𝕜, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * ψ k x) atTop (𝓝 L) := by
  filter_upwards [rademacherMenchov_ae_tendsto_tsum_of_memLp hψ_mem hψ_norm hψ_ortho hc] with
    x hx
  exact ⟨_, hx⟩

/-- The linear weight condition `Summable (fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)` implies the
Rademacher–Menchov logarithmic weight condition
`Summable (fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2)`. -/
theorem summable_log_sq_mul_norm_sq_of_summable_nat_mul_sq {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2) :
    Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) ^ 2 * ‖c k‖ ^ 2 := by
  rw [← summable_nat_add_iff 1] at hc ⊢
  have hle : ∀ k : ℕ,
      Real.log (((k + 1 : ℕ) : ℝ) + 2) ^ 2 * ‖c (k + 1)‖ ^ 2 ≤
        12 * (((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ ^ 2) := by
    intro k
    have hx : 1 ≤ ((k + 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : 1 ≤ k + 1 + 2)
    have hlog := log_sq_le_of_pos hx (by positivity : (0 : ℝ) < 1 / 2)
    have hpow : (((k + 1 : ℕ) : ℝ) + 2) ^ (2 * (1 / 2 : ℝ)) = ((k + 1 : ℕ) : ℝ) + 2 := by
      simp
    rw [hpow] at hlog
    have hlin : ((k + 1 : ℕ) : ℝ) + 2 ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlog12 : Real.log (((k + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ 12 * ((k + 1 : ℕ) : ℝ) := by
      calc
        Real.log (((k + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
            (1 / (1 / 2 : ℝ)) ^ 2 * (((k + 1 : ℕ) : ℝ) + 2) := hlog
        _ = 4 * (((k + 1 : ℕ) : ℝ) + 2) := by norm_num
        _ ≤ 4 * (3 * ((k + 1 : ℕ) : ℝ)) := by gcongr
        _ = 12 * ((k + 1 : ℕ) : ℝ) := by ring
    calc
      Real.log (((k + 1 : ℕ) : ℝ) + 2) ^ 2 * ‖c (k + 1)‖ ^ 2
          ≤ (12 * ((k + 1 : ℕ) : ℝ)) * ‖c (k + 1)‖ ^ 2 := by gcongr
      _ = 12 * (((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ ^ 2) := by ring
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) hle (hc.mul_left 12)

/-- **Linear-Weight Rademacher–Menchov Convergence:** if
`Summable (fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)`, then the partial sums
`∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x` converge `μ`-almost everywhere to
`(∑' k : ℕ, c k • ψ k : Lp 𝕜 2 μ) x`. -/
theorem rademacherMenchov_ae_tendsto_of_summable_nat_mul_sq {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ)
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x)
      atTop (𝓝 ((∑' k : ℕ, c k • ψ k : Lp 𝕜 2 μ) x)) :=
  rademacherMenchov_ae_tendsto_tsum hψ (summable_log_sq_mul_norm_sq_of_summable_nat_mul_sq hc)

/-- **Linear-Weight Rademacher–Menchov Cauchy Criterion:** if
`Summable (fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)`, then the partial sums are `μ`-almost everywhere
Cauchy. -/
theorem rademacherMenchov_ae_cauchySeq_of_summable_nat_mul_sq {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ} (hψ : Orthonormal 𝕜 ψ)
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x) :=
  rademacherMenchov_ae_cauchySeq hψ (summable_log_sq_mul_norm_sq_of_summable_nat_mul_sq hc)

/-- **Linear-Weight Rademacher–Menchov Convergence (raw functions):** raw-function variant under
`Summable (fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)`. -/
theorem rademacherMenchov_ae_tendsto_of_summable_nat_mul_sq_of_memLp {D 𝕜 : Type*} [RCLike 𝕜]
    {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → D → 𝕜}
    (hψ_mem : ∀ k : ℕ, MemLp (ψ k) 2 μ)
    (hψ_norm : ∀ k : ℕ, ∫ x, ‖ψ k x‖ ^ 2 ∂μ = 1)
    (hψ_ortho : Pairwise (fun j k ↦ ∫ x, ⟪ψ j x, ψ k x⟫_𝕜 ∂μ = 0))
    {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * ψ k x)
      atTop (𝓝 ((∑' k : ℕ, c k • (hψ_mem k).toLp (ψ k) : Lp 𝕜 2 μ) x)) :=
  rademacherMenchov_ae_tendsto_tsum_of_memLp hψ_mem hψ_norm hψ_ortho
    (summable_log_sq_mul_norm_sq_of_summable_nat_mul_sq hc)

/-- **Linear-Weight Rademacher–Menchov Convergence (to an `L²` sum `f`):** if
`Summable (fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)` and `HasSum (fun k ↦ c k • ψ k) f` in `Lp 𝕜 2 μ`,
then the partial sums converge `μ`-almost everywhere to `(f : D → 𝕜) x`. -/
theorem rademacherMenchov_ae_tendsto_of_hasSum_Lp_of_summable_nat_mul_sq {D 𝕜 : Type*}
    [RCLike 𝕜] {mD : MeasurableSpace D} {μ : Measure D} {ψ : ℕ → Lp 𝕜 2 μ}
    (hψ : Orthonormal 𝕜 ψ) {c : ℕ → 𝕜} (hc : Summable fun k : ℕ ↦ (k : ℝ) * ‖c k‖ ^ 2)
    {f : Lp 𝕜 2 μ} (hf : HasSum (fun k : ℕ ↦ c k • ψ k) f) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * (ψ k : D → 𝕜) x)
      atTop (𝓝 ((f : D → 𝕜) x)) :=
  rademacherMenchov_ae_tendsto_of_hasSum_Lp hψ
    (summable_log_sq_mul_norm_sq_of_summable_nat_mul_sq hc) hf

end MeasureTheory
