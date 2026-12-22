module

public import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
public import PaperLib.Probability.RandomMatrixUniversality.DivisibleWigner

import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiAsymptotics
import PaperLib.Probability.RandomMatrixUniversality.DivisibleSpectralLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bulk Sine-Kernel Limit and Moment Bounds for Divisible Wigner Ensembles

Combines the deterministic Brézin--Hikami steepest-descent asymptotics
(`BrezinHikamiAsymptotics`) with the uniform local semicircle law and inner/outer resolvent
decomposition for `divisibleBase` and `divisibleWigner` (`DivisibleSpectralLaw`) to prove the two
reference-ensemble hypotheses required by `bulk_sine_kernel_universality_of_comparison`:

1. `divisibleWigner_bulk_tensor_universality`: bulk `k`-point Dyson sine-kernel correlation
   universality for `divisibleWigner (H N) (P N)` on compactly supported tensor-product test
   functions `x ↦ ∏ r, φ r (x r)`.
2. `divisibleWigner_bulk_resolvent_moment_bound`: uniform `k`-th moment bound for
   `Im m_{divisibleWigner}(E + i / (N ρ(E)))`.
-/

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Asymptotic parameter verification for `divisibleTime N = N^(-3/4)` -/

section DivisibleAsymptotics

private lemma tendsto_natCast_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-p)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma tendsto_bhAsympErr_divisibleTime {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) :
    let ρ := stdSemicircleDensity E
    let ρ₀ := Real.pi * ρ
    let η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
    Tendsto (fun N : ℕ ↦
      bhAsympErr N E (divisibleTime N) η₀ ((N : ℝ) + 1) (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))))
      atTop (nhds 0) := by
  intro ρ ρ₀ η₀
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀ : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hη₀ : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have h1 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) / ρ₀) atTop (nhds 0) := by
    simpa [mul_zero, zero_div] using
      ((tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 16)).const_mul (2 : ℝ)).div_const ρ₀
  have h2 : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * divisibleTime N)) atTop (nhds 0) := by
    refine (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [divisibleTime_def, Real.sqrt_eq_rpow,
      show (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 4) by
        rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num,
      ← Real.rpow_mul hN_pos.le, one_div ((N : ℝ) ^ _), ← Real.rpow_neg hN_pos.le]
    congr 1; norm_num
  have h3 : Tendsto (fun N : ℕ ↦
      (((N : ℝ) + 1) + |E| + 9) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4)) atTop (nhds 0) := by
    have hupper : Tendsto (fun N : ℕ ↦ ((|E| + 11) / η₀ ^ 4) * (N : ℝ) ^ (-(7 : ℝ) / 4))
        atTop (nhds 0) := by
      simpa [mul_zero, neg_div] using
        (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 7 / 4)).const_mul ((|E| + 11) / η₀ ^ 4)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
      positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
      have hnum : ((N : ℝ) + 1) + |E| + 9 ≤ (|E| + 11) * (N : ℝ) := by nlinarith [abs_nonneg E]
      calc (((N : ℝ) + 1) + |E| + 9) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4)
          ≤ ((|E| + 11) * (N : ℝ)) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4) := by gcongr
        _ = ((|E| + 11) / η₀ ^ 4) * ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-(3 : ℝ) / 4)) := by
            rw [divisibleTime_def, Real.rpow_neg_one]
            field_simp [hN_pos.ne', hη₀.ne']
        _ = ((|E| + 11) / η₀ ^ 4) * (N : ℝ) ^ (-(7 : ℝ) / 4) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
  have hsum : Tendsto (fun N : ℕ ↦
      (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) / ρ₀ +
        ((10 : ℝ) ^ 8 / ρ) * (1 / Real.sqrt ((N : ℝ) * divisibleTime N) +
          (((N : ℝ) + 1) + |E| + 9) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4)))
      atTop (nhds 0) := by
    simpa [add_zero, mul_zero] using h1.add ((h2.add h3).const_mul ((10 : ℝ) ^ 8 / ρ))
  refine hsum.congr fun N ↦ ?_
  rw [bhAsympErr_def]

private lemma eventually_divisible_bh_conditions {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (L : ℕ → ℝ) (hL_one : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hL_small : Tendsto (fun N : ℕ ↦
      (L N) ^ 2 / ((N : ℝ) * divisibleTime N * stdSemicircleDensity E ^ 2)) atTop (nhds 0)) :
    let ρ := stdSemicircleDensity E
    let ρ₀ := Real.pi * ρ
    let η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ≤ N ∧
      1 ≤ L N ∧
      divisibleTime N ≤ η₀ / 8 ∧
      Real.sqrt (divisibleTime N / (N : ℝ)) ≤ ((7 / 8 : ℝ) * ρ₀ / 4) * divisibleTime N ∧
      (L N) ^ 2 / ((N : ℝ) * divisibleTime N * ρ ^ 2) ≤ 1 / 9 ∧
      2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N +
        |Real.log ((7 / 8 : ℝ) * ρ₀ * divisibleTime N / (2 * ((N : ℝ) + 4)))| ≤
          η₀ ^ 2 / (4 * divisibleTime N) := by
  intro ρ ρ₀ η₀
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀ : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hρ₀_le1 : ρ₀ ≤ 1 := by
    calc ρ₀ = Real.pi * stdSemicircleDensity E := rfl
      _ ≤ Real.pi * Real.pi⁻¹ :=
          mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_inv_pi E) Real.pi_pos.le
      _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  have hη₀ : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hge2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ N := by
    filter_upwards [eventually_ge_atTop 2] with N hN; exact_mod_cast hN
  have ht_small : ∀ᶠ N : ℕ in atTop, divisibleTime N ≤ η₀ / 8 :=
    (tendsto_divisibleTime.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η₀ / 8)))
  have hδ_le : ∀ᶠ N : ℕ in atTop,
      Real.sqrt (divisibleTime N / (N : ℝ)) ≤ ((7 / 8 : ℝ) * ρ₀ / 4) * divisibleTime N := by
    have hpow := (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8)).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < (7 / 8 : ℝ) * ρ₀ / 4))
    filter_upwards [eventually_ge_atTop 1, hpow] with N hN hle
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq : Real.sqrt (divisibleTime N / (N : ℝ)) =
        (N : ℝ) ^ (-(1 / 8 : ℝ)) * divisibleTime N := by
      rw [divisibleTime_def, Real.sqrt_eq_rpow,
        show (N : ℝ) ^ (-(3 : ℝ) / 4) / (N : ℝ) = (N : ℝ) ^ (-(7 : ℝ) / 4) by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hle (divisibleTime_pos hN).le
  have hLt : ∀ᶠ N : ℕ in atTop, (L N) ^ 2 / ((N : ℝ) * divisibleTime N * ρ ^ 2) ≤ 1 / 9 :=
    hL_small.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))
  have hwing : ∀ᶠ N : ℕ in atTop,
      2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N +
        |Real.log ((7 / 8 : ℝ) * ρ₀ * divisibleTime N / (2 * ((N : ℝ) + 4)))| ≤
          η₀ ^ 2 / (4 * divisibleTime N) := by
    set C_log : ℝ := 4 * (80 / (7 * ρ₀)) ^ ((1 : ℝ) / 4)
    have hC_log_pos : 0 < C_log := by positivity
    have hlin_small : ∀ᶠ N : ℕ in atTop,
        2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N ≤ 1 := by
      have ht0 : Tendsto (fun N : ℕ ↦
          2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N) atTop (nhds 0) := by
        simpa [mul_zero, add_zero] using
          (tendsto_divisibleTime.const_mul (2 : ℝ)).add
            (tendsto_divisibleTime.const_mul (2 * ((9 / 8 : ℝ) * ρ₀) ^ 2))
      exact ht0.eventually (ge_mem_nhds zero_lt_one)
    have hratio : Tendsto (fun N : ℕ ↦
        (N : ℝ) ^ (-(3 : ℝ) / 4) + C_log * (N : ℝ) ^ (-(5 : ℝ) / 16)) atTop (nhds 0) := by
      have ha : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 : ℝ) / 4)) atTop (nhds 0) := by
        simpa [neg_div] using tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 3 / 4)
      have hb : Tendsto (fun N : ℕ ↦ C_log * (N : ℝ) ^ (-(5 : ℝ) / 16)) atTop (nhds 0) := by
        simpa [mul_zero, neg_div] using
          (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 5 / 16)).const_mul C_log
      simpa [add_zero] using ha.add hb
    have hratio_ev := hratio.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η₀ ^ 2 / 4))
    filter_upwards [eventually_ge_atTop 1, hlin_small, hratio_ev] with N hN hlin hrat
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
    have ht_le1 : divisibleTime N ≤ 1 := divisibleTime_le_one hN
    set u : ℝ := (7 / 8 : ℝ) * ρ₀ * divisibleTime N / (2 * ((N : ℝ) + 4))
    have hu_pos : 0 < u := by positivity
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]
      rw [div_le_one (by positivity)]
      have hnum : (7 / 8 : ℝ) * ρ₀ * divisibleTime N ≤ 1 := by nlinarith
      linarith
    have hlog_le : |Real.log u| ≤ C_log * (N : ℝ) ^ ((7 : ℝ) / 16) := by
      rw [abs_of_nonpos (Real.log_nonpos hu_pos.le hu_le1), ← Real.log_inv]
      have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
      have hlog_q : Real.log u⁻¹ ≤ 4 * (u⁻¹) ^ ((1 : ℝ) / 4) := by
        have hq_pos : 0 < (u⁻¹) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hinv_pos _
        have h1 := Real.log_le_sub_one_of_pos hq_pos
        rw [Real.log_rpow hinv_pos] at h1
        linarith
      have hinv_le : u⁻¹ ≤ (80 / (7 * ρ₀)) * (N : ℝ) ^ ((7 : ℝ) / 4) := by
        dsimp only [u]
        rw [inv_div, divisibleTime_def,
          show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by ring, Real.rpow_neg hN_pos.le,
          div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
        have hN4 : (N : ℝ) + 4 ≤ 5 * (N : ℝ) := by linarith
        have hrp : (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((7 : ℝ) / 4) := by
          rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
        calc 2 * ((N : ℝ) + 4) * (((7 / 8 : ℝ)⁻¹ * ρ₀⁻¹) * (N : ℝ) ^ ((3 : ℝ) / 4))
            ≤ 2 * (5 * (N : ℝ)) * (((7 / 8 : ℝ)⁻¹ * ρ₀⁻¹) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
          _ = (80 / (7 * ρ₀)) * ((N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by
              field_simp [hρ₀.ne']; ring
          _ = (80 / (7 * ρ₀)) * (N : ℝ) ^ ((7 : ℝ) / 4) := by rw [hrp]
      refine hlog_q.trans ?_
      have hrp := Real.rpow_le_rpow hinv_pos.le hinv_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le, show ((7 : ℝ) / 4) * (1 / 4) = 7 / 16 by norm_num] at hrp
      exact (mul_le_mul_of_nonneg_left hrp (by norm_num)).trans_eq (by dsimp only [C_log]; ring)
    have hrhs_eq : η₀ ^ 2 / (4 * divisibleTime N) = (η₀ ^ 2 / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [divisibleTime_def, show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring,
        Real.rpow_neg hN_pos.le]
      field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']
    rw [hrhs_eq]
    have hmul := mul_le_mul_of_nonneg_right hrat (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
    have hexp1 : (N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hN_pos, show -(3 : ℝ) / 4 + 3 / 4 = 0 by norm_num, Real.rpow_zero]
    have hexp2 :
        (N : ℝ) ^ (-(5 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((7 : ℝ) / 16) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    rw [add_mul, hexp1, mul_assoc, hexp2] at hmul
    linarith
  filter_upwards [hge2, hL_one, ht_small, hδ_le, hLt, hwing] with N h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma card_embedding_le_pow (k N : ℕ) :
    (Fintype.card (Fin k ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ k := by
  have hnat : Fintype.card (Fin k ↪ Fin N) ≤ N ^ k := by
    calc Fintype.card (Fin k ↪ Fin N)
        ≤ Fintype.card (Fin k → Fin N) :=
          Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
      _ = N ^ k := by simp
  exact_mod_cast hnat

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ k ≤ 2 ^ k * (max a b) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg ha hb) h1 k
  have h3 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb k]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

end DivisibleAsymptotics

/-! ### Section 2: Tensor-product bulk universality and resolvent moment bounds -/

public section

/-- **Bulk sine-kernel correlation universality on tensor products for `divisibleWigner`.**
Discharges the `hUniv` hypothesis of `bulk_sine_kernel_universality_of_comparison`. -/
theorem divisibleWigner_bulk_tensor_universality
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hT : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (k : ℕ) (hk : 1 ≤ k) (φ : Fin k → ℝ → ℝ)
    (hφ_cont : ∀ r, Continuous (φ r)) (hφ_supp : ∀ r, HasCompactSupport (φ r)) :
    Tendsto
      (fun n : ℕ ↦ ∫ ωg, empiricalCorrelationSum (divisibleWigner (H (n + 1)) (P (n + 1)) ωg)
        (isHermitian_divisibleWigner (hW (n + 1) (Nat.succ_pos n)).isHermitian (P (n + 1)) ωg)
        k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r))
        ∂((P (n + 1)).prod (gaussianMatrixMeasure (n + 1))))
      atTop (nhds (∫ x : Fin k → ℝ, (∏ r, φ r (x r)) * sineKernelCorrelation k x)) := by
  obtain ⟨hc₁, hc₁₂, hc₃, _, _, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def (H 1) (P 1) c₁ c₂ c₃).mp (hW 1 zero_lt_one)
  obtain ⟨hϑ, hB, _⟩ := (hasSubexpTail_def _ (P 1) ϑ B).mp (hT 1 zero_lt_one 0 0)
  set ρ := stdSemicircleDensity E
  set ρ₀ := Real.pi * ρ
  set η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀ : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hη₀_le1 : η₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let O : (Fin k → ℝ) → ℝ := fun x ↦ ∏ r, φ r (x r)
  have hO_cont : Continuous O := by fun_prop
  have hR_ex : ∀ r : Fin k, ∃ R : ℝ, ∀ u : ℝ, R < |u| → φ r u = 0 := fun r ↦ by
    obtain ⟨R, hR⟩ := (hφ_supp r).isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨R, fun u hu ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    linarith
  choose R_φ hR_φ using hR_ex
  set L_O : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ R_φ)
  have hLO_ge1 : 1 ≤ L_O := le_max_left _ _
  have hO_vanish : ∀ x : Fin k → ℝ, (∃ r, L_O < |x r|) → O x = 0 := by
    intro x ⟨r, hr⟩
    have hRr : R_φ r < |x r| :=
      lt_of_le_of_lt ((Finset.le_sup' R_φ (Finset.mem_univ r)).trans (le_max_right _ _)) hr
    exact Finset.prod_eq_zero (Finset.mem_univ r) (hR_φ r (x r) hRr)
  have hO_supp : HasCompactSupport O := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_pi_infinite fun _ ↦ isCompact_Icc (a := -L_O) (b := L_O)) fun x hx r ↦ ?_
    rw [Set.mem_Icc]
    have hle : |x r| ≤ L_O := by
      by_contra hgt
      push Not at hgt
      exact hx (hO_vanish x ⟨r, hgt⟩)
    exact abs_le.mp hle
  obtain ⟨M₀, hM₀⟩ := hO_cont.bounded_above_of_compact_support hO_supp
  set M_O : ℝ := max 0 M₀
  have hMO_nn : 0 ≤ M_O := le_max_left _ _
  have hO_bd : ∀ x, |O x| ≤ M_O := fun x ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ x).trans (le_max_right _ _)
  set I_sin : ℝ := ∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x
  obtain ⟨N₁, _, hspec⟩ := divisibleBase_good_spectral_event hc₁ hc₁₂ hc₃ hϑ hB hE
    (by positivity : (0 : ℝ) < (k : ℝ) + 2)
  have hLO_small : Tendsto (fun N : ℕ ↦
      L_O ^ 2 / ((N : ℝ) * divisibleTime N * ρ ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (L_O ^ 2 / ρ ^ 2) * (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      by simpa [mul_zero] using
        (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (L_O ^ 2 / ρ ^ 2)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [divisibleTime_def,
      show (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 4) by
        rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num,
      Real.rpow_neg hN_pos.le]
    field_simp [(Real.rpow_pos_of_pos hN_pos _).ne', hρ.ne']
  have hbh_ev := eventually_divisible_bh_conditions hE (fun _ ↦ L_O)
    (Eventually.of_forall fun _ ↦ hLO_ge1) hLO_small
  have herr_tend : Tendsto (fun N : ℕ ↦
      bhAsympErr N E (divisibleTime N) η₀ ((N : ℝ) + 1) (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))))
      atTop (nhds 0) := tendsto_bhAsympErr_divisibleTime hE
  set err : ℕ → ℝ := fun N ↦
    bhAsympErr N E (divisibleTime N) η₀ ((N : ℝ) + 1) (2 * (N : ℝ) ^ (-(1 / 16 : ℝ)))
  set B_seq : ℕ → ℝ := fun n ↦
    let N := n + 1
    (∫ x : Fin k → ℝ, |O x|) *
      ((Nat.factorial k : ℝ) * (k : ℝ) * (1 + err N) ^ k * err N) +
    M_O * (N : ℝ) ^ (-(2 : ℝ)) + |I_sin| * (N : ℝ) ^ (-((k : ℝ) + 2))
  have hB_tend : Tendsto B_seq atTop (nhds 0) := by
    have herr_s : Tendsto (fun n : ℕ ↦ err (n + 1)) atTop (nhds 0) :=
      herr_tend.comp (tendsto_add_atTop_nat 1)
    have hterm1 : Tendsto (fun n : ℕ ↦
        (∫ x : Fin k → ℝ, |O x|) *
          ((Nat.factorial k : ℝ) * (k : ℝ) * (1 + err (n + 1)) ^ k * err (n + 1)))
        atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 + err (n + 1)) ^ k) atTop (nhds ((1 + 0) ^ k)) :=
        (tendsto_const_nhds.add herr_s).pow k
      simpa using (((hpow.const_mul ((Nat.factorial k : ℝ) * (k : ℝ))).mul herr_s).const_mul
        (∫ x : Fin k → ℝ, |O x|))
    have hterm2 : Tendsto (fun n : ℕ ↦ M_O * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 1)).const_mul M_O
    have hterm3 : Tendsto (fun n : ℕ ↦ |I_sin| * ((n + 1 : ℕ) : ℝ) ^ (-((k : ℝ) + 2)))
        atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_natCast_rpow_neg (by positivity : (0 : ℝ) < (k : ℝ) + 2)).comp
          (tendsto_add_atTop_nat 1)).const_mul |I_sin|
    simpa [B_seq, add_zero] using (hterm1.add hterm2).add hterm3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_tend
  have hbh_s := (tendsto_add_atTop_nat 1).eventually hbh_ev
  filter_upwards [eventually_ge_atTop (max N₁ k), hbh_s] with n hn hcond
  set N : ℕ := n + 1
  have hN_pos : 0 < N := Nat.succ_pos n
  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge_N1 : N₁ ≤ N := (le_max_left N₁ k).trans (hn.trans (Nat.le_succ n))
  have hkN : k ≤ N := (le_max_right N₁ k).trans (hn.trans (Nat.le_succ n))
  obtain ⟨hN2, _, ht_small, hδ_le, hLt, ht_wing⟩ := hcond
  have hWn := hW N hN_pos
  have hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j :=
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hWn).2.2.2.2.1
  obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := hspec hN_ge_N1 hWn (hT N hN_pos)
  let f : Ω N × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦
    empiricalCorrelationSum (divisibleWigner (H N) (P N) ωg)
      (isHermitian_divisibleWigner hWn.isHermitian (P N) ωg) k E ρ O
  have hf_int : Integrable f ((P N).prod (gaussianMatrixMeasure N)) :=
    integrable_empiricalCorrelationSum (isHermitian_divisibleWigner hWn.isHermitian (P N))
      (measurable_divisibleWigner_apply hN_pos hH_meas (P N)) k E ρ hO_cont hO_supp
  rw [Real.norm_eq_abs]
  change |∫ ωg, f ωg ∂((P N).prod (gaussianMatrixMeasure N)) - I_sin| ≤ B_seq n
  rw [integral_prod f hf_int]
  have hinner_int : Integrable (fun ω ↦ ∫ g, f (ω, g) ∂gaussianMatrixMeasure N) (P N) :=
    hf_int.integral_prod_left
  have hsub_eq : (∫ ω, ∫ g, f (ω, g) ∂gaussianMatrixMeasure N ∂(P N)) - I_sin =
      ∫ ω, ((∫ g, f (ω, g) ∂gaussianMatrixMeasure N) - I_sin) ∂(P N) := by
    rw [integral_sub hinner_int (integrable_const I_sin), integral_const, probReal_univ, one_smul]
  rw [hsub_eq]
  set C_err : ℝ := (∫ x : Fin k → ℝ, |O x|) *
    ((Nat.factorial k : ℝ) * (k : ℝ) * (1 + err N) ^ k * err N)
  set C_bad : ℝ := (N : ℝ) ^ k * M_O + |I_sin|
  have hC_err_nn : 0 ≤ C_err := by
    have herr_nn : 0 ≤ err N := bhAsympErr_nonneg (divisibleTime_pos hN_pos).le (by positivity)
      (by positivity)
    have hOint_nn : 0 ≤ ∫ x : Fin k → ℝ, |O x| := integral_nonneg fun _ ↦ abs_nonneg _
    positivity
  have hC_bad_nn : 0 ≤ C_bad := by positivity
  have hpt : ∀ ω : Ω N,
      |(∫ g, f (ω, g) ∂gaussianMatrixMeasure N) - I_sin| ≤
        C_err + E_bad.indicator (fun _ ↦ C_bad) ω := by
    intro ω
    by_cases hmem : ω ∈ E_bad
    · rw [Set.indicator_of_mem hmem]
      have hbad : |(∫ g, f (ω, g) ∂gaussianMatrixMeasure N) - I_sin| ≤ C_bad := by
        have hfg_bd : ∀ g, |f (ω, g)| ≤ (N : ℝ) ^ k * M_O := fun g ↦
          (abs_empiricalCorrelationSum_le _ _ k E ρ hO_bd).trans
            (mul_le_mul_of_nonneg_right (card_embedding_le_pow k N) hMO_nn)
        have hfg_int : Integrable (fun g ↦ f (ω, g)) (gaussianMatrixMeasure N) :=
          integrable_empiricalCorrelationSum
            (fun g ↦ isHermitian_divisibleWigner hWn.isHermitian (P N) (ω, g))
            (fun i j ↦ (measurable_divisibleWigner_apply hN_pos hH_meas (P N) i j).comp
              (measurable_const.prodMk measurable_id)) k E ρ hO_cont hO_supp
        have hint_le : |∫ g, f (ω, g) ∂gaussianMatrixMeasure N| ≤ (N : ℝ) ^ k * M_O := by
          calc |∫ g, f (ω, g) ∂gaussianMatrixMeasure N|
              ≤ ∫ g, |f (ω, g)| ∂gaussianMatrixMeasure N := abs_integral_le_integral_abs
            _ ≤ ∫ _g, ((N : ℝ) ^ k * M_O) ∂gaussianMatrixMeasure N :=
                integral_mono hfg_int.abs (integrable_const _) hfg_bd
            _ = (N : ℝ) ^ k * M_O := by rw [integral_const, probReal_univ, one_smul]
        exact (abs_sub _ _).trans (add_le_add hint_le le_rfl)
      linarith
    · rw [Set.indicator_of_notMem hmem, add_zero]
      obtain ⟨ha_bd, hm_box, hm_saddle⟩ := hE_good ω hmem
      have hbh := abs_integral_empiricalCorrelationSum_add_gue_sub_sine_le hN_pos hk hkN
        (isHermitian_divisibleBase hWn.isHermitian (P N) ω) hE (divisibleTime_pos hN_pos)
        hη₀_pos hη₀_le1 hLO_ge1
        (by positivity : 0 < 2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) hN2 ha_bd ht_small hδ_le hLt ht_wing
        (by simpa [ρ, ρ₀, η₀] using hm_box)
        (by simpa [ρ, ρ₀, show (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) / 2 =
          (N : ℝ) ^ (-(1 / 16 : ℝ)) by ring] using hm_saddle)
        hO_cont hO_vanish
      simpa only [f, divisibleWigner_eq_add] using hbh
  have hmaj_int : Integrable (fun ω ↦ C_err + E_bad.indicator (fun _ ↦ C_bad) ω) (P N) :=
    (integrable_const C_err).add ((integrable_const C_bad).indicator hE_meas)
  calc |∫ ω, ((∫ g, f (ω, g) ∂gaussianMatrixMeasure N) - I_sin) ∂(P N)|
      ≤ ∫ ω, |(∫ g, f (ω, g) ∂gaussianMatrixMeasure N) - I_sin| ∂(P N) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (C_err + E_bad.indicator (fun _ ↦ C_bad) ω) ∂(P N) :=
        integral_mono (hinner_int.sub (integrable_const I_sin)).abs hmaj_int hpt
    _ = C_err + C_bad * (P N).real E_bad := by
        rw [integral_add (integrable_const C_err) ((integrable_const C_bad).indicator hE_meas),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
          smul_eq_mul, mul_comm]
    _ ≤ C_err + C_bad * (N : ℝ) ^ (-((k : ℝ) + 2)) := by gcongr
    _ = B_seq n := by
        dsimp only [B_seq, C_err, C_bad]
        have hrp : (N : ℝ) ^ k * (N : ℝ) ^ (-((k : ℝ) + 2)) = (N : ℝ) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_add hN_pos_r]; congr 1; ring
        rw [add_mul, mul_comm ((N : ℝ) ^ k) M_O, mul_assoc M_O, hrp]; ring

/-- **Uniform microscopic resolvent moment bound for `divisibleWigner`.**
Discharges the `hMoment` hypothesis of `bulk_sine_kernel_universality_of_comparison`. -/
theorem divisibleWigner_bulk_resolvent_moment_bound
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hT : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∫ ωg, ((resolventTransform
        ((divisibleWigner (H (n + 1)) (P (n + 1)) ωg).spectralMeasure
          (isHermitian_divisibleWigner (hW (n + 1) (Nat.succ_pos n)).isHermitian
            (P (n + 1)) ωg) : Measure ℝ)
        (bulkScaledZ E (n + 1) 0 1)).im) ^ k
        ∂((P (n + 1)).prod (gaussianMatrixMeasure (n + 1))) ≤ C := by
  obtain ⟨hc₁, hc₁₂, hc₃, _, _, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def (H 1) (P 1) c₁ c₂ c₃).mp (hW 1 zero_lt_one)
  obtain ⟨hϑ, hB, _⟩ := (hasSubexpTail_def _ (P 1) ϑ B).mp (hT 1 zero_lt_one 0 0)
  set ρ := stdSemicircleDensity E
  set ρ₀ := Real.pi * ρ
  set η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀ : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hη₀_le1 : η₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨C_out, hCout_pos, hev_out⟩ := divisibleWigner_outer_resolvent_moment_bound hW hT hE hk
  obtain ⟨N₁, _, hspec⟩ := divisibleBase_good_spectral_event hc₁ hc₁₂ hc₃ hϑ hB hE
    (by positivity : (0 : ℝ) < (k : ℝ) + 2)
  set L_fn : ℕ → ℝ := fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 16)
  set Lp_fn : ℕ → ℝ := fun N ↦ L_fn N + 1
  have hLp_one : ∀ᶠ N : ℕ in atTop, 1 ≤ Lp_fn N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (1 : ℝ) ≤ L_fn N :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by norm_num)
    dsimp only [Lp_fn]; linarith
  have hLp_small : Tendsto (fun N : ℕ ↦
      (Lp_fn N) ^ 2 / ((N : ℝ) * divisibleTime N * ρ ^ 2)) atTop (nhds 0) := by
    have hupper : Tendsto (fun N : ℕ ↦ (4 / ρ ^ 2) * (N : ℝ) ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_natCast_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (4 / ρ ^ 2)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
      positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hL1 : (1 : ℝ) ≤ L_fn N := Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by norm_num)
      have hLp_le : Lp_fn N ≤ 2 * L_fn N := by dsimp only [Lp_fn]; linarith
      have hsq : (Lp_fn N) ^ 2 ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 8) := by
        have h1 : (Lp_fn N) ^ 2 ≤ (2 * L_fn N) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hLp_le 2
        refine h1.trans_eq ?_
        dsimp only [L_fn]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 16)) 2, ← Real.rpow_mul hN_pos.le]
        norm_num
      have hden : (N : ℝ) * divisibleTime N = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [divisibleTime_def, ← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
      rw [hden]
      calc (Lp_fn N) ^ 2 / ((N : ℝ) ^ ((1 : ℝ) / 4) * ρ ^ 2)
          ≤ (4 * (N : ℝ) ^ ((1 : ℝ) / 8)) / ((N : ℝ) ^ ((1 : ℝ) / 4) * ρ ^ 2) := by gcongr
        _ = (4 / ρ ^ 2) * ((N : ℝ) ^ ((1 : ℝ) / 8) / (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = (4 / ρ ^ 2) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_sub hN_pos]; congr 2; norm_num
  have hbh_ev := eventually_divisible_bh_conditions hE Lp_fn hLp_one hLp_small
  have herr_le1_ev : ∀ᶠ N : ℕ in atTop,
      bhAsympErr N E (divisibleTime N) η₀ ((N : ℝ) + 1) (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) ≤ 1 :=
    (tendsto_bhAsympErr_divisibleTime hE).eventually (ge_mem_nhds zero_lt_one)
  set C_in : ℝ := ρ ^ k *
    (∑ m ∈ Finset.Icc 1 k, (k : ℝ) ^ k * ((Nat.factorial m : ℝ) * (2 * Real.pi) ^ m)) + ρ ^ k
  set C_tot : ℝ := 2 ^ k * (C_in + C_out) + 1
  have hCin_nn : 0 ≤ C_in := by
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 k,
        (k : ℝ) ^ k * ((Nat.factorial m : ℝ) * (2 * Real.pi) ^ m) :=
      Finset.sum_nonneg fun m _ ↦ by positivity
    positivity
  refine ⟨C_tot, by positivity, ?_⟩
  have hbh_s := (tendsto_add_atTop_nat 1).eventually hbh_ev
  have herr_s := (tendsto_add_atTop_nat 1).eventually herr_le1_ev
  filter_upwards [eventually_ge_atTop (max N₁ k), hbh_s, herr_s, hev_out]
    with n hn hcond herr_le1 hout_le
  set N : ℕ := n + 1
  have hN_pos : 0 < N := Nat.succ_pos n
  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_pos
  have hN_ge_N1 : N₁ ≤ N := (le_max_left N₁ k).trans (hn.trans (Nat.le_succ n))
  have hkN : k ≤ N := (le_max_right N₁ k).trans (hn.trans (Nat.le_succ n))
  obtain ⟨hN2, hLp_ge1, ht_small, hδ_le, hLt, ht_wing⟩ := hcond
  have hL_ge1 : 1 ≤ L_fn N := Real.one_le_rpow hN1 (by norm_num)
  have hL_pos : 0 < L_fn N := lt_of_lt_of_le zero_lt_one hL_ge1
  have hWn := hW N hN_pos
  have hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j :=
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hWn).2.2.2.2.1
  have hDW_herm : ∀ ωg, (divisibleWigner (H N) (P N) ωg).IsHermitian :=
    isHermitian_divisibleWigner hWn.isHermitian (P N)
  have hDW_meas : ∀ i j : Fin N, Measurable fun ωg ↦ divisibleWigner (H N) (P N) ωg i j :=
    measurable_divisibleWigner_apply hN_pos hH_meas (P N)
  obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := hspec hN_ge_N1 hWn (hT N hN_pos)
  set μ := (P N).prod (gaussianMatrixMeasure N)
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure (P N) _
  let w_val : ℝ → ℝ := fun u ↦ bulkCutoff (L_fn N) u / (u ^ 2 + 1)
  have hw_cont : Continuous w_val :=
    (continuous_bulkCutoff (L_fn N)).div ((continuous_pow 2).add continuous_const)
      fun u ↦ by positivity
  have hw_nn : ∀ u, 0 ≤ w_val u := fun u ↦ div_nonneg (bulkCutoff_nonneg _ u) (by positivity)
  have hw_le1 : ∀ u, w_val u ≤ 1 := fun u ↦
    (div_le_one (by positivity)).mpr ((bulkCutoff_le_one _ u).trans (by nlinarith [sq_nonneg u]))
  let S_in : Ω N × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦
    ρ * ∑ j : Fin N, w_val ((N : ℝ) * ρ *
      ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E))
  let S_out : Ω N × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦
    (2 / L_fn N) * (resolventTransform
      ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hDW_herm ωg) : Measure ℝ)
      (⟨E, L_fn N / ((N : ℝ) * ρ)⟩ : ℂ)).im
  have hSin_nn : ∀ ωg, 0 ≤ S_in ωg := fun ωg ↦
    mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ hw_nn _)
  have hSin_le : ∀ ωg, S_in ωg ≤ ρ * (N : ℝ) := fun ωg ↦ by
    have hsum : ∑ j : Fin N, w_val ((N : ℝ) * ρ *
        ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ≤ (N : ℝ) := by
      calc _ ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hw_le1 _
        _ = (N : ℝ) := by simp
    exact mul_le_mul_of_nonneg_left hsum hρ.le
  have hIm_nn : ∀ ωg, 0 ≤ (resolventTransform
      ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hDW_herm ωg) : Measure ℝ)
      (bulkScaledZ E N 0 1)).im := fun ωg ↦ by
    rw [bulkScaledZ_def, im_resolventTransform_spectralMeasure_eq_sum _ (hDW_herm ωg) E hρ 0
      zero_lt_one]
    exact mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hSout_nn : ∀ ωg, 0 ≤ S_out ωg := fun ωg ↦ by
    dsimp only [S_out]
    have hz : (⟨E, L_fn N / ((N : ℝ) * ρ)⟩ : ℂ) =
        ⟨E + 0 / ((N : ℝ) * ρ), L_fn N / ((N : ℝ) * ρ)⟩ := by simp
    rw [hz, im_resolventTransform_spectralMeasure_eq_sum _ (hDW_herm ωg) E hρ 0 hL_pos]
    exact mul_nonneg (by positivity) (mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hsub_meas : Measurable (fun ωg ↦ (⟨divisibleWigner (H N) (P N) ωg, hDW_herm ωg⟩ :
      {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr hDW_meas).subtype_mk
  have hIm_int : Integrable (fun ωg ↦ ((resolventTransform
      ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hDW_herm ωg) : Measure ℝ)
      (bulkScaledZ E N 0 1)).im) ^ k) μ := by
    have hcont : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
        (ρ * ∑ j : Fin N, (1 : ℝ) / (((N : ℝ) * ρ *
          (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + 1)) ^ k) := by
      fun_prop (disch := intro _; positivity)
    have heq : (fun ωg ↦ ((resolventTransform
        ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hDW_herm ωg) : Measure ℝ)
        (bulkScaledZ E N 0 1)).im) ^ k) =
        (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
          (ρ * ∑ j : Fin N, (1 : ℝ) / (((N : ℝ) * ρ *
            (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + 1)) ^ k) ∘
          (fun ωg ↦ ⟨divisibleWigner (H N) (P N) ωg, hDW_herm ωg⟩) := by
      ext ωg; dsimp only [Function.comp_def]
      rw [bulkScaledZ_def, im_resolventTransform_spectralMeasure_eq_sum _ (hDW_herm ωg) E hρ 0
        zero_lt_one]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [heq]
    refine Integrable.of_bound (hcont.measurable.comp hsub_meas).aestronglyMeasurable
      ((ρ * (N : ℝ)) ^ k) (ae_of_all μ fun ωg ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (mul_nonneg hρ.le
      (Finset.sum_nonneg fun _ _ ↦ by positivity)) k)]
    refine pow_le_pow_left₀ (mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity)) ?_ k
    have hsum : ∑ j : Fin N, (1 : ℝ) / (((N : ℝ) * ρ *
        ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + 1) ≤ (N : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ (div_le_one (by positivity)).mpr
        (by nlinarith [sq_nonneg ((N : ℝ) * ρ *
          ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E))])).trans
        (by simp)
    exact mul_le_mul_of_nonneg_left hsum hρ.le
  have hSin_int : Integrable (fun ωg ↦ S_in ωg ^ k) μ := by
    have hcont : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
        (ρ * ∑ j : Fin N, w_val ((N : ℝ) * ρ *
          (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E))) ^ k) := by
      fun_prop
    refine Integrable.of_bound (hcont.measurable.comp hsub_meas).aestronglyMeasurable
      ((ρ * (N : ℝ)) ^ k) (ae_of_all μ fun ωg ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hSin_nn ωg) k)]
    exact pow_le_pow_left₀ (hSin_nn ωg) (hSin_le ωg) k
  have hSout_int : Integrable (fun ωg ↦ S_out ωg ^ k) μ := by
    have hcont : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
        ((2 / L_fn N) * (ρ * ∑ j : Fin N, L_fn N / (((N : ℝ) * ρ *
          (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 +
              L_fn N ^ 2))) ^ k) := by
      fun_prop (disch := intro _; positivity)
    have heq : (fun ωg ↦ S_out ωg ^ k) =
        (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
          ((2 / L_fn N) * (ρ * ∑ j : Fin N, L_fn N / (((N : ℝ) * ρ *
            (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 +
                L_fn N ^ 2))) ^ k) ∘
          (fun ωg ↦ ⟨divisibleWigner (H N) (P N) ωg, hDW_herm ωg⟩) := by
      ext ωg; dsimp only [S_out, Function.comp_def]
      have hz : (⟨E, L_fn N / ((N : ℝ) * ρ)⟩ : ℂ) =
          ⟨E + 0 / ((N : ℝ) * ρ), L_fn N / ((N : ℝ) * ρ)⟩ := by simp
      rw [hz, im_resolventTransform_spectralMeasure_eq_sum _ (hDW_herm ωg) E hρ 0 hL_pos]
      congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [heq]
    refine Integrable.of_bound (hcont.measurable.comp hsub_meas).aestronglyMeasurable
      (((2 / L_fn N) * (ρ * (N : ℝ) / L_fn N)) ^ k) (ae_of_all μ fun ωg ↦ ?_)
    dsimp only [Function.comp_def]
    have hterm_nn : 0 ≤ (2 / L_fn N) * (ρ * ∑ j : Fin N, L_fn N / (((N : ℝ) * ρ *
        ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + L_fn N ^ 2)) :=
      mul_nonneg (by positivity) (mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hterm_nn k)]
    refine pow_le_pow_left₀ hterm_nn ?_ k
    have hsum : ∑ j : Fin N, L_fn N / (((N : ℝ) * ρ *
        ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + L_fn N ^ 2) ≤
        (N : ℝ) / L_fn N := by
      calc _ ≤ ∑ _j : Fin N, (L_fn N / L_fn N ^ 2) := Finset.sum_le_sum fun j _ ↦
            div_le_div_of_nonneg_left hL_pos.le (by positivity)
              (by linarith [sq_nonneg ((N : ℝ) * ρ *
                ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E))])
        _ = (N : ℝ) * (L_fn N / L_fn N ^ 2) := by simp
        _ = (N : ℝ) / L_fn N := by field_simp [hL_pos.ne']
    calc (2 / L_fn N) * (ρ * ∑ j : Fin N, L_fn N / (((N : ℝ) * ρ *
            ((hDW_herm ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 +
              L_fn N ^ 2))
        ≤ (2 / L_fn N) * (ρ * ((N : ℝ) / L_fn N)) := by gcongr
      _ = (2 / L_fn N) * (ρ * (N : ℝ) / L_fn N) := by ring
  -- Step 1: Bound `E[S_in ^ k]` by `C_in` via Fubini and Brezin--Hikami moment bound.
  have hSin_bound : ∫ ωg, S_in ωg ^ k ∂μ ≤ C_in := by
    rw [integral_prod (fun ωg ↦ S_in ωg ^ k) hSin_int]
    set C_good : ℝ := ρ ^ k *
      ∑ m ∈ Finset.Icc 1 k, (k : ℝ) ^ k * ((Nat.factorial m : ℝ) * (2 * Real.pi) ^ m)
    have hCgood_nn : 0 ≤ C_good :=
      mul_nonneg (pow_nonneg hρ.le k) (Finset.sum_nonneg fun m _ ↦ by positivity)
    have hpt : ∀ ω : Ω N,
        ∫ g, S_in (ω, g) ^ k ∂gaussianMatrixMeasure N ≤
          C_good + E_bad.indicator (fun _ ↦ ρ ^ k * (N : ℝ) ^ k) ω := by
      intro ω
      have hS_g_int : Integrable (fun g ↦ S_in (ω, g) ^ k) (gaussianMatrixMeasure N) := by
        have hsub_g : Measurable (fun g : Fin N × Fin N → ℝ ↦
            (⟨divisibleWigner (H N) (P N) (ω, g), hDW_herm (ω, g)⟩ :
              {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
          hsub_meas.comp (measurable_const.prodMk measurable_id)
        have hA : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
            (ρ * ∑ j : Fin N, w_val ((N : ℝ) * ρ *
              (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E))) ^ k) := by
          fun_prop
        refine Integrable.of_bound (hA.measurable.comp hsub_g).aestronglyMeasurable
          ((ρ * (N : ℝ)) ^ k) (ae_of_all _ fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hSin_nn (ω, g)) k)]
        exact pow_le_pow_left₀ (hSin_nn (ω, g)) (hSin_le (ω, g)) k
      by_cases hmem : ω ∈ E_bad
      · rw [Set.indicator_of_mem hmem]
        have hbd : ∫ g, S_in (ω, g) ^ k ∂gaussianMatrixMeasure N ≤ ρ ^ k * (N : ℝ) ^ k := by
          calc ∫ g, S_in (ω, g) ^ k ∂gaussianMatrixMeasure N
              ≤ ∫ _g, (ρ ^ k * (N : ℝ) ^ k) ∂gaussianMatrixMeasure N :=
                integral_mono hS_g_int (integrable_const _) fun g ↦ by
                  rw [← mul_pow]; exact pow_le_pow_left₀ (hSin_nn (ω, g)) (hSin_le (ω, g)) k
            _ = ρ ^ k * (N : ℝ) ^ k := by rw [integral_const, probReal_univ, one_smul]
        linarith
      · rw [Set.indicator_of_notMem hmem, add_zero]
        obtain ⟨ha_bd, hm_box, hm_saddle⟩ := hE_good ω hmem
        let O_m : (m : ℕ) → (Fin m → ℝ) → ℝ := fun m x ↦ ∏ r : Fin m, w_val (x r)
        have hOm_cont : ∀ m : ℕ, Continuous (O_m m) := fun m ↦ by fun_prop
        have hOm_vanish : ∀ (m : ℕ) (x : Fin m → ℝ), (∃ r, Lp_fn N < |x r|) → O_m m x = 0 :=
          fun m x ⟨r, hr⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ r) (by
            dsimp only [w_val]; rw [bulkCutoff_eq_zero hr.le, zero_div])
        have hOm_supp : ∀ m : ℕ, HasCompactSupport (O_m m) := fun m ↦ by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_pi_infinite fun _ ↦ isCompact_Icc (a := -Lp_fn N) (b := Lp_fn N))
            fun x hx r ↦ ?_
          rw [Set.mem_Icc]
          have hle : |x r| ≤ Lp_fn N := by
            by_contra hgt; push Not at hgt; exact hx (hOm_vanish m x ⟨r, hgt⟩)
          exact abs_le.mp hle
        have hOm_nn : ∀ (m : ℕ) (x : Fin m → ℝ), 0 ≤ O_m m x := fun m x ↦
          Finset.prod_nonneg fun r _ ↦ hw_nn (x r)
        have hOm_int : ∀ m : ℕ, ∫ x : Fin m → ℝ, O_m m x ≤ Real.pi ^ m := fun m ↦ by
          dsimp only [O_m]
          rw [MeasureTheory.integral_fintype_prod_volume_eq_pow, Fintype.card_fin]
          exact pow_le_pow_left₀ (integral_nonneg hw_nn)
            (integral_bulkCutoff_div_sq_add_one_le (L_fn N)) m
        have hterm_int : ∀ m : ℕ, Integrable (fun g ↦
            (k : ℝ) ^ k * empiricalCorrelationSum (divisibleWigner (H N) (P N) (ω, g))
              (hDW_herm (ω, g)) m E ρ (O_m m)) (gaussianMatrixMeasure N) := fun m ↦
          (integrable_empiricalCorrelationSum (fun g ↦ hDW_herm (ω, g))
            (fun i j ↦ (hDW_meas i j).comp (measurable_const.prodMk measurable_id))
            m E ρ (hOm_cont m) (hOm_supp m)).const_mul _
        have hpw : ∀ g, S_in (ω, g) ^ k ≤ ρ ^ k * ∑ m ∈ Finset.Icc 1 k,
            (k : ℝ) ^ k * empiricalCorrelationSum (divisibleWigner (H N) (P N) (ω, g))
              (hDW_herm (ω, g)) m E ρ (O_m m) := fun g ↦ by
          dsimp only [S_in]
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ.le k)
          have hcomb := pow_sum_le_sum_embedding_prod hk
            (fun j : Fin N ↦ w_val ((N : ℝ) * ρ *
              ((hDW_herm (ω, g)).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)))
            (fun _ ↦ hw_nn _) (fun _ ↦ hw_le1 _)
          simp_rw [empiricalCorrelationSum_def]
          rwa [min_eq_left hkN] at hcomb
        calc ∫ g, S_in (ω, g) ^ k ∂gaussianMatrixMeasure N
            ≤ ∫ g, ρ ^ k * ∑ m ∈ Finset.Icc 1 k,
                (k : ℝ) ^ k * empiricalCorrelationSum (divisibleWigner (H N) (P N) (ω, g))
                  (hDW_herm (ω, g)) m E ρ (O_m m) ∂gaussianMatrixMeasure N :=
              integral_mono hS_g_int
                ((integrable_finsetSum _ fun m _ ↦ hterm_int m).const_mul _) hpw
          _ = ρ ^ k * ∑ m ∈ Finset.Icc 1 k, (k : ℝ) ^ k *
                ∫ g, empiricalCorrelationSum (divisibleWigner (H N) (P N) (ω, g))
                  (hDW_herm (ω, g)) m E ρ (O_m m) ∂gaussianMatrixMeasure N := by
              rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hterm_int m]
              congr 1; refine Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
          _ ≤ C_good := by
              dsimp only [C_good]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_)
                (pow_nonneg hρ.le k)
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2.trans hkN
              have hbh := integral_empiricalCorrelationSum_add_gue_le_of_nonneg hN_pos hm1 hmN
                (isHermitian_divisibleBase hWn.isHermitian (P N) ω) hE (divisibleTime_pos hN_pos)
                hη₀_pos hη₀_le1 hLp_ge1
                (by positivity : 0 < 2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) hN2 ha_bd ht_small hδ_le hLt
                ht_wing
                (by simpa [ρ, ρ₀, η₀] using hm_box)
                (by simpa [ρ, ρ₀, show (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) / 2 =
                  (N : ℝ) ^ (-(1 / 16 : ℝ)) by ring] using hm_saddle)
                (hOm_cont m) (hOm_vanish m) (hOm_nn m) herr_le1
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc ∫ g, empiricalCorrelationSum (divisibleWigner (H N) (P N) (ω, g))
                      (hDW_herm (ω, g)) m E ρ (O_m m) ∂gaussianMatrixMeasure N
                  ≤ (Nat.factorial m : ℝ) * 2 ^ m * ∫ x : Fin m → ℝ, O_m m x := by
                      simpa only [divisibleWigner_eq_add] using hbh
                _ ≤ (Nat.factorial m : ℝ) * 2 ^ m * Real.pi ^ m :=
                    mul_le_mul_of_nonneg_left (hOm_int m) (by positivity)
                _ = (Nat.factorial m : ℝ) * (2 * Real.pi) ^ m := by rw [mul_pow]; ring
    have hmaj_int : Integrable (fun ω ↦
        C_good + E_bad.indicator (fun _ ↦ ρ ^ k * (N : ℝ) ^ k) ω) (P N) :=
      (integrable_const C_good).add ((integrable_const _).indicator hE_meas)
    calc ∫ ω, ∫ g, S_in (ω, g) ^ k ∂gaussianMatrixMeasure N ∂(P N)
        ≤ ∫ ω, (C_good + E_bad.indicator (fun _ ↦ ρ ^ k * (N : ℝ) ^ k) ω) ∂(P N) :=
          integral_mono hSin_int.integral_prod_left hmaj_int hpt
      _ = C_good + (ρ ^ k * (N : ℝ) ^ k) * (P N).real E_bad := by
          rw [integral_add (integrable_const C_good) ((integrable_const _).indicator hE_meas),
            integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
            smul_eq_mul, mul_comm]
      _ ≤ C_good + (ρ ^ k * (N : ℝ) ^ k) * (N : ℝ) ^ (-((k : ℝ) + 2)) := by gcongr
      _ ≤ C_in := by
          dsimp only [C_in, C_good]
          have hrp : (N : ℝ) ^ k * (N : ℝ) ^ (-((k : ℝ) + 2)) = (N : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_add hN_pos_r]; congr 1; ring
          have hle1 : (N : ℝ) ^ (-(2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
          rw [mul_assoc, hrp]
          have hterm : ρ ^ k * (N : ℝ) ^ (-(2 : ℝ)) ≤ ρ ^ k :=
            mul_le_of_le_one_right (pow_nonneg hρ.le k) hle1
          linarith
  -- Step 2: Combine inner and outer resolvent moment bounds.
  have hpw_tot : ∀ ωg,
      ((resolventTransform
        ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hDW_herm ωg) : Measure ℝ)
        (bulkScaledZ E N 0 1)).im) ^ k ≤ 2 ^ k * (S_in ωg ^ k + S_out ωg ^ k) := fun ωg ↦ by
    have hsplit := im_resolventTransform_bulkScaledZ_le_in_add_out (hDW_herm ωg) hE hL_ge1
    exact (pow_le_pow_left₀ (hIm_nn ωg) hsplit k).trans
      (add_pow_le_two_pow_mul (hSin_nn ωg) (hSout_nn ωg) k)
  calc ∫ ωg, ((resolventTransform
          ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hDW_herm ωg) : Measure ℝ)
          (bulkScaledZ E N 0 1)).im) ^ k ∂μ
      ≤ ∫ ωg, (2 ^ k * (S_in ωg ^ k + S_out ωg ^ k)) ∂μ :=
        integral_mono hIm_int ((hSin_int.add hSout_int).const_mul _) hpw_tot
    _ = 2 ^ k * ((∫ ωg, S_in ωg ^ k ∂μ) + ∫ ωg, S_out ωg ^ k ∂μ) := by
        rw [integral_const_mul, integral_add hSin_int hSout_int]
    _ ≤ 2 ^ k * (C_in + C_out) := by
        gcongr
    _ ≤ C_tot := by dsimp only [C_tot]; linarith

end

end ProbabilityTheory

end
