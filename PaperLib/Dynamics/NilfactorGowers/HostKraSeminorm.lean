module

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Ergodic.MeanErgodic

import Mathlib.Dynamics.Ergodic.Function
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Hilbert-Space van der Corput Inequality and Dynamical Host–Kra–Gowers Seminorms
Van der Corput differencing in inner product spaces, dynamical Host–Kra–Gowers uniformity powers
and seminorms via `TauCeti.Probability.metProjection`, and the finite cyclic Gowers-norm bridge.

## Main declarations
- `norm_sq_cesaro_le_vanDerCorput_exact`, `norm_sq_cesaro_le_vanDerCorput`,
  `tendsto_cesaro_zero_of_vanDerCorput`, `tendsto_cesaro_periodic`, `MeasureTheory.dynMulDeriv`,
  `MeasureTheory.hostKraPower`, `MeasureTheory.hostKraSeminorm`, `MeasureTheory.diagBoxInner2`,
  `MeasureTheory.diagU2Seminorm`, `MeasureTheory.hostKraSeminorm_one_eq_norm_integral`,
  `MeasureTheory.norm_diagBoxInner2_le`, `MeasureTheory.hostKraSeminorm_two_eq_diagU2Seminorm`,
  `MeasureTheory.diagU2Seminorm_add_le`, `MeasureTheory.hostKraSeminorm_two_add_le`,
  `MeasureTheory.hostKraSeminorm_two_le_l4`,
  `MeasureTheory.hostKraSeminorm_comp_measurePreserving`, `ZMod.uniformMeasure`,
  `ZMod.integral_uniformMeasure`, `ZMod.measurePreserving_add_one`, `ZMod.ergodic_add_one`,
  `ZMod.hostKraPower_one_add_one`, `ZMod.hostKraPower_succ_add_one`,
  `ZMod.hostKraPower_add_one_eq_gowersBoxDiag_re`, `ZMod.hostKraSeminorm_add_one_eq_gowersNorm`.
-/

public section
open Filter Finset Function TauCeti.Probability
open scoped BigOperators ENNReal Topology InnerProductSpace

/-! ### 1. Quantitative finite and asymptotic van der Corput inequalities -/
section VanDerCorputHelpers
private lemma tendsto_const_mul_inv_nat (C : ℝ) : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 0) :=
  by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C

private lemma sum_shift_offset {M : Type*} [AddCommMonoid M] (f : ℕ → M) {L N K h : ℕ} (hhK : h ≤ K)
    (hNK : N + K ≤ L) : (∑ m ∈ range L, if K ≤ m + h ∧ m + h - K < N then f (m + h - K) else 0) = ∑
    n ∈ range N, f n := by
  rw [← sum_filter]; symm; refine sum_bij' (fun n _ ↦ n + (K - h)) (fun m _ ↦ m + h - K) ?_ ?_ ?_ ?_
    (fun n hn ↦ by simp only [mem_range] at hn; congr 1; omega) <;>
    (intro x hx; simp only [mem_filter, mem_range] at hx ⊢; omega)

private lemma sum_shift_window {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N H : ℕ} (hH : 1 ≤ H) : H
    • ∑ n ∈ range N, f n = ∑ m ∈ range (N + H - 1), ∑ h ∈ range H, if H - 1 ≤ m + h ∧ m + h - (H -
    1) < N then f (m + h - (H - 1)) else 0 := by
  rw [sum_comm, sum_congr rfl fun h hh ↦ sum_shift_offset f (by have := mem_range.mp hh; omega)
    (by omega), sum_const, card_range]

private lemma sum_offdiag_shift_window (g : ℕ → ℕ → ℝ) {N H : ℕ} (hH : 1 ≤ H) : (∑ m ∈ range (N + H
    - 1), ∑ h₁ ∈ range H, ∑ h₂ ∈ Ico (h₁ + 1) H, if (H - 1 ≤ m + h₁ ∧ m + h₁ - (H - 1) < N) ∧ (H - 1
    ≤ m + h₂ ∧ m + h₂ - (H - 1) < N) then g (m + h₁ - (H - 1)) (m + h₂ - (H - 1)) else 0) = ∑ h ∈
    Ico 1 H, ((H - h : ℕ) : ℝ) * ∑ n ∈ (range N).filter (fun n ↦ n + h < N), g n (n + h) := by
  trans ∑ m ∈ range (N + H - 1), ∑ h ∈ Ico 1 H, ∑ h₁ ∈ range (H - h),
    if H - 1 ≤ m + h₁ ∧ m + h₁ - (H - 1) < N - h then
      g (m + h₁ - (H - 1)) (m + h₁ - (H - 1) + h) else 0
  · refine sum_congr rfl fun m _ ↦ ?_; rw [sum_sigma', sum_sigma']
    exact sum_bij' (fun p _ ↦ ⟨p.2 - p.1, p.1⟩) (fun q _ ↦ ⟨q.2, q.2 + q.1⟩)
      (fun p hp ↦ by simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢; omega)
      (fun q hq ↦ by simp only [mem_sigma, mem_range, mem_Ico] at hq ⊢; omega)
      (fun p hp ↦ Sigma.ext rfl (heq_of_eq (by simp only [mem_sigma, mem_Ico] at hp; dsimp; omega)))
      (fun q hq ↦ Sigma.ext (by simp only [mem_sigma, mem_Ico] at hq; dsimp; omega) (heq_of_eq rfl))
      fun p hp ↦ by simp only [mem_sigma, mem_range, mem_Ico] at hp; dsimp only; split_ifs
                    · rw [show m + p.2 - (H - 1) = m + p.1 - (H - 1) + (p.2 - p.1) by omega]
                    all_goals first | omega | rfl
  · rw [sum_comm]; refine sum_congr rfl fun h hh ↦ ?_; have := mem_Ico.mp hh
    rw [sum_comm, sum_congr rfl fun h₁ hh₁ ↦ sum_shift_offset (fun n ↦ g n (n + h))
      (by have := mem_range.mp hh₁; omega) (by omega), sum_const, card_range, nsmul_eq_mul,
      show (range N).filter (fun n ↦ n + h < N) = range (N - h) by
        ext; simp only [mem_filter, mem_range]; omega]
end VanDerCorputHelpers
section VanDerCorputMain
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
private lemma norm_sum_range_sq_eq {M : ℕ} (v : ℕ → E) : ‖∑ h ∈ range M, v h‖ ^ 2 = ∑ h ∈ range M,
    ‖v h‖ ^ 2 + 2 * ∑ h₁ ∈ range M, ∑ h₂ ∈ Ico (h₁ + 1) M, RCLike.re (inner 𝕜 (v h₁) (v h₂)) := by
  refine Nat.rec (by simp) (fun M ih ↦ ?_) M
  rw [sum_range_succ, norm_add_sq (𝕜 := 𝕜), ih, sum_range_succ, sum_inner, map_sum,
    show (∑ h₁ ∈ range (M + 1), ∑ h₂ ∈ Ico (h₁ + 1) (M + 1), RCLike.re (inner 𝕜 (v h₁) (v h₂))) =
      (∑ h₁ ∈ range M, ∑ h₂ ∈ Ico (h₁ + 1) M, RCLike.re (inner 𝕜 (v h₁) (v h₂))) +
        ∑ h₁ ∈ range M, RCLike.re (inner 𝕜 (v h₁) (v M)) by
      rw [sum_range_succ, Ico_self, sum_empty, add_zero, ← sum_add_distrib]
      exact sum_congr rfl fun h₁ hh₁ ↦ by
        rw [Nat.Ico_succ_right_eq_insert_Ico (Nat.succ_le_of_lt (mem_range.mp hh₁)),
          sum_insert right_notMem_Ico, add_comm]]; ring

/-- **Exact quantitative finite van der Corput inequality in an inner product space.** -/
theorem norm_sq_cesaro_le_vanDerCorput_exact {u : ℕ → E} {N H : ℕ} {B : ℝ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hB : 0 ≤ B) (hu : ∀ n < N, ‖u n‖ ≤ B) : ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, u n‖ ^ 2 ≤ ((N + H - 1 : ℝ)
    / ((N : ℝ) * (H : ℝ))) * B ^ 2 + (2 * (N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) * ∑ h ∈ Ico
    1 H, ((H - h : ℕ) : ℝ) * ∑ n ∈ (range N).filter (fun n ↦ n + h < N), RCLike.re (inner 𝕜 (u n) (u
    (n + h))) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  let U (m h : ℕ) : E := if H - 1 ≤ m + h ∧ m + h - (H - 1) < N then u (m + h - (H - 1)) else 0
  have hcs : (H : ℝ) ^ 2 * ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) * ∑ m ∈ range (N + H - 1), ‖∑ h ∈ range H, U m h‖ ^ 2 := by
    rw [show (H : ℝ) ^ 2 * ‖∑ n ∈ range N, u n‖ ^ 2 = ‖∑ m ∈ range (N + H - 1), ∑ h ∈ range H,
      U m h‖ ^ 2 by rw [← sum_shift_window u hH, ← Nat.cast_smul_eq_nsmul 𝕜, norm_smul,
        RCLike.norm_natCast, mul_pow]]
    have h2 := sum_mul_sq_le_sq_mul_sq (range (N + H - 1)) (fun m ↦ ‖∑ h ∈ range H, U m h‖) 1
    simp only [Pi.one_apply, mul_one, one_pow, sum_const, card_range, nsmul_eq_mul] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (h2.trans_eq (mul_comm _ _))
  have hdiag : ∑ m ∈ range (N + H - 1), ∑ h ∈ range H, ‖U m h‖ ^ 2 ≤ (H : ℝ) * (N * B ^ 2) := by
    simp_rw [show ∀ m h, ‖U m h‖ ^ 2 = if H - 1 ≤ m + h ∧ m + h - (H - 1) < N then
      ‖u (m + h - (H - 1))‖ ^ 2 else 0 from fun m h ↦ by dsimp [U]; split_ifs <;> simp]
    rw [← sum_shift_window (fun n ↦ ‖u n‖ ^ 2) hH, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun n hn ↦ ?_).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul])) (Nat.cast_nonneg H)
    simpa [sq] using mul_le_mul (hu n (mem_range.mp hn)) (hu n (mem_range.mp hn)) (norm_nonneg _) hB
  have hoff := sum_offdiag_shift_window (N := N) (fun i j ↦ RCLike.re (inner 𝕜 (u i) (u j))) hH
  simp_rw [← show ∀ m h₁ h₂, RCLike.re (inner 𝕜 (U m h₁) (U m h₂)) =
      if (H - 1 ≤ m + h₁ ∧ m + h₁ - (H - 1) < N) ∧ (H - 1 ≤ m + h₂ ∧ m + h₂ - (H - 1) < N)
      then RCLike.re (inner 𝕜 (u (m + h₁ - (H - 1))) (u (m + h₂ - (H - 1)))) else 0 from
    fun m h₁ h₂ ↦ by dsimp only [U]; split_ifs <;> first | rfl | tauto | simp] at hoff
  have hcast : ((N + H - 1 : ℕ) : ℝ) = N + H - 1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ N + H)]
  have hmain : (H : ℝ) ^ 2 * ‖∑ n ∈ range N, u n‖ ^ 2 ≤ ((N : ℝ) + H - 1) * ((H : ℝ) * (N * B ^ 2) +
      2 * ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
        ∑ n ∈ (range N).filter (fun n ↦ n + h < N), RCLike.re (inner 𝕜 (u n) (u (n + h)))) := by
    rw [hcast] at hcs; refine hcs.trans ?_
    rw [sum_congr rfl (fun m _ ↦ norm_sum_range_sq_eq (𝕜 := 𝕜) (U m)), sum_add_distrib, ← mul_sum,
      hoff]; exact mul_le_mul_of_nonneg_left (by linarith) (hcast ▸ Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr (sq_nonneg (H : ℝ)))
  rw [show (H : ℝ) ^ 2 * ‖∑ n ∈ range N, u n‖ ^ 2 * ((H : ℝ) ^ 2)⁻¹ = ‖∑ n ∈ range N, u n‖ ^ 2 by
    field_simp [pow_ne_zero 2 hHp.ne']] at hmul
  rw [norm_smul, norm_inv, RCLike.norm_natCast, mul_pow, inv_pow, ← div_eq_inv_mul,
    div_le_iff₀ (pow_pos hNp 2)]; exact hmul.trans_eq (by field_simp [hNp.ne', hHp.ne'])

/-- **Simplified finite van der Corput upper bound** for bounded sequences (`1 ≤ H ≤ N`). -/
theorem norm_sq_cesaro_le_vanDerCorput {u : ℕ → E} {N H : ℕ} {B : ℝ} (hH : 1 ≤ H) (hHN : H ≤ N) (hu
    : ∀ n, ‖u n‖ ≤ B) : ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, u n‖ ^ 2 ≤ 2 * B ^ 2 / (H : ℝ) + 2 * B ^ 2 * (H
    : ℝ) / (N : ℝ) + (4 / (H : ℝ)) * ∑ h ∈ Ico 1 H,
    ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h))‖ := by
  have hN : 1 ≤ N := le_trans hH hHN; have hB : 0 ≤ B := le_trans (norm_nonneg (u 0)) (hu 0)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hex := norm_sq_cesaro_le_vanDerCorput_exact (𝕜 := 𝕜) hN hH hB (fun n _ ↦ hu n)
  have hNH_le : (N + H - 1 : ℝ) / N ≤ 2 :=
    (div_le_iff₀ hNp).mpr (by linarith [show (H : ℝ) ≤ N from Nat.cast_le.mpr hHN])
  have ht1 : ((N + H - 1 : ℝ) / (N * H)) * B ^ 2 ≤ 2 * B ^ 2 / H := by
    rw [show ((N + H - 1 : ℝ) / (N * H)) * B ^ 2 = ((N + H - 1 : ℝ) / N) * (B ^ 2 / H) by
      field_simp [hNp.ne', hHp.ne'], mul_div_assoc 2]; exact mul_le_mul_of_nonneg_right hNH_le
      (div_nonneg (sq_nonneg B) hHp.le)
  have hlag (h : ℕ) (hh : h ∈ Ico 1 H) : ((H - h : ℕ) : ℝ) *
      ∑ n ∈ (range N).filter (fun n ↦ n + h < N), RCLike.re (inner 𝕜 (u n) (u (n + h))) ≤
        (H : ℝ) * N * ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h))‖ + H * B ^ 2 * h := by
    have hhN : h ≤ N := le_trans (mem_Ico.mp hh).2.le hHN; let f n := inner 𝕜 (u n) (u (n + h))
    have hsp : ∑ n ∈ (range N).filter (fun n ↦ n + h < N), RCLike.re (f n) = RCLike.re
        (∑ n ∈ range N, f n) - RCLike.re (∑ n ∈ (range N).filter (fun n ↦ ¬ n + h < N), f n) := by
      rw [← map_sum, ← sum_filter_add_sum_filter_not (range N) (fun n ↦ n + h < N) f, map_add]; ring
    have hm := (RCLike.re_le_norm (∑ n ∈ range N, f n)).trans_eq (by
      rw [norm_smul (N : 𝕜)⁻¹, norm_inv, RCLike.norm_natCast, mul_inv_cancel_left₀ hNp.ne'] :
      ‖∑ n ∈ range N, f n‖ = N * ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, f n‖)
    have hc : ((range N).filter (fun n ↦ ¬ n + h < N)).card = h := by
      rw [show (range N).filter (fun n ↦ ¬ n + h < N) = Ico (N - h) N by
        ext; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico]; omega
    have htl := (neg_le_abs (RCLike.re (∑ n ∈ (range N).filter (fun n ↦ ¬ n + h < N), f n))).trans
      <| (RCLike.abs_re_le_norm _).trans <| (norm_sum_le _ _).trans <| (sum_le_sum fun n _ ↦
        (norm_inner_le_norm _ _).trans <| (mul_le_mul (hu n) (hu (n + h)) (norm_nonneg _) hB
          ).trans_eq (sq B).symm).trans_eq (by rw [sum_const, hc, nsmul_eq_mul])
    have hsum_le : ∑ n ∈ (range N).filter (fun n ↦ n + h < N), RCLike.re (f n) ≤
        N * ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, f n‖ + h * B ^ 2 := by linarith
    exact ((mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le H h)) (by positivity))).trans_eq (by ring)
  have hsh : ∑ h ∈ Ico 1 H, (h : ℝ) ≤ (H : ℝ) ^ 2 / 2 := by
    have hr := sum_range_eq_add_Ico (fun h ↦ h) hH; simp only [zero_add] at hr
    have hc := congrArg (Nat.cast (R := ℝ)) (hr ▸ sum_range_id_mul_two H)
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at hc
    nlinarith [hHp, show ((H - 1 : ℕ) : ℝ) ≤ H from Nat.cast_le.mpr (Nat.sub_le H 1)]
  have hws := (sum_le_sum hlag).trans <| (by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hsh (mul_nonneg hHp.le (sq_nonneg B))] :
      _ ≤ (H : ℝ) * N * ∑ h ∈ Ico 1 H, ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h))‖ +
        (H : ℝ) ^ 3 * B ^ 2 / 2)
  have hNH_nn : 0 ≤ (N + H - 1 : ℝ) := by linarith [(Nat.one_le_cast.mpr hH : (1 : ℝ) ≤ H)]
  have hcf : 2 * (N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * H ^ 2) ≤ 4 / (N * (H : ℝ) ^ 2) := by
    rw [show 2 * (N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * H ^ 2) = 2 * ((N + H - 1 : ℝ) / N) *
      (1 / (N * (H : ℝ) ^ 2)) by field_simp [hNp.ne', hHp.ne'], ← mul_one_div (4 : ℝ)]; exact
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsn : 0 ≤ ∑ h ∈ Ico 1 H, ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h))‖ := sum_nonneg
    fun _ _ ↦ norm_nonneg _
  have ht2 := (mul_le_mul_of_nonneg_left hws (by positivity)).trans <|
    (mul_le_mul_of_nonneg_right hcf (by positivity)).trans_eq <|
      (by field_simp [hNp.ne', hHp.ne']; ring : _ = 2 * B ^ 2 * H / N +
        (4 / H) * ∑ h ∈ Ico 1 H, ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h))‖); linarith

/-- **Generalized Cesàro-in-lag Hilbert-space van der Corput lemma.** -/
theorem tendsto_cesaro_zero_of_cesaro_inner_tendsto {u : ℕ → E} {B : ℝ} {L : ℕ → 𝕜} (hu : ∀ n, ‖u n‖
    ≤ B) (hL : ∀ h ≥ 1, Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h)))
    atTop (𝓝 (L h))) (hL_cesaro : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, ‖L h‖) atTop (𝓝
    0)) : Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • ∑ n ∈ range N, u n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  have hε2 : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨H₁, hH₁⟩ := exists_nat_gt (2 * B ^ 2 / (ε ^ 2 / 4)); obtain ⟨H₂, hH₂⟩ :=
    Metric.tendsto_atTop.mp hL_cesaro (ε ^ 2 / 16) (by positivity)
  let H : ℕ := max (max H₁ H₂) 1; have hH_ge1 : 1 ≤ H := le_max_right _ 1
  have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH_ge1; have hBt : 2 * B ^ 2 / H < ε ^ 2 / 4 :=
    (div_lt_iff₀ hHp).mpr <| by nlinarith [(div_lt_iff₀ (by positivity : 0 < ε ^ 2 / 4)).mp hH₁,
      show (H₁ : ℝ) ≤ H from Nat.cast_le.mpr (le_trans (le_max_left H₁ H₂) (le_max_left _ 1))]
  have hLt : (4 / (H : ℝ)) * (∑ h ∈ Ico 1 H, ‖L h‖) < ε ^ 2 / 4 := by
    have h2 := hH₂ H (le_trans (le_max_right H₁ H₂) (le_max_left _ 1)); rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hHp.le) (sum_nonneg fun _ _ ↦ norm_nonneg _))] at h2
    linarith [show (4 / (H : ℝ)) * ∑ h ∈ Ico 1 H, ‖L h‖ = 4 * ((H : ℝ)⁻¹ * ∑ h ∈ Ico 1 H, ‖L h‖) by
      ring]
  have hfin : Tendsto (fun N : ℕ ↦ ∑ h ∈ Ico 1 H,
      ‖(N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h))‖) atTop (𝓝 (∑ h ∈ Ico 1 H, ‖L h‖)) := by
    simp_rw [← sum_attach (Ico 1 H)]; exact (Ico 1 H).attach.induction_on (by simp) fun x s hx ih ↦
      by simpa [sum_insert hx] using (hL x.val (mem_Ico.mp x.property).1).norm.add ih
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((((tendsto_const_nhds (x := 2 * B ^ 2 / (H : ℝ))).add
    (tendsto_const_mul_inv_nat (2 * B ^ 2 * H))).add (hfin.const_mul (4 / (H : ℝ))))).eventually
      (gt_mem_nhds (by linarith : 2 * B ^ 2 / H + 0 + (4 / H) * ∑ h ∈ Ico 1 H, ‖L h‖ < ε ^ 2)))
  refine ⟨max N₀ H, fun N hN ↦ ?_⟩; have hsq := (norm_sq_cesaro_le_vanDerCorput (𝕜 := 𝕜) hH_ge1
    (le_trans (le_max_right N₀ H) hN) hu).trans_lt (by
      simpa only [div_eq_mul_inv] using hN₀ N (le_trans (le_max_left N₀ H) hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; nlinarith [norm_nonneg ((N : 𝕜)⁻¹ •
    ∑ n ∈ range N, u n)]

/-- **Asymptotic Hilbert-space van der Corput differencing lemma.** -/
theorem tendsto_cesaro_zero_of_vanDerCorput {u : ℕ → E} (hbdd : ∃ B ≥ 0, ∀ n, ‖u n‖ ≤ B) (hcorr : ∀
    h ≥ 1, Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • ∑ n ∈ range N, inner 𝕜 (u n) (u (n + h))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • ∑ n ∈ range N, u n) atTop (𝓝 0) := by
  obtain ⟨_, _, hu⟩ := hbdd; exact tendsto_cesaro_zero_of_cesaro_inner_tendsto (L := 0) hu hcorr
    (by simp)
end VanDerCorputMain
/-- **Nontrivial Hilbert-space van der Corput witness on `ℂ`.** -/
theorem exists_nontrivial_vanDerCorput_witness : ∃ (u v : ℕ → ℂ), Nontrivial ℂ ∧ (∀ n, ‖u n‖ = 1) ∧
    (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ • ∑ n ∈ range N, u n) atTop (𝓝 0) ∧ ¬ Tendsto
    (fun N : ℕ ↦ (N : ℂ)⁻¹ • ∑ n ∈ range N, v n) atTop (𝓝 0) := by
  refine ⟨fun n ↦ (-1 : ℂ) ^ n, fun _ ↦ 1, inferInstance, fun n ↦ by simp, fun _ ↦ norm_one, ?_, ?_⟩
  · have heven (m : ℕ) : ∑ n ∈ range (2 * m), (-1 : ℂ) ^ n = 0 := Nat.rec (by simp) (fun j ih ↦ by
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]; simp [pow_add, pow_mul]) m
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦
      ?_) (tendsto_const_mul_inv_nat 1); rw [norm_smul, norm_inv, RCLike.norm_natCast, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;> simp [sum_range_succ, heven]
  · exact fun h0 ↦ one_ne_zero <| tendsto_nhds_unique tendsto_const_nhds <| h0.congr' <|
      eventually_atTop.mpr ⟨1, fun N hN ↦ by
        dsimp only; rw [sum_const, card_range, nsmul_eq_mul, mul_one, smul_eq_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]⟩

/-- **Periodic Cesàro limit formula** for `N`-periodic sequences (`1 ≤ N`). -/
theorem tendsto_cesaro_periodic {Φ : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hper : ∀ k, Φ (k + N) = Φ k) :
    Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H, Φ h) atTop
      (𝓝 ((N : ℝ)⁻¹ * ∑ r ∈ range N, Φ r)) := by
  have hpm (q r : ℕ) : Φ (N * q + r) = Φ r := Nat.rec (by simp)
    (fun q ih ↦ by rw [show N * (q + 1) + r = (N * q + r) + N by ring, hper, ih]) q
  have hblk (q : ℕ) : ∑ h ∈ range (N * q), Φ h = (q : ℝ) * ∑ r ∈ range N, Φ r := Nat.rec (by simp)
    (fun q ih ↦ by rw [Nat.mul_succ, sum_range_add, ih, sum_congr rfl fun x _ ↦ hpm q x,
      Nat.cast_succ]; ring) q; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1,
    fun H hH ↦ ?_⟩) (tendsto_const_mul_inv_nat ((∑ r ∈ range N, |Φ r|) + |∑ r ∈ range N, Φ r|))
  have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let q := H / N; let r := H % N; have hdiv : N * q + r = H := Nat.div_add_mod H N
  have hr : r < N := Nat.mod_lt H hN
  have hsum : ∑ h ∈ range H, Φ h = (q : ℝ) * (∑ x ∈ range N, Φ x) + ∑ x ∈ range r, Φ x := by
    rw [← hdiv, sum_range_add, hblk q]; exact congrArg _ (sum_congr rfl fun x _ ↦ hpm q x)
  rw [Real.norm_eq_abs, show (H : ℝ)⁻¹ * (∑ h ∈ range H, Φ h) - (N : ℝ)⁻¹ * (∑ x ∈ range N, Φ x) =
      ((∑ x ∈ range r, Φ x) - (r / N : ℝ) * (∑ x ∈ range N, Φ x)) * (H : ℝ)⁻¹ by
    rw [hsum]; have hHc : (H : ℝ) = N * q + r := by exact_mod_cast hdiv.symm
    field_simp [hHp.ne', hNp.ne']; rw [hHc]; ring, abs_mul, abs_of_pos (inv_pos.mpr hHp)]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hr.le) fun _ _ _ ↦ abs_nonneg _)) ?_))
    (inv_nonneg.mpr hHp.le); rw [abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hNp).mpr (Nat.cast_le.mpr hr.le))
    (abs_nonneg _)).trans_eq (one_mul _)

/-! ### 2. Dynamical multiplicative derivatives and Host–Kra–Gowers seminorms -/
namespace MeasureTheory
section PureDefs
variable {X : Type*}
/-- The **dynamical multiplicative derivative** `(Δ_{T, h} f)(x) = f (T^[h] x) * conj (f x)`. -/
def dynMulDeriv (T : X → X) (h : ℕ) (f : X → ℂ) (x : X) : ℂ := f (T^[h] x) * starRingEnd ℂ (f x)

/-- Unfolding formula for `MeasureTheory.dynMulDeriv`. -/
lemma dynMulDeriv_def (T : X → X) (h : ℕ) (f : X → ℂ) : dynMulDeriv T h f = fun x ↦ f (T^[h] x) *
    starRingEnd ℂ (f x) := by rfl

/-- Pointwise evaluation of `MeasureTheory.dynMulDeriv`. -/
@[simp, grind =] lemma dynMulDeriv_apply (T : X → X) (h : ℕ) (f : X → ℂ) (x : X) : dynMulDeriv T h f
    x = f (T^[h] x) * starRingEnd ℂ (f x) := by rfl

/-- At lag `0`, `dynMulDeriv T 0 f x = ‖f x‖ ^ 2`. -/
@[grind =] lemma dynMulDeriv_zero (T : X → X) (f : X → ℂ) (x : X) : dynMulDeriv T 0 f x =
    ‖f x‖ ^ 2 := by simp only [dynMulDeriv_apply, iterate_zero, id_eq]; exact Complex.mul_conj' _

/-- The conjugated tensor-product observable `(f ⊗ conj g)(x, y) = f x * conj (g y)` on `X × X`. -/
def prodConjObs (f g : X → ℂ) (z : X × X) : ℂ := f z.1 * starRingEnd ℂ (g z.2)

/-- Definitional unfolding of `MeasureTheory.prodConjObs`. -/
lemma prodConjObs_def (f g : X → ℂ) : prodConjObs f g = fun z : X × X ↦ f z.1 * starRingEnd ℂ (g
    z.2) := by rfl

/-- Pointwise evaluation of `MeasureTheory.prodConjObs`. -/
@[simp, grind =] lemma prodConjObs_apply (f g : X → ℂ) (z : X × X) : prodConjObs f g z = f z.1 *
    starRingEnd ℂ (g z.2) := by rfl

/-- `MeasureTheory.prodConjObs` vanishes when its first argument is zero. -/
@[simp, grind =] lemma prodConjObs_zero_left (g : X → ℂ) : prodConjObs 0 g = 0 := by ext; simp
end PureDefs
section MeasureDefs
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
/-- The **Host–Kra–Gowers dynamical uniformity power** `𝒩_d(T, μ; f)` of degree `d : ℕ`. -/
noncomputable def hostKraPower (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ) :
    ℕ → (X → ℂ) → ℝ
  | 0, _ => 0
  | 1, f => by
      classical exact if hf : MemLp f 2 μ then ‖metProjection (𝕜 := ℂ) T hT (hf.toLp f)‖ ^ 2 else 0
  | d + 2, f => Filter.limsup (fun H : ℕ ↦
      (H : ℝ)⁻¹ * ∑ h ∈ range H, hostKraPower T μ hT (d + 1) (dynMulDeriv T h f)) atTop

/-- The degree-$0$ Host–Kra–Gowers uniformity power vanishes identically. -/
@[simp, grind =] lemma hostKraPower_zero (hT : MeasurePreserving T μ μ) (f : X → ℂ) : hostKraPower T
    μ hT 0 f = 0 := by rfl

/-- On `L²(μ)`, the degree-$1$ Host–Kra–Gowers power is `‖metProjection T hT f‖ ^ 2`. -/
@[grind =] lemma hostKraPower_one_of_memLp (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf :
    MemLp f 2 μ) : hostKraPower T μ hT 1 f = ‖metProjection (𝕜 := ℂ) T hT (hf.toLp f)‖ ^ 2 := by
  simp [hostKraPower, hf]

/-- Recursive Cesàro `limsup` formula for `hostKraPower` at degree `d + 2`. -/
@[simp, grind =] lemma hostKraPower_succ_succ (hT : MeasurePreserving T μ μ) (d : ℕ) (f : X → ℂ) :
    hostKraPower T μ hT (d + 2) f = Filter.limsup (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H,
    hostKraPower T μ hT (d + 1) (dynMulDeriv T h f)) atTop := by rfl

/-- Recursive unfolding formula for `MeasureTheory.hostKraPower`. -/
lemma hostKraPower_def (hT : MeasurePreserving T μ μ) (d : ℕ) (f : X → ℂ) :
    hostKraPower T μ hT d f = match d with
      | 0 => 0
      | 1 => by
          classical exact if hf : MemLp f 2 μ then
            ‖metProjection (𝕜 := ℂ) T hT (hf.toLp f)‖ ^ 2 else 0
      | d + 2 => Filter.limsup (fun H : ℕ ↦
          (H : ℝ)⁻¹ * ∑ h ∈ range H, hostKraPower T μ hT (d + 1) (dynMulDeriv T h f)) atTop := by
  cases d with | zero => rfl | succ k => cases k <;> rfl

/-- The **Host–Kra–Gowers dynamical uniformity seminorm** `𝒩_d(T, μ; f)^{1/2^d}`. -/
noncomputable def hostKraSeminorm (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ)
    (d : ℕ) (f : X → ℂ) : ℝ := (hostKraPower T μ hT d f) ^ ((1 : ℝ) / (2 ^ d : ℝ))

/-- Unfolding formula for `MeasureTheory.hostKraSeminorm`. -/
lemma hostKraSeminorm_def (hT : MeasurePreserving T μ μ) (d : ℕ) (f : X → ℂ) : hostKraSeminorm T μ
    hT d f = (hostKraPower T μ hT d f) ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by rfl

/-- The degree-$0$ Host–Kra–Gowers uniformity seminorm vanishes identically. -/
@[simp, grind =] lemma hostKraSeminorm_zero_deg (hT : MeasurePreserving T μ μ) (f : X → ℂ) :
    hostKraSeminorm T μ hT 0 f = 0 := by simp [hostKraSeminorm]

/-- Vanishing of the degree-$2$ Host–Kra–Gowers seminorm at `0`. -/
@[simp, grind =] theorem hostKraSeminorm_two_zero (hT : MeasurePreserving T μ μ) :
    hostKraSeminorm T μ hT 2 0 = 0 := by
  have h1 (h : ℕ) : hostKraPower T μ hT 1 (dynMulDeriv T h 0) = 0 := by
    rw [show dynMulDeriv T h 0 = 0 by ext; simp, hostKraPower_one_of_memLp hT MemLp.zero]; simp
  simp only [hostKraSeminorm_def, hostKraPower_succ_succ, h1, sum_const_zero, mul_zero,
    limsup_const]; norm_num

/-- Tensor-product observables of `L²(μ)` functions lie in `L²(μ.prod μ)`. -/
lemma memLp_two_prodConjObs {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (prodConjObs f g) 2 (μ.prod μ) := hf.mul_prod
  ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hg)

/-- Dynamical multiplicative derivatives preserve `MemLp · ⊤ μ`. -/
theorem MemLp.dynMulDeriv (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) (h : ℕ) :
    MemLp (MeasureTheory.dynMulDeriv T h f) ⊤ μ := (hf.comp_measurePreserving (hT.iterate h)).mul
    ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hf)

/-- Essential-supremum bound `‖Δ_{T, h} f‖_{L^∞(μ)} ≤ ‖f‖_{L^∞(μ)}^2`. -/
theorem eLpNorm_dynMulDeriv_top_le (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) (h
    : ℕ) : eLpNorm (dynMulDeriv T h f) ⊤ μ ≤ eLpNorm f ⊤ μ ^ 2 := by
  rw [eLpNorm_exponent_top (hf.dynMulDeriv hT h).aestronglyMeasurable, eLpNorm_exponent_top
    hf.aestronglyMeasurable]
  refine essSup_le_of_ae_le _ ?_; have h1 := ae_le_eLpNormEssSup (f := f) (μ := μ)
  filter_upwards [h1, (hT.iterate h).quasiMeasurePreserving.tendsto_ae h1] with x hx1 hx2
  simpa [dynMulDeriv_apply, sq] using mul_le_mul' hx2 (by simpa [eNorm_eq_nnNorm] using hx1)
end MeasureDefs
section SFiniteDefs
variable {X : Type*} [MeasurableSpace X]
/-- The **diagonal-square $2$-box inner product** on `(X × X, μ.prod μ)`. -/
noncomputable def diagBoxInner2 (T : X → X) (μ : Measure X) [SFinite μ] (hT : MeasurePreserving T μ
    μ) (f₀₀ f₀₁ f₁₀ f₁₁ : X → ℂ) : ℂ := by
  classical
  exact if h : MemLp f₀₀ 2 μ ∧ MemLp f₀₁ 2 μ ∧ MemLp f₁₀ 2 μ ∧ MemLp f₁₁ 2 μ then
    inner ℂ (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
        ((memLp_two_prodConjObs h.1 h.2.2.1).toLp (prodConjObs f₀₀ f₁₀)))
      (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
        ((memLp_two_prodConjObs h.2.1 h.2.2.2).toLp (prodConjObs f₀₁ f₁₁))) else 0

/-- The **diagonal-square $U^2$ seminorm** on `(X × X, μ.prod μ)`. -/
noncomputable def diagU2Seminorm (T : X → X) (μ : Measure X) [SFinite μ] (hT : MeasurePreserving T μ
    μ) (f : X → ℂ) : ℝ := by
  classical
  exact if hf : MemLp f 2 μ then
    ‖metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
      ((memLp_two_prodConjObs hf hf).toLp (prodConjObs f f))‖ ^ (1 / 2 : ℝ) else 0
end SFiniteDefs

/-! ### 3. Mean-ergodic limits, ergodic $U^2$ identification, and dynamical seminorm laws -/
section MetProjectionHelpers
private lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num

private lemma pow_four_rpow_quarter {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx]; norm_num

private lemma cesaro_le_of_forall_le {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ h, a h ≤ M) (H : ℕ) :
    (H : ℝ)⁻¹ * ∑ h ∈ range H, a h ≤ M := by
  rcases eq_or_ne H 0 with rfl | hH0; · simpa using hM
  have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ ha h) (inv_nonneg.mpr hHp.le)).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hHp.ne', one_mul])
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
private lemma integral_mul_conj_iter (T : X → X) (u v : X → ℂ) (h : ℕ) : ∫ x, u x * starRingEnd ℂ (v
    (T^[h] x)) ∂μ = starRingEnd ℂ (∫ x, starRingEnd ℂ (u x) * v (T^[h] x) ∂μ) := by
  rw [← integral_conj]; congr 1; ext x; simp [map_mul]

private lemma eLpNorm_dynMulDeriv_toReal_pow_le (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf :
    MemLp f ⊤ μ) (d h : ℕ) : (eLpNorm (dynMulDeriv T h f) ⊤ μ).toReal ^ (2 ^ d) ≤ (eLpNorm f ⊤
    μ).toReal ^ (2 ^ (d + 1)) := by
  have hle := (ENNReal.toReal_le_toReal (hf.dynMulDeriv hT h).eLpNorm_lt_top.ne (ENNReal.pow_ne_top
    hf.eLpNorm_lt_top.ne)).mpr (eLpNorm_dynMulDeriv_top_le hT hf h); rw [ENNReal.toReal_pow] at hle
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hle _).trans_eq (by rw [← pow_mul, ← pow_succ'])

private lemma norm_metProjection_le_self (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    ‖metProjection (𝕜 := ℂ) T hT g‖ ≤ ‖g‖ := by
  let P := metProjection (𝕜 := ℂ) T hT g; have hpyth :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero P (g - P)
      ((sub_metProjection_mem_orthogonal (𝕜 := ℂ) T hT g) P (metProjection_mem_fixedSpace T hT g))
  rw [add_sub_cancel] at hpyth; nlinarith [mul_self_nonneg ‖g - P‖, norm_nonneg P, norm_nonneg g]

private lemma inner_metProjection_right (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ) :
    inner ℂ u (metProjection (𝕜 := ℂ) T hT v) =
      inner ℂ (metProjection (𝕜 := ℂ) T hT u) (metProjection (𝕜 := ℂ) T hT v) := by
  let Pu := metProjection (𝕜 := ℂ) T hT u; let Pv := metProjection (𝕜 := ℂ) T hT v
  have horth : inner ℂ (u - Pu) Pv = 0 := by
    rw [← inner_conj_symm, (sub_metProjection_mem_orthogonal (𝕜 := ℂ) T hT u) Pv
      (metProjection_mem_fixedSpace (𝕜 := ℂ) T hT v), map_zero]
  calc inner ℂ u Pv = inner ℂ (Pu + (u - Pu)) Pv := by rw [add_sub_cancel]
    _ = inner ℂ Pu Pv := by rw [inner_add_left, horth, add_zero]

private lemma inner_metProjection_self_eq_norm_sq (hT : MeasurePreserving T μ μ) (g : Lp ℂ 2 μ) :
    inner ℂ g (metProjection (𝕜 := ℂ) T hT g) = ((‖metProjection (𝕜 := ℂ) T hT g‖ ^ 2 : ℝ) : ℂ) :=
  by rw [inner_metProjection_right hT g g, inner_self_eq_norm_sq_to_K]; norm_cast

private lemma tendsto_cesaro_inner_iterate (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ) : Tendsto
    (fun H : ℕ ↦ (H : ℝ)⁻¹ • ∑ h ∈ range H, inner ℂ u ((Lp.compMeasurePreserving T hT)^[h] v)) atTop
    (𝓝 (inner ℂ u (metProjection (𝕜 := ℂ) T hT v))) := ((innerSL ℂ u).continuous.tendsto _ |>.comp
    (birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) T hT v)).congr fun _ ↦ by
      simp only [Function.comp_apply, innerSL_apply_apply, birkhoffAverage, birkhoffSum,
        inner_smul_right, inner_sum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        LinearIsometry.coe_toContinuousLinearMap, Lp.coe_compMeasurePreservingₗᵢ, Function.id_def]

private lemma norm_sq_toLp_two_eq_integral {f : X → ℂ} (hf2 : MemLp f 2 μ) :
    ‖hf2.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg
    fun _ ↦ by positivity) _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦
      by positivity)]; norm_num
end MetProjectionHelpers
section FactorPullback
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {S : Y → Y} {T : X → X} {π : Y → X}
private lemma metProjection_compMeasurePreserving_semiconj (hS : MeasurePreserving S ν ν)
    (hT : MeasurePreserving T μ μ) (hπ : MeasurePreserving π ν μ) (hcomm : Function.Semiconj π S T)
    (g : Lp ℂ 2 μ) : metProjection (𝕜 := ℂ) S hS (Lp.compMeasurePreserving π hπ g) =
      Lp.compMeasurePreserving π hπ (metProjection (𝕜 := ℂ) T hT g) := by
  let V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν := (Lp.compMeasurePreservingₗᵢ ℂ π hπ).toContinuousLinearMap
  let US : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := (Lp.compMeasurePreservingₗᵢ ℂ S hS).toContinuousLinearMap
  let UT : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap
  have h1Step : Function.Semiconj V UT US := fun f ↦ Lp.ext <| by
    have hcomm_ae : ((⇑f ∘ π) ∘ S) =ᵐ[ν] ((⇑f ∘ T) ∘ π) := .of_forall fun y ↦ congrArg _ (hcomm y)
    exact (((Lp.coeFn_compMeasurePreserving _ hS).trans (hS.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f hπ))).trans (hcomm_ae.trans
        ((Lp.coeFn_compMeasurePreserving _ hπ).trans (hπ.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f hT))).symm)).symm
  have hlim2 := ((V.continuous.tendsto _).comp
    (birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) T hT g)).congr fun N ↦ by
      simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, map_smul, map_sum]
      exact congrArg _ (sum_congr rfl fun k _ ↦ h1Step.iterate_right k g)
  simpa only [V, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply] using
    tendsto_nhds_unique (birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) S hS (V g)) hlim2

/-- **Factor pullback invariance of `hostKraPower`.** -/
theorem hostKraPower_comp_measurePreserving [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hS : MeasurePreserving S ν ν) (hT : MeasurePreserving T μ μ) (hπ : MeasurePreserving π ν μ)
    (hcomm : Function.Semiconj π S T) :
    ∀ (d : ℕ) {f : X → ℂ}, MemLp f ⊤ μ → hostKraPower S ν hS d (f ∘ π) = hostKraPower T μ hT d f
  | 0, _, _ => rfl
  | 1, f, hf => by
      have hf2 := hf.mono_exponent (p := 2) le_top; have hfπ2 := hf2.comp_measurePreserving hπ
      rw [hostKraPower_one_of_memLp hS hfπ2, hostKraPower_one_of_memLp hT hf2, show hfπ2.toLp (f ∘
        π) = Lp.compMeasurePreserving π hπ (hf2.toLp f) from Lp.ext <| hfπ2.coeFn_toLp.trans
        ((hπ.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp).symm.trans
        (Lp.coeFn_compMeasurePreserving (hf2.toLp f) hπ).symm),
        metProjection_compMeasurePreserving_semiconj hS hT hπ hcomm (hf2.toLp f), ←
        Lp.compMeasurePreservingₗᵢ_apply (𝕜 := ℂ), LinearIsometry.norm_map]
  | d + 2, f, hf => by
      rw [hostKraPower_succ_succ, hostKraPower_succ_succ]; congr 1; funext H; congr 1
      refine sum_congr rfl fun h _ ↦ ?_; rw [show dynMulDeriv S h (f ∘ π) = dynMulDeriv T h f ∘ π
        by ext y; simp only [dynMulDeriv_apply, Function.comp_apply, (hcomm.iterate_right h).eq y]]
      exact hostKraPower_comp_measurePreserving hS hT hπ hcomm (d + 1) (hf.dynMulDeriv hT h)

/-- **Factor pullback invariance of `hostKraSeminorm`.** -/
theorem hostKraSeminorm_comp_measurePreserving [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hS :
    MeasurePreserving S ν ν) (hT : MeasurePreserving T μ μ) (hπ : MeasurePreserving π ν μ) (hcomm :
    Function.Semiconj π S T) (d : ℕ) {f : X → ℂ} (hf : MemLp f ⊤ μ) : hostKraSeminorm S ν hS d (f ∘
    π) = hostKraSeminorm T μ hT d f := by
  simp_rw [hostKraSeminorm_def]; rw [hostKraPower_comp_measurePreserving hS hT hπ hcomm d hf]

/-- **Shift invariance of `hostKraSeminorm` for all degrees.** -/
theorem hostKraSeminorm_comp_self [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (d : ℕ) {f : X
    → ℂ} (hf : MemLp f ⊤ μ) : hostKraSeminorm T μ hT d (f ∘ T) = hostKraSeminorm T μ hT d f :=
  hostKraSeminorm_comp_measurePreserving hT hT hT (fun _ ↦ rfl) d hf
end FactorPullback
section BoxCauchySchwarzAndSeminorm
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {T : X → X}
/-- Definitional unfolding of `MeasureTheory.diagBoxInner2`. -/
lemma diagBoxInner2_def (hT : MeasurePreserving T μ μ) (f₀₀ f₀₁ f₁₀ f₁₁ : X → ℂ) :
    diagBoxInner2 T μ hT f₀₀ f₀₁ f₁₀ f₁₁ = by
      classical
      exact if h : MemLp f₀₀ 2 μ ∧ MemLp f₀₁ 2 μ ∧ MemLp f₁₀ 2 μ ∧ MemLp f₁₁ 2 μ then
        inner ℂ (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
            ((memLp_two_prodConjObs h.1 h.2.2.1).toLp (prodConjObs f₀₀ f₁₀)))
          (metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
            ((memLp_two_prodConjObs h.2.1 h.2.2.2).toLp (prodConjObs f₀₁ f₁₁))) else 0 := by rfl

/-- Formula for `MeasureTheory.diagBoxInner2` on four `L²(μ)` observables. -/
@[grind =] lemma diagBoxInner2_of_memLp (hT : MeasurePreserving T μ μ) {f₀₀ f₀₁ f₁₀ f₁₁ :
    X → ℂ} (hf₀₀ : MemLp f₀₀ 2 μ) (hf₀₁ : MemLp f₀₁ 2 μ) (hf₁₀ : MemLp f₁₀ 2 μ) (hf₁₁ : MemLp f₁₁ 2
    μ) : diagBoxInner2 T μ hT f₀₀ f₀₁ f₁₀ f₁₁ = inner ℂ (metProjection (𝕜 := ℂ) (Prod.map T T)
      (hT.prod hT) ((memLp_two_prodConjObs hf₀₀ hf₁₀).toLp (prodConjObs f₀₀ f₁₀))) (metProjection
      (𝕜 := ℂ) (Prod.map T T) (hT.prod hT) ((memLp_two_prodConjObs hf₀₁ hf₁₁).toLp
      (prodConjObs f₀₁ f₁₁))) := by simp [diagBoxInner2, hf₀₀, hf₀₁, hf₁₀, hf₁₁]

/-- Definitional unfolding of `MeasureTheory.diagU2Seminorm`. -/
lemma diagU2Seminorm_def (hT : MeasurePreserving T μ μ) (f : X → ℂ) : diagU2Seminorm T μ hT f = by
  classical
  exact if hf : MemLp f 2 μ then
    ‖metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
      ((memLp_two_prodConjObs hf hf).toLp (prodConjObs f f))‖ ^ (1 / 2 : ℝ) else 0 := by rfl

/-- Formula for `MeasureTheory.diagU2Seminorm` on an `L²(μ)` observable. -/
@[grind =] lemma diagU2Seminorm_of_memLp (hT : MeasurePreserving T μ μ) {f : X → ℂ}
    (hf : MemLp f 2 μ) : diagU2Seminorm T μ hT f = ‖metProjection (𝕜 := ℂ) (Prod.map T T)
      (hT.prod hT) ((memLp_two_prodConjObs hf hf).toLp (prodConjObs f f))‖ ^ (1 / 2 : ℝ) := by
  simp [diagU2Seminorm, hf]

/-- Nonnegativity of `MeasureTheory.diagU2Seminorm`. -/
lemma diagU2Seminorm_nonneg (hT : MeasurePreserving T μ μ) (f : X → ℂ) :
    0 ≤ diagU2Seminorm T μ hT f := by
  classical rw [diagU2Seminorm_def]; split_ifs; exacts [Real.rpow_nonneg (norm_nonneg _) _, le_rfl]

/-- Fourth power of `diagU2Seminorm` on `L²(μ)` equals the squared `L²(μ × μ)` projection norm. -/
lemma diagU2Seminorm_pow_four_of_memLp (hT : MeasurePreserving T μ μ) {f : X → ℂ}
    (hf : MemLp f 2 μ) : diagU2Seminorm T μ hT f ^ 4 = ‖metProjection (𝕜 := ℂ) (Prod.map T T)
      (hT.prod hT) ((memLp_two_prodConjObs hf hf).toLp (prodConjObs f f))‖ ^ 2 := by
  rw [diagU2Seminorm_of_memLp hT hf, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num

private lemma re_diagBoxInner2_self (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ) :
    Complex.re (diagBoxInner2 T μ hT f f f f) = diagU2Seminorm T μ hT f ^ 4 := by
  rw [diagBoxInner2_of_memLp hT hf hf hf hf, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 :=
    ℂ), diagU2Seminorm_pow_four_of_memLp hT hf]

private lemma tendsto_cesaro_diagBoxInner2_of_memLp (hT : MeasurePreserving T μ μ) {f₀₀ f₀₁ f₁₀ f₁₁
    : X → ℂ} (hf₀₀ : MemLp f₀₀ 2 μ) (hf₀₁ : MemLp f₀₁ 2 μ) (hf₁₀ : MemLp f₁₀ 2 μ) (hf₁₁ : MemLp f₁₁
    2 μ) : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ • ∑ h ∈ range H, (∫ x, starRingEnd ℂ (f₀₀ x) * f₀₁ (T^[h]
    x) ∂μ) * (∫ y, f₁₀ y * starRingEnd ℂ (f₁₁ (T^[h] y)) ∂μ)) atTop (𝓝 (diagBoxInner2 T μ hT f₀₀ f₀₁
    f₁₀ f₁₁)) := by
  let u := (memLp_two_prodConjObs hf₀₀ hf₁₀).toLp (prodConjObs f₀₀ f₁₀)
  let v := (memLp_two_prodConjObs hf₀₁ hf₁₁).toLp (prodConjObs f₀₁ f₁₁)
  have hlim := tendsto_cesaro_inner_iterate (hT.prod hT) u v; rw [inner_metProjection_right
    (hT.prod hT), ← diagBoxInner2_of_memLp hT hf₀₀ hf₀₁ hf₁₀ hf₁₁] at hlim
  refine hlim.congr fun H ↦ congrArg ((H : ℝ)⁻¹ • ·) (sum_congr rfl fun h _ ↦ ?_)
  rw [L2.inner_def, ← integral_prod_mul (fun x ↦ starRingEnd ℂ (f₀₀ x) * f₀₁ (T^[h] x)) (fun y ↦ f₁₀
    y * starRingEnd ℂ (f₁₁ (T^[h] y)))]; refine integral_congr_ae ?_
  filter_upwards [(memLp_two_prodConjObs hf₀₀ hf₁₀).coeFn_toLp,
    (Lp.coeFn_iterate_compMeasurePreserving v (hT.prod hT) h).trans
      (((hT.prod hT).iterate h).quasiMeasurePreserving.ae_eq_comp
        (memLp_two_prodConjObs hf₀₁ hf₁₁).coeFn_toLp)] with z hzu hzv
  rw [hzu, hzv, Function.comp_apply, show (Prod.map T T)^[h] z = (T^[h] z.1, T^[h] z.2) by
    rw [Prod.map_iterate]; rfl, RCLike.inner_apply, prodConjObs_apply, prodConjObs_apply, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

private lemma tendsto_cesaro_norm_sq_corr_pair (hT : MeasurePreserving T μ μ) {u v : X → ℂ} (hu :
    MemLp u 2 μ) (hv : MemLp v 2 μ) : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H,
    ‖∫ x, starRingEnd ℂ (u x) * v (T^[h] x) ∂μ‖ ^ 2) atTop (𝓝 (Complex.re (diagBoxInner2 T μ hT u v
    u v))) := ((Complex.continuous_re.tendsto _).comp
  (tendsto_cesaro_diagBoxInner2_of_memLp hT hu hv hu hv)).congr fun H ↦ by
  dsimp only [Function.comp_apply]; rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]
  exact congrArg _ (sum_congr rfl fun h _ ↦ by
    rw [integral_mul_conj_iter T u v h, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re])

private lemma norm_diagBoxInner2_pair_le (hT : MeasurePreserving T μ μ) {u v : X → ℂ} (hu : MemLp u
    2 μ) (hv : MemLp v 2 μ) : ‖diagBoxInner2 T μ hT u v u v‖ ≤ diagU2Seminorm T μ hT u ^ 2 *
    diagU2Seminorm T μ hT v ^ 2 := by
  have hsq {w : X → ℂ} (hw : MemLp w 2 μ) : ‖metProjection (𝕜 := ℂ) (Prod.map T T) (hT.prod hT)
      ((memLp_two_prodConjObs hw hw).toLp (prodConjObs w w))‖ = diagU2Seminorm T μ hT w ^ 2 := by
    rw [diagU2Seminorm_of_memLp hT hw, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [diagBoxInner2_of_memLp hT hu hv hu hv, ← hsq hu, ← hsq hv]; exact norm_inner_le_norm _ _

/-- **Dynamical $2$-box Cauchy–Schwarz inequality.** -/
theorem norm_diagBoxInner2_le (hT : MeasurePreserving T μ μ) (f₀₀ f₀₁ f₁₀ f₁₁ : X → ℂ) :
    ‖diagBoxInner2 T μ hT f₀₀ f₀₁ f₁₀ f₁₁‖ ≤ diagU2Seminorm T μ hT f₀₀ * diagU2Seminorm T μ hT f₀₁ *
    diagU2Seminorm T μ hT f₁₀ * diagU2Seminorm T μ hT f₁₁ := by
  have hrhs_nn := mul_nonneg (mul_nonneg (mul_nonneg (diagU2Seminorm_nonneg hT f₀₀)
    (diagU2Seminorm_nonneg hT f₀₁)) (diagU2Seminorm_nonneg hT f₁₀)) (diagU2Seminorm_nonneg hT f₁₁)
  classical by_cases h : MemLp f₀₀ 2 μ ∧ MemLp f₀₁ 2 μ ∧ MemLp f₁₀ 2 μ ∧ MemLp f₁₁ 2 μ
  · obtain ⟨hf₀₀, hf₀₁, hf₁₀, hf₁₁⟩ := h; let A h := ∫ x, starRingEnd ℂ (f₀₀ x) * f₀₁ (T^[h] x) ∂μ
    let B h := ∫ y, f₁₀ y * starRingEnd ℂ (f₁₁ (T^[h] y)) ∂μ
    have hlim_b : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H, ‖B h‖ ^ 2) atTop
        (𝓝 (Complex.re (diagBoxInner2 T μ hT f₁₀ f₁₁ f₁₀ f₁₁))) :=
      (tendsto_cesaro_norm_sq_corr_pair hT hf₁₀ hf₁₁).congr fun H ↦ congrArg ((H : ℝ)⁻¹ * ·)
        (sum_congr rfl fun h _ ↦ by
          dsimp only [B]; rw [integral_mul_conj_iter T f₁₀ f₁₁ h, RCLike.norm_conj])
    have hstep_le (H : ℕ) : ‖(H : ℝ)⁻¹ • ∑ h ∈ range H, A h * B h‖ ^ 2 ≤
        ((H : ℝ)⁻¹ * ∑ h ∈ range H, ‖A h‖ ^ 2) * ((H : ℝ)⁻¹ * ∑ h ∈ range H, ‖B h‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg H)), mul_pow]
      have h1 := (norm_sum_le (range H) fun h ↦ A h * B h).trans_eq
        (sum_congr rfl fun h _ ↦ norm_mul (A h) (B h))
      exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (sum_mul_sq_le_sq_mul_sq (range H) (fun h ↦ ‖A h‖) (fun h ↦ ‖B h‖)))
        (sq_nonneg _)).trans_eq (by ring)
    have hprod_sq := (le_of_tendsto_of_tendsto
      (((tendsto_cesaro_diagBoxInner2_of_memLp hT hf₀₀ hf₀₁ hf₁₀ hf₁₁).norm).pow 2)
      ((tendsto_cesaro_norm_sq_corr_pair hT hf₀₀ hf₀₁).mul hlim_b)
      (Eventually.of_forall hstep_le)).trans <| (mul_le_mul
        ((Complex.re_le_norm _).trans (norm_diagBoxInner2_pair_le hT hf₀₀ hf₀₁))
        ((Complex.re_le_norm _).trans (norm_diagBoxInner2_pair_le hT hf₁₀ hf₁₁))
        (ge_of_tendsto hlim_b (Eventually.of_forall fun H ↦
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg H)) (sum_nonneg fun _ _ ↦ sq_nonneg _)))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
          (by ring : _ = (diagU2Seminorm T μ hT f₀₀ * diagU2Seminorm T μ hT f₀₁ *
            diagU2Seminorm T μ hT f₁₀ * diagU2Seminorm T μ hT f₁₁) ^ 2)
    exact le_of_pow_le_pow_left₀ two_ne_zero hrhs_nn hprod_sq
  · simp only [diagBoxInner2_def, h, ↓reduceDIte, norm_zero]; exact hrhs_nn

/-- Vanishing of `diagU2Seminorm` at `0`. -/
@[grind =] theorem diagU2Seminorm_zero (hT : MeasurePreserving T μ μ) :
    diagU2Seminorm T μ hT 0 = 0 := by
  rw [diagU2Seminorm_of_memLp hT MemLp.zero, show (memLp_two_prodConjObs (μ := μ) MemLp.zero
    MemLp.zero).toLp (prodConjObs (0 : X → ℂ) 0) = 0 by simp, map_zero, norm_zero]; norm_num

/-- Scalar homogeneity `‖c • f‖_{U²_{diag}} = ‖c‖ ‖f‖_{U²_{diag}}`. -/
theorem diagU2Seminorm_smul (hT : MeasurePreserving T μ μ) (c : ℂ) (f : X → ℂ) : diagU2Seminorm T μ
    hT (c • f) = ‖c‖ * diagU2Seminorm T μ hT f := by
  rcases eq_or_ne c 0 with rfl | hc; · simp [diagU2Seminorm_zero]
  classical by_cases hf : MemLp f 2 μ
  · have hcf : MemLp (c • f) 2 μ := hf.const_smul c
    have hlp : (memLp_two_prodConjObs hcf hcf).toLp (prodConjObs (c • f) (c • f)) =
        (c * starRingEnd ℂ c) • (memLp_two_prodConjObs hf hf).toLp (prodConjObs f f) := by
      apply Lp.ext; filter_upwards [(memLp_two_prodConjObs hcf hcf).coeFn_toLp, Lp.coeFn_smul
        (c * starRingEnd ℂ c) ((memLp_two_prodConjObs hf hf).toLp (prodConjObs f f)),
        (memLp_two_prodConjObs hf hf).coeFn_toLp] with z hz1 hz2 hz3
      rw [hz1, hz2, Pi.smul_apply, hz3]; simp only [prodConjObs_apply, Pi.smul_apply, smul_eq_mul,
        map_mul]; ring
    rw [diagU2Seminorm_of_memLp hT hcf, diagU2Seminorm_of_memLp hT hf, hlp, map_smul, norm_smul,
      norm_mul, RCLike.norm_conj, ← sq, Real.mul_rpow (sq_nonneg ‖c‖) (norm_nonneg _),
      sq_rpow_half (norm_nonneg c)]
  · have hcf : ¬ MemLp (c • f) 2 μ := fun h ↦
      hf (by simpa [inv_smul_smul₀ hc] using h.const_smul c⁻¹); simp [diagU2Seminorm_def, hcf, hf]

/-- Shift invariance `‖f ∘ T‖_{U²_{diag}(T, μ)} = ‖f‖_{U²_{diag}(T, μ)}` for `f ∈ L^2(μ)`. -/
theorem diagU2Seminorm_comp_measurePreserving_self (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf :
    MemLp f 2 μ) : diagU2Seminorm T μ hT (f ∘ T) = diagU2Seminorm T μ hT f := by
  have hfT : MemLp (f ∘ T) 2 μ := hf.comp_measurePreserving hT
  rw [diagU2Seminorm_of_memLp hT hfT, diagU2Seminorm_of_memLp hT hf,
    show (memLp_two_prodConjObs hfT hfT).toLp (prodConjObs (f ∘ T) (f ∘ T)) =
      Lp.compMeasurePreserving (Prod.map T T) (hT.prod hT)
        ((memLp_two_prodConjObs hf hf).toLp (prodConjObs f f)) from Lp.ext <| by
      filter_upwards [(memLp_two_prodConjObs hfT hfT).coeFn_toLp, Lp.coeFn_compMeasurePreserving
        ((memLp_two_prodConjObs hf hf).toLp (prodConjObs f f)) (hT.prod hT),
        (hT.prod hT).quasiMeasurePreserving.ae_eq_comp (memLp_two_prodConjObs hf hf).coeFn_toLp]
        with z hz1 hz2 hz3; rw [hz1, hz2, hz3]; rfl,
    metProjection_compMeasurePreserving_semiconj (hT.prod hT) (hT.prod hT) (hT.prod hT)
      (fun _ ↦ rfl), ← Lp.compMeasurePreservingₗᵢ_apply (𝕜 := ℂ), LinearIsometry.norm_map]

/-- Complex-conjugation invariance `‖conj ∘ f‖_{U²_{diag}(T, μ)} = ‖f‖_{U²_{diag}(T, μ)}`. -/
theorem diagU2Seminorm_conj (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f 2 μ) :
    diagU2Seminorm T μ hT (fun x ↦ starRingEnd ℂ (f x)) = diagU2Seminorm T μ hT f := by
  have hfc : MemLp (fun x ↦ starRingEnd ℂ (f x)) 2 μ :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hf
  refine (pow_left_inj₀ (diagU2Seminorm_nonneg hT _) (diagU2Seminorm_nonneg hT _) (by positivity :
    4 ≠ 0)).mp ?_; rw [← re_diagBoxInner2_self hT hfc, ← re_diagBoxInner2_self hT hf]
  refine tendsto_nhds_unique ((tendsto_cesaro_norm_sq_corr_pair hT hfc hfc).congr fun H : ℕ ↦
    congrArg ((H : ℝ)⁻¹ * ·) (sum_congr rfl fun h _ ↦ ?_))
    (tendsto_cesaro_norm_sq_corr_pair hT hf hf)
  simp [integral_mul_conj_iter T f f h]

/-- **Triangle inequality (subadditivity) of `diagU2Seminorm`.** -/
theorem diagU2Seminorm_add_le (hT : MeasurePreserving T μ μ) {f g : X → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    diagU2Seminorm T μ hT (f + g) ≤ diagU2Seminorm T μ hT f + diagU2Seminorm T μ hT g := by
  have hfg : MemLp (f + g) 2 μ := hf.add hg; let sel (b : Bool) : X → ℂ := if b then g else f
  have hsel (b : Bool) : MemLp (sel b) 2 μ := by cases b <;> simpa [sel]
  have hlp : (memLp_two_prodConjObs hfg hfg).toLp (prodConjObs (f + g) (f + g)) =
      ∑ p : Bool × Bool, (memLp_two_prodConjObs (hsel p.1) (hsel p.2)).toLp
        (prodConjObs (sel p.1) (sel p.2)) := by
    apply Lp.ext; filter_upwards [(memLp_two_prodConjObs hfg hfg).coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ (fun p : Bool × Bool ↦
        (memLp_two_prodConjObs (hsel p.1) (hsel p.2)).toLp (prodConjObs (sel p.1) (sel p.2))),
      eventually_all.mpr fun p : Bool × Bool ↦
        (memLp_two_prodConjObs (hsel p.1) (hsel p.2)).coeFn_toLp] with z hz1 hz2 hz3
    rw [hz1, hz2, Finset.sum_apply]; simp only [hz3, Fintype.sum_prod_type, Fintype.sum_bool,
      prodConjObs_apply, Pi.add_apply, sel, ↓reduceIte, Bool.false_eq_true, map_add]; ring
  refine le_of_pow_le_pow_left₀ (by positivity : 4 ≠ 0)
    (add_nonneg (diagU2Seminorm_nonneg hT f) (diagU2Seminorm_nonneg hT g)) ?_
  rw [← re_diagBoxInner2_self hT hfg, diagBoxInner2_of_memLp hT hfg hfg hfg hfg, hlp, map_sum,
    sum_inner, sum_congr rfl fun p (_ : p ∈ Finset.univ) ↦ (inner_sum _ _ _).trans (sum_congr rfl
    fun q _ ↦ (diagBoxInner2_of_memLp hT (hsel p.1) (hsel q.1) (hsel p.2) (hsel q.2)).symm)]
  refine (Complex.re_le_norm _).trans <| (norm_sum_le _ _).trans <|
    (sum_le_sum fun p _ ↦ (norm_sum_le _ _).trans <| sum_le_sum fun q _ ↦
      norm_diagBoxInner2_le hT (sel p.1) (sel q.1) (sel p.2) (sel q.2)).trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sel, ↓reduceIte, Bool.false_eq_true]; ring
end BoxCauchySchwarzAndSeminorm
section HostKraBoundsAndLimits
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
private lemma norm_sq_toLp_le_measure_mul_eLpNorm_top_sq {f : X → ℂ} (hf : MemLp f ⊤ μ) (hf2 : MemLp
    f 2 μ) : ‖hf2.toLp f‖ ^ 2 ≤ μ.real Set.univ * (eLpNorm f ⊤ μ).toReal ^ 2 := by
  rw [Lp.norm_toLp]; have hle := (ENNReal.toReal_le_toReal hf2.eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (measure_ne_top μ Set.univ)))).mpr
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) le_top hf.aestronglyMeasurable)
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero, ENNReal.toReal_mul, ←
    ENNReal.toReal_rpow, ← measureReal_def] at hle
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2).trans_eq (by rw [mul_pow,
    ← Real.rpow_natCast (μ.real Set.univ ^ _), ← Real.rpow_mul measureReal_nonneg]; norm_num; ring)

private lemma hostKraPower_bounds_aux (hT : MeasurePreserving T μ μ) :
    ∀ (d : ℕ), 1 ≤ d → ∀ {f : X → ℂ}, MemLp f ⊤ μ → 0 ≤ hostKraPower T μ hT d f ∧
      hostKraPower T μ hT d f ≤ μ.real Set.univ * (eLpNorm f ⊤ μ).toReal ^ (2 ^ d)
  | 0, hd, _, _ => absurd hd (by omega)
  | 1, _, f, hf => by
      have hf2 := hf.mono_exponent (p := 2) le_top; rw [hostKraPower_one_of_memLp hT hf2, pow_one]
      exact ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) (norm_metProjection_le_self hT
        (hf2.toLp f)) 2).trans (norm_sq_toLp_le_measure_mul_eLpNorm_top_sq hf hf2)⟩
  | d + 2, _, f, hf => by
      rw [hostKraPower_succ_succ]; let M := μ.real Set.univ * (eLpNorm f ⊤ μ).toReal ^ (2 ^ (d + 2))
      have hih h := hostKraPower_bounds_aux hT (d + 1) (Nat.le_add_left 1 d) (hf.dynMulDeriv hT h)
      have hnn (H : ℕ) := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg H))
        (sum_nonneg (s := range H) fun h _ ↦ (hih h).1)
      have hle := cesaro_le_of_forall_le (mul_nonneg measureReal_nonneg (pow_nonneg
        ENNReal.toReal_nonneg _)) fun h ↦ (hih h).2.trans (mul_le_mul_of_nonneg_left
          (eLpNorm_dynMulDeriv_toReal_pow_le hT hf (d + 1) h) measureReal_nonneg)
      exact ⟨le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall hnn))
          ⟨M, eventually_map.mpr (Eventually.of_forall hle)⟩, limsup_le_of_le
          (IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall hnn)⟩)
          (Eventually.of_forall hle)⟩

/-- Nonnegativity of `hostKraPower` for every `1 ≤ d` and `f ∈ L^∞(μ)` on a finite measure space. -/
theorem hostKraPower_nonneg (hT : MeasurePreserving T μ μ) {d : ℕ} (hd : 1 ≤ d) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : 0 ≤ hostKraPower T μ hT d f := (hostKraPower_bounds_aux hT d hd hf).1

/-- Upper bound `hostKraPower T μ hT d f ≤ μ(X) ‖f‖_{L^∞(μ)}^{2^d}` for `1 ≤ d` and `f ∈ L^∞(μ)`. -/
theorem hostKraPower_le (hT : MeasurePreserving T μ μ) {d : ℕ} (hd : 1 ≤ d) {f : X → ℂ} (hf : MemLp
    f ⊤ μ) : hostKraPower T μ hT d f ≤ μ.real Set.univ * (eLpNorm f ⊤ μ).toReal ^ (2 ^ d) :=
  (hostKraPower_bounds_aux hT d hd hf).2

/-- Explicit `IsBoundedUnder (· ≤ ·)` guard on the Cesàro sequence defining `hostKraPower`. -/
theorem isBoundedUnder_cesaro_hostKraPower_dynMulDeriv (hT : MeasurePreserving T μ μ) {d : ℕ} (hd :
    1 ≤ d) {f : X → ℂ} (hf : MemLp f ⊤ μ) : IsBoundedUnder (· ≤ ·) atTop (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑
    h ∈ range H, hostKraPower T μ hT d (dynMulDeriv T h f)) :=
  ⟨μ.real Set.univ * (eLpNorm f ⊤ μ).toReal ^ (2 ^ (d + 1)), eventually_map.mpr <|
    Eventually.of_forall <| cesaro_le_of_forall_le
      (mul_nonneg measureReal_nonneg (pow_nonneg ENNReal.toReal_nonneg _)) fun h ↦
        (hostKraPower_le hT hd (hf.dynMulDeriv hT h)).trans (mul_le_mul_of_nonneg_left
          (eLpNorm_dynMulDeriv_toReal_pow_le hT hf d h) measureReal_nonneg)⟩

/-- Explicit `IsCoboundedUnder (· ≤ ·)` guard on the Cesàro sequence defining `hostKraPower`. -/
theorem isCoboundedUnder_cesaro_hostKraPower_dynMulDeriv (hT : MeasurePreserving T μ μ) {d : ℕ} (hd
    : 1 ≤ d) {f : X → ℂ} (hf : MemLp f ⊤ μ) : IsCoboundedUnder (· ≤ ·) atTop (fun H : ℕ ↦ (H : ℝ)⁻¹
    * ∑ h ∈ range H, hostKraPower T μ hT d (dynMulDeriv T h f)) :=
  IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr <| Eventually.of_forall fun H ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg H))
      (sum_nonneg fun h _ ↦ hostKraPower_nonneg hT hd (hf.dynMulDeriv hT h))⟩

/-- Nonnegativity of `hostKraSeminorm`. -/
theorem hostKraSeminorm_nonneg (hT : MeasurePreserving T μ μ) {d : ℕ} (hd : 1 ≤ d) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : 0 ≤ hostKraSeminorm T μ hT d f := Real.rpow_nonneg
  (hostKraPower_nonneg hT hd hf) _

/-- **Degree-$1$ Cesàro correlation limit.** -/
theorem tendsto_cesaro_integral_dynMulDeriv (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f
    ⊤ μ) : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ • ∑ h ∈ range H, ∫ x, dynMulDeriv T h f x ∂μ) atTop (𝓝
    ((hostKraPower T μ hT 1 f : ℂ))) := by
  have hf2 : MemLp f 2 μ := hf.mono_exponent le_top; let g : Lp ℂ 2 μ := hf2.toLp f
  have hlim := tendsto_cesaro_inner_iterate hT g g; rw [inner_metProjection_self_eq_norm_sq hT g,
    ← hostKraPower_one_of_memLp hT hf2] at hlim; refine hlim.congr fun H ↦ congrArg ((H : ℝ)⁻¹ • ·)
    (sum_congr rfl fun h _ ↦ ?_); rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf2.coeFn_toLp, (Lp.coeFn_iterate_compMeasurePreserving g hT h).trans
    ((hT.iterate h).quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp)] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, dynMulDeriv_apply]; rfl

/-- **Diagonal-square Cesàro correlation-square limit** on any finite measure space. -/
theorem tendsto_cesaro_norm_sq_integral_dynMulDeriv (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf :
    MemLp f ⊤ μ) : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H, ‖∫ x, dynMulDeriv T h f x ∂μ‖ ^
    2) atTop (𝓝 (diagU2Seminorm T μ hT f ^ 4)) := by
  have hf2 := hf.mono_exponent (p := 2) le_top; have hl := tendsto_cesaro_norm_sq_corr_pair hT hf2
    hf2; rw [re_diagBoxInner2_self hT hf2] at hl; refine hl.congr fun H ↦ congrArg ((H : ℝ)⁻¹ * ·)
    (sum_congr rfl fun h _ ↦ ?_); rw [show (fun x ↦ starRingEnd ℂ (f x) * f (T^[h] x)) =
      dynMulDeriv T h f by ext x; simp [dynMulDeriv_apply, mul_comm]]
end HostKraBoundsAndLimits

/-! ### 4. Ergodic probability collapse, monotonicity, and finite cyclic group bridge -/
section ErgodicProb
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
/-- **Ergodic degree-$1$ collapse:** `hostKraSeminorm T μ hT 1 f = ‖∫ x, f x ∂μ‖`. -/
theorem hostKraSeminorm_one_eq_norm_integral (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ)
    {f : X → ℂ} (hf : MemLp f 2 μ) : hostKraSeminorm T μ hT 1 f = ‖∫ x, f x ∂μ‖ := by
  let g := hf.toLp f; let P := metProjection (𝕜 := ℂ) T hT g
  have hP_mem := (compMeasurePreserving_eq_self_iff _ _).mp
    ((mem_fixedSpace_iff _ _).mp (metProjection_mem_fixedSpace (𝕜 := ℂ) T hT g))
  obtain ⟨c, hc⟩ := hT_erg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable P) hP_mem
  have h1 := (sub_metProjection_mem_orthogonal (𝕜 := ℂ) T hT g) (Lp.const 2 μ (1 : ℂ)) <| by
    rw [mem_fixedSpace_iff, compMeasurePreserving_eq_self_iff]
    exact (hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ (1 : ℂ))).trans
      (Lp.coeFn_const 2 μ (1 : ℂ)).symm
  rw [inner_sub_right, L2.inner_def, L2.inner_def, sub_eq_zero] at h1
  have hl : ∫ x, inner ℂ (Lp.const 2 μ (1 : ℂ) x) (g x) ∂μ = ∫ x, f x ∂μ := integral_congr_ae <| by
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ), hf.coeFn_toLp] with x hx1 hxg; rw [hx1, hxg]; simp
  have hae : (fun x ↦ inner ℂ (Lp.const 2 μ (1 : ℂ) x) (P x)) =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ), hc] with x hx1 hxP; rw [hx1, hxP]; simp
  have hc_eq : ∫ x, f x ∂μ = c := by rw [← hl, h1, integral_congr_ae hae, integral_const,
    probReal_univ, one_smul]
  rw [hostKraSeminorm_def, hostKraPower_one_of_memLp hT hf, show metProjection (𝕜 := ℂ) T hT
    (hf.toLp f) = Lp.const 2 μ c from Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm), Lp.norm_const 2
    μ c two_ne_zero, probReal_univ, Real.one_rpow, mul_one, hc_eq, pow_one, sq_rpow_half
    (norm_nonneg c)]

/-- **Convergence of the degree-$2$ Host–Kra Cesàro averages under ergodicity.** -/
theorem tendsto_cesaro_hostKraPower_one_dynMulDeriv (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic
    T μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H,
    hostKraPower T μ hT 1 (dynMulDeriv T h f)) atTop (𝓝 (diagU2Seminorm T μ hT f ^ 4)) := by
  refine (tendsto_cesaro_norm_sq_integral_dynMulDeriv hT hf).congr fun H ↦ congrArg _ <| sum_congr
    rfl fun h _ ↦ ?_
  rw [← hostKraSeminorm_one_eq_norm_integral hT hT_erg ((hf.dynMulDeriv hT h).mono_exponent le_top),
    hostKraSeminorm_def, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul (hostKraPower_nonneg hT
    le_rfl (hf.dynMulDeriv hT h))]; norm_num

/-- **Ergodic identification at degree $2$.** -/
theorem hostKraSeminorm_two_eq_diagU2Seminorm (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) : hostKraSeminorm T μ hT 2 f = diagU2Seminorm T μ hT f := by
  rw [hostKraSeminorm_def, hostKraPower_succ_succ, (tendsto_cesaro_hostKraPower_one_dynMulDeriv hT
    hT_erg hf).limsup_eq, show (1 : ℝ) / (2 : ℝ) ^ (2 : ℕ) = 1 / 4 by norm_num,
    pow_four_rpow_quarter (diagU2Seminorm_nonneg hT f)]

/-- Scalar homogeneity `‖c • f‖_{U^2(T, μ)} = ‖c‖ ‖f‖_{U^2(T, μ)}` under ergodicity. -/
theorem hostKraSeminorm_two_smul (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) (c : ℂ)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraSeminorm T μ hT 2 (c • f) = ‖c‖ * hostKraSeminorm T μ hT 2 f := by
  rw [hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg (hf.const_smul c),
    hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg hf, diagU2Seminorm_smul]

/-- **Triangle inequality of `hostKraSeminorm` at degree $2$** on an ergodic probability space. -/
theorem hostKraSeminorm_two_add_le (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f g : X →
    ℂ} (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) : hostKraSeminorm T μ hT 2 (f + g) ≤ hostKraSeminorm T
    μ hT 2 f + hostKraSeminorm T μ hT 2 g := by
  rw [hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg (hf.add hg),
    hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg hf, hostKraSeminorm_two_eq_diagU2Seminorm hT
      hT_erg hg]; exact diagU2Seminorm_add_le hT (hf.mono_exponent le_top) (hg.mono_exponent le_top)

private lemma diagU2Seminorm_pow_four_le_sq_integral (hT : MeasurePreserving T μ μ) {u : X → ℂ} (hu
    : MemLp u 2 μ) : diagU2Seminorm T μ hT u ^ 4 ≤ (∫ x, ‖u x‖ ^ 2 ∂μ) ^ 2 := by
  rw [diagU2Seminorm_pow_four_of_memLp hT hu]; refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_metProjection_le_self (hT.prod hT) _) 2).trans_eq (by
      rw [norm_sq_toLp_two_eq_integral (memLp_two_prodConjObs hu hu), show (fun z : X × X ↦
        ‖prodConjObs u u z‖ ^ 2) = fun z ↦ ‖u z.1‖ ^ 2 * ‖u z.2‖ ^ 2 by ext; simp [prodConjObs,
        mul_pow], integral_prod_mul (fun x ↦ ‖u x‖ ^ 2) (fun y ↦ ‖u y‖ ^ 2), sq])

/-- **Degree-$1$-to-$2$ monotonicity on an ergodic probability space.** -/
theorem hostKraSeminorm_one_le_two (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : hostKraSeminorm T μ hT 1 f ≤ hostKraSeminorm T μ hT 2 f := by
  have hlim1 : Tendsto (fun H : ℕ ↦ ‖(H : ℝ)⁻¹ • ∑ h ∈ range H, ∫ x, dynMulDeriv T h f x ∂μ‖ ^ 2)
      atTop (𝓝 (hostKraPower T μ hT 1 f ^ 2)) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hostKraPower_nonneg hT le_rfl hf)] using
      ((tendsto_cesaro_integral_dynMulDeriv hT hf).norm).pow 2
  have hle := le_of_tendsto_of_tendsto hlim1 (tendsto_cesaro_norm_sq_integral_dynMulDeriv hT hf)
    (eventually_atTop.mpr ⟨1, fun H hH ↦ by
      dsimp only; have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHp.le), mul_pow]
      have hcs := sum_mul_sq_le_sq_mul_sq (range H) (fun h ↦ ‖∫ x, dynMulDeriv T h f x ∂μ‖) 1
      simp only [Pi.one_apply, mul_one, one_pow, sum_const, card_range, nsmul_eq_mul] at hcs
      exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        hcs) (sq_nonneg _)).trans_eq (by field_simp [hHp.ne'])⟩)
  rw [hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg hf]; refine le_of_pow_le_pow_left₀
    (by positivity : 4 ≠ 0) (diagU2Seminorm_nonneg hT f) ?_
  rw [hostKraSeminorm_def, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul (hostKraPower_nonneg hT
    le_rfl hf)]; norm_num; exact_mod_cast hle

/-- **Degree-$2$-to-$L^2$ upper bound on an ergodic probability space.** -/
theorem hostKraSeminorm_two_le_l2 (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : hostKraSeminorm T μ hT 2 f ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [hostKraSeminorm_two_eq_diagU2Seminorm hT hT_erg hf]; refine le_of_pow_le_pow_left₀
    (by positivity : 4 ≠ 0) (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) (by
      rw [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul (integral_nonneg fun _ ↦
        sq_nonneg _), show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      exact diagU2Seminorm_pow_four_le_sq_integral hT (hf.mono_exponent le_top))

/-- **$L^2$-to-$L^4$ norm inequality on a probability space.** -/
theorem l2_norm_le_l4_norm {f : X → ℂ} (hf : MemLp f ⊤ μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ (∫
    x, ‖f x‖ ^ 4 ∂μ) ^ (1 / 4 : ℝ) := by
  have hf2 := hf.mono_exponent (p := 2) le_top; have hf4 := hf.mono_exponent (p := 4) le_top
  have hle := (ENNReal.toReal_le_toReal hf2.eLpNorm_lt_top.ne hf4.eLpNorm_lt_top.ne).mpr
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f) (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  rw [hf2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hf4.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top] at hle
  simp only [ENNReal.toReal_ofNat, ← one_div] at hle; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun _ ↦ by positivity) _), ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun _ ↦ by positivity) _)] at hle; norm_cast at hle

/-- **Combined ergodic probability monotonicity chain** `‖f‖_{U^1} ≤ ‖f‖_{U^2} ≤ ‖f‖_{L^2} ≤
‖f‖_{L^4}`. -/
theorem hostKraSeminorm_two_le_l4 (hT : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : hostKraSeminorm T μ hT 1 f ≤ hostKraSeminorm T μ hT 2 f ∧ hostKraSeminorm T
    μ hT 2 f ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ∧ (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
    (∫ x, ‖f x‖ ^ 4 ∂μ) ^ (1 / 4 : ℝ) := ⟨hostKraSeminorm_one_le_two hT hT_erg hf,
  hostKraSeminorm_two_le_l2 hT hT_erg hf, l2_norm_le_l4_norm hf⟩
end ErgodicProb
end MeasureTheory

namespace ZMod
open MeasureTheory
/-- Normalized counting uniform probability measure `N⁻¹ • Measure.count` on `ZMod N`. -/
noncomputable def uniformMeasure (N : ℕ) [NeZero N] : Measure (ZMod N) :=
  (Fintype.card (ZMod N) : ℝ≥0∞)⁻¹ • .count

/-- Definitional unfolding of `ZMod.uniformMeasure`. -/
lemma uniformMeasure_def (N : ℕ) [NeZero N] :
    uniformMeasure N = (Fintype.card (ZMod N) : ℝ≥0∞)⁻¹ • .count := by rfl

/-- Every singleton has `ZMod.uniformMeasure N` equal to `(N : ℝ≥0∞)⁻¹`. -/
@[simp, grind =] lemma uniformMeasure_singleton (N : ℕ) [NeZero N] (x : ZMod N) :
    uniformMeasure N {x} = (N : ℝ≥0∞)⁻¹ := by simp [uniformMeasure]

/-- Every singleton has real `ZMod.uniformMeasure N` equal to `(N : ℝ)⁻¹`. -/
@[simp, grind =] lemma measureReal_uniformMeasure_singleton (N : ℕ) [NeZero N] (x : ZMod N) :
    (uniformMeasure N).real {x} = (N : ℝ)⁻¹ := by simp [uniformMeasure, measureReal_def]

/-- `ZMod.uniformMeasure N` is a probability measure whenever `[NeZero N]`. -/
instance instIsProbabilityMeasureUniformMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformMeasure N) := ⟨by
  rw [uniformMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, ZMod.card,
    ENat.toENNReal_coe, smul_eq_mul, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
    (ENNReal.natCast_ne_top N)]⟩

/-- Bochner integration against `ZMod.uniformMeasure N` equals finite expectation `𝔼 x, f x`. -/
@[simp, grind =] theorem integral_uniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [CompleteSpace E] [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℝ E] (N : ℕ) [NeZero N] (f : ZMod N → E)
    : ∫ x, f x ∂(uniformMeasure N) = 𝔼 x : ZMod N, f x := by
  rw [integral_fintype Integrable.of_finite]; simp only [measureReal_uniformMeasure_singleton,
    ← smul_sum, expect_univ, ZMod.card, ← NNRat.cast_smul_eq_nnqsmul ℝ, NNRat.cast_inv,
    NNRat.cast_natCast]

/-- Right translation `(· + a)` preserves `ZMod.uniformMeasure N`. -/
theorem measurePreserving_add_right (N : ℕ) [NeZero N] (a : ZMod N) : MeasurePreserving (· + a)
    (uniformMeasure N) (uniformMeasure N) := by
  refine ⟨measurable_of_countable _, ?_⟩; ext s _
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete, uniformMeasure_def,
    smul_apply, smul_apply, Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  exact congrArg _ <| congrArg Nat.cast <| Finset.card_bij (fun x _ ↦ x + a)
    (fun x hx ↦ by simpa [Set.Finite.mem_toFinset] using Set.Finite.mem_toFinset _ |>.mp hx)
    (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun y hy ↦ ⟨y - a, by simpa [Set.Finite.mem_toFinset] using Set.Finite.mem_toFinset _ |>.mp hy,
      sub_add_cancel y a⟩)

/-- Unit translation `(· + 1)` preserves `ZMod.uniformMeasure N`. -/
theorem measurePreserving_add_one (N : ℕ) [NeZero N] : MeasurePreserving (· + 1) (uniformMeasure N)
    (uniformMeasure N) := measurePreserving_add_right N 1

/-- Unit translation `(· + 1)` on `(ZMod N, uniformMeasure N)` is ergodic. -/
theorem ergodic_add_one (N : ℕ) [NeZero N] : Ergodic (· + 1) (uniformMeasure N) := by
  refine Ergodic.of_preimage_eq (measurePreserving_add_one N) fun s _ hs ↦ ?_
  have hstep (k : ℕ) : (k : ZMod N) ∈ s ↔ (0 : ZMod N) ∈ s := Nat.rec (by simp) (fun k ih ↦ by
    simpa [Nat.cast_succ] using (show (k : ZMod N) ∈ (· + 1) ⁻¹' s ↔ (k : ZMod N) ∈ s by
      rw [hs]).trans ih) k
  by_cases h0 : (0 : ZMod N) ∈ s
  · exact eventuallyEmptyOrUniv_iff.mpr <| .inl <| .of_forall fun x ↦ by
      simpa [ZMod.natCast_zmod_val] using (hstep x.val).mpr h0
  · exact eventuallyEmptyOrUniv_iff.mpr <| .inr <| .of_forall fun x hx ↦
      h0 ((hstep x.val).mp (by rwa [ZMod.natCast_zmod_val]))

/-- Degree-$1$ Host–Kra seminorm on `(ZMod N, uniformMeasure N, (· + 1))` is `‖𝔼 x, f x‖`. -/
theorem hostKraSeminorm_one_add_one (N : ℕ) [NeZero N] (f : ZMod N → ℂ) : hostKraSeminorm (· + 1)
    (uniformMeasure N) (measurePreserving_add_one N) 1 f = ‖𝔼 x : ZMod N, f x‖ := by
  rw [hostKraSeminorm_one_eq_norm_integral (measurePreserving_add_one N) (ergodic_add_one N)
    MemLp.of_discrete, integral_uniformMeasure]

/-- Degree-$1$ Host–Kra power on `(ZMod N, uniformMeasure N, (· + 1))` is `‖𝔼 x, f x‖ ^ 2`. -/
theorem hostKraPower_one_add_one (N : ℕ) [NeZero N] (f : ZMod N → ℂ) : hostKraPower (· + 1)
    (uniformMeasure N) (measurePreserving_add_one N) 1 f = ‖𝔼 x : ZMod N, f x‖ ^ 2 := by
  rw [← hostKraSeminorm_one_add_one N f, hostKraSeminorm_def, pow_one, ← Real.rpow_natCast, ←
    Real.rpow_mul (hostKraPower_nonneg (measurePreserving_add_one N) le_rfl MemLp.of_discrete)]
  norm_num

private lemma iterate_add_one (N h : ℕ) (x : ZMod N) : (· + 1 : ZMod N → ZMod N)^[h] x = x + h :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [iterate_succ_apply', ih, Nat.cast_succ, add_assoc]) h

private lemma sum_range_natCast_eq_sum (N : ℕ) [NeZero N] (g : ZMod N → ℝ) : ∑ r ∈ range N, g r =
    ∑ t : ZMod N, g t := sum_bij (fun r _ ↦ (r : ZMod N)) (fun _ _ ↦ mem_univ _) (fun _ hr₁ _ hr₂ h
  ↦ by simpa [ZMod.val_natCast_of_lt (mem_range.mp hr₁), ZMod.val_natCast_of_lt (mem_range.mp hr₂)]
    using congrArg ZMod.val h) (fun t _ ↦ ⟨t.val, mem_range.mpr (ZMod.val_lt t),
  ZMod.natCast_zmod_val t⟩) fun _ _ ↦ rfl

/-- Recursive expectation formula for `hostKraPower` on `(ZMod N, uniformMeasure N, (· + 1))`. -/
theorem hostKraPower_succ_add_one (N : ℕ) [NeZero N] {d : ℕ} (hd : 1 ≤ d) (f : ZMod N → ℂ) :
    hostKraPower (· + 1) (uniformMeasure N) (measurePreserving_add_one N) (d + 1) f = 𝔼 t : ZMod N,
    hostKraPower (· + 1) (uniformMeasure N) (measurePreserving_add_one N) d (fun x ↦ f (x + t) *
    starRingEnd ℂ (f x)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd; let g (t : ZMod N) : ℝ := hostKraPower (· + 1)
    (uniformMeasure N) (measurePreserving_add_one N) (k + 1) (fun x ↦ f (x + t) *
      starRingEnd ℂ (f x))
  have hderiv h : dynMulDeriv (· + 1) h f = fun x : ZMod N ↦ f (x + h) * starRingEnd ℂ (f x) :=
    funext fun x ↦ by simp [dynMulDeriv_apply, iterate_add_one]
  have hlim := tendsto_cesaro_periodic (Φ := fun h ↦ g (h : ZMod N))
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) fun h ↦ by simp [g, CharP.cast_eq_zero]
  rw [hostKraPower_succ_succ]; simp_rw [hderiv]; refine hlim.limsup_eq.trans
    ((congrArg ((N : ℝ)⁻¹ * ·) (sum_range_natCast_eq_sum N g)).trans ?_)
  rw [expect_univ, ZMod.card, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]

/-- **Finite cyclic group Host–Kra power bridge:** on `(ZMod N, uniformMeasure N, (· + 1))`, for
every `1 ≤ d` and `f : ZMod N → ℂ`, `hostKraPower` equals `(AddCommGroup.gowersBoxDiag d f).re`. -/
theorem hostKraPower_add_one_eq_gowersBoxDiag_re (N : ℕ) [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (f : ZMod N → ℂ) : hostKraPower (· + 1) (uniformMeasure N) (measurePreserving_add_one N) d f =
      (AddCommGroup.gowersBoxDiag d f).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd; clear hd; induction k generalizing f with
  | zero => rw [zero_add, hostKraPower_one_add_one, ← AddCommGroup.gowersNorm_one_eq_norm_expect,
      ← AddCommGroup.gowersNorm_pow_two_pow le_rfl f, pow_one]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hexp : (𝔼 t : ZMod N, AddCommGroup.gowersBoxDiag (k + 1) (AddCommGroup.mulDeriv t f)) =
        (((𝔼 t : ZMod N, (AddCommGroup.gowersBoxDiag (k + 1) (AddCommGroup.mulDeriv t f)).re) :
          ℝ) : ℂ) := (Complex.ofReal_expect _ _).symm ▸ expect_congr rfl fun t _ ↦
      (AddCommGroup.ofReal_gowersBoxDiag_re hk1 (AddCommGroup.mulDeriv t f)).symm
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, hostKraPower_succ_add_one N hk1 f,
      AddCommGroup.gowersBoxDiag_succ_eq_expect_mulDeriv hk1 f, hexp, Complex.ofReal_re]
    exact expect_congr rfl fun t _ ↦ by rw [← AddCommGroup.mulDeriv_def t f, ih _]

/-- **Finite cyclic group Gowers-norm bridge:** on `(ZMod N, uniformMeasure N, (· + 1))`, for every
`1 ≤ d` and `f : ZMod N → ℂ`, `hostKraSeminorm` equals `AddCommGroup.gowersNorm d f`. -/
@[simp, grind =] theorem hostKraSeminorm_add_one_eq_gowersNorm (N : ℕ) [NeZero N] {d : ℕ}
    (hd : 1 ≤ d) (f : ZMod N → ℂ) : hostKraSeminorm (· + 1) (uniformMeasure N)
      (measurePreserving_add_one N) d f = AddCommGroup.gowersNorm d f := by
  rw [hostKraSeminorm_def, hostKraPower_add_one_eq_gowersBoxDiag_re N hd f,
    AddCommGroup.gowersNorm_def]

/-- **Nontrivial strict separation between `U^1` and `U^2` on `ZMod 2`.** -/
theorem _root_.MeasureTheory.exists_nontrivial_hostKraSeminorm_one_lt_two : ∃ (μ : Measure (ZMod 2))
    (hT : MeasurePreserving (· + 1) μ μ) (f : ZMod 2 → ℂ), Nontrivial (ZMod 2) ∧
    IsProbabilityMeasure μ ∧ Ergodic (· + 1) μ ∧ MemLp f ⊤ μ ∧ (∀ x, ‖f x‖ = 1) ∧ hostKraSeminorm (·
    + 1) μ hT 1 f = 0 ∧ hostKraSeminorm (· + 1) μ hT 2 f = 1 := by
  let f (x : ZMod 2) : ℂ := if x = 0 then 1 else -1
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hf (x : ZMod 2) : ‖f x‖ = 1 := by by_cases hx : x = 0 <;> simp [f, hx]
  refine ⟨uniformMeasure 2, measurePreserving_add_one 2, f, inferInstance, inferInstance,
    ergodic_add_one 2, MemLp.of_discrete, hf, ?_, ?_⟩
  · rw [hostKraSeminorm_one_add_one, Finset.expect_univ, huniv]; simp [f]
  · rw [hostKraSeminorm_def, hostKraPower_succ_add_one 2 le_rfl f, expect_congr rfl fun t _ ↦ show
        hostKraPower (· + 1) (uniformMeasure 2) (measurePreserving_add_one 2) 1 _ = 1 by
      rw [hostKraPower_one_add_one, expect_univ, ZMod.card, huniv, sum_pair (by decide),
        ← NNRat.cast_smul_eq_nnqsmul ℝ, Complex.real_smul]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) t with rfl | rfl; · norm_num [f]
      simp only [f, zero_add, one_ne_zero, ↓reduceIte, (by decide : (1 + 1 : ZMod 2) = 0), map_one,
        map_neg]; norm_num, expect_const univ_nonempty]; norm_num
end ZMod
