/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

/-!
# Local Kurdyka–Łojasiewicz Convergence Along a Convergent Subsequence

This module proves the local subsequence-limit version of the Attouch–Bolte–Svaiter finite-length
convergence theorem for nonsmooth descent sequences on real Banach spaces:

1. **Local KL finite-length and full-sequence convergence**:
   `VariationalAnalysis.summable_norm_sub_and_tendsto_of_hasLocalSubdiffKLAt` shows that if a
   sequence `(z k)` on a real Banach space `E` satisfies (H1) sufficient decrease and (H2)
   relative subgradient error for a functional `φ : E → EReal` taking no `-∞` values, and admits a
   convergent subsequence `z ∘ σ → x_star` along which `(φ (z (σ j))).toReal → (φ x_star).toReal`
   with `φ x_star ≠ ⊤` and `HasLocalSubdiffKLAt φ x_star`, then `(z k)` has finite length
   `Summable (fun k ↦ ‖z (k + 1) - z k‖)`, converges globally to `x_star`, and satisfies
   `0 ∈ limitingSubdiff φ x_star`.

## Main declarations

* `VariationalAnalysis.summable_norm_sub_and_tendsto_of_hasLocalSubdiffKLAt`.

## References

* Liqun Qi, Rui Yan, Ziyan Luo, Hong Yan, Gaohang Yu, *Variable T-Product and Zero-Padding
  Tensor Completion with Applications*, arXiv:2305.07837 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology

namespace VariationalAnalysis

private lemma kl_step_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {U : Set E} {c_star η a b d0 d1 e1 e2 : ℝ} {ψ : ℝ → ℝ} {x : E}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hd0_nn : 0 ≤ d0)
    (hKL : SatisfiesSubdiffKLOn φ U c_star η ψ)
    (hxU : x ∈ U) (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (he1 : (φ x).toReal = e1) (he1_gt : c_star < e1) (he1_lt : e1 < c_star + η)
    (he2_ge : c_star ≤ e2) (he2_le : e2 ≤ e1) (hdesc : a * d1 ^ 2 ≤ e1 - e2)
    (hw : ∃ w ∈ limitingSubdiff φ x, ‖w‖ ≤ b * d0) :
    2 * d1 ≤ d0 + (b / a) * (ψ (e1 - c_star) - ψ (e2 - c_star)) := by
  obtain ⟨w, hw_mem, hw_norm⟩ := hw
  have he_mem : (φ x).toReal ∈ Ioo c_star (c_star + η) := by rw [he1]; exact ⟨he1_gt, he1_lt⟩
  have hkl_x := hKL.2 x hxU hbot htop he_mem w hw_mem
  rw [he1] at hkl_x
  have hderiv_pos : 0 < deriv ψ (e1 - c_star) :=
    hKL.1.deriv_pos ⟨sub_pos.2 he1_gt, by linarith⟩
  have h1_le : 1 ≤ deriv ψ (e1 - c_star) * (b * d0) :=
    hkl_x.trans (mul_le_mul_of_nonneg_left hw_norm hderiv_pos.le)
  have htan : deriv ψ (e1 - c_star) * (e1 - e2) ≤ ψ (e1 - c_star) - ψ (e2 - c_star) := by
    have h := hKL.1.mul_sub_le_sub (sub_nonneg.2 he2_ge) (sub_le_sub_right he2_le c_star)
      (by linarith) (sub_pos.2 he1_gt)
    simpa [sub_sub_sub_cancel_right] using h
  have hΔ_nn : 0 ≤ ψ (e1 - c_star) - ψ (e2 - c_star) :=
    (mul_nonneg hderiv_pos.le (sub_nonneg.2 he2_le)).trans htan
  have hquad : d1 ^ 2 ≤ ((b / a) * (ψ (e1 - c_star) - ψ (e2 - c_star))) * d0 := by
    have hmul : a * d1 ^ 2 ≤ (deriv ψ (e1 - c_star) * (b * d0)) * (e1 - e2) :=
      calc a * d1 ^ 2 = 1 * (a * d1 ^ 2) := (one_mul _).symm
        _ ≤ (deriv ψ (e1 - c_star) * (b * d0)) * (e1 - e2) :=
            mul_le_mul h1_le hdesc (mul_nonneg ha_pos.le (sq_nonneg _))
              (mul_nonneg hderiv_pos.le (mul_nonneg hb_pos.le hd0_nn))
    have hmul2 : a * d1 ^ 2 ≤ b * d0 * (ψ (e1 - c_star) - ψ (e2 - c_star)) :=
      calc a * d1 ^ 2 ≤ b * d0 * (deriv ψ (e1 - c_star) * (e1 - e2)) := by linarith
        _ ≤ b * d0 * (ψ (e1 - c_star) - ψ (e2 - c_star)) :=
            mul_le_mul_of_nonneg_left htan (mul_nonneg hb_pos.le hd0_nn)
    rw [show ((b / a) * (ψ (e1 - c_star) - ψ (e2 - c_star))) * d0 =
      (b * d0 * (ψ (e1 - c_star) - ψ (e2 - c_star))) / a by ring]
    exact (le_div_iff₀ ha_pos).2 (by linarith)
  have hC_nn : 0 ≤ (b / a) * (ψ (e1 - c_star) - ψ (e2 - c_star)) :=
    mul_nonneg (div_pos hb_pos ha_pos).le hΔ_nn
  have hsq : (2 * d1) ^ 2 ≤ (d0 + (b / a) * (ψ (e1 - c_star) - ψ (e2 - c_star))) ^ 2 := by
    nlinarith [sq_nonneg (d0 - (b / a) * (ψ (e1 - c_star) - ψ (e2 - c_star)))]
  nlinarith

/-- **Local Kurdyka–Łojasiewicz convergence along a convergent subsequence**
(Attouch–Bolte–Svaiter 2013, Theorem 2.9): without assuming global boundedness of `z` or global KL,
if `φ : E → EReal` never takes `⊥` on a Banach space `E` and satisfies (H1) sufficient decrease,
(H2) relative subgradient error, (H3) convergence of a subsequence `z ∘ σ → x_star` with
`φ x_star ≠ ⊤` and `(φ (z (σ j))).toReal → (φ x_star).toReal`, and `HasLocalSubdiffKLAt φ x_star`,
then `z → x_star`, `0 ∈ limitingSubdiff φ x_star`, and `Summable (fun k ↦ ‖z (k + 1) - z k‖)`. -/
theorem summable_norm_sub_and_tendsto_of_hasLocalSubdiffKLAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : E → EReal} {z : ℕ → E} {x_star : E}
    (hbot : ∀ x, φ x ≠ ⊥)
    (hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k))
    (hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖)
    (hH3 : ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (z ∘ σ) atTop (𝓝 x_star) ∧
      φ x_star ≠ ⊤ ∧
      Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x_star).toReal))
    (hkl : HasLocalSubdiffKLAt φ x_star) :
    Tendsto z atTop (𝓝 x_star) ∧
      (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x_star ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) := by
  rcases hH1 with ⟨a, ha_pos, hdesc⟩
  rcases hH2 with ⟨b, hb_pos, hrel⟩
  rcases hH3 with ⟨σ, hσ_mono, hσ_lim, hx_top, hσ_val⟩
  let z' : ℕ → E := fun k ↦ z (k + 1)
  have hσ1 : ∀ j, 1 ≤ σ (j + 1) := fun j ↦
    Nat.succ_le_of_lt ((Nat.zero_le (σ 0)).trans_lt (hσ_mono (Nat.succ_pos j)))
  let σ' : ℕ → ℕ := fun j ↦ σ (j + 1) - 1
  have hσ'_succ : ∀ j, σ' j + 1 = σ (j + 1) := fun j ↦ Nat.sub_add_cancel (hσ1 j)
  have hσ'_mono : StrictMono σ' := strictMono_nat_of_lt_succ fun j ↦ by
    have h1 := hσ1 j
    have h2 := hσ1 (j + 1)
    have hlt : σ (j + 1) < σ (j + 1 + 1) := hσ_mono (Nat.lt_succ_self (j + 1))
    change σ (j + 1) - 1 < σ (j + 1 + 1) - 1
    omega
  have hσ'_lim : Tendsto (z' ∘ σ') atTop (𝓝 x_star) :=
    (hσ_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [z', hσ'_succ j]
  have hσ'_val : Tendsto (fun j ↦ (φ (z' (σ' j))).toReal) atTop (𝓝 (φ x_star).toReal) :=
    (hσ_val.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [z', hσ'_succ j]
  have htop' : ∀ k, φ (z' k) ≠ ⊤ := fun k ↦ by
    obtain ⟨w, hw, _⟩ := hrel k
    exact ne_top_of_mem_limitingSubdiff hw
  let e : ℕ → ℝ := fun k ↦ (φ (z' k)).toReal
  let c_star : ℝ := (φ x_star).toReal
  have he_desc : ∀ k, e (k + 1) + a * ‖z' (k + 1) - z' k‖ ^ 2 ≤ e k := fun k ↦ by
    have hk := hdesc (k + 1)
    change φ (z' (k + 1)) + ((a * ‖z' (k + 1) - z' k‖ ^ 2 : ℝ) : EReal) ≤ φ (z' k) at hk
    rw [← EReal.coe_toReal (htop' (k + 1)) (hbot (z' (k + 1))),
      ← EReal.coe_toReal (htop' k) (hbot (z' k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    exact hk
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [he_desc k, mul_nonneg ha_pos.le (sq_nonneg ‖z' (k + 1) - z' k‖)]
  have hc_le : ∀ k, c_star ≤ e k := fun k ↦ by
    refine le_of_tendsto hσ'_val ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact he_anti (hj.trans (hσ'_mono.id_le j))
  have he_lim : Tendsto e atTop (𝓝 c_star) := by
    have hbdd_e : BddBelow (range e) := ⟨c_star, by rintro _ ⟨k, rfl⟩; exact hc_le k⟩
    have hconv := tendsto_atTop_ciInf he_anti hbdd_e
    have heq : (⨅ k, e k) = c_star :=
      tendsto_nhds_unique (hconv.comp hσ'_mono.tendsto_atTop) hσ'_val
    rwa [heq] at hconv
  have hstep_sq_sum : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, a * ‖z' (k + 1) - z' k‖ ^ 2 ≤ e 0 - c_star := fun N ↦ by
    have htel : ∑ k ∈ Finset.range N, (e k - e (k + 1)) = e 0 - e N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, a * ‖z' (k + 1) - z' k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (e k - e (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [he_desc k]
      _ = e 0 - e N := htel
      _ ≤ e 0 - c_star := by linarith [hc_le N]
  have hstep_tendsto' : Tendsto (fun k ↦ ‖z' (k + 1) - z' k‖) atTop (𝓝 0) := by
    have hsum_sq : Summable (fun k ↦ a * ‖z' (k + 1) - z' k‖ ^ 2) :=
      summable_of_sum_range_le (fun k ↦ mul_nonneg ha_pos.le (sq_nonneg _)) hstep_sq_sum
    have hsq0 : Tendsto (fun k ↦ ‖z' (k + 1) - z' k‖ ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha_pos.ne'] using hsum_sq.tendsto_atTop_zero.const_mul a⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hstep_tendsto : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hstep_tendsto'
  have hcrit : (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x_star := by
    choose w hw_mem hw_norm using hrel
    have hm_tendsto : Tendsto σ' atTop atTop := hσ'_mono.tendsto_atTop
    have hw_zero : Tendsto (fun j ↦ w (σ' j)) atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hw_norm (σ' j))
        (by simpa using (hstep_tendsto.comp hm_tendsto).const_mul b)
    exact mem_limitingSubdiff_of_tendsto (hbot x_star) hx_top
      (fun j ↦ hw_mem (σ' j)) hσ'_lim hσ'_val hw_zero
  have hsumm' : Summable (fun k ↦ ‖z' (k + 1) - z' k‖) := by
    by_cases hhit : ∃ k₀, e k₀ = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      have hzero : ∀ k ≥ k₀, ‖z' (k + 1) - z' k‖ = 0 := fun k hk ↦ by
        have h1 : e (k + 1) = c_star :=
          le_antisymm ((he_anti (hk.trans (Nat.le_succ k))).trans_eq hk₀) (hc_le (k + 1))
        have h2 : e k = c_star := le_antisymm ((he_anti hk).trans_eq hk₀) (hc_le k)
        have hsq : a * ‖z' (k + 1) - z' k‖ ^ 2 ≤ 0 := by linarith [he_desc k]
        exact sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hsq ha_pos) (sq_nonneg _))
      rw [← summable_nat_add_iff k₀]
      exact (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
        (hzero (k + k₀) (Nat.le_add_left k₀ k)).symm
    · push Not at hhit
      have he_gt : ∀ k, c_star < e k := fun k ↦ lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      obtain ⟨_, _, U, hU, η, ψ, hKL⟩ := hkl
      obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.1 hU
      let d' : ℕ → ℝ := fun k ↦ ‖z' (k + 1) - z' k‖
      let Δ' : ℕ → ℝ := fun k ↦ ψ (e k - c_star) - ψ (e (k + 1) - c_star)
      have he_ev : ∀ᶠ k in atTop, e k < c_star + η :=
        he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hKL.1.eta_pos))
      have hψ_ev : Tendsto (fun k ↦ ψ (e (k + 1) - c_star)) atTop (𝓝 0) := by
        have hcont0 : Tendsto ψ (𝓝[Ico 0 η] 0) (𝓝 0) := by
          simpa [ContinuousWithinAt, hKL.1.map_zero] using
            hKL.1.continuousOn.continuousWithinAt ⟨le_rfl, hKL.1.eta_pos⟩
        have hsub0 : Tendsto (fun k ↦ e (k + 1) - c_star) atTop (𝓝[Ico 0 η] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · simpa using (he_lim.comp (tendsto_add_atTop_nat 1)).sub_const c_star
          · filter_upwards [(tendsto_add_atTop_nat 1).eventually he_ev] with k hk
            exact ⟨sub_nonneg.2 (hc_le (k + 1)), by linarith⟩
        exact hcont0.comp hsub0
      have hdist_lim : Tendsto (fun j ↦ dist (z' (σ' j)) x_star) atTop (𝓝 0) := by
        simpa [dist_self] using hσ'_lim.dist (tendsto_const_nhds (x := x_star))
      have hd_sub : Tendsto (fun j ↦ d' (σ' j)) atTop (𝓝 0) :=
        hstep_tendsto'.comp hσ'_mono.tendsto_atTop
      have hψ_sub : Tendsto (fun j ↦ ψ (e (σ' j + 1) - c_star)) atTop (𝓝 0) :=
        hψ_ev.comp hσ'_mono.tendsto_atTop
      have htot_lim : Tendsto (fun j ↦
          dist (z' (σ' j)) x_star + 2 * d' (σ' j) + (b / a) * ψ (e (σ' j + 1) - c_star))
          atTop (𝓝 0) := by
        simpa using (hdist_lim.add (hd_sub.const_mul 2)).add (hψ_sub.const_mul (b / a))
      obtain ⟨J, hKe, hKball⟩ :=
        ((hσ'_mono.tendsto_atTop.eventually he_ev).and
          (htot_lim.eventually (Iio_mem_nhds hρ_pos))).exists
      let K : ℕ := σ' J
      have hKe' : ∀ k ≥ K, e k < c_star + η := fun k hk ↦ (he_anti hk).trans_lt hKe
      have hψ1_nn : 0 ≤ ψ (e (K + 1) - c_star) :=
        hKL.1.nonneg ⟨sub_nonneg.2 (hc_le _), by linarith [hKe' (K + 1) (Nat.le_succ K)]⟩
      have hba_nn : 0 ≤ b / a := (div_pos hb_pos ha_pos).le
      have hstep_of_ball : ∀ m : ℕ, dist (z' (K + m + 1)) x_star < ρ →
          2 * d' (K + m + 1) ≤ d' (K + m) + (b / a) * Δ' (K + m + 1) := fun m hm_ball ↦
        kl_step_le ha_pos hb_pos (norm_nonneg _) hKL (hball hm_ball) (hbot _)
          (htop' _) rfl (he_gt (K + m + 1)) (hKe' (K + m + 1) (by omega)) (hc_le (K + m + 2))
          (he_anti (Nat.le_succ (K + m + 1))) (by linarith [he_desc (K + m + 1)])
          (hrel (K + m + 1))
      have htel_Δ : ∀ N : ℕ, ∑ j ∈ Finset.range N, Δ' (K + j + 1) =
          ψ (e (K + 1) - c_star) - ψ (e (K + N + 1) - c_star) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have hidx : K + N + 1 + 1 = K + (N + 1) + 1 := by omega
          simp only [Δ', hidx]
          ring
      have htrap : ∀ N : ℕ, (∀ j ≤ N, dist (z' (K + j)) x_star < ρ) ∧
          (1 ≤ N → ∑ j ∈ Finset.range (N - 1), d' (K + j + 1) ≤
            d' K + (b / a) * ψ (e (K + 1) - c_star)) := fun N ↦ by
        induction N with
        | zero =>
          refine ⟨fun j hj ↦ ?_, fun h1 ↦ by omega⟩
          rw [Nat.le_zero.1 hj, Nat.add_zero]
          have hd_nn : 0 ≤ d' K := norm_nonneg _
          change dist (z' (σ' J)) x_star < ρ
          linarith [mul_nonneg hba_nn hψ1_nn]
        | succ N ih =>
          rcases ih with ⟨ih_ball, _⟩
          have hsumN : ∑ j ∈ Finset.range N, d' (K + j + 1) ≤
              d' K + (b / a) * ψ (e (K + 1) - c_star) := by
            have hsum_ineq : 2 * ∑ j ∈ Finset.range N, d' (K + j + 1) ≤
                (∑ j ∈ Finset.range N, d' (K + j)) +
                  (b / a) * ∑ j ∈ Finset.range N, Δ' (K + j + 1) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun j hj ↦
                hstep_of_ball j (ih_ball (j + 1) (Finset.mem_range.1 hj))
            have hshift : ∑ j ∈ Finset.range N, d' (K + j) ≤
                d' K + ∑ j ∈ Finset.range N, d' (K + j + 1) := by
              induction N with
              | zero => simp [d', norm_nonneg]
              | succ M _ =>
                rw [Finset.sum_range_succ', Finset.sum_range_succ]
                have hcongr : ∑ j ∈ Finset.range M, d' (K + (j + 1)) =
                    ∑ j ∈ Finset.range M, d' (K + j + 1) := rfl
                rw [add_zero, hcongr]
                linarith [norm_nonneg (z' (K + M + 2) - z' (K + M + 1))]
            have hψN_nn : 0 ≤ ψ (e (K + N + 1) - c_star) :=
              hKL.1.nonneg ⟨sub_nonneg.2 (hc_le _), by linarith [hKe' (K + N + 1) (by omega)]⟩
            rw [htel_Δ N] at hsum_ineq
            nlinarith
          refine ⟨fun j hj ↦ ?_, fun _ ↦ hsumN⟩
          rcases lt_or_eq_of_le hj with hlt | rfl
          · exact ih_ball j (Nat.lt_succ_iff.1 hlt)
          · have hdist_step : dist (z' (K + (N + 1))) (z' K) ≤
                ∑ j ∈ Finset.range (N + 1), d' (K + j) := by
              have hrec : ∀ m : ℕ, dist (z' (K + m)) (z' K) ≤ ∑ j ∈ Finset.range m, d' (K + j) :=
                fun m ↦ by
                induction m with
                | zero => simp
                | succ m ihm =>
                  rw [Finset.sum_range_succ]
                  have htri := dist_triangle (z' (K + (m + 1))) (z' (K + m)) (z' K)
                  have hd_eq : dist (z' (K + (m + 1))) (z' (K + m)) = d' (K + m) := by
                    rw [dist_eq_norm]; rfl
                  linarith
              exact hrec (N + 1)
            have hsum_full : ∑ j ∈ Finset.range (N + 1), d' (K + j) =
                d' K + ∑ j ∈ Finset.range N, d' (K + j + 1) := by
              rw [Finset.sum_range_succ', add_zero, add_comm]
              rfl
            have htri : dist (z' (K + (N + 1))) x_star ≤
                dist (z' (K + (N + 1))) (z' K) + dist (z' K) x_star := dist_triangle _ _ _
            change dist (z' (σ' J)) x_star + 2 * d' (σ' J) +
              (b / a) * ψ (e (σ' J + 1) - c_star) < ρ at hKball
            linarith
      have hsumm_shift : Summable (fun j ↦ d' (j + (K + 1))) :=
        summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (fun N ↦ by
          convert (htrap (N + 1)).2 (Nat.succ_pos N) using 1
          exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega)
      exact (summable_nat_add_iff (K + 1)).1 hsumm_shift
  have hsumm : Summable (fun k ↦ ‖z (k + 1) - z k‖) :=
    (summable_nat_add_iff 1).1 hsumm'
  have hcauchy : CauchySeq z := cauchySeq_of_summable_dist (by
    simpa [dist_eq_norm, norm_sub_rev] using hsumm)
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_eq : z_star = x_star :=
    tendsto_nhds_unique (hz_lim.comp hσ_mono.tendsto_atTop) hσ_lim
  rw [hz_eq] at hz_lim
  exact ⟨hz_lim, hcrit, hsumm⟩

end VariationalAnalysis

end
