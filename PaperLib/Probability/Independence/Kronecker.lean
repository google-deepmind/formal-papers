module

public import PaperLib.Probability.Independence.KolmogorovMaximal.ThreeSeries

import Mathlib.Analysis.PSeries

/-!
# Deterministic Kronecker's Lemma, Maximal Normalizations, and Scalar Three-Series Bridge

This module establishes (under standard Lean axioms):

1. **Deterministic Kronecker's Lemma and Maximal Partial-Sum Bounds**: summation-by-parts proof
   of Kronecker's lemma in any real normed space `E` normalized by a monotone sequence `b N → ∞`,
   the scalar specialization, and running-maximum partial-sum corollaries on `Finset.Icc 1 N`.
2. **Scalar Three-Series Sufficiency Bridge**: isometric 1D Euclidean reduction of
   `ProbabilityTheory.ae_exists_tendsto_sum_range_of_threeSeries` to real-valued independent
   random variables truncated on `(-r, r)`.
3. **Positive Witnesses and Sharpness Counterexamples**: harmonic deterministic and vector-valued
   Rademacher strong-law witnesses, paired with sharpness counterexamples showing necessity of
   both weighted summability and `b N → ∞`.

## Main declarations

* `ProbabilityTheory.tendsto_sum_range_div_atTop_of_summable`,
  `ProbabilityTheory.tendsto_sum_range_succ_div_atTop_of_summable`,
  `ProbabilityTheory.tendsto_sum_range_div_atTop_of_summable_real`,
  `ProbabilityTheory.tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul`,
  `ProbabilityTheory.tendsto_inv_mul_sum_zero_of_tendsto_sum_div`: Kronecker's lemma in real
  normed spaces and in `ℝ`, including inclusive `range (N + 1)` and `(k + 1)`-weighted Cesàro
  corollaries.
* `ProbabilityTheory.tendsto_max_norm_div_atTop_of_tendsto_zero`,
  `ProbabilityTheory.tendsto_max_norm_sum_range_div_atTop_of_tendsto_zero`,
  `ProbabilityTheory.tendsto_max_abs_sum_range_div_atTop_of_tendsto_zero`: running-maximum
  normalizations on `Finset.Icc 1 N`.
* `ProbabilityTheory.ae_exists_tendsto_sum_range_of_threeSeries_real`: scalar sufficiency form of
  Kolmogorov's Three-Series Theorem.
* `ProbabilityTheory.tendsto_harmonic_sum_range_div_atTop`,
  `ProbabilityTheory.ae_tendsto_rademacher_smul_div_atTop`,
  `ProbabilityTheory.exists_kronecker_sharpness_not_summable`,
  `ProbabilityTheory.exists_kronecker_sharpness_not_tendsto_atTop`: deterministic, vector-valued
  stochastic, and sharpness witnesses.

## References

* Dmitry Dudukalov, Artem Logachov, Vladimir Lotov, Timofei Prasolov, Evgeny Prokopenko, et al.,
  *Convergence, Sticking and Escape: Stochastic Dynamics Near Critical Points in SGD*,
  arXiv:2505.18535 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Deterministic Kronecker's Lemma and Maximal Partial-Sum Bounds -/

section Kronecker

private lemma sum_smul_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : ℕ → ℝ) (R : ℕ → E) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), b k • (R (k + 1) - R k) =
      b m • R (m + 1) - b 0 • R 0 -
        ∑ k ∈ Finset.range m, (b (k + 1) - b k) • R (k + 1) := by
  induction m with
  | zero => simp [smul_sub]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k ↦ (b (k + 1) - b k) • R (k + 1))]
    simp only [smul_sub, sub_smul]; abel

private lemma sum_Ico_sub_succ (b : ℕ → ℝ) {K m : ℕ} (hKm : K ≤ m) :
    ∑ k ∈ Finset.Ico K m, (b (k + 1) - b k) = b m - b K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show K + (d + 1) = (K + d) + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right K d), ih (Nat.le_add_right K d)]
    ring

private lemma tendsto_sum_range_div_atTop_of_summable_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℕ → E} {b : ℕ → ℝ} (hb_pos : ∀ k, 0 < b k)
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hsum : ∃ S : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (b k)⁻¹ • x k) atTop (𝓝 S)) :
    Tendsto (fun N ↦ (b N)⁻¹ • ∑ k ∈ Finset.range N, x k) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := hsum
  let R : ℕ → E := fun n ↦ (∑ k ∈ Finset.range n, (b k)⁻¹ • x k) - S
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    simpa only [R, sub_self] using hS.sub (tendsto_const_nhds (x := S))
  have hR_diff (k : ℕ) : x k = b k • (R (k + 1) - R k) := by
    have hdiff : R (k + 1) - R k = (b k)⁻¹ • x k := by simp [R, Finset.sum_range_succ]
    rw [hdiff, smul_smul, mul_inv_cancel₀ (hb_pos k).ne', one_smul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hR_lim (ε / 3) (by positivity)
  let c₀ : ℝ := ‖b 0 • R 0‖ + ‖∑ k ∈ Finset.range K, (b (k + 1) - b k) • R (k + 1)‖
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop hb_top : Tendsto (fun N : ℕ ↦ c₀ / b N) atTop (𝓝 0))
    (ε / 3) (by positivity)
  refine ⟨max (K + 1) N₀, fun N hN ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
  have hm_ge_K : K ≤ m := by omega
  have hb_succ_pos : 0 < b (m + 1) := hb_pos (m + 1)
  have h_id : ∑ k ∈ Finset.range (m + 1), x k = b m • R (m + 1) - b 0 • R 0 -
      (∑ k ∈ Finset.range K, (b (k + 1) - b k) • R (k + 1) +
        ∑ k ∈ Finset.Ico K m, (b (k + 1) - b k) • R (k + 1)) := by
    rw [Finset.sum_range_add_sum_Ico _ hm_ge_K, ← sum_smul_sub_eq b R m]
    exact Finset.sum_congr rfl fun k _ ↦ hR_diff k
  have h_tail :
      ‖∑ k ∈ Finset.Ico K m, (b (k + 1) - b k) • R (k + 1)‖ ≤ b (m + 1) * (ε / 3) := by
    calc ‖∑ k ∈ Finset.Ico K m, (b (k + 1) - b k) • R (k + 1)‖
      _ ≤ ∑ k ∈ Finset.Ico K m, (b (k + 1) - b k) * (ε / 3) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk ↦ by
            have hd : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hb_mono (Nat.le_succ k))
            have hRk := hK (k + 1) (by have := (Finset.mem_Ico.mp hk).1; omega)
            rw [dist_zero_right] at hRk
            rw [norm_smul, Real.norm_of_nonneg hd]
            exact mul_le_mul_of_nonneg_left hRk.le hd)
      _ = (b m - b K) * (ε / 3) := by rw [← Finset.sum_mul, sum_Ico_sub_succ b hm_ge_K]
      _ ≤ b (m + 1) * (ε / 3) := by gcongr; linarith [hb_mono (Nat.le_succ m), hb_pos K]
  have hRm : ‖b m • R (m + 1)‖ ≤ b (m + 1) * (ε / 3) := by
    have h1 := hK (m + 1) (by omega)
    rw [dist_zero_right] at h1
    rw [norm_smul, Real.norm_of_nonneg (hb_pos m).le]
    exact mul_le_mul (hb_mono (Nat.le_succ m)) h1.le (norm_nonneg _) hb_succ_pos.le
  have hnorm_sum : ‖∑ k ∈ Finset.range (m + 1), x k‖ ≤ 2 * (b (m + 1) * (ε / 3)) + c₀ := by
    rw [h_id]
    have htri := (norm_sub_le (b m • R (m + 1) - b 0 • R 0)
      (∑ k ∈ Finset.range K, (b (k + 1) - b k) • R (k + 1) +
        ∑ k ∈ Finset.Ico K m, (b (k + 1) - b k) • R (k + 1))).trans
      (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
    dsimp only [c₀]; linarith
  have hc₀_lt : c₀ / b (m + 1) < ε / 3 := by
    have h1 := hN₀ (m + 1) (le_trans (le_max_right _ _) hN)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (by dsimp only [c₀]; positivity) hb_succ_pos.le)] at h1
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_succ_pos.le),
    inv_mul_eq_div, div_lt_iff₀ hb_succ_pos]
  calc ‖∑ k ∈ Finset.range (m + 1), x k‖
    _ ≤ 2 * (b (m + 1) * (ε / 3)) + c₀ := hnorm_sum
    _ < 2 * (b (m + 1) * (ε / 3)) + (ε / 3) * b (m + 1) := by
        linarith [(div_lt_iff₀ hb_succ_pos).mp hc₀_lt]
    _ = ε * b (m + 1) := by ring

/-- **Kronecker's lemma** in an arbitrary real normed space `E`: if `b : ℕ → ℝ` is monotone with
`b N → ∞` and the weighted series `∑ k < N, (b k)⁻¹ • x k` converges in `E`, then
`(b N)⁻¹ • ∑ k < N, x k → 0` as `N → ∞`. -/
theorem tendsto_sum_range_div_atTop_of_summable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℕ → E} {b : ℕ → ℝ} (hb_mono : Monotone b)
    (hb_top : Tendsto b atTop atTop)
    (hsum : ∃ S : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (b k)⁻¹ • x k) atTop (𝓝 S)) :
    Tendsto (fun N ↦ (b N)⁻¹ • ∑ k ∈ Finset.range N, x k) atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hb_top.eventually_gt_atTop (0 : ℝ))
  let x' : ℕ → E := fun k ↦ if k < K₀ then 0 else x k
  let b' : ℕ → ℝ := fun k ↦ if k < K₀ then b K₀ else b k
  have hb'_pos : ∀ k, 0 < b' k := fun k ↦ by
    dsimp only [b']; split_ifs with h; exacts [hK₀ K₀ le_rfl, hK₀ k (not_lt.mp h)]
  have hb'_mono : Monotone b' := fun j k hjk ↦ by
    dsimp only [b']; split_ifs with hj hk
    exacts [le_rfl, hb_mono (not_lt.mp hk), by omega, hb_mono hjk]
  have hb'_top : Tendsto b' atTop atTop :=
    hb_top.congr' ((eventually_ge_atTop K₀).mono fun k hk ↦ by simp [b', not_lt.mpr hk])
  obtain ⟨S, hS⟩ := hsum
  have hsum' : ∃ S' : E,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (b' k)⁻¹ • x' k) atTop (𝓝 S') := by
    let c := ∑ k ∈ Finset.range K₀, (b k)⁻¹ • x k
    refine ⟨S - c, (hS.sub_const c).congr' ((eventually_ge_atTop K₀).mono fun N hN ↦ ?_)⟩
    have h1 : ∑ k ∈ Finset.range N, (b k)⁻¹ • x k - c =
        ∑ k ∈ Finset.Ico K₀ N, (b k)⁻¹ • x k := by
      dsimp only [c]
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ (b k)⁻¹ • x k) hN, add_sub_cancel_left]
    have h2 : ∑ k ∈ Finset.range N, (b' k)⁻¹ • x' k =
        ∑ k ∈ Finset.Ico K₀ N, (b' k)⁻¹ • x' k := by
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ (b' k)⁻¹ • x' k) hN,
        Finset.sum_eq_zero (fun k hk ↦ by simp [x', Finset.mem_range.mp hk]), zero_add]
    dsimp only; rw [h1, h2]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [b', x', not_lt.mpr (Finset.mem_Ico.mp hk).1]
  have hmain := tendsto_sum_range_div_atTop_of_summable_pos hb'_pos hb'_mono hb'_top hsum'
  have hpref : Tendsto (fun N : ℕ ↦ (b' N)⁻¹ • ∑ k ∈ Finset.range K₀, x k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_smul] using
      (tendsto_inv_atTop_zero.comp hb'_top).smul_const (∑ k ∈ Finset.range K₀, x k)
  have hcomb : Tendsto (fun N : ℕ ↦
      (b' N)⁻¹ • ∑ k ∈ Finset.range N, x' k + (b' N)⁻¹ • ∑ k ∈ Finset.range K₀, x k)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hmain.add hpref
  refine hcomb.congr' ((eventually_ge_atTop K₀).mono fun N hN ↦ ?_)
  dsimp only
  have hsum_eq : ∑ k ∈ Finset.range N, x' k + ∑ k ∈ Finset.range K₀, x k =
      ∑ k ∈ Finset.range N, x k := by
    have h1 : ∑ k ∈ Finset.range N, x' k = ∑ k ∈ Finset.Ico K₀ N, x k := by
      rw [← Finset.sum_range_add_sum_Ico x' hN,
        Finset.sum_eq_zero (fun k hk ↦ by simp [x', Finset.mem_range.mp hk]), zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [x', not_lt.mpr (Finset.mem_Ico.mp hk).1]
    rw [h1, add_comm, Finset.sum_range_add_sum_Ico x hN]
  simp only [b', not_lt.mpr hN, ↓reduceIte]
  rw [← smul_add, hsum_eq]

/-- Scalar specialization of **Kronecker's lemma**. -/
theorem tendsto_sum_range_div_atTop_of_summable_real {x : ℕ → ℝ} {b : ℕ → ℝ}
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hsum : ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, x k / b k) atTop (𝓝 S)) :
    Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 0) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using tendsto_sum_range_div_atTop_of_summable
    (x := x) (b := b) hb_mono hb_top (by simpa only [smul_eq_mul, inv_mul_eq_div] using hsum)

/-- Inclusive `Finset.range (N + 1)` form of **Kronecker's lemma** in an arbitrary real normed
space `E`. -/
theorem tendsto_sum_range_succ_div_atTop_of_summable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℕ → E} {b : ℕ → ℝ} (hb_mono : Monotone b)
    (hb_top : Tendsto b atTop atTop)
    (hsum : ∃ S : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (b k)⁻¹ • x k) atTop (𝓝 S)) :
    Tendsto (fun N ↦ (b N)⁻¹ • ∑ k ∈ Finset.range (N + 1), x k) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := hsum
  have hbase := tendsto_sum_range_div_atTop_of_summable hb_mono hb_top ⟨S, hS⟩
  have hterm : Tendsto (fun N ↦ (b N)⁻¹ • x N) atTop (𝓝 0) := by
    have hdiff := ((tendsto_add_atTop_iff_nat 1).mpr hS).sub hS
    simpa only [sub_self, Finset.sum_range_succ, add_sub_cancel_left] using hdiff
  have hadd := hbase.add hterm
  rw [add_zero] at hadd
  refine hadd.congr fun N ↦ ?_
  rw [Finset.sum_range_succ, smul_add]

/-- **Kronecker's Lemma** in a real normed vector space: if a sequence `(a_k)` in `E` satisfies
`∑ k < N, (k + 1)⁻¹ • a_k → S` as `N → ∞`, then `(N : ℝ)⁻¹ • ∑ k < N, a_k → 0`. -/
theorem tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ → E} {S : E}
    (ha : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ • a k) atTop (𝓝 S)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, a k) atTop (𝓝 0) := by
  have hb_mono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) :=
    fun _ _ hjk ↦ add_le_add_left (Nat.cast_le.mpr hjk) 1
  have hb_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hkron := tendsto_sum_range_div_atTop_of_summable hb_mono hb_top ⟨S, ha⟩
  have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hsmul : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) / (N : ℝ)) •
      (((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range N, a k)) atTop (𝓝 ((1 : ℝ) • (0 : E))) :=
    hratio.smul hkron
  rw [one_smul] at hsmul
  refine hsmul.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [smul_smul]
  congr 1
  field_simp [hN0, hN1]

/-- Scalar real specialization of **Kronecker's Lemma**: if `∑ k < N, a_k / (k + 1) → S`,
then `(N : ℝ)⁻¹ * ∑ k < N, a_k → 0` as `N → ∞`. -/
theorem tendsto_inv_mul_sum_zero_of_tendsto_sum_div
    {a : ℕ → ℝ} {S : ℝ}
    (ha : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k / ((k : ℝ) + 1)) atTop (𝓝 S)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a k) atTop (𝓝 0) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul (E := ℝ) (a := a) (S := S)
      (by simpa only [smul_eq_mul, ← div_eq_inv_mul] using ha)

/-- Running-maximum corollary for any sequence `s : ℕ → E` normalized by `b N → ∞`. -/
theorem tendsto_max_norm_div_atTop_of_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ → E} {b : ℕ → ℝ} (hb_mono : Monotone b)
    (hb_top : Tendsto b atTop atTop) (hs : Tendsto (fun N ↦ (b N)⁻¹ • s N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ((Finset.Icc 1 N).sup (fun k ↦ ‖s k‖₊)).toReal / b N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hb_top.eventually_gt_atTop (0 : ℝ))
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_zero_iff_norm_tendsto_zero.mp hs) (ε / 2) (half_pos hε)
  let K := max 1 (max K₁ K₂)
  let M : ℝ := ((Finset.Icc 1 K).sup (fun k ↦ ‖s k‖₊)).toReal
  have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop hb_top : Tendsto (fun N : ℕ ↦ M / b N) atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  refine ⟨max K N₀, fun N hN ↦ ?_⟩
  have hNK : K ≤ N := (le_max_left K N₀).trans hN
  have hbN_pos : 0 < b N := hK₁ N ((le_max_left K₁ K₂).trans ((le_max_right 1 _).trans hNK))
  have hsup_le : ((Finset.Icc 1 N).sup (fun k ↦ ‖s k‖₊)).toReal ≤ max M ((ε / 2) * b N) := by
    have hle_nn : (Finset.Icc 1 N).sup (fun k ↦ ‖s k‖₊) ≤
        ⟨max M ((ε / 2) * b N), le_max_of_le_left hM_nn⟩ := by
      refine Finset.sup_le fun k hk ↦ ?_
      change ‖s k‖ ≤ max M ((ε / 2) * b N)
      by_cases hkK : k ≤ K
      · refine le_max_of_le_left ?_
        exact_mod_cast (Finset.le_sup (f := fun j ↦ ‖s j‖₊)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkK⟩))
      · refine le_max_of_le_right ?_
        have hk_ge_K : K ≤ k := (not_le.mp hkK).le
        have hbk_pos : 0 < b k :=
          hK₁ k ((le_max_left K₁ K₂).trans ((le_max_right 1 _).trans hk_ge_K))
        have hsk_lt := hK₂ k ((le_max_right K₁ K₂).trans ((le_max_right 1 _).trans hk_ge_K))
        rw [dist_zero_right, Real.norm_eq_abs, abs_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hbk_pos.le), inv_mul_eq_div] at hsk_lt
        exact ((div_le_iff₀ hbk_pos).mp hsk_lt.le).trans
          (mul_le_mul_of_nonneg_left (hb_mono (Finset.mem_Icc.mp hk).2) (half_pos hε).le)
    exact_mod_cast hle_nn
  have hM_lt : M / b N < ε / 2 := by
    have h1 := hN₀ N ((le_max_right K N₀).trans hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hM_nn hbN_pos.le)] at h1
  have hmax_lt : max M ((ε / 2) * b N) < ε * b N :=
    max_lt (((div_lt_iff₀ hbN_pos).mp hM_lt).trans (by nlinarith)) (by nlinarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hbN_pos.le)]
  exact (div_lt_iff₀ hbN_pos).mpr (hsup_le.trans_lt hmax_lt)

/-- Running-maximum partial-sum corollary in any real seminormed space `E`. -/
theorem tendsto_max_norm_sum_range_div_atTop_of_tendsto_zero {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → E} {b : ℕ → ℝ}
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hx : Tendsto (fun N ↦ (b N)⁻¹ • ∑ j ∈ Finset.range N, x j) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦ ((Finset.Icc 1 N).sup (fun k ↦ ‖∑ j ∈ Finset.range k, x j‖₊)).toReal / b N)
      atTop (𝓝 0) :=
  tendsto_max_norm_div_atTop_of_tendsto_zero hb_mono hb_top hx

/-- Scalar running-maximum partial-sum corollary. -/
theorem tendsto_max_abs_sum_range_div_atTop_of_tendsto_zero {x : ℕ → ℝ} {b : ℕ → ℝ}
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hx : Tendsto (fun N ↦ (∑ j ∈ Finset.range N, x j) / b N) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦ ((Finset.Icc 1 N).sup (fun k ↦ ‖∑ j ∈ Finset.range k, x j‖₊)).toReal / b N)
      atTop (𝓝 0) :=
  tendsto_max_norm_sum_range_div_atTop_of_tendsto_zero (x := x) (b := b) hb_mono hb_top <| by
    simpa only [smul_eq_mul, inv_mul_eq_div] using hx

end Kronecker

/-! ### 2. Scalar Three-Series Sufficiency Bridge -/

section ThreeSeriesRealBridge

private noncomputable def toEuclidean1D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

private noncomputable def fromEuclidean1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

private lemma norm_toEuclidean1D (x : ℝ) : ‖toEuclidean1D x‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [toEuclidean1D, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma fromEuclidean1D_toEuclidean1D (x : ℝ) : fromEuclidean1D (toEuclidean1D x) = x := by
  simp [fromEuclidean1D, toEuclidean1D]

private lemma truncBall_toEuclidean1D (r x : ℝ) :
    truncBall r (toEuclidean1D x) = toEuclidean1D (if |x| < r then x else 0) := by
  rw [truncBall_apply, norm_toEuclidean1D]
  split_ifs with h
  · rfl
  · ext i; simp [toEuclidean1D]

/-- Scalar specialization of **Kolmogorov's Three-Series Theorem** (sufficiency). -/
theorem ae_exists_tendsto_sum_range_of_threeSeries_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) (hind : iIndepFun X μ) {r : ℝ}
    (htail : Summable (fun k ↦ μ.real {ω | r ≤ |X k ω|}))
    (hmean : ∃ m : ℝ, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ∫ ω, (if |X k ω| < r then X k ω else 0) ∂μ)
      atTop (𝓝 m))
    (hvar : Summable (fun k ↦ ∫ ω,
      ((if |X k ω| < r then X k ω else 0) -
        ∫ ω', (if |X k ω'| < r then X k ω' else 0) ∂μ) ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, X k ω) atTop (𝓝 S) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ toEuclidean1D (X k ω)
  have hint_trunc (k : ℕ) : Integrable (fun ω ↦ if |X k ω| < r then X k ω else 0) μ := by
    refine Integrable.of_bound
      (((measurable_id.ite (isOpen_lt continuous_abs continuous_const).measurableSet
        measurable_const).comp_aemeasurable (hX k)).aestronglyMeasurable)
      (max r 0) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; split_ifs with h; exacts [h.le.trans (le_max_left r 0), by simp]
  have hint_eq (k : ℕ) : ∫ ω, truncBall r (Y k ω) ∂μ =
      toEuclidean1D (∫ ω, (if |X k ω| < r then X k ω else 0) ∂μ) := by
    simp only [Y, truncBall_toEuclidean1D]; exact toEuclidean1D.integral_comp_comm (hint_trunc k)
  obtain ⟨m, hm⟩ := hmean
  have hmeanY : ∃ m' : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ∫ ω, truncBall r (Y k ω) ∂μ) atTop (𝓝 m') :=
    ⟨toEuclidean1D m, ((toEuclidean1D.continuous.tendsto m).comp hm).congr fun N ↦ by
      simp only [Function.comp_apply, map_sum, hint_eq]⟩
  have hvarY : Summable (fun k ↦
      ∫ ω, ‖truncBall r (Y k ω) - ∫ ω', truncBall r (Y k ω') ∂μ‖ ^ 2 ∂μ) :=
    hvar.congr fun k ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
      rw [hint_eq k]; simp only [Y, truncBall_toEuclidean1D, ← map_sub, norm_toEuclidean1D, sq_abs])
  filter_upwards [ae_exists_tendsto_sum_range_of_threeSeries
    (fun k ↦ toEuclidean1D.continuous.measurable.comp_aemeasurable (hX k))
    (hind.comp (fun _ ↦ toEuclidean1D) fun _ ↦ toEuclidean1D.continuous.measurable)
    (htail.congr fun k ↦ by congr 1; ext ω; simp [norm_toEuclidean1D]) hmeanY hvarY]
    with ω ⟨S, hS⟩
  refine ⟨fromEuclidean1D S, ((fromEuclidean1D.continuous.tendsto S).comp hS).congr fun N ↦ ?_⟩
  simp only [Function.comp_apply, map_sum, fromEuclidean1D_toEuclidean1D]

end ThreeSeriesRealBridge

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section KroneckerWitnesses

/-- Deterministic harmonic Kronecker witness: the harmonic terms `((k : ℝ) + 1)⁻¹` are not
summable, yet weighting by `b k = (k : ℝ) + 1` produces the convergent Basel series and hence
both partial sums and running maxima normalized by `(N : ℝ) + 1` converge to `0`. -/
theorem tendsto_harmonic_sum_range_div_atTop :
    ¬ Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) ∧
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ / ((k : ℝ) + 1)) ∧
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) / ((N : ℝ) + 1))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        ((Finset.Icc 1 N).sup (fun k ↦ ‖∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹‖₊)).toReal /
          ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have hb_mono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) :=
    fun _ _ hjk ↦ add_le_add_left (Nat.cast_le.mpr hjk) 1
  have hb_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hnot_sum : ¬ Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := fun h ↦
    Real.not_summable_natCast_inv
      ((summable_nat_add_iff 1).mp (h.congr fun k ↦ by push_cast; rfl))
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ / ((k : ℝ) + 1)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun k ↦ by
      push_cast; field_simp
  have hconv := tendsto_sum_range_div_atTop_of_summable_real hb_mono hb_top
    ⟨_, hsum.hasSum.tendsto_sum_nat⟩
  exact ⟨hnot_sum, hsum, hconv,
    tendsto_max_abs_sum_range_div_atTop_of_tendsto_zero hb_mono hb_top hconv⟩

-- Existential harmonic witness verifying joint satisfiability of Kronecker's lemma on a
-- non-summable sequence.
example :
    ∃ x b : ℕ → ℝ, Monotone b ∧ Tendsto b atTop atTop ∧ ¬ Summable x ∧
      Summable (fun k ↦ x k / b k) ∧
      Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ((Finset.Icc 1 N).sup (fun k ↦ ‖∑ j ∈ Finset.range k, x j‖₊)).toReal /
        b N) atTop (𝓝 0) := by
  obtain ⟨hnot, hsum, hconv, hmax⟩ := tendsto_harmonic_sum_range_div_atTop
  exact ⟨fun k ↦ ((k : ℝ) + 1)⁻¹, fun k ↦ (k : ℝ) + 1,
    fun _ _ hjk ↦ add_le_add_left (Nat.cast_le.mpr hjk) 1,
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop, hnot, hsum, hconv, hmax⟩

/-- Vector-valued Rademacher strong-law witness in `ℝ^d`: combining harmonic-Rademacher
convergence from Kolmogorov's series theory with normed-space Kronecker's lemma yields almost-sure
convergence to `0` of partial sums and running maxima of unscaled Rademacher vectors
`ω k • v` normalized by `(N : ℝ) + 1`. -/
theorem ae_tendsto_rademacher_smul_div_atTop {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range N, (ω k) • v) atTop (𝓝 0)) ∧
    (∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      Tendsto (fun N : ℕ ↦
        ((Finset.Icc 1 N).sup (fun k ↦ ‖∑ j ∈ Finset.range k, (ω j) • v‖₊)).toReal /
          ((N : ℝ) + 1)) atTop (𝓝 0)) := by
  have hb_mono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) :=
    fun _ _ hjk ↦ add_le_add_left (Nat.cast_le.mpr hjk) 1
  have hb_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hae : ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range N, (ω k) • v) atTop (𝓝 0) := by
    filter_upwards [ae_exists_tendsto_harmonic_rademacher_smul v] with ω ⟨S, hS⟩
    exact tendsto_sum_range_div_atTop_of_summable hb_mono hb_top
      ⟨S, hS.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ (smul_smul _ _ v).symm⟩
  exact ⟨hae, hae.mono fun _ hω ↦
    tendsto_max_norm_sum_range_div_atTop_of_tendsto_zero hb_mono hb_top hω⟩

/-- Sharpness of the weighted-series convergence hypothesis in Kronecker's lemma: for `x k = 1`
and `b k = (k : ℝ) + 1`, `b` is monotone with `b N → ∞`, yet `∑ x k / b k` diverges harmonically
and `(∑ k < N, x k) / b N → 1 ≠ 0`. -/
theorem exists_kronecker_sharpness_not_summable :
    ∃ x b : ℕ → ℝ, Monotone b ∧ Tendsto b atTop atTop ∧ ¬ Summable (fun k ↦ x k / b k) ∧
      Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 1) ∧
      ¬ Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun _ ↦ 1
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hb_mono : Monotone b := fun _ _ hjk ↦ add_le_add_left (Nat.cast_le.mpr hjk) 1
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hnot_sum : ¬ Summable (fun k ↦ x k / b k) := fun h ↦
    tendsto_harmonic_sum_range_div_atTop.1 (h.congr fun k ↦ by simp [x, b, one_div])
  have hlim1 : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 1) := by
    have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / b N) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hb_top)
    refine hsub.congr fun N ↦ ?_
    have hb_pos : 0 < b N := by dsimp only [b]; positivity
    simp only [x, b, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [hb_pos.ne']; ring
  exact ⟨x, b, hb_mono, hb_top, hnot_sum, hlim1,
    fun h0 ↦ one_ne_zero (tendsto_nhds_unique hlim1 h0)⟩

/-- Sharpness of the `b N → ∞` divergence hypothesis in Kronecker's lemma: for `x 0 = 1`,
`x (k + 1) = 0`, and constant `b k = 1`, `b` is monotone and `∑ x k / b k` is summable, yet
`(∑ k < N, x k) / b N → 1 ≠ 0`. -/
theorem exists_kronecker_sharpness_not_tendsto_atTop :
    ∃ x b : ℕ → ℝ, Monotone b ∧ ¬ Tendsto b atTop atTop ∧ Summable (fun k ↦ x k / b k) ∧
      Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 1) ∧
      ¬ Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let b : ℕ → ℝ := fun _ ↦ 1
  have hb_not_top : ¬ Tendsto b atTop atTop := fun hb ↦ by
    obtain ⟨k, hk⟩ := (hb.eventually_gt_atTop (1 : ℝ)).exists
    exact lt_irrefl (1 : ℝ) hk
  have hsum : Summable (fun k ↦ x k / b k) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [x, b, Finset.mem_singleton.mpr.mt hk]
  have hlim1 : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, x k) / b N) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    dsimp only [x, b]
    rw [div_one, Finset.sum_ite_eq' (Finset.range N) 0 (fun _ ↦ (1 : ℝ)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr hN) h)]
  exact ⟨x, b, monotone_const, hb_not_top, hsum, hlim1,
    fun h0 ↦ one_ne_zero (tendsto_nhds_unique hlim1 h0)⟩

end KroneckerWitnesses

end ProbabilityTheory
