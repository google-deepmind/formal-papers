/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.DifferenceMap

import Mathlib.Data.EReal.BigOperators

/-!
# Local Lipschitz Regularity and Truncated Finite-Net Estimates for Sum of Translates

This module proves local Lipschitz continuity of `SumOfTranslates.intervalDiffMap` on compact
subsets of `SumOfTranslates.intervalAdmissibleSet`, together with the truncated field, finite-net,
and piecewise-active branch Lipschitz estimates needed for the anti-Lipschitz theorem.

## Main declarations

* `SumOfTranslates.exists_lipschitzOnWith_intervalDiffMap`.
* `SumOfTranslates.exists_gap_and_bounds_on_compact`, `SumOfTranslates.exists_singular_cutoff`,
  `SumOfTranslates.exists_kernel_lipschitz_away`, `SumOfTranslates.exists_kernel_lower_bound_away`.
* `SumOfTranslates.truncField`, `SumOfTranslates.intervalMax_truncField_eq`,
  `SumOfTranslates.intervalMax_truncField_ge_of_gap`, `SumOfTranslates.exists_finite_net_Icc`,
  `SumOfTranslates.truncBranch`, `SumOfTranslates.lipschitzOnWith_truncBranch`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace SumOfTranslates

/-! ### Geometric separation, cutoff, and kernel regularity helpers -/

private theorem fin_add_two_cases {n : ℕ} (i : Fin (n + 2)) :
    i = 0 ∨ i = Fin.last (n + 1) ∨ ∃ j : Fin n, i = j.castSucc.succ := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hn : i.val = n + 1
    · exact Or.inr (Or.inl (Fin.ext hn))
    · exact Or.inr (Or.inr ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Fin.ext (by simp; omega)⟩)

private theorem finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hf a (Finset.mem_insert_self a u),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- Every point of `intervalPiece z k` lies in $[0, 1]$ when `z ∈ closedIntervalSimplex n`. -/
theorem intervalPiece_mem_Icc {n : ℕ} {z : Fin n → ℝ} (hz : z ∈ closedIntervalSimplex n)
    {k : Fin (n + 1)} {t : ℝ} (ht : t ∈ intervalPiece z k) : t ∈ Icc (0 : ℝ) 1 := by
  rw [intervalPiece_def, mem_Icc] at ht
  have h0 := (hz (Fin.zero_le k.castSucc)).trans ht.1
  have h1 := ht.2.trans (hz (Fin.le_last k.succ))
  rw [extendedNode_zero] at h0; rw [extendedNode_last] at h1
  exact ⟨h0, h1⟩

/-- Sign orientation of $t - x_j$ for $t \in I_k(x)$. -/
theorem intervalPiece_sign_bounds {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ closedIntervalSimplex n) {k : Fin (n + 1)} {t : ℝ} (ht : t ∈ intervalPiece x k)
    (j : Fin n) : (j.val < k.val → x j ≤ t) ∧ (k.val ≤ j.val → t ≤ x j) := by
  rw [intervalPiece_def, mem_Icc] at ht
  refine ⟨fun hjk ↦ ?_, fun hkj ↦ ?_⟩
  · have hxle := hx (Fin.le_def.mpr (by dsimp; omega) : j.castSucc.succ ≤ k.castSucc)
    rw [extendedNode_castSucc_succ] at hxle; exact hxle.trans ht.1
  · have hxle := hx (Fin.le_def.mpr (by dsimp; omega) : k.succ ≤ j.castSucc.succ)
    rw [extendedNode_castSucc_succ] at hxle; exact ht.2.trans hxle

/-- Uniform boundary separation of coordinates from minimum subinterval gap $\Delta$. -/
theorem coord_mem_Icc_of_gap {n : ℕ} {z : Fin n → ℝ} {Δ : ℝ}
    (hz : z ∈ closedIntervalSimplex n)
    (hgap : ∀ k : Fin (n + 1), Δ ≤ extendedNode z k.succ - extendedNode z k.castSucc)
    (j : Fin n) : Δ ≤ z j ∧ z j ≤ 1 - Δ := by
  have h0 := hgap 0
  have hn1 := hgap (Fin.last n)
  have hj0 : extendedNode z (0 : Fin (n + 1)).succ ≤ extendedNode z j.castSucc.succ :=
    hz (Fin.le_def.mpr (by simp))
  have hjn : extendedNode z j.castSucc.succ ≤ extendedNode z (Fin.last n).castSucc :=
    hz (Fin.le_def.mpr (by simp))
  rw [extendedNode_castSucc_succ] at hj0 hjn
  rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, extendedNode_zero] at h0
  rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, extendedNode_last] at hn1
  exact ⟨by linarith, by linarith⟩

/-- Persistence of interval-piece membership under small coordinate perturbations when
$t$ is separated from all coordinates. -/
theorem intervalPiece_of_dist_sep {n : ℕ} {a b : Fin n → ℝ} {k : Fin (n + 1)}
    {t δ_sep δ_err : ℝ} (ht : t ∈ intervalPiece a k) (ht01 : t ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ j : Fin n, δ_sep ≤ |t - a j|) (hdist : ∀ j : Fin n, |a j - b j| ≤ δ_err)
    (herr : δ_err ≤ δ_sep) : t ∈ intervalPiece b k := by
  rw [intervalPiece_def, mem_Icc] at ht ⊢
  constructor
  · by_cases hk0 : k.val = 0
    · rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), extendedNode_zero]; exact ht01.1
    · have hle_t : a ⟨k.val - 1, by have := k.isLt; omega⟩ ≤ t := by
        rw [← extendedNode_castSucc_of_ne_zero a hk0]; exact ht.1
      have hs := hsep ⟨k.val - 1, by have := k.isLt; omega⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle_t)] at hs
      have hd := (abs_le.mp (hdist ⟨k.val - 1, by have := k.isLt; omega⟩)).1
      rw [extendedNode_castSucc_of_ne_zero b hk0]; linarith
  · by_cases hkn : k.val = n
    · rw [show k.succ = Fin.last (n + 1) from Fin.ext (by simp [hkn]), extendedNode_last]
      exact ht01.2
    · have hlt_n : k.val < n := by have := k.isLt; omega
      have hle_t : t ≤ a ⟨k.val, hlt_n⟩ := by
        rw [← extendedNode_succ_of_lt a hlt_n]; exact ht.2
      have hs := hsep ⟨k.val, hlt_n⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_t)] at hs
      have hd := (abs_le.mp (hdist ⟨k.val, hlt_n⟩)).2
      rw [extendedNode_succ_of_lt b hlt_n]; linarith

/-- Finiteness (lower) of `sumTranslates` when $t$ is separated from all nodes. -/
theorem sumTranslates_ne_bot_of_sep {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) {z : Fin n → ℝ} (hz : z ∈ closedIntervalSimplex n)
    {Δ δ : ℝ} (hδ : 0 < δ) (hδΔ : δ ≤ Δ)
    (hgap : ∀ k : Fin (n + 1), Δ ≤ extendedNode z k.succ - extendedNode z k.castSucc)
    {k : Fin (n + 1)} {t : ℝ} (ht_piece : t ∈ intervalPiece z k) (ht01 : t ∈ Icc (0 : ℝ) 1)
    (hJ_nbot : J t ≠ ⊥) (hsep : ∀ j : Fin n, δ ≤ |t - z j|) :
    sumTranslates K J z t ≠ ⊥ := by
  rw [sumTranslates_apply, EReal.add_ne_bot_iff, pureSumTranslates_apply]
  refine ⟨hJ_nbot, finset_sum_ne_bot Finset.univ fun j _ ↦ ?_⟩
  have hloc := coord_mem_Icc_of_gap hz hgap j
  have hsgn := intervalPiece_sign_bounds hz ht_piece j
  have hs := hsep j
  rcases lt_or_ge j.val k.val with hjk | hkj
  · rw [abs_of_nonneg (sub_nonneg.mpr (hsgn.1 hjk))] at hs
    exact (hK j).ne_bot_pos _ ⟨by linarith, by linarith [ht01.2, hloc.1]⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsgn.2 hkj))] at hs
    exact (hK j).ne_bot_neg _ ⟨by linarith [ht01.1, hloc.2], by linarith⟩

/-- Coercion of finite `sumTranslates` to real sums. -/
theorem sumTranslates_eq_coe_of_ne_bot {n : ℕ} {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, IsKernelFun (K j)) {BJ : ℝ}
    (hBJ : ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (BJ : EReal)) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hF_nbot : sumTranslates K J x t ≠ ⊥) :
    sumTranslates K J x t =
      (((J t).toReal + ∑ j : Fin n, (K j (t - x j)).toReal : ℝ) : EReal) := by
  have hJ_nbot : J t ≠ ⊥ := fun hb ↦ hF_nbot (by rw [sumTranslates_apply, hb, EReal.bot_add])
  have hJ_ntop : J t ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hBJ t ht)
  have hK_coe : ∀ j, ((K j (t - x j)).toReal : EReal) = K j (t - x j) := fun j ↦ by
    have hnt := (hK j).ne_top (t - x j)
      ⟨by linarith [ht.1, (hx j).2], by linarith [ht.2, (hx j).1]⟩
    have hnb : K j (t - x j) ≠ ⊥ := fun hb ↦ hF_nbot <| by
      rw [sumTranslates_apply, pureSumTranslates_apply,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ K i (t - x i)) (Finset.mem_univ j),
        hb, EReal.bot_add, EReal.add_bot]
    exact EReal.coe_toReal hnt hnb
  rw [sumTranslates_apply, pureSumTranslates_apply, EReal.coe_add, EReal.coe_toReal hJ_ntop hJ_nbot,
    EReal.coe_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hK_coe j).symm

/-- Uniform positive subinterval gap and uniform bounds on interval maxima over a nonempty
compact subset $C \subseteq Y$. -/
theorem exists_gap_and_bounds_on_compact {n : ℕ} {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (B : EReal))
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) (hCne : C.Nonempty)
    (hCY : C ⊆ intervalAdmissibleSet K J) :
    ∃ (Δ m_min m_max : ℝ), 0 < Δ ∧
      (∀ z ∈ C, ∀ k : Fin (n + 1), Δ ≤ extendedNode z k.succ - extendedNode z k.castSucc) ∧
      (∀ z ∈ C, ∀ k : Fin (n + 1), (m_min : EReal) ≤ intervalMax K J z k) ∧
      (∀ z ∈ C, ∀ k : Fin (n + 1), |(intervalMax K J z k).toReal| ≤ m_max) := by
  have hgap_ex : ∀ k : Fin (n + 1), ∃ d > 0,
      ∀ z ∈ C, d ≤ extendedNode z k.succ - extendedNode z k.castSucc := fun k ↦ by
    obtain ⟨z₀, hz₀, hmin⟩ := hC.exists_isMinOn hCne
      ((continuous_extendedNode k.succ).sub (continuous_extendedNode k.castSucc)).continuousOn
    exact ⟨_, sub_pos.mpr ((mem_intervalSimplex_iff.mp
      (intervalAdmissibleSet_subset_intervalSimplex hKs (hCY hz₀)))
      (Fin.castSucc_lt_succ (i := k))), fun z hz ↦ hmin hz⟩
  choose d hdpos hd using hgap_ex
  have hm_ex : ∀ k : Fin (n + 1), ∃ a b : ℝ,
      ∀ z ∈ C, (a : EReal) ≤ intervalMax K J z k ∧ |(intervalMax K J z k).toReal| ≤ b := fun k ↦ by
    have hcont : ContinuousOn (fun z ↦ (intervalMax K J z k).toReal) C :=
      (continuousOn_toReal_intervalMax hK hKs hJ k).mono hCY
    obtain ⟨z₁, _, hmin⟩ := hC.exists_isMinOn hCne hcont
    obtain ⟨z₂, _, hmax⟩ := hC.exists_isMaxOn hCne hcont.abs
    refine ⟨(intervalMax K J z₁ k).toReal, |(intervalMax K J z₂ k).toReal|, fun z hz ↦ ?_⟩
    have hzm := mem_intervalAdmissibleSet_iff.mp (hCY hz)
    have hcoe := EReal.coe_toReal (intervalMax_ne_top hK hJ hzm.1 k) (hzm.2 k)
    exact ⟨by rw [← hcoe, EReal.coe_le_coe_iff]; exact hmin hz, hmax hz⟩
  choose a b hab using hm_ex
  exact ⟨Finset.univ.inf' Finset.univ_nonempty d,
    Finset.univ.inf' Finset.univ_nonempty a, Finset.univ.sup' Finset.univ_nonempty b,
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ hdpos k,
    fun z hz k ↦ (Finset.inf'_le d (Finset.mem_univ k)).trans (hd k z hz),
    fun z hz k ↦ (EReal.coe_le_coe_iff.mpr (Finset.inf'_le a (Finset.mem_univ k))).trans
      (hab k z hz).1,
    fun z hz k ↦ (hab k z hz).2.trans (Finset.le_sup' b (Finset.mem_univ k))⟩

/-- Uniform singular cutoff distance around nodes below any real threshold $T$. -/
theorem exists_singular_cutoff {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    {BJ : ℝ} (hBJ : ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (BJ : EReal))
    {BK : Fin n → ℝ} (hBK : ∀ j t, t ∈ Icc (-1 : ℝ) 1 → K j t ≤ (BK j : EReal)) (T : ℝ) :
    ∃ δ₁ > 0, ∀ x : Fin n → ℝ, (∀ j, x j ∈ Icc (0 : ℝ) 1) → ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ j : Fin n, |t - x j| < δ₁) → sumTranslates K J x t < (T : EReal) := by
  let sumPosBK : ℝ := ∑ j : Fin n, max (BK j) 0
  have hδ_ex : ∀ j : Fin n, ∃ δ > 0, ∀ r : ℝ, |r| < δ →
      K j r < ((T - BJ - sumPosBK : ℝ) : EReal) := fun j ↦ by
    have hcont : Tendsto (K j) (𝓝 0) (𝓝 ⊥) := by
      simpa [isSingularKernel_iff.mp (hKs j)] using (hK j).continuousAt_zero.tendsto
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((EReal.tendsto_nhds_bot_iff_real.mp hcont) (T - BJ - sumPosBK))
    exact ⟨δ, hδpos, fun r hr ↦ hδ (by simpa [Real.dist_eq] using hr)⟩
  choose δ hδpos hδ using hδ_ex
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδpos j, ?_⟩
  rintro x hx t ht ⟨j₀, hj₀⟩
  have hlt_j := hδ j₀ (t - x j₀) (hj₀.trans_le (Finset.inf'_le δ (Finset.mem_univ j₀)))
  have hrest : ∑ j ∈ Finset.univ.erase j₀, K j (t - x j) ≤ (sumPosBK : EReal) := by
    have h1 : ∑ j ∈ Finset.univ.erase j₀, K j (t - x j) ≤
        ((∑ j ∈ Finset.univ.erase j₀, max (BK j) 0 : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_le_sum fun j _ ↦ (hBK j _ ⟨by linarith [ht.1, (hx j).2],
        by linarith [ht.2, (hx j).1]⟩).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    exact h1.trans (EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ ↦ le_max_right _ _))
  have hpure : pureSumTranslates K x t < ((T - BJ : ℝ) : EReal) := by
    rw [pureSumTranslates_apply,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ K j (t - x j)) (Finset.mem_univ j₀)]
    refine (EReal.add_lt_add_of_lt_of_le' hlt_j hrest (EReal.coe_ne_bot _)
      (fun h _ ↦ absurd h (EReal.coe_ne_top _))).trans_le ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  rw [sumTranslates_apply, add_comm (J t)]
  refine (EReal.add_lt_add_of_lt_of_le' hpure (hBJ t ht) (EReal.coe_ne_bot _)
    (fun h _ ↦ absurd h (EReal.coe_ne_top _))).trans_le ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Uniform Lipschitz constant for all kernels $K_j$ away from $\{ -1, 0, 1 \}$. -/
theorem exists_kernel_lipschitz_away {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L_K : ℝ≥0, ∀ j : Fin n,
      LipschitzOnWith L_K (fun r ↦ (K j r).toReal) (Icc (-1 + δ) (-δ)) ∧
      LipschitzOnWith L_K (fun r ↦ (K j r).toReal) (Icc δ (1 - δ)) := by
  by_cases hle : 1 - δ < δ
  · exact ⟨0, fun j ↦ ⟨fun x hx ↦ by exfalso; linarith [hx.1, hx.2],
      fun x hx ↦ by exfalso; linarith [hx.1, hx.2]⟩⟩
  · push Not at hle
    have hL_ex : ∀ j : Fin n, ∃ L : ℝ≥0,
        LipschitzOnWith L (fun r ↦ (K j r).toReal) (Icc (-1 + δ) (-δ)) ∧
        LipschitzOnWith L (fun r ↦ (K j r).toReal) (Icc δ (1 - δ)) := fun j ↦ by
      obtain ⟨L1, hL1⟩ := (hK j).lipschitzOnWith_neg_Icc (a := -1 + δ) (b := -δ)
        (by linarith [hle]) fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨L2, hL2⟩ := (hK j).lipschitzOnWith_pos_Icc (a := δ) (b := 1 - δ)
        hle fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact ⟨max L1 L2, hL1.weaken (le_max_left L1 L2), hL2.weaken (le_max_right L1 L2)⟩
    choose L hL using hL_ex
    exact ⟨Finset.univ.sup L, fun j ↦ ⟨(hL j).1.weaken (Finset.le_sup (Finset.mem_univ j)),
      (hL j).2.weaken (Finset.le_sup (Finset.mem_univ j))⟩⟩

/-- Uniform lower bound for all kernels $K_j$ away from $\{ -1, 0, 1 \}$. -/
theorem exists_kernel_lower_bound_away {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A_K ≥ 0, ∀ j : Fin n, ∀ r : ℝ,
      (r ∈ Icc (-1 + δ) (-δ) ∨ r ∈ Icc δ (1 - δ)) → ((-A_K : ℝ) : EReal) ≤ K j r := by
  by_cases hle : 1 - δ < δ
  · exact ⟨0, le_rfl, fun j r hr ↦ by exfalso; rcases hr with hr | hr <;> linarith [hr.1, hr.2]⟩
  · push Not at hle
    have hA_ex : ∀ j : Fin n, ∃ A ≥ 0, ∀ r : ℝ,
        (r ∈ Icc (-1 + δ) (-δ) ∨ r ∈ Icc δ (1 - δ)) → ((-A : ℝ) : EReal) ≤ K j r := fun j ↦ by
      obtain ⟨r1, _, hmin1⟩ := isCompact_Icc.exists_isMinOn ⟨-δ, by linarith [hle], le_rfl⟩
        (((hK j).concave_neg.continuousOn isOpen_Ioo).mono
          (fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩ :
            Icc (-1 + δ) (-δ) ⊆ Ioo (-1 : ℝ) 0))
      obtain ⟨r2, _, hmin2⟩ := isCompact_Icc.exists_isMinOn ⟨δ, le_rfl, hle⟩
        (((hK j).concave_pos.continuousOn isOpen_Ioo).mono
          (fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩ :
            Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1))
      let M := max 0 (max (-(K j r1).toReal) (-(K j r2).toReal))
      refine ⟨M, le_max_left _ _, fun r hr ↦ ?_⟩
      have h1 : -(K j r1).toReal ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : -(K j r2).toReal ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      rcases hr with hr | hr
      · have hm1 : (K j r1).toReal ≤ (K j r).toReal := hmin1 hr
        rw [← EReal.coe_toReal ((hK j).ne_top r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          ((hK j).ne_bot_neg r ⟨by linarith [hr.1], by linarith [hr.2]⟩), EReal.coe_le_coe_iff]
        linarith [hm1, h1]
      · have hm2 : (K j r2).toReal ≤ (K j r).toReal := hmin2 hr
        rw [← EReal.coe_toReal ((hK j).ne_top r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          ((hK j).ne_bot_pos r ⟨by linarith [hr.1], by linarith [hr.2]⟩), EReal.coe_le_coe_iff]
        linarith [hm2, h2]
    choose A _ hA using hA_ex
    let supA : ℝ≥0 := Finset.univ.sup fun j ↦ Real.toNNReal (A j)
    refine ⟨(supA : ℝ), NNReal.coe_nonneg _, fun j r hr ↦ ?_⟩
    have hle_sup : A j ≤ (supA : ℝ) :=
      (Real.le_coe_toNNReal (A j)).trans (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i ↦ Real.toNNReal (A i)) (Finset.mem_univ j)))
    exact (EReal.coe_le_coe_iff.mpr (neg_le_neg hle_sup)).trans (hA j r hr)

/-! ### Local Lipschitz regularity of `intervalDiffMap` -/

/-- On every compact subset `C ⊆ intervalAdmissibleSet K J`, `intervalDiffMap K J` is
Lipschitz continuous. -/
theorem exists_lipschitzOnWith_intervalDiffMap {n : ℕ} {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : IsFieldFunOnIcc n J) {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    (hCY : C ⊆ intervalAdmissibleSet K J) :
    ∃ L : ℝ≥0, LipschitzOnWith L (intervalDiffMap K J) C := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by rw [Subsingleton.elim x y]; simp⟩
  have : NeZero n := ⟨hn0⟩
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, by simp⟩
  obtain ⟨Δ, m_min, m_max, hΔpos, hgap, hm_min, hm_max⟩ :=
    exists_gap_and_bounds_on_compact hK hKs hJ.1 hC hCne hCY
  obtain ⟨BJ, hBJ⟩ := hJ.1
  choose BK hBK using fun j ↦ (hK j).bddAbove_Icc
  obtain ⟨δ₁, hδ₁pos, hcutoff⟩ := exists_singular_cutoff hK hKs hBJ hBK (m_min - 1)
  let δ₂ : ℝ := min δ₁ (Δ / 2)
  have hδ₂pos : 0 < δ₂ := lt_min hδ₁pos (half_pos hΔpos)
  let δs : ℝ := δ₂ / 2
  have hδs_pos : 0 < δs := half_pos hδ₂pos
  obtain ⟨L_K, hL_K⟩ := exists_kernel_lipschitz_away hK hδs_pos
  let L_local : ℝ := (n : ℝ) * L_K
  let L₁ : ℝ := max L_local (2 * m_max / δs)
  refine ⟨Real.toNNReal (2 * L₁), LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_⟩
  have hm_lip : ∀ k : Fin (n + 1),
      |(intervalMax K J x k).toReal - (intervalMax K J y k).toReal| ≤ L₁ * dist x y := by
    intro k
    by_cases hfar : δs < dist x y
    · have h1 := hm_max x hx k; have h2 := hm_max y hy k
      have htr := abs_sub_le (intervalMax K J x k).toReal 0 (intervalMax K J y k).toReal
      rw [sub_zero, zero_sub, abs_neg] at htr
      have hsub : |(intervalMax K J x k).toReal - (intervalMax K J y k).toReal| ≤ 2 * m_max := by
        linarith
      have hmul : 2 * m_max ≤ (2 * m_max / δs) * dist x y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδs_pos]
        have hm0 : 0 ≤ m_max := (abs_nonneg _).trans h1
        nlinarith
      exact hsub.trans (hmul.trans (mul_le_mul_of_nonneg_right
        (le_max_right L_local (2 * m_max / δs)) dist_nonneg))
    · push Not at hfar
      have hstep : ∀ a b : Fin n → ℝ, a ∈ C → b ∈ C → dist a b ≤ δs →
          (intervalMax K J a k).toReal ≤ (intervalMax K J b k).toReal + L_local * dist a b := by
        intro a b ha hb hdist
        have ha_adm := mem_intervalAdmissibleSet_iff.mp (hCY ha)
        have hb_adm := mem_intervalAdmissibleSet_iff.mp (hCY hb)
        have ha_Icc : ∀ j, a j ∈ Icc (0 : ℝ) 1 :=
          fun j ↦ mem_Icc_of_mem_closedIntervalSimplex ha_adm.1 j
        have hb_Icc : ∀ j, b j ∈ Icc (0 : ℝ) 1 :=
          fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hb_adm.1 j
        have hcoe_a := EReal.coe_toReal (intervalMax_ne_top hK hJ.1 ha_adm.1 k) (ha_adm.2 k)
        have hcoe_b := EReal.coe_toReal (intervalMax_ne_top hK hJ.1 hb_adm.1 k) (hb_adm.2 k)
        rw [← EReal.coe_le_coe_iff, EReal.coe_add, hcoe_a, hcoe_b, intervalMax_def]
        refine iSup₂_le fun t ht ↦ ?_
        by_cases hsmall : sumTranslates K J a t < ((m_min - 1 : ℝ) : EReal)
        · exact (hsmall.le.trans ((EReal.coe_le_coe_iff.mpr (by linarith)).trans
            (hm_min b hb k))).trans (by rw [← hcoe_b, ← EReal.coe_add, EReal.coe_le_coe_iff]
                                        have hnon : 0 ≤ L_local * dist a b := by positivity
                                        linarith)
        · push Not at hsmall
          have ht_Icc := intervalPiece_mem_Icc ha_adm.1 ht
          have hsep : ∀ j : Fin n, δ₂ ≤ |t - a j| := fun j ↦ (min_le_left _ _).trans <| by
            by_contra hlt; push Not at hlt
            exact absurd (hcutoff a ha_Icc t ht_Icc ⟨j, hlt⟩) (not_lt_of_ge hsmall)
          have hdist_j : ∀ j : Fin n, |a j - b j| ≤ δs := fun j ↦ by
            simpa [Real.dist_eq] using (dist_le_pi_dist a b j).trans hdist
          have hδs_le_2 : δs ≤ δ₂ := by dsimp [δs]; linarith
          have ht_b := intervalPiece_of_dist_sep ht ht_Icc hsep hdist_j hδs_le_2
          have hds_le : δs ≤ Δ := by dsimp [δs, δ₂]; linarith [min_le_right δ₁ (Δ / 2), hΔpos]
          have hsep_b : ∀ j, δs ≤ |t - b j| := fun j ↦ by
            have htr := abs_sub_abs_le_abs_sub (t - a j) (t - b j)
            rw [sub_sub_sub_cancel_left, abs_sub_comm (b j)] at htr
            have h1 := hsep j; have h2 := hdist_j j; dsimp [δs] at *; linarith
          have hFa_nbot : sumTranslates K J a t ≠ ⊥ := fun hb ↦
            by rw [hb] at hsmall; exact absurd hsmall (not_le_of_gt (EReal.bot_lt_coe _))
          have hFb_nbot : sumTranslates K J b t ≠ ⊥ := sumTranslates_ne_bot_of_sep hK hb_adm.1
            hδs_pos hds_le (hgap b hb) ht_b ht_Icc
            (fun hjb ↦ hFa_nbot (by rw [sumTranslates_apply, hjb, EReal.bot_add])) hsep_b
          have hFa_coe := sumTranslates_eq_coe_of_ne_bot hK hBJ ha_Icc ht_Icc hFa_nbot
          have hFb_coe := sumTranslates_eq_coe_of_ne_bot hK hBJ hb_Icc ht_Icc hFb_nbot
          have hK_diff : ∀ j : Fin n,
              (K j (t - a j)).toReal ≤ (K j (t - b j)).toReal + L_K * dist a b := fun j ↦ by
            have hsa := intervalPiece_sign_bounds ha_adm.1 ht j
            have hsb := intervalPiece_sign_bounds hb_adm.1 ht_b j
            have hloc_a := coord_mem_Icc_of_gap ha_adm.1 (hgap a ha) j
            have hloc_b := coord_mem_Icc_of_gap hb_adm.1 (hgap b hb) j
            have hda := hsep j; have hdb := hsep_b j
            have hd := dist_le_pi_dist a b j; rw [Real.dist_eq, abs_sub_comm] at hd
            rcases lt_or_ge j.val k.val with hjk | hkj
            · rw [abs_of_nonneg (sub_nonneg.mpr (hsa.1 hjk))] at hda
              rw [abs_of_nonneg (sub_nonneg.mpr (hsb.1 hjk))] at hdb
              have hlip := (hL_K j).2.dist_le_mul (t - a j)
                ⟨by linarith, by linarith [ht_Icc.2, hloc_a.1]⟩ (t - b j)
                ⟨hdb, by linarith [ht_Icc.2, hloc_b.1]⟩
              rw [Real.dist_eq, Real.dist_eq, show (t - a j) - (t - b j) = b j - a j by ring,
                abs_sub_comm] at hlip
              linarith [(abs_le.mp hlip).1, mul_le_mul_of_nonneg_left hd (L_K : ℝ≥0).coe_nonneg]
            · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsa.2 hkj))] at hda
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsb.2 hkj))] at hdb
              have hlip := (hL_K j).1.dist_le_mul (t - a j)
                ⟨by linarith [ht_Icc.1, hloc_a.2], by linarith⟩ (t - b j)
                ⟨by linarith [ht_Icc.1, hloc_b.2], by linarith⟩
              rw [Real.dist_eq, Real.dist_eq, show (t - a j) - (t - b j) = b j - a j by ring,
                abs_sub_comm] at hlip
              linarith [(abs_le.mp hlip).1, mul_le_mul_of_nonneg_left hd (L_K : ℝ≥0).coe_nonneg]
          have hsum_real : (J t).toReal + ∑ j : Fin n, (K j (t - a j)).toReal ≤
              (J t).toReal + ∑ j : Fin n, (K j (t - b j)).toReal + L_local * dist a b := by
            have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hK_diff j
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
            dsimp [L_local]; linarith
          rw [hFa_coe]
          refine (EReal.coe_le_coe_iff.mpr hsum_real).trans ?_
          rw [EReal.coe_add, ← hFb_coe, intervalMax_def]
          exact add_le_add (le_iSup₂ (f := fun r _ ↦ sumTranslates K J b r) t ht_b) le_rfl
      have h1 := hstep x y hx hy hfar
      have h2 := hstep y x hy hx (by rwa [dist_comm])
      rw [dist_comm] at h2
      have hloc : L_local * dist x y ≤ L₁ * dist x y :=
        mul_le_mul_of_nonneg_right (le_max_left L_local (2 * m_max / δs)) dist_nonneg
      rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  rw [dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
  intro k
  rw [Real.dist_eq, intervalDiffMap_apply, intervalDiffMap_apply]
  have hdiff : |(intervalMax K J x k.succ).toReal - (intervalMax K J x k.castSucc).toReal -
      ((intervalMax K J y k.succ).toReal - (intervalMax K J y k.castSucc).toReal)| ≤
      |(intervalMax K J x k.succ).toReal - (intervalMax K J y k.succ).toReal| +
      |(intervalMax K J x k.castSucc).toReal - (intervalMax K J y k.castSucc).toReal| := by
    have htr := abs_add_le ((intervalMax K J x k.succ).toReal - (intervalMax K J y k.succ).toReal)
      ((intervalMax K J y k.castSucc).toReal - (intervalMax K J x k.castSucc).toReal)
    rw [abs_sub_comm (intervalMax K J y k.castSucc).toReal] at htr
    simpa [show (intervalMax K J x k.succ).toReal - (intervalMax K J y k.succ).toReal +
      ((intervalMax K J y k.castSucc).toReal - (intervalMax K J x k.castSucc).toReal) =
      (intervalMax K J x k.succ).toReal - (intervalMax K J x k.castSucc).toReal -
      ((intervalMax K J y k.succ).toReal - (intervalMax K J y k.castSucc).toReal) by ring] using htr
  linarith [hm_lip k.succ, hm_lip k.castSucc]

/-! ### Truncated field, finite net, and piecewise-active branch Lipschitzness -/

/-- Truncated external field cutting off $[0, \delta_0)$ and clamping below at $-M$. -/
def truncField (δ₀ M : ℝ) (J : ℝ → EReal) (t : ℝ) : EReal :=
  if t < δ₀ then ⊥ else max (J t) ((-M : ℝ) : EReal)

/-- Unfolding lemma for `truncField`. -/
theorem truncField_def (δ₀ M : ℝ) (J : ℝ → EReal) (t : ℝ) :
    truncField δ₀ M J t = if t < δ₀ then ⊥ else max (J t) ((-M : ℝ) : EReal) := rfl

/-- On $[-\infty, \delta_0)$, `truncField` equals `⊥`. -/
@[simp]
theorem truncField_of_lt {δ₀ M : ℝ} {J : ℝ → EReal} {t : ℝ} (ht : t < δ₀) :
    truncField δ₀ M J t = ⊥ := by
  dsimp only [truncField]; simp only [ht, ↓reduceIte]

/-- On $[\delta_0, \infty)$, `truncField` equals `max (J t) (-M)`. -/
@[simp]
theorem truncField_of_ge {δ₀ M : ℝ} {J : ℝ → EReal} {t : ℝ} (ht : δ₀ ≤ t) :
    truncField δ₀ M J t = max (J t) ((-M : ℝ) : EReal) := by
  dsimp only [truncField]; simp only [not_lt_of_ge ht, ↓reduceIte]

/-- Replacing $J$ by `truncField δ₀ M J` preserves all interval maxima on $C$. -/
theorem intervalMax_truncField_eq {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    {BK : Fin n → ℝ} (hBK : ∀ j t, t ∈ Icc (-1 : ℝ) 1 → K j t ≤ (BK j : EReal))
    {δ₀ M m_min : ℝ} (hJcut : ∀ t ∈ Ico (0 : ℝ) δ₀,
      J t < ((m_min - 1 - ∑ j : Fin n, BK j : ℝ) : EReal))
    (hM : -M < m_min - 1 - ∑ j : Fin n, BK j)
    {z : Fin n → ℝ} (hz : z ∈ closedIntervalSimplex n)
    (hm : ∀ k : Fin (n + 1), (m_min : EReal) ≤ intervalMax K J z k) (k : Fin (n + 1)) :
    intervalMax K (truncField δ₀ M J) z k = intervalMax K J z k := by
  have hz_Icc : ∀ j, z j ∈ Icc (0 : ℝ) 1 := fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hz j
  have hpure_le : ∀ t ∈ Icc (0 : ℝ) 1,
      pureSumTranslates K z t ≤ ((∑ j : Fin n, BK j : ℝ) : EReal) := fun t ht ↦ by
    rw [pureSumTranslates_apply, EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun j _ ↦ hBK j _ ⟨by linarith [ht.1, (hz_Icc j).2],
      by linarith [ht.2, (hz_Icc j).1]⟩
  have hgood : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ((m_min - 1 : ℝ) : EReal) ≤ sumTranslates K J z t → truncField δ₀ M J t = J t := by
    intro t ht hge
    have hnot_lt : δ₀ ≤ t := by
      by_contra hlt; push Not at hlt
      have h1 := EReal.add_lt_add_of_lt_of_le' (hJcut t ⟨ht.1, hlt⟩) (hpure_le t ht)
        (EReal.coe_ne_bot _) (fun h _ ↦ absurd h (EReal.coe_ne_top _))
      rw [← sumTranslates_apply, ← EReal.coe_add] at h1
      exact not_lt_of_ge hge (h1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)))
    have hM_le : ((-M : ℝ) : EReal) ≤ J t := by
      by_contra hlt; push Not at hlt
      have h1 := EReal.add_lt_add_of_lt_of_le' hlt (hpure_le t ht)
        (EReal.coe_ne_bot _) (fun h _ ↦ absurd h (EReal.coe_ne_top _))
      rw [← sumTranslates_apply, ← EReal.coe_add] at h1
      exact not_lt_of_ge hge (h1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)))
    rw [truncField_of_ge hnot_lt, max_eq_left hM_le]
  have hlt_m : ((m_min - 1 : ℝ) : EReal) < intervalMax K J z k :=
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hm k)
  rw [intervalMax_def] at hlt_m; simp only [lt_iSup_iff, exists_prop] at hlt_m
  obtain ⟨t₀, ht₀, hFt₀⟩ := hlt_m
  have ht₀_eq := hgood (intervalPiece_mem_Icc hz ht₀) hFt₀.le
  have hm_trunc : ((m_min - 1 : ℝ) : EReal) < intervalMax K (truncField δ₀ M J) z k := by
    refine hFt₀.trans_le ?_
    rw [intervalMax_def, sumTranslates_apply, ← ht₀_eq, ← sumTranslates_apply]
    exact le_iSup₂ (f := fun r _ ↦ sumTranslates K (truncField δ₀ M J) z r) t₀ ht₀
  refine le_antisymm ?_ ?_
  · rw [intervalMax_def]
    refine iSup₂_le fun t ht ↦ ?_
    have ht_Icc := intervalPiece_mem_Icc hz ht
    rcases lt_or_ge t δ₀ with hlt | hge
    · rw [sumTranslates_apply, truncField_of_lt hlt, EReal.bot_add]; exact bot_le
    · rw [sumTranslates_apply, truncField_of_ge hge]
      rcases le_or_gt (J t) ((-M : ℝ) : EReal) with hJM | hMJ
      · rw [max_eq_right hJM]
        have h1 : ((-M : ℝ) : EReal) + pureSumTranslates K z t ≤
            ((-M + ∑ j : Fin n, BK j : ℝ) : EReal) := by
          rw [EReal.coe_add]; exact add_le_add le_rfl (hpure_le t ht_Icc)
        exact h1.trans ((EReal.coe_le_coe_iff.mpr (by linarith)).trans (hm k))
      · rw [max_eq_left hMJ.le, ← sumTranslates_apply, intervalMax_def]
        exact le_iSup₂ (f := fun r _ ↦ sumTranslates K J z r) t ht
  · rw [intervalMax_def]
    refine iSup₂_le fun t ht ↦ ?_
    by_cases hge : ((m_min - 1 : ℝ) : EReal) ≤ sumTranslates K J z t
    · rw [sumTranslates_apply, ← hgood (intervalPiece_mem_Icc hz ht) hge,
        ← sumTranslates_apply, intervalMax_def]
      exact le_iSup₂ (f := fun r _ ↦ sumTranslates K (truncField δ₀ M J) z r) t ht
    · push Not at hge; exact hge.le.trans hm_trunc.le

/-- Affine linearity of `extendedNode` along segments in $\mathbb{R}^n$. -/
theorem extendedNode_affine {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) (i : Fin (n + 2)) :
    extendedNode ((1 - s) • x + s • y) i =
      (1 - s) * extendedNode x i + s * extendedNode y i := by
  rcases fin_add_two_cases i with rfl | rfl | ⟨j, rfl⟩
  · simp only [extendedNode_zero]; ring
  · simp only [extendedNode_last]; ring
  · simp only [extendedNode_castSucc_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Uniform lower bound on interval maxima of the truncated field along segments with
subinterval gaps $\ge \Delta$. -/
theorem intervalMax_truncField_ge_of_gap {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal} {Δ δ₀ M A_K : ℝ}
    (hΔ : 0 < Δ) (hδ₀ : 0 < δ₀) (hδ₀_le : 2 * δ₀ ≤ Δ)
    (hK_low : ∀ j : Fin n, ∀ r : ℝ,
      (r ∈ Icc (-1 + Δ / 4) (-Δ / 4) ∨ r ∈ Icc (Δ / 4) (1 - Δ / 4)) →
      ((-A_K : ℝ) : EReal) ≤ K j r)
    {z : Fin n → ℝ} (hz : z ∈ closedIntervalSimplex n)
    (hgap : ∀ k : Fin (n + 1), Δ ≤ extendedNode z k.succ - extendedNode z k.castSucc)
    (k : Fin (n + 1)) :
    ((-M - (n : ℝ) * A_K : ℝ) : EReal) ≤ intervalMax K (truncField δ₀ M J) z k := by
  have hz_loc := coord_mem_Icc_of_gap hz hgap
  have hz0 : Δ ≤ z 0 := (hz_loc 0).1
  let t_mid : ℝ := if k.val = 0 then (δ₀ + z (0 : Fin n)) / 2
    else (extendedNode z k.castSucc + extendedNode z k.succ) / 2
  have ht_ge_δ₀ : δ₀ ≤ t_mid := by
    dsimp [t_mid]; split_ifs with hk0
    · linarith
    · have hle := hz (Fin.le_def.mpr (by simp; omega) : (0 : Fin (n + 1)).succ ≤ k.castSucc)
      have h0 := hgap 0
      rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, extendedNode_zero] at h0
      linarith [hgap k]
  have ht_piece : t_mid ∈ intervalPiece z k := by
    rw [intervalPiece_def, mem_Icc]; dsimp [t_mid]; split_ifs with hk0
    · rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), extendedNode_zero,
        show k.succ = (0 : Fin n).castSucc.succ from Fin.ext (by simp [hk0]),
        extendedNode_castSucc_succ]
      exact ⟨by linarith, by linarith⟩
    · have hgk := hgap k; exact ⟨by linarith, by linarith⟩
  have hK_mid : ∀ j : Fin n, ((-A_K : ℝ) : EReal) ≤ K j (t_mid - z j) := fun j ↦ by
    refine hK_low j (t_mid - z j) ?_
    by_cases hk0 : k.val = 0
    · have ht_eq : t_mid = (δ₀ + z 0) / 2 := by
        dsimp [t_mid]; simp only [hk0, ↓reduceIte]
      have h0j := hz (Fin.le_def.mpr (by simp) : (0 : Fin n).castSucc.succ ≤ j.castSucc.succ)
      rw [extendedNode_castSucc_succ, extendedNode_castSucc_succ] at h0j
      left; rw [ht_eq]; change z 0 ≤ z j at h0j
      exact ⟨by linarith [(hz_loc j).2], by linarith⟩
    · have ht_eq : t_mid = (extendedNode z k.castSucc + extendedNode z k.succ) / 2 := by
        dsimp [t_mid]; simp only [hk0, ↓reduceIte]
      have hgk := hgap k
      rcases lt_or_ge j.val k.val with hjk | hkj
      · right
        have hle_j := hz (Fin.le_def.mpr (by dsimp; omega) : j.castSucc.succ ≤ k.castSucc)
        have h1 : extendedNode z k.succ ≤ 1 := by
          have hs := hz (Fin.le_last k.succ); rwa [extendedNode_last] at hs
        rw [extendedNode_castSucc_succ] at hle_j; rw [ht_eq]
        exact ⟨by linarith, by linarith [(hz_loc j).1]⟩
      · left
        have hge_j := hz (Fin.le_def.mpr (by dsimp; omega) : k.succ ≤ j.castSucc.succ)
        have h0 : 0 ≤ extendedNode z k.castSucc := by
          have hs := hz (Fin.zero_le k.castSucc); rwa [extendedNode_zero] at hs
        rw [extendedNode_castSucc_succ] at hge_j; rw [ht_eq]
        exact ⟨by linarith [(hz_loc j).2], by linarith⟩
  have hpure_mid : ((-(n : ℝ) * A_K : ℝ) : EReal) ≤ pureSumTranslates K z t_mid := by
    rw [pureSumTranslates_apply]
    have hsum : ((-n * A_K : ℝ) : EReal) = ∑ _j : Fin n, ((-A_K : ℝ) : EReal) := by
      rw [← EReal.coe_finsetSum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; congr 1; ring
    rw [hsum]
    exact Finset.sum_le_sum fun j _ ↦ hK_mid j
  have hF_mid : ((-M - (n : ℝ) * A_K : ℝ) : EReal) ≤
      sumTranslates K (truncField δ₀ M J) z t_mid := by
    rw [show -M - (n : ℝ) * A_K = -M + -(n : ℝ) * A_K by ring, EReal.coe_add, sumTranslates_apply,
      truncField_of_ge ht_ge_δ₀]
    exact add_le_add (le_max_right _ _) hpure_mid
  exact hF_mid.trans (by
    rw [intervalMax_def]
    exact le_iSup₂ (f := fun r (_ : r ∈ intervalPiece z k) ↦
      sumTranslates K (truncField δ₀ M J) z r) t_mid ht_piece)

/-- Finite $\varepsilon$-net on $[\delta_0, 1]$ maximizing a bounded function $f$ within
$\varepsilon$ on cells of width $< \nu$. -/
theorem exists_finite_net_Icc {δ₀ BJ M ν ε : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1)
    (hν : 0 < ν) (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc δ₀ 1, -M ≤ f t ∧ f t ≤ BJ) :
    ∃ S : Finset ℝ, S.Nonempty ∧ (∀ t ∈ S, t ∈ Icc δ₀ 1) ∧
      ∀ t ∈ Icc δ₀ 1, ∃ t' ∈ S, |t - t'| < ν ∧ f t ≤ f t' + ε := by
  rcases eq_or_lt_of_le hδ₀_le with rfl | hlt1
  · refine ⟨{1}, Finset.singleton_nonempty 1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [Finset.mem_singleton.mp ht]; exact ⟨le_rfl, le_rfl⟩
    · obtain rfl : t = 1 := le_antisymm ht.2 ht.1
      exact ⟨1, Finset.mem_singleton_self 1, by simpa using hν, by linarith⟩
  · have hlen : 0 < 1 - δ₀ := sub_pos.mpr hlt1
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hν hlen)
    let step : ℝ := (1 - δ₀) / (N + 1 : ℝ)
    have hstep_pos : 0 < step := by positivity
    have hstep_lt : step < ν := by
      dsimp [step]
      have hmul := mul_lt_mul_of_pos_left hN hlen
      have hne : 1 - δ₀ ≠ 0 := hlen.ne'
      field_simp at hmul ⊢; linarith
    let B : Fin (N + 1) → Set ℝ := fun i ↦
      Icc (δ₀ + i.val * step) (δ₀ + (i.val + 1 : ℕ) * step)
    have hB_sub : ∀ i : Fin (N + 1), B i ⊆ Icc δ₀ 1 := fun i r hr ↦ by
      dsimp only [B] at hr; rw [mem_Icc] at hr
      have hi1 : ((i.val + 1 : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast i.isLt
      have h1 : δ₀ + (i.val + 1 : ℕ) * step ≤ 1 := by
        dsimp [step]; have hposN : (0 : ℝ) < N + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hi1 (div_nonneg hlen.le hposN.le),
          show (N + 1 : ℝ) * ((1 - δ₀) / (N + 1 : ℝ)) = 1 - δ₀ by field_simp]
      exact ⟨by nlinarith [hr.1, Nat.cast_nonneg (α := ℝ) i.val, hstep_pos], hr.2.trans h1⟩
    have hpt_ex : ∀ i : Fin (N + 1), ∃ tᵢ ∈ B i, ∀ t ∈ B i, f t ≤ f tᵢ + ε := fun i ↦ by
      have hne : (f '' B i).Nonempty := ⟨f (δ₀ + i.val * step), δ₀ + i.val * step,
        ⟨le_rfl, by push_cast; linarith⟩, rfl⟩
      have hbdd : BddAbove (f '' B i) :=
        ⟨BJ, by rintro _ ⟨r, hr, rfl⟩; exact (hf r (hB_sub i hr)).2⟩
      obtain ⟨_, ⟨tᵢ, htᵢ, rfl⟩, _⟩ :=
        exists_lt_of_lt_csSup hne (sub_lt_self (sSup (f '' B i)) hε)
      exact ⟨tᵢ, htᵢ, fun t ht ↦ by linarith [le_csSup hbdd ⟨t, ht, rfl⟩]⟩
    choose tᵢ htᵢ_mem htᵢ_le using hpt_ex
    refine ⟨Finset.univ.image tᵢ, Finset.univ_nonempty.image tᵢ, fun r hr ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact hB_sub i (htᵢ_mem i)
    · let idx : Finset (Fin (N + 1)) := Finset.univ.filter (fun i ↦ δ₀ + i.val * step ≤ t)
      have hidx_ne : idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ht.1]⟩⟩
      let i₀ : Fin (N + 1) := idx.max' hidx_ne
      have hi₀_left : δ₀ + i₀.val * step ≤ t := (Finset.mem_filter.mp (idx.max'_mem hidx_ne)).2
      have hi₀_right : t ≤ δ₀ + (i₀.val + 1 : ℕ) * step := by
        by_cases hi₀_last : i₀.val = N
        · have hfull : δ₀ + (i₀.val + 1 : ℕ) * step = 1 := by
            rw [hi₀_last]; dsimp [step]; push_cast; field_simp; ring
          linarith [ht.2]
        · let j : Fin (N + 1) := ⟨i₀.val + 1, by have := i₀.isLt; omega⟩
          have hj_not : j ∉ idx := fun hj ↦ not_le_of_gt (Fin.lt_def.mpr (by dsimp [j]; omega))
            (idx.le_max' j hj)
          simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_not
          exact hj_not.le
      refine ⟨tᵢ i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_,
        htᵢ_le i₀ t ⟨hi₀_left, hi₀_right⟩⟩
      have h1 := (htᵢ_mem i₀).1; have h2 := (htᵢ_mem i₀).2
      rw [abs_lt]; push_cast at h1 h2 hi₀_right
      exact ⟨by linarith, by linarith⟩

/-- Piecewise-active truncated branch function along the affine segment $(1-s)x + sy$. -/
def truncBranch {n : ℕ} (K : Fin n → ℝ → EReal) (J_M : ℝ → EReal)
    (x y : Fin n → ℝ) (k : Fin (n + 1)) (t L_low s : ℝ) : ℝ :=
  if extendedNode ((1 - s) • x + s • y) k.castSucc ≤ t ∧
      t ≤ extendedNode ((1 - s) • x + s • y) k.succ then
    (max (sumTranslates K J_M ((1 - s) • x + s • y) t) ((L_low - 2 : ℝ) : EReal)).toReal
  else L_low - 2

/-- Unfolding lemma for `truncBranch`. -/
theorem truncBranch_def {n : ℕ} (K : Fin n → ℝ → EReal) (J_M : ℝ → EReal)
    (x y : Fin n → ℝ) (k : Fin (n + 1)) (t L_low s : ℝ) :
    truncBranch K J_M x y k t L_low s =
      if extendedNode ((1 - s) • x + s • y) k.castSucc ≤ t ∧
          t ≤ extendedNode ((1 - s) • x + s • y) k.succ then
        (max (sumTranslates K J_M ((1 - s) • x + s • y) t) ((L_low - 2 : ℝ) : EReal)).toReal
      else L_low - 2 := rfl

/-- Evaluation of `truncBranch` when $t \in I_k((1-s)x + sy)$. -/
theorem truncBranch_of_mem {n : ℕ} {K : Fin n → ℝ → EReal} {J_M : ℝ → EReal}
    {x y : Fin n → ℝ} {k : Fin (n + 1)} {t L_low s : ℝ}
    (ht : t ∈ intervalPiece ((1 - s) • x + s • y) k) :
    truncBranch K J_M x y k t L_low s =
      (max (sumTranslates K J_M ((1 - s) • x + s • y) t) ((L_low - 2 : ℝ) : EReal)).toReal := by
  rw [intervalPiece_def, mem_Icc] at ht
  dsimp only [truncBranch]
  simp only [ht.1, ht.2, and_self, ↓reduceIte]

/-- Evaluation of `truncBranch` when $t \notin I_k((1-s)x + sy)$. -/
theorem truncBranch_of_notMem {n : ℕ} {K : Fin n → ℝ → EReal} {J_M : ℝ → EReal}
    {x y : Fin n → ℝ} {k : Fin (n + 1)} {t L_low s : ℝ}
    (ht : t ∉ intervalPiece ((1 - s) • x + s • y) k) :
    truncBranch K J_M x y k t L_low s = L_low - 2 := by
  rw [intervalPiece_def, mem_Icc] at ht
  dsimp only [truncBranch]
  simp only [ht, ↓reduceIte]

/-- Global Lipschitz estimate on $[0, 1]$ for `truncBranch` along a regular segment. -/
theorem lipschitzOnWith_truncBranch {n : ℕ}
    {K : Fin n → ℝ → EReal} {J_M : ℝ → EReal} (hK : ∀ j, IsKernelFun (K j))
    {BJ_M : ℝ} (hBJ : ∀ r ∈ Icc (0 : ℝ) 1, J_M r ≤ (BJ_M : EReal))
    {x y : Fin n → ℝ} {Δ δ₀ δ₁' δs L_low : ℝ} {L_K : ℝ≥0}
    (hΔ : 0 < Δ) (hδ₀ : 0 < δ₀) (hδs : 0 < δs)
    (hδs₀ : δs ≤ δ₀) (hδs₁ : δs ≤ δ₁' / 2) (hδsΔ : δs ≤ Δ)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x + s • y ∈ closedIntervalSimplex n ∧
      ∀ m : Fin (n + 1), Δ ≤ extendedNode ((1 - s) • x + s • y) m.succ -
        extendedNode ((1 - s) • x + s • y) m.castSucc)
    (hcutoff : ∀ z' : Fin n → ℝ, (∀ j, z' j ∈ Icc (0 : ℝ) 1) → ∀ r ∈ Icc (0 : ℝ) 1,
      (∃ j : Fin n, |r - z' j| < δ₁') → sumTranslates K J_M z' r < ((L_low - 3 : ℝ) : EReal))
    (hL_K : ∀ j : Fin n,
      LipschitzOnWith L_K (fun r ↦ (K j r).toReal) (Icc (-1 + δs) (-δs)) ∧
      LipschitzOnWith L_K (fun r ↦ (K j r).toReal) (Icc δs (1 - δs)))
    (k : Fin (n + 1)) {t : ℝ} (ht_Icc : t ∈ Icc δ₀ 1) (ht_nbot : J_M t ≠ ⊥) :
    LipschitzOnWith (Real.toNNReal ((L_K : ℝ) * ∑ j : Fin n, |y j - x j|))
      (truncBranch K J_M x y k t L_low) (Icc 0 1) := by
  let z : ℝ → Fin n → ℝ := fun s ↦ (1 - s) • x + s • y
  let good : ℝ → Prop := fun s ↦ t ∈ intervalPiece (z s) k ∧ ∀ j : Fin n, δ₁' / 2 ≤ |t - z s j|
  let L_seg : ℝ := (L_K : ℝ) * ∑ j : Fin n, |y j - x j|
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδ₀.le.trans ht_Icc.1, ht_Icc.2⟩
  have hnot_good : ∀ s ∈ Icc (0 : ℝ) 1, ¬ good s →
      truncBranch K J_M x y k t L_low s = L_low - 2 := by
    intro s hs hng
    by_cases hmem : t ∈ intervalPiece (z s) k
    · rw [truncBranch_of_mem hmem]
      have hex : ∃ j : Fin n, |t - z s j| < δ₁' := by
        by_contra hall; push Not at hall
        exact hng ⟨hmem, fun j ↦ (by linarith [hδs, hδs₁] : δ₁' / 2 ≤ δ₁').trans (hall j)⟩
      have hlt := hcutoff (z s)
        (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex (hseg s hs).1 j) t ht01 hex
      rw [max_eq_right (hlt.le.trans (EReal.coe_le_coe_iff.mpr (by linarith))), EReal.toReal_coe]
    · exact truncBranch_of_notMem hmem
  have hgood_pair : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, good s₁ → good s₂ →
      |truncBranch K J_M x y k t L_low s₁ - truncBranch K J_M x y k t L_low s₂| ≤
        L_seg * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂ hg₁ hg₂
    have hz1 := hseg s₁ hs₁; have hz2 := hseg s₂ hs₂
    have hloc1 := coord_mem_Icc_of_gap hz1.1 hz1.2
    have hloc2 := coord_mem_Icc_of_gap hz2.1 hz2.2
    have hnbot_s : ∀ s ∈ Icc (0 : ℝ) 1, good s → sumTranslates K J_M (z s) t ≠ ⊥ := fun s hs hg ↦
      sumTranslates_ne_bot_of_sep hK (hseg s hs).1 hδs hδsΔ (hseg s hs).2 hg.1 ht01 ht_nbot
        (fun j ↦ hδs₁.trans (hg.2 j))
    have hF1 := sumTranslates_eq_coe_of_ne_bot hK hBJ
      (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hz1.1 j) ht01 (hnbot_s s₁ hs₁ hg₁)
    have hF2 := sumTranslates_eq_coe_of_ne_bot hK hBJ
      (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hz2.1 j) ht01 (hnbot_s s₂ hs₂ hg₂)
    have hK_diff : ∀ j : Fin n,
        |(K j (t - z s₁ j)).toReal - (K j (t - z s₂ j)).toReal| ≤
          (L_K : ℝ) * |y j - x j| * |s₁ - s₂| := fun j ↦ by
      have hsgn1 := intervalPiece_sign_bounds hz1.1 hg₁.1 j
      have hsgn2 := intervalPiece_sign_bounds hz2.1 hg₂.1 j
      have hsep1 := hg₁.2 j; have hsep2 := hg₂.2 j
      have hzdiff : |(t - z s₁ j) - (t - z s₂ j)| = |y j - x j| * |s₁ - s₂| := by
        have hid : (t - z s₁ j) - (t - z s₂ j) = (s₁ - s₂) * (x j - y j) := by
          dsimp [z]; ring
        rw [hid, abs_mul, abs_sub_comm (x j), mul_comm]
      rcases lt_or_ge j.val k.val with hjk | hkj
      · rw [abs_of_nonneg (sub_nonneg.mpr (hsgn1.1 hjk))] at hsep1
        rw [abs_of_nonneg (sub_nonneg.mpr (hsgn2.1 hjk))] at hsep2
        have hlip := (hL_K j).2.dist_le_mul (t - z s₁ j)
          ⟨by linarith, by linarith [ht_Icc.2, (hloc1 j).1]⟩ (t - z s₂ j)
          ⟨by linarith, by linarith [ht_Icc.2, (hloc2 j).1]⟩
        rw [Real.dist_eq, Real.dist_eq, hzdiff] at hlip; linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsgn1.2 hkj))] at hsep1
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsgn2.2 hkj))] at hsep2
        have hlip := (hL_K j).1.dist_le_mul (t - z s₁ j)
          ⟨by linarith [ht_Icc.1, (hloc1 j).2], by linarith⟩ (t - z s₂ j)
          ⟨by linarith [ht_Icc.1, (hloc2 j).2], by linarith⟩
        rw [Real.dist_eq, Real.dist_eq, hzdiff] at hlip; linarith
    let f1 := (J_M t).toReal + ∑ j : Fin n, (K j (t - z s₁ j)).toReal
    let f2 := (J_M t).toReal + ∑ j : Fin n, (K j (t - z s₂ j)).toReal
    have hfdiff : |f1 - f2| ≤ L_seg * |s₁ - s₂| := by
      dsimp [f1, f2]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hK_diff j).trans_eq ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have htb1 : truncBranch K J_M x y k t L_low s₁ = max f1 (L_low - 2) := by
      rw [truncBranch_of_mem hg₁.1, hF1]
      rcases le_total f1 (L_low - 2) with h | h
      · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_right h]
      · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_left h]
    have htb2 : truncBranch K J_M x y k t L_low s₂ = max f2 (L_low - 2) := by
      rw [truncBranch_of_mem hg₂.1, hF2]
      rcases le_total f2 (L_low - 2) with h | h
      · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_right h]
      · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_left h]
    rw [htb1, htb2]
    exact (abs_max_sub_max_le_abs f1 f2 (L_low - 2)).trans hfdiff
  have hstep_right : ∀ a b : Fin n → ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • a + s • b ∈ closedIntervalSimplex n ∧
        ∀ m : Fin (n + 1), Δ ≤ extendedNode ((1 - s) • a + s • b) m.succ -
          extendedNode ((1 - s) • a + s • b) m.castSucc) →
      ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ →
      (t ∈ intervalPiece ((1 - s₁) • a + s₁ • b) k ∧
        ∀ j : Fin n, δ₁' / 2 ≤ |t - ((1 - s₁) • a + s₁ • b) j|) →
      ¬ (t ∈ intervalPiece ((1 - s₂) • a + s₂ • b) k ∧
        ∀ j : Fin n, δ₁' / 2 ≤ |t - ((1 - s₂) • a + s₂ • b) j|) →
      ∃ s' ∈ Icc s₁ s₂,
        (t ∈ intervalPiece ((1 - s') • a + s' • b) k ∧
          ∀ j : Fin n, δ₁' / 2 ≤ |t - ((1 - s') • a + s' • b) j|) ∧
        truncBranch K J_M a b k t L_low s' = L_low - 2 := by
    intro a b hseg_ab s₁ hs₁ s₂ hs₂ hlt hg₁ hng₂
    let za : ℝ → Fin n → ℝ := fun s ↦ (1 - s) • a + s • b
    have hcont_za : Continuous za :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let B : Set ℝ := {s ∈ Icc s₁ s₂ |
      t ∈ intervalPiece (za s) k ∧ ∀ j : Fin n, δ₁' / 2 ≤ |t - za s j|}
    have hB_closed : IsClosed B := by
      have h2 : IsClosed {s | t ∈ intervalPiece (za s) k} := by
        simp only [intervalPiece_def, mem_Icc, ofPred_and]
        exact (isClosed_le ((continuous_extendedNode k.castSucc).comp hcont_za)
          continuous_const).inter
          (isClosed_le continuous_const ((continuous_extendedNode k.succ).comp hcont_za))
      have h3 : IsClosed {s | ∀ j : Fin n, δ₁' / 2 ≤ |t - za s j|} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_le continuous_const
          (continuous_abs.comp (continuous_const.sub ((continuous_apply j).comp hcont_za)))
      exact isClosed_Icc.inter (h2.inter h3)
    have hB_bdd : BddAbove B := bddAbove_Icc.mono fun _ h ↦ h.1
    let s' : ℝ := sSup B
    have hs'_mem : s' ∈ B := hB_closed.csSup_mem ⟨s₁, ⟨le_rfl, hlt.le⟩, hg₁⟩ hB_bdd
    have hs'_lt : s' < s₂ := lt_of_le_of_ne hs'_mem.1.2 fun heq ↦ hng₂ (heq ▸ hs'_mem.2)
    have hbad : ∃ j : Fin n, |t - za s' j| < δ₁' := by
      by_contra hall; push Not at hall
      have hev_sep : ∀ᶠ r in 𝓝 s', ∀ j : Fin n, δ₁' / 2 ≤ |t - za r j| := by
        rw [eventually_all]; intro j
        have hcont_j : Continuous (fun r ↦ |t - za r j|) :=
          (continuous_const.sub ((continuous_apply j).comp hcont_za)).abs
        exact (hcont_j.continuousAt.eventually
          (Ioi_mem_nhds (by linarith [hδs, hδs₁, hall j]))).mono fun _ hr ↦ hr.le
      have hev_piece : ∀ᶠ r in 𝓝 s', t ∈ intervalPiece (za r) k := by
        have hl : ∀ᶠ r in 𝓝 s', extendedNode (za r) k.castSucc ≤ t := by
          by_cases hk0 : k.val = 0
          · exact Eventually.of_forall fun r ↦ by
              rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), extendedNode_zero]; exact ht01.1
          · let j : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
            have hle_t : za s' j ≤ t := by
              rw [← extendedNode_castSucc_of_ne_zero (za s') hk0]; exact hs'_mem.2.1.1
            have hlt_j : za s' j < t := by
              have h1 := hall j; rw [abs_of_nonneg (sub_nonneg.mpr hle_t)] at h1; linarith
            filter_upwards [((continuous_apply j).comp hcont_za).continuousAt.eventually
              (Iio_mem_nhds hlt_j)] with r hr
            rw [extendedNode_castSucc_of_ne_zero (za r) hk0]; exact hr.le
        have hr' : ∀ᶠ r in 𝓝 s', t ≤ extendedNode (za r) k.succ := by
          by_cases hkn : k.val = n
          · exact Eventually.of_forall fun r ↦ by
              rw [show k.succ = Fin.last (n + 1) from Fin.ext (by simp [hkn]), extendedNode_last]
              exact ht01.2
          · have hlt_n : k.val < n := by have := k.isLt; omega
            let j : Fin n := ⟨k.val, hlt_n⟩
            have hle_t : t ≤ za s' j := by
              rw [← extendedNode_succ_of_lt (za s') hlt_n]; exact hs'_mem.2.1.2
            have hlt_j : t < za s' j := by
              have h1 := hall j
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_t)] at h1; linarith
            filter_upwards [((continuous_apply j).comp hcont_za).continuousAt.eventually
              (Ioi_mem_nhds hlt_j)] with r hr
            rw [extendedNode_succ_of_lt (za r) hlt_n]; exact hr.le
        filter_upwards [hl, hr'] with r hr1 hr2; exact ⟨hr1, hr2⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_sep.and hev_piece)
      have hs'_add : s' < s' + δ / 2 := by linarith
      let r : ℝ := min s₂ (s' + δ / 2)
      have hr_dist : dist r s' < δ := by
        dsimp [r]; rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min hs'_lt hs'_add))]
        linarith [min_le_right s₂ (s' + δ / 2)]
      have hr_B : r ∈ B := ⟨⟨hs'_mem.1.1.trans (le_min hs'_lt.le hs'_add.le),
        min_le_left _ _⟩, (hδ hr_dist).2, (hδ hr_dist).1⟩
      exact not_le_of_gt (lt_min hs'_lt hs'_add) (le_csSup hB_bdd hr_B)
    have hs'_Icc : s' ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1.trans hs'_mem.1.1, hs'_mem.1.2.trans hs₂.2⟩
    have hlt_cut := hcutoff (za s')
      (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex (hseg_ab s' hs'_Icc).1 j) t ht01 hbad
    refine ⟨s', hs'_mem.1, hs'_mem.2, ?_⟩
    rw [truncBranch_of_mem hs'_mem.2.1,
      max_eq_right (hlt_cut.le.trans (EReal.coe_le_coe_iff.mpr (by linarith))), EReal.toReal_coe]
  refine LipschitzOnWith.of_dist_le' fun s₁ hs₁ s₂ hs₂ ↦ ?_
  wlog hlt_or_eq : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [dist_comm, dist_comm s₁ s₂]; exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hlt_or_eq)
  rcases eq_or_lt_of_le hlt_or_eq with rfl | hlt
  · simp
  · rw [Real.dist_eq, Real.dist_eq]
    have hLseg_nn : 0 ≤ L_seg :=
      mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    by_cases hg₁ : good s₁ <;> by_cases hg₂ : good s₂
    · exact hgood_pair s₁ hs₁ s₂ hs₂ hg₁ hg₂
    · obtain ⟨s', hs'_Icc, hg', htb'⟩ := hstep_right x y hseg s₁ hs₁ s₂ hs₂ hlt hg₁ hg₂
      rw [hnot_good s₂ hs₂ hg₂, ← htb']
      refine (hgood_pair s₁ hs₁ s' ⟨hs₁.1.trans hs'_Icc.1, hs'_Icc.2.trans hs₂.2⟩ hg₁ hg').trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hLseg_nn
      rw [abs_of_nonpos (sub_nonpos.mpr hs'_Icc.1), abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      linarith [hs'_Icc.2]
    · have hswap : ∀ s, (1 - (1 - s)) • y + (1 - s) • x = z s := fun s ↦ by
        ext j; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hseg_yx : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • y + s • x ∈ closedIntervalSimplex n ∧
          ∀ m : Fin (n + 1), Δ ≤ extendedNode ((1 - s) • y + s • x) m.succ -
            extendedNode ((1 - s) • y + s • x) m.castSucc := fun s hs ↦ by
        have h1 := hseg (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
        have heq : (1 - s) • y + s • x = z (1 - s) := by
          ext j; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simpa only [heq] using h1
      obtain ⟨r', hr'_Icc, hgr', htb_r'⟩ := hstep_right y x hseg_yx (1 - s₂)
        ⟨sub_nonneg.mpr hs₂.2, sub_le_self 1 hs₂.1⟩ (1 - s₁)
        ⟨sub_nonneg.mpr hs₁.2, sub_le_self 1 hs₁.1⟩ (by linarith)
        (by simpa only [hswap] using hg₂) (by simpa only [hswap] using hg₁)
      let s' := 1 - r'
      have hs'_Icc : s' ∈ Icc s₁ s₂ := ⟨by dsimp [s']; linarith [hr'_Icc.2],
        by dsimp [s']; linarith [hr'_Icc.1]⟩
      have hg' : good s' := by
        have heq : (1 - r') • y + r' • x = z s' := by
          ext j; simp only [z, s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simpa only [heq] using hgr'
      have htb' : truncBranch K J_M x y k t L_low s' = L_low - 2 := by
        have heq : (1 - r') • y + r' • x = ((1 - s') • x + s' • y) := by
          ext j; simp only [s', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [truncBranch_def, ← heq]; exact htb_r'
      rw [hnot_good s₁ hs₁ hg₁, ← htb']
      refine (hgood_pair s' ⟨hs₁.1.trans hs'_Icc.1, hs'_Icc.2.trans hs₂.2⟩ s₂ hs₂ hg' hg₂).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hLseg_nn
      rw [abs_of_nonpos (sub_nonpos.mpr hs'_Icc.2), abs_of_nonpos (sub_nonpos.mpr hlt.le)]
      linarith [hs'_Icc.1]
    · rw [hnot_good s₁ hs₁ hg₁, hnot_good s₂ hs₂ hg₂, sub_self, abs_zero]
      exact mul_nonneg hLseg_nn (abs_nonneg _)

end SumOfTranslates
