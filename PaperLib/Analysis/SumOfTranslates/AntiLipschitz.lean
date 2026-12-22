/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local Anti-Lipschitz Estimate and Global Injectivity for Sum of Translates

This module proves the uniform $\ell^1$ anti-Lipschitz lower bound
`SumOfTranslates.exists_antiLipschitz_intervalDiffMap` on compact subsets of
`SumOfTranslates.intervalAdmissibleSet` and deduces global injectivity
`SumOfTranslates.injOn_intervalDiffMap`.

The proof proceeds first under the left-endpoint singularity condition $J(0) = -\infty$ and
$\lim_{t \to 0^+} J(t) = -\infty$ via truncation (`truncField`), finite-net approximation,
a.e. differentiability along segments, and the $\ell^1$ M-matrix bound, and then handles the
right-endpoint singularity at $t = 1$ by reflection $t \mapsto 1 - t$.

## Main declarations

* `SumOfTranslates.exists_antiLipschitz_intervalDiffMap`.
* `SumOfTranslates.injOn_intervalDiffMap`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace SumOfTranslates

/-! ### Segment differentiability and active-branch derivative -/

private theorem fin_add_two_cases {n : ℕ} (i : Fin (n + 2)) :
    i = 0 ∨ i = Fin.last (n + 1) ∨ ∃ j : Fin n, i = j.castSucc.succ := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hn : i.val = n + 1
    · exact Or.inr (Or.inl (Fin.ext hn))
    · exact Or.inr (Or.inr ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Fin.ext (by simp; omega)⟩)

private theorem ae_differentiableAt_kernel_affine {f : ℝ → ℝ} {L : ℝ≥0} {a b x₀ y₀ t : ℝ}
    (hab : a ≤ b) (hf : LipschitzOnWith L f (Icc a b)) (hyx : y₀ ≠ x₀) :
    ∀ᵐ r ∂volume, r ∈ Icc (0 : ℝ) 1 →
      t - ((1 - r) * x₀ + r * y₀) ∈ Ioo a b →
      DifferentiableAt ℝ f (t - ((1 - r) * x₀ + r * y₀)) := by
  let φ : ℝ → ℝ := fun r ↦ t - ((1 - r) * x₀ + r * y₀)
  let g : ℝ → ℝ := fun r ↦ f (Set.projIcc a b hab (φ r))
  have hg_lip : LipschitzWith (L * ‖y₀ - x₀‖₊) g := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    have h1 := hf.dist_le_mul _ (Set.projIcc a b hab (φ r₁)).property _ (Set.projIcc a b hab
        (φ r₂)).property
    have h2 : dist (Set.projIcc a b hab (φ r₁)) (Set.projIcc a b hab (φ r₂)) ≤
        dist (φ r₁) (φ r₂) := by
      simpa using (LipschitzWith.projIcc hab).dist_le_mul (φ r₁) (φ r₂)
    have h3 : dist (φ r₁) (φ r₂) = ‖y₀ - x₀‖₊ * dist r₁ r₂ := by
      rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
      have hid : φ r₁ - φ r₂ = -(y₀ - x₀) * (r₁ - r₂) := by dsimp [φ]; ring
      rw [hid, abs_mul, abs_neg]
    calc dist (g r₁) (g r₂) ≤ L * dist (φ r₁) (φ r₂) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))
      _ = ↑(L * ‖y₀ - x₀‖₊) * dist r₁ r₂ := by rw [h3]; push_cast; ring
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    (hg_lip.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval
  filter_upwards [hg_ac.ae_differentiableAt] with r hr hr01 hmem
  have hφ_cont : ContinuousAt φ r := by dsimp [φ]; fun_prop
  have hev : g =ᶠ[𝓝 r] fun u ↦ f (φ u) := by
    filter_upwards [hφ_cont.eventually (isOpen_Ioo.mem_nhds hmem)] with u hu
    dsimp [g]
    rw [congrArg Subtype.val (Set.projIcc_of_mem hab (Ioo_subset_Icc_self hu))]
  have hfφ_diff : DifferentiableAt ℝ (fun u ↦ f (φ u)) r :=
    (hr (by rwa [uIcc_of_le zero_le_one])).congr_of_eventuallyEq (EventuallyEq.symm hev)
  let ψ : ℝ → ℝ := fun w ↦ (t - x₀ - w) / (y₀ - x₀)
  have hψ_diff : DifferentiableAt ℝ ψ (φ r) := by dsimp [ψ]; fun_prop
  have hne : y₀ - x₀ ≠ 0 := sub_ne_zero.mpr hyx
  have hid : f = (fun u ↦ f (φ u)) ∘ ψ := by
    ext w; dsimp [φ, ψ]; congr 1; field_simp; ring
  have hinv : ψ (φ r) = r := by dsimp [φ, ψ]; field_simp; ring
  rw [hid]
  exact DifferentiableAt.comp (φ r) (by simpa [hinv] using hfφ_diff) hψ_diff

private theorem hasDerivAt_truncBranch_active {n : ℕ}
    {K : Fin n → ℝ → EReal} {J_M : ℝ → EReal} (hK : ∀ j, IsKernelFun (K j))
    {BJ_M : ℝ} (hBJ : ∀ r ∈ Icc (0 : ℝ) 1, J_M r ≤ (BJ_M : EReal))
    {x y : Fin n → ℝ} {Δ δ₀ δ₁' δs L_low s t_k : ℝ}
    (hΔ : 0 < Δ) (hδ₀ : 0 < δ₀) (hδs : 0 < δs)
    (hδs₁ : δs ≤ δ₁' / 2) (hδsΔ : δs ≤ Δ)
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • x + r • y ∈ closedIntervalSimplex n ∧
      ∀ m : Fin (n + 1), Δ ≤ extendedNode ((1 - r) • x + r • y) m.succ -
        extendedNode ((1 - r) • x + r • y) m.castSucc)
    (hsIoo : s ∈ Ioo (0 : ℝ) 1) (ht_Icc : t_k ∈ Icc δ₀ 1) (ht_nbot : J_M t_k ≠ ⊥)
    {k : Fin (n + 1)} (htk_piece : t_k ∈ intervalPiece ((1 - s) • x + s • y) k)
    (htk_sep : ∀ j : Fin n, δ₁' ≤ |t_k - ((1 - s) • x + s • y) j|)
    (hgt : L_low - 2 < truncBranch K J_M x y k t_k L_low s)
    (hK_diff : ∀ j : Fin n, y j ≠ x j →
      (t_k - ((1 - s) • x + s • y) j ∈ Ioo (-1 + δs / 2) (-δs / 2) ∨
        t_k - ((1 - s) • x + s • y) j ∈ Ioo (δs / 2) (1 - δs / 2)) →
      DifferentiableAt ℝ (fun u ↦ (K j u).toReal) (t_k - ((1 - s) • x + s • y) j)) :
    HasDerivAt (truncBranch K J_M x y k t_k L_low)
      (-∑ j : Fin n, derivWithin (fun u ↦ (K j u).toReal)
        (Ioi (t_k - ((1 - s) • x + s • y) j)) (t_k - ((1 - s) • x + s • y) j) * (y j - x j)) s := by
  let z : ℝ → Fin n → ℝ := fun r ↦ (1 - r) • x + r • y
  have hcont_z : Continuous z :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hs01 : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hsIoo
  have ht01 : t_k ∈ Icc (0 : ℝ) 1 := ⟨hδ₀.le.trans ht_Icc.1, ht_Icc.2⟩
  have hz_s := hseg s hs01
  have hloc_s := coord_mem_Icc_of_gap hz_s.1 hz_s.2
  have hev_sep : ∀ᶠ r in 𝓝 s, ∀ j : Fin n, δ₁' / 2 < |t_k - z r j| := by
    rw [eventually_all]; intro j
    have hcont_j : Continuous (fun r ↦ |t_k - z r j|) :=
      (continuous_const.sub ((continuous_apply j).comp hcont_z)).abs
    exact hcont_j.continuousAt.eventually
      (Ioi_mem_nhds (by linarith [hδs, hδs₁, htk_sep j]))
  have hev_piece : ∀ᶠ r in 𝓝 s, t_k ∈ intervalPiece (z r) k := by
    have hl : ∀ᶠ r in 𝓝 s, extendedNode (z r) k.castSucc ≤ t_k := by
      by_cases hk0 : k.val = 0
      · exact Eventually.of_forall fun r ↦ by
          rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), extendedNode_zero]; exact ht01.1
      · let j : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
        have hle : z s j ≤ t_k := by
          rw [← extendedNode_castSucc_of_ne_zero (z s) hk0]; exact htk_piece.1
        have hlt : z s j < t_k := by
          have h1 := htk_sep j; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h1
          linarith [hδs, hδs₁]
        filter_upwards [((continuous_apply j).comp hcont_z).continuousAt.eventually
          (Iio_mem_nhds hlt)] with r hr
        rw [extendedNode_castSucc_of_ne_zero (z r) hk0]; exact hr.le
    have hr' : ∀ᶠ r in 𝓝 s, t_k ≤ extendedNode (z r) k.succ := by
      by_cases hkn : k.val = n
      · exact Eventually.of_forall fun r ↦ by
          rw [show k.succ = Fin.last (n + 1) from Fin.ext (by simp [hkn]), extendedNode_last]
          exact ht01.2
      · have hlt_n : k.val < n := by have := k.isLt; omega
        let j : Fin n := ⟨k.val, hlt_n⟩
        have hle : t_k ≤ z s j := by rw [← extendedNode_succ_of_lt (z s) hlt_n]; exact htk_piece.2
        have hlt : t_k < z s j := by
          have h1 := htk_sep j; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h1
          linarith [hδs, hδs₁]
        filter_upwards [((continuous_apply j).comp hcont_z).continuousAt.eventually
          (Ioi_mem_nhds hlt)] with r hr
        rw [extendedNode_succ_of_lt (z r) hlt_n]; exact hr.le
    filter_upwards [hl, hr'] with r hr1 hr2; exact ⟨hr1, hr2⟩
  have hnbot_s := sumTranslates_ne_bot_of_sep hK hz_s.1 hδs hδsΔ hz_s.2 htk_piece
    ht01 ht_nbot (fun j ↦ (by linarith [hδs, hδs₁] : δs ≤ δ₁').trans (htk_sep j))
  have hF_s := sumTranslates_eq_coe_of_ne_bot hK hBJ
    (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hz_s.1 j) ht01 hnbot_s
  have hclamp : ∀ a : ℝ, (max (a : EReal) ((L_low - 2 : ℝ) : EReal)).toReal = max a (L_low - 2) :=
    fun a ↦ by
      rcases le_total a (L_low - 2) with h | h
      · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_right h]
      · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_left h]
  have hgt_s : L_low - 2 < (J_M t_k).toReal + ∑ j : Fin n, (K j (t_k - z s j)).toReal := by
    rw [truncBranch_of_mem htk_piece, hF_s, hclamp] at hgt
    exact (lt_max_iff.mp hgt).resolve_right (lt_irrefl _)
  have hcont_sum : ContinuousAt
      (fun r ↦ (J_M t_k).toReal + ∑ j : Fin n, (K j (t_k - z r j)).toReal) s := by
    have hK_cont : ∀ j : Fin n, ContinuousAt (fun r ↦ (K j (t_k - z r j)).toReal) s := fun j ↦ by
      have hsgn := intervalPiece_sign_bounds hz_s.1 htk_piece j
      have hsep := htk_sep j
      have hcont_in : ContinuousAt (fun r ↦ t_k - z r j) s :=
        continuousAt_const.sub ((continuous_apply j).comp hcont_z).continuousAt
      rcases lt_or_ge j.val k.val with hjk | hkj
      · rw [abs_of_nonneg (sub_nonneg.mpr (hsgn.1 hjk))] at hsep
        exact (((hK j).concave_pos.continuousOn isOpen_Ioo).continuousAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [hδs, hδs₁],
            by linarith [ht01.2, (hloc_s j).1, hΔ]⟩)).comp hcont_in
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsgn.2 hkj))] at hsep
        exact (((hK j).concave_neg.continuousOn isOpen_Ioo).continuousAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [ht01.1, (hloc_s j).2, hΔ],
            by linarith [hδs, hδs₁]⟩)).comp hcont_in
    have hsum_cont : ∀ u : Finset (Fin n),
        ContinuousAt (fun r ↦ ∑ j ∈ u, (K j (t_k - z r j)).toReal) s := fun u ↦ by
      induction u using Finset.induction with
      | empty => simp [continuousAt_const]
      | @insert a u ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hK_cont a).add ih
    exact continuousAt_const.add (hsum_cont Finset.univ)
  have hev_br : truncBranch K J_M x y k t_k L_low =ᶠ[𝓝 s]
      fun r ↦ (J_M t_k).toReal + ∑ j : Fin n, (K j (t_k - z r j)).toReal := by
    filter_upwards [hev_sep, hev_piece, isOpen_Ioo.mem_nhds hsIoo,
      hcont_sum.eventually (Ioi_mem_nhds hgt_s)] with r hr_sep hr_piece hr01 hr_gt
    have hz_r := hseg r (Ioo_subset_Icc_self hr01)
    have hnbot_r := sumTranslates_ne_bot_of_sep hK hz_r.1 hδs hδsΔ hz_r.2 hr_piece ht01 ht_nbot
      (fun j ↦ hδs₁.trans (hr_sep j).le)
    have hF_r := sumTranslates_eq_coe_of_ne_bot hK hBJ
      (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hz_r.1 j) ht01 hnbot_r
    rw [truncBranch_of_mem hr_piece, hF_r, hclamp, max_eq_left hr_gt.le]
  have hsum_hd : HasDerivAt
      (fun r ↦ (J_M t_k).toReal + ∑ j : Fin n, (K j (t_k - z r j)).toReal)
      (-∑ j : Fin n, derivWithin (fun u ↦ (K j u).toReal)
        (Ioi (t_k - z s j)) (t_k - z s j) * (y j - x j)) s := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun j _ ↦ ?_)
    by_cases hyx : y j = x j
    · have hconst : (fun r ↦ (K j (t_k - z r j)).toReal) = fun _ ↦ (K j (t_k - x j)).toReal :=
        funext fun r ↦ congrArg (fun u ↦ (K j u).toReal) (by dsimp [z]; rw [hyx]; ring)
      rw [hconst, hyx, sub_self, mul_zero, neg_zero]; exact hasDerivAt_const s _
    · have hsgn := intervalPiece_sign_bounds hz_s.1 htk_piece j
      have hsep := htk_sep j
      have hmem2 : t_k - z s j ∈ Ioo (-1 + δs / 2) (-δs / 2) ∨
          t_k - z s j ∈ Ioo (δs / 2) (1 - δs / 2) := by
        rcases lt_or_ge j.val k.val with hjk | hkj
        · rw [abs_of_nonneg (sub_nonneg.mpr (hsgn.1 hjk))] at hsep
          right; exact ⟨by linarith [hδs, hδs₁], by linarith [ht01.2, (hloc_s j).1, hδsΔ]⟩
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsgn.2 hkj))] at hsep
          left; exact ⟨by linarith [ht01.1, (hloc_s j).2, hδsΔ], by linarith [hδs, hδs₁]⟩
      have hKd := hK_diff j hyx hmem2
      have hdw := (hKd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).symm
      have hlin : HasDerivAt (fun r ↦ t_k - z r j) (-(y j - x j)) s := by
        have heq : (fun r ↦ t_k - z r j) = fun r ↦ (t_k - x j) + (-(y j - x j)) * r := by
          ext r; dsimp [z]; ring
        rw [heq]
        simpa using ((hasDerivAt_id s).const_mul (-(y j - x j))).const_add (t_k - x j)
      have hcomp := HasDerivAt.comp_of_eq s hKd.hasDerivAt hlin rfl
      rw [hdw] at hcomp
      rw [← mul_neg]; exact hcomp
  exact hsum_hd.congr_of_eventuallyEq hev_br

/-! ### Left-endpoint anti-Lipschitz proof -/

private theorem exists_antiLipschitz_intervalDiffMap_left {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJ0 : J 0 = ⊥) (hJlim : Tendsto J (𝓝[>] 0) (𝓝 ⊥))
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) (hCY : C ⊆ intervalAdmissibleSet K J) :
    ∃ γ > 0, ∀ x ∈ C, ∀ y ∈ C,
      γ * ∑ j : Fin n, |y j - x j| ≤
        ∑ k : Fin n, |intervalDiffMap K J y k - intervalDiffMap K J x k| := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨1, one_pos, fun _ hx ↦ hx.elim⟩
  obtain ⟨Δ, m_min, _, hΔpos, hgap, hm_min, _⟩ :=
    exists_gap_and_bounds_on_compact hK hKs hJ.1 hC hCne hCY
  obtain ⟨BJ, hBJ⟩ := hJ.1
  choose BK hBK using fun j ↦ (hK j).bddAbove_Icc
  let sumBK : ℝ := ∑ j : Fin n, BK j
  have hr₀_ex : ∃ r₀ > 0, ∀ t ∈ Ico (0 : ℝ) r₀, J t < ((m_min - 1 - sumBK : ℝ) : EReal) := by
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhdsWithin_iff.mp
      ((EReal.tendsto_nhds_bot_iff_real.mp hJlim) (m_min - 1 - sumBK))
    refine ⟨r₀, hr₀_pos, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [hJ0]; exact EReal.bot_lt_coe _
    · exact hr₀ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]; exact ht.2, hpos⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hr₀_ex
  let δ₀ : ℝ := min (Δ / 4) (min (r₀ / 2) (1 / 4))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (half_pos hr₀_pos) (by norm_num))
  have hδ₀_le_Δ : δ₀ ≤ Δ / 4 := min_le_left _ _
  have hδ₀_le_one : δ₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  let M : ℝ := -(m_min - 2 - sumBK)
  let J_M : ℝ → EReal := truncField δ₀ M J
  let BJ_M : ℝ := max BJ (-M)
  have hBJ_M : ∀ t ∈ Icc (0 : ℝ) 1, J_M t ≤ (BJ_M : EReal) := fun t ht ↦ by
    dsimp only [J_M]
    rcases lt_or_ge t δ₀ with hlt | hge
    · rw [truncField_of_lt hlt]; exact bot_le
    · rw [truncField_of_ge hge]
      exact max_le ((hBJ t ht).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
        (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
  have hm_eq : ∀ z ∈ C, ∀ k : Fin (n + 1), intervalMax K J_M z k = intervalMax K J z k := by
    have hδ₀_lt_r₀ : δ₀ < r₀ := (min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))
    intro z hz k
    exact intervalMax_truncField_eq hBK
      (fun (t : ℝ) (ht : t ∈ Ico (0 : ℝ) δ₀) ↦ hr₀ t ⟨ht.1, lt_trans ht.2 hδ₀_lt_r₀⟩)
      (by dsimp [M]; linarith) (mem_intervalAdmissibleSet_iff.mp (hCY hz)).1 (hm_min z hz) k
  obtain ⟨A_K, _, hAK_raw⟩ := exists_kernel_lower_bound_away hK (by positivity : 0 < Δ / 4)
  have hAK : ∀ j : Fin n, ∀ r : ℝ,
      (r ∈ Icc (-1 + Δ / 4) (-Δ / 4) ∨ r ∈ Icc (Δ / 4) (1 - Δ / 4)) →
      ((-A_K : ℝ) : EReal) ≤ K j r := fun j r hr ↦
    hAK_raw j r (by
      rcases hr with hr | hr <;> [left; right] <;> exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  let L_low : ℝ := -M - (n : ℝ) * A_K
  obtain ⟨δ₁, hδ₁_pos, hcutoff_raw⟩ := exists_singular_cutoff hK hKs hBJ_M hBK (L_low - 3)
  let δ₁' : ℝ := min δ₁ (Δ / 4)
  have hδ₁'_pos : 0 < δ₁' := lt_min hδ₁_pos (by positivity)
  have hcutoff : ∀ z' : Fin n → ℝ, (∀ j, z' j ∈ Icc (0 : ℝ) 1) → ∀ r ∈ Icc (0 : ℝ) 1,
      (∃ j : Fin n, |r - z' j| < δ₁') → sumTranslates K J_M z' r < ((L_low - 3 : ℝ) : EReal) :=
    fun z' hz' r hr ⟨j, hj⟩ ↦ hcutoff_raw z' hz' r hr ⟨j, hj.trans_le (min_le_left _ _)⟩
  let δs : ℝ := min δ₀ (δ₁' / 2)
  have hδs_pos : 0 < δs := lt_min hδ₀_pos (half_pos hδ₁'_pos)
  have hδs_le_Δ : δs ≤ Δ := (min_le_left _ _).trans (by linarith [hδ₀_le_Δ, hΔpos])
  obtain ⟨L_K, hL_K⟩ := exists_kernel_lipschitz_away hK hδs_pos
  obtain ⟨L_K2, hL_K2⟩ := exists_kernel_lipschitz_away hK (half_pos hδs_pos)
  choose γj hγj_pos hγj using fun j ↦
    (hPM j).exists_pos_le_rightDeriv_sub_leftDeriv (hK j) (hKsc j) hδs_pos hδs_pos
  let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γj
  refine ⟨γ, (Finset.lt_inf'_iff _).mpr fun j _ ↦ hγj_pos j, fun x hx y hy ↦ ?_⟩
  have hx_adm := mem_intervalAdmissibleSet_iff.mp (hCY hx)
  have hy_adm := mem_intervalAdmissibleSet_iff.mp (hCY hy)
  let z : ℝ → Fin n → ℝ := fun s ↦ (1 - s) • x + s • y
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ closedIntervalSimplex n ∧
      ∀ m : Fin (n + 1), Δ ≤ extendedNode (z s) m.succ - extendedNode (z s) m.castSucc :=
    fun s hs ↦ by
      have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      refine ⟨fun i j hij ↦ ?_, fun m ↦ ?_⟩
      · rw [extendedNode_affine, extendedNode_affine]
        exact add_le_add (mul_le_mul_of_nonneg_left (hx_adm.1 hij) hs0)
          (mul_le_mul_of_nonneg_left (hy_adm.1 hij) hs.1)
      · rw [extendedNode_affine, extendedNode_affine]
        have h1 := hgap x hx m; have h2 := hgap y hy m
        calc Δ = (1 - s) * Δ + s * Δ := by ring
          _ ≤ (1 - s) * (extendedNode x m.succ - extendedNode x m.castSucc) +
              s * (extendedNode y m.succ - extendedNode y m.castSucc) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hs0) (mul_le_mul_of_nonneg_left h2 hs.1)
          _ = (1 - s) * extendedNode x m.succ + s * extendedNode y m.succ -
              ((1 - s) * extendedNode x m.castSucc + s * extendedNode y m.castSucc) := by ring
  have hlow_seg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin (n + 1),
      (L_low : EReal) ≤ intervalMax K J_M (z s) k := fun s hs k ↦
    intervalMax_truncField_ge_of_gap hΔpos hδ₀_pos (by linarith [hδ₀_le_Δ, hΔpos]) hAK
      (hseg s hs).1 (hseg s hs).2 k
  have h_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      γ * ∑ j : Fin n, |y j - x j| ≤
        ∑ k : Fin n, |intervalDiffMap K J y k - intervalDiffMap K J x k| + 12 * n * ε := by
    intro ε hε
    let ν : ℝ := min (δs / 2) (ε / (2 * ((n : ℝ) * L_K + 1)))
    have hν_pos : 0 < ν := lt_min (half_pos hδs_pos) (div_pos hε.1 (by positivity))
    have hJM_bounds : ∀ t ∈ Icc δ₀ 1, -M ≤ (J_M t).toReal ∧ (J_M t).toReal ≤ BJ_M := fun t ht ↦ by
      dsimp only [J_M]; rw [truncField_of_ge ht.1]
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδ₀_pos.le.trans ht.1, ht.2⟩
      have hcoe := EReal.coe_toReal
        (max_ne_top (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hBJ t ht01)) (EReal.coe_ne_top _))
        (ne_of_gt ((EReal.bot_lt_coe (-M)).trans_le (le_max_right _ _)))
      exact ⟨by rw [← EReal.coe_le_coe_iff, hcoe]; exact le_max_right _ _,
        by rw [← EReal.coe_le_coe_iff, hcoe]
           exact max_le ((hBJ t ht01).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
             (EReal.coe_le_coe_iff.mpr (le_max_right _ _))⟩
    obtain ⟨S, hS_ne, hS_sub, hS_net⟩ :=
      exists_finite_net_Icc hδ₀_pos hδ₀_le_one hν_pos hε.1 hJM_bounds
    have hJM_nbot : ∀ t ∈ S, J_M t ≠ ⊥ := fun t htS ↦ by
      dsimp only [J_M]; rw [truncField_of_ge (hS_sub t htS).1]
      exact ne_of_gt ((EReal.bot_lt_coe (-M)).trans_le (le_max_right _ _))
    let m_S : Fin (n + 1) → ℝ → ℝ := fun k s ↦
      S.attach.sup' (Finset.attach_nonempty_iff.mpr hS_ne)
        (fun t ↦ truncBranch K J_M x y k t.val L_low s)
    have hm_S_lip : ∀ k : Fin (n + 1),
        LipschitzOnWith (Real.toNNReal ((L_K : ℝ) * ∑ j : Fin n, |y j - x j|))
          (m_S k) (Icc 0 1) := fun k ↦ by
      refine LipschitzOnWith.of_dist_le' fun s₁ hs₁ s₂ hs₂ ↦ ?_
      have hbr : ∀ t ∈ S,
          |truncBranch K J_M x y k t L_low s₁ - truncBranch K J_M x y k t L_low s₂| ≤
            ((L_K : ℝ) * ∑ j : Fin n, |y j - x j|) * |s₁ - s₂| := fun t htS ↦ by
        have hdm := (lipschitzOnWith_truncBranch hK hBJ_M hΔpos hδ₀_pos hδs_pos
          (min_le_left _ _) (min_le_right _ _) hδs_le_Δ hseg hcutoff hL_K k (hS_sub t htS)
          (hJM_nbot t htS)).dist_le_mul s₁ hs₁ s₂ hs₂
        rw [Real.dist_eq, Real.dist_eq] at hdm
        exact hdm.trans (mul_le_mul_of_nonneg_right
          (Real.coe_toNNReal _ (by positivity)).le (abs_nonneg _))
      have h1 : m_S k s₁ ≤ m_S k s₂ + ((L_K : ℝ) * ∑ j : Fin n, |y j - x j|) * |s₁ - s₂| := by
        dsimp [m_S]; rw [Finset.sup'_le_iff]
        rintro ⟨t, htS⟩ _
        linarith [(abs_le.mp (hbr t htS)).2,
          Finset.le_sup' (fun t : S ↦ truncBranch K J_M x y k t.val L_low s₂)
            (Finset.mem_attach S ⟨t, htS⟩)]
      have h2 : m_S k s₂ ≤ m_S k s₁ + ((L_K : ℝ) * ∑ j : Fin n, |y j - x j|) * |s₁ - s₂| := by
        dsimp [m_S]; rw [Finset.sup'_le_iff]
        rintro ⟨t, htS⟩ _
        linarith [(abs_le.mp (hbr t htS)).1,
          Finset.le_sup' (fun t : S ↦ truncBranch K J_M x y k t.val L_low s₁)
            (Finset.mem_attach S ⟨t, htS⟩)]
      rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
    have hm_S_approx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin (n + 1),
        m_S k s ≤ (intervalMax K J_M (z s) k).toReal ∧
          (intervalMax K J_M (z s) k).toReal ≤ m_S k s + 3 * ε := fun s hs k ↦ by
      have hz_s := hseg s hs
      have hloc_s := coord_mem_Icc_of_gap hz_s.1 hz_s.2
      have hIcc_s : ∀ j, z s j ∈ Icc (0 : ℝ) 1 :=
        fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hz_s.1 j
      have hntop : intervalMax K J_M (z s) k ≠ ⊤ := by
        rw [intervalMax_def]
        refine ne_top_of_le_ne_top (EReal.coe_ne_top (BJ_M + sumBK)) (iSup₂_le fun r hr ↦ ?_)
        have hr01 := intervalPiece_mem_Icc hz_s.1 hr
        rw [sumTranslates_apply, pureSumTranslates_apply, EReal.coe_add, EReal.coe_finsetSum]
        exact add_le_add (hBJ_M r hr01) (Finset.sum_le_sum fun j _ ↦
          hBK j _ ⟨by linarith [hr01.1, (hIcc_s j).2], by linarith [hr01.2, (hIcc_s j).1]⟩)
      have hcoe_m := EReal.coe_toReal hntop
        (ne_of_gt ((EReal.bot_lt_coe L_low).trans_le (hlow_seg s hs k)))
      constructor
      · dsimp [m_S]; rw [Finset.sup'_le_iff]
        rintro ⟨t, htS⟩ _
        by_cases hmem : t ∈ intervalPiece (z s) k
        · rw [truncBranch_of_mem hmem]
          have hle1 : sumTranslates K J_M (z s) t ≤ intervalMax K J_M (z s) k := by
            rw [intervalMax_def]; exact le_iSup₂ (f := fun r _ ↦ sumTranslates K J_M (z s) r) t hmem
          have hle2 : ((L_low - 2 : ℝ) : EReal) ≤ intervalMax K J_M (z s) k :=
            (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hlow_seg s hs k)
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδ₀_pos.le.trans (hS_sub t htS).1, (hS_sub t htS).2⟩
          rw [← EReal.coe_le_coe_iff, hcoe_m, EReal.coe_toReal (max_ne_top (by
            rw [sumTranslates_apply]
            exact EReal.add_ne_top (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hBJ_M t ht01))
              (pureSumTranslates_ne_top hK hIcc_s ht01)) (EReal.coe_ne_top _))
            (ne_of_gt ((EReal.bot_lt_coe (L_low - 2)).trans_le (le_max_right _ _)))]
          exact max_le hle1 hle2
        · rw [truncBranch_of_notMem hmem, ← EReal.coe_le_coe_iff, hcoe_m]
          exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hlow_seg s hs k)
      · have hlt_m : (((intervalMax K J_M (z s) k).toReal - ε : ℝ) : EReal) <
            intervalMax K J_M (z s) k := by
          nth_rw 2 [← hcoe_m]; rw [EReal.coe_lt_coe_iff]; linarith [hε.1]
        rw [intervalMax_def] at hlt_m; simp only [lt_iSup_iff, exists_prop] at hlt_m
        obtain ⟨t₀, ht₀, hFt₀⟩ := hlt_m
        rw [← intervalMax_def] at hFt₀
        have ht₀_01 := intervalPiece_mem_Icc hz_s.1 ht₀
        have hlow_real : L_low ≤ (intervalMax K J_M (z s) k).toReal := by
          rw [← EReal.coe_le_coe_iff, hcoe_m]; exact hlow_seg s hs k
        have hF_ge : ((L_low - 1 : ℝ) : EReal) < sumTranslates K J_M (z s) t₀ :=
          (EReal.coe_lt_coe_iff.mpr (by linarith [hε.2])).trans hFt₀
        have ht₀_ge_δ₀ : δ₀ ≤ t₀ := by
          by_contra hlt; push Not at hlt
          have hbot : sumTranslates K J_M (z s) t₀ = ⊥ := by
            dsimp only [J_M]
            rw [sumTranslates_apply, truncField_of_lt hlt, EReal.bot_add]
          rw [hbot] at hF_ge; exact absurd hF_ge (not_lt_of_gt (EReal.bot_lt_coe _))
        have ht₀_sep : ∀ j : Fin n, δ₁' ≤ |t₀ - z s j| := fun j ↦ by
          by_contra hlt; push Not at hlt
          exact absurd (hcutoff (z s) hIcc_s t₀ ht₀_01 ⟨j, hlt⟩)
            (not_lt_of_ge (hF_ge.le.trans' (EReal.coe_le_coe_iff.mpr (by linarith))))
        obtain ⟨t', ht'S, ht'_dist, _⟩ := hS_net t₀ ⟨ht₀_ge_δ₀, ht₀_01.2⟩
        have ht'_Icc := hS_sub t' ht'S
        have ht'_01 : t' ∈ Icc (0 : ℝ) 1 := ⟨hδ₀_pos.le.trans ht'_Icc.1, ht'_Icc.2⟩
        have ht'_sep : ∀ j : Fin n, δs ≤ |t' - z s j| := fun j ↦ by
          have htr := abs_sub_abs_le_abs_sub (t₀ - z s j) (t' - z s j)
          rw [sub_sub_sub_cancel_right] at htr
          have h1 := ht₀_sep j
          have h2 : |t₀ - t'| < δs / 2 := ht'_dist.trans_le (min_le_left _ _)
          have h3 : δs ≤ δ₁' / 2 := min_le_right _ _
          linarith [hδs_pos]
        have ht'_piece : t' ∈ intervalPiece (z s) k := by
          rw [intervalPiece_def, mem_Icc]; constructor
          · by_cases hk0 : k.val = 0
            · rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), extendedNode_zero]
              exact ht'_01.1
            · let j : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
              have hle_t : z s j ≤ t₀ := by
                rw [← extendedNode_castSucc_of_ne_zero (z s) hk0]; exact ht₀.1
              have h1 := ht₀_sep j; rw [abs_of_nonneg (sub_nonneg.mpr hle_t)] at h1
              have h2 := (abs_lt.mp (ht'_dist.trans_le (min_le_left _ _))).2
              rw [extendedNode_castSucc_of_ne_zero (z s) hk0]
              have h3 : δs ≤ δ₁' / 2 := min_le_right _ _; linarith
          · by_cases hkn : k.val = n
            · rw [show k.succ = Fin.last (n + 1) from Fin.ext (by simp [hkn]), extendedNode_last]
              exact ht'_01.2
            · have hlt_n : k.val < n := by have := k.isLt; omega
              let j : Fin n := ⟨k.val, hlt_n⟩
              have hle_t : t₀ ≤ z s j := by rw [← extendedNode_succ_of_lt (z s) hlt_n]; exact ht₀.2
              have h1 := ht₀_sep j; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_t)] at h1
              have h2 := (abs_lt.mp (ht'_dist.trans_le (min_le_left _ _))).1
              rw [extendedNode_succ_of_lt (z s) hlt_n]
              have h3 : δs ≤ δ₁' / 2 := min_le_right _ _; linarith
        have hF0_nbot : sumTranslates K J_M (z s) t₀ ≠ ⊥ := fun hb ↦ by
          rw [hb] at hF_ge; exact absurd hF_ge (not_lt_of_gt (EReal.bot_lt_coe _))
        have hF'_nbot := sumTranslates_ne_bot_of_sep hK hz_s.1 hδs_pos hδs_le_Δ hz_s.2 ht'_piece
          ht'_01 (hJM_nbot t' ht'S) ht'_sep
        have hF0_coe := sumTranslates_eq_coe_of_ne_bot hK hBJ_M hIcc_s ht₀_01 hF0_nbot
        have hF'_coe := sumTranslates_eq_coe_of_ne_bot hK hBJ_M hIcc_s ht'_01 hF'_nbot
        have hK_diff : ∀ j : Fin n,
            (K j (t₀ - z s j)).toReal ≤ (K j (t' - z s j)).toReal + L_K * |t₀ - t'| := fun j ↦ by
          have hsa := intervalPiece_sign_bounds hz_s.1 ht₀ j
          have hsb := intervalPiece_sign_bounds hz_s.1 ht'_piece j
          have hda := ht₀_sep j; have hdb := ht'_sep j
          have hδs_le_1 : δs ≤ δ₁' / 2 := min_le_right _ _
          rcases lt_or_ge j.val k.val with hjk | hkj
          · rw [abs_of_nonneg (sub_nonneg.mpr (hsa.1 hjk))] at hda
            rw [abs_of_nonneg (sub_nonneg.mpr (hsb.1 hjk))] at hdb
            have hlip := (hL_K j).2.dist_le_mul (t₀ - z s j)
              ⟨by linarith, by linarith [ht₀_01.2, (hloc_s j).1]⟩
              (t' - z s j) ⟨hdb, by linarith [ht'_01.2, (hloc_s j).1]⟩
            rw [Real.dist_eq, Real.dist_eq,
              show (t₀ - z s j) - (t' - z s j) = t₀ - t' by ring] at hlip
            linarith [(abs_le.mp hlip).2]
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsa.2 hkj))] at hda
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsb.2 hkj))] at hdb
            have hlip := (hL_K j).1.dist_le_mul (t₀ - z s j)
              ⟨by linarith [ht₀_01.1, (hloc_s j).2], by linarith⟩
              (t' - z s j) ⟨by linarith [ht'_01.1, (hloc_s j).2], by linarith⟩
            rw [Real.dist_eq, Real.dist_eq,
              show (t₀ - z s j) - (t' - z s j) = t₀ - t' by ring] at hlip
            linarith [(abs_le.mp hlip).2]
        have hsum_K : ∑ j : Fin n, (K j (t₀ - z s j)).toReal ≤
            ∑ j : Fin n, (K j (t' - z s j)).toReal + ε := by
          have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hK_diff j
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
          have hlt_nu : |t₀ - t'| < ε / (2 * ((n : ℝ) * L_K + 1)) :=
            ht'_dist.trans_le (min_le_right _ _)
          have hmul := mul_le_mul_of_nonneg_left hlt_nu.le (by positivity : 0 ≤ (n : ℝ) * L_K)
          have hmul_lt : (n : ℝ) * L_K * (ε / (2 * ((n : ℝ) * L_K + 1))) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hε.1]
          linarith
        have hF0_le : (intervalMax K J_M (z s) k).toReal - ε <
            (J_M t₀).toReal + ∑ j : Fin n, (K j (t₀ - z s j)).toReal := by
          rw [← EReal.coe_lt_coe_iff, ← hF0_coe]; exact hFt₀
        have hF'_le : (J_M t').toReal + ∑ j : Fin n, (K j (t' - z s j)).toReal ≤ m_S k s := by
          let f_val : ℝ := (J_M t').toReal + ∑ j : Fin n, (K j (t' - z s j)).toReal
          have htb : truncBranch K J_M x y k t' L_low s = max f_val (L_low - 2) := by
            rw [truncBranch_of_mem ht'_piece, hF'_coe]
            rcases le_total f_val (L_low - 2) with h | h
            · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_right h]
            · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_left h]
          exact (le_max_left _ _).trans (htb ▸ Finset.le_sup'
            (fun u : S ↦ truncBranch K J_M x y k u.val L_low s) (Finset.mem_attach S ⟨t', ht'S⟩))
        linarith
    let σ : Fin n → ℝ := fun k ↦ -(if 0 ≤ y k - x k then (1 : ℝ) else -1)
    let Ψ : ℝ → ℝ := fun s ↦ ∑ k : Fin n, σ k * (m_S k.succ s - m_S k.castSucc s)
    have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 1 := by
      have hm_ac : ∀ k : Fin (n + 1), AbsolutelyContinuousOnInterval (m_S k) 0 1 := fun k ↦
        ((hm_S_lip k).mono (by rw [uIcc_of_le zero_le_one])).absolutelyContinuousOnInterval
      have hsum_ac : ∀ u : Finset (Fin n), AbsolutelyContinuousOnInterval
          (fun s ↦ ∑ k ∈ u, σ k * (m_S k.succ s - m_S k.castSucc s)) 0 1 := fun u ↦ by
        induction u using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by
            simp).absolutelyContinuousOnInterval
        | @insert a u ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((hm_ac a.succ).sub (hm_ac a.castSucc)).const_mul (σ a)).add ih
      exact hsum_ac Finset.univ
    have hae_m : ∀ᵐ s ∂volume,
        s ∈ Icc (0 : ℝ) 1 → ∀ k : Fin (n + 1), DifferentiableAt ℝ (m_S k) s := by
      have hm_all : ∀ᵐ s ∂volume,
          ∀ k : Fin (n + 1), s ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ (m_S k) s := by
        rw [eventually_all]; intro k
        have hm_ac :=
          ((hm_S_lip k).mono (by rw [uIcc_of_le zero_le_one])).absolutelyContinuousOnInterval
        filter_upwards [hm_ac.ae_differentiableAt] with s hs hs01
        exact hs (by rwa [uIcc_of_le zero_le_one])
      filter_upwards [hm_all] with s hs hs01 k; exact hs k hs01
    have hae_K : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ S, ∀ j : Fin n, y j ≠ x j →
        (t - z s j ∈ Ioo (-1 + δs / 2) (-δs / 2) ∨ t - z s j ∈ Ioo (δs / 2) (1 - δs / 2)) →
        DifferentiableAt ℝ (fun u ↦ (K j u).toReal) (t - z s j) := by
      have hK_all : ∀ᵐ s ∂volume, ∀ t ∈ S, ∀ j : Fin n, s ∈ Icc (0 : ℝ) 1 → y j ≠ x j →
          (t - z s j ∈ Ioo (-1 + δs / 2) (-δs / 2) ∨ t - z s j ∈ Ioo (δs / 2) (1 - δs / 2)) →
          DifferentiableAt ℝ (fun u ↦ (K j u).toReal) (t - z s j) := by
        rw [Finset.eventually_all]; intro t _
        rw [eventually_all]; intro j
        by_cases hyx : y j = x j
        · exact Eventually.of_forall fun _ _ hne _ ↦ absurd hyx hne
        · have hδs_14 : δs ≤ 1 / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (by norm_num)))
          filter_upwards [ae_differentiableAt_kernel_affine (by linarith) (hL_K2 j).1 hyx (t := t),
            ae_differentiableAt_kernel_affine (by linarith) (hL_K2 j).2 hyx (t := t)]
            with s hs1 hs2 hs01 _ hmem
          have hz_eq : t - z s j = t - ((1 - s) * x j + s * y j) := rfl
          rw [hz_eq]; rcases hmem with hneg | hpos
          · exact hs1 hs01 (by rw [← hz_eq]; exact ⟨hneg.1, by linarith [hneg.2]⟩)
          · exact hs2 hs01 (by rw [← hz_eq]; exact hpos)
      filter_upwards [hK_all] with s hs hs01 t htS j; exact hs t htS j hs01
    have hae_Ioo : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 0} = 0),
        ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 1} = 0)] with s h0 h1 hs
      exact ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩
    have hae_deriv : (fun _ : ℝ ↦ γ * ∑ j : Fin n, |y j - x j|) ≤ᵐ[volume.restrict (Icc 0 1)]
        deriv Ψ := by
      change ∀ᵐ s ∂volume.restrict (Icc 0 1), γ * ∑ j : Fin n, |y j - x j| ≤ deriv Ψ s
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_m, hae_K, hae_Ioo] with s hm_diff hK_diff hs_Ioo hs01
      have hsIoo := hs_Ioo hs01
      have hm_s_diff := hm_diff hs01
      have hz_s := hseg s hs01
      have hloc_s := coord_mem_Icc_of_gap hz_s.1 hz_s.2
      have hIcc_s : ∀ j, z s j ∈ Icc (0 : ℝ) 1 :=
        fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hz_s.1 j
      have htk_ex : ∀ k : Fin (n + 1), ∃ t_k ∈ S, m_S k s = truncBranch K J_M x y k t_k L_low s :=
        fun k ↦ by
          obtain ⟨⟨t_k, ht_k⟩, _, heq⟩ := Finset.exists_mem_eq_sup'
            (Finset.attach_nonempty_iff.mpr hS_ne)
                (fun t : S ↦ truncBranch K J_M x y k t.val L_low s)
          exact ⟨t_k, ht_k, heq⟩
      choose t_k ht_kS hm_S_eq using htk_ex
      have hm_gt_all : ∀ k : Fin (n + 1), L_low - 2 < truncBranch K J_M x y k (t_k k) L_low s :=
        fun k ↦ by
          have hlow_real : L_low ≤ (intervalMax K J_M (z s) k).toReal := by
            have hnt : intervalMax K J_M (z s) k ≠ ⊤ := by
              rw [intervalMax_def]
              refine ne_top_of_le_ne_top (EReal.coe_ne_top (BJ_M + sumBK)) (iSup₂_le fun r hr ↦ ?_)
              have hr01 := intervalPiece_mem_Icc hz_s.1 hr
              rw [sumTranslates_apply, pureSumTranslates_apply, EReal.coe_add, EReal.coe_finsetSum]
              exact add_le_add (hBJ_M r hr01) (Finset.sum_le_sum fun j _ ↦
                hBK j _ ⟨by linarith [hr01.1, (hIcc_s j).2], by linarith [hr01.2, (hIcc_s j).1]⟩)
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hnt
              (ne_of_gt ((EReal.bot_lt_coe L_low).trans_le (hlow_seg s hs01 k)))]
            exact hlow_seg s hs01 k
          rw [← hm_S_eq k]; linarith [(hm_S_approx s hs01 k).2, hε.2]
      have htk_good : ∀ k : Fin (n + 1), t_k k ∈ intervalPiece (z s) k ∧
          ∀ j : Fin n, δ₁' ≤ |t_k k - z s j| := fun k ↦ by
        have hm_gt := hm_gt_all k
        by_cases hpiece : t_k k ∈ intervalPiece (z s) k
        · rw [truncBranch_of_mem hpiece] at hm_gt
          refine ⟨hpiece, fun j ↦ ?_⟩
          by_contra hlt; push Not at hlt
          have hcut := hcutoff (z s) hIcc_s (t_k k) ⟨hδ₀_pos.le.trans (hS_sub _ (ht_kS k)).1,
            (hS_sub _ (ht_kS k)).2⟩ ⟨j, hlt⟩
          rw [max_eq_right (hcut.le.trans (EReal.coe_le_coe_iff.mpr (by linarith))),
            EReal.toReal_coe] at hm_gt
          exact lt_irrefl _ hm_gt
        · rw [truncBranch_of_notMem hpiece] at hm_gt; exact absurd hm_gt (lt_irrefl _)
      have hm_deriv : ∀ k : Fin (n + 1), deriv (m_S k) s =
          -∑ j : Fin n, derivWithin (fun u ↦ (K j u).toReal)
            (Ioi (t_k k - z s j)) (t_k k - z s j) * (y j - x j) := fun k ↦ by
        have hbr_hd := hasDerivAt_truncBranch_active hK hBJ_M hΔpos hδ₀_pos hδs_pos
          (min_le_right _ _) hδs_le_Δ hseg hsIoo (hS_sub _ (ht_kS k))
          (hJM_nbot _ (ht_kS k)) (htk_good k).1 (htk_good k).2 (hm_gt_all k)
          (fun j hyx hmem ↦ hK_diff hs01 (t_k k) (ht_kS k) j hyx hmem)
        have hmin : IsLocalMin (fun r ↦ m_S k r - truncBranch K J_M x y k (t_k k) L_low r) s :=
          Filter.eventually_of_mem (Icc_mem_nhds hsIoo.1 hsIoo.2) fun r _ ↦ by
            have h1 := Finset.le_sup' (fun t : S ↦ truncBranch K J_M x y k t.val L_low r)
              (Finset.mem_attach S ⟨t_k k, ht_kS k⟩)
            have h2 : m_S k s - truncBranch K J_M x y k (t_k k) L_low s = 0 :=
              sub_eq_zero.mpr (hm_S_eq k)
            linarith
        have hdiff_d := ((hm_s_diff k).hasDerivAt.sub hbr_hd).deriv
        have hmin' : IsLocalMin (m_S k - truncBranch K J_M x y k (t_k k) L_low) s := hmin
        rw [hmin'.deriv_eq_zero] at hdiff_d
        have heq : deriv (m_S k) s =
            -∑ j : Fin n, derivWithin (fun u ↦ (K j u).toReal)
              (Ioi (t_k k - ((1 - s) • x + s • y) j)) (t_k k - ((1 - s) • x + s • y) j) *
              (y j - x j) := by linarith [hdiff_d]
        exact heq
      let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦
        derivWithin (fun u ↦ (K j u).toReal)
          (Ioi (t_k k.castSucc - z s j)) (t_k k.castSucc - z s j) -
        derivWithin (fun u ↦ (K j u).toReal) (Ioi (t_k k.succ - z s j)) (t_k k.succ - z s j)
      have hA_off : ∀ k j : Fin n, k ≠ j → 0 ≤ A k j := fun k j hne ↦ by
        dsimp [A, Matrix.of_apply]
        have hsgn1 := intervalPiece_sign_bounds hz_s.1 (htk_good k.castSucc).1 j
        have hsgn2 := intervalPiece_sign_bounds hz_s.1 (htk_good k.succ).1 j
        have hsep1 := (htk_good k.castSucc).2 j; have hsep2 := (htk_good k.succ).2 j
        have hlt_t : t_k k.castSucc < t_k k.succ := by
          have h1 := (htk_good k.castSucc).1.2; have h2 := (htk_good k.succ).1.1
          have hj_ne : t_k k.castSucc ≠ z s k := fun heq ↦ by
            have := (htk_good k.castSucc).2 k; rw [heq, sub_self, abs_zero] at this
            linarith [hδ₁'_pos]
          have hzk1 : extendedNode (z s) k.castSucc.succ = z s k := extendedNode_castSucc_succ _ _
          have hzk2 : extendedNode (z s) k.succ.castSucc = z s k := by
            rw [show k.succ.castSucc = k.castSucc.succ from rfl, extendedNode_castSucc_succ]
          rw [hzk1] at h1; rw [hzk2] at h2
          exact (lt_of_le_of_ne h1 hj_ne).trans_le h2
        rcases lt_or_gt_of_ne hne with hkj | hjk
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsgn1.2 (by dsimp; omega)))] at hsep1
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsgn2.2 (by dsimp; omega)))] at hsep2
          exact sub_nonneg.mpr ((hK j).antitoneOn_rightDeriv_neg
            ⟨by linarith [(hS_sub _ (ht_kS k.castSucc)).1, (hloc_s j).2, hδ₀_pos],
              by linarith [hδ₁'_pos]⟩
            ⟨by linarith [(hS_sub _ (ht_kS k.succ)).1, (hloc_s j).2, hδ₀_pos],
              by linarith [hδ₁'_pos]⟩
            (by linarith))
        · rw [abs_of_nonneg (sub_nonneg.mpr (hsgn1.1 (by dsimp; omega)))] at hsep1
          rw [abs_of_nonneg (sub_nonneg.mpr (hsgn2.1 (by dsimp; omega)))] at hsep2
          exact sub_nonneg.mpr ((hK j).antitoneOn_rightDeriv_pos
            ⟨by linarith [hδ₁'_pos], by linarith [(hS_sub _ (ht_kS k.castSucc)).2, (hloc_s j).1]⟩
            ⟨by linarith [hδ₁'_pos], by linarith [(hS_sub _ (ht_kS k.succ)).2, (hloc_s j).1]⟩
            (by linarith))
      have hA_col : ∀ j : Fin n, ∑ k : Fin n, A k j ≤ -γ := fun j ↦ by
        let g_t : Fin (n + 1) → ℝ := fun m ↦
          derivWithin (fun u ↦ (K j u).toReal) (Ioi (t_k m - z s j)) (t_k m - z s j)
        have htele : ∑ k : Fin n, A k j = g_t 0 - g_t (Fin.last n) := by
          have hs_tele : ∀ m : ℕ, ∀ f : Fin (m + 1) → ℝ,
              ∑ k : Fin m, (f k.castSucc - f k.succ) = f 0 - f (Fin.last m) := fun m f ↦ by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Fin.sum_univ_castSucc]
              have hih : ∑ i : Fin m, (f i.castSucc.castSucc - f i.castSucc.succ) =
                  f 0 - f (Fin.last m).castSucc := by
                simpa [Fin.castSucc_succ] using ih (fun i ↦ f i.castSucc)
              have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
              rw [hih, hlast]; ring
          exact hs_tele n g_t
        rw [htele]
        have ht0_mem := hS_sub _ (ht_kS 0); have htn_mem := hS_sub _ (ht_kS (Fin.last n))
        have hsgn0 := (intervalPiece_sign_bounds hz_s.1 (htk_good 0).1 j).2 (by simp)
        have hsgnn := (intervalPiece_sign_bounds hz_s.1 (htk_good (Fin.last n)).1 j).1
          (by simp [j.isLt])
        have hsep0 := (htk_good 0).2 j; have hsepn := (htk_good (Fin.last n)).2 j
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsgn0)] at hsep0
        rw [abs_of_nonneg (sub_nonneg.mpr hsgnn)] at hsepn
        have h1 : δs ≤ δ₁' / 2 := min_le_right _ _; have h0 : δs ≤ δ₀ := min_le_left _ _
        have hlow := hγj j (t_k (Fin.last n) - z s j) (t_k 0 - z s j)
          (by linarith [hsepn, h1, (hloc_s j).1, htn_mem.2])
          (by linarith [hsep0, h1])
          (by linarith [ht0_mem.1, htn_mem.2, hsep0, hsepn, h1])
        have hγ_le : γ ≤ γj j := Finset.inf'_le _ (Finset.mem_univ j)
        have hrl := (hK j).rightDeriv_le_leftDeriv_neg (x := t_k 0 - z s j)
          ⟨by linarith [ht0_mem.1, (hloc_s j).2, hδ₀_pos, hΔpos], by linarith [hsep0, h1, hδs_pos]⟩
        dsimp [g_t]; linarith [hlow, hγ_le, hrl]
      have hM_ineq := mul_sum_abs_le_neg_sum_sign_mulVec hA_off hA_col (fun j ↦ y j - x j)
      have hΨ_deriv : deriv Ψ s =
          -∑ k : Fin n, (if 0 ≤ y k - x k then (1 : ℝ) else -1) *
            ∑ j : Fin n, A k j * (y j - x j) := by
        have hsum_hd : HasDerivAt Ψ
            (∑ k : Fin n, σ k * (deriv (m_S k.succ) s - deriv (m_S k.castSucc) s)) s :=
          HasDerivAt.fun_sum fun k _ ↦
            (((hm_s_diff k.succ).hasDerivAt.sub (hm_s_diff k.castSucc).hasDerivAt).const_mul (σ k))
        rw [hsum_hd.deriv, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [σ]; rw [hm_deriv k.succ, hm_deriv k.castSucc]
        have hdiff_eq : (-∑ j : Fin n, derivWithin (fun u ↦ (K j u).toReal)
            (Ioi (t_k k.succ - z s j)) (t_k k.succ - z s j) * (y j - x j)) -
            (-∑ j : Fin n, derivWithin (fun u ↦ (K j u).toReal)
            (Ioi (t_k k.castSucc - z s j)) (t_k k.castSucc - z s j) * (y j - x j)) =
            ∑ j : Fin n, A k j * (y j - x j) := by
          rw [neg_sub_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [A, Matrix.of_apply]; ring
        rw [hdiff_eq]; ring
      rwa [← hΨ_deriv] at hM_ineq
    have hint := intervalIntegral.integral_mono_ae_restrict zero_le_one
      intervalIntegrable_const hΨ_ac.intervalIntegrable_deriv hae_deriv
    rw [intervalIntegral.integral_const, sub_zero, one_smul,
      hΨ_ac.integral_deriv_eq_sub] at hint
    have hΨ_bound : Ψ 1 - Ψ 0 ≤
        ∑ k : Fin n, |intervalDiffMap K J y k - intervalDiffMap K J x k| + 12 * n * ε := by
      have h1 : Ψ 1 - Ψ 0 =
          ∑ k : Fin n, σ k * ((m_S k.succ 1 - m_S k.castSucc 1) -
            (m_S k.succ 0 - m_S k.castSucc 0)) := by
        dsimp [Ψ]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [h1]
      have hterm : ∀ k : Fin n, σ k * ((m_S k.succ 1 - m_S k.castSucc 1) -
          (m_S k.succ 0 - m_S k.castSucc 0)) ≤
          |intervalDiffMap K J y k - intervalDiffMap K J x k| + 12 * ε := fun k ↦ by
        have hσ : |σ k| = 1 := by dsimp [σ]; split_ifs <;> norm_num
        have hle1 : σ k * ((m_S k.succ 1 - m_S k.castSucc 1) -
            (m_S k.succ 0 - m_S k.castSucc 0)) ≤
            |(m_S k.succ 1 - m_S k.castSucc 1) - (m_S k.succ 0 - m_S k.castSucc 0)| :=
          (le_abs_self _).trans_eq (by rw [abs_mul, hσ, one_mul])
        have hz0 : z 0 = x := by ext j; simp [z]
        have hz1 : z 1 = y := by ext j; simp [z]
        have ha0 := hm_S_approx 0 ⟨le_rfl, zero_le_one⟩ k.castSucc
        have ha1 := hm_S_approx 0 ⟨le_rfl, zero_le_one⟩ k.succ
        have hb0 := hm_S_approx 1 ⟨zero_le_one, le_rfl⟩ k.castSucc
        have hb1 := hm_S_approx 1 ⟨zero_le_one, le_rfl⟩ k.succ
        rw [hz0, hm_eq x hx k.castSucc] at ha0; rw [hz0, hm_eq x hx k.succ] at ha1
        rw [hz1, hm_eq y hy k.castSucc] at hb0; rw [hz1, hm_eq y hy k.succ] at hb1
        have htr := neg_le_abs ((intervalMax K J y k.succ).toReal -
          (intervalMax K J y k.castSucc).toReal -
          ((intervalMax K J x k.succ).toReal - (intervalMax K J x k.castSucc).toReal))
        have hle_abs := le_abs_self ((intervalMax K J y k.succ).toReal -
          (intervalMax K J y k.castSucc).toReal -
          ((intervalMax K J x k.succ).toReal - (intervalMax K J x k.castSucc).toReal))
        exact hle1.trans (by
          rw [intervalDiffMap_apply, intervalDiffMap_apply, abs_le]
          exact ⟨by linarith, by linarith⟩)
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    exact hint.trans hΨ_bound
  refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
  let ε' : ℝ := min (ε / (12 * n + 1)) (1 / 8)
  have h1 : 12 * (n : ℝ) * ε' ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_left (ε / (12 * n + 1)) (1 / 8))
      (by positivity : 0 ≤ 12 * (n : ℝ))
    have hmul_le : 12 * (n : ℝ) * (ε / (12 * n + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  exact (h_eps ε' ⟨lt_min (div_pos hε_pos (by positivity)) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩).trans (by linarith)

/-! ### Reflection symmetry for endpoint singularity at $1$ -/

private def revKernel {n : ℕ} (K : Fin n → ℝ → EReal) (j : Fin n) (s : ℝ) : EReal := K j.rev (-s)

private def revField (J : ℝ → EReal) (t : ℝ) : EReal := J (1 - t)

private def revVec {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ := 1 - x j.rev

private theorem extendedNode_rev {n : ℕ} (x : Fin n → ℝ) (i : Fin (n + 2)) :
    extendedNode (revVec x) i = 1 - extendedNode x i.rev := by
  rcases fin_add_two_cases i with rfl | rfl | ⟨j, rfl⟩
  · rw [extendedNode_zero, Fin.rev_zero, extendedNode_last]; ring
  · rw [extendedNode_last, Fin.rev_last, extendedNode_zero]; ring
  · rw [extendedNode_castSucc_succ, Fin.rev_succ, Fin.rev_castSucc]
    have heq : j.rev.succ.castSucc = j.rev.castSucc.succ := rfl
    rw [heq, extendedNode_castSucc_succ]; dsimp [revVec]

private theorem revKernel_isKernelFun {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (j : Fin n) : IsKernelFun (revKernel K j) where
  ne_top s hs := (hK j.rev).ne_top (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  ne_bot_neg s hs := (hK j.rev).ne_bot_pos (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  ne_bot_pos s hs := (hK j.rev).ne_bot_neg (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  concave_neg := ⟨convex_Ioo (-1) 0, fun x hx y hy a b ha hb hab ↦ by
    have hx' : -x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := (hK j.rev).concave_pos.2 hx' hy' ha hb hab
    have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by simp [smul_eq_mul]; ring
    dsimp only [revKernel]; rw [heq]; exact h⟩
  concave_pos := ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ by
    have hx' : -x ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := (hK j.rev).concave_neg.2 hx' hy' ha hb hab
    have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by simp [smul_eq_mul]; ring
    dsimp only [revKernel]; rw [heq]; exact h⟩
  continuousAt_zero := by
    have hc : ContinuousAt (fun s : ℝ ↦ K j.rev (-s)) 0 :=
      (hK j.rev).continuousAt_zero.comp_of_eq (continuous_neg (G := ℝ)).continuousAt neg_zero
    exact hc
  continuousWithinAt_neg_one := by
    have htend : Tendsto (fun s : ℝ ↦ -s) (𝓝[≥] (-1 : ℝ)) (𝓝[≤] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_neg (G := ℝ)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds |>.mono_right (by norm_num), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [mem_Iic, neg_le]; exact mem_Ici.mp hs
    have hc : Tendsto (fun s : ℝ ↦ K j.rev (-s)) (𝓝[≥] (-1 : ℝ)) (𝓝 (K j.rev 1)) :=
      (hK j.rev).continuousWithinAt_one.tendsto.comp htend
    change Tendsto (fun s : ℝ ↦ K j.rev (-s)) (𝓝[≥] (-1 : ℝ)) (𝓝 (K j.rev (-(-1 : ℝ))))
    convert hc using 2; norm_num
  continuousWithinAt_one := by
    have htend : Tendsto (fun s : ℝ ↦ -s) (𝓝[≤] (1 : ℝ)) (𝓝[≥] (-1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_neg (G := ℝ)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds |>.mono_right (by norm_num), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_le_neg (by simpa using hs : s ≤ 1)
    exact (hK j.rev).continuousWithinAt_neg_one.tendsto.comp htend

private theorem revKernel_isStrictConcave {n : ℕ} {K : Fin n → ℝ → EReal}
    (hKsc : ∀ j, IsStrictConcaveKernel (K j)) (j : Fin n) :
    IsStrictConcaveKernel (revKernel K j) := by
  rw [isStrictConcaveKernel_iff]
  have hsc := isStrictConcaveKernel_iff.mp (hKsc j.rev)
  refine ⟨⟨convex_Ioo (-1) 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩,
    ⟨convex_Ioo 0 1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩⟩
  · have hx' : -x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := hsc.2.2 hx' hy' (neg_inj.ne.mpr hne) ha hb hab
    have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by simp [smul_eq_mul]; ring
    dsimp only [revKernel]; rw [heq]; exact h
  · have hx' : -x ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := hsc.1.2 hx' hy' (neg_inj.ne.mpr hne) ha hb hab
    have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by simp [smul_eq_mul]; ring
    dsimp only [revKernel]; rw [heq]; exact h

private theorem revKernel_hasPM0 {n : ℕ} {K : Fin n → ℝ → EReal}
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (j : Fin n) :
    HasPeriodizedMonotonicity (revKernel K j) 0 := by
  rw [hasPeriodizedMonotonicity_def, ae_restrict_iff' measurableSet_Icc]
  have hpm := (hasPeriodizedMonotonicity_def (K j.rev) 0).mp (hPM j.rev)
  rw [ae_restrict_iff' measurableSet_Icc] at hpm
  have hmp := (volume.measurePreserving_sub_left 1).quasiMeasurePreserving.tendsto_ae.eventually hpm
  filter_upwards [hmp] with t ht ht_Icc
  have h := ht ⟨by linarith [ht_Icc.2], by linarith [ht_Icc.1]⟩
  have h_eq1 : deriv (fun s ↦ (revKernel K j s).toReal) t =
      -deriv (fun s ↦ (K j.rev s).toReal) (-t) :=
    deriv_comp_neg (f := fun s ↦ (K j.rev s).toReal) t
  have h_eq2 : deriv (fun s ↦ (revKernel K j s).toReal) (t - 1) =
      -deriv (fun s ↦ (K j.rev s).toReal) (1 - t) := by
    rw [show (fun s ↦ (revKernel K j s).toReal) = fun s ↦ (K j.rev (-s)).toReal from rfl,
      deriv_comp_neg (f := fun s ↦ (K j.rev s).toReal) (t - 1), show -(t - 1) = 1 - t by ring]
  rw [h_eq1, h_eq2, show -t = (1 - t) - 1 by ring]; linarith

private theorem revField_isFieldFunOnIcc {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunOnIcc n J) :
    IsFieldFunOnIcc n (revField J) := by
  rw [isFieldFunOnIcc_def] at hJ ⊢
  refine ⟨⟨hJ.1.choose, fun t ht ↦
    hJ.1.choose_spec (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
  rcases hJ.2 with ⟨s, hs, hcard⟩ | ⟨s, hs, hcard⟩
  · right
    refine ⟨s.image (fun t ↦ 1 - t), fun u hu ↦ ?_,
      by rwa [Finset.card_image_of_injective s (fun a b hab ↦ by linarith)]⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨⟨by linarith [(hs t ht).1.2], by linarith [(hs t ht).1.1]⟩,
      by simpa [revField] using (hs t ht).2⟩
  · left
    refine ⟨s.image (fun t ↦ 1 - t), fun u hu ↦ ?_,
      by rwa [Finset.card_image_of_injective s (fun a b hab ↦ by linarith)]⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨⟨by linarith [(hs t ht).1.2], by linarith [(hs t ht).1.1]⟩,
      by simpa [revField] using (hs t ht).2⟩

private theorem intervalMax_rev {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) (k : Fin (n + 1)) :
    intervalMax (revKernel K) (revField J) (revVec x) k = intervalMax K J x k.rev := by
  have himg : (fun t ↦ 1 - t) '' intervalPiece x k.rev = intervalPiece (revVec x) k := by
    ext t; simp only [mem_image, intervalPiece_def, mem_Icc]; constructor
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      rw [extendedNode_rev x k.castSucc, extendedNode_rev x k.succ, Fin.rev_castSucc, Fin.rev_succ]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ht1, ht2⟩
      rw [extendedNode_rev x k.castSucc] at ht1
      rw [extendedNode_rev x k.succ] at ht2
      rw [Fin.rev_castSucc] at ht1
      rw [Fin.rev_succ] at ht2
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, by ring⟩
  rw [intervalMax_def, intervalMax_def, ← himg, iSup_image]
  congr 1 with t; congr 1 with _
  rw [sumTranslates_apply, sumTranslates_apply, revField, show 1 - (1 - t) = t by ring]
  congr 1
  rw [pureSumTranslates_apply, pureSumTranslates_apply, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [revKernel, revVec, Fin.revPerm]
  rw [Fin.rev_rev, show -(1 - t - (1 - x j)) = t - x j by ring]

private theorem revVec_mem_admissible_iff {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    {x : Fin n → ℝ} :
    revVec x ∈ intervalAdmissibleSet (revKernel K) (revField J) ↔
      x ∈ intervalAdmissibleSet K J := by
  simp only [mem_intervalAdmissibleSet_iff, mem_closedIntervalSimplex_iff]
  have hmono : Monotone (extendedNode (revVec x)) ↔ Monotone (extendedNode x) :=
    ⟨fun h i j hij ↦ by
        have h1 := h (Fin.rev_le_rev.mpr hij)
        rw [extendedNode_rev, extendedNode_rev, Fin.rev_rev, Fin.rev_rev] at h1; linarith,
      fun h i j hij ↦ by
        rw [extendedNode_rev, extendedNode_rev]
        linarith [h (Fin.rev_le_rev.mpr hij)]⟩
  rw [hmono]
  exact ⟨fun ⟨hm, hne⟩ ↦ ⟨hm, fun k ↦ by simpa [intervalMax_rev, Fin.rev_rev] using hne k.rev⟩,
    fun ⟨hm, hne⟩ ↦ ⟨hm, fun k ↦ by rw [intervalMax_rev]; exact hne k.rev⟩⟩

/-- **Local anti-Lipschitz estimate**: on any compact subset `C ⊆ intervalAdmissibleSet K J`,
`intervalDiffMap K J` is bounded below in $\ell^1$ by `γ * ∑ j, |y j - x j|`. -/
theorem exists_antiLipschitz_intervalDiffMap {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥)))
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) (hCY : C ⊆ intervalAdmissibleSet K J) :
    ∃ γ > 0, ∀ x ∈ C, ∀ y ∈ C,
      γ * ∑ j : Fin n, |y j - x j| ≤
        ∑ k : Fin n, |intervalDiffMap K J y k - intervalDiffMap K J x k| := by
  rcases hJend with ⟨hJ0, hJlim⟩ | ⟨hJ1, hJlim⟩
  · exact exists_antiLipschitz_intervalDiffMap_left hK hKs hKsc hPM hJ hJ0 hJlim hC hCY
  · have hrev_cont : Continuous (revVec (n := n)) :=
      continuous_pi fun j ↦ continuous_const.sub (continuous_apply j.rev)
    have hC_rev : IsCompact (revVec '' C) := hC.image hrev_cont
    have hCY_rev : revVec '' C ⊆ intervalAdmissibleSet (revKernel K) (revField J) := by
      rintro _ ⟨x, hx, rfl⟩; exact revVec_mem_admissible_iff.mpr (hCY hx)
    have hJlim_rev : Tendsto (revField J) (𝓝[>] 0) (𝓝 ⊥) := by
      have htend : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((continuous_const.sub continuous_id).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds |>.mono_right (by norm_num), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [mem_Iio, sub_lt_self_iff]; exact mem_Ioi.mp ht
      exact hJlim.comp htend
    obtain ⟨γ, hγ_pos, hbound⟩ := exists_antiLipschitz_intervalDiffMap_left
      (revKernel_isKernelFun hK)
      (fun j ↦ isSingularKernel_iff.mpr
        (by simpa [revKernel] using isSingularKernel_iff.mp (hKs j.rev)))
      (revKernel_isStrictConcave hKsc) (revKernel_hasPM0 hPM) (revField_isFieldFunOnIcc hJ)
      (by simpa [revField] using hJ1) hJlim_rev hC_rev hCY_rev
    refine ⟨γ, hγ_pos, fun x hx y hy ↦ ?_⟩
    have hb := hbound (revVec x) ⟨x, hx, rfl⟩ (revVec y) ⟨y, hy, rfl⟩
    have hsum_dom : ∑ j : Fin n, |revVec y j - revVec x j| = ∑ j : Fin n, |y j - x j| := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [revVec]; rw [Fin.revPerm_apply, Fin.rev_rev,
        show (1 - y j) - (1 - x j) = -(y j - x j) by ring, abs_neg]
    have hdiff_rev : ∀ z : Fin n → ℝ, ∀ k : Fin n,
        intervalDiffMap (revKernel K) (revField J) (revVec z) k =
          -intervalDiffMap K J z k.rev := fun z k ↦ by
      rw [intervalDiffMap_apply, intervalDiffMap_apply, intervalMax_rev, intervalMax_rev,
        Fin.rev_succ, Fin.rev_castSucc]; ring
    have hsum_cod : ∑ k : Fin n,
        |intervalDiffMap (revKernel K) (revField J) (revVec y) k -
          intervalDiffMap (revKernel K) (revField J) (revVec x) k| =
        ∑ k : Fin n, |intervalDiffMap K J y k - intervalDiffMap K J x k| := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdiff_rev y, hdiff_rev x, Fin.revPerm_apply, Fin.rev_rev,
        show -intervalDiffMap K J y k - -intervalDiffMap K J x k =
          -(intervalDiffMap K J y k - intervalDiffMap K J x k) by ring, abs_neg]
    rwa [hsum_dom, hsum_cod] at hb

/-- Global injectivity of `intervalDiffMap K J` on `intervalAdmissibleSet K J`. -/
theorem injOn_intervalDiffMap {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥))) :
    Set.InjOn (intervalDiffMap K J) (intervalAdmissibleSet K J) := by
  intro x hx y hy heq
  obtain ⟨γ, hγ_pos, hbound⟩ := exists_antiLipschitz_intervalDiffMap hK hKs hKsc hPM hJ hJend
    (isCompact_singleton.union isCompact_singleton : IsCompact ({x, y} : Set (Fin n → ℝ)))
    (Set.pair_subset hx hy)
  have hb := hbound x (Set.mem_insert x {y}) y (Set.mem_insert_of_mem x rfl)
  simp only [heq, sub_self, abs_zero, Finset.sum_const_zero] at hb
  have hzero : ∑ j : Fin n, |y j - x j| = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hb hγ_pos) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hzero
  ext j; exact (sub_eq_zero.mp (abs_eq_zero.mp (hzero j (Finset.mem_univ j)))).symm

end SumOfTranslates
