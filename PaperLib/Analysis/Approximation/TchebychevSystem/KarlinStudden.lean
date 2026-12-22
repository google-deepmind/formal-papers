/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.TchebychevSystem.Basic
public import PaperLib.Analysis.Approximation.TchebychevSystem.NodalZeros

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Karlin–Studden Nonnegative Interpolation with Prescribed Interior Zero Sets

Karlin–Studden's nonnegativity theorem
(`Real.IsTchebychevSystemOn.exists_nonneg_eq_zero_iff_mem_Icc`) for continuous Tchebychev
($T$-)systems on compact intervals `[a, b]` with prescribed interior zero set `T' ⊆ Set.Ioo a b`
satisfying `2 * T'.card + 1 ≤ M`, together with a boundary counterexample
(`Real.not_exists_nonneg_eq_zero_iff_mem_Icc_boundary`) showing that the open-interior restriction
cannot be relaxed to `[a, b]`.

## Main declarations

* `Real.IsTchebychevSystemOn.exists_nonneg_eq_zero_iff_mem_Icc`: existence of nonnegative
  combinations on `Set.Icc a b` vanishing on `Set.Icc a b` if and only if `x ∈ T'` whenever
  `T' ⊆ Set.Ioo a b` and `2 * T'.card + 1 ≤ M`.
* `Real.not_exists_nonneg_eq_zero_iff_mem_Icc_boundary`: counterexample on `Set.Icc 0 1` (`M = 3`)
  showing failure for the boundary singleton `T' = {0}`.

## References

* Bakytzhan Kurmanbek, Elina Robeva, *Multivariate Super-Resolution without Separation*,
  arXiv:2210.09979 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators Matrix

namespace Real

private lemma continuous_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) (l : Filter α)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pos_mul_of_continuousOn_ne_zero {q : ℝ → ℝ} {a b x y : ℝ}
    (hq : ContinuousOn q (Set.Icc a b)) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hno : ∀ w ∈ Set.Icc x y, q w ≠ 0) : 0 < q x * q y := by
  have hqx_ne : q x ≠ 0 := hno x ⟨le_rfl, hxy⟩
  have hqy_ne : q y ≠ 0 := hno y ⟨hxy, le_rfl⟩
  have hcont : ContinuousOn q (Set.Icc x y) := hq.mono (Set.Icc_subset_Icc hax hyb)
  rcases lt_or_gt_of_ne hqx_ne with hxn | hxp <;> rcases lt_or_gt_of_ne hqy_ne with hyn | hyp
  · exact mul_pos_of_neg_of_neg hxn hyn
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hxy hcont ⟨hxn.le, hyp.le⟩
    exact (hno w hw hw0).elim
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hxy hcont ⟨hyn.le, hxp.le⟩
    exact (hno w hw hw0).elim
  · exact mul_pos hxp hyp

private lemma pos_mul_uIcc_of_continuousOn_ne_zero {q : ℝ → ℝ} {a b x y : ℝ}
    (hq : ContinuousOn q (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hno : ∀ w ∈ Set.uIcc x y, q w ≠ 0) : 0 < q x * q y := by
  rcases le_total x y with hxy | hyx
  · rw [Set.uIcc_of_le hxy] at hno; exact pos_mul_of_continuousOn_ne_zero hq hx.1 hxy hy.2 hno
  · rw [Set.uIcc_of_ge hyx] at hno; rw [mul_comm]
    exact pos_mul_of_continuousOn_ne_zero hq hy.1 hyx hx.2 hno

private lemma exists_isolated_sign_nhds_of_not_nodalZero
    {q : ℝ → ℝ} {a b y : ℝ} (hq_cont : ContinuousOn q (Set.Icc a b))
    {Z : Finset ℝ} (hZ : ∀ x ∈ Set.Icc a b, q x = 0 → x ∈ Z)
    (hy_oo : y ∈ Set.Ioo a b) (hy_zero : q y = 0) (hy_not : ¬ NodalZero q a b y) :
    ∃ (σ : ℝ) (δ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧
      Set.Icc (y - δ) (y + δ) ⊆ Set.Ioo a b ∧ (∀ z ∈ Z, z ≠ y → 3 * δ ≤ |z - y|) ∧
      ∀ x ∈ Set.Icc (y - δ) (y + δ), x ≠ y → 0 < σ * q x := by
  classical
  obtain ⟨δ₁, hδ₁, hnonneg⟩ : ∃ δ > 0,
      ∀ u ∈ Set.Ioo (max a (y - δ)) y, ∀ v ∈ Set.Ioo y (min b (y + δ)), 0 ≤ q u * q v := by
    by_contra h; push Not at h; exact hy_not ⟨hy_oo, hy_zero, h⟩
  let dZ : ℝ := if hne : (Z.erase y).Nonempty then
    (Z.erase y).inf' hne (fun z ↦ |z - y|) else 1
  have hdZ_pos : 0 < dZ := by
    dsimp [dZ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro z hz
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz))
    · exact zero_lt_one
  have hya : 0 < y - a := sub_pos.mpr hy_oo.1; have hby : 0 < b - y := sub_pos.mpr hy_oo.2
  let δ : ℝ := min ((min (y - a) (b - y)) / 2) (min (δ₁ / 2) (dZ / 3))
  have hδ_pos : 0 < δ := by positivity
  have h1 : δ ≤ (y - a) / 2 := (min_le_left _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have h2 : δ ≤ (b - y) / 2 := (min_le_left _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hIcc_oo : Set.Icc (y - δ) (y + δ) ⊆ Set.Ioo a b := fun x hx ↦
    ⟨by linarith [hx.1, hy_oo.1], by linarith [hx.2, hy_oo.2]⟩
  have hZ_sep : ∀ z ∈ Z, z ≠ y → 3 * δ ≤ |z - y| := fun z hz hzy ↦ by
    have hz_er : z ∈ Z.erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
    have hdZ_le : dZ ≤ |z - y| := by
      dsimp [dZ]; split_ifs with hne
      · exact Finset.inf'_le _ hz_er
      · exact (hne ⟨z, hz_er⟩).elim
    have hδ_le : δ ≤ dZ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hq_ne : ∀ x ∈ Set.Icc (y - δ) (y + δ), x ≠ y → q x ≠ 0 := fun x hx hxy hqx ↦ by
    have h3 : 3 * δ ≤ |x - y| := hZ_sep x (hZ x (Set.Ioo_subset_Icc_self (hIcc_oo hx)) hqx) hxy
    have habs : |x - y| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith
  have hIcc_sub₁ : Set.Icc (y - δ) (y + δ) ⊆ Set.Ioo (max a (y - δ₁)) (min b (y + δ₁)) :=
    fun x hx ↦ by
      have hδ_le : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨max_lt (hIcc_oo hx).1 (by linarith [hx.1]), lt_min (hIcc_oo hx).2 (by linarith [hx.2])⟩
  let u₀ : ℝ := y - δ
  have hu₀_mem : u₀ ∈ Set.Icc (y - δ) (y + δ) := ⟨le_rfl, by linarith⟩
  have hqu₀_ne : q u₀ ≠ 0 := hq_ne u₀ hu₀_mem (by linarith)
  have hsame : ∀ x ∈ Set.Icc (y - δ) (y + δ), x ≠ y → 0 < q u₀ * q x := fun x hx hxy ↦ by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine pos_mul_of_continuousOn_ne_zero hq_cont (hIcc_oo hu₀_mem).1.le hx.1
        (hlt.le.trans hy_oo.2.le) fun w hw ↦
          hq_ne w ⟨hw.1, hw.2.trans (hlt.le.trans (by linarith [hδ_pos]))⟩ (hw.2.trans_lt hlt).ne
    · exact lt_of_le_of_ne (hnonneg u₀ ⟨(hIcc_sub₁ hu₀_mem).1, by linarith⟩ x
        ⟨hgt, (hIcc_sub₁ hx).2⟩) (mul_ne_zero hqu₀_ne (hq_ne x hx hxy)).symm
  rcases lt_or_gt_of_ne hqu₀_ne with hqu₀_neg | hqu₀_pos
  · exact ⟨-1, δ, Or.inr rfl, hδ_pos, hIcc_oo, hZ_sep, fun x hx hxy ↦ by
      have := neg_of_mul_pos_right (hsame x hx hxy) hqu₀_neg.le; linarith⟩
  · exact ⟨1, δ, Or.inl rfl, hδ_pos, hIcc_oo, hZ_sep, fun x hx hxy ↦ by
      have := pos_of_mul_pos_right (hsame x hx hxy) hqu₀_pos.le; linarith⟩

private lemma zeros_exhaust_of_nodal_partition {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    {c : Fin M → ℝ} (hc : c ≠ 0) (P₀ N₀ : Finset ℝ)
    (hP₀ : ∀ p ∈ P₀, p ∈ Set.Icc a b ∧ (∑ m, c m * φ m p) = 0 ∧
      (p = a ∨ p = b ∨ NodalZero (fun t ↦ ∑ m, c m * φ m t) a b p))
    (hN₀ : ∀ y ∈ N₀, y ∈ Set.Ioo a b ∧ (∑ m, c m * φ m y) = 0 ∧
      ¬ NodalZero (fun t ↦ ∑ m, c m * φ m t) a b y)
    (hcard : P₀.card + 2 * N₀.card = M - 1) :
    ∀ x ∈ Set.Icc a b, (∑ m, c m * φ m x) = 0 → x ∈ P₀ ∪ N₀ := by
  classical
  intro x hx hqx; by_contra hx_not
  have hxP : x ∉ P₀ := fun h ↦ hx_not (Finset.mem_union_left N₀ h)
  have hxN : x ∉ N₀ := fun h ↦ hx_not (Finset.mem_union_right P₀ h)
  by_cases hnod : x = a ∨ x = b ∨ NodalZero (fun t ↦ ∑ m, c m * φ m t) a b x
  · have hb := hφ.card_nodal_add_two_mul_card_nonNodal_le hab hc (insert x P₀) N₀
      (fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp0
        · exact ⟨hx, hqx, hnod⟩
        · exact hP₀ p hp0) hN₀
    rw [Finset.card_insert_of_notMem hxP] at hb; omega
  · have hx_oo : x ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hx.1 (fun h ↦ hnod (Or.inl h.symm)),
       lt_of_le_of_ne hx.2 (fun h ↦ hnod (Or.inr (Or.inl h)))⟩
    have hb := hφ.card_nodal_add_two_mul_card_nonNodal_le hab hc P₀ (insert x N₀)
      hP₀ (fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy0
        · exact ⟨hx_oo, hqx, fun h ↦ hnod (Or.inr (Or.inr h))⟩
        · exact hN₀ y hy0)
    rw [Finset.card_insert_of_notMem hxN] at hb; omega

private lemma exists_kernel_unit_norm {M : ℕ} (hM : 1 ≤ M) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = M - 1) (A : Matrix ι (Fin M) ℝ) :
    ∃ c : Fin M → ℝ, (∑ m : Fin M, (c m) ^ 2) = 1 ∧ A.mulVec c = 0 := by
  let T : (Fin M → ℝ) →ₗ[ℝ] (ι → ℝ) := A.mulVecLin
  have hfin : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) = M := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker T
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ M - 1 := by
    calc Module.finrank ℝ (LinearMap.range T)
        ≤ Module.finrank ℝ (ι → ℝ) := Submodule.finrank_le _
      _ = M - 1 := by simp [hcard]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hv_ne
  have hssq_pos : 0 < ∑ m : Fin M, (v m) ^ 2 :=
    Finset.sum_pos' (fun m _ ↦ sq_nonneg (v m)) ⟨m₀, Finset.mem_univ m₀, sq_pos_of_ne_zero hm₀⟩
  let r : ℝ := Real.sqrt (∑ m : Fin M, (v m) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hssq_pos
  have hr_sq : r ^ 2 = ∑ m : Fin M, (v m) ^ 2 := Real.sq_sqrt hssq_pos.le
  let c : Fin M → ℝ := fun m ↦ r⁻¹ * v m
  refine ⟨c, ?_, ?_⟩
  · calc (∑ m : Fin M, (c m) ^ 2)
        = ∑ m : Fin M, (r ^ 2)⁻¹ * (v m) ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by dsimp [c]; ring
      _ = (r ^ 2)⁻¹ * ∑ m : Fin M, (v m) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [← hr_sq, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
  · have hmul : A.mulVec v = 0 := LinearMap.mem_ker.mp hv_ker
    ext i; have hi := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    calc (∑ m : Fin M, A i m * c m)
        = r⁻¹ * ∑ m : Fin M, A i m * v m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [c]; ring
      _ = 0 := by rw [hi, mul_zero]

private lemma const_sign_off_nonNodal_zeros {q : ℝ → ℝ} {a b : ℝ}
    (hq_cont : ContinuousOn q (Set.Icc a b))
    (S Z₀ : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Set.Ioo a b) (hS_sub : S ⊆ Z₀)
    (hZ₀_sub : ∀ z ∈ Z₀, z ∈ S ∨ z = a)
    (hzero_iff : ∀ x ∈ Set.Icc a b, q x = 0 ↔ x ∈ Z₀)
    (hnot_nodal : ∀ s ∈ S, ¬ NodalZero q a b s) :
    (∀ x ∈ Set.Icc a b, 0 ≤ q x) ∨ (∀ x ∈ Set.Icc a b, q x ≤ 0) := by
  classical
  have hsame_sign : ∀ (k : ℕ) (x y : ℝ), x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      x ∉ Z₀ → y ∉ Z₀ → x < y →
      (S.filter (fun s ↦ x < s ∧ s < y)).card = k → 0 < q x * q y := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y hx hy hxZ hyZ hxy hcard
      let Smid := S.filter (fun s ↦ x < s ∧ s < y)
      by_cases hne : Smid.Nonempty
      · let s : ℝ := Smid.min' hne
        have hs_mem : s ∈ Smid := Finset.min'_mem Smid hne
        have hsS : s ∈ S := (Finset.mem_filter.mp hs_mem).1
        have hxs : x < s := (Finset.mem_filter.mp hs_mem).2.1
        have hsy : s < y := (Finset.mem_filter.mp hs_mem).2.2
        have hs_zero : q s = 0 :=
          (hzero_iff s (Set.Ioo_subset_Icc_self (hS s hsS))).mpr (hS_sub hsS)
        obtain ⟨σ, δ, hσ_pm, hδ_pos, hIcc_oo, _, hsign⟩ :=
          exists_isolated_sign_nhds_of_not_nodalZero hq_cont
            (fun w hw hqw ↦ (hzero_iff w hw).mp hqw) (hS s hsS) hs_zero (hnot_nodal s hsS)
        let δ' : ℝ := min δ (min ((s - x) / 2) ((y - s) / 2))
        have hδ'_pos : 0 < δ' := by positivity
        have hδ'_le : δ' ≤ δ := min_le_left _ _
        have h1 : δ' ≤ (s - x) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : δ' ≤ (y - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        let z₁ : ℝ := s - δ'; let z₂ : ℝ := s + δ'
        have hxz₁ : x < z₁ := by dsimp [z₁]; linarith
        have hz₁s : z₁ < s := by dsimp [z₁]; linarith
        have hsz₂ : s < z₂ := by dsimp [z₂]; linarith
        have hz₂y : z₂ < y := by dsimp [z₂]; linarith
        have hz₁_Icc : z₁ ∈ Set.Icc (s - δ) (s + δ) :=
          by dsimp [z₁]; exact ⟨by linarith, by linarith⟩
        have hz₂_Icc : z₂ ∈ Set.Icc (s - δ) (s + δ) :=
          by dsimp [z₂]; exact ⟨by linarith, by linarith⟩
        have hz₁_ab : z₁ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (hIcc_oo hz₁_Icc)
        have hz₂_ab : z₂ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (hIcc_oo hz₂_Icc)
        have hqz₁_sign : 0 < σ * q z₁ := hsign z₁ hz₁_Icc hz₁s.ne
        have hqz₂_sign : 0 < σ * q z₂ := hsign z₂ hz₂_Icc hsz₂.ne'
        have hz₁Z : z₁ ∉ Z₀ := fun h ↦ by
          rw [(hzero_iff z₁ hz₁_ab).mpr h, mul_zero] at hqz₁_sign; exact lt_irrefl 0 hqz₁_sign
        have hz₂Z : z₂ ∉ Z₀ := fun h ↦ by
          rw [(hzero_iff z₂ hz₂_ab).mpr h, mul_zero] at hqz₂_sign; exact lt_irrefl 0 hqz₂_sign
        have hcard_left : (S.filter (fun w ↦ x < w ∧ w < z₁)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw hwxwz
          have hs_le : s ≤ w := Finset.min'_le Smid w
            (Finset.mem_filter.mpr ⟨hw, hwxwz.1, hwxwz.2.trans (hz₁s.trans hsy)⟩)
          linarith [hwxwz.2]
        have hprod1 : 0 < q x * q z₁ :=
          ih 0 (hcard ▸ Finset.card_pos.mpr hne) x z₁ hx hz₁_ab hxZ hz₁Z hxz₁ hcard_left
        have hsub_right : S.filter (fun w ↦ z₂ < w ∧ w < y) ⊆ Smid.erase s := by
          intro w hw; have hwf := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨by linarith [hwf.2.1],
            Finset.mem_filter.mpr ⟨hwf.1, hxs.trans (hsz₂.trans hwf.2.1), hwf.2.2⟩⟩
        have hprod2 : 0 < q z₂ * q y := ih _ (hcard ▸ (Finset.card_le_card hsub_right).trans_lt
          (Finset.card_erase_lt_of_mem hs_mem)) z₂ y hz₂_ab hy hz₂Z hyZ hz₂y rfl
        have hσ_sq : σ * σ = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
        have hqz₁₂ : 0 < q z₁ * q z₂ := by
          have h1 : 0 < (σ * q z₁) * (σ * q z₂) := mul_pos hqz₁_sign hqz₂_sign
          have h2 : (σ * q z₁) * (σ * q z₂) = (σ * σ) * (q z₁ * q z₂) := by ring
          rwa [h2, hσ_sq, one_mul] at h1
        have hq_all : 0 < (q x * q z₁) * (q z₂ * q y) := mul_pos hprod1 hprod2
        have hq_id : (q x * q z₁) * (q z₂ * q y) = (q z₁ * q z₂) * (q x * q y) := by ring
        rw [hq_id] at hq_all; exact pos_of_mul_pos_right hq_all hqz₁₂.le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine pos_mul_of_continuousOn_ne_zero hq_cont hx.1 hxy.le hy.2 fun w hw hqw ↦ ?_
        have hwZ : w ∈ Z₀ := (hzero_iff w ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩).mp hqw
        rcases eq_or_lt_of_le hw.1 with rfl | hxw
        · exact hxZ hwZ
        · rcases eq_or_lt_of_le hw.2 with rfl | hwy
          · exact hyZ hwZ
          · rcases hZ₀_sub w hwZ with hwS | rfl
            · have hw_mid : w ∈ Smid := Finset.mem_filter.mpr ⟨hwS, hxw, hwy⟩
              rw [hne] at hw_mid; exact Finset.notMem_empty w hw_mid
            · linarith [hx.1]
  by_contra hnot; push Not at hnot
  obtain ⟨⟨x₁, hx₁, hx₁_neg⟩, ⟨x₂, hx₂, hx₂_pos⟩⟩ := hnot
  have hx₁Z : x₁ ∉ Z₀ := fun h ↦ by
    rw [(hzero_iff x₁ hx₁).mpr h] at hx₁_neg; exact lt_irrefl 0 hx₁_neg
  have hx₂Z : x₂ ∉ Z₀ := fun h ↦ by
    rw [(hzero_iff x₂ hx₂).mpr h] at hx₂_pos; exact lt_irrefl 0 hx₂_pos
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · have hpos := hsame_sign _ x₁ x₂ hx₁ hx₂ hx₁Z hx₂Z hlt rfl
    linarith [mul_neg_of_neg_of_pos hx₁_neg hx₂_pos]
  · linarith
  · have hpos := hsame_sign _ x₂ x₁ hx₂ hx₁ hx₂Z hx₁Z hgt rfl
    linarith [mul_neg_of_pos_of_neg hx₂_pos hx₁_neg]

private lemma limit_nonNodal_of_node_seq {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    {k : ℕ} (s_ord : Fin k ↪o ℝ) (hs_oo : ∀ i : Fin k, s_ord i ∈ Set.Ioo a b)
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0))
    (gap₃ : ℝ) (hgap₃ : 0 < gap₃)
    {ι : Type} [Fintype ι] (hι_card : Fintype.card ι = M - 1)
    (node : ℕ → ι → ℝ) (hnode_Icc : ∀ n idx, node n idx ∈ Set.Icc a b)
    (hnode_inj : ∀ n, Function.Injective (node n))
    (hnode_left : ∀ n (i : Fin k), ∃ idx, node n idx = s_ord i - ε n)
    (hnode_right : ∀ n (i : Fin k), ∃ idx, node n idx = s_ord i + ε n)
    (hnode_other_out : ∀ n (i : Fin k) (idx : ι),
      node n idx ≠ s_ord i - ε n → node n idx ≠ s_ord i + ε n →
      min (min (s_ord i - a) (b - s_ord i)) gap₃ ≤ |node n idx - s_ord i|)
    (c_seq : ℕ → Fin M → ℝ) (hc_ssq : ∀ n, (∑ m, (c_seq n m) ^ 2) = 1)
    (hc_zero : ∀ n idx, (∑ m, c_seq n m * φ m (node n idx)) = 0)
    (c₀ : Fin M → ℝ) (hc₀_ne : c₀ ≠ 0)
    (sub : ℕ → ℕ) (hsub_mono : StrictMono sub)
    (hsub_tendsto : Filter.Tendsto (c_seq ∘ sub) Filter.atTop (nhds c₀)) :
    ∀ i : Fin k, ¬ NodalZero (fun t ↦ ∑ m, c₀ m * φ m t) a b (s_ord i) := by
  classical
  intro i hnod
  let q₀ : ℝ → ℝ := fun t ↦ ∑ m, c₀ m * φ m t
  have hq₀_cont : ContinuousOn q₀ (Set.Icc a b) :=
    continuousOn_sum Finset.univ (fun m t ↦ c₀ m * φ m t) (Set.Icc a b)
      fun m _ ↦ continuousOn_const.mul (hφ.1 m)
  obtain ⟨_, _, δ₀, hδ₀_pos, hnod_mul⟩ :=
    (nodalZero_iff_exists_forall_mul_neg hq₀_cont (hφ.finite_zeros hab hc₀_ne)).mp hnod
  let δ' : ℝ := min δ₀ (min (min (s_ord i - a) (b - s_ord i)) gap₃)
  have hδ'_pos : 0 < δ' := by have h1 := (hs_oo i).1; have h2 := (hs_oo i).2; positivity
  have hda : δ' ≤ s_ord i - a :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hdb : δ' ≤ b - s_ord i :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hd0 : δ' ≤ δ₀ := min_le_left _ _
  let u : ℝ := s_ord i - δ' / 2; let v : ℝ := s_ord i + δ' / 2
  have huv_neg : q₀ u * q₀ v < 0 := by
    dsimp [u, v]; exact hnod_mul _ ⟨max_lt (by linarith) (by linarith), by linarith⟩
      _ ⟨by linarith, lt_min (by linarith) (by linarith)⟩
  have hu_Icc : u ∈ Set.Icc a b := by dsimp [u]; exact ⟨by linarith, by linarith [(hs_oo i).2]⟩
  have hv_Icc : v ∈ Set.Icc a b := by dsimp [v]; exact ⟨by linarith [(hs_oo i).1], by linarith⟩
  let q_j : ℕ → ℝ → ℝ := fun j t ↦ ∑ m : Fin M, c_seq (sub j) m * φ m t
  have hq_j_tend : ∀ t ∈ Set.Icc a b,
      Filter.Tendsto (fun j ↦ q_j j t) Filter.atTop (nhds (q₀ t)) := fun t _ ↦
    tendsto_sum Finset.univ (fun m j ↦ c_seq (sub j) m * φ m t) Filter.atTop
      (fun m ↦ c₀ m * φ m t) fun m _ ↦
        ((continuous_apply m).continuousAt.tendsto.comp hsub_tendsto).mul_const (φ m t)
  obtain ⟨j, hj_uv, hj_eps⟩ := (((hq_j_tend u hu_Icc).mul (hq_j_tend v hv_Icc)).eventually
    (gt_mem_nhds huv_neg)).and ((hε_tendsto.comp hsub_mono.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos hδ'_pos))) |>.exists
  let n : ℕ := sub j
  have hj_eps' : ε n < δ' / 2 := hj_eps
  have hcn_ne : c_seq n ≠ 0 := fun h ↦ by have h1 := hc_ssq n; simp [h] at h1
  let S_n : Finset ℝ := Finset.univ.image (node n)
  have hS_n_card : S_n.card = M - 1 := by
    have h1 : S_n.card = (Finset.univ : Finset ι).card :=
      Finset.card_image_iff.mpr fun i₁ _ i₂ _ h ↦ hnode_inj n h
    rw [h1, Finset.card_univ, hι_card]
  have hS_n_Icc : ∀ x ∈ S_n, x ∈ Set.Icc a b := fun x hx ↦ by
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx; exact hnode_Icc n idx
  have hS_n_zero : ∀ x ∈ S_n, q_j j x = 0 := fun x hx ↦ by
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx; exact hc_zero n idx
  let P_n : Finset ℝ := S_n.filter fun x ↦ x = a ∨ x = b ∨ NodalZero (q_j j) a b x
  let N_n : Finset ℝ := S_n.filter fun x ↦ x ∈ Set.Ioo a b ∧ ¬ NodalZero (q_j j) a b x
  have hPN_n_union : P_n ∪ N_n = S_n := by
    ext x; simp only [Finset.mem_union, P_n, N_n, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; have hx_Icc := hS_n_Icc x hx
      by_cases hnod_x : x = a ∨ x = b ∨ NodalZero (q_j j) a b x
      · exact Or.inl ⟨hx, hnod_x⟩
      · refine Or.inr ⟨hx, ⟨⟨lt_of_le_of_ne hx_Icc.1 (fun h ↦ hnod_x (Or.inl h.symm)),
          lt_of_le_of_ne hx_Icc.2 (fun h ↦ hnod_x (Or.inr (Or.inl h)))⟩,
          fun h ↦ hnod_x (Or.inr (Or.inr h))⟩⟩
  have hPN_n_disj : Disjoint P_n N_n := Finset.disjoint_left.mpr fun x hxP hxN ↦ by
    simp only [P_n, N_n, Finset.mem_filter] at hxP hxN
    rcases hxP.2 with rfl | rfl | hnod_x
    · exact hxN.2.1.1.ne rfl
    · exact hxN.2.1.2.ne rfl
    · exact hxN.2.2 hnod_x
  have hP_n_spec : ∀ x ∈ P_n, x ∈ Set.Icc a b ∧ q_j j x = 0 ∧
      (x = a ∨ x = b ∨ NodalZero (q_j j) a b x) := fun x hx ↦ by
    have hxf := Finset.mem_filter.mp hx; exact ⟨hS_n_Icc x hxf.1, hS_n_zero x hxf.1, hxf.2⟩
  have hN_n_spec : ∀ x ∈ N_n, x ∈ Set.Ioo a b ∧ q_j j x = 0 ∧
      ¬ NodalZero (q_j j) a b x := fun x hx ↦ by
    have hxf := Finset.mem_filter.mp hx; exact ⟨hxf.2.1, hS_n_zero x hxf.1, hxf.2.2⟩
  have hbound_n := hφ.card_nodal_add_two_mul_card_nonNodal_le hab hcn_ne P_n N_n hP_n_spec hN_n_spec
  have hcard_split : P_n.card + N_n.card = M - 1 := by
    rw [← Finset.card_union_of_disjoint hPN_n_disj, hPN_n_union, hS_n_card]
  have hN_n_zero : N_n.card = 0 := by omega
  have hP_n_eq : P_n = S_n := by
    rw [← hPN_n_union, Finset.card_eq_zero.mp hN_n_zero, Finset.union_empty]
  have hP_n_all : ∀ x ∈ S_n, NodalZero (q_j j) a b x ∨ x = a ∨ x = b := fun x hx ↦ by
    rcases (Finset.mem_filter.mp (hP_n_eq ▸ hx)).2 with rfl | rfl | hnod_x
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl hnod_x
  have hno_extra_zero : ∀ w ∈ Set.Icc a b, q_j j w = 0 → w ∈ S_n := fun w hw hqw ↦ by
    have hex := zeros_exhaust_of_nodal_partition hφ hab hcn_ne P_n ∅ hP_n_spec
      (fun x hx ↦ (Finset.notMem_empty x hx).elim) (by rw [hP_n_eq, hS_n_card]; simp) w hw hqw
    rwa [Finset.union_empty, hP_n_eq] at hex
  let z₁ : ℝ := s_ord i - ε n; let z₂ : ℝ := s_ord i + ε n
  obtain ⟨idx₁, hidx₁⟩ := hnode_left n i; obtain ⟨idx₂, hidx₂⟩ := hnode_right n i
  have hz₁_mem : z₁ ∈ S_n := Finset.mem_image.mpr ⟨idx₁, Finset.mem_univ _, hidx₁⟩
  have hz₂_mem : z₂ ∈ S_n := Finset.mem_image.mpr ⟨idx₂, Finset.mem_univ _, hidx₂⟩
  have huz₁ : u < z₁ := by dsimp [u, z₁]; linarith
  have hz₁₂ : z₁ < z₂ := by dsimp [z₁, z₂]; linarith [hε_pos n]
  have hz₂v : z₂ < v := by dsimp [v, z₂]; linarith
  have hz₁_oo : z₁ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt hu_Icc.1 huz₁, hz₁₂.trans (hz₂v.trans_le hv_Icc.2)⟩
  have hz₂_oo : z₂ ∈ Set.Ioo a b :=
    ⟨hu_Icc.1.trans_lt (huz₁.trans hz₁₂), lt_of_lt_of_le hz₂v hv_Icc.2⟩
  have hnod_z₁ : NodalZero (q_j j) a b z₁ := by
    rcases hP_n_all z₁ hz₁_mem with h | h | h
    · exact h
    · exact (hz₁_oo.1.ne h.symm).elim
    · exact (hz₁_oo.2.ne h).elim
  have hnod_z₂ : NodalZero (q_j j) a b z₂ := by
    rcases hP_n_all z₂ hz₂_mem with h | h | h
    · exact h
    · exact (hz₂_oo.1.ne h.symm).elim
    · exact (hz₂_oo.2.ne h).elim
  have hS_n_outside : ∀ w ∈ S_n, w ∈ Set.Icc u v → w = z₁ ∨ w = z₂ := by
    intro w hwS hw_uv; obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hwS
    by_cases h1 : node n idx = z₁
    · exact Or.inl h1
    · by_cases h2 : node n idx = z₂
      · exact Or.inr h2
      · exfalso; have hsep := hnode_other_out n i idx h1 h2
        have hle1 : δ' ≤ min (min (s_ord i - a) (b - s_ord i)) gap₃ := min_le_right _ _
        have habs : |node n idx - s_ord i| ≤ δ' / 2 :=
          abs_sub_le_iff.mpr ⟨by dsimp [v] at hw_uv; linarith [hw_uv.2],
            by dsimp [u] at hw_uv; linarith [hw_uv.1]⟩
        linarith
  have hq_j_cont : ContinuousOn (q_j j) (Set.Icc a b) :=
    continuousOn_sum Finset.univ (fun m t ↦ c_seq (sub j) m * φ m t) (Set.Icc a b)
      fun m _ ↦ continuousOn_const.mul (hφ.1 m)
  obtain ⟨_, _, δ₁, hδ₁_pos, hmul_z₁⟩ :=
    (nodalZero_iff_exists_forall_mul_neg hq_j_cont (hφ.finite_zeros hab hcn_ne)).mp hnod_z₁
  obtain ⟨_, _, δ₂, hδ₂_pos, hmul_z₂⟩ :=
    (nodalZero_iff_exists_forall_mul_neg hq_j_cont (hφ.finite_zeros hab hcn_ne)).mp hnod_z₂
  let η₁ : ℝ := min (δ₁ / 2) (min ((z₁ - u) / 2) ((z₂ - z₁) / 2))
  let η₂ : ℝ := min (δ₂ / 2) (min ((z₂ - z₁) / 2) ((v - z₂) / 2))
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₂_pos : 0 < η₂ := by positivity
  have hη₁_d1 : η₁ ≤ δ₁ / 2 := min_le_left _ _
  have hη₁_zu : η₁ ≤ (z₁ - u) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₁_zz : η₁ ≤ (z₂ - z₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη₂_d2 : η₂ ≤ δ₂ / 2 := min_le_left _ _
  have hη₂_zz : η₂ ≤ (z₂ - z₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂_vz : η₂ ≤ (v - z₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let u₁ : ℝ := z₁ - η₁; let w₁ : ℝ := z₁ + η₁; let w₂ : ℝ := z₂ - η₂; let v₂ : ℝ := z₂ + η₂
  have hsign₁ : q_j j u₁ * q_j j w₁ < 0 := hmul_z₁ u₁
    ⟨max_lt (by dsimp [u₁]; linarith [hu_Icc.1]) (by dsimp [u₁]; linarith), by dsimp [u₁]; linarith⟩
    w₁ ⟨by dsimp [w₁]; linarith,
      lt_min (by dsimp [w₁]; linarith [hz₂_oo.2]) (by dsimp [w₁]; linarith)⟩
  have hsign₂ : q_j j w₂ * q_j j v₂ < 0 := hmul_z₂ w₂
    ⟨max_lt (by dsimp [w₂]; linarith [hz₁_oo.1]) (by dsimp [w₂]; linarith), by dsimp [w₂]; linarith⟩
    v₂ ⟨by dsimp [v₂]; linarith,
      lt_min (by dsimp [v₂]; linarith [hv_Icc.2]) (by dsimp [v₂]; linarith)⟩
  have hno_root : ∀ w ∈ Set.Icc u v, w ≠ z₁ → w ≠ z₂ → q_j j w ≠ 0 := fun w hw h1 h2 hqw ↦ by
    rcases hS_n_outside w (hno_extra_zero w ⟨hu_Icc.1.trans hw.1, hw.2.trans hv_Icc.2⟩ hqw) hw with
      rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  have hu_u₁ : 0 < q_j j u * q_j j u₁ := pos_mul_of_continuousOn_ne_zero hq_j_cont hu_Icc.1
    (by dsimp [u₁]; linarith) (by dsimp [u₁]; linarith [hv_Icc.2]) fun w hw ↦
      hno_root w ⟨hw.1, hw.2.trans (by dsimp [u₁]; linarith)⟩
        (by dsimp [u₁] at hw; linarith [hw.2]) (by dsimp [u₁] at hw; linarith [hw.2])
  have hw₁_Ioo : w₁ ∈ Set.Ioo z₁ z₂ := by dsimp [w₁]; exact ⟨by linarith, by linarith⟩
  have hw₂_Ioo : w₂ ∈ Set.Ioo z₁ z₂ := by dsimp [w₂]; exact ⟨by linarith, by linarith⟩
  have hw₁_w₂ : 0 < q_j j w₁ * q_j j w₂ := pos_mul_uIcc_of_continuousOn_ne_zero hq_j_cont
    ⟨hu_Icc.1.trans (huz₁.trans hw₁_Ioo.1).le, (hw₁_Ioo.2.trans hz₂v).le.trans hv_Icc.2⟩
    ⟨hu_Icc.1.trans (huz₁.trans hw₂_Ioo.1).le, (hw₂_Ioo.2.trans hz₂v).le.trans hv_Icc.2⟩
    fun w hw ↦
      have hw_oo : w ∈ Set.Ioo z₁ z₂ :=
        ⟨(lt_min hw₁_Ioo.1 hw₂_Ioo.1).trans_le hw.1, hw.2.trans_lt (max_lt hw₁_Ioo.2 hw₂_Ioo.2)⟩
      hno_root w ⟨(huz₁.trans hw_oo.1).le, (hw_oo.2.trans hz₂v).le⟩ hw_oo.1.ne' hw_oo.2.ne
  have hv₂_v : 0 < q_j j v₂ * q_j j v := pos_mul_of_continuousOn_ne_zero hq_j_cont
    (by dsimp [v₂]; linarith [hu_Icc.1]) (by dsimp [v₂]; linarith) hv_Icc.2 fun w hw ↦
      hno_root w ⟨(by dsimp [v₂]; linarith : u ≤ v₂).trans hw.1, hw.2⟩
        (by dsimp [v₂] at hw; linarith [hw.1]) (by dsimp [v₂] at hw; linarith [hw.1])
  have hprod_all : 0 < (q_j j u * q_j j u₁) * (-(q_j j u₁ * q_j j w₁)) *
      (q_j j w₁ * q_j j w₂) * (-(q_j j w₂ * q_j j v₂)) * (q_j j v₂ * q_j j v) :=
    mul_pos (mul_pos (mul_pos (mul_pos hu_u₁ (neg_pos.mpr hsign₁)) hw₁_w₂)
      (neg_pos.mpr hsign₂)) hv₂_v
  have hprod_id : (q_j j u * q_j j u₁) * (-(q_j j u₁ * q_j j w₁)) *
      (q_j j w₁ * q_j j w₂) * (-(q_j j w₂ * q_j j v₂)) * (q_j j v₂ * q_j j v) =
      (q_j j u₁ ^ 2 * q_j j w₁ ^ 2 * q_j j w₂ ^ 2 * q_j j v₂ ^ 2) * (q_j j u * q_j j v) := by ring
  rw [hprod_id] at hprod_all
  have huv_pos := pos_of_mul_pos_right hprod_all
    (by positivity : 0 ≤ q_j j u₁ ^ 2 * q_j j w₁ ^ 2 * q_j j w₂ ^ 2 * q_j j v₂ ^ 2)
  linarith

private lemma exists_node_seq_params {a b : ℝ} {k : ℕ} (hk : 0 < k)
    (s_ord : Fin k ↪o ℝ) (hs_oo : ∀ i : Fin k, s_ord i ∈ Set.Ioo a b) :
    ∃ (ε : ℕ → ℝ) (gap₃ : ℝ),
      (∀ n, 0 < ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧ 0 < gap₃ ∧
      (∀ n, ε n < gap₃) ∧
      (∀ n (i : Fin k), s_ord i - ε n ∈ Set.Ioo a b ∧ s_ord i + ε n ∈ Set.Ioo a b) ∧
      (∀ n (i₁ i₂ : Fin k), i₁ < i₂ → s_ord i₁ + ε n < s_ord i₂ - ε n) ∧
      (∀ n (i : Fin k) (p : Fin k × Fin 2), p.1 ≠ i →
        min (min (s_ord i - a) (b - s_ord i)) gap₃ ≤
          |(if p.2 = 0 then s_ord p.1 - ε n else s_ord p.1 + ε n) - s_ord i|) := by
  let gap₁ : ℝ := s_ord ⟨0, hk⟩ - a
  let gap₂ : ℝ := b - s_ord ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let gap₃ : ℝ := if hk2 : 2 ≤ k then
    have hne : Nonempty (Fin (k - 1)) :=
      ⟨⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by omega) hk2)⟩⟩
    (Finset.univ : Finset (Fin (k - 1))).inf' Finset.univ_nonempty
      (fun i ↦ (s_ord ⟨i.val + 1, by omega⟩ - s_ord ⟨i.val, by omega⟩) / 3)
    else 1
  have hgap₁ : 0 < gap₁ := sub_pos.mpr (hs_oo ⟨0, hk⟩).1
  have hgap₂ : 0 < gap₂ := sub_pos.mpr (hs_oo ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).2
  have hgap₃ : 0 < gap₃ := by
    dsimp [gap₃]; split_ifs with hk2
    · have hne : Nonempty (Fin (k - 1)) :=
        ⟨⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by omega) hk2)⟩⟩
      rw [Finset.lt_inf'_iff Finset.univ_nonempty]; intro i _
      exact div_pos (sub_pos.mpr (s_ord.strictMono (by simp))) (by norm_num)
    · exact zero_lt_one
  let gap : ℝ := min (min gap₁ gap₂) gap₃
  have hgap : 0 < gap := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hgap
  let ε : ℕ → ℝ := fun n ↦ 1 / (((n + N₀ : ℕ) : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt_gap : ∀ n, ε n < gap := fun n ↦ by
    dsimp [ε]
    have hle : (((N₀ : ℕ) : ℝ) + 1) ≤ (((n + N₀ : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N₀ n) 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN₀
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 : ε = fun n : ℕ ↦ ((n : ℝ) + ((N₀ : ℝ) + 1))⁻¹ := by
      ext n; dsimp [ε]; push_cast; rw [one_div]; ring_nf
    rw [h1]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hgap₃_diff : ∀ i₁ i₂ : Fin k, i₁ < i₂ → 3 * gap₃ ≤ s_ord i₂ - s_ord i₁ := fun i₁ i₂ hlt ↦ by
    have hk2 : 2 ≤ k := by omega
    have hne : Nonempty (Fin (k - 1)) :=
      ⟨⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by omega) hk2)⟩⟩
    have hg3_eq : gap₃ = (Finset.univ : Finset (Fin (k - 1))).inf' Finset.univ_nonempty
        (fun r ↦ (s_ord ⟨r.val + 1, by omega⟩ - s_ord ⟨r.val, by omega⟩) / 3) := by
      dsimp [gap₃]; split_ifs; rfl
    let idx₁ : Fin (k - 1) := ⟨i₁.val, by omega⟩
    have hstep_le : gap₃ ≤ (s_ord ⟨idx₁.val + 1, by omega⟩ - s_ord ⟨idx₁.val, by omega⟩) / 3 := by
      rw [hg3_eq]; exact Finset.inf'_le _ (Finset.mem_univ idx₁)
    have hsucc_le : s_ord ⟨idx₁.val + 1, by omega⟩ ≤ s_ord i₂ :=
      s_ord.monotone (show (⟨idx₁.val + 1, by omega⟩ : Fin k) ≤ i₂ from hlt)
    have hi1_eq : (⟨idx₁.val, by omega⟩ : Fin k) = i₁ := Fin.ext rfl
    rw [hi1_eq] at hstep_le; linarith
  refine ⟨ε, gap₃, hε_pos, hε_tendsto, hgap₃, fun n ↦ (hε_lt_gap n).trans_le (min_le_right _ _),
    fun n i ↦ ?_, fun n i₁ i₂ hlt ↦ ?_, fun n i ⟨i', s'⟩ hne ↦ ?_⟩
  · have hε_g := hε_lt_gap n
    have hg1 : gap ≤ gap₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hg2 : gap ≤ gap₂ := (min_le_left _ _).trans (min_le_right _ _)
    have h0_le : s_ord ⟨0, hk⟩ ≤ s_ord i := s_ord.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hi_le : s_ord i ≤ s_ord ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
      s_ord.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
    exact ⟨⟨by linarith [hε_pos n], by linarith [(hs_oo i).2, hε_pos n]⟩,
      ⟨by linarith [(hs_oo i).1, hε_pos n], by linarith [hε_pos n]⟩⟩
  · have h3 := hgap₃_diff i₁ i₂ hlt
    have hε3 : ε n < gap₃ := (hε_lt_gap n).trans_le (min_le_right _ _)
    linarith
  · have hε3 : ε n < gap₃ := (hε_lt_gap n).trans_le (min_le_right _ _)
    have hεp := hε_pos n
    have hmin_le : min (min (s_ord i - a) (b - s_ord i)) gap₃ ≤ gap₃ := min_le_right _ _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h3 := hgap₃_diff i' i hlt
      split_ifs <;> · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have h3 := hgap₃_diff i i' hgt
      split_ifs <;> · rw [abs_of_nonneg (by linarith)]; linarith

private lemma baseNode_inj_of_params {k : ℕ} (s_ord : Fin k ↪o ℝ) {ε : ℝ} (hε : 0 < ε)
    (hlt : ∀ i₁ i₂ : Fin k, i₁ < i₂ → s_ord i₁ + ε < s_ord i₂ - ε) :
    Function.Injective (fun p : Fin k × Fin 2 ↦
      if p.2 = 0 then s_ord p.1 - ε else s_ord p.1 + ε) := by
  rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
  rcases lt_trichotomy i₁ i₂ with hij | rfl | hij
  · have h1 : (if s₁ = 0 then s_ord i₁ - ε else s_ord i₁ + ε) ≤ s_ord i₁ + ε := by
      split_ifs <;> linarith
    have h2 : s_ord i₂ - ε ≤ (if s₂ = 0 then s_ord i₂ - ε else s_ord i₂ + ε) := by
      split_ifs <;> linarith
    exfalso; linarith [hlt i₁ i₂ hij]
  · fin_cases s₁ <;> fin_cases s₂ <;> simp_all <;> linarith
  · have h1 : (if s₂ = 0 then s_ord i₂ - ε else s_ord i₂ + ε) ≤ s_ord i₂ + ε := by
      split_ifs <;> linarith
    have h2 : s_ord i₁ - ε ≤ (if s₁ = 0 then s_ord i₁ - ε else s_ord i₁ + ε) := by
      split_ifs <;> linarith
    exfalso; linarith [hlt i₂ i₁ hij]

private lemma extract_limit_coeff {M : ℕ} (hM : 1 ≤ M) {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) {ι : Type} [Fintype ι]
    (hι_card : Fintype.card ι = M - 1) (node : ℕ → ι → ℝ) :
    ∃ (c_seq : ℕ → Fin M → ℝ) (c₀ : Fin M → ℝ) (sub : ℕ → ℕ),
      (∀ n, (∑ m, (c_seq n m) ^ 2) = 1) ∧
      (∀ n idx, (∑ m, c_seq n m * φ m (node n idx)) = 0) ∧
      c₀ ≠ 0 ∧ StrictMono sub ∧
      Filter.Tendsto (c_seq ∘ sub) Filter.atTop (nhds c₀) ∧
      (∀ {x : ℝ}, x ∈ Set.Icc a b → ∀ {x_seq : ℕ → ℝ}, (∀ j, x_seq j ∈ Set.Icc a b) →
        Filter.Tendsto x_seq Filter.atTop (nhds x) →
        (∀ j, (∑ m, c_seq (sub j) m * φ m (x_seq j)) = 0) →
        (∑ m, c₀ m * φ m x) = 0) := by
  have hex_c : ∀ n : ℕ, ∃ c_n : Fin M → ℝ,
      (∑ m : Fin M, (c_n m) ^ 2) = 1 ∧
      ∀ idx : ι, (∑ m : Fin M, c_n m * φ m (node n idx)) = 0 := fun n ↦ by
    obtain ⟨c_n, hssq, hmul⟩ := exists_kernel_unit_norm hM hι_card
      (Matrix.of fun (idx : ι) (m : Fin M) ↦ φ m (node n idx))
    refine ⟨c_n, hssq, fun idx ↦ ?_⟩
    have hi := congrFun hmul idx; simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  choose c_seq hc_ssq hc_zero using hex_c
  have hc_ball : ∀ n : ℕ, c_seq n ∈ Metric.closedBall (0 : Fin M → ℝ) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro m; rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    calc (c_seq n m) ^ 2 ≤ ∑ j : Fin M, (c_seq n j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (c_seq n j)) (Finset.mem_univ m)
      _ = 1 := hc_ssq n
  obtain ⟨c₀, _, sub, hsub_mono, hsub_tendsto⟩ :=
    (isCompact_closedBall (0 : Fin M → ℝ) 1).tendsto_subseq hc_ball
  have hc₀_ssq : (∑ m : Fin M, (c₀ m) ^ 2) = 1 := by
    have hcont : Continuous (fun v : Fin M → ℝ ↦ ∑ m : Fin M, (v m) ^ 2) :=
      continuous_sum Finset.univ (fun m (v : Fin M → ℝ) ↦ (v m) ^ 2)
        fun m _ ↦ (continuous_apply m).pow 2
    have htend : Filter.Tendsto (fun j ↦ ∑ m : Fin M, (c_seq (sub j) m) ^ 2)
        Filter.atTop (nhds (∑ m : Fin M, (c₀ m) ^ 2)) :=
      hcont.continuousAt.tendsto.comp hsub_tendsto
    simp_rw [hc_ssq] at htend; exact (tendsto_const_nhds_iff.mp htend).symm
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by simp [h] at hc₀_ssq
  refine ⟨c_seq, c₀, sub, hc_ssq, hc_zero, hc₀_ne, hsub_mono, hsub_tendsto, ?_⟩
  intro x hx x_seq hx_mem hx_tend hx_zero
  have htend : Filter.Tendsto
      (fun j ↦ ∑ m : Fin M, c_seq (sub j) m * φ m (x_seq j))
      Filter.atTop (nhds (∑ m : Fin M, c₀ m * φ m x)) := by
    refine tendsto_sum Finset.univ (fun m j ↦ c_seq (sub j) m * φ m (x_seq j)) Filter.atTop
      (fun m ↦ c₀ m * φ m x) fun m _ ↦
        ((continuous_apply m).continuousAt.tendsto.comp hsub_tendsto).mul
          ((hφ.1 m x hx).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hx_tend, Eventually.of_forall hx_mem⟩))
  simp_rw [hx_zero] at htend; exact (tendsto_const_nhds_iff.mp htend).symm

private lemma sign_flip_nonneg_of_exhaust {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    (S Z₀ : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Set.Ioo a b) (hS_sub : S ⊆ Z₀)
    (hZ₀_sub : ∀ z ∈ Z₀, z ∈ S ∨ z = a)
    (hcard_eq : (if a ∈ Z₀ then 1 else 0) + 2 * S.card = M - 1)
    (c₀ : Fin M → ℝ) (hc₀_ne : c₀ ≠ 0)
    (hvan : ∀ z ∈ Z₀, (∑ m, c₀ m * φ m z) = 0)
    (hnot_nodal : ∀ s ∈ S, ¬ NodalZero (fun t ↦ ∑ m, c₀ m * φ m t) a b s) :
    ∃ c : Fin M → ℝ,
      (∀ x ∈ Set.Icc a b, 0 ≤ ∑ m, c m * φ m x) ∧
        ∀ x ∈ Set.Icc a b, ((∑ m, c m * φ m x) = 0 ↔ x ∈ Z₀) := by
  classical
  let P₀ : Finset ℝ := if a ∈ Z₀ then {a} else ∅
  have hP₀U : P₀ ∪ S = Z₀ := by
    ext x; dsimp [P₀]; split_ifs with ha
    · constructor
      · rintro hx; rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [Finset.mem_singleton.mp hx1]; exact ha
        · exact hS_sub hx2
      · intro hx; rcases hZ₀_sub x hx with hxS | hxa
        · exact Finset.mem_union_right {a} hxS
        · rw [hxa]; exact Finset.mem_union_left S (Finset.mem_singleton_self a)
    · simp only [Finset.empty_union]
      exact ⟨fun hx ↦ hS_sub hx, fun hx ↦ (hZ₀_sub x hx).resolve_right (fun h ↦ ha (h ▸ hx))⟩
  have hP₀_card : P₀.card = if a ∈ Z₀ then 1 else 0 := by dsimp [P₀]; split_ifs <;> simp
  have hzero_iff : ∀ x ∈ Set.Icc a b, (∑ m, c₀ m * φ m x) = 0 ↔ x ∈ Z₀ := fun x hx ↦
    ⟨fun hqx ↦ hP₀U ▸ zeros_exhaust_of_nodal_partition hφ hab hc₀_ne P₀ S
      (fun p hp ↦ by
        dsimp [P₀] at hp; split_ifs at hp with ha
        · rw [Finset.mem_singleton.mp hp]
          exact ⟨Set.left_mem_Icc.mpr hab.le, hvan a ha, Or.inl rfl⟩
        · exact (Finset.notMem_empty p hp).elim)
      (fun s hs ↦ ⟨hS s hs, hvan s (hS_sub hs), hnot_nodal s hs⟩)
      (by rw [hP₀_card]; exact hcard_eq) x hx hqx,
    fun hxZ ↦ hvan x hxZ⟩
  let q : ℝ → ℝ := fun x ↦ ∑ m, c₀ m * φ m x
  have hq_cont : ContinuousOn q (Set.Icc a b) :=
    continuousOn_sum Finset.univ (fun m x ↦ c₀ m * φ m x) (Set.Icc a b)
      fun m _ ↦ continuousOn_const.mul (hφ.1 m)
  rcases const_sign_off_nonNodal_zeros hq_cont S Z₀ hS hS_sub hZ₀_sub hzero_iff hnot_nodal
      with hnonneg | hnonpos
  · exact ⟨c₀, hnonneg, hzero_iff⟩
  · refine ⟨-c₀, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hnonpos x hx
      have h2 : (∑ m, (-c₀) m * φ m x) = -q x := by simp [q, neg_mul, Finset.sum_neg_distrib]
      linarith
    · have h2 : (∑ m, (-c₀) m * φ m x) = -q x := by simp [q, neg_mul, Finset.sum_neg_distrib]
      rw [h2, neg_eq_zero]; exact hzero_iff x hx

private lemma exists_nonneg_even_aux {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Set.Ioo a b)
    (hM : 1 ≤ M) (hcard : 2 * S.card = M - 1) :
    ∃ c : Fin M → ℝ,
      (∀ x ∈ Set.Icc a b, 0 ≤ ∑ m, c m * φ m x) ∧
        ∀ x ∈ Set.Icc a b, ((∑ m, c m * φ m x) = 0 ↔ x ∈ S) := by
  classical
  have ha_not_S : a ∉ S := fun ha ↦ (hS a ha).1.ne rfl
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · have hM1 : M = 1 := by simp at hcard; omega
    let c₀ : Fin M → ℝ := fun _ ↦ 1
    have hc₀ : c₀ ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [c₀] at this
    exact sign_flip_nonneg_of_exhaust hφ hab ∅ ∅ (fun s hs ↦ by simp at hs) Subset.rfl
      (fun z hz ↦ by simp at hz) (by simp [hM1]) c₀ hc₀ (fun z hz ↦ by simp at hz)
      (fun s hs ↦ by simp at hs)
  · set k : ℕ := S.card
    have hk_pos : 0 < k := Finset.card_pos.mpr hS_ne
    let s_ord : Fin k ↪o ℝ := S.orderEmbOfFin rfl
    have hs_oo : ∀ i : Fin k, s_ord i ∈ Set.Ioo a b := fun i ↦
      hS (s_ord i) (Finset.orderEmbOfFin_mem S rfl i)
    obtain ⟨ε, gap₃, hε_pos, hε_tendsto, hgap₃, _, hnode_oo, hnode_lt, hnode_out⟩ :=
      exists_node_seq_params hk_pos s_ord hs_oo
    let node : ℕ → Fin k × Fin 2 → ℝ := fun n p ↦
      if p.2 = 0 then s_ord p.1 - ε n else s_ord p.1 + ε n
    have hnode_Icc : ∀ n p, node n p ∈ Set.Icc a b := fun n ⟨i, side⟩ ↦ by
      dsimp [node]; split_ifs
      · exact Set.Ioo_subset_Icc_self (hnode_oo n i).1
      · exact Set.Ioo_subset_Icc_self (hnode_oo n i).2
    have hnode_inj : ∀ n, Function.Injective (node n) := fun n ↦
      baseNode_inj_of_params s_ord (hε_pos n) (hnode_lt n)
    have hcard_prod : Fintype.card (Fin k × Fin 2) = M - 1 := by simp [k]; omega
    obtain ⟨c_seq, c₀, sub, hc_ssq, hc_zero, hc₀_ne, hsub_mono, hsub_tendsto, hlim⟩ :=
      extract_limit_coeff hM hφ hcard_prod node
    have hS_van : ∀ s ∈ S, (∑ m, c₀ m * φ m s) = 0 := fun s hs ↦ by
      obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨s, hs⟩
      have his : s_ord i = s := congrArg Subtype.val hi; rw [← his]
      refine hlim (Set.Ioo_subset_Icc_self (hs_oo i))
        (fun j ↦ hnode_Icc (sub j) (i, 0)) ?_ (fun j ↦ hc_zero (sub j) (i, 0))
      have heq : (fun j ↦ node (sub j) (i, 0)) = fun j ↦ s_ord i - ε (sub j) := by
        ext j; simp [node]
      rw [heq]
      simpa using (tendsto_const_nhds (x := s_ord i)).sub (hε_tendsto.comp hsub_mono.tendsto_atTop)
    have hnot_nodal : ∀ s ∈ S, ¬ NodalZero (fun t ↦ ∑ m, c₀ m * φ m t) a b s := fun s hs ↦ by
      obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨s, hs⟩
      have his : s_ord i = s := congrArg Subtype.val hi; rw [← his]
      refine limit_nonNodal_of_node_seq hφ hab s_ord hs_oo ε hε_pos hε_tendsto gap₃ hgap₃
        hcard_prod node hnode_Icc hnode_inj
        (fun n i' ↦ ⟨(i', 0), by simp [node]⟩) (fun n i' ↦ ⟨(i', 1), by simp [node]⟩)
        (fun n i' ⟨j', s'⟩ h1 h2 ↦ hnode_out n i' ⟨j', s'⟩ (by
          rintro rfl; fin_cases s' <;> [exact h1 (by simp [node]); exact h2 (by simp [node])]))
        c_seq hc_ssq hc_zero c₀ hc₀_ne sub hsub_mono hsub_tendsto i
    exact sign_flip_nonneg_of_exhaust hφ hab S S hS Subset.rfl (fun z hz ↦ Or.inl hz)
      (by simp only [ha_not_S, ↓reduceIte, zero_add]; exact hcard) c₀ hc₀_ne hS_van hnot_nodal

private lemma exists_nonneg_odd_aux {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Set.Ioo a b)
    (hM : 1 ≤ M) (hcard : 1 + 2 * S.card = M - 1) :
    ∃ c : Fin M → ℝ,
      (∀ x ∈ Set.Icc a b, 0 ≤ ∑ m, c m * φ m x) ∧
        ∀ x ∈ Set.Icc a b, ((∑ m, c m * φ m x) = 0 ↔ x ∈ insert a S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · have hM2 : M = 2 := by simp at hcard; omega
    obtain ⟨c₀, hssq, hmul⟩ := exists_kernel_unit_norm hM
      (by simp [hM2] : Fintype.card Unit = M - 1)
      (Matrix.of fun (_ : Unit) (m : Fin M) ↦ φ m a)
    have hc₀ : c₀ ≠ 0 := fun h ↦ by simp [h] at hssq
    have ha_zero : (∑ m : Fin M, c₀ m * φ m a) = 0 := by
      have h0 := congrFun hmul (); simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
    simpa using sign_flip_nonneg_of_exhaust hφ hab ∅ {a} (fun s hs ↦ by simp at hs)
      (Finset.empty_subset _) (fun z hz ↦ Or.inr (Finset.mem_singleton.mp hz))
      (by simp [hM2]) c₀ hc₀ (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact ha_zero)
      (fun s hs ↦ by simp at hs)
  · set k : ℕ := S.card
    have hk_pos : 0 < k := Finset.card_pos.mpr hS_ne
    let s_ord : Fin k ↪o ℝ := S.orderEmbOfFin rfl
    have hs_oo : ∀ i : Fin k, s_ord i ∈ Set.Ioo a b := fun i ↦
      hS (s_ord i) (Finset.orderEmbOfFin_mem S rfl i)
    obtain ⟨ε, gap₃, hε_pos, hε_tendsto, hgap₃, _, hnode_oo, hnode_lt, hnode_out⟩ :=
      exists_node_seq_params hk_pos s_ord hs_oo
    let baseNode : ℕ → Fin k × Fin 2 → ℝ := fun n p ↦
      if p.2 = 0 then s_ord p.1 - ε n else s_ord p.1 + ε n
    let node : ℕ → Option (Fin k × Fin 2) → ℝ := fun n ↦ Option.elim' a (baseNode n)
    have hnode_Icc : ∀ n idx, node n idx ∈ Set.Icc a b := fun n idx ↦ by
      rcases idx with _ | ⟨i, side⟩
      · exact Set.left_mem_Icc.mpr hab.le
      · dsimp [node, baseNode]; split_ifs
        · exact Set.Ioo_subset_Icc_self (hnode_oo n i).1
        · exact Set.Ioo_subset_Icc_self (hnode_oo n i).2
    have hnode_inj : ∀ n, Function.Injective (node n) := fun n idx₁ idx₂ heq ↦ by
      rcases idx₁ with _ | ⟨i₁, s₁⟩ <;> rcases idx₂ with _ | ⟨i₂, s₂⟩
      · rfl
      · have h1 : a < baseNode n (i₂, s₂) := by
          dsimp [baseNode]; split_ifs <;> [exact (hnode_oo n i₂).1.1; exact (hnode_oo n i₂).2.1]
        change a = baseNode n (i₂, s₂) at heq; exfalso; linarith
      · have h1 : a < baseNode n (i₁, s₁) := by
          dsimp [baseNode]; split_ifs <;> [exact (hnode_oo n i₁).1.1; exact (hnode_oo n i₁).2.1]
        change baseNode n (i₁, s₁) = a at heq; exfalso; linarith
      · exact congrArg some (baseNode_inj_of_params s_ord (hε_pos n) (hnode_lt n) heq)
    have hcard_opt : Fintype.card (Option (Fin k × Fin 2)) = M - 1 := by simp [k]; omega
    obtain ⟨c_seq, c₀, sub, hc_ssq, hc_zero, hc₀_ne, hsub_mono, hsub_tendsto, hlim⟩ :=
      extract_limit_coeff hM hφ hcard_opt node
    have hS_van : ∀ s ∈ S, (∑ m, c₀ m * φ m s) = 0 := fun s hs ↦ by
      obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨s, hs⟩
      have his : s_ord i = s := congrArg Subtype.val hi; rw [← his]
      refine hlim (Set.Ioo_subset_Icc_self (hs_oo i))
        (fun j ↦ hnode_Icc (sub j) (some (i, 0))) ?_ (fun j ↦ hc_zero (sub j) (some (i, 0)))
      have heq : (fun j ↦ node (sub j) (some (i, 0))) = fun j ↦ s_ord i - ε (sub j) := by
        ext j; simp [node, baseNode]
      rw [heq]
      simpa using (tendsto_const_nhds (x := s_ord i)).sub (hε_tendsto.comp hsub_mono.tendsto_atTop)
    have ha_van : (∑ m, c₀ m * φ m a) = 0 :=
      hlim (Set.left_mem_Icc.mpr hab.le) (fun j ↦ hnode_Icc (sub j) none)
        tendsto_const_nhds (fun j ↦ hc_zero (sub j) none)
    have hnot_nodal : ∀ s ∈ S, ¬ NodalZero (fun t ↦ ∑ m, c₀ m * φ m t) a b s := fun s hs ↦ by
      obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨s, hs⟩
      have his : s_ord i = s := congrArg Subtype.val hi; rw [← his]
      refine limit_nonNodal_of_node_seq hφ hab s_ord hs_oo ε hε_pos hε_tendsto gap₃ hgap₃
        hcard_opt node hnode_Icc hnode_inj
        (fun n i' ↦ ⟨some (i', 0), by simp [node, baseNode]⟩)
        (fun n i' ↦ ⟨some (i', 1), by simp [node, baseNode]⟩)
        (fun n i' idx h1 h2 ↦ by
          rcases idx with _ | ⟨j', s'⟩
          · change min (min (s_ord i' - a) (b - s_ord i')) gap₃ ≤ |a - s_ord i'|
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hs_oo i').1)]
            exact (min_le_left _ _).trans (min_le_left _ _)
          · exact hnode_out n i' ⟨j', s'⟩ (by
              rintro rfl; fin_cases s' <;>
                [exact h1 (by simp [node, baseNode]); exact h2 (by simp [node, baseNode])]))
        c_seq hc_ssq hc_zero c₀ hc₀_ne sub hsub_mono hsub_tendsto i
    exact sign_flip_nonneg_of_exhaust hφ hab S (insert a S) hS (Finset.subset_insert a S)
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact Or.inr rfl
        · exact Or.inl hzS)
      (by simp only [Finset.mem_insert, true_or, ↓reduceIte]; exact hcard) c₀ hc₀_ne
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact ha_van
        · exact hS_van z hzS)
      hnot_nodal

/-- **Karlin–Studden nonnegativity and prescribed zero-set theorem**: for a continuous `T`-system
`φ` of order `M` on `Set.Icc a b` (`a < b`) and any finite set `T' ⊆ Set.Ioo a b` satisfying
`2 * T'.card + 1 ≤ M`, there exists `c : Fin M → ℝ` such that `q := fun x ↦ ∑ m, c m * φ m x` is
nonnegative on `Set.Icc a b` and vanishes on `Set.Icc a b` if and only if `x ∈ T'`. -/
theorem IsTchebychevSystemOn.exists_nonneg_eq_zero_iff_mem_Icc
    {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    (T' : Finset ℝ) (hT' : ∀ t ∈ T', t ∈ Set.Ioo a b) (hM : 2 * T'.card + 1 ≤ M) :
    ∃ c : Fin M → ℝ,
      (∀ x ∈ Set.Icc a b, 0 ≤ ∑ m, c m * φ m x) ∧
        ∀ x ∈ Set.Icc a b, ((∑ m, c m * φ m x) = 0 ↔ x ∈ T') := by
  classical
  have hM_pos : 1 ≤ M := by omega
  let rem : ℕ := M - 1 - 2 * T'.card; let m : ℕ := rem / 2; let r : ℕ := rem % 2
  have hrem_eq : 2 * (T'.card + m) + r = M - 1 := by omega
  have hr_cases : r = 0 ∨ r = 1 := by omega
  obtain ⟨Z, hZ_sub, hZ_card⟩ :=
    ((Set.Ioo_infinite hab).sdiff T'.finite_toSet).exists_subset_card_eq m
  obtain ⟨W, hW_sub, hW_card⟩ :=
    ((Set.Ioo_infinite hab).sdiff (T' ∪ Z).finite_toSet).exists_subset_card_eq m
  have hTZ_disj : Disjoint T' Z := Finset.disjoint_left.mpr fun x hxT hxZ ↦ (hZ_sub hxZ).2 hxT
  have hTW_disj : Disjoint T' W := Finset.disjoint_left.mpr fun x hxT hxW ↦
    (hW_sub hxW).2 (Finset.mem_union_left Z hxT)
  have hZW_disj : Disjoint Z W := Finset.disjoint_left.mpr fun x hxZ hxW ↦
    (hW_sub hxW).2 (Finset.mem_union_right T' hxZ)
  have hTZ_Ioo : ∀ x ∈ T' ∪ Z, x ∈ Set.Ioo a b := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxT | hxZ
    · exact hT' x hxT
    · exact (hZ_sub hxZ).1
  have hTW_Ioo : ∀ x ∈ T' ∪ W, x ∈ Set.Ioo a b := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxT | hxW
    · exact hT' x hxT
    · exact (hW_sub hxW).1
  have hTZ_card : (T' ∪ Z).card = T'.card + m := by
    rw [Finset.card_union_of_disjoint hTZ_disj, hZ_card]
  have hTW_card : (T' ∪ W).card = T'.card + m := by
    rw [Finset.card_union_of_disjoint hTW_disj, hW_card]
  rcases hr_cases with hr0 | hr1
  · obtain ⟨c₁, hc₁_pos, hc₁_zero⟩ := exists_nonneg_even_aux hφ hab (T' ∪ Z) hTZ_Ioo
      hM_pos (by rw [hTZ_card]; omega)
    obtain ⟨c₂, hc₂_pos, hc₂_zero⟩ := exists_nonneg_even_aux hφ hab (T' ∪ W) hTW_Ioo
      hM_pos (by rw [hTW_card]; omega)
    refine ⟨fun k ↦ c₁ k + c₂ k, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hsum : (∑ k : Fin M, (c₁ k + c₂ k) * φ k x) =
          (∑ k : Fin M, c₁ k * φ k x) + (∑ k : Fin M, c₂ k * φ k x) := by
        simp [add_mul, Finset.sum_add_distrib]
      rw [hsum]; exact add_nonneg (hc₁_pos x hx) (hc₂_pos x hx)
    · have hsum : (∑ k : Fin M, (c₁ k + c₂ k) * φ k x) =
          (∑ k : Fin M, c₁ k * φ k x) + (∑ k : Fin M, c₂ k * φ k x) := by
        simp [add_mul, Finset.sum_add_distrib]
      rw [hsum, add_eq_zero_iff_of_nonneg (hc₁_pos x hx) (hc₂_pos x hx),
        hc₁_zero x hx, hc₂_zero x hx]
      simp only [Finset.mem_union]
      constructor
      · rintro ⟨hxT | hxZ, hxT' | hxW⟩
        · exact hxT
        · exact hxT
        · exact hxT'
        · exact (Finset.disjoint_left.mp hZW_disj hxZ hxW).elim
      · intro hxT; exact ⟨Or.inl hxT, Or.inl hxT⟩
  · obtain ⟨c₁, hc₁_pos, hc₁_zero⟩ := exists_nonneg_odd_aux hφ hab (T' ∪ Z) hTZ_Ioo
      hM_pos (by rw [hTZ_card]; omega)
    let φ_rev : Fin M → ℝ → ℝ := fun k x ↦ φ k (a + b - x)
    have hφ_rev : IsTchebychevSystemOn φ_rev (Set.Icc a b) := by
      refine isTchebychevSystemOn_iff.mpr ⟨fun k ↦ (hφ.1 k).comp
        (continuous_const.sub continuous_id).continuousOn
        fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩, fun t ht hts ↦ ?_⟩
      let t_rev : Fin M → ℝ := fun j ↦ a + b - t (Fin.revPerm j)
      have ht_rev_mono : StrictMono t_rev := fun j₁ j₂ hj ↦
        sub_lt_sub_left (ht (Fin.rev_lt_rev.mpr hj)) (a + b)
      have ht_rev_mem : ∀ k, t_rev k ∈ Set.Icc a b := fun k ↦
        ⟨by linarith [(hts (Fin.revPerm k)).2], by linarith [(hts (Fin.revPerm k)).1]⟩
      have hmat : (Matrix.of fun j k ↦ φ_rev k (t j)) =
          (Matrix.of fun j k ↦ φ k (t_rev j)).submatrix Fin.revPerm id := by
        ext j k; simp [φ_rev, t_rev]
      rw [hmat, Matrix.det_permute Fin.revPerm (Matrix.of fun j k ↦ φ k (t_rev j))]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
        ((isTchebychevSystemOn_iff.mp hφ).2 t_rev ht_rev_mono ht_rev_mem)
    let S₂ : Finset ℝ := (T' ∪ W).image (fun x ↦ a + b - x)
    have hS₂_Ioo : ∀ y ∈ S₂, y ∈ Set.Ioo a b := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx_oo := hTW_Ioo x hx; exact ⟨by linarith [hx_oo.2], by linarith [hx_oo.1]⟩
    have hS₂_card : S₂.card = T'.card + m := by
      dsimp [S₂]; rw [Finset.card_image_iff.mpr fun x _ y _ h ↦ sub_right_injective h, hTW_card]
    obtain ⟨c₂, hc₂_pos, hc₂_zero⟩ := exists_nonneg_odd_aux hφ_rev hab S₂ hS₂_Ioo
      hM_pos (by rw [hS₂_card]; omega)
    have hq₂_eq : ∀ x, (∑ k : Fin M, c₂ k * φ k x) = ∑ k : Fin M, c₂ k * φ_rev k (a + b - x) :=
      fun x ↦ Finset.sum_congr rfl fun k _ ↦ by simp [φ_rev]
    refine ⟨fun k ↦ c₁ k + c₂ k, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hsum : (∑ k : Fin M, (c₁ k + c₂ k) * φ k x) =
          (∑ k : Fin M, c₁ k * φ k x) + (∑ k : Fin M, c₂ k * φ k x) := by
        simp [add_mul, Finset.sum_add_distrib]
      have hx_rev : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hsum, hq₂_eq x]; exact add_nonneg (hc₁_pos x hx) (hc₂_pos (a + b - x) hx_rev)
    · have hsum : (∑ k : Fin M, (c₁ k + c₂ k) * φ k x) =
          (∑ k : Fin M, c₁ k * φ k x) + (∑ k : Fin M, c₂ k * φ k x) := by
        simp [add_mul, Finset.sum_add_distrib]
      have hx_rev : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hsum, hq₂_eq x, add_eq_zero_iff_of_nonneg (hc₁_pos x hx) (hc₂_pos (a + b - x) hx_rev),
        hc₁_zero x hx, hc₂_zero (a + b - x) hx_rev]
      simp only [Finset.mem_insert, Finset.mem_union, S₂, Finset.mem_image]
      constructor
      · rintro ⟨hL, hR⟩
        rcases hL with rfl | hxT | hxZ
        · rcases hR with habx | ⟨y, hyTW, hy_eq⟩
          · linarith
          · have hy_oo := hTW_Ioo y (Finset.mem_union.mpr hyTW); linarith [hy_oo.1]
        · exact hxT
        · rcases hR with habx | ⟨y, hyTW, hy_eq⟩
          · have hxb : x = b := by linarith
            rw [hxb] at hxZ
            exact absurd (hTZ_Ioo b (Finset.mem_union_right T' hxZ)).2 (lt_irrefl b)
          · have hy_eq' : x = y := by linarith
            subst hy_eq'
            rcases hyTW with hxT | hxW
            · exact hxT
            · exact (Finset.disjoint_left.mp hZW_disj hxZ hxW).elim
      · intro hxT
        exact ⟨Or.inr (Or.inl hxT), Or.inr ⟨x, Or.inl hxT, rfl⟩⟩

/-- Necessity of the open-interior hypothesis `T' ⊆ Set.Ioo a b` in Karlin–Studden's
nonnegativity theorem: on `Set.Icc 0 1` with `M = 3`, `(1, x^2 * (1 - x^2), x^2 - 3 / 4 * x)` is
a positively oriented continuous `T`-system, yet for the boundary singleton `T' = {0}`
(`2 * T'.card + 1 = 3 = M`), every nonnegative combination vanishing at `0` also vanishes at `1`. -/
theorem not_exists_nonneg_eq_zero_iff_mem_Icc_boundary :
    ∃ φ : Fin 3 → ℝ → ℝ, IsPosTchebychevSystemOn φ (Set.Icc 0 1) ∧
      ¬ ∃ c : Fin 3 → ℝ,
        (∀ x ∈ Set.Icc 0 1, 0 ≤ ∑ m, c m * φ m x) ∧
          ∀ x ∈ Set.Icc 0 1, ((∑ m, c m * φ m x) = 0 ↔ x ∈ ({0} : Finset ℝ)) := by
  let φ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x ^ 2 * (1 - x ^ 2), fun x ↦ x ^ 2 - 3 / 4 * x]
  refine ⟨φ, ⟨fun m ↦ by fin_cases m <;> dsimp [φ] <;> fun_prop, fun t ht hts ↦ ?_⟩, ?_⟩
  · set x₀ := t 0; set x₁ := t 1; set x₂ := t 2
    have h01 : x₀ < x₁ := ht (by decide)
    have h02 : x₀ < x₂ := ht (by decide)
    have h12 : x₁ < x₂ := ht (by decide)
    set z := x₀; set w := x₁ - x₀; set v := x₂ - x₁; set u := 1 - x₂
    have hz : 0 ≤ z := (hts 0).1; have hw : 0 < w := sub_pos.mpr h01
    have hv : 0 < v := sub_pos.mpr h12; have hu : 0 ≤ u := sub_nonneg.mpr (hts 2).2
    have hdet : (Matrix.of fun j m ↦ φ m (t j)).det =
        (x₁ - x₀) * (x₂ - x₀) * (x₂ - x₁) *
          (9 / 4 * z * ((z - u / 2) ^ 2 + 3 / 4 * u ^ 2) +
           3 / 2 * w * ((z - u / 2) ^ 2 + 3 / 4 * u ^ 2) +
           2 * z ^ 3 + 25 / 4 * z ^ 2 * w + 11 / 4 * z ^ 2 * v + 4 * z * w ^ 2 +
           13 / 4 * z * w * v + 1 / 2 * z * v ^ 2 + 3 / 2 * z * v * u +
           1 / 2 * w ^ 3 + 3 / 4 * w ^ 2 * v + 1 / 4 * w * v ^ 2 +
           9 / 4 * w * v * u + 3 / 4 * w * u ^ 2 + 3 / 2 * v ^ 2 * u +
           9 / 4 * v * u ^ 2 + 3 / 4 * u ^ 3) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, φ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        z, w, v, u]
      ring
    rw [discreteWronskian_apply, hdet]
    have hpoly : 0 < 9 / 4 * z * ((z - u / 2) ^ 2 + 3 / 4 * u ^ 2) +
        3 / 2 * w * ((z - u / 2) ^ 2 + 3 / 4 * u ^ 2) +
        2 * z ^ 3 + 25 / 4 * z ^ 2 * w + 11 / 4 * z ^ 2 * v + 4 * z * w ^ 2 +
        13 / 4 * z * w * v + 1 / 2 * z * v ^ 2 + 3 / 2 * z * v * u +
        1 / 2 * w ^ 3 + 3 / 4 * w ^ 2 * v + 1 / 4 * w * v ^ 2 +
        9 / 4 * w * v * u + 3 / 4 * w * u ^ 2 + 3 / 2 * v ^ 2 * u +
        9 / 4 * v * u ^ 2 + 3 / 4 * u ^ 3 := by positivity
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h01) (sub_pos.mpr h02)) (sub_pos.mpr h12)) hpoly
  · rintro ⟨c, hc_nonneg, hc_zero⟩
    have hsum : ∀ x : ℝ, (∑ m : Fin 3, c m * φ m x) =
        c 0 + c 1 * (x ^ 2 * (1 - x ^ 2)) + c 2 * (x ^ 2 - 3 / 4 * x) := fun x ↦ by
      simp [Fin.sum_univ_three, φ]
    have hc0 : c 0 = 0 := by
      have h0 := (hc_zero 0 ⟨le_rfl, zero_le_one⟩).mpr (Finset.mem_singleton_self 0)
      simpa [hsum 0] using h0
    have hc2_nonneg : 0 ≤ c 2 := by
      have h1 := hc_nonneg 1 ⟨zero_le_one, le_rfl⟩
      rw [hsum 1, hc0] at h1; linarith
    have hc2_nonpos : c 2 ≤ 0 := by
      by_contra hpos; push Not at hpos
      let x : ℝ := min (1 / 2) (c 2 / (2 * (|c 1| + |c 2| + 1)))
      have hx_pos : 0 < x := by positivity
      have hx_le1 : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hqx := hc_nonneg x ⟨hx_pos.le, hx_le1⟩
      rw [hsum x, hc0, zero_add] at hqx
      have hx_le2 : x ≤ c 2 / (2 * (|c 1| + |c 2| + 1)) := min_le_right _ _
      have h1 : c 1 * (x ^ 2 * (1 - x ^ 2)) ≤ |c 1| * x ^ 2 := by
        have hnn : 0 ≤ x ^ 2 * (1 - x ^ 2) := mul_nonneg (sq_nonneg x) (by nlinarith)
        calc c 1 * (x ^ 2 * (1 - x ^ 2))
            ≤ |c 1| * (x ^ 2 * (1 - x ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) hnn
          _ ≤ |c 1| * (x ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg x))
              (abs_nonneg _)
          _ = |c 1| * x ^ 2 := by ring
      have h2 : (|c 1| + |c 2| + 1) * x ≤ c 2 / 2 := by
        rw [le_div_iff₀ (by positivity)] at hx_le2; linarith
      have h3 : (|c 1| + |c 2| + 1) * x ^ 2 ≤ c 2 / 2 * x := by
        calc (|c 1| + |c 2| + 1) * x ^ 2 = ((|c 1| + |c 2| + 1) * x) * x := by ring
          _ ≤ (c 2 / 2) * x := mul_le_mul_of_nonneg_right h2 hx_pos.le
      have h4 : c 2 * x ^ 2 ≤ |c 2| * x ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg x)
      have h5 : 0 ≤ x ^ 2 := sq_nonneg x
      have h6 : 0 < c 2 * x := mul_pos hpos hx_pos
      have h7 : (|c 1| + |c 2| + 1) * x ^ 2 = |c 1| * x ^ 2 + |c 2| * x ^ 2 + x ^ 2 := by ring
      linarith
    have hc2 : c 2 = 0 := le_antisymm hc2_nonpos hc2_nonneg
    have hq1 : (∑ m : Fin 3, c m * φ m 1) = 0 := by rw [hsum 1, hc0, hc2]; ring
    have h1_mem := (hc_zero 1 ⟨zero_le_one, le_rfl⟩).mp hq1
    norm_num at h1_mem

end Real
