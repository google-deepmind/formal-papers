/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.Continuity

import Mathlib.Analysis.Convex.Slope
import TauCeti.Topology.Instances.EReal

/-!
# Topological Comparison and Widening/Shortening Perturbation Lemmas

This module develops the topological supremum comparison lemmas and the pairwise
widening and shortening inequalities for periodic sum of translates kernels.

## Main declarations

* **Topological comparison lemmas**:
  `SumOfTranslates.iSup_add_lt_iSup_add_of_upperSemicontinuous`,
  `SumOfTranslates.iSup_add_lt_iSup_add_of_continuousOn`.
* **Widening and shortening perturbation lemmas**:
  `SumOfTranslates.widening_add_le_of_le`, `SumOfTranslates.widening_add_lt_of_le`,
  `SumOfTranslates.widening_add_le`, `SumOfTranslates.widening_add_lt`,
  `SumOfTranslates.shortening_add_ge`, `SumOfTranslates.shortening_add_gt`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology

namespace SumOfTranslates

/-! ### Shared EReal sum and topological comparison lemmas -/

/-- Strict monotonicity of nonempty finite `EReal` sums. -/
public theorem ereal_sum_lt_sum_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → EReal} (hfg : ∀ x ∈ s, f x < g x) : ∑ x ∈ s, f x < ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp at hs
  | @insert a u ha ih =>
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simpa using hfg a (Finset.mem_insert_self a ∅)
    · rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact EReal.add_lt_add (hfg a (Finset.mem_insert_self a u))
        (ih hu fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx))

/-- A finite weighted sum of periodic kernel translates never takes the value `⊤`. -/
public theorem sum_ne_top_coe_mul_K {n : ℕ} {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) (s : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    (∑ l ∈ s, (ν l : EReal) * K (t - x l)) ≠ ⊤ := by
  induction s using Finset.induction with
  | empty => simp
  | @insert b v hb ih =>
    rw [Finset.sum_insert hb]
    have hmul : (ν b : EReal) * K (t - x b) ≠ ⊤ := (EReal.mul_ne_top _ _).mpr
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (EReal.coe_nonneg.mpr (hν b).le),
       Or.inl (EReal.coe_ne_top _), Or.inr (hK.ne_top _)⟩
    exact EReal.add_ne_top hmul ih

/-- A finite weighted sum of periodic kernel translates is extended continuous in `t`. -/
public theorem continuous_pureSum_subset {n : ℕ} {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) (s : Finset (Fin n)) (x : Fin n → ℝ) :
    Continuous (fun t ↦ ∑ l ∈ s, (ν l : EReal) * K (t - x l)) := by
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a u ha ih =>
    have ha_cont : Continuous (fun t ↦ (ν a : EReal) * K (t - x a)) :=
      continuous_iff_continuousAt.mpr fun t ↦ EReal.Tendsto.const_mul
        (hK.continuous.continuousAt.comp (continuous_id.sub continuous_const).continuousAt)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
    have hntop1 : ∀ t, (ν a : EReal) * K (t - x a) ≠ ⊤ := fun t ↦ (EReal.mul_ne_top _ _).mpr
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (EReal.coe_nonneg.mpr (hν a).le),
       Or.inl (EReal.coe_ne_top _), Or.inr (hK.ne_top _)⟩
    have hadd : Continuous (fun t ↦ (ν a : EReal) * K (t - x a) +
        ∑ l ∈ u, (ν l : EReal) * K (t - x l)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (EReal.continuousAt_add (Or.inl (hntop1 t))
          (Or.inr (sum_ne_top_coe_mul_K hK hν u x t))).comp
          (ha_cont.continuousAt.prodMk ih.continuousAt)
    simpa [Finset.sum_insert ha] using hadd

/-! ### Topological comparison lemmas -/

/-- Strict supremum comparison for sums `f + h` and `g + h` under upper semicontinuity on a
nonempty compact subset `A ⊆ B`. -/
public theorem iSup_add_lt_iSup_add_of_upperSemicontinuous {D : Type*} [TopologicalSpace D]
    {A B : Set D} (hAB : A ⊆ B) (hAne : A.Nonempty) (hAc : IsCompact A)
    {f g h : D → EReal}
    (hf : UpperSemicontinuousOn f A) (hh : UpperSemicontinuousOn h A)
    (hf_top : ∀ t ∈ A, f t ≠ ⊤) (hh_top : ∀ t ∈ A, h t ≠ ⊤)
    (hfg : ∀ t ∈ A, f t < g t) (hh_bot : ∃ t ∈ A, h t ≠ ⊥) :
    (⨆ t ∈ A, f t + h t) < ⨆ t ∈ B, g t + h t := by
  have hsum_usc : UpperSemicontinuousOn (fun t ↦ f t + h t) A :=
    hf.add' hh fun t ht ↦ EReal.continuousAt_add (Or.inl (hf_top t ht)) (Or.inr (hh_top t ht))
  obtain ⟨t₀, ht₀, hmax⟩ := hsum_usc.exists_isMaxOn hAne hAc
  have hsup_eq : (⨆ t ∈ A, f t + h t) = f t₀ + h t₀ :=
    le_antisymm (iSup₂_le fun t ht ↦ hmax ht) (le_iSup₂ (f := fun t _ ↦ f t + h t) t₀ ht₀)
  rw [hsup_eq]
  rcases eq_or_ne (f t₀ + h t₀) ⊥ with hbot | hnbot
  · obtain ⟨t₁, ht₁, hh₁⟩ := hh_bot
    have hg₁ : g t₁ ≠ ⊥ := (bot_le.trans_lt (hfg t₁ ht₁)).ne'
    rw [hbot]
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hg₁, hh₁⟩))
      (le_iSup₂ (f := fun t _ ↦ g t + h t) t₁ (hAB ht₁))
  · have hr : h t₀ = ((h t₀).toReal : EReal) :=
      (EReal.coe_toReal (hh_top t₀ ht₀) (EReal.add_ne_bot_iff.mp hnbot).2).symm
    have hlt : f t₀ + h t₀ < g t₀ + h t₀ := by
      rw [hr]; exact EReal.add_lt_add_right_coe (hfg t₀ ht₀) (h t₀).toReal
    exact hlt.trans_le (le_iSup₂ (f := fun t _ ↦ g t + h t) t₀ (hAB ht₀))

/-- Strict supremum comparison for sums `f + h` and `g + h` when `f` and `g` are extended
continuous on a nonempty compact subset `A ⊆ B` and `h` is locally upper bounded on `A`. -/
public theorem iSup_add_lt_iSup_add_of_continuousOn {D : Type*} [TopologicalSpace D]
    {A B : Set D} (hAB : A ⊆ B) (hAne : A.Nonempty) (hAc : IsCompact A)
    {f g h : D → EReal}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (hf_top : ∀ t ∈ A, f t ≠ ⊤)
    (hh_bdd : ∀ t ∈ A, ∃ V ∈ 𝓝 t, ∃ M : ℝ, ∀ s ∈ V ∩ A, h s ≤ (M : EReal))
    (hfg : ∀ t ∈ A, f t < g t) (hh_bot : ∃ t ∈ A, h t ≠ ⊥) :
    (⨆ t ∈ A, f t + h t) < ⨆ t ∈ B, g t + h t := by
  rcases eq_or_ne (⨆ t ∈ A, f t + h t) ⊥ with hbot | hnbot
  · obtain ⟨t₁, ht₁, hh₁⟩ := hh_bot
    have hg₁ : g t₁ ≠ ⊥ := (bot_le.trans_lt (hfg t₁ ht₁)).ne'
    rw [hbot]
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hg₁, hh₁⟩))
      (le_iSup₂ (f := fun t _ ↦ g t + h t) t₁ (hAB ht₁))
  · have hh_glob : ∃ M : ℝ, ∀ t ∈ A, h t ≤ (M : EReal) := by
      classical
      choose V hV M hVM using fun t (ht : t ∈ A) ↦ hh_bdd t ht
      let U : D → Set D := fun t ↦ if ht : t ∈ A then V t ht else univ
      let m : D → ℝ := fun t ↦ if ht : t ∈ A then M t ht else 0
      obtain ⟨s, hs_sub, hs_cov⟩ := hAc.elim_nhds_subcover U fun t ht ↦ by
        simp only [U, ht, ↓reduceDIte]; exact hV t ht
      have hs_ne : s.Nonempty := by
        obtain ⟨t₀, ht₀⟩ := hAne
        have ht₀' := hs_cov ht₀; simp only [mem_iUnion, exists_prop] at ht₀'
        exact ⟨ht₀'.choose, ht₀'.choose_spec.1⟩
      refine ⟨s.sup' hs_ne m, fun t ht ↦ ?_⟩
      have ht' := hs_cov ht; simp only [mem_iUnion, exists_prop] at ht'
      obtain ⟨x, hxs, htx⟩ := ht'; have hxA := hs_sub x hxs
      simp only [U, hxA, ↓reduceDIte] at htx
      have hmx : m x = M x hxA := by simp [m, hxA]
      exact (hVM x hxA t ⟨htx, ht⟩).trans
        (EReal.coe_le_coe_iff.mpr (hmx ▸ Finset.le_sup' m hxs))
    obtain ⟨M, hM⟩ := hh_glob
    obtain ⟨tf, htf, hfmax⟩ := hf.upperSemicontinuousOn.exists_isMaxOn hAne hAc
    have hf_glob : ∃ N : ℝ, ∀ t ∈ A, f t ≤ (N : EReal) := by
      rcases eq_or_ne (f tf) ⊥ with hfb | hfnb
      · exact ⟨0, fun t ht ↦ (hfmax ht).trans (hfb ▸ bot_le)⟩
      · exact ⟨(f tf).toReal, fun t ht ↦
          (hfmax ht).trans (EReal.coe_toReal (hf_top tf htf) hfnb).ge⟩
    obtain ⟨N, hN⟩ := hf_glob
    have hsup_top : (⨆ t ∈ A, f t + h t) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (EReal.coe_ne_top (N + M)) (iSup₂_le fun t ht ↦ ?_)
      have hsum : f t + h t ≤ (N : EReal) + (M : EReal) := add_le_add (hN t ht) (hM t ht)
      rwa [← EReal.coe_add] at hsum
    set S : EReal := ⨆ t ∈ A, f t + h t
    lift S to ℝ using ⟨hsup_top, hnbot⟩ with S₀ hS₀
    by_contra! hle_sup
    have hlocal : ∀ t ∈ A, ∃ U ∈ 𝓝 t, ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ U ∩ A, f x + h x ≤ ((S₀ - δ : ℝ) : EReal) := by
      intro t ht
      rcases eq_or_ne (f t) ⊥ with hft_bot | hft_nbot
      · have hev : ∀ᶠ x in 𝓝[A] t, f x < ((S₀ - 1 - M : ℝ) : EReal) := by
          have hlim := (hf t ht).tendsto; rw [hft_bot] at hlim
          exact hlim (Iio_mem_nhds (EReal.bot_lt_coe _))
        rw [eventually_nhdsWithin_iff] at hev
        obtain ⟨V, hV, hVsub⟩ := eventually_iff_exists_mem.mp hev
        refine ⟨V, hV, 1, one_pos, fun x ⟨hxV, hxA⟩ ↦ ?_⟩
        refine (add_le_add (hVsub x hxV hxA).le (hM x hxA)).trans ?_
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      · set a := (f t).toReal
        have hfa : f t = (a : EReal) := (EReal.coe_toReal (hf_top t ht) hft_nbot).symm
        obtain ⟨b, hab_lt, hbg_lt⟩ := EReal.exists_between_coe_real (hfa ▸ hfg t ht)
        have hab : a < b := EReal.coe_lt_coe_iff.mp hab_lt
        set δ := (b - a) / 3
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hev_f : ∀ᶠ x in 𝓝[A] t, f x < ((a + δ : ℝ) : EReal) := by
          have hlim := (hf t ht).tendsto; rw [hfa] at hlim
          exact hlim (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
        have hev_g : ∀ᶠ x in 𝓝[A] t, ((b - δ : ℝ) : EReal) < g x :=
          (hg t ht).tendsto (Ioi_mem_nhds (lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith))
            hbg_lt))
        rw [eventually_nhdsWithin_iff] at hev_f hev_g
        obtain ⟨V₁, hV₁, hV₁sub⟩ := eventually_iff_exists_mem.mp hev_f
        obtain ⟨V₂, hV₂, hV₂sub⟩ := eventually_iff_exists_mem.mp hev_g
        refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, δ, hδ, fun x ⟨⟨hx₁, hx₂⟩, hxA⟩ ↦ ?_⟩
        rcases eq_or_ne (h x) ⊥ with hx_bot | hx_nbot
        · rw [hx_bot, EReal.add_bot]; exact bot_le
        · have hx_top : h x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM x hxA)
          set hx₀ := (h x).toReal
          have hhx₀ : h x = (hx₀ : EReal) := (EReal.coe_toReal hx_top hx_nbot).symm
          have hB_le : g x + (hx₀ : EReal) ≤ (S₀ : EReal) := by
            have hle_i := le_iSup₂ (f := fun s _ ↦ g s + h s) x (hAB hxA)
            rw [← hhx₀]; exact hle_i.trans hle_sup
          have h_bnd : ((b - δ : ℝ) : EReal) + (hx₀ : EReal) ≤ (S₀ : EReal) :=
            (add_le_add (hV₂sub x hx₂ hxA).le le_rfl).trans hB_le
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h_bnd
          refine (show f x + h x ≤ ((a + δ : ℝ) : EReal) + (hx₀ : EReal) from by
            rw [hhx₀]; exact add_le_add (hV₁sub x hx₁ hxA).le le_rfl).trans ?_
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp [δ] at h_bnd ⊢; linarith
    classical
    choose U hU δ hδ hUδ using fun t (ht : t ∈ A) ↦ hlocal t ht
    let U' : D → Set D := fun t ↦ if ht : t ∈ A then U t ht else univ
    let δ' : D → ℝ := fun t ↦ if ht : t ∈ A then δ t ht else 1
    obtain ⟨s, hs_sub, hs_cov⟩ := hAc.elim_nhds_subcover U' fun t ht ↦ by
      simp only [U', ht, ↓reduceDIte]; exact hU t ht
    have hs_ne : s.Nonempty := by
      obtain ⟨t₀, ht₀⟩ := hAne
      have ht₀' := hs_cov ht₀; simp only [mem_iUnion, exists_prop] at ht₀'
      exact ⟨ht₀'.choose, ht₀'.choose_spec.1⟩
    set δ₀ := s.inf' hs_ne δ'
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun x hxs ↦ by
      have hxA := hs_sub x hxs; simp only [δ', hxA, ↓reduceDIte]; exact hδ x hxA
    have hS_le : (S₀ : EReal) ≤ ((S₀ - δ₀ : ℝ) : EReal) := by
      rw [hS₀]; refine iSup₂_le fun t ht ↦ ?_
      have ht' := hs_cov ht; simp only [mem_iUnion, exists_prop] at ht'
      obtain ⟨x, hxs, htx⟩ := ht'; have hxA := hs_sub x hxs
      simp only [U', hxA, ↓reduceDIte] at htx
      have hdx : δ' x = δ x hxA := by simp [δ', hxA]
      exact (hUδ x hxA t ⟨htx, ht⟩).trans
        (EReal.coe_le_coe_iff.mpr (by linarith [hdx ▸ Finset.inf'_le δ' hxs]))
    rw [EReal.coe_le_coe_iff] at hS_le; linarith

/-! ### Widening and shortening perturbation lemmas -/

private theorem tendsto_toReal_nhdsGT_Icc {K : ℝ → EReal} {A B u₁ u₄ : ℝ}
    (hK_cont : ContinuousOn K (Icc A B)) (hAu₁ : A ≤ u₁) (hu₁₄ : u₁ < u₄) (hu₄B : u₄ ≤ B)
    (hK₁ : K u₁ ≠ ⊥) (hK₁_top : K u₁ ≠ ⊤) :
    Tendsto (fun t ↦ (K t).toReal) (𝓝[>] u₁) (𝓝 (K u₁).toReal) :=
  (EReal.tendsto_toReal hK₁_top hK₁).comp
    ((hK_cont u₁ ⟨hAu₁, hu₁₄.le.trans hu₄B⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT hu₁₄] with t ht
      exact ⟨hAu₁.trans ht.1.le, ht.2.le.trans hu₄B⟩)))

private theorem tendsto_toReal_nhdsLT_Icc {K : ℝ → EReal} {A B u₁ u₄ : ℝ}
    (hK_cont : ContinuousOn K (Icc A B)) (hAu₁ : A ≤ u₁) (hu₁₄ : u₁ < u₄) (hu₄B : u₄ ≤ B)
    (hK₄ : K u₄ ≠ ⊥) (hK₄_top : K u₄ ≠ ⊤) :
    Tendsto (fun t ↦ (K t).toReal) (𝓝[<] u₄) (𝓝 (K u₄).toReal) :=
  (EReal.tendsto_toReal hK₄_top hK₄).comp
    ((hK_cont u₄ ⟨hAu₁.trans hu₁₄.le, hu₄B⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT hu₁₄] with t ht
      exact ⟨hAu₁.trans ht.1.le, ht.2.le.trans hu₄B⟩)))

private theorem slope_le_of_concaveOn_Icc {K : ℝ → EReal} {A B u₁ u₂ u₃ u₄ : ℝ}
    (hK_cont : ContinuousOn K (Icc A B))
    (hK_conc : ConcaveOn ℝ (Ioo A B) (fun t ↦ (K t).toReal))
    (hAu₁ : A ≤ u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ ≤ u₃) (hu₃₄ : u₃ < u₄) (hu₄B : u₄ ≤ B)
    (hK₁ : K u₁ ≠ ⊥) (hK₁_top : K u₁ ≠ ⊤) (hK₄ : K u₄ ≠ ⊥) (hK₄_top : K u₄ ≠ ⊤) :
    ((K u₄).toReal - (K u₃).toReal) / (u₄ - u₃) ≤
      ((K u₂).toReal - (K u₁).toReal) / (u₂ - u₁) := by
  let k : ℝ → ℝ := fun t ↦ (K t).toReal
  have hu₂_mem : u₂ ∈ Ioo A B := ⟨hAu₁.trans_lt hu₁₂, hu₂₃.trans_lt (hu₃₄.trans_le hu₄B)⟩
  have hu₃_mem : u₃ ∈ Ioo A B := ⟨(hAu₁.trans_lt hu₁₂).trans_le hu₂₃, hu₃₄.trans_le hu₄B⟩
  have htL := tendsto_toReal_nhdsGT_Icc hK_cont hAu₁ (hu₁₂.trans_le (hu₂₃.trans hu₃₄.le))
    hu₄B hK₁ hK₁_top
  have htR := tendsto_toReal_nhdsLT_Icc hK_cont hAu₁ (hu₁₂.trans_le (hu₂₃.trans hu₃₄.le))
    hu₄B hK₄ hK₄_top
  have hslope_r : Tendsto (fun y ↦ (k y - k u₃) / (y - u₃)) (𝓝[<] u₄)
      (𝓝 ((k u₄ - k u₃) / (u₄ - u₃))) :=
    (htR.sub tendsto_const_nhds).div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds)
      (sub_ne_zero.mpr hu₃₄.ne')
  refine le_of_tendsto hslope_r ?_
  filter_upwards [Ioo_mem_nhdsLT hu₃₄] with y hy
  have hslope_t : Tendsto (fun x ↦ (k u₂ - k x) / (u₂ - x)) (𝓝[>] u₁)
      (𝓝 ((k u₂ - k u₁) / (u₂ - u₁))) :=
    (tendsto_const_nhds.sub htL).div
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
      (sub_ne_zero.mpr hu₁₂.ne')
  refine ge_of_tendsto hslope_t ?_
  filter_upwards [Ioo_mem_nhdsGT hu₁₂] with x hx
  have hx_mem : x ∈ Ioo A B := ⟨hAu₁.trans_lt hx.1, hx.2.trans hu₂_mem.2⟩
  have hy_mem : y ∈ Ioo A B := ⟨hu₃_mem.1.trans hy.1, hy.2.trans_le hu₄B⟩
  rcases eq_or_lt_of_le hu₂₃ with rfl | hlt₂₃
  · exact hK_conc.slope_anti_adjacent hx_mem hy_mem hx.2 hy.1
  · exact (hK_conc.slope_anti_adjacent hu₂_mem hy_mem hlt₂₃ hy.1).trans
      (hK_conc.slope_anti_adjacent hx_mem hu₃_mem hx.2 hlt₂₃)

private theorem slope_lt_of_strictConcaveOn_Icc {K : ℝ → EReal} {A B u₁ u₂ u₃ u₄ : ℝ}
    (hK_cont : ContinuousOn K (Icc A B))
    (hK_sconc : StrictConcaveOn ℝ (Ioo A B) (fun t ↦ (K t).toReal))
    (hAu₁ : A ≤ u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ ≤ u₃) (hu₃₄ : u₃ < u₄) (hu₄B : u₄ ≤ B)
    (hK₁ : K u₁ ≠ ⊥) (hK₁_top : K u₁ ≠ ⊤) (hK₄ : K u₄ ≠ ⊥) (hK₄_top : K u₄ ≠ ⊤) :
    ((K u₄).toReal - (K u₃).toReal) / (u₄ - u₃) <
      ((K u₂).toReal - (K u₁).toReal) / (u₂ - u₁) := by
  let k : ℝ → ℝ := fun t ↦ (K t).toReal
  set s₁ := (u₁ + u₂) / 2; set s₄ := (u₃ + u₄) / 2
  have hu₁s₁ : u₁ < s₁ := by dsimp [s₁]; linarith
  have hs₁u₂ : s₁ < u₂ := by dsimp [s₁]; linarith
  have hu₃s₄ : u₃ < s₄ := by dsimp [s₄]; linarith
  have hs₄u₄ : s₄ < u₄ := by dsimp [s₄]; linarith
  have hs₁_mem : s₁ ∈ Ioo A B :=
    ⟨hAu₁.trans_lt hu₁s₁, (hs₁u₂.trans_le hu₂₃).trans (hu₃₄.trans_le hu₄B)⟩
  have hu₂_mem : u₂ ∈ Ioo A B := ⟨hAu₁.trans_lt hu₁₂, hu₂₃.trans_lt (hu₃₄.trans_le hu₄B)⟩
  have hu₃_mem : u₃ ∈ Ioo A B := ⟨(hAu₁.trans_lt hu₁₂).trans_le hu₂₃, hu₃₄.trans_le hu₄B⟩
  have hs₄_mem : s₄ ∈ Ioo A B :=
    ⟨((hAu₁.trans_lt hu₁₂).trans_le hu₂₃).trans hu₃s₄, hs₄u₄.trans_le hu₄B⟩
  have hmid : (k s₄ - k u₃) / (s₄ - u₃) < (k u₂ - k s₁) / (u₂ - s₁) := by
    rcases eq_or_lt_of_le hu₂₃ with rfl | hlt₂₃
    · exact hK_sconc.slope_anti_adjacent hs₁_mem hs₄_mem hs₁u₂ hu₃s₄
    · exact (hK_sconc.slope_anti_adjacent hu₂_mem hs₄_mem hlt₂₃ hu₃s₄).trans
        (hK_sconc.slope_anti_adjacent hs₁_mem hu₃_mem hs₁u₂ hlt₂₃)
  have htL := tendsto_toReal_nhdsGT_Icc hK_cont hAu₁ (hu₁₂.trans_le (hu₂₃.trans hu₃₄.le))
    hu₄B hK₁ hK₁_top
  have htR := tendsto_toReal_nhdsLT_Icc hK_cont hAu₁ (hu₁₂.trans_le (hu₂₃.trans hu₃₄.le))
    hu₄B hK₄ hK₄_top
  have hleft_le : (k u₂ - k s₁) / (u₂ - s₁) ≤ (k u₂ - k u₁) / (u₂ - u₁) := by
    have hslope_t : Tendsto (fun x ↦ (k u₂ - k x) / (u₂ - x)) (𝓝[>] u₁)
        (𝓝 ((k u₂ - k u₁) / (u₂ - u₁))) :=
      (tendsto_const_nhds.sub htL).div
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
        (sub_ne_zero.mpr hu₁₂.ne')
    refine ge_of_tendsto hslope_t ?_
    filter_upwards [Ioo_mem_nhdsGT hu₁s₁] with x hx
    have hconv := hK_sconc.concaveOn.neg.secant_mono_aux3
      ⟨hAu₁.trans_lt hx.1, (hx.2.trans hs₁u₂).trans hu₂_mem.2⟩ hu₂_mem hx.2 hs₁u₂
    simp only [Pi.neg_apply] at hconv
    have hl : (-k u₂ - -k x) / (u₂ - x) = -((k u₂ - k x) / (u₂ - x)) := by ring
    have hr : (-k u₂ - -k s₁) / (u₂ - s₁) = -((k u₂ - k s₁) / (u₂ - s₁)) := by ring
    rw [hl, hr] at hconv; linarith
  have hright_le : (k u₄ - k u₃) / (u₄ - u₃) ≤ (k s₄ - k u₃) / (s₄ - u₃) := by
    have hslope_r : Tendsto (fun y ↦ (k y - k u₃) / (y - u₃)) (𝓝[<] u₄)
        (𝓝 ((k u₄ - k u₃) / (u₄ - u₃))) :=
      (htR.sub tendsto_const_nhds).div
        ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds)
        (sub_ne_zero.mpr hu₃₄.ne')
    refine le_of_tendsto hslope_r ?_
    filter_upwards [Ioo_mem_nhdsLT hs₄u₄] with y hy
    have hconv := hK_sconc.concaveOn.neg.secant_mono_aux2 hu₃_mem
      ⟨(hu₃_mem.1.trans hu₃s₄).trans hy.1, hy.2.trans_le hu₄B⟩ hu₃s₄ hy.1
    simp only [Pi.neg_apply] at hconv
    have hl : (-k s₄ - -k u₃) / (s₄ - u₃) = -((k s₄ - k u₃) / (s₄ - u₃)) := by ring
    have hr : (-k y - -k u₃) / (y - u₃) = -((k y - k u₃) / (y - u₃)) := by ring
    rw [hl, hr] at hconv; linarith
  exact (hright_le.trans_lt hmid).trans_le hleft_le

private theorem weighted_pair_of_Icc {K : ℝ → EReal} (hK : IsKernelFun K)
    {A B u₁ u₂ u₃ u₄ p q : ℝ}
    (hAB : (A = -1 ∧ B = 0) ∨ (A = 0 ∧ B = 1))
    (hAu₁ : A ≤ u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ ≤ u₃) (hu₃₄ : u₃ < u₄) (hu₄B : u₄ ≤ B)
    (hp : 0 < p) (hq : 0 < q) (hpq : p * (u₄ - u₃) = q * (u₂ - u₁)) :
    ((p : EReal) * K u₄ + (q : EReal) * K u₁ ≤ (p : EReal) * K u₃ + (q : EReal) * K u₂) ∧
    (IsStrictConcaveKernel K →
      (p : EReal) * K u₄ + (q : EReal) * K u₁ < (p : EReal) * K u₃ + (q : EReal) * K u₂) := by
  have hu₂_mem : u₂ ∈ Ioo A B := ⟨hAu₁.trans_lt hu₁₂, hu₂₃.trans_lt (hu₃₄.trans_le hu₄B)⟩
  have hu₃_mem : u₃ ∈ Ioo A B := ⟨(hAu₁.trans_lt hu₁₂).trans_le hu₂₃, hu₃₄.trans_le hu₄B⟩
  have h_int : ∀ t ∈ Ioo A B, K t ≠ ⊥ ∧ K t ≠ ⊤ := fun t ht ↦ by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hK.ne_bot_neg t ht, hK.ne_top t ⟨ht.1.le, ht.2.le.trans zero_le_one⟩⟩
    · exact ⟨hK.ne_bot_pos t ht, hK.ne_top t ⟨by linarith [ht.1], ht.2.le⟩⟩
  by_cases hbot : K u₁ = ⊥ ∨ K u₄ = ⊥
  · have hlhs : (p : EReal) * K u₄ + (q : EReal) * K u₁ = ⊥ := by
      rcases hbot with h1 | h4
      · rw [h1, EReal.coe_mul_bot_of_pos hq, EReal.add_bot]
      · rw [h4, EReal.coe_mul_bot_of_pos hp, EReal.bot_add]
    have hrhs : (p : EReal) * K u₃ + (q : EReal) * K u₂ ≠ ⊥ := by
      rw [← EReal.coe_toReal (h_int u₂ hu₂_mem).2 (h_int u₂ hu₂_mem).1,
        ← EReal.coe_toReal (h_int u₃ hu₃_mem).2 (h_int u₃ hu₃_mem).1,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_ne_bot _
    exact ⟨hlhs ▸ bot_le, fun _ ↦ hlhs ▸ bot_lt_iff_ne_bot.mpr hrhs⟩
  · push Not at hbot
    have hIcc : Icc A B ⊆ Icc (-1 : ℝ) 1 := by
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro x hx <;>
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hK₁_top := hK.ne_top u₁ (hIcc ⟨hAu₁, (hu₁₂.le.trans hu₂₃).trans (hu₃₄.le.trans hu₄B)⟩)
    have hK₄_top := hK.ne_top u₄ (hIcc ⟨(hAu₁.trans hu₁₂.le).trans (hu₂₃.trans hu₃₄.le), hu₄B⟩)
    have hu₄₃ : u₄ - u₃ ≠ 0 := (sub_pos.mpr hu₃₄).ne'
    have hu₂₁ : u₂ - u₁ ≠ 0 := (sub_pos.mpr hu₁₂).ne'
    have hreal_rw : ∀ {x y : ℝ}, (p * (u₄ - u₃)) * x = p * ((K u₄).toReal - (K u₃).toReal) →
        (q * (u₂ - u₁)) * y = q * ((K u₂).toReal - (K u₁).toReal) →
        ((x ≤ y → p * (K u₄).toReal + q * (K u₁).toReal ≤ p * (K u₃).toReal + q * (K u₂).toReal) ∧
         (x < y → p * (K u₄).toReal + q * (K u₁).toReal <
            p * (K u₃).toReal + q * (K u₂).toReal)) := by
      intro x y hx hy
      have hlam : 0 < p * (u₄ - u₃) := mul_pos hp (sub_pos.mpr hu₃₄)
      constructor
      · intro hxy; have hm := mul_le_mul_of_nonneg_left hxy hlam.le
        nth_rw 2 [hpq] at hm; linarith
      · intro hxy; have hm := mul_lt_mul_of_pos_left hxy hlam
        nth_rw 2 [hpq] at hm; linarith
    have hsub := hreal_rw (x := ((K u₄).toReal - (K u₃).toReal) / (u₄ - u₃))
      (y := ((K u₂).toReal - (K u₁).toReal) / (u₂ - u₁)) (by field_simp) (by field_simp)
    rw [← EReal.coe_toReal hK₁_top hbot.1, ← EReal.coe_toReal (h_int u₂ hu₂_mem).2
      (h_int u₂ hu₂_mem).1, ← EReal.coe_toReal (h_int u₃ hu₃_mem).2 (h_int u₃ hu₃_mem).1,
      ← EReal.coe_toReal hK₄_top hbot.2]
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff]
    constructor
    · have hconc : ConcaveOn ℝ (Ioo A B) (fun t ↦ (K t).toReal) := by
        rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hK.concave_neg; exact hK.concave_pos]
      exact hsub.1 (slope_le_of_concaveOn_Icc (hK.continuousOn_Icc.mono hIcc) hconc
        hAu₁ hu₁₂ hu₂₃ hu₃₄ hu₄B hbot.1 hK₁_top hbot.2 hK₄_top)
    · intro hKs
      have hsconc : StrictConcaveOn ℝ (Ioo A B) (fun t ↦ (K t).toReal) := by
        rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hKs.1; exact hKs.2]
      exact hsub.2 (slope_lt_of_strictConcaveOn_Icc (hK.continuousOn_Icc.mono hIcc) hsconc
        hAu₁ hu₁₂ hu₂₃ hu₃₄ hu₄B hbot.1 hK₁_top hbot.2 hK₄_top)

/-- Widening perturbation inequality outside `(α, β)` allowing `a ≤ b`, for balanced nodes
`0 ≤ α < a ≤ b < β ≤ 1` with `p * (a - α) = q * (β - b)`. -/
public theorem widening_add_le_of_le {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hβ : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hpq : p * (a - α) = q * (β - b))
    {t : ℝ} (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    (p : EReal) * K (t - α) + (q : EReal) * K (t - β) ≤
      (p : EReal) * K (t - a) + (q : EReal) * K (t - b) := by
  rcases ht with htL | htR
  · exact (weighted_pair_of_Icc hK.1 (Or.inl ⟨rfl, rfl⟩)
      (by linarith [htL.1]) (by linarith) (by linarith) (by linarith) (by linarith [htL.2])
      hp hq (by linarith)).1
  · exact (weighted_pair_of_Icc hK.1 (Or.inr ⟨rfl, rfl⟩)
      (by linarith [htR.1]) (by linarith) (by linarith) (by linarith) (by linarith [htR.2])
      hp hq (by linarith)).1

/-- Strict widening perturbation inequality outside `(α, β)` allowing `a ≤ b`, for a strictly
concave periodic kernel and balanced nodes `0 ≤ α < a ≤ b < β ≤ 1`. -/
public theorem widening_add_lt_of_le {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    (hKs : IsStrictConcaveKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hβ : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hpq : p * (a - α) = q * (β - b))
    {t : ℝ} (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    (p : EReal) * K (t - α) + (q : EReal) * K (t - β) <
      (p : EReal) * K (t - a) + (q : EReal) * K (t - b) := by
  rcases ht with htL | htR
  · exact (weighted_pair_of_Icc hK.1 (Or.inl ⟨rfl, rfl⟩)
      (by linarith [htL.1]) (by linarith) (by linarith) (by linarith) (by linarith [htL.2])
      hp hq (by linarith)).2 hKs
  · exact (weighted_pair_of_Icc hK.1 (Or.inr ⟨rfl, rfl⟩)
      (by linarith [htR.1]) (by linarith) (by linarith) (by linarith) (by linarith [htR.2])
      hp hq (by linarith)).2 hKs

/-- Widening perturbation inequality outside `(α, β)` for balanced pairs of nodes
`0 ≤ α < a < b < β ≤ 1` with `p * (a - α) = q * (β - b)`. -/
public theorem widening_add_le {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hab : a < b) (hbβ : b < β)
    (hβ : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hpq : p * (a - α) = q * (β - b))
    {t : ℝ} (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    (p : EReal) * K (t - α) + (q : EReal) * K (t - β) ≤
      (p : EReal) * K (t - a) + (q : EReal) * K (t - b) :=
  widening_add_le_of_le hK hα hαa hab.le hbβ hβ hp hq hpq ht

/-- Strict widening perturbation inequality outside `(α, β)` for a strictly concave periodic
kernel and a balanced pair `0 ≤ α < a < b < β ≤ 1` with `p * (a - α) = q * (β - b)`. -/
public theorem widening_add_lt {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    (hKs : IsStrictConcaveKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hab : a < b) (hbβ : b < β)
    (hβ : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hpq : p * (a - α) = q * (β - b))
    {t : ℝ} (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    (p : EReal) * K (t - α) + (q : EReal) * K (t - β) <
      (p : EReal) * K (t - a) + (q : EReal) * K (t - b) :=
  widening_add_lt_of_le hK hKs hα hαa hab.le hbβ hβ hp hq hpq ht

/-- Shortening perturbation inequality inside `[a, b]` for balanced pairs of nodes
`0 ≤ α < a ≤ b < β ≤ 1` with `p * (a - α) = q * (β - b)`. -/
public theorem shortening_add_ge {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hbβ : b < β)
    (hβ : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hpq : p * (a - α) = q * (β - b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    (p : EReal) * K (t - a) + (q : EReal) * K (t - b) ≤
      (p : EReal) * K (t - α) + (q : EReal) * K (t - β) := by
  have ha1 : K (t - a) = K (t - a - 1) := by simpa [sub_add_cancel] using hK.2 (t - a - 1)
  have hα1 : K (t - α) = K (t - α - 1) := by simpa [sub_add_cancel] using hK.2 (t - α - 1)
  rw [ha1, hα1, add_comm ((p : EReal) * K (t - a - 1)), add_comm ((p : EReal) * K (t - α - 1))]
  exact (weighted_pair_of_Icc hK.1 (Or.inl ⟨rfl, rfl⟩)
    (by linarith [ht.1]) (by linarith) (by linarith) (by linarith) (by linarith [ht.2])
    hq hp (by linarith)).1

/-- Strict shortening perturbation inequality inside `[a, b]` for a strictly concave periodic
kernel and a balanced pair `0 ≤ α < a ≤ b < β ≤ 1` with `p * (a - α) = q * (β - b)`. -/
public theorem shortening_add_gt {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    (hKs : IsStrictConcaveKernel K)
    {α a b β p q : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hbβ : b < β)
    (hβ : β ≤ 1) (hp : 0 < p) (hq : 0 < q) (hpq : p * (a - α) = q * (β - b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    (p : EReal) * K (t - a) + (q : EReal) * K (t - b) <
      (p : EReal) * K (t - α) + (q : EReal) * K (t - β) := by
  have ha1 : K (t - a) = K (t - a - 1) := by simpa [sub_add_cancel] using hK.2 (t - a - 1)
  have hα1 : K (t - α) = K (t - α - 1) := by simpa [sub_add_cancel] using hK.2 (t - α - 1)
  rw [ha1, hα1, add_comm ((p : EReal) * K (t - a - 1)), add_comm ((p : EReal) * K (t - α - 1))]
  exact (weighted_pair_of_Icc hK.1 (Or.inl ⟨rfl, rfl⟩)
    (by linarith [ht.1]) (by linarith) (by linarith) (by linarith) (by linarith [ht.2])
    hq hp (by linarith)).2 hKs

end SumOfTranslates
