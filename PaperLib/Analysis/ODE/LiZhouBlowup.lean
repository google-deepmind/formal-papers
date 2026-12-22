/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Li–Zhou Second-Order Comparison and Blow-Up of Damped Inequalities

Second-order scalar differential comparison, strict convexity and positivity, two-power
nonlinearities, and the Li–Zhou finite-time blow-up theorem for
`c * (1 + t) ^ (-lam) * N (I t) ≤ I'' t + I' t` (`0 ≤ lam ≤ 1`).

## Main declarations

* `ODE.secondOrder_comparison_of_nonneg`, `ODE.secondOrder_comparison_of_nonneg_of_hasDerivAt`:
  strict second-order comparison on `(0, T)` for nonnegative `h` without regularity on `a, b, N`.
* `ODE.secondOrder_secondDeriv_pos`: strict positivity of `h''`, `h'`, and `h` for
  `a t * h'' t + h' t = c * N (h t)` with `0 < h 0` and `h' 0 = 0`, without regularity on `a`.
* `ODE.IsTwoPowerGrowth`, `ODE.isTwoPowerGrowth_def`, `ODE.isTwoPowerGrowth_iff`: two-power
  growth predicate (`p ^ (1 + α)` on `[0, 1]`, `p ^ (1 + β)` on `(1, ∞)`).
* `ODE.liZhou_blowup_lifespan_le`, `ODE.not_global_liZhou_blowup`: Li–Zhou lifespan upper bound
  and non-existence of global solutions for arbitrary `ε > 0`.
* `ODE.isTwoPowerGrowth_cube_div_one_add`, `ODE.isTwoPowerGrowth_sq`,
  `ODE.exists_secondOrder_secondDeriv_pos_witness`, `ODE.exists_liZhou_blowup_witness`,
  `ODE.exists_secondOrder_comparison_neg_counterexample`: active and sharpness witnesses.

## References

* Ning-An Lai, Nico Michele Schiavone, *Lifespan estimates for the compressible Euler equations
  with damping via Orlicz spaces techniques*, arXiv:2211.11377 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace ODE

/-! ### 1. Second-order comparison and positivity -/

section SecondOrderComparison

private lemma exists_gt_Ioo_right {T f' : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hf : HasDerivWithinAt f f' (Ico 0 T) 0) (hf0 : 0 ≤ f 0) (hpos : f 0 = 0 → 0 < f') :
    ∃ δ ∈ Ioo 0 T, ∀ t ∈ Ioo 0 δ, 0 < f t := by
  rcases hf0.eq_or_lt with h0 | h0
  · have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hf).eventually (Ioi_mem_nhds (hpos h0.symm))
    rw [show Ico 0 T \ {0} = Ioo 0 T by ext x; simp [lt_iff_le_and_ne, eq_comm]] at hsl
    obtain ⟨δ, hδ0, hδ⟩ := (nhdsGT_basis 0).eventually_iff.mp
      (hsl.filter_mono (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hT)))
    refine ⟨min δ (T / 2), ⟨lt_min hδ0 (half_pos hT),
      (min_le_right _ _).trans_lt (half_lt_self hT)⟩, fun t ht ↦ ?_⟩
    have ht' := hδ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    rw [slope_def_field, sub_zero, ← h0, sub_zero, div_pos_iff] at ht'
    rcases ht' with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ht.1]
  · obtain ⟨δ, hδ0, hδ⟩ := (nhdsGT_basis 0).eventually_iff.mp
      ((hf.continuousWithinAt.tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ico_self))).eventually (Ioi_mem_nhds h0))
    exact ⟨min δ (T / 2), ⟨lt_min hδ0 (half_pos hT), (min_le_right _ _).trans_lt (half_lt_self hT)⟩,
      fun t ht ↦ hδ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩

private lemma exists_lt_left_of_hasDerivAt_pos {t₀ f' : ℝ} {f : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hf : HasDerivAt f f' t₀) (hf' : 0 < f') : ∃ t ∈ Ioo 0 t₀, f t < f t₀ := by
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1.eventually (Ioi_mem_nhds hf')
  have hmem : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ioo 0 t₀ := Ioo_mem_nhdsLT ht₀
  obtain ⟨t, ht, hsl⟩ := (hmem.and hslope).exists; rw [slope_def_field, div_pos_iff] at hsl
  rcases hsl with ⟨_, _⟩ | ⟨hnum, _⟩ <;> [linarith [ht.2]; exact ⟨t, ht, sub_neg.mp hnum⟩]

private lemma strictMonoOn_Icc_of_hasDerivWithinAt_pos {T a b : ℝ} {f f' : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : b < T) (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (hf' : ∀ t ∈ Ioo a b, 0 < f' t) : StrictMonoOn f (Icc a b) := by
  have hsub : Icc a b ⊆ Ico 0 T := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (f' := f')
    (fun t ht ↦ (hf t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact ((hf t ⟨ha.trans ht.1.le, ht.2.trans hb⟩)
      |>.hasDerivAt (Ico_mem_nhds (ha.trans_lt ht.1) (ht.2.trans hb))).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hf' t ht)

private lemma exists_first_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfa : 0 < f a) (hfb : f b ≤ 0) :
    ∃ t₀ ∈ Ioc a b, (∀ t ∈ Ico a t₀, 0 < f t) ∧ f t₀ = 0 := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' Iic 0
  have hSc := hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic : IsClosed (Iic (0 : ℝ)))
  have hSb : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  let t₀ : ℝ := sInf S; have ht₀ := hSc.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hfb⟩ hSb
  have hat₀ : a < t₀ := lt_of_le_of_ne ht₀.1.1 fun h0 ↦ hfa.not_ge (h0 ▸ ht₀.2)
  have hpos : ∀ t ∈ Ico a t₀, 0 < f t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (csInf_le hSb ⟨⟨ht.1, ht.2.le.trans ht₀.1.2⟩, hle⟩).not_gt ht.2
  have hf_ge : 0 ≤ f t₀ := ge_of_tendsto (((hfc.mono (Icc_subset_Icc_right ht₀.1.2)) t₀
    (right_mem_Icc.mpr hat₀.le)).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hat₀) Ioo_subset_Icc_self)))
    (eventually_of_mem (Ioo_mem_nhdsLT hat₀) fun t ht ↦ (hpos t ⟨ht.1.le, ht.2⟩).le)
  exact ⟨t₀, ⟨hat₀, ht₀.1.2⟩, hpos, le_antisymm ht₀.2 hf_ge⟩

/-- **Second-order nonnegative comparison principle** on `[0, T)`:
if `h ≥ 0` on `[0, T)`, `N` is strictly increasing on `[0, ∞)`,
`a t * h'' t + h' t ≤ b t * N (h t)` and `b t * N (k t) ≤ a t * k'' t + k' t` with `a, b > 0`,
and `(h 0 < k 0 ∧ h' 0 ≤ k' 0) ∨ (h 0 ≤ k 0 ∧ h' 0 < k' 0)`, then `h' < k'` and `h < k` on
`(0, T)`. -/
theorem secondOrder_comparison_of_nonneg {T : ℝ} (hT : 0 < T) {a b N h h' h'' k k' k'' : ℝ → ℝ}
    (hab : ∀ t ∈ Ico 0 T, 0 < a t ∧ 0 < b t) (hN : StrictMonoOn N (Ici 0))
    (hh' : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t)
    (hh'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt h' (h'' t) (Ico 0 T) t)
    (hk' : ∀ t ∈ Ico 0 T, HasDerivWithinAt k (k' t) (Ico 0 T) t)
    (hk'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt k' (k'' t) (Ico 0 T) t)
    (hh_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ h t)
    (hineq : ∀ t ∈ Ico 0 T,
      a t * h'' t + h' t ≤ b t * N (h t) ∧ b t * N (k t) ≤ a t * k'' t + k' t)
    (hinit : (h 0 < k 0 ∧ h' 0 ≤ k' 0) ∨ (h 0 ≤ k 0 ∧ h' 0 < k' 0)) :
    (∀ t ∈ Ioo 0 T, h' t < k' t) ∧ (∀ t ∈ Ioo 0 T, h t < k t) := by
  let u : ℝ → ℝ := fun t ↦ k t - h t; let v : ℝ → ℝ := fun t ↦ k' t - h' t
  have hu' : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ico 0 T) t :=
    fun t ht ↦ (hk' t ht).sub (hh' t ht)
  have hv' : ∀ t ∈ Ico 0 T, HasDerivWithinAt v (k'' t - h'' t) (Ico 0 T) t :=
    fun t ht ↦ (hk'' t ht).sub (hh'' t ht)
  have hu0 : 0 ≤ u 0 := by rcases hinit with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hv0 : 0 ≤ v 0 := by rcases hinit with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hk''_gt : ∀ t ∈ Ico 0 T, 0 ≤ h t → h t < k t → h' t = k' t → 0 < k'' t - h'' t := by
    intro t ht hht hlt _; have hNlt := hN hht (hht.trans hlt.le) hlt
    linarith [(mul_lt_mul_iff_right₀ (hab t ht).1).mp
      (by nlinarith [(hab t ht).2, hineq t ht] : a t * h'' t < a t * k'' t)]
  obtain ⟨δ₁, hδ₁m, hδ₁p⟩ := exists_gt_Ioo_right hT (hu' 0 ⟨le_rfl, hT⟩) hu0
    fun _ ↦ by rcases hinit with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  obtain ⟨δ₂, hδ₂m, hδ₂p⟩ := exists_gt_Ioo_right hT (hv' 0 ⟨le_rfl, hT⟩) hv0
    fun _ ↦ hk''_gt 0 ⟨le_rfl, hT⟩ (hh_nonneg 0 ⟨le_rfl, hT⟩)
      (by rcases hinit with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith) (by linarith)
  have hmain : ∀ t ∈ Ioo 0 T, 0 < v t ∧ 0 < u t := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hbad⟩ := hnot
    let δ : ℝ := min (min δ₁ δ₂) t₁ / 2; have hm := lt_min (lt_min hδ₁m.1 hδ₂m.1) ht₁.1
    have hδp : 0 < δ := half_pos hm; have hδl : δ < min (min δ₁ δ₂) t₁ := half_lt_self hm
    have hδ₁ : δ < δ₁ := hδl.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hδ₂ : δ < δ₂ := hδl.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hsub : Icc δ t₁ ⊆ Ico 0 T := fun t ht ↦ ⟨hδp.le.trans ht.1, ht.2.trans_lt ht₁.2⟩
    have hw_t₁ : min (v t₁) (u t₁) ≤ 0 := by
      by_cases hv : 0 < v t₁ <;>
        [exact min_le_of_right_le (hbad hv); exact min_le_of_left_le (not_lt.mp hv)]
    obtain ⟨t₀, ht₀, hw_pos, hw_t₀⟩ := exists_first_nonpos (hδl.trans_le (min_le_right _ _)).le
      (fun t ht ↦ ((hv' t (hsub ht)).continuousWithinAt.mono hsub).min
        ((hu' t (hsub ht)).continuousWithinAt.mono hsub))
      (lt_min (hδ₂p δ ⟨hδp, hδ₂⟩) (hδ₁p δ ⟨hδp, hδ₁⟩)) hw_t₁
    have ht₀p : 0 < t₀ := hδp.trans ht₀.1; have ht₀T : t₀ < T := ht₀.2.trans_lt ht₁.2
    have hpos_on : ∀ t ∈ Ioo 0 t₀, 0 < v t ∧ 0 < u t := fun t ht ↦ by
      rcases le_or_gt t δ with htδ | hδt
      · exact ⟨hδ₂p t ⟨ht.1, htδ.trans_lt hδ₂⟩, hδ₁p t ⟨ht.1, htδ.trans_lt hδ₁⟩⟩
      · have hlt := hw_pos t ⟨hδt.le, ht.2⟩
        exact ⟨lt_of_lt_of_le hlt (min_le_left _ _), lt_of_lt_of_le hlt (min_le_right _ _)⟩
    have hu_t₀ : 0 < u t₀ := hu0.trans_lt <| (strictMonoOn_Icc_of_hasDerivWithinAt_pos le_rfl
      ht₀T hu' fun t ht ↦ (hpos_on t ht).1) (left_mem_Icc.mpr ht₀p.le)
      (right_mem_Icc.mpr ht₀p.le) ht₀p
    have hv_t₀ : v t₀ = 0 := by
      rcases le_total (v t₀) (u t₀) with hvu | huv
      · exact (min_eq_left hvu).symm.trans hw_t₀
      · linarith [(min_eq_right huv).symm.trans hw_t₀]
    obtain ⟨t, ht_Ioo, _⟩ := exists_lt_left_of_hasDerivAt_pos ht₀p
      ((hv' t₀ ⟨ht₀p.le, ht₀T⟩).hasDerivAt (Ico_mem_nhds ht₀p ht₀T))
      (hk''_gt t₀ ⟨ht₀p.le, ht₀T⟩ (hh_nonneg t₀ ⟨ht₀p.le, ht₀T⟩)
        (sub_pos.mp hu_t₀) (by linarith [hv_t₀]))
    linarith [(hpos_on t ht_Ioo).1, hv_t₀]
  exact ⟨fun t ht ↦ sub_pos.mp (hmain t ht).1, fun t ht ↦ sub_pos.mp (hmain t ht).2⟩

/-- Specialization of `ODE.secondOrder_comparison_of_nonneg` inferring `StrictMonoOn N (Ici 0)`
from right-continuity at `0` and positive derivative on `(0, ∞)`. -/
theorem secondOrder_comparison_of_nonneg_of_hasDerivAt {T : ℝ} (hT : 0 < T)
    {a b N h h' h'' k k' k'' : ℝ → ℝ} (hab : ∀ t ∈ Ico 0 T, 0 < a t ∧ 0 < b t)
    (hN_deriv : ∀ p > 0, ∃ N', HasDerivAt N N' p ∧ 0 < N')
    (hN_cont : ContinuousWithinAt N (Ici 0) 0)
    (hh' : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t)
    (hh'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt h' (h'' t) (Ico 0 T) t)
    (hk' : ∀ t ∈ Ico 0 T, HasDerivWithinAt k (k' t) (Ico 0 T) t)
    (hk'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt k' (k'' t) (Ico 0 T) t)
    (hh_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ h t)
    (hineq : ∀ t ∈ Ico 0 T,
      a t * h'' t + h' t ≤ b t * N (h t) ∧ b t * N (k t) ≤ a t * k'' t + k' t)
    (hinit : (h 0 < k 0 ∧ h' 0 ≤ k' 0) ∨ (h 0 ≤ k 0 ∧ h' 0 < k' 0)) :
    (∀ t ∈ Ioo 0 T, h' t < k' t) ∧ (∀ t ∈ Ioo 0 T, h t < k t) := by
  have hIoi : StrictMonoOn N (Ioi 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (0 : ℝ)) (f' := deriv N)
      (fun p hp ↦ (hN_deriv p hp).choose_spec.1.continuousAt.continuousWithinAt)
      (fun p hp ↦ by rw [interior_Ioi] at hp; obtain ⟨N', hNd, _⟩ := hN_deriv p hp
                     simpa [hNd.deriv] using hNd.hasDerivWithinAt)
      (fun p hp ↦ by rw [interior_Ioi] at hp; obtain ⟨N', hNd, hN'⟩ := hN_deriv p hp
                     simpa [hNd.deriv] using hN')
  refine secondOrder_comparison_of_nonneg hT hab (fun x hx y hy hxy ↦ ?_)
    hh' hh'' hk' hk'' hh_nonneg hineq hinit
  rcases hx.eq_or_lt with rfl | hx0
  · exact (le_of_tendsto (hN_cont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hxy)) fun z hz ↦
        (hIoi hz.1 (half_pos hxy) hz.2).le)).trans_lt (hIoi (half_pos hxy) hxy (half_lt_self hxy))
  · exact hIoi hx0 (hx0.trans hxy) hxy

/-- **Strict convexity and positivity** for `a t * h'' t + h' t = c * N (h t)` on `[0, T)`:
under `0 < a t` (without continuity/differentiability on `a`), `0 < c`, `0 < N p` and `N' p > 0`
for `p > 0`, `0 < h 0`, and `h' 0 = 0`, one has `0 < h'' t` and `0 < h t` on `[0, T)`, and
`0 < h' t` on `(0, T)`. -/
theorem secondOrder_secondDeriv_pos {T c : ℝ} (hT : 0 < T) (hc : 0 < c) {a N h h' h'' : ℝ → ℝ}
    (ha : ∀ t ∈ Ico 0 T, 0 < a t) (hN : ∀ p > 0, 0 < N p ∧ ∃ N', HasDerivAt N N' p ∧ 0 < N')
    (hh' : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t)
    (hh'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt h' (h'' t) (Ico 0 T) t)
    (hh0 : 0 < h 0) (hh'0 : h' 0 = 0) (heq : ∀ t ∈ Ico 0 T, a t * h'' t + h' t = c * N (h t)) :
    (∀ t ∈ Ico 0 T, 0 < h'' t) ∧ (∀ t ∈ Ioo 0 T, 0 < h' t) ∧ (∀ t ∈ Ico 0 T, 0 < h t) := by
  let g : ℝ → ℝ := fun t ↦ c * N (h t) - h' t
  have hg_eq : ∀ t ∈ Ico 0 T, a t * h'' t = g t := fun t ht ↦ by linarith [heq t ht]
  have hhc : ContinuousOn h (Ico 0 T) := fun t ht ↦ (hh' t ht).continuousWithinAt
  have hh'c : ContinuousOn h' (Ico 0 T) := fun t ht ↦ (hh'' t ht).continuousWithinAt
  have hg0 : 0 < g 0 := by simp only [g, hh'0, sub_zero]; exact mul_pos hc (hN (h 0) hh0).1
  have hpos_hg : ∀ t ∈ Ico 0 T, 0 < h t ∧ 0 < g t := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hbad⟩ := hnot
    have hstep : ∃ t₂ ∈ Ioo 0 T, (∀ t ∈ Icc 0 t₂, 0 < h t) ∧ g t₂ ≤ 0 := by
      by_cases hh_all : ∀ t ∈ Icc 0 t₁, 0 < h t
      · have hg1 := hbad (hh_all t₁ ⟨ht₁.1, le_rfl⟩)
        exact ⟨t₁, ⟨lt_of_le_of_ne ht₁.1 fun h0 ↦ hg0.not_ge (h0 ▸ hg1), ht₁.2⟩, hh_all, hg1⟩
      · push Not at hh_all; obtain ⟨t_bad, ht_bad, hh_bad⟩ := hh_all
        have ht_bad_T : t_bad < T := ht_bad.2.trans_lt ht₁.2
        obtain ⟨u, hu, hhu_p, hhu⟩ := exists_first_nonpos ht_bad.1
          (hhc.mono (Icc_subset_Ico_right ht_bad_T)) hh0 hh_bad
        have hu_T : u < T := hu.2.trans_lt ht_bad_T
        have hex_g : ∃ t₂ ∈ Ico 0 u, g t₂ ≤ 0 := by
          by_contra hg_all; push Not at hg_all
          have hh'_m := strictMonoOn_Icc_of_hasDerivWithinAt_pos le_rfl hu_T hh'' fun t ht ↦ by
            have := ha t ⟨ht.1.le, ht.2.trans hu_T⟩; have := hg_all t ⟨ht.1.le, ht.2⟩
            nlinarith [hg_eq t ⟨ht.1.le, ht.2.trans hu_T⟩]
          have hh_m := strictMonoOn_Icc_of_hasDerivWithinAt_pos le_rfl hu_T hh' fun t ht ↦ by
            linarith [hh'_m (left_mem_Icc.mpr hu.1.le) (Ioo_subset_Icc_self ht) ht.1, hh'0]
          linarith [hh_m (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le) hu.1, hhu]
        obtain ⟨t₂, ht₂, hgt₂⟩ := hex_g
        exact ⟨t₂, ⟨lt_of_le_of_ne ht₂.1 fun h0 ↦ hg0.not_ge (h0 ▸ hgt₂), ht₂.2.trans hu_T⟩,
          fun t ht ↦ hhu_p t ⟨ht.1, ht.2.trans_lt ht₂.2⟩, hgt₂⟩
    obtain ⟨t₂, ht₂, hh_pos, hg_t₂⟩ := hstep
    have hsub₂ : Icc 0 t₂ ⊆ Ico 0 T := Icc_subset_Ico_right ht₂.2
    have hgc : ContinuousOn g (Icc 0 t₂) := (continuousOn_const.mul fun t ht ↦
      (hN (h t) (hh_pos t ht)).2.choose_spec.1.continuousAt.comp_continuousWithinAt
        ((hhc.mono hsub₂) t ht)).sub (hh'c.mono hsub₂)
    obtain ⟨t₀, ht₀, hg_pos_on, hg_t₀⟩ := exists_first_nonpos ht₂.1.le hgc hg0 hg_t₂
    have ht₀_T : t₀ < T := ht₀.2.trans_lt ht₂.2
    have hh'_m := strictMonoOn_Icc_of_hasDerivWithinAt_pos le_rfl ht₀_T hh'' fun t ht ↦ by
      have := ha t ⟨ht.1.le, ht.2.trans ht₀_T⟩; have := hg_pos_on t ⟨ht.1.le, ht.2⟩
      nlinarith [hg_eq t ⟨ht.1.le, ht.2.trans ht₀_T⟩]
    have hh't₀ : 0 < h' t₀ := by
      linarith [hh'_m (left_mem_Icc.mpr ht₀.1.le) (right_mem_Icc.mpr ht₀.1.le) ht₀.1, hh'0]
    have hh''t₀ : h'' t₀ = 0 := (mul_eq_zero.mp (by
      linarith [hg_eq t₀ ⟨ht₀.1.le, ht₀_T⟩, hg_t₀])).resolve_left (ha t₀ ⟨ht₀.1.le, ht₀_T⟩).ne'
    obtain ⟨_, N', hN'd, hN'p⟩ := hN (h t₀) (hh_pos t₀ ⟨ht₀.1.le, ht₀.2⟩)
    have hnb := Ico_mem_nhds ht₀.1 ht₀_T
    obtain ⟨t, ht_Ioo, hlt⟩ := exists_lt_left_of_hasDerivAt_pos ht₀.1
      (((hN'd.comp t₀ ((hh' t₀ ⟨ht₀.1.le, ht₀_T⟩).hasDerivAt hnb)).const_mul c).sub
        ((hh'' t₀ ⟨ht₀.1.le, ht₀_T⟩).hasDerivAt hnb)) (by rw [hh''t₀, sub_zero]; positivity)
    exact (hg_pos_on t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).not_gt ((hlt : g t < g t₀).trans_eq hg_t₀)
  have hh''_pos : ∀ t ∈ Ico 0 T, 0 < h'' t := fun t ht ↦ by
    have := ha t ht; have := (hpos_hg t ht).2; nlinarith [hg_eq t ht]
  have hh'_m : StrictMonoOn h' (Ico 0 T) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
    (f' := h'') hh'c (fun t ht ↦ by rw [interior_Ico] at ht; exact ((hh'' t
      (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact hh''_pos t (Ioo_subset_Ico_self ht))
  exact ⟨hh''_pos, fun t ht ↦ by linarith [hh'_m ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1, hh'0],
    fun t ht ↦ (hpos_hg t ht).1⟩

end SecondOrderComparison

/-! ### 2. Two-power nonlinearities -/

section TwoPowerGrowth

/-- **Two-power superlinear growth condition** for a scalar nonlinearity `N : ℝ → ℝ` with
exponents `α, β > 0`: `N` is strictly increasing on `[0, ∞)`, positive with positive derivative
on `(0, ∞)`, comparable to `p ^ (1 + α)` on `[0, 1]`, and comparable to `p ^ (1 + β)` on
`(1, ∞)`. -/
def IsTwoPowerGrowth (N : ℝ → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ StrictMonoOn N (Ici 0) ∧
    (∀ p > 0, 0 < N p ∧ ∃ N', HasDerivAt N N' p ∧ 0 < N') ∧
    ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ p ∈ Icc 0 1, c₁ * p ^ (1 + α) ≤ N p ∧ N p ≤ c₂ * p ^ (1 + α)) ∧
      ∀ p > 1, c₁ * p ^ (1 + β) ≤ N p ∧ N p ≤ c₂ * p ^ (1 + β)

/-- Explicit defining formula for `ODE.IsTwoPowerGrowth`. -/
theorem isTwoPowerGrowth_def (N : ℝ → ℝ) (α β : ℝ) :
    IsTwoPowerGrowth N α β = (0 < α ∧ 0 < β ∧ StrictMonoOn N (Ici 0) ∧
      (∀ p > 0, 0 < N p ∧ ∃ N', HasDerivAt N N' p ∧ 0 < N') ∧ ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧
        (∀ p ∈ Icc 0 1, c₁ * p ^ (1 + α) ≤ N p ∧ N p ≤ c₂ * p ^ (1 + α)) ∧
        ∀ p > 1, c₁ * p ^ (1 + β) ≤ N p ∧ N p ≤ c₂ * p ^ (1 + β)) := rfl

/-- Equational characterization of `ODE.IsTwoPowerGrowth`. -/
@[simp, grind =]
theorem isTwoPowerGrowth_iff {N : ℝ → ℝ} {α β : ℝ} :
    IsTwoPowerGrowth N α β ↔ 0 < α ∧ 0 < β ∧ StrictMonoOn N (Ici 0) ∧
      (∀ p > 0, 0 < N p ∧ ∃ N', HasDerivAt N N' p ∧ 0 < N') ∧ ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧
        (∀ p ∈ Icc 0 1, c₁ * p ^ (1 + α) ≤ N p ∧ N p ≤ c₂ * p ^ (1 + α)) ∧
        ∀ p > 1, c₁ * p ^ (1 + β) ≤ N p ∧ N p ≤ c₂ * p ^ (1 + β) := Iff.rfl

end TwoPowerGrowth

/-! ### 3. Smooth barrier and Li–Zhou finite-time blow-up -/

section LiZhouBlowup

private lemma strictMono_of_secondOrder_ineq {T c lam : ℝ} {N I I' I'' : ℝ → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hN : ∀ p > 0, 0 < N p)
    (hI' : ∀ t ∈ Ico 0 T, HasDerivWithinAt I (I' t) (Ico 0 T) t)
    (hI'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt I' (I'' t) (Ico 0 T) t)
    (hineq : ∀ t ∈ Ico 0 T, c * (1 + t) ^ (-lam) * N (I t) ≤ I'' t + I' t)
    (hI0 : 0 < I 0) (hI'0 : 0 ≤ I' 0) :
    (∀ t ∈ Ico 0 T, I 0 ≤ I t ∧ 0 ≤ I' t) ∧ (∀ t ∈ Ioo 0 T, 0 < I' t ∧ I 0 < I t) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp t * I' t
  have hE' : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (Real.exp t * (I'' t + I' t)) (Ico 0 T) t :=
    fun t ht ↦ (((Real.hasDerivAt_exp t).hasDerivWithinAt.mul (hI'' t ht)).congr
      (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
  have hIc : ContinuousOn I (Ico 0 T) := fun t ht ↦ (hI' t ht).continuousWithinAt
  have hIp : ∀ t ∈ Ico 0 T, 0 < I t := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hbad⟩ := hnot
    obtain ⟨s, hs, hIps, hseq⟩ :=
      exists_first_nonpos ht₁.1 (hIc.mono (Icc_subset_Ico_right ht₁.2)) hI0 hbad
    have hsT : s < T := hs.2.trans_lt ht₁.2
    have hEm := strictMonoOn_Icc_of_hasDerivWithinAt_pos le_rfl hsT hE' fun t ht ↦
      mul_pos (Real.exp_pos t) ((mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by linarith [ht.1]) _))
        (hN (I t) (hIps t ⟨ht.1.le, ht.2⟩))).trans_le (hineq t ⟨ht.1.le, ht.2.trans hsT⟩))
    have hIm := strictMonoOn_Icc_of_hasDerivWithinAt_pos le_rfl hsT hI' fun t ht ↦
      pos_of_mul_pos_right (lt_of_le_of_lt (by simp [E, hI'0])
        (hEm (left_mem_Icc.mpr hs.1.le) (Ioo_subset_Icc_self ht) ht.1)) (Real.exp_pos t).le
    linarith [hIm (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1, hseq]
  have hEm : StrictMonoOn E (Ico 0 T) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
    (f' := fun t ↦ Real.exp t * (I'' t + I' t)) (fun t ht ↦ (hE' t ht).continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact ((hE' t (Ioo_subset_Ico_self ht)).hasDerivAt
      (Ico_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; have htT := Ioo_subset_Ico_self ht
                   exact mul_pos (Real.exp_pos t) ((mul_pos (mul_pos hc (Real.rpow_pos_of_pos
                     (by linarith [ht.1]) _)) (hN (I t) (hIp t htT))).trans_le (hineq t htT)))
  have hI'p : ∀ t ∈ Ioo 0 T, 0 < I' t := fun t ht ↦ pos_of_mul_pos_right
    (lt_of_le_of_lt (by simp [E, hI'0]) (hEm ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1))
    (Real.exp_pos t).le
  have hIm : StrictMonoOn I (Ico 0 T) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
    (f' := I') hIc (fun t ht ↦ by rw [interior_Ico] at ht; exact ((hI' t
      (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact hI'p t ht)
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩,
    fun t ht ↦ ⟨hI'p t ht, hIm ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1⟩⟩
  · rcases ht.1.eq_or_lt with rfl | ht0 <;> [exact le_rfl; exact (hIm ⟨le_rfl, hT⟩ ht ht0).le]
  · rcases ht.1.eq_or_lt with rfl | ht0 <;> [exact hI'0; exact (hI'p t ⟨ht0, ht.2⟩).le]

private lemma liouville_timeChange {T T_J c lam c' ε : ℝ} {N I I' I'' φ φ' φ'' : ℝ → ℝ}
    (hT_J : 0 < T_J) (hc' : 0 < c') (hε : 0 < ε) (hN_mono : StrictMonoOn N (Ici 0))
    (hN_pos : ∀ p > 0, 0 < N p) (hI' : ∀ t ∈ Ico 0 T, HasDerivWithinAt I (I' t) (Ico 0 T) t)
    (hI'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt I' (I'' t) (Ico 0 T) t)
    (hI_ge : ∀ t ∈ Ico 0 T, ε ≤ I t ∧ 0 ≤ I' t)
    (hineq : ∀ t ∈ Ico 0 T, c * (1 + t) ^ (-lam) * N (I t) ≤ I'' t + I' t)
    (hφ_maps : MapsTo φ (Ico 0 T_J) (Ico 0 T))
    (hφd : ∀ t ∈ Ico 0 T_J, HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t)
    (hφ_bnd : ∀ t ∈ Ico 0 T_J, 1 ≤ φ' t ∧ 0 ≤ φ'' t)
    (hc'_le : ∀ t ∈ Ico 0 T_J, c' ≤ c * (1 + φ t) ^ (-lam) * φ' t) :
    let J := fun t ↦ I (φ t); let J' := fun t ↦ I' (φ t) * φ' t
    let J'' := fun t ↦ I'' (φ t) * φ' t ^ 2 + I' (φ t) * φ'' t; let a_J := fun t ↦ (φ' t)⁻¹
    (∀ t ∈ Ico 0 T_J, HasDerivWithinAt J (J' t) (Ico 0 T_J) t ∧
      HasDerivWithinAt J' (J'' t) (Ico 0 T_J) t) ∧
    (∀ t ∈ Ico 0 T_J, 0 < a_J t ∧ a_J t ≤ 1 ∧ c' * N (J t) ≤ a_J t * J'' t + J' t) ∧
    (∀ t ∈ Ico 0 T_J, ε ≤ J t ∧ 0 ≤ J' t) ∧
    (1 < T_J → ε < I (φ 1) ∧ (c' / φ' 1) * (1 - Real.exp (-φ' 1)) * N ε ≤ I' (φ 1) * φ' 1) := by
  intro J J' J'' a_J
  have hJd : ∀ t ∈ Ico 0 T_J,
      HasDerivWithinAt J (J' t) (Ico 0 T_J) t ∧ HasDerivWithinAt J' (J'' t) (Ico 0 T_J) t :=
    fun t ht ↦ ⟨(hI' (φ t) (hφ_maps ht)).comp t (hφd t ht).1.hasDerivWithinAt hφ_maps,
      ((((hI'' (φ t) (hφ_maps ht)).comp t (hφd t ht).1.hasDerivWithinAt hφ_maps).mul
        (hφd t ht).2.hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl).congr_deriv
        (by simp only [J'', Function.comp_apply]; ring)⟩
  have hJ_ineq : ∀ t ∈ Ico 0 T_J,
      0 < a_J t ∧ a_J t ≤ 1 ∧ c' * N (J t) ≤ a_J t * J'' t + J' t := fun t ht ↦ by
    have hφ'1 := (hφ_bnd t ht).1; have hφ'p : 0 < φ' t := zero_lt_one.trans_le hφ'1
    have hcomb : a_J t * J'' t + J' t =
        φ' t * (I'' (φ t) + I' (φ t)) + (φ'' t / φ' t) * I' (φ t) := by
      simp only [a_J, J'', J']; field_simp [hφ'p.ne']; ring
    have ht2 := mul_nonneg (div_nonneg (hφ_bnd t ht).2 hφ'p.le) (hI_ge (φ t) (hφ_maps ht)).2
    have ht1 := ((mul_le_mul_of_nonneg_right (hc'_le t ht) (hN_pos (J t)
      (hε.trans_le (hI_ge _ (hφ_maps ht)).1)).le)).trans ((show (c * (1 + φ t) ^ (-lam) * φ' t) *
        N (J t) = φ' t * (c * (1 + φ t) ^ (-lam) * N (I (φ t))) by ring) ▸
      mul_le_mul_of_nonneg_left (hineq (φ t) (hφ_maps ht)) hφ'p.le)
    exact ⟨inv_pos.mpr hφ'p, inv_le_one_of_one_le₀ hφ'1, by linarith⟩
  have hJ_ge : ∀ t ∈ Ico 0 T_J, ε ≤ J t ∧ 0 ≤ J' t := fun t ht ↦ ⟨(hI_ge (φ t) (hφ_maps ht)).1,
    mul_nonneg (hI_ge (φ t) (hφ_maps ht)).2 (zero_lt_one.trans_le (hφ_bnd t ht).1).le⟩
  refine ⟨hJd, hJ_ineq, hJ_ge, fun h1T ↦ ?_⟩
  let A₁ : ℝ := φ' 1; have hA₁ : 0 < A₁ := zero_lt_one.trans_le (hφ_bnd 1 ⟨zero_le_one, h1T⟩).1
  have hsub1 : Icc 0 1 ⊆ Ico 0 T_J := fun t ht ↦ ⟨ht.1, ht.2.trans_lt h1T⟩
  have hφ'_m : MonotoneOn φ' (Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (f' := φ'') (fun t ht ↦ (hφd t (hsub1 ht)).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hφd t (hsub1 (Ioo_subset_Icc_self ht))).2.hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hφ_bnd t (hsub1 (Ioo_subset_Icc_self ht))).2)
  let F : ℝ → ℝ := fun t ↦ Real.exp (A₁ * t) * J' t - (c' / A₁) * N ε * (Real.exp (A₁ * t) - 1)
  have hFd : ∀ t ∈ Icc 0 1, HasDerivWithinAt F
      (Real.exp (A₁ * t) * (J'' t + A₁ * J' t - c' * N ε)) (Icc 0 1) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (A₁ * s)) (A₁ * Real.exp (A₁ * t)) (Icc 0 1) t :=
      (((hasDerivAt_id t).const_mul A₁).congr_deriv (mul_one A₁)).exp.hasDerivWithinAt.congr_deriv
        (by dsimp; ring)
    exact ((hexp.mul ((hJd t (hsub1 ht)).2.mono hsub1)).sub
      ((hexp.sub_const 1).const_mul ((c' / A₁) * N ε))).congr (fun _ _ ↦ rfl) rfl |>.congr_deriv
      (by field_simp [hA₁.ne']; ring)
  have hFm : MonotoneOn F (Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (f' := fun t ↦ Real.exp (A₁ * t) * (J'' t + A₁ * J' t - c' * N ε))
    (fun t ht ↦ (hFd t ht).continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hFd t (Ioo_subset_Icc_self ht)).mono interior_subset)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; have htJ := hsub1 (Ioo_subset_Icc_self ht)
      have hφ't : 0 < φ' t := zero_lt_one.trans_le (hφ_bnd t htJ).1
      have h1 := (mul_le_mul_of_nonneg_left (hN_mono.monotoneOn hε.le
        (hε.le.trans (hJ_ge t htJ).1) (hJ_ge t htJ).1) hc'.le).trans (hJ_ineq t htJ).2.2
      have h2 : φ' t * (c' * N ε) ≤ J'' t + φ' t * J' t := by
        simpa [a_J, mul_add, hφ't.ne'] using mul_le_mul_of_nonneg_left h1 hφ't.le
      have h3 := le_mul_of_one_le_left (mul_nonneg hc'.le (hN_pos ε hε).le) (hφ_bnd t htJ).1
      have h4 := mul_le_mul_of_nonneg_right
        (hφ'_m (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2.le) (hJ_ge t htJ).2
      exact mul_nonneg (Real.exp_pos _).le (by linarith))
  have hF0 : 0 ≤ F 0 := by
    simp only [F, mul_zero, Real.exp_zero, one_mul, sub_self, sub_zero]
    exact (hJ_ge 0 ⟨le_rfl, hT_J⟩).2
  have hJ1 : ε < J 1 := (hJ_ge 0 ⟨le_rfl, hT_J⟩).1.trans_lt
    ((strictMonoOn_Icc_of_hasDerivWithinAt_pos le_rfl h1T (fun t ht ↦ (hJd t ht).1) fun t ht ↦ by
        have hFt := hF0.trans (hFm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1.le)
        have hrhs := mul_pos (mul_pos (div_pos hc' hA₁) (hN_pos ε hε))
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hA₁ ht.1)))
        exact pos_of_mul_pos_right (by linarith : 0 < Real.exp (A₁ * t) * J' t) (Real.exp_pos _).le)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one)
  have hF1 : (c' / A₁) * N ε * (Real.exp A₁ - 1) ≤ Real.exp A₁ * J' 1 := by
    simpa [F] using
      hF0.trans (hFm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
  have hcanc : Real.exp (-A₁) * Real.exp A₁ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heq : (c' / A₁) * (1 - Real.exp (-A₁)) * N ε =
      Real.exp (-A₁) * ((c' / A₁) * N ε * (Real.exp A₁ - 1)) := by
    linear_combination -((c' / A₁) * N ε) * hcanc
  exact ⟨hJ1, heq ▸ (mul_le_mul_of_nonneg_left hF1 (Real.exp_pos (-A₁)).le).trans_eq
    (by linear_combination J' 1 * hcanc)⟩

private def twoPowerMinorant (α β₀ p : ℝ) : ℝ := if p ≤ 1 then p ^ (1 + α) else p ^ (1 + β₀)

private lemma strictMonoOn_twoPowerMinorant {α β₀ : ℝ} (hα : 0 < α) (hβ₀ : 0 < β₀) :
    StrictMonoOn (twoPowerMinorant α β₀) (Ici 0) := by
  intro x hx y hy hxy; rw [Set.mem_Ici] at hx hy; unfold twoPowerMinorant
  split_ifs with hx1 hy1 hy1
  · exact Real.rpow_lt_rpow hx hxy (by linarith)
  · exact (Real.rpow_le_one hx hx1 (by linarith)).trans_lt
      (Real.one_lt_rpow (not_le.mp hy1) (by linarith))
  · push Not at hx1; linarith
  · push Not at hx1 hy1; exact Real.rpow_lt_rpow hx hxy (by linarith)

private lemma exists_blowup_barrier {α β₀ b₀ slope₀ : ℝ}
    (hα : 0 < α) (hβ₀ : 0 < β₀) (hβα : β₀ ≤ α) (hb₀ : 0 < b₀) (hslope₀ : 0 < slope₀) :
    ∃ S_w > 0, ∀ {S_K : ℝ} {a_K K K' K'' : ℝ → ℝ}, S_w < S_K →
      (∀ s ∈ Ico 0 S_K, 0 < a_K s ∧ a_K s ≤ 1) →
      (∀ s ∈ Ico 0 S_K, HasDerivWithinAt K (K' s) (Ico 0 S_K) s) →
      (∀ s ∈ Ico 0 S_K, HasDerivWithinAt K' (K'' s) (Ico 0 S_K) s) →
      1 ≤ K 0 → slope₀ ≤ K' 0 →
      (∀ s ∈ Ico 0 S_K, b₀ * twoPowerMinorant α β₀ (K s) ≤ a_K s * K'' s + K' s) → False := by
  let r : ℝ := 2 / β₀; have hr : 0 < r := div_pos two_pos hβ₀
  let C_r : ℝ := r * (r + 1) / 2 + r / 2; have hCr : 0 < C_r := by positivity
  let η : ℝ := min 1 (min (slope₀ / r) (b₀ * (1 / 2 : ℝ) ^ (1 + α) / C_r))
  have hηp : 0 < η := lt_min zero_lt_one (lt_min (div_pos hslope₀ hr)
    (div_pos (mul_pos hb₀ (Real.rpow_pos_of_pos (by norm_num) _)) hCr))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_sl : r / 2 * η ≤ slope₀ / 2 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) (half_pos hr).le).trans_eq (by field_simp [hr.ne'])
  have hη_Cr : C_r * η ≤ b₀ * (1 / 2 : ℝ) ^ (1 + α) := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _)) hCr.le).trans_eq (mul_div_cancel₀ _ hCr.ne')
  refine ⟨η⁻¹, inv_pos.mpr hηp, fun {S_K a_K K K' K''} hSw_lt ha_K hK' hK'' hK0 hK'0 hineqK ↦ ?_⟩
  let S_w : ℝ := η⁻¹; let w : ℝ → ℝ := fun s ↦ (1 / 2) * (1 - η * s) ^ (-r)
  let w' : ℝ → ℝ := fun s ↦ (r / 2) * η * (1 - η * s) ^ (-r - 1)
  let w'' : ℝ → ℝ := fun s ↦ (r * (r + 1) / 2) * η ^ 2 * (1 - η * s) ^ (-r - 2)
  have hum : ∀ s ∈ Ico 0 S_w, 0 < 1 - η * s ∧ 1 - η * s ≤ 1 := fun s hs ↦
    ⟨sub_pos.mpr (by simpa [S_w, mul_inv_cancel₀ hηp.ne'] using mul_lt_mul_of_pos_left hs.2 hηp),
      sub_le_self _ (mul_nonneg hηp.le hs.1)⟩
  have hlin : ∀ s, HasDerivAt (fun t : ℝ ↦ 1 - η * t) (-η) s := fun s ↦
    (((hasDerivAt_id s).const_mul η).neg.const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (sub_eq_add_neg _ _).symm) |>.congr_deriv (by simp)
  have hwd : ∀ s ∈ Ico 0 S_w, HasDerivAt w (w' s) s := fun s hs ↦
    (((Real.hasDerivAt_rpow_const (p := -r) (Or.inl (hum s hs).1.ne')).comp s
      (hlin s)).const_mul (1 / 2)).congr_deriv (by simp only [w']; ring)
  have hw'd : ∀ s ∈ Ico 0 S_w, HasDerivAt w' (w'' s) s := fun s hs ↦
    (((Real.hasDerivAt_rpow_const (p := -r - 1) (Or.inl (hum s hs).1.ne')).comp s
      (hlin s)).const_mul ((r / 2) * η)).congr_deriv
      (by simp only [w'']; rw [show -r - 1 - 1 = -r - 2 by ring]; ring)
  have hsub : Ico 0 S_w ⊆ Ico 0 S_K := Ico_subset_Ico_right hSw_lt.le
  have hrβ : -r - 2 = -r * (1 + β₀) := by dsimp [r]; field_simp [hβ₀.ne']; ring
  have hw_ge : ∀ s ∈ Ico 0 S_w, 1 / 2 ≤ w s := fun s hs ↦ by
    obtain ⟨hu0, hu1⟩ := hum s hs
    have h1 : 1 ≤ (1 - η * s) ^ (-r) := by
      rw [Real.rpow_neg hu0.le, one_le_inv₀ (Real.rpow_pos_of_pos hu0 r)]
      exact Real.rpow_le_one hu0.le hu1 hr.le
    simp only [w]; linarith
  have hcomp := secondOrder_comparison_of_nonneg (inv_pos.mpr hηp) (a := a_K) (b := fun _ ↦ b₀)
    (N := twoPowerMinorant α β₀) (fun s hs ↦ ⟨(ha_K s (hsub hs)).1, hb₀⟩)
    (strictMonoOn_twoPowerMinorant hα hβ₀) (fun s hs ↦ (hwd s hs).hasDerivWithinAt)
    (fun s hs ↦ (hw'd s hs).hasDerivWithinAt) (fun s hs ↦ (hK' s (hsub hs)).mono hsub)
    (fun s hs ↦ (hK'' s (hsub hs)).mono hsub) (fun s hs ↦ le_trans (by norm_num) (hw_ge s hs))
    (fun s hs ↦ by
      refine ⟨?_, hineqK s (hsub hs)⟩
      obtain ⟨hu0, hu1⟩ := hum s hs; have hu2 := Real.rpow_pos_of_pos hu0 (-r - 2)
      have h1 := mul_le_of_le_one_left (by simp only [w'']; positivity : 0 ≤ w'' s)
        (ha_K s (hsub hs)).2
      have h2 : w'' s ≤ (r * (r + 1) / 2) * η * (1 - η * s) ^ (-r - 2) := by
        simpa [w'', mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith : η ^ 2 ≤ η) (by positivity)) hu2.le
      have h3 : w' s ≤ (r / 2) * η * (1 - η * s) ^ (-r - 2) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)) (by positivity)
      have h4 : a_K s * w'' s + w' s ≤ b₀ * (1 / 2 : ℝ) ^ (1 + α) * (1 - η * s) ^ (-r - 2) :=
        (add_le_add (h1.trans h2) h3).trans ((by simp only [C_r]; ring :
          (r * (r + 1) / 2) * η * (1 - η * s) ^ (-r - 2) +
            (r / 2) * η * (1 - η * s) ^ (-r - 2) = C_r * η * (1 - η * s) ^ (-r - 2)) ▸
          mul_le_mul_of_nonneg_right hη_Cr hu2.le)
      have h5 : (1 / 2 : ℝ) ^ (1 + α) * (1 - η * s) ^ (-r - 2) ≤ twoPowerMinorant α β₀ (w s) := by
        rw [hrβ, Real.rpow_mul hu0.le]
        have hwp : 0 < w s := lt_of_lt_of_le (by norm_num) (hw_ge s hs)
        unfold twoPowerMinorant; split_ifs with hw1
        · have hh : (1 / 2 : ℝ) ^ (1 + α) = (1 / 2 : ℝ) ^ (α - β₀) * (1 / 2 : ℝ) ^ (1 + β₀) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          rw [hh, mul_assoc, ← Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu0.le _)]
          refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num)
            (hw_ge s hs) (by linarith)) (Real.rpow_nonneg hwp.le _)).trans_eq ?_
          rw [← Real.rpow_add hwp]; congr 1; ring
        · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (by norm_num)
            (by norm_num) (by linarith)) (Real.rpow_nonneg (Real.rpow_nonneg hu0.le _) _)).trans_eq
            (Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu0.le _)).symm
      exact h4.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h5 hb₀.le))
    (Or.inl ⟨by simp only [w, mul_zero, sub_zero, Real.one_rpow, mul_one]; linarith,
      by simp only [w', mul_zero, sub_zero, Real.one_rpow, mul_one]; linarith⟩)
  have hw_tend : Tendsto w (𝓝[<] S_w) atTop :=
    ((_root_.tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hr)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨by
        rw [← show 1 - η * S_w = 0 by simp only [S_w, mul_inv_cancel₀ hηp.ne', sub_self]]
        exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
          |>.mono_left nhdsWithin_le_nhds,
        eventually_of_mem (Ioo_mem_nhdsLT (inv_pos.mpr hηp)) fun s hs ↦
          (hum s ⟨hs.1.le, hs.2⟩).1⟩)).const_mul_atTop (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' (𝓝[<] S_w)
    (eventually_of_mem (Ioo_mem_nhdsLT (inv_pos.mpr hηp)) fun s hs ↦ (hcomp.2 s hs).le)
    hw_tend) (K S_w) (((hK' S_w ⟨(inv_pos.mpr hηp).le, hSw_lt⟩).hasDerivAt
      (Ico_mem_nhds (inv_pos.mpr hηp) hSw_lt)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)

private lemma twoPower_rescale_lower {N : ℝ → ℝ} {α β β₀ c₁ ε p : ℝ}
    (hβα : β₀ ≤ α) (hββ : β₀ ≤ β) (hc₁ : 0 < c₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp : 1 / 2 ≤ p)
    (hN_small : ∀ q ∈ Icc 0 1, c₁ * q ^ (1 + α) ≤ N q)
    (hN_large : ∀ q > 1, c₁ * q ^ (1 + β) ≤ N q) :
    c₁ * twoPowerMinorant α β₀ p ≤ ε ^ (-(1 + α)) * N (ε * p) := by
  have hpp : 0 < p := by linarith
  have hcanc : ε ^ (-(1 + α)) * ε ^ (1 + α) = 1 := by
    rw [← Real.rpow_add hε0, neg_add_cancel, Real.rpow_zero]
  by_cases hεp1 : ε * p ≤ 1
  · have hm : twoPowerMinorant α β₀ p ≤ p ^ (1 + α) := by
      unfold twoPowerMinorant; split_ifs with hp1
      · exact le_rfl
      · exact Real.rpow_le_rpow_of_exponent_le (not_le.mp hp1).le (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (hN_small (ε * p) ⟨(mul_pos hε0 hpp).le, hεp1⟩)
      (Real.rpow_nonneg hε0.le (-(1 + α)))
    rw [Real.mul_rpow hε0.le hpp.le] at h1
    exact (mul_le_mul_of_nonneg_left hm hc₁.le).trans
      (h1.trans_eq' (by linear_combination (c₁ * p ^ (1 + α)) * hcanc))
  · push Not at hεp1; have hp1 : 1 < p := by nlinarith
    have h1 := Real.rpow_le_rpow_of_exponent_le hεp1.le (by linarith : 1 + β₀ ≤ 1 + β)
    have h2 := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith : 1 + β₀ ≤ 1 + α)
    have h3 : c₁ * (ε ^ (1 + α) * p ^ (1 + β₀)) ≤ N (ε * p) := by
      have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hpp.le (1 + β₀))
      rw [← Real.mul_rpow hε0.le hpp.le] at this
      exact (mul_le_mul_of_nonneg_left (this.trans h1) hc₁.le).trans (hN_large (ε * p) hεp1)
    rw [show twoPowerMinorant α β₀ p = p ^ (1 + β₀) by unfold twoPowerMinorant; simp [hp1.not_ge]]
    exact (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hε0.le (-(1 + α)))).trans_eq'
      (by linear_combination (c₁ * p ^ (1 + β₀)) * hcanc)

private lemma liouville_blowup_core {T T_J c lam c' c₁ A₁ S_w α β β₀ ε : ℝ}
    {N I I' I'' φ φ' φ'' : ℝ → ℝ} (hα : 0 < α) (hβα : β₀ ≤ α) (hββ : β₀ ≤ β)
    (hc' : 0 < c') (hc₁ : 0 < c₁) (hA₁ : 1 ≤ A₁) (hSw : 0 < S_w) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hT_J : 0 < T_J) (hN_mono : StrictMonoOn N (Ici 0)) (hN_pos : ∀ p > 0, 0 < N p)
    (hN_small : ∀ q ∈ Icc 0 1, c₁ * q ^ (1 + α) ≤ N q) (hN_large : ∀ q > 1, c₁ * q ^ (1 + β) ≤ N q)
    (hI' : ∀ t ∈ Ico 0 T, HasDerivWithinAt I (I' t) (Ico 0 T) t)
    (hI'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt I' (I'' t) (Ico 0 T) t)
    (hI_ge : ∀ t ∈ Ico 0 T, ε ≤ I t ∧ 0 ≤ I' t)
    (hineq : ∀ t ∈ Ico 0 T, c * (1 + t) ^ (-lam) * N (I t) ≤ I'' t + I' t) (hφ'1 : φ' 1 = A₁)
    (hφ_maps : MapsTo φ (Ico 0 T_J) (Ico 0 T))
    (hφd : ∀ t ∈ Ico 0 T_J, HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t)
    (hφ_bnd : ∀ t ∈ Ico 0 T_J, 1 ≤ φ' t ∧ 0 ≤ φ'' t)
    (hc'_le : ∀ t ∈ Ico 0 T_J, c' ≤ c * (1 + φ t) ^ (-lam) * φ' t)
    (hbarrier : ∀ {S_K : ℝ} {a_K K K' K'' : ℝ → ℝ}, S_w < S_K →
      (∀ s ∈ Ico 0 S_K, 0 < a_K s ∧ a_K s ≤ 1) →
      (∀ s ∈ Ico 0 S_K, HasDerivWithinAt K (K' s) (Ico 0 S_K) s) →
      (∀ s ∈ Ico 0 S_K, HasDerivWithinAt K' (K'' s) (Ico 0 S_K) s) →
      1 ≤ K 0 → (c' / A₁) * (1 - Real.exp (-A₁)) * c₁ ≤ K' 0 →
      (∀ s ∈ Ico 0 S_K, c' * c₁ * twoPowerMinorant α β₀ (K s) ≤ a_K s * K'' s + K' s) → False) :
    T_J ≤ (1 + S_w) * ε ^ (-α) := by
  have hε_neg_α : 1 ≤ ε ^ (-α) := by
    rw [Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)]
    exact Real.rpow_le_one hε0.le hε1 hα.le
  by_cases hTJ1 : T_J ≤ 1
  · exact hTJ1.trans
      ((by linarith : (1 : ℝ) ≤ 1 + S_w).trans (le_mul_of_one_le_right (by linarith) hε_neg_α))
  · push Not at hTJ1
    obtain ⟨hJd, hJ_ineq, hJ_ge, hJ1⟩ := liouville_timeChange hT_J hc' hε0 hN_mono
      hN_pos hI' hI'' hI_ge hineq hφ_maps hφd hφ_bnd hc'_le
    obtain ⟨hJ1_gt, hJ'1_ge⟩ := hJ1 hTJ1; let S_K : ℝ := ε ^ α * (T_J - 1)
    have hSK_le : S_K ≤ S_w := by
      by_contra hSw_lt; push Not at hSw_lt
      let ψ : ℝ → ℝ := fun s ↦ 1 + ε ^ (-α) * s; let K : ℝ → ℝ := fun s ↦ ε⁻¹ * I (φ (ψ s))
      let K' : ℝ → ℝ := fun s ↦ ε ^ (-(1 + α)) * (I' (φ (ψ s)) * φ' (ψ s))
      let K'' : ℝ → ℝ := fun s ↦ ε ^ (-(1 + 2 * α)) *
        (I'' (φ (ψ s)) * φ' (ψ s) ^ 2 + I' (φ (ψ s)) * φ'' (ψ s))
      let a_K : ℝ → ℝ := fun s ↦ ε ^ α * (φ' (ψ s))⁻¹
      have hψm : MapsTo ψ (Ico 0 S_K) (Ico 0 T_J) := fun s hs ↦ ⟨by positivity [hs.1], by
        have := mul_lt_mul_of_pos_left hs.2 (Real.rpow_pos_of_pos hε0 (-α))
        rw [← mul_assoc, ← Real.rpow_add hε0, neg_add_cancel, Real.rpow_zero, one_mul] at this
        linarith⟩
      have hψd : ∀ s, HasDerivAt ψ (ε ^ (-α)) s := fun s ↦
        ((((hasDerivAt_id s).const_mul (ε ^ (-α))).const_add 1).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hKd : ∀ s ∈ Ico 0 S_K, HasDerivWithinAt K (K' s) (Ico 0 S_K) s := fun s hs ↦ by
        have hp : ε⁻¹ * ε ^ (-α) = ε ^ (-(1 + α)) := by
          rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε0]; congr 1; ring
        exact ((((hJd (ψ s) (hψm hs)).1.comp s (hψd s).hasDerivWithinAt hψm).const_mul ε⁻¹).congr
          (fun _ _ ↦ rfl) rfl).congr_deriv (by dsimp only [K']; rw [← hp]; ring)
      have hK'd : ∀ s ∈ Ico 0 S_K, HasDerivWithinAt K' (K'' s) (Ico 0 S_K) s := fun s hs ↦ by
        have hp : ε ^ (-(1 + α)) * ε ^ (-α) = ε ^ (-(1 + 2 * α)) := by
          rw [← Real.rpow_add hε0]; congr 1; ring
        exact ((((hJd (ψ s) (hψm hs)).2.comp s (hψd s).hasDerivWithinAt hψm).const_mul
          (ε ^ (-(1 + α)))).congr (fun _ _ ↦ rfl) rfl).congr_deriv
          (by dsimp only [K'']; rw [← hp]; ring)
      have ha_K : ∀ s ∈ Ico 0 S_K, 0 < a_K s ∧ a_K s ≤ 1 := fun s hs ↦ by
        obtain ⟨ha0, ha1, _⟩ := hJ_ineq (ψ s) (hψm hs)
        exact ⟨mul_pos (Real.rpow_pos_of_pos hε0 α) ha0,
          (mul_le_mul (Real.rpow_le_one hε0.le hε1 hα.le) ha1 ha0.le zero_le_one).trans_eq
            (one_mul 1)⟩
      have hK0 : 1 ≤ K 0 := by
        simp only [K, ψ, mul_zero, add_zero]; exact (one_le_inv_mul₀ hε0).mpr hJ1_gt.le
      let c'' := (c' / A₁) * (1 - Real.exp (-A₁))
      have hc'' : 0 < c'' := mul_pos (div_pos hc' (zero_lt_one.trans_le hA₁))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (zero_lt_one.trans_le hA₁))))
      have hcanc : ε ^ (-(1 + α)) * ε ^ (1 + α) = 1 := by
        rw [← Real.rpow_add hε0, neg_add_cancel, Real.rpow_zero]
      have hK'0 : c'' * c₁ ≤ K' 0 := by
        have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hN_small ε
          ⟨hε0.le, hε1⟩) hc''.le).trans (by simpa only [c'', ← hφ'1] using hJ'1_ge))
          (Real.rpow_nonneg hε0.le (-(1 + α)))
        simp only [K', ψ, mul_zero, add_zero]
        exact (by linear_combination -(c'' * c₁) * hcanc :
          c'' * c₁ = ε ^ (-(1 + α)) * (c'' * (c₁ * ε ^ (1 + α)))).le.trans h2
      refine False.elim (hbarrier hSw_lt ha_K hKd hK'd hK0 hK'0 fun s hs ↦ ?_)
      have hN_Ks := twoPower_rescale_lower hβα hββ hc₁ hε0 hε1
        ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans ((one_le_inv_mul₀ hε0).mpr (hJ_ge (ψ s) (hψm hs)).1))
        hN_small hN_large
      have hlhs : c' * c₁ * twoPowerMinorant α β₀ (K s) ≤
          ε ^ (-(1 + α)) * (c' * N (I (φ (ψ s)))) := by
        have h := mul_le_mul_of_nonneg_left hN_Ks hc'.le
        dsimp only [K] at h; rw [mul_inv_cancel_left₀ hε0.ne'] at h; linarith [h]
      have hpow : ε ^ α * ε ^ (-(1 + 2 * α)) = ε ^ (-(1 + α)) := by
        rw [← Real.rpow_add hε0]; congr 1; ring
      have hrhs : ε ^ (-(1 + α)) * ((φ' (ψ s))⁻¹ *
            (I'' (φ (ψ s)) * φ' (ψ s) ^ 2 + I' (φ (ψ s)) * φ'' (ψ s)) +
            I' (φ (ψ s)) * φ' (ψ s)) = a_K s * K'' s + K' s := by
        simp only [a_K, K'', K']
        linear_combination -(I'' (φ (ψ s)) * φ' (ψ s) ^ 2 + I' (φ (ψ s)) * φ'' (ψ s)) *
          (φ' (ψ s))⁻¹ * hpow
      exact hlhs.trans ((mul_le_mul_of_nonneg_left (hJ_ineq (ψ s) (hψm hs)).2.2
        (Real.rpow_nonneg hε0.le (-(1 + α)))).trans_eq hrhs)
    have := mul_le_mul_of_nonneg_left hSK_le (Real.rpow_nonneg hε0.le (-α))
    rw [← mul_assoc, ← Real.rpow_add hε0, neg_add_cancel, Real.rpow_zero, one_mul] at this; linarith

/-- **Li–Zhou lifespan upper bound** for second-order damped inequalities
`c * (1 + t) ^ (-lam) * N (I t) ≤ I'' t + I' t` with `0 ≤ lam ≤ 1`, `c > 0`, two-power
nonlinearity `N`, and initial data `I 0 = ε ∈ (0, ε₀]`, `0 ≤ I' 0`:
`T ≤ C * ε ^ (-(α / (1 - lam)))` when `lam < 1` and `T ≤ Real.exp (C * ε ^ (-α))` when
`lam = 1`. -/
theorem liZhou_blowup_lifespan_le {lam c α β : ℝ} {N : ℝ → ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hc : 0 < c) (hN : IsTwoPowerGrowth N α β) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ T > 0, ∀ I I' I'' : ℝ → ℝ,
      (∀ t ∈ Ico 0 T, HasDerivWithinAt I (I' t) (Ico 0 T) t) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt I' (I'' t) (Ico 0 T) t) →
      (∀ t ∈ Ico 0 T, c * (1 + t) ^ (-lam) * N (I t) ≤ I'' t + I' t) →
      I 0 = ε → 0 ≤ I' 0 →
      if lam < 1 then T ≤ C * ε ^ (-(α / (1 - lam))) else T ≤ Real.exp (C * ε ^ (-α)) := by
  rcases hN with ⟨hα, hβ, hN_mono, hN_deriv, c₁, _, hc₁, _, hN_small, hN_large⟩
  let β₀ : ℝ := min α β; have hβ₀ : 0 < β₀ := lt_min hα hβ
  by_cases hl : lam < 1
  · let μ : ℝ := (1 - lam)⁻¹; have h1lam : 0 < 1 - lam := sub_pos.mpr hl
    have hμ_ge : 1 ≤ μ := one_le_inv₀ h1lam |>.mpr (by linarith)
    let c' : ℝ := c * μ; have hc'_pos : 0 < c' := mul_pos hc (zero_lt_one.trans_le hμ_ge)
    let A₁ : ℝ := μ * 2 ^ (μ - 1)
    have hA₁ : 1 ≤ A₁ :=
      one_le_mul_of_one_le_of_one_le hμ_ge (Real.one_le_rpow one_le_two (by linarith))
    let c'' : ℝ := (c' / A₁) * (1 - Real.exp (-A₁))
    have hc'' : 0 < c'' := mul_pos (div_pos hc'_pos (zero_lt_one.trans_le hA₁))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (zero_lt_one.trans_le hA₁))))
    obtain ⟨S_w, hSw, hbar⟩ := exists_blowup_barrier hα hβ₀ (min_le_left _ _)
      (mul_pos hc'_pos hc₁) (mul_pos hc'' hc₁)
    refine ⟨1, zero_lt_one, (2 + S_w) ^ μ, by positivity,
      fun ε hε T hT I I' I'' hI' hI'' hineq hI0 hI'0 ↦ ?_⟩
    simp only [hl, ↓reduceIte]; have hε0 := hε.1; have hε1 := hε.2
    have hε_neg_α : 1 ≤ ε ^ (-α) := by
      rw [Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)]
      exact Real.rpow_le_one hε0.le hε1 hα.le
    have hI_ge : ∀ t ∈ Ico 0 T, ε ≤ I t ∧ 0 ≤ I' t := fun t ht ↦ hI0 ▸
      (strictMono_of_secondOrder_ineq hT hc (fun p hp ↦ (hN_deriv p hp).1)
        hI' hI'' hineq (hI0.symm ▸ hε0) hI'0).1 t ht
    let T_J : ℝ := (1 + T) ^ (1 - lam) - 1
    let φ : ℝ → ℝ := fun t ↦ (1 + t) ^ μ - 1; let φ' : ℝ → ℝ := fun t ↦ μ * (1 + t) ^ (μ - 1)
    let φ'' : ℝ → ℝ := fun t ↦ μ * (μ - 1) * (1 + t) ^ (μ - 2)
    have hTJ_le := liouville_blowup_core (β₀ := β₀) (T_J := T_J) (φ := φ) (φ' := φ') (φ'' := φ'')
      hα (min_le_left _ _) (min_le_right _ _) hc'_pos hc₁ hA₁ hSw hε0 hε1
      (sub_pos.mpr (Real.one_lt_rpow (by linarith) h1lam)) hN_mono (fun p hp ↦ (hN_deriv p hp).1)
      (fun q hq ↦ (hN_small q hq).1) (fun q hq ↦ (hN_large q hq).1) hI' hI'' hI_ge hineq
      (by dsimp only [φ', A₁]; norm_num)
      (fun t ht ↦ by
        have hr := Real.rpow_lt_rpow (by linarith [ht.1])
          (by linarith [ht.2] : 1 + t < (1 + T) ^ (1 - lam)) (inv_pos.mpr h1lam)
        rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ h1lam.ne', Real.rpow_one] at hr
        exact ⟨sub_nonneg.mpr (Real.one_le_rpow (by linarith [ht.1]) (inv_pos.mpr h1lam).le),
          by linarith⟩)
      (fun t ht ↦ by
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
          ((hasDerivAt_id t).const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact ⟨(((Real.hasDerivAt_rpow_const (p := μ) (Or.inl h1t.ne')).comp t hlin).sub_const 1)
          |>.congr_deriv (by simp [φ']),
          ((((Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl h1t.ne')).comp t hlin).const_mul μ)
            |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (by simp only [φ'']; rw [show μ - 1 - 1 = μ - 2 by ring]; ring)⟩)
      (fun t ht ↦ ⟨one_le_mul_of_one_le_of_one_le hμ_ge (Real.one_le_rpow (by linarith [ht.1])
        (by linarith)), mul_nonneg (mul_nonneg (inv_pos.mpr h1lam).le (by linarith))
          (Real.rpow_nonneg (by linarith [ht.1]) _)⟩)
      (fun t ht ↦ by
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have hexp : μ * (-lam) + (μ - 1) = 0 := by
          dsimp [μ]; linear_combination inv_mul_cancel₀ h1lam.ne'
        rw [show 1 + φ t = (1 + t) ^ μ by simp [φ], ← Real.rpow_mul h1t.le]
        exact le_of_eq <| by
          calc
            c' = c * μ * (1 + t) ^ (μ * (-lam) + (μ - 1)) := by rw [hexp, Real.rpow_zero, mul_one]
            _ = c * (1 + t) ^ (μ * (-lam)) * φ' t := by
              rw [Real.rpow_add h1t]; simp only [φ']; ring)
      (fun hSw' haK hKd hK'd hK0 hK'0 hk ↦
        hbar hSw' haK hKd hK'd hK0 (by simpa [c', c''] using hK'0) hk)
    have h1T_le : (1 + T) ^ (1 - lam) ≤ (2 + S_w) * ε ^ (-α) := by
      have : 1 + T_J ≤ 1 + (1 + S_w) * ε ^ (-α) := by linarith
      simpa [T_J] using this.trans (by linarith [hε_neg_α])
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1T_le (inv_pos.mpr h1lam).le
    rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ h1lam.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le,
      show -α * (1 - lam)⁻¹ = -(α / (1 - lam)) by ring] at hpow; linarith
  · have hl1 : lam = 1 := le_antisymm hlam₁ (not_lt.mp hl); subst hl1
    have hA₁ : 1 ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
    let c'' : ℝ := (c / Real.exp 1) * (1 - Real.exp (-Real.exp 1))
    have hc'' : 0 < c'' := mul_pos (div_pos hc (Real.exp_pos 1))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos 1))))
    obtain ⟨S_w, hSw, hbar⟩ := exists_blowup_barrier hα hβ₀ (min_le_left _ _)
      (mul_pos hc hc₁) (mul_pos hc'' hc₁)
    refine ⟨1, zero_lt_one, 1 + S_w, by positivity,
      fun ε hε T hT I I' I'' hI' hI'' hineq hI0 hI'0 ↦ ?_⟩
    simp only [lt_irrefl, ↓reduceIte]; have hε0 := hε.1; have hε1 := hε.2
    have hI_ge : ∀ t ∈ Ico 0 T, ε ≤ I t ∧ 0 ≤ I' t := fun t ht ↦ hI0 ▸
      (strictMono_of_secondOrder_ineq hT hc (fun p hp ↦ (hN_deriv p hp).1)
        hI' hI'' hineq (hI0.symm ▸ hε0) hI'0).1 t ht
    let T_J : ℝ := Real.log (1 + T)
    have hTJ_le := liouville_blowup_core (β₀ := β₀) (T_J := T_J) (φ := fun t ↦ Real.exp t - 1)
      (φ' := Real.exp) (φ'' := Real.exp) hα (min_le_left _ _) (min_le_right _ _) hc hc₁ hA₁
      hSw hε0 hε1 (Real.log_pos (by linarith)) hN_mono (fun p hp ↦ (hN_deriv p hp).1)
      (fun q hq ↦ (hN_small q hq).1) (fun q hq ↦ (hN_large q hq).1) hI' hI'' hI_ge hineq rfl
      (fun t ht ↦ ⟨sub_nonneg.mpr (Real.one_le_exp ht.1), by
        have := Real.exp_lt_exp.mpr ht.2; rw [Real.exp_log (by linarith)] at this; linarith⟩)
      (fun t _ ↦ ⟨(Real.hasDerivAt_exp t).sub_const 1, Real.hasDerivAt_exp t⟩)
      (fun t ht ↦ ⟨Real.one_le_exp ht.1, (Real.exp_pos t).le⟩)
      (fun t _ ↦ by rw [show 1 + (Real.exp t - 1) = Real.exp t by ring, Real.rpow_neg_one,
          mul_assoc, inv_mul_cancel₀ (Real.exp_pos t).ne', mul_one])
      (fun hSw' haK hKd hK'd hK0 hK'0 hk ↦
        hbar hSw' haK hKd hK'd hK0 (by simpa [c''] using hK'0) hk)
    have h1T_le : 1 + T ≤ Real.exp ((1 + S_w) * ε ^ (-α)) := by
      simpa [T_J, Real.exp_log (by linarith : 0 < 1 + T)] using Real.exp_le_exp.mpr hTJ_le
    linarith

/-- **Non-existence of global Li–Zhou solutions** on `[0, ∞)` for arbitrary `ε > 0`. -/
theorem not_global_liZhou_blowup {lam c α β ε : ℝ} {N I I' I'' : ℝ → ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hc : 0 < c) (hN : IsTwoPowerGrowth N α β)
    (hε : 0 < ε) (hI' : ∀ t ∈ Ici 0, HasDerivWithinAt I (I' t) (Ici 0) t)
    (hI'' : ∀ t ∈ Ici 0, HasDerivWithinAt I' (I'' t) (Ici 0) t)
    (hineq : ∀ t ∈ Ici 0, c * (1 + t) ^ (-lam) * N (I t) ≤ I'' t + I' t)
    (hI0 : I 0 = ε) (hI'0 : 0 ≤ I' 0) : False := by
  obtain ⟨ε₀, hε₀, C, _, hbound⟩ := liZhou_blowup_lifespan_le hlam₀ hlam₁ hc hN
  let ε₁ : ℝ := min ε ε₀; have hε₁ : ε₁ ∈ Ioc 0 ε₀ := ⟨lt_min hε hε₀, min_le_right _ _⟩
  let B : ℝ := if lam < 1 then C * ε₁ ^ (-(α / (1 - lam))) else Real.exp (C * ε₁ ^ (-α))
  let T : ℝ := max B 0 + 1; have hT : 0 < T := by linarith [le_max_right B 0]
  have hIm := strictMono_of_secondOrder_ineq hT hc (fun p hp ↦ (hN.2.2.2.1 p hp).1)
    (fun t ht ↦ (hI' t ht.1).mono Ico_subset_Ici_self)
    (fun t ht ↦ (hI'' t ht.1).mono Ico_subset_Ici_self)
    (fun t ht ↦ hineq t ht.1) (hI0.symm ▸ hε) hI'0
  let I₀ : ℝ → ℝ := fun t ↦ I t - (ε - ε₁)
  have hI₀_ineq : ∀ t ∈ Ico 0 T, c * (1 + t) ^ (-lam) * N (I₀ t) ≤ I'' t + I' t := fun t ht ↦ by
    have hIt : ε ≤ I t := hI0 ▸ (hIm.1 t ht).1
    have hnn : 0 ≤ I₀ t := by simp only [I₀]; linarith [min_le_left ε ε₀, hε₁.1]
    have hle : I₀ t ≤ I t := by simp only [I₀]; linarith [min_le_left ε ε₀]
    exact (mul_le_mul_of_nonneg_left (hN.2.2.1.monotoneOn hnn (hnn.trans hle) hle)
      (mul_nonneg hc.le (Real.rpow_nonneg (by linarith [ht.1]) _))).trans (hineq t ht.1)
  have hB := hbound ε₁ hε₁ T hT I₀ I' I''
    (fun t ht ↦ ((hI' t ht.1).mono Ico_subset_Ici_self).sub_const _)
    (fun t ht ↦ (hI'' t ht.1).mono Ico_subset_Ici_self) hI₀_ineq (by simp [I₀, hI0]) hI'0
  have hTB : T ≤ B := by
    by_cases hl : lam < 1 <;> simp only [B, hl, ↓reduceIte] at hB ⊢ <;> exact hB
  linarith [le_max_left B 0]

end LiZhouBlowup

/-! ### 4. Active witnesses and nonnegativity sharpness -/

section Witnesses

/-- Concrete two-power nonlinearity `p ↦ p ^ 3 / (1 + p)` with `(α, β) = (2, 1)` (`β < α`). -/
theorem isTwoPowerGrowth_cube_div_one_add : IsTwoPowerGrowth (fun p : ℝ ↦ p ^ 3 / (1 + p)) 2 1 := by
  have hd : ∀ p : ℝ, 0 < p → HasDerivAt (fun x : ℝ ↦ x ^ 3 / (1 + x))
      ((3 * p ^ 2 * (1 + p) - p ^ 3) / (1 + p) ^ 2) p := fun p hp ↦ by
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 p :=
      ((hasDerivAt_id p).const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact (((hasDerivAt_pow 3 p).div hden (by linarith)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [mul_one])
  have hd_pos : ∀ p : ℝ, 0 < p → 0 < (3 * p ^ 2 * (1 + p) - p ^ 3) / (1 + p) ^ 2 := fun p hp ↦ by
    rw [show 3 * p ^ 2 * (1 + p) - p ^ 3 = p ^ 2 * (3 + 2 * p) by ring]; positivity
  refine ⟨by norm_num, by norm_num, strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      (f' := fun p : ℝ ↦ (3 * p ^ 2 * (1 + p) - p ^ 3) / (1 + p) ^ 2)
      (fun p hp ↦ (((continuous_pow 3).continuousAt).div (continuousAt_const.add continuousAt_id)
        (by simpa using (by linarith [Set.mem_Ici.mp hp] : (1 + p : ℝ) ≠ 0))).continuousWithinAt)
      (fun p hp ↦ by rw [interior_Ici] at hp; exact (hd p hp).hasDerivWithinAt)
      (fun p hp ↦ by rw [interior_Ici] at hp; exact hd_pos p hp),
    fun p hp ↦ ⟨div_pos (pow_pos hp 3) (by linarith), _, hd p hp, hd_pos p hp⟩,
    1 / 2, 1, by norm_num, by norm_num, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [show (1 + 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact ⟨by rw [le_div_iff₀ (by linarith [hp.1])]; linarith
        [mul_le_mul_of_nonneg_left (by linarith [hp.2] : 1 + p ≤ 2) (pow_nonneg hp.1 3)],
      by rw [one_mul, div_le_iff₀ (by linarith [hp.1])]; nlinarith [pow_nonneg hp.1 3, hp.1]⟩
  · rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg p],
      by rw [one_mul, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg p]⟩

/-- Concrete quadratic witness `p ↦ p ^ 2` satisfying `ODE.IsTwoPowerGrowth` with `(1, 1)`. -/
theorem isTwoPowerGrowth_sq : IsTwoPowerGrowth (fun p : ℝ ↦ p ^ 2) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun x hx y hy hxy ↦ pow_lt_pow_left₀ hxy hx (by norm_num),
    fun p hp ↦ ⟨sq_pos_of_pos hp, 2 * p, by simpa using hasDerivAt_pow 2 p, by linarith⟩,
    1, 1, zero_lt_one, zero_lt_one, fun p _ ↦ ?_, fun p _ ↦ ?_⟩ <;>
    exact (by rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_mul]
              exact ⟨le_rfl, le_rfl⟩)

/-- Concrete polynomial witness for `ODE.secondOrder_secondDeriv_pos` with non-constant
coefficient `a(t) = t ^ 2 - t + 1`, `c = 2`, `N(p) = p`, and `h(t) = t ^ 2 + 1`. -/
theorem exists_secondOrder_secondDeriv_pos_witness :
    ∃ a h h' h'' : ℝ → ℝ, (∀ t ∈ Ico (0 : ℝ) 1, 0 < a t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt h (h' t) (Ico 0 1) t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt h' (h'' t) (Ico 0 1) t) ∧
      0 < h 0 ∧ h' 0 = 0 ∧ (∀ t ∈ Ico (0 : ℝ) 1, a t * h'' t + h' t = 2 * h t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, 0 < h'' t) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < h' t) := by
  let a : ℝ → ℝ := fun t ↦ t ^ 2 - t + 1; let h : ℝ → ℝ := fun t ↦ t ^ 2 + 1
  let h' : ℝ → ℝ := fun t ↦ 2 * t; let h'' : ℝ → ℝ := fun _ ↦ 2
  have ha : ∀ t ∈ Ico (0 : ℝ) 1, 0 < a t := fun t _ ↦ by
    nlinarith [sq_nonneg (t - 1 / 2), show t ^ 2 - t + 1 = (t - 1 / 2) ^ 2 + 3 / 4 by ring]
  have hh' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt h (h' t) (Ico 0 1) t := fun t _ ↦ by
    simpa [h, h'] using ((hasDerivAt_pow 2 t).add_const 1).hasDerivWithinAt
  have hh'' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt h' (h'' t) (Ico 0 1) t := fun t _ ↦ by
    simpa [h', h''] using ((hasDerivAt_id t).const_mul 2).hasDerivWithinAt
  have hres := secondOrder_secondDeriv_pos zero_lt_one two_pos ha
    (fun p hp ↦ ⟨hp, 1, hasDerivAt_id p, zero_lt_one⟩) hh' hh''
    (by simp [h]) (by simp [h']) (fun t _ ↦ by simp only [a, h, h', h'']; ring)
  exact ⟨a, h, h', h'', ha, hh', hh'', by simp [h], by simp [h'],
    fun t _ ↦ by simp only [a, h, h', h'']; ring, hres.1, hres.2.1⟩

/-- Concrete exact-exponent blow-up witness `I(t) = (ε⁻¹ - t)⁻¹` on `[0, ε⁻¹)` for every
`ε > 0`, solving `I(t) ^ 2 ≤ I''(t) + I'(t)` with `I(0) = ε`, `I'(0) = ε ^ 2 > 0`, and
`I(t) → +∞` as `t → (ε⁻¹)⁻`. -/
theorem exists_liZhou_blowup_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ I I' I'' : ℝ → ℝ, 0 < ε⁻¹ ∧
      (∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt I (I' t) (Ico 0 ε⁻¹) t) ∧
      (∀ t ∈ Ico 0 ε⁻¹, HasDerivWithinAt I' (I'' t) (Ico 0 ε⁻¹) t) ∧
      (∀ t ∈ Ico 0 ε⁻¹, (1 : ℝ) * (1 + t) ^ (-(0 : ℝ)) * (I t) ^ 2 ≤ I'' t + I' t) ∧
      I 0 = ε ∧ 0 ≤ I' 0 ∧ Tendsto I (𝓝[<] ε⁻¹) atTop := by
  let I : ℝ → ℝ := fun t ↦ (ε⁻¹ - t)⁻¹; let I' : ℝ → ℝ := fun t ↦ ((ε⁻¹ - t) ^ 2)⁻¹
  let I'' : ℝ → ℝ := fun t ↦ 2 * ((ε⁻¹ - t) ^ 3)⁻¹
  have hlin : ∀ t ∈ Ico 0 ε⁻¹, HasDerivAt (fun s : ℝ ↦ ε⁻¹ - s) (-1) t ∧ ε⁻¹ - t ≠ 0 :=
    fun t ht ↦ ⟨((hasDerivAt_id t).neg.const_add ε⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (sub_eq_add_neg _ _).symm), sub_ne_zero.mpr ht.2.ne'⟩
  refine ⟨I, I', I'', inv_pos.mpr hε,
    fun t ht ↦ (((hlin t ht).1.inv (hlin t ht).2).congr_deriv
      (by simp [I', neg_neg, one_div])).hasDerivWithinAt,
    fun t ht ↦ ?_, fun t ht ↦ ?_, by simp [I], by positivity, ?_⟩
  · have hsub := (hlin t ht).2
    have hsq := (((hlin t ht).1.pow 2).inv (pow_ne_zero 2 hsub)).hasDerivWithinAt (s := Ico 0 ε⁻¹)
    have hd_eq : -(2 * (ε⁻¹ - t) ^ (2 - 1) * (-1)) / ((ε⁻¹ - t) ^ 2) ^ 2 = I'' t := by
      simp only [I'']; rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, mul_neg_one, neg_neg,
        show ((ε⁻¹ - t) ^ 2) ^ 2 = (ε⁻¹ - t) * (ε⁻¹ - t) ^ 3 by ring,
        div_eq_mul_inv, mul_inv, ← mul_assoc]
      have : 2 * (ε⁻¹ - t) * (ε⁻¹ - t)⁻¹ = 2 := by rw [mul_assoc, mul_inv_cancel₀ hsub, mul_one]
      rw [this]
    exact hsq.congr_deriv (by simpa using hd_eq)
  · have hsub : 0 < ε⁻¹ - t := sub_pos.mpr ht.2
    have heq1 : (1 : ℝ) * (1 + t) ^ (-(0 : ℝ)) * (I t) ^ 2 = ((ε⁻¹ - t) ^ 2)⁻¹ := by
      simp [I, inv_pow]
    have hpos : 0 < 2 * ((ε⁻¹ - t) ^ 3)⁻¹ := by positivity
    rw [heq1]; linarith
  · refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_of_mem self_mem_nhdsWithin fun t ht ↦ sub_pos.mpr ht⟩)
    rw [← sub_self ε⁻¹]; exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds

/-- Sharpness counterexample showing nonnegativity `0 ≤ h` cannot be omitted in
`ODE.secondOrder_comparison_of_nonneg`: with `T = 2 / 3`, `a ≡ 1`, `b ≡ 2000`, `N(p) = p ^ 2`,
`h(t) = -1 / 4 + 2 * t ^ 2 - 2 * t ^ 3`, and `k ≡ 0`, all remaining hypotheses hold yet both
`h' (3 / 5) > k' (3 / 5)` and `h (3 / 5) > k (3 / 5)`. -/
theorem exists_secondOrder_comparison_neg_counterexample :
    let T : ℝ := 2 / 3; let a : ℝ → ℝ := fun _ ↦ 1; let b : ℝ → ℝ := fun _ ↦ 2000
    let N : ℝ → ℝ := fun p ↦ p ^ 2; let h : ℝ → ℝ := fun t ↦ -1 / 4 + 2 * t ^ 2 - 2 * t ^ 3
    let h' : ℝ → ℝ := fun t ↦ 4 * t - 6 * t ^ 2; let h'' : ℝ → ℝ := fun t ↦ 4 - 12 * t
    let k : ℝ → ℝ := fun _ ↦ 0
    0 < T ∧ (∀ t ∈ Ico 0 T, 0 < a t ∧ 0 < b t) ∧ StrictMonoOn N (Ici 0) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt h' (h'' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt k 0 (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun _ ↦ (0 : ℝ)) 0 (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, a t * h'' t + h' t ≤ b t * N (h t) ∧ b t * N (k t) ≤ a t * 0 + 0) ∧
      (h 0 < k 0 ∧ h' 0 ≤ 0) ∧ ¬ (∀ t ∈ Ioo 0 T, h' t < 0) ∧ ¬ (∀ t ∈ Ioo 0 T, h t < k t) := by
  intro T a b N h h' h'' k
  refine ⟨by norm_num, fun _ _ ↦ ⟨zero_lt_one, by norm_num⟩,
    fun x hx y hy hxy ↦ pow_lt_pow_left₀ hxy hx (by norm_num),
    fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
    fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
    fun t ht ↦ ⟨?_, by simp [N, k]⟩, ⟨by norm_num [h, k], by norm_num [h']⟩, ?_, ?_⟩
  · exact (((((hasDerivAt_pow 2 t).const_mul 2).const_add (-1 / 4)).sub
      ((hasDerivAt_pow 3 t).const_mul 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [h, Pi.sub_apply])).congr_deriv
      (by norm_num; ring) |>.hasDerivWithinAt
  · exact ((((hasDerivAt_id t).const_mul 4).sub
      ((hasDerivAt_pow 2 t).const_mul 6)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [h', Pi.sub_apply, id_eq])).congr_deriv
      (by norm_num; ring) |>.hasDerivWithinAt
  · simp only [a, b, N, h, h', h'', one_mul]
    rcases le_or_gt (2 / 5 : ℝ) t with ht_ge | ht_lt
    · exact (by nlinarith [ht_ge] : 4 - 12 * t + (4 * t - 6 * t ^ 2) ≤ 0).trans
        (mul_nonneg (by norm_num) (sq_nonneg _))
    · have hfact : 24 / 125 - (2 * t ^ 2 - 2 * t ^ 3) =
          (2 / 5 - t) * (12 / 25 + 6 / 5 * t - 2 * t ^ 2) := by ring
      have hle : 2 * t ^ 2 - 2 * t ^ 3 ≤ 24 / 125 := by
        linarith [mul_nonneg (by linarith : 0 ≤ 2 / 5 - t)
          (by nlinarith [ht.1, ht_lt] : 0 ≤ 12 / 25 + 6 / 5 * t - 2 * t ^ 2)]
      have hneg : -1 / 4 + 2 * t ^ 2 - 2 * t ^ 3 ≤ -29 / 500 := by linarith
      have hsq : (29 / 500 : ℝ) ^ 2 ≤ (-1 / 4 + 2 * t ^ 2 - 2 * t ^ 3) ^ 2 := by nlinarith
      nlinarith [ht.1]
  · intro hall; have := hall (3 / 5) ⟨by norm_num, by norm_num [T]⟩; norm_num [h'] at this
  · intro hall; have := hall (3 / 5) ⟨by norm_num, by norm_num [T]⟩; norm_num [h, k] at this

end Witnesses

end ODE

end
