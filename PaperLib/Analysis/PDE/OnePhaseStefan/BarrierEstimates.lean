/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.LayerRepresentation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parabolic Supersolution Barrier Estimates and Horizon Continuation for Stefan Volterra Pairs

Finite-horizon parabolic supersolution minimum principle, uniform horizon-independent front-gradient
estimates via linear barriers, and global continuation across nested horizons into a classical
solution `PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s` (under standard Lean axioms):

1. **Supersolution minimum principle and positivity** (`stefanSlab_nonneg_of_supersolution`,
   `stefanLayerTemp_nonneg_and_monotone`): under `u₀ ≥ 0` and `q ≥ 0`, `stefanLayerTemp ≥ 0` on
   `PDE.stefanSlab s 0 T`, `v ≤ 0`, and `s ≥ s₀` on `[0, T]`.
2. **Global time-independent front-gradient bound** (`abs_v_le_of_volterraPair`): comparing against
   `M₁ * (s t - x)` (`M₁ = max G (max B 0)`) bounds `|v t| ≤ M₁` uniformly on `[0, T]` with zero
   dependence on `T`.
3. **Global horizon continuation** (`stefanLayerGradient`,
   `exists_isOnePhaseStefanSolution_of_volterraFamily`): extending compatible finite-horizon
   Volterra pairs `(v_n, s_n)` across `[0, n + 1]` to `[0, ∞)`.

## Main declarations

- `PaperLib.PDE.stefanLayerGradient`,
  `PaperLib.PDE.stefanSlab_nonneg_of_supersolution`.
- `PaperLib.PDE.stefanLayerTemp_nonneg_and_monotone`,
  `PaperLib.PDE.abs_v_le_of_volterraPair`.
- `PaperLib.PDE.exists_isOnePhaseStefanSolution_of_volterraFamily`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Parabolic Supersolution Minimum Principle and Horizon-Independent Bounds -/

/-- Piecewise spatial gradient of the Stefan thermal layer potential, extending
`stefanLayerTempX` continuously to `-q t` at `x = 0` and `v t` at `x = s t`. -/
noncomputable def stefanLayerGradient (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x ≤ 0 then -q t else if s t ≤ x then v t else stefanLayerTempX T s₀ u₀ q s v x t

/-- Definitional unfolding of `stefanLayerGradient`. -/
theorem stefanLayerGradient_def (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) :
    stefanLayerGradient T s₀ u₀ q s v x t =
      if x ≤ 0 then -q t else if s t ≤ x then v t else stefanLayerTempX T s₀ u₀ q s v x t := by rfl


private theorem finset_interval_induction {P : ℝ → ℝ → Prop} (D : Finset ℝ)
    (hrefl : ∀ a : ℝ, 0 ≤ a → P a a)
    (hstep : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → (∀ τ ∈ Set.Ioo a b, τ ∉ D) → P a b)
    (htrans : ∀ ⦃a c b : ℝ⦄, 0 ≤ a → a ≤ c → c ≤ b → P a c → P c b → P a b) :
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P a b := by
  classical
  have hmain : ∀ (n : ℕ) ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (D.filter fun τ ↦ a < τ ∧ τ < b).card = n → P a b := by
    intro n
    refine Nat.strong_induction_on n fun n ih a b ha hab hcard ↦ ?_
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hrefl a ha
    · set B : Finset ℝ := D.filter fun τ ↦ a < τ ∧ τ < b
      rcases B.eq_empty_or_nonempty with hemp | ⟨c, hc⟩
      · refine hstep ha hlt fun τ hτ htD ↦ ?_
        have hmem : τ ∈ B := Finset.mem_filter.mpr ⟨htD, hτ.1, hτ.2⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty τ hmem
      · obtain ⟨_, hac, hcb⟩ := Finset.mem_filter.mp hc
        let B₁ : Finset ℝ := D.filter fun τ ↦ a < τ ∧ τ < c
        let B₂ : Finset ℝ := D.filter fun τ ↦ c < τ ∧ τ < b
        have hlt₁ : B₁.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, ?_⟩)
          · obtain ⟨hτD, h1, h2⟩ := Finset.mem_filter.mp hτ
            exact Finset.mem_filter.mpr ⟨hτD, h1, h2.trans hcb⟩
          · intro heq
            exact (lt_irrefl c) (Finset.mem_filter.mp (heq ▸ hc)).2.2
        have hlt₂ : B₂.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, ?_⟩)
          · obtain ⟨hτD, h1, h2⟩ := Finset.mem_filter.mp hτ
            exact Finset.mem_filter.mpr ⟨hτD, hac.trans h1, h2⟩
          · intro heq
            exact (lt_irrefl c) (Finset.mem_filter.mp (heq ▸ hc)).2.1
        exact htrans ha hac.le hcb.le (ih B₁.card hlt₁ ha hac.le rfl)
          (ih B₂.card hlt₂ (ha.trans hac.le) hcb.le rfl)
  exact fun a b ha hab ↦ hmain _ ha hab rfl

/-- General parabolic supersolution minimum principle on `PDE.stefanSlab s t₁ t₂` (`t₁ < t₂`). -/
theorem stefanSlab_nonneg_of_supersolution {s : ℝ → ℝ} {w wx wxx wt : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ < t₂)
    (hs_cont : ContinuousOn s (Set.Icc t₁ t₂))
    (hs_pos : ∀ t ∈ Set.Icc t₁ t₂, 0 < s t)
    (hw_cont : ContinuousOn (Function.uncurry w) (PDE.stefanSlab s t₁ t₂))
    (hw_init : ∀ x ∈ Set.Icc 0 (s t₁), 0 ≤ w x t₁)
    (hw_right : ∀ t ∈ Set.Ioc t₁ t₂, 0 ≤ w (s t) t)
    (hw_left : ∀ t ∈ Set.Ioc t₁ t₂, ∃ w0' ≤ 0,
      HasDerivWithinAt (fun y ↦ w y t) w0' (Set.Icc 0 (s t)) 0)
    (hw_pde : ∀ t ∈ Set.Ioc t₁ t₂, ∀ x ∈ Set.Ioo 0 (s t),
      HasDerivAt (fun y ↦ w y t) (wx x t) x ∧
      HasDerivAt (fun y ↦ wx y t) (wxx x t) x ∧
      HasDerivWithinAt (fun τ ↦ w x τ) (wt x t) (Set.Icc t₁ t) t ∧
      wxx x t ≤ wt x t) :
    ∀ p ∈ PDE.stefanSlab s t₁ t₂, 0 ≤ w p.1 p.2 := by
  have hK_comp : IsCompact (PDE.stefanSlab s t₁ t₂) := PDE.isCompact_stefanSlab ht₁₂.le hs_cont
  obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr ht₁₂.le⟩ hs_cont
  set S_max : ℝ := s tmax
  intro p₀ hp₀
  refine nonneg_of_forall_pos_ge_neg_mul (C := S_max + (p₀.2 - t₁)) fun ε hε ↦ ?_
  let φ : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 + ε * ((p.2 - t₁) - p.1)
  have hφ_cont : ContinuousOn φ (PDE.stefanSlab s t₁ t₂) :=
    hw_cont.add
      (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_const).sub continuousOn_fst))
  obtain ⟨⟨xs, ts⟩, hmem_s, hmin_s⟩ := hK_comp.exists_isMinOn ⟨p₀, hp₀⟩ hφ_cont
  obtain ⟨hts_Icc, hxs_nn, hxs_le_s⟩ : ts ∈ Set.Icc t₁ t₂ ∧ 0 ≤ xs ∧ xs ≤ s ts := hmem_s
  have hφ_le : φ (xs, ts) ≤ φ p₀ := isMinOn_iff.mp hmin_s p₀ hp₀
  have hxs_le_S : xs ≤ S_max := hxs_le_s.trans (isMaxOn_iff.mp htmax ts hts_Icc)
  have hφ_ge : -ε * S_max ≤ φ (xs, ts) := by
    rcases eq_or_lt_of_le hts_Icc.1 with hts_eq | hts_gt
    · rw [← hts_eq] at hxs_le_s ⊢
      have hw0 := hw_init xs ⟨hxs_nn, hxs_le_s⟩
      dsimp only [φ]
      nlinarith
    · rcases eq_or_lt_of_le hxs_le_s with hxs_eq | hxs_lt
      · rw [hxs_eq]
        have hws := hw_right ts ⟨hts_gt, hts_Icc.2⟩
        have hs_le : s ts ≤ S_max := isMaxOn_iff.mp htmax ts hts_Icc
        dsimp only [φ]
        nlinarith [hs_le]
      · rcases eq_or_lt_of_le hxs_nn with hxs0 | hxs_pos
        · exfalso
          rw [← hxs0] at hmin_s
          obtain ⟨w0', hw0'_le, hdw0⟩ := hw_left ts ⟨hts_gt, hts_Icc.2⟩
          have hmin_x : IsMinOn (fun y ↦ φ (y, ts)) (Set.Icc 0 (s ts)) 0 :=
            fun y hy ↦ isMinOn_iff.mp hmin_s (y, ts) ⟨hts_Icc, hy⟩
          have hd_lin : HasDerivAt (fun y : ℝ ↦ ε * ((ts - t₁) - y)) (-ε) 0 := by
            have h1 := (((hasDerivAt_id' (0 : ℝ)).const_sub (ts - t₁)).const_mul ε)
            refine h1.congr_deriv ?_
            ring
          have hd_tot := hdw0.add hd_lin.hasDerivWithinAt
          have hnn := derivWithin_Icc_left_nonneg_of_isMinOn (hs_pos ts hts_Icc) hmin_x hd_tot
          linarith
        · exfalso
          have hmin_x : IsMinOn (fun y ↦ φ (y, ts)) (Set.Ioo 0 (s ts)) xs :=
            fun y hy ↦ isMinOn_iff.mp hmin_s (y, ts) ⟨hts_Icc, hy.1.le, hy.2.le⟩
          have hd_x : ∀ y ∈ Set.Ioo 0 (s ts),
              HasDerivAt (fun z ↦ φ (z, ts)) (wx y ts - ε) y := by
            intro y hy
            have h1 := (hw_pde ts ⟨hts_gt, hts_Icc.2⟩ y hy).1
            have h2 := (((hasDerivAt_id' y).const_sub (ts - t₁)).const_mul ε)
            refine (h1.add h2).congr_deriv ?_
            ring
          have hd_xx : HasDerivAt (fun y ↦ wx y ts - ε) (wxx xs ts) xs := by
            simpa using (hw_pde ts ⟨hts_gt, hts_Icc.2⟩ xs ⟨hxs_pos, hxs_lt⟩).2.1.sub_const ε
          have hxx_nn := second_deriv_nonneg_of_isMinOn_Ioo ⟨hxs_pos, hxs_lt⟩ hmin_x hd_x hd_xx
          obtain ⟨δ_t, hδ_t, hs_osc⟩ := Metric.continuousWithinAt_iff.mp (hs_cont ts hts_Icc)
            (s ts - xs) (sub_pos.mpr hxs_lt)
          set η_t : ℝ := min ((ts - t₁) / 2) (δ_t / 2)
          have hη_t : 0 < η_t := lt_min (half_pos (sub_pos.mpr hts_gt)) (half_pos hδ_t)
          have ht_lo : ts - η_t < ts := by linarith
          have hsub_t : Set.Icc (ts - η_t) ts ⊆ Set.Icc t₁ ts :=
            fun τ hτ ↦ ⟨by linarith [min_le_left ((ts - t₁) / 2) (δ_t / 2), hτ.1], hτ.2⟩
          have hmin_t : IsMinOn (fun τ ↦ φ (xs, τ)) (Set.Icc (ts - η_t) ts) ts := by
            intro τ hτ
            have hτ_Icc : τ ∈ Set.Icc t₁ t₂ := ⟨(hsub_t hτ).1, hτ.2.trans hts_Icc.2⟩
            have hd_τ : dist τ ts < δ_t := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
              linarith [min_le_right ((ts - t₁) / 2) (δ_t / 2), hτ.1]
            have hosc := hs_osc hτ_Icc hd_τ
            rw [Real.dist_eq] at hosc
            have hxs_le_sτ : xs ≤ s τ := by linarith [(abs_lt.mp hosc).1]
            exact isMinOn_iff.mp hmin_s (xs, τ) ⟨hτ_Icc, hxs_pos.le, hxs_le_sτ⟩
          obtain ⟨_, _, hdt_w, hpde_ineq⟩ :=
            hw_pde ts ⟨hts_gt, hts_Icc.2⟩ xs ⟨hxs_pos, hxs_lt⟩
          have hd_lin_t : HasDerivAt (fun τ : ℝ ↦ ε * ((τ - t₁) - xs)) ε ts := by
            have h1 := ((((hasDerivAt_id' ts).sub_const t₁).sub_const xs).const_mul ε)
            refine h1.congr_deriv ?_
            ring
          have hd_tot_t := (hdt_w.mono hsub_t).add hd_lin_t.hasDerivWithinAt
          have ht_np := derivWithin_Icc_right_nonpos_of_isMinOn ht_lo hmin_t hd_tot_t
          linarith
  dsimp only [φ] at hφ_le hφ_ge
  nlinarith [hp₀.2.1]

/-- **Finite-horizon minimum principle**: under `u₀ ≥ 0` on `[0, s₀]` and `q ≥ 0` on `[0, T]`,
`stefanLayerTemp T s₀ u₀ q s v ≥ 0` on `PDE.stefanSlab s 0 T`, `v ≤ 0` on `[0, T]`, and
`s₀ ≤ s t` on `[0, T]`. -/
theorem stefanLayerTemp_nonneg_and_monotone {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hq_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ q t)
    (hp : IsHorizonVolterraPair T s₀ u₀ q v s) :
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s t), 0 ≤ stefanLayerTemp T s₀ u₀ q s v x t) ∧
    (∀ t ∈ Set.Icc 0 T, v t ≤ 0) ∧
    ∀ t ∈ Set.Icc 0 T, s₀ ≤ s t := by
  let u := stefanLayerTemp T s₀ u₀ q s v
  have hs_cont := hp.continuousOn_s hT
  have hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t := fun t ht ↦ (hp.2.2.1 t ht).2
  have hu_cont := continuousOn_stefanLayerTemp hT hs₀.le hu₀.continuousOn hbc hq hp
  obtain ⟨hbd_s, hbd_0⟩ := boundary_derivs_stefanLayerTemp hT hs₀ hu₀ hbc hq hp
  obtain ⟨D, hD⟩ := hq.exists_finset_continuousAt_Ioc hT
  have hu_nn : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s t), 0 ≤ u x t := by
    let P : ℝ → ℝ → Prop := fun a b ↦ b ≤ T →
      (∀ x ∈ Set.Icc 0 (s a), 0 ≤ u x a) →
      ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 (s t), 0 ≤ u x t
    have hP : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P a b := by
      refine finset_interval_induction D
        (fun a _ _ hinit t ht x hx ↦ by
          have hta : t = a := le_antisymm ht.2 ht.1
          rw [hta] at hx ⊢
          exact hinit x hx)
        (fun a b ha hab hnoD hbT hinit t ht x hx ↦ ?_)
        (fun a c b _ _ hcb hPac hPcb hbT hinit t ht x hx ↦ ?_)
      · have hstep_slab : ∀ r ∈ Set.Ioo a b,
            ∀ τ ∈ Set.Icc a r, ∀ y ∈ Set.Icc 0 (s τ), 0 ≤ u y τ := by
          intro r hr τ hτ y hy
          have hsub_r : Set.Icc a r ⊆ Set.Icc 0 T :=
            fun z hz ↦ ⟨ha.trans hz.1, hz.2.trans (hr.2.le.trans hbT)⟩
          exact stefanSlab_nonneg_of_supersolution (w := u) hr.1 (hs_cont.mono hsub_r)
            (fun z hz ↦ hs_pos z (hsub_r hz))
            (hu_cont.mono fun p (hp' : p ∈ PDE.stefanSlab s a r) ↦
              hp'.1.2.trans (hr.2.le.trans hbT))
            hinit
            (fun z hz ↦ (stefanLayerTemp_eq_zero_of_ge hT hs₀.le hu₀.continuousOn hbc hq hp
              (hsub_r ⟨hz.1.le, hz.2⟩) le_rfl).ge)
            (fun z hz ↦ ⟨-q z, neg_nonpos.mpr (hq_nn z (hsub_r ⟨hz.1.le, hz.2⟩)),
              hbd_0 z ⟨ha.trans_lt hz.1, hz.2.trans (hr.2.le.trans hbT)⟩
                (hD z ⟨ha.trans_lt hz.1, hz.2.trans (hr.2.le.trans hbT)⟩
                  (hnoD z ⟨hz.1, hz.2.trans_lt hr.2⟩))⟩)
            (fun z hz y' hy' ↦ by
              have hz_Ioc : z ∈ Set.Ioc 0 T :=
                ⟨ha.trans_lt hz.1, hz.2.trans (hr.2.le.trans hbT)⟩
              obtain ⟨_, hd1, hd2, hdt⟩ := offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn
                hbc hq hp hz_Ioc hy'.1.ne' hy'.2.ne (by linarith [hy'.1, hy'.2])
              exact ⟨hd1, hd2, hdt.hasDerivWithinAt, le_rfl⟩)
            (y, τ) ⟨hτ, hy⟩
        rcases eq_or_lt_of_le ht.2 with htb_eq | htb_lt
        · rw [htb_eq] at hx ⊢
          rcases eq_or_lt_of_le hx.2 with hxs_eq | hxs_lt
          · rw [hxs_eq]
            exact (stefanLayerTemp_eq_zero_of_ge hT hs₀.le hu₀.continuousOn hbc hq hp
              ⟨ha.trans hab.le, hbT⟩ le_rfl).ge
          · obtain ⟨δ_s, hδ_s, hs_osc⟩ := Metric.continuousWithinAt_iff.mp
              (hs_cont b ⟨ha.trans hab.le, hbT⟩) (s b - x) (sub_pos.mpr hxs_lt)
            have hlt_m : max a (b - δ_s / 2) < b := max_lt hab (by linarith [half_pos hδ_s])
            have hne_b : (𝓝[Set.Ioo (max a (b - δ_s / 2)) b] b).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp
                (closure_Ioo hlt_m.ne ▸ right_mem_Icc.mpr hlt_m.le)
            have htend_u : Tendsto (fun r ↦ u x r)
                (𝓝[Set.Ioo (max a (b - δ_s / 2)) b] b) (𝓝 (u x b)) := by
              have hc_b := hu_cont (x, b) hbT
              have hmap_r : Tendsto (fun r : ℝ ↦ (x, r))
                  (𝓝[Set.Ioo (max a (b - δ_s / 2)) b] b)
                  (𝓝[{p : ℝ × ℝ | p.2 ≤ T}] (x, b)) :=
                tendsto_nhdsWithin_iff.mpr
                  ⟨((continuous_const.prodMk continuous_id').tendsto b).mono_left
                      nhdsWithin_le_nhds,
                    Filter.mem_of_superset self_mem_nhdsWithin fun _ hr ↦ hr.2.le.trans hbT⟩
              exact (hc_b.tendsto.comp hmap_r).congr fun _ ↦ rfl
            refine ge_of_tendsto htend_u ?_
            filter_upwards [self_mem_nhdsWithin] with r hr
            have hr_Ioo : r ∈ Set.Ioo a b := ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
            have hdr : dist r b < δ_s := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
              have : b - δ_s / 2 < r := (le_max_right _ _).trans_lt hr.1
              linarith [half_pos hδ_s]
            have hosc := hs_osc ⟨ha.trans hr_Ioo.1.le, hr.2.le.trans hbT⟩ hdr
            rw [Real.dist_eq] at hosc
            exact hstep_slab r hr_Ioo r ⟨hr_Ioo.1.le, le_rfl⟩ x
              ⟨hx.1, by linarith [(abs_lt.mp hosc).1]⟩
        · rcases eq_or_lt_of_le ht.1 with rfl | hat_lt
          · exact hinit x hx
          · exact hstep_slab t ⟨hat_lt, htb_lt⟩ t ⟨hat_lt.le, le_rfl⟩ x hx
      · have h1 := hPac (hcb.trans hbT) hinit
        rcases le_total t c with htc | hct
        · exact h1 t ⟨ht.1, htc⟩ x hx
        · exact hPcb hbT (h1 c ⟨by linarith [ht.1], le_rfl⟩) t ⟨hct, ht.2⟩ x hx
    intro t ht x hx
    refine hP le_rfl hT le_rfl (fun y hy ↦ ?_) t ht x hx
    rw [hp.s_zero hT] at hy
    dsimp only [u]
    rw [(stefanLayerTemp_zero hT hbc).1 y hy]
    exact hu₀_nn y hy
  have hv_np : ∀ t ∈ Set.Icc 0 T, v t ≤ 0 := by
    intro t ht
    have hmin : IsMinOn (fun y ↦ u y t) (Set.Icc 0 (s t)) (s t) := by
      rw [isMinOn_iff]
      intro y hy
      dsimp only [u]
      rw [stefanLayerTemp_eq_zero_of_ge hT hs₀.le hu₀.continuousOn hbc hq hp ht le_rfl]
      exact hu_nn t ht y hy
    exact derivWithin_Icc_right_nonpos_of_isMinOn (hs_pos t ht) hmin (hbd_s t ht)
  have hs_ge : ∀ t ∈ Set.Icc 0 T, s₀ ≤ s t := by
    intro t ht
    rw [(hp.2.2.1 t ht).1]
    have hint_np : ∫ τ in (0 : ℝ)..t, v τ ≤ 0 := by
      have hi : IntervalIntegrable v volume 0 t :=
        (hp.1.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h := intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const
        fun τ hτ ↦ hv_np τ ⟨hτ.1, hτ.2.trans ht.2⟩
      simpa using h
    linarith
  exact ⟨hu_nn, hv_np, hs_ge⟩

/-- **Global time-independent front-gradient bound**: for any `IsHorizonVolterraPair` on `[0, T]`
with `u₀ ≥ 0`, `|u₀'| ≤ G` on `[0, s₀]`, and `0 ≤ q ≤ B` on `[0, T]`, one has
`|v t| ≤ max G (max B 0)` for all `t ∈ [0, T]` (independent of the horizon `T`). -/
theorem abs_v_le_of_volterraPair {T s₀ G B : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (hbc : u₀ s₀ = 0)
    (hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G)
    (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ q t) (hq_le : ∀ t ∈ Set.Icc 0 T, q t ≤ B)
    (hp : IsHorizonVolterraPair T s₀ u₀ q v s) :
    ∀ t ∈ Set.Icc 0 T, |v t| ≤ max G (max B 0) := by
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hG 0 ⟨le_rfl, hs₀.le⟩)
  set M₁ : ℝ := max G (max B 0)
  have hM₁_nn : 0 ≤ M₁ := hG_nn.trans (le_max_left _ _)
  have hG_le_M₁ : G ≤ M₁ := le_max_left _ _
  have hB_le_M₁ : B ≤ M₁ := (le_max_left B 0).trans (le_max_right _ _)
  obtain ⟨_, hv_np, _⟩ := stefanLayerTemp_nonneg_and_monotone hT hs₀ hu₀ hu₀_nn hbc hq hq_nn hp
  let u := stefanLayerTemp T s₀ u₀ q s v
  let w : ℝ → ℝ → ℝ := fun x t ↦ M₁ * (s t - x) - u x t
  have hs_cont := hp.continuousOn_s hT
  have hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t := fun t ht ↦ (hp.2.2.1 t ht).2
  have hu_cont := continuousOn_stefanLayerTemp hT hs₀.le hu₀.continuousOn hbc hq hp
  have hw_cont : ContinuousOn (Function.uncurry w) {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T} :=
    (continuousOn_const.mul
      ((hs_cont.comp (s := {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T}) continuousOn_snd
        fun _ hp' ↦ hp').sub continuousOn_fst)).sub
      (hu_cont.mono fun _ (hp' : _ ∈ {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T}) ↦ hp'.2)
  obtain ⟨hbd_s, hbd_0⟩ := boundary_derivs_stefanLayerTemp hT hs₀ hu₀ hbc hq hp
  obtain ⟨D, hD⟩ := hq.exists_finset_continuousAt_Ioc hT
  have hG_norm : ∀ y ∈ Set.Icc 0 s₀, ‖derivWithin u₀ (Set.Icc 0 s₀) y‖ ≤ G := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact hG y hy
  have hw_init0 : ∀ x ∈ Set.Icc 0 (s 0), 0 ≤ w x 0 := by
    rw [hp.s_zero hT]
    intro x hx
    dsimp only [w, u]
    rw [hp.s_zero hT, (stefanLayerTemp_zero hT hbc).1 x hx]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u₀) (f' := derivWithin u₀ (Set.Icc 0 s₀)) (s := Set.Icc 0 s₀)
      (x := s₀) (y := x) (C := G)
      (fun y hy ↦ (hu₀.differentiableOn one_ne_zero y hy).hasDerivWithinAt)
      hG_norm (convex_Icc 0 s₀) ⟨hs₀.le, le_rfl⟩ hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hbc, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at hmvt
    have hu₀_le : u₀ x ≤ M₁ * (s₀ - x) :=
      ((le_abs_self _).trans hmvt).trans
        (mul_le_mul_of_nonneg_right hG_le_M₁ (sub_nonneg.mpr hx.2))
    linarith
  have hw_nn : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s t), 0 ≤ w x t := by
    let P : ℝ → ℝ → Prop := fun a b ↦ b ≤ T →
      (∀ x ∈ Set.Icc 0 (s a), 0 ≤ w x a) →
      ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 (s t), 0 ≤ w x t
    have hP : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P a b := by
      refine finset_interval_induction D
        (fun a _ _ hinit t ht x hx ↦ by
          have hta : t = a := le_antisymm ht.2 ht.1
          rw [hta] at hx ⊢
          exact hinit x hx)
        (fun a b ha hab hnoD hbT hinit t ht x hx ↦ ?_)
        (fun a c b _ _ hcb hPac hPcb hbT hinit t ht x hx ↦ ?_)
      · have hstep_slab : ∀ c ∈ Set.Ioo a b,
            ∀ τ ∈ Set.Icc a c, ∀ y ∈ Set.Icc 0 (s τ), 0 ≤ w y τ := by
          intro c hc τ hτ y hy
          have hsub_c : Set.Icc a c ⊆ Set.Icc 0 T :=
            fun z hz ↦ ⟨ha.trans hz.1, hz.2.trans (hc.2.le.trans hbT)⟩
          exact stefanSlab_nonneg_of_supersolution hc.1 (hs_cont.mono hsub_c)
            (fun z hz ↦ hs_pos z (hsub_c hz))
            (hw_cont.mono fun p (hp' : p ∈ PDE.stefanSlab s a c) ↦ hsub_c hp'.1)
            hinit
            (fun z hz ↦ by
              dsimp only [w, u]
              rw [sub_self, mul_zero,
                stefanLayerTemp_eq_zero_of_ge hT hs₀.le hu₀.continuousOn hbc hq hp
                  (hsub_c ⟨hz.1.le, hz.2⟩) le_rfl, sub_zero])
            (fun z hz ↦ by
              have hz_Ioc : z ∈ Set.Ioc 0 T :=
                ⟨ha.trans_lt hz.1, hz.2.trans (hc.2.le.trans hbT)⟩
              have hq_at := hD z hz_Ioc (hnoD z ⟨hz.1, hz.2.trans_lt hc.2⟩)
              have hd1 : HasDerivAt (fun y' : ℝ ↦ M₁ * (s z - y')) (-M₁) 0 := by
                have h := (((hasDerivAt_id' (0 : ℝ)).const_sub (s z)).const_mul M₁)
                refine h.congr_deriv ?_
                ring
              have hd2 := hbd_0 z hz_Ioc hq_at
              refine ⟨-M₁ - -q z, ?_, hd1.hasDerivWithinAt.sub hd2⟩
              linarith [hq_le z ⟨hz_Ioc.1.le, hz_Ioc.2⟩])
            (fun z hz y' hy' ↦ by
              have hz_Ioc : z ∈ Set.Ioc 0 T :=
                ⟨ha.trans_lt hz.1, hz.2.trans (hc.2.le.trans hbT)⟩
              obtain ⟨_, hd1, hd2, hdt⟩ := offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn
                hbc hq hp hz_Ioc hy'.1.ne' hy'.2.ne (by linarith [hy'.1, hy'.2])
              have hlin1 : HasDerivAt (fun r : ℝ ↦ M₁ * (s z - r)) (-M₁) y' := by
                have h := (((hasDerivAt_id' y').const_sub (s z)).const_mul M₁)
                refine h.congr_deriv ?_
                ring
              have hlin2 : HasDerivAt (fun r : ℝ ↦ -M₁ - stefanLayerTempX T s₀ u₀ q s v r z)
                  (-stefanLayerTempXX T s₀ u₀ q s v y' z) y' := by
                simpa using hd2.const_sub (-M₁)
              have hs_dw : HasDerivWithinAt (fun r : ℝ ↦ M₁ * (s r - y')) (M₁ * (-v z))
                  (Set.Icc a z) z :=
                (((hp.hasDerivWithinAt_s hT ⟨hz_Ioc.1.le, hz_Ioc.2⟩).mono
                  fun r (hr : r ∈ Set.Icc a z) ↦
                    ⟨ha.trans hr.1, hr.2.trans hz_Ioc.2⟩).sub_const y').const_mul M₁
              refine ⟨hlin1.sub hd1, hlin2, hs_dw.sub hdt.hasDerivWithinAt, ?_⟩
              nlinarith [hv_np z ⟨hz_Ioc.1.le, hz_Ioc.2⟩])
            (y, τ) ⟨hτ, hy⟩
        rcases eq_or_lt_of_le ht.2 with htb_eq | htb_lt
        · rw [htb_eq] at hx ⊢
          rcases eq_or_lt_of_le hx.2 with hxs_eq | hxs_lt
          · rw [hxs_eq]
            dsimp only [w, u]
            rw [sub_self, mul_zero,
              stefanLayerTemp_eq_zero_of_ge hT hs₀.le hu₀.continuousOn hbc hq hp
                ⟨ha.trans hab.le, hbT⟩ le_rfl, sub_zero]
          · obtain ⟨δ_s, hδ_s, hs_osc⟩ := Metric.continuousWithinAt_iff.mp
              (hs_cont b ⟨ha.trans hab.le, hbT⟩) (s b - x) (sub_pos.mpr hxs_lt)
            have hlt_m : max a (b - δ_s / 2) < b := max_lt hab (by linarith [half_pos hδ_s])
            have hne_b : (𝓝[Set.Ioo (max a (b - δ_s / 2)) b] b).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp
                (closure_Ioo hlt_m.ne ▸ right_mem_Icc.mpr hlt_m.le)
            have htend_w : Tendsto (fun r ↦ w x r)
                (𝓝[Set.Ioo (max a (b - δ_s / 2)) b] b) (𝓝 (w x b)) := by
              have hc_b := hw_cont (x, b) ⟨ha.trans hab.le, hbT⟩
              have hmap_r : Tendsto (fun r : ℝ ↦ (x, r))
                  (𝓝[Set.Ioo (max a (b - δ_s / 2)) b] b)
                  (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T}] (x, b)) :=
                tendsto_nhdsWithin_iff.mpr
                  ⟨((continuous_const.prodMk continuous_id').tendsto b).mono_left
                      nhdsWithin_le_nhds,
                    Filter.mem_of_superset self_mem_nhdsWithin fun _ hr ↦
                      ⟨ha.trans ((le_max_left _ _).trans hr.1.le), hr.2.le.trans hbT⟩⟩
              exact (hc_b.tendsto.comp hmap_r).congr fun _ ↦ rfl
            refine ge_of_tendsto htend_w ?_
            filter_upwards [self_mem_nhdsWithin] with r hr
            have hr_Ioo : r ∈ Set.Ioo a b := ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
            have hdr : dist r b < δ_s := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
              have : b - δ_s / 2 < r := (le_max_right _ _).trans_lt hr.1
              linarith [half_pos hδ_s]
            have hosc := hs_osc ⟨ha.trans hr_Ioo.1.le, hr.2.le.trans hbT⟩ hdr
            rw [Real.dist_eq] at hosc
            exact hstep_slab r hr_Ioo r ⟨hr_Ioo.1.le, le_rfl⟩ x
              ⟨hx.1, by linarith [(abs_lt.mp hosc).1]⟩
        · rcases eq_or_lt_of_le ht.1 with rfl | hat_lt
          · exact hinit x hx
          · exact hstep_slab t ⟨hat_lt, htb_lt⟩ t ⟨hat_lt.le, le_rfl⟩ x hx
      · have h1 := hPac (hcb.trans hbT) hinit
        rcases le_total t c with htc | hct
        · exact h1 t ⟨ht.1, htc⟩ x hx
        · exact hPcb hbT (h1 c ⟨by linarith [ht.1], le_rfl⟩) t ⟨hct, ht.2⟩ x hx
    intro t ht x hx
    exact hP le_rfl hT le_rfl hw_init0 t ht x hx
  intro t ht
  have hmin_w : IsMinOn (fun y ↦ w y t) (Set.Icc 0 (s t)) (s t) := by
    rw [isMinOn_iff]
    intro y hy
    have h0 : w (s t) t = 0 := by
      dsimp only [w, u]
      rw [sub_self, mul_zero,
        stefanLayerTemp_eq_zero_of_ge hT hs₀.le hu₀.continuousOn hbc hq hp ht le_rfl, sub_zero]
    change w (s t) t ≤ w y t
    rw [h0]
    exact hw_nn t ht y hy
  have hd_lin : HasDerivAt (fun y : ℝ ↦ M₁ * (s t - y)) (-M₁) (s t) := by
    have h := (((hasDerivAt_id' (s t)).const_sub (s t)).const_mul M₁)
    refine h.congr_deriv ?_
    ring
  have hd_w := hd_lin.hasDerivWithinAt.sub (hbd_s t ht)
  have hle0 := derivWithin_Icc_right_nonpos_of_isMinOn (hs_pos t ht) hmin_w hd_w
  rw [abs_of_nonpos (hv_np t ht)]
  linarith

/-! ### 2. Global Continuation Across Nested Finite Horizons -/

private theorem lt_floor_add_two (t : ℝ) : t < ((Nat.floor t + 1 : ℕ) : ℝ) + 1 := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  push_cast
  linarith

/-- **Global layer-potential assembly**: if `(v_n, s_n)` satisfies `IsHorizonVolterraPair (n + 1)`
for every `n : ℕ` and agrees across horizons (`m ≤ n` ⟹ `EqOn` on `[0, m + 1]`), then `(v_n, s_n)`
extends to a global classical solution `PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s`. -/
theorem exists_isOnePhaseStefanSolution_of_volterraFamily {s₀ : ℝ} {u₀ q : ℝ → ℝ}
    {v_fam s_fam : ℕ → ℝ → ℝ}
    (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hfam : ∀ n : ℕ, IsHorizonVolterraPair ((n : ℝ) + 1) s₀ u₀ q (v_fam n) (s_fam n))
    (hcoh : ∀ ⦃m n : ℕ⦄, m ≤ n →
      Set.EqOn (v_fam m) (v_fam n) (Set.Icc 0 ((m : ℝ) + 1)) ∧
        Set.EqOn (s_fam m) (s_fam n) (Set.Icc 0 ((m : ℝ) + 1))) :
    ∃ (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s := by
  let s : ℝ → ℝ := fun t ↦ if 0 ≤ t then s_fam (Nat.floor t + 1) t else s₀
  let v : ℝ → ℝ := fun t ↦
    if 0 ≤ t then v_fam (Nat.floor t + 1) t else derivWithin u₀ (Set.Icc 0 s₀) s₀
  let u : ℝ → ℝ → ℝ := fun x t ↦
    if 0 ≤ t then
      stefanLayerTemp ((Nat.floor t + 1 : ℕ) + 1 : ℝ) s₀ u₀ q
        (s_fam (Nat.floor t + 1)) (v_fam (Nat.floor t + 1)) x t
    else u₀ x
  let ux : ℝ → ℝ → ℝ := fun x t ↦
    if 0 ≤ t then
      stefanLayerGradient ((Nat.floor t + 1 : ℕ) + 1 : ℝ) s₀ u₀ q
        (s_fam (Nat.floor t + 1)) (v_fam (Nat.floor t + 1)) x t
    else 0
  let uxx : ℝ → ℝ → ℝ := fun x t ↦
    if 0 ≤ t then
      stefanLayerTempXX ((Nat.floor t + 1 : ℕ) + 1 : ℝ) s₀ u₀ q
        (s_fam (Nat.floor t + 1)) (v_fam (Nat.floor t + 1)) x t
    else 0
  have hN_pos : ∀ N : ℕ, (0 : ℝ) ≤ (N : ℝ) + 1 := fun N ↦ by positivity
  have h_sv_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc 0 ((N : ℝ) + 1) →
      s t = s_fam N t ∧ v t = v_fam N t := by
    intro N t ht
    dsimp only [s, v]
    simp only [ht.1, ↓reduceIte]
    set k : ℕ := Nat.floor t + 1
    have ht_k : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht.1, (lt_floor_add_two t).le⟩
    rcases le_total k N with hkN | hNk
    · exact ⟨(hcoh hkN).2 ht_k, (hcoh hkN).1 ht_k⟩
    · exact ⟨((hcoh hNk).2 ht).symm, ((hcoh hNk).1 ht).symm⟩
  have h_u_eq : ∀ (N : ℕ) (x : ℝ) {t : ℝ}, t ∈ Set.Icc 0 ((N : ℝ) + 1) →
      u x t = stefanLayerTemp ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) x t := by
    intro N x t ht
    dsimp only [u]
    simp only [ht.1, ↓reduceIte]
    set k : ℕ := Nat.floor t + 1
    have ht_k : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht.1, (lt_floor_add_two t).le⟩
    rcases le_total k N with hkN | hNk
    · exact stefanLayerTemp_congr_horizon (hN_pos k) (by exact_mod_cast Nat.add_le_add_right hkN 1)
        hq ((hfam k).continuousOn_s (hN_pos k)) ((hfam N).continuousOn_s (hN_pos N))
        (hfam k).1 (hfam N).1 (hcoh hkN).2 (hcoh hkN).1 x ht_k
    · exact (stefanLayerTemp_congr_horizon (hN_pos N)
        (by exact_mod_cast Nat.add_le_add_right hNk 1) hq
        ((hfam N).continuousOn_s (hN_pos N)) ((hfam k).continuousOn_s (hN_pos k))
        (hfam N).1 (hfam k).1 (hcoh hNk).2 (hcoh hNk).1 x ht).symm
  have h_ux_eq : ∀ (N : ℕ) (x : ℝ) {t : ℝ}, t ∈ Set.Icc 0 ((N : ℝ) + 1) →
      ux x t = stefanLayerGradient ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) x t := by
    intro N x t ht
    dsimp only [ux]
    simp only [ht.1, ↓reduceIte]
    set k : ℕ := Nat.floor t + 1
    have ht_k : t ∈ Set.Icc 0 ((k : ℝ) + 1) := ⟨ht.1, (lt_floor_add_two t).le⟩
    obtain ⟨hs_k, hv_k⟩ := h_sv_eq k ht_k
    obtain ⟨hs_N, hv_N⟩ := h_sv_eq N ht
    rw [stefanLayerGradient_def, stefanLayerGradient_def, ← hs_k, ← hs_N, ← hv_k, ← hv_N]
    split_ifs with hx0 hxs
    · rfl
    · rfl
    · set M : ℕ := max k N
      obtain ⟨L_M, _, _, hlip_M⟩ := (hfam M).exists_lipschitz_bounds (hN_pos M)
      have hkM : k ≤ M := le_max_left k N
      have hNM : N ≤ M := le_max_right k N
      have hkM' : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkM 1
      have hNM' : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNM 1
      have hlip_k : ∀ a ∈ Set.Icc 0 ((k : ℝ) + 1), ∀ b ∈ Set.Icc 0 ((k : ℝ) + 1),
          |s_fam k a - s_fam k b| ≤ L_M * |a - b| := by
        intro a ha b hb
        rw [(hcoh hkM).2 ha, (hcoh hkM).2 hb]
        exact hlip_M a ⟨ha.1, ha.2.trans hkM'⟩ b ⟨hb.1, hb.2.trans hkM'⟩
      have hlip_N : ∀ a ∈ Set.Icc 0 ((N : ℝ) + 1), ∀ b ∈ Set.Icc 0 ((N : ℝ) + 1),
          |s_fam N a - s_fam N b| ≤ L_M * |a - b| := by
        intro a ha b hb
        rw [(hcoh hNM).2 ha, (hcoh hNM).2 hb]
        exact hlip_M a ⟨ha.1, ha.2.trans hNM'⟩ b ⟨hb.1, hb.2.trans hNM'⟩
      have heq1 := stefanLayerTempX_congr_horizon (s₀ := s₀) (u₀ := u₀) (hN_pos k) hkM' hq
        hlip_k hlip_M (hfam k).1 (hfam M).1 (hcoh hkM).2 (hcoh hkM).1 x ht_k
      have heq2 := stefanLayerTempX_congr_horizon (s₀ := s₀) (u₀ := u₀) (hN_pos N) hNM' hq
        hlip_N hlip_M (hfam N).1 (hfam M).1 (hcoh hNM).2 (hcoh hNM).1 x ht
      exact heq1.trans heq2.symm
  have hs0_eq : s 0 = s₀ := by
    rw [(h_sv_eq 0 ⟨le_rfl, hN_pos 0⟩).1]
    exact (hfam 0).s_zero (hN_pos 0)
  have hs_pos : ∀ t ≥ 0, 0 < s t := by
    intro t ht
    set N : ℕ := Nat.floor t + 1
    have ht_N : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht, (lt_floor_add_two t).le⟩
    rw [(h_sv_eq N ht_N).1]
    exact ((hfam N).2.2.1 t ht_N).2
  have hu_cont : ContinuousOn (Function.uncurry u) (PDE.stefanClosedDomain s) := by
    rintro ⟨x₀, t₀⟩ hp₀
    set N : ℕ := Nat.floor t₀ + 1
    have ht₀_lt : t₀ < (N : ℝ) + 1 := lt_floor_add_two t₀
    have hmem_open : {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} ∈ 𝓝 (x₀, t₀) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds ht₀_lt
    have hc_N : ContinuousAt
        (fun p : ℝ × ℝ ↦ stefanLayerTemp ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) p.1 p.2)
        (x₀, t₀) :=
      (continuousOn_stefanLayerTemp (hN_pos N) hs₀.le hu₀.continuousOn hbc hq (hfam N)
        (x₀, t₀) ht₀_lt.le).continuousAt
        (Filter.mem_of_superset hmem_open fun _ (hp : _ < _) ↦ hp.le)
    have hmem_nhds : {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} ∈ 𝓝[PDE.stefanClosedDomain s] (x₀, t₀) :=
      nhdsWithin_le_nhds hmem_open
    refine hc_N.continuousWithinAt.congr_of_eventuallyEq ?_ (h_u_eq N x₀ ⟨hp₀.1, ht₀_lt.le⟩)
    filter_upwards [self_mem_nhdsWithin, hmem_nhds] with p hp_dom hp_lt
    exact h_u_eq N p.1 ⟨hp_dom.1, hp_lt.le⟩
  have hu_init : ∀ x ∈ Set.Icc 0 s₀, u x 0 = u₀ x := by
    intro x hx
    rw [h_u_eq 0 x ⟨le_rfl, hN_pos 0⟩]
    exact (stefanLayerTemp_zero (hN_pos 0) hbc).1 x hx
  have hu_iface : ∀ t ≥ 0, u (s t) t = 0 := by
    intro t ht
    set N : ℕ := Nat.floor t + 1
    have ht_N : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht, (lt_floor_add_two t).le⟩
    rw [h_u_eq N (s t) ht_N, (h_sv_eq N ht_N).1]
    exact stefanLayerTemp_eq_zero_of_ge (hN_pos N) hs₀.le hu₀.continuousOn hbc hq (hfam N)
      ht_N le_rfl
  have hpde_open : ∀ (x₀ t₀ : ℝ), 0 < t₀ → x₀ ∈ Set.Ioo 0 (s t₀) →
      ContinuousAt (Function.uncurry uxx) (x₀, t₀) ∧
      HasDerivAt (fun y ↦ u y t₀) (ux x₀ t₀) x₀ ∧
      HasDerivAt (fun y ↦ ux y t₀) (uxx x₀ t₀) x₀ ∧
      HasDerivAt (fun τ ↦ u x₀ τ) (uxx x₀ t₀) t₀ := by
    intro x₀ t₀ ht₀ hx₀
    set N : ℕ := Nat.floor t₀ + 1
    have ht₀_lt : t₀ < (N : ℝ) + 1 := lt_floor_add_two t₀
    have ht₀_N : t₀ ∈ Set.Ioc 0 ((N : ℝ) + 1) := ⟨ht₀, ht₀_lt.le⟩
    have hs_N_eq := (h_sv_eq N ⟨ht₀.le, ht₀_lt.le⟩).1
    rw [hs_N_eq] at hx₀
    obtain ⟨⟨_, hc_xx⟩, hd_x, hd_xx, hd_t⟩ := offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn
      hbc hq (hfam N) ht₀_N hx₀.1.ne' hx₀.2.ne (by linarith [hx₀.1, hx₀.2])
    have hux_val : ux x₀ t₀ = stefanLayerTempX ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) x₀ t₀ := by
      rw [h_ux_eq N x₀ ⟨ht₀.le, ht₀_lt.le⟩, stefanLayerGradient_def]
      simp only [not_le.mpr hx₀.1, not_le.mpr hx₀.2, ↓reduceIte]
    have huxx_eq_nhds : Function.uncurry uxx =ᶠ[𝓝 (x₀, t₀)]
        fun p : ℝ × ℝ ↦ stefanLayerTempXX ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) p.1 p.2 := by
      have hs_N_at : ContinuousAt (s_fam N) t₀ :=
        (((hfam N).continuousOn_s (hN_pos N)) t₀ ⟨ht₀.le, ht₀_lt.le⟩).continuousAt
          (Icc_mem_nhds ht₀ ht₀_lt)
      have hop_dom : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < (N : ℝ) + 1 ∧ 0 < p.1 ∧ p.1 < s_fam N p.2} ∈
          𝓝 (x₀, t₀) := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht₀,
          (isOpen_lt continuous_snd continuous_const).mem_nhds ht₀_lt,
          (isOpen_lt continuous_const continuous_fst).mem_nhds hx₀.1,
          ((hs_N_at.comp continuous_snd.continuousAt).sub continuous_fst.continuousAt).eventually
            (Ioi_mem_nhds (sub_pos.mpr hx₀.2))] with p hp1 hp2 hp3 hp4
        exact ⟨hp1, hp2, hp3, sub_pos.mp hp4⟩
      filter_upwards [hop_dom] with p ⟨hp1, hp2, hp3, hp4⟩
      set k : ℕ := Nat.floor p.2 + 1
      have hlt_k : p.2 < (k : ℝ) + 1 := lt_floor_add_two p.2
      have hp_k : p.2 ∈ Set.Ioc 0 ((k : ℝ) + 1) := ⟨hp1, hlt_k.le⟩
      have hsk : s_fam k p.2 = s_fam N p.2 :=
        ((h_sv_eq k ⟨hp1.le, hp_k.2⟩).1).symm.trans (h_sv_eq N ⟨hp1.le, hp2.le⟩).1
      have hp_ne_sk : p.1 ≠ s_fam k p.2 := by
        rw [hsk]
        exact hp4.ne
      have hp_ne_nsk : p.1 ≠ -s_fam k p.2 := by
        rw [hsk]
        linarith
      have hd_k := (offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn hbc hq (hfam k) hp_k
        hp3.ne' hp_ne_sk hp_ne_nsk).2.2.2
      have hd_N := (offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn hbc hq (hfam N)
        ⟨hp1, hp2.le⟩ hp3.ne' hp4.ne (by linarith)).2.2.2
      have hev_t :
          (fun τ ↦ stefanLayerTemp ((k : ℝ) + 1) s₀ u₀ q (s_fam k) (v_fam k) p.1 τ) =ᶠ[𝓝 p.2]
            fun τ ↦ stefanLayerTemp ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) p.1 τ := by
        filter_upwards [Ioo_mem_nhds hp1 hlt_k, Ioo_mem_nhds hp1 hp2] with τ hτk hτN
        exact ((h_u_eq k p.1 ⟨hτk.1.le, hτk.2.le⟩).symm).trans (h_u_eq N p.1 ⟨hτN.1.le, hτN.2.le⟩)
      dsimp only [Function.uncurry, uxx, k]
      simp only [hp1.le, ↓reduceIte]
      exact (hd_k.congr_of_eventuallyEq hev_t.symm).unique hd_N
    have huxx_val : uxx x₀ t₀ =
        stefanLayerTempXX ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) x₀ t₀ :=
      huxx_eq_nhds.self_of_nhds
    refine ⟨hc_xx.congr huxx_eq_nhds.symm, ?_, ?_, ?_⟩
    · rw [hux_val]
      exact hd_x.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        h_u_eq N y ⟨ht₀.le, ht₀_lt.le⟩)
    · rw [huxx_val]
      have hev_y : (fun y ↦ ux y t₀) =ᶠ[𝓝 x₀]
          fun y ↦ stefanLayerTempX ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) y t₀ := by
        filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with y hy
        rw [h_ux_eq N y ⟨ht₀.le, ht₀_lt.le⟩, stefanLayerGradient_def]
        simp only [not_le.mpr hy.1, not_le.mpr hy.2, ↓reduceIte]
      exact hd_xx.congr_of_eventuallyEq hev_y
    · rw [huxx_val]
      have hev_τ : (fun τ ↦ u x₀ τ) =ᶠ[𝓝 t₀]
          fun τ ↦ stefanLayerTemp ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) x₀ τ := by
        filter_upwards [Ioo_mem_nhds ht₀ ht₀_lt] with τ hτ
        exact h_u_eq N x₀ ⟨hτ.1.le, hτ.2.le⟩
      exact hd_t.congr_of_eventuallyEq hev_τ
  have hux_s_eq : ∀ t ≥ 0, ux (s t) t = v t := by
    intro t ht
    set N : ℕ := Nat.floor t + 1
    have ht_N : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht, (lt_floor_add_two t).le⟩
    rw [h_ux_eq N (s t) ht_N, stefanLayerGradient_def, ← (h_sv_eq N ht_N).1, ← (h_sv_eq N ht_N).2]
    simp only [not_le.mpr (hs_pos t ht), le_rfl, ↓reduceIte]
  have hux_s_cont : ContinuousOn (fun t ↦ ux (s t) t) (Set.Ici 0) := by
    intro t₀ ht₀
    set N : ℕ := Nat.floor t₀ + 1
    have ht₀_lt : t₀ < (N : ℝ) + 1 := lt_floor_add_two t₀
    have hc_v : ContinuousWithinAt (v_fam N) (Set.Ici 0) t₀ := by
      have hc1 := (hfam N).1 t₀ ⟨ht₀, ht₀_lt.le⟩
      rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem
        (nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt))]
      exact hc1.tendsto.mono_left (nhdsWithin_mono t₀ fun t ht ↦ ⟨ht.2, ht.1.le⟩)
    refine hc_v.congr_of_eventuallyEq ?_
      ((hux_s_eq t₀ ht₀).trans (h_sv_eq N ⟨ht₀, ht₀_lt.le⟩).2)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt)] with t ht1 ht2
    exact (hux_s_eq t ht1).trans (h_sv_eq N ⟨ht1, ht2.le⟩).2
  have hux_rlat_cont : ContinuousOn (Function.uncurry ux) (PDE.stefanRightLateralDomain s) := by
    rintro ⟨x₀, t₀⟩ hp_rlat
    obtain ⟨ht₀, hx0_pos, hx0_le⟩ : 0 < t₀ ∧ 0 < x₀ ∧ x₀ ≤ s t₀ := hp_rlat
    set N : ℕ := Nat.floor t₀ + 1
    have ht₀_lt : t₀ < (N : ℝ) + 1 := lt_floor_add_two t₀
    have hs_N_eq := (h_sv_eq N ⟨ht₀.le, ht₀_lt.le⟩).1
    rcases lt_or_eq_of_le hx0_le with hx_lt | rfl
    · rw [hs_N_eq] at hx_lt
      have hc_at := (offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn hbc hq (hfam N)
        ⟨ht₀, ht₀_lt.le⟩ hx0_pos.ne' hx_lt.ne (by linarith [hx0_pos, hx_lt])).1.1
      have hs_N_at : ContinuousAt (s_fam N) t₀ :=
        (((hfam N).continuousOn_s (hN_pos N)) t₀ ⟨ht₀.le, ht₀_lt.le⟩).continuousAt
          (Icc_mem_nhds ht₀ ht₀_lt)
      have hop : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < (N : ℝ) + 1 ∧ 0 < p.1 ∧ p.1 < s_fam N p.2} ∈
          𝓝 (x₀, t₀) := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht₀,
          (isOpen_lt continuous_snd continuous_const).mem_nhds ht₀_lt,
          (isOpen_lt continuous_const continuous_fst).mem_nhds hx0_pos,
          ((hs_N_at.comp continuous_snd.continuousAt).sub continuous_fst.continuousAt).eventually
            (Ioi_mem_nhds (sub_pos.mpr hx_lt))] with p hp1 hp2 hp3 hp4
        exact ⟨hp1, hp2, hp3, sub_pos.mp hp4⟩
      have hev : Function.uncurry ux =ᶠ[𝓝 (x₀, t₀)]
          fun p : ℝ × ℝ ↦ stefanLayerTempX ((N : ℝ) + 1) s₀ u₀ q (s_fam N) (v_fam N) p.1 p.2 := by
        filter_upwards [hop] with p ⟨hp1, hp2, hp3, hp4⟩
        dsimp only [Function.uncurry]
        rw [h_ux_eq N p.1 ⟨hp1.le, hp2.le⟩, stefanLayerGradient_def]
        simp only [not_le.mpr hp3, not_le.mpr hp4, ↓reduceIte]
      exact (hc_at.congr hev.symm).continuousWithinAt
    · let A : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) ∧ 0 < p.1 ∧ p.1 < s_fam N p.2}
      let B : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) ∧ 0 < p.1 ∧ s_fam N p.2 ≤ p.1}
      have hval_0 : ux (s t₀) t₀ = v_fam N t₀ :=
        (hux_s_eq t₀ ht₀.le).trans (h_sv_eq N ⟨ht₀.le, ht₀_lt.le⟩).2
      have htend_A : Tendsto (Function.uncurry ux) (𝓝[A] (s t₀, t₀)) (𝓝 (ux (s t₀) t₀)) := by
        rw [hval_0, hs_N_eq]
        have hj := (tendsto_stefanLayerTempX_interface hs₀.le hu₀.continuousOn hbc hq (hfam N)
          ⟨ht₀, ht₀_lt.le⟩).1.mono_left
          (nhdsWithin_mono _ fun p (hp : p ∈ A) ↦ ⟨hp.1, hp.2.2⟩)
        refine hj.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p ⟨hp1, hp2, hp3⟩
        dsimp only [Function.uncurry]
        rw [h_ux_eq N p.1 hp1, stefanLayerGradient_def]
        simp only [not_le.mpr hp2, not_le.mpr hp3, ↓reduceIte]
      have htend_B : Tendsto (Function.uncurry ux) (𝓝[B] (s t₀, t₀)) (𝓝 (ux (s t₀) t₀)) := by
        rw [hval_0]
        have hv_at : ContinuousWithinAt (v_fam N) (Set.Icc 0 ((N : ℝ) + 1)) t₀ :=
          (hfam N).1 t₀ ⟨ht₀.le, ht₀_lt.le⟩
        have hmap_B : Tendsto Prod.snd (𝓝[B] (s t₀, t₀))
            (𝓝[Set.Icc 0 ((N : ℝ) + 1)] t₀) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
              Filter.mem_of_superset self_mem_nhdsWithin fun _ (hp : _ ∈ B) ↦ hp.1⟩
        have hc := hv_at.tendsto.comp hmap_B
        refine hc.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p ⟨hp1, hp2, hp3⟩
        dsimp only [Function.uncurry, Function.comp_apply]
        rw [h_ux_eq N p.1 hp1, stefanLayerGradient_def]
        simp only [not_le.mpr hp2, hp3, ↓reduceIte]
      have htend_AB : Tendsto (Function.uncurry ux) (𝓝[A ∪ B] (s t₀, t₀)) (𝓝 (ux (s t₀) t₀)) := by
        rw [nhdsWithin_union]
        exact tendsto_sup.mpr ⟨htend_A, htend_B⟩
      have hU : {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} ∈ 𝓝[PDE.stefanRightLateralDomain s] (s t₀, t₀) :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds ht₀_lt)
      rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem hU]
      refine htend_AB.mono_left (nhdsWithin_mono _ fun p ⟨hp_lt, hp_dom⟩ ↦ ?_)
      have hp1 : p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨hp_dom.1.le, hp_lt.le⟩
      rcases lt_or_ge p.1 (s_fam N p.2) with hlt | hge
      · exact Or.inl ⟨hp1, hp_dom.2.1, hlt⟩
      · exact Or.inr ⟨hp1, hp_dom.2.1, hge⟩
  refine ⟨u, s, hs0_eq, hs_pos, hu_cont, hu_init, hu_iface, ux, uxx, uxx,
    fun p hp ↦ (hpde_open p.1 p.2 hp.1 hp.2).1.continuousWithinAt,
    fun p hp ↦ (hpde_open p.1 p.2 hp.1 hp.2).1.continuousWithinAt,
    hux_rlat_cont, hux_s_cont,
    fun t ht x hx ↦ ⟨(hpde_open x t ht hx).2.1, (hpde_open x t ht hx).2.2.1,
      (hpde_open x t ht hx).2.2.2, (one_mul _).symm⟩,
    fun t ht ↦ ?_, fun t ht hq_at ↦ ?_⟩
  · set N : ℕ := Nat.floor t + 1
    have ht_lt : t < (N : ℝ) + 1 := lt_floor_add_two t
    have ht_N : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht, ht_lt.le⟩
    obtain ⟨hs_N, hv_N⟩ := h_sv_eq N ht_N
    have hbd := (boundary_derivs_stefanLayerTemp (hN_pos N) hs₀ hu₀ hbc hq (hfam N)).1 t ht_N
    rw [← hs_N, ← hv_N, ← hux_s_eq t ht] at hbd
    have hd_u : HasDerivWithinAt (fun y ↦ u y t) (ux (s t) t) (Set.Icc 0 (s t)) (s t) :=
      hbd.congr (fun y _ ↦ h_u_eq N y ht_N) (h_u_eq N (s t) ht_N)
    have hd_s_N := (hfam N).hasDerivWithinAt_s (hN_pos N) ht_N
    rw [← hv_N, ← hux_s_eq t ht, show -ux (s t) t = -1 * ux (s t) t by ring] at hd_s_N
    have hd_s : HasDerivWithinAt s (-1 * ux (s t) t) (Set.Ici 0) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope, ← nhdsWithin_inter_of_mem
        (nhdsWithin_le_nhds (Iio_mem_nhds ht_lt))]
      have hd_sub := (hasDerivWithinAt_iff_tendsto_slope.mp hd_s_N).mono_left
        (nhdsWithin_mono t fun τ
          (hτ : τ ∈ Set.Iio ((N : ℝ) + 1) ∩ (Set.Ici 0 \ {t})) ↦ ⟨⟨hτ.2.1, hτ.1.le⟩, hτ.2.2⟩)
      refine hd_sub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ ⟨h1, h2, _⟩
      simp only [slope_def_field, (h_sv_eq N ⟨h2, h1.le⟩).1, hs_N]
    exact ⟨hd_u, hd_s⟩
  · set N : ℕ := Nat.floor t + 1
    have ht_lt : t < (N : ℝ) + 1 := lt_floor_add_two t
    have ht_N : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht.le, ht_lt.le⟩
    obtain ⟨hs_N, _⟩ := h_sv_eq N ht_N
    have hux0 : ∀ τ ∈ Set.Icc 0 ((N : ℝ) + 1), ux 0 τ = -q τ := by
      intro τ hτ
      rw [h_ux_eq N 0 hτ, stefanLayerGradient_def]
      simp
    have hbd0 := (boundary_derivs_stefanLayerTemp (hN_pos N) hs₀ hu₀ hbc hq (hfam N)).2
      t ⟨ht, ht_lt.le⟩ hq_at
    rw [← hs_N, ← hux0 t ht_N] at hbd0
    have hd_u0 : HasDerivWithinAt (fun y ↦ u y t) (ux 0 t) (Set.Icc 0 (s t)) 0 :=
      hbd0.congr (fun y _ ↦ h_u_eq N y ht_N) (h_u_eq N 0 ht_N)
    have hfk : -1 * ux 0 t = q t := by
      rw [hux0 t ht_N]
      ring
    let A0 : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) ∧ p.1 = 0}
    let B0 : Set (ℝ × ℝ) :=
      {p | p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) ∧ 0 < p.1 ∧ p.1 < s_fam N p.2}
    have htend_A0 : Tendsto (Function.uncurry ux) (𝓝[A0] (0, t)) (𝓝 (ux 0 t)) := by
      rw [hux0 t ht_N]
      have hc := (hq_at.neg.tendsto.comp
        (continuous_snd.continuousAt (x := ((0 : ℝ), t))).tendsto).mono_left
        (nhdsWithin_le_nhds (s := A0))
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p ⟨hp1, hp2⟩
      dsimp only [Function.uncurry, Function.comp_apply, Pi.neg_apply]
      rw [hp2, hux0 p.2 hp1]
    have htend_B0 : Tendsto (Function.uncurry ux) (𝓝[B0] (0, t)) (𝓝 (ux 0 t)) := by
      rw [hux0 t ht_N]
      have hj := (tendsto_stefanLayerTempX_zero_gt hs₀.le hu₀.continuousOn hbc hq (hfam N)
        ⟨ht, ht_lt.le⟩ hq_at).mono_left (nhdsWithin_mono _ fun p (hp : p ∈ B0) ↦ ⟨hp.1, hp.2.1⟩)
      refine hj.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p ⟨hp1, hp2, hp3⟩
      dsimp only [Function.uncurry]
      rw [h_ux_eq N p.1 hp1, stefanLayerGradient_def]
      simp only [not_le.mpr hp2, not_le.mpr hp3, ↓reduceIte]
    have htend_AB0 : Tendsto (Function.uncurry ux) (𝓝[A0 ∪ B0] (0, t)) (𝓝 (ux 0 t)) := by
      rw [nhdsWithin_union]
      exact tendsto_sup.mpr ⟨htend_A0, htend_B0⟩
    have hs_N_at : ContinuousAt (s_fam N) t :=
      (((hfam N).continuousOn_s (hN_pos N)) t ht_N).continuousAt (Icc_mem_nhds ht ht_lt)
    have hs_N_pos : 0 < s_fam N t - (0 : ℝ) := by
      rw [sub_zero, ← hs_N]
      exact hs_pos t ht.le
    have hU0 : {p : ℝ × ℝ | p.2 < (N : ℝ) + 1 ∧ p.1 < s_fam N p.2} ∈
        𝓝[PDE.stefanPosTimeDomain s] (0, t) := by
      refine nhdsWithin_le_nhds (Filter.mem_of_superset (Filter.inter_mem
        ((isOpen_lt continuous_snd continuous_const).mem_nhds ht_lt)
        (((hs_N_at.comp continuous_snd.continuousAt).sub
          continuous_fst.continuousAt).eventually (Ioi_mem_nhds hs_N_pos)))
        fun p ⟨h1, h2⟩ ↦ ⟨h1, sub_pos.mp h2⟩)
    have hc_0 : ContinuousWithinAt (Function.uncurry ux) (PDE.stefanPosTimeDomain s) (0, t) := by
      rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem hU0]
      refine htend_AB0.mono_left (nhdsWithin_mono _ fun p ⟨⟨hp_lt, hp_s⟩, hp_dom⟩ ↦ ?_)
      have hp1 : p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨hp_dom.1.le, hp_lt.le⟩
      rcases eq_or_lt_of_le hp_dom.2.1 with hp0 | hp_pos
      · exact Or.inl ⟨hp1, hp0.symm⟩
      · exact Or.inr ⟨hp1, hp_pos, hp_s⟩
    exact ⟨hc_0, hd_u0, hfk⟩

end PaperLib.PDE
