/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.APrioriBootstrap
public import PaperLib.Analysis.PDE.TwoComponentDP.Formulations
public import PaperLib.Analysis.PDE.TwoComponentDP.Uniqueness

import PaperLib.Analysis.PDE.TwoComponentDP.LocalExistence
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Two-Component Degasperis–Procesi System: Local Well-Posedness and Continuation

Unconditional local well-posedness and `W^{1,∞} × L^∞` continuation criterion in
`H³(ℝ) × H²(ℝ)` for the two-component Degasperis–Procesi system, together with non-vacuity,
uniqueness, non-stationary sharpness, interval gluing, and small-data existence and uniqueness
on `[0, 1]`, all proved under standard Lean axioms.

## Main declarations

* `PDE.TwoComponentDP.yanYin_local_existence_H3H2`,
  `PDE.TwoComponentDP.yanYin_continuation_of_bounded_w1Infty`: unconditional local well-posedness
  and `W^{1,∞} × L^∞` continuation theorems in `H³(ℝ) × H²(ℝ)`.
* `PDE.TwoComponentDP.exists_nonzero_small_initialData`,
  `PDE.TwoComponentDP.existsUnique_solutionOn_Icc_zero`,
  `PDE.TwoComponentDP.not_isHamiltonianSolutionOn_const_of_ne_zero_rho_Icc`,
  `PDE.TwoComponentDP.exists_solutionOn_Ico_zero_const_not_extendable`,
  `PDE.TwoComponentDP.glue_hamiltonianSolutionOn_Ico`: base, sharpness, and gluing theorems
  proved under standard Lean axioms.
* `PDE.TwoComponentDP.exists_hamiltonianSolutionOn_Icc_zero_one_of_small_w1Infty`,
  `PDE.TwoComponentDP.exists_solutionOn_Icc_zero_one_of_small_w1Infty`: existence and uniqueness
  on `[0, 1]` for initial data with small `W^{1,∞} × L^∞` norm.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE.TwoComponentDP

open Filter MeasureTheory Set Topology
open PaperLib.PDE.TwoComponentDP

/-! ### 1. Local Well-Posedness and `W^{1,∞} × L^∞` Continuation Criterion -/

private lemma isHamiltonianSolutionOn_shift_Icc {T t₀ τ : ℝ} {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Ico 0 T) u₀ ρ₀ u ρ)
    (ht₀ : 0 ≤ t₀) (hend : t₀ + τ < T) :
    IsHamiltonianSolutionOn (Icc 0 τ) (u t₀) (ρ t₀)
      (fun s ↦ u (t₀ + s)) (fun s ↦ ρ (t₀ + s)) := by
  have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc 0 τ) (Ico 0 T) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hshift_cont : ContinuousOn (fun s : ℝ ↦ t₀ + s) (Icc 0 τ) :=
    (continuous_const.add continuous_id).continuousOn
  have hshift_deriv : ∀ s : ℝ, HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Icc 0 τ) s := fun s ↦
    (hasDerivWithinAt_id s (Icc 0 τ)).const_add t₀
  refine ⟨hsol.1.comp hshift_cont hmaps, hsol.2.1.comp hshift_cont hmaps,
    by simp, by simp, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hd := (hsol.2.2.2.2.1 (t₀ + s) (hmaps hs)).scomp s (hshift_deriv s) hmaps
    simpa [Function.comp_def, one_smul] using hd
  · have hd := (hsol.2.2.2.2.2 (t₀ + s) (hmaps hs)).scomp s (hshift_deriv s) hmaps
    simpa [Function.comp_def, one_smul] using hd

private lemma isHamiltonianSolutionOn_unshift_Icc {t₀ h : ℝ} {v₀ : RealHk 3} {σ₀ : RealHk 2}
    {v : ℝ → RealHk 3} {σ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Icc 0 h) v₀ σ₀ v σ) {b : ℝ} (hbh : b ≤ t₀ + h) :
    ContinuousOn (fun t ↦ v (t - t₀)) (Icc t₀ b) ∧
    ContinuousOn (fun t ↦ σ (t - t₀)) (Icc t₀ b) ∧
    (∀ t ∈ Icc t₀ b, HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 2 (v (τ - t₀)))
      (-wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (v (t - t₀))) (TauCeti.wkpDeriv1D 2 (v (t - t₀))) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinF (v (t - t₀))) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinE (σ (t - t₀)))) (Icc t₀ b) t) ∧
    (∀ t ∈ Icc t₀ b, HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (σ (τ - t₀)))
      (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (v (t - t₀))))
          (TauCeti.wkpDeriv1D 1 (σ (t - t₀))) -
        (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (v (t - t₀))))
          (TauCeti.Wkp.lowerOrder 1 (σ (t - t₀)))) (Icc t₀ b) t) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t - t₀) (Icc t₀ b) (Icc 0 h) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_cont : ContinuousOn (fun t : ℝ ↦ t - t₀) (Icc t₀ b) :=
    (continuous_id.sub continuous_const).continuousOn
  have hsub_deriv : ∀ t : ℝ, HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Icc t₀ b) t := fun t ↦
    (hasDerivWithinAt_id t (Icc t₀ b)).sub_const t₀
  refine ⟨hsol.1.comp hsub_cont hmaps, hsol.2.1.comp hsub_cont hmaps,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (hsol.2.2.2.2.1 (t - t₀) (hmaps ht)).scomp t (hsub_deriv t) hmaps
    simpa [Function.comp_def, one_smul] using hd
  · have hd := (hsol.2.2.2.2.2 (t - t₀) (hmaps ht)).scomp t (hsub_deriv t) hmaps
    simpa [Function.comp_def, one_smul] using hd

private lemma energy_le_exp_of_bounded_w1Infty {T M : ℝ} (hT : 0 < T)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Ico 0 T) u₀ ρ₀ u ρ)
    (hM : ∀ t ∈ Ico (0 : ℝ) T, w1InftyNormH3 (u t) + lInftyNormHk (Nat.le_succ 1) (ρ t) ≤ M) :
    ∀ t ∈ Ico (0 : ℝ) T,
      ‖u t‖ ^ 2 + ‖ρ t‖ ^ 2 ≤
        (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst * M * t) := by
  set C : ℝ := 2 * tameEnergyConst * M
  set E₀ : ℝ := ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2
  let E : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2 + ‖ρ t‖ ^ 2
  have hE_cont : ContinuousOn E (Ico 0 T) :=
    ((continuous_norm.comp_continuousOn hsol.1).pow 2).add
      ((continuous_norm.comp_continuousOn hsol.2.1).pow 2)
  let S : Set ℝ := {τ ∈ Ico (0 : ℝ) T | ∀ t ∈ Icc (0 : ℝ) τ, E t ≤ E₀ * Real.exp (C * t)}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp [E, E₀, hsol.2.2.1, hsol.2.2.2.1]
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ hτ ↦ hτ.1.2.le⟩
  set Tstar : ℝ := sSup S
  have hTstar_nn : 0 ≤ Tstar := le_csSup hS_bdd h0S
  have hTstar_le : Tstar ≤ T := csSup_le hS_ne fun _ hτ ↦ hτ.1.2.le
  have hTstar_eq : Tstar = T := by
    by_contra hne
    have hlt : Tstar < T := lt_of_le_of_ne hTstar_le hne
    have hTstar_Ico : Tstar ∈ Ico (0 : ℝ) T := ⟨hTstar_nn, hlt⟩
    have hTstar_mem : Tstar ∈ S := by
      refine ⟨hTstar_Ico, fun t ht ↦ ?_⟩
      rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
      · obtain ⟨τ, hτS, htτ⟩ := exists_lt_of_lt_csSup hS_ne ht_lt
        exact hτS.2 t ⟨ht.1, htτ.le⟩
      · rcases eq_or_lt_of_le hTstar_nn with h0 | hpos
        · rw [← h0]; exact h0S.2 0 ⟨le_rfl, le_rfl⟩
        · have hneBot : (𝓝[Ico (0 : ℝ) Tstar] Tstar).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hpos.ne]
            exact right_mem_Icc.mpr hpos.le
          have hsub : Ico (0 : ℝ) Tstar ⊆ Ico 0 T := Ico_subset_Ico_right hlt.le
          have hEtend : Tendsto E (𝓝[Ico (0 : ℝ) Tstar] Tstar) (𝓝 (E Tstar)) :=
            (hE_cont Tstar hTstar_Ico).mono_left (nhdsWithin_mono Tstar hsub)
          have hRtend : Tendsto (fun s ↦ E₀ * Real.exp (C * s))
              (𝓝[Ico (0 : ℝ) Tstar] Tstar) (𝓝 (E₀ * Real.exp (C * Tstar))) :=
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          refine le_of_tendsto_of_tendsto hEtend hRtend
            (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
          obtain ⟨τ, hτS, hsτ⟩ := exists_lt_of_lt_csSup hS_ne hs.2
          exact hτS.2 s ⟨hs.1, hsτ.le⟩
    obtain ⟨v, σ, hvσ, htame⟩ :=
      exists_hamiltonianSolutionOn_Icc_with_tame_energy (u Tstar) (ρ Tstar)
    set δ₁ : ℝ := min (localHalfWidth (u Tstar) (ρ Tstar)) ((T - Tstar) / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (localHalfWidth_pos _ _) (by linarith)
    have hδ₁_le_w : δ₁ ≤ localHalfWidth (u Tstar) (ρ Tstar) := min_le_left _ _
    have hTstar_add_lt : Tstar + δ₁ < T := by
      have : δ₁ ≤ (T - Tstar) / 2 := min_le_right _ _
      linarith
    have hshift := isHamiltonianSolutionOn_shift_Icc hsol hTstar_nn hTstar_add_lt
    have heq := eqOn_of_isHamiltonianSolutionOn_Icc hδ₁_pos.le
      (hvσ.mono (Icc_subset_Icc_right hδ₁_le_w)) hshift
    have hmem_ext : Tstar + δ₁ ∈ S := by
      refine ⟨⟨by linarith, hTstar_add_lt⟩, fun t ht ↦ ?_⟩
      rcases le_total t Tstar with hle | hge
      · exact hTstar_mem.2 t ⟨ht.1, hle⟩
      · set s : ℝ := t - Tstar
        have hs_Icc : s ∈ Icc (0 : ℝ) δ₁ := ⟨by linarith, by linarith [ht.2]⟩
        have hs_w : s ∈ Icc (0 : ℝ) (localHalfWidth (u Tstar) (ρ Tstar)) :=
          ⟨hs_Icc.1, hs_Icc.2.trans hδ₁_le_w⟩
        have ht_eq : Tstar + s = t := by dsimp only [s]; ring
        have hEt : E t = ‖v s‖ ^ 2 + ‖σ s‖ ^ 2 := by
          dsimp only [E]
          rw [heq.1 hs_Icc, heq.2 hs_Icc]
          dsimp only
          rw [ht_eq]
        have hg_cont : ContinuousOn
            (fun r ↦ w1InftyNormH3 (v r) + lInftyNormHk (Nat.le_succ 1) (σ r)) (Icc 0 s) :=
          ((continuous_w1InftyNormH3.comp_continuousOn hvσ.1).add
            ((continuous_lInftyNormHk (Nat.le_succ 1)).comp_continuousOn hvσ.2.1)).mono
            (Icc_subset_Icc_right hs_w.2)
        have hint_le : ∫ r in (0 : ℝ)..s,
            (w1InftyNormH3 (v r) + lInftyNormHk (Nat.le_succ 1) (σ r)) ≤ M * s := by
          calc ∫ r in (0 : ℝ)..s,
                (w1InftyNormH3 (v r) + lInftyNormHk (Nat.le_succ 1) (σ r))
              ≤ ∫ _r in (0 : ℝ)..s, M := by
                refine intervalIntegral.integral_mono_on hs_Icc.1
                  (hg_cont.intervalIntegrable_of_Icc hs_Icc.1) intervalIntegrable_const
                  fun r hr ↦ ?_
                have hr_δ : r ∈ Icc (0 : ℝ) δ₁ := ⟨hr.1, hr.2.trans hs_Icc.2⟩
                rw [heq.1 hr_δ, heq.2 hr_δ]
                exact hM (Tstar + r) ⟨by linarith [hr.1], by linarith [hr_δ.2]⟩
            _ = M * s := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
        have hETstar : E Tstar ≤ E₀ * Real.exp (C * Tstar) :=
          hTstar_mem.2 Tstar ⟨hTstar_nn, le_rfl⟩
        have hexp_le : Real.exp (2 * tameEnergyConst *
              ∫ r in (0 : ℝ)..s, (w1InftyNormH3 (v r) + lInftyNormHk (Nat.le_succ 1) (σ r))) ≤
            Real.exp (C * s) := by
          refine Real.exp_le_exp.mpr ?_
          have htc : 0 ≤ 2 * tameEnergyConst := by rw [tameEnergyConst_def]; norm_num
          have hmul := mul_le_mul_of_nonneg_left hint_le htc
          dsimp only [C]; linarith
        calc E t = ‖v s‖ ^ 2 + ‖σ s‖ ^ 2 := hEt
          _ ≤ E Tstar * Real.exp (2 * tameEnergyConst *
                ∫ r in (0 : ℝ)..s, (w1InftyNormH3 (v r) + lInftyNormHk (Nat.le_succ 1) (σ r))) :=
              htame s hs_w
          _ ≤ E Tstar * Real.exp (C * s) :=
              mul_le_mul_of_nonneg_left hexp_le (by dsimp only [E]; positivity)
          _ ≤ (E₀ * Real.exp (C * Tstar)) * Real.exp (C * s) :=
              mul_le_mul_of_nonneg_right hETstar (Real.exp_nonneg _)
          _ = E₀ * Real.exp (C * t) := by
              rw [mul_assoc, ← Real.exp_add, show C * Tstar + C * s = C * t by
                rw [← ht_eq]; ring]
    linarith [le_csSup hS_bdd hmem_ext]
  intro t ht
  obtain ⟨τ, hτS, htτ⟩ := exists_lt_of_lt_csSup hS_ne (hTstar_eq.symm ▸ ht.2)
  exact hτS.2 t ⟨ht.1, htτ.le⟩

/-- **Yan–Yin local existence in `H³(ℝ) × H²(ℝ)`**: for every initial data pair
`(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)`, there exist `T > 0` and a nonlocal hyperbolic-form solution
`(u, ρ) ∈ C([0, T]; H³(ℝ) × H²(ℝ))` of the two-component Degasperis–Procesi system
with `(u(0), ρ(0)) = (u₀, ρ₀)`.

Reference: K. Yan and Z. Yin, *On the Cauchy problem for a two-component Degasperis-Procesi
system*, J. Differential Equations **252** (2012), 2131–2159, Theorem 2.1 (applied at
Sobolev index `s = 3 > 3 / 2` with parameters `(k₁, k₂, k₃) = (1, 1, 1)`). -/
theorem yanYin_local_existence_H3H2
    (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Icc 0 T) u₀ ρ₀ u ρ := by
  obtain ⟨u, ρ, hsol, _⟩ := exists_hamiltonianSolutionOn_Icc_with_tame_energy u₀ ρ₀
  exact ⟨localHalfWidth u₀ ρ₀, localHalfWidth_pos u₀ ρ₀, u, ρ, hsol⟩

/-- **Yan–Yin `W^{1,∞} × L^∞` continuation criterion**: if `(u, ρ)` is a nonlocal
hyperbolic-form solution on `[0, T)` (`0 < T`) with initial data `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)`
such that `‖u(t)‖_{W^{1,∞}} + ‖ρ(t)‖_{L^∞}` remains uniformly bounded on `[0, T)`, then
the solution continues past `T` to `[0, T + δ]` for some `δ > 0`.

Reference: K. Yan and Z. Yin, *On the Cauchy problem for a two-component Degasperis-Procesi
system*, J. Differential Equations **252** (2012), 2131–2159, Theorem 3.1 (blow-up criterion
`∫_0^T (‖∂_x u(t)‖_{L^∞} + ‖ρ(t)‖_{L^∞}) dt = ∞`). -/
theorem yanYin_continuation_of_bounded_w1Infty
    {T : ℝ} (hT : 0 < T) {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Ico 0 T) u₀ ρ₀ u ρ)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) T,
      w1InftyNormH3 (u t) + lInftyNormHk (Nat.le_succ 1) (ρ t) ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ u' : ℝ → RealHk 3, ∃ ρ' : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Icc 0 (T + δ)) u₀ ρ₀ u' ρ' := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ t ∈ Ico (0 : ℝ) T, w1InftyNormH3 (u t) + lInftyNormHk (Nat.le_succ 1) (ρ t) ≤ M :=
    fun t ht ↦ (hM₀ t ht).trans (le_max_left _ _)
  have henergy := energy_le_exp_of_bounded_w1Infty hT hsol hM
  set Emax : ℝ := (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * Real.exp (2 * tameEnergyConst * M * T)
  have hEmax_nn : 0 ≤ Emax := by dsimp only [Emax]; positivity
  set Rmax : ℝ := 2 * Real.sqrt (Emax + 1) + 1
  have hRmax_pos : 0 < Rmax := by dsimp only [Rmax]; positivity
  set hmin : ℝ := 1 / (12 * tameEnergyConst * Rmax)
  have hhmin_pos : 0 < hmin := by
    dsimp only [hmin]; rw [tameEnergyConst_def]; positivity
  set δ : ℝ := hmin / 2
  have hδ_pos : 0 < δ := half_pos hhmin_pos
  set t₀ : ℝ := max 0 (T - δ)
  have ht₀_nn : 0 ≤ t₀ := le_max_left _ _
  have ht₀_lt : t₀ < T := max_lt hT (by linarith)
  have ht₀_Ico : t₀ ∈ Ico (0 : ℝ) T := ⟨ht₀_nn, ht₀_lt⟩
  have hT_add_le : T + δ ≤ t₀ + hmin := by
    have : T - δ ≤ t₀ := le_max_right _ _
    dsimp only [δ] at this ⊢; linarith
  have hE_t₀ : ‖u t₀‖ ^ 2 + ‖ρ t₀‖ ^ 2 ≤ Emax := by
    refine (henergy t₀ ht₀_Ico).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hC_nn : 0 ≤ 2 * tameEnergyConst * M := by rw [tameEnergyConst_def]; positivity
    exact mul_le_mul_of_nonneg_left ht₀_lt.le hC_nn
  have hhmin_le : hmin ≤ localHalfWidth (u t₀) (ρ t₀) := by
    rw [localHalfWidth_def]
    dsimp only [hmin]
    have hrad_le : localRadius (u t₀) (ρ t₀) ≤ Rmax := by
      rw [localRadius_def]
      dsimp only [Rmax]
      have hsq : Real.sqrt (‖u t₀‖ ^ 2 + ‖ρ t₀‖ ^ 2 + 1) ≤ Real.sqrt (Emax + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    have hden_pos : 0 < 12 * tameEnergyConst * localRadius (u t₀) (ρ t₀) := by
      rw [tameEnergyConst_def]; have := localRadius_pos (u t₀) (ρ t₀); positivity
    refine one_div_le_one_div_of_le hden_pos ?_
    have h12 : 0 ≤ 12 * tameEnergyConst := by rw [tameEnergyConst_def]; norm_num
    exact mul_le_mul_of_nonneg_left hrad_le h12
  obtain ⟨v, σ, hvσ_full, _⟩ := exists_hamiltonianSolutionOn_Icc_with_tame_energy (u t₀) (ρ t₀)
  have hvσ : IsHamiltonianSolutionOn (Icc 0 hmin) (u t₀) (ρ t₀) v σ :=
    hvσ_full.mono (Icc_subset_Icc_right hhmin_le)
  let u' : ℝ → RealHk 3 := fun t ↦ if t < t₀ then u t else v (t - t₀)
  let ρ' : ℝ → RealHk 2 := fun t ↦ if t < t₀ then ρ t else σ (t - t₀)
  have hEqLeft : EqOn u' u (Ico 0 T) ∧ EqOn ρ' ρ (Ico 0 T) := by
    have hstep : ∀ t ∈ Ico (0 : ℝ) T, u' t = u t ∧ ρ' t = ρ t := fun t ht ↦ by
      by_cases hlt : t < t₀
      · simp [u', ρ', hlt]
      · have hle : t₀ ≤ t := not_lt.mp hlt
        have hτ_nn : 0 ≤ t - t₀ := sub_nonneg.mpr hle
        have hτ_le : t - t₀ ≤ hmin := by linarith [ht.2, hT_add_le, hδ_pos]
        have hshift := isHamiltonianSolutionOn_shift_Icc (τ := t - t₀) hsol ht₀_nn
          (by linarith [ht.2])
        have heq := eqOn_of_isHamiltonianSolutionOn_Icc hτ_nn
          (hvσ.mono (Icc_subset_Icc_right hτ_le)) hshift
        have hmem : t - t₀ ∈ Icc (0 : ℝ) (t - t₀) := right_mem_Icc.mpr hτ_nn
        have hu_eq : v (t - t₀) = u t := by simpa [add_sub_cancel] using heq.1 hmem
        have hρ_eq : σ (t - t₀) = ρ t := by simpa [add_sub_cancel] using heq.2 hmem
        simp [u', ρ', hlt, hu_eq, hρ_eq]
    exact ⟨fun t ht ↦ (hstep t ht).1, fun t ht ↦ (hstep t ht).2⟩
  have hEqRight : EqOn u' (fun t ↦ v (t - t₀)) (Icc t₀ (T + δ)) ∧
      EqOn ρ' (fun t ↦ σ (t - t₀)) (Icc t₀ (T + δ)) :=
    ⟨fun t ht ↦ by simp [u', not_lt.mpr ht.1], fun t ht ↦ by simp [ρ', not_lt.mpr ht.1]⟩
  have hunshift := isHamiltonianSolutionOn_unshift_Icc hvσ hT_add_le
  have hnhds_left : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (T + δ) → t < T →
      Ico (0 : ℝ) T ∈ 𝓝[Icc 0 (T + δ)] t := fun ht hlt ↦ by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio T, Iio_mem_nhds hlt, fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩
  have hnhds_right : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (T + δ) → T ≤ t →
      Icc t₀ (T + δ) ∈ 𝓝[Icc 0 (T + δ)] t := fun ht hge ↦ by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Ioi t₀, Ioi_mem_nhds (lt_of_lt_of_le ht₀_lt hge), fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
  refine ⟨δ, hδ_pos, u', ρ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_or_ge t T with hlt | hge
    · have hc : ContinuousWithinAt u (Icc 0 (T + δ)) t :=
        (hsol.1 t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin (hnhds_left ht hlt)
      exact hc.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_left ht hlt) fun s hs ↦ hEqLeft.1 hs)
        (hEqLeft.1 ⟨ht.1, hlt⟩)
    · have hc : ContinuousWithinAt (fun τ ↦ v (τ - t₀)) (Icc 0 (T + δ)) t :=
        (hunshift.1 t ⟨lt_of_lt_of_le ht₀_lt hge |>.le, ht.2⟩).mono_of_mem_nhdsWithin
          (hnhds_right ht hge)
      exact hc.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_right ht hge) fun s hs ↦ hEqRight.1 hs)
        (hEqRight.1 ⟨(lt_of_lt_of_le ht₀_lt hge).le, ht.2⟩)
  · intro t ht
    rcases lt_or_ge t T with hlt | hge
    · have hc : ContinuousWithinAt ρ (Icc 0 (T + δ)) t :=
        (hsol.2.1 t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin (hnhds_left ht hlt)
      exact hc.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_left ht hlt) fun s hs ↦ hEqLeft.2 hs)
        (hEqLeft.2 ⟨ht.1, hlt⟩)
    · have hc : ContinuousWithinAt (fun τ ↦ σ (τ - t₀)) (Icc 0 (T + δ)) t :=
        (hunshift.2.1 t ⟨(lt_of_lt_of_le ht₀_lt hge).le, ht.2⟩).mono_of_mem_nhdsWithin
          (hnhds_right ht hge)
      exact hc.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_right ht hge) fun s hs ↦ hEqRight.2 hs)
        (hEqRight.2 ⟨(lt_of_lt_of_le ht₀_lt hge).le, ht.2⟩)
  · rw [hEqLeft.1 ⟨le_rfl, hT⟩, hsol.2.2.1]
  · rw [hEqLeft.2 ⟨le_rfl, hT⟩, hsol.2.2.2.1]
  · intro t ht
    rcases lt_or_ge t T with hlt | hge
    · have hd := (hsol.2.2.2.2.1 t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin (hnhds_left ht hlt)
      have hu_eq : u' t = u t := hEqLeft.1 ⟨ht.1, hlt⟩
      have hρ_eq : ρ' t = ρ t := hEqLeft.2 ⟨ht.1, hlt⟩
      rw [← hu_eq, ← hρ_eq] at hd
      exact hd.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_left ht hlt) fun s hs ↦ by rw [hEqLeft.1 hs])
        (by rw [hu_eq])
    · have ht_r : t ∈ Icc t₀ (T + δ) := ⟨(lt_of_lt_of_le ht₀_lt hge).le, ht.2⟩
      have hd := (hunshift.2.2.1 t ht_r).mono_of_mem_nhdsWithin (hnhds_right ht hge)
      have hu_eq : u' t = v (t - t₀) := hEqRight.1 ht_r
      have hρ_eq : ρ' t = σ (t - t₀) := hEqRight.2 ht_r
      rw [← hu_eq, ← hρ_eq] at hd
      exact hd.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_right ht hge) fun s hs ↦ by rw [hEqRight.1 hs])
        (by rw [hu_eq])
  · intro t ht
    rcases lt_or_ge t T with hlt | hge
    · have hd := (hsol.2.2.2.2.2 t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin (hnhds_left ht hlt)
      have hu_eq : u' t = u t := hEqLeft.1 ⟨ht.1, hlt⟩
      have hρ_eq : ρ' t = ρ t := hEqLeft.2 ⟨ht.1, hlt⟩
      rw [← hu_eq, ← hρ_eq] at hd
      exact hd.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_left ht hlt) fun s hs ↦ by rw [hEqLeft.2 hs])
        (by rw [hρ_eq])
    · have ht_r : t ∈ Icc t₀ (T + δ) := ⟨(lt_of_lt_of_le ht₀_lt hge).le, ht.2⟩
      have hd := (hunshift.2.2.2 t ht_r).mono_of_mem_nhdsWithin (hnhds_right ht hge)
      have hu_eq : u' t = v (t - t₀) := hEqRight.1 ht_r
      have hρ_eq : ρ' t = σ (t - t₀) := hEqRight.2 ht_r
      rw [← hu_eq, ← hρ_eq] at hd
      exact hd.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hnhds_right ht hge) fun s hs ↦ by rw [hEqRight.2 hs])
        (by rw [hρ_eq])

/-! ### 2. Base, Non-Vacuity, Sharpness, and Gluing Theorems (Standard Lean Axioms) -/

private lemma realHk2_ext_eval {u v : RealHk 2}
    (h : ∀ x : ℝ, TauCeti.wkpEval1D 2 (by omega) u x = TauCeti.wkpEval1D 2 (by omega) v x) :
    u = v :=
  TauCeti.wkpEval1D_injective 2 (by omega) (ZeroAtInftyContinuousMap.ext h)

/-- Existence of nontrivial small initial data `(0, ρ₀) ∈ H³(ℝ) × H²(ℝ)` with `ρ₀ ≠ 0` and
`‖0‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`. -/
theorem exists_nonzero_small_initialData :
    ∃ ρ₀ : RealHk 2, ρ₀ ≠ 0 ∧ w1InftyNormH3 0 + lInftyNormHk (Nat.le_succ 1) ρ₀ ≤ 1 / 48 := by
  have hvol : (volume : Measure ℝ) (Ioo 0 1) ≠ ⊤ := by simp [Real.volume_Ioo]
  let g₀ : RealHk 0 :=
    TauCeti.wkpZeroEquivLp1D.symm (indicatorConstLp 2 measurableSet_Ioo hvol (1 : ℝ))
  have hg₀ : g₀ ≠ 0 := by
    intro h0
    have hind : indicatorConstLp 2 measurableSet_Ioo hvol (1 : ℝ) = 0 := by
      simpa [g₀] using congrArg TauCeti.wkpZeroEquivLp1D h0
    have hint := congrArg (fun f : Lp ℝ 2 (volume : Measure ℝ) ↦ ∫ x : ℝ, f x) hind
    rw [integral_indicatorConstLp measurableSet_Ioo hvol (1 : ℝ),
      integral_congr_ae (Lp.coeFn_zero ℝ 2 volume)] at hint
    simp [Measure.real, Real.volume_Ioo] at hint
  let ρ₁ : RealHk 2 := TauCeti.helmholtzResolvent1D 1 zero_lt_one 0 g₀
  have hρ₁ : ρ₁ ≠ 0 := by
    intro h0
    apply hg₀
    have hop := congrArg (TauCeti.helmholtzOp1D 1 0) h0
    rwa [TauCeti.helmholtzOp1D_helmholtzResolvent1D, map_zero] at hop
  let c : ℝ := (1 / 48 : ℝ) / (lInftyNormHk (by omega) ρ₁ + 1)
  have hc_pos : 0 < c := by positivity [lInftyNormHk_nonneg (by omega) ρ₁]
  refine ⟨c • ρ₁, smul_ne_zero hc_pos.ne' hρ₁, ?_⟩
  rw [w1InftyNormH3_zero, zero_add, lInftyNormHk_smul, abs_of_pos hc_pos]
  have hden_pos : 0 < lInftyNormHk (by omega) ρ₁ + 1 := by
    linarith [lInftyNormHk_nonneg (by omega) ρ₁]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- Existence and uniqueness of the trivial zero solution on `[0, T]` (`0 ≤ T`) in both
formulations. -/
theorem existsUnique_solutionOn_Icc_zero {T : ℝ} (hT : 0 ≤ T) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Icc 0 T) 0 0 u ρ ∧
      IsSolutionOn (Icc 0 T) 0 0 u ρ ∧
      (∀ u' ρ', IsHamiltonianSolutionOn (Icc 0 T) 0 0 u' ρ' →
        Set.EqOn u' u (Icc 0 T) ∧ Set.EqOn ρ' ρ (Icc 0 T)) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, isHamiltonianSolutionOn_zero (Icc 0 T), isSolutionOn_zero (Icc 0 T),
    fun _ _ h' ↦
      eqOn_of_isHamiltonianSolutionOn_Icc hT h' (isHamiltonianSolutionOn_zero (Icc 0 T))⟩

/-- Non-stationary sharpness on any positive compact interval `[0, T]` (`0 < T`): for any
`ρ₀ ≠ 0`, the constant pair `(0, ρ₀)` is not a nonlocal hyperbolic-form solution on `[0, T]`. -/
theorem not_isHamiltonianSolutionOn_const_of_ne_zero_rho_Icc
    {T : ℝ} (hT : 0 < T) {ρ₀ : RealHk 2} (hρ : ρ₀ ≠ 0) :
    ¬ IsHamiltonianSolutionOn (Icc 0 T) 0 ρ₀ (fun _ ↦ 0) (fun _ ↦ ρ₀) := by
  intro hsol
  have hd := hsol.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩
  have h0 : TauCeti.Wkp.lowerOrder 2 (0 : RealHk 3) = 0 := by
    rw [← TauCeti.Wkp.lowerOrderL_apply, map_zero]
  have hlo : TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₀) = 0 := by
    have huniq := (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩).eq_deriv (Icc 0 T) hd
      (hasDerivWithinAt_const 0 (Icc 0 T) (TauCeti.Wkp.lowerOrder 2 (0 : RealHk 3)))
    rwa [h0, wkpMulH2_zero_left, neg_zero, dpNonlinF_zero, h0, zero_add, zero_add] at huniq
  have hE : dpNonlinE ρ₀ = 0 := TauCeti.wkpEval1D_injective 3 (by omega) <|
    ZeroAtInftyContinuousMap.ext fun x ↦ by
      rw [← TauCeti.wkpEval1D_lowerOrder 2 (by omega), hlo, map_zero, map_zero]
  rw [dpNonlinE_def] at hE
  have hres : TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ₀) = 0 := by
    simpa [smul_smul] using congrArg (fun z : RealHk 3 ↦ -(2 : ℝ) • z) hE
  rw [TauCeti.helmholtzDerivResolvent1D_succ_eq 1 zero_lt_one 1 (wkpSqH2 ρ₀)] at hres
  have hderiv_sq : TauCeti.wkpDeriv1D 1 (wkpSqH2 ρ₀) = 0 := by
    have h2 := congrArg (TauCeti.helmholtzOp1D 1 1) hres
    rwa [TauCeti.helmholtzOp1D_helmholtzResolvent1D, map_zero] at h2
  have hd_sq : ∀ x : ℝ, HasDerivAt (fun y ↦ TauCeti.wkpEval1D 2 (by omega) (wkpSqH2 ρ₀) y) 0 x :=
    fun x ↦ by simpa [hderiv_sq, map_zero, _root_.zero_apply] using
      TauCeti.hasDerivAt_wkpEval1D 1 le_rfl (wkpSqH2 ρ₀) x
  have hconst := is_const_of_deriv_eq_zero
    (fun x ↦ (hd_sq x).differentiableAt) (fun x ↦ (hd_sq x).deriv)
  apply hρ; refine realHk2_ext_eval fun x ↦ ?_
  rw [map_zero, _root_.zero_apply, ← sq_eq_zero_iff, ← wkpEval1D_wkpSqH2]
  exact tendsto_const_nhds_iff.mp (((ZeroAtInftyContinuousMapClass.zero_at_infty
    (TauCeti.wkpEval1D 2 (by omega) (wkpSqH2 ρ₀))).mono_left atTop_le_cocompact).congr
    fun y ↦ (hconst x y).symm)

/-- Sharpness witness for `0 < T` in `yanYin_continuation_of_bounded_w1Infty`: at `T = 0`,
for `ρ₀ ≠ 0`, the constant pair `(0, ρ₀)` vacuously solves on `Ico 0 0 = ∅` and satisfies
any uniform bound on `Ico 0 0`, yet never solves on `[0, 0 + δ]` for any `δ > 0`. -/
theorem exists_solutionOn_Ico_zero_const_not_extendable :
    ∃ ρ₀ : RealHk 2, ρ₀ ≠ 0 ∧
      IsHamiltonianSolutionOn (Ico 0 0) 0 ρ₀ (fun _ ↦ 0) (fun _ ↦ ρ₀) ∧
      (∀ t ∈ Ico (0 : ℝ) 0,
        w1InftyNormH3 (0 : RealHk 3) + lInftyNormHk (Nat.le_succ 1) ρ₀ ≤
          lInftyNormHk (Nat.le_succ 1) ρ₀) ∧
      ∀ δ : ℝ, 0 < δ → ¬ IsHamiltonianSolutionOn (Icc 0 (0 + δ)) 0 ρ₀ (fun _ ↦ 0) (fun _ ↦ ρ₀) := by
  obtain ⟨ρ₀, hρ₀, _⟩ := exists_nonzero_small_initialData
  refine ⟨ρ₀, hρ₀, ?_, fun _ ht ↦ absurd ht (by simp), fun δ hδ ↦ ?_⟩
  · refine ⟨continuousOn_const, continuousOn_const, rfl, rfl,
      fun _ ht ↦ absurd ht (by simp), fun _ ht ↦ absurd ht (by simp)⟩
  · rw [zero_add]
    exact not_isHamiltonianSolutionOn_const_of_ne_zero_rho_Icc hδ hρ₀

/-- Interval gluing on `[0, T)` (`0 < T`): if for every `τ ∈ [0, T)` there exists a nonlocal
hyperbolic-form solution on `[0, τ]` with initial data `(u₀, ρ₀)`, then there exists a single
global pair `(u, ρ)` solving on `[0, T)`. -/
theorem glue_hamiltonianSolutionOn_Ico {T : ℝ} (hT : 0 < T)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hex : ∀ τ ∈ Ico (0 : ℝ) T, ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Icc 0 τ) u₀ ρ₀ u ρ) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Ico 0 T) u₀ ρ₀ u ρ := by
  let τ : ℝ → ℝ := fun t ↦ if t ∈ Ico (0 : ℝ) T then (t + T) / 2 else 0
  have hτ_def : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) T → τ t = (t + T) / 2 :=
    fun ht ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hτ_mem : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) T → τ t ∈ Ico (0 : ℝ) T := fun {t} ht ↦ by
    rw [hτ_def ht]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  have ht_lt_τ : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) T → t < τ t := fun {t} ht ↦ by
    rw [hτ_def ht]; linarith [ht.2]
  have hτ_all : ∀ t : ℝ, τ t ∈ Ico (0 : ℝ) T := fun t ↦ by
    by_cases ht : t ∈ Ico (0 : ℝ) T
    · exact hτ_mem ht
    · dsimp only [τ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]; exact ⟨le_rfl, hT⟩
  choose uLoc ρLoc hLoc using fun t : ℝ ↦ hex (τ t) (hτ_all t)
  let U : ℝ → RealHk 3 := fun t ↦ uLoc t t
  let R : ℝ → RealHk 2 := fun t ↦ ρLoc t t
  have hagree : ∀ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T),
      EqOn U (uLoc t) (Ico 0 (τ t)) ∧ EqOn R (ρLoc t) (Ico 0 (τ t)) := by
    intro t ht
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hs_mem : s ∈ Ico (0 : ℝ) T := ⟨hs.1, hs.2.trans (hτ_mem ht).2⟩
      have hm_nn : 0 ≤ min (τ s) (τ t) := le_min (hτ_mem hs_mem).1 (hτ_mem ht).1
      have heq := (eqOn_of_isHamiltonianSolutionOn_Icc hm_nn
        ((hLoc s).mono (Icc_subset_Icc_right (min_le_left _ _)))
        ((hLoc t).mono (Icc_subset_Icc_right (min_le_right _ _)))).1
      exact heq ⟨hs.1, le_min (ht_lt_τ hs_mem).le hs.2.le⟩
    · have hs_mem : s ∈ Ico (0 : ℝ) T := ⟨hs.1, hs.2.trans (hτ_mem ht).2⟩
      have hm_nn : 0 ≤ min (τ s) (τ t) := le_min (hτ_mem hs_mem).1 (hτ_mem ht).1
      have heq := (eqOn_of_isHamiltonianSolutionOn_Icc hm_nn
        ((hLoc s).mono (Icc_subset_Icc_right (min_le_left _ _)))
        ((hLoc t).mono (Icc_subset_Icc_right (min_le_right _ _)))).2
      exact heq ⟨hs.1, le_min (ht_lt_τ hs_mem).le hs.2.le⟩
  have hnhds_sub : ∀ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T), Icc (0 : ℝ) (τ t) ∈ 𝓝[Ico 0 T] t := by
    intro t ht
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio (τ t), Iio_mem_nhds (ht_lt_τ ht), fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  have hnhds_ico : ∀ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T), Ico (0 : ℝ) (τ t) ∈ 𝓝[Ico 0 T] t := by
    intro t ht
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio (τ t), Iio_mem_nhds (ht_lt_τ ht), fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩
  refine ⟨U, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hc : ContinuousWithinAt (uLoc t) (Ico 0 T) t :=
      ((hLoc t).1 t ⟨ht.1, (ht_lt_τ ht).le⟩).mono_of_mem_nhdsWithin (hnhds_sub ht)
    exact hc.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hnhds_ico ht) fun s hs ↦ (hagree ht).1 hs)
      ((hagree ht).1 ⟨ht.1, ht_lt_τ ht⟩)
  · intro t ht
    have hc : ContinuousWithinAt (ρLoc t) (Ico 0 T) t :=
      ((hLoc t).2.1 t ⟨ht.1, (ht_lt_τ ht).le⟩).mono_of_mem_nhdsWithin (hnhds_sub ht)
    exact hc.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hnhds_ico ht) fun s hs ↦ (hagree ht).2 hs)
      ((hagree ht).2 ⟨ht.1, ht_lt_τ ht⟩)
  · simpa [U] using (hLoc 0).2.2.1
  · simpa [R] using (hLoc 0).2.2.2.1
  · intro t ht
    have hd : HasDerivWithinAt (fun s ↦ TauCeti.Wkp.lowerOrder 2 (uLoc t s))
        (-wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (uLoc t t)) (TauCeti.wkpDeriv1D 2 (uLoc t t)) +
          TauCeti.Wkp.lowerOrder 2 (dpNonlinF (uLoc t t)) +
          TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρLoc t t)))
        (Ico 0 T) t :=
      ((hLoc t).2.2.2.2.1 t ⟨ht.1, (ht_lt_τ ht).le⟩).mono_of_mem_nhdsWithin (hnhds_sub ht)
    have hU_eq : U t = uLoc t t := (hagree ht).1 ⟨ht.1, ht_lt_τ ht⟩
    have hR_eq : R t = ρLoc t t := (hagree ht).2 ⟨ht.1, ht_lt_τ ht⟩
    rw [← hU_eq, ← hR_eq] at hd
    exact hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hnhds_ico ht) fun s hs ↦ by rw [(hagree ht).1 hs])
      (by rw [hU_eq])
  · intro t ht
    have hd : HasDerivWithinAt (fun s ↦ TauCeti.Wkp.lowerOrder 1 (ρLoc t s))
        (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (uLoc t t)))
            (TauCeti.wkpDeriv1D 1 (ρLoc t t)) -
          (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (uLoc t t)))
            (TauCeti.Wkp.lowerOrder 1 (ρLoc t t)))
        (Ico 0 T) t :=
      ((hLoc t).2.2.2.2.2 t ⟨ht.1, (ht_lt_τ ht).le⟩).mono_of_mem_nhdsWithin (hnhds_sub ht)
    have hU_eq : U t = uLoc t t := (hagree ht).1 ⟨ht.1, ht_lt_τ ht⟩
    have hR_eq : R t = ρLoc t t := (hagree ht).2 ⟨ht.1, ht_lt_τ ht⟩
    rw [← hU_eq, ← hR_eq] at hd
    exact hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hnhds_ico ht) fun s hs ↦ by rw [(hagree ht).2 hs])
      (by rw [hR_eq])

/-! ### 3. Small-Data Global Existence and Uniqueness on `[0, 1]` -/

/-- Global existence and uniqueness on `[0, 1]` in the nonlocal hyperbolic formulation for small
initial data `(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` satisfying
`‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`. -/
theorem exists_hamiltonianSolutionOn_Icc_zero_one_of_small_w1Infty
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hsmall : w1InftyNormH3 u₀ + lInftyNormHk (Nat.le_succ 1) ρ₀ ≤ 1 / 48) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Icc 0 1) u₀ ρ₀ u ρ ∧
      (∀ u' : ℝ → RealHk 3, ∀ ρ' : ℝ → RealHk 2,
        IsHamiltonianSolutionOn (Icc 0 1) u₀ ρ₀ u' ρ' →
        Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) := by
  have hex_full : ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsHamiltonianSolutionOn (Icc 0 1) u₀ ρ₀ u ρ := by
    let S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 |
      ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2, IsHamiltonianSolutionOn (Icc 0 τ) u₀ ρ₀ u ρ}
    obtain ⟨T₀, hT₀, uLoc, ρLoc, hLoc⟩ := yanYin_local_existence_H3H2 u₀ ρ₀
    have hmin_mem : min T₀ 1 ∈ S :=
      ⟨⟨le_min hT₀.le zero_le_one, min_le_right _ _⟩, uLoc, ρLoc,
        hLoc.mono (Icc_subset_Icc_right (min_le_left _ _))⟩
    have hS_ne : S.Nonempty := ⟨min T₀ 1, hmin_mem⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ hτ ↦ hτ.1.2⟩
    let Tstar : ℝ := sSup S
    have hTstar_pos : 0 < Tstar :=
      lt_of_lt_of_le (lt_min hT₀ zero_lt_one) (le_csSup hS_bdd hmin_mem)
    have hTstar_le : Tstar ≤ 1 := csSup_le hS_ne fun _ hτ ↦ hτ.1.2
    have hex_Ico : ∀ τ ∈ Ico (0 : ℝ) Tstar,
        ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2, IsHamiltonianSolutionOn (Icc 0 τ) u₀ ρ₀ u ρ := by
      intro τ hτ
      obtain ⟨τ', hτ'S, hτ_lt⟩ := exists_lt_of_lt_csSup hS_ne hτ.2
      obtain ⟨_, u', ρ', h'⟩ := hτ'S
      exact ⟨u', ρ', h'.mono (Icc_subset_Icc_right hτ_lt.le)⟩
    obtain ⟨U, R, hUR⟩ := glue_hamiltonianSolutionOn_Ico hTstar_pos hex_Ico
    have hbdd : ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) Tstar,
        w1InftyNormH3 (U t) + lInftyNormHk (by omega) (R t) ≤ M :=
      ⟨2 * (w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀),
        apriori_w1Infty_add_linfty_le_Ico hTstar_le hUR hsmall⟩
    obtain ⟨δ, hδ, u', ρ', h'⟩ := yanYin_continuation_of_bounded_w1Infty hTstar_pos hUR hbdd
    rcases le_total 1 (Tstar + δ) with h1 | h1
    · exact ⟨u', ρ', h'.mono (Icc_subset_Icc_right h1)⟩
    · exfalso
      have hmem : Tstar + δ ∈ S := ⟨⟨by linarith, h1⟩, u', ρ', h'⟩
      linarith [le_csSup hS_bdd hmem]
  obtain ⟨u, ρ, hsol⟩ := hex_full
  exact ⟨u, ρ, hsol, fun u' ρ' h' ↦ eqOn_of_isHamiltonianSolutionOn_Icc zero_le_one h' hsol⟩

/-- Global existence and uniqueness on `[0, 1]` in the momentum formulation for small initial data
`(u₀, ρ₀) ∈ H³(ℝ) × H²(ℝ)` satisfying `‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`. -/
theorem exists_solutionOn_Icc_zero_one_of_small_w1Infty
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hsmall : w1InftyNormH3 u₀ + lInftyNormHk (Nat.le_succ 1) ρ₀ ≤ 1 / 48) :
    ∃ u : ℝ → RealHk 3, ∃ ρ : ℝ → RealHk 2,
      IsSolutionOn (Icc 0 1) u₀ ρ₀ u ρ ∧
      (∀ u' : ℝ → RealHk 3, ∀ ρ' : ℝ → RealHk 2,
        IsSolutionOn (Icc 0 1) u₀ ρ₀ u' ρ' →
        Set.EqOn u' u (Icc 0 1) ∧ Set.EqOn ρ' ρ (Icc 0 1)) := by
  obtain ⟨u, ρ, hsol, huniq⟩ := exists_hamiltonianSolutionOn_Icc_zero_one_of_small_w1Infty hsmall
  exact ⟨u, ρ, (isSolutionOn_iff (Icc 0 1) u₀ ρ₀ u ρ).2 hsol,
    fun u' ρ' h' ↦ huniq u' ρ' ((isSolutionOn_iff (Icc 0 1) u₀ ρ₀ u' ρ').1 h')⟩

end PDE.TwoComponentDP
