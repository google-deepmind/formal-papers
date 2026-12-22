/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DelayDifferential.LinearHistory
public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Existence, Evolution Families, and Eventual Compactness for Linear Delay Equations

This module constructs global solutions on $[s - r, \infty)$ for the nonhomogeneous linear delay
differential equation $x'(t) = L(t) x_t + z(t)$ via Picard iteration, bundles the homogeneous
solution operator $T(t, s) : C([-r, 0], E) \to_L C([-r, 0], E)$ as a half-line evolution family
(`Dynamics.IsHalfLineEvolutionFamily`), establishes exponential growth bounds under uniformly
bounded coefficients, and proves eventual compactness of $T(t, s)$ for $t \ge s + r$ when $E$ is
finite-dimensional via the Arzelà–Ascoli theorem (Hale, *Theory of Functional Differential
Equations*, Chapters 3 and 6).

## Main declarations

* Global Picard existence and uniqueness: `ODE.nonhomDelaySol`, `ODE.nonhomDelaySol_spec`,
  `ODE.eqOn_nonhomDelaySol_of_isNonhomDelaySolOn`, `ODE.homDelaySol`, `ODE.homDelaySol_spec`.
* Solution evolution family: `ODE.delayEvolOp`, `ODE.delayEvolOp_apply`, `ODE.delayEvolOp_self`,
  `ODE.delayEvolOp_comp`, `ODE.delayEvolOp_continuousOn`,
  `ODE.isHalfLineEvolutionFamily_delayEvolOp`.
* Exponential growth and compactness: `ODE.norm_delayEvolOp_le_exp`,
  `ODE.exists_exp_bound_delayEvolOp`, `ODE.isCompactOperator_delayEvolOp`.
* Concrete infinite-dimensional witness: `ODE.scalarUnitDelayDecay_witness`.

## References

* Lucas Backes, Davor Dragičević, Mihály Pituk, *Shadowing, Hyers--Ulam stability and
  hyperbolicity for nonautonomous linear delay differential equations*, arXiv:2401.10764 (2024)
  (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set Topology

public noncomputable section

universe u

namespace ODE

/-! ### 1. Picard Iteration and Global Existence of Solutions -/

section PicardExistence

private lemma continuousOn_intervalIntegral_Ici {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {s : ℝ}
    (hf : ContinuousOn f (Set.Ici s)) :
    ContinuousOn (fun t ↦ ∫ τ in s..t, f τ) (Set.Ici s) := by
  let fExt : ℝ → E := fun τ ↦ f (max s τ)
  have hfExt : Continuous fExt :=
    hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hc : Continuous (fun t ↦ ∫ τ in s..t, fExt τ) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hfExt.integral_hasStrictDerivAt s t).hasDerivAt.continuousAt
  refine hc.continuousOn.congr fun t ht ↦ ?_
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht] at hτ
  simp [fExt, max_eq_right hτ.1]

private lemma integral_hasDerivWithinAt_Ici {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {s t : ℝ} (hs : s ≤ t)
    (hf : ContinuousOn f (Set.Ici s)) :
    HasDerivWithinAt (fun u ↦ ∫ τ in s..u, f τ) (f t) (Set.Ici s) t := by
  let fExt : ℝ → E := fun τ ↦ f (max s τ)
  have hfExt : Continuous fExt :=
    hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hd : HasDerivWithinAt (fun u ↦ ∫ τ in s..u, fExt τ) (fExt t) (Set.Ici s) t :=
    (hfExt.integral_hasStrictDerivAt s t).hasDerivAt.hasDerivWithinAt
  have heq : EqOn (fun u ↦ ∫ τ in s..u, f τ) (fun u ↦ ∫ τ in s..u, fExt τ) (Set.Ici s) := by
    intro u hu
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hu] at hτ
    simp [fExt, max_eq_right hτ.1]
  rw [show fExt t = f t by simp [fExt, max_eq_right hs]] at hd
  exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq) (heq hs)

private def initExt {E : Type u} [NormedAddCommGroup E] (r s : ℝ) (hr : 0 ≤ r)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) (t : ℝ) : E :=
  φ (Set.projIcc (-r) 0 (neg_nonpos.mpr hr) (t - s))

private lemma continuous_initExt {E : Type u} [NormedAddCommGroup E] (r s : ℝ) (hr : 0 ≤ r)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) : Continuous (initExt r s hr φ) :=
  φ.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))

private lemma initExt_eq_of_mem {E : Type u} [NormedAddCommGroup E] {r s t : ℝ} (hr : 0 ≤ r)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) (ht : t ∈ Set.Icc (s - r) s) :
    initExt r s hr φ t = φ ⟨t - s, by linarith [ht.1], by linarith [ht.2]⟩ := by
  dsimp [initExt]
  rw [Set.projIcc_of_mem (neg_nonpos.mpr hr) ⟨by linarith [ht.1], by linarith [ht.2]⟩]

private lemma initExt_eq_zero_eval {E : Type u} [NormedAddCommGroup E] {r s t : ℝ} (hr : 0 ≤ r)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) (ht : s ≤ t) :
    initExt r s hr φ t = φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ := by
  dsimp [initExt]
  rw [Set.projIcc_of_right_le (neg_nonpos.mpr hr) (by linarith)]

private def picardIter {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (r : ℝ) (hr : 0 ≤ r)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (z : ℝ → E) (s : ℝ)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) : ℕ → ℝ → E
  | 0, t => initExt r s hr φ t
  | n + 1, t =>
      initExt r s hr φ (min t s) +
        ∫ τ in s..(max t s), (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ)

private lemma picardIter_continuousOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (r : ℝ) (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E} {s : ℝ}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    ∀ n, ContinuousOn (picardIter r hr L z s φ n) (Set.Ici (s - r)) := by
  intro n
  induction n with
  | zero =>
    exact (continuous_initExt r s hr φ).continuousOn
  | succ n ih =>
    have hsl : ContinuousOn (fun τ ↦ historySlice r (picardIter r hr L z s φ n) τ) (Set.Ici s) :=
      historySlice_continuousOn ih le_rfl
    have hf : ContinuousOn
        (fun τ ↦ L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ) (Set.Ici s) :=
      (hL.clm_apply hsl).add hz
    have hint : ContinuousOn
        (fun u ↦ ∫ τ in s..u, (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ))
        (Set.Ici s) :=
      continuousOn_intervalIntegral_Ici hf
    have h1 : Continuous (fun t ↦ initExt r s hr φ (min t s)) :=
      (continuous_initExt r s hr φ).comp (continuous_id.min continuous_const)
    have h2 : ContinuousOn (fun t ↦ ∫ τ in s..(max t s),
        (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ)) (Set.Ici (s - r)) :=
      hint.comp (continuous_id.max continuous_const).continuousOn fun _ _ ↦ le_max_right _ _
    exact h1.continuousOn.add h2

private lemma picardIter_eq_init {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r s t : ℝ} (hr : 0 ≤ r)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (z : ℝ → E)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) (ht : t ≤ s) :
    ∀ n, picardIter r hr L z s φ n t = initExt r s hr φ t
  | 0 => rfl
  | _ + 1 => by
    simp [picardIter, min_eq_left ht, max_eq_right ht]

private lemma picardIter_succ_eq_of_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r s t : ℝ} (hr : 0 ≤ r)
    (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (z : ℝ → E)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) (ht : s ≤ t) (n : ℕ) :
    picardIter r hr L z s φ (n + 1) t =
      φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
        ∫ τ in s..t, (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ) := by
  simp only [picardIter, min_eq_right ht, max_eq_left ht, initExt_eq_zero_eval hr φ le_rfl]

private def normBoundL {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (s b : ℝ) : ℝ :=
  max 0 (sSup ((fun τ ↦ ‖L τ‖) '' Set.Icc s b))

private lemma normBoundL_nonneg {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (s b : ℝ) :
    0 ≤ normBoundL L s b :=
  le_max_left _ _

private lemma norm_le_normBoundL {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s b : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici s)) {τ : ℝ} (hτ : τ ∈ Set.Icc s b) :
    ‖L τ‖ ≤ normBoundL L s b := by
  have hcomp : IsCompact ((fun u ↦ ‖L u‖) '' Set.Icc s b) :=
    isCompact_Icc.image_of_continuousOn ((hL.mono Set.Icc_subset_Ici_self).norm)
  exact le_max_of_le_right (le_csSup hcomp.bddAbove ⟨τ, hτ, rfl⟩)

private lemma integral_sub_left_pow (s t : ℝ) (n : ℕ) :
    ∫ τ in s..t, (τ - s) ^ n = (t - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun τ ↦ (τ - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hderiv : ∀ τ ∈ Set.uIcc s t, HasDerivAt F ((τ - s) ^ n) τ := by
    intro τ _
    have h1 : HasDerivAt (fun u ↦ (u - s) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (τ - s) ^ n * 1) τ :=
      ((hasDerivAt_id τ).sub_const s).pow (n + 1)
    have h2 := h1.div_const ((n + 1 : ℕ) : ℝ)
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert h2 using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun τ ↦ (τ - s) ^ n) volume s t :=
    ((continuous_id.sub continuous_const).pow n).intervalIntegrable s t
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [F, sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero] at heq
  exact heq

private lemma picardIter_diff_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r s b : ℝ} (hr : 0 ≤ r) (hsb : s ≤ b)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    let M := normBoundL L s b
    let C₁ := sSup ((fun t ↦ ‖picardIter r hr L z s φ 1 t -
      picardIter r hr L z s φ 0 t‖) '' Set.Icc s b)
    0 ≤ C₁ ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (s - r) b,
      ‖picardIter r hr L z s φ (n + 1) t - picardIter r hr L z s φ n t‖ ≤
        if t ≤ s then 0 else C₁ * (M * (t - s)) ^ n / (n.factorial : ℝ) := by
  intro M C₁
  have hdiff_cont : ContinuousOn (fun t ↦ ‖picardIter r hr L z s φ 1 t -
      picardIter r hr L z s φ 0 t‖) (Set.Icc s b) :=
    (((picardIter_continuousOn r hr hL hz φ 1).sub
      (picardIter_continuousOn r hr hL hz φ 0)).mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))).norm
  have hcomp : IsCompact ((fun t ↦ ‖picardIter r hr L z s φ 1 t -
      picardIter r hr L z s φ 0 t‖) '' Set.Icc s b) :=
    isCompact_Icc.image_of_continuousOn hdiff_cont
  have hC1_mem : ‖picardIter r hr L z s φ 1 s - picardIter r hr L z s φ 0 s‖ ∈
      (fun t ↦ ‖picardIter r hr L z s φ 1 t - picardIter r hr L z s φ 0 t‖) '' Set.Icc s b :=
    ⟨s, ⟨le_rfl, hsb⟩, rfl⟩
  have hC1_nonneg : 0 ≤ C₁ := le_trans (norm_nonneg _) (le_csSup hcomp.bddAbove hC1_mem)
  have hM_nonneg : 0 ≤ M := normBoundL_nonneg L s b
  refine ⟨hC1_nonneg, ?_⟩
  intro n
  induction n with
  | zero =>
    intro t ht
    split_ifs with hts
    · rw [picardIter_eq_init hr L z φ hts 1, picardIter_eq_init hr L z φ hts 0, sub_self, norm_zero]
    · have hts' : s ≤ t := (not_le.mp hts).le
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact le_csSup hcomp.bddAbove ⟨t, ⟨hts', ht.2⟩, rfl⟩
  | succ n ih =>
    intro t ht
    split_ifs with hts
    · rw [picardIter_eq_init hr L z φ hts (n + 2), picardIter_eq_init hr L z φ hts (n + 1),
        sub_self, norm_zero]
    · have hst : s ≤ t := (not_le.mp hts).le
      rw [picardIter_succ_eq_of_le hr L z φ hst (n + 1),
        picardIter_succ_eq_of_le hr L z φ hst n]
      have h1c := picardIter_continuousOn r hr hL hz φ (n + 1)
      have h0c := picardIter_continuousOn r hr hL hz φ n
      have hsub_eq :
          (φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
              ∫ τ in s..t, (L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ) + z τ)) -
            (φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
              ∫ τ in s..t, (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ)) =
            ∫ τ in s..t,
              L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ -
                historySlice r (picardIter r hr L z s φ n) τ) := by
        have hint1 : IntervalIntegrable
            (fun τ ↦ L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ) + z τ) volume s t :=
          ((Set.uIcc_of_le hst) ▸
            ((hL.mono Set.Icc_subset_Ici_self).clm_apply
              ((historySlice_continuousOn h1c le_rfl).mono Set.Icc_subset_Ici_self)).add
              (hz.mono Set.Icc_subset_Ici_self)).intervalIntegrable
        have hint0 : IntervalIntegrable
            (fun τ ↦ L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ) volume s t :=
          ((Set.uIcc_of_le hst) ▸
            ((hL.mono Set.Icc_subset_Ici_self).clm_apply
              ((historySlice_continuousOn h0c le_rfl).mono Set.Icc_subset_Ici_self)).add
              (hz.mono Set.Icc_subset_Ici_self)).intervalIntegrable
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint0]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [map_sub]
        abel
      rw [hsub_eq]
      have hslice_bound : ∀ τ ∈ Set.Icc s t,
          ‖L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ -
              historySlice r (picardIter r hr L z s φ n) τ)‖ ≤
            (C₁ * M ^ (n + 1) / (n.factorial : ℝ)) * (τ - s) ^ n := by
        intro τ hτ
        have hτ1 : ContinuousOn (picardIter r hr L z s φ (n + 1)) (Set.Icc (τ - r) τ) :=
          h1c.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [hτ.1])))
        have hτ0 : ContinuousOn (picardIter r hr L z s φ n) (Set.Icc (τ - r) τ) :=
          h0c.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [hτ.1])))
        have hdiff_slice :
            ‖historySlice r (picardIter r hr L z s φ (n + 1)) τ -
                historySlice r (picardIter r hr L z s φ n) τ‖ ≤
              C₁ * (M * (τ - s)) ^ n / (n.factorial : ℝ) := by
          rw [← historySlice_sub hτ1 hτ0]
          have hτs : 0 ≤ τ - s := sub_nonneg.mpr hτ.1
          refine norm_historySlice_le (by positivity) (hτ1.sub hτ0) fun u hu ↦ ?_
          have hu_mem : u ∈ Set.Icc (s - r) b :=
            ⟨by linarith [hu.1, hτ.1], by linarith [hu.2, hτ.2, ht.2]⟩
          have hiu := ih u hu_mem
          split_ifs at hiu with hus
          · exact le_trans hiu (by positivity)
          · have hus' : s ≤ u := (not_le.mp hus).le
            have hus0 : 0 ≤ u - s := sub_nonneg.mpr hus'
            refine le_trans hiu ?_
            have hle : M * (u - s) ≤ M * (τ - s) := by
              nlinarith [hu.2, hM_nonneg]
            have hpow : (M * (u - s)) ^ n ≤ (M * (τ - s)) ^ n :=
              pow_le_pow_left₀ (by positivity) hle n
            gcongr
        have hLM : ‖L τ‖ ≤ M := norm_le_normBoundL hL ⟨hτ.1, le_trans hτ.2 ht.2⟩
        calc ‖L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ -
                historySlice r (picardIter r hr L z s φ n) τ)‖
            ≤ ‖L τ‖ * ‖historySlice r (picardIter r hr L z s φ (n + 1)) τ -
                historySlice r (picardIter r hr L z s φ n) τ‖ := (L τ).le_opNorm _
          _ ≤ M * (C₁ * (M * (τ - s)) ^ n / (n.factorial : ℝ)) := by
              gcongr
          _ = (C₁ * M ^ (n + 1) / (n.factorial : ℝ)) * (τ - s) ^ n := by
              rw [mul_pow, pow_succ]
              ring
      have hint_lhs : IntervalIntegrable
          (fun τ ↦ ‖L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ -
            historySlice r (picardIter r hr L z s φ n) τ)‖) volume s t := by
        have hc_sub : ContinuousOn
            (fun τ ↦ L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ -
              historySlice r (picardIter r hr L z s φ n) τ)) (Set.Icc s t) :=
          (hL.mono Set.Icc_subset_Ici_self).clm_apply
            (((historySlice_continuousOn h1c le_rfl).sub
              (historySlice_continuousOn h0c le_rfl)).mono Set.Icc_subset_Ici_self)
        exact (Set.uIcc_of_le hst ▸ hc_sub.norm).intervalIntegrable
      have hint_rhs : IntervalIntegrable
          (fun τ ↦ (C₁ * M ^ (n + 1) / (n.factorial : ℝ)) * (τ - s) ^ n) volume s t :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow n)).intervalIntegrable
          s t)
      have hnorm_int :
          ‖∫ τ in s..t, L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ -
              historySlice r (picardIter r hr L z s φ n) τ)‖ ≤
            ∫ τ in s..t, ‖L τ (historySlice r (picardIter r hr L z s φ (n + 1)) τ -
              historySlice r (picardIter r hr L z s φ n) τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hst
      have hmono := intervalIntegral.integral_mono_on hst hint_lhs hint_rhs hslice_bound
      have heval : ∫ τ in s..t, (C₁ * M ^ (n + 1) / (n.factorial : ℝ)) * (τ - s) ^ n =
          C₁ * (M * (t - s)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul, integral_sub_left_pow s t n,
          Nat.factorial_succ, Nat.cast_mul, mul_pow]
        ring
      exact le_trans hnorm_int (hmono.trans_eq heval)

private lemma uniformCauchySeqOn_picardIter {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r s b : ℝ} (hr : 0 ≤ r) (hsb : s ≤ b)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    UniformCauchySeqOn (picardIter r hr L z s φ) atTop (Set.Icc (s - r) b) := by
  let M := normBoundL L s b
  let C₁ := sSup ((fun t ↦ ‖picardIter r hr L z s φ 1 t -
    picardIter r hr L z s φ 0 t‖) '' Set.Icc s b)
  obtain ⟨hC1_nonneg, hbound⟩ := picardIter_diff_le hr hsb hL hz φ
  let u : ℕ → ℝ := fun n ↦ C₁ * (M * (b - s)) ^ n / (n.factorial : ℝ)
  have hu_step : ∀ n : ℕ, ∀ t ∈ Set.Icc (s - r) b,
      dist (picardIter r hr L z s φ n t) (picardIter r hr L z s φ (n + 1) t) ≤ u n := by
    intro n t ht
    rw [dist_comm, dist_eq_norm]
    refine le_trans (hbound n t ht) ?_
    split_ifs with hts
    · have : 0 ≤ u n := by
        dsimp [u]
        have hM := normBoundL_nonneg L s b
        have hbs : 0 ≤ b - s := sub_nonneg.mpr hsb
        positivity
      exact this
    · dsimp [u]
      have hM := normBoundL_nonneg L s b
      have hst : 0 ≤ t - s := sub_nonneg.mpr (not_le.mp hts).le
      have hle : M * (t - s) ≤ M * (b - s) := by nlinarith [ht.2]
      have hpow : (M * (t - s)) ^ n ≤ (M * (b - s)) ^ n := pow_le_pow_left₀ (by positivity) hle n
      gcongr
  have hu_sum : Summable u := by
    have hs := (Real.summable_pow_div_factorial (M * (b - s))).mul_left C₁
    convert hs using 1
    ext n
    simp [u, mul_div_assoc]
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_sum.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
  have hrange : ∀ p q : ℕ, p ≤ q →
      dist (picardIter r hr L z s φ p t) (picardIter r hr L z s φ q t) ≤
        ∑ i ∈ Finset.Ico p q, u i := by
    intro p q hpq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
    clear hpq
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      refine le_trans (dist_triangle _ _ _) (add_le_add ih (hu_step (p + k) t ht))
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  refine lt_of_le_of_lt (hrange m n hmn) ?_
  have hsum_eq : ∑ i ∈ Finset.Ico m n, u i =
      ∑ i ∈ Finset.range n, u i - ∑ i ∈ Finset.range m, u i := by
    rw [← Finset.sum_range_add_sum_Ico u hmn]
    ring
  rw [hsum_eq]
  have hdist := hN n hn m hm
  rw [Real.dist_eq] at hdist
  exact lt_of_le_of_lt (le_abs_self _) hdist

/-- Global solution of the nonhomogeneous linear delay differential equation
$x'(t) = L(t) x_t + z(t)$ on $[s, \infty)$ with initial history $x_s = \phi \in C([-r, 0], E)$. -/
def nonhomDelaySol {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (z : ℝ → E) (s : ℝ)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) (t : ℝ) : E := by
  classical
  exact if hr : 0 ≤ r then
    if hlim : ∃ y : E, Tendsto (fun n ↦ picardIter r hr L z s φ n t) atTop (𝓝 y) then
      Classical.choose hlim
    else 0
  else 0

private lemma nonhomDelaySol_tendsto {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r s : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) {t : ℝ} (ht : s - r ≤ t) :
    Tendsto (fun n ↦ picardIter r hr L z s φ n t) atTop (𝓝 (nonhomDelaySol r L z s φ t)) := by
  classical
  let b := max s t
  have hsb : s ≤ b := le_max_left _ _
  have hcauchy : CauchySeq (fun n ↦ picardIter r hr L z s φ n t) :=
    (uniformCauchySeqOn_picardIter hr hsb hL hz φ).cauchySeq ⟨ht, le_max_right _ _⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hex : ∃ w : E, Tendsto (fun n ↦ picardIter r hr L z s φ n t) atTop (𝓝 w) := ⟨y, hy⟩
  have heq : nonhomDelaySol r L z s φ t = Classical.choose hex := by
    simp [nonhomDelaySol, dite_eq_left hr, dite_eq_left hex]
  rw [heq]
  exact Classical.choose_spec hex

/-- Existence and characterizing properties of `ODE.nonhomDelaySol`: for any $r \ge 0$, continuous
$L, z$ on $[s, \infty)$, and $\phi \in C([-r, 0], E)$, `nonhomDelaySol r L z s φ` solves
$x'(t) = L(t) x_t + z(t)$ on $[s, \infty)$ with initial history $x_s = \phi$. -/
theorem nonhomDelaySol_spec {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r s : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    IsNonhomDelaySolOn r L z s (nonhomDelaySol r L z s φ) ∧
      historySlice r (nonhomDelaySol r L z s φ) s = φ := by
  let x := nonhomDelaySol r L z s φ
  have hunif : ∀ {b : ℝ}, s ≤ b →
      TendstoUniformlyOn (picardIter r hr L z s φ) x atTop (Set.Icc (s - r) b) := by
    intro b hsb
    exact (uniformCauchySeqOn_picardIter hr hsb hL hz φ).tendstoUniformlyOn_of_tendsto
      fun t ht ↦ nonhomDelaySol_tendsto hr hL hz φ ht.1
  have hx_contOn_Icc : ∀ {b : ℝ}, s ≤ b → ContinuousOn x (Set.Icc (s - r) b) := fun hsb ↦
    (hunif hsb).continuousOn (Eventually.of_forall
      (fun n ↦ (picardIter_continuousOn r hr hL hz φ n).mono Set.Icc_subset_Ici_self)).frequently
  have hx_cont : ContinuousOn x (Set.Ici (s - r)) := by
    intro t ht
    let b := max s t + 1
    have hsb : s ≤ b := by dsimp [b]; linarith [le_max_left s t]
    have hmem : t ∈ Set.Iio b := Set.mem_Iio.mpr (by dsimp [b]; linarith [le_max_right s t])
    have hc := (hx_contOn_Icc hsb).continuousWithinAt ⟨ht, hmem.le⟩
    have hnhds : Set.Icc (s - r) b ∈ 𝓝[Set.Ici (s - r)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio b, Iio_mem_nhds hmem, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2, hu1.le⟩⟩
    exact hc.mono_of_mem_nhdsWithin hnhds
  have hinit_eq : ∀ {t : ℝ} (ht : t ∈ Set.Icc (s - r) s),
      x t = φ ⟨t - s, by linarith [ht.1], by linarith [ht.2]⟩ := by
    intro t ht
    have h1 := nonhomDelaySol_tendsto hr hL hz φ ht.1
    have h2 : (fun n ↦ picardIter r hr L z s φ n t) =
        fun _ ↦ φ ⟨t - s, by linarith [ht.1], by linarith [ht.2]⟩ := by
      ext n
      rw [picardIter_eq_init hr L z φ ht.2 n, initExt_eq_of_mem hr φ ht]
    rw [h2] at h1
    exact (tendsto_const_nhds_iff.mp h1).symm
  have hslice_s : historySlice r x s = φ := by
    ext θ
    rw [historySlice_apply (hx_cont.mono Set.Icc_subset_Ici_self)]
    have hmem : s + θ ∈ Set.Icc (s - r) s :=
      ⟨by linarith [θ.property.1], by linarith [θ.property.2]⟩
    simpa using hinit_eq hmem
  have hint_eq : ∀ {t : ℝ}, s ≤ t →
      x t = φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
        ∫ τ in s..t, (L τ (historySlice r x τ) + z τ) := by
    intro t hst
    have hlim_lhs := nonhomDelaySol_tendsto hr hL hz φ (by linarith)
    have hint_f : ContinuousOn (fun τ ↦ L τ (historySlice r x τ) + z τ) (Set.Ici s) :=
      (hL.clm_apply (historySlice_continuousOn hx_cont le_rfl)).add hz
    have hlim_rhs : Tendsto (fun n ↦ φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
        ∫ τ in s..t, (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ))
        atTop (𝓝 (φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
          ∫ τ in s..t, (L τ (historySlice r x τ) + z τ))) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M := normBoundL L s t
      have hM := normBoundL_nonneg L s t
      let denom := (M + 1) * (t - s + 1)
      have hdenom_pos : 0 < denom := by positivity
      have hunif_b :=
        Metric.tendstoUniformlyOn_iff.mp (hunif hst) (ε / denom) (div_pos hε hdenom_pos)
      rw [Filter.eventually_atTop] at hunif_b
      rcases hunif_b with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have h1c := picardIter_continuousOn r hr hL hz φ n
      have hi_n : IntervalIntegrable
          (fun τ ↦ L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ) volume s t :=
        (Set.uIcc_of_le hst ▸
          ((hL.mono Set.Icc_subset_Ici_self).clm_apply
            ((historySlice_continuousOn h1c le_rfl).mono Set.Icc_subset_Ici_self)).add
            (hz.mono Set.Icc_subset_Ici_self)).intervalIntegrable
      have hi_x : IntervalIntegrable (fun τ ↦ L τ (historySlice r x τ) + z τ) volume s t :=
        (Set.uIcc_of_le hst ▸ hint_f.mono Set.Icc_subset_Ici_self).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi_n hi_x]
      have hsub_le : ∀ τ ∈ Set.uIoc s t,
          ‖(L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ) -
              (L τ (historySlice r x τ) + z τ)‖ ≤ M * (ε / denom) := by
        intro τ hτ
        rw [Set.uIoc_of_le hst] at hτ
        have hτ_Icc : τ ∈ Set.Icc s t := ⟨hτ.1.le, hτ.2⟩
        have h1τ : ContinuousOn (picardIter r hr L z s φ n) (Set.Icc (τ - r) τ) :=
          h1c.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith [hτ_Icc.1])))
        have hxτ : ContinuousOn x (Set.Icc (τ - r) τ) :=
          hx_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr (by linarith [hτ_Icc.1])))
        have heq_sub :
            (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ) -
              (L τ (historySlice r x τ) + z τ) =
              L τ (historySlice r (picardIter r hr L z s φ n - x) τ) := by
          rw [historySlice_sub h1τ hxτ, map_sub]
          abel
        rw [heq_sub]
        have hsl : ‖historySlice r (picardIter r hr L z s φ n - x) τ‖ ≤ ε / denom := by
          refine norm_historySlice_le (div_pos hε hdenom_pos).le (h1τ.sub hxτ) fun u hu ↦ ?_
          have hum : u ∈ Set.Icc (s - r) t :=
            ⟨by linarith [hu.1, hτ_Icc.1], by linarith [hu.2, hτ_Icc.2]⟩
          rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
          exact (hN n hn u hum).le
        exact le_trans ((L τ).le_opNorm _)
          (mul_le_mul (norm_le_normBoundL hL hτ_Icc) hsl (norm_nonneg _) hM)
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hsub_le
      rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm_int
      refine lt_of_le_of_lt hnorm_int ?_
      have hlt : M * (ε / denom) * (t - s) < (M + 1) * (t - s + 1) * (ε / denom) := by
        have h1 : M * (t - s) < (M + 1) * (t - s + 1) := by nlinarith
        have h2 := mul_lt_mul_of_pos_right h1 (div_pos hε hdenom_pos)
        linarith
      simpa [denom, mul_div_cancel₀ _ hdenom_pos.ne'] using hlt
    have heq_seq : (fun n ↦ picardIter r hr L z s φ (n + 1) t) =
        fun n ↦ φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
          ∫ τ in s..t, (L τ (historySlice r (picardIter r hr L z s φ n) τ) + z τ) := by
      ext n
      exact picardIter_succ_eq_of_le hr L z φ hst n
    have hlim_lhs' : Tendsto (fun n ↦ picardIter r hr L z s φ (n + 1) t) atTop (𝓝 (x t)) :=
      hlim_lhs.comp (tendsto_add_atTop_nat 1)
    rw [heq_seq] at hlim_lhs'
    exact tendsto_nhds_unique hlim_lhs' hlim_rhs
  refine ⟨⟨hx_cont, fun t ht ↦ ?_⟩, hslice_s⟩
  have hf_cont : ContinuousOn (fun τ ↦ L τ (historySlice r x τ) + z τ) (Set.Ici s) :=
    (hL.clm_apply (historySlice_continuousOn hx_cont le_rfl)).add hz
  have hd := (integral_hasDerivWithinAt_Ici ht hf_cont).const_add
    (φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩)
  have hev : x =ᶠ[𝓝[Set.Ici s] t]
      fun u ↦ φ ⟨0, neg_nonpos.mpr hr, le_rfl⟩ +
        ∫ τ in s..u, (L τ (historySlice r x τ) + z τ) :=
    eventually_nhdsWithin_of_forall fun u hu ↦ hint_eq hu
  exact hd.congr_of_eventuallyEq hev (hint_eq ht)

/-- Uniqueness identification: any solution of $x'(t) = L(t) x_t + z(t)$ on $[s, \infty)$ with
initial history $x_s = \phi$ agrees with `nonhomDelaySol r L z s φ` on $[s - r, \infty)$. -/
theorem eqOn_nonhomDelaySol_of_isNonhomDelaySolOn {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {r s : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z x : ℝ → E}
    (hL : ContinuousOn L (Set.Ici s)) (hz : ContinuousOn z (Set.Ici s))
    (hx : IsNonhomDelaySolOn r L z s x) {φ : C(Set.Icc (-r) (0 : ℝ), E)}
    (hinit : historySlice r x s = φ) :
    EqOn x (nonhomDelaySol r L z s φ) (Set.Ici (s - r)) :=
  eqOn_of_isNonhomDelaySolOn hr hL hx (nonhomDelaySol_spec hr hL hz φ).1
    (hinit.trans (nonhomDelaySol_spec hr hL hz φ).2.symm)

/-- Homogeneous solution $x(s, \phi)$ of $x'(t) = L(t) x_t$ on $[s, \infty)$ with initial history
$x_s = \phi$. -/
def homDelaySol {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (s : ℝ)
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) : ℝ → E :=
  nonhomDelaySol r L 0 s φ

theorem homDelaySol_spec {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r s : ℝ} (hr : 0 ≤ r) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici s)) (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    IsHomDelaySolOn r L s (homDelaySol r L s φ) ∧
      historySlice r (homDelaySol r L s φ) s = φ :=
  nonhomDelaySol_spec hr hL continuous_zero.continuousOn φ

lemma homDelaySol_add_eqOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r s : ℝ} (hr : 0 ≤ r) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici s)) (φ₁ φ₂ : C(Set.Icc (-r) (0 : ℝ), E)) :
    EqOn (homDelaySol r L s (φ₁ + φ₂)) (homDelaySol r L s φ₁ + homDelaySol r L s φ₂)
      (Set.Ici (s - r)) := by
  have h1 := homDelaySol_spec hr hL φ₁
  have h2 := homDelaySol_spec hr hL φ₂
  have h12 := homDelaySol_spec hr hL (φ₁ + φ₂)
  refine eqOn_of_isNonhomDelaySolOn hr hL h12.1 (h1.1.add h2.1) ?_
  rw [h12.2, historySlice_add (h1.1.1.mono Set.Icc_subset_Ici_self)
    (h2.1.1.mono Set.Icc_subset_Ici_self), h1.2, h2.2]

lemma homDelaySol_smul_eqOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r s : ℝ} (hr : 0 ≤ r) {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici s)) (c : ℝ) (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    EqOn (homDelaySol r L s (c • φ)) (c • homDelaySol r L s φ) (Set.Ici (s - r)) := by
  have h1 := homDelaySol_spec hr hL φ
  have h2 := homDelaySol_spec hr hL (c • φ)
  refine eqOn_of_isNonhomDelaySolOn hr hL h2.1 (h1.1.smul c) ?_
  rw [h2.2, historySlice_smul c (h1.1.1.mono Set.Icc_subset_Ici_self), h1.2]

end PicardExistence

/-! ### 2. Solution Evolution Family and Exponential Bounds -/

section EvolutionFamily

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Solution operator $T(t, s) : C([-r, 0], E) \to_L C([-r, 0], E)$ sending an initial history
$\phi = x_s$ to the time-$t$ history segment $x_t$ of the homogeneous solution of
$x'(t) = L(t) x_t$ for $0 \le r$, $s \le t$, and $L$ continuous on $[s, \infty)$ (and $0$
otherwise). -/
def delayEvolOp (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (t s : ℝ) :
    C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) := by
  classical
  exact if h : 0 ≤ r ∧ s ≤ t ∧ ContinuousOn L (Set.Ici s) then
    LinearMap.mkContinuous
      { toFun := fun φ ↦ historySlice r (homDelaySol r L s φ) t
        map_add' := fun φ₁ φ₂ ↦ by
          have heq := homDelaySol_add_eqOn h.1 h.2.2 φ₁ φ₂
          have h1 := (homDelaySol_spec h.1 h.2.2 φ₁).1
          have h2 := (homDelaySol_spec h.1 h.2.2 φ₂).1
          have h1c : ContinuousOn (homDelaySol r L s φ₁) (Set.Icc (t - r) t) :=
            h1.1.mono (Set.Icc_subset_Ici_self.trans
              (Set.Ici_subset_Ici.mpr (by linarith [h.2.1])))
          have h2c : ContinuousOn (homDelaySol r L s φ₂) (Set.Icc (t - r) t) :=
            h2.1.mono (Set.Icc_subset_Ici_self.trans
              (Set.Ici_subset_Ici.mpr (by linarith [h.2.1])))
          rw [← historySlice_add h1c h2c]
          exact historySlice_congr fun τ hτ ↦ heq (Set.mem_Ici.mpr (by linarith [hτ.1, h.2.1]))
        map_smul' := fun c φ ↦ by
          have heq := homDelaySol_smul_eqOn h.1 h.2.2 c φ
          have h1 := (homDelaySol_spec h.1 h.2.2 φ).1
          have h1c : ContinuousOn (homDelaySol r L s φ) (Set.Icc (t - r) t) :=
            h1.1.mono (Set.Icc_subset_Ici_self.trans
              (Set.Ici_subset_Ici.mpr (by linarith [h.2.1])))
          rw [RingHom.id_apply, ← historySlice_smul c h1c]
          exact historySlice_congr fun τ hτ ↦ heq (Set.mem_Ici.mpr (by linarith [hτ.1, h.2.1])) }
      (Real.exp (normBoundL L s t * (t - s)))
      fun φ ↦ by
        have hspec := homDelaySol_spec h.1 h.2.2 φ
        have hgron := norm_historySlice_le_of_isNonhomDelaySolOn h.1 h.2.1 h.2.2
          continuous_zero.continuousOn hspec.1 (normBoundL_nonneg L s t)
          (fun τ hτ ↦ norm_le_normBoundL h.2.2 hτ) t ⟨h.2.1, le_rfl⟩
        simp only [hspec.2, Pi.zero_apply, norm_zero, intervalIntegral.integral_zero,
          add_zero] at hgron
        exact le_trans hgron (le_of_eq (mul_comm _ _))
  else 0

lemma delayEvolOp_apply {r t s : ℝ} (hr : 0 ≤ r) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    delayEvolOp r L t s φ = historySlice r (homDelaySol r L s φ) t := by
  classical
  have h : 0 ≤ r ∧ s ≤ t ∧ ContinuousOn L (Set.Ici s) := ⟨hr, hst, hL⟩
  unfold delayEvolOp
  rw [dite_eq_left h]
  rfl

lemma delayEvolOp_apply_of_isHomDelaySolOn {r t s : ℝ} (hr : 0 ≤ r) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s))
    {x : ℝ → E} (hx : IsHomDelaySolOn r L s x) :
    delayEvolOp r L t s (historySlice r x s) = historySlice r x t := by
  rw [delayEvolOp_apply hr hst hL]
  have heq := eqOn_nonhomDelaySol_of_isNonhomDelaySolOn hr hL continuous_zero.continuousOn hx rfl
  exact historySlice_congr fun τ hτ ↦ (heq (Set.mem_Ici.mpr (by linarith [hτ.1, hst]))).symm

@[simp]
lemma delayEvolOp_self {r s : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s)) :
    delayEvolOp r L s s = ContinuousLinearMap.id ℝ C(Set.Icc (-r) (0 : ℝ), E) := by
  ext1 φ
  rw [delayEvolOp_apply hr le_rfl hL, (homDelaySol_spec hr hL φ).2]
  rfl

theorem delayEvolOp_comp {r s₁ s₂ t : ℝ} (hr : 0 ≤ r) (hs₁₂ : s₁ ≤ s₂) (hs₂t : s₂ ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s₁)) :
    (delayEvolOp r L t s₂).comp (delayEvolOp r L s₂ s₁) = delayEvolOp r L t s₁ := by
  have hL₂ : ContinuousOn L (Set.Ici s₂) := hL.mono (Set.Ici_subset_Ici.mpr hs₁₂)
  ext1 φ
  rw [ContinuousLinearMap.comp_apply, delayEvolOp_apply hr hs₁₂ hL,
    delayEvolOp_apply hr (le_trans hs₁₂ hs₂t) hL]
  have hsol : IsHomDelaySolOn r L s₂ (homDelaySol r L s₁ φ) :=
    (homDelaySol_spec hr hL φ).1.mono hs₁₂
  exact delayEvolOp_apply_of_isHomDelaySolOn hr hs₂t hL₂ hsol

theorem delayEvolOp_continuousOn {r s : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s))
    (φ : C(Set.Icc (-r) (0 : ℝ), E)) :
    ContinuousOn (fun t ↦ delayEvolOp r L t s φ) (Set.Ici s) := by
  have hc : ContinuousOn (fun t ↦ historySlice r (homDelaySol r L s φ) t) (Set.Ici s) :=
    historySlice_continuousOn (homDelaySol_spec hr hL φ).1.1 le_rfl
  exact hc.congr fun t ht ↦ delayEvolOp_apply hr ht hL φ

/-- The solution operators `delayEvolOp r L` form a continuous-time half-line evolution family
(`Dynamics.IsHalfLineEvolutionFamily`) on $[0, \infty)$. -/
theorem isHalfLineEvolutionFamily_delayEvolOp {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0)) :
    Dynamics.IsHalfLineEvolutionFamily (delayEvolOp r L) := by
  refine ⟨fun t ht ↦ delayEvolOp_self hr (hL.mono (Set.Ici_subset_Ici.mpr ht)), ?_, ?_⟩
  · intro t _ s _ u hu hus hst
    exact delayEvolOp_comp hr hus hst (hL.mono (Set.Ici_subset_Ici.mpr hu))
  · intro s hs φ
    refine (delayEvolOp_continuousOn hr (hL.mono (Set.Ici_subset_Ici.mpr hs)) φ).mono ?_
    exact Set.inter_subset_right

/-- Operator-norm exponential growth bound over $[s, t]$ when $\|L(\tau)\| \le M$ on $[s, t]$. -/
theorem norm_delayEvolOp_le_exp {r s t M : ℝ} (hr : 0 ≤ r) (hst : s ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s))
    (hM : 0 ≤ M) (hLM : ∀ τ ∈ Set.Icc s t, ‖L τ‖ ≤ M) :
    ‖delayEvolOp r L t s‖ ≤ Real.exp (M * (t - s)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun φ ↦ ?_
  rw [delayEvolOp_apply hr hst hL]
  have hspec := homDelaySol_spec hr hL φ
  have hgron := norm_historySlice_le_of_isNonhomDelaySolOn hr hst hL continuous_zero.continuousOn
    hspec.1 hM hLM t ⟨hst, le_rfl⟩
  simp only [hspec.2, Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, add_zero] at hgron
  exact le_trans hgron (le_of_eq (mul_comm _ _))

/-- Uniform exponential boundedness of `delayEvolOp r L`: if $\|L(t)\| \le M$ for all $t \ge 0$,
then there exist $K, a > 0$ such that $\|T(t, s)\| \le K e^{a(t - s)}$ for all $t \ge s \ge 0$. -/
theorem exists_exp_bound_delayEvolOp {r M : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici 0))
    (hLM : ∀ t ≥ 0, ‖L t‖ ≤ M) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
      ∀ ⦃t s : ℝ⦄, 0 ≤ s → s ≤ t → ‖delayEvolOp r L t s‖ ≤ K * Real.exp (a * (t - s)) := by
  let a := max M 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1, a, zero_lt_one, ha, fun {t s} hs hst ↦ ?_⟩
  rw [one_mul]
  exact norm_delayEvolOp_le_exp hr hst (hL.mono (Set.Ici_subset_Ici.mpr hs)) ha.le
    fun τ hτ ↦ le_trans (hLM τ (le_trans hs hτ.1)) (le_max_left _ _)

end EvolutionFamily

/-! ### 3. Eventual Compactness ($t \ge s + r$) via Arzelà–Ascoli -/

section EventualCompactness

/-- **Eventual compactness of the delay evolution family** (Hale, *Theory of Functional
Differential Equations*, Section 3.6): when $E$ is finite-dimensional, $r \ge 0$, and $L$ is
continuous on $[s, \infty)$, the solution operator $T(t, s) : C([-r, 0], E) \to_L C([-r, 0], E)$
is compact whenever $t \ge s + r$. -/
theorem isCompactOperator_delayEvolOp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r s t : ℝ} (hr : 0 ≤ r) (hsrt : s + r ≤ t)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : ContinuousOn L (Set.Ici s)) :
    IsCompactOperator (delayEvolOp r L t s) := by
  have hst : s ≤ t := by linarith
  change IsCompactOperator ⇑(delayEvolOp r L t s :
    C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E))
  rw [isCompactOperator_iff_isCompact_closure_image_ball
    (delayEvolOp r L t s : C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E))
    zero_lt_one]
  let M := normBoundL L s t
  have hM : 0 ≤ M := normBoundL_nonneg L s t
  let R : ℝ := Real.exp (M * (t - s))
  let K_lip : ℝ := M * R
  have hR_pos : 0 < R := Real.exp_pos _
  have hK_nonneg : 0 ≤ K_lip := mul_nonneg hM hR_pos.le
  let f : Metric.ball (0 : C(Set.Icc (-r) (0 : ℝ), E)) 1 → C(Set.Icc (-r) (0 : ℝ), E) :=
    fun φ ↦ delayEvolOp r L t s φ.val
  have hrange : range f =
      (delayEvolOp r L t s : C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) ''
        Metric.ball 0 1 := by
    ext ψ
    simp [f]
  rw [← hrange]
  have hbound_x : ∀ (φ : Metric.ball (0 : C(Set.Icc (-r) (0 : ℝ), E)) 1) {τ : ℝ},
      τ ∈ Set.Icc s t →
      ‖homDelaySol r L s φ.val τ‖ ≤ R ∧ ‖historySlice r (homDelaySol r L s φ.val) τ‖ ≤ R := by
    intro φ τ hτ
    have hφ : ‖φ.val‖ < 1 := mem_ball_zero_iff.mp φ.property
    have hspec := homDelaySol_spec hr hL φ.val
    have hgron := norm_historySlice_le_of_isNonhomDelaySolOn hr hst hL continuous_zero.continuousOn
      hspec.1 hM (fun u hu ↦ norm_le_normBoundL hL hu) τ hτ
    simp only [hspec.2, Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, add_zero] at hgron
    have hexp : Real.exp (M * (τ - s)) ≤ R := by
      dsimp [R]
      gcongr
      exact hτ.2
    have hsl : ‖historySlice r (homDelaySol r L s φ.val) τ‖ ≤ R :=
      le_trans hgron (le_trans (mul_le_of_le_one_left (Real.exp_pos _).le hφ.le) hexp)
    have hxτ : ‖homDelaySol r L s φ.val τ‖ ≤ R :=
      le_trans (norm_eval_le_norm_historySlice hr
        (hspec.1.1.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr (by linarith [hτ.1]))))) hsl
    exact ⟨hxτ, hsl⟩
  have hpt : ∀ θ : Set.Icc (-r) (0 : ℝ), ∃ Q : Set E, IsCompact Q ∧ ∀ φ, f φ θ ∈ Q := by
    intro θ
    refine ⟨Metric.closedBall (0 : E) R, isCompact_closedBall 0 R, fun φ ↦ ?_⟩
    dsimp [f]
    rw [delayEvolOp_apply hr hst hL]
    have hspec := homDelaySol_spec hr hL φ.val
    rw [historySlice_apply (hspec.1.1.mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by linarith))))]
    have htθ : t + θ ∈ Set.Icc s t := ⟨by linarith [θ.property.1], by linarith [θ.property.2]⟩
    rw [mem_closedBall_zero_iff]
    exact (hbound_x φ htθ).1
  have hequi : Equicontinuous fun φ ↦ ⇑(f φ) := by
    refine (Metric.uniformEquicontinuous_iff.mpr ?_).equicontinuous
    intro ε hε
    refine ⟨ε / (K_lip + 1), div_pos hε (by positivity), fun θ θ₀ hθ φ ↦ ?_⟩
    dsimp [f]
    rw [delayEvolOp_apply hr hst hL]
    have hspec := homDelaySol_spec hr hL φ.val
    have hxt : ContinuousOn (homDelaySol r L s φ.val) (Set.Icc (t - r) t) :=
      hspec.1.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
    rw [historySlice_apply hxt, historySlice_apply hxt]
    let u := t + θ.val
    let v := t + θ₀.val
    have hu : u ∈ Set.Icc s t := ⟨by linarith [θ.property.1], by linarith [θ.property.2]⟩
    have hv : v ∈ Set.Icc s t := ⟨by linarith [θ₀.property.1], by linarith [θ₀.property.2]⟩
    have hiu := integral_eq_sub_of_isNonhomDelaySolOn hr hu.1 hL continuous_zero.continuousOn
      hspec.1
    have hiv := integral_eq_sub_of_isNonhomDelaySolOn hr hv.1 hL continuous_zero.continuousOn
      hspec.1
    simp only [Pi.zero_apply, add_zero] at hiu hiv
    have hf_cont : ContinuousOn
        (fun τ ↦ L τ (historySlice r (homDelaySol r L s φ.val) τ)) (Set.Ici s) :=
      hL.clm_apply (historySlice_continuousOn hspec.1.1 le_rfl)
    have hint_su : IntervalIntegrable
        (fun τ ↦ L τ (historySlice r (homDelaySol r L s φ.val) τ)) volume s u :=
      (Set.uIcc_of_le hu.1 ▸ hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable
    have hint_sv : IntervalIntegrable
        (fun τ ↦ L τ (historySlice r (homDelaySol r L s φ.val) τ)) volume s v :=
      (Set.uIcc_of_le hv.1 ▸ hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable
    have hdiff_eq : homDelaySol r L s φ.val u - homDelaySol r L s φ.val v =
        ∫ τ in v..u, L τ (historySlice r (homDelaySol r L s φ.val) τ) := by
      have := intervalIntegral.integral_interval_sub_left hint_su hint_sv
      rw [hiu, hiv] at this
      simpa using this
    have hnorm_bound : ∀ τ ∈ Set.uIoc v u,
        ‖L τ (historySlice r (homDelaySol r L s φ.val) τ)‖ ≤ K_lip := by
      intro τ hτ
      have hτ_Icc : τ ∈ Set.Icc s t := by
        rcases Set.mem_uIoc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans hv.1 h1.le, le_trans h2 hu.2⟩
        · exact ⟨le_trans hu.1 h1.le, le_trans h2 hv.2⟩
      exact le_trans ((L τ).le_opNorm _)
        (mul_le_mul (norm_le_normBoundL hL hτ_Icc) (hbound_x φ hτ_Icc).2 (norm_nonneg _) hM)
    rw [dist_eq_norm, hdiff_eq]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bound) ?_
    have hdist_uv : |u - v| = dist θ θ₀ := by
      simp [u, v, Subtype.dist_eq, Real.dist_eq]
    rw [hdist_uv]
    calc K_lip * dist θ θ₀
        ≤ K_lip * (ε / (K_lip + 1)) := mul_le_mul_of_nonneg_left hθ.le hK_nonneg
      _ < (K_lip + 1) * (ε / (K_lip + 1)) := by
          nlinarith [div_pos hε (by positivity : 0 < K_lip + 1)]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt

end EventualCompactness

/-! ### 4. Concrete Infinite-Dimensional Witness -/

section Witness

/-- Concrete infinite-dimensional delay-evolution witness on $C([-1, 0], \mathbb{R})$ for
$x'(t) = -x(t)$: `delayEvolOp 1 L` is a half-line evolution family, $T(1, 0)$ is a nonzero
compact operator, and the trajectory starting at $\phi \equiv 1$ decays as $e^{1 - t}$ for
$t \ge 1$. -/
theorem scalarUnitDelayDecay_witness :
    let E := ℝ
    let r : ℝ := 1
    let L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E :=
      fun _ ↦ {
        toFun := fun φ ↦ -φ ⟨0, by norm_num, le_rfl⟩
        map_add' := fun φ ψ ↦ by simp [add_comm]
        map_smul' := fun c φ ↦ by simp
        cont := continuous_neg.comp (continuous_eval_const _) }
    Dynamics.IsHalfLineEvolutionFamily (delayEvolOp r L) ∧
      IsCompactOperator (delayEvolOp r L 1 0) ∧
      delayEvolOp r L 1 0 ≠ 0 ∧
      ∀ t ≥ 1,
        ‖delayEvolOp r L t 0 (ContinuousMap.const _ 1)‖ ≤ Real.exp 1 * Real.exp (-t) := by
  intro E r L
  have hL : ContinuousOn L (Set.Ici 0) := continuous_const.continuousOn
  have hfam : Dynamics.IsHalfLineEvolutionFamily (delayEvolOp r L) :=
    isHalfLineEvolutionFamily_delayEvolOp zero_le_one hL
  have hcomp : IsCompactOperator (delayEvolOp r L 1 0) :=
    isCompactOperator_delayEvolOp zero_le_one (by norm_num) hL
  let x₀ : ℝ → ℝ := fun t ↦ Real.exp (-max t 0)
  have hx₀_cont : Continuous x₀ :=
    Real.continuous_exp.comp (continuous_neg.comp (continuous_id.max continuous_const))
  have hx₀_sol : IsHomDelaySolOn r L 0 x₀ := by
    refine ⟨hx₀_cont.continuousOn, fun t ht ↦ ?_⟩
    have hxt : historySlice r x₀ t ⟨0, by norm_num, le_rfl⟩ = Real.exp (-t) := by
      rw [historySlice_apply hx₀_cont.continuousOn]
      simp [x₀, max_eq_left ht]
    have hLval : L t (historySlice r x₀ t) + (0 : ℝ → ℝ) t = -Real.exp (-t) := by
      change -historySlice r x₀ t ⟨0, by norm_num, le_rfl⟩ + 0 = -Real.exp (-t)
      rw [hxt, add_zero]
    rw [hLval]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Set.Ici 0) t := by
      have h1 : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u))
          (Real.exp (-t) * (-1)) (Set.Ici 0) t :=
        ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
      simpa using h1
    have hev : x₀ =ᶠ[𝓝[Set.Ici 0] t] fun u : ℝ ↦ Real.exp (-u) :=
      eventually_nhdsWithin_of_forall fun u hu ↦ by simp [x₀, max_eq_left hu]
    exact hd.congr_of_eventuallyEq hev (by simp [x₀, max_eq_left ht])
  have hinit : historySlice r x₀ 0 = ContinuousMap.const _ 1 := by
    ext θ
    rw [historySlice_apply hx₀_cont.continuousOn, ContinuousMap.const_apply]
    simp [x₀, max_eq_right θ.property.2]
  have hT : ∀ t ≥ 0, delayEvolOp r L t 0 (ContinuousMap.const _ 1) = historySlice r x₀ t := by
    intro t ht
    rw [← hinit]
    exact delayEvolOp_apply_of_isHomDelaySolOn zero_le_one ht hL hx₀_sol
  have hne : delayEvolOp r L 1 0 ≠ 0 := by
    intro h0
    have hval := congrArg (fun T ↦ T (ContinuousMap.const _ 1) ⟨0, by norm_num, le_rfl⟩) h0
    rw [hT 1 zero_le_one, historySlice_apply hx₀_cont.continuousOn] at hval
    simp only [zero_apply, add_zero, x₀, max_eq_left zero_le_one] at hval
    exact (Real.exp_pos (-1)).ne' hval
  refine ⟨hfam, hcomp, hne, fun t ht ↦ ?_⟩
  rw [hT t (le_trans zero_le_one ht)]
  refine norm_historySlice_le (by positivity) hx₀_cont.continuousOn fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [max_eq_left hτ0]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith [hτ.1]

end Witness

end ODE

end
