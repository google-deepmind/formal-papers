/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Compactness.Compact

/-!
# The Planar Nonlinear Hyperbolic Goursat Problem: Predicate, Uniqueness, and Planar Calculus

This module establishes the solution predicate, Bielecki-norm uniqueness on rectangles, and
Banach-space-valued planar integral calculus helpers for the planar nonlinear hyperbolic Goursat
(Darboux) problem:
$$
  \partial_l \partial_r u(r, l) =
    H\bigl((r, l), u(r, l), \partial_r u(r, l), \partial_l u(r, l)\bigr).
$$

## Main declarations

* `TauCeti.PDE.IsNonlinearGoursatSolOn`: predicate asserting `ContDiffOn ℝ 2 u U` and pointwise PDE
  `partialSnd (partialFst u) p = H p (u p) (partialFst u p) (partialSnd u p)` on `U`, with
  `isNonlinearGoursatSolOn_def`, `@[simp, grind =] isNonlinearGoursatSolOn_iff`, `.mono`,
  `.congrOn`, and `.glue`.
* `TauCeti.PDE.eqOn_of_isNonlinearGoursatSolOn_rect`,
  `TauCeti.PDE.eqOn_of_isNonlinearGoursatSolOn_rect_base`: Bielecki-norm uniqueness of nonlinear
  Goursat solutions on a rectangle `[a, b] ×ˢ [c, d] ⊆ U` (`a < b`, `c < d`) under a Lipschitz
  bound on `H`.
* `TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach`,
  `TauCeti.PDE.continuousOn_verticalIntegral_rect_banach`,
  `TauCeti.PDE.continuousOn_horizontalIntegral_rect_banach`,
  `TauCeti.PDE.intervalIntegral_swap_of_continuousOn_banach`,
  `TauCeti.PDE.hasDerivAt_verticalIntegral_snd_banach`,
  `TauCeti.PDE.hasDerivAt_horizontalIntegral_fst_banach`: Banach-space planar calculus bridges.

## References

* Yongchun Bi, Jun Zheng, Guchuan Zhu, *Input-to-State Stabilization of 1-D Parabolic PDEs under
  Output Feedback Control*, arXiv:2406.11264 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `u : ℝ × ℝ → E` is a classical (`C^2`) solution of the planar nonlinear hyperbolic
Goursat equation `∂_l ∂_r u = H p u (∂_r u) (∂_l u)` on a planar domain `U ⊆ ℝ × ℝ` if `u` is
`C^2` on `U` and satisfies the PDE pointwise at every `p ∈ U`. -/
def IsNonlinearGoursatSolOn (H : ℝ × ℝ → E → E → E → E) (u : ℝ × ℝ → E)
    (U : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 u U ∧
    ∀ p ∈ U, partialSnd (partialFst u) p = H p (u p) (partialFst u p) (partialSnd u p)

/-- Definitional unfolding of `IsNonlinearGoursatSolOn`. -/
theorem isNonlinearGoursatSolOn_def (H : ℝ × ℝ → E → E → E → E) (u : ℝ × ℝ → E)
    (U : Set (ℝ × ℝ)) :
    IsNonlinearGoursatSolOn H u U =
      (ContDiffOn ℝ 2 u U ∧
        ∀ p ∈ U, partialSnd (partialFst u) p = H p (u p) (partialFst u p) (partialSnd u p)) :=
  rfl

/-- Characterization of `IsNonlinearGoursatSolOn`. -/
@[simp, grind =]
theorem isNonlinearGoursatSolOn_iff {H : ℝ × ℝ → E → E → E → E} {u : ℝ × ℝ → E}
    {U : Set (ℝ × ℝ)} :
    IsNonlinearGoursatSolOn H u U ↔
      ContDiffOn ℝ 2 u U ∧
        ∀ p ∈ U, partialSnd (partialFst u) p = H p (u p) (partialFst u p) (partialSnd u p) :=
  Iff.rfl

/-- Domain monotonicity for solutions of the planar nonlinear Goursat equation. -/
theorem IsNonlinearGoursatSolOn.mono {H : ℝ × ℝ → E → E → E → E} {u : ℝ × ℝ → E}
    {U V : Set (ℝ × ℝ)} (hu : IsNonlinearGoursatSolOn H u V) (hUV : U ⊆ V) :
    IsNonlinearGoursatSolOn H u U :=
  ⟨hu.1.mono hUV, fun p hp ↦ hu.2 p (hUV hp)⟩

/-- Agreement on an open set `U` preserves `IsNonlinearGoursatSolOn`. -/
theorem IsNonlinearGoursatSolOn.congrOn {H : ℝ × ℝ → E → E → E → E} {u₁ u₂ : ℝ × ℝ → E}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu₁ : IsNonlinearGoursatSolOn H u₁ U)
    (heq : EqOn u₁ u₂ U) :
    IsNonlinearGoursatSolOn H u₂ U := by
  have hfst : EqOn (partialFst u₁) (partialFst u₂) U :=
    fun p hp ↦ partialFst_congrOn hU hp heq
  have hsnd : EqOn (partialSnd u₁) (partialSnd u₂) U :=
    fun p hp ↦ partialSnd_congrOn hU hp heq
  refine ⟨hu₁.1.congr heq.symm, fun p hp ↦ ?_⟩
  rw [← partialSnd_congrOn hU hp hfst, ← heq hp, ← hfst hp, ← hsnd hp]
  exact hu₁.2 p hp

/-- Gluing two nonlinear Goursat solutions on open sets `U₁, U₂` that agree on `U₁ ∩ U₂` into a
solution on `U₁ ∪ U₂` via `if p ∈ U₁ then u₁ p else u₂ p`. -/
theorem IsNonlinearGoursatSolOn.glue {H : ℝ × ℝ → E → E → E → E} {u₁ u₂ : ℝ × ℝ → E}
    {U₁ U₂ : Set (ℝ × ℝ)} [DecidablePred (· ∈ U₁)] (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hu₁ : IsNonlinearGoursatSolOn H u₁ U₁) (hu₂ : IsNonlinearGoursatSolOn H u₂ U₂)
    (hinter : EqOn u₁ u₂ (U₁ ∩ U₂)) :
    IsNonlinearGoursatSolOn H (fun p ↦ if p ∈ U₁ then u₁ p else u₂ p) (U₁ ∪ U₂) := by
  let u : ℝ × ℝ → E := fun p ↦ if p ∈ U₁ then u₁ p else u₂ p
  have heq₁ : EqOn u₁ u U₁ := fun p hp ↦ by simp [u, hp]
  have heq₂ : EqOn u₂ u U₂ := fun p hp ↦ by
    by_cases hp1 : p ∈ U₁
    · simp [u, hp1, hinter ⟨hp1, hp⟩]
    · simp [u, hp1]
  have hsol₁ : IsNonlinearGoursatSolOn H u U₁ := hu₁.congrOn hU₁ heq₁
  have hsol₂ : IsNonlinearGoursatSolOn H u U₂ := hu₂.congrOn hU₂ heq₂
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases hp with hp1 | hp2
    · exact ((hsol₁.1.contDiffAt (hU₁.mem_nhds hp1)).contDiffWithinAt)
    · exact ((hsol₂.1.contDiffAt (hU₂.mem_nhds hp2)).contDiffWithinAt)
  · rcases hp with hp1 | hp2
    · exact hsol₁.2 p hp1
    · exact hsol₂.2 p hp2

end Predicate

/-! ### 2. Bielecki-Norm Uniqueness for Nonlinear Goursat Solutions -/

section Uniqueness

private lemma bielecki_integral_bound {f : ℝ × ℝ → ℝ} {a b c d L lam : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hlam : 0 < lam)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (h0 : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 ≤ f p)
    (hle : ∀ p ∈ Icc a b ×ˢ Icc c d,
      f p ≤ L * ((∫ s in c..p.2, f (p.1, s)) + (∫ t in a..p.1, f (t, p.2)) +
        ∫ s in c..p.2, ∫ t in a..p.1, f (t, s)))
    (hL : 0 ≤ L) (hsmall : L * (2 / lam + 1 / lam ^ 2) < 1) :
    ∀ p ∈ Icc a b ×ˢ Icc c d, f p = 0 := by
  let R := Icc a b ×ˢ Icc c d
  let w : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam * (p.1 - a + (p.2 - c))) * f p
  have hw_cont : ContinuousOn w R :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-lam * (p.1 - a + (p.2 - c)))).continuousOn).mul hf
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_ne : R.Nonempty := ⟨(a, c), ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩
  obtain ⟨p₀, hp₀, hp₀_max⟩ := hR_comp.exists_isMaxOn hR_ne hw_cont
  let M : ℝ := w p₀
  have hM0 : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (h0 p₀ hp₀)
  have hf_bound : ∀ q ∈ R, f q ≤ M * Real.exp (lam * (q.1 - a + (q.2 - c))) := by
    intro q hq
    have hq_le : w q ≤ M := hp₀_max hq
    have hexp_pos : 0 < Real.exp (lam * (q.1 - a + (q.2 - c))) :=
      Real.exp_pos (lam * (q.1 - a + (q.2 - c)))
    have h1 := mul_le_mul_of_nonneg_left hq_le hexp_pos.le
    calc f q = Real.exp (lam * (q.1 - a + (q.2 - c))) * w q := by
          simp only [w]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (lam * (q.1 - a + (q.2 - c))) * M := h1
      _ = M * Real.exp (lam * (q.1 - a + (q.2 - c))) := mul_comm _ _
  have hint_exp : ∀ (x₀ x₁ y₀ : ℝ), x₀ ≤ x₁ →
      ∫ t in x₀..x₁, Real.exp (lam * (t - x₀ + (y₀ - c))) ≤
        Real.exp (lam * (x₁ - x₀ + (y₀ - c))) / lam := by
    intro x₀ x₁ y₀ _
    have hconst : ∀ t : ℝ, Real.exp (lam * (t - x₀ + (y₀ - c))) =
        Real.exp (lam * (y₀ - c) - lam * x₀) * Real.exp (lam * t) := fun t ↦ by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hconst, intervalIntegral.integral_const_mul]
    have hint_e : ∫ t in x₀..x₁, Real.exp (lam * t) =
        (Real.exp (lam * x₁) - Real.exp (lam * x₀)) / lam := by
      rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) hlam.ne', integral_exp]
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [hint_e]
    have hle_exp : Real.exp (lam * x₁) - Real.exp (lam * x₀) ≤ Real.exp (lam * x₁) := by
      linarith [Real.exp_pos (lam * x₀)]
    have hdiv : (Real.exp (lam * x₁) - Real.exp (lam * x₀)) / lam ≤ Real.exp (lam * x₁) / lam :=
      div_le_div_of_nonneg_right hle_exp hlam.le
    refine (mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_div_assoc, ← Real.exp_add, show lam * (y₀ - c) - lam * x₀ + lam * x₁ =
      lam * (x₁ - x₀ + (y₀ - c)) by ring]
  have hint_exp2 : ∀ (x₁ y₀ y₁ : ℝ), y₀ ≤ y₁ →
      ∫ s in y₀..y₁, Real.exp (lam * (x₁ - a + (s - y₀))) ≤
        Real.exp (lam * (x₁ - a + (y₁ - y₀))) / lam := by
    intro x₁ y₀ y₁ _
    have hconst : ∀ s : ℝ, Real.exp (lam * (x₁ - a + (s - y₀))) =
        Real.exp (lam * (x₁ - a) - lam * y₀) * Real.exp (lam * s) := fun s ↦ by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hconst, intervalIntegral.integral_const_mul]
    have hint_e : ∫ s in y₀..y₁, Real.exp (lam * s) =
        (Real.exp (lam * y₁) - Real.exp (lam * y₀)) / lam := by
      rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) hlam.ne', integral_exp]
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [hint_e]
    have hle_exp : Real.exp (lam * y₁) - Real.exp (lam * y₀) ≤ Real.exp (lam * y₁) := by
      linarith [Real.exp_pos (lam * y₀)]
    have hdiv : (Real.exp (lam * y₁) - Real.exp (lam * y₀)) / lam ≤ Real.exp (lam * y₁) / lam :=
      div_le_div_of_nonneg_right hle_exp hlam.le
    refine (mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_div_assoc, ← Real.exp_add, show lam * (x₁ - a) - lam * y₀ + lam * y₁ =
      lam * (x₁ - a + (y₁ - y₀)) by ring]
  have hI1 : ∫ s in c..p₀.2, f (p₀.1, s) ≤
      (M / lam) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) := by
    have hsub : Icc c p₀.2 ⊆ Icc c d := Icc_subset_Icc_right hp₀.2.2
    have hf_s : ContinuousOn (fun s ↦ f (p₀.1, s)) (Icc c p₀.2) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hp₀.1, hsub hs⟩
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun s ↦ f (p₀.1, s))
      (g := fun s ↦ M * Real.exp (lam * (p₀.1 - a + (s - c))))
      hp₀.2.1 ((uIcc_of_le hp₀.2.1 ▸ hf_s).intervalIntegrable (μ := volume))
      ((by fun_prop : Continuous fun s ↦
        M * Real.exp (lam * (p₀.1 - a + (s - c)))).intervalIntegrable (μ := volume) c p₀.2)
      fun s hs ↦ hf_bound (p₀.1, s) ⟨hp₀.1, hsub hs⟩
    rw [intervalIntegral.integral_const_mul] at hmono
    have he := hint_exp2 p₀.1 c p₀.2 hp₀.2.1
    calc ∫ s in c..p₀.2, f (p₀.1, s)
        ≤ M * ∫ s in c..p₀.2, Real.exp (lam * (p₀.1 - a + (s - c))) := hmono
      _ ≤ M * (Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) / lam) :=
          mul_le_mul_of_nonneg_left he hM0
      _ = (M / lam) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) := by ring
  have hI2 : ∫ t in a..p₀.1, f (t, p₀.2) ≤
      (M / lam) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) := by
    have hsub : Icc a p₀.1 ⊆ Icc a b := Icc_subset_Icc_right hp₀.1.2
    have hf_t : ContinuousOn (fun t ↦ f (t, p₀.2)) (Icc a p₀.1) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨hsub ht, hp₀.2⟩
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun t ↦ f (t, p₀.2))
      (g := fun t ↦ M * Real.exp (lam * (t - a + (p₀.2 - c))))
      hp₀.1.1 ((uIcc_of_le hp₀.1.1 ▸ hf_t).intervalIntegrable (μ := volume))
      ((by fun_prop : Continuous fun t ↦
        M * Real.exp (lam * (t - a + (p₀.2 - c)))).intervalIntegrable (μ := volume) a p₀.1)
      fun t ht ↦ hf_bound (t, p₀.2) ⟨hsub ht, hp₀.2⟩
    rw [intervalIntegral.integral_const_mul] at hmono
    have he := hint_exp a p₀.1 p₀.2 hp₀.1.1
    calc ∫ t in a..p₀.1, f (t, p₀.2)
        ≤ M * ∫ t in a..p₀.1, Real.exp (lam * (t - a + (p₀.2 - c))) := hmono
      _ ≤ M * (Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) / lam) :=
          mul_le_mul_of_nonneg_left he hM0
      _ = (M / lam) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) := by ring
  have hI3 : ∫ s in c..p₀.2, ∫ t in a..p₀.1, f (t, s) ≤
      (M / lam ^ 2) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) := by
    have hsub_s : Icc c p₀.2 ⊆ Icc c d := Icc_subset_Icc_right hp₀.2.2
    have hsub_t : Icc a p₀.1 ⊆ Icc a b := Icc_subset_Icc_right hp₀.1.2
    have hinner_le : ∀ s ∈ Icc c p₀.2, ∫ t in a..p₀.1, f (t, s) ≤
        (M / lam) * Real.exp (lam * (p₀.1 - a + (s - c))) := by
      intro s hs
      have hf_ts : ContinuousOn (fun t ↦ f (t, s)) (Icc a p₀.1) :=
        hf.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨hsub_t ht, hsub_s hs⟩
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun t ↦ f (t, s))
        (g := fun t ↦ M * Real.exp (lam * (t - a + (s - c))))
        hp₀.1.1 ((uIcc_of_le hp₀.1.1 ▸ hf_ts).intervalIntegrable (μ := volume))
        ((by fun_prop : Continuous fun t ↦
          M * Real.exp (lam * (t - a + (s - c)))).intervalIntegrable (μ := volume) a p₀.1)
        fun t ht ↦ hf_bound (t, s) ⟨hsub_t ht, hsub_s hs⟩
      rw [intervalIntegral.integral_const_mul] at hmono
      have he := hint_exp a p₀.1 s hp₀.1.1
      calc ∫ t in a..p₀.1, f (t, s)
          ≤ M * ∫ t in a..p₀.1, Real.exp (lam * (t - a + (s - c))) := hmono
        _ ≤ M * (Real.exp (lam * (p₀.1 - a + (s - c))) / lam) :=
            mul_le_mul_of_nonneg_left he hM0
        _ = (M / lam) * Real.exp (lam * (p₀.1 - a + (s - c))) := by ring
    have hcont_outer : ContinuousOn (fun s ↦ ∫ t in a..p₀.1, f (t, s)) (Icc c p₀.2) := by
      intro s hs
      have hK : IsCompact (Icc a p₀.1 ×ˢ Icc c p₀.2) := isCompact_Icc.prod isCompact_Icc
      have hf_sub : ContinuousOn f (Icc a p₀.1 ×ˢ Icc c p₀.2) :=
        hf.mono (Set.prod_mono hsub_t hsub_s)
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have huc := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf_sub)
      let len : ℝ := p₀.1 - a + 1
      have hlen : 0 < len := by dsimp [len]; linarith [hp₀.1.1]
      obtain ⟨δ, hδ, huc_bd⟩ := huc (ε / len) (div_pos hε hlen)
      refine ⟨δ, hδ, fun s' hs' hds' ↦ ?_⟩
      have hi1 : IntervalIntegrable (fun t ↦ f (t, s')) volume a p₀.1 :=
        (uIcc_of_le hp₀.1.1 ▸ hf_sub.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hs'⟩).intervalIntegrable (μ := volume)
      have hi2 : IntervalIntegrable (fun t ↦ f (t, s)) volume a p₀.1 :=
        (uIcc_of_le hp₀.1.1 ▸ hf_sub.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hs⟩).intervalIntegrable (μ := volume)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ f (t, s') - f (t, s)) (a := a) (b := p₀.1) (C := ε / len) fun t ht ↦ by
          have htI : t ∈ Icc a p₀.1 := by
            have := Set.uIoc_subset_uIcc ht
            rwa [uIcc_of_le hp₀.1.1] at this
          have hdist : dist (t, s') (t, s) < δ :=
            max_lt (by simpa using hδ) (by simpa [Real.dist_eq] using hds')
          have hlt := huc_bd (t, s') ⟨htI, hs'⟩ (t, s) ⟨htI, hs⟩ hdist
          rw [Real.dist_eq] at hlt; rw [Real.norm_eq_abs]; exact hlt.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp₀.1.1)] at hnorm
      calc |∫ t in a..p₀.1, (f (t, s') - f (t, s))|
          ≤ (ε / len) * (p₀.1 - a) := hnorm
        _ < (ε / len) * len := mul_lt_mul_of_pos_left (by dsimp [len]; linarith) (div_pos hε hlen)
        _ = ε := by field_simp [hlen.ne']
    have hmono2 := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun s ↦ ∫ t in a..p₀.1, f (t, s))
      (g := fun s ↦ (M / lam) * Real.exp (lam * (p₀.1 - a + (s - c))))
      hp₀.2.1 ((uIcc_of_le hp₀.2.1 ▸ hcont_outer).intervalIntegrable (μ := volume))
      ((by fun_prop : Continuous fun s ↦ (M / lam) *
        Real.exp (lam * (p₀.1 - a + (s - c)))).intervalIntegrable (μ := volume) c p₀.2)
      hinner_le
    rw [intervalIntegral.integral_const_mul] at hmono2
    have he := hint_exp2 p₀.1 c p₀.2 hp₀.2.1
    calc ∫ s in c..p₀.2, ∫ t in a..p₀.1, f (t, s)
        ≤ (M / lam) * ∫ s in c..p₀.2, Real.exp (lam * (p₀.1 - a + (s - c))) := hmono2
      _ ≤ (M / lam) * (Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) / lam) :=
          mul_le_mul_of_nonneg_left he (div_nonneg hM0 hlam.le)
      _ = (M / lam ^ 2) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) := by ring
  have hfp₀ : f p₀ ≤ L * (2 / lam + 1 / lam ^ 2) * M * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) :=
    calc f p₀ ≤ L * ((∫ s in c..p₀.2, f (p₀.1, s)) + (∫ t in a..p₀.1, f (t, p₀.2)) +
            ∫ s in c..p₀.2, ∫ t in a..p₀.1, f (t, s)) := hle p₀ hp₀
      _ ≤ L * ((M / lam) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) +
            (M / lam) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) +
            (M / lam ^ 2) * Real.exp (lam * (p₀.1 - a + (p₀.2 - c)))) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hI1 hI2) hI3) hL
      _ = L * (2 / lam + 1 / lam ^ 2) * M * Real.exp (lam * (p₀.1 - a + (p₀.2 - c))) := by ring
  have hM_le : M ≤ L * (2 / lam + 1 / lam ^ 2) * M := by
    have hexp_pos : 0 < Real.exp (-lam * (p₀.1 - a + (p₀.2 - c))) := Real.exp_pos _
    calc M = Real.exp (-lam * (p₀.1 - a + (p₀.2 - c))) * f p₀ := rfl
      _ ≤ Real.exp (-lam * (p₀.1 - a + (p₀.2 - c))) *
            (L * (2 / lam + 1 / lam ^ 2) * M * Real.exp (lam * (p₀.1 - a + (p₀.2 - c)))) :=
          mul_le_mul_of_nonneg_left hfp₀ hexp_pos.le
      _ = L * (2 / lam + 1 / lam ^ 2) * M *
            (Real.exp (-lam * (p₀.1 - a + (p₀.2 - c))) *
              Real.exp (lam * (p₀.1 - a + (p₀.2 - c)))) := by ring
      _ = L * (2 / lam + 1 / lam ^ 2) * M := by
          rw [← Real.exp_add]; ring_nf; simp
  have hM0_eq : M = 0 := by nlinarith [hM0, hsmall]
  intro q hq
  have hq_le : f q ≤ M * Real.exp (lam * (q.1 - a + (q.2 - c))) := hf_bound q hq
  rw [hM0_eq, zero_mul] at hq_le
  exact le_antisymm hq_le (h0 q hq)

private lemma bielecki_integral_bound_auto {f : ℝ × ℝ → ℝ} {a b c d L : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (h0 : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 ≤ f p)
    (hle : ∀ p ∈ Icc a b ×ˢ Icc c d,
      f p ≤ L * ((∫ s in c..p.2, f (p.1, s)) + (∫ t in a..p.1, f (t, p.2)) +
        ∫ s in c..p.2, ∫ t in a..p.1, f (t, s))) :
    ∀ p ∈ Icc a b ×ˢ Icc c d, f p = 0 := by
  let lam : ℝ := 3 * L + 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hsmall : L * (2 / lam + 1 / lam ^ 2) < 1 := by
    have hlam_ge2 : 2 ≤ lam := by dsimp [lam]; linarith
    have h2 : 1 / lam ^ 2 ≤ 1 / (2 * lam) := by
      have : 2 * lam ≤ lam ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) this
    have h2' : 2 / lam + 1 / lam ^ 2 ≤ 5 / (2 * lam) := by
      have hsplit : 2 / lam + 1 / (2 * lam) = 5 / (2 * lam) := by field_simp [hlam.ne']; ring
      linarith
    have h3 : L * (2 / lam + 1 / lam ^ 2) ≤ L * (5 / (2 * lam)) := mul_le_mul_of_nonneg_left h2' hL
    have h4 : L * (5 / (2 * lam)) = (5 * L) / (6 * L + 4) := by dsimp [lam]; ring
    have hlt : (5 * L) / (6 * L + 4) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact h3.trans_lt (h4 ▸ hlt)
  exact bielecki_integral_bound hab hcd hlam hf h0 hle hL hsmall

/-- **Uniqueness on open-neighborhood rectangles for the nonlinear Goursat problem**:
if two `C^2` solutions `u₁, u₂` on an open set `U` containing `[a, b] × [c, d]` (`a < b`, `c < d`)
agree on the left and bottom characteristic segments `{a} × [c, d]` and `[a, b] × {c}`, and `H`
satisfies a Lipschitz bound along the trajectories `(u₁, ∂_r u₁, ∂_l u₁)` and
`(u₂, ∂_r u₂, ∂_l u₂)` on `[a, b] × [c, d]`, then `u₁ = u₂` on `[a, b] × [c, d]`. -/
theorem eqOn_of_isNonlinearGoursatSolOn_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : ℝ × ℝ → E → E → E → E}
    {u₁ u₂ : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hsub : Icc a b ×ˢ Icc c d ⊆ U)
    (hu₁ : IsNonlinearGoursatSolOn H u₁ U) (hu₂ : IsNonlinearGoursatSolOn H u₂ U)
    (hleft : ∀ y ∈ Icc c d, u₁ (a, y) = u₂ (a, y))
    (hbot : ∀ x ∈ Icc a b, u₁ (x, c) = u₂ (x, c))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ p ∈ Icc a b ×ˢ Icc c d,
      ‖H p (u₁ p) (partialFst u₁ p) (partialSnd u₁ p) -
        H p (u₂ p) (partialFst u₂ p) (partialSnd u₂ p)‖ ≤
        L * (‖u₁ p - u₂ p‖ + ‖partialFst u₁ p - partialFst u₂ p‖ +
          ‖partialSnd u₁ p - partialSnd u₂ p‖)) :
    EqOn u₁ u₂ (Icc a b ×ˢ Icc c d) := by
  let R := Icc a b ×ˢ Icc c d
  let du : ℝ × ℝ → E := fun p ↦ u₁ p - u₂ p
  let dv : ℝ × ℝ → E := fun p ↦ partialFst u₁ p - partialFst u₂ p
  let dw : ℝ × ℝ → E := fun p ↦ partialSnd u₁ p - partialSnd u₂ p
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hu₁_cd2 : ContDiffOn ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) u₁ U := hu₁.1.of_le h11
  have hu₂_cd2 : ContDiffOn ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) u₂ U := hu₂.1.of_le h11
  have hF₁ : ContDiffOn ℝ 1 (partialFst u₁) U := hu₁_cd2.partialFst hU
  have hF₂ : ContDiffOn ℝ 1 (partialFst u₂) U := hu₂_cd2.partialFst hU
  have hS₁ : ContDiffOn ℝ 1 (partialSnd u₁) U := hu₁_cd2.partialSnd hU
  have hS₂ : ContDiffOn ℝ 1 (partialSnd u₂) U := hu₂_cd2.partialSnd hU
  have hdu_c : ContinuousOn du R := (hu₁.1.continuousOn.sub hu₂.1.continuousOn).mono hsub
  have hdv_c : ContinuousOn dv R := (hF₁.continuousOn.sub hF₂.continuousOn).mono hsub
  have hdw_c : ContinuousOn dw R := (hS₁.continuousOn.sub hS₂.continuousOn).mono hsub
  let dH : ℝ × ℝ → E := fun p ↦
    H p (u₁ p) (partialFst u₁ p) (partialSnd u₁ p) -
      H p (u₂ p) (partialFst u₂ p) (partialSnd u₂ p)
  have hdH_c : ContinuousOn dH R := by
    have h01 : ((0 : ℕ∞) + 1 : WithTop ℕ∞) ≤ 1 := by norm_num
    have hG1 : ContinuousOn (fun q ↦ partialSnd (partialFst u₁) q) R :=
      ((hF₁.of_le h01).partialSnd hU).continuousOn.mono hsub
    have hG2 : ContinuousOn (fun q ↦ partialSnd (partialFst u₂) q) R :=
      ((hF₂.of_le h01).partialSnd hU).continuousOn.mono hsub
    exact (hG1.sub hG2).congr fun q hq ↦ by
      change H q (u₁ q) (partialFst u₁ q) (partialSnd u₁ q) -
        H q (u₂ q) (partialFst u₂ q) (partialSnd u₂ q) =
        partialSnd (partialFst u₁) q - partialSnd (partialFst u₂) q
      rw [← hu₁.2 q (hsub hq), ← hu₂.2 q (hsub hq)]
  have hdv_bot : ∀ x ∈ Icc a b, dv (x, c) = 0 := by
    have hIoo : ∀ x ∈ Ioo a b, dv (x, c) = 0 := fun x hx ↦ by
      have hev : (fun t ↦ u₁ (t, c)) =ᶠ[𝓝 x] (fun t ↦ u₂ (t, c)) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
          hbot t (Ioo_subset_Icc_self ht)
      simpa [dv, partialFst_def] using sub_eq_zero.mpr hev.deriv_eq
    have hdv_cont_slice : ContinuousOn (fun x ↦ dv (x, c)) (Icc a b) :=
      hdv_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, ⟨le_rfl, hcd.le⟩⟩
    intro x hx
    have hmem : x ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
    obtain ⟨s, hs_mem, hs_tend⟩ := mem_closure_iff_seq_limit.mp hmem
    have hs_tend' : Tendsto s atTop (𝓝[Icc a b] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hs_tend, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hs_mem n)⟩
    have h1 : Tendsto (fun n ↦ dv (s n, c)) atTop (𝓝 (dv (x, c))) :=
      (hdv_cont_slice x hx).tendsto.comp hs_tend'
    have h2 : Tendsto (fun n ↦ dv (s n, c)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hIoo (s n) (hs_mem n)).symm)
    exact tendsto_nhds_unique h1 h2
  have hdw_left : ∀ y ∈ Icc c d, dw (a, y) = 0 := by
    have hJoo : ∀ y ∈ Ioo c d, dw (a, y) = 0 := fun y hy ↦ by
      have hev : (fun s ↦ u₁ (a, s)) =ᶠ[𝓝 y] (fun s ↦ u₂ (a, s)) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun s hs ↦
          hleft s (Ioo_subset_Icc_self hs)
      simpa [dw, partialSnd_def] using sub_eq_zero.mpr hev.deriv_eq
    have hdw_cont_slice : ContinuousOn (fun y ↦ dw (a, y)) (Icc c d) :=
      hdw_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨⟨le_rfl, hab.le⟩, hy⟩
    intro y hy
    have hmem : y ∈ closure (Ioo c d) := by rw [closure_Ioo hcd.ne]; exact hy
    obtain ⟨s, hs_mem, hs_tend⟩ := mem_closure_iff_seq_limit.mp hmem
    have hs_tend' : Tendsto s atTop (𝓝[Icc c d] y) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hs_tend, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hs_mem n)⟩
    have h1 : Tendsto (fun n ↦ dw (a, s n)) atTop (𝓝 (dw (a, y))) :=
      (hdw_cont_slice y hy).tendsto.comp hs_tend'
    have h2 : Tendsto (fun n ↦ dw (a, s n)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hJoo (s n) (hs_mem n)).symm)
    exact tendsto_nhds_unique h1 h2
  have hdu_eq : ∀ p ∈ R, du p = ∫ s in c..p.2, dw (p.1, s) := fun p hp ↦ by
    have hs_sub : uIcc c p.2 ⊆ Icc c d :=
      (convex_Icc c d).ordConnected.uIcc_subset ⟨le_rfl, hcd.le⟩ hp.2
    have hd : ∀ s ∈ uIcc c p.2, HasDerivAt (fun y ↦ du (p.1, y)) (dw (p.1, s)) s := fun s hs ↦ by
      have hpU : (p.1, s) ∈ U := hsub ⟨hp.1, hs_sub hs⟩
      have hd1 := ((hu₁.1.of_le h12).differentiableAt_snd hU le_rfl hpU).hasDerivAt
      have hd2 := ((hu₂.1.of_le h12).differentiableAt_snd hU le_rfl hpU).hasDerivAt
      exact (hd1.sub hd2).congr_deriv (rfl)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hdw_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp.1, hs_sub hs⟩).intervalIntegrable (μ := volume))
    have hc0 : du (p.1, c) = 0 := sub_eq_zero.mpr (hbot p.1 hp.1)
    change du (p.1, p.2) = _
    rw [hint, hc0, sub_zero]
  have hdv_eq : ∀ p ∈ R, dv p = ∫ s in c..p.2, dH (p.1, s) := fun p hp ↦ by
    have hs_sub : uIcc c p.2 ⊆ Icc c d :=
      (convex_Icc c d).ordConnected.uIcc_subset ⟨le_rfl, hcd.le⟩ hp.2
    have hd : ∀ s ∈ uIcc c p.2, HasDerivAt (fun y ↦ dv (p.1, y)) (dH (p.1, s)) s := fun s hs ↦ by
      have hpU : (p.1, s) ∈ U := hsub ⟨hp.1, hs_sub hs⟩
      have hd1 := (hF₁.differentiableAt_snd hU le_rfl hpU).hasDerivAt
      have hd2 := (hF₂.differentiableAt_snd hU le_rfl hpU).hasDerivAt
      have he1 : partialSnd (partialFst u₁) (p.1, s) =
          H (p.1, s) (u₁ (p.1, s)) (partialFst u₁ (p.1, s)) (partialSnd u₁ (p.1, s)) :=
        hu₁.2 (p.1, s) hpU
      have he2 : partialSnd (partialFst u₂) (p.1, s) =
          H (p.1, s) (u₂ (p.1, s)) (partialFst u₂ (p.1, s)) (partialSnd u₂ (p.1, s)) :=
        hu₂.2 (p.1, s) hpU
      rw [← partialSnd_def] at hd1 hd2
      rw [he1] at hd1; rw [he2] at hd2
      exact hd1.sub hd2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hdH_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp.1, hs_sub hs⟩).intervalIntegrable (μ := volume))
    change dv (p.1, p.2) = _
    rw [hint, hdv_bot p.1 hp.1, sub_zero]
  have hdw_eq : ∀ p ∈ R, dw p = ∫ t in a..p.1, dH (t, p.2) := fun p hp ↦ by
    have ht_sub : uIcc a p.1 ⊆ Icc a b :=
      (convex_Icc a b).ordConnected.uIcc_subset ⟨le_rfl, hab.le⟩ hp.1
    have hd : ∀ t ∈ uIcc a p.1, HasDerivAt (fun x ↦ dw (x, p.2)) (dH (t, p.2)) t := fun t ht ↦ by
      have hpU : (t, p.2) ∈ U := hsub ⟨ht_sub ht, hp.2⟩
      have hd1 := (hS₁.differentiableAt_fst hU le_rfl hpU).hasDerivAt
      have hd2 := (hS₂.differentiableAt_fst hU le_rfl hpU).hasDerivAt
      have he1 : partialFst (partialSnd u₁) (t, p.2) =
          H (t, p.2) (u₁ (t, p.2)) (partialFst u₁ (t, p.2)) (partialSnd u₁ (t, p.2)) := by
        rw [partialFst_partialSnd_eq_partialSnd_partialFst hU hu₁.1 hpU]
        exact hu₁.2 (t, p.2) hpU
      have he2 : partialFst (partialSnd u₂) (t, p.2) =
          H (t, p.2) (u₂ (t, p.2)) (partialFst u₂ (t, p.2)) (partialSnd u₂ (t, p.2)) := by
        rw [partialFst_partialSnd_eq_partialSnd_partialFst hU hu₂.1 hpU]
        exact hu₂.2 (t, p.2) hpU
      rw [← partialFst_def] at hd1 hd2
      rw [he1] at hd1; rw [he2] at hd2
      exact hd1.sub hd2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hdH_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht_sub ht, hp.2⟩).intervalIntegrable (μ := volume))
    change dw (p.1, p.2) = _
    rw [hint, hdw_left p.2 hp.2, sub_zero]
  let f : ℝ × ℝ → ℝ := fun p ↦ ‖du p‖ + ‖dv p‖ + ‖dw p‖
  have hf_c : ContinuousOn f R := (hdu_c.norm.add hdv_c.norm).add hdw_c.norm
  have hle : ∀ p ∈ R,
      f p ≤ (L + 1) * ((∫ s in c..p.2, f (p.1, s)) + (∫ t in a..p.1, f (t, p.2)) +
        ∫ s in c..p.2, ∫ t in a..p.1, f (t, s)) := by
    intro p hp
    have hL1 : 0 ≤ L + 1 := by linarith
    have hs_sub : Icc c p.2 ⊆ Icc c d := Icc_subset_Icc_right hp.2.2
    have ht_sub : Icc a p.1 ⊆ Icc a b := Icc_subset_Icc_right hp.1.2
    have hf_int_s : IntervalIntegrable (fun s ↦ f (p.1, s)) volume c p.2 :=
      (hf_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp.1, hs_sub (by rwa [← uIcc_of_le hp.2.1])⟩).intervalIntegrable (μ := volume)
    have hdw_int_s : IntervalIntegrable (fun s ↦ ‖dw (p.1, s)‖) volume c p.2 :=
      ((hdw_c.norm).comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hp.1, hs_sub (by rwa [← uIcc_of_le hp.2.1])⟩).intervalIntegrable (μ := volume)
    have hnorm_du : ‖du p‖ ≤ ∫ s in c..p.2, f (p.1, s) := by
      rw [hdu_eq p hp]
      calc ‖∫ s in c..p.2, dw (p.1, s)‖
          ≤ ∫ s in c..p.2, ‖dw (p.1, s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hp.2.1
        _ ≤ ∫ s in c..p.2, f (p.1, s) :=
            intervalIntegral.integral_mono_on (μ := volume) hp.2.1 hdw_int_s hf_int_s fun s _ ↦ by
              dsimp [f]; linarith [norm_nonneg (du (p.1, s)), norm_nonneg (dv (p.1, s))]
    have hnorm_dv : ‖dv p‖ ≤ L * ∫ s in c..p.2, f (p.1, s) := by
      rw [hdv_eq p hp]
      have hdH_s : IntervalIntegrable (fun s ↦ ‖dH (p.1, s)‖) volume c p.2 :=
        ((hdH_c.norm).comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hp.1, hs_sub (by rwa [← uIcc_of_le hp.2.1])⟩).intervalIntegrable
            (μ := volume)
      calc ‖∫ s in c..p.2, dH (p.1, s)‖
          ≤ ∫ s in c..p.2, ‖dH (p.1, s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hp.2.1
        _ ≤ ∫ s in c..p.2, L * f (p.1, s) :=
            intervalIntegral.integral_mono_on (μ := volume) hp.2.1 hdH_s (hf_int_s.const_mul L)
              fun s hs ↦ hlip (p.1, s) ⟨hp.1, hs_sub hs⟩
        _ = L * ∫ s in c..p.2, f (p.1, s) := intervalIntegral.integral_const_mul L _
    have hnorm_dw : ‖dw p‖ ≤ L * ∫ t in a..p.1, f (t, p.2) := by
      rw [hdw_eq p hp]
      have hf_int_t : IntervalIntegrable (fun t ↦ f (t, p.2)) volume a p.1 :=
        (hf_c.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht_sub (by rwa [← uIcc_of_le hp.1.1]), hp.2⟩).intervalIntegrable
            (μ := volume)
      have hdH_t : IntervalIntegrable (fun t ↦ ‖dH (t, p.2)‖) volume a p.1 :=
        ((hdH_c.norm).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht_sub (by rwa [← uIcc_of_le hp.1.1]), hp.2⟩).intervalIntegrable
            (μ := volume)
      calc ‖∫ t in a..p.1, dH (t, p.2)‖
          ≤ ∫ t in a..p.1, ‖dH (t, p.2)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hp.1.1
        _ ≤ ∫ t in a..p.1, L * f (t, p.2) :=
            intervalIntegral.integral_mono_on (μ := volume) hp.1.1 hdH_t (hf_int_t.const_mul L)
              fun t ht ↦ hlip (t, p.2) ⟨ht_sub ht, hp.2⟩
        _ = L * ∫ t in a..p.1, f (t, p.2) := intervalIntegral.integral_const_mul L _
    have ht_nonneg : 0 ≤ ∫ t in a..p.1, f (t, p.2) :=
      intervalIntegral.integral_nonneg hp.1.1 fun t _ ↦ by dsimp [f]; positivity
    have hst_nonneg : 0 ≤ ∫ s in c..p.2, ∫ t in a..p.1, f (t, s) :=
      intervalIntegral.integral_nonneg hp.2.1 fun s _ ↦
        intervalIntegral.integral_nonneg hp.1.1 fun t _ ↦ by dsimp [f]; positivity
    calc f p = ‖du p‖ + ‖dv p‖ + ‖dw p‖ := rfl
      _ ≤ (∫ s in c..p.2, f (p.1, s)) + L * (∫ s in c..p.2, f (p.1, s)) +
            L * (∫ t in a..p.1, f (t, p.2)) :=
          add_le_add (add_le_add hnorm_du hnorm_dv) hnorm_dw
      _ = (L + 1) * (∫ s in c..p.2, f (p.1, s)) + L * (∫ t in a..p.1, f (t, p.2)) := by ring
      _ ≤ (L + 1) * (∫ s in c..p.2, f (p.1, s)) + (L + 1) * (∫ t in a..p.1, f (t, p.2)) +
            (L + 1) * (∫ s in c..p.2, ∫ t in a..p.1, f (t, s)) := by
          nlinarith [ht_nonneg, hst_nonneg]
      _ = (L + 1) * ((∫ s in c..p.2, f (p.1, s)) + (∫ t in a..p.1, f (t, p.2)) +
            ∫ s in c..p.2, ∫ t in a..p.1, f (t, s)) := by ring
  have hzero := bielecki_integral_bound_auto hab.le hcd.le (by linarith) hf_c
    (fun p _ ↦ by dsimp [f]; positivity) hle
  intro p hp
  have hp0 := hzero p hp
  have hdu0 : ‖du p‖ = 0 := by
    have hn1 : 0 ≤ ‖du p‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖dv p‖ := norm_nonneg _
    have hn3 : 0 ≤ ‖dw p‖ := norm_nonneg _
    change ‖du p‖ + ‖dv p‖ + ‖dw p‖ = 0 at hp0
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hdu0)

/-- Symmetric uniqueness around an interior/boundary base point `(r₀, l₀) ∈ [a, b] ×ˢ [c, d]`:
if two `C^2` solutions `u₁, u₂` on open `U ⊇ [a, b] ×ˢ [c, d]` agree on `{r₀} ×ˢ [c, d]` and
`[a, b] ×ˢ {l₀}`, and `H` satisfies a Lipschitz bound along their trajectories on
`[a, b] ×ˢ [c, d]`, then `u₁ = u₂` on `[a, b] ×ˢ [c, d]`. -/
theorem eqOn_of_isNonlinearGoursatSolOn_rect_base {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {H : ℝ × ℝ → E → E → E → E}
    {u₁ u₂ : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a b c d r₀ l₀ : ℝ}
    (hr₀ : r₀ ∈ Icc a b) (hl₀ : l₀ ∈ Icc c d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ U)
    (hu₁ : IsNonlinearGoursatSolOn H u₁ U) (hu₂ : IsNonlinearGoursatSolOn H u₂ U)
    (hvert : ∀ y ∈ Icc c d, u₁ (r₀, y) = u₂ (r₀, y))
    (hhoriz : ∀ x ∈ Icc a b, u₁ (x, l₀) = u₂ (x, l₀))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ p ∈ Icc a b ×ˢ Icc c d,
      ‖H p (u₁ p) (partialFst u₁ p) (partialSnd u₁ p) -
        H p (u₂ p) (partialFst u₂ p) (partialSnd u₂ p)‖ ≤
        L * (‖u₁ p - u₂ p‖ + ‖partialFst u₁ p - partialFst u₂ p‖ +
          ‖partialSnd u₁ p - partialSnd u₂ p‖)) :
    EqOn u₁ u₂ (Icc a b ×ˢ Icc c d) := by
  have hderiv_neg_fst : ∀ (f : ℝ × ℝ → E) (x y : ℝ),
      DifferentiableAt ℝ (fun t ↦ f (t, y)) (-x) →
      deriv (fun t ↦ f (-t, y)) x = -deriv (fun t ↦ f (t, y)) (-x) := fun f x y hd ↦ by
    have hcomp : HasDerivAt (fun t ↦ f (-t, y)) (-deriv (fun t ↦ f (t, y)) (-x)) x := by
      simpa [Function.comp_def] using hd.hasDerivAt.scomp x (hasDerivAt_neg x)
    exact hcomp.deriv
  have hderiv_neg_snd : ∀ (f : ℝ × ℝ → E) (x y : ℝ),
      DifferentiableAt ℝ (fun s ↦ f (x, s)) (-y) →
      deriv (fun s ↦ f (x, -s)) y = -deriv (fun s ↦ f (x, s)) (-y) := fun f x y hd ↦ by
    have hcomp : HasDerivAt (fun s ↦ f (x, -s)) (-deriv (fun s ↦ f (x, s)) (-y)) y := by
      simpa [Function.comp_def] using hd.hasDerivAt.scomp y (hasDerivAt_neg y)
    exact hcomp.deriv
  have hflipX : ∀ {H' : ℝ × ℝ → E → E → E → E} {u : ℝ × ℝ → E} {V : Set (ℝ × ℝ)},
      IsOpen V → IsNonlinearGoursatSolOn H' u V →
      IsNonlinearGoursatSolOn (fun p u0 v0 w0 ↦ -H' (-p.1, p.2) u0 (-v0) w0)
        (fun p ↦ u (-p.1, p.2)) ((fun p : ℝ × ℝ ↦ (-p.1, p.2)) ⁻¹' V) := by
    intro H' u V hV hu
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, p.2)
    have hT_cd : ContDiff ℝ ∞ T := (contDiff_fst.neg).prodMk contDiff_snd
    refine ⟨hu.1.comp (hT_cd.contDiffOn.of_le (by simp)) (fun _ hp ↦ hp), fun p hp ↦ ?_⟩
    have hV' : IsOpen (T ⁻¹' V) := hV.preimage hT_cd.continuous
    have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
    have hfst : EqOn (partialFst (fun q ↦ u (-q.1, q.2)))
        (fun q ↦ -(partialFst u (-q.1, q.2))) (T ⁻¹' V) := fun q hq ↦ by
      rw [partialFst_def]; dsimp only; rw [partialFst_def]
      exact hderiv_neg_fst u q.1 q.2 ((hu.1.of_le h12).differentiableAt_fst hV le_rfl hq)
    have hsnd : ∀ q ∈ T ⁻¹' V,
        partialSnd (fun z ↦ u (-z.1, z.2)) q = partialSnd u (-q.1, q.2) := fun _ _ ↦ rfl
    rw [partialSnd_congrOn hV' hp hfst, hsnd p hp]
    have hp' : (-p.1, p.2) ∈ V := hp
    have hd_snd : partialSnd (fun q ↦ -(partialFst u (-q.1, q.2))) p =
        -(partialSnd (partialFst u) (-p.1, p.2)) := by
      rw [partialSnd_def, partialSnd_def]
      have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
      have hF : ContDiffOn ℝ 1 (partialFst u) V := (hu.1.of_le h11).partialFst hV
      exact (hF.differentiableAt_snd hV le_rfl hp').hasDerivAt.neg.deriv
    rw [hd_snd, hu.2 (-p.1, p.2) hp']
    dsimp only
    rw [hfst hp, neg_neg]
  have hflipY : ∀ {H' : ℝ × ℝ → E → E → E → E} {u : ℝ × ℝ → E} {V : Set (ℝ × ℝ)},
      IsOpen V → IsNonlinearGoursatSolOn H' u V →
      IsNonlinearGoursatSolOn (fun p u0 v0 w0 ↦ -H' (p.1, -p.2) u0 v0 (-w0))
        (fun p ↦ u (p.1, -p.2)) ((fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' V) := by
    intro H' u V hV hu
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    have hT_cd : ContDiff ℝ ∞ T := contDiff_fst.prodMk (contDiff_snd.neg)
    refine ⟨hu.1.comp (hT_cd.contDiffOn.of_le (by simp)) (fun _ hp ↦ hp), fun p hp ↦ ?_⟩
    have hV' : IsOpen (T ⁻¹' V) := hV.preimage hT_cd.continuous
    have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
    have hfst : EqOn (partialFst (fun q ↦ u (q.1, -q.2)))
        (fun q ↦ partialFst u (q.1, -q.2)) (T ⁻¹' V) := fun _ _ ↦ rfl
    have hsnd : ∀ q ∈ T ⁻¹' V,
        partialSnd (fun z ↦ u (z.1, -z.2)) q = -(partialSnd u (q.1, -q.2)) := fun q hq ↦ by
      rw [partialSnd_def, partialSnd_def]
      exact hderiv_neg_snd u q.1 q.2 ((hu.1.of_le h12).differentiableAt_snd hV le_rfl hq)
    rw [partialSnd_congrOn hV' hp hfst, hsnd p hp]
    have hp' : (p.1, -p.2) ∈ V := hp
    rw [partialSnd_def, partialSnd_def]
    have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
    have hF : ContDiffOn ℝ 1 (partialFst u) V := (hu.1.of_le h11).partialFst hV
    have hder : deriv (fun y ↦ partialFst u (p.1, -y)) p.2 =
        -(partialSnd (partialFst u) (p.1, -p.2)) := by
      rw [partialSnd_def]
      exact hderiv_neg_snd (partialFst u) p.1 p.2 (hF.differentiableAt_snd hV le_rfl hp')
    rw [hder, hu.2 (p.1, -p.2) hp']
    dsimp only
    rw [hfst hp, neg_neg, partialSnd_def]
  have hQ_NE : r₀ < b → l₀ < d → EqOn u₁ u₂ (Icc r₀ b ×ˢ Icc l₀ d) := fun hrb hld ↦
    eqOn_of_isNonlinearGoursatSolOn_rect hU hrb hld
      ((Set.prod_mono (Icc_subset_Icc_left hr₀.1) (Icc_subset_Icc_left hl₀.1)).trans hsub)
      hu₁ hu₂ (fun y hy ↦ hvert y (Icc_subset_Icc_left hl₀.1 hy))
      (fun x hx ↦ hhoriz x (Icc_subset_Icc_left hr₀.1 hx)) hL
      fun p hp ↦ hlip p (Set.prod_mono (Icc_subset_Icc_left hr₀.1)
        (Icc_subset_Icc_left hl₀.1) hp)
  have hQ_NW : a < r₀ → l₀ < d → EqOn u₁ u₂ (Icc a r₀ ×ˢ Icc l₀ d) := by
    intro har hld p hp
    let TX : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-q.1, q.2)
    have hV : IsOpen (TX ⁻¹' U) := hU.preimage ((continuous_fst.neg).prodMk continuous_snd)
    have hsub' : Icc (-r₀) (-a) ×ˢ Icc l₀ d ⊆ TX ⁻¹' U := fun q hq ↦
      hsub ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1, hr₀.2]⟩,
        Icc_subset_Icc_left hl₀.1 hq.2⟩
    have heq := eqOn_of_isNonlinearGoursatSolOn_rect hV (by linarith) hld hsub'
      (hflipX hU hu₁) (hflipX hU hu₂)
      (fun y hy ↦ by simp [hvert y (Icc_subset_Icc_left hl₀.1 hy)])
      (fun x hx ↦ by
        simp [hhoriz (-x) ⟨by linarith [hx.2], by linarith [hx.1, hr₀.2]⟩])
      hL fun q hq ↦ by
        have hq' : (-q.1, q.2) ∈ Icc a b ×ˢ Icc c d :=
          ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1, hr₀.2]⟩, Icc_subset_Icc_left hl₀.1 hq.2⟩
        have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
        have hfst1 : partialFst (fun z ↦ u₁ (-z.1, z.2)) q = -(partialFst u₁ (-q.1, q.2)) := by
          rw [partialFst_def, partialFst_def]
          exact hderiv_neg_fst u₁ q.1 q.2
            ((hu₁.1.of_le h12).differentiableAt_fst hU le_rfl (hsub hq'))
        have hfst2 : partialFst (fun z ↦ u₂ (-z.1, z.2)) q = -(partialFst u₂ (-q.1, q.2)) := by
          rw [partialFst_def, partialFst_def]
          exact hderiv_neg_fst u₂ q.1 q.2
            ((hu₂.1.of_le h12).differentiableAt_fst hU le_rfl (hsub hq'))
        have hsnd1 : partialSnd (fun z ↦ u₁ (-z.1, z.2)) q = partialSnd u₁ (-q.1, q.2) := rfl
        have hsnd2 : partialSnd (fun z ↦ u₂ (-z.1, z.2)) q = partialSnd u₂ (-q.1, q.2) := rfl
        have hbd := hlip (-q.1, q.2) hq'
        rw [hfst1, hfst2, hsnd1, hsnd2, neg_neg, neg_neg]
        have hn0 : ‖-H (-q.1, q.2) (u₁ (-q.1, q.2)) (partialFst u₁ (-q.1, q.2))
              (partialSnd u₁ (-q.1, q.2)) -
            -H (-q.1, q.2) (u₂ (-q.1, q.2)) (partialFst u₂ (-q.1, q.2))
              (partialSnd u₂ (-q.1, q.2))‖ =
            ‖H (-q.1, q.2) (u₁ (-q.1, q.2)) (partialFst u₁ (-q.1, q.2))
              (partialSnd u₁ (-q.1, q.2)) -
            H (-q.1, q.2) (u₂ (-q.1, q.2)) (partialFst u₂ (-q.1, q.2))
              (partialSnd u₂ (-q.1, q.2))‖ := by
          rw [← norm_neg]; congr 1; abel
        have hn1 : ‖-partialFst u₁ (-q.1, q.2) - -partialFst u₂ (-q.1, q.2)‖ =
            ‖partialFst u₁ (-q.1, q.2) - partialFst u₂ (-q.1, q.2)‖ := by
          rw [← norm_neg]; congr 1; abel
        rw [hn0, hn1]; exact hbd
    have hq_mem : (-p.1, p.2) ∈ Icc (-r₀) (-a) ×ˢ Icc l₀ d :=
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    simpa using heq hq_mem
  have hQ_SE : r₀ < b → c < l₀ → EqOn u₁ u₂ (Icc r₀ b ×ˢ Icc c l₀) := by
    intro hrb hcl p hp
    let TY : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, -q.2)
    have hV : IsOpen (TY ⁻¹' U) := hU.preimage (continuous_fst.prodMk (continuous_snd.neg))
    have hsub' : Icc r₀ b ×ˢ Icc (-l₀) (-c) ⊆ TY ⁻¹' U := fun q hq ↦
      hsub ⟨Icc_subset_Icc_left hr₀.1 hq.1,
        ⟨by linarith [hq.2.2], by linarith [hq.2.1, hl₀.2]⟩⟩
    have heq := eqOn_of_isNonlinearGoursatSolOn_rect hV hrb (by linarith) hsub'
      (hflipY hU hu₁) (hflipY hU hu₂)
      (fun y hy ↦ by simp [hvert (-y) ⟨by linarith [hy.2], by linarith [hy.1, hl₀.2]⟩])
      (fun x hx ↦ by simp [hhoriz x (Icc_subset_Icc_left hr₀.1 hx)])
      hL fun q hq ↦ by
        have hq' : (q.1, -q.2) ∈ Icc a b ×ˢ Icc c d :=
          ⟨Icc_subset_Icc_left hr₀.1 hq.1, ⟨by linarith [hq.2.2], by linarith [hq.2.1, hl₀.2]⟩⟩
        have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
        have hfst1 : partialFst (fun z ↦ u₁ (z.1, -z.2)) q = partialFst u₁ (q.1, -q.2) := rfl
        have hfst2 : partialFst (fun z ↦ u₂ (z.1, -z.2)) q = partialFst u₂ (q.1, -q.2) := rfl
        have hsnd1 : partialSnd (fun z ↦ u₁ (z.1, -z.2)) q = -(partialSnd u₁ (q.1, -q.2)) := by
          rw [partialSnd_def, partialSnd_def]
          exact hderiv_neg_snd u₁ q.1 q.2
            ((hu₁.1.of_le h12).differentiableAt_snd hU le_rfl (hsub hq'))
        have hsnd2 : partialSnd (fun z ↦ u₂ (z.1, -z.2)) q = -(partialSnd u₂ (q.1, -q.2)) := by
          rw [partialSnd_def, partialSnd_def]
          exact hderiv_neg_snd u₂ q.1 q.2
            ((hu₂.1.of_le h12).differentiableAt_snd hU le_rfl (hsub hq'))
        have hbd := hlip (q.1, -q.2) hq'
        rw [hfst1, hfst2, hsnd1, hsnd2, neg_neg, neg_neg]
        have hn0 : ‖-H (q.1, -q.2) (u₁ (q.1, -q.2)) (partialFst u₁ (q.1, -q.2))
              (partialSnd u₁ (q.1, -q.2)) -
            -H (q.1, -q.2) (u₂ (q.1, -q.2)) (partialFst u₂ (q.1, -q.2))
              (partialSnd u₂ (q.1, -q.2))‖ =
            ‖H (q.1, -q.2) (u₁ (q.1, -q.2)) (partialFst u₁ (q.1, -q.2))
              (partialSnd u₁ (q.1, -q.2)) -
            H (q.1, -q.2) (u₂ (q.1, -q.2)) (partialFst u₂ (q.1, -q.2))
              (partialSnd u₂ (q.1, -q.2))‖ := by
          rw [← norm_neg]; congr 1; abel
        have hn2 : ‖-partialSnd u₁ (q.1, -q.2) - -partialSnd u₂ (q.1, -q.2)‖ =
            ‖partialSnd u₁ (q.1, -q.2) - partialSnd u₂ (q.1, -q.2)‖ := by
          rw [← norm_neg]; congr 1; abel
        rw [hn0, hn2]; exact hbd
    have hq_mem : (p.1, -p.2) ∈ Icc r₀ b ×ˢ Icc (-l₀) (-c) :=
      ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
    simpa using heq hq_mem
  have hQ_SW : a < r₀ → c < l₀ → EqOn u₁ u₂ (Icc a r₀ ×ˢ Icc c l₀) := by
    intro har hcl p hp
    let TXY : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-q.1, -q.2)
    have hV : IsOpen (TXY ⁻¹' U) := hU.preimage ((continuous_fst.neg).prodMk (continuous_snd.neg))
    have hstep1 := hflipY (hU.preimage ((continuous_fst.neg).prodMk continuous_snd)) (hflipX hU hu₁)
    have hstep2 := hflipY (hU.preimage ((continuous_fst.neg).prodMk continuous_snd)) (hflipX hU hu₂)
    have hsol1 : IsNonlinearGoursatSolOn (fun q u0 v0 w0 ↦ H (-q.1, -q.2) u0 (-v0) (-w0))
        (fun q ↦ u₁ (-q.1, -q.2)) (TXY ⁻¹' U) := by
      refine ⟨hstep1.1, fun q hq ↦ ?_⟩
      simpa only [neg_neg] using hstep1.2 q hq
    have hsol2 : IsNonlinearGoursatSolOn (fun q u0 v0 w0 ↦ H (-q.1, -q.2) u0 (-v0) (-w0))
        (fun q ↦ u₂ (-q.1, -q.2)) (TXY ⁻¹' U) := by
      refine ⟨hstep2.1, fun q hq ↦ ?_⟩
      simpa only [neg_neg] using hstep2.2 q hq
    have hsub' : Icc (-r₀) (-a) ×ˢ Icc (-l₀) (-c) ⊆ TXY ⁻¹' U := fun q hq ↦
      hsub ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1, hr₀.2]⟩,
        ⟨by linarith [hq.2.2], by linarith [hq.2.1, hl₀.2]⟩⟩
    have heq := eqOn_of_isNonlinearGoursatSolOn_rect hV (by linarith) (by linarith) hsub'
      hsol1 hsol2
      (fun y hy ↦ by simp [hvert (-y) ⟨by linarith [hy.2], by linarith [hy.1, hl₀.2]⟩])
      (fun x hx ↦ by simp [hhoriz (-x) ⟨by linarith [hx.2], by linarith [hx.1, hr₀.2]⟩])
      hL fun q hq ↦ by
        have hq' : (-q.1, -q.2) ∈ Icc a b ×ˢ Icc c d :=
          ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1, hr₀.2]⟩,
            ⟨by linarith [hq.2.2], by linarith [hq.2.1, hl₀.2]⟩⟩
        have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
        have hfst1 : partialFst (fun z ↦ u₁ (-z.1, -z.2)) q = -(partialFst u₁ (-q.1, -q.2)) := by
          rw [partialFst_def, partialFst_def]
          exact hderiv_neg_fst (fun z ↦ u₁ (z.1, -z.2)) q.1 q.2
            ((hu₁.1.of_le h12).differentiableAt_fst hU le_rfl (hsub hq'))
        have hfst2 : partialFst (fun z ↦ u₂ (-z.1, -z.2)) q = -(partialFst u₂ (-q.1, -q.2)) := by
          rw [partialFst_def, partialFst_def]
          exact hderiv_neg_fst (fun z ↦ u₂ (z.1, -z.2)) q.1 q.2
            ((hu₂.1.of_le h12).differentiableAt_fst hU le_rfl (hsub hq'))
        have hsnd1 : partialSnd (fun z ↦ u₁ (-z.1, -z.2)) q = -(partialSnd u₁ (-q.1, -q.2)) := by
          rw [partialSnd_def, partialSnd_def]
          exact hderiv_neg_snd (fun z ↦ u₁ (-z.1, z.2)) q.1 q.2
            ((hu₁.1.of_le h12).differentiableAt_snd hU le_rfl (hsub hq'))
        have hsnd2 : partialSnd (fun z ↦ u₂ (-z.1, -z.2)) q = -(partialSnd u₂ (-q.1, -q.2)) := by
          rw [partialSnd_def, partialSnd_def]
          exact hderiv_neg_snd (fun z ↦ u₂ (-z.1, z.2)) q.1 q.2
            ((hu₂.1.of_le h12).differentiableAt_snd hU le_rfl (hsub hq'))
        have hbd := hlip (-q.1, -q.2) hq'
        rw [hfst1, hfst2, hsnd1, hsnd2, neg_neg, neg_neg, neg_neg, neg_neg]
        have hn1 : ‖-partialFst u₁ (-q.1, -q.2) - -partialFst u₂ (-q.1, -q.2)‖ =
            ‖partialFst u₁ (-q.1, -q.2) - partialFst u₂ (-q.1, -q.2)‖ := by
          rw [← norm_neg]; congr 1; abel
        have hn2 : ‖-partialSnd u₁ (-q.1, -q.2) - -partialSnd u₂ (-q.1, -q.2)‖ =
            ‖partialSnd u₁ (-q.1, -q.2) - partialSnd u₂ (-q.1, -q.2)‖ := by
          rw [← norm_neg]; congr 1; abel
        rw [hn1, hn2]; exact hbd
    have hq_mem : (-p.1, -p.2) ∈ Icc (-r₀) (-a) ×ˢ Icc (-l₀) (-c) :=
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
        ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
    simpa using heq hq_mem
  intro p hp
  rcases le_total p.1 r₀ with hxr | hrx <;> rcases le_total p.2 l₀ with hyl | hly
  · by_cases hx : p.1 = r₀
    · have hp' : p = (r₀, p.2) := Prod.ext hx rfl; rw [hp']; exact hvert p.2 hp.2
    · by_cases hy : p.2 = l₀
      · have hp' : p = (p.1, l₀) := Prod.ext rfl hy; rw [hp']; exact hhoriz p.1 hp.1
      · exact hQ_SW (lt_of_le_of_lt hp.1.1 (lt_of_le_of_ne hxr hx))
          (lt_of_le_of_lt hp.2.1 (lt_of_le_of_ne hyl hy)) ⟨⟨hp.1.1, hxr⟩, ⟨hp.2.1, hyl⟩⟩
  · by_cases hx : p.1 = r₀
    · have hp' : p = (r₀, p.2) := Prod.ext hx rfl; rw [hp']; exact hvert p.2 hp.2
    · by_cases hy : p.2 = l₀
      · have hp' : p = (p.1, l₀) := Prod.ext rfl hy; rw [hp']; exact hhoriz p.1 hp.1
      · exact hQ_NW (lt_of_le_of_lt hp.1.1 (lt_of_le_of_ne hxr hx))
          (lt_of_lt_of_le (lt_of_le_of_ne hly (Ne.symm hy)) hp.2.2)
          ⟨⟨hp.1.1, hxr⟩, ⟨hly, hp.2.2⟩⟩
  · by_cases hx : p.1 = r₀
    · have hp' : p = (r₀, p.2) := Prod.ext hx rfl; rw [hp']; exact hvert p.2 hp.2
    · by_cases hy : p.2 = l₀
      · have hp' : p = (p.1, l₀) := Prod.ext rfl hy; rw [hp']; exact hhoriz p.1 hp.1
      · exact hQ_SE (lt_of_lt_of_le (lt_of_le_of_ne hrx (Ne.symm hx)) hp.1.2)
          (lt_of_le_of_lt hp.2.1 (lt_of_le_of_ne hyl hy))
          ⟨⟨hrx, hp.1.2⟩, ⟨hp.2.1, hyl⟩⟩
  · by_cases hx : p.1 = r₀
    · have hp' : p = (r₀, p.2) := Prod.ext hx rfl; rw [hp']; exact hvert p.2 hp.2
    · by_cases hy : p.2 = l₀
      · have hp' : p = (p.1, l₀) := Prod.ext rfl hy; rw [hp']; exact hhoriz p.1 hp.1
      · exact hQ_NE (lt_of_lt_of_le (lt_of_le_of_ne hrx (Ne.symm hx)) hp.1.2)
          (lt_of_lt_of_le (lt_of_le_of_ne hly (Ne.symm hy)) hp.2.2)
          ⟨⟨hrx, hp.1.2⟩, ⟨hly, hp.2.2⟩⟩

end Uniqueness

/-! ### 3. Banach-Valued Planar Integral Calculus Helpers -/

section BanachHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dist_fst_le_dist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _

private lemma dist_snd_le_dist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _

/-- Banach-space-valued slicewise `C^k` bootstrap: if `F : ℝ × ℝ → E` has horizontal derivative
`P` and vertical derivative `Q` on an open set `U`, and both `P, Q` are `C^k` on `U`, then `F` is
`C^{k+1}` on `U`. -/
theorem contDiffOn_succ_of_hasDerivAt_slices_banach {k : ℕ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {F P Q : ℝ × ℝ → E} (hP : ContDiffOn ℝ k P U) (hQ : ContDiffOn ℝ k Q U)
    (hF_fst : ∀ p ∈ U, HasDerivAt (fun x ↦ F (x, p.2)) (P p) p.1)
    (hF_snd : ∀ p ∈ U, HasDerivAt (fun y ↦ F (p.1, y)) (Q p) p.2) :
    ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) F U := by
  have hmvt : ∀ (g : ℝ → E) {d : ℝ → E} {d₀ : E} {z w c₀ : ℝ},
      (∀ t ∈ Set.uIcc z (z + w), HasDerivAt g (d t) t) →
      (∀ t ∈ Set.uIcc z (z + w), ‖d t - d₀‖ ≤ c₀) → ‖g (z + w) - g z - w • d₀‖ ≤ c₀ * |w| := by
    intro g d d₀ z w c₀ hg hd
    have hle := (convex_uIcc z (z + w)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ g t - t • d₀) (f' := fun t ↦ d t - d₀) (C := c₀)
      (fun t ht ↦
        ((hg t ht).sub (by simpa using (hasDerivAt_id t).smul_const d₀)).hasDerivWithinAt)
      hd Set.left_mem_uIcc Set.right_mem_uIcc
    have heq : (g (z + w) - (z + w) • d₀) - (g z - z • d₀) = g (z + w) - g z - w • d₀ := by
      rw [add_smul]; abel
    rwa [heq, (show ‖z + w - z‖ = |w| by simp [Real.norm_eq_abs])] at hle
  let lin : E → E → (ℝ × ℝ →L[ℝ] E) := fun u v ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  have hF_fderiv : ∀ p ∈ U, HasFDerivAt F (lin (P p) (Q p)) p := by
    rintro ⟨x₀, y₀⟩ hp
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
      (hP.continuousOn.continuousAt (hU.mem_nhds hp)) (c / 2) (half_pos hc)
    obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.continuousAt_iff.mp
      (hQ.continuousOn.continuousAt (hU.mem_nhds hp)) (c / 2) (half_pos hc)
    let δ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with ⟨v₁, v₂⟩ hv
    have hv_norm : ‖(v₁, v₂)‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hv1 : |v₁| < δ := (norm_fst_le (v₁, v₂)).trans_lt hv_norm
    have hv2 : |v₂| < δ := (norm_snd_le (v₁, v₂)).trans_lt hv_norm
    have huIcc_le : ∀ {z w t : ℝ}, t ∈ Set.uIcc z (z + w) → |t - z| ≤ |w| := fun {z w t} ht ↦ by
      rcases le_total z (z + w) with hle | hle
      · rw [Set.uIcc_of_le hle] at ht
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
      · rw [Set.uIcc_of_ge hle] at ht
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
    have hseg1 : ∀ t ∈ Set.uIcc x₀ (x₀ + v₁), dist (t, y₀) (x₀, y₀) < δ := fun t ht ↦
      max_lt ((Real.dist_eq t x₀ ▸ huIcc_le ht).trans_lt hv1) (by simpa using hδ)
    have hseg2 : ∀ s ∈ Set.uIcc y₀ (y₀ + v₂), dist (x₀ + v₁, s) (x₀, y₀) < δ := fun s hs ↦
      max_lt (by simpa [Real.dist_eq] using hv1) ((Real.dist_eq s y₀ ▸ huIcc_le hs).trans_lt hv2)
    have hmv1 : ‖F (x₀ + v₁, y₀) - F (x₀, y₀) - v₁ • P (x₀, y₀)‖ ≤ (c / 2) * ‖(v₁, v₂)‖ :=
      (hmvt (fun t ↦ F (t, y₀))
        (fun t ht ↦ hF_fst (t, y₀) (hball₁ ((hseg1 t ht).trans_le (min_le_left _ _))))
        fun t ht ↦ by
          simpa [dist_eq_norm] using
            (hball₂ ((hseg1 t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (v₁, v₂)) (half_pos hc).le)
    have hmv2 : ‖F (x₀ + v₁, y₀ + v₂) - F (x₀ + v₁, y₀) - v₂ • Q (x₀, y₀)‖ ≤
        (c / 2) * ‖(v₁, v₂)‖ :=
      (hmvt (fun s ↦ F (x₀ + v₁, s))
        (fun s hs ↦ hF_snd (x₀ + v₁, s) (hball₁ ((hseg2 s hs).trans_le (min_le_left _ _))))
        fun s hs ↦ by
          simpa [dist_eq_norm] using
            (hball₃ ((hseg2 s hs).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le (v₁, v₂)) (half_pos hc).le)
    have hsplit : F ((x₀, y₀) + (v₁, v₂)) - F (x₀, y₀) - lin (P (x₀, y₀)) (Q (x₀, y₀)) (v₁, v₂) =
        (F (x₀ + v₁, y₀) - F (x₀, y₀) - v₁ • P (x₀, y₀)) +
        (F (x₀ + v₁, y₀ + v₂) - F (x₀ + v₁, y₀) - v₂ • Q (x₀, y₀)) := by
      simp only [Prod.mk_add_mk, lin, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hmv1 hmv2).trans_eq (by ring))
  let L₁ : E →L[ℝ] (ℝ × ℝ →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) E (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ : E →L[ℝ] (ℝ × ℝ →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) E (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp ↦ (hF_fderiv p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  have hL : ContDiffOn ℝ k (fun p ↦ L₁ (P p) + L₂ (Q p)) U :=
    (L₁.contDiff.comp_contDiffOn hP).add (L₂.contDiff.comp_contDiffOn hQ)
  exact hL.congr fun p hp ↦ (hF_fderiv p hp).fderiv

/-- Joint continuity on a compact rectangle of a Banach-valued vertical interval integral. -/
theorem continuousOn_verticalIntegral_rect_banach {a b c d l₀ : ℝ} (hl₀ : l₀ ∈ Icc c d)
    {H : ℝ × ℝ → E} (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in l₀..p.2, H (p.1, s)) (Icc a b ×ˢ Icc c d) := by
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hH
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have huc := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hH)
  let L : ℝ := d - c + 1
  have hL : 0 < L := by have := hl₀.1.trans hl₀.2; dsimp [L]; linarith
  obtain ⟨η₁, hη₁, hH_uc⟩ := huc (ε / (2 * L)) (div_pos hε (by positivity))
  let η₂ : ℝ := ε / (2 * (M + 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
  have hη₂ : 0 < η₂ := div_pos hε (by positivity)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun q hq hdist ↦ ?_⟩
  have hHslice : ∀ r ∈ Icc a b, ∀ s₁ ∈ Icc c d, ∀ s₂ ∈ Icc c d,
      IntervalIntegrable (fun s ↦ H (r, s)) volume s₁ s₂ := fun r hr s₁ hs₁ s₂ hs₂ ↦
    (hH.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨hr, (convex_Icc c d).ordConnected.uIcc_subset hs₁ hs₂ hs⟩).intervalIntegrable (μ := volume)
  have hsplit : (∫ s in l₀..q.2, H (q.1, s)) - (∫ s in l₀..p.2, H (p.1, s)) =
      (∫ s in l₀..p.2, (H (q.1, s) - H (p.1, s))) + (∫ s in p.2..q.2, H (q.1, s)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hHslice q.1 hq.1 l₀ hl₀ p.2 hp.2) (hHslice q.1 hq.1 p.2 hp.2 q.2 hq.2),
      intervalIntegral.integral_sub (hHslice q.1 hq.1 l₀ hl₀ p.2 hp.2)
        (hHslice p.1 hp.1 l₀ hl₀ p.2 hp.2)]
    abel
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖∫ s in l₀..p.2, (H (q.1, s) - H (p.1, s))‖ ≤ (ε / (2 * L)) * |p.2 - l₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ H (q.1, s) - H (p.1, s)) (a := l₀) (b := p.2) (C := ε / (2 * L)) fun s hs ↦ by
        have hsI : s ∈ Icc c d :=
          (convex_Icc c d).ordConnected.uIcc_subset hl₀ hp.2 (Set.uIoc_subset_uIcc hs)
        have hd : dist (q.1, s) (p.1, s) < η₁ := max_lt
          ((dist_fst_le_dist q p).trans_lt (hdist.trans_le (min_le_left _ _))) (by simpa using hη₁)
        have hlt := hH_uc (q.1, s) ⟨hq.1, hsI⟩ (p.1, s) ⟨hp.1, hsI⟩ hd
        rw [dist_eq_norm] at hlt; exact hlt.le
  have hlen : |p.2 - l₀| ≤ d - c := by
    rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hl₀.1, hl₀.2]
  have hterm1' : ‖∫ s in l₀..p.2, (H (q.1, s) - H (p.1, s))‖ < ε / 2 :=
    hterm1.trans_lt <| calc
      (ε / (2 * L)) * |p.2 - l₀| ≤ (ε / (2 * L)) * (d - c) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ < (ε / (2 * L)) * L := mul_lt_mul_of_pos_left (by dsimp [L]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hL.ne']
  have hterm2 : ‖∫ s in p.2..q.2, H (q.1, s)‖ ≤ M * |q.2 - p.2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ H (q.1, s)) (a := p.2) (b := q.2) (C := M) fun s hs ↦
        hM (q.1, s) ⟨hq.1, (convex_Icc c d).ordConnected.uIcc_subset hp.2 hq.2
          (Set.uIoc_subset_uIcc hs)⟩
  have hterm2' : ‖∫ s in p.2..q.2, H (q.1, s)‖ < ε / 2 := by
    have hq2p2 : |q.2 - p.2| < η₂ := by
      simpa [Real.dist_eq] using (dist_snd_le_dist q p).trans_lt (hdist.trans_le (min_le_right _ _))
    calc ‖∫ s in p.2..q.2, H (q.1, s)‖ ≤ M * |q.2 - p.2| := hterm2
      _ ≤ (M + 1) * |q.2 - p.2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * η₂ := mul_lt_mul_of_pos_left hq2p2 (by positivity)
      _ = ε / 2 := by dsimp [η₂]; field_simp
  exact (norm_add_le _ _).trans_lt ((add_lt_add hterm1' hterm2').trans_eq (by ring))

/-- Joint continuity on a compact rectangle of a Banach-valued horizontal interval integral. -/
theorem continuousOn_horizontalIntegral_rect_banach {a b c d r₀ : ℝ} (hr₀ : r₀ ∈ Icc a b)
    {H : ℝ × ℝ → E} (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in r₀..p.1, H (t, p.2)) (Icc a b ×ˢ Icc c d) :=
  (continuousOn_verticalIntegral_rect_banach hr₀
    (hH.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)).comp
    continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- Fubini swap of Banach-valued iterated interval integrals for a jointly continuous function on
a compact rectangle. -/
theorem intervalIntegral_swap_of_continuousOn_banach {a b c d r₀ r l₀ l : ℝ}
    (hr₀ : r₀ ∈ Icc a b) (hr : r ∈ Icc a b) (hl₀ : l₀ ∈ Icc c d) (hl : l ∈ Icc c d)
    {H : ℝ × ℝ → E} (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) :
    (∫ t in r₀..r, ∫ s in l₀..l, H (t, s)) = ∫ s in l₀..l, ∫ t in r₀..r, H (t, s) := by
  have hIntIoc : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ y₁ ∈ Icc c d, ∀ y₂ ∈ Icc c d,
      Integrable H ((volume.restrict (Ioc x₁ x₂)).prod (volume.restrict (Ioc y₁ y₂))) := by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂; rw [Measure.prod_restrict]
    exact (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx₁.1 hx₂.2))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hy₁.1 hy₂.2)))
  have hswap_ioc : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ y₁ ∈ Icc c d, ∀ y₂ ∈ Icc c d,
      (∫ t in Ioc x₁ x₂, ∫ s in Ioc y₁ y₂, H (t, s)) =
        ∫ s in Ioc y₁ y₂, ∫ t in Ioc x₁ x₂, H (t, s) := fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ ↦
    MeasureTheory.integral_integral_swap (hIntIoc x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂)
  simp only [intervalIntegral]
  rw [integral_sub (hIntIoc r₀ hr₀ r hr l₀ hl₀ l hl).integral_prod_left
        (hIntIoc r₀ hr₀ r hr l hl l₀ hl₀).integral_prod_left,
    integral_sub (hIntIoc r hr r₀ hr₀ l₀ hl₀ l hl).integral_prod_left
        (hIntIoc r hr r₀ hr₀ l hl l₀ hl₀).integral_prod_left,
    integral_sub (hIntIoc r₀ hr₀ r hr l₀ hl₀ l hl).integral_prod_right
        (hIntIoc r hr r₀ hr₀ l₀ hl₀ l hl).integral_prod_right,
    integral_sub (hIntIoc r₀ hr₀ r hr l hl l₀ hl₀).integral_prod_right
        (hIntIoc r hr r₀ hr₀ l hl l₀ hl₀).integral_prod_right,
    hswap_ioc r₀ hr₀ r hr l₀ hl₀ l hl, hswap_ioc r₀ hr₀ r hr l hl l₀ hl₀,
    hswap_ioc r hr r₀ hr₀ l₀ hl₀ l hl, hswap_ioc r hr r₀ hr₀ l hl l₀ hl₀]
  abel

/-- Differentiation under the vertical interval integral for a Banach-valued function
on `I ×ˢ J`. -/
theorem hasDerivAt_verticalIntegral_fst_of_hasDerivAt_banach {I J : Set ℝ}
    (hI : IsOpen I) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {R Rx : ℝ × ℝ → E} (hR : ContinuousOn R (I ×ˢ J)) (hRx : ContinuousOn Rx (I ×ˢ J))
    (hdiff : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ R (x, p.2)) (Rx p) p.1)
    {r l : ℝ} (hr : r ∈ I) (hl : l ∈ J) :
    HasDerivAt (fun x ↦ ∫ s in l₀..l, R (x, s)) (∫ s in l₀..l, Rx (r, s)) r := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hr)
  have hK_sub : Metric.closedBall r (ε / 2) ×ˢ Set.uIcc l₀ l ⊆ I ×ˢ J := fun q hq ↦
    ⟨hball (Metric.closedBall_subset_ball (half_lt_self hε) hq.1),
      hJc.ordConnected.uIcc_subset hl₀ hl hq.2⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r (ε / 2)).prod isCompact_uIcc)
    |>.exists_bound_of_continuousOn (hRx.mono hK_sub)
  have hslice : ∀ {x : ℝ}, x ∈ I → ∀ {W : ℝ × ℝ → E}, ContinuousOn W (I ×ˢ J) →
      ContinuousOn (fun s ↦ W (x, s)) (Set.uIcc l₀ l) := fun {_} hx {_} hW ↦
    hW.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨hx, hJc.ordConnected.uIcc_subset hl₀ hl hs⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x s ↦ R (x, s)) (F' := fun x s ↦ Rx (x, s)) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds r (half_pos hε)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [hI.mem_nhds hr] with x hx
    exact ((hslice hx hR).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice hr hR).intervalIntegrable (μ := volume)
  · exact ((hslice hr hRx).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun s hs x hx ↦ hC (x, s) ⟨hx, Set.uIoc_subset_uIcc hs⟩
  · exact Filter.Eventually.of_forall fun s hs x hx ↦
      hdiff (x, s) (hK_sub ⟨hx, Set.uIoc_subset_uIcc hs⟩)

/-- Fundamental Theorem of Calculus for the upper limit of a vertical interval integral. -/
theorem hasDerivAt_verticalIntegral_snd_banach [CompleteSpace E] {I J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) {l₀ : ℝ} (hl₀ : l₀ ∈ J)
    {R : ℝ × ℝ → E} (hR : ContinuousOn R (I ×ˢ J)) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasDerivAt (fun y ↦ ∫ s in l₀..y, R (p.1, s)) (R p) p.2 := by
  have hslice : ContinuousOn (fun s ↦ R (p.1, s)) J :=
    hR.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hp.1, hs⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hslice.mono (hJc.ordConnected.uIcc_subset hl₀ hp.2)).intervalIntegrable (μ := volume))
    (hslice.stronglyMeasurableAtFilter hJ p.2 hp.2) (hslice.continuousAt (hJ.mem_nhds hp.2))

/-- Fundamental Theorem of Calculus for the upper limit of a horizontal interval integral. -/
theorem hasDerivAt_horizontalIntegral_fst_banach [CompleteSpace E] {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    {R : ℝ × ℝ → E} (hR : ContinuousOn R (I ×ˢ J)) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasDerivAt (fun x ↦ ∫ t in r₀..x, R (t, p.2)) (R p) p.1 := by
  have hslice : ContinuousOn (fun t ↦ R (t, p.2)) I :=
    hR.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hp.2⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hslice.mono (hIc.ordConnected.uIcc_subset hr₀ hp.1)).intervalIntegrable (μ := volume))
    (hslice.stronglyMeasurableAtFilter hI p.1 hp.1) (hslice.continuousAt (hI.mem_nhds hp.1))

end BanachHelpers

end TauCeti.PDE

end
