/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ModulationAveraging

import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Grönwall Stability and $O(\varepsilon\eta)$ Averaging Error Estimates

Quantitative single-orbit and two-orbit Lipschitz stability bounds comparing solutions of slow
modulated differential equations $y'(t) = \varepsilon N(t, y(t))$ and smooth-kernel temporally
averaged modulation equations $z'(t) = \varepsilon N_\eta(t, z(t))$ on Banach spaces:

1. **Grönwall trajectory stability**: exponential initial-data divergence bound
   `‖y t - z t‖ ≤ ‖y 0 - z 0‖ * exp (ε K t)` inside any subset `S`.
2. **Time-shift averaging defect estimates**: sharp $O(\eta)$ bounds on
   `‖∫₀ᵗ (N(τ, g(τ)) - N_η(τ, g(τ))) dτ‖` and on the two-trajectory defect difference without
   requiring time differentiation (`∂₁ N`).
3. **First-order averaging error and initial-data Lipschitz bounds**: single-orbit
   $O(\varepsilon\eta)$ averaging error on `[0, T]`, initial-data Lipschitz continuity on convex
   `S`, and direct specializations to `TauCeti.timeDependentFlow`.

## Main results

- **Grönwall stability**: `NumericalAnalysis.norm_sub_le_exp_of_hasDerivAt`.
- **Time-shift averaging defects**: `NumericalAnalysis.integral_sub_averaged_bound`,
  `NumericalAnalysis.integral_sub_averaged_diff_bound`.
- **Single-orbit and two-orbit averaging error bounds**:
  `NumericalAnalysis.norm_sub_averaged_le_of_hasDerivAt`,
  `NumericalAnalysis.norm_sub_averaged_diff_le_of_hasDerivAt`.
- **Global flow specializations**:
  `NumericalAnalysis.norm_timeDependentFlow_sub_averaged_le`,
  `NumericalAnalysis.norm_timeDependentFlow_averaged_diff_le`.

## References

- J. A. Sanders, F. Verhulst, and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  2nd ed., Applied Mathematical Sciences, vol. 59, Springer, New York, 2007,
  doi:10.1007/978-0-387-48918-6.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics,
  vol. 31, Springer-Verlag, Berlin, 2002, doi:10.1007/978-3-662-05018-7.
* Juliane Rosemeier, Terry Haut, Beth Wingate, *Multi-level Parareal algorithm with Averaging
  for Oscillatory Problems*, arXiv:2211.17239 (2022) (source licensed under CC BY 4.0).

## Tags

numerical analysis, time integration, averaging, Gronwall inequality, modulation equations
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace NumericalAnalysis

section AveragingStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Helper bounding `(f x - f x') - (f y - f y')` via integral remainder over `[0, 1]` from
Lipschitz spatial Fréchet derivatives `‖D x‖ ≤ M₁` and `‖D x - D y‖ ≤ M₂ * ‖x - y‖` on a convex
set `S`. -/
private lemma norm_sub_sub_sub_le_of_hasFDerivAt {f : E → E} {D : E → E →L[ℝ] E} {S : Set E}
    (hS : Convex ℝ S) {M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf : ∀ z ∈ S, HasFDerivAt f (D z) z)
    (hD_cont : ContinuousOn D S)
    (hD_bnd : ∀ z ∈ S, ‖D z‖ ≤ M₁)
    (hD_lip : ∀ u ∈ S, ∀ v ∈ S, ‖D u - D v‖ ≤ M₂ * ‖u - v‖)
    {x x' y y' : E} (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ S) (hy' : y' ∈ S) :
    ‖(f x - f x') - (f y - f y')‖ ≤
      M₁ * ‖(x - x') - (y - y')‖ + M₂ * (‖x - y‖ + ‖x' - y'‖) * ‖y - y'‖ := by
  have hseg_mem : ∀ {a b : E}, a ∈ S → b ∈ S → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      a + θ • (b - a) ∈ S := fun {a b} ha hb θ hθ ↦ by
    have hconv := hS ha hb (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    convert hconv using 1
    module
  have seg_rep : ∀ {a b : E}, a ∈ S → b ∈ S →
      f b - f a = ∫ θ in (0 : ℝ)..1, D (a + θ • (b - a)) (b - a) := by
    intro a b ha hb
    let γ : ℝ → E := fun θ ↦ a + θ • (b - a)
    have hderiv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ f (γ s)) (D (γ θ) (b - a)) θ := fun θ hθ ↦ by
      have hγd : HasDerivAt γ (b - a) θ := by
        simpa [γ] using ((hasDerivAt_id' θ).smul_const (b - a)).const_add a
      exact (hf (γ θ) (hseg_mem ha hb θ hθ)).comp_hasDerivAt θ hγd
    have hcont : ContinuousOn (fun θ ↦ D (γ θ) (b - a)) (Set.Icc (0 : ℝ) 1) := by
      have hγc : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.add (continuousOn_id.smul continuousOn_const)
      exact (hD_cont.comp hγc fun θ hθ ↦ hseg_mem ha hb θ hθ).clm_apply continuousOn_const
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hderiv θ (by simpa using hθ)) (hcont.intervalIntegrable_of_Icc zero_le_one)
    simpa [γ] using hint.symm
  rw [seg_rep hx' hx, seg_rep hy' hy]
  have hint_x : IntervalIntegrable (fun θ ↦ D (x' + θ • (x - x')) (x - x')) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((hD_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
        fun θ hθ ↦ hseg_mem hx' hx θ hθ).clm_apply continuousOn_const)
  have hint_y : IntervalIntegrable (fun θ ↦ D (y' + θ • (y - y')) (y - y')) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((hD_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
        fun θ hθ ↦ hseg_mem hy' hy θ hθ).clm_apply continuousOn_const)
  rw [← intervalIntegral.integral_sub hint_x hint_y]
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖D (x' + θ • (x - x')) (x - x') - D (y' + θ • (y - y')) (y - y')‖ ≤
        M₁ * ‖(x - x') - (y - y')‖ + M₂ * (‖x - y‖ + ‖x' - y'‖) * ‖y - y'‖ := by
    intro θ hθ
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hθ
    have hmem_x : x' + θ • (x - x') ∈ S := hseg_mem hx' hx θ hθ_mem
    have hmem_y : y' + θ • (y - y') ∈ S := hseg_mem hy' hy θ hθ_mem
    have hsplit : D (x' + θ • (x - x')) (x - x') - D (y' + θ • (y - y')) (y - y') =
        D (x' + θ • (x - x')) ((x - x') - (y - y')) +
          (D (x' + θ • (x - x')) - D (y' + θ • (y - y'))) (y - y') := by
      simp only [map_sub, sub_apply]
      abel
    rw [hsplit]
    have h1 : ‖D (x' + θ • (x - x')) ((x - x') - (y - y'))‖ ≤ M₁ * ‖(x - x') - (y - y')‖ :=
      ((D _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD_bnd _ hmem_x) (norm_nonneg _))
    have hpt_dist : ‖(x' + θ • (x - x')) - (y' + θ • (y - y'))‖ ≤ ‖x - y‖ + ‖x' - y'‖ := by
      have hid : (x' + θ • (x - x')) - (y' + θ • (y - y')) =
          (1 - θ) • (x' - y') + θ • (x - y) := by module
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ_mem.2),
        Real.norm_of_nonneg hθ_mem.1]
      have h1_le : (1 - θ) * ‖x' - y'‖ ≤ ‖x' - y'‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ_mem.1])
      have h2_le : θ * ‖x - y‖ ≤ ‖x - y‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hθ_mem.2
      linarith
    have h2 : ‖(D (x' + θ • (x - x')) - D (y' + θ • (y - y'))) (y - y')‖ ≤
        M₂ * (‖x - y‖ + ‖x' - y'‖) * ‖y - y'‖ := by
      refine ((_ : E →L[ℝ] E).le_opNorm _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (hD_lip _ hmem_x _ hmem_y).trans (mul_le_mul_of_nonneg_left hpt_dist hM₂)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Eventually.of_forall hle) intervalIntegrable_const).trans_eq (by simp)

omit [CompleteSpace E] in
/-- Grönwall stability of a differential inequality `HasDerivAt y (ε • N t (y t)) t` vs
`HasDerivAt z (ε • N t (z t)) t` on `[0, T]` inside `S`. -/
theorem norm_sub_le_exp_of_hasDerivAt {N : ℝ → E → E} {S : Set E} {T ε K : ℝ}
    (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hlip : ∀ τ ∈ Set.Icc 0 T, ∀ x ∈ S, ∀ y ∈ S, ‖N τ x - N τ y‖ ≤ K * ‖x - y‖)
    {y z : ℝ → E}
    (hy_mem : ∀ τ ∈ Set.Icc 0 T, y τ ∈ S) (hz_mem : ∀ τ ∈ Set.Icc 0 T, z τ ∈ S)
    (hy : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y (ε • N τ (y τ)) τ)
    (hz : ∀ τ ∈ Set.Icc 0 T, HasDerivAt z (ε • N τ (z τ)) τ) :
    ∀ t ∈ Set.Icc 0 T, ‖y t - z t‖ ≤ ‖y 0 - z 0‖ * Real.exp (ε * K * t) := by
  intro t ht
  have ht₀ : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hgb := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun τ ↦ y τ - z τ) (f' := fun τ ↦ ε • (N τ (y τ) - N τ (z τ)))
    (K := ε * K) (ε := 0) ht₀
    (fun τ hτ ↦ (((hy τ hτ).sub (hz τ hτ)).congr_deriv (smul_sub _ _ _).symm).hasDerivWithinAt)
    le_rfl (fun τ hτ ↦ by
      rw [norm_smul, Real.norm_of_nonneg hε, add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip τ hτ (y τ) (hy_mem τ hτ) (z τ) (hz_mem τ hτ)) hε)
    t ht
  simpa [gronwallBound_ε0, abs_of_nonneg ht.1, mul_assoc] using hgb

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma intervalIntegrable_shift_comp {F : Type*} [TopologicalSpace F]
    {f : ℝ → F → E} {S : Set F} {T η s : ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × F ↦ f p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    {g : ℝ → F} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hs1 : -η / 2 ≤ s) (hs2 : s ≤ η / 2) :
    IntervalIntegrable (fun τ ↦ f (τ + s) (g τ)) volume 0 t := by
  refine ContinuousOn.intervalIntegrable_of_Icc ht0 ?_
  refine hf_cont.comp ((continuousOn_id.add continuousOn_const).prodMk
    (hg_cont.mono (Set.Icc_subset_Icc le_rfl htT))) fun τ hτ ↦ ?_
  dsimp only
  simp only [Pi.add_apply, id_eq]
  exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hg_mem τ ⟨hτ.1, hτ.2.trans htT⟩⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma intervalIntegrable_comp {F : Type*} [TopologicalSpace F]
    {f : ℝ → F → E} {S : Set F} {T η : ℝ} (hη : 0 ≤ η)
    (hf_cont : ContinuousOn (fun p : ℝ × F ↦ f p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    {g : ℝ → F} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun τ ↦ f τ (g τ)) volume 0 t := by
  simpa only [add_zero] using intervalIntegrable_shift_comp (s := 0) hf_cont hg_cont hg_mem
    ht0 htT (by linarith) (by linarith)

omit [CompleteSpace E] in
private lemma avg_shift_integral_sub_eq {F : Type*} {f : ℝ → F → E} {g : ℝ → F} {t s : ℝ}
    (ht0 : 0 ≤ t) (hs : |s| ≤ t)
    (hf1 : IntervalIntegrable (fun τ ↦ f (τ + s) (g τ)) volume 0 t)
    (hf2 : IntervalIntegrable (fun τ ↦ f τ (g τ)) volume 0 t)
    (hfs_pos : 0 ≤ s → IntervalIntegrable (fun u ↦ f u (g (u - s))) volume s t)
    (hfs_neg : s < 0 → IntervalIntegrable (fun u ↦ f u (g (u - s))) volume 0 (t + s)) :
    (∫ τ in (0 : ℝ)..t, f (τ + s) (g τ)) - (∫ τ in (0 : ℝ)..t, f τ (g τ)) =
      if 0 ≤ s then
        (∫ τ in (t - s)..t, f (τ + s) (g τ)) - (∫ u in (0 : ℝ)..s, f u (g u)) +
          ∫ u in s..t, (f u (g (u - s)) - f u (g u))
      else
        (∫ τ in (0 : ℝ)..(-s), f (τ + s) (g τ)) - (∫ u in (t + s)..t, f u (g u)) +
          ∫ u in (0 : ℝ)..(t + s), (f u (g (u - s)) - f u (g u)) := by
  by_cases hs0 : 0 ≤ s
  · simp only [hs0, ↓reduceIte]
    have hst : s ≤ t := (le_abs_self s).trans hs
    have hu_t : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht0
    have h1 : ∫ τ in (0 : ℝ)..t, f (τ + s) (g τ) =
        (∫ τ in (0 : ℝ)..(t - s), f (τ + s) (g τ)) +
          ∫ τ in (t - s)..t, f (τ + s) (g τ) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact hf1.mono_set (Set.uIcc_subset_uIcc_left (hu_t ▸ ⟨by linarith, by linarith⟩))
      · exact hf1.mono_set (Set.uIcc_subset_uIcc_right (hu_t ▸ ⟨by linarith, by linarith⟩))
    have hshift : ∫ τ in (0 : ℝ)..(t - s), f (τ + s) (g τ) =
        ∫ u in s..t, f u (g (u - s)) := by
      have hc := intervalIntegral.integral_comp_add_right (fun u ↦ f u (g (u - s))) s
        (a := (0 : ℝ)) (b := t - s)
      simpa [zero_add, sub_add_cancel, add_sub_cancel_right] using hc
    have h2 : ∫ u in (0 : ℝ)..t, f u (g u) =
        (∫ u in (0 : ℝ)..s, f u (g u)) + ∫ u in s..t, f u (g u) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact hf2.mono_set (Set.uIcc_subset_uIcc_left (hu_t ▸ ⟨hs0, hst⟩))
      · exact hf2.mono_set (Set.uIcc_subset_uIcc_right (hu_t ▸ ⟨hs0, hst⟩))
    have hsub_int : (∫ u in s..t, f u (g (u - s))) - (∫ u in s..t, f u (g u)) =
        ∫ u in s..t, (f u (g (u - s)) - f u (g u)) :=
      (intervalIntegral.integral_sub (hfs_pos hs0)
        (hf2.mono_set (Set.uIcc_subset_uIcc_right (hu_t ▸ ⟨hs0, hst⟩)))).symm
    rw [h1, hshift, h2, ← hsub_int]; abel
  · simp only [hs0, ↓reduceIte]
    have hsn : s < 0 := lt_of_not_ge hs0
    have hrt : -s ≤ t := (neg_le_abs s).trans hs
    have hu_t : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht0
    have h1 : ∫ τ in (0 : ℝ)..t, f (τ + s) (g τ) =
        (∫ τ in (0 : ℝ)..(-s), f (τ + s) (g τ)) +
          ∫ τ in (-s)..t, f (τ + s) (g τ) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact hf1.mono_set (Set.uIcc_subset_uIcc_left (hu_t ▸ ⟨by linarith, hrt⟩))
      · exact hf1.mono_set (Set.uIcc_subset_uIcc_right (hu_t ▸ ⟨by linarith, hrt⟩))
    have hshift : ∫ τ in (-s)..t, f (τ + s) (g τ) =
        ∫ u in (0 : ℝ)..(t + s), f u (g (u - s)) := by
      have hc := intervalIntegral.integral_comp_add_right (fun u ↦ f u (g (u - s))) s
        (a := -s) (b := t)
      simpa [neg_add_cancel, add_sub_cancel_right] using hc
    have h2 : ∫ u in (0 : ℝ)..t, f u (g u) =
        (∫ u in (0 : ℝ)..(t + s), f u (g u)) + ∫ u in (t + s)..t, f u (g u) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact hf2.mono_set (Set.uIcc_subset_uIcc_left (hu_t ▸ ⟨by linarith, by linarith⟩))
      · exact hf2.mono_set (Set.uIcc_subset_uIcc_right (hu_t ▸ ⟨by linarith, by linarith⟩))
    have hsub_int : (∫ u in (0 : ℝ)..(t + s), f u (g (u - s))) -
          (∫ u in (0 : ℝ)..(t + s), f u (g u)) =
        ∫ u in (0 : ℝ)..(t + s), (f u (g (u - s)) - f u (g u)) :=
      (intervalIntegral.integral_sub (hfs_neg hsn)
        (hf2.mono_set (Set.uIcc_subset_uIcc_left (hu_t ▸ ⟨by linarith, by linarith⟩)))).symm
    rw [h1, hshift, h2, ← hsub_int]; abel

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma intervalIntegrable_shifted_comp {F : Type*} [TopologicalSpace F]
    {f : ℝ → F → E} {S : Set F} {T η s : ℝ} (hη : 0 ≤ η)
    (hcont : ContinuousOn (fun p : ℝ × F ↦ f p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    {g : ℝ → F} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hbT : b ≤ T) (has : 0 ≤ a - s) (hbs : b - s ≤ T) :
    IntervalIntegrable (fun u ↦ f u (g (u - s))) volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  have hcomp_g : ContinuousOn (fun u ↦ (u, g (u - s))) (Set.Icc a b) :=
    continuousOn_id.prodMk (hg_cont.comp (continuousOn_id.sub continuousOn_const) fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  refine hcont.comp hcomp_g fun u hu ↦ ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  exact hg_mem (u - s) ⟨by linarith [hu.1], by linarith [hu.2]⟩

omit [CompleteSpace E] in
private lemma norm_bump_shift_integral_sub_le {F : Type*} [TopologicalSpace F]
    {f : ℝ → F → E} {S : Set F} {T η A B : ℝ}
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_cont : ContinuousOn (fun p : ℝ × F ↦ f p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    {g : ℝ → F} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    (hf_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ τ' ∈ Set.Icc 0 T, ‖f τ (g τ')‖ ≤ A)
    (hf_lip : ∀ r ∈ Set.Icc (-η / 2) (T + η / 2),
      ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T, ‖f r (g τ₁) - f r (g τ₂)‖ ≤ B * |τ₁ - τ₂|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖∫ u in (-1 / 2 : ℝ)..(1 / 2),
        avgBump u • ((∫ τ in (0 : ℝ)..t, f τ (g τ)) -
          ∫ τ in (0 : ℝ)..t, f (τ + η * u) (g τ))‖ ≤
      A * η + (1 / 2 : ℝ) * B * t * η := by
  -- Step 1: Reusable bounds for shifted boundary intervals and interior Lipschitz differences.
  have hconst_bnd : ∀ {a b r : ℝ}, a ≤ b → 0 ≤ a → b ≤ T → |r| ≤ η / 2 →
      ‖∫ τ in a..b, f (τ + r) (g τ)‖ ≤ A * (b - a) := by
    intro a b r hab ha0 hbT hr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := A) (f := fun τ ↦ f (τ + r) (g τ)) fun τ hτ ↦ by
        rw [Set.uIoc_of_le hab] at hτ
        exact hf_bnd _
          ⟨by linarith [hτ.1, neg_le_abs r], by linarith [hτ.2, le_abs_self r]⟩ _
          ⟨by linarith [hτ.1], hτ.2.trans hbT⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have hdiff_int_bnd : ∀ {a b s : ℝ}, a ≤ b → 0 ≤ a → b ≤ T → 0 ≤ a - s → b - s ≤ T →
      b - a ≤ t → |s| ≤ η / 2 →
      ‖∫ r in a..b, (f r (g (r - s)) - f r (g r))‖ ≤ (1 / 2 : ℝ) * B * t * η := by
    intro a b s hab ha0 hbT has hbs hlen hs_abs
    have hbnd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := B * |s|) (f := fun r ↦ f r (g (r - s)) - f r (g r)) fun r hr ↦ by
        rw [Set.uIoc_of_le hab] at hr
        have hr_mem : r ∈ Set.Icc 0 T := ⟨by linarith [hr.1], hr.2.trans hbT⟩
        have hrs_mem : r - s ∈ Set.Icc 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hgl := hf_lip r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (r - s) hrs_mem r hr_mem
        rwa [show r - s - r = -s by ring, abs_neg] at hgl
    refine hbnd_int.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    calc B * |s| * (b - a) ≤ B * (η / 2) * t :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_abs hB) hlen (sub_nonneg.mpr hab)
            (mul_nonneg hB (by positivity))
      _ = (1 / 2 : ℝ) * B * t * η := by ring
  -- Step 2: Pointwise shift bound for each u ∈ (-1/2, 1/2], splitting |s| ≤ t vs t < |s|.
  have hf2 : IntervalIntegrable (fun τ ↦ f τ (g τ)) volume 0 t :=
    intervalIntegrable_comp hη.le hf_cont hg_cont hg_mem ht.1 ht.2
  have hshift_bnd : ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      ‖avgBump u • ((∫ τ in (0 : ℝ)..t, f τ (g τ)) -
        ∫ τ in (0 : ℝ)..t, f (τ + η * u) (g τ))‖ ≤
        avgBump u * (A * η + (1 / 2 : ℝ) * B * t * η) := by
    intro u hu
    have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    set s : ℝ := η * u
    have hs_abs : |s| ≤ η / 2 := by rw [abs_mul, abs_of_pos hη]; nlinarith
    have h0_abs : |(0 : ℝ)| ≤ η / 2 := by rw [abs_zero]; positivity
    rw [norm_smul, Real.norm_of_nonneg (avgBump_nonneg u)]
    refine mul_le_mul_of_nonneg_left ?_ (avgBump_nonneg u)
    rw [norm_sub_rev]
    by_cases hst : |s| ≤ t
    · have hf1 : IntervalIntegrable (fun τ ↦ f (τ + s) (g τ)) volume 0 t :=
        intervalIntegrable_shift_comp hf_cont hg_cont hg_mem ht.1 ht.2
          (by linarith [neg_le_abs s]) (by linarith [le_abs_self s])
      have hfs_pos : 0 ≤ s → IntervalIntegrable (fun r ↦ f r (g (r - s))) volume s t :=
        fun hs0 ↦ intervalIntegrable_shifted_comp hη.le hf_cont hg_cont hg_mem
          ((le_abs_self s).trans hst) hs0 ht.2 (by linarith) (by linarith [ht.2, hs0])
      have hfs_neg : s < 0 → IntervalIntegrable (fun r ↦ f r (g (r - s))) volume 0 (t + s) :=
        fun hsn ↦ intervalIntegrable_shifted_comp hη.le hf_cont hg_cont hg_mem
          (by linarith [(neg_le_abs s).trans hst]) le_rfl (by linarith [ht.2]) (by linarith)
          (by linarith [ht.2])
      rw [avg_shift_integral_sub_eq ht.1 hst hf1 hf2 hfs_pos hfs_neg]
      by_cases hs0 : 0 ≤ s
      · simp only [hs0, ↓reduceIte]
        have hs_t : s ≤ t := (le_abs_self s).trans hst
        have hb1 : ‖∫ τ in (t - s)..t, f (τ + s) (g τ)‖ ≤ A * s := by
          simpa only [sub_sub_cancel] using
            hconst_bnd (a := t - s) (b := t) (r := s) (by linarith) (by linarith) ht.2 hs_abs
        have hb2 : ‖∫ r in (0 : ℝ)..s, f r (g r)‖ ≤ A * s := by
          simpa only [add_zero, sub_zero] using
            hconst_bnd (a := 0) (b := s) (r := 0) hs0 le_rfl (hs_t.trans ht.2) h0_abs
        have hb3 := hdiff_int_bnd (a := s) (b := t) (s := s) hs_t hs0 ht.2
          (by linarith) (by linarith [ht.2]) (by linarith) hs_abs
        have hs_half : 2 * A * s ≤ A * η := by
          have := (le_abs_self s).trans hs_abs; nlinarith
        exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hb3)).trans (by linarith)
      · simp only [hs0, ↓reduceIte]
        have hrt : -s ≤ t := (neg_le_abs s).trans hst
        have hb1 : ‖∫ τ in (0 : ℝ)..(-s), f (τ + s) (g τ)‖ ≤ A * (-s) := by
          simpa only [sub_zero] using
            hconst_bnd (a := 0) (b := -s) (r := s) (by linarith) le_rfl (hrt.trans ht.2) hs_abs
        have hb2 : ‖∫ r in (t + s)..t, f r (g r)‖ ≤ A * (-s) := by
          simpa only [add_zero, show t - (t + s) = -s by ring] using
            hconst_bnd (a := t + s) (b := t) (r := 0) (by linarith) (by linarith) ht.2 h0_abs
        have hb3 := hdiff_int_bnd (a := 0) (b := t + s) (s := s) (by linarith) le_rfl
          (by linarith [ht.2]) (by linarith) (by linarith [ht.2]) (by linarith) hs_abs
        have hs_half : 2 * A * (-s) ≤ A * η := by
          have := (neg_le_abs s).trans hs_abs; nlinarith
        exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hb3)).trans (by linarith)
    · have ht_lt : t < |s| := lt_of_not_ge hst
      have hb1 : ‖∫ τ in (0 : ℝ)..t, f (τ + s) (g τ)‖ ≤ A * t := by
        simpa only [sub_zero] using hconst_bnd (a := 0) (b := t) (r := s) ht.1 le_rfl ht.2 hs_abs
      have hb2 : ‖∫ τ in (0 : ℝ)..t, f τ (g τ)‖ ≤ A * t := by
        simpa only [add_zero, sub_zero] using
          hconst_bnd (a := 0) (b := t) (r := 0) ht.1 le_rfl ht.2 h0_abs
      have hextra : 0 ≤ (1 / 2 : ℝ) * B * t * η :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB) ht.1) hη.le
      exact (norm_sub_le _ _).trans (by nlinarith [ht.1, ht_lt, hs_abs, hA])
  -- Step 3: Integrate the pointwise bound against the unit-mass bump kernel.
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2)) (by norm_num) (Eventually.of_forall hshift_bnd)
    ((continuous_avgBump.mul_const _).intervalIntegrable _ _)
  exact hint_norm.trans_eq (by
    rw [intervalIntegral.integral_mul_const]
    simpa [one_div] using congrArg (· * (A * η + 1 / 2 * B * t * η)) integral_avgBump |>.trans
      (one_mul _))

omit [CompleteSpace E] in
private lemma hasDerivAt_lipschitzOn {f : ℝ → E} {T L : ℝ}
    (hf : ∀ τ ∈ Set.Icc 0 T, ∃ d, HasDerivAt f d τ ∧ ‖d‖ ≤ L) :
    ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T, ‖f τ₁ - f τ₂‖ ≤ L * |τ₁ - τ₂| := by
  intro τ₁ hτ₁ τ₂ hτ₂
  simpa only [Real.norm_eq_abs] using (convex_Icc 0 T).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ let ⟨_, hd, _⟩ := hf x hx; hd.differentiableAt)
    (fun x hx ↦ let ⟨d, hd, hdb⟩ := hf x hx; hd.deriv.symm ▸ hdb) hτ₂ hτ₁

/-- Time-shift integral defect bound between `N` and `averagedVecField N η` along any
`L`-Lipschitz trajectory `g` on `[0, T]` taking values in `S`. -/
theorem integral_sub_averaged_bound {N : ℝ → E → E} {S : Set E} {T η M K L : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ‖N τ x‖ ≤ M)
    (hlip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ∀ y ∈ S, ‖N τ x - N τ y‖ ≤ K * ‖x - y‖)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S)
    (hg_lip : ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T, ‖g τ₁ - g τ₂‖ ≤ L * |τ₁ - τ₂|) :
    ∀ t ∈ Set.Icc 0 T,
      ‖∫ τ in (0 : ℝ)..t, (N τ (g τ) - averagedVecField N η τ (g τ))‖ ≤
        M * η + (1 / 2 : ℝ) * K * L * t * η := by
  intro t ht
  rcases hη.eq_or_lt with rfl | hη_pos
  · have hzero : ∫ τ in (0 : ℝ)..t, (N τ (g τ) - averagedVecField N 0 τ (g τ)) = 0 := by
      refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
      simp
    rw [hzero, norm_zero]
    have ht0 : 0 ≤ t := ht.1
    positivity
  · have hN_int := intervalIntegrable_comp hη hcont hg_cont hg_mem ht.1 ht.2
    have hNavg_int := intervalIntegrable_averagedVecField_comp hη hcont hg_cont hg_mem ht.1 ht.2
    rw [intervalIntegral.integral_sub hN_int hNavg_int]
    obtain ⟨hFubini, hint_u2⟩ :=
      integral_averagedVecField_eq_integral_shift hη_pos hcont hg_cont hg_mem ht.1 ht.2
    have hN_rep : ∫ τ in (0 : ℝ)..t, N τ (g τ) =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u • ∫ τ in (0 : ℝ)..t, N τ (g τ) := by
      rw [intervalIntegral.integral_smul_const, integral_avgBump, one_smul]
    have hint_u1 : IntervalIntegrable
        (fun u ↦ avgBump u • ∫ τ in (0 : ℝ)..t, N τ (g τ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      (continuous_avgBump.smul continuous_const).intervalIntegrable _ _
    rw [hN_rep, hFubini, ← intervalIntegral.integral_sub hint_u1 hint_u2]
    have hrew : (fun u : ℝ ↦ avgBump u • (∫ τ in (0 : ℝ)..t, N τ (g τ)) -
          avgBump u • ∫ τ in (0 : ℝ)..t, N (τ + η * u) (g τ)) =
        fun u : ℝ ↦ avgBump u • ((∫ τ in (0 : ℝ)..t, N τ (g τ)) -
          ∫ τ in (0 : ℝ)..t, N (τ + η * u) (g τ)) := funext fun u ↦ (smul_sub _ _ _).symm
    rw [hrew]
    refine (norm_bump_shift_integral_sub_le (F := E) hη_pos hM (mul_nonneg hK hL) hcont
      hg_cont hg_mem (fun τ hτ τ' hτ' ↦ hbnd τ hτ _ (hg_mem τ' hτ'))
      (fun r hr τ₁ hτ₁ τ₂ hτ₂ ↦ (hlip r hr _ (hg_mem τ₁ hτ₁) _ (hg_mem τ₂ hτ₂)).trans
        ((mul_le_mul_of_nonneg_left (hg_lip τ₁ hτ₁ τ₂ hτ₂) hK).trans_eq
          (mul_assoc K L _).symm)) ht).trans_eq ?_
    ring

/-- Single-orbit $O(\varepsilon\eta)$ first-order averaging error estimate comparing solutions
`y' = ε • N t (y t)` and `z' = ε • averagedVecField N η t (z t)` on `[0, T]` inside `S`. -/
theorem norm_sub_averaged_le_of_hasDerivAt {N : ℝ → E → E} {S : Set E} {T ε η M K : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ‖N τ x‖ ≤ M)
    (hlip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ∀ y ∈ S, ‖N τ x - N τ y‖ ≤ K * ‖x - y‖)
    {y z : ℝ → E}
    (hy_mem : ∀ τ ∈ Set.Icc 0 T, y τ ∈ S) (hz_mem : ∀ τ ∈ Set.Icc 0 T, z τ ∈ S)
    (hy : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y (ε • N τ (y τ)) τ)
    (hz : ∀ τ ∈ Set.Icc 0 T, HasDerivAt z (ε • averagedVecField N η τ (z τ)) τ) :
    ∀ t ∈ Set.Icc 0 T,
      ‖y t - z t‖ ≤
        (‖y 0 - z 0‖ + ε * η * M * (1 + (1 / 2 : ℝ) * ε * K * T)) * Real.exp (ε * K * t) := by
  -- Step 1: Continuity and Lipschitz regularity of the reference trajectories y and z.
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := fun τ hτ ↦
    (hy τ hτ).continuousAt.continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := fun τ hτ ↦
    (hz τ hτ).continuousAt.continuousWithinAt
  have hz_lip : ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T, ‖z τ₁ - z τ₂‖ ≤ (ε * M) * |τ₁ - τ₂| :=
    hasDerivAt_lipschitzOn fun τ hτ ↦ ⟨ε • averagedVecField N η τ (z τ), hz τ hτ, by
      rw [norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left
        (norm_averagedVecField_le hcont hbnd hη (by linarith [hτ.1])
          (by linarith [hτ.2]) (hz_mem τ hτ)) hε⟩
  have hphi_cont : ContinuousOn (fun τ ↦ ‖y τ - z τ‖) (Set.Icc 0 T) :=
    (hy_cont.sub hz_cont).norm
  -- Step 2: Establish the integral Grönwall inequality via FTC and the averaging defect bound.
  have hgron : ∀ t ∈ Set.Icc 0 T,
      ‖y t - z t‖ ≤ (‖y 0 - z 0‖ + ε * η * M * (1 + (1 / 2 : ℝ) * ε * K * T)) +
        (ε * K) * ∫ τ in (0 : ℝ)..t, ‖y τ - z τ‖ := by
    intro t ht
    have hyN_int := intervalIntegrable_comp hη hcont hy_cont hy_mem ht.1 ht.2
    have hzN_int := intervalIntegrable_comp hη hcont hz_cont hz_mem ht.1 ht.2
    have hzNavg_int := intervalIntegrable_averagedVecField_comp hη hcont hz_cont hz_mem ht.1 ht.2
    have hftc : (y t - z t) - (y 0 - z 0) =
        ε • ∫ τ in (0 : ℝ)..t, (N τ (y τ) - averagedVecField N η τ (z τ)) := by
      rw [← intervalIntegral.integral_smul]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ y τ - z τ)
        (fun τ hτ ↦ ?_) ?_).symm
      · rw [Set.uIcc_of_le ht.1] at hτ
        have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
        exact ((hy τ hτT).sub (hz τ hτT)).congr_deriv (smul_sub _ _ _).symm
      · exact (hyN_int.sub hzNavg_int).smul ε
    have hrep : y t - z t = (y 0 - z 0) +
        ε • ((∫ τ in (0 : ℝ)..t, (N τ (y τ) - N τ (z τ))) +
          ∫ τ in (0 : ℝ)..t, (N τ (z τ) - averagedVecField N η τ (z τ))) := by
      rw [← intervalIntegral.integral_add (hyN_int.sub hzN_int) (hzN_int.sub hzNavg_int)]
      have heq_f : (fun τ ↦ (N τ (y τ) - N τ (z τ)) +
            (N τ (z τ) - averagedVecField N η τ (z τ))) =
          fun τ ↦ N τ (y τ) - averagedVecField N η τ (z τ) :=
        funext fun τ ↦ sub_add_sub_cancel _ _ _
      rw [heq_f, ← hftc]
      abel
    have hterm1 : ‖∫ τ in (0 : ℝ)..t, (N τ (y τ) - N τ (z τ))‖ ≤
        K * ∫ τ in (0 : ℝ)..t, ‖y τ - z τ‖ := by
      have hint_phi : IntervalIntegrable (fun τ ↦ K * ‖y τ - z τ‖) volume 0 t :=
        ((hphi_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).const_mul K).intervalIntegrable_of_Icc
          ht.1
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
        (Eventually.of_forall fun τ hτ ↦
          hlip τ ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩ _
            (hy_mem τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) _ (hz_mem τ ⟨hτ.1.le, hτ.2.trans ht.2⟩))
        hint_phi
      simpa [intervalIntegral.integral_const_mul] using hle
    have hterm2 : ‖∫ τ in (0 : ℝ)..t, (N τ (z τ) - averagedVecField N η τ (z τ))‖ ≤
        M * η + (1 / 2 : ℝ) * K * (ε * M) * T * η := by
      refine (integral_sub_averaged_bound hη hM hK (mul_nonneg hε hM) hcont hbnd hlip
        hz_cont hz_mem hz_lip t ht).trans ?_
      have ht_le : t ≤ T := ht.2
      gcongr
    rw [hrep]
    calc ‖(y 0 - z 0) + ε • ((∫ τ in (0 : ℝ)..t, (N τ (y τ) - N τ (z τ))) +
            ∫ τ in (0 : ℝ)..t, (N τ (z τ) - averagedVecField N η τ (z τ)))‖
        ≤ ‖y 0 - z 0‖ + ε * (‖∫ τ in (0 : ℝ)..t, (N τ (y τ) - N τ (z τ))‖ +
            ‖∫ τ in (0 : ℝ)..t, (N τ (z τ) - averagedVecField N η τ (z τ))‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hε]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (norm_add_le _ _) hε) _
      _ ≤ ‖y 0 - z 0‖ + ε * (K * (∫ τ in (0 : ℝ)..t, ‖y τ - z τ‖) +
            (M * η + (1 / 2 : ℝ) * K * (ε * M) * T * η)) := by gcongr
      _ = (‖y 0 - z 0‖ + ε * η * M * (1 + (1 / 2 : ℝ) * ε * K * T)) +
            (ε * K) * ∫ τ in (0 : ℝ)..t, ‖y τ - z τ‖ := by ring
  -- Step 3: Conclude by integral Grönwall's inequality.
  intro t ht
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hphi_cont.integrableOn_Icc
    (mul_nonneg hε hK) ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ hgron _ hs)
    ht (hgron t ht)
  simpa only [sub_zero] using hres

/-- Two-orbit shifted integral defect bound between `(N - N_η)` evaluated along `z₁` vs `z₂` on
`[0, T]` inside a convex set `S`, with zero `∂₁ N` dependence. -/
theorem integral_sub_averaged_diff_bound {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {S : Set E}
    (hS : Convex ℝ S) {T η K₁ K₂ D L₁ L₂ : ℝ}
    (hη : 0 ≤ η) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hD : 0 ≤ D) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ContinuousOn (DN τ) S)
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2),
      ∀ u ∈ S, ∀ v ∈ S, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    {z₁ z₂ : ℝ → E}
    (hz₁_cont : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂_cont : ContinuousOn z₂ (Set.Icc 0 T))
    (hz₁_mem : ∀ τ ∈ Set.Icc 0 T, z₁ τ ∈ S) (hz₂_mem : ∀ τ ∈ Set.Icc 0 T, z₂ τ ∈ S)
    (hz_diff : ∀ τ ∈ Set.Icc 0 T, ‖z₁ τ - z₂ τ‖ ≤ D)
    (hz₂_lip : ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T, ‖z₂ τ₁ - z₂ τ₂‖ ≤ L₂ * |τ₁ - τ₂|)
    (hdiff_lip : ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T,
      ‖(z₁ τ₁ - z₂ τ₁) - (z₁ τ₂ - z₂ τ₂)‖ ≤ L₁ * |τ₁ - τ₂|) :
    ∀ t ∈ Set.Icc 0 T,
      ‖∫ τ in (0 : ℝ)..t,
          ((N τ (z₁ τ) - averagedVecField N η τ (z₁ τ)) -
            (N τ (z₂ τ) - averagedVecField N η τ (z₂ τ)))‖ ≤
        (K₁ * D + (1 / 2 : ℝ) * (K₁ * L₁ + 2 * K₂ * D * L₂) * t) * η := by
  intro t ht
  have hlip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ∀ y ∈ S,
      ‖N τ x - N τ y‖ ≤ K₁ * ‖x - y‖ := fun τ hτ x hx y hy ↦
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hfderiv τ hτ w hw).hasFDerivWithinAt) (hDN_bnd τ hτ) hy hx
  rcases hη.eq_or_lt with rfl | hη_pos
  · have hzero : ∫ τ in (0 : ℝ)..t,
        ((N τ (z₁ τ) - averagedVecField N 0 τ (z₁ τ)) -
          (N τ (z₂ τ) - averagedVecField N 0 τ (z₂ τ))) = 0 := by
      refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
      simp
    rw [hzero, norm_zero]
    have ht0 : 0 ≤ t := ht.1
    positivity
  · -- Step 1: Package the difference map f(τ, (x₁, x₂)) = N τ x₁ - N τ x₂ along g = (z₁, z₂).
    have hN₁_int := intervalIntegrable_comp hη hcont hz₁_cont hz₁_mem ht.1 ht.2
    have hN₂_int := intervalIntegrable_comp hη hcont hz₂_cont hz₂_mem ht.1 ht.2
    have hNa₁_int := intervalIntegrable_averagedVecField_comp hη hcont hz₁_cont hz₁_mem ht.1 ht.2
    have hNa₂_int := intervalIntegrable_averagedVecField_comp hη hcont hz₂_cont hz₂_mem ht.1 ht.2
    let f : ℝ → E × E → E := fun τ p ↦ N τ p.1 - N τ p.2
    let g : ℝ → E × E := fun τ ↦ (z₁ τ, z₂ τ)
    have hf_cont : ContinuousOn (fun q : ℝ × (E × E) ↦ f q.1 q.2)
        (Set.Icc (-η / 2) (T + η / 2) ×ˢ (S ×ˢ S)) := by
      have h1 : ContinuousOn (fun q : ℝ × (E × E) ↦ (q.1, q.2.1))
          (Set.Icc (-η / 2) (T + η / 2) ×ˢ (S ×ˢ S)) :=
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      have h2 : ContinuousOn (fun q : ℝ × (E × E) ↦ (q.1, q.2.2))
          (Set.Icc (-η / 2) (T + η / 2) ×ˢ (S ×ˢ S)) :=
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      exact (hcont.comp h1 fun q hq ↦ ⟨hq.1, hq.2.1⟩).sub
        (hcont.comp h2 fun q hq ↦ ⟨hq.1, hq.2.2⟩)
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := hz₁_cont.prodMk hz₂_cont
    have hg_mem : ∀ τ ∈ Set.Icc 0 T, g τ ∈ S ×ˢ S := fun τ hτ ↦ ⟨hz₁_mem τ hτ, hz₂_mem τ hτ⟩
    -- Step 2: Apply Fubini to rewrite the defect difference as a bump-weighted time-shift integral.
    obtain ⟨hF1, hint_uS1⟩ :=
      integral_averagedVecField_eq_integral_shift hη_pos hcont hz₁_cont hz₁_mem ht.1 ht.2
    obtain ⟨hF2, hint_uS2⟩ :=
      integral_averagedVecField_eq_integral_shift hη_pos hcont hz₂_cont hz₂_mem ht.1 ht.2
    have hint_uN1 : IntervalIntegrable
        (fun u ↦ avgBump u • ∫ τ in (0 : ℝ)..t, N τ (z₁ τ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      (continuous_avgBump.smul continuous_const).intervalIntegrable _ _
    have hint_uN2 : IntervalIntegrable
        (fun u ↦ avgBump u • ∫ τ in (0 : ℝ)..t, N τ (z₂ τ)) volume (-1 / 2 : ℝ) (1 / 2) :=
      (continuous_avgBump.smul continuous_const).intervalIntegrable _ _
    have hrew_lhs :
        ∫ τ in (0 : ℝ)..t,
          ((N τ (z₁ τ) - averagedVecField N η τ (z₁ τ)) -
            (N τ (z₂ τ) - averagedVecField N η τ (z₂ τ))) =
          ∫ u in (-1 / 2 : ℝ)..(1 / 2),
            avgBump u • ((∫ τ in (0 : ℝ)..t, f τ (g τ)) -
              (∫ τ in (0 : ℝ)..t, f (τ + η * u) (g τ))) := by
      rw [intervalIntegral.integral_sub (hN₁_int.sub hNa₁_int) (hN₂_int.sub hNa₂_int),
        intervalIntegral.integral_sub hN₁_int hNa₁_int,
        intervalIntegral.integral_sub hN₂_int hNa₂_int]
      have hN_rep1 : ∫ τ in (0 : ℝ)..t, N τ (z₁ τ) =
          ∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u • ∫ τ in (0 : ℝ)..t, N τ (z₁ τ) := by
        rw [intervalIntegral.integral_smul_const, integral_avgBump, one_smul]
      have hN_rep2 : ∫ τ in (0 : ℝ)..t, N τ (z₂ τ) =
          ∫ u in (-1 / 2 : ℝ)..(1 / 2), avgBump u • ∫ τ in (0 : ℝ)..t, N τ (z₂ τ) := by
        rw [intervalIntegral.integral_smul_const, integral_avgBump, one_smul]
      rw [hN_rep1, hN_rep2, hF1, hF2, ← intervalIntegral.integral_sub hint_uN1 hint_uS1,
        ← intervalIntegral.integral_sub hint_uN2 hint_uS2,
        ← intervalIntegral.integral_sub (hint_uN1.sub hint_uS1) (hint_uN2.sub hint_uS2)]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hηu1 : -η / 2 ≤ η * u := by nlinarith [hu.1, hη_pos]
      have hηu2 : η * u ≤ η / 2 := by nlinarith [hu.2, hη_pos]
      have hf_int1 : IntervalIntegrable (fun τ ↦ N (τ + η * u) (z₁ τ)) volume 0 t :=
        intervalIntegrable_shift_comp hcont hz₁_cont hz₁_mem ht.1 ht.2 hηu1 hηu2
      have hf_int2 : IntervalIntegrable (fun τ ↦ N (τ + η * u) (z₂ τ)) volume 0 t :=
        intervalIntegrable_shift_comp hcont hz₂_cont hz₂_mem ht.1 ht.2 hηu1 hηu2
      have hsub1 : (∫ τ in (0 : ℝ)..t, f τ (g τ)) =
          (∫ τ in (0 : ℝ)..t, N τ (z₁ τ)) - (∫ τ in (0 : ℝ)..t, N τ (z₂ τ)) :=
        intervalIntegral.integral_sub hN₁_int hN₂_int
      have hsub2 : (∫ τ in (0 : ℝ)..t, f (τ + η * u) (g τ)) =
          (∫ τ in (0 : ℝ)..t, N (τ + η * u) (z₁ τ)) -
            (∫ τ in (0 : ℝ)..t, N (τ + η * u) (z₂ τ)) :=
        intervalIntegral.integral_sub hf_int1 hf_int2
      rw [hsub1, hsub2, ← smul_sub, ← smul_sub, ← smul_sub]
      congr 1; abel
    rw [hrew_lhs]
    -- Step 3: Supply uniform norm and mixed-difference Lipschitz bounds for f along g.
    have hf_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ τ' ∈ Set.Icc 0 T,
        ‖f τ (g τ')‖ ≤ K₁ * D := fun τ hτ τ' hτ' ↦
      (hlip τ hτ _ (hz₁_mem τ' hτ') _ (hz₂_mem τ' hτ')).trans
        (mul_le_mul_of_nonneg_left (hz_diff τ' hτ') hK₁)
    have hf_lip : ∀ r ∈ Set.Icc (-η / 2) (T + η / 2),
        ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T,
          ‖f r (g τ₁) - f r (g τ₂)‖ ≤ (K₁ * L₁ + 2 * K₂ * D * L₂) * |τ₁ - τ₂| := by
      intro r hr τ₁ hτ₁ τ₂ hτ₂
      have hstep := norm_sub_sub_sub_le_of_hasFDerivAt hS hK₂ (hfderiv r hr)
        (hDN_cont r hr) (hDN_bnd r hr) (hDN_lip r hr)
        (hz₁_mem τ₁ hτ₁) (hz₁_mem τ₂ hτ₂) (hz₂_mem τ₁ hτ₁) (hz₂_mem τ₂ hτ₂)
      have hlhs : f r (g τ₁) - f r (g τ₂) =
          (N r (z₁ τ₁) - N r (z₁ τ₂)) - (N r (z₂ τ₁) - N r (z₂ τ₂)) := by
        dsimp only [f, g]; abel
      have hrhs_diff : (z₁ τ₁ - z₁ τ₂) - (z₂ τ₁ - z₂ τ₂) =
          (z₁ τ₁ - z₂ τ₁) - (z₁ τ₂ - z₂ τ₂) := by abel
      rw [hlhs]
      refine hstep.trans ?_
      rw [hrhs_diff]
      have h1 := hdiff_lip τ₁ hτ₁ τ₂ hτ₂
      have h2 := hz_diff τ₁ hτ₁
      have h3 := hz_diff τ₂ hτ₂
      have h4 := hz₂_lip τ₁ hτ₁ τ₂ hτ₂
      calc K₁ * ‖(z₁ τ₁ - z₂ τ₁) - (z₁ τ₂ - z₂ τ₂)‖ +
            K₂ * (‖z₁ τ₁ - z₂ τ₁‖ + ‖z₁ τ₂ - z₂ τ₂‖) * ‖z₂ τ₁ - z₂ τ₂‖
          ≤ K₁ * (L₁ * |τ₁ - τ₂|) + K₂ * (D + D) * (L₂ * |τ₁ - τ₂|) := by gcongr
        _ = (K₁ * L₁ + 2 * K₂ * D * L₂) * |τ₁ - τ₂| := by ring
    refine (norm_bump_shift_integral_sub_le (F := E × E) hη_pos (mul_nonneg hK₁ hD)
      (by positivity) hf_cont hg_cont hg_mem hf_bnd hf_lip ht).trans_eq ?_
    ring

/-- Initial-data Lipschitz estimate `‖(y₁ t - z₁ t) - (y₂ t - z₂ t)‖ = O(ε η) ‖z₁ 0 - z₂ 0‖`
for the first-order averaging error on `[0, T]` inside a convex set `S`, without needing
`∂₁ N`. -/
theorem norm_sub_averaged_diff_le_of_hasDerivAt {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {S : Set E}
    (hS : Convex ℝ S) {T ε η M K₁ K₂ : ℝ}
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ S))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ‖N τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ContinuousOn (DN τ) S)
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2),
      ∀ u ∈ S, ∀ v ∈ S, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    {y₁ y₂ z₁ z₂ : ℝ → E}
    (hy₁_0 : y₁ 0 = z₁ 0) (hy₂_0 : y₂ 0 = z₂ 0)
    (hy₁_mem : ∀ τ ∈ Set.Icc 0 T, y₁ τ ∈ S) (hy₂_mem : ∀ τ ∈ Set.Icc 0 T, y₂ τ ∈ S)
    (hz₁_mem : ∀ τ ∈ Set.Icc 0 T, z₁ τ ∈ S) (hz₂_mem : ∀ τ ∈ Set.Icc 0 T, z₂ τ ∈ S)
    (hy₁ : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y₁ (ε • N τ (y₁ τ)) τ)
    (hy₂ : ∀ τ ∈ Set.Icc 0 T, HasDerivAt y₂ (ε • N τ (y₂ τ)) τ)
    (hz₁ : ∀ τ ∈ Set.Icc 0 T, HasDerivAt z₁ (ε • averagedVecField N η τ (z₁ τ)) τ)
    (hz₂ : ∀ τ ∈ Set.Icc 0 T, HasDerivAt z₂ (ε • averagedVecField N η τ (z₂ τ)) τ) :
    ∀ t ∈ Set.Icc 0 T,
      ‖(y₁ t - z₁ t) - (y₂ t - z₂ t)‖ ≤
        ε * η * ‖z₁ 0 - z₂ 0‖ * Real.exp (ε * K₁ * T) *
          (K₁ + (1 / 2 : ℝ) * ε * T * (K₁ ^ 2 + 2 * K₂ * M) +
            2 * ε * T * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T)) *
          Real.exp (ε * K₁ * t) := by
  -- Step 1: A priori Lipschitz, orbit-separation, and single-orbit averaging bounds on [0, T].
  have hlip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x ∈ S, ∀ y ∈ S,
      ‖N τ x - N τ y‖ ≤ K₁ * ‖x - y‖ := fun τ hτ x hx y hy ↦
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hfderiv τ hτ w hw).hasFDerivWithinAt) (hDN_bnd τ hτ) hy hx
  have hlip0 : ∀ τ ∈ Set.Icc 0 T, ∀ x ∈ S, ∀ y ∈ S, ‖N τ x - N τ y‖ ≤ K₁ * ‖x - y‖ :=
    fun τ hτ ↦ hlip τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hlip_avg0 : ∀ τ ∈ Set.Icc 0 T, ∀ x ∈ S, ∀ y ∈ S,
      ‖averagedVecField N η τ x - averagedVecField N η τ y‖ ≤ K₁ * ‖x - y‖ := fun τ hτ x hx y hy ↦
    norm_averagedVecField_sub_le hcont hlip hη (by linarith [hτ.1]) (by linarith [hτ.2]) hx hy
  set D : ℝ := ‖z₁ 0 - z₂ 0‖ * Real.exp (ε * K₁ * T)
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hy_diff : ∀ τ ∈ Set.Icc 0 T, ‖y₁ τ - y₂ τ‖ ≤ D := fun τ hτ ↦ by
    have hgb := norm_sub_le_exp_of_hasDerivAt hT hε hlip0 hy₁_mem hy₂_mem hy₁ hy₂ τ hτ
    rw [hy₁_0, hy₂_0] at hgb
    exact hgb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hε hK₁))) (norm_nonneg _))
  have hz_diff : ∀ τ ∈ Set.Icc 0 T, ‖z₁ τ - z₂ τ‖ ≤ D := fun τ hτ ↦
    (norm_sub_le_exp_of_hasDerivAt hT hε hlip_avg0 hz₁_mem hz₂_mem hz₁ hz₂ τ hτ).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hε hK₁))) (norm_nonneg _))
  have hy₂z₂_bnd : ∀ τ ∈ Set.Icc 0 T,
      ‖y₂ τ - z₂ τ‖ ≤ ε * η * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T) := by
    intro τ hτ
    have hsb := norm_sub_averaged_le_of_hasDerivAt hε hη hM hK₁ hcont hbnd hlip
      hy₂_mem hz₂_mem hy₂ hz₂ τ hτ
    rw [hy₂_0, sub_self, norm_zero, zero_add] at hsb
    exact hsb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hε hK₁))) (by positivity))
  -- Step 2: Continuity and time-Lipschitz bounds for the averaged trajectories.
  have hy₁_cont : ContinuousOn y₁ (Set.Icc 0 T) := fun τ hτ ↦
    (hy₁ τ hτ).continuousAt.continuousWithinAt
  have hy₂_cont : ContinuousOn y₂ (Set.Icc 0 T) := fun τ hτ ↦
    (hy₂ τ hτ).continuousAt.continuousWithinAt
  have hz₁_cont : ContinuousOn z₁ (Set.Icc 0 T) := fun τ hτ ↦
    (hz₁ τ hτ).continuousAt.continuousWithinAt
  have hz₂_cont : ContinuousOn z₂ (Set.Icc 0 T) := fun τ hτ ↦
    (hz₂ τ hτ).continuousAt.continuousWithinAt
  have hz₂_lip : ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T, ‖z₂ τ₁ - z₂ τ₂‖ ≤ (ε * M) * |τ₁ - τ₂| :=
    hasDerivAt_lipschitzOn fun τ hτ ↦ ⟨ε • averagedVecField N η τ (z₂ τ), hz₂ τ hτ, by
      rw [norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (norm_averagedVecField_le hcont hbnd hη
        (by linarith [hτ.1]) (by linarith [hτ.2]) (hz₂_mem τ hτ)) hε⟩
  have hdiff_lip : ∀ τ₁ ∈ Set.Icc 0 T, ∀ τ₂ ∈ Set.Icc 0 T,
      ‖(z₁ τ₁ - z₂ τ₁) - (z₁ τ₂ - z₂ τ₂)‖ ≤ (ε * K₁ * D) * |τ₁ - τ₂| :=
    hasDerivAt_lipschitzOn fun τ hτ ↦
      ⟨ε • (averagedVecField N η τ (z₁ τ) - averagedVecField N η τ (z₂ τ)),
        ((hz₁ τ hτ).sub (hz₂ τ hτ)).congr_deriv (smul_sub _ _ _).symm, by
          rw [norm_smul, Real.norm_of_nonneg hε]
          have := mul_le_mul_of_nonneg_left ((hlip_avg0 τ hτ _ (hz₁_mem τ hτ) _
            (hz₂_mem τ hτ)).trans (mul_le_mul_of_nonneg_left (hz_diff τ hτ) hK₁)) hε
          linarith [show ε * (K₁ * D) = ε * K₁ * D by ring]⟩
  -- Step 3: Split the FTC integral into spatial mixed-difference (A_fun) and defect (B_fun).
  let φ : ℝ → ℝ := fun τ ↦ ‖(y₁ τ - z₁ τ) - (y₂ τ - z₂ τ)‖
  have hphi_cont : ContinuousOn φ (Set.Icc 0 T) :=
    ((hy₁_cont.sub hz₁_cont).sub (hy₂_cont.sub hz₂_cont)).norm
  set C₀ : ℝ := ε * η * D *
    (K₁ + (1 / 2 : ℝ) * ε * T * (K₁ ^ 2 + 2 * K₂ * M) +
      2 * ε * T * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T))
  have hgron : ∀ t ∈ Set.Icc 0 T, φ t ≤ C₀ + (ε * K₁) * ∫ τ in (0 : ℝ)..t, φ τ := by
    intro t ht
    have hy₁N_int := intervalIntegrable_comp hη hcont hy₁_cont hy₁_mem ht.1 ht.2
    have hy₂N_int := intervalIntegrable_comp hη hcont hy₂_cont hy₂_mem ht.1 ht.2
    have hz₁N_int := intervalIntegrable_comp hη hcont hz₁_cont hz₁_mem ht.1 ht.2
    have hz₂N_int := intervalIntegrable_comp hη hcont hz₂_cont hz₂_mem ht.1 ht.2
    have hz₁Na_int := intervalIntegrable_averagedVecField_comp hη hcont hz₁_cont hz₁_mem ht.1 ht.2
    have hz₂Na_int := intervalIntegrable_averagedVecField_comp hη hcont hz₂_cont hz₂_mem ht.1 ht.2
    let A_fun : ℝ → E := fun τ ↦ (N τ (y₁ τ) - N τ (z₁ τ)) - (N τ (y₂ τ) - N τ (z₂ τ))
    let B_fun : ℝ → E := fun τ ↦
      (N τ (z₁ τ) - averagedVecField N η τ (z₁ τ)) -
        (N τ (z₂ τ) - averagedVecField N η τ (z₂ τ))
    have hA_int : IntervalIntegrable A_fun volume 0 t :=
      (hy₁N_int.sub hz₁N_int).sub (hy₂N_int.sub hz₂N_int)
    have hB_int : IntervalIntegrable B_fun volume 0 t :=
      (hz₁N_int.sub hz₁Na_int).sub (hz₂N_int.sub hz₂Na_int)
    have hftc : (y₁ t - z₁ t) - (y₂ t - z₂ t) =
        ε • ((∫ τ in (0 : ℝ)..t, A_fun τ) + (∫ τ in (0 : ℝ)..t, B_fun τ)) := by
      have h0 : (y₁ 0 - z₁ 0) - (y₂ 0 - z₂ 0) = 0 := by
        rw [hy₁_0, hy₂_0, sub_self, sub_self, sub_self]
      rw [← intervalIntegral.integral_add hA_int hB_int, ← intervalIntegral.integral_smul]
      have hderiv_tot : ∀ τ ∈ Set.uIcc 0 t,
          HasDerivAt (fun r ↦ (y₁ r - z₁ r) - (y₂ r - z₂ r))
            (ε • (A_fun τ + B_fun τ)) τ := fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht.1] at hτ
        have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
        refine (((hy₁ τ hτT).sub (hz₁ τ hτT)).sub ((hy₂ τ hτT).sub (hz₂ τ hτT))).congr_deriv ?_
        dsimp only [A_fun, B_fun]
        rw [← smul_sub, ← smul_sub, ← smul_sub]
        congr 1; abel
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_tot
        ((hA_int.add hB_int).smul ε)
      rwa [h0, sub_zero, eq_comm] at hint_eq
    have htermA : ‖∫ τ in (0 : ℝ)..t, A_fun τ‖ ≤
        K₁ * (∫ τ in (0 : ℝ)..t, φ τ) +
          2 * T * K₂ * D *
            (ε * η * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T)) := by
      have hint_rhs : IntervalIntegrable (fun τ ↦ K₁ * φ τ +
            2 * K₂ * D * (ε * η * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T)))
          volume 0 t :=
        ((hphi_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).const_mul K₁ |>.add
          continuousOn_const).intervalIntegrable_of_Icc ht.1
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
        (Eventually.of_forall fun τ hτ ↦ by
          have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
          have hτI : τ ∈ Set.Icc (-η / 2) (T + η / 2) :=
            ⟨by linarith [hτT.1], by linarith [hτT.2]⟩
          have hstep := norm_sub_sub_sub_le_of_hasFDerivAt hS hK₂ (hfderiv τ hτI)
            (hDN_cont τ hτI) (hDN_bnd τ hτI) (hDN_lip τ hτI)
            (hy₁_mem τ hτT) (hz₁_mem τ hτT) (hy₂_mem τ hτT) (hz₂_mem τ hτT)
          have h1 := hy_diff τ hτT
          have h2 := hz_diff τ hτT
          have h3 := hy₂z₂_bnd τ hτT
          calc ‖A_fun τ‖
              ≤ K₁ * φ τ + K₂ * (‖y₁ τ - y₂ τ‖ + ‖z₁ τ - z₂ τ‖) * ‖y₂ τ - z₂ τ‖ := hstep
            _ ≤ K₁ * φ τ + K₂ * (D + D) *
                  (ε * η * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T)) := by
                gcongr
            _ = _ := by ring)
        hint_rhs
      refine hle.trans ?_
      rw [intervalIntegral.integral_add
          (((hphi_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).const_mul
            K₁).intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have ht_le : t ≤ T := ht.2
      calc K₁ * (∫ τ in (0 : ℝ)..t, φ τ) +
            t * (2 * K₂ * D *
              (ε * η * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T)))
          ≤ K₁ * (∫ τ in (0 : ℝ)..t, φ τ) +
            T * (2 * K₂ * D *
              (ε * η * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T))) := by gcongr
        _ = _ := by ring
    have htermB : ‖∫ τ in (0 : ℝ)..t, B_fun τ‖ ≤
        (K₁ * D + (1 / 2 : ℝ) * (K₁ * (ε * K₁ * D) + 2 * K₂ * D * (ε * M)) * T) * η := by
      refine (integral_sub_averaged_diff_bound hS hη hK₁ hK₂ hD (by positivity) (mul_nonneg hε hM)
        hcont hfderiv hDN_cont hDN_bnd hDN_lip hz₁_cont hz₂_cont hz₁_mem hz₂_mem
        hz_diff hz₂_lip hdiff_lip t ht).trans ?_
      have ht_le : t ≤ T := ht.2
      gcongr
    dsimp only [φ]
    rw [hftc, norm_smul, Real.norm_of_nonneg hε]
    calc ε * ‖(∫ τ in (0 : ℝ)..t, A_fun τ) + (∫ τ in (0 : ℝ)..t, B_fun τ)‖
        ≤ ε * (‖∫ τ in (0 : ℝ)..t, A_fun τ‖ + ‖∫ τ in (0 : ℝ)..t, B_fun τ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hε
      _ ≤ ε * ((K₁ * (∫ τ in (0 : ℝ)..t, φ τ) +
              2 * T * K₂ * D *
                (ε * η * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T))) +
            (K₁ * D + (1 / 2 : ℝ) * (K₁ * (ε * K₁ * D) + 2 * K₂ * D * (ε * M)) * T) * η) := by
          gcongr
      _ = C₀ + (ε * K₁) * ∫ τ in (0 : ℝ)..t, φ τ := by dsimp only [C₀]; ring
  -- Step 4: Conclude by integral Grönwall's inequality.
  intro t ht
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hphi_cont.integrableOn_Icc
    (mul_nonneg hε hK₁) ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ hgron _ hs)
    ht (hgron t ht)
  simpa only [φ, C₀, D, sub_zero, mul_assoc] using hres

/-- Direct `TauCeti.timeDependentFlow` specialization of single-orbit `O(ε η)` averaging error. -/
theorem norm_timeDependentFlow_sub_averaged_le {N : ℝ → E → E} {T ε η M K : ℝ}
    {K_susp K_avg : ℝ≥0}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hN_lip : LipschitzWith K_susp (TauCeti.timeDependentSuspension fun τ x ↦ ε • N τ x))
    (hNavg_lip : LipschitzWith K_avg
      (TauCeti.timeDependentSuspension fun τ x ↦ ε • averagedVecField N η τ x))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hlip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x y : E, ‖N τ x - N τ y‖ ≤ K * ‖x - y‖)
    (u₀ : E) :
    ∀ t ∈ Set.Icc 0 T,
      ‖TauCeti.timeDependentFlow (fun τ x ↦ ε • N τ x) hN_lip 0 t u₀ -
          TauCeti.timeDependentFlow (fun τ x ↦ ε • averagedVecField N η τ x) hNavg_lip 0 t u₀‖ ≤
        ε * η * M * (1 + (1 / 2 : ℝ) * ε * K * T) * Real.exp (ε * K * t) := by
  intro t ht
  have hres := norm_sub_averaged_le_of_hasDerivAt (S := Set.univ) hε hη hM hK hcont
    (fun τ hτ x _ ↦ hbnd τ hτ x) (fun τ hτ x _ y _ ↦ hlip τ hτ x y)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun τ _ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hN_lip 0 τ u₀)
    (fun τ _ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hNavg_lip 0 τ u₀) t ht
  simpa using hres

/-- Direct `TauCeti.timeDependentFlow` specialization of the `O(ε η) ‖v₀ - w₀‖` initial-data
Lipschitz estimate for the first-order averaging error. -/
theorem norm_timeDependentFlow_averaged_diff_le {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E}
    {T ε η M K₁ K₂ : ℝ} {K_susp K_avg : ℝ≥0}
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hN_lip : LipschitzWith K_susp (TauCeti.timeDependentSuspension fun τ x ↦ ε • N τ x))
    (hNavg_lip : LipschitzWith K_avg
      (TauCeti.timeDependentSuspension fun τ x ↦ ε • averagedVecField N η τ x))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2) (Set.Icc (-η / 2) (T + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x : E, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (T + η / 2), ∀ u v : E, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    (v₀ w₀ : E) :
    ∀ t ∈ Set.Icc 0 T,
      ‖(TauCeti.timeDependentFlow (fun τ x ↦ ε • N τ x) hN_lip 0 t v₀ -
          TauCeti.timeDependentFlow
            (fun τ x ↦ ε • averagedVecField N η τ x) hNavg_lip 0 t v₀) -
          (TauCeti.timeDependentFlow (fun τ x ↦ ε • N τ x) hN_lip 0 t w₀ -
            TauCeti.timeDependentFlow
              (fun τ x ↦ ε • averagedVecField N η τ x) hNavg_lip 0 t w₀)‖ ≤
        ε * η * ‖v₀ - w₀‖ * Real.exp (ε * K₁ * T) *
          (K₁ + (1 / 2 : ℝ) * ε * T * (K₁ ^ 2 + 2 * K₂ * M) +
            2 * ε * T * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * T) * Real.exp (ε * K₁ * T)) *
          Real.exp (ε * K₁ * t) := by
  intro t ht
  have hres := norm_sub_averaged_diff_le_of_hasDerivAt (S := Set.univ) convex_univ
    hT hε hη hM hK₁ hK₂ hcont (fun τ hτ x _ ↦ hbnd τ hτ x)
    (fun τ hτ x _ ↦ hfderiv τ hτ x) (fun τ hτ ↦ (hDN_cont τ hτ).continuousOn)
    (fun τ hτ x _ ↦ hDN_bnd τ hτ x) (fun τ hτ u _ v _ ↦ hDN_lip τ hτ u v)
    (by simp) (by simp) (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun τ _ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hN_lip 0 τ v₀)
    (fun τ _ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hN_lip 0 τ w₀)
    (fun τ _ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hNavg_lip 0 τ v₀)
    (fun τ _ ↦ TauCeti.hasDerivAt_timeDependentFlow _ hNavg_lip 0 τ w₀) t ht
  simpa using hres

end AveragingStability

end NumericalAnalysis
