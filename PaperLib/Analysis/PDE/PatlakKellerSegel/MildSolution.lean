/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PatlakKellerSegel.Operators

import TauCeti.Analysis.PDE.HeatKernel.Smoothing

/-!
# Weak-$L^1$ Mild Solutions and Initial Heat Attachment for 2D Patlak–Keller–Segel

This module defines weak-$L^1$ ($\sigma(L^1, L^\infty)$) continuity, Kato-class Duhamel mild
solutions, maximal nonnegative mild solutions, translation invariance, and initial heat-kernel
attachment as $t \to 0^+$ for the two-dimensional parabolic–elliptic Patlak–Keller–Segel system on
`EuclideanSpace ℝ (Fin 2)` following Dongyi Wei (*J. Funct. Anal.* 274 (2018), 388–401).

## Main declarations

* `PatlakKellerSegel.IsWeaklyContinuousL1On`: weak-$L^1$ ($\sigma(L^1, L^\infty)$) continuity on
  `[0, T)`.
* `PatlakKellerSegel.IsTwoDPKSMildSolutionOn`, `PatlakKellerSegel.IsNonnegTwoDPKSMildSolutionOn`:
  finite-horizon mild solutions on `(0, T)` with `t^{1/4} ‖n(t)‖_{4/3}` control and Duhamel
  equation, with and without nonnegativity.
* `PatlakKellerSegel.IsTwoDPKSMildSolutionUpTo`,
  `PatlakKellerSegel.IsNonnegTwoDPKSMildSolutionUpTo`,
  `PatlakKellerSegel.IsMaximalTwoDPKSMildSolution`: mild solutions on `[0, T_star)`
  (`0 < T_star ≤ ∞`) and maximal nonnegative mild solutions.
* Translation invariance, uniqueness of maximal blow-up time, and `t → 0⁺` heat-regularization
  attachment
  `PatlakKellerSegel.IsNonnegTwoDPKSMildSolutionOn.tendsto_heatKernel_convolution_sub_zero_right`.

## References

* Patrick Maheux, *Upper bounds for the blow-up time of the 2-D parabolic-elliptic
  Patlak-Keller-Segel model of chemotaxis*, arXiv:2306.07076 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace PatlakKellerSegel

open Filter MeasureTheory Module Real Set Topology TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal

/-! ### 1. Weak-$L^1$ Continuity and Mild Solutions of 2D Patlak–Keller–Segel -/

section MildSolutions

/-- Weak-$L^1$ ($\sigma(L^1, L^\infty)$) continuity on `[0, T)` on `EuclideanSpace ℝ (Fin 2)`:
`n t ∈ L¹` for every `t ∈ [0, T)` and `t ↦ ∫ x, n t x * φ x` is continuous on `[0, T)` for
every `φ ∈ L^\infty`. -/
@[expose]
def IsWeaklyContinuousL1On (T : ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t ∈ Set.Ico 0 T, Integrable (n t)) ∧
  ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp φ ∞ volume →
    ContinuousOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t x * φ x) (Set.Ico 0 T)

theorem isWeaklyContinuousL1On_def (T : ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsWeaklyContinuousL1On T n =
      ((∀ t ∈ Set.Ico 0 T, Integrable (n t)) ∧
       ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp φ ∞ volume →
         ContinuousOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t x * φ x)
           (Set.Ico 0 T)) := rfl

theorem isWeaklyContinuousL1On_iff (T : ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsWeaklyContinuousL1On T n ↔
      (∀ t ∈ Set.Ico 0 T, Integrable (n t)) ∧
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp φ ∞ volume →
        ContinuousOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t x * φ x)
          (Set.Ico 0 T) := Iff.rfl

/-- Weak-$L^1$ continuity is preserved under shrinking `[0, T₁) ⊆ [0, T₂)`. -/
theorem IsWeaklyContinuousL1On.mono {T₁ T₂ : ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeaklyContinuousL1On T₂ n) (hT : T₁ ≤ T₂) :
    IsWeaklyContinuousL1On T₁ n :=
  ⟨fun t ht ↦ h.1 t ⟨ht.1, ht.2.trans_le hT⟩,
   fun φ hφ ↦ (h.2 φ hφ).mono (Set.Ico_subset_Ico_right hT)⟩

/-- Spatial translation preserves `IsWeaklyContinuousL1On`. -/
theorem IsWeaklyContinuousL1On.translate {T : ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeaklyContinuousL1On T n) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsWeaklyContinuousL1On T (fun t x ↦ n t (x + z₀)) := by
  refine ⟨fun t ht ↦ (h.1 t ht).comp_add_right z₀, fun φ hφ ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ φ (y - z₀)
  have hψ : MemLp ψ ∞ volume :=
    MemLp.comp_measurePreserving hφ (measurePreserving_sub_right volume z₀)
  have heq :
      (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t (x + z₀) * φ x) =
        fun t ↦ ∫ y : EuclideanSpace ℝ (Fin 2), n t y * ψ y := by
    ext t
    have hi :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ n t (x + z₀) * φ x) =
          fun x ↦ n t (x + z₀) * ψ (x + z₀) := by
      ext x
      simp [ψ]
    rw [hi,
      integral_add_right_eq_self (fun y : EuclideanSpace ℝ (Fin 2) ↦ n t y * ψ y) z₀]
  rw [heq]
  exact h.2 ψ hψ

/-- Testing `IsWeaklyContinuousL1On` against the constant function `1 ∈ L^\infty` shows
`t ↦ ∫ x, n t x` is continuous on `[0, T)`. -/
theorem IsWeaklyContinuousL1On.continuousOn_integral {T : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsWeaklyContinuousL1On T n) :
    ContinuousOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), n t x) (Set.Ico 0 T) := by
  simpa only [mul_one] using h.2 (fun _ ↦ 1) (memLp_top_const (1 : ℝ))

/-- Zero trajectory is weakly-$L^1$ continuous on `[0, T)` for any `T`. -/
@[simp]
theorem isWeaklyContinuousL1On_zero (T : ℝ) : IsWeaklyContinuousL1On T 0 :=
  ⟨fun _ _ ↦ integrable_zero _ _ _, fun _ _ ↦ by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using continuousOn_const⟩

/-- Finite-horizon mild solution of the 2D Patlak–Keller–Segel system with initial datum `n₀`
on `[0, T)` (`T > 0`):
* `n ∈ C_w([0, T), L¹(ℝ²))` with `n 0 =ᵐ[volume] n₀`;
* `n t ∈ L^{4/3}(ℝ²)` for `t ∈ (0, T)` with `sup_{t ∈ (0, T)} t^{1/4} ‖n t‖_{L^{4/3}} < ∞`;
* a.e. well-defined chemotactic drift `∇c(s) = chemotacticGrad (n s)`, integrable flux
  `n s • chemotacticGrad (n s)`, and Duhamel formula on `(0, T)`. -/
@[expose]
def IsTwoDPKSMildSolutionOn (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T ∧
  IsWeaklyContinuousL1On T n ∧
  n 0 =ᵐ[volume] n₀ ∧
  (∀ t ∈ Set.Ioo 0 T, MemLp (n t) ((4 : ℝ≥0∞) / 3) volume) ∧
  (∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Set.Ioo 0 T, t ^ (1 / 4 : ℝ) * (eLpNorm (n t) ((4 : ℝ≥0∞) / 3) volume).toReal ≤ C) ∧
  (∀ s ∈ Set.Ioo 0 T,
    (∀ᵐ y ∂volume, Integrable fun z : EuclideanSpace ℝ (Fin 2) ↦
      n s z • planarDriftKernel (y - z)) ∧
    Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦ n s y • chemotacticGrad (n s) y) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ᵐ x ∂volume,
    IntegrableOn
      (fun s ↦ heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x)
      (Set.Ioo 0 t) ∧
    n t x = (heatKernel t ⋆ n₀) x -
      ∫ s in Set.Ioo 0 t,
        heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x)

theorem isTwoDPKSMildSolutionOn_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsTwoDPKSMildSolutionOn n₀ T n =
      (0 < T ∧ IsWeaklyContinuousL1On T n ∧ n 0 =ᵐ[volume] n₀ ∧
      (∀ t ∈ Set.Ioo 0 T, MemLp (n t) ((4 : ℝ≥0∞) / 3) volume) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo 0 T,
        t ^ (1 / 4 : ℝ) * (eLpNorm (n t) ((4 : ℝ≥0∞) / 3) volume).toReal ≤ C) ∧
      (∀ s ∈ Set.Ioo 0 T,
        (∀ᵐ y ∂volume, Integrable fun z : EuclideanSpace ℝ (Fin 2) ↦
          n s z • planarDriftKernel (y - z)) ∧
        Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦ n s y • chemotacticGrad (n s) y) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ᵐ x ∂volume,
        IntegrableOn
          (fun s ↦ heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x)
          (Set.Ioo 0 t) ∧
        n t x = (heatKernel t ⋆ n₀) x -
          ∫ s in Set.Ioo 0 t,
            heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x)) := rfl

theorem isTwoDPKSMildSolutionOn_iff (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsTwoDPKSMildSolutionOn n₀ T n ↔
      0 < T ∧ IsWeaklyContinuousL1On T n ∧ n 0 =ᵐ[volume] n₀ ∧
      (∀ t ∈ Set.Ioo 0 T, MemLp (n t) ((4 : ℝ≥0∞) / 3) volume) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo 0 T,
        t ^ (1 / 4 : ℝ) * (eLpNorm (n t) ((4 : ℝ≥0∞) / 3) volume).toReal ≤ C) ∧
      (∀ s ∈ Set.Ioo 0 T,
        (∀ᵐ y ∂volume, Integrable fun z : EuclideanSpace ℝ (Fin 2) ↦
          n s z • planarDriftKernel (y - z)) ∧
        Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦ n s y • chemotacticGrad (n s) y) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ᵐ x ∂volume,
        IntegrableOn
          (fun s ↦ heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x)
          (Set.Ioo 0 t) ∧
        n t x = (heatKernel t ⋆ n₀) x -
          ∫ s in Set.Ioo 0 t,
            heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) x) := Iff.rfl

/-- Initial integrability follows from `IsTwoDPKSMildSolutionOn`. -/
theorem IsTwoDPKSMildSolutionOn.integrable_initial {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsTwoDPKSMildSolutionOn n₀ T n) : Integrable n₀ :=
  (h.2.1.1 0 ⟨le_rfl, h.1⟩).congr h.2.2.1

/-- Restriction of a 2D PKS mild solution from `[0, T₂)` to `[0, T₁)` when `0 < T₁ ≤ T₂`. -/
theorem IsTwoDPKSMildSolutionOn.mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T₁ T₂ : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsTwoDPKSMildSolutionOn n₀ T₂ n) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    IsTwoDPKSMildSolutionOn n₀ T₁ n := by
  rcases h with ⟨_, hwc, h0, hmem, ⟨C, hCnn, hC⟩, hflux, hduh⟩
  exact ⟨hT₁, hwc.mono hT, h0,
    fun t ht ↦ hmem t ⟨ht.1, ht.2.trans_le hT⟩,
    ⟨C, hCnn, fun t ht ↦ hC t ⟨ht.1, ht.2.trans_le hT⟩⟩,
    fun s hs ↦ hflux s ⟨hs.1, hs.2.trans_le hT⟩,
    fun t ht ↦ hduh t ⟨ht.1, ht.2.trans_le hT⟩⟩

/-- Congruence under a.e. equality of initial data. -/
theorem IsTwoDPKSMildSolutionOn.congr_initial {n₀ m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsTwoDPKSMildSolutionOn n₀ T n) (hm : m₀ =ᵐ[volume] n₀) :
    IsTwoDPKSMildSolutionOn m₀ T n := by
  rcases h with ⟨hT, hwc, h0, hmem, hbd, hflux, hduh⟩
  refine ⟨hT, hwc, h0.trans hm.symm, hmem, hbd, hflux, fun t ht ↦ ?_⟩
  have hconv : (heatKernel t ⋆ m₀) = (heatKernel t ⋆ n₀) := by
    ext x
    rw [convolution_lsmul_swap, convolution_lsmul_swap]
    exact integral_congr_ae (hm.mono fun y hy ↦ by simp only [smul_eq_mul, hy])
  filter_upwards [hduh t ht] with x ⟨hint, heq⟩
  exact ⟨hint, by simpa [hconv] using heq⟩

/-- Spatial translation invariance of `IsTwoDPKSMildSolutionOn`. -/
theorem IsTwoDPKSMildSolutionOn.translate {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsTwoDPKSMildSolutionOn n₀ T n) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsTwoDPKSMildSolutionOn (fun x ↦ n₀ (x + z₀)) T (fun t x ↦ n t (x + z₀)) := by
  rcases h with ⟨hT, hwc, h0, hmem, ⟨C, hCnn, hC⟩, hflux, hduh⟩
  have hmp : MeasurePreserving (· + z₀) (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
    measurePreserving_add_right volume z₀
  refine ⟨hT, hwc.translate z₀, ?_, ?_, ⟨C, hCnn, ?_⟩, ?_, ?_⟩
  · exact hmp.quasiMeasurePreserving.ae_eq_comp h0
  · intro t ht
    exact (hmem t ht).comp_measurePreserving hmp
  · intro t ht
    have he : eLpNorm (fun x ↦ n t (x + z₀)) ((4 : ℝ≥0∞) / 3) volume =
        eLpNorm (n t) ((4 : ℝ≥0∞) / 3) volume :=
      eLpNorm_comp_measurePreserving (hmem t ht).aestronglyMeasurable hmp
    simpa only [he] using hC t ht
  · intro s hs
    obtain ⟨h1, h2⟩ := hflux s hs
    refine ⟨?_, ?_⟩
    · filter_upwards [hmp.quasiMeasurePreserving.ae h1] with y hy
      have heq :
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ n s (z + z₀) • planarDriftKernel (y - z)) =
            fun z ↦ n s (z + z₀) • planarDriftKernel (y + z₀ - (z + z₀)) := by
        ext z
        rw [add_sub_add_right_eq_sub]
      rw [heq]
      exact hmp.integrable_comp_of_integrable hy
    · have heq :
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            n s (y + z₀) • chemotacticGrad (fun z ↦ n s (z + z₀)) y) =
            fun y ↦ n s (y + z₀) • chemotacticGrad (n s) (y + z₀) := by
        ext y
        rw [chemotacticGrad_translate]
      rw [heq]
      exact hmp.integrable_comp_of_integrable h2
  · intro t ht
    have hconv : ∀ x : EuclideanSpace ℝ (Fin 2),
        (heatKernel t ⋆ (fun y ↦ n₀ (y + z₀))) x = (heatKernel t ⋆ n₀) (x + z₀) := fun x ↦ by
      rw [convolution_lsmul_swap, convolution_lsmul_swap]
      have heq :
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ heatKernel t (x - y) • n₀ (y + z₀)) =
            fun y ↦ heatKernel t ((x + z₀) - (y + z₀)) • n₀ (y + z₀) := by
        ext y
        rw [add_sub_add_right_eq_sub]
      rw [heq,
        integral_add_right_eq_self
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ heatKernel t ((x + z₀) - y) • n₀ y) z₀]
    have hdiv : ∀ s (x : EuclideanSpace ℝ (Fin 2)),
        heatDivConvolution (t - s)
            (fun y ↦ n s (y + z₀) • chemotacticGrad (fun z ↦ n s (z + z₀)) y) x =
          heatDivConvolution (t - s) (fun y ↦ n s y • chemotacticGrad (n s) y) (x + z₀) :=
      fun s x ↦ by
        have heq :
            (fun y : EuclideanSpace ℝ (Fin 2) ↦
              n s (y + z₀) • chemotacticGrad (fun z ↦ n s (z + z₀)) y) =
              fun y ↦ (fun w ↦ n s w • chemotacticGrad (n s) w) (y + z₀) := by
          ext y
          rw [chemotacticGrad_translate]
        have hd := heatDivConvolution_translate (t - s)
          (fun w ↦ n s w • chemotacticGrad (n s) w) z₀ x
        simpa only [heq] using hd
    filter_upwards [hmp.quasiMeasurePreserving.ae (hduh t ht)] with x hx
    simp_rw [hdiv _ x, hconv x]
    exact hx

/-- Zero trajectory solves 2D PKS on `[0, T)` for any `T > 0`. -/
theorem isTwoDPKSMildSolutionOn_zero {T : ℝ} (hT : 0 < T) :
    IsTwoDPKSMildSolutionOn 0 T 0 := by
  refine ⟨hT, isWeaklyContinuousL1On_zero T, ae_of_all _ fun _ ↦ rfl,
    fun _ _ ↦ MemLp.zero, ⟨0, le_rfl, fun _ _ ↦ by simp⟩,
    fun _ _ ↦ ⟨ae_of_all _ fun _ ↦ by simp, by simp⟩,
    fun _ _ ↦ ae_of_all _ fun x ↦ ?_⟩
  have hconv : ∀ τ (z : EuclideanSpace ℝ (Fin 2)),
      heatDivConvolution τ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) z = 0 := fun τ z ↦ by
    rw [heatDivConvolution_def]
    simp
  simp [hconv]

/-- Nonnegative finite-horizon mild solution of 2D PKS on `[0, T)`. -/
@[expose]
def IsNonnegTwoDPKSMildSolutionOn (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsTwoDPKSMildSolutionOn n₀ T n ∧ ∀ t ∈ Set.Ico 0 T, 0 ≤ᵐ[volume] n t

theorem isNonnegTwoDPKSMildSolutionOn_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsNonnegTwoDPKSMildSolutionOn n₀ T n =
      (IsTwoDPKSMildSolutionOn n₀ T n ∧ ∀ t ∈ Set.Ico 0 T, 0 ≤ᵐ[volume] n t) := rfl

theorem isNonnegTwoDPKSMildSolutionOn_iff (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsNonnegTwoDPKSMildSolutionOn n₀ T n ↔
      IsTwoDPKSMildSolutionOn n₀ T n ∧ ∀ t ∈ Set.Ico 0 T, 0 ≤ᵐ[volume] n t := Iff.rfl

/-- Initial integrability follows from `IsNonnegTwoDPKSMildSolutionOn`. -/
theorem IsNonnegTwoDPKSMildSolutionOn.integrable_initial
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionOn n₀ T n) : Integrable n₀ :=
  h.1.integrable_initial

/-- Initial a.e. nonnegativity follows from `IsNonnegTwoDPKSMildSolutionOn`. -/
theorem IsNonnegTwoDPKSMildSolutionOn.nonneg_initial
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionOn n₀ T n) : 0 ≤ᵐ[volume] n₀ := by
  filter_upwards [h.2 0 ⟨le_rfl, h.1.1⟩, h.1.2.2.1] with x hx0 hxeq
  exact hxeq ▸ hx0

/-- Restriction of a nonnegative mild solution to `[0, T₁)` for `0 < T₁ ≤ T₂`. -/
theorem IsNonnegTwoDPKSMildSolutionOn.mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T₁ T₂ : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionOn n₀ T₂ n) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    IsNonnegTwoDPKSMildSolutionOn n₀ T₁ n :=
  ⟨h.1.mono hT₁ hT, fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans_le hT⟩⟩

/-- Congruence under a.e. equality of initial data. -/
theorem IsNonnegTwoDPKSMildSolutionOn.congr_initial {n₀ m₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionOn n₀ T n) (hm : m₀ =ᵐ[volume] n₀) :
    IsNonnegTwoDPKSMildSolutionOn m₀ T n :=
  ⟨h.1.congr_initial hm, h.2⟩

/-- Spatial translation invariance of `IsNonnegTwoDPKSMildSolutionOn`. -/
theorem IsNonnegTwoDPKSMildSolutionOn.translate {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionOn n₀ T n) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsNonnegTwoDPKSMildSolutionOn (fun x ↦ n₀ (x + z₀)) T (fun t x ↦ n t (x + z₀)) :=
  ⟨h.1.translate z₀, fun t ht ↦
    (measurePreserving_add_right volume z₀).quasiMeasurePreserving.ae (h.2 t ht)⟩

/-- Zero trajectory is a nonnegative mild solution on `[0, T)` for any `T > 0`. -/
theorem isNonnegTwoDPKSMildSolutionOn_zero {T : ℝ} (hT : 0 < T) :
    IsNonnegTwoDPKSMildSolutionOn 0 T 0 :=
  ⟨isTwoDPKSMildSolutionOn_zero hT, fun _ _ ↦ ae_of_all _ fun _ ↦ le_rfl⟩

@[simp]
theorem not_isTwoDPKSMildSolutionOn_zero_time (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsTwoDPKSMildSolutionOn n₀ 0 n :=
  fun h ↦ lt_irrefl 0 h.1

@[simp]
theorem not_isNonnegTwoDPKSMildSolutionOn_zero_time (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsNonnegTwoDPKSMildSolutionOn n₀ 0 n :=
  fun h ↦ lt_irrefl 0 h.1.1

/-- Mild solution of 2D PKS on the open-right horizon `[0, T_star)` with `0 < T_star ≤ ∞`. -/
@[expose]
def IsTwoDPKSMildSolutionUpTo (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T_star ∧ ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star → IsTwoDPKSMildSolutionOn n₀ T n

theorem isTwoDPKSMildSolutionUpTo_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsTwoDPKSMildSolutionUpTo n₀ T_star n =
      (0 < T_star ∧
       ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star → IsTwoDPKSMildSolutionOn n₀ T n) := rfl

theorem isTwoDPKSMildSolutionUpTo_iff (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsTwoDPKSMildSolutionUpTo n₀ T_star n ↔
      0 < T_star ∧
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star → IsTwoDPKSMildSolutionOn n₀ T n := Iff.rfl

/-- Nonnegative mild solution of 2D PKS on `[0, T_star)` with `0 < T_star ≤ ∞`. -/
@[expose]
def IsNonnegTwoDPKSMildSolutionUpTo (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T_star ∧
  ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star → IsNonnegTwoDPKSMildSolutionOn n₀ T n

theorem isNonnegTwoDPKSMildSolutionUpTo_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n =
      (0 < T_star ∧
       ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star →
         IsNonnegTwoDPKSMildSolutionOn n₀ T n) := rfl

theorem isNonnegTwoDPKSMildSolutionUpTo_iff (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n ↔
      0 < T_star ∧
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T_star →
        IsNonnegTwoDPKSMildSolutionOn n₀ T n := Iff.rfl

/-- Initial integrability follows from `IsNonnegTwoDPKSMildSolutionUpTo`. -/
theorem IsNonnegTwoDPKSMildSolutionUpTo.integrable_initial
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) : Integrable n₀ := by
  obtain ⟨r, hr0, hr_lt⟩ := exists_between h.1
  have hT_pos : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hr_lt.ne_top
  have hT_lt : ENNReal.ofReal r.toReal < T_star := by rwa [ENNReal.ofReal_toReal hr_lt.ne_top]
  exact (h.2 r.toReal hT_pos hT_lt).integrable_initial

/-- Initial a.e. nonnegativity follows from `IsNonnegTwoDPKSMildSolutionUpTo`. -/
theorem IsNonnegTwoDPKSMildSolutionUpTo.nonneg_initial
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) : 0 ≤ᵐ[volume] n₀ := by
  obtain ⟨r, hr0, hr_lt⟩ := exists_between h.1
  have hT_pos : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hr_lt.ne_top
  have hT_lt : ENNReal.ofReal r.toReal < T_star := by rwa [ENNReal.ofReal_toReal hr_lt.ne_top]
  exact (h.2 r.toReal hT_pos hT_lt).nonneg_initial

/-- Restriction of a nonnegative mild solution up to `T₂` down to `T₁` (`0 < T₁ ≤ T₂`). -/
theorem IsNonnegTwoDPKSMildSolutionUpTo.mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T₁ T₂ : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionUpTo n₀ T₂ n) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    IsNonnegTwoDPKSMildSolutionUpTo n₀ T₁ n :=
  ⟨hT₁, fun T hT0 hTT₁ ↦ h.2 T hT0 (hTT₁.trans_le hT)⟩

/-- Forgetting nonnegativity from `IsNonnegTwoDPKSMildSolutionUpTo`. -/
theorem IsNonnegTwoDPKSMildSolutionUpTo.toTwoDPKS {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) :
    IsTwoDPKSMildSolutionUpTo n₀ T_star n :=
  ⟨h.1, fun T hT0 hTT ↦ (h.2 T hT0 hTT).1⟩

/-- Every finite-horizon nonnegative mild solution gives `IsNonnegTwoDPKSMildSolutionUpTo` on
`ENNReal.ofReal T`. -/
theorem IsNonnegTwoDPKSMildSolutionOn.toUpTo {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsNonnegTwoDPKSMildSolutionOn n₀ T n) :
    IsNonnegTwoDPKSMildSolutionUpTo n₀ (ENNReal.ofReal T) n :=
  ⟨ENNReal.ofReal_pos.mpr h.1.1, fun _ hT' hlt ↦
    h.mono hT' ((ENNReal.ofReal_lt_ofReal_iff h.1.1).mp hlt).le⟩

/-- Spatial translation invariance of `IsNonnegTwoDPKSMildSolutionUpTo`. -/
theorem IsNonnegTwoDPKSMildSolutionUpTo.translate {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsNonnegTwoDPKSMildSolutionUpTo (fun x ↦ n₀ (x + z₀)) T_star
      (fun t x ↦ n t (x + z₀)) :=
  ⟨h.1, fun T hT0 hTT ↦ (h.2 T hT0 hTT).translate z₀⟩

/-- Congruence under a.e. equality of initial data. -/
theorem IsNonnegTwoDPKSMildSolutionUpTo.congr_initial
    {n₀ m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) (hm : m₀ =ᵐ[volume] n₀) :
    IsNonnegTwoDPKSMildSolutionUpTo m₀ T_star n :=
  ⟨h.1, fun T hT0 hTT ↦ (h.2 T hT0 hTT).congr_initial hm⟩

/-- Maximal nonnegative mild solution `(T_star, n)` for initial datum `n₀`: `n` is a nonnegative
mild solution up to `T_star`, and every nonnegative mild solution `(T', n')` satisfies `T' ≤ T_star`
and `n' t =ᵐ[volume] n t` for all `0 ≤ t < T'`. -/
@[expose]
def IsMaximalTwoDPKSMildSolution (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n ∧
  ∀ (T' : ℝ≥0∞) (n' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
    IsNonnegTwoDPKSMildSolutionUpTo n₀ T' n' →
      T' ≤ T_star ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T' → n' t =ᵐ[volume] n t

theorem isMaximalTwoDPKSMildSolution_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMaximalTwoDPKSMildSolution n₀ T_star n =
      (IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n ∧
       ∀ (T' : ℝ≥0∞) (n' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
         IsNonnegTwoDPKSMildSolutionUpTo n₀ T' n' →
           T' ≤ T_star ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T' → n' t =ᵐ[volume] n t) := rfl

theorem isMaximalTwoDPKSMildSolution_iff (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T_star : ℝ≥0∞)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMaximalTwoDPKSMildSolution n₀ T_star n ↔
      IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n ∧
      ∀ (T' : ℝ≥0∞) (n' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
        IsNonnegTwoDPKSMildSolutionUpTo n₀ T' n' →
          T' ≤ T_star ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T' → n' t =ᵐ[volume] n t := Iff.rfl

@[simp]
theorem not_isTwoDPKSMildSolutionUpTo_zero_time (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsTwoDPKSMildSolutionUpTo n₀ 0 n :=
  fun h ↦ lt_irrefl 0 h.1

@[simp]
theorem not_isNonnegTwoDPKSMildSolutionUpTo_zero_time (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsNonnegTwoDPKSMildSolutionUpTo n₀ 0 n :=
  fun h ↦ lt_irrefl 0 h.1

@[simp]
theorem not_isMaximalTwoDPKSMildSolution_zero_time (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsMaximalTwoDPKSMildSolution n₀ 0 n :=
  fun h ↦ lt_irrefl 0 h.1.1

/-- Maximal existence time is unique among maximal mild solutions with the same initial datum. -/
theorem IsMaximalTwoDPKSMildSolution.unique_time {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T₁ T₂ : ℝ≥0∞} {n₁ n₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : IsMaximalTwoDPKSMildSolution n₀ T₁ n₁)
    (h₂ : IsMaximalTwoDPKSMildSolution n₀ T₂ n₂) : T₁ = T₂ :=
  le_antisymm (h₂.2 T₁ n₁ h₁.1).1 (h₁.2 T₂ n₂ h₂.1).1

/-- Any two maximal mild solutions with the same initial datum agree a.e. up to `T_star`. -/
theorem IsMaximalTwoDPKSMildSolution.ae_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T₁ T₂ : ℝ≥0∞} {n₁ n₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : IsMaximalTwoDPKSMildSolution n₀ T₁ n₁)
    (h₂ : IsMaximalTwoDPKSMildSolution n₀ T₂ n₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : ENNReal.ofReal t < T₁) : n₁ t =ᵐ[volume] n₂ t :=
  (h₂.2 T₁ n₁ h₁.1).2 t ht0 ht1

/-- Spatial translation invariance of `IsMaximalTwoDPKSMildSolution`. -/
theorem IsMaximalTwoDPKSMildSolution.translate {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsMaximalTwoDPKSMildSolution n₀ T_star n) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsMaximalTwoDPKSMildSolution (fun x ↦ n₀ (x + z₀)) T_star (fun t x ↦ n t (x + z₀)) := by
  refine ⟨h.1.translate z₀, fun T' n' hn' ↦ ?_⟩
  have hn'' : IsNonnegTwoDPKSMildSolutionUpTo n₀ T' (fun t x ↦ n' t (x - z₀)) :=
    (hn'.translate (-z₀)).congr_initial (ae_of_all _ fun x ↦ by simp)
  obtain ⟨hle, heq⟩ := h.2 T' (fun t x ↦ n' t (x - z₀)) hn''
  refine ⟨hle, fun t ht0 ht' ↦ ?_⟩
  have hmp : MeasurePreserving (· + z₀) (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
    measurePreserving_add_right volume z₀
  filter_upwards [hmp.quasiMeasurePreserving.ae (heq t ht0 ht')] with x hx
  simpa using hx

end MildSolutions

/-! ### 2. Attachment of the Initial Heat Convolution as `t → 0⁺` -/

section Attachment

/-- Pointwise uniform bound on `|heatKernel (s - t) w - heatKernel s w|` in dimension 2 for
`0 < t < s`. -/
private lemma abs_heatKernel_sub_heatKernel_le {s t : ℝ} (ht : 0 < t) (hts : t < s)
    (w : EuclideanSpace ℝ (Fin 2)) :
    |heatKernel (s - t) w - heatKernel s w| ≤
      ((4 * π * (s - t))⁻¹ - (4 * π * s)⁻¹) +
        (4 * π * s)⁻¹ * (exp (-1) * (t / (s - t))) := by
  have hs : 0 < s := ht.trans hts
  have hst : 0 < s - t := sub_pos.mpr hts
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hrpow (τ : ℝ) : (4 * π * τ) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
      (4 * π * τ)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  set c₁ : ℝ := (4 * π * (s - t))⁻¹
  set c₂ : ℝ := (4 * π * s)⁻¹
  set a : ℝ := ‖w‖ ^ 2 / (4 * s)
  set θ : ℝ := t / (s - t)
  have ha : 0 ≤ a := by positivity
  have hθ : 0 ≤ θ := by positivity
  have hdiff_c : 0 ≤ c₁ - c₂ := sub_nonneg.mpr (by dsimp only [c₁, c₂]; gcongr; linarith)
  have hexp_eq : -‖w‖ ^ 2 / (4 * (s - t)) = -(1 + θ) * a := by
    dsimp only [a, θ]
    have hsne : s ≠ 0 := hs.ne'
    have hstne : s - t ≠ 0 := hst.ne'
    field_simp
    ring
  have h_ae_le : ∀ u : ℝ, 0 ≤ u → u * exp (-u) ≤ exp (-1) := fun u _ ↦ by
    have h1 := add_one_le_exp (u - 1)
    have hex : u ≤ exp u * exp (-1) := by
      have : u ≤ exp (u - 1) := by linarith
      rwa [sub_eq_add_neg, exp_add] at this
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]
    calc u ≤ exp u * exp (-1) := hex
      _ = exp (-1) * exp u := by ring
  have hexp_diff :
      |exp (-‖w‖ ^ 2 / (4 * (s - t))) - exp (-‖w‖ ^ 2 / (4 * s))| ≤ exp (-1) * θ := by
    rw [hexp_eq, show -‖w‖ ^ 2 / (4 * s) = -a by simp [a, neg_div]]
    have h1 : exp (-(1 + θ) * a) ≤ exp (-a) := by
      refine exp_le_exp.mpr ?_
      nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    have hfact : exp (-a) - exp (-(1 + θ) * a) = exp (-a) * (1 - exp (-(θ * a))) := by
      rw [mul_sub, mul_one, ← exp_add]
      congr 2
      ring
    have hone : 1 - exp (-(θ * a)) ≤ θ * a := by linarith [add_one_le_exp (-(θ * a))]
    rw [hfact]
    calc exp (-a) * (1 - exp (-(θ * a)))
        ≤ exp (-a) * (θ * a) := mul_le_mul_of_nonneg_left hone (exp_pos _).le
      _ = (a * exp (-a)) * θ := by ring
      _ ≤ exp (-1) * θ := mul_le_mul_of_nonneg_right (h_ae_le a ha) hθ
  rw [heatKernel_apply, heatKernel_apply, hrpow, hrpow]
  have hsplit : c₁ * exp (-‖w‖ ^ 2 / (4 * (s - t))) - c₂ * exp (-‖w‖ ^ 2 / (4 * s)) =
      (c₁ - c₂) * exp (-‖w‖ ^ 2 / (4 * (s - t))) +
        c₂ * (exp (-‖w‖ ^ 2 / (4 * (s - t))) - exp (-‖w‖ ^ 2 / (4 * s))) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hdiff_c, abs_of_pos (exp_pos _),
    abs_of_nonneg (by positivity)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hexp_diff (by positivity))
  exact mul_le_of_le_one_right hdiff_c
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

/-- **Weak-$L^1$ initial heat attachment as `t → 0⁺`:**
for any nonnegative mild solution `n` on `[0, T)` (`n 0 =ᵐ[volume] n₀`) and any `s > 0`,
`lim_{t → 0⁺} (heatKernel (s - t) ⋆ n t) z = (heatKernel s ⋆ n₀) z`. -/
theorem IsNonnegTwoDPKSMildSolutionOn.tendsto_heatKernel_convolution_sub_zero_right
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionOn n₀ T n) {s : ℝ} (hs : 0 < s)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ (heatKernel (s - t) ⋆ n t) z) (𝓝[>] 0) (𝓝 ((heatKernel s ⋆ n₀) z)) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ heatKernel s (z - y)
  have hφ_meas : AEStronglyMeasurable φ volume :=
    ((contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 2)) (k := ⊤) s).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hφ_bdd : ∀ᵐ y ∂volume,
      ‖φ y‖ ≤ (4 * π * s) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) :=
    ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (heatKernel_pos hs _).le]
      exact heatKernel_le hs _
  have hφ_mem : MemLp φ ∞ volume := memLp_top_of_bound hφ_meas _ hφ_bdd
  have hnhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Set.Ico 0 T] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hn.1.1]
    exact nhdsWithin_mono 0 Ioo_subset_Ico_self
  have hlim_fixed :
      Tendsto (fun t ↦ ∫ y : EuclideanSpace ℝ (Fin 2), n t y * φ y) (𝓝[>] 0)
        (𝓝 ((heatKernel s ⋆ n₀) z)) := by
    have hcont : ContinuousWithinAt
        (fun t ↦ ∫ y : EuclideanSpace ℝ (Fin 2), n t y * φ y) (Set.Ico 0 T) 0 :=
      hn.1.2.1.2 φ hφ_mem 0 ⟨le_rfl, hn.1.1⟩
    have h0eq : ∫ y : EuclideanSpace ℝ (Fin 2), n 0 y * φ y = (heatKernel s ⋆ n₀) z := by
      rw [convolution_lsmul_swap]
      refine integral_congr_ae (hn.1.2.2.1.mono fun y hy ↦ ?_)
      simp only [smul_eq_mul, φ, hy, mul_comm]
    rw [← h0eq]
    exact hcont.tendsto.mono_left hnhds
  have hlim_mass :
      Tendsto (fun t ↦ ∫ y : EuclideanSpace ℝ (Fin 2), n t y) (𝓝[>] 0)
        (𝓝 (∫ y : EuclideanSpace ℝ (Fin 2), n₀ y)) := by
    have hcont := hn.1.2.1.continuousOn_integral 0 ⟨le_rfl, hn.1.1⟩
    have h0eq : ∫ y : EuclideanSpace ℝ (Fin 2), n 0 y =
        ∫ y : EuclideanSpace ℝ (Fin 2), n₀ y := integral_congr_ae hn.1.2.2.1
    rw [← h0eq]
    exact hcont.tendsto.mono_left hnhds
  let ε : ℝ → ℝ := fun t ↦
    ((4 * π * (s - t))⁻¹ - (4 * π * s)⁻¹) + (4 * π * s)⁻¹ * (exp (-1) * (t / (s - t)))
  have hε_lim : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hsub : Tendsto (fun t : ℝ ↦ s - t) (𝓝[>] 0) (𝓝 s) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub hid
    have hinv : Tendsto (fun t : ℝ ↦ (4 * π * (s - t))⁻¹) (𝓝[>] 0) (𝓝 (4 * π * s)⁻¹) :=
      (tendsto_const_nhds.mul hsub).inv₀ (by positivity)
    have hdiv : Tendsto (fun t : ℝ ↦ t / (s - t)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hid.div hsub hs.ne'
    have hfull : Tendsto ε (𝓝[>] 0)
        (𝓝 (((4 * π * s)⁻¹ - (4 * π * s)⁻¹) + (4 * π * s)⁻¹ * (exp (-1) * 0))) :=
      (hinv.sub tendsto_const_nhds).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hdiv))
    simpa using hfull
  have hprod_lim :
      Tendsto (fun t ↦ ε t * ∫ y : EuclideanSpace ℝ (Fin 2), n t y) (𝓝[>] 0) (𝓝 0) := by
    simpa using hε_lim.mul hlim_mass
  have hdiff_bound : ∀ᶠ t in 𝓝[>] 0,
      ‖(heatKernel (s - t) ⋆ n t) z - ∫ y : EuclideanSpace ℝ (Fin 2), n t y * φ y‖ ≤
        ε t * ∫ y : EuclideanSpace ℝ (Fin 2), n t y := by
    have hmem : Set.Ioo 0 (min s T) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hs hn.1.1)
    filter_upwards [hmem] with t ht
    have ht0 : 0 < t := ht.1
    have hts : t < s := ht.2.trans_le (min_le_left _ _)
    have htT : t < T := ht.2.trans_le (min_le_right _ _)
    have hnt_int : Integrable (n t) := hn.1.2.1.1 t ⟨ht0.le, htT⟩
    have hnt_nn : 0 ≤ᵐ[volume] n t := hn.2 t ⟨ht0.le, htT⟩
    have hst : 0 < s - t := sub_pos.mpr hts
    have hint1 :
        Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦ heatKernel (s - t) (z - y) * n t y := by
      refine (hnt_int.norm.const_mul
        ((4 * π * (s - t)) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2))).mono' ?_ ?_
      · exact (((contDiff_heatKernel (E := EuclideanSpace ℝ (Fin 2)) (k := ⊤)
          (s - t)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hnt_int.aestronglyMeasurable)
      · filter_upwards with y
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hst _).le]
        exact mul_le_mul_of_nonneg_right (heatKernel_le hst _) (norm_nonneg _)
    have hint2 : Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦ heatKernel s (z - y) * n t y := by
      refine (hnt_int.norm.const_mul
        ((4 * π * s) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2))).mono' ?_ ?_
      · exact hφ_meas.mul hnt_int.aestronglyMeasurable
      · filter_upwards with y
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hs _).le]
        exact mul_le_mul_of_nonneg_right (heatKernel_le hs _) (norm_nonneg _)
    have heq_conv :
        (heatKernel (s - t) ⋆ n t) z - ∫ y : EuclideanSpace ℝ (Fin 2), n t y * φ y =
          ∫ y : EuclideanSpace ℝ (Fin 2),
            (heatKernel (s - t) (z - y) - heatKernel s (z - y)) * n t y := by
      rw [convolution_lsmul_swap]
      simp only [smul_eq_mul]
      have hcomm :
          (∫ y : EuclideanSpace ℝ (Fin 2), n t y * φ y) =
            ∫ y : EuclideanSpace ℝ (Fin 2), heatKernel s (z - y) * n t y := by
        congr 1; ext y; simp [φ, mul_comm]
      rw [hcomm, ← integral_sub hint1 hint2]
      congr 1; ext y; ring
    rw [heq_conv]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ε t * n t y) :=
      hnt_int.const_mul _
    rw [← integral_const_mul]
    refine integral_mono_ae (hint1.sub hint2 |>.norm |>.congr
      (ae_of_all _ fun y ↦ by simp [sub_mul])) hint_rhs ?_
    filter_upwards [hnt_nn] with y hy0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy0]
    exact mul_le_mul_of_nonneg_right (abs_heatKernel_sub_heatKernel_le ht0 hts (z - y)) hy0
  have hzero_lim :
      Tendsto (fun t ↦ (heatKernel (s - t) ⋆ n t) z -
        ∫ y : EuclideanSpace ℝ (Fin 2), n t y * φ y) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' hdiff_bound hprod_lim
  have hsum := hzero_lim.add hlim_fixed
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Attachment for `IsNonnegTwoDPKSMildSolutionUpTo` when `0 < s`. -/
theorem IsNonnegTwoDPKSMildSolutionUpTo.tendsto_heatKernel_convolution_sub_zero_right
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n) {s : ℝ} (hs : 0 < s)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ (heatKernel (s - t) ⋆ n t) z) (𝓝[>] 0) (𝓝 ((heatKernel s ⋆ n₀) z)) := by
  obtain ⟨r, hr0, hr_lt⟩ := exists_between hn.1
  have hT_pos : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hr_lt.ne_top
  have hT_lt : ENNReal.ofReal r.toReal < T_star := by rwa [ENNReal.ofReal_toReal hr_lt.ne_top]
  exact (hn.2 r.toReal hT_pos hT_lt).tendsto_heatKernel_convolution_sub_zero_right hs z

end Attachment

end PatlakKellerSegel

end
