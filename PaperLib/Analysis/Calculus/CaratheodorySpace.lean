/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Bounded Smooth Carathéodory Function Spaces and Trajectory Evaluation

This module constructs the canonical Banach space $\mathcal{G}^k(\mu; E, F)$
(`MeasureTheory.CaratheodoryCk`) of Carathéodory functions `g : Ω → E → F` over an arbitrary
measure space `(Ω, μ)` between real normed spaces `E` and `F` that are `μ`-almost everywhere `C^k`
in `x : E`, `μ`-almost everywhere strongly measurable in `t : Ω` at each `x : E`, and have finite
`μ`-essential supremum of spatial Fréchet derivatives up to order `k`, modulo `μ`-null sets.
Without separability assumptions on `E`, we establish Banach completeness when `F` is complete,
continuous injective order embeddings, almost-everywhere Lipschitz and Taylor bounds, bounded
linear evaluation along `Lp E ⊤ μ` trajectories together with Fréchet derivative evaluation,
isometric state-independent lifting from `Lp F ⊤ μ`, and concrete `[Nontrivial]` and
regularity-separation witnesses.

## Main declarations

* `MeasureTheory.IsPreCaratheodoryCk`, `MeasureTheory.caratheodoryENorm`,
  `MeasureTheory.caratheodoryPreNorm`, `MeasureTheory.caratheodoryPreNorm_eq_zero_iff`:
  bounded `C^k`-Carathéodory representatives, seminorms, algebraic closure, and `μ`-a.e. kernel.
* `MeasureTheory.CaratheodoryCk`, `MeasureTheory.CaratheodoryCk.mkOfPre`,
  `MeasureTheory.CaratheodoryCk.rep`, `MeasureTheory.CaratheodoryCk.ext_ae`,
  `MeasureTheory.CaratheodoryCk.norm_eq_sum`: quotient normed vector space and Banach completeness.
* `MeasureTheory.CaratheodoryCk.castLE`, `MeasureTheory.CaratheodoryCk.ae_norm_rep_le`,
  `MeasureTheory.CaratheodoryCk.ae_norm_fderiv_rep_le`,
  `MeasureTheory.CaratheodoryCk.ae_norm_rep_sub_le`,
  `MeasureTheory.CaratheodoryCk.ae_norm_fderiv_rep_sub_le`: order embeddings and Lipschitz bounds.
* `MeasureTheory.CaratheodoryCk.evalAlong`, `MeasureTheory.CaratheodoryCk.evalFDerivAlong`,
  `MeasureTheory.CaratheodoryCk.constX`: trajectory evaluation and state-independent lifting.
* `MeasureTheory.indicatorSinWitness`, `MeasureTheory.indicatorSinCk`,
  `MeasureTheory.linearXWitness`, `MeasureTheory.scaledFreqSinWitness`: concrete witnesses.

## References

* Jonathan R. Cangelosi, Matthias Heinkenschloss, *Sensitivity of ODE Solutions and Quantities
  of Interest with Respect to Component Functions in the Dynamics*, arXiv:2411.09655 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Pre-space predicate and derivative essential-supremum seminorms -/

section PreCaratheodory

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `g : Ω → E → F` satisfies `IsPreCaratheodoryCk μ k g` if `g t` is `C^k` on `E` for
`μ`-almost every `t`, `t ↦ g t x` is `μ`-almost everywhere strongly measurable for every `x : E`,
and the `μ`-essential supremum of `⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ` is finite for every
`n ≤ k`. -/
def IsPreCaratheodoryCk (μ : Measure Ω) (k : ℕ) (g : Ω → E → F) : Prop :=
  (∀ᵐ t ∂μ, ContDiff ℝ k (g t)) ∧
    (∀ x : E, AEStronglyMeasurable (fun t ↦ g t x) μ) ∧
    (∀ n ≤ k, essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ) μ < ⊤)

theorem isPreCaratheodoryCk_def (μ : Measure Ω) (k : ℕ) (g : Ω → E → F) :
    IsPreCaratheodoryCk μ k g ↔
      (∀ᵐ t ∂μ, ContDiff ℝ k (g t)) ∧
        (∀ x : E, AEStronglyMeasurable (fun t ↦ g t x) μ) ∧
        (∀ n ≤ k, essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ) μ < ⊤) := Iff.rfl

@[simp, grind =]
theorem isPreCaratheodoryCk_iff {μ : Measure Ω} {k : ℕ} {g : Ω → E → F} :
    IsPreCaratheodoryCk μ k g ↔
      (∀ᵐ t ∂μ, ContDiff ℝ k (g t)) ∧
        (∀ x : E, AEStronglyMeasurable (fun t ↦ g t x) μ) ∧
        (∀ n ≤ k, essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ) μ < ⊤) := Iff.rfl

/-- Order-`n` extended derivative essential-supremum seminorm
`essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ) μ`. -/
noncomputable def caratheodoryENorm (μ : Measure Ω) (n : ℕ) (g : Ω → E → F) : ℝ≥0∞ :=
  essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ) μ

theorem caratheodoryENorm_def (μ : Measure Ω) (n : ℕ) (g : Ω → E → F) :
    caratheodoryENorm μ n g = essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ) μ := rfl

/-- Inhomogeneous real `C^k`-Carathéodory seminorm
`∑ n ∈ Finset.range (k + 1), (caratheodoryENorm μ n g).toReal`. -/
noncomputable def caratheodoryPreNorm (μ : Measure Ω) (k : ℕ) (g : Ω → E → F) : ℝ :=
  ∑ n ∈ Finset.range (k + 1), (caratheodoryENorm μ n g).toReal

theorem caratheodoryPreNorm_def (μ : Measure Ω) (k : ℕ) (g : Ω → E → F) :
    caratheodoryPreNorm μ k g =
      ∑ n ∈ Finset.range (k + 1), (caratheodoryENorm μ n g).toReal := rfl

theorem IsPreCaratheodoryCk.ae_contDiff {μ : Measure Ω} {k : ℕ} {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) : ∀ᵐ t ∂μ, ContDiff ℝ k (g t) := hg.1

theorem IsPreCaratheodoryCk.aestronglyMeasurable {μ : Measure Ω} {k : ℕ} {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) (x : E) : AEStronglyMeasurable (fun t ↦ g t x) μ := hg.2.1 x

theorem IsPreCaratheodoryCk.essSup_lt_top {μ : Measure Ω} {k n : ℕ} {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) (hn : n ≤ k) :
    essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g t) x‖ₑ) μ < ⊤ := hg.2.2 n hn

theorem IsPreCaratheodoryCk.caratheodoryENorm_lt_top {μ : Measure Ω} {k n : ℕ} {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) (hn : n ≤ k) : caratheodoryENorm μ n g < ⊤ := hg.2.2 n hn

theorem IsPreCaratheodoryCk.caratheodoryENorm_ne_top {μ : Measure Ω} {k n : ℕ} {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) (hn : n ≤ k) : caratheodoryENorm μ n g ≠ ⊤ :=
  (hg.caratheodoryENorm_lt_top hn).ne

private lemma iteratedFDeriv_smul_field (c : ℝ) (n : ℕ) (f : E → F) (x : E) :
    iteratedFDeriv ℝ n (fun y ↦ c • f y) x = c • iteratedFDeriv ℝ n f x := by
  induction n generalizing x with
  | zero => ext m; simp
  | succ m ih =>
    ext v
    rw [iteratedFDeriv_succ_apply_left, smul_apply, iteratedFDeriv_succ_apply_left,
      show iteratedFDeriv ℝ m (fun y ↦ c • f y) = c • iteratedFDeriv ℝ m f from funext (ih ·),
      fderiv_const_smul_field (𝕜 := ℝ) (f := iteratedFDeriv ℝ m f) c]
    rfl

/-- Null-set invariance of `caratheodoryENorm`. -/
theorem caratheodoryENorm_congr_ae {μ : Measure Ω} (n : ℕ) {g₁ g₂ : Ω → E → F}
    (h : ∀ᵐ t ∂μ, ∀ x : E, g₁ t x = g₂ t x) :
    caratheodoryENorm μ n g₁ = caratheodoryENorm μ n g₂ :=
  essSup_congr_ae (h.mono fun t ht ↦ by dsimp only; rw [show g₁ t = g₂ t from funext ht])

/-- Null-set invariance of `caratheodoryPreNorm`. -/
theorem caratheodoryPreNorm_congr_ae {μ : Measure Ω} (k : ℕ) {g₁ g₂ : Ω → E → F}
    (h : ∀ᵐ t ∂μ, ∀ x : E, g₁ t x = g₂ t x) :
    caratheodoryPreNorm μ k g₁ = caratheodoryPreNorm μ k g₂ :=
  Finset.sum_congr rfl fun n _ ↦ by rw [caratheodoryENorm_congr_ae n h]

/-- Null-set invariance of `IsPreCaratheodoryCk`. -/
theorem IsPreCaratheodoryCk.congr_ae {μ : Measure Ω} {k : ℕ} {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (h : ∀ᵐ t ∂μ, ∀ x : E, g₁ t x = g₂ t x) :
    IsPreCaratheodoryCk μ k g₂ := by
  refine ⟨?_, fun x ↦ (hg₁.aestronglyMeasurable x).congr (h.mono fun _ ht ↦ ht x), fun n hn ↦ ?_⟩
  · filter_upwards [hg₁.ae_contDiff, h] with t hc ht; rwa [← funext ht]
  · rw [← caratheodoryENorm_def, ← caratheodoryENorm_congr_ae n h]
    exact hg₁.caratheodoryENorm_lt_top hn

@[simp] theorem caratheodoryENorm_zero (μ : Measure Ω) (n : ℕ) :
    caratheodoryENorm μ n (0 : Ω → E → F) = 0 := by
  rw [caratheodoryENorm_def]
  rw [show (fun t : Ω ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n ((0 : Ω → E → F) t) x‖ₑ) = 0 by
    ext t; simp [iteratedFDeriv_zero]]
  exact ENNReal.essSup_eq_zero_iff.mpr Filter.EventuallyEq.rfl

@[simp] theorem caratheodoryENorm_neg (μ : Measure Ω) (n : ℕ) (g : Ω → E → F) :
    caratheodoryENorm μ n (-g) = caratheodoryENorm μ n g := by
  refine essSup_congr_ae (ae_of_all μ fun t ↦ ?_)
  dsimp only
  rw [show (fun x : E ↦ ‖iteratedFDeriv ℝ n ((-g) t) x‖ₑ) =
      fun x : E ↦ ‖iteratedFDeriv ℝ n (g t) x‖ₑ by
    ext x; change ‖iteratedFDeriv ℝ n (-(g t)) x‖ₑ = _; rw [iteratedFDeriv_neg_apply, eNorm_neg]]

/-- Positive scalar homogeneity of `caratheodoryENorm` over `ℝ`. -/
theorem caratheodoryENorm_smul (μ : Measure Ω) (n : ℕ) (c : ℝ) (g : Ω → E → F) :
    caratheodoryENorm μ n (c • g) = ‖c‖ₑ * caratheodoryENorm μ n g := by
  rw [caratheodoryENorm_def, caratheodoryENorm_def, ← ENNReal.essSup_const_mul]
  refine essSup_congr_ae (ae_of_all μ fun t ↦ ?_)
  dsimp only; rw [ENNReal.mul_iSup, show (fun x : E ↦ ‖iteratedFDeriv ℝ n ((c • g) t) x‖ₑ) =
      fun x : E ↦ ‖c‖ₑ * ‖iteratedFDeriv ℝ n (g t) x‖ₑ by
    ext x; change ‖iteratedFDeriv ℝ n (fun y ↦ c • g t y) x‖ₑ = _
    rw [iteratedFDeriv_smul_field, eNorm_smul]]

/-- Subadditivity of `caratheodoryENorm` for functions that are `μ`-a.e. `C^n`. -/
theorem caratheodoryENorm_add_le {μ : Measure Ω} {n : ℕ} {g₁ g₂ : Ω → E → F}
    (hg₁ : ∀ᵐ t ∂μ, ContDiff ℝ n (g₁ t)) (hg₂ : ∀ᵐ t ∂μ, ContDiff ℝ n (g₂ t)) :
    caratheodoryENorm μ n (g₁ + g₂) ≤ caratheodoryENorm μ n g₁ + caratheodoryENorm μ n g₂ := by
  refine (essSup_mono_ae ?_).trans (ENNReal.essSup_add_le _ _)
  filter_upwards [hg₁, hg₂] with t hc₁ hc₂
  refine iSup_le fun x ↦ ?_
  change ‖iteratedFDeriv ℝ n (g₁ t + g₂ t) x‖ₑ ≤ _
  rw [iteratedFDeriv_add_apply hc₁.contDiffAt hc₂.contDiffAt]
  exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun y ↦ ‖iteratedFDeriv ℝ n (g₁ t) y‖ₑ) x)
    (le_iSup (fun y ↦ ‖iteratedFDeriv ℝ n (g₂ t) y‖ₑ) x))

/-- The zero map satisfies `IsPreCaratheodoryCk μ k`. -/
theorem isPreCaratheodoryCk_zero (μ : Measure Ω) (k : ℕ) :
    IsPreCaratheodoryCk μ k (0 : Ω → E → F) :=
  ⟨ae_of_all μ fun _ ↦ contDiff_const, fun _ ↦ aestronglyMeasurable_const, fun n _ ↦ by
    rw [← caratheodoryENorm_def, caratheodoryENorm_zero]; exact ENNReal.zero_lt_top⟩

/-- Any constant map `(t, x) ↦ c` satisfies `IsPreCaratheodoryCk μ k`. -/
theorem isPreCaratheodoryCk_const (μ : Measure Ω) (k : ℕ) (c : F) :
    IsPreCaratheodoryCk μ k (fun (_ : Ω) (_ : E) ↦ c) := by
  refine ⟨ae_of_all μ fun _ ↦ contDiff_const, fun _ ↦ aestronglyMeasurable_const, fun n _ ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · refine (essSup_le_of_ae_le ‖c‖ₑ (ae_of_all μ fun _ ↦ iSup_le fun _ ↦ ?_)).trans_lt eNorm_lt_top
    rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
  · refine (essSup_le_of_ae_le 0 (ae_of_all μ fun _ ↦ iSup_le fun _ ↦ ?_)).trans_lt
      ENNReal.zero_lt_top
    simp [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) hn c]

/-- Closure of `IsPreCaratheodoryCk` under addition. -/
theorem IsPreCaratheodoryCk.add {μ : Measure Ω} {k : ℕ} {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (hg₂ : IsPreCaratheodoryCk μ k g₂) :
    IsPreCaratheodoryCk μ k (g₁ + g₂) :=
  ⟨(hg₁.ae_contDiff.and hg₂.ae_contDiff).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.add h₂,
    fun x ↦ (hg₁.aestronglyMeasurable x).add (hg₂.aestronglyMeasurable x), fun n hn ↦ by
      rw [← caratheodoryENorm_def]
      exact (caratheodoryENorm_add_le
        (hg₁.ae_contDiff.mono fun _ h ↦ h.of_le (by exact_mod_cast hn))
        (hg₂.ae_contDiff.mono fun _ h ↦ h.of_le (by exact_mod_cast hn))).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hg₁.caratheodoryENorm_lt_top hn, hg₂.caratheodoryENorm_lt_top hn⟩)⟩

/-- Closure of `IsPreCaratheodoryCk` under real scalar multiplication. -/
theorem IsPreCaratheodoryCk.smul {μ : Measure Ω} {k : ℕ} (c : ℝ) {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) : IsPreCaratheodoryCk μ k (c • g) :=
  ⟨hg.ae_contDiff.mono fun _ h ↦ h.const_smul c,
    fun x ↦ (hg.aestronglyMeasurable x).const_smul c, fun n hn ↦ by
      rw [← caratheodoryENorm_def, caratheodoryENorm_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top (hg.caratheodoryENorm_lt_top hn)⟩

/-- Closure of `IsPreCaratheodoryCk` under negation. -/
theorem IsPreCaratheodoryCk.neg {μ : Measure Ω} {k : ℕ} {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) : IsPreCaratheodoryCk μ k (-g) := by
  simpa using hg.smul (-1 : ℝ)

/-- Closure of `IsPreCaratheodoryCk` under subtraction. -/
theorem IsPreCaratheodoryCk.sub {μ : Measure Ω} {k : ℕ} {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (hg₂ : IsPreCaratheodoryCk μ k g₂) :
    IsPreCaratheodoryCk μ k (g₁ - g₂) := sub_eq_add_neg g₁ g₂ ▸ hg₁.add hg₂.neg

/-- Order monotonicity of `IsPreCaratheodoryCk` for `k ≤ l`. -/
theorem IsPreCaratheodoryCk.mono {μ : Measure Ω} {k l : ℕ} (hkl : k ≤ l) {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ l g) : IsPreCaratheodoryCk μ k g :=
  ⟨hg.ae_contDiff.mono fun _ h ↦ h.of_le (by exact_mod_cast hkl),
    hg.aestronglyMeasurable, fun _ hn ↦ hg.essSup_lt_top (hn.trans hkl)⟩

/-- Nonnegativity of `caratheodoryPreNorm`. -/
theorem caratheodoryPreNorm_nonneg (μ : Measure Ω) (k : ℕ) (g : Ω → E → F) :
    0 ≤ caratheodoryPreNorm μ k g := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

@[simp] theorem caratheodoryPreNorm_zero (μ : Measure Ω) (k : ℕ) :
    caratheodoryPreNorm μ k (0 : Ω → E → F) = 0 := by simp [caratheodoryPreNorm_def]

@[simp] theorem caratheodoryPreNorm_neg (μ : Measure Ω) (k : ℕ) (g : Ω → E → F) :
    caratheodoryPreNorm μ k (-g) = caratheodoryPreNorm μ k g := by simp [caratheodoryPreNorm_def]

/-- Absolute scalar homogeneity of `caratheodoryPreNorm`. -/
theorem caratheodoryPreNorm_smul (μ : Measure Ω) (k : ℕ) (c : ℝ) (g : Ω → E → F) :
    caratheodoryPreNorm μ k (c • g) = |c| * caratheodoryPreNorm μ k g := by
  rw [caratheodoryPreNorm_def, caratheodoryPreNorm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [caratheodoryENorm_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- Triangle inequality for `caratheodoryPreNorm` on `IsPreCaratheodoryCk μ k`. -/
theorem caratheodoryPreNorm_add_le {μ : Measure Ω} {k : ℕ} {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (hg₂ : IsPreCaratheodoryCk μ k g₂) :
    caratheodoryPreNorm μ k (g₁ + g₂) ≤
      caratheodoryPreNorm μ k g₁ + caratheodoryPreNorm μ k g₂ := by
  rw [caratheodoryPreNorm_def, caratheodoryPreNorm_def, caratheodoryPreNorm_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hf₁ := hg₁.caratheodoryENorm_ne_top hnk
  have hf₂ := hg₂.caratheodoryENorm_ne_top hnk
  rw [← ENNReal.toReal_add hf₁ hf₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩) (caratheodoryENorm_add_le
    (hg₁.ae_contDiff.mono fun _ h ↦ h.of_le (by exact_mod_cast hnk))
    (hg₂.ae_contDiff.mono fun _ h ↦ h.of_le (by exact_mod_cast hnk)))

/-- Difference triangle inequality for `caratheodoryPreNorm` on `IsPreCaratheodoryCk μ k`. -/
theorem caratheodoryPreNorm_sub_le {μ : Measure Ω} {k : ℕ} {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (hg₂ : IsPreCaratheodoryCk μ k g₂) :
    caratheodoryPreNorm μ k (g₁ - g₂) ≤
      caratheodoryPreNorm μ k g₁ + caratheodoryPreNorm μ k g₂ := by
  rw [sub_eq_add_neg, ← caratheodoryPreNorm_neg μ k g₂]
  exact caratheodoryPreNorm_add_le hg₁ hg₂.neg

/-- Monotonicity of `caratheodoryPreNorm` in the differentiability order `k ≤ l`. -/
theorem caratheodoryPreNorm_mono (μ : Measure Ω) {k l : ℕ} (hkl : k ≤ l) (g : Ω → E → F) :
    caratheodoryPreNorm μ k g ≤ caratheodoryPreNorm μ l g :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkl 1))
    fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Exact `μ`-a.e. zero characterization of the kernel of `caratheodoryPreNorm` on
`IsPreCaratheodoryCk μ k`. -/
theorem caratheodoryPreNorm_eq_zero_iff {μ : Measure Ω} {k : ℕ} {g : Ω → E → F}
    (hg : IsPreCaratheodoryCk μ k g) :
    caratheodoryPreNorm μ k g = 0 ↔ ∀ᵐ t ∂μ, ∀ x : E, g t x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ (caratheodoryPreNorm_congr_ae k hae).trans
    (caratheodoryPreNorm_zero μ k)⟩
  rw [caratheodoryPreNorm_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at h0
  have henorm0 : caratheodoryENorm μ 0 g = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (h0 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
      |>.resolve_right (hg.caratheodoryENorm_ne_top (Nat.zero_le k))
  rw [caratheodoryENorm_def, ENNReal.essSup_eq_zero_iff] at henorm0
  filter_upwards [henorm0] with t ht x
  have hx : ‖iteratedFDeriv ℝ 0 (g t) x‖ₑ ≤ 0 :=
    (le_iSup (fun y : E ↦ ‖iteratedFDeriv ℝ 0 (g t) y‖ₑ) x).trans (le_of_eq ht)
  have hnorm0 : ‖iteratedFDeriv ℝ 0 (g t) x‖ = 0 :=
    norm_eq_zero.mpr (eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp hx))
  rw [norm_iteratedFDeriv_zero] at hnorm0
  exact norm_eq_zero.mp hnorm0

end PreCaratheodory

/-! ### 2. Quotient Banach space `CaratheodoryCk μ E F k` -/

section BanachSpace

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Submodule of `Ω → E → F` consisting of bounded `C^k`-Carathéodory representatives. -/
def preCaratheodorySubmodule (μ : Measure Ω) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) : Submodule ℝ (Ω → E → F) where
  carrier := {g | IsPreCaratheodoryCk μ k g}
  zero_mem' := isPreCaratheodoryCk_zero μ k
  add_mem' hg₁ hg₂ := hg₁.add hg₂
  smul_mem' c _ hg := hg.smul c

/-- Submodule of `preCaratheodorySubmodule μ E F k` consisting of `μ`-almost everywhere zero
maps. -/
def aeZeroCaratheodorySubmodule (μ : Measure Ω) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    Submodule ℝ (preCaratheodorySubmodule μ E F k) where
  carrier := {g | ∀ᵐ t ∂μ, ∀ x : E, g.val t x = 0}
  zero_mem' := ae_of_all μ fun _ _ ↦ rfl
  add_mem' {a b} hg₁ hg₂ := by
    change ∀ᵐ t ∂μ, ∀ x : E, a.val t x + b.val t x = 0
    filter_upwards [hg₁, hg₂] with t ht₁ ht₂ x using by simp [ht₁ x, ht₂ x]
  smul_mem' c {a} hg := by
    change ∀ᵐ t ∂μ, ∀ x : E, c • a.val t x = 0
    filter_upwards [hg] with t ht x using by simp [ht x]

/-- The Banach space $\mathcal{G}^k(\mu; E, F)$ of bounded $C^k$-Carathéodory functions
`g : Ω → E → F` modulo `μ`-null sets. -/
structure CaratheodoryCk (μ : Measure Ω) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) where
  /-- Underlying `μ`-a.e. equivalence class in the quotient of `preCaratheodorySubmodule` by
  `aeZeroCaratheodorySubmodule`. -/
  ofQuot : preCaratheodorySubmodule μ E F k ⧸ aeZeroCaratheodorySubmodule μ E F k

namespace CaratheodoryCk

section AlgebraicAndNorm

variable {μ : Measure Ω} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

@[ext] theorem ext_ofQuot {g₁ g₂ : CaratheodoryCk μ E F k} (h : g₁.ofQuot = g₂.ofQuot) :
    g₁ = g₂ := by cases g₁; cases g₂; congr

/-- Injectivity of the underlying quotient projection `ofQuot`. -/
theorem ofQuot_injective : Function.Injective (ofQuot (μ := μ) (E := E) (F := F) (k := k)) :=
  fun _ _ ↦ ext_ofQuot

/-- Zero element of `CaratheodoryCk μ E F k`. -/
instance instZero : Zero (CaratheodoryCk μ E F k) := ⟨⟨0⟩⟩

/-- Addition on `CaratheodoryCk μ E F k`. -/
instance instAdd : Add (CaratheodoryCk μ E F k) := ⟨fun g₁ g₂ ↦ ⟨g₁.ofQuot + g₂.ofQuot⟩⟩

/-- Negation on `CaratheodoryCk μ E F k`. -/
instance instNeg : Neg (CaratheodoryCk μ E F k) := ⟨fun g ↦ ⟨-g.ofQuot⟩⟩

/-- Subtraction on `CaratheodoryCk μ E F k`. -/
instance instSub : Sub (CaratheodoryCk μ E F k) := ⟨fun g₁ g₂ ↦ ⟨g₁.ofQuot - g₂.ofQuot⟩⟩

/-- Natural-number scalar multiplication on `CaratheodoryCk μ E F k`. -/
instance instNSMul : SMul ℕ (CaratheodoryCk μ E F k) := ⟨fun n g ↦ ⟨n • g.ofQuot⟩⟩

/-- Integer scalar multiplication on `CaratheodoryCk μ E F k`. -/
instance instZSMul : SMul ℤ (CaratheodoryCk μ E F k) := ⟨fun z g ↦ ⟨z • g.ofQuot⟩⟩

/-- Real scalar multiplication on `CaratheodoryCk μ E F k`. -/
instance instSMul : SMul ℝ (CaratheodoryCk μ E F k) := ⟨fun c g ↦ ⟨c • g.ofQuot⟩⟩

/-- Additive commutative group structure on `CaratheodoryCk μ E F k`. -/
instance instAddCommGroup : AddCommGroup (CaratheodoryCk μ E F k) :=
  ofQuot_injective.addCommGroup ofQuot rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `CaratheodoryCk μ E F k`. -/
instance instModule : Module ℝ (CaratheodoryCk μ E F k) :=
  ofQuot_injective.module ℝ { toFun := ofQuot, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Quotient norm on `CaratheodoryCk μ E F k` induced by `caratheodoryPreNorm μ k`. -/
noncomputable instance instNorm : Norm (CaratheodoryCk μ E F k) where
  norm g := Quotient.liftOn' g.ofQuot (fun a ↦ caratheodoryPreNorm μ k a.val) fun a b hab ↦ by
    have hsub : ∀ᵐ t ∂μ, ∀ x : E, -a.val t x + b.val t x = 0 :=
      QuotientAddGroup.leftRel_apply.mp hab
    exact caratheodoryPreNorm_congr_ae k (hsub.mono fun _ ht x ↦ neg_add_eq_zero.mp (ht x))

/-- Equivalence class in `CaratheodoryCk μ E F k` of `g` satisfying `IsPreCaratheodoryCk μ k g`. -/
def mkOfPre (g : Ω → E → F) (hg : IsPreCaratheodoryCk μ k g) : CaratheodoryCk μ E F k :=
  ⟨Submodule.Quotient.mk ⟨g, hg⟩⟩

theorem mkOfPre_def (g : Ω → E → F) (hg : IsPreCaratheodoryCk μ k g) :
    mkOfPre g hg = ⟨Submodule.Quotient.mk ⟨g, hg⟩⟩ := rfl

@[simp] theorem mkOfPre_zero :
    mkOfPre (0 : Ω → E → F) (isPreCaratheodoryCk_zero μ k) = (0 : CaratheodoryCk μ E F k) := rfl

theorem mkOfPre_add {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (hg₂ : IsPreCaratheodoryCk μ k g₂) :
    mkOfPre (g₁ + g₂) (hg₁.add hg₂) = mkOfPre g₁ hg₁ + mkOfPre g₂ hg₂ := rfl

theorem mkOfPre_neg {g : Ω → E → F} (hg : IsPreCaratheodoryCk μ k g) :
    mkOfPre (-g) hg.neg = -mkOfPre g hg := rfl

theorem mkOfPre_sub {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (hg₂ : IsPreCaratheodoryCk μ k g₂) :
    mkOfPre (g₁ - g₂) (hg₁.sub hg₂) = mkOfPre g₁ hg₁ - mkOfPre g₂ hg₂ := rfl

theorem mkOfPre_smul (c : ℝ) {g : Ω → E → F} (hg : IsPreCaratheodoryCk μ k g) :
    mkOfPre (c • g) (hg.smul c) = c • mkOfPre g hg := rfl

/-- Two pre-Carathéodory functions define the same element of `CaratheodoryCk μ E F k` iff they
agree on `E` for `μ`-almost every `t : Ω`. -/
theorem mkOfPre_eq_mkOfPre_iff {g₁ g₂ : Ω → E → F}
    (hg₁ : IsPreCaratheodoryCk μ k g₁) (hg₂ : IsPreCaratheodoryCk μ k g₂) :
    mkOfPre g₁ hg₁ = mkOfPre g₂ hg₂ ↔ ∀ᵐ t ∂μ, ∀ x : E, g₁ t x = g₂ t x := by
  rw [mkOfPre_def, mkOfPre_def, mk.injEq, Submodule.Quotient.eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ∀ᵐ t ∂μ, ∀ x : E, g₁ t x - g₂ t x = 0 := h
    exact h'.mono fun _ ht x ↦ sub_eq_zero.mp (ht x)
  · change ∀ᵐ t ∂μ, ∀ x : E, g₁ t x - g₂ t x = 0
    exact h.mono fun _ ht x ↦ sub_eq_zero.mpr (ht x)

theorem mkOfPre_eq_zero_iff {g : Ω → E → F} (hg : IsPreCaratheodoryCk μ k g) :
    mkOfPre g hg = 0 ↔ ∀ᵐ t ∂μ, ∀ x : E, g t x = 0 := by
  simpa using mkOfPre_eq_mkOfPre_iff hg (isPreCaratheodoryCk_zero μ k)

@[simp] theorem norm_mkOfPre (g : Ω → E → F) (hg : IsPreCaratheodoryCk μ k g) :
    ‖mkOfPre g hg‖ = caratheodoryPreNorm μ k g := rfl

/-- Canonical representative `Ω → E → F` of an equivalence class in `CaratheodoryCk μ E F k`. -/
noncomputable def rep (g : CaratheodoryCk μ E F k) : Ω → E → F := g.ofQuot.out.val

theorem rep_def (g : CaratheodoryCk μ E F k) : g.rep = g.ofQuot.out.val := rfl

/-- The canonical representative `g.rep` satisfies `IsPreCaratheodoryCk μ k`. -/
theorem isPreCaratheodoryCk_rep (g : CaratheodoryCk μ E F k) :
    IsPreCaratheodoryCk μ k g.rep := g.ofQuot.out.property

/-- For `μ`-almost every `t`, `g.rep t` is `C^k` on `E`. -/
theorem ae_contDiff_rep (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ContDiff ℝ k (g.rep t) := g.isPreCaratheodoryCk_rep.ae_contDiff

/-- For every `x : E`, `t ↦ g.rep t x` is `μ`-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_rep (g : CaratheodoryCk μ E F k) (x : E) :
    AEStronglyMeasurable (fun t ↦ g.rep t x) μ := g.isPreCaratheodoryCk_rep.aestronglyMeasurable x

/-- For every `n ≤ k`, `caratheodoryENorm μ n g.rep < ⊤`. -/
theorem caratheodoryENorm_rep_lt_top (g : CaratheodoryCk μ E F k) {n : ℕ} (hn : n ≤ k) :
    caratheodoryENorm μ n g.rep < ⊤ := g.isPreCaratheodoryCk_rep.caratheodoryENorm_lt_top hn

@[simp] theorem mkOfPre_rep (g : CaratheodoryCk μ E F k) :
    mkOfPre g.rep g.isPreCaratheodoryCk_rep = g := by
  rcases g with ⟨q⟩; exact congrArg mk (Quotient.out_eq' q)

/-- The canonical representative of `mkOfPre g hg` agrees with `g` everywhere on `E` `μ`-a.e. -/
theorem rep_mkOfPre_ae (g : Ω → E → F) (hg : IsPreCaratheodoryCk μ k g) :
    ∀ᵐ t ∂μ, ∀ x : E, (mkOfPre g hg).rep t x = g t x :=
  (mkOfPre_eq_mkOfPre_iff (mkOfPre g hg).isPreCaratheodoryCk_rep hg).mp (mkOfPre_rep (mkOfPre g hg))

/-- Almost-everywhere extensionality of elements in `CaratheodoryCk μ E F k`. -/
theorem ext_ae {g₁ g₂ : CaratheodoryCk μ E F k} :
    g₁ = g₂ ↔ ∀ᵐ t ∂μ, ∀ x : E, g₁.rep t x = g₂.rep t x :=
  ⟨fun h ↦ h ▸ ae_of_all μ fun _ _ ↦ rfl, fun h ↦ by
    rw [← mkOfPre_rep g₁, ← mkOfPre_rep g₂]
    exact (mkOfPre_eq_mkOfPre_iff g₁.isPreCaratheodoryCk_rep g₂.isPreCaratheodoryCk_rep).mpr h⟩

/-- Equality criterion in `CaratheodoryCk μ E F k` from `μ`-a.e. agreement of representatives. -/
theorem ext_of_ae {g₁ g₂ : CaratheodoryCk μ E F k}
    (h : ∀ᵐ t ∂μ, ∀ x : E, g₁.rep t x = g₂.rep t x) : g₁ = g₂ := ext_ae.mpr h

/-- The representative of `0 : CaratheodoryCk μ E F k` vanishes on `E` `μ`-almost everywhere. -/
theorem rep_zero_ae : ∀ᵐ t ∂μ, ∀ x : E, (0 : CaratheodoryCk μ E F k).rep t x = 0 :=
  rep_mkOfPre_ae 0 (isPreCaratheodoryCk_zero μ k)

/-- Representative of a sum agrees `μ`-a.e. with the pointwise sum of representatives. -/
theorem rep_add_ae (g₁ g₂ : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, (g₁ + g₂).rep t x = g₁.rep t x + g₂.rep t x := by
  rw [show g₁ + g₂ = mkOfPre (g₁.rep + g₂.rep)
    (g₁.isPreCaratheodoryCk_rep.add g₂.isPreCaratheodoryCk_rep) by
      rw [mkOfPre_add g₁.isPreCaratheodoryCk_rep g₂.isPreCaratheodoryCk_rep,
        mkOfPre_rep, mkOfPre_rep]]
  exact rep_mkOfPre_ae _ _

/-- Representative of a difference agrees `μ`-a.e. with the difference of representatives. -/
theorem rep_sub_ae (g₁ g₂ : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, (g₁ - g₂).rep t x = g₁.rep t x - g₂.rep t x := by
  rw [show g₁ - g₂ = mkOfPre (g₁.rep - g₂.rep)
    (g₁.isPreCaratheodoryCk_rep.sub g₂.isPreCaratheodoryCk_rep) by
      rw [mkOfPre_sub g₁.isPreCaratheodoryCk_rep g₂.isPreCaratheodoryCk_rep,
        mkOfPre_rep, mkOfPre_rep]]
  exact rep_mkOfPre_ae _ _

/-- Representative of a negation agrees `μ`-a.e. with the negated representative. -/
theorem rep_neg_ae (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, (-g).rep t x = -g.rep t x := by
  rw [show -g = mkOfPre (-g.rep) g.isPreCaratheodoryCk_rep.neg by
    rw [mkOfPre_neg g.isPreCaratheodoryCk_rep, mkOfPre_rep]]
  exact rep_mkOfPre_ae _ _

/-- Representative of a scalar multiple agrees `μ`-a.e. with the scaled representative. -/
theorem rep_smul_ae (c : ℝ) (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, (c • g).rep t x = c • g.rep t x := by
  rw [show c • g = mkOfPre (c • g.rep) (g.isPreCaratheodoryCk_rep.smul c) by
    rw [mkOfPre_smul c g.isPreCaratheodoryCk_rep, mkOfPre_rep]]
  exact rep_mkOfPre_ae _ _

/-- The norm of `g : CaratheodoryCk μ E F k` equals `caratheodoryPreNorm μ k g.rep`. -/
theorem norm_eq_caratheodoryPreNorm_rep (g : CaratheodoryCk μ E F k) :
    ‖g‖ = caratheodoryPreNorm μ k g.rep := by conv_lhs => rw [← mkOfPre_rep g, norm_mkOfPre]

/-- Exact derivative essential-supremum sum formula for the norm on `CaratheodoryCk μ E F k`. -/
theorem norm_eq_sum (g : CaratheodoryCk μ E F k) :
    ‖g‖ = ∑ n ∈ Finset.range (k + 1),
      (essSup (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g.rep t) x‖ₑ) μ).toReal :=
  norm_eq_caratheodoryPreNorm_rep g

/-- Core normed-space axioms for `CaratheodoryCk μ E F k`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (CaratheodoryCk μ E F k) where
  norm_nonneg g := norm_eq_caratheodoryPreNorm_rep g ▸ caratheodoryPreNorm_nonneg μ k g.rep
  norm_smul c g := by
    rw [show c • g = mkOfPre (c • g.rep) (g.isPreCaratheodoryCk_rep.smul c) by
      rw [mkOfPre_smul c g.isPreCaratheodoryCk_rep, mkOfPre_rep],
      norm_mkOfPre, caratheodoryPreNorm_smul, Real.norm_eq_abs, norm_eq_caratheodoryPreNorm_rep]
  norm_triangle g₁ g₂ := by
    rw [show g₁ + g₂ = mkOfPre (g₁.rep + g₂.rep)
      (g₁.isPreCaratheodoryCk_rep.add g₂.isPreCaratheodoryCk_rep) by
        rw [mkOfPre_add g₁.isPreCaratheodoryCk_rep g₂.isPreCaratheodoryCk_rep,
          mkOfPre_rep, mkOfPre_rep],
      norm_mkOfPre, norm_eq_caratheodoryPreNorm_rep g₁, norm_eq_caratheodoryPreNorm_rep g₂]
    exact caratheodoryPreNorm_add_le g₁.isPreCaratheodoryCk_rep g₂.isPreCaratheodoryCk_rep
  norm_eq_zero_iff g := by
    rw [norm_eq_caratheodoryPreNorm_rep, caratheodoryPreNorm_eq_zero_iff g.isPreCaratheodoryCk_rep]
    exact ⟨fun h ↦ mkOfPre_rep g ▸ (mkOfPre_eq_zero_iff g.isPreCaratheodoryCk_rep).mpr h,
      fun h ↦ h ▸ rep_zero_ae⟩

/-- Normed additive commutative group structure on `CaratheodoryCk μ E F k`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (CaratheodoryCk μ E F k) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed vector space structure on `CaratheodoryCk μ E F k`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (CaratheodoryCk μ E F k) :=
  NormedSpace.ofCore normedSpaceCore

/-- Nontriviality of `CaratheodoryCk μ E F k` when `μ ≠ 0` and `F` is nontrivial. -/
instance instNontrivial [NeZero μ] [Nontrivial F] : Nontrivial (CaratheodoryCk μ E F k) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  have hpre := isPreCaratheodoryCk_const (E := E) μ k c
  exact ⟨mkOfPre _ hpre, 0, fun h ↦ hc (((mkOfPre_eq_zero_iff hpre).mp h).exists.choose_spec 0)⟩

end AlgebraicAndNorm

/-! ### 3. Order embeddings, pointwise bounds, and completeness -/

section BoundsAndCompleteness

universe uE uF

variable {μ : Measure Ω} {E : Type uE} {F : Type uF}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise `μ`-a.e. bound on `‖iteratedFDeriv ℝ n (g.rep t) x‖` by the `n`-th seminorm
summand. -/
theorem ae_norm_iteratedFDeriv_rep_le_toReal_enorm {n k : ℕ} (hn : n ≤ k)
    (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E,
      ‖iteratedFDeriv ℝ n (g.rep t) x‖ ≤ (caratheodoryENorm μ n g.rep).toReal := by
  have hne := g.isPreCaratheodoryCk_rep.caratheodoryENorm_ne_top hn
  filter_upwards [ENNReal.ae_le_essSup
    (fun t ↦ ⨆ x : E, ‖iteratedFDeriv ℝ n (g.rep t) x‖ₑ) (μ := μ)] with t ht x
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hne
    ((le_iSup (fun y : E ↦ ‖iteratedFDeriv ℝ n (g.rep t) y‖ₑ) x).trans ht)

/-- Pointwise `μ`-a.e. bound `‖iteratedFDeriv ℝ n (g.rep t) x‖ ≤ ‖g‖` for every `n ≤ k`. -/
theorem ae_norm_iteratedFDeriv_rep_le {n k : ℕ} (hn : n ≤ k) (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, ‖iteratedFDeriv ℝ n (g.rep t) x‖ ≤ ‖g‖ := by
  have hle : (caratheodoryENorm μ n g.rep).toReal ≤ ‖g‖ := by
    rw [norm_eq_caratheodoryPreNorm_rep, caratheodoryPreNorm_def]
    exact Finset.single_le_sum (f := fun m ↦ (caratheodoryENorm μ m g.rep).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact (ae_norm_iteratedFDeriv_rep_le_toReal_enorm hn g).mono fun _ ht x ↦ (ht x).trans hle

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma tendstoUniformly_of_uniform_bound {G : Type*} [SeminormedAddCommGroup G]
    {f : ℕ → E → G} {f_lim : E → G} {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hbd : ∀ N m : ℕ, N ≤ m → ∀ x : E, ‖f_lim x - f m x‖ ≤ B N) :
    TendstoUniformly f f_lim atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hB) ε hε
    have hBN : B N < ε := by
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_abs_self _) (hN N le_rfl)
    filter_upwards [eventually_ge_atTop N] with m hm x
    simpa [dist_eq_norm] using (hbd N m hm x).trans_lt hBN

private lemma exists_contDiff_limit_of_uniform_cauchy_aux :
    ∀ (k : ℕ) {G : Type (max uE uF)} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {f : ℕ → E → G} {B : ℕ → ℝ},
      Tendsto B atTop (𝓝 0) →
      (∀ m : ℕ, ContDiff ℝ k (f m)) →
      (∀ N m l : ℕ, N ≤ m → N ≤ l → ∀ n ≤ k, ∀ x : E,
        ‖iteratedFDeriv ℝ n (f m) x - iteratedFDeriv ℝ n (f l) x‖ ≤ B N) →
      ∃ f_lim : E → G, ContDiff ℝ k f_lim ∧
        (∀ x : E, Tendsto (fun m ↦ f m x) atTop (𝓝 (f_lim x))) ∧
        (∀ N m : ℕ, N ≤ m → ∀ n ≤ k, ∀ x : E,
          ‖iteratedFDeriv ℝ n f_lim x - iteratedFDeriv ℝ n (f m) x‖ ≤ B N)
  | 0, G, _, _, _, f, B, hB, hf, hcauchy => by
    have hpt : ∀ x : E, CauchySeq (fun m ↦ f m x) := fun x ↦
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hB) ε hε
        refine ⟨N, fun m hm l hl ↦ ?_⟩
        have h0 := hcauchy N m l hm hl 0 le_rfl x
        rw [← iteratedFDeriv_sub_apply (hf m).contDiffAt (hf l).contDiffAt,
          norm_iteratedFDeriv_zero] at h0
        have hBN : B N < ε := by
          simpa [Real.dist_eq] using lt_of_le_of_lt (le_abs_self _) (hN N le_rfl)
        simpa [dist_eq_norm] using h0.trans_lt hBN
    choose f_lim hf_lim using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
    have hbound : ∀ N m : ℕ, N ≤ m → ∀ x : E, ‖f_lim x - f m x‖ ≤ B N := fun N m hm x ↦ by
      refine le_of_tendsto (((hf_lim x).sub tendsto_const_nhds).norm) ?_
      filter_upwards [eventually_ge_atTop N] with l hl
      have h0 := hcauchy N l m hl hm 0 le_rfl x
      rwa [← iteratedFDeriv_sub_apply (hf l).contDiffAt (hf m).contDiffAt,
        norm_iteratedFDeriv_zero] at h0
    have hcont : ContDiff ℝ 0 f_lim := contDiff_zero.mpr
      ((tendstoUniformly_of_uniform_bound hB hbound).continuous
        (Eventually.of_forall fun m ↦ (hf m).continuous).frequently)
    refine ⟨f_lim, hcont, hf_lim, fun N m hm n hn x ↦ ?_⟩
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [← iteratedFDeriv_sub_apply hcont.contDiffAt (hf m).contDiffAt, norm_iteratedFDeriv_zero]
    exact hbound N m hm x
  | k + 1, G, _, _, _, f, B, hB, hf, hcauchy => by
    obtain ⟨f_lim, _, hf_lim, hbound0⟩ :=
      exists_contDiff_limit_of_uniform_cauchy_aux 0 (G := G) hB
        (fun m ↦ (hf m).of_le (by simp))
        (fun N m l hm hl n hn x ↦ hcauchy N m l hm hl n (hn.trans (Nat.zero_le _)) x)
    let df : ℕ → E → (E →L[ℝ] G) := fun m ↦ fderiv ℝ (f m)
    have hf_succ : ∀ m : ℕ, ContDiff ℝ ((k : ℕ∞ω) + 1) (f m) :=
      fun m ↦ by simpa [Nat.cast_add, Nat.cast_one] using hf m
    have hdf_diff : ∀ m : ℕ, Differentiable ℝ (f m) :=
      fun m ↦ (contDiff_succ_iff_fderiv.mp (hf_succ m)).1
    have hdf_cd : ∀ m : ℕ, ContDiff ℝ k (df m) :=
      fun m ↦ (contDiff_succ_iff_fderiv.mp (hf_succ m)).2.2
    have hdf_cauchy : ∀ N m l : ℕ, N ≤ m → N ≤ l → ∀ n ≤ k, ∀ x : E,
        ‖iteratedFDeriv ℝ n (df m) x - iteratedFDeriv ℝ n (df l) x‖ ≤ B N := by
      intro N m l hm hl n hn x
      have hdf_eq : df m - df l = fderiv ℝ (f m - f l) := by
        ext y v; simp [df, fderiv_sub (hdf_diff m y) (hdf_diff l y)]
      rw [← iteratedFDeriv_sub_apply ((hdf_cd m).of_le (by exact_mod_cast hn)).contDiffAt
        ((hdf_cd l).of_le (by exact_mod_cast hn)).contDiffAt, hdf_eq, norm_iteratedFDeriv_fderiv,
        iteratedFDeriv_sub_apply
          ((hf m).of_le (by exact_mod_cast Nat.add_le_add_right hn 1)).contDiffAt
          ((hf l).of_le (by exact_mod_cast Nat.add_le_add_right hn 1)).contDiffAt]
      exact hcauchy N m l hm hl (n + 1) (Nat.add_le_add_right hn 1) x
    obtain ⟨df_lim, hdf_lim_cd, _, hdf_bound⟩ :=
      exists_contDiff_limit_of_uniform_cauchy_aux k (G := E →L[ℝ] G) hB hdf_cd hdf_cauchy
    have hdf_unif : TendstoUniformly df df_lim atTop :=
      tendstoUniformly_of_uniform_bound hB fun N m hm x ↦ by
        have h0 := hdf_bound N m hm 0 (Nat.zero_le k) x
        rwa [← iteratedFDeriv_sub_apply (hdf_lim_cd.of_le (by simp)).contDiffAt
          ((hdf_cd m).of_le (by simp)).contDiffAt, norm_iteratedFDeriv_zero] at h0
    have hfderiv : ∀ x : E, HasFDerivAt f_lim (df_lim x) x :=
      hasFDerivAt_of_tendstoUniformly hdf_unif (fun m y ↦ (hdf_diff m y).hasFDerivAt) hf_lim
    have hf_lim_diff : Differentiable ℝ f_lim := fun x ↦ (hfderiv x).differentiableAt
    have hfderiv_eq : fderiv ℝ f_lim = df_lim := funext fun x ↦ (hfderiv x).fderiv
    have hf_lim_cd : ContDiff ℝ (k + 1) f_lim := by
      have hsucc : ContDiff ℝ ((k : ℕ∞ω) + 1) f_lim := by
        rw [contDiff_succ_iff_fderiv]; refine ⟨hf_lim_diff, by simp, ?_⟩; rwa [hfderiv_eq]
      simpa [Nat.cast_add, Nat.cast_one] using hsucc
    refine ⟨f_lim, hf_lim_cd, hf_lim, fun N m hm n hn x ↦ ?_⟩
    cases n with
    | zero => exact hbound0 N m hm 0 le_rfl x
    | succ n' =>
      have hn' : n' ≤ k := Nat.le_of_succ_le_succ hn
      have hdf_eq' : fderiv ℝ (f_lim - f m) = df_lim - df m := by
        ext y v; simp [df, ← hfderiv_eq, fderiv_sub (hf_lim_diff y) (hdf_diff m y)]
      rw [← iteratedFDeriv_sub_apply (hf_lim_cd.of_le (by exact_mod_cast hn)).contDiffAt
        ((hf m).of_le (by exact_mod_cast hn)).contDiffAt, ← norm_iteratedFDeriv_fderiv, hdf_eq',
        iteratedFDeriv_sub_apply (hdf_lim_cd.of_le (by exact_mod_cast hn')).contDiffAt
          ((hdf_cd m).of_le (by exact_mod_cast hn')).contDiffAt]
      exact hdf_bound N m hm n' hn' x

private lemma exists_contDiff_limit_of_uniform_cauchy {k : ℕ} [CompleteSpace F]
    {f : ℕ → E → F} {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hf : ∀ m : ℕ, ContDiff ℝ k (f m))
    (hcauchy : ∀ N m l : ℕ, N ≤ m → N ≤ l → ∀ n ≤ k, ∀ x : E,
      ‖iteratedFDeriv ℝ n (f m) x - iteratedFDeriv ℝ n (f l) x‖ ≤ B N) :
    ∃ f_lim : E → F, ContDiff ℝ k f_lim ∧
      (∀ x : E, Tendsto (fun m ↦ f m x) atTop (𝓝 (f_lim x))) ∧
      (∀ N m : ℕ, N ≤ m → ∀ n ≤ k, ∀ x : E,
        ‖iteratedFDeriv ℝ n f_lim x - iteratedFDeriv ℝ n (f m) x‖ ≤ B N) := by
  let e : F ≃ₗᵢ[ℝ] (Fin 0 → E) × F :=
    { toFun := fun y ↦ (0, y)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨z, _⟩ ↦ Prod.ext (Subsingleton.elim _ z) rfl
      map_add' := fun _ _ ↦ Prod.ext (by simp) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp) rfl
      norm_map' := fun y ↦ by simp [Prod.norm_def, Pi.norm_def] }
  obtain ⟨g_lim, hg_cd, hg_tend, hg_bd⟩ :=
    exists_contDiff_limit_of_uniform_cauchy_aux k (G := (Fin 0 → E) × F)
      (f := fun m ↦ e ∘ f m) hB (fun m ↦ e.contDiff.comp (hf m))
      (fun N m l hm hl n hn x ↦ by
        have hsub : (e ∘ f m) - (e ∘ f l) = e ∘ (f m - f l) := by ext z <;> simp
        rw [← iteratedFDeriv_sub_apply
            ((e.contDiff.comp (hf m)).of_le (by exact_mod_cast hn)).contDiffAt
            ((e.contDiff.comp (hf l)).of_le (by exact_mod_cast hn)).contDiffAt,
          hsub, e.norm_iteratedFDeriv_comp_left,
          iteratedFDeriv_sub_apply ((hf m).of_le (by exact_mod_cast hn)).contDiffAt
            ((hf l).of_le (by exact_mod_cast hn)).contDiffAt]
        exact hcauchy N m l hm hl n hn x)
  refine ⟨e.symm ∘ g_lim, e.symm.contDiff.comp hg_cd,
    fun x ↦ e.symm.continuous.continuousAt.tendsto.comp (hg_tend x), fun N m hm n hn x ↦ ?_⟩
  have hsub : (e.symm ∘ g_lim) - f m = e.symm ∘ (g_lim - (e ∘ f m)) := by ext y; simp
  rw [← iteratedFDeriv_sub_apply
      ((e.symm.contDiff.comp hg_cd).of_le (by exact_mod_cast hn)).contDiffAt
      ((hf m).of_le (by exact_mod_cast hn)).contDiffAt,
    hsub, e.symm.norm_iteratedFDeriv_comp_left,
    iteratedFDeriv_sub_apply (hg_cd.of_le (by exact_mod_cast hn)).contDiffAt
      ((e.contDiff.comp (hf m)).of_le (by exact_mod_cast hn)).contDiffAt]
  exact hg_bd N m hm n hn x

/-- Banach completeness of `CaratheodoryCk μ E F k` when `F` is a Banach space. -/
noncomputable instance instCompleteSpace {k : ℕ} [CompleteSpace F] :
    CompleteSpace (CaratheodoryCk μ E F k) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun N ↦ (1 / 2 : ℝ) ^ N) (fun _ ↦ by positivity) fun u hu ↦ ?_
  have hB : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hae_diff : ∀ᵐ t ∂μ, ∀ (p : ℕ × ℕ) (n : ℕ), n ≤ k → ∀ x : E,
      ‖iteratedFDeriv ℝ n ((u p.1).rep t) x - iteratedFDeriv ℝ n ((u p.2).rep t) x‖ ≤
        ‖u p.1 - u p.2‖ := by
    rw [ae_all_iff]; rintro ⟨m, l⟩; rw [ae_all_iff]; intro n
    by_cases hn : n ≤ k
    · filter_upwards [(u m).ae_contDiff_rep, (u l).ae_contDiff_rep, rep_sub_ae (u m) (u l),
        ae_norm_iteratedFDeriv_rep_le hn (u m - u l)] with t hcm hcl hsub hbd _ x
      have hfn : (u m - u l).rep t = (u m).rep t - (u l).rep t := funext hsub
      rw [← iteratedFDeriv_sub_apply (hcm.of_le (by exact_mod_cast hn)).contDiffAt
        (hcl.of_le (by exact_mod_cast hn)).contDiffAt, ← hfn]; exact hbd x
    · exact ae_of_all μ fun _ h ↦ False.elim (hn h)
  have hae_zero : ∀ᵐ t ∂μ, ∀ n ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ n ((u 0).rep t) x‖ ≤ ‖u 0‖ :=
    ae_all_iff.mpr fun n ↦ if hn : n ≤ k then
      (ae_norm_iteratedFDeriv_rep_le hn (u 0)).mono fun _ ht _ x ↦ ht x
    else ae_of_all μ fun _ h ↦ False.elim (hn h)
  let Good (t : Ω) : Prop := (∀ m : ℕ, ContDiff ℝ k ((u m).rep t)) ∧
    (∀ N m l : ℕ, N ≤ m → N ≤ l → ∀ n ≤ k, ∀ x : E,
      ‖iteratedFDeriv ℝ n ((u m).rep t) x - iteratedFDeriv ℝ n ((u l).rep t) x‖ ≤
        (1 / 2 : ℝ) ^ N) ∧
    (∀ n ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ n ((u 0).rep t) x‖ ≤ ‖u 0‖)
  have hae_good : ∀ᵐ t ∂μ, Good t := by
    filter_upwards [ae_all_iff.mpr fun m ↦ (u m).ae_contDiff_rep, hae_diff, hae_zero] with
      t hcd hdiff h0
    exact ⟨hcd, fun N m l hm hl n hn x ↦
      (hdiff ⟨m, l⟩ n hn x).trans (by simpa only [dist_eq_norm] using (hu N m l hm hl).le), h0⟩
  have hex := fun (t : Ω) (ht : Good t) ↦ exists_contDiff_limit_of_uniform_cauchy hB ht.1 ht.2.1
  classical
  let g_lim : Ω → E → F := fun t ↦ if ht : Good t then Classical.choose (hex t ht) else 0
  have hg_spec : ∀ {t : Ω} (ht : Good t), ContDiff ℝ k (g_lim t) ∧
      (∀ x : E, Tendsto (fun m ↦ (u m).rep t x) atTop (𝓝 (g_lim t x))) ∧
      (∀ N m : ℕ, N ≤ m → ∀ n ≤ k, ∀ x : E,
        ‖iteratedFDeriv ℝ n (g_lim t) x - iteratedFDeriv ℝ n ((u m).rep t) x‖ ≤
          (1 / 2 : ℝ) ^ N) := fun {t} ht ↦ by
    rw [show g_lim t = Classical.choose (hex t ht) by simp only [g_lim, ht, ↓reduceDIte]]
    exact Classical.choose_spec (hex t ht)
  have hg_pre : IsPreCaratheodoryCk μ k g_lim := by
    refine ⟨hae_good.mono fun t ht ↦ (hg_spec ht).1,
      fun x ↦ aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (u m).aestronglyMeasurable_rep x)
        (hae_good.mono fun t ht ↦ (hg_spec ht).2.1 x), fun n hn ↦ ?_⟩
    refine (essSup_le_of_ae_le (ENNReal.ofReal (1 + ‖u 0‖)) ?_).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [hae_good] with t ht
    refine iSup_le fun x ↦ ?_
    have hd := (hg_spec ht).2.2 0 0 le_rfl n hn x
    have h0 := ht.2.2 n hn x
    have htri := norm_le_insert' (iteratedFDeriv ℝ n (g_lim t) x)
      (iteratedFDeriv ℝ n ((u 0).rep t) x)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by norm_num at hd; linarith)
  refine ⟨mkOfPre g_lim hg_pre, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have htend : Tendsto (fun N : ℕ ↦ (k + 1 : ℝ) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using hB.const_mul (k + 1 : ℝ)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  have hBN : (k + 1 : ℝ) * (1 / 2 : ℝ) ^ N < ε := by
    simpa [Real.dist_eq] using lt_of_le_of_lt (le_abs_self _) (hN N le_rfl)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hsub_eq : mkOfPre (g_lim - (u m).rep) (hg_pre.sub (u m).isPreCaratheodoryCk_rep) =
      mkOfPre g_lim hg_pre - u m := by
    rw [mkOfPre_sub hg_pre (u m).isPreCaratheodoryCk_rep, mkOfPre_rep]
  refine (le_of_eq_of_le (by rw [← hsub_eq, norm_mkOfPre, caratheodoryPreNorm_def]) ?_).trans_lt hBN
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 2 : ℝ) ^ N) fun n hn_mem ↦ ?_).trans_eq
    (by simp [Nat.cast_add, Nat.cast_one])
  have hn : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem)
  have henorm : caratheodoryENorm μ n (g_lim - (u m).rep) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
    rw [caratheodoryENorm_def]; refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae_good, (u m).ae_contDiff_rep] with t ht hcm
    refine iSup_le fun x ↦ ?_
    change ‖iteratedFDeriv ℝ n (g_lim t - (u m).rep t) x‖ₑ ≤ _
    rw [iteratedFDeriv_sub_apply ((hg_spec ht).1.of_le (by exact_mod_cast hn)).contDiffAt
      (hcm.of_le (by exact_mod_cast hn)).contDiffAt, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hg_spec ht).2.2 N m hm n hn x)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- Continuous linear restriction embedding `CaratheodoryCk μ E F l →L[ℝ] CaratheodoryCk μ E F k`
for `k ≤ l`. -/
noncomputable def castLE {k l : ℕ} (hkl : k ≤ l) :
    CaratheodoryCk μ E F l →L[ℝ] CaratheodoryCk μ E F k :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨Submodule.mapQ (aeZeroCaratheodorySubmodule μ E F l)
        (aeZeroCaratheodorySubmodule μ E F k)
        ({ toFun := fun a ↦ ⟨a.val, a.property.mono hkl⟩, map_add' := fun _ _ ↦ rfl,
           map_smul' := fun _ _ ↦ rfl } :
          preCaratheodorySubmodule μ E F l →ₗ[ℝ] preCaratheodorySubmodule μ E F k)
        (fun _ h ↦ h) g.ofQuot⟩
      map_add' := fun g₁ g₂ ↦ ext_ofQuot (map_add _ g₁.ofQuot g₂.ofQuot)
      map_smul' := fun c g ↦ ext_ofQuot (map_smul _ c g.ofQuot) }
    1 fun ⟨q⟩ ↦ Quotient.inductionOn q fun a ↦ by
      rw [one_mul]; exact caratheodoryPreNorm_mono μ hkl a.val

@[simp, grind =]
theorem castLE_mkOfPre {k l : ℕ} (hkl : k ≤ l) (g : Ω → E → F)
    (hg : IsPreCaratheodoryCk μ l g) :
    castLE hkl (mkOfPre g hg) = mkOfPre g (hg.mono hkl) := rfl

/-- Operator norm bound `‖castLE hkl‖ ≤ 1`. -/
theorem opNorm_castLE_le {k l : ℕ} (hkl : k ≤ l) :
    ‖castLE (μ := μ) (E := E) (F := F) hkl‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `castLE hkl` is norm-nonincreasing (`‖castLE hkl g‖ ≤ ‖g‖`). -/
theorem norm_castLE_le {k l : ℕ} (hkl : k ≤ l) (g : CaratheodoryCk μ E F l) :
    ‖castLE hkl g‖ ≤ ‖g‖ := by
  have heq : castLE hkl g = mkOfPre g.rep (g.isPreCaratheodoryCk_rep.mono hkl) := by
    conv_lhs => rw [← mkOfPre_rep g, castLE_mkOfPre]
  rw [heq, norm_mkOfPre, norm_eq_caratheodoryPreNorm_rep]
  exact caratheodoryPreNorm_mono μ hkl g.rep

/-- Representative of `castLE hkl g` agrees `μ`-a.e. with `g.rep`. -/
theorem rep_castLE_ae {k l : ℕ} (hkl : k ≤ l) (g : CaratheodoryCk μ E F l) :
    ∀ᵐ t ∂μ, ∀ x : E, (castLE hkl g).rep t x = g.rep t x := by
  have heq : castLE hkl g = mkOfPre g.rep (g.isPreCaratheodoryCk_rep.mono hkl) := by
    conv_lhs => rw [← mkOfPre_rep g, castLE_mkOfPre]
  rw [heq]; exact rep_mkOfPre_ae g.rep (g.isPreCaratheodoryCk_rep.mono hkl)

/-- Injectivity of the continuous linear order embedding `castLE hkl`. -/
theorem castLE_injective {k l : ℕ} (hkl : k ≤ l) :
    Function.Injective (castLE (μ := μ) (E := E) (F := F) hkl) := by
  intro g₁ g₂ h; refine ext_of_ae ?_
  filter_upwards [rep_castLE_ae hkl g₁, rep_castLE_ae hkl g₂, ext_ae.mp h] with t h₁ h₂ heq x
  rw [← h₁ x, heq x, h₂ x]

@[simp] theorem castLE_rfl {k : ℕ} (g : CaratheodoryCk μ E F k) : castLE le_rfl g = g := by
  conv_lhs => rw [← mkOfPre_rep g, castLE_mkOfPre, mkOfPre_rep]

@[simp] theorem castLE_castLE {j k l : ℕ} (hjk : j ≤ k) (hkl : k ≤ l) (g : CaratheodoryCk μ E F l) :
    castLE hjk (castLE hkl g) = castLE (hjk.trans hkl) g := by
  conv_lhs => rw [← mkOfPre_rep g, castLE_mkOfPre, castLE_mkOfPre]
  conv_rhs => rw [← mkOfPre_rep g, castLE_mkOfPre]

/-- Sharpened `μ`-a.e. pointwise value bound `‖g.rep t x‖ ≤ ‖castLE (Nat.zero_le k) g‖`. -/
theorem ae_norm_rep_le_castLE_zero {k : ℕ} (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, ‖g.rep t x‖ ≤ ‖castLE (Nat.zero_le k) g‖ := by
  filter_upwards [rep_castLE_ae (Nat.zero_le k) g,
    ae_norm_iteratedFDeriv_rep_le (le_rfl : 0 ≤ 0) (castLE (Nat.zero_le k) g)] with t hrep hbd x
  rw [← hrep x, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hbd x

/-- Pointwise `μ`-a.e. value bound `‖g.rep t x‖ ≤ ‖g‖`. -/
theorem ae_norm_rep_le {k : ℕ} (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, ‖g.rep t x‖ ≤ ‖g‖ :=
  (ae_norm_rep_le_castLE_zero g).mono fun _ ht x ↦ (ht x).trans (norm_castLE_le (Nat.zero_le k) g)

/-- Pointwise `μ`-a.e. first-derivative bound `‖fderiv ℝ (g.rep t) x‖ ≤ ‖g‖` when `1 ≤ k`. -/
theorem ae_norm_fderiv_rep_le {k : ℕ} (hk : 1 ≤ k) (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, ‖fderiv ℝ (g.rep t) x‖ ≤ ‖g‖ := by
  filter_upwards [ae_norm_iteratedFDeriv_rep_le hk g] with t ht x
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact ht x

/-- Global `μ`-a.e. Lipschitz bound in `x` for `g.rep t` when `1 ≤ k`. -/
theorem ae_norm_rep_sub_le {k : ℕ} (hk : 1 ≤ k) (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x₁ x₂ : E, ‖g.rep t x₁ - g.rep t x₂‖ ≤ ‖g‖ * ‖x₁ - x₂‖ := by
  filter_upwards [g.ae_contDiff_rep, ae_norm_fderiv_rep_le hk g] with t hcd hbd x₁ x₂
  have hdiff := (contDiff_one_iff_fderiv.mp (hcd.of_le (by exact_mod_cast hk))).1
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ hbd z) (mem_univ x₂) (mem_univ x₁)

/-- Pointwise `μ`-a.e. second-derivative bound `‖fderiv ℝ (fderiv ℝ (g.rep t)) x‖ ≤ ‖g‖` when
`2 ≤ k`. -/
theorem ae_norm_fderiv_two_rep_le {k : ℕ} (hk : 2 ≤ k) (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x : E, ‖fderiv ℝ (fderiv ℝ (g.rep t)) x‖ ≤ ‖g‖ := by
  filter_upwards [ae_norm_iteratedFDeriv_rep_le hk g] with t ht x
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; exact ht x

/-- Global `μ`-a.e. Lipschitz bound in `x` for `fderiv ℝ (g.rep t)` when `2 ≤ k`. -/
theorem ae_norm_fderiv_rep_sub_le {k : ℕ} (hk : 2 ≤ k) (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x₁ x₂ : E, ‖fderiv ℝ (g.rep t) x₁ - fderiv ℝ (g.rep t) x₂‖ ≤ ‖g‖ * ‖x₁ - x₂‖ := by
  filter_upwards [g.ae_contDiff_rep, ae_norm_fderiv_two_rep_le hk g] with t hcd hbd x₁ x₂
  have hc2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (g.rep t) := hcd.of_le (by exact_mod_cast hk)
  have hdiff_fd := (contDiff_one_iff_fderiv.mp (contDiff_succ_iff_fderiv.mp hc2).2.2).1
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff_fd z) (fun z _ ↦ hbd z) (mem_univ x₂) (mem_univ x₁)

/-- Global `μ`-a.e. quadratic first-order Taylor remainder bound when `2 ≤ k`. -/
theorem ae_norm_rep_sub_fderiv_le {k : ℕ} (hk : 2 ≤ k) (g : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ∀ x h : E,
      ‖g.rep t (x + h) - g.rep t x - fderiv ℝ (g.rep t) x h‖ ≤ ‖g‖ * ‖h‖ ^ 2 := by
  filter_upwards [g.ae_contDiff_rep, ae_norm_fderiv_rep_sub_le hk g] with t hcd hlip x h
  have hdiff := (contDiff_one_iff_fderiv.mp (hcd.of_le (by exact_mod_cast (by omega : 1 ≤ k)))).1
  have hbd : ∀ z ∈ segment ℝ x (x + h),
      ‖fderiv ℝ (g.rep t) z - fderiv ℝ (g.rep t) x‖ ≤ ‖g‖ * ‖h‖ := by
    rintro z ⟨a, b, _, hb, hab, rfl⟩
    have hz : a • x + b • (x + h) - x = b • h := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
    calc
      ‖fderiv ℝ (g.rep t) (a • x + b • (x + h)) - fderiv ℝ (g.rep t) x‖
        ≤ ‖g‖ * ‖a • x + b • (x + h) - x‖ := hlip _ _
      _ = ‖g‖ * (b * ‖h‖) := by rw [hz, norm_smul, Real.norm_of_nonneg hb]
      _ ≤ ‖g‖ * (1 * ‖h‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)) (norm_nonneg g)
      _ = ‖g‖ * ‖h‖ := by ring
  simpa [add_sub_cancel_left, sq, mul_assoc] using
    (convex_segment x (x + h)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ hdiff z) hbd (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))

end BoundsAndCompleteness

/-! ### 4. Trajectory evaluation and state-independent lifting -/

section TrajectoryEvaluation

variable {μ : Measure Ω} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Membership in `MemLp (fun t ↦ g.rep t (x t)) ⊤ μ` for any `x : Lp E ⊤ μ` and
`g : CaratheodoryCk μ E F k`, without separability assumptions on `E`. -/
theorem memLp_rep_comp {k : ℕ} (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    MemLp (fun t ↦ g.rep t (x t)) ⊤ μ :=
  memLp_top_of_bound
    (AEStronglyMeasurable.apply_of_forall_of_continuousAt (Lp.aestronglyMeasurable x)
      g.aestronglyMeasurable_rep (g.ae_contDiff_rep.mono fun _ ht ↦ ht.continuous.continuousAt))
    ‖g‖ ((ae_norm_rep_le g).mono fun t ht ↦ ht (x t))

/-- Bounded linear evaluation operator `CaratheodoryCk μ E F k →L[ℝ] Lp F ⊤ μ` sending `g` to
`t ↦ g.rep t (x t)`. -/
noncomputable def evalAlong {k : ℕ} (x : Lp E ⊤ μ) :
    CaratheodoryCk μ E F k →L[ℝ] Lp F ⊤ μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_rep_comp x g).toLp (fun t ↦ g.rep t (x t))
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_rep_comp x (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_rep_comp x g₁).toLp _) ((memLp_rep_comp x g₂).toLp _),
          (memLp_rep_comp x g₁).coeFn_toLp, (memLp_rep_comp x g₂).coeFn_toLp,
          rep_add_ae g₁ g₂] with t ht hadd ht₁ ht₂ hr
        simp only [ht, hadd, Pi.add_apply, ht₁, ht₂, hr]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply]; apply Lp.ext
        filter_upwards [(memLp_rep_comp x (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_rep_comp x g).toLp _),
          (memLp_rep_comp x g).coeFn_toLp, rep_smul_ae c g] with t ht hsmul htg hr
        simp only [ht, hsmul, Pi.smul_apply, htg, hr] }
    1 fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
        eLpNorm_exponent_top (memLp_rep_comp x g).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound ((ae_norm_rep_le g).mono fun t ht ↦ ht (x t)))).trans
        (ENNReal.toReal_ofReal (norm_nonneg g)).le

/-- Pointwise `μ`-a.e. identification of `evalAlong x g`. -/
theorem coeFn_evalAlong {k : ℕ} (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    evalAlong x g =ᵐ[μ] fun t ↦ g.rep t (x t) := (memLp_rep_comp x g).coeFn_toLp

/-- Operator norm bound `‖evalAlong x‖ ≤ 1`. -/
theorem opNorm_evalAlong_le {k : ℕ} (x : Lp E ⊤ μ) :
    ‖evalAlong (k := k) (F := F) x‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm bound `‖evalAlong x g‖ ≤ ‖g‖`. -/
theorem norm_evalAlong_le {k : ℕ} (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    ‖evalAlong x g‖ ≤ ‖g‖ := by
  change ‖(memLp_rep_comp x g).toLp (fun t ↦ g.rep t (x t))‖ ≤ ‖g‖
  rw [Lp.norm_toLp, eLpNorm_exponent_top (memLp_rep_comp x g).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound ((ae_norm_rep_le g).mono fun t ht ↦ ht (x t)))).trans
    (ENNReal.toReal_ofReal (norm_nonneg g)).le

/-- Sharpened norm bound `‖evalAlong x g‖ ≤ ‖castLE (Nat.zero_le k) g‖`. -/
theorem norm_evalAlong_le_castLE_zero {k : ℕ} (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    ‖evalAlong x g‖ ≤ ‖castLE (Nat.zero_le k) g‖ := by
  have heq : evalAlong x (castLE (Nat.zero_le k) g) = evalAlong x g := by
    apply Lp.ext
    filter_upwards [coeFn_evalAlong x (castLE (Nat.zero_le k) g), coeFn_evalAlong x g,
      rep_castLE_ae (Nat.zero_le k) g] with t ht1 ht2 hrep
    rw [ht1, ht2, hrep (x t)]
  rw [← heq]; exact norm_evalAlong_le x (castLE (Nat.zero_le k) g)

/-- Global Lipschitz estimate for `evalAlong` in the trajectory `x : Lp E ⊤ μ` when `1 ≤ k`. -/
theorem norm_evalAlong_sub_le {k : ℕ} (hk : 1 ≤ k) (g : CaratheodoryCk μ E F k)
    (x₁ x₂ : Lp E ⊤ μ) :
    ‖evalAlong x₁ g - evalAlong x₂ g‖ ≤ ‖g‖ * ‖x₁ - x₂‖ := by
  rw [show ‖g‖ * ‖x₁ - x₂‖ = ‖(‖g‖ • (x₁ - x₂) : Lp E ⊤ μ)‖ by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg g)]]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (evalAlong x₁ g) (evalAlong x₂ g),
    coeFn_evalAlong x₁ g, coeFn_evalAlong x₂ g,
    Lp.coeFn_smul ‖g‖ (x₁ - x₂), Lp.coeFn_sub x₁ x₂,
    ae_norm_rep_sub_le hk g] with t hsub h1 h2 hsmul hx hlip
  simp only [hsub, Pi.sub_apply, h1, h2, hsmul, Pi.smul_apply, hx, norm_smul,
    Real.norm_of_nonneg (norm_nonneg g)]
  exact hlip (x₁ t) (x₂ t)

private lemma aestronglyMeasurable_iteratedFDeriv_rep_const {k : ℕ} :
    ∀ (n : ℕ), n ≤ k → ∀ (g : CaratheodoryCk μ E F k) (x₀ : E) (v : Fin n → E),
      AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ n (g.rep t) x₀ v) μ
  | 0, _, g, x₀, _ => by simpa [iteratedFDeriv_zero_apply] using g.aestronglyMeasurable_rep x₀
  | n + 1, hnk, g, x₀, v => by
    let q : ℕ → Ω → F := fun m t ↦ ((m : ℝ) + 1) •
      (iteratedFDeriv ℝ n (g.rep t) (x₀ + ((m : ℝ) + 1)⁻¹ • v 0) (Fin.tail v) -
        iteratedFDeriv ℝ n (g.rep t) x₀ (Fin.tail v))
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := q)
      (fun _ ↦ ((aestronglyMeasurable_iteratedFDeriv_rep_const n (Nat.le_of_succ_le hnk) g _ _).sub
        (aestronglyMeasurable_iteratedFDeriv_rep_const n (Nat.le_of_succ_le hnk) g _ _)).const_smul
        _) ?_
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
    filter_upwards [g.ae_contDiff_rep] with t hcd
    have hdiff_ifd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (g.rep t)) x₀ :=
      hcd.differentiable_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_of_succ_le hnk)) x₀
    have hdiff_eval : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ n (g.rep t) z (Fin.tail v))
        ((fderiv ℝ (iteratedFDeriv ℝ n (g.rep t)) x₀).flipMultilinear (Fin.tail v))
        (x₀ + (0 : ℝ) • v 0) := by
      simpa only [zero_smul, add_zero] using
        hdiff_ifd.hasFDerivAt.continuousMultilinear_apply_const (Fin.tail v)
    have haff : HasDerivAt (fun s : ℝ ↦ x₀ + s • v 0) (v 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add x₀
    have hval : ((fderiv ℝ (iteratedFDeriv ℝ n (g.rep t)) x₀).flipMultilinear (Fin.tail v))
        (v 0) = iteratedFDeriv ℝ (n + 1) (g.rep t) x₀ v := by
      rw [ContinuousLinearMap.flipMultilinear_apply_apply, iteratedFDeriv_succ_apply_left]
    have hcomp := (hasDerivAt_iff_tendsto_slope.mp (hdiff_eval.comp_hasDerivAt 0 haff)).comp hinv
    simpa only [Function.comp_def, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, inv_inv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, hval] using hcomp

/-- Fixed-point `μ`-a.e. strong measurability of `t ↦ fderiv ℝ (g.rep t) x₀ v₀` when `1 ≤ k`,
proved by realizing directional derivatives as a.e. limits of difference quotients. -/
theorem aestronglyMeasurable_fderiv_rep_apply {k : ℕ} (hk : 1 ≤ k)
    (g : CaratheodoryCk μ E F k) (x₀ v₀ : E) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (g.rep t) x₀ v₀) μ := by
  simpa only [iteratedFDeriv_one_apply] using
    aestronglyMeasurable_iteratedFDeriv_rep_const 1 hk g x₀ (fun _ ↦ v₀)

omit [NormedSpace ℝ E] in
private lemma aestronglyMeasurable_pi_fin :
    ∀ {n : ℕ} (v : Fin n → Ω → E), (∀ i, AEStronglyMeasurable (v i) μ) →
      AEStronglyMeasurable (fun t (i : Fin n) ↦ v i t) μ
  | 0, _, _ =>
    (aestronglyMeasurable_const (b := (0 : Fin 0 → E))).congr
      (ae_of_all μ fun _ ↦ funext fun i ↦ i.elim0)
  | n + 1, v, hv => by
    have htail := aestronglyMeasurable_pi_fin (fun i : Fin n ↦ v i.succ) (fun i ↦ hv i.succ)
    have hcons : Continuous fun p : E × (Fin n → E) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → E) :=
      continuous_pi fun j ↦ Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp
        continuous_snd) j
    exact (hcons.comp_aestronglyMeasurable ((hv 0).prodMk htail)).congr
      (ae_of_all μ fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)

/-- `μ`-a.e. strong measurability of `t ↦ iteratedFDeriv ℝ n (g.rep t) (x t) (fun i ↦ v i t)`
for every `n ≤ k` and `μ`-a.e. strongly measurable `x` and `v : Fin n → Ω → E`, without
separability assumptions on `E`. -/
theorem aestronglyMeasurable_iteratedFDeriv_rep_apply {n k : ℕ} (hnk : n ≤ k)
    (g : CaratheodoryCk μ E F k) (x : Ω → E) (hx : AEStronglyMeasurable x μ)
    (v : Fin n → Ω → E) (hv : ∀ i, AEStronglyMeasurable (v i) μ) :
    AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ n (g.rep t) (x t) fun i ↦ v i t) μ := by
  refine AEStronglyMeasurable.apply_of_forall_of_continuousAt
    (hx.prodMk (aestronglyMeasurable_pi_fin v hv))
    (g := fun t (p : E × (Fin n → E)) ↦ iteratedFDeriv ℝ n (g.rep t) p.1 p.2)
    (fun p ↦ aestronglyMeasurable_iteratedFDeriv_rep_const n hnk g p.1 p.2) ?_
  filter_upwards [g.ae_contDiff_rep] with t hcd
  exact (continuous_eval.comp (((hcd.continuous_iteratedFDeriv (by exact_mod_cast hnk)).comp
    continuous_fst).prodMk continuous_snd)).continuousAt

/-- Membership in `MemLp (fun t ↦ fderiv ℝ (g.rep t) (x t) (v t)) ⊤ μ` for `1 ≤ k`,
`x v : Lp E ⊤ μ`, and `g : CaratheodoryCk μ E F k`. -/
theorem memLp_fderiv_rep_comp {k : ℕ} (hk : 1 ≤ k) (x : Lp E ⊤ μ)
    (g : CaratheodoryCk μ E F k) (v : Lp E ⊤ μ) :
    MemLp (fun t ↦ fderiv ℝ (g.rep t) (x t) (v t)) ⊤ μ := by
  have hm : AEStronglyMeasurable (fun t ↦ fderiv ℝ (g.rep t) (x t) (v t)) μ := by
    simpa only [iteratedFDeriv_one_apply] using
      aestronglyMeasurable_iteratedFDeriv_rep_apply hk g x (Lp.aestronglyMeasurable x)
        (fun _ ↦ v) (fun _ ↦ Lp.aestronglyMeasurable v)
  refine MemLp.of_le_mul (Lp.memLp v) hm (c := ‖g‖) ?_
  filter_upwards [ae_norm_fderiv_rep_le hk g] with t hbd
  exact ((fderiv ℝ (g.rep t) (x t)).le_opNorm (v t)).trans
    (mul_le_mul_of_nonneg_right (hbd (x t)) (norm_nonneg (v t)))

/-- Continuous linear directional Fréchet-derivative evaluation operator
`Lp E ⊤ μ →L[ℝ] Lp F ⊤ μ` sending `v` to `t ↦ fderiv ℝ (g.rep t) (x t) (v t)`. -/
noncomputable def evalFDerivAlong {k : ℕ} (hk : 1 ≤ k) (x : Lp E ⊤ μ)
    (g : CaratheodoryCk μ E F k) : Lp E ⊤ μ →L[ℝ] Lp F ⊤ μ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        (memLp_fderiv_rep_comp hk x g v).toLp (fun t ↦ fderiv ℝ (g.rep t) (x t) (v t))
      map_add' := fun v₁ v₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_fderiv_rep_comp hk x g (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_fderiv_rep_comp hk x g v₁).toLp _)
            ((memLp_fderiv_rep_comp hk x g v₂).toLp _),
          (memLp_fderiv_rep_comp hk x g v₁).coeFn_toLp,
          (memLp_fderiv_rep_comp hk x g v₂).coeFn_toLp, Lp.coeFn_add v₁ v₂] with
          t ht hadd ht₁ ht₂ hv
        simp only [ht, hadd, Pi.add_apply, ht₁, ht₂, hv, map_add]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply]; apply Lp.ext
        filter_upwards [(memLp_fderiv_rep_comp hk x g (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_fderiv_rep_comp hk x g v).toLp _),
          (memLp_fderiv_rep_comp hk x g v).coeFn_toLp, Lp.coeFn_smul c v] with t ht hsmul htv hv
        simp only [ht, hsmul, Pi.smul_apply, htv, hv, map_smul] }
    ‖g‖ fun v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, show ‖g‖ * ‖v‖ = ‖(‖g‖ • v : Lp E ⊤ μ)‖ by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg g)]]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_fderiv_rep_comp hk x g v).coeFn_toLp,
        Lp.coeFn_smul ‖g‖ v, ae_norm_fderiv_rep_le hk g] with t ht hsmul hbd
      simp only [ht, hsmul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg g)]
      exact ((fderiv ℝ (g.rep t) (x t)).le_opNorm (v t)).trans
        (mul_le_mul_of_nonneg_right (hbd (x t)) (norm_nonneg (v t)))

/-- Pointwise `μ`-a.e. identification of `evalFDerivAlong hk x g v`. -/
theorem coeFn_evalFDerivAlong {k : ℕ} (hk : 1 ≤ k) (x : Lp E ⊤ μ)
    (g : CaratheodoryCk μ E F k) (v : Lp E ⊤ μ) :
    evalFDerivAlong hk x g v =ᵐ[μ] fun t ↦ fderiv ℝ (g.rep t) (x t) (v t) :=
  (memLp_fderiv_rep_comp hk x g v).coeFn_toLp

/-- Operator norm bound `‖evalFDerivAlong hk x g‖ ≤ ‖g‖`. -/
theorem norm_evalFDerivAlong_le {k : ℕ} (hk : 1 ≤ k) (x : Lp E ⊤ μ)
    (g : CaratheodoryCk μ E F k) :
    ‖evalFDerivAlong hk x g‖ ≤ ‖g‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Global Lipschitz bound on `evalFDerivAlong hk · g` in `x : Lp E ⊤ μ` when `2 ≤ k`. -/
theorem norm_evalFDerivAlong_sub_le {k : ℕ} (hk : 2 ≤ k) (g : CaratheodoryCk μ E F k)
    (x₁ x₂ : Lp E ⊤ μ) :
    ‖evalFDerivAlong (by omega) x₁ g - evalFDerivAlong (by omega) x₂ g‖ ≤ ‖g‖ * ‖x₁ - x₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg g) (norm_nonneg (x₁ - x₂))) fun v ↦ ?_
  have hae_dx : ∀ᵐ t ∂μ, ‖x₁ t - x₂ t‖ ≤ ‖x₁ - x₂‖ := by
    have hle := ae_le_eLpNormEssSup (f := fun t ↦ (x₁ - x₂ : Lp E ⊤ μ) t) (μ := μ)
    have hnorm : ‖x₁ - x₂‖ = (eLpNorm (x₁ - x₂ : Lp E ⊤ μ) ⊤ μ).toReal := Lp.norm_def _
    have htop : eLpNorm (x₁ - x₂ : Lp E ⊤ μ) ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top _
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (x₁ - x₂))] at hnorm htop
    filter_upwards [Lp.coeFn_sub x₁ x₂, hle] with t hsub ht
    have hpt : ‖(x₁ - x₂ : Lp E ⊤ μ) t‖ = ‖x₁ t - x₂ t‖ := by rw [hsub, Pi.sub_apply]
    rw [← hpt, hnorm]; simpa only [toReal_eNorm] using ENNReal.toReal_mono htop ht
  rw [show ‖g‖ * ‖x₁ - x₂‖ * ‖v‖ = ‖((‖g‖ * ‖x₁ - x₂‖) • v : Lp E ⊤ μ)‖ by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg (x₁ - x₂)))]]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (evalFDerivAlong (by omega) x₁ g v)
      (evalFDerivAlong (by omega) x₂ g v),
    coeFn_evalFDerivAlong (by omega) x₁ g v, coeFn_evalFDerivAlong (by omega) x₂ g v,
    Lp.coeFn_smul (‖g‖ * ‖x₁ - x₂‖) v, ae_norm_fderiv_rep_sub_le hk g, hae_dx] with
    t hsub h1 h2 hsmul hlip hdx
  rw [sub_apply]
  simp only [hsub, Pi.sub_apply, h1, h2, hsmul, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg (x₁ - x₂)))]
  rw [← sub_apply]
  exact ((fderiv ℝ (g.rep t) (x₁ t) - fderiv ℝ (g.rep t) (x₂ t)).le_opNorm (v t)).trans
    (mul_le_mul_of_nonneg_right
      ((hlip (x₁ t) (x₂ t)).trans (mul_le_mul_of_nonneg_left hdx (norm_nonneg g)))
      (norm_nonneg (v t)))

end TrajectoryEvaluation

section ConstX

variable {μ : Measure Ω} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- State-independent function `(t, _y) ↦ δ t` associated to `δ : Lp F ⊤ μ` satisfies
`IsPreCaratheodoryCk μ k`. -/
theorem isPreCaratheodoryCk_constX (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (δ : Lp F ⊤ μ) : IsPreCaratheodoryCk μ k (fun t (_ : E) ↦ δ t) := by
  refine ⟨ae_of_all μ fun _ ↦ contDiff_const, fun _ ↦ Lp.aestronglyMeasurable δ, fun n _ ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have htop : eLpNorm δ ⊤ μ < ⊤ := Lp.eLpNorm_lt_top δ
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable δ), eLpNormEssSup_eq_essSup_eNorm] at htop
    refine (essSup_mono_ae (ae_of_all μ fun t ↦ iSup_le fun _ ↦ ?_)).trans_lt htop
    rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
  · refine (essSup_le_of_ae_le 0 (ae_of_all μ fun t ↦ iSup_le fun _ ↦ ?_)).trans_lt
      ENNReal.zero_lt_top
    simp [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) hn (δ t)]

/-- Exact pre-norm identity `caratheodoryPreNorm μ k (fun t (_ : E) ↦ δ t) = ‖δ‖`. -/
theorem caratheodoryPreNorm_constX (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (δ : Lp F ⊤ μ) : caratheodoryPreNorm μ k (fun t (_ : E) ↦ δ t) = ‖δ‖ := by
  rw [caratheodoryPreNorm_def, Finset.sum_range_succ']
  have htail : ∑ m ∈ Finset.range k,
      (caratheodoryENorm μ (m + 1) (fun t (_ : E) ↦ δ t)).toReal = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      have he0 : caratheodoryENorm μ (m + 1) (fun t (_ : E) ↦ δ t) = 0 := by
        rw [caratheodoryENorm_def]
        refine nonpos_iff_eq_zero.mp (essSup_le_of_ae_le 0 (ae_of_all μ fun t ↦ iSup_le fun _ ↦ ?_))
        simp [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero m) (δ t)]
      simp [he0]
  have he0 : caratheodoryENorm μ 0 (fun t (_ : E) ↦ δ t) = eLpNorm δ ⊤ μ := by
    rw [caratheodoryENorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable δ),
      eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_congr_ae (ae_of_all μ fun t ↦ le_antisymm (iSup_le fun _ ↦ ?_) ?_)
    · rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
    · refine le_trans ?_ (le_iSup (fun y : E ↦ ‖iteratedFDeriv ℝ 0 (fun _ : E ↦ δ t) y‖ₑ) 0)
      rw [← ofReal_norm (iteratedFDeriv ℝ 0 (fun _ : E ↦ δ t) 0), norm_iteratedFDeriv_zero,
        ofReal_norm]
  rw [htail, zero_add, he0, ← Lp.norm_def]

/-- Isometric continuous linear lifting `Lp F ⊤ μ →L[ℝ] CaratheodoryCk μ E F k` sending
`δ : Lp F ⊤ μ` to the state-independent Carathéodory class `(t, _y) ↦ δ t`. -/
noncomputable def constX (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Lp F ⊤ μ →L[ℝ] CaratheodoryCk μ E F k :=
  LinearMap.mkContinuous
    { toFun := fun δ ↦ mkOfPre (fun t (_ : E) ↦ δ t) (isPreCaratheodoryCk_constX E k δ)
      map_add' := fun δ₁ δ₂ ↦ by
        rw [← mkOfPre_add (isPreCaratheodoryCk_constX E k δ₁) (isPreCaratheodoryCk_constX E k δ₂),
          mkOfPre_eq_mkOfPre_iff]
        exact (Lp.coeFn_add δ₁ δ₂).mono fun _ ht _ ↦ ht
      map_smul' := fun c δ ↦ by
        rw [RingHom.id_apply, ← mkOfPre_smul c (isPreCaratheodoryCk_constX E k δ),
          mkOfPre_eq_mkOfPre_iff]
        exact (Lp.coeFn_smul c δ).mono fun _ ht _ ↦ ht }
    1 fun δ ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_mkOfPre, caratheodoryPreNorm_constX]

theorem constX_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (δ : Lp F ⊤ μ) :
    constX E k δ = mkOfPre (fun t (_ : E) ↦ δ t) (isPreCaratheodoryCk_constX E k δ) := rfl

/-- Representative of `constX E k δ` equals `δ t` at every `y : E` for `μ`-almost every `t`. -/
theorem rep_constX_ae (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (δ : Lp F ⊤ μ) : ∀ᵐ t ∂μ, ∀ y : E, (constX E k δ).rep t y = δ t :=
  rep_mkOfPre_ae (fun t (_ : E) ↦ δ t) (isPreCaratheodoryCk_constX E k δ)

@[simp, grind =]
theorem evalAlong_constX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (x : Lp E ⊤ μ) (δ : Lp F ⊤ μ) :
    evalAlong (k := k) x (constX E k δ) = δ := by
  apply Lp.ext
  filter_upwards [coeFn_evalAlong x (constX E k δ), rep_constX_ae E k δ] with t ht hrep
  rw [ht, hrep (x t)]

@[simp]
theorem evalFDerivAlong_constX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (hk : 1 ≤ k) (x : Lp E ⊤ μ) (δ : Lp F ⊤ μ) :
    evalFDerivAlong hk x (constX E k δ) = 0 := by
  ext v : 1; rw [zero_apply]; apply Lp.ext
  filter_upwards [coeFn_evalFDerivAlong hk x (constX E k δ) v, rep_constX_ae E k δ,
    Lp.coeFn_zero F ⊤ μ] with t ht hrep h0
  rw [ht, show (constX E k δ).rep t = fun _ : E ↦ δ t from funext hrep,
    fderiv_const_apply, zero_apply, h0, Pi.zero_apply]

/-- Exact norm preservation `‖constX E k δ‖ = ‖δ‖` (unconditional since `[NormedAddCommGroup E]`
supplies `0 : E`). -/
@[simp]
theorem norm_constX (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (δ : Lp F ⊤ μ) : ‖constX E k δ‖ = ‖δ‖ := by
  rw [constX_apply, norm_mkOfPre, caratheodoryPreNorm_constX]

/-- Norm bound `‖constX E k δ‖ ≤ ‖δ‖`. -/
theorem norm_constX_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (δ : Lp F ⊤ μ) : ‖constX E k δ‖ ≤ ‖δ‖ := (norm_constX E k δ).le

end ConstX

end CaratheodoryCk

end BanachSpace

/-! ### 5. Non-vacuity and regularity-order separation witnesses -/

section Witnesses

/-- Concrete Carathéodory function `g t x = (Ioo (1/2) 1).indicator 1 t * Real.sin x` on `ℝ × ℝ`,
discontinuous in `t` at `t = 1 / 2` and smooth bounded in `x`. -/
noncomputable def indicatorSinWitness (t x : ℝ) : ℝ :=
  (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin x

theorem indicatorSinWitness_def (t x : ℝ) :
    indicatorSinWitness t x = (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin x := rfl

@[simp, grind =] theorem indicatorSinWitness_apply (t x : ℝ) :
    indicatorSinWitness t x = (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin x := rfl

private lemma abs_iteratedDeriv_sin_le_one (n : ℕ) (x : ℝ) :
    |iteratedDeriv n Real.sin x| ≤ 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_sin]; simp [abs_mul, Real.abs_sin_le_one]
  · rw [Real.iteratedDeriv_odd_sin]; simp [abs_mul, Real.abs_cos_le_one]

/-- Discontinuity in `t` of the section `t ↦ indicatorSinWitness t (Real.pi / 2)` at `t = 1 / 2`. -/
theorem not_continuousAt_indicatorSinWitness :
    ¬ ContinuousAt (fun t ↦ indicatorSinWitness t (Real.pi / 2)) (1 / 2 : ℝ) := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_lt : r < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have ht_mem : (1 / 2 : ℝ) + r ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd : dist ((1 / 2 : ℝ) + r) (1 / 2) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt := hball hd
  rw [indicatorSinWitness_def, Set.indicator_of_mem ht_mem, Real.sin_pi_div_two, one_mul,
    indicatorSinWitness_def, Set.indicator_of_notMem (by simp), zero_mul, Real.dist_eq] at hlt
  norm_num at hlt

/-- `indicatorSinWitness` satisfies `IsPreCaratheodoryCk` on `volume.restrict (Ioo (0 : ℝ) 1)`
for every order `k : ℕ`. -/
theorem isPreCaratheodoryCk_indicatorSinWitness (k : ℕ) :
    IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) k indicatorSinWitness := by
  refine ⟨ae_of_all _ fun _ ↦ contDiff_const.mul Real.contDiff_sin,
    fun _ ↦ ((measurable_const.indicator measurableSet_Ioo).mul measurable_const)
      |>.aestronglyMeasurable, fun n _ ↦ ?_⟩
  refine (essSup_le_of_ae_le 1 (ae_of_all _ fun t ↦ iSup_le fun x ↦ ?_)).trans_lt
    ENNReal.one_lt_top
  rw [← ofReal_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  by_cases ht : t ∈ Ioo (1 / 2 : ℝ) 1
  · rw [show indicatorSinWitness t = Real.sin by
      ext y; rw [indicatorSinWitness_def, Set.indicator_of_mem ht, one_mul]]
    exact (ENNReal.ofReal_le_ofReal (abs_iteratedDeriv_sin_le_one n x)).trans_eq ENNReal.ofReal_one
  · rw [show indicatorSinWitness t = 0 by
      ext y; rw [indicatorSinWitness_def, Set.indicator_of_notMem ht, zero_mul]; rfl]; simp

/-- Nonzero class in `CaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) ℝ ℝ 2` generated by
`indicatorSinWitness`. -/
noncomputable def indicatorSinCk :
    CaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) ℝ ℝ 2 :=
  CaratheodoryCk.mkOfPre indicatorSinWitness (isPreCaratheodoryCk_indicatorSinWitness 2)

theorem indicatorSinCk_def : indicatorSinCk = CaratheodoryCk.mkOfPre indicatorSinWitness
    (isPreCaratheodoryCk_indicatorSinWitness 2) := rfl

/-- `indicatorSinCk` is strictly nonzero in
`CaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) ℝ ℝ 2`. -/
theorem indicatorSinCk_ne_zero : indicatorSinCk ≠ 0 := by
  rw [indicatorSinCk_def, ne_eq,
    CaratheodoryCk.mkOfPre_eq_zero_iff (isPreCaratheodoryCk_indicatorSinWitness 2)]
  intro hae
  have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ {t : ℝ | ¬ ∀ x : ℝ, indicatorSinWitness t x = 0} :=
    fun t ht h0 ↦ by
      have h1 := h0 (Real.pi / 2)
      rw [indicatorSinWitness_def, Set.indicator_of_mem ht, Real.sin_pi_div_two, one_mul] at h1
      exact one_ne_zero h1
  have hmeas0 := measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo,
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), min_self, Real.volume_Ioo] at hmeas0
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 2)).ne' hmeas0

/-- Unbounded smooth function `g t x = x` used as a `C^0`-boundedness separation witness. -/
def linearXWitness (_t x : ℝ) : ℝ := x

theorem linearXWitness_def (t x : ℝ) : linearXWitness t x = x := rfl

@[simp, grind =] theorem linearXWitness_apply (t x : ℝ) : linearXWitness t x = x := rfl

/-- `linearXWitness` is `C^2` in `x` and strongly measurable in `t`, yet fails
`IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 0`. -/
theorem contDiff_and_not_isPreCaratheodoryCk_linearXWitness :
    (∀ t : ℝ, ContDiff ℝ 2 (linearXWitness t)) ∧
      (∀ x : ℝ, AEStronglyMeasurable (fun t ↦ linearXWitness t x)
        (volume.restrict (Ioo (0 : ℝ) 1))) ∧
      ¬ IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 0 linearXWitness := by
  refine ⟨fun _ ↦ contDiff_id, fun _ ↦ aestronglyMeasurable_const, fun hpre ↦ ?_⟩
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  set G := CaratheodoryCk.mkOfPre linearXWitness hpre
  have hne : (ae μ₀).NeBot := ae_neBot.mpr fun h0 ↦ by
    have hm : μ₀ univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm
  have hae : ∀ᵐ _ : ℝ ∂μ₀, ∀ x : ℝ, ‖x‖ ≤ ‖G‖ := by
    filter_upwards [CaratheodoryCk.rep_mkOfPre_ae linearXWitness hpre,
      CaratheodoryCk.ae_norm_rep_le G] with t hrep hbd x
    rw [← linearXWitness_apply t x, ← hrep x]; exact hbd x
  have h1 := hae.exists.choose_spec (‖G‖ + 1)
  rw [Real.norm_of_nonneg (by positivity)] at h1; linarith

/-- Bounded `C^∞`-in-`x` Carathéodory function `h t x = t * sin (x / t)` on `t ∈ (0, 1)` (and `0`
outside `(0, 1)`), separating `IsPreCaratheodoryCk` at orders `1` and `2`. -/
noncomputable def scaledFreqSinWitness (t x : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then t * Real.sin (x / t) else 0

theorem scaledFreqSinWitness_def (t x : ℝ) :
    scaledFreqSinWitness t x = if t ∈ Ioo (0 : ℝ) 1 then t * Real.sin (x / t) else 0 := rfl

/-- `scaledFreqSinWitness` belongs to `IsPreCaratheodoryCk` of order `1` on `(0, 1)` but fails
order `2` because `sup_x |∂_x^2 h(t, x)| = t⁻¹` is essentially unbounded on `(0, 1)`. -/
theorem isPreCaratheodoryCk_one_and_not_two_scaledFreqSinWitness :
    IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 1 scaledFreqSinWitness ∧
      ¬ IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 2 scaledFreqSinWitness := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  have hderiv1 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ∀ x : ℝ,
      deriv (scaledFreqSinWitness t) x = Real.cos (x / t) := fun {t} ht x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ t * Real.sin (y / t)) (Real.cos (x / t)) x := by
      have hmul := (((hasDerivAt_id x).div_const t).sin).const_mul t
      simpa only [id_eq, show t * (Real.cos (x / t) * (1 / t)) = Real.cos (x / t) by
        field_simp [ht.1.ne']] using hmul
    rw [show scaledFreqSinWitness t = fun y ↦ t * Real.sin (y / t) by
      ext y; simp [scaledFreqSinWitness, ht], hd.deriv]
  have hderiv2 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ∀ x : ℝ,
      iteratedDeriv 2 (scaledFreqSinWitness t) x = -t⁻¹ * Real.sin (x / t) := fun {t} ht x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext (hderiv1 ht)]
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (y / t)) (-Real.sin (x / t) * (1 / t)) x := by
      simpa only [id_eq] using ((hasDerivAt_id x).div_const t).cos
    rw [hcos.deriv]; ring
  refine ⟨⟨ae_of_all μ₀ fun t ↦ ?_, fun x ↦ ?_, fun n hn ↦ ?_⟩, fun hpre2 ↦ ?_⟩
  · by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [show scaledFreqSinWitness t = fun y ↦ t * Real.sin (y / t) by
        ext y; simp [scaledFreqSinWitness, ht]]
      exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const t))
    · rw [show scaledFreqSinWitness t = 0 by ext y; simp [scaledFreqSinWitness, ht]]
      exact contDiff_const
  · rw [show (fun t : ℝ ↦ scaledFreqSinWitness t x) =
      (Ioo (0 : ℝ) 1).indicator (fun t ↦ t * Real.sin (x / t)) by
        ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [scaledFreqSinWitness, ht]]
    exact ((measurable_id.mul (Real.continuous_sin.measurable.comp
      (measurable_const.div measurable_id))).indicator measurableSet_Ioo).aestronglyMeasurable
  · refine (essSup_le_of_ae_le 1 ?_).trans_lt ENNReal.one_lt_top
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine iSup_le fun x ↦ ?_
    rw [← ofReal_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    interval_cases n
    · simp only [iteratedDeriv_zero, scaledFreqSinWitness, ht, ↓reduceIte, abs_mul, abs_of_pos ht.1]
      exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        ht.1.le).trans (by linarith [ht.2]))).trans_eq ENNReal.ofReal_one
    · rw [iteratedDeriv_one, hderiv1 ht x]
      exact (ENNReal.ofReal_le_ofReal (Real.abs_cos_le_one _)).trans_eq ENNReal.ofReal_one
  · set H := CaratheodoryCk.mkOfPre scaledFreqSinWitness hpre2
    have hae : ∀ᵐ t : ℝ ∂μ₀, ∀ x : ℝ,
        ‖iteratedFDeriv ℝ 2 (scaledFreqSinWitness t) x‖ ≤ ‖H‖ := by
      filter_upwards [CaratheodoryCk.rep_mkOfPre_ae scaledFreqSinWitness hpre2,
        CaratheodoryCk.ae_norm_iteratedFDeriv_rep_le (le_rfl : 2 ≤ 2) H] with t hrep hbd x
      rw [← funext hrep]; exact hbd x
    let δ : ℝ := min (1 / 2) ((‖H‖ + 1)⁻¹)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr (by positivity))
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hsub : Ioo (0 : ℝ) δ ⊆ {t : ℝ |
        ¬ ∀ x : ℝ, ‖iteratedFDeriv ℝ 2 (scaledFreqSinWitness t) x‖ ≤ ‖H‖} := fun t ht hbd ↦ by
      have ht_inv : ‖H‖ + 1 < t⁻¹ :=
        (lt_inv_comm₀ ht.1 (by positivity)).mp (ht.2.trans_le (min_le_right _ _))
      have hval := hbd ((Real.pi / 2) * t)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv2 ⟨ht.1, ht.2.trans hδ_lt1⟩,
        mul_div_cancel_right₀ (Real.pi / 2) ht.1.ne', Real.sin_pi_div_two, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr ht.1)] at hval
      linarith
    have hnull : μ₀ (Ioo (0 : ℝ) δ) = 0 := measure_mono_null hsub (ae_iff.mp hae)
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hδ_lt1.le), Real.volume_Ioo,
      sub_zero] at hnull
    exact (ENNReal.ofReal_pos.mpr hδ_pos).ne' hnull

/-- Existential summary of regularity separation between `IsPreCaratheodoryCk` of orders `1` and `2`
on `(0, 1)`. -/
theorem exists_isPreCaratheodoryCk_one_and_not_two :
    ∃ h : ℝ → ℝ → ℝ, IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 1 h ∧
      ¬ IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) 2 h :=
  ⟨scaledFreqSinWitness, isPreCaratheodoryCk_one_and_not_two_scaledFreqSinWitness⟩

end Witnesses

end MeasureTheory
