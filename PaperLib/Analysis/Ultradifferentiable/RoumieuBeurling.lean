/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.CarlemanTransform
public import PaperLib.Analysis.Ultradifferentiable.Class
public import PaperLib.Analysis.Ultradifferentiable.KomatsuAssoc

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Roumieu and Beurling Ultradifferentiable Classes and Derivation Closedness

This module defines the factorial-free Roumieu `E_{M}(U)` and Beurling `E_{(M)}(U)` classes of
ultradifferentiable functions on open sets `U ⊆ Fin d → ℝ`, their mixed/weight-matrix counterparts
`E_{ℳ}(U)` and `E_{(ℳ)}(U)`, bridges to `IsDenjoyCarlemanOn` via `facWeight`, and full
characterizations of derivation closedness under standard Lean axioms.

## Main declarations

* `Ultradifferentiable.HasWeightBoundsOn`, `Ultradifferentiable.IsRoumieuOn`,
  `Ultradifferentiable.IsBeurlingOn`: uniform Komatsu-style weight bounds on compact subsets and
  Roumieu/Beurling classes `E_{M}(U)` and `E_{(M)}(U)`.
* `Ultradifferentiable.IsRoumieuDiffClosed`, `Ultradifferentiable.IsBeurlingDiffClosed`:
  closedness of Roumieu and Beurling classes under coordinate partial derivatives.
* `Ultradifferentiable.IsMixedDiffStable`: mixed condition `(M, N)_{dc}`
  (`M (k + 1) ≤ D^(k + 1) N k`).
* `Ultradifferentiable.IsMatrixRoumieuOn`, `Ultradifferentiable.IsMatrixBeurlingOn`,
  `Ultradifferentiable.IsMatrixRoumieuDiffClosed`, `Ultradifferentiable.IsMatrixBeurlingDiffClosed`,
  `Ultradifferentiable.IsMatrixRoumieuDiffStable`, `Ultradifferentiable.IsMatrixBeurlingDiffStable`:
  weight-matrix classes and their Roumieu/Beurling derivation-closedness conditions.
* `Ultradifferentiable.isDenjoyCarlemanOn_iff_isRoumieuOn_facWeight`,
  `Ultradifferentiable.isDiffStable_facWeight_iff`: bridges to factorial Denjoy–Carleman classes.
* `Ultradifferentiable.isRoumieuDiffClosed_iff_isDiffStable`,
  `Ultradifferentiable.isBeurlingDiffClosed_iff_isDiffStable`: full derivation-closedness
  characterizations for proper log-convex sequences (`IsLogConvexWeight`, `IsProperWeight`).
* `Ultradifferentiable.isMatrixRoumieuDiffClosed_iff_isMatrixRoumieuDiffStable`,
  `Ultradifferentiable.isMatrixBeurlingDiffClosed_iff_isMatrixBeurlingDiffStable`: weight-matrix
  derivation-closedness characterizations.

## Source correspondence

* Komatsu (1973), Section 2 (`(M.2)'`, Roumieu and Beurling classes).
* Rainer–Schindl (2014), Proposition 2.12 (6) and Proposition 4.6 (6).

## References

* Gerhard Schindl, *On equivalent reformulations of condition derivation closedness*,
  arXiv:2610.06868 (2026) (source licensed under CC BY 4.0).
-/

open Filter Finset Function Metric Set Topology
open scoped ContDiff Nat Real

namespace Ultradifferentiable

public section

/-! ### Factorial-free Roumieu and Beurling classes -/

/-- Uniform factorial-free weight bounds on `K ⊆ Fin d → ℝ` with constants `C, h > 0`:
`|∂^α f(x)| ≤ C * h ^ |α| * M |α|` for all `α : MultiIndex d` and `x ∈ K`. -/
def HasWeightBoundsOn {d : ℕ} (M : ℕ → ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (C h : ℝ) : Prop :=
  0 < C ∧ 0 < h ∧ ∀ (α : MultiIndex d), ∀ x ∈ K,
    |partialDerivVec ℝ α f x| ≤ C * h ^ α.degree * M α.degree

theorem hasWeightBoundsOn_def {d : ℕ} (M : ℕ → ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (C h : ℝ) :
    HasWeightBoundsOn M K f C h =
      (0 < C ∧ 0 < h ∧ ∀ (α : MultiIndex d), ∀ x ∈ K,
        |partialDerivVec ℝ α f x| ≤ C * h ^ α.degree * M α.degree) := by
  rw [HasWeightBoundsOn]

@[simp, grind =]
theorem hasWeightBoundsOn_iff {d : ℕ} (M : ℕ → ℝ) (K : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (C h : ℝ) :
    HasWeightBoundsOn M K f C h ↔
      0 < C ∧ 0 < h ∧ ∀ (α : MultiIndex d), ∀ x ∈ K,
        |partialDerivVec ℝ α f x| ≤ C * h ^ α.degree * M α.degree :=
  Iff.rfl

/-- Roumieu ultradifferentiable class `E_{M}(U)` on `U ⊆ Fin d → ℝ`. -/
def IsRoumieuOn {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K → ∃ C h, HasWeightBoundsOn M K f C h

theorem isRoumieuOn_def {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsRoumieuOn M U f =
      (ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K → ∃ C h, HasWeightBoundsOn M K f C h) := by
  rw [IsRoumieuOn]

@[simp, grind =]
theorem isRoumieuOn_iff {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsRoumieuOn M U f ↔
      ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K → ∃ C h, HasWeightBoundsOn M K f C h :=
  Iff.rfl

/-- Beurling ultradifferentiable class `E_{(M)}(U)` on `U ⊆ Fin d → ℝ`. -/
def IsBeurlingOn {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ K ⊆ U, IsCompact K → ∀ h > (0 : ℝ), ∃ C, HasWeightBoundsOn M K f C h

theorem isBeurlingOn_def {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsBeurlingOn M U f =
      (ContDiffOn ℝ ∞ f U ∧
        ∀ K ⊆ U, IsCompact K → ∀ h > (0 : ℝ), ∃ C, HasWeightBoundsOn M K f C h) := by
  rw [IsBeurlingOn]

@[simp, grind =]
theorem isBeurlingOn_iff {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsBeurlingOn M U f ↔
      ContDiffOn ℝ ∞ f U ∧
        ∀ K ⊆ U, IsCompact K → ∀ h > (0 : ℝ), ∃ C, HasWeightBoundsOn M K f C h :=
  Iff.rfl

/-- Derivation closedness of the Roumieu class `E_{M}(U)`: closed under all first-order
coordinate partial derivatives `∂_{e_i}`. -/
def IsRoumieuDiffClosed {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ)) : Prop :=
  ∀ f : (Fin d → ℝ) → ℝ, IsRoumieuOn M U f →
    ∀ i : Fin d, IsRoumieuOn M U (partialDerivVec ℝ (Pi.single i 1) f)

theorem isRoumieuDiffClosed_def {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsRoumieuDiffClosed M U =
      (∀ f : (Fin d → ℝ) → ℝ, IsRoumieuOn M U f →
        ∀ i : Fin d, IsRoumieuOn M U (partialDerivVec ℝ (Pi.single i 1) f)) := by
  rw [IsRoumieuDiffClosed]

@[simp, grind =]
theorem isRoumieuDiffClosed_iff {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsRoumieuDiffClosed M U ↔
      ∀ f : (Fin d → ℝ) → ℝ, IsRoumieuOn M U f →
        ∀ i : Fin d, IsRoumieuOn M U (partialDerivVec ℝ (Pi.single i 1) f) :=
  Iff.rfl

/-- Derivation closedness of the Beurling class `E_{(M)}(U)`: closed under all first-order
coordinate partial derivatives `∂_{e_i}`. -/
def IsBeurlingDiffClosed {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ)) : Prop :=
  ∀ f : (Fin d → ℝ) → ℝ, IsBeurlingOn M U f →
    ∀ i : Fin d, IsBeurlingOn M U (partialDerivVec ℝ (Pi.single i 1) f)

theorem isBeurlingDiffClosed_def {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsBeurlingDiffClosed M U =
      (∀ f : (Fin d → ℝ) → ℝ, IsBeurlingOn M U f →
        ∀ i : Fin d, IsBeurlingOn M U (partialDerivVec ℝ (Pi.single i 1) f)) := by
  rw [IsBeurlingDiffClosed]

@[simp, grind =]
theorem isBeurlingDiffClosed_iff {d : ℕ} (M : ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsBeurlingDiffClosed M U ↔
      ∀ f : (Fin d → ℝ) → ℝ, IsBeurlingOn M U f →
        ∀ i : Fin d, IsBeurlingOn M U (partialDerivVec ℝ (Pi.single i 1) f) :=
  Iff.rfl

/-! ### Mixed derivation stability and weight-matrix classes -/

/-- Mixed derivation stability condition `(M, N)_{dc}`:
`∃ D ≥ 1, ∀ k, M (k + 1) ≤ D ^ (k + 1) * N k`. -/
def IsMixedDiffStable (M N : ℕ → ℝ) : Prop :=
  ∃ D ≥ (1 : ℝ), ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * N k

theorem isMixedDiffStable_def (M N : ℕ → ℝ) :
    IsMixedDiffStable M N = (∃ D ≥ (1 : ℝ), ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * N k) := by
  rw [IsMixedDiffStable]

@[simp, grind =]
theorem isMixedDiffStable_iff (M N : ℕ → ℝ) :
    IsMixedDiffStable M N ↔ ∃ D ≥ (1 : ℝ), ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * N k :=
  Iff.rfl

theorem isMixedDiffStable_self_iff (M : ℕ → ℝ) : IsMixedDiffStable M M ↔ IsDiffStable M := by
  rw [isMixedDiffStable_iff, isDiffStable_iff]

/-- Weight-matrix Roumieu class `E_{ℳ}(U)` for a family `ℳ : ℝ → ℕ → ℝ` indexed by `ℓ > 0`. -/
def IsMatrixRoumieuOn {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧
    ∀ K ⊆ U, IsCompact K → ∃ l > (0 : ℝ), ∃ C h, HasWeightBoundsOn (ℳ l) K f C h

theorem isMatrixRoumieuOn_def {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsMatrixRoumieuOn ℳ U f =
      (ContDiffOn ℝ ∞ f U ∧
        ∀ K ⊆ U, IsCompact K → ∃ l > (0 : ℝ), ∃ C h, HasWeightBoundsOn (ℳ l) K f C h) := by
  rw [IsMatrixRoumieuOn]

@[simp, grind =]
theorem isMatrixRoumieuOn_iff {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsMatrixRoumieuOn ℳ U f ↔
      ContDiffOn ℝ ∞ f U ∧
        ∀ K ⊆ U, IsCompact K → ∃ l > (0 : ℝ), ∃ C h, HasWeightBoundsOn (ℳ l) K f C h :=
  Iff.rfl

/-- Weight-matrix Beurling class `E_{(ℳ)}(U)` for a family `ℳ : ℝ → ℕ → ℝ` indexed by `ℓ > 0`. -/
def IsMatrixBeurlingOn {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧
    ∀ K ⊆ U, IsCompact K → ∀ l > (0 : ℝ), ∀ h > (0 : ℝ), ∃ C, HasWeightBoundsOn (ℳ l) K f C h

theorem isMatrixBeurlingOn_def {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsMatrixBeurlingOn ℳ U f =
      (ContDiffOn ℝ ∞ f U ∧
        ∀ K ⊆ U, IsCompact K →
          ∀ l > (0 : ℝ), ∀ h > (0 : ℝ), ∃ C, HasWeightBoundsOn (ℳ l) K f C h) := by
  rw [IsMatrixBeurlingOn]

@[simp, grind =]
theorem isMatrixBeurlingOn_iff {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    IsMatrixBeurlingOn ℳ U f ↔
      ContDiffOn ℝ ∞ f U ∧
        ∀ K ⊆ U, IsCompact K →
          ∀ l > (0 : ℝ), ∀ h > (0 : ℝ), ∃ C, HasWeightBoundsOn (ℳ l) K f C h :=
  Iff.rfl

/-- Derivation closedness of the weight-matrix Roumieu class `E_{ℳ}(U)`. -/
def IsMatrixRoumieuDiffClosed {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ)) : Prop :=
  ∀ f : (Fin d → ℝ) → ℝ, IsMatrixRoumieuOn ℳ U f →
    ∀ i : Fin d, IsMatrixRoumieuOn ℳ U (partialDerivVec ℝ (Pi.single i 1) f)

theorem isMatrixRoumieuDiffClosed_def {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsMatrixRoumieuDiffClosed ℳ U =
      (∀ f : (Fin d → ℝ) → ℝ, IsMatrixRoumieuOn ℳ U f →
        ∀ i : Fin d, IsMatrixRoumieuOn ℳ U (partialDerivVec ℝ (Pi.single i 1) f)) := by
  rw [IsMatrixRoumieuDiffClosed]

@[simp, grind =]
theorem isMatrixRoumieuDiffClosed_iff {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsMatrixRoumieuDiffClosed ℳ U ↔
      ∀ f : (Fin d → ℝ) → ℝ, IsMatrixRoumieuOn ℳ U f →
        ∀ i : Fin d, IsMatrixRoumieuOn ℳ U (partialDerivVec ℝ (Pi.single i 1) f) :=
  Iff.rfl

/-- Derivation closedness of the weight-matrix Beurling class `E_{(ℳ)}(U)`. -/
def IsMatrixBeurlingDiffClosed {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ)) : Prop :=
  ∀ f : (Fin d → ℝ) → ℝ, IsMatrixBeurlingOn ℳ U f →
    ∀ i : Fin d, IsMatrixBeurlingOn ℳ U (partialDerivVec ℝ (Pi.single i 1) f)

theorem isMatrixBeurlingDiffClosed_def {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsMatrixBeurlingDiffClosed ℳ U =
      (∀ f : (Fin d → ℝ) → ℝ, IsMatrixBeurlingOn ℳ U f →
        ∀ i : Fin d, IsMatrixBeurlingOn ℳ U (partialDerivVec ℝ (Pi.single i 1) f)) := by
  rw [IsMatrixBeurlingDiffClosed]

@[simp, grind =]
theorem isMatrixBeurlingDiffClosed_iff {d : ℕ} (ℳ : ℝ → ℕ → ℝ) (U : Set (Fin d → ℝ)) :
    IsMatrixBeurlingDiffClosed ℳ U ↔
      ∀ f : (Fin d → ℝ) → ℝ, IsMatrixBeurlingOn ℳ U f →
        ∀ i : Fin d, IsMatrixBeurlingOn ℳ U (partialDerivVec ℝ (Pi.single i 1) f) :=
  Iff.rfl

/-- Weight-matrix Roumieu derivation-stability condition `(ℳ_{\{dc\}})`:
`∀ ℓ₁ > 0, ∃ ℓ₂ > 0, IsMixedDiffStable (ℳ ℓ₁) (ℳ ℓ₂)`. -/
def IsMatrixRoumieuDiffStable (ℳ : ℝ → ℕ → ℝ) : Prop :=
  ∀ l₁ > (0 : ℝ), ∃ l₂ > (0 : ℝ), IsMixedDiffStable (ℳ l₁) (ℳ l₂)

theorem isMatrixRoumieuDiffStable_def (ℳ : ℝ → ℕ → ℝ) :
    IsMatrixRoumieuDiffStable ℳ =
      (∀ l₁ > (0 : ℝ), ∃ l₂ > (0 : ℝ), IsMixedDiffStable (ℳ l₁) (ℳ l₂)) := by
  rw [IsMatrixRoumieuDiffStable]

@[simp, grind =]
theorem isMatrixRoumieuDiffStable_iff (ℳ : ℝ → ℕ → ℝ) :
    IsMatrixRoumieuDiffStable ℳ ↔
      ∀ l₁ > (0 : ℝ), ∃ l₂ > (0 : ℝ), IsMixedDiffStable (ℳ l₁) (ℳ l₂) :=
  Iff.rfl

/-- Weight-matrix Beurling derivation-stability condition `(ℳ_{(dc)})`:
`∀ ℓ₂ > 0, ∃ ℓ₁ > 0, IsMixedDiffStable (ℳ ℓ₁) (ℳ ℓ₂)`. -/
def IsMatrixBeurlingDiffStable (ℳ : ℝ → ℕ → ℝ) : Prop :=
  ∀ l₂ > (0 : ℝ), ∃ l₁ > (0 : ℝ), IsMixedDiffStable (ℳ l₁) (ℳ l₂)

theorem isMatrixBeurlingDiffStable_def (ℳ : ℝ → ℕ → ℝ) :
    IsMatrixBeurlingDiffStable ℳ =
      (∀ l₂ > (0 : ℝ), ∃ l₁ > (0 : ℝ), IsMixedDiffStable (ℳ l₁) (ℳ l₂)) := by
  rw [IsMatrixBeurlingDiffStable]

@[simp, grind =]
theorem isMatrixBeurlingDiffStable_iff (ℳ : ℝ → ℕ → ℝ) :
    IsMatrixBeurlingDiffStable ℳ ↔
      ∀ l₂ > (0 : ℝ), ∃ l₁ > (0 : ℝ), IsMixedDiffStable (ℳ l₁) (ℳ l₂) :=
  Iff.rfl

/-! ### Basic properties, weight-domination invariance, and bridges to `IsDenjoyCarlemanOn` -/

section BasicClassAPI

variable {d : ℕ} {M N : ℕ → ℝ} {ℳ : ℝ → ℕ → ℝ} {K K' U V : Set (Fin d → ℝ)}
  {f g : (Fin d → ℝ) → ℝ} {C h : ℝ}

theorem HasWeightBoundsOn.mono_subset (hb : HasWeightBoundsOn M K f C h) (hsub : K' ⊆ K) :
    HasWeightBoundsOn M K' f C h :=
  ⟨hb.1, hb.2.1, fun α x hx ↦ hb.2.2 α x (hsub hx)⟩

theorem HasWeightBoundsOn.mono_constants (hM : ∀ k : ℕ, 0 ≤ M k)
    (hb : HasWeightBoundsOn M K f C h) {C' h' : ℝ} (hC : C ≤ C') (hh : h ≤ h') :
    HasWeightBoundsOn M K f C' h' := by
  refine ⟨lt_of_lt_of_le hb.1 hC, lt_of_lt_of_le hb.2.1 hh, fun α x hx ↦ (hb.2.2 α x hx).trans ?_⟩
  have hpow : h ^ α.degree ≤ h' ^ α.degree := pow_le_pow_left₀ hb.2.1.le hh _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hC hpow (pow_nonneg hb.2.1.le _) (le_trans hb.1.le hC)) (hM α.degree)

theorem HasWeightBoundsOn.congr_of_eventuallyEq (hb : HasWeightBoundsOn M K f C h)
    (heq : ∀ x ∈ K, f =ᶠ[𝓝 x] g) : HasWeightBoundsOn M K g C h :=
  ⟨hb.1, hb.2.1, fun α x hx ↦ by
    rw [← partialDerivVec_congr_of_eventuallyEq (heq x hx) α]; exact hb.2.2 α x hx⟩

theorem HasWeightBoundsOn.of_weightDom (hMN : WeightDom M N) (hb : HasWeightBoundsOn M K f C h) :
    ∃ C₀ ≥ (1 : ℝ), HasWeightBoundsOn N K f (C * C₀) (h * C₀) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := (weightDom_iff M N).mp hMN
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  refine ⟨C₀, hC₀1, mul_pos hb.1 hC₀_pos, mul_pos hb.2.1 hC₀_pos, fun α x hx ↦ ?_⟩
  have hpos : 0 ≤ C * h ^ α.degree := mul_nonneg hb.1.le (pow_nonneg hb.2.1.le α.degree)
  calc |partialDerivVec ℝ α f x|
      ≤ C * h ^ α.degree * M α.degree := hb.2.2 α x hx
    _ ≤ C * h ^ α.degree * (C₀ ^ (α.degree + 1) * N α.degree) :=
        mul_le_mul_of_nonneg_left (hC₀ α.degree) hpos
    _ = (C * C₀) * (h * C₀) ^ α.degree * N α.degree := by
        rw [pow_succ, mul_pow]; ring

theorem IsRoumieuOn.contDiffOn (hf : IsRoumieuOn M U f) : ContDiffOn ℝ ∞ f U := hf.1

theorem IsRoumieuOn.mono (hf : IsRoumieuOn M U f) (hsub : V ⊆ U) : IsRoumieuOn M V f :=
  ⟨hf.1.mono hsub, fun K hKV hKc ↦ hf.2 K (hKV.trans hsub) hKc⟩

theorem IsRoumieuOn.congr_of_eqOn (hU : IsOpen U) (hf : IsRoumieuOn M U f) (heq : EqOn f g U) :
    IsRoumieuOn M U g :=
  ⟨hf.1.congr fun x hx ↦ (heq hx).symm, fun K hKU hKc ↦ by
    obtain ⟨C, h, hb⟩ := hf.2 K hKU hKc
    exact ⟨C, h, hb.congr_of_eventuallyEq fun x hx ↦
      eventually_of_mem (hU.mem_nhds (hKU hx)) heq⟩⟩

theorem IsRoumieuOn.of_weightDom (hMN : WeightDom M N) (hf : IsRoumieuOn M U f) :
    IsRoumieuOn N U f := by
  refine ⟨hf.1, fun K hKU hKc ↦ ?_⟩
  obtain ⟨C, h, hb⟩ := hf.2 K hKU hKc
  obtain ⟨C₀, _, hb'⟩ := hb.of_weightDom hMN
  exact ⟨C * C₀, h * C₀, hb'⟩

theorem IsRoumieuOn.congr_weightEquiv (hMN : WeightEquiv M N) :
    IsRoumieuOn M U f ↔ IsRoumieuOn N U f :=
  ⟨fun h ↦ h.of_weightDom ((weightEquiv_iff M N).mp hMN).1,
    fun h ↦ h.of_weightDom ((weightEquiv_iff M N).mp hMN).2⟩

theorem IsBeurlingOn.contDiffOn (hf : IsBeurlingOn M U f) : ContDiffOn ℝ ∞ f U := hf.1

theorem IsBeurlingOn.mono (hf : IsBeurlingOn M U f) (hsub : V ⊆ U) : IsBeurlingOn M V f :=
  ⟨hf.1.mono hsub, fun K hKV hKc ↦ hf.2 K (hKV.trans hsub) hKc⟩

theorem IsBeurlingOn.congr_of_eqOn (hU : IsOpen U) (hf : IsBeurlingOn M U f) (heq : EqOn f g U) :
    IsBeurlingOn M U g :=
  ⟨hf.1.congr fun x hx ↦ (heq hx).symm, fun K hKU hKc h hh ↦ by
    obtain ⟨C, hb⟩ := hf.2 K hKU hKc h hh
    exact ⟨C, hb.congr_of_eventuallyEq fun x hx ↦
      eventually_of_mem (hU.mem_nhds (hKU hx)) heq⟩⟩

theorem IsBeurlingOn.of_weightDom (hMN : WeightDom M N) (hf : IsBeurlingOn M U f) :
    IsBeurlingOn N U f := by
  refine ⟨hf.1, fun K hKU hKc h' hh' ↦ ?_⟩
  obtain ⟨C₀, hC₀1, hC₀⟩ := (weightDom_iff M N).mp hMN
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  obtain ⟨C, hb⟩ := hf.2 K hKU hKc (h' / C₀) (div_pos hh' hC₀_pos)
  refine ⟨C * C₀, mul_pos hb.1 hC₀_pos, hh', fun α x hx ↦ ?_⟩
  have hpos : 0 ≤ C * (h' / C₀) ^ α.degree :=
    mul_nonneg hb.1.le (pow_nonneg (div_pos hh' hC₀_pos).le α.degree)
  calc |partialDerivVec ℝ α f x|
      ≤ C * (h' / C₀) ^ α.degree * M α.degree := hb.2.2 α x hx
    _ ≤ C * (h' / C₀) ^ α.degree * (C₀ ^ (α.degree + 1) * N α.degree) :=
        mul_le_mul_of_nonneg_left (hC₀ α.degree) hpos
    _ = (C * C₀) * h' ^ α.degree * N α.degree := by
        rw [pow_succ, div_pow]
        field_simp [pow_ne_zero _ hC₀_pos.ne']

theorem IsBeurlingOn.congr_weightEquiv (hMN : WeightEquiv M N) :
    IsBeurlingOn M U f ↔ IsBeurlingOn N U f :=
  ⟨fun h ↦ h.of_weightDom ((weightEquiv_iff M N).mp hMN).1,
    fun h ↦ h.of_weightDom ((weightEquiv_iff M N).mp hMN).2⟩

theorem IsBeurlingOn.toIsRoumieuOn (hf : IsBeurlingOn M U f) : IsRoumieuOn M U f :=
  ⟨hf.1, fun K hKU hKc ↦
    let ⟨C, hb⟩ := hf.2 K hKU hKc 1 zero_lt_one
    ⟨C, 1, hb⟩⟩

theorem IsRoumieuDiffClosed.congr_weightEquiv (hMN : WeightEquiv M N) :
    IsRoumieuDiffClosed M U ↔ IsRoumieuDiffClosed N U := by
  simp only [isRoumieuDiffClosed_iff, IsRoumieuOn.congr_weightEquiv hMN]

theorem IsBeurlingDiffClosed.congr_weightEquiv (hMN : WeightEquiv M N) :
    IsBeurlingDiffClosed M U ↔ IsBeurlingDiffClosed N U := by
  simp only [isBeurlingDiffClosed_iff, IsBeurlingOn.congr_weightEquiv hMN]

theorem IsMatrixRoumieuOn.congr_of_eqOn (hU : IsOpen U) (hf : IsMatrixRoumieuOn ℳ U f)
    (heq : EqOn f g U) : IsMatrixRoumieuOn ℳ U g :=
  ⟨hf.1.congr fun x hx ↦ (heq hx).symm, fun K hKU hKc ↦ by
    obtain ⟨l, hl, C, h, hb⟩ := hf.2 K hKU hKc
    exact ⟨l, hl, C, h, hb.congr_of_eventuallyEq fun x hx ↦
      eventually_of_mem (hU.mem_nhds (hKU hx)) heq⟩⟩

theorem IsMatrixBeurlingOn.congr_of_eqOn (hU : IsOpen U) (hf : IsMatrixBeurlingOn ℳ U f)
    (heq : EqOn f g U) : IsMatrixBeurlingOn ℳ U g :=
  ⟨hf.1.congr fun x hx ↦ (heq hx).symm, fun K hKU hKc l hl h hh ↦ by
    obtain ⟨C, hb⟩ := hf.2 K hKU hKc l hl h hh
    exact ⟨C, hb.congr_of_eventuallyEq fun x hx ↦
      eventually_of_mem (hU.mem_nhds (hKU hx)) heq⟩⟩

theorem hasDenjoyCarlemanBoundsOn_iff_hasWeightBoundsOn_facWeight (A B : ℝ) :
    HasDenjoyCarlemanBoundsOn M K f A B ↔ HasWeightBoundsOn (facWeight M) K f A B := by
  simp only [hasDenjoyCarlemanBoundsOn_iff, hasWeightBoundsOn_iff, facWeight_apply, mul_assoc]

theorem isDenjoyCarlemanOn_iff_isRoumieuOn_facWeight :
    IsDenjoyCarlemanOn M U f ↔ IsRoumieuOn (facWeight M) U f := by
  simp only [isDenjoyCarlemanOn_iff, isRoumieuOn_iff,
    hasDenjoyCarlemanBoundsOn_iff_hasWeightBoundsOn_facWeight]

theorem isDiffStable_facWeight_iff (hMpos : ∀ k : ℕ, 0 ≤ M k) :
    IsDiffStable (facWeight M) ↔ IsDiffStable M := by
  constructor
  · rintro ⟨D, hD1, hD⟩
    refine ⟨D, hD1, fun k ↦ ?_⟩
    have hfac : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) = ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hstep : ((k + 1 : ℕ) : ℝ) * M (k + 1) * (k.factorial : ℝ) ≤
        D ^ (k + 1) * M k * (k.factorial : ℝ) := by
      calc ((k + 1 : ℕ) : ℝ) * M (k + 1) * (k.factorial : ℝ)
          = facWeight M (k + 1) := by rw [facWeight_apply, ← hfac]; ring
        _ ≤ D ^ (k + 1) * facWeight M k := hD k
        _ = D ^ (k + 1) * M k * (k.factorial : ℝ) := by rw [facWeight_apply]; ring
    have hstep' : ((k + 1 : ℕ) : ℝ) * M (k + 1) ≤ D ^ (k + 1) * M k :=
      le_of_mul_le_mul_right hstep hk_pos
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact (le_mul_of_one_le_left (hMpos (k + 1)) hk1).trans hstep'
  · rintro ⟨D, hD1, hD⟩
    refine ⟨2 * D, by linarith, fun k ↦ ?_⟩
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast show k + 1 ≤ 2 ^ (k + 1) by
        induction k with
        | zero => simp
        | succ m ih => rw [pow_succ]; omega
    have hfac_pos : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    have hMnn : 0 ≤ M (k + 1) := hMpos (k + 1)
    calc facWeight M (k + 1)
        = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * M (k + 1) := by
          rw [facWeight_apply, Nat.factorial_succ]; push_cast; ring
      _ ≤ (2 : ℝ) ^ (k + 1) * (k.factorial : ℝ) * (D ^ (k + 1) * M k) := by gcongr; exact hD k
      _ = (2 * D) ^ (k + 1) * facWeight M k := by rw [facWeight_apply, mul_pow]; ring

/-- Non-vacuity and non-tautology witness on `ℝ^1`: constant `1` belongs to both `E_{(M)}(univ)`
and `E_{M}(univ)` whenever `M` is positive, while `x ↦ |x 0|` belongs to neither. -/
theorem exists_isBeurlingOn_and_not (hM : IsPosWeightSeq M) :
    (∃ f : (Fin 1 → ℝ) → ℝ, IsBeurlingOn M Set.univ f ∧ IsRoumieuOn M Set.univ f) ∧
      (∃ g : (Fin 1 → ℝ) → ℝ, ¬ IsRoumieuOn M Set.univ g ∧ ¬ IsBeurlingOn M Set.univ g) := by
  have hpos : ∀ j : ℕ, 0 < M j := (isPosWeightSeq_iff M).mp hM
  have h1 : IsBeurlingOn M Set.univ (1 : (Fin 1 → ℝ) → ℝ) := by
    refine ⟨contDiffOn_const, fun K _ _ h hh ↦ ⟨max (1 / M 0) 1, by positivity, hh,
      fun α x _ ↦ ?_⟩⟩
    change |partialDerivVec ℝ α (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) x| ≤ _
    rw [partialDerivVec_const]
    by_cases hα : α = 0
    · subst hα
      simp only [↓reduceIte, abs_one, MultiIndex.degree_zero, pow_zero, mul_one]
      have hM0 : 0 < M 0 := hpos 0
      calc (1 : ℝ) = (1 / M 0) * M 0 := by field_simp [hM0.ne']
        _ ≤ max (1 / M 0) 1 * M 0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0.le
    · simp only [hα, ↓reduceIte, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hh.le _)) (hpos α.degree).le
  have hnot_r : ¬ IsRoumieuOn M Set.univ (fun x : Fin 1 → ℝ ↦ |x 0|) := by
    intro h
    have hdiff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have h1' : DifferentiableAt ℝ (fun x : Fin 1 → ℝ ↦ |x 0|) (0 : Fin 1 → ℝ) :=
        ((h.1.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ 0))).of_le
          (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
      have h2' : DifferentiableAt ℝ (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (0 : ℝ) :=
        differentiableAt_pi.mpr fun _ ↦ differentiableAt_id
      simpa [Function.comp_def] using h1'.comp (0 : ℝ) h2'
    exact not_differentiableAt_abs_zero hdiff
  exact ⟨⟨1, h1, h1.toIsRoumieuOn⟩,
    ⟨fun x ↦ |x 0|, hnot_r, fun hb ↦ hnot_r hb.toIsRoumieuOn⟩⟩

end BasicClassAPI

/-! ### Higher-order derivatives and sufficiency of `(dc)` -/

section Sufficiency

private lemma contDiffOn_partialDerivVec {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (γ : MultiIndex d) :
    ContDiffOn ℝ ∞ (partialDerivVec ℝ γ f) U := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ γ.degree f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by norm_cast)
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.degree ↦ Fin d → ℝ) ℝ
    (fun k ↦ Pi.single (γ.coordFun k) 1)).contDiff.of_le le_top).contDiffAt.comp x
    h1).contDiffWithinAt

private lemma partialDerivVec_mem_of_single {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (P : ((Fin d → ℝ) → ℝ) → Prop)
    (hcd : ∀ {f}, P f → ContDiffOn ℝ ∞ f U)
    (hcongr : ∀ {f g}, EqOn f g U → P f → P g)
    (hstep : ∀ {f}, P f → ∀ i : Fin d, P (partialDerivVec ℝ (Pi.single i 1) f))
    {f : (Fin d → ℝ) → ℝ} (hf : P f) (α : MultiIndex d) :
    P (partialDerivVec ℝ α f) := by
  suffices h : ∀ (n : ℕ) (γ : MultiIndex d), γ.degree = n → P (partialDerivVec ℝ γ f) from
    h α.degree α rfl
  intro n
  induction n with
  | zero =>
    intro γ hγ
    have h0 : γ = 0 := MultiIndex.eq_zero_of_degree_eq_zero hγ
    subst h0
    exact hcongr (fun x _ ↦ (partialDerivVec_zero f x).symm) hf
  | succ m ih =>
    intro γ hγ
    have hne : γ ≠ 0 := by intro h; subst h; simp at hγ
    obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < γ i := by
      by_contra! h; exact hne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    let γ' : MultiIndex d := γ - Pi.single i 1
    have hγ_eq : γ = γ' + Pi.single i 1 := by
      ext j; by_cases hji : j = i
      · subst hji; simp [γ']; omega
      · simp [γ', hji]
    have hγ'_deg : γ'.degree = m := by
      have h := congr_arg MultiIndex.degree hγ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hγ] at h; omega
    have hsub := ih γ' hγ'_deg
    have hstep' := hstep hsub i
    refine hcongr (fun x hx ↦ ?_) hstep'
    have hcomm : γ' + Pi.single i 1 = Pi.single i 1 + γ' := add_comm _ _
    have hfx2 : ContDiffAt ℝ (MultiIndex.degree (Pi.single i 1) + γ'.degree : ℕ) f x :=
      ((hcd hf).contDiffAt (hU.mem_nhds hx)).of_le (by norm_cast; exact le_top)
    have hadd2 := partialDerivVec_add_index (Pi.single i 1) γ' hfx2
    rw [hγ_eq]
    calc partialDerivVec ℝ (Pi.single i 1) (partialDerivVec ℝ γ' f) x
        = partialDerivVec ℝ (Pi.single i 1 + γ') f x := hadd2.symm
      _ = partialDerivVec ℝ (γ' + Pi.single i 1) f x := by rw [hcomm]

theorem IsRoumieuDiffClosed.partialDerivVec {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hc : IsRoumieuDiffClosed M U) {f : (Fin d → ℝ) → ℝ}
    (hf : IsRoumieuOn M U f) (α : MultiIndex d) :
    IsRoumieuOn M U (_root_.partialDerivVec ℝ α f) :=
  partialDerivVec_mem_of_single hU (IsRoumieuOn M U) (fun h ↦ h.1)
    (fun heq h ↦ h.congr_of_eqOn hU heq) (fun h i ↦ hc _ h i) hf α

theorem IsBeurlingDiffClosed.partialDerivVec {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hc : IsBeurlingDiffClosed M U) {f : (Fin d → ℝ) → ℝ}
    (hf : IsBeurlingOn M U f) (α : MultiIndex d) :
    IsBeurlingOn M U (_root_.partialDerivVec ℝ α f) :=
  partialDerivVec_mem_of_single hU (IsBeurlingOn M U) (fun h ↦ h.1)
    (fun heq h ↦ h.congr_of_eqOn hU heq) (fun h i ↦ hc _ h i) hf α

theorem IsMatrixRoumieuDiffClosed.partialDerivVec {d : ℕ} {ℳ : ℝ → ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hc : IsMatrixRoumieuDiffClosed ℳ U) {f : (Fin d → ℝ) → ℝ}
    (hf : IsMatrixRoumieuOn ℳ U f) (α : MultiIndex d) :
    IsMatrixRoumieuOn ℳ U (_root_.partialDerivVec ℝ α f) :=
  partialDerivVec_mem_of_single hU (IsMatrixRoumieuOn ℳ U) (fun h ↦ h.1)
    (fun heq h ↦ h.congr_of_eqOn hU heq) (fun h i ↦ hc _ h i) hf α

theorem IsMatrixBeurlingDiffClosed.partialDerivVec {d : ℕ} {ℳ : ℝ → ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hc : IsMatrixBeurlingDiffClosed ℳ U) {f : (Fin d → ℝ) → ℝ}
    (hf : IsMatrixBeurlingOn ℳ U f) (α : MultiIndex d) :
    IsMatrixBeurlingOn ℳ U (_root_.partialDerivVec ℝ α f) :=
  partialDerivVec_mem_of_single hU (IsMatrixBeurlingOn ℳ U) (fun h ↦ h.1)
    (fun heq h ↦ h.congr_of_eqOn hU heq) (fun h i ↦ hc _ h i) hf α

theorem HasWeightBoundsOn.single_partialDerivVec_of_isMixedDiffStable {d : ℕ}
    {M N : ℕ → ℝ} {K U : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} {C h D : ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hf_cd : ContDiffOn ℝ ∞ f U)
    (hD1 : 1 ≤ D) (hD : ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * N k)
    (hb : HasWeightBoundsOn M K f C h) (i : Fin d) :
    HasWeightBoundsOn N K (partialDerivVec ℝ (Pi.single i 1) f) (C * h * D) (h * D) := by
  have hC0 : 0 < C := hb.1
  have hh0 : 0 < h := hb.2.1
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  refine ⟨by positivity, by positivity, fun α x hx ↦ ?_⟩
  have hcd : ContDiffAt ℝ (α.degree + MultiIndex.degree (Pi.single i 1) : ℕ) f x :=
    (hf_cd.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top)
  rw [← partialDerivVec_add_index α (Pi.single i 1) hcd]
  have h1 := hb.2.2 (α + Pi.single i 1) x hx
  rw [MultiIndex.degree_add, MultiIndex.degree_single] at h1
  have hpos : 0 ≤ C * h ^ (α.degree + 1) := mul_nonneg hC0.le (pow_nonneg hh0.le _)
  calc |partialDerivVec ℝ (α + Pi.single i 1) f x|
      ≤ C * h ^ (α.degree + 1) * M (α.degree + 1) := h1
    _ ≤ C * h ^ (α.degree + 1) * (D ^ (α.degree + 1) * N α.degree) :=
        mul_le_mul_of_nonneg_left (hD α.degree) hpos
    _ = (C * h * D) * (h * D) ^ α.degree * N α.degree := by
        rw [pow_succ, pow_succ, mul_pow]; ring

theorem IsRoumieuOn.partialDerivVec_single_of_isMixedDiffStable {d : ℕ}
    {M N : ℕ → ℝ} {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hMN : IsMixedDiffStable M N)
    {f : (Fin d → ℝ) → ℝ} (hf : IsRoumieuOn M U f) (i : Fin d) :
    IsRoumieuOn N U (partialDerivVec ℝ (Pi.single i 1) f) := by
  rcases hMN with ⟨D, hD1, hD⟩
  refine ⟨contDiffOn_partialDerivVec hU hf.1 _, fun K hKU hKc ↦ ?_⟩
  obtain ⟨C, h, hb⟩ := hf.2 K hKU hKc
  exact ⟨C * h * D, h * D, hb.single_partialDerivVec_of_isMixedDiffStable hU hKU hf.1 hD1 hD i⟩

theorem IsBeurlingOn.partialDerivVec_single_of_isMixedDiffStable {d : ℕ}
    {M N : ℕ → ℝ} {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hMN : IsMixedDiffStable M N)
    {f : (Fin d → ℝ) → ℝ} (hf : IsBeurlingOn M U f) (i : Fin d) :
    IsBeurlingOn N U (partialDerivVec ℝ (Pi.single i 1) f) := by
  rcases hMN with ⟨D, hD1, hD⟩
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  refine ⟨contDiffOn_partialDerivVec hU hf.1 _, fun K hKU hKc h' hh' ↦ ?_⟩
  obtain ⟨C, hb⟩ := hf.2 K hKU hKc (h' / D) (div_pos hh' hD0)
  have hbd := hb.single_partialDerivVec_of_isMixedDiffStable hU hKU hf.1 hD1 hD i
  rw [div_mul_cancel₀ _ hD0.ne'] at hbd
  exact ⟨C * (h' / D) * D, hbd⟩

theorem isRoumieuDiffClosed_of_isDiffStable {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hD : IsDiffStable M) : IsRoumieuDiffClosed M U :=
  fun _ hf i ↦ hf.partialDerivVec_single_of_isMixedDiffStable hU
    ((isMixedDiffStable_self_iff M).mpr hD) i

theorem isBeurlingDiffClosed_of_isDiffStable {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hD : IsDiffStable M) : IsBeurlingDiffClosed M U :=
  fun _ hf i ↦ hf.partialDerivVec_single_of_isMixedDiffStable hU
    ((isMixedDiffStable_self_iff M).mpr hD) i

theorem IsRoumieuOn.partialDerivVec_of_isDiffStable {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hD : IsDiffStable M) {f : (Fin d → ℝ) → ℝ} (hf : IsRoumieuOn M U f)
    (α : MultiIndex d) : IsRoumieuOn M U (_root_.partialDerivVec ℝ α f) :=
  (isRoumieuDiffClosed_of_isDiffStable hU hD).partialDerivVec hU hf α

theorem IsBeurlingOn.partialDerivVec_of_isDiffStable {d : ℕ} {M : ℕ → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hD : IsDiffStable M) {f : (Fin d → ℝ) → ℝ} (hf : IsBeurlingOn M U f)
    (α : MultiIndex d) : IsBeurlingOn M U (_root_.partialDerivVec ℝ α f) :=
  (isBeurlingDiffClosed_of_isDiffStable hU hD).partialDerivVec hU hf α

theorem isMatrixRoumieuDiffClosed_of_isMatrixRoumieuDiffStable {d : ℕ} {ℳ : ℝ → ℕ → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hds : IsMatrixRoumieuDiffStable ℳ) :
    IsMatrixRoumieuDiffClosed ℳ U := by
  intro f hf i
  refine ⟨contDiffOn_partialDerivVec hU hf.1 _, fun K hKU hKc ↦ ?_⟩
  obtain ⟨l₁, hl₁, C, h, hb⟩ := hf.2 K hKU hKc
  obtain ⟨l₂, hl₂, D, hD1, hD⟩ := hds l₁ hl₁
  exact ⟨l₂, hl₂, C * h * D, h * D,
    hb.single_partialDerivVec_of_isMixedDiffStable hU hKU hf.1 hD1 hD i⟩

theorem isMatrixBeurlingDiffClosed_of_isMatrixBeurlingDiffStable {d : ℕ} {ℳ : ℝ → ℕ → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hds : IsMatrixBeurlingDiffStable ℳ) :
    IsMatrixBeurlingDiffClosed ℳ U := by
  intro f hf i
  refine ⟨contDiffOn_partialDerivVec hU hf.1 _, fun K hKU hKc l₂ hl₂ h' hh' ↦ ?_⟩
  obtain ⟨l₁, hl₁, D, hD1, hD⟩ := hds l₂ hl₂
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  obtain ⟨C, hb⟩ := hf.2 K hKU hKc l₁ hl₁ (h' / D) (div_pos hh' hD0)
  have hbd := hb.single_partialDerivVec_of_isMixedDiffStable hU hKU hf.1 hD1 hD i
  rw [div_mul_cancel₀ _ hD0.ne'] at hbd
  exact ⟨C * (h' / D) * D, hbd⟩

end Sufficiency

/-! ### Trigonometric series counterexample engine -/

section TrigCounterexample

private noncomputable def trigTerm (a c : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  a k * (Real.cos (c k * t) + Real.sin (c k * t))

private noncomputable def trigSeries (a c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, trigTerm a c k t

private lemma iteratedDeriv_cos_add_sin_mul (a c : ℝ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ ↦ a * (Real.cos (c * s) + Real.sin (c * s))) t =
      a * c ^ j * (Real.cos (c * t + (j : ℝ) * (Real.pi / 2)) +
        Real.sin (c * t + (j : ℝ) * (Real.pi / 2))) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun s : ℝ ↦ a * (Real.cos (c * s) + Real.sin (c * s))) =
        fun s : ℝ ↦ a * c ^ j * (Real.cos (c * s + (j : ℝ) * (Real.pi / 2)) +
          Real.sin (c * s + (j : ℝ) * (Real.pi / 2))) :=
      funext ih
    rw [hfun]
    have hd_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s + (j : ℝ) * (Real.pi / 2)))
        (c * Real.cos (c * t + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2))) t := by
      have h1 := ((hasDerivAt_id t).const_mul c |>.add_const ((j : ℝ) * (Real.pi / 2))).cos
      refine h1.congr_deriv ?_
      have harg : c * t + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (c * t + (j : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
      rw [harg, Real.cos_add_pi_div_two]
      simp only [id_eq]
      ring
    have hd_sin : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s + (j : ℝ) * (Real.pi / 2)))
        (c * Real.sin (c * t + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2))) t := by
      have h1 := ((hasDerivAt_id t).const_mul c |>.add_const ((j : ℝ) * (Real.pi / 2))).sin
      refine h1.congr_deriv ?_
      have harg : c * t + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (c * t + (j : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
      rw [harg, Real.sin_add_pi_div_two]
      simp only [id_eq]
      ring
    have hd : HasDerivAt
        (fun s : ℝ ↦ a * c ^ j * (Real.cos (c * s + (j : ℝ) * (Real.pi / 2)) +
          Real.sin (c * s + (j : ℝ) * (Real.pi / 2))))
        (a * c ^ (j + 1) * (Real.cos (c * t + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2)) +
          Real.sin (c * t + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2)))) t := by
      refine ((hd_cos.add hd_sin).const_mul (a * c ^ j)).congr_deriv ?_
      rw [pow_succ]; ring
    exact hd.deriv

private lemma abs_cos_add_sin_nat_mul_pi_div_two (j : ℕ) :
    |Real.cos ((j : ℝ) * (Real.pi / 2)) + Real.sin ((j : ℝ) * (Real.pi / 2))| = 1 := by
  have hsq : (Real.cos ((j : ℝ) * (Real.pi / 2)) + Real.sin ((j : ℝ) * (Real.pi / 2))) ^ 2 = 1 := by
    have h2 : Real.sin (2 * ((j : ℝ) * (Real.pi / 2))) = 0 := by
      rw [show 2 * ((j : ℝ) * (Real.pi / 2)) = (j : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
    rw [Real.sin_two_mul] at h2
    nlinarith [Real.cos_sq_add_sin_sq ((j : ℝ) * (Real.pi / 2))]
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

private lemma trigSeries_properties {a c : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, 0 ≤ c k)
    (hv : ∀ j : ℕ, ∃ v : ℕ → ℝ, Summable v ∧ ∀ k, a k * c k ^ j ≤ v k) :
    ContDiff ℝ (⊤ : ℕ∞) (trigSeries a c) ∧
      (∀ j : ℕ, Summable fun k ↦ a k * c k ^ j) ∧
      (∀ (j : ℕ) (t : ℝ), |iteratedDeriv j (trigSeries a c) t| ≤ 2 * ∑' k, a k * c k ^ j) ∧
      (∀ j : ℕ, |iteratedDeriv j (trigSeries a c) 0| = ∑' k, a k * c k ^ j) := by
  have hsum : ∀ j : ℕ, Summable fun k ↦ a k * c k ^ j := fun j ↦ by
    obtain ⟨v, hv_sum, hle⟩ := hv j
    exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (ha k) (pow_nonneg (hc k) j)) hle hv_sum
  have hcd_term : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (trigTerm a c k) := fun k ↦ by
    refine contDiff_const.mul ?_
    exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hbd_fderiv : ∀ (j k : ℕ) (t : ℝ), (j : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ j (trigTerm a c k) t‖ ≤ 2 * (a k * c k ^ j) := fun j k t _ ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    change |iteratedDeriv j (fun s : ℝ ↦ a k * (Real.cos (c k * s) + Real.sin (c k * s))) t| ≤ _
    rw [iteratedDeriv_cos_add_sin_mul (a k) (c k) j t, abs_mul,
      abs_of_nonneg (mul_nonneg (ha k) (pow_nonneg (hc k) j))]
    have htrig : |Real.cos (c k * t + (j : ℝ) * (Real.pi / 2)) +
        Real.sin (c k * t + (j : ℝ) * (Real.pi / 2))| ≤ 2 :=
      (abs_add_le _ _).trans (by
        linarith [Real.abs_cos_le_one (x := c k * t + (j : ℝ) * (Real.pi / 2)),
          Real.abs_sin_le_one (x := c k * t + (j : ℝ) * (Real.pi / 2))])
    calc a k * c k ^ j * |Real.cos (c k * t + (j : ℝ) * (Real.pi / 2)) +
            Real.sin (c k * t + (j : ℝ) * (Real.pi / 2))|
        ≤ a k * c k ^ j * 2 := mul_le_mul_of_nonneg_left htrig
          (mul_nonneg (ha k) (pow_nonneg (hc k) j))
      _ = 2 * (a k * c k ^ j) := by ring
  have hv2 : ∀ j : ℕ, (j : ℕ∞) ≤ (⊤ : ℕ∞) → Summable fun k ↦ 2 * (a k * c k ^ j) :=
    fun j _ ↦ (hsum j).mul_left 2
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (trigSeries a c) :=
    contDiff_tsum hcd_term hv2 hbd_fderiv
  have hiter_eq : ∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j (trigSeries a c) t = ∑' k, iteratedDeriv j (trigTerm a c k) t := fun j t ↦ by
    have htsum_fd : Summable fun k ↦ iteratedFDeriv ℝ j (trigTerm a c k) t :=
      Summable.of_norm_bounded (hv2 j le_top) fun k ↦ hbd_fderiv j k t le_top
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ) ℝ (fun _ : Fin j ↦ (1 : ℝ))
      (iteratedFDeriv ℝ j (fun s : ℝ ↦ ∑' k : ℕ, trigTerm a c k s) t) = _
    rw [iteratedFDeriv_tsum_apply hcd_term hv2 hbd_fderiv le_top t]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ) ℝ (fun _ : Fin j ↦ (1 : ℝ))
    change L (∑' k, iteratedFDeriv ℝ j (trigTerm a c k) t) = _
    rw [L.map_tsum htsum_fd]
    rfl
  refine ⟨hcd, hsum, fun j t ↦ ?_, fun j ↦ ?_⟩
  · rw [hiter_eq j t]
    have hnorm_sum : Summable fun k ↦ ‖iteratedDeriv j (trigTerm a c k) t‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          simpa only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbd_fderiv j k t le_top)
        (hv2 j le_top)
    calc |∑' k, iteratedDeriv j (trigTerm a c k) t|
        ≤ ∑' k, ‖iteratedDeriv j (trigTerm a c k) t‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k, 2 * (a k * c k ^ j) :=
          Summable.tsum_le_tsum (fun k ↦ by
            simpa only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbd_fderiv j k t le_top)
            hnorm_sum (hv2 j le_top)
      _ = 2 * ∑' k, a k * c k ^ j := tsum_mul_left
  · rw [hiter_eq j 0]
    let u : ℝ := Real.cos ((j : ℝ) * (Real.pi / 2)) + Real.sin ((j : ℝ) * (Real.pi / 2))
    have hterm0 : ∀ k : ℕ, iteratedDeriv j (trigTerm a c k) 0 = (a k * c k ^ j) * u := fun k ↦ by
      change iteratedDeriv j (fun s ↦ a k * (Real.cos (c k * s) + Real.sin (c k * s))) 0 = _
      rw [iteratedDeriv_cos_add_sin_mul (a k) (c k) j 0, mul_zero, zero_add]
    simp_rw [hterm0]
    rw [tsum_mul_right, abs_mul, abs_cos_add_sin_nat_mul_pi_div_two j, mul_one,
      abs_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg (ha k) (pow_nonneg (hc k) j))]

private lemma trigSlice_properties {d : ℕ} [NeZero d] {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (x₀ : Fin d → ℝ) :
    ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ g (x 0 - x₀ 0)) ∧
      (∀ (α : MultiIndex d) (x : Fin d → ℝ),
        |partialDerivVec ℝ α (fun y ↦ g (y 0 - x₀ 0)) x| ≤
          |iteratedDeriv α.degree g (x 0 - x₀ 0)|) ∧
      (∀ j : ℕ,
        partialDerivVec ℝ (Pi.single 0 j)
          (partialDerivVec ℝ (Pi.single 0 1) (fun y ↦ g (y 0 - x₀ 0))) x₀ =
            iteratedDeriv (j + 1) g 0) := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin d)
  let h : ℝ → ℝ := fun y ↦ g (y - x₀ 0)
  have hh_cd : ContDiff ℝ ∞ h := hg.comp (contDiff_id.sub contDiff_const)
  have hf_eq : (fun x : Fin d → ℝ ↦ g (x 0 - x₀ 0)) = h ∘ L := rfl
  have hf_cd : ContDiff ℝ ∞ (h ∘ L) := hh_cd.comp L.contDiff
  have hcomp : ∀ (m : ℕ) (x : Fin d → ℝ),
      iteratedFDeriv ℝ m (h ∘ L) x =
        (iteratedFDeriv ℝ m h (L x)).compContinuousLinearMap (fun _ ↦ L) := fun m x ↦ by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ (f := h)]
    exact L.iteratedFDerivWithin_comp_right
      (hh_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
      uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ x) le_rfl
  have hpd_formula : ∀ (α : MultiIndex d) (x : Fin d → ℝ),
      partialDerivVec ℝ α (h ∘ L) x =
        (∏ k : Fin α.degree, if α.coordFun k = 0 then (1 : ℝ) else 0) *
          iteratedDeriv α.degree g (x 0 - x₀ 0) := fun α x ↦ by
    rw [partialDerivVec_def, hcomp α.degree x,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul]
    have hL : ∀ k : Fin α.degree, L (Pi.single (α.coordFun k) (1 : ℝ)) =
        if α.coordFun k = 0 then (1 : ℝ) else 0 := fun k ↦ by
      simp [L, Pi.single_apply, eq_comm]
    simp_rw [hL]
    have hid : iteratedDeriv α.degree h (L x) = iteratedDeriv α.degree g (x 0 - x₀ 0) := by
      dsimp only [h]
      rw [iteratedDeriv_comp_sub_const]
      rfl
    rw [hid]
  refine ⟨hf_cd, fun α x ↦ ?_, fun j ↦ ?_⟩
  · rw [hf_eq, hpd_formula α x, abs_mul]
    have hprod_le : |∏ k : Fin α.degree, if α.coordFun k = 0 then (1 : ℝ) else 0| ≤ 1 := by
      rw [Finset.abs_prod]
      calc ∏ k : Fin α.degree, |if α.coordFun k = 0 then (1 : ℝ) else 0|
          ≤ ∏ _k : Fin α.degree, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun k _ ↦ by split_ifs <;> simp)
        _ = 1 := by simp
    exact (mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)).trans_eq (one_mul _)
  · let α₁ : MultiIndex d := Pi.single 0 j
    let α₂ : MultiIndex d := Pi.single 0 1
    let β : MultiIndex d := Pi.single 0 (j + 1)
    have hf_at : ContDiffAt ℝ (α₁.degree + α₂.degree : ℕ) (h ∘ L) x₀ :=
      (hf_cd.contDiffAt).of_le (by norm_cast; exact le_top)
    rw [hf_eq, ← partialDerivVec_add_index α₁ α₂ hf_at]
    have hsum_single : α₁ + α₂ = β := by
      ext i; dsimp only [α₁, α₂, β]; by_cases hi : i = 0 <;> simp [hi]
    have hβdeg : β.degree = j + 1 := MultiIndex.degree_single 0 (j + 1)
    rw [hsum_single, hpd_formula β x₀, sub_self]
    have hcoord0 : ∀ k : Fin β.degree, β.coordFun k = 0 := fun k ↦ by
      by_contra hne
      have hcard := MultiIndex.card_coordFun_eq β (β.coordFun k)
      dsimp only [β] at hcard
      rw [Pi.single_eq_of_ne hne] at hcard
      have hpos : 0 < Fintype.card {m : Fin β.degree // β.coordFun m = β.coordFun k} :=
        Fintype.card_pos_iff.mpr ⟨⟨k, rfl⟩⟩
      exact Nat.lt_irrefl 0 (hcard ▸ hpos)
    have hprod1 : (∏ k : Fin β.degree, if β.coordFun k = 0 then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp [hcoord0 k]
    rw [hprod1, one_mul, hβdeg]

private lemma exists_lt_of_not_isMixedDiffStable {M N : ℕ → ℝ} (hN : ∀ k : ℕ, 0 < N k)
    (hnot : ¬ IsMixedDiffStable M N) (D : ℝ) (hD : 1 ≤ D) (m : ℕ) :
    ∃ k ≥ m, D ^ (k + 1) * N k < M (k + 1) := by
  by_contra! h
  let D₁ : ℝ := max D (1 + ∑ k ∈ Finset.range m, max (M (k + 1) / N k) 0)
  have hD₁_ge_D : D ≤ D₁ := le_max_left _ _
  have hD₁_ge1 : 1 ≤ D₁ := hD.trans hD₁_ge_D
  apply hnot
  refine ⟨D₁, hD₁_ge1, fun k ↦ ?_⟩
  by_cases hk : k < m
  · have hsum_ge : M (k + 1) / N k ≤ ∑ j ∈ Finset.range m, max (M (j + 1) / N j) 0 :=
      (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun j ↦ max (M (j + 1) / N j) 0)
          (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr hk))
    have hle_D₁ : M (k + 1) / N k ≤ D₁ :=
      (hsum_ge.trans (by linarith)).trans (le_max_right _ _)
    have h1 : M (k + 1) ≤ D₁ * N k := (div_le_iff₀ (hN k)).mp hle_D₁
    have hpow : D₁ ≤ D₁ ^ (k + 1) := by
      simpa using pow_le_pow_right₀ hD₁_ge1 (Nat.succ_pos k)
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (hN k).le)
  · have hkm : m ≤ k := Nat.le_of_not_lt hk
    exact (h k hkm).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) hD₁_ge_D _) (hN k).le)

private lemma pow_div_le_mul_of_isProperWeight {M : ℕ → ℝ} (hM : ∀ k : ℕ, 0 < M k)
    (hp : IsProperWeight M) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, r ^ k ≤ C * M k := by
  rw [isProperWeight_iff, tendsto_atTop_atTop] at hp
  rcases hp r with ⟨K, hK⟩
  let K₀ : ℕ := max K 1
  let C : ℝ := 1 + ∑ j ∈ Finset.range K₀, r ^ j / M j
  have hC_ge1 : 1 ≤ C := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range K₀, r ^ j / M j :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hr j) (hM j).le
    linarith
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  by_cases hk : k < K₀
  · have hle : r ^ k / M k ≤ C :=
      (Finset.single_le_sum (f := fun j ↦ r ^ j / M j)
        (fun j _ ↦ div_nonneg (pow_nonneg hr j) (hM j).le)
        (Finset.mem_range.mpr hk)).trans (by dsimp [C]; linarith)
    exact (div_le_iff₀ (hM k)).mp hle
  · have hkK₀ : K₀ ≤ k := Nat.le_of_not_lt hk
    have hkK : K ≤ k := (le_max_left K 1).trans hkK₀
    have hk1 : 1 ≤ k := (le_max_right K 1).trans hkK₀
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hr_le : r ^ k ≤ M k := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ ≤ ((M k) ^ ((k : ℝ)⁻¹)) ^ (k : ℝ) :=
            Real.rpow_le_rpow hr (hK k hkK) (Nat.cast_nonneg k)
        _ = M k := by rw [← Real.rpow_mul (hM k).le, inv_mul_cancel₀ hk0, Real.rpow_one]
    exact hr_le.trans (le_mul_of_one_le_left (hM k).le hC_ge1)

private lemma logConvex_spike_bound {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (j k : ℕ) :
    M (j + 1) / (weightQuot M (j + 1)) ^ (j + 1) * (weightQuot M (j + 1)) ^ k ≤ M k := by
  have hq_pos : 0 < weightQuot M (j + 1) := hM.weightQuot_pos (j + 1)
  by_cases hk : k ≤ j + 1
  · have hdiv := hM.div_eq_prod_weightQuot hk
    have hprod : M (j + 1) / M k ≤ (weightQuot M (j + 1)) ^ (j + 1 - k) := by
      rw [hdiv]
      calc ∏ i ∈ Finset.Icc (k + 1) (j + 1), weightQuot M i
          ≤ ∏ _i ∈ Finset.Icc (k + 1) (j + 1), weightQuot M (j + 1) :=
            Finset.prod_le_prod₀ (fun i _ ↦ (hM.weightQuot_pos i).le) fun i hi ↦
              hM.weightQuot_mono (by have := (Finset.mem_Icc.mp hi).1; omega)
                (Finset.mem_Icc.mp hi).2
        _ = (weightQuot M (j + 1)) ^ (j + 1 - k) := by
            rw [Finset.prod_const, Nat.card_Icc, show j + 1 + 1 - (k + 1) = j + 1 - k by omega]
    have hM_le : M (j + 1) ≤ (weightQuot M (j + 1)) ^ (j + 1 - k) * M k :=
      (div_le_iff₀ (hM.pos k)).mp hprod
    have hpow_eq : (weightQuot M (j + 1)) ^ (j + 1) =
        (weightQuot M (j + 1)) ^ (j + 1 - k) * (weightQuot M (j + 1)) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hpow_eq, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (pow_pos hq_pos _) (pow_pos hq_pos _))]
    calc M (j + 1) * (weightQuot M (j + 1)) ^ k
        ≤ ((weightQuot M (j + 1)) ^ (j + 1 - k) * M k) * (weightQuot M (j + 1)) ^ k :=
          mul_le_mul_of_nonneg_right hM_le (pow_nonneg hq_pos.le k)
      _ = M k * ((weightQuot M (j + 1)) ^ (j + 1 - k) * (weightQuot M (j + 1)) ^ k) := by ring
  · have hkj : j + 1 ≤ k := Nat.le_of_not_ge hk
    have hdiv := hM.div_eq_prod_weightQuot hkj
    have hprod : (weightQuot M (j + 1)) ^ (k - (j + 1)) ≤ M k / M (j + 1) := by
      rw [hdiv]
      calc (weightQuot M (j + 1)) ^ (k - (j + 1))
          = ∏ _i ∈ Finset.Icc (j + 2) k, weightQuot M (j + 1) := by
            rw [Finset.prod_const, Nat.card_Icc, show k + 1 - (j + 2) = k - (j + 1) by omega]
        _ ≤ ∏ i ∈ Finset.Icc (j + 2) k, weightQuot M i :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hq_pos.le) fun i hi ↦
              hM.weightQuot_mono (Nat.succ_pos j)
                (by have := (Finset.mem_Icc.mp hi).1; omega)
    have hM_ge : M (j + 1) * (weightQuot M (j + 1)) ^ (k - (j + 1)) ≤ M k := by
      rw [mul_comm]; exact (le_div_iff₀ (hM.pos (j + 1))).mp hprod
    have hpow_eq : (weightQuot M (j + 1)) ^ k =
        (weightQuot M (j + 1)) ^ (j + 1) * (weightQuot M (j + 1)) ^ (k - (j + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hkj]
    rw [hpow_eq, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hq_pos.ne')]
    exact hM_ge

private lemma roumieu_spike_term_bound {M : ℕ → ℝ} (hM : IsLogConvexWeight M) (j k : ℕ) :
    (if k = 0 then (0 : ℝ) else M k / (2 * weightQuot M k) ^ k) *
        (if k = 0 then (1 : ℝ) else 2 * weightQuot M k) ^ j ≤
      (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ j * M j) := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hM.pos j).le)
  · simp only [hk, ↓reduceIte]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
      ⟨k - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)).symm⟩
    have hq_pos : 0 < weightQuot M (m + 1) := hM.weightQuot_pos (m + 1)
    have hspike := logConvex_spike_bound hM m j
    rw [mul_pow, mul_pow, div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos (pow_pos (by norm_num) (m + 1)) (pow_pos hq_pos (m + 1)))]
    have hlhs : M (m + 1) * ((2 : ℝ) ^ j * (weightQuot M (m + 1)) ^ j) =
        ((M (m + 1) / (weightQuot M (m + 1)) ^ (m + 1) * (weightQuot M (m + 1)) ^ j) *
          (2 : ℝ) ^ j) * (weightQuot M (m + 1)) ^ (m + 1) := by
      field_simp [pow_ne_zero _ hq_pos.ne']
    have hrhs : (1 / 2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ j * M j) *
          ((2 : ℝ) ^ (m + 1) * (weightQuot M (m + 1)) ^ (m + 1)) =
        (M j * (2 : ℝ) ^ j) * (weightQuot M (m + 1)) ^ (m + 1) := by
      have h2m : (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ j * M j) *
            ((2 : ℝ) ^ (m + 1) * (weightQuot M (m + 1)) ^ (m + 1))
          = ((1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) * (M j * (2 : ℝ) ^ j) *
              (weightQuot M (m + 1)) ^ (m + 1) := by ring
        _ = (M j * (2 : ℝ) ^ j) * (weightQuot M (m + 1)) ^ (m + 1) := by rw [h2m, one_mul]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hspike (by positivity)) (pow_nonneg hq_pos.le _)

private lemma roumieu_test_function_exists {d : ℕ} [NeZero d] {M : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (U : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) :
    ∃ f : (Fin d → ℝ) → ℝ, IsRoumieuOn M U f ∧
      ∀ j : ℕ, M (j + 1) ≤ |partialDerivVec ℝ (Pi.single 0 j)
        (partialDerivVec ℝ (Pi.single 0 1) f) x₀| := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else M k / (2 * weightQuot M k) ^ k
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 2 * weightQuot M k
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp only [a]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hM.pos k).le
        (pow_nonneg (mul_nonneg (by norm_num) (hM.weightQuot_pos k).le) k)
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by
    dsimp only [c]; split_ifs
    · exact zero_le_one
    · exact mul_nonneg (by norm_num) (hM.weightQuot_pos k).le
  have hbound : ∀ (j k : ℕ), a k * c k ^ j ≤ (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ j * M j) :=
    fun j k ↦ roumieu_spike_term_bound hM j k
  have hv : ∀ j : ℕ, ∃ v : ℕ → ℝ, Summable v ∧ ∀ k, a k * c k ^ j ≤ v k := fun j ↦
    ⟨fun k ↦ (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ j * M j),
      summable_geometric_two.mul_right ((2 : ℝ) ^ j * M j), fun k ↦ hbound j k⟩
  obtain ⟨hg_cd, hsum, hg_ub, hg_lb⟩ := trigSeries_properties ha_nn hc_nn hv
  obtain ⟨hf_cd, hf_ub, hf_eq⟩ := trigSlice_properties hg_cd x₀
  refine ⟨fun x ↦ trigSeries a c (x 0 - x₀ 0), ?_, fun j ↦ ?_⟩
  · refine ⟨hf_cd.contDiffOn, fun K _ _ ↦ ⟨4, 2, by norm_num, by norm_num, fun α x _ ↦ ?_⟩⟩
    have hgeom : ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ α.degree * M α.degree) =
        2 * ((2 : ℝ) ^ α.degree * M α.degree) := by
      rw [tsum_mul_right, tsum_geometric_two]
    have hsum_le : ∑' k, a k * c k ^ α.degree ≤ 2 * ((2 : ℝ) ^ α.degree * M α.degree) := by
      rw [← hgeom]
      exact Summable.tsum_le_tsum (hbound α.degree) (hsum α.degree)
        (summable_geometric_two.mul_right _)
    calc |partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ trigSeries a c (y 0 - x₀ 0)) x|
        ≤ |iteratedDeriv α.degree (trigSeries a c) (x 0 - x₀ 0)| := hf_ub α x
      _ ≤ 2 * ∑' k, a k * c k ^ α.degree := hg_ub α.degree (x 0 - x₀ 0)
      _ ≤ 2 * (2 * ((2 : ℝ) ^ α.degree * M α.degree)) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = 4 * (2 : ℝ) ^ α.degree * M α.degree := by ring
  · rw [hf_eq j, hg_lb (j + 1)]
    have hterm : a (j + 1) * c (j + 1) ^ (j + 1) = M (j + 1) := by
      have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have hq_pos : 0 < weightQuot M (j + 1) := hM.weightQuot_pos (j + 1)
      simp only [a, c, hne, ↓reduceIte]
      exact div_mul_cancel₀ _ (pow_ne_zero _ (mul_pos (by norm_num) hq_pos).ne')
    rw [← hterm]
    exact Summable.le_tsum (hsum (j + 1)) (j + 1) fun k _ ↦
      mul_nonneg (ha_nn k) (pow_nonneg (hc_nn k) _)

private lemma beurling_spike_matrix_witness {d : ℕ} [NeZero d] {ℳ : ℝ → ℕ → ℝ}
    (hlc : ∀ l > (0 : ℝ), IsLogConvexWeight (ℳ l))
    (hp : ∀ l > (0 : ℝ), IsProperWeight (ℳ l))
    (hmono : ∀ {l₁ l₂ : ℝ}, 0 < l₁ → l₁ ≤ l₂ → ∀ k : ℕ, ℳ l₁ k ≤ ℳ l₂ k)
    (U : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (j : ℕ → ℕ) :
    ∃ f : (Fin d → ℝ) → ℝ, IsMatrixBeurlingOn ℳ U f ∧
      ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
          (ℳ ((n + 1 : ℝ)⁻¹) (j n + 1) / (((n + 1 : ℕ) : ℝ)) ^ (j n + 1)) ≤
        |partialDerivVec ℝ (Pi.single 0 (j n))
          (partialDerivVec ℝ (Pi.single 0 1) f) x₀| := by
  let seq : ℕ → ℕ → ℝ := fun n ↦ ℳ ((n + 1 : ℝ)⁻¹)
  have hseq_lc : ∀ n : ℕ, IsLogConvexWeight (seq n) := fun n ↦ hlc _ (by positivity)
  let b : ℕ → ℝ := fun n ↦ weightQuot (seq n) (j n + 1) / ((n + 1 : ℕ) : ℝ)
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) *
    (seq n (j n + 1) / (weightQuot (seq n) (j n + 1)) ^ (j n + 1))
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦
    mul_nonneg (by positivity)
      (div_nonneg ((hseq_lc n).pos _).le (pow_nonneg ((hseq_lc n).weightQuot_pos _).le _))
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦
    div_nonneg ((hseq_lc n).weightQuot_pos _).le (Nat.cast_nonneg _)
  have hterm_le_seq : ∀ n k : ℕ,
      a n * b n ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) * (((n + 1 : ℝ)⁻¹) ^ k * seq n k) := fun n k ↦ by
    have hn_pos' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hspike := logConvex_spike_bound (hseq_lc n) (j n) k
    have ha_eq : a n * b n ^ k = (1 / 2 : ℝ) ^ (n + 1) *
        ((seq n (j n + 1) / (weightQuot (seq n) (j n + 1)) ^ (j n + 1) *
          (weightQuot (seq n) (j n + 1)) ^ k) * ((n + 1 : ℝ)⁻¹) ^ k) := by
      have hb : b n ^ k = (weightQuot (seq n) (j n + 1)) ^ k * ((n + 1 : ℝ)⁻¹) ^ k := by
        dsimp only [b]; rw [div_eq_mul_inv, mul_pow]; push_cast; rfl
      dsimp only [a]; rw [hb]; ring
    rw [ha_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right hspike
      (pow_nonneg (inv_nonneg.mpr hn_pos'.le) k)).trans_eq (mul_comm _ _)
  have hterm_le1 : ∀ n k : ℕ, a n * b n ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) * ℳ 1 k := fun n k ↦ by
    refine (hterm_le_seq n k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hinv_le1 : ((n + 1 : ℝ)⁻¹) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))
    have hmono1 : seq n k ≤ ℳ 1 k :=
      hmono (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)) k
    calc ((n + 1 : ℝ)⁻¹) ^ k * seq n k ≤ 1 * seq n k :=
          mul_le_mul_of_nonneg_right hinv_le1 ((hseq_lc n).pos k).le
      _ = seq n k := one_mul _
      _ ≤ ℳ 1 k := hmono1
  have hv : ∀ k : ℕ, ∃ v : ℕ → ℝ, Summable v ∧ ∀ n, a n * b n ^ k ≤ v n := fun k ↦
    ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * ℳ 1 k,
      (summable_geometric_two.comp_injective (add_left_injective 1)).mul_right (ℳ 1 k),
      fun n ↦ hterm_le1 n k⟩
  obtain ⟨hg_cd, hsum, hg_ub, hg_lb⟩ := trigSeries_properties ha_nn hb_nn hv
  obtain ⟨hf_cd, hf_ub, hf_eq⟩ := trigSlice_properties hg_cd x₀
  refine ⟨fun x ↦ trigSeries a b (x 0 - x₀ 0), ?_, fun n ↦ ?_⟩
  · refine ⟨hf_cd.contDiffOn, fun K _ _ l hl h hh ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / h) (1 / l))
    have hC_ex : ∀ n ∈ Finset.range N, ∃ C > (0 : ℝ), ∀ k : ℕ, (b n / h) ^ k ≤ C * ℳ l k :=
      fun n _ ↦ pow_div_le_mul_of_isProperWeight (hlc l hl).pos (hp l hl)
        (div_nonneg (hb_nn n) hh.le)
    choose C_head hC_head_pos hC_head using hC_ex
    let coeff : ℕ → ℝ := fun n ↦ if hn : n ∈ Finset.range N then a n * C_head n hn else 0
    let C₀ : ℝ := 2 + 2 * ∑ n ∈ Finset.range N, coeff n
    have hC₀_pos : 0 < C₀ := by
      have hnn : 0 ≤ ∑ n ∈ Finset.range N, coeff n :=
        Finset.sum_nonneg fun n _ ↦ by
          by_cases hn : n ∈ Finset.range N
          · simp only [coeff, hn, ↓reduceDIte]
            exact mul_nonneg (ha_nn n) (hC_head_pos n hn).le
          · simp only [coeff, hn, ↓reduceDIte, le_rfl]
      linarith
    refine ⟨C₀, hC₀_pos, hh, fun α x _ ↦ ?_⟩
    let k := α.degree
    have hterm_all : ∀ n : ℕ,
        a n * b n ^ k ≤ (coeff n + (1 / 2 : ℝ) ^ (n + 1)) * (h ^ k * ℳ l k) := fun n ↦ by
      by_cases hn : n ∈ Finset.range N
      · have hcoeff : coeff n = a n * C_head n hn := by simp only [coeff, hn, ↓reduceDIte]
        rw [hcoeff]
        have hbn : a n * b n ^ k ≤ (a n * C_head n hn) * (h ^ k * ℳ l k) := by
          have h1 := mul_le_mul_of_nonneg_left (hC_head n hn k) (ha_nn n)
          rw [div_pow] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hh.le k)
          have hlhs_eq : a n * (b n ^ k / h ^ k) * h ^ k = a n * b n ^ k := by
            rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')]
          have hrhs_eq : a n * (C_head n hn * ℳ l k) * h ^ k =
              (a n * C_head n hn) * (h ^ k * ℳ l k) := by ring
          linarith
        have hnn_extra : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (h ^ k * ℳ l k) :=
          mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hh.le k) ((hlc l hl).pos k).le)
        linarith
      · have hcoeff : coeff n = 0 := by simp only [coeff, hn, ↓reduceDIte]
        rw [hcoeff, zero_add]
        have hgeN : N ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
        have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hinv_h : (n + 1 : ℝ)⁻¹ ≤ h := by
          have hn1 : 1 / h < (n + 1 : ℝ) := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hgeN
            linarith [le_max_left (1 / h) (1 / l)]
          rw [inv_eq_one_div, div_le_iff₀ hn_pos]
          have h1 := (div_lt_iff₀ hh).mp hn1
          linarith
        have hinv_l : (n + 1 : ℝ)⁻¹ ≤ l := by
          have hn1 : 1 / l < (n + 1 : ℝ) := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hgeN
            linarith [le_max_right (1 / h) (1 / l)]
          rw [inv_eq_one_div, div_le_iff₀ hn_pos]
          have h1 := (div_lt_iff₀ hl).mp hn1
          linarith
        refine (hterm_le_seq n k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hinv_h k)
          (hmono (by positivity) hinv_l k) ((hseq_lc n).pos k).le (pow_nonneg hh.le k)
    have hhead_sum : Summable coeff :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
        simp only [coeff, hn, ↓reduceDIte]
    have hgeom_sum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
      summable_geometric_two.comp_injective (add_left_injective 1)
    have hv_sum : Summable fun n : ℕ ↦
        (coeff n + (1 / 2 : ℝ) ^ (n + 1)) * (h ^ k * ℳ l k) :=
      (hhead_sum.add hgeom_sum).mul_right _
    have htsum_geom : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      have hshift : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) =
          fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by rw [pow_succ']
      rw [hshift, tsum_mul_left, tsum_geometric_two]; norm_num
    have htsum_head : ∑' n, coeff n = ∑ n ∈ Finset.range N, coeff n :=
      tsum_eq_sum fun n hn ↦ by simp only [coeff, hn, ↓reduceDIte]
    have htsum_bound : ∑' n, a n * b n ^ k ≤
        ((∑ n ∈ Finset.range N, coeff n) + 1) * (h ^ k * ℳ l k) := by
      calc ∑' n, a n * b n ^ k
          ≤ ∑' n, (coeff n + (1 / 2 : ℝ) ^ (n + 1)) * (h ^ k * ℳ l k) :=
            Summable.tsum_le_tsum hterm_all (hsum k) hv_sum
        _ = ((∑' n, coeff n) + (∑' n, (1 / 2 : ℝ) ^ (n + 1))) * (h ^ k * ℳ l k) := by
            rw [tsum_mul_right, hhead_sum.tsum_add hgeom_sum]
        _ = ((∑ n ∈ Finset.range N, coeff n) + 1) * (h ^ k * ℳ l k) := by
            rw [htsum_head, htsum_geom]
    calc |partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ trigSeries a b (y 0 - x₀ 0)) x|
        ≤ |iteratedDeriv k (trigSeries a b) (x 0 - x₀ 0)| := hf_ub α x
      _ ≤ 2 * ∑' n, a n * b n ^ k := hg_ub k (x 0 - x₀ 0)
      _ ≤ 2 * (((∑ n ∈ Finset.range N, coeff n) + 1) * (h ^ k * ℳ l k)) :=
          mul_le_mul_of_nonneg_left htsum_bound (by norm_num)
      _ = C₀ * h ^ k * ℳ l k := by dsimp only [C₀]; ring
  · rw [hf_eq (j n), hg_lb (j n + 1)]
    have hq_pos : 0 < weightQuot (seq n) (j n + 1) := (hseq_lc n).weightQuot_pos (j n + 1)
    have hcancel : a n * b n ^ (j n + 1) =
        (1 / 2 : ℝ) ^ (n + 1) * (seq n (j n + 1) / (((n + 1 : ℕ) : ℝ)) ^ (j n + 1)) := by
      have hb : b n ^ (j n + 1) =
          (weightQuot (seq n) (j n + 1)) ^ (j n + 1) / (((n + 1 : ℕ) : ℝ)) ^ (j n + 1) := by
        dsimp only [b]; rw [div_pow]
      dsimp only [a]; rw [hb, mul_assoc, div_mul_div_cancel₀ (pow_ne_zero _ hq_pos.ne')]
    rw [← hcancel]
    exact Summable.le_tsum (hsum (j n + 1)) n fun k _ ↦
      mul_nonneg (ha_nn k) (pow_nonneg (hb_nn k) _)

private lemma beurling_spike_lower_step {N₁ : ℕ} {j : ℕ} (hj_ge : N₁ ≤ j)
    {M_hi M_lo : ℝ} (hM_lo : 0 < M_lo)
    (hgt : (4 * ((N₁ + 1 : ℝ) ^ 2)) ^ (j + 1) * M_lo < M_hi) :
    2 * ((N₁ + 1 : ℝ)) * M_lo ≤
      (1 / 2 : ℝ) ^ (N₁ + 1) * (M_hi / (((N₁ + 1 : ℕ) : ℝ)) ^ (j + 1)) := by
  have hn_pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₁)
  have hdiv_gt : (4 * ((N₁ + 1 : ℝ))) ^ (j + 1) * M_lo ≤
      M_hi / (((N₁ + 1 : ℕ) : ℝ)) ^ (j + 1) := by
    rw [le_div_iff₀ (pow_pos hn_pos _)]
    calc (4 * ((N₁ + 1 : ℝ))) ^ (j + 1) * M_lo * (((N₁ + 1 : ℕ) : ℝ)) ^ (j + 1)
        = ((4 * ((N₁ + 1 : ℝ))) ^ (j + 1) * (((N₁ + 1 : ℕ) : ℝ)) ^ (j + 1)) * M_lo := by ring
      _ = ((4 * ((N₁ + 1 : ℝ))) * (((N₁ + 1 : ℕ) : ℝ))) ^ (j + 1) * M_lo := by rw [← mul_pow]
      _ = (4 * ((N₁ + 1 : ℝ) ^ 2)) ^ (j + 1) * M_lo := by
            congr 1; push_cast; ring
      _ ≤ M_hi := hgt.le
  have h1pow : 1 ≤ (1 / 2 : ℝ) ^ (N₁ + 1) * (2 : ℝ) ^ (j + 1) := by
    have h1 : (2 : ℝ) ^ (N₁ + 1) ≤ (2 : ℝ) ^ (j + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj_ge)
    have h2 : (1 / 2 : ℝ) ^ (N₁ + 1) * (2 : ℝ) ^ (N₁ + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 : ℝ) = (1 / 2 : ℝ) ^ (N₁ + 1) * (2 : ℝ) ^ (N₁ + 1) := h2.symm
      _ ≤ (1 / 2 : ℝ) ^ (N₁ + 1) * (2 : ℝ) ^ (j + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2pow : 2 ≤ (2 : ℝ) ^ (j + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos j)
  have hnpow : (N₁ + 1 : ℝ) ≤ (N₁ + 1 : ℝ) ^ (j + 1) := by
    simpa using pow_le_pow_right₀
      (by exact_mod_cast Nat.succ_pos N₁ : (1 : ℝ) ≤ (N₁ + 1 : ℝ)) (Nat.succ_pos j)
  have h4eq : (4 * ((N₁ + 1 : ℝ))) ^ (j + 1) =
      (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) * ((N₁ + 1 : ℝ) ^ (j + 1)) := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, mul_pow, mul_pow]
  calc 2 * ((N₁ + 1 : ℝ)) * M_lo
      = (1 * 2 * (N₁ + 1 : ℝ)) * M_lo := by ring
    _ ≤ (((1 / 2 : ℝ) ^ (N₁ + 1) * (2 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ (j + 1) *
          ((N₁ + 1 : ℝ) ^ (j + 1))) * M_lo := by
        refine mul_le_mul_of_nonneg_right ?_ hM_lo.le
        exact mul_le_mul (mul_le_mul h1pow h2pow (by positivity) (by positivity))
          hnpow (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ (N₁ + 1) * ((4 * ((N₁ + 1 : ℝ))) ^ (j + 1) * M_lo) := by
        rw [h4eq]; ring
    _ ≤ (1 / 2 : ℝ) ^ (N₁ + 1) * (M_hi / (((N₁ + 1 : ℕ) : ℝ)) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left hdiv_gt (by positivity)

end TrigCounterexample

/-! ### Full characterizations of derivation closedness -/

section Characterizations

/-- For any positive log-convex weight sequence `M` (`IsLogConvexWeight M`), Roumieu derivation
closedness on a nonempty open set `U ⊆ Fin d → ℝ` (`d ≥ 1`) implies `(dc)`. -/
theorem isDiffStable_of_isRoumieuDiffClosed {d : ℕ} [NeZero d] {M : ℕ → ℝ}
    (hM : IsLogConvexWeight M) {U : Set (Fin d → ℝ)} (hUne : U.Nonempty)
    (hrc : IsRoumieuDiffClosed M U) : IsDiffStable M := by
  rcases hUne with ⟨x₀, hx₀⟩
  obtain ⟨f, hf_roum, hlb⟩ := roumieu_test_function_exists hM U x₀
  have hderiv := hrc f hf_roum 0
  obtain ⟨A, h, hA, hh, hbd⟩ := hderiv.2 {x₀} (Set.singleton_subset_iff.mpr hx₀) isCompact_singleton
  let D : ℝ := max (max A h) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hA_le : A ≤ D := (le_max_left A h).trans (le_max_left _ _)
  have hh_le : h ≤ D := (le_max_right A h).trans (le_max_left _ _)
  refine ⟨D, hD1, fun j ↦ ?_⟩
  have h1 := hbd (Pi.single 0 j) x₀ (Set.mem_singleton x₀)
  rw [MultiIndex.degree_single] at h1
  have h2 := (hlb j).trans h1
  have hMj_nn : 0 ≤ M j := (hM.pos j).le
  calc M (j + 1) ≤ A * h ^ j * M j := h2
    _ ≤ D * D ^ j * M j := by
        have hpow : h ^ j ≤ D ^ j := pow_le_pow_left₀ hh.le hh_le j
        have hpow0 : 0 ≤ h ^ j := pow_nonneg hh.le j
        gcongr
    _ = D ^ (j + 1) * M j := by rw [pow_succ]; ring

/-- Characterization of Roumieu derivation closedness on nonempty open `U ⊆ Fin d → ℝ` (`d ≥ 1`):
`IsRoumieuDiffClosed M U ↔ IsDiffStable M` for any `IsLogConvexWeight M`. -/
theorem isRoumieuDiffClosed_iff_isDiffStable {d : ℕ} [NeZero d] {M : ℕ → ℝ}
    (hM : IsLogConvexWeight M) {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    IsRoumieuDiffClosed M U ↔ IsDiffStable M :=
  ⟨isDiffStable_of_isRoumieuDiffClosed hM hUne, isRoumieuDiffClosed_of_isDiffStable hU⟩

/-- Characterization of weight-matrix Roumieu derivation closedness on nonempty open
`U ⊆ Fin d → ℝ` (`d ≥ 1`) for a weight matrix of log-convex sequences. -/
theorem isMatrixRoumieuDiffClosed_iff_isMatrixRoumieuDiffStable {d : ℕ} [NeZero d]
    {ℳ : ℝ → ℕ → ℝ} (hlc : ∀ l > (0 : ℝ), IsLogConvexWeight (ℳ l))
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    IsMatrixRoumieuDiffClosed ℳ U ↔ IsMatrixRoumieuDiffStable ℳ := by
  refine ⟨fun hrc l₁ hl₁ ↦ ?_, isMatrixRoumieuDiffClosed_of_isMatrixRoumieuDiffStable hU⟩
  rcases hUne with ⟨x₀, hx₀⟩
  obtain ⟨f, hf_roum, hlb⟩ := roumieu_test_function_exists (hlc l₁ hl₁) U x₀
  have hf_mat : IsMatrixRoumieuOn ℳ U f := by
    refine ⟨hf_roum.1, fun K hKU hKc ↦ ?_⟩
    obtain ⟨C, h, hb⟩ := hf_roum.2 K hKU hKc
    exact ⟨l₁, hl₁, C, h, hb⟩
  have hderiv := hrc f hf_mat 0
  obtain ⟨l₂, hl₂, A, h, hA, hh, hbd⟩ :=
    hderiv.2 {x₀} (Set.singleton_subset_iff.mpr hx₀) isCompact_singleton
  let D : ℝ := max (max A h) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hA_le : A ≤ D := (le_max_left A h).trans (le_max_left _ _)
  have hh_le : h ≤ D := (le_max_right A h).trans (le_max_left _ _)
  refine ⟨l₂, hl₂, D, hD1, fun j ↦ ?_⟩
  have h1 := hbd (Pi.single 0 j) x₀ (Set.mem_singleton x₀)
  rw [MultiIndex.degree_single] at h1
  have h2 := (hlb j).trans h1
  have hMj_nn : 0 ≤ ℳ l₂ j := ((hlc l₂ hl₂).pos j).le
  calc ℳ l₁ (j + 1) ≤ A * h ^ j * ℳ l₂ j := h2
    _ ≤ D * D ^ j * ℳ l₂ j := by
        have hpow : h ^ j ≤ D ^ j := pow_le_pow_left₀ hh.le hh_le j
        have hpow0 : 0 ≤ h ^ j := pow_nonneg hh.le j
        gcongr
    _ = D ^ (j + 1) * ℳ l₂ j := by rw [pow_succ]; ring

/-- Characterization of weight-matrix Beurling derivation closedness on nonempty open
`U ⊆ Fin d → ℝ` (`d ≥ 1`) for a monotone weight matrix of proper log-convex sequences. -/
theorem isMatrixBeurlingDiffClosed_iff_isMatrixBeurlingDiffStable {d : ℕ} [NeZero d]
    {ℳ : ℝ → ℕ → ℝ} (hlc : ∀ l > (0 : ℝ), IsLogConvexWeight (ℳ l))
    (hp : ∀ l > (0 : ℝ), IsProperWeight (ℳ l))
    (hmono : ∀ {l₁ l₂ : ℝ}, 0 < l₁ → l₁ ≤ l₂ → ∀ k : ℕ, ℳ l₁ k ≤ ℳ l₂ k)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    IsMatrixBeurlingDiffClosed ℳ U ↔ IsMatrixBeurlingDiffStable ℳ := by
  refine ⟨fun hbc l₂ hl₂ ↦ ?_, isMatrixBeurlingDiffClosed_of_isMatrixBeurlingDiffStable hU⟩
  by_contra hnot
  rcases hUne with ⟨x₀, hx₀⟩
  have hex : ∀ n : ℕ, ∃ j ≥ n,
      (4 * ((n + 1 : ℝ) ^ 2)) ^ (j + 1) * ℳ l₂ j < ℳ ((n + 1 : ℝ)⁻¹) (j + 1) := fun n ↦
    exists_lt_of_not_isMixedDiffStable (hlc l₂ hl₂).pos
      (fun hmix ↦ hnot ⟨((n + 1 : ℝ)⁻¹), by positivity, hmix⟩)
      (4 * ((n + 1 : ℝ) ^ 2))
      (by have : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith) n
  choose j hj_ge hj_gt using hex
  obtain ⟨f, hf_beur, hlb⟩ := beurling_spike_matrix_witness hlc hp hmono U x₀ j
  have hderiv := hbc f hf_beur 0
  obtain ⟨C₁, _, _, hbd₁⟩ :=
    hderiv.2 {x₀} (Set.singleton_subset_iff.mpr hx₀) isCompact_singleton l₂ hl₂ 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt C₁
  have hstep1 := hbd₁ (Pi.single 0 (j N₁)) x₀ (Set.mem_singleton x₀)
  rw [MultiIndex.degree_single, one_pow, mul_one] at hstep1
  have hcontra : 2 * ((N₁ + 1 : ℝ)) * ℳ l₂ (j N₁) ≤ C₁ * ℳ l₂ (j N₁) :=
    ((beurling_spike_lower_step (hj_ge N₁) ((hlc l₂ hl₂).pos (j N₁)) (hj_gt N₁)).trans
      (hlb N₁)).trans hstep1
  have hcontra' : 2 * ((N₁ + 1 : ℝ)) ≤ C₁ :=
    le_of_mul_le_mul_right hcontra ((hlc l₂ hl₂).pos (j N₁))
  linarith

/-- For any positive, log-convex, proper weight sequence `M`, Beurling derivation closedness on
a nonempty open set `U ⊆ Fin d → ℝ` (`d ≥ 1`) implies `(dc)`. -/
theorem isDiffStable_of_isBeurlingDiffClosed {d : ℕ} [NeZero d] {M : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hp : IsProperWeight M) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hUne : U.Nonempty) (hbc : IsBeurlingDiffClosed M U) : IsDiffStable M := by
  let ℳ : ℝ → ℕ → ℝ := fun _ ↦ M
  have hmat_bc : IsMatrixBeurlingDiffClosed ℳ U := by
    intro f hf i
    have hf' : IsBeurlingOn M U f := ⟨hf.1, fun K hKU hKc h hh ↦ hf.2 K hKU hKc 1 zero_lt_one h hh⟩
    have hd := hbc f hf' i
    exact ⟨hd.1, fun K hKU hKc _ _ h hh ↦ hd.2 K hKU hKc h hh⟩
  obtain ⟨l₁, _, hmix⟩ :=
    (isMatrixBeurlingDiffClosed_iff_isMatrixBeurlingDiffStable
      (fun _ _ ↦ hM) (fun _ _ ↦ hp) (fun _ _ _ ↦ le_rfl) hU hUne).mp hmat_bc 1 zero_lt_one
  exact (isMixedDiffStable_self_iff M).mp hmix

/-- Characterization of Beurling derivation closedness on nonempty open `U ⊆ Fin d → ℝ` (`d ≥ 1`):
`IsBeurlingDiffClosed M U ↔ IsDiffStable M` for any proper log-convex weight `M`. -/
theorem isBeurlingDiffClosed_iff_isDiffStable {d : ℕ} [NeZero d] {M : ℕ → ℝ}
    (hM : IsLogConvexWeight M) (hp : IsProperWeight M) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hUne : U.Nonempty) :
    IsBeurlingDiffClosed M U ↔ IsDiffStable M :=
  ⟨isDiffStable_of_isBeurlingDiffClosed hM hp hU hUne, isBeurlingDiffClosed_of_isDiffStable hU⟩

end Characterizations

end

end Ultradifferentiable
