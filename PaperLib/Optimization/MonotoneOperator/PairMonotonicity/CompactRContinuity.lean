module

public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.RContinuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactness.Compact

/-!
# Compact $R$-Continuity, Explicit Continuity Moduli, and Tikhonov Norm Bounds

This module extends `PaperLib.Optimization.MonotoneOperator.PairMonotonicity.RContinuity` with:

1. **Explicit-modulus and polynomial $R$-continuity**:
   `PaperLib.MonotoneOperator.IsRContinuousAtWith`,
   `PaperLib.MonotoneOperator.IsGloballyRContinuousAtWith`,
   `PaperLib.MonotoneOperator.IsRLipschitzAt`, and `PaperLib.MonotoneOperator.IsRHolderAt`,
   together with `Metric.infDist` pointwise bounds.
2. **Compact $R$-continuity**: `PaperLib.MonotoneOperator.IsCompactlyRContinuousAt`,
   `PaperLib.MonotoneOperator.IsCompactlyRLipschitzAt`, and
   `PaperLib.MonotoneOperator.IsCompactlyRHolderAt`, including open-ball equivalence
   (`PaperLib.MonotoneOperator.isCompactlyRContinuousAt_iff_ball`) and implications from
   $R$-continuity.
3. **Local compactness and sequential closed-graph characterizations**:
   - Local compactness around `0` upgrades compact $R$-continuity at `0` to $R$-continuity at `0`
     (via
  `PaperLib.MonotoneOperator.isRContinuousAt_zero_of_isCompactlyRContinuousAt_of_locallyCompact`).
   - Compact $R$-continuity at `0` together with closedness of `A 0` is equivalent to
     `IsSeqClosedGraphAt A 0` (via
  `PaperLib.MonotoneOperator.isCompactlyRContinuousAt_zero_and_isClosed_iff_isSeqClosedGraphAt`).
4. **Tikhonov minimal-norm bound**: for any set-monotone operator `A` on a real inner product
   space, any `z ∈ zeroSet A`, `ε > 0`, and `-(ε • xstar) ∈ A xstar`, we have `‖xstar‖ ≤ ‖z‖`
   (`PaperLib.MonotoneOperator.norm_le_of_neg_smul_mem_of_mem_zeroSet`), yielding
   `‖xstar‖ ≤ ‖Metric.nearestPointProj (zeroSet A) 0‖` for maximally monotone operators on Hilbert
   spaces.
5. **Nontrivial separation witnesses**: separating compact $R$-continuity from $R$-continuity and
   demonstrating necessity of closedness of `A 0` in the closed-graph equivalence.

## Main declarations

- `PaperLib.MonotoneOperator.IsRContinuousAtWith`,
  `PaperLib.MonotoneOperator.isRContinuousAtWith_def`,
  `PaperLib.MonotoneOperator.isRContinuousAtWith_iff`,
  `PaperLib.MonotoneOperator.IsRContinuousAtWith.isRContinuousAt`,
  `PaperLib.MonotoneOperator.isRContinuousAt_iff_exists_with`,
  `PaperLib.MonotoneOperator.IsRContinuousAtWith.infDist_le`
- `PaperLib.MonotoneOperator.IsGloballyRContinuousAtWith`,
  `PaperLib.MonotoneOperator.isGloballyRContinuousAtWith_def`,
  `PaperLib.MonotoneOperator.isGloballyRContinuousAtWith_iff`,
  `PaperLib.MonotoneOperator.IsGloballyRContinuousAtWith.isGloballyRContinuousAt`,
  `PaperLib.MonotoneOperator.IsGloballyRContinuousAtWith.isRContinuousAtWith`,
  `PaperLib.MonotoneOperator.IsGloballyRContinuousAtWith.infDist_le`
- `PaperLib.MonotoneOperator.IsRLipschitzAt`, `PaperLib.MonotoneOperator.isRLipschitzAt_def`,
  `PaperLib.MonotoneOperator.isRLipschitzAt_iff`,
  `PaperLib.MonotoneOperator.IsRLipschitzAt.isRContinuousAt`,
  `PaperLib.MonotoneOperator.IsRLipschitzAt.isRHolderAt_one`
- `PaperLib.MonotoneOperator.IsRHolderAt`, `PaperLib.MonotoneOperator.isRHolderAt_def`,
  `PaperLib.MonotoneOperator.isRHolderAt_iff`,
  `PaperLib.MonotoneOperator.IsRHolderAt.isRContinuousAt`
- `PaperLib.MonotoneOperator.IsCompactlyRContinuousAt`,
  `PaperLib.MonotoneOperator.isCompactlyRContinuousAt_def`,
  `PaperLib.MonotoneOperator.isCompactlyRContinuousAt_iff`,
  `PaperLib.MonotoneOperator.isCompactlyRContinuousAt_iff_ball`,
  `PaperLib.MonotoneOperator.IsRContinuousAt.isCompactlyRContinuousAt`
- `PaperLib.MonotoneOperator.IsCompactlyRLipschitzAt`,
  `PaperLib.MonotoneOperator.isCompactlyRLipschitzAt_def`,
  `PaperLib.MonotoneOperator.isCompactlyRLipschitzAt_iff`,
  `PaperLib.MonotoneOperator.IsCompactlyRLipschitzAt.isCompactlyRContinuousAt`,
  `PaperLib.MonotoneOperator.IsRLipschitzAt.isCompactlyRLipschitzAt`
- `PaperLib.MonotoneOperator.IsCompactlyRHolderAt`,
  `PaperLib.MonotoneOperator.isCompactlyRHolderAt_def`,
  `PaperLib.MonotoneOperator.isCompactlyRHolderAt_iff`,
  `PaperLib.MonotoneOperator.IsCompactlyRHolderAt.isCompactlyRContinuousAt`,
  `PaperLib.MonotoneOperator.IsRHolderAt.isCompactlyRHolderAt`
- `PaperLib.MonotoneOperator.isRContinuousAt_zero_of_isCompactlyRContinuousAt_of_locallyCompact`
- `PaperLib.MonotoneOperator.isCompactlyRContinuousAt_zero_and_isClosed_iff_isSeqClosedGraphAt`
- `PaperLib.MonotoneOperator.norm_le_of_neg_smul_mem_of_mem_zeroSet`,
  `PaperLib.MonotoneOperator.norm_le_norm_nearestPointProj_of_neg_smul_mem`
- `PaperLib.MonotoneOperator.exists_isCompactlyRContinuousAt_and_not_isRContinuousAt`,
  `PaperLib.MonotoneOperator.exists_isCompactlyRContinuousAt_and_not_isClosed_apply`

## References

* Ba Khiet Le, Boris S. Mordukhovich, Michel A. Thera, *Inexact Proximal Point and Tseng
  Algorithms with Nonsummable Errors to Solve Monotone Inclusions*, arXiv:2606.01536 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open _root_.MonotoneOperator
open scoped InnerProductSpace

namespace PaperLib.MonotoneOperator

section ExplicitModulus

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- `A : E → Set F` is *$R$-continuous at `x₀` with radius `σ > 0` and modulus `ρ`* if
`x₀ ∈ effectiveDomain A`, `ρ` is nondecreasing on `[0, ∞)` with `ρ 0 = 0` and
`lim_{r → 0⁺} ρ r = 0`, and `∀ x ∈ closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖`.
-/
@[expose] def IsRContinuousAtWith (A : E → Set F) (x₀ : E) (σ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  x₀ ∈ effectiveDomain A ∧ 0 < σ ∧ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
    Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
    ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsRContinuousAtWith`. -/
theorem isRContinuousAtWith_def (A : E → Set F) (x₀ : E) (σ : ℝ) (ρ : ℝ → ℝ) :
    IsRContinuousAtWith A x₀ σ ρ =
      (x₀ ∈ effectiveDomain A ∧ 0 < σ ∧ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsRContinuousAtWith`. -/
@[grind =]
theorem isRContinuousAtWith_iff {A : E → Set F} {x₀ : E} {σ : ℝ} {ρ : ℝ → ℝ} :
    IsRContinuousAtWith A x₀ σ ρ ↔
      x₀ ∈ effectiveDomain A ∧ 0 < σ ∧ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖ :=
  Iff.rfl

/-- Explicit-modulus $R$-continuity implies `IsRContinuousAt`. -/
theorem IsRContinuousAtWith.isRContinuousAt {A : E → Set F} {x₀ : E} {σ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRContinuousAtWith A x₀ σ ρ) : IsRContinuousAt A x₀ :=
  ⟨h.1, σ, h.2.1, ρ, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `IsRContinuousAt` is equivalent to existence of a radius `σ` and modulus `ρ` satisfying
`IsRContinuousAtWith`. -/
theorem isRContinuousAt_iff_exists_with {A : E → Set F} {x₀ : E} :
    IsRContinuousAt A x₀ ↔ ∃ σ : ℝ, ∃ ρ : ℝ → ℝ, IsRContinuousAtWith A x₀ σ ρ := by
  constructor
  · rintro ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
    exact ⟨σ, ρ, hdom, hσ, hmono, h0, hlim, hbound⟩
  · rintro ⟨σ, ρ, h⟩
    exact h.isRContinuousAt

/-- `A : E → Set F` is *globally $R$-continuous at `x₀` with modulus `ρ`* if
`x₀ ∈ effectiveDomain A`, `ρ` is nondecreasing on `[0, ∞)` with `ρ 0 = 0` and
`lim_{r → 0⁺} ρ r = 0`, and the estimate holds for every `x : E`. -/
@[expose] def IsGloballyRContinuousAtWith (A : E → Set F) (x₀ : E) (ρ : ℝ → ℝ) : Prop :=
  x₀ ∈ effectiveDomain A ∧ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
    Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
    ∀ x : E, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsGloballyRContinuousAtWith`. -/
theorem isGloballyRContinuousAtWith_def (A : E → Set F) (x₀ : E) (ρ : ℝ → ℝ) :
    IsGloballyRContinuousAtWith A x₀ ρ =
      (x₀ ∈ effectiveDomain A ∧ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x : E, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsGloballyRContinuousAtWith`. -/
@[grind =]
theorem isGloballyRContinuousAtWith_iff {A : E → Set F} {x₀ : E} {ρ : ℝ → ℝ} :
    IsGloballyRContinuousAtWith A x₀ ρ ↔
      x₀ ∈ effectiveDomain A ∧ MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x : E, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖ :=
  Iff.rfl

/-- Explicit-modulus global $R$-continuity implies `IsGloballyRContinuousAt`. -/
theorem IsGloballyRContinuousAtWith.isGloballyRContinuousAt {A : E → Set F} {x₀ : E}
    {ρ : ℝ → ℝ} (h : IsGloballyRContinuousAtWith A x₀ ρ) : IsGloballyRContinuousAt A x₀ :=
  ⟨h.1, ρ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Global $R$-continuity with modulus `ρ` implies local $R$-continuity with any radius `σ > 0`
and the same modulus `ρ`. -/
theorem IsGloballyRContinuousAtWith.isRContinuousAtWith {A : E → Set F} {x₀ : E}
    {ρ : ℝ → ℝ} (h : IsGloballyRContinuousAtWith A x₀ ρ) {σ : ℝ} (hσ : 0 < σ) :
    IsRContinuousAtWith A x₀ σ ρ :=
  ⟨h.1, hσ, h.2.1, h.2.2.1, h.2.2.2.1, fun x _ y hy ↦ h.2.2.2.2 x y hy⟩

/-- Pointwise distance estimate from `IsRContinuousAtWith` on `Metric.closedBall x₀ σ`. -/
theorem IsRContinuousAtWith.infDist_le {A : E → Set F} {x₀ : E} {σ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRContinuousAtWith A x₀ σ ρ) {x : E} (hx : ‖x - x₀‖ ≤ σ) {y : F} (hy : y ∈ A x) :
    Metric.infDist y (A x₀) ≤ ρ ‖x - x₀‖ := by
  have hx_ball : x ∈ Metric.closedBall x₀ σ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  obtain ⟨y₀, hy₀, hle⟩ := h.2.2.2.2.2 x hx_ball y hy
  exact (Metric.infDist_le_dist_of_mem hy₀).trans (by simpa [dist_eq_norm] using hle)

/-- Global pointwise distance estimate from `IsGloballyRContinuousAtWith`. -/
theorem IsGloballyRContinuousAtWith.infDist_le {A : E → Set F} {x₀ : E} {ρ : ℝ → ℝ}
    (h : IsGloballyRContinuousAtWith A x₀ ρ) {x : E} {y : F} (hy : y ∈ A x) :
    Metric.infDist y (A x₀) ≤ ρ ‖x - x₀‖ := by
  obtain ⟨y₀, hy₀, hle⟩ := h.2.2.2.2 x y hy
  exact (Metric.infDist_le_dist_of_mem hy₀).trans (by simpa [dist_eq_norm] using hle)

/-- `A : E → Set F` is *$R$-Lipschitz continuous at `x₀` with modulus `L > 0`* if
`IsRContinuousAtWith A x₀ σ (fun r ↦ L * r)` holds for some `σ > 0`. -/
@[expose] def IsRLipschitzAt (A : E → Set F) (x₀ : E) (L : ℝ) : Prop :=
  0 < L ∧ ∃ σ : ℝ, IsRContinuousAtWith A x₀ σ (fun r ↦ L * r)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsRLipschitzAt`. -/
theorem isRLipschitzAt_def (A : E → Set F) (x₀ : E) (L : ℝ) :
    IsRLipschitzAt A x₀ L = (0 < L ∧ ∃ σ : ℝ, IsRContinuousAtWith A x₀ σ (fun r ↦ L * r)) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsRLipschitzAt`. -/
@[grind =]
theorem isRLipschitzAt_iff {A : E → Set F} {x₀ : E} {L : ℝ} :
    IsRLipschitzAt A x₀ L ↔ 0 < L ∧ ∃ σ : ℝ, IsRContinuousAtWith A x₀ σ (fun r ↦ L * r) :=
  Iff.rfl

/-- `A : E → Set F` is *$R$-Hölder continuous at `x₀` with parameters `L, θ > 0`* if
`IsRContinuousAtWith A x₀ σ (fun r ↦ L * r ^ θ)` holds for some `σ > 0`. -/
@[expose] def IsRHolderAt (A : E → Set F) (x₀ : E) (L θ : ℝ) : Prop :=
  0 < L ∧ 0 < θ ∧ ∃ σ : ℝ, IsRContinuousAtWith A x₀ σ (fun r ↦ L * r ^ θ)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsRHolderAt`. -/
theorem isRHolderAt_def (A : E → Set F) (x₀ : E) (L θ : ℝ) :
    IsRHolderAt A x₀ L θ =
      (0 < L ∧ 0 < θ ∧ ∃ σ : ℝ, IsRContinuousAtWith A x₀ σ (fun r ↦ L * r ^ θ)) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsRHolderAt`. -/
@[grind =]
theorem isRHolderAt_iff {A : E → Set F} {x₀ : E} {L θ : ℝ} :
    IsRHolderAt A x₀ L θ ↔
      0 < L ∧ 0 < θ ∧ ∃ σ : ℝ, IsRContinuousAtWith A x₀ σ (fun r ↦ L * r ^ θ) :=
  Iff.rfl

/-- Every $R$-Lipschitz operator at `x₀` is $R$-continuous at `x₀`. -/
theorem IsRLipschitzAt.isRContinuousAt {A : E → Set F} {x₀ : E} {L : ℝ}
    (h : IsRLipschitzAt A x₀ L) : IsRContinuousAt A x₀ :=
  let ⟨_, _, hw⟩ := h; hw.isRContinuousAt

/-- Every $R$-Lipschitz operator at `x₀` is $R$-Hölder continuous at `x₀` with exponent `1`. -/
theorem IsRLipschitzAt.isRHolderAt_one {A : E → Set F} {x₀ : E} {L : ℝ}
    (h : IsRLipschitzAt A x₀ L) : IsRHolderAt A x₀ L 1 := by
  refine ⟨h.1, zero_lt_one, ?_⟩
  simpa only [Real.rpow_one] using h.2

/-- Every $R$-Hölder continuous operator at `x₀` is $R$-continuous at `x₀`. -/
theorem IsRHolderAt.isRContinuousAt {A : E → Set F} {x₀ : E} {L θ : ℝ}
    (h : IsRHolderAt A x₀ L θ) : IsRContinuousAt A x₀ :=
  let ⟨_, _, _, hw⟩ := h; hw.isRContinuousAt

end ExplicitModulus

section CompactRContinuity

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- `A : E → Set F` is *compactly $R$-continuous at `x₀`* if `x₀ ∈ effectiveDomain A` and for
every compact set `K ⊆ F` there exist `σ > 0` and a nondecreasing modulus `ρ` on `[0, ∞)` with
`ρ 0 = 0` and `lim_{r → 0⁺} ρ r = 0` such that
`∀ x ∈ closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖`. -/
@[expose] def IsCompactlyRContinuousAt (A : E → Set F) (x₀ : E) : Prop :=
  x₀ ∈ effectiveDomain A ∧
    ∀ K : Set F, IsCompact K →
      ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
        MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsCompactlyRContinuousAt`. -/
theorem isCompactlyRContinuousAt_def (A : E → Set F) (x₀ : E) :
    IsCompactlyRContinuousAt A x₀ =
      (x₀ ∈ effectiveDomain A ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
            MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
            ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖) :=
  rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsCompactlyRContinuousAt`. -/
@[grind =]
theorem isCompactlyRContinuousAt_iff {A : E → Set F} {x₀ : E} :
    IsCompactlyRContinuousAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
            MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
            ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖ :=
  Iff.rfl

/-- Open-ball neighborhood characterization of
`PaperLib.MonotoneOperator.IsCompactlyRContinuousAt`. -/
theorem isCompactlyRContinuousAt_iff_ball {A : E → Set F} {x₀ : E} :
    IsCompactlyRContinuousAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
            MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
            ∀ x ∈ Metric.ball x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖ := by
  constructor
  · rintro ⟨hdom, hK⟩
    refine ⟨hdom, fun K hKc ↦ ?_⟩
    obtain ⟨σ, hσ, ρ, hmono, h0, hlim, hbound⟩ := hK K hKc
    exact ⟨σ, hσ, ρ, hmono, h0, hlim,
      fun x hx y hy ↦ hbound x (Metric.ball_subset_closedBall hx) y hy⟩
  · rintro ⟨hdom, hK⟩
    refine ⟨hdom, fun K hKc ↦ ?_⟩
    obtain ⟨σ, hσ, ρ, hmono, h0, hlim, hbound⟩ := hK K hKc
    refine ⟨σ / 2, half_pos hσ, ρ, hmono, h0, hlim, fun x hx y hy ↦ ?_⟩
    exact hbound x (Metric.closedBall_subset_ball (half_lt_self hσ) hx) y hy

/-- Every $R$-continuous operator at `x₀` is compactly $R$-continuous at `x₀`. -/
theorem IsRContinuousAt.isCompactlyRContinuousAt {A : E → Set F} {x₀ : E}
    (h : IsRContinuousAt A x₀) : IsCompactlyRContinuousAt A x₀ := by
  rcases h with ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
  exact ⟨hdom, fun _ _ ↦ ⟨σ, hσ, ρ, hmono, h0, hlim, fun x hx y hy ↦ hbound x hx y hy.1⟩⟩

/-- `A : E → Set F` is *compactly $R$-Lipschitz continuous at `x₀` with modulus `L > 0`* if
`x₀ ∈ effectiveDomain A` and for every compact `K ⊆ F` there exists `σ > 0` such that
`∀ x ∈ closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖`. -/
@[expose] def IsCompactlyRLipschitzAt (A : E → Set F) (x₀ : E) (L : ℝ) : Prop :=
  0 < L ∧ x₀ ∈ effectiveDomain A ∧
    ∀ K : Set F, IsCompact K →
      ∃ σ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsCompactlyRLipschitzAt`. -/
theorem isCompactlyRLipschitzAt_def (A : E → Set F) (x₀ : E) (L : ℝ) :
    IsCompactlyRLipschitzAt A x₀ L =
      (0 < L ∧ x₀ ∈ effectiveDomain A ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ),
            ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖) :=
  rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsCompactlyRLipschitzAt`. -/
@[grind =]
theorem isCompactlyRLipschitzAt_iff {A : E → Set F} {x₀ : E} {L : ℝ} :
    IsCompactlyRLipschitzAt A x₀ L ↔
      0 < L ∧ x₀ ∈ effectiveDomain A ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ),
            ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖ :=
  Iff.rfl

/-- Every compactly $R$-Lipschitz operator at `x₀` is compactly $R$-continuous at `x₀`. -/
theorem IsCompactlyRLipschitzAt.isCompactlyRContinuousAt {A : E → Set F} {x₀ : E} {L : ℝ}
    (h : IsCompactlyRLipschitzAt A x₀ L) : IsCompactlyRContinuousAt A x₀ := by
  refine ⟨h.2.1, fun K hK ↦ ?_⟩
  obtain ⟨σ, hσ, hbound⟩ := h.2.2 K hK
  refine ⟨σ, hσ, fun r ↦ L * r, ?_, by simp, ?_, hbound⟩
  · intro r₁ _ r₂ _ hle
    exact mul_le_mul_of_nonneg_left hle h.1.le
  · have hcont : Continuous (fun r : ℝ ↦ L * r) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

/-- Every $R$-Lipschitz operator at `x₀` is compactly $R$-Lipschitz continuous at `x₀`. -/
theorem IsRLipschitzAt.isCompactlyRLipschitzAt {A : E → Set F} {x₀ : E} {L : ℝ}
    (h : IsRLipschitzAt A x₀ L) : IsCompactlyRLipschitzAt A x₀ L := by
  rcases h with ⟨hL, σ, hdom, hσ, -, -, -, hbound⟩
  exact ⟨hL, hdom, fun _ _ ↦ ⟨σ, hσ, fun x hx y hy ↦ hbound x hx y hy.1⟩⟩

/-- `A : E → Set F` is *compactly $R$-Hölder continuous at `x₀` with parameters `L, θ > 0`* if
`x₀ ∈ effectiveDomain A` and for every compact `K ⊆ F` there exists `σ > 0` such that
`∀ x ∈ closedBall x₀ σ, ∀ y ∈ A x ∩ K, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖ ^ θ`. -/
@[expose] def IsCompactlyRHolderAt (A : E → Set F) (x₀ : E) (L θ : ℝ) : Prop :=
  0 < L ∧ 0 < θ ∧ x₀ ∈ effectiveDomain A ∧
    ∀ K : Set F, IsCompact K →
      ∃ σ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K,
          ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖ ^ θ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsCompactlyRHolderAt`. -/
theorem isCompactlyRHolderAt_def (A : E → Set F) (x₀ : E) (L θ : ℝ) :
    IsCompactlyRHolderAt A x₀ L θ =
      (0 < L ∧ 0 < θ ∧ x₀ ∈ effectiveDomain A ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ),
            ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K,
              ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖ ^ θ) :=
  rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsCompactlyRHolderAt`. -/
@[grind =]
theorem isCompactlyRHolderAt_iff {A : E → Set F} {x₀ : E} {L θ : ℝ} :
    IsCompactlyRHolderAt A x₀ L θ ↔
      0 < L ∧ 0 < θ ∧ x₀ ∈ effectiveDomain A ∧
        ∀ K : Set F, IsCompact K →
          ∃ σ > (0 : ℝ),
            ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ K,
              ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖ ^ θ :=
  Iff.rfl

/-- Every compactly $R$-Hölder operator at `x₀` is compactly $R$-continuous at `x₀`. -/
theorem IsCompactlyRHolderAt.isCompactlyRContinuousAt {A : E → Set F} {x₀ : E} {L θ : ℝ}
    (h : IsCompactlyRHolderAt A x₀ L θ) : IsCompactlyRContinuousAt A x₀ := by
  refine ⟨h.2.2.1, fun K hK ↦ ?_⟩
  obtain ⟨σ, hσ, hbound⟩ := h.2.2.2 K hK
  refine ⟨σ, hσ, fun r ↦ L * r ^ θ, ?_, by simp [Real.zero_rpow h.2.1.ne'], ?_, hbound⟩
  · intro r₁ hr₁ r₂ _ hle
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mem_Ici.mp hr₁) hle h.2.1.le) h.1.le
  · have hcont : Continuous (fun r : ℝ ↦ L * r ^ θ) :=
      continuous_const.mul (Real.continuous_rpow_const h.2.1.le)
    simpa [Real.zero_rpow h.2.1.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Every $R$-Hölder continuous operator at `x₀` is compactly $R$-Hölder continuous at `x₀`. -/
theorem IsRHolderAt.isCompactlyRHolderAt {A : E → Set F} {x₀ : E} {L θ : ℝ}
    (h : IsRHolderAt A x₀ L θ) : IsCompactlyRHolderAt A x₀ L θ := by
  rcases h with ⟨hL, hθ, σ, hdom, hσ, -, -, -, hbound⟩
  exact ⟨hL, hθ, hdom, fun _ _ ↦ ⟨σ, hσ, fun x hx y hy ↦ hbound x hx y hy.1⟩⟩

/-- **Local compactness upgrade**: if `A : E → Set F` is compactly $R$-continuous at `0` and maps a
punctured closed ball `closedBall 0 σ₁ \ {0}` (`σ₁ > 0`) into a compact set `K`, then `A` is
$R$-continuous at `0`. -/
theorem isRContinuousAt_zero_of_isCompactlyRContinuousAt_of_locallyCompact
    {A : E → Set F} (hcr : IsCompactlyRContinuousAt A 0)
    (hcomp : ∃ σ > (0 : ℝ), ∃ K : Set F,
      IsCompact K ∧ ∀ x ∈ Metric.closedBall (0 : E) σ \ {0}, A x ⊆ K) :
    IsRContinuousAt A 0 := by
  rcases hcomp with ⟨σ₁, hσ₁, K, hK, hsub⟩
  obtain ⟨σ₂, hσ₂, ρ, hmono, h0, hlim, hbound⟩ := hcr.2 K hK
  refine ⟨hcr.1, min σ₁ σ₂, lt_min hσ₁ hσ₂, ρ, hmono, h0, hlim, fun x hx y hy ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨y, hy, by simp [h0]⟩
  · have hx₁ : x ∈ Metric.closedBall (0 : E) σ₁ \ {0} :=
      ⟨(Metric.closedBall_subset_closedBall (min_le_left _ _)) hx, hx0⟩
    have hx₂ : x ∈ Metric.closedBall (0 : E) σ₂ :=
      (Metric.closedBall_subset_closedBall (min_le_right _ _)) hx
    exact hbound x hx₂ y ⟨hy, hsub x hx₁ hy⟩

end CompactRContinuity

section ClosedGraphEquivalence

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

private lemma tendsto_rMod_norm_sub_zero {ρ : ℝ → ℝ}
    (h0 : ρ 0 = 0) (hlim : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ ρ ‖x k - x₀‖) atTop (𝓝 0) := by
  have hnorm_lim : Tendsto (fun k ↦ ‖x k - x₀‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (x k - x₀)) with hzero | hpos
  · rw [← hzero, h0, dist_self]
    exact hε
  · have hk_dist : dist ‖x k - x₀‖ 0 < δ := by simpa using hN k hk
    exact hδ_lt (mem_Ioi.mpr hpos) hk_dist

/-- **Compact $R$-continuity vs. sequentially closed graph**: `A : E → Set F` is compactly
$R$-continuous at `0` and `A 0` is closed if and only if `A` has a sequentially closed graph at `0`.
-/
theorem isCompactlyRContinuousAt_zero_and_isClosed_iff_isSeqClosedGraphAt {A : E → Set F} :
    (IsCompactlyRContinuousAt A 0 ∧ IsClosed (A 0)) ↔ IsSeqClosedGraphAt A 0 := by
  classical
  constructor
  · rintro ⟨⟨hdom, hcr⟩, hA0_closed⟩
    refine ⟨hdom, fun x y y₀ hy hx hy_lim ↦ ?_⟩
    let K : Set F := insert y₀ (Set.range y)
    have hK_comp : IsCompact K := hy_lim.isCompact_insert_range
    obtain ⟨σ, hσ, ρ, -, h0, hlim, hbound⟩ := hcr K hK_comp
    have hnorm_lim : Tendsto (fun k ↦ ‖x k - 0‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hx
    have hev_ball : ∀ᶠ k in atTop, x k ∈ Metric.closedBall (0 : E) σ := by
      filter_upwards [(tendsto_order.mp hnorm_lim).2 σ hσ] with k hk
      simpa [Metric.mem_closedBall, dist_eq_norm] using hk.le
    have hdist_lim : Tendsto (fun k ↦ Metric.infDist (y k) (A 0)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
        (tendsto_rMod_norm_sub_zero h0 hlim hx)
      filter_upwards [hev_ball] with k hk
      have hyK : y k ∈ A (x k) ∩ K := ⟨hy k, Or.inr (mem_range_self k)⟩
      obtain ⟨z, hz, hle⟩ := hbound (x k) hk (y k) hyK
      exact (Metric.infDist_le_dist_of_mem hz).trans (by simpa [dist_eq_norm] using hle)
    have hcont := (Metric.continuous_infDist_pt (A 0)).tendsto y₀ |>.comp hy_lim
    have hinf0 : Metric.infDist y₀ (A 0) = 0 := tendsto_nhds_unique hcont hdist_lim
    exact (hA0_closed.mem_iff_infDist_zero hdom).mpr hinf0
  · intro hclosed
    refine ⟨⟨hclosed.1, fun K hK ↦ ?_⟩, hclosed.isClosed_apply⟩
    let B : E → Set F := fun x ↦ if x = 0 then A 0 else A x ∩ K
    have hB_closed : IsSeqClosedGraphAt B 0 := by
      refine ⟨by simpa [B] using hclosed.1, fun x y y₀ hy hx hy_lim ↦ ?_⟩
      have hyA : ∀ k, y k ∈ A (x k) := fun k ↦ by
        have hk := hy k
        dsimp only [B] at hk
        split_ifs at hk with h
        · exact h ▸ hk
        · exact hk.1
      simpa [B] using hclosed.2 x y y₀ hyA hx hy_lim
    have hB_comp : ∃ σ > (0 : ℝ), ∃ K' : Set F,
        IsCompact K' ∧ ∀ x ∈ Metric.closedBall (0 : E) σ \ {0}, B x ⊆ K' := by
      refine ⟨1, zero_lt_one, K, hK, fun x hx y hy ↦ ?_⟩
      have hx0 : x ≠ 0 := hx.2
      dsimp only [B] at hy
      simp only [hx0, ↓reduceIte] at hy
      exact hy.2
    obtain ⟨-, σ, hσ, ρ, hmono, h0, hlim, hbound⟩ :=
      isRContinuousAt_zero_of_isSeqClosedGraphAt_of_locallyCompact hB_closed hB_comp
    refine ⟨σ, hσ, ρ, hmono, h0, hlim, fun x hx y hy ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨y, hy.1, by simp [h0]⟩
    · have hyB : y ∈ B x := by simp [B, hx0, hy]
      simpa [B] using hbound x hx y hyB

end ClosedGraphEquivalence

section TikhonovNormBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Tikhonov minimal-norm bound**: if `A : H → Set H` is monotone, `z ∈ zeroSet A`, `ε > 0`, and
`-(ε • xstar) ∈ A xstar`, then `‖xstar‖ ≤ ‖z‖`. -/
theorem norm_le_of_neg_smul_mem_of_mem_zeroSet {A : H → Set H} (hA : IsSetMonotone A)
    {z xstar : H} (hz : z ∈ zeroSet A) {ε : ℝ} (hε : 0 < ε) (hx : -(ε • xstar) ∈ A xstar) :
    ‖xstar‖ ≤ ‖z‖ := by
  have hmono := hA hx hz
  rw [sub_zero, inner_neg_right, real_inner_smul_right, neg_nonneg] at hmono
  have hle0 : ⟪xstar - z, xstar⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right hmono hε
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_nonpos] at hle0
  have hcs : ‖xstar‖ ^ 2 ≤ ‖z‖ * ‖xstar‖ := hle0.trans (real_inner_le_norm z xstar)
  rcases eq_or_lt_of_le (norm_nonneg xstar) with h0 | hpos
  · rw [← h0]; exact norm_nonneg z
  · exact le_of_mul_le_mul_right (by simpa [sq] using hcs) hpos

/-- For a maximally monotone operator `A` on a real Hilbert space with nonempty `zeroSet A`, any
Tikhonov-regularized zero `-(ε • xstar) ∈ A xstar` (`ε > 0`) satisfies
`‖xstar‖ ≤ ‖Metric.nearestPointProj (zeroSet A) 0‖`. -/
theorem norm_le_norm_nearestPointProj_of_neg_smul_mem [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty)
    {xstar : H} {ε : ℝ} (hε : 0 < ε) (hx : -(ε • xstar) ∈ A xstar) :
    ‖xstar‖ ≤ ‖Metric.nearestPointProj (zeroSet A) 0‖ :=
  norm_le_of_neg_smul_mem_of_mem_zeroSet hA.isSetMonotone
    (hA.nearestPointProj_zeroSet_mem hzer 0) hε hx

end TikhonovNormBound

section Witnesses

/-- On `ℝ`, `x ↦ if x = 0 then {0} else {x⁻¹}` is compactly $R$-continuous at `0` (via sequential
graph closedness) yet not $R$-continuous at `0`. -/
theorem exists_isCompactlyRContinuousAt_and_not_isRContinuousAt :
    ∃ B : ℝ → Set ℝ, IsCompactlyRContinuousAt B 0 ∧ ¬ IsRContinuousAt B 0 := by
  obtain ⟨B, hclosed, hnot⟩ := exists_isRContinuousAt_and_not_isRContinuousAt.2
  exact ⟨B, (isCompactlyRContinuousAt_zero_and_isClosed_iff_isSeqClosedGraphAt.mpr hclosed).1, hnot⟩

/-- On `ℝ`, `x ↦ if x = 0 then Ioo (-1) 1 else ∅` is $R$-Lipschitz (hence compactly
$R$-continuous) at `0`, yet its value at `0` is not closed and its graph is not sequentially closed
at `0`. -/
theorem exists_isCompactlyRContinuousAt_and_not_isClosed_apply :
    ∃ A : ℝ → Set ℝ,
      IsRLipschitzAt A 0 1 ∧ IsCompactlyRContinuousAt A 0 ∧
        ¬ IsClosed (A 0) ∧ ¬ IsSeqClosedGraphAt A 0 := by
  let A : ℝ → Set ℝ := fun x ↦ if x = 0 then Set.Ioo (-1 : ℝ) 1 else ∅
  have hdom : (0 : ℝ) ∈ effectiveDomain A := ⟨0, by simp [A]⟩
  have hlip : IsRLipschitzAt A 0 1 := by
    refine ⟨zero_lt_one, 1, hdom, zero_lt_one, fun _ _ _ _ hle ↦ by simpa using hle,
      by simp, ?_, ?_⟩
    · have hid : Continuous (fun r : ℝ ↦ 1 * r) := continuous_const.mul continuous_id
      simpa using (hid.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · intro x _ y hy
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨y, hy, by simp⟩
      · simp [A, hx0] at hy
  have hnot_closed : ¬ IsClosed (A 0) := by
    intro hcl
    have hmem : (1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      exact ⟨by norm_num, le_rfl⟩
    have h1 : (1 : ℝ) ∈ A 0 := by
      have hA0 : A 0 = Set.Ioo (-1 : ℝ) 1 := by simp [A]
      rw [← hA0] at hmem
      rwa [hcl.closure_eq] at hmem
    simp [A] at h1
  have hnot_seq : ¬ IsSeqClosedGraphAt A 0 := fun hs ↦ hnot_closed hs.isClosed_apply
  exact ⟨A, hlip, hlip.isRContinuousAt.isCompactlyRContinuousAt, hnot_closed, hnot_seq⟩

end Witnesses

end PaperLib.MonotoneOperator
