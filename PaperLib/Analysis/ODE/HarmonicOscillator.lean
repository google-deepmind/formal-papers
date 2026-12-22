/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Multi-Frequency Forced Harmonic Oscillators and Normal-Mode Motion

Scalar second-order linear forced harmonic oscillator initial-value problems
`y''(t) + lam^2 * y(t) = -F(t)`, `y(0) = y₀`, `y'(0) = y₁` for arbitrary `lam : ℝ` (covering
`lam = 0` uniformly alongside `lam ≠ 0`), finite multi-frequency cosine forcing
`F(t) = ∑ j ∈ s, f j * cos (ω j * t)` over `s : Finset ι`, free normal-mode motion in real
normed vector spaces with Gronwall uniqueness for `u'' = A u`, and forced off-resonant, secular
resonant, and multi-mode resonance waves. Proved under standard Lean axioms.

## Main definitions

* `PaperLib.ODE.IsForcedHarmonicSolOn`, `PaperLib.ODE.IsForcedHarmonicSol`: solution predicates
  for forced harmonic oscillator initial-value problems on a subset `S ⊆ ℝ` (with `0 ∈ S`) and
  globally on `ℝ`.
* `PaperLib.ODE.harmonicEnergy`: twice the harmonic oscillator energy `y'(t)^2 + lam^2 * y(t)^2`.
* `PaperLib.ODE.harmonicModalCoeff`, `PaperLib.ODE.multiCosineHarmonicSol`: non-resonant modal
  response coefficients and multi-frequency cosine superpositions.
* `PaperLib.ODE.normalModeMotion`: free normal-mode motion
  `cos (ω * t) • x + (t * Real.sinc (ω * t)) • y` in a real vector space.
* `PaperLib.ODE.offResonantModalWave`, `PaperLib.ODE.secularModalWave`,
  `PaperLib.ODE.multiModeResonanceWave`: off-resonant, secular resonant, and spatially superposed
  multi-mode forced harmonic waves.

## Main results

* `PaperLib.ODE.harmonicEnergy_eq_initial_on_Icc`, `PaperLib.ODE.harmonicEnergy_eq_initial`,
  `PaperLib.ODE.IsForcedHarmonicSolOn.eqOn_Icc`,
  `PaperLib.ODE.IsForcedHarmonicSol.eq_of_isForcedHarmonicSol`: energy conservation and uniform
  IVP uniqueness for all `lam : ℝ`.
* `PaperLib.ODE.isForcedHarmonicSol_multiCosineHarmonicSol_of_ne`,
  `PaperLib.ODE.eq_multiCosineHarmonicSol_of_isForcedHarmonicSol_of_ne`: existence and uniqueness
  for finite multi-frequency cosine forcing.
* `PaperLib.ODE.hasDerivAt_normalModeMotion`,
  `PaperLib.ODE.hasDerivAt_normalModeMotion_of_apply_eq`,
  `PaperLib.ODE.eq_of_hasDerivAt_of_hasDerivAt_apply`: derivatives of normal-mode motion and
  global uniqueness for `u'' = A u` in real normed vector spaces.
* `PaperLib.ODE.isForcedHarmonicSol_offResonantModalWave`,
  `PaperLib.ODE.isForcedHarmonicSol_secularModalWave`, `PaperLib.ODE.secularModalWave_unbounded`,
  `PaperLib.ODE.multiModeResonanceWave_normalized_scale_invariant`: off-resonant and secular
  forced wave solutions, unboundedness at resonance, and normalized scale invariance.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, Providence, RI, 2012, DOI `10.1090/gsm/140`.
* C. Chicone, *Ordinary Differential Equations with Applications*, Texts in Applied Mathematics
  34, Springer, New York, 1999, DOI `10.1007/b97645`.
* Andrei V. Frolov, Valeri P. Frolov, *Classical mechanics with inequality constraints*,
  arXiv:2304.12179 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ODE

/-! ### 1. Forced Harmonic Oscillator IVP Predicates and Algebraic Closure -/

/-- Solution of `y''(t) + lam^2 * y(t) = -F(t)`, `y(0) = y₀`, `y'(0) = y₁` within `S ⊆ ℝ`
(requiring `0 ∈ S`). -/
@[expose]
def IsForcedHarmonicSolOn (S : Set ℝ) (lam : ℝ) (F : ℝ → ℝ) (y₀ y₁ : ℝ) (y : ℝ → ℝ) : Prop :=
  0 ∈ S ∧ ∃ y' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt y' (-lam ^ 2 * y t - F t) S t) ∧ y 0 = y₀ ∧ y' 0 = y₁

/-- Characterization of `PaperLib.ODE.IsForcedHarmonicSolOn`. -/
@[grind =]
theorem isForcedHarmonicSolOn_iff (S : Set ℝ) (lam : ℝ) (F : ℝ → ℝ) (y₀ y₁ : ℝ) (y : ℝ → ℝ) :
    IsForcedHarmonicSolOn S lam F y₀ y₁ y ↔
      0 ∈ S ∧ ∃ y' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt y' (-lam ^ 2 * y t - F t) S t) ∧ y 0 = y₀ ∧ y' 0 = y₁ :=
  Iff.rfl

/-- Global solution of `y''(t) + lam^2 * y(t) = -F(t)`, `y(0) = y₀`, `y'(0) = y₁` on `ℝ`. -/
@[expose]
def IsForcedHarmonicSol (lam : ℝ) (F : ℝ → ℝ) (y₀ y₁ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
    (∀ t, HasDerivAt y' (-lam ^ 2 * y t - F t) t) ∧ y 0 = y₀ ∧ y' 0 = y₁

/-- Characterization of `PaperLib.ODE.IsForcedHarmonicSol`. -/
@[grind =]
theorem isForcedHarmonicSol_iff (lam : ℝ) (F : ℝ → ℝ) (y₀ y₁ : ℝ) (y : ℝ → ℝ) :
    IsForcedHarmonicSol lam F y₀ y₁ y ↔
      ∃ y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
        (∀ t, HasDerivAt y' (-lam ^ 2 * y t - F t) t) ∧ y 0 = y₀ ∧ y' 0 = y₁ := Iff.rfl

/-- Solving the forced harmonic oscillator IVP on `Set.univ` is equivalent to solving it on `ℝ`. -/
theorem isForcedHarmonicSolOn_univ_iff (lam : ℝ) (F : ℝ → ℝ) (y₀ y₁ : ℝ) (y : ℝ → ℝ) :
    IsForcedHarmonicSolOn Set.univ lam F y₀ y₁ y ↔ IsForcedHarmonicSol lam F y₀ y₁ y := by
  simp only [isForcedHarmonicSolOn_iff, isForcedHarmonicSol_iff, Set.mem_univ, true_and,
    forall_const, hasDerivWithinAt_univ]

/-- Restriction of a global forced harmonic oscillator solution to any subset `S ⊆ ℝ` containing
`0`. -/
theorem IsForcedHarmonicSol.on {lam : ℝ} {F : ℝ → ℝ} {y₀ y₁ : ℝ} {y : ℝ → ℝ}
    (h : IsForcedHarmonicSol lam F y₀ y₁ y) (S : Set ℝ) (h0 : 0 ∈ S) :
    IsForcedHarmonicSolOn S lam F y₀ y₁ y := by
  rcases h with ⟨y', hy, hy', hy0, hy'0⟩
  exact ⟨h0, y', fun t _ ↦ (hy t).hasDerivWithinAt, fun t _ ↦ (hy' t).hasDerivWithinAt,
    hy0, hy'0⟩

/-- Restriction of a forced harmonic oscillator solution from `S₂` to any subset `S₁ ⊆ S₂`
containing `0`. -/
theorem IsForcedHarmonicSolOn.mono {S₁ S₂ : Set ℝ} {lam : ℝ} {F : ℝ → ℝ} {y₀ y₁ : ℝ} {y : ℝ → ℝ}
    (h : IsForcedHarmonicSolOn S₂ lam F y₀ y₁ y) (hsub : S₁ ⊆ S₂) (h0 : 0 ∈ S₁) :
    IsForcedHarmonicSolOn S₁ lam F y₀ y₁ y := by
  rcases h with ⟨-, y', hy, hy', hy0, hy'0⟩
  exact ⟨h0, y', fun t ht ↦ (hy t (hsub ht)).mono hsub, fun t ht ↦ (hy' t (hsub ht)).mono hsub,
    hy0, hy'0⟩

/-- Zero solves the homogeneous zero-initial-data harmonic oscillator IVP on any `S ⊆ ℝ`
containing `0`. -/
theorem isForcedHarmonicSolOn_zero (S : Set ℝ) (lam : ℝ) (h0 : 0 ∈ S) :
    IsForcedHarmonicSolOn S lam 0 0 0 0 := by
  refine ⟨h0, 0, fun t _ ↦ ?_, fun t _ ↦ ?_, rfl, rfl⟩
  · rw [Pi.zero_def]; exact hasDerivWithinAt_const t S (0 : ℝ)
  · rw [Pi.zero_def]; simpa using hasDerivWithinAt_const t S (0 : ℝ)

/-- Additivity of forced harmonic oscillator solutions on `S`. -/
theorem IsForcedHarmonicSolOn.add {S : Set ℝ} {lam : ℝ} {F₁ F₂ u v : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hu : IsForcedHarmonicSolOn S lam F₁ u₀ u₁ u) (hv : IsForcedHarmonicSolOn S lam F₂ v₀ v₁ v) :
    IsForcedHarmonicSolOn S lam (F₁ + F₂) (u₀ + v₀) (u₁ + v₁) (u + v) := by
  rcases hu with ⟨h0, u', hu, hu', hu0, hu'0⟩
  rcases hv with ⟨-, v', hv, hv', hv0, hv'0⟩
  refine ⟨h0, u' + v', fun t ht ↦ (hu t ht).add (hv t ht), ?_,
    by simp [hu0, hv0], by simp [hu'0, hv'0]⟩
  intro t ht; convert (hu' t ht).add (hv' t ht) using 1; simp only [Pi.add_apply]; ring

/-- Subtraction of forced harmonic oscillator solutions on `S`. -/
theorem IsForcedHarmonicSolOn.sub {S : Set ℝ} {lam : ℝ} {F₁ F₂ u v : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hu : IsForcedHarmonicSolOn S lam F₁ u₀ u₁ u) (hv : IsForcedHarmonicSolOn S lam F₂ v₀ v₁ v) :
    IsForcedHarmonicSolOn S lam (F₁ - F₂) (u₀ - v₀) (u₁ - v₁) (u - v) := by
  rcases hu with ⟨h0, u', hu, hu', hu0, hu'0⟩
  rcases hv with ⟨-, v', hv, hv', hv0, hv'0⟩
  refine ⟨h0, u' - v', fun t ht ↦ (hu t ht).sub (hv t ht), ?_,
    by simp [hu0, hv0], by simp [hu'0, hv'0]⟩
  intro t ht; convert (hu' t ht).sub (hv' t ht) using 1; simp only [Pi.sub_apply]; ring

/-- Scalar multiplication of a forced harmonic oscillator solution on `S`. -/
theorem IsForcedHarmonicSolOn.smul {S : Set ℝ} {lam : ℝ} {F u : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hu : IsForcedHarmonicSolOn S lam F u₀ u₁ u) (c : ℝ) :
    IsForcedHarmonicSolOn S lam (c • F) (c * u₀) (c * u₁) (c • u) := by
  rcases hu with ⟨h0, u', hu, hu', hu0, hu'0⟩
  refine ⟨h0, c • u', fun t ht ↦ (hu t ht).const_smul c, ?_, by simp [hu0], by simp [hu'0]⟩
  intro t ht; convert (hu' t ht).const_smul c using 1; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Negation of a forced harmonic oscillator solution on `S`. -/
theorem IsForcedHarmonicSolOn.neg {S : Set ℝ} {lam : ℝ} {F u : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hu : IsForcedHarmonicSolOn S lam F u₀ u₁ u) :
    IsForcedHarmonicSolOn S lam (-F) (-u₀) (-u₁) (-u) := by simpa using hu.smul (-1)

/-- Zero solves the global homogeneous zero-initial-data harmonic oscillator IVP on `ℝ`. -/
theorem isForcedHarmonicSol_zero (lam : ℝ) : IsForcedHarmonicSol lam 0 0 0 0 :=
  (isForcedHarmonicSolOn_univ_iff lam 0 0 0 0).mp
    (isForcedHarmonicSolOn_zero Set.univ lam (Set.mem_univ 0))

/-- Additivity of global forced harmonic oscillator solutions on `ℝ`. -/
theorem IsForcedHarmonicSol.add {lam : ℝ} {F₁ F₂ u v : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hu : IsForcedHarmonicSol lam F₁ u₀ u₁ u) (hv : IsForcedHarmonicSol lam F₂ v₀ v₁ v) :
    IsForcedHarmonicSol lam (F₁ + F₂) (u₀ + v₀) (u₁ + v₁) (u + v) :=
  (isForcedHarmonicSolOn_univ_iff _ _ _ _ _).mp
    ((hu.on Set.univ (Set.mem_univ 0)).add (hv.on Set.univ (Set.mem_univ 0)))

/-- Subtraction of global forced harmonic oscillator solutions on `ℝ`. -/
theorem IsForcedHarmonicSol.sub {lam : ℝ} {F₁ F₂ u v : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hu : IsForcedHarmonicSol lam F₁ u₀ u₁ u) (hv : IsForcedHarmonicSol lam F₂ v₀ v₁ v) :
    IsForcedHarmonicSol lam (F₁ - F₂) (u₀ - v₀) (u₁ - v₁) (u - v) :=
  (isForcedHarmonicSolOn_univ_iff _ _ _ _ _).mp
    ((hu.on Set.univ (Set.mem_univ 0)).sub (hv.on Set.univ (Set.mem_univ 0)))

/-- Scalar multiplication of a global forced harmonic oscillator solution on `ℝ`. -/
theorem IsForcedHarmonicSol.smul {lam : ℝ} {F u : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hu : IsForcedHarmonicSol lam F u₀ u₁ u) (c : ℝ) :
    IsForcedHarmonicSol lam (c • F) (c * u₀) (c * u₁) (c • u) :=
  (isForcedHarmonicSolOn_univ_iff _ _ _ _ _).mp ((hu.on Set.univ (Set.mem_univ 0)).smul c)

/-- Negation of a global forced harmonic oscillator solution on `ℝ`. -/
theorem IsForcedHarmonicSol.neg {lam : ℝ} {F u : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hu : IsForcedHarmonicSol lam F u₀ u₁ u) :
    IsForcedHarmonicSol lam (-F) (-u₀) (-u₁) (-u) :=
  (isForcedHarmonicSolOn_univ_iff _ _ _ _ _).mp (hu.on Set.univ (Set.mem_univ 0)).neg

/-! ### 2. Harmonic Energy Conservation and IVP Uniqueness -/

/-- Twice the harmonic oscillator energy `y'(t)^2 + lam^2 * y(t)^2`. -/
@[expose]
def harmonicEnergy (lam : ℝ) (y y' : ℝ → ℝ) (t : ℝ) : ℝ := y' t ^ 2 + lam ^ 2 * y t ^ 2

/-- The harmonic energy is everywhere nonnegative. -/
theorem harmonicEnergy_nonneg (lam : ℝ) (y y' : ℝ → ℝ) (t : ℝ) :
    0 ≤ harmonicEnergy lam y y' t := by unfold harmonicEnergy; positivity

/-- The harmonic energy vanishes at `t` if and only if `y'(t) = 0` and `lam * y(t) = 0`. -/
theorem harmonicEnergy_eq_zero_iff (lam : ℝ) (y y' : ℝ → ℝ) (t : ℝ) :
    harmonicEnergy lam y y' t = 0 ↔ y' t = 0 ∧ lam * y t = 0 := by
  unfold harmonicEnergy
  constructor
  · intro h
    have hsum : y' t ^ 2 + (lam * y t) ^ 2 = 0 := by linarith [mul_pow lam (y t) 2]
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (lam * y t), sq_nonneg (y' t)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (lam * y t), sq_nonneg (y' t)])⟩
  · rintro ⟨h1, h2⟩
    calc y' t ^ 2 + lam ^ 2 * y t ^ 2 = y' t ^ 2 + (lam * y t) ^ 2 := by ring
      _ = 0 := by simp [h1, h2]

/-- Zero derivative of harmonic energy along a homogeneous solution within `S ⊆ ℝ`. -/
theorem hasDerivWithinAt_harmonicEnergy {S : Set ℝ} {lam t : ℝ} {y y' : ℝ → ℝ}
    (hy : HasDerivWithinAt y (y' t) S t) (hy' : HasDerivWithinAt y' (-lam ^ 2 * y t) S t) :
    HasDerivWithinAt (harmonicEnergy lam y y') 0 S t := by
  unfold harmonicEnergy
  convert (hy'.pow 2).fun_add ((hy.pow 2).const_mul (lam ^ 2)) using 1; ring

/-- Zero derivative of harmonic energy along a global homogeneous solution on `ℝ`. -/
theorem hasDerivAt_harmonicEnergy {lam t : ℝ} {y y' : ℝ → ℝ}
    (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' (-lam ^ 2 * y t) t) :
    HasDerivAt (harmonicEnergy lam y y') 0 t := by
  rw [← hasDerivWithinAt_univ] at hy hy' ⊢; exact hasDerivWithinAt_harmonicEnergy hy hy'

private lemma eq_at_zero_on_Icc_of_hasDerivWithinAt_zero {T : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, f t = f 0 := by
  intro t ht
  have hle : ‖f t - f 0‖ ≤ (0 : ℝ) * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun _ _ ↦ by simp)
      ⟨le_rfl, le_trans ht.left ht.right⟩ ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hle

/-- Conservation of harmonic energy along a homogeneous solution on `[0, T]` for all
`T, lam : ℝ`. -/
theorem harmonicEnergy_eq_initial_on_Icc {T lam : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (y' t) (Set.Icc 0 T) t)
    (hy' : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y' (-lam ^ 2 * y t) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, harmonicEnergy lam y y' t = harmonicEnergy lam y y' 0 :=
  eq_at_zero_on_Icc_of_hasDerivWithinAt_zero
    fun t ht ↦ hasDerivWithinAt_harmonicEnergy (hy t ht) (hy' t ht)

/-- Global conservation of harmonic energy along a homogeneous solution on `ℝ` for all `lam : ℝ`. -/
theorem harmonicEnergy_eq_initial {lam : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (-lam ^ 2 * y t) t) (t : ℝ) :
    harmonicEnergy lam y y' t = harmonicEnergy lam y y' 0 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_harmonicEnergy (hy s) (hy' s)).differentiableAt)
    (fun s ↦ (hasDerivAt_harmonicEnergy (hy s) (hy' s)).deriv) t 0

/-- Homogeneous zero-initial-data solutions on `[0, T]` vanish on `[0, T]` for all `T, lam : ℝ`
(including `lam = 0`). -/
theorem IsForcedHarmonicSolOn.eqOn_zero_Icc {T lam : ℝ} {y : ℝ → ℝ}
    (h : IsForcedHarmonicSolOn (Set.Icc 0 T) lam 0 0 0 y) : Set.EqOn y 0 (Set.Icc 0 T) := by
  rcases h with ⟨-, y', hy, hy', hy0, hy'0⟩
  have hE := harmonicEnergy_eq_initial_on_Icc hy fun t ht ↦ by simpa using hy' t ht
  have hE0 : harmonicEnergy lam y y' 0 = 0 := by simp [harmonicEnergy, hy0, hy'0]
  have hy'_zero : ∀ t ∈ Set.Icc 0 T, y' t = 0 := fun t ht ↦
    ((harmonicEnergy_eq_zero_iff lam y y' t).mp (by rw [hE t ht, hE0])).left
  have hy_zero : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y 0 (Set.Icc 0 T) t := fun t ht ↦ by
    simpa [hy'_zero t ht] using hy t ht
  intro t ht; rw [eq_at_zero_on_Icc_of_hasDerivWithinAt_zero hy_zero t ht, hy0]; rfl

/-- Uniqueness of forced harmonic oscillator IVP solutions on `[0, T]` for all `T, lam : ℝ`. -/
theorem IsForcedHarmonicSolOn.eqOn_Icc {T lam : ℝ} {F u v : ℝ → ℝ} {y₀ y₁ : ℝ}
    (hu : IsForcedHarmonicSolOn (Set.Icc 0 T) lam F y₀ y₁ u)
    (hv : IsForcedHarmonicSolOn (Set.Icc 0 T) lam F y₀ y₁ v) : Set.EqOn u v (Set.Icc 0 T) := by
  have hdiff : IsForcedHarmonicSolOn (Set.Icc 0 T) lam 0 0 0 (u - v) := by simpa using hu.sub hv
  intro t ht; exact sub_eq_zero.mp (hdiff.eqOn_zero_Icc ht)

/-- Global homogeneous zero-initial-data solutions vanish on `ℝ` for all `lam : ℝ`
(including `lam = 0`). -/
theorem IsForcedHarmonicSol.eq_zero_of_isForcedHarmonicSol {lam : ℝ} {y : ℝ → ℝ}
    (h : IsForcedHarmonicSol lam 0 0 0 y) : y = 0 := by
  rcases h with ⟨y', hy, hy', hy0, hy'0⟩
  have hE0 : harmonicEnergy lam y y' 0 = 0 := by simp [harmonicEnergy, hy0, hy'0]
  have hy'_zero : ∀ t, y' t = 0 := fun t ↦
    ((harmonicEnergy_eq_zero_iff lam y y' t).mp
      (by rw [harmonicEnergy_eq_initial hy (fun s ↦ by simpa using hy' s) t, hE0])).left
  have hy_zero : ∀ t, HasDerivAt y 0 t := fun t ↦ by simpa [hy'_zero t] using hy t
  ext t
  rw [is_const_of_deriv_eq_zero (fun s ↦ (hy_zero s).differentiableAt)
    (fun s ↦ (hy_zero s).deriv) t 0, hy0]; rfl

/-- Global uniqueness of forced harmonic oscillator IVP solutions on `ℝ` for all `lam : ℝ`. -/
theorem IsForcedHarmonicSol.eq_of_isForcedHarmonicSol {lam : ℝ} {F u v : ℝ → ℝ} {y₀ y₁ : ℝ}
    (hu : IsForcedHarmonicSol lam F y₀ y₁ u) (hv : IsForcedHarmonicSol lam F y₀ y₁ v) :
    u = v := by
  have hdiff : IsForcedHarmonicSol lam 0 0 0 (u - v) := by simpa using hu.sub hv
  exact sub_eq_zero.mp hdiff.eq_zero_of_isForcedHarmonicSol

/-! ### 3. Exact Multi-Frequency Non-Resonant Superposition Solution -/

/-- Modal response amplitude `f / (ω^2 - lam^2)` for forcing mode `f * cos (ω * t)`. -/
@[expose]
noncomputable def harmonicModalCoeff (lam ω f : ℝ) : ℝ := f / (ω ^ 2 - lam ^ 2)

/-- Vanishing of `PaperLib.ODE.harmonicModalCoeff` at zero forcing amplitude. -/
@[simp, grind =]
theorem harmonicModalCoeff_zero (lam ω : ℝ) : harmonicModalCoeff lam ω 0 = 0 := by
  unfold harmonicModalCoeff; exact zero_div _

/-- Under non-resonance `ω^2 ≠ lam^2`, `harmonicModalCoeff lam ω f * (ω^2 - lam^2) = f`. -/
theorem harmonicModalCoeff_mul_sub_sq {lam ω f : ℝ} (hω : ω ^ 2 ≠ lam ^ 2) :
    harmonicModalCoeff lam ω f * (ω ^ 2 - lam ^ 2) = f := by
  unfold harmonicModalCoeff; exact div_mul_cancel₀ f (sub_ne_zero.mpr hω)

section MultiCosine

variable {ι : Type*}

/-- Multi-frequency cosine superposition
`t ↦ ∑ j ∈ s, ((v j - u j) * cos (lam * t) + u j * cos (ω j * t))`. -/
@[expose]
noncomputable def multiCosineHarmonicSol (s : Finset ι) (lam : ℝ) (ω u v : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ s, ((v j - u j) * Real.cos (lam * t) + u j * Real.cos (ω j * t))

/-- Initial value of `PaperLib.ODE.multiCosineHarmonicSol` at `t = 0`. -/
@[simp, grind =]
theorem multiCosineHarmonicSol_zero (s : Finset ι) (lam : ℝ) (ω u v : ι → ℝ) :
    multiCosineHarmonicSol s lam ω u v 0 = ∑ j ∈ s, v j := by
  unfold multiCosineHarmonicSol; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evenness of `PaperLib.ODE.multiCosineHarmonicSol` in `t`. -/
@[simp, grind =]
theorem multiCosineHarmonicSol_neg (s : Finset ι) (lam : ℝ) (ω u v : ι → ℝ) (t : ℝ) :
    multiCosineHarmonicSol s lam ω u v (-t) = multiCosineHarmonicSol s lam ω u v t := by
  unfold multiCosineHarmonicSol
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.cos_neg]

/-- Vanishing of `PaperLib.ODE.multiCosineHarmonicSol` on the empty index set. -/
@[simp, grind =]
theorem multiCosineHarmonicSol_empty (lam : ℝ) (ω u v : ι → ℝ) (t : ℝ) :
    multiCosineHarmonicSol (∅ : Finset ι) lam ω u v t = 0 := by
  simp only [multiCosineHarmonicSol, Finset.sum_empty]

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (a * x)) (-a * Real.sin (a * t)) t := by
  have h : HasDerivAt (fun x ↦ Real.cos (a * x)) (-Real.sin (a * t) * (a * 1)) t :=
    (Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  convert h using 1; ring

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (a * x)) (a * Real.cos (a * t)) t := by
  have h : HasDerivAt (fun x ↦ Real.sin (a * x)) (Real.cos (a * t) * (a * 1)) t :=
    (Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  convert h using 1; ring

/-- Explicit first derivative of `PaperLib.ODE.multiCosineHarmonicSol` at every `t : ℝ`. -/
theorem hasDerivAt_multiCosineHarmonicSol (s : Finset ι) (lam : ℝ) (ω u v : ι → ℝ) (t : ℝ) :
    HasDerivAt (multiCosineHarmonicSol s lam ω u v)
      (∑ j ∈ s, (-((v j - u j) * lam) * Real.sin (lam * t) - u j * ω j * Real.sin (ω j * t)))
      t := by
  change HasDerivAt
    (fun x ↦ ∑ j ∈ s, ((v j - u j) * Real.cos (lam * x) + u j * Real.cos (ω j * x))) _ t
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  convert ((hasDerivAt_cos_mul lam t).const_mul (v j - u j)).add
    ((hasDerivAt_cos_mul (ω j) t).const_mul (u j)) using 1; ring

/-- Continuity of `PaperLib.ODE.multiCosineHarmonicSol` on `ℝ`. -/
theorem continuous_multiCosineHarmonicSol (s : Finset ι) (lam : ℝ) (ω u v : ι → ℝ) :
    Continuous (multiCosineHarmonicSol s lam ω u v) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_multiCosineHarmonicSol s lam ω u v t).continuousAt

/-- Global existence of the multi-frequency cosine superposition whenever
`u j * (ω j ^ 2 - lam ^ 2) = f j` for all `j ∈ s` (valid for all `lam : ℝ`, including `lam = 0`). -/
theorem isForcedHarmonicSol_multiCosineHarmonicSol (s : Finset ι) (lam : ℝ) (ω f u v : ι → ℝ)
    (hu : ∀ j ∈ s, u j * (ω j ^ 2 - lam ^ 2) = f j) :
    IsForcedHarmonicSol lam (fun t ↦ ∑ j ∈ s, f j * Real.cos (ω j * t)) (∑ j ∈ s, v j) 0
      (multiCosineHarmonicSol s lam ω u v) := by
  refine ⟨fun t ↦ ∑ j ∈ s,
      (-((v j - u j) * lam) * Real.sin (lam * t) - u j * ω j * Real.sin (ω j * t)),
    fun t ↦ hasDerivAt_multiCosineHarmonicSol s lam ω u v t, ?_,
    multiCosineHarmonicSol_zero s lam ω u v, by simp⟩
  intro t
  have hsum : HasDerivAt
      (fun x ↦ ∑ j ∈ s,
        (-((v j - u j) * lam) * Real.sin (lam * x) - u j * ω j * Real.sin (ω j * x)))
      (∑ j ∈ s, (-((v j - u j) * lam ^ 2) * Real.cos (lam * t) -
        u j * ω j ^ 2 * Real.cos (ω j * t))) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    convert ((hasDerivAt_sin_mul lam t).const_mul (-((v j - u j) * lam))).sub
      ((hasDerivAt_sin_mul (ω j) t).const_mul (u j * ω j)) using 1; ring
  convert hsum using 1
  unfold multiCosineHarmonicSol
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [← hu j hj]; ring

/-- Non-resonant global existence with canonical `PaperLib.ODE.harmonicModalCoeff` amplitudes
whenever `ω j ^ 2 ≠ lam ^ 2` for all `j ∈ s`. -/
theorem isForcedHarmonicSol_multiCosineHarmonicSol_of_ne (s : Finset ι) (lam : ℝ)
    (ω f v : ι → ℝ) (hω : ∀ j ∈ s, ω j ^ 2 ≠ lam ^ 2) :
    IsForcedHarmonicSol lam (fun t ↦ ∑ j ∈ s, f j * Real.cos (ω j * t)) (∑ j ∈ s, v j) 0
      (multiCosineHarmonicSol s lam ω (fun j ↦ harmonicModalCoeff lam (ω j) (f j)) v) :=
  isForcedHarmonicSol_multiCosineHarmonicSol s lam ω f _ v
    fun j hj ↦ harmonicModalCoeff_mul_sub_sq (hω j hj)

/-- Global uniqueness pinning any solution of the multi-frequency cosine forced harmonic
oscillator IVP on `ℝ` to `PaperLib.ODE.multiCosineHarmonicSol`. -/
theorem eq_multiCosineHarmonicSol_of_isForcedHarmonicSol (s : Finset ι) (lam : ℝ)
    (ω f u v : ι → ℝ) {y : ℝ → ℝ} (hu : ∀ j ∈ s, u j * (ω j ^ 2 - lam ^ 2) = f j)
    (hy : IsForcedHarmonicSol lam (fun t ↦ ∑ j ∈ s, f j * Real.cos (ω j * t))
      (∑ j ∈ s, v j) 0 y) : y = multiCosineHarmonicSol s lam ω u v :=
  hy.eq_of_isForcedHarmonicSol (isForcedHarmonicSol_multiCosineHarmonicSol s lam ω f u v hu)

/-- Non-resonant global uniqueness pinning any solution on `ℝ` to
`PaperLib.ODE.multiCosineHarmonicSol` with canonical `PaperLib.ODE.harmonicModalCoeff`
amplitudes. -/
theorem eq_multiCosineHarmonicSol_of_isForcedHarmonicSol_of_ne (s : Finset ι) (lam : ℝ)
    (ω f v : ι → ℝ) {y : ℝ → ℝ} (hω : ∀ j ∈ s, ω j ^ 2 ≠ lam ^ 2)
    (hy : IsForcedHarmonicSol lam (fun t ↦ ∑ j ∈ s, f j * Real.cos (ω j * t))
      (∑ j ∈ s, v j) 0 y) :
    y = multiCosineHarmonicSol s lam ω (fun j ↦ harmonicModalCoeff lam (ω j) (f j)) v :=
  hy.eq_of_isForcedHarmonicSol (isForcedHarmonicSol_multiCosineHarmonicSol_of_ne s lam ω f v hω)

/-- Interval uniqueness pinning any solution of the multi-frequency cosine forced harmonic
oscillator IVP on `[0, T]` to `PaperLib.ODE.multiCosineHarmonicSol`. -/
theorem eqOn_multiCosineHarmonicSol_of_isForcedHarmonicSolOn (s : Finset ι) (T lam : ℝ)
    (ω f u v : ι → ℝ) {y : ℝ → ℝ} (hu : ∀ j ∈ s, u j * (ω j ^ 2 - lam ^ 2) = f j)
    (hy : IsForcedHarmonicSolOn (Set.Icc 0 T) lam
      (fun t ↦ ∑ j ∈ s, f j * Real.cos (ω j * t)) (∑ j ∈ s, v j) 0 y) :
    Set.EqOn y (multiCosineHarmonicSol s lam ω u v) (Set.Icc 0 T) :=
  hy.eqOn_Icc ((isForcedHarmonicSol_multiCosineHarmonicSol s lam ω f u v hu).on (Set.Icc 0 T)
    hy.left)

/-- Non-resonant interval uniqueness pinning any solution on `[0, T]` to
`PaperLib.ODE.multiCosineHarmonicSol` with canonical `PaperLib.ODE.harmonicModalCoeff`
amplitudes. -/
theorem eqOn_multiCosineHarmonicSol_of_isForcedHarmonicSolOn_of_ne (s : Finset ι) (T lam : ℝ)
    (ω f v : ι → ℝ) {y : ℝ → ℝ} (hω : ∀ j ∈ s, ω j ^ 2 ≠ lam ^ 2)
    (hy : IsForcedHarmonicSolOn (Set.Icc 0 T) lam
      (fun t ↦ ∑ j ∈ s, f j * Real.cos (ω j * t)) (∑ j ∈ s, v j) 0 y) :
    Set.EqOn y
      (multiCosineHarmonicSol s lam ω (fun j ↦ harmonicModalCoeff lam (ω j) (f j)) v)
      (Set.Icc 0 T) :=
  hy.eqOn_Icc ((isForcedHarmonicSol_multiCosineHarmonicSol_of_ne s lam ω f v hω).on (Set.Icc 0 T)
    hy.left)

end MultiCosine

/-! ### 4. Free Normal-Mode Motion in Real Normed Vector Spaces -/

section NormalModeAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Free normal-mode motion at eigenfrequency `ω` with initial position `x` and initial velocity
`y` in a real vector space `E`, defined uniformly for all `ω : ℝ` by
`cos (ω * t) • x + (t * Real.sinc (ω * t)) • y`. -/
noncomputable def normalModeMotion (ω : ℝ) (x y : E) (t : ℝ) : E :=
  Real.cos (ω * t) • x + (t * Real.sinc (ω * t)) • y

/-- Evaluation of `PaperLib.ODE.normalModeMotion` at `t = 0`. -/
@[simp, grind =]
theorem normalModeMotion_apply_zero (ω : ℝ) (x y : E) : normalModeMotion ω x y 0 = x := by
  simp [normalModeMotion]

/-- Degenerate free-particle evaluation of `PaperLib.ODE.normalModeMotion` at `ω = 0`. -/
theorem normalModeMotion_zero_left (x y : E) (t : ℝ) :
    normalModeMotion 0 x y t = x + t • y := by
  simp [normalModeMotion, Real.sinc_zero]

/-- Explicit trigonometric formula for `PaperLib.ODE.normalModeMotion` when `ω ≠ 0`. -/
theorem normalModeMotion_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (x y : E) (t : ℝ) :
    normalModeMotion ω x y t = Real.cos (ω * t) • x + (Real.sin (ω * t) / ω) • y := by
  unfold normalModeMotion
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hω ht)]
    have hmul : t * (Real.sin (ω * t) / (ω * t)) = Real.sin (ω * t) / ω := by
      field_simp
    rw [hmul]

/-- Additivity of `PaperLib.ODE.normalModeMotion` in the initial state `(x, y)`. -/
theorem normalModeMotion_add (ω : ℝ) (x₁ y₁ x₂ y₂ : E) (t : ℝ) :
    normalModeMotion ω (x₁ + x₂) (y₁ + y₂) t =
      normalModeMotion ω x₁ y₁ t + normalModeMotion ω x₂ y₂ t := by
  simp only [normalModeMotion, smul_add]
  abel

/-- Scalar homogeneity of `PaperLib.ODE.normalModeMotion` in the initial state `(x, y)`. -/
theorem normalModeMotion_smul (ω c : ℝ) (x y : E) (t : ℝ) :
    normalModeMotion ω (c • x) (c • y) t = c • normalModeMotion ω x y t := by
  simp only [normalModeMotion, smul_add, smul_comm _ c]

end NormalModeAlgebra

section NormalModeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First derivative of `PaperLib.ODE.normalModeMotion` at every `t : ℝ`, valid uniformly for all
`ω : ℝ` (including `ω = 0`). -/
theorem hasDerivAt_normalModeMotion (ω : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (normalModeMotion ω x y) (normalModeMotion ω y (-(ω ^ 2) • x) t) t := by
  by_cases hω : ω = 0
  · subst hω
    have hfun : normalModeMotion 0 x y = fun s ↦ x + s • y :=
      funext (normalModeMotion_zero_left x y)
    rw [hfun, normalModeMotion_zero_left]
    have hd : HasDerivAt (fun s : ℝ ↦ x + s • y) ((1 : ℝ) • y) t :=
      ((hasDerivAt_id t).smul_const y).const_add x
    simpa using hd
  · have hfun : normalModeMotion ω x y =
        fun s ↦ Real.cos (ω * s) • x + (Real.sin (ω * s) / ω) • y :=
      funext (normalModeMotion_of_ne_zero hω x y)
    rw [hfun, normalModeMotion_of_ne_zero hω]
    have h1 : HasDerivAt (fun s ↦ Real.cos (ω * s) • x) ((-ω * Real.sin (ω * t)) • x) t :=
      (hasDerivAt_cos_mul ω t).smul_const x
    have h2s : HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
      convert (hasDerivAt_sin_mul ω t).div_const ω using 1
      field_simp
    have h2 : HasDerivAt (fun s ↦ (Real.sin (ω * s) / ω) • y) (Real.cos (ω * t) • y) t :=
      h2s.smul_const y
    convert h1.add h2 using 1
    rw [add_comm, smul_smul]
    congr 1
    have hsc : Real.sin (ω * t) / ω * -(ω ^ 2) = -ω * Real.sin (ω * t) := by
      field_simp
    rw [hsc]

/-- Second-order eigenmode ODE identity for `PaperLib.ODE.normalModeMotion` when `A x = -ω^2 • x`
and `A y = -ω^2 • y`. -/
theorem hasDerivAt_normalModeMotion_of_apply_eq {A : E →L[ℝ] E} {ω : ℝ} {x y : E}
    (hx : A x = -(ω ^ 2) • x) (hy : A y = -(ω ^ 2) • y) (t : ℝ) :
    HasDerivAt (normalModeMotion ω y (-(ω ^ 2) • x)) (A (normalModeMotion ω x y t)) t := by
  convert hasDerivAt_normalModeMotion ω y (-(ω ^ 2) • x) t using 1
  unfold normalModeMotion
  rw [map_add, map_smul, map_smul, hx, hy]

/-- Global uniqueness for the second-order linear ODE `u'' = A u` in a real normed vector space,
proved via reduction to the first-order system on `E × E` and Gronwall's inequality. -/
theorem eq_of_hasDerivAt_of_hasDerivAt_apply {A : E →L[ℝ] E} {u u' w w' : ℝ → E}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (A (u t)) t)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (A (w t)) t)
    {t₀ : ℝ} (h₀ : u t₀ = w t₀) (h₀' : u' t₀ = w' t₀) : u = w := by
  let d : ℝ → E := u - w
  let d' : ℝ → E := u' - w'
  have hd : ∀ t, HasDerivAt d (d' t) t := fun t ↦ (hu t).sub (hw t)
  have hd' : ∀ t, HasDerivAt d' (A (d t)) t := fun t ↦ by
    simpa [d, d', map_sub] using (hu' t).sub (hw' t)
  let z : ℝ → E × E := fun t ↦ (d t, d' t)
  let L : (E × E) →L[ℝ] (E × E) :=
    (ContinuousLinearMap.snd ℝ E E).prod (A.comp (ContinuousLinearMap.fst ℝ E E))
  have hz : ∀ t, HasDerivAt z (L (z t)) t := fun t ↦ (hd t).prodMk (hd' t)
  have hz0 : z t₀ = 0 := Prod.ext (sub_eq_zero.mpr h₀) (sub_eq_zero.mpr h₀')
  ext t
  suffices hzt : z t = 0 from sub_eq_zero.mp (congrArg Prod.fst hzt)
  by_cases ht : t₀ ≤ t
  · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun s _ ↦ (hz s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hz s).hasDerivWithinAt) hz0
      (fun s _ ↦ L.le_opNorm (z s)) t ⟨ht, le_rfl⟩
  · have hle : -t₀ ≤ -t := neg_le_neg (le_of_not_ge ht)
    let zRev : ℝ → E × E := z ∘ Neg.neg
    have hzRev : ∀ s, HasDerivAt zRev (-L (zRev s)) s := fun s ↦ by
      convert (hz (-s)).scomp s (hasDerivAt_neg s) using 1
      simp [zRev]
    have hrev0 : zRev (-t₀) = 0 := by simp [zRev, hz0]
    have hrevt : zRev (-t) = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun s _ ↦ (hzRev s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hzRev s).hasDerivWithinAt) hrev0
      (fun s _ ↦ by simpa only [norm_neg] using L.le_opNorm (zRev s)) (-t) ⟨hle, le_rfl⟩
    simpa [zRev] using hrevt

end NormalModeAnalysis

/-! ### 5. Forced Off-Resonant, Secular Resonant, and Multi-Mode Resonance Waves -/

/-- Off-resonant forced modal wave solving `y'' + ωr^2 y = c1 * cos (ω * t) + c2 * sin (ω * t)`
with zero initial data `y(0) = 0`, `y'(0) = 0` when `ωr ≠ 0` and `ωr^2 ≠ ω^2`. -/
@[expose]
noncomputable def offResonantModalWave (ωr ω c1 c2 : ℝ) (t : ℝ) : ℝ :=
  (1 / (ωr ^ 2 - ω ^ 2)) *
    (c1 * (Real.cos (ω * t) - Real.cos (ωr * t)) +
      c2 * (Real.sin (ω * t) - (ω / ωr) * Real.sin (ωr * t)))

/-- Vanishing of `PaperLib.ODE.offResonantModalWave` at `t = 0`. -/
@[simp, grind =]
theorem offResonantModalWave_zero (ωr ω c1 c2 : ℝ) :
    offResonantModalWave ωr ω c1 c2 0 = 0 := by
  simp [offResonantModalWave]

/-- Scalar homogeneity of `PaperLib.ODE.offResonantModalWave` in `(c1, c2)`. -/
theorem offResonantModalWave_smul (ωr ω a c1 c2 t : ℝ) :
    offResonantModalWave ωr ω (a * c1) (a * c2) t = a * offResonantModalWave ωr ω c1 c2 t := by
  unfold offResonantModalWave
  ring

/-- Additivity of `PaperLib.ODE.offResonantModalWave` in `(c1, c2)`. -/
theorem offResonantModalWave_add (ωr ω c1 c2 d1 d2 t : ℝ) :
    offResonantModalWave ωr ω (c1 + d1) (c2 + d2) t =
      offResonantModalWave ωr ω c1 c2 t + offResonantModalWave ωr ω d1 d2 t := by
  unfold offResonantModalWave
  ring

/-- First derivative of `PaperLib.ODE.offResonantModalWave` when `ωr ≠ 0` and `ωr^2 ≠ ω^2`. -/
theorem hasDerivAt_offResonantModalWave {ωr ω : ℝ} (hωr : ωr ≠ 0) (hres : ωr ^ 2 ≠ ω ^ 2)
    (c1 c2 t : ℝ) :
    HasDerivAt (offResonantModalWave ωr ω c1 c2)
      ((1 / (ωr ^ 2 - ω ^ 2)) *
        (c1 * (ωr * Real.sin (ωr * t) - ω * Real.sin (ω * t)) +
          c2 * ω * (Real.cos (ω * t) - Real.cos (ωr * t)))) t := by
  unfold offResonantModalWave
  have h1 : HasDerivAt (fun s ↦ Real.cos (ω * s) - Real.cos (ωr * s))
      (ωr * Real.sin (ωr * t) - ω * Real.sin (ω * t)) t := by
    convert (hasDerivAt_cos_mul ω t).sub (hasDerivAt_cos_mul ωr t) using 1
    ring
  have h2 : HasDerivAt (fun s ↦ Real.sin (ω * s) - (ω / ωr) * Real.sin (ωr * s))
      (ω * (Real.cos (ω * t) - Real.cos (ωr * t))) t := by
    convert (hasDerivAt_sin_mul ω t).sub ((hasDerivAt_sin_mul ωr t).const_mul (ω / ωr)) using 1
    field_simp
  have hne : ωr ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres
  convert ((h1.const_mul c1).add (h2.const_mul c2)).const_mul (1 / (ωr ^ 2 - ω ^ 2)) using 1
  field_simp [hne]

/-- Vanishing of the initial velocity of `PaperLib.ODE.offResonantModalWave` when `ωr ≠ 0` and
`ωr^2 ≠ ω^2`. -/
theorem deriv_offResonantModalWave_zero {ωr ω : ℝ} (hωr : ωr ≠ 0) (hres : ωr ^ 2 ≠ ω ^ 2)
    (c1 c2 : ℝ) :
    deriv (offResonantModalWave ωr ω c1 c2) 0 = 0 := by
  simpa using (hasDerivAt_offResonantModalWave hωr hres c1 c2 0).deriv

/-- Under `ωr ≠ 0` and `ωr^2 ≠ ω^2`, `PaperLib.ODE.offResonantModalWave` solves the forced
harmonic oscillator IVP with forcing `t ↦ -(c1 * cos (ω * t) + c2 * sin (ω * t))` and zero initial
data. -/
theorem isForcedHarmonicSol_offResonantModalWave {ωr ω : ℝ} (hωr : ωr ≠ 0)
    (hres : ωr ^ 2 ≠ ω ^ 2) (c1 c2 : ℝ) :
    IsForcedHarmonicSol ωr (fun t ↦ -(c1 * Real.cos (ω * t) + c2 * Real.sin (ω * t))) 0 0
      (offResonantModalWave ωr ω c1 c2) := by
  refine ⟨fun t ↦ (1 / (ωr ^ 2 - ω ^ 2)) *
      (c1 * (ωr * Real.sin (ωr * t) - ω * Real.sin (ω * t)) +
        c2 * ω * (Real.cos (ω * t) - Real.cos (ωr * t))),
    fun t ↦ hasDerivAt_offResonantModalWave hωr hres c1 c2 t, ?_,
    offResonantModalWave_zero ωr ω c1 c2, by simp⟩
  intro t
  have h1 : HasDerivAt (fun s ↦ ωr * Real.sin (ωr * s) - ω * Real.sin (ω * s))
      (ωr ^ 2 * Real.cos (ωr * t) - ω ^ 2 * Real.cos (ω * t)) t := by
    convert ((hasDerivAt_sin_mul ωr t).const_mul ωr).sub
      ((hasDerivAt_sin_mul ω t).const_mul ω) using 1
    ring
  have h2 : HasDerivAt (fun s ↦ Real.cos (ω * s) - Real.cos (ωr * s))
      (ωr * Real.sin (ωr * t) - ω * Real.sin (ω * t)) t := by
    convert (hasDerivAt_cos_mul ω t).sub (hasDerivAt_cos_mul ωr t) using 1
    ring
  have hdd : HasDerivAt
      (fun s ↦ (1 / (ωr ^ 2 - ω ^ 2)) *
        (c1 * (ωr * Real.sin (ωr * s) - ω * Real.sin (ω * s)) +
          c2 * ω * (Real.cos (ω * s) - Real.cos (ωr * s))))
      ((1 / (ωr ^ 2 - ω ^ 2)) *
        (c1 * (ωr ^ 2 * Real.cos (ωr * t) - ω ^ 2 * Real.cos (ω * t)) +
          c2 * ω * (ωr * Real.sin (ωr * t) - ω * Real.sin (ω * t)))) t :=
    ((h1.const_mul c1).add (h2.const_mul (c2 * ω))).const_mul (1 / (ωr ^ 2 - ω ^ 2))
  convert hdd using 1
  have hne : ωr ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres
  unfold offResonantModalWave
  field_simp
  ring

/-- Secular resonant modal wave solving `y'' + ω^2 y = c1 * cos (ω * t) + c2 * sin (ω * t)`
with zero initial data `y(0) = 0`, `y'(0) = 0` when `ω ≠ 0`. -/
@[expose]
noncomputable def secularModalWave (ω c1 c2 : ℝ) (t : ℝ) : ℝ :=
  (c1 / (2 * ω)) * t * Real.sin (ω * t) +
    (c2 / (2 * ω ^ 2)) * (Real.sin (ω * t) - ω * t * Real.cos (ω * t))

/-- Vanishing of `PaperLib.ODE.secularModalWave` at `t = 0`. -/
@[simp, grind =]
theorem secularModalWave_zero (ω c1 c2 : ℝ) : secularModalWave ω c1 c2 0 = 0 := by
  simp [secularModalWave]

private lemma hasDerivAt_mul_sin_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ s * Real.sin (ω * s))
      (Real.sin (ω * t) + ω * t * Real.cos (ω * t)) t := by
  convert (hasDerivAt_id' t).mul (hasDerivAt_sin_mul ω t) using 1
  ring

private lemma hasDerivAt_mul_cos_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ s * Real.cos (ω * s))
      (Real.cos (ω * t) - ω * t * Real.sin (ω * t)) t := by
  convert (hasDerivAt_id' t).mul (hasDerivAt_cos_mul ω t) using 1
  ring

/-- First derivative of `PaperLib.ODE.secularModalWave` when `ω ≠ 0`. -/
theorem hasDerivAt_secularModalWave {ω : ℝ} (hω : ω ≠ 0) (c1 c2 t : ℝ) :
    HasDerivAt (secularModalWave ω c1 c2)
      ((c1 / (2 * ω)) * (Real.sin (ω * t) + ω * t * Real.cos (ω * t)) +
        (c2 / 2) * t * Real.sin (ω * t)) t := by
  unfold secularModalWave
  have h1 : HasDerivAt (fun s ↦ (c1 / (2 * ω)) * s * Real.sin (ω * s))
      ((c1 / (2 * ω)) * (Real.sin (ω * t) + ω * t * Real.cos (ω * t))) t := by
    convert (hasDerivAt_mul_sin_mul ω t).const_mul (c1 / (2 * ω)) using 1
    ring_nf
  have h2 : HasDerivAt
      (fun s ↦ (c2 / (2 * ω ^ 2)) * (Real.sin (ω * s) - ω * s * Real.cos (ω * s)))
      ((c2 / 2) * t * Real.sin (ω * t)) t := by
    have hs : HasDerivAt (fun s ↦ Real.sin (ω * s) - ω * s * Real.cos (ω * s))
        (ω ^ 2 * t * Real.sin (ω * t)) t := by
      have hraw := (hasDerivAt_sin_mul ω t).fun_sub ((hasDerivAt_mul_cos_mul ω t).const_mul ω)
      have hfn : (fun s ↦ Real.sin (ω * s) - ω * (s * Real.cos (ω * s))) =
          fun s ↦ Real.sin (ω * s) - ω * s * Real.cos (ω * s) := by
        ext s; ring
      rw [hfn] at hraw
      convert hraw using 1
      ring
    convert hs.const_mul (c2 / (2 * ω ^ 2)) using 1
    field_simp
  exact h1.add h2

/-- Under `ω ≠ 0`, `PaperLib.ODE.secularModalWave` solves the resonant forced harmonic oscillator
IVP with forcing `t ↦ -(c1 * cos (ω * t) + c2 * sin (ω * t))` and zero initial data. -/
theorem isForcedHarmonicSol_secularModalWave {ω : ℝ} (hω : ω ≠ 0) (c1 c2 : ℝ) :
    IsForcedHarmonicSol ω (fun t ↦ -(c1 * Real.cos (ω * t) + c2 * Real.sin (ω * t))) 0 0
      (secularModalWave ω c1 c2) := by
  refine ⟨fun t ↦ (c1 / (2 * ω)) * (Real.sin (ω * t) + ω * t * Real.cos (ω * t)) +
      (c2 / 2) * t * Real.sin (ω * t),
    fun t ↦ hasDerivAt_secularModalWave hω c1 c2 t, ?_, secularModalWave_zero ω c1 c2, by simp⟩
  intro t
  have h1 : HasDerivAt
      (fun s ↦ (c1 / (2 * ω)) * (Real.sin (ω * s) + ω * s * Real.cos (ω * s)))
      ((c1 / (2 * ω)) * (2 * ω * Real.cos (ω * t) - ω ^ 2 * t * Real.sin (ω * t))) t := by
    have hs : HasDerivAt (fun s ↦ Real.sin (ω * s) + ω * s * Real.cos (ω * s))
        (2 * ω * Real.cos (ω * t) - ω ^ 2 * t * Real.sin (ω * t)) t := by
      have hraw := (hasDerivAt_sin_mul ω t).fun_add ((hasDerivAt_mul_cos_mul ω t).const_mul ω)
      have hfn : (fun s ↦ Real.sin (ω * s) + ω * (s * Real.cos (ω * s))) =
          fun s ↦ Real.sin (ω * s) + ω * s * Real.cos (ω * s) := by
        ext s; ring
      rw [hfn] at hraw
      convert hraw using 1
      ring
    exact hs.const_mul (c1 / (2 * ω))
  have h2 : HasDerivAt (fun s ↦ (c2 / 2) * s * Real.sin (ω * s))
      ((c2 / 2) * (Real.sin (ω * t) + ω * t * Real.cos (ω * t))) t := by
    have hraw := (hasDerivAt_mul_sin_mul ω t).const_mul (c2 / 2)
    have hfn : (fun s ↦ (c2 / 2) * (s * Real.sin (ω * s))) =
        fun s ↦ (c2 / 2) * s * Real.sin (ω * s) := by
      ext s; ring
    rw [hfn] at hraw
    exact hraw
  convert h1.add h2 using 1
  unfold secularModalWave
  field_simp
  ring

/-- Quarter-period evaluation of `PaperLib.ODE.secularModalWave` at `t = π / (2 * ω)`. -/
theorem secularModalWave_quarterPeriod {ω : ℝ} (hω : ω ≠ 0) (c1 c2 : ℝ) :
    secularModalWave ω c1 c2 (Real.pi / (2 * ω)) =
      c1 * Real.pi / (4 * ω ^ 2) + c2 / (2 * ω ^ 2) := by
  unfold secularModalWave
  have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp
  rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two]
  field_simp
  ring

/-- Full-period evaluation of `PaperLib.ODE.secularModalWave` at `t = 2 * π / ω`. -/
theorem secularModalWave_fullPeriod {ω : ℝ} (hω : ω ≠ 0) (c1 c2 : ℝ) :
    secularModalWave ω c1 c2 (2 * Real.pi / ω) = -(c2 * Real.pi / ω ^ 2) := by
  unfold secularModalWave
  have harg : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp
  rw [harg, Real.sin_two_pi, Real.cos_two_pi]
  field_simp
  ring

/-- Unbounded secular growth: whenever `ω ≠ 0` and `(c1, c2) ≠ (0, 0)`,
`PaperLib.ODE.secularModalWave` takes arbitrarily large values. -/
theorem secularModalWave_unbounded {ω c1 c2 : ℝ} (hω : ω ≠ 0) (hc : c1 ≠ 0 ∨ c2 ≠ 0) (M : ℝ) :
    ∃ t : ℝ, M < |secularModalWave ω c1 c2 t| := by
  rcases hc with hc1 | hc2
  · have hpos : 0 < |c1| * Real.pi / ω ^ 2 := by
      have hcabs : 0 < |c1| := abs_pos.mpr hc1
      have hωsq : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
      positivity
    obtain ⟨k, hk⟩ := exists_nat_gt ((|M| + |c2 / (2 * ω ^ 2)| + |c1 * Real.pi / (4 * ω ^ 2)|) /
      (|c1| * Real.pi / ω ^ 2))
    refine ⟨(2 * (k : ℝ) * Real.pi + Real.pi / 2) / ω, ?_⟩
    have harg : ω * ((2 * (k : ℝ) * Real.pi + Real.pi / 2) / ω) =
        Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      field_simp; ring
    have hval : secularModalWave ω c1 c2 ((2 * (k : ℝ) * Real.pi + Real.pi / 2) / ω) =
        (k : ℝ) * (c1 * Real.pi / ω ^ 2) +
          (c1 * Real.pi / (4 * ω ^ 2) + c2 / (2 * ω ^ 2)) := by
      unfold secularModalWave
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
        Real.sin_pi_div_two, Real.cos_pi_div_two]
      field_simp
      ring
    rw [hval]
    have hmul : |M| + |c2 / (2 * ω ^ 2)| + |c1 * Real.pi / (4 * ω ^ 2)| <
        (k : ℝ) * (|c1| * Real.pi / ω ^ 2) := (div_lt_iff₀ hpos).mp hk
    have hlead : |(k : ℝ) * (c1 * Real.pi / ω ^ 2)| = (k : ℝ) * (|c1| * Real.pi / ω ^ 2) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_pos Real.pi_pos, abs_of_pos (sq_pos_of_ne_zero hω)]
    have htri : |(k : ℝ) * (c1 * Real.pi / ω ^ 2)| -
        |c1 * Real.pi / (4 * ω ^ 2) + c2 / (2 * ω ^ 2)| ≤
        |(k : ℝ) * (c1 * Real.pi / ω ^ 2) +
          (c1 * Real.pi / (4 * ω ^ 2) + c2 / (2 * ω ^ 2))| := by
      have h := abs_sub_abs_le_abs_sub
        ((k : ℝ) * (c1 * Real.pi / ω ^ 2))
        (-(c1 * Real.pi / (4 * ω ^ 2) + c2 / (2 * ω ^ 2)))
      rw [sub_neg_eq_add, abs_neg] at h
      exact h
    have hrest : |c1 * Real.pi / (4 * ω ^ 2) + c2 / (2 * ω ^ 2)| ≤
        |c1 * Real.pi / (4 * ω ^ 2)| + |c2 / (2 * ω ^ 2)| := abs_add_le _ _
    linarith [le_abs_self M]
  · have hpos : 0 < |c2| * Real.pi / ω ^ 2 := by
      have hcabs : 0 < |c2| := abs_pos.mpr hc2
      have hωsq : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
      positivity
    obtain ⟨k, hk⟩ := exists_nat_gt (|M| / (|c2| * Real.pi / ω ^ 2))
    refine ⟨(2 * (k : ℝ) * Real.pi) / ω, ?_⟩
    have harg : ω * ((2 * (k : ℝ) * Real.pi) / ω) = (k : ℝ) * (2 * Real.pi) := by
      field_simp
    have hval : secularModalWave ω c1 c2 ((2 * (k : ℝ) * Real.pi) / ω) =
        -((k : ℝ) * (c2 * Real.pi / ω ^ 2)) := by
      unfold secularModalWave
      have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
        simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 k
      have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
        simpa only [zero_add, Real.cos_zero] using Real.cos_add_nat_mul_two_pi 0 k
      rw [harg, hsin, hcos]
      field_simp
      ring
    rw [hval, abs_neg, abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos Real.pi_pos, abs_of_pos (sq_pos_of_ne_zero hω)]
    have hmul : |M| < (k : ℝ) * (|c2| * Real.pi / ω ^ 2) := (div_lt_iff₀ hpos).mp hk
    linarith [le_abs_self M]

section MultiMode

variable {ι P : Type*}

/-- Spatially superposed multi-mode off-resonant wave
`∑ j ∈ s, offResonantModalWave (ωr j) ω (c1 j) (c2 j) t * φ j p`. -/
@[expose]
noncomputable def multiModeResonanceWave (s : Finset ι) (ωr : ι → ℝ) (ω : ℝ)
    (c1 c2 : ι → ℝ) (φ : ι → P → ℝ) (p : P) (t : ℝ) : ℝ :=
  ∑ j ∈ s, offResonantModalWave (ωr j) ω (c1 j) (c2 j) t * φ j p

/-- Vanishing of `PaperLib.ODE.multiModeResonanceWave` on the empty index set. -/
@[simp, grind =]
theorem multiModeResonanceWave_empty (ωr : ι → ℝ) (ω : ℝ) (c1 c2 : ι → ℝ)
    (φ : ι → P → ℝ) (p : P) (t : ℝ) :
    multiModeResonanceWave (∅ : Finset ι) ωr ω c1 c2 φ p t = 0 := by
  simp [multiModeResonanceWave]

/-- Vanishing of `PaperLib.ODE.multiModeResonanceWave` at `t = 0`. -/
@[simp, grind =]
theorem multiModeResonanceWave_zero_time (s : Finset ι) (ωr : ι → ℝ) (ω : ℝ) (c1 c2 : ι → ℝ)
    (φ : ι → P → ℝ) (p : P) :
    multiModeResonanceWave s ωr ω c1 c2 φ p 0 = 0 := by
  simp [multiModeResonanceWave]

/-- Scalar homogeneity of `PaperLib.ODE.multiModeResonanceWave` in `(c1, c2)`. -/
theorem multiModeResonanceWave_smul_coeff (s : Finset ι) (ωr : ι → ℝ) (ω a : ℝ)
    (c1 c2 : ι → ℝ) (φ : ι → P → ℝ) (p : P) (t : ℝ) :
    multiModeResonanceWave s ωr ω (fun j ↦ a * c1 j) (fun j ↦ a * c2 j) φ p t =
      a * multiModeResonanceWave s ωr ω c1 c2 φ p t := by
  unfold multiModeResonanceWave
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [offResonantModalWave_smul]
  ring

/-- Additivity of `PaperLib.ODE.multiModeResonanceWave` in `(c1, c2)`. -/
theorem multiModeResonanceWave_add_coeff (s : Finset ι) (ωr : ι → ℝ) (ω : ℝ)
    (c1 c2 d1 d2 : ι → ℝ) (φ : ι → P → ℝ) (p : P) (t : ℝ) :
    multiModeResonanceWave s ωr ω (fun j ↦ c1 j + d1 j) (fun j ↦ c2 j + d2 j) φ p t =
      multiModeResonanceWave s ωr ω c1 c2 φ p t +
        multiModeResonanceWave s ωr ω d1 d2 φ p t := by
  unfold multiModeResonanceWave
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [offResonantModalWave_add, add_mul]

/-- Explicit time derivative of `PaperLib.ODE.multiModeResonanceWave` when `ωr j ≠ 0` and
`ωr j ^ 2 ≠ ω ^ 2` for all `j ∈ s`. -/
theorem hasDerivAt_multiModeResonanceWave {s : Finset ι} {ωr : ι → ℝ} {ω : ℝ}
    (hωr : ∀ j ∈ s, ωr j ≠ 0) (hres : ∀ j ∈ s, ωr j ^ 2 ≠ ω ^ 2)
    (c1 c2 : ι → ℝ) (φ : ι → P → ℝ) (p : P) (t : ℝ) :
    HasDerivAt (multiModeResonanceWave s ωr ω c1 c2 φ p)
      (∑ j ∈ s,
        (1 / (ωr j ^ 2 - ω ^ 2)) *
          (c1 j * (ωr j * Real.sin (ωr j * t) - ω * Real.sin (ω * t)) +
            c2 j * ω * (Real.cos (ω * t) - Real.cos (ωr j * t))) * φ j p) t := by
  change HasDerivAt
    (fun x ↦ ∑ j ∈ s, offResonantModalWave (ωr j) ω (c1 j) (c2 j) x * φ j p) _ t
  exact HasDerivAt.fun_sum fun j hj ↦
    (hasDerivAt_offResonantModalWave (hωr j hj) (hres j hj) (c1 j) (c2 j) t).mul_const (φ j p)

/-- Normalized scale invariance of `PaperLib.ODE.multiModeResonanceWave` under nonzero common
forcing scaling `a ≠ 0` and nonzero reference amplitude. -/
theorem multiModeResonanceWave_normalized_scale_invariant (s : Finset ι) (ωr : ι → ℝ) (ω : ℝ)
    (c1 c2 : ι → ℝ) (φ : ι → P → ℝ) {a : ℝ} (ha : a ≠ 0) (p p₀ : P) (t t₀ : ℝ)
    (hne : multiModeResonanceWave s ωr ω c1 c2 φ p₀ t₀ ≠ 0) :
    multiModeResonanceWave s ωr ω (fun j ↦ a * c1 j) (fun j ↦ a * c2 j) φ p t /
        multiModeResonanceWave s ωr ω (fun j ↦ a * c1 j) (fun j ↦ a * c2 j) φ p₀ t₀ =
      multiModeResonanceWave s ωr ω c1 c2 φ p t /
        multiModeResonanceWave s ωr ω c1 c2 φ p₀ t₀ := by
  rw [multiModeResonanceWave_smul_coeff, multiModeResonanceWave_smul_coeff,
    div_eq_div_iff (mul_ne_zero ha hne) hne]
  ring

end MultiMode

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

-- Positive `Fin 2` multi-frequency witness at degenerate eigenfrequency `lam = 0`.
example :
    let ω : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 9
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else -1
    IsForcedHarmonicSol 0 (fun t ↦ ∑ j : Fin 2, f j * Real.cos (ω j * t)) (∑ j : Fin 2, v j) 0
      (multiCosineHarmonicSol Finset.univ 0 ω
        (fun j ↦ harmonicModalCoeff 0 (ω j) (f j)) v) := by
  refine isForcedHarmonicSol_multiCosineHarmonicSol_of_ne Finset.univ 0 _ _ _ fun j _ ↦ ?_
  fin_cases j <;> norm_num

-- Positive `Fin 2` multi-frequency witness at nonzero eigenfrequency `lam = 2`.
example :
    let ω : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 5
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    IsForcedHarmonicSol 2 (fun t ↦ ∑ j : Fin 2, f j * Real.cos (ω j * t)) (∑ j : Fin 2, v j) 0
      (multiCosineHarmonicSol Finset.univ 2 ω
        (fun j ↦ harmonicModalCoeff 2 (ω j) (f j)) v) := by
  refine isForcedHarmonicSol_multiCosineHarmonicSol_of_ne Finset.univ 2 _ _ _ fun j _ ↦ ?_
  fin_cases j <;> norm_num

-- Negative global witness: constant `1` does not solve `y'' + y = 0`, `y(0) = 1`, `y'(0) = 0`.
example : ¬ IsForcedHarmonicSol 1 0 1 0 (fun _ ↦ 1) := by
  rintro ⟨y', hy, hy', -, -⟩
  have hy'_zero : y' = fun _ ↦ 0 := by ext t; exact (hy t).unique (hasDerivAt_const t (1 : ℝ))
  have h1 : HasDerivAt y' 0 0 := by rw [hy'_zero]; exact hasDerivAt_const 0 (0 : ℝ)
  have heq : (0 : ℝ) = -1 ^ 2 * 1 - (0 : ℝ → ℝ) 0 := h1.unique (hy' 0)
  norm_num at heq

-- Negative `[0, 1]` witness: constant `1` does not solve `y'' + y = 0` on `[0, 1]`.
example : ¬ IsForcedHarmonicSolOn (Set.Icc 0 1) 1 0 1 0 (fun _ ↦ 1) := by
  rintro ⟨-, y', hy, hy', -, -⟩
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hy'_eqOn : Set.EqOn y' (fun _ ↦ 0) (Set.Icc 0 1) := fun t ht ↦
    ((hy t ht).derivWithin (hud t ht)).symm.trans
      ((hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)).derivWithin (hud t ht))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : HasDerivWithinAt y' 0 (Set.Icc 0 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 1) (0 : ℝ)).congr hy'_eqOn (hy'_eqOn h0)
  have heq : (0 : ℝ) = -1 ^ 2 * 1 - (0 : ℝ → ℝ) 0 :=
    (h1.derivWithin (hud 0 h0)).symm.trans ((hy' 0 h0).derivWithin (hud 0 h0))
  norm_num at heq

-- Domain-coupling witness: a domain excluding `0` admits no forced harmonic oscillator solution.
example : ¬ IsForcedHarmonicSolOn (Set.Icc 1 2) 1 0 0 999 0 := by
  rintro ⟨h0, -⟩
  norm_num at h0

-- Non-vacuity checks for normal-mode motion, off-resonant, secular, and multi-mode waves.
example : HasDerivAt (normalModeMotion (2 : ℝ) (1 : ℝ) (3 : ℝ))
    (normalModeMotion (2 : ℝ) (3 : ℝ) (-(2 : ℝ) ^ 2 • (1 : ℝ)) 1) 1 :=
  hasDerivAt_normalModeMotion 2 1 3 1

example : IsForcedHarmonicSol 2 (fun t ↦ -(3 * Real.cos (1 * t) + 4 * Real.sin (1 * t))) 0 0
    (offResonantModalWave 2 1 3 4) :=
  isForcedHarmonicSol_offResonantModalWave (by norm_num) (by norm_num) 3 4

example : IsForcedHarmonicSol 2 (fun t ↦ -(1 * Real.cos (2 * t) + 0 * Real.sin (2 * t))) 0 0
    (secularModalWave 2 1 0) :=
  isForcedHarmonicSol_secularModalWave (by norm_num) 1 0

example :
    multiModeResonanceWave (Finset.univ : Finset (Fin 1)) (fun _ ↦ 2) 1 (fun _ ↦ 3)
        (fun _ ↦ 0) (fun _ _ ↦ 1) () (Real.pi / 2) /
      multiModeResonanceWave (Finset.univ : Finset (Fin 1)) (fun _ ↦ 2) 1 (fun _ ↦ 3)
        (fun _ ↦ 0) (fun _ _ ↦ 1) () Real.pi =
    multiModeResonanceWave (Finset.univ : Finset (Fin 1)) (fun _ ↦ 2) 1 (fun _ ↦ 1)
        (fun _ ↦ 0) (fun _ _ ↦ 1) () (Real.pi / 2) /
      multiModeResonanceWave (Finset.univ : Finset (Fin 1)) (fun _ ↦ 2) 1 (fun _ ↦ 1)
        (fun _ ↦ 0) (fun _ _ ↦ 1) () Real.pi := by
  have hne : multiModeResonanceWave (Finset.univ : Finset (Fin 1)) (fun _ ↦ 2) 1
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 1) () Real.pi ≠ 0 := by
    simp only [multiModeResonanceWave, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, offResonantModalWave, one_mul, Real.cos_pi, Real.cos_two_pi, mul_one]
    norm_num
  simpa using multiModeResonanceWave_normalized_scale_invariant Finset.univ (fun _ ↦ 2) 1
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 1) (a := 3) (by norm_num) () () (Real.pi / 2)
    Real.pi hne

end PaperLib.ODE

end
