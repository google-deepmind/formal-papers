/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
public import TauCeti.Analysis.PDE.Wave.DAlembert.Duhamel
public import TauCeti.Analysis.PDE.Wave.DAlembert.Estimates
public import TauCeti.Analysis.PDE.Wave.DAlembert.HalfWave
public import TauCeti.Analysis.PDE.Wave.DAlembert.Propagator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Variable-Speed 1D Wave Equation on Space-Time Rectangles

This module defines classical $C^2$ solutions `Wave1D.IsWave1DSolOn` of the variable-speed
one-dimensional wave equation $\partial_t^2 u = a^2 \partial_x^2 u$ on space-time rectangles
`I ×ˢ Ω ⊆ ℝ × ℝ`, using intrinsic `derivWithin` partial derivatives (`timeDerivWithin`,
`spaceDerivWithin`) so that boundary values and boundary fluxes depend solely on the restriction of
`u` to `I ×ˢ Ω`.

## Main declarations

* `Wave1D.timeDerivWithin`, `Wave1D.spaceDerivWithin`, `Wave1D.IsWave1DSolOn`:
  intrinsic partial derivatives and classical $C^2$ solution predicate on `I ×ˢ Ω`.
* `Wave1D.timeDerivWithin_eq_fderivWithin`, `Wave1D.spaceDerivWithin_eq_fderivWithin`,
  `Wave1D.contDiffOn_timeDerivWithin`, `Wave1D.contDiffOn_spaceDerivWithin`,
  `Wave1D.timeDerivWithin_spaceDerivWithin_eq`: $C^1$ regularity and Schwarz mixed-partial
  symmetry on product rectangles.
* `Wave1D.IsWave1DSolOn.congrOn`, `Wave1D.IsWave1DSolOn.mono`,
  `Wave1D.IsWave1DSolOn.zero`, `Wave1D.IsWave1DSolOn.neg`,
  `Wave1D.IsWave1DSolOn.add`, `Wave1D.IsWave1DSolOn.sub`,
  `Wave1D.IsWave1DSolOn.smul`, `Wave1D.IsWave1DSolOn.glue`,
  `Wave1D.glueChainFun`, `Wave1D.IsWave1DSolOn.glueChain`: algebraic, restriction,
  and two-domain / $N$-domain overlapping gluing properties.
* `Wave1D.IsWave1DSolOn.comp_add_time`, `Wave1D.IsWave1DSolOn.comp_sub_space`:
  time-translation and spatial-reflection invariance.
* `Wave1D.isWave1DSolOn_of_contDiff`, `Wave1D.isWave1DSolOn_of_dAlembert`:
  bridges from global $C^2(\mathbb{R}^2)$ wave solutions and `TauCeti.PDE.dAlembert`.

## References

* Fei Wei, Anna Zhao, *A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for
  Wave Equation*, arXiv:2203.10477 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Wave1D

open Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Intrinsic Partial Derivatives and Classical Wave Solutions on Rectangles -/

section BasicDefs

/-- Time derivative of `u : ℝ → ℝ → ℝ` within a time set `I` at `(t, x)`. -/
@[expose] def timeDerivWithin (I : Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun τ ↦ u τ x) I t

/-- Spatial derivative of `u : ℝ → ℝ → ℝ` within a spatial set `Ω` at `(t, x)`. -/
@[expose] def spaceDerivWithin (Ω : Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (u t) Ω x

/-- A function `u : ℝ → ℝ → ℝ` is a classical $C^2$ solution of the 1D wave equation
$\partial_t^2 u = a^2 \partial_x^2 u$ on $I \times \Omega$ if `(t, x) ↦ u t x` is $C^2$ on
`I ×ˢ Ω` and its intrinsic second-order partial derivatives satisfy the wave PDE everywhere on
`I ×ˢ Ω`. -/
@[expose] def IsWave1DSolOn (a : ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω) ∧
    ∀ t ∈ I, ∀ x ∈ Ω,
      timeDerivWithin I (timeDerivWithin I u) t x =
        a ^ 2 * spaceDerivWithin Ω (spaceDerivWithin Ω u) t x

/-- Definitional unfolding of `timeDerivWithin`. -/
theorem timeDerivWithin_def (I : Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeDerivWithin I u t x = derivWithin (fun τ ↦ u τ x) I t := rfl

/-- Definitional unfolding of `spaceDerivWithin`. -/
theorem spaceDerivWithin_def (Ω : Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDerivWithin Ω u t x = derivWithin (u t) Ω x := rfl

/-- Definitional unfolding of `IsWave1DSolOn`. -/
theorem isWave1DSolOn_def (a : ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsWave1DSolOn a I Ω u =
      (ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω) ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          timeDerivWithin I (timeDerivWithin I u) t x =
            a ^ 2 * spaceDerivWithin Ω (spaceDerivWithin Ω u) t x) :=
  rfl

/-- Characterization of `IsWave1DSolOn`. -/
@[simp, grind =]
theorem isWave1DSolOn_iff {a : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ} :
    IsWave1DSolOn a I Ω u ↔
      ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω) ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          timeDerivWithin I (timeDerivWithin I u) t x =
            a ^ 2 * spaceDerivWithin Ω (spaceDerivWithin Ω u) t x :=
  Iff.rfl

/-- Constructor for `IsWave1DSolOn`. -/
theorem IsWave1DSolOn.mk' {a : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hcd : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω))
    (hpde : ∀ t ∈ I, ∀ x ∈ Ω,
      timeDerivWithin I (timeDerivWithin I u) t x =
        a ^ 2 * spaceDerivWithin Ω (spaceDerivWithin Ω u) t x) :
    IsWave1DSolOn a I Ω u :=
  ⟨hcd, hpde⟩

/-- Joint $C^2$ regularity extracted from `IsWave1DSolOn`. -/
theorem IsWave1DSolOn.contDiffOn {a : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) :
    ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω) :=
  hu.1

/-- Pointwise wave PDE identity extracted from `IsWave1DSolOn`. -/
theorem IsWave1DSolOn.pde {a : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    timeDerivWithin I (timeDerivWithin I u) t x =
      a ^ 2 * spaceDerivWithin Ω (spaceDerivWithin Ω u) t x :=
  hu.2 t ht x hx

@[simp, grind =]
theorem timeDerivWithin_zero (I : Set ℝ) (t x : ℝ) :
    timeDerivWithin I (0 : ℝ → ℝ → ℝ) t x = 0 := by
  simp [timeDerivWithin_def]

@[simp, grind =]
theorem spaceDerivWithin_zero (Ω : Set ℝ) (t x : ℝ) :
    spaceDerivWithin Ω (0 : ℝ → ℝ → ℝ) t x = 0 := by
  simp [spaceDerivWithin_def]

@[simp]
theorem timeDerivWithin_const (I : Set ℝ) (c t x : ℝ) :
    timeDerivWithin I (fun _ _ ↦ c) t x = 0 := by
  simp [timeDerivWithin_def]

@[simp]
theorem spaceDerivWithin_const (Ω : Set ℝ) (c t x : ℝ) :
    spaceDerivWithin Ω (fun _ _ ↦ c) t x = 0 := by
  simp [spaceDerivWithin_def]

/-- `timeDerivWithin` depends only on the values of `u` on `I ×ˢ {x}`. -/
theorem timeDerivWithin_congrOn {I : Set ℝ} {u v : ℝ → ℝ → ℝ} {t x : ℝ} (ht : t ∈ I)
    (huv : ∀ τ ∈ I, u τ x = v τ x) :
    timeDerivWithin I u t x = timeDerivWithin I v t x :=
  derivWithin_congr huv (huv t ht)

/-- `spaceDerivWithin` depends only on the values of `u` on `{t} ×ˢ Ω`. -/
theorem spaceDerivWithin_congrOn {Ω : Set ℝ} {u v : ℝ → ℝ → ℝ} {t x : ℝ} (hx : x ∈ Ω)
    (huv : ∀ y ∈ Ω, u t y = v t y) :
    spaceDerivWithin Ω u t x = spaceDerivWithin Ω v t x :=
  derivWithin_congr huv (huv x hx)

/-- If `u` vanishes identically on `I ×ˢ {x₀}`, then its time derivative within `I` vanishes at
`x₀`. -/
theorem timeDerivWithin_eq_zero_of_eq_zero_boundary {I : Set ℝ} {u : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (h : ∀ t ∈ I, u t x₀ = 0) {t : ℝ} (ht : t ∈ I) :
    timeDerivWithin I u t x₀ = 0 := by
  rw [timeDerivWithin_congrOn (v := 0) ht h, timeDerivWithin_zero]

/-- If `u t₀` vanishes identically on `Ω`, then its spatial derivative within `Ω` vanishes at
`t₀`. -/
theorem spaceDerivWithin_eq_zero_of_eq_zero_slice {Ω : Set ℝ} {u : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (h : ∀ x ∈ Ω, u t₀ x = 0) {x : ℝ} (hx : x ∈ Ω) :
    spaceDerivWithin Ω u t₀ x = 0 := by
  rw [spaceDerivWithin_congrOn (v := 0) hx h, spaceDerivWithin_zero]

/-- Two functions agreeing on `I ×ˢ Ω` satisfy `IsWave1DSolOn a I Ω` simultaneously. -/
theorem IsWave1DSolOn.congrOn {a : ℝ} {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) (huv : EqOn (uncurry u) (uncurry v) (I ×ˢ Ω)) :
    IsWave1DSolOn a I Ω v := by
  refine ⟨hu.1.congr huv.symm, fun t ht x hx ↦ ?_⟩
  have h1 : ∀ τ ∈ I, timeDerivWithin I u τ x = timeDerivWithin I v τ x := fun τ hτ ↦
    timeDerivWithin_congrOn hτ fun σ hσ ↦ huv (mk_mem_prod hσ hx)
  have h2 : ∀ y ∈ Ω, spaceDerivWithin Ω u t y = spaceDerivWithin Ω v t y := fun y hy ↦
    spaceDerivWithin_congrOn hy fun z hz ↦ huv (mk_mem_prod ht hz)
  rw [← timeDerivWithin_congrOn ht h1, ← spaceDerivWithin_congrOn hx h2]
  exact hu.2 t ht x hx

/-- The zero function solves the 1D wave equation on any domain. -/
theorem IsWave1DSolOn.zero (a : ℝ) (I Ω : Set ℝ) : IsWave1DSolOn a I Ω 0 := by
  refine ⟨contDiffOn_const, fun t ht x hx ↦ ?_⟩
  have h1 : ∀ τ ∈ I, timeDerivWithin I (0 : ℝ → ℝ → ℝ) τ x = 0 := fun _ _ ↦
    timeDerivWithin_zero I _ x
  have h2 : ∀ y ∈ Ω, spaceDerivWithin Ω (0 : ℝ → ℝ → ℝ) t y = 0 := fun _ _ ↦
    spaceDerivWithin_zero Ω t _
  rw [timeDerivWithin_eq_zero_of_eq_zero_boundary h1 ht,
    spaceDerivWithin_eq_zero_of_eq_zero_slice h2 hx, mul_zero]

end BasicDefs

/-! ### 2. $C^2$ Calculus, Schwarz Symmetry, Linearity, and Gluing on Product Sets -/

section ProductCalculus

private lemma hasDerivWithinAt_time_of_contDiffOn {n : WithTop ℕ∞} {I Ω : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ n (uncurry u) (I ×ˢ Ω)) (hn : 1 ≤ n)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (fun τ ↦ u τ x)
      (fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (t, x) (1, 0)) I t := by
  have hfd : HasFDerivWithinAt (uncurry u)
      (fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (t, x)) (I ×ˢ Ω) (t, x) :=
    ((hu.contDiffWithinAt ⟨ht, hx⟩).differentiableWithinAt
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun τ ↦ (τ, x)) ((1, 0) : ℝ × ℝ) I t :=
    (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x)
  exact hfd.comp_hasDerivWithinAt t hcurve fun τ hτ ↦ mk_mem_prod hτ hx

private lemma hasDerivWithinAt_space_of_contDiffOn {n : WithTop ℕ∞} {I Ω : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ n (uncurry u) (I ×ˢ Ω)) (hn : 1 ≤ n)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (u t)
      (fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (t, x) (0, 1)) Ω x := by
  have hfd : HasFDerivWithinAt (uncurry u)
      (fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (t, x)) (I ×ˢ Ω) (t, x) :=
    ((hu.contDiffWithinAt ⟨ht, hx⟩).differentiableWithinAt
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun y ↦ (t, y)) ((0, 1) : ℝ × ℝ) Ω x :=
    (hasDerivWithinAt_const x Ω t).prodMk (hasDerivWithinAt_id x Ω)
  exact hfd.comp_hasDerivWithinAt x hcurve fun y hy ↦ mk_mem_prod ht hy

/-- For a $C^1$ function on `I ×ˢ Ω` with `UniqueDiffOn`, `timeDerivWithin I u t x` equals the
Fréchet derivative evaluated on `(1, 0)`. -/
theorem timeDerivWithin_eq_fderivWithin {n : WithTop ℕ∞} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (uncurry u) (I ×ˢ Ω)) (hn : 1 ≤ n) (hI : UniqueDiffOn ℝ I)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    timeDerivWithin I u t x = fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (t, x) (1, 0) :=
  (hasDerivWithinAt_time_of_contDiffOn hu hn ht hx).derivWithin (hI t ht)

/-- For a $C^1$ function on `I ×ˢ Ω` with `UniqueDiffOn`, `spaceDerivWithin Ω u t x` equals the
Fréchet derivative evaluated on `(0, 1)`. -/
theorem spaceDerivWithin_eq_fderivWithin {n : WithTop ℕ∞} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (uncurry u) (I ×ˢ Ω)) (hn : 1 ≤ n)
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω u t x = fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (t, x) (0, 1) :=
  (hasDerivWithinAt_space_of_contDiffOn hu hn ht hx).derivWithin (hΩ x hx)

/-- `timeDerivWithin I u` is $C^1$ on `I ×ˢ Ω` when `u` is $C^2$ on `I ×ˢ Ω`. -/
theorem contDiffOn_timeDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    ContDiffOn ℝ 1 (uncurry (timeDerivWithin I u)) (I ×ˢ Ω) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hcd : ContDiffOn ℝ 1 (fun p ↦ fderivWithin ℝ (uncurry u) (I ×ˢ Ω) p (1, 0)) (I ×ˢ Ω) :=
    (hu.fderivWithin (hI.prod hΩ) (by norm_num)).clm_apply contDiffOn_const
  exact hcd.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    timeDerivWithin_eq_fderivWithin hu h12 hI ht hx

/-- `spaceDerivWithin Ω u` is $C^1$ on `I ×ˢ Ω` when `u` is $C^2$ on `I ×ˢ Ω`. -/
theorem contDiffOn_spaceDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    ContDiffOn ℝ 1 (uncurry (spaceDerivWithin Ω u)) (I ×ˢ Ω) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hcd : ContDiffOn ℝ 1 (fun p ↦ fderivWithin ℝ (uncurry u) (I ×ˢ Ω) p (0, 1)) (I ×ˢ Ω) :=
    (hu.fderivWithin (hI.prod hΩ) (by norm_num)).clm_apply contDiffOn_const
  exact hcd.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    spaceDerivWithin_eq_fderivWithin hu h12 hΩ ht hx

/-- `timeDerivWithin` of a $C^2$ map is continuous on `I ×ˢ Ω`. -/
theorem continuousOn_timeDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    ContinuousOn (uncurry (timeDerivWithin I u)) (I ×ˢ Ω) :=
  (contDiffOn_timeDerivWithin hu hI hΩ).continuousOn

/-- `spaceDerivWithin` of a $C^2$ map is continuous on `I ×ˢ Ω`. -/
theorem continuousOn_spaceDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    ContinuousOn (uncurry (spaceDerivWithin Ω u)) (I ×ˢ Ω) :=
  (contDiffOn_spaceDerivWithin hu hI hΩ).continuousOn

/-- Joint continuity of the second time derivative `timeDerivWithin I (timeDerivWithin I u)` on
`I ×ˢ Ω`. -/
theorem continuousOn_timeDerivWithin_timeDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    ContinuousOn (uncurry (timeDerivWithin I (timeDerivWithin I u))) (I ×ˢ Ω) := by
  have ht1 := contDiffOn_timeDerivWithin hu hI hΩ
  have hcont : ContinuousOn (fun p ↦ fderivWithin ℝ (uncurry (timeDerivWithin I u))
      (I ×ˢ Ω) p (1, 0)) (I ×ˢ Ω) :=
    (ht1.continuousOn_fderivWithin (hI.prod hΩ) le_rfl).clm_apply continuousOn_const
  exact hcont.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    timeDerivWithin_eq_fderivWithin ht1 le_rfl hI ht hx

/-- Joint continuity of the mixed derivative `timeDerivWithin I (spaceDerivWithin Ω u)` on
`I ×ˢ Ω`. -/
theorem continuousOn_timeDerivWithin_spaceDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    ContinuousOn (uncurry (timeDerivWithin I (spaceDerivWithin Ω u))) (I ×ˢ Ω) := by
  have hx1 := contDiffOn_spaceDerivWithin hu hI hΩ
  have hcont : ContinuousOn (fun p ↦ fderivWithin ℝ (uncurry (spaceDerivWithin Ω u))
      (I ×ˢ Ω) p (1, 0)) (I ×ˢ Ω) :=
    (hx1.continuousOn_fderivWithin (hI.prod hΩ) le_rfl).clm_apply continuousOn_const
  exact hcont.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    timeDerivWithin_eq_fderivWithin hx1 le_rfl hI ht hx

/-- Joint continuity of the second spatial derivative
`spaceDerivWithin Ω (spaceDerivWithin Ω u)` on `I ×ˢ Ω`. -/
theorem continuousOn_spaceDerivWithin_spaceDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    ContinuousOn (uncurry (spaceDerivWithin Ω (spaceDerivWithin Ω u))) (I ×ˢ Ω) := by
  have hx1 := contDiffOn_spaceDerivWithin hu hI hΩ
  have hcont : ContinuousOn (fun p ↦ fderivWithin ℝ (uncurry (spaceDerivWithin Ω u))
      (I ×ˢ Ω) p (0, 1)) (I ×ˢ Ω) :=
    (hx1.continuousOn_fderivWithin (hI.prod hΩ) le_rfl).clm_apply continuousOn_const
  exact hcont.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    spaceDerivWithin_eq_fderivWithin hx1 le_rfl hΩ ht hx

/-- `HasDerivWithinAt` for `t ↦ u t x` on `I`. -/
theorem hasDerivWithinAt_timeDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (fun τ ↦ u τ x) (timeDerivWithin I u t x) I t := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  rw [timeDerivWithin_eq_fderivWithin hu h12 hI ht hx]
  exact hasDerivWithinAt_time_of_contDiffOn hu h12 ht hx

/-- `HasDerivWithinAt` for `x ↦ u t x` on `Ω`. -/
theorem hasDerivWithinAt_spaceDerivWithin {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hΩ : UniqueDiffOn ℝ Ω)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (u t) (spaceDerivWithin Ω u t x) Ω x := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  rw [spaceDerivWithin_eq_fderivWithin hu h12 hΩ ht hx]
  exact hasDerivWithinAt_space_of_contDiffOn hu h12 ht hx

/-- `HasDerivWithinAt` for `t ↦ timeDerivWithin I u t x` on `I`. -/
theorem hasDerivWithinAt_timeDerivWithin_time {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (fun τ ↦ timeDerivWithin I u τ x)
      (timeDerivWithin I (timeDerivWithin I u) t x) I t := by
  have ht1 := contDiffOn_timeDerivWithin hu hI hΩ
  rw [timeDerivWithin_eq_fderivWithin ht1 le_rfl hI ht hx]
  exact hasDerivWithinAt_time_of_contDiffOn ht1 le_rfl ht hx

/-- `HasDerivWithinAt` for `t ↦ spaceDerivWithin Ω u t x` on `I`. -/
theorem hasDerivWithinAt_spaceDerivWithin_time {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (fun τ ↦ spaceDerivWithin Ω u τ x)
      (timeDerivWithin I (spaceDerivWithin Ω u) t x) I t := by
  have hx1 := contDiffOn_spaceDerivWithin hu hI hΩ
  rw [timeDerivWithin_eq_fderivWithin hx1 le_rfl hI ht hx]
  exact hasDerivWithinAt_time_of_contDiffOn hx1 le_rfl ht hx

/-- `HasDerivWithinAt` for `x ↦ spaceDerivWithin Ω u t x` on `Ω`. -/
theorem hasDerivWithinAt_spaceDerivWithin_space {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (spaceDerivWithin Ω u t)
      (spaceDerivWithin Ω (spaceDerivWithin Ω u) t x) Ω x := by
  have hx1 := contDiffOn_spaceDerivWithin hu hI hΩ
  rw [spaceDerivWithin_eq_fderivWithin hx1 le_rfl hΩ ht hx]
  exact hasDerivWithinAt_space_of_contDiffOn hx1 le_rfl ht hx

/-- `HasDerivWithinAt` for `x ↦ timeDerivWithin I u t x` on `Ω`. -/
theorem hasDerivWithinAt_timeDerivWithin_space {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    HasDerivWithinAt (timeDerivWithin I u t)
      (spaceDerivWithin Ω (timeDerivWithin I u) t x) Ω x := by
  have ht1 := contDiffOn_timeDerivWithin hu hI hΩ
  rw [spaceDerivWithin_eq_fderivWithin ht1 le_rfl hΩ ht hx]
  exact hasDerivWithinAt_space_of_contDiffOn ht1 le_rfl ht hx

/-- **Schwarz mixed-partial symmetry on `I ×ˢ Ω`**: for a $C^2$ function on `I ×ˢ Ω`,
`timeDerivWithin I (spaceDerivWithin Ω u) t x = spaceDerivWithin Ω (timeDerivWithin I u) t x`
at every point `(t, x) ∈ I ×ˢ Ω` lying in `closure (interior (I ×ˢ Ω))`. -/
theorem timeDerivWithin_spaceDerivWithin_eq {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    (hcl : (t, x) ∈ closure (interior (I ×ˢ Ω))) :
    timeDerivWithin I (spaceDerivWithin Ω u) t x =
      spaceDerivWithin Ω (timeDerivWithin I u) t x := by
  have hsymm : IsSymmSndFDerivWithinAt ℝ (uncurry u) (I ×ˢ Ω) (t, x) :=
    (hu.contDiffWithinAt ⟨ht, hx⟩).isSymmSndFDerivWithinAt (by simp) (hI.prod hΩ) hcl ⟨ht, hx⟩
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hDF : ContDiffOn ℝ 1 (fderivWithin ℝ (uncurry u) (I ×ˢ Ω)) (I ×ˢ Ω) :=
    hu.fderivWithin (hI.prod hΩ) (by norm_num)
  have hFD : HasFDerivWithinAt (fderivWithin ℝ (uncurry u) (I ×ˢ Ω))
      (fderivWithin ℝ (fderivWithin ℝ (uncurry u) (I ×ˢ Ω)) (I ×ˢ Ω) (t, x))
      (I ×ˢ Ω) (t, x) :=
    ((hDF.contDiffWithinAt ⟨ht, hx⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hSpace_eq : EqOn (uncurry (spaceDerivWithin Ω u))
      (fun p ↦ fderivWithin ℝ (uncurry u) (I ×ˢ Ω) p (0, 1)) (I ×ˢ Ω) := fun ⟨τ, y⟩ ⟨hτ, hy⟩ ↦
    spaceDerivWithin_eq_fderivWithin hu h12 hΩ hτ hy
  have hTime_eq : EqOn (uncurry (timeDerivWithin I u))
      (fun p ↦ fderivWithin ℝ (uncurry u) (I ×ˢ Ω) p (1, 0)) (I ×ˢ Ω) := fun ⟨τ, y⟩ ⟨hτ, hy⟩ ↦
    timeDerivWithin_eq_fderivWithin hu h12 hI hτ hy
  have hcurveT : HasDerivWithinAt (fun τ ↦ (τ, x)) ((1, 0) : ℝ × ℝ) I t :=
    (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x)
  have hcurveX : HasDerivWithinAt (fun y ↦ (t, y)) ((0, 1) : ℝ × ℝ) Ω x :=
    (hasDerivWithinAt_const x Ω t).prodMk (hasDerivWithinAt_id x Ω)
  have hL : HasDerivWithinAt (fun τ ↦ spaceDerivWithin Ω u τ x)
      (fderivWithin ℝ (fderivWithin ℝ (uncurry u) (I ×ˢ Ω)) (I ×ˢ Ω) (t, x) (1, 0) (0, 1))
      I t := by
    have h1 : HasDerivWithinAt (fun τ ↦ fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (τ, x) (0, 1))
        (fderivWithin ℝ (fderivWithin ℝ (uncurry u) (I ×ˢ Ω)) (I ×ˢ Ω) (t, x) (1, 0) (0, 1))
        I t := by
      have hcomp := hFD.comp_hasDerivWithinAt t hcurveT fun τ hτ ↦ mk_mem_prod hτ hx
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt
        t hcomp
    exact h1.congr (fun τ hτ ↦ hSpace_eq (mk_mem_prod hτ hx)) (hSpace_eq (mk_mem_prod ht hx))
  have hR : HasDerivWithinAt (fun y ↦ timeDerivWithin I u t y)
      (fderivWithin ℝ (fderivWithin ℝ (uncurry u) (I ×ˢ Ω)) (I ×ˢ Ω) (t, x) (0, 1) (1, 0))
      Ω x := by
    have h1 : HasDerivWithinAt (fun y ↦ fderivWithin ℝ (uncurry u) (I ×ˢ Ω) (t, y) (1, 0))
        (fderivWithin ℝ (fderivWithin ℝ (uncurry u) (I ×ˢ Ω)) (I ×ˢ Ω) (t, x) (0, 1) (1, 0))
        Ω x := by
      have hcomp := hFD.comp_hasDerivWithinAt x hcurveX fun y hy ↦ mk_mem_prod ht hy
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt
        x hcomp
    exact h1.congr (fun y hy ↦ hTime_eq (mk_mem_prod ht hy)) (hTime_eq (mk_mem_prod ht hx))
  rw [timeDerivWithin_def, hL.derivWithin (hI t ht), spaceDerivWithin_def, hR.derivWithin (hΩ x hx)]
  exact hsymm.eq (1, 0) (0, 1)

/-- Domain monotonicity for `timeDerivWithin`. -/
theorem timeDerivWithin_mono {I' I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI' : UniqueDiffOn ℝ I')
    (hI : UniqueDiffOn ℝ I) (hsub : I' ⊆ I)
    {t x : ℝ} (ht : t ∈ I') (hx : x ∈ Ω) :
    timeDerivWithin I' u t x = timeDerivWithin I u t x :=
  ((hasDerivWithinAt_timeDerivWithin hu hI (hsub ht) hx).mono hsub).derivWithin (hI' t ht)

/-- Domain monotonicity for `spaceDerivWithin`. -/
theorem spaceDerivWithin_mono {I Ω' Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω))
    (hΩ' : UniqueDiffOn ℝ Ω') (hΩ : UniqueDiffOn ℝ Ω) (hsub : Ω' ⊆ Ω)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω') :
    spaceDerivWithin Ω' u t x = spaceDerivWithin Ω u t x :=
  ((hasDerivWithinAt_spaceDerivWithin hu hΩ ht (hsub hx)).mono hsub).derivWithin (hΩ' x hx)

/-- Domain restriction monotonicity for `IsWave1DSolOn`. -/
theorem IsWave1DSolOn.mono {a : ℝ} {I' I Ω' Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) (hI' : UniqueDiffOn ℝ I') (hI : UniqueDiffOn ℝ I)
    (hΩ' : UniqueDiffOn ℝ Ω') (hΩ : UniqueDiffOn ℝ Ω) (hsubI : I' ⊆ I) (hsubΩ : Ω' ⊆ Ω) :
    IsWave1DSolOn a I' Ω' u := by
  refine ⟨hu.1.mono (prod_mono hsubI hsubΩ), fun t ht x hx ↦ ?_⟩
  have h1 : ∀ τ ∈ I', timeDerivWithin I' u τ x = timeDerivWithin I u τ x := fun τ hτ ↦
    timeDerivWithin_mono hu.1 hI' hI hsubI hτ (hsubΩ hx)
  have h2 : ∀ y ∈ Ω', spaceDerivWithin Ω' u t y = spaceDerivWithin Ω u t y := fun y hy ↦
    spaceDerivWithin_mono hu.1 hΩ' hΩ hsubΩ (hsubI ht) hy
  have hdt : timeDerivWithin I' (timeDerivWithin I' u) t x =
      timeDerivWithin I (timeDerivWithin I u) t x := by
    rw [timeDerivWithin_congrOn ht h1]
    exact ((hasDerivWithinAt_timeDerivWithin_time hu.1 hI hΩ (hsubI ht) (hsubΩ hx)).mono
      hsubI).derivWithin (hI' t ht)
  have hdx : spaceDerivWithin Ω' (spaceDerivWithin Ω' u) t x =
      spaceDerivWithin Ω (spaceDerivWithin Ω u) t x := by
    rw [spaceDerivWithin_congrOn hx h2]
    exact ((hasDerivWithinAt_spaceDerivWithin_space hu.1 hI hΩ (hsubI ht) (hsubΩ hx)).mono
      hsubΩ).derivWithin (hΩ' x hx)
  rw [hdt, hdx]
  exact hu.2 t (hsubI ht) x (hsubΩ hx)

/-- Linearity (`neg`) for `timeDerivWithin`. -/
theorem timeDerivWithin_neg {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    timeDerivWithin I (-u) t x = -timeDerivWithin I u t x :=
  (hasDerivWithinAt_timeDerivWithin hu hI ht hx).neg.derivWithin (hI t ht)

/-- Linearity (`neg`) for `spaceDerivWithin`. -/
theorem spaceDerivWithin_neg {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω))
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω (-u) t x = -spaceDerivWithin Ω u t x :=
  (hasDerivWithinAt_spaceDerivWithin hu hΩ ht hx).neg.derivWithin (hΩ x hx)

/-- Linearity (`add`) for `timeDerivWithin`. -/
theorem timeDerivWithin_add {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hv : ContDiffOn ℝ 2 (uncurry v) (I ×ˢ Ω))
    (hI : UniqueDiffOn ℝ I) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    timeDerivWithin I (u + v) t x = timeDerivWithin I u t x + timeDerivWithin I v t x :=
  ((hasDerivWithinAt_timeDerivWithin hu hI ht hx).add
    (hasDerivWithinAt_timeDerivWithin hv hI ht hx)).derivWithin (hI t ht)

/-- Linearity (`add`) for `spaceDerivWithin`. -/
theorem spaceDerivWithin_add {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hv : ContDiffOn ℝ 2 (uncurry v) (I ×ˢ Ω))
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω (u + v) t x = spaceDerivWithin Ω u t x + spaceDerivWithin Ω v t x :=
  ((hasDerivWithinAt_spaceDerivWithin hu hΩ ht hx).add
    (hasDerivWithinAt_spaceDerivWithin hv hΩ ht hx)).derivWithin (hΩ x hx)

/-- Linearity (`sub`) for `timeDerivWithin`. -/
theorem timeDerivWithin_sub {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hv : ContDiffOn ℝ 2 (uncurry v) (I ×ˢ Ω))
    (hI : UniqueDiffOn ℝ I) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    timeDerivWithin I (u - v) t x = timeDerivWithin I u t x - timeDerivWithin I v t x :=
  ((hasDerivWithinAt_timeDerivWithin hu hI ht hx).sub
    (hasDerivWithinAt_timeDerivWithin hv hI ht hx)).derivWithin (hI t ht)

/-- Linearity (`sub`) for `spaceDerivWithin`. -/
theorem spaceDerivWithin_sub {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hv : ContDiffOn ℝ 2 (uncurry v) (I ×ˢ Ω))
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω (u - v) t x = spaceDerivWithin Ω u t x - spaceDerivWithin Ω v t x :=
  ((hasDerivWithinAt_spaceDerivWithin hu hΩ ht hx).sub
    (hasDerivWithinAt_spaceDerivWithin hv hΩ ht hx)).derivWithin (hΩ x hx)

/-- Linearity (`smul`) for `timeDerivWithin`. -/
theorem timeDerivWithin_smul {I Ω : Set ℝ} {c : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    timeDerivWithin I (c • u) t x = c * timeDerivWithin I u t x :=
  ((hasDerivWithinAt_timeDerivWithin hu hI ht hx).const_smul c).derivWithin (hI t ht)

/-- Linearity (`smul`) for `spaceDerivWithin`. -/
theorem spaceDerivWithin_smul {I Ω : Set ℝ} {c : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω))
    (hΩ : UniqueDiffOn ℝ Ω) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω (c • u) t x = c * spaceDerivWithin Ω u t x :=
  ((hasDerivWithinAt_spaceDerivWithin hu hΩ ht hx).const_smul c).derivWithin (hΩ x hx)

/-- Negation of a classical wave solution is a classical wave solution. -/
theorem IsWave1DSolOn.neg {a : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (-u) := by
  refine ⟨hu.1.neg, fun t ht x hx ↦ ?_⟩
  have hteq : ∀ τ ∈ I, timeDerivWithin I (-u) τ x =
      (fun σ y ↦ -timeDerivWithin I u σ y) τ x := fun τ hτ ↦
    timeDerivWithin_neg hu.1 hI hτ hx
  have hxeq : ∀ y ∈ Ω, spaceDerivWithin Ω (-u) t y =
      (fun σ z ↦ -spaceDerivWithin Ω u σ z) t y := fun y hy ↦
    spaceDerivWithin_neg hu.1 hΩ ht hy
  rw [timeDerivWithin_congrOn (v := fun σ y ↦ -timeDerivWithin I u σ y) ht hteq,
    spaceDerivWithin_congrOn (v := fun σ z ↦ -spaceDerivWithin Ω u σ z) hx hxeq]
  have hdt : timeDerivWithin I (fun τ y ↦ -timeDerivWithin I u τ y) t x =
      -timeDerivWithin I (timeDerivWithin I u) t x :=
    (hasDerivWithinAt_timeDerivWithin_time hu.1 hI hΩ ht hx).neg.derivWithin (hI t ht)
  have hdx : spaceDerivWithin Ω (fun τ y ↦ -spaceDerivWithin Ω u τ y) t x =
      -spaceDerivWithin Ω (spaceDerivWithin Ω u) t x :=
    (hasDerivWithinAt_spaceDerivWithin_space hu.1 hI hΩ ht hx).neg.derivWithin (hΩ x hx)
  rw [hdt, hdx, hu.2 t ht x hx]
  ring

/-- Sum of two classical wave solutions is a classical wave solution. -/
theorem IsWave1DSolOn.add {a : ℝ} {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) (hv : IsWave1DSolOn a I Ω v)
    (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (u + v) := by
  refine ⟨hu.1.add hv.1, fun t ht x hx ↦ ?_⟩
  have hteq : ∀ τ ∈ I, timeDerivWithin I (u + v) τ x =
      timeDerivWithin I u τ x + timeDerivWithin I v τ x := fun τ hτ ↦
    timeDerivWithin_add hu.1 hv.1 hI hτ hx
  have hxeq : ∀ y ∈ Ω, spaceDerivWithin Ω (u + v) t y =
      spaceDerivWithin Ω u t y + spaceDerivWithin Ω v t y := fun y hy ↦
    spaceDerivWithin_add hu.1 hv.1 hΩ ht hy
  rw [timeDerivWithin_congrOn
      (v := fun σ y ↦ timeDerivWithin I u σ y + timeDerivWithin I v σ y) ht hteq,
    spaceDerivWithin_congrOn
      (v := fun σ z ↦ spaceDerivWithin Ω u σ z + spaceDerivWithin Ω v σ z) hx hxeq]
  have hdt : timeDerivWithin I (fun τ y ↦ timeDerivWithin I u τ y + timeDerivWithin I v τ y) t x =
      timeDerivWithin I (timeDerivWithin I u) t x +
        timeDerivWithin I (timeDerivWithin I v) t x :=
    ((hasDerivWithinAt_timeDerivWithin_time hu.1 hI hΩ ht hx).add
      (hasDerivWithinAt_timeDerivWithin_time hv.1 hI hΩ ht hx)).derivWithin (hI t ht)
  have hdx : spaceDerivWithin Ω (fun τ y ↦ spaceDerivWithin Ω u τ y + spaceDerivWithin Ω v τ y)
      t x = spaceDerivWithin Ω (spaceDerivWithin Ω u) t x +
        spaceDerivWithin Ω (spaceDerivWithin Ω v) t x :=
    ((hasDerivWithinAt_spaceDerivWithin_space hu.1 hI hΩ ht hx).add
      (hasDerivWithinAt_spaceDerivWithin_space hv.1 hI hΩ ht hx)).derivWithin (hΩ x hx)
  rw [hdt, hdx, hu.2 t ht x hx, hv.2 t ht x hx]
  ring

/-- Difference of two classical wave solutions is a classical wave solution. -/
theorem IsWave1DSolOn.sub {a : ℝ} {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) (hv : IsWave1DSolOn a I Ω v)
    (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add (hv.neg hI hΩ) hI hΩ

/-- Scalar multiple of a classical wave solution is a classical wave solution. -/
theorem IsWave1DSolOn.smul {a c : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω u) (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (c • u) := by
  refine ⟨hu.1.const_smul c, fun t ht x hx ↦ ?_⟩
  have hteq : ∀ τ ∈ I, timeDerivWithin I (c • u) τ x = c * timeDerivWithin I u τ x := fun τ hτ ↦
    timeDerivWithin_smul hu.1 hI hτ hx
  have hxeq : ∀ y ∈ Ω, spaceDerivWithin Ω (c • u) t y = c * spaceDerivWithin Ω u t y := fun y hy ↦
    spaceDerivWithin_smul hu.1 hΩ ht hy
  rw [timeDerivWithin_congrOn (v := fun σ y ↦ c * timeDerivWithin I u σ y) ht hteq,
    spaceDerivWithin_congrOn (v := fun σ z ↦ c * spaceDerivWithin Ω u σ z) hx hxeq]
  have hdt : timeDerivWithin I (fun τ y ↦ c * timeDerivWithin I u τ y) t x =
      c * timeDerivWithin I (timeDerivWithin I u) t x :=
    ((hasDerivWithinAt_timeDerivWithin_time hu.1 hI hΩ ht hx).const_mul c).derivWithin (hI t ht)
  have hdx : spaceDerivWithin Ω (fun τ y ↦ c * spaceDerivWithin Ω u τ y) t x =
      c * spaceDerivWithin Ω (spaceDerivWithin Ω u) t x :=
    ((hasDerivWithinAt_spaceDerivWithin_space hu.1 hI hΩ ht hx).const_mul c).derivWithin (hΩ x hx)
  rw [hdt, hdx, hu.2 t ht x hx]
  ring

/-- Time-translation invariance for `timeDerivWithin`. -/
theorem timeDerivWithin_comp_add_time {c : ℝ} {I I' Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I' ×ˢ Ω)) (hI : UniqueDiffOn ℝ I)
    (hI' : UniqueDiffOn ℝ I') (hmap : MapsTo (c + ·) I I')
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    timeDerivWithin I (fun τ y ↦ u (c + τ) y) t x = timeDerivWithin I' u (c + t) x := by
  have h1 : HasDerivWithinAt (fun τ ↦ c + τ) 1 I t := by
    simpa using (hasDerivWithinAt_id t I).const_add c
  have h2 := hasDerivWithinAt_timeDerivWithin hu hI' (hmap ht) hx
  simpa [timeDerivWithin_def, Function.comp_def] using (h2.comp t h1 hmap).derivWithin (hI t ht)

/-- Spatial invariance of `spaceDerivWithin` under time translation `τ ↦ c + τ`. -/
theorem spaceDerivWithin_comp_add_time (c : ℝ) (Ω : Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDerivWithin Ω (fun τ y ↦ u (c + τ) y) t x = spaceDerivWithin Ω u (c + t) x :=
  rfl

/-- Time-translation invariance for `IsWave1DSolOn`. -/
theorem IsWave1DSolOn.comp_add_time {a c : ℝ} {I I' Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I' Ω u) (hI : UniqueDiffOn ℝ I) (hI' : UniqueDiffOn ℝ I')
    (hΩ : UniqueDiffOn ℝ Ω) (hmap : MapsTo (c + ·) I I') :
    IsWave1DSolOn a I Ω (fun t x ↦ u (c + t) x) := by
  have hcd : ContDiffOn ℝ 2 (uncurry fun t x ↦ u (c + t) x) (I ×ˢ Ω) := by
    have hproj : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (c + p.1, p.2)) (I ×ˢ Ω) :=
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    exact hu.1.comp hproj fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ⟨hmap ht, hx⟩
  refine ⟨hcd, fun t ht x hx ↦ ?_⟩
  have hteq : ∀ τ ∈ I, timeDerivWithin I (fun σ y ↦ u (c + σ) y) τ x =
      timeDerivWithin I' u (c + τ) x := fun τ hτ ↦
    timeDerivWithin_comp_add_time hu.1 hI hI' hmap hτ hx
  rw [timeDerivWithin_congrOn (v := fun σ y ↦ timeDerivWithin I' u (c + σ) y) ht hteq]
  have h1 : HasDerivWithinAt (fun τ ↦ c + τ) 1 I t := by
    simpa using (hasDerivWithinAt_id t I).const_add c
  have h2 := hasDerivWithinAt_timeDerivWithin_time hu.1 hI' hΩ (hmap ht) hx
  have hdt : timeDerivWithin I (fun τ y ↦ timeDerivWithin I' u (c + τ) y) t x =
      timeDerivWithin I' (timeDerivWithin I' u) (c + t) x := by
    simpa [timeDerivWithin_def, Function.comp_def] using (h2.comp t h1 hmap).derivWithin (hI t ht)
  rw [hdt]
  exact hu.2 (c + t) (hmap ht) x hx

/-- Spatial-reflection invariance for `spaceDerivWithin` (`x ↦ s - x`). -/
theorem spaceDerivWithin_comp_sub_space {s : ℝ} {I Ω Ω' : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry u) (I ×ˢ Ω')) (hΩ : UniqueDiffOn ℝ Ω)
    (hΩ' : UniqueDiffOn ℝ Ω') (hmap : MapsTo (s - ·) Ω Ω')
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    spaceDerivWithin Ω (fun τ y ↦ u τ (s - y)) t x = -spaceDerivWithin Ω' u t (s - x) := by
  have h1 : HasDerivWithinAt (fun y ↦ s - y) (-1) Ω x := by
    simpa using (hasDerivWithinAt_id x Ω).const_sub s
  have h2 := hasDerivWithinAt_spaceDerivWithin hu hΩ' ht (hmap hx)
  simpa [spaceDerivWithin_def, Function.comp_def] using (h2.comp x h1 hmap).derivWithin (hΩ x hx)

/-- Temporal invariance of `timeDerivWithin` under spatial reflection `x ↦ s - x`. -/
theorem timeDerivWithin_comp_sub_space (s : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeDerivWithin I (fun τ y ↦ u τ (s - y)) t x = timeDerivWithin I u t (s - x) :=
  rfl

/-- Spatial-reflection invariance for `IsWave1DSolOn` (`x ↦ s - x`). -/
theorem IsWave1DSolOn.comp_sub_space {a s : ℝ} {I Ω Ω' : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWave1DSolOn a I Ω' u) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) (hΩ' : UniqueDiffOn ℝ Ω') (hmap : MapsTo (s - ·) Ω Ω') :
    IsWave1DSolOn a I Ω (fun t x ↦ u t (s - x)) := by
  have hcd : ContDiffOn ℝ 2 (uncurry fun t x ↦ u t (s - x)) (I ×ˢ Ω) := by
    have hproj : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, s - p.2)) (I ×ˢ Ω) :=
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn
    exact hu.1.comp hproj fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ⟨ht, hmap hx⟩
  refine ⟨hcd, fun t ht x hx ↦ ?_⟩
  have hxeq : ∀ y ∈ Ω, spaceDerivWithin Ω (fun τ z ↦ u τ (s - z)) t y =
      -spaceDerivWithin Ω' u t (s - y) := fun y hy ↦
    spaceDerivWithin_comp_sub_space hu.1 hΩ hΩ' hmap ht hy
  rw [spaceDerivWithin_congrOn (v := fun τ y ↦ -spaceDerivWithin Ω' u τ (s - y)) hx hxeq]
  have h1 : HasDerivWithinAt (fun y ↦ s - y) (-1) Ω x := by
    simpa using (hasDerivWithinAt_id x Ω).const_sub s
  have h2 := (hasDerivWithinAt_spaceDerivWithin_space hu.1 hI hΩ' ht (hmap hx)).neg
  have hdx : spaceDerivWithin Ω (fun τ y ↦ -spaceDerivWithin Ω' u τ (s - y)) t x =
      spaceDerivWithin Ω' (spaceDerivWithin Ω' u) t (s - x) := by
    simpa [spaceDerivWithin_def, Function.comp_def] using (h2.comp x h1 hmap).derivWithin (hΩ x hx)
  rw [hdx]
  exact hu.2 t ht (s - x) (hmap hx)

end ProductCalculus

/-! ### 3. Overlapping Two-Domain and $N$-Domain Gluing, and d'Alembert Bridges -/

section GluingAndBridges

/-- **Gluing overlapping classical wave solutions**: if `X₁A < X₂A < X₁B < X₂B`, `p₁` solves the
wave equation on `I ×ˢ [X₁A, X₁B]`, `p₂` solves it on `I ×ˢ [X₂A, X₂B]`, and `p₁ = p₂` on the
overlap `I ×ˢ [X₂A, X₁B]`, then their piecewise combination solves the wave equation on
`I ×ˢ [X₁A, X₂B]`. -/
theorem IsWave1DSolOn.glue {a X₁A X₂A X₁B X₂B : ℝ} {I : Set ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    (h1 : X₁A < X₂A) (h2 : X₂A < X₁B) (h3 : X₁B < X₂B) (hI : UniqueDiffOn ℝ I)
    (hp₁ : IsWave1DSolOn a I (Icc X₁A X₁B) p₁) (hp₂ : IsWave1DSolOn a I (Icc X₂A X₂B) p₂)
    (hov : ∀ t ∈ I, ∀ x ∈ Icc X₂A X₁B, p₁ t x = p₂ t x) :
    IsWave1DSolOn a I (Icc X₁A X₂B) (fun t x ↦ if x ≤ X₁B then p₁ t x else p₂ t x) := by
  let P : ℝ → ℝ → ℝ := fun t x ↦ if x ≤ X₁B then p₁ t x else p₂ t x
  have hEq1 : EqOn (uncurry P) (uncurry p₁) (I ×ˢ Ico X₁A X₁B) := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hx.2.le).elim
  have hEq2 : EqOn (uncurry P) (uncurry p₂) (I ×ˢ Ioc X₂A X₂B) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    by_cases hle : x ≤ X₁B
    · simp only [P, uncurry_apply_pair, ite_eq_left_iff.mpr fun hnot ↦ (hnot hle).elim]
      exact hov t ht x ⟨hx.1.le, hle⟩
    · simp only [P, uncurry_apply_pair, ite_eq_right_iff.mpr fun h ↦ (hle h).elim]
  have hCont : ContDiffOn ℝ 2 (uncurry P) (I ×ˢ Icc X₁A X₂B) := by
    intro ⟨t, x⟩ ⟨ht, hx⟩
    rcases lt_or_ge x X₁B with hxlt | hxge
    · have hnhds : (I ×ˢ Icc X₁A X₂B) ∩ (univ ×ˢ Iio X₁B) ∈ 𝓝[I ×ˢ Icc X₁A X₂B] (t, x) :=
        inter_mem_nhdsWithin _ (IsOpen.mem_nhds (isOpen_univ.prod isOpen_Iio) ⟨trivial, hxlt⟩)
      have hsub1 : (I ×ˢ Icc X₁A X₂B) ∩ (univ ×ˢ Iio X₁B) ⊆ I ×ˢ Icc X₁A X₁B := by
        rintro ⟨τ, y⟩ ⟨⟨hτ, hy⟩, ⟨_, hylt⟩⟩
        exact ⟨hτ, hy.1, hylt.le⟩
      have hcd1 : ContDiffWithinAt ℝ 2 (uncurry p₁) (I ×ˢ Icc X₁A X₂B) (t, x) :=
        (hp₁.1.contDiffWithinAt ⟨ht, hx.1, hxlt.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset hnhds hsub1)
      refine hcd1.congr_of_eventuallyEq ?_ (hEq1 ⟨ht, hx.1, hxlt⟩)
      filter_upwards [hnhds] with ⟨τ, y⟩ ⟨⟨hτ, hy⟩, ⟨_, hylt⟩⟩
      exact hEq1 ⟨hτ, hy.1, hylt⟩
    · have hxgt : X₂A < x := h2.trans_le hxge
      have hnhds : (I ×ˢ Icc X₁A X₂B) ∩ (univ ×ˢ Ioi X₂A) ∈ 𝓝[I ×ˢ Icc X₁A X₂B] (t, x) :=
        inter_mem_nhdsWithin _ (IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioi) ⟨trivial, hxgt⟩)
      have hsub2 : (I ×ˢ Icc X₁A X₂B) ∩ (univ ×ˢ Ioi X₂A) ⊆ I ×ˢ Icc X₂A X₂B := by
        rintro ⟨τ, y⟩ ⟨⟨hτ, hy⟩, ⟨_, hygt⟩⟩
        exact ⟨hτ, hygt.le, hy.2⟩
      have hcd2 : ContDiffWithinAt ℝ 2 (uncurry p₂) (I ×ˢ Icc X₁A X₂B) (t, x) :=
        (hp₂.1.contDiffWithinAt ⟨ht, hxgt.le, hx.2⟩).mono_of_mem_nhdsWithin
          (mem_of_superset hnhds hsub2)
      refine hcd2.congr_of_eventuallyEq ?_ (hEq2 ⟨ht, hxgt, hx.2⟩)
      filter_upwards [hnhds] with ⟨τ, y⟩ ⟨⟨hτ, hy⟩, ⟨_, hygt⟩⟩
      exact hEq2 ⟨hτ, hygt, hy.2⟩
  refine ⟨hCont, fun t ht x hx ↦ ?_⟩
  rcases lt_or_ge x X₁B with hxlt | hxge
  · have hsub1 : Ico X₁A X₁B ⊆ Icc X₁A X₂B := fun y hy ↦ ⟨hy.1, hy.2.le.trans h3.le⟩
    have hsub1' : Ico X₁A X₁B ⊆ Icc X₁A X₁B := Ico_subset_Icc_self
    have hP1 : IsWave1DSolOn a I (Ico X₁A X₁B) P :=
      (hp₁.mono hI hI (uniqueDiffOn_Ico X₁A X₁B) (uniqueDiffOn_Icc (h1.trans h2))
        Subset.rfl hsub1').congrOn hEq1.symm
    have hU : UniqueDiffOn ℝ (Ico X₁A X₁B) := uniqueDiffOn_Ico X₁A X₁B
    have hU' : UniqueDiffOn ℝ (Icc X₁A X₂B) := uniqueDiffOn_Icc ((h1.trans h2).trans h3)
    have h1_eq : ∀ y ∈ Ico X₁A X₁B,
        spaceDerivWithin (Icc X₁A X₂B) P t y = spaceDerivWithin (Ico X₁A X₁B) P t y :=
      fun y hy ↦ (spaceDerivWithin_mono hCont hU hU' hsub1 ht hy).symm
    have hdx_eq : spaceDerivWithin (Icc X₁A X₂B) (spaceDerivWithin (Icc X₁A X₂B) P) t x =
        spaceDerivWithin (Ico X₁A X₁B) (spaceDerivWithin (Ico X₁A X₁B) P) t x := by
      have hderiv := ((hasDerivWithinAt_spaceDerivWithin_space hCont hI hU' ht hx).mono
        hsub1).derivWithin (hU x ⟨hx.1, hxlt⟩)
      rw [← hderiv]
      exact spaceDerivWithin_congrOn (⟨hx.1, hxlt⟩ : x ∈ Ico X₁A X₁B) fun y hy ↦ h1_eq y hy
    rw [hdx_eq]
    exact hP1.2 t ht x ⟨hx.1, hxlt⟩
  · have hxgt : X₂A < x := h2.trans_le hxge
    have hsub2 : Ioc X₂A X₂B ⊆ Icc X₁A X₂B := fun y hy ↦ ⟨h1.le.trans hy.1.le, hy.2⟩
    have hsub2' : Ioc X₂A X₂B ⊆ Icc X₂A X₂B := Ioc_subset_Icc_self
    have hP2 : IsWave1DSolOn a I (Ioc X₂A X₂B) P :=
      (hp₂.mono hI hI (uniqueDiffOn_Ioc X₂A X₂B) (uniqueDiffOn_Icc (h2.trans h3))
        Subset.rfl hsub2').congrOn hEq2.symm
    have hU : UniqueDiffOn ℝ (Ioc X₂A X₂B) := uniqueDiffOn_Ioc X₂A X₂B
    have hU' : UniqueDiffOn ℝ (Icc X₁A X₂B) := uniqueDiffOn_Icc ((h1.trans h2).trans h3)
    have h2_eq : ∀ y ∈ Ioc X₂A X₂B,
        spaceDerivWithin (Icc X₁A X₂B) P t y = spaceDerivWithin (Ioc X₂A X₂B) P t y :=
      fun y hy ↦ (spaceDerivWithin_mono hCont hU hU' hsub2 ht hy).symm
    have hdx_eq : spaceDerivWithin (Icc X₁A X₂B) (spaceDerivWithin (Icc X₁A X₂B) P) t x =
        spaceDerivWithin (Ioc X₂A X₂B) (spaceDerivWithin (Ioc X₂A X₂B) P) t x := by
      have hderiv := ((hasDerivWithinAt_spaceDerivWithin_space hCont hI hU' ht hx).mono
        hsub2).derivWithin (hU x ⟨hxgt, hx.2⟩)
      rw [← hderiv]
      exact spaceDerivWithin_congrOn (⟨hxgt, hx.2⟩ : x ∈ Ioc X₂A X₂B) fun y hy ↦ h2_eq y hy
    rw [hdx_eq]
    exact hP2.2 t ht x ⟨hxgt, hx.2⟩

/-- Piecewise glued combination of `n + 1` overlapping subdomain solutions with right endpoints
`XB : Fin (n + 1) → ℝ`. -/
@[expose] def glueChainFun :
    (n : ℕ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, _, p, t, x => p 0 t x
  | n + 1, XB, p, t, x =>
      if x ≤ XB 0 then p 0 t x
      else glueChainFun n (fun i ↦ XB i.succ) (fun i ↦ p i.succ) t x

@[simp]
theorem glueChainFun_zero (XB : Fin 1 → ℝ) (p : Fin 1 → ℝ → ℝ → ℝ) (t x : ℝ) :
    glueChainFun 0 XB p t x = p 0 t x := rfl

@[simp]
theorem glueChainFun_succ (n : ℕ) (XB : Fin (n + 2) → ℝ) (p : Fin (n + 2) → ℝ → ℝ → ℝ)
    (t x : ℝ) :
    glueChainFun (n + 1) XB p t x =
      if x ≤ XB 0 then p 0 t x
      else glueChainFun n (fun i ↦ XB i.succ) (fun i ↦ p i.succ) t x := rfl

private lemma fin_mono_of_step {n : ℕ} {f : Fin (n + 1) → ℝ}
    (hstep : ∀ i : Fin n, f i.castSucc ≤ f i.succ) : Monotone f := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
      have : i = 0 := Fin.le_zero_iff.mp hij
      subst this
      exact le_rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
        exact (ih hik).trans (hstep k)

private lemma glueChainFun_eq_head_of_le :
    ∀ (n : ℕ) {XB : Fin (n + 1) → ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ} {t x : ℝ},
      x ≤ XB 0 → glueChainFun n XB p t x = p 0 t x
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, hx => by simp [glueChainFun_succ, hx]

/-- Evaluation of `glueChainFun` on each subdomain `[XA i, XB i]` when adjacent overlaps agree. -/
theorem glueChainFun_eq_of_mem :
    ∀ (n : ℕ) {XA XB : Fin (n + 1) → ℝ} {I : Set ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ},
      (∀ i : Fin n, XA i.castSucc < XA i.succ ∧ XA i.succ < XB i.castSucc ∧
        XB i.castSucc < XB i.succ) →
      (∀ i : Fin n, ∀ t ∈ I, ∀ x ∈ Icc (XA i.succ) (XB i.castSucc),
        p i.castSucc t x = p i.succ t x) →
      ∀ {i : Fin (n + 1)} {t x : ℝ}, t ∈ I → x ∈ Icc (XA i) (XB i) →
        glueChainFun n XB p t x = p i t x
  | 0, _, _, _, _, _, _, i, _, _, _, _ => by
      fin_cases i
      rfl
  | n + 1, XA, XB, I, p, hadj, hov, i, t, x, ht, hx => by
      rw [glueChainFun_succ]
      by_cases hle : x ≤ XB 0
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hle).elim]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rfl
        · have hmonoA : Monotone XA := fin_mono_of_step fun k ↦ (hadj k).1.le
          have h1j : (1 : Fin (n + 2)) ≤ j.succ :=
            Fin.succ_le_succ_iff.mpr (Fin.zero_le j)
          have hXA1 : XA 1 ≤ XA j.succ := hmonoA h1j
          have hov0 : p 0 t x = p 1 t x := hov 0 t ht x ⟨hXA1.trans hx.1, hle⟩
          have htail_eq : glueChainFun n (fun k ↦ XB k.succ) (fun k ↦ p k.succ) t x =
              p j.succ t x :=
            glueChainFun_eq_of_mem n (XA := fun k ↦ XA k.succ) (XB := fun k ↦ XB k.succ)
              (fun k ↦ hadj k.succ) (fun k ↦ hov k.succ) ht hx
          have htail_head : glueChainFun n (fun k ↦ XB k.succ) (fun k ↦ p k.succ) t x =
              p 1 t x :=
            glueChainFun_eq_head_of_le n (hle.trans (hadj 0).2.2.le)
          exact hov0.trans (htail_head.symm.trans htail_eq)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact (hle hx.2).elim
        · exact glueChainFun_eq_of_mem n (XA := fun k ↦ XA k.succ) (XB := fun k ↦ XB k.succ)
            (fun k ↦ hadj k.succ) (fun k ↦ hov k.succ) ht hx

/-- **Gluing $N = n + 1$ overlapping classical wave solutions** along a 1D overlapping chain. -/
theorem IsWave1DSolOn.glueChain :
    ∀ (n : ℕ) {a : ℝ} {XA XB : Fin (n + 1) → ℝ} {I : Set ℝ} {p : Fin (n + 1) → ℝ → ℝ → ℝ},
      UniqueDiffOn ℝ I →
      (∀ i : Fin (n + 1), XA i < XB i) →
      (∀ i : Fin n, XA i.castSucc < XA i.succ ∧ XA i.succ < XB i.castSucc ∧
        XB i.castSucc < XB i.succ) →
      (∀ i : Fin (n + 1), IsWave1DSolOn a I (Icc (XA i) (XB i)) (p i)) →
      (∀ i : Fin n, ∀ t ∈ I, ∀ x ∈ Icc (XA i.succ) (XB i.castSucc),
        p i.castSucc t x = p i.succ t x) →
      IsWave1DSolOn a I (Icc (XA 0) (XB (Fin.last n))) (glueChainFun n XB p)
  | 0, _, _, _, _, _, _, _, _, hp, _ => by
      simpa [glueChainFun] using hp 0
  | n + 1, a, XA, XB, I, p, hI, hne, hadj, hp, hov => by
      have htail := IsWave1DSolOn.glueChain n hI (fun i ↦ hne i.succ) (fun i ↦ hadj i.succ)
        (fun i ↦ hp i.succ) (fun i ↦ hov i.succ)
      have h01 := hadj 0
      have hmonoB : Monotone XB := fin_mono_of_step fun k ↦ (hadj k).2.2.le
      have hlt_last : XB 0 < XB (Fin.last (n + 1)) :=
        h01.2.2.trans_le (hmonoB (Fin.succ_le_succ_iff.mpr (Fin.zero_le (Fin.last n))))
      have hov0 : ∀ t ∈ I, ∀ x ∈ Icc (XA 1) (XB 0),
          p 0 t x = glueChainFun n (fun i ↦ XB i.succ) (fun i ↦ p i.succ) t x := by
        intro t ht x hx
        have hx1 : x ∈ Icc (XA 1) (XB 1) := ⟨hx.1, hx.2.trans h01.2.2.le⟩
        rw [glueChainFun_eq_of_mem n (XA := fun i ↦ XA i.succ) (XB := fun i ↦ XB i.succ)
          (fun i ↦ hadj i.succ) (fun i ↦ hov i.succ) (i := (0 : Fin (n + 1))) ht hx1]
        exact hov 0 t ht x hx
      have hgl := (hp 0).glue h01.1 h01.2.1 hlt_last hI htail hov0
      refine hgl.congrOn ?_
      rintro ⟨t, x⟩ _
      exact (glueChainFun_succ n XB p t x).symm

/-- Global $C^2(\mathbb{R} \times \mathbb{R})$ solutions of $\partial_t^2 u = a^2 \partial_x^2 u$
induce `IsWave1DSolOn a I Ω u` on any `UniqueDiffOn` sets `I` and `Ω`. -/
theorem isWave1DSolOn_of_contDiff {a : ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun τ ↦ deriv (fun σ ↦ u σ x) τ) t =
      a ^ 2 * deriv (deriv (u t)) x)
    (hI : UniqueDiffOn ℝ I) (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω u := by
  refine ⟨hu.contDiffOn, fun t ht x hx ↦ ?_⟩
  have hU1 : Differentiable ℝ (uncurry u) := hu.differentiable (by norm_num)
  have hDF : ContDiff ℝ 1 (fderiv ℝ (uncurry u)) := hu.fderiv_right (m := 1) (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ (uncurry u)) := hDF.differentiable one_ne_zero
  have hd_t : ∀ τ, HasDerivAt (fun σ ↦ u σ x) (fderiv ℝ (uncurry u) (τ, x) (1, 0)) τ :=
    fun τ ↦ by
      simpa [Function.comp_def] using (hU1 (τ, x)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ x))
  have hd_x : ∀ τ y, HasDerivAt (u τ) (fderiv ℝ (uncurry u) (τ, y) (0, 1)) y :=
    fun τ y ↦ by
      simpa [Function.comp_def] using (hU1 (τ, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y τ).prodMk (hasDerivAt_id' y))
  have ht1 : ∀ τ, deriv (fun σ ↦ u σ x) τ = fderiv ℝ (uncurry u) (τ, x) (1, 0) :=
    fun τ ↦ (hd_t τ).deriv
  have hx1 : ∀ τ y, deriv (u τ) y = fderiv ℝ (uncurry u) (τ, y) (0, 1) :=
    fun τ y ↦ (hd_x τ y).deriv
  have hdt_eq : ∀ τ ∈ I, timeDerivWithin I u τ x = deriv (fun σ ↦ u σ x) τ := fun τ hτ ↦ by
    rw [timeDerivWithin_def, (hd_t τ).hasDerivWithinAt.derivWithin (hI τ hτ), (hd_t τ).deriv]
  have hdx_eq : ∀ y ∈ Ω, spaceDerivWithin Ω u t y = deriv (u t) y := fun y hy ↦ by
    rw [spaceDerivWithin_def, (hd_x t y).hasDerivWithinAt.derivWithin (hΩ y hy), (hd_x t y).deriv]
  rw [timeDerivWithin_congrOn (v := fun τ _ ↦ deriv (fun σ ↦ u σ x) τ) ht hdt_eq,
    spaceDerivWithin_congrOn (v := fun _ y ↦ deriv (u t) y) hx hdx_eq]
  have hdt2 : HasDerivAt (fun τ ↦ deriv (fun σ ↦ u σ x) τ)
      (fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (1, 0) (1, 0)) t := by
    have h : (fun τ ↦ deriv (fun σ ↦ u σ x) τ) =
        fun τ ↦ fderiv ℝ (uncurry u) (τ, x) (1, 0) := funext ht1
    rw [h]
    have hcomp : HasDerivAt (fun τ ↦ fderiv ℝ (uncurry u) (τ, x))
        (fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (1, 0)) t := by
      simpa [Function.comp_def] using (hD (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hcomp
  have hdx2 : HasDerivAt (deriv (u t))
      (fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (0, 1) (0, 1)) x := by
    have h : deriv (u t) = fun y ↦ fderiv ℝ (uncurry u) (t, y) (0, 1) := funext (hx1 t)
    rw [h]
    have hcomp : HasDerivAt (fun y ↦ fderiv ℝ (uncurry u) (t, y))
        (fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (0, 1)) x := by
      simpa [Function.comp_def] using (hD (t, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x hcomp
  rw [timeDerivWithin_def, hdt2.hasDerivWithinAt.derivWithin (hI t ht),
    spaceDerivWithin_def, hdx2.hasDerivWithinAt.derivWithin (hΩ x hx),
    ← hdt2.deriv, ← hdx2.deriv]
  exact hwave t x

/-- Time-rescaled d'Alembert solutions `(t, x) ↦ TauCeti.PDE.dAlembert f g (a * t) x` satisfy
`IsWave1DSolOn a I Ω`. -/
theorem isWave1DSolOn_of_dAlembert {a : ℝ} {I Ω : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hI : UniqueDiffOn ℝ I)
    (hΩ : UniqueDiffOn ℝ Ω) :
    IsWave1DSolOn a I Ω (fun t x ↦ TauCeti.PDE.dAlembert f g (a * t) x) := by
  have hcd : ContDiff ℝ 2 (uncurry fun t x ↦ TauCeti.PDE.dAlembert f g (a * t) x) :=
    (TauCeti.PDE.contDiff_dAlembert hf hg).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  refine isWave1DSolOn_of_contDiff hcd (fun t x ↦ ?_) hI hΩ
  have hcd_s : ContDiff ℝ 2 (fun s ↦ TauCeti.PDE.dAlembert f g s x) :=
    (TauCeti.PDE.contDiff_dAlembert hf hg).comp (contDiff_id.prodMk contDiff_const)
  have h1 : (fun τ ↦ deriv (fun σ ↦ TauCeti.PDE.dAlembert f g (a * σ) x) τ) =
      fun τ ↦ a * deriv (fun s ↦ TauCeti.PDE.dAlembert f g s x) (a * τ) := by
    ext τ
    have hs := (hcd_s.differentiable (by norm_num) (a * τ)).hasDerivAt
    have hmul : HasDerivAt (fun σ ↦ a * σ) a τ := by
      simpa using (hasDerivAt_id τ).const_mul a
    simpa [Function.comp_def, mul_comm] using (hs.comp τ hmul).deriv
  rw [h1]
  have hd1 : DifferentiableAt ℝ (deriv fun s ↦ TauCeti.PDE.dAlembert f g s x) (a * t) :=
    hcd_s.differentiable_deriv_two (a * t)
  have hmul : HasDerivAt (fun τ ↦ a * τ) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h2 := ((hd1.hasDerivAt.comp t hmul).const_mul a).deriv
  have hcomp_eq : (fun y ↦ a * deriv (fun s ↦ TauCeti.PDE.dAlembert f g s x) (a * y)) =
      fun y ↦ a * ((deriv fun s ↦ TauCeti.PDE.dAlembert f g s x) ∘ (a * ·)) y := rfl
  rw [hcomp_eq, h2, TauCeti.PDE.deriv_deriv_dAlembert hf hg (a * t) x]
  ring

end GluingAndBridges

end Wave1D
