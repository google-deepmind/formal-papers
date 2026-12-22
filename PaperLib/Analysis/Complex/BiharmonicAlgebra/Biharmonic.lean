/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BiharmonicAlgebra.Monogenic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Biharmonic Functions and Sobrero's Representation Theorem

This module connects Sobrero's monogenic functions in `Complex.BiharmonicAlgebra` to classical
real biharmonic functions `Δ (Δ u) = 0` on open subsets of `ℂ` (using Mathlib's
`InnerProductSpace.laplacian` `Δ`).

Every monogenic function `Φ` on an open planar domain `ofPlane '' D_z` satisfies
`Δ (Φ ∘ ofPlane) z = biharmonicDeriv^[2] Φ (ofPlane z) * ρ` and, because `ρ ^ 2 = 0`,
`Δ (Δ (Φ ∘ ofPlane)) = 0` on `D_z`. Consequently each of the four real components
`comp1`..`comp4` of `Φ ∘ ofPlane` is biharmonic on `D_z`. The module also establishes global
monogenic primitives on `ofPlane '' univ`, the fundamental theorem and Cauchy's theorem for
monogenic line integrals, and both Goursat's classical representation
`u z = (starRingEnd ℂ z * g₁ z + g₂ z).re` and Sobrero's monogenic realization on open discs
`Metric.ball c R`, biholomorphic images `σ '' Metric.ball 0 1`, and `ℂ`.

## Main declarations

* `Complex.BiharmonicAlgebra.IsBiharmonicAt`, `Complex.BiharmonicAlgebra.IsBiharmonicOn`,
  `Complex.BiharmonicAlgebra.isBiharmonicAt_def`,
  `Complex.BiharmonicAlgebra.isBiharmonicAt_iff`,
  `Complex.BiharmonicAlgebra.isBiharmonicOn_def`,
  `Complex.BiharmonicAlgebra.isBiharmonicOn_iff`,
  `Complex.BiharmonicAlgebra.isBiharmonicOn_iff_of_isOpen`,
  `Complex.BiharmonicAlgebra.isBiharmonicOn_iff_harmonicOnNhd_laplacian`,
  `Complex.BiharmonicAlgebra.harmonicOnNhd_isBiharmonicOn`.
* `Complex.BiharmonicAlgebra.compCLM`, `Complex.BiharmonicAlgebra.realComp`,
  `Complex.BiharmonicAlgebra.realComp_def`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.laplacian_comp_ofPlane`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.laplacian_laplacian_comp_ofPlane`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.isBiharmonicOn_realComp`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.isBiharmonicOn_comp1`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.isBiharmonicOn_comp2`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.isBiharmonicOn_comp3`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.isBiharmonicOn_comp4`.
* `Complex.BiharmonicAlgebra.exists_monogenic_primitive_of_univ`,
  `Complex.BiharmonicAlgebra.intervalIntegral_mul_ofPlane_deriv_eq_sub`,
  `Complex.BiharmonicAlgebra.intervalIntegral_mul_ofPlane_deriv_eq_zero_of_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.intervalIntegral_mul_ofPlane_deriv_eq_zero_of_ball`,
  `Complex.BiharmonicAlgebra.intervalIntegral_mul_ofPlane_deriv_eq_zero_of_univ`.
* `Complex.BiharmonicAlgebra.exists_holomorphic_re_eq_of_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_comp1_eq_of_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_comp4_eq_of_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_realComp_eq_of_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_realComp_eq_of_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_comp1_eq_of_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_comp2_eq_of_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_comp3_eq_of_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_comp4_eq_of_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_goursat_representation_of_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_goursat_representation_of_ball`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_goursat_representation_of_univ`,
  `Complex.BiharmonicAlgebra.IsBiharmonicOn.exists_monogenic_realComp_eq_of_univ`,
  `Complex.BiharmonicAlgebra.comp1_ofPlane_sq`,
  `Complex.BiharmonicAlgebra.laplacian_normSq`,
  `Complex.BiharmonicAlgebra.isBiharmonicOn_normSq`.

## References

* L. Sobrero, *Theorie der ebenen Elastizität unter Benutzung eines Systems hyperkomplexer
  Zahlen*, Hamburger Math. Einzelschriften **17** (1934).
* S. V. Gryshchuk, S. A. Plaksa, *A hypercomplex method for solving piecewise continuous
  biharmonic problem in domains with corner points*, arXiv:2504.17351 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Interval

namespace Complex

namespace BiharmonicAlgebra

noncomputable section

/-! ### Biharmonicity Predicates and Basic Properties -/

/-- A function `u : ℂ → ℝ` is biharmonic at `z` if it is `C⁴` in a neighborhood of `z` and
`Δ (Δ u) = 0` in a neighborhood of `z`. -/
def IsBiharmonicAt (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ContDiffAt ℝ 4 u z ∧ Δ (Δ u) =ᶠ[𝓝 z] 0

theorem isBiharmonicAt_def (u : ℂ → ℝ) (z : ℂ) :
    IsBiharmonicAt u z ↔ ContDiffAt ℝ 4 u z ∧ Δ (Δ u) =ᶠ[𝓝 z] 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBiharmonicAt_iff (u : ℂ → ℝ) (z : ℂ) :
    IsBiharmonicAt u z ↔ ContDiffAt ℝ 4 u z ∧ Δ (Δ u) =ᶠ[𝓝 z] 0 :=
  Iff.rfl

/-- A function `u : ℂ → ℝ` is biharmonic on `D_z ⊆ ℂ` if it is biharmonic at every `z ∈ D_z`. -/
def IsBiharmonicOn (u : ℂ → ℝ) (D_z : Set ℂ) : Prop :=
  ∀ z ∈ D_z, IsBiharmonicAt u z

theorem isBiharmonicOn_def (u : ℂ → ℝ) (D_z : Set ℂ) :
    IsBiharmonicOn u D_z ↔ ∀ z ∈ D_z, IsBiharmonicAt u z :=
  Iff.rfl

@[simp, grind =]
theorem isBiharmonicOn_iff (u : ℂ → ℝ) (D_z : Set ℂ) :
    IsBiharmonicOn u D_z ↔ ∀ z ∈ D_z, IsBiharmonicAt u z :=
  Iff.rfl

private lemma contDiffAt_laplacian_of_four {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {z : ℂ} (hf : ContDiffAt ℝ 4 f z) : ContDiffAt ℝ 2 (Δ f) z := by
  have hiter : ContDiffAt ℝ 2 (iteratedFDeriv ℝ 2 f) z :=
    hf.iteratedFDeriv_right (m := 2) (i := 2) (by norm_num)
  have h1 : ContDiffAt ℝ 2 (fun w ↦ iteratedFDeriv ℝ 2 f w ![1, 1]) z :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) F ![1, 1]).contDiff.contDiffAt.comp z
      hiter
  have h2 : ContDiffAt ℝ 2 (fun w ↦ iteratedFDeriv ℝ 2 f w ![Complex.I, Complex.I]) z :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) F
      ![Complex.I, Complex.I]).contDiff.contDiffAt.comp z hiter
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane] using h1.add h2

theorem IsBiharmonicAt.contDiffAt {u : ℂ → ℝ} {z : ℂ} (hu : IsBiharmonicAt u z) :
    ContDiffAt ℝ 4 u z := hu.1

theorem IsBiharmonicAt.harmonicAt_laplacian {u : ℂ → ℝ} {z : ℂ} (hu : IsBiharmonicAt u z) :
    HarmonicAt (Δ u) z :=
  ⟨contDiffAt_laplacian_of_four hu.1, hu.2⟩

theorem IsBiharmonicOn.mono {u : ℂ → ℝ} {D₁ D₂ : Set ℂ} (hu : IsBiharmonicOn u D₂)
    (hsub : D₁ ⊆ D₂) : IsBiharmonicOn u D₁ :=
  fun z hz ↦ hu z (hsub hz)

theorem IsBiharmonicOn.contDiffOn {u : ℂ → ℝ} {D_z : Set ℂ} (hu : IsBiharmonicOn u D_z) :
    ContDiffOn ℝ 4 u D_z :=
  fun z hz ↦ (hu z hz).1.contDiffWithinAt

theorem IsBiharmonicOn.harmonicOnNhd_laplacian {u : ℂ → ℝ} {D_z : Set ℂ}
    (hu : IsBiharmonicOn u D_z) : HarmonicOnNhd (Δ u) D_z :=
  fun z hz ↦ IsBiharmonicAt.harmonicAt_laplacian (hu z hz)

theorem isBiharmonicOn_iff_of_isOpen {u : ℂ → ℝ} {D_z : Set ℂ} (hD : IsOpen D_z) :
    IsBiharmonicOn u D_z ↔ ContDiffOn ℝ 4 u D_z ∧ ∀ z ∈ D_z, Δ (Δ u) z = 0 := by
  constructor
  · intro hu
    exact ⟨hu.contDiffOn, fun z hz ↦ (hu z hz).2.eq_of_nhds⟩
  · rintro ⟨hc, hlap⟩ z hz
    refine ⟨hc.contDiffAt (hD.mem_nhds hz), ?_⟩
    filter_upwards [hD.mem_nhds hz] with w hw
    exact hlap w hw

theorem isBiharmonicOn_iff_harmonicOnNhd_laplacian {u : ℂ → ℝ} {D_z : Set ℂ} (hD : IsOpen D_z) :
    IsBiharmonicOn u D_z ↔ ContDiffOn ℝ 4 u D_z ∧ HarmonicOnNhd (Δ u) D_z := by
  constructor
  · intro hu
    exact ⟨hu.contDiffOn, hu.harmonicOnNhd_laplacian⟩
  · rintro ⟨hc, hharm⟩ z hz
    exact ⟨hc.contDiffAt (hD.mem_nhds hz), (hharm z hz).2⟩

/-- Every harmonic function on a neighborhood of `D_z` is biharmonic on `D_z`. -/
theorem harmonicOnNhd_isBiharmonicOn {u : ℂ → ℝ} {D_z : Set ℂ} (hu : HarmonicOnNhd u D_z) :
    IsBiharmonicOn u D_z := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) z (hu z hz)
  have hharm_ball : HarmonicOnNhd u (ball z r) := fun w hw ↦ hball hw
  obtain ⟨F, hF_an, hF_re⟩ := hharm_ball.exists_analyticOnNhd_ball_re_eq
  have hF_cd : ContDiffAt ℝ 4 (fun w ↦ (F w).re) z := by
    have hcd : ContDiffAt ℝ 4 F z :=
      ((hF_an z (mem_ball_self hr)).contDiffAt (n := 4)).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.contDiffAt.comp z hcd
  have hev : (fun w ↦ (F w).re) =ᶠ[𝓝 z] u := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact hF_re hw
  refine ⟨hF_cd.congr_of_eventuallyEq hev.symm, ?_⟩
  have hlap0 : Δ (Δ u) =ᶠ[𝓝 z] Δ (fun _ : ℂ ↦ (0 : ℝ)) := laplacian_congr_nhds (hu z hz).2
  simpa only [laplacian_const] using hlap0

theorem isBiharmonicAt_const (c : ℝ) (z : ℂ) : IsBiharmonicAt (fun _ ↦ c) z :=
  harmonicOnNhd_isBiharmonicOn (harmonicOnNhd_const c) z (mem_univ z)

theorem isBiharmonicOn_const (c : ℝ) (D_z : Set ℂ) : IsBiharmonicOn (fun _ ↦ c) D_z :=
  fun z _ ↦ isBiharmonicAt_const c z

theorem IsBiharmonicAt.add {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h₁ : IsBiharmonicAt u₁ z)
    (h₂ : IsBiharmonicAt u₂ z) : IsBiharmonicAt (u₁ + u₂) z := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  have hlap12 : Δ (u₁ + u₂) =ᶠ[𝓝 z] Δ u₁ + Δ u₂ := h₁.1.of_le (by norm_num) |>.laplacian_add_nhds
    (h₂.1.of_le (by norm_num))
  have hlap2 : Δ (Δ (u₁ + u₂)) =ᶠ[𝓝 z] Δ (Δ u₁ + Δ u₂) := laplacian_congr_nhds hlap12
  have hadd : Δ (Δ u₁ + Δ u₂) =ᶠ[𝓝 z] Δ (Δ u₁) + Δ (Δ u₂) :=
    (contDiffAt_laplacian_of_four h₁.1).laplacian_add_nhds (contDiffAt_laplacian_of_four h₂.1)
  filter_upwards [hlap2, hadd, h₁.2, h₂.2] with w hw1 hw2 hw3 hw4
  simp only [Pi.add_apply, Pi.zero_apply] at hw1 hw2 hw3 hw4 ⊢
  linarith

theorem IsBiharmonicAt.neg {u : ℂ → ℝ} {z : ℂ} (h : IsBiharmonicAt u z) :
    IsBiharmonicAt (-u) z := by
  refine ⟨h.1.neg, ?_⟩
  have h1 : Δ (-u) = -(Δ u) := laplacian_neg
  have h2 : Δ (Δ (-u)) = -(Δ (Δ u)) := by rw [h1, laplacian_neg]
  filter_upwards [h.2] with w hw
  simp only [h2, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hw ⊢
  exact hw

theorem IsBiharmonicAt.sub {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h₁ : IsBiharmonicAt u₁ z)
    (h₂ : IsBiharmonicAt u₂ z) : IsBiharmonicAt (u₁ - u₂) z := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsBiharmonicAt.const_smul {u : ℂ → ℝ} {z : ℂ} (c : ℝ) (h : IsBiharmonicAt u z) :
    IsBiharmonicAt (c • u) z := by
  refine ⟨h.1.const_smul c, ?_⟩
  have h1 : Δ (c • u) =ᶠ[𝓝 z] c • Δ u := laplacian_smul_nhds c (h.1.of_le (by norm_num))
  have h2 : Δ (Δ (c • u)) =ᶠ[𝓝 z] Δ (c • Δ u) := laplacian_congr_nhds h1
  have h3 : Δ (c • Δ u) =ᶠ[𝓝 z] c • Δ (Δ u) :=
    laplacian_smul_nhds c (contDiffAt_laplacian_of_four h.1)
  filter_upwards [h2, h3, h.2] with w hw1 hw2 hw3
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hw1 hw2 hw3 ⊢
  rw [hw1, hw2, hw3, mul_zero]

theorem IsBiharmonicOn.add {u₁ u₂ : ℂ → ℝ} {D_z : Set ℂ} (h₁ : IsBiharmonicOn u₁ D_z)
    (h₂ : IsBiharmonicOn u₂ D_z) : IsBiharmonicOn (u₁ + u₂) D_z :=
  fun z hz ↦ (h₁ z hz).add (h₂ z hz)

theorem IsBiharmonicOn.neg {u : ℂ → ℝ} {D_z : Set ℂ} (h : IsBiharmonicOn u D_z) :
    IsBiharmonicOn (-u) D_z :=
  fun z hz ↦ (h z hz).neg

theorem IsBiharmonicOn.sub {u₁ u₂ : ℂ → ℝ} {D_z : Set ℂ} (h₁ : IsBiharmonicOn u₁ D_z)
    (h₂ : IsBiharmonicOn u₂ D_z) : IsBiharmonicOn (u₁ - u₂) D_z :=
  fun z hz ↦ (h₁ z hz).sub (h₂ z hz)

theorem IsBiharmonicOn.const_smul {u : ℂ → ℝ} {D_z : Set ℂ} (c : ℝ) (h : IsBiharmonicOn u D_z) :
    IsBiharmonicOn (c • u) D_z :=
  fun z hz ↦ (h z hz).const_smul c

/-! ### Four Real Components and Laplacian of Monogenic Functions -/

/-- The four continuous `ℝ`-linear component projections on `BiharmonicAlgebra`, indexed by
`Fin 4`. -/
@[expose]
def compCLM : Fin 4 → BiharmonicAlgebra →L[ℝ] ℝ
  | 0 => comp1CLM
  | 1 => comp2CLM
  | 2 => comp3CLM
  | 3 => comp4CLM

@[simp] theorem compCLM_zero : compCLM 0 = comp1CLM := rfl

@[simp] theorem compCLM_one : compCLM 1 = comp2CLM := rfl

@[simp] theorem compCLM_two : compCLM 2 = comp3CLM := rfl

@[simp] theorem compCLM_three : compCLM 3 = comp4CLM := rfl

/-- The `l`-th real component (`l : Fin 4`) of `Φ ζ`. -/
@[expose]
def realComp (l : Fin 4) (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (ζ : BiharmonicAlgebra) : ℝ :=
  compCLM l (Φ ζ)

theorem realComp_def (l : Fin 4) (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (ζ : BiharmonicAlgebra) : realComp l Φ ζ = compCLM l (Φ ζ) := rfl

@[simp] theorem realComp_zero (Φ : BiharmonicAlgebra → BiharmonicAlgebra) (ζ : BiharmonicAlgebra) :
    realComp 0 Φ ζ = comp1 (Φ ζ) := rfl

@[simp] theorem realComp_one (Φ : BiharmonicAlgebra → BiharmonicAlgebra) (ζ : BiharmonicAlgebra) :
    realComp 1 Φ ζ = comp2 (Φ ζ) := rfl

@[simp] theorem realComp_two (Φ : BiharmonicAlgebra → BiharmonicAlgebra) (ζ : BiharmonicAlgebra) :
    realComp 2 Φ ζ = comp3 (Φ ζ) := rfl

@[simp] theorem realComp_three (Φ : BiharmonicAlgebra → BiharmonicAlgebra) (ζ : BiharmonicAlgebra) :
    realComp 3 Φ ζ = comp4 (Φ ζ) := rfl

private def mulRightCLM (c : BiharmonicAlgebra) :
    BiharmonicAlgebra →L[ℝ] BiharmonicAlgebra :=
  (LinearMap.mulRight ℝ c).mkContinuous (3 * ‖c‖) fun x ↦ by
    change ‖x * c‖ ≤ (3 * ‖c‖) * ‖x‖
    simpa only [mul_assoc, mul_comm ‖c‖ ‖x‖] using norm_mul_le x c

@[simp]
private lemma mulRightCLM_apply (c x : BiharmonicAlgebra) : mulRightCLM c x = x * c := rfl

private lemma fderiv_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ → F} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) (v u : ℂ) :
    iteratedFDeriv ℝ 2 g z ![u, v] = fderiv ℝ (fun w ↦ fderiv ℝ g w v) z u := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hclm := fderiv_clm_apply hd (differentiableAt_const v)
  have hfun : (fun w ↦ fderiv ℝ g w v) = (fun w ↦ (fderiv ℝ g w) v) := rfl
  rw [hfun, hclm]
  simp

/-- **Sobrero's Laplacian formula**: if `Φ` is monogenic on an open planar domain
`ofPlane '' D_z`, then `Δ (Φ ∘ ofPlane) z = biharmonicDeriv^[2] Φ (ofPlane z) * ρ` for every
`z ∈ D_z`. -/
theorem IsMonogenicOn.laplacian_comp_ofPlane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) {z : ℂ} (hz : z ∈ D_z) :
    Δ (Φ ∘ ofPlane) z = biharmonicDeriv^[2] Φ (ofPlane z) * ρ := by
  have hcd : ContDiffAt ℝ 2 (Φ ∘ ofPlane) z :=
    ((hΦ.contDiffOn_comp_ofPlane hD).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
  have hΨ : IsMonogenicOn (biharmonicDeriv Φ) (ofPlane '' D_z) :=
    hΦ.isMonogenicOn_biharmonicDeriv hD
  have hev1 : (fun w ↦ fderiv ℝ (Φ ∘ ofPlane) w 1) =ᶠ[𝓝 z]
      (biharmonicDeriv Φ ∘ ofPlane) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    rw [hΦ.fderiv_comp_ofPlane hD hw 1, ofPlane_one, e₁_def, mul_one]
    rfl
  have hevI : (fun w ↦ fderiv ℝ (Φ ∘ ofPlane) w Complex.I) =ᶠ[𝓝 z]
      (mulRightCLM e₂ ∘ (biharmonicDeriv Φ ∘ ofPlane)) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    rw [hΦ.fderiv_comp_ofPlane hD hw Complex.I, ofPlane_I]
    rfl
  have hΨ_diff : DifferentiableAt ℝ (biharmonicDeriv Φ ∘ ofPlane) z :=
    (hΨ.differentiableOn_real_comp_ofPlane hD).differentiableAt (hD.mem_nhds hz)
  have h11 : iteratedFDeriv ℝ 2 (Φ ∘ ofPlane) z ![1, 1] =
      biharmonicDeriv^[2] Φ (ofPlane z) := by
    rw [fderiv_apply_eq hcd 1 1, hev1.fderiv_eq, Function.iterate_succ_apply',
      Function.iterate_one]
    rw [hΨ.fderiv_comp_ofPlane hD hz 1, ofPlane_one, e₁_def, mul_one]
  have hII : iteratedFDeriv ℝ 2 (Φ ∘ ofPlane) z ![Complex.I, Complex.I] =
      biharmonicDeriv^[2] Φ (ofPlane z) * e₂ ^ 2 := by
    rw [fderiv_apply_eq hcd Complex.I Complex.I, hevI.fderiv_eq]
    have hcomp := (mulRightCLM e₂).hasFDerivAt.comp z hΨ_diff.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, mulRightCLM_apply,
      hΨ.fderiv_comp_ofPlane hD hz Complex.I, ofPlane_I, Function.iterate_succ_apply',
      Function.iterate_one, sq, mul_assoc]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [h11, hII]
  calc biharmonicDeriv^[2] Φ (ofPlane z) + biharmonicDeriv^[2] Φ (ofPlane z) * e₂ ^ 2
      = biharmonicDeriv^[2] Φ (ofPlane z) * (e₁ ^ 2 + e₂ ^ 2) := by
          rw [e₁_def, one_pow, mul_add, mul_one]
    _ = biharmonicDeriv^[2] Φ (ofPlane z) * ρ := by rw [← ρ_eq_sq_add_sq]

/-- **Biharmonicity of monogenic functions**: `Δ (Δ (Φ ∘ ofPlane)) = 0` on `D_z`. -/
theorem IsMonogenicOn.laplacian_laplacian_comp_ofPlane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) {z : ℂ} (hz : z ∈ D_z) :
    Δ (Δ (Φ ∘ ofPlane)) z = 0 := by
  have hΨ₂ : IsMonogenicOn (biharmonicDeriv^[2] Φ) (ofPlane '' D_z) :=
    hΦ.iterate_biharmonicDeriv hD 2
  have hev : Δ (Φ ∘ ofPlane) =ᶠ[𝓝 z]
      (mulRightCLM ρ ∘ (biharmonicDeriv^[2] Φ ∘ ofPlane)) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    exact hΦ.laplacian_comp_ofPlane hD hw
  have hcd2 : ContDiffAt ℝ 2 (biharmonicDeriv^[2] Φ ∘ ofPlane) z :=
    ((hΨ₂.contDiffOn_comp_ofPlane hD).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
  rw [(laplacian_congr_nhds hev).eq_of_nhds, hcd2.laplacian_CLM_comp_left,
    Function.comp_apply, mulRightCLM_apply, hΨ₂.laplacian_comp_ofPlane hD hz,
    mul_assoc, ← sq, ρ_sq, mul_zero]

/-- Every real component (`Fin 4`) of a monogenic function on an open planar domain
`ofPlane '' D_z` is biharmonic on `D_z`. -/
theorem IsMonogenicOn.isBiharmonicOn_realComp (l : Fin 4)
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    IsBiharmonicOn (fun z ↦ realComp l Φ (ofPlane z)) D_z := by
  intro z hz
  have hcd : ContDiffAt ℝ 4 (Φ ∘ ofPlane) z :=
    ((hΦ.contDiffOn_comp_ofPlane hD).contDiffAt (hD.mem_nhds hz)).of_le (by simp)
  have hcd_comp : ContDiffAt ℝ 4 (fun w ↦ realComp l Φ (ofPlane w)) z :=
    (compCLM l).contDiff.contDiffAt.comp z hcd
  have hlap1 : Δ (fun w ↦ realComp l Φ (ofPlane w)) =ᶠ[𝓝 z]
      (compCLM l ∘ Δ (Φ ∘ ofPlane)) :=
    (hcd.of_le (by norm_num)).laplacian_CLM_comp_left_nhds
  have hcd_lap : ContDiffAt ℝ 2 (Δ (Φ ∘ ofPlane)) z :=
    contDiffAt_laplacian_of_four hcd
  refine ⟨hcd_comp, ?_⟩
  have hlap2 : Δ (Δ (fun w ↦ realComp l Φ (ofPlane w))) =ᶠ[𝓝 z]
      Δ (compCLM l ∘ Δ (Φ ∘ ofPlane)) :=
    laplacian_congr_nhds hlap1
  have hlap3 : Δ (compCLM l ∘ Δ (Φ ∘ ofPlane)) =ᶠ[𝓝 z]
      compCLM l ∘ Δ (Δ (Φ ∘ ofPlane)) :=
    hcd_lap.laplacian_CLM_comp_left_nhds
  filter_upwards [hlap2, hlap3, hD.mem_nhds hz] with w hw1 hw2 hwD
  rw [hw1, hw2, Function.comp_apply, hΦ.laplacian_laplacian_comp_ofPlane hD hwD, map_zero]
  rfl

theorem IsMonogenicOn.isBiharmonicOn_comp1 {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    IsBiharmonicOn (fun z ↦ comp1 (Φ (ofPlane z))) D_z :=
  hΦ.isBiharmonicOn_realComp 0 hD

theorem IsMonogenicOn.isBiharmonicOn_comp2 {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    IsBiharmonicOn (fun z ↦ comp2 (Φ (ofPlane z))) D_z :=
  hΦ.isBiharmonicOn_realComp 1 hD

theorem IsMonogenicOn.isBiharmonicOn_comp3 {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    IsBiharmonicOn (fun z ↦ comp3 (Φ (ofPlane z))) D_z :=
  hΦ.isBiharmonicOn_realComp 2 hD

theorem IsMonogenicOn.isBiharmonicOn_comp4 {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    IsBiharmonicOn (fun z ↦ comp4 (Φ (ofPlane z))) D_z :=
  hΦ.isBiharmonicOn_realComp 3 hD

/-! ### Sobrero--Goursat Representation on Discs and Biholomorphic Disc Images -/

private lemma analyticAt_laplacian_im_smul {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    Δ (fun w : ℂ ↦ w.im • f w) z = (2 : ℝ) • (Complex.I * deriv f z) := by
  have hf_diff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
    hf.eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt
  have hev_fd : fderiv ℝ (fun w : ℂ ↦ w.im • f w) =ᶠ[𝓝 z]
      fun w ↦ w.im • (ContinuousLinearMap.toSpanSingleton ℂ (deriv f w)).restrictScalars ℝ +
        Complex.imCLM.smulRight (f w) := by
    filter_upwards [hf_diff] with w hw
    exact (Complex.imCLM.hasFDerivAt.smul (hw.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  have hcd : ContDiffAt ℝ 2 (fun w : ℂ ↦ w.im • f w) z :=
    Complex.imCLM.contDiff.contDiffAt.smul ((hf.contDiffAt (n := 2)).restrict_scalars ℝ)
  have hf'd : DifferentiableAt ℂ (deriv f) z := hf.deriv.differentiableAt
  have hev_fd1 : (fun w ↦ fderiv ℝ (fun x : ℂ ↦ x.im • f x) w 1) =ᶠ[𝓝 z]
      fun w ↦ w.im • deriv f w := by
    filter_upwards [hev_fd] with w hw1
    rw [hw1]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
      ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.one_im, zero_smul,
      add_zero]
  have hev_fdI : (fun w ↦ fderiv ℝ (fun x : ℂ ↦ x.im • f x) w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ w.im • (Complex.I * deriv f w) + f w := by
    filter_upwards [hev_fd] with w hw1
    rw [hw1]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.I_im, one_smul]
  have hfd_w_1 : HasFDerivAt (fun w : ℂ ↦ w.im • deriv f w)
      (z.im • (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv f) z)).restrictScalars ℝ +
        Complex.imCLM.smulRight (deriv f z)) z :=
    Complex.imCLM.hasFDerivAt.smul (hf'd.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hfd_w_I : HasFDerivAt (fun w ↦ w.im • (Complex.I * deriv f w) + f w)
      ((z.im • (ContinuousLinearMap.toSpanSingleton ℂ
          (Complex.I * deriv (deriv f) z)).restrictScalars ℝ +
        Complex.imCLM.smulRight (Complex.I * deriv f z)) +
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) z := by
    have h1 := hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h2 : HasDerivAt (fun w ↦ Complex.I * deriv f w) (Complex.I * deriv (deriv f) z) z :=
      hf'd.hasDerivAt.const_mul Complex.I
    exact (Complex.imCLM.hasFDerivAt.smul (h2.hasFDerivAt.restrictScalars ℝ)).add h1
  have h11 : iteratedFDeriv ℝ 2 (fun w : ℂ ↦ w.im • f w) z ![1, 1] =
      z.im • deriv (deriv f) z := by
    rw [fderiv_apply_eq hcd 1 1, hev_fd1.fderiv_eq, hfd_w_1.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
      ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.one_im, zero_smul,
      add_zero]
  have hII : iteratedFDeriv ℝ 2 (fun w : ℂ ↦ w.im • f w) z ![Complex.I, Complex.I] =
      (2 : ℝ) • (Complex.I * deriv f z) + z.im • (Complex.I ^ 2 * deriv (deriv f) z) := by
    rw [fderiv_apply_eq hcd Complex.I Complex.I, hev_fdI.fderiv_eq, hfd_w_I.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.I_im, one_smul]
    simp_rw [Complex.real_smul]
    push_cast
    ring
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [h11, hII, Complex.I_sq]
  simp only [neg_mul, one_mul, Complex.real_smul]
  push_cast
  ring

private lemma analyticAt_laplacian_im_mul_im {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    Δ (fun w : ℂ ↦ w.im * (f w).im) z = 2 * (deriv f z).re := by
  have hcd : ContDiffAt ℝ 2 (fun w : ℂ ↦ w.im • f w) z :=
    Complex.imCLM.contDiff.contDiffAt.smul ((hf.contDiffAt (n := 2)).restrict_scalars ℝ)
  have hfun : (fun w : ℂ ↦ w.im * (f w).im) = Complex.imCLM ∘ (fun w : ℂ ↦ w.im • f w) := by
    funext w
    simp [Complex.imCLM_apply, Complex.real_smul]
  rw [hfun, hcd.laplacian_CLM_comp_left, Function.comp_apply, analyticAt_laplacian_im_smul hf]
  rw [map_smul, smul_eq_mul, Complex.imCLM_apply, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- A real harmonic function on a biholomorphic image `σ '' Metric.ball 0 1` of the open unit
disc is the real part of a holomorphic function on `σ '' Metric.ball 0 1`. -/
theorem exists_holomorphic_re_eq_of_biholomorph_ball {σ : ℂ → ℂ} {w : ℂ → ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hw : HarmonicOnNhd w (σ '' ball 0 1)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (σ '' ball 0 1) ∧
      ∀ z ∈ σ '' ball 0 1, (H z).re = w z := by
  have hD : IsOpen (σ '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff hσ_inj
  let g : ℂ → ℂ := fun z ↦ (fderiv ℝ w z 1 : ℂ) - Complex.I * (fderiv ℝ w z Complex.I : ℂ)
  have hg : DifferentiableOn ℂ g (σ '' ball 0 1) := fun z hz ↦
    (HarmonicAt.differentiableAt_complex_partial (hw z hz)).differentiableWithinAt
  obtain ⟨H₀, _, hH₀_deriv⟩ :=
    exists_holomorphic_primitive_on_biholomorph_ball hσ_diff hσ_inj hg
  let z₀ := σ 0
  let H : ℂ → ℂ := fun z ↦ H₀ z - H₀ z₀ + (w z₀ : ℂ)
  have hH_deriv : ∀ z ∈ σ '' ball 0 1, HasDerivAt H (g z) z := fun z hz ↦ by
    simpa only [H] using ((hH₀_deriv z hz).sub_const (H₀ z₀)).add_const (w z₀ : ℂ)
  have hH_diff : DifferentiableOn ℂ H (σ '' ball 0 1) :=
    fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt
  refine ⟨H, hH_diff, ?_⟩
  have hdiff1 : DifferentiableOn ℝ (fun u ↦ (H (σ u)).re) (ball 0 1) := by
    have hσ_r : DifferentiableOn ℝ σ (ball 0 1) := hσ_diff.restrictScalars ℝ
    have hH_r : DifferentiableOn ℝ H (σ '' ball 0 1) := hH_diff.restrictScalars ℝ
    exact Complex.reCLM.differentiable.comp_differentiableOn
      (hH_r.comp hσ_r (mapsTo_image σ (ball 0 1)))
  have hdiff2 : DifferentiableOn ℝ (fun u ↦ w (σ u)) (ball 0 1) := by
    have hσ_r : DifferentiableOn ℝ σ (ball 0 1) := hσ_diff.restrictScalars ℝ
    have hw_r : DifferentiableOn ℝ w (σ '' ball 0 1) := fun z hz ↦
      ((hw z hz).1.differentiableAt two_ne_zero).differentiableWithinAt
    exact hw_r.comp hσ_r (mapsTo_image σ (ball 0 1))
  have heq_on : (ball (0 : ℂ) 1).EqOn (fun u ↦ (H (σ u)).re) (fun u ↦ w (σ u)) := by
    refine (convex_ball 0 1).eqOn_of_fderivWithin_eq hdiff1 hdiff2 isOpen_ball.uniqueDiffOn ?_
      (mem_ball_self zero_lt_one) ?_
    · intro u hu
      have hz : σ u ∈ σ '' ball 0 1 := mem_image_of_mem σ hu
      have hσ_at : DifferentiableAt ℝ σ u :=
        (hσ_diff.differentiableAt (isOpen_ball.mem_nhds hu)).restrictScalars ℝ
      have hH_at : DifferentiableAt ℂ H (σ u) := (hH_deriv (σ u) hz).differentiableAt
      have hH_r : DifferentiableAt ℝ H (σ u) := hH_at.restrictScalars ℝ
      have hw_at : DifferentiableAt ℝ w (σ u) := (hw (σ u) hz).1.differentiableAt two_ne_zero
      have hfd1 : fderivWithin ℝ (fun x ↦ (H (σ x)).re) (ball 0 1) u =
          fderiv ℝ (Complex.reCLM ∘ H ∘ σ) u :=
        fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hu)
          ((Complex.reCLM.differentiableAt.comp (σ u) hH_r).comp u hσ_at)
      have hfd2 : fderivWithin ℝ (fun x ↦ w (σ x)) (ball 0 1) u = fderiv ℝ (w ∘ σ) u :=
        fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hu) (hw_at.comp u hσ_at)
      rw [hfd1, hfd2, fderiv_comp u Complex.reCLM.differentiableAt (hH_r.comp u hσ_at),
        fderiv_comp u hH_r hσ_at, fderiv_comp u hw_at hσ_at, ContinuousLinearMap.fderiv]
      ext v
      simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
      set a := fderiv ℝ σ u v
      have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      rw [hH_at.fderiv_restrictScalars ℝ, (hH_deriv (σ u) hz).hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      nth_rw 2 [ha]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [g, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · simp [H, z₀]
  rintro z ⟨u, hu, rfl⟩
  exact heq_on hu

/-- Helper producing `(φ₁, H)` holomorphic on `σ '' ball 0 1` with
`(H z).re + z.im * (deriv φ₁ z).im = u z`. -/
private lemma exists_pair_of_biharmonic_biholomorph_ball {σ : ℂ → ℂ} {u : ℂ → ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hu : IsBiharmonicOn u (σ '' ball 0 1)) :
    ∃ φ₁ H : ℂ → ℂ, DifferentiableOn ℂ φ₁ (σ '' ball 0 1) ∧
      DifferentiableOn ℂ H (σ '' ball 0 1) ∧
      ∀ z ∈ σ '' ball 0 1, (H z).re + z.im * (deriv φ₁ z).im = u z := by
  have hD : IsOpen (σ '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff hσ_inj
  have hharm_lap : HarmonicOnNhd (Δ u) (σ '' ball 0 1) := hu.harmonicOnNhd_laplacian
  obtain ⟨G, hG_diff, hG_re⟩ :=
    exists_holomorphic_re_eq_of_biholomorph_ball hσ_diff hσ_inj hharm_lap
  have hG2_diff : DifferentiableOn ℂ (fun z ↦ G z / 2) (σ '' ball 0 1) :=
    hG_diff.div_const 2
  obtain ⟨ψ, hψ_diff, hψ_deriv⟩ :=
    exists_holomorphic_primitive_on_biholomorph_ball hσ_diff hσ_inj hG2_diff
  obtain ⟨φ₁, hφ₁_diff, hφ₁_deriv⟩ :=
    exists_holomorphic_primitive_on_biholomorph_ball hσ_diff hσ_inj hψ_diff
  let w₀ : ℂ → ℝ := fun z ↦ u z - z.im * (ψ z).im
  have hw₀_harm : HarmonicOnNhd w₀ (σ '' ball 0 1) := by
    intro z hz
    have hψ_an : AnalyticAt ℂ ψ z := (hψ_diff.analyticOnNhd hD) z hz
    have hψ_im_cd : ContDiffAt ℝ 2 (fun x : ℂ ↦ x.im * (ψ x).im) z := by
      have hcd1 : ContDiffAt ℝ 2 (fun x : ℂ ↦ x.im) z := Complex.imCLM.contDiff.contDiffAt
      have hcd2 : ContDiffAt ℝ 2 (fun x : ℂ ↦ (ψ x).im) z :=
        Complex.imCLM.contDiff.contDiffAt.comp z ((hψ_an.contDiffAt (n := 2)).restrict_scalars ℝ)
      exact hcd1.mul hcd2
    have hu2 : ContDiffAt ℝ 2 u z := (hu z hz).1.of_le (by norm_num)
    refine ⟨hu2.sub hψ_im_cd, ?_⟩
    have hsub := hu2.laplacian_sub_nhds hψ_im_cd
    filter_upwards [hsub, hD.mem_nhds hz] with x hx_sub hx_mem
    have hψ_an_x : AnalyticAt ℂ ψ x := (hψ_diff.analyticOnNhd hD) x hx_mem
    have hlap_im := analyticAt_laplacian_im_mul_im hψ_an_x
    have hderiv_ψ : deriv ψ x = G x / 2 := (hψ_deriv x hx_mem).deriv
    change Δ (u - fun y : ℂ ↦ y.im * (ψ y).im) x = 0
    rw [hx_sub]
    change Δ u x - Δ (fun y : ℂ ↦ y.im * (ψ y).im) x = 0
    rw [hlap_im, hderiv_ψ]
    have hre2 : 2 * (G x / 2).re = (G x).re := by
      simp only [Complex.div_ofNat_re]
      ring
    rw [hre2, hG_re x hx_mem, sub_self]
  obtain ⟨H, hH_diff, hH_re⟩ :=
    exists_holomorphic_re_eq_of_biholomorph_ball hσ_diff hσ_inj hw₀_harm
  refine ⟨φ₁, H, hφ₁_diff, hH_diff, fun z hz ↦ ?_⟩
  rw [(hφ₁_deriv z hz).deriv, hH_re z hz]
  simp only [w₀, sub_add_cancel]

/-- **Sobrero's representation theorem on biholomorphic images of the unit disc**: every real
biharmonic function `u` on `D_z = σ '' Metric.ball 0 1` equals `comp1 (Φ (ofPlane z))` for a
monogenic function `Φ` on `ofPlane '' D_z`. -/
theorem IsBiharmonicOn.exists_monogenic_comp1_eq_of_biholomorph_ball {σ : ℂ → ℂ} {u : ℂ → ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hu : IsBiharmonicOn u (σ '' ball 0 1)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' (σ '' ball 0 1)) ∧
        ∀ z ∈ σ '' ball 0 1, comp1 (Φ (ofPlane z)) = u z := by
  have hD : IsOpen (σ '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff hσ_inj
  obtain ⟨φ₁, H, hφ₁_diff, hH_diff, hrep⟩ :=
    exists_pair_of_biharmonic_biholomorph_ball hσ_diff hσ_inj hu
  let φ₂ : ℂ → ℂ := fun z ↦ (H z - φ₁ z) / 2
  have hφ₂_diff : DifferentiableOn ℂ φ₂ (σ '' ball 0 1) :=
    (hH_diff.sub hφ₁_diff).div_const 2
  refine ⟨ofHolomorphicPair φ₁ φ₂, isMonogenicOn_ofHolomorphicPair hD hφ₁_diff hφ₂_diff, ?_⟩
  intro z hz
  rw [ofHolomorphicPair_ofPlane, comp1_eq_dualFst_add_dualSnd]
  simp only [dualFst_add, dualFst_smul, dualFst_e₁, dualFst_ρ, mul_one, mul_zero, add_zero,
    dualSnd_add, dualSnd_smul, dualSnd_e₁, dualSnd_ρ, zero_add]
  have hre : (φ₁ z).re + 2 * (φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z).re =
      (H z).re + z.im * (deriv φ₁ z).im := by
    simp [φ₂]
    ring
  rw [hre, hrep z hz]

/-- Every real biharmonic function `u` on `σ '' Metric.ball 0 1` equals `comp4 (Φ (ofPlane z))`
for a monogenic function `Φ` on `ofPlane '' (σ '' Metric.ball 0 1)`. -/
theorem IsBiharmonicOn.exists_monogenic_comp4_eq_of_biholomorph_ball {σ : ℂ → ℂ} {u : ℂ → ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hu : IsBiharmonicOn u (σ '' ball 0 1)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' (σ '' ball 0 1)) ∧
        ∀ z ∈ σ '' ball 0 1, comp4 (Φ (ofPlane z)) = u z := by
  have hD : IsOpen (σ '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff hσ_inj
  obtain ⟨φ₁, H, hφ₁_diff, hH_diff, hrep⟩ :=
    exists_pair_of_biharmonic_biholomorph_ball hσ_diff hσ_inj hu
  let φ₂ : ℂ → ℂ := fun z ↦ H z / 2
  have hφ₂_diff : DifferentiableOn ℂ φ₂ (σ '' ball 0 1) := hH_diff.div_const 2
  refine ⟨ofHolomorphicPair φ₁ φ₂, isMonogenicOn_ofHolomorphicPair hD hφ₁_diff hφ₂_diff, ?_⟩
  intro z hz
  rw [ofHolomorphicPair_ofPlane, comp4_eq_dualSnd]
  simp only [dualSnd_add, dualSnd_smul, dualSnd_e₁, mul_zero, dualSnd_ρ, mul_one, zero_add]
  have hre : 2 * (φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z).re =
      (H z).re + z.im * (deriv φ₁ z).im := by
    simp [φ₂]
    ring
  rw [hre, hrep z hz]

/-- Every real biharmonic function `u` on `σ '' Metric.ball 0 1` equals `realComp l Φ (ofPlane z)`
for any chosen component `l : Fin 4` and some monogenic function `Φ`. -/
theorem IsBiharmonicOn.exists_monogenic_realComp_eq_of_biholomorph_ball (l : Fin 4)
    {σ : ℂ → ℂ} {u : ℂ → ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hu : IsBiharmonicOn u (σ '' ball 0 1)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' (σ '' ball 0 1)) ∧
        ∀ z ∈ σ '' ball 0 1, realComp l Φ (ofPlane z) = u z := by
  fin_cases l
  · exact hu.exists_monogenic_comp1_eq_of_biholomorph_ball hσ_diff hσ_inj
  · obtain ⟨Φ₀, hΦ₀, hcomp⟩ := hu.exists_monogenic_comp1_eq_of_biholomorph_ball hσ_diff hσ_inj
    refine ⟨fun ζ ↦ Complex.I • Φ₀ ζ, hΦ₀.smul Complex.I, fun z hz ↦ ?_⟩
    simpa [realComp_one, comp2_def, comp1_def] using hcomp z hz
  · obtain ⟨Φ₀, hΦ₀, hcomp⟩ := hu.exists_monogenic_comp4_eq_of_biholomorph_ball hσ_diff hσ_inj
    refine ⟨fun ζ ↦ (-Complex.I) • Φ₀ ζ, hΦ₀.smul (-Complex.I), fun z hz ↦ ?_⟩
    simpa [realComp_two, comp3_def, comp4_def] using hcomp z hz
  · exact hu.exists_monogenic_comp4_eq_of_biholomorph_ball hσ_diff hσ_inj

/-- **Sobrero's representation theorem on open balls**: every real biharmonic function `u` on
`Metric.ball c R` equals `realComp l Φ (ofPlane z)` for any component `l : Fin 4` and a
monogenic function `Φ` on `ofPlane '' Metric.ball c R`. -/
theorem IsBiharmonicOn.exists_monogenic_realComp_eq_of_ball (l : Fin 4)
    {c : ℂ} {R : ℝ} {u : ℂ → ℝ} (hu : IsBiharmonicOn u (ball c R)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' ball c R) ∧
        ∀ z ∈ ball c R, realComp l Φ (ofPlane z) = u z := by
  by_cases hR : 0 < R
  · let σ : ℂ → ℂ := fun w ↦ c + (R : ℂ) * w
    have hσ_diff : DifferentiableOn ℂ σ (ball 0 1) :=
      ((differentiable_id.const_mul (R : ℂ)).const_add c).differentiableOn
    have hσ_inj : InjOn σ (ball 0 1) := fun w₁ _ w₂ _ hw ↦
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel hw)
    have himg : σ '' ball 0 1 = ball c R := by
      ext z
      simp only [σ, mem_image, mem_ball, dist_eq_norm]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [sub_zero] at hw
        nlinarith
      · intro hz
        refine ⟨(z - c) / (R : ℂ), ?_, ?_⟩
        · rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
          exact hz
        · field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
          ring
    rw [← himg] at hu ⊢
    exact hu.exists_monogenic_realComp_eq_of_biholomorph_ball l hσ_diff hσ_inj
  · have hempty : ball c R = ∅ := ball_eq_empty.mpr (not_lt.mp hR)
    rw [hempty, image_empty]
    exact ⟨fun _ ↦ 0, isMonogenicOn_const 0 ∅, fun _ h ↦ False.elim h⟩

theorem IsBiharmonicOn.exists_monogenic_comp1_eq_of_ball {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu : IsBiharmonicOn u (ball c R)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' ball c R) ∧
        ∀ z ∈ ball c R, comp1 (Φ (ofPlane z)) = u z :=
  hu.exists_monogenic_realComp_eq_of_ball 0

theorem IsBiharmonicOn.exists_monogenic_comp2_eq_of_ball {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu : IsBiharmonicOn u (ball c R)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' ball c R) ∧
        ∀ z ∈ ball c R, comp2 (Φ (ofPlane z)) = u z :=
  hu.exists_monogenic_realComp_eq_of_ball 1

theorem IsBiharmonicOn.exists_monogenic_comp3_eq_of_ball {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu : IsBiharmonicOn u (ball c R)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' ball c R) ∧
        ∀ z ∈ ball c R, comp3 (Φ (ofPlane z)) = u z :=
  hu.exists_monogenic_realComp_eq_of_ball 2

theorem IsBiharmonicOn.exists_monogenic_comp4_eq_of_ball {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu : IsBiharmonicOn u (ball c R)) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' ball c R) ∧
        ∀ z ∈ ball c R, comp4 (Φ (ofPlane z)) = u z :=
  hu.exists_monogenic_realComp_eq_of_ball 3

/-! ### Global Primitives, Monogenic Line Integrals, and Goursat's Representation -/

/-- Global monogenic primitives on the entire biharmonic plane `ofPlane '' univ`. -/
theorem exists_monogenic_primitive_of_univ {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    (hΦ : IsMonogenicOn Φ (ofPlane '' univ)) :
    ∃ Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ₁ (ofPlane '' univ) ∧
      ∀ ζ ∈ ofPlane '' univ, HasBiharmonicDerivAt Φ₁ (Φ ζ) ζ := by
  have h1 : Differentiable ℂ (fun z ↦ dualFst (Φ (ofPlane z))) :=
    differentiableOn_univ.mp (hΦ.differentiableOn_dualFst isOpen_univ)
  have h2 : Differentiable ℂ (fun z ↦ dualSnd (Φ (ofPlane z)) +
      (Complex.I / 2) * (z.im : ℂ) * deriv (fun w ↦ dualFst (Φ (ofPlane w))) z) :=
    differentiableOn_univ.mp (hΦ.differentiableOn_pairSnd isOpen_univ)
  obtain ⟨ψ₁, hψ₁_deriv⟩ := h1.isExactOn_univ
  obtain ⟨ψ₂, hψ₂_deriv⟩ := h2.isExactOn_univ
  have hψ₁_diff : DifferentiableOn ℂ ψ₁ univ := fun z _ ↦
    (hψ₁_deriv z (mem_univ z)).differentiableAt.differentiableWithinAt
  have hψ₂_diff : DifferentiableOn ℂ ψ₂ univ := fun z _ ↦
    (hψ₂_deriv z (mem_univ z)).differentiableAt.differentiableWithinAt
  refine ⟨ofHolomorphicPair ψ₁ ψ₂, isMonogenicOn_ofHolomorphicPair isOpen_univ hψ₁_diff hψ₂_diff,
    ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hmono := isMonogenicOn_ofHolomorphicPair isOpen_univ hψ₁_diff hψ₂_diff
  have hd_at := hmono.hasBiharmonicDerivAt (mem_image_of_mem ofPlane hz)
  have hderiv_ψ₁ : deriv ψ₁ = fun w ↦ dualFst (Φ (ofPlane w)) :=
    funext fun w ↦ (hψ₁_deriv w (mem_univ w)).deriv
  have hformula := hmono.biharmonicDeriv_eq_ofPlane isOpen_univ hz
  have hf1_eq : (fun w ↦ dualFst (ofHolomorphicPair ψ₁ ψ₂ (ofPlane w))) = ψ₁ := by
    ext w; simp
  have hf2_eq : (fun w ↦ dualSnd (ofHolomorphicPair ψ₁ ψ₂ (ofPlane w)) +
      (Complex.I / 2) * (w.im : ℂ) * deriv ψ₁ w) = ψ₂ := by
    ext w
    rw [dualSnd_ofHolomorphicPair, dualFst_ofPlane, dualSnd_ofPlane]
    ring
  rw [hf1_eq, hf2_eq, (hψ₁_deriv z hz).deriv, (hψ₂_deriv z hz).deriv, hderiv_ψ₁] at hformula
  have hΦz_eq : biharmonicDeriv (ofHolomorphicPair ψ₁ ψ₂) (ofPlane z) = Φ (ofPlane z) := by
    rw [hformula]
    apply ext_dual <;> simp
  rwa [hΦz_eq] at hd_at

/-- **Fundamental Theorem of Calculus for monogenic line integrals**: if `Ψ` has biharmonic
derivative `Φ` on `ofPlane '' D_z` (`IsOpen D_z`) and `γ : ℝ → ℂ` is `C¹` in `D_z` on `[[a, b]]`,
then `∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t) = Ψ (ofPlane (γ b)) - Ψ (ofPlane (γ a))`. -/
theorem intervalIntegral_mul_ofPlane_deriv_eq_sub
    {Ψ Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hD : IsOpen D_z) (hΨ : ∀ ζ ∈ ofPlane '' D_z, HasBiharmonicDerivAt Ψ (Φ ζ) ζ)
    (hγ_mem : ∀ t ∈ [[a, b]], γ t ∈ D_z) (hγ_deriv : ∀ t ∈ [[a, b]], HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' [[a, b]]) :
    ∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t) =
      Ψ (ofPlane (γ b)) - Ψ (ofPlane (γ a)) := by
  have hΨm : IsMonogenicOn Ψ (ofPlane '' D_z) :=
    (isMonogenicOn_iff _ _).mpr fun ζ hζ ↦ ⟨Φ ζ, hΨ ζ hζ⟩
  have hΦ_eq : ∀ z ∈ D_z, biharmonicDeriv Ψ (ofPlane z) = Φ (ofPlane z) := fun z hz ↦
    (hΨ _ (mem_image_of_mem ofPlane hz)).biharmonicDeriv_eq
  have hder : ∀ t ∈ [[a, b]], HasDerivAt (fun s : ℝ ↦ Ψ (ofPlane (γ s)))
      (Φ (ofPlane (γ t)) * ofPlane (γ' t)) t := by
    intro t ht
    have hz : γ t ∈ D_z := hγ_mem t ht
    have hcomp := ((hΨm.differentiableOn_real_comp_ofPlane hD).differentiableAt
      (hD.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
    change HasDerivAt (fun s : ℝ ↦ Ψ (ofPlane (γ s)))
      (fderiv ℝ (Ψ ∘ ofPlane) (γ t) (γ' t)) t at hcomp
    have hderiv_eq : fderiv ℝ (Ψ ∘ ofPlane) (γ t) (γ' t) =
        Φ (ofPlane (γ t)) * ofPlane (γ' t) := by
      rw [hΨm.fderiv_comp_ofPlane hD hz (γ' t), hΦ_eq (γ t) hz]
    rwa [hderiv_eq] at hcomp
  have hint : IntervalIntegrable (fun t ↦ Φ (ofPlane (γ t)) * ofPlane (γ' t)) volume a b := by
    have hγ_cont : ContinuousOn γ [[a, b]] := fun t ht ↦
      (hγ_deriv t ht).continuousAt.continuousWithinAt
    have hcontΦ : ContinuousOn (fun t ↦ Φ (ofPlane (γ t))) [[a, b]] := by
      have hc0 := ((hΨm.isMonogenicOn_biharmonicDeriv hD).differentiableOn_real_comp_ofPlane
        hD).continuousOn
      have hc1 : ContinuousOn (fun t ↦ biharmonicDeriv Ψ (ofPlane (γ t))) [[a, b]] :=
        hc0.comp hγ_cont hγ_mem
      exact hc1.congr fun t ht ↦ (hΦ_eq (γ t) (hγ_mem t ht)).symm
    exact (hcontΦ.mul (ofPlane.continuous.comp_continuousOn hγ'_cont)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint

/-- **Cauchy's integral theorem** for monogenic functions on biholomorphic images of `ball 0 1`. -/
theorem intervalIntegral_mul_ofPlane_deriv_eq_zero_of_biholomorph_ball
    {σ : ℂ → ℂ} {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hΦ : IsMonogenicOn Φ (ofPlane '' (σ '' ball 0 1)))
    (hγ_mem : ∀ t ∈ [[a, b]], γ t ∈ σ '' ball 0 1)
    (hγ_deriv : ∀ t ∈ [[a, b]], HasDerivAt γ (γ' t) t) (hγ'_cont : ContinuousOn γ' [[a, b]])
    (hclosed : γ a = γ b) :
    ∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t) = 0 := by
  have hD : IsOpen (σ '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff hσ_inj
  obtain ⟨Ψ, _, hΨ⟩ := exists_monogenic_primitive_of_biholomorph_ball hσ_diff hσ_inj hΦ
  rw [intervalIntegral_mul_ofPlane_deriv_eq_sub hD hΨ hγ_mem hγ_deriv hγ'_cont, hclosed, sub_self]

/-- **Cauchy's integral theorem** for monogenic functions on open complex discs `ball c r`. -/
theorem intervalIntegral_mul_ofPlane_deriv_eq_zero_of_ball
    {c : ℂ} {r : ℝ} {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hΦ : IsMonogenicOn Φ (ofPlane '' ball c r))
    (hγ_mem : ∀ t ∈ [[a, b]], γ t ∈ ball c r)
    (hγ_deriv : ∀ t ∈ [[a, b]], HasDerivAt γ (γ' t) t) (hγ'_cont : ContinuousOn γ' [[a, b]])
    (hclosed : γ a = γ b) :
    ∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t) = 0 := by
  obtain ⟨Ψ, _, hΨ⟩ := exists_monogenic_primitive_of_ball hΦ
  rw [intervalIntegral_mul_ofPlane_deriv_eq_sub isOpen_ball hΨ hγ_mem hγ_deriv hγ'_cont,
    hclosed, sub_self]

/-- **Cauchy's integral theorem** for entire monogenic functions on `ofPlane '' univ`. -/
theorem intervalIntegral_mul_ofPlane_deriv_eq_zero_of_univ
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hΦ : IsMonogenicOn Φ (ofPlane '' univ))
    (hγ_deriv : ∀ t ∈ [[a, b]], HasDerivAt γ (γ' t) t) (hγ'_cont : ContinuousOn γ' [[a, b]])
    (hclosed : γ a = γ b) :
    ∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t) = 0 := by
  obtain ⟨Ψ, _, hΨ⟩ := exists_monogenic_primitive_of_univ hΦ
  rw [intervalIntegral_mul_ofPlane_deriv_eq_sub isOpen_univ hΨ (fun _ _ ↦ mem_univ _)
    hγ_deriv hγ'_cont, hclosed, sub_self]

/-- **Goursat's representation theorem on biholomorphic images of the unit disc**: every real
biharmonic function `u` on `σ '' Metric.ball 0 1` takes the form `Re (conj z * g₁ z + g₂ z)`
for holomorphic functions `g₁, g₂` on `σ '' Metric.ball 0 1`. -/
theorem IsBiharmonicOn.exists_goursat_representation_of_biholomorph_ball {σ : ℂ → ℂ} {u : ℂ → ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hu : IsBiharmonicOn u (σ '' ball 0 1)) :
    ∃ g₁ g₂ : ℂ → ℂ, DifferentiableOn ℂ g₁ (σ '' ball 0 1) ∧
      DifferentiableOn ℂ g₂ (σ '' ball 0 1) ∧
      ∀ z ∈ σ '' ball 0 1, (starRingEnd ℂ z * g₁ z + g₂ z).re = u z := by
  have hD : IsOpen (σ '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff hσ_inj
  obtain ⟨φ₁, H, hφ₁_diff, hH_diff, hrep⟩ :=
    exists_pair_of_biharmonic_biholomorph_ball hσ_diff hσ_inj hu
  let g₁ : ℂ → ℂ := fun z ↦ deriv φ₁ z / 2
  let g₂ : ℂ → ℂ := fun z ↦ H z - z * g₁ z
  have hg₁ : DifferentiableOn ℂ g₁ (σ '' ball 0 1) :=
    (hφ₁_diff.analyticOnNhd hD).deriv.differentiableOn.div_const 2
  have hg₂ : DifferentiableOn ℂ g₂ (σ '' ball 0 1) :=
    hH_diff.sub (differentiableOn_id.mul hg₁)
  refine ⟨g₁, g₂, hg₁, hg₂, fun z hz ↦ ?_⟩
  have hre : (starRingEnd ℂ z * g₁ z + g₂ z).re = (H z).re + z.im * (deriv φ₁ z).im := by
    simp only [g₁, g₂, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  rw [hre, hrep z hz]

/-- **Goursat's representation theorem on open balls**: every real biharmonic function `u` on
`Metric.ball c R` equals `Re (conj z * g₁ z + g₂ z)` for holomorphic `g₁, g₂` on `ball c R`. -/
theorem IsBiharmonicOn.exists_goursat_representation_of_ball {c : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu : IsBiharmonicOn u (ball c R)) :
    ∃ g₁ g₂ : ℂ → ℂ, DifferentiableOn ℂ g₁ (ball c R) ∧
      DifferentiableOn ℂ g₂ (ball c R) ∧
      ∀ z ∈ ball c R, (starRingEnd ℂ z * g₁ z + g₂ z).re = u z := by
  by_cases hR : 0 < R
  · let σ : ℂ → ℂ := fun w ↦ c + (R : ℂ) * w
    have hσ_diff : DifferentiableOn ℂ σ (ball 0 1) :=
      ((differentiable_id.const_mul (R : ℂ)).const_add c).differentiableOn
    have hσ_inj : InjOn σ (ball 0 1) := fun w₁ _ w₂ _ hw ↦
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel hw)
    have himg : σ '' ball 0 1 = ball c R := by
      ext z
      simp only [σ, mem_image, mem_ball, dist_eq_norm]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [sub_zero] at hw
        nlinarith
      · intro hz
        refine ⟨(z - c) / (R : ℂ), ?_, ?_⟩
        · rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
          exact hz
        · field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
          ring
    rw [← himg] at hu ⊢
    exact hu.exists_goursat_representation_of_biholomorph_ball hσ_diff hσ_inj
  · have hempty : ball c R = ∅ := ball_eq_empty.mpr (not_lt.mp hR)
    rw [hempty]
    exact ⟨0, 0, differentiableOn_const 0, differentiableOn_const 0, fun _ h ↦ False.elim h⟩

private lemma exists_pair_of_biharmonic_univ {u : ℂ → ℝ} (hu : IsBiharmonicOn u univ) :
    ∃ φ₁ H : ℂ → ℂ, Differentiable ℂ φ₁ ∧ Differentiable ℂ H ∧
      ∀ z : ℂ, (H z).re + z.im * (deriv φ₁ z).im = u z := by
  obtain ⟨G, hG_an, hG_re⟩ := hu.harmonicOnNhd_laplacian.exists_analyticOnNhd_univ_re_eq
  have hG2 : Differentiable ℂ (fun z ↦ G z / 2) :=
    (differentiableOn_univ.mp hG_an.differentiableOn).div_const 2
  obtain ⟨ψ, hψ_deriv⟩ := hG2.isExactOn_univ
  have hψ_diff : Differentiable ℂ ψ := fun z ↦ (hψ_deriv z (mem_univ z)).differentiableAt
  obtain ⟨φ₁, hφ₁_deriv⟩ := hψ_diff.isExactOn_univ
  have hφ₁_diff : Differentiable ℂ φ₁ := fun z ↦ (hφ₁_deriv z (mem_univ z)).differentiableAt
  let w₀ : ℂ → ℝ := fun z ↦ u z - z.im * (ψ z).im
  have hw₀_harm : HarmonicOnNhd w₀ univ := by
    intro z _
    have hψ_an : AnalyticAt ℂ ψ z := hψ_diff.analyticAt z
    have hψ_im_cd : ContDiffAt ℝ 2 (fun x : ℂ ↦ x.im * (ψ x).im) z :=
      Complex.imCLM.contDiff.contDiffAt.mul
        (Complex.imCLM.contDiff.contDiffAt.comp z ((hψ_an.contDiffAt (n := 2)).restrict_scalars ℝ))
    have hu2 : ContDiffAt ℝ 2 u z := (hu z (mem_univ z)).1.of_le (by norm_num)
    refine ⟨hu2.sub hψ_im_cd, ?_⟩
    filter_upwards [hu2.laplacian_sub_nhds hψ_im_cd] with x hx_sub
    have hlap_im := analyticAt_laplacian_im_mul_im (hψ_diff.analyticAt x)
    have hderiv_ψ : deriv ψ x = G x / 2 := (hψ_deriv x (mem_univ x)).deriv
    change Δ (u - fun y : ℂ ↦ y.im * (ψ y).im) x = 0
    rw [hx_sub]
    change Δ u x - Δ (fun y : ℂ ↦ y.im * (ψ y).im) x = 0
    rw [hlap_im, hderiv_ψ]
    have hre2 : 2 * (G x / 2).re = (G x).re := by
      simp only [Complex.div_ofNat_re]
      ring
    rw [hre2, congrFun hG_re x, sub_self]
  obtain ⟨H, hH_an, hH_re⟩ := hw₀_harm.exists_analyticOnNhd_univ_re_eq
  refine ⟨φ₁, H, hφ₁_diff, differentiableOn_univ.mp hH_an.differentiableOn, fun z ↦ ?_⟩
  rw [(hφ₁_deriv z (mem_univ z)).deriv, congrFun hH_re z]
  simp only [w₀, sub_add_cancel]

/-- **Goursat's representation theorem on `ℂ`**: every entire real biharmonic function `u` takes
the form `Re (conj z * g₁ z + g₂ z)` for entire functions `g₁, g₂ : ℂ → ℂ`. -/
theorem IsBiharmonicOn.exists_goursat_representation_of_univ {u : ℂ → ℝ}
    (hu : IsBiharmonicOn u univ) :
    ∃ g₁ g₂ : ℂ → ℂ, Differentiable ℂ g₁ ∧ Differentiable ℂ g₂ ∧
      ∀ z : ℂ, (starRingEnd ℂ z * g₁ z + g₂ z).re = u z := by
  obtain ⟨φ₁, H, hφ₁_diff, hH_diff, hrep⟩ := exists_pair_of_biharmonic_univ hu
  let g₁ : ℂ → ℂ := fun z ↦ deriv φ₁ z / 2
  let g₂ : ℂ → ℂ := fun z ↦ H z - z * g₁ z
  have hg₁ : Differentiable ℂ g₁ :=
    (differentiableOn_univ.mp (hφ₁_diff.differentiableOn.analyticOnNhd
      isOpen_univ).deriv.differentiableOn).div_const 2
  have hg₂ : Differentiable ℂ g₂ := hH_diff.sub (differentiable_id.mul hg₁)
  refine ⟨g₁, g₂, hg₁, hg₂, fun z ↦ ?_⟩
  have hre : (starRingEnd ℂ z * g₁ z + g₂ z).re = (H z).re + z.im * (deriv φ₁ z).im := by
    simp only [g₁, g₂, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  rw [hre, hrep z]

/-- **Sobrero's representation theorem on `ℂ`**: every entire real biharmonic function `u` equals
`realComp l Φ (ofPlane z)` for any component `l : Fin 4` and an entire monogenic `Φ`. -/
theorem IsBiharmonicOn.exists_monogenic_realComp_eq_of_univ (l : Fin 4) {u : ℂ → ℝ}
    (hu : IsBiharmonicOn u univ) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' univ) ∧ ∀ z : ℂ, realComp l Φ (ofPlane z) = u z := by
  obtain ⟨φ₁, H, hφ₁_diff, hH_diff, hrep⟩ := exists_pair_of_biharmonic_univ hu
  have h1 : ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' univ) ∧ ∀ z : ℂ, comp1 (Φ (ofPlane z)) = u z := by
    let φ₂ : ℂ → ℂ := fun z ↦ (H z - φ₁ z) / 2
    refine ⟨ofHolomorphicPair φ₁ φ₂, isMonogenicOn_ofHolomorphicPair isOpen_univ
      hφ₁_diff.differentiableOn ((hH_diff.sub hφ₁_diff).div_const 2).differentiableOn, fun z ↦ ?_⟩
    rw [ofHolomorphicPair_ofPlane, comp1_eq_dualFst_add_dualSnd]
    simp only [dualFst_add, dualFst_smul, dualFst_e₁, dualFst_ρ, mul_one, mul_zero, add_zero,
      dualSnd_add, dualSnd_smul, dualSnd_e₁, dualSnd_ρ, zero_add]
    have hre : (φ₁ z).re + 2 * (φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z).re =
        (H z).re + z.im * (deriv φ₁ z).im := by
      simp [φ₂]; ring
    rw [hre, hrep z]
  have h4 : ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ (ofPlane '' univ) ∧ ∀ z : ℂ, comp4 (Φ (ofPlane z)) = u z := by
    let φ₂ : ℂ → ℂ := fun z ↦ H z / 2
    refine ⟨ofHolomorphicPair φ₁ φ₂, isMonogenicOn_ofHolomorphicPair isOpen_univ
      hφ₁_diff.differentiableOn (hH_diff.div_const 2).differentiableOn, fun z ↦ ?_⟩
    rw [ofHolomorphicPair_ofPlane, comp4_eq_dualSnd]
    simp only [dualSnd_add, dualSnd_smul, dualSnd_e₁, mul_zero, dualSnd_ρ, mul_one, zero_add]
    have hre : 2 * (φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z).re =
        (H z).re + z.im * (deriv φ₁ z).im := by
      simp [φ₂]; ring
    rw [hre, hrep z]
  fin_cases l
  · exact h1
  · obtain ⟨Φ₀, hΦ₀, hc⟩ := h1
    exact ⟨fun ζ ↦ Complex.I • Φ₀ ζ, hΦ₀.smul Complex.I, fun z ↦ by
      simpa [realComp_one, comp2_def, comp1_def] using hc z⟩
  · obtain ⟨Φ₀, hΦ₀, hc⟩ := h4
    exact ⟨fun ζ ↦ (-Complex.I) • Φ₀ ζ, hΦ₀.smul (-Complex.I), fun z ↦ by
      simpa [realComp_two, comp3_def, comp4_def] using hc z⟩
  · exact h4

/-! ### Canonical Non-Harmonic Biharmonic Benchmark -/

/-- The canonical Airy/radial biharmonic function `z ↦ ‖z‖ ^ 2 = x² + y²` equals
`comp1 (ofPlane z ^ 2)`. -/
theorem comp1_ofPlane_sq (z : ℂ) : comp1 (ofPlane z ^ 2) = ‖z‖ ^ 2 := by
  rw [sq, comp1_def, re_mul, re_ofPlane, im_ofPlane, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
    sq]

/-- `Δ (fun z : ℂ ↦ ‖z‖ ^ 2) z = 4 ≠ 0` everywhere, witnessing a genuinely non-harmonic
biharmonic function. -/
theorem laplacian_normSq (z : ℂ) : Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
  let L : ℂ →L⋆[ℝ] ℂ →L[ℝ] ℝ := (2 : ℕ) • innerSL ℝ
  have hfeq : fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) = ⇑L := by
    funext w
    simp [L, fderiv_norm_sq_apply]
  have h11 : iteratedFDeriv ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z ![1, 1] = 2 := by
    rw [iteratedFDeriv_two_apply, hfeq, L.hasFDerivAt.fderiv]
    simp only [L, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    norm_num
  have hII : iteratedFDeriv ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z ![Complex.I, Complex.I] = 2 := by
    rw [iteratedFDeriv_two_apply, hfeq, L.hasFDerivAt.fderiv]
    simp only [L, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    norm_num
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [h11, hII]
  norm_num

theorem isBiharmonicOn_normSq : IsBiharmonicOn (fun z : ℂ ↦ ‖z‖ ^ 2) univ := by
  have hsq : IsMonogenicOn (fun ζ : BiharmonicAlgebra ↦ ζ ^ 2) (ofPlane '' univ) :=
    (isMonogenicOn_id _).pow 2
  have h1 := hsq.isBiharmonicOn_comp1 isOpen_univ
  intro z hz
  simpa only [comp1_ofPlane_sq] using h1 z hz

end

end BiharmonicAlgebra

end Complex
