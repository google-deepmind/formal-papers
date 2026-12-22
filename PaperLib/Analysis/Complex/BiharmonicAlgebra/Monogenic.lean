/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BiharmonicAlgebra.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Monogenic Functions in Sobrero's Biharmonic Algebra

This module develops Sobrero's monogenicity (biharmonic-algebra differentiability) along the
biharmonic plane `ofPlane : ℂ →ₗᵢ[ℝ] BiharmonicAlgebra`. A function
`Φ : BiharmonicAlgebra → BiharmonicAlgebra` has biharmonic derivative `Φ'` at `ζ`
(`Complex.BiharmonicAlgebra.HasBiharmonicDerivAt Φ Φ' ζ`) when the difference quotient
`(Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹` converges to `Φ'` along the punctured complex
neighborhood `𝓝[≠] (0 : ℂ)`.

On an open planar domain `ofPlane '' D_z` (`IsOpen D_z`), monogenicity is completely
characterized by a pair of holomorphic functions `(φ₁, φ₂)` on `D_z` via Sobrero's
representation `Φ (ofPlane z) = φ₁ z • e₁ + (φ₂ z - (I / 2) * z.im * deriv φ₁ z) • ρ`,
equivalently via the real Cauchy--Riemann equation `∂_y (Φ ∘ ofPlane) = ∂_x (Φ ∘ ofPlane) * e₂`.
Every monogenic function on `ofPlane '' D_z` is `C^∞` in `(x, y)` and closed under iteration
of `biharmonicDeriv`. The module also establishes monogenicity of the Cauchy kernel
`(ofPlane w - ζ)⁻¹`, parametric Cauchy-type interval integrals, and existence and uniqueness of
monogenic primitives on open discs and biholomorphic images of `Metric.ball 0 1`.

## Main declarations

* `Complex.BiharmonicAlgebra.HasBiharmonicDerivAt`, `Complex.BiharmonicAlgebra.IsMonogenicOn`,
  `Complex.BiharmonicAlgebra.biharmonicDeriv`,
  `Complex.BiharmonicAlgebra.hasBiharmonicDerivAt_def`,
  `Complex.BiharmonicAlgebra.hasBiharmonicDerivAt_iff`,
  `Complex.BiharmonicAlgebra.isMonogenicOn_def`,
  `Complex.BiharmonicAlgebra.isMonogenicOn_iff`,
  `Complex.BiharmonicAlgebra.hasBiharmonicDerivAt_iff_tendsto_norm_div`,
  `Complex.BiharmonicAlgebra.hasBiharmonicDerivAt_const`,
  `Complex.BiharmonicAlgebra.hasBiharmonicDerivAt_id`,
  `Complex.BiharmonicAlgebra.HasBiharmonicDerivAt.mul`.
* `Complex.BiharmonicAlgebra.ofHolomorphicPair`,
  `Complex.BiharmonicAlgebra.ofHolomorphicPair_def`,
  `Complex.BiharmonicAlgebra.isMonogenicOn_iff_differentiableOn`,
  `Complex.BiharmonicAlgebra.isMonogenicOn_ofHolomorphicPair`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.biharmonicDeriv_eq_ofPlane`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.isMonogenicOn_biharmonicDeriv`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.contDiffOn_comp_ofPlane`.
* `Complex.BiharmonicAlgebra.IsMonogenicOn.cauchyRiemann`,
  `Complex.BiharmonicAlgebra.isMonogenicOn_iff_differentiableOn_real_cauchyRiemann`.
* `Complex.BiharmonicAlgebra.hasBiharmonicDerivAt_cauchyKernel`,
  `Complex.BiharmonicAlgebra.isMonogenicOn_cauchyKernel`,
  `Complex.BiharmonicAlgebra.isMonogenicOn_intervalIntegral_cauchyKernel`.
* `Complex.BiharmonicAlgebra.exists_holomorphic_primitive_on_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.exists_monogenic_primitive_of_biholomorph_ball`,
  `Complex.BiharmonicAlgebra.exists_monogenic_primitive_of_ball`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.eq_const_of_biharmonicDeriv_eq_zero`,
  `Complex.BiharmonicAlgebra.IsMonogenicOn.eq_add_const_of_biharmonicDeriv_eq`.

## References

* L. Sobrero, *Theorie der ebenen Elastizität unter Benutzung eines Systems hyperkomplexer
  Zahlen*, Hamburger Math. Einzelschriften **17** (1934).
* S. V. Gryshchuk, S. A. Plaksa, *A hypercomplex method for solving piecewise continuous
  biharmonic problem in domains with corner points*, arXiv:2504.17351 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Complex

namespace BiharmonicAlgebra

noncomputable section

/-! ### Biharmonic Derivative, Monogenicity, and Algebraic Calculus -/

/-- `Φ` has biharmonic derivative `Φ'` at `ζ` along the biharmonic plane if
`(Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹ → Φ'` as `w → 0` in `ℂ \ {0}`. -/
def HasBiharmonicDerivAt (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (Φ' ζ : BiharmonicAlgebra) : Prop :=
  Tendsto (fun w : ℂ ↦ (Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹) (𝓝[≠] 0) (𝓝 Φ')

theorem hasBiharmonicDerivAt_def (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (Φ' ζ : BiharmonicAlgebra) :
    HasBiharmonicDerivAt Φ Φ' ζ ↔
      Tendsto (fun w : ℂ ↦ (Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹) (𝓝[≠] 0) (𝓝 Φ') :=
  Iff.rfl

theorem hasBiharmonicDerivAt_iff (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (Φ' ζ : BiharmonicAlgebra) :
    HasBiharmonicDerivAt Φ Φ' ζ ↔
      Tendsto (fun w : ℂ ↦ (Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹) (𝓝[≠] 0) (𝓝 Φ') :=
  Iff.rfl

/-- `Φ` is monogenic on `D ⊆ BiharmonicAlgebra` if it admits a biharmonic derivative at every
point of `D`. -/
def IsMonogenicOn (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (D : Set BiharmonicAlgebra) : Prop :=
  ∀ ζ ∈ D, ∃ Φ', HasBiharmonicDerivAt Φ Φ' ζ

theorem isMonogenicOn_def (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (D : Set BiharmonicAlgebra) :
    IsMonogenicOn Φ D ↔ ∀ ζ ∈ D, ∃ Φ', HasBiharmonicDerivAt Φ Φ' ζ :=
  Iff.rfl

theorem isMonogenicOn_iff (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (D : Set BiharmonicAlgebra) :
    IsMonogenicOn Φ D ↔ ∀ ζ ∈ D, ∃ Φ', HasBiharmonicDerivAt Φ Φ' ζ :=
  Iff.rfl

/-- The biharmonic derivative of `Φ` at `ζ`, defined as the limit of the planar difference
quotient along `𝓝[≠] (0 : ℂ)`. -/
@[expose]
def biharmonicDeriv (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (ζ : BiharmonicAlgebra) : BiharmonicAlgebra :=
  limUnder (𝓝[≠] (0 : ℂ)) fun w ↦ (Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹

theorem biharmonicDeriv_def (Φ : BiharmonicAlgebra → BiharmonicAlgebra)
    (ζ : BiharmonicAlgebra) :
    biharmonicDeriv Φ ζ =
      limUnder (𝓝[≠] (0 : ℂ)) fun w ↦ (Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹ :=
  rfl

theorem HasBiharmonicDerivAt.unique {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ₁ Φ₂ ζ : BiharmonicAlgebra} (h₁ : HasBiharmonicDerivAt Φ Φ₁ ζ)
    (h₂ : HasBiharmonicDerivAt Φ Φ₂ ζ) : Φ₁ = Φ₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasBiharmonicDerivAt.biharmonicDeriv_eq {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (h : HasBiharmonicDerivAt Φ Φ' ζ) :
    biharmonicDeriv Φ ζ = Φ' :=
  h.limUnder_eq

theorem IsMonogenicOn.hasBiharmonicDerivAt {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (hΦ : IsMonogenicOn Φ D) {ζ : BiharmonicAlgebra}
    (hζ : ζ ∈ D) : HasBiharmonicDerivAt Φ (biharmonicDeriv Φ ζ) ζ := by
  obtain ⟨Φ', hΦ'⟩ := hΦ ζ hζ
  rwa [hΦ'.biharmonicDeriv_eq]

theorem IsMonogenicOn.mono {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D₁ D₂ : Set BiharmonicAlgebra} (hΦ : IsMonogenicOn Φ D₂) (hsub : D₁ ⊆ D₂) :
    IsMonogenicOn Φ D₁ :=
  fun ζ hζ ↦ hΦ ζ (hsub hζ)

theorem HasBiharmonicDerivAt.congr_of_eventuallyEq
    {Φ Ψ : BiharmonicAlgebra → BiharmonicAlgebra} {Φ' ζ : BiharmonicAlgebra}
    (hΦ : HasBiharmonicDerivAt Φ Φ' ζ)
    (hfg : (fun w : ℂ ↦ Φ (ζ + ofPlane w)) =ᶠ[𝓝[≠] 0] fun w : ℂ ↦ Ψ (ζ + ofPlane w))
    (h0 : Φ ζ = Ψ ζ) :
    HasBiharmonicDerivAt Ψ Φ' ζ := by
  refine hΦ.congr' ?_
  filter_upwards [hfg] with w hw
  rw [hw, h0]

/-- Planar continuity at `ζ` implied by existence of a biharmonic derivative at `ζ`. -/
theorem HasBiharmonicDerivAt.tendsto_ofPlane {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (h : HasBiharmonicDerivAt Φ Φ' ζ) :
    Tendsto (fun w : ℂ ↦ Φ (ζ + ofPlane w)) (𝓝[≠] 0) (𝓝 (Φ ζ)) := by
  have h0 : Tendsto (fun w : ℂ ↦ ofPlane w) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun w : ℂ ↦ ofPlane w) := ofPlane.continuous
    simpa only [map_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun w : ℂ ↦
      ((Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹) * ofPlane w) (𝓝[≠] 0) (𝓝 (Φ' * 0)) :=
    Filter.Tendsto.mul h h0
  rw [mul_zero] at hmul
  have hdiff : Tendsto (fun w : ℂ ↦ Φ (ζ + ofPlane w) - Φ ζ) (𝓝[≠] 0) (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    rw [mul_assoc, inv_mul_cancel (by simpa only [dualFst_ofPlane] using hw), mul_one]
  simpa using hdiff.add_const (Φ ζ)

/-- Linear-approximation criterion for biharmonic differentiability along the biharmonic plane:
`HasBiharmonicDerivAt Φ L (ofPlane z)` holds iff
`‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w‖ / ‖w‖ → 0` as `w → 0` in `ℂ \ {0}`. -/
theorem hasBiharmonicDerivAt_iff_tendsto_norm_div
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {L : BiharmonicAlgebra} {z : ℂ} :
    HasBiharmonicDerivAt Φ L (ofPlane z) ↔
      Tendsto (fun w : ℂ ↦ ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w‖ / ‖w‖)
        (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · intro h
    have h0 : Tendsto (fun w : ℂ ↦
        3 * ‖(Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L‖)
        (𝓝[≠] 0) (𝓝 0) := by
      have hsub : Tendsto (fun w : ℂ ↦
          (Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [sub_self] using h.sub_const L
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hsub).const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    have hid : Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w =
        ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L) * ofPlane w := by
      rw [← map_add, sub_mul, mul_assoc,
        inv_mul_cancel (by simpa only [dualFst_ofPlane] using hw), mul_one]
    rw [hid]
    calc ‖((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L) * ofPlane w‖ / ‖w‖
        ≤ (3 * ‖(Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L‖ *
            ‖ofPlane w‖) / ‖w‖ := by gcongr; exact norm_mul_le _ _
      _ = 3 * ‖(Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L‖ := by
            rw [norm_ofPlane]
            have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
            field_simp [hw0]
  · intro h
    rw [hasBiharmonicDerivAt_iff]
    have h9 : Tendsto (fun w : ℂ ↦
        9 * (‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w‖ / ‖w‖))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using h.const_mul 9
    have hnorm : Tendsto (fun w : ℂ ↦
        ‖(Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L‖)
        (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h9
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      have hid : (Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹ - L =
          (Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w) * (ofPlane w)⁻¹ := by
        rw [← map_add, sub_mul, sub_mul, mul_assoc,
          mul_inv_cancel (by simpa only [dualFst_ofPlane] using hw), mul_one]
        ring
      rw [hid]
      calc ‖(Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w) * (ofPlane w)⁻¹‖
          ≤ 3 * ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w‖ * ‖(ofPlane w)⁻¹‖ :=
              norm_mul_le _ _
        _ ≤ 3 * ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w‖ * (3 / ‖w‖) := by
              gcongr; exact norm_ofPlane_inv_le w
        _ = 9 * (‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L * ofPlane w‖ / ‖w‖) := by ring
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa only [sub_add_cancel, zero_add] using h0.add_const L

theorem hasBiharmonicDerivAt_const (c ζ : BiharmonicAlgebra) :
    HasBiharmonicDerivAt (fun _ ↦ c) 0 ζ := by
  simp [hasBiharmonicDerivAt_iff]

theorem isMonogenicOn_const (c : BiharmonicAlgebra) (D : Set BiharmonicAlgebra) :
    IsMonogenicOn (fun _ ↦ c) D :=
  fun ζ _ ↦ ⟨0, hasBiharmonicDerivAt_const c ζ⟩

@[simp]
theorem biharmonicDeriv_const (c ζ : BiharmonicAlgebra) :
    biharmonicDeriv (fun _ ↦ c) ζ = 0 :=
  (hasBiharmonicDerivAt_const c ζ).biharmonicDeriv_eq

theorem hasBiharmonicDerivAt_id (ζ : BiharmonicAlgebra) :
    HasBiharmonicDerivAt id 1 ζ := by
  rw [hasBiharmonicDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
  simp only [id_eq, add_sub_cancel_left]
  exact (mul_inv_cancel (by simpa only [dualFst_ofPlane] using hw)).symm

theorem isMonogenicOn_id (D : Set BiharmonicAlgebra) : IsMonogenicOn id D :=
  fun ζ _ ↦ ⟨1, hasBiharmonicDerivAt_id ζ⟩

@[simp]
theorem biharmonicDeriv_id (ζ : BiharmonicAlgebra) : biharmonicDeriv id ζ = 1 :=
  (hasBiharmonicDerivAt_id ζ).biharmonicDeriv_eq

theorem HasBiharmonicDerivAt.add {Φ Ψ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' Ψ' ζ : BiharmonicAlgebra} (hΦ : HasBiharmonicDerivAt Φ Φ' ζ)
    (hΨ : HasBiharmonicDerivAt Ψ Ψ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ Φ x + Ψ x) (Φ' + Ψ') ζ := by
  rw [hasBiharmonicDerivAt_iff]
  refine (Filter.Tendsto.add hΦ hΨ).congr fun w ↦ ?_
  ring

theorem IsMonogenicOn.add {Φ Ψ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (hΦ : IsMonogenicOn Φ D) (hΨ : IsMonogenicOn Ψ D) :
    IsMonogenicOn (fun x ↦ Φ x + Ψ x) D := fun ζ hζ ↦ by
  obtain ⟨Φ', h1⟩ := hΦ ζ hζ
  obtain ⟨Ψ', h2⟩ := hΨ ζ hζ
  exact ⟨Φ' + Ψ', h1.add h2⟩

theorem HasBiharmonicDerivAt.neg {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (hΦ : HasBiharmonicDerivAt Φ Φ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ -Φ x) (-Φ') ζ := by
  rw [hasBiharmonicDerivAt_iff]
  refine (Filter.Tendsto.neg hΦ).congr fun w ↦ ?_
  ring

theorem IsMonogenicOn.neg {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (hΦ : IsMonogenicOn Φ D) :
    IsMonogenicOn (fun x ↦ -Φ x) D := fun ζ hζ ↦ by
  obtain ⟨Φ', h1⟩ := hΦ ζ hζ
  exact ⟨-Φ', h1.neg⟩

theorem HasBiharmonicDerivAt.sub {Φ Ψ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' Ψ' ζ : BiharmonicAlgebra} (hΦ : HasBiharmonicDerivAt Φ Φ' ζ)
    (hΨ : HasBiharmonicDerivAt Ψ Ψ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ Φ x - Ψ x) (Φ' - Ψ') ζ := by
  simpa only [sub_eq_add_neg] using hΦ.add hΨ.neg

theorem IsMonogenicOn.sub {Φ Ψ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (hΦ : IsMonogenicOn Φ D) (hΨ : IsMonogenicOn Ψ D) :
    IsMonogenicOn (fun x ↦ Φ x - Ψ x) D := fun ζ hζ ↦ by
  obtain ⟨Φ', h1⟩ := hΦ ζ hζ
  obtain ⟨Ψ', h2⟩ := hΨ ζ hζ
  exact ⟨Φ' - Ψ', h1.sub h2⟩

theorem HasBiharmonicDerivAt.smul {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (c : ℂ) (hΦ : HasBiharmonicDerivAt Φ Φ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ c • Φ x) (c • Φ') ζ := by
  rw [hasBiharmonicDerivAt_iff]
  refine (hΦ.const_smul c).congr fun w ↦ ?_
  simp only [← smul_sub, smul_mul_assoc]

theorem IsMonogenicOn.smul {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (c : ℂ) (hΦ : IsMonogenicOn Φ D) :
    IsMonogenicOn (fun x ↦ c • Φ x) D := fun ζ hζ ↦ by
  obtain ⟨Φ', h1⟩ := hΦ ζ hζ
  exact ⟨c • Φ', h1.smul c⟩

theorem HasBiharmonicDerivAt.real_smul {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (r : ℝ) (hΦ : HasBiharmonicDerivAt Φ Φ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ r • Φ x) (r • Φ') ζ := by
  convert hΦ.smul (r : ℂ) using 2

theorem IsMonogenicOn.real_smul {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (r : ℝ) (hΦ : IsMonogenicOn Φ D) :
    IsMonogenicOn (fun x ↦ r • Φ x) D := fun ζ hζ ↦ by
  obtain ⟨Φ', h1⟩ := hΦ ζ hζ
  exact ⟨r • Φ', h1.real_smul r⟩

theorem HasBiharmonicDerivAt.mul {Φ Ψ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' Ψ' ζ : BiharmonicAlgebra} (hΦ : HasBiharmonicDerivAt Φ Φ' ζ)
    (hΨ : HasBiharmonicDerivAt Ψ Ψ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ Φ x * Ψ x) (Φ' * Ψ ζ + Φ ζ * Ψ') ζ := by
  rw [hasBiharmonicDerivAt_iff]
  have hlim : Tendsto (fun w : ℂ ↦
      ((Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹) * Ψ (ζ + ofPlane w) +
        Φ ζ * ((Ψ (ζ + ofPlane w) - Ψ ζ) * (ofPlane w)⁻¹))
      (𝓝[≠] 0) (𝓝 (Φ' * Ψ ζ + Φ ζ * Ψ')) :=
    (Filter.Tendsto.mul hΦ hΨ.tendsto_ofPlane).add (tendsto_const_nhds.mul hΨ)
  refine hlim.congr fun w ↦ ?_
  ring

theorem IsMonogenicOn.mul {Φ Ψ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (hΦ : IsMonogenicOn Φ D) (hΨ : IsMonogenicOn Ψ D) :
    IsMonogenicOn (fun x ↦ Φ x * Ψ x) D := fun ζ hζ ↦ by
  obtain ⟨Φ', h1⟩ := hΦ ζ hζ
  obtain ⟨Ψ', h2⟩ := hΨ ζ hζ
  exact ⟨Φ' * Ψ ζ + Φ ζ * Ψ', h1.mul h2⟩

theorem HasBiharmonicDerivAt.const_mul {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (c : BiharmonicAlgebra) (hΦ : HasBiharmonicDerivAt Φ Φ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ c * Φ x) (c * Φ') ζ := by
  simpa using (hasBiharmonicDerivAt_const c ζ).mul hΦ

theorem HasBiharmonicDerivAt.mul_const {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (c : BiharmonicAlgebra) (hΦ : HasBiharmonicDerivAt Φ Φ' ζ) :
    HasBiharmonicDerivAt (fun x ↦ Φ x * c) (Φ' * c) ζ := by
  simpa using hΦ.mul (hasBiharmonicDerivAt_const c ζ)

theorem HasBiharmonicDerivAt.pow {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {Φ' ζ : BiharmonicAlgebra} (hΦ : HasBiharmonicDerivAt Φ Φ' ζ) (n : ℕ) :
    HasBiharmonicDerivAt (fun x ↦ Φ x ^ n)
      ((n : BiharmonicAlgebra) * Φ ζ ^ (n - 1) * Φ') ζ := by
  induction n with
  | zero => simpa using hasBiharmonicDerivAt_const 1 ζ
  | succ n ih =>
    have hmul := ih.mul hΦ
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    have hfun : (fun x ↦ Φ x ^ (n + 1)) = (fun x ↦ Φ x ^ n * Φ x) := by
      funext x; rw [pow_succ]
    rw [hfun]
    convert hmul using 1
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem IsMonogenicOn.pow {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set BiharmonicAlgebra} (hΦ : IsMonogenicOn Φ D) (n : ℕ) :
    IsMonogenicOn (fun x ↦ Φ x ^ n) D := fun ζ hζ ↦ by
  obtain ⟨Φ', h1⟩ := hΦ ζ hζ
  exact ⟨_, h1.pow n⟩

/-! ### Holomorphic-Pair Representation and Smoothness -/

/-- Construct a `BiharmonicAlgebra`-valued function from a pair `(φ₁, φ₂)` of complex functions
via Sobrero's formula
`φ₁ (dualFst ζ) • e₁ + (φ₂ (dualFst ζ) + dualSnd ζ * deriv φ₁ (dualFst ζ)) • ρ`. -/
@[expose]
def ofHolomorphicPair (φ₁ φ₂ : ℂ → ℂ) (ζ : BiharmonicAlgebra) : BiharmonicAlgebra :=
  φ₁ (dualFst ζ) • e₁ + (φ₂ (dualFst ζ) + dualSnd ζ * deriv φ₁ (dualFst ζ)) • ρ

theorem ofHolomorphicPair_def (φ₁ φ₂ : ℂ → ℂ) (ζ : BiharmonicAlgebra) :
    ofHolomorphicPair φ₁ φ₂ ζ =
      φ₁ (dualFst ζ) • e₁ + (φ₂ (dualFst ζ) + dualSnd ζ * deriv φ₁ (dualFst ζ)) • ρ :=
  rfl

@[simp]
theorem dualFst_ofHolomorphicPair (φ₁ φ₂ : ℂ → ℂ) (ζ : BiharmonicAlgebra) :
    dualFst (ofHolomorphicPair φ₁ φ₂ ζ) = φ₁ (dualFst ζ) := by
  rw [ofHolomorphicPair_def]; simp

@[simp]
theorem dualSnd_ofHolomorphicPair (φ₁ φ₂ : ℂ → ℂ) (ζ : BiharmonicAlgebra) :
    dualSnd (ofHolomorphicPair φ₁ φ₂ ζ) = φ₂ (dualFst ζ) + dualSnd ζ * deriv φ₁ (dualFst ζ) := by
  rw [ofHolomorphicPair_def]; simp

theorem ofHolomorphicPair_ofPlane (φ₁ φ₂ : ℂ → ℂ) (z : ℂ) :
    ofHolomorphicPair φ₁ φ₂ (ofPlane z) =
      φ₁ z • e₁ + (φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z) • ρ := by
  rw [ofHolomorphicPair_def, dualFst_ofPlane, dualSnd_ofPlane]
  ring_nf

private lemma quotient_dualFst_eq {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    (ζ : BiharmonicAlgebra) (w : ℂ) :
    dualFst ((Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹) =
      (dualFst (Φ (ζ + ofPlane w)) - dualFst (Φ ζ)) / w := by
  rw [dualFst_mul, dualFst_sub, dualFst_inv, dualFst_ofPlane, div_eq_mul_inv]

private lemma quotient_dualSnd_eq {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    (ζ : BiharmonicAlgebra) {w : ℂ} (hw : w ≠ 0) :
    dualSnd ((Φ (ζ + ofPlane w) - Φ ζ) * (ofPlane w)⁻¹) =
      (dualSnd (Φ (ζ + ofPlane w)) - dualSnd (Φ ζ)) / w +
        ((dualFst (Φ (ζ + ofPlane w)) - dualFst (Φ ζ)) / w) *
          ((Complex.I / 2) * (w.im : ℂ) / w) := by
  rw [dualSnd_mul, dualSnd_sub, dualFst_sub, dualFst_inv, dualSnd_inv,
    dualFst_ofPlane, dualSnd_ofPlane]
  field_simp [hw]
  ring

private lemma quotient_pairSnd_decomp (φ₁ φ₂ : ℂ → ℂ) (z w : ℂ) (hw : w ≠ 0)
    (g : ℂ → ℂ) (hg : ∀ u, g u = φ₂ u - (Complex.I / 2) * (u.im : ℂ) * deriv φ₁ u) :
    (g (z + w) - g z) / w +
        ((φ₁ (z + w) - φ₁ z) / w) * ((Complex.I / 2) * (w.im : ℂ) / w) =
      (φ₂ (z + w) - φ₂ z) / w -
        (Complex.I / 2) * (z.im : ℂ) * ((deriv φ₁ (z + w) - deriv φ₁ z) / w) +
        (Complex.I / 2) * ((w.im : ℂ) / w) *
          ((φ₁ (z + w) - φ₁ z) / w - deriv φ₁ (z + w)) := by
  rw [hg (z + w), hg z, Complex.add_im, Complex.ofReal_add]
  field_simp [hw]
  ring

private lemma tendsto_im_div_mul_zero {e : ℂ → ℂ}
    (he : Tendsto e (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun w : ℂ ↦ (Complex.I / 2) * ((w.im : ℂ) / w) * e w) (𝓝[≠] 0) (𝓝 0) := by
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ))
      (fun w : ℂ ↦ ‖(Complex.I / 2) * ((w.im : ℂ) / w)‖) := by
    refine ⟨1 / 2, eventually_nhdsWithin_of_forall fun w (_ : w ≠ 0) ↦ ?_⟩
    dsimp only
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_div,
      Complex.norm_real, Real.norm_eq_abs]
    have him : |w.im| / ‖w‖ ≤ 1 :=
      div_le_one_of_le₀ (Complex.abs_im_le_norm w) (norm_nonneg w)
    calc (1 / 2 : ℝ) * (|w.im| / ‖w‖) ≤ (1 / 2) * 1 := by gcongr
      _ = 1 / 2 := mul_one _
  simpa only [smul_eq_mul, mul_zero] using hbd.smul_tendsto_zero he

private lemma differentiableOn_deriv_of_open {f : ℂ → ℂ} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hf : DifferentiableOn ℂ f D_z) : DifferentiableOn ℂ (deriv f) D_z :=
  (hf.analyticOnNhd hD).deriv.differentiableOn

/-- **Holomorphic-pair characterization of monogenicity**: on an open planar set `ofPlane '' D_z`,
`Φ` is monogenic iff its scalar dual component `φ₁ z = dualFst (Φ (ofPlane z))` and corrected
nilpotent component `φ₂ z = dualSnd (Φ (ofPlane z)) + (I / 2) * z.im * deriv φ₁ z` are both
complex differentiable on `D_z`. -/
theorem isMonogenicOn_iff_differentiableOn {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) :
    IsMonogenicOn Φ (ofPlane '' D_z) ↔
      DifferentiableOn ℂ (fun z ↦ dualFst (Φ (ofPlane z))) D_z ∧
      DifferentiableOn ℂ (fun z ↦ dualSnd (Φ (ofPlane z)) +
        (Complex.I / 2) * (z.im : ℂ) * deriv (fun w ↦ dualFst (Φ (ofPlane w))) z) D_z := by
  set φ₁ : ℂ → ℂ := fun z ↦ dualFst (Φ (ofPlane z))
  set g : ℂ → ℂ := fun z ↦ dualSnd (Φ (ofPlane z))
  set φ₂ : ℂ → ℂ := fun z ↦ g z + (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z
  constructor
  · intro hΦ
    have hφ₁ : DifferentiableOn ℂ φ₁ D_z := by
      intro z hz
      obtain ⟨Φ', hΦ'⟩ := hΦ (ofPlane z) (mem_image_of_mem ofPlane hz)
      have ht := (continuous_dualFst.tendsto Φ').comp hΦ'
      have hd : HasDerivAt φ₁ (dualFst Φ') z := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (_ : w ≠ 0)
        change ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹).dualFst =
          w⁻¹ • (φ₁ (z + w) - φ₁ z)
        rw [quotient_dualFst_eq _ w, ← map_add, smul_eq_mul, inv_mul_eq_div]
      exact hd.differentiableAt.differentiableWithinAt
    refine ⟨hφ₁, fun z hz ↦ ?_⟩
    obtain ⟨Φ', hΦ'⟩ := hΦ (ofPlane z) (mem_image_of_mem ofPlane hz)
    have hφ₁d : DifferentiableAt ℂ φ₁ z := hφ₁.differentiableAt (hD.mem_nhds hz)
    have hφ₁'d : DifferentiableAt ℂ (deriv φ₁) z :=
      (differentiableOn_deriv_of_open hD hφ₁).differentiableAt (hD.mem_nhds hz)
    have hlimSnd : Tendsto (fun w : ℂ ↦
        (g (z + w) - g z) / w +
          ((φ₁ (z + w) - φ₁ z) / w) * ((Complex.I / 2) * (w.im : ℂ) / w))
        (𝓝[≠] 0) (𝓝 (dualSnd Φ')) := by
      have ht := (continuous_dualSnd.tendsto Φ').comp hΦ'
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      change ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹).dualSnd = _
      rw [quotient_dualSnd_eq _ hw, ← map_add]
    have hslope1 : Tendsto (fun w : ℂ ↦ (φ₁ (z + w) - φ₁ z) / w)
        (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) := by
      simpa only [smul_eq_mul, inv_mul_eq_div] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hφ₁d.hasDerivAt)
    have hcont1' : Tendsto (fun w : ℂ ↦ deriv φ₁ (z + w)) (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) :=
      ((hφ₁'d.continuousAt.tendsto.comp
        ((continuous_const.add continuous_id).tendsto 0 |>.trans (by simp))).mono_left
        nhdsWithin_le_nhds)
    have herr : Tendsto (fun w : ℂ ↦ (φ₁ (z + w) - φ₁ z) / w - deriv φ₁ (z + w))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self] using hslope1.sub hcont1'
    have hterm3 := tendsto_im_div_mul_zero herr
    have hslope1' : Tendsto (fun w : ℂ ↦
        (Complex.I / 2) * (z.im : ℂ) * ((deriv φ₁ (z + w) - deriv φ₁ z) / w))
        (𝓝[≠] 0) (𝓝 ((Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z)) :=
      Tendsto.const_mul ((Complex.I / 2) * (z.im : ℂ))
        (by simpa only [smul_eq_mul, inv_mul_eq_div] using
          hasDerivAt_iff_tendsto_slope_zero.mp hφ₁'d.hasDerivAt)
    have hlim2 : Tendsto (fun w : ℂ ↦ (φ₂ (z + w) - φ₂ z) / w)
        (𝓝[≠] 0) (𝓝 (dualSnd Φ' + (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z)) := by
      have hcomb := (hlimSnd.add hslope1').sub hterm3
      have heq : (dualSnd Φ' + (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z - 0) =
          dualSnd Φ' + (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z := sub_zero _
      rw [heq] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      have hdec := quotient_pairSnd_decomp φ₁ φ₂ z w hw g
        (fun u ↦ by simp only [φ₂]; ring)
      rw [hdec]
      ring
    have hd2 : HasDerivAt φ₂
        (dualSnd Φ' + (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simpa only [smul_eq_mul, inv_mul_eq_div] using hlim2
    exact hd2.differentiableAt.differentiableWithinAt
  · rintro ⟨hφ₁, hφ₂⟩ _ ⟨z, hz, rfl⟩
    have hφ₁d : DifferentiableAt ℂ φ₁ z := hφ₁.differentiableAt (hD.mem_nhds hz)
    have hφ₂d : DifferentiableAt ℂ φ₂ z := hφ₂.differentiableAt (hD.mem_nhds hz)
    have hφ₁'d : DifferentiableAt ℂ (deriv φ₁) z :=
      (differentiableOn_deriv_of_open hD hφ₁).differentiableAt (hD.mem_nhds hz)
    let Φ' : BiharmonicAlgebra :=
      deriv φ₁ z • e₁ + (deriv φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z) • ρ
    refine ⟨Φ', ?_⟩
    rw [hasBiharmonicDerivAt_iff]
    have hfst : Tendsto (fun w : ℂ ↦
        dualFst ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹))
        (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) := by
      have hslope1 : Tendsto (fun w : ℂ ↦ (φ₁ (z + w) - φ₁ z) / w)
          (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) := by
        simpa only [smul_eq_mul, inv_mul_eq_div] using
          hasDerivAt_iff_tendsto_slope_zero.mp hφ₁d.hasDerivAt
      refine hslope1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (_ : w ≠ 0)
      rw [quotient_dualFst_eq _ w, ← map_add]
    have hsnd : Tendsto (fun w : ℂ ↦
        dualSnd ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹))
        (𝓝[≠] 0) (𝓝 (deriv φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z)) := by
      have hslope1 : Tendsto (fun w : ℂ ↦ (φ₁ (z + w) - φ₁ z) / w)
          (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) := by
        simpa only [smul_eq_mul, inv_mul_eq_div] using
          hasDerivAt_iff_tendsto_slope_zero.mp hφ₁d.hasDerivAt
      have hcont1' : Tendsto (fun w : ℂ ↦ deriv φ₁ (z + w)) (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) :=
        (hφ₁'d.continuousAt.tendsto.comp
          ((continuous_const.add continuous_id).tendsto 0 |>.trans (by simp))).mono_left
          nhdsWithin_le_nhds
      have herr := tendsto_im_div_mul_zero (by simpa only [sub_self] using hslope1.sub hcont1')
      have hslope2 : Tendsto (fun w : ℂ ↦ (φ₂ (z + w) - φ₂ z) / w)
          (𝓝[≠] 0) (𝓝 (deriv φ₂ z)) := by
        simpa only [smul_eq_mul, inv_mul_eq_div] using
          hasDerivAt_iff_tendsto_slope_zero.mp hφ₂d.hasDerivAt
      have hslope1' : Tendsto (fun w : ℂ ↦
          (Complex.I / 2) * (z.im : ℂ) * ((deriv φ₁ (z + w) - deriv φ₁ z) / w))
          (𝓝[≠] 0) (𝓝 ((Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z)) :=
        Tendsto.const_mul _ (by simpa only [smul_eq_mul, inv_mul_eq_div] using
          hasDerivAt_iff_tendsto_slope_zero.mp hφ₁'d.hasDerivAt)
      have hcomb := (hslope2.sub hslope1').add herr
      rw [add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      rw [quotient_dualSnd_eq _ hw, ← map_add]
      exact (quotient_pairSnd_decomp φ₁ φ₂ z w hw g
        (fun u ↦ by simp only [φ₂]; ring)).symm
    have hrecomp : Tendsto (fun w : ℂ ↦
        dualFst ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹) • e₁ +
          dualSnd ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹) • ρ)
        (𝓝[≠] 0) (𝓝 (deriv φ₁ z • e₁ +
          (deriv φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z) • ρ)) :=
      (hfst.smul tendsto_const_nhds).add (hsnd.smul tendsto_const_nhds)
    refine hrecomp.congr fun w ↦ ?_
    exact (eq_add_smul_ρ _).symm

theorem IsMonogenicOn.differentiableOn_dualFst {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    DifferentiableOn ℂ (fun z ↦ dualFst (Φ (ofPlane z))) D_z :=
  ((isMonogenicOn_iff_differentiableOn hD).mp hΦ).1

theorem IsMonogenicOn.differentiableOn_pairSnd {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    DifferentiableOn ℂ (fun z ↦ dualSnd (Φ (ofPlane z)) +
      (Complex.I / 2) * (z.im : ℂ) * deriv (fun w ↦ dualFst (Φ (ofPlane w))) z) D_z :=
  ((isMonogenicOn_iff_differentiableOn hD).mp hΦ).2

theorem IsMonogenicOn.eq_ofHolomorphicPair_on_plane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} (z : ℂ) :
    Φ (ofPlane z) = ofHolomorphicPair (fun w ↦ dualFst (Φ (ofPlane w)))
      (fun w ↦ dualSnd (Φ (ofPlane w)) +
        (Complex.I / 2) * (w.im : ℂ) * deriv (fun u ↦ dualFst (Φ (ofPlane u))) w)
      (ofPlane z) := by
  apply ext_dual
  · rw [dualFst_ofHolomorphicPair, dualFst_ofPlane]
  · rw [dualSnd_ofHolomorphicPair, dualFst_ofPlane, dualSnd_ofPlane]
    ring

/-- Explicit monogenicity of `ofHolomorphicPair φ₁ φ₂` on `ofPlane '' D_z` when `φ₁` and `φ₂`
are holomorphic on an open set `D_z`. -/
theorem isMonogenicOn_ofHolomorphicPair {φ₁ φ₂ : ℂ → ℂ} {D_z : Set ℂ} (hD : IsOpen D_z)
    (h1 : DifferentiableOn ℂ φ₁ D_z) (h2 : DifferentiableOn ℂ φ₂ D_z) :
    IsMonogenicOn (ofHolomorphicPair φ₁ φ₂) (ofPlane '' D_z) := by
  rw [isMonogenicOn_iff_differentiableOn hD]
  have hf1 : (fun z ↦ dualFst (ofHolomorphicPair φ₁ φ₂ (ofPlane z))) = φ₁ := by
    ext z; simp
  rw [hf1]
  have hf2 : (fun z ↦ dualSnd (ofHolomorphicPair φ₁ φ₂ (ofPlane z)) +
      (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z) = φ₂ := by
    ext z
    rw [dualSnd_ofHolomorphicPair, dualFst_ofPlane, dualSnd_ofPlane]
    ring
  rw [hf2]
  exact ⟨h1, h2⟩

/-- Explicit formula for `biharmonicDeriv Φ (ofPlane z)` in terms of the holomorphic pair
`(φ₁, φ₂)` on an open planar domain `D_z`. -/
theorem IsMonogenicOn.biharmonicDeriv_eq_ofPlane {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z))
    {z : ℂ} (hz : z ∈ D_z) :
    biharmonicDeriv Φ (ofPlane z) =
      deriv (fun w ↦ dualFst (Φ (ofPlane w))) z • e₁ +
        (deriv (fun w ↦ dualSnd (Φ (ofPlane w)) +
            (Complex.I / 2) * (w.im : ℂ) * deriv (fun u ↦ dualFst (Φ (ofPlane u))) w) z -
          (Complex.I / 2) * (z.im : ℂ) *
            deriv (deriv (fun w ↦ dualFst (Φ (ofPlane w)))) z) • ρ := by
  set φ₁ : ℂ → ℂ := fun w ↦ dualFst (Φ (ofPlane w))
  set g : ℂ → ℂ := fun w ↦ dualSnd (Φ (ofPlane w))
  set φ₂ : ℂ → ℂ := fun w ↦ g w + (Complex.I / 2) * (w.im : ℂ) * deriv φ₁ w
  have h1 : DifferentiableOn ℂ φ₁ D_z := hΦ.differentiableOn_dualFst hD
  have h2 : DifferentiableOn ℂ φ₂ D_z := hΦ.differentiableOn_pairSnd hD
  have hΦz := hΦ.hasBiharmonicDerivAt (mem_image_of_mem ofPlane hz)
  have hfst : dualFst (biharmonicDeriv Φ (ofPlane z)) = deriv φ₁ z := by
    have ht := (continuous_dualFst.tendsto (biharmonicDeriv Φ (ofPlane z))).comp hΦz
    have hd : HasDerivAt φ₁ (dualFst (biharmonicDeriv Φ (ofPlane z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (_ : w ≠ 0)
      change ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹).dualFst =
        w⁻¹ • (φ₁ (z + w) - φ₁ z)
      rw [quotient_dualFst_eq _ w, ← map_add, smul_eq_mul, inv_mul_eq_div]
    exact hd.deriv.symm
  have hsnd : dualSnd (biharmonicDeriv Φ (ofPlane z)) =
      deriv φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z := by
    have hφ₁d : DifferentiableAt ℂ φ₁ z := h1.differentiableAt (hD.mem_nhds hz)
    have hφ₂d : DifferentiableAt ℂ φ₂ z := h2.differentiableAt (hD.mem_nhds hz)
    have hφ₁'d : DifferentiableAt ℂ (deriv φ₁) z :=
      (differentiableOn_deriv_of_open hD h1).differentiableAt (hD.mem_nhds hz)
    have hlimSnd : Tendsto (fun w : ℂ ↦
        (g (z + w) - g z) / w +
          ((φ₁ (z + w) - φ₁ z) / w) * ((Complex.I / 2) * (w.im : ℂ) / w))
        (𝓝[≠] 0) (𝓝 (dualSnd (biharmonicDeriv Φ (ofPlane z)))) := by
      have ht := (continuous_dualSnd.tendsto (biharmonicDeriv Φ (ofPlane z))).comp hΦz
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      change ((Φ (ofPlane z + ofPlane w) - Φ (ofPlane z)) * (ofPlane w)⁻¹).dualSnd = _
      rw [quotient_dualSnd_eq _ hw, ← map_add]
    have hslope1 : Tendsto (fun w : ℂ ↦ (φ₁ (z + w) - φ₁ z) / w)
        (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) := by
      simpa only [smul_eq_mul, inv_mul_eq_div] using
        hasDerivAt_iff_tendsto_slope_zero.mp hφ₁d.hasDerivAt
    have hcont1' : Tendsto (fun w : ℂ ↦ deriv φ₁ (z + w)) (𝓝[≠] 0) (𝓝 (deriv φ₁ z)) :=
      (hφ₁'d.continuousAt.tendsto.comp
        ((continuous_const.add continuous_id).tendsto 0 |>.trans (by simp))).mono_left
        nhdsWithin_le_nhds
    have herr := tendsto_im_div_mul_zero (by simpa only [sub_self] using hslope1.sub hcont1')
    have hslope2 : Tendsto (fun w : ℂ ↦ (φ₂ (z + w) - φ₂ z) / w)
        (𝓝[≠] 0) (𝓝 (deriv φ₂ z)) := by
      simpa only [smul_eq_mul, inv_mul_eq_div] using
        hasDerivAt_iff_tendsto_slope_zero.mp hφ₂d.hasDerivAt
    have hslope1' : Tendsto (fun w : ℂ ↦
        (Complex.I / 2) * (z.im : ℂ) * ((deriv φ₁ (z + w) - deriv φ₁ z) / w))
        (𝓝[≠] 0) (𝓝 ((Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z)) :=
      Tendsto.const_mul _ (by simpa only [smul_eq_mul, inv_mul_eq_div] using
        hasDerivAt_iff_tendsto_slope_zero.mp hφ₁'d.hasDerivAt)
    have hcomb := (hslope2.sub hslope1').add herr
    rw [add_zero] at hcomb
    have hlim' : Tendsto (fun w : ℂ ↦
        (g (z + w) - g z) / w +
          ((φ₁ (z + w) - φ₁ z) / w) * ((Complex.I / 2) * (w.im : ℂ) / w))
        (𝓝[≠] 0) (𝓝 (deriv φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z)) := by
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      exact (quotient_pairSnd_decomp φ₁ φ₂ z w hw g
        (fun u ↦ by simp only [φ₂]; ring)).symm
    exact tendsto_nhds_unique hlimSnd hlim'
  rw [eq_add_smul_ρ (biharmonicDeriv Φ (ofPlane z)), hfst, hsnd]

theorem IsMonogenicOn.dualFst_biharmonicDeriv_ofPlane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) {z : ℂ} (hz : z ∈ D_z) :
    dualFst (biharmonicDeriv Φ (ofPlane z)) = deriv (fun w ↦ dualFst (Φ (ofPlane w))) z := by
  rw [hΦ.biharmonicDeriv_eq_ofPlane hD hz]
  simp

theorem IsMonogenicOn.pairSnd_biharmonicDeriv_ofPlane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) {z : ℂ} (hz : z ∈ D_z) :
    dualSnd (biharmonicDeriv Φ (ofPlane z)) +
        (Complex.I / 2) * (z.im : ℂ) *
          deriv (fun w ↦ dualFst (biharmonicDeriv Φ (ofPlane w))) z =
      deriv (fun w ↦ dualSnd (Φ (ofPlane w)) +
        (Complex.I / 2) * (w.im : ℂ) * deriv (fun u ↦ dualFst (Φ (ofPlane u))) w) z := by
  have heq : EqOn (fun w ↦ dualFst (biharmonicDeriv Φ (ofPlane w)))
      (deriv (fun w ↦ dualFst (Φ (ofPlane w)))) D_z := fun w hw ↦
    hΦ.dualFst_biharmonicDeriv_ofPlane hD hw
  have hderiv : deriv (fun w ↦ dualFst (biharmonicDeriv Φ (ofPlane w))) z =
      deriv (deriv (fun w ↦ dualFst (Φ (ofPlane w)))) z :=
    (Filter.EventuallyEq.deriv_eq (heq.eventuallyEq_of_mem (hD.mem_nhds hz)))
  rw [hderiv, hΦ.biharmonicDeriv_eq_ofPlane hD hz]
  simp only [dualSnd_add, dualSnd_smul, dualSnd_e₁, mul_zero, dualSnd_ρ, mul_one, zero_add]
  ring

/-- The biharmonic derivative of a monogenic function on `ofPlane '' D_z` (`IsOpen D_z`) is
again monogenic on `ofPlane '' D_z`. -/
theorem IsMonogenicOn.isMonogenicOn_biharmonicDeriv
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    IsMonogenicOn (biharmonicDeriv Φ) (ofPlane '' D_z) := by
  rw [isMonogenicOn_iff_differentiableOn hD]
  have h1 := hΦ.differentiableOn_dualFst hD
  have h2 := hΦ.differentiableOn_pairSnd hD
  have h1' : DifferentiableOn ℂ (deriv fun w ↦ dualFst (Φ (ofPlane w))) D_z :=
    differentiableOn_deriv_of_open hD h1
  have h2' : DifferentiableOn ℂ (deriv fun w ↦ dualSnd (Φ (ofPlane w)) +
      (Complex.I / 2) * (w.im : ℂ) * deriv (fun u ↦ dualFst (Φ (ofPlane u))) w) D_z :=
    differentiableOn_deriv_of_open hD h2
  refine ⟨h1'.congr fun z hz ↦ hΦ.dualFst_biharmonicDeriv_ofPlane hD hz,
    h2'.congr fun z hz ↦ hΦ.pairSnd_biharmonicDeriv_ofPlane hD hz⟩

/-- Every iterated biharmonic derivative `biharmonicDeriv^[n] Φ` of a monogenic function on an
open planar domain `ofPlane '' D_z` is again monogenic on `ofPlane '' D_z`. -/
theorem IsMonogenicOn.iterate_biharmonicDeriv
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) (n : ℕ) :
    IsMonogenicOn (biharmonicDeriv^[n] Φ) (ofPlane '' D_z) := by
  induction n with
  | zero => exact hΦ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.isMonogenicOn_biharmonicDeriv hD

/-- Every monogenic function on an open planar domain `ofPlane '' D_z` is `C^∞` in the planar
variable `z ∈ D_z`. -/
theorem IsMonogenicOn.contDiffOn_comp_ofPlane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    ContDiffOn ℝ ⊤ (Φ ∘ ofPlane) D_z := by
  set φ₁ : ℂ → ℂ := fun z ↦ dualFst (Φ (ofPlane z))
  set φ₂ : ℂ → ℂ := fun z ↦ dualSnd (Φ (ofPlane z)) +
    (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z
  have h1 : ContDiffOn ℝ ⊤ φ₁ D_z :=
    (((hΦ.differentiableOn_dualFst hD).analyticOnNhd hD).contDiffOn
      hD.uniqueDiffOn).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ⊤ φ₂ D_z :=
    (((hΦ.differentiableOn_pairSnd hD).analyticOnNhd hD).contDiffOn
      hD.uniqueDiffOn).restrict_scalars ℝ
  have h1' : ContDiffOn ℝ ⊤ (deriv φ₁) D_z :=
    (((differentiableOn_deriv_of_open hD (hΦ.differentiableOn_dualFst hD)).analyticOnNhd
      hD).contDiffOn hD.uniqueDiffOn).restrict_scalars ℝ
  have him : ContDiffOn ℝ ⊤ (fun z : ℂ ↦ (z.im : ℂ)) D_z :=
    (Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffOn
  let smulE1 : ℂ →L[ℝ] BiharmonicAlgebra :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight e₁).restrictScalars ℝ
  let smulRho : ℂ →L[ℝ] BiharmonicAlgebra :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight ρ).restrictScalars ℝ
  have hsmul : ContDiffOn ℝ ⊤ (fun z : ℂ ↦
      smulE1 (φ₁ z) + smulRho (φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z)) D_z :=
    (smulE1.contDiff.contDiffOn.comp h1 (mapsTo_univ _ _)).add
      (smulRho.contDiff.contDiffOn.comp
        (h2.sub ((contDiffOn_const.mul him).mul h1')) (mapsTo_univ _ _))
  refine hsmul.congr fun z _ ↦ ?_
  change Φ (ofPlane z) = φ₁ z • e₁ + (φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv φ₁ z) • ρ
  rw [eq_add_smul_ρ (Φ (ofPlane z))]
  simp only [φ₁, φ₂, add_sub_cancel_right]

/-! ### Cauchy--Riemann Characterization -/

private lemma ofPlane_eq_add_smul_ρ (v : ℂ) :
    ofPlane v = v • e₁ - ((Complex.I / 2) * (v.im : ℂ)) • ρ := by
  apply ext_dual
  · simp
  · simp [sub_eq_add_neg]

/-- A monogenic function on an open planar domain `ofPlane '' D_z` is real-differentiable on
`D_z`. -/
theorem IsMonogenicOn.differentiableOn_real_comp_ofPlane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) :
    DifferentiableOn ℝ (Φ ∘ ofPlane) D_z :=
  (hΦ.contDiffOn_comp_ofPlane hD).differentiableOn (by simp)

/-- Directional derivative formula `fderiv ℝ (Φ ∘ ofPlane) z v = biharmonicDeriv Φ (ofPlane z) *
ofPlane v` for monogenic `Φ` on an open planar set `ofPlane '' D_z`. -/
theorem IsMonogenicOn.fderiv_comp_ofPlane
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hΦ : IsMonogenicOn Φ (ofPlane '' D_z)) {z : ℂ} (hz : z ∈ D_z) (v : ℂ) :
    fderiv ℝ (Φ ∘ ofPlane) z v = biharmonicDeriv Φ (ofPlane z) * ofPlane v := by
  set φ₁ : ℂ → ℂ := fun w ↦ dualFst (Φ (ofPlane w))
  set φ₂ : ℂ → ℂ := fun w ↦ dualSnd (Φ (ofPlane w)) +
    (Complex.I / 2) * (w.im : ℂ) * deriv φ₁ w
  have h1 : DifferentiableAt ℂ φ₁ z :=
    (hΦ.differentiableOn_dualFst hD).differentiableAt (hD.mem_nhds hz)
  have h2 : DifferentiableAt ℂ φ₂ z :=
    (hΦ.differentiableOn_pairSnd hD).differentiableAt (hD.mem_nhds hz)
  have h1' : DifferentiableAt ℂ (deriv φ₁) z :=
    (differentiableOn_deriv_of_open hD (hΦ.differentiableOn_dualFst hD)).differentiableAt
      (hD.mem_nhds hz)
  have hfderiv_1 : HasFDerivAt φ₁
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv φ₁ z)).restrictScalars ℝ) z :=
    h1.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hfderiv_2 : HasFDerivAt φ₂
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv φ₂ z)).restrictScalars ℝ) z :=
    h2.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hfderiv_1' : HasFDerivAt (deriv φ₁)
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv (deriv φ₁) z)).restrictScalars ℝ) z :=
    h1'.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have him : HasFDerivAt (fun w : ℂ ↦ (w.im : ℂ))
      (Complex.ofRealCLM.comp Complex.imCLM) z :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt
  have hmul : HasFDerivAt (fun w : ℂ ↦ (Complex.I / 2) * (w.im : ℂ) * deriv φ₁ w)
      ((Complex.I / 2 : ℂ) • ((z.im : ℂ) •
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv (deriv φ₁) z)).restrictScalars ℝ) +
        deriv φ₁ z • (Complex.ofRealCLM.comp Complex.imCLM))) z := by
    have hprod := him.mul hfderiv_1'
    convert hprod.const_smul (Complex.I / 2) using 1
    funext w
    simp [smul_eq_mul, mul_assoc]
  let smulE1 : ℂ →L[ℝ] BiharmonicAlgebra :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight e₁).restrictScalars ℝ
  let smulRho : ℂ →L[ℝ] BiharmonicAlgebra :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight ρ).restrictScalars ℝ
  have htot := (smulE1.hasFDerivAt.comp z hfderiv_1).add
    (smulRho.hasFDerivAt.comp z (hfderiv_2.sub hmul))
  have heq : (Φ ∘ ofPlane) =
      ⇑smulE1 ∘ φ₁ + ⇑smulRho ∘ (φ₂ - fun w : ℂ ↦ (Complex.I / 2) * (w.im : ℂ) * deriv φ₁ w) := by
    funext w
    change Φ (ofPlane w) = φ₁ w • e₁ + (φ₂ w - (Complex.I / 2) * (w.im : ℂ) * deriv φ₁ w) • ρ
    rw [eq_add_smul_ρ (Φ (ofPlane w))]
    simp only [φ₁, φ₂, add_sub_cancel_right]
  have hR : biharmonicDeriv Φ (ofPlane z) =
      deriv φ₁ z • e₁ +
        (deriv φ₂ z - (Complex.I / 2) * (z.im : ℂ) * deriv (deriv φ₁) z) • ρ :=
    hΦ.biharmonicDeriv_eq_ofPlane hD hz
  rw [heq, htot.fderiv, hR, ofPlane_eq_add_smul_ρ v]
  apply ext_dual
  · simp [smulE1, smulRho, smul_eq_mul, mul_comm]
  · simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply, smulE1, smulRho,
      smul_eq_mul, dualSnd_add, dualSnd_smul, dualSnd_e₁, mul_zero, dualSnd_ρ, mul_one, zero_add,
      dualSnd_mul, dualFst_add, dualFst_sub, dualFst_smul, dualFst_e₁, dualFst_ρ, add_zero,
      sub_zero, dualSnd_sub, zero_sub]
    ring

/-- **Biharmonic Cauchy--Riemann equation**: for any monogenic function `Φ` on an open planar
domain `ofPlane '' D_z`, `∂_y (Φ ∘ ofPlane) = ∂_x (Φ ∘ ofPlane) * e₂`. -/
theorem IsMonogenicOn.cauchyRiemann {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D_z : Set ℂ} (hD : IsOpen D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z))
    {z : ℂ} (hz : z ∈ D_z) :
    fderiv ℝ (Φ ∘ ofPlane) z Complex.I = fderiv ℝ (Φ ∘ ofPlane) z 1 * e₂ := by
  rw [hΦ.fderiv_comp_ofPlane hD hz Complex.I, hΦ.fderiv_comp_ofPlane hD hz 1,
    ofPlane_I, ofPlane_one, e₁_def, mul_one]

/-- Sufficient real-differentiability Cauchy--Riemann condition for biharmonic differentiability at
`ofPlane z`. -/
theorem hasBiharmonicDerivAt_of_hasFDerivAt_cauchyRiemann
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {L : ℂ →L[ℝ] BiharmonicAlgebra} {z : ℂ}
    (hL : HasFDerivAt (Φ ∘ ofPlane) L z) (hcr : L Complex.I = L 1 * e₂) :
    HasBiharmonicDerivAt Φ (L 1) (ofPlane z) := by
  rw [hasBiharmonicDerivAt_iff]
  have hLw : ∀ w : ℂ, L w = L 1 * ofPlane w := fun w ↦ by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hcr, ofPlane_def, mul_add, mul_smul_comm, mul_smul_comm,
      e₁_def, mul_one]
  have ho : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹ * ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w‖)
      (𝓝[≠] 0) (𝓝 0) := by
    have hasym := hL.isLittleO.norm_norm.tendsto_div_nhds_zero
    have hcomp : Tendsto (fun w : ℂ ↦ ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w‖ / ‖w‖)
        (𝓝[≠] 0) (𝓝 0) := by
      have hadd : Tendsto (fun w : ℂ ↦ z + w) (𝓝[≠] 0) (𝓝[≠] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_const.add continuous_id).tendsto 0 |>.mono_left nhdsWithin_le_nhds
          |>.trans (by simp), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
        simpa using hw
      simpa only [Function.comp_def, add_sub_cancel_left] using
        (hasym.mono_left nhdsWithin_le_nhds).comp hadd
    refine hcomp.congr fun w ↦ ?_
    rw [div_eq_inv_mul]
  have hrem0 : Tendsto (fun w : ℂ ↦
      (Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w) * (ofPlane w)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun w : ℂ ↦ 9 * (‖w‖⁻¹ * ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w‖))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using ho.const_mul 9
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h3
    filter_upwards [self_mem_nhdsWithin] with w (_ : w ≠ 0)
    calc ‖(Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w) * (ofPlane w)⁻¹‖
        ≤ 3 * ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w‖ * ‖(ofPlane w)⁻¹‖ := norm_mul_le _ _
      _ ≤ 3 * ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w‖ * (3 / ‖w‖) := by
          gcongr; exact norm_ofPlane_inv_le w
      _ = 9 * (‖w‖⁻¹ * ‖Φ (ofPlane (z + w)) - Φ (ofPlane z) - L w‖) := by ring
  have hfinal := hrem0.add_const (L 1)
  rw [zero_add] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
  rw [← map_add, hLw w, sub_mul, mul_assoc,
    mul_inv_cancel (by simpa only [dualFst_ofPlane] using hw), mul_one, sub_add_cancel]

/-- **Cauchy--Riemann equivalence**: on an open planar domain `ofPlane '' D_z`, `Φ` is monogenic
iff `Φ ∘ ofPlane` is real-differentiable on `D_z` and satisfies
`fderiv ℝ (Φ ∘ ofPlane) z Complex.I = fderiv ℝ (Φ ∘ ofPlane) z 1 * e₂` everywhere on `D_z`. -/
theorem isMonogenicOn_iff_differentiableOn_real_cauchyRiemann
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z) :
    IsMonogenicOn Φ (ofPlane '' D_z) ↔
      DifferentiableOn ℝ (Φ ∘ ofPlane) D_z ∧
        ∀ z ∈ D_z, fderiv ℝ (Φ ∘ ofPlane) z Complex.I = fderiv ℝ (Φ ∘ ofPlane) z 1 * e₂ := by
  constructor
  · intro hΦ
    exact ⟨hΦ.differentiableOn_real_comp_ofPlane hD, fun z hz ↦ hΦ.cauchyRiemann hD hz⟩
  · rintro ⟨hd, hcr⟩ _ ⟨z, hz, rfl⟩
    exact ⟨fderiv ℝ (Φ ∘ ofPlane) z 1,
      hasBiharmonicDerivAt_of_hasFDerivAt_cauchyRiemann
        ((hd.differentiableAt (hD.mem_nhds hz)).hasFDerivAt) (hcr z hz)⟩

/-! ### Cauchy Kernel and Parametric Interval Integrals -/

/-- The biharmonic Cauchy kernel `ζ ↦ (ofPlane w - ζ)⁻¹` is biharmonic-differentiable at every
`ofPlane z` with `z ≠ w`, with derivative `(ofPlane w - ofPlane z)⁻¹ ^ 2`. -/
theorem hasBiharmonicDerivAt_cauchyKernel {w z : ℂ} (hwz : w ≠ z) :
    HasBiharmonicDerivAt (fun ζ ↦ (ofPlane w - ζ)⁻¹)
      ((ofPlane w - ofPlane z)⁻¹ ^ 2) (ofPlane z) := by
  rw [hasBiharmonicDerivAt_iff]
  have hne0 : dualFst (ofPlane w - ofPlane z) ≠ 0 := by
    rw [dualFst_sub, dualFst_ofPlane, dualFst_ofPlane]
    exact sub_ne_zero.mpr hwz
  have hcont : ContinuousAt (fun u : ℂ ↦ (ofPlane w - (ofPlane z + ofPlane u))⁻¹) 0 := by
    have hcomp : ContinuousAt (fun u : ℂ ↦ ofPlane w - (ofPlane z + ofPlane u)) 0 :=
      (continuous_const.sub (continuous_const.add ofPlane.continuous)).continuousAt
    have hinv := continuousAt_inv hne0
    exact hinv.comp_of_eq hcomp (by simp)
  have htend : Tendsto (fun u : ℂ ↦
      (ofPlane w - (ofPlane z + ofPlane u))⁻¹ * (ofPlane w - ofPlane z)⁻¹)
      (𝓝[≠] 0) (𝓝 ((ofPlane w - ofPlane z)⁻¹ ^ 2)) := by
    have ht0 := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).mul
      (tendsto_const_nhds (x := (ofPlane w - ofPlane z)⁻¹))
    simpa only [map_zero, add_zero, sq] using ht0
  refine htend.congr' ?_
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ball (0 : ℂ) ‖w - z‖ :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 (norm_pos_iff.mpr (sub_ne_zero.mpr hwz)))
  filter_upwards [self_mem_nhdsWithin, hev] with u (hu0 : u ≠ 0) (huB : u ∈ ball (0 : ℂ) ‖w - z‖)
  have hsub_ne : w - z - u ≠ 0 := by
    intro heq
    have hnorm : ‖u‖ = ‖w - z‖ := by
      rw [show u = w - z from (sub_eq_zero.mp heq).symm]
    rw [mem_ball_zero_iff] at huB
    exact huB.ne hnorm
  have hne_u : dualFst (ofPlane w - (ofPlane z + ofPlane u)) ≠ 0 := by
    rw [dualFst_sub, dualFst_add, dualFst_ofPlane, dualFst_ofPlane, dualFst_ofPlane]
    simpa only [sub_add_eq_sub_sub] using hsub_ne
  set a := ofPlane w - ofPlane z
  set b := ofPlane w - (ofPlane z + ofPlane u)
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel hne0
  have hb1 : b * b⁻¹ = 1 := mul_inv_cancel hne_u
  have hu1 : ofPlane u * (ofPlane u)⁻¹ = 1 :=
    mul_inv_cancel (by simpa only [dualFst_ofPlane] using hu0)
  have hdiff : b⁻¹ - a⁻¹ = b⁻¹ * ofPlane u * a⁻¹ := by
    calc b⁻¹ - a⁻¹ = b⁻¹ * (a * a⁻¹) - (b⁻¹ * b) * a⁻¹ := by
          rw [ha1, mul_one, mul_comm b⁻¹ b, hb1, one_mul]
      _ = b⁻¹ * (a - b) * a⁻¹ := by ring
      _ = b⁻¹ * ofPlane u * a⁻¹ := by
          have hab : a - b = ofPlane u := by simp [a, b]
          rw [hab]
  symm
  calc (b⁻¹ - a⁻¹) * (ofPlane u)⁻¹ = (b⁻¹ * ofPlane u * a⁻¹) * (ofPlane u)⁻¹ := by rw [hdiff]
    _ = b⁻¹ * a⁻¹ * (ofPlane u * (ofPlane u)⁻¹) := by ring
    _ = b⁻¹ * a⁻¹ := by rw [hu1, mul_one]

/-- The Cauchy kernel `ζ ↦ (ofPlane w - ζ)⁻¹` is monogenic on `ofPlane '' D_z` whenever
`w ∉ D_z`. -/
theorem isMonogenicOn_cauchyKernel {w : ℂ} {D_z : Set ℂ} (hw : w ∉ D_z) :
    IsMonogenicOn (fun ζ ↦ (ofPlane w - ζ)⁻¹) (ofPlane '' D_z) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, hasBiharmonicDerivAt_cauchyKernel fun heq ↦ hw (heq ▸ hz)⟩

/-- Interval integrability of the product of an interval-integrable `BiharmonicAlgebra`-valued
function with a continuous `BiharmonicAlgebra`-valued function on `[[a, b]]`. -/
theorem intervalIntegrable_mul_continuousOn {F g : ℝ → BiharmonicAlgebra} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (hg : ContinuousOn g [[a, b]]) :
    IntervalIntegrable (fun t ↦ F t * g t) volume a b := by
  have hF1 : IntervalIntegrable (fun t ↦ dualFst (F t)) volume a b :=
    ⟨dualFstCLM.integrable_comp hF.1, dualFstCLM.integrable_comp hF.2⟩
  have hF2 : IntervalIntegrable (fun t ↦ dualSnd (F t)) volume a b :=
    ⟨dualSndCLM.integrable_comp hF.1, dualSndCLM.integrable_comp hF.2⟩
  have hg1 : ContinuousOn (fun t ↦ dualFst (g t)) [[a, b]] :=
    continuous_dualFst.comp_continuousOn hg
  have hterm1 : IntervalIntegrable (fun t ↦ dualFst (F t) • g t) volume a b :=
    hF1.smul_continuousOn hg
  have hterm2 : IntervalIntegrable (fun t ↦ dualSnd (F t) • (dualFst (g t) • ρ)) volume a b :=
    hF2.smul_continuousOn (hg1.smul continuousOn_const)
  refine (hterm1.add hterm2).congr fun t _ ↦ ?_
  apply ext_dual <;> simp

/-- **Monogenicity of parametric Cauchy-type interval integrals**: if `γ : ℝ → ℂ` is continuous
on `[[a, b]]`, `F : ℝ → BiharmonicAlgebra` is interval integrable on `a..b`, `D_z ⊆ ℂ` is open,
and `γ` avoids `D_z` on `[[a, b]]`, then `ζ ↦ ∫ t in a..b, F t * (ofPlane (γ t) - ζ)⁻¹` is
monogenic on `ofPlane '' D_z`. -/
theorem isMonogenicOn_intervalIntegral_cauchyKernel {γ : ℝ → ℂ}
    {F : ℝ → BiharmonicAlgebra} {a b : ℝ} {D_z : Set ℂ}
    (hγ : ContinuousOn γ [[a, b]]) (hF : IntervalIntegrable F volume a b)
    (hD : IsOpen D_z) (hdisj : ∀ t ∈ [[a, b]], γ t ∉ D_z) :
    IsMonogenicOn (fun ζ ↦ ∫ t in a..b, F t * (ofPlane (γ t) - ζ)⁻¹) (ofPlane '' D_z) := by
  rw [isMonogenicOn_iff_differentiableOn hD]
  set Φ : BiharmonicAlgebra → BiharmonicAlgebra :=
    fun ζ ↦ ∫ t in a..b, F t * (ofPlane (γ t) - ζ)⁻¹
  set f₁ : ℝ → ℂ := fun t ↦ dualFst (F t)
  set f₂ : ℝ → ℂ := fun t ↦ dualSnd (F t)
  have hf₁ : IntervalIntegrable f₁ volume a b :=
    ⟨dualFstCLM.integrable_comp hF.1, dualFstCLM.integrable_comp hF.2⟩
  have hf₂ : IntervalIntegrable f₂ volume a b :=
    ⟨dualSndCLM.integrable_comp hF.1, dualSndCLM.integrable_comp hF.2⟩
  have hkern_cont : ∀ w ∈ D_z,
      ContinuousOn (fun t ↦ (ofPlane (γ t) - ofPlane w)⁻¹) [[a, b]] := by
    intro w hw
    refine continuousOn_inv.comp ((ofPlane.continuous.comp_continuousOn hγ).sub continuousOn_const)
      fun t ht ↦ ?_
    change dualFst (ofPlane (γ t) - ofPlane w) ≠ 0
    rw [dualFst_sub, dualFst_ofPlane, dualFst_ofPlane]
    exact sub_ne_zero.mpr fun heq ↦ hdisj t ht (heq ▸ hw)
  have hint_prod : ∀ w ∈ D_z,
      IntervalIntegrable (fun t ↦ F t * (ofPlane (γ t) - ofPlane w)⁻¹) volume a b :=
    fun w hw ↦ intervalIntegrable_mul_continuousOn hF (hkern_cont w hw)
  have hinv_cont : ∀ {w : ℂ} {ε : ℝ}, 0 < ε → (∀ t ∈ [[a, b]], ε ≤ ‖γ t - w‖) →
      ContinuousOn (fun t ↦ (γ t - w)⁻¹) [[a, b]] := by
    intro w ε hε hbd
    refine (hγ.sub continuousOn_const).inv₀ fun t ht ↦ ?_
    exact norm_pos_iff.mp (hε.trans_le (hbd t ht))
  have hΦ₁_eq : ∀ w ∈ D_z, dualFst (Φ (ofPlane w)) = ∫ t in a..b, f₁ t * (γ t - w)⁻¹ := by
    intro w hw
    change dualFstCLM (∫ t in a..b, F t * (ofPlane (γ t) - ofPlane w)⁻¹) = _
    rw [← dualFstCLM.intervalIntegral_comp_comm (hint_prod w hw)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [dualFstCLM_apply, f₁]
  have hΦ₁_deriv : ∀ z ∈ D_z, HasDerivAt (fun w ↦ dualFst (Φ (ofPlane w)))
      (∫ t in a..b, f₁ t * (γ t - z)⁻¹ ^ 2) z := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z hz
    have hε2 : 0 < ε / 2 := half_pos hε
    have hdist : ∀ w ∈ ball z (ε / 2), ∀ t ∈ [[a, b]], ε / 2 ≤ ‖γ t - w‖ := by
      intro w hw t ht
      have hgt : ε ≤ dist (γ t) z := not_lt.mp fun hlt ↦ hdisj t ht (hball hlt)
      have htri : dist (γ t) z ≤ dist (γ t) w + dist w z := dist_triangle _ _ _
      rw [mem_ball] at hw
      rw [← dist_eq_norm]
      linarith
    have hF1_meas : ∀ᶠ w in 𝓝 z,
        AEStronglyMeasurable (fun t ↦ f₁ t * (γ t - w)⁻¹) (volume.restrict (Ι a b)) := by
      filter_upwards [ball_mem_nhds z hε2] with w hw
      exact (hf₁.mul_continuousOn (hinv_cont hε2 (hdist w hw))).def'.aestronglyMeasurable
    have hF1_int : IntervalIntegrable (fun t ↦ f₁ t * (γ t - z)⁻¹) volume a b :=
      hf₁.mul_continuousOn (hinv_cont hε2 (hdist z (mem_ball_self hε2)))
    have hF1'_meas :
        AEStronglyMeasurable (fun t ↦ f₁ t * (γ t - z)⁻¹ ^ 2) (volume.restrict (Ι a b)) :=
      (hf₁.mul_continuousOn
        ((hinv_cont hε2 (hdist z (mem_ball_self hε2))).pow 2)).def'.aestronglyMeasurable
    have hdom1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w t ↦ f₁ t * (γ t - w)⁻¹) (F' := fun w t ↦ f₁ t * (γ t - w)⁻¹ ^ 2)
      (bound := fun t ↦ ‖f₁ t‖ * (ε / 2)⁻¹ ^ 2) (ball_mem_nhds z hε2)
      hF1_meas hF1_int hF1'_meas
      (Eventually.of_forall fun t ht w hw ↦ by
        have hbd := hdist w hw t (uIoc_subset_uIcc ht)
        rw [norm_mul, norm_pow, norm_inv]
        gcongr)
      (hf₁.norm.mul_const _)
      (Eventually.of_forall fun t ht w hw ↦ by
        have hne : γ t - w ≠ 0 :=
          norm_pos_iff.mp (hε2.trans_le (hdist w hw t (uIoc_subset_uIcc ht)))
        have hdsub : HasDerivAt (fun x : ℂ ↦ γ t - x) (-1) w := by
          simpa using (hasDerivAt_id w).const_sub (γ t)
        have hdinv : HasDerivAt (fun x : ℂ ↦ (γ t - x)⁻¹) ((γ t - w)⁻¹ ^ 2) w := by
          convert hdsub.inv hne using 1
          field_simp [hne]
        exact hdinv.const_mul (f₁ t))
    refine hdom1.2.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z hε2] with w hw
    exact hΦ₁_eq w (hball (mem_ball.mp hw |>.trans (by linarith)))
  have hdiff1 : DifferentiableOn ℂ (fun z ↦ dualFst (Φ (ofPlane z))) D_z :=
    fun z hz ↦ (hΦ₁_deriv z hz).differentiableAt.differentiableWithinAt
  have hΦ₂_eq : ∀ w ∈ D_z,
      dualSnd (Φ (ofPlane w)) +
          (Complex.I / 2) * (w.im : ℂ) * deriv (fun u ↦ dualFst (Φ (ofPlane u))) w =
        ∫ t in a..b, (f₁ t * ((Complex.I / 2) * ((γ t).im : ℂ)) * (γ t - w)⁻¹ ^ 2 +
          f₂ t * (γ t - w)⁻¹) := by
    intro w hw
    have hderiv_w : deriv (fun u ↦ dualFst (Φ (ofPlane u))) w =
        ∫ t in a..b, f₁ t * (γ t - w)⁻¹ ^ 2 := (hΦ₁_deriv w hw).deriv
    have hm : ∃ ε > 0, ∀ t ∈ [[a, b]], ε ≤ ‖γ t - w‖ := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD w hw
      refine ⟨ε, hε, fun t ht ↦ not_lt.mp fun hlt ↦
        hdisj t ht (hball (mem_ball.mpr (by simpa only [dist_eq_norm] using hlt)))⟩
    obtain ⟨ε, hε, hbd⟩ := hm
    have hinv_w : ContinuousOn (fun t ↦ (γ t - w)⁻¹) [[a, b]] := hinv_cont hε hbd
    have hintB : IntervalIntegrable (fun t ↦ f₂ t * (γ t - w)⁻¹) volume a b :=
      hf₂.mul_continuousOn hinv_w
    have hintC : IntervalIntegrable (fun t ↦ f₁ t * (γ t - w)⁻¹ ^ 2) volume a b :=
      hf₁.mul_continuousOn (hinv_w.pow 2)
    have hSnd_int : dualSnd (Φ (ofPlane w)) =
        ∫ t in a..b, (f₁ t * ((Complex.I / 2) * (((γ t).im - w.im : ℝ) : ℂ)) *
          (γ t - w)⁻¹ ^ 2 + f₂ t * (γ t - w)⁻¹) := by
      change dualSndCLM (∫ t in a..b, F t * (ofPlane (γ t) - ofPlane w)⁻¹) = _
      rw [← dualSndCLM.intervalIntegral_comp_comm (hint_prod w hw)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [dualSndCLM_apply, dualSnd_mul, ← map_sub, dualFst_inv, dualSnd_inv,
        dualFst_ofPlane, dualSnd_ofPlane, Complex.sub_im]
      simp only [f₁, f₂]
      rw [div_eq_mul_inv, inv_pow]
      ring
    have hSnd_integrable : IntervalIntegrable (fun t ↦
        f₁ t * ((Complex.I / 2) * (((γ t).im - w.im : ℝ) : ℂ)) * (γ t - w)⁻¹ ^ 2 +
          f₂ t * (γ t - w)⁻¹) volume a b := by
      have hc : ContinuousOn (fun t ↦
          ((Complex.I / 2) * (((γ t).im - w.im : ℝ) : ℂ)) * (γ t - w)⁻¹ ^ 2) [[a, b]] :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((Complex.continuous_im.comp_continuousOn hγ).sub continuousOn_const))).mul
          (hinv_w.pow 2)
      have hpart : IntervalIntegrable (fun t ↦
          f₁ t * ((Complex.I / 2) * (((γ t).im - w.im : ℝ) : ℂ)) * (γ t - w)⁻¹ ^ 2)
          volume a b := by
        simpa only [mul_assoc] using hf₁.mul_continuousOn hc
      exact hpart.add hintB
    have hcorr_int : (Complex.I / 2) * (w.im : ℂ) * deriv (fun u ↦ dualFst (Φ (ofPlane u))) w =
        ∫ t in a..b, f₁ t * ((Complex.I / 2) * (w.im : ℂ)) * (γ t - w)⁻¹ ^ 2 := by
      rw [hderiv_w, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    have hcorr_integrable : IntervalIntegrable
        (fun t ↦ f₁ t * ((Complex.I / 2) * (w.im : ℂ)) * (γ t - w)⁻¹ ^ 2) volume a b := by
      simpa only [mul_assoc, mul_left_comm] using hintC.const_mul ((Complex.I / 2) * (w.im : ℂ))
    rw [hSnd_int, hcorr_int, ← intervalIntegral.integral_add hSnd_integrable hcorr_integrable]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    push_cast
    ring
  obtain ⟨M0, hM0⟩ := isCompact_uIcc.exists_bound_of_continuousOn hγ
  set M := max M0 0
  have hM : ∀ t ∈ [[a, b]], ‖((γ t).im : ℂ)‖ ≤ M := fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm (γ t)).trans ((hM0 t ht).trans (le_max_left _ _))
  have hdiff2 : DifferentiableOn ℂ (fun z ↦ dualSnd (Φ (ofPlane z)) +
      (Complex.I / 2) * (z.im : ℂ) * deriv (fun w ↦ dualFst (Φ (ofPlane w))) z) D_z := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z hz
    have hε2 : 0 < ε / 2 := half_pos hε
    have hdist : ∀ w ∈ ball z (ε / 2), ∀ t ∈ [[a, b]], ε / 2 ≤ ‖γ t - w‖ := by
      intro w hw t ht
      have hgt : ε ≤ dist (γ t) z := not_lt.mp fun hlt ↦ hdisj t ht (hball hlt)
      have htri : dist (γ t) z ≤ dist (γ t) w + dist w z := dist_triangle _ _ _
      rw [mem_ball] at hw
      rw [← dist_eq_norm]
      linarith
    let F2 : ℂ → ℝ → ℂ := fun w t ↦
      f₁ t * ((Complex.I / 2) * ((γ t).im : ℂ)) * (γ t - w)⁻¹ ^ 2 + f₂ t * (γ t - w)⁻¹
    let F2' : ℂ → ℝ → ℂ := fun w t ↦
      f₁ t * (Complex.I * ((γ t).im : ℂ)) * (γ t - w)⁻¹ ^ 3 + f₂ t * (γ t - w)⁻¹ ^ 2
    have hcont_im : ContinuousOn (fun t ↦ ((Complex.I / 2) * ((γ t).im : ℂ))) [[a, b]] :=
      continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn hγ))
    have hcont_im2 : ContinuousOn (fun t ↦ Complex.I * ((γ t).im : ℂ)) [[a, b]] :=
      continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn hγ))
    have hF2_int : ∀ w ∈ ball z (ε / 2), IntervalIntegrable (F2 w) volume a b := by
      intro w hw
      have hp1 : IntervalIntegrable (fun t ↦
          f₁ t * ((Complex.I / 2) * ((γ t).im : ℂ)) * (γ t - w)⁻¹ ^ 2) volume a b := by
        simpa only [Pi.mul_apply, Pi.pow_apply, mul_assoc] using
          hf₁.mul_continuousOn (hcont_im.mul ((hinv_cont hε2 (hdist w hw)).pow 2))
      exact hp1.add (hf₂.mul_continuousOn (hinv_cont hε2 (hdist w hw)))
    have hF2_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F2 w) (volume.restrict (Ι a b)) := by
      filter_upwards [ball_mem_nhds z hε2] with w hw
      exact (hF2_int w hw).def'.aestronglyMeasurable
    have hF2'_int : IntervalIntegrable (F2' z) volume a b := by
      have hp1 : IntervalIntegrable (fun t ↦
          f₁ t * (Complex.I * ((γ t).im : ℂ)) * (γ t - z)⁻¹ ^ 3) volume a b := by
        simpa only [Pi.mul_apply, Pi.pow_apply, mul_assoc] using hf₁.mul_continuousOn
          (hcont_im2.mul ((hinv_cont hε2 (hdist z (mem_ball_self hε2))).pow 3))
      exact hp1.add (hf₂.mul_continuousOn ((hinv_cont hε2 (hdist z (mem_ball_self hε2))).pow 2))
    have hF2'_meas : AEStronglyMeasurable (F2' z) (volume.restrict (Ι a b)) :=
      hF2'_int.def'.aestronglyMeasurable
    let bnd : ℝ → ℝ := fun t ↦ ‖f₁ t‖ * M * (ε / 2)⁻¹ ^ 3 + ‖f₂ t‖ * (ε / 2)⁻¹ ^ 2
    have hbnd_int : IntervalIntegrable bnd volume a b :=
      ((hf₁.norm.mul_const M).mul_const _).add (hf₂.norm.mul_const _)
    have hdom2 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F2) (F' := F2') (bound := bnd) (ball_mem_nhds z hε2)
      hF2_meas (hF2_int z (mem_ball_self hε2)) hF2'_meas
      (Eventually.of_forall fun t ht w hw ↦ by
        have htc : t ∈ [[a, b]] := uIoc_subset_uIcc ht
        have hbd := hdist w hw t htc
        have him := hM t htc
        have h1 : ‖f₁ t * (Complex.I * ((γ t).im : ℂ)) * (γ t - w)⁻¹ ^ 3‖ ≤
            ‖f₁ t‖ * M * (ε / 2)⁻¹ ^ 3 := by
          simp only [norm_mul, Complex.norm_I, one_mul, norm_pow, norm_inv]
          gcongr
        have h2 : ‖f₂ t * (γ t - w)⁻¹ ^ 2‖ ≤ ‖f₂ t‖ * (ε / 2)⁻¹ ^ 2 := by
          rw [norm_mul, norm_pow, norm_inv]
          gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2))
      hbnd_int
      (Eventually.of_forall fun t ht w hw ↦ by
        have hne : γ t - w ≠ 0 :=
          norm_pos_iff.mp (hε2.trans_le (hdist w hw t (uIoc_subset_uIcc ht)))
        have hdsub : HasDerivAt (fun x : ℂ ↦ γ t - x) (-1) w := by
          simpa using (hasDerivAt_id w).const_sub (γ t)
        have hdinv : HasDerivAt (fun x : ℂ ↦ (γ t - x)⁻¹) ((γ t - w)⁻¹ ^ 2) w := by
          convert hdsub.inv hne using 1
          field_simp [hne]
        have hdinv2 : HasDerivAt (fun x : ℂ ↦ (γ t - x)⁻¹ ^ 2) (2 * (γ t - w)⁻¹ ^ 3) w := by
          convert hdinv.pow 2 using 1
          ring
        have hterm1 := hdinv2.const_mul (f₁ t * ((Complex.I / 2) * ((γ t).im : ℂ)))
        have hterm2 := hdinv.const_mul (f₂ t)
        convert hterm1.add hterm2 using 1
        ring)
    have hcongr : (fun w ↦ dualSnd (Φ (ofPlane w)) +
          (Complex.I / 2) * (w.im : ℂ) * deriv (fun u ↦ dualFst (Φ (ofPlane u))) w) =ᶠ[𝓝 z]
        fun w ↦ ∫ t in a..b, F2 w t := by
      filter_upwards [ball_mem_nhds z hε2] with w hw
      exact hΦ₂_eq w (hball (mem_ball.mp hw |>.trans (by linarith)))
    exact (hdom2.2.congr_of_eventuallyEq hcongr).differentiableAt.differentiableWithinAt
  exact ⟨hdiff1, hdiff2⟩

/-! ### Monogenic Primitives on Balls and Biholomorphic Images of the Unit Disc -/

/-- A holomorphic function on the biholomorphic image `σ '' ball 0 1` of the open unit disc
admits a holomorphic primitive on `σ '' ball 0 1`. -/
theorem exists_holomorphic_primitive_on_biholomorph_ball {σ f : ℂ → ℂ}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hf : DifferentiableOn ℂ f (σ '' ball 0 1)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (σ '' ball 0 1) ∧
      ∀ z ∈ σ '' ball 0 1, HasDerivAt g (f z) z := by
  have hpull : DifferentiableOn ℂ (fun u ↦ f (σ u) * deriv σ u) (ball 0 1) :=
    (hf.comp hσ_diff (mapsTo_image σ (ball 0 1))).mul
      (differentiableOn_deriv_of_open isOpen_ball hσ_diff)
  obtain ⟨G, hG⟩ := hpull.isExactOn_ball
  refine ⟨fun z ↦ G (Function.invFunOn σ (ball 0 1) z), ?_⟩
  have hderiv : ∀ z ∈ σ '' ball 0 1,
      HasDerivAt (fun w ↦ G (Function.invFunOn σ (ball 0 1) w)) (f z) z := by
    rintro z ⟨u, hu, rfl⟩
    have hinv : HasDerivAt (Function.invFunOn σ (ball 0 1)) (deriv σ u)⁻¹ (σ u) :=
      TauCeti.hasDerivAt_invFunOn hσ_diff isOpen_ball hσ_inj hu
    have hG_at : HasDerivAt G (f (σ u) * deriv σ u) (Function.invFunOn σ (ball 0 1) (σ u)) := by
      rw [hσ_inj.leftInvOn_invFunOn hu]
      exact hG u hu
    have hdne : deriv σ u ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hσ_diff isOpen_ball hσ_inj hu
    have hcomp := hG_at.comp (σ u) hinv
    have heq : (f (σ u) * deriv σ u) * (deriv σ u)⁻¹ = f (σ u) := by
      field_simp [hdne]
    rwa [heq] at hcomp
  exact ⟨fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, hderiv⟩

/-- **Monogenic primitives on biholomorphic images of the unit disc**: if `σ` is holomorphic and
injective on `Metric.ball 0 1`, `D_z = σ '' Metric.ball 0 1`, and `Φ` is monogenic on
`ofPlane '' D_z`, then `Φ` admits a monogenic primitive `Φ₁` on `ofPlane '' D_z` with
`HasBiharmonicDerivAt Φ₁ (Φ ζ) ζ` for all `ζ ∈ ofPlane '' D_z`. -/
theorem exists_monogenic_primitive_of_biholomorph_ball {σ : ℂ → ℂ}
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    (hσ_diff : DifferentiableOn ℂ σ (ball 0 1)) (hσ_inj : InjOn σ (ball 0 1))
    (hΦ : IsMonogenicOn Φ (ofPlane '' (σ '' ball 0 1))) :
    ∃ Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ₁ (ofPlane '' (σ '' ball 0 1)) ∧
      ∀ ζ ∈ ofPlane '' (σ '' ball 0 1), HasBiharmonicDerivAt Φ₁ (Φ ζ) ζ := by
  have hD : IsOpen (σ '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hσ_diff hσ_inj
  have h1 := hΦ.differentiableOn_dualFst hD
  have h2 := hΦ.differentiableOn_pairSnd hD
  obtain ⟨ψ₁, hψ₁_diff, hψ₁_deriv⟩ :=
    exists_holomorphic_primitive_on_biholomorph_ball hσ_diff hσ_inj h1
  obtain ⟨ψ₂, hψ₂_diff, hψ₂_deriv⟩ :=
    exists_holomorphic_primitive_on_biholomorph_ball hσ_diff hσ_inj h2
  refine ⟨ofHolomorphicPair ψ₁ ψ₂, isMonogenicOn_ofHolomorphicPair hD hψ₁_diff hψ₂_diff, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hmono := isMonogenicOn_ofHolomorphicPair hD hψ₁_diff hψ₂_diff
  have hd_at := hmono.hasBiharmonicDerivAt (mem_image_of_mem ofPlane hz)
  have hderiv_ψ₁ : EqOn (deriv ψ₁) (fun w ↦ dualFst (Φ (ofPlane w))) (σ '' ball 0 1) :=
    fun w hw ↦ (hψ₁_deriv w hw).deriv
  have hd_ψ₁' : deriv (deriv ψ₁) z = deriv (fun w ↦ dualFst (Φ (ofPlane w))) z :=
    (hderiv_ψ₁.eventuallyEq_of_mem (hD.mem_nhds hz)).deriv_eq
  have hformula := hmono.biharmonicDeriv_eq_ofPlane hD hz
  have hf1_eq : (fun w ↦ dualFst (ofHolomorphicPair ψ₁ ψ₂ (ofPlane w))) = ψ₁ := by
    ext w; simp
  rw [hf1_eq] at hformula
  have hf2_eq : (fun w ↦ dualSnd (ofHolomorphicPair ψ₁ ψ₂ (ofPlane w)) +
      (Complex.I / 2) * (w.im : ℂ) * deriv ψ₁ w) = ψ₂ := by
    ext w
    rw [dualSnd_ofHolomorphicPair, dualFst_ofPlane, dualSnd_ofPlane]
    ring
  rw [hf2_eq, (hψ₁_deriv z hz).deriv, (hψ₂_deriv z hz).deriv, hd_ψ₁'] at hformula
  have hΦz_eq : biharmonicDeriv (ofHolomorphicPair ψ₁ ψ₂) (ofPlane z) = Φ (ofPlane z) := by
    rw [hformula]
    apply ext_dual <;> simp
  rwa [hΦz_eq] at hd_at

/-- Monogenic primitives on open complex discs `Metric.ball c r`. -/
theorem exists_monogenic_primitive_of_ball {c : ℂ} {r : ℝ}
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    (hΦ : IsMonogenicOn Φ (ofPlane '' ball c r)) :
    ∃ Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsMonogenicOn Φ₁ (ofPlane '' ball c r) ∧
      ∀ ζ ∈ ofPlane '' ball c r, HasBiharmonicDerivAt Φ₁ (Φ ζ) ζ := by
  by_cases hr : 0 < r
  · let σ : ℂ → ℂ := fun u ↦ c + (r : ℂ) * u
    have hσ_diff : DifferentiableOn ℂ σ (ball 0 1) :=
      ((differentiable_id.const_mul (r : ℂ)).const_add c).differentiableOn
    have hσ_inj : InjOn σ (ball 0 1) := fun u _ v _ huv ↦
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel huv)
    have himg : σ '' ball 0 1 = ball c r := by
      ext z
      simp only [σ, mem_image, mem_ball, dist_eq_norm]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        rw [sub_zero] at hu
        nlinarith
      · intro hz
        refine ⟨(z - c) / (r : ℂ), ?_, ?_⟩
        · rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
          exact hz
        · field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
          ring
    rw [← himg] at hΦ ⊢
    exact exists_monogenic_primitive_of_biholomorph_ball hσ_diff hσ_inj hΦ
  · have hempty : ball c r = ∅ := ball_eq_empty.mpr (not_lt.mp hr)
    rw [hempty, image_empty]
    exact ⟨fun _ ↦ 0, isMonogenicOn_const 0 ∅, fun _ h ↦ False.elim h⟩

/-- On an open connected planar set `ofPlane '' D_z`, a monogenic function whose biharmonic
derivative vanishes everywhere is constant on `ofPlane '' D_z`. -/
theorem IsMonogenicOn.eq_const_of_biharmonicDeriv_eq_zero
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hc : IsPreconnected D_z) (hΦ : IsMonogenicOn Φ (ofPlane '' D_z))
    (h0 : ∀ z ∈ D_z, biharmonicDeriv Φ (ofPlane z) = 0) :
    ∃ c : BiharmonicAlgebra, ∀ z ∈ D_z, Φ (ofPlane z) = c := by
  refine hD.exists_is_const_of_fderiv_eq_zero hc (hΦ.differentiableOn_real_comp_ofPlane hD) ?_
  intro z hz
  change fderiv ℝ (Φ ∘ ofPlane) z = 0
  ext v
  · rw [hΦ.fderiv_comp_ofPlane hD hz v, h0 z hz, zero_mul]; rfl
  · rw [hΦ.fderiv_comp_ofPlane hD hz v, h0 z hz, zero_mul]; rfl

/-- Any two monogenic functions on an open connected planar domain `ofPlane '' D_z` with equal
biharmonic derivatives differ by a constant on `ofPlane '' D_z`. -/
theorem IsMonogenicOn.eq_add_const_of_biharmonicDeriv_eq
    {Ψ₁ Ψ₂ : BiharmonicAlgebra → BiharmonicAlgebra} {D_z : Set ℂ} (hD : IsOpen D_z)
    (hc : IsPreconnected D_z) (h₁ : IsMonogenicOn Ψ₁ (ofPlane '' D_z))
    (h₂ : IsMonogenicOn Ψ₂ (ofPlane '' D_z))
    (heq : ∀ z ∈ D_z, biharmonicDeriv Ψ₁ (ofPlane z) = biharmonicDeriv Ψ₂ (ofPlane z)) :
    ∃ c : BiharmonicAlgebra, ∀ z ∈ D_z, Ψ₁ (ofPlane z) = Ψ₂ (ofPlane z) + c := by
  have hsub : IsMonogenicOn (fun ζ ↦ Ψ₁ ζ - Ψ₂ ζ) (ofPlane '' D_z) := h₁.sub h₂
  have h0 : ∀ z ∈ D_z, biharmonicDeriv (fun ζ ↦ Ψ₁ ζ - Ψ₂ ζ) (ofPlane z) = 0 := by
    intro z hz
    have hd := (h₁.hasBiharmonicDerivAt (mem_image_of_mem ofPlane hz)).sub
      (h₂.hasBiharmonicDerivAt (mem_image_of_mem ofPlane hz))
    rw [hd.biharmonicDeriv_eq, heq z hz, sub_self]
  obtain ⟨c, hc0⟩ := hsub.eq_const_of_biharmonicDeriv_eq_zero hD hc h0
  exact ⟨c, fun z hz ↦ (sub_eq_iff_eq_add.mp (hc0 z hz)).trans (add_comm _ _)⟩

end

end BiharmonicAlgebra

end Complex
