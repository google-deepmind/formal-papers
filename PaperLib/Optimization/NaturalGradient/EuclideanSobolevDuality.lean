/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NaturalGradient.EuclideanBessel
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Space Sobolev Duality, Band-Limited Truncation, and $W^{1,2}$ Identification

This module develops the $H^s(E) \times H^{-s}(E)$ duality pairing, Riesz–Bessel isomorphism
`(I - Δ)^s : H^s(E) ≃L[ℝ] H^{-s}(E)`, band-limited Fourier spectral truncation error bounds,
exact isometric identification
`TauCeti.W1p volume ⊤ 2 ≃ₗᵢ[ℝ] Optimization.RealAngularSobolev E 1`, and a concrete nonzero
Gaussian witness `Optimization.angularGaussian s` for arbitrary real Sobolev order `s : ℝ`.

## Main declarations

- `Optimization.RealAngularSobolev.angularDualPairing`,
  `Optimization.RealAngularSobolev.integral_fourier_eq_angularDualPairing`,
  `Optimization.RealAngularSobolev.abs_angularDualPairing_le`,
  `Optimization.RealAngularSobolev.angularBesselDualEquiv`,
  `Optimization.RealAngularSobolev.angularDualPairing_besselDualEquiv_self`,
  `Optimization.RealAngularSobolev.toL2CLE_angularBesselDualEquiv_symm_eq_invBochnerFourier`:
  continuous $L^2$ duality pairing between `Optimization.RealAngularSobolev E s` and
  `Optimization.RealAngularSobolev E (-s)`, Riesz–Bessel map `(I - Δ)^s`, and inverse
  Bochner–Plancherel synthesis of `(I - Δ)^{-s} v`.
- `Optimization.RealAngularSobolev.angularFreqTrunc`,
  `Optimization.RealAngularSobolev.norm_sub_angularFreqTrunc_le`,
  `Optimization.RealAngularSobolev.norm_sub_angularFreqTrunc_besselInv_le`:
  whole-space band-limited Fourier truncation operator `P_{\le K}` and `O(K^{-2s})` tail error
  bound for `(I - Δ)^{-s}`.
- `Optimization.RealAngularSobolev.ofW1pEquiv`,
  `Optimization.RealAngularSobolev.ofW1pEquiv_fourier_ae`:
  isometric linear equivalence `TauCeti.W1p (volume : Measure E) ⊤ 2 ≃ₗᵢ[ℝ]
  Optimization.RealAngularSobolev E 1`.
- `Optimization.angularGaussian`, `Optimization.angularGaussian_fourier_ae`,
  `Optimization.angularGaussian_ne_zero`:
  concrete non-degenerate Gaussian witness in `Optimization.RealAngularSobolev ℝ s` for all `s : ℝ`.

## References

* Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*,
  arXiv:2607.01634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Real Set TopologicalSpace
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal FourierTransform InnerProductSpace
  Real SchwartzMap Topology

namespace Optimization

namespace RealAngularSobolev

section DualityAndTruncation

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Auxiliary unitary reduction `H^s(E) ≃ₗᵢ[ℝ] H^0(E)`. -/
def toL2Half (s : ℝ) : RealAngularSobolev E s ≃ₗᵢ[ℝ] RealAngularSobolev E 0 :=
  (angularBesselEquiv E s (s / 2)).trans
    (RealAngularSobolev.copyCLE E (by ring : s - 2 * (s / 2) = 0))

/-- Continuous bilinear $L^2$ duality pairing between `RealAngularSobolev E s` and
`RealAngularSobolev E (-s)`. -/
def angularDualPairing (s : ℝ) :
    RealAngularSobolev E s →L[ℝ] RealAngularSobolev E (-s) →L[ℝ] ℝ :=
  (innerSL ℝ (E := RealAngularSobolev E 0)).comp
    (toL2Half E s).toLinearIsometry.toContinuousLinearMap |>.flip.comp
    (toL2Half E (-s)).toLinearIsometry.toContinuousLinearMap |>.flip

variable {E}

@[simp]
theorem angularDualPairing_apply (s : ℝ) (u : RealAngularSobolev E s)
    (v : RealAngularSobolev E (-s)) :
    angularDualPairing E s u v = ⟪toL2Half E s u, toL2Half E (-s) v⟫_ℝ :=
  rfl

/-- Plancherel integral representation of `angularDualPairing`:
`∫ ξ, ⟪û(ξ), v̂(ξ)⟫_ℂ = (angularDualPairing E s u v : ℂ)`. -/
theorem integral_fourier_eq_angularDualPairing (s : ℝ)
    (u : RealAngularSobolev E s) (v : RealAngularSobolev E (-s)) :
    ∫ ξ : E, ⟪u.fourier ξ, v.fourier ξ⟫_ℂ = (angularDualPairing E s u v : ℂ) := by
  have hinner : (angularDualPairing E s u v : ℂ) =
      ⟪(toL2Half E s u).halfFourier, (toL2Half E (-s) v).halfFourier⟫_ℂ := by
    rw [angularDualPairing_apply, ← RealAngularSobolev.inner_halfFourier]
  have hhf1 : (toL2Half E s u).halfFourier = u.halfFourier := rfl
  have hhf2 : (toL2Half E (-s) v).halfFourier = v.halfFourier := rfl
  rw [hinner, hhf1, hhf2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [u.fourier_ae_eq, v.fourier_ae_eq] with ξ hu hw
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hsmul : ∀ (r : ℝ) (z : ℂ), (r : ℝ) • z = (r : ℂ) • z := fun _ _ ↦ rfl
  rw [hu, hw, hsmul, hsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
    show -s / 2 + - -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Cauchy–Schwarz bound `|⟨u, v⟩_{H^s × H^{-s}}| ≤ ‖u‖_{H^s} * ‖v‖_{H^{-s}}`. -/
theorem abs_angularDualPairing_le (s : ℝ)
    (u : RealAngularSobolev E s) (v : RealAngularSobolev E (-s)) :
    |angularDualPairing E s u v| ≤ ‖u‖ * ‖v‖ := by
  rw [angularDualPairing_apply, ← (toL2Half E s).norm_map u, ← (toL2Half E (-s)).norm_map v]
  exact abs_real_inner_le_norm (toL2Half E s u) (toL2Half E (-s) v)

/-- Exact Riesz–Bessel pairing identity: pairing `u ∈ H^s(E)` against `(I - Δ)^s w ∈ H^{-s}(E)`
under `angularDualPairing E s` reproduces the `H^s(E)` Hilbert inner product `⟪u, w⟫_ℝ`. -/
theorem angularDualPairing_besselEquiv_self (s : ℝ) (u w : RealAngularSobolev E s) :
    angularDualPairing E s u
      ((angularBesselEquiv E s s w).copy (by ring : s - 2 * s = -s)) = ⟪u, w⟫_ℝ := by
  have h1 : (toL2Half E s u).besselHalf = u.besselHalf := rfl
  have h2 : (toL2Half E (-s)
      ((angularBesselEquiv E s s w).copy (by ring : s - 2 * s = -s))).besselHalf =
      w.besselHalf := rfl
  rw [angularDualPairing_apply, RealAngularSobolev.inner_def, h1, h2,
    ← RealAngularSobolev.inner_def]

variable (E) in
/-- Canonical Riesz–Bessel duality isomorphism
`(I - Δ)^s : RealAngularSobolev E s ≃L[ℝ] RealAngularSobolev E (-s)`. -/
def angularBesselDualEquiv (s : ℝ) :
    RealAngularSobolev E s ≃L[ℝ] RealAngularSobolev E (-s) :=
  ((angularBesselEquiv E s s).trans
    (RealAngularSobolev.copyCLE E (by ring : s - 2 * s = -s))).toContinuousLinearEquiv

/-- Fourier action of `angularBesselDualEquiv`: `((I - Δ)^s u)̂(ξ) = (1 + ‖ξ‖²)^s û(ξ)` a.e. -/
theorem angularBesselDualEquiv_fourier_ae (s : ℝ) (u : RealAngularSobolev E s) :
    ((angularBesselDualEquiv E s u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ s : ℝ) • u.fourier ξ := by
  have h1 : angularBesselDualEquiv E s u =
      (angularBesselEquiv E s s u).copy (by ring : s - 2 * s = -s) := rfl
  rw [h1, RealAngularSobolev.copy_fourier]
  exact angularBesselEquiv_fourier_ae s s u

/-- Inverse Fourier action of `angularBesselDualEquiv`:
`((I - Δ)^{-s} v)̂(ξ) = (1 + ‖ξ‖²)^{-s} v̂(ξ)` a.e. -/
theorem angularBesselDualEquiv_symm_fourier_ae (s : ℝ) (v : RealAngularSobolev E (-s)) :
    (((angularBesselDualEquiv E s).symm v).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) • v.fourier ξ := by
  have h1 : (angularBesselDualEquiv E s).symm v =
      (angularBesselEquiv E s s).symm (v.copy (by ring : -s = s - 2 * s)) := rfl
  rw [h1]
  filter_upwards [angularBesselEquiv_symm_fourier_ae s s (v.copy (by ring : -s = s - 2 * s))]
    with ξ hξ
  rw [RealAngularSobolev.copy_fourier] at hξ
  exact hξ

/-- Symmetry of the Bessel duality map under `angularDualPairing`. -/
theorem angularDualPairing_besselDualEquiv_symm (s : ℝ) (u w : RealAngularSobolev E s) :
    angularDualPairing E s u (angularBesselDualEquiv E s w) =
      angularDualPairing E s w (angularBesselDualEquiv E s u) := by
  change angularDualPairing E s u ((angularBesselEquiv E s s w).copy (by ring)) =
    angularDualPairing E s w ((angularBesselEquiv E s s u).copy (by ring))
  rw [angularDualPairing_besselEquiv_self, angularDualPairing_besselEquiv_self, real_inner_comm]

/-- Coercivity identity `⟨u, (I - Δ)^s u⟩_{H^s × H^{-s}} = ‖u‖_{H^s}²`. -/
theorem angularDualPairing_besselDualEquiv_self (s : ℝ) (u : RealAngularSobolev E s) :
    angularDualPairing E s u (angularBesselDualEquiv E s u) = ‖u‖ ^ 2 := by
  change angularDualPairing E s u ((angularBesselEquiv E s s u).copy (by ring)) = ‖u‖ ^ 2
  rw [angularDualPairing_besselEquiv_self]
  exact real_inner_self_eq_norm_sq u

variable (E) in
/-- Band-limited Fourier spectral truncation operator `P_{\le K} : H^s(E) →L[ℝ] H^s(E)`,
retaining frequencies `ξ` with `‖ξ‖ ≤ K`. -/
def angularFreqTrunc (s K : ℝ) :
    RealAngularSobolev E s →L[ℝ] RealAngularSobolev E s :=
  mkAngularMultiplierCLM E s s (fun ξ : E ↦ if ‖ξ‖ ≤ K then 1 else 0)
    (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
    (.of_forall fun ξ ↦ by simp) 1 zero_le_one
    (.of_forall fun ξ ↦ by
      by_cases hξ : ‖ξ‖ ≤ K
      · simp [hξ]
      · simp only [hξ, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, one_pow, one_mul]
        exact (one_add_norm_sq_rpow_pos ξ s).le)

/-- Action of `angularFreqTrunc` on the angular-frequency Fourier transform. -/
theorem angularFreqTrunc_fourier_ae (s K : ℝ) (u : RealAngularSobolev E s) :
    ((angularFreqTrunc E s K u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (if ‖ξ‖ ≤ K then (1 : ℝ) else 0) • u.fourier ξ :=
  mkAngularMultiplierCLM_fourier_ae s s (fun ξ : E ↦ if ‖ξ‖ ≤ K then 1 else 0) _ _ 1 zero_le_one _ u

/-- Whole-space spectral truncation tail error bound: for any `s₁ ≤ s₂`, `0 ≤ K`, and
`u ∈ RealAngularSobolev E s₂`, `‖toLower E h u - P_{\le K} (toLower E h u)‖_{H^{s₁}} ≤
(1 + K²)^((s₁ - s₂)/2) * ‖u‖_{H^{s₂}}`. -/
theorem norm_sub_angularFreqTrunc_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {K : ℝ} (hK : 0 ≤ K)
    (u : RealAngularSobolev E s₂) :
    ‖RealAngularSobolev.toLower E h u -
        angularFreqTrunc E s₁ K (RealAngularSobolev.toLower E h u)‖ ≤
      (1 + K ^ 2) ^ ((s₁ - s₂) / 2) * ‖u‖ := by
  set u₁ := RealAngularSobolev.toLower E h u
  set err := u₁ - angularFreqTrunc E s₁ K u₁
  have hKpos : 0 < 1 + K ^ 2 := by positivity
  have hCnonneg : 0 ≤ (1 + K ^ 2) ^ ((s₁ - s₂) / 2) := Real.rpow_nonneg hKpos.le _
  have hsq : ‖err‖ ^ 2 ≤ ((1 + K ^ 2) ^ ((s₁ - s₂) / 2) * ‖u‖) ^ 2 := by
    rw [← err.integral_weighted_norm_sq_fourier, mul_pow,
      ← RealAngularSobolev.integral_weighted_norm_sq_fourier u, ← integral_const_mul]
    refine integral_mono_ae (RealAngularSobolev.integrable_weighted_norm_sq_fourier err)
      ((RealAngularSobolev.integrable_weighted_norm_sq_fourier u).const_mul _) ?_
    have herr_ae : (err.fourier : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ (u₁.fourier : E → ℂ) ξ - (angularFreqTrunc E s₁ K u₁).fourier ξ := by
      change ((u₁ - angularFreqTrunc E s₁ K u₁).fourier : E → ℂ) =ᵐ[volume] _
      rw [RealAngularSobolev.fourier_sub]
      exact AEEqFun.coeFn_sub _ _
    filter_upwards [herr_ae, RealAngularSobolev.toLower_fourier_ae h u,
      angularFreqTrunc_fourier_ae s₁ K u₁] with ξ herr hlow htr
    rw [herr, htr, hlow]
    by_cases hξ : ‖ξ‖ ≤ K
    · simp only [hξ, ↓reduceIte, one_smul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (one_add_norm_sq_rpow_pos ξ s₂).le (sq_nonneg _))
    · simp only [hξ, ↓reduceIte, zero_smul, sub_zero]
      have hsq_le : K ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hK (le_of_not_ge hξ) 2
      have hrpow_le : (1 + ‖ξ‖ ^ 2) ^ (s₁ - s₂) ≤ (1 + K ^ 2) ^ (s₁ - s₂) :=
        Real.rpow_le_rpow_of_nonpos hKpos (by linarith) (sub_nonpos.mpr h)
      have hCsq : ((1 + K ^ 2) ^ ((s₁ - s₂) / 2)) ^ 2 = (1 + K ^ 2) ^ (s₁ - s₂) := by
        rw [← Real.rpow_natCast ((1 + K ^ 2) ^ ((s₁ - s₂) / 2)) 2, ← Real.rpow_mul hKpos.le]
        congr 1; ring
      have hwpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      have hwsplit : (1 + ‖ξ‖ ^ 2) ^ s₁ = (1 + ‖ξ‖ ^ 2) ^ (s₁ - s₂) * (1 + ‖ξ‖ ^ 2) ^ s₂ := by
        rw [← Real.rpow_add hwpos]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_right hrpow_le
        (mul_nonneg (Real.rpow_nonneg hwpos.le s₂) (sq_nonneg ‖u.fourier ξ‖))
      rw [← mul_assoc, ← hwsplit, ← hCsq] at h1
      exact h1
  exact (sq_le_sq₀ (norm_nonneg err) (mul_nonneg hCnonneg (norm_nonneg u))).mp hsq

/-- Exact whole-space `O(K^{-2s})` $L^2$-truncation error bound for
`(I - Δ)^{-s} : H^0(E) → H^{2s}(E)` (`0 ≤ s`, `0 ≤ K`). -/
theorem norm_sub_angularFreqTrunc_besselInv_le {s : ℝ} (_hs : 0 ≤ s) {K : ℝ} (hK : 0 ≤ K)
    (g : RealAngularSobolev E 0) :
    let u := (angularBesselEquiv E (2 * s) s).symm (g.copy (by ring))
    let uL2 := RealAngularSobolev.toLower E (by linarith : 0 ≤ 2 * s) u
    ‖uL2 - angularFreqTrunc E 0 K uL2‖ ≤ (1 + K ^ 2) ^ (-s) * ‖g‖ := by
  intro u uL2
  have h1 := norm_sub_angularFreqTrunc_le (by linarith : (0 : ℝ) ≤ 2 * s) hK u
  have hexp : ((0 : ℝ) - 2 * s) / 2 = -s := by ring
  have hnorm_u : ‖u‖ = ‖g‖ := by simp [u, (angularBesselEquiv E (2 * s) s).symm.norm_map]
  rwa [hexp, hnorm_u] at h1

/-- Whole-space inverse Bochner–Plancherel Fourier synthesis of `(I - Δ)^{-s} v` in
`Lp ℝ 2 (volume : Measure E)` for `0 ≤ s`: letting
`u₀ := toL2CLE E (toLower E (by linarith : 0 ≤ s) ((angularBesselDualEquiv E s).symm v))`
and `spec := (toLower E (by linarith : 0 ≤ s) ((angularBesselDualEquiv E s).symm v)).halfFourier`,
we have `spec(ξ) = v̂(ξ) / (1 + ‖ξ‖²)^s` almost everywhere and
`Complex.ofRealCLM.compLpL 2 (volume : Measure E) u₀ =
  (Lp.bochnerPlancherelEquiv E ℂ).symm spec`. -/
theorem toL2CLE_angularBesselDualEquiv_symm_eq_invBochnerFourier {s : ℝ} (hs : 0 ≤ s)
    (v : RealAngularSobolev E (-s)) :
    let uL2 := toLower E (by linarith : 0 ≤ s) ((angularBesselDualEquiv E s).symm v)
    let u₀ := toL2CLE E uL2
    let spec := uL2.halfFourier
    ((spec : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ v.fourier ξ / (((1 + ‖ξ‖ ^ 2) ^ s : ℝ) : ℂ)) ∧
      Complex.ofRealCLM.compLpL 2 (volume : Measure E) u₀ =
        (Lp.bochnerPlancherelEquiv E ℂ).symm spec := by
  intro uL2 u₀ spec
  refine ⟨?_, ?_⟩
  · filter_upwards [uL2.halfFourier_ae_eq_smul_fourier,
      toLower_fourier_ae (by linarith : 0 ≤ s) ((angularBesselDualEquiv E s).symm v),
      angularBesselDualEquiv_symm_fourier_ae s v] with ξ h1 h2 h3
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [h1, show (0 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero, one_smul, h2, h3]
    simp only [Complex.real_smul, Complex.ofReal_inv, Real.rpow_neg hpos.le, inv_mul_eq_div]
  · change Complex.ofRealCLM.compLpL 2 (volume : Measure E) uL2.besselHalf =
      (Lp.bochnerPlancherelEquiv E ℂ).symm
        (Lp.bochnerPlancherelEquiv E ℂ
          (Complex.ofRealCLM.compLpL 2 (volume : Measure E) uL2.besselHalf))
    exact ((Lp.bochnerPlancherelEquiv E ℂ).symm_apply_apply _).symm

end DualityAndTruncation

section W1pIdentification

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weighted `L²` membership `(1 + ‖ξ‖²)^{1/2} Φ_B(u)(ξ) ∈ L²(E; ℂ)` for `u ∈ W^{1,2}(E)`. -/
theorem memLp_weighted_ofW1p (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    MemLp (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) •
      (Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u)) ξ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) •
      (Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u)) ξ) volume :=
    (((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
      Or.inl (by positivity)).aestronglyMeasurable).smul (Lp.aestronglyMeasurable _)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h1 : Integrable (fun ξ : E ↦
      ‖(Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u)) ξ‖ ^ 2) :=
    (Lp.memLp _).norm.integrable_sq
  have h2 := TauCeti.W1p.integrable_norm_sq_mul_norm_sq_bochnerFourier u
  refine (h1.add h2).congr (.of_forall fun ξ ↦ ?_)
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [Pi.add_apply]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow,
    ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hpos.le,
    show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  ring

/-- Conjugation-reflection symmetry of weighted `W^{1,2}` half-spectrum. -/
theorem ofW1pHalfSpectrum_conj_reflection (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)
        ((memLp_weighted_ofW1p E u).toLp _)) =
      (memLp_weighted_ofW1p E u).toLp _ := by
  let F := Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u)
  have hF_conj : (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)
      (TauCeti.W1p.toComplexLp u) = TauCeti.W1p.toComplexLp u := by
    apply Lp.ext
    filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL (TauCeti.W1p.toComplexLp u),
      TauCeti.W1p.coeFn_toComplexLp_ae u] with x h1 h2
    rw [h1, h2]; simp
  have hF_symm : Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) F) = F := by
    dsimp only [F]; rw [← bochnerPlancherelEquiv_conjLp, hF_conj]
  exact conj_reflection_realSmul_ae (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2))
    (.of_forall fun ξ ↦ by rw [norm_neg]) F ((memLp_weighted_ofW1p E u).toLp _) hF_symm
    (memLp_weighted_ofW1p E u).coeFn_toLp

/-- Recovering `halfFourier` from `besselHalf` via conjugation-reflection symmetry. -/
theorem halfFourier_eq_of_besselHalf_re {s : ℝ} (u : RealAngularSobolev E s)
    (g : Lp ℂ 2 (volume : Measure E))
    (hg : Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) g) = g)
    (hb : u.besselHalf =
      Complex.reCLM.compLpL 2 (volume : Measure E) ((Lp.bochnerPlancherelEquiv E ℂ).symm g)) :
    u.halfFourier = g := by
  obtain ⟨v₀, hv₀⟩ := exists_ofRealLp_of_conj_reflection hg
  have hre : u.besselHalf = v₀ := by
    rw [hb]
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL ((Lp.bochnerPlancherelEquiv E ℂ).symm g),
      Complex.ofRealCLM.coeFn_compLpL v₀, Lp.ext_iff.mp hv₀] with x hx1 hx2 hx3
    rw [hx1, Complex.reCLM_apply, ← hx3, hx2, Complex.ofRealCLM_apply, Complex.ofReal_re]
  rw [halfFourier_def, hre, hv₀, (Lp.bochnerPlancherelEquiv E ℂ).apply_symm_apply]

/-- Underlying map `W^{1,2}(E) → RealAngularSobolev E 1` sending `u` to the real Bessel-half
representative of `(1 + ‖ξ‖²)^{1/2} Φ_B(u)(ξ)`. -/
def ofW1pToFun (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    RealAngularSobolev E 1 :=
  ⟨Complex.reCLM.compLpL 2 (volume : Measure E)
    ((Lp.bochnerPlancherelEquiv E ℂ).symm ((memLp_weighted_ofW1p E u).toLp _))⟩

/-- Half-Fourier transform of `ofW1pToFun`. -/
theorem ofW1pToFun_halfFourier (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    (ofW1pToFun E u).halfFourier = (memLp_weighted_ofW1p E u).toLp _ :=
  halfFourier_eq_of_besselHalf_re E (ofW1pToFun E u)
    ((memLp_weighted_ofW1p E u).toLp _) (ofW1pHalfSpectrum_conj_reflection E u) rfl

/-- Additivity of `ofW1pToFun`. -/
theorem ofW1pToFun_add (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ofW1pToFun E (u + v) = ofW1pToFun E u + ofW1pToFun E v := by
  apply halfFourier_injective
  rw [halfFourier_add, ofW1pToFun_halfFourier, ofW1pToFun_halfFourier, ofW1pToFun_halfFourier]
  apply Lp.ext
  filter_upwards [(memLp_weighted_ofW1p E (u + v)).coeFn_toLp,
    Lp.coeFn_add ((memLp_weighted_ofW1p E u).toLp _) ((memLp_weighted_ofW1p E v).toLp _),
    (memLp_weighted_ofW1p E u).coeFn_toLp, (memLp_weighted_ofW1p E v).coeFn_toLp,
    Lp.coeFn_add (Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u))
      (Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp v))] with
    ξ huv hadd hu hv hF
  rw [huv, TauCeti.W1p.toComplexLp_add, map_add, hF, Pi.add_apply, smul_add, hadd,
    Pi.add_apply, hu, hv]

/-- Real scalar homogeneity of `ofW1pToFun`. -/
theorem ofW1pToFun_smul (c : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ofW1pToFun E (c • u) = c • ofW1pToFun E u := by
  apply halfFourier_injective
  rw [halfFourier_smul, ofW1pToFun_halfFourier, ofW1pToFun_halfFourier]
  apply Lp.ext
  have hsmulF : Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp (c • u)) =
      c • Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u) := by
    rw [TauCeti.W1p.toComplexLp_smul]
    change Lp.bochnerPlancherelEquiv E ℂ ((c : ℂ) • TauCeti.W1p.toComplexLp u) =
      (c : ℂ) • Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u)
    exact map_smul (Lp.bochnerPlancherelEquiv E ℂ) (c : ℂ) _
  filter_upwards [(memLp_weighted_ofW1p E (c • u)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_weighted_ofW1p E u).toLp _),
    (memLp_weighted_ofW1p E u).coeFn_toLp,
    Lp.coeFn_smul c (Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u))] with
    ξ hcu hsm hu hF
  rw [hcu, hsmulF, hF, Pi.smul_apply, smul_comm, hsm, Pi.smul_apply, hu]

/-- Norm preservation of `ofW1pToFun`. -/
theorem ofW1pToFun_norm (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ‖ofW1pToFun E u‖ = ‖u‖ := by
  rw [← norm_halfFourier, ofW1pToFun_halfFourier]
  have hsq : ‖(memLp_weighted_ofW1p E u).toLp _‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq ((memLp_weighted_ofW1p E u).toLp _),
      ← TauCeti.W1p.integral_one_add_norm_sq_mul_norm_sq_bochnerFourier u]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_weighted_ofW1p E u).coeFn_toLp] with ξ hξ
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [hξ, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow,
      ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hpos.le,
      show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp hsq.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg u) (norm_nonneg _)).mp hsq.symm.le)

/-- Isometric linear embedding `W^{1,2}(E) →ₗᵢ[ℝ] RealAngularSobolev E 1`. -/
def ofW1pLinearIsometry :
    TauCeti.W1p (volume : Measure E) ⊤ 2 →ₗᵢ[ℝ] RealAngularSobolev E 1 where
  toFun := ofW1pToFun E
  map_add' := ofW1pToFun_add E
  map_smul' c := by rw [RingHom.id_apply]; exact ofW1pToFun_smul E c
  norm_map' := ofW1pToFun_norm E

/-- Density/surjectivity of `Lp.bochnerPlancherelEquiv` on complex Schwartz functions. -/
theorem exists_schwartz_bochnerFourier_eq' (ψ : 𝓢(E, ℂ)) :
    ∃ G : 𝓢(E, ℂ),
      Lp.bochnerPlancherelEquiv E ℂ (G.toLp 2 volume) = ψ.toLp 2 volume := by
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let sc : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E c hc).toContinuousLinearEquiv
  let G : 𝓢(E, ℂ) :=
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ sc (𝓕 ψ))
  refine ⟨G, Lp.ext ?_⟩
  have hG_eq : (G : E → ℂ) = fun ξ : E ↦ bochnerFourier (ψ : E → ℂ) (-ξ) := by
    ext ξ
    rw [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, bochnerFourier_eq_smul_fourier, SchwartzMap.fourier_coe]
    have hneg : (2 * Real.pi)⁻¹ • (-ξ) = c • ξ := by dsimp [c]; rw [smul_neg, neg_smul]
    rw [hneg]; rfl
  have hGtoLp : G.toLp 2 volume = (G.memLp 2 (by norm_num) volume).toLp G :=
    G.toLp_of_ne_zero (by norm_num)
  have hψtoLp : ψ.toLp 2 volume = (ψ.memLp 2 (by norm_num) volume).toLp ψ :=
    ψ.toLp_of_ne_zero (by norm_num)
  rw [hGtoLp, hψtoLp]
  filter_upwards [G.integrable.coeFn_bochnerPlancherelEquiv_toLp (G.memLp 2 (by norm_num) volume),
    (ψ.memLp 2 (by norm_num) volume).coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, hG_eq]
  exact Lp.bochnerFourier_bochnerFourier_neg_schwartz ψ x

/-- Norm invariance of `L^2` under pointwise complex conjugation. -/
theorem norm_conjLp_eq (f : Lp ℂ 2 (volume : Measure E)) :
    ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) f‖ = ‖f‖ := by
  have hsq : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) f),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f]
    refine integral_congr_ae ?_
    filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f] with ξ hξ
    rw [hξ]
    exact congrArg (· ^ 2) (Complex.norm_conj (f ξ))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mp hsq.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg f) (norm_nonneg _)).mp hsq.symm.le)

/-- Almost-everywhere formula for reflected-conjugate Schwartz `L^2` elements. -/
theorem coeFn_dilate_conj_schwartz (φ₀ : 𝓢(E, ℂ)) :
    (⇑(Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) (φ₀.toLp 2 volume))) :
      E → ℂ) =ᵐ[volume] fun ξ : E ↦ star (φ₀ (-ξ)) := by
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) (φ₀.toLp 2 volume))
  have h2 := hqmp.ae_eq_comp
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL (φ₀.toLp 2 volume)).trans
      (by filter_upwards [φ₀.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ; rw [hξ]))
  filter_upwards [h1, h2] with ξ hdil hcomp
  dsimp only [Function.comp_apply] at hcomp
  rw [hdil, hcomp, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply]

/-- Surjectivity of `ofW1pLinearIsometry`. -/
theorem ofW1pLinearIsometry_surjective :
    Function.Surjective (ofW1pLinearIsometry E) := by
  have hclosed : IsClosed (Set.range (ofW1pLinearIsometry E)) :=
    ((completeSpace_iff_isComplete_range
      (ofW1pLinearIsometry E).isometry.isUniformInducing).mp
      inferInstance).isClosed
  suffices hdense : DenseRange (ofW1pLinearIsometry E) by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_range]
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    v.halfFourier ε hε
  let w : E → ℂ := fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  let χ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ w ψ
  obtain ⟨G, hG⟩ := exists_schwartz_bochnerFourier_eq' E χ
  let φ : 𝓢(E, ℝ) := G.postcompCLM Complex.reCLM
  let u : TauCeti.W1p (volume : Measure E) ⊤ 2 := SchwartzMap.realToW1p φ
  refine ⟨u, ?_⟩
  let R := Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
  let C := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)
  have hhalf_u : (ofW1pLinearIsometry E u).halfFourier =
      (1 / 2 : ℝ) • (ψ.toLp 2 volume + R (C (ψ.toLp 2 volume))) := by
    have h1 : (ofW1pLinearIsometry E u).halfFourier = (memLp_weighted_ofW1p E u).toLp _ :=
      ofW1pToFun_halfFourier E u
    have htoC : TauCeti.W1p.toComplexLp u =
        (1 / 2 : ℝ) • (G.toLp 2 volume + C (G.toLp 2 volume)) := by
      apply Lp.ext
      filter_upwards [SchwartzMap.toComplexLp_realToW1p_ae φ, Lp.coeFn_smul (1 / 2 : ℝ)
          (G.toLp 2 volume + C (G.toLp 2 volume)),
        Lp.coeFn_add (G.toLp 2 volume) (C (G.toLp 2 volume)),
        G.coeFn_toLp (p := 2) (by norm_num) volume,
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL (G.toLp 2 volume)] with
        x hφ hsm hadd hGx hconj
      rw [hφ, hsm, Pi.smul_apply, hadd, Pi.add_apply]
      change (φ x : ℂ) =
        (1 / 2 : ℝ) • ((G.toLp 2 volume : E → ℂ) x + (C (G.toLp 2 volume) : E → ℂ) x)
      rw [hconj, hGx]
      simp only [φ, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.re_eq_add_conj,
        Complex.real_smul]
      push_cast
      ring
    have hFu : Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u) =
        (1 / 2 : ℝ) • (χ.toLp 2 volume + R (C (χ.toLp 2 volume))) := by
      rw [htoC]
      change Lp.bochnerPlancherelEquiv E ℂ
          (((1 / 2 : ℝ) : ℂ) • (G.toLp 2 volume + C (G.toLp 2 volume))) =
        ((1 / 2 : ℝ) : ℂ) • (χ.toLp 2 volume + R (C (χ.toLp 2 volume)))
      rw [map_smul, map_add, hG]
      congr 2
      exact (bochnerPlancherelEquiv_conjLp (G.toLp 2 volume)).trans (by rw [hG])
    rw [h1]
    apply Lp.ext
    filter_upwards [(memLp_weighted_ofW1p E u).coeFn_toLp,
      Lp.coeFn_smul (1 / 2 : ℝ) (ψ.toLp 2 volume + R (C (ψ.toLp 2 volume))),
      Lp.coeFn_add (ψ.toLp 2 volume) (R (C (ψ.toLp 2 volume))),
      ψ.coeFn_toLp (p := 2) (by norm_num) volume, coeFn_dilate_conj_schwartz E ψ,
      Lp.coeFn_smul (1 / 2 : ℝ) (χ.toLp 2 volume + R (C (χ.toLp 2 volume))),
      Lp.coeFn_add (χ.toLp 2 volume) (R (C (χ.toLp 2 volume))),
      χ.coeFn_toLp (p := 2) (by norm_num) volume, coeFn_dilate_conj_schwartz E χ] with
      ξ hspec hsm1 hadd1 hψξ hRCψξ hsm2 hadd2 hχξ hRCχξ
    rw [hspec, hFu, hsm2, Pi.smul_apply, hadd2, Pi.add_apply, hχξ, hRCχξ,
      hsm1, Pi.smul_apply, hadd1, Pi.add_apply, hψξ, hRCψξ]
    have hχ_eq : (χ : E → ℂ) ξ = (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ψ ξ := by
      simp [χ, w, SchwartzMap.smulLeftCLM_apply_apply hw]
    have hχ_neg : (χ : E → ℂ) (-ξ) = (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ψ (-ξ) := by
      simp [χ, w, SchwartzMap.smulLeftCLM_apply_apply hw]
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hpow : (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hpos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [hχ_eq, hχ_neg, star_mul']
    have hstarR : star (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
        (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_ofReal]
    rw [hstarR]
    simp only [Complex.real_smul]
    calc
      (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ((((1 / 2 : ℝ) : ℂ)) * ((((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ψ ξ +
            (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * star (ψ (-ξ))))
          = (((1 / 2 : ℝ) : ℂ)) * (((((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
              (((1 + ‖ξ‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) * (ψ ξ + star (ψ (-ξ)))) := by ring
      _ = (((1 / 2 : ℝ) : ℂ)) * (ψ ξ + star (ψ (-ξ))) := by
          rw [← Complex.ofReal_mul, hpow, Complex.ofReal_one, one_mul]
  have hdist : dist (ofW1pLinearIsometry E u) v =
      ‖(ofW1pLinearIsometry E u).halfFourier - v.halfFourier‖ := by
    rw [dist_eq_norm, ← norm_halfFourier, halfFourier_sub]
  have hv_fix : (1 / 2 : ℝ) • (v.halfFourier + R (C v.halfFourier)) = v.halfFourier := by
    rw [v.conj_reflection_halfFourier, ← two_smul ℝ v.halfFourier, smul_smul]
    norm_num
  have hdiff : (ofW1pLinearIsometry E u).halfFourier - v.halfFourier =
      (1 / 2 : ℝ) • ((ψ.toLp 2 volume - v.halfFourier) +
        R (C (ψ.toLp 2 volume - v.halfFourier))) := by
    rw [map_sub C, map_sub R, hhalf_u]
    nth_rw 1 [← hv_fix]
    simp only [smul_add, smul_sub]
    abel
  rw [dist_comm, hdist, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖ψ.toLp 2 volume - v.halfFourier + R (C (ψ.toLp 2 volume - v.halfFourier))‖ ≤
      ‖ψ.toLp 2 volume - v.halfFourier‖ + ‖R (C (ψ.toLp 2 volume - v.halfFourier))‖ :=
    norm_add_le _ _
  have hiso : ‖R (C (ψ.toLp 2 volume - v.halfFourier))‖ = ‖ψ.toLp 2 volume - v.halfFourier‖ := by
    rw [R.norm_map, norm_conjLp_eq]
  have hψ' : ‖ψ.toLp 2 volume - v.halfFourier‖ < ε := by
    rw [dist_comm, dist_eq_norm] at hψ
    exact hψ
  linarith

/-- **Exact isometric equivalence between TauCeti's weak-derivative Sobolev space `W^{1,2}(E)`
and `RealAngularSobolev E 1`**:
`TauCeti.W1p (volume : Measure E) ⊤ 2 ≃ₗᵢ[ℝ] RealAngularSobolev E 1`. -/
def ofW1pEquiv :
    TauCeti.W1p (volume : Measure E) ⊤ 2 ≃ₗᵢ[ℝ] RealAngularSobolev E 1 :=
  LinearIsometryEquiv.ofSurjective (ofW1pLinearIsometry E) (ofW1pLinearIsometry_surjective E)

/-- Under `ofW1pEquiv`, the angular-frequency Fourier transform `û` agrees almost everywhere
with `Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u)`. -/
theorem ofW1pEquiv_fourier_ae (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ((ofW1pEquiv E u).fourier : E → ℂ) =ᵐ[volume]
      (Lp.bochnerPlancherelEquiv E ℂ (TauCeti.W1p.toComplexLp u) : E → ℂ) := by
  have h1 : (ofW1pEquiv E u).halfFourier = (memLp_weighted_ofW1p E u).toLp _ := by
    change (ofW1pToFun E u).halfFourier = (memLp_weighted_ofW1p E u).toLp _
    exact ofW1pToFun_halfFourier E u
  filter_upwards [(ofW1pEquiv E u).fourier_ae_eq, (memLp_weighted_ofW1p E u).coeFn_toLp] with
    ξ hξ1 hξ2
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [hξ1, h1, hξ2, smul_smul, ← Real.rpow_add hpos, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, one_smul]

end W1pIdentification

end RealAngularSobolev

section GaussianWitness

/-- Half-order tempered Schwartz Gaussian `(1 + ‖ξ‖²)^{s/2} exp (-‖ξ‖² / 2)`. -/
def gaussianHalfSpectrum (s : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
    (SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num))

/-- Conjugation-reflection symmetry of `gaussianHalfSpectrum`. -/
theorem gaussianHalfSpectrum_conj_reflection (s : ℝ) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure ℝ)
        ((gaussianHalfSpectrum s).toLp 2 volume)) =
      (gaussianHalfSpectrum s).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [RealAngularSobolev.coeFn_dilate_conj_schwartz ℝ (gaussianHalfSpectrum s),
    (gaussianHalfSpectrum s).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hL hR
  rw [hL, hR]
  have hw : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [gaussianHalfSpectrum, hw, SchwartzMap.smulLeftCLM_apply_apply]
  rw [SchwartzMap.gaussian_apply, SchwartzMap.gaussian_apply, norm_neg, smul_eq_mul,
    star_mul', ← starRingEnd_apply, Complex.conj_ofReal, ← starRingEnd_apply, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, map_div₀, map_one, map_ofNat, map_pow, Complex.conj_ofReal]

/-- Concrete non-degenerate Gaussian witness with Fourier transform `ξ ↦ exp (-ξ² / 2)` in
`RealAngularSobolev ℝ s` for arbitrary real Sobolev order `s : ℝ`. -/
def angularGaussian (s : ℝ) : RealAngularSobolev ℝ s :=
  ⟨Complex.reCLM.compLpL 2 (volume : Measure ℝ)
    ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm ((gaussianHalfSpectrum s).toLp 2 volume))⟩

/-- Half-Fourier transform of `angularGaussian`. -/
theorem angularGaussian_halfFourier (s : ℝ) :
    (angularGaussian s).halfFourier = (gaussianHalfSpectrum s).toLp 2 volume :=
  RealAngularSobolev.halfFourier_eq_of_besselHalf_re ℝ (angularGaussian s)
    ((gaussianHalfSpectrum s).toLp 2 volume) (gaussianHalfSpectrum_conj_reflection s) rfl

/-- Almost everywhere on `ℝ`, the angular-frequency Fourier transform of `angularGaussian s` is
the standard Gaussian `ξ ↦ (Real.exp (-ξ² / 2) : ℂ)`. -/
theorem angularGaussian_fourier_ae (s : ℝ) :
    ((angularGaussian s).fourier : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-ξ ^ 2 / 2) : ℂ) := by
  have hw : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  filter_upwards [(angularGaussian s).fourier_ae_eq,
    Lp.ext_iff.mp (angularGaussian_halfFourier s),
    (gaussianHalfSpectrum s).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3
  rw [h1, h2, h3, gaussianHalfSpectrum, SchwartzMap.smulLeftCLM_apply_apply hw,
    SchwartzMap.gaussian_apply]
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hexp : (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2) = ((-ξ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    push_cast
    ring
  rw [hexp, ← Complex.ofReal_exp, Complex.real_smul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add hpos, show -s / 2 + s / 2 = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- `angularGaussian s` is nonzero in `RealAngularSobolev ℝ s` for every `s : ℝ`. -/
theorem angularGaussian_ne_zero (s : ℝ) : angularGaussian s ≠ 0 := by
  intro h0
  have hhf : (gaussianHalfSpectrum s).toLp 2 volume = (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [← angularGaussian_halfFourier s, h0, RealAngularSobolev.halfFourier_zero]
  have hae : ((gaussianHalfSpectrum s : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [(gaussianHalfSpectrum s).coeFn_toLp (p := 2) (by norm_num) volume,
      Lp.ext_iff.mp hhf, Lp.coeFn_zero ℂ 2 volume] with ξ h1 h2 h3
    exact h1.symm.trans (h2.trans h3)
  have hzero := Measure.eq_of_ae_eq hae (gaussianHalfSpectrum s).continuous continuous_zero
  have hval := congrFun hzero 0
  have hw : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [gaussianHalfSpectrum, SchwartzMap.smulLeftCLM_apply_apply hw,
    SchwartzMap.gaussian_apply] at hval
  simp at hval

end GaussianWitness

end Optimization
