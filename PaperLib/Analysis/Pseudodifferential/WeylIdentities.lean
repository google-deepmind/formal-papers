/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WignerCalculus
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylProduct

/-!
# Exact Weyl Operator Identities for Coordinate Derivatives and Fourier Multipliers

This module proves two exact algebraic identities for the Weyl Wigner distribution
`wignerTau (1/2)` and its quadratic form `quadTau (1/2)` under standard Lean axioms:

1. **Exact `Op^W(ζ_j)` identities** (`PaperLib.schwartzCoordDiff j u = (2πi)⁻¹ ∂_{x_j} u` on
   `CoordinateSpace n` for `j : Fin n`):
   - `PaperLib.quadHalf_schwartzCoordDiff_left`:
     `quadTau (1/2) e (schwartzCoordDiff j u) v =`
     `  quadTau (1/2) (ζ_j e - (4πi)⁻¹ ∂_{x_j} e) u v`
   - `PaperLib.quadHalf_schwartzCoordDiff_right`:
     `quadTau (1/2) e u (schwartzCoordDiff j v) =`
     `  quadTau (1/2) (ζ_j e + (4πi)⁻¹ ∂_{x_j} e) u v`
   - `PaperLib.quadHalf_schwartzCoordDiff_both`:
     `quadTau (1/2) e (schwartzCoordDiff j u) (schwartzCoordDiff j v) =`
     `  quadTau (1/2) (ζ_j² e + (16π²)⁻¹ ∂_{x_j}² e) u v`
2. **Exact Fourier-multiplier Wigner convolution**: for `φ ∈ 𝓢(CoordinateSpace n, ℂ)` and
   `M_φ u = 𝓕⁻ (φ • 𝓕 u)`,
   `quadTau (1/2) a (M_φ u) (M_φ v) = quadTau (1/2) (PaperLib.fourierConvSymbol φ a) u v`
   where `fourierConvSymbol φ a (x, ζ) = ∫ w, freqWignerKernel φ w ζ * a (x + w, ζ)`, and
   `PaperLib.freqWignerKernel φ w ζ = W_{1/2}(𝓕⁻ φ, 𝓕⁻ φ)(w, ζ)` satisfies:
   - `∫ w, freqWignerKernel φ w ζ = φ ζ * conj (φ ζ)`
   - `freqWignerKernel φ (-w) ζ = freqWignerKernel φ w ζ` (for real-valued `φ`)
   - `freqWignerKernel φ w ζ = 0` for `‖ζ‖ > R` whenever `φ` is supported in `‖ξ‖ ≤ R`
   - Exact dilation covariance under `φ ↦ (ξ ↦ φ (s⁻¹ • ξ))`.

## Main definitions

* `PaperLib.schwartzCoordDiff`: normalized coordinate differentiation operator
  `D_j = (2πi)⁻¹ ∂_{x_j}` on `𝓢(CoordinateSpace n, ℂ)`.
* `PaperLib.freqWignerKernel`: spatial Wigner kernel `W_{1/2}(𝓕⁻ φ, 𝓕⁻ φ)(w, ζ)` associated with
  a Schwartz Fourier multiplier `φ`.
* `PaperLib.fourierConvSymbol`: spatial convolution of a phase-space symbol `a` with
  `PaperLib.freqWignerKernel φ`.

## Main results

* `PaperLib.schwartzCoordDiff_apply`, `PaperLib.wignerHalf_schwartzCoordDeriv_sub`,
  `PaperLib.wignerHalf_schwartzCoordDiff_left`, `PaperLib.wignerHalf_schwartzCoordDiff_right`,
  `PaperLib.quadHalf_schwartzCoordDiff_left`, `PaperLib.quadHalf_schwartzCoordDiff_right`,
  `PaperLib.quadHalf_schwartzCoordDiff_both`: exact Wigner and Weyl quadratic-form identities for
  coordinate differentiation `D_j`.
* `PaperLib.wignerHalf_eq_fourier_integral`, `PaperLib.freqWignerKernel_eq_fourier`,
  `PaperLib.integral_freqWignerKernel`, `PaperLib.freqWignerKernel_neg_left`,
  `PaperLib.freqWignerKernel_eq_zero_of_lt_norm`, `PaperLib.freqWignerKernel_dilate`: frequency
  representation, total integral, evenness, support localization, and dilation covariance of
  `PaperLib.freqWignerKernel`.
* `PaperLib.wignerHalf_fourierMultiplier`, `PaperLib.fourierConvSymbol_apply`,
  `PaperLib.quadHalf_fourierMultiplier_eq`: exact spatial convolution formulas for Fourier
  multipliers in the Weyl calculus.

## References

* L. Hörmander, *The Weyl calculus of pseudo-differential operators*, Comm. Pure Appl. Math. 32
  (1979), no. 3, 359–443, doi:10.1002/cpa.3160320304.
* C. Fefferman and D. H. Phong, *On positivity of pseudo-differential operators*, Proc. Nat. Acad.
  Sci. U.S.A. 75 (1978), no. 10, 4673–4674, doi:10.1073/pnas.75.10.4673.
* G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press, 1989,
  doi:10.1515/9781400882427.
* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, AMS, 2012,
  doi:10.1090/gsm/138.
* Sergey A. Ponomarenko, Morteza Hajati, *Wigner picture of partially coherent accelerating
  beams*, arXiv:2601.11416 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace PaperLib

open TauCeti TauCeti.Symbol

section CoordDiffIdentities

/-- The differentiation operator `D_j = (2πi)⁻¹ ∂_{x_j}` on `𝓢(CoordinateSpace n, ℂ)`,
corresponding to Weyl quantization of `ζ_j`. -/
public def schwartzCoordDiff {n : ℕ} (j : Fin n) (u : 𝓢(CoordinateSpace n, ℂ)) :
    𝓢(CoordinateSpace n, ℂ) :=
  ((2 * π : ℂ) * Complex.I)⁻¹ • schwartzCoordDeriv j u

@[simp] public theorem schwartzCoordDiff_apply {n : ℕ} (j : Fin n)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    schwartzCoordDiff j u x = ((2 * π : ℂ) * Complex.I)⁻¹ * schwartzCoordDeriv j u x := by
  simp [schwartzCoordDiff, smul_eq_mul]

/-- Integration by parts in the `t_j`-variable of `wignerTau (1/2) u v`:
`W_{1/2}(∂_j u, v)(z) - W_{1/2}(u, ∂_j v)(z) = 4πi ζ_j W_{1/2}(u, v)(z)`. -/
public theorem wignerHalf_schwartzCoordDeriv_sub {n : ℕ} (j : Fin n)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) (schwartzCoordDeriv j u) v z -
      wignerTau (1 / 2) u (schwartzCoordDeriv j v) z =
      (4 * (π : ℂ) * Complex.I * (phaseSnd z j : ℂ)) * wignerTau (1 / 2) u v z := by
  let x := phaseFst z
  let ζ := phaseSnd z
  let ej : CoordinateSpace n := EuclideanSpace.single j (1 : ℝ)
  let f : CoordinateSpace n → ℂ := fun t ↦ (𝐞 (-⟪t, ζ⟫) : ℂ)
  let f' : CoordinateSpace n → ℂ := fun t ↦
    (-(2 * (π : ℂ) * Complex.I * (ζ j : ℂ))) * (𝐞 (-⟪t, ζ⟫) : ℂ)
  let g : CoordinateSpace n → ℂ := fun t ↦
    u (x + (1 / 2 : ℝ) • t) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t))
  let g' : CoordinateSpace n → ℂ := fun t ↦
    (1 / 2 : ℂ) * (schwartzCoordDeriv j u (x + (1 / 2 : ℝ) • t) *
        starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t))) -
      (1 / 2 : ℂ) * (u (x + (1 / 2 : ℝ) • t) *
        starRingEnd ℂ (schwartzCoordDeriv j v (x - (1 / 2 : ℝ) • t)))
  have hprod_int : ∀ (a b : 𝓢(CoordinateSpace n, ℂ)),
      Integrable (fun t : CoordinateSpace n ↦
        (𝐞 (-⟪t, ζ⟫) : ℂ) * (a (x + (1 / 2 : ℝ) • t) * starRingEnd ℂ (b (x - (1 / 2 : ℝ) • t))))
        volume := fun a b ↦ by
    obtain ⟨Cb, _, hCb⟩ := exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le b 0 0
    have ha_int : Integrable (fun t : CoordinateSpace n ↦
        ‖a (x + (1 / 2 : ℝ) • t)‖) volume := by
      have h1 : Integrable (fun y : CoordinateSpace n ↦ ‖a y‖) volume := a.integrable.norm
      have h2 := (h1.comp_add_left x).comp_smul (show (1 / 2 : ℝ) ≠ 0 by norm_num)
      exact h2
    refine (ha_int.mul_const Cb).mono' ?_ (.of_forall fun t ↦ ?_)
    · exact (by fun_prop : Continuous fun t ↦
        (𝐞 (-⟪t, ζ⟫) : ℂ) * (a (x + (1 / 2 : ℝ) • t) *
          starRingEnd ℂ (b (x - (1 / 2 : ℝ) • t)))).aestronglyMeasurable
    · simp only [norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]
      have hb_le : ‖b (x - (1 / 2 : ℝ) • t)‖ ≤ Cb := by
        simpa [norm_iteratedFDeriv_zero] using hCb (x - (1 / 2 : ℝ) • t)
      gcongr
  have hfg : Integrable (fun t ↦ ContinuousLinearMap.mul ℝ ℂ (f t) (g t)) volume :=
    hprod_int u v
  have hf'g : Integrable (fun t ↦ ContinuousLinearMap.mul ℝ ℂ (f' t) (g t)) volume := by
    change Integrable (fun t ↦ (-(2 * (π : ℂ) * Complex.I * (ζ j : ℂ))) * f t * g t) volume
    have h := (hprod_int u v).const_mul (-(2 * (π : ℂ) * Complex.I * (ζ j : ℂ)))
    exact h.congr (.of_forall fun t ↦ by dsimp only [f, g]; ring)
  have hfg' : Integrable (fun t ↦ ContinuousLinearMap.mul ℝ ℂ (f t) (g' t)) volume := by
    have h1 := (hprod_int (schwartzCoordDeriv j u) v).const_mul (1 / 2 : ℂ)
    have h2 := (hprod_int u (schwartzCoordDeriv j v)).const_mul (1 / 2 : ℂ)
    exact (h1.sub h2).congr (.of_forall fun t ↦ by
      simp only [Pi.sub_apply, ContinuousLinearMap.mul_apply', f, g']; ring)
  have hf_deriv : ∀ t ∈ tsupport g, HasLineDerivAt ℝ f (f' t) t ej := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -⟪t + s • ej, ζ⟫) (-ζ j) 0 := by
      have hEq : (fun s : ℝ ↦ -⟪t + s • ej, ζ⟫) = fun s : ℝ ↦ -⟪t, ζ⟫ + (-ζ j) * s := by
        funext s
        rw [inner_add_left, inner_smul_left]
        have hej : ⟪ej, ζ⟫ = ζ j := by
          simp [ej]
        rw [hej]; simp only [RCLike.conj_to_real]; ring
      rw [hEq]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-ζ j)).const_add (-⟪t, ζ⟫)
    have hC : HasDerivAt (fun s : ℝ ↦
        Complex.exp (((2 * π * (-⟪t + s • ej, ζ⟫) : ℝ) : ℂ) * Complex.I))
        (f' t) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((2 * π * (-⟪t + s • ej, ζ⟫) : ℝ) : ℂ) * Complex.I)
          (((2 * π * (-ζ j) : ℝ) : ℂ) * Complex.I) 0 := by
        exact ((hlin.const_mul (2 * π)).ofReal_comp).mul_const Complex.I
      have h2 := h1.cexp
      convert h2 using 1
      simp only [f', zero_smul, add_zero, Real.fourierChar_apply, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    change HasDerivAt (fun s : ℝ ↦ f (t + s • ej)) (f' t) 0
    convert hC using 1
    funext s
    simp [f, Real.fourierChar_apply]
  have hg_deriv : ∀ t ∈ tsupport f, HasLineDerivAt ℝ g (g' t) t ej := fun t _ ↦ by
    have hu_d : HasDerivAt (fun s : ℝ ↦ u (x + (1 / 2 : ℝ) • (t + s • ej)))
        ((1 / 2 : ℂ) * schwartzCoordDeriv j u (x + (1 / 2 : ℝ) • t)) 0 := by
      have harg : ∀ s : ℝ, x + (1 / 2 : ℝ) • (t + s • ej) =
          (x + (1 / 2 : ℝ) • t) + s • ((1 / 2 : ℝ) • ej) := fun s ↦ by module
      have hlin : HasDerivAt (fun s : ℝ ↦ (x + (1 / 2 : ℝ) • t) + s • ((1 / 2 : ℝ) • ej))
          ((1 / 2 : ℝ) • ej) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 / 2 : ℝ) • ej)).const_add
          (x + (1 / 2 : ℝ) • t)
      have hu0 : HasFDerivAt (u : CoordinateSpace n → ℂ)
          (fderiv ℝ (u : CoordinateSpace n → ℂ) (x + (1 / 2 : ℝ) • t))
          ((fun s : ℝ ↦ (x + (1 / 2 : ℝ) • t) + s • ((1 / 2 : ℝ) • ej)) 0) := by
        simpa [zero_smul, add_zero] using
          ((u.smooth 1).differentiable (by norm_num) (x + (1 / 2 : ℝ) • t)).hasFDerivAt
      have hcomp : HasDerivAt (fun s : ℝ ↦ u ((x + (1 / 2 : ℝ) • t) + s • ((1 / 2 : ℝ) • ej)))
          (fderiv ℝ (u : CoordinateSpace n → ℂ) (x + (1 / 2 : ℝ) • t) ((1 / 2 : ℝ) • ej)) 0 :=
        hu0.comp_hasDerivAt 0 hlin
      simp_rw [harg]
      convert hcomp using 1
      rw [map_smul, schwartzCoordDeriv_apply, Complex.real_smul]
      norm_num; rfl
    have hv_d : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (v (x - (1 / 2 : ℝ) • (t + s • ej))))
        (-(1 / 2 : ℂ) * starRingEnd ℂ (schwartzCoordDeriv j v (x - (1 / 2 : ℝ) • t))) 0 := by
      have harg : ∀ s : ℝ, x - (1 / 2 : ℝ) • (t + s • ej) =
          (x - (1 / 2 : ℝ) • t) + s • (-(1 / 2 : ℝ) • ej) := fun s ↦ by module
      have hlin : HasDerivAt (fun s : ℝ ↦ (x - (1 / 2 : ℝ) • t) + s • (-(1 / 2 : ℝ) • ej))
          (-(1 / 2 : ℝ) • ej) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-(1 / 2 : ℝ) • ej)).const_add
          (x - (1 / 2 : ℝ) • t)
      have hv0 : HasFDerivAt (v : CoordinateSpace n → ℂ)
          (fderiv ℝ (v : CoordinateSpace n → ℂ) (x - (1 / 2 : ℝ) • t))
          ((fun s : ℝ ↦ (x - (1 / 2 : ℝ) • t) + s • (-(1 / 2 : ℝ) • ej)) 0) := by
        simpa [zero_smul, add_zero] using
          ((v.smooth 1).differentiable (by norm_num) (x - (1 / 2 : ℝ) • t)).hasFDerivAt
      have hcomp := hv0.comp_hasDerivAt 0 hlin
      have hconj : HasDerivAt
          (fun s : ℝ ↦ starRingEnd ℂ (v ((x - (1 / 2 : ℝ) • t) + s • (-(1 / 2 : ℝ) • ej))))
          (starRingEnd ℂ (fderiv ℝ (v : CoordinateSpace n → ℂ) (x - (1 / 2 : ℝ) • t)
            (-(1 / 2 : ℝ) • ej))) 0 :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hcomp
      simp_rw [harg]
      convert hconj using 1
      rw [map_smul, Complex.real_smul, map_mul, schwartzCoordDeriv_apply]
      simp [ej, map_ofNat]
    change HasDerivAt (fun s : ℝ ↦ g (t + s • ej)) (g' t) 0
    have hmul := hu_d.mul hv_d
    convert hmul using 1
    simp only [g', zero_smul, add_zero]
    ring
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hf'g hfg' hfg hf_deriv hg_deriv
  have hlhs : ∫ t, ContinuousLinearMap.mul ℝ ℂ (f t) (g' t) =
      (1 / 2 : ℂ) * (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z -
        wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) := by
    have hsplit : (fun t ↦ ContinuousLinearMap.mul ℝ ℂ (f t) (g' t)) =
        fun t ↦ (1 / 2 : ℂ) * ((𝐞 (-⟪t, ζ⟫) : ℂ) *
            (schwartzCoordDeriv j u (x + (1 / 2 : ℝ) • t) *
              starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t)))) -
          (1 / 2 : ℂ) * ((𝐞 (-⟪t, ζ⟫) : ℂ) *
            (u (x + (1 / 2 : ℝ) • t) *
              starRingEnd ℂ (schwartzCoordDeriv j v (x - (1 / 2 : ℝ) • t)))) := by
      funext t; simp only [ContinuousLinearMap.mul_apply', f, g']; ring
    rw [hsplit, integral_sub ((hprod_int _ _).const_mul _) ((hprod_int _ _).const_mul _),
      integral_const_mul, integral_const_mul, ← mul_sub, wignerTau_def, wignerTau_def]
    congr 2 <;> (refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [x, ζ]; norm_num)
  have hrhs : -∫ t, ContinuousLinearMap.mul ℝ ℂ (f' t) (g t) =
      (2 * (π : ℂ) * Complex.I * (ζ j : ℂ)) * wignerTau (1 / 2) u v z := by
    have hpull : (fun t ↦ ContinuousLinearMap.mul ℝ ℂ (f' t) (g t)) =
        fun t ↦ (-(2 * (π : ℂ) * Complex.I * (ζ j : ℂ))) *
          ((𝐞 (-⟪t, ζ⟫) : ℂ) * (u (x + (1 / 2 : ℝ) • t) *
            starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t)))) := by
      funext t; simp only [ContinuousLinearMap.mul_apply', f', g]; ring
    rw [hpull, integral_const_mul, wignerTau_def]
    have heq : ∫ t, (𝐞 (-⟪t, ζ⟫) : ℂ) *
          (u (x + (1 / 2 : ℝ) • t) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t))) =
        ∫ t, (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
          (u (phaseFst z + (1 / 2 : ℝ) • t) *
            starRingEnd ℂ (v (phaseFst z - (1 - 1 / 2 : ℝ) • t))) :=
      integral_congr_ae (.of_forall fun t ↦ by dsimp only [x, ζ]; norm_num)
    rw [heq]; ring
  rw [hlhs, hrhs] at hibp
  have h2 := congrArg (fun c : ℂ ↦ (2 : ℂ) * c) hibp
  dsimp only [ζ] at h2
  calc wignerTau (1 / 2) (schwartzCoordDeriv j u) v z -
        wignerTau (1 / 2) u (schwartzCoordDeriv j v) z
      = (2 : ℂ) * ((1 / 2 : ℂ) * (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z -
          wignerTau (1 / 2) u (schwartzCoordDeriv j v) z)) := by ring
    _ = (2 : ℂ) * ((2 * (π : ℂ) * Complex.I * (phaseSnd z j : ℂ)) *
          wignerTau (1 / 2) u v z) := h2
    _ = (4 * (π : ℂ) * Complex.I * (phaseSnd z j : ℂ)) * wignerTau (1 / 2) u v z := by ring

/-- Exact left action of `schwartzCoordDiff` on `wignerTau (1/2)`:
`W_{1/2}(D_j u, v)(z) = ζ_j W_{1/2}(u, v)(z) + (4πi)⁻¹ ∂_{x_j} W_{1/2}(u, v)(z)`. -/
public theorem wignerHalf_schwartzCoordDiff_left {n : ℕ} (j : Fin n)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) (schwartzCoordDiff j u) v z =
      (phaseSnd z j : ℂ) * wignerTau (1 / 2) u v z +
        ((4 * (π : ℂ) * Complex.I)⁻¹) *
          lineDeriv ℝ (wignerTau (1 / 2) u v) z
            (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) := by
  have hsub := wignerHalf_schwartzCoordDeriv_sub j u v z
  have hadd := (hasLineDerivAt_wignerTau_fst (1 / 2) u v z j).lineDeriv
  have hsmul : wignerTau (1 / 2) (schwartzCoordDiff j u) v z =
      ((2 * (π : ℂ) * Complex.I)⁻¹) *
        wignerTau (1 / 2) (schwartzCoordDeriv j u) v z := by
    rw [wignerTau_def, wignerTau_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [schwartzCoordDiff_apply]; ring
  have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hsmul, hadd]
  have hcomb : (2 : ℂ) * wignerTau (1 / 2) (schwartzCoordDeriv j u) v z =
      (4 * (π : ℂ) * Complex.I * (phaseSnd z j : ℂ)) * wignerTau (1 / 2) u v z +
        (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
          wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) := by
    linear_combination hsub
  have hdiv : wignerTau (1 / 2) (schwartzCoordDeriv j u) v z =
      (2 * (π : ℂ) * Complex.I) * ((phaseSnd z j : ℂ) * wignerTau (1 / 2) u v z +
        (4 * (π : ℂ) * Complex.I)⁻¹ *
          (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
            wignerTau (1 / 2) u (schwartzCoordDeriv j v) z)) := by
    have hmul : (2 * (π : ℂ) * Complex.I) * (4 * (π : ℂ) * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      have h4 : (4 * (π : ℂ) * Complex.I) = 2 * (2 * (π : ℂ) * Complex.I) := by ring
      rw [h4, mul_inv, mul_left_comm, mul_inv_cancel₀ hpi, mul_one]
    rw [mul_add, ← mul_assoc _ (4 * (π : ℂ) * Complex.I)⁻¹, hmul]
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2ne
    calc (2 : ℂ) * wignerTau (1 / 2) (schwartzCoordDeriv j u) v z
        = (4 * (π : ℂ) * Complex.I * (phaseSnd z j : ℂ)) * wignerTau (1 / 2) u v z +
            (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
              wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) := hcomb
      _ = 2 * ((2 * (π : ℂ) * Complex.I) * ((phaseSnd z j : ℂ) * wignerTau (1 / 2) u v z) +
            (2 : ℂ)⁻¹ * (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
              wignerTau (1 / 2) u (schwartzCoordDeriv j v) z)) := by
          field_simp [h2ne]; ring
  conv_lhs => rw [hdiv]
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- Exact right action of `schwartzCoordDiff` on `wignerTau (1/2)`:
`W_{1/2}(u, D_j v)(z) = ζ_j W_{1/2}(u, v)(z) - (4πi)⁻¹ ∂_{x_j} W_{1/2}(u, v)(z)`. -/
public theorem wignerHalf_schwartzCoordDiff_right {n : ℕ} (j : Fin n)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) u (schwartzCoordDiff j v) z =
      (phaseSnd z j : ℂ) * wignerTau (1 / 2) u v z -
        ((4 * (π : ℂ) * Complex.I)⁻¹) *
          lineDeriv ℝ (wignerTau (1 / 2) u v) z
            (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) := by
  have hsub := wignerHalf_schwartzCoordDeriv_sub j u v z
  have hadd := (hasLineDerivAt_wignerTau_fst (1 / 2) u v z j).lineDeriv
  have hsmul : wignerTau (1 / 2) u (schwartzCoordDiff j v) z =
      -((2 * (π : ℂ) * Complex.I)⁻¹) *
        wignerTau (1 / 2) u (schwartzCoordDeriv j v) z := by
    rw [wignerTau_def, wignerTau_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [schwartzCoordDiff_apply, map_mul, map_inv₀, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    have : ((2 : ℂ) * ↑π * -Complex.I)⁻¹ = -(2 * (π : ℂ) * Complex.I)⁻¹ := by
      rw [show (2 : ℂ) * ↑π * -Complex.I = -(2 * (π : ℂ) * Complex.I) by ring, inv_neg]
    rw [this]; ring
  have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hsmul, hadd]
  have hcomb : (2 : ℂ) * wignerTau (1 / 2) u (schwartzCoordDeriv j v) z =
      (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
          wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) -
        (4 * (π : ℂ) * Complex.I * (phaseSnd z j : ℂ)) * wignerTau (1 / 2) u v z := by
    linear_combination -hsub
  have hdiv : -wignerTau (1 / 2) u (schwartzCoordDeriv j v) z =
      (2 * (π : ℂ) * Complex.I) * ((phaseSnd z j : ℂ) * wignerTau (1 / 2) u v z -
        (4 * (π : ℂ) * Complex.I)⁻¹ *
          (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
            wignerTau (1 / 2) u (schwartzCoordDeriv j v) z)) := by
    have hmul : (2 * (π : ℂ) * Complex.I) * (4 * (π : ℂ) * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      have h4 : (4 * (π : ℂ) * Complex.I) = 2 * (2 * (π : ℂ) * Complex.I) := by ring
      rw [h4, mul_inv, mul_left_comm, mul_inv_cancel₀ hpi, mul_one]
    rw [mul_sub, ← mul_assoc _ (4 * (π : ℂ) * Complex.I)⁻¹, hmul]
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2ne
    calc (2 : ℂ) * (-wignerTau (1 / 2) u (schwartzCoordDeriv j v) z)
        = (4 * (π : ℂ) * Complex.I * (phaseSnd z j : ℂ)) * wignerTau (1 / 2) u v z -
            (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
              wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) := by linear_combination -hcomb
      _ = 2 * ((2 * (π : ℂ) * Complex.I) * ((phaseSnd z j : ℂ) * wignerTau (1 / 2) u v z) -
            (2 : ℂ)⁻¹ * (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
              wignerTau (1 / 2) u (schwartzCoordDeriv j v) z)) := by
          field_simp [h2ne]; ring
  calc -((2 * (π : ℂ) * Complex.I)⁻¹) *
          wignerTau (1 / 2) u (schwartzCoordDeriv j v) z
      = (2 * (π : ℂ) * Complex.I)⁻¹ *
          (-wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) := by ring
    _ = _ := by rw [hdiv, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

private lemma nonneg_of_poly_bound {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {C : ℝ} {M : ℕ}
    (hf : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ M) : 0 ≤ C := by
  have h0 := hf 0
  simp only [norm_zero, add_zero, one_pow, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- Integration by parts in `x_j` for `quadTau (1/2)`:
`∫ e(z) ∂_{x_j} W_{1/2}(u, v)(z) = -∫ (∂_{x_j} e)(z) W_{1/2}(u, v)(z)`. -/
private lemma integral_mul_lineDeriv_wignerHalf {n : ℕ} (j : Fin n)
    {e : CoordinateSpace (n + n) → ℂ} {C : ℝ} {M : ℕ}
    (he : ContDiff ℝ 1 e)
    (he_bd : ∀ z, ‖e z‖ ≤ C * (1 + ‖z‖) ^ M)
    (he'_bd : ∀ z, ‖fderiv ℝ e z
      (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ))‖ ≤
        C * (1 + ‖z‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    ∫ z : CoordinateSpace (n + n),
        e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z
          (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) =
      -∫ z : CoordinateSpace (n + n),
        fderiv ℝ e z (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) *
          wignerTau (1 / 2) u v z := by
  let vj : CoordinateSpace (n + n) :=
    EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)
  have hC0 : 0 ≤ C := nonneg_of_poly_bound he_bd
  have he_cont : Continuous e := he.continuous
  have he'_cont : Continuous fun z ↦ fderiv ℝ e z vj :=
    (he.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw_deriv : ∀ z, HasLineDerivAt ℝ (wignerTau (1 / 2) u v)
      (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
        wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) z vj := fun z ↦
    hasLineDerivAt_wignerTau_fst (1 / 2) u v z j
  have hint_eg : Integrable (fun z ↦ ContinuousLinearMap.mul ℝ ℂ (e z) (wignerTau (1 / 2) u v z))
      volume := by
    refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v M).const_mul C).mono'
      (he_cont.aestronglyMeasurable.mul (continuous_wignerTau (1 / 2) u v).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply', norm_mul]
    calc ‖e z‖ * ‖wignerTau (1 / 2) u v z‖
        ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u v z‖ := by gcongr; exact he_bd z
      _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) := by ring
  have hint_e'g : Integrable (fun z ↦ ContinuousLinearMap.mul ℝ ℂ (fderiv ℝ e z vj)
      (wignerTau (1 / 2) u v z)) volume := by
    refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v M).const_mul C).mono'
      (he'_cont.aestronglyMeasurable.mul (continuous_wignerTau (1 / 2) u v).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply', norm_mul]
    calc ‖fderiv ℝ e z vj‖ * ‖wignerTau (1 / 2) u v z‖
        ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u v z‖ := by gcongr; exact he'_bd z
      _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) := by ring
  have hint_eg' : Integrable (fun z ↦ ContinuousLinearMap.mul ℝ ℂ (e z)
      (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
        wignerTau (1 / 2) u (schwartzCoordDeriv j v) z)) volume := by
    have h1 : Integrable (fun z ↦ e z * wignerTau (1 / 2) (schwartzCoordDeriv j u) v z) volume := by
      refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2)
        (schwartzCoordDeriv j u) v M).const_mul C).mono'
        (he_cont.aestronglyMeasurable.mul
          (continuous_wignerTau (1 / 2) _ _).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      calc ‖e z‖ * ‖wignerTau (1 / 2) (schwartzCoordDeriv j u) v z‖
          ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) (schwartzCoordDeriv j u) v z‖ := by
            gcongr; exact he_bd z
        _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) (schwartzCoordDeriv j u) v z‖) := by ring
    have h2 : Integrable (fun z ↦ e z * wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) volume := by
      refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2)
        u (schwartzCoordDeriv j v) M).const_mul C).mono'
        (he_cont.aestronglyMeasurable.mul
          (continuous_wignerTau (1 / 2) _ _).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      calc ‖e z‖ * ‖wignerTau (1 / 2) u (schwartzCoordDeriv j v) z‖
          ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u (schwartzCoordDeriv j v) z‖ := by
            gcongr; exact he_bd z
        _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u (schwartzCoordDeriv j v) z‖) := by ring
    exact (h1.add h2).congr (.of_forall fun z ↦ by
      simp only [ContinuousLinearMap.mul_apply', Pi.add_apply]; ring)
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hint_e'g hint_eg' hint_eg
    (fun z _ ↦ (he.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt vj)
    (fun z _ ↦ hw_deriv z)
  have heq : (fun z ↦ e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z vj) =
      fun z ↦ ContinuousLinearMap.mul ℝ ℂ (e z)
        (wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
          wignerTau (1 / 2) u (schwartzCoordDeriv j v) z) := by
    funext z; rw [(hw_deriv z).lineDeriv]; rfl
  rw [heq, hibp]
  rfl

/-- Exact left action of `schwartzCoordDiff` inside `quadTau (1/2)`:
`quadTau (1/2) e (D_j u) v = quadTau (1/2) (ζ_j e - (4πi)⁻¹ ∂_{x_j} e) u v`. -/
public theorem quadHalf_schwartzCoordDiff_left {n : ℕ} (j : Fin n)
    {e : CoordinateSpace (n + n) → ℂ} {C : ℝ} {M : ℕ}
    (he : ContDiff ℝ 1 e)
    (he_bd : ∀ z, ‖e z‖ ≤ C * (1 + ‖z‖) ^ M)
    (he'_bd : ∀ z, ‖fderiv ℝ e z
      (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ))‖ ≤
        C * (1 + ‖z‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) e (schwartzCoordDiff j u) v =
      quadTau (1 / 2)
        (fun z ↦ (phaseSnd z j : ℂ) * e z -
          ((4 * (π : ℂ) * Complex.I)⁻¹) *
            fderiv ℝ e z (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)))
        u v := by
  let vj : CoordinateSpace (n + n) :=
    EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)
  have hC0 : 0 ≤ C := nonneg_of_poly_bound he_bd
  rw [quadTau_def, quadTau_def]
  have hsplit : (fun z ↦ e z * wignerTau (1 / 2) (schwartzCoordDiff j u) v z) =
      fun z ↦ ((phaseSnd z j : ℂ) * e z) * wignerTau (1 / 2) u v z +
        ((4 * (π : ℂ) * Complex.I)⁻¹) *
          (e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z vj) := by
    funext z; rw [wignerHalf_schwartzCoordDiff_left]; ring
  have hint1 : Integrable (fun z ↦ ((phaseSnd z j : ℂ) * e z) * wignerTau (1 / 2) u v z)
      volume := by
    refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v (M + 1)).const_mul C).mono'
      (((by fun_prop : Continuous fun z : CoordinateSpace (n + n) ↦
          (phaseSnd z j : ℂ)).mul he.continuous).aestronglyMeasurable.mul
        (continuous_wignerTau (1 / 2) u v).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real]
    have hζ : ‖phaseSnd z j‖ ≤ 1 + ‖z‖ := by
      have h1 : ‖phaseSnd z j‖ ≤ ‖phaseSnd z‖ := PiLp.norm_apply_le (phaseSnd z) j
      linarith [norm_phaseSnd_le z]
    calc ‖phaseSnd z j‖ * ‖e z‖ * ‖wignerTau (1 / 2) u v z‖
        ≤ (1 + ‖z‖) * (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u v z‖ := by
          gcongr; exact he_bd z
      _ = C * ((1 + ‖z‖) ^ (M + 1) * ‖wignerTau (1 / 2) u v z‖) := by rw [pow_succ]; ring
  have hint2 : Integrable (fun z ↦ e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z vj) volume := by
    have heq : (fun z ↦ e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z vj) =
        fun z ↦ e z * wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
          e z * wignerTau (1 / 2) u (schwartzCoordDeriv j v) z := by
      funext z
      rw [(hasLineDerivAt_wignerTau_fst (1 / 2) u v z j).lineDeriv]; ring
    rw [heq]
    have hmk : ∀ (a b : 𝓢(CoordinateSpace n, ℂ)),
        Integrable (fun z ↦ e z * wignerTau (1 / 2) a b z) volume := fun a b ↦ by
      refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) a b M).const_mul C).mono'
        (he.continuous.aestronglyMeasurable.mul
          (continuous_wignerTau (1 / 2) a b).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      calc ‖e z‖ * ‖wignerTau (1 / 2) a b z‖
          ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) a b z‖ := by gcongr; exact he_bd z
        _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) a b z‖) := by ring
    exact (hmk _ _).add (hmk _ _)
  have hint3 : Integrable (fun z ↦ fderiv ℝ e z vj * wignerTau (1 / 2) u v z) volume := by
    refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v M).const_mul C).mono'
      (((he.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable.mul
        (continuous_wignerTau (1 / 2) u v).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    calc ‖fderiv ℝ e z vj‖ * ‖wignerTau (1 / 2) u v z‖
        ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u v z‖ := by gcongr; exact he'_bd z
      _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) := by ring
  rw [hsplit, integral_add hint1 (hint2.const_mul _), integral_const_mul,
    integral_mul_lineDeriv_wignerHalf j he he_bd he'_bd u v]
  have hrhs : (fun z ↦ ((phaseSnd z j : ℂ) * e z -
        (4 * (π : ℂ) * Complex.I)⁻¹ * fderiv ℝ e z vj) * wignerTau (1 / 2) u v z) =
      fun z ↦ ((phaseSnd z j : ℂ) * e z) * wignerTau (1 / 2) u v z -
        (4 * (π : ℂ) * Complex.I)⁻¹ * (fderiv ℝ e z vj * wignerTau (1 / 2) u v z) := by
    funext z; ring
  rw [hrhs, integral_sub hint1 (hint3.const_mul _), integral_const_mul]; ring

/-- Exact right action of `schwartzCoordDiff` inside `quadTau (1/2)`:
`quadTau (1/2) e u (D_j v) = quadTau (1/2) (ζ_j e + (4πi)⁻¹ ∂_{x_j} e) u v`. -/
public theorem quadHalf_schwartzCoordDiff_right {n : ℕ} (j : Fin n)
    {e : CoordinateSpace (n + n) → ℂ} {C : ℝ} {M : ℕ}
    (he : ContDiff ℝ 1 e)
    (he_bd : ∀ z, ‖e z‖ ≤ C * (1 + ‖z‖) ^ M)
    (he'_bd : ∀ z, ‖fderiv ℝ e z
      (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ))‖ ≤
        C * (1 + ‖z‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) e u (schwartzCoordDiff j v) =
      quadTau (1 / 2)
        (fun z ↦ (phaseSnd z j : ℂ) * e z +
          ((4 * (π : ℂ) * Complex.I)⁻¹) *
            fderiv ℝ e z (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)))
        u v := by
  let vj : CoordinateSpace (n + n) :=
    EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)
  have hC0 : 0 ≤ C := nonneg_of_poly_bound he_bd
  rw [quadTau_def, quadTau_def]
  have hsplit : (fun z ↦ e z * wignerTau (1 / 2) u (schwartzCoordDiff j v) z) =
      fun z ↦ ((phaseSnd z j : ℂ) * e z) * wignerTau (1 / 2) u v z -
        ((4 * (π : ℂ) * Complex.I)⁻¹) *
          (e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z vj) := by
    funext z; rw [wignerHalf_schwartzCoordDiff_right]; ring
  have hint1 : Integrable (fun z ↦ ((phaseSnd z j : ℂ) * e z) * wignerTau (1 / 2) u v z)
      volume := by
    refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v (M + 1)).const_mul C).mono'
      (((by fun_prop : Continuous fun z : CoordinateSpace (n + n) ↦
          (phaseSnd z j : ℂ)).mul he.continuous).aestronglyMeasurable.mul
        (continuous_wignerTau (1 / 2) u v).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real]
    have hζ : ‖phaseSnd z j‖ ≤ 1 + ‖z‖ := by
      have h1 : ‖phaseSnd z j‖ ≤ ‖phaseSnd z‖ := PiLp.norm_apply_le (phaseSnd z) j
      linarith [norm_phaseSnd_le z]
    calc ‖phaseSnd z j‖ * ‖e z‖ * ‖wignerTau (1 / 2) u v z‖
        ≤ (1 + ‖z‖) * (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u v z‖ := by
          gcongr; exact he_bd z
      _ = C * ((1 + ‖z‖) ^ (M + 1) * ‖wignerTau (1 / 2) u v z‖) := by rw [pow_succ]; ring
  have hint2 : Integrable (fun z ↦ e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z vj) volume := by
    have heq : (fun z ↦ e z * lineDeriv ℝ (wignerTau (1 / 2) u v) z vj) =
        fun z ↦ e z * wignerTau (1 / 2) (schwartzCoordDeriv j u) v z +
          e z * wignerTau (1 / 2) u (schwartzCoordDeriv j v) z := by
      funext z
      rw [(hasLineDerivAt_wignerTau_fst (1 / 2) u v z j).lineDeriv]; ring
    rw [heq]
    have hmk : ∀ (a b : 𝓢(CoordinateSpace n, ℂ)),
        Integrable (fun z ↦ e z * wignerTau (1 / 2) a b z) volume := fun a b ↦ by
      refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) a b M).const_mul C).mono'
        (he.continuous.aestronglyMeasurable.mul
          (continuous_wignerTau (1 / 2) a b).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      calc ‖e z‖ * ‖wignerTau (1 / 2) a b z‖
          ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) a b z‖ := by gcongr; exact he_bd z
        _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) a b z‖) := by ring
    exact (hmk _ _).add (hmk _ _)
  have hint3 : Integrable (fun z ↦ fderiv ℝ e z vj * wignerTau (1 / 2) u v z) volume := by
    refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v M).const_mul C).mono'
      (((he.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable.mul
        (continuous_wignerTau (1 / 2) u v).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    calc ‖fderiv ℝ e z vj‖ * ‖wignerTau (1 / 2) u v z‖
        ≤ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u v z‖ := by gcongr; exact he'_bd z
      _ = C * ((1 + ‖z‖) ^ M * ‖wignerTau (1 / 2) u v z‖) := by ring
  rw [hsplit, integral_sub hint1 (hint2.const_mul _), integral_const_mul,
    integral_mul_lineDeriv_wignerHalf j he he_bd he'_bd u v]
  have hrhs : (fun z ↦ ((phaseSnd z j : ℂ) * e z +
        (4 * (π : ℂ) * Complex.I)⁻¹ * fderiv ℝ e z vj) * wignerTau (1 / 2) u v z) =
      fun z ↦ ((phaseSnd z j : ℂ) * e z) * wignerTau (1 / 2) u v z +
        (4 * (π : ℂ) * Complex.I)⁻¹ * (fderiv ℝ e z vj * wignerTau (1 / 2) u v z) := by
    funext z; ring
  rw [hrhs, integral_add hint1 (hint3.const_mul _), integral_const_mul]; ring

/-- Exact bilateral action of `schwartzCoordDiff` inside `quadTau (1/2)`:
`quadTau (1/2) e (D_j u) (D_j v) = quadTau (1/2) (ζ_j² e + (16π²)⁻¹ ∂_{x_j}² e) u v`. -/
public theorem quadHalf_schwartzCoordDiff_both {n : ℕ} (j : Fin n)
    {e : CoordinateSpace (n + n) → ℂ} {C : ℝ} {M : ℕ}
    (he : ContDiff ℝ 2 e)
    (he_bd : ∀ z, ‖e z‖ ≤ C * (1 + ‖z‖) ^ M)
    (he'_bd : ∀ z, ‖fderiv ℝ e z
      (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ))‖ ≤
        C * (1 + ‖z‖) ^ M)
    (he''_bd : ∀ z, ‖fderiv ℝ (fun w ↦ fderiv ℝ e w
      (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ))) z
      (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ))‖ ≤
        C * (1 + ‖z‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) e (schwartzCoordDiff j u) (schwartzCoordDiff j v) =
      quadTau (1 / 2)
        (fun z ↦ ((phaseSnd z j : ℂ) ^ 2) * e z +
          ((16 * π ^ 2 : ℝ) : ℂ)⁻¹ *
            fderiv ℝ (fun w ↦ fderiv ℝ e w
              (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ))) z
              (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)))
        u v := by
  let vj : CoordinateSpace (n + n) :=
    EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)
  have hC0 : 0 ≤ C := nonneg_of_poly_bound he_bd
  rw [quadHalf_schwartzCoordDiff_left j (he.of_le (by norm_num)) he_bd he'_bd u
    (schwartzCoordDiff j v)]
  let g : CoordinateSpace (n + n) → ℂ := fun z ↦
    (phaseSnd z j : ℂ) * e z - ((4 * (π : ℂ) * Complex.I)⁻¹) * fderiv ℝ e z vj
  let Lζ : CoordinateSpace (n + n) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp
      ((EuclideanSpace.proj j).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (phaseJoin n).symm.toContinuousLinearMap))
  have hLζ : ∀ z, Lζ z = (phaseSnd z j : ℂ) := fun z ↦ by
    have hsnd : ((phaseJoin n).symm z).2 = phaseSnd z := by
      rw [← phaseSnd_phaseJoin ((phaseJoin n).symm z),
        ContinuousLinearEquiv.apply_symm_apply]
    simp [Lζ, hsnd]
  have hLζ_vj : Lζ vj = 0 := by
    have : phaseSnd vj = 0 := by
      ext i
      rw [phaseSnd_apply]
      change (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)).ofLp
        (Fin.natAdd n i) = 0
      rw [EuclideanSpace.single, PiLp.ofLp_single]
      refine Pi.single_eq_of_ne ?_ _
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      have hj := j.isLt
      omega
    simp [hLζ, this]
  have he'cd : ContDiff ℝ 1 (fun w ↦ fderiv ℝ e w vj) :=
    (he.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hg_eq : g = fun z ↦ Lζ z * e z - ((4 * (π : ℂ) * Complex.I)⁻¹) * fderiv ℝ e z vj := by
    funext z; simp [g, hLζ]
  have hg_cd : ContDiff ℝ 1 g := by
    rw [hg_eq]
    exact (Lζ.contDiff.mul (he.of_le (by norm_num))).sub (contDiff_const.mul he'cd)
  have hg_fderiv : ∀ z, fderiv ℝ g z vj =
      (phaseSnd z j : ℂ) * fderiv ℝ e z vj -
        ((4 * (π : ℂ) * Complex.I)⁻¹) * fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z vj := fun z ↦ by
    have h1 : HasFDerivAt (fun w ↦ Lζ w * e w)
        (Lζ z • fderiv ℝ e z + e z • Lζ) z := by
      exact Lζ.hasFDerivAt.mul ((he.differentiable (by norm_num) z).hasFDerivAt)
    have h2 : HasFDerivAt (fun w ↦ ((4 * (π : ℂ) * Complex.I)⁻¹) * fderiv ℝ e w vj)
        (((4 * (π : ℂ) * Complex.I)⁻¹) • fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z) z :=
      (he'cd.differentiable one_ne_zero z).hasFDerivAt.const_mul _
    have h3 : HasFDerivAt g
        ((Lζ z • fderiv ℝ e z + e z • Lζ) -
          ((4 * (π : ℂ) * Complex.I)⁻¹) • fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z) z := by
      rw [hg_eq]
      exact h1.sub h2
    rw [h3.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hLζ_vj, hLζ, mul_zero, add_zero]
  have hinv_norm : ‖(4 * (π : ℂ) * Complex.I)⁻¹‖ = (4 * π)⁻¹ := by
    rw [norm_inv, show (4 : ℂ) * π * Complex.I = ((4 * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hg_bd : ∀ z, ‖g z‖ ≤ (C * (1 + (4 * π)⁻¹)) * (1 + ‖z‖) ^ (M + 1) := fun z ↦ by
    have hζ : ‖phaseSnd z j‖ ≤ 1 + ‖z‖ := by
      have h1 : ‖phaseSnd z j‖ ≤ ‖phaseSnd z‖ := PiLp.norm_apply_le (phaseSnd z) j
      linarith [norm_phaseSnd_le z]
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖g z‖
        ≤ ‖(phaseSnd z j : ℂ) * e z‖ + ‖(4 * (π : ℂ) * Complex.I)⁻¹ * fderiv ℝ e z vj‖ :=
          norm_sub_le _ _
      _ = ‖phaseSnd z j‖ * ‖e z‖ + (4 * π)⁻¹ * ‖fderiv ℝ e z vj‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, hinv_norm]
      _ ≤ (1 + ‖z‖) * (C * (1 + ‖z‖) ^ M) + (4 * π)⁻¹ * (C * (1 + ‖z‖) ^ M) := by
          gcongr
          · exact he_bd z
          · exact he'_bd z
      _ ≤ (1 + ‖z‖) * (C * (1 + ‖z‖) ^ M) +
            (4 * π)⁻¹ * (C * ((1 + ‖z‖) * (1 + ‖z‖) ^ M)) := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) h1z
      _ = (C * (1 + (4 * π)⁻¹)) * (1 + ‖z‖) ^ (M + 1) := by rw [pow_succ]; ring
  have hg'_bd : ∀ z, ‖fderiv ℝ g z vj‖ ≤ (C * (1 + (4 * π)⁻¹)) * (1 + ‖z‖) ^ (M + 1) := fun z ↦ by
    rw [hg_fderiv z]
    have hζ : ‖phaseSnd z j‖ ≤ 1 + ‖z‖ := by
      have h1 : ‖phaseSnd z j‖ ≤ ‖phaseSnd z‖ := PiLp.norm_apply_le (phaseSnd z) j
      linarith [norm_phaseSnd_le z]
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖(phaseSnd z j : ℂ) * fderiv ℝ e z vj -
            (4 * (π : ℂ) * Complex.I)⁻¹ * fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z vj‖
        ≤ ‖(phaseSnd z j : ℂ) * fderiv ℝ e z vj‖ +
            ‖(4 * (π : ℂ) * Complex.I)⁻¹ * fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z vj‖ :=
          norm_sub_le _ _
      _ = ‖phaseSnd z j‖ * ‖fderiv ℝ e z vj‖ +
            (4 * π)⁻¹ * ‖fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z vj‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, hinv_norm]
      _ ≤ (1 + ‖z‖) * (C * (1 + ‖z‖) ^ M) + (4 * π)⁻¹ * (C * (1 + ‖z‖) ^ M) := by
          gcongr
          · exact he'_bd z
          · exact he''_bd z
      _ ≤ (1 + ‖z‖) * (C * (1 + ‖z‖) ^ M) +
            (4 * π)⁻¹ * (C * ((1 + ‖z‖) * (1 + ‖z‖) ^ M)) := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) h1z
      _ = (C * (1 + (4 * π)⁻¹)) * (1 + ‖z‖) ^ (M + 1) := by rw [pow_succ]; ring
  change quadTau (1 / 2) g u (schwartzCoordDiff j v) = _
  rw [quadHalf_schwartzCoordDiff_right j hg_cd hg_bd hg'_bd u v]
  congr 1
  funext z
  dsimp only [g]
  rw [hg_fderiv z]
  have hsq : -((4 * (π : ℂ) * Complex.I)⁻¹ * (4 * (π : ℂ) * Complex.I)⁻¹) =
      ((16 * π ^ 2 : ℝ) : ℂ)⁻¹ := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp [hpi, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  calc (phaseSnd z j : ℂ) * ((phaseSnd z j : ℂ) * e z -
          (4 * (π : ℂ) * Complex.I)⁻¹ * fderiv ℝ e z vj) +
        (4 * (π : ℂ) * Complex.I)⁻¹ * ((phaseSnd z j : ℂ) * fderiv ℝ e z vj -
          (4 * (π : ℂ) * Complex.I)⁻¹ * fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z vj)
      = ((phaseSnd z j : ℂ) ^ 2) * e z +
          (-((4 * (π : ℂ) * Complex.I)⁻¹ * (4 * (π : ℂ) * Complex.I)⁻¹)) *
            fderiv ℝ (fun w ↦ fderiv ℝ e w vj) z vj := by ring
    _ = _ := by rw [hsq]

end CoordDiffIdentities

section FourierMultiplierWigner

/-- Frequency-side formula for the Weyl Wigner distribution:
`W_{1/2}(u, v)(x, ζ) = ∫ t, 𝐞 ⟪t, x⟫ * (𝓕 u (ζ + (1/2) t) * conj (𝓕 v (ζ - (1/2) t)))`. -/
public theorem wignerHalf_eq_fourier_integral {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) u v z =
      ∫ t : CoordinateSpace n, (𝐞 (⟪t, phaseFst z⟫) : ℂ) *
        (𝓕 u (phaseSnd z + (1 / 2 : ℝ) • t) *
          starRingEnd ℂ (𝓕 v (phaseSnd z - (1 / 2 : ℝ) • t))) := by
  have hJ : sympJ n (-(sympJ n z)) = z := by
    rw [map_neg, sympJ_sympJ, neg_neg]
  have h1 := wignerHalf_fourier u v (-(sympJ n z))
  rw [hJ] at h1
  rw [← h1, wignerTau_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [phaseFst_neg, phaseSnd_neg, phaseFst_sympJ, phaseSnd_sympJ, neg_neg, inner_neg_right,
    neg_neg]
  norm_num

/-- The spatial Wigner kernel `W_{1/2}(𝓕⁻ φ, 𝓕⁻ φ)(w, ζ)` associated with a Schwartz Fourier
multiplier `φ`. -/
public def freqWignerKernel {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (w ζ : CoordinateSpace n) : ℂ :=
  wignerTau (1 / 2) (𝓕⁻ φ) (𝓕⁻ φ) (phaseJoin n (w, ζ))

/-- Frequency-side integral formula for `freqWignerKernel φ`. -/
public theorem freqWignerKernel_eq_fourier {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (w ζ : CoordinateSpace n) :
    freqWignerKernel φ w ζ =
      ∫ t : CoordinateSpace n, (𝐞 (⟪t, w⟫) : ℂ) *
        (φ (ζ + (1 / 2 : ℝ) • t) * starRingEnd ℂ (φ (ζ - (1 / 2 : ℝ) • t))) := by
  rw [freqWignerKernel, wignerHalf_eq_fourier_integral]
  simp only [phaseFst_phaseJoin, phaseSnd_phaseJoin, FourierTransform.fourier_fourierInv_eq]

/-- Total spatial integral of `freqWignerKernel φ w ζ` equals `|φ ζ|²`. -/
@[simp] public theorem integral_freqWignerKernel {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (ζ : CoordinateSpace n) :
    ∫ w : CoordinateSpace n, freqWignerKernel φ w ζ = φ ζ * starRingEnd ℂ (φ ζ) := by
  let φ₁ : 𝓢(CoordinateSpace n, ℂ) :=
    SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun t : CoordinateSpace n ↦ ζ + (1 / 2 : ℝ) • t)
      (by fun_prop)
      (AntilipschitzWith.of_le_mul_dist (K := 2) fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm,
          show (ζ + (1 / 2 : ℝ) • a) - (ζ + (1 / 2 : ℝ) • b) = (1 / 2 : ℝ) • (a - b) by module,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        push_cast; linarith) φ
  let φ₂ : 𝓢(CoordinateSpace n, ℂ) :=
    SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun t : CoordinateSpace n ↦ ζ - (1 / 2 : ℝ) • t)
      (by fun_prop)
      (AntilipschitzWith.of_le_mul_dist (K := 2) fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm,
          show (ζ - (1 / 2 : ℝ) • a) - (ζ - (1 / 2 : ℝ) • b) = -(1 / 2 : ℝ) • (a - b) by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        push_cast; linarith) (schwartzConj φ)
  let G : 𝓢(CoordinateSpace n, ℂ) := SchwartzMap.smulLeftCLM ℂ (φ₁ : _ → ℂ) φ₂
  have hG_app : ∀ t, G t = φ (ζ + (1 / 2 : ℝ) • t) * starRingEnd ℂ (φ (ζ - (1 / 2 : ℝ) • t)) :=
    fun t ↦ by
      change (SchwartzMap.smulLeftCLM ℂ (φ₁ : _ → ℂ) φ₂) t = _
      rw [SchwartzMap.smulLeftCLM_apply_apply φ₁.hasTemperateGrowth]
      simp only [smul_eq_mul, φ₁, φ₂, SchwartzMap.compCLMOfAntilipschitz_apply, Function.comp_apply,
        schwartzConj_apply]
  have hker : ∀ w, freqWignerKernel φ w ζ = (𝓕⁻ G) w := fun w ↦ by
    rw [freqWignerKernel_eq_fourier, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, hG_app]
  simp_rw [hker]
  have h0 : (𝓕 (𝓕⁻ G)) 0 = G 0 := by rw [FourierTransform.fourier_fourierInv_eq]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h0
  simpa [hG_app] using h0

/-- For real-valued `φ`, `freqWignerKernel φ w ζ` is even in `w`. -/
public theorem freqWignerKernel_neg_left {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (hreal : ∀ ξ, starRingEnd ℂ (φ ξ) = φ ξ) (w ζ : CoordinateSpace n) :
    freqWignerKernel φ (-w) ζ = freqWignerKernel φ w ζ := by
  rw [freqWignerKernel_eq_fourier, freqWignerKernel_eq_fourier, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [inner_neg_left, inner_neg_right, neg_neg, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add,
    hreal, hreal]
  ring

/-- If `φ` vanishes outside the closed ball of radius `R`, then `freqWignerKernel φ w ζ = 0`
whenever `R < ‖ζ‖`. -/
public theorem freqWignerKernel_eq_zero_of_lt_norm {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ)) {R : ℝ}
    (hsupp : ∀ ξ, R < ‖ξ‖ → φ ξ = 0) (w ζ : CoordinateSpace n) (hζ : R < ‖ζ‖) :
    freqWignerKernel φ w ζ = 0 := by
  rw [freqWignerKernel_eq_fourier]
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have htri : 2 * ‖ζ‖ ≤ ‖ζ + (1 / 2 : ℝ) • t‖ + ‖ζ - (1 / 2 : ℝ) • t‖ := by
    have h2 : (2 : ℝ) • ζ = (ζ + (1 / 2 : ℝ) • t) + (ζ - (1 / 2 : ℝ) • t) := by module
    calc 2 * ‖ζ‖ = ‖(2 : ℝ) • ζ‖ := by rw [norm_smul, Real.norm_of_nonneg two_pos.le]
      _ ≤ ‖ζ + (1 / 2 : ℝ) • t‖ + ‖ζ - (1 / 2 : ℝ) • t‖ := by rw [h2]; exact norm_add_le _ _
  by_cases h1 : R < ‖ζ + (1 / 2 : ℝ) • t‖
  · rw [hsupp _ h1, zero_mul, mul_zero]; rfl
  · have h2 : R < ‖ζ - (1 / 2 : ℝ) • t‖ := by linarith
    rw [hsupp _ h2, map_zero, mul_zero, mul_zero]; rfl

/-- Exact dilation covariance of `freqWignerKernel`: if `φ_s(ξ) = φ(s⁻¹ • ξ)` with `s > 0`, then
`freqWignerKernel φ_s w ζ = s^n • freqWignerKernel φ (s • w) (s⁻¹ • ζ)`. -/
public theorem freqWignerKernel_dilate {n : ℕ} (φ φ_s : 𝓢(CoordinateSpace n, ℂ)) {s : ℝ}
    (hs : 0 < s)
    (hφ : ∀ ξ, φ_s ξ = φ (s⁻¹ • ξ)) (w ζ : CoordinateSpace n) :
    freqWignerKernel φ_s w ζ = (s ^ n : ℝ) • freqWignerKernel φ (s • w) (s⁻¹ • ζ) := by
  rw [freqWignerKernel_eq_fourier, freqWignerKernel_eq_fourier]
  have hjac := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace n)))
    (fun t : CoordinateSpace n ↦ (𝐞 (⟪t, w⟫) : ℂ) *
      (φ (s⁻¹ • (ζ + (1 / 2 : ℝ) • t)) * starRingEnd ℂ (φ (s⁻¹ • (ζ - (1 / 2 : ℝ) • t))))) s
  have hfin : Module.finrank ℝ (CoordinateSpace n) = n := finrank_euclideanSpace_fin
  rw [hfin, abs_inv, abs_of_pos (pow_pos hs n)] at hjac
  have hlhs : ∫ t : CoordinateSpace n, (𝐞 (⟪t, w⟫) : ℂ) *
      (φ_s (ζ + (1 / 2 : ℝ) • t) * starRingEnd ℂ (φ_s (ζ - (1 / 2 : ℝ) • t))) =
      ∫ t : CoordinateSpace n, (𝐞 (⟪t, w⟫) : ℂ) *
        (φ (s⁻¹ • (ζ + (1 / 2 : ℝ) • t)) * starRingEnd ℂ (φ (s⁻¹ • (ζ - (1 / 2 : ℝ) • t)))) :=
    integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hφ, hφ])
  rw [hlhs]
  have hmul := congrArg (fun c : ℂ ↦ (s ^ n : ℝ) • c) hjac
  rw [smul_smul, mul_inv_cancel₀ (pow_pos hs n).ne', one_smul] at hmul
  rw [← hmul]
  congr 1
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have h1 : ⟪s • u, w⟫ = ⟪u, s • w⟫ := by
    rw [inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
  have h2 : s⁻¹ • (ζ + (1 / 2 : ℝ) • (s • u)) = s⁻¹ • ζ + (1 / 2 : ℝ) • u := by
    rw [smul_add, smul_smul, smul_smul, show s⁻¹ * (1 / 2) * s = 1 / 2 by field_simp [hs.ne']]
  have h3 : s⁻¹ • (ζ - (1 / 2 : ℝ) • (s • u)) = s⁻¹ • ζ - (1 / 2 : ℝ) • u := by
    rw [smul_sub, smul_smul, smul_smul, show s⁻¹ * (1 / 2) * s = 1 / 2 by field_simp [hs.ne']]
  rw [h1, h2, h3]

/-- Spatial convolution formula for the Wigner distribution of a Fourier multiplier:
`W_{1/2}(M_φ u, M_φ v)(x, ζ) = ∫ w, freqWignerKernel φ w ζ * W_{1/2}(u, v)(x - w, ζ)`. -/
public theorem wignerHalf_fourierMultiplier {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2)
        (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) u)
        (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) v) z =
      ∫ w : CoordinateSpace n,
        freqWignerKernel φ w (phaseSnd z) *
          wignerTau (1 / 2) u v (phaseJoin n (phaseFst z - w, phaseSnd z)) := by
  let x := phaseFst z
  let ζ := phaseSnd z
  let K : 𝓢(CoordinateSpace n, ℂ) := 𝓕⁻ φ
  -- Express `M_φ f` as spatial convolution `K * f` via Fourier inversion.
  have hM_conv : ∀ (f : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) f y =
        ∫ r : CoordinateSpace n, K r * f (y - r) := fun f y ↦ by
    -- Compute directly by Fourier inversion of `φ • 𝓕 f`
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    have hRHS : ∫ r : CoordinateSpace n, K r * f (y - r) =
        ∫ ξ : CoordinateSpace n, (𝐞 (⟪y, ξ⟫) : ℂ) * (φ ξ * 𝓕 f ξ) := by
      let fy : 𝓢(CoordinateSpace n, ℂ) :=
        SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun r : CoordinateSpace n ↦ y - r) (by fun_prop)
          (Isometry.of_dist_eq fun a b ↦ by
            rw [dist_eq_norm, dist_eq_norm, show (y - a) - (y - b) = -(a - b) by module,
              norm_neg]).antilipschitzWith f
      have hfy_F : ∀ ξ, 𝓕 fy ξ = (𝐞 (-⟪y, ξ⟫) : ℂ) * 𝓕 f (-ξ) := fun ξ ↦ by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
          ← integral_const_mul]
        simp_rw [Circle.smul_def, smul_eq_mul]
        have hsh := integral_sub_left_eq_self
          (fun w : CoordinateSpace n ↦ (𝐞 (-⟪y, ξ⟫) : ℂ) * ((𝐞 (-⟪w, -ξ⟫) : ℂ) * f w)) volume y
        rw [← hsh]
        refine integral_congr_ae (.of_forall fun r ↦ ?_)
        dsimp only
        change (𝐞 (-⟪r, ξ⟫) : ℂ) * f (y - r) = _
        rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_right, neg_neg,
          inner_sub_left]
        ring_nf
      have hc := SchwartzMap.fourier_smulLeftCLM_apply K fy 0
      rw [SchwartzMap.fourier_coe, Real.fourier_eq] at hc
      have hleft : ∫ r : CoordinateSpace n, K r * f (y - r) =
          ∫ r : CoordinateSpace n, 𝐞 (-⟪r, (0 : CoordinateSpace n)⟫) •
            (SchwartzMap.smulLeftCLM ℂ (K : _ → ℂ) fy) r := by
        refine integral_congr_ae (.of_forall fun r ↦ ?_)
        dsimp only
        rw [SchwartzMap.smulLeftCLM_apply_apply K.hasTemperateGrowth, inner_zero_right, neg_zero,
          AddChar.map_zero_eq_one, one_smul, smul_eq_mul]
        rfl
      rw [hleft, hc]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_eq_mul, show 𝓕 K ξ = φ ξ by simp [K], zero_sub, hfy_F, inner_neg_right, neg_neg,
        neg_neg]
      ring
    rw [hRHS]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, Circle.smul_def, smul_eq_mul,
      smul_eq_mul, real_inner_comm]
  rw [wignerTau_def]
  have h1 : (fun t : CoordinateSpace n ↦ (𝐞 (-⟪t, ζ⟫) : ℂ) *
      (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) u (x + (1 / 2 : ℝ) • t) *
        starRingEnd ℂ (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) v
          (x - (1 - 1 / 2 : ℝ) • t)))) =
      fun t ↦ ∫ r₁ : CoordinateSpace n, ∫ r₂ : CoordinateSpace n,
        (𝐞 (-⟪t, ζ⟫) : ℂ) *
          (K r₁ * u (x + (1 / 2 : ℝ) • t - r₁)) *
          (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t - r₂))) := by
    funext t
    rw [hM_conv u, hM_conv v, ← integral_conj, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r₁ ↦ ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r₂ ↦ ?_)
    dsimp only
    rw [map_mul]; norm_num; ring
  change ∫ t, (𝐞 (-⟪t, ζ⟫) : ℂ) *
      (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) u (x + (1 / 2 : ℝ) • t) *
        starRingEnd ℂ (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) v
          (x - (1 - 1 / 2 : ℝ) • t))) = _
  rw [h1]
  -- Fubini on `(t, r₁, r₂)`: bounded by `Cu * ‖K r₁‖ * ‖K r₂‖ * ‖v (x - (1/2) t - r₂)‖`.
  obtain ⟨Cu, hCu0, hCu⟩ := exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le u 0 0
  have hu_le : ∀ y, ‖u y‖ ≤ Cu := fun y ↦ by simpa [norm_iteratedFDeriv_zero] using hCu y
  obtain ⟨Cv, hCv0, hCv⟩ := exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le v 0 0
  have hv_le : ∀ y, ‖v y‖ ≤ Cv := fun y ↦ by simpa [norm_iteratedFDeriv_zero] using hCv y
  have hK0 : Integrable (fun y : CoordinateSpace n ↦ ‖K y‖) volume := K.integrable.norm
  have hdom_tr₂ : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ‖K q.2‖ * ‖v (x - (1 / 2 : ℝ) • q.1 - q.2)‖) (volume.prod volume) := by
    have hv_sc : Integrable (fun t : CoordinateSpace n ↦ ‖v (x - (1 / 2 : ℝ) • t)‖) volume := by
      have hv0 : Integrable (fun y : CoordinateSpace n ↦ ‖v y‖) volume := v.integrable.norm
      have h0 := (hv0.comp_add_left x).comp_smul (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
      exact h0.congr (.of_forall fun t ↦ by
        dsimp only; rw [show x + (-(1 / 2 : ℝ)) • t = x - (1 / 2 : ℝ) • t by module])
    have hsh := measurePreserving_prod_add_left (E := CoordinateSpace n) (F := CoordinateSpace n)
      (g := fun r₂ : CoordinateSpace n ↦ (2 : ℝ) • r₂) (by fun_prop)
    have hbase := hv_sc.mul_prod hK0
    have hshift := hsh.integrable_comp_of_integrable hbase
    refine hshift.congr (.of_forall fun ⟨t, r₂⟩ ↦ ?_)
    simp only [Function.comp_apply]
    rw [show x - (1 / 2 : ℝ) • (t + (2 : ℝ) • r₂) = x - (1 / 2 : ℝ) • t - r₂ by module, mul_comm]
  have hFub1 : Integrable (Function.uncurry fun t r₁ : CoordinateSpace n ↦
      ∫ r₂ : CoordinateSpace n,
        (𝐞 (-⟪t, ζ⟫) : ℂ) * (K r₁ * u (x + (1 / 2 : ℝ) • t - r₁)) *
          (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t - r₂))))
      (volume.prod volume) := by
    have hdom_t : Integrable (fun t : CoordinateSpace n ↦
        ∫ r₂ : CoordinateSpace n, ‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖) volume :=
      hdom_tr₂.integral_prod_left
    have hdom_all := (hdom_t.mul_prod hK0).const_mul Cu
    refine hdom_all.mono' ?_ (.of_forall fun ⟨t, r₁⟩ ↦ ?_)
    · have hc : Continuous fun p : (CoordinateSpace n × CoordinateSpace n) ×
          CoordinateSpace n ↦
          (𝐞 (-⟪p.1.1, ζ⟫) : ℂ) * (K p.1.2 * u (x + (1 / 2 : ℝ) • p.1.1 - p.1.2)) *
            (starRingEnd ℂ (K p.2) *
              starRingEnd ℂ (v (x - (1 / 2 : ℝ) • p.1.1 - p.2))) := by fun_prop
      exact hc.aestronglyMeasurable.integral_prod_right'
    · dsimp only [Function.uncurry]
      calc ‖∫ r₂, (𝐞 (-⟪t, ζ⟫) : ℂ) * (K r₁ * u (x + (1 / 2 : ℝ) • t - r₁)) *
              (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t - r₂)))‖
          ≤ ∫ r₂, ‖(𝐞 (-⟪t, ζ⟫) : ℂ) * (K r₁ * u (x + (1 / 2 : ℝ) • t - r₁)) *
              (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t - r₂)))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r₂, (Cu * ‖K r₁‖) * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖) := by
            have hdom_r₂ : Integrable
                (fun r₂ : CoordinateSpace n ↦
                  (Cu * ‖K r₁‖) * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖)) volume := by
              refine (hK0.const_mul (Cu * ‖K r₁‖ * Cv)).mono'
                (by fun_prop) (.of_forall fun r₂ ↦ ?_)
              rw [Real.norm_of_nonneg (by positivity)]
              calc (Cu * ‖K r₁‖) * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖)
                  ≤ (Cu * ‖K r₁‖) * (‖K r₂‖ * Cv) := by gcongr; exact hv_le _
                _ = Cu * ‖K r₁‖ * Cv * ‖K r₂‖ := by ring
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_r₂
              (.of_forall fun r₂ ↦ ?_)
            dsimp only
            simp only [norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]
            calc ‖K r₁‖ * ‖u (x + (1 / 2 : ℝ) • t - r₁)‖ *
                  (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖)
                ≤ ‖K r₁‖ * Cu * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖) := by
                  gcongr; exact hu_le _
              _ = Cu * ‖K r₁‖ * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖) := by ring
        _ = Cu * ((∫ r₂, ‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖) * ‖K r₁‖) := by
            rw [integral_const_mul]; ring
  rw [integral_integral_swap hFub1]
  have hFub2 : ∀ r₁ : CoordinateSpace n, Integrable (Function.uncurry fun t r₂ : CoordinateSpace n ↦
      (𝐞 (-⟪t, ζ⟫) : ℂ) * (K r₁ * u (x + (1 / 2 : ℝ) • t - r₁)) *
        (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t - r₂))))
      (volume.prod volume) := fun r₁ ↦ by
    refine (hdom_tr₂.const_mul (Cu * ‖K r₁‖)).mono' (by fun_prop) (.of_forall fun ⟨t, r₂⟩ ↦ ?_)
    simp only [Function.uncurry, norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]
    calc ‖K r₁‖ * ‖u (x + (1 / 2 : ℝ) • t - r₁)‖ * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖)
        ≤ ‖K r₁‖ * Cu * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖) := by gcongr; exact hu_le _
      _ = Cu * ‖K r₁‖ * (‖K r₂‖ * ‖v (x - (1 / 2 : ℝ) • t - r₂)‖) := by ring
  have hswap2 : ∀ r₁ : CoordinateSpace n,
      (∫ t : CoordinateSpace n, ∫ r₂ : CoordinateSpace n,
        (𝐞 (-⟪t, ζ⟫) : ℂ) * (K r₁ * u (x + (1 / 2 : ℝ) • t - r₁)) *
          (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t - r₂)))) =
      ∫ r₂ : CoordinateSpace n,
        (𝐞 (-⟪r₁ - r₂, ζ⟫) : ℂ) * (K r₁ * starRingEnd ℂ (K r₂)) *
          wignerTau (1 / 2) u v (phaseJoin n (x - (1 / 2 : ℝ) • (r₁ + r₂), ζ)) := fun r₁ ↦ by
    rw [integral_integral_swap (hFub2 r₁)]
    refine integral_congr_ae (.of_forall fun r₂ ↦ ?_)
    dsimp only
    rw [wignerTau_def, ← integral_const_mul]
    have hsh := integral_add_right_eq_self (μ := (volume : Measure (CoordinateSpace n)))
      (fun s : CoordinateSpace n ↦
        (𝐞 (-⟪s + (r₁ - r₂), ζ⟫) : ℂ) *
          (K r₁ * u (x + (1 / 2 : ℝ) • (s + (r₁ - r₂)) - r₁)) *
          (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • (s + (r₁ - r₂)) - r₂))))
      (-(r₁ - r₂))
    have hsimp : (fun t : CoordinateSpace n ↦
        (𝐞 (-⟪t, ζ⟫) : ℂ) * (K r₁ * u (x + (1 / 2 : ℝ) • t - r₁)) *
          (starRingEnd ℂ (K r₂) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t - r₂)))) =
        fun t ↦ (𝐞 (-⟪(t + -(r₁ - r₂)) + (r₁ - r₂), ζ⟫) : ℂ) *
          (K r₁ * u (x + (1 / 2 : ℝ) • ((t + -(r₁ - r₂)) + (r₁ - r₂)) - r₁)) *
          (starRingEnd ℂ (K r₂) *
            starRingEnd ℂ (v (x - (1 / 2 : ℝ) • ((t + -(r₁ - r₂)) + (r₁ - r₂)) - r₂))) := by
      funext t; simp only [neg_add_cancel_right]
    rw [hsimp, hsh]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    simp only [phaseFst_phaseJoin, phaseSnd_phaseJoin]
    have ha1 : x + (1 / 2 : ℝ) • (s + (r₁ - r₂)) - r₁ =
        x - (1 / 2 : ℝ) • (r₁ + r₂) + (1 / 2 : ℝ) • s := by module
    have ha2 : x - (1 / 2 : ℝ) • (s + (r₁ - r₂)) - r₂ =
        x - (1 / 2 : ℝ) • (r₁ + r₂) - (1 - 1 / 2 : ℝ) • s := by module
    have hph : (𝐞 (-⟪s + (r₁ - r₂), ζ⟫) : ℂ) =
        (𝐞 (-⟪r₁ - r₂, ζ⟫) : ℂ) * (𝐞 (-⟪s, ζ⟫) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]
      congr 2; ring
    rw [ha1, ha2, hph]; ring
  simp_rw [hswap2]
  -- Change variables `(r₁, r₂) ↦ (w, s)` with `r₁ = w + (1/2) s`, `r₂ = w - (1/2) s` (Jacobian 1).
  have hshift_r : ∫ r₁ : CoordinateSpace n, ∫ r₂ : CoordinateSpace n,
      (𝐞 (-⟪r₁ - r₂, ζ⟫) : ℂ) * (K r₁ * starRingEnd ℂ (K r₂)) *
        wignerTau (1 / 2) u v (phaseJoin n (x - (1 / 2 : ℝ) • (r₁ + r₂), ζ)) =
      ∫ w : CoordinateSpace n, ∫ s : CoordinateSpace n,
        (𝐞 (-⟪s, ζ⟫) : ℂ) * (K (w + (1 / 2 : ℝ) • s) * starRingEnd ℂ (K (w - (1 / 2 : ℝ) • s))) *
          wignerTau (1 / 2) u v (phaseJoin n (x - w, ζ)) := by
    let F : CoordinateSpace n × CoordinateSpace n → ℂ := fun q ↦
      (𝐞 (-⟪q.1 - q.2, ζ⟫) : ℂ) * (K q.1 * starRingEnd ℂ (K q.2)) *
        wignerTau (1 / 2) u v (phaseJoin n (x - (1 / 2 : ℝ) • (q.1 + q.2), ζ))
    obtain ⟨Cw, hCw0, hCw⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le (1 / 2) u v 0
    have hw_le : ∀ p, ‖wignerTau (1 / 2) u v p‖ ≤ Cw := fun p ↦ by
      simpa using hCw p
    have hF_int : Integrable F (volume.prod volume) := by
      refine ((hK0.mul_prod hK0).const_mul Cw).mono'
        (by
          have hc : Continuous F := by
            refine (((by fun_prop : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
              (𝐞 (-⟪q.1 - q.2, ζ⟫) : ℂ) * (K q.1 * starRingEnd ℂ (K q.2))).mul
              ((continuous_wignerTau (1 / 2) u v).comp (by fun_prop))))
          exact hc.aestronglyMeasurable)
        (.of_forall fun ⟨r₁, r₂⟩ ↦ ?_)
      simp only [F, norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]
      calc ‖K r₁‖ * ‖K r₂‖ * ‖wignerTau (1 / 2) u v (phaseJoin n (x - (1 / 2 : ℝ) • (r₁ + r₂), ζ))‖
          ≤ ‖K r₁‖ * ‖K r₂‖ * Cw := by gcongr; exact hw_le _
        _ = Cw * (‖K r₁‖ * ‖K r₂‖) := by ring
    let L : CoordinateSpace n × CoordinateSpace n →L[ℝ] CoordinateSpace n × CoordinateSpace n :=
      { toFun := fun q ↦ (q.1 + (1 / 2 : ℝ) • q.2, q.1 - (1 / 2 : ℝ) • q.2)
        map_add' := fun a b ↦ by
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
        map_smul' := fun r a ↦ by
          apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module
        cont := by fun_prop }
    let Linv : CoordinateSpace n × CoordinateSpace n →L[ℝ] CoordinateSpace n × CoordinateSpace n :=
      { toFun := fun q ↦ ((1 / 2 : ℝ) • (q.1 + q.2), q.1 - q.2)
        map_add' := fun a b ↦ by
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
        map_smul' := fun r a ↦ by
          apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module
        cont := by fun_prop }
    have hL_mp : MeasurePreserving L (volume.prod volume) (volume.prod volume) := by
      let T₁ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
        fun q ↦ (q.1 + (1 / 2 : ℝ) • q.2, q.2)
      let T₂ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
        fun q ↦ (q.1, -q.2 + q.1)
      have hT₁ : MeasurePreserving T₁ (volume.prod volume) (volume.prod volume) :=
        measurePreserving_prod_add_left (E := CoordinateSpace n) (F := CoordinateSpace n)
          (g := fun s : CoordinateSpace n ↦ (1 / 2 : ℝ) • s) (by fun_prop)
      have hT₂ : MeasurePreserving T₂ (volume.prod volume) (volume.prod volume) := by
        have hneg : MeasurePreserving (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, -q.2))
            (volume.prod volume) (volume.prod volume) :=
          (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
        have hsh : MeasurePreserving
            (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, q.2 + q.1))
            (volume.prod volume) (volume.prod volume) := by
          have h1 := measurePreserving_prod_add_left (E := CoordinateSpace n)
            (F := CoordinateSpace n) (g := fun y : CoordinateSpace n ↦ y) continuous_id
          have hsw := Measure.measurePreserving_swap (μ := (volume : Measure (CoordinateSpace n)))
            (ν := (volume : Measure (CoordinateSpace n)))
          exact (hsw.comp h1).comp hsw
        exact hsh.comp hneg
      have hcomp : (L : CoordinateSpace n × CoordinateSpace n → _) = T₂ ∘ T₁ := by
        funext ⟨w, s⟩
        apply Prod.ext
        · change w + (1 / 2 : ℝ) • s = w + (1 / 2 : ℝ) • s; rfl
        · change w - (1 / 2 : ℝ) • s = -s + (w + (1 / 2 : ℝ) • s); module
      rw [hcomp]
      exact hT₂.comp hT₁
    have hL_emb : MeasurableEmbedding L := by
      let e : CoordinateSpace n × CoordinateSpace n ≃ₜ CoordinateSpace n × CoordinateSpace n :=
        { toFun := L
          invFun := Linv
          left_inv := fun ⟨w, s⟩ ↦ by
            apply Prod.ext
            · change (1 / 2 : ℝ) • ((w + (1 / 2 : ℝ) • s) + (w - (1 / 2 : ℝ) • s)) = w; module
            · change (w + (1 / 2 : ℝ) • s) - (w - (1 / 2 : ℝ) • s) = s; module
          right_inv := fun ⟨a, b⟩ ↦ by
            apply Prod.ext
            · change (1 / 2 : ℝ) • (a + b) + (1 / 2 : ℝ) • (a - b) = a; module
            · change (1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (a - b) = b; module
          continuous_toFun := L.continuous
          continuous_invFun := Linv.continuous }
      exact e.measurableEmbedding
    have hFL_int : Integrable (F ∘ L) (volume.prod volume) :=
      hL_mp.integrable_comp_of_integrable hF_int
    rw [← integral_prod F hF_int, ← hL_mp.integral_comp hL_emb F]
    change ∫ q : CoordinateSpace n × CoordinateSpace n, (F ∘ L) q ∂(volume.prod volume) = _
    rw [integral_prod (F ∘ L) hFL_int]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hLapp : L (w, s) = (w + (1 / 2 : ℝ) • s, w - (1 / 2 : ℝ) • s) := rfl
    simp only [Function.comp_apply, F, hLapp]
    have hsub : w + (1 / 2 : ℝ) • s - (w - (1 / 2 : ℝ) • s) = s := by module
    have hsum : (1 / 2 : ℝ) • (w + (1 / 2 : ℝ) • s + (w - (1 / 2 : ℝ) • s)) = w := by module
    rw [hsub, hsum]
  rw [hshift_r]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [integral_mul_const]
  congr 1
  change _ = wignerTau (1 / 2) K K (phaseJoin n (w, ζ))
  rw [wignerTau_def]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  simp only [phaseFst_phaseJoin, phaseSnd_phaseJoin]
  norm_num

/-- Symbol obtained by spatially convolving `a` with `freqWignerKernel φ`:
`fourierConvSymbol φ a (x, ζ) = ∫ w, freqWignerKernel φ w ζ * a (x + w, ζ)`. -/
public def fourierConvSymbol {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (a : CoordinateSpace (n + n) → ℂ) (z : CoordinateSpace (n + n)) : ℂ :=
  ∫ w : CoordinateSpace n,
    freqWignerKernel φ w (phaseSnd z) * a (phaseJoin n (phaseFst z + w, phaseSnd z))

public theorem fourierConvSymbol_apply {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    (a : CoordinateSpace (n + n) → ℂ) (z : CoordinateSpace (n + n)) :
    fourierConvSymbol φ a z =
      ∫ w : CoordinateSpace n,
        freqWignerKernel φ w (phaseSnd z) * a (phaseJoin n (phaseFst z + w, phaseSnd z)) := by
  rfl

/-- Exact Weyl quadratic form identity for a Schwartz Fourier multiplier:
`quadTau (1/2) a (M_φ u) (M_φ v) = quadTau (1/2) (fourierConvSymbol φ a) u v`. -/
public theorem quadHalf_fourierMultiplier_eq {n : ℕ} (φ : 𝓢(CoordinateSpace n, ℂ))
    {a : CoordinateSpace (n + n) → ℂ} {C : ℝ} {M : ℕ}
    (ha_meas : AEStronglyMeasurable a volume)
    (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) a
        (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) u)
        (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) v) =
      quadTau (1 / 2) (fourierConvSymbol φ a) u v := by
  have hC0 : 0 ≤ C := by
    have h0 := ha_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  rw [quadTau_def, quadTau_def]
  have h1 : (fun z : CoordinateSpace (n + n) ↦ a z *
      wignerTau (1 / 2)
        (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) u)
        (SchwartzMap.fourierMultiplierCLM ℂ (φ : _ → ℂ) v) z) =
      fun z ↦ ∫ w : CoordinateSpace n,
        a z * (freqWignerKernel φ w (phaseSnd z) *
          wignerTau (1 / 2) u v (phaseJoin n (phaseFst z - w, phaseSnd z))) := by
    funext z; rw [wignerHalf_fourierMultiplier, ← integral_const_mul]
  rw [h1]
  -- Fubini on `(z, w)` using rapid decay of `W_{1/2}(𝓕⁻ φ, 𝓕⁻ φ)` and `W_{1/2}(u, v)`.
  let q : ℕ := Module.finrank ℝ (CoordinateSpace (n + n)) + 1
  let r : ℕ := Module.finrank ℝ (CoordinateSpace n) + 1
  obtain ⟨Ck, hCk0, hCk⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le (1 / 2) (𝓕⁻ φ) (𝓕⁻ φ)
    (M + r)
  obtain ⟨Cw, hCw0, hCw⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le (1 / 2) u v (M + q)
  have hprod_int : Integrable (Function.uncurry fun (z : CoordinateSpace (n + n))
      (w : CoordinateSpace n) ↦
      a z * (freqWignerKernel φ w (phaseSnd z) *
        wignerTau (1 / 2) u v (phaseJoin n (phaseFst z - w, phaseSnd z))))
      (volume.prod volume) := by
    have hdom_z : Integrable (fun y : CoordinateSpace (n + n) ↦ (1 + ‖y‖) ^ (-(q : ℝ))) volume :=
      integrable_one_add_norm (E := CoordinateSpace (n + n)) (r := (q : ℝ))
        (by exact_mod_cast Nat.lt_succ_self _)
    have hdom_w : Integrable (fun w : CoordinateSpace n ↦ (1 + ‖w‖) ^ (-(r : ℝ))) volume :=
      integrable_one_add_norm (E := CoordinateSpace n) (r := (r : ℝ))
        (by exact_mod_cast Nat.lt_succ_self _)
    have hsh := measurePreserving_prod_add_left (E := CoordinateSpace (n + n))
      (F := CoordinateSpace n)
      (g := fun w : CoordinateSpace n ↦ phaseJoin n (-w, 0)) (by fun_prop)
    have hdom := (hsh.integrable_comp_of_integrable (hdom_z.mul_prod hdom_w)).const_mul
      (C * Ck * Cw)
    refine hdom.mono' ?_ (.of_forall fun ⟨z, w⟩ ↦ ?_)
    · have hcont : Continuous (fun p : CoordinateSpace (n + n) × CoordinateSpace n ↦
          freqWignerKernel φ p.2 (phaseSnd p.1) *
            wignerTau (1 / 2) u v (phaseJoin n (phaseFst p.1 - p.2, phaseSnd p.1))) :=
        ((continuous_wignerTau (1 / 2) (𝓕⁻ φ) (𝓕⁻ φ)).comp (by fun_prop)).mul
          ((continuous_wignerTau (1 / 2) u v).comp (by fun_prop))
      exact ha_meas.comp_fst.mul hcont.aestronglyMeasurable
    · simp only [Function.uncurry, Function.comp_apply, norm_mul]
      set y := phaseJoin n (phaseFst z - w, phaseSnd z)
      have hy_eq : z + phaseJoin n (-w, 0) = y := by
        rw [← phaseJoin_phaseFst_phaseSnd z, ← map_add, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]
      rw [hy_eq]
      have hz_eq : z = y + phaseJoin n (w, 0) := by
        rw [← phaseJoin_phaseFst_phaseSnd z, ← map_add, Prod.mk_add_mk, add_zero, sub_add_cancel]
      have hnorm_w0 : ‖phaseJoin n (w, (0 : CoordinateSpace n))‖ ≤ ‖w‖ := by
        simpa using norm_phaseJoin_le_add w (0 : CoordinateSpace n)
      have hpeet : (1 + ‖z‖) ^ M ≤ (1 + ‖y‖) ^ M * (1 + ‖w‖) ^ M := by
        rw [hz_eq]
        exact (one_add_norm_add_pow_le y _ M).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M)
            (by positivity))
      have hk_bd : ‖freqWignerKernel φ w (phaseSnd z)‖ ≤ Ck * (1 + ‖w‖) ^ (-(M + r : ℝ)) := by
        have h := hCk (phaseJoin n (w, phaseSnd z))
        have hw_le : ‖w‖ ≤ ‖phaseJoin n (w, phaseSnd z)‖ := by
          simpa using norm_phaseFst_le (phaseJoin n (w, phaseSnd z))
        have hpos : 0 < (1 + ‖w‖) ^ ((M : ℝ) + (r : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, ← Nat.cast_add,
          Real.rpow_natCast, mul_comm, freqWignerKernel]
        calc (1 + ‖w‖) ^ (M + r) * ‖wignerTau (1 / 2) (𝓕⁻ φ) (𝓕⁻ φ) (phaseJoin n (w, phaseSnd z))‖
            ≤ (1 + ‖phaseJoin n (w, phaseSnd z)‖) ^ (M + r) *
                ‖wignerTau (1 / 2) (𝓕⁻ φ) (𝓕⁻ φ) (phaseJoin n (w, phaseSnd z))‖ := by gcongr
          _ ≤ Ck := h
      have hw_bd : ‖wignerTau (1 / 2) u v y‖ ≤ Cw * (1 + ‖y‖) ^ (-(M + q : ℝ)) := by
        have h := hCw y
        have hpos : 0 < (1 + ‖y‖) ^ ((M : ℝ) + (q : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, ← Nat.cast_add,
          Real.rpow_natCast, mul_comm]
        exact h
      have hpow_y : (1 + ‖y‖) ^ M * (1 + ‖y‖) ^ (-(M + q : ℝ)) = (1 + ‖y‖) ^ (-(q : ℝ)) := by
        rw [← Real.rpow_natCast (1 + ‖y‖) M, ← Real.rpow_add (by positivity)]; congr 1; ring
      have hpow_w : (1 + ‖w‖) ^ M * (1 + ‖w‖) ^ (-(M + r : ℝ)) = (1 + ‖w‖) ^ (-(r : ℝ)) := by
        rw [← Real.rpow_natCast (1 + ‖w‖) M, ← Real.rpow_add (by positivity)]; congr 1; ring
      calc ‖a z‖ * (‖freqWignerKernel φ w (phaseSnd z)‖ * ‖wignerTau (1 / 2) u v y‖)
          ≤ (C * (1 + ‖z‖) ^ M) *
              ((Ck * (1 + ‖w‖) ^ (-(M + r : ℝ))) * (Cw * (1 + ‖y‖) ^ (-(M + q : ℝ)))) :=
            mul_le_mul (ha_bd z) (mul_le_mul hk_bd hw_bd (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ ≤ (C * ((1 + ‖y‖) ^ M * (1 + ‖w‖) ^ M)) *
              ((Ck * (1 + ‖w‖) ^ (-(M + r : ℝ))) * (Cw * (1 + ‖y‖) ^ (-(M + q : ℝ)))) := by gcongr
        _ = (C * Ck * Cw) * (((1 + ‖y‖) ^ M * (1 + ‖y‖) ^ (-(M + q : ℝ))) *
              ((1 + ‖w‖) ^ M * (1 + ‖w‖) ^ (-(M + r : ℝ)))) := by ring
        _ = (C * Ck * Cw) * ((1 + ‖y‖) ^ (-(q : ℝ)) * (1 + ‖w‖) ^ (-(r : ℝ))) := by
            rw [hpow_y, hpow_w]
  rw [integral_integral_swap hprod_int]
  have hshift_z : ∀ w : CoordinateSpace n,
      (∫ z : CoordinateSpace (n + n),
        a z * (freqWignerKernel φ w (phaseSnd z) *
          wignerTau (1 / 2) u v (phaseJoin n (phaseFst z - w, phaseSnd z)))) =
      ∫ y : CoordinateSpace (n + n),
        (freqWignerKernel φ w (phaseSnd y) * a (phaseJoin n (phaseFst y + w, phaseSnd y))) *
          wignerTau (1 / 2) u v y := fun w ↦ by
    have hsh := integral_add_right_eq_self (μ := (volume : Measure (CoordinateSpace (n + n))))
      (fun y : CoordinateSpace (n + n) ↦
        (freqWignerKernel φ w (phaseSnd y) * a (phaseJoin n (phaseFst y + w, phaseSnd y))) *
          wignerTau (1 / 2) u v y)
      (phaseJoin n (-w, 0))
    rw [← hsh]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    have hp1 : phaseSnd (z + phaseJoin n (-w, 0)) = phaseSnd z := by
      simp [phaseSnd_add]
    have hp3 : z + phaseJoin n (-w, 0) = phaseJoin n (phaseFst z - w, phaseSnd z) := by
      conv_lhs => rw [← phaseJoin_phaseFst_phaseSnd z]
      rw [← map_add, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]
    have hp2 : phaseJoin n (phaseFst (z + phaseJoin n (-w, 0)) + w, phaseSnd z) = z := by
      rw [hp3, phaseFst_phaseJoin, sub_add_cancel, phaseJoin_phaseFst_phaseSnd]
    rw [hp1, hp2, hp3]; ring
  simp_rw [hshift_z]
  have hprod_int2 : Integrable (Function.uncurry fun (w : CoordinateSpace n)
      (y : CoordinateSpace (n + n)) ↦
      (freqWignerKernel φ w (phaseSnd y) * a (phaseJoin n (phaseFst y + w, phaseSnd y))) *
        wignerTau (1 / 2) u v y) (volume.prod volume) := by
    have hsh2 := measurePreserving_prod_add_left (E := CoordinateSpace (n + n))
      (F := CoordinateSpace n)
      (g := fun w : CoordinateSpace n ↦ phaseJoin n (w, 0)) (by fun_prop)
    have h2 := (hsh2.integrable_comp_of_integrable hprod_int).swap
    refine h2.congr (.of_forall fun ⟨w, y⟩ ↦ ?_)
    simp only [Function.uncurry, Function.comp_apply, Prod.swap]
    have hp1 : phaseSnd (y + phaseJoin n (w, 0)) = phaseSnd y := by simp [phaseSnd_add]
    have hp3 : y + phaseJoin n (w, 0) = phaseJoin n (phaseFst y + w, phaseSnd y) := by
      conv_lhs => rw [← phaseJoin_phaseFst_phaseSnd y]
      rw [← map_add, Prod.mk_add_mk, add_zero]
    have hp2 : phaseJoin n (phaseFst (y + phaseJoin n (w, 0)) - w, phaseSnd y) = y := by
      rw [hp3, phaseFst_phaseJoin, add_sub_cancel_right, phaseJoin_phaseFst_phaseSnd]
    rw [hp1, hp2, hp3]; ring
  rw [integral_integral_swap hprod_int2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [fourierConvSymbol_apply, integral_mul_const]

end FourierMultiplierWigner

end PaperLib

end
