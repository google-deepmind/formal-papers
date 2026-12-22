/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.PDE.Regularity.Hessian.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Power
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Interpolation

/-!
# The Whole-Space `H²` Laplacian-Graph Hilbert Space

This file constructs the whole-space Sobolev space `H²(E)` on a finite-dimensional real inner
product space `E` equipped with Lebesgue measure `volume`, endowed with the Laplacian-graph
Hilbert structure

`‖u‖²_{H²} = ‖u‖²_{L²} + ‖Δ u‖²_{L²}`.

Using the whole-space Calderón–Zygmund estimate for the Laplacian together with the gradient
interpolation inequality, this Laplacian-graph norm is equivalent to the iterated weak-derivative
Sobolev norm on `TauCeti.Wkp (volume : Measure E) ⊤ 2 2`. Consequently the carrier
`TauCeti.LaplacianH2Space E` wraps `TauCeti.Wkp (volume : Measure E) ⊤ 2 2`, inherits
completeness via the continuous linear equivalence `TauCeti.LaplacianH2Space.toWkpCLE`, and
carries a genuine real Hilbert space structure (`InnerProductSpace ℝ`, `CompleteSpace`).

For `dim E < 4`, the Sobolev embedding `TauCeti.LaplacianH2Space.toZeroAtInftyCLM` sends every
`u ∈ LaplacianH2Space E` to its unique continuous representative vanishing at infinity in
`C₀(E, ℝ)` (hence bounded in `L^∞`). We also construct the continuous linear embedding
`TauCeti.LaplacianH2Space.toBesselH2CLM` into Mathlib's complex Bessel-potential space
`H^{2}(E, ℂ)`, a smooth-function membership constructor
`TauCeti.LaplacianH2Space.exists_of_contDiff_memLp`, the shifted-Laplacian isomorphism
`TauCeti.LaplacianH2Space.negLaplacianAddConstCLE : LaplacianH2Space E ≃L[ℝ] L²(E)` for `c > 0`,
and the non-vacuity Gaussian witness `TauCeti.LaplacianH2Space.gaussianH2`.

## Main declarations

* `TauCeti.Wkp.laplacianL2`: the weak Laplacian `W^{2,2}(E) →L[ℝ] L²(E)` as the pointwise trace
  of the weak Hessian.
* `TauCeti.Wkp.laplacianL2_ae`, `TauCeti.Wkp.integral_laplacian_smul_value_eq_laplacianL2`,
  `TauCeti.Wkp.integral_schwartz_laplacian_mul_value_eq`, `TauCeti.Wkp.laplacianL2_of_contDiff`:
  distributional and classical identifications of `Wkp.laplacianL2`.
* `TauCeti.Wkp.exists_norm_le_mul_sqrt_value_sq_add_laplacianL2_sq`: Calderón–Zygmund and
  interpolation equivalence of the `W^{2,2}(E)` norm with the Laplacian-graph norm.
* `TauCeti.LaplacianH2Space`: the Hilbert space `H²(E)` with the Laplacian-graph inner product.
* `TauCeti.LaplacianH2Space.toWkpCLE`: continuous linear equivalence with `W^{2,2}(E)`.
* `TauCeti.LaplacianH2Space.toL2CLM`, `TauCeti.LaplacianH2Space.laplacianCLM`: continuous
  projections to `L²(E)`.
* `TauCeti.LaplacianH2Space.toZeroAtInftyCLM`,
  `TauCeti.LaplacianH2Space.exists_sobolevEmbedding_linfty`: Sobolev embedding into `C₀(E, ℝ)` for
  `finrank ℝ E < 4`.
* `TauCeti.LaplacianH2Space.toBesselH2CLM`: injective continuous real-linear embedding into
  `H^{2}(E, ℂ)`.
* `TauCeti.LaplacianH2Space.exists_of_contDiff_memLp`: every `C²` function with `f, Δf ∈ L²(E)`
  lies in `LaplacianH2Space E`.
* `TauCeti.LaplacianH2Space.negLaplacianAddConstCLM`,
  `TauCeti.LaplacianH2Space.negLaplacianAddConstCLE`: `-Δ + c : LaplacianH2Space E ≃L[ℝ] L²(E)`
  for `c > 0`.
* `TauCeti.LaplacianH2Space.gaussianH2`: Gaussian non-vacuity witness `x ↦ exp (-‖x‖²)`.

## References

* Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations in
  dimensions two and three*, arXiv:2412.16831 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Module TopologicalSpace
open scoped BesselPotentialSpace Distributions ENNReal Real SchwartzMap ZeroAtInfty

private theorem volume_restrict_top (E : Type*) [MeasurableSpace E] [TopologicalSpace E]
    (μ : Measure E) :
    μ.restrict ((⊤ : Opens E) : Set E) = μ := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem aeEq_of_aeEq_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → F} (h : f =ᵐ[μ.restrict (⊤ : Opens E)] g) : f =ᵐ[μ] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

section WeakLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weak Laplacian on `W^{2,2}(E)`, defined as the pointwise trace of the weak Hessian
`TauCeti.Wkp.iteratedGradientL 1`. -/
def Wkp.laplacianL2 :
    Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ((traceCLM ℝ E).compLpL 2
    ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).comp (Wkp.iteratedGradientL 1)

/-- The defining factorization of `TauCeti.Wkp.laplacianL2` through `TauCeti.traceCLM` and
`TauCeti.Wkp.iteratedGradientL`. -/
theorem Wkp.laplacianL2_def :
    Wkp.laplacianL2 (E := E) =
      ((traceCLM ℝ E).compLpL 2
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).comp (Wkp.iteratedGradientL 1) :=
  (rfl)

/-- Applying `TauCeti.Wkp.laplacianL2` evaluates the pointwise trace of the weak Hessian. -/
theorem Wkp.laplacianL2_apply (u : Wkp (volume : Measure E) ⊤ 2 2) :
    Wkp.laplacianL2 u =
      (traceCLM ℝ E).compLpL 2
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) (Wkp.iteratedGradient 1 u) := by
  rw [Wkp.laplacianL2_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]

/-- Almost everywhere on `E`, `TauCeti.Wkp.laplacianL2 u` equals the trace of the weak Hessian
`TauCeti.Wkp.iteratedGradient 1 u`. -/
theorem Wkp.laplacianL2_ae (u : Wkp (volume : Measure E) ⊤ 2 2) :
    (Wkp.laplacianL2 u : E → ℝ) =ᵐ[volume]
      fun x => LinearMap.trace ℝ E (Wkp.iteratedGradient 1 u x) := by
  have h := aeEq_of_aeEq_restrict_top
    ((traceCLM ℝ E).coeFn_compLpL (μ := (volume : Measure E).restrict ((⊤ : Opens E) : Set E))
      (Wkp.iteratedGradient 1 u))
  filter_upwards [h] with x hx
  rw [Wkp.laplacianL2_apply, hx, traceCLM_apply]

/-- Distributional pairing of `TauCeti.Wkp.laplacianL2` against test functions on `E`:
`∫ Δφ • u = ∫ φ • Δ_w u`. -/
theorem Wkp.integral_laplacian_smul_value_eq_laplacianL2 (u : Wkp (volume : Measure E) ⊤ 2 2)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • Wkp.value 2 u x = ∫ x, (φ : E → ℝ) x • Wkp.laplacianL2 u x := by
  rw [Wkp.integral_laplacian_smul_value_eq u φ]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.laplacianL2_ae u] with x hx
  rw [hx]

/-- Distributional pairing of `TauCeti.Wkp.laplacianL2` against real Schwartz functions:
`∫ Δφ * u = ∫ φ * Δ_w u`. -/
theorem Wkp.integral_schwartz_laplacian_mul_value_eq (u : Wkp (volume : Measure E) ⊤ 2 2)
    (φ : 𝓢(E, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * Wkp.value 2 u x = ∫ x, φ x * Wkp.laplacianL2 u x := by
  let valVol : Lp ℝ 2 (volume : Measure E) :=
    castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (Wkp.value 2 u)
  let lapVol : Lp ℝ 2 (volume : Measure E) :=
    castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (Wkp.laplacianL2 u)
  have hL : Continuous fun ψ : 𝓢(E, ℝ) => ∫ x, Δ (ψ : E → ℝ) x * Wkp.value 2 u x := by
    have heq : (fun ψ : 𝓢(E, ℝ) => ∫ x, Δ (ψ : E → ℝ) x * Wkp.value 2 u x) =
        fun ψ : 𝓢(E, ℝ) => ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume (Δ ψ), valVol⟫_ℝ := by
      funext ψ
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Δ ψ).coeFn_toLp (p := 2) two_ne_zero volume] with x hx
      rw [SchwartzMap.toLpCLM_apply, hx, SchwartzMap.laplacian_apply, RCLike.inner_apply,
        conj_trivial, mul_comm, coeFn_castLpₗᵢ]
    have hΔ : Continuous (fun ψ : 𝓢(E, ℝ) => Δ ψ) := by
      rw [show (fun ψ : 𝓢(E, ℝ) => Δ ψ) = ⇑(LineDeriv.laplacianCLM ℝ E 𝓢(E, ℝ)) from
        funext fun ψ => (SchwartzMap.laplacianCLM_eq (𝕜 := ℝ) ψ).symm]
      exact (LineDeriv.laplacianCLM ℝ E 𝓢(E, ℝ)).continuous
    exact heq ▸ continuous_inner.comp
      (((SchwartzMap.toLpCLM ℝ ℝ 2 volume).continuous.comp hΔ).prodMk continuous_const)
  have hR : Continuous fun ψ : 𝓢(E, ℝ) => ∫ x, ψ x * Wkp.laplacianL2 u x := by
    have heq : (fun ψ : 𝓢(E, ℝ) => ∫ x, ψ x * Wkp.laplacianL2 u x) =
        fun ψ : 𝓢(E, ℝ) => ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume ψ, lapVol⟫_ℝ := by
      funext ψ
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp (p := 2) two_ne_zero volume] with x hx
      rw [SchwartzMap.toLpCLM_apply, hx, RCLike.inner_apply, conj_trivial, mul_comm,
        coeFn_castLpₗᵢ]
    exact heq ▸ continuous_inner.comp
      ((SchwartzMap.toLpCLM ℝ ℝ 2 volume).continuous.prodMk continuous_const)
  exact (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)).induction
    (fun ψ hψc => by
      let χ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, ψ.smooth ⊤, hψc, Set.subset_univ _⟩
      have hχ : (χ : E → ℝ) = ψ := rfl
      have h := Wkp.integral_laplacian_smul_value_eq_laplacianL2 u χ
      simp only [smul_eq_mul, hχ] at h
      exact h)
    (isClosed_eq hL hR) φ

/-- If `u ∈ W^{2,2}(E)` agrees almost everywhere with a `C²` function `f`, then its weak
Laplacian agrees almost everywhere with the classical Laplacian `Δ f`. -/
theorem Wkp.laplacianL2_of_contDiff (u : Wkp (volume : Measure E) ⊤ 2 2) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : (Wkp.value 2 u : E → ℝ) =ᵐ[volume] f) :
    (Wkp.laplacianL2 u : E → ℝ) =ᵐ[volume] Δ f := by
  have hgrad := aeEq_of_aeEq_restrict_top
    (Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hf.contDiffOn (ae_restrict_of_ae hu))
  filter_upwards [Wkp.laplacianL2_ae u, hgrad] with x hl hg
  rw [hl, hg, ← laplacian_eq_trace_iteratedGradientChain_one]

/-- **Calderón–Zygmund and interpolation norm equivalence on `W^{2,2}(E)`.** There exists a
constant `C > 0` (depending only on `E`) such that for every `u ∈ W^{2,2}(E)`,
`‖u‖ ≤ C * √(‖Wkp.value 2 u‖² + ‖Wkp.laplacianL2 u‖²)`. -/
theorem Wkp.exists_norm_le_mul_sqrt_value_sq_add_laplacianL2_sq :
    ∃ C > 0, ∀ u : Wkp (volume : Measure E) ⊤ 2 2,
      ‖u‖ ≤ C * √(‖Wkp.value 2 u‖ ^ 2 + ‖Wkp.laplacianL2 u‖ ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq
    (V := E) (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top
  refine ⟨1 + (finrank ℝ E : ℝ) ^ 2 + 2 * (C₀ : ℝ), by positivity, fun u => ?_⟩
  have hhess : ‖Wkp.iteratedGradient 1 u‖ ≤ (C₀ : ℝ) * ‖Wkp.laplacianL2 u‖ :=
    hC₀ u (Wkp.laplacianL2 u) (Wkp.laplacianL2_apply u).symm
  have hgrad : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      1 * ‖Wkp.iteratedGradient 1 u‖ + (finrank ℝ E : ℝ) ^ 2 / 1 * ‖Wkp.value 2 u‖ :=
    Wkp.norm_iteratedGradient_lowerOrder_le ENNReal.ofNat_ne_top u zero_lt_one
  have h1 : ‖Wkp.lowerOrder 1 u‖ ≤
      ‖Wkp.value 2 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
    have h := W1p.norm_le_norm_value_add_norm_gradient (Wkp.lowerOrder 1 u)
    rwa [Wkp.value_lowerOrder_one, ← Wkp.iteratedGradient_zero] at h
  have h2 : ‖u‖ ≤ ‖Wkp.lowerOrder 1 u‖ + ‖Wkp.iteratedGradient 1 u‖ :=
    Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have hval_le : ‖Wkp.value 2 u‖ ≤ √(‖Wkp.value 2 u‖ ^ 2 + ‖Wkp.laplacianL2 u‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hlap_le : ‖Wkp.laplacianL2 u‖ ≤ √(‖Wkp.value 2 u‖ ^ 2 + ‖Wkp.laplacianL2 u‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  calc ‖u‖
      ≤ ‖Wkp.value 2 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ := by linarith
    _ ≤ (1 + (finrank ℝ E : ℝ) ^ 2) * ‖Wkp.value 2 u‖ + 2 * (C₀ : ℝ) * ‖Wkp.laplacianL2 u‖ := by
        simp only [one_mul, div_one] at hgrad
        linarith
    _ ≤ (1 + (finrank ℝ E : ℝ) ^ 2) * √(‖Wkp.value 2 u‖ ^ 2 + ‖Wkp.laplacianL2 u‖ ^ 2) +
          2 * (C₀ : ℝ) * √(‖Wkp.value 2 u‖ ^ 2 + ‖Wkp.laplacianL2 u‖ ^ 2) := by
        gcongr
    _ = (1 + (finrank ℝ E : ℝ) ^ 2 + 2 * (C₀ : ℝ)) *
          √(‖Wkp.value 2 u‖ ^ 2 + ‖Wkp.laplacianL2 u‖ ^ 2) := by ring

end WeakLaplacian

section LaplacianH2Space

/-- The whole-space Sobolev Hilbert space `H²(E)` equipped with the Laplacian-graph inner product
`⟪u, v⟫_{H²} = ⟪u, v⟫_{L²} + ⟪Δu, Δv⟫_{L²}`. Its carrier wraps
`TauCeti.Wkp (volume : Measure E) ⊤ 2 2`, and its norm is equivalent to the iterated
weak-derivative Sobolev norm. -/
@[ext]
structure LaplacianH2Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  /-- The underlying `W^{2,2}(E)` weak Sobolev function. -/
  toWkp : Wkp (volume : Measure E) ⊤ 2 2

namespace LaplacianH2Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The zero element of `LaplacianH2Space E`. -/
instance : Zero (LaplacianH2Space E) := ⟨⟨0⟩⟩

/-- Pointwise addition on `LaplacianH2Space E`. -/
instance : Add (LaplacianH2Space E) := ⟨fun u v => ⟨u.toWkp + v.toWkp⟩⟩

/-- Pointwise negation on `LaplacianH2Space E`. -/
instance : Neg (LaplacianH2Space E) := ⟨fun u => ⟨-u.toWkp⟩⟩

/-- Pointwise subtraction on `LaplacianH2Space E`. -/
instance : Sub (LaplacianH2Space E) := ⟨fun u v => ⟨u.toWkp - v.toWkp⟩⟩

/-- Natural scalar multiplication on `LaplacianH2Space E`. -/
instance : SMul ℕ (LaplacianH2Space E) := ⟨fun n u => ⟨n • u.toWkp⟩⟩

/-- Integer scalar multiplication on `LaplacianH2Space E`. -/
instance : SMul ℤ (LaplacianH2Space E) := ⟨fun n u => ⟨n • u.toWkp⟩⟩

/-- Real scalar multiplication on `LaplacianH2Space E`. -/
instance : SMul ℝ (LaplacianH2Space E) := ⟨fun r u => ⟨r • u.toWkp⟩⟩

/-- The underlying `W^{2,2}(E)` element of `0` is `0`. -/
@[simp] theorem toWkp_zero : (0 : LaplacianH2Space E).toWkp = 0 := rfl

/-- Taking `toWkp` preserves addition. -/
@[simp] theorem toWkp_add (u v : LaplacianH2Space E) : (u + v).toWkp = u.toWkp + v.toWkp := rfl

/-- Taking `toWkp` preserves negation. -/
@[simp] theorem toWkp_neg (u : LaplacianH2Space E) : (-u).toWkp = -u.toWkp := rfl

/-- Taking `toWkp` preserves subtraction. -/
@[simp] theorem toWkp_sub (u v : LaplacianH2Space E) : (u - v).toWkp = u.toWkp - v.toWkp := rfl

/-- Taking `toWkp` preserves real scalar multiplication. -/
@[simp] theorem toWkp_smul (r : ℝ) (u : LaplacianH2Space E) :
    (r • u).toWkp = r • u.toWkp := rfl

/-- Additive commutative group structure on `LaplacianH2Space E` inherited from `W^{2,2}(E)`. -/
instance : AddCommGroup (LaplacianH2Space E) :=
  Function.Injective.addCommGroup LaplacianH2Space.toWkp
    (fun _ _ h => LaplacianH2Space.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Real vector space structure on `LaplacianH2Space E` inherited from `W^{2,2}(E)`. -/
instance : Module ℝ (LaplacianH2Space E) :=
  Function.Injective.module ℝ
    ({ toFun := toWkp, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      LaplacianH2Space E →+ Wkp (volume : Measure E) ⊤ 2 2)
    (fun _ _ h => LaplacianH2Space.ext h) (fun _ _ => rfl)

private def graphPair (u : LaplacianH2Space E) :
    WithLp 2 (Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ×
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :=
  WithLp.toLp 2 (Wkp.value 2 u.toWkp, Wkp.laplacianL2 u.toWkp)

/-- Normed additive commutative group structure on `LaplacianH2Space E` induced by the
`L²`-graph pair `(u, Δu)`. -/
instance : NormedAddCommGroup (LaplacianH2Space E) :=
  NormedAddCommGroup.induced (LaplacianH2Space E)
    (WithLp 2 (Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ×
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))))
    ({ toFun := fun u => WithLp.toLp 2 (Wkp.value 2 u.toWkp, Wkp.laplacianL2 u.toWkp)
       map_zero' := by
         apply (WithLp.ext_iff _).2
         refine Prod.ext ?_ ?_
         · change Wkp.value 2 (0 : LaplacianH2Space E).toWkp = 0
           rw [toWkp_zero, ← Wkp.valueL_apply, map_zero]
         · change Wkp.laplacianL2 (0 : LaplacianH2Space E).toWkp = 0
           rw [toWkp_zero, map_zero]
       map_add' := fun u v => by
         apply (WithLp.ext_iff _).2
         refine Prod.ext ?_ ?_
         · change Wkp.value 2 (u + v).toWkp = Wkp.value 2 u.toWkp + Wkp.value 2 v.toWkp
           rw [toWkp_add, Wkp.value_add]
         · change Wkp.laplacianL2 (u + v).toWkp =
             Wkp.laplacianL2 u.toWkp + Wkp.laplacianL2 v.toWkp
           rw [toWkp_add, map_add] } :
      LaplacianH2Space E →+
        WithLp 2 (Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ×
          Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))))
    (fun _ _ h => LaplacianH2Space.ext (Wkp.ext 2 (congrArg (fun p => (WithLp.ofLp p).1) h)))

private theorem norm_eq_graphPair (u : LaplacianH2Space E) : ‖u‖ = ‖graphPair u‖ := rfl

private theorem norm_sq_eq_value_add_laplacian (u : LaplacianH2Space E) :
    ‖u‖ ^ 2 = ‖Wkp.value 2 u.toWkp‖ ^ 2 + ‖Wkp.laplacianL2 u.toWkp‖ ^ 2 := by
  rw [norm_eq_graphPair, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- The Laplacian-graph real inner product `⟪u, v⟫_{L²} + ⟪Δu, Δv⟫_{L²}` on
`LaplacianH2Space E`. -/
instance : Inner ℝ (LaplacianH2Space E) where
  inner u v := ⟪Wkp.value 2 u.toWkp, Wkp.value 2 v.toWkp⟫_ℝ +
    ⟪Wkp.laplacianL2 u.toWkp, Wkp.laplacianL2 v.toWkp⟫_ℝ

/-- The Laplacian-graph inner product on `TauCeti.LaplacianH2Space E` in terms of
`TauCeti.Wkp.value` and `TauCeti.Wkp.laplacianL2`. -/
theorem inner_def (u v : LaplacianH2Space E) :
    ⟪u, v⟫_ℝ = ⟪Wkp.value 2 u.toWkp, Wkp.value 2 v.toWkp⟫_ℝ +
      ⟪Wkp.laplacianL2 u.toWkp, Wkp.laplacianL2 v.toWkp⟫_ℝ := by rfl

/-- Real inner product space structure on `LaplacianH2Space E` compatible with the Laplacian-graph
norm. -/
instance : InnerProductSpace ℝ (LaplacianH2Space E) where
  norm_smul_le r u := by
    have hsm : graphPair (r • u) = r • graphPair u := by
      apply (WithLp.ext_iff _).2
      refine Prod.ext ?_ ?_
      · change Wkp.value 2 (r • u).toWkp = r • Wkp.value 2 u.toWkp
        rw [toWkp_smul, Wkp.value_smul]
      · change Wkp.laplacianL2 (r • u).toWkp = r • Wkp.laplacianL2 u.toWkp
        rw [toWkp_smul, map_smul]
    rw [norm_eq_graphPair, norm_eq_graphPair, hsm]
    exact norm_smul_le r (graphPair u)
  norm_sq_eq_re_inner u := by
    rw [norm_sq_eq_value_add_laplacian, RCLike.re_to_real, inner_def,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, inner_def, real_inner_comm]
  add_left u v w := by
    rw [inner_def, inner_def, inner_def, toWkp_add, Wkp.value_add, map_add Wkp.laplacianL2,
      inner_add_left, inner_add_left]
    ring
  smul_left u v r := by
    rw [inner_def, inner_def, toWkp_smul, Wkp.value_smul, map_smul Wkp.laplacianL2,
      real_inner_smul_left, real_inner_smul_left, starRingEnd_apply, star_trivial]
    ring

/-- The continuous real-linear projection from `TauCeti.LaplacianH2Space E` to `L²(E)`. -/
def toL2CLM :
    LaplacianH2Space E →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ({ toFun := fun u => Wkp.value 2 u.toWkp
     map_add' := fun u v => by rw [toWkp_add, Wkp.value_add]
     map_smul' := fun r u => by rw [RingHom.id_apply, toWkp_smul, Wkp.value_smul] } :
      LaplacianH2Space E →ₗ[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    |>.mkContinuous 1 fun u => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        rw [norm_sq_eq_value_add_laplacian]
        exact le_add_of_nonneg_right (sq_nonneg _)

/-- Defining formula for `TauCeti.LaplacianH2Space.toL2CLM`. -/
theorem toL2CLM_def (u : LaplacianH2Space E) : toL2CLM u = Wkp.value 2 u.toWkp := by rfl

/-- Applying `TauCeti.LaplacianH2Space.toL2CLM` yields the `L²` value component of `u.toWkp`. -/
theorem toL2CLM_apply (u : LaplacianH2Space E) : toL2CLM u = Wkp.value 2 u.toWkp := by rfl

/-- The `L²` norm of `u` is bounded by the `H²` graph norm of `u`. -/
theorem norm_toL2CLM_le (u : LaplacianH2Space E) : ‖toL2CLM u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq_value_add_laplacian, toL2CLM_apply]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The operator norm of `TauCeti.LaplacianH2Space.toL2CLM` is at most `1`. -/
theorem opNorm_toL2CLM_le : ‖(toL2CLM : LaplacianH2Space E →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_toL2CLM_le u

/-- The `L²` inclusion `TauCeti.LaplacianH2Space.toL2CLM` is injective. -/
theorem toL2CLM_injective : Function.Injective (toL2CLM (E := E)) := fun _ _ h =>
  LaplacianH2Space.ext (Wkp.ext 2 h)

/-- The continuous real-linear weak-Laplacian map `Δ : LaplacianH2Space E →L[ℝ] L²(E)`. -/
def laplacianCLM :
    LaplacianH2Space E →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ({ toFun := fun u => Wkp.laplacianL2 u.toWkp
     map_add' := fun u v => by rw [toWkp_add, map_add]
     map_smul' := fun r u => by rw [RingHom.id_apply, toWkp_smul, map_smul] } :
      LaplacianH2Space E →ₗ[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    |>.mkContinuous 1 fun u => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        rw [norm_sq_eq_value_add_laplacian]
        exact le_add_of_nonneg_left (sq_nonneg _)

/-- Defining formula for `TauCeti.LaplacianH2Space.laplacianCLM`. -/
theorem laplacianCLM_def (u : LaplacianH2Space E) :
    laplacianCLM u = Wkp.laplacianL2 u.toWkp := by rfl

/-- Applying `TauCeti.LaplacianH2Space.laplacianCLM` yields
`TauCeti.Wkp.laplacianL2 u.toWkp`. -/
theorem laplacianCLM_apply (u : LaplacianH2Space E) :
    laplacianCLM u = Wkp.laplacianL2 u.toWkp := by rfl

/-- The `L²` norm of `Δ u` is bounded by the `H²` graph norm of `u`. -/
theorem norm_laplacianCLM_le (u : LaplacianH2Space E) : ‖laplacianCLM u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq_value_add_laplacian, laplacianCLM_apply]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The operator norm of `TauCeti.LaplacianH2Space.laplacianCLM` is at most `1`. -/
theorem opNorm_laplacianCLM_le : ‖(laplacianCLM : LaplacianH2Space E →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_laplacianCLM_le u

/-- The Laplacian-graph inner product in terms of `toL2CLM` and `laplacianCLM`. -/
theorem inner_eq (u v : LaplacianH2Space E) :
    ⟪u, v⟫_ℝ = ⟪toL2CLM u, toL2CLM v⟫_ℝ + ⟪laplacianCLM u, laplacianCLM v⟫_ℝ := by rfl

/-- The squared `H²` graph norm decomposes as `‖toL2CLM u‖² + ‖laplacianCLM u‖²`. -/
theorem norm_sq_eq (u : LaplacianH2Space E) :
    ‖u‖ ^ 2 = ‖toL2CLM u‖ ^ 2 + ‖laplacianCLM u‖ ^ 2 :=
  norm_sq_eq_value_add_laplacian u

/-- The continuous linear equivalence between `TauCeti.LaplacianH2Space E` and
`TauCeti.Wkp (volume : Measure E) ⊤ 2 2`. -/
def toWkpCLE : LaplacianH2Space E ≃L[ℝ] Wkp (volume : Measure E) ⊤ 2 2 where
  toFun := toWkp
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    obtain ⟨C, hC, hbound⟩ := Wkp.exists_norm_le_mul_sqrt_value_sq_add_laplacianL2_sq (E := E)
    let L : LaplacianH2Space E →ₗ[ℝ] Wkp (volume : Measure E) ⊤ 2 2 :=
      { toFun := toWkp, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine (L.mkContinuous C fun u => ?_).continuous
    have h := hbound u.toWkp
    rwa [← norm_sq_eq_value_add_laplacian, Real.sqrt_sq (norm_nonneg u)] at h
  continuous_invFun := by
    let L : Wkp (volume : Measure E) ⊤ 2 2 →ₗ[ℝ] LaplacianH2Space E :=
      { toFun := fun w => ⟨w⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine (L.mkContinuous (1 + ‖traceCLM ℝ E‖) fun w => ?_).continuous
    have hval : ‖Wkp.value 2 w‖ ≤ ‖w‖ := Wkp.norm_value_le 2 w
    have hlap : ‖Wkp.laplacianL2 w‖ ≤ ‖traceCLM ℝ E‖ * ‖w‖ := by
      rw [Wkp.laplacianL2_apply]
      exact ((traceCLM ℝ E).compLpL 2 _).le_opNorm _ |>.trans <|
        mul_le_mul ((traceCLM ℝ E).norm_compLpL_le) (Wkp.norm_iteratedGradient_le 1 w)
          (norm_nonneg _) (norm_nonneg _)
    have hsq : ‖(⟨w⟩ : LaplacianH2Space E)‖ ^ 2 ≤ ((1 + ‖traceCLM ℝ E‖) * ‖w‖) ^ 2 := by
      rw [norm_sq_eq_value_add_laplacian]
      nlinarith [norm_nonneg w, norm_nonneg (Wkp.value 2 w), norm_nonneg (Wkp.laplacianL2 w),
        norm_nonneg (traceCLM ℝ E)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Evaluating `TauCeti.LaplacianH2Space.toWkpCLE` recovers `toWkp`. -/
theorem toWkpCLE_apply (u : LaplacianH2Space E) : toWkpCLE u = u.toWkp := by rfl

/-- The inverse of `TauCeti.LaplacianH2Space.toWkpCLE` wraps a `W^{2,2}(E)` element. -/
theorem toWkpCLE_symm_apply (w : Wkp (volume : Measure E) ⊤ 2 2) :
    toWkpCLE.symm w = ⟨w⟩ := by rfl

/-- Completeness of `TauCeti.LaplacianH2Space E`, transported along `toWkpCLE` from
`TauCeti.Wkp.instCompleteSpace`. -/
instance : CompleteSpace (LaplacianH2Space E) := by
  let f : LaplacianH2Space E →L[ℝ] Wkp (volume : Measure E) ⊤ 2 2 :=
    (toWkpCLE (E := E)).toContinuousLinearMap
  let g : Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] LaplacianH2Space E :=
    (toWkpCLE (E := E)).symm.toContinuousLinearMap
  let e : LaplacianH2Space E ≃ᵤ Wkp (volume : Measure E) ⊤ 2 2 :=
    ⟨toWkpCLE.toEquiv, f.lipschitzWith.uniformContinuous, g.lipschitzWith.uniformContinuous⟩
  exact e.completeSpace_iff.2 (Wkp.instCompleteSpace 2)

/-- Distributional pairing of `laplacianCLM` with a real Schwartz function:
`∫ Δφ * u = ∫ φ * Δu`. -/
theorem integral_schwartz_laplacian_mul_eq (u : LaplacianH2Space E) (φ : 𝓢(E, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * toL2CLM u x = ∫ x, φ x * laplacianCLM u x := by
  rw [toL2CLM_apply, laplacianCLM_apply]
  exact Wkp.integral_schwartz_laplacian_mul_value_eq u.toWkp φ

/-! ### Sobolev embedding into `C₀(E, ℝ)` for `dim E < 4` -/

/-- For `dim E < 4`, the Sobolev embedding `TauCeti.LaplacianH2Space E →L[ℝ] C₀(E, ℝ)` sending
each `H²` function to its unique continuous representative vanishing at infinity. -/
def toZeroAtInftyCLM (hd : finrank ℝ E < 4) : LaplacianH2Space E →L[ℝ] C₀(E, ℝ) :=
  (Wkp.toZeroAtInfty (k := 2) hd).comp toWkpCLE.toContinuousLinearMap

/-- Defining formula for `TauCeti.LaplacianH2Space.toZeroAtInftyCLM`. -/
theorem toZeroAtInftyCLM_def (hd : finrank ℝ E < 4) :
    toZeroAtInftyCLM hd = (Wkp.toZeroAtInfty (E := E) (k := 2) hd).comp
      toWkpCLE.toContinuousLinearMap := by rfl

/-- Applying `TauCeti.LaplacianH2Space.toZeroAtInftyCLM` evaluates `TauCeti.Wkp.toZeroAtInfty`
on `u.toWkp`. -/
theorem toZeroAtInftyCLM_apply (hd : finrank ℝ E < 4) (u : LaplacianH2Space E) :
    toZeroAtInftyCLM hd u = Wkp.toZeroAtInfty (k := 2) hd u.toWkp := by
  rw [toZeroAtInftyCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, toWkpCLE_apply]

/-- The continuous representative `toZeroAtInftyCLM hd u` agrees almost everywhere with
`toL2CLM u`. -/
theorem toL2CLM_ae_eq_toZeroAtInfty (hd : finrank ℝ E < 4) (u : LaplacianH2Space E) :
    (toL2CLM u : E → ℝ) =ᵐ[volume] toZeroAtInftyCLM hd u := by
  rw [toL2CLM_apply, toZeroAtInftyCLM_apply]
  exact Wkp.value_ae_eq_toZeroAtInfty (k := 2) hd u.toWkp

/-- `toZeroAtInftyCLM hd u` is the unique function in `C₀(E, ℝ)` representing `toL2CLM u`. -/
theorem toZeroAtInftyCLM_eq_iff (hd : finrank ℝ E < 4) (u : LaplacianH2Space E)
    (g : C₀(E, ℝ)) :
    toZeroAtInftyCLM hd u = g ↔ (toL2CLM u : E → ℝ) =ᵐ[volume] g := by
  rw [toL2CLM_apply, toZeroAtInftyCLM_apply]
  exact Wkp.toZeroAtInfty_eq_iff (k := 2) hd u.toWkp g

/-- The Sobolev embedding `toZeroAtInftyCLM` is injective. -/
theorem toZeroAtInftyCLM_injective (hd : finrank ℝ E < 4) :
    Function.Injective (toZeroAtInftyCLM (E := E) hd) := by
  intro u v h
  rw [toZeroAtInftyCLM_apply, toZeroAtInftyCLM_apply] at h
  exact LaplacianH2Space.ext (Wkp.toZeroAtInfty_injective (k := 2) hd h)

/-- **Quantitative `L^∞` Sobolev embedding in dimension `< 4`.** There exists `c_e > 0` such that
`‖toZeroAtInftyCLM hd u‖ ≤ c_e * ‖u‖` for all `u ∈ LaplacianH2Space E`. -/
theorem exists_sobolevEmbedding_linfty (hd : finrank ℝ E < 4) :
    ∃ c_e > 0, ∀ u : LaplacianH2Space E, ‖toZeroAtInftyCLM hd u‖ ≤ c_e * ‖u‖ := by
  refine ⟨‖toZeroAtInftyCLM (E := E) hd‖ + 1, by positivity, fun u => ?_⟩
  exact ((toZeroAtInftyCLM hd).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg u))

/-! ### Embedding into the Bessel-potential space `H^{2}(E, ℂ)` -/

private theorem ofReal_compLp_eq (f : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp f = (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) f :=
  rfl

private theorem laplacian_toTemperedDistribution_toL2CLM (u : LaplacianH2Space E) :
    Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)))) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (laplacianCLM u))) := by
  refine TemperedDistribution.ext_real fun φ _ => ?_
  rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
    Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM,
    Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
  congr 1
  refine (Eq.trans ?_ (integral_schwartz_laplacian_mul_eq u φ)).trans ?_
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [SchwartzMap.laplacian_apply, coeFn_castLpₗᵢ]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [coeFn_castLpₗᵢ]

private theorem besselPotential_two_toTemperedDistribution_toL2CLM (u : LaplacianH2Space E) :
    TemperedDistribution.besselPotential E ℂ 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)))) =
      ((Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)) -
        (((2 * π) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (laplacianCLM u)) : Lp ℂ 2 volume) :
        𝓢'(E, ℂ)) := by
  rw [TemperedDistribution.besselPotential_two_eq_sub_laplacian,
    laplacian_toTemperedDistribution_toL2CLM]
  simp_rw [← Lp.toTemperedDistributionCLM_apply]
  rw [← (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_smul_of_tower, ← map_sub]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem norm_ofRealCLM_compLp {μ : Measure E} (f : Lp ℝ 2 μ) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
  simp [hx]

private def toBesselH2Fun (u : LaplacianH2Space E) : H^{2}(E, ℂ) where
  toDistr := Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
    (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)))
  toLp := Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)) -
    (((2 * π) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (laplacianCLM u))
  bessel_toDistr_eq_toLp := besselPotential_two_toTemperedDistribution_toL2CLM u

/-- The continuous real-linear embedding `TauCeti.LaplacianH2Space E →L[ℝ] H^{2}(E, ℂ)` sending
`u` to the Bessel-potential space element of
`Complex.ofRealCLM.compLp (castLpₗᵢ _ (toL2CLM u))`. -/
def toBesselH2CLM : LaplacianH2Space E →L[ℝ] H^{2}(E, ℂ) :=
  ({ toFun := toBesselH2Fun
     map_add' := fun u v => by
       apply BesselPotentialSpace.ext
       rw [BesselPotentialSpace.toDistr_add]
       change Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
           (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM (u + v)))) = _
       rw [map_add toL2CLM, map_add (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)),
         ofReal_compLp_eq, map_add, Lp.toTemperedDistribution_add]
       rfl
     map_smul' := fun r u => by
       apply BesselPotentialSpace.ext
       rw [RingHom.id_apply]
       change (toBesselH2Fun (r • u) : 𝓢'(E, ℂ)) =
         ((r • toBesselH2Fun u : H^{2}(E, ℂ)) : 𝓢'(E, ℂ))
       rw [show (r • toBesselH2Fun u : H^{2}(E, ℂ)) = (r : ℂ) • toBesselH2Fun u from rfl,
         BesselPotentialSpace.toDistr_smul]
       change Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
           (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM (r • u)))) = _
       rw [map_smul toL2CLM, map_smul (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)),
         ofReal_compLp_eq, map_smul, ← Lp.toTemperedDistributionCLM_apply,
         (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_smul_of_tower,
         RCLike.real_smul_eq_coe_smul (K := ℂ), Lp.toTemperedDistributionCLM_apply]
       rfl } :
      LaplacianH2Space E →ₗ[ℝ] H^{2}(E, ℂ)).mkContinuous
    (1 + ((2 * π) ^ 2)⁻¹)
    fun u => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← BesselPotentialSpace.norm_toLp_eq]
      change ‖Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)) -
        (((2 * π) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (laplacianCLM u))‖ ≤ _
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_ofRealCLM_compLp,
        norm_ofRealCLM_compLp, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      have h1 := norm_toL2CLM_le u
      have h2 := norm_laplacianCLM_le u
      nlinarith [show (0 : ℝ) ≤ ((2 * π) ^ 2)⁻¹ by positivity]

/-- The tempered distribution underlying `toBesselH2CLM u` is the complexification of
`toL2CLM u`. -/
@[simp]
theorem toDistr_toBesselH2CLM (u : LaplacianH2Space E) :
    (toBesselH2CLM u).toDistr =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ)
        (Opens.coe_top (α := E) ▸ Measure.restrict_univ) (toL2CLM u))) := by rfl

/-- Almost everywhere on `E`, `(toBesselH2CLM u).toLp` equals `u - (2π)⁻² Δu`. -/
theorem toLp_toBesselH2CLM_ae (u : LaplacianH2Space E) :
    ((toBesselH2CLM u).toLp : E → ℂ) =ᵐ[volume]
      fun x => (toL2CLM u x : ℂ) - (((2 * π) ^ 2)⁻¹ : ℂ) * (laplacianCLM u x : ℂ) := by
  let f₁ := Complex.ofRealCLM.compLp
    (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u))
  let f₂ := Complex.ofRealCLM.compLp
    (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (laplacianCLM u))
  have htoLp : (toBesselH2CLM u).toLp = f₁ - (((2 * π) ^ 2)⁻¹ : ℝ) • f₂ := rfl
  have hsub : ((f₁ - (((2 * π) ^ 2)⁻¹ : ℝ) • f₂ : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      ⇑f₁ - ⇑((((2 * π) ^ 2)⁻¹ : ℝ) • f₂) :=
    Lp.coeFn_sub f₁ ((((2 * π) ^ 2)⁻¹ : ℝ) • f₂)
  rw [htoLp]
  filter_upwards [hsub, Lp.coeFn_smul (((2 * π) ^ 2)⁻¹ : ℝ) f₂,
    Complex.ofRealCLM.coeFn_compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)),
    Complex.ofRealCLM.coeFn_compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (laplacianCLM u))]
    with x hx hs h₁ h₂
  rw [hx, Pi.sub_apply, hs, Pi.smul_apply, h₁, h₂, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, coeFn_castLpₗᵢ, coeFn_castLpₗᵢ, Complex.real_smul]
  norm_cast

private theorem eq_of_toTemperedDistribution_ofReal_eq {a b : Lp ℝ 2 (volume : Measure E)}
    (h : Lp.toTemperedDistribution (Complex.ofRealCLM.compLp a) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp b)) : a = b := by
  rw [← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply] at h
  have hLp := (LinearMap.ker_eq_bot.mp
    (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))) h
  apply Lp.ext
  have hae : (Complex.ofRealCLM.compLp a : E → ℂ) =ᵐ[volume] Complex.ofRealCLM.compLp b := by
    rw [hLp]
  filter_upwards [hae, Complex.ofRealCLM.coeFn_compLp a, Complex.ofRealCLM.coeFn_compLp b]
    with x hxy hx hy
  rw [hx, hy] at hxy
  exact Complex.ofReal_injective hxy

/-- The embedding `TauCeti.LaplacianH2Space.toBesselH2CLM` is injective. -/
theorem toBesselH2CLM_injective : Function.Injective (toBesselH2CLM (E := E)) := by
  intro u v huv
  have hd : (toBesselH2CLM u).toDistr = (toBesselH2CLM v).toDistr := congrArg (·.toDistr) huv
  simp only [toDistr_toBesselH2CLM] at hd
  exact toL2CLM_injective ((castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).injective
    (eq_of_toTemperedDistribution_ofReal_eq hd))

/-! ### Constructing `LaplacianH2Space` elements from `C²` functions -/

/-- **Smooth-function constructor for `H²(E)`.** Every `C²` function `f : E → ℝ` with `f ∈ L²(E)`
and `Δ f ∈ L²(E)` defines an element `u ∈ LaplacianH2Space E` satisfying `u = f` and `Δ u = Δ f`
almost everywhere. -/
theorem exists_of_contDiff_memLp {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfL2 : MemLp f 2 volume)
    (hΔL2 : MemLp (Δ f) 2 volume) :
    ∃ u : LaplacianH2Space E,
      (toL2CLM u : E → ℝ) =ᵐ[volume] f ∧ (laplacianCLM u : E → ℝ) =ᵐ[volume] Δ f := by
  let fLp : Lp ℝ 2 volume := hfL2.toLp f
  let ΔfLp : Lp ℝ 2 volume := hΔL2.toLp (Δ f)
  let Uf : 𝓢'(E, ℂ) := Lp.toTemperedDistribution (Complex.ofRealCLM.compLp fLp)
  let UΔ : 𝓢'(E, ℂ) := Lp.toTemperedDistribution (Complex.ofRealCLM.compLp ΔfLp)
  have hΔ : Δ Uf = UΔ := by
    refine TemperedDistribution.ext_real fun φ hφc => ?_
    rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    congr 1
    have h1 : ∫ x, Δ φ x * fLp x = ∫ x, Δ (φ : E → ℝ) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hfL2.coeFn_toLp] with x hx
      rw [SchwartzMap.laplacian_apply, smul_eq_mul, hx]
    have h2 : ∫ x, φ x * ΔfLp x = ∫ x, φ x • Δ f x := by
      refine integral_congr_ae ?_
      filter_upwards [hΔL2.coeFn_toLp] with x hx
      rw [smul_eq_mul, hx]
    let χ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, φ.smooth ⊤, hφc, Set.subset_univ _⟩
    exact (h1.trans (ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := volume) (Ω := ⊤) (hf.contDiffOn (s := ((⊤ : Opens E) : Set E))) χ)).trans h2.symm
  have hrhs : -Δ Uf + (1 : ℝ) • Uf =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (-ΔfLp + fLp)) := by
    rw [hΔ, one_smul, ofReal_compLp_eq, map_add, map_neg, ← Lp.toTemperedDistributionCLM_apply,
      map_add, map_neg, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply]
    rfl
  have hsob0 : TemperedDistribution.MemSobolev 0 2 (-Δ Uf + (1 : ℝ) • Uf) := by
    rw [hrhs]
    exact TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩
  have hsob2 : TemperedDistribution.MemSobolev ((2 : ℕ) : ℝ) 2 Uf := by
    have h := (TemperedDistribution.memSobolev_add_two_iff_neg_laplacian_add_smul
      (s := 0) (c := 1) zero_lt_one).2 hsob0
    simpa only [zero_add, Nat.cast_ofNat] using h
  obtain ⟨w, hw⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top 2 fLp).1 hsob2
  refine ⟨⟨w⟩, ?_, ?_⟩
  · rw [toL2CLM_apply]; exact hw.trans hfL2.coeFn_toLp
  · rw [laplacianCLM_apply]; exact Wkp.laplacianL2_of_contDiff w hf (hw.trans hfL2.coeFn_toLp)

/-! ### The shifted-Laplacian isomorphism `-Δ + c : LaplacianH2Space E ≃L[ℝ] L²(E)` -/

/-- The shifted Laplacian `-Δ + c : LaplacianH2Space E →L[ℝ] L²(E)`. -/
def negLaplacianAddConstCLM (c : ℝ) :
    LaplacianH2Space E →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  -laplacianCLM + c • toL2CLM

/-- Defining formula for `TauCeti.LaplacianH2Space.negLaplacianAddConstCLM`. -/
theorem negLaplacianAddConstCLM_def (c : ℝ) :
    negLaplacianAddConstCLM (E := E) c = -laplacianCLM + c • toL2CLM := by rfl

/-- Applying `TauCeti.LaplacianH2Space.negLaplacianAddConstCLM c` computes `-Δu + c u`. -/
theorem negLaplacianAddConstCLM_apply (c : ℝ) (u : LaplacianH2Space E) :
    negLaplacianAddConstCLM c u = -laplacianCLM u + c • toL2CLM u := by rfl

private theorem negLaplacianAddConstCLM_toTemperedDistribution (c : ℝ) (u : LaplacianH2Space E) :
    -Δ (toBesselH2CLM u).toDistr + c • (toBesselH2CLM u).toDistr =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (negLaplacianAddConstCLM c u))) := by
  rw [toDistr_toBesselH2CLM, laplacian_toTemperedDistribution_toL2CLM,
    negLaplacianAddConstCLM_apply, map_add, map_neg, map_smul]
  simp_rw [ofReal_compLp_eq, ← Lp.toTemperedDistributionCLM_apply]
  rw [map_add, map_neg, map_smul, map_add, map_neg,
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_smul_of_tower]

private theorem negLaplacianAddConstCLM_ker_eq_bot {c : ℝ} (hc : 0 < c) :
    LinearMap.ker (negLaplacianAddConstCLM (E := E) c).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro u v huv
  change negLaplacianAddConstCLM c u = negLaplacianAddConstCLM c v at huv
  have hzero : negLaplacianAddConstCLM c (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hT : -Δ (toBesselH2CLM (u - v)).toDistr + c • (toBesselH2CLM (u - v)).toDistr = 0 := by
    rw [negLaplacianAddConstCLM_toTemperedDistribution, hzero, map_zero, ofReal_compLp_eq,
      map_zero, Lp.toTemperedDistribution_zero]
  have h0 := TemperedDistribution.eq_zero_of_neg_laplacian_add_smul_eq_zero hc hT
  have hsub : u - v = 0 := toBesselH2CLM_injective <|
    (BesselPotentialSpace.ext (h0.trans BesselPotentialSpace.toDistr_zero.symm)).trans
      (map_zero toBesselH2CLM).symm
  exact sub_eq_zero.1 hsub

private theorem real_of_neg_laplacian_add_smul_eq_ofReal {c : ℝ} (hc : 0 < c)
    {V : Lp ℂ 2 (volume : Measure E)} {f₀ : Lp ℝ 2 (volume : Measure E)}
    (hV : -Δ (V : 𝓢'(E, ℂ)) + c • (V : 𝓢'(E, ℂ)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f₀)) :
    Complex.imCLM.compLp V = 0 := by
  let vIm : Lp ℝ 2 (volume : Measure E) := Complex.imCLM.compLp V
  let wIm : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp vIm
  have hT : -Δ (wIm : 𝓢'(E, ℂ)) + c • (wIm : 𝓢'(E, ℂ)) = 0 := by
    refine TemperedDistribution.ext_real fun φ _ => ?_
    let ψ : 𝓢(E, ℝ) := -Δ φ + c • φ
    have hψ_eval (Z : Lp ℂ 2 (volume : Measure E)) :
        (-Δ (Z : 𝓢'(E, ℂ)) + c • (Z : 𝓢'(E, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
          (Z : 𝓢'(E, ℂ)) (ψ.postcompCLM Complex.ofRealCLM) := by
      simp only [ψ, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
        TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
    have hInt : Integrable (fun x => (ψ x : ℂ) * V x) volume := by
      have hψL2 : MemLp (fun x => (ψ x : ℂ)) 2 (volume : Measure E) :=
        (ψ.memLp 2 two_ne_zero volume).ofReal
      exact hψL2.integrable_mul (Lp.memLp V)
    have hImV : ((Complex.im ((V : 𝓢'(E, ℂ)) (ψ.postcompCLM Complex.ofRealCLM)) : ℝ) : ℂ) =
        0 := by
      rw [← hψ_eval V, hV, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
      simp
    have him : ∫ x, ψ x * vIm x =
        Complex.im ((V : 𝓢'(E, ℂ)) (ψ.postcompCLM Complex.ofRealCLM)) := by
      rw [Lp.toTemperedDistribution_apply]
      have hcomm := Complex.imCLM.integral_comp_comm hInt
      simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        Complex.imCLM_apply] at hcomm ⊢
      rw [← hcomm]
      refine integral_congr_ae ?_
      filter_upwards [Complex.imCLM.coeFn_compLp V] with x hx
      simp [vIm, hx]
    have hre_zero : ∫ x, ψ x * vIm x = 0 := by
      rw [him]
      exact Complex.ofReal_injective hImV
    rw [hψ_eval wIm, Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM, hre_zero,
      Complex.ofReal_zero, zero_apply]
  have hw0 := TemperedDistribution.eq_zero_of_neg_laplacian_add_smul_eq_zero hc hT
  exact eq_of_toTemperedDistribution_ofReal_eq
    (hw0.trans (by rw [ofReal_compLp_eq, map_zero, Lp.toTemperedDistribution_zero]))

private theorem negLaplacianAddConstCLM_range_eq_top {c : ℝ} (hc : 0 < c) :
    LinearMap.range (negLaplacianAddConstCLM (E := E) c).toLinearMap = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro f
  let f₀ : Lp ℝ 2 volume := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) f
  let F : Lp ℂ 2 volume := Complex.ofRealCLM.compLp f₀
  let U : 𝓢'(E, ℂ) := TemperedDistribution.laplacianResolvent ℂ c (F : 𝓢'(E, ℂ))
  have hF0 : TemperedDistribution.MemSobolev 0 2 (F : 𝓢'(E, ℂ)) :=
    TemperedDistribution.memSobolev_zero_iff.2 ⟨F, rfl⟩
  have hU2 : TemperedDistribution.MemSobolev (0 + 2) 2 U := hF0.laplacianResolvent hc
  have hU0 : TemperedDistribution.MemSobolev 0 2 U := hU2.mono (by norm_num)
  obtain ⟨V, hUV⟩ := TemperedDistribution.memSobolev_zero_iff.1 hU0
  have hV_eq : -Δ (V : 𝓢'(E, ℂ)) + c • (V : 𝓢'(E, ℂ)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f₀) := by
    rw [← hUV]
    exact TemperedDistribution.neg_laplacian_laplacianResolvent_add_smul hc (F : 𝓢'(E, ℂ))
  have hVim : Complex.imCLM.compLp V = 0 :=
    real_of_neg_laplacian_add_smul_eq_ofReal hc hV_eq
  let vRe : Lp ℝ 2 volume := Complex.reCLM.compLp V
  have hVre : V = Complex.ofRealCLM.compLp vRe := by
    apply Lp.ext
    have him : (Complex.imCLM.compLp V : E → ℝ) =ᵐ[volume] 0 := by
      rw [hVim]
      exact Lp.coeFn_zero ℝ 2 volume
    filter_upwards [him, Complex.imCLM.coeFn_compLp V, Complex.reCLM.coeFn_compLp V,
      Complex.ofRealCLM.coeFn_compLp vRe] with x h0 hi hr ho
    rw [ho, Complex.ofRealCLM_apply, hr, Complex.reCLM_apply]
    rw [hi, Complex.imCLM_apply, Pi.zero_apply] at h0
    exact Complex.ext rfl (by simp [h0])
  have hvRe2 : TemperedDistribution.MemSobolev ((2 : ℕ) : ℝ) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp vRe)) := by
    simpa only [← hVre, ← hUV, zero_add, Nat.cast_ofNat] using hU2
  obtain ⟨w, hw⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top 2 vRe).1 hvRe2
  let u : LaplacianH2Space E := ⟨w⟩
  refine ⟨u, ?_⟩
  have hu_distr : (toBesselH2CLM u).toDistr = U := by
    rw [toDistr_toBesselH2CLM, hUV, hVre]
    congr 1
    apply congrArg Complex.ofRealCLM.compLp
    apply Lp.ext
    filter_upwards [hw] with x hx
    rw [coeFn_castLpₗᵢ, toL2CLM_apply]
    exact hx
  have hTf : Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (negLaplacianAddConstCLM c u))) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f₀) := by
    rw [← negLaplacianAddConstCLM_toTemperedDistribution, hu_distr]
    exact TemperedDistribution.neg_laplacian_laplacianResolvent_add_smul hc (F : 𝓢'(E, ℂ))
  exact (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).injective
    (eq_of_toTemperedDistribution_ofReal_eq hTf)

/-- **Shifted-Laplacian isomorphism.** For `c > 0`, the shifted Laplacian
`-Δ + c : LaplacianH2Space E ≃L[ℝ] L²(E)` is a continuous linear equivalence. -/
def negLaplacianAddConstCLE {c : ℝ} (hc : 0 < c) :
    LaplacianH2Space E ≃L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ContinuousLinearEquiv.ofBijective (negLaplacianAddConstCLM c)
    (negLaplacianAddConstCLM_ker_eq_bot hc) (negLaplacianAddConstCLM_range_eq_top hc)

/-- Coercing `TauCeti.LaplacianH2Space.negLaplacianAddConstCLE hc` to a continuous linear map
recovers `negLaplacianAddConstCLM c`. -/
theorem coe_negLaplacianAddConstCLE {c : ℝ} (hc : 0 < c) :
    (negLaplacianAddConstCLE (E := E) hc : LaplacianH2Space E →L[ℝ] _) =
      negLaplacianAddConstCLM c :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

/-- Applying `TauCeti.LaplacianH2Space.negLaplacianAddConstCLE hc` evaluates `-Δ + c`. -/
theorem negLaplacianAddConstCLE_apply {c : ℝ} (hc : 0 < c) (u : LaplacianH2Space E) :
    negLaplacianAddConstCLE hc u = negLaplacianAddConstCLM c u :=
  congrFun (ContinuousLinearEquiv.coeFn_ofBijective _ _ _) u

/-- Applying the inverse of `negLaplacianAddConstCLE hc` after `-Δ + c` gives `u`. -/
theorem negLaplacianAddConstCLE_symm_apply_apply {c : ℝ} (hc : 0 < c) (u : LaplacianH2Space E) :
    (negLaplacianAddConstCLE hc).symm (negLaplacianAddConstCLM c u) = u :=
  ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ u

/-- Applying `-Δ + c` after the inverse of `negLaplacianAddConstCLE hc` gives `f`. -/
theorem negLaplacianAddConstCLE_apply_symm_apply {c : ℝ} (hc : 0 < c)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    negLaplacianAddConstCLM c ((negLaplacianAddConstCLE hc).symm f) = f :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ f

/-! ### Non-vacuity witness: the Gaussian `exp (-‖x‖²)` in `H²(E)` -/

private theorem exists_gaussianH2 :
    ∃ u : LaplacianH2Space E,
      (toL2CLM u : E → ℝ) =ᵐ[volume] (fun x : E => Real.exp (-‖x‖ ^ 2)) ∧
      (laplacianCLM u : E → ℝ) =ᵐ[volume] Δ (fun x : E => Real.exp (-‖x‖ ^ 2)) := by
  let g : 𝓢(E, ℝ) :=
    (SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM
  have hg_coe : (g : E → ℝ) = fun x : E => Real.exp (-‖x‖ ^ 2) := by
    ext x
    simp [g, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, Complex.exp_ofReal_re]
  have hΔg : ((Δ g : 𝓢(E, ℝ)) : E → ℝ) = Δ (fun x : E => Real.exp (-‖x‖ ^ 2)) := by
    ext x; rw [SchwartzMap.laplacian_apply, hg_coe]
  exact exists_of_contDiff_memLp (hg_coe ▸ g.smooth 2) (hg_coe ▸ g.memLp 2 two_ne_zero volume)
    (hΔg ▸ (Δ g).memLp 2 two_ne_zero volume)

/-- The standard Gaussian `x ↦ exp (-‖x‖²)` as an element of `TauCeti.LaplacianH2Space E`. -/
def gaussianH2 : LaplacianH2Space E :=
  (exists_gaussianH2 (E := E)).choose

/-- Almost everywhere, `toL2CLM gaussianH2` equals `x ↦ exp (-‖x‖²)`. -/
theorem toL2CLM_gaussianH2_ae :
    (toL2CLM (gaussianH2 (E := E)) : E → ℝ) =ᵐ[volume] fun x : E => Real.exp (-‖x‖ ^ 2) :=
  (exists_gaussianH2 (E := E)).choose_spec.1

/-- Almost everywhere, `laplacianCLM gaussianH2` equals `Δ (x ↦ exp (-‖x‖²))`. -/
theorem laplacianCLM_gaussianH2_ae :
    (laplacianCLM (gaussianH2 (E := E)) : E → ℝ) =ᵐ[volume]
      Δ (fun x : E => Real.exp (-‖x‖ ^ 2)) :=
  (exists_gaussianH2 (E := E)).choose_spec.2

/-- The Gaussian witness `gaussianH2` is nonzero on every finite-dimensional inner product space
`E`. -/
theorem gaussianH2_ne_zero : (gaussianH2 (E := E)) ≠ 0 := by
  intro h0
  have hz : (toL2CLM (gaussianH2 (E := E)) : E → ℝ) =ᵐ[volume] 0 := by
    rw [h0, map_zero]
    exact aeEq_of_aeEq_restrict_top (Lp.coeFn_zero ℝ 2 _)
  have hae : (fun x : E => Real.exp (-‖x‖ ^ 2)) =ᵐ[volume] 0 :=
    (toL2CLM_gaussianH2_ae (E := E)).symm.trans hz
  have hvol0 : (volume : Measure E) Set.univ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    convert hae using 2
    ext x; simp
  exact (isOpen_univ.measure_pos (volume : Measure E) Set.univ_nonempty).ne' hvol0

/-- The `H²` norm of the Gaussian witness `gaussianH2` is strictly positive. -/
theorem norm_gaussianH2_pos : 0 < ‖(gaussianH2 (E := E))‖ :=
  norm_pos_iff.mpr gaussianH2_ne_zero

/-- `LaplacianH2Space E` is nontrivial on every finite-dimensional real inner product space `E`,
witnessed by `gaussianH2`. -/
instance : Nontrivial (LaplacianH2Space E) :=
  ⟨⟨gaussianH2, 0, gaussianH2_ne_zero⟩⟩

end LaplacianH2Space

end LaplacianH2Space

end TauCeti
