/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Fourier.Laplacian.Symbol
public import TauCeti.Analysis.Fourier.PhaseGroup
public import TauCeti.Analysis.PDE.Wave.HalfWave

import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# The Klein–Gordon Propagator on `L²`

On a finite-dimensional real inner product space `E` and complex Hilbert space `F`, the free
Klein–Gordon equation `∂ₜ² u - Δ u + m² u = 0` factors in frequency space through the dispersion
relation `ωₘ(ξ) = √(m² + 4π² ‖ξ‖²) = √(m² - TauCeti.laplacianSymbol ξ)` (`kleinGordonSymbol`),
giving the unitary half-Klein–Gordon propagator `exp(i t √(m² - Δ))` (`kleinGordonPropagator`)
on `L²(E, F)` as a strongly continuous unitary one-parameter group (`kleinGordonGroup`).

For states in the domain of `√(m² - Δ)` — namely `u ∈ L²(E, F)` with `ωₘ · 𝓕 u ∈ L²(E, F)` —
`t ↦ kleinGordonPropagator F m t u` is differentiable in `L²(E, F)` with derivative
`i · kleinGordonPropagator F m t (sqrtMassSubLaplacianApply F m u)`. For states in the second-order
domain `ωₘ² · 𝓕 u ∈ L²(E, F)` (in particular for all Schwartz functions), the second time
derivative exists in `L²(E, F)` and satisfies `(∂ₜ² - Δ + m²) u(t) = 0` in tempered distributions.

## Main declarations

* `MeasureTheory.kleinGordonSymbol`: the dispersion relation
  `ξ ↦ √(m² - TauCeti.laplacianSymbol ξ)`.
* `MeasureTheory.Lp.kleinGordonPropagator`, `MeasureTheory.Lp.kleinGordonGroup`: the unitary
  propagator `exp(i t √(m² - Δ))` and its strongly continuous unitary group on `L²(E, F)`.
* `MeasureTheory.Lp.sqrtMassSubLaplacianApply`: the generator multiplier `√(m² - Δ)` on `L²(E, F)`.
* `MeasureTheory.Lp.hasDerivAt_kleinGordonPropagator`: first-order time differentiation on the
  domain of `√(m² - Δ)`.
* `MeasureTheory.Lp.hasDerivAt_deriv_kleinGordonPropagator`,
  `MeasureTheory.Lp.coeFn_fourier_second_deriv_kleinGordonPropagator`,
  `MeasureTheory.Lp.toTemperedDistribution_second_deriv_kleinGordonPropagator`,
  `MeasureTheory.Lp.schwartz_memLp_kleinGordonSymbol_sq`: second-order time differentiation and
  identification of `∂ₜ² u(t)` with `Δ u(t) - m² u(t)` in `𝓢'(E, F)`, proved under standard
  Lean axioms.

## References

* Shirong Chen, Yi C. Huang, Shaozhen Xu, *On the bilinear estimate of Ozawa and Rogers for the
  one-dimensional Klein-Gordon equation and some related lower Jacobian estimates*,
  arXiv:2305.12339 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform Complex
open scoped ENNReal NNReal SchwartzMap Laplacian ComplexInnerProductSpace

namespace MeasureTheory

section Symbol

variable {E : Type*} [NormedAddCommGroup E]

/-- The Klein–Gordon dispersion relation `ξ ↦ √(m² - TauCeti.laplacianSymbol ξ)` for mass
`m : ℝ`, equal pointwise to `√(m² + 4π² ‖ξ‖²)`. -/
def kleinGordonSymbol (m : ℝ) : C(E, ℝ) :=
  ⟨fun ξ ↦ Real.sqrt (m ^ 2 - TauCeti.laplacianSymbol ξ), by fun_prop⟩

@[simp]
theorem kleinGordonSymbol_apply (m : ℝ) (ξ : E) :
    kleinGordonSymbol m ξ = Real.sqrt (m ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
  change Real.sqrt (m ^ 2 - TauCeti.laplacianSymbol ξ) = _
  rw [TauCeti.laplacianSymbol_apply, sub_neg_eq_add]

/-- The Klein–Gordon symbol is everywhere nonnegative. -/
theorem kleinGordonSymbol_nonneg (m : ℝ) (ξ : E) : 0 ≤ kleinGordonSymbol m ξ := by
  rw [kleinGordonSymbol_apply]
  exact Real.sqrt_nonneg _

/-- Squaring the Klein–Gordon symbol recovers `m² - TauCeti.laplacianSymbol ξ`. -/
theorem kleinGordonSymbol_sq (m : ℝ) (ξ : E) :
    kleinGordonSymbol m ξ ^ 2 = m ^ 2 - TauCeti.laplacianSymbol ξ := by
  rw [kleinGordonSymbol_apply, TauCeti.laplacianSymbol_apply, sub_neg_eq_add]
  exact Real.sq_sqrt (by positivity)

/-- At zero mass `m = 0`, the Klein–Gordon symbol equals `TauCeti.sqrtNegLaplacianSymbol`. -/
theorem kleinGordonSymbol_zero :
    (kleinGordonSymbol (E := E) 0 : C(E, ℝ)) = TauCeti.sqrtNegLaplacianSymbol := by
  ext ξ
  rw [kleinGordonSymbol_apply, TauCeti.sqrtNegLaplacianSymbol_apply]
  have hsq : (0 : ℝ) ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Negating the mass parameter leaves the Klein–Gordon symbol unchanged. -/
theorem kleinGordonSymbol_neg_mass (m : ℝ) :
    kleinGordonSymbol (E := E) (-m) = kleinGordonSymbol m := by
  ext ξ
  simp only [kleinGordonSymbol_apply, neg_sq]

/-- If either `m ≠ 0` or `ξ ≠ 0`, the Klein–Gordon symbol is strictly positive at `ξ`. -/
theorem kleinGordonSymbol_pos_of_ne_zero (m : ℝ) {ξ : E} (h : m ≠ 0 ∨ ξ ≠ 0) :
    0 < kleinGordonSymbol m ξ := by
  rw [kleinGordonSymbol_apply, Real.sqrt_pos]
  rcases h with hm | hξ
  · have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    linarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity]
  · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hpi : 0 < Real.pi := Real.pi_pos
    have hterm : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
    linarith [sq_nonneg m]

/-- Scaling behavior of the Klein–Gordon symbol under scalar multiplication in frequency. -/
theorem kleinGordonSymbol_smul [NormedSpace ℝ E] (m c : ℝ) (ξ : E) :
    kleinGordonSymbol m (c • ξ) =
      Real.sqrt (m ^ 2 + c ^ 2 * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
  rw [kleinGordonSymbol_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  ring

end Symbol

namespace Lp

section Propagator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The **half Klein–Gordon propagator** `exp(i t √(m² - Δ))` on `L²(E, F)`, realized as the
phase propagator for the dispersion symbol `kleinGordonSymbol m`. -/
abbrev kleinGordonPropagator (m t : ℝ) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  TauCeti.phasePropagator F (kleinGordonSymbol m) t

/-- Definitional unfolding of `kleinGordonPropagator`. -/
theorem kleinGordonPropagator_def (m t : ℝ) :
    kleinGordonPropagator (E := E) F m t = TauCeti.phasePropagator F (kleinGordonSymbol m) t :=
  rfl

/-- On the Fourier side, `kleinGordonPropagator F m t` multiplies pointwise almost everywhere by
`exp(i t √(m² + 4π² ‖ξ‖²))`. -/
theorem coeFn_fourier_kleinGordonPropagator (m t : ℝ) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (kleinGordonPropagator F m t f) =ᵐ[volume]
      fun ξ ↦ cexp (((t * kleinGordonSymbol m ξ : ℝ) : ℂ) * I) • 𝓕 f ξ := by
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (kleinGordonSymbol m) t f] with ξ hξ
  rw [kleinGordonPropagator_def, hξ, TauCeti.phaseSymbol_apply]

/-- At `t = 0`, the Klein–Gordon propagator is the identity on `L²(E, F)`. -/
theorem kleinGordonPropagator_zero (m : ℝ) :
    kleinGordonPropagator (E := E) F m 0 =
      ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure E)) :=
  TauCeti.phasePropagator_zero (kleinGordonSymbol m)

/-- Group composition law for the Klein–Gordon propagator. -/
theorem kleinGordonPropagator_add (m s t : ℝ) :
    kleinGordonPropagator (E := E) F m (s + t) =
      kleinGordonPropagator F m s ∘L kleinGordonPropagator F m t :=
  TauCeti.phasePropagator_add (kleinGordonSymbol m) s t

/-- Applied form of the group composition law for the Klein–Gordon propagator. -/
theorem kleinGordonPropagator_add_apply (m s t : ℝ) (f : Lp F 2 (volume : Measure E)) :
    kleinGordonPropagator F m (s + t) f =
      kleinGordonPropagator F m s (kleinGordonPropagator F m t f) :=
  TauCeti.phasePropagator_add_apply (kleinGordonSymbol m) s t f

/-- Left-cancellation for opposite times in the Klein–Gordon propagator. -/
theorem kleinGordonPropagator_neg_apply_kleinGordonPropagator_apply (m t : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    kleinGordonPropagator F m (-t) (kleinGordonPropagator F m t f) = f :=
  TauCeti.phasePropagator_neg_apply_phasePropagator_apply (kleinGordonSymbol m) t f

/-- Right-cancellation for opposite times in the Klein–Gordon propagator. -/
theorem kleinGordonPropagator_apply_kleinGordonPropagator_neg_apply (m t : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    kleinGordonPropagator F m t (kleinGordonPropagator F m (-t) f) = f :=
  TauCeti.phasePropagator_apply_phasePropagator_neg_apply (kleinGordonSymbol m) t f

/-- Time reversal negates the phase symbol of the Klein–Gordon propagator. -/
theorem kleinGordonPropagator_neg (m t : ℝ) :
    kleinGordonPropagator (E := E) F m (-t) =
      TauCeti.phasePropagator F (-kleinGordonSymbol m) t :=
  TauCeti.phasePropagator_neg (kleinGordonSymbol m) t

/-- The operator norm of `kleinGordonPropagator F m t` is at most `1`. -/
theorem norm_kleinGordonPropagator_le (m t : ℝ) :
    ‖kleinGordonPropagator (E := E) F m t‖ ≤ 1 :=
  TauCeti.norm_phasePropagator_le (kleinGordonSymbol m) t

/-- The Klein–Gordon propagator preserves the `L²` norm. -/
theorem norm_kleinGordonPropagator_apply (m t : ℝ) (f : Lp F 2 (volume : Measure E)) :
    ‖kleinGordonPropagator F m t f‖ = ‖f‖ :=
  TauCeti.norm_phasePropagator_apply (kleinGordonSymbol m) t f

/-- The Klein–Gordon propagator preserves the `L²` inner product. -/
theorem inner_kleinGordonPropagator_apply (m t : ℝ) (f g : Lp F 2 (volume : Measure E)) :
    ⟪kleinGordonPropagator F m t f, kleinGordonPropagator F m t g⟫ = ⟪f, g⟫ :=
  TauCeti.inner_phasePropagator_apply (kleinGordonSymbol m) t f g

/-- The Hilbert-space adjoint of `kleinGordonPropagator F m t` is the propagator at `-t`. -/
theorem adjoint_kleinGordonPropagator (m t : ℝ) :
    ContinuousLinearMap.adjoint (kleinGordonPropagator (E := E) F m t) =
      kleinGordonPropagator F m (-t) :=
  TauCeti.adjoint_phasePropagator (kleinGordonSymbol m) t

/-- Strong continuity of `t ↦ kleinGordonPropagator F m t f` in `L²(E, F)`. -/
theorem continuous_kleinGordonPropagator_apply (m : ℝ) (f : Lp F 2 (volume : Measure E)) :
    Continuous fun t ↦ kleinGordonPropagator F m t f :=
  TauCeti.continuous_phasePropagator_apply (kleinGordonSymbol m) f

/-- The Klein–Gordon propagator commutes with every bounded `L²` Fourier multiplier. -/
theorem kleinGordonPropagator_comp_fourierMultiplierCLM (m t : ℝ)
    (μ : Lp ℂ ∞ (volume : Measure E)) :
    kleinGordonPropagator F m t ∘L fourierMultiplierCLM F μ =
      fourierMultiplierCLM F μ ∘L kleinGordonPropagator F m t :=
  TauCeti.phasePropagator_comp_fourierMultiplierCLM (kleinGordonSymbol m) t μ

/-- At zero mass `m = 0`, `kleinGordonPropagator F 0 t` equals `TauCeti.halfWavePropagator F t`. -/
theorem kleinGordonPropagator_zero_mass (t : ℝ) :
    kleinGordonPropagator (E := E) F 0 t = TauCeti.halfWavePropagator F t := by
  rw [kleinGordonPropagator_def, TauCeti.halfWavePropagator_def, kleinGordonSymbol_zero]

variable (E) in
/-- The strongly continuous one-parameter group `t ↦ kleinGordonPropagator F m t` on
`L²(E, F)`. -/
def kleinGordonGroup (m : ℝ) :
    TauCeti.Semigroups.StronglyContinuousGroup (Lp F 2 (volume : Measure E)) :=
  TauCeti.phaseGroup E F (kleinGordonSymbol m)

/-- Applying `kleinGordonGroup E F m t` agrees with `kleinGordonPropagator F m t`. -/
@[simp]
theorem kleinGordonGroup_apply (m t : ℝ) (f : Lp F 2 (volume : Measure E)) :
    kleinGordonGroup E F m t f = kleinGordonPropagator F m t f :=
  TauCeti.phaseGroup_apply (kleinGordonSymbol m) t f

/-- The Klein–Gordon strongly continuous group is unitary. -/
theorem isUnitary_kleinGordonGroup (m : ℝ) : (kleinGordonGroup E F m).IsUnitary :=
  TauCeti.isUnitary_phaseGroup (kleinGordonSymbol m)

end Propagator

section Differentiation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The operator `√(m² - Δ)` acting on `L²(E, F)` via multiplication by `kleinGordonSymbol m`
on the Fourier side when `ωₘ · 𝓕 u ∈ L²(E, F)`, and `0` otherwise. -/
def sqrtMassSubLaplacianApply (m : ℝ) (u : Lp F 2 (volume : Measure E)) :
    Lp F 2 (volume : Measure E) :=
  let := Classical.propDecidable
  if h : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)
  then (Lp.fourierTransformₗᵢ E F).symm (h.toLp _)
  else 0

variable {F}

/-- Fourier transform of `sqrtMassSubLaplacianApply F m u` when `ωₘ · 𝓕 u ∈ L²(E, F)`. -/
theorem fourier_sqrtMassSubLaplacianApply_of_memLp {m : ℝ} {u : Lp F 2 (volume : Measure E)}
    (hu : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    𝓕 (sqrtMassSubLaplacianApply F m u) = hu.toLp _ := by
  classical
  change (Lp.fourierTransformₗᵢ E F) (sqrtMassSubLaplacianApply F m u) = hu.toLp _
  unfold sqrtMassSubLaplacianApply
  dsimp only
  split_ifs with h
  · exact (Lp.fourierTransformₗᵢ E F).apply_symm_apply _
  · exact False.elim (h hu)

/-- Almost-everywhere Fourier-side formula for `sqrtMassSubLaplacianApply F m u` when
`ωₘ · 𝓕 u ∈ L²(E, F)`. -/
theorem coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp {m : ℝ}
    {u : Lp F 2 (volume : Measure E)}
    (hu : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    (𝓕 (sqrtMassSubLaplacianApply F m u) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  rw [fourier_sqrtMassSubLaplacianApply_of_memLp hu]
  exact hu.coeFn_toLp

/-- Second-order frequency integrability `ωₘ² · 𝓕 u ∈ L²` implies first-order frequency
integrability `ωₘ · 𝓕 u ∈ L²`. -/
theorem memLp_kleinGordonSymbol_of_memLp_sq {m : ℝ} {u : Lp F 2 (volume : Measure E)}
    (hu₂ : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) volume :=
    (Complex.continuous_ofReal.comp
      (kleinGordonSymbol m).continuous).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hdom : MemLp (fun ξ : E ↦ ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ +
      ‖((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
        (𝓕 u : Lp F 2 (volume : Measure E)) ξ‖) 2 (volume : Measure E) :=
    (Lp.memLp (𝓕 u)).norm.add hu₂.norm
  refine hdom.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  have hω : 0 ≤ kleinGordonSymbol m ξ := kleinGordonSymbol_nonneg m ξ
  have hle : kleinGordonSymbol m ξ ≤ 1 + kleinGordonSymbol m ξ ^ 2 := by
    rcases le_or_gt (kleinGordonSymbol m ξ) 1 with h1 | h1
    · linarith [sq_nonneg (kleinGordonSymbol m ξ)]
    · have hsq : kleinGordonSymbol m ξ ≤ kleinGordonSymbol m ξ ^ 2 := by
        nlinarith [sq_nonneg (kleinGordonSymbol m ξ - 1)]
      linarith
  calc ‖((kleinGordonSymbol m ξ : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ‖
      = kleinGordonSymbol m ξ * ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hω]
    _ ≤ (1 + kleinGordonSymbol m ξ ^ 2) * ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ := by
          gcongr
    _ = ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ +
          ‖((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖cexp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hder (r : ℝ) : HasDerivAt (fun x : ℝ ↦ cexp ((x : ℂ) * I))
      (I * cexp ((r : ℂ) * I)) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * I) I r := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).mul_const I
    simpa [mul_comm] using h1.cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun r _ ↦ hder r) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun r : ℝ ↦ I * cexp ((r : ℂ) * I)) (a := 0) (b := θ)
    fun r _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_phaseSymbol_kg_sub_one_le (m h : ℝ) (ξ : E) :
    ‖TauCeti.phaseSymbol (kleinGordonSymbol m) h ξ - 1‖ ≤ |h| * kleinGordonSymbol m ξ := by
  rw [TauCeti.phaseSymbol_apply]
  refine (norm_exp_ofReal_mul_I_sub_one_le _).trans_eq ?_
  rw [abs_mul, abs_of_nonneg (kleinGordonSymbol_nonneg m ξ)]

private theorem memLp_kg_propagator_apply {m : ℝ} {u : Lp F 2 (volume : Measure E)}
    (hu : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) (t : ℝ) :
    MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 (kleinGordonPropagator F m t u) : Lp F 2 (volume : Measure E)) ξ)
      2 (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
        (𝓕 (kleinGordonPropagator F m t u) : Lp F 2 (volume : Measure E)) ξ) volume :=
    (Complex.continuous_ofReal.comp
      (kleinGordonSymbol m).continuous).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  refine hu.of_le hmeas ?_
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (kleinGordonSymbol m) t u] with ξ hξ
  change ‖((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 (TauCeti.phasePropagator F (kleinGordonSymbol m) t u) :
        Lp F 2 (volume : Measure E)) ξ‖ ≤ _
  rw [hξ, norm_smul, norm_smul, norm_smul, TauCeti.norm_phaseSymbol, one_mul]

/-- Commutation of `kleinGordonPropagator F m t` and `sqrtMassSubLaplacianApply F m` on the
domain of `√(m² - Δ)`. -/
theorem kleinGordonPropagator_sqrtMassSubLaplacianApply {m : ℝ} (t : ℝ)
    {u : Lp F 2 (volume : Measure E)}
    (hu : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    kleinGordonPropagator F m t (sqrtMassSubLaplacianApply F m u) =
      sqrtMassSubLaplacianApply F m (kleinGordonPropagator F m t u) := by
  have hv_hu := memLp_kg_propagator_apply hu t
  apply (Lp.fourierTransformₗᵢ E F).injective
  change 𝓕 (TauCeti.phasePropagator F (kleinGordonSymbol m) t (sqrtMassSubLaplacianApply F m u)) =
    𝓕 (sqrtMassSubLaplacianApply F m (TauCeti.phasePropagator F (kleinGordonSymbol m) t u))
  apply Lp.ext
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (kleinGordonSymbol m) t
      (sqrtMassSubLaplacianApply F m u),
    coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp hu,
    coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp hv_hu,
    TauCeti.coeFn_fourier_phasePropagator (kleinGordonSymbol m) t u] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasDerivAt_phaseSymbol_kg (m : ℝ) (ξ : E) :
    HasDerivAt (fun r : ℝ ↦ TauCeti.phaseSymbol (kleinGordonSymbol m) r ξ)
      (I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)) 0 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r * kleinGordonSymbol m ξ) (kleinGordonSymbol m ξ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (kleinGordonSymbol m ξ)
  have hlin : HasDerivAt (fun r : ℝ ↦ (((r * kleinGordonSymbol m ξ : ℝ) : ℂ) * I))
      (((kleinGordonSymbol m ξ : ℝ) : ℂ) * I) 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const I
  have hexp := hlin.cexp
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hexp
  simpa [TauCeti.phaseSymbol_apply, mul_comm] using hexp

private theorem coeFn_fourier_slope_kleinGordonPropagator (m h : ℝ)
    (v : Lp F 2 (volume : Measure E)) :
    (𝓕 (h⁻¹ • (kleinGordonPropagator F m h v - v)) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((h : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) h ξ - 1)) •
        (𝓕 v : Lp F 2 (volume : Measure E)) ξ := by
  have hf1 : (𝓕 (h⁻¹ • (kleinGordonPropagator F m h v - v)) : Lp F 2 (volume : Measure E)) =
      (h : ℂ)⁻¹ • (𝓕 (kleinGordonPropagator F m h v) - 𝓕 v : Lp F 2 (volume : Measure E)) := by
    rw [← algebraMap_smul ℂ h⁻¹]
    change (Lp.fourierTransformₗᵢ E F) (algebraMap ℝ ℂ h⁻¹ • (kleinGordonPropagator F m h v - v)) =
      (h : ℂ)⁻¹ • ((Lp.fourierTransformₗᵢ E F) (kleinGordonPropagator F m h v) -
        (Lp.fourierTransformₗᵢ E F) v)
    rw [map_smul, map_sub, Complex.coe_algebraMap, Complex.ofReal_inv]
  rw [hf1]
  filter_upwards [Lp.coeFn_smul ((h : ℂ)⁻¹) (𝓕 (kleinGordonPropagator F m h v) - 𝓕 v :
      Lp F 2 (volume : Measure E)),
    Lp.coeFn_sub (𝓕 (kleinGordonPropagator F m h v) : Lp F 2 (volume : Measure E)) (𝓕 v),
    TauCeti.coeFn_fourier_phasePropagator (kleinGordonSymbol m) h v] with ξ hsm hsub hp
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, kleinGordonPropagator_def, hp, smul_sub,
    smul_smul, ← sub_smul]
  congr 1
  ring

variable (F) in
/-- **First-order time differentiation** of the Klein–Gordon propagator: if `ωₘ · 𝓕 u ∈ L²`,
then `s ↦ exp(i s √(m² - Δ)) u` is differentiable in `L²(E, F)` at every `t : ℝ` with
derivative `i · exp(i t √(m² - Δ)) (√(m² - Δ) u)`. -/
theorem hasDerivAt_kleinGordonPropagator {m : ℝ} (t : ℝ) {u : Lp F 2 (volume : Measure E)}
    (hu : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    HasDerivAt (fun s : ℝ ↦ kleinGordonPropagator F m s u)
      (I • kleinGordonPropagator F m t (sqrtMassSubLaplacianApply F m u)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, kleinGordonPropagator_sqrtMassSubLaplacianApply t hu]
  set v : Lp F 2 (volume : Measure E) := kleinGordonPropagator F m t u
  have hv_hu : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 v : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E) :=
    memLp_kg_propagator_apply hu t
  have hshift : (fun h : ℝ ↦ h⁻¹ • (kleinGordonPropagator F m (t + h) u - v)) =
      fun h : ℝ ↦ h⁻¹ • (kleinGordonPropagator F m h v - v) := by
    ext1 h
    rw [show t + h = h + t by ring, kleinGordonPropagator_add_apply]
  rw [hshift, tendsto_iff_seq_tendsto]
  intro τ hτ
  refine (Lp.fourierTransformₗᵢ E F).isometry.tendsto_nhds_iff.mpr ?_
  change Tendsto (fun n ↦ 𝓕 ((τ n)⁻¹ • (kleinGordonPropagator F m (τ n) v - v)))
    atTop (𝓝 (𝓕 (I • sqrtMassSubLaplacianApply F m v)))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp)
    (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable _) hv_hu (C := 2) ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [coeFn_fourier_slope_kleinGordonPropagator m (τ n) v,
      Lp.coeFn_smul I (𝓕 (sqrtMassSubLaplacianApply F m v) : Lp F 2 (volume : Measure E)),
      coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp hv_hu] with ξ hslope hsm hsq
    have hcoeff : ‖(τ n : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1)‖ ≤
        kleinGordonSymbol m ξ := by
      rcases eq_or_ne (τ n) 0 with h0 | hne
      · simp [h0]
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        calc |τ n|⁻¹ * ‖TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1‖
            ≤ |τ n|⁻¹ * (|τ n| * kleinGordonSymbol m ξ) := by
                gcongr
                exact norm_phaseSymbol_kg_sub_one_le m (τ n) ξ
          _ = kleinGordonSymbol m ξ := by
                have habs : |τ n| ≠ 0 := abs_ne_zero.2 hne
                field_simp [habs]
    have hI : (𝓕 (I • sqrtMassSubLaplacianApply F m v) : Lp F 2 (volume : Measure E)) =
        I • 𝓕 (sqrtMassSubLaplacianApply F m v) :=
      (Lp.fourierTransformₗᵢ E F).map_smul I _
    rw [← hI] at hsm
    rw [hslope, hsm, Pi.smul_apply, hsq, smul_smul, ← sub_smul, eNorm_smul]
    have hsub_le :
        ‖((τ n : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1) -
            I * ((kleinGordonSymbol m ξ : ℝ) : ℂ))‖ₑ ≤
          ((2 : ℝ≥0) : ℝ≥0∞) * ‖((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      have hreal :
          ‖(τ n : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1) -
              I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ ≤
            2 * ‖((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ := by
        calc ‖(τ n : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1) -
                I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)‖
            ≤ ‖(τ n : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1)‖ +
                ‖I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ ≤ kleinGordonSymbol m ξ + kleinGordonSymbol m ξ := by
                have hI_norm :
                    ‖I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ = kleinGordonSymbol m ξ := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_of_nonneg (kleinGordonSymbol_nonneg m ξ)]
                rw [hI_norm]
                linarith
          _ = 2 * ‖((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg (kleinGordonSymbol_nonneg m ξ)]
                ring
      calc ENNReal.ofReal
              ‖(τ n : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1) -
                I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)‖
          ≤ ENNReal.ofReal (2 * ‖((kleinGordonSymbol m ξ : ℝ) : ℂ)‖) :=
              ENNReal.ofReal_le_ofReal hreal
        _ = ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ := by
              rw [ENNReal.ofReal_mul (by norm_num)]
              simp
    calc ‖((τ n : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1) -
            I * ((kleinGordonSymbol m ξ : ℝ) : ℂ))‖ₑ *
            ‖(𝓕 v : Lp F 2 (volume : Measure E)) ξ‖ₑ
        ≤ (((2 : ℝ≥0) : ℝ≥0∞) * ‖((kleinGordonSymbol m ξ : ℝ) : ℂ)‖ₑ) *
            ‖(𝓕 v : Lp F 2 (volume : Measure E)) ξ‖ₑ := by gcongr
      _ = ((2 : ℝ≥0) : ℝ≥0∞) *
            ‖((kleinGordonSymbol m ξ : ℝ) : ℂ) • (𝓕 v : Lp F 2 (volume : Measure E)) ξ‖ₑ := by
          rw [eNorm_smul, mul_assoc]
  · filter_upwards [ae_all_iff.2 fun n ↦ coeFn_fourier_slope_kleinGordonPropagator m (τ n) v,
      Lp.coeFn_smul I (𝓕 (sqrtMassSubLaplacianApply F m v) : Lp F 2 (volume : Measure E)),
      coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp hv_hu] with ξ hslope hsm hsq
    have hI : (𝓕 (I • sqrtMassSubLaplacianApply F m v) : Lp F 2 (volume : Measure E)) =
        I • 𝓕 (sqrtMassSubLaplacianApply F m v) :=
      (Lp.fourierTransformₗᵢ E F).map_smul I _
    rw [← hI] at hsm
    have hg : (𝓕 (I • sqrtMassSubLaplacianApply F m v) : Lp F 2 (volume : Measure E)) ξ =
        (I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)) • (𝓕 v : Lp F 2 (volume : Measure E)) ξ := by
      rw [hsm, Pi.smul_apply, hsq, smul_smul]
    rw [hg]
    have hlim_slope :
        Tendsto (fun n ↦ ((τ n : ℂ)⁻¹ *
            (TauCeti.phaseSymbol (kleinGordonSymbol m) (τ n) ξ - 1)) •
          (𝓕 v : Lp F 2 (volume : Measure E)) ξ)
          atTop (𝓝 ((I * ((kleinGordonSymbol m ξ : ℝ) : ℂ)) •
            (𝓕 v : Lp F 2 (volume : Measure E)) ξ)) := by
      have hder := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_phaseSymbol_kg m ξ)
      have hslope_c : Tendsto
          (fun r : ℝ ↦ (r : ℂ)⁻¹ * (TauCeti.phaseSymbol (kleinGordonSymbol m) r ξ - 1))
          (𝓝[≠] 0) (𝓝 (I * ((kleinGordonSymbol m ξ : ℝ) : ℂ))) := by
        simpa [zero_add, Complex.real_smul, Complex.ofReal_inv, TauCeti.phaseSymbol_zero] using hder
      exact (hslope_c.comp hτ).smul_const _
    exact hlim_slope.congr fun n ↦ (hslope n).symm

private theorem memLp_kg_sqrt_apply {m : ℝ} {u : Lp F 2 (volume : Measure E)}
    (hu₂ : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ : ℝ) : ℂ) •
      (𝓕 (sqrtMassSubLaplacianApply F m u) : Lp F 2 (volume : Measure E)) ξ)
      2 (volume : Measure E) := by
  have hu₁ := memLp_kleinGordonSymbol_of_memLp_sq hu₂
  refine hu₂.ae_eq ?_
  filter_upwards [coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp hu₁] with ξ hξ
  rw [hξ, smul_smul, ← Complex.ofReal_mul, ← sq]

/-- **Second-order time differentiation** of the Klein–Gordon propagator: if `ωₘ² · 𝓕 u ∈ L²`,
then `r ↦ deriv (fun s ↦ kleinGordonPropagator F m s u) r` is differentiable in `L²(E, F)` at
every `t : ℝ` with derivative `-kleinGordonPropagator F m t (√(m² - Δ) (√(m² - Δ) u))`. -/
theorem hasDerivAt_deriv_kleinGordonPropagator {m : ℝ} (t : ℝ) {u : Lp F 2 (volume : Measure E)}
    (hu₂ : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    HasDerivAt (fun r : ℝ ↦ deriv (fun s : ℝ ↦ kleinGordonPropagator F m s u) r)
      (-kleinGordonPropagator F m t
        (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u))) t := by
  have hu₁ := memLp_kleinGordonSymbol_of_memLp_sq hu₂
  have hsq := memLp_kg_sqrt_apply hu₂
  have hderiv_eq : (fun r : ℝ ↦ deriv (fun s : ℝ ↦ kleinGordonPropagator F m s u) r) =
      fun r : ℝ ↦ I • kleinGordonPropagator F m r (sqrtMassSubLaplacianApply F m u) := by
    ext1 r
    exact (hasDerivAt_kleinGordonPropagator F r hu₁).deriv
  rw [hderiv_eq]
  have hbase := hasDerivAt_kleinGordonPropagator F t hsq
  have hL : HasDerivAt
      (fun r : ℝ ↦ ((ContinuousLinearMap.lsmul ℂ ℂ
        (E := Lp F 2 (volume : Measure E)) I).restrictScalars ℝ)
        (kleinGordonPropagator F m r (sqrtMassSubLaplacianApply F m u)))
      (((ContinuousLinearMap.lsmul ℂ ℂ
        (E := Lp F 2 (volume : Measure E)) I).restrictScalars ℝ)
        (I • kleinGordonPropagator F m t
          (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u)))) t :=
    ((ContinuousLinearMap.lsmul ℂ ℂ
      (E := Lp F 2 (volume : Measure E)) I).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hbase
  have hval : ((ContinuousLinearMap.lsmul ℂ ℂ
      (E := Lp F 2 (volume : Measure E)) I).restrictScalars ℝ)
      (I • kleinGordonPropagator F m t
        (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u))) =
      -kleinGordonPropagator F m t
        (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u)) := by
    simp [smul_smul, Complex.I_mul_I]
  simpa [hval] using hL

/-- On the Fourier side, the second time derivative of `kleinGordonPropagator F m t u` multiplies
pointwise almost everywhere by `-(m² + 4π² ‖ξ‖²) = -(kleinGordonSymbol m ξ)²`. -/
theorem coeFn_fourier_second_deriv_kleinGordonPropagator {m : ℝ} (t : ℝ)
    {u : Lp F 2 (volume : Measure E)}
    (hu₂ : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    (𝓕 (deriv (fun r : ℝ ↦ deriv (fun s : ℝ ↦ kleinGordonPropagator F m s u) r) t) :
        Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ -((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
        (𝓕 (kleinGordonPropagator F m t u) : Lp F 2 (volume : Measure E)) ξ := by
  have hu₁ := memLp_kleinGordonSymbol_of_memLp_sq hu₂
  have hsq := memLp_kg_sqrt_apply hu₂
  rw [(hasDerivAt_deriv_kleinGordonPropagator t hu₂).deriv]
  have hneg : (𝓕 (-kleinGordonPropagator F m t
      (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u))) :
      Lp F 2 (volume : Measure E)) =
      -(𝓕 (kleinGordonPropagator F m t
        (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u))) :
        Lp F 2 (volume : Measure E)) :=
    (Lp.fourierTransformₗᵢ E F).map_neg _
  rw [hneg]
  filter_upwards [Lp.coeFn_neg (𝓕 (kleinGordonPropagator F m t
      (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u))) :
      Lp F 2 (volume : Measure E)),
    TauCeti.coeFn_fourier_phasePropagator (kleinGordonSymbol m) t
      (sqrtMassSubLaplacianApply F m (sqrtMassSubLaplacianApply F m u)),
    coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp hsq,
    coeFn_fourier_sqrtMassSubLaplacianApply_of_memLp hu₁,
    TauCeti.coeFn_fourier_phasePropagator (kleinGordonSymbol m) t u] with ξ hfn h1 h2 h3 h4
  rw [hfn, Pi.neg_apply, kleinGordonPropagator_def, h1, h2, h3, h4, neg_smul]
  rw [smul_comm (TauCeti.phaseSymbol (kleinGordonSymbol m) t ξ)
      ((kleinGordonSymbol m ξ : ℝ) : ℂ),
    smul_comm (TauCeti.phaseSymbol (kleinGordonSymbol m) t ξ)
      ((kleinGordonSymbol m ξ : ℝ) : ℂ),
    smul_smul, ← Complex.ofReal_mul, ← sq]

/-- **Klein–Gordon PDE in tempered distributions**: for `u ∈ L²(E, F)` with `ωₘ² · 𝓕 u ∈ L²`,
the second time derivative of `t ↦ kleinGordonPropagator F m t u` coincides in `𝓢'(E, F)` with
`Δ (kleinGordonPropagator F m t u) - m² • kleinGordonPropagator F m t u`. -/
theorem toTemperedDistribution_second_deriv_kleinGordonPropagator {m : ℝ} (t : ℝ)
    {u : Lp F 2 (volume : Measure E)}
    (hu₂ : MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 (volume : Measure E)) :
    ((deriv (fun r : ℝ ↦ deriv (fun s : ℝ ↦ kleinGordonPropagator F m s u) r) t :
        Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      Δ ((kleinGordonPropagator F m t u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) -
        (m ^ 2 : ℂ) • ((kleinGordonPropagator F m t u : Lp F 2 (volume : Measure E)) : 𝓢'(E,
          F)) := by
  set w : Lp F 2 (volume : Measure E) :=
    deriv (fun r : ℝ ↦ deriv (fun s : ℝ ↦ kleinGordonPropagator F m s u) r) t
  set v : Lp F 2 (volume : Measure E) := kleinGordonPropagator F m t u
  set g : E → ℂ := fun ξ ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by fun_prop
  have hg_sq : ∀ ξ : E, ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) = g ξ := fun ξ ↦ by
    rw [kleinGordonSymbol_sq, TauCeti.laplacianSymbol_apply]
    congr 1
    ring
  have hsmul_eq :
      ((𝓕 (-w) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
        TemperedDistribution.smulLeftCLM F g ((𝓕 v : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.smulLeftCLM_toTemperedDistribution_apply hg (𝓕 v) φ]
    refine integral_congr_ae ?_
    have hneg_f : (𝓕 (-w) : Lp F 2 (volume : Measure E)) = -(𝓕 w : Lp F 2 (volume : Measure E)) :=
      (Lp.fourierTransformₗᵢ E F).map_neg w
    rw [hneg_f]
    filter_upwards [Lp.coeFn_neg (𝓕 w : Lp F 2 (volume : Measure E)),
      coeFn_fourier_second_deriv_kleinGordonPropagator t hu₂] with ξ h1 h2
    rw [h1, Pi.neg_apply, h2, neg_smul, neg_neg, hg_sq]
  have hneg_dist : ((-w : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      -Δ (v : 𝓢'(E, F)) + (m ^ 2 : ℝ) • (v : 𝓢'(E, F)) := by
    rw [TemperedDistribution.neg_laplacian_add_smul_eq_fourierMultiplierCLM (m ^ 2) (v : 𝓢'(E, F)),
      TemperedDistribution.fourierMultiplierCLM_apply, Lp.fourier_toTemperedDistribution_eq v,
      ← hsmul_eq, ← Lp.fourier_toTemperedDistribution_eq (-w),
      FourierTransform.fourierInv_fourier_eq]
  rw [Lp.toTemperedDistribution_neg] at hneg_dist
  have hreal_smul : (m ^ 2 : ℝ) • (v : 𝓢'(E, F)) = (m ^ 2 : ℂ) • (v : 𝓢'(E, F)) := by
    rw [← Complex.coe_smul]
    simp
  rw [hreal_smul] at hneg_dist
  have hsub := congrArg Neg.neg hneg_dist
  simpa [neg_add_rev, sub_eq_add_neg, add_comm] using hsub

/-- Every Schwartz function `φ : 𝓢(E, F)` lies in the second-order Klein–Gordon frequency
domain `ωₘ² · 𝓕 φ ∈ L²(E, F)`. -/
theorem schwartz_memLp_kleinGordonSymbol_sq (m : ℝ) (φ : 𝓢(E, F)) :
    MemLp (fun ξ : E ↦ ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) •
      (𝓕 (φ.toLp 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ)
      2 (volume : Measure E) := by
  let g : E → ℂ := fun ξ ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by fun_prop
  have hg_sq : ∀ ξ : E, ((kleinGordonSymbol m ξ ^ 2 : ℝ) : ℂ) = g ξ := fun ξ ↦ by
    rw [kleinGordonSymbol_sq, TauCeti.laplacianSymbol_apply]
    congr 1
    ring
  refine ((SchwartzMap.smulLeftCLM F g (𝓕 φ)).memLp 2 (by norm_num) volume).ae_eq ?_
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 φ).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, hξ, hg_sq]

end Differentiation

end Lp

end MeasureTheory
