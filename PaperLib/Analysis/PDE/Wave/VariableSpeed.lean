/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Scalar Divergence-Form Wave Equations with Variable Coefficients

Foundational theory of the scalar divergence-form variable-coefficient wave equation on a
finite-dimensional real inner product space `E`:
$$\partial_t^2 u(t, x) - \mathrm{div}\bigl(K(x)\,\nabla u(t, x)\bigr) = F(t, x).$$

1. **Canonical Operators, Energy Functionals, and Solution Predicates**:
   `VariableWave.timeDeriv`, `VariableWave.divWaveOp`, `VariableWave.waveEnergyDensity`,
   `VariableWave.waveEnergy`, `VariableWave.localWaveEnergy`,
   `VariableWave.IsClassicalWaveSolution`, and `VariableWave.IsClassicalWaveCauchy`.
2. **Spacetime Regularity, Continuity, and Commutation**:
   commutation of `timeDeriv` with spatial `fderiv` and `∇` (`ContDiff ℝ 2`), pointwise
   expansion `divWaveOp K u x = ⟪∇ K x, ∇ u x⟫_ℝ + K x * Δ u x`, joint continuity of
   `divWaveOp K (u ·)` and `waveEnergyDensity`, and pointwise time differentiation of energy
   density.
3. **Boundary-Free Green Identities and Energy Balance**:
   integration by parts `VariableWave.integral_mul_divWaveOp_eq` and
   `VariableWave.integral_mul_divWaveOp_mul_cutoff`, the inhomogeneous energy identity
   `VariableWave.waveEnergy_add_forcing_eq`, and homogeneous energy conservation
   `VariableWave.waveEnergy_eq_initial`.
4. **Time Antiderivative**:
   `VariableWave.timeAntideriv` (`∫ s in 0..t, u s x`), `C²` regularity preservation,
   inhomogeneous PDE resolution `u₁`, and the energy identity
   `VariableWave.waveEnergy_timeAntideriv_eq`.

## Main declarations

- `VariableWave.timeDeriv`, `VariableWave.divWaveOp`, `VariableWave.waveEnergyDensity`,
  `VariableWave.waveEnergy`, `VariableWave.localWaveEnergy`
- `VariableWave.IsClassicalWaveSolution`, `VariableWave.IsClassicalWaveCauchy`
- `VariableWave.divWaveOp_eq_inner_add_mul_laplacian`,
  `VariableWave.integral_mul_divWaveOp_eq`,
  `VariableWave.integral_mul_divWaveOp_mul_cutoff`
- `VariableWave.waveEnergy_add_forcing_eq`, `VariableWave.waveEnergy_eq_initial`
- `VariableWave.timeAntideriv`, `VariableWave.isClassicalWaveSolution_timeAntideriv`,
  `VariableWave.waveEnergy_timeAntideriv_eq`

## References

* Ryo Ikehata, *Local energy decay for 2-D wave equations with variable coefficients*,
  arXiv:2509.13640 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace VariableWave

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff Gradient Interval RealInnerProductSpace

section Operators

variable {E : Type*}

/-- Pointwise time derivative `∂ₜu(t, x)` of a scalar spacetime field `u : ℝ → E → ℝ`. -/
@[expose]
def timeDeriv (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ u s x) t

theorem timeDeriv_def (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t :=
  rfl

@[simp, grind =]
theorem timeDeriv_zero (t : ℝ) (x : E) :
    timeDeriv (0 : ℝ → E → ℝ) t x = 0 := by
  simp [timeDeriv]

@[simp, grind =]
theorem timeDeriv_zero_fun (t : ℝ) :
    timeDeriv (0 : ℝ → E → ℝ) t = 0 :=
  funext fun x ↦ timeDeriv_zero t x

theorem timeDeriv_const (v : E → ℝ) (t : ℝ) (x : E) :
    timeDeriv (fun _ ↦ v) t x = 0 := by
  simp [timeDeriv]

theorem timeDeriv_neg (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv (-u) t x = -timeDeriv u t x := by
  simp [timeDeriv]

theorem timeDeriv_const_smul (c : ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv (c • u) t x = c * timeDeriv u t x := by
  simp [timeDeriv, smul_eq_mul]

theorem timeDeriv_add {u v : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    timeDeriv (u + v) t x = timeDeriv u t x + timeDeriv v t x := by
  simp only [timeDeriv, Pi.add_apply]
  exact deriv_add hu hv

theorem timeDeriv_sub {u v : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    timeDeriv (u - v) t x = timeDeriv u t x - timeDeriv v t x := by
  simp only [timeDeriv, Pi.sub_apply]
  exact deriv_sub hu hv

theorem hasDerivAt_timeDeriv {u : ℝ → E → ℝ} {t : ℝ} {x : E} {v : ℝ}
    (h : HasDerivAt (fun s ↦ u s x) v t) :
    timeDeriv u t x = v :=
  h.deriv

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Spatial divergence-form wave operator `div (K(x) ∇ u(x))`. -/
@[expose]
def divWaveOp (K u : E → ℝ) (x : E) : ℝ :=
  pointwiseDiv (fun y ↦ K y • ∇ u y) x

theorem divWaveOp_def (K u : E → ℝ) (x : E) :
    divWaveOp K u x = pointwiseDiv (fun y ↦ K y • ∇ u y) x :=
  rfl

@[simp, grind =]
theorem divWaveOp_zero_right (K : E → ℝ) (x : E) :
    divWaveOp K (0 : E → ℝ) x = 0 := by
  simp [divWaveOp]

@[simp, grind =]
theorem divWaveOp_zero_left (u : E → ℝ) (x : E) :
    divWaveOp (0 : E → ℝ) u x = 0 := by
  simp [divWaveOp]

/-- Pointwise scalar wave energy density `(1 / 2) * (v(x)^2 + K(x) * ‖∇ u(x)‖^2)`. -/
@[expose]
def waveEnergyDensity (K u v : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * (v x ^ 2 + K x * ‖∇ u x‖ ^ 2)

theorem waveEnergyDensity_def (K u v : E → ℝ) (x : E) :
    waveEnergyDensity K u v x = (1 / 2 : ℝ) * (v x ^ 2 + K x * ‖∇ u x‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem waveEnergyDensity_zero (K : E → ℝ) (x : E) :
    waveEnergyDensity K (0 : E → ℝ) 0 x = 0 := by
  simp [waveEnergyDensity]

theorem waveEnergyDensity_neg (K u v : E → ℝ) (x : E) :
    waveEnergyDensity K (-u) (-v) x = waveEnergyDensity K u v x := by
  have hgrad : ∇ (-u) x = -∇ u x := TauCeti.gradient_neg
  simp [waveEnergyDensity, hgrad]

theorem waveEnergyDensity_nonneg {K : E → ℝ} {u v : E → ℝ} {x : E} (hK : 0 ≤ K x) :
    0 ≤ waveEnergyDensity K u v x := by
  rw [waveEnergyDensity_def]
  positivity

/-- Total scalar wave energy `∫ x, waveEnergyDensity K (u t) (timeDeriv u t) x ∂μ`. -/
@[expose]
def waveEnergy [MeasurableSpace E] (μ : Measure E) (K : E → ℝ) (u : ℝ → E → ℝ) (t : ℝ) : ℝ :=
  ∫ x, waveEnergyDensity K (u t) (timeDeriv u t) x ∂μ

theorem waveEnergy_def [MeasurableSpace E] (μ : Measure E) (K : E → ℝ) (u : ℝ → E → ℝ)
    (t : ℝ) :
    waveEnergy μ K u t = ∫ x, waveEnergyDensity K (u t) (timeDeriv u t) x ∂μ :=
  rfl

@[simp, grind =]
theorem waveEnergy_zero [MeasurableSpace E] (μ : Measure E) (K : E → ℝ) (t : ℝ) :
    waveEnergy μ K (0 : ℝ → E → ℝ) t = 0 := by
  simp [waveEnergy]

theorem waveEnergy_nonneg [MeasurableSpace E] (μ : Measure E) {K : E → ℝ}
    (hK : ∀ x, 0 ≤ K x) (u : ℝ → E → ℝ) (t : ℝ) :
    0 ≤ waveEnergy μ K u t :=
  integral_nonneg fun x ↦ waveEnergyDensity_nonneg (hK x)

/-- Localized scalar wave energy on `closedBall 0 R`. -/
@[expose]
def localWaveEnergy [MeasurableSpace E] (μ : Measure E) (K : E → ℝ) (u : ℝ → E → ℝ)
    (R t : ℝ) : ℝ :=
  ∫ x in Metric.closedBall (0 : E) R, waveEnergyDensity K (u t) (timeDeriv u t) x ∂μ

theorem localWaveEnergy_def [MeasurableSpace E] (μ : Measure E) (K : E → ℝ) (u : ℝ → E → ℝ)
    (R t : ℝ) :
    localWaveEnergy μ K u R t =
      ∫ x in Metric.closedBall (0 : E) R, waveEnergyDensity K (u t) (timeDeriv u t) x ∂μ :=
  rfl

@[simp, grind =]
theorem localWaveEnergy_zero [MeasurableSpace E] (μ : Measure E) (K : E → ℝ) (R t : ℝ) :
    localWaveEnergy μ K (0 : ℝ → E → ℝ) R t = 0 := by
  simp [localWaveEnergy]

theorem localWaveEnergy_nonneg [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    {K : E → ℝ} (hK : ∀ x, 0 ≤ K x) (u : ℝ → E → ℝ) (R t : ℝ) :
    0 ≤ localWaveEnergy μ K u R t :=
  setIntegral_nonneg measurableSet_closedBall fun x _ ↦ waveEnergyDensity_nonneg (hK x)

theorem localWaveEnergy_le_waveEnergy [MeasurableSpace E] {μ : Measure E} {K : E → ℝ}
    (hK : ∀ x, 0 ≤ K x) {u : ℝ → E → ℝ} {R t : ℝ}
    (hint : Integrable (fun x ↦ waveEnergyDensity K (u t) (timeDeriv u t) x) μ) :
    localWaveEnergy μ K u R t ≤ waveEnergy μ K u t :=
  setIntegral_le_integral hint (.of_forall fun x ↦ waveEnergyDensity_nonneg (hK x))

/-- A classical `C²` spacetime solution of `∂ₜ² u - div (K ∇ u) = F` on `(0, ∞) × E`. -/
@[expose]
def IsClassicalWaveSolution (K : E → ℝ) (F u : ℝ → E → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧
    ∀ t, 0 < t → ∀ x, timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = F t x

@[grind =]
theorem isClassicalWaveSolution_iff (K : E → ℝ) (F u : ℝ → E → ℝ) :
    IsClassicalWaveSolution K F u ↔
      ContDiff ℝ 2 (Function.uncurry u) ∧
        ∀ t, 0 < t → ∀ x, timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = F t x :=
  Iff.rfl

alias isClassicalWaveSolution_def := isClassicalWaveSolution_iff

theorem IsClassicalWaveSolution.contDiff {K : E → ℝ} {F u : ℝ → E → ℝ}
    (h : IsClassicalWaveSolution K F u) : ContDiff ℝ 2 (Function.uncurry u) :=
  h.1

theorem IsClassicalWaveSolution.pde {K : E → ℝ} {F u : ℝ → E → ℝ}
    (h : IsClassicalWaveSolution K F u) {t : ℝ} (ht : 0 < t) (x : E) :
    timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = F t x :=
  h.2 t ht x

theorem isClassicalWaveSolution_zero (K : E → ℝ) :
    IsClassicalWaveSolution K (0 : ℝ → E → ℝ) 0 := by
  refine ⟨contDiff_const, fun t _ x ↦ ?_⟩
  have h0 : timeDeriv (0 : ℝ → E → ℝ) = 0 := funext timeDeriv_zero_fun
  simp [h0]

/-- A classical `C²` Cauchy solution of `∂ₜ² u - div (K ∇ u) = 0` on `(0, ∞) × E` with
initial position `u₀` and initial velocity `u₁`. -/
@[expose]
def IsClassicalWaveCauchy (K u₀ u₁ : E → ℝ) (u : ℝ → E → ℝ) : Prop :=
  IsClassicalWaveSolution K 0 u ∧ u 0 = u₀ ∧ timeDeriv u 0 = u₁

@[grind =]
theorem isClassicalWaveCauchy_iff (K u₀ u₁ : E → ℝ) (u : ℝ → E → ℝ) :
    IsClassicalWaveCauchy K u₀ u₁ u ↔
      IsClassicalWaveSolution K 0 u ∧ u 0 = u₀ ∧ timeDeriv u 0 = u₁ :=
  Iff.rfl

alias isClassicalWaveCauchy_def := isClassicalWaveCauchy_iff

theorem IsClassicalWaveCauchy.toSolution {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (h : IsClassicalWaveCauchy K u₀ u₁ u) : IsClassicalWaveSolution K 0 u :=
  h.1

theorem IsClassicalWaveCauchy.initial_pos {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (h : IsClassicalWaveCauchy K u₀ u₁ u) : u 0 = u₀ :=
  h.2.1

theorem IsClassicalWaveCauchy.initial_vel {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (h : IsClassicalWaveCauchy K u₀ u₁ u) : timeDeriv u 0 = u₁ :=
  h.2.2

theorem isClassicalWaveCauchy_zero (K : E → ℝ) :
    IsClassicalWaveCauchy K (0 : E → ℝ) 0 0 :=
  ⟨isClassicalWaveSolution_zero K, rfl, funext fun x ↦ timeDeriv_zero 0 x⟩

end Operators

section BasicRegularity

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_slice {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) : ContDiff ℝ n (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_timeCurve {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (x : E) : ContDiff ℝ n (fun s ↦ u s x) :=
  hu.comp (contDiff_id.prodMk contDiff_const)

theorem timeDeriv_eq_fderiv_uncurry {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    timeDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
  have hdiff := (hu.differentiable one_ne_zero (t, x)).hasFDerivAt
  have hcurve := hdiff.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  rw [timeDeriv_def]
  exact hcurve.deriv

theorem contDiff_uncurry_timeDeriv {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry (timeDeriv u)) := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) :=
    hu.of_le (le_add_left (a := (1 : ℕ∞ω)) le_rfl)
  rw [show Function.uncurry (timeDeriv u) =
      fun p : ℝ × E ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
    funext fun p ↦ timeDeriv_eq_fderiv_uncurry hu1 p.1 p.2]
  exact (hu.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasDerivAt_fderiv_time {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (u s) x) (fderiv ℝ (timeDeriv u t) x) t := by
  have hcd : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry u) (t, x) := by
    simpa [minSmoothness_of_isRCLikeNormedField] using hu.contDiffAt (x := (t, x))
  have h := hasDerivAt_spatialFDeriv (𝕜 := ℝ) (F := Function.uncurry u) (t := t) (x := x) hcd
  have hspatial : spatialFDeriv (𝕜 := ℝ) (Function.uncurry u) x = fun s ↦ fderiv ℝ (u s) x :=
    funext fun s ↦ (fderiv_timeSlice (hu.differentiable (by norm_num) (s, x))).symm
  have htime : timeFDeriv (Function.uncurry u) t = timeDeriv u t :=
    funext fun y ↦ by
      rw [timeFDeriv_apply, timeDeriv_eq_fderiv_uncurry (hu.of_le one_le_two) t y]
  rwa [hspatial, htime] at h

end BasicRegularity

section RegularityAndCommutation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem contDiff_uncurry_gradient {n : WithTop ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry fun s ↦ ∇ (u s)) := by
  have hu_diff : Differentiable ℝ (Function.uncurry u) :=
    hu.differentiable (by simp)
  have hgrad : (Function.uncurry fun s ↦ ∇ (u s)) = fun p : ℝ × E ↦
      (toDual ℝ E).symm ((fderiv ℝ (Function.uncurry u) p).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) := by
    ext1 ⟨s, x⟩
    change ∇ (u s) x = _
    have hfd : fderiv ℝ (u s) x =
        (fderiv ℝ (Function.uncurry u) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (((hu_diff (s, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).congr_fderiv
        (by ext v; simp)).fderiv
    rw [gradient, hfd]
  rw [hgrad]
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((hu.fderiv_right le_rfl).clm_comp contDiff_const)

theorem contDiff_uncurry_waveEnergyDensity {K : E → ℝ} {u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun s ↦ waveEnergyDensity K (u s) (timeDeriv u s)) := by
  have h1Top : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hu2 : ContDiff ℝ (1 + 1) (Function.uncurry u) := hu.of_le h1Top
  have hvel : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) := contDiff_uncurry_timeDeriv hu2
  have hgrad : ContDiff ℝ 1 (Function.uncurry fun s ↦ ∇ (u s)) := contDiff_uncurry_gradient hu2
  have hKsnd : ContDiff ℝ 1 (fun p : ℝ × E ↦ K p.2) := hK.comp contDiff_snd
  have hnorm : ContDiff ℝ 1 (fun p : ℝ × E ↦ ‖∇ (u p.1) p.2‖ ^ 2) := by
    rw [show (fun p : ℝ × E ↦ ‖∇ (u p.1) p.2‖ ^ 2) = fun p : ℝ × E ↦
        ⟪Function.uncurry (fun s ↦ ∇ (u s)) p, Function.uncurry (fun s ↦ ∇ (u s)) p⟫_ℝ
      from funext fun p ↦ (real_inner_self_eq_norm_sq _).symm]
    exact hgrad.inner ℝ hgrad
  rw [show (Function.uncurry fun s ↦ waveEnergyDensity K (u s) (timeDeriv u s)) =
      fun p : ℝ × E ↦ (1 / 2 : ℝ) * (Function.uncurry (timeDeriv u) p ^ 2 +
        K p.2 * ‖∇ (u p.1) p.2‖ ^ 2)
    from funext fun p ↦ waveEnergyDensity_def K (u p.1) (timeDeriv u p.1) p.2]
  exact contDiff_const.mul ((hvel.pow 2).add (hKsnd.mul hnorm))

theorem hasDerivAt_gradient_time {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (timeDeriv u t) x) t := by
  let L : StrongDual ℝ E →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fderiv_time hu t x)

theorem hasDerivAt_waveEnergyDensity_time {K : E → ℝ} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ waveEnergyDensity K (u s) (timeDeriv u s) x)
      (timeDeriv (timeDeriv u) t x * timeDeriv u t x +
        K x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) t := by
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hvel_cd : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
    contDiff_uncurry_timeDeriv (hu.of_le h12)
  have hvel_diff : DifferentiableAt ℝ (fun s ↦ timeDeriv u s x) t :=
    (contDiff_timeCurve hvel_cd x).differentiable one_ne_zero t
  have hkin : HasDerivAt (fun s ↦ timeDeriv u s x ^ 2)
      (2 * timeDeriv u t x * timeDeriv (timeDeriv u) t x) t := by
    have hd : HasDerivAt (fun s ↦ timeDeriv u s x) (timeDeriv (timeDeriv u) t x) t :=
      hvel_diff.hasDerivAt
    exact (hd.pow 2).congr_deriv (by ring)
  have hgrad_norm : HasDerivAt (fun s ↦ ‖∇ (u s) x‖ ^ 2)
      (2 * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) t := by
    have hd := hasDerivAt_gradient_time hu t x
    rw [show (fun s ↦ ‖∇ (u s) x‖ ^ 2) = fun s ↦ ⟪∇ (u s) x, ∇ (u s) x⟫_ℝ
      from funext fun s ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (hd.inner ℝ hd).congr_deriv (by rw [real_inner_comm (∇ (timeDeriv u t) x)]; ring)
  refine ((hkin.add (hgrad_norm.const_mul (K x))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  ring

theorem divWaveOp_eq_inner_add_mul_laplacian {K u : E → ℝ} {x : E}
    (hK : DifferentiableAt ℝ K x) (hu : ContDiffAt ℝ 2 u x) :
    divWaveOp K u x = ⟪∇ K x, ∇ u x⟫_ℝ + K x * Δ u x := by
  have hgrad_diff : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [divWaveOp_def, pointwiseDiv_smul hK hgrad_diff, pointwiseDiv_gradient]

theorem divWaveOp_eq_inner_add_mul_laplacian_of_contDiff {K u : E → ℝ}
    (hK : ContDiff ℝ 1 K) (hu : ContDiff ℝ 2 u) (x : E) :
    divWaveOp K u x = ⟪∇ K x, ∇ u x⟫_ℝ + K x * Δ u x :=
  divWaveOp_eq_inner_add_mul_laplacian (hK.differentiable one_ne_zero x) (hu.contDiffAt)

theorem continuous_uncurry_laplacian {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (Function.uncurry fun s ↦ Δ (u s)) := by
  let b := stdOrthonormalBasis ℝ E
  have hcd2 : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry u))) :=
    ((hu.fderiv_right (by norm_num) :
      ContDiff ℝ 1 (fderiv ℝ (Function.uncurry u))).continuous_fderiv one_ne_zero)
  have heq : (Function.uncurry fun s ↦ Δ (u s)) = fun p : ℝ × E ↦
      ∑ i, fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (0, b i) (0, b i) := by
    ext ⟨s, x⟩
    change Δ (u s) x = _
    have hs : ContDiff ℝ 2 (u s) := contDiff_slice hu s
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hs.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hD : fderiv ℝ (fun y ↦ fderiv ℝ (u s) y (b i)) x (b i) =
        fderiv ℝ (fderiv ℝ (u s)) x (b i) (b i) := by
      have hd := (hs.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
      simpa using DFunLike.congr_fun
        ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)).fderiv) (b i)
    exact hD.trans (TauCeti.fderiv_fderiv_slice_right_apply
      (hu.contDiffAt (x := (s, x))) (b i) (b i))
  rw [heq]
  exact continuous_finset_sum' Finset.univ fun i _ ↦
    (hcd2.clm_apply continuous_const).clm_apply continuous_const

theorem continuous_uncurry_divWaveOp {K : E → ℝ} {u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (Function.uncurry fun s ↦ divWaveOp K (u s)) := by
  have heq : (Function.uncurry fun s ↦ divWaveOp K (u s)) = fun p : ℝ × E ↦
      ⟪∇ K p.2, ∇ (u p.1) p.2⟫_ℝ + K p.2 * Δ (u p.1) p.2 := by
    ext ⟨s, x⟩
    exact divWaveOp_eq_inner_add_mul_laplacian_of_contDiff hK (contDiff_slice hu s) x
  rw [heq]
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hgradK : Continuous (fun p : ℝ × E ↦ ∇ K p.2) :=
    (hK.continuous_gradient one_ne_zero).comp continuous_snd
  have hgradu : Continuous (Function.uncurry fun s ↦ ∇ (u s)) :=
    (contDiff_uncurry_gradient (hu.of_le h12)).continuous
  exact (hgradK.inner hgradu).add
    ((hK.continuous.comp continuous_snd).mul (continuous_uncurry_laplacian hu))

theorem IsClassicalWaveSolution.pde_of_nonneg {K : E → ℝ} {F u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hF : Continuous (Function.uncurry F))
    (hsol : IsClassicalWaveSolution K F u) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = F t x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hvel1 : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
      contDiff_uncurry_timeDeriv (n := 1) (hsol.contDiff.of_le (by norm_num))
    have hacc0 : ContDiff ℝ 0 (Function.uncurry (timeDeriv (timeDeriv u))) :=
      contDiff_uncurry_timeDeriv (n := 0) (hvel1.of_le (by norm_num))
    have hacc_cont : Continuous (fun s ↦ timeDeriv (timeDeriv u) s x) :=
      (contDiff_timeCurve hacc0 x).continuous
    have hdiv_cont : Continuous (fun s ↦ divWaveOp K (u s) x) :=
      (continuous_uncurry_divWaveOp hK hsol.contDiff).comp (continuous_id.prodMk continuous_const)
    have hF_cont : Continuous (fun s ↦ F s x) := hF.comp (continuous_id.prodMk continuous_const)
    have hL : Tendsto (fun s : ℝ ↦ timeDeriv (timeDeriv u) s x - divWaveOp K (u s) x)
        (𝓝[>] 0) (𝓝 (timeDeriv (timeDeriv u) 0 x - divWaveOp K (u 0) x)) :=
      (hacc_cont.sub hdiv_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hR : Tendsto (fun s : ℝ ↦ F s x) (𝓝[>] 0) (𝓝 (F 0 x)) :=
      hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun s : ℝ ↦ timeDeriv (timeDeriv u) s x - divWaveOp K (u s) x) =ᶠ[𝓝[>] 0]
        fun s ↦ F s x :=
      eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hsol.pde hs x
    exact tendsto_nhds_unique (hL.congr' hev) hR
  · exact hsol.pde ht_pos x

end RegularityAndCommutation

section GreenAndEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem integral_mul_divWaveOp_eq [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K u w : E → ℝ}
    (hK : ContDiff ℝ 1 K) (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) :
    ∫ x, w x * divWaveOp K u x ∂μ = -∫ x, K x * ⟪∇ u x, ∇ w x⟫_ℝ ∂μ := by
  let Z : E → E := fun x ↦ (w x * K x) • ∇ u x
  have hgrad_cd : ContDiff ℝ 1 (∇ u) := hu.gradient_right (m := 1) (by norm_num)
  have hZ_cd : ContDiff ℝ 1 Z := (hw.mul hK).smul hgrad_cd
  have hZ_cs : HasCompactSupport Z := hwc.mono fun x hx h0 ↦ hx (by simp [Z, h0])
  have hdiv_zero := integral_pointwiseDiv_eq_zero_of_hasCompactSupport (μ := μ) hZ_cd hZ_cs
  have hfu : ContDiff ℝ 1 (fun x ↦ K x • ∇ u x) := hK.smul hgrad_cd
  have hZ_eq : Z = fun x ↦ w x • (K x • ∇ u x) := funext fun x ↦ by
    simp only [Z, mul_smul]
  have hpt : ∀ x, pointwiseDiv Z x = K x * ⟪∇ w x, ∇ u x⟫_ℝ + w x * divWaveOp K u x := by
    intro x
    rw [hZ_eq, pointwiseDiv_smul (hw.differentiable one_ne_zero x)
      (hfu.differentiable one_ne_zero x), divWaveOp_def, real_inner_smul_right]
  have hint1 : Integrable (fun x ↦ K x * ⟪∇ u x, ∇ w x⟫_ℝ) μ := by
    have hcont : Continuous (fun x ↦ K x * ⟪∇ u x, ∇ w x⟫_ℝ) :=
      hK.continuous.mul ((hu.of_le one_le_two).continuous_gradient one_ne_zero |>.inner
        (hw.continuous_gradient one_ne_zero))
    have hcs : HasCompactSupport (fun x ↦ K x * ⟪∇ u x, ∇ w x⟫_ℝ) :=
      hwc.gradient.mono fun x hx h0 ↦ hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint2 : Integrable (fun x ↦ w x * divWaveOp K u x) μ := by
    have hcont_div : Continuous (divWaveOp K u) := by
      have heq : divWaveOp K u = fun x ↦ ⟪∇ K x, ∇ u x⟫_ℝ + K x * Δ u x :=
        funext (divWaveOp_eq_inner_add_mul_laplacian_of_contDiff hK hu)
      rw [heq]
      exact ((hK.continuous_gradient one_ne_zero).inner
        ((hu.of_le one_le_two).continuous_gradient one_ne_zero)).add
        (hK.continuous.mul hu.continuous_laplacian)
    exact (hw.continuous.mul hcont_div).integrable_of_hasCompactSupport hwc.mul_right
  have hsum : ∫ x, pointwiseDiv Z x ∂μ =
      (∫ x, K x * ⟪∇ u x, ∇ w x⟫_ℝ ∂μ) + ∫ x, w x * divWaveOp K u x ∂μ := by
    have hpt' : ∀ x, pointwiseDiv Z x = K x * ⟪∇ u x, ∇ w x⟫_ℝ + w x * divWaveOp K u x :=
      fun x ↦ by rw [hpt x, real_inner_comm (∇ w x)]
    simp_rw [hpt']
    exact integral_add hint1 hint2
  rw [hdiv_zero] at hsum
  linarith

theorem integral_mul_divWaveOp_mul_cutoff [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K u w χ : E → ℝ}
    (hK : ContDiff ℝ 1 K) (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ x, (χ x * w x) * divWaveOp K u x ∂μ =
      -(∫ x, χ x * K x * ⟪∇ u x, ∇ w x⟫_ℝ ∂μ) -
        ∫ x, (K x * w x) * ⟪∇ u x, ∇ χ x⟫_ℝ ∂μ := by
  have hgreen := integral_mul_divWaveOp_eq μ hK hu (hχ.mul hw) hχc.mul_right
  have hgrad_χw : ∀ x, ∇ (fun y ↦ χ y * w y) x = χ x • ∇ w x + w x • ∇ χ x := fun x ↦ by
    have hd : HasFDerivAt (fun y ↦ χ y * w y)
        (χ x • fderiv ℝ w x + w x • fderiv ℝ χ x) x :=
      ((hχ.differentiable one_ne_zero x).hasFDerivAt.mul
        (hw.differentiable one_ne_zero x).hasFDerivAt).congr_fderiv
        (by ext v; simp [add_comm])
    change (toDual ℝ E).symm (fderiv ℝ (fun y ↦ χ y * w y) x) = _
    rw [hd.fderiv, map_add, map_smul, map_smul]; rfl
  have hpt : (fun x ↦ K x * ⟪∇ u x, ∇ (fun y ↦ χ y * w y) x⟫_ℝ) = fun x ↦
      χ x * K x * ⟪∇ u x, ∇ w x⟫_ℝ + (K x * w x) * ⟪∇ u x, ∇ χ x⟫_ℝ := by
    ext x
    rw [hgrad_χw x, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hint1 : Integrable (fun x ↦ χ x * K x * ⟪∇ u x, ∇ w x⟫_ℝ) μ :=
    (((hχ.continuous.mul hK.continuous).mul ((hu.of_le one_le_two).continuous_gradient one_ne_zero
      |>.inner (hw.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      (hχc.mul_right.mul_right))
  have hint2 : Integrable (fun x ↦ (K x * w x) * ⟪∇ u x, ∇ χ x⟫_ℝ) μ :=
    (((hK.continuous.mul hw.continuous).mul ((hu.of_le one_le_two).continuous_gradient one_ne_zero
      |>.inner (hχ.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      ((hχc.gradient.mono fun x hx h0 ↦ hx (by simp [h0])).mul_left))
  rw [hgreen, hpt, integral_add hint1 hint2]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma deriv_eq_zero_of_eqOn_closedBall_compl
    {φ : ℝ → E → ℝ} {t₀ δ R : ℝ}
    (hsupp : ∀ s ∈ ball t₀ δ, Function.support (φ s) ⊆ closedBall 0 R)
    {s : ℝ} (hs : s ∈ ball t₀ δ) {x : E} (hx : x ∉ closedBall 0 R) :
    deriv (fun r ↦ φ r x) s = 0 := by
  have hev : (fun r ↦ φ r x) =ᶠ[𝓝 s] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hs] with r hr
    by_contra hne
    exact hx (hsupp r hr (Function.mem_support.mpr hne))
  rw [hev.deriv_eq]; simp

private lemma integrable_indicator_closedBall [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (R M : ℝ) :
    Integrable ((closedBall (0 : E) R).indicator fun _ ↦ M) μ :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (hs := measure_closedBall_lt_top.ne))

theorem hasDerivAt_integral_of_support_subset [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : ℝ → E → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {t R : ℝ} (hsupp : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ closedBall 0 R) :
    HasDerivAt (fun s ↦ ∫ x, φ s x ∂μ) (∫ x, deriv (fun r ↦ φ r x) t ∂μ) t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsupp
  let Φ := Function.uncurry φ
  have hΦ_diff : Differentiable ℝ Φ := hφ.differentiable one_ne_zero
  have hderiv_eq : ∀ s x, deriv (fun r ↦ φ r x) s = fderiv ℝ Φ (s, x) (1, 0) := fun s x ↦
    (TauCeti.hasDerivAt_parameterCurve_uncurry (hΦ_diff (s, x))).deriv
  have hderiv_cont : Continuous fun p : ℝ × E ↦ deriv (fun r ↦ φ r p.2) p.1 := by
    simp_rw [hderiv_eq]
    exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (δ / 2)).prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hderiv_cont.continuousOn
  let M' : ℝ := max M 0
  let bound : E → ℝ := (closedBall (0 : E) R).indicator (fun _ ↦ M')
  have h_int : ∀ᶠ s in 𝓝 t, Integrable (φ s) μ := by
    filter_upwards [ball_mem_nhds t (half_pos hδ)] with s hs
    exact (hφ.continuous.comp (continuous_const.prodMk
      continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
        (hball (ball_subset_ball (half_le_self hδ.le) hs)))
  have h_int_deriv : Integrable (fun x ↦ deriv (fun r ↦ φ r x) t) μ :=
    (hderiv_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
        by_contra hx'
        exact hx (deriv_eq_zero_of_eqOn_closedBall_compl hball (mem_ball_self hδ) hx'))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos hδ))
    (F := φ) (F' := fun s x ↦ deriv (fun r ↦ φ r x) s) (bound := bound)
    (h_int.mono fun _ hs ↦ hs.aestronglyMeasurable) h_int.self_of_nhds
    h_int_deriv.aestronglyMeasurable (Filter.Eventually.of_forall fun x s hs ↦ ?_)
    (integrable_indicator_closedBall μ R M') (Filter.Eventually.of_forall fun x s _ ↦
      (TauCeti.hasDerivAt_parameterCurve_uncurry (hΦ_diff (s, x))).congr_deriv
        (hderiv_eq s x).symm)).2
  by_cases hx : x ∈ closedBall (0 : E) R
  · simpa [bound, hx, M'] using (hM (s, x) ⟨ball_subset_closedBall hs, hx⟩).trans (le_max_left M 0)
  · rw [deriv_eq_zero_of_eqOn_closedBall_compl hball
      (ball_subset_ball (half_le_self hδ.le) hs) hx, norm_zero]
    simp [bound, hx]

theorem waveEnergyDensity_support_subset {K : E → ℝ} {u : ℝ → E → ℝ}
    {s R : ℝ}
    (hs_u : Function.support (u s) ⊆ closedBall 0 R)
    (hs_vel : Function.support (timeDeriv u s) ⊆ closedBall 0 R) :
    Function.support (fun x ↦ waveEnergyDensity K (u s) (timeDeriv u s) x) ⊆
      closedBall 0 R := by
  intro x hx
  by_contra hx'
  have h1 : timeDeriv u s x = 0 := Function.notMem_support.mp fun h ↦ hx' (hs_vel h)
  have hu0 : u s =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
    exact Function.notMem_support.mp fun h ↦ hy (hs_u h)
  have hgrad : ∇ (u s) x = 0 := by
    rw [gradient, hu0.fderiv_eq]; simp
  exact hx (by dsimp only; rw [waveEnergyDensity_def, h1, hgrad]; simp)

theorem hasDerivAt_waveEnergy_of_inhomog [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} {F u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hsol : IsClassicalWaveSolution K F u)
    {t R : ℝ} (ht : 0 < t) (hsupp : ∀ᶠ s in 𝓝 t, Function.support (u s) ⊆ closedBall 0 R) :
    HasDerivAt (waveEnergy μ K u) (∫ x, F t x * timeDeriv u t x ∂μ) t := by
  have hu := hsol.contDiff
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsupp
  let φ : ℝ → E → ℝ := fun s x ↦ waveEnergyDensity K (u s) (timeDeriv u s) x
  have hvel_supp : ∀ s ∈ ball t δ, Function.support (timeDeriv u s) ⊆ closedBall 0 R := by
    intro s hs x hx
    by_contra hx'
    have hev : (fun r ↦ u r x) =ᶠ[𝓝 s] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hs] with r hr
      exact Function.notMem_support.mp fun h ↦ hx' (hball hr h)
    exact hx (by rw [timeDeriv_def, hev.deriv_eq]; simp)
  have hφ_supp : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ closedBall 0 R := by
    filter_upwards [ball_mem_nhds t hδ] with s hs
    exact waveEnergyDensity_support_subset (hball hs) (hvel_supp s hs)
  have hderiv_int := hasDerivAt_integral_of_support_subset μ
    (contDiff_uncurry_waveEnergyDensity hK hu) hφ_supp
  let w : E → ℝ := timeDeriv u t
  have hvel1 : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
    contDiff_uncurry_timeDeriv (n := 1) (hu.of_le (by norm_num))
  have hw_cd : ContDiff ℝ 1 w := contDiff_slice hvel1 t
  have hw_cs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (hvel_supp t (mem_ball_self hδ))
  have hut_cd : ContDiff ℝ 2 (u t) := contDiff_slice hu t
  have hint_kin : Integrable (fun x ↦ timeDeriv (timeDeriv u) t x * w x) μ := by
    have h1 : ContDiff ℝ 0 (timeDeriv (timeDeriv u) t) :=
      contDiff_slice (contDiff_uncurry_timeDeriv (n := 0) (hvel1.of_le (by norm_num))) t
    exact (h1.continuous.mul hw_cd.continuous).integrable_of_hasCompactSupport hw_cs.mul_left
  have hint_pot : Integrable (fun x ↦ K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ) μ := by
    have hcont : Continuous (fun x ↦ K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ) :=
      hK.continuous.mul ((hut_cd.of_le one_le_two).continuous_gradient one_ne_zero |>.inner
        (hw_cd.continuous_gradient one_ne_zero))
    exact hcont.integrable_of_hasCompactSupport
      (hw_cs.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_op : Integrable (fun x ↦ divWaveOp K (u t) x * w x) μ := by
    have hcont_div : Continuous (divWaveOp K (u t)) :=
      (continuous_uncurry_divWaveOp hK hu).comp (continuous_const.prodMk continuous_id)
    exact (hcont_div.mul hw_cd.continuous).integrable_of_hasCompactSupport hw_cs.mul_left
  have hgreen := integral_mul_divWaveOp_eq μ hK hut_cd hw_cd hw_cs
  have hop : ∫ x, K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ ∂μ = -∫ x, w x * divWaveOp K (u t) x ∂μ := by
    rw [hgreen, neg_neg]
  have hpoint : (fun x ↦ deriv (fun r ↦ φ r x) t) =
      fun x ↦ timeDeriv (timeDeriv u) t x * w x + K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ := by
    ext x
    exact (hasDerivAt_waveEnergyDensity_time hu t x).deriv
  refine hderiv_int.congr_deriv ?_
  rw [hpoint, integral_add hint_kin hint_pot, hop, ← sub_eq_add_neg,
    show (∫ x, w x * divWaveOp K (u t) x ∂μ) = ∫ x, divWaveOp K (u t) x * w x ∂μ from
      integral_congr_ae (.of_forall fun x ↦ mul_comm _ _),
    ← integral_sub hint_kin hint_op]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hpde := hsol.pde ht x
  rw [← sub_mul]
  change (timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x) * timeDeriv u t x =
    F t x * timeDeriv u t x
  rw [hpde]

omit [FiniteDimensional ℝ E] in
private lemma deriv_eq_zero_on_Icc_of_support_subset {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) {t R : ℝ} (ht : 0 < t)
    (hsupp : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R)
    {s : ℝ} (hs : s ∈ Icc 0 t) {x : E} (hx : x ∉ closedBall 0 R) :
    timeDeriv u s x = 0 := by
  rw [timeDeriv_def, ← ((contDiff_timeCurve hu x).differentiable (by norm_num) s).derivWithin
    (uniqueDiffOn_Icc ht s hs)]
  have hcongr : EqOn (fun r ↦ u r x) (fun _ ↦ (0 : ℝ)) (Icc 0 t) := fun r hr ↦
    Function.notMem_support.mp fun h ↦ hx (hsupp r hr h)
  rw [derivWithin_congr hcongr (hcongr hs)]; simp

private lemma continuousOn_integral_Icc_of_support_subset [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : ℝ → E → ℝ}
    (hf : Continuous (Function.uncurry f)) {t : ℝ} (R : ℝ)
    (hsupp : ∀ s ∈ Icc 0 t, ∀ x ∉ closedBall (0 : E) R, f s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, f s x ∂μ) (Icc 0 t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hf.continuousOn
  let M' : ℝ := max M 0
  let bound : E → ℝ := (closedBall (0 : E) R).indicator (fun _ ↦ M')
  refine continuousOn_of_dominated (bound := bound)
    (fun s _ ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s hs ↦ Filter.Eventually.of_forall fun x ↦ ?_) (integrable_indicator_closedBall μ R M')
    (Filter.Eventually.of_forall fun x ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn)
  by_cases hx : x ∈ closedBall (0 : E) R
  · simpa [bound, hx, M'] using (hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0)
  · rw [hsupp s hs x hx, norm_zero]; simp [bound, hx]

/-- Inhomogeneous energy balance for `∂ₜ² u - div (K ∇ u) = F` with uniform compact spatial
support on `[0, t]`. -/
theorem waveEnergy_add_forcing_eq [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} {F u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hF : Continuous (Function.uncurry F))
    (hsol : IsClassicalWaveSolution K F u) {t R : ℝ} (ht : 0 ≤ t)
    (hsupp : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R) :
    waveEnergy μ K u t =
      waveEnergy μ K u 0 + ∫ s in (0 : ℝ)..t, ∫ x, F s x * timeDeriv u s x ∂μ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hu := hsol.contDiff
  have hvel_supp : ∀ s ∈ Icc 0 t, Function.support (timeDeriv u s) ⊆ closedBall 0 R :=
    fun s hs x hx ↦ by
      by_contra hx'
      exact hx (deriv_eq_zero_on_Icc_of_support_subset hu ht_pos hsupp hs hx')
  have hE_cont : ContinuousOn (waveEnergy μ K u) (Icc 0 t) :=
    continuousOn_integral_Icc_of_support_subset μ
      (contDiff_uncurry_waveEnergyDensity hK hu).continuous R fun s hs x hx ↦
        Function.notMem_support.mp fun h ↦
          hx (waveEnergyDensity_support_subset (hsupp s hs) (hvel_supp s hs) h)
  have hvel_cont : Continuous (Function.uncurry (timeDeriv u)) :=
    (contDiff_uncurry_timeDeriv (n := 1) (hu.of_le (by norm_num))).continuous
  have hFD_cont : Continuous (Function.uncurry fun s x ↦ F s x * timeDeriv u s x) :=
    hF.mul hvel_cont
  have hD_cont : ContinuousOn (fun s ↦ ∫ x, F s x * timeDeriv u s x ∂μ) (Icc 0 t) :=
    continuousOn_integral_Icc_of_support_subset μ hFD_cont R fun s hs x hx ↦ by
      simp [Function.notMem_support.mp fun h ↦ hx (hvel_supp s hs h)]
  have hderiv_Ioo : ∀ s ∈ Ioo 0 t,
      HasDerivAt (waveEnergy μ K u) (∫ x, F s x * timeDeriv u s x ∂μ) s := fun s hs ↦ by
    have hnhds : ∀ᶠ r in 𝓝 s, Function.support (u r) ⊆ closedBall 0 R := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact hsupp r hr
    exact hasDerivAt_waveEnergy_of_inhomog μ hK hsol hs.1 hnhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hE_cont hderiv_Ioo
    (hD_cont.intervalIntegrable_of_Icc ht)
  linarith

/-- Energy conservation for homogeneous classical wave solutions `∂ₜ² u - div (K ∇ u) = 0`
with uniform compact spatial support on `[0, t]`. -/
theorem waveEnergy_eq_initial [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} {u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hsol : IsClassicalWaveSolution K 0 u) {t R : ℝ} (ht : 0 ≤ t)
    (hsupp : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R) :
    waveEnergy μ K u t = waveEnergy μ K u 0 := by
  simpa using waveEnergy_add_forcing_eq μ hK continuous_zero hsol ht hsupp

/-- Continuity of localized wave energy `t ↦ localWaveEnergy μ K u R t` on `[0, ∞)` when
`K` is continuous and `u` is `C²`. -/
theorem continuousOn_localWaveEnergy [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} {u : ℝ → E → ℝ} (hK : Continuous K) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (R : ℝ) :
    Continuous (fun t ↦ localWaveEnergy μ K u R t) := by
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hvel : Continuous (Function.uncurry (timeDeriv u)) :=
    (contDiff_uncurry_timeDeriv (hu.of_le h12)).continuous
  have hgrad : Continuous (Function.uncurry fun s ↦ ∇ (u s)) :=
    (contDiff_uncurry_gradient (hu.of_le h12)).continuous
  have he_cont :
      Continuous (fun p : ℝ × E ↦ waveEnergyDensity K (u p.1) (timeDeriv u p.1) p.2) := by
    rw [show (fun p : ℝ × E ↦ waveEnergyDensity K (u p.1) (timeDeriv u p.1) p.2) =
        fun p : ℝ × E ↦ (1 / 2 : ℝ) * (Function.uncurry (timeDeriv u) p ^ 2 +
          K p.2 * ‖Function.uncurry (fun s ↦ ∇ (u s)) p‖ ^ 2)
      from funext fun p ↦ waveEnergyDensity_def K (u p.1) (timeDeriv u p.1) p.2]
    exact continuous_const.mul ((hvel.pow 2).add ((hK.comp continuous_snd).mul (hgrad.norm.pow 2)))
  rw [continuous_iff_continuousAt]
  intro t
  have hIcc : ContinuousOn (fun s ↦ localWaveEnergy μ K u R s) (Icc (t - 1) (t + 1)) := by
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
      (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn he_cont.continuousOn
    let M' : ℝ := max M 0
    refine continuousOn_of_dominated (bound := fun _ : E ↦ M')
      (fun s _ ↦ (he_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun s hs ↦ ?_) (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      (ae_of_all _ fun x ↦ (he_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact (Real.norm_eq_abs _ ▸ hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0)
  exact hIcc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

end GreenAndEnergy

section TimeAntideriv

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨IntervalIntegrable.zero, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hint_s, hsum_s⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    refine ⟨hi_int.add hint_s, ?_⟩
    rw [intervalIntegral.integral_add hi_int hint_s, hsum_s]

variable {E : Type*}

/-- Pointwise time antiderivative `∫ s in (0 : ℝ)..t, u s x`. -/
@[expose]
def timeAntideriv (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ s in (0 : ℝ)..t, u s x

theorem timeAntideriv_def (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeAntideriv u t x = ∫ s in (0 : ℝ)..t, u s x :=
  rfl

@[simp, grind =]
theorem timeAntideriv_zero (u : ℝ → E → ℝ) (x : E) :
    timeAntideriv u 0 x = 0 := by
  simp [timeAntideriv]

theorem timeAntideriv_zero_eq (u : ℝ → E → ℝ) :
    timeAntideriv u 0 = 0 := by
  ext x; simp

theorem timeAntideriv_eq_mul_integral_unit (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeAntideriv u t x = t * ∫ θ in (0 : ℝ)..1, u (t * θ) x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [timeAntideriv_def, intervalIntegral.integral_comp_mul_left (fun s ↦ u s x) ht,
      mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ ht]

theorem hasDerivAt_timeAntideriv_of_continuous {u : ℝ → E → ℝ} {x : E}
    (hu : Continuous (fun s ↦ u s x)) (t : ℝ) :
    HasDerivAt (fun s ↦ timeAntideriv u s x) (u t x) t :=
  (hu.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem timeDeriv_timeAntideriv_of_continuous {u : ℝ → E → ℝ} {x : E}
    (hu : Continuous (fun s ↦ u s x)) (t : ℝ) :
    timeDeriv (timeAntideriv u) t x = u t x :=
  (hasDerivAt_timeAntideriv_of_continuous hu t).deriv

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_uncurry_timeAntideriv {n : ℕ∞} {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry (timeAntideriv u)) := by
  have heq : Function.uncurry (timeAntideriv u) =
      fun p : ℝ × E ↦ p.1 * ∫ θ in (0 : ℝ)..1, u (p.1 * θ) p.2 :=
    funext fun p ↦ timeAntideriv_eq_mul_integral_unit u p.1 p.2
  rw [heq]
  exact contDiff_fst.mul
    ((hu.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk
      contDiff_fst.snd)).parametric_intervalIntegral)

theorem timeDeriv_timeAntideriv {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 0 (Function.uncurry u)) (t : ℝ) (x : E) :
    timeDeriv (timeAntideriv u) t x = u t x :=
  timeDeriv_timeAntideriv_of_continuous (contDiff_timeCurve hu x).continuous t

private lemma fderiv_intervalIntegral_of_contDiff {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : ℝ → E → E'}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..t, F s y) x = ∫ s in (0 : ℝ)..t, fderiv ℝ (F s) x := by
  let G : E → ℝ → E' := fun y s ↦ F s y
  have hG : ContDiff ℝ 1 (Function.uncurry G) := hF.comp (contDiff_snd.prodMk contDiff_fst)
  simpa [G] using (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := G)
    (x₀ := x) Filter.univ_mem (a := 0) (b := t) hG.contDiffOn).fderiv

private lemma continuous_fderiv_slice {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : ℝ → E → E'}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (x : E) :
    Continuous (fun s ↦ fderiv ℝ (F s) x) := by
  have heq : (fun s ↦ fderiv ℝ (F s) x) = fun s ↦
      (fderiv ℝ (Function.uncurry F) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    funext fun s ↦ (((hF.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).congr_fderiv (by ext; simp)).fderiv
  rw [heq]
  exact ((hF.continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))).clm_comp continuous_const

private lemma intervalIntegrable_fderiv_slice {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : ℝ → E → E'}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) (x : E) :
    IntervalIntegrable (fun s ↦ fderiv ℝ (F s) x) volume 0 t :=
  (continuous_fderiv_slice hF x).intervalIntegrable 0 t

end TimeAntideriv

section TimeAntiderivWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gradient_timeAntideriv {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t : ℝ) (x : E) :
    ∇ (timeAntideriv u t) x = ∫ s in (0 : ℝ)..t, ∇ (u s) x := by
  rw [show timeAntideriv u t = fun y ↦ ∫ s in (0 : ℝ)..t, u s y from rfl,
    gradient, fderiv_intervalIntegral_of_contDiff hu t x]
  let toDualInv : StrongDual ℝ E →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (toDualInv.intervalIntegral_comp_comm (intervalIntegrable_fderiv_slice hu t x)).symm

theorem divWaveOp_timeAntideriv {K : E → ℝ} {u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    divWaveOp K (timeAntideriv u t) x = ∫ s in (0 : ℝ)..t, divWaveOp K (u s) x := by
  have hv_cd : ContDiff ℝ 2 (Function.uncurry (timeAntideriv u)) :=
    contDiff_uncurry_timeAntideriv (n := 2) (hu.of_le (by norm_num))
  have hvt_cd : ContDiff ℝ 2 (timeAntideriv u t) := contDiff_slice hv_cd t
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le one_le_two
  have hgrad_eq : ∇ (timeAntideriv u t) x = ∫ s in (0 : ℝ)..t, ∇ (u s) x :=
    gradient_timeAntideriv hu1 t x
  have hgrad_int : IntervalIntegrable (fun s ↦ ∇ (u s) x) volume 0 t :=
    ((contDiff_uncurry_gradient (hu.of_le h12)).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t
  have hD1 : ContDiff ℝ 1 (Function.uncurry fun s y ↦ fderiv ℝ (u s) y) := by
    have heq : (Function.uncurry fun s y ↦ fderiv ℝ (u s) y) = fun p : ℝ × E ↦
        (fderiv ℝ (Function.uncurry u) p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      funext fun p ↦ (((hu.differentiable (by norm_num) (p.1, p.2)).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).congr_fderiv
        (by ext; simp)).fderiv
    rw [heq]
    exact (hu.fderiv_right (by norm_num)).clm_comp contDiff_const
  have hfderiv_eq : fderiv ℝ (timeAntideriv u t) = fun y ↦ ∫ s in (0 : ℝ)..t, fderiv ℝ (u s) y :=
    funext fun y ↦ fderiv_intervalIntegral_of_contDiff hu1 t y
  have hD2_eq : fderiv ℝ (fderiv ℝ (timeAntideriv u t)) x =
      ∫ s in (0 : ℝ)..t, fderiv ℝ (fderiv ℝ (u s)) x := by
    rw [hfderiv_eq]
    exact fderiv_intervalIntegral_of_contDiff hD1 t x
  let b := stdOrthonormalBasis ℝ E
  have hlap_single : ∀ {f : E → ℝ}, DifferentiableAt ℝ (fderiv ℝ f) x →
      Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := fun {f} hf ↦ by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using DFunLike.congr_fun
      ((hf.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)).fderiv) (b i)
  have ht_d2 : DifferentiableAt ℝ (fderiv ℝ (timeAntideriv u t)) x :=
    (hvt_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hs_d2 : ∀ s, DifferentiableAt ℝ (fderiv ℝ (u s)) x := fun s ↦
    ((contDiff_slice hu s).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hintD2 := intervalIntegrable_fderiv_slice hD1 t x
  let L2 (i) : (E →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i))
  have heval (i) : (∫ s in (0 : ℝ)..t, fderiv ℝ (fderiv ℝ (u s)) x) (b i) (b i) =
      ∫ s in (0 : ℝ)..t, L2 i (fderiv ℝ (fderiv ℝ (u s)) x) :=
    ((L2 i).intervalIntegral_comp_comm hintD2).symm
  have hint_term (i) :
      IntervalIntegrable (fun s ↦ L2 i (fderiv ℝ (fderiv ℝ (u s)) x)) volume 0 t :=
    ((L2 i).continuous.comp (continuous_fderiv_slice hD1 x)).intervalIntegrable 0 t
  have hlap_eq : Δ (timeAntideriv u t) x = ∫ s in (0 : ℝ)..t, Δ (u s) x := by
    rw [hlap_single ht_d2, hD2_eq]
    simp_rw [heval]
    rw [← (intervalIntegral_finset_sum' Finset.univ fun i _ ↦ hint_term i).2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact (hlap_single (hs_d2 s)).symm
  have hinner_eq : ⟪∇ K x, ∇ (timeAntideriv u t) x⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪∇ K x, ∇ (u s) x⟫_ℝ := by
    rw [hgrad_eq]
    exact ((innerSL ℝ (∇ K x)).intervalIntegral_comp_comm hgrad_int).symm
  have hmul_eq : K x * Δ (timeAntideriv u t) x = ∫ s in (0 : ℝ)..t, K x * Δ (u s) x := by
    rw [hlap_eq, ← intervalIntegral.integral_const_mul]
  have hintA : IntervalIntegrable (fun s ↦ ⟪∇ K x, ∇ (u s) x⟫_ℝ) volume 0 t :=
    ((innerSL ℝ (∇ K x)).continuous.comp
      ((contDiff_uncurry_gradient (hu.of_le h12)).continuous.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable 0 t
  have hintB : IntervalIntegrable (fun s ↦ K x * Δ (u s) x) volume 0 t :=
    (continuous_const.mul ((continuous_uncurry_laplacian hu).comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable 0 t
  rw [divWaveOp_eq_inner_add_mul_laplacian_of_contDiff hK hvt_cd x,
    hinner_eq, hmul_eq, ← intervalIntegral.integral_add hintA hintB]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact (divWaveOp_eq_inner_add_mul_laplacian_of_contDiff hK (contDiff_slice hu s) x).symm

theorem isClassicalWaveSolution_timeAntideriv {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) :
    IsClassicalWaveSolution K (fun _ x ↦ u₁ x) (timeAntideriv u) := by
  have hu := hcauchy.toSolution.contDiff
  have hcd : ContDiff ℝ 2 (Function.uncurry (timeAntideriv u)) :=
    contDiff_uncurry_timeAntideriv (n := 2) (hu.of_le (by norm_num))
  refine ⟨hcd, fun t ht x ↦ ?_⟩
  have hvel_eq : timeDeriv (timeAntideriv u) = u :=
    funext₂ fun s y ↦ timeDeriv_timeAntideriv (hu.of_le bot_le) s y
  have hvel1 : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
    contDiff_uncurry_timeDeriv (n := 1) (hu.of_le (by norm_num))
  have hacc0 : ContDiff ℝ 0 (Function.uncurry (timeDeriv (timeDeriv u))) :=
    contDiff_uncurry_timeDeriv (n := 0) (hvel1.of_le (by norm_num))
  have hacc_cont : Continuous (fun s ↦ timeDeriv (timeDeriv u) s x) :=
    (contDiff_timeCurve hacc0 x).continuous
  have hacc_sub : timeDeriv (timeDeriv (timeAntideriv u)) t x - u₁ x =
      ∫ s in (0 : ℝ)..t, timeDeriv (timeDeriv u) s x := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((contDiff_timeCurve hvel1 x).differentiable one_ne_zero s).hasDerivAt)
      (hacc_cont.intervalIntegrable 0 t)
    rw [hvel_eq]
    change _ = timeDeriv u t x - timeDeriv u 0 x at hFTC
    rw [hcauchy.initial_vel] at hFTC
    exact hFTC.symm
  have hop_eq := divWaveOp_timeAntideriv hK hu t x
  have hint1 : IntervalIntegrable (fun s ↦ timeDeriv (timeDeriv u) s x) volume 0 t :=
    hacc_cont.intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s ↦ divWaveOp K (u s) x) volume 0 t :=
    ((continuous_uncurry_divWaveOp hK hu).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t
  have hcomb : (timeDeriv (timeDeriv (timeAntideriv u)) t x -
      divWaveOp K (timeAntideriv u t) x) - u₁ x =
      ∫ s in (0 : ℝ)..t, (timeDeriv (timeDeriv u) s x - divWaveOp K (u s) x) := by
    rw [intervalIntegral.integral_sub hint1 hint2, ← hacc_sub, ← hop_eq]; ring
  have hpde_zero : ∫ s in (0 : ℝ)..t, (timeDeriv (timeDeriv u) s x - divWaveOp K (u s) x) =
      0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht.le] at hs
    exact hcauchy.toSolution.pde_of_nonneg hK continuous_zero hs.1 x
  rw [hpde_zero, sub_eq_zero] at hcomb
  exact hcomb

/-- Exact energy identity for `timeAntideriv u`:
`waveEnergy μ K (timeAntideriv u) t = (1 / 2) * ∫ x, u₀ x ^ 2 ∂μ + ∫ x, u₁ x * v t x ∂μ`. -/
theorem waveEnergy_timeAntideriv_eq [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (hK : ContDiff ℝ 1 K) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {t R : ℝ} (ht : 0 ≤ t)
    (hsupp : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R) :
    waveEnergy μ K (timeAntideriv u) t =
      (1 / 2 : ℝ) * ∫ x, u₀ x ^ 2 ∂μ + ∫ x, u₁ x * timeAntideriv u t x ∂μ := by
  have hu := hcauchy.toSolution.contDiff
  have hvel_eq : timeDeriv (timeAntideriv u) = u :=
    funext₂ fun s y ↦ timeDeriv_timeAntideriv (hu.of_le bot_le) s y
  have hE0 : waveEnergy μ K (timeAntideriv u) 0 = (1 / 2 : ℝ) * ∫ x, u₀ x ^ 2 ∂μ := by
    rw [waveEnergy_def, timeAntideriv_zero_eq, hvel_eq, hcauchy.initial_pos]
    simp_rw [waveEnergyDensity_def]
    have hgrad0 : ∇ (0 : E → ℝ) = 0 := by ext x; simp [gradient, map_zero]
    simp only [hgrad0, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact integral_const_mul (1 / 2 : ℝ) fun x ↦ u₀ x ^ 2
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hE0]
  let v := timeAntideriv u
  have hv_cd : ContDiff ℝ 2 (Function.uncurry v) :=
    contDiff_uncurry_timeAntideriv (n := 2) (hu.of_le (by norm_num))
  have hsol_v := isClassicalWaveSolution_timeAntideriv hK hcauchy
  have hv_supp : ∀ s ∈ Icc 0 t, Function.support (v s) ⊆ closedBall 0 R := by
    intro s hs x hx
    by_contra hx'
    have h0 : v s x = 0 := by
      rw [show v s x = ∫ r in (0 : ℝ)..s, u r x from rfl,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hs.1] at hr
      exact Function.notMem_support.mp fun h ↦ hx' (hsupp r ⟨hr.1, hr.2.trans hs.2⟩ h)
    exact hx h0
  have hu₁_cd : ContDiff ℝ 1 u₁ := by
    rw [← hcauchy.initial_vel]
    exact contDiff_slice (contDiff_uncurry_timeDeriv (n := 1) (hu.of_le (by norm_num))) 0
  have hF_cont : Continuous (Function.uncurry fun (_ : ℝ) x ↦ u₁ x) :=
    hu₁_cd.continuous.comp continuous_snd
  have hEn := waveEnergy_add_forcing_eq μ hK hF_cont hsol_v ht hv_supp
  let P : ℝ → ℝ := fun s ↦ ∫ x, u₁ x * v s x ∂μ
  have hu₁v_cont : Continuous (Function.uncurry fun s x ↦ u₁ x * v s x) :=
    (hu₁_cd.continuous.comp continuous_snd).mul hv_cd.continuous
  have hP_cont : ContinuousOn P (Icc 0 t) :=
    continuousOn_integral_Icc_of_support_subset μ hu₁v_cont R
      fun s hs x hx ↦ by simp [Function.notMem_support.mp fun h ↦ hx (hv_supp s hs h)]
  have hP_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt P (∫ x, u₁ x * u s x ∂μ) s := by
    intro s hs
    have hφ_cd : ContDiff ℝ 1 (Function.uncurry fun r x ↦ u₁ x * v r x) :=
      (hu₁_cd.comp contDiff_snd).mul (hv_cd.of_le one_le_two)
    have hnhds : ∀ᶠ r in 𝓝 s, Function.support (fun x ↦ u₁ x * v r x) ⊆ closedBall 0 R := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr x hx
      exact hv_supp r hr (right_ne_zero_of_mul hx)
    refine (hasDerivAt_integral_of_support_subset μ hφ_cd hnhds).congr_deriv ?_
    congr 1; ext x
    have hd := (hasDerivAt_timeAntideriv_of_continuous
      (contDiff_timeCurve (hu.of_le bot_le) x).continuous s).const_mul (u₁ x)
    exact hd.deriv
  have hu₁u_cont : Continuous (Function.uncurry fun s x ↦ u₁ x * u s x) :=
    (hu₁_cd.continuous.comp continuous_snd).mul hu.continuous
  have hD_cont : ContinuousOn (fun s ↦ ∫ x, u₁ x * u s x ∂μ) (Icc 0 t) :=
    continuousOn_integral_Icc_of_support_subset μ hu₁u_cont R
      fun s hs x hx ↦ by simp [Function.notMem_support.mp fun h ↦ hx (hsupp s hs h)]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hP_cont hP_deriv
    (hD_cont.intervalIntegrable_of_Icc ht)
  have hP0 : P 0 = 0 := by simp [P, v]
  rw [hP0, sub_zero] at hFTC
  have hforce : (∫ s in (0 : ℝ)..t, ∫ x, u₁ x * timeDeriv v s x ∂μ) = P t := by
    rw [← hFTC]
    refine intervalIntegral.integral_congr fun s _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [v]
    rw [hvel_eq]
  rw [hEn, hE0, hforce]

end TimeAntiderivWave

end VariableWave

end
