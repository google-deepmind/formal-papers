/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Real Analyticity, Interior and Robin-Boundary Unique Continuation for the Helmholtz Equation

Develops classical and weak distributional Helmholtz theory (`(Δ + λ) u = 0`) on finite-dimensional
real inner product spaces and establishes real analyticity, interior unique continuation, and
Robin-boundary Cauchy unique continuation under standard Lean axioms via dimensional harmonic
lifting, Weyl's lemma, and analytic continuation:

1. **Weak Helmholtz predicate (`PaperLib.PDE.IsWeakHelmholtzOn`)**: defines distributional
   solutions of `(Δ + λ) u = 0` on open sets `Ω ⊆ E` with restriction, a.e. congruence, and
   linearity APIs, agreeing with `TauCeti.WeaklyHarmonicOn` at `λ = 0`.
2. **Dimensional harmonic lifting & classical real analyticity**: introduces the smooth lifting
   factor `g_λ(t)` (`cosh(√λ t)` for `λ ≥ 0`, `cos(√(-λ) t)` for `λ < 0`) solving `g_λ'' = λ g_λ`
   with `g_λ(0) = 1`. Lifting `C²` vector-valued solutions `w : E → F` of `Δ w + λ • w = 0` to
   `Φ(x, t) = g_λ(t) • w(x)` yields real analyticity (`PaperLib.PDE.analyticOnNhd_of_helmholtz`)
   and classical unique continuation on preconnected open sets
   (`PaperLib.PDE.eqOn_zero_of_helmholtz_of_eq_zero_eventually`,
   `PaperLib.PDE.eqOn_zero_of_helmholtz_complex_of_eq_zero_eventually`).
3. **Weak interior unique continuation**: lifts real weak Helmholtz solutions to weakly harmonic
   functions on `ℝ × Ω ⊆ WithLp 2 (ℝ × E)` (`PaperLib.PDE.weaklyHarmonicOn_helmholtzLift`) and
   deduces unique continuation for Lebesgue and additive Haar measures
   (`PaperLib.PDE.ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open`,
   `PaperLib.PDE.ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open_haar`).
4. **Trace-cutoff commutation & Robin boundary unique continuation**: proves smooth cutoff
   commutation `PaperLib.PDE.euclideanFrontierTraceL_contDiffSMul_ae` on bounded Lipschitz domains
   and deduces that any weak Robin eigenfunction `Φ ∈ W^{1,2}(Ω)` on a connected bounded Lipschitz
   domain whose boundary trace vanishes a.e. on a nonempty open boundary patch satisfies `Φ = 0`
   (`PaperLib.PDE.eq_zero_of_weightedRobin_eigenpair_trace_zero_open`).

## Main definitions

* `PaperLib.PDE.IsWeakHelmholtzOn`: weak distributional Helmholtz equation `(Δ + λ) u = 0`.
* `PaperLib.PDE.helmholtzLiftFactor`: smooth lifting factor solving `g_λ'' = λ g_λ`, `g_λ(0) = 1`.
* `PaperLib.PDE.liftDomain`: lifted open cylinder `ℝ × Ω ⊆ WithLp 2 (ℝ × E)`.

## Main results

* `PaperLib.PDE.isWeakHelmholtzOn_zero_iff_weaklyHarmonicOn`
* `PaperLib.PDE.analyticOnNhd_of_helmholtz`,
  `PaperLib.PDE.eqOn_zero_of_helmholtz_of_eq_zero_eventually`,
  `PaperLib.PDE.eqOn_zero_of_helmholtz_complex_of_eq_zero_eventually`
* `PaperLib.PDE.weaklyHarmonicOn_helmholtzLift`,
  `PaperLib.PDE.ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open`,
  `PaperLib.PDE.ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open_haar`
* `PaperLib.PDE.exists_exterior_mem_ball_of_hasLipschitzBoundary`,
  `PaperLib.PDE.euclideanFrontierTraceL_contDiffSMul_ae`,
  `PaperLib.PDE.isWeakHelmholtzOn_of_weightedRobin_eigenpair`,
  `PaperLib.PDE.eq_zero_of_weightedRobin_eigenpair_trace_zero_open`

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, Berlin, 2001 (`doi:10.1007/978-3-642-61798-0`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, Berlin, 2003
  (`doi:10.1007/978-3-642-61497-2`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  AMS, 2010 (`doi:10.1090/gsm/019`).
* M. H. Protter, *Unique continuation for elliptic equations*, Trans. Amer. Math. Soc. **95**
  (1960), 81–91 (`doi:10.1090/s0002-9947-1960-0113030-3`).
* N. Garofalo and F.-H. Lin, *Unique continuation for elliptic operators: A geometric-variational
  approach*, Comm. Pure Appl. Math. **40** (1987), 347–366 (`doi:10.1002/cpa.3160400305`).
* Chunlong Sun, Zhidong Zhang, *Uniqueness and numerical inversion in the time-domain
  fluorescence diffuse optical tomography*, arXiv:2112.10077 (2021) (CC BY 4.0). -/

public section

noncomputable section

namespace PaperLib.PDE

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open PaperLib.Analysis.Sobolev TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

/-! ### 1. Weak Distributional Helmholtz Equation -/

section WeakHelmholtzDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {lam : ℝ} {u : E → F}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weak distributional Helmholtz equation `(Δ + λ) u = 0` on an open set `Ω ⊆ E` relative to a
measure `μ`: `u` is locally integrable on `Ω` and `∫ (Δφ + λ φ) • u ∂μ = 0` for every test
function `φ ∈ 𝓓(Ω, ℝ)`. -/
def IsWeakHelmholtzOn (μ : Measure E) (Ω : Opens E) (lam : ℝ) (u : E → F) : Prop :=
  LocallyIntegrableOn u Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, (Δ (φ : E → ℝ) x + lam * φ x) • u x ∂μ = 0

/-- Constructor-and-eliminator equivalence for `IsWeakHelmholtzOn`. -/
theorem isWeakHelmholtzOn_iff :
    IsWeakHelmholtzOn μ Ω lam u ↔
      LocallyIntegrableOn u Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, (Δ (φ : E → ℝ) x + lam * φ x) • u x ∂μ = 0 := Iff.rfl

/-- Local integrability projection for `IsWeakHelmholtzOn`. -/
theorem IsWeakHelmholtzOn.locallyIntegrableOn (h : IsWeakHelmholtzOn μ Ω lam u) :
    LocallyIntegrableOn u Ω μ := h.1

/-- Test-function pairing identity for `IsWeakHelmholtzOn`. -/
theorem IsWeakHelmholtzOn.integral_add_mul_smul_eq_zero (h : IsWeakHelmholtzOn μ Ω lam u)
    (φ : 𝓓(Ω, ℝ)) : ∫ x, (Δ (φ : E → ℝ) x + lam * φ x) • u x ∂μ = 0 := h.2 φ

/-- Restriction of `IsWeakHelmholtzOn` to a smaller open set `Ω' ≤ Ω`. -/
theorem IsWeakHelmholtzOn.mono {Ω' : Opens E} (h : IsWeakHelmholtzOn μ Ω lam u) (hΩ : Ω' ≤ Ω) :
    IsWeakHelmholtzOn μ Ω' lam u :=
  ⟨h.locallyIntegrableOn.mono_set hΩ, fun φ ↦ h.integral_add_mul_smul_eq_zero
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- The zero function satisfies `IsWeakHelmholtzOn` for all `μ`, `Ω`, and `λ`. -/
@[simp]
theorem isWeakHelmholtzOn_zero : IsWeakHelmholtzOn μ Ω lam (0 : E → F) :=
  ⟨locallyIntegrableOn_zero, fun _ ↦ by simp⟩

/-- Scalar multiplication preserves `IsWeakHelmholtzOn`. -/
theorem IsWeakHelmholtzOn.const_smul (h : IsWeakHelmholtzOn μ Ω lam u) (c : ℝ) :
    IsWeakHelmholtzOn μ Ω lam (c • u) :=
  ⟨h.locallyIntegrableOn.smul c, fun φ ↦ by
    simp only [Pi.smul_apply, smul_comm _ c, integral_smul,
      h.integral_add_mul_smul_eq_zero φ, smul_zero]⟩

/-- Negation preserves `IsWeakHelmholtzOn`. -/
theorem IsWeakHelmholtzOn.neg (h : IsWeakHelmholtzOn μ Ω lam u) :
    IsWeakHelmholtzOn μ Ω lam (-u) :=
  ⟨h.locallyIntegrableOn.neg, fun φ ↦ by
    simp only [Pi.neg_apply, smul_neg, integral_neg, h.integral_add_mul_smul_eq_zero φ,
      neg_zero]⟩

section OpensMeasurable

variable [OpensMeasurableSpace E]

private lemma integrable_add_mul_smul (hu : LocallyIntegrableOn u Ω μ) (lam : ℝ)
    (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ (Δ (φ : E → ℝ) x + lam * φ x) • u x) μ := by
  have h1 : Integrable (fun x ↦ Δ (φ : E → ℝ) x • u x) μ := by
    simpa only [TestFunction.laplacianCLM_apply] using
      TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E (𝓓(Ω, ℝ)) φ) hu
  have h2 : Integrable (fun x ↦ (lam * φ x) • u x) μ := by
    refine ((TestFunction.integrable_smul φ hu).smul lam).congr (ae_of_all _ fun x ↦ ?_)
    simp [Pi.smul_apply, mul_smul]
  exact (h1.add h2).congr (ae_of_all _ fun x ↦ by simp [Pi.add_apply, add_smul])

omit [OpensMeasurableSpace E] in
/-- Almost-everywhere congruence on `Ω` preserves `IsWeakHelmholtzOn`. -/
theorem IsWeakHelmholtzOn.congr_ae {u' : E → F} (h : IsWeakHelmholtzOn μ Ω lam u)
    (hu : u =ᵐ[μ.restrict Ω] u') : IsWeakHelmholtzOn μ Ω lam u' := by
  refine ⟨h.locallyIntegrableOn.congr hu, fun φ ↦ ?_⟩
  rw [← h.integral_add_mul_smul_eq_zero φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hu] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · have h1 : Δ (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦
      hxΩ (φ.tsupport_subset (tsupport_laplacian_subset _ h'))
    have h2 : (φ : E → ℝ) x = 0 := φ.zero_on_compl hxΩ
    rw [h1, h2, mul_zero, add_zero, zero_smul, zero_smul]

/-- Addition preserves `IsWeakHelmholtzOn`. -/
theorem IsWeakHelmholtzOn.add {u₁ u₂ : E → F} (h₁ : IsWeakHelmholtzOn μ Ω lam u₁)
    (h₂ : IsWeakHelmholtzOn μ Ω lam u₂) : IsWeakHelmholtzOn μ Ω lam (u₁ + u₂) := by
  refine ⟨h₁.locallyIntegrableOn.add h₂.locallyIntegrableOn, fun φ ↦ ?_⟩
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (integrable_add_mul_smul h₁.locallyIntegrableOn lam φ)
    (integrable_add_mul_smul h₂.locallyIntegrableOn lam φ),
    h₁.integral_add_mul_smul_eq_zero φ, h₂.integral_add_mul_smul_eq_zero φ, add_zero]

/-- Subtraction preserves `IsWeakHelmholtzOn`. -/
theorem IsWeakHelmholtzOn.sub {u₁ u₂ : E → F} (h₁ : IsWeakHelmholtzOn μ Ω lam u₁)
    (h₂ : IsWeakHelmholtzOn μ Ω lam u₂) : IsWeakHelmholtzOn μ Ω lam (u₁ - u₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

end OpensMeasurable

/-- At `λ = 0`, `IsWeakHelmholtzOn μ Ω 0 u` coincides with `WeaklyHarmonicOn μ Ω u`. -/
theorem isWeakHelmholtzOn_zero_iff_weaklyHarmonicOn :
    IsWeakHelmholtzOn μ Ω 0 u ↔ WeaklyHarmonicOn μ Ω u := by
  simp [isWeakHelmholtzOn_iff, weaklyHarmonicOn_iff]

end WeakHelmholtzDefs

/-! ### 2. Dimensional Harmonic Lifting, Classical Analyticity, and Interior UCP -/

section DimensionalLift

/-- Smooth lifting factor `g_λ(t)` satisfying `g_λ''(t) = λ g_λ(t)` and `g_λ(0) = 1`:
`cosh(√λ t)` for `λ ≥ 0` and `cos(√(-λ) t)` for `λ < 0`. -/
def helmholtzLiftFactor (lam t : ℝ) : ℝ :=
  if 0 ≤ lam then Real.cosh (Real.sqrt lam * t) else Real.cos (Real.sqrt (-lam) * t)

/-- Formula for `helmholtzLiftFactor` when `0 ≤ lam`. -/
theorem helmholtzLiftFactor_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    helmholtzLiftFactor lam t = Real.cosh (Real.sqrt lam * t) := by
  simp [helmholtzLiftFactor, hlam]

/-- Formula for `helmholtzLiftFactor` when `lam < 0`. -/
theorem helmholtzLiftFactor_of_neg {lam : ℝ} (hlam : lam < 0) (t : ℝ) :
    helmholtzLiftFactor lam t = Real.cos (Real.sqrt (-lam) * t) := by
  simp [helmholtzLiftFactor, not_le.mpr hlam]

/-- Value at `t = 0`: `helmholtzLiftFactor lam 0 = 1`. -/
@[simp]
theorem helmholtzLiftFactor_zero (lam : ℝ) : helmholtzLiftFactor lam 0 = 1 := by
  by_cases hlam : 0 ≤ lam
  · simp [helmholtzLiftFactor_of_nonneg hlam]
  · simp [helmholtzLiftFactor_of_neg (lt_of_not_ge hlam)]

/-- Global `C^∞` smoothness of `t ↦ helmholtzLiftFactor lam t`. -/
theorem contDiff_helmholtzLiftFactor (lam : ℝ) :
    ContDiff ℝ ∞ (helmholtzLiftFactor lam) := by
  by_cases hlam : 0 ≤ lam
  · rw [show helmholtzLiftFactor lam = fun t ↦ Real.cosh (Real.sqrt lam * t) from
      funext (helmholtzLiftFactor_of_nonneg hlam)]
    exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  · rw [show helmholtzLiftFactor lam = fun t ↦ Real.cos (Real.sqrt (-lam) * t) from
      funext (helmholtzLiftFactor_of_neg (lt_of_not_ge hlam))]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- Second-order linear ODE `deriv (deriv (helmholtzLiftFactor lam)) t = lam * helmholtzLiftFactor
lam t`. -/
theorem deriv_deriv_helmholtzLiftFactor (lam t : ℝ) :
    deriv (deriv (helmholtzLiftFactor lam)) t = lam * helmholtzLiftFactor lam t := by
  by_cases hlam : 0 ≤ lam
  · rw [show helmholtzLiftFactor lam = fun s ↦ Real.cosh (Real.sqrt lam * s) from
      funext (helmholtzLiftFactor_of_nonneg hlam)]
    set a : ℝ := Real.sqrt lam
    have h1 : deriv (fun s ↦ Real.cosh (a * s)) = fun s ↦ a * Real.sinh (a * s) := funext fun s ↦ by
      have hd : HasDerivAt (fun x ↦ Real.cosh (a * x)) (a * Real.sinh (a * s)) s := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_cosh (a * s)).comp s (by simpa using (hasDerivAt_id s).const_mul a)
      exact hd.deriv
    have hd2 : HasDerivAt (fun s ↦ a * Real.sinh (a * s)) (a * (a * Real.cosh (a * t))) t := by
      have hs : HasDerivAt (fun s ↦ Real.sinh (a * s)) (a * Real.cosh (a * t)) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_sinh (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
      exact hs.const_mul a
    rw [h1, hd2.deriv, ← mul_assoc, Real.mul_self_sqrt hlam]
  · have hneg : lam < 0 := lt_of_not_ge hlam
    rw [show helmholtzLiftFactor lam = fun s ↦ Real.cos (Real.sqrt (-lam) * s) from
      funext (helmholtzLiftFactor_of_neg hneg)]
    set a : ℝ := Real.sqrt (-lam)
    have h1 : deriv (fun s ↦ Real.cos (a * s)) = fun s ↦ -(a * Real.sin (a * s)) :=
      funext fun s ↦ by
        have hd : HasDerivAt (fun x ↦ Real.cos (a * x)) (-(a * Real.sin (a * s))) s := by
          have h := (Real.hasDerivAt_cos (a * s)).comp s
            (by simpa using (hasDerivAt_id s).const_mul a)
          simpa [Function.comp_def, mul_comm, neg_mul] using h
        exact hd.deriv
    have hd2 : HasDerivAt (fun s ↦ -(a * Real.sin (a * s)))
        (-(a * (a * Real.cos (a * t)))) t := by
      have hs : HasDerivAt (fun s ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_sin (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
      exact (hs.const_mul a).neg
    rw [h1, hd2.deriv]
    have ha2 : a * a = -lam := Real.mul_self_sqrt (by linarith)
    calc
      -(a * (a * Real.cos (a * t))) = -((a * a) * Real.cos (a * t)) := by ring
      _ = -(-lam * Real.cos (a * t)) := by rw [ha2]
      _ = lam * Real.cos (a * t) := by ring

/-- Positivity of `helmholtzLiftFactor lam` on a small open neighborhood `(-δ, δ)` around `0`. -/
theorem exists_pos_forall_mem_Ioo_helmholtzLiftFactor_pos (lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, 0 < helmholtzLiftFactor lam t := by
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < helmholtzLiftFactor lam t :=
    (contDiff_helmholtzLiftFactor lam).continuous.continuousAt.eventually
      (by rw [helmholtzLiftFactor_zero]; exact Ioi_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ht

/-- Every `C²` solution `w : E → F` of the homogeneous Helmholtz equation `Δ w + lam • w = 0` on
an open subset `Ω` of a finite-dimensional real inner product space `E`, taking values in a
finite-dimensional real normed space `F`, is real analytic on `Ω`. -/
theorem analyticOnNhd_of_helmholtz
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) (lam : ℝ) {w : E → F}
    (hw_diff : ContDiffOn ℝ 2 w Ω)
    (hw_pde : ∀ x ∈ Ω, Δ w x + lam • w x = 0) :
    AnalyticOnNhd ℝ w Ω := by
  let π₁ : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
  let π₂ : WithLp 2 (E × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E ℝ
  let bE := stdOrthonormalBasis ℝ E
  let bProd : OrthonormalBasis (Fin (Module.finrank ℝ E) ⊕ Unit) ℝ (WithLp 2 (E × ℝ)) :=
    bE.prod (OrthonormalBasis.singleton Unit ℝ)
  have : FiniteDimensional ℝ (WithLp 2 (E × ℝ)) := bProd.toBasis.finiteDimensional_of_finite
  let Ω_cyl : Set (WithLp 2 (E × ℝ)) := π₁ ⁻¹' Ω
  have hΩ_cyl : IsOpen Ω_cyl := hΩ.preimage π₁.continuous
  let g_lift : ℝ → ℝ := helmholtzLiftFactor lam
  have hg_lift : ContDiff ℝ 2 g_lift := (contDiff_helmholtzLiftFactor lam).of_le (by simp)
  let f : WithLp 2 (E × ℝ) → ℝ := g_lift ∘ π₂
  have hf : ContDiff ℝ 2 f := hg_lift.comp_continuousLinearMap
  let g : WithLp 2 (E × ℝ) → F := w ∘ π₁
  have hg : ContDiffOn ℝ 2 g Ω_cyl := hw_diff.comp_continuousLinearMap π₁
  let Φ : WithLp 2 (E × ℝ) → F := fun p ↦ f p • g p
  have hΦ : ContDiffOn ℝ 2 Φ Ω_cyl := hf.contDiffOn.smul hg
  have hΔΦ : ∀ p ∈ Ω_cyl, Δ Φ p = 0 := by
    intro p hp
    have hΔf : Δ f p = lam * helmholtzLiftFactor lam (π₂ p) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f bProd]
      dsimp only
      rw [Fintype.sum_sum_type, Fintype.sum_unique (f := fun j : Unit ↦
        iteratedFDeriv ℝ 2 f p ![bProd (.inr j), bProd (.inr j)])]
      have hinl : ∀ i, iteratedFDeriv ℝ 2 f p ![bProd (.inl i), bProd (.inl i)] = 0 := fun i ↦ by
        rw [π₂.iteratedFDeriv_comp_right hg_lift p le_rfl,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        exact (iteratedFDeriv ℝ 2 g_lift (π₂ p)).map_coord_zero 0
          (by simp [π₂, bProd, OrthonormalBasis.prod_apply])
      have hinr : iteratedFDeriv ℝ 2 f p ![bProd (.inr ()), bProd (.inr ())] =
          lam * helmholtzLiftFactor lam (π₂ p) := by
        rw [π₂.iteratedFDeriv_comp_right hg_lift p le_rfl,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        have harg : (fun j : Fin 2 ↦ π₂ (![bProd (.inr ()), bProd (.inr ())] j)) =
            fun _ : Fin 2 ↦ (1 : ℝ) := by
          ext j; fin_cases j <;> simp [π₂, bProd, OrthonormalBasis.prod_apply]
        rw [harg, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
        exact deriv_deriv_helmholtzLiftFactor lam (π₂ p)
      simp [hinl, hinr]
    have hΔg : Δ g p = Δ w (π₁ p) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g bProd,
        laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      dsimp only
      rw [Fintype.sum_sum_type, Fintype.sum_unique (f := fun j : Unit ↦
        iteratedFDeriv ℝ 2 g p ![bProd (.inr j), bProd (.inr j)])]
      have hder : ∀ v : WithLp 2 (E × ℝ),
          iteratedFDeriv ℝ 2 g p ![v, v] = iteratedFDeriv ℝ 2 w (π₁ p) ![π₁ v, π₁ v] := fun v ↦ by
        rw [← iteratedFDerivWithin_of_isOpen 2 hΩ_cyl hp,
          π₁.iteratedFDerivWithin_comp_right hw_diff hΩ.uniqueDiffOn hΩ_cyl.uniqueDiffOn
            hp le_rfl,
          iteratedFDerivWithin_of_isOpen 2 hΩ hp,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        congr 1; ext j; fin_cases j <;> rfl
      have hinr : iteratedFDeriv ℝ 2 g p ![bProd (.inr ()), bProd (.inr ())] = 0 := by
        rw [hder]
        exact (iteratedFDeriv ℝ 2 w (π₁ p)).map_coord_zero 0
          (by simp [π₁, bProd, OrthonormalBasis.prod_apply])
      have hinl : ∀ i, iteratedFDeriv ℝ 2 g p ![bProd (.inl i), bProd (.inl i)] =
          iteratedFDeriv ℝ 2 w (π₁ p) ![bE i, bE i] := fun i ↦ by
        rw [hder]; simp [π₁, bProd, OrthonormalBasis.prod_apply]
      simp [hinr, hinl, bE]
    have hcross : fderiv ℝ g p (∇ f p) = 0 := by
      have hfg' : fderiv ℝ g p = (fderiv ℝ w (π₁ p)).comp π₁ :=
        (((hw_diff.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.comp
          p π₁.hasFDerivAt).fderiv
      have hff' : fderiv ℝ f p = (fderiv ℝ g_lift (π₂ p)).comp π₂ :=
        (((hg_lift.differentiable (by norm_num)) (π₂ p)).hasFDerivAt.comp p π₂.hasFDerivAt).fderiv
      let u : E := π₁ (∇ f p)
      let q : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, (0 : ℝ))
      have hu0 : u = 0 := inner_self_eq_zero.mp <| by
        have h1 : ⟪∇ f p, q⟫_ℝ = ⟪u, u⟫_ℝ := by
          rw [WithLp.prod_inner_apply]
          simp only [q, u, π₁, WithLp.fstL_apply, inner_zero_right, add_zero]; rfl
        have h2 : ⟪∇ f p, q⟫_ℝ = 0 := by rw [inner_gradient_left, hff']; simp [q, π₂]
        exact h1.symm.trans h2
      rw [hfg', ContinuousLinearMap.comp_apply]
      change fderiv ℝ w (π₁ p) u = 0
      rw [hu0, map_zero]
    have hΦ_eq : Δ Φ p = f p • Δ g p + (2 : ℝ) • fderiv ℝ g p (∇ f p) + Δ f p • g p :=
      (hf.contDiffAt).laplacian_fun_smul (hg.contDiffAt (hΩ_cyl.mem_nhds hp))
    rw [hΦ_eq, hΔf, hΔg, hcross, smul_zero, add_zero]
    calc
      f p • Δ w (π₁ p) + (lam * helmholtzLiftFactor lam (π₂ p)) • g p
        = helmholtzLiftFactor lam (π₂ p) • Δ w (π₁ p) +
            helmholtzLiftFactor lam (π₂ p) • (lam • w (π₁ p)) := by
          simp only [f, g, Function.comp_apply, g_lift]; rw [mul_comm lam, smul_smul]
      _ = helmholtzLiftFactor lam (π₂ p) • (Δ w (π₁ p) + lam • w (π₁ p)) := by rw [smul_add]
      _ = 0 := by rw [hw_pde (π₁ p) hp, smul_zero]
  have hΦ_harm : HarmonicOnNhd Φ Ω_cyl := fun p hp ↦
    ⟨hΦ.contDiffAt (hΩ_cyl.mem_nhds hp),
      eventuallyEq_of_mem (hΩ_cyl.mem_nhds hp) fun q hq ↦ hΔΦ q hq⟩
  have hΦ_an : AnalyticOnNhd ℝ Φ Ω_cyl := hΦ_harm.analyticOnNhd
  let ι₀ : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hcomp : Φ ∘ ι₀ = w := by ext x; simp [Φ, f, g, g_lift, π₁, π₂, ι₀]
  intro x hx
  have h_an : AnalyticAt ℝ (Φ ∘ ι₀) x :=
    (hΦ_an (ι₀ x) (by simpa [Ω_cyl, π₁, ι₀] using hx)).comp (ι₀.analyticAt x)
  rwa [hcomp] at h_an

/-- Unique continuation for `C²` solutions of the homogeneous Helmholtz equation `Δ w + lam • w = 0`
on a preconnected open domain `Ω ⊆ E`: any solution vanishing on a neighborhood of a point
`x₀ ∈ Ω` vanishes identically on `Ω`. -/
theorem eqOn_zero_of_helmholtz_of_eq_zero_eventually
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (lam : ℝ) {w : E → F}
    (hw_diff : ContDiffOn ℝ 2 w Ω)
    (hw_pde : ∀ x ∈ Ω, Δ w x + lam • w x = 0)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hw_ev : w =ᶠ[𝓝 x₀] 0) :
    ∀ x ∈ Ω, w x = 0 :=
  (analyticOnNhd_of_helmholtz hΩ_open lam hw_diff
    hw_pde).eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn hx₀ hw_ev

/-- Complex-valued unique continuation for `C²` solutions of the homogeneous Helmholtz equation
`Δ w + (k : ℂ) ^ 2 * w = 0` on a preconnected open domain `Ω ⊆ E`: any solution vanishing on a
neighborhood of a point `x₀ ∈ Ω` vanishes identically on `Ω`. -/
theorem eqOn_zero_of_helmholtz_complex_of_eq_zero_eventually
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (k : ℝ) {w : E → ℂ}
    (hw_diff : ContDiffOn ℝ 2 w Ω)
    (hw_pde : ∀ x ∈ Ω, Δ w x + ((k : ℂ) ^ 2) * w x = 0)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hw_ev : w =ᶠ[𝓝 x₀] 0) :
    ∀ x ∈ Ω, w x = 0 := by
  refine eqOn_zero_of_helmholtz_of_eq_zero_eventually hΩ_open hΩ_conn (k ^ 2) hw_diff
    (fun x hx ↦ ?_) hx₀ hw_ev
  have hsmul : (k ^ 2) • w x = ((k : ℂ) ^ 2) * w x := by
    rw [Complex.real_smul]; push_cast; rfl
  rw [hsmul]
  exact hw_pde x hx

private lemma isOpen_liftDomain {E : Type*} [NormedAddCommGroup E] (Ω : Opens E) :
    IsOpen (WithLp.ofLp ⁻¹' (Set.univ ×ˢ (Ω : Set E)) : Set (WithLp 2 (ℝ × E))) :=
  ((isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod Ω.isOpen).preimage
    (WithLp.prod_continuous_ofLp 2 ℝ E)

/-- Open lifted cylinder `ℝ × Ω` inside `WithLp 2 (ℝ × E)`. -/
def liftDomain {E : Type*} [NormedAddCommGroup E]
    (Ω : Opens E) : Opens (WithLp 2 (ℝ × E)) :=
  ⟨WithLp.ofLp ⁻¹' (Set.univ ×ˢ (Ω : Set E)), isOpen_liftDomain Ω⟩

/-- Underlying set of `liftDomain`. -/
theorem coe_liftDomain {E : Type*} [NormedAddCommGroup E]
    (Ω : Opens E) :
    (liftDomain Ω : Set (WithLp 2 (ℝ × E))) = WithLp.ofLp ⁻¹' (Set.univ ×ˢ (Ω : Set E)) := by
  rfl

/-- Membership characterization for `liftDomain`. -/
@[simp, grind =]
theorem mem_liftDomain_iff {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens E} {p : WithLp 2 (ℝ × E)} :
    p ∈ liftDomain Ω ↔ (WithLp.ofLp p).2 ∈ Ω :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

private lemma isPreconnected_liftDomain {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens E} (hconn : IsPreconnected (Ω : Set E)) :
    IsPreconnected (liftDomain Ω : Set (WithLp 2 (ℝ × E))) := by
  have hprod : IsPreconnected (Set.univ ×ˢ (Ω : Set E)) :=
    (isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ)).prod hconn
  have himg : (liftDomain Ω : Set (WithLp 2 (ℝ × E))) =
      (WithLp.homeomorphProd 2 ℝ E).symm '' (Set.univ ×ˢ (Ω : Set E)) := by
    ext p
    simp only [coe_liftDomain, Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ,
      true_and]
    exact ⟨fun hp ↦ ⟨WithLp.ofLp p, hp, (WithLp.homeomorphProd 2 ℝ E).symm_apply_apply p⟩,
      fun ⟨q, hq, hpq⟩ ↦ by
        rw [← hpq]
        change ((WithLp.homeomorphProd 2 ℝ E) ((WithLp.homeomorphProd 2 ℝ E).symm q)).2 ∈ Ω
        simpa only [Homeomorph.apply_symm_apply, SetLike.mem_coe] using hq⟩
  rw [himg]
  exact hprod.image _ (WithLp.homeomorphProd 2 ℝ E).symm.continuous.continuousOn

private lemma hasDerivAt_toLp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (r, x)) (WithLp.toLp 2 ((1 : ℝ), (0 : E))) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (r, (0 : E)))
      (WithLp.toLp 2 ((1 : ℝ), (0 : E))) s :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : E)))
  rw [show (fun r : ℝ ↦ WithLp.toLp 2 (r, x)) =
      fun r : ℝ ↦ WithLp.toLp 2 (r, (0 : E)) + WithLp.toLp 2 ((0 : ℝ), x) from by
    funext r; rw [← WithLp.toLp_add]; simp]
  exact hlin.add_const (WithLp.toLp 2 ((0 : ℝ), x))

private lemma deriv_deriv_toLp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : WithLp 2 (ℝ × E) → ℝ} (hΦ : ContDiff ℝ 2 Φ) (t : ℝ) (x : E) :
    deriv (deriv (fun s : ℝ ↦ Φ (WithLp.toLp 2 (s, x)))) t =
      fderiv ℝ (fun p ↦ fderiv ℝ Φ p (WithLp.toLp 2 ((1 : ℝ), (0 : E))))
        (WithLp.toLp 2 (t, x)) (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
  have hΦdiff : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hΦ0diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  rw [show deriv (fun r : ℝ ↦ Φ (WithLp.toLp 2 (r, x))) = fun s : ℝ ↦
      fderiv ℝ Φ (WithLp.toLp 2 (s, x)) (WithLp.toLp 2 ((1 : ℝ), (0 : E))) from
    funext fun s ↦ ((hΦ0diff _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_toLp_fst x s)).deriv]
  exact (((hΦdiff _).clm_apply (differentiableAt_const _)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_toLp_fst x t)).deriv

private lemma laplacian_prod_eq_deriv_deriv_add_laplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : WithLp 2 (ℝ × E) → ℝ} (hΦ : ContDiff ℝ 2 Φ) (t : ℝ) (x : E) :
    Δ Φ (WithLp.toLp 2 (t, x)) =
      deriv (deriv (fun s : ℝ ↦ Φ (WithLp.toLp 2 (s, x)))) t +
        Δ (fun y : E ↦ Φ (WithLp.toLp 2 (t, y))) x := by
  let e₀ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let B : OrthonormalBasis (Unit ⊕ Fin (Module.finrank ℝ E)) ℝ (WithLp 2 (ℝ × E)) := e₀.prod b
  have hΦdiff : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hΦ0diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  rw [laplacian_eq_sum_fderiv_fderiv_apply B (hΦdiff _), Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton]
  have hBt : B (Sum.inl ()) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by simp [B, e₀]
  have hBx : ∀ i, B (Sum.inr i) = WithLp.toLp 2 ((0 : ℝ), b i) := fun i ↦ by simp [B]
  let ιx : E → WithLp 2 (ℝ × E) := fun y ↦ WithLp.toLp 2 (t, y)
  have hιx_fderiv : ∀ y, HasFDerivAt ιx
      (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) y := fun y ↦
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  have hιx_apply : ∀ v : E,
      ((((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) v) = WithLp.toLp 2 ((0 : ℝ), v) := fun _ ↦ rfl
  have hslice_smooth : ContDiff ℝ 2 (fun y : E ↦ Φ (ιx y)) :=
    hΦ.comp <| ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.contDiff).comp
      (contDiff_const.prodMk contDiff_id)
  have hΔslice : Δ (fun y : E ↦ Φ (WithLp.toLp 2 (t, y))) x =
      ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ Φ (ιx y)) z (b i)) x (b i) :=
    laplacian_eq_sum_fderiv_fderiv_apply b
      ((hslice_smooth.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  have hx_term : ∀ i, fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ Φ (ιx y)) z (b i)) x (b i) =
      fderiv ℝ (fun p ↦ fderiv ℝ Φ p (B (Sum.inr i))) (WithLp.toLp 2 (t, x)) (B (Sum.inr i)) := by
    intro i
    have hinner : (fun z ↦ fderiv ℝ (fun y ↦ Φ (ιx y)) z (b i)) =
        fun z ↦ fderiv ℝ Φ (ιx z) (WithLp.toLp 2 ((0 : ℝ), b i)) := by
      ext z
      change fderiv ℝ (Φ ∘ ιx) z (b i) = _
      rw [((hΦ0diff (ιx z)).hasFDerivAt.comp z (hιx_fderiv z)).fderiv,
        ContinuousLinearMap.comp_apply, hιx_apply (b i)]
    rw [hinner, hBx i]
    have hg_diff : DifferentiableAt ℝ (fun p ↦ fderiv ℝ Φ p (WithLp.toLp 2 ((0 : ℝ), b i)))
        (ιx x) := (hΦdiff (ιx x)).clm_apply (differentiableAt_const _)
    change fderiv ℝ ((fun p ↦ fderiv ℝ Φ p (WithLp.toLp 2 ((0 : ℝ), b i))) ∘ ιx) x (b i) = _
    rw [(hg_diff.hasFDerivAt.comp x (hιx_fderiv x)).fderiv,
      ContinuousLinearMap.comp_apply, hιx_apply (b i)]
  rw [deriv_deriv_toLp_fst hΦ t x, ← hBt, hΔslice]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (hx_term i).symm

private def testFunctionSliceX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (Φ : 𝓓(liftDomain Ω, ℝ)) (t : ℝ) : 𝓓(Ω, ℝ) where
  toFun x := Φ (WithLp.toLp 2 (t, x))
  contDiff' := Φ.contDiff.comp <|
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.contDiff).comp
      (contDiff_const.prodMk contDiff_id)
  hasCompactSupport' := Φ.hasCompactSupport.comp_isClosedEmbedding <|
    (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
      (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight t) (isClosedMap_prodMk_left t))
  tsupport_subset' := fun x hx ↦ by
    let g : E → WithLp 2 (ℝ × E) := fun y ↦ WithLp.toLp 2 (t, y)
    have hcont : Continuous g :=
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (continuous_const.prodMk continuous_id)
    have hsub : tsupport (fun y : E ↦ Φ (g y)) ⊆ g ⁻¹' tsupport (Φ : WithLp 2 (ℝ × E) → ℝ) :=
      closure_minimal (fun y hy ↦ subset_tsupport _ hy) ((isClosed_tsupport _).preimage hcont)
    exact (Φ.tsupport_subset (hsub hx)).2

private def testFunctionSliceT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (Φ : 𝓓(liftDomain Ω, ℝ)) (x : E) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun t := Φ (WithLp.toLp 2 (t, x))
  contDiff' := Φ.contDiff.comp <|
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.contDiff).comp
      (contDiff_id.prodMk contDiff_const)
  hasCompactSupport' := Φ.hasCompactSupport.comp_isClosedEmbedding <|
    (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
      (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft x) (isClosedMap_prodMk_right x))
  tsupport_subset' := by simp

private lemma integrable_continuous_mul_prod_of_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K_t : Set ℝ} {K_x : Set E} (hKt : IsCompact K_t) (hKx : IsCompact K_x)
    {M : ℝ × E → ℝ} (hM_cont : Continuous M) {f f₀ : ℝ × E → ℝ}
    (hf_supp : ∀ q, q ∉ K_t ×ˢ K_x → f q = 0)
    (hf_eq : ∀ q ∈ K_t ×ˢ K_x, f q = M q * f₀ q)
    (hf₀_int : IntegrableOn f₀ (K_t ×ˢ K_x) (volume.prod volume)) :
    Integrable f (volume.prod volume) := by
  classical
  have hK_cpt : IsCompact (K_t ×ˢ K_x) := hKt.prod hKx
  have hK_meas : MeasurableSet (K_t ×ˢ K_x) := hK_cpt.measurableSet
  have hprod_int : IntegrableOn (fun q ↦ M q * f₀ q) (K_t ×ˢ K_x) (volume.prod volume) := by
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hM_cont.continuousOn
    refine hf₀_int.bdd_mul (c := B) (hM_cont.continuousOn.aestronglyMeasurable hK_meas) ?_
    exact ae_restrict_of_forall_mem hK_meas hB
  refine (integrableOn_iff_integrable_of_support_subset (s := K_t ×ˢ K_x)
    (fun q hq ↦ by_contra fun hnq ↦ hq (hf_supp q hnq))).mp ?_
  exact hprod_int.congr_fun (fun q hq ↦ (hf_eq q hq).symm) hK_meas

/-- **Dimensional harmonic lifting**: if `u : E → ℝ` satisfies `IsWeakHelmholtzOn volume Ω lam u`,
then `H(t, x) := u(x) · helmholtzLiftFactor lam t` is weakly harmonic on the lifted cylinder
`ℝ × Ω ⊆ WithLp 2 (ℝ × E)`. -/
theorem weaklyHarmonicOn_helmholtzLift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {lam : ℝ}
    {u : E → ℝ} (hu : IsWeakHelmholtzOn volume Ω lam u) :
    WeaklyHarmonicOn volume (liftDomain Ω)
      (fun p : WithLp 2 (ℝ × E) ↦
        u (WithLp.ofLp p).2 * helmholtzLiftFactor lam (WithLp.ofLp p).1) := by
  let g : ℝ → ℝ := helmholtzLiftFactor lam
  let H : WithLp 2 (ℝ × E) → ℝ := fun p ↦ u (WithLp.ofLp p).2 * g (WithLp.ofLp p).1
  have hg_cd : ContDiff ℝ ∞ g := contDiff_helmholtzLiftFactor lam
  have hu_loc : LocallyIntegrableOn u (Ω : Set E) volume := hu.locallyIntegrableOn
  have hH_loc : LocallyIntegrableOn H (liftDomain Ω : Set (WithLp 2 (ℝ × E))) volume := by
    rw [locallyIntegrableOn_iff ⟨_, Set.univ, (liftDomain Ω).isOpen, isClosed_univ,
      (Set.inter_univ _).symm⟩]
    intro K hK_sub hK_cpt
    let K_prod : Set (ℝ × E) := WithLp.ofLp '' K
    have hK_prod_cpt : IsCompact K_prod := hK_cpt.image (WithLp.prod_continuous_ofLp 2 ℝ E)
    let K_t : Set ℝ := Prod.fst '' K_prod
    let K_x : Set E := Prod.snd '' K_prod
    have hKx_sub : K_x ⊆ (Ω : Set E) := by
      rintro x ⟨⟨t, y⟩, ⟨p, hpK, hpy⟩, rfl⟩
      have h : (WithLp.ofLp p).2 ∈ (Ω : Set E) := (hK_sub hpK).2
      rwa [hpy] at h
    have hprod_int : IntegrableOn (fun q : ℝ × E ↦ g q.1 * u q.2) (K_t ×ˢ K_x)
        (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact (hg_cd.continuous.continuousOn.integrableOn_compact
        (hK_prod_cpt.image continuous_fst)).mul_prod
        (hu_loc.integrableOn_compact_subset hKx_sub (hK_prod_cpt.image continuous_snd))
    have hK_prod_int : IntegrableOn (fun q : ℝ × E ↦ u q.2 * g q.1) K_prod
        (volume.prod volume) := by
      simpa only [mul_comm] using hprod_int.mono_set fun q hq ↦ ⟨⟨q, hq, rfl⟩, ⟨q, hq, rfl⟩⟩
    have hpre : K = WithLp.ofLp ⁻¹' K_prod :=
      ((WithLp.homeomorphProd 2 ℝ E).preimage_image K).symm
    change IntegrableOn (fun p ↦ u (WithLp.ofLp p).2 * g (WithLp.ofLp p).1) K volume
    rw [hpre]
    exact ((WithLp.volume_preserving_ofLp ℝ E).integrableOn_comp_preimage
      (WithLp.homeomorphProd 2 ℝ E).measurableEmbedding).mpr hK_prod_int
  rw [weaklyHarmonicOn_iff]
  refine ⟨hH_loc, fun Φ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hΦ_smooth : ContDiff ℝ 2 (Φ : WithLp 2 (ℝ × E) → ℝ) := Φ.contDiff.of_le (by simp)
  have hK_sub : tsupport (Φ : WithLp 2 (ℝ × E) → ℝ) ⊆ (liftDomain Ω : Set _) := Φ.tsupport_subset
  let K_prod : Set (ℝ × E) := WithLp.ofLp '' tsupport (Φ : WithLp 2 (ℝ × E) → ℝ)
  have hKp_cpt : IsCompact K_prod := Φ.hasCompactSupport.image (WithLp.prod_continuous_ofLp 2 ℝ E)
  let K_t : Set ℝ := Prod.fst '' K_prod
  let K_x : Set E := Prod.snd '' K_prod
  have hKt_cpt : IsCompact K_t := hKp_cpt.image continuous_fst
  have hKx_cpt : IsCompact K_x := hKp_cpt.image continuous_snd
  have hKx_sub : K_x ⊆ (Ω : Set E) := by
    rintro x ⟨⟨t, y⟩, ⟨p, hpK, hpy⟩, rfl⟩
    have h : (WithLp.ofLp p).2 ∈ (Ω : Set E) := (hK_sub hpK).2
    rwa [hpy] at h
  have hmp_to : MeasurePreserving (@WithLp.toLp 2 (ℝ × E)) (volume.prod volume) volume :=
    WithLp.volume_preserving_toLp ℝ E
  rw [← hmp_to.integral_comp (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding]
  let M1 : ℝ × E → ℝ := fun q ↦ deriv (deriv (fun s : ℝ ↦ Φ (WithLp.toLp 2 (s, q.2)))) q.1
  let M2 : ℝ × E → ℝ := fun q ↦ Δ (fun y : E ↦ Φ (WithLp.toLp 2 (q.1, y))) q.2
  let M3 : ℝ × E → ℝ := fun q ↦ lam * Φ (WithLp.toLp 2 q)
  let ug : ℝ × E → ℝ := fun q ↦ u q.2 * g q.1
  have h_ug_int : IntegrableOn ug (K_t ×ˢ K_x) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa only [ug, mul_comm] using
      (hg_cd.continuous.continuousOn.integrableOn_compact hKt_cpt).mul_prod
        (hu_loc.integrableOn_compact_subset hKx_sub hKx_cpt)
  have hM1_cont : Continuous M1 := by
    have heq : M1 = fun q ↦ fderiv ℝ (fun p ↦ fderiv ℝ (Φ : WithLp 2 (ℝ × E) → ℝ) p
        (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) (WithLp.toLp 2 q)
        (WithLp.toLp 2 ((1 : ℝ), (0 : E))) :=
      funext fun ⟨t, x⟩ ↦ deriv_deriv_toLp_fst hΦ_smooth t x
    rw [heq]
    have hcont_fd : Continuous (fderiv ℝ fun p ↦ fderiv ℝ (Φ : WithLp 2 (ℝ × E) → ℝ) p
        (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) :=
      ((hΦ_smooth.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero
    exact (hcont_fd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous).clm_apply
      continuous_const
  have hM2_cont : Continuous M2 := by
    rw [show M2 = fun q ↦ Δ (Φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 q) - M1 q from by
      ext ⟨t, x⟩
      exact eq_sub_of_add_eq' (laplacian_prod_eq_deriv_deriv_add_laplacian hΦ_smooth t x).symm]
    exact (hΦ_smooth.continuous_laplacian.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous).sub hM1_cont
  have hM3_cont : Continuous M3 :=
    continuous_const.mul (Φ.contDiff.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous)
  have hnot_prod : ∀ q : ℝ × E, q ∉ K_t ×ˢ K_x →
      WithLp.toLp 2 q ∉ tsupport (Φ : WithLp 2 (ℝ × E) → ℝ) := by
    intro ⟨t, x⟩ hq hmem
    have hqp : (t, x) ∈ K_prod := ⟨WithLp.toLp 2 (t, x), hmem, rfl⟩
    exact hq ⟨⟨(t, x), hqp, rfl⟩, ⟨(t, x), hqp, rfl⟩⟩
  have hM1_supp : ∀ q, q ∉ K_t ×ˢ K_x → M1 q = 0 := by
    intro ⟨t, x⟩ hq
    have hopen : IsOpen ((fun s : ℝ ↦ WithLp.toLp 2 (s, x)) ⁻¹'
        (tsupport (Φ : WithLp 2 (ℝ × E) → ℝ))ᶜ) :=
      (isClosed_tsupport _).isOpen_compl.preimage
        ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (continuous_id.prodMk continuous_const))
    have hev : (fun s : ℝ ↦ Φ (WithLp.toLp 2 (s, x))) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (hnot_prod (t, x) hq)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have hdev : deriv (fun s : ℝ ↦ Φ (WithLp.toLp 2 (s, x))) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev.eventually_nhds] with s (hs : _ =ᶠ[𝓝 s] _)
      exact hs.deriv.eq_of_nhds.trans (deriv_const s 0)
    exact hdev.deriv.eq_of_nhds.trans (deriv_const t 0)
  have hM2_supp : ∀ q, q ∉ K_t ×ˢ K_x → M2 q = 0 := by
    intro ⟨t, x⟩ hq
    have hopen : IsOpen ((fun y : E ↦ WithLp.toLp 2 (t, y)) ⁻¹'
        (tsupport (Φ : WithLp 2 (ℝ × E) → ℝ))ᶜ) :=
      (isClosed_tsupport _).isOpen_compl.preimage
        ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (continuous_const.prodMk continuous_id))
    have hsub_supp : Function.support (fun y : E ↦ Φ (WithLp.toLp 2 (t, y))) ⊆
        ((fun y : E ↦ WithLp.toLp 2 (t, y)) ⁻¹'
          (tsupport (Φ : WithLp 2 (ℝ × E) → ℝ))ᶜ)ᶜ := fun y hy hmem ↦
      hy (image_eq_zero_of_notMem_tsupport hmem)
    have hnot_ts : x ∉ tsupport (fun y : E ↦ Φ (WithLp.toLp 2 (t, y))) := fun hmem ↦
      closure_minimal hsub_supp hopen.isClosed_compl hmem (hnot_prod (t, x) hq)
    dsimp only [M2]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_ts (tsupport_laplacian_subset _ hm)
  have hM3_supp : ∀ q, q ∉ K_t ×ˢ K_x → M3 q = 0 := fun q hq ↦ by
    simp [M3, image_eq_zero_of_notMem_tsupport (hnot_prod q hq)]
  have hF1_int : Integrable (fun q ↦ M1 q * ug q) (volume.prod volume) :=
    integrable_continuous_mul_prod_of_compact hKt_cpt hKx_cpt hM1_cont
      (fun q hq ↦ by simp [hM1_supp q hq]) (fun _ _ ↦ rfl) h_ug_int
  have hF2_int : Integrable (fun q ↦ M2 q * ug q) (volume.prod volume) :=
    integrable_continuous_mul_prod_of_compact hKt_cpt hKx_cpt hM2_cont
      (fun q hq ↦ by simp [hM2_supp q hq]) (fun _ _ ↦ rfl) h_ug_int
  have hF3_int : Integrable (fun q ↦ M3 q * ug q) (volume.prod volume) :=
    integrable_continuous_mul_prod_of_compact hKt_cpt hKx_cpt hM3_cont
      (fun q hq ↦ by simp [hM3_supp q hq]) (fun _ _ ↦ rfl) h_ug_int
  have heq_sum : (fun q : ℝ × E ↦ Δ (Φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 q) *
      H (WithLp.toLp 2 q)) = fun q ↦ M1 q * ug q + M2 q * ug q := by
    ext ⟨t, x⟩
    simp only [H, ug, M1, M2, laplacian_prod_eq_deriv_deriv_add_laplacian hΦ_smooth t x, add_mul]
  rw [heq_sum, integral_add hF1_int hF2_int]
  have hI1 : ∫ q : ℝ × E, M1 q * ug q ∂(volume.prod volume) =
      ∫ q : ℝ × E, M3 q * ug q ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hF1_int, integral_prod_symm _ hF3_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [show (fun t ↦ M1 (t, x) * ug (t, x)) = fun t ↦ (M1 (t, x) * g t) * u x from by
        ext t; simp [ug]; ring,
      show (fun t ↦ M3 (t, x) * ug (t, x)) = fun t ↦ (M3 (t, x) * g t) * u x from by
        ext t; simp [ug]; ring,
      integral_mul_const, integral_mul_const]
    congr 1
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := testFunctionSliceT Φ x
    have h2 := (hg_cd.contDiffOn.of_le (by simp))
      |>.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv (μ := volume) ψ (1 : ℝ)
    rw [show (fun t : ℝ ↦ M1 (t, x) * g t) =
        fun t : ℝ ↦ fderiv ℝ (fun y : ℝ ↦ fderiv ℝ (ψ : ℝ → ℝ) y 1) t 1 • g t from by
          ext t; simp only [M1, smul_eq_mul, fderiv_eq_smul_deriv, one_mul]; rfl,
      show (fun t : ℝ ↦ M3 (t, x) * g t) =
        fun t : ℝ ↦ (ψ : ℝ → ℝ) t • fderiv ℝ (fun y : ℝ ↦ fderiv ℝ g y 1) t 1 from by
          ext t; simp only [M3, smul_eq_mul, fderiv_eq_smul_deriv, one_mul]
          rw [deriv_deriv_helmholtzLiftFactor lam t]; dsimp [ψ, testFunctionSliceT, g]; ring, h2]
  have hI2 : ∫ q : ℝ × E, M2 q * ug q ∂(volume.prod volume) =
      -∫ q : ℝ × E, M3 q * ug q ∂(volume.prod volume) := by
    rw [integral_prod _ hF2_int, integral_prod _ hF3_int, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [show (fun x : E ↦ M2 (t, x) * ug (t, x)) = fun x ↦ (M2 (t, x) * u x) * g t from by
        ext x; simp [ug]; ring,
      show (fun x : E ↦ M3 (t, x) * ug (t, x)) = fun x ↦ (M3 (t, x) * u x) * g t from by
        ext x; simp [ug]; ring,
      integral_mul_const, integral_mul_const, ← neg_mul]
    congr 1
    let φt : 𝓓(Ω, ℝ) := testFunctionSliceX Φ t
    have hW := hu.integral_add_mul_smul_eq_zero φt
    simp only [smul_eq_mul, add_mul] at hW
    have hint1 : Integrable (fun x : E ↦ Δ (φt : E → ℝ) x * u x) volume := by
      simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E (𝓓(Ω, ℝ)) φt) hu_loc
    have hint2 : Integrable (fun x : E ↦ lam * (φt : E → ℝ) x * u x) volume := by
      simpa only [smul_eq_mul, mul_assoc] using
        (TestFunction.integrable_smul φt hu_loc).const_mul lam
    rw [integral_add hint1 hint2] at hW
    exact eq_neg_of_add_eq_zero_left hW
  rw [hI1, hI2, add_neg_cancel]

/-- **Interior unique continuation for weak Helmholtz solutions**: if `u : E → ℝ` satisfies
`IsWeakHelmholtzOn volume Ω lam u` on a preconnected open set `Ω ⊆ E` and `u = 0` a.e. on a
nonempty open subset `V ≤ Ω`, then `u = 0` a.e. on `Ω`. -/
theorem ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω V : Opens E} (hconn : IsPreconnected (Ω : Set E)) (hVO : V ≤ Ω)
    (hVne : (V : Set E).Nonempty) {lam : ℝ} {u : E → ℝ}
    (hu : IsWeakHelmholtzOn volume Ω lam u) (hzero : u =ᵐ[volume.restrict (V : Set E)] 0) :
    u =ᵐ[volume.restrict (Ω : Set E)] 0 := by
  let g : ℝ → ℝ := helmholtzLiftFactor lam
  let H : WithLp 2 (ℝ × E) → ℝ := fun p ↦ u (WithLp.ofLp p).2 * g (WithLp.ofLp p).1
  obtain ⟨H_harm, hH_harm, hH_ae⟩ := (weaklyHarmonicOn_helmholtzLift hu).exists_harmonicOnNhd_ae_eq
  let W : Opens (WithLp 2 (ℝ × E)) := liftDomain V
  have hWV : W ≤ liftDomain Ω := fun p hp ↦ ⟨trivial, hVO hp.2⟩
  have hH_zero_W : H =ᵐ[volume.restrict (W : Set (WithLp 2 (ℝ × E)))] 0 := by
    let S : Set (ℝ × E) := Set.univ ×ˢ (V : Set E)
    have hu_prod : (fun q : ℝ × E ↦ u q.2 * g q.1) =ᵐ[(volume.prod volume).restrict S] 0 := by
      rw [← (by conv_lhs => rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict] :
        volume.prod (volume.restrict (V : Set E)) = (volume.prod volume).restrict S)]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hzero] with ⟨t, x⟩ hx
      simp [hx]
    exact ((WithLp.volume_preserving_ofLp ℝ E).restrict_preimage
      (MeasurableSet.univ.prod V.isOpen.measurableSet)).quasiMeasurePreserving.ae hu_prod
  have hH_harm_zero_W : H_harm =ᵐ[volume.restrict (W : Set (WithLp 2 (ℝ × E)))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hWV) hH_ae,
      hH_zero_W] with p hp1 hp2
    exact hp1.symm.trans hp2
  have hH_eqOn_W : Set.EqOn H_harm 0 (W : Set (WithLp 2 (ℝ × E))) :=
    Measure.eqOn_open_of_ae_eq hH_harm_zero_W W.isOpen
      (hH_harm.mono hWV).contDiffOn.continuousOn continuousOn_const
  obtain ⟨x₀, hx₀⟩ := hVne
  let p₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (0, x₀)
  have hp₀W : p₀ ∈ (W : Set (WithLp 2 (ℝ × E))) := ⟨trivial, hx₀⟩
  have hH_zero_all : Set.EqOn H_harm 0 (liftDomain Ω : Set (WithLp 2 (ℝ × E))) :=
    hH_harm.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_liftDomain hconn) (hWV hp₀W)
      (Filter.mem_of_superset (W.isOpen.mem_nhds hp₀W) hH_eqOn_W)
  have hH_ae_zero : H =ᵐ[volume.restrict (liftDomain Ω : Set (WithLp 2 (ℝ × E)))] 0 := by
    filter_upwards [hH_ae, ae_restrict_mem (liftDomain Ω).isOpen.measurableSet] with p hp_ae hpU
    dsimp only [H]
    rw [hp_ae, hH_zero_all hpU, Pi.zero_apply]
  have hprod_ae_zero : (fun q : ℝ × E ↦ u q.2 * g q.1) =ᵐ[(volume.prod volume).restrict
      (Set.univ ×ˢ (Ω : Set E))] 0 := by
    filter_upwards [((WithLp.volume_preserving_toLp ℝ E).restrict_preimage
      (liftDomain Ω).isOpen.measurableSet).quasiMeasurePreserving.ae hH_ae_zero] with q hq
    exact hq
  rw [← (by rw [← Measure.prod_restrict, Measure.restrict_univ] :
    volume.prod (volume.restrict (Ω : Set E)) =
      (volume.prod volume).restrict ((Set.univ : Set ℝ) ×ˢ (Ω : Set E)))] at hprod_ae_zero
  have h_ae_t := Measure.ae_ae_of_ae_prod hprod_ae_zero
  obtain ⟨δ, hδ, hpos_g⟩ := exists_pos_forall_mem_Ioo_helmholtzLiftFactor_pos lam
  have hIoo_pos : 0 < volume (Set.Ioo (-δ) δ) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hex_t : ∃ t ∈ Set.Ioo (-δ) δ, ∀ᵐ x : E ∂volume.restrict (Ω : Set E), u x * g t = 0 := by
    by_contra hno
    have hsub :
        Set.Ioo (-δ) δ ⊆ {a : ℝ | ¬ ∀ᵐ x : E ∂volume.restrict (Ω : Set E), u x * g a = 0} :=
      fun t ht h ↦ hno ⟨t, ht, h⟩
    exact hIoo_pos.ne' (measure_mono_null hsub (ae_iff.mp h_ae_t))
  obtain ⟨t₀, ht₀, hxt₀⟩ := hex_t
  filter_upwards [hxt₀] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (hpos_g t₀ ht₀).ne'

/-- Haar-measure generalization of `ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open`:
for any additive Haar measure `μ` on finite-dimensional `E`, `IsWeakHelmholtzOn μ Ω lam u` on
preconnected `Ω` with `u = 0` `μ`-a.e. on nonempty open `V ≤ Ω` implies `u = 0` `μ`-a.e. on `Ω`.
-/
theorem ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open_haar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω V : Opens E} (hconn : IsPreconnected (Ω : Set E)) (hVO : V ≤ Ω)
    (hVne : (V : Set E).Nonempty) {lam : ℝ} {u : E → ℝ}
    (hu : IsWeakHelmholtzOn μ Ω lam u) (hzero : u =ᵐ[μ.restrict (V : Set E)] 0) :
    u =ᵐ[μ.restrict (Ω : Set E)] 0 := by
  have hμ_eq : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  have hc_rpos : 0 < (Measure.addHaarScalarFactor μ volume : ℝ) :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have hc_ne : (Measure.addHaarScalarFactor μ volume : ℝ≥0∞) ≠ 0 :=
    (ENNReal.coe_pos.mpr hc_rpos).ne'
  have hvol_loc : LocallyIntegrableOn u (Ω : Set E) volume := fun x hx ↦ by
    obtain ⟨s, hs, hints⟩ := hu.locallyIntegrableOn x hx
    refine ⟨s, hs, ?_⟩
    dsimp only [IntegrableOn] at hints ⊢
    rw [hμ_eq, ← Measure.coe_nnreal_smul, Measure.restrict_smul] at hints
    exact (integrable_smul_measure hc_ne ENNReal.coe_ne_top).mp hints
  have hvol_wh : IsWeakHelmholtzOn volume Ω lam u := by
    refine ⟨hvol_loc, fun φ ↦ ?_⟩
    have hμ_id := hu.integral_add_mul_smul_eq_zero φ
    rw [hμ_eq, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hμ_id
    exact (mul_eq_zero.mp hμ_id).resolve_left hc_rpos.ne'
  have hvol_zero : u =ᵐ[volume.restrict (V : Set E)] 0 := by
    rw [hμ_eq, ← Measure.coe_nnreal_smul, Measure.restrict_smul,
      Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc_ne] at hzero
    exact hzero
  have hvol_out := ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open hconn hVO hVne hvol_wh hvol_zero
  rw [hμ_eq, ← Measure.coe_nnreal_smul, Measure.restrict_smul,
    Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc_ne]
  exact hvol_out

end DimensionalLift

/-! ### 3. Exterior Points, Cutoff Trace Commutation, and Robin Boundary Unique Continuation -/

section RobinBoundaryUCP

private lemma grad_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ} {x : E}
    (hx : x ∉ tsupport φ) :
    ∇ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [_root_.gradient, hev.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]

/-- On any domain `Ω ⊆ ℝᵐ` with `HasLipschitzBoundary r₀ M Ω`, every open ball `ball z₀ r`
(`r > 0`) centered at a boundary point `z₀ ∈ frontier Ω` contains a point strictly outside
`closure Ω`, so `ball z₀ r ∩ (closure Ω)ᶜ` is open and nonempty. -/
theorem exists_exterior_mem_ball_of_hasLipschitzBoundary {m : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hL : HasLipschitzBoundary r₀ M Ω)
    {z₀ : EuclideanSpace ℝ (Fin m)} (hz₀ : z₀ ∈ frontier Ω) {r : ℝ} (hr : 0 < r) :
    ∃ x : EuclideanSpace ℝ (Fin m), x ∈ ball z₀ r ∧ x ∉ closure Ω := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hm, hr₀, hM, hopen, hcharts⟩
  obtain ⟨C, hcent, h0, _, hmatch⟩ := hcharts z₀ hz₀
  let δ : ℝ := min r r₀ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hr hr₀)
  have hδ_lt_r : δ < r := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_left _ _)
  have hδ_lt_r₀ : δ < r₀ := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_right _ _)
  let y : EuclideanSpace ℝ (Fin m) := @euclideanSplitJoin m 0 (-δ)
  have hy_norm : ‖y‖ = δ := by
    nlinarith [norm_nonneg y, show ‖y‖ ^ 2 = δ ^ 2 by rw [norm_sq_euclideanSplitJoin hm]; simp]
  let x : EuclideanSpace ℝ (Fin m) := C.fromCoord y
  have hx_ball_r : x ∈ ball z₀ r := by
    dsimp only [x]
    rw [mem_ball, ← hcent, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
      C.rotation.symm.norm_map, hy_norm]
    exact hδ_lt_r
  have hx_ball_r₀ : x ∈ ball C.center r₀ := by
    dsimp only [x]
    rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
      C.rotation.symm.norm_map, hy_norm]
    exact hδ_lt_r₀
  have hy_cyl : C.toCoord x ∈ boundaryCylinder m r₀ M :=
    C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hx_ball_r₀
  have hy_eq : C.toCoord x = y := C.toCoord_fromCoord y
  have hx_not_Ω : x ∉ Ω := fun hxΩ ↦ by
    have hmem : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder m r₀ M := ⟨⟨x, hxΩ, rfl⟩, hy_cyl⟩
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1, mem_ofPred_eq, hy_eq,
      tangentialCoord_euclideanSplitJoin, h0, verticalCoord_euclideanSplitJoin hm] at hmem
    linarith [hmem.2]
  have hx_not_fr : x ∉ frontier Ω := fun hxfr ↦ by
    have hmem : C.toCoord x ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder m r₀ M :=
      ⟨⟨x, hxfr, rfl⟩, hy_cyl⟩
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).2, mem_ofPred_eq, hy_eq,
      tangentialCoord_euclideanSplitJoin, h0, verticalCoord_euclideanSplitJoin hm] at hmem
    linarith [hmem.2]
  refine ⟨x, hx_ball_r, fun hxcl ↦ ?_⟩
  rw [← hopen.interior_eq] at hx_not_Ω
  exact hx_not_fr ⟨hxcl, hx_not_Ω⟩

private lemma dense_setOf_exists_continuous_value_ae_eq {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    Dense {u : W1p volume Ω 2 | ∃ f : EuclideanSpace ℝ (Fin m) → ℝ,
      Continuous f ∧ W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f} := by
  have hm : 0 < m :=
    (hasLipschitzBoundary_iff.mp (isBoundedLipschitzDomain_iff.mp hΩ).2.choose_spec.choose_spec).1
  obtain ⟨_, hLD, hb'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let pushL := W1p.compAffineIsometryEquivL (p := 2) e (euclideanSplitOpens_preimage_eq hm Ω)
  have hsurj : Function.Surjective pushL := fun u ↦
    ⟨W1p.compAffineIsometryEquivL (p := 2) e.symm (euclideanSplitOpens_eq_preimage hm Ω) u,
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm _ _ u⟩
  refine (hsurj.denseRange.comp (W1p.denseRange_restrictL_ofTestFunctionₗ_top ENNReal.ofNat_ne_top
    hLD hb') pushL.continuous).mono ?_
  rintro _ ⟨φ, rfl⟩
  refine ⟨fun x ↦ φ (e x), φ.contDiff.continuous.comp e.continuous, ?_⟩
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set _)) (volume.restrict (euclideanSplitOpens hm Ω : Set _)) := by
    have hpre := euclideanSplitOpens_preimage_eq hm Ω
    change (Ω : Set _) = e ⁻¹' (euclideanSplitOpens hm Ω : Set _) at hpre
    rw [hpre]
    exact e.measurePreserving.restrict_preimage (euclideanSplitOpens hm Ω).isOpen.measurableSet
  have hae_split : W1p.value (W1p.restrictL (le_top : euclideanSplitOpens hm Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[volume.restrict (euclideanSplitOpens hm Ω : Set _)]
      fun y ↦ (φ : _ → ℝ) y :=
    (W1p.value_restrictL_ae _ _).trans <| by
      rw [W1p.value_ofTestFunctionₗ]
      exact (testFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono
        (ae_mono (Measure.restrict_mono (Set.subset_univ _) le_rfl))
  exact (W1p.value_compAffineIsometryEquivL_ae e (euclideanSplitOpens_preimage_eq hm Ω) _).trans
    (hmp.quasiMeasurePreserving.ae hae_split)

/-- **Smooth cutoff multiplication commutes with `euclideanFrontierTraceL`** on any bounded
Lipschitz domain `Ω ⊆ ℝᵐ`. -/
theorem euclideanFrontierTraceL_contDiffSMul_ae {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    euclideanFrontierTraceL hΩ (W1p.contDiffSMul ψ hψ hM hψM hgradM u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ ψ x * euclideanFrontierTraceL hΩ u x := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hB : MemLp ψ ⊤ σ := by
    change MemLp ψ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))
    rw [euclideanSurfaceMeasure_def]
    refine memLp_top_of_bound hψ.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    exact closure_minimal (fun y hy ↦ (Real.norm_eq_abs _).trans_le (hψM y hy))
      (isClosed_le hψ.continuous.norm continuous_const) (frontier_subset_closure hx)
  let T : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL σ ⊤ 2 2 (hB.toLp ψ)
  have hT (f : Lp ℝ 2 σ) : T f =ᵐ[σ] fun x ↦ ψ x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hB.toLp ψ) f,
      hB.coeFn_toLp] with x hx hψx
    simpa only [T, ContinuousLinearMap.holderL_apply_apply, hψx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  have hclosed : IsClosed {v : W1p volume Ω 2 |
      euclideanFrontierTraceL hΩ (W1p.contDiffSMulL ψ hψ hM hψM hgradM v) =
        T (euclideanFrontierTraceL hΩ v)} :=
    isClosed_eq ((euclideanFrontierTraceL hΩ).continuous.comp
        (W1p.contDiffSMulL ψ hψ hM hψM hgradM).continuous)
      (T.continuous.comp (euclideanFrontierTraceL hΩ).continuous)
  have heq : euclideanFrontierTraceL hΩ (W1p.contDiffSMul ψ hψ hM hψM hgradM u) =
      T (euclideanFrontierTraceL hΩ u) := by
    rw [← W1p.contDiffSMulL_apply hψ hM hψM hgradM u]
    refine closure_minimal ?_ hclosed
      ((dense_setOf_exists_continuous_value_ae_eq hΩ).closure_eq.symm ▸ mem_univ u)
    rintro v ⟨f, hf, hvf⟩
    change euclideanFrontierTraceL hΩ (W1p.contDiffSMulL ψ hψ hM hψM hgradM v) =
      T (euclideanFrontierTraceL hΩ v)
    rw [W1p.contDiffSMulL_apply]
    apply Lp.ext
    have hval : W1p.value (W1p.contDiffSMul ψ hψ hM hψM hgradM v) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun x ↦ ψ x * f x := by
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgradM v, hvf] with x h1 h2
      rw [h1, h2, smul_eq_mul]
    have hleft := euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ
      (hψ.continuous.mul hf).continuousOn hval
    have hright := euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ hf.continuousOn hvf
    filter_upwards [hleft, hT (euclideanFrontierTraceL hΩ v), hright] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [heq]
  exact hT (euclideanFrontierTraceL hΩ u)

private lemma integral_grad_eq_lam_mass_of_weightedRobin {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {α lam : ℝ} {Φ v : W1p volume Ω 2}
    (hΦ : weightedRobinFormL hΩ (fun _ ↦ 1)
      (isContinuousPositiveWeight_const _ zero_lt_one) α Φ v =
      lam * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1)
        (isContinuousPositiveWeight_const _ zero_lt_one) Φ v)
    (hbd_zero : weightedBoundaryFormL hΩ (fun _ ↦ 1)
      (isContinuousPositiveWeight_const _ zero_lt_one) Φ v = 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        (1 : ℝ) * ⟪W1p.gradient Φ x, W1p.gradient v x⟫_ℝ =
      lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        (1 : ℝ) * W1p.value Φ x * W1p.value v x := by
  let hw1 := isContinuousPositiveWeight_const (Ω : Set (EuclideanSpace ℝ (Fin m))) zero_lt_one
  calc
    _ = weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1) hw1 Φ v :=
        (weightedGradFormL_apply Ω
          (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1) hw1 Φ v).symm
    _ = weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1) hw1 Φ v +
        α * weightedBoundaryFormL hΩ (fun _ ↦ 1) hw1 Φ v := by
        rw [hbd_zero, mul_zero, add_zero]
    _ = weightedRobinFormL hΩ (fun _ ↦ 1) hw1 α Φ v :=
        (weightedRobinFormL_apply hΩ (fun _ ↦ 1) hw1 α Φ v).symm
    _ = lam * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ)
        (fun _ ↦ 1) hw1 Φ v := hΦ
    _ = lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        (1 : ℝ) * W1p.value Φ x * W1p.value v x :=
        congrArg (lam * ·) (weightedMassFormL_apply Ω
          (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1) hw1 Φ v)

private lemma integral_laplacian_add_mul_smul_eq_zero_of_eq_neg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {lam : ℝ} {u : E → ℝ}
    (hu_loc : LocallyIntegrableOn u (Ω : Set E) volume) (φ : 𝓓(Ω, ℝ))
    (hΔ : ∫ x, Δ (φ : E → ℝ) x * u x = -∫ x, (lam * (φ : E → ℝ) x) * u x) :
    ∫ x, (Δ (φ : E → ℝ) x + lam * (φ : E → ℝ) x) • u x = 0 := by
  simp only [smul_eq_mul, add_mul]
  have hint1 : Integrable (fun x ↦ Δ (φ : E → ℝ) x * u x) volume := by
    simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
      TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E (𝓓(Ω, ℝ)) φ) hu_loc
  have hint2 : Integrable (fun x ↦ (lam * (φ : E → ℝ) x) * u x) volume := by
    simpa only [smul_eq_mul, mul_assoc] using (TestFunction.integrable_smul φ hu_loc).const_mul lam
  rw [integral_add hint1 hint2, hΔ, neg_add_cancel]

private lemma isWeakHelmholtzOn_interior_of_weightedRobin_eigenpair {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {α lam : ℝ} {Φ : W1p volume Ω 2}
    (hΦ : ∀ v : W1p volume Ω 2,
      weightedRobinFormL hΩ (fun _ ↦ 1) (isContinuousPositiveWeight_const _ zero_lt_one) α Φ v =
        lam * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1)
          (isContinuousPositiveWeight_const _ zero_lt_one) Φ v) :
    IsWeakHelmholtzOn volume Ω lam (W1p.value Φ) := by
  have hu_loc : LocallyIntegrableOn (W1p.value Φ) (Ω : Set (EuclideanSpace ℝ (Fin m))) volume := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
      isFiniteMeasure_restrict_of_isBounded (isBounded_of_isBoundedLipschitzDomain hΩ)
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (((Lp.memLp (W1p.value Φ)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable
        le_rfl).locallyIntegrable
  refine ⟨hu_loc, fun ψ ↦ integral_laplacian_add_mul_smul_eq_zero_of_eq_neg hu_loc ψ ?_⟩
  let v : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 ψ
  have hv_tr : euclideanFrontierTraceL hΩ v = 0 :=
    (mem_w1p0Submodule_iff_euclideanFrontierTraceL_eq_zero hΩ v).mp
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)
  have hbd_zero : weightedBoundaryFormL hΩ (fun _ ↦ 1)
      (isContinuousPositiveWeight_const _ zero_lt_one) Φ v = 0 := by
    rw [weightedBoundaryFormL_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))] with x hx
    rw [hv_tr, hx, Pi.zero_apply, mul_zero]
  have hΦv_eq := integral_grad_eq_lam_mass_of_weightedRobin hΩ (hΦ v) hbd_zero
  have hgrad_ae : W1p.gradient v =ᵐ[volume.restrict (Ω : Set _)]
      _root_.gradient (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 ψ
  have hval_ae : W1p.value v =ᵐ[volume.restrict (Ω : Set _)]
      (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := W1p.value_ofTestFunctionₗ_ae ψ
  have hgrad_eq : ∫ x in (Ω : Set _), (1 : ℝ) * ⟪W1p.gradient Φ x, W1p.gradient v x⟫_ℝ =
      ∫ x, ⟪∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) x, W1p.gradient Φ x⟫_ℝ := by
    have hcongr : ∫ x in (Ω : Set _), (1 : ℝ) * ⟪W1p.gradient Φ x, W1p.gradient v x⟫_ℝ =
        ∫ x in (Ω : Set _), ⟪∇ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) x, W1p.gradient Φ x⟫_ℝ :=
      integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [one_mul, hx, real_inner_comm])
    rw [hcongr, ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx,
        grad_eq_zero_of_notMem_tsupport fun hmem ↦ hx (ψ.tsupport_subset hmem)]
  have hmass_eq : ∫ x in (Ω : Set _), (1 : ℝ) * W1p.value Φ x * W1p.value v x =
      ∫ x, (ψ : EuclideanSpace ℝ (Fin m) → ℝ) x * W1p.value Φ x := by
    have hcongr : ∫ x in (Ω : Set _), (1 : ℝ) * W1p.value Φ x * W1p.value v x =
        ∫ x in (Ω : Set _), (ψ : EuclideanSpace ℝ (Fin m) → ℝ) x * W1p.value Φ x :=
      integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [one_mul, hx, mul_comm])
    rw [hcongr, ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, ψ.zero_on_compl hx]
  have hibp := (W1p.hasWeakFDerivOn Φ).integral_laplacian_smul_eq_neg_integral_inner ψ
  simp only [smul_eq_mul] at hibp
  rw [hibp, ← hgrad_eq, hΦv_eq, hmass_eq, ← integral_const_mul]
  congr 1; simp_rw [mul_assoc]

private lemma isWeakHelmholtzOn_boundary_of_weightedRobin_eigenpair {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {α lam : ℝ} {Φ : W1p volume Ω 2}
    (hΦ : ∀ v : W1p volume Ω 2,
      weightedRobinFormL hΩ (fun _ ↦ 1) (isContinuousPositiveWeight_const _ zero_lt_one) α Φ v =
        lam * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1)
          (isContinuousPositiveWeight_const _ zero_lt_one) Φ v)
    {Γ : Opens (EuclideanSpace ℝ (Fin m))}
    (hΓ_tr : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))),
      x ∈ (Γ : Set (EuclideanSpace ℝ (Fin m))) → euclideanFrontierTraceL hΩ Φ x = 0)
    {B : Opens (EuclideanSpace ℝ (Fin m))} (hBΓ : B ≤ Γ) :
    IsWeakHelmholtzOn volume B lam
      ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value Φ)) := by
  let u₀ : EuclideanSpace ℝ (Fin m) → ℝ :=
    (Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value Φ)
  have hu₀_int : Integrable u₀ volume := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
      isFiniteMeasure_restrict_of_isBounded (isBounded_of_isBoundedLipschitzDomain hΩ)
    exact (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
      (((Lp.memLp (W1p.value Φ)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl)
  have hu₀_loc : LocallyIntegrableOn u₀ (B : Set (EuclideanSpace ℝ (Fin m))) volume :=
    hu₀_int.locallyIntegrable.locallyIntegrableOn _
  refine ⟨hu₀_loc, fun φ ↦ integral_laplacian_add_mul_smul_eq_zero_of_eq_neg hu₀_loc φ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin m)) := tsupport (φ : EuclideanSpace ℝ (Fin m) → ℝ)
  have hKB : K ⊆ (B : Set (EuclideanSpace ℝ (Fin m))) := φ.tsupport_subset
  obtain ⟨χ, M, hχ_cd, -, hχ_one_nhds, -, hχ_ts, hM0, hχM_all, hχgradM_all⟩ :=
    φ.hasCompactSupport.exists_contDiff_cutoff_with_bounds B.isOpen hKB
  have hχ_K : ∀ x ∈ K, χ x = 1 ∧ ∇ χ x = 0 := fun x hx ↦ by
    have hev : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (hχ_one_nhds hx)) fun _ hy ↦ hy
    exact ⟨hev.eq_of_nhds, by rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]⟩
  have hχM : ∀ x ∈ Ω, |χ x| ≤ M := fun x _ ↦ hχM_all x
  have hχgradM : ∀ x ∈ Ω, ‖∇ χ x‖ ≤ M := fun x _ ↦ hχgradM_all x
  let w : W1p volume Ω 2 := W1p.contDiffSMul χ hχ_cd hM0 hχM hχgradM Φ
  have hw_tr : euclideanFrontierTraceL hΩ w = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [euclideanFrontierTraceL_contDiffSMul_ae hΩ hχ_cd hM0 hχM hχgradM Φ,
      hΓ_tr] with x hx hΓx
    rw [hx, Pi.zero_apply]
    by_cases hxΓ : x ∈ (Γ : Set (EuclideanSpace ℝ (Fin m)))
    · rw [hΓx hxΓ, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxΓ (hBΓ (hχ_ts h)), zero_mul]
  have hw_mem : w ∈ w1p0Submodule volume Ω 2 :=
    (mem_w1p0Submodule_iff_euclideanFrontierTraceL_eq_zero hΩ w).mpr hw_tr
  let w_ext : W1p volume ⊤ 2 :=
    (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) ⟨w, hw_mem⟩ :
      w1p0Submodule volume (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2).val
  have hw_val := W1p.value_extendByZeroL_contDiffSMul_ae le_top hχ_cd hM0 hχM hχgradM Φ hw_mem
  have hw_grad := W1p.gradient_extendByZeroL_contDiffSMul_ae le_top hχ_cd hM0 hχM hχgradM Φ hw_mem
  simp only [Opens.coe_top, Measure.restrict_univ] at hw_val hw_grad
  let φ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, Set.subset_univ _⟩
  have hφ_top_coe : (φ_top : EuclideanSpace ℝ (Fin m) → ℝ) = (φ : EuclideanSpace ℝ (Fin m) → ℝ) :=
    rfl
  let v : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_top)
  have hv_val : W1p.value v =ᵐ[volume.restrict (Ω : Set _)]
      (φ : EuclideanSpace ℝ (Fin m) → ℝ) :=
    (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ_top).trans (ae_of_all _ fun _ ↦ rfl)
  have hv_grad : W1p.gradient v =ᵐ[volume.restrict (Ω : Set _)]
      _root_.gradient (φ : EuclideanSpace ℝ (Fin m) → ℝ) := by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    filter_upwards [(W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ_top).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx
    rwa [hφ_top_coe] at hx
  have hv_tr : euclideanFrontierTraceL hΩ v =ᵐ[euclideanSurfaceMeasure (Ω : Set _)]
      (φ : EuclideanSpace ℝ (Fin m) → ℝ) :=
    euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ φ.continuous.continuousOn hv_val
  have hbd_zero : weightedBoundaryFormL hΩ (fun _ ↦ 1)
      (isContinuousPositiveWeight_const _ zero_lt_one) Φ v = 0 := by
    rw [weightedBoundaryFormL_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hΓ_tr, hv_tr] with x hΓx hvx
    rw [hvx, Pi.zero_apply]
    by_cases hxΓ : x ∈ (Γ : Set (EuclideanSpace ℝ (Fin m)))
    · rw [hΓx hxΓ, mul_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΓ (hBΓ (hKB hmem)), mul_zero]
  have hΦv_eq := integral_grad_eq_lam_mass_of_weightedRobin hΩ (hΦ v) hbd_zero
  have hgrad_eq : ∫ x in (Ω : Set _), (1 : ℝ) * ⟪W1p.gradient Φ x, W1p.gradient v x⟫_ℝ =
      ∫ x, ⟪∇ (φ_top : EuclideanSpace ℝ (Fin m) → ℝ) x, W1p.gradient w_ext x⟫_ℝ := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hv_grad, hw_grad] with x hvx hwx
    rw [hwx, hφ_top_coe]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, one_mul, hvx hxΩ, real_inner_comm]
      by_cases hxK : x ∈ K
      · rw [(hχ_K x hxK).1, (hχ_K x hxK).2, one_smul, smul_zero, add_zero]
      · rw [grad_eq_zero_of_notMem_tsupport hxK, inner_zero_left, inner_zero_left]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, inner_zero_right]
  have hmass_eq : ∫ x in (Ω : Set _), (1 : ℝ) * W1p.value Φ x * W1p.value v x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin m) → ℝ) x * u₀ x := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hv_val] with x hvx
    dsimp only [u₀]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))
    · rw [indicator_of_mem hxΩ, one_mul, hvx hxΩ, indicator_of_mem hxΩ, mul_comm]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, mul_zero]
  have hΔ_eq : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin m) → ℝ) x * u₀ x =
      ∫ x, Δ (φ_top : EuclideanSpace ℝ (Fin m) → ℝ) x * W1p.value w_ext x := by
    refine integral_congr_ae ?_
    filter_upwards [hw_val] with x hwx
    rw [hwx, hφ_top_coe]
    dsimp only [u₀]
    by_cases hxK : x ∈ K
    · by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))
      · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, (hχ_K x hxK).1, one_mul]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxK (tsupport_laplacian_subset _ hmem),
        zero_mul, zero_mul]
  have hibp := (W1p.hasWeakFDerivOn w_ext).integral_laplacian_smul_eq_neg_integral_inner φ_top
  simp only [smul_eq_mul] at hibp
  rw [hΔ_eq, hibp, ← hgrad_eq, hΦv_eq, hmass_eq, ← integral_const_mul]
  congr 1; simp_rw [mul_assoc]

/-- **Interior and localized boundary weak Helmholtz property for Robin eigenfunctions**:
let `Φ ∈ W^{1,2}(Ω)` solve `weightedRobinFormL hΩ 1 α Φ v = lam * weightedMassFormL Ω 1 Φ v`
for all `v ∈ W^{1,2}(Ω)`. Then:
1. `W1p.value Φ` satisfies `IsWeakHelmholtzOn volume Ω lam (W1p.value Φ)`.
2. If `Φ`'s boundary trace vanishes `euclideanSurfaceMeasure Ω`-a.e. on an open set `Γ`, then
   on every open set `B ≤ Γ`, the zero-extension `(Ω : Set _).indicator (W1p.value Φ)` satisfies
   `IsWeakHelmholtzOn volume B lam`. -/
theorem isWeakHelmholtzOn_of_weightedRobin_eigenpair {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {α lam : ℝ} {Φ : W1p volume Ω 2}
    (hΦ : ∀ v : W1p volume Ω 2,
      weightedRobinFormL hΩ (fun _ ↦ 1) (isContinuousPositiveWeight_const _ zero_lt_one) α Φ v =
        lam * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1)
          (isContinuousPositiveWeight_const _ zero_lt_one) Φ v) :
    IsWeakHelmholtzOn volume Ω lam (W1p.value Φ) ∧
      ∀ {Γ : Opens (EuclideanSpace ℝ (Fin m))},
        (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))),
          x ∈ (Γ : Set (EuclideanSpace ℝ (Fin m))) → euclideanFrontierTraceL hΩ Φ x = 0) →
        ∀ {B : Opens (EuclideanSpace ℝ (Fin m))}, B ≤ Γ →
          IsWeakHelmholtzOn volume B lam ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator
            (W1p.value Φ)) :=
  ⟨isWeakHelmholtzOn_interior_of_weightedRobin_eigenpair hΩ hΦ,
    fun hΓ_tr _ hBΓ ↦ isWeakHelmholtzOn_boundary_of_weightedRobin_eigenpair hΩ hΦ hΓ_tr hBΓ⟩

/-- **Robin boundary Cauchy unique continuation**: let `Ω ⊆ ℝᵐ` be a connected bounded Lipschitz
domain and let `Φ ∈ W^{1,2}(Ω)` be a weak Robin eigenfunction
`weightedRobinFormL hΩ 1 α Φ v = lam * weightedMassFormL Ω 1 Φ v` (`∀ v`). If
`euclideanFrontierTraceL hΩ Φ` vanishes `euclideanSurfaceMeasure Ω`-a.e. on an open set `Γ`
meeting `frontier Ω`, then `Φ = 0`. -/
theorem eq_zero_of_weightedRobin_eigenpair_trace_zero_open {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {Γ : Set (EuclideanSpace ℝ (Fin m))} (hΓ_open : IsOpen Γ)
    (hΓ_ne : (Γ ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))).Nonempty)
    {α lam : ℝ} {Φ : W1p volume Ω 2}
    (hΦ : ∀ v : W1p volume Ω 2,
      weightedRobinFormL hΩ (fun _ ↦ 1) (isContinuousPositiveWeight_const _ zero_lt_one) α Φ v =
        lam * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1)
          (isContinuousPositiveWeight_const _ zero_lt_one) Φ v)
    (hΓ_tr : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))),
      x ∈ Γ → euclideanFrontierTraceL hΩ Φ x = 0) :
    Φ = 0 := by
  obtain ⟨z₀, hz₀Γ, hz₀fr⟩ := hΓ_ne
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hΓ_open z₀ hz₀Γ
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball z₀ r, isOpen_ball⟩
  let Γ_op : Opens (EuclideanSpace ℝ (Fin m)) := ⟨Γ, hΓ_open⟩
  obtain ⟨hΩ_wh, hB_wh_gen⟩ := isWeakHelmholtzOn_of_weightedRobin_eigenpair hΩ hΦ
  have hB_wh : IsWeakHelmholtzOn volume B lam
      ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value Φ)) :=
    hB_wh_gen (Γ := Γ_op) hΓ_tr hball_sub
  obtain ⟨_, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨x_ext, hx_ext_B, hx_ext_cl⟩ :=
    exists_exterior_mem_ball_of_hasLipschitzBoundary hL hz₀fr hr
  let V_ext : Opens (EuclideanSpace ℝ (Fin m)) :=
    ⟨ball z₀ r ∩ (closure (Ω : Set (EuclideanSpace ℝ (Fin m))))ᶜ,
      isOpen_ball.inter isClosed_closure.isOpen_compl⟩
  have hV_ext_le : V_ext ≤ B := inter_subset_left
  have hV_ext_ne : (V_ext : Set (EuclideanSpace ℝ (Fin m))).Nonempty := ⟨x_ext, hx_ext_B, hx_ext_cl⟩
  have h_zero_ext : (Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value Φ) =ᵐ[
      volume.restrict (V_ext : Set (EuclideanSpace ℝ (Fin m)))] 0 := by
    filter_upwards [ae_restrict_mem V_ext.isOpen.measurableSet] with x hx
    exact indicator_of_notMem (fun hxΩ ↦ hx.2 (subset_closure hxΩ)) _
  have h_zero_B : (Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value Φ) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin m)))] 0 :=
    ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open (convex_ball z₀ r).isPreconnected
      hV_ext_le hV_ext_ne hB_wh h_zero_ext
  let V_int : Opens (EuclideanSpace ℝ (Fin m)) :=
    ⟨ball z₀ r ∩ (Ω : Set (EuclideanSpace ℝ (Fin m))), isOpen_ball.inter Ω.isOpen⟩
  have hV_int_le_B : V_int ≤ B := inter_subset_left
  have hV_int_ne : (V_int : Set (EuclideanSpace ℝ (Fin m))).Nonempty := by
    obtain ⟨y, hyΩ, hyB⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hz₀fr)
      (ball z₀ r) (ball_mem_nhds z₀ hr)
    exact ⟨y, hyΩ, hyB⟩
  have hΦ_zero_int :
      W1p.value Φ =ᵐ[volume.restrict (V_int : Set (EuclideanSpace ℝ (Fin m)))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hV_int_le_B h_zero_B,
      ae_restrict_mem V_int.isOpen.measurableSet] with x hx0 hxV
    rwa [indicator_of_mem hxV.2] at hx0
  have hΦ_zero_Ω : W1p.value Φ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] 0 :=
    ae_eq_zero_of_isWeakHelmholtzOn_of_ae_zero_open hconn inter_subset_right hV_int_ne hΩ_wh
      hΦ_zero_int
  have hzero_val : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero W1p.value
  exact W1p.ext_value (Lp.ext (hΦ_zero_Ω.trans (by
    rw [hzero_val]
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))).symm)))

end RobinBoundaryUCP

/-! ### 4. Positive and Sharpness Examples -/

section Examples

private lemma laplacian_real_eq_deriv_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Δ f x = deriv (deriv f) x := by
  rw [laplacian_eq_sum_fderiv_fderiv_apply (OrthonormalBasis.singleton Unit ℝ)
    ((hf.fderiv_right (by norm_num)).differentiable one_ne_zero x)]
  simp [fderiv_eq_smul_deriv]

/- Positive non-constant example: `x ↦ Real.sin x` on `ℝ` is a non-zero weak Helmholtz solution
for `λ = 1` (`Δ(sin) + 1 · sin = 0`). -/
example :
    IsWeakHelmholtzOn volume (⊤ : Opens ℝ) 1 Real.sin ∧
      ¬ (Real.sin =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] 0) := by
  have hloc : LocallyIntegrableOn Real.sin ((⊤ : Opens ℝ) : Set ℝ) volume :=
    Real.continuous_sin.locallyIntegrable.locallyIntegrableOn _
  refine ⟨⟨hloc, fun φ ↦ ?_⟩, fun h0 ↦ ?_⟩
  · have hibp :=
      Real.contDiff_sin.contDiffOn.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv
        (μ := volume) φ (1 : ℝ)
    have hL : (fun x : ℝ ↦ (Δ (φ : ℝ → ℝ) x + 1 * (φ : ℝ → ℝ) x) • Real.sin x) =
        fun x ↦ fderiv ℝ (fun y : ℝ ↦ fderiv ℝ (φ : ℝ → ℝ) y 1) x 1 • Real.sin x +
          (φ : ℝ → ℝ) x * Real.sin x := by
      ext x; rw [laplacian_real_eq_deriv_deriv (φ.contDiff.of_le (by simp)) x]
      simp [fderiv_eq_smul_deriv, add_mul]
    have hR : (fun x : ℝ ↦ (φ : ℝ → ℝ) x • fderiv ℝ (fun y : ℝ ↦ fderiv ℝ Real.sin y 1) x 1) =
        fun x ↦ -(φ : ℝ → ℝ) x * Real.sin x := by
      ext x
      simp only [smul_eq_mul, fderiv_eq_smul_deriv, one_mul]
      rw [show deriv Real.sin = Real.cos from funext fun y ↦ (Real.hasDerivAt_sin y).deriv,
        (Real.hasDerivAt_cos x).deriv]; ring
    have hint1 : Integrable (fun x : ℝ ↦
        fderiv ℝ (fun y : ℝ ↦ fderiv ℝ (φ : ℝ → ℝ) y 1) x 1 • Real.sin x) volume := by
      have hf1 : (fun x : ℝ ↦ fderiv ℝ (fun y : ℝ ↦ fderiv ℝ (φ : ℝ → ℝ) y 1) x 1 • Real.sin x) =
          fun x ↦ Δ (φ : ℝ → ℝ) x • Real.sin x := by
        ext x; rw [laplacian_real_eq_deriv_deriv (φ.contDiff.of_le (by simp)) x]
        simp [fderiv_eq_smul_deriv]
      rw [hf1]
      simpa only [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℝ (𝓓((⊤ : Opens ℝ), ℝ)) φ) hloc
    have hint2 : Integrable (fun x : ℝ ↦ (φ : ℝ → ℝ) x * Real.sin x) volume := by
      simpa only [smul_eq_mul] using TestFunction.integrable_smul φ hloc
    rw [hL, integral_add hint1 hint2, hibp, hR]
    simp [neg_mul, integral_neg]
  · have h1 := (Measure.eqOn_open_of_ae_eq h0 (⊤ : Opens ℝ).isOpen
      Real.continuous_sin.continuousOn continuousOn_const)
      (show (Real.pi / 2 : ℝ) ∈ ((⊤ : Opens ℝ) : Set ℝ) from trivial)
    rw [Pi.zero_apply, Real.sin_pi_div_two] at h1
    exact one_ne_zero h1

/- Negative sharpness example for connectedness: on `Ω = (-3, -1) ∪ (1, 3) ⊆ ℝ`,
`u = (1, 3).indicator 1` is locally harmonic and vanishes on `(-3, -1)` without vanishing a.e. -/
example :
    let Ω : Opens ℝ := ⟨Set.Ioo (-3) (-1) ∪ Set.Ioo 1 3, isOpen_Ioo.union isOpen_Ioo⟩
    let V : Opens ℝ := ⟨Set.Ioo (-3) (-1), isOpen_Ioo⟩
    let u : ℝ → ℝ := (Set.Ioo (1 : ℝ) 3).indicator 1
    V ≤ Ω ∧ (V : Set ℝ).Nonempty ∧ IsWeakHelmholtzOn volume Ω 0 u ∧
      u =ᵐ[volume.restrict (V : Set ℝ)] 0 ∧
      ¬ (u =ᵐ[volume.restrict (Ω : Set ℝ)] 0) := by
  let Ω : Opens ℝ := ⟨Set.Ioo (-3) (-1) ∪ Set.Ioo 1 3, isOpen_Ioo.union isOpen_Ioo⟩
  let u : ℝ → ℝ := (Set.Ioo (1 : ℝ) 3).indicator 1
  refine ⟨Set.subset_union_left, ⟨-2, by norm_num⟩, ?_, ?_, ?_⟩
  · refine ⟨(locallyIntegrable_const 1).indicator measurableSet_Ioo |>.locallyIntegrableOn _,
      fun φ ↦ ?_⟩
    simp only [zero_mul, add_zero, smul_eq_mul]
    have hφ_int : ∫ x, Δ (φ : ℝ → ℝ) x * u x = ∫ x in Set.Ioo (1 : ℝ) 3, Δ (φ : ℝ → ℝ) x := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext x; by_cases hx : x ∈ Set.Ioo (1 : ℝ) 3 <;> simp [u, hx]
    rw [hφ_int,
      show (fun x : ℝ ↦ Δ (φ : ℝ → ℝ) x) = fun x ↦ deriv (deriv (φ : ℝ → ℝ)) x from
        funext fun x ↦ laplacian_real_eq_deriv_deriv (φ.contDiff.of_le (by simp)) x,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    have hderiv_end : ∀ a : ℝ, a ∉ tsupport (φ : ℝ → ℝ) → deriv (φ : ℝ → ℝ) a = 0 := fun a ha ↦ by
      have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 a] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ha] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hev.deriv.eq_of_nhds.trans (by simp)
    have hderiv_1 : deriv (φ : ℝ → ℝ) 1 = 0 := hderiv_end 1 fun h ↦
      (φ.tsupport_subset h).elim (fun hlt ↦ by linarith [hlt.2]) (fun hgt ↦ by linarith [hgt.1])
    have hderiv_3 : deriv (φ : ℝ → ℝ) 3 = 0 := hderiv_end 3 fun h ↦
      (φ.tsupport_subset h).elim (fun hlt ↦ by linarith [hlt.2]) (fun hgt ↦ by linarith [hgt.2])
    have hderiv_cd : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) := by
      rw [show deriv (φ : ℝ → ℝ) = fun y ↦ fderiv ℝ (φ : ℝ → ℝ) y 1 from by
        ext y; simp [fderiv_eq_smul_deriv]]
      exact (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hint_d : IntervalIntegrable (fun x ↦ deriv (deriv (φ : ℝ → ℝ)) x) volume 1 3 := by
      rw [show deriv (deriv (φ : ℝ → ℝ)) =
          fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : ℝ → ℝ) y 1) x 1 from by
        ext x; simp [fderiv_eq_smul_deriv]]
      exact (((φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero |>.clm_apply continuous_const).intervalIntegrable 1 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hderiv_cd.differentiable one_ne_zero x).hasDerivAt) hint_d,
      hderiv_3, hderiv_1, sub_self]
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact indicator_of_notMem (fun h ↦ by linarith [hx.2, h.1]) _
  · intro hae
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 3)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.subset_union_right : Set.Ioo (1 : ℝ) 3 ⊆ (Ω : Set ℝ)) hae,
        ae_restrict_mem isOpen_Ioo.measurableSet] with x hx hmem
      simp [indicator_of_mem hmem] at hx
    have hpos : 0 < volume (Set.Ioo (1 : ℝ) 3) := by rw [Real.volume_Ioo]; norm_num
    have hnull : volume (Set.Ioo (1 : ℝ) 3) = 0 := by
      rw [← Measure.restrict_apply_univ (Set.Ioo (1 : ℝ) 3),
        ← (show {a : ℝ | ¬(fun _ : ℝ ↦ (1 : ℝ)) a = (0 : ℝ → ℝ) a} = Set.univ from by ext; simp),
        ae_iff.mp h1]
    exact hpos.ne' hnull

/- Negative sharpness example for nonempty boundary patch: on the 3D unit ball `B(0, 1)`,
`constOneW1p` satisfies the homogeneous Neumann eigenproblem (`α = 0, λ = 0`) and vacuously has
vanishing trace on `Γ = ∅`, yet `constOneW1p ≠ 0`. -/
example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ v : W1p volume Ω 2,
        weightedRobinFormL hΩ (fun _ ↦ 1) (isContinuousPositiveWeight_const _ zero_lt_one) 0
          (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) v =
          0 * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) (fun _ ↦ 1)
            (isContinuousPositiveWeight_const _ zero_lt_one)
            (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) v) ∧
        (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 3))) →
          euclideanFrontierTraceL hΩ
            (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) x = 0) ∧
        constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ) ≠ 0 := by
  intro Ω
  have hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    isBoundedLipschitzDomain_ball3 0 zero_lt_one
  let hw1 := isContinuousPositiveWeight_const (Ω : Set (EuclideanSpace ℝ (Fin 3))) zero_lt_one
  refine ⟨hΩ, fun v ↦ ?_, ae_of_all _ fun _ hx ↦ False.elim hx,
    constOneW1p_ne_zero (isBounded_of_isBoundedLipschitzDomain hΩ)
      ⟨0, mem_ball_self zero_lt_one⟩⟩
  rw [weightedRobinFormL_apply hΩ (fun _ ↦ 1) hw1 0
      (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) v,
    weightedGradFormL_constOneW1p_left Ω (isBounded_of_isBoundedLipschitzDomain hΩ)
      (fun _ ↦ 1) hw1 v]; ring

end Examples

end PaperLib.PDE

end
