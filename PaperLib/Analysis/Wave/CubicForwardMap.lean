/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.CausalGeometry
public import PaperLib.Analysis.Wave.SpacetimeSobolev
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.Topology.Algebra.Module.Trace

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Wkp.Zero

/-!
# Cubic Semilinear Wave Equation and Source-to-Solution Forward Map

This module develops the strong d'Alembertian operator on spacetime Sobolev spaces
`SpacetimeSobolev Ω s T`, the whole-space cubic semilinear initial-value problem
`□u + V u + h u^3 = f` on `ℝ^{1+3}` with vanishing past data `u ≡ 0` for `t ≤ 0`, the active
observation-cylinder source space and closed source ball `sourceBall ρ s T ϱ`, and the
source-to-solution forward map `cubicSourceToSolutionMap` together with its measurement
discrepancy bound:

1. **Weak Spatial Laplacian & Strong d'Alembertian Slice (`Wkp.weakLaplacianL`,
   `SpacetimeSobolev.boxSlice`)**:
   packages `x ↦ tr(D∇w(x))` on `W^{2,p}(Ω)` as the continuous linear operator
   `Wkp.weakLaplacianL : Wkp mu Omega p 2 →L[ℝ] Lp ℝ p (mu.restrict Omega)` with distributional
   pairing `∫ Δφ · w = ∫ φ · weakLaplacianL w`, and defines the strong slice-wise d'Alembertian
   `u.boxSlice hs t := ∂_t^2 u(t) - Δ_{x'} u(t) ∈ L²(Ω)` for `u : SpacetimeSobolev Ω s T`
   (`2 ≤ s`).
2. **Cubic Semilinear Wave Equation (`IsAdmissibleCubicWavePair`, `IsCubicWaveSolution`,
   `SpacetimeSobolev.ofTimeProfile`)**:
   formulates `□u + V u + h u^3 = F` on `(0, T) × ℝ³` with `u(0) = ∂_t u(0) = 0` (hence `u ≡ 0`
   for all `t ≤ 0`), builds separable smooth-in-time profiles `ofTimeProfile g hg w` at arbitrary
   Sobolev order `s : ℕ`, and constructs an explicit nonzero genuinely time-evolving solution
   `u(t, x) = t^3 ψ(x)` of the admissible cubic wave equation `□u + u^3 = F` (`V = 0`, `h = 1`)
   for every `s ≥ 2` (including the paper's `s ≥ 4` regime).
3. **Active Observation Source Space, Source Ball & Forward Map (`obsSourceSubmodule`,
   `sourceBall`, `cubicWaveSolution`, `cubicSourceToSolutionMap`,
   `HasForwardMapDiscrepancyLe`)**:
   defines the closed subspace `obsSourceSubmodule ρ s T ≤ SpacetimeSobolev ⊤ s T` of whole-space
   Sobolev sources supported in `closedBall 0 ρ` (with isometric embedding `liftCompactBallSource`
   from compactly supported fields on `spatialBallOpens ρ`), its closed radius-`ϱ` ball
   `sourceBall ρ s T ϱ`, the forward wave selector `cubicWaveSolution`, the observation-restricted
   source-to-solution operator `cubicSourceToSolutionMap ρ V h hs`, and the absolute operator
   discrepancy predicate `HasForwardMapDiscrepancyLe` (`‖(𝒫_{V,h} - 𝒫_{V',h'})(f)‖ ≤ δ` on
   `sourceBall ρ s T ϱ`).

## Main declarations

* `TauCeti.Wkp.weakLaplacianL`
* `TauCeti.Wkp.integral_laplacian_smul_eq_weakLaplacianL`
* `TauCeti.SpacetimeSobolev.spatialLaplacianSlice`
* `TauCeti.SpacetimeSobolev.boxSlice`
* `TauCeti.SpacetimeSobolev.integral_boxSlice_mul_testFunction`
* `TauCeti.SpacetimeSobolev.ofTimeProfile`
* `TauCeti.IsAdmissibleCubicWavePair`
* `TauCeti.IsCubicWaveSolution`
* `TauCeti.HasUniqueCubicWaveSolution`
* `TauCeti.obsSourceSubmodule`
* `TauCeti.liftCompactBallSource`
* `TauCeti.sourceBall`
* `TauCeti.cubicWaveSolution`
* `TauCeti.cubicSourceToSolutionMap`
* `TauCeti.IsWellPosedCubicWaveOnBall`
* `TauCeti.HasForwardMapDiscrepancyLe`
* `TauCeti.exists_nonzero_admissible_cubicWaveSolution`

## Source correspondence

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), §6.3
  (semilinear wave Cauchy problem on anisotropic spacetime Sobolev spaces).

## References

* Xi Chen, Shuai Lu, Ruochong Zhang, *Stable inversion of potential in nonlinear wave equations
  with cubic nonlinearity*, arXiv:2501.00748 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
  WithLp
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Continuous weak spatial Laplacian on `W^{2,p}(Ω)` -/

namespace Wkp

section WeakLaplacian

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Continuous linear weak Laplacian `w ↦ tr(D∇w)` from `W^{2,p}(Ω)` into `Lᵖ(Ω)`. -/
def weakLaplacianL : Wkp mu Omega p 2 →L[ℝ] Lp ℝ p (mu.restrict (Omega : Set E)) :=
  ((traceCLM ℝ E).compLpL p (mu.restrict (Omega : Set E))).comp
    (Wkp.iteratedGradientL (mu := mu) (Omega := Omega) (p := p) 1)

/-- Definitional unfolding of `TauCeti.Wkp.weakLaplacianL`. -/
theorem weakLaplacianL_def (w : Wkp mu Omega p 2) :
    weakLaplacianL w =
      ((traceCLM ℝ E).compLpL p (mu.restrict (Omega : Set E))) (Wkp.iteratedGradient 1 w) := by
  unfold weakLaplacianL
  rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]

/-- Almost-everywhere evaluation of `weakLaplacianL w` as the trace of the weak Hessian
`Wkp.iteratedGradient 1 w`. -/
theorem coeFn_weakLaplacianL (w : Wkp mu Omega p 2) :
    (weakLaplacianL w : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)]
      fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 w x) := by
  filter_upwards [(traceCLM ℝ E).coeFn_compLpL (Wkp.iteratedGradient 1 w)] with x hx
  rw [weakLaplacianL_def, hx, traceCLM_apply]

/-- Norm bound `‖weakLaplacianL w‖ ≤ ‖traceCLM ℝ E‖ * ‖w‖`. -/
theorem norm_weakLaplacianL_le (w : Wkp mu Omega p 2) :
    ‖weakLaplacianL w‖ ≤ ‖traceCLM ℝ E‖ * ‖w‖ := by
  rw [weakLaplacianL_def]
  calc
    ‖((traceCLM ℝ E).compLpL p (mu.restrict (Omega : Set E))) (Wkp.iteratedGradient 1 w)‖
      ≤ ‖(traceCLM ℝ E).compLpL p (mu.restrict (Omega : Set E))‖ *
          ‖Wkp.iteratedGradient 1 w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖traceCLM ℝ E‖ * ‖w‖ :=
      mul_le_mul ((traceCLM ℝ E).norm_compLpL_le) (Wkp.norm_iteratedGradient_le 1 w)
        (norm_nonneg _) (norm_nonneg _)

/-- Distributional integration-by-parts identity for `weakLaplacianL`: for every test function
`φ : 𝓓(Omega, ℝ)`, `∫ Δφ • w = ∫ φ • weakLaplacianL w` on `Ω`. -/
theorem integral_laplacian_smul_eq_weakLaplacianL (w : Wkp mu Omega p 2) (φ : 𝓓(Omega, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • Wkp.value 2 w x ∂mu =
      ∫ x, (φ : E → ℝ) x • (weakLaplacianL w : E → ℝ) x ∂mu := by
  rw [Wkp.integral_laplacian_smul_value_eq w φ]
  have hset : ∀ g : E → ℝ,
      ∫ x, (φ : E → ℝ) x • g x ∂mu =
        ∫ x, (φ : E → ℝ) x • g x ∂mu.restrict (Omega : Set E) := fun g ↦ by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hφ0 : (φ : E → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
    rw [hφ0, zero_smul]
  rw [hset, hset]
  exact integral_congr_ae ((coeFn_weakLaplacianL w).symm.mono fun x hx ↦
    congrArg ((φ : E → ℝ) x • ·) hx)

/-- For an embedded test function `φ : 𝓓(Omega, ℝ)`, `weakLaplacianL (ofTestFunctionₗ 2 φ)` agrees
almost everywhere on `Ω` with the classical Laplacian `Δ φ`. -/
theorem weakLaplacianL_ofTestFunctionₗ_ae_eq (φ : 𝓓(Omega, ℝ)) :
    (weakLaplacianL (Wkp.ofTestFunctionₗ (mu := mu) (p := p) 2 φ) : E → ℝ) =ᵐ[mu.restrict Omega]
      Δ (φ : E → ℝ) :=
  (coeFn_weakLaplacianL _).trans (Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq φ)

/-- Transitivity of `Wkp.lowerOrderIter` across chained order inequalities. -/
theorem lowerOrderIter_lowerOrderIter {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (u : Wkp mu Omega p k) :
    Wkp.lowerOrderIter hij (Wkp.lowerOrderIter hjk u) =
      Wkp.lowerOrderIter (hij.trans hjk) u := by
  apply Wkp.ext i
  rw [Wkp.value_lowerOrderIter, Wkp.value_lowerOrderIter, Wkp.value_lowerOrderIter]

/-- Iterated lower-order projection on embedded test functions lowers the Sobolev index directly. -/
theorem lowerOrderIter_ofTestFunctionₗ {j s : ℕ} (h : j ≤ s) (φ : 𝓓(Omega, ℝ)) :
    Wkp.lowerOrderIter h (Wkp.ofTestFunctionₗ (mu := mu) (p := p) s φ) =
      Wkp.ofTestFunctionₗ (mu := mu) (p := p) j φ := by
  apply Wkp.ext j
  rw [Wkp.value_lowerOrderIter, Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]

end WeakLaplacian

end Wkp

/-! ### 2. Strong slice-wise d'Alembertian & separable time-modulated waves -/

namespace SpacetimeSobolev

variable {Ω : Opens E3} {s : ℕ} {T : ℝ}

/-- Spatial weak Laplacian slice `Δ_{x'} u(t) ∈ L²(Ω)` at time `t : ℝ` when `2 ≤ s`. -/
def spatialLaplacianSlice (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    Lp ℝ 2 ((volume : Measure E3).restrict (Ω : Set E3)) :=
  Wkp.weakLaplacianL (Wkp.lowerOrderIter hs (u.evalTime t))

/-- Definitional unfolding of `TauCeti.SpacetimeSobolev.spatialLaplacianSlice`. -/
theorem spatialLaplacianSlice_def (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    u.spatialLaplacianSlice hs t =
      Wkp.weakLaplacianL (Wkp.lowerOrderIter hs (u.evalTime t)) := (rfl)

/-- `spatialLaplacianSlice` on the zero wave vanishes. -/
@[simp, grind =]
theorem zero_spatialLaplacianSlice (hs : 2 ≤ s) (t : ℝ) :
    (0 : SpacetimeSobolev Ω s T).spatialLaplacianSlice hs t = 0 := by
  simp [spatialLaplacianSlice_def]

/-- `spatialLaplacianSlice` is additive. -/
@[simp, grind =]
theorem add_spatialLaplacianSlice (u v : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (u + v).spatialLaplacianSlice hs t =
      u.spatialLaplacianSlice hs t + v.spatialLaplacianSlice hs t := by
  simp [spatialLaplacianSlice_def, ← Wkp.lowerOrderIterL_apply]

/-- `spatialLaplacianSlice` commutes with subtraction. -/
@[simp, grind =]
theorem sub_spatialLaplacianSlice (u v : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (u - v).spatialLaplacianSlice hs t =
      u.spatialLaplacianSlice hs t - v.spatialLaplacianSlice hs t := by
  simp [spatialLaplacianSlice_def, ← Wkp.lowerOrderIterL_apply]

/-- `spatialLaplacianSlice` commutes with scalar multiplication. -/
@[simp, grind =]
theorem smul_spatialLaplacianSlice (c : ℝ) (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (c • u).spatialLaplacianSlice hs t = c • u.spatialLaplacianSlice hs t := by
  simp [spatialLaplacianSlice_def, ← Wkp.lowerOrderIterL_apply]

/-- Strong slice-wise d'Alembertian `□u(t) := ∂_t^2 u(t) - Δ_{x'} u(t) ∈ L²(Ω)` for `2 ≤ s`. -/
def boxSlice (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    Lp ℝ 2 ((volume : Measure E3).restrict (Ω : Set E3)) :=
  Wkp.value (s - 2) (u.dt2 hs t) - u.spatialLaplacianSlice hs t

/-- Definitional unfolding of `TauCeti.SpacetimeSobolev.boxSlice`. -/
theorem boxSlice_def (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    u.boxSlice hs t = Wkp.value (s - 2) (u.dt2 hs t) - u.spatialLaplacianSlice hs t := (rfl)

/-- `boxSlice` of the zero element vanishes. -/
@[simp, grind =]
theorem zero_boxSlice (hs : 2 ≤ s) (t : ℝ) :
    (0 : SpacetimeSobolev Ω s T).boxSlice hs t = 0 := by
  rw [boxSlice_def, zero_dt2, zero_spatialLaplacianSlice, ← Wkp.valueL_apply, map_zero, sub_zero]

/-- `boxSlice` commutes with addition. -/
@[simp, grind =]
theorem add_boxSlice (u v : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (u + v).boxSlice hs t = u.boxSlice hs t + v.boxSlice hs t := by
  simp only [boxSlice_def, add_dt2, add_spatialLaplacianSlice, ← Wkp.valueL_apply, map_add]
  abel

/-- `boxSlice` commutes with subtraction. -/
@[simp, grind =]
theorem sub_boxSlice (u v : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (u - v).boxSlice hs t = u.boxSlice hs t - v.boxSlice hs t := by
  simp only [boxSlice_def, sub_dt2, sub_spatialLaplacianSlice, ← Wkp.valueL_apply, map_sub]
  abel

/-- `boxSlice` commutes with scalar multiplication. -/
@[simp, grind =]
theorem smul_boxSlice (c : ℝ) (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    (c • u).boxSlice hs t = c • u.boxSlice hs t := by
  simp only [boxSlice_def, smul_dt2, smul_spatialLaplacianSlice, ← Wkp.valueL_apply, map_smul,
    smul_sub]

/-- Uniform `L²(Ω)` bound `‖u.boxSlice hs t‖ ≤ (1 + ‖traceCLM ℝ E3‖) * ‖u‖` across all `t : ℝ`. -/
theorem norm_boxSlice_le (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ) :
    ‖u.boxSlice hs t‖ ≤ (1 + ‖traceCLM ℝ E3‖) * ‖u‖ := by
  rw [boxSlice_def]
  have h1 : ‖Wkp.value (s - 2) (u.dt2 hs t)‖ ≤ ‖u‖ :=
    (Wkp.norm_value_le (s - 2) _).trans (u.norm_dt2_le hs t)
  have h2 : ‖u.spatialLaplacianSlice hs t‖ ≤ ‖traceCLM ℝ E3‖ * ‖u‖ := by
    rw [spatialLaplacianSlice_def]
    exact (Wkp.norm_weakLaplacianL_le _).trans (mul_le_mul_of_nonneg_left
      ((Wkp.norm_lowerOrderIter_le hs _).trans (u.norm_evalTime_le t)) (norm_nonneg _))
  calc
    ‖Wkp.value (s - 2) (u.dt2 hs t) - u.spatialLaplacianSlice hs t‖
      ≤ ‖Wkp.value (s - 2) (u.dt2 hs t)‖ + ‖u.spatialLaplacianSlice hs t‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖traceCLM ℝ E3‖ * ‖u‖ := add_le_add h1 h2
    _ = (1 + ‖traceCLM ℝ E3‖) * ‖u‖ := by ring

/-- Spatial distributional pairing for `boxSlice`: for every spatial test function `φ : 𝓓(Ω, ℝ)`
and every `t : ℝ`, `∫ φ · □u(t) = ∫ φ · ∂_t^2 u(t) - ∫ Δφ · u(t)`. -/
theorem integral_boxSlice_mul_testFunction (u : SpacetimeSobolev Ω s T) (hs : 2 ≤ s) (t : ℝ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (φ : E3 → ℝ) x * (u.boxSlice hs t : E3 → ℝ) x ∂volume =
      ∫ x, (φ : E3 → ℝ) x * (Wkp.value (s - 2) (u.dt2 hs t) : E3 → ℝ) x ∂volume -
        ∫ x, Δ (φ : E3 → ℝ) x * (Wkp.value s (u.evalTime t) : E3 → ℝ) x ∂volume := by
  have hset : ∀ f : Lp ℝ 2 ((volume : Measure E3).restrict (Ω : Set E3)),
      Integrable (fun x ↦ (φ : E3 → ℝ) x * (f : E3 → ℝ) x) volume := fun f ↦ by
    have hloc : LocallyIntegrableOn (f : E3 → ℝ) (Ω : Set E3) volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp f).locallyIntegrable one_le_two)
    simpa only [smul_eq_mul] using φ.integrable_smul hloc
  have h1 := hset (Wkp.value (s - 2) (u.dt2 hs t))
  have h2 := hset (u.spatialLaplacianSlice hs t)
  have hsub_ae : (fun x ↦ (φ : E3 → ℝ) x * (u.boxSlice hs t : E3 → ℝ) x) =ᵐ[volume]
      fun x ↦ (φ : E3 → ℝ) x * (Wkp.value (s - 2) (u.dt2 hs t) : E3 → ℝ) x -
        (φ : E3 → ℝ) x * (u.spatialLaplacianSlice hs t : E3 → ℝ) x := by
    have hcoe_restrict := Lp.coeFn_sub (Wkp.value (s - 2) (u.dt2 hs t))
      (u.spatialLaplacianSlice hs t)
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet] at hcoe_restrict
    filter_upwards [hcoe_restrict] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E3)
    · rw [boxSlice_def, hx hxΩ, Pi.sub_apply, mul_sub]
    · have hφ0 : (φ : E3 → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (φ.tsupport_subset hmem)
      simp [hφ0]
  rw [integral_congr_ae hsub_ae, integral_sub h1 h2]
  congr 1
  simp_rw [← smul_eq_mul]
  rw [spatialLaplacianSlice_def, ← Wkp.integral_laplacian_smul_eq_weakLaplacianL,
    Wkp.value_lowerOrderIter hs (u.evalTime t)]

/-- If `0 < T` and the order-zero trace `t ↦ u.evalTime t` vanishes throughout `[0, T]`, then every
time-derivative slice vanishes and `u = 0`. -/
theorem eq_zero_of_evalTime_eq_zero (hT : 0 < T) (u : SpacetimeSobolev Ω s T)
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) T, u.evalTime t = 0) : u = 0 := by
  have hmax : max 0 T = T := max_eq_right hT.le
  have hslice_Icc : ∀ (k : ℕ) (hk : k ≤ s), ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
      u.slice k hk t = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk t ht
      rw [hmax] at ht
      simpa only [evalTime_def] using h0 t ht
    | succ k ih =>
      intro hk t ht
      have hk' : k ≤ s := Nat.le_of_succ_le hk
      have hd_u := u.hasDerivWithinAt_slice k hk t ht
      have hd_0 : HasDerivWithinAt
          (fun τ ↦ Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s) (u.slice k hk' τ))
          0 (Set.Icc 0 (max 0 T)) t := by
        refine (hasDerivWithinAt_const t (Set.Icc 0 (max 0 T))
          (0 : Wkp (volume : Measure E3) Ω 2 (s - (k + 1)))).congr (fun τ hτ ↦ ?_) ?_
        · rw [ih hk' τ hτ, ← Wkp.lowerOrderIterL_apply, map_zero]
        · rw [ih hk' t ht, ← Wkp.lowerOrderIterL_apply, map_zero]
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 (max 0 T)) t := by
        rw [hmax]
        exact uniqueDiffOn_Icc hT t (by rwa [← hmax])
      exact (hd_u.derivWithin huniq).symm.trans (hd_0.derivWithin huniq)
  refine SpacetimeSobolev.ext fun k hk t ↦ ?_
  rw [zero_slice]
  by_cases ht0 : t < 0
  · rw [u.slice_of_lt_zero k hk t ht0]
    exact hslice_Icc k hk 0 ⟨le_rfl, le_max_left 0 T⟩
  · by_cases htT : max 0 T < t
    · rw [u.slice_of_gt_top k hk t htT]
      exact hslice_Icc k hk (max 0 T) ⟨le_max_left 0 T, le_rfl⟩
    · exact hslice_Icc k hk t ⟨not_lt.mp ht0, not_lt.mp htT⟩

private def clampTime (T t : ℝ) : ℝ :=
  min (max 0 T) (max 0 t)

private lemma clampTime_of_mem_Icc {T t : ℝ} (ht : t ∈ Set.Icc 0 (max 0 T)) :
    clampTime T t = t := by
  simp only [clampTime, max_eq_right ht.1, min_eq_right ht.2]

private lemma clampTime_of_lt_zero {T t : ℝ} (ht : t < 0) :
    clampTime T t = 0 := by
  simp only [clampTime, max_eq_left ht.le, min_eq_right (le_max_left 0 T)]

private lemma clampTime_of_gt_top {T t : ℝ} (ht : max 0 T < t) :
    clampTime T t = max 0 T := by
  have ht0 : 0 ≤ t := (le_max_left 0 T).trans ht.le
  simp only [clampTime, max_eq_right ht0, min_eq_left ht.le]

/-- Separable spacetime Sobolev wave `t ↦ g(t) • w` modulated by a smooth temporal profile
`g : ℝ → ℝ` (clamped outside `[0, max 0 T]`) and spatial profile `w : Wkp volume Ω 2 s`. -/
def ofTimeProfile (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (w : Wkp (volume : Measure E3) Ω 2 s) :
    SpacetimeSobolev Ω s T where
  slice k hk t := iteratedDeriv k g (clampTime T t) • Wkp.lowerOrderIter (Nat.sub_le s k) w
  continuousOn_slice k _ := by
    have hcont_clamp : Continuous (clampTime T) :=
      continuous_const.min (continuous_const.max continuous_id)
    exact ((hg.continuous_iteratedDeriv k (mod_cast le_top)).comp
      hcont_clamp).continuousOn.smul continuousOn_const
  slice_of_lt_zero k _ t ht := by
    rw [clampTime_of_lt_zero ht, clampTime_of_mem_Icc ⟨le_rfl, le_max_left 0 T⟩]
  slice_of_gt_top k _ t ht := by
    rw [clampTime_of_gt_top ht, clampTime_of_mem_Icc ⟨le_max_left 0 T, le_rfl⟩]
  hasDerivWithinAt_slice k hk t ht := by
    have hd_scalar : HasDerivWithinAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t)
        (Set.Icc 0 (max 0 T)) t := by
      rw [iteratedDeriv_succ]
      have hlt : ((k : ℕ∞) : ℕ∞ω) < ((⊤ : ℕ∞) : ℕ∞ω) :=
        WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
      exact ((hg.differentiable_iteratedDeriv k hlt) t).hasDerivAt.hasDerivWithinAt
    let wk1 := Wkp.lowerOrderIter (Nat.sub_le s (k + 1)) w
    have hd := hd_scalar.smul_const wk1
    have hfun : Set.EqOn
        (fun τ ↦ Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (iteratedDeriv k g (clampTime T τ) • Wkp.lowerOrderIter (Nat.sub_le s k) w))
        (fun τ ↦ iteratedDeriv k g τ • wk1)
        (Set.Icc 0 (max 0 T)) := by
      intro τ hτ
      dsimp only
      rw [clampTime_of_mem_Icc hτ, ← Wkp.lowerOrderIterL_apply, map_smul, Wkp.lowerOrderIterL_apply,
        Wkp.lowerOrderIter_lowerOrderIter]
    rw [clampTime_of_mem_Icc ht]
    exact hd.congr hfun (hfun ht)

/-- Slice formula for `ofTimeProfile` on `[0, max 0 T]`. -/
theorem ofTimeProfile_slice_of_mem (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (w : Wkp (volume : Measure E3) Ω 2 s) (k : ℕ) (hk : k ≤ s) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (max 0 T)) :
    (ofTimeProfile (T := T) g hg w).slice k hk t =
      iteratedDeriv k g t • Wkp.lowerOrderIter (Nat.sub_le s k) w := by
  change iteratedDeriv k g (clampTime T t) • _ = _
  rw [clampTime_of_mem_Icc ht]

/-- Order-zero evaluation of `ofTimeProfile` on `[0, max 0 T]`. -/
theorem ofTimeProfile_evalTime_of_mem (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (w : Wkp (volume : Measure E3) Ω 2 s) {t : ℝ} (ht : t ∈ Set.Icc 0 (max 0 T)) :
    (ofTimeProfile (T := T) g hg w).evalTime t = g t • w := by
  rw [evalTime_def, ofTimeProfile_slice_of_mem g hg w 0 (Nat.zero_le s) ht, iteratedDeriv_zero]
  simp

/-- First time derivative of `ofTimeProfile` on `[0, max 0 T]`. -/
theorem ofTimeProfile_dt1_of_mem (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (w : Wkp (volume : Measure E3) Ω 2 s) (hs : 1 ≤ s) {t : ℝ} (ht : t ∈ Set.Icc 0 (max 0 T)) :
    (ofTimeProfile (T := T) g hg w).dt1 hs t =
      deriv g t • Wkp.lowerOrderIter (Nat.sub_le s 1) w := by
  rw [dt1_def, ofTimeProfile_slice_of_mem g hg w 1 hs ht, iteratedDeriv_one]

/-- Second time derivative of `ofTimeProfile` on `[0, max 0 T]`. -/
theorem ofTimeProfile_dt2_of_mem (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (w : Wkp (volume : Measure E3) Ω 2 s) (hs : 2 ≤ s) {t : ℝ} (ht : t ∈ Set.Icc 0 (max 0 T)) :
    (ofTimeProfile (T := T) g hg w).dt2 hs t =
      iteratedDeriv 2 g t • Wkp.lowerOrderIter (Nat.sub_le s 2) w := by
  rw [dt2_def, ofTimeProfile_slice_of_mem g hg w 2 hs ht]

end SpacetimeSobolev

/-! ### 3. Cubic semilinear wave PDE & admissible coefficient pairs -/

section CubicWavePDE

/-- Admissibility class on coefficient pairs `(V, h)` for cubic semilinear wave equations:
`V ∈ C^∞(𝕄)` is a smooth linear potential and `h ∈ C^∞(𝕄)` is a smooth nowhere-vanishing cubic
nonlinearity coefficient on Minkowski spacetime `Spacetime3`. -/
class IsAdmissibleCubicWavePair (V h : Spacetime3 → ℝ) : Prop where
  /-- Smoothness `V ∈ C^∞(ℝ^{1+3})` of the linear potential. -/
  contDiff_potential : ContDiff ℝ ∞ V
  /-- Smoothness `h ∈ C^∞(ℝ^{1+3})` of the cubic nonlinearity coefficient. -/
  contDiff_cubic : ContDiff ℝ ∞ h
  /-- Non-vanishing condition `h(z) ≠ 0` everywhere on Minkowski spacetime. -/
  cubic_ne_zero : ∀ z : Spacetime3, h z ≠ 0

/-- Canonical admissible model pair `V = 0` and `h = 1` (the constant-coefficient cubic
wave equation `□u + u^3 = f`). -/
instance instIsAdmissibleCubicWavePairZeroOne :
    IsAdmissibleCubicWavePair (0 : Spacetime3 → ℝ) (fun _ ↦ 1) where
  contDiff_potential := contDiff_const
  contDiff_cubic := contDiff_const
  cubic_ne_zero _ := one_ne_zero

/-- Strong spacetime Sobolev solution predicate for the cubic semilinear wave Cauchy problem
`□u + V u + h u^3 = F` on `(0, T) × ℝ³` with vanishing initial data `u(0) = ∂_t u(0) = 0`. -/
def IsCubicWaveSolution (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F u : SpacetimeSobolev ⊤ s T) : Prop :=
  u.evalTime 0 = 0 ∧
    u.dt1 (Nat.le_of_succ_le hs) 0 = 0 ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : E3 ∂volume,
      (u.boxSlice hs t : E3 → ℝ) x +
          V (mkSpacetime t x) * u.continuousRep hs (mkSpacetime t x) +
          h (mkSpacetime t x) * (u.continuousRep hs (mkSpacetime t x)) ^ 3 =
        (Wkp.value s (F.evalTime t) : E3 → ℝ) x

/-- Definitional unfolding of `TauCeti.IsCubicWaveSolution`. -/
theorem isCubicWaveSolution_def (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F u : SpacetimeSobolev ⊤ s T) :
    IsCubicWaveSolution V h hs F u =
      (u.evalTime 0 = 0 ∧
        u.dt1 (Nat.le_of_succ_le hs) 0 = 0 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : E3 ∂volume,
          (u.boxSlice hs t : E3 → ℝ) x +
              V (mkSpacetime t x) * u.continuousRep hs (mkSpacetime t x) +
              h (mkSpacetime t x) * (u.continuousRep hs (mkSpacetime t x)) ^ 3 =
            (Wkp.value s (F.evalTime t) : E3 → ℝ) x) := (rfl)

/-- Equivalence characterization of `TauCeti.IsCubicWaveSolution`. -/
@[grind =]
theorem isCubicWaveSolution_iff (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F u : SpacetimeSobolev ⊤ s T) :
    IsCubicWaveSolution V h hs F u ↔
      u.evalTime 0 = 0 ∧
        u.dt1 (Nat.le_of_succ_le hs) 0 = 0 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ᵐ x : E3 ∂volume,
          (u.boxSlice hs t : E3 → ℝ) x +
              V (mkSpacetime t x) * u.continuousRep hs (mkSpacetime t x) +
              h (mkSpacetime t x) * (u.continuousRep hs (mkSpacetime t x)) ^ 3 =
            (Wkp.value s (F.evalTime t) : E3 → ℝ) x := Iff.rfl

/-- Zero wave `u = 0` solves `□u + V u + h u^3 = 0` for every coefficient pair `(V, h)`. -/
theorem isCubicWaveSolution_zero (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ} :
    IsCubicWaveSolution V h hs (0 : SpacetimeSobolev ⊤ s T) 0 := by
  refine ⟨SpacetimeSobolev.zero_evalTime 0, SpacetimeSobolev.zero_dt1 _ 0, fun t _ ↦ ?_⟩
  let μtop := (volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)
  have hzero_top : (0 : Lp ℝ 2 μtop) =ᵐ[volume] 0 := by
    simpa only [μtop, Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_zero ℝ 2 μtop
  filter_upwards [hzero_top] with x hx0
  rw [SpacetimeSobolev.zero_boxSlice, SpacetimeSobolev.zero_evalTime,
    SpacetimeSobolev.zero_continuousRep, ← Wkp.valueL_apply, map_zero, hx0]
  simp

/-- Any solution `u` of `IsCubicWaveSolution V h hs F u` vanishes identically for all past times
`t ≤ 0` (`u.evalTime t = 0`), matching the vanishing-past initial condition `u ≡ 0` for `t ≤ 0`. -/
theorem IsCubicWaveSolution.evalTime_eq_zero_of_nonpos {V h : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {F u : SpacetimeSobolev ⊤ s T} (hu : IsCubicWaveSolution V h hs F u) {t : ℝ}
    (ht : t ≤ 0) :
    u.evalTime t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hu.1
  · rw [SpacetimeSobolev.evalTime_def, u.slice_of_lt_zero 0 (Nat.zero_le s) t hlt,
      ← SpacetimeSobolev.evalTime_def, hu.1]

/-- The continuous representative `u.continuousRep hs` of any solution vanishes on `{t ≤ 0}`. -/
theorem IsCubicWaveSolution.continuousRep_eq_zero_of_timeCoord_nonpos {V h : Spacetime3 → ℝ}
    {s : ℕ} {hs : 2 ≤ s} {T : ℝ} {F u : SpacetimeSobolev ⊤ s T}
    (hu : IsCubicWaveSolution V h hs F u) {z : Spacetime3} (hz : z.snd ≤ 0) :
    u.continuousRep hs z = 0 := by
  rw [SpacetimeSobolev.continuousRep_def, hu.evalTime_eq_zero_of_nonpos hz,
    Wkp.lowerOrderIter_zero, map_zero]
  simp

/-- Negative non-tautology witness: `u = 0` cannot solve `IsCubicWaveSolution V h hs F 0` when
`F.evalTime t₀ ≠ 0` at some interior time `t₀ ∈ (0, T)`. -/
theorem not_isCubicWaveSolution_zero_of_evalTime_ne_zero {V h : Spacetime3 → ℝ} {s : ℕ}
    (hs : 2 ≤ s) {T t₀ : ℝ} {F : SpacetimeSobolev ⊤ s T} (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hF : F.evalTime t₀ ≠ 0) :
    ¬ IsCubicWaveSolution V h hs F 0 := by
  intro hsol
  apply hF
  apply Wkp.ext s
  have hval0 : Wkp.value s (0 : Wkp (volume : Measure E3) ⊤ 2 s) = 0 := by
    rw [← Wkp.valueL_apply, map_zero]
  rw [hval0]
  apply Lp.ext
  let μtop := (volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)
  have hzero_top : (0 : Lp ℝ 2 μtop) =ᵐ[volume] 0 := by
    simpa only [μtop, Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_zero ℝ 2 μtop
  have hpde := hsol.2.2 t₀ ht₀
  have hae : (Wkp.value s (F.evalTime t₀) : E3 → ℝ) =ᵐ[volume] (0 : Lp ℝ 2 μtop) := by
    filter_upwards [hpde, hzero_top] with x hx hx0
    rw [SpacetimeSobolev.zero_boxSlice, SpacetimeSobolev.zero_continuousRep] at hx
    simp only [Pi.zero_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hx
    rw [← hx, hx0]
  simpa only [μtop, Opens.coe_top, Measure.restrict_univ] using hae

/-- Uniqueness predicate `∃! u, IsCubicWaveSolution V h hs F u` for a whole-space source `F`. -/
def HasUniqueCubicWaveSolution (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) : Prop :=
  ∃! u : SpacetimeSobolev ⊤ s T, IsCubicWaveSolution V h hs F u

/-- Definitional unfolding of `TauCeti.HasUniqueCubicWaveSolution`. -/
theorem hasUniqueCubicWaveSolution_def (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) :
    HasUniqueCubicWaveSolution V h hs F =
      (∃! u : SpacetimeSobolev ⊤ s T, IsCubicWaveSolution V h hs F u) := (rfl)

end CubicWavePDE

/-! ### 4. Active observation-cylinder sources, source ball, and forward map `𝒫_{V,h}` -/

section ForwardMap

/-- Closed `ℝ`-submodule of whole-space spacetime Sobolev fields `SpacetimeSobolev ⊤ s T` vanishing
on the spatial exterior `{x : ℝ³ | ρ < ‖x‖}` of `closedBall 0 ρ`, representing active sources made
within `℧ = (0, T) × B(0, ρ)`. -/
def obsSourceSubmodule (ρ : ℝ) (s : ℕ) (T : ℝ) : Submodule ℝ (SpacetimeSobolev ⊤ s T) :=
  LinearMap.ker
    (SpacetimeSobolev.restrictSpatial (T := T) (s := s)
      (extComplOpens_le (⊤ : Opens E3)
        (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ)))).toLinearMap

/-- Membership characterization for `TauCeti.obsSourceSubmodule`. -/
@[simp, grind =]
theorem mem_obsSourceSubmodule_iff {ρ : ℝ} {s : ℕ} {T : ℝ} (F : SpacetimeSobolev ⊤ s T) :
    F ∈ obsSourceSubmodule ρ s T ↔
      SpacetimeSobolev.restrictSpatial
        (extComplOpens_le (⊤ : Opens E3)
          (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ))) F = 0 :=
  LinearMap.mem_ker

/-- `obsSourceSubmodule ρ s T` is a closed subspace of `SpacetimeSobolev ⊤ s T`. -/
theorem isClosed_obsSourceSubmodule (ρ : ℝ) (s : ℕ) (T : ℝ) :
    IsClosed (obsSourceSubmodule ρ s T : Set (SpacetimeSobolev ⊤ s T)) :=
  ContinuousLinearMap.isClosed_ker
    (SpacetimeSobolev.restrictSpatial (T := T) (s := s)
      (extComplOpens_le (⊤ : Opens E3)
        (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ))))

/-- Isometric lift of any compactly supported field `f : SpacetimeSobolev (spatialBallOpens ρ) s T`
(supported in a compact set `K ⊆ B(0, ρ)`) into the active whole-space source space
`obsSourceSubmodule ρ s T`. -/
def liftCompactBallSource {ρ T : ℝ} (hT : 0 < T) {s : ℕ} {K : Set E3} (hK : IsCompact K)
    (hK_sub : K ⊆ (spatialBallOpens ρ : Set E3))
    (f : SpacetimeSobolev (spatialBallOpens ρ) s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    obsSourceSubmodule ρ s T :=
  ⟨f.extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤) hK hK_sub hsupp, by
    rw [mem_obsSourceSubmodule_iff]
    refine SpacetimeSobolev.eq_zero_of_evalTime_eq_zero hT _ fun t _ ↦ ?_
    let hle := extComplOpens_le (⊤ : Opens E3) (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ))
    let W := extComplOpens (⊤ : Opens E3) (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ))
    let Fext := f.extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤) hK hK_sub hsupp
    rw [SpacetimeSobolev.restrictSpatial_evalTime hle Fext t]
    apply Wkp.ext s
    have hval0 : Wkp.value s (0 : Wkp (volume : Measure E3) W 2 s) = 0 := by
      rw [← Wkp.valueL_apply, map_zero]
    rw [hval0]
    apply Lp.ext
    have hval_ext :=
      SpacetimeSobolev.value_evalTime_extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤)
        hK hK_sub f hsupp t
    have hind_ae := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
      (spatialBallOpens ρ).isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : spatialBallOpens ρ ≤ ⊤))
      (Wkp.value s (f.evalTime t))
    have hind_vol : (extendByZeroLpₗᵢ ℝ (volume : Measure E3)
        (spatialBallOpens ρ).isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : spatialBallOpens ρ ≤ ⊤))
        (Wkp.value s (f.evalTime t)) : E3 → ℝ) =ᵐ[volume]
        (spatialBallOpens ρ : Set E3).indicator (Wkp.value s (f.evalTime t)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hind_ae
    filter_upwards [Wkp.value_restrictL_ae (mu := volume) (p := 2) hle s (Fext.evalTime t),
      ae_restrict_of_ae hind_vol,
      Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3)),
      ae_restrict_mem W.isOpen.measurableSet] with x hx1 hx_ind hx0 hxW
    rw [hx1, hx0, Pi.zero_apply, hval_ext, hx_ind]
    have hx_not_closed : x ∉ Metric.closedBall (0 : E3) ρ :=
      ((coe_extComplOpens (⊤ : Opens E3)
        (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ))).subset hxW).1
    have hx_not_ball : x ∉ (spatialBallOpens ρ : Set E3) := fun hxb ↦
      hx_not_closed (Metric.ball_subset_closedBall ((coe_spatialBallOpens ρ).subset hxb))
    exact Set.indicator_of_notMem hx_not_ball _⟩

/-- `liftCompactBallSource` preserves the spacetime Sobolev norm isometrically:
`‖liftCompactBallSource ... f ...‖ = ‖f‖`. -/
theorem norm_liftCompactBallSource {ρ T : ℝ} (hT : 0 < T) {s : ℕ} {K : Set E3} (hK : IsCompact K)
    (hK_sub : K ⊆ (spatialBallOpens ρ : Set E3))
    (f : SpacetimeSobolev (spatialBallOpens ρ) s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    ‖liftCompactBallSource hT hK hK_sub f hsupp‖ = ‖f‖ :=
  SpacetimeSobolev.norm_extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤) hK hK_sub f hsupp

/-- Coercion-norm form of `norm_liftCompactBallSource` in `simp` normal form. -/
@[simp]
theorem coe_norm_liftCompactBallSource {ρ T : ℝ} (hT : 0 < T) {s : ℕ} {K : Set E3}
    (hK : IsCompact K) (hK_sub : K ⊆ (spatialBallOpens ρ : Set E3))
    (f : SpacetimeSobolev (spatialBallOpens ρ) s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    ‖(liftCompactBallSource hT hK hK_sub f hsupp : SpacetimeSobolev ⊤ s T)‖ = ‖f‖ :=
  norm_liftCompactBallSource hT hK hK_sub f hsupp

/-- Restricting `liftCompactBallSource` back to `spatialBallOpens ρ` recovers `f`. -/
@[simp]
theorem restrictSpatial_liftCompactBallSource {ρ T : ℝ} (hT : 0 < T) {s : ℕ} {K : Set E3}
    (hK : IsCompact K) (hK_sub : K ⊆ (spatialBallOpens ρ : Set E3))
    (f : SpacetimeSobolev (spatialBallOpens ρ) s T)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂(volume : Measure E3).restrict (spatialBallOpens ρ : Set E3),
        x ∉ K → Wkp.value s (f.evalTime t) x = 0) :
    SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)
      (liftCompactBallSource hT hK hK_sub f hsupp).val = f :=
  SpacetimeSobolev.restrictSpatial_extendByZeroSpatial hT (le_top : spatialBallOpens ρ ≤ ⊤)
    hK hK_sub f hsupp

/-- Closed source ball `ℬ^s_ϱ(℧) := { f ∈ obsSourceSubmodule ρ s T : ‖f‖ ≤ ϱ }` of radius `ϱ`
in the active observation-cylinder source space. -/
def sourceBall (ρ : ℝ) (s : ℕ) (T ϱ : ℝ) : Set (obsSourceSubmodule ρ s T) :=
  Metric.closedBall 0 ϱ

/-- Definitional unfolding of `TauCeti.sourceBall`. -/
theorem sourceBall_def (ρ : ℝ) (s : ℕ) (T ϱ : ℝ) :
    sourceBall ρ s T ϱ = Metric.closedBall (0 : obsSourceSubmodule ρ s T) ϱ := (rfl)

/-- Membership in `sourceBall ρ s T ϱ` holds if and only if `‖f‖ ≤ ϱ`. -/
@[simp, grind =]
theorem mem_sourceBall_iff {ρ : ℝ} {s : ℕ} {T ϱ : ℝ} (f : obsSourceSubmodule ρ s T) :
    f ∈ sourceBall ρ s T ϱ ↔ ‖f‖ ≤ ϱ :=
  mem_closedBall_zero_iff

/-- Zero belongs to `sourceBall ρ s T ϱ` whenever `0 ≤ ϱ`. -/
theorem zero_mem_sourceBall {ρ : ℝ} {s : ℕ} {T ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (0 : obsSourceSubmodule ρ s T) ∈ sourceBall ρ s T ϱ := by
  rw [mem_sourceBall_iff, norm_zero]
  exact hϱ

/-- Non-triviality of `sourceBall`: for every `0 < ρ`, `0 < T`, `0 < ϱ`, and `s : ℕ`, there exists
a nonzero active source `f ∈ sourceBall ρ s T ϱ` with `0 < ‖f‖ ≤ ϱ`. -/
theorem exists_nonzero_mem_sourceBall {ρ T ϱ : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hϱ : 0 < ϱ)
    (s : ℕ) :
    ∃ f ∈ sourceBall ρ s T ϱ, f ≠ 0 := by
  obtain ⟨f0, hf0_ne, hsupp, -⟩ := exists_nonzero_spacetimeSobolev_ball hρ hT s
  have hK_sub : Metric.closedBall (0 : E3) (ρ / 2) ⊆ (spatialBallOpens ρ : Set E3) := by
    rw [coe_spatialBallOpens]; exact Metric.closedBall_subset_ball (by linarith)
  let F0 : obsSourceSubmodule ρ s T :=
    liftCompactBallSource hT (isCompact_closedBall 0 (ρ / 2)) hK_sub f0 hsupp
  have hF0_norm_pos : 0 < ‖F0‖ := by
    rw [norm_liftCompactBallSource]
    exact norm_pos_iff.mpr hf0_ne
  let c : ℝ := ϱ / ‖F0‖
  have hc_pos : 0 < c := div_pos hϱ hF0_norm_pos
  refine ⟨c • F0, ?_, smul_ne_zero hc_pos.ne' (norm_pos_iff.mp hF0_norm_pos)⟩
  rw [mem_sourceBall_iff, norm_smul, Real.norm_of_nonneg hc_pos.le,
    div_mul_cancel₀ ϱ hF0_norm_pos.ne']

/-- Forward wave selector `cubicWaveSolution V h hs F : SpacetimeSobolev ⊤ s T` returning a
solution of `IsCubicWaveSolution V h hs F u` when one exists, and `0` otherwise. -/
def cubicWaveSolution (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) : SpacetimeSobolev ⊤ s T :=
  @dite _ (∃ u : SpacetimeSobolev ⊤ s T, IsCubicWaveSolution V h hs F u)
    (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `TauCeti.cubicWaveSolution`. -/
theorem cubicWaveSolution_def (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (F : SpacetimeSobolev ⊤ s T) :
    cubicWaveSolution V h hs F =
      @dite _ (∃ u : SpacetimeSobolev ⊤ s T, IsCubicWaveSolution V h hs F u)
        (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ 0) := (rfl)

/-- Whenever `IsCubicWaveSolution V h hs F u` holds for some `u`, `cubicWaveSolution V h hs F`
is itself a genuine solution of `IsCubicWaveSolution V h hs F`. -/
theorem cubicWaveSolution_spec {V h : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s} {T : ℝ}
    {F : SpacetimeSobolev ⊤ s T} (hex : ∃ u, IsCubicWaveSolution V h hs F u) :
    IsCubicWaveSolution V h hs F (cubicWaveSolution V h hs F) := by
  rw [cubicWaveSolution_def]
  split
  · next h' => exact h'.choose_spec
  · next h' => exact False.elim (h' hex)

/-- Under uniqueness `HasUniqueCubicWaveSolution V h hs F`, `cubicWaveSolution V h hs F` equals any
verified solution `u` of `IsCubicWaveSolution V h hs F u`. -/
theorem IsCubicWaveSolution.cubicWaveSolution_eq {V h : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {F u : SpacetimeSobolev ⊤ s T} (hu : IsCubicWaveSolution V h hs F u)
    (huniq : HasUniqueCubicWaveSolution V h hs F) :
    cubicWaveSolution V h hs F = u :=
  huniq.unique (cubicWaveSolution_spec ⟨u, hu⟩) hu

/-- Unconditionally at zero source `F = 0`, `cubicWaveSolution V h hs 0` solves the homogeneous
cubic wave equation `IsCubicWaveSolution V h hs 0`. -/
theorem isCubicWaveSolution_cubicWaveSolution_zero (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s)
    {T : ℝ} :
    IsCubicWaveSolution V h hs 0 (cubicWaveSolution V h hs (0 : SpacetimeSobolev ⊤ s T)) :=
  cubicWaveSolution_spec ⟨0, isCubicWaveSolution_zero V h hs⟩

/-- **Source-to-solution operator** `𝒫_{V,h}`: maps an active source `f : obsSourceSubmodule ρ s T`
to the observation-cylinder restriction `u|_{℧} ∈ SpacetimeSobolev (spatialBallOpens ρ) s T` of the
forward wave `u`. -/
def cubicSourceToSolutionMap (ρ : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (f : obsSourceSubmodule ρ s T) : SpacetimeSobolev (spatialBallOpens ρ) s T :=
  SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)
    (cubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T))

/-- Definitional unfolding of `TauCeti.cubicSourceToSolutionMap`. -/
theorem cubicSourceToSolutionMap_def (ρ : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (f : obsSourceSubmodule ρ s T) :
    cubicSourceToSolutionMap ρ V h hs f =
      SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤)
        (cubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T)) := (rfl)

/-- Under uniqueness, `cubicSourceToSolutionMap ρ V h hs f` equals `restrictSpatial le_top u` for
any verified whole-space solution `u` of `IsCubicWaveSolution V h hs f.1 u`. -/
theorem cubicSourceToSolutionMap_eq_of_unique {ρ : ℝ} {V h : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T : ℝ} {f : obsSourceSubmodule ρ s T} {u : SpacetimeSobolev ⊤ s T}
    (hu : IsCubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T) u)
    (huniq : HasUniqueCubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T)) :
    cubicSourceToSolutionMap ρ V h hs f =
      SpacetimeSobolev.restrictSpatial (le_top : spatialBallOpens ρ ≤ ⊤) u := by
  rw [cubicSourceToSolutionMap_def, hu.cubicWaveSolution_eq huniq]

/-- Local well-posedness and linear-growth stability predicate on `sourceBall ρ s T ϱ` for the
cubic semilinear wave Cauchy problem. -/
def IsWellPosedCubicWaveOnBall (ρ : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s)
    (T ϱ : ℝ) : Prop :=
  0 < ϱ ∧ ∃ C : ℝ, 0 < C ∧ ∀ f ∈ sourceBall ρ s T ϱ,
    HasUniqueCubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T) ∧
      ‖cubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T)‖ ≤ C * ‖f‖

/-- Definitional unfolding of `TauCeti.IsWellPosedCubicWaveOnBall`. -/
theorem isWellPosedCubicWaveOnBall_def (ρ : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s)
    (T ϱ : ℝ) :
    IsWellPosedCubicWaveOnBall ρ V h hs T ϱ =
      (0 < ϱ ∧ ∃ C : ℝ, 0 < C ∧ ∀ f ∈ sourceBall ρ s T ϱ,
        HasUniqueCubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T) ∧
          ‖cubicWaveSolution V h hs (f : SpacetimeSobolev ⊤ s T)‖ ≤ C * ‖f‖) := (rfl)

/-- Under `IsWellPosedCubicWaveOnBall`, `cubicSourceToSolutionMap ρ V h hs 0 = 0` and the
observation map satisfies the linear-growth bound `‖𝒫_{V,h}(f)‖ ≤ C * ‖f‖` on `sourceBall`. -/
theorem IsWellPosedCubicWaveOnBall.map_zero_and_bound {ρ : ℝ} {V h : Spacetime3 → ℝ} {s : ℕ}
    {hs : 2 ≤ s} {T ϱ : ℝ} (hwp : IsWellPosedCubicWaveOnBall ρ V h hs T ϱ) :
    cubicSourceToSolutionMap ρ V h hs (0 : obsSourceSubmodule ρ s T) = 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f ∈ sourceBall ρ s T ϱ,
        ‖cubicSourceToSolutionMap ρ V h hs f‖ ≤ C * ‖f‖ := by
  obtain ⟨hϱ, C, hC, hball⟩ := hwp
  refine ⟨?_, C, hC, fun f hf ↦ ?_⟩
  · have huniq0 := (hball 0 (zero_mem_sourceBall hϱ.le)).1
    rw [cubicSourceToSolutionMap_eq_of_unique (isCubicWaveSolution_zero V h hs) huniq0, map_zero]
  · exact (SpacetimeSobolev.norm_restrictSpatial_le _ _).trans (hball f hf).2

/-- Source-to-solution map uniform discrepancy bound on `sourceBall ρ s T ϱ`:
for every active source `f ∈ ℬ^s_ϱ(℧)`, `‖𝒫_{V,h}(f) - 𝒫_{V',h'}(f)‖_{ℋ^s(℧)} ≤ δ`. -/
def HasForwardMapDiscrepancyLe (ρ : ℝ) (V h V' h' : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s)
    (T ϱ δ : ℝ) : Prop :=
  ∀ f ∈ sourceBall ρ s T ϱ,
    ‖cubicSourceToSolutionMap ρ V h hs f - cubicSourceToSolutionMap ρ V' h' hs f‖ ≤ δ

/-- Definitional unfolding of `TauCeti.HasForwardMapDiscrepancyLe`. -/
theorem hasForwardMapDiscrepancyLe_def (ρ : ℝ) (V h V' h' : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s)
    (T ϱ δ : ℝ) :
    HasForwardMapDiscrepancyLe ρ V h V' h' hs T ϱ δ =
      (∀ f ∈ sourceBall ρ s T ϱ,
        ‖cubicSourceToSolutionMap ρ V h hs f -
          cubicSourceToSolutionMap ρ V' h' hs f‖ ≤ δ) := (rfl)

/-- Equivalence characterization of `TauCeti.HasForwardMapDiscrepancyLe`. -/
@[simp, grind =]
theorem hasForwardMapDiscrepancyLe_iff {ρ : ℝ} {V h V' h' : Spacetime3 → ℝ} {s : ℕ} (hs : 2 ≤ s)
    {T ϱ δ : ℝ} :
    HasForwardMapDiscrepancyLe ρ V h V' h' hs T ϱ δ ↔
      ∀ f ∈ sourceBall ρ s T ϱ,
        ‖cubicSourceToSolutionMap ρ V h hs f - cubicSourceToSolutionMap ρ V' h' hs f‖ ≤ δ :=
  Iff.rfl

/-- Monotonicity of `HasForwardMapDiscrepancyLe` in the error threshold `δ ≤ δ'`. -/
theorem HasForwardMapDiscrepancyLe.mono {ρ : ℝ} {V h V' h' : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T ϱ δ δ' : ℝ} (hdisc : HasForwardMapDiscrepancyLe ρ V h V' h' hs T ϱ δ) (hle : δ ≤ δ') :
    HasForwardMapDiscrepancyLe ρ V h V' h' hs T ϱ δ' :=
  fun f hf ↦ (hdisc f hf).trans hle

/-- Reflexivity of `HasForwardMapDiscrepancyLe` for any `0 ≤ δ`. -/
theorem hasForwardMapDiscrepancyLe_refl (ρ : ℝ) (V h : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s)
    (T ϱ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasForwardMapDiscrepancyLe ρ V h V h hs T ϱ δ := by
  intro f _
  rw [sub_self, norm_zero]
  exact hδ

/-- Symmetry of `HasForwardMapDiscrepancyLe` between `(V, h)` and `(V', h')`. -/
theorem HasForwardMapDiscrepancyLe.symm {ρ : ℝ} {V h V' h' : Spacetime3 → ℝ} {s : ℕ} {hs : 2 ≤ s}
    {T ϱ δ : ℝ} (hdisc : HasForwardMapDiscrepancyLe ρ V h V' h' hs T ϱ δ) :
    HasForwardMapDiscrepancyLe ρ V' h' V h hs T ϱ δ := by
  intro f hf
  rw [norm_sub_rev]
  exact hdisc f hf

/-- Triangle inequality for `HasForwardMapDiscrepancyLe`. -/
theorem HasForwardMapDiscrepancyLe.trans_add {ρ : ℝ} {V₁ h₁ V₂ h₂ V₃ h₃ : Spacetime3 → ℝ} {s : ℕ}
    {hs : 2 ≤ s} {T ϱ δ₁ δ₂ : ℝ}
    (h12 : HasForwardMapDiscrepancyLe ρ V₁ h₁ V₂ h₂ hs T ϱ δ₁)
    (h23 : HasForwardMapDiscrepancyLe ρ V₂ h₂ V₃ h₃ hs T ϱ δ₂) :
    HasForwardMapDiscrepancyLe ρ V₁ h₁ V₃ h₃ hs T ϱ (δ₁ + δ₂) := by
  intro f hf
  calc
    ‖cubicSourceToSolutionMap ρ V₁ h₁ hs f - cubicSourceToSolutionMap ρ V₃ h₃ hs f‖
      ≤ ‖cubicSourceToSolutionMap ρ V₁ h₁ hs f - cubicSourceToSolutionMap ρ V₂ h₂ hs f‖ +
          ‖cubicSourceToSolutionMap ρ V₂ h₂ hs f - cubicSourceToSolutionMap ρ V₃ h₃ hs f‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add (h12 f hf) (h23 f hf)

end ForwardMap

/-! ### 5. Non-vacuity benchmark: genuinely time-evolving admissible cubic wave solution -/

section ManufacturedCubicWave

private lemma testFunctionLp_top_ae (φ : 𝓓((⊤ : Opens E3), ℝ)) :
    (testFunctionLp (mu := volume) (Omega := (⊤ : Opens E3)) 2 φ : E3 → ℝ) =ᵐ[volume]
      (φ : E3 → ℝ) := by
  have h := (ae_restrict_iff' (⊤ : Opens E3).isOpen.measurableSet).mp
    (testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E3)) 2 φ)
  filter_upwards [h] with x hx
  exact hx trivial

private lemma restrictL_ofTestFunctionₗ_extCompl_eq_zero {K : Set E3} (hK : IsClosed K) (s : ℕ)
    (φ : 𝓓((⊤ : Opens E3), ℝ)) (hsupp : tsupport (φ : E3 → ℝ) ⊆ K) :
    Wkp.restrictL (extComplOpens_le (⊤ : Opens E3) hK) s
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ) = 0 := by
  let W := extComplOpens (⊤ : Opens E3) hK
  let hle := extComplOpens_le (⊤ : Opens E3) hK
  apply Wkp.ext s
  have hval0 : Wkp.value s (0 : Wkp (volume : Measure E3) W 2 s) = 0 := by
    rw [← Wkp.valueL_apply, map_zero]
  rw [hval0]
  apply Lp.ext
  have hae : (Wkp.value s (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ) : E3 → ℝ) =ᵐ[volume]
      (φ : E3 → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae φ
  filter_upwards [Wkp.value_restrictL_ae (mu := volume) (p := 2) hle s _, ae_restrict_of_ae hae,
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3)),
    ae_restrict_mem W.isOpen.measurableSet] with x hx1 hx2 hx0 hxW
  rw [hx1, hx2, hx0, Pi.zero_apply]
  have hx_not_K : x ∉ K := ((coe_extComplOpens (⊤ : Opens E3) hK).subset hxW).1
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx_not_K (hsupp hmem)

private lemma ofTimeProfile_mem_obsSourceSubmodule {ρ T : ℝ} {s : ℕ} (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (φ : 𝓓((⊤ : Opens E3), ℝ))
    (hsupp : tsupport (φ : E3 → ℝ) ⊆ Metric.closedBall 0 ρ) :
    SpacetimeSobolev.ofTimeProfile (T := T) g hg
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ) ∈ obsSourceSubmodule ρ s T := by
  rw [mem_obsSourceSubmodule_iff]
  refine SpacetimeSobolev.ext fun k hk t ↦ ?_
  rw [SpacetimeSobolev.restrictSpatial_slice, SpacetimeSobolev.zero_slice]
  change Wkp.restrictL _ (s - k)
      (_ • Wkp.lowerOrderIter (Nat.sub_le s k)
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ)) = 0
  rw [map_smul, Wkp.lowerOrderIter_ofTestFunctionₗ (Nat.sub_le s k) φ,
    restrictL_ofTestFunctionₗ_extCompl_eq_zero Metric.isClosed_closedBall (s - k) φ hsupp,
    smul_zero]

private lemma testFunction_laplacian (φ : 𝓓((⊤ : Opens E3), ℝ)) :
    ContDiff ℝ ∞ (Δ (φ : E3 → ℝ)) ∧ Function.support (Δ (φ : E3 → ℝ)) ⊆ tsupport (φ : E3 → ℝ) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have heq : Δ (φ : E3 → ℝ) = (traceCLM ℝ E3) ∘ iteratedGradientTestFunction φ 1 := by
      ext x
      rw [Function.comp_apply, traceCLM_apply, iteratedGradientTestFunction_def,
        laplacian_eq_trace_iteratedGradientChain_one]
    rw [heq]
    exact (traceCLM ℝ E3).contDiff.comp (contDiff_iteratedGradientTestFunction φ 1)
  · by_contra hx_not
    apply hx
    have hev : (φ : E3 → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hx_not
    exact (laplacian_congr_nhds hev).eq_of_nhds.trans (congrFun laplacian_const x)

private lemma continuousRep_ofTimeProfile_testFunction {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (φ : 𝓓((⊤ : Opens E3), ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (max 0 T)) (x : E3) :
    (SpacetimeSobolev.ofTimeProfile (T := T) g hg
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ)).continuousRep hs (mkSpacetime t x) =
      g t * (φ : E3 → ℝ) x := by
  let wφ := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ
  let u : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g hg wφ
  have hae_φ : (Wkp.value s wφ : E3 → ℝ) =ᵐ[volume] (φ : E3 → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae φ
  have hae_u : (Wkp.value s (u.evalTime t) : E3 → ℝ) =ᵐ[volume] fun y ↦ g t * (φ : E3 → ℝ) y := by
    rw [SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g hg wφ ht, ← Wkp.valueL_apply,
      map_smul, Wkp.valueL_apply]
    let μtop := (volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)
    have hsmul_ae : ((g t • Wkp.value s wφ : Lp ℝ 2 μtop) : E3 → ℝ) =ᵐ[volume]
        g t • (Wkp.value s wφ : E3 → ℝ) := by
      simpa only [μtop, Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_smul (g t) (Wkp.value s wφ)
    filter_upwards [hsmul_ae, hae_φ] with y hy1 hy2
    rw [hy1, Pi.smul_apply, hy2, smul_eq_mul]
  have hcont_mk : Continuous (fun y : E3 ↦ mkSpacetime t y) := by
    have hmk : (fun y : E3 ↦ mkSpacetime t y) =
        fun y : E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (y, t) :=
      funext fun y ↦ mkSpacetime_def t y
    rw [hmk]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hcont_l : Continuous (fun y : E3 ↦ u.continuousRep hs (mkSpacetime t y)) :=
    (u.continuous_continuousRep hs).comp hcont_mk
  have hcont_r : Continuous (fun y : E3 ↦ g t * (φ : E3 → ℝ) y) :=
    continuous_const.mul φ.contDiff.continuous
  exact congrFun ((hcont_l.ae_eq_iff_eq volume hcont_r).mp
    ((u.evalTime_ae_eq_continuousRep hs t).symm.trans hae_u)) x

private lemma boxSlice_ofTimeProfile_testFunction_ae {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (φ : 𝓓((⊤ : Opens E3), ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (max 0 T)) :
    ((SpacetimeSobolev.ofTimeProfile (T := T) g hg
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ)).boxSlice hs t : E3 → ℝ) =ᵐ[volume]
      fun x ↦ iteratedDeriv 2 g t * (φ : E3 → ℝ) x - g t * Δ (φ : E3 → ℝ) x := by
  let wφ := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ
  let u : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g hg wφ
  have hbox_eq : u.boxSlice hs t =
      iteratedDeriv 2 g t • Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) wφ) -
        g t • Wkp.weakLaplacianL (Wkp.lowerOrderIter hs wφ) := by
    rw [SpacetimeSobolev.boxSlice_def,
      SpacetimeSobolev.ofTimeProfile_dt2_of_mem g hg wφ hs ht,
      ← Wkp.valueL_apply, map_smul, Wkp.valueL_apply,
      SpacetimeSobolev.spatialLaplacianSlice_def,
      SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g hg wφ ht,
      ← Wkp.lowerOrderIterL_apply (j := 2) hs, map_smul, map_smul, Wkp.lowerOrderIterL_apply]
  have hae_s2 : (Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) wφ) : E3 → ℝ)
      =ᵐ[volume] (φ : E3 → ℝ) := by
    rw [Wkp.value_lowerOrderIter (Nat.sub_le s 2) wφ, Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae φ
  have hae_lap : (Wkp.weakLaplacianL (Wkp.lowerOrderIter hs wφ) : E3 → ℝ)
      =ᵐ[volume] Δ (φ : E3 → ℝ) := by
    rw [Wkp.lowerOrderIter_ofTestFunctionₗ hs φ]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Wkp.weakLaplacianL_ofTestFunctionₗ_ae_eq (mu := volume) (p := 2) φ
  rw [hbox_eq]
  have hsub := Lp.coeFn_sub
    (iteratedDeriv 2 g t • Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) wφ))
    (g t • Wkp.weakLaplacianL (Wkp.lowerOrderIter hs wφ))
  have hs1 := Lp.coeFn_smul (iteratedDeriv 2 g t)
    (Wkp.value (s - 2) (Wkp.lowerOrderIter (Nat.sub_le s 2) wφ))
  have hs2 := Lp.coeFn_smul (g t) (Wkp.weakLaplacianL (Wkp.lowerOrderIter hs wφ))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsub hs1 hs2
  filter_upwards [hsub, hs1, hs2, hae_s2, hae_lap] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul, smul_eq_mul]

/-- **Genuine non-vacuity benchmark on the admissible cubic wave domain**:
for every spatial observation radius `0 < ρ`, time horizon `0 < T`, and Sobolev order `2 ≤ s`
(including the supercritical algebra regime `s ≥ 4`), the admissible cubic coefficient pair
`(V, h) = (0, 1)` (`□u + u^3 = F`) admits a nonzero active source `F ∈ obsSourceSubmodule ρ s T`
and a nonzero genuinely time-evolving whole-space solution `u : SpacetimeSobolev ⊤ s T` satisfying
`IsCubicWaveSolution 0 (fun _ ↦ 1) hs F.1 u` with `u.continuousRep hs (mkSpacetime (T / 2) 0) > 0`.
-/
theorem exists_nonzero_admissible_cubicWaveSolution {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    {s : ℕ} (hs : 2 ≤ s) :
    IsAdmissibleCubicWavePair (0 : Spacetime3 → ℝ) (fun _ ↦ 1) ∧
      ∃ (F : obsSourceSubmodule ρ s T) (u : SpacetimeSobolev ⊤ s T),
        F ≠ 0 ∧ u ≠ 0 ∧
        0 < u.continuousRep hs (mkSpacetime (T / 2) 0) ∧
        IsCubicWaveSolution (0 : Spacetime3 → ℝ) (fun _ ↦ 1) hs
          (F : SpacetimeSobolev ⊤ s T) u := by
  refine ⟨inferInstance, ?_⟩
  let bump : ContDiffBump (0 : E3) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have htsupp_eq : tsupport (bump : E3 → ℝ) = Metric.closedBall 0 (ρ / 2) := bump.tsupport_eq
  have htsupp_bump : tsupport (bump : E3 → ℝ) ⊆ Metric.closedBall 0 ρ :=
    htsupp_eq.trans_subset (Metric.closedBall_subset_closedBall (by linarith))
  let φ : 𝓓((⊤ : Opens E3), ℝ) :=
    ⟨bump, bump.contDiff, bump.hasCompactSupport, subset_univ _⟩
  obtain ⟨hcont_lap, hsupp_lap⟩ := testFunction_laplacian φ
  let φLap : 𝓓((⊤ : Opens E3), ℝ) :=
    ⟨Δ (φ : E3 → ℝ), hcont_lap,
      HasCompactSupport.of_support_subset_isCompact bump.hasCompactSupport.isCompact hsupp_lap,
      subset_univ _⟩
  have hsupp_cube : Function.support (fun x : E3 ↦ (bump x) ^ 3) ⊆ tsupport (φ : E3 → ℝ) :=
    fun y hx ↦ subset_tsupport _ fun h0 ↦ hx (by change bump y = 0 at h0; simp [h0])
  let φCube : 𝓓((⊤ : Opens E3), ℝ) :=
    ⟨fun x ↦ (bump x) ^ 3, bump.contDiff.pow 3,
      HasCompactSupport.of_support_subset_isCompact bump.hasCompactSupport.isCompact hsupp_cube,
      subset_univ _⟩
  let g3 : ℝ → ℝ := fun t ↦ t ^ 3
  let g1 : ℝ → ℝ := fun t ↦ 6 * t
  let g9 : ℝ → ℝ := fun t ↦ t ^ 9
  have hg3 : ContDiff ℝ ∞ g3 := contDiff_id.pow 3
  have hg1 : ContDiff ℝ ∞ g1 := contDiff_const.mul contDiff_id
  have hg9 : ContDiff ℝ ∞ g9 := contDiff_id.pow 9
  let wφ := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φ
  let wLap := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φLap
  let wCube := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) s φCube
  let u : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g3 hg3 wφ
  let F1 : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g1 hg1 wφ
  let F2 : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g3 hg3 wLap
  let F3 : SpacetimeSobolev ⊤ s T := SpacetimeSobolev.ofTimeProfile g9 hg9 wCube
  have hF_mem : F1 - F2 + F3 ∈ obsSourceSubmodule ρ s T :=
    Submodule.add_mem _
      (Submodule.sub_mem _
        (ofTimeProfile_mem_obsSourceSubmodule g1 hg1 φ htsupp_bump)
        (ofTimeProfile_mem_obsSourceSubmodule g3 hg3 φLap
          ((closure_minimal hsupp_lap (isClosed_tsupport _)).trans htsupp_bump)))
      (ofTimeProfile_mem_obsSourceSubmodule g9 hg9 φCube
        ((closure_minimal hsupp_cube (isClosed_tsupport _)).trans htsupp_bump))
  let F : obsSourceSubmodule ρ s T := ⟨F1 - F2 + F3, hF_mem⟩
  have hmax : max 0 T = T := max_eq_right hT.le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (max 0 T) := ⟨le_rfl, le_max_left 0 T⟩
  have hg3_deriv : ∀ t : ℝ, deriv g3 t = 3 * t ^ 2 := fun t ↦ by
    have hd := (hasDerivAt_pow 3 t).deriv
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hd
  have hg3_iter2 : ∀ t : ℝ, iteratedDeriv 2 g3 t = 6 * t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (funext hg3_deriv : deriv g3 = fun τ ↦ 3 * τ ^ 2)]
    have hd := ((hasDerivAt_pow 2 t).const_mul 3).deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
    linarith [hd]
  have hu0 : u.evalTime 0 = 0 := by
    rw [SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g3 hg3 wφ h0_mem]; simp [g3]
  have hdu0 : u.dt1 (Nat.le_of_succ_le hs) 0 = 0 := by
    rw [SpacetimeSobolev.ofTimeProfile_dt1_of_mem g3 hg3 wφ (Nat.le_of_succ_le hs) h0_mem,
      hg3_deriv 0]; simp
  have hae_φ : (Wkp.value s wφ : E3 → ℝ) =ᵐ[volume] (bump : E3 → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae φ
  have hae_lap : (Wkp.value s wLap : E3 → ℝ) =ᵐ[volume] Δ (φ : E3 → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae φLap
  have hae_cube : (Wkp.value s wCube : E3 → ℝ) =ᵐ[volume] fun x ↦ (bump x) ^ 3 := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_top_ae φCube
  have hsol : IsCubicWaveSolution (0 : Spacetime3 → ℝ) (fun _ ↦ 1) hs F.val u := by
    refine ⟨hu0, hdu0, fun t ht ↦ ?_⟩
    have ht_icc : t ∈ Set.Icc 0 (max 0 T) := by rw [hmax]; exact ⟨ht.1.le, ht.2.le⟩
    have hF_eval : Wkp.value s (F.val.evalTime t) =
        g1 t • Wkp.value s wφ - g3 t • Wkp.value s wLap + g9 t • Wkp.value s wCube := by
      change Wkp.value s ((F1 - F2 + F3).evalTime t) = _
      rw [SpacetimeSobolev.add_evalTime, SpacetimeSobolev.sub_evalTime,
        SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g1 hg1 wφ ht_icc,
        SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g3 hg3 wLap ht_icc,
        SpacetimeSobolev.ofTimeProfile_evalTime_of_mem g9 hg9 wCube ht_icc]
      simp only [← Wkp.valueL_apply, map_add, map_sub, map_smul]
    have hbox_ae := boxSlice_ofTimeProfile_testFunction_ae hs g3 hg3 φ ht_icc
    have hF_ae : (Wkp.value s (F.val.evalTime t) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ (6 * t) * bump x - t ^ 3 * Δ (φ : E3 → ℝ) x + t ^ 9 * (bump x) ^ 3 := by
      rw [hF_eval]
      have hadd := Lp.coeFn_add (g1 t • Wkp.value s wφ - g3 t • Wkp.value s wLap)
        (g9 t • Wkp.value s wCube)
      have hsub := Lp.coeFn_sub (g1 t • Wkp.value s wφ) (g3 t • Wkp.value s wLap)
      have hs1 := Lp.coeFn_smul (g1 t) (Wkp.value s wφ)
      have hs2 := Lp.coeFn_smul (g3 t) (Wkp.value s wLap)
      have hs3 := Lp.coeFn_smul (g9 t) (Wkp.value s wCube)
      simp only [Opens.coe_top, Measure.restrict_univ] at hadd hsub hs1 hs2 hs3
      filter_upwards [hadd, hsub, hs1, hs2, hs3, hae_φ, hae_lap, hae_cube] with x
        ha hb h1 h2 h3 h4 h5 h6
      rw [ha, Pi.add_apply, hb, Pi.sub_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply,
        Pi.smul_apply, h4, h5, h6, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    filter_upwards [hbox_ae, hF_ae] with x hbx hFx
    have hrep := continuousRep_ofTimeProfile_testFunction hs g3 hg3 φ ht_icc x
    change (u.boxSlice hs t : E3 → ℝ) x + 0 * u.continuousRep hs (mkSpacetime t x) +
        1 * (u.continuousRep hs (mkSpacetime t x)) ^ 3 = _
    rw [hbx, hFx, hrep, hg3_iter2 t]
    change (6 * t) * bump x - t ^ 3 * Δ (φ : E3 → ℝ) x + 0 * (t ^ 3 * bump x) +
        1 * (t ^ 3 * bump x) ^ 3 = _
    ring
  have ht_mid_icc : T / 2 ∈ Set.Icc 0 (max 0 T) := by rw [hmax]; exact ⟨by linarith, by linarith⟩
  have hpos_mid : 0 < u.continuousRep hs (mkSpacetime (T / 2) 0) := by
    rw [show u.continuousRep hs (mkSpacetime (T / 2) 0) = g3 (T / 2) * (φ : E3 → ℝ) 0 from
      continuousRep_ofTimeProfile_testFunction hs g3 hg3 φ ht_mid_icc 0]
    change 0 < (T / 2) ^ 3 * bump 0
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), mul_one]
    positivity
  have hu_ne : u ≠ 0 := fun hu_zero ↦ by
    rw [hu_zero, SpacetimeSobolev.zero_continuousRep] at hpos_mid
    exact lt_irrefl 0 hpos_mid
  have hF_ne : F ≠ 0 := by
    intro hF_zero
    have hF1_zero : (F : SpacetimeSobolev ⊤ s T) = 0 := congrArg Subtype.val hF_zero
    rw [hF1_zero] at hsol
    have ht_mid : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
    have hpde_mid := hsol.2.2 (T / 2) ht_mid
    let μtop := (volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)
    have hzero_top : (0 : Lp ℝ 2 μtop) =ᵐ[volume] 0 := by
      simpa only [μtop, Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_zero ℝ 2 μtop
    have hbox_mid := boxSlice_ofTimeProfile_testFunction_ae hs g3 hg3 φ ht_mid_icc
    have hae_ball : ∀ᵐ _x ∂(volume : Measure E3).restrict (Metric.ball 0 (ρ / 4)), False := by
      filter_upwards [ae_restrict_of_ae hpde_mid, ae_restrict_of_ae hbox_mid,
        ae_restrict_of_ae hzero_top, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x
        hpde hbx hz0 hxm
      have hbump1 : bump x = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hxm)
      have hev1 : (φ : E3 → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxm] with y hy
        exact bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have hlap0 : Δ (φ : E3 → ℝ) x = 0 :=
        (laplacian_congr_nhds hev1).eq_of_nhds.trans (congrFun laplacian_const x)
      have hrep := continuousRep_ofTimeProfile_testFunction hs g3 hg3 φ ht_mid_icc x
      rw [SpacetimeSobolev.zero_evalTime, ← Wkp.valueL_apply, map_zero, hz0, hbx, hrep,
        hg3_iter2 (T / 2)] at hpde
      change (6 * (T / 2)) * bump x - (T / 2) ^ 3 * Δ (φ : E3 → ℝ) x +
          0 * ((T / 2) ^ 3 * bump x) + 1 * ((T / 2) ^ 3 * bump x) ^ 3 = 0 at hpde
      rw [hbump1, hlap0] at hpde
      have hpos_lhs : 0 < 6 * (T / 2) + ((T / 2) ^ 3) ^ 3 := by positivity
      linarith
    rw [eventually_false_iff_eq_bot, MeasureTheory.ae_eq_bot,
      Measure.restrict_eq_zero] at hae_ball
    exact (Metric.measure_ball_pos volume (0 : E3) (by positivity)).ne' hae_ball
  exact ⟨F, u, hF_ne, hu_ne, hpos_mid, hsol⟩

end ManufacturedCubicWave

end TauCeti
