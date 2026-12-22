/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.FourierBessel.Completeness
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.Parseval
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Real-Order Fourier–Bessel and Dini–Bessel Hilbert Bases, Parseval Identities, and Witnesses

This module constructs explicit `ℕ`-indexed radial `HilbertBasis` expansions on `(0, 1)` for every
real order `ν ≥ 0` and every `[RCLike 𝕜]` scalar field (`ℝ` or `ℂ`), under both homogeneous
Dirichlet (Fourier–Bessel, `u(1) = 0`) and pure Neumann (Dini–Bessel, `u'(1) = 0`, including the
constant zero-eigenvalue mode at `ν = 0, k = 0`) boundary conditions, in both normalizations:

* the unweighted Liouville Hilbert space `Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))` (`dr`), via
  `Real.fourierBesselHilbertBasis` and `Real.diniBesselHilbertBasis`;
* the radially weighted Hilbert space `Lp 𝕜 2 Real.radialMeasure` (`r dr`), via
  `Real.fourierBesselWeightedHilbertBasis` and `Real.diniBesselWeightedHilbertBasis`;

intertwined by the `√r` Liouville multiplication isometry `Real.radialWeightL2Isometry` built via
`TauCeti.weightL2Isometry`.

We establish explicit integral coordinate formulas, norm-square Parseval identities, unconditional
`HasSum` modal expansions, exact `L²` expansions of the radial power `r ↦ r ^ ν` yielding both the
Euler–Rayleigh Bessel zero sum `∑_{k=0}^∞ 1 / j_{ν, k+1}^2 = 1 / (4 (ν + 1))` (`ν ≥ 0`) and the
Neumann critical-point Rayleigh sum `∑_{k=0}^∞ 1 / ((j'_{ν,k})^2 ((j'_{ν,k})^2 - ν^2)) =
1 / (4 ν^2 (ν + 1))` (`ν > 0`), the half-integer spherical witness `ν = 1 / 2` recovering the
classical Dirichlet sine Hilbert basis `r ↦ √2 sin((k + 1) π r)` and Basel sum, and the `ν = 0`
missing-zero-mode sharpness witness showing strict incompleteness when the zero-eigenvalue constant
Neumann mode is omitted.

## Main declarations

* `Real.radialMeasure`, `Real.radialMeasure_univ`, `Real.integral_radialMeasure`,
  `Real.radialWeightL2Isometry`: the radial measure `r dr` on `(0, 1)` and its `√r` Liouville
  isometry onto `L²((0, 1), dr; 𝕜)`.
* `Real.fourierBesselEnvelopeLp`, `Real.fourierBesselModeLp`, `Real.fourierBesselHilbertBasis`,
  `Real.fourierBesselWeightedHilbertBasis`, `Real.fourierBesselWeightedHilbertBasis_mapₗᵢ`,
  `Real.tsum_norm_sq_integral_fourierBesselMode_mul_radialMeasure`,
  `Real.hasSum_fourierBesselWeighted_expansion`: real-order Dirichlet Fourier–Bessel bases,
  Parseval identities, and expansions.
* `Real.diniBesselEnvelopeLp`, `Real.diniBesselModeLp`, `Real.diniBesselHilbertBasis`,
  `Real.diniBesselWeightedHilbertBasis`, `Real.diniBesselWeightedHilbertBasis_mapₗᵢ`,
  `Real.tsum_norm_sq_integral_diniBesselMode_mul_radialMeasure`,
  `Real.hasSum_diniBesselWeighted_expansion`: real-order pure-Neumann Dini–Bessel bases, Parseval
  identities, and expansions.
* `Real.radialRpowLp`, `Real.hasSum_fourierBessel_rpow`, `Real.hasSum_inv_sq_besselJOrderZero`,
  `Real.hasSum_diniBessel_rpow`, `Real.hasSum_inv_sq_mul_sub_sq_besselJDerivPosZero`:
  radial `r ^ ν` modal expansions and exact Dirichlet / Neumann Rayleigh zero-sums.
* `Real.fourierBesselNormSq_one_half`, `Real.fourierBesselEnvelope_one_half`,
  `Real.coeFn_fourierBesselHilbertBasis_one_half`, `Real.hasSum_inv_sq_nat_add_one_mul_pi`:
  half-integer `ν = 1 / 2` spherical witness recovering the Dirichlet sine basis and Basel sum.
* `Real.orthogonal_span_diniBesselModeLp_zero_succ_ne_bot`,
  `Real.orthogonal_span_diniBesselEnvelopeLp_zero_succ_ne_bot`: `ν = 0` missing-zero-mode
  sharpness witnesses.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal ComplexConjugate Real

namespace Real

/-! ### 1. Radial Measure `r dr` on `(0, 1)` and Liouville Weight-Change Isometry -/

/-- **Radial orthogonality measure `r dr` on `(0, 1)`**: Lebesgue measure on `Set.Ioo (0 : ℝ) 1`
weighted by the radial Jacobian `r ↦ ENNReal.ofReal r`. -/
def radialMeasure : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal r

/-- Defining equation for `Real.radialMeasure`. -/
theorem radialMeasure_def :
    radialMeasure = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal r :=
  rfl

private lemma ae_pos_restrict_Ioo : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < r :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ hr.1

/-- Total mass `radialMeasure Set.univ = 1 / 2` (`∫₀¹ r dr = 1 / 2`). -/
@[simp, grind =]
theorem radialMeasure_univ : radialMeasure univ = ENNReal.ofReal (1 / 2) := by
  rw [radialMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable id (volume.restrict (Ioo (0 : ℝ) 1)) :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (id x)) = ENNReal.ofReal (1 / 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_pos_restrict_Ioo.mono fun _ hr ↦ hr.le)]
  have heq : (∫ r in Ioo (0 : ℝ) 1, r) = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [show (∫ x, id x ∂volume.restrict (Ioo 0 1)) = ∫ r in Ioo (0 : ℝ) 1, r from rfl, heq]

/-- `Real.radialMeasure` is a finite measure on `ℝ` (total mass `1 / 2`). -/
instance radialMeasure.instIsFiniteMeasure : IsFiniteMeasure radialMeasure where
  measure_univ_lt_top := by rw [radialMeasure_univ]; exact ENNReal.ofReal_lt_top

/-- Integration against `Real.radialMeasure` equals integration on `(0, 1)` against `r • f r`. -/
theorem integral_radialMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ r, f r ∂radialMeasure) = ∫ r in Ioo (0 : ℝ) 1, r • f r := by
  rw [radialMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (f := fun r : ℝ ↦ ENNReal.ofReal r) measurable_id.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_restrict_Ioo] with r hr
  rw [ENNReal.toReal_ofReal hr.le]

/-- Interval-integral form `∫ r, f r ∂radialMeasure = ∫ r in 0..1, r • f r`. -/
theorem integral_radialMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ r, f r ∂radialMeasure) = ∫ r in (0 : ℝ)..1, r • f r := by
  rw [integral_radialMeasure, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- **Radial weight-change isometry**
`Lp 𝕜 2 radialMeasure ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume.restrict (Ioo 0 1))`: multiplication by `√r` converts
between the radial measure `r dr` and unweighted Lebesgue measure `dr` on `(0, 1)`. -/
def radialWeightL2Isometry (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 radialMeasure ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  TauCeti.weightL2Isometry 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) id
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ hr.1) measurable_id.aemeasurable

/-- Forward action of `Real.radialWeightL2Isometry`: multiplication by `√r`. -/
theorem coeFn_radialWeightL2Isometry (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 radialMeasure) :
    ⇑(radialWeightL2Isometry 𝕜 f) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ √r • (f : ℝ → 𝕜) r :=
  TauCeti.coeFn_weightL2Isometry 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) id
    ae_pos_restrict_Ioo measurable_id.aemeasurable f

/-- Inverse action of `Real.radialWeightL2Isometry`: multiplication by `(√r)⁻¹`. -/
theorem coeFn_radialWeightL2Isometry_symm (𝕜 : Type*) [RCLike 𝕜]
    (g : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⇑((radialWeightL2Isometry 𝕜).symm g) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ (√r)⁻¹ • (g : ℝ → 𝕜) r :=
  TauCeti.coeFn_weightL2Isometry_symm 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) id
    ae_pos_restrict_Ioo measurable_id.aemeasurable g

/-! ### 2. Generic Real-to-`RCLike` `L²` Lifting Helpers -/

private lemma memLp_algebraMap_of_continuous (𝕜 : Type*) [RCLike 𝕜] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc (0 : ℝ) 1) :
    MemLp (fun r ↦ (algebraMap ℝ 𝕜) (f r)) 2 μ := by
  have hcont : Continuous fun r ↦ (algebraMap ℝ 𝕜) (f r) :=
    (RCLike.ofRealCLM (K := 𝕜)).continuous.comp hf
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable M (hsupp.mono fun r hr ↦ hM r hr)

/-- Transfer completeness `(span ℝ (toLp ψ_k))ᗮ = ⊥` in `L²(μ; ℝ)` to `(span 𝕜 (toLp ψ_k))ᗮ = ⊥`
in `L²(μ; 𝕜)` for any `[RCLike 𝕜]` by testing real and imaginary parts `re ∘ g` and `im ∘ g`. -/
private lemma orthogonal_span_algebraMap_eq_bot_of_real (𝕜 : Type*) [RCLike 𝕜]
    {μ : Measure ℝ} {ψ : ℕ → ℝ → ℝ}
    (hmemR : ∀ k, MemLp (ψ k) 2 μ)
    (hmemK : ∀ k, MemLp (fun r ↦ (algebraMap ℝ 𝕜) (ψ k r)) 2 μ)
    (hreal : (Submodule.span ℝ (range fun k ↦ (hmemR k).toLp (ψ k)))ᗮ = ⊥) :
    (Submodule.span 𝕜 (range fun k ↦ (hmemK k).toLp _))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  have hg_mem : MemLp g 2 μ := Lp.memLp g
  have hre_mem : MemLp (fun r ↦ RCLike.re (g r)) 2 μ :=
    (RCLike.reCLM (K := 𝕜)).comp_memLp' hg_mem
  have him_mem : MemLp (fun r ↦ RCLike.im (g r)) 2 μ :=
    (RCLike.imCLM (K := 𝕜)).comp_memLp' hg_mem
  have hproj_orth : ∀ (L : 𝕜 →L[ℝ] ℝ) (hL_mem : MemLp (fun r ↦ L (g r)) 2 μ),
      hL_mem.toLp (fun r ↦ L (g r)) ∈
        (Submodule.span ℝ (range fun k ↦ (hmemR k).toLp (ψ k)))ᗮ := by
    intro L hL_mem
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]
    | mem _ hk =>
      rcases hk with ⟨k, rfl⟩
      have hgk := hg ((hmemK k).toLp _) (Submodule.subset_span ⟨k, rfl⟩)
      rw [MeasureTheory.L2.inner_def] at hgk ⊢
      have hint_K : Integrable (fun r ↦ inner 𝕜 (((hmemK k).toLp _) r) (g r)) μ :=
        L2.integrable_inner ((hmemK k).toLp _) g
      have hL0 : ∫ r, L (inner 𝕜 (((hmemK k).toLp _) r) (g r)) ∂μ = 0 := by
        rw [L.integral_comp_comm hint_K, hgk, map_zero]
      rw [← hL0]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hmemR k), MemLp.coeFn_toLp (hmemK k),
        MemLp.coeFn_toLp hL_mem] with r hrR hrK hrL
      rw [hrR, hrK, hrL]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
      have hsmul : (g r) * (ψ k r : 𝕜) = (ψ k r) • g r := by
        rw [Algebra.smul_def, RCLike.algebraMap_eq_ofReal, mul_comm]
      rw [hsmul, L.map_smul, smul_eq_mul, mul_comm]
  have hre_orth := hproj_orth (RCLike.reCLM (K := 𝕜)) hre_mem
  have him_orth := hproj_orth (RCLike.imCLM (K := 𝕜)) him_mem
  rw [hreal, Submodule.mem_bot] at hre_orth him_orth
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp hre_mem, hre_orth ▸ Lp.coeFn_zero ℝ 2 μ,
    MemLp.coeFn_toLp him_mem, him_orth ▸ Lp.coeFn_zero ℝ 2 μ,
    Lp.coeFn_zero 𝕜 2 μ] with r hre1 hre0 him1 him0 hz0
  rw [hz0, Pi.zero_apply]
  exact RCLike.ext (by simpa using hre1.symm.trans hre0) (by simpa using him1.symm.trans him0)

/-! ### 3. Real-Order Fourier–Bessel (Dirichlet) Hilbert Bases, Parseval, and Expansions -/

section FourierBesselBasis

/-- `L²((0, 1), dr; 𝕜)` membership of `Real.fourierBesselEnvelope ν k` for `ν ≥ 0`. -/
theorem memLp_fourierBesselEnvelope (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    MemLp (fun r ↦ (algebraMap ℝ 𝕜) (fourierBesselEnvelope ν k r)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_algebraMap_of_continuous 𝕜 (continuous_fourierBesselEnvelope hν k)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)

/-- `L²(radialMeasure; 𝕜)` membership of `Real.fourierBesselMode ν k` for `ν ≥ 0`. -/
theorem memLp_fourierBesselMode (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    MemLp (fun r ↦ (algebraMap ℝ 𝕜) (fourierBesselMode ν k r)) 2 radialMeasure :=
  memLp_algebraMap_of_continuous 𝕜 (continuous_fourierBesselMode hν k)
    ((ae_restrict_mem measurableSet_Ioo).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)

/-- The `k`-th Fourier–Bessel envelope `Real.fourierBesselEnvelope ν k` as a vector in
`Lp 𝕜 2 (volume.restrict (Ioo 0 1))`. -/
def fourierBesselEnvelopeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_fourierBesselEnvelope 𝕜 hν k).toLp _

/-- Almost-everywhere representative of `Real.fourierBesselEnvelopeLp`. -/
theorem coeFn_fourierBesselEnvelopeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ⇑(fourierBesselEnvelopeLp 𝕜 hν k) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ (algebraMap ℝ 𝕜) (fourierBesselEnvelope ν k r) :=
  MemLp.coeFn_toLp _

/-- The `k`-th normalized Fourier–Bessel mode `Real.fourierBesselMode ν k` as a vector in
`Lp 𝕜 2 radialMeasure`. -/
def fourierBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Lp 𝕜 2 radialMeasure :=
  (memLp_fourierBesselMode 𝕜 hν k).toLp _

/-- Almost-everywhere representative of `Real.fourierBesselModeLp`. -/
theorem coeFn_fourierBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ⇑(fourierBesselModeLp 𝕜 hν k) =ᵐ[radialMeasure]
      fun r ↦ (algebraMap ℝ 𝕜) (fourierBesselMode ν k r) :=
  MemLp.coeFn_toLp _

/-- `Real.radialWeightL2Isometry` carries `Real.fourierBesselModeLp` to
`Real.fourierBesselEnvelopeLp`. -/
@[simp, grind =]
theorem radialWeightL2Isometry_fourierBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (k : ℕ) :
    radialWeightL2Isometry 𝕜 (fourierBesselModeLp 𝕜 hν k) = fourierBesselEnvelopeLp 𝕜 hν k := by
  refine Lp.ext ?_
  have hac := absolutelyContinuous_withDensity_ofReal
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) measurable_id.aemeasurable ae_pos_restrict_Ioo
  filter_upwards [coeFn_radialWeightL2Isometry 𝕜 (fourierBesselModeLp 𝕜 hν k),
    (coeFn_fourierBesselModeLp 𝕜 hν k).filter_mono hac.ae_le,
    coeFn_fourierBesselEnvelopeLp 𝕜 hν k] with r hiso hmode henv
  rw [hiso, hmode, henv, Algebra.smul_def, ← map_mul, fourierBesselEnvelope_def, mul_comm]

/-- Kronecker-delta inner product of `Real.fourierBesselEnvelopeLp` in `L²((0, 1), dr; 𝕜)`. -/
theorem inner_fourierBesselEnvelopeLp {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    inner 𝕜 (fourierBesselEnvelopeLp 𝕜 hν j) (fourierBesselEnvelopeLp 𝕜 hν k) =
      if j = k then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae :
      (fun r ↦ inner 𝕜 (fourierBesselEnvelopeLp 𝕜 hν j r) (fourierBesselEnvelopeLp 𝕜 hν k r))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun r ↦ (algebraMap ℝ 𝕜) (fourierBesselEnvelope ν j r * fourierBesselEnvelope ν k r) := by
    filter_upwards [coeFn_fourierBesselEnvelopeLp 𝕜 hν j,
      coeFn_fourierBesselEnvelopeLp 𝕜 hν k] with r hj hk
    rw [hj, hk]
    simp [RCLike.inner_apply, RCLike.conj_ofReal, map_mul, mul_comm]
  rw [integral_congr_ae hae, RCLike.algebraMap_eq_ofReal, integral_ofReal,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_fourierBesselEnvelope_mul hν]
  split_ifs <;> simp

/-- Orthonormality of `Real.fourierBesselEnvelopeLp 𝕜 hν` in `L²((0, 1), dr; 𝕜)`. -/
theorem orthonormal_fourierBesselEnvelopeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    Orthonormal 𝕜 (fourierBesselEnvelopeLp 𝕜 hν) :=
  orthonormal_iff_ite.mpr (inner_fourierBesselEnvelopeLp hν)

/-- Orthonormality of `Real.fourierBesselModeLp 𝕜 hν` in `L²(radialMeasure; 𝕜)`. -/
theorem orthonormal_fourierBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    Orthonormal 𝕜 (fourierBesselModeLp 𝕜 hν) :=
  orthonormal_iff_ite.mpr fun j k ↦ by
    rw [← (radialWeightL2Isometry 𝕜).inner_map_map, radialWeightL2Isometry_fourierBesselModeLp,
      radialWeightL2Isometry_fourierBesselModeLp, inner_fourierBesselEnvelopeLp]

/-- Completeness `(span 𝕜 (fourierBesselEnvelopeLp 𝕜 hν))ᗮ = ⊥` in `L²((0, 1), dr; 𝕜)`. -/
theorem orthogonal_span_fourierBesselEnvelopeLp_eq_bot (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ}
    (hν : 0 ≤ ν) :
    (Submodule.span 𝕜 (range (fourierBesselEnvelopeLp 𝕜 hν)))ᗮ = ⊥ :=
  orthogonal_span_algebraMap_eq_bot_of_real 𝕜
    (fun k ↦ memLp_two_restrict_Ioo_of_continuous (continuous_fourierBesselEnvelope hν k))
    (memLp_fourierBesselEnvelope 𝕜 hν)
    (orthogonal_span_fourierBesselEnvelope_real hν)

/-- **Real-order Fourier–Bessel Liouville Hilbert basis** of `Lp 𝕜 2 (volume.restrict (Ioo 0 1))`
(`L²((0, 1), dr; 𝕜)`), valid for every real order `ν ≥ 0` and `[RCLike 𝕜]`. -/
def fourierBesselHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_fourierBesselEnvelopeLp 𝕜 hν)
    (orthogonal_span_fourierBesselEnvelopeLp_eq_bot 𝕜 hν)

/-- Anti-vacuity pin: the `k`-th vector of `Real.fourierBesselHilbertBasis` is
`Real.fourierBesselEnvelopeLp 𝕜 hν k`. -/
@[simp, grind =]
theorem coe_fourierBesselHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    ⇑(fourierBesselHilbertBasis 𝕜 hν) = fourierBesselEnvelopeLp 𝕜 hν :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Completeness `(span 𝕜 (fourierBesselModeLp 𝕜 hν))ᗮ = ⊥` in `L²(radialMeasure; 𝕜)`. -/
theorem orthogonal_span_fourierBesselModeLp_eq_bot (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    (Submodule.span 𝕜 (range (fourierBesselModeLp 𝕜 hν)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; rw [Submodule.mem_orthogonal] at hf
  have himg : radialWeightL2Isometry 𝕜 f ∈
      (Submodule.span 𝕜 (range (fourierBesselEnvelopeLp 𝕜 hν)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    | mem _ hk =>
      rcases hk with ⟨k, rfl⟩
      rw [← radialWeightL2Isometry_fourierBesselModeLp, LinearIsometryEquiv.inner_map_map]
      exact hf _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [orthogonal_span_fourierBesselEnvelopeLp_eq_bot, Submodule.mem_bot] at himg
  exact (radialWeightL2Isometry 𝕜).injective (himg.trans (map_zero _).symm)

/-- **Real-order radially weighted Fourier–Bessel Hilbert basis** of `Lp 𝕜 2 radialMeasure`
(`L²((0, 1), r dr; 𝕜)`), valid for every real order `ν ≥ 0` and `[RCLike 𝕜]`. -/
def fourierBesselWeightedHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 radialMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_fourierBesselModeLp 𝕜 hν)
    (orthogonal_span_fourierBesselModeLp_eq_bot 𝕜 hν)

/-- Anti-vacuity pin: the `k`-th vector of `Real.fourierBesselWeightedHilbertBasis` is
`Real.fourierBesselModeLp 𝕜 hν k`. -/
@[simp, grind =]
theorem coe_fourierBesselWeightedHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    ⇑(fourierBesselWeightedHilbertBasis 𝕜 hν) = fourierBesselModeLp 𝕜 hν :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Transporting `Real.fourierBesselWeightedHilbertBasis` across `Real.radialWeightL2Isometry` gives
`Real.fourierBesselHilbertBasis`. -/
@[simp, grind =]
theorem fourierBesselWeightedHilbertBasis_mapₗᵢ (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    (fourierBesselWeightedHilbertBasis 𝕜 hν).mapₗᵢ (radialWeightL2Isometry 𝕜) =
      fourierBesselHilbertBasis 𝕜 hν := by
  refine DFunLike.coe_injective ?_
  rw [HilbertBasis.coe_mapₗᵢ, coe_fourierBesselWeightedHilbertBasis, coe_fourierBesselHilbertBasis]
  exact funext (radialWeightL2Isometry_fourierBesselModeLp 𝕜 hν)

/-- Reverse transport: dividing `Real.fourierBesselHilbertBasis` by `√r` returns
`Real.fourierBesselWeightedHilbertBasis`. -/
@[simp, grind =]
theorem fourierBesselHilbertBasis_mapₗᵢ_symm (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    (fourierBesselHilbertBasis 𝕜 hν).mapₗᵢ (radialWeightL2Isometry 𝕜).symm =
      fourierBesselWeightedHilbertBasis 𝕜 hν := by
  rw [← fourierBesselWeightedHilbertBasis_mapₗᵢ, HilbertBasis.mapₗᵢ_symm]

/-- Explicit integral formula for the `k`-th coordinate in `Real.fourierBesselHilbertBasis`. -/
@[simp, grind =]
theorem fourierBesselHilbertBasis_repr_apply {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (g : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) (k : ℕ) :
    (fourierBesselHilbertBasis 𝕜 hν).repr g k =
      ∫ r in Ioo (0 : ℝ) 1, (algebraMap ℝ 𝕜) (fourierBesselEnvelope ν k r) * g r := by
  rw [(fourierBesselHilbertBasis 𝕜 hν).repr_apply_apply, coe_fourierBesselHilbertBasis,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((coeFn_fourierBesselEnvelopeLp 𝕜 hν k).mono fun r hr ↦ ?_)
  dsimp only at hr ⊢; rw [hr]
  simp [RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]

/-- Explicit radial integral formula for the `k`-th coordinate in
`Real.fourierBesselWeightedHilbertBasis`. -/
@[simp, grind =]
theorem fourierBesselWeightedHilbertBasis_repr_apply {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (f : Lp 𝕜 2 radialMeasure) (k : ℕ) :
    (fourierBesselWeightedHilbertBasis 𝕜 hν).repr f k =
      ∫ r : ℝ, (algebraMap ℝ 𝕜) (fourierBesselMode ν k r) * f r ∂radialMeasure := by
  rw [(fourierBesselWeightedHilbertBasis 𝕜 hν).repr_apply_apply,
    coe_fourierBesselWeightedHilbertBasis, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((coeFn_fourierBesselModeLp 𝕜 hν k).mono fun r hr ↦ ?_)
  dsimp only at hr ⊢; rw [hr]
  simp [RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]

/-- **Parseval's identity for `Real.fourierBesselHilbertBasis`** on `L²((0, 1), dr; 𝕜)`. -/
theorem tsum_norm_sq_integral_fourierBesselEnvelope_mul {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ}
    (hν : 0 ≤ ν) (g : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∑' k : ℕ,
        ‖∫ r in Ioo (0 : ℝ) 1, (algebraMap ℝ 𝕜) (fourierBesselEnvelope ν k r) * g r‖ ^ 2 =
      ‖g‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, fourierBesselHilbertBasis_repr_apply] using
    (fourierBesselHilbertBasis 𝕜 hν).tsum_norm_inner_sq g

/-- **Parseval's identity for `Real.fourierBesselWeightedHilbertBasis`** on
`L²((0, 1), r dr; 𝕜)`. -/
theorem tsum_norm_sq_integral_fourierBesselMode_mul_radialMeasure {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ}
    (hν : 0 ≤ ν) (f : Lp 𝕜 2 radialMeasure) :
    ∑' k : ℕ,
        ‖∫ r : ℝ, (algebraMap ℝ 𝕜) (fourierBesselMode ν k r) * f r ∂radialMeasure‖ ^ 2 =
      ‖f‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, fourierBesselWeightedHilbertBasis_repr_apply] using
    (fourierBesselWeightedHilbertBasis 𝕜 hν).tsum_norm_inner_sq f

/-- Square-summability of the weighted Fourier–Bessel integral coefficients. -/
theorem summable_norm_sq_integral_fourierBesselMode_mul_radialMeasure {𝕜 : Type*} [RCLike 𝕜]
    {ν : ℝ} (hν : 0 ≤ ν) (f : Lp 𝕜 2 radialMeasure) :
    Summable fun k : ℕ ↦
      ‖∫ r : ℝ, (algebraMap ℝ 𝕜) (fourierBesselMode ν k r) * f r ∂radialMeasure‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, fourierBesselWeightedHilbertBasis_repr_apply] using
    (fourierBesselWeightedHilbertBasis 𝕜 hν).summable_norm_inner_sq f

/-- **Unweighted `L²((0, 1), dr; 𝕜)` Fourier–Bessel modal expansion**. -/
theorem hasSum_fourierBessel_expansion {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (g : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    HasSum (fun k : ℕ ↦
      (∫ r in Ioo (0 : ℝ) 1, (algebraMap ℝ 𝕜) (fourierBesselEnvelope ν k r) * g r) •
        fourierBesselEnvelopeLp 𝕜 hν k) g := by
  simpa only [fourierBesselHilbertBasis_repr_apply, coe_fourierBesselHilbertBasis,
    Function.comp_apply] using (fourierBesselHilbertBasis 𝕜 hν).hasSum_repr g

/-- **Radially weighted `L²((0, 1), r dr; 𝕜)` Fourier–Bessel modal expansion**. -/
theorem hasSum_fourierBesselWeighted_expansion {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (f : Lp 𝕜 2 radialMeasure) :
    HasSum (fun k : ℕ ↦
      (∫ r : ℝ, (algebraMap ℝ 𝕜) (fourierBesselMode ν k r) * f r ∂radialMeasure) •
        fourierBesselModeLp 𝕜 hν k) f := by
  simpa only [fourierBesselWeightedHilbertBasis_repr_apply, coe_fourierBesselWeightedHilbertBasis,
    Function.comp_apply] using (fourierBesselWeightedHilbertBasis 𝕜 hν).hasSum_repr f

end FourierBesselBasis

/-! ### 4. Real-Order Dini–Bessel (Pure Neumann) Hilbert Bases, Parseval, and Expansions -/

section DiniBesselBasis

/-- `L²((0, 1), dr; 𝕜)` membership of `Real.diniBesselEnvelope ν k` for `ν ≥ 0`. -/
theorem memLp_diniBesselEnvelope (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    MemLp (fun r ↦ (algebraMap ℝ 𝕜) (diniBesselEnvelope ν k r)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_algebraMap_of_continuous 𝕜 (continuous_diniBesselEnvelope hν k)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)

/-- `L²(radialMeasure; 𝕜)` membership of `Real.diniBesselMode ν k` for `ν ≥ 0`. -/
theorem memLp_diniBesselMode (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    MemLp (fun r ↦ (algebraMap ℝ 𝕜) (diniBesselMode ν k r)) 2 radialMeasure :=
  memLp_algebraMap_of_continuous 𝕜 (continuous_diniBesselMode hν k)
    ((ae_restrict_mem measurableSet_Ioo).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)

/-- The `k`-th Dini–Bessel envelope `Real.diniBesselEnvelope ν k` as a vector in
`Lp 𝕜 2 (volume.restrict (Ioo 0 1))`. -/
def diniBesselEnvelopeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_diniBesselEnvelope 𝕜 hν k).toLp _

/-- Almost-everywhere representative of `Real.diniBesselEnvelopeLp`. -/
theorem coeFn_diniBesselEnvelopeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ⇑(diniBesselEnvelopeLp 𝕜 hν k) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ (algebraMap ℝ 𝕜) (diniBesselEnvelope ν k r) :=
  MemLp.coeFn_toLp _

/-- The `k`-th normalized Dini–Bessel mode `Real.diniBesselMode ν k` as a vector in
`Lp 𝕜 2 radialMeasure`. -/
def diniBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Lp 𝕜 2 radialMeasure :=
  (memLp_diniBesselMode 𝕜 hν k).toLp _

/-- Almost-everywhere representative of `Real.diniBesselModeLp`. -/
theorem coeFn_diniBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ⇑(diniBesselModeLp 𝕜 hν k) =ᵐ[radialMeasure]
      fun r ↦ (algebraMap ℝ 𝕜) (diniBesselMode ν k r) :=
  MemLp.coeFn_toLp _

/-- `Real.radialWeightL2Isometry` carries `Real.diniBesselModeLp` to `Real.diniBesselEnvelopeLp`. -/
@[simp, grind =]
theorem radialWeightL2Isometry_diniBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (k : ℕ) :
    radialWeightL2Isometry 𝕜 (diniBesselModeLp 𝕜 hν k) = diniBesselEnvelopeLp 𝕜 hν k := by
  refine Lp.ext ?_
  have hac := absolutelyContinuous_withDensity_ofReal
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) measurable_id.aemeasurable ae_pos_restrict_Ioo
  filter_upwards [coeFn_radialWeightL2Isometry 𝕜 (diniBesselModeLp 𝕜 hν k),
    (coeFn_diniBesselModeLp 𝕜 hν k).filter_mono hac.ae_le,
    coeFn_diniBesselEnvelopeLp 𝕜 hν k] with r hiso hmode henv
  rw [hiso, hmode, henv, Algebra.smul_def, ← map_mul, diniBesselEnvelope_def, mul_comm]

/-- Kronecker-delta inner product of `Real.diniBesselEnvelopeLp` in `L²((0, 1), dr; 𝕜)`. -/
theorem inner_diniBesselEnvelopeLp {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    inner 𝕜 (diniBesselEnvelopeLp 𝕜 hν j) (diniBesselEnvelopeLp 𝕜 hν k) =
      if j = k then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun r ↦ inner 𝕜 (diniBesselEnvelopeLp 𝕜 hν j r) (diniBesselEnvelopeLp 𝕜 hν k r))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ (algebraMap ℝ 𝕜) (diniBesselEnvelope ν j r * diniBesselEnvelope ν k r) := by
    filter_upwards [coeFn_diniBesselEnvelopeLp 𝕜 hν j,
      coeFn_diniBesselEnvelopeLp 𝕜 hν k] with r hj hk
    rw [hj, hk]
    simp [RCLike.inner_apply, RCLike.conj_ofReal, map_mul, mul_comm]
  rw [integral_congr_ae hae, RCLike.algebraMap_eq_ofReal, integral_ofReal,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_diniBesselEnvelope_mul hν]
  split_ifs <;> simp

/-- Orthonormality of `Real.diniBesselEnvelopeLp 𝕜 hν` in `L²((0, 1), dr; 𝕜)`. -/
theorem orthonormal_diniBesselEnvelopeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    Orthonormal 𝕜 (diniBesselEnvelopeLp 𝕜 hν) :=
  orthonormal_iff_ite.mpr (inner_diniBesselEnvelopeLp hν)

/-- Orthonormality of `Real.diniBesselModeLp 𝕜 hν` in `L²(radialMeasure; 𝕜)`. -/
theorem orthonormal_diniBesselModeLp (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    Orthonormal 𝕜 (diniBesselModeLp 𝕜 hν) :=
  orthonormal_iff_ite.mpr fun j k ↦ by
    rw [← (radialWeightL2Isometry 𝕜).inner_map_map, radialWeightL2Isometry_diniBesselModeLp,
      radialWeightL2Isometry_diniBesselModeLp, inner_diniBesselEnvelopeLp]

/-- Completeness `(span 𝕜 (diniBesselEnvelopeLp 𝕜 hν))ᗮ = ⊥` in `L²((0, 1), dr; 𝕜)`. -/
theorem orthogonal_span_diniBesselEnvelopeLp_eq_bot (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    (Submodule.span 𝕜 (range (diniBesselEnvelopeLp 𝕜 hν)))ᗮ = ⊥ :=
  orthogonal_span_algebraMap_eq_bot_of_real 𝕜
    (fun k ↦ memLp_two_restrict_Ioo_of_continuous (continuous_diniBesselEnvelope hν k))
    (memLp_diniBesselEnvelope 𝕜 hν) (orthogonal_span_diniBesselEnvelope_real hν)

/-- **Real-order Dini–Bessel Liouville Hilbert basis** of `Lp 𝕜 2 (volume.restrict (Ioo 0 1))`
(`L²((0, 1), dr; 𝕜)`), valid for every real order `ν ≥ 0` and `[RCLike 𝕜]`. -/
def diniBesselHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_diniBesselEnvelopeLp 𝕜 hν)
    (orthogonal_span_diniBesselEnvelopeLp_eq_bot 𝕜 hν)

/-- Anti-vacuity pin: the `k`-th vector of `Real.diniBesselHilbertBasis` is
`Real.diniBesselEnvelopeLp 𝕜 hν k`. -/
@[simp, grind =]
theorem coe_diniBesselHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    ⇑(diniBesselHilbertBasis 𝕜 hν) = diniBesselEnvelopeLp 𝕜 hν :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Completeness `(span 𝕜 (diniBesselModeLp 𝕜 hν))ᗮ = ⊥` in `L²(radialMeasure; 𝕜)`. -/
theorem orthogonal_span_diniBesselModeLp_eq_bot (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    (Submodule.span 𝕜 (range (diniBesselModeLp 𝕜 hν)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; rw [Submodule.mem_orthogonal] at hf
  have himg : radialWeightL2Isometry 𝕜 f ∈
      (Submodule.span 𝕜 (range (diniBesselEnvelopeLp 𝕜 hν)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    | mem _ hk =>
      rcases hk with ⟨k, rfl⟩
      rw [← radialWeightL2Isometry_diniBesselModeLp, LinearIsometryEquiv.inner_map_map]
      exact hf _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [orthogonal_span_diniBesselEnvelopeLp_eq_bot, Submodule.mem_bot] at himg
  exact (radialWeightL2Isometry 𝕜).injective (himg.trans (map_zero _).symm)

/-- **Real-order radially weighted Dini–Bessel Hilbert basis** of `Lp 𝕜 2 radialMeasure`
(`L²((0, 1), r dr; 𝕜)`), valid for every real order `ν ≥ 0` and `[RCLike 𝕜]`. -/
def diniBesselWeightedHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 radialMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_diniBesselModeLp 𝕜 hν)
    (orthogonal_span_diniBesselModeLp_eq_bot 𝕜 hν)

/-- Anti-vacuity pin: the `k`-th vector of `Real.diniBesselWeightedHilbertBasis` is
`Real.diniBesselModeLp 𝕜 hν k`. -/
@[simp, grind =]
theorem coe_diniBesselWeightedHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    ⇑(diniBesselWeightedHilbertBasis 𝕜 hν) = diniBesselModeLp 𝕜 hν :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Transporting `Real.diniBesselWeightedHilbertBasis` across `Real.radialWeightL2Isometry` gives
`Real.diniBesselHilbertBasis`. -/
@[simp, grind =]
theorem diniBesselWeightedHilbertBasis_mapₗᵢ (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    (diniBesselWeightedHilbertBasis 𝕜 hν).mapₗᵢ (radialWeightL2Isometry 𝕜) =
      diniBesselHilbertBasis 𝕜 hν := by
  refine DFunLike.coe_injective ?_
  rw [HilbertBasis.coe_mapₗᵢ, coe_diniBesselWeightedHilbertBasis, coe_diniBesselHilbertBasis]
  exact funext (radialWeightL2Isometry_diniBesselModeLp 𝕜 hν)

/-- Reverse transport: dividing `Real.diniBesselHilbertBasis` by `√r` returns
`Real.diniBesselWeightedHilbertBasis`. -/
@[simp, grind =]
theorem diniBesselHilbertBasis_mapₗᵢ_symm (𝕜 : Type*) [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν) :
    (diniBesselHilbertBasis 𝕜 hν).mapₗᵢ (radialWeightL2Isometry 𝕜).symm =
      diniBesselWeightedHilbertBasis 𝕜 hν := by
  rw [← diniBesselWeightedHilbertBasis_mapₗᵢ, HilbertBasis.mapₗᵢ_symm]

/-- Explicit integral formula for the `k`-th coordinate in `Real.diniBesselHilbertBasis`. -/
@[simp, grind =]
theorem diniBesselHilbertBasis_repr_apply {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (g : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) (k : ℕ) :
    (diniBesselHilbertBasis 𝕜 hν).repr g k =
      ∫ r in Ioo (0 : ℝ) 1, (algebraMap ℝ 𝕜) (diniBesselEnvelope ν k r) * g r := by
  rw [(diniBesselHilbertBasis 𝕜 hν).repr_apply_apply, coe_diniBesselHilbertBasis,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((coeFn_diniBesselEnvelopeLp 𝕜 hν k).mono fun r hr ↦ ?_)
  dsimp only at hr ⊢; rw [hr]
  simp [RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]

/-- Explicit radial integral formula for the `k`-th coordinate in
`Real.diniBesselWeightedHilbertBasis`. -/
@[simp, grind =]
theorem diniBesselWeightedHilbertBasis_repr_apply {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (f : Lp 𝕜 2 radialMeasure) (k : ℕ) :
    (diniBesselWeightedHilbertBasis 𝕜 hν).repr f k =
      ∫ r : ℝ, (algebraMap ℝ 𝕜) (diniBesselMode ν k r) * f r ∂radialMeasure := by
  rw [(diniBesselWeightedHilbertBasis 𝕜 hν).repr_apply_apply,
    coe_diniBesselWeightedHilbertBasis, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((coeFn_diniBesselModeLp 𝕜 hν k).mono fun r hr ↦ ?_)
  dsimp only at hr ⊢; rw [hr]
  simp [RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]

/-- **Parseval's identity for `Real.diniBesselHilbertBasis`** on `L²((0, 1), dr; 𝕜)`. -/
theorem tsum_norm_sq_integral_diniBesselEnvelope_mul {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ}
    (hν : 0 ≤ ν) (g : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∑' k : ℕ,
        ‖∫ r in Ioo (0 : ℝ) 1, (algebraMap ℝ 𝕜) (diniBesselEnvelope ν k r) * g r‖ ^ 2 =
      ‖g‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, diniBesselHilbertBasis_repr_apply] using
    (diniBesselHilbertBasis 𝕜 hν).tsum_norm_inner_sq g

/-- **Parseval's identity for `Real.diniBesselWeightedHilbertBasis`** on `L²((0, 1), r dr; 𝕜)`. -/
theorem tsum_norm_sq_integral_diniBesselMode_mul_radialMeasure {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ}
    (hν : 0 ≤ ν) (f : Lp 𝕜 2 radialMeasure) :
    ∑' k : ℕ,
        ‖∫ r : ℝ, (algebraMap ℝ 𝕜) (diniBesselMode ν k r) * f r ∂radialMeasure‖ ^ 2 =
      ‖f‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, diniBesselWeightedHilbertBasis_repr_apply] using
    (diniBesselWeightedHilbertBasis 𝕜 hν).tsum_norm_inner_sq f

/-- Square-summability of the weighted Dini–Bessel integral coefficients. -/
theorem summable_norm_sq_integral_diniBesselMode_mul_radialMeasure {𝕜 : Type*} [RCLike 𝕜]
    {ν : ℝ} (hν : 0 ≤ ν) (f : Lp 𝕜 2 radialMeasure) :
    Summable fun k : ℕ ↦
      ‖∫ r : ℝ, (algebraMap ℝ 𝕜) (diniBesselMode ν k r) * f r ∂radialMeasure‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, diniBesselWeightedHilbertBasis_repr_apply] using
    (diniBesselWeightedHilbertBasis 𝕜 hν).summable_norm_inner_sq f

/-- **Unweighted `L²((0, 1), dr; 𝕜)` Dini–Bessel modal expansion**. -/
theorem hasSum_diniBessel_expansion {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (g : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    HasSum (fun k : ℕ ↦
      (∫ r in Ioo (0 : ℝ) 1, (algebraMap ℝ 𝕜) (diniBesselEnvelope ν k r) * g r) •
        diniBesselEnvelopeLp 𝕜 hν k) g := by
  simpa only [diniBesselHilbertBasis_repr_apply, coe_diniBesselHilbertBasis,
    Function.comp_apply] using (diniBesselHilbertBasis 𝕜 hν).hasSum_repr g

/-- **Radially weighted `L²((0, 1), r dr; 𝕜)` Dini–Bessel modal expansion**. -/
theorem hasSum_diniBesselWeighted_expansion {𝕜 : Type*} [RCLike 𝕜] {ν : ℝ} (hν : 0 ≤ ν)
    (f : Lp 𝕜 2 radialMeasure) :
    HasSum (fun k : ℕ ↦
      (∫ r : ℝ, (algebraMap ℝ 𝕜) (diniBesselMode ν k r) * f r ∂radialMeasure) •
        diniBesselModeLp 𝕜 hν k) f := by
  simpa only [diniBesselWeightedHilbertBasis_repr_apply, coe_diniBesselWeightedHilbertBasis,
    Function.comp_apply] using (diniBesselWeightedHilbertBasis 𝕜 hν).hasSum_repr f

end DiniBesselBasis

/-! ### 5. Radial Power Expansions `r ^ ν` and Exact Dirichlet / Neumann Rayleigh Zero-Sums -/

section RayleighSums

/-- Exact moment integral `∫₀¹ r ^ (ν + 1) * J_ν(a r) dr = J_{ν + 1}(a) / a` for `ν ≥ 0, a > 0`. -/
theorem integral_zero_one_rpow_add_one_mul_besselJ_mul {ν a : ℝ} (hν : 0 ≤ ν) (ha : 0 < a) :
    (∫ r in (0 : ℝ)..1, r ^ (ν + 1) * besselJ ν (a * r)) = besselJ (ν + 1) a / a := by
  rw [integral_rpow_add_one_mul_besselJ hν ha zero_le_one, one_rpow, mul_one]; ring

/-- `L²(radialMeasure; ℝ)` membership of the radial power `r ↦ r ^ ν` for `ν ≥ 0`. -/
theorem memLp_radialRpow {ν : ℝ} (hν : 0 ≤ ν) :
    MemLp (fun r : ℝ ↦ r ^ ν) 2 radialMeasure :=
  memLp_algebraMap_of_continuous ℝ (continuous_id.rpow_const fun _ ↦ Or.inr hν)
    ((ae_restrict_mem measurableSet_Ioo).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)

/-- The radial power `r ↦ r ^ ν` (`ν ≥ 0`) as a vector in `Lp ℝ 2 radialMeasure`. -/
def radialRpowLp {ν : ℝ} (hν : 0 ≤ ν) : Lp ℝ 2 radialMeasure :=
  (memLp_radialRpow hν).toLp (fun r : ℝ ↦ r ^ ν)

/-- Almost-everywhere representative of `Real.radialRpowLp`. -/
theorem coeFn_radialRpowLp {ν : ℝ} (hν : 0 ≤ ν) :
    ⇑(radialRpowLp hν) =ᵐ[radialMeasure] fun r : ℝ ↦ r ^ ν :=
  MemLp.coeFn_toLp _

/-- Squared norm `‖radialRpowLp hν‖ ^ 2 = 1 / (2 * (ν + 1))` in `L²((0, 1), r dr; ℝ)`. -/
theorem norm_sq_radialRpowLp {ν : ℝ} (hν : 0 ≤ ν) :
    ‖radialRpowLp hν‖ ^ 2 = 1 / (2 * (ν + 1)) := by
  rw [← real_inner_self_eq_norm_sq (radialRpowLp hν), MeasureTheory.L2.inner_def]
  have hae : (fun r ↦ inner ℝ (radialRpowLp hν r) (radialRpowLp hν r)) =ᵐ[radialMeasure]
      fun r ↦ (r ^ ν) ^ 2 :=
    (coeFn_radialRpowLp hν).mono fun r hr ↦ by
      dsimp only at hr ⊢; rw [hr, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae, integral_radialMeasure_eq_intervalIntegral]
  have hcongr : (∫ r in (0 : ℝ)..1, r • (r ^ ν) ^ 2) = ∫ r in (0 : ℝ)..1, r ^ (2 * ν + 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [smul_eq_mul, sq, mul_comm r, ← rpow_add hr.1, ← rpow_add_one hr.1.ne']; congr 1; ring
  rw [hcongr]
  let F : ℝ → ℝ := fun r ↦ r ^ (2 * ν + 2) / (2 * (ν + 1))
  have hF_cont : Continuous F :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).div_const _
  have hF_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (r ^ (2 * ν + 1)) r := fun r hr ↦ by
    refine ((hasDerivAt_rpow_const (x := r) (p := 2 * ν + 2)
      (Or.inl hr.1.ne')).div_const (2 * (ν + 1))).congr_deriv ?_
    rw [show 2 * ν + 2 - 1 = 2 * ν + 1 by ring]
    field_simp [(by positivity : (2 * (ν + 1) : ℝ) ≠ 0)]
  have hg_cont : Continuous fun r : ℝ ↦ r ^ (2 * ν + 1) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont.continuousOn
    hF_deriv (hg_cont.intervalIntegrable 0 1)]
  simp [F, zero_rpow (by positivity : 2 * ν + 2 ≠ 0)]

/-- Exact Fourier–Bessel coordinate of `r ↦ r ^ ν` (`ν ≥ 0`). -/
theorem fourierBesselWeightedHilbertBasis_repr_radialRpowLp {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    (fourierBesselWeightedHilbertBasis ℝ hν).repr (radialRpowLp hν) k =
      besselJ (ν + 1) (besselJOrderZero ν (k + 1)) /
        (besselJOrderZero ν (k + 1) * √(fourierBesselNormSq ν k)) := by
  rw [fourierBesselWeightedHilbertBasis_repr_apply]
  have hae : (fun r ↦ (algebraMap ℝ ℝ) (fourierBesselMode ν k r) * radialRpowLp hν r)
      =ᵐ[radialMeasure] fun r ↦ fourierBesselMode ν k r * r ^ ν :=
    (coeFn_radialRpowLp hν).mono fun r hr ↦ by
      dsimp only at hr ⊢; rw [hr, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq]
  rw [integral_congr_ae hae, integral_radialMeasure_eq_intervalIntegral]
  set a := besselJOrderZero ν (k + 1)
  have ha_pos : 0 < a := besselJOrderZero_pos (by linarith) (Nat.succ_pos k)
  have hcongr : (∫ r in (0 : ℝ)..1, r • (fourierBesselMode ν k r * r ^ ν)) =
      (√(fourierBesselNormSq ν k))⁻¹ * ∫ r in (0 : ℝ)..1, r ^ (ν + 1) * besselJ ν (a * r) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [smul_eq_mul, fourierBesselMode_def,
      show r * (besselJ ν (a * r) / √(fourierBesselNormSq ν k) * r ^ ν) =
        (√(fourierBesselNormSq ν k))⁻¹ * ((r ^ ν * r) * besselJ ν (a * r)) by ring,
      rpow_add_one hr.1.ne']
  rw [hcongr, integral_zero_one_rpow_add_one_mul_besselJ_mul hν ha_pos]; ring

/-- **Real-order Fourier–Bessel `L²` expansion of `r ↦ r ^ ν`** (`ν ≥ 0`). -/
theorem hasSum_fourierBessel_rpow {ν : ℝ} (hν : 0 ≤ ν) :
    HasSum (fun k : ℕ ↦
      (besselJ (ν + 1) (besselJOrderZero ν (k + 1)) /
        (besselJOrderZero ν (k + 1) * √(fourierBesselNormSq ν k))) •
        fourierBesselModeLp ℝ hν k) (radialRpowLp hν) := by
  simpa only [← fourierBesselWeightedHilbertBasis_repr_radialRpowLp hν,
    coe_fourierBesselWeightedHilbertBasis, Function.comp_apply] using
    (fourierBesselWeightedHilbertBasis ℝ hν).hasSum_repr (radialRpowLp hν)

/-- **Euler–Rayleigh Bessel zero sum** for every real order `ν ≥ 0`:
`∑_{k = 0}^∞ 1 / j_{ν, k + 1}^2 = 1 / (4 (ν + 1))`. -/
theorem hasSum_inv_sq_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) :
    HasSum (fun k : ℕ ↦ 1 / (besselJOrderZero ν (k + 1)) ^ 2) (1 / (4 * (ν + 1))) := by
  have hp := (fourierBesselWeightedHilbertBasis ℝ hν).hasSum_norm_inner_sq (radialRpowLp hν)
  rw [norm_sq_radialRpowLp hν] at hp
  have hterm : (fun k : ℕ ↦
      ‖inner ℝ (fourierBesselWeightedHilbertBasis ℝ hν k) (radialRpowLp hν)‖ ^ 2) =
      fun k : ℕ ↦ 2 * (1 / (besselJOrderZero ν (k + 1)) ^ 2) := by
    ext k
    rw [← (fourierBesselWeightedHilbertBasis ℝ hν).repr_apply_apply,
      fourierBesselWeightedHilbertBasis_repr_radialRpowLp hν, Real.norm_eq_abs, sq_abs, div_pow,
      mul_pow, sq_sqrt (fourierBesselNormSq_pos (by linarith) k).le, fourierBesselNormSq_def]
    have hJ_ne := besselJ_add_one_besselJOrderZero_ne_zero (by linarith : -1 < ν) k
    have ha_ne := (besselJOrderZero_pos (by linarith : -1 < ν) (Nat.succ_pos k)).ne'
    field_simp [hJ_ne, ha_ne]
  rw [hterm] at hp
  have hp' := hp.mul_left (2 : ℝ)⁻¹
  rw [show (2 : ℝ)⁻¹ * (1 / (2 * (ν + 1))) = 1 / (4 * (ν + 1)) by
    field_simp [(by positivity : ν + 1 ≠ 0)]; ring] at hp'
  exact hp'.congr_fun fun _ ↦ by ring

/-- Exact Dini–Bessel coordinate of `r ↦ r ^ ν` for every positive real order `ν > 0`. -/
theorem diniBesselWeightedHilbertBasis_repr_radialRpowLp {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (diniBesselWeightedHilbertBasis ℝ hν.le).repr (radialRpowLp hν.le) k =
      ν * besselJ ν (besselJDerivPosZero ν k) /
        ((besselJDerivPosZero ν k) ^ 2 * √(diniBesselNormSq ν k)) := by
  rw [diniBesselWeightedHilbertBasis_repr_apply]
  have hae : (fun r ↦ (algebraMap ℝ ℝ) (diniBesselMode ν k r) * radialRpowLp hν.le r)
      =ᵐ[radialMeasure] fun r ↦ diniBesselMode ν k r * r ^ ν :=
    (coeFn_radialRpowLp hν.le).mono fun r hr ↦ by
      dsimp only at hr ⊢; rw [hr, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq]
  rw [integral_congr_ae hae, integral_radialMeasure_eq_intervalIntegral]
  set a := besselJDerivPosZero ν k
  have ha_pos : 0 < a := besselJDerivPosZero_pos hν.le k
  have hk_root : diniBesselOrderRoot ν k = a := diniBesselOrderRoot_of_pos hν k
  have hcongr : (∫ r in (0 : ℝ)..1, r • (diniBesselMode ν k r * r ^ ν)) =
      (√(diniBesselNormSq ν k))⁻¹ * ∫ r in (0 : ℝ)..1, r ^ (ν + 1) * besselJ ν (a * r) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [smul_eq_mul, diniBesselMode_def, hk_root,
      show r * (besselJ ν (a * r) / √(diniBesselNormSq ν k) * r ^ ν) =
        (√(diniBesselNormSq ν k))⁻¹ * ((r ^ ν * r) * besselJ ν (a * r)) by ring,
      rpow_add_one hr.1.ne']
  have hJ1a : besselJ (ν + 1) a = ν / a * besselJ ν a := by
    have hd := deriv_besselJ ν ha_pos
    rw [deriv_besselJ_besselJDerivPosZero hν.le k] at hd; linarith
  rw [hcongr, integral_zero_one_rpow_add_one_mul_besselJ_mul hν.le ha_pos, hJ1a]
  field_simp [ha_pos.ne']

/-- **Real-order Dini–Bessel `L²` expansion of `r ↦ r ^ ν`** (`ν > 0`). -/
theorem hasSum_diniBessel_rpow {ν : ℝ} (hν : 0 < ν) :
    HasSum (fun k : ℕ ↦
      (ν * besselJ ν (besselJDerivPosZero ν k) /
        ((besselJDerivPosZero ν k) ^ 2 * √(diniBesselNormSq ν k))) •
        diniBesselModeLp ℝ hν.le k) (radialRpowLp hν.le) := by
  simpa only [← diniBesselWeightedHilbertBasis_repr_radialRpowLp hν,
    coe_diniBesselWeightedHilbertBasis, Function.comp_apply] using
    (diniBesselWeightedHilbertBasis ℝ hν.le).hasSum_repr (radialRpowLp hν.le)

/-- **Neumann critical-point Rayleigh sum** for every positive real order `ν > 0`:
`∑_{k = 0}^∞ 1 / ((j'_{ν, k})^2 * ((j'_{ν, k})^2 - ν^2)) = 1 / (4 * ν^2 * (ν + 1))`. -/
theorem hasSum_inv_sq_mul_sub_sq_besselJDerivPosZero {ν : ℝ} (hν : 0 < ν) :
    HasSum (fun k : ℕ ↦
      1 / ((besselJDerivPosZero ν k) ^ 2 * ((besselJDerivPosZero ν k) ^ 2 - ν ^ 2)))
      (1 / (4 * ν ^ 2 * (ν + 1))) := by
  have hp := (diniBesselWeightedHilbertBasis ℝ hν.le).hasSum_norm_inner_sq (radialRpowLp hν.le)
  rw [norm_sq_radialRpowLp hν.le] at hp
  have hterm : (fun k : ℕ ↦
      ‖inner ℝ (diniBesselWeightedHilbertBasis ℝ hν.le k) (radialRpowLp hν.le)‖ ^ 2) =
      fun k : ℕ ↦ 2 * ν ^ 2 *
        (1 / ((besselJDerivPosZero ν k) ^ 2 * ((besselJDerivPosZero ν k) ^ 2 - ν ^ 2))) := by
    ext k
    set a := besselJDerivPosZero ν k
    have ha_pos : 0 < a := besselJDerivPosZero_pos hν.le k
    have ha_gt : ν < a := lt_besselJDerivPosZero hν.le k
    have hsub_pos : 0 < a ^ 2 - ν ^ 2 := by nlinarith
    have hnorm_pos : 0 < diniBesselNormSq ν k := diniBesselNormSq_pos hν.le k
    have hnorm_eq : diniBesselNormSq ν k = (a ^ 2 - ν ^ 2) / (2 * a ^ 2) * (besselJ ν a) ^ 2 := by
      rw [diniBesselNormSq_of_pos hν k, show besselJDerivPosZero ν k = a from rfl]
      field_simp [ha_pos.ne']
    have hJa_ne : besselJ ν a ≠ 0 := by
      intro hz; rw [hnorm_eq, hz] at hnorm_pos; norm_num at hnorm_pos
    rw [← (diniBesselWeightedHilbertBasis ℝ hν.le).repr_apply_apply,
      diniBesselWeightedHilbertBasis_repr_radialRpowLp hν k,
      show besselJDerivPosZero ν k = a from rfl, Real.norm_eq_abs, sq_abs, div_pow,
      mul_pow (a ^ 2), sq_sqrt hnorm_pos.le, hnorm_eq]
    field_simp [ha_pos.ne', hsub_pos.ne', hJa_ne]
  rw [hterm] at hp
  have hp' := hp.mul_left (2 * ν ^ 2)⁻¹
  rw [show (2 * ν ^ 2)⁻¹ * (1 / (2 * (ν + 1))) = 1 / (4 * ν ^ 2 * (ν + 1)) by
    field_simp [hν.ne', (by positivity : ν + 1 ≠ 0)]; ring] at hp'
  exact hp'.congr_fun fun _ ↦ by field_simp [hν.ne']

end RayleighSums

/-! ### 6. Concrete Half-Integer (`ν = 1 / 2`) and Missing-Zero-Mode (`ν = 0`) Witnesses -/

section ConcreteWitnesses

/-- At half-integer spherical order `ν = 1 / 2`, the `k`-th Fourier–Bessel norm-square constant is
`fourierBesselNormSq (1 / 2) k = 1 / ((k + 1) * π^2)`. -/
@[grind =]
theorem fourierBesselNormSq_one_half (k : ℕ) :
    fourierBesselNormSq (1 / 2) k = 1 / (((k + 1 : ℕ) : ℝ) * π ^ 2) := by
  rw [fourierBesselNormSq_eq_deriv_sq (by norm_num : (-1 : ℝ) < 1 / 2) k,
    besselJOrderZero_one_half]
  set a : ℝ := ((k + 1 : ℕ) : ℝ) * π
  have ha_pos : 0 < a := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) pi_pos
  let f : ℝ → ℝ := fun x ↦ √(2 / (π * x))
  have hf_diff : DifferentiableAt ℝ f a := by
    dsimp only [f]
    exact DifferentiableAt.sqrt
      ((differentiableAt_const 2).fun_div (differentiableAt_id.const_mul π)
        (mul_pos pi_pos ha_pos).ne')
      (div_pos zero_lt_two (mul_pos pi_pos ha_pos)).ne'
  have hev : besselJ (1 / 2) =ᶠ[𝓝 a] fun x ↦ f x * sin x := by
    filter_upwards [eventually_gt_nhds ha_pos] with x hx using besselJ_one_half hx
  have hd : HasDerivAt (besselJ (1 / 2)) (deriv f a * sin a + f a * cos a) a :=
    (hf_diff.hasDerivAt.fun_mul (hasDerivAt_sin a)).congr_of_eventuallyEq hev
  have hsin : sin a = 0 := sin_nat_mul_pi (k + 1)
  have hcos_sq : (cos a) ^ 2 = 1 := by
    rw [show a = ((k + 1 : ℕ) : ℝ) * π from rfl, cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hd.deriv, hsin, mul_zero, zero_add, mul_pow, hcos_sq, mul_one]
  dsimp only [f, a]
  rw [sq_sqrt (by positivity)]
  field_simp [pi_pos.ne', (Nat.cast_pos.mpr (Nat.succ_pos k)).ne']

/-- **Half-integer spherical Fourier–Bessel witness (`ν = 1 / 2`)**: for every `r ≥ 0`,
`fourierBesselEnvelope (1 / 2) k r = √2 * sin ((k + 1) * π * r)`. -/
theorem fourierBesselEnvelope_one_half (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    fourierBesselEnvelope (1 / 2) k r = √2 * sin (((k + 1 : ℕ) : ℝ) * π * r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [fourierBesselEnvelope_def]
  · rw [fourierBesselEnvelope_def, fourierBesselMode_def, besselJOrderZero_one_half,
      fourierBesselNormSq_one_half]
    set m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hmr_pos : 0 < m * π * r := mul_pos (mul_pos hm_pos pi_pos) hr_pos
    rw [besselJ_one_half hmr_pos]
    have hrad1 : √(2 / (π * (m * π * r))) * √r = √2 / (π * √m) := by
      have h1 : √(2 / (π * (m * π * r))) * √r = √(2 / (π * (m * π * r)) * r) :=
        (sqrt_mul (by positivity) r).symm
      have h2 : 2 / (π * (m * π * r)) * r = 2 / (m * π ^ 2) := by
        field_simp [pi_pos.ne', hm_pos.ne', hr_pos.ne']
      have h3 : √(m * π ^ 2) = √m * π := by
        rw [sqrt_mul hm_pos.le, sqrt_sq pi_pos.le]
      rw [h1, h2, sqrt_div zero_le_two, h3, mul_comm π]
    have hrad2 : √(1 / (m * π ^ 2)) = (π * √m)⁻¹ := by
      rw [one_div, sqrt_inv, sqrt_mul hm_pos.le, sqrt_sq pi_pos.le, mul_comm]
    rw [hrad2]
    calc √(2 / (π * (m * π * r))) * sin (m * π * r) / (π * √m)⁻¹ * √r
        = (√(2 / (π * (m * π * r))) * √r) / (π * √m)⁻¹ * sin (m * π * r) := by ring
      _ = √2 * sin (m * π * r) := by
          rw [hrad1]; field_simp [pi_pos.ne', (sqrt_pos.mpr hm_pos).ne']

/-- Specializing `Real.fourierBesselHilbertBasis` to half-integer order `ν = 1 / 2` recovers the
classical **Dirichlet sine `HilbertBasis`** `r ↦ √2 * sin ((k + 1) * π * r)` on
`L²((0, 1), dr; 𝕜)`. -/
theorem coeFn_fourierBesselHilbertBasis_one_half (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    ⇑(fourierBesselHilbertBasis 𝕜 (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ (algebraMap ℝ 𝕜) (√2 * sin (((k + 1 : ℕ) : ℝ) * π * r)) := by
  rw [coe_fourierBesselHilbertBasis]
  filter_upwards [coeFn_fourierBesselEnvelopeLp 𝕜 (by norm_num : (0 : ℝ) ≤ 1 / 2) k,
    ae_restrict_mem measurableSet_Ioo] with r hr hrm
  rw [hr, fourierBesselEnvelope_one_half k hrm.1.le]

/-- Specializing `Real.hasSum_inv_sq_besselJOrderZero` to `ν = 1 / 2` yields Euler's Basel sum in
scaled form `∑_{k = 0}^∞ 1 / ((k + 1) * π)^2 = 1 / 6`. -/
theorem hasSum_inv_sq_nat_add_one_mul_pi :
    HasSum (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) * π) ^ 2) (1 / 6) := by
  have h := hasSum_inv_sq_besselJOrderZero (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [show (1 : ℝ) / (4 * (1 / 2 + 1)) = 1 / 6 by norm_num] at h
  exact h.congr_fun fun k ↦ by rw [besselJOrderZero_one_half]

/-- **Sharpness of the `ν = 0` zero-eigenvalue Neumann mode (weighted `L²`)**: omitting the `k = 0`
constant mode leaves a nontrivial orthogonal complement in `Lp 𝕜 2 radialMeasure`. -/
theorem orthogonal_span_diniBesselModeLp_zero_succ_ne_bot (𝕜 : Type*) [RCLike 𝕜] :
    (Submodule.span 𝕜
      (range fun k : ℕ ↦ diniBesselModeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0) (k + 1)))ᗮ ≠ ⊥ := by
  intro hbot
  have horth := orthonormal_diniBesselModeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0)
  have hmem : diniBesselModeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0) 0 ∈
      (Submodule.span 𝕜 (range fun k : ℕ ↦ diniBesselModeLp 𝕜 le_rfl (k + 1)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    | mem _ hk => rcases hk with ⟨k, rfl⟩; exact horth.2 (Nat.succ_ne_zero k)
  rw [hbot, Submodule.mem_bot] at hmem
  have hnorm : ‖diniBesselModeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0) 0‖ = 1 := horth.1 0
  rw [hmem, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- **Sharpness of the `ν = 0` zero-eigenvalue Neumann mode (unweighted `L²`)**: omitting the
`k = 0` envelope `r ↦ √2 * √r` leaves a nontrivial orthogonal complement in
`Lp 𝕜 2 (volume.restrict (Ioo 0 1))`. -/
theorem orthogonal_span_diniBesselEnvelopeLp_zero_succ_ne_bot (𝕜 : Type*) [RCLike 𝕜] :
    (Submodule.span 𝕜
      (range fun k : ℕ ↦ diniBesselEnvelopeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0) (k + 1)))ᗮ ≠ ⊥ := by
  intro hbot
  have horth := orthonormal_diniBesselEnvelopeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0)
  have hmem : diniBesselEnvelopeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0) 0 ∈
      (Submodule.span 𝕜 (range fun k : ℕ ↦ diniBesselEnvelopeLp 𝕜 le_rfl (k + 1)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    | mem _ hk => rcases hk with ⟨k, rfl⟩; exact horth.2 (Nat.succ_ne_zero k)
  rw [hbot, Submodule.mem_bot] at hmem
  have hnorm : ‖diniBesselEnvelopeLp 𝕜 (le_rfl : (0 : ℝ) ≤ 0) 0‖ = 1 := horth.1 0
  rw [hmem, norm_zero] at hnorm; exact zero_ne_one hnorm

end ConcreteWitnesses

end Real

end
