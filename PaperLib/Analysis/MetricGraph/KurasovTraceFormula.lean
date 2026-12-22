module

public import PaperLib.Analysis.MetricGraph.KirchhoffSpectrum
public import PaperLib.Analysis.MetricGraph.PeriodicSpectra
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.PoissonSummation

import PaperLib.Analysis.MetricGraph.OrbitHarmonicSeries
import PaperLib.Analysis.MetricGraph.SecularDeterminant
import PaperLib.Analysis.MetricGraph.SecularMultiplicity
import PaperLib.Analysis.MetricGraph.SecularPartialFractions
import PaperLib.Analysis.MetricGraph.SecularRealOrder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Kurasov--Nowaczyk Trace Formula for Compact Rayless Metric Graphs

This module develops the length-cutoff Kurasov--Nowaczyk trace functional on Schwartz test
functions `ψ : 𝓢(ℝ, ℂ)` over compact rayless metric multigraphs `G : MetricGraph V BEdge Empty`,
its dual wave-Fourier pairing on `φ : 𝓢(ℝ, ℂ)`, the unconditional proof of the Kurasov--Nowaczyk
trace formula `MetricGraph.kurasov_nowaczyk_trace_formula` (via upper half-plane boundary Poisson
convergence of `G.logSecular` and the grouped periodic-orbit harmonic expansion), its wave-side
corollaries, and four canonical base-case and sharpness theorems — all proved under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`):
1. Unconditional convergence on the canonical segment graph `segmentGraph L hL` (`L > 0`).
2. Unconditional convergence on the canonical cycle graph `cycleGraph L hL` (`L > 0`).
3. Sharpness of `G.IsConnected` via the disconnected benchmark graph `disjointTwoSegments`.
4. Sharpness of standard Kirchhoff vertex conditions (`D = ∅`) via the mixed boundary condition
   (`D = {false}`) on `segmentGraph 1 zero_lt_one`.

## Main declarations

- `MetricGraph.traceFormulaCutoff`, `MetricGraph.traceFormulaCutoff_def`,
  `MetricGraph.traceFormulaCutoff_apply`, `MetricGraph.traceFormulaCutoff_of_lt_minOrbitLength`
- `MetricGraph.schwartzWaveFourier`, `MetricGraph.schwartzWaveFourier_apply`,
  `MetricGraph.schwartzWaveFourier_zero`, `MetricGraph.traceFormulaCutoff_schwartzWaveFourier`
- `MetricGraph.kurasov_nowaczyk_trace_formula`,
  `MetricGraph.tendsto_orbitSum_kirchhoffSpectralDist`,
  `MetricGraph.kirchhoffSpectralDist_schwartzWaveFourier_of_support_subset`
- `MetricGraph.tendsto_traceFormulaCutoff_segmentGraph`,
  `MetricGraph.tendsto_traceFormulaCutoff_cycleGraph`,
  `MetricGraph.exists_not_tendsto_traceFormulaCutoff_disjointTwoSegments`,
  `MetricGraph.exists_mixed_segmentGraph_spectral_ne_eulerChar`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

/-! ### 1. Length-cutoff trace functional and wave-Fourier Schwartz operator -/

section CutoffAndWaveFourier

variable {V BEdge : Type*} [Fintype V] [Fintype BEdge]

/-- Length-cutoff Kurasov--Nowaczyk periodic-orbit trace functional on a compact rayless metric
multigraph `G : MetricGraph V BEdge Empty`:
$$\chi(\mathcal{G})\,\psi(0) + \frac{\mathcal{L}}{\pi}\int_{\mathbb{R}} \psi(k)\,dk +
\frac{1}{\pi}\sum_{\ell(p)\le R} \ell(\mathrm{prim}(p))\,S_V(p)
\int_{\mathbb{R}} \cos(k\,\ell(p))\,\psi(k)\,dk.$$ -/
@[expose] noncomputable def traceFormulaCutoff (G : MetricGraph V BEdge Empty) (R : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) : ℂ :=
  (G.eulerChar : ℂ) * ψ 0 +
    ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
    ((1 / Real.pi : ℝ) : ℂ) *
      ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
        ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k

/-- Definitional unfolding of `MetricGraph.traceFormulaCutoff`. -/
theorem traceFormulaCutoff_def (G : MetricGraph V BEdge Empty) (R : ℝ) :
    G.traceFormulaCutoff R = fun ψ : 𝓢(ℝ, ℂ) ↦
      (G.eulerChar : ℂ) * ψ 0 +
        ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
        ((1 / Real.pi : ℝ) : ℂ) *
          ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
            ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
              ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k := by rfl

/-- Pointwise evaluation formula for `MetricGraph.traceFormulaCutoff`. -/
@[simp, grind =]
theorem traceFormulaCutoff_apply (G : MetricGraph V BEdge Empty) (R : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    G.traceFormulaCutoff R ψ =
      (G.eulerChar : ℂ) * ψ 0 +
        ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
        ((1 / Real.pi : ℝ) : ℂ) *
          ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
            ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
              ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k := by rfl

/-- Below the minimal periodic-orbit length `R < G.minOrbitLength`, the cutoff orbit sum is
empty and `G.traceFormulaCutoff R ψ` reduces to the Weyl--Euler zero-length contribution. -/
theorem traceFormulaCutoff_of_lt_minOrbitLength (G : MetricGraph V BEdge Empty) {R : ℝ}
    (hR : R < G.minOrbitLength) (ψ : 𝓢(ℝ, ℂ)) :
    G.traceFormulaCutoff R ψ =
      (G.eulerChar : ℂ) * ψ 0 +
        ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) := by
  have hempty : IsEmpty { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
    ⟨fun p ↦ not_lt_of_ge ((G.minOrbitLength_le p.val).trans p.property) hR⟩
  rw [traceFormulaCutoff_apply, tsum_empty, mul_zero, add_zero]

private noncomputable def waveFourierRescaleEquiv : ℝ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun k ↦ -(k / (2 * Real.pi))
      invFun := fun y ↦ -(2 * Real.pi * y)
      map_add' := fun x y ↦ by ring
      map_smul' := fun c x ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      left_inv := fun k ↦ by field_simp [Real.pi_ne_zero]
      right_inv := fun y ↦ by field_simp [Real.pi_ne_zero] }

/-- Continuous `ℂ`-linear wave-to-frequency Schwartz transform sending `φ : 𝓢(ℝ, ℂ)` to
$k \mapsto \int_{\mathbb{R}} e^{i k \ell}\,\varphi(\ell)\,d\ell$. -/
noncomputable def schwartzWaveFourier : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ waveFourierRescaleEquiv).comp
    (SchwartzMap.fourierTransformCLM ℂ)

/-- Pointwise integral formula for `MetricGraph.schwartzWaveFourier`:
`(schwartzWaveFourier φ) k = ∫ ℓ : ℝ, Complex.exp (Complex.I * k * ℓ) * φ ℓ`. -/
theorem schwartzWaveFourier_apply (φ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    schwartzWaveFourier φ k =
      ∫ ℓ : ℝ, Complex.exp (Complex.I * (k : ℂ) * (ℓ : ℂ)) * φ ℓ := by
  change (SchwartzMap.fourierTransformCLM ℂ φ) (-(k / (2 * Real.pi))) = _
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-- At `k = 0`, `schwartzWaveFourier φ 0 = ∫ ℓ : ℝ, φ ℓ`. -/
@[simp]
theorem schwartzWaveFourier_zero (φ : 𝓢(ℝ, ℂ)) :
    schwartzWaveFourier φ 0 = ∫ ℓ : ℝ, φ ℓ := by
  rw [schwartzWaveFourier_apply]
  simp

private lemma fourierInv_fourier_schwartz_eq (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ ξ : ℝ, Complex.exp (2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I) *
      (𝓕 (φ : ℝ → ℂ)) ξ = φ x := by
  have hinv := φ.continuous.fourierInv_fourier_eq φ.integrable
    ((SchwartzMap.fourierTransformCLM ℂ φ).integrable)
  have hpt : 𝓕⁻ (𝓕 (φ : ℝ → ℂ)) x = φ x := congrFun hinv x
  rw [Real.fourierInv_eq'] at hpt
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)) hpt
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

private lemma integral_schwartzWaveFourier_eq (φ : 𝓢(ℝ, ℂ)) :
    ∫ k : ℝ, schwartzWaveFourier φ k = (2 * Real.pi : ℂ) * φ 0 := by
  have hcoe : (fun k : ℝ ↦ schwartzWaveFourier φ k) =
      fun k : ℝ ↦ (𝓕 (φ : ℝ → ℂ)) ((-(2 * Real.pi)⁻¹) * k) := funext fun k ↦ by
    change (SchwartzMap.fourierTransformCLM ℂ φ) (-(k / (2 * Real.pi))) = _
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
      show -(k / (2 * Real.pi)) = -(2 * Real.pi)⁻¹ * k by ring]
  rw [hcoe, Measure.integral_comp_mul_left (𝓕 (φ : ℝ → ℂ)) (-(2 * Real.pi)⁻¹)]
  simp only [inv_neg, abs_neg, abs_of_pos Real.two_pi_pos, inv_inv, Complex.real_smul]
  have h0 : ∫ ξ : ℝ, (𝓕 (φ : ℝ → ℂ)) ξ = φ 0 := by
    simpa using fourierInv_fourier_schwartz_eq φ 0
  rw [h0]; push_cast; rfl

private lemma integral_cos_mul_schwartzWaveFourier_eq (φ : 𝓢(ℝ, ℂ)) (L : ℝ) :
    ((1 / Real.pi : ℝ) : ℂ) * ∫ k : ℝ, (Real.cos (k * L) : ℂ) * schwartzWaveFourier φ k =
      φ (-L) + φ L := by
  have hF_int : Integrable (fun ξ : ℝ ↦ (𝓕 (φ : ℝ → ℂ)) ξ) :=
    (SchwartzMap.fourierTransformCLM ℂ φ).integrable
  have hcoe : ∫ k : ℝ, (Real.cos (k * L) : ℂ) * schwartzWaveFourier φ k =
      ∫ k : ℝ, (fun ξ : ℝ ↦ (Real.cos (2 * Real.pi * ξ * L) : ℂ) * (𝓕 (φ : ℝ → ℂ)) ξ)
        (-(2 * Real.pi)⁻¹ * k) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    have harg : 2 * Real.pi * (-(2 * Real.pi)⁻¹ * k) * L = -(k * L) := by
      field_simp [Real.pi_ne_zero]
    have hfk : schwartzWaveFourier φ k = (𝓕 (φ : ℝ → ℂ)) (-(2 * Real.pi)⁻¹ * k) := by
      change (SchwartzMap.fourierTransformCLM ℂ φ) (-(k / (2 * Real.pi))) = _
      rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
        show -(k / (2 * Real.pi)) = -(2 * Real.pi)⁻¹ * k by ring]
    change (Real.cos (k * L) : ℂ) * schwartzWaveFourier φ k =
      (Real.cos (2 * Real.pi * (-(2 * Real.pi)⁻¹ * k) * L) : ℂ) *
        (𝓕 (φ : ℝ → ℂ)) (-(2 * Real.pi)⁻¹ * k)
    rw [harg, Real.cos_neg, hfk]
  have hcomp := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ (Real.cos (2 * Real.pi * ξ * L) : ℂ) * (𝓕 (φ : ℝ → ℂ)) ξ) (-(2 * Real.pi)⁻¹)
  rw [hcoe, hcomp]
  simp only [inv_neg, abs_neg, abs_of_pos Real.two_pi_pos, inv_inv, Complex.real_smul]
  have hsplit : (fun ξ : ℝ ↦ (2 : ℂ) * ((Real.cos (2 * Real.pi * ξ * L) : ℂ) *
        (𝓕 (φ : ℝ → ℂ)) ξ)) =
      fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * (ξ : ℂ) * ((-L : ℝ) : ℂ) * Complex.I) * (𝓕 (φ : ℝ → ℂ)) ξ +
        Complex.exp (2 * Real.pi * (ξ : ℂ) * (L : ℂ) * Complex.I) * (𝓕 (φ : ℝ → ℂ)) ξ := by
    ext ξ
    have h2 := Complex.two_cos (2 * Real.pi * (ξ : ℂ) * (L : ℂ))
    have hcosR : (Real.cos (2 * Real.pi * ξ * L) : ℂ) =
        Complex.cos (2 * Real.pi * (ξ : ℂ) * (L : ℂ)) := by
      rw [Complex.ofReal_cos]; push_cast; rfl
    have hneg : Complex.exp (-(2 * Real.pi * (ξ : ℂ) * (L : ℂ)) * Complex.I) =
        Complex.exp (2 * Real.pi * (ξ : ℂ) * ((-L : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hcosR]
    calc (2 : ℂ) * (Complex.cos (2 * Real.pi * (ξ : ℂ) * (L : ℂ)) * (𝓕 (φ : ℝ → ℂ)) ξ)
        = (2 * Complex.cos (2 * Real.pi * (ξ : ℂ) * (L : ℂ))) * (𝓕 (φ : ℝ → ℂ)) ξ := by ring
      _ = (Complex.exp (2 * Real.pi * (ξ : ℂ) * (L : ℂ) * Complex.I) +
            Complex.exp (-(2 * Real.pi * (ξ : ℂ) * (L : ℂ)) * Complex.I)) *
            (𝓕 (φ : ℝ → ℂ)) ξ := by rw [← h2]
      _ = Complex.exp (2 * Real.pi * (ξ : ℂ) * ((-L : ℝ) : ℂ) * Complex.I) *
            (𝓕 (φ : ℝ → ℂ)) ξ +
          Complex.exp (2 * Real.pi * (ξ : ℂ) * (L : ℂ) * Complex.I) * (𝓕 (φ : ℝ → ℂ)) ξ := by
        rw [hneg]; ring
  have hint_exp (a : ℝ) : Integrable (fun ξ : ℝ ↦
      Complex.exp (2 * Real.pi * (ξ : ℂ) * (a : ℂ) * Complex.I) * (𝓕 (φ : ℝ → ℂ)) ξ) := by
    refine hF_int.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ‖Complex.exp (2 * Real.pi * (ξ : ℂ) * (a : ℂ) * Complex.I)‖ ≤ 1
    rw [show 2 * Real.pi * (ξ : ℂ) * (a : ℂ) * Complex.I =
      ((2 * Real.pi * ξ * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hmul : ((1 / Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 2 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  rw [← mul_assoc]
  rw [show ((1 / Real.pi : ℝ) : ℂ) * (2 * Real.pi : ℝ) = (2 : ℂ) from hmul]
  rw [← integral_const_mul]
  simp_rw [hsplit]
  rw [integral_add (hint_exp (-L)) (hint_exp L), fourierInv_fourier_schwartz_eq φ (-L),
    fourierInv_fourier_schwartz_eq φ L]

/-- **Duality between `traceFormulaCutoff` and `schwartzWaveFourier`** (proved under standard
Lean axioms via Schwartz Fourier inversion): for every finite rayless graph `G`, cutoff `R`, and
Schwartz wave-side test function `φ : 𝓢(ℝ, ℂ)`,
`G.traceFormulaCutoff R (schwartzWaveFourier φ)` equals
$\chi(\mathcal{G}) \int_\mathbb{R} \varphi + 2\mathcal{L}\,\varphi(0) +
\sum_{\ell(p)\le R} \ell(\mathrm{prim}(p)) S_V(p) (\varphi(-\ell(p)) + \varphi(\ell(p)))$. -/
theorem traceFormulaCutoff_schwartzWaveFourier (G : MetricGraph V BEdge Empty) (R : ℝ)
    (φ : 𝓢(ℝ, ℂ)) :
    G.traceFormulaCutoff R (schwartzWaveFourier φ) =
      (G.eulerChar : ℂ) * (∫ ℓ : ℝ, φ ℓ) +
        ((2 * G.totalLen : ℝ) : ℂ) * φ 0 +
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
          ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
            (φ (-G.orbitLength p.val) + φ (G.orbitLength p.val)) := by
  have hfin : Finite { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
    G.finite_periodicOrbit_length_le R
  let _ : Fintype { p : G.PeriodicOrbit // G.orbitLength p ≤ R } := Fintype.ofFinite _
  rw [traceFormulaCutoff_apply, schwartzWaveFourier_zero, integral_schwartzWaveFourier_eq]
  have hlen : ((G.totalLen / Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * φ 0) =
      ((2 * G.totalLen : ℝ) : ℂ) * φ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have horb : ((1 / Real.pi : ℝ) : ℂ) *
      ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
        ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * schwartzWaveFourier φ k =
      ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
        ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
          (φ (-G.orbitLength p.val) + φ (G.orbitLength p.val)) := by
    simp_rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_assoc, mul_comm ((1 / Real.pi : ℝ) : ℂ), mul_assoc,
      integral_cos_mul_schwartzWaveFourier_eq]
  rw [hlen, horb]

end CutoffAndWaveFourier

/-! ### 2. Kurasov--Nowaczyk Trace Formula and Wave-Side Corollaries -/

section TraceFormula

variable {V BEdge : Type*} [Fintype V] [Fintype BEdge]

/-- **Kurasov--Nowaczyk Quantum-Graph Trace Formula**: for any connected compact rayless metric
multigraph `G : MetricGraph V BEdge Empty` (`[Nonempty BEdge]`) with standard Kirchhoff vertex
conditions and any Schwartz test function `ψ : 𝓢(ℝ, ℂ)`, the length-cutoff periodic-orbit
trace functional converges as `R → +∞` to the Kirchhoff spectral distribution
`G.kirchhoffSpectralDist ψ`.

Reference: P. Kurasov and M. Nowaczyk, *"Inverse spectral problem for quantum graphs"*,
J. Phys. A: Math. Gen. 38(22) (2005), 4901--4915, Theorem 1; Corrigendum,
J. Phys. A: Math. Gen. 39(4) (2006), 993; see also G. Berkolaiko and P. Kuchment,
*Introduction to Quantum Graphs*, AMS Mathematical Surveys and Monographs Vol. 186 (2013),
Theorem 3.7.4. -/
theorem kurasov_nowaczyk_trace_formula
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦ G.traceFormulaCutoff R ψ) atTop (𝓝 (G.kirchhoffSpectralDist ψ)) := by
  classical
  have heq_int :
      (fun ε : ℝ ↦ ((1 / Real.pi : ℝ) : ℂ) *
        ∫ k : ℝ, ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ) * ψ k) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ((1 / Real.pi : ℝ) : ℂ) *
        ∫ k : ℝ, ((((G.totalLen : ℂ) + ∑' α : BEdge → ℕ, (G.orbitMultWeight α : ℂ) *
          Complex.exp (Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) *
            G.orbitMultLen α)).re : ℝ) : ℂ) * ψ k := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hz : 0 < ((k : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hε]
    rw [G.logSecular_eq_totalLen_add_tsum_orbitMult hG hz]
  have hA :
      Tendsto
        (fun ε : ℝ ↦ ((1 / Real.pi : ℝ) : ℂ) *
          ∫ k : ℝ, ((G.logSecular ((k : ℂ) + (ε : ℂ) * Complex.I)).re : ℂ) * ψ k)
        (𝓝[>] 0)
        (𝓝 (((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
          ((1 / Real.pi : ℝ) : ℂ) *
            ∑' α : BEdge → ℕ,
              (G.orbitMultWeight α : ℂ) *
                ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)) :=
    (tendsto_integral_real_orbitExpSeries hG ψ).congr' heq_int.symm
  have hB := tendsto_integral_real_logSecular_poisson hG ψ
  have hAB :
      ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
        ((1 / Real.pi : ℝ) : ℂ) *
          ∑' α : BEdge → ℕ,
            (G.orbitMultWeight α : ℂ) *
              ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k =
      (analyticOrderNatAt G.secularDet 0 : ℂ) * ψ 0 +
        ∑' r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 },
          (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℂ) * (ψ r.val + ψ (-r.val)) :=
    tendsto_nhds_unique hA hB
  let Zpos := { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 }
  let eigIdx : ℕ → Zpos := fun m ↦
    ⟨G.kirchhoffEigenfreq (m + 1),
      (G.kirchhoffEigenfreq_pos_iff hG (m + 1)).mpr (Nat.succ_pos m),
      G.secularDet_kirchhoffEigenfreq_eq_zero hG m⟩
  let specTerm : ℕ → ℂ := fun m ↦
    ψ (G.kirchhoffEigenfreq (m + 1)) + ψ (-G.kirchhoffEigenfreq (m + 1))
  have hspec_sum : Summable specTerm :=
    G.summable_kirchhoffSpectralTerm_succ_of_isConnected hG ψ
  have hfib : (∑' r : Zpos, ∑' m : eigIdx ⁻¹' {r}, specTerm m.val) = ∑' m : ℕ, specTerm m :=
    (HasSum.tsum_fiberwise hspec_sum.hasSum eigIdx).tsum_eq
  have hfib_term (r : Zpos) :
      (∑' m : eigIdx ⁻¹' {r}, specTerm m.val) =
        (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℂ) * (ψ r.val + ψ (-r.val)) := by
    have hset : eigIdx ⁻¹' {r} = { m : ℕ | G.kirchhoffEigenfreq (m + 1) = r.val } := by
      ext m
      exact Subtype.ext_iff
    have hfin_set : { m : ℕ | G.kirchhoffEigenfreq (m + 1) = r.val }.Finite := by
      refine Set.Finite.of_finite_image ?_ Nat.succ_injective.injOn
      refine (G.finite_setOf_schrodingerEigval_eq (r.val ^ 2)).subset fun j hj ↦ ?_
      obtain ⟨m, hm, rfl⟩ := hj
      simp only [Set.mem_ofPred_eq, ← G.kirchhoffEigval_def, ← G.sq_kirchhoffEigenfreq]
      rw [hm]
    have hfin : Finite (eigIdx ⁻¹' {r}) := by
      rw [hset]
      exact hfin_set
    let _ : Fintype (eigIdx ⁻¹' {r}) := Fintype.ofFinite _
    have hcard : Fintype.card (eigIdx ⁻¹' {r}) = analyticOrderNatAt G.secularDet (r.val : ℂ) := by
      rw [← Nat.card_eq_fintype_card, hset]
      change { m : ℕ | G.kirchhoffEigenfreq (m + 1) = r.val }.ncard = _
      rw [G.analyticOrderNatAt_secularDet_eq_ncard_eigenfreq hG r.property.1.ne', abs_of_pos
          r.property.1]
    rw [tsum_fintype]
    have hconst : ∑ m : eigIdx ⁻¹' {r}, specTerm m.val =
        ∑ _ : eigIdx ⁻¹' {r}, (ψ r.val + ψ (-r.val)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_eq : G.kirchhoffEigenfreq (m.val + 1) = r.val := by
        simpa [eigIdx] using congrArg Subtype.val m.property
      dsimp [specTerm]
      rw [hm_eq]
    rw [hconst, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hsum_zeros :
      (∑' r : Zpos,
        (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℂ) * (ψ r.val + ψ (-r.val))) =
      ∑' m : ℕ, (ψ (G.kirchhoffEigenfreq (m + 1)) + ψ (-G.kirchhoffEigenfreq (m + 1))) := by
    calc (∑' r : Zpos,
          (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℂ) * (ψ r.val + ψ (-r.val)))
        = ∑' r : Zpos, ∑' m : eigIdx ⁻¹' {r}, specTerm m.val :=
          tsum_congr fun r ↦ (hfib_term r).symm
      _ = ∑' m : ℕ, specTerm m := hfib
  have hord0 : (G.eulerChar : ℂ) + (analyticOrderNatAt G.secularDet 0 : ℂ) = 2 := by
    have hz : ((analyticOrderNatAt G.secularDet 0 : ℕ) : ℤ) = 2 - G.eulerChar :=
      intCast_analyticOrderNatAt_secularDet_zero hG
    have hzC : ((analyticOrderNatAt G.secularDet 0 : ℕ) : ℂ) = 2 - (G.eulerChar : ℂ) := by
      exact_mod_cast hz
    linear_combination hzC
  have htarget :
      (G.eulerChar : ℂ) * ψ 0 +
        ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
        ((1 / Real.pi : ℝ) : ℂ) *
          ∑' α : BEdge → ℕ,
            (G.orbitMultWeight α : ℂ) *
              ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k =
      G.kirchhoffSpectralDist ψ := by
    calc (G.eulerChar : ℂ) * ψ 0 +
          ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
          ((1 / Real.pi : ℝ) : ℂ) *
            ∑' α : BEdge → ℕ,
              (G.orbitMultWeight α : ℂ) *
                ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k
        = (G.eulerChar : ℂ) * ψ 0 +
            (((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
              ((1 / Real.pi : ℝ) : ℂ) *
                ∑' α : BEdge → ℕ,
                  (G.orbitMultWeight α : ℂ) *
                    ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k) := by ring
      _ = (G.eulerChar : ℂ) * ψ 0 +
            ((analyticOrderNatAt G.secularDet 0 : ℂ) * ψ 0 +
              ∑' r : Zpos,
                (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℂ) * (ψ r.val + ψ (-r.val))) := by
          rw [hAB]
      _ = ((G.eulerChar : ℂ) + (analyticOrderNatAt G.secularDet 0 : ℂ)) * ψ 0 +
            ∑' m : ℕ, (ψ (G.kirchhoffEigenfreq (m + 1)) + ψ (-G.kirchhoffEigenfreq (m + 1))) := by
          rw [hsum_zeros]; ring
      _ = 2 * ψ 0 +
            ∑' m : ℕ, (ψ (G.kirchhoffEigenfreq (m + 1)) + ψ (-G.kirchhoffEigenfreq (m + 1))) := by
          rw [hord0]
      _ = G.kirchhoffSpectralDist ψ :=
          (G.kirchhoffSpectralDist_apply_of_isConnected hG ψ).symm
  have hcut :
      Tendsto (fun R : ℝ ↦ G.traceFormulaCutoff R ψ) atTop
        (𝓝 ((G.eulerChar : ℂ) * ψ 0 +
          ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
          ((1 / Real.pi : ℝ) : ℂ) *
            ∑' α : BEdge → ℕ,
              (G.orbitMultWeight α : ℂ) *
                ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)) := by
    have h1 :=
      ((tendsto_sum_orbitMultWeight_cutoff hG ψ).const_mul ((1 / Real.pi : ℝ) : ℂ)).const_add
        ((G.eulerChar : ℂ) * ψ 0 + ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k))
    refine h1.congr fun R ↦ ?_
    rw [traceFormulaCutoff_apply]
  rwa [htarget] at hcut

/-- Wave-side Kurasov--Nowaczyk trace formula: for a Schwartz function `φ : 𝓢(ℝ, ℂ)` on a
connected compact rayless metric multigraph `G`, the wave-side orbit expansion converges as
`R → +∞` to `G.kirchhoffSpectralDist (schwartzWaveFourier φ)`. -/
theorem tendsto_orbitSum_kirchhoffSpectralDist [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦
      (G.eulerChar : ℂ) * (∫ ℓ : ℝ, φ ℓ) +
        ((2 * G.totalLen : ℝ) : ℂ) * φ 0 +
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
          ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
            (φ (-G.orbitLength p.val) + φ (G.orbitLength p.val)))
      atTop (𝓝 (G.kirchhoffSpectralDist (schwartzWaveFourier φ))) := by
  refine (kurasov_nowaczyk_trace_formula G hG (schwartzWaveFourier φ)).congr fun R ↦ ?_
  exact G.traceFormulaCutoff_schwartzWaveFourier R φ

/-- Compact-support wave specialization of the Kurasov--Nowaczyk trace formula: if
`Function.support (φ : ℝ → ℂ) ⊆ Set.Icc (-R₀) R₀`, then all orbits of length `> R₀` vanish and
`G.kirchhoffSpectralDist (schwartzWaveFourier φ)` reduces to the exact finite sum over
`G.orbitLength p ≤ R₀`. -/
theorem kirchhoffSpectralDist_schwartzWaveFourier_of_support_subset [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) (φ : 𝓢(ℝ, ℂ)) {R₀ : ℝ}
    (hsupp : Function.support (φ : ℝ → ℂ) ⊆ Set.Icc (-R₀) R₀) :
    G.kirchhoffSpectralDist (schwartzWaveFourier φ) =
      (G.eulerChar : ℂ) * (∫ ℓ : ℝ, φ ℓ) +
        ((2 * G.totalLen : ℝ) : ℂ) * φ 0 +
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R₀ },
          ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
            (φ (-G.orbitLength p.val) + φ (G.orbitLength p.val)) := by
  classical
  let S₀ : Set G.PeriodicOrbit := { p : G.PeriodicOrbit | G.orbitLength p ≤ R₀ }
  have hS₀_sub : Finite { p : G.PeriodicOrbit // G.orbitLength p ≤ R₀ } :=
    G.finite_periodicOrbit_length_le R₀
  let _ : Fintype { p : G.PeriodicOrbit // G.orbitLength p ≤ R₀ } := Fintype.ofFinite _
  let f : G.PeriodicOrbit → ℂ := fun p ↦
    ((G.primLength p * G.scatteringWeight p : ℝ) : ℂ) *
      (φ (-G.orbitLength p) + φ (G.orbitLength p))
  have hf_zero : ∀ p : G.PeriodicOrbit, p ∉ S₀ → f p = 0 := fun p hp ↦ by
    have hgt : R₀ < G.orbitLength p := lt_of_not_ge hp
    have hneg : φ (-G.orbitLength p) = 0 :=
      Function.notMem_support.mp fun h ↦ not_le_of_gt hgt (by linarith [(hsupp h).1])
    have hpos : φ (G.orbitLength p) = 0 :=
      Function.notMem_support.mp fun h ↦ not_le_of_gt hgt (hsupp h).2
    simp [f, hneg, hpos]
  have hconst : ∀ᶠ R : ℝ in atTop,
      (G.eulerChar : ℂ) * (∫ ℓ : ℝ, φ ℓ) +
        ((2 * G.totalLen : ℝ) : ℂ) * φ 0 +
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }, f p.val =
      (G.eulerChar : ℂ) * (∫ ℓ : ℝ, φ ℓ) +
        ((2 * G.totalLen : ℝ) : ℂ) * φ 0 +
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R₀ }, f p.val := by
    refine eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩
    congr 1
    have hSR_sub : Finite { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
      G.finite_periodicOrbit_length_le R
    let _ : Fintype { p : G.PeriodicOrbit // G.orbitLength p ≤ R } := Fintype.ofFinite _
    let sR : Finset G.PeriodicOrbit :=
      Finset.univ.image (fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦ p.val)
    let s0 : Finset G.PeriodicOrbit :=
      Finset.univ.image (fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R₀ } ↦ p.val)
    have hsR : ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }, f p.val =
        ∑ p ∈ sR, f p := by
      rw [tsum_fintype, ← Finset.sum_image (g := fun p : { p // _ } ↦ p.val)
        (fun a _ b _ h ↦ Subtype.ext h)]
    have hs0 : ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R₀ }, f p.val =
        ∑ p ∈ s0, f p := by
      rw [tsum_fintype, ← Finset.sum_image (g := fun p : { p // _ } ↦ p.val)
        (fun a _ b _ h ↦ Subtype.ext h)]
    rw [hsR, hs0]
    refine (Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hp ↦ hf_zero p ?_)).symm
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨⟨q.val, q.property.trans hR⟩, Finset.mem_univ _, rfl⟩
    · intro hp0; apply hp
      exact Finset.mem_image.mpr ⟨⟨p, hp0⟩, Finset.mem_univ _, rfl⟩
  exact tendsto_nhds_unique (tendsto_orbitSum_kirchhoffSpectralDist G hG φ)
    (Filter.Tendsto.congr' (EventuallyEq.symm hconst) tendsto_const_nhds)

end TraceFormula

/-! ### 3. Canonical Graph Proofs and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndSharpness

private noncomputable def linScaleEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ c * x
      invFun := fun y ↦ c⁻¹ * y
      map_add' := fun x y ↦ by ring
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      left_inv := fun x ↦ by field_simp [hc]
      right_inv := fun y ↦ by field_simp [hc] }

private lemma tsum_nat_eq_even_add_odd {g : ℕ → ℂ} (hg : Summable g) :
    ∑' k : ℕ, g k = (∑' m : ℕ, g (2 * m)) + ∑' m : ℕ, g (2 * m + 1) := by
  have he : Summable (fun m : ℕ ↦ g (2 * m)) :=
    hg.comp_injective fun a b h ↦ by omega
  have ho : Summable (fun m : ℕ ↦ g (2 * m + 1)) :=
    hg.comp_injective fun a b h ↦ by omega
  exact (tsum_even_add_odd he ho).symm

private lemma summable_schwartz_int (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ ↦ f n) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

private lemma summable_schwartz_scaled_int (c : ℝ) (hc : c ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℤ ↦ ψ ((n : ℝ) * c)) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (linScaleEquiv c hc) ψ
  refine (summable_schwartz_int g).congr fun n ↦ ?_
  change ψ (c * n) = ψ (n * c); rw [mul_comm]

private lemma periodic_grid_sum_eq (c : ℝ) (hc : c ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    ψ 0 + ∑' n : ℤ, ψ ((n : ℝ) * c) =
      2 * ψ 0 + ∑' m : ℕ, (ψ (((m : ℝ) + 1) * c) + ψ (-(((m : ℝ) + 1) * c))) := by
  let f : ℤ → ℂ := fun n ↦ ψ ((n : ℝ) * c)
  have hsum_int : Summable f := summable_schwartz_scaled_int c hc ψ
  have hpos_val : (fun m : ℕ ↦ f ((m : ℤ) + 1)) = fun m : ℕ ↦ ψ (((m : ℝ) + 1) * c) :=
    funext fun m ↦ by dsimp [f]; push_cast; rfl
  have hneg_val : (fun m : ℕ ↦ f (-((m : ℤ) + 1))) = fun m : ℕ ↦ ψ (-(((m : ℝ) + 1) * c)) :=
    funext fun m ↦ by dsimp [f]; congr 2; push_cast; ring
  have hgPos_inj : Function.Injective (fun m : ℕ ↦ ((m : ℤ) + 1)) := fun a b h ↦ by
    exact Int.ofNat.inj (add_right_cancel h)
  have hgNeg_inj : Function.Injective (fun m : ℕ ↦ -((m : ℤ) + 1)) := fun a b h ↦ by
    exact Int.ofNat.inj (add_right_cancel (neg_inj.mp h))
  have hpos : Summable (fun m : ℕ ↦ f ((m : ℤ) + 1)) := hsum_int.comp_injective hgPos_inj
  have hneg : Summable (fun m : ℕ ↦ f (-((m : ℤ) + 1))) := hsum_int.comp_injective hgNeg_inj
  have hsplit := tsum_of_add_one_of_neg_add_one hpos hneg
  have hf0 : f 0 = ψ 0 := by dsimp [f]; simp
  rw [hpos_val, hneg_val, hf0] at hsplit
  have hpos' : Summable (fun m : ℕ ↦ ψ (((m : ℝ) + 1) * c)) := hpos_val ▸ hpos
  have hneg' : Summable (fun m : ℕ ↦ ψ (-(((m : ℝ) + 1) * c))) := hneg_val ▸ hneg
  calc ψ 0 + ∑' n : ℤ, f n
      = ψ 0 + ((∑' m : ℕ, ψ (((m : ℝ) + 1) * c)) + ψ 0 +
          ∑' m : ℕ, ψ (-(((m : ℝ) + 1) * c))) := by rw [hsplit]
    _ = 2 * ψ 0 + ((∑' m : ℕ, ψ (((m : ℝ) + 1) * c)) +
          ∑' m : ℕ, ψ (-(((m : ℝ) + 1) * c))) := by ring
    _ = 2 * ψ 0 + ∑' m : ℕ, (ψ (((m : ℝ) + 1) * c) + ψ (-(((m : ℝ) + 1) * c))) := by
          rw [← hpos'.tsum_add hneg']

private lemma poisson_scaled_schwartz (c : ℝ) (hc : 0 < c) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun m : ℕ ↦
      ((2 * c⁻¹ : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) * ψ k) ∧
    (∑' n : ℤ, ψ ((n : ℝ) * c)) =
      ((c⁻¹ : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
      ∑' m : ℕ, ((2 * c⁻¹ : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) * ψ k := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (linScaleEquiv c hc.ne') ψ
  have hg_apply (x : ℝ) : g x = ψ (x * c) := by
    change ψ (c * x) = ψ (x * c); rw [mul_comm]
  have hpois := SchwartzMap.tsum_eq_tsum_fourier g 0
  simp only [zero_add] at hpois
  have hfourier_zero (n : ℤ) : AddCircle.fourier n ((0 : ℝ) : UnitAddCircle) = 1 := by simp
  simp_rw [hfourier_zero, mul_one] at hpois
  let F : ℤ → ℂ := fun n ↦ 𝓕 (g : ℝ → ℂ) n
  have hF_sum : Summable F := by
    simpa only [F, ← SchwartzMap.fourier_coe, SchwartzMap.fourierTransformCLM_apply] using
      summable_schwartz_int (SchwartzMap.fourierTransformCLM ℂ g)
  have hF_formula (n : ℤ) : F n =
      ((c⁻¹ : ℝ) : ℂ) * ∫ k : ℝ, Complex.exp (-(2 * Real.pi * (n : ℂ) * (k : ℂ) / (c : ℂ) *
        Complex.I)) * ψ k := by
    dsimp [F]
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hcoe : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * (n : ℝ)) * Complex.I) • g x =
        ∫ x : ℝ, (fun k : ℝ ↦
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (k : ℂ) / (c : ℂ) * Complex.I)) * ψ k)
          (c * x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, hg_apply, mul_comm x c]; congr 2
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast; field_simp [hcc]
    have hcomp := Measure.integral_comp_mul_left
      (fun k : ℝ ↦ Complex.exp (-(2 * Real.pi * (n : ℂ) * (k : ℂ) / (c : ℂ) * Complex.I)) *
        ψ k) c
    rw [hcoe, hcomp, abs_of_pos (inv_pos.mpr hc), Complex.real_smul]
  have hgPos_inj : Function.Injective (fun m : ℕ ↦ ((m : ℤ) + 1)) := fun a b h ↦ by
    exact Int.ofNat.inj (add_right_cancel h)
  have hgNeg_inj : Function.Injective (fun m : ℕ ↦ -((m : ℤ) + 1)) := fun a b h ↦ by
    exact Int.ofNat.inj (add_right_cancel (neg_inj.mp h))
  have hpos_sum : Summable (fun m : ℕ ↦ F ((m : ℤ) + 1)) :=
    hF_sum.comp_injective hgPos_inj
  have hneg_sum : Summable (fun m : ℕ ↦ F (-((m : ℤ) + 1))) :=
    hF_sum.comp_injective hgNeg_inj
  have hpair (m : ℕ) :
      F ((m : ℤ) + 1) + F (-((m : ℤ) + 1)) =
        ((2 * c⁻¹ : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) * ψ k := by
    rw [hF_formula ((m : ℤ) + 1), hF_formula (-((m : ℤ) + 1)), ← mul_add]
    have hint_fn (s : ℤ) : Integrable (fun k : ℝ ↦
        Complex.exp (-(2 * Real.pi * (s : ℂ) * (k : ℂ) / (c : ℂ) * Complex.I)) * ψ k) := by
      refine ψ.integrable.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun k ↦ ?_)
      change ‖Complex.exp (-(2 * Real.pi * (s : ℂ) * (k : ℂ) / (c : ℂ) * Complex.I))‖ ≤ 1
      rw [show -(2 * Real.pi * (s : ℂ) * (k : ℂ) / (c : ℂ) * Complex.I) =
        ((-(2 * Real.pi * s * k / c) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    rw [← integral_add (hint_fn ((m : ℤ) + 1)) (hint_fn (-((m : ℤ) + 1)))]
    have hint_eq : ∫ k : ℝ,
        (Complex.exp (-(2 * Real.pi * (((m : ℤ) + 1 : ℤ) : ℂ) * (k : ℂ) / (c : ℂ) *
            Complex.I)) * ψ k +
        Complex.exp (-(2 * Real.pi * ((-((m : ℤ) + 1) : ℤ) : ℂ) * (k : ℂ) / (c : ℂ) *
            Complex.I)) * ψ k) =
        2 * ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) * ψ k := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      have h2 := Complex.two_cos (2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ))
      have hcosR : (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) =
          Complex.cos (2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ)) := by
        rw [Complex.ofReal_cos]; push_cast; rfl
      have harg1 : -(2 * Real.pi * (((m : ℤ) + 1 : ℤ) : ℂ) * (k : ℂ) / (c : ℂ) * Complex.I) =
          -(2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ)) * Complex.I := by
        push_cast; ring
      have harg2 : -(2 * Real.pi * ((-((m : ℤ) + 1) : ℤ) : ℂ) * (k : ℂ) / (c : ℂ) *
            Complex.I) =
          2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ) * Complex.I := by
        push_cast; ring
      change Complex.exp (-(2 * Real.pi * (((m : ℤ) + 1 : ℤ) : ℂ) * (k : ℂ) / (c : ℂ) *
            Complex.I)) * ψ k +
          Complex.exp (-(2 * Real.pi * ((-((m : ℤ) + 1) : ℤ) : ℂ) * (k : ℂ) / (c : ℂ) *
            Complex.I)) * ψ k =
        2 * ((Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) * ψ k)
      rw [harg1, harg2, hcosR]
      calc Complex.exp (-(2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ)) * Complex.I) * ψ k +
            Complex.exp (2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ) * Complex.I) * ψ k
          = (Complex.exp (2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ) * Complex.I) +
              Complex.exp (-(2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ)) * Complex.I)) *
              ψ k := by ring
        _ = (2 * Complex.cos (2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ))) * ψ k := by
            rw [← h2]
        _ = 2 * (Complex.cos (2 * Real.pi * ((m : ℂ) + 1) * (k : ℂ) / (c : ℂ)) * ψ k) := by ring
    rw [hint_eq, ← mul_assoc]; push_cast; ring
  have hsum_cos : Summable (fun m : ℕ ↦
      ((2 * c⁻¹ : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) * ψ k) :=
    (hpos_sum.add hneg_sum).congr hpair
  refine ⟨hsum_cos, ?_⟩
  have hsum_lhs : ∑' n : ℤ, ψ ((n : ℝ) * c) = ∑' n : ℤ, g n :=
    tsum_congr fun n ↦ (hg_apply n).symm
  have hsplit := tsum_of_add_one_of_neg_add_one hpos_sum hneg_sum
  have h0 : F 0 = ((c⁻¹ : ℝ) : ℂ) * (∫ k : ℝ, ψ k) := by
    simpa [F] using hF_formula 0
  rw [hsum_lhs, hpois]
  change ∑' n : ℤ, F n = _
  rw [hsplit, h0]
  calc (∑' m : ℕ, F ((m : ℤ) + 1)) + ((c⁻¹ : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
        (∑' m : ℕ, F (-((m : ℤ) + 1)))
      = ((c⁻¹ : ℝ) : ℂ) * (∫ k : ℝ, ψ k) + ((∑' m : ℕ, F ((m : ℤ) + 1)) +
          (∑' m : ℕ, F (-((m : ℤ) + 1)))) := by ring
    _ = ((c⁻¹ : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
          ∑' m : ℕ, (F ((m : ℤ) + 1) + F (-((m : ℤ) + 1))) := by
          rw [← hpos_sum.tsum_add hneg_sum]
    _ = ((c⁻¹ : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
          ∑' m : ℕ, ((2 * c⁻¹ : ℝ) : ℂ) *
            ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / c) : ℂ) * ψ k := by
          rw [tsum_congr hpair]

private lemma tendsto_floor_div_atTop {step : ℝ} (hstep : 0 < step) :
    Tendsto (fun R : ℝ ↦ Nat.floor (R / step)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ) * step, fun _ hR ↦
    Nat.le_floor ((le_div_iff₀ hstep).mpr hR)⟩

private lemma tendsto_cutoff_nat_pos {α : Type*} (e : ℕ+ ≃ α) (len : α → ℝ) (step : ℝ)
    (hstep : 0 < step) (hlen : ∀ m : ℕ+, len (e m) = (m : ℝ) * step) (F : α → ℂ)
    {S : ℂ} (hsum : HasSum (fun m : ℕ ↦ F (e ⟨m + 1, Nat.succ_pos m⟩)) S) :
    Tendsto (fun R : ℝ ↦ ∑' p : { p : α // len p ≤ R }, F p.val) atTop (𝓝 S) := by
  have ht_lim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, F (e ⟨m + 1, Nat.succ_pos m⟩))
      atTop (𝓝 S) := hsum.tendsto_sum_nat
  refine (ht_lim.comp (tendsto_floor_div_atTop hstep)).congr'
    (eventually_atTop.mpr ⟨0, fun R hR ↦ ?_⟩)
  dsimp only [Function.comp_def]
  let N := Nat.floor (R / step)
  have hle_iff (m : ℕ) : len (e ⟨m + 1, Nat.succ_pos m⟩) ≤ R ↔ m < N := by
    rw [hlen ⟨m + 1, Nat.succ_pos m⟩, PNat.mk_coe, Nat.cast_add, Nat.cast_one,
      ← le_div_iff₀ hstep, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      ← Nat.le_floor_iff (div_nonneg hR hstep.le)]
    exact Nat.succ_le_iff
  let equivFin : Fin N ≃ { p : α // len p ≤ R } :=
    { toFun := fun i ↦ ⟨e ⟨i.val + 1, Nat.succ_pos i.val⟩, (hle_iff i.val).mpr i.isLt⟩
      invFun := fun p ↦
        ⟨(e.symm p.val : ℕ) - 1, (hle_iff ((e.symm p.val : ℕ) - 1)).mp (by
          have hp_pos : 0 < (e.symm p.val : ℕ) := (e.symm p.val).pos
          have hsub : (⟨(e.symm p.val : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = e.symm p.val :=
            Subtype.ext (Nat.sub_add_cancel hp_pos)
          simpa [hsub] using p.property)⟩
      left_inv := fun i ↦ Fin.ext (by
        have heq : e.symm (e (⟨i.val + 1, Nat.succ_pos i.val⟩ : ℕ+)) =
            (⟨i.val + 1, Nat.succ_pos i.val⟩ : ℕ+) := e.symm_apply_apply _
        change ((e.symm (e (⟨i.val + 1, Nat.succ_pos i.val⟩ : ℕ+)) : ℕ) - 1) = i.val
        rw [heq]; simp)
      right_inv := fun p ↦ Subtype.ext (by
        have hp_pos : 0 < (e.symm p.val : ℕ) := (e.symm p.val).pos
        have hsub : (⟨(e.symm p.val : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = e.symm p.val :=
          Subtype.ext (Nat.sub_add_cancel hp_pos)
        simp [hsub]) }
  rw [← equivFin.tsum_eq, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- **Unconditional trace formula on `segmentGraph L hL`** (`L > 0`), proved under standard Lean
axioms via Poisson summation (`SchwartzMap.tsum_eq_tsum_fourier`) and `segmentOrbitEquiv`. -/
theorem tendsto_traceFormulaCutoff_segmentGraph (L : ℝ) (hL : 0 < L) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦ (segmentGraph L hL).traceFormulaCutoff R ψ) atTop
      (𝓝 ((segmentGraph L hL).kirchhoffSpectralDist ψ)) := by
  let G := segmentGraph L hL
  have hchi : G.eulerChar = 1 := eulerChar_segmentGraph L hL
  have hlen : G.totalLen = L := by simp [G, totalLen_def, segmentGraph_edgeLen]
  have hk_eq (k : ℕ) : G.kirchhoffEigenfreq k = (k : ℝ) * Real.pi / L := by
    rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, segmentGraph_kirchhoff_schrodingerEigval_eq,
      Real.sqrt_sq (by positivity)]
  have hdist : G.kirchhoffSpectralDist ψ =
      ψ 0 + ∑' n : ℤ, ψ ((n : ℝ) * (Real.pi / L)) := by
    let c : ℝ := Real.pi / L
    have hgrid := periodic_grid_sum_eq c (div_pos Real.pi_pos hL).ne' ψ
    rw [G.kirchhoffSpectralDist_apply_of_isConnected (isConnected_segmentGraph L hL), hgrid]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [hk_eq (m + 1), Nat.cast_add, Nat.cast_one]
    congr 1 <;> [congr 1; congr 1] <;> (dsimp [c]; ring)
  obtain ⟨hsum_cos, hpois⟩ := poisson_scaled_schwartz (Real.pi / L) (div_pos Real.pi_pos hL) ψ
  have hcos_eq (m : ℕ) :
      ((2 * (Real.pi / L)⁻¹ : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / (Real.pi / L)) : ℂ) * ψ k =
        ((1 / Real.pi : ℝ) : ℂ) *
          ((G.primLength (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩) *
            G.scatteringWeight (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩) : ℝ) : ℂ) *
            ∫ k : ℝ, (Real.cos (k *
              G.orbitLength (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩)) : ℂ) * ψ k := by
    have hseg : segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩ =
        segmentOrbit L hL (m + 1) (Nat.succ_pos m) := rfl
    have hprim : G.primLength (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩) = 2 * L := by
      change (segmentGraph L hL).primLength _ = _
      rw [hseg, primLength_segmentOrbit]
    have hsc : G.scatteringWeight (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩) = 1 := by
      change (segmentGraph L hL).scatteringWeight _ = _
      rw [hseg, scatteringWeight_segmentOrbit]
    have horb : G.orbitLength (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩) =
        2 * ((m : ℝ) + 1) * L := by
      change (segmentGraph L hL).orbitLength _ = _
      rw [hseg, orbitLength_segmentOrbit, Nat.cast_add, Nat.cast_one]
    rw [hprim, hsc, horb, mul_one]
    have harg (k : ℝ) : 2 * Real.pi * ((m : ℝ) + 1) * k / (Real.pi / L) =
        k * (2 * ((m : ℝ) + 1) * L) := by
      field_simp [Real.pi_ne_zero]
    simp_rw [harg]
    have hcoeff : ((2 * (Real.pi / L)⁻¹ : ℝ) : ℂ) =
        ((1 / Real.pi : ℝ) : ℂ) * ((2 * L : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [hcoeff, mul_assoc]
  have hhas : HasSum (fun m : ℕ ↦
      ((1 / Real.pi : ℝ) : ℂ) *
        ((G.primLength (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩) *
          G.scatteringWeight (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩) : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k *
            G.orbitLength (segmentOrbitEquiv L hL ⟨m + 1, Nat.succ_pos m⟩)) : ℂ) * ψ k)
      (∑' m : ℕ, ((2 * (Real.pi / L)⁻¹ : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / (Real.pi / L)) : ℂ) * ψ k) :=
    (hsum_cos.hasSum).congr_fun fun m ↦ (hcos_eq m).symm
  have hlim_orb := tendsto_cutoff_nat_pos (segmentOrbitEquiv L hL) G.orbitLength (2 * L)
    (by positivity)
    (fun m ↦ by
      have hseg : segmentOrbitEquiv L hL m = segmentOrbit L hL m m.pos := rfl
      change (segmentGraph L hL).orbitLength (segmentOrbitEquiv L hL m) = (m : ℝ) * (2 * L)
      rw [hseg, orbitLength_segmentOrbit]; ring)
    (fun p ↦ ((1 / Real.pi : ℝ) : ℂ) *
      ((G.primLength p * G.scatteringWeight p : ℝ) : ℂ) *
      ∫ k : ℝ, (Real.cos (k * G.orbitLength p) : ℂ) * ψ k) hhas
  have hcut_eq (R : ℝ) : G.traceFormulaCutoff R ψ =
      ψ 0 + ((L / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
      ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
        ((1 / Real.pi : ℝ) : ℂ) *
          ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
            ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k := by
    have hfin : Finite { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
      G.finite_periodicOrbit_length_le R
    let _ : Fintype { p : G.PeriodicOrbit // G.orbitLength p ≤ R } := Fintype.ofFinite _
    rw [traceFormulaCutoff_apply, hchi, hlen]; simp only [Int.cast_one, one_mul]
    congr 1; simp_rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  have hcut_fn : (fun R : ℝ ↦ G.traceFormulaCutoff R ψ) = fun R : ℝ ↦
      ψ 0 + ((L / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
      ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
        ((1 / Real.pi : ℝ) : ℂ) *
          ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
            ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k := funext hcut_eq
  rw [hcut_fn, hdist, hpois]
  have hinv_eq : (((Real.pi / L)⁻¹ : ℝ) : ℂ) = ((L / Real.pi : ℝ) : ℂ) := by
    rw [inv_div]
  rw [hinv_eq, ← add_assoc]
  exact tendsto_const_nhds.add hlim_orb

/-- **Unconditional trace formula on `cycleGraph L hL`** (`L > 0`), proved under standard Lean
axioms via Poisson summation (`SchwartzMap.tsum_eq_tsum_fourier`) and the periodic-orbit
scattering vanishing theorem `scatteringWeight_cycleGraph_eq_zero`. -/
theorem tendsto_traceFormulaCutoff_cycleGraph (L : ℝ) (hL : 0 < L) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦ (cycleGraph L hL).traceFormulaCutoff R ψ) atTop
      (𝓝 ((cycleGraph L hL).kirchhoffSpectralDist ψ)) := by
  classical
  let G := cycleGraph L hL
  have hchi : G.eulerChar = 0 := eulerChar_cycleGraph L hL
  have hlen : G.totalLen = L := by simp [G, totalLen_def, cycleGraph_edgeLen]
  have hk_eq (k : ℕ) :
      G.kirchhoffEigenfreq k = 2 * Real.pi * (((k + 1) / 2 : ℕ) : ℝ) / L := by
    rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, cycleGraph_kirchhoff_schrodingerEigval_eq,
      Real.sqrt_sq (by positivity)]
  have hdist : G.kirchhoffSpectralDist ψ =
      2 * ∑' n : ℤ, ψ ((n : ℝ) * (2 * Real.pi / L)) := by
    let c : ℝ := 2 * Real.pi / L
    have hc : c ≠ 0 := (div_pos Real.two_pi_pos hL).ne'
    have hsplit_pos := G.summable_kirchhoffSpectralTerm_succ_of_isConnected
      (isConnected_cycleGraph L hL) ψ
    rw [G.kirchhoffSpectralDist_apply_of_isConnected (isConnected_cycleGraph L hL),
      tsum_nat_eq_even_add_odd hsplit_pos]
    have hev : ∑' m : ℕ,
        (ψ (G.kirchhoffEigenfreq (2 * m + 1)) + ψ (-G.kirchhoffEigenfreq (2 * m + 1))) =
        ∑' m : ℕ, (ψ (((m : ℝ) + 1) * c) + ψ (-(((m : ℝ) + 1) * c))) := by
      refine tsum_congr fun m ↦ ?_
      rw [hk_eq (2 * m + 1), show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        Nat.cast_add, Nat.cast_one]
      congr 1 <;> [congr 1; congr 1] <;> (dsimp [c]; ring)
    have hodd : ∑' m : ℕ,
        (ψ (G.kirchhoffEigenfreq (2 * m + 1 + 1)) +
          ψ (-G.kirchhoffEigenfreq (2 * m + 1 + 1))) =
        ∑' m : ℕ, (ψ (((m : ℝ) + 1) * c) + ψ (-(((m : ℝ) + 1) * c))) := by
      refine tsum_congr fun m ↦ ?_
      rw [hk_eq (2 * m + 1 + 1), show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        Nat.cast_add, Nat.cast_one]
      congr 1 <;> [congr 1; congr 1] <;> (dsimp [c]; ring)
    have hgrid := periodic_grid_sum_eq c hc ψ
    have hgrid' : 2 * (ψ 0 + ∑' n : ℤ, ψ ((n : ℝ) * c)) =
        2 * (2 * ψ 0 + ∑' m : ℕ, (ψ (((m : ℝ) + 1) * c) + ψ (-(((m : ℝ) + 1) * c)))) :=
      congrArg (2 * ·) hgrid
    have h0c : ψ ((0 : ℤ) * c) = ψ 0 := by simp
    have hsum_eq : ∑' n : ℤ, ψ ((n : ℝ) * c) =
        ψ 0 + ∑' m : ℕ, (ψ (((m : ℝ) + 1) * c) + ψ (-(((m : ℝ) + 1) * c))) := by
      linear_combination hgrid
    change 2 * ψ 0 +
      ((∑' m : ℕ, (ψ (G.kirchhoffEigenfreq (2 * m + 1)) + ψ (-G.kirchhoffEigenfreq (2 * m + 1)))) +
       ∑' m : ℕ,
        (ψ (G.kirchhoffEigenfreq (2 * m + 1 + 1)) + ψ (-G.kirchhoffEigenfreq (2 * m + 1 + 1)))) =
      2 * ∑' n : ℤ, ψ ((n : ℝ) * c)
    rw [hev, hodd, hsum_eq]; ring
  have hdist' : G.kirchhoffSpectralDist ψ =
      2 * ∑' n : ℤ, ψ ((n : ℝ) * (2 * Real.pi / L)) := hdist
  obtain ⟨hsum_cos, hpois⟩ :=
    poisson_scaled_schwartz (2 * Real.pi / L) (div_pos Real.two_pi_pos hL) ψ
  let term : ℕ → ℂ := fun m ↦
    2 * (((2 * (2 * Real.pi / L)⁻¹ : ℝ) : ℂ) *
      ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / (2 * Real.pi / L)) : ℂ) * ψ k)
  have hsum_term : HasSum term (∑' m : ℕ, term m) := (hsum_cos.mul_left 2).hasSum
  have hlim_series : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, term m) atTop
      (𝓝 (∑' m : ℕ, term m)) := hsum_term.tendsto_sum_nat
  have hlim_R : Tendsto (fun R : ℝ ↦ ∑ m ∈ Finset.range (Nat.floor (R / L)), term m)
      atTop (𝓝 (∑' m : ℕ, term m)) := hlim_series.comp (tendsto_floor_div_atTop hL)
  have hcut_ev : ∀ᶠ R : ℝ in atTop,
      G.traceFormulaCutoff R ψ =
        ((L / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
          ∑ m ∈ Finset.range (Nat.floor (R / L)), term m := by
    refine eventually_atTop.mpr ⟨0, fun R hR ↦ ?_⟩
    have hfin : Finite { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
      G.finite_periodicOrbit_length_le R
    let _ : Fintype { p : G.PeriodicOrbit // G.orbitLength p ≤ R } := Fintype.ofFinite _
    rw [traceFormulaCutoff_apply, hchi, hlen]
    simp only [Int.cast_zero, zero_mul, zero_add]
    congr 1
    let N := Nat.floor (R / L)
    let orbFun : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } → ℂ := fun p ↦
      ((1 / Real.pi : ℝ) : ℂ) * ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k
    have horb_sum : ((1 / Real.pi : ℝ) : ℂ) *
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
          ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
            ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k =
        ∑ p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }, orbFun p := by
      rw [tsum_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp [orbFun]; ring
    rw [horb_sum]
    let embFwd (m : ℕ) (hm : m ∈ Finset.range N) :
        { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
      ⟨cycleOrbitFwd L hL (m + 1) (Nat.succ_pos m), by
        rw [orbitLength_cycleOrbitFwd, Nat.cast_add, Nat.cast_one, ← le_div_iff₀ hL]
        have hfl := (Nat.le_floor_iff (div_nonneg hR hL.le)).mp (Finset.mem_range.mp hm)
        exact_mod_cast hfl⟩
    let embBwd (m : ℕ) (hm : m ∈ Finset.range N) :
        { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
      ⟨cycleOrbitBwd L hL (m + 1) (Nat.succ_pos m), by
        rw [orbitLength_cycleOrbitBwd, Nat.cast_add, Nat.cast_one, ← le_div_iff₀ hL]
        have hfl := (Nat.le_floor_iff (div_nonneg hR hL.le)).mp (Finset.mem_range.mp hm)
        exact_mod_cast hfl⟩
    let imgFwd : Finset { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
      (Finset.range N).attach.image fun m ↦ embFwd m.val m.property
    let imgBwd : Finset { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
      (Finset.range N).attach.image fun m ↦ embBwd m.val m.property
    have hdisj : Disjoint imgFwd imgBwd := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp2
      exact (cycleOrbitFwd_ne_cycleOrbitBwd L hL (Nat.succ_pos a.val) (Nat.succ_pos b.val))
        (congrArg Subtype.val hb).symm
    have hzero : ∀ p ∈ Finset.univ, p ∉ imgFwd ∪ imgBwd → orbFun p = 0 := by
      intro p _ hp
      suffices hsc : G.scatteringWeight p.val = 0 by
        simp [orbFun, hsc]
      refine scatteringWeight_cycleGraph_eq_zero L hL p.val (fun k hk hpf ↦ hp ?_)
        (fun k hk hpb ↦ hp ?_)
      · apply Finset.mem_union_left
        have hlen_p : (k : ℝ) * L ≤ R := by
          have hp2 := p.property
          rw [hpf, orbitLength_cycleOrbitFwd] at hp2
          exact hp2
        have hklt : k - 1 < N := by
          have hfl : k ≤ N := by
            rw [Nat.le_floor_iff (div_nonneg hR hL.le)]
            exact (le_div_iff₀ hL).mpr hlen_p
          omega
        refine Finset.mem_image.mpr ⟨⟨k - 1, Finset.mem_range.mpr hklt⟩,
          Finset.mem_attach _ _, Subtype.ext ?_⟩
        dsimp [embFwd]
        rw [hpf, cycleOrbitFwd_inj L hL (Nat.succ_pos _) hk]
        omega
      · apply Finset.mem_union_right
        have hlen_p : (k : ℝ) * L ≤ R := by
          have hp2 := p.property
          rw [hpb, orbitLength_cycleOrbitBwd] at hp2
          exact hp2
        have hklt : k - 1 < N := by
          have hfl : k ≤ N := by
            rw [Nat.le_floor_iff (div_nonneg hR hL.le)]
            exact (le_div_iff₀ hL).mpr hlen_p
          omega
        refine Finset.mem_image.mpr ⟨⟨k - 1, Finset.mem_range.mpr hklt⟩,
          Finset.mem_attach _ _, Subtype.ext ?_⟩
        dsimp [embBwd]
        rw [hpb, cycleOrbitBwd_inj L hL (Nat.succ_pos _) hk]
        omega
    have hsub := Finset.sum_subset (Finset.subset_univ (imgFwd ∪ imgBwd)) hzero
    rw [← hsub, Finset.sum_union hdisj]
    have hfwd_eq : ∑ p ∈ imgFwd, orbFun p =
        ∑ m ∈ Finset.range N, ((L / Real.pi : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k * (((m : ℝ) + 1) * L)) : ℂ) * ψ k := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (by
        have heq := (cycleOrbitFwd_inj L hL (Nat.succ_pos a.val) (Nat.succ_pos b.val)).mp
          (congrArg Subtype.val hab)
        omega))]
      rw [← Finset.sum_attach (Finset.range N) fun m ↦
        ((L / Real.pi : ℝ) : ℂ) * ∫ k : ℝ, (Real.cos (k * (((m : ℝ) + 1) * L)) : ℂ) * ψ k]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [orbFun, embFwd]
      change ((1 / Real.pi : ℝ) : ℂ) *
          (((cycleGraph L hL).primLength (cycleOrbitFwd L hL (m.val + 1) (Nat.succ_pos m.val)) *
            (cycleGraph L hL).scatteringWeight
              (cycleOrbitFwd L hL (m.val + 1) (Nat.succ_pos m.val)) : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k *
            (cycleGraph L hL).orbitLength
              (cycleOrbitFwd L hL (m.val + 1) (Nat.succ_pos m.val))) : ℂ) * ψ k = _
      rw [primLength_cycleOrbitFwd, scatteringWeight_cycleOrbitFwd, orbitLength_cycleOrbitFwd,
        mul_one, Nat.cast_add, Nat.cast_one]
      congr 1; push_cast; ring
    have hbwd_eq : ∑ p ∈ imgBwd, orbFun p =
        ∑ m ∈ Finset.range N, ((L / Real.pi : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k * (((m : ℝ) + 1) * L)) : ℂ) * ψ k := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (by
        have heq := (cycleOrbitBwd_inj L hL (Nat.succ_pos a.val) (Nat.succ_pos b.val)).mp
          (congrArg Subtype.val hab)
        omega))]
      rw [← Finset.sum_attach (Finset.range N) fun m ↦
        ((L / Real.pi : ℝ) : ℂ) * ∫ k : ℝ, (Real.cos (k * (((m : ℝ) + 1) * L)) : ℂ) * ψ k]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [orbFun, embBwd]
      change ((1 / Real.pi : ℝ) : ℂ) *
          (((cycleGraph L hL).primLength (cycleOrbitBwd L hL (m.val + 1) (Nat.succ_pos m.val)) *
            (cycleGraph L hL).scatteringWeight
              (cycleOrbitBwd L hL (m.val + 1) (Nat.succ_pos m.val)) : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k *
            (cycleGraph L hL).orbitLength
              (cycleOrbitBwd L hL (m.val + 1) (Nat.succ_pos m.val))) : ℂ) * ψ k = _
      rw [primLength_cycleOrbitBwd, scatteringWeight_cycleOrbitBwd, orbitLength_cycleOrbitBwd,
        mul_one, Nat.cast_add, Nat.cast_one]
      congr 1; push_cast; ring
    rw [hfwd_eq, hbwd_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [term]
    have harg (k : ℝ) : 2 * Real.pi * ((m : ℝ) + 1) * k / (2 * Real.pi / L) =
        k * (((m : ℝ) + 1) * L) := by
      field_simp [Real.pi_ne_zero]
    simp_rw [harg]
    have hcoeff : ((2 * (2 * Real.pi / L)⁻¹ : ℝ) : ℂ) = ((L / Real.pi : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [← two_mul, hcoeff]
  rw [hdist', hpois, mul_add]
  have hlen_c : 2 * (((2 * Real.pi / L)⁻¹ : ℝ) : ℂ) * (∫ k : ℝ, ψ k) =
      ((L / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    congr 1; push_cast; field_simp [hpi]
  have hsum_term_eq : 2 * ∑' m : ℕ, ((2 * (2 * Real.pi / L)⁻¹ : ℝ) : ℂ) *
      ∫ k : ℝ, (Real.cos (2 * Real.pi * ((m : ℝ) + 1) * k / (2 * Real.pi / L)) : ℂ) * ψ k =
      ∑' m : ℕ, term m := by
    rw [← hsum_cos.tsum_mul_left]
  rw [← mul_assoc, hlen_c, hsum_term_eq]
  exact Filter.Tendsto.congr' (EventuallyEq.symm hcut_ev) (tendsto_const_nhds.add hlim_R)

private lemma exists_bump_schwartz_Icc_quarter :
    ∃ φ : 𝓢(ℝ, ℂ),
      Function.support (φ : ℝ → ℂ) ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
      (∫ ℓ : ℝ, φ ℓ) = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let f : ℝ → ℂ := fun x ↦ (b.normed volume x : ℂ)
  have hsupp_b : Function.support (b.normed volume) = Metric.ball (1 / 2 : ℝ) (1 / 4) :=
    b.support_normed_eq
  have hsupp_f : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ))) fun x hx ↦ ?_
    have hx_b : x ∈ Function.support (b.normed volume) := fun hz ↦
      hx (by simp [f, hz])
    rw [hsupp_b, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx_b
    exact ⟨by linarith, by linarith⟩
  have hcont_f : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  let φ : 𝓢(ℝ, ℂ) := hsupp_f.toSchwartzMap hcont_f
  refine ⟨φ, fun x hx ↦ ?_, ?_⟩
  · have hx_b : x ∈ Function.support (b.normed volume) := by
      simpa [φ, f, Complex.ofReal_eq_zero] using hx
    rw [hsupp_b, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx_b
    exact ⟨by linarith, by linarith⟩
  · change ∫ ℓ : ℝ, (b.normed volume ℓ : ℂ) = 1
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]

/-- **Hypothesis sharpness (`G.IsConnected`)**, proved under standard Lean axioms: on the
disconnected benchmark graph `disjointTwoSegments` ($\mathcal{I}_1 \sqcup \mathcal{I}_1$), the
Kurasov--Nowaczyk trace functional does not converge to `disjointTwoSegments.kirchhoffSpectralDist`
for all Schwartz functions `ψ`. -/
theorem exists_not_tendsto_traceFormulaCutoff_disjointTwoSegments :
    ∃ ψ : 𝓢(ℝ, ℂ),
      ¬ Tendsto (fun R : ℝ ↦ disjointTwoSegments.traceFormulaCutoff R ψ) atTop
        (𝓝 (disjointTwoSegments.kirchhoffSpectralDist ψ)) := by
  obtain ⟨φ, hsupp, hint⟩ := exists_bump_schwartz_Icc_quarter
  let ψ : 𝓢(ℝ, ℂ) := schwartzWaveFourier φ
  refine ⟨ψ, fun hlim ↦ ?_⟩
  have hφ0 : φ 0 = 0 := Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).1]
  have hφ_ge2 (x : ℝ) (hx : 2 ≤ x) : φ x = 0 ∧ φ (-x) = 0 :=
    ⟨Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).2],
     Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).1]⟩
  have hseg_val (R : ℝ) : (segmentGraph 1 zero_lt_one).traceFormulaCutoff R ψ = 1 := by
    rw [traceFormulaCutoff_schwartzWaveFourier, eulerChar_segmentGraph, hint, hφ0]
    simp only [Int.cast_one, one_mul, mul_zero, add_zero]
    have horb0 : ∑' p : { p : (segmentGraph 1 zero_lt_one).PeriodicOrbit //
        (segmentGraph 1 zero_lt_one).orbitLength p ≤ R },
        (((segmentGraph 1 zero_lt_one).primLength p.val *
          (segmentGraph 1 zero_lt_one).scatteringWeight p.val : ℝ) : ℂ) *
          (φ (-(segmentGraph 1 zero_lt_one).orbitLength p.val) +
            φ ((segmentGraph 1 zero_lt_one).orbitLength p.val)) = 0 := by
      have hmin : (segmentGraph 1 zero_lt_one).minOrbitLength = 2 := by
        rw [minOrbitLength_segmentGraph]; norm_num
      have hterm (p : { p : (segmentGraph 1 zero_lt_one).PeriodicOrbit //
          (segmentGraph 1 zero_lt_one).orbitLength p ≤ R }) :
          (((segmentGraph 1 zero_lt_one).primLength p.val *
            (segmentGraph 1 zero_lt_one).scatteringWeight p.val : ℝ) : ℂ) *
            (φ (-(segmentGraph 1 zero_lt_one).orbitLength p.val) +
              φ ((segmentGraph 1 zero_lt_one).orbitLength p.val)) = 0 := by
        obtain ⟨hp1, hp2⟩ := hφ_ge2 _ (hmin ▸ (segmentGraph 1 zero_lt_one).minOrbitLength_le p.val)
        rw [hp1, hp2, add_zero, mul_zero]
      simp_rw [hterm, tsum_zero]
    rw [horb0, add_zero]
  have hseg_dist : (segmentGraph 1 zero_lt_one).kirchhoffSpectralDist ψ = 1 :=
    tendsto_nhds_unique (tendsto_traceFormulaCutoff_segmentGraph 1 zero_lt_one ψ)
      (tendsto_const_nhds.congr fun R ↦ (hseg_val R).symm)
  have hseg_sum :
      (∑' m : ℕ, (ψ (((m : ℝ) + 1) * Real.pi) + ψ (-(((m : ℝ) + 1) * Real.pi)))) =
        1 - 2 * ψ 0 := by
    have hs := (segmentGraph 1 zero_lt_one).kirchhoffSpectralDist_apply_of_isConnected
      (isConnected_segmentGraph 1 zero_lt_one) ψ
    rw [hseg_dist] at hs
    have hk (m : ℕ) : (segmentGraph 1 zero_lt_one).kirchhoffEigenfreq (m + 1) =
        ((m : ℝ) + 1) * Real.pi := by
      rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, segmentGraph_kirchhoff_schrodingerEigval_eq,
        div_one, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
    simp_rw [hk] at hs
    exact eq_sub_of_add_eq' hs.symm
  have hdisj_dist : disjointTwoSegments.kirchhoffSpectralDist ψ = 0 := by
    have hk0 : disjointTwoSegments.kirchhoffEigenfreq 0 = 0 := by
      rw [kirchhoffEigenfreq_def, kirchhoffEigval_def,
        disjointTwoSegments_kirchhoff_schrodingerEigval_eq]; simp
    have hk1 : disjointTwoSegments.kirchhoffEigenfreq 1 = 0 := by
      rw [kirchhoffEigenfreq_def, kirchhoffEigval_def,
        disjointTwoSegments_kirchhoff_schrodingerEigval_eq]; simp
    have hk_succ (k : ℕ) : disjointTwoSegments.kirchhoffEigenfreq (k + 2) =
        (((k / 2 : ℕ) + 1 : ℝ) * Real.pi) := by
      rw [kirchhoffEigenfreq_def, kirchhoffEigval_def,
        disjointTwoSegments_kirchhoff_schrodingerEigval_eq, Real.sqrt_sq (by positivity)]
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hsum_all := disjointTwoSegments.summable_kirchhoffSpectralTerm ψ
    have hsum_shift : Summable (fun k : ℕ ↦
        if 0 < disjointTwoSegments.kirchhoffEigenfreq (k + 2) then
          ψ (disjointTwoSegments.kirchhoffEigenfreq (k + 2)) +
            ψ (-disjointTwoSegments.kirchhoffEigenfreq (k + 2))
        else 0) := (summable_nat_add_iff 2).mpr hsum_all
    have hsum_tail : Summable (fun k : ℕ ↦
        ψ (((k / 2 : ℕ) + 1 : ℝ) * Real.pi) + ψ (-(((k / 2 : ℕ) + 1 : ℝ) * Real.pi))) := by
      refine hsum_shift.congr fun k ↦ ?_
      rw [hk_succ k, ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h]
    rw [disjointTwoSegments.kirchhoffSpectralDist_apply, hsum_all.tsum_eq_zero_add]
    have hsum1 : Summable (fun k : ℕ ↦
        if 0 < disjointTwoSegments.kirchhoffEigenfreq (k + 1) then
          ψ (disjointTwoSegments.kirchhoffEigenfreq (k + 1)) +
            ψ (-disjointTwoSegments.kirchhoffEigenfreq (k + 1))
        else 0) := (summable_nat_add_iff 1).mpr hsum_all
    rw [hsum1.tsum_eq_zero_add,
      ite_eq_right_iff.mpr (fun h ↦ by rw [hk0] at h; exact absurd h (lt_irrefl 0)),
      ite_eq_right_iff.mpr (fun h ↦ by rw [hk1] at h; exact absurd h (lt_irrefl 0)),
      zero_add, zero_add]
    have htail_eq : ∑' k : ℕ,
        (if 0 < disjointTwoSegments.kirchhoffEigenfreq (k + 1 + 1) then
          ψ (disjointTwoSegments.kirchhoffEigenfreq (k + 1 + 1)) +
            ψ (-disjointTwoSegments.kirchhoffEigenfreq (k + 1 + 1))
        else 0) =
        ∑' k : ℕ, (ψ (((k / 2 : ℕ) + 1 : ℝ) * Real.pi) +
          ψ (-(((k / 2 : ℕ) + 1 : ℝ) * Real.pi))) :=
      tsum_congr fun k ↦ by
        rw [show k + 1 + 1 = k + 2 by omega, hk_succ k,
          ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h]
    rw [htail_eq, tsum_nat_eq_even_add_odd hsum_tail]
    have hev : ∑' m : ℕ,
        (ψ (((2 * m / 2 : ℕ) + 1 : ℝ) * Real.pi) +
          ψ (-(((2 * m / 2 : ℕ) + 1 : ℝ) * Real.pi))) =
        ∑' m : ℕ, (ψ (((m : ℝ) + 1) * Real.pi) + ψ (-(((m : ℝ) + 1) * Real.pi))) :=
      tsum_congr fun m ↦ by simp
    have hodd : ∑' m : ℕ,
        (ψ ((((2 * m + 1) / 2 : ℕ) + 1 : ℝ) * Real.pi) +
          ψ (-((((2 * m + 1) / 2 : ℕ) + 1 : ℝ) * Real.pi))) =
        ∑' m : ℕ, (ψ (((m : ℝ) + 1) * Real.pi) + ψ (-(((m : ℝ) + 1) * Real.pi))) :=
      tsum_congr fun m ↦ by rw [show (2 * m + 1) / 2 = m by omega]
    rw [hev, hodd, hseg_sum]
    have hψ0 : ψ 0 = 1 := by simpa [ψ, schwartzWaveFourier_zero] using hint
    rw [hψ0]; norm_num
  have hdisj_val (R : ℝ) : disjointTwoSegments.traceFormulaCutoff R ψ = 2 := by
    rw [traceFormulaCutoff_schwartzWaveFourier, hint, hφ0]
    have hchi : disjointTwoSegments.eulerChar = 2 := by
      rw [eulerChar_def, Fintype.card_prod]; norm_num
    have horb0 : ∑' p : { p : disjointTwoSegments.PeriodicOrbit //
        disjointTwoSegments.orbitLength p ≤ R },
        ((disjointTwoSegments.primLength p.val *
          disjointTwoSegments.scatteringWeight p.val : ℝ) : ℂ) *
          (φ (-disjointTwoSegments.orbitLength p.val) +
            φ (disjointTwoSegments.orbitLength p.val)) = 0 := by
      have hterm (p : { p : disjointTwoSegments.PeriodicOrbit //
          disjointTwoSegments.orbitLength p ≤ R }) :
          ((disjointTwoSegments.primLength p.val *
            disjointTwoSegments.scatteringWeight p.val : ℝ) : ℂ) *
            (φ (-disjointTwoSegments.orbitLength p.val) +
              φ (disjointTwoSegments.orbitLength p.val)) = 0 := by
        obtain ⟨hp1, hp2⟩ := hφ_ge2 _
          (minOrbitLength_disjointTwoSegments ▸ disjointTwoSegments.minOrbitLength_le p.val)
        rw [hp1, hp2, add_zero, mul_zero]
      simp_rw [hterm, tsum_zero]
    rw [hchi, horb0]; norm_num
  have h20 : (2 : ℂ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun R ↦ (hdisj_val R).symm)
      (hdisj_dist ▸ hlim)
  norm_num at h20

/-- **Hypothesis sharpness (standard Kirchhoff vertex conditions vs mixed `D = {false}`)**,
proved under standard Lean axioms: on `segmentGraph 1 zero_lt_one` with mixed Dirichlet--Neumann
conditions `D = {false}`, the compact-support bump identity fails to recover `eulerChar = 1`. -/
theorem exists_mixed_segmentGraph_spectral_ne_eulerChar :
    ∃ φ : 𝓢(ℝ, ℂ),
      Function.support (φ : ℝ → ℂ) ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
      (∫ ℓ : ℝ, φ ℓ) = 1 ∧
      (∑' j : ℕ,
        (schwartzWaveFourier φ
            (Real.sqrt ((segmentGraph 1 zero_lt_one).schrodingerEigval {false} 0 0 j)) +
          schwartzWaveFourier φ
            (-Real.sqrt ((segmentGraph 1 zero_lt_one).schrodingerEigval {false} 0 0 j)))) ≠
        ((segmentGraph 1 zero_lt_one).eulerChar : ℂ) := by
  obtain ⟨φ, hsupp, hint⟩ := exists_bump_schwartz_Icc_quarter
  let ψ : 𝓢(ℝ, ℂ) := schwartzWaveFourier φ
  refine ⟨φ, hsupp, hint, fun hcontra ↦ ?_⟩
  have hφ0 : φ 0 = 0 := Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).1]
  have hφ_ge2 (x : ℝ) (hx : 2 ≤ x) : φ x = 0 ∧ φ (-x) = 0 :=
    ⟨Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).2],
     Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).1]⟩
  have hseg_dist (L : ℝ) (hL : 0 < L) (hL1 : 1 ≤ L) :
      (segmentGraph L hL).kirchhoffSpectralDist ψ = 1 := by
    refine tendsto_nhds_unique (tendsto_traceFormulaCutoff_segmentGraph L hL ψ)
      (tendsto_const_nhds.congr fun R ↦ ?_)
    rw [traceFormulaCutoff_schwartzWaveFourier, eulerChar_segmentGraph, hint, hφ0]
    simp only [Int.cast_one, one_mul, mul_zero, add_zero]
    have horb0 : ∑' p : { p : (segmentGraph L hL).PeriodicOrbit //
        (segmentGraph L hL).orbitLength p ≤ R },
        (((segmentGraph L hL).primLength p.val *
          (segmentGraph L hL).scatteringWeight p.val : ℝ) : ℂ) *
          (φ (-(segmentGraph L hL).orbitLength p.val) +
            φ ((segmentGraph L hL).orbitLength p.val)) = 0 := by
      have hterm (p : { p : (segmentGraph L hL).PeriodicOrbit //
          (segmentGraph L hL).orbitLength p ≤ R }) :
          (((segmentGraph L hL).primLength p.val *
            (segmentGraph L hL).scatteringWeight p.val : ℝ) : ℂ) *
            (φ (-(segmentGraph L hL).orbitLength p.val) +
              φ ((segmentGraph L hL).orbitLength p.val)) = 0 := by
        have hge : 2 ≤ (segmentGraph L hL).orbitLength p.val := by
          have hm := (segmentGraph L hL).minOrbitLength_le p.val
          rw [minOrbitLength_segmentGraph] at hm; linarith
        obtain ⟨hp1, hp2⟩ := hφ_ge2 _ hge
        rw [hp1, hp2, add_zero, mul_zero]
      simp_rw [hterm, tsum_zero]
    rw [horb0, add_zero]
  have h1_dist := hseg_dist 1 zero_lt_one le_rfl
  have h2_dist := hseg_dist 2 (by norm_num) (by norm_num)
  have hψ0 : ψ 0 = 1 := by simpa [ψ, schwartzWaveFourier_zero] using hint
  have hs1 : ∑' m : ℕ, (ψ (((m : ℝ) + 1) * Real.pi) + ψ (-(((m : ℝ) + 1) * Real.pi))) = -1 := by
    have h := (segmentGraph 1 zero_lt_one).kirchhoffSpectralDist_apply_of_isConnected
      (isConnected_segmentGraph 1 zero_lt_one) ψ
    rw [h1_dist, hψ0] at h
    have hk (m : ℕ) : (segmentGraph 1 zero_lt_one).kirchhoffEigenfreq (m + 1) =
        ((m : ℝ) + 1) * Real.pi := by
      rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, segmentGraph_kirchhoff_schrodingerEigval_eq,
        div_one, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
    simp_rw [hk] at h
    linear_combination -h
  have hs2 : ∑' m : ℕ,
      (ψ (((m : ℝ) + 1) * Real.pi / 2) + ψ (-(((m : ℝ) + 1) * Real.pi / 2))) = -1 := by
    have h := (segmentGraph 2 (by norm_num)).kirchhoffSpectralDist_apply_of_isConnected
      (isConnected_segmentGraph 2 (by norm_num)) ψ
    rw [h2_dist, hψ0] at h
    have hk (m : ℕ) : (segmentGraph 2 (by norm_num)).kirchhoffEigenfreq (m + 1) =
        ((m : ℝ) + 1) * Real.pi / 2 := by
      rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, segmentGraph_kirchhoff_schrodingerEigval_eq,
        Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
    simp_rw [hk] at h
    linear_combination -h
  have hsum2 : Summable (fun m : ℕ ↦
      ψ (((m : ℝ) + 1) * Real.pi / 2) + ψ (-(((m : ℝ) + 1) * Real.pi / 2))) := by
    have h := (segmentGraph 2 (by norm_num)).summable_kirchhoffSpectralTerm_succ_of_isConnected
      (isConnected_segmentGraph 2 (by norm_num)) ψ
    refine h.congr fun m ↦ ?_
    have hk : (segmentGraph 2 (by norm_num)).kirchhoffEigenfreq (m + 1) =
        ((m : ℝ) + 1) * Real.pi / 2 := by
      rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, segmentGraph_kirchhoff_schrodingerEigval_eq,
        Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
    rw [hk]
  have hsplit := tsum_nat_eq_even_add_odd hsum2
  have hev_mix : ∑' m : ℕ,
      (ψ ((((2 * m : ℕ) : ℝ) + 1) * Real.pi / 2) +
        ψ (-((((2 * m : ℕ) : ℝ) + 1) * Real.pi / 2))) =
      (segmentGraph 1 zero_lt_one).eulerChar := by
    refine Eq.trans (tsum_congr fun j ↦ ?_) hcontra
    have hrt : Real.sqrt ((segmentGraph 1 zero_lt_one).schrodingerEigval {false} 0 0 j) =
        (((2 * j : ℕ) : ℝ) + 1) * Real.pi / 2 := by
      rw [segmentGraph_mixed_schrodingerEigval_eq, div_one, Real.sqrt_sq (by positivity)]
      push_cast; ring
    rw [hrt]
  have hodd_kirch : ∑' m : ℕ,
      (ψ ((((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi / 2) +
        ψ (-((((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi / 2))) = -1 := by
    refine Eq.trans (tsum_congr fun m ↦ ?_) hs1
    congr 1 <;> [congr 1; congr 1] <;> (push_cast; ring)
  rw [eulerChar_segmentGraph] at hev_mix
  rw [hs2, hev_mix, hodd_kirch] at hsplit
  norm_num at hsplit

end BaseCasesAndSharpness

end MetricGraph
