module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Hilbert Sobolev Spaces on Bounded Intervals

This module establishes the Hilbert-space structure of 1D `L²`-Sobolev spaces
`TauCeti.Wkp mu Omega 2 k`, analyzes the compact embedding `W^{k,2}(a, b) → L²(a, b)` on
bounded open intervals `(a, b)`, and proves a polynomial lower bound on the approximation
numbers of the embedding on `(0, 1)` via trigonometric sine modes:

1. **Parallelogram laws and 1D Hilbert structure**: `‖T‖ = ‖T 1‖` for `T : ℝ →L[ℝ] F` (via
   `ContinuousLinearMap.opNorm_eq_norm_apply_of_finrank_eq_one`) yields the parallelogram law on
   `ℝ →L[ℝ] F`, `TauCeti.IteratedGradient ℝ j`, `Lp F 2 μ`, `TauCeti.WeakDerivStep`,
   `(TauCeti.sobolevStage (mu := mu) (Omega := Omega) (p := 2) j).Space`, and
   `TauCeti.Wkp mu Omega 2 k`, giving the diamond-free `InnerProductSpace ℝ` instance
   `TauCeti.Wkp.instInnerProductSpaceOneD`.
2. **Interval embedding properties**: `Wkp.valueL` has dense range on `(a, b)`
   (`Wkp.denseRange_valueL_interval`), fails to have closed range for `1 ≤ k`
   (`Wkp.not_isClosed_range_valueL_interval`), has an infinite-dimensional domain
   (`Wkp.not_finiteDimensional_interval`), and has strictly positive approximation numbers
   (`Wkp.singularValue_valueL_interval_pos`).
3. **Trigonometric singular-value lower bound on `(0, 1)`**: sine modes `TauCeti.Wkp.sinMode k m`
   with `L²` norm squared `1 / 2` (`m ≥ 1`), Sobolev norm bound `Wkp.norm_sinMode_sq_le`, linear
   independence `Wkp.linearIndependent_sinMode`, singular-value lower bound
   `(√(k + 1))⁻¹ * π ^ (-k) * i ^ (-k) ≤ a_{i-1}(Wkp.valueL ... k)`
   (`Wkp.le_singularValue_valueL_unitInterval`), and concrete `k = 2, m = 1` witnesses.

## Main declarations

* `ContinuousLinearMap.parallelogram_real_dom`: parallelogram inheritance for `ℝ →L[ℝ] F`.
* `MeasureTheory.Lp.parallelogram_of_norm`: parallelogram identity on `Lp F 2 μ`.
* `TauCeti.IteratedGradient.parallelogram_real`, `TauCeti.WeakDerivStep.parallelogram`,
  `TauCeti.SobolevStage.parallelogram_oneD`, `TauCeti.Wkp.parallelogram_oneD`: parallelogram
  identities for 1D iterated gradients, graph steps, stages, and `W^{k,2}`.
* `TauCeti.SobolevStage.instInnerProductSpaceOneD`, `TauCeti.Wkp.instInnerProductSpaceOneD`:
  diamond-safe Hilbert structure on 1D `W^{k,2}`.
* `TauCeti.Wkp.denseRange_valueL_interval`,
  `TauCeti.Wkp.not_finiteDimensional_interval`, `TauCeti.Wkp.not_isClosed_range_valueL_interval`,
  `TauCeti.Wkp.singularValue_valueL_interval_pos`: interval embedding and approximation-number
  positivity.
* `TauCeti.Wkp.sinMode`, `TauCeti.Wkp.value_sinMode_ae`, `TauCeti.Wkp.lowerOrder_sinMode`,
  `TauCeti.Wkp.sinMode_zero_mode`, `TauCeti.Wkp.norm_value_sinMode_sq`,
  `TauCeti.Wkp.norm_sinMode_sq_eq`, `TauCeti.Wkp.norm_sinMode_sq_le`,
  `TauCeti.Wkp.linearIndependent_sinMode`, `TauCeti.Wkp.le_singularValue_valueL_unitInterval`,
  `TauCeti.Wkp.sinMode_two_one_ne_zero`, `TauCeti.Wkp.norm_value_sinMode_two_one_sq`:
  trigonometric singular-value lower bound on `(0, 1)` and concrete witnesses.

## References

* Bernd Hofmann, Peter Mathé, *The degree of ill-posedness of composite linear ill-posed
  problems with focus on the impact of the non-compact Hausdorff moment operator*,
  arXiv:2111.01036 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Real

/-! ### Section 1: Parallelogram inheritance for `ℝ →L[ℝ] F` and `Lp F 2 μ` -/

section ParallelogramHelpers

/-- If `F` satisfies the parallelogram identity, then so does `ℝ →L[ℝ] F`. -/
theorem ContinuousLinearMap.parallelogram_real_dom {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : ∀ x y : F,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖))
    (S T : ℝ →L[ℝ] F) :
    ‖S + T‖ * ‖S + T‖ + ‖S - T‖ * ‖S - T‖ = 2 * (‖S‖ * ‖S‖ + ‖T‖ * ‖T‖) := by
  have h1 (U : ℝ →L[ℝ] F) : ‖U‖ = ‖U 1‖ :=
    ContinuousLinearMap.opNorm_eq_norm_apply_of_finrank_eq_one (Module.finrank_self ℝ) U norm_one
  simp only [h1, add_apply, sub_apply]
  exact hF (S 1) (T 1)

/-- If `F` satisfies the parallelogram identity, then so does `Lp F 2 μ`. -/
theorem MeasureTheory.Lp.parallelogram_of_norm {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F]
    (hF : ∀ x y : F,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖))
    (f g : Lp F 2 μ) :
    ‖f + g‖ * ‖f + g‖ + ‖f - g‖ * ‖f - g‖ = 2 * (‖f‖ * ‖f‖ + ‖g‖ * ‖g‖) := by
  have hsq : ∀ h : Lp F 2 μ, Integrable (fun x ↦ ‖h x‖ ^ 2) μ := fun h ↦
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).1 (Lp.memLp h)
  have hadd : ∫ x, ‖(f + g) x‖ ^ 2 ∂μ = ∫ x, ‖f x + g x‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply]
  have hsub : ∫ x, ‖(f - g) x‖ ^ 2 ∂μ = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]
  have hfadd : Integrable (fun x ↦ ‖f x + g x‖ ^ 2) μ :=
    (hsq (f + g)).congr (by filter_upwards [Lp.coeFn_add f g] with x hx; rw [hx, Pi.add_apply])
  have hfsub : Integrable (fun x ↦ ‖f x - g x‖ ^ 2) μ :=
    (hsq (f - g)).congr (by filter_upwards [Lp.coeFn_sub f g] with x hx; rw [hx, Pi.sub_apply])
  have hpar_pt : ∀ x, ‖f x + g x‖ ^ 2 + ‖f x - g x‖ ^ 2 = 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) :=
    fun x ↦ by simpa only [sq] using hF (f x) (g x)
  calc
    ‖f + g‖ * ‖f + g‖ + ‖f - g‖ * ‖f - g‖
        = ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 := by simp only [sq]
    _ = (∫ x, ‖(f + g) x‖ ^ 2 ∂μ) + ∫ x, ‖(f - g) x‖ ^ 2 ∂μ := by
          rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]
    _ = (∫ x, ‖f x + g x‖ ^ 2 ∂μ) + ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by rw [hadd, hsub]
    _ = ∫ x, (‖f x + g x‖ ^ 2 + ‖f x - g x‖ ^ 2) ∂μ := (integral_add hfadd hfsub).symm
    _ = ∫ x, (2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)) ∂μ := integral_congr_ae (Eventually.of_forall hpar_pt)
    _ = 2 * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, ‖g x‖ ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add (hsq f) (hsq g)]
    _ = 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
          rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]
    _ = 2 * (‖f‖ * ‖f‖ + ‖g‖ * ‖g‖) := by simp only [sq]

end ParallelogramHelpers

namespace TauCeti.IteratedGradient

open TauCeti

/-- Every one-dimensional iterated gradient space `IteratedGradient ℝ j` satisfies the
parallelogram identity. -/
theorem parallelogram_real :
    ∀ (j : ℕ) (x y : IteratedGradient ℝ j),
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖)
  | 0, x, y => parallelogram_law_with_norm_mul ℝ x y
  | j + 1, x, y =>
      ContinuousLinearMap.parallelogram_real_dom (parallelogram_real j) x y

end TauCeti.IteratedGradient

namespace TauCeti.WeakDerivStep

open TauCeti

/-- A weak-derivative graph step at exponent `2` satisfies the parallelogram identity whenever its
base space `X` and operator-valued derivative fibre `E →L[ℝ] F` satisfy the parallelogram
identity. -/
theorem parallelogram {E F X : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {mu : Measure E} [IsFiniteMeasureOnCompacts mu] {Omega : Opens E}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (base : X →L[ℝ] Lp F 2 (mu.restrict Omega))
    (hX : ∀ x y : X, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖))
    (hDF : ∀ S T : E →L[ℝ] F,
      ‖S + T‖ * ‖S + T‖ + ‖S - T‖ * ‖S - T‖ = 2 * (‖S‖ * ‖S‖ + ‖T‖ * ‖T‖))
    (u v : WeakDerivStep mu Omega 2 base) :
    ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖) := by
  have hprev_add : WeakDerivStep.prev base (u + v) =
      WeakDerivStep.prev base u + WeakDerivStep.prev base v :=
    WeakDerivStep.prev_add base u v
  have hprev_sub : WeakDerivStep.prev base (u - v) =
      WeakDerivStep.prev base u - WeakDerivStep.prev base v := by
    rw [← WeakDerivStep.prevL_apply, map_sub, WeakDerivStep.prevL_apply,
      WeakDerivStep.prevL_apply]
  have hderiv_add : WeakDerivStep.weakFDeriv base (u + v) =
      WeakDerivStep.weakFDeriv base u + WeakDerivStep.weakFDeriv base v := by
    rw [← WeakDerivStep.weakFDerivL_apply, map_add, WeakDerivStep.weakFDerivL_apply,
      WeakDerivStep.weakFDerivL_apply]
  have hderiv_sub : WeakDerivStep.weakFDeriv base (u - v) =
      WeakDerivStep.weakFDeriv base u - WeakDerivStep.weakFDeriv base v := by
    rw [← WeakDerivStep.weakFDerivL_apply, map_sub, WeakDerivStep.weakFDerivL_apply,
      WeakDerivStep.weakFDerivL_apply]
  have h1 := WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq base (u + v)
  have h2 := WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq base (u - v)
  have hu := WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq base u
  have hv := WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq base v
  have hXp := hX (WeakDerivStep.prev base u) (WeakDerivStep.prev base v)
  have hFp := MeasureTheory.Lp.parallelogram_of_norm hDF
    (WeakDerivStep.weakFDeriv base u) (WeakDerivStep.weakFDeriv base v)
  simp only [sq] at h1 h2 hu hv
  rw [hprev_add, hderiv_add] at h1
  rw [hprev_sub, hderiv_sub] at h2
  linarith

end TauCeti.WeakDerivStep

namespace TauCeti.SobolevStage

open TauCeti

/-- Every one-dimensional `L²`-Sobolev stage satisfies the parallelogram identity. -/
theorem parallelogram_oneD (mu : Measure ℝ) [mu.IsAddHaarMeasure]
    (Omega : Opens ℝ) :
    ∀ (j : ℕ) (u v : (sobolevStage (mu := mu) (Omega := Omega) (p := 2) j).Space),
      ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖)
  | 0, u, v =>
      @parallelogram_law_with_norm_mul ℝ (W1p mu Omega 2) _ _ _ u v
  | j + 1, u, v =>
      WeakDerivStep.parallelogram
        (sobolevStage (mu := mu) (Omega := Omega) (p := 2) j).iteratedGradientL
        (parallelogram_oneD mu Omega j)
        (ContinuousLinearMap.parallelogram_real_dom (IteratedGradient.parallelogram_real j))
        u v

/-- Diamond-safe `InnerProductSpace ℝ` instance on the one-dimensional `L²`-Sobolev stage
`(sobolevStage 2 j).Space` (scoped under `TauCeti.Wkp.OneDHilbert`). -/
@[instance_reducible, expose] def instInnerProductSpaceOneD
    (mu : Measure ℝ) [mu.IsAddHaarMeasure] (Omega : Opens ℝ) :
    (j : ℕ) → InnerProductSpace ℝ (sobolevStage (mu := mu) (Omega := Omega) (p := 2) j).Space
  | 0 => (inferInstance : InnerProductSpace ℝ (W1p mu Omega 2))
  | j + 1 => InnerProductSpace.ofNorm ℝ (parallelogram_oneD mu Omega (j + 1))

end TauCeti.SobolevStage

namespace TauCeti.Wkp

open TauCeti

/-! ### Section 2: Parallelogram identity and Hilbert-space structure on 1D `Wkp` -/

section OneDHilbert

/-- Every one-dimensional `L²`-Sobolev space `W^{k,2}(Ω, μ)` satisfies the parallelogram
identity. -/
theorem parallelogram_oneD (mu : Measure ℝ) [mu.IsAddHaarMeasure] (Omega : Opens ℝ) :
    ∀ (k : ℕ) (u v : Wkp mu Omega 2 k),
      ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖)
  | 0, u, v => parallelogram_law_with_norm_mul ℝ u v
  | k + 1, u, v => SobolevStage.parallelogram_oneD mu Omega k u v

/-- Diamond-safe `InnerProductSpace ℝ` instance on the one-dimensional `L²`-Sobolev space
`Wkp mu Omega 2 k`, coinciding with the standard `L²` and `W^{1,2}` inner products at `k = 0`
and `k = 1` and induced by `InnerProductSpace.ofNorm` at orders `k + 2`
(scoped under `TauCeti.Wkp.OneDHilbert`). -/
@[instance_reducible, expose] def instInnerProductSpaceOneD
    (mu : Measure ℝ) [mu.IsAddHaarMeasure] (Omega : Opens ℝ) :
    (k : ℕ) → InnerProductSpace ℝ (Wkp mu Omega 2 k)
  | 0 => inferInstance
  | 1 => (inferInstance : InnerProductSpace ℝ (W1p mu Omega 2))
  | k + 2 => InnerProductSpace.ofNorm ℝ (parallelogram_oneD mu Omega (k + 2))

scoped[TauCeti.Wkp.OneDHilbert] attribute [instance]
  SobolevStage.instInnerProductSpaceOneD instInnerProductSpaceOneD

-- Diamond verification checks at `k = 0`, `k = 1`, and `k + 2`.
section DiamondChecks
open scoped TauCeti.Wkp.OneDHilbert
example (mu : Measure ℝ) [mu.IsAddHaarMeasure] (Omega : Opens ℝ) (k : ℕ) :
    (Wkp.instInnerProductSpaceOneD mu Omega k).toNormedSpace =
      (Wkp.instNormedSpace (mu := mu) (Omega := Omega) (p := 2) k) := by
  rcases k with _ | _ | k <;> rfl

example (mu : Measure ℝ) [mu.IsAddHaarMeasure] (Omega : Opens ℝ) :
    (inferInstance : InnerProductSpace ℝ (Wkp mu Omega 2 0)) =
      (inferInstance : InnerProductSpace ℝ (Lp ℝ 2 (mu.restrict Omega))) :=
  rfl

example (mu : Measure ℝ) [mu.IsAddHaarMeasure] (Omega : Opens ℝ) :
    (inferInstance : InnerProductSpace ℝ (Wkp mu Omega 2 1)) =
      (inferInstance : InnerProductSpace ℝ (W1p mu Omega 2)) :=
  rfl
end DiamondChecks

end OneDHilbert

/-! ### Section 3: Bounded interval embedding properties for `Wkp.valueL` -/

section IntervalEmbedding

variable {a b : ℝ}

/-- On a bounded open interval `(a, b)` with `a < b`, the canonical value map
`Wkp.valueL k : W^{k,2}(a, b) →L[ℝ] L²(a, b)` has dense range. -/
theorem denseRange_valueL_interval (hab : a < b) (k : ℕ) :
    DenseRange (Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) k) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let ν : Measure ℝ := volume.restrict (Ω : Set ℝ)
  have hfin : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioo a b
  have hreg : ν.WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top (measure_Ioo_lt_top.ne)
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hL : 0 < b - a := sub_pos.2 hab
  have hsqrt : 0 < Real.sqrt (b - a) := Real.sqrt_pos.2 hL
  have hε3 : (0 : ℝ) < ε / 3 := by positivity
  obtain ⟨g, hg_eLp, hg_mem⟩ := (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le
    (p := 2) (by norm_num) (ENNReal.ofReal_pos.2 hε3).ne'
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b g g.continuous.continuousOn
    (ε / (3 * Real.sqrt (b - a))) (by positivity)
  have hP_cd : ContDiffOn ℝ k (fun x : ℝ ↦ P.eval x) Set.univ := by
    have hcd : ContDiff ℝ k (fun x : ℝ ↦ P.aeval x) := P.contDiff_aeval (𝕜 := ℝ) k
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      hcd.contDiffOn
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
    (p := 2) k isOpen_univ hP_cd isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  refine ⟨Wkp.valueL k u, ⟨u, rfl⟩, ?_⟩
  rw [dist_eq_norm, Wkp.valueL_apply]
  let gLp : Lp ℝ 2 ν := hg_mem.toLp g
  have hfg : ‖f - gLp‖ ≤ ε / 3 := by
    have h1 : (f - gLp : Lp ℝ 2 ν) =ᵐ[ν] fun x ↦ (f : ℝ → ℝ) x - g x := by
      filter_upwards [Lp.coeFn_sub f gLp, hg_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    rw [Lp.norm_def, eLpNorm_congr_ae h1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_eLp).trans_eq (ENNReal.toReal_ofReal hε3.le)
  have hgu : ‖gLp - Wkp.value k u‖ ≤ ε / 3 := by
    have hae : ∀ᵐ x ∂ν, ‖(gLp - Wkp.value k u) x‖ ≤ ε / (3 * Real.sqrt (b - a)) := by
      filter_upwards [Lp.coeFn_sub gLp (Wkp.value k u), hg_mem.coeFn_toLp, hu,
        ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx3 hxI
      rw [hx1, Pi.sub_apply, hx2, hx3, Real.norm_eq_abs, abs_sub_comm]
      exact (hP x (Ioo_subset_Icc_self hxI)).le
    have hbd := Lp.norm_le_of_ae_bound (by positivity) hae
    have hmeas : (measureUnivNNReal ν : ℝ) = b - a := by
      rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
        Opens.coe_mk, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
    have hp2 : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [hmeas, hp2, ← Real.sqrt_eq_rpow] at hbd
    calc
      ‖gLp - Wkp.value k u‖ ≤ Real.sqrt (b - a) * (ε / (3 * Real.sqrt (b - a))) := hbd
      _ = ε / 3 := by field_simp [hsqrt.ne']
  calc
    ‖f - Wkp.value k u‖ = ‖(f - gLp) + (gLp - Wkp.value k u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f - gLp‖ + ‖gLp - Wkp.value k u‖ := norm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hfg hgu
    _ < ε := by linarith

/-- For every `a < b` and `k : ℕ`, the Sobolev space `W^{k,2}(a, b)` is
infinite-dimensional. -/
theorem not_finiteDimensional_interval (hab : a < b) (k : ℕ) :
    ¬ FiniteDimensional ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 k) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hex : ∀ n : ℕ, ∃ u : Wkp volume Ω 2 k,
      (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ x ^ n := fun n ↦
    Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2) k
      isOpen_univ ((contDiff_id.pow n).contDiffOn) isCompact_Icc Ioo_subset_Icc_self
      (subset_univ _)
  choose u hu using hex
  have hli : LinearIndependent ℝ u := by
    refine linearIndependent_iff'.2 fun s c hsum n hn ↦ ?_
    let P : Polynomial ℝ := ∑ m ∈ s, Polynomial.C (c m) * Polynomial.X ^ m
    have hval : Wkp.value k (∑ m ∈ s, c m • u m) = 0 := by
      rw [hsum, ← Wkp.valueL_apply, map_zero]
    have hae : (fun x : ℝ ↦ P.eval x) =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → ℝ) := by
      filter_upwards [Wkp.value_finsetSum_ae k s (fun m ↦ c m • u m),
        (Filter.eventually_all_finset s).2 fun m _ ↦ Lp.coeFn_smul (c m) (Wkp.value k (u m)),
        (Filter.eventually_all_finset s).2 fun m _ ↦ hu m,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x h1 h2 h3 h4
      have h0 : Wkp.value k (∑ m ∈ s, c m • u m) x = 0 := by rw [hval]; exact h4
      rw [h1] at h0
      have hP_eval : P.eval x = ∑ m ∈ s, c m * x ^ m := by
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      have hterm : ∀ m ∈ s, c m * x ^ m = Wkp.value k (c m • u m) x := fun m hm ↦ by
        rw [Wkp.value_smul, h2 m hm, Pi.smul_apply, smul_eq_mul, h3 m hm]
      rw [hP_eval, Finset.sum_congr rfl hterm]
      exact h0
    have heqOn : EqOn (fun x : ℝ ↦ P.eval x) (0 : ℝ → ℝ) (Ioo a b) :=
      Measure.eqOn_open_of_ae_eq hae isOpen_Ioo P.continuous.continuousOn continuousOn_const
    have hP0 : P = 0 := by
      by_contra hne
      obtain ⟨x, hxI, hxR⟩ := (Set.Ioo_infinite hab).exists_notMem_finset P.roots.toFinset
      have hroot : P.IsRoot x := heqOn hxI
      exact hxR (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne).2 hroot))
    have hcoeff : P.coeff n = 0 := by rw [hP0, Polynomial.coeff_zero]
    simpa [P, Polynomial.coeff_X_pow, hn] using hcoeff
  intro hfin
  have hle : Cardinal.aleph0 ≤ Module.rank ℝ (Wkp volume Ω 2 k) := by
    simpa only [Cardinal.mk_nat] using hli.aleph0_le_rank
  exact hle.not_gt (Module.rank_lt_aleph0 ℝ (Wkp volume Ω 2 k))

/-- For `a < b` and `1 ≤ k`, the canonical value projection
`Wkp.valueL k : W^{k,2}(a, b) →L[ℝ] L²(a, b)` does NOT have closed range. -/
theorem not_isClosed_range_valueL_interval (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsClosed (Set.range
      (Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) k)) := by
  intro hclosed
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let T : Wkp volume Ω 2 k →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k
  have hdense : DenseRange T := Wkp.denseRange_valueL_interval hab k
  have hrange : Set.range T = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_range]
  have hsurj : LinearMap.range (T : Wkp volume Ω 2 k →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) =
      ⊤ := by
    rw [LinearMap.range_eq_top]
    exact Set.range_eq_univ.1 hrange
  have hinj : LinearMap.ker (T : Wkp volume Ω 2 k →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) =
      ⊥ :=
    LinearMap.ker_eq_bot.2 (Wkp.valueL_injective (mu := volume) (Omega := Ω) (p := 2) k)
  let e := ContinuousLinearEquiv.ofBijective T hinj hsurj
  have hcomp : IsCompactOperator T :=
    Wkp.isCompactOperator_valueL_interval (p := 2) (by norm_num) hab hk
  have hid : IsCompactOperator (_root_.id : Wkp volume Ω 2 k → Wkp volume Ω 2 k) := by
    have hfun : (_root_.id : Wkp volume Ω 2 k → Wkp volume Ω 2 k) =
        fun x ↦ e.symm (T x) := by
      funext x
      exact (ContinuousLinearEquiv.ofBijective_symm_apply_apply T hinj hsurj x).symm
    rw [hfun]
    exact hcomp.clm_comp e.symm.toContinuousLinearMap
  have : FiniteDimensional ℝ (Wkp volume Ω 2 k) :=
    FiniteDimensional.of_isCompactOperator_id hid
  exact Wkp.not_finiteDimensional_interval hab k this

/-- For every `a < b` and `k, n : ℕ`, the `n`-th approximation number of
`Wkp.valueL k : W^{k,2}(a, b) →L[ℝ] L²(a, b)` is strictly positive. -/
theorem singularValue_valueL_interval_pos (hab : a < b) (k n : ℕ) :
    0 < (Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2) k).singularValue n := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let T : Wkp volume Ω 2 k →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have hrank : T.rank ≤ n := ContinuousLinearMap.singularValue_eq_zero_iff_rank_le.1 h0
  have hinj :
      Function.Injective (T : Wkp volume Ω 2 k →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) :=
    Wkp.valueL_injective (mu := volume) (Omega := Ω) (p := 2) k
  have hrank_eq : Module.rank ℝ (Wkp volume Ω 2 k) = T.rank := by
    rw [LinearMap.rank]
    exact (LinearEquiv.ofInjective _ hinj).rank_eq
  have hlt : Module.rank ℝ (Wkp volume Ω 2 k) < Cardinal.aleph0 := by
    rw [hrank_eq]
    exact hrank.trans_lt (Cardinal.natCast_lt_aleph0)
  have : FiniteDimensional ℝ (Wkp volume Ω 2 k) := Module.rank_lt_aleph0_iff.1 hlt
  exact Wkp.not_finiteDimensional_interval hab k this

end IntervalEmbedding

/-! ### Section 4: Trigonometric modes and singular-value lower bound on `(0, 1)` -/

section UnitIntervalSineModes

open scoped TauCeti.Wkp.OneDHilbert

private noncomputable def ofSmoothUnitAux (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    (k : ℕ) →
      { u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 k //
        (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] f }
  | 0 =>
      have h0 : MemLp f 2 (volume.restrict (Ioo 0 1)) :=
        hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2
      ⟨h0.toLp f, by rw [Wkp.value_zero]; exact h0.coeFn_toLp⟩
  | 1 =>
      have h0 : MemLp f 2 (volume.restrict (Ioo 0 1)) :=
        hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2
      have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
      have hg_cont : Continuous (gradient f) :=
        (InnerProductSpace.toDual ℝ ℝ).symm.continuous.comp (h1.continuous_fderiv one_ne_zero)
      have hg : MemLp (gradient f) 2 (volume.restrict (Ioo 0 1)) :=
        hg_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2
      have hweak : HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (h0.toLp f)
          (fun x ↦ innerSL ℝ (hg.toLp (gradient f) x)) := by
        have hcl : HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f (fderiv ℝ f) :=
          hasWeakFDerivOn_of_differentiableOn
            ((h1.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn measurableSet_Ioo)
            fun x _ ↦ (h1.differentiable one_ne_zero x)
        refine (hcl.congr_ae h0.coeFn_toLp.symm).congr_ae_deriv ?_
        filter_upwards [hg.coeFn_toLp] with x hx
        refine ContinuousLinearMap.ext fun v ↦ ?_
        rw [hx, innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
      let u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1 :=
        W1p.mk (h0.toLp f) (hg.toLp (gradient f)) hweak
      ⟨u, by rw [Wkp.value_one]; change (W1p.value (W1p.mk _ _ hweak) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 1)] f; rw [W1p.value_mk]; exact h0.coeFn_toLp⟩
  | k + 2 =>
      let prev := ofSmoothUnitAux f hf (k + 1)
      have hs : ContDiff ℝ 1 (iteratedGradientChain f k) := by
        rw [contDiff_iff_contDiffAt]
        intro x
        exact contDiffAt_iteratedGradientChain hf.contDiffAt k (by simp)
      have hc : Continuous (iteratedGradientChain f (k + 1)) := by
        rw [iteratedGradientChain_succ]
        exact hs.continuous_fderiv one_ne_zero
      have hD : MemLp (iteratedGradientChain f (k + 1)) 2 (volume.restrict (Ioo 0 1)) :=
        hc.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2
      have hweak : HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (Wkp.iteratedGradient k prev.val) (hD.toLp (iteratedGradientChain f (k + 1))) := by
        have hcl : HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
            (iteratedGradientChain f k) (iteratedGradientChain f (k + 1)) := by
          rw [iteratedGradientChain_succ]
          exact hasWeakFDerivOn_of_differentiableOn
            ((hs.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn measurableSet_Ioo)
            fun x _ ↦ hs.differentiable one_ne_zero x
        have hgi := Wkp.iteratedGradient_ae_eq_of_contDiffOn k prev.val (hf.of_le le_top).contDiffOn
          prev.property
        exact (hcl.congr_ae hgi.symm).congr_ae_deriv hD.coeFn_toLp.symm
      ⟨Wkp.mk k prev.val (hD.toLp (iteratedGradientChain f (k + 1))) hweak, by
        rw [Wkp.value_mk]; exact prev.property⟩

/-- Canonical sine mode `t ↦ sin (m * π * t)` in `W^{k,2}(0, 1)`. -/
def sinMode (k m : ℕ) : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 k :=
  (ofSmoothUnitAux (fun t ↦ Real.sin ((m : ℝ) * Real.pi * t)) (by fun_prop) k).val

/-- Almost everywhere on `(0, 1)`, the `L²` value of `Wkp.sinMode k m` equals
`t ↦ Real.sin ((m : ℝ) * Real.pi * t)`. -/
theorem value_sinMode_ae (k m : ℕ) :
    (Wkp.value k (Wkp.sinMode k m) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) :=
  (ofSmoothUnitAux (fun t ↦ Real.sin ((m : ℝ) * Real.pi * t)) (by fun_prop) k).property

/-- Forgetting the highest weak derivative of `Wkp.sinMode (k + 1) m` yields `Wkp.sinMode k m`. -/
@[simp]
theorem lowerOrder_sinMode (k m : ℕ) :
    Wkp.lowerOrder k (Wkp.sinMode (k + 1) m) = Wkp.sinMode k m := by
  apply Wkp.ext k
  rw [← Wkp.value_succ]
  exact Lp.ext ((Wkp.value_sinMode_ae (k + 1) m).trans (Wkp.value_sinMode_ae k m).symm)

/-- The zeroth sine mode vanishes identically. -/
@[simp]
theorem sinMode_zero_mode (k : ℕ) : Wkp.sinMode k 0 = 0 := by
  apply Wkp.ext k
  apply Lp.ext
  have hval0 : (Wkp.value k (0 : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 k) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 1)] (0 : ℝ → ℝ) := by
    rw [← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  filter_upwards [Wkp.value_sinMode_ae k 0, hval0] with t ht h0
  rw [ht, h0]
  simp

private lemma integral_cos_int_mul_pi_unit (d : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos ((d : ℝ) * Real.pi * t) = if d = 0 then 1 else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · simp only [hd, ↓reduceIte]
    set c : ℝ := (d : ℝ) * Real.pi
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hd) Real.pi_ne_zero
    have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := Real.cos) c
    have hmul : (c * ∫ t in (0 : ℝ)..1, Real.cos ((d : ℝ) * Real.pi * t)) = 0 := by
      have h1 : (∫ t in (0 : ℝ)..1, Real.cos ((d : ℝ) * Real.pi * t)) =
          ∫ t in (0 : ℝ)..1, Real.cos (c * t) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [c, mul_assoc]
      rw [h1, hcomp, mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero]
      exact Real.sin_int_mul_pi d
    exact (mul_eq_zero.1 hmul).resolve_left hc

private lemma integral_cos_diff_add_unit (s : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1,
      (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
        s * Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * Real.pi * t)) / 2 =
      if m = n then 1 / 2 else 0 := by
  have hc1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hc2 : IntervalIntegrable
      (fun t : ℝ ↦ s * Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * Real.pi * t)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_const_mul, integral_cos_int_mul_pi_unit ((m : ℤ) - n),
    integral_cos_int_mul_pi_unit ((m : ℤ) + n)]
  have hsum_ne : (m : ℤ) + n ≠ 0 := by omega
  have hdiff_iff : (m : ℤ) - n = 0 ↔ m = n := by omega
  by_cases hmn : m = n
  · subst hmn
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  · have hd : (m : ℤ) - n ≠ 0 := fun h ↦ hmn (hdiff_iff.1 h)
    simp [hmn, hd, hsum_ne]

private lemma integral_sin_mul_sin_unit {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * t) * Real.sin ((n : ℝ) * Real.pi * t) =
      if m = n then 1 / 2 else 0 := by
  have hrewrite :
      (fun t : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * t) * Real.sin ((n : ℝ) * Real.pi * t)) =
      fun t : ℝ ↦
        (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
          (-1 : ℝ) * Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * Real.pi * t)) / 2 := by
    ext t
    have h2 := Real.two_mul_sin_mul_sin ((m : ℝ) * Real.pi * t) ((n : ℝ) * Real.pi * t)
    have h1 : (m : ℝ) * Real.pi * t - (n : ℝ) * Real.pi * t =
        (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    have h3 : (m : ℝ) * Real.pi * t + (n : ℝ) * Real.pi * t =
        (((m : ℤ) + n : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    rw [h1, h3] at h2
    linarith
  rw [hrewrite]
  exact integral_cos_diff_add_unit (-1) hm hn

private lemma integral_cos_mul_cos_unit {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) * Real.cos ((n : ℝ) * Real.pi * t) =
      if m = n then 1 / 2 else 0 := by
  have hrewrite :
      (fun t : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * t) * Real.cos ((n : ℝ) * Real.pi * t)) =
      fun t : ℝ ↦
        (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t) +
          (1 : ℝ) * Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * Real.pi * t)) / 2 := by
    ext t
    have h2 := Real.two_mul_cos_mul_cos ((m : ℝ) * Real.pi * t) ((n : ℝ) * Real.pi * t)
    have h1 : (m : ℝ) * Real.pi * t - (n : ℝ) * Real.pi * t =
        (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    have h3 : (m : ℝ) * Real.pi * t + (n : ℝ) * Real.pi * t =
        (((m : ℤ) + n : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    rw [h1, h3] at h2
    linarith
  rw [hrewrite]
  exact integral_cos_diff_add_unit 1 hm hn

private lemma integral_sum_mul_sq_unit {n : ℕ} (b : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (hcont : ∀ l, Continuous (φ l))
    (horth : ∀ l₁ l₂, ∫ t in (0 : ℝ)..1, φ l₁ t * φ l₂ t = if l₁ = l₂ then 1 / 2 else 0) :
    ∫ t in (0 : ℝ)..1, (∑ l : Fin n, b l * φ l t) ^ 2 = (1 / 2 : ℝ) * ∑ l : Fin n, b l ^ 2 := by
  have hexp : (fun t ↦ (∑ l : Fin n, b l * φ l t) ^ 2) =
      fun t ↦ ∑ l₁ : Fin n, ∑ l₂ : Fin n, (b l₁ * b l₂) * (φ l₁ t * φ l₂ t) := by
    ext t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    ring
  have hint₁ : ∀ l₁ ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
      (fun t ↦ ∑ l₂ : Fin n, (b l₁ * b l₂) * (φ l₁ t * φ l₂ t)) volume 0 1 := fun l₁ _ ↦
    Continuous.intervalIntegrable
      (continuous_finsetSum _ fun l₂ _ ↦ continuous_const.mul ((hcont l₁).mul (hcont l₂))) 0 1
  rw [hexp, intervalIntegral.integral_finsetSum hint₁]
  have hinner : ∀ l₁ : Fin n,
      (∫ t in (0 : ℝ)..1, ∑ l₂ : Fin n, (b l₁ * b l₂) * (φ l₁ t * φ l₂ t)) =
        (1 / 2 : ℝ) * b l₁ ^ 2 := fun l₁ ↦ by
    have hint₂ : ∀ l₂ ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
        (fun t ↦ (b l₁ * b l₂) * (φ l₁ t * φ l₂ t)) volume 0 1 := fun l₂ _ ↦
      Continuous.intervalIntegrable (continuous_const.mul ((hcont l₁).mul (hcont l₂))) 0 1
    rw [intervalIntegral.integral_finsetSum hint₂]
    have hterm : ∀ l₂ : Fin n,
        (∫ t in (0 : ℝ)..1, (b l₁ * b l₂) * (φ l₁ t * φ l₂ t)) =
          if l₁ = l₂ then (1 / 2 : ℝ) * b l₁ ^ 2 else 0 := fun l₂ ↦ by
      rw [intervalIntegral.integral_const_mul, horth l₁ l₂]
      split_ifs with h
      · subst h; ring
      · simp
    simp_rw [hterm]
    simp
  simp_rw [hinner, ← Finset.mul_sum]

private lemma iteratedDeriv_sin_mul_parity (c : ℝ) (r : ℕ) :
    (iteratedDeriv (2 * r) (fun s ↦ Real.sin (c * s)) =
      fun s ↦ (-1 : ℝ) ^ r * c ^ (2 * r) * Real.sin (c * s)) ∧
    (iteratedDeriv (2 * r + 1) (fun s ↦ Real.sin (c * s)) =
      fun s ↦ (-1 : ℝ) ^ r * c ^ (2 * r + 1) * Real.cos (c * s)) := by
  induction r with
  | zero =>
      refine ⟨by ext s; simp, ?_⟩
      ext s
      rw [iteratedDeriv_one]
      have hd : HasDerivAt (fun t ↦ Real.sin (c * t)) (Real.cos (c * s) * c) s := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (c * s)).comp s ((hasDerivAt_id s).const_mul c)
      rw [hd.deriv]
      ring
  | succ r ih =>
      have heven : iteratedDeriv (2 * (r + 1)) (fun s ↦ Real.sin (c * s)) =
          fun s ↦ (-1 : ℝ) ^ (r + 1) * c ^ (2 * (r + 1)) * Real.sin (c * s) := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, iteratedDeriv_succ, ih.2]
        ext s
        have hd : HasDerivAt (fun t ↦ (-1 : ℝ) ^ r * c ^ (2 * r + 1) * Real.cos (c * t))
            ((-1 : ℝ) ^ r * c ^ (2 * r + 1) * (-Real.sin (c * s) * c)) s := by
          simpa only [Function.comp_def, mul_one] using
            ((Real.hasDerivAt_cos (c * s)).comp s
              ((hasDerivAt_id s).const_mul c)).const_mul ((-1 : ℝ) ^ r * c ^ (2 * r + 1))
        rw [hd.deriv]
        ring
      refine ⟨heven, ?_⟩
      rw [iteratedDeriv_succ, heven]
      ext s
      have hd : HasDerivAt (fun t ↦ (-1 : ℝ) ^ (r + 1) * c ^ (2 * (r + 1)) * Real.sin (c * t))
          ((-1 : ℝ) ^ (r + 1) * c ^ (2 * (r + 1)) * (Real.cos (c * s) * c)) s := by
        simpa only [Function.comp_def, mul_one] using
          ((Real.hasDerivAt_sin (c * s)).comp s
            ((hasDerivAt_id s).const_mul c)).const_mul ((-1 : ℝ) ^ (r + 1) * c ^ (2 * (r + 1)))
      rw [hd.deriv]
      ring

private lemma sq_neg_one_pow_mul (a c : ℝ) (q r : ℕ) :
    (a * (-1 : ℝ) ^ q * c ^ r) ^ 2 = a ^ 2 * c ^ (2 * r) := by
  have hneg : ((-1 : ℝ) ^ q) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    (a * (-1 : ℝ) ^ q * c ^ r) ^ 2 = a ^ 2 * ((-1 : ℝ) ^ q) ^ 2 * (c ^ r) ^ 2 := by ring
    _ = a ^ 2 * c ^ (2 * r) := by rw [hneg, mul_one, ← pow_mul, mul_comm r 2]

private lemma integral_iteratedDeriv_sinSum_sq (n : ℕ) (a : Fin n → ℝ) (r : ℕ) :
    ∫ t in (0 : ℝ)..1,
        (iteratedDeriv r (fun s ↦ ∑ l : Fin n, a l * Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * s))
          t) ^ 2 =
      (1 / 2 : ℝ) * ∑ l : Fin n, a l ^ 2 * (((l.val + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) := by
  let f : ℝ → ℝ := fun s ↦ ∑ l : Fin n, a l * Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * s)
  have hlin : ∀ t : ℝ, iteratedDeriv r f t =
      ∑ l : Fin n, a l * iteratedDeriv r
        (fun s ↦ Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * s)) t := fun t ↦ by
    have hsum := iteratedDeriv_fun_sum (I := Finset.univ)
      (f := fun l s ↦ a l * Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * s))
      (n := r) (x := t) fun l _ ↦ by fun_prop
    simp only [f]
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact iteratedDeriv_const_mul_field (a l)
      (fun s ↦ Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * s))
  rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
  · let b : Fin n → ℝ := fun l ↦
      a l * (-1 : ℝ) ^ q * (((l.val + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * q)
    have hfn : (fun t ↦ (iteratedDeriv (2 * q) f t) ^ 2) =
        fun t ↦ (∑ l : Fin n, b l * Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * t)) ^ 2 := by
      ext t
      rw [hlin t]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [(iteratedDeriv_sin_mul_parity (((l.val + 1 : ℕ) : ℝ) * Real.pi) q).1]
      dsimp only [b]; ring
    rw [hfn, integral_sum_mul_sq_unit b _ (fun l ↦ by fun_prop) fun l₁ l₂ ↦ by
      rw [integral_sin_mul_sin_unit (Nat.succ_pos l₁.val) (Nat.succ_pos l₂.val)]
      congr 1
      exact propext
        ⟨fun h ↦ Fin.ext (Nat.succ.inj h), fun h ↦ congrArg (fun x : Fin n ↦ x.val + 1) h⟩]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ sq_neg_one_pow_mul _ _ q (2 * q)
  · let b : Fin n → ℝ := fun l ↦
      a l * (-1 : ℝ) ^ q * (((l.val + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * q + 1)
    have hfn : (fun t ↦ (iteratedDeriv (2 * q + 1) f t) ^ 2) =
        fun t ↦ (∑ l : Fin n, b l * Real.cos (((l.val + 1 : ℕ) : ℝ) * Real.pi * t)) ^ 2 := by
      ext t
      rw [hlin t]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [(iteratedDeriv_sin_mul_parity (((l.val + 1 : ℕ) : ℝ) * Real.pi) q).2]
      dsimp only [b]; ring
    rw [hfn, integral_sum_mul_sq_unit b _ (fun l ↦ by fun_prop) fun l₁ l₂ ↦ by
      rw [integral_cos_mul_cos_unit (Nat.succ_pos l₁.val) (Nat.succ_pos l₂.val)]
      congr 1
      exact propext
        ⟨fun h ↦ Fin.ext (Nat.succ.inj h), fun h ↦ congrArg (fun x : Fin n ↦ x.val + 1) h⟩]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ sq_neg_one_pow_mul _ _ q (2 * q + 1)

private lemma norm_value_sq_eq_integral_unit {k : ℕ}
    (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 k) {g : ℝ → ℝ}
    (hu : (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] g) :
    ‖Wkp.value k u‖ ^ 2 = ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value k u)]
  change ∫ x in Ioo (0 : ℝ) 1, ‖(Wkp.value k u : ℝ → ℝ) x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (g t) ^ 2
  rw [MeasureTheory.integral_congr_ae (hu.mono fun t ht ↦ by rw [ht, Real.norm_eq_abs, sq_abs]),
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private lemma norm_sq_eq_sum_integral_iteratedDeriv_sq_unit :
    ∀ (k : ℕ) (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 k) {g : ℝ → ℝ},
      ContDiff ℝ ⊤ g →
      (Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] g →
      ‖u‖ ^ 2 = ∑ r ∈ Finset.range (k + 1), ∫ t in (0 : ℝ)..1, (iteratedDeriv r g t) ^ 2
  | 0, u, g, _, hu => by
      have h0 : ‖u‖ ^ 2 = ‖Wkp.value 0 u‖ ^ 2 := by rw [Wkp.value_zero]
      rw [h0, norm_value_sq_eq_integral_unit u hu, Finset.sum_range_one]
      simp [iteratedDeriv_zero]
  | k + 1, u, g, hg, hu => by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u]
      have hlow := norm_sq_eq_sum_integral_iteratedDeriv_sq_unit k (Wkp.lowerOrder k u) hg
        (by simpa only [← Wkp.value_succ] using hu)
      have hgrad_ae := Wkp.iteratedGradient_ae_eq_of_contDiffOn k u (hg.of_le le_top).contDiffOn hu
      have hgrad_sq : ‖Wkp.iteratedGradient k u‖ ^ 2 =
          ∫ t in (0 : ℝ)..1, (iteratedDeriv (k + 1) g t) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradient k u)]
        have hae : (fun t ↦ ‖Wkp.iteratedGradient k u t‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 1)]
            fun t ↦ (iteratedDeriv (k + 1) g t) ^ 2 := by
          filter_upwards [hgrad_ae] with t ht
          rw [ht, norm_iteratedGradientChain, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            Real.norm_eq_abs, sq_abs]
        change ∫ x in Ioo (0 : ℝ) 1, ‖Wkp.iteratedGradient k u x‖ ^ 2 =
          ∫ t in (0 : ℝ)..1, iteratedDeriv (k + 1) g t ^ 2
        rw [MeasureTheory.integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      rw [hlow, hgrad_sq, ← Finset.sum_range_succ]

/-- For `1 ≤ m`, the `L²(0, 1)` norm squared of `Wkp.sinMode k m` equals `1 / 2`. -/
theorem norm_value_sinMode_sq (k m : ℕ) (hm : 1 ≤ m) :
    ‖Wkp.value k (Wkp.sinMode k m)‖ ^ 2 = 1 / 2 := by
  rw [norm_value_sq_eq_integral_unit (Wkp.sinMode k m) (Wkp.value_sinMode_ae k m)]
  simpa only [sq, ↓reduceIte] using integral_sin_mul_sin_unit hm hm

/-- For `1 ≤ m`, the squared `W^{k,2}(0, 1)` norm of `Wkp.sinMode k m` equals
`(1 / 2) * ∑ j ∈ Finset.range (k + 1), (m * π) ^ (2 * j)`. -/
theorem norm_sinMode_sq_eq (k m : ℕ) (hm : 1 ≤ m) :
    ‖Wkp.sinMode k m‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), ((m : ℝ) * Real.pi) ^ (2 * j) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let a : Fin (p + 1) → ℝ := fun l ↦ if l = Fin.last p then 1 else 0
  let f : ℝ → ℝ :=
    fun s ↦ ∑ l : Fin (p + 1), a l * Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * s)
  have hf_eq : f = fun s ↦ Real.sin (((p + 1 : ℕ) : ℝ) * Real.pi * s) := by
    ext s
    simp [f, a]
  rw [norm_sq_eq_sum_integral_iteratedDeriv_sq_unit k (Wkp.sinMode k (p + 1)) (by fun_prop)
    (Wkp.value_sinMode_ae k (p + 1))]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      (∫ t in (0 : ℝ)..1,
        (iteratedDeriv r (fun s ↦ Real.sin (((p + 1 : ℕ) : ℝ) * Real.pi * s)) t) ^ 2) =
        (1 / 2 : ℝ) * (((p + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) := fun r _ ↦ by
    rw [← hf_eq, integral_iteratedDeriv_sinSum_sq (p + 1) a r]
    simp [a]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- For every `k, m : ℕ`, the squared `W^{k,2}(0, 1)` norm of `Wkp.sinMode k m` is bounded above
by `((k + 1) / 2) * (m * π) ^ (2 * k)`. -/
theorem norm_sinMode_sq_le (k m : ℕ) :
    ‖Wkp.sinMode k m‖ ^ 2 ≤ ((k : ℝ) + 1) / 2 * ((m : ℝ) * Real.pi) ^ (2 * k) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Wkp.sinMode_zero_mode, norm_zero, zero_pow two_ne_zero]
    positivity
  · rw [Wkp.norm_sinMode_sq_eq k m hm]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) * Real.pi := by
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (by linarith [Real.two_le_pi])
      exact one_le_mul_of_one_le_of_one_le h1 hpi
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ((m : ℝ) * Real.pi) ^ (2 * j) ≤ ((m : ℝ) * Real.pi) ^ (2 * k) := fun j hj ↦
      pow_le_pow_right₀ hm1 (by have := Finset.mem_range.1 hj; omega)
    have hsum : (∑ j ∈ Finset.range (k + 1), ((m : ℝ) * Real.pi) ^ (2 * j)) ≤
        ((k : ℝ) + 1) * ((m : ℝ) * Real.pi) ^ (2 * k) := by
      calc
        ∑ j ∈ Finset.range (k + 1), ((m : ℝ) * Real.pi) ^ (2 * j)
            ≤ ∑ _j ∈ Finset.range (k + 1), ((m : ℝ) * Real.pi) ^ (2 * k) :=
          Finset.sum_le_sum hterm
        _ = ((k : ℝ) + 1) * ((m : ℝ) * Real.pi) ^ (2 * k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / 2)]

private lemma value_sinSum_ae (k i : ℕ) (a : Fin i → ℝ) :
    (Wkp.value k (∑ l : Fin i, a l • Wkp.sinMode k (l.val + 1)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 1)]
      fun s ↦ ∑ l : Fin i, a l * Real.sin (((l.val + 1 : ℕ) : ℝ) * Real.pi * s) := by
  filter_upwards [Wkp.value_finsetSum_ae k Finset.univ (fun l ↦ a l • Wkp.sinMode k (l.val + 1)),
    (Filter.eventually_all_finset Finset.univ).2
      (fun (l : Fin i) _ ↦ Lp.coeFn_smul (a l) (Wkp.value k (Wkp.sinMode k (l.val + 1)))),
    (Filter.eventually_all_finset Finset.univ).2
      (fun (l : Fin i) _ ↦ Wkp.value_sinMode_ae k (l.val + 1))] with t h1 h2 h3
  rw [h1]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Wkp.value_smul, h2 l hl, Pi.smul_apply, smul_eq_mul, h3 l hl]

private lemma norm_value_sinSum_sq (k i : ℕ) (a : Fin i → ℝ) :
    ‖Wkp.value k (∑ l : Fin i, a l • Wkp.sinMode k (l.val + 1))‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ l : Fin i, a l ^ 2 := by
  rw [norm_value_sq_eq_integral_unit _ (value_sinSum_ae k i a)]
  exact integral_sum_mul_sq_unit a _ (fun l ↦ by fun_prop) fun l₁ l₂ ↦ by
    rw [integral_sin_mul_sin_unit (Nat.succ_pos l₁.val) (Nat.succ_pos l₂.val)]
    congr 1
    exact propext ⟨fun h ↦ Fin.ext (Nat.succ.inj h), fun h ↦ congrArg (fun x : Fin i ↦ x.val + 1) h⟩

/-- The first `i` sine modes `m = 1, ..., i` are linearly independent in `W^{k,2}(0, 1)`. -/
theorem linearIndependent_sinMode (k i : ℕ) :
    LinearIndependent ℝ (fun l : Fin i ↦ Wkp.sinMode k (l.val + 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have hval0 : ‖Wkp.value k (∑ j : Fin i, a j • Wkp.sinMode k (j.val + 1))‖ ^ 2 = 0 := by
    rw [ha, ← Wkp.valueL_apply, map_zero, norm_zero, zero_pow two_ne_zero]
  rw [norm_value_sinSum_sq] at hval0
  have hsum0 : ∑ j : Fin i, a j ^ 2 = 0 := by linarith
  have hsq0 : a l ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).1 hsum0 l (Finset.mem_univ l)
  exact sq_eq_zero_iff.1 hsq0

/-- **Polynomial lower bound on the approximation numbers of `W^{k,2}(0, 1) → L²(0, 1)`.**
For every `k : ℕ` and `1 ≤ i`,
`(Real.sqrt (k + 1))⁻¹ * Real.pi ^ (-k) * i ^ (-k) ≤ a_{i-1}(Wkp.valueL ... k)`. -/
theorem le_singularValue_valueL_unitInterval (k i : ℕ) (hi : 1 ≤ i) :
    (Real.sqrt ((k : ℝ) + 1))⁻¹ * Real.pi ^ (-(k : ℤ)) * (i : ℝ) ^ (-(k : ℤ)) ≤
      ((Wkp.valueL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := 2) k).singularValue (i - 1) : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hi)
  have hsub : n + 1 - 1 = n := Nat.succ_sub_one n
  rw [hsub]
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let T := Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k
  let v : Fin (n + 1) → Wkp volume Ω 2 k := fun l ↦ Wkp.sinMode k (l.val + 1)
  let c₀ : ℝ :=
    (Real.sqrt ((k : ℝ) + 1))⁻¹ * Real.pi ^ (-(k : ℤ)) * ((n + 1 : ℕ) : ℝ) ^ (-(k : ℤ))
  refine T.le_singularValue_of_linearIndependent (Wkp.linearIndependent_sinMode k (n + 1)) ?_
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← ha]
  have hnorm_x :
      ‖∑ l : Fin (n + 1), a l • v l‖ ^ 2 =
        ∑ r ∈ Finset.range (k + 1),
          (1 / 2 : ℝ) * ∑ l : Fin (n + 1), a l ^ 2 * (((l.val +
              1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) := by
    rw [norm_sq_eq_sum_integral_iteratedDeriv_sq_unit k _ (by fun_prop)
      (value_sinSum_ae k (n + 1) a)]
    refine Finset.sum_congr rfl fun r _ ↦ integral_iteratedDeriv_sinSum_sq (n + 1) a r
  have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (by linarith [Real.two_le_pi])
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.pi := by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact one_le_mul_of_one_le_of_one_le h1 hpi
  have hle_inner : ∀ r ∈ Finset.range (k + 1),
      (1 / 2 : ℝ) * ∑ l : Fin (n + 1), a l ^ 2 * (((l.val + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) ≤
        (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * k) * ((1 / 2 : ℝ) * ∑ l : Fin (n + 1), a l ^ 2) := by
    intro r hr
    have hle_l : ∀ l ∈ Finset.univ,
        a l ^ 2 * (((l.val + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) ≤
          a l ^ 2 * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * k) := fun l _ ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc
        (((l.val + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r)
            ≤ (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r) := by
              refine pow_le_pow_left₀ (by positivity) ?_ _
              gcongr
              exact_mod_cast Nat.le_of_lt_succ l.isLt
        _ ≤ (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * k) :=
            pow_le_pow_right₀ hn1 (by have := Finset.mem_range.1 hr; omega)
    calc
      (1 / 2 : ℝ) * ∑ l : Fin (n + 1), a l ^ 2 * (((l.val + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * r)
          ≤ (1 / 2 : ℝ) * ∑ l : Fin (n + 1), a l ^ 2 * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle_l) (by positivity)
      _ = (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * k) * ((1 / 2 : ℝ) * ∑ l : Fin (n + 1), a l ^ 2) := by
            rw [← Finset.sum_mul]
            ring
  have hval_sq : ‖T (∑ l : Fin (n + 1), a l • v l)‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ l : Fin (n + 1), a l ^ 2 := by
    simpa only [T, Wkp.valueL_apply] using norm_value_sinSum_sq k (n + 1) a
  have hnorm_sq : ‖∑ l : Fin (n + 1), a l • v l‖ ^ 2 ≤
      ((k : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * k) *
        ‖T (∑ l : Fin (n + 1), a l • v l)‖ ^ 2 := by
    rw [hnorm_x, hval_sq]
    refine (Finset.sum_le_sum hle_inner).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hsq_rhs :
      ((k : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * k) *
          ‖T (∑ l : Fin (n + 1), a l • v l)‖ ^ 2 =
        (Real.sqrt ((k : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ k *
          ‖T (∑ l : Fin (n + 1), a l • v l)‖) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt hk1, ← pow_mul]; ring
  have hnorm_le : ‖∑ l : Fin (n + 1), a l • v l‖ ≤
      Real.sqrt ((k : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ k *
        ‖T (∑ l : Fin (n + 1), a l • v l)‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hnorm_sq.trans_eq hsq_rhs)
  have hmul := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ c₀)
  have hsimp : c₀ * (Real.sqrt ((k : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ k *
      ‖T (∑ l : Fin (n + 1), a l • v l)‖) = ‖T (∑ l : Fin (n + 1), a l • v l)‖ := by
    dsimp only [c₀]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow]
    field_simp [(Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne', Real.pi_ne_zero]
  exact hmul.trans_eq hsimp

/-- Concrete witness: the second-order first sine mode `Wkp.sinMode 2 1` is nonzero in
`W^{2,2}(0, 1)`. -/
theorem sinMode_two_one_ne_zero : Wkp.sinMode 2 1 ≠ 0 := by
  intro h0
  have hval := Wkp.norm_value_sinMode_sq 2 1 le_rfl
  rw [h0, ← Wkp.valueL_apply, map_zero, norm_zero, zero_pow two_ne_zero] at hval
  norm_num at hval

/-- Concrete witness: the squared `L²(0, 1)` norm of `Wkp.sinMode 2 1` equals `1 / 2`. -/
theorem norm_value_sinMode_two_one_sq : ‖Wkp.value 2 (Wkp.sinMode 2 1)‖ ^ 2 = 1 / 2 :=
  Wkp.norm_value_sinMode_sq 2 1 le_rfl

end UnitIntervalSineModes

end TauCeti.Wkp
