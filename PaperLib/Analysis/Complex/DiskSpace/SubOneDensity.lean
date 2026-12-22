/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.SubOne
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Contractive Inclusions, Sub-Unit Polynomial Density, Power Sharpness, and $H^\infty$ Non-Density

This module completes the structural theory of the disc Hardy F-spaces
`Complex.DiskHardyFSpace p` ($0 < p < \infty$) across the full sub-unit and Banach spectrum and
contrasts polynomial density in $H^p(\mathbb{D})$ ($0 < p < \infty$) with polynomial non-density
in $H^\infty(\mathbb{D})$:

1. **Continuous contractive inclusions (`0 < p ≤ q < ∞`)**: Jensen monotonicity of normalized
   radial means `radialMean_rpow_le_of_le`, the contractive continuous linear inclusion
   `toSmaller : DiskHardyFSpace q →L[ℂ] DiskHardyFSpace p`, and the contractive embedding
   `ofHInfty : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] DiskHardyFSpace p`.
2. **Generalized Riesz square-root factorization & polynomial density (`0 < p < ∞`)**:
   Cauchy–Schwarz radial product bound `radialMean_mul_le`, Riesz–Blaschke–Montel square-root
   factorization `exists_riesz_sqrt_factorization` in `DiskHardyFSpace (2 * p)` for all `0 < p`,
   dyadic bootstrap proof of strong radial dilation convergence `tendsto_radDil` for all
   `0 < p < ∞`, and polynomial density `radDil_mem_closure_span_monomial`,
   `mem_closure_span_monomial_of_continuousOn`, and `dense_span_monomial`.
3. **Power functions `(1 - z) ^ (-s)` and critical sharpness (`0 < p < ∞`)**:
   exponent-rescaling equivalence `satisfiesHardyBound_one_sub_cpow_iff`, `powerSubOne` for
   `s.re < 1 / p`, `powerSubOne_apply_of_mem`, and critical-exponent non-membership
   `not_satisfiesHardyBound_powerSubOne` at `s = 1 / p`.
4. **Non-density of polynomials in $H^\infty(\mathbb{D})$**: the polynomial evaluation algebra
   homomorphism `polynomialToHInfty`, the canonical atomic singular inner function
   `singularInnerExp` representing $z \mapsto \exp((z + 1) / (z - 1))$, and Cayley-oscillation
   proofs of `not_mem_closure_range_polynomialToHInfty`, `not_dense_range_polynomialToHInfty`, and
   `not_dense_span_hInftyCoord_pow`.

## Main declarations

- `Complex.DiskHardyFSpace.radialMean_rpow_le_of_le`,
  `Complex.DiskHardyFSpace.continuous_linearMap_between_of_norm_le`,
  `Complex.DiskHardyFSpace.continuous_linearMap_from_normed_of_norm_le`,
  `Complex.DiskHardyFSpace.toSmaller`, `Complex.DiskHardyFSpace.toSmaller_apply`,
  `Complex.DiskHardyFSpace.toSmaller_apply_of_mem`, `Complex.DiskHardyFSpace.norm_toSmaller_le`,
  `Complex.DiskHardyFSpace.ofHInfty`, `Complex.DiskHardyFSpace.ofHInfty_apply_of_mem`,
  `Complex.DiskHardyFSpace.norm_ofHInfty_le`
- `Complex.DiskHardyFSpace.radialMean_mul_le`, `Complex.DiskHardyFSpace.mulOfTwoMul`,
  `Complex.DiskHardyFSpace.exists_riesz_sqrt_factorization`,
  `Complex.DiskHardyFSpace.tendsto_radDil`,
  `Complex.DiskHardyFSpace.radDil_mem_closure_span_monomial`,
  `Complex.DiskHardyFSpace.mem_closure_span_monomial_of_continuousOn`,
  `Complex.DiskHardyFSpace.dense_span_monomial`
- `Complex.DiskHardyFSpace.satisfiesHardyBound_one_sub_cpow_iff`,
  `Complex.DiskHardyFSpace.powerSubOne`, `Complex.DiskHardyFSpace.powerSubOne_apply_of_mem`,
  `Complex.DiskHardyFSpace.not_satisfiesHardyBound_powerSubOne`
- `Complex.polynomialToHInfty`, `Complex.coe_polynomialToHInfty_apply`,
  `Complex.singularInnerExp`, `Complex.norm_singularInnerExp_le_one`,
  `Complex.norm_singularInnerExp`, `Complex.not_mem_closure_range_polynomialToHInfty`,
  `Complex.not_dense_range_polynomialToHInfty`, `Complex.not_dense_span_hInftyCoord_pow`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

namespace DiskHardyFSpace

/-! ### Section 1: Continuous Contractive Inclusions into `DiskHardyFSpace p` -/

section ContractiveInclusions

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]
  exact hr1

private lemma mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1

private lemma continuous_radialSlice {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar θ)) :=
  hg.comp_continuous (continuous_const.mul continuous_circleChar) (mul_circleChar_mem_ball hr0 hr1)

private lemma integrable_radialSlice_norm_rpow {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {q r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Integrable (fun θ ↦ ‖g ((r : ℂ) * circleChar θ)‖ ^ q) unitCircleMeasure :=
  ((continuous_radialSlice hg hr0 hr1).norm.rpow_const fun _ ↦
    Or.inr hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Jensen monotonicity of normalized radial means**: for `0 < p ≤ q`, any `f` continuous on
`Metric.ball (0 : ℂ) 1`, and `0 ≤ r < 1`,
`(radialMean p f r) ^ (1 / p) ≤ (radialMean q f r) ^ (1 / q)`. -/
theorem radialMean_rpow_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (DiskHardySpace.radialMean p f r) ^ (1 / p) ≤
      (DiskHardySpace.radialMean q f r) ^ (1 / q) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  set g : AddCircle (1 : ℝ) → ℝ := fun θ ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ p
  have hg_int : Integrable g unitCircleMeasure :=
    integrable_radialSlice_norm_rpow hf hp.le hr0 hr1
  have hcomp_eq : ((fun t : ℝ ↦ t ^ (q / p)) ∘ g) =
      fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ q := funext fun θ ↦ by
    dsimp [g]; rw [← Real.rpow_mul (_root_.norm_nonneg _), mul_div_cancel₀ q hp.ne']
  have hcomp_int : Integrable ((fun t : ℝ ↦ t ^ (q / p)) ∘ g) unitCircleMeasure :=
    hcomp_eq ▸ integrable_radialSlice_norm_rpow hf hq.le hr0 hr1
  have hjensen : (DiskHardySpace.radialMean p f r) ^ (q / p) ≤
      DiskHardySpace.radialMean q f r := by
    have hmap := (convexOn_rpow hqp).map_integral_le
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity)) isClosed_Ici
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p) hg_int hcomp_int
    have hrhs : ∫ θ, (‖f ((r : ℂ) * circleChar θ)‖ ^ p) ^ (q / p) ∂unitCircleMeasure =
        DiskHardySpace.radialMean q f r := by
      rw [DiskHardySpace.radialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [← Real.rpow_mul (_root_.norm_nonneg _), mul_div_cancel₀ q hp.ne']
    rwa [← DiskHardySpace.radialMean_def, hrhs] at hmap
  calc (DiskHardySpace.radialMean p f r) ^ (1 / p)
      = ((DiskHardySpace.radialMean p f r) ^ (q / p)) ^ (1 / q) := by
        rw [← Real.rpow_mul (DiskHardySpace.radialMean_nonneg p f r),
          show q / p * (1 / q) = 1 / p by field_simp [hq.ne']]
    _ ≤ (DiskHardySpace.radialMean q f r) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p f r) _)
          hjensen (one_div_nonneg.mpr hq.le)

/-- Continuity criterion for a `ℂ`-linear operator `DiskHardyFSpace q →ₗ[ℂ] DiskHardyFSpace p` from
a quasi-norm bound `‖T f‖ ≤ C * ‖f‖`. -/
theorem continuous_linearMap_between_of_norm_le {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
    (T : DiskHardyFSpace q →ₗ[ℂ] DiskHardyFSpace p) {C : ℝ}
    (hbound : ∀ f : DiskHardyFSpace q, ‖T f‖ ≤ C * ‖f‖) : Continuous T := by
  rw [continuous_iff_continuousAt]; intro f₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun f : DiskHardyFSpace q ↦ C * ‖f - f₀‖) (𝓝 f₀) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id).const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun f ↦ by rw [← map_sub]; exact hbound (f - f₀)) h0

/-- Continuity criterion for a `ℂ`-linear operator from any seminormed `ℂ`-space `E` into
`DiskHardyFSpace p` from a quasi-norm bound `‖T x‖ ≤ C * ‖x‖`. -/
theorem continuous_linearMap_from_normed_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {p : ℝ} [Fact (0 < p)] (T : E →ₗ[ℂ] DiskHardyFSpace p) {C : ℝ}
    (hbound : ∀ x : E, ‖T x‖ ≤ C * ‖x‖) : Continuous T := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : Tendsto (fun x : E ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    simpa only [sub_self, _root_.norm_zero] using
      Continuous.tendsto (by fun_prop : Continuous fun x : E ↦ ‖x - x₀‖) x₀
  have h0 : Tendsto (fun x : E ↦ C * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    simpa only [mul_zero] using hnorm.const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ by rw [← map_sub]; exact hbound (x - x₀)) h0

/-- For `0 < p ≤ q` and `f : DiskHardyFSpace q`, every radial $L^p$ mean on `[0, 1)` is bounded by
`‖f‖ ^ p`. -/
theorem radialMean_le_norm_rpow_of_le {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
    (hpq : p ≤ q) (f : DiskHardyFSpace q) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p f r ≤ ‖f‖ ^ p := by
  have hp0 : 0 < p := Fact.out
  have hq0 : 0 < q := Fact.out
  have hle : (DiskHardySpace.radialMean p f r) ^ (1 / p) ≤ ‖f‖ :=
    (radialMean_rpow_le_of_le hp0 hpq f f.continuousOn hr.1 hr.2).trans <|
      (Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg q f r)
        (f.radialMean_le_norm_rpow hr) (one_div_nonneg.mpr hq0.le)).trans_eq <| by
        rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hq0.ne', Real.rpow_one]
  calc DiskHardySpace.radialMean p f r
      = ((DiskHardySpace.radialMean p f r) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (DiskHardySpace.radialMean_nonneg p f r),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ ‖f‖ ^ p := Real.rpow_le_rpow
        (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p f r) _) hle hp0.le

/-- Underlying function of `toSmaller`, bundling `f : DiskHardyFSpace q` into `DiskHardyFSpace p`
for `p ≤ q`. -/
noncomputable def toSmallerFun (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (f : DiskHardyFSpace q) : DiskHardyFSpace p :=
  mkOfDifferentiableOn f f.differentiableOn
    ((DiskHardySpace.satisfiesHardyBound_iff p f).mpr
      ⟨‖f‖ ^ p, fun _ hr ↦ radialMean_le_norm_rpow_of_le hpq f hr⟩)

private lemma toSmallerFun_apply (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (f : DiskHardyFSpace q) (z : ℂ) : toSmallerFun p q hpq f z = f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact mkOfDifferentiableOn_apply_of_mem _ _ hz
  · rw [(toSmallerFun p q hpq f).eq_zero_of_notMem hz, f.eq_zero_of_notMem hz]

private lemma norm_toSmallerFun_le (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (f : DiskHardyFSpace q) : ‖toSmallerFun p q hpq f‖ ≤ ‖f‖ := by
  refine (toSmallerFun p q hpq f).norm_le_of_forall_radialMean_le (norm_nonneg f) fun r hr ↦ ?_
  simpa only [DiskHardySpace.radialMean_def, toSmallerFun_apply] using
    radialMean_le_norm_rpow_of_le hpq f hr

/-- Contractive continuous `ℂ`-linear inclusion `DiskHardyFSpace q →L[ℂ] DiskHardyFSpace p` for
`0 < p ≤ q < ∞`. -/
noncomputable def toSmaller (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q) :
    DiskHardyFSpace q →L[ℂ] DiskHardyFSpace p :=
  ContinuousLinearMap.mk
    { toFun := toSmallerFun p q hpq
      map_add' := fun f g ↦ ext fun z _ ↦ by
        rw [add_apply, toSmallerFun_apply, toSmallerFun_apply, toSmallerFun_apply, add_apply]
      map_smul' := fun c f ↦ ext fun z _ ↦ by
        rw [RingHom.id_apply, smul_apply, toSmallerFun_apply, toSmallerFun_apply, smul_apply] }
    (continuous_linearMap_between_of_norm_le _ (C := 1) fun f ↦ by
      rw [one_mul]; exact norm_toSmallerFun_le p q hpq f)

/-- Pointwise evaluation of `toSmaller p q hpq` on `Metric.ball (0 : ℂ) 1`. -/
theorem toSmaller_apply_of_mem (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (f : DiskHardyFSpace q) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    toSmaller p q hpq f z = f z := by
  change toSmallerFun p q hpq f z = f z
  exact mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Pointwise evaluation of `toSmaller p q hpq` agrees with `f` everywhere on `ℂ`. -/
@[simp]
theorem toSmaller_apply (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (f : DiskHardyFSpace q) (z : ℂ) : toSmaller p q hpq f z = f z :=
  toSmallerFun_apply p q hpq f z

/-- Contractivity of the Hardy inclusion `toSmaller`: `‖toSmaller p q hpq f‖ ≤ ‖f‖`. -/
theorem norm_toSmaller_le (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (f : DiskHardyFSpace q) :
    ‖toSmaller p q hpq f‖ ≤ ‖f‖ :=
  norm_toSmallerFun_le p q hpq f

@[simp]
theorem toSmaller_monomial (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q) (n : ℕ) :
    toSmaller p q hpq (monomial q n) = monomial p n :=
  ext fun _ hz ↦ by
    rw [toSmaller_apply, monomial_apply_of_mem q n hz, monomial_apply_of_mem p n hz]

@[simp]
theorem toSmaller_refl (p : ℝ) [Fact (0 < p)] :
    toSmaller p p le_rfl = ContinuousLinearMap.id ℂ (DiskHardyFSpace p) := by
  ext f z; exact toSmaller_apply p p le_rfl f z

theorem toSmaller_comp (p q r : ℝ) [Fact (0 < p)] [Fact (0 < q)] [Fact (0 < r)]
    (hpq : p ≤ q) (hqr : q ≤ r) :
    (toSmaller p q hpq).comp (toSmaller q r hqr) = toSmaller p r (hpq.trans hqr) := by
  ext f z; simp

/-- Every `F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` satisfies `SatisfiesHardyBound p` for all
`0 < p < ∞`. -/
theorem satisfiesHardyBound_bcfZeroExtend (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace.SatisfiesHardyBound p (bcfZeroExtend F.val) := by
  have hp0 : 0 < p := Fact.out
  refine (DiskHardySpace.satisfiesHardyBound_iff p _).mpr ⟨‖F‖ ^ p, fun r hr ↦ ?_⟩
  rw [DiskHardySpace.radialMean_def]
  calc
    ∫ θ, ‖bcfZeroExtend F.val ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure
        ≤ ∫ _ : AddCircle (1 : ℝ), ‖F‖ ^ p ∂unitCircleMeasure :=
          integral_mono (integrable_radialSlice_norm_rpow
              (isBoundedHolomorphicOn_bcfZeroExtend F).1.continuousOn hp0.le hr.1 hr.2)
            (integrable_const _) fun _ ↦
              Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_bcfZeroExtend_le_norm F _) hp0.le
    _ = ‖F‖ ^ p := by simp [MeasureTheory.probReal_univ]

/-- Underlying function of `ofHInfty`, bundling `F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` into
`DiskHardyFSpace p`. -/
noncomputable def ofHInftyFun (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) : DiskHardyFSpace p :=
  mkOfDifferentiableOn (bcfZeroExtend F.val) (isBoundedHolomorphicOn_bcfZeroExtend F).1
    (satisfiesHardyBound_bcfZeroExtend p F)

private lemma ofHInftyFun_apply_of_mem (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHInftyFun p F z = F.val ⟨z, hz⟩ :=
  (mkOfDifferentiableOn_apply_of_mem _ _ hz).trans (bcfZeroExtend_of_mem F.val hz)

private lemma norm_ofHInftyFun_le (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) : ‖ofHInftyFun p F‖ ≤ ‖F‖ := by
  refine (ofHInftyFun p F).norm_le_of_forall_apply_le (_root_.norm_nonneg F) fun z hz ↦ ?_
  rw [ofHInftyFun_apply_of_mem p F hz]
  exact BoundedContinuousFunction.norm_coe_le_norm F.val ⟨z, hz⟩

/-- Contractive continuous `ℂ`-linear inclusion
`HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] DiskHardyFSpace p` for all `0 < p < ∞`. -/
noncomputable def ofHInfty (p : ℝ) [Fact (0 < p)] :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] DiskHardyFSpace p :=
  ContinuousLinearMap.mk
    { toFun := ofHInftyFun p
      map_add' := fun F G ↦ ext fun z hz ↦ by
        rw [add_apply, ofHInftyFun_apply_of_mem p (F + G) hz,
          ofHInftyFun_apply_of_mem p F hz, ofHInftyFun_apply_of_mem p G hz]; rfl
      map_smul' := fun c F ↦ ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, ofHInftyFun_apply_of_mem p (c • F) hz,
          ofHInftyFun_apply_of_mem p F hz]; rfl }
    (continuous_linearMap_from_normed_of_norm_le _ (C := 1) fun F ↦ by
      rw [one_mul]; exact norm_ofHInftyFun_le p F)

/-- Pointwise evaluation of `ofHInfty p F` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem ofHInfty_apply_of_mem (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHInfty p F z = F.val ⟨z, hz⟩ :=
  ofHInftyFun_apply_of_mem p F hz

@[simp]
theorem ofHInfty_apply_of_notMem (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofHInfty p F z = 0 :=
  (ofHInfty p F).eq_zero_of_notMem hz

/-- Unconditional evaluation of `ofHInfty p F` on `ℂ` as `bcfZeroExtend F.1`. -/
theorem ofHInfty_apply (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    ofHInfty p F z = bcfZeroExtend F.val z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [ofHInfty_apply_of_mem p F hz, bcfZeroExtend_of_mem F.val hz]
  · rw [ofHInfty_apply_of_notMem p F hz, bcfZeroExtend_of_notMem F.val hz]

/-- Contractivity of `ofHInfty`: `‖ofHInfty p F‖ ≤ ‖F‖`. -/
theorem norm_ofHInfty_le (p : ℝ) [Fact (0 < p)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ‖ofHInfty p F‖ ≤ ‖F‖ :=
  norm_ofHInftyFun_le p F

theorem toSmaller_comp_ofHInfty (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q) :
    (toSmaller p q hpq).comp (ofHInfty q) = ofHInfty p := by
  ext F z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [hz]

end ContractiveInclusions

/-! ### Section 2: Generalized Riesz Square-Root Factorization and Polynomial Density -/

section RadialDensityAndRieszFactorization

private lemma circleChar_eq_toCircle (t : AddCircle (1 : ℝ)) :
    circleChar t = (AddCircle.toCircle t : ℂ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circleChar_def, AddCircle.fourier_apply, one_zsmul]

private lemma lintegral_radialSlice_enorm_rpow {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {q r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : (∫⁻ θ, ‖g ((r : ℂ) * circleChar θ)‖ₑ ^ q ∂unitCircleMeasure) =
      ENNReal.ofReal (DiskHardySpace.radialMean q g r) := by
  rw [DiskHardySpace.radialMean_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_radialSlice_norm_rpow hg hq hr0 hr1)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) q)]
  exact lintegral_congr fun θ ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hq]

private lemma tendsto_one_sub_div_add_two {a : ℝ} (ha : a < 1) :
    (∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1) ∧
    Tendsto (fun k : ℕ ↦ 1 - (1 - a) / ((k : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  have hmem : ∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1 := fun k ↦ by
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    exact ⟨by linarith [div_lt_self (sub_pos.mpr ha) hgt1],
      by linarith [div_pos (sub_pos.mpr ha) (zero_lt_one.trans hgt1)]⟩
  refine ⟨hmem, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hmem k).2⟩⟩
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - a))

/-- **Cauchy–Schwarz radial mean bound**: for `0 < p < ∞` and `u₁, u₂ : DiskHardyFSpace (2 * p)`,
`radialMean p (fun z ↦ u₁ z * u₂ z) r ≤ (‖u₁‖ * ‖u₂‖) ^ p` for every `r ∈ [0, 1)`. -/
theorem radialMean_mul_le {p : ℝ} [Fact (0 < p)]
    (u₁ u₂ : DiskHardyFSpace (2 * p)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p (fun z ↦ u₁ z * u₂ z) r ≤ (‖u₁‖ * ‖u₂‖) ^ p := by
  have hp0 : 0 < p := Fact.out
  let _ : Fact (0 < 2 * p) := ⟨mul_pos two_pos hp0⟩
  set μ := unitCircleMeasure
  have hc : ∀ v : DiskHardyFSpace (2 * p), Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖v ((r : ℂ) * circleChar θ)‖ₑ ^ p) := fun v ↦
    (ENNReal.continuous_rpow_const (y := p)).comp
      (continuous_radialSlice v.continuousOn hr.1 hr.2).eNorm
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (hc u₁).aemeasurable (hc u₂).aemeasurable
  have hl_eq2 : ∀ v : DiskHardyFSpace (2 * p),
      ∫⁻ θ, (‖v ((r : ℂ) * circleChar θ)‖ₑ ^ p) ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (DiskHardySpace.radialMean (2 * p) v r) := fun v ↦ by
    rw [← lintegral_radialSlice_enorm_rpow v.continuousOn (by positivity) hr.1 hr.2]
    exact lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul, mul_comm p 2]
  have hlhs : ∫⁻ θ, ((fun θ ↦ ‖u₁ ((r : ℂ) * circleChar θ)‖ₑ ^ p) *
      (fun θ ↦ ‖u₂ ((r : ℂ) * circleChar θ)‖ₑ ^ p)) θ ∂μ =
      ENNReal.ofReal (DiskHardySpace.radialMean p (fun z ↦ u₁ z * u₂ z) r) := by
    rw [← lintegral_radialSlice_enorm_rpow (g := fun z ↦ u₁ z * u₂ z)
      (u₁.continuousOn.mul u₂.continuousOn) hp0.le hr.1 hr.2]
    exact lintegral_congr fun θ ↦ by
      rw [Pi.mul_apply, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← eNorm_mul]
  have h05 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [hlhs, hl_eq2 u₁, hl_eq2 u₂,
    ENNReal.ofReal_rpow_of_nonneg (DiskHardySpace.radialMean_nonneg (2 * p) u₁ r) h05,
    ENNReal.ofReal_rpow_of_nonneg (DiskHardySpace.radialMean_nonneg (2 * p) u₂ r) h05,
    ← ENNReal.ofReal_mul
      (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg (2 * p) u₁ r) _)] at hcs
  have hcs_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg (2 * p) u₁ r) _)
    (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg (2 * p) u₂ r) _))).mp hcs
  refine hcs_real.trans ((mul_le_mul
    (Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg _ u₁ r)
      (u₁.radialMean_le_norm_rpow hr) h05)
    (Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg _ u₂ r)
      (u₂.radialMean_le_norm_rpow hr) h05)
    (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg _ u₂ r) _)
    (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg u₁) _) _)).trans_eq ?_)
  rw [← Real.rpow_mul (norm_nonneg u₁), ← Real.rpow_mul (norm_nonneg u₂),
    show 2 * p * (1 / 2 : ℝ) = p by ring, Real.mul_rpow (norm_nonneg u₁) (norm_nonneg u₂)]

/-- Pointwise multiplication `DiskHardyFSpace (2 * p) → DiskHardyFSpace (2 * p) → DiskHardyFSpace p`
induced by Cauchy–Schwarz for `0 < p < ∞`. -/
noncomputable def mulOfTwoMul {p : ℝ} [Fact (0 < p)]
    (u₁ u₂ : DiskHardyFSpace (2 * p)) : DiskHardyFSpace p :=
  mkOfDifferentiableOn (fun z ↦ u₁ z * u₂ z) (u₁.differentiableOn.mul u₂.differentiableOn)
    ⟨(‖u₁‖ * ‖u₂‖) ^ p, fun _ hr ↦ radialMean_mul_le u₁ u₂ hr⟩

@[simp]
theorem mulOfTwoMul_apply_of_mem {p : ℝ} [Fact (0 < p)]
    (u₁ u₂ : DiskHardyFSpace (2 * p)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mulOfTwoMul u₁ u₂ z = u₁ z * u₂ z :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

theorem norm_mulOfTwoMul_le {p : ℝ} [Fact (0 < p)] (u₁ u₂ : DiskHardyFSpace (2 * p)) :
    ‖mulOfTwoMul u₁ u₂‖ ≤ ‖u₁‖ * ‖u₂‖ := by
  refine (mulOfTwoMul u₁ u₂).norm_le_of_forall_radialMean_le
    (mul_nonneg (norm_nonneg u₁) (norm_nonneg u₂)) fun r hr ↦ ?_
  simpa only [DiskHardySpace.radialMean_def,
    show ∀ θ, mulOfTwoMul u₁ u₂ ((r : ℂ) * circleChar θ) =
      u₁ ((r : ℂ) * circleChar θ) * u₂ ((r : ℂ) * circleChar θ) from
      fun θ ↦ mulOfTwoMul_apply_of_mem u₁ u₂ (mul_circleChar_mem_ball hr.1 hr.2 θ)] using
    radialMean_mul_le u₁ u₂ hr

/-- **Generalized Riesz square-root factorization**: for every `0 < p < ∞` and
`f : DiskHardyFSpace p`, there exist `u₁, u₂ : DiskHardyFSpace (2 * p)` with
`‖u₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)`, `‖u₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)`, and `f z = u₁ z * u₂ z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_riesz_sqrt_factorization {p : ℝ} [Fact (0 < p)] (f : DiskHardyFSpace p) :
    ∃ u₁ u₂ : DiskHardyFSpace (2 * p),
      ‖u₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ‖u₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = u₁ z * u₂ z := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp0 : 0 < p := Fact.out
  let _ : Fact (0 < 2 * p) := ⟨mul_pos two_pos hp0⟩
  by_cases hf0 : f = 0
  · refine ⟨0, 0, ?_, ?_, fun z _ ↦ by rw [hf0, zero_apply, zero_apply, mul_zero]⟩ <;>
      simpa only [norm_zero] using Real.rpow_nonneg (norm_nonneg f) (1 / 2 : ℝ)
  set μ := unitCircleMeasure
  obtain ⟨z₀, hz₀, hfz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0 := by
    by_contra! hall
    exact hf0 (ext fun z hz ↦ by rw [hall z hz, zero_apply])
  obtain ⟨hρ_mem, hρ_tend1⟩ := tendsto_one_sub_div_add_two (mem_ball_zero_iff.mp hz₀)
  set ρ : ℕ → ℝ := fun n ↦ 1 - (1 - ‖z₀‖) / ((n : ℝ) + 2)
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ lt_of_le_of_lt (_root_.norm_nonneg z₀) (hρ_mem n).1
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  have hmk_h : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
      (∀ r ∈ Ico (0 : ℝ) 1, DiskHardySpace.radialMean (2 * p) g r ≤ ‖f‖ ^ p) →
      ∃ h : DiskHardyFSpace (2 * p),
        ‖h‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ∀ z ∈ ball (0 : ℂ) 1, h z = g z := fun g hg hb ↦ by
    let h : DiskHardyFSpace (2 * p) := mkOfDifferentiableOn g hg ⟨‖f‖ ^ p, hb⟩
    have hv : ∀ z ∈ ball (0 : ℂ) 1, h z = g z :=
      fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
    refine ⟨h, h.norm_le_of_forall_radialMean_le (Real.rpow_nonneg (norm_nonneg f) _)
      fun r hr ↦ ?_, hv⟩
    rw [← Real.rpow_mul (norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring]
    simpa only [DiskHardySpace.radialMean_def,
      show ∀ θ, h ((r : ℂ) * circleChar θ) = g ((r : ℂ) * circleChar θ) from
        fun θ ↦ hv _ (mul_circleChar_mem_ball hr.1 hr.2 θ)] using hb r hr
  have hstep : ∀ n : ℕ, ∃ h₁ h₂ : DiskHardyFSpace (2 * p),
      ‖h₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ‖h₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f ((ρ n : ℂ) * z) = h₁ z * h₂ z := fun n ↦ by
    have hFn_bh :
        IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z : ℂ ↦ f ((ρ n : ℂ) * z)) :=
      isBoundedHolomorphicOn_iff.mpr ⟨f.differentiableOn.comp
        ((differentiable_const _).mul differentiable_id).differentiableOn
        (fun _ hz ↦ mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz),
        (2 / (1 - ρ n)) ^ (1 / p) * ‖f‖,
        mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr (hρ_mem n).2).le) _)
          (norm_nonneg f), fun z hz ↦ by
        have hrz : ‖(ρ n : ℂ) * z‖ ≤ ρ n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
          exact mul_le_of_le_one_right (hρ_pos n).le (mem_ball_zero_iff.mp hz).le
        have hmem := mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz
        exact (norm_apply_le_two_div f hmem).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp hmem)).le)
            (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr (hρ_mem n).2) (by linarith))
            (by positivity)) (norm_nonneg f))⟩
    let Fn : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hFn_bh
    have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
      have hw : z₀ / (ρ n : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
        exact (div_lt_one (hρ_pos n)).mpr (hρ_mem n).1
      have hev : Fn.val ⟨z₀ / (ρ n : ℂ), hw⟩ = 0 := by rw [h0]; rfl
      rw [coe_toHInftyBanachAlg_apply,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hρ_pos n).ne')] at hev
      exact hfz₀ hev
    obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ := exists_blaschke_mul_nonvanishing hFn_ne
    have hBn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Bn).1
    have hGn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Gn).1
    have hGn_mean : ∀ r ∈ Ico (0 : ℝ) 1,
        DiskHardySpace.radialMean p (bcfZeroExtend Gn.val) r ≤ ‖f‖ ^ p := fun r hr ↦ by
      have hvol_eq : (volume : Measure UnitAddCircle) = μ := by
        dsimp [μ]; rw [unitCircleMeasure_def]; simp [AddCircle.volume_eq_smul_haarAddCircle]
      have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
      have hae_G := fatouRadialLimitProperty Gn
      rw [hvol_eq] at hae_B hae_G
      obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_div_add_two hr.2
      set sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
      have hae_lim : ∀ᵐ t ∂μ, Tendsto (fun k ↦
          ‖bcfZeroExtend Gn.val ((sSeq k : ℂ) * circleChar t)‖ ^ p) atTop
          (𝓝 (‖f ((ρ n : ℂ) * circleChar t)‖ ^ p)) := by
        filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
        have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
        have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
        have hFn_cont : ContinuousAt (fun z : ℂ ↦ f ((ρ n : ℂ) * z))
            (AddCircle.toCircle t : ℂ) :=
          (f.differentiableOn.analyticAt (isOpen_ball.mem_nhds (circleChar_eq_toCircle t ▸
            mul_circleChar_mem_ball (hρ_pos n).le (hρ_mem n).2 t))).continuousAt.comp
            (continuous_const.mul continuous_id).continuousAt
        have htF := (continuous_norm.tendsto _).comp
          ((hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh hFn_cont).comp
            hs_tend)
        have hprod' : Tendsto (fun k ↦
            ‖bcfZeroExtend Fn.val ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
            atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
          have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 :=
            circleChar_eq_toCircle t ▸
              mul_circleChar_mem_ball (hr.1.trans (hs_mem k).1.le) (hs_mem k).2 t
          dsimp only [Function.comp_def]
          rw [← norm_mul, bcfZeroExtend_of_mem Bn.val hm, bcfZeroExtend_of_mem Gn.val hm,
            bcfZeroExtend_of_mem Fn.val hm, hFn_eq]; rfl
        have hLG_eq : ‖LG‖ = ‖f ((ρ n : ℂ) * circleChar t)‖ := by
          rw [circleChar_eq_toCircle]; exact tendsto_nhds_unique hprod' htF
        simpa [Function.comp_def, ← circleChar_eq_toCircle, hLG_eq] using
          ((Real.continuous_rpow_const hp0.le).tendsto ‖LG‖).comp htG'
      have hdct : Tendsto (fun k ↦
          DiskHardySpace.radialMean p (bcfZeroExtend Gn.val) (sSeq k)) atTop
          (𝓝 (DiskHardySpace.radialMean p f (ρ n))) := by
        simp only [DiskHardySpace.radialMean_def]
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ p)
          (fun k ↦ (integrable_radialSlice_norm_rpow hGn_diff.continuousOn hp0.le
            (hr.1.trans (hs_mem k).1.le) (hs_mem k).2).aestronglyMeasurable) (integrable_const _)
          (fun k ↦ Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
            exact Real.rpow_le_rpow (_root_.norm_nonneg _)
              (norm_bcfZeroExtend_le_norm Gn _) hp0.le) hae_lim
      exact (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
        DiskHardySpace.radialMean_mono hp0 hGn_diff hr.1 (hs_mem k).1.le (hs_mem k).2)).trans
        (f.radialMean_le_norm_rpow ⟨(hρ_pos n).le, (hρ_mem n).2⟩)
    obtain ⟨g_sq, hg_sq_diff, hg_sq_eq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc
      isOpen_ball hGn_diff (by
        rintro ⟨z, hz, hz0⟩; rw [bcfZeroExtend_of_mem Gn.val hz] at hz0
        exact hGn_nz ⟨z, hz⟩ hz0) (two_ne_zero : (2 : ℕ) ≠ 0)
    have h_mean_sq : ∀ r ∈ Ico (0 : ℝ) 1,
        DiskHardySpace.radialMean (2 * p) g_sq r ≤ ‖f‖ ^ p := fun r hr ↦ by
      have heq_mean : DiskHardySpace.radialMean (2 * p) g_sq r =
          DiskHardySpace.radialMean p (bcfZeroExtend Gn.val) r := by
        simp only [DiskHardySpace.radialMean_def]; congr 1; funext θ
        rw [← hg_sq_eq (mul_circleChar_mem_ball hr.1 hr.2 θ), norm_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (_root_.norm_nonneg _), Nat.cast_ofNat]
      rw [heq_mean]; exact hGn_mean r hr
    have h_mean_Bsq : ∀ r ∈ Ico (0 : ℝ) 1,
        DiskHardySpace.radialMean (2 * p) (fun z ↦ bcfZeroExtend Bn.val z * g_sq z) r ≤
          ‖f‖ ^ p := fun r hr ↦ by
      refine (integral_mono (integrable_radialSlice_norm_rpow
        (hBn_diff.mul hg_sq_diff).continuousOn (by positivity) hr.1 hr.2)
        (integrable_radialSlice_norm_rpow hg_sq_diff.continuousOn (by positivity) hr.1 hr.2)
        fun θ ↦ ?_).trans (h_mean_sq r hr)
      change ‖bcfZeroExtend Bn.val _ * g_sq _‖ ^ (2 * p) ≤ _; rw [norm_mul]
      exact Real.rpow_le_rpow (mul_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _))
        (mul_le_of_le_one_left (_root_.norm_nonneg _)
          ((norm_bcfZeroExtend_le_norm Bn _).trans hBn_bl.isInnerElement.norm_le_one))
        (by positivity)
    obtain ⟨h₁, hh₁_norm, hh₁_val⟩ :=
      hmk_h (fun z ↦ bcfZeroExtend Bn.val z * g_sq z) (hBn_diff.mul hg_sq_diff) h_mean_Bsq
    obtain ⟨h₂, hh₂_norm, hh₂_val⟩ := hmk_h g_sq hg_sq_diff h_mean_sq
    refine ⟨h₁, h₂, hh₁_norm, hh₂_norm, fun z hz ↦ ?_⟩
    rw [hh₁_val z hz, hh₂_val z hz, mul_assoc, ← sq]
    change f ((ρ n : ℂ) * z) = bcfZeroExtend Bn.val z * (fun w ↦ g_sq w ^ 2) z
    rw [hg_sq_eq hz, bcfZeroExtend_of_mem Bn.val hz, bcfZeroExtend_of_mem Gn.val hz]
    have hmul : (Fn.val ⟨z, hz⟩ : ℂ) = Bn.val ⟨z, hz⟩ * Gn.val ⟨z, hz⟩ := by rw [hFn_eq]; rfl
    rw [← hmul, coe_toHInftyBanachAlg_apply]
  choose h₁ h₂ hh₁_norm hh₂_norm hh_prod using hstep
  have hlb : ∀ H : ℕ → DiskHardyFSpace (2 * p),
      (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) →
      TauCeti.IsLocallyBoundedOn (fun n z ↦ H n z) (ball (0 : ℂ) 1) := fun H hH ↦ by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
      refine ⟨(2 / (1 - ‖w₀‖)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ), fun n z hz ↦ ?_⟩
      have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
      exact (norm_apply_le_two_div (H n) (hK hz)).trans (mul_le_mul (Real.rpow_le_rpow
        (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp (hK hz))).le)
        (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hw₀_lt) (by linarith))
        (by positivity)) (hH n) (norm_nonneg _)
        (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hw₀_lt).le) _))
  obtain ⟨φ₁, g₁, hφ₁, hg₁_diff, hg₁_lim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (h₁ n).differentiableOn) (hlb h₁ hh₁_norm)
  obtain ⟨φ₂, g₂, hφ₂, hg₂_diff, hg₂_lim⟩ := TauCeti.montel isOpen_ball
    (fun n ↦ (h₂ (φ₁ n)).differentiableOn) ((hlb h₂ hh₂_norm).comp φ₁)
  have hg₁_lim' : TendstoLocallyUniformlyOn (fun n ↦ ⇑(h₁ (φ₁ (φ₂ n)))) g₁ atTop
      (ball (0 : ℂ) 1) := fun u hu x hx ↦
    let ⟨t, ht, hev⟩ := hg₁_lim u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually hev⟩
  have hmk_lim : ∀ (H : ℕ → DiskHardyFSpace (2 * p)) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
      (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) →
      TendstoLocallyUniformlyOn (fun n ↦ ⇑(H n)) g atTop (ball (0 : ℂ) 1) →
      ∃ u : DiskHardyFSpace (2 * p),
        ‖u‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ∀ z ∈ ball (0 : ℂ) 1, u z = g z :=
    fun H g hg_diff hH hg_lim ↦ by
      have hmean : ∀ r ∈ Ico (0 : ℝ) 1,
          DiskHardySpace.radialMean (2 * p) g r ≤ ‖f‖ ^ p := fun r hr ↦ by
        set B : ℝ := ((2 / (1 - r)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ)) ^ (2 * p)
        have hdct : Tendsto (fun n ↦ DiskHardySpace.radialMean (2 * p) (H n) r) atTop
            (𝓝 (DiskHardySpace.radialMean (2 * p) g r)) := by
          simp only [DiskHardySpace.radialMean_def]
          exact tendsto_integral_of_dominated_convergence (fun _ ↦ B)
            (fun n ↦ (integrable_radialSlice_norm_rpow (H n).continuousOn (by positivity)
              hr.1 hr.2).aestronglyMeasurable) (integrable_const B)
            (fun n ↦ Eventually.of_forall fun θ ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
              have h1 := norm_apply_le_two_div (H n) (mul_circleChar_mem_ball hr.1 hr.2 θ)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar,
                mul_one] at h1
              exact Real.rpow_le_rpow (_root_.norm_nonneg _)
                (h1.trans (mul_le_mul_of_nonneg_left (hH n)
                  (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hr.2).le) _)))
                (by positivity))
            (Eventually.of_forall fun θ ↦
              ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 * p)).tendsto _).comp
                (hg_lim.tendsto_at (mul_circleChar_mem_ball hr.1 hr.2 θ)).norm)
        exact le_of_tendsto hdct (Eventually.of_forall fun n ↦
          ((H n).radialMean_le_norm_rpow hr).trans <|
            (Real.rpow_le_rpow (norm_nonneg _) (hH n) (by positivity)).trans_eq <| by
              rw [← Real.rpow_mul (norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring])
      exact hmk_h g hg_diff hmean
  obtain ⟨u₁, hu₁_norm, hu₁_val⟩ :=
    hmk_lim (fun n ↦ h₁ (φ₁ (φ₂ n))) g₁ hg₁_diff (fun _ ↦ hh₁_norm _) hg₁_lim'
  obtain ⟨u₂, hu₂_norm, hu₂_val⟩ :=
    hmk_lim (fun n ↦ h₂ (φ₁ (φ₂ n))) g₂ hg₂_diff (fun _ ↦ hh₂_norm _) hg₂_lim
  refine ⟨u₁, u₂, hu₁_norm, hu₂_norm, fun z hz ↦ ?_⟩
  rw [hu₁_val z hz, hu₂_val z hz]
  have hc : ContinuousAt (fun t : ℝ ↦ f ((t : ℂ) * z)) 1 :=
    (f.analyticAt hz).continuousAt.comp_of_eq (Continuous.continuousAt (by fun_prop)) (one_mul z)
  have hlim_lhs : Tendsto (fun n ↦ f ((ρ (φ₁ (φ₂ n)) : ℂ) * z)) atTop (𝓝 (f z)) := by
    simpa [Function.comp_def] using hc.tendsto.comp ((hρ_tend1.mono_right nhdsWithin_le_nhds).comp
      (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop))
  exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hh_prod _ z hz)
    ((hg₁_lim'.tendsto_at hz).mul (hg₂_lim.tendsto_at hz))

private lemma tendsto_radDil_of_pow_two_mul_ge_one :
    ∀ (k : ℕ) (p : ℝ) [Fact (0 < p)], 1 ≤ (2 : ℝ) ^ k * p → ∀ f : DiskHardyFSpace p,
      Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil p r hr.1 hr.2 f else f)
        (𝓝[<] (1 : ℝ)) (𝓝 f)
  | 0, p, _, hp1, f => by
    rw [pow_zero, one_mul] at hp1
    let _ : Fact (1 ≤ p) := ⟨hp1⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (_root_.tendsto_iff_norm_sub_tendsto_zero.mp
      (DiskHardySpace.tendsto_radDil p (diskHardyEquiv p f))).congr fun r ↦ ?_
    by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
    · simp only [dite_eq_left hr]
      have heq : diskHardyEquiv p (radDil p r hr.1 hr.2 f) =
          DiskHardySpace.radDil p r hr.1 hr.2 (diskHardyEquiv p f) :=
        DiskHardySpace.ext fun z hz ↦ by
          rw [diskHardyEquiv_apply, radDil_apply_of_mem r hr.1 hr.2 f hz,
            DiskHardySpace.radDil_apply_of_mem r hr.1 hr.2 _ hz, diskHardyEquiv_apply]
      rw [← (diskHardyEquiv p).norm_map (radDil p r hr.1 hr.2 f - f), map_sub, heq]
    · simp only [dite_eq_right hr, sub_self, _root_.norm_zero]
  | k + 1, p, _, hkp, f => by
    have hp0 : 0 < p := Fact.out
    let _ : Fact (0 < 2 * p) := ⟨mul_pos two_pos hp0⟩
    have hk2p : 1 ≤ (2 : ℝ) ^ k * (2 * p) := by
      rwa [show (2 : ℝ) ^ k * (2 * p) = (2 : ℝ) ^ (k + 1) * p by rw [pow_succ]; ring]
    obtain ⟨u₁, u₂, -, -, hprod⟩ := exists_riesz_sqrt_factorization f
    have hu₁ := tendsto_radDil_of_pow_two_mul_ge_one k (2 * p) hk2p u₁
    have hu₂ := tendsto_radDil_of_pow_two_mul_ge_one k (2 * p) hk2p u₂
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let d₁ : ℝ → DiskHardyFSpace (2 * p) := fun r ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil (2 * p) r hr.1 hr.2 u₁ else u₁
    let d₂ : ℝ → DiskHardyFSpace (2 * p) := fun r ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil (2 * p) r hr.1 hr.2 u₂ else u₂
    set C : ℝ := max 1 ((2 : ℝ) ^ (1 / p - 1))
    have hzero : Tendsto (fun r : ℝ ↦ C * (‖d₁ r - u₁‖ * ‖u₂‖ + ‖u₁‖ * ‖d₂ r - u₂‖))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa [d₁, d₂] using (((tendsto_iff_norm_sub_tendsto_zero.mp hu₁).mul_const ‖u₂‖).add
        ((tendsto_iff_norm_sub_tendsto_zero.mp hu₂).const_mul ‖u₁‖)).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [d₁, d₂, dite_eq_left hr]
    let w₁ := mulOfTwoMul (radDil (2 * p) r hr.1 hr.2 u₁ - u₁) (radDil (2 * p) r hr.1 hr.2 u₂)
    let w₂ := mulOfTwoMul u₁ (radDil (2 * p) r hr.1 hr.2 u₂ - u₂)
    rw [show radDil p r hr.1 hr.2 f - f = w₁ + w₂ from ext fun z hz ↦ by
      rw [sub_apply, radDil_apply_of_mem r hr.1 hr.2 f hz, hprod _ (mul_mem_ball hr.1 hr.2 hz),
        hprod _ hz, add_apply, mulOfTwoMul_apply_of_mem _ _ hz, mulOfTwoMul_apply_of_mem _ _ hz,
        sub_apply, sub_apply, radDil_apply_of_mem r hr.1 hr.2 u₁ hz,
        radDil_apply_of_mem r hr.1 hr.2 u₂ hz]; ring]
    exact (norm_add_le_general w₁ w₂).trans (mul_le_mul_of_nonneg_left (add_le_add
      ((norm_mulOfTwoMul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_radDil_le r hr.1 hr.2 u₂) (norm_nonneg _)))
      (norm_mulOfTwoMul_le _ _)) (zero_le_one.trans (le_max_left _ _)))

/-- **Strong radial dilation convergence across `0 < p < ∞`**: for every `0 < p < ∞` and
`f : DiskHardyFSpace p`, `radDil p r hr0 hr1 f → f` in `DiskHardyFSpace p` as `r → 1⁻`. -/
theorem tendsto_radDil (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil p r hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have hp0 : 0 < p := Fact.out
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / p)
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
  refine tendsto_radDil_of_pow_two_mul_ge_one k p ?_ f
  exact (one_div_mul_cancel hp0.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (hk.le.trans hk2) hp0.le)

/-- For every `0 < p < ∞` and `0 ≤ r < 1`, the Taylor partial sums of `radDil p r hr0 hr1 f`
converge to `radDil p r hr0 hr1 f` in `DiskHardyFSpace p`. -/
theorem tendsto_sum_taylorCoeffCLM_radDil {p : ℝ} [Fact (0 < p)] (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : DiskHardyFSpace p) :
    Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (taylorCoeffCLM p k f * (r : ℂ) ^ k) • monomial p k)
      atTop (𝓝 (radDil p r hr0 hr1 f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum := summable_norm_taylorCoeff_mul_pow f hr0 hr1
  have htail_zero : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖taylorCoeffCLM p k f‖ * r ^ k) -
      ∑ k ∈ Finset.range N, ‖taylorCoeffCLM p k f‖ * r ^ k) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, ‖taylorCoeffCLM p k f‖ * r ^ k)).sub
        hsum.hasSum.tendsto_sum_nat
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail_zero
  have hnn : 0 ≤ (∑' k : ℕ, ‖taylorCoeffCLM p k f‖ * r ^ k) -
      ∑ k ∈ Finset.range N, ‖taylorCoeffCLM p k f‖ * r ^ k :=
    sub_nonneg.mpr (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦
      mul_nonneg (_root_.norm_nonneg _) (pow_nonneg hr0 _))
  rw [norm_sub_rev]
  refine norm_le_of_forall_apply_le _ hnn fun z hz ↦ ?_
  have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := mul_mem_ball hr0 hr1 hz
  have hq_val : (∑ k ∈ Finset.range N, (taylorCoeffCLM p k f * (r : ℂ) ^ k) • monomial p k) z =
      ∑ k ∈ Finset.range N, taylorCoeffCLM p k f * ((r : ℂ) * z) ^ k := by
    have hev : ∀ u : Finset ℕ,
        (∑ k ∈ u, (taylorCoeffCLM p k f * (r : ℂ) ^ k) • monomial p k) z =
        ∑ k ∈ u, taylorCoeffCLM p k f * ((r : ℂ) * z) ^ k := fun u ↦ by
      induction u using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_apply]
      | cons a u _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply,
          monomial_apply_of_mem p a hz, ih, mul_pow]; ring
    exact hev (Finset.range N)
  rw [sub_apply, radDil_apply_of_mem r hr0 hr1 f hz, hq_val]
  have hterm_le : ∀ k : ℕ, ‖taylorCoeffCLM p (k + N) f * ((r : ℂ) * z) ^ (k + N)‖ ≤
      ‖taylorCoeffCLM p (k + N) f‖ * r ^ (k + N) := fun k ↦ by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hr0 _)
      (pow_le_one₀ (_root_.norm_nonneg z) (mem_ball_zero_iff.mp hz).le)) (_root_.norm_nonneg _)
  have htail_abs := (summable_nat_add_iff N).mpr hsum
  have htail_norm := htail_abs.of_nonneg_of_le (fun _ ↦ _root_.norm_nonneg _) hterm_le
  rw [show f ((r : ℂ) * z) - ∑ k ∈ Finset.range N, taylorCoeffCLM p k f * ((r : ℂ) * z) ^ k =
      ∑' k : ℕ, taylorCoeffCLM p (k + N) f * ((r : ℂ) * z) ^ (k + N) by
    rw [← (hasSum_taylorCoeffCLM_mul_pow f hrz).tsum_eq, sub_eq_iff_eq_add, add_comm,
      (hasSum_taylorCoeffCLM_mul_pow f hrz).summable.sum_add_tsum_nat_add N]]
  refine (norm_tsum_le_tsum_norm htail_norm).trans
    ((htail_norm.tsum_le_tsum hterm_le htail_abs).trans ?_)
  rw [eq_sub_iff_add_eq.mpr (add_comm _ _ |>.trans (hsum.sum_add_tsum_nat_add N))]

/-- Every radial dilation `radDil p r hr0 hr1 f` (`0 < p < ∞`, `r ∈ [0, 1)`) lies in the closure
of the complex span of the analytic monomials `Set.range (monomial p)` in `DiskHardyFSpace p`. -/
theorem radDil_mem_closure_span_monomial {p : ℝ} [Fact (0 < p)] (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : DiskHardyFSpace p) :
    radDil p r hr0 hr1 f ∈
      closure (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardyFSpace p)) :=
  mem_closure_of_tendsto (tendsto_sum_taylorCoeffCLM_radDil r hr0 hr1 f)
    (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- Any `f : DiskHardyFSpace p` (`0 < p < ∞`) admitting a continuous extension to
`Metric.closedBall (0 : ℂ) 1` lies in the closure of `Submodule.span ℂ (Set.range (monomial p))`. -/
theorem mem_closure_span_monomial_of_continuousOn {p : ℝ} [Fact (0 < p)] (f : DiskHardyFSpace p)
    (g : ℂ → ℂ) (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hfg : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    f ∈ closure (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardyFSpace p)) := by
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hg
  obtain ⟨hr_mem, hr_tend⟩ := tendsto_one_sub_div_add_two zero_lt_one
  set rk : ℕ → ℝ := fun k ↦ 1 - (1 - 0) / ((k : ℝ) + 2)
  have hrk_lim : Tendsto (fun k : ℕ ↦ radDil p (rk k) (hr_mem k).1.le (hr_mem k).2 f)
      atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    have h1r : Tendsto (fun k : ℕ ↦ 1 - rk k) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hr_tend.mono_right nhdsWithin_le_nhds)
    obtain ⟨N, hN⟩ := (tendsto_order.mp h1r).2 δ hδ |> eventually_atTop.mp
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    refine (norm_le_of_forall_apply_le _ (half_pos hε).le fun z hz ↦ ?_).trans_lt (half_lt_self hε)
    have hrz : (rk k : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      mul_mem_ball (hr_mem k).1.le (hr_mem k).2 hz
    rw [sub_apply, radDil_apply_of_mem _ (hr_mem k).1.le (hr_mem k).2 f hz, hfg hrz, hfg hz,
      ← Complex.dist_eq]
    have hdist : dist ((rk k : ℂ) * z) z < δ := by
      rw [dist_comm, Complex.dist_eq,
        show z - (rk k : ℂ) * z = ((1 - rk k : ℝ) : ℂ) * z by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hr_mem k).2.le)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (hr_mem k).2.le)
        (mem_ball_zero_iff.mp hz).le).trans_lt (hN k hk)
    exact (hδ_unif _ (ball_subset_closedBall hrz) _ (ball_subset_closedBall hz) hdist).le
  have hmem : f ∈ closure (closure
      (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardyFSpace p))) :=
    mem_closure_of_tendsto hrk_lim (Eventually.of_forall fun k ↦
      radDil_mem_closure_span_monomial (rk k) (hr_mem k).1.le (hr_mem k).2 f)
  rwa [closure_closure] at hmem

/-- **Polynomial density in $H^p(\mathbb{D})$ across all `0 < p < ∞`**: the complex linear span of
the analytic monomials `Set.range (monomial p)` is dense in `DiskHardyFSpace p`. -/
theorem dense_span_monomial (p : ℝ) [Fact (0 < p)] :
    Dense (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardyFSpace p)) := fun f ↦ by
  obtain ⟨hr_mem, hr_tend⟩ := tendsto_one_sub_div_add_two zero_lt_one
  set rk : ℕ → ℝ := fun k ↦ 1 - (1 - 0) / ((k : ℝ) + 2)
  have hlim : Tendsto (fun k : ℕ ↦ radDil p (rk k) (hr_mem k).1.le (hr_mem k).2 f)
      atTop (𝓝 f) := ((tendsto_radDil p f).comp hr_tend).congr fun k ↦
    dite_eq_left ⟨(hr_mem k).1.le, (hr_mem k).2⟩
  have hmem : f ∈ closure (closure
      (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardyFSpace p))) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦
      radDil_mem_closure_span_monomial (rk k) (hr_mem k).1.le (hr_mem k).2 f)
  rwa [closure_closure] at hmem

end RadialDensityAndRieszFactorization

/-! ### Section 3: Power Functions `(1 - z) ^ (-s)` and Critical Sharpness for `0 < p < ∞` -/

section PowerFunctions

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp [hre]

private lemma differentiableOn_one_sub_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (-s)) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
    fun _ hz ↦ one_sub_mem_slitPlane_of_mem_ball hz

private lemma norm_cpow_neg_rpow_eq (p : ℝ) (s : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ‖w ^ (-s)‖ ^ p = ‖w ^ (-((p : ℂ) * s))‖ := by
  rw [Complex.norm_cpow_of_ne_zero hw, Complex.norm_cpow_of_ne_zero hw]
  have hre2 : (-((p : ℂ) * s)).re = -s.re * p := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have him2 : (-((p : ℂ) * s)).im = -(s.im * p) := by
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Complex.neg_re, Complex.neg_im, hre2, him2, div_eq_mul_inv, div_eq_mul_inv,
    ← Real.exp_neg, ← Real.exp_neg,
    Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg w) _) (Real.exp_pos _).le,
    ← Real.rpow_mul (_root_.norm_nonneg w), ← Real.exp_mul]
  congr 2; ring

private lemma radialMean_one_sub_cpow_eq (p : ℝ) (s : ℂ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 - z) ^ (-s)) r =
      DiskHardySpace.radialMean 1 (fun z : ℂ ↦ (1 - z) ^ (-((p : ℂ) * s))) r := by
  simp only [DiskHardySpace.radialMean_def, Real.rpow_one]
  congr 1; funext θ
  exact norm_cpow_neg_rpow_eq p s (Complex.slitPlane_ne_zero
    (one_sub_mem_slitPlane_of_mem_ball (mul_circleChar_mem_ball hr.1 hr.2 θ)))

/-- Exponent-scaling equivalence reducing `SatisfiesHardyBound p` for `z ↦ (1 - z) ^ (-s)`
to `SatisfiesHardyBound 1` for `z ↦ (1 - z) ^ (-(p * s))`. -/
theorem satisfiesHardyBound_one_sub_cpow_iff (p : ℝ) (s : ℂ) :
    DiskHardySpace.SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z) ^ (-s)) ↔
      DiskHardySpace.SatisfiesHardyBound 1 (fun z : ℂ ↦ (1 - z) ^ (-((p : ℂ) * s))) := by
  simp only [DiskHardySpace.satisfiesHardyBound_iff]
  exact exists_congr fun _ ↦ forall₂_congr fun _ hr ↦ by rw [radialMean_one_sub_cpow_eq p s hr]

/-- The canonical power function `z ↦ (1 - z) ^ (-s)` in `DiskHardyFSpace p` (`0 < p < ∞`) for any
`s : ℂ` with `s.re < 1 / p`. -/
noncomputable def powerSubOne (p : ℝ) [Fact (0 < p)] (s : ℂ) (hs : s.re < 1 / p) :
    DiskHardyFSpace p :=
  mkOfDifferentiableOn (fun z : ℂ ↦ (1 - z) ^ (-s))
    (by exact differentiableOn_one_sub_cpow s)
    (by
      let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
      have hp0 : 0 < p := Fact.out
      have hps : ((p : ℂ) * s).re < 1 / (1 : ℝ) := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          div_one]
        exact (mul_lt_mul_of_pos_left hs hp0).trans_eq (mul_one_div_cancel hp0.ne')
      let g₁ : DiskHardySpace 1 := DiskHardySpace.powerSubOne 1 ((p : ℂ) * s) hps
      refine (satisfiesHardyBound_one_sub_cpow_iff p s).mpr ⟨‖g₁‖ ^ (1 : ℝ), fun r hr ↦ ?_⟩
      simpa only [DiskHardySpace.radialMean_def,
        show ∀ θ, (1 - (r : ℂ) * circleChar θ) ^ (-((p : ℂ) * s)) =
          g₁ ((r : ℂ) * circleChar θ) from fun θ ↦
          (DiskHardySpace.powerSubOne_apply_of_mem _ hps
            (mul_circleChar_mem_ball hr.1 hr.2 θ)).symm] using
        DiskHardySpace.radialMean_le_norm_rpow g₁ hr)

@[simp]
theorem powerSubOne_apply_of_mem {p : ℝ} [Fact (0 < p)] (s : ℂ) (hs : s.re < 1 / p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : powerSubOne p s hs z = (1 - z) ^ (-s) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem powerSubOne_apply_of_notMem {p : ℝ} [Fact (0 < p)] (s : ℂ) (hs : s.re < 1 / p) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : powerSubOne p s hs z = 0 :=
  (powerSubOne p s hs).eq_zero_of_notMem hz

/-- Sharpness witness for `powerSubOne` across all `0 < p < ∞`: at the critical exponent
`s = 1 / p`, the function `z ↦ (1 - z) ^ (-(1 / p))` does not satisfy
`DiskHardySpace.SatisfiesHardyBound p`. -/
theorem not_satisfiesHardyBound_powerSubOne (p : ℝ) [Fact (0 < p)] :
    ¬ DiskHardySpace.SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z) ^ (-((1 / p : ℝ) : ℂ))) := by
  let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hp0 : 0 < p := Fact.out
  intro hb
  have hb1 := (satisfiesHardyBound_one_sub_cpow_iff p ((1 / p : ℝ) : ℂ)).mp hb
  rw [show (p : ℂ) * ((1 / p : ℝ) : ℂ) = ((1 / (1 : ℝ) : ℝ) : ℂ) by
    rw [← Complex.ofReal_mul, mul_one_div_cancel hp0.ne', div_one]] at hb1
  exact DiskHardySpace.not_satisfiesHardyBound_powerSubOne 1 hb1

end PowerFunctions

end DiskHardyFSpace

/-! ### Section 4: Non-Density of Polynomials in $H^\infty(\mathbb{D})$ -/

section HInftyNonDensity

/-- Canonical `ℂ`-algebra homomorphism evaluating complex polynomials at the coordinate element
`hInftyCoord` in `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
noncomputable def polynomialToHInfty :
    Polynomial ℂ →ₐ[ℂ] HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  Polynomial.aeval hInftyCoord

theorem polynomialToHInfty_def : polynomialToHInfty = Polynomial.aeval hInftyCoord := rfl

private lemma coe_hInftyCoord_pow_apply (n : ℕ) (z : Metric.ball (0 : ℂ) 1) :
    (hInftyCoord ^ n).val z = z.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ((hInftyCoord ^ n).val z) * (hInftyCoord.val z) = z.val ^ (n + 1)
    rw [ih, coe_hInftyCoord_apply, pow_succ]

/-- Evaluating `polynomialToHInfty P` at `z : Metric.ball (0 : ℂ) 1` equals `P.eval z.1`. -/
@[simp]
theorem coe_polynomialToHInfty_apply (P : Polynomial ℂ) (z : Metric.ball (0 : ℂ) 1) :
    (polynomialToHInfty P).val z = P.eval z.val := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.eval_add, ← hp, ← hq]; rfl
  | monomial n a =>
    rw [polynomialToHInfty_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Polynomial.eval_monomial]
    change a * (hInftyCoord ^ n).val z = a * z.val ^ n; rw [coe_hInftyCoord_pow_apply]

/-- Zero-extended evaluation of `polynomialToHInfty P` on `Metric.ball (0 : ℂ) 1`. -/
theorem bcfZeroExtend_polynomialToHInfty_of_mem (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend (polynomialToHInfty P).val z = P.eval z := by
  rw [bcfZeroExtend_of_mem _ hz, coe_polynomialToHInfty_apply]

/-- The image of `polynomialToHInfty` coincides with the `ℂ`-linear span of `{hInftyCoord ^ n}`. -/
theorem range_polynomialToHInfty_eq_span_hInftyCoord_pow :
    Set.range polynomialToHInfty =
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ hInftyCoord ^ n) :
        Set (HInftyBanachAlg (Metric.ball (0 : ℂ) 1))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P, rfl⟩
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | monomial n a =>
      rw [polynomialToHInfty_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, rfl⟩)
  · change (Submodule.span ℂ (Set.range fun n : ℕ ↦ hInftyCoord ^ n) :
        Set (HInftyBanachAlg (Metric.ball (0 : ℂ) 1))) ≤
      (polynomialToHInfty.range.toSubmodule : Set (HInftyBanachAlg (Metric.ball (0 : ℂ) 1)))
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨n, rfl⟩; exact ⟨Polynomial.X ^ n, by simp [polynomialToHInfty_def]⟩

private lemma re_add_one_div_sub_one (z : ℂ) :
    ((z + 1) / (z - 1)).re = (‖z‖ ^ 2 - 1) / ‖z - 1‖ ^ 2 := by
  rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply z]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, add_zero, sub_zero]; ring

private lemma sub_one_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z - 1 ≠ 0 := fun h ↦ by
  have hlt := mem_ball_zero_iff.mp hz
  rw [sub_eq_zero.mp h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma re_add_one_div_sub_one_neg_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((z + 1) / (z - 1)).re < 0 := by
  rw [re_add_one_div_sub_one]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact div_neg_of_neg_of_pos (by nlinarith [_root_.norm_nonneg z])
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_one_ne_zero_of_mem_ball hz)))

/-- The planar atomic singular inner function $z \mapsto \exp((z + 1) / (z - 1))$ satisfies
`IsBoundedHolomorphicOn` on `Metric.ball (0 : ℂ) 1`. -/
theorem isBoundedHolomorphicOn_singularInnerExpFun :
    IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1)
      (fun z : ℂ ↦ Complex.exp ((z + 1) / (z - 1))) := by
  refine isBoundedHolomorphicOn_iff.mpr ⟨?_, 1, zero_le_one, fun z hz ↦ ?_⟩
  · exact Complex.differentiable_exp.comp_differentiableOn
      (((differentiableOn_id.add (differentiableOn_const 1)).div
        (differentiableOn_id.sub (differentiableOn_const 1)))
        fun _ hz ↦ sub_one_ne_zero_of_mem_ball hz)
  · rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr (re_add_one_div_sub_one_neg_of_mem_ball hz).le

/-- The canonical atomic singular inner function $z \mapsto \exp((z + 1) / (z - 1))$ bundled as an
element of `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
noncomputable def singularInnerExp : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  toHInftyBanachAlg isBoundedHolomorphicOn_singularInnerExpFun

@[simp]
theorem coe_singularInnerExp_apply (z : Metric.ball (0 : ℂ) 1) :
    singularInnerExp.val z = Complex.exp ((z.val + 1) / (z.val - 1)) := rfl

theorem bcfZeroExtend_singularInnerExp_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend singularInnerExp.val z = Complex.exp ((z + 1) / (z - 1)) := by
  rw [bcfZeroExtend_of_mem _ hz, coe_singularInnerExp_apply]

/-- `singularInnerExp` has $H^\infty$ norm bounded above by `1`. -/
theorem norm_singularInnerExp_le_one : ‖singularInnerExp‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_
  change ‖singularInnerExp.val z‖ ≤ 1
  rw [coe_singularInnerExp_apply, Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr (re_add_one_div_sub_one_neg_of_mem_ball z.property).le

private noncomputable def cayleyLeft (ζ : ℂ) : ℂ := (ζ + 1) / (ζ - 1)

private lemma cayleyLeft_sub_one_ne_zero {ζ : ℂ} (hζ : ζ.re < 0) : ζ - 1 ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre; linarith

private lemma cayleyLeft_mem_ball {ζ : ℂ} (hζ : ζ.re < 0) :
    cayleyLeft ζ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, cayleyLeft, norm_div,
    div_lt_one (norm_pos_iff.mpr (cayleyLeft_sub_one_ne_zero hζ))]
  have hsq : ‖ζ + 1‖ ^ 2 < ‖ζ - 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, add_zero, sub_zero]; nlinarith
  nlinarith [_root_.norm_nonneg (ζ + 1), _root_.norm_nonneg (ζ - 1)]

private lemma cayleyLeft_involutive {ζ : ℂ} (hζ : ζ.re < 0) :
    (cayleyLeft ζ + 1) / (cayleyLeft ζ - 1) = ζ := by
  have hne : ζ - 1 ≠ 0 := cayleyLeft_sub_one_ne_zero hζ
  dsimp [cayleyLeft]
  have h1 : (ζ + 1) / (ζ - 1) + 1 = 2 * ζ / (ζ - 1) := by field_simp [hne]; ring
  have h2 : (ζ + 1) / (ζ - 1) - 1 = 2 / (ζ - 1) := by field_simp [hne]; ring
  rw [h1, h2]; field_simp [hne]

private lemma singularInnerExp_cayleyLeft {ζ : ℂ} (hζ : ζ.re < 0) :
    singularInnerExp.val ⟨cayleyLeft ζ, cayleyLeft_mem_ball hζ⟩ = Complex.exp ζ := by
  rw [coe_singularInnerExp_apply, cayleyLeft_involutive hζ]

private lemma norm_cayleyLeft_sub_one {ζ : ℂ} (hζ : ζ.re < 0) :
    ‖cayleyLeft ζ - 1‖ = 2 / ‖ζ - 1‖ := by
  have hne : ζ - 1 ≠ 0 := cayleyLeft_sub_one_ne_zero hζ
  have h2 : cayleyLeft ζ - 1 = 2 / (ζ - 1) := by dsimp [cayleyLeft]; field_simp [hne]; ring
  rw [h2, norm_div, Complex.norm_ofNat]

private lemma tendsto_inv_add_two : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  simpa only [one_div] using h1

private lemma exists_tangential_cayley_seq :
    ∃ (w : ℕ → ℂ) (hw : ∀ n, w n ∈ Metric.ball (0 : ℂ) 1),
      Tendsto w atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ‖singularInnerExp.val ⟨w n, hw n⟩‖) atTop (𝓝 1) := by
  set a : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
  set ζ : ℕ → ℂ := fun n ↦ -(((a n)⁻¹ : ℝ) : ℂ) + (a n : ℂ) * Complex.I
  have hζ_re : ∀ n : ℕ, (ζ n).re = -(a n)⁻¹ := fun n ↦ by
    simp only [ζ, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im]; ring
  have hζ_neg : ∀ n : ℕ, (ζ n).re < 0 := fun n ↦
    (hζ_re n).trans_lt (neg_neg_of_pos (inv_pos.mpr (ha_pos n)))
  refine ⟨fun n ↦ cayleyLeft (ζ n), fun n ↦ cayleyLeft_mem_ball (hζ_neg n), ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2a : Tendsto (fun n : ℕ ↦ 2 * (a n)⁻¹) atTop (𝓝 0) := by
      simpa only [a, mul_zero] using tendsto_inv_add_two.const_mul 2
    refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun n ↦ ?_) h2a
    rw [norm_cayleyLeft_sub_one (hζ_neg n), div_eq_mul_inv]
    have him : a n ≤ ‖ζ n - 1‖ := by
      have h1 := Complex.abs_im_le_norm (ζ n - 1)
      have h2 : (ζ n - 1).im = a n := by simp [ζ]
      rwa [h2, abs_of_pos (ha_pos n)] at h1
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (ha_pos n) him) zero_le_two
  · have hcongr : (fun n : ℕ ↦
        ‖singularInnerExp.val ⟨cayleyLeft (ζ n), cayleyLeft_mem_ball (hζ_neg n)⟩‖) =
        fun n : ℕ ↦ Real.exp (-(a n)⁻¹) := funext fun n ↦ by
      rw [singularInnerExp_cayleyLeft (hζ_neg n), Complex.norm_exp, hζ_re n]
    rw [hcongr]
    have hneg : Tendsto (fun n : ℕ ↦ -(a n)⁻¹) atTop (𝓝 0) := by
      simpa only [a, neg_zero] using tendsto_inv_add_two.neg
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg

/-- The $H^\infty$ norm of `singularInnerExp` equals `1`. -/
theorem norm_singularInnerExp : ‖singularInnerExp‖ = 1 := by
  obtain ⟨w, hw, -, hFw⟩ := exists_tangential_cayley_seq
  exact le_antisymm norm_singularInnerExp_le_one (le_of_tendsto hFw
    (Eventually.of_forall fun n ↦
      BoundedContinuousFunction.norm_coe_le_norm singularInnerExp.val ⟨w n, hw n⟩))

/-- **Singular inner witness against polynomial approximation**: `singularInnerExp` does not belong
to the $H^\infty(\mathbb{D})$ norm-closure of `Set.range polynomialToHInfty`. -/
theorem not_mem_closure_range_polynomialToHInfty :
    singularInnerExp ∉ closure (Set.range polynomialToHInfty) := by
  intro hmem
  obtain ⟨_, ⟨P, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / 4 : ℝ) (by norm_num)
  rw [dist_eq_norm] at hdist
  obtain ⟨w, hw_mem, hw_lim, hFw_lim⟩ := exists_tangential_cayley_seq
  set a : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
  set η : ℕ → ℂ := fun n ↦ -(a n : ℂ)
  have hη_re : ∀ n : ℕ, (η n).re = -a n := fun n ↦ by simp [η]
  have hη_neg : ∀ n : ℕ, (η n).re < 0 := fun n ↦
    (hη_re n).trans_lt (neg_neg_of_pos (ha_pos n))
  set z : ℕ → ℂ := fun n ↦ cayleyLeft (η n)
  have hz_mem : ∀ n : ℕ, z n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ cayleyLeft_mem_ball (hη_neg n)
  have hz_lim : Tendsto z atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2a_zero : Tendsto (fun n : ℕ ↦ 2 * (a n)⁻¹) atTop (𝓝 0) := by
      simpa only [a, mul_zero] using tendsto_inv_add_two.const_mul 2
    refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun n ↦ ?_) h2a_zero
    rw [norm_cayleyLeft_sub_one (hη_neg n), div_eq_mul_inv]
    have hre : a n ≤ ‖η n - 1‖ := by
      have h1 := Complex.abs_re_le_norm (η n - 1)
      have h2 : (η n - 1).re = -(a n + 1) := by simp [η]; ring
      rw [h2, abs_neg, abs_of_pos (by linarith [ha_pos n])] at h1; linarith
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (ha_pos n) hre) zero_le_two
  have hP_diff : Tendsto (fun n : ℕ ↦ ‖P.eval (w n) - P.eval (z n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, _root_.norm_zero] using
      (((P.continuous.tendsto 1).comp hw_lim).sub ((P.continuous.tendsto 1).comp hz_lim)).norm
  have hFz_lim : Tendsto (fun n : ℕ ↦ ‖singularInnerExp.val ⟨z n, hz_mem n⟩‖) atTop (𝓝 0) := by
    have hcongr : (fun n : ℕ ↦ ‖singularInnerExp.val ⟨z n, hz_mem n⟩‖) =
        fun n : ℕ ↦ Real.exp (-a n) := funext fun n ↦ by
      rw [singularInnerExp_cayleyLeft (hη_neg n), Complex.norm_exp, hη_re n]
    rw [hcongr]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
  have hstep_le : ∀ n : ℕ,
      ‖singularInnerExp.val ⟨w n, hw_mem n⟩‖ - ‖singularInnerExp.val ⟨z n, hz_mem n⟩‖ ≤
        1 / 2 + ‖P.eval (w n) - P.eval (z n)‖ := fun n ↦ by
    have happrox : ∀ u : Metric.ball (0 : ℂ) 1,
        ‖singularInnerExp.val u - P.eval u.val‖ ≤ 1 / 4 := fun u ↦ by
      rw [← coe_polynomialToHInfty_apply P u]
      exact (BoundedContinuousFunction.norm_coe_le_norm
        (singularInnerExp - polynomialToHInfty P).val u).trans hdist.le
    have hw_bd := happrox ⟨w n, hw_mem n⟩
    have hz_bd := norm_sub_rev (P.eval (z n)) _ ▸ happrox ⟨z n, hz_mem n⟩
    have htri1 := norm_sub_norm_le (singularInnerExp.val ⟨w n, hw_mem n⟩)
      (singularInnerExp.val ⟨z n, hz_mem n⟩)
    have htri2 : ‖singularInnerExp.val ⟨w n, hw_mem n⟩ - singularInnerExp.val ⟨z n, hz_mem n⟩‖ ≤
        ‖singularInnerExp.val ⟨w n, hw_mem n⟩ - P.eval (w n)‖ +
          (‖P.eval (w n) - P.eval (z n)‖ +
            ‖P.eval (z n) - singularInnerExp.val ⟨z n, hz_mem n⟩‖) := by
      rw [show singularInnerExp.val ⟨w n, hw_mem n⟩ - singularInnerExp.val ⟨z n, hz_mem n⟩ =
          (singularInnerExp.val ⟨w n, hw_mem n⟩ - P.eval (w n)) +
            ((P.eval (w n) - P.eval (z n)) +
              (P.eval (z n) - singularInnerExp.val ⟨z n, hz_mem n⟩)) by ring]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    linarith
  have h1le := le_of_tendsto_of_tendsto (hFw_lim.sub hFz_lim) (tendsto_const_nhds.add hP_diff)
    (Eventually.of_forall hstep_le)
  linarith

/-- **Polynomials are not norm-dense in $H^\infty(\mathbb{D})$**: `polynomialToHInfty` does not
have dense range in `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
theorem not_dense_range_polynomialToHInfty : ¬ DenseRange polynomialToHInfty :=
  fun hd ↦ not_mem_closure_range_polynomialToHInfty (hd singularInnerExp)

/-- **Coordinate powers do not span a norm-dense subspace of $H^\infty(\mathbb{D})$**: the complex
linear span of `{hInftyCoord ^ n | n : ℕ}` is not dense in
`HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
theorem not_dense_span_hInftyCoord_pow :
    ¬ Dense (Submodule.span ℂ (Set.range fun n : ℕ ↦ hInftyCoord ^ n) :
      Set (HInftyBanachAlg (Metric.ball (0 : ℂ) 1))) := by
  rw [dense_iff_closure_eq, ← range_polynomialToHInfty_eq_span_hInftyCoord_pow,
    ← dense_iff_closure_eq]
  exact not_dense_range_polynomialToHInfty

end HInftyNonDensity

end Complex
