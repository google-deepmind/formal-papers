/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Complex Disc Hardy Spaces $H^p(\mathbb{D})$ ($1 \le p < \infty$): Core API

This module constructs the canonical Banach space `Complex.DiskHardySpace p` representing the
classical Hardy space $H^p(\mathbb{D})$ ($1 \le p < \infty$) of holomorphic functions on the open
unit disc `Metric.ball (0 : ℂ) 1` with uniformly bounded radial $L^p$ means, and establishes its
Banach-space structure, continuous evaluation and Taylor-coefficient functionals, Schwarz
conjugation involution, contractive radial-dilation operators, and power-function sharpness:

1. **Banach space & radial means**: `DiskHardySpace p` (`FunLike`, `@[ext]`, `NormedAddCommGroup`
   via `MeasureTheory.eLpNorm_add_le`, `NormedSpace ℂ`, `NormedSpace ℝ`, `CompleteSpace`),
   `mkOfDifferentiableOn`, `differentiableOn`, `analyticAt`, `eq_zero_of_notMem`, `radialMean`
   (monotonicity, `iSup`/limit formulas, interval-integral bridge), and interior bounds
   `norm_apply_le`, `norm_apply_le_two_div`.
2. **Monomials, functionals, conjugation & radial dilations**: `monomial`, `norm_monomial`,
   `nontrivial`, `evalCLM`, `taylorCoeffCLM`, `taylorCoeffCLM_eq_iteratedDeriv`,
   `taylorCoeffCLM_monomial`, `ext_of_taylorCoeffCLM_eq`, `hasSum_taylorCoeffCLM_mul_pow`,
   `conjInvolution`, `radDil`, `norm_radDil_rpow`, `norm_radDil_le`, `taylorCoeffCLM_radDil`,
   `radDil_mem_closure_span_monomial`, and `mem_closure_span_monomial_of_continuousOn`.
3. **Power functions & sharpness**: `powerSubOne` for `z ↦ (1 - z) ^ (-s)` (`s.re < 1 / p`),
   `powerSubOne_apply_of_mem`, and critical-exponent non-membership
   `not_satisfiesHardyBound_powerSubOne` at `s = 1 / p`.

Strong radial convergence, polynomial density, $H^2$ Parseval, and the isometric boundary $L^p$
embedding live in `PaperLib.Analysis.Complex.DiskSpace.RadialDensity`.

## References

* Jianjun Jin, *On the Hilbert-type operators acting from function spaces into sequence spaces*,
  arXiv:2206.07265 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Section 1: Disc Hardy Space $H^p(\mathbb{D})$ and Banach Space Structure -/

/-- The classical Hardy space $H^p(\mathbb{D})$ ($1 \le p < \infty$) of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (normalized to `0` outside the open unit disc) with uniformly bounded
radial $L^p$ means, realized via `PolydiscHardy p 1`. -/
structure DiskHardySpace (p : ℝ) where
  /-- The underlying one-variable polydisc Hardy function. -/
  toPolydisc : PolydiscHardy p 1

namespace DiskHardySpace

section Core

variable {p : ℝ}

/-- The radial $p$-th power mean $\int_{\mathbb{T}} |f(r e^{2\pi i \theta})|^p \, d\theta$ with
respect to `PolydiscHardyCore.unitCircleMeasure`. -/
noncomputable def radialMean (p : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
    ∂PolydiscHardyCore.unitCircleMeasure

/-- Definitional formula for `Complex.DiskHardySpace.radialMean`. -/
theorem radialMean_def (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    radialMean p f r =
      ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := rfl

/-- Uniform boundedness of the radial $L^p$ means of `f : ℂ → ℂ` on `[0, 1)`. -/
def SatisfiesHardyBound (p : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → radialMean p f r ≤ M

/-- Definitional equivalence for `Complex.DiskHardySpace.SatisfiesHardyBound`. -/
theorem satisfiesHardyBound_iff (p : ℝ) (f : ℂ → ℂ) :
    SatisfiesHardyBound p f ↔
      ∃ M : ℝ, ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → radialMean p f r ≤ M := Iff.rfl

private lemma integral_polydiscTorusMeasure_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : (Fin 1 → AddCircle (1 : ℝ)) → E) :
    ∫ θ, g θ ∂polydiscTorusMeasure 1 =
      ∫ θ₀, g (fun _ : Fin 1 ↦ θ₀) ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  exact (hmp.symm.integral_comp' g).symm

private lemma polydiscRadialMean_one_eq_radialMean (p : ℝ) (f : (Fin 1 → ℂ) → ℂ)
    (r : Fin 1 → ℝ) :
    polydiscRadialMean p f r = radialMean p (fun z ↦ f (fun _ ↦ z)) (r 0) := by
  rw [polydiscRadialMean_def, radialMean_def, integral_polydiscTorusMeasure_one]
  congr 1; funext θ₀
  have hpt : polydiscRadialPoint r (fun _ : Fin 1 ↦ θ₀) =
      fun _ : Fin 1 ↦ (r 0 : ℂ) * PolydiscHardyCore.circleChar θ₀ := by
    ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
  rw [hpt]

/-- A constant tuple `(fun _ : Fin 1 ↦ z)` lies in `unitPolydisc 1` iff `z ∈ ball 0 1`. -/
lemma mem_unitPolydisc_one_iff {z : ℂ} :
    (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
  simp [mem_unitPolydisc_iff, Metric.mem_ball, dist_zero_right]

/-- Function-like coercion evaluating `f : DiskHardySpace p` on `ℂ`. -/
instance instFunLike : FunLike (DiskHardySpace p) ℂ ℂ where
  coe f z := f.toPolydisc (fun _ ↦ z)
  coe_injective f g h := by
    cases f with | mk fp =>
    cases g with | mk gp =>
    congr 1; apply PolydiscHardy.ext; intro z _
    have hfun : fp (fun _ ↦ z 0) = gp (fun _ ↦ z 0) := congrFun h (z 0)
    rwa [show (fun _ : Fin 1 ↦ z 0) = z from funext fun i ↦ by fin_cases i; rfl] at hfun

/-- Evaluation of `f : DiskHardySpace p` in terms of `f.toPolydisc`. -/
theorem apply_eq_toPolydisc (f : DiskHardySpace p) (z : ℂ) :
    f z = f.toPolydisc (fun _ ↦ z) := rfl

/-- Every element of `DiskHardySpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (f : DiskHardySpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    f z = 0 :=
  f.toPolydisc.eq_zero_of_notMem (mt mem_unitPolydisc_one_iff.mp hz)

/-- Two elements of `DiskHardySpace p` coincide if and only if they agree on `Metric.ball 0 1`. -/
@[ext]
theorem ext {f g : DiskHardySpace p} (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every element of `DiskHardySpace p` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskHardySpace p) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
  f.toPolydisc.differentiableOn.comp
    (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
    fun _ hz ↦ mem_unitPolydisc_one_iff.mpr hz

/-- Every element of `DiskHardySpace p` is analytic at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  f.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hz)

/-- Every element of `DiskHardySpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskHardySpace p) : ContinuousOn f (Metric.ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Construct an element of `DiskHardySpace p` from any holomorphic function on `Metric.ball 0 1`
satisfying `SatisfiesHardyBound p f`. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesHardyBound p f) : DiskHardySpace p :=
  ⟨PolydiscHardy.mkOfDifferentiableOn (fun z : Fin 1 → ℂ ↦ f (z 0))
    (hf.comp (differentiable_apply 0).differentiableOn fun z hz ↦
      mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    ((satisfiesPolydiscHardyBound_iff p 1 _).mpr <| by
      rcases hb with ⟨M, hM⟩
      exact ⟨M, fun r hr ↦
        (polydiscRadialMean_one_eq_radialMean p _ r).trans_le (hM (r 0) (hr 0))⟩)⟩

@[simp] theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hb : SatisfiesHardyBound p f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : mkOfDifferentiableOn f hf hb z = f z :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ (mem_unitPolydisc_one_iff.mpr hz)

@[simp] theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hb : SatisfiesHardyBound p f)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : mkOfDifferentiableOn f hf hb z = 0 :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_notMem _ _ (mt mem_unitPolydisc_one_iff.mp hz)

/-- Interval-integral formula for `radialMean p f r`:
`(2 * Real.pi)⁻¹ * ∫ θ in 0..2π, ‖f (r * exp (I * θ))‖ ^ p`. -/
theorem radialMean_eq_intervalIntegral (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    radialMean p f r =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [radialMean_def, PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      ‖f ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)))‖ ^ p =
      ‖f ((r : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)))‖ ^ p := fun t ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real,
      show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring]
  simp_rw [hcomp]
  simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'

/-- Nonnegativity of `radialMean`. -/
theorem radialMean_nonneg (p : ℝ) (f : ℂ → ℂ) (r : ℝ) : 0 ≤ radialMean p f r :=
  MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p

/-- Monotonicity of `radialMean p f r` in `r ∈ [0, 1)` for holomorphic `f` on `ball 0 1`. -/
theorem radialMean_mono {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    radialMean p f r₁ ≤ radialMean p f r₂ :=
  PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn hf hp hr₁ hr₁₂ hr₂

/-- Pointwise negation on `DiskHardySpace p`. -/
instance instNeg : Neg (DiskHardySpace p) where neg f := ⟨-f.toPolydisc⟩

/-- Pointwise complex scalar multiplication on `DiskHardySpace p`. -/
instance instSMulComplex : SMul ℂ (DiskHardySpace p) where smul c f := ⟨c • f.toPolydisc⟩

@[simp] theorem neg_apply (f : DiskHardySpace p) (z : ℂ) : (-f) z = -f z :=
  PolydiscHardy.neg_apply f.toPolydisc (fun _ ↦ z)

@[simp] theorem smul_apply (c : ℂ) (f : DiskHardySpace p) (z : ℂ) : (c • f) z = c * f z :=
  PolydiscHardy.smul_apply c f.toPolydisc (fun _ ↦ z)

/-- The canonical norm on `DiskHardySpace p`, given by `‖f.toPolydisc‖`. -/
noncomputable instance instNorm : Norm (DiskHardySpace p) where norm f := ‖f.toPolydisc‖

/-- Unfolding of `‖f‖` to `‖f.toPolydisc‖` on `DiskHardySpace p`. -/
theorem norm_eq_toPolydisc (f : DiskHardySpace p) : ‖f‖ = ‖f.toPolydisc‖ := rfl

end Core

section BanachSpace

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out

private lemma hp_ge_one : (1 : ℝ) ≤ p := Fact.out

/-- Zero element of `DiskHardySpace p`. -/
instance instZero : Zero (DiskHardySpace p) where
  zero := let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩; ⟨0⟩

/-- Pointwise addition on `DiskHardySpace p`. -/
instance instAdd : Add (DiskHardySpace p) where
  add f g := let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
    ⟨f.toPolydisc + g.toPolydisc⟩

/-- Pointwise subtraction on `DiskHardySpace p`. -/
instance instSub : Sub (DiskHardySpace p) where
  sub f g := let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
    ⟨f.toPolydisc - g.toPolydisc⟩

@[simp] theorem zero_apply (z : ℂ) : (0 : DiskHardySpace p) z = 0 := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  exact PolydiscHardy.zero_apply (p := p) (d := 1) (fun _ ↦ z)

@[simp] theorem add_apply (f g : DiskHardySpace p) (z : ℂ) : (f + g) z = f z + g z := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩; exact PolydiscHardy.add_apply f.toPolydisc g.toPolydisc _

@[simp] theorem sub_apply (f g : DiskHardySpace p) (z : ℂ) : (f - g) z = f z - g z := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩; exact PolydiscHardy.sub_apply f.toPolydisc g.toPolydisc _

/-- Additive commutative group structure on `DiskHardySpace p`. -/
instance instAddCommGroup : AddCommGroup (DiskHardySpace p) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext fun z _ ↦ by rw [add_apply, add_apply, add_apply, add_apply, add_assoc]
  zero_add f := ext fun z _ ↦ by rw [add_apply, zero_apply, zero_add]
  add_zero f := ext fun z _ ↦ by rw [add_apply, zero_apply, add_zero]
  neg_add_cancel f := ext fun z _ ↦ by rw [add_apply, neg_apply, zero_apply, neg_add_cancel]
  add_comm f g := ext fun z _ ↦ by rw [add_apply, add_apply, add_comm]
  sub_eq_add_neg f g := ext fun z _ ↦ by rw [sub_apply, add_apply, neg_apply, sub_eq_add_neg]

/-- Complex vector space structure on `DiskHardySpace p`. -/
instance instModuleComplex : Module ℂ (DiskHardySpace p) where
  one_smul f := ext fun z _ ↦ by rw [smul_apply, one_mul]
  mul_smul c₁ c₂ f := ext fun z _ ↦ by rw [smul_apply, smul_apply, smul_apply, mul_assoc]
  smul_zero c := ext fun z _ ↦ by rw [smul_apply, zero_apply, mul_zero]
  smul_add c f g := ext fun z _ ↦ by
    rw [smul_apply, add_apply, add_apply, smul_apply, smul_apply, mul_add]
  add_smul c₁ c₂ f := ext fun z _ ↦ by
    rw [smul_apply, add_apply, smul_apply, smul_apply, add_mul]
  zero_smul f := ext fun z _ ↦ by rw [smul_apply, zero_apply, zero_mul]

/-- Real vector space structure on `DiskHardySpace p` induced from `ℂ`. -/
noncomputable instance instModuleReal : Module ℝ (DiskHardySpace p) :=
  Module.compHom (DiskHardySpace p) (algebraMap ℝ ℂ)

/-- Compatibility of real and complex scalar multiplication on `DiskHardySpace p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskHardySpace p) where
  smul_assoc r c f := ext fun z _ ↦ by
    change ((r : ℂ) * c) * f z = (r : ℂ) * (c * f z); rw [mul_assoc]

@[simp] theorem real_smul_apply (r : ℝ) (f : DiskHardySpace p) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := smul_apply (r : ℂ) f z

private lemma toPolydisc_sub (f g : DiskHardySpace p) :
    let _ : Fact (0 < p) := ⟨hp_pos⟩
    (f - g).toPolydisc = f.toPolydisc - g.toPolydisc := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  apply PolydiscHardy.ext; intro z _
  rw [show z = (fun _ : Fin 1 ↦ z 0) from funext fun i ↦ by fin_cases i; rfl,
    ← apply_eq_toPolydisc, sub_apply, PolydiscHardy.sub_apply, apply_eq_toPolydisc,
    apply_eq_toPolydisc]

private lemma radialMean_add_rpow_le (f g : DiskHardySpace p) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialMean p (fun z ↦ f z + g z) r ^ (1 / p) ≤
      radialMean p f r ^ (1 / p) + radialMean p g r ^ (1 / p) := by
  have hp0 : 0 < p := hp_pos
  set μ := PolydiscHardyCore.unitCircleMeasure
  set u : AddCircle (1 : ℝ) → ℂ := fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  set v : AddCircle (1 : ℝ) → ℂ := fun θ ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  have hmaps : ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
  have hu_cont : Continuous u := f.continuousOn.comp_continuous
    (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmaps
  have hv_cont : Continuous v := g.continuousOn.comp_continuous
    (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmaps
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp_ge_one
  have h_eLp_eq : ∀ w : AddCircle (1 : ℝ) → ℂ, Continuous w →
      eLpNorm w q μ = ENNReal.ofReal ((∫ θ, ‖w θ‖ ^ p ∂μ) ^ (1 / p)) := fun w hw ↦ by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hw.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp0.le]
    have hint : Integrable (fun θ ↦ ‖w θ‖ ^ p) μ :=
      (hw.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show (∫⁻ θ, ‖w θ‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ θ, ‖w θ‖ ^ p ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      congr 1; funext θ
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le],
      ← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p) (by positivity)]
  have hnn : ∀ w : AddCircle (1 : ℝ) → ℂ,
      0 ≤ (∫ θ, ‖w θ‖ ^ p ∂μ) ^ (1 / p) := fun w ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p) _
  have htri := eLpNorm_add_le (f := u) (g := v) (μ := μ) hq1
  rw [h_eLp_eq (u + v) (hu_cont.add hv_cont), h_eLp_eq u hu_cont, h_eLp_eq v hv_cont,
    ← ENNReal.ofReal_add (hnn u) (hnn v)] at htri
  simpa only [radialMean_def, u, v, Pi.add_apply] using
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn u) (hnn v))).mp htri

private lemma norm_toPolydisc_add_le (f g : DiskHardySpace p) :
    ‖(f + g).toPolydisc‖ ≤ ‖f.toPolydisc‖ + ‖g.toPolydisc‖ := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  have hp0 : 0 < p := hp_pos
  have hf_nn : 0 ≤ ‖f.toPolydisc‖ := PolydiscHardy.norm_nonneg f.toPolydisc
  have hg_nn : 0 ≤ ‖g.toPolydisc‖ := PolydiscHardy.norm_nonneg g.toPolydisc
  have hrpow : ‖(f + g).toPolydisc‖ ^ p ≤ (‖f.toPolydisc‖ + ‖g.toPolydisc‖) ^ p := by
    rw [PolydiscHardy.norm_rpow_eq_iSup]
    have : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
    rw [polydiscRadialMean_one_eq_radialMean,
      show (fun z ↦ (f + g).toPolydisc (fun _ ↦ z)) = fun z ↦ f z + g z from
        funext fun z ↦ add_apply f g z]
    have hf_le : radialMean p f (r 0) ≤ ‖f.toPolydisc‖ ^ p :=
      (polydiscRadialMean_one_eq_radialMean p f.toPolydisc r).symm.trans_le
        (PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc hr)
    have hg_le : radialMean p g (r 0) ≤ ‖g.toPolydisc‖ ^ p :=
      (polydiscRadialMean_one_eq_radialMean p g.toPolydisc r).symm.trans_le
        (PolydiscHardy.polydiscRadialMean_le_norm_rpow g.toPolydisc hr)
    have h1 : radialMean p (fun z ↦ f z + g z) (r 0) ^ (1 / p) ≤
        ‖f.toPolydisc‖ + ‖g.toPolydisc‖ := by
      calc radialMean p (fun z ↦ f z + g z) (r 0) ^ (1 / p)
          ≤ radialMean p f (r 0) ^ (1 / p) + radialMean p g (r 0) ^ (1 / p) :=
            radialMean_add_rpow_le f g (hr 0)
        _ ≤ (‖f.toPolydisc‖ ^ p) ^ (1 / p) + (‖g.toPolydisc‖ ^ p) ^ (1 / p) :=
            add_le_add (Real.rpow_le_rpow (radialMean_nonneg p f _) hf_le (by positivity))
              (Real.rpow_le_rpow (radialMean_nonneg p g _) hg_le (by positivity))
        _ = ‖f.toPolydisc‖ + ‖g.toPolydisc‖ := by
            rw [← Real.rpow_mul hf_nn, ← Real.rpow_mul hg_nn, mul_one_div_cancel hp0.ne',
              Real.rpow_one, Real.rpow_one]
    calc radialMean p (fun z ↦ f z + g z) (r 0)
        = (radialMean p (fun z ↦ f z + g z) (r 0) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul (radialMean_nonneg p _ _), one_div_mul_cancel hp0.ne',
            Real.rpow_one]
      _ ≤ (‖f.toPolydisc‖ + ‖g.toPolydisc‖) ^ p :=
          Real.rpow_le_rpow (Real.rpow_nonneg (radialMean_nonneg p _ _) _) h1 hp0.le
  have hfg_nn : 0 ≤ ‖(f + g).toPolydisc‖ := PolydiscHardy.norm_nonneg _
  calc ‖(f + g).toPolydisc‖ = (‖(f + g).toPolydisc‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hfg_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ ((‖f.toPolydisc‖ + ‖g.toPolydisc‖) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hfg_nn p) hrpow (by positivity)
    _ = ‖f.toPolydisc‖ + ‖g.toPolydisc‖ := by
        rw [← Real.rpow_mul (add_nonneg hf_nn hg_nn), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The canonical `NormedSpace.Core` witness on `DiskHardySpace p` for `1 ≤ p`. -/
theorem normedCore : NormedSpace.Core ℂ (DiskHardySpace p) where
  norm_nonneg f := PolydiscHardy.norm_nonneg f.toPolydisc
  norm_eq_zero_iff f := by
    let _ : Fact (0 < p) := ⟨hp_pos⟩
    rw [norm_eq_toPolydisc, PolydiscHardy.norm_eq_zero]
    exact ⟨fun h ↦ by cases f; congr, fun h ↦ by rw [h]; rfl⟩
  norm_smul c f := by
    let _ : Fact (0 < p) := ⟨hp_pos⟩
    exact PolydiscHardy.norm_smul c f.toPolydisc
  norm_triangle := norm_toPolydisc_add_le

/-- `DiskHardySpace p` is a normed additive commutative group under the Hardy $H^p$ norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (DiskHardySpace p) :=
  NormedAddCommGroup.ofCore normedCore

/-- `DiskHardySpace p` is a normed `ℂ`-vector space. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (DiskHardySpace p) :=
  NormedSpace.ofCore normedCore

/-- `DiskHardySpace p` is a normed `ℝ`-vector space by scalar restriction from `ℂ`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (DiskHardySpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskHardySpace p)

/-- Every radial mean of `f : DiskHardySpace p` on `[0, 1)` is bounded by `‖f‖ ^ p`. -/
theorem radialMean_le_norm_rpow (f : DiskHardySpace p) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialMean p f r ≤ ‖f‖ ^ p := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  exact (polydiscRadialMean_one_eq_radialMean p f.toPolydisc (fun _ ↦ r)).symm.trans_le
    (PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc (r := fun _ ↦ r) (fun _ ↦ hr))

/-- The $p$-th power of the `DiskHardySpace p` norm equals `⨆ r ∈ [0, 1), radialMean p f r`. -/
theorem norm_rpow_eq_iSup (f : DiskHardySpace p) :
    ‖f‖ ^ p = ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, radialMean p f r.val := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  rw [norm_eq_toPolydisc, PolydiscHardy.norm_rpow_eq_iSup]
  let e : {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} ≃
      {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
    { toFun := fun r ↦ ⟨r.val 0, r.property 0⟩, invFun :=
        fun r ↦ ⟨fun _ ↦ r.val, fun _ ↦ r.property⟩
      left_inv := fun r ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }
  rw [← e.iSup_comp]; congr 1; funext r
  exact polydiscRadialMean_one_eq_radialMean p f.toPolydisc r.val

/-- As `r → 1⁻`, `radialMean p f r` converges to `‖f‖ ^ p`. -/
theorem tendsto_radialMean (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ radialMean p f r) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  have h := PolydiscHardy.tendsto_polydiscRadialMean_diag f.toPolydisc
  rwa [show (fun t : ℝ ↦ polydiscRadialMean p f.toPolydisc (fun _ ↦ t)) =
      fun r : ℝ ↦ radialMean p f r from funext fun r ↦
    polydiscRadialMean_one_eq_radialMean p f.toPolydisc (fun _ ↦ r), ← norm_eq_toPolydisc] at h

/-- Bounding `‖f‖` from a uniform upper bound `radialMean p f r ≤ M ^ p`. -/
theorem norm_le_of_forall_radialMean_le (f : DiskHardySpace p) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → radialMean p f r ≤ M ^ p) :
    ‖f‖ ≤ M := by
  have hp0 : 0 < p := hp_pos
  have hrpow : ‖f‖ ^ p ≤ M ^ p := norm_rpow_eq_iSup f ▸ ciSup_le fun r ↦ h r.val r.property
  calc ‖f‖ = (‖f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg f) p) hrpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- `DiskHardySpace p` is a Banach space (`CompleteSpace`) for every `1 ≤ p`. -/
instance instCompleteSpace : CompleteSpace (DiskHardySpace p) := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toPolydisc) := by
    rw [_root_.cauchySeq_iff]; intro s hs
    rcases PolydiscHardy.uniformity_hasBasis.mem_iff.mp hs with ⟨ε, hε, hsub⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ hsub ?_⟩
    have hlt : ‖u m - u n‖ < ε := by simpa [dist_eq_norm] using hN m hm n hn
    change ‖(u m).toPolydisc - (u n).toPolydisc‖ < ε
    rwa [← toPolydisc_sub (u m) (u n)]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨g⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hg.eventually ((PolydiscHardy.nhds_hasBasis g).mem_of_mem hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev, norm_eq_toPolydisc, toPolydisc_sub ⟨g⟩ (u n)]
  exact hN n hn

/-- Pointwise interior bound `‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖`. -/
theorem norm_apply_le (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  simpa only [Fin.prod_univ_one, apply_eq_toPolydisc, norm_eq_toPolydisc] using
    PolydiscHardy.norm_apply_le f.toPolydisc (z := fun _ ↦ z) (mem_unitPolydisc_one_iff.mpr hz)

/-- Simplified interior bound `‖f z‖ ≤ (2 / (1 - ‖z‖)) ^ (1 / p) * ‖f‖`. -/
theorem norm_apply_le_two_div (f : DiskHardySpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (2 / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  have hp0 : 0 < p := hp_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact (norm_apply_le f hz).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg (by linarith [norm_nonneg z]) (sub_pos.mpr hz1).le)
      (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hz1).le) (by positivity))
    (norm_nonneg f))

end BanachSpace

/-! ### Section 2: Monomials, Functionals, Schwarz Conjugation, and Radial Dilations -/

section MonomialsAndFunctionals

/-- The analytic monomial `z ↦ z ^ n` in `DiskHardySpace p`. -/
noncomputable def monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) : DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  ⟨PolydiscHardy.monomial p 1 (fun _ ↦ n)⟩

@[simp] theorem monomial_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    monomial p n z = z ^ n := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  simpa [monomial, apply_eq_toPolydisc] using
    PolydiscHardy.monomial_apply_of_mem (p := p) (d := 1) (fun _ ↦ n)
      (mem_unitPolydisc_one_iff.mpr hz)

@[simp] theorem monomial_apply_of_notMem {p : ℝ} [Fact (1 ≤ p)] (n : ℕ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    monomial p n z = 0 := (monomial p n).eq_zero_of_notMem hz

@[simp] theorem norm_monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) : ‖monomial p n‖ = 1 := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  exact PolydiscHardy.norm_monomial p 1 (fun _ ↦ n)

/-- The constant monomial `1` is nonzero in `DiskHardySpace p`. -/
theorem monomial_zero_ne_zero (p : ℝ) [Fact (1 ≤ p)] : monomial p 0 ≠ 0 := fun h ↦ by
  have hn : ‖monomial p 0‖ = ‖(0 : DiskHardySpace p)‖ := congrArg norm h
  rw [norm_monomial, _root_.norm_zero] at hn; exact one_ne_zero hn

/-- Nontriviality instance for `DiskHardySpace p`. -/
instance nontrivial (p : ℝ) [Fact (1 ≤ p)] : Nontrivial (DiskHardySpace p) :=
  ⟨⟨monomial p 0, 0, monomial_zero_ne_zero p⟩⟩

/-- Continuous complex-linear point evaluation at `z ∈ Metric.ball (0 : ℂ) 1`. -/
noncomputable def evalCLM (p : ℝ) [Fact (1 ≤ p)] (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : DiskHardySpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p)) (fun f ↦ norm_apply_le f hz)

@[simp] theorem evalCLM_apply (p : ℝ) [Fact (1 ≤ p)] (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : DiskHardySpace p) :
    evalCLM p z hz f = f z := rfl

/-- Cauchy-integral bound on the `n`-th Taylor coefficient of `f : DiskHardySpace p` on any
radius `0 < r < 1`. -/
theorem norm_taylorCoeff_le_of_radius {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ≤
      ((1 + r) / (1 - r)) ^ (1 / p) * r⁻¹ ^ n * ‖f‖ := by
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r) :=
    f.differentiableOn.mono (closedBall_subset_ball hr1)
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul n (mem_ball_self hr0)
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖(1 / (z - 0) ^ (n + 1)) • f z‖ ≤
        r⁻¹ ^ (n + 1) * (((1 + r) / (1 - r)) ^ (1 / p) * ‖f‖) := fun z hz ↦ by
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    rw [smul_eq_mul, norm_mul, one_div, sub_zero, norm_inv, norm_pow, hzr, ← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (hzr ▸ norm_apply_le f (by rw [mem_ball_zero_iff, hzr]; exact hr1))
      (pow_nonneg (inv_nonneg.mpr hr0.le) _)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const hr0.le hbound
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z := by
    rw [show ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z =
      ((2 * (Real.pi : ℂ) * Complex.I) / (n.factorial : ℂ)) * iteratedDeriv n f 0 by
      simpa [smul_eq_mul] using hci]; field_simp [h2piI]
  rw [hfac, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r *
          (r⁻¹ ^ (n + 1) * (((1 + r) / (1 - r)) ^ (1 / p) * ‖f‖))) :=
        mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ((1 + r) / (1 - r)) ^ (1 / p) * r⁻¹ ^ n * ‖f‖ := by
        rw [pow_succ]; field_simp [Real.two_pi_pos.ne', hr0.ne']

/-- Continuous complex-linear `n`-th Taylor coefficient functional at `0` on
`DiskHardySpace p`. -/
noncomputable def taylorCoeffCLM (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    DiskHardySpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun (f : DiskHardySpace p) ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        rw [show ⇑(f + g) = (⇑f : ℂ → ℂ) + (⇑g : ℂ → ℂ) from
              funext fun z ↦ add_apply f g z,
          iteratedDeriv_add ((f.analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top)
            ((g.analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top), mul_add]
      map_smul' := fun c f ↦ by
        rw [show ⇑(c • f) = fun z : ℂ ↦ c * f z from funext fun z ↦ smul_apply c f z,
          iteratedDeriv_const_mul_field]
        simp only [RingHom.id_apply, smul_eq_mul]; ring }
    ((3 : ℝ) ^ (1 / p) * (2 : ℝ) ^ n) fun f ↦ by
      have h := norm_taylorCoeff_le_of_radius f n (r := 1 / 2) (by norm_num) (by norm_num)
      rwa [show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num,
        show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h

/-- Formula for `taylorCoeffCLM p n f` as `(n!)⁻¹ * iteratedDeriv n f 0`. -/
theorem taylorCoeffCLM_eq_iteratedDeriv (p : ℝ) [Fact (1 ≤ p)] (n : ℕ)
    (f : DiskHardySpace p) :
    taylorCoeffCLM p n f = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := rfl

/-- Power-series expansion of `f : DiskHardySpace p` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffCLM_mul_pow {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM p n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    rw [taylorCoeffCLM_eq_iteratedDeriv, sub_zero, smul_eq_mul, smul_eq_mul]; ring

/-- The `n`-th Taylor coefficient of `monomial p m` is `1` if `n = m` and `0` otherwise. -/
theorem taylorCoeffCLM_monomial (p : ℝ) [Fact (1 ≤ p)] (n m : ℕ) :
    taylorCoeffCLM p n (monomial p m) = if n = m then 1 else 0 := by
  have hev : (monomial p m : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ m) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact monomial_apply_of_mem m hz
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp [h]

/-- Two elements of `DiskHardySpace p` with identical Taylor coefficients at `0` are equal. -/
theorem ext_of_taylorCoeffCLM_eq {p : ℝ} [Fact (1 ≤ p)] {f g : DiskHardySpace p}
    (h : ∀ n : ℕ, taylorCoeffCLM p n f = taylorCoeffCLM p n g) : f = g := by
  ext z hz
  have hf := hasSum_taylorCoeffCLM_mul_pow f hz
  simp_rw [h] at hf
  exact hf.unique (hasSum_taylorCoeffCLM_mul_pow g hz)

private lemma conj_mem_ball_zero_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    star z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz

private lemma radialMean_conj {p : ℝ} (f : ℂ → ℂ) (r : ℝ) :
    radialMean p (fun z ↦ star (f (star z))) r = radialMean p f r := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  simp only [radialMean_def, norm_star]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (AddCircle (1 : ℝ)))
      PolydiscHardyCore.unitCircleMeasure PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.Measure.measurePreserving_neg _
  rw [← hmp.integral_comp' (fun θ ↦ ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p)]
  congr 1; funext θ
  have hneg : (MeasurableEquiv.neg (AddCircle (1 : ℝ))) θ = -θ := rfl
  rw [hneg, PolydiscHardyCore.circleChar_neg, star_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, mul_comm]

private lemma differentiableOn_conj_conj {p : ℝ} (f : DiskHardySpace p) :
    DifferentiableOn ℂ (fun z ↦ star (f (star z))) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hd : DifferentiableAt ℂ (⇑(starRingEnd ℂ) ∘ ⇑f ∘ ⇑(starRingEnd ℂ)) z :=
    differentiableAt_conj_conj_iff.mpr
      (f.differentiableOn.differentiableAt
        (Metric.isOpen_ball.mem_nhds (conj_mem_ball_zero_one hz)))
  exact hd.differentiableWithinAt

/-- The Schwarz conjugation involution `f*(z) = star (f (star z))` as a conjugate-linear isometric
equivalence on `DiskHardySpace p`. -/
noncomputable def conjInvolution (p : ℝ) [Fact (1 ≤ p)] :
    DiskHardySpace p ≃ₗᵢ⋆[ℂ] DiskHardySpace p :=
  let mkConj : DiskHardySpace p → DiskHardySpace p := fun f ↦
    mkOfDifferentiableOn (fun z ↦ star (f (star z))) (by exact differentiableOn_conj_conj f)
      ((satisfiesHardyBound_iff p _).mpr
        ⟨‖f‖ ^ p, fun r hr ↦ by rw [radialMean_conj]; exact radialMean_le_norm_rpow f hr⟩)
  have hmk : ∀ (f : DiskHardySpace p) (z : ℂ), mkConj f z = star (f (star z)) := fun f z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact mkOfDifferentiableOn_apply_of_mem _ _ hz
    · rw [(mkConj f).eq_zero_of_notMem hz,
        f.eq_zero_of_notMem (fun hc ↦ hz (by simpa using conj_mem_ball_zero_one hc)), star_zero]
  { toFun := mkConj, invFun := mkConj
    left_inv := fun f ↦ ext fun z _ ↦ by rw [hmk, hmk, star_star, star_star]
    right_inv := fun f ↦ ext fun z _ ↦ by rw [hmk, hmk, star_star, star_star]
    map_add' := fun f g ↦ ext fun z _ ↦ by rw [hmk, add_apply, add_apply, hmk, hmk, star_add]
    map_smul' := fun c f ↦ ext fun z _ ↦ by
      rw [hmk, smul_apply, smul_apply, hmk, star_mul]; simp only [Complex.star_def]; ring
    norm_map' := fun f ↦ by
      have hp0 : 0 < p := hp_pos
      have hrpow : ‖mkConj f‖ ^ p = ‖f‖ ^ p := by
        rw [norm_rpow_eq_iSup, norm_rpow_eq_iSup]; congr 1; funext r
        rw [← radialMean_conj f r.val]; simp only [radialMean_def, hmk]
      change ‖mkConj f‖ = ‖f‖
      calc ‖mkConj f‖ = (‖mkConj f‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ = (‖f‖ ^ p) ^ (1 / p) := by rw [hrpow]
        _ = ‖f‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] }

@[simp] theorem conjInvolution_apply (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (z : ℂ) :
    conjInvolution p f z = star (f (star z)) := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact mkOfDifferentiableOn_apply_of_mem (f := fun z ↦ star (f (star z)))
      (differentiableOn_conj_conj f)
      ((satisfiesHardyBound_iff p _).mpr
        ⟨‖f‖ ^ p, fun r hr ↦ by
          rw [radialMean_conj]; exact radialMean_le_norm_rpow f hr⟩) hz
  · rw [(conjInvolution p f).eq_zero_of_notMem hz,
      f.eq_zero_of_notMem (fun hc ↦ hz (by simpa using conj_mem_ball_zero_one hc)), star_zero]

@[simp] theorem conjInvolution_symm (p : ℝ) [Fact (1 ≤ p)] :
    (conjInvolution p).symm = conjInvolution p :=
  LinearIsometryEquiv.ext fun f ↦ ext fun z _ ↦ by
    rw [conjInvolution_apply]
    have h := congrArg (fun g : DiskHardySpace p ↦ g (star z))
      ((conjInvolution p).apply_symm_apply f)
    rw [conjInvolution_apply, star_star] at h
    exact (star_star (((conjInvolution p).symm f) z)).symm.trans (congrArg star h)

private lemma iteratedDeriv_conj_conj (n : ℕ) (g : ℂ → ℂ) :
    iteratedDeriv n (fun z ↦ star (g (star z))) =
      fun z ↦ star (iteratedDeriv n g (star z)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact deriv_conj_conj (𝕜 := ℂ) (f := iteratedDeriv n g)

/-- `conjInvolution p` conjugates every Taylor coefficient. -/
theorem taylorCoeffCLM_conjInvolution (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (f : DiskHardySpace p) :
    taylorCoeffCLM p n (conjInvolution p f) = star (taylorCoeffCLM p n f) := by
  rw [taylorCoeffCLM_eq_iteratedDeriv, taylorCoeffCLM_eq_iteratedDeriv,
    show (⇑(conjInvolution p f) : ℂ → ℂ) = fun z ↦ star (f (star z)) from
      funext fun z ↦ conjInvolution_apply p f z, iteratedDeriv_conj_conj]
  simp

@[simp] theorem conjInvolution_monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    conjInvolution p (monomial p n) = monomial p n := by
  ext z hz
  rw [conjInvolution_apply, monomial_apply_of_mem n hz,
    monomial_apply_of_mem n (conj_mem_ball_zero_one hz), star_pow, star_star]

/-- Global `Fact (1 ≤ (2 : ℝ))` instance so `DiskHardySpace 2` inherits its Banach-space API
automatically. -/
instance instFactOneLeTwoReal : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

/-- Radial dilation `f_r(z) = f(r z)` as a bounded complex-linear operator on `DiskHardySpace p`
for `0 ≤ r < 1`. -/
noncomputable def radDil (p : ℝ) [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨PolydiscHardy.radDil hr0 hr1 f.toPolydisc⟩
      map_add' := fun f g ↦ ext fun z hz ↦ by
        have hmem : (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 := mem_unitPolydisc_one_iff.mpr hz
        change PolydiscHardy.radDil hr0 hr1 (f + g).toPolydisc (fun _ ↦ z) =
          (⟨PolydiscHardy.radDil hr0 hr1 f.toPolydisc⟩ +
            ⟨PolydiscHardy.radDil hr0 hr1 g.toPolydisc⟩ : DiskHardySpace p) z
        rw [add_apply, apply_eq_toPolydisc, apply_eq_toPolydisc,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem]
        exact add_apply f g ((r : ℂ) * z)
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        have hmem : (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 := mem_unitPolydisc_one_iff.mpr hz
        change PolydiscHardy.radDil hr0 hr1 (c • f).toPolydisc (fun _ ↦ z) =
          (c • (⟨PolydiscHardy.radDil hr0 hr1 f.toPolydisc⟩ : DiskHardySpace p)) z
        rw [smul_apply, apply_eq_toPolydisc,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem]
        exact smul_apply c f ((r : ℂ) * z) }
    1 (fun f ↦ by rw [one_mul]; exact PolydiscHardy.norm_radDil_le hr0 hr1 f.toPolydisc)

@[simp]
theorem radDil_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    radDil p r hr0 hr1 f z = f ((r : ℂ) * z) := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  exact PolydiscHardy.radDil_apply_of_mem hr0 hr1 f.toPolydisc (mem_unitPolydisc_one_iff.mpr hz)

/-- The $p$-th power norm of `radDil p r hr0 hr1 f` equals `radialMean p f r`. -/
theorem norm_radDil_rpow {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardySpace p) :
    ‖radDil p r hr0 hr1 f‖ ^ p = radialMean p f r := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  have h := PolydiscHardy.norm_dilate_rpow hr0 hr1 f.toPolydisc
  rwa [polydiscRadialMean_one_eq_radialMean] at h

/-- Radial dilation is a contraction on `DiskHardySpace p`. -/
theorem norm_radDil_le {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardySpace p) :
    ‖radDil p r hr0 hr1 f‖ ≤ ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp_pos⟩
  exact PolydiscHardy.norm_radDil_le hr0 hr1 f.toPolydisc

/-- Radial dilation scales the `n`-th Taylor coefficient by `r ^ n`. -/
theorem taylorCoeffCLM_radDil {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) (f : DiskHardySpace p) :
    taylorCoeffCLM p n (radDil p r hr0 hr1 f) = (r : ℂ) ^ n * taylorCoeffCLM p n f := by
  have hev : (radDil p r hr0 hr1 f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      (fun z : ℂ ↦ f ((r : ℂ) * z)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact radDil_apply_of_mem r hr0 hr1 f hz
  have hid : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv k (fun w : ℂ ↦ f ((r : ℂ) * w)) z =
        (r : ℂ) ^ k * iteratedDeriv k f ((r : ℂ) * z) := fun k ↦ by
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1
      have heq : iteratedDeriv k (fun w : ℂ ↦ f ((r : ℂ) * w)) =ᶠ[𝓝 z]
          fun w ↦ (r : ℂ) ^ k * iteratedDeriv k f ((r : ℂ) * w) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) ih
      have hdk_on : ∀ m : ℕ,
          DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (0 : ℂ) 1) := by
        intro m; induction m with
        | zero => simpa using f.differentiableOn
        | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv Metric.isOpen_ball
      have hdk : DifferentiableAt ℂ (iteratedDeriv k f) ((r : ℂ) * z) :=
        (hdk_on k).differentiableAt (Metric.isOpen_ball.mem_nhds hrz)
      have hmuld : DifferentiableAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) z :=
        (differentiableAt_const _).mul differentiableAt_id
      have hcomp_d : DifferentiableAt ℂ (fun w : ℂ ↦ iteratedDeriv k f ((r : ℂ) * w)) z :=
        hdk.comp z hmuld
      rw [iteratedDeriv_succ, heq.deriv_eq, deriv_const_mul _ hcomp_d,
        show (fun w : ℂ ↦ iteratedDeriv k f ((r : ℂ) * w)) =
          iteratedDeriv k f ∘ fun w : ℂ ↦ (r : ℂ) * w from rfl,
        deriv_comp z hdk hmuld, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
        ← iteratedDeriv_succ, pow_succ]; ring
  rw [taylorCoeffCLM_eq_iteratedDeriv, taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n,
    hid n 0 (mem_ball_self zero_lt_one), mul_zero]; ring

/-- A uniform pointwise bound on `Metric.ball (0 : ℂ) 1` implies a norm bound in
`DiskHardySpace p`. -/
theorem norm_le_of_forall_apply_le {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) : ‖f‖ ≤ M := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  refine norm_le_of_forall_radialMean_le f hM fun s hs ↦ ?_
  rw [radialMean_def]
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖f ((s : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) :=
    ((f.continuousOn.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      fun θ ↦ by
        change (s : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hs.2).norm).rpow_const
      fun _ ↦ Or.inr hp0.le
  calc ∫ θ, ‖f ((s : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ _ : AddCircle (1 : ℝ), M ^ p ∂PolydiscHardyCore.unitCircleMeasure :=
        integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun θ ↦ Real.rpow_le_rpow (norm_nonneg _) (h _ (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1,
              PolydiscHardyCore.norm_circleChar, mul_one]; exact hs.2)) hp0.le
    _ = M ^ p := by simp [MeasureTheory.probReal_univ]

/-- Absolute summability of Taylor coefficients weighted by `r ^ k` for `r ∈ [0, 1)`. -/
theorem summable_norm_taylorCoeff_mul_pow {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖taylorCoeffCLM p k f‖ * r ^ k) := by
  set ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hrρ : r / ρ < 1 := (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith)
  set C : ℝ := ((1 + ρ) / (1 - ρ)) ^ (1 / p) * ‖f‖
  refine ((summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le) hrρ).mul_left C).of_nonneg_of_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k)) fun k ↦ ?_
  have hb := norm_taylorCoeff_le_of_radius f k hρ0 hρ1
  rw [← taylorCoeffCLM_eq_iteratedDeriv] at hb
  calc ‖taylorCoeffCLM p k f‖ * r ^ k
      ≤ (((1 + ρ) / (1 - ρ)) ^ (1 / p) * ρ⁻¹ ^ k * ‖f‖) * r ^ k :=
        mul_le_mul_of_nonneg_right hb (pow_nonneg hr0 k)
    _ = C * (r / ρ) ^ k := by dsimp [C]; rw [div_pow, div_eq_mul_inv, inv_pow]; ring

/-- Every radial dilation `radDil p r hr0 hr1 f` (`r ∈ [0, 1)`) lies in the norm-closure of the
complex span of the analytic monomials `Set.range (monomial p)`. -/
theorem radDil_mem_closure_span_monomial {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : DiskHardySpace p) :
    radDil p r hr0 hr1 f ∈ closure (Submodule.span ℂ (Set.range (monomial p)) :
      Set (DiskHardySpace p)) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  have hsum := summable_norm_taylorCoeff_mul_pow f hr0 hr1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_sum_tsum_nat) (ε / 2) (half_pos hε)
  set q : DiskHardySpace p := ∑ k ∈ Finset.range N,
    (taylorCoeffCLM p k f * (r : ℂ) ^ k) • monomial p k
  refine ⟨q, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖radDil p r hr0 hr1 f - q‖ ≤ ε / 2 := by
    refine norm_le_of_forall_apply_le _ (half_pos hε).le fun z hz ↦ ?_
    have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1
    have hq_val : q z = ∑ k ∈ Finset.range N, taylorCoeffCLM p k f * ((r : ℂ) * z) ^ k := by
      have hev : ∀ u : Finset ℕ,
          (∑ k ∈ u, (taylorCoeffCLM p k f * (r : ℂ) ^ k) • monomial p k) z =
          ∑ k ∈ u, taylorCoeffCLM p k f * ((r : ℂ) * z) ^ k := fun u ↦ by
        induction u using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_apply]
        | cons a u _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply,
            monomial_apply_of_mem a hz, ih, mul_pow]; ring
      exact hev (Finset.range N)
    rw [sub_apply, radDil_apply_of_mem r hr0 hr1 f hz, hq_val]
    have hterm_le : ∀ k : ℕ, ‖taylorCoeffCLM p (k + N) f * ((r : ℂ) * z) ^ (k + N)‖ ≤
        ‖taylorCoeffCLM p (k + N) f‖ * r ^ (k + N) := fun k ↦ by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hr0 _)
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)) (norm_nonneg _)
    have htail_abs := (summable_nat_add_iff N).mpr hsum
    have htail_norm := htail_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hdiff_eq :
        f ((r : ℂ) * z) - ∑ k ∈ Finset.range N, taylorCoeffCLM p k f * ((r : ℂ) * z) ^ k =
        ∑' k : ℕ, taylorCoeffCLM p (k + N) f * ((r : ℂ) * z) ^ (k + N) := by
      rw [← (hasSum_taylorCoeffCLM_mul_pow f hrz).tsum_eq, sub_eq_iff_eq_add, add_comm,
        (hasSum_taylorCoeffCLM_mul_pow f hrz).summable.sum_add_tsum_nat_add N]
    have htail_eq : ∑' k : ℕ, ‖taylorCoeffCLM p (k + N) f‖ * r ^ (k + N) =
        (∑' k : ℕ, ‖taylorCoeffCLM p k f‖ * r ^ k) -
          ∑ k ∈ Finset.range N, ‖taylorCoeffCLM p k f‖ * r ^ k := by
      rw [eq_sub_iff_add_eq, add_comm, hsum.sum_add_tsum_nat_add N]
    have hN_le := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ mul_nonneg (norm_nonneg _)
        (pow_nonneg hr0 _)))] at hN_le
    rw [hdiff_eq]
    exact (norm_tsum_le_tsum_norm htail_norm).trans
      ((htail_norm.tsum_le_tsum hterm_le htail_abs).trans (htail_eq.le.trans hN_le.le))
  linarith

/-- Any `f : DiskHardySpace p` admitting a continuous extension to `Metric.closedBall (0 : ℂ) 1`
lies in the norm-closure of `Submodule.span ℂ (Set.range (monomial p))`. -/
theorem mem_closure_span_monomial_of_continuousOn {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    (g : ℂ → ℂ) (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hfg : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    f ∈ closure (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardySpace p)) := by
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hg
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  set r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr0 : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have h1r : 1 - r < δ := by linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hrad_le : ‖f - radDil p r hr0 hr1 f‖ ≤ ε / 2 := by
    refine norm_le_of_forall_apply_le _ (half_pos hε).le fun z hz ↦ ?_
    have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1
    rw [sub_apply, radDil_apply_of_mem r hr0 hr1 f hz, hfg hz, hfg hrz, ← dist_eq_norm]
    have hdist : dist z ((r : ℂ) * z) < δ := by
      rw [dist_eq_norm, show z - (r : ℂ) * z = ((1 - r : ℝ) : ℂ) * z by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hr1.le)
        (mem_ball_zero_iff.mp hz).le).trans_lt h1r
    exact (hδ_unif z (ball_subset_closedBall hz) ((r : ℂ) * z)
      (ball_subset_closedBall hrz) hdist).le
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (radDil_mem_closure_span_monomial r hr0 hr1 f) (ε / 2) (half_pos hε)
  refine ⟨q, hq_mem, (dist_triangle f (radDil p r hr0 hr1 f) q).trans_lt ?_⟩
  rw [dist_eq_norm]; linarith

end MonomialsAndFunctionals

/-! ### Section 3: Power Functions $(1 - z)^{-s}$ and Sharpness Witness -/

section PowerFunctions

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp [hre]

private lemma norm_one_sub_mul_exp_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_comm Complex.I (θ : ℂ)]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (1 - (r * Real.cos θ - 0 * Real.sin θ)) * (1 - (r * Real.cos θ - 0 * Real.sin θ)) +
        (0 - (r * Real.sin θ + 0 * Real.cos θ)) * (0 - (r * Real.sin θ + 0 * Real.cos θ))
      = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 1 - 2 * r * (1 - 2 * Real.sin (θ / 2) ^ 2) + r ^ 2 * 1 := by rw [hsc, hcos]
    _ = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by ring

private lemma norm_one_sub_mul_exp_ge (r : ℝ) (hr0 : 0 ≤ r) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (r * (2 / Real.pi) ^ 2) * |θ| ^ 2 ≤
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 := by
  have hsin : (1 / Real.pi) * |θ| ≤ |Real.sin (θ / 2)| := by
    have habs : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
        div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)]
      exact abs_le.mpr hθ
    have h := Real.mul_le_sin (abs_nonneg (θ / 2)) habs
    have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
      rcases le_or_gt 0 (θ / 2) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [hθ.2]))]
      · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          h0.le (by linarith [hθ.1]))]
    rw [hsin_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    linarith [show 2 / Real.pi * (|θ| / 2) = 1 / Real.pi * |θ| by ring]
  have hsin_sq : (1 / Real.pi) ^ 2 * |θ| ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    simpa only [mul_pow, sq_abs] using
      pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg θ)) hsin 2
  rw [norm_one_sub_mul_exp_sq]
  have h4 : 4 * r * ((1 / Real.pi) ^ 2 * |θ| ^ 2) = r * (2 / Real.pi) ^ 2 * |θ| ^ 2 := by ring
  nlinarith [sq_nonneg (1 - r), mul_le_mul_of_nonneg_left hsin_sq (by linarith : 0 ≤ 4 * r)]

private lemma norm_one_sub_mul_exp_le (r : ℝ) (hr1 : r < 1) (θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ≤ (1 - r) + |θ| := by
  have hle_sq :
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 ≤ ((1 - r) + |θ|) ^ 2 := by
    rw [norm_one_sub_mul_exp_sq]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ |θ| ^ 2 / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
      rw [sq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_pow] at h1; linarith
    have hr_le : 4 * r * Real.sin (θ / 2) ^ 2 ≤ |θ| ^ 2 := by
      have h1 : 4 * r * Real.sin (θ / 2) ^ 2 ≤ 4 * 1 * (|θ| ^ 2 / 4) :=
        mul_le_mul (by linarith) hsin (sq_nonneg _) (by positivity)
      linarith
    nlinarith [sub_nonneg.mpr hr1.le, abs_nonneg θ]
  nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)),
    sub_nonneg.mpr hr1.le, abs_nonneg θ]

private lemma norm_one_sub_cpow_neg_le (s : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(1 - z) ^ (-s)‖ ≤ Real.exp (Real.pi * |s.im|) * ‖1 - z‖ ^ (-s.re) := by
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  rw [Complex.norm_cpow_of_ne_zero hne, Complex.neg_re, Complex.neg_im, mul_neg, div_eq_mul_inv,
    ← Real.exp_neg, neg_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  calc (1 - z).arg * s.im ≤ |(1 - z).arg * s.im| := le_abs_self _
    _ = |(1 - z).arg| * |s.im| := abs_mul _ _
    _ ≤ Real.pi * |s.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)

private lemma differentiableOn_one_sub_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (-s)) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
    fun _ hz ↦ one_sub_mem_slitPlane_of_mem_ball hz

private lemma continuous_one_sub_cpow_circle (p : ℝ) [Fact (1 ≤ p)] (s : ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p) :=
  (((differentiableOn_one_sub_cpow s).continuousOn.comp_continuous
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
    fun θ ↦ by
      change (r : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1).norm).rpow_const
    fun _ ↦ Or.inr (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ) ≤ p)).le

/-- The canonical power function `z ↦ (1 - z) ^ (-s)` in `DiskHardySpace p` for any `s : ℂ` with
`s.re < 1 / p`. -/
noncomputable def powerSubOne (p : ℝ) [Fact (1 ≤ p)] (s : ℂ) (hs : s.re < 1 / p) :
    DiskHardySpace p :=
  mkOfDifferentiableOn (fun z : ℂ ↦ (1 - z) ^ (-s))
    (by exact differentiableOn_one_sub_cpow s)
    ((satisfiesHardyBound_iff p _).mpr <| by
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
      have hdiff_s := differentiableOn_one_sub_cpow s
      set E : ℝ := Real.exp (Real.pi * |s.im|) ^ p
      have hE_pos : 0 < E := by dsimp [E]; positivity
      have hpt_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖(1 - z) ^ (-s)‖ ^ p ≤ E * ‖1 - z‖ ^ (-s.re * p) := fun z hz ↦ by
        calc ‖(1 - z) ^ (-s)‖ ^ p
            ≤ (Real.exp (Real.pi * |s.im|) * ‖1 - z‖ ^ (-s.re)) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_cpow_neg_le s hz) hp0.le
          _ = E * ‖1 - z‖ ^ (-s.re * p) := by
              rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _),
                ← Real.rpow_mul (norm_nonneg _)]
      have hmean_of_pt : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ C : ℝ,
          (∀ z ∈ Metric.sphere (0 : ℂ) r, ‖(1 - z) ^ (-s)‖ ^ p ≤ C) →
          radialMean p (fun z : ℂ ↦ (1 - z) ^ (-s)) r ≤ C := fun r hr C hC ↦ by
        have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
            ‖(1 - (r : ℂ) * PolydiscHardyCore.circleChar θ) ^ (-s)‖ ^ p) :=
          ((hdiff_s.continuousOn.comp_continuous
            (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
              change (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm).rpow_const
            fun _ ↦ Or.inr hp0.le
        rw [radialMean_def]
        calc ∫ θ, ‖(1 - (r : ℂ) * PolydiscHardyCore.circleChar θ) ^ (-s)‖ ^ p
              ∂PolydiscHardyCore.unitCircleMeasure
            ≤ ∫ _ : AddCircle (1 : ℝ), C ∂PolydiscHardyCore.unitCircleMeasure :=
              integral_mono
                (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const _) fun θ ↦ hC _ (by
                  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg hr.1, PolydiscHardyCore.norm_circleChar, mul_one])
          _ = C := by simp [MeasureTheory.probReal_univ]
      rcases le_or_gt s.re 0 with hs0 | hs0
      · refine ⟨E * (2 : ℝ) ^ (-s.re * p), fun r hr ↦ hmean_of_pt r hr _ fun z hz ↦ ?_⟩
        have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr.2
        have hhi : ‖1 - z‖ ≤ 2 :=
          (norm_sub_le 1 z).trans (by rw [norm_one, hzr]; linarith [hr.2])
        exact (hpt_pow z hz1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hhi
            (mul_nonneg (neg_nonneg.mpr hs0) hp0.le)) hE_pos.le)
      · set α : ℝ := s.re * p
        have hα0 : 0 < α := mul_pos hs0 hp0
        have hα1 : α < 1 := by
          have := (mul_lt_mul_iff_of_pos_right hp0).mpr hs
          rwa [one_div_mul_cancel hp0.ne'] at this
        set c₀ : ℝ := Real.sqrt (1 / 2) * (2 / Real.pi)
        have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
        set M_lo : ℝ := E * (1 / 2 : ℝ) ^ (-α)
        set M_hi : ℝ := Real.pi⁻¹ * (E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)))
        refine ⟨max M_lo M_hi, fun r hr ↦ ?_⟩
        rcases lt_or_ge r (1 / 2) with hr_lo | hr_hi
        · refine (hmean_of_pt r hr M_lo fun z hz ↦ ?_).trans (le_max_left _ _)
          have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
          have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr.2
          have hlo : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
            have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, hzr] at this; linarith
          refine (hpt_pow z hz1).trans ?_
          rw [show -s.re * p = -α by dsimp [α]; ring]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo (neg_nonpos.mpr hα0.le)) hE_pos.le
        · refine le_trans ?_ (le_max_right _ _)
          rw [radialMean_eq_intervalIntegral]
          have hper : Function.Periodic
              (fun θ : ℝ ↦ ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p)
              (2 * Real.pi) := fun θ ↦ by
            have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
                Complex.exp (Complex.I * θ) := by
              rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
                Complex.I * θ + 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            simp only [hexp]
          have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p =
              ∫ θ in (-Real.pi)..Real.pi,
                ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p := by
            have h := hper.intervalIntegral_add_eq (-Real.pi) 0
            rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h; exact h.symm
          rw [hshift]
          have hcont_all := continuous_one_sub_cpow_circle p s hr.1 hr.2
          rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
            (hcont_all.intervalIntegrable _ _) (hcont_all.intervalIntegrable _ _)]
          have hpt_bd : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ≠ 0 →
              ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p ≤
                E * c₀ ^ (-α) * |θ| ^ (-α) := fun θ hθ hθ0 ↦ by
            have hz : (r : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hr.2
            have hlb_sq : (c₀ * |θ|) ^ 2 ≤
                ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 := by
              have h1 := norm_one_sub_mul_exp_ge r hr.1 θ hθ
              have hc : c₀ ^ 2 = (1 / 2) * (2 / Real.pi) ^ 2 := by
                dsimp [c₀]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
              rw [mul_pow, hc]; nlinarith [sq_nonneg (2 / Real.pi), sq_nonneg |θ|]
            have hlb :
                c₀ * |θ| ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ := by
              nlinarith [mul_nonneg hc₀_pos.le (abs_nonneg θ),
                norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ))]
            calc ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p
                ≤ E * ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ (-α) := by
                  simpa only [show -s.re * p = -α by dsimp [α]; ring] using hpt_pow _ hz
              _ ≤ E * (c₀ * |θ|) ^ (-α) := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos (mul_pos hc₀_pos (abs_pos.mpr hθ0)) hlb
                    (neg_nonpos.mpr hα0.le)) hE_pos.le
              _ = E * c₀ ^ (-α) * |θ| ^ (-α) := by
                  rw [Real.mul_rpow hc₀_pos.le (abs_nonneg θ), mul_assoc]
          have hint_rpow : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-α)) volume 0 Real.pi :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have hrpow_eval : ∫ θ in (0 : ℝ)..Real.pi, (E * c₀ ^ (-α)) * θ ^ (-α) =
              E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) := by
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
              Real.zero_rpow (by linarith), sub_zero, show -α + 1 = 1 - α by ring]
          have hne0 : ∀ᵐ θ ∂volume.restrict (Set.Icc (0 : ℝ) Real.pi), θ ≠ 0 :=
            ae_restrict_of_ae (by rw [ae_iff]; simp)
          have hpos_int : ∫ θ in (0 : ℝ)..Real.pi,
              ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p ≤
              E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) := by
            rw [← hrpow_eval]
            refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
              (hcont_all.intervalIntegrable _ _) (hint_rpow.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with θ hθ hθ0
            have hle := hpt_bd θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hθ0
            rwa [abs_of_pos (lt_of_le_of_ne hθ.1 hθ0.symm)] at hle
          have hneg_int : ∫ θ in (-Real.pi)..(0 : ℝ),
              ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p ≤
              E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) := by
            have hcomp := intervalIntegral.integral_comp_neg
              (f := fun θ : ℝ ↦
                ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p)
              (a := (0 : ℝ)) (b := Real.pi)
            simp only [neg_zero] at hcomp
            rw [← hcomp, ← hrpow_eval]
            refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
              ((hcont_all.comp continuous_neg).intervalIntegrable _ _)
              (hint_rpow.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with θ hθ hθ0
            have hle := hpt_bd (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
              (neg_ne_zero.mpr hθ0)
            simpa [abs_neg, abs_of_pos (lt_of_le_of_ne hθ.1 hθ0.symm)] using hle
          dsimp [M_hi]
          calc (2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(0 : ℝ),
                  ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p) +
                  ∫ θ in (0 : ℝ)..Real.pi,
                  ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-s)‖ ^ p)
              ≤ (2 * Real.pi)⁻¹ * (E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α)) +
                  E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α))) :=
                mul_le_mul_of_nonneg_left (add_le_add hneg_int hpos_int)
                  (inv_nonneg.mpr Real.two_pi_pos.le)
            _ = Real.pi⁻¹ * (E * c₀ ^ (-α) * (Real.pi ^ (1 - α) / (1 - α))) := by
                field_simp [Real.pi_ne_zero]; ring)

@[simp]
theorem powerSubOne_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] (s : ℂ) (hs : s.re < 1 / p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    powerSubOne p s hs z = (1 - z) ^ (-s) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Sharpness witness for `powerSubOne`: at the critical exponent `s = 1 / p`, the function
`z ↦ (1 - z) ^ (-(1 / p))` does not satisfy `SatisfiesHardyBound p`. -/
theorem not_satisfiesHardyBound_powerSubOne (p : ℝ) [Fact (1 ≤ p)] :
    ¬ SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z) ^ (-((1 / p : ℝ) : ℂ))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  rintro ⟨M, hM⟩
  set δ : ℝ := Real.exp (-((2 * Real.pi) * (max M 0 + 1)))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, le_max_right M 0])
  set r : ℝ := 1 - δ
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 1 - r = δ := by dsimp [r]; ring
  have hle : radialMean p (fun z : ℂ ↦ (1 - z) ^ (-((1 / p : ℝ) : ℂ))) r ≤ M :=
    hM r ⟨hr0, hr1⟩
  rw [radialMean_eq_intervalIntegral] at hle
  have hcont_all := continuous_one_sub_cpow_circle p ((1 / p : ℝ) : ℂ) hr0 hr1
  have hsub_ge : ∫ θ in (0 : ℝ)..(1 : ℝ), (δ + θ)⁻¹ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-((1 / p : ℝ) : ℂ))‖ ^ p := by
    have hge1 : ∫ θ in (0 : ℝ)..(1 : ℝ),
        ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-((1 / p : ℝ) : ℂ))‖ ^ p ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-((1 / p : ℝ) : ℂ))‖ ^ p := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := (1 : ℝ))
        (c := 2 * Real.pi) (hcont_all.intervalIntegrable _ _) (hcont_all.intervalIntegrable _ _)]
      have hnn : 0 ≤ ∫ θ in (1 : ℝ)..(2 * Real.pi),
          ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-((1 / p : ℝ) : ℂ))‖ ^ p :=
        intervalIntegral.integral_nonneg (by linarith [Real.two_le_pi])
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      linarith
    refine le_trans ?_ hge1
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_const.add continuousOn_id).inv₀ fun θ hθ ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hθ
        change δ + θ ≠ 0; linarith [hθ.1]).intervalIntegrable
      (hcont_all.intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hz_ne : (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1))
    have hpow_eq :
        ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-((1 / p : ℝ) : ℂ))‖ ^ p =
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ := by
      rw [← Complex.ofReal_neg, Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _),
        neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
    rw [hpow_eq]
    refine inv_anti₀ (norm_pos_iff.mpr hz_ne) ?_
    have hbd := norm_one_sub_mul_exp_le r hr1 θ
    rwa [h1r, abs_of_nonneg hθ.1] at hbd
  have hint_eval : ∫ θ in (0 : ℝ)..(1 : ℝ), (δ + θ)⁻¹ = Real.log ((δ + 1) / δ) := by
    have hcomp := intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹) δ
      (a := (0 : ℝ)) (b := 1)
    rw [add_zero] at hcomp; rw [hcomp, integral_inv_of_pos hδ_pos (by linarith)]
  have hlog_gt : (2 * Real.pi) * (max M 0 + 1) < Real.log ((δ + 1) / δ) := by
    have h2 : Real.log (1 / δ) = (2 * Real.pi) * (max M 0 + 1) := by
      rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    rw [← h2]
    exact Real.log_lt_log (one_div_pos.mpr hδ_pos) (div_lt_div_of_pos_right (by linarith) hδ_pos)
  have hM_lt : max M 0 + 1 < M := by
    have h1 : (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (max M 0 + 1)) < M := by
      calc (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (max M 0 + 1))
          < (2 * Real.pi)⁻¹ * Real.log ((δ + 1) / δ) :=
            mul_lt_mul_of_pos_left hlog_gt (inv_pos.mpr Real.two_pi_pos)
        _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(1 : ℝ), (δ + θ)⁻¹ := by rw [hint_eval]
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖(1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-((1 / p : ℝ) : ℂ))‖ ^ p :=
            mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr Real.two_pi_pos.le)
        _ ≤ M := hle
    rwa [inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h1
  linarith [le_max_left M 0]

end PowerFunctions

end DiskHardySpace

end Complex
