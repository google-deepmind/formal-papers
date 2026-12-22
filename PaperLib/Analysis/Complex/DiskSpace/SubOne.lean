/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Baire.CompleteMetrizable

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Disc Hardy F-Spaces $H^p(\mathbb{D})$ for $0 < p < \infty$

This module constructs the canonical F-space `Complex.DiskHardyFSpace p` representing the
classical disc Hardy space $H^p(\mathbb{D})$ for the full range $0 < p < \infty$, extending
`Complex.DiskHardySpace p` ($1 \le p < \infty$) into the non-locally-convex regime $0 < p < 1$:

1. **Core space & holomorphicity**: `DiskHardyFSpace p` wrapping `PolydiscHardy p 1` with
   `FunLike`, `@[ext]`, `apply_eq_toPolydisc`, `eq_zero_of_notMem`, `differentiableOn`,
   `analyticAt`, `continuousOn`, `differentiableOn_iteratedDeriv`, `hardyBound`, and
   `mkOfDifferentiableOn`.
2. **Algebraic structure & quasi-norm (`0 < p < ∞`)**: `AddCommGroup`, `Module ℂ`, `Module ℝ`,
   `IsScalarTower ℝ ℂ`, quasi-norm `‖f‖ = ‖f.toPolydisc‖`, `norm_rpow_eq_iSup`,
   `radialMean_le_norm_rpow`, `tendsto_radialMean`, `norm_le_of_forall_radialMean_le`,
   `norm_le_of_forall_apply_le`, $p$-subadditivity `norm_add_rpow_le` ($p \le 1$), triangle
   inequality `norm_add_le_of_one_le` ($1 \le p$), `norm_add_le_general`, and interior growth
   estimates `norm_apply_le`, `norm_apply_le_two_div`.
3. **Canonical F-space metric, completeness & Baire property**: translation-invariant `MetricSpace`
   with `dist f g = if p < 1 then ‖f - g‖ ^ p else ‖f - g‖`, uniform equivalence
   `uniformEquivPolydisc : DiskHardyFSpace p ≃ᵤ PolydiscHardy p 1`,
   `tendsto_iff_norm_sub_tendsto_zero`, `instCompleteSpace`, `baireSpace`, Hausdorff topological
   vector space instances over `ℂ` and `ℝ`, and locally uniform convergence of the functions and
   all iterated derivatives on `Metric.ball (0 : ℂ) 1` (`tendstoLocallyUniformlyOn_of_tendsto`,
   `tendsto_iteratedDeriv_of_tendsto`).
4. **Monomials, functionals, dilations & Banach bridge**: `monomial`, `norm_monomial`,
   `nontrivial`, `evalCLM`, `taylorCoeffCLM` (with `taylorCoeffCLM_eq_iteratedDeriv`,
   `taylorCoeffCLM_monomial`, `ext_of_taylorCoeffCLM_eq`, `hasSum_taylorCoeffCLM_mul_pow`,
   `summable_norm_taylorCoeff_mul_pow`, `taylorCoeffCLM_succ_iteratedDeriv`, and higher
   derivative coefficient shifts), contractive radial dilations `radDil`, and the isometric
   `ℂ`-linear equivalence `diskHardyEquiv : DiskHardyFSpace p ≃ₗᵢ[ℂ] DiskHardySpace p` for
   `1 ≤ p`.

## Main declarations

- `Complex.DiskHardyFSpace`, `Complex.DiskHardyFSpace.ext`,
  `Complex.DiskHardyFSpace.apply_eq_toPolydisc`, `Complex.DiskHardyFSpace.eq_zero_of_notMem`,
  `Complex.DiskHardyFSpace.differentiableOn`, `Complex.DiskHardyFSpace.analyticAt`,
  `Complex.DiskHardyFSpace.continuousOn`, `Complex.DiskHardyFSpace.differentiableOn_iteratedDeriv`,
  `Complex.DiskHardyFSpace.hardyBound`, `Complex.DiskHardyFSpace.mkOfDifferentiableOn`
- `Complex.DiskHardyFSpace.norm_eq_toPolydisc`, `Complex.DiskHardyFSpace.norm_rpow_eq_iSup`,
  `Complex.DiskHardyFSpace.radialMean_le_norm_rpow`, `Complex.DiskHardyFSpace.tendsto_radialMean`,
  `Complex.DiskHardyFSpace.norm_le_of_forall_radialMean_le`,
  `Complex.DiskHardyFSpace.norm_le_of_forall_apply_le`,
  `Complex.DiskHardyFSpace.norm_add_rpow_le`, `Complex.DiskHardyFSpace.norm_add_le_of_one_le`,
  `Complex.DiskHardyFSpace.norm_add_le_general`, `Complex.DiskHardyFSpace.norm_apply_le`,
  `Complex.DiskHardyFSpace.norm_apply_le_two_div`
- `Complex.DiskHardyFSpace.instMetricSpace`, `Complex.DiskHardyFSpace.dist_def`,
  `Complex.DiskHardyFSpace.dist_eq_rpow`, `Complex.DiskHardyFSpace.dist_eq_norm`,
  `Complex.DiskHardyFSpace.uniformEquivPolydisc`,
  `Complex.DiskHardyFSpace.tendsto_iff_norm_sub_tendsto_zero`,
  `Complex.DiskHardyFSpace.instCompleteSpace`, `Complex.DiskHardyFSpace.baireSpace`,
  `Complex.DiskHardyFSpace.tendstoLocallyUniformlyOn_of_tendsto`,
  `Complex.DiskHardyFSpace.tendsto_iteratedDeriv_of_tendsto`
- `Complex.DiskHardyFSpace.monomial`, `Complex.DiskHardyFSpace.norm_monomial`,
  `Complex.DiskHardyFSpace.nontrivial`, `Complex.DiskHardyFSpace.evalCLM`,
  `Complex.DiskHardyFSpace.taylorCoeffCLM`,
  `Complex.DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv`,
  `Complex.DiskHardyFSpace.taylorCoeffCLM_monomial`,
  `Complex.DiskHardyFSpace.ext_of_taylorCoeffCLM_eq`,
  `Complex.DiskHardyFSpace.hasSum_taylorCoeffCLM_mul_pow`,
  `Complex.DiskHardyFSpace.summable_norm_taylorCoeff_mul_pow`,
  `Complex.DiskHardyFSpace.taylorCoeffCLM_succ_iteratedDeriv`,
  `Complex.DiskHardyFSpace.radDil`, `Complex.DiskHardyFSpace.radDil_apply_of_mem`,
  `Complex.DiskHardyFSpace.norm_radDil_rpow`, `Complex.DiskHardyFSpace.norm_radDil_le`,
  `Complex.DiskHardyFSpace.taylorCoeffCLM_radDil`, `Complex.DiskHardyFSpace.diskHardyEquiv`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped Uniformity

/-- The disc Hardy F-space $H^p(\mathbb{D})$ ($0 < p < \infty$), realized canonically over the
$d = 1$ polydisc Hardy space `PolydiscHardy p 1`. Elements are holomorphic on `Metric.ball 0 1`,
normalized to `0` outside `Metric.ball 0 1`, and satisfy uniform boundedness of radial $L^p$
means. -/
structure DiskHardyFSpace (p : ℝ) where
  /-- The underlying one-variable polydisc Hardy space element. -/
  toPolydisc : PolydiscHardy p 1

namespace DiskHardyFSpace

/-! ### Section 1: Core Function-Space API -/

section Core

variable {p : ℝ}

private lemma integral_polydiscTorusMeasure_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : (Fin 1 → AddCircle (1 : ℝ)) → E) :
    ∫ θ, g θ ∂polydiscTorusMeasure 1 =
      ∫ θ₀, g (fun _ ↦ θ₀) ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  exact (hmp.symm.integral_comp' g).symm

private lemma polydiscRadialMean_one_eq_radialMean (q : ℝ) (f : (Fin 1 → ℂ) → ℂ)
    (r : Fin 1 → ℝ) :
    polydiscRadialMean q f r =
      DiskHardySpace.radialMean q (fun z ↦ f (fun _ ↦ z)) (r 0) := by
  rw [polydiscRadialMean_def, DiskHardySpace.radialMean_def,
    integral_polydiscTorusMeasure_one]
  congr 1; funext θ₀
  have hpt : polydiscRadialPoint r (fun _ ↦ θ₀) =
      fun _ ↦ (r 0 : ℂ) * PolydiscHardyCore.circleChar θ₀ := by
    ext i; fin_cases i
    simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
  rw [hpt]

/-- Function-like coercion evaluating `f : DiskHardyFSpace p` on `ℂ`. -/
instance instFunLike : FunLike (DiskHardyFSpace p) ℂ ℂ where
  coe f z := f.toPolydisc (fun _ ↦ z)
  coe_injective f g h := by
    cases f with | mk fp =>
    cases g with | mk gp =>
    congr 1
    apply PolydiscHardy.ext
    intro z _
    have hz : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hz]
    exact congrFun h (z 0)

/-- Evaluation of `f : DiskHardyFSpace p` at `z : ℂ` coincides with `f.toPolydisc (fun _ ↦ z)`. -/
theorem apply_eq_toPolydisc (f : DiskHardyFSpace p) (z : ℂ) :
    f z = f.toPolydisc (fun _ ↦ z) := rfl

/-- Every element of `DiskHardyFSpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (f : DiskHardyFSpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    f z = 0 :=
  f.toPolydisc.eq_zero_of_notMem (fun hmem ↦ hz (DiskHardySpace.mem_unitPolydisc_one_iff.mp hmem))

/-- Two elements of `DiskHardyFSpace p` coincide if and only if they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskHardyFSpace p} (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) :
    f = g := by
  apply DFunLike.ext f g
  intro z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every element of `DiskHardyFSpace p` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskHardyFSpace p) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := by
  have hconst : DifferentiableOn ℂ (fun z : ℂ ↦ (fun _ : Fin 1 ↦ z)) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_pi.mpr fun _ ↦ differentiableOn_id
  exact f.toPolydisc.differentiableOn.comp hconst fun z hz ↦
    DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz

/-- Every element of `DiskHardyFSpace p` is analytic at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskHardyFSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  f.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hz)

/-- Every element of `DiskHardyFSpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskHardyFSpace p) : ContinuousOn f (Metric.ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every iterated derivative `iteratedDeriv n f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_iteratedDeriv (f : DiskHardyFSpace p) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using f.differentiableOn
  | succ n ih =>
    simpa only [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball

/-- Every element of `DiskHardyFSpace p` satisfies `DiskHardySpace.SatisfiesHardyBound p`. -/
theorem hardyBound (f : DiskHardyFSpace p) : DiskHardySpace.SatisfiesHardyBound p f := by
  rw [DiskHardySpace.satisfiesHardyBound_iff]
  obtain ⟨M, hM⟩ := (satisfiesPolydiscHardyBound_iff p 1 f.toPolydisc).mp
    f.toPolydisc.hardyBound
  refine ⟨M, fun r hr ↦ ?_⟩
  have hmean := polydiscRadialMean_one_eq_radialMean p f.toPolydisc (fun _ ↦ r)
  have hf : (fun z ↦ f.toPolydisc (fun _ ↦ z)) = (f : ℂ → ℂ) := rfl
  rw [hf] at hmean
  exact hmean.symm.trans_le (hM (fun _ ↦ r) (fun _ ↦ hr))

/-- Construct an element of `DiskHardyFSpace p` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `DiskHardySpace.SatisfiesHardyBound p`, cutting off to `0`
outside the disc. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : DiskHardySpace.SatisfiesHardyBound p f) : DiskHardyFSpace p where
  toPolydisc := PolydiscHardy.mkOfDifferentiableOn (fun z ↦ f (z 0))
    (hf.comp (differentiable_apply 0).differentiableOn fun z hz ↦
      mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    ((satisfiesPolydiscHardyBound_iff p 1 _).mpr <| by
      obtain ⟨M, hM⟩ := (DiskHardySpace.satisfiesHardyBound_iff p f).mp hb
      refine ⟨M, fun r hr ↦ ?_⟩
      rw [polydiscRadialMean_one_eq_radialMean]
      exact hM (r 0) (hr 0))

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : DiskHardySpace.SatisfiesHardyBound p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hb z = f z :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
    (DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)

@[simp]
theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : DiskHardySpace.SatisfiesHardyBound p f) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hb z = 0 :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_notMem _ _
    (fun hmem ↦ hz (DiskHardySpace.mem_unitPolydisc_one_iff.mp hmem))

/-- Pointwise negation on `DiskHardyFSpace p`. -/
instance instNeg : Neg (DiskHardyFSpace p) where
  neg f := ⟨-f.toPolydisc⟩

@[simp]
theorem neg_apply (f : DiskHardyFSpace p) (z : ℂ) : (-f) z = -f z :=
  PolydiscHardy.neg_apply f.toPolydisc (fun _ ↦ z)

private lemma toPolydisc_neg (f : DiskHardyFSpace p) :
    (-f).toPolydisc = -f.toPolydisc := rfl

/-- Complex scalar multiplication on `DiskHardyFSpace p`. -/
instance instSMulComplex : SMul ℂ (DiskHardyFSpace p) where
  smul c f := ⟨c • f.toPolydisc⟩

@[simp]
theorem smul_apply (c : ℂ) (f : DiskHardyFSpace p) (z : ℂ) : (c • f) z = c * f z :=
  PolydiscHardy.smul_apply c f.toPolydisc (fun _ ↦ z)

private lemma toPolydisc_smul (c : ℂ) (f : DiskHardyFSpace p) :
    (c • f).toPolydisc = c • f.toPolydisc := rfl

/-- The canonical $H^p(\mathbb{D})$ quasi-norm (a norm when `1 ≤ p`) inherited from
`PolydiscHardy p 1`. -/
noncomputable instance instNorm : Norm (DiskHardyFSpace p) where
  norm f := ‖f.toPolydisc‖

/-- The `DiskHardyFSpace p` quasi-norm equals `‖f.toPolydisc‖`. -/
theorem norm_eq_toPolydisc (f : DiskHardyFSpace p) : ‖f‖ = ‖f.toPolydisc‖ := rfl

/-- The `DiskHardyFSpace p` quasi-norm is nonnegative. -/
theorem norm_nonneg (f : DiskHardyFSpace p) : 0 ≤ ‖f‖ :=
  PolydiscHardy.norm_nonneg f.toPolydisc

end Core

/-! ### Section 2: Algebraic Structure, Quasi-Norm Inequalities, and Interior Bounds -/

section AlgebraicAndQuasiNorm

variable {p : ℝ} [Fact (0 < p)]

private lemma hp_pos : (0 : ℝ) < p := Fact.out

/-- Zero element of `DiskHardyFSpace p`. -/
instance instZero : Zero (DiskHardyFSpace p) where
  zero := ⟨0⟩

/-- Pointwise addition on `DiskHardyFSpace p`. -/
instance instAdd : Add (DiskHardyFSpace p) where
  add f g := ⟨f.toPolydisc + g.toPolydisc⟩

/-- Pointwise subtraction on `DiskHardyFSpace p`. -/
instance instSub : Sub (DiskHardyFSpace p) where
  sub f g := ⟨f.toPolydisc - g.toPolydisc⟩

@[simp]
theorem zero_apply (z : ℂ) : (0 : DiskHardyFSpace p) z = 0 :=
  PolydiscHardy.zero_apply (fun _ ↦ z)

@[simp]
theorem add_apply (f g : DiskHardyFSpace p) (z : ℂ) : (f + g) z = f z + g z :=
  PolydiscHardy.add_apply f.toPolydisc g.toPolydisc (fun _ ↦ z)

@[simp]
theorem sub_apply (f g : DiskHardyFSpace p) (z : ℂ) : (f - g) z = f z - g z :=
  PolydiscHardy.sub_apply f.toPolydisc g.toPolydisc (fun _ ↦ z)

private lemma toPolydisc_sub (f g : DiskHardyFSpace p) :
    (f - g).toPolydisc = f.toPolydisc - g.toPolydisc := rfl

/-- Additive commutative group structure on `DiskHardyFSpace p` for `0 < p`. -/
instance instAddCommGroup : AddCommGroup (DiskHardyFSpace p) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext fun z _ ↦ by rw [add_apply, add_apply, add_apply, add_apply, add_assoc]
  zero_add f := ext fun z _ ↦ by rw [add_apply, zero_apply, zero_add]
  add_zero f := ext fun z _ ↦ by rw [add_apply, zero_apply, add_zero]
  neg_add_cancel f := ext fun z _ ↦ by rw [add_apply, neg_apply, zero_apply, neg_add_cancel]
  add_comm f g := ext fun z _ ↦ by rw [add_apply, add_apply, add_comm]
  sub_eq_add_neg f g := ext fun z _ ↦ by rw [sub_apply, add_apply, neg_apply, sub_eq_add_neg]

/-- Complex vector space structure on `DiskHardyFSpace p`. -/
instance instModuleComplex : Module ℂ (DiskHardyFSpace p) where
  one_smul f := ext fun z _ ↦ by rw [smul_apply, one_mul]
  mul_smul c₁ c₂ f := ext fun z _ ↦ by rw [smul_apply, smul_apply, smul_apply, mul_assoc]
  smul_zero c := ext fun z _ ↦ by rw [smul_apply, zero_apply, mul_zero]
  smul_add c f g := ext fun z _ ↦ by
    rw [smul_apply, add_apply, add_apply, smul_apply, smul_apply, mul_add]
  add_smul c₁ c₂ f := ext fun z _ ↦ by
    rw [smul_apply, add_apply, smul_apply, smul_apply, add_mul]
  zero_smul f := ext fun z _ ↦ by rw [smul_apply, zero_apply, zero_mul]

/-- Real vector space structure on `DiskHardyFSpace p` obtained by restricting `Module ℂ`. -/
noncomputable instance instModuleReal : Module ℝ (DiskHardyFSpace p) :=
  Module.compHom (DiskHardyFSpace p) (algebraMap ℝ ℂ)

/-- Compatibility of the real and complex scalar actions on `DiskHardyFSpace p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskHardyFSpace p) where
  smul_assoc r c f := ext fun z _ ↦ by
    change ((r : ℂ) * c) * f z = (r : ℂ) * (c * f z); rw [mul_assoc]

@[simp]
theorem real_smul_apply (r : ℝ) (f : DiskHardyFSpace p) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := smul_apply (r : ℂ) f z

/-- The `DiskHardyFSpace p` quasi-norm of `0` is `0`. -/
@[simp]
theorem norm_zero : ‖(0 : DiskHardyFSpace p)‖ = 0 :=
  PolydiscHardy.norm_zero

/-- Definiteness of the `DiskHardyFSpace p` quasi-norm: `‖f‖ = 0` if and only if `f = 0`. -/
@[simp]
theorem norm_eq_zero {f : DiskHardyFSpace p} : ‖f‖ = 0 ↔ f = 0 := by
  rw [norm_eq_toPolydisc, PolydiscHardy.norm_eq_zero]
  exact ⟨fun h ↦ by cases f; congr, fun h ↦ by rw [h]; rfl⟩

/-- Negation invariance of the `DiskHardyFSpace p` quasi-norm. -/
@[simp]
theorem norm_neg (f : DiskHardyFSpace p) : ‖-f‖ = ‖f‖ :=
  PolydiscHardy.norm_neg f.toPolydisc

/-- Symmetry of the quasi-norm difference `‖f - g‖ = ‖g - f‖`. -/
theorem norm_sub_rev (f g : DiskHardyFSpace p) : ‖f - g‖ = ‖g - f‖ :=
  PolydiscHardy.norm_sub_rev f.toPolydisc g.toPolydisc

/-- Complex homogeneity of the `DiskHardyFSpace p` quasi-norm. -/
@[simp]
theorem norm_smul (c : ℂ) (f : DiskHardyFSpace p) : ‖c • f‖ = ‖c‖ * ‖f‖ :=
  PolydiscHardy.norm_smul c f.toPolydisc

/-- Real homogeneity of the `DiskHardyFSpace p` quasi-norm. -/
@[simp]
theorem norm_real_smul (r : ℝ) (f : DiskHardyFSpace p) : ‖r • f‖ = |r| * ‖f‖ := by
  change ‖(r : ℂ) • f‖ = |r| * ‖f‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Every radial mean of `f : DiskHardyFSpace p` on `[0, 1)` is bounded by `‖f‖ ^ p`. -/
theorem radialMean_le_norm_rpow (f : DiskHardyFSpace p) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p f r ≤ ‖f‖ ^ p :=
  (polydiscRadialMean_one_eq_radialMean p f.toPolydisc (fun _ ↦ r)).symm.trans_le
    (PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc (r := fun _ ↦ r) (fun _ ↦ hr))

/-- The $p$-th power of the `DiskHardyFSpace p` quasi-norm equals
`⨆ r : {r : ℝ // r ∈ Set.Ico 0 1}, DiskHardySpace.radialMean p f r.1`. -/
theorem norm_rpow_eq_iSup (f : DiskHardyFSpace p) :
    ‖f‖ ^ p = ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, DiskHardySpace.radialMean p f r.val := by
  rw [norm_eq_toPolydisc, PolydiscHardy.norm_rpow_eq_iSup]
  let e : {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} ≃ {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
    { toFun := fun r ↦ ⟨r.val 0, r.property 0⟩, invFun :=
        fun r ↦ ⟨fun _ ↦ r.val, fun _ ↦ r.property⟩
      left_inv := fun r ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun r ↦ Subtype.ext rfl }
  refine Equiv.iSup_congr e fun r ↦ ?_
  exact (polydiscRadialMean_one_eq_radialMean p f.toPolydisc r.val).symm

/-- The radial $p$-th power means of `f : DiskHardyFSpace p` converge to `‖f‖ ^ p` as `r → 1⁻`. -/
theorem tendsto_radialMean (f : DiskHardyFSpace p) :
    Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean p f r) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  have h := PolydiscHardy.tendsto_polydiscRadialMean_diag f.toPolydisc
  rwa [show (fun t : ℝ ↦ polydiscRadialMean p f.toPolydisc (fun _ ↦ t)) =
      fun r : ℝ ↦ DiskHardySpace.radialMean p f r from funext fun r ↦
    polydiscRadialMean_one_eq_radialMean p f.toPolydisc (fun _ ↦ r), ← norm_eq_toPolydisc] at h

/-- A uniform radial-mean bound on `[0, 1)` implies a quasi-norm bound in `DiskHardyFSpace p`. -/
theorem norm_le_of_forall_radialMean_le (f : DiskHardyFSpace p) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ Set.Ico (0 : ℝ) 1, DiskHardySpace.radialMean p f r ≤ M ^ p) :
    ‖f‖ ≤ M := by
  have hp0 : 0 < p := hp_pos
  have hrpow : ‖f‖ ^ p ≤ M ^ p := by
    rw [norm_rpow_eq_iSup]
    have hne : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩⟩
    exact ciSup_le fun r ↦ hM r.val r.property
  calc
    ‖f‖ = (‖f‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg f) p) hrpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM0, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- A uniform pointwise bound on `Metric.ball (0 : ℂ) 1` implies a quasi-norm bound in
`DiskHardyFSpace p`. -/
theorem norm_le_of_forall_apply_le (f : DiskHardyFSpace p) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) : ‖f‖ ≤ M := by
  have hp0 : 0 < p := hp_pos
  refine f.norm_le_of_forall_radialMean_le hM0 fun r hr ↦ ?_
  rw [DiskHardySpace.radialMean_def]
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p :=
    ((f.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
        change (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm).rpow_const
      fun _ ↦ Or.inr hp0.le
  calc
    ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure
        ≤ ∫ _ : AddCircle (1 : ℝ), M ^ p ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_mono (hcont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun θ ↦
            Real.rpow_le_rpow (_root_.norm_nonneg _) (hM _ (by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2)) hp0.le
    _ = M ^ p := by simp [MeasureTheory.probReal_univ]

/-- Sharp $p$-subadditivity of the `DiskHardyFSpace p` quasi-norm for `0 < p ≤ 1`. -/
theorem norm_add_rpow_le (hp1 : p ≤ 1) (f g : DiskHardyFSpace p) :
    ‖f + g‖ ^ p ≤ ‖f‖ ^ p + ‖g‖ ^ p :=
  PolydiscHardy.norm_add_rpow_le hp1 f.toPolydisc g.toPolydisc

/-- Sharp quasi-triangle inequality `‖f + g‖ ≤ 2 ^ (1 / p - 1) * (‖f‖ + ‖g‖)` for `0 < p ≤ 1`. -/
theorem norm_add_le_of_le_one (hp1 : p ≤ 1) (f g : DiskHardyFSpace p) :
    ‖f + g‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖f‖ + ‖g‖) :=
  PolydiscHardy.norm_add_le hp1 f.toPolydisc g.toPolydisc

/-- Triangle inequality `‖f + g‖ ≤ ‖f‖ + ‖g‖` on `DiskHardyFSpace p` when `1 ≤ p`. -/
theorem norm_add_le_of_one_le (hp1 : 1 ≤ p) (f g : DiskHardyFSpace p) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  have htri := (DiskHardySpace.normedCore (p := p)).norm_triangle
    ⟨f.toPolydisc⟩ ⟨g.toPolydisc⟩
  have hfg : (⟨f.toPolydisc⟩ + ⟨g.toPolydisc⟩ : DiskHardySpace p).toPolydisc =
      (f + g).toPolydisc := by
    apply PolydiscHardy.ext
    intro z _
    have hpt : (⟨f.toPolydisc⟩ + ⟨g.toPolydisc⟩ : DiskHardySpace p).toPolydisc z =
        (⟨f.toPolydisc⟩ + ⟨g.toPolydisc⟩ : DiskHardySpace p) (z 0) := by
      rw [DiskHardySpace.apply_eq_toPolydisc]
      congr 1; funext i; fin_cases i; rfl
    rw [hpt, DiskHardySpace.add_apply]
    change f.toPolydisc (fun _ ↦ z 0) + g.toPolydisc (fun _ ↦ z 0) =
      (f.toPolydisc + g.toPolydisc) z
    rw [PolydiscHardy.add_apply]
    have hz : (fun _ : Fin 1 ↦ z 0) = z := funext fun i ↦ by fin_cases i; rfl
    rw [hz]
  simpa only [DiskHardySpace.norm_eq_toPolydisc, hfg, norm_eq_toPolydisc] using htri

/-- General quasi-triangle inequality valid for all `0 < p < ∞`. -/
theorem norm_add_le_general (f g : DiskHardyFSpace p) :
    ‖f + g‖ ≤ max 1 ((2 : ℝ) ^ (1 / p - 1)) * (‖f‖ + ‖g‖) := by
  have hsum : 0 ≤ ‖f‖ + ‖g‖ := add_nonneg (norm_nonneg f) (norm_nonneg g)
  rcases le_total p 1 with hp1 | hp1
  · exact (norm_add_le_of_le_one hp1 f g).trans
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((2 : ℝ) ^ (1 / p - 1))) hsum)
  · exact (norm_add_le_of_one_le hp1 f g).trans <| by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ((2 : ℝ) ^ (1 / p - 1))) hsum

/-- **Interior pointwise growth estimate**: for `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖`. -/
theorem norm_apply_le (f : DiskHardyFSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  have h := PolydiscHardy.norm_apply_le f.toPolydisc
    (DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)
  simpa only [Fin.prod_univ_one, apply_eq_toPolydisc, norm_eq_toPolydisc] using h

/-- **Simplified interior growth estimate**: for `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ (2 / (1 - ‖z‖)) ^ (1 / p) * ‖f‖`. -/
theorem norm_apply_le_two_div (f : DiskHardyFSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (2 / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hratio : (1 + ‖z‖) / (1 - ‖z‖) ≤ 2 / (1 - ‖z‖) :=
    div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hz1).le
  have hpow : ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) ≤ (2 / (1 - ‖z‖)) ^ (1 / p) :=
    Real.rpow_le_rpow (div_nonneg (by positivity) (sub_pos.mpr hz1).le) hratio
      (one_div_nonneg.mpr hp_pos.le)
  exact (norm_apply_le f hz).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg f))

end AlgebraicAndQuasiNorm

/-! ### Section 3: Canonical F-Space Metric, Completeness, Baire Property, and Derivatives -/

section FSpaceMetric

variable {p : ℝ} [Fact (0 < p)]

/-- Canonical translation-invariant F-space `MetricSpace` on `DiskHardyFSpace p` with metric
`dist f g = if p < 1 then ‖f - g‖ ^ p else ‖f - g‖`. -/
noncomputable instance instMetricSpace : MetricSpace (DiskHardyFSpace p) where
  dist f g := if p < 1 then ‖f - g‖ ^ p else ‖f - g‖
  dist_self f := by
    rw [sub_self, norm_zero]
    split_ifs
    · exact Real.zero_rpow hp_pos.ne'
    · rfl
  dist_comm f g := by rw [norm_sub_rev]
  dist_triangle f g h := by
    have hEq : f - h = (f - g) + (g - h) := by abel
    rw [hEq]
    split_ifs with hp1
    · exact norm_add_rpow_le hp1.le (f - g) (g - h)
    · exact norm_add_le_of_one_le (not_lt.mp hp1) (f - g) (g - h)
  eq_of_dist_eq_zero {f g} hfg := by
    have hnorm : ‖f - g‖ = 0 := by
      split_ifs at hfg
      · exact (Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hfg
      · exact hfg
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Definitional expansion of `dist` on `DiskHardyFSpace p`. -/
theorem dist_def (f g : DiskHardyFSpace p) :
    dist f g = if p < 1 then ‖f - g‖ ^ p else ‖f - g‖ := rfl

/-- Explicit F-metric formula `dist f g = ‖f - g‖ ^ p` in the sub-unit regime `0 < p < 1`. -/
theorem dist_eq_rpow (hp1 : p < 1) (f g : DiskHardyFSpace p) :
    dist f g = ‖f - g‖ ^ p := ite_eq_left hp1

/-- Explicit metric formula `dist f g = ‖f - g‖` in the Banach regime `1 ≤ p`. -/
theorem dist_eq_norm (hp1 : 1 ≤ p) (f g : DiskHardyFSpace p) :
    dist f g = ‖f - g‖ := ite_eq_right (not_lt.mpr hp1)

/-- Canonical uniform isomorphism `DiskHardyFSpace p ≃ᵤ PolydiscHardy p 1`. -/
noncomputable def uniformEquivPolydisc : DiskHardyFSpace p ≃ᵤ PolydiscHardy p 1 where
  toFun f := f.toPolydisc
  invFun g := ⟨g⟩
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl
  uniformContinuous_toFun := by
    rw [UniformContinuous,
      Filter.HasBasis.tendsto_iff Metric.uniformity_basis_dist PolydiscHardy.uniformity_hasBasis]
    intro ε hε
    rcases lt_or_ge p 1 with hp1 | hp1
    · refine ⟨ε ^ p, Real.rpow_pos_of_pos hε p, fun ⟨f, g⟩ hfg ↦ ?_⟩
      change dist f g < ε ^ p at hfg
      rw [dist_eq_rpow hp1] at hfg
      change ‖(f - g).toPolydisc‖ < ε
      rw [← norm_eq_toPolydisc]
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hfg
        (one_div_pos.mpr (hp_pos (p := p)))
      rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
        mul_one_div_cancel (hp_pos (p := p)).ne', Real.rpow_one, Real.rpow_one] at hpow
    · refine ⟨ε, hε, fun ⟨f, g⟩ hfg ↦ ?_⟩
      change dist f g < ε at hfg
      rw [dist_eq_norm hp1] at hfg
      exact hfg
  uniformContinuous_invFun := by
    rw [UniformContinuous,
      Filter.HasBasis.tendsto_iff PolydiscHardy.uniformity_hasBasis Metric.uniformity_basis_dist]
    intro ε hε
    rcases lt_or_ge p 1 with hp1 | hp1
    · refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε (1 / p), fun ⟨f, g⟩ hfg ↦ ?_⟩
      change dist (⟨f⟩ : DiskHardyFSpace p) ⟨g⟩ < ε
      rw [dist_eq_rpow hp1]
      change ‖f - g‖ ^ p < ε
      have hpow := Real.rpow_lt_rpow (PolydiscHardy.norm_nonneg _) hfg (hp_pos (p := p))
      rwa [← Real.rpow_mul hε.le, one_div_mul_cancel (hp_pos (p := p)).ne', Real.rpow_one] at hpow
    · refine ⟨ε, hε, fun ⟨f, g⟩ hfg ↦ ?_⟩
      change dist (⟨f⟩ : DiskHardyFSpace p) ⟨g⟩ < ε
      rw [dist_eq_norm hp1]
      exact hfg

@[simp]
theorem uniformEquivPolydisc_apply (f : DiskHardyFSpace p) :
    uniformEquivPolydisc f = f.toPolydisc := rfl

@[simp]
theorem uniformEquivPolydisc_symm_apply (g : PolydiscHardy p 1) :
    uniformEquivPolydisc.symm g = ⟨g⟩ := rfl

/-- Filter convergence in `DiskHardyFSpace p` is equivalent to `‖u i - f‖ → 0`. -/
theorem tendsto_iff_norm_sub_tendsto_zero {ι : Type*} {l : Filter ι}
    {u : ι → DiskHardyFSpace p} {f : DiskHardyFSpace p} :
    Tendsto u l (𝓝 f) ↔ Tendsto (fun i ↦ ‖u i - f‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  rcases lt_or_ge p 1 with hp1 | hp1
  · constructor
    · intro hu ε hε
      filter_upwards [hu (ε ^ p) (Real.rpow_pos_of_pos hε p)] with i hi
      rw [dist_eq_rpow hp1] at hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hi
        (one_div_pos.mpr (hp_pos (p := p)))
      rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
        mul_one_div_cancel (hp_pos (p := p)).ne', Real.rpow_one, Real.rpow_one] at hpow
    · intro hu ε hε
      filter_upwards [hu (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε (1 / p))] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hi
      rw [dist_eq_rpow hp1]
      have hpow := Real.rpow_lt_rpow (norm_nonneg _) hi (hp_pos (p := p))
      rwa [← Real.rpow_mul hε.le, one_div_mul_cancel (hp_pos (p := p)).ne', Real.rpow_one] at hpow
  · simp_rw [dist_eq_norm hp1, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]

/-- `DiskHardyFSpace p` is a complete metric space for every `0 < p < ∞`. -/
instance instCompleteSpace : CompleteSpace (DiskHardyFSpace p) :=
  (uniformEquivPolydisc (p := p)).completeSpace_iff.mpr inferInstance

end FSpaceMetric

/-- `DiskHardyFSpace p` is a Baire space (as a complete metric space) for every `0 < p < ∞`. -/
theorem baireSpace (p : ℝ) [Fact (0 < p)] : BaireSpace (DiskHardyFSpace p) :=
  inferInstance

section FSpaceTopology

variable {p : ℝ} [Fact (0 < p)]

/-- Addition on `DiskHardyFSpace p` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (DiskHardyFSpace p) where
  continuous_add := by
    have hEq : (fun q : DiskHardyFSpace p × DiskHardyFSpace p ↦ q.1 + q.2) =
        fun q ↦ uniformEquivPolydisc.symm
          (uniformEquivPolydisc q.1 + uniformEquivPolydisc q.2) :=
      funext fun _ ↦ rfl
    rw [hEq]
    exact uniformEquivPolydisc.symm.continuous.comp
      ((uniformEquivPolydisc.continuous.comp continuous_fst).add
        (uniformEquivPolydisc.continuous.comp continuous_snd))

/-- `DiskHardyFSpace p` is a Hausdorff topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (DiskHardyFSpace p) where
  continuous_add := continuous_add
  continuous_neg := by
    have hEq : (fun f : DiskHardyFSpace p ↦ -f) =
        fun f ↦ uniformEquivPolydisc.symm (-uniformEquivPolydisc f) :=
      funext fun _ ↦ rfl
    rw [hEq]
    exact uniformEquivPolydisc.symm.continuous.comp uniformEquivPolydisc.continuous.neg

/-- Complex scalar multiplication on `DiskHardyFSpace p` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (DiskHardyFSpace p) where
  continuous_smul := by
    have hEq : (fun q : ℂ × DiskHardyFSpace p ↦ q.1 • q.2) =
        fun q ↦ uniformEquivPolydisc.symm (q.1 • uniformEquivPolydisc q.2) :=
      funext fun _ ↦ rfl
    rw [hEq]
    exact uniformEquivPolydisc.symm.continuous.comp
      (continuous_fst.smul (uniformEquivPolydisc.continuous.comp continuous_snd))

/-- Real scalar multiplication on `DiskHardyFSpace p` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (DiskHardyFSpace p) where
  continuous_smul := by
    have hEq : (fun q : ℝ × DiskHardyFSpace p ↦ q.1 • q.2) =
        fun q ↦ uniformEquivPolydisc.symm ((q.1 : ℂ) • uniformEquivPolydisc q.2) :=
      funext fun _ ↦ rfl
    rw [hEq]
    exact uniformEquivPolydisc.symm.continuous.comp
      ((Complex.continuous_ofReal.comp continuous_fst).smul
        (uniformEquivPolydisc.continuous.comp continuous_snd))

/-- `DiskHardyFSpace p` is a Hausdorff space. -/
instance instT2Space : T2Space (DiskHardyFSpace p) :=
  inferInstance

/-- Convergence in `DiskHardyFSpace p` implies locally uniform convergence on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → DiskHardyFSpace p} {f : DiskHardyFSpace p} (hF : Tendsto F l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hz₀_lt : ‖z₀‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz₀]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz₀]
  have hr_pos : 0 < r := lt_of_le_of_lt (_root_.norm_nonneg z₀) hz₀_lt
  set C : ℝ := ((1 + r) / (1 - r)) ^ (1 / p)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact Real.rpow_pos_of_pos (div_pos (by linarith) (sub_pos.mpr hr1)) _
  refine ⟨Metric.ball (0 : ℂ) r,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_lt)), ?_⟩
  have hnorm : Tendsto (fun i ↦ ‖F i - f‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hF
  filter_upwards [(Metric.tendsto_nhds.mp hnorm) (ε / C) (div_pos hε hC_pos)] with i hi z hz
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzr.trans hr1)
  have hbd := norm_apply_le (f - F i) hz1
  have hratio : (1 + ‖z‖) / (1 - ‖z‖) ≤ (1 + r) / (1 - r) :=
    div_le_div₀ (by linarith [_root_.norm_nonneg z]) (by linarith) (sub_pos.mpr hr1) (by linarith)
  have hpow : ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) ≤ C :=
    Real.rpow_le_rpow (div_nonneg (by positivity) (sub_pos.mpr (hzr.trans hr1)).le) hratio
      (one_div_nonneg.mpr hp_pos.le)
  have hlt : ‖F i - f‖ < ε / C := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hi
  rw [Complex.dist_eq]
  calc
    ‖f z - F i z‖ = ‖(f - F i) z‖ := by rw [sub_apply]
    _ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f - F i‖ := hbd
    _ ≤ C * ‖F i - f‖ := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Convergence in `DiskHardyFSpace p` implies locally uniform convergence of all iterated
derivatives `iteratedDeriv n (F i)` to `iteratedDeriv n f` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_iteratedDeriv_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → DiskHardyFSpace p} {f : DiskHardyFSpace p} (hF : Tendsto F l (𝓝 f)) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i z ↦ iteratedDeriv n (F i) z) (iteratedDeriv n f) l
      (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using tendstoLocallyUniformlyOn_of_tendsto hF
  | succ n ih =>
    have hdiff : ∀ᶠ i in l,
        DifferentiableOn ℂ (fun z ↦ iteratedDeriv n (F i) z) (Metric.ball (0 : ℂ) 1) :=
      Eventually.of_forall fun i ↦ differentiableOn_iteratedDeriv (F i) n
    have hderiv := ih.deriv hdiff Metric.isOpen_ball
    simpa only [Function.comp_def, iteratedDeriv_succ] using hderiv

end FSpaceTopology

/-! ### Section 4: Monomials, Continuous Functionals, Dilations, and Banach Bridge -/

section FunctionalsAndDilations

/-- Continuity criterion for a `ℂ`-linear functional `DiskHardyFSpace p →ₗ[ℂ] ℂ` from a
quasi-norm bound `‖φ f‖ ≤ C * ‖f‖`. -/
theorem continuous_linearMap_toComplex_of_norm_le {p : ℝ} [Fact (0 < p)]
    (φ : DiskHardyFSpace p →ₗ[ℂ] ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ f : DiskHardyFSpace p, ‖φ f‖ ≤ C * ‖f‖) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro f₀
  have hnorm : Tendsto (fun f : DiskHardyFSpace p ↦ ‖f - f₀‖) (𝓝 f₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hnorm) (ε / (C + 1)) (div_pos hε (by linarith))] with
    f hf
  have hlt : ‖f - f₀‖ < ε / (C + 1) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hf
  rw [Complex.dist_eq, ← map_sub]
  calc
    ‖φ (f - f₀)‖ ≤ C * ‖f - f₀‖ := hbound (f - f₀)
    _ ≤ (C + 1) * ‖f - f₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuity criterion for a `ℂ`-linear endomorphism of `DiskHardyFSpace p` from a quasi-norm
bound `‖T f‖ ≤ C * ‖f‖`. -/
theorem continuous_linearMap_of_norm_le {p : ℝ} [Fact (0 < p)]
    (T : DiskHardyFSpace p →ₗ[ℂ] DiskHardyFSpace p) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ f : DiskHardyFSpace p, ‖T f‖ ≤ C * ‖f‖) : Continuous T := by
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : Tendsto (fun f : DiskHardyFSpace p ↦ ‖f - f₀‖) (𝓝 f₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hnorm) (ε / (C + 1)) (div_pos hε (by linarith))] with
    f hf
  have hlt : ‖f - f₀‖ < ε / (C + 1) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← map_sub]
  calc
    ‖T (f - f₀)‖ ≤ C * ‖f - f₀‖ := hbound (f - f₀)
    _ ≤ (C + 1) * ‖f - f₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- The canonical analytic monomial `z ↦ z ^ n` in `DiskHardyFSpace p`. -/
noncomputable def monomial (p : ℝ) [Fact (0 < p)] (n : ℕ) : DiskHardyFSpace p :=
  ⟨PolydiscHardy.monomial p 1 (fun _ ↦ n)⟩

@[simp]
theorem monomial_apply_of_mem (p : ℝ) [Fact (0 < p)] (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial p n z = z ^ n := by
  rw [apply_eq_toPolydisc, monomial, PolydiscHardy.monomial_apply_of_mem _
    (DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)]
  simp

@[simp]
theorem monomial_apply_of_notMem (p : ℝ) [Fact (0 < p)] (n : ℕ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial p n z = 0 :=
  (monomial p n).eq_zero_of_notMem hz

/-- Every analytic monomial `monomial p n` has unit quasi-norm in `DiskHardyFSpace p`. -/
@[simp]
theorem norm_monomial (p : ℝ) [Fact (0 < p)] (n : ℕ) : ‖monomial p n‖ = 1 :=
  PolydiscHardy.norm_monomial p 1 (fun _ ↦ n)

private theorem monomial_zero_ne_zero (p : ℝ) [Fact (0 < p)] : monomial p 0 ≠ 0 := fun h ↦ by
  have hn := congrArg norm h
  rw [norm_monomial, norm_zero] at hn
  exact one_ne_zero hn

/-- Nontriviality instance for `DiskHardyFSpace p`. -/
instance nontrivial (p : ℝ) [Fact (0 < p)] : Nontrivial (DiskHardyFSpace p) :=
  ⟨⟨monomial p 0, 0, monomial_zero_ne_zero p⟩⟩

/-- Continuous complex-linear point evaluation at `z ∈ Metric.ball (0 : ℂ) 1` on
`DiskHardyFSpace p`. -/
noncomputable def evalCLM (p : ℝ) [Fact (0 < p)] (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : DiskHardyFSpace p →L[ℂ] ℂ :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (continuous_linearMap_toComplex_of_norm_le _
      (Real.rpow_nonneg
        (div_nonneg (by linarith [_root_.norm_nonneg z])
          (sub_pos.mpr (mem_ball_zero_iff.mp hz)).le) _)
      fun f ↦ norm_apply_le f hz)

@[simp]
theorem evalCLM_apply (p : ℝ) [Fact (0 < p)] (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardyFSpace p) : evalCLM p z hz f = f z := rfl

/-- Cauchy-integral bound on the `n`-th Taylor coefficient of `f : DiskHardyFSpace p` on any
radius `0 < r < 1`. -/
theorem norm_taylorCoeff_le_of_radius {p : ℝ} [Fact (0 < p)] (f : DiskHardyFSpace p) (n : ℕ)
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
`DiskHardyFSpace p`. -/
noncomputable def taylorCoeffCLM (p : ℝ) [Fact (0 < p)] (n : ℕ) :
    DiskHardyFSpace p →L[ℂ] ℂ :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        rw [show ⇑(f + g) = (⇑f : ℂ → ℂ) + (⇑g : ℂ → ℂ) from
              funext fun z ↦ add_apply f g z,
          iteratedDeriv_add ((f.analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top)
            ((g.analyticAt (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top), mul_add]
      map_smul' := fun c f ↦ by
        rw [show ⇑(c • f) = fun z : ℂ ↦ c * f z from funext fun z ↦ smul_apply c f z,
          iteratedDeriv_const_mul_field]
        simp only [RingHom.id_apply, smul_eq_mul]; ring }
    (continuous_linearMap_toComplex_of_norm_le _
      (C := ((3 : ℝ) ^ (1 / p) * (2 : ℝ) ^ n))
      (by positivity)
      fun f ↦ by
        have h := norm_taylorCoeff_le_of_radius f n (r := 1 / 2) (by norm_num) (by norm_num)
        rwa [show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num,
          show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h)

/-- Formula for `taylorCoeffCLM p n f` as `(n!)⁻¹ * iteratedDeriv n f 0`. -/
theorem taylorCoeffCLM_eq_iteratedDeriv (p : ℝ) [Fact (0 < p)] (n : ℕ)
    (f : DiskHardyFSpace p) :
    taylorCoeffCLM p n f = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := rfl

/-- The `n`-th Taylor coefficient of `monomial p m` is `1` if `n = m` and `0` otherwise. -/
theorem taylorCoeffCLM_monomial (p : ℝ) [Fact (0 < p)] (n m : ℕ) :
    taylorCoeffCLM p n (monomial p m) = if n = m then 1 else 0 := by
  have hev : (monomial p m : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ m) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact monomial_apply_of_mem p m hz
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp [h]

/-- Radial dilation `f_r(z) = f(r z)` as a continuous `ℂ`-linear contraction on
`DiskHardyFSpace p` for `0 ≤ r < 1`. -/
noncomputable def radDil (p : ℝ) [Fact (0 < p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardyFSpace p →L[ℂ] DiskHardyFSpace p :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ ⟨PolydiscHardy.radDil hr0 hr1 f.toPolydisc⟩
      map_add' := fun f g ↦ ext fun z hz ↦ by
        have hmem : (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 :=
          DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz
        change PolydiscHardy.radDil hr0 hr1 (f.toPolydisc + g.toPolydisc) (fun _ ↦ z) =
          PolydiscHardy.radDil hr0 hr1 f.toPolydisc (fun _ ↦ z) +
            PolydiscHardy.radDil hr0 hr1 g.toPolydisc (fun _ ↦ z)
        rw [PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.add_apply]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        have hmem : (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 :=
          DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz
        change PolydiscHardy.radDil hr0 hr1 (c • f.toPolydisc) (fun _ ↦ z) =
          c * PolydiscHardy.radDil hr0 hr1 f.toPolydisc (fun _ ↦ z)
        rw [PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.radDil_apply_of_mem hr0 hr1 _ hmem,
          PolydiscHardy.smul_apply] }
    (continuous_linearMap_of_norm_le _ zero_le_one fun f ↦ by
      rw [one_mul]; exact PolydiscHardy.norm_radDil_le hr0 hr1 f.toPolydisc)

section TaylorAndDilations

variable {p : ℝ} [Fact (0 < p)]

/-- Power-series expansion of `f : DiskHardyFSpace p` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskHardyFSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM p n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    rw [taylorCoeffCLM_eq_iteratedDeriv, sub_zero, smul_eq_mul, smul_eq_mul]; ring

/-- Absolute summability of the Taylor series `∑ ‖taylorCoeffCLM p k f‖ * r ^ k` for `0 ≤ r < 1`. -/
theorem summable_norm_taylorCoeff_mul_pow (f : DiskHardyFSpace p) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖taylorCoeffCLM p k f‖ * r ^ k) := by
  set ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hsum : Summable (fun k : ℕ ↦ ((1 + ρ) / (1 - ρ)) ^ (1 / p) * ‖f‖ * (r / ρ) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le)
      ((div_lt_one hρ0).mpr hrρ)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (_root_.norm_nonneg _) (pow_nonneg hr0 k))
    (fun k ↦ ?_) hsum
  have hb := norm_taylorCoeff_le_of_radius f k hρ0 hρ1
  rw [← taylorCoeffCLM_eq_iteratedDeriv] at hb
  calc ‖taylorCoeffCLM p k f‖ * r ^ k
      ≤ (((1 + ρ) / (1 - ρ)) ^ (1 / p) * ρ⁻¹ ^ k * ‖f‖) * r ^ k :=
        mul_le_mul_of_nonneg_right hb (pow_nonneg hr0 k)
    _ = ((1 + ρ) / (1 - ρ)) ^ (1 / p) * ‖f‖ * (r / ρ) ^ k := by
        rw [div_pow, inv_pow]; ring

/-- Two elements of `DiskHardyFSpace p` with identical Taylor coefficients at `0` are equal. -/
theorem ext_of_taylorCoeffCLM_eq {f g : DiskHardyFSpace p}
    (h : ∀ n : ℕ, taylorCoeffCLM p n f = taylorCoeffCLM p n g) : f = g := by
  ext z hz
  have hf := hasSum_taylorCoeffCLM_mul_pow f hz
  simp_rw [h] at hf
  exact hf.unique (hasSum_taylorCoeffCLM_mul_pow g hz)

private lemma cast_descFactorial_mul_factorial (k n : ℕ) :
    (((k + n).descFactorial n : ℕ) : ℂ) * (k.factorial : ℂ) = ((k + n).factorial : ℂ) := by
  have h := Nat.factorial_mul_descFactorial (n := k + n) (k := n) (Nat.le_add_left n k)
  rw [Nat.add_sub_cancel, mul_comm] at h
  exact_mod_cast h

private lemma descFactorial_eq_prod_range_add (k n : ℕ) :
    (k + n).descFactorial n = ∏ j ∈ Finset.range n, (k + 1 + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.succ_descFactorial_succ, Finset.prod_range_succ, ← ih]
    ring

/-- The `k`-th Taylor coefficient of `iteratedDeriv n f` at `0` equals
`(k + n).descFactorial n * taylorCoeffCLM p (k + n) f`. -/
theorem iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM (f : DiskHardyFSpace p) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM p (k + n) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, taylorCoeffCLM_eq_iteratedDeriv]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkn0 : ((k + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
  have hfac := cast_descFactorial_mul_factorial k n
  calc
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv (k + n) f 0
        = (((k + n).descFactorial n : ℕ) : ℂ) * ((k + n).factorial : ℂ)⁻¹ *
            iteratedDeriv (k + n) f 0 := by
          rw [← hfac]; field_simp [hk0, hkn0]
    _ = (((k + n).descFactorial n : ℕ) : ℂ) *
          (((k + n).factorial : ℂ)⁻¹ * iteratedDeriv (k + n) f 0) := by ring

/-- Product form of the Taylor-coefficient shift for `iteratedDeriv n f`:
`((k!)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 = (∏ j < n, (k + 1 + j)) * a_{k + n}(f)`. -/
theorem iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM (f : DiskHardyFSpace p) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 =
      (∏ j ∈ Finset.range n, ((k + 1 + j : ℕ) : ℂ)) * taylorCoeffCLM p (k + n) f := by
  rw [iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM, descFactorial_eq_prod_range_add]
  push_cast; rfl

/-- If `g : DiskHardyFSpace p` agrees with `iteratedDeriv n f` on `Metric.ball (0 : ℂ) 1`, then
`taylorCoeffCLM p k g = ((k + n).descFactorial n) * taylorCoeffCLM p (k + n) f`. -/
theorem taylorCoeffCLM_eq_of_eqOn_iteratedDeriv {f g : DiskHardyFSpace p} {n : ℕ}
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = iteratedDeriv n f z) (k : ℕ) :
    taylorCoeffCLM p k g =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM p (k + n) f := by
  have hev : (g : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv n f :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hg
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq k]
  exact iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n

/-- Taylor coefficient formula for `mkOfDifferentiableOn (iteratedDeriv n f)`:
`taylorCoeffCLM p k (mkOfDifferentiableOn (iteratedDeriv n f) _ hb)` equals
`((k + n).descFactorial n) * taylorCoeffCLM p (k + n) f` (and likewise in product form
`(∏ j ∈ Finset.range n, (k + 1 + j)) * taylorCoeffCLM p (k + n) f`). -/
theorem taylorCoeffCLM_succ_iteratedDeriv (f : DiskHardyFSpace p) (n k : ℕ)
    (hb : DiskHardySpace.SatisfiesHardyBound p (iteratedDeriv n f)) :
    taylorCoeffCLM p k
        (mkOfDifferentiableOn (iteratedDeriv n f) (f.differentiableOn_iteratedDeriv n) hb) =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM p (k + n) f :=
  taylorCoeffCLM_eq_of_eqOn_iteratedDeriv
    (fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem _ hb hz) k

/-- First-derivative shift formula for `taylorCoeffCLM`: if `deriv f` satisfies the Hardy $L^p$
bound, then the `k`-th Taylor coefficient of `mkOfDifferentiableOn (deriv f) _ hb` equals
`(k + 1) * taylorCoeffCLM p (k + 1) f`. -/
theorem taylorCoeffCLM_deriv (f : DiskHardyFSpace p) (k : ℕ)
    (hb : DiskHardySpace.SatisfiesHardyBound p (deriv f)) :
    taylorCoeffCLM p k
        (mkOfDifferentiableOn (deriv f)
          (DifferentiableOn.deriv f.differentiableOn Metric.isOpen_ball) hb) =
      ((k + 1 : ℕ) : ℂ) * taylorCoeffCLM p (k + 1) f := by
  have hev : (mkOfDifferentiableOn (deriv f)
      (DifferentiableOn.deriv f.differentiableOn Metric.isOpen_ball) hb :
      ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 1 f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [mkOfDifferentiableOn_apply_of_mem _ hb hz, iteratedDeriv_one]
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq k,
    iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM]
  simp only [Nat.descFactorial_one]

@[simp]
theorem radDil_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardyFSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    radDil p r hr0 hr1 f z = f ((r : ℂ) * z) :=
  PolydiscHardy.radDil_apply_of_mem hr0 hr1 f.toPolydisc
    (DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)

/-- The $p$-th power quasi-norm of `radDil p r hr0 hr1 f` equals `radialMean p f r`. -/
theorem norm_radDil_rpow (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (f : DiskHardyFSpace p) :
    ‖radDil p r hr0 hr1 f‖ ^ p = DiskHardySpace.radialMean p f r := by
  change ‖PolydiscHardy.radDil hr0 hr1 f.toPolydisc‖ ^ p = DiskHardySpace.radialMean p f r
  have h := PolydiscHardy.norm_dilate_rpow hr0 hr1 f.toPolydisc
  rwa [polydiscRadialMean_one_eq_radialMean] at h

/-- Radial dilation is a contraction on `DiskHardyFSpace p`. -/
theorem norm_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (f : DiskHardyFSpace p) :
    ‖radDil p r hr0 hr1 f‖ ≤ ‖f‖ :=
  PolydiscHardy.norm_radDil_le hr0 hr1 f.toPolydisc

/-- Radial dilation scales the `n`-th Taylor coefficient by `r ^ n`. -/
theorem taylorCoeffCLM_radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) (f : DiskHardyFSpace p) :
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
      have hdk : DifferentiableAt ℂ (iteratedDeriv k f) ((r : ℂ) * z) :=
        (f.differentiableOn_iteratedDeriv k).differentiableAt (Metric.isOpen_ball.mem_nhds hrz)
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

end TaylorAndDilations

end FunctionalsAndDilations

/-! ### Section 5: Isometric Equivalence with Banach $H^p(\mathbb{D})$ for $1 \le p < \infty$ -/

section BanachBridge

/-- Lift `Fact (1 ≤ p)` to `Fact (0 < p)`. -/
scoped instance instFactZeroLtOfOneLe {p : ℝ} [Fact (1 ≤ p)] : Fact (0 < p) :=
  ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩

variable {p : ℝ} [Fact (1 ≤ p)]

/-- When `1 ≤ p`, `DiskHardyFSpace p` is a `NormedAddCommGroup` whose metric coincides
definitionally with the F-space `MetricSpace`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (DiskHardyFSpace p) where
  toNorm := instNorm
  toAddCommGroup := instAddCommGroup
  toMetricSpace := instMetricSpace
  dist_eq f g := by
    change (if p < 1 then ‖f - g‖ ^ p else ‖f - g‖) = ‖-f + g‖
    rw [ite_eq_right (not_lt.mpr (Fact.out : 1 ≤ p)), neg_add_eq_sub, norm_sub_rev]

/-- When `1 ≤ p`, `DiskHardyFSpace p` is a complex normed vector space. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (DiskHardyFSpace p) where
  toModule := instModuleComplex
  norm_smul_le c f := (norm_smul c f).le

/-- When `1 ≤ p`, `DiskHardyFSpace p` is a real normed vector space. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (DiskHardyFSpace p) where
  toModule := instModuleReal
  norm_smul_le r f := by
    rw [norm_real_smul, Real.norm_eq_abs]

end BanachBridge

/-- For `1 ≤ p`, `DiskHardyFSpace p` is isometrically `ℂ`-linearly isomorphic to the Banach space
`DiskHardySpace p`. -/
noncomputable def diskHardyEquiv (p : ℝ) [Fact (1 ≤ p)] :
    DiskHardyFSpace p ≃ₗᵢ[ℂ] DiskHardySpace p where
  toFun f := ⟨f.toPolydisc⟩
  invFun g := ⟨g.toPolydisc⟩
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun ⟨_⟩ ↦ rfl
  map_add' f g := DiskHardySpace.ext fun z _ ↦ by
    rw [DiskHardySpace.add_apply, DiskHardySpace.apply_eq_toPolydisc,
      DiskHardySpace.apply_eq_toPolydisc, DiskHardySpace.apply_eq_toPolydisc,
      ← apply_eq_toPolydisc, ← apply_eq_toPolydisc, ← apply_eq_toPolydisc, add_apply]
  map_smul' c f := DiskHardySpace.ext fun z _ ↦ by
    rw [RingHom.id_apply, DiskHardySpace.smul_apply, DiskHardySpace.apply_eq_toPolydisc,
      DiskHardySpace.apply_eq_toPolydisc, ← apply_eq_toPolydisc, ← apply_eq_toPolydisc,
      smul_apply]
  norm_map' _ := rfl

@[simp]
theorem diskHardyEquiv_apply {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardyFSpace p) (z : ℂ) :
    diskHardyEquiv p f z = f z := rfl

@[simp]
theorem diskHardyEquiv_symm_apply {p : ℝ} [Fact (1 ≤ p)] (g : DiskHardySpace p) (z : ℂ) :
    (diskHardyEquiv p).symm g z = g z := rfl

end DiskHardyFSpace

end Complex
