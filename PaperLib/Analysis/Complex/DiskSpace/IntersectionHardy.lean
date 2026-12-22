/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicIntersection
public import PaperLib.Analysis.Complex.DiskSpace.SubOneDensity

/-!
# Analytic Intersection Hardy F-Spaces $\bigcap_{p < a} H^p(\mathbb{D})$ ($0 < a \le \infty$)

This module constructs the analytic intersection Hardy F-space `Complex.DiskHardyFSpaceBelow a`
modeling $\bigcap_{p < a} H^p(\mathbb{D})$ across $0 < a \le \infty$ on top of
`Complex.DiskHardyFSpace`, `Complex.cofinalHardyExp`, and `Metric.countableSumMetricSpace`, and
establishes its F-space structure, continuous embeddings, Taylor functionals, radial dilations,
real-part operator into `Complex.HarmonicHardySpaceBelow a`, and polynomial density:

1. **Carrier & algebraic structure**: `DiskHardyFSpaceBelow a` (`FunLike`, `@[ext]`,
   `differentiableOn`, `analyticAt`, `continuousOn`, `differentiableOn_iteratedDeriv`,
   `hardyBound`, `mkOfDifferentiableOn`, `AddCommGroup`, `Module ℂ`, `Module ℝ`,
   `IsScalarTower ℝ ℂ`, and injective level inclusions `toDiskHardy`).
2. **Levelwise distance, cofinal F-metric, completeness & TVS**: `levelDist` and `levelDist_mono`
   across all three regimes (`q < 1`, `p < 1 ≤ q`, `1 ≤ p`), `instMetricSpace` along
   `Complex.cofinalHardyExp a`, `tendsto_iff_forall_tendsto_toDiskHardy`, cofinal sequence
   independence (`uniformSpace_eq_of_strictMono`, `topologicalSpace_eq_of_strictMono`),
   `instCompleteSpace`, `baireSpace`, Hausdorff TVS instances, and locally uniform derivative
   convergence (`tendstoLocallyUniformlyOn_of_tendsto`, `tendsto_iteratedDeriv_of_tendsto`).
3. **Embeddings, functionals, radial dilations & polynomial density (`0 < a ≤ ∞`)**:
   `toDiskHardyCLM`, `ofHInfty`, `ofDiskHardy`, `realPartToHarmonic`, `monomial`, `nontrivial`,
   `polynomialToDiskHardyBelow` (`range_polynomialToDiskHardyBelow_eq_span_monomial`), `evalCLM`,
   `taylorCoeffCLM`, `radDil` (`tendsto_radDil`, `tendsto_sum_taylorCoeffCLM_radDil`),
   `dense_span_monomial`, and `denseRange_polynomialToDiskHardyBelow`.

## Main declarations

In `Complex` and `Complex.DiskHardyFSpaceBelow`:
- `Complex.DiskHardyFSpaceBelow`, `ext`, `eq_zero_of_notMem`, `differentiableOn`, `analyticAt`,
  `continuousOn`, `differentiableOn_iteratedDeriv`, `hardyBound`, `mkOfDifferentiableOn`,
  `toDiskHardy`, `toDiskHardy_injective`
- `levelDist`, `levelDist_def`, `levelDist_eq`, `levelDist_nonneg`, `levelDist_self`,
  `levelDist_comm`, `levelDist_triangle`, `levelDist_add_right`, `levelDist_eq_zero_iff`,
  `levelDist_mono`
- `instMetricSpace`, `dist_def`, `tendsto_iff_forall_tendsto_toDiskHardy`,
  `uniformSpace_eq_of_strictMono`, `topologicalSpace_eq_of_strictMono`, `instCompleteSpace`,
  `baireSpace`, `instContinuousAdd`, `instIsTopologicalAddGroup`, `instContinuousSMulComplex`,
  `instContinuousSMulReal`, `instT2Space`, `tendstoLocallyUniformlyOn_of_tendsto`,
  `tendsto_iteratedDeriv_of_tendsto`
- `toDiskHardyCLM`, `ofHInfty`, `ofDiskHardy`, `realPartToHarmonic`, `monomial`, `nontrivial`,
  `polynomialToDiskHardyBelow`, `range_polynomialToDiskHardyBelow_eq_span_monomial`, `evalCLM`,
  `taylorCoeffCLM`, `taylorCoeffCLM_eq_iteratedDeriv`, `taylorCoeffCLM_monomial`,
  `hasSum_taylorCoeffCLM_mul_pow`, `iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM`,
  `iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM`, `taylorCoeffCLM_succ_iteratedDeriv`,
  `radDil`, `tendsto_radDil`, `tendsto_sum_taylorCoeffCLM_radDil`,
  `radDil_mem_closure_span_monomial`, `dense_span_monomial`,
  `denseRange_polynomialToDiskHardyBelow`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Carrier `DiskHardyFSpaceBelow` and Algebraic Structure -/

/-- The analytic intersection Hardy space $\bigcap_{p < a} H^p(\mathbb{D})$ (`0 < a ≤ ∞`) of
holomorphic functions on `Metric.ball (0 : ℂ) 1` (canonically extended by `0` outside the open unit
disc) satisfying `DiskHardySpace.SatisfiesHardyBound p` for every `0 < p` with
`ENNReal.ofReal p < a`. -/
structure DiskHardyFSpaceBelow (a : ℝ≥0∞) where
  /-- The underlying complex-valued function on `ℂ`. -/
  toFun : ℂ → ℂ
  /-- Canonical normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- Uniform boundedness of radial $L^p$ means for every `0 < p` below `a`. -/
  hardyBound' : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → DiskHardySpace.SatisfiesHardyBound p toFun

namespace DiskHardyFSpaceBelow

section Core

private lemma radialPoint_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr.2

variable {a : ℝ≥0∞}

/-- Function-like coercion evaluating `f : DiskHardyFSpaceBelow a` on `ℂ`. -/
instance instFunLike : FunLike (DiskHardyFSpaceBelow a) ℂ ℂ where
  coe := DiskHardyFSpaceBelow.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `DiskHardyFSpaceBelow a` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (f : DiskHardyFSpaceBelow a) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    f z = 0 := f.eq_zero_of_notMem' z hz

/-- Two elements of `DiskHardyFSpaceBelow a` coincide iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskHardyFSpaceBelow a} (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every element of `DiskHardyFSpaceBelow a` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskHardyFSpaceBelow a) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := f.differentiableOn'

/-- Every element of `DiskHardyFSpaceBelow a` is analytic at each `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskHardyFSpaceBelow a) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z := f.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hz)

/-- Every element of `DiskHardyFSpaceBelow a` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskHardyFSpaceBelow a) : ContinuousOn f (Metric.ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every iterated derivative `iteratedDeriv n f` of `f : DiskHardyFSpaceBelow a` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_iteratedDeriv (f : DiskHardyFSpaceBelow a) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using f.differentiableOn
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball

/-- Every element of `DiskHardyFSpaceBelow a` satisfies `DiskHardySpace.SatisfiesHardyBound p` for
every `0 < p` with `ENNReal.ofReal p < a`. -/
theorem hardyBound (f : DiskHardyFSpaceBelow a) {p : ℝ} (hp : 0 < p) (hpa : ENNReal.ofReal p < a) :
    DiskHardySpace.SatisfiesHardyBound p f := f.hardyBound' p hp hpa

/-- Construct an element of `DiskHardyFSpaceBelow a` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `DiskHardySpace.SatisfiesHardyBound p` for all `0 < p` below
`a`, cutting off to `0` outside the disc. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → DiskHardySpace.SatisfiesHardyBound p f) :
    DiskHardyFSpaceBelow a where
  toFun := fun z ↦ by classical exact if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0
  eq_zero_of_notMem' z hz := by classical simp [hz]
  differentiableOn' := by classical exact hf.congr fun z hz ↦ by simp [hz]
  hardyBound' := by
    classical
    intro p hp hpa
    rcases (DiskHardySpace.satisfiesHardyBound_iff p f).mp (hb p hp hpa) with ⟨M, hM⟩
    refine (DiskHardySpace.satisfiesHardyBound_iff p _).mpr ⟨M, fun r hr ↦ ?_⟩
    have hcongr :
        DiskHardySpace.radialMean p (fun z ↦ if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0) r =
          DiskHardySpace.radialMean p f r :=
      MeasureTheory.integral_congr_ae <| Eventually.of_forall fun θ ↦ by
        simp [radialPoint_mem_ball hr θ]
    rw [hcongr]; exact hM r hr

@[simp] theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → DiskHardySpace.SatisfiesHardyBound p f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (mkOfDifferentiableOn f hf hb : DiskHardyFSpaceBelow a) z = f z := by
  classical change (if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0) = f z; simp [hz]

@[simp] theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a → DiskHardySpace.SatisfiesHardyBound p f)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    (mkOfDifferentiableOn f hf hb : DiskHardyFSpaceBelow a) z = 0 := by
  classical change (if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0) = 0; simp [hz]

/-- Canonical inclusion of `f : DiskHardyFSpaceBelow a` into `DiskHardyFSpace p` for any `0 < p`
with `ENNReal.ofReal p < a`. -/
def toDiskHardy (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) : DiskHardyFSpace p where
  toPolydisc :=
    { toFun := fun z ↦ f (z 0)
      differentiableOn' := f.differentiableOn'.comp
        (differentiable_apply 0).differentiableOn fun z hz ↦
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
      hardyBound' := by
        let g : DiskHardyFSpace p :=
          DiskHardyFSpace.mkOfDifferentiableOn f f.differentiableOn' (f.hardyBound' p Fact.out hpa)
        have hfun : (fun z : Fin 1 → ℂ ↦ f (z 0)) = g.toPolydisc := funext fun z ↦ by
          have hz_eq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
          rw [hz_eq, ← DiskHardyFSpace.apply_eq_toPolydisc]
          by_cases hmem : z 0 ∈ Metric.ball (0 : ℂ) 1
          · exact (DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem _ _ hmem).symm
          · dsimp only
            rw [f.eq_zero_of_notMem hmem,
              DiskHardyFSpace.mkOfDifferentiableOn_apply_of_notMem _ _ hmem]
        rw [hfun]; exact g.toPolydisc.hardyBound
      eq_zero_of_notMem' := fun z hz ↦ f.eq_zero_of_notMem' (z 0) fun hmem ↦
        hz (mem_unitPolydisc_iff.mpr fun i ↦ by fin_cases i; exact mem_ball_zero_iff.mp hmem) }

@[simp] theorem toDiskHardy_apply (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) (z : ℂ) : f.toDiskHardy p hpa z = f z := rfl

/-- Injectivity of `toDiskHardy` into `DiskHardyFSpace p`. -/
theorem toDiskHardy_injective (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    Function.Injective (fun f : DiskHardyFSpaceBelow a ↦ f.toDiskHardy p hpa) :=
  fun _ _ h ↦ ext fun z _ ↦ by simpa only [toDiskHardy_apply] using DFunLike.congr_fun h z

/-- Zero element of `DiskHardyFSpaceBelow a`. -/
instance instZero : Zero (DiskHardyFSpaceBelow a) where
  zero := {
    toFun := 0
    eq_zero_of_notMem' := fun _ _ ↦ rfl
    differentiableOn' := differentiableOn_const 0
    hardyBound' := fun p hp _ ↦ by
      let _ : Fact (0 < p) := ⟨hp⟩
      rw [show (0 : ℂ → ℂ) = ((0 : DiskHardyFSpace p) : ℂ → ℂ) from
        funext fun z ↦ (DiskHardyFSpace.zero_apply z).symm]
      exact (0 : DiskHardyFSpace p).hardyBound }

@[simp] theorem zero_apply (z : ℂ) : (0 : DiskHardyFSpaceBelow a) z = 0 := rfl

/-- Pointwise negation on `DiskHardyFSpaceBelow a`. -/
instance instNeg : Neg (DiskHardyFSpaceBelow a) where
  neg f := {
    toFun := fun z ↦ -f z
    eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz]
    differentiableOn' := f.differentiableOn.neg
    hardyBound' := fun p hp hpa ↦ by
      let _ : Fact (0 < p) := ⟨hp⟩
      rw [show (fun z ↦ -f z) = (-(f.toDiskHardy p hpa) : DiskHardyFSpace p) from
        funext fun z ↦ (DiskHardyFSpace.neg_apply (f.toDiskHardy p hpa) z).symm]
      exact (-(f.toDiskHardy p hpa)).hardyBound }

@[simp] theorem neg_apply (f : DiskHardyFSpaceBelow a) (z : ℂ) : (-f) z = -f z := rfl

/-- Pointwise addition on `DiskHardyFSpaceBelow a`. -/
instance instAdd : Add (DiskHardyFSpaceBelow a) where
  add f g := {
    toFun := fun z ↦ f z + g z
    eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]
    differentiableOn' := f.differentiableOn.add g.differentiableOn
    hardyBound' := fun p hp hpa ↦ by
      let _ : Fact (0 < p) := ⟨hp⟩
      rw [show (fun z ↦ f z + g z) =
          (f.toDiskHardy p hpa + g.toDiskHardy p hpa : DiskHardyFSpace p) from funext fun z ↦
          (DiskHardyFSpace.add_apply (f.toDiskHardy p hpa) (g.toDiskHardy p hpa) z).symm]
      exact (f.toDiskHardy p hpa + g.toDiskHardy p hpa).hardyBound }

@[simp] theorem add_apply (f g : DiskHardyFSpaceBelow a) (z : ℂ) : (f + g) z = f z + g z := rfl

/-- Pointwise subtraction on `DiskHardyFSpaceBelow a`. -/
instance instSub : Sub (DiskHardyFSpaceBelow a) where sub f g := f + -g

@[simp] theorem sub_apply (f g : DiskHardyFSpaceBelow a) (z : ℂ) :
    (f - g) z = f z - g z := (sub_eq_add_neg (f z) (g z)).symm

/-- Pointwise complex scalar multiplication on `DiskHardyFSpaceBelow a`. -/
instance instSMulComplex : SMul ℂ (DiskHardyFSpaceBelow a) where
  smul c f := {
    toFun := fun z ↦ c * f z
    eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz]
    differentiableOn' := f.differentiableOn.const_smul c
    hardyBound' := fun p hp hpa ↦ by
      let _ : Fact (0 < p) := ⟨hp⟩
      rw [show (fun z ↦ c * f z) = (c • f.toDiskHardy p hpa : DiskHardyFSpace p) from
        funext fun z ↦ (DiskHardyFSpace.smul_apply c (f.toDiskHardy p hpa) z).symm]
      exact (c • f.toDiskHardy p hpa).hardyBound }

@[simp] theorem smul_apply (c : ℂ) (f : DiskHardyFSpaceBelow a) (z : ℂ) :
    (c • f) z = c * f z := rfl

/-- Additive commutative group structure on `DiskHardyFSpaceBelow a`. -/
instance instAddCommGroup : AddCommGroup (DiskHardyFSpaceBelow a) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc f g h := ext fun z _ ↦ add_assoc (f z) (g z) (h z)
  zero_add f := ext fun z _ ↦ zero_add (f z)
  add_zero f := ext fun z _ ↦ add_zero (f z)
  neg_add_cancel f := ext fun z _ ↦ neg_add_cancel (f z)
  add_comm f g := ext fun z _ ↦ add_comm (f z) (g z)
  sub_eq_add_neg _ _ := rfl

/-- Complex vector space structure on `DiskHardyFSpaceBelow a`. -/
instance instModuleComplex : Module ℂ (DiskHardyFSpaceBelow a) where
  one_smul f := ext fun z _ ↦ one_mul (f z)
  mul_smul c₁ c₂ f := ext fun z _ ↦ mul_assoc c₁ c₂ (f z)
  smul_zero c := ext fun _ _ ↦ mul_zero c
  smul_add c f g := ext fun z _ ↦ mul_add c (f z) (g z)
  add_smul c₁ c₂ f := ext fun z _ ↦ add_mul c₁ c₂ (f z)
  zero_smul f := ext fun z _ ↦ zero_mul (f z)

/-- Real vector space structure on `DiskHardyFSpaceBelow a` obtained by restricting `Module ℂ`. -/
noncomputable instance instModuleReal : Module ℝ (DiskHardyFSpaceBelow a) :=
  Module.compHom (DiskHardyFSpaceBelow a) (algebraMap ℝ ℂ)

/-- Compatibility of the real and complex scalar actions on `DiskHardyFSpaceBelow a`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskHardyFSpaceBelow a) where
  smul_assoc r c f := ext fun z _ ↦ by
    change ((r : ℂ) * c) * f z = (r : ℂ) * (c * f z); rw [mul_assoc]

@[simp] theorem real_smul_apply (r : ℝ) (f : DiskHardyFSpaceBelow a) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := smul_apply (r : ℂ) f z

@[simp] theorem toDiskHardy_zero (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    (0 : DiskHardyFSpaceBelow a).toDiskHardy p hpa = 0 := DiskHardyFSpace.ext fun _ _ ↦ by simp

/-- Additivity of `toDiskHardy`. -/
theorem toDiskHardy_add (f g : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (f + g).toDiskHardy p hpa = f.toDiskHardy p hpa + g.toDiskHardy p hpa :=
  DiskHardyFSpace.ext fun _ _ ↦ by simp

/-- Negation preservation of `toDiskHardy`. -/
theorem toDiskHardy_neg (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) : (-f).toDiskHardy p hpa = -(f.toDiskHardy p hpa) :=
  DiskHardyFSpace.ext fun _ _ ↦ by simp

/-- Subtraction preservation of `toDiskHardy`. -/
theorem toDiskHardy_sub (f g : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (f - g).toDiskHardy p hpa = f.toDiskHardy p hpa - g.toDiskHardy p hpa :=
  DiskHardyFSpace.ext fun _ _ ↦ by simp

/-- Complex scalar homogeneity of `toDiskHardy`. -/
theorem toDiskHardy_smul (c : ℂ) (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) : (c • f).toDiskHardy p hpa = c • f.toDiskHardy p hpa :=
  DiskHardyFSpace.ext fun _ _ ↦ by simp

end Core

/-! ### Section 2: Levelwise Distance, Cofinal F-Metric, Completeness, and TVS Structure -/

section LevelDist

/-- Levelwise F-metric distance between `f, g : DiskHardyFSpaceBelow a` in `DiskHardyFSpace p`
when `0 < p` and `ENNReal.ofReal p < a` (and `0` otherwise). -/
noncomputable def levelDist (a : ℝ≥0∞) (p : ℝ) (f g : DiskHardyFSpaceBelow a) : ℝ := by
  classical
  exact if hp : 0 < p ∧ ENNReal.ofReal p < a then
    let _ : Fact (0 < p) := ⟨hp.1⟩
    dist (f.toDiskHardy p hp.2) (g.toDiskHardy p hp.2)
  else 0

/-- Definitional expansion of `DiskHardyFSpaceBelow.levelDist`. -/
theorem levelDist_def (a : ℝ≥0∞) (p : ℝ) (f g : DiskHardyFSpaceBelow a) :
    levelDist a p f g = by
      classical
      exact if hp : 0 < p ∧ ENNReal.ofReal p < a then
        let _ : Fact (0 < p) := ⟨hp.1⟩
        dist (f.toDiskHardy p hp.2) (g.toDiskHardy p hp.2)
      else 0 := rfl

variable {a : ℝ≥0∞}

/-- Identification of `levelDist a p f g` with `dist` in `DiskHardyFSpace p` for `0 < p` and
`ENNReal.ofReal p < a`. -/
theorem levelDist_eq {p : ℝ} [Fact (0 < p)] (hpa : ENNReal.ofReal p < a)
    (f g : DiskHardyFSpaceBelow a) :
    levelDist a p f g = dist (f.toDiskHardy p hpa) (g.toDiskHardy p hpa) := by
  classical rw [levelDist_def, dite_eq_left ⟨Fact.out, hpa⟩]

/-- Nonnegativity of `levelDist`. -/
theorem levelDist_nonneg (p : ℝ) (f g : DiskHardyFSpaceBelow a) : 0 ≤ levelDist a p f g := by
  classical rw [levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_nonneg
  · exact le_rfl

/-- Reflexivity of `levelDist`. -/
@[simp] theorem levelDist_self (p : ℝ) (f : DiskHardyFSpaceBelow a) : levelDist a p f f = 0 := by
  classical rw [levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_self _
  · rfl

/-- Symmetry of `levelDist`. -/
theorem levelDist_comm (p : ℝ) (f g : DiskHardyFSpaceBelow a) :
    levelDist a p f g = levelDist a p g f := by
  classical rw [levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_comm _ _
  · rfl

/-- Triangle inequality for `levelDist`. -/
theorem levelDist_triangle (p : ℝ) (f g h : DiskHardyFSpaceBelow a) :
    levelDist a p f h ≤ levelDist a p f g + levelDist a p g h := by
  classical rw [levelDist_def, levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_triangle _ _ _
  · linarith

/-- Translation invariance of `levelDist`. -/
theorem levelDist_add_right (p : ℝ) (f g h : DiskHardyFSpaceBelow a) :
    levelDist a p (f + h) (g + h) = levelDist a p f g := by
  classical rw [levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; simp only [toDiskHardy_add, DiskHardyFSpace.dist_def]
    rw [show (f.toDiskHardy p hp.2 + h.toDiskHardy p hp.2) -
        (g.toDiskHardy p hp.2 + h.toDiskHardy p hp.2) =
        f.toDiskHardy p hp.2 - g.toDiskHardy p hp.2 by abel]
  · rfl

/-- Point separation at any single exponent `0 < p` with `ENNReal.ofReal p < a`. -/
theorem levelDist_eq_zero_iff {p : ℝ} (hp : 0 < p) (hpa : ENNReal.ofReal p < a)
    {f g : DiskHardyFSpaceBelow a} : levelDist a p f g = 0 ↔ f = g := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [levelDist_eq hpa f g, dist_eq_zero]
  exact ⟨fun h ↦ toDiskHardy_injective p hpa h, fun h ↦ by rw [h]⟩

/-- Uniform monotonicity across levels: for `0 < p ≤ q` with `ENNReal.ofReal q < a` and `ε > 0`,
there exists `δ > 0` such that `levelDist a q f g < δ` implies `levelDist a p f g < ε`. -/
theorem levelDist_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hqa : ENNReal.ofReal q < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : DiskHardyFSpaceBelow a, levelDist a q f g < δ → levelDist a p f g < ε := by
  have hq : 0 < q := hp.trans_le hpq
  have hpa : ENNReal.ofReal p < a := (ENNReal.ofReal_le_ofReal hpq).trans_lt hqa
  let _ : Fact (0 < p) := ⟨hp⟩
  let _ : Fact (0 < q) := ⟨hq⟩
  have hnorm : ∀ f g : DiskHardyFSpaceBelow a,
      ‖f.toDiskHardy p hpa - g.toDiskHardy p hpa‖ ≤
        ‖f.toDiskHardy q hqa - g.toDiskHardy q hqa‖ := fun f g ↦ by
    rw [show f.toDiskHardy p hpa - g.toDiskHardy p hpa =
        DiskHardyFSpace.toSmaller p q hpq (f.toDiskHardy q hqa - g.toDiskHardy q hqa) from
      DiskHardyFSpace.ext fun _ _ ↦ by simp]
    exact DiskHardyFSpace.norm_toSmaller_le p q hpq _
  rcases lt_or_ge q 1 with hq1 | hq1
  · have hp1 : p < 1 := hpq.trans_lt hq1
    refine ⟨ε ^ (q / p), Real.rpow_pos_of_pos hε (q / p), fun f g hfg ↦ ?_⟩
    rw [levelDist_eq hqa, DiskHardyFSpace.dist_eq_rpow hq1] at hfg
    rw [levelDist_eq hpa, DiskHardyFSpace.dist_eq_rpow hp1]
    refine (Real.rpow_le_rpow (DiskHardyFSpace.norm_nonneg _) (hnorm f g) hp.le).trans_lt ?_
    have hpow := Real.rpow_lt_rpow
      (Real.rpow_nonneg (DiskHardyFSpace.norm_nonneg (f.toDiskHardy q hqa - g.toDiskHardy q hqa)) q)
      hfg (div_pos hp hq)
    have hexp : (q / p) * (p / q) = 1 := by field_simp [hp.ne', hq.ne']
    rwa [← Real.rpow_mul (DiskHardyFSpace.norm_nonneg _), ← Real.rpow_mul hε.le,
      mul_div_cancel₀ p hq.ne', hexp, Real.rpow_one] at hpow
  · rcases lt_or_ge p 1 with hp1 | hp1
    · refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε (1 / p), fun f g hfg ↦ ?_⟩
      rw [levelDist_eq hqa, DiskHardyFSpace.dist_eq_norm hq1] at hfg
      rw [levelDist_eq hpa, DiskHardyFSpace.dist_eq_rpow hp1]
      refine (Real.rpow_le_rpow (DiskHardyFSpace.norm_nonneg _) (hnorm f g) hp.le).trans_lt ?_
      have hpow := Real.rpow_lt_rpow (DiskHardyFSpace.norm_nonneg _) hfg hp
      rwa [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
    · refine ⟨ε, hε, fun f g hfg ↦ ?_⟩
      rw [levelDist_eq hqa, DiskHardyFSpace.dist_eq_norm hq1] at hfg
      rw [levelDist_eq hpa, DiskHardyFSpace.dist_eq_norm hp1]
      exact (hnorm f g).trans_lt hfg

end LevelDist

section MetricAndTVS

variable {a : ℝ≥0∞} [Fact (0 < a)]

/-- Canonical translation-invariant Fréchet--Urysohn metric on `DiskHardyFSpaceBelow a` built via
`Metric.countableSumMetricSpace` along `Complex.cofinalHardyExp a`. -/
noncomputable instance instMetricSpace : MetricSpace (DiskHardyFSpaceBelow a) :=
  Metric.countableSumMetricSpace (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
    (fun _ ↦ levelDist_triangle _) (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))

/-- Definitional expansion of `dist` on `DiskHardyFSpaceBelow a`. -/
theorem dist_def (f g : DiskHardyFSpaceBelow a) :
    dist f g = Metric.countableSumDist (fun n ↦ levelDist a (cofinalHardyExp a n)) f g := rfl

/-- Filter convergence in `DiskHardyFSpaceBelow a` is equivalent to convergence in
`DiskHardyFSpace p` for every `0 < p` with `ENNReal.ofReal p < a`. -/
theorem tendsto_iff_forall_tendsto_toDiskHardy {ι : Type*} {l : Filter ι}
    {F : ι → DiskHardyFSpaceBelow a} {f : DiskHardyFSpaceBelow a} :
    Tendsto F l (𝓝 f) ↔ ∀ (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a),
      Tendsto (fun i ↦ (F i).toDiskHardy p hpa) l (𝓝 (f.toDiskHardy p hpa)) := by
  rw [Metric.tendsto_countableSumMetric_iff (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
    (fun _ ↦ levelDist_triangle _) (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))]
  refine ⟨fun h p _ hpa ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨n, hpn⟩ := exists_le_cofinalHardyExp hpa
    rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := levelDist_mono (Fact.out : 0 < p) hpn (ofReal_cofinalHardyExp_lt n) hε
    filter_upwards [(Metric.tendsto_nhds.mp (h n)) δ hδ] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (levelDist_nonneg _ _ _)] at hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← levelDist_eq hpa]
    exact hstep (F i) f hi
  · let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    exact (tendsto_iff_dist_tendsto_zero.mp
      (h (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n))).congr fun i ↦
      (levelDist_eq (ofReal_cofinalHardyExp_lt n) (F i) f).symm

/-- Any strictly increasing cofinal sequence `q : ℕ → ℝ` in `(0, a)` induces the exact same
`UniformSpace` structure on `DiskHardyFSpaceBelow a` via `Metric.countableSumMetricSpace`. -/
theorem uniformSpace_eq_of_strictMono {q : ℕ → ℝ} (hq_mono : StrictMono q) (hq0 : 0 < q 0)
    (hq_lt : ∀ n : ℕ, ENNReal.ofReal (q n) < a)
    (hq_cof : ∀ p : ℝ, ENNReal.ofReal p < a → ∃ n : ℕ, p ≤ q n) :
    (Metric.countableSumMetricSpace (fun n ↦ levelDist a (q n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
      (fun _ ↦ levelDist_triangle _)
      (fun _ _ h ↦ (levelDist_eq_zero_iff hq0 (hq_lt 0)).mp (h 0))).toUniformSpace =
    instMetricSpace.toUniformSpace :=
  Metric.countableSumMetricSpace_uniformSpace_eq_of_cofinal
    (fun (r : {p : ℝ // 0 < p ∧ ENNReal.ofReal p < a}) ↦ levelDist a r.val)
    (fun r ↦ levelDist_nonneg r.val) (fun r ↦ levelDist_self r.val)
    (fun r ↦ levelDist_comm r.val) (fun r ↦ levelDist_triangle r.val)
    (fun {r s} hrs _ hε ↦ levelDist_mono r.property.1 hrs s.property.2 hε)
    (p := fun n ↦ ⟨q n, hq0.trans_le (hq_mono.monotone (Nat.zero_le n)), hq_lt n⟩)
    (q := fun n ↦ ⟨cofinalHardyExp a n, cofinalHardyExp_pos n, ofReal_cofinalHardyExp_lt n⟩)
    (fun r ↦ hq_cof r.val r.property.2) (fun r ↦ exists_le_cofinalHardyExp r.property.2)
    (fun _ _ h ↦ (levelDist_eq_zero_iff hq0 (hq_lt 0)).mp (h 0))
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))

/-- Any strictly increasing cofinal sequence `q : ℕ → ℝ` in `(0, a)` induces the exact same
`TopologicalSpace` structure on `DiskHardyFSpaceBelow a` via `Metric.countableSumMetricSpace`. -/
theorem topologicalSpace_eq_of_strictMono {q : ℕ → ℝ} (hq_mono : StrictMono q) (hq0 : 0 < q 0)
    (hq_lt : ∀ n : ℕ, ENNReal.ofReal (q n) < a)
    (hq_cof : ∀ p : ℝ, ENNReal.ofReal p < a → ∃ n : ℕ, p ≤ q n) :
    (Metric.countableSumMetricSpace (fun n ↦ levelDist a (q n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
      (fun _ ↦ levelDist_triangle _) (fun _ _ h ↦ (levelDist_eq_zero_iff hq0
        (hq_lt 0)).mp (h 0))).toUniformSpace.toTopologicalSpace =
    instMetricSpace.toUniformSpace.toTopologicalSpace :=
  congrArg (fun u : UniformSpace (DiskHardyFSpaceBelow a) ↦ u.toTopologicalSpace)
    (uniformSpace_eq_of_strictMono hq_mono hq0 hq_lt hq_cof)

/-- `DiskHardyFSpaceBelow a` is a complete metric space for every `0 < a ≤ ∞`. -/
instance instCompleteSpace : CompleteSpace (DiskHardyFSpaceBelow a) := by
  refine Metric.completeSpace_countableSumMetric (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
    (fun _ ↦ levelDist_triangle _) (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0)) fun u hu ↦ ?_
  have hlim : ∀ n : ℕ, ∃ v : DiskHardyFSpace (cofinalHardyExp a n),
      let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
      Tendsto (fun i ↦ (u i).toDiskHardy (cofinalHardyExp a n)
        (ofReal_cofinalHardyExp_lt n)) atTop (𝓝 v) := fun n ↦ by
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hu n ε hε
    exact ⟨N, fun i hi j hj ↦ (levelDist_eq (ofReal_cofinalHardyExp_lt n) (u i) (u j)).symm.trans_lt
      (hN i hi j hj)⟩
  choose v hv using hlim
  have hv_eq_on : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, v n z = v 0 z := fun n z hz ↦ by
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
    exact tendsto_nhds_unique
      ((DiskHardyFSpace.tendstoLocallyUniformlyOn_of_tendsto (hv n)).tendsto_at hz)
      ((DiskHardyFSpace.tendstoLocallyUniformlyOn_of_tendsto (hv 0)).tendsto_at hz)
  have hv_eq : ∀ n : ℕ, ∀ z : ℂ, v n z = v 0 z := fun n z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact hv_eq_on n z hz
    · rw [(v n).eq_zero_of_notMem hz, (v 0).eq_zero_of_notMem hz]
  let v_lim : DiskHardyFSpaceBelow a := {
    toFun := v 0
    eq_zero_of_notMem' := fun _ hz ↦ (v 0).eq_zero_of_notMem hz
    differentiableOn' := (v 0).differentiableOn
    hardyBound' := fun p hp hpa ↦ by
      obtain ⟨n, hpn⟩ := exists_le_cofinalHardyExp hpa
      let _ : Fact (0 < p) := ⟨hp⟩
      let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
      let w : DiskHardyFSpace p := DiskHardyFSpace.toSmaller p (cofinalHardyExp a n) hpn (v n)
      rw [show ((v 0 : DiskHardyFSpace (cofinalHardyExp a 0)) : ℂ → ℂ) = w from
        funext fun z ↦ by rw [DiskHardyFSpace.toSmaller_apply, hv_eq n z]]
      exact w.hardyBound }
  refine ⟨v_lim, fun n ↦ ?_⟩
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hvn_eq : v_lim.toDiskHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n) = v n :=
    DiskHardyFSpace.ext fun z hz ↦ (hv_eq_on n z hz).symm
  exact (tendsto_iff_dist_tendsto_zero.mp (hv n)).congr fun i ↦ by
    rw [levelDist_eq (ofReal_cofinalHardyExp_lt n) (u i) v_lim, hvn_eq]

/-- Addition on `DiskHardyFSpaceBelow a` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (DiskHardyFSpaceBelow a) :=
  Metric.continuousAdd_countableSumMetric (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
    (fun _ ↦ levelDist_triangle _) (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0)) (fun _ ↦ levelDist_add_right _)

/-- `DiskHardyFSpaceBelow a` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (DiskHardyFSpaceBelow a) :=
  Metric.isTopologicalAddGroup_countableSumMetric (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
    (fun _ ↦ levelDist_triangle _) (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0)) (fun _ ↦ levelDist_add_right _)

private lemma levelDist_smul_zero_nhds (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ k : ℕ, ∃ δ > 0, ∀ (c : ℂ) (x : DiskHardyFSpaceBelow a),
      ‖c‖ < r → levelDist a (cofinalHardyExp a k) x 0 < δ →
        levelDist a (cofinalHardyExp a n) (c • x) 0 < ε := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : ContinuousAt
      (fun q : ℂ × DiskHardyFSpace (cofinalHardyExp a n) ↦ q.1 • q.2) (0, 0) :=
    continuous_smul.continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds] at hcont
  have hmem := hcont ε hε; rw [nhds_prod_eq] at hmem
  obtain ⟨s, hs, t, ht, hstep⟩ := Filter.eventually_prod_iff.mp hmem
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hs : {c : ℂ | s c} ∈ 𝓝 (0 : ℂ))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (ht : {y : DiskHardyFSpace (cofinalHardyExp a n) | t y} ∈
      𝓝 (0 : DiskHardyFSpace (cofinalHardyExp a n)))
  refine ⟨r, hr, n, δ, hδ, fun c x hc hx ↦ ?_⟩
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toDiskHardy_smul, toDiskHardy_zero]
  have hc_mem : s c := hrsub (by simpa only [Metric.mem_ball, dist_zero_right] using hc)
  have hx_mem : t (x.toDiskHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) :=
    hδsub (by rw [Metric.mem_ball]; simpa only [levelDist_eq (ofReal_cofinalHardyExp_lt n),
      toDiskHardy_zero] using hx)
  simpa only [zero_smul] using hstep hc_mem hx_mem

private lemma levelDist_smul_left (n : ℕ) (x : DiskHardyFSpaceBelow a) :
    Tendsto (fun c : ℂ ↦ levelDist a (cofinalHardyExp a n) (c • x) 0) (𝓝 0) (𝓝 0) := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : Continuous
      (fun c : ℂ ↦ c • x.toDiskHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto
      (fun c : ℂ ↦ c • x.toDiskHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n))
      (𝓝 0) (𝓝 0) := by simpa only [zero_smul] using hcont.tendsto (0 : ℂ)
  refine (tendsto_iff_dist_tendsto_zero.mp ht).congr fun c ↦ ?_
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toDiskHardy_smul, toDiskHardy_zero]

private lemma levelDist_smul_right (c : ℂ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ δ > 0, ∀ x : DiskHardyFSpaceBelow a,
      levelDist a (cofinalHardyExp a k) x 0 < δ →
        levelDist a (cofinalHardyExp a n) (c • x) 0 < ε := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : ContinuousAt (fun y : DiskHardyFSpace (cofinalHardyExp a n) ↦ c • y) 0 :=
    (continuous_smul.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨δ, hδ, hstep⟩ := hcont ε hε
  refine ⟨n, δ, hδ, fun x hx ↦ ?_⟩
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toDiskHardy_smul, toDiskHardy_zero]
  simpa only [smul_zero] using hstep (by
    simpa only [levelDist_eq (ofReal_cofinalHardyExp_lt n), toDiskHardy_zero] using hx)

/-- Complex scalar multiplication on `DiskHardyFSpaceBelow a` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (DiskHardyFSpaceBelow a) :=
  Metric.continuousSMul_countableSumMetric (fun n ↦ levelDist a (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _) (fun _ ↦ levelDist_comm _)
    (fun _ ↦ levelDist_triangle _) (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0)) (fun _ ↦ levelDist_add_right _)
    (fun n _ hε ↦ levelDist_smul_zero_nhds n hε) (fun n x ↦ levelDist_smul_left n x)
    (fun c n _ hε ↦ levelDist_smul_right c n hε)

/-- Real scalar multiplication on `DiskHardyFSpaceBelow a` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (DiskHardyFSpaceBelow a) where
  continuous_smul := by
    rw [show (fun q : ℝ × DiskHardyFSpaceBelow a ↦ q.1 • q.2) = fun q ↦ (q.1 : ℂ) • q.2 from
      funext fun _ ↦ rfl]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `DiskHardyFSpaceBelow a` is a Hausdorff topological space. -/
instance instT2Space : T2Space (DiskHardyFSpaceBelow a) := inferInstance

/-- Convergence in `DiskHardyFSpaceBelow a` implies locally uniform convergence on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → DiskHardyFSpaceBelow a} {f : DiskHardyFSpaceBelow a} (hF : Tendsto F l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  exact DiskHardyFSpace.tendstoLocallyUniformlyOn_of_tendsto
    ((tendsto_iff_forall_tendsto_toDiskHardy.mp hF)
      (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))

/-- Convergence in `DiskHardyFSpaceBelow a` implies locally uniform convergence of all iterated
derivatives `iteratedDeriv n (F i)` to `iteratedDeriv n f` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_iteratedDeriv_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → DiskHardyFSpaceBelow a} {f : DiskHardyFSpaceBelow a}
    (hF : Tendsto F l (𝓝 f)) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i z ↦ iteratedDeriv n (F i) z) (iteratedDeriv n f) l
      (Metric.ball (0 : ℂ) 1) := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  exact DiskHardyFSpace.tendsto_iteratedDeriv_of_tendsto
    ((tendsto_iff_forall_tendsto_toDiskHardy.mp hF)
      (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) n

end MetricAndTVS

/-- `DiskHardyFSpaceBelow a` is a Baire space for every `0 < a ≤ ∞`. -/
theorem baireSpace (a : ℝ≥0∞) [Fact (0 < a)] : BaireSpace (DiskHardyFSpaceBelow a) := inferInstance

/-! ### Section 3: Embeddings, Monomials, Functionals, Dilations, and Polynomial Density -/

section EmbeddingsAndOperators

private lemma of_le_ofReal_lt {a : ℝ≥0∞} {p q : ℝ} (hp : 0 < p) (hap : a ≤ ENNReal.ofReal p)
    (hqa : ENNReal.ofReal q < a) : q ≤ p :=
  ((ENNReal.ofReal_lt_ofReal_iff hp).mp (lt_of_lt_of_le hqa hap)).le

private lemma coe_hInftyCoord_pow_apply (n : ℕ) (z : Metric.ball (0 : ℂ) 1) :
    (hInftyCoord ^ n).val z = z.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ((hInftyCoord ^ n).val z) * (hInftyCoord.val z) = z.val ^ (n + 1)
    rw [ih, coe_hInftyCoord_apply, pow_succ]

private lemma mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1

private lemma tendsto_one_sub_inv_add_two :
    (∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ∈ Set.Ico (0 : ℝ) 1) ∧
    Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  have hmem : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by linarith [div_lt_self zero_lt_one hgt1],
      by linarith [div_pos zero_lt_one (zero_lt_one.trans hgt1)]⟩
  refine ⟨fun k ↦ ⟨(hmem k).1.le, (hmem k).2⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hmem k).2⟩⟩
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

section ImplicitThreshold

variable {a : ℝ≥0∞} [Fact (0 < a)]

/-- Continuous `ℂ`-linear inclusion `DiskHardyFSpaceBelow a →L[ℂ] DiskHardyFSpace p` for every
`0 < p` with `ENNReal.ofReal p < a`. -/
noncomputable def toDiskHardyCLM (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    DiskHardyFSpaceBelow a →L[ℂ] DiskHardyFSpace p :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ f.toDiskHardy p hpa
      map_add' := fun f g ↦ toDiskHardy_add f g p hpa
      map_smul' := fun c f ↦ toDiskHardy_smul c f p hpa }
    (continuous_iff_continuousAt.mpr fun _ ↦
      (tendsto_iff_forall_tendsto_toDiskHardy.mp tendsto_id) p hpa)

@[simp] theorem toDiskHardyCLM_apply (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a)
    (f : DiskHardyFSpaceBelow a) : toDiskHardyCLM p hpa f = f.toDiskHardy p hpa := rfl

/-- Continuous `ℂ`-linear inclusion `DiskHardyFSpace p →L[ℂ] DiskHardyFSpaceBelow a` whenever
`0 < p` and `a ≤ ENNReal.ofReal p`. -/
noncomputable def ofDiskHardy {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p) :
    DiskHardyFSpace p →L[ℂ] DiskHardyFSpaceBelow a :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ {
        toFun := f
        eq_zero_of_notMem' := fun _ hz ↦ f.eq_zero_of_notMem hz
        differentiableOn' := f.differentiableOn
        hardyBound' := fun q hq hqa ↦ by
          have hqp : q ≤ p := of_le_ofReal_lt Fact.out hap hqa
          let _ : Fact (0 < q) := ⟨hq⟩
          let w : DiskHardyFSpace q := DiskHardyFSpace.toSmaller q p hqp f
          rw [show (f : ℂ → ℂ) = w from funext fun z ↦
            (DiskHardyFSpace.toSmaller_apply q p hqp f z).symm]
          exact w.hardyBound }
      map_add' := fun f g ↦ ext fun z _ ↦ DiskHardyFSpace.add_apply f g z
      map_smul' := fun c f ↦ ext fun z _ ↦ DiskHardyFSpace.smul_apply c f z }
    (by
      refine continuous_iff_continuousAt.mpr fun f₀ ↦
        tendsto_iff_forall_tendsto_toDiskHardy.mpr fun q _ hqa ↦ ?_
      have hqp : q ≤ p := of_le_ofReal_lt Fact.out hap hqa
      have hsub : ∀ (f : DiskHardyFSpace p) (h1) (h2) (h3),
          (DiskHardyFSpaceBelow.mk (a := a) f h1 h2 h3).toDiskHardy q hqa =
            DiskHardyFSpace.toSmaller q p hqp f := fun _ _ _ _ ↦ DiskHardyFSpace.ext fun _ _ ↦ by
        simp only [toDiskHardy_apply, DiskHardyFSpace.toSmaller_apply]; rfl
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, hsub] using
        (DiskHardyFSpace.toSmaller q p hqp).continuous.tendsto f₀)

@[simp] theorem ofDiskHardy_apply {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p)
    (f : DiskHardyFSpace p) (z : ℂ) : ofDiskHardy hap f z = f z := rfl

@[simp] theorem toDiskHardy_ofDiskHardy {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p)
    (f : DiskHardyFSpace p) (q : ℝ) [Fact (0 < q)] (hqa : ENNReal.ofReal q < a) :
    (ofDiskHardy hap f).toDiskHardy q hqa = DiskHardyFSpace.toSmaller q p
      (((ENNReal.ofReal_lt_ofReal_iff Fact.out).mp (lt_of_lt_of_le hqa hap)).le) f :=
  DiskHardyFSpace.ext fun _ _ ↦ by simp

/-- Vanishing of `ofDiskHardy hap f` outside `Metric.ball (0 : ℂ) 1`. -/
theorem ofDiskHardy_apply_of_notMem {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p)
    (f : DiskHardyFSpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofDiskHardy hap f z = 0 := f.eq_zero_of_notMem hz

end ImplicitThreshold

/-- Continuous `ℂ`-linear inclusion
`HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] DiskHardyFSpaceBelow a` for every `0 < a ≤ ∞`. -/
noncomputable def ofHInfty (a : ℝ≥0∞) [Fact (0 < a)] :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] DiskHardyFSpaceBelow a :=
  ContinuousLinearMap.mk
    { toFun := fun F ↦ {
        toFun := bcfZeroExtend F.val
        eq_zero_of_notMem' := fun _ hz ↦ bcfZeroExtend_of_notMem F.val hz
        differentiableOn' := (isBoundedHolomorphicOn_bcfZeroExtend F).1
        hardyBound' := fun p hp _ ↦ by
          let _ : Fact (0 < p) := ⟨hp⟩
          exact DiskHardyFSpace.satisfiesHardyBound_bcfZeroExtend p F }
      map_add' := fun F G ↦ ext fun z hz ↦ by
        simp only [add_apply]
        change bcfZeroExtend (F + G).val z = bcfZeroExtend F.val z + bcfZeroExtend G.val z
        rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; rfl
      map_smul' := fun c F ↦ ext fun z hz ↦ by
        simp only [RingHom.id_apply, smul_apply]
        change bcfZeroExtend (c • F).val z = c * bcfZeroExtend F.val z
        rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; rfl }
    (by
      refine continuous_iff_continuousAt.mpr fun F₀ ↦
        tendsto_iff_forall_tendsto_toDiskHardy.mpr fun p _ hpa ↦ ?_
      have hsub : ∀ (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (h1) (h2) (h3),
          (DiskHardyFSpaceBelow.mk (a := a) (bcfZeroExtend F.val) h1 h2 h3).toDiskHardy p hpa =
            DiskHardyFSpace.ofHInfty p F := fun F _ _ _ ↦ DiskHardyFSpace.ext fun z hz ↦ by
        rw [toDiskHardy_apply, DiskHardyFSpace.ofHInfty_apply_of_mem p F hz]
        exact bcfZeroExtend_of_mem F.val hz
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, hsub] using
        (DiskHardyFSpace.ofHInfty p).continuous.tendsto F₀)

/-- Unconditional evaluation of `ofHInfty a F` on `ℂ` as `bcfZeroExtend F.1`. -/
theorem ofHInfty_apply (a : ℝ≥0∞) [Fact (0 < a)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    ofHInfty a F z = bcfZeroExtend F.val z := rfl

@[simp] theorem ofHInfty_apply_of_mem (a : ℝ≥0∞) [Fact (0 < a)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHInfty a F z = F.val ⟨z, hz⟩ := bcfZeroExtend_of_mem F.val hz

@[simp] theorem ofHInfty_apply_of_notMem (a : ℝ≥0∞) [Fact (0 < a)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofHInfty a F z = 0 := bcfZeroExtend_of_notMem F.val hz

@[simp] theorem toDiskHardy_ofHInfty (a : ℝ≥0∞) [Fact (0 < a)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (ofHInfty a F).toDiskHardy p hpa = DiskHardyFSpace.ofHInfty p F :=
  DiskHardyFSpace.ext fun _ hz ↦ by simp [hz]

/-- Continuous `ℝ`-linear real-part map from `DiskHardyFSpaceBelow a` into
`HarmonicHardySpaceBelow a` (`0 < a ≤ ∞`), induced levelwise by
`HarmonicHardySpace.realPartOfDiskHardy`. -/
noncomputable def realPartToHarmonic (a : ℝ≥0∞) [Fact (0 < a)] :
    DiskHardyFSpaceBelow a →L[ℝ] HarmonicHardySpaceBelow a :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ {
        toFun := fun z ↦ (f z).re
        eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz]
        harmonicOnNhd' := by
          let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
          let u₀ := HarmonicHardySpace.realPartOfDiskHardy (cofinalHardyExp a 0)
            (f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))
          rw [show (fun z ↦ (f z).re) = u₀ from funext fun z ↦
            (HarmonicHardySpace.realPartOfDiskHardy_apply (cofinalHardyExp a 0)
              (f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) z).symm]
          exact u₀.harmonicOnNhd
        hardyBound' := fun p hp hpa ↦ by
          let _ : Fact (0 < p) := ⟨hp⟩
          let u := HarmonicHardySpace.realPartOfDiskHardy p (f.toDiskHardy p hpa)
          rw [show (fun z ↦ (f z).re) = u from funext fun z ↦
            (HarmonicHardySpace.realPartOfDiskHardy_apply p (f.toDiskHardy p hpa) z).symm]
          exact u.hardyBound }
      map_add' := fun f g ↦ HarmonicHardySpaceBelow.ext fun z _ ↦ Complex.add_re (f z) (g z)
      map_smul' := fun c f ↦ HarmonicHardySpaceBelow.ext fun z _ ↦ by
        change ((c • f) z).re = c * (f z).re; simp [real_smul_apply] }
    (by
      refine continuous_iff_continuousAt.mpr fun f₀ ↦
        HarmonicHardySpaceBelow.tendsto_iff_forall_tendsto_toHarmonicHardy.mpr fun p _ hpa ↦ ?_
      have hsub : ∀ (f : DiskHardyFSpaceBelow a) (h1) (h2) (h3),
          (HarmonicHardySpaceBelow.mk (a := a) (fun z ↦ (f z).re) h1 h2 h3).toHarmonicHardy
              p hpa = HarmonicHardySpace.realPartOfDiskHardy p (toDiskHardyCLM p hpa f) :=
        fun _ _ _ _ ↦ HarmonicHardySpace.ext fun _ hz ↦ by
          simp only [HarmonicHardySpaceBelow.toHarmonicHardy_apply,
            HarmonicHardySpace.realPartOfDiskHardy_apply_of_mem _ _ hz, toDiskHardyCLM_apply,
            toDiskHardy_apply]; rfl
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def, hsub] using
        ((HarmonicHardySpace.realPartOfDiskHardy p).continuous.comp
          (toDiskHardyCLM p hpa).continuous).tendsto f₀)

@[simp] theorem realPartToHarmonic_apply (a : ℝ≥0∞) [Fact (0 < a)]
    (f : DiskHardyFSpaceBelow a) (z : ℂ) : realPartToHarmonic a f z = (f z).re := rfl

@[simp] theorem toHarmonicHardy_realPartToHarmonic (a : ℝ≥0∞) [Fact (0 < a)]
    (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    (realPartToHarmonic a f).toHarmonicHardy p hpa =
      HarmonicHardySpace.realPartOfDiskHardy p (f.toDiskHardy p hpa) :=
  HarmonicHardySpace.ext fun _ hz ↦ by simp [hz]

/-- The canonical analytic monomial `z ↦ z ^ n` on `Metric.ball (0 : ℂ) 1` (extended by `0`
outside the disc) in `DiskHardyFSpaceBelow a`. -/
noncomputable def monomial (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ) : DiskHardyFSpaceBelow a :=
  ofHInfty a (hInftyCoord ^ n)

private lemma monomial_def (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ) :
    monomial a n = ofHInfty a (hInftyCoord ^ n) := rfl

@[simp] theorem monomial_apply_of_mem (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial a n z = z ^ n := by
  rw [monomial_def, ofHInfty_apply_of_mem a _ hz, coe_hInftyCoord_pow_apply]

@[simp] theorem monomial_apply_of_notMem (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial a n z = 0 := (monomial a n).eq_zero_of_notMem hz

@[simp] theorem toDiskHardy_monomial (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (monomial a n).toDiskHardy p hpa = DiskHardyFSpace.monomial p n :=
  DiskHardyFSpace.ext fun _ hz ↦ by simp [hz]

/-- `DiskHardyFSpaceBelow a` is nontrivial for every `0 < a ≤ ∞` (`monomial a 0 ≠ 0`). -/
instance nontrivial (a : ℝ≥0∞) [Fact (0 < a)] : Nontrivial (DiskHardyFSpaceBelow a) :=
  ⟨⟨monomial a 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : DiskHardyFSpaceBelow a ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- Canonical `ℂ`-linear map evaluating complex polynomials in `DiskHardyFSpaceBelow a`,
obtained by composing `ofHInfty a` with `polynomialToHInfty`. -/
noncomputable def polynomialToDiskHardyBelow (a : ℝ≥0∞) [Fact (0 < a)] :
    Polynomial ℂ →ₗ[ℂ] DiskHardyFSpaceBelow a :=
  (ofHInfty a).toLinearMap.comp polynomialToHInfty.toLinearMap

private lemma polynomialToDiskHardyBelow_def (a : ℝ≥0∞) [Fact (0 < a)] :
    polynomialToDiskHardyBelow a =
      (ofHInfty a).toLinearMap.comp polynomialToHInfty.toLinearMap := rfl

@[simp] theorem polynomialToDiskHardyBelow_apply_of_mem (a : ℝ≥0∞) [Fact (0 < a)] (P : Polynomial ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : polynomialToDiskHardyBelow a P z = P.eval z := by
  rw [polynomialToDiskHardyBelow_def, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    AlgHom.toLinearMap_apply, ofHInfty_apply_of_mem a _ hz, coe_polynomialToHInfty_apply]

@[simp] theorem polynomialToDiskHardyBelow_apply_of_notMem (a : ℝ≥0∞) [Fact (0 < a)]
    (P : Polynomial ℂ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    polynomialToDiskHardyBelow a P z = 0 := (polynomialToDiskHardyBelow a P).eq_zero_of_notMem hz

private lemma polynomialToDiskHardyBelow_monomial (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ) (c : ℂ) :
    polynomialToDiskHardyBelow a (Polynomial.monomial n c) = c • monomial a n := by
  ext z hz
  rw [polynomialToDiskHardyBelow_apply_of_mem a _ hz, Polynomial.eval_monomial, smul_apply,
    monomial_apply_of_mem a n hz]

/-- The range of `polynomialToDiskHardyBelow a` coincides with the `ℂ`-linear span of the analytic
monomials `Set.range (monomial a)`. -/
theorem range_polynomialToDiskHardyBelow_eq_span_monomial (a : ℝ≥0∞) [Fact (0 < a)] :
    Set.range (polynomialToDiskHardyBelow a) =
      (Submodule.span ℂ (Set.range (monomial a)) : Set (DiskHardyFSpaceBelow a)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P, rfl⟩
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | monomial n c =>
      rw [polynomialToDiskHardyBelow_monomial]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩)
  · change (Submodule.span ℂ (Set.range (monomial a)) : Set (DiskHardyFSpaceBelow a)) ≤
        ((polynomialToDiskHardyBelow a).range : Set (DiskHardyFSpaceBelow a))
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨Polynomial.monomial n 1, by rw [polynomialToDiskHardyBelow_monomial, one_smul]⟩

/-- Continuous complex-linear point evaluation at `z ∈ Metric.ball (0 : ℂ) 1` on
`DiskHardyFSpaceBelow a`. -/
noncomputable def evalCLM (a : ℝ≥0∞) [Fact (0 < a)] (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : DiskHardyFSpaceBelow a →L[ℂ] ℂ :=
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  (DiskHardyFSpace.evalCLM (cofinalHardyExp a 0) z hz).comp
    (toDiskHardyCLM (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))

@[simp] theorem evalCLM_apply (a : ℝ≥0∞) [Fact (0 < a)] (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardyFSpaceBelow a) : evalCLM a z hz f = f z := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  exact DiskHardyFSpace.evalCLM_apply (cofinalHardyExp a 0) z hz
    (f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))

/-- Continuous complex-linear `n`-th Taylor coefficient functional at `0` on
`DiskHardyFSpaceBelow a`, defined via `DiskHardyFSpace.taylorCoeffCLM` at `cofinalHardyExp a 0`. -/
noncomputable def taylorCoeffCLM (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ) :
    DiskHardyFSpaceBelow a →L[ℂ] ℂ :=
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  (DiskHardyFSpace.taylorCoeffCLM (cofinalHardyExp a 0) n).comp
    (toDiskHardyCLM (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))

/-- Formula for `taylorCoeffCLM a n f` as `(n!)⁻¹ * iteratedDeriv n f 0`. -/
theorem taylorCoeffCLM_eq_iteratedDeriv (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ)
    (f : DiskHardyFSpaceBelow a) :
    taylorCoeffCLM a n f = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  exact DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv (cofinalHardyExp a 0) n
    (f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))

private lemma taylorCoeffCLM_toDiskHardy (a : ℝ≥0∞) [Fact (0 < a)] (n : ℕ)
    (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    DiskHardyFSpace.taylorCoeffCLM p n (f.toDiskHardy p hpa) = taylorCoeffCLM a n f := by
  rw [DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv, taylorCoeffCLM_eq_iteratedDeriv]; rfl

/-- The `n`-th Taylor coefficient of `monomial a m` is `1` if `n = m` and `0` otherwise. -/
theorem taylorCoeffCLM_monomial (a : ℝ≥0∞) [Fact (0 < a)] (n m : ℕ) :
    taylorCoeffCLM a n (monomial a m) = if n = m then 1 else 0 := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  rw [← taylorCoeffCLM_toDiskHardy a n (monomial a m) (cofinalHardyExp a 0)
    (ofReal_cofinalHardyExp_lt 0), toDiskHardy_monomial, DiskHardyFSpace.taylorCoeffCLM_monomial]

/-- Radial dilation `f_r(z) = f(r z)` as a continuous `ℂ`-linear endomorphism of
`DiskHardyFSpaceBelow a` for `0 ≤ r < 1`. -/
noncomputable def radDil (a : ℝ≥0∞) [Fact (0 < a)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardyFSpaceBelow a →L[ℂ] DiskHardyFSpaceBelow a :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ mkOfDifferentiableOn (fun z ↦ f ((r : ℂ) * z))
        (by
          exact f.differentiableOn.comp
            ((differentiable_const (r : ℂ)).mul differentiable_id).differentiableOn
            fun _ hz ↦ mul_mem_ball hr0 hr1 hz)
        fun p hp hpa ↦ by
          let _ : Fact (0 < p) := ⟨hp⟩
          let g := DiskHardyFSpace.radDil p r hr0 hr1 (f.toDiskHardy p hpa)
          rcases (DiskHardySpace.satisfiesHardyBound_iff p g).mp g.hardyBound with ⟨M, hM⟩
          refine (DiskHardySpace.satisfiesHardyBound_iff p _).mpr ⟨M, fun ρ hρ ↦ ?_⟩
          have hcongr : DiskHardySpace.radialMean p (fun z ↦ f ((r : ℂ) * z)) ρ =
              DiskHardySpace.radialMean p g ρ :=
            MeasureTheory.integral_congr_ae <| Eventually.of_forall fun θ ↦ by
              dsimp only
              rw [DiskHardyFSpace.radDil_apply_of_mem r hr0 hr1 _ (radialPoint_mem_ball hρ θ),
                toDiskHardy_apply]
          rw [hcongr]; exact hM ρ hρ
      map_add' := fun f g ↦ ext fun z hz ↦ by
        simp only [add_apply, mkOfDifferentiableOn_apply_of_mem _ _ hz]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        simp only [RingHom.id_apply, smul_apply, mkOfDifferentiableOn_apply_of_mem _ _ hz] }
    (by
      refine continuous_iff_continuousAt.mpr fun f₀ ↦
        tendsto_iff_forall_tendsto_toDiskHardy.mpr fun p _ hpa ↦ ?_
      have hsub : ∀ (f : DiskHardyFSpaceBelow a) (h1) (h2),
          (mkOfDifferentiableOn (a := a) (fun z ↦ f ((r : ℂ) * z)) h1 h2).toDiskHardy p hpa =
            DiskHardyFSpace.radDil p r hr0 hr1 (toDiskHardyCLM p hpa f) :=
        fun f h1 h2 ↦ DiskHardyFSpace.ext fun z hz ↦ by
          rw [toDiskHardy_apply, mkOfDifferentiableOn_apply_of_mem h1 h2 hz,
            DiskHardyFSpace.radDil_apply_of_mem r hr0 hr1 _ hz, toDiskHardyCLM_apply,
            toDiskHardy_apply]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def, hsub] using
        ((DiskHardyFSpace.radDil p r hr0 hr1).continuous.comp
          (toDiskHardyCLM p hpa).continuous).tendsto f₀)

section TaylorAndDilations

variable {a : ℝ≥0∞} [Fact (0 < a)]

/-- Power-series expansion of `f : DiskHardyFSpaceBelow a` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskHardyFSpaceBelow a) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM a n f * z ^ n) (f z) := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  simpa only [taylorCoeffCLM_toDiskHardy a _ f (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0),
    toDiskHardy_apply] using DiskHardyFSpace.hasSum_taylorCoeffCLM_mul_pow
      (f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) hz

/-- The `k`-th Taylor coefficient of `iteratedDeriv n f` at `0` equals
`(k + n).descFactorial n * taylorCoeffCLM a (k + n) f`. -/
theorem iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM (f : DiskHardyFSpaceBelow a) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM a (k + n) f := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  have hcoe : (⇑(f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) : ℂ → ℂ) = ⇑f :=
    funext fun z ↦ toDiskHardy_apply f _ _ z
  simpa only [hcoe, taylorCoeffCLM_toDiskHardy a _ f (cofinalHardyExp a 0)
    (ofReal_cofinalHardyExp_lt 0)] using
    DiskHardyFSpace.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM
      (f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) k n

/-- Product form of the Taylor-coefficient shift for `iteratedDeriv n f`:
`((k!)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 = (∏ j < n, (k + 1 + j)) * a_{k + n}(f)`. -/
theorem iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM (f : DiskHardyFSpaceBelow a)
    (k n : ℕ) : ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 =
      (∏ j ∈ Finset.range n, ((k + 1 + j : ℕ) : ℂ)) * taylorCoeffCLM a (k + n) f := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  have hcoe : (⇑(f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) : ℂ → ℂ) = ⇑f :=
    funext fun z ↦ toDiskHardy_apply f _ _ z
  simpa only [hcoe, taylorCoeffCLM_toDiskHardy a _ f (cofinalHardyExp a 0)
    (ofReal_cofinalHardyExp_lt 0)] using
    DiskHardyFSpace.iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM
      (f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) k n

/-- Taylor coefficient shift formula for `mkOfDifferentiableOn (iteratedDeriv n f)`:
`taylorCoeffCLM a k (mkOfDifferentiableOn (iteratedDeriv n f) _ hb)` equals
`((k + n).descFactorial n) * taylorCoeffCLM a (k + n) f`. -/
theorem taylorCoeffCLM_succ_iteratedDeriv (f : DiskHardyFSpaceBelow a) (n k : ℕ)
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a →
      DiskHardySpace.SatisfiesHardyBound p (iteratedDeriv n f)) :
    taylorCoeffCLM a k
        (mkOfDifferentiableOn (iteratedDeriv n f) (f.differentiableOn_iteratedDeriv n) hb) =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM a (k + n) f := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  simpa only [taylorCoeffCLM_toDiskHardy] using
    DiskHardyFSpace.taylorCoeffCLM_eq_of_eqOn_iteratedDeriv
      (f := f.toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))
      (g := (mkOfDifferentiableOn (iteratedDeriv n f) (f.differentiableOn_iteratedDeriv n)
        hb).toDiskHardy (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))
      (fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem (f.differentiableOn_iteratedDeriv n) hb hz) k

@[simp] theorem radDil_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardyFSpaceBelow a) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    radDil a r hr0 hr1 f z = f ((r : ℂ) * z) := by
  dsimp only [radDil, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp] theorem radDil_apply_of_notMem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardyFSpaceBelow a) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    radDil a r hr0 hr1 f z = 0 := (radDil a r hr0 hr1 f).eq_zero_of_notMem hz

@[simp] theorem toDiskHardy_radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    (radDil a r hr0 hr1 f).toDiskHardy p hpa =
      DiskHardyFSpace.radDil p r hr0 hr1 (f.toDiskHardy p hpa) :=
  DiskHardyFSpace.ext fun _ hz ↦ by simp [hz]

/-- For every `0 < a ≤ ∞` and `0 ≤ r < 1`, the Taylor partial sums of `radDil a r hr0 hr1 f`
converge to `radDil a r hr0 hr1 f` in `DiskHardyFSpaceBelow a`. -/
theorem tendsto_sum_taylorCoeffCLM_radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardyFSpaceBelow a) :
    Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (taylorCoeffCLM a k f * (r : ℂ) ^ k) • monomial a k)
      atTop (𝓝 (radDil a r hr0 hr1 f)) := by
  rw [tendsto_iff_forall_tendsto_toDiskHardy]
  intro p _ hpa; rw [toDiskHardy_radDil]
  refine (DiskHardyFSpace.tendsto_sum_taylorCoeffCLM_radDil r hr0 hr1
    (f.toDiskHardy p hpa)).congr fun N ↦ ?_
  rw [← toDiskHardyCLM_apply p hpa
    (∑ k ∈ Finset.range N, (taylorCoeffCLM a k f * (r : ℂ) ^ k) • monomial a k), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, toDiskHardyCLM_apply, toDiskHardy_monomial, taylorCoeffCLM_toDiskHardy]

/-- Every radial dilation `radDil a r hr0 hr1 f` (`0 < a ≤ ∞`, `r ∈ [0, 1)`) lies in the closure
of the complex span of `Set.range (monomial a)` in `DiskHardyFSpaceBelow a`. -/
theorem radDil_mem_closure_span_monomial (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardyFSpaceBelow a) :
    radDil a r hr0 hr1 f ∈
      closure (Submodule.span ℂ (Set.range (monomial a)) : Set (DiskHardyFSpaceBelow a)) :=
  mem_closure_of_tendsto (tendsto_sum_taylorCoeffCLM_radDil r hr0 hr1 f) (Eventually.of_forall
    fun _ ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

end TaylorAndDilations

/-- **Strong radial dilation convergence in `DiskHardyFSpaceBelow a` (`0 < a ≤ ∞`)**: for every
`f : DiskHardyFSpaceBelow a`, `radDil a r hr.1 hr.2 f → f` as `r → 1⁻`. -/
theorem tendsto_radDil (a : ℝ≥0∞) [Fact (0 < a)] (f : DiskHardyFSpaceBelow a) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil a r hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  rw [tendsto_iff_forall_tendsto_toDiskHardy]; intro p _ hpa
  refine (DiskHardyFSpace.tendsto_radDil p (f.toDiskHardy p hpa)).congr fun r ↦ ?_
  by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
  · simp only [dite_eq_left hr, toDiskHardy_radDil]
  · simp only [dite_eq_right hr]

/-- **Polynomial density in $\bigcap_{p < a} H^p(\mathbb{D})$ (`0 < a ≤ ∞`)**: the complex linear
span of the analytic monomials `Set.range (monomial a)` is dense in `DiskHardyFSpaceBelow a`. -/
theorem dense_span_monomial (a : ℝ≥0∞) [Fact (0 < a)] :
    Dense (Submodule.span ℂ (Set.range (monomial a)) : Set (DiskHardyFSpaceBelow a)) := fun f ↦ by
  obtain ⟨hr_mem, hr_tend⟩ := tendsto_one_sub_inv_add_two
  set rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hlim : Tendsto (fun k : ℕ ↦ radDil a (rk k) (hr_mem k).1 (hr_mem k).2 f) atTop (𝓝 f) :=
    ((tendsto_radDil a f).comp hr_tend).congr fun k ↦ dite_eq_left (hr_mem k)
  simpa only [closure_closure] using mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦
    radDil_mem_closure_span_monomial (rk k) (hr_mem k).1 (hr_mem k).2 f)

/-- **Dense range of complex polynomials in $\bigcap_{p < a} H^p(\mathbb{D})$ (`0 < a ≤ ∞`)**:
`polynomialToDiskHardyBelow a` has dense range in `DiskHardyFSpaceBelow a`. -/
theorem denseRange_polynomialToDiskHardyBelow (a : ℝ≥0∞) [Fact (0 < a)] :
    DenseRange (polynomialToDiskHardyBelow a) := by
  rw [DenseRange, range_polynomialToDiskHardyBelow_eq_span_monomial]; exact dense_span_monomial a

end EmbeddingsAndOperators

end DiskHardyFSpaceBelow

end Complex
