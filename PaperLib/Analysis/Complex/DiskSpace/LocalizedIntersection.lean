/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicIntersection
public import PaperLib.Analysis.Complex.DiskSpace.LocalizedHardyMap

/-!
# Localized Intersection Hardy F-Spaces $\bigcap_{p < a} H^p_{[A, B]}$ ($0 < a \le \infty$)

This module constructs the localized intersection Hardy F-space
`Complex.LocalizedHardySpaceBelow a A B` modeling $\bigcap_{p < a} H^p_{[A, B]}$ for
`0 < a ≤ ∞` and `A < B` on top of `Complex.LocalizedHardySpace`, `Complex.cofinalHardyExp`, and
`Metric.countableSumMetricSpace`:

1. **Carrier & algebraic structure**: `Complex.LocalizedHardySpaceBelow a A B` (`FunLike`, `@[ext]`,
   `eq_zero_of_notMem`, `differentiableOn`, `analyticAt`, `continuousOn`,
   `differentiableOn_iteratedDeriv`, `hardyBound`, `mkOfDifferentiableOn`, `AddCommGroup`,
   `Module ℂ`, `Module ℝ`, `IsScalarTower ℝ ℂ`, and injective inclusions `toLocalizedHardy`).
2. **Levelwise distance, cofinal F-metric, completeness & TVS structure**: `levelDist` and
   `levelDist_mono`, `instMetricSpace` via `Metric.countableSumMetricSpace` along
   `Complex.cofinalHardyExp a`, `tendsto_iff_forall_tendsto_toLocalizedHardy`,
   `uniformSpace_eq_of_strictMono`, `topologicalSpace_eq_of_strictMono`, completeness
   `instCompleteSpace`, `baireSpace`, Hausdorff complex/real TVS instances (`instContinuousAdd`,
   `instIsTopologicalAddGroup`, `instContinuousSMulComplex`, `instContinuousSMulReal`,
   `instT2Space`), and locally uniform convergence of functions and iterated derivatives
   (`tendstoLocallyUniformlyOn_of_tendsto`, `tendsto_iteratedDeriv_of_tendsto`).
3. **Embeddings, monomials & Taylor functionals**: continuous `ℂ`-linear inclusions
   `toLocalizedHardyCLM`, `ofLocalizedHardy`, `ofDiskHardy`, and `ofHInfty`, analytic monomials
   `monomial` and `nontrivial`, and Taylor coefficient functionals `taylorCoeffCLM` with
   `taylorCoeffCLM_eq_iteratedDeriv`, `taylorCoeffCLM_monomial`,
   `iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM`,
   `iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM`, and `taylorCoeffCLM_succ_iteratedDeriv`.

## Main declarations

- `Complex.LocalizedHardySpaceBelow`, `Complex.LocalizedHardySpaceBelow.ext`,
  `Complex.LocalizedHardySpaceBelow.eq_zero_of_notMem`,
  `Complex.LocalizedHardySpaceBelow.differentiableOn`,
  `Complex.LocalizedHardySpaceBelow.analyticAt`, `Complex.LocalizedHardySpaceBelow.continuousOn`,
  `Complex.LocalizedHardySpaceBelow.differentiableOn_iteratedDeriv`,
  `Complex.LocalizedHardySpaceBelow.hardyBound`,
  `Complex.LocalizedHardySpaceBelow.mkOfDifferentiableOn`,
  `Complex.LocalizedHardySpaceBelow.toLocalizedHardy`,
  `Complex.LocalizedHardySpaceBelow.toLocalizedHardy_injective`
- `Complex.LocalizedHardySpaceBelow.levelDist`, `Complex.LocalizedHardySpaceBelow.levelDist_def`,
  `Complex.LocalizedHardySpaceBelow.levelDist_eq`,
  `Complex.LocalizedHardySpaceBelow.levelDist_nonneg`,
  `Complex.LocalizedHardySpaceBelow.levelDist_self`,
  `Complex.LocalizedHardySpaceBelow.levelDist_comm`,
  `Complex.LocalizedHardySpaceBelow.levelDist_triangle`,
  `Complex.LocalizedHardySpaceBelow.levelDist_add_right`,
  `Complex.LocalizedHardySpaceBelow.levelDist_eq_zero_iff`,
  `Complex.LocalizedHardySpaceBelow.levelDist_mono`
- `Complex.LocalizedHardySpaceBelow.instMetricSpace`, `Complex.LocalizedHardySpaceBelow.dist_def`,
  `Complex.LocalizedHardySpaceBelow.tendsto_iff_forall_tendsto_toLocalizedHardy`,
  `Complex.LocalizedHardySpaceBelow.uniformSpace_eq_of_strictMono`,
  `Complex.LocalizedHardySpaceBelow.topologicalSpace_eq_of_strictMono`,
  `Complex.LocalizedHardySpaceBelow.instCompleteSpace`,
  `Complex.LocalizedHardySpaceBelow.baireSpace`,
  `Complex.LocalizedHardySpaceBelow.instContinuousAdd`,
  `Complex.LocalizedHardySpaceBelow.instIsTopologicalAddGroup`,
  `Complex.LocalizedHardySpaceBelow.instContinuousSMulComplex`,
  `Complex.LocalizedHardySpaceBelow.instContinuousSMulReal`,
  `Complex.LocalizedHardySpaceBelow.instT2Space`,
  `Complex.LocalizedHardySpaceBelow.tendstoLocallyUniformlyOn_of_tendsto`,
  `Complex.LocalizedHardySpaceBelow.tendsto_iteratedDeriv_of_tendsto`
- `Complex.LocalizedHardySpaceBelow.toLocalizedHardyCLM`,
  `Complex.LocalizedHardySpaceBelow.ofLocalizedHardy`,
  `Complex.LocalizedHardySpaceBelow.ofDiskHardy`, `Complex.LocalizedHardySpaceBelow.ofHInfty`,
  `Complex.LocalizedHardySpaceBelow.monomial`, `Complex.LocalizedHardySpaceBelow.nontrivial`,
  `Complex.LocalizedHardySpaceBelow.taylorCoeffCLM`,
  `Complex.LocalizedHardySpaceBelow.taylorCoeffCLM_eq_iteratedDeriv`,
  `Complex.LocalizedHardySpaceBelow.taylorCoeffCLM_monomial`,
  `Complex.LocalizedHardySpaceBelow.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM`,
  `Complex.LocalizedHardySpaceBelow.iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM`,
  `Complex.LocalizedHardySpaceBelow.taylorCoeffCLM_succ_iteratedDeriv`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Complex.LocalizedHardySpace

/-! ### Section 1: Carrier `LocalizedHardySpaceBelow` and Algebraic Structure -/

/-- The localized intersection Hardy space $\bigcap_{p < a} H^p_{[A, B]}$ (`0 < a ≤ ∞`, `A < B`) of
holomorphic functions on `Metric.ball (0 : ℂ) 1` (canonically vanishing outside
`Metric.ball (0 : ℂ) 1`) satisfying `LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B`
for every `0 < p` with `ENNReal.ofReal p < a`. -/
structure LocalizedHardySpaceBelow (a : ℝ≥0∞) (A B : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Canonical normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- Uniform localized Hardy boundedness on `[A, B]` for every `0 < p` below `a`. -/
  hardyBound' : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a →
    LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B toFun

namespace LocalizedHardySpaceBelow

section Core

variable {a : ℝ≥0∞} {A B : ℝ}

/-- Function-like coercion evaluating `f : LocalizedHardySpaceBelow a A B` on `ℂ`. -/
instance instFunLike : FunLike (LocalizedHardySpaceBelow a A B) ℂ ℂ where
  coe := LocalizedHardySpaceBelow.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `LocalizedHardySpaceBelow a A B` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (f : LocalizedHardySpaceBelow a A B) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Two elements of `LocalizedHardySpaceBelow a A B` coincide iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : LocalizedHardySpaceBelow a A B}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every element of `LocalizedHardySpaceBelow a A B` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : LocalizedHardySpaceBelow a A B) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `LocalizedHardySpaceBelow a A B` is analytic at every point of
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : LocalizedHardySpaceBelow a A B) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  f.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hz)

/-- Every element of `LocalizedHardySpaceBelow a A B` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : LocalizedHardySpaceBelow a A B) :
    ContinuousOn f (Metric.ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every iterated derivative `iteratedDeriv n f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_iteratedDeriv (f : LocalizedHardySpaceBelow a A B) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using f.differentiableOn
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball

/-- Every element of `LocalizedHardySpaceBelow a A B` satisfies
`LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B` for every `0 < p` with
`ENNReal.ofReal p < a`. -/
theorem hardyBound (f : LocalizedHardySpaceBelow a A B) {p : ℝ} (hp : 0 < p)
    (hpa : ENNReal.ofReal p < a) :
    LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B f :=
  f.hardyBound' p hp hpa

/-- Construct an element of `LocalizedHardySpaceBelow a A B` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B` for
all `0 < p` below `a`, cutting off to `0` outside the disc. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a →
      LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B f) :
    LocalizedHardySpaceBelow a A B where
  toFun z := by classical exact if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0
  eq_zero_of_notMem' z hz := by classical simp [hz]
  differentiableOn' := by classical exact hf.congr fun z hz ↦ by simp [hz]
  hardyBound' := by
    classical
    intro p hp hpa
    rw [LocalizedHardySpace.satisfiesBound_of_ne_top_iff ENNReal.ofReal_ne_top]
    rcases (LocalizedHardySpace.satisfiesBound_of_ne_top_iff ENNReal.ofReal_ne_top A B f).mp
      (hb p hp hpa) with ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hcongr :
        (fun θ : ℝ ↦
          ‖(if (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 then
              f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
            else 0)‖ ^ (ENNReal.ofReal p).toReal) =
        fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^
          (ENNReal.ofReal p).toReal :=
      funext fun θ ↦ by simp [LocalizedHardySpace.radialArcPoint_mem_ball_of_mem hr θ]
    simpa only [arcMean_def, hcongr] using hM r hr

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a →
      LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (mkOfDifferentiableOn f hf hb : LocalizedHardySpaceBelow a A B) z = f z := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0) = f z
  simp [hz]

@[simp]
theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a →
      LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B f)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    (mkOfDifferentiableOn f hf hb : LocalizedHardySpaceBelow a A B) z = 0 := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0) = 0
  simp [hz]

/-- Canonical inclusion of `f : LocalizedHardySpaceBelow a A B` into
`LocalizedHardySpace (ENNReal.ofReal p) A B` for any `0 < p` with `ENNReal.ofReal p < a`. -/
def toLocalizedHardy (f : LocalizedHardySpaceBelow a A B) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) : LocalizedHardySpace (ENNReal.ofReal p) A B where
  toFun := f
  eq_zero_of_notMem' := f.eq_zero_of_notMem'
  differentiableOn' := f.differentiableOn'
  hardyBound' := f.hardyBound' p Fact.out hpa

@[simp]
theorem toLocalizedHardy_apply (f : LocalizedHardySpaceBelow a A B) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) (z : ℂ) : f.toLocalizedHardy p hpa z = f z := rfl

/-- Injectivity of `toLocalizedHardy` into `LocalizedHardySpace (ENNReal.ofReal p) A B`. -/
theorem toLocalizedHardy_injective (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    Function.Injective (fun f : LocalizedHardySpaceBelow a A B ↦ f.toLocalizedHardy p hpa) :=
  fun _ _ h ↦ ext fun z _ ↦ by simpa only [toLocalizedHardy_apply] using DFunLike.congr_fun h z

/-- Pointwise negation on `LocalizedHardySpaceBelow a A B`. -/
instance instNeg : Neg (LocalizedHardySpaceBelow a A B) where
  neg f :=
    { toFun := fun z ↦ -f z
      eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz]
      differentiableOn' := f.differentiableOn.neg
      hardyBound' := fun p hp hpa ↦ by
        rw [LocalizedHardySpace.satisfiesBound_of_ne_top_iff ENNReal.ofReal_ne_top]
        rcases (LocalizedHardySpace.satisfiesBound_of_ne_top_iff ENNReal.ofReal_ne_top A B f).mp
          (f.hardyBound hp hpa) with ⟨M, hM⟩
        refine ⟨M, fun r hr ↦ ?_⟩
        simpa only [arcMean_def, norm_neg] using hM r hr }

@[simp]
theorem neg_apply (f : LocalizedHardySpaceBelow a A B) (z : ℂ) : (-f) z = -f z := rfl

/-- Negation preservation of `toLocalizedHardy`. -/
theorem toLocalizedHardy_neg (f : LocalizedHardySpaceBelow a A B) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (-f).toLocalizedHardy p hpa = -(f.toLocalizedHardy p hpa) :=
  LocalizedHardySpace.ext fun _ _ ↦ rfl

end Core

section Algebraic

variable {a : ℝ≥0∞} {A B : ℝ} [Fact (A < B)]

/-- Zero element of `LocalizedHardySpaceBelow a A B`. -/
instance instZero : Zero (LocalizedHardySpaceBelow a A B) where
  zero :=
    { toFun := 0
      eq_zero_of_notMem' := fun _ _ ↦ rfl
      differentiableOn' := differentiableOn_const 0
      hardyBound' := fun p hp _ ↦ by
        let _ : Fact (0 < p) := ⟨hp⟩
        exact (0 : LocalizedHardySpace (ENNReal.ofReal p) A B).hardyBound }

@[simp]
theorem zero_apply (z : ℂ) : (0 : LocalizedHardySpaceBelow a A B) z = 0 := rfl

/-- Pointwise addition on `LocalizedHardySpaceBelow a A B`. -/
instance instAdd : Add (LocalizedHardySpaceBelow a A B) where
  add f g :=
    { toFun := fun z ↦ f z + g z
      eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]
      differentiableOn' := f.differentiableOn.add g.differentiableOn
      hardyBound' := fun p hp hpa ↦ by
        let _ : Fact (0 < p) := ⟨hp⟩
        exact (f.toLocalizedHardy p hpa + g.toLocalizedHardy p hpa).hardyBound }

@[simp]
theorem add_apply (f g : LocalizedHardySpaceBelow a A B) (z : ℂ) : (f + g) z = f z + g z := rfl

/-- Pointwise subtraction on `LocalizedHardySpaceBelow a A B`. -/
instance instSub : Sub (LocalizedHardySpaceBelow a A B) where
  sub f g := f + -g

@[simp]
theorem sub_apply (f g : LocalizedHardySpaceBelow a A B) (z : ℂ) : (f - g) z = f z - g z :=
  (sub_eq_add_neg (f z) (g z)).symm

/-- Complex scalar multiplication on `LocalizedHardySpaceBelow a A B`. -/
instance instSMulComplex : SMul ℂ (LocalizedHardySpaceBelow a A B) where
  smul c f :=
    { toFun := fun z ↦ c * f z
      eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz]
      differentiableOn' := (differentiableOn_const c).mul f.differentiableOn
      hardyBound' := fun p hp hpa ↦ by
        let _ : Fact (0 < p) := ⟨hp⟩
        exact (c • f.toLocalizedHardy p hpa).hardyBound }

@[simp]
theorem smul_apply (c : ℂ) (f : LocalizedHardySpaceBelow a A B) (z : ℂ) : (c • f) z = c * f z :=
  rfl

/-- Additive commutative group structure on `LocalizedHardySpaceBelow a A B`. -/
instance instAddCommGroup : AddCommGroup (LocalizedHardySpaceBelow a A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext fun z _ ↦ add_assoc (f z) (g z) (h z)
  zero_add f := ext fun z _ ↦ zero_add (f z)
  add_zero f := ext fun z _ ↦ add_zero (f z)
  neg_add_cancel f := ext fun z _ ↦ neg_add_cancel (f z)
  add_comm f g := ext fun z _ ↦ add_comm (f z) (g z)
  sub_eq_add_neg _ _ := rfl

/-- Complex vector space structure on `LocalizedHardySpaceBelow a A B`. -/
instance instModuleComplex : Module ℂ (LocalizedHardySpaceBelow a A B) where
  one_smul f := ext fun z _ ↦ one_mul (f z)
  mul_smul c₁ c₂ f := ext fun z _ ↦ mul_assoc c₁ c₂ (f z)
  smul_zero c := ext fun _ _ ↦ mul_zero c
  smul_add c f g := ext fun z _ ↦ mul_add c (f z) (g z)
  add_smul c₁ c₂ f := ext fun z _ ↦ add_mul c₁ c₂ (f z)
  zero_smul f := ext fun z _ ↦ zero_mul (f z)

/-- Real vector space structure on `LocalizedHardySpaceBelow a A B` restricted from `ℂ`. -/
noncomputable instance instModuleReal : Module ℝ (LocalizedHardySpaceBelow a A B) :=
  Module.compHom (LocalizedHardySpaceBelow a A B) (algebraMap ℝ ℂ)

/-- Compatibility of the real and complex scalar actions on `LocalizedHardySpaceBelow a A B`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (LocalizedHardySpaceBelow a A B) where
  smul_assoc r c f := ext fun z _ ↦ by
    change ((r : ℂ) * c) * f z = (r : ℂ) * (c * f z)
    rw [mul_assoc]

@[simp]
theorem real_smul_apply (r : ℝ) (f : LocalizedHardySpaceBelow a A B) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z :=
  smul_apply (r : ℂ) f z

@[simp]
theorem toLocalizedHardy_zero (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    (0 : LocalizedHardySpaceBelow a A B).toLocalizedHardy p hpa = 0 :=
  LocalizedHardySpace.ext fun _ _ ↦ rfl

/-- Additivity of `toLocalizedHardy`. -/
theorem toLocalizedHardy_add (f g : LocalizedHardySpaceBelow a A B) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (f + g).toLocalizedHardy p hpa = f.toLocalizedHardy p hpa + g.toLocalizedHardy p hpa :=
  LocalizedHardySpace.ext fun _ _ ↦ rfl

/-- Subtraction preservation of `toLocalizedHardy`. -/
theorem toLocalizedHardy_sub (f g : LocalizedHardySpaceBelow a A B) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (f - g).toLocalizedHardy p hpa = f.toLocalizedHardy p hpa - g.toLocalizedHardy p hpa :=
  LocalizedHardySpace.ext fun _ _ ↦ rfl

/-- Complex scalar homogeneity of `toLocalizedHardy`. -/
theorem toLocalizedHardy_smul (c : ℂ) (f : LocalizedHardySpaceBelow a A B) (p : ℝ) [Fact (0 < p)]
    (hpa : ENNReal.ofReal p < a) :
    (c • f).toLocalizedHardy p hpa = c • f.toLocalizedHardy p hpa :=
  LocalizedHardySpace.ext fun _ _ ↦ rfl

end Algebraic

/-! ### Section 2: Levelwise Distance, Cofinal F-Metric, Completeness, and TVS Structure -/

section LevelDist

/-- Levelwise F-metric distance between `f, g : LocalizedHardySpaceBelow a A B` in
`LocalizedHardySpace (ENNReal.ofReal p) A B` when `0 < p` and `ENNReal.ofReal p < a` (and `0`
otherwise). -/
noncomputable def levelDist (a : ℝ≥0∞) (A B : ℝ) [Fact (A < B)] (p : ℝ)
    (f g : LocalizedHardySpaceBelow a A B) : ℝ := by
  classical
  exact if hp : 0 < p ∧ ENNReal.ofReal p < a then
    let _ : Fact (0 < p) := ⟨hp.1⟩
    dist (f.toLocalizedHardy p hp.2) (g.toLocalizedHardy p hp.2)
  else 0

/-- Definitional expansion of `LocalizedHardySpaceBelow.levelDist`. -/
theorem levelDist_def (a : ℝ≥0∞) (A B : ℝ) [Fact (A < B)] (p : ℝ)
    (f g : LocalizedHardySpaceBelow a A B) :
    levelDist a A B p f g = by
      classical
      exact if hp : 0 < p ∧ ENNReal.ofReal p < a then
        let _ : Fact (0 < p) := ⟨hp.1⟩
        dist (f.toLocalizedHardy p hp.2) (g.toLocalizedHardy p hp.2)
      else 0 := rfl

variable {a : ℝ≥0∞} {A B : ℝ} [Fact (A < B)]

/-- Identification of `levelDist a A B p f g` with `dist` in
`LocalizedHardySpace (ENNReal.ofReal p) A B` for `0 < p` and `ENNReal.ofReal p < a`. -/
theorem levelDist_eq {p : ℝ} [Fact (0 < p)] (hpa : ENNReal.ofReal p < a)
    (f g : LocalizedHardySpaceBelow a A B) :
    levelDist a A B p f g = dist (f.toLocalizedHardy p hpa) (g.toLocalizedHardy p hpa) := by
  classical
  rw [levelDist_def, dite_eq_left ⟨Fact.out, hpa⟩]

/-- Nonnegativity of `levelDist`. -/
theorem levelDist_nonneg (p : ℝ) (f g : LocalizedHardySpaceBelow a A B) :
    0 ≤ levelDist a A B p f g := by
  classical
  rw [levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_nonneg
  · exact le_rfl

/-- Reflexivity of `levelDist`. -/
@[simp]
theorem levelDist_self (p : ℝ) (f : LocalizedHardySpaceBelow a A B) :
    levelDist a A B p f f = 0 := by
  classical
  rw [levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_self _
  · rfl

/-- Symmetry of `levelDist`. -/
theorem levelDist_comm (p : ℝ) (f g : LocalizedHardySpaceBelow a A B) :
    levelDist a A B p f g = levelDist a A B p g f := by
  classical
  rw [levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_comm _ _
  · rfl

/-- Triangle inequality for `levelDist`. -/
theorem levelDist_triangle (p : ℝ) (f g h : LocalizedHardySpaceBelow a A B) :
    levelDist a A B p f h ≤ levelDist a A B p f g + levelDist a A B p g h := by
  classical
  rw [levelDist_def, levelDist_def, levelDist_def]; split_ifs with hp
  · let _ : Fact (0 < p) := ⟨hp.1⟩; exact dist_triangle _ _ _
  · linarith

/-- Translation invariance of `levelDist`. -/
theorem levelDist_add_right (p : ℝ) (f g h : LocalizedHardySpaceBelow a A B) :
    levelDist a A B p (f + h) (g + h) = levelDist a A B p f g := by
  by_cases hp : 0 < p ∧ ENNReal.ofReal p < a
  · let _ : Fact (0 < p) := ⟨hp.1⟩
    rw [levelDist_eq hp.2, levelDist_eq hp.2, toLocalizedHardy_add, toLocalizedHardy_add]
    exact LocalizedHardySpace.dist_add_right _ _ _
  · classical
    rw [levelDist_def, levelDist_def, dite_eq_right hp, dite_eq_right hp]

/-- Point separation at any single exponent `0 < p` with `ENNReal.ofReal p < a`. -/
theorem levelDist_eq_zero_iff {p : ℝ} (hp : 0 < p) (hpa : ENNReal.ofReal p < a)
    {f g : LocalizedHardySpaceBelow a A B} :
    levelDist a A B p f g = 0 ↔ f = g := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [levelDist_eq hpa f g, dist_eq_zero]
  exact ⟨fun h ↦ toLocalizedHardy_injective p hpa h, fun h ↦ by rw [h]⟩

/-- Uniform monotonicity across levels: for `0 < p ≤ q` with `ENNReal.ofReal q < a` and `ε > 0`,
there exists `δ > 0` such that `levelDist a A B q f g < δ` implies `levelDist a A B p f g < ε`. -/
theorem levelDist_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hqa : ENNReal.ofReal q < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : LocalizedHardySpaceBelow a A B,
      levelDist a A B q f g < δ → levelDist a A B p f g < ε := by
  have hq : 0 < q := hp.trans_le hpq
  have hpa : ENNReal.ofReal p < a := (ENNReal.ofReal_le_ofReal hpq).trans_lt hqa
  let _ : Fact (0 < p) := ⟨hp⟩
  let _ : Fact (0 < q) := ⟨hq⟩
  let T := LocalizedHardySpace.toSmaller (ENNReal.ofReal p) (ENNReal.ofReal q) A B
    (ENNReal.ofReal_le_ofReal hpq)
  have hcont : ContinuousAt T 0 := T.continuous.continuousAt
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨δ, hδ, hstep⟩ := hcont ε hε
  refine ⟨δ, hδ, fun f g hfg ↦ ?_⟩
  have hq_dist : dist ((f - g).toLocalizedHardy q hqa) 0 < δ := by
    rw [← toLocalizedHardy_zero (a := a) (A := A) (B := B) q hqa,
      ← levelDist_eq hqa (f - g) 0, ← levelDist_add_right q (f - g) 0 g,
      sub_add_cancel, zero_add]
    exact hfg
  have hp_dist : dist (T ((f - g).toLocalizedHardy q hqa)) 0 < ε := hstep hq_dist
  have hT_eq : T ((f - g).toLocalizedHardy q hqa) = (f - g).toLocalizedHardy p hpa :=
    LocalizedHardySpace.ext fun _ _ ↦ rfl
  rw [hT_eq, ← toLocalizedHardy_zero (a := a) (A := A) (B := B) p hpa,
    ← levelDist_eq hpa (f - g) 0, ← levelDist_add_right p (f - g) 0 g,
    sub_add_cancel, zero_add] at hp_dist
  exact hp_dist

end LevelDist

section MetricAndTVS

variable {a : ℝ≥0∞} {A B : ℝ} [Fact (0 < a)] [Fact (A < B)]

/-- Canonical translation-invariant Fréchet--Urysohn metric on `LocalizedHardySpaceBelow a A B`
built via `Metric.countableSumMetricSpace` along `Complex.cofinalHardyExp a`. -/
noncomputable instance instMetricSpace : MetricSpace (LocalizedHardySpaceBelow a A B) :=
  Metric.countableSumMetricSpace (fun n ↦ levelDist a A B (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))

/-- Definitional expansion of `dist` on `LocalizedHardySpaceBelow a A B`. -/
theorem dist_def (f g : LocalizedHardySpaceBelow a A B) :
    dist f g = Metric.countableSumDist (fun n ↦ levelDist a A B (cofinalHardyExp a n)) f g := rfl

/-- Filter convergence in `LocalizedHardySpaceBelow a A B` is equivalent to convergence in
`LocalizedHardySpace (ENNReal.ofReal p) A B` for every `0 < p` with `ENNReal.ofReal p < a`. -/
theorem tendsto_iff_forall_tendsto_toLocalizedHardy {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpaceBelow a A B} {f : LocalizedHardySpaceBelow a A B} :
    Tendsto F l (𝓝 f) ↔
      ∀ (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a),
        Tendsto (fun i ↦ (F i).toLocalizedHardy p hpa) l (𝓝 (f.toLocalizedHardy p hpa)) := by
  have hcof : Tendsto F l (𝓝 f) ↔
      ∀ n : ℕ, Tendsto (fun i ↦ levelDist a A B (cofinalHardyExp a n) (F i) f) l (𝓝 0) :=
    Metric.tendsto_countableSumMetric_iff (fun n ↦ levelDist a A B (cofinalHardyExp a n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
      (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
      (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
        (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
  rw [hcof]
  constructor
  · intro h p _ hpa
    obtain ⟨n, hpn⟩ := exists_le_cofinalHardyExp hpa
    rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := levelDist_mono (A := A) (B := B) (Fact.out : 0 < p) hpn
      (ofReal_cofinalHardyExp_lt n) hε
    filter_upwards [(Metric.tendsto_nhds.mp (h n)) δ hδ] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (levelDist_nonneg _ _ _)] at hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← levelDist_eq (A := A) (B := B) hpa]
    exact hstep (F i) f hi
  · intro h n
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    have ht := tendsto_iff_dist_tendsto_zero.mp
      (h (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n))
    refine ht.congr fun i ↦ ?_
    exact (levelDist_eq (ofReal_cofinalHardyExp_lt n) (F i) f).symm

/-- Any strictly increasing cofinal sequence `q : ℕ → ℝ` in `(0, a)` induces the exact same
`UniformSpace` structure on `LocalizedHardySpaceBelow a A B` via
`Metric.countableSumMetricSpace`. -/
theorem uniformSpace_eq_of_strictMono {q : ℕ → ℝ} (hq_mono : StrictMono q) (hq0 : 0 < q 0)
    (hq_lt : ∀ n : ℕ, ENNReal.ofReal (q n) < a)
    (hq_cof : ∀ p : ℝ, ENNReal.ofReal p < a → ∃ n : ℕ, p ≤ q n) :
    (Metric.countableSumMetricSpace (fun n ↦ levelDist a A B (q n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
      (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
      (fun _ _ h ↦ (levelDist_eq_zero_iff hq0 (hq_lt 0)).mp (h 0))).toUniformSpace =
    instMetricSpace.toUniformSpace :=
  Metric.countableSumMetricSpace_uniformSpace_eq_of_cofinal
    (fun (r : {p : ℝ // 0 < p ∧ ENNReal.ofReal p < a}) ↦ levelDist a A B r.val)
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
`TopologicalSpace` structure on `LocalizedHardySpaceBelow a A B` via
`Metric.countableSumMetricSpace`. -/
theorem topologicalSpace_eq_of_strictMono {q : ℕ → ℝ} (hq_mono : StrictMono q) (hq0 : 0 < q 0)
    (hq_lt : ∀ n : ℕ, ENNReal.ofReal (q n) < a)
    (hq_cof : ∀ p : ℝ, ENNReal.ofReal p < a → ∃ n : ℕ, p ≤ q n) :
    (Metric.countableSumMetricSpace (fun n ↦ levelDist a A B (q n))
      (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
      (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
      (fun _ _ h ↦ (levelDist_eq_zero_iff hq0
        (hq_lt 0)).mp (h 0))).toUniformSpace.toTopologicalSpace =
    instMetricSpace.toUniformSpace.toTopologicalSpace :=
  congrArg (fun u : UniformSpace (LocalizedHardySpaceBelow a A B) ↦ u.toTopologicalSpace)
    (uniformSpace_eq_of_strictMono hq_mono hq0 hq_lt hq_cof)

/-- `LocalizedHardySpaceBelow a A B` is a complete metric space for every `0 < a ≤ ∞` and
`A < B`. -/
instance instCompleteSpace : CompleteSpace (LocalizedHardySpaceBelow a A B) := by
  refine Metric.completeSpace_countableSumMetric (fun n ↦ levelDist a A B (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    fun u hu ↦ ?_
  have hlim : ∀ n : ℕ, ∃ v : LocalizedHardySpace (ENNReal.ofReal (cofinalHardyExp a n)) A B,
      let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
      Tendsto (fun i ↦ (u i).toLocalizedHardy (cofinalHardyExp a n)
        (ofReal_cofinalHardyExp_lt n)) atTop (𝓝 v) := fun n ↦ by
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hu n ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [← levelDist_eq (ofReal_cofinalHardyExp_lt n) (u i) (u j)]
    exact hN i hi j hj
  choose v hv using hlim
  have hv_eq_on : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, v n z = v 0 z := fun n z hz ↦ by
    let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
    let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
    have hloc_n := (LocalizedHardySpace.tendstoLocallyUniformlyOn_of_tendsto (hv n)).tendsto_at hz
    have hloc_0 := (LocalizedHardySpace.tendstoLocallyUniformlyOn_of_tendsto (hv 0)).tendsto_at hz
    exact tendsto_nhds_unique hloc_n hloc_0
  have hv_eq : ∀ n : ℕ, ∀ z : ℂ, v n z = v 0 z := fun n z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact hv_eq_on n z hz
    · rw [(v n).eq_zero_of_notMem hz, (v 0).eq_zero_of_notMem hz]
  let v_lim : LocalizedHardySpaceBelow a A B :=
    { toFun := v 0
      eq_zero_of_notMem' := (v 0).eq_zero_of_notMem'
      differentiableOn' := (v 0).differentiableOn'
      hardyBound' := fun p hp hpa ↦ by
        obtain ⟨n, hpn⟩ := exists_le_cofinalHardyExp hpa
        let _ : Fact (0 < p) := ⟨hp⟩
        let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
        let w : LocalizedHardySpace (ENNReal.ofReal p) A B :=
          LocalizedHardySpace.toSmaller (ENNReal.ofReal p) (ENNReal.ofReal (cofinalHardyExp a n))
            A B (ENNReal.ofReal_le_ofReal hpn) (v n)
        have hfun : (v 0 : ℂ → ℂ) = w := funext fun z ↦ by
          rw [LocalizedHardySpace.toSmaller_apply, hv_eq n z]
        rw [hfun]
        exact w.hardyBound }
  refine ⟨v_lim, fun n ↦ ?_⟩
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hvn_eq : v_lim.toLocalizedHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n) = v n :=
    LocalizedHardySpace.ext fun z hz ↦ (hv_eq_on n z hz).symm
  have hdist := tendsto_iff_dist_tendsto_zero.mp (hv n)
  refine hdist.congr fun i ↦ ?_
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n) (u i) v_lim, hvn_eq]

/-- Addition on `LocalizedHardySpaceBelow a A B` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (LocalizedHardySpaceBelow a A B) :=
  Metric.continuousAdd_countableSumMetric (fun n ↦ levelDist a A B (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    (fun _ ↦ levelDist_add_right _)

/-- `LocalizedHardySpaceBelow a A B` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LocalizedHardySpaceBelow a A B) :=
  Metric.isTopologicalAddGroup_countableSumMetric (fun n ↦ levelDist a A B (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    (fun _ ↦ levelDist_add_right _)

private lemma levelDist_smul_zero_nhds (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ k : ℕ, ∃ δ > 0,
      ∀ (c : ℂ) (x : LocalizedHardySpaceBelow a A B),
        ‖c‖ < r → levelDist a A B (cofinalHardyExp a k) x 0 < δ →
          levelDist a A B (cofinalHardyExp a n) (c • x) 0 < ε := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : ContinuousAt
      (fun q : ℂ × LocalizedHardySpace (ENNReal.ofReal (cofinalHardyExp a n)) A B ↦ q.1 • q.2)
      (0, 0) :=
    continuous_smul.continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds] at hcont
  have hmem := hcont ε hε
  rw [nhds_prod_eq] at hmem
  obtain ⟨s, hs, t, ht, hstep⟩ := Filter.eventually_prod_iff.mp hmem
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hs : {c : ℂ | s c} ∈ 𝓝 (0 : ℂ))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (ht : {y : LocalizedHardySpace (ENNReal.ofReal (cofinalHardyExp a n)) A B | t y} ∈
      𝓝 (0 : LocalizedHardySpace (ENNReal.ofReal (cofinalHardyExp a n)) A B))
  refine ⟨r, hr, n, δ, hδ, fun c x hc hx ↦ ?_⟩
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toLocalizedHardy_smul, toLocalizedHardy_zero]
  have hc_mem : s c := hrsub (by simpa only [Metric.mem_ball, dist_zero_right] using hc)
  have hx_mem : t (x.toLocalizedHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) :=
    hδsub (by
      rw [Metric.mem_ball]
      simpa only [levelDist_eq (ofReal_cofinalHardyExp_lt n), toLocalizedHardy_zero] using hx)
  simpa only [zero_smul] using hstep hc_mem hx_mem

private lemma levelDist_smul_left (n : ℕ) (x : LocalizedHardySpaceBelow a A B) :
    Tendsto (fun c : ℂ ↦ levelDist a A B (cofinalHardyExp a n) (c • x) 0) (𝓝 0) (𝓝 0) := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : Continuous
      (fun c : ℂ ↦ c • x.toLocalizedHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto
      (fun c : ℂ ↦ c • x.toLocalizedHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n))
      (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hcont.tendsto (0 : ℂ)
  refine (tendsto_iff_dist_tendsto_zero.mp ht).congr fun c ↦ ?_
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toLocalizedHardy_smul, toLocalizedHardy_zero]

private lemma levelDist_smul_right (c : ℂ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ δ > 0, ∀ x : LocalizedHardySpaceBelow a A B,
      levelDist a A B (cofinalHardyExp a k) x 0 < δ →
        levelDist a A B (cofinalHardyExp a n) (c • x) 0 < ε := by
  let _ : Fact (0 < cofinalHardyExp a n) := ⟨cofinalHardyExp_pos n⟩
  have hcont : ContinuousAt
      (fun y : LocalizedHardySpace (ENNReal.ofReal (cofinalHardyExp a n)) A B ↦ c • y) 0 :=
    (continuous_smul.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨δ, hδ, hstep⟩ := hcont ε hε
  refine ⟨n, δ, hδ, fun x hx ↦ ?_⟩
  rw [levelDist_eq (ofReal_cofinalHardyExp_lt n), toLocalizedHardy_smul, toLocalizedHardy_zero]
  have hx' :
      dist (x.toLocalizedHardy (cofinalHardyExp a n) (ofReal_cofinalHardyExp_lt n)) 0 < δ := by
    simpa only [levelDist_eq (ofReal_cofinalHardyExp_lt n), toLocalizedHardy_zero] using hx
  simpa only [smul_zero] using hstep hx'

/-- Complex scalar multiplication on `LocalizedHardySpaceBelow a A B` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (LocalizedHardySpaceBelow a A B) :=
  Metric.continuousSMul_countableSumMetric
    (fun n ↦ levelDist a A B (cofinalHardyExp a n))
    (fun _ ↦ levelDist_nonneg _) (fun _ ↦ levelDist_self _)
    (fun _ ↦ levelDist_comm _) (fun _ ↦ levelDist_triangle _)
    (fun _ _ h ↦ (levelDist_eq_zero_iff (cofinalHardyExp_pos 0)
      (ofReal_cofinalHardyExp_lt 0)).mp (h 0))
    (fun _ ↦ levelDist_add_right _)
    (fun n _ hε ↦ levelDist_smul_zero_nhds n hε)
    (fun n x ↦ levelDist_smul_left n x)
    (fun c n _ hε ↦ levelDist_smul_right c n hε)

/-- Real scalar multiplication on `LocalizedHardySpaceBelow a A B` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LocalizedHardySpaceBelow a A B) where
  continuous_smul :=
    (continuous_smul (M := ℂ) (X := LocalizedHardySpaceBelow a A B)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)

/-- `LocalizedHardySpaceBelow a A B` is a Hausdorff topological space. -/
instance instT2Space : T2Space (LocalizedHardySpaceBelow a A B) := inferInstance

/-- Convergence in `LocalizedHardySpaceBelow a A B` implies locally uniform convergence on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpaceBelow a A B} {f : LocalizedHardySpaceBelow a A B}
    (hF : Tendsto F l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  exact LocalizedHardySpace.tendstoLocallyUniformlyOn_of_tendsto
    ((tendsto_iff_forall_tendsto_toLocalizedHardy.mp hF)
      (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0))

/-- Convergence in `LocalizedHardySpaceBelow a A B` implies locally uniform convergence of all
iterated derivatives `iteratedDeriv n (F i)` to `iteratedDeriv n f` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_iteratedDeriv_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpaceBelow a A B} {f : LocalizedHardySpaceBelow a A B}
    (hF : Tendsto F l (𝓝 f)) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i z ↦ iteratedDeriv n (F i) z) (iteratedDeriv n f) l
      (Metric.ball (0 : ℂ) 1) := by
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  exact LocalizedHardySpace.tendsto_iteratedDeriv_of_tendsto
    ((tendsto_iff_forall_tendsto_toLocalizedHardy.mp hF)
      (cofinalHardyExp a 0) (ofReal_cofinalHardyExp_lt 0)) n

end MetricAndTVS

/-- `LocalizedHardySpaceBelow a A B` is a Baire space for every `0 < a ≤ ∞` and `A < B`. -/
theorem baireSpace (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)] :
    BaireSpace (LocalizedHardySpaceBelow a A B) :=
  inferInstance

/-! ### Section 3: Embeddings, Monomials, Nontriviality, and Taylor Coefficient Functionals -/

section ImplicitEmbeddings

variable {a : ℝ≥0∞} {A B : ℝ} [Fact (0 < a)] [Fact (A < B)]

/-- Continuous `ℂ`-linear inclusion
`LocalizedHardySpaceBelow a A B →L[ℂ] LocalizedHardySpace (ENNReal.ofReal p) A B` for every
`0 < p` with `ENNReal.ofReal p < a`. -/
noncomputable def toLocalizedHardyCLM (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) :
    LocalizedHardySpaceBelow a A B →L[ℂ] LocalizedHardySpace (ENNReal.ofReal p) A B :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ f.toLocalizedHardy p hpa
      map_add' := fun f g ↦ toLocalizedHardy_add f g p hpa
      map_smul' := fun c f ↦ toLocalizedHardy_smul c f p hpa }
    (continuous_iff_continuousAt.mpr fun _ ↦
      (tendsto_iff_forall_tendsto_toLocalizedHardy.mp tendsto_id) p hpa)

@[simp]
theorem toLocalizedHardyCLM_apply (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a)
    (f : LocalizedHardySpaceBelow a A B) :
    toLocalizedHardyCLM p hpa f = f.toLocalizedHardy p hpa := rfl

/-- Continuous `ℂ`-linear inclusion `LocalizedHardySpace p A B →L[ℂ] LocalizedHardySpaceBelow a A B`
whenever `0 < p` and `a ≤ p`. -/
noncomputable def ofLocalizedHardy {p : ℝ≥0∞} [Fact (0 < p)] (hap : a ≤ p) :
    LocalizedHardySpace p A B →L[ℂ] LocalizedHardySpaceBelow a A B :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦
        { toFun := f
          eq_zero_of_notMem' := f.eq_zero_of_notMem'
          differentiableOn' := f.differentiableOn'
          hardyBound' := fun q hq hqa ↦ by
            let _ : Fact (0 < q) := ⟨hq⟩
            exact (LocalizedHardySpace.toSmaller (ENNReal.ofReal q) p A B
              (hqa.trans_le hap).le f).hardyBound }
      map_add' := fun _ _ ↦ ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ _ ↦ rfl }
    (continuous_iff_continuousAt.mpr fun f₀ ↦
      tendsto_iff_forall_tendsto_toLocalizedHardy.mpr fun q _ hqa ↦
        (LocalizedHardySpace.toSmaller (ENNReal.ofReal q) p A B
          (hqa.trans_le hap).le).continuous.tendsto f₀)

@[simp]
theorem ofLocalizedHardy_apply {p : ℝ≥0∞} [Fact (0 < p)] (hap : a ≤ p)
    (f : LocalizedHardySpace p A B) (z : ℂ) :
    ofLocalizedHardy hap f z = f z := rfl

/-- Continuous `ℂ`-linear embedding `DiskHardyFSpace p →L[ℂ] LocalizedHardySpaceBelow a A B`
whenever `0 < p` and `a ≤ ENNReal.ofReal p`. -/
noncomputable def ofDiskHardy {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p) :
    DiskHardyFSpace p →L[ℂ] LocalizedHardySpaceBelow a A B :=
  (ofLocalizedHardy hap).comp (LocalizedHardySpace.ofDiskHardy p A B)

@[simp]
theorem ofDiskHardy_apply {p : ℝ} [Fact (0 < p)] (hap : a ≤ ENNReal.ofReal p)
    (f : DiskHardyFSpace p) (z : ℂ) :
    (ofDiskHardy hap f : LocalizedHardySpaceBelow a A B) z = f z := rfl

end ImplicitEmbeddings

section ExplicitEmbeddingsAndTaylor

/-- Continuous `ℂ`-linear embedding
`HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] LocalizedHardySpaceBelow a A B` for `0 < a ≤ ∞`
and `A < B`. -/
noncomputable def ofHInfty (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)] :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) →L[ℂ] LocalizedHardySpaceBelow a A B :=
  (ofLocalizedHardy (a := a) (A := A) (B := B) le_top).comp (LocalizedHardySpace.ofHInfty A B)

@[simp]
theorem ofHInfty_apply_of_mem (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHInfty a A B F z = F.val ⟨z, hz⟩ :=
  bcfZeroExtend_of_mem F.val hz

@[simp]
theorem ofHInfty_apply_of_notMem (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofHInfty a A B F z = 0 :=
  bcfZeroExtend_of_notMem F.val hz

/-- Unconditional evaluation of `ofHInfty a A B F` on `ℂ` as `bcfZeroExtend F.1`. -/
theorem ofHInfty_apply (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)]
    (F : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    ofHInfty a A B F z = bcfZeroExtend F.val z := rfl

/-- The canonical analytic monomial `z ↦ z ^ n` in `LocalizedHardySpaceBelow a A B` (canonically
`0` outside `Metric.ball (0 : ℂ) 1`). -/
noncomputable def monomial (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)] (n : ℕ) :
    LocalizedHardySpaceBelow a A B :=
  ofLocalizedHardy (a := a) (A := A) (B := B) le_top (LocalizedHardySpace.monomial ⊤ A B n)

@[simp]
theorem monomial_apply_of_mem (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)] (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial a A B n z = z ^ n := by
  rw [monomial, ofLocalizedHardy_apply, LocalizedHardySpace.monomial_apply_of_mem ⊤ A B n hz]

@[simp]
theorem monomial_apply_of_notMem (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)] (n : ℕ)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial a A B n z = 0 :=
  (monomial a A B n).eq_zero_of_notMem hz

/-- `LocalizedHardySpaceBelow a A B` is nontrivial for every `0 < a ≤ ∞` and `A < B`. -/
instance nontrivial (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)] :
    Nontrivial (LocalizedHardySpaceBelow a A B) := by
  refine ⟨⟨monomial a A B 0, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun f : LocalizedHardySpaceBelow a A B ↦ f 0) h
  rw [monomial_apply_of_mem a A B 0 (mem_ball_self zero_lt_one), pow_zero, zero_apply] at h0
  exact one_ne_zero h0

/-- Continuous complex-linear `n`-th Taylor coefficient functional at `0` on
`LocalizedHardySpaceBelow a A B`. -/
noncomputable def taylorCoeffCLM (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)]
    (n : ℕ) : LocalizedHardySpaceBelow a A B →L[ℂ] ℂ :=
  let _ : Fact (0 < cofinalHardyExp a 0) := ⟨cofinalHardyExp_pos 0⟩
  (LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal (cofinalHardyExp a 0)) A B n).comp
    (toLocalizedHardyCLM (a := a) (A := A) (B := B) (cofinalHardyExp a 0)
      (ofReal_cofinalHardyExp_lt 0))

/-- Formula for `taylorCoeffCLM a A B n f` as `(n!)⁻¹ * iteratedDeriv n f 0`. -/
theorem taylorCoeffCLM_eq_iteratedDeriv (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)]
    (n : ℕ) (f : LocalizedHardySpaceBelow a A B) :
    taylorCoeffCLM a A B n f = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := rfl

/-- The `n`-th Taylor coefficient of `monomial a A B m` is `1` if `n = m` and `0` otherwise. -/
theorem taylorCoeffCLM_monomial (a : ℝ≥0∞) (A B : ℝ) [Fact (0 < a)] [Fact (A < B)] (n m : ℕ) :
    taylorCoeffCLM a A B n (monomial a A B m) = if n = m then 1 else 0 := by
  have hev : (monomial a A B m : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ m) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ monomial_apply_of_mem a A B m hz
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp [h]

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
`(k + n).descFactorial n * taylorCoeffCLM a A B (k + n) f`. -/
theorem iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM
    {a : ℝ≥0∞} {A B : ℝ} [Fact (0 < a)] [Fact (A < B)]
    (f : LocalizedHardySpaceBelow a A B) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM a A B (k + n) f := by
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
theorem iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM
    {a : ℝ≥0∞} {A B : ℝ} [Fact (0 < a)] [Fact (A < B)]
    (f : LocalizedHardySpaceBelow a A B) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 =
      (∏ j ∈ Finset.range n, ((k + 1 + j : ℕ) : ℂ)) * taylorCoeffCLM a A B (k + n) f := by
  rw [iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM, descFactorial_eq_prod_range_add]
  push_cast; rfl

/-- Taylor coefficient formula for `mkOfDifferentiableOn (iteratedDeriv n f)`:
`taylorCoeffCLM a A B k (mkOfDifferentiableOn (iteratedDeriv n f) _ hb)` equals
`((k + n).descFactorial n) * taylorCoeffCLM a A B (k + n) f`. -/
theorem taylorCoeffCLM_succ_iteratedDeriv
    {a : ℝ≥0∞} {A B : ℝ} [Fact (0 < a)] [Fact (A < B)]
    (f : LocalizedHardySpaceBelow a A B) (n k : ℕ)
    (hb : ∀ p : ℝ, 0 < p → ENNReal.ofReal p < a →
      LocalizedHardySpace.SatisfiesBound (ENNReal.ofReal p) A B (iteratedDeriv n f)) :
    taylorCoeffCLM a A B k
        (mkOfDifferentiableOn (iteratedDeriv n f) (f.differentiableOn_iteratedDeriv n) hb) =
      (((k + n).descFactorial n : ℕ) : ℂ) * taylorCoeffCLM a A B (k + n) f := by
  have hev : (mkOfDifferentiableOn (iteratedDeriv n f)
      (f.differentiableOn_iteratedDeriv n) hb : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv n f :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ mkOfDifferentiableOn_apply_of_mem _ hb hz
  rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq k,
    iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM]

end ExplicitEmbeddingsAndTaylor

end LocalizedHardySpaceBelow

end Complex
