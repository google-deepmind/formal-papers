module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Hilbert Space $H_0^1(0, l)$ and Second-Order Integration by Parts

Foundational Sobolev--Hilbert framework on $H_0^1(0, l)$ ($l > 0$) for coupled one-dimensional
semilinear parabolic--ODE systems on $(0, l)$:
$$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y), \qquad
  \dot{y} = c^2 y + f_2(t, x, y), \qquad x(0, t) = x(l, t) = 0.$$

All declarations in this file are proved under standard Lean axioms.

## Main declarations

* `SemilinearParabolicODE.DirichletH10Space`: the Dirichlet Sobolev--Hilbert space $H_0^1(0, l)$
  with gradient inner product $\langle u, v \rangle = \int_0^l u'(z)\,v'(z)\,dz$ and norm
  $\|u\|_{H_0^1(0, l)} = \|u'\|_{L^2(0, l)}$, Hilbert completeness,
  `SemilinearParabolicODE.toW1p0Equiv`, `SemilinearParabolicODE.dirichletH10ToL2L`,
  `SemilinearParabolicODE.dirichletH10RepL`, `SemilinearParabolicODE.abs_dirichletH10RepL_le`,
  `SemilinearParabolicODE.ofContDiffOnDirichletH10`,
  `SemilinearParabolicODE.compContDiffDirichletH10`, and
  `SemilinearParabolicODE.mulContDiffDirichletH10`.
* `SemilinearParabolicODE.norm_dirichletH10ToL2L_le`,
  `SemilinearParabolicODE.w1p_integral_sq_le_wirtinger_of_integral_zero`,
  `SemilinearParabolicODE.wkp_dirichlet_second_deriv_friedrichs`: sharp first-order, zero-mean
  Neumann, and second-order Friedrichs--Wirtinger inequalities.
* `SemilinearParabolicODE.wkp_dirichlet_ibp_w1p`, `SemilinearParabolicODE.wkp_dirichlet_ibp_comp`,
  `SemilinearParabolicODE.wkp_dirichlet_ibp_dirichletH10Space`,
  `SemilinearParabolicODE.wkp_dirichlet_ibp_nonlinear`,
  `SemilinearParabolicODE.hasDerivAt_norm_sq_dirichletH10_of_wkp`:
  $H^2(0, l) \cap H_0^1(0, l)$ linear and $C^1$-nonlinear integration by parts and $H_0^1$-energy
  derivative formula.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace SemilinearParabolicODE

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. The Homogeneous Dirichlet Hilbert Space `H₀¹(0, l)` -/

section DirichletH10

local instance instIsFiniteMeasureIooDirichletH10 (l : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo 0 l, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- The homogeneous Dirichlet Sobolev space $H_0^1(0, l)$ equipped with the Dirichlet gradient
inner product $\langle u, v \rangle = \int_0^l u'(z)\,v'(z)\,dz$ and norm
$\|u\| = \|u'\|_{L^2(0, l)}$. -/
@[ext]
structure DirichletH10Space (l : ℝ) where
  /-- Underlying element of `W^{1,2}_0(0, l)`. -/
  toW1p0 : W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2

instance instAddCommGroupDirichletH10Space (l : ℝ) : AddCommGroup (DirichletH10Space l) where
  add x y := ⟨x.toW1p0 + y.toW1p0⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toW1p0⟩
  sub x y := ⟨x.toW1p0 - y.toW1p0⟩
  nsmul n x := ⟨n • x.toW1p0⟩
  zsmul n x := ⟨n • x.toW1p0⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' _ _ := by ext1; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext1; exact SubNegMonoid.zsmul_neg' _ _

instance instModuleDirichletH10Space (l : ℝ) : Module ℝ (DirichletH10Space l) where
  smul c x := ⟨c • x.toW1p0⟩
  one_smul _ := by ext1; exact one_smul ℝ _
  mul_smul _ _ _ := by ext1; exact mul_smul _ _ _
  smul_zero _ := by ext1; exact smul_zero _
  smul_add _ _ _ := by ext1; exact smul_add _ _ _
  add_smul _ _ _ := by ext1; exact add_smul _ _ _
  zero_smul _ := by ext1; exact zero_smul ℝ _

@[simp]
theorem toW1p0_zero (l : ℝ) : (0 : DirichletH10Space l).toW1p0 = 0 := rfl

@[simp]
theorem toW1p0_add {l : ℝ} (x y : DirichletH10Space l) :
    (x + y).toW1p0 = x.toW1p0 + y.toW1p0 := rfl

@[simp]
theorem toW1p0_neg {l : ℝ} (x : DirichletH10Space l) :
    (-x).toW1p0 = -x.toW1p0 := rfl

@[simp]
theorem toW1p0_sub {l : ℝ} (x y : DirichletH10Space l) :
    (x - y).toW1p0 = x.toW1p0 - y.toW1p0 := rfl

@[simp]
theorem toW1p0_smul {l : ℝ} (c : ℝ) (x : DirichletH10Space l) :
    (c • x).toW1p0 = c • x.toW1p0 := rfl

/-- Local inner product core on `DirichletH10Space l` via `L²`-gradient pairing. -/
@[instance_reducible]
local instance instCoreDirichletH10Space (l : ℝ) :
    InnerProductSpace.Core ℝ (DirichletH10Space l) where
  inner x y :=
    ⟪W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2),
      W1p.gradient (y.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)⟫_ℝ
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact real_inner_comm _ _
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact real_inner_self_nonneg
  definite x hx := by
    have hnorm : ‖W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hx
    have hg0 : W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hv0 : W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = 0 := by
      rcases lt_or_ge 0 l with hl | hl
      · have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl x.toW1p0.property
        have hw := W1p.integral_value_sq_le_wirtinger hl
          (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) htr
        have hgrad_int : ∫ z in (0 : ℝ)..l,
            W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z ^ 2 = 0 := by
          rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
          have hzero_ae :
              (fun z ↦ W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z ^ 2)
                =ᵐ[volume.restrict (Ioo 0 l)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hg0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 l))] with z hz
            simp only [Pi.zero_apply] at hz
            rw [hz, zero_pow two_ne_zero]
          rw [integral_congr_ae hzero_ae, MeasureTheory.integral_zero]
        rw [hgrad_int, mul_zero] at hw
        have hval_sq : ‖W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 =
            ∫ z in (0 : ℝ)..l,
              W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z ^ 2 := by
          rw [← W1p.integral_value_sq_eq_norm_value_sq,
            intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
          simp only [Opens.coe_mk]
        have hnorm0 : ‖W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ = 0 := by
          nlinarith [norm_nonneg (W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2))]
        exact norm_eq_zero.mp hnorm0
      · apply Lp.ext
        have hbot : ae (volume.restrict ((⟨Ioo 0 l, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) = ⊥ :=
          ae_eq_bot.mpr (by
            change volume.restrict (Ioo 0 l) = 0
            rw [Ioo_eq_empty_of_le hl, Measure.restrict_empty])
        rw [Filter.EventuallyEq, hbot]
        exact Filter.eventually_bot
    ext1
    apply Subtype.ext
    change (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = 0
    exact W1p.ext (hv0.trans (map_zero _).symm)
      (hg0.trans (map_zero _).symm)
  add_left x y z := by
    have hadd :
        W1p.gradient ((x + y).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) =
          W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) +
            W1p.gradient (y.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) := by
      rw [toW1p0_add, Submodule.coe_add, map_add]
    rw [hadd, inner_add_left]
  smul_left x y r := by
    have hsm :
        W1p.gradient ((r • x).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) =
          r • W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) := by
      rw [toW1p0_smul, SetLike.val_smul, map_smul]
    rw [hsm, inner_smul_left, starRingEnd_apply, star_trivial]

instance instNormedAddCommGroupDirichletH10Space (l : ℝ) :
    NormedAddCommGroup (DirichletH10Space l) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance instInnerProductSpaceDirichletH10Space (l : ℝ) :
    InnerProductSpace ℝ (DirichletH10Space l) :=
  InnerProductSpace.ofCore (instCoreDirichletH10Space l).toCore

/-- Inner product on `DirichletH10Space l` equals the `L²(0, l)` inner product of weak
gradients. -/
theorem inner_dirichletH10Space_eq {l : ℝ} (x y : DirichletH10Space l) :
    ⟪x, y⟫_ℝ =
      ⟪W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2),
        W1p.gradient (y.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)⟫_ℝ :=
  rfl

/-- Norm on `DirichletH10Space l` equals the `L²(0, l)` norm of the weak gradient. -/
theorem norm_dirichletH10Space_eq {l : ℝ} (x : DirichletH10Space l) :
    ‖x‖ = ‖W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
    RCLike.re_to_real, inner_dirichletH10Space_eq, real_inner_self_eq_norm_sq]

/-- Integral formula `‖x‖ ^ 2 = ∫ z in 0..l, (x'(z)) ^ 2` for `0 ≤ l`. -/
theorem norm_dirichletH10Space_sq_eq_integral {l : ℝ} (hl : 0 ≤ l) (x : DirichletH10Space l) :
    ‖x‖ ^ 2 =
      ∫ z in (0 : ℝ)..l,
        W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z ^ 2 := by
  rw [norm_dirichletH10Space_eq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    intervalIntegral.integral_of_le hl, integral_Ioc_eq_integral_Ioo]
  simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs]

section W1p0Equivalence

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma norm_value_w1p0_le_dirichlet (l : ℝ) (x : DirichletH10Space l) :
    ‖W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ≤ (|l| / Real.pi) * ‖x‖ := by
  rcases lt_or_ge 0 l with hl | hl
  · have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl x.toW1p0.property
    have hw := W1p.integral_value_sq_le_wirtinger hl
      (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) htr
    have hval_sq : ‖W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 =
        ∫ z in (0 : ℝ)..l,
          W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z ^ 2 := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq,
        intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
      simp only [Opens.coe_mk]
    have hgrad_sq : ‖x‖ ^ 2 = ∫ z in (0 : ℝ)..l,
        W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z ^ 2 :=
      norm_dirichletH10Space_sq_eq_integral hl.le x
    rw [← hval_sq, ← hgrad_sq, sub_zero] at hw
    rw [abs_of_pos hl]
    have hsq : ‖W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
        ((l / Real.pi) * ‖x‖) ^ 2 := by
      rw [mul_pow]; exact hw
    exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg hl.le Real.pi_pos.le) (norm_nonneg x))
  · have hv0 : W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = 0 := by
      apply Lp.ext
      have hbot : ae (volume.restrict ((⟨Ioo 0 l, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) = ⊥ :=
        ae_eq_bot.mpr (by
          change volume.restrict (Ioo 0 l) = 0
          rw [Ioo_eq_empty_of_le hl, Measure.restrict_empty])
      rw [Filter.EventuallyEq, hbot]
      exact Filter.eventually_bot
    rw [hv0, norm_zero]
    exact mul_nonneg (div_nonneg (abs_nonneg l) Real.pi_pos.le) (norm_nonneg x)

/-- Continuous linear equivalence between `DirichletH10Space l` and
`W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2`. -/
@[expose]
def toW1p0Equiv {l : ℝ} :
    DirichletH10Space l ≃L[ℝ] W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 :=
  let f : DirichletH10Space l →L[ℝ] W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 :=
    ({ toFun := fun x ↦ x.toW1p0
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
        DirichletH10Space l →ₗ[ℝ] W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2).mkContinuous
      (Real.sqrt ((|l| / Real.pi) ^ 2 + 1)) fun x ↦ by
        have hsq : ‖x.toW1p0‖ ^ 2 ≤ (Real.sqrt ((|l| / Real.pi) ^ 2 + 1) * ‖x‖) ^ 2 := by
          have hdecomp : ‖x.toW1p0‖ ^ 2 =
              ‖W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 + ‖x‖ ^ 2 := by
            change ‖(x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 = _
            rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, norm_dirichletH10Space_eq]
          have hval : ‖W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
              (|l| / Real.pi) ^ 2 * ‖x‖ ^ 2 := by
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
              (norm_value_w1p0_le_dirichlet l x) 2
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          linarith
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  let g : W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 →L[ℝ] DirichletH10Space l :=
    ({ toFun := fun u ↦ ⟨u⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
        W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 →ₗ[ℝ] DirichletH10Space l).mkContinuous 1 fun u ↦ by
      rw [one_mul]
      change ‖({ toW1p0 := u } : DirichletH10Space l)‖ ≤
        ‖(u : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖
      rw [norm_dirichletH10Space_eq]
      exact W1p.norm_gradient_le _
  ContinuousLinearEquiv.ofContinuousLinearMap f g (ContinuousLinearMap.ext fun _ ↦ rfl)
    (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Forward application of `toW1p0Equiv`. -/
theorem toW1p0Equiv_apply {l : ℝ} (x : DirichletH10Space l) :
    toW1p0Equiv x = x.toW1p0 :=
  rfl

/-- Inverse application of `toW1p0Equiv`. -/
theorem toW1p0Equiv_symm_apply {l : ℝ} (u : W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) :
    (toW1p0Equiv (l := l)).symm u = ⟨u⟩ :=
  rfl

/-- Hilbert completeness of `DirichletH10Space l`. -/
instance instCompleteSpaceDirichletH10Space (l : ℝ) : CompleteSpace (DirichletH10Space l) :=
  (completeSpace_iff_isComplete_range
    (toW1p0Equiv (l := l)).isUniformEmbedding.isUniformInducing).mpr <| by
      rw [(toW1p0Equiv (l := l)).surjective.range_eq]
      exact isComplete_univ

/-- Continuous embedding `DirichletH10Space l →L[ℝ] L²(0, l)`. -/
def dirichletH10ToL2L (l : ℝ) :
    DirichletH10Space l →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 l)) :=
  W1p0.valueL.comp toW1p0Equiv.toContinuousLinearMap

@[simp]
theorem dirichletH10ToL2L_apply (l : ℝ) (x : DirichletH10Space l) :
    dirichletH10ToL2L l x = W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) := by
  change W1p0.valueL (toW1p0Equiv x) = _
  rw [toW1p0Equiv_apply, W1p0.valueL_apply]

/-- Continuous embedding `DirichletH10Space l →L[ℝ] C([0, l], ℝ)` for `0 < l`. -/
def dirichletH10RepL {l : ℝ} (hl : 0 < l) :
    DirichletH10Space l →L[ℝ] C(Icc 0 l, ℝ) :=
  (W1p.intervalRepresentativeL hl).comp
    ((w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2).toSubmodule.subtypeL.comp
      toW1p0Equiv.toContinuousLinearMap)

/-- Evaluation formula for `dirichletH10RepL`. -/
theorem dirichletH10RepL_apply {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l) :
    dirichletH10RepL hl x =
      W1p.intervalRepresentativeL hl (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) := by
  change W1p.intervalRepresentativeL hl
      ((w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2).toSubmodule.subtypeL (toW1p0Equiv x)) = _
  rw [toW1p0Equiv_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]

end W1p0Equivalence

/-- Almost everywhere on `(0, l)`, `dirichletH10ToL2L l x` agrees with the continuous
representative `dirichletH10RepL hl x`. -/
theorem dirichletH10ToL2L_ae_eq_dirichletH10RepL {l : ℝ} (hl : 0 < l)
    (x : DirichletH10Space l) :
    (dirichletH10ToL2L l x : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
      fun z ↦ dirichletH10RepL hl x (projIcc 0 l hl.le z) := by
  simp only [dirichletH10ToL2L_apply, dirichletH10RepL_apply]
  exact W1p.value_ae_eq_intervalRepresentativeL hl _

@[simp]
theorem dirichletH10RepL_zero {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l) :
    dirichletH10RepL hl x ⟨0, left_mem_Icc.mpr hl.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl x.toW1p0.property
  simpa [dirichletH10RepL_apply, W1p.intervalTraceL_apply] using congrArg Prod.fst htr

@[simp]
theorem dirichletH10RepL_length {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l) :
    dirichletH10RepL hl x ⟨l, right_mem_Icc.mpr hl.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl x.toW1p0.property
  simpa [dirichletH10RepL_apply, W1p.intervalTraceL_apply] using congrArg Prod.snd htr

/-- Sharp 1st-order Dirichlet Wirtinger/Friedrichs inequality in integral form for
`x : DirichletH10Space l` (`0 < l`). -/
theorem integral_sq_dirichletH10ToL2L_le {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l) :
    ∫ z in (0 : ℝ)..l, (dirichletH10ToL2L l x z) ^ 2 ≤ (l / Real.pi) ^ 2 * ‖x‖ ^ 2 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl x.toW1p0.property
  have hw := W1p.integral_value_sq_le_wirtinger hl
    (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) htr
  rw [sub_zero, ← norm_dirichletH10Space_sq_eq_integral hl.le x] at hw
  simpa only [dirichletH10ToL2L_apply] using hw

/-- Sharp 1st-order Dirichlet Wirtinger/Friedrichs inequality on `DirichletH10Space l` (`0 < l`):
`‖dirichletH10ToL2L l x‖ ≤ (l / π) * ‖x‖`. -/
theorem norm_dirichletH10ToL2L_le {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l) :
    ‖dirichletH10ToL2L l x‖ ≤ (l / Real.pi) * ‖x‖ := by
  simpa only [dirichletH10ToL2L_apply, abs_of_pos hl] using norm_value_w1p0_le_dirichlet l x

/-- Sharp pointwise $L^\infty([0, l])$ estimate for `DirichletH10Space l` (`0 < l`):
`|dirichletH10RepL hl x z| ≤ √(min z (l - z)) * ‖x‖`. -/
theorem abs_dirichletH10RepL_le_sqrt_min {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l)
    (z : Icc 0 l) : |dirichletH10RepL hl x z| ≤ Real.sqrt (min z.val (l - z.val)) * ‖x‖ := by
  let u : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 := x.toW1p0
  have hg2_l : IntervalIntegrable (fun r ↦ W1p.gradient u r ^ 2) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 (by
      change Integrable (fun r ↦ W1p.gradient u r ^ 2) (volume.restrict (Ioo 0 l))
      simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (W1p.gradient u)).norm.integrable_sq)
  have hnorm_sq : ∫ r in (0 : ℝ)..l, W1p.gradient u r ^ 2 = ‖x‖ ^ 2 :=
    (norm_dirichletH10Space_sq_eq_integral hl.le x).symm
  have hleft : |dirichletH10RepL hl x z| ≤ Real.sqrt z.val * ‖x‖ := by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hl u
      ⟨0, left_mem_Icc.mpr hl.le⟩ z
    have hz0 : W1p.intervalRepresentativeL hl u ⟨0, left_mem_Icc.mpr hl.le⟩ = 0 := by
      simpa [dirichletH10RepL_apply] using dirichletH10RepL_zero hl x
    rw [hz0, sub_zero] at hftc
    have hrep : dirichletH10RepL hl x z = ∫ r in (0 : ℝ)..z.val, W1p.gradient u r := by
      simpa [dirichletH10RepL_apply] using hftc.symm
    have hg2_z : IntervalIntegrable (fun r ↦ |W1p.gradient u r| ^ 2) volume 0 z.val := by
      have hsub : uIcc (0 : ℝ) z.val ⊆ uIcc 0 l := by
        rw [uIcc_of_le z.property.1, uIcc_of_le hl.le]
        exact Icc_subset_Icc_right z.property.2
      simpa only [sq_abs] using hg2_l.mono_set hsub
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq z.property.1 hg2_z
    rw [sub_zero] at hcs
    have hmono_int : ∫ r in (0 : ℝ)..z.val, |W1p.gradient u r| ^ 2 ≤
        ∫ r in (0 : ℝ)..l, W1p.gradient u r ^ 2 := by
      simpa only [sq_abs] using intervalIntegral.integral_mono_interval le_rfl z.property.1
          z.property.2
        (ae_of_all _ fun _ ↦ sq_nonneg _) hg2_l
    rw [hrep]
    calc |∫ r in (0 : ℝ)..z.val, W1p.gradient u r|
        ≤ ∫ r in (0 : ℝ)..z.val, |W1p.gradient u r| :=
          intervalIntegral.abs_integral_le_integral_abs z.property.1
      _ ≤ Real.sqrt z.val * Real.sqrt (∫ r in (0 : ℝ)..z.val, |W1p.gradient u r| ^ 2) := hcs
      _ ≤ Real.sqrt z.val * Real.sqrt (‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnorm_sq ▸ hmono_int)) (Real.sqrt_nonneg _)
      _ = Real.sqrt z.val * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  have hright : |dirichletH10RepL hl x z| ≤ Real.sqrt (l - z.val) * ‖x‖ := by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hl u
      z ⟨l, right_mem_Icc.mpr hl.le⟩
    have hzl : W1p.intervalRepresentativeL hl u ⟨l, right_mem_Icc.mpr hl.le⟩ = 0 := by
      simpa [dirichletH10RepL_apply] using dirichletH10RepL_length hl x
    rw [hzl, zero_sub] at hftc
    have hrep : dirichletH10RepL hl x z = -∫ r in z.val..l, W1p.gradient u r := by
      rw [dirichletH10RepL_apply]
      linarith [hftc]
    have hg2_z : IntervalIntegrable (fun r ↦ |W1p.gradient u r| ^ 2) volume z.val l := by
      have hsub : uIcc z.val l ⊆ uIcc 0 l := by
        rw [uIcc_of_le z.property.2, uIcc_of_le hl.le]
        exact Icc_subset_Icc_left z.property.1
      simpa only [sq_abs] using hg2_l.mono_set hsub
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq z.property.2 hg2_z
    have hmono_int : ∫ r in z.val..l, |W1p.gradient u r| ^ 2 ≤
        ∫ r in (0 : ℝ)..l, W1p.gradient u r ^ 2 := by
      simpa only [sq_abs] using intervalIntegral.integral_mono_interval z.property.1 z.property.2
          le_rfl
        (ae_of_all _ fun _ ↦ sq_nonneg _) hg2_l
    rw [hrep, abs_neg]
    calc |∫ r in z.val..l, W1p.gradient u r|
        ≤ ∫ r in z.val..l, |W1p.gradient u r| :=
          intervalIntegral.abs_integral_le_integral_abs z.property.2
      _ ≤ Real.sqrt (l - z.val) * Real.sqrt (∫ r in z.val..l, |W1p.gradient u r| ^ 2) := hcs
      _ ≤ Real.sqrt (l - z.val) * Real.sqrt (‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnorm_sq ▸ hmono_int)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (l - z.val) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  rcases le_total z.val (l - z.val) with hmin | hmin
  · rwa [min_eq_left hmin]
  · rwa [min_eq_right hmin]

/-- Pointwise $L^\infty([0, l])$ embedding for `DirichletH10Space l` (`0 < l`):
`|dirichletH10RepL hl x z| ≤ √l * ‖x‖`. -/
theorem abs_dirichletH10RepL_le {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l)
    (z : Icc 0 l) : |dirichletH10RepL hl x z| ≤ Real.sqrt l * ‖x‖ := by
  have hle : min z.val (l - z.val) ≤ l := (min_le_left _ _).trans z.property.2
  exact (abs_dirichletH10RepL_le_sqrt_min hl x z).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg x))

/-- Uniform norm bound `‖dirichletH10RepL hl x‖ ≤ √l * ‖x‖` for `0 < l`. -/
theorem norm_dirichletH10RepL_le {l : ℝ} (hl : 0 < l) (x : DirichletH10Space l) :
    ‖dirichletH10RepL hl x‖ ≤ Real.sqrt l * ‖x‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg l) (norm_nonneg x))).mpr fun z ↦
    (Real.norm_eq_abs _).trans_le (abs_dirichletH10RepL_le hl x z)

/-- Canonical constructor embedding a classical `C¹([0, l])` function vanishing at `0` and `l`
into `DirichletH10Space l` (`0 < l`). -/
theorem ofContDiffOnDirichletH10 {l : ℝ} (hl : 0 < l) {h : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 h (Icc 0 l)) (h0 : h 0 = 0) (hl0 : h l = 0) :
    ∃ x : DirichletH10Space l,
      (W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 l)] h ∧
      (W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 l)] deriv h ∧
      ∀ z : Icc 0 l, dirichletH10RepL hl x z = h z.val := by
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_of_contDiffOn_Icc hl hc
  have htr : W1p.intervalTraceL hl u = 0 := by
    rw [W1p.intervalTraceL_apply]
    ext
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl u hc.continuousOn hu_val
        (left_mem_Icc.mpr hl.le), h0]
      rfl
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl u hc.continuousOn hu_val
        (right_mem_Icc.mpr hl.le), hl0]
      rfl
  have hu_mem : u ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 :=
    (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero ENNReal.ofNat_ne_top hl u).mpr htr
  refine ⟨⟨⟨u, hu_mem⟩⟩, hu_val, hu_grad, fun z ↦ ?_⟩
  rw [dirichletH10RepL_apply]
  exact W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl u hc.continuousOn hu_val z.property

private lemma exists_compContDiffDirichletH10 {l : ℝ} (hl : 0 < l) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : Φ 0 = 0) (x : DirichletH10Space l) :
    ∃ y : DirichletH10Space l,
      (∀ z : Icc 0 l, dirichletH10RepL hl y z = Φ (dirichletH10RepL hl x z)) ∧
      (W1p.gradient (y.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦
          deriv Φ (dirichletH10RepL hl x (projIcc 0 l hl.le z)) *
            W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z := by
  let u : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 := x.toW1p0
  let w₀ : ℝ → ℝ := fun z ↦ W1p.intervalRepresentativeL hl u (projIcc 0 l hl.le z)
  let f : ℝ → ℝ := fun z ↦ Φ (w₀ z)
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ 0 l :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hl u
  have hf_ac : AbsolutelyContinuousOnInterval f 0 l :=
    hw₀_ac.comp_of_contDiffAt fun _ _ ↦ hΦ.contDiffAt
  have hw₀_cont : Continuous w₀ :=
    (W1p.intervalRepresentativeL hl u).continuous.comp continuous_projIcc
  have hf_cont : Continuous f := hΦ.continuous.comp hw₀_cont
  have hderiv_ae : deriv f =ᵐ[volume.restrict (Ioo 0 l)]
      fun z ↦ deriv Φ (w₀ z) * W1p.gradient u z := by
    have hae := W1p.ae_hasDerivAt_intervalRepresentativeL hl u
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with z hz hzI
    have hdw₀ : HasDerivAt w₀ (W1p.gradient u z) z :=
      hz (uIoc_of_le hl.le ▸ Ioo_subset_Ioc_self hzI)
    have hdΦ : HasDerivAt Φ (deriv Φ (w₀ z)) (w₀ z) :=
      (hΦ.differentiable one_ne_zero (w₀ z)).hasDerivAt
    exact (hdΦ.comp z hdw₀).deriv
  let g : ℝ → ℝ := fun z ↦ deriv Φ (w₀ z) * W1p.gradient u z
  have hderivΦ_cont : Continuous (fun z ↦ deriv Φ (w₀ z)) :=
    (hΦ.continuous_deriv le_rfl).comp hw₀_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hderivΦ_cont.continuousOn : ContinuousOn (fun z ↦ deriv Φ (w₀ z)) (Icc 0 l))
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo 0 l)) := by
    refine ((Lp.memLp (W1p.gradient u)).const_mul (max M 0)).mono ?_ ?_
    · exact (hderivΦ_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        (Lp.aestronglyMeasurable _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hzI
      have hzIcc : z ∈ Icc 0 l := Ioo_subset_Icc_self hzI
      have hMz : ‖deriv Φ (w₀ z)‖ ≤ max M 0 := (hM z hzIcc).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (le_max_right M 0)]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le hMz) (abs_nonneg _)
  have hdf_memLp : MemLp (deriv f) 2 (volume.restrict (Ioo 0 l)) :=
    hg_memLp.ae_eq hderiv_ae.symm
  obtain ⟨uΦ, huΦ_val, huΦ_grad⟩ := hf_ac.exists_w1p_value_gradient_ae_eq hdf_memLp
  have htr : W1p.intervalTraceL hl uΦ = 0 := by
    rw [W1p.intervalTraceL_apply]
    ext
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl uΦ hf_cont.continuousOn huΦ_val
        (left_mem_Icc.mpr hl.le)]
      have hw0 : w₀ 0 = 0 := by
        simpa [w₀, projIcc_of_mem hl.le (left_mem_Icc.mpr hl.le),
          dirichletH10RepL_apply] using dirichletH10RepL_zero hl x
      simp [f, hw0, hΦ0]
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl uΦ hf_cont.continuousOn huΦ_val
        (right_mem_Icc.mpr hl.le)]
      have hwl : w₀ l = 0 := by
        simpa [w₀, projIcc_of_mem hl.le (right_mem_Icc.mpr hl.le),
          dirichletH10RepL_apply] using dirichletH10RepL_length hl x
      simp [f, hwl, hΦ0]
  have huΦ_mem : uΦ ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 :=
    (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero ENNReal.ofNat_ne_top hl uΦ).mpr htr
  refine ⟨⟨⟨uΦ, huΦ_mem⟩⟩, fun z ↦ ?_, ?_⟩
  · rw [dirichletH10RepL_apply,
      W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl uΦ hf_cont.continuousOn huΦ_val
          z.property]
    dsimp only [f, w₀, u]
    rw [projIcc_of_mem hl.le z.property, dirichletH10RepL_apply]
  · refine huΦ_grad.trans ?_
    filter_upwards [hderiv_ae] with z hz
    simpa only [dirichletH10RepL_apply, u] using hz

/-- Composition of `x : DirichletH10Space l` (`0 < l`) with `Φ ∈ C¹(ℝ)` satisfying `Φ 0 = 0`
as an element of `DirichletH10Space l`. -/
def compContDiffDirichletH10 {l : ℝ} (hl : 0 < l) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ0 : Φ 0 = 0) (x : DirichletH10Space l) : DirichletH10Space l :=
  (exists_compContDiffDirichletH10 hl hΦ hΦ0 x).choose

/-- Continuous representative of `compContDiffDirichletH10 hl hΦ hΦ0 x` is `Φ ∘ rep(x)`. -/
theorem dirichletH10RepL_compContDiffDirichletH10 {l : ℝ} (hl : 0 < l) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : Φ 0 = 0) (x : DirichletH10Space l) (z : Icc 0 l) :
    dirichletH10RepL hl (compContDiffDirichletH10 hl hΦ hΦ0 x) z =
      Φ (dirichletH10RepL hl x z) :=
  (exists_compContDiffDirichletH10 hl hΦ hΦ0 x).choose_spec.1 z

/-- Almost-everywhere `L²(0, l)` value of `compContDiffDirichletH10 hl hΦ hΦ0 x` is `Φ ∘ x`. -/
theorem dirichletH10ToL2L_compContDiffDirichletH10_ae {l : ℝ} (hl : 0 < l) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : Φ 0 = 0) (x : DirichletH10Space l) :
    (dirichletH10ToL2L l (compContDiffDirichletH10 hl hΦ hΦ0 x) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦ Φ (dirichletH10ToL2L l x z) := by
  filter_upwards [dirichletH10ToL2L_ae_eq_dirichletH10RepL hl
      (compContDiffDirichletH10 hl hΦ hΦ0 x),
    dirichletH10ToL2L_ae_eq_dirichletH10RepL hl x] with z hzy hzx
  rw [hzy, dirichletH10RepL_compContDiffDirichletH10, hzx]

/-- Weak derivative of `compContDiffDirichletH10 hl hΦ hΦ0 x` is `(Φ' ∘ rep(x)) * x'`. -/
theorem gradient_compContDiffDirichletH10_ae {l : ℝ} (hl : 0 < l) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : Φ 0 = 0) (x : DirichletH10Space l) :
    (W1p.gradient ((compContDiffDirichletH10 hl hΦ hΦ0 x).toW1p0 :
        W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦
        deriv Φ (dirichletH10RepL hl x (projIcc 0 l hl.le z)) *
          W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z :=
  (exists_compContDiffDirichletH10 hl hΦ hΦ0 x).choose_spec.2

private lemma exists_mulContDiffDirichletH10 {l : ℝ} (hl : 0 < l) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Icc 0 l)) (x : DirichletH10Space l) :
    ∃ y : DirichletH10Space l,
      (∀ z : Icc 0 l, dirichletH10RepL hl y z = α z.val * dirichletH10RepL hl x z) ∧
      (W1p.gradient (y.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦
          deriv α z * dirichletH10RepL hl x (projIcc 0 l hl.le z) +
            α z * W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z := by
  let u : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 := x.toW1p0
  let w₀ : ℝ → ℝ := fun z ↦ W1p.intervalRepresentativeL hl u (projIcc 0 l hl.le z)
  let f : ℝ → ℝ := fun z ↦ α z * w₀ z
  have hα_ac : AbsolutelyContinuousOnInterval α 0 l := by
    rw [← uIcc_of_le hl.le] at hα
    exact hα.absolutelyContinuousOnInterval
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ 0 l :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hl u
  have hf_ac : AbsolutelyContinuousOnInterval f 0 l :=
    hα_ac.fun_mul hw₀_ac
  have hw₀_cont : Continuous w₀ :=
    (W1p.intervalRepresentativeL hl u).continuous.comp continuous_projIcc
  have hf_cont : ContinuousOn f (Icc 0 l) :=
    hα.continuousOn.mul hw₀_cont.continuousOn
  have hderiv_ae : deriv f =ᵐ[volume.restrict (Ioo 0 l)]
      fun z ↦ deriv α z * w₀ z + α z * W1p.gradient u z := by
    have hae := W1p.ae_hasDerivAt_intervalRepresentativeL hl u
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with z hz hzI
    have hdw₀ : HasDerivAt w₀ (W1p.gradient u z) z :=
      hz (uIoc_of_le hl.le ▸ Ioo_subset_Ioc_self hzI)
    have hda : DifferentiableAt ℝ α z :=
      (hα.contDiffAt (Icc_mem_nhds hzI.1 hzI.2)).differentiableAt one_ne_zero
    exact (hda.hasDerivAt.mul hdw₀).deriv
  let dα : ℝ → ℝ := derivWithin α (Icc 0 l)
  have hdα_cont : ContinuousOn dα (Icc 0 l) :=
    hα.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl
  have hdα_ae : deriv α =ᵐ[volume.restrict (Ioo 0 l)] dα := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hzI
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hzI.1 hzI.2)).symm
  obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα.continuousOn
  have h1_memLp : MemLp (fun z ↦ dα z * w₀ z) 2 (volume.restrict (Ioo 0 l)) :=
    ((hdα_cont.mul hw₀_cont.continuousOn :
      ContinuousOn (fun z ↦ dα z * w₀ z) (Icc 0 l)).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
  have h2_memLp : MemLp (fun z ↦ α z * W1p.gradient u z) 2 (volume.restrict (Ioo 0 l)) := by
    refine ((Lp.memLp (W1p.gradient u)).const_mul (max Mα 0)).mono ?_ ?_
    · exact ((hα.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).mul (Lp.aestronglyMeasurable _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hzI
      have hzIcc := Ioo_subset_Icc_self hzI
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right Mα 0)]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _).symm.trans_le ((hMα z hzIcc).trans (le_max_left _ _)))
        (abs_nonneg _)
  have hg_memLp : MemLp (fun z ↦ deriv α z * w₀ z + α z * W1p.gradient u z) 2
      (volume.restrict (Ioo 0 l)) := by
    refine (h1_memLp.add h2_memLp).ae_eq ?_
    filter_upwards [hdα_ae] with z hz
    simp only [Pi.add_apply, hz]
  have hdf_memLp : MemLp (deriv f) 2 (volume.restrict (Ioo 0 l)) :=
    hg_memLp.ae_eq hderiv_ae.symm
  obtain ⟨uα, huα_val, huα_grad⟩ := hf_ac.exists_w1p_value_gradient_ae_eq hdf_memLp
  have htr : W1p.intervalTraceL hl uα = 0 := by
    rw [W1p.intervalTraceL_apply]
    ext
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl uα hf_cont huα_val
        (left_mem_Icc.mpr hl.le)]
      have hw0 : w₀ 0 = 0 := by
        simpa [w₀, projIcc_of_mem hl.le (left_mem_Icc.mpr hl.le),
          dirichletH10RepL_apply] using dirichletH10RepL_zero hl x
      simp [f, hw0]
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl uα hf_cont huα_val
        (right_mem_Icc.mpr hl.le)]
      have hwl : w₀ l = 0 := by
        simpa [w₀, projIcc_of_mem hl.le (right_mem_Icc.mpr hl.le),
          dirichletH10RepL_apply] using dirichletH10RepL_length hl x
      simp [f, hwl]
  have huα_mem : uα ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 :=
    (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero ENNReal.ofNat_ne_top hl uα).mpr htr
  refine ⟨⟨⟨uα, huα_mem⟩⟩, fun z ↦ ?_, ?_⟩
  · rw [dirichletH10RepL_apply,
      W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl uα hf_cont huα_val z.property]
    dsimp only [f, w₀, u]
    rw [projIcc_of_mem hl.le z.property, dirichletH10RepL_apply]
  · refine huα_grad.trans ?_
    filter_upwards [hderiv_ae] with z hz
    simpa only [dirichletH10RepL_apply, u] using hz

/-- Pointwise multiplication of `x : DirichletH10Space l` (`0 < l`) by `α ∈ C¹([0, l])` as an
element of `DirichletH10Space l`. -/
def mulContDiffDirichletH10 {l : ℝ} (hl : 0 < l) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Icc 0 l)) (x : DirichletH10Space l) : DirichletH10Space l :=
  (exists_mulContDiffDirichletH10 hl hα x).choose

/-- Continuous representative of `mulContDiffDirichletH10 hl hα x` is `z ↦ α z * rep(x) z`. -/
theorem dirichletH10RepL_mulContDiffDirichletH10 {l : ℝ} (hl : 0 < l) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Icc 0 l)) (x : DirichletH10Space l) (z : Icc 0 l) :
    dirichletH10RepL hl (mulContDiffDirichletH10 hl hα x) z =
      α z.val * dirichletH10RepL hl x z :=
  (exists_mulContDiffDirichletH10 hl hα x).choose_spec.1 z

/-- Almost-everywhere `L²(0, l)` value of `mulContDiffDirichletH10 hl hα x` is `α * x`. -/
theorem dirichletH10ToL2L_mulContDiffDirichletH10_ae {l : ℝ} (hl : 0 < l) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Icc 0 l)) (x : DirichletH10Space l) :
    (dirichletH10ToL2L l (mulContDiffDirichletH10 hl hα x) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦ α z * dirichletH10ToL2L l x z := by
  filter_upwards [dirichletH10ToL2L_ae_eq_dirichletH10RepL hl
      (mulContDiffDirichletH10 hl hα x),
    dirichletH10ToL2L_ae_eq_dirichletH10RepL hl x,
    ae_restrict_mem measurableSet_Ioo] with z hzy hzx hzI
  rw [hzy, projIcc_of_mem hl.le (Ioo_subset_Icc_self hzI),
    dirichletH10RepL_mulContDiffDirichletH10]
  have hp : projIcc 0 l hl.le z = ⟨z, Ioo_subset_Icc_self hzI⟩ :=
    projIcc_of_mem hl.le (Ioo_subset_Icc_self hzI)
  rw [hzx, hp]

/-- Weak derivative of `mulContDiffDirichletH10 hl hα x` is `α' * x + α * x'`. -/
theorem gradient_mulContDiffDirichletH10_ae {l : ℝ} (hl : 0 < l) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α (Icc 0 l)) (x : DirichletH10Space l) :
    (W1p.gradient ((mulContDiffDirichletH10 hl hα x).toW1p0 :
        W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦
        deriv α z * dirichletH10RepL hl x (projIcc 0 l hl.le z) +
          α z * W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z :=
  (exists_mulContDiffDirichletH10 hl hα x).choose_spec.2

end DirichletH10

/-! ### 2. `W^{2,2}(0, l) ∩ H₀¹(0, l)` Regularity, Integration by Parts, and Norm Derivative -/

section SecondOrderIBP

local instance instIsFiniteMeasureIooSecondOrderIBP (l : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo 0 l, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- **Zero-mean Neumann Wirtinger inequality on `H¹(0, l)`**:
for `0 < l` and `g ∈ H¹(0, l)` with `∫ z in 0..l, g z = 0`,
`∫ z in 0..l, (g z)^2 ≤ (l / π)^2 * ∫ z in 0..l, (g' z)^2`. -/
theorem w1p_integral_sq_le_wirtinger_of_integral_zero {l : ℝ} (hl : 0 < l)
    (g : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)
    (hg : ∫ z in (0 : ℝ)..l, (W1p.value g : ℝ → ℝ) z = 0) :
    ∫ z in (0 : ℝ)..l, W1p.value g z ^ 2 ≤
      (l / Real.pi) ^ 2 * ∫ z in (0 : ℝ)..l, W1p.gradient g z ^ 2 := by
  simpa using
    W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq hl g (c := 0) (by simpa using hg)

/-- **Second-order Friedrichs--Wirtinger bound on `W^{2,2}(0, l) ∩ H₀¹(0, l)`**:
for `0 < l` and `w ∈ W^{2,2}(0, l)` with `Wkp.lowerOrder 1 w ∈ H₀¹(0, l)`,
`∫ z in 0..l, (w'(z))^2 ≤ (l / π)^2 * ∫ z in 0..l, (w''(z))^2`. -/
theorem wkp_dirichlet_second_deriv_friedrichs {l : ℝ} (hl : 0 < l)
    (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) :
    ∫ z in (0 : ℝ)..l, W1p.gradient (Wkp.lowerOrder 1 w) z ^ 2 ≤
      (l / Real.pi) ^ 2 * ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2 := by
  let dw := Wkp.derivW1pL 0 l 2 w
  have hwirt := W1p.integral_sub_average_sq_le_wirtinger hl dw
  have hmean0 : (⨍ y in (0 : ℝ)..l, (W1p.value dw : ℝ → ℝ) y) = 0 := by
    rw [interval_average_eq]
    dsimp only [dw]
    rw [Wkp.value_derivW1pL w,
      W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule hl.le hw0, smul_zero]
  have hL : ∫ z in (0 : ℝ)..l,
        (W1p.value dw z - ⨍ y in (0 : ℝ)..l, (W1p.value dw : ℝ → ℝ) y) ^ 2 =
      ∫ z in (0 : ℝ)..l, W1p.gradient (Wkp.lowerOrder 1 w) z ^ 2 := by
    rw [hmean0]
    dsimp only [dw]
    simp only [sub_zero, Wkp.value_derivW1pL w]
  have hR : ∫ z in (0 : ℝ)..l, W1p.gradient dw z ^ 2 =
      ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2 := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((Wkp.gradient_derivW1pL_ae w).mono fun _ hz ↦ congrArg (· ^ 2) hz)
  rw [hL, hR, sub_zero] at hwirt
  exact hwirt

/-- **Integration by parts on `W^{2,2}(0, l) × W^{1,2}_0(0, l)`**:
for `0 < l`, `w ∈ W^{2,2}(0, l)`, and `v ∈ W^{1,2}_0(0, l)`,
`∫ z in 0..l, w''(z) * v(z) = -∫ z in 0..l, w'(z) * v'(z)`. -/
theorem wkp_dirichlet_ibp_w1p {l : ℝ} (hl : 0 < l)
    (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2)
    (v : W1p0 volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) :
    ∫ z in (0 : ℝ)..l,
        (Wkp.iteratedGradient 1 w z 1) *
          W1p.value (v : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z =
      -∫ z in (0 : ℝ)..l,
        W1p.gradient (Wkp.lowerOrder 1 w) z *
          W1p.gradient (v : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z := by
  let v₁ : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 := v
  let dw := Wkp.derivW1pL 0 l 2 w
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hl v₁ dw
  have htr : W1p.intervalTraceL hl v₁ = 0 :=
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl v.property
  rw [htr] at hibp
  simp only [Prod.snd_zero, Prod.fst_zero, zero_mul, sub_self, zero_sub] at hibp
  have hL : ∫ z in (0 : ℝ)..l,
        W1p.intervalRepresentativeL hl v₁ (projIcc 0 l hl.le z) * W1p.gradient dw z =
      ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * W1p.value v₁ z := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hl v₁,
      Wkp.gradient_derivW1pL_ae w] with z hz1 hz2
    rw [← hz1, hz2, mul_comm]
  have hR : ∫ z in (0 : ℝ)..l,
        W1p.gradient v₁ z * W1p.intervalRepresentativeL hl dw (projIcc 0 l hl.le z) =
      ∫ z in (0 : ℝ)..l, W1p.gradient (Wkp.lowerOrder 1 w) z * W1p.gradient v₁ z := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hl dw] with z hz
    rw [← hz, Wkp.value_derivW1pL w, mul_comm]
  rw [hL, hR] at hibp
  exact hibp

/-- **Componentwise integration by parts on `W^{2,2}(0, l) × DirichletH10Space l`**:
for `0 < l`, `w ∈ W^{2,2}(0, l)`, and `v : DirichletH10Space l`,
`∫ z in 0..l, w''(z) * (dirichletH10ToL2L l v z) = -∫ z in 0..l, w'(z) * v'(z)`. -/
theorem wkp_dirichlet_ibp_comp {l : ℝ} (hl : 0 < l)
    (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2) (v : DirichletH10Space l) :
    ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l v z =
      -∫ z in (0 : ℝ)..l,
        W1p.gradient (Wkp.lowerOrder 1 w) z *
          W1p.gradient (v.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z := by
  simpa only [dirichletH10ToL2L_apply] using wkp_dirichlet_ibp_w1p hl w v.toW1p0

/-- **`DirichletH10Space l` inner-product integration by parts**: if `x : DirichletH10Space l`
has underlying `W^{1,2}(0, l)` class equal to `Wkp.lowerOrder 1 w` for `w ∈ W^{2,2}(0, l)`, then
`⟪x, v⟫_ℝ = -∫ z in 0..l, w''(z) * dirichletH10ToL2L l v z` for every `v : DirichletH10Space l`. -/
theorem wkp_dirichlet_ibp_dirichletH10Space {l : ℝ} (hl : 0 < l)
    {x : DirichletH10Space l} {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hxw : (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w)
    (v : DirichletH10Space l) :
    ⟪x, v⟫_ℝ = -∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l v z := by
  have hinner : ⟪x, v⟫_ℝ =
      ∫ z in (0 : ℝ)..l,
        W1p.gradient (Wkp.lowerOrder 1 w) z *
          W1p.gradient (v.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z := by
    rw [inner_dirichletH10Space_eq, hxw, L2.inner_def, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, wkp_dirichlet_ibp_comp hl w v, neg_neg]

/-- **Nonlinear $C^1$ integration by parts on `H^2(0, l) ∩ H_0^1(0, l)`**:
for `0 < l`, `w ∈ W^{2,2}(0, l)` with `Wkp.lowerOrder 1 w ∈ H₀¹(0, l)`, and `Φ ∈ C¹(ℝ)` with
`Φ 0 = 0`,
`∫ z in 0..l, w''(z) * Φ(w(z)) = -∫ z in 0..l, Φ'(w(z)) * (w'(z))^2`. -/
theorem wkp_dirichlet_ibp_nonlinear {l : ℝ} (hl : 0 < l)
    (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : Φ 0 = 0) :
    ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) *
        Φ (W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 w) (projIcc 0 l hl.le z)) =
      -∫ z in (0 : ℝ)..l,
        deriv Φ (W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 w) (projIcc 0 l hl.le z)) *
          W1p.gradient (Wkp.lowerOrder 1 w) z ^ 2 := by
  let x : DirichletH10Space l := ⟨⟨Wkp.lowerOrder 1 w, hw0⟩⟩
  let y : DirichletH10Space l := compContDiffDirichletH10 hl hΦ hΦ0 x
  have hibp := wkp_dirichlet_ibp_comp hl w y
  have hL : ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l y z =
      ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) *
        Φ (W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 w) (projIcc 0 l hl.le z)) := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [dirichletH10ToL2L_ae_eq_dirichletH10RepL hl y] with z hzy
    rw [hzy, dirichletH10RepL_compContDiffDirichletH10, dirichletH10RepL_apply]
  have hR : ∫ z in (0 : ℝ)..l,
        W1p.gradient (Wkp.lowerOrder 1 w) z *
          W1p.gradient (y.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z =
      ∫ z in (0 : ℝ)..l,
        deriv Φ (W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 w) (projIcc 0 l hl.le z)) *
          W1p.gradient (Wkp.lowerOrder 1 w) z ^ 2 := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_compContDiffDirichletH10_ae hl hΦ hΦ0 x] with z hzg
    rw [hzg, dirichletH10RepL_apply]
    change W1p.gradient (Wkp.lowerOrder 1 w) z * (deriv Φ _ * W1p.gradient (Wkp.lowerOrder 1 w) z) =
      _
    ring
  rw [hL, hR] at hibp
  exact hibp

/-- Almost-everywhere `Wkp.value 2 w` variant of
`SemilinearParabolicODE.wkp_dirichlet_ibp_nonlinear`. -/
theorem wkp_dirichlet_ibp_nonlinear_value {l : ℝ} (hl : 0 < l)
    (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2)
    (hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : Φ 0 = 0) :
    ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * Φ (Wkp.value 2 w z) =
      -∫ z in (0 : ℝ)..l,
        deriv Φ (W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 w) (projIcc 0 l hl.le z)) *
          W1p.gradient (Wkp.lowerOrder 1 w) z ^ 2 := by
  have hL : ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * Φ (Wkp.value 2 w z) =
      ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) *
        Φ (W1p.intervalRepresentativeL hl (Wkp.lowerOrder 1 w) (projIcc 0 l hl.le z)) := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hl (Wkp.lowerOrder 1 w)] with z hz
    rw [← Wkp.value_lowerOrder_one w, hz]
  rw [hL]
  exact wkp_dirichlet_ibp_nonlinear hl w hw0 hΦ hΦ0

/-- **Time derivative of the squared Dirichlet norm along a `W^{2,2}(0, l)` state**:
if `u : ℝ → DirichletH10Space l` satisfies `HasDerivAt u u' t` and `(u t).toW1p0` comes from
`w ∈ W^{2,2}(0, l)`, then
`HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (-2 * ∫ z in 0..l, w''(z) * dirichletH10ToL2L l u' z) t`. -/
theorem hasDerivAt_norm_sq_dirichletH10_of_wkp {l : ℝ} (hl : 0 < l)
    {u : ℝ → DirichletH10Space l} {u' : DirichletH10Space l} {t : ℝ}
    (hu : HasDerivAt u u' t) {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hw : (u t).toW1p0.val = Wkp.lowerOrder 1 w) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2)
      (-2 * ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l u' z) t := by
  have hnsq := hu.norm_sq
  rw [wkp_dirichlet_ibp_dirichletH10Space hl hw u'] at hnsq
  simpa only [mul_neg, neg_mul] using hnsq

/-- Within-set variant of `SemilinearParabolicODE.hasDerivAt_norm_sq_dirichletH10_of_wkp`. -/
theorem hasDerivWithinAt_norm_sq_dirichletH10_of_wkp {l : ℝ} (hl : 0 < l)
    {u : ℝ → DirichletH10Space l} {u' : DirichletH10Space l} {S : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' S t) {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hw : (u t).toW1p0.val = Wkp.lowerOrder 1 w) :
    HasDerivWithinAt (fun s ↦ ‖u s‖ ^ 2)
      (-2 * ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l u' z) S t := by
  have hnsq := hu.norm_sq
  rw [wkp_dirichlet_ibp_dirichletH10Space hl hw u'] at hnsq
  simpa only [mul_neg, neg_mul] using hnsq

end SecondOrderIBP

end SemilinearParabolicODE

end
