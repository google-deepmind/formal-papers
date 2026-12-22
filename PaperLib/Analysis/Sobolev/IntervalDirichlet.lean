module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.Interval.Jumps
import TauCeti.Topology.Order.Interval.LocallyCompact

/-!
# One-Dimensional Homogeneous Dirichlet Sobolev Spaces and Sharp Wirtinger Inequalities

On a bounded open interval $(a, b) \subset \mathbb{R}$, this module characterizes
`TauCeti.d1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p` ($1 \le p < \infty$) as the hyperplane of
$L^p(a, b)$ functions with vanishing interval integral, constructs the topological linear
isomorphism `TauCeti.W1p0.intervalGradientCLE` between `W1p0` and `D1p0`, develops the Hilbert
(`p = 2`) inner product, continuous representative `TauCeti.D1p0.intervalRepresentativeL`,
$1/2$-Hölder oscillation estimate, sharp supremum bound $\sqrt{b - a} / 2$, and weak-to-uniform
Rellich compactness in `C(Icc a b, ℝ)`, and establishes the sharp one-dimensional Dirichlet
Poincaré–Wirtinger inequality with principal eigenvalue $\lambda_1(a, b) = (\pi / (b - a))^2$
together with the fundamental sine extremal and localized subinterval unit-norm tent modes.

## Main declarations

* `TauCeti.W1p.gradient_mem_d1p0Submodule`, `TauCeti.D1p0.intervalIntegral_eq_zero`,
  `Sobolev.mem_d1p0Submodule_Ioo_iff`
* `TauCeti.W1p0.toD1p0L`, `TauCeti.D1p0.intervalPrimitiveL`, `TauCeti.W1p0.intervalGradientCLE`,
  `TauCeti.W1p0.coe_intervalGradientCLE`, `TauCeti.W1p0.gradient_intervalGradientCLE_symm`
* `TauCeti.D1p0.inner_eq_intervalIntegral`, `TauCeti.D1p0.norm_sq_eq_intervalIntegral`,
  `TauCeti.D1p0.intervalRepresentativeL`, `TauCeti.D1p0.intervalRepresentativeL_left`,
  `TauCeti.D1p0.intervalRepresentativeL_right`, `TauCeti.D1p0.intervalRepresentativeL_apply`,
  `TauCeti.D1p0.intervalRepresentativeL_sub_eq`, `TauCeti.D1p0.intervalRepresentativeL_injective`,
  `TauCeti.D1p0.abs_intervalRepresentativeL_sub_le`, `TauCeti.D1p0.norm_intervalRepresentativeL_le`
* `TauCeti.D1p0.tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace`,
  `TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace_and_intervalRepresentativeL`
* `Sobolev.dirichletPrincipalEigenvalue`, `Sobolev.dirichletPrincipalEigenvalue_pos`,
  `TauCeti.D1p0.integral_intervalRepresentativeL_sq_le_poincare`,
  `Sobolev.integral_sq_le_poincare_of_contDiffOn`, `TauCeti.D1p0.dirichletSineMode`,
  `TauCeti.D1p0.dirichletSineMode_ne_zero`,
  `TauCeti.D1p0.integral_intervalRepresentativeL_dirichletSineMode_sq_eq_poincare`,
  `TauCeti.D1p0.subintervalUnitMode`, `TauCeti.D1p0.norm_subintervalUnitMode`,
  `TauCeti.D1p0.intervalRepresentativeL_subintervalUnitMode_eq_zero_of_notMem`,
  `TauCeti.D1p0.exists_mem_Ioo_pos_intervalRepresentativeL_subintervalUnitMode`

## References

* Wangjin Yao, Liping Dong, Jing Zeng, *Variational approach to the existence of solutions for
  non-instantaneous impulsive differential equations with perturbation*, arXiv:2103.16114 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. Zero-Integral Characterization of `d1p0Submodule` and `W1p0.intervalGradientCLE` -/

section GeneralGradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.W1p

/-- Weak gradients of zero-boundary Sobolev functions in `W^{1,p}_0(Ω, μ)` belong to `D^{1,p}_0`. -/
theorem gradient_mem_d1p0Submodule {u : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) : W1p.gradient u ∈ d1p0Submodule mu Omega p := by
  have hclosed : IsClosed {v : W1p mu Omega p |
      W1p.gradient v ∈ (d1p0Submodule mu Omega p : Set _)} :=
    (d1p0Submodule mu Omega p).isClosed.preimage W1p.gradient.continuous
  exact w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ by
    change W1p.gradient (W1p.ofTestFunctionₗ mu Omega p phi) ∈ d1p0Submodule mu Omega p
    rw [W1p.gradient_ofTestFunctionₗ, ← D1p0.coe_ofTestFunctionₗ]
    exact (D1p0.ofTestFunctionₗ mu Omega p phi).property) hu

end TauCeti.W1p

namespace TauCeti.W1p0

/-- Continuous weak-gradient operator `W^{1,p}_0(Ω, μ) →L[ℝ] D^{1,p}_0(Ω, μ)`. -/
def toD1p0L : W1p0 mu Omega p →L[ℝ] D1p0 mu Omega p :=
  (W1p.gradient.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL).codRestrict
    (d1p0Submodule mu Omega p).toSubmodule fun u ↦ W1p.gradient_mem_d1p0Submodule u.property

/-- Subtype-composition characterization of `TauCeti.W1p0.toD1p0L`. -/
theorem toD1p0L_def :
    (D1p0 mu Omega p).subtypeL.comp (W1p0.toD1p0L (mu := mu) (Omega := Omega) (p := p)) =
      W1p.gradient.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL := by ext; rfl

/-- Coercion of `W1p0.toD1p0L u` to `L^p(Ω, μ; E)` equals `W1p.gradient u`. -/
@[simp, grind =]
theorem coe_toD1p0L (u : W1p0 mu Omega p) :
    (W1p0.toD1p0L u : Lp E p (mu.restrict Omega)) = W1p.gradient (u : W1p mu Omega p) := by rfl

/-- `W1p0.toD1p0L` is a norm contraction (`‖W1p0.toD1p0L u‖ ≤ ‖u‖`). -/
theorem norm_toD1p0L_le (u : W1p0 mu Omega p) : ‖W1p0.toD1p0L u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, W1p0.coe_toD1p0L, ← Submodule.norm_coe]
  exact W1p.norm_gradient_le (u : W1p mu Omega p)

end TauCeti.W1p0

end GeneralGradient

section ZeroIntegralAndCLE

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance instIsFiniteMeasureRestrictIooGrad : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma continuous_intervalIntegral_lp (hab : a ≤ b) :
    Continuous (fun g : Lp ℝ p (volume.restrict (Ioo a b)) ↦ ∫ s in a..b, g s) := by
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  have _ : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioo a b
  let L₀ : Lp ℝ p ν →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ s, g s ∂ν
      map_add' := fun f g ↦ (integral_add ((Lp.memLp f).integrable Fact.out)
        ((Lp.memLp g).integrable Fact.out)).symm ▸ integral_congr_ae (Lp.coeFn_add f g)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Lp.coeFn_smul c f) }
  have hbound : ∀ g : Lp ℝ p ν, ‖L₀ g‖ ≤ (ν univ ^ (1 - 1 / p.toReal)).toReal * ‖g‖ := fun g ↦
    (norm_integral_le_integral_norm _).trans (Lp.integral_norm_le_mul_norm g)
  refine (L₀.mkContinuous _ hbound).continuous.congr fun g ↦ ?_
  rw [LinearMap.mkContinuous_apply, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]; rfl

namespace TauCeti.D1p0

/-- Every element of `D^{1,p}_0(a, b)` has vanishing interval integral on `a..b` (`a ≤ b`). -/
theorem intervalIntegral_eq_zero (hab : a ≤ b) (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ∫ s in a..b, (u : ℝ → ℝ) s = 0 := by
  have hcont : Continuous (fun v : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p ↦
      ∫ s in a..b, (v : ℝ → ℝ) s) :=
    (continuous_intervalIntegral_lp (p := p) hab).comp continuous_subtypeVal
  refine (D1p0.denseRange_ofTestFunctionₗ (mu := volume)
    (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)).induction_on u
    (isClosed_eq hcont continuous_const) fun phi ↦ ?_
  have hz := W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule hab
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume)
      (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) phi)
  rwa [W1p.gradient_ofTestFunctionₗ, ← D1p0.coe_ofTestFunctionₗ] at hz

end TauCeti.D1p0

private lemma memLp_primitive_left_Ioo (hab : a ≤ b) (g : Lp ℝ p (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ ∫ s in a..t, g s) p (volume.restrict (Ioo a b)) ∧
      eLpNorm (fun t ↦ ∫ s in a..t, g s) p (volume.restrict (Ioo a b)) ≤
        ENNReal.ofReal (b - a) * ‖g‖ₑ := by
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo a b) volume := (Lp.memLp g).integrable Fact.out
  refine ⟨(TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg_int
    (left_mem_Icc.mpr hab)).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self p, ?_⟩
  rw [Lp.eNorm_def]
  exact TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm Fact.out hg_int
    (left_mem_Icc.mpr hab)

private def mkW1pOfPrimitive (hab : a ≤ b)
    (g : Lp ℝ p (volume.restrict (Ioo a b))) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  let hf := (memLp_primitive_left_Ioo hab g).1
  have hline := hasWeakLineDerivOn_intervalIntegral_left ((Lp.memLp g).integrable Fact.out)
  have hw : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ s in a..t, g s)
      (fun x ↦ innerSL ℝ (g x)) :=
    hasWeakFDerivOn_iff.mpr fun y ↦ by
      have hy := hline.smul_direction y; simpa [Pi.smul_def, innerSL_apply_apply] using hy
  W1p.mk (hf.toLp (fun t ↦ ∫ s in a..t, g s)) g (hw.congr_ae hf.coeFn_toLp.symm)

private lemma value_mkW1pOfPrimitive_ae (hab : a ≤ b) (g : Lp ℝ p (volume.restrict (Ioo a b))) :
    W1p.value (mkW1pOfPrimitive hab g) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ∫ s in a..t, g s := by
  rw [mkW1pOfPrimitive, W1p.value_mk]; exact (memLp_primitive_left_Ioo hab g).1.coeFn_toLp

private lemma gradient_mkW1pOfPrimitive (hab : a ≤ b) (g : Lp ℝ p (volume.restrict (Ioo a b))) :
    W1p.gradient (mkW1pOfPrimitive hab g) = g := by rw [mkW1pOfPrimitive, W1p.gradient_mk]

private lemma norm_mkW1pOfPrimitive_le (hab : a ≤ b) (g : Lp ℝ p (volume.restrict (Ioo a b))) :
    ‖mkW1pOfPrimitive hab g‖ ≤ (1 + (b - a)) * ‖g‖ := by
  have hval_le : ‖W1p.value (mkW1pOfPrimitive hab g)‖ ≤ (b - a) * ‖g‖ := by
    rw [mkW1pOfPrimitive, W1p.value_mk, Lp.norm_toLp, ← toReal_eNorm g,
      ← ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
      (memLp_primitive_left_Ioo hab g).2
  calc
    ‖mkW1pOfPrimitive hab g‖
        ≤ ‖W1p.value (mkW1pOfPrimitive hab g)‖ + ‖W1p.gradient (mkW1pOfPrimitive hab g)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ (b - a) * ‖g‖ + ‖g‖ := by rw [gradient_mkW1pOfPrimitive]; linarith
    _ = (1 + (b - a)) * ‖g‖ := by ring

namespace Sobolev

/-- **Zero-integral characterization of `D^{1,p}_0(a, b)`.** For `1 ≤ p < ∞` and `a < b`, an
element `g ∈ L^p(a, b)` belongs to `d1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p` iff
`∫ s in a..b, g s = 0`. -/
theorem mem_d1p0Submodule_Ioo_iff (hp : p ≠ ⊤) (hab : a < b)
    (g : Lp ℝ p (volume.restrict (Ioo a b))) :
    g ∈ d1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p ↔ ∫ s in a..b, g s = 0 := by
  refine ⟨fun hg ↦ D1p0.intervalIntegral_eq_zero hab.le ⟨g, hg⟩, fun h0 ↦ ?_⟩
  let w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := mkW1pOfPrimitive hab.le g
  have hw_mem : w ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p := by
    rw [W1p.mem_w1p0Submodule_Ioo_iff hp hab w]
    simp only [w, gradient_mkW1pOfPrimitive]
    exact ⟨value_mkW1pOfPrimitive_ae hab.le g, h0⟩
  have hmem := W1p.gradient_mem_d1p0Submodule hw_mem
  dsimp only [w] at hmem
  rwa [gradient_mkW1pOfPrimitive] at hmem

end Sobolev

private def intervalPrimitiveFn (hp : p ≠ ⊤) (hab : a < b)
    (g : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  ⟨mkW1pOfPrimitive hab.le (g : Lp ℝ p (volume.restrict (Ioo a b))), by
    change mkW1pOfPrimitive hab.le (g : Lp ℝ p (volume.restrict (Ioo a b))) ∈
      w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p
    rw [W1p.mem_w1p0Submodule_Ioo_iff hp hab, gradient_mkW1pOfPrimitive]
    exact ⟨value_mkW1pOfPrimitive_ae hab.le _, D1p0.intervalIntegral_eq_zero hab.le g⟩⟩

private lemma leftInv_intervalPrimitiveFn (hp : p ≠ ⊤) (hab : a < b) :
    Function.LeftInverse (intervalPrimitiveFn (p := p) hp hab)
      (W1p0.toD1p0L (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)) := fun u ↦
  Subtype.ext <| W1p.ext_value <| Lp.ext <| (value_mkW1pOfPrimitive_ae hab.le _).trans
    (by rw [W1p0.coe_toD1p0L]; exact
      (W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule u.property).symm)

private lemma rightInv_intervalPrimitiveFn (hp : p ≠ ⊤) (hab : a < b) :
    Function.RightInverse (intervalPrimitiveFn (p := p) hp hab)
      (W1p0.toD1p0L (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)) := fun g ↦
  Subtype.ext <| (W1p0.coe_toD1p0L _).trans
    (gradient_mkW1pOfPrimitive hab.le (g : Lp ℝ p (volume.restrict (Ioo a b))))

namespace TauCeti.D1p0

/-- Continuous left-endpoint primitive operator `D^{1,p}_0(a, b) →L[ℝ] W^{1,p}_0(a, b)` for
`1 ≤ p < ∞` and `a < b`. -/
def intervalPrimitiveL (hp : p ≠ ⊤) (hab : a < b) :
    D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ] W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  LinearMap.mkContinuous
    { toFun := intervalPrimitiveFn hp hab
      map_add' := fun g₁ g₂ ↦ (leftInv_intervalPrimitiveFn hp hab).injective <| by
        rw [rightInv_intervalPrimitiveFn hp hab, map_add,
          rightInv_intervalPrimitiveFn hp hab, rightInv_intervalPrimitiveFn hp hab]
      map_smul' := fun c g ↦ (leftInv_intervalPrimitiveFn hp hab).injective <| by
        simp only [RingHom.id_apply]
        rw [rightInv_intervalPrimitiveFn hp hab, map_smul, rightInv_intervalPrimitiveFn hp hab] }
    (1 + (b - a))
    fun g ↦ by
      change ‖mkW1pOfPrimitive hab.le (g : Lp ℝ p (volume.restrict (Ioo a b)))‖ ≤
        (1 + (b - a)) * ‖g‖
      rw [← Submodule.norm_coe g]; exact norm_mkW1pOfPrimitive_le hab.le _

end TauCeti.D1p0

namespace TauCeti.W1p0

/-- **Canonical topological linear isomorphism `W^{1,p}_0(a, b) ≃L[ℝ] D^{1,p}_0(a, b)`** induced by
weak differentiation for `1 ≤ p < ∞` and `a < b`. -/
def intervalGradientCLE (hp : p ≠ ⊤) (hab : a < b) :
    W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p ≃L[ℝ] D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (W1p0.toD1p0L (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p))
    (D1p0.intervalPrimitiveL hp hab)
    (ContinuousLinearMap.ext (rightInv_intervalPrimitiveFn hp hab))
    (ContinuousLinearMap.ext (leftInv_intervalPrimitiveFn hp hab))

/-- Unfolding identity identifying `W1p0.intervalGradientCLE` with `W1p0.toD1p0L` and its inverse
with `D1p0.intervalPrimitiveL`. -/
theorem intervalGradientCLE_def (hp : p ≠ ⊤) (hab : a < b) :
    (W1p0.intervalGradientCLE hp hab :
        W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ] D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) =
      W1p0.toD1p0L ∧
    ((W1p0.intervalGradientCLE hp hab).symm :
        D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ] W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) =
      D1p0.intervalPrimitiveL hp hab := by exact ⟨rfl, rfl⟩

/-- Coercion of `W1p0.intervalGradientCLE hp hab u` to `L^p(a, b)` equals `W1p.gradient u`. -/
@[simp↓, grind =]
theorem coe_intervalGradientCLE (hp : p ≠ ⊤) (hab : a < b)
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p0.intervalGradientCLE hp hab u : Lp ℝ p (volume.restrict (Ioo a b))) =
      W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :=
  W1p0.coe_toD1p0L u

/-- The weak gradient of `(W1p0.intervalGradientCLE hp hab).symm g` recovers `g`. -/
@[simp↓, grind =]
theorem gradient_intervalGradientCLE_symm (hp : p ≠ ⊤) (hab : a < b)
    (g : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.gradient ((W1p0.intervalGradientCLE hp hab).symm g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) =
      (g : Lp ℝ p (volume.restrict (Ioo a b))) :=
  gradient_mkW1pOfPrimitive hab.le _

/-- Almost-everywhere primitive formula for `(W1p0.intervalGradientCLE hp hab).symm g`. -/
theorem value_intervalGradientCLE_symm_ae (hp : p ≠ ⊤) (hab : a < b)
    (g : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.value ((W1p0.intervalGradientCLE hp hab).symm g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
      =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ∫ s in a..t, (g : ℝ → ℝ) s :=
  value_mkW1pOfPrimitive_ae hab.le _

/-- Norm contraction bound `‖W1p0.intervalGradientCLE hp hab u‖ ≤ ‖u‖`. -/
theorem norm_intervalGradientCLE_le (hp : p ≠ ⊤) (hab : a < b)
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) : ‖W1p0.intervalGradientCLE hp hab u‖ ≤ ‖u‖ :=
  W1p0.norm_toD1p0L_le u

/-- Norm bound `‖(W1p0.intervalGradientCLE hp hab).symm g‖ ≤ (1 + (b - a)) * ‖g‖`. -/
theorem norm_intervalGradientCLE_symm_le (hp : p ≠ ⊤) (hab : a < b)
    (g : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖(W1p0.intervalGradientCLE hp hab).symm g‖ ≤ (1 + (b - a)) * ‖g‖ := by
  rw [← Submodule.norm_coe ((W1p0.intervalGradientCLE hp hab).symm g), ← Submodule.norm_coe g]
  exact norm_mkW1pOfPrimitive_le hab.le _

end TauCeti.W1p0

end ZeroIntegralAndCLE

/-! ### 2. Hilbert `D1p0` (`p = 2`), Representative, and Rellich `C([a, b])` Compactness -/

section HilbertInterval

variable {a b : ℝ}

local instance instIsFiniteMeasureRestrictIooHilbert : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

namespace TauCeti.D1p0

/-- Hilbert inner product on `D^{1,2}_0(a, b)` as an interval integral on `a..b` (`a ≤ b`). -/
theorem inner_eq_intervalIntegral (hab : a ≤ b) (u v : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪u, v⟫_ℝ = ∫ t in a..b, (u : ℝ → ℝ) t * (v : ℝ → ℝ) t := by
  rw [D1p0.inner_def, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Squared Hilbert norm on `D^{1,2}_0(a, b)` as an interval integral on `a..b` (`a ≤ b`). -/
theorem norm_sq_eq_intervalIntegral (hab : a ≤ b) (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖u‖ ^ 2 = ∫ t in a..b, ((u : ℝ → ℝ) t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, D1p0.inner_eq_intervalIntegral hab]; simp_rw [sq]

/-- Continuous linear representative operator `D^{1,2}_0(a, b) →L[ℝ] C([a, b], ℝ)` for `a < b`. -/
def intervalRepresentativeL (hab : a < b) :
    D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL hab).comp
    ((w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.subtypeL.comp
      (W1p0.intervalGradientCLE (by norm_num) hab).symm.toContinuousLinearMap)

/-- Unfolding formula for `TauCeti.D1p0.intervalRepresentativeL`. -/
theorem intervalRepresentativeL_def (hab : a < b) :
    D1p0.intervalRepresentativeL hab =
      (W1p.intervalRepresentativeL hab).comp
        ((w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.subtypeL.comp
          (W1p0.intervalGradientCLE (by norm_num) hab).symm.toContinuousLinearMap) := by rfl

/-- Left-endpoint vanishing of `TauCeti.D1p0.intervalRepresentativeL` at `a`. -/
@[simp↓, grind =]
theorem intervalRepresentativeL_left (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    D1p0.intervalRepresentativeL hab u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
    ((W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hab).symm u).property
  rw [W1p.intervalTraceL_apply] at htr; exact congrArg Prod.fst htr

/-- Right-endpoint vanishing of `TauCeti.D1p0.intervalRepresentativeL` at `b`. -/
@[simp↓, grind =]
theorem intervalRepresentativeL_right (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    D1p0.intervalRepresentativeL hab u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
    ((W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hab).symm u).property
  rw [W1p.intervalTraceL_apply] at htr; exact congrArg Prod.snd htr

/-- Fundamental theorem of calculus on `[a, b]` for `TauCeti.D1p0.intervalRepresentativeL`. -/
theorem intervalRepresentativeL_sub_eq (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (s t : Icc a b) :
    D1p0.intervalRepresentativeL hab u t - D1p0.intervalRepresentativeL hab u s =
      ∫ τ in s.val..t.val, (u : ℝ → ℝ) τ := by
  rw [D1p0.intervalRepresentativeL_def]
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [← W1p.integral_gradient_eq_intervalRepresentativeL_sub hab,
    W1p0.gradient_intervalGradientCLE_symm]

/-- Pointwise left-endpoint primitive formula for `TauCeti.D1p0.intervalRepresentativeL`. -/
theorem intervalRepresentativeL_apply (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    D1p0.intervalRepresentativeL hab u t = ∫ s in a..t.val, (u : ℝ → ℝ) s := by
  have h := D1p0.intervalRepresentativeL_sub_eq hab u ⟨a, left_mem_Icc.mpr hab.le⟩ t
  rwa [D1p0.intervalRepresentativeL_left, sub_zero] at h

/-- Injectivity of `TauCeti.D1p0.intervalRepresentativeL`. -/
theorem intervalRepresentativeL_injective (hab : a < b) :
    Function.Injective (D1p0.intervalRepresentativeL hab) :=
  (W1p.intervalRepresentativeL_injective hab).comp
    (Subtype.val_injective.comp (W1p0.intervalGradientCLE (by norm_num) hab).symm.injective)

end TauCeti.D1p0

private lemma setIntegral_norm_le_sqrt_mul_norm (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {I : Set ℝ} (hsub : I ⊆ Ioc a b) :
    ∫ τ in I, ‖(u : ℝ → ℝ) τ‖ ≤ Real.sqrt (volume.real I) * ‖u‖ := by
  let uLp : Lp ℝ 2 (volume.restrict (Ioo a b)) := u
  let fn : ℝ → ℝ := (uLp : ℝ → ℝ)
  have hu_I : MemLp fn 2 (volume.restrict I) := by
    have hu_Ioc : MemLp fn 2 (volume.restrict (Ioc a b)) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]; exact Lp.memLp uLp
    exact hu_Ioc.mono_measure (Measure.restrict_mono hsub le_rfl)
  have _ : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt measure_Ioc_lt_top⟩
  let g : Lp ℝ 2 (volume.restrict I) := hu_I.toLp fn
  have hg_norm : ‖g‖ ≤ ‖u‖ := by
    rw [Lp.norm_toLp, ← Submodule.norm_coe u]
    change (eLpNorm fn 2 (volume.restrict I)).toReal ≤ ‖uLp‖
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp uLp).eLpNorm_ne_top ?_
    change eLpNorm fn 2 (volume.restrict I) ≤ eLpNorm fn 2 (volume.restrict (Ioo a b))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have hcs := Lp.integral_norm_le_mul_norm g
  rw [Measure.restrict_apply_univ, show 1 - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← measureReal_def] at hcs
  exact (integral_congr_ae (hu_I.coeFn_toLp.mono fun _ hτ ↦ congrArg norm hτ.symm)).trans_le
    (hcs.trans (mul_le_mul_of_nonneg_left hg_norm (Real.sqrt_nonneg _)))

namespace TauCeti.D1p0

/-- **Uniform `1/2`-Hölder oscillation bound** on `D^{1,2}_0(a, b)`: for all `s, t ∈ [a, b]`,
`|D1p0.intervalRepresentativeL hab u t - D1p0.intervalRepresentativeL hab u s| ≤ √|t - s| * ‖u‖`. -/
theorem abs_intervalRepresentativeL_sub_le (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (s t : Icc a b) :
    |D1p0.intervalRepresentativeL hab u t - D1p0.intervalRepresentativeL hab u s| ≤
      Real.sqrt |t.val - s.val| * ‖u‖ := by
  have hsub : uIoc s.val t.val ⊆ Ioc a b := fun τ hτ ↦
    ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hτ.1, le_trans hτ.2
        (max_le s.property.2 t.property.2)⟩
  rw [D1p0.intervalRepresentativeL_sub_eq hab u s t, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <| by
    simpa [measureReal_def, Real.volume_uIoc, abs_sub_comm] using
      setIntegral_norm_le_sqrt_mul_norm u hsub

/-- Pointwise sharp supremum bound `|D1p0.intervalRepresentativeL hab u t| ≤ √(b - a) / 2 * ‖u‖`. -/
theorem abs_intervalRepresentativeL_le (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    |D1p0.intervalRepresentativeL hab u t| ≤ Real.sqrt (b - a) / 2 * ‖u‖ := by
  have hleft : |D1p0.intervalRepresentativeL hab u t| ≤ ∫ τ in Ioc a t.val, ‖(u : ℝ → ℝ) τ‖ := by
    have h1 := D1p0.intervalRepresentativeL_sub_eq hab u ⟨a, left_mem_Icc.mpr hab.le⟩ t
    rw [D1p0.intervalRepresentativeL_left, sub_zero] at h1
    rw [h1, ← Real.norm_eq_abs, ← uIoc_of_le t.property.1]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hright : |D1p0.intervalRepresentativeL hab u t| ≤ ∫ τ in Ioc t.val b, ‖(u : ℝ → ℝ) τ‖ := by
    have h1 := D1p0.intervalRepresentativeL_sub_eq hab u t ⟨b, right_mem_Icc.mpr hab.le⟩
    rw [D1p0.intervalRepresentativeL_right, zero_sub] at h1
    rw [← abs_neg, h1, ← Real.norm_eq_abs, ← uIoc_of_le t.property.2]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hu_int : IntegrableOn (fun τ ↦ ‖(u : ℝ → ℝ) τ‖) (Ioc a b) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((Lp.memLp (u : Lp ℝ 2 (volume.restrict (Ioo a b)))).integrable one_le_two).norm
  have hunion : (∫ τ in Ioc a t.val, ‖(u : ℝ → ℝ) τ‖) + ∫ τ in Ioc t.val b, ‖(u : ℝ → ℝ) τ‖ =
      ∫ τ in Ioc a b, ‖(u : ℝ → ℝ) τ‖ := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hu_int.mono_set (Ioc_subset_Ioc_right t.property.2))
      (hu_int.mono_set (Ioc_subset_Ioc_left t.property.1)), Ioc_union_Ioc_eq_Ioc t.property.1
          t.property.2]
  have hcs : ∫ τ in Ioc a b, ‖(u : ℝ → ℝ) τ‖ ≤ Real.sqrt (b - a) * ‖u‖ := by
    simpa [measureReal_def, Real.volume_Ioc, sub_nonneg.mpr hab.le] using
      setIntegral_norm_le_sqrt_mul_norm u Subset.rfl
  linarith

/-- **Sharp `L^∞` embedding bound on `D^{1,2}_0(a, b)`**:
`‖D1p0.intervalRepresentativeL hab u‖ ≤ √(b - a) / 2 * ‖u‖`. -/
theorem norm_intervalRepresentativeL_le (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖D1p0.intervalRepresentativeL hab u‖ ≤ Real.sqrt (b - a) / 2 * ‖u‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
    (Real.norm_eq_abs _).trans_le (D1p0.abs_intervalRepresentativeL_le hab u t)

/-- **Weak-to-uniform convergence on `D^{1,2}_0(a, b)`**: if a norm-bounded sequence `u` converges
weakly in `D^{1,2}_0(a, b)` to `u_star`, then `D1p0.intervalRepresentativeL hab (u k)` converges in
norm in `C(Icc a b, ℝ)` to `D1p0.intervalRepresentativeL hab u_star`. -/
theorem tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace (hab : a < b)
    {u : ℕ → D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_star : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : IsBounded (range u))
    (hweak : Tendsto
      (fun k ↦ toWeakSpace ℝ (D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (u k))
      atTop (𝓝 (toWeakSpace ℝ (D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) u_star))) :
    Tendsto (fun k ↦ D1p0.intervalRepresentativeL hab (u k))
      atTop (𝓝 (D1p0.intervalRepresentativeL hab u_star)) := by
  obtain ⟨R, hR⟩ := hu.subset_closedBall 0
  let M : ℝ := max R 0 + ‖u_star‖ + 1
  have hM_pos : 0 < M := by positivity
  have hv_norm : ∀ k, ‖u k - u_star‖ ≤ M := fun k ↦ by
    have hk : ‖u k‖ ≤ R := by simpa using hR (mem_range_self k)
    linarith [norm_sub_le (u k) u_star, le_max_left R 0]
  have hpt : ∀ s : Icc a b,
      Tendsto (fun k ↦ D1p0.intervalRepresentativeL hab (u k - u_star) s) atTop (𝓝 0) := fun s ↦ by
    let ℓ : StrongDual ℝ (D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
      (ContinuousMap.evalCLM ℝ s).comp (D1p0.intervalRepresentativeL hab)
    have hℓ : Tendsto (fun k ↦ ℓ (u k)) atTop (𝓝 (ℓ u_star)) :=
      (((LinearMap.IsWeak.continuous_eval
        (WeakSpace.pairing ℝ (D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) ℓ).tendsto _).comp
          hweak).congr fun _ ↦ rfl
    simpa only [ℓ, map_sub, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
      sub_apply, sub_self] using hℓ.sub_const (ℓ u_star)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / (2 * M)) ^ 2
  have hsqrt_δ : Real.sqrt δ * M = ε / 2 := by rw [Real.sqrt_sq (by positivity)]; field_simp
  obtain ⟨F, _, hF_cover⟩ := isCompact_univ.elim_nhds_subcover
    (fun s : Icc a b ↦ Metric.ball s δ) (fun s _ ↦ Metric.ball_mem_nhds s (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| eventually_all.mpr fun s : F ↦
    (Metric.tendsto_nhds.mp (hpt s.val) (ε / 2) (half_pos hε)).mono fun k hk ↦ by
      simpa only [Real.dist_eq, sub_zero] using hk
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← map_sub]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun t ↦ ?_
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF_cover (mem_univ t))
  have hdist : |t.val - s.val| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using mem_ball.mp hts
  rw [Real.norm_eq_abs]
  calc
    |D1p0.intervalRepresentativeL hab (u k - u_star) t|
        ≤ |D1p0.intervalRepresentativeL hab (u k - u_star) s| +
            |D1p0.intervalRepresentativeL hab (u k - u_star) t -
              D1p0.intervalRepresentativeL hab (u k - u_star) s| := by
          simpa [add_sub_cancel] using
            abs_add_le (D1p0.intervalRepresentativeL hab (u k - u_star) s)
              (D1p0.intervalRepresentativeL hab (u k - u_star) t -
                D1p0.intervalRepresentativeL hab (u k - u_star) s)
    _ < ε / 2 + Real.sqrt |t.val - s.val| * ‖u k - u_star‖ :=
        add_lt_add_of_lt_of_le (hN k hk ⟨s, hsF⟩)
          (D1p0.abs_intervalRepresentativeL_sub_le hab (u k - u_star) s t)
    _ ≤ ε / 2 + Real.sqrt δ * M :=
        add_le_add_right (mul_le_mul (Real.sqrt_le_sqrt hdist.le) (hv_norm k)
          (norm_nonneg _) (Real.sqrt_nonneg _)) (ε / 2)
    _ = ε := by rw [hsqrt_δ]; ring

/-- **Sequential weak and uniform Rellich compactness on `D^{1,2}_0(a, b)`**: every norm-bounded
sequence in `D^{1,2}_0(a, b)` (`a < b`) admits a limit `u_star` and a strictly increasing
subsequence `σ : ℕ → ℕ` converging weakly in `D^{1,2}_0(a, b)` and uniformly in `C(Icc a b, ℝ)`. -/
theorem exists_subseq_tendsto_toWeakSpace_and_intervalRepresentativeL (hab : a < b)
    {u : ℕ → D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : IsBounded (range u)) :
    ∃ u_star : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (u (σ k)))
        atTop (𝓝 (toWeakSpace ℝ (D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) u_star)) ∧
      Tendsto (fun k ↦ D1p0.intervalRepresentativeL hab (u (σ k)))
        atTop (𝓝 (D1p0.intervalRepresentativeL hab u_star)) := by
  obtain ⟨u_star, σ, hσ, hweak⟩ := D1p0.exists_subseq_tendsto_toWeakSpace
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) hu
  exact ⟨u_star, σ, hσ, hweak, D1p0.tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace
    hab (hu.subset (range_comp_subset_range σ u)) hweak⟩

end TauCeti.D1p0

end HilbertInterval

/-! ### 3. Sharp 1D Dirichlet Poincaré–Wirtinger Inequality and Explicit Modes -/

namespace Sobolev

/-- Principal Dirichlet eigenvalue `(π / (b - a)) ^ 2` of `-d²/dt²` on `(a, b)`. -/
def dirichletPrincipalEigenvalue (a b : ℝ) : ℝ := (Real.pi / (b - a)) ^ 2

/-- Unfolding formula for `Sobolev.dirichletPrincipalEigenvalue`. -/
theorem dirichletPrincipalEigenvalue_def (a b : ℝ) :
    dirichletPrincipalEigenvalue a b = (Real.pi / (b - a)) ^ 2 := by rfl

/-- Strict positivity of `Sobolev.dirichletPrincipalEigenvalue a b` when `a < b`. -/
theorem dirichletPrincipalEigenvalue_pos {a b : ℝ} (hab : a < b) :
    0 < dirichletPrincipalEigenvalue a b := by
  rw [dirichletPrincipalEigenvalue_def]; have hba : 0 < b - a := sub_pos.mpr hab; positivity

end Sobolev

section PoincareAndSine

variable {a b : ℝ}

local instance instIsFiniteMeasureRestrictIooPoincare : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma intervalRepresentativeL_ofTestFunctionₗ_apply (hab : a < b)
    (phi : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) (t : Icc a b) :
    D1p0.intervalRepresentativeL hab
      (D1p0.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi) t = phi t.val := by
  let u₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    ⟨W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hsymm : (W1p0.intervalGradientCLE (by norm_num) hab).symm
      (D1p0.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi) = u₀ :=
    (W1p0.intervalGradientCLE (by norm_num) hab).injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact Subtype.ext ((D1p0.coe_ofTestFunctionₗ phi).trans
        ((W1p.gradient_ofTestFunctionₗ phi).symm.trans
          (W1p0.coe_intervalGradientCLE (by norm_num) hab u₀).symm))
  have hrep : W1p.intervalRepresentativeL hab (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      ⟨fun s : Icc a b ↦ phi s.val, phi.continuous.comp continuous_subtypeVal⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hab _ _).mpr
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) phi,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    simpa only [u₀, ContinuousMap.coe_mk, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)] using hx
  rw [D1p0.intervalRepresentativeL_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm,
    Submodule.subtypeL_apply, hrep, ContinuousMap.coe_mk]

private lemma picone_subinterval_le (ω a : ℝ) {α β : ℝ} (hαβ : α ≤ β) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_α : φ α = 0) (hφ_β : φ β = 0)
    (hsin0 : ∀ t ∈ Icc α β, Real.sin (ω * (t - a)) ≠ 0) :
    ω ^ 2 * ∫ t in α..β, (φ t) ^ 2 ≤ ∫ t in α..β, (deriv φ t) ^ 2 := by
  let Φ : ℝ → ℝ := fun t ↦ ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * (φ t) ^ 2
  let Φ' : ℝ → ℝ := fun t ↦ 2 * ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * φ t *
    deriv φ t - (ω ^ 2 / (Real.sin (ω * (t - a))) ^ 2) * (φ t) ^ 2
  have hΦ_der : ∀ t ∈ Icc α β, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
    have hθ : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    have hcot := (((Real.hasDerivAt_cos _).comp t hθ).div
      ((Real.hasDerivAt_sin _).comp t hθ) (hsin0 t ht)).const_mul ω
    have hsq : HasDerivAt (fun s ↦ (φ s) ^ 2) (2 * φ t * deriv φ t) t := by
      have hd := (hφ.differentiable one_ne_zero t).hasDerivAt
      simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring)
    refine (hcot.mul hsq).congr_deriv ?_
    have hs := hsin0 t ht; have hsc := Real.sin_sq_add_cos_sq (ω * (t - a))
    dsimp only [Φ', Function.comp_apply, Pi.div_apply]
    field_simp [hs]; linear_combination -ω ^ 2 * (φ t) ^ 2 * hsc
  have hφ_c : Continuous φ := hφ.continuous
  have hφd_c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hθ_c : Continuous (fun t ↦ ω * (t - a)) := by fun_prop
  have hΦ'_cont : ContinuousOn Φ' (Icc α β) :=
    (((continuousOn_const.mul ((Real.continuous_cos.comp hθ_c).continuousOn.div
      (Real.continuous_sin.comp hθ_c).continuousOn hsin0)).mul hφ_c.continuousOn).mul
        hφd_c.continuousOn).sub
      ((continuousOn_const.div (((Real.continuous_sin.comp hθ_c).pow 2).continuousOn)
        (fun t ht ↦ pow_ne_zero 2 (hsin0 t ht))).mul (hφ_c.pow 2).continuousOn)
  have hΦ_int : ∫ t in α..β, Φ' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ
      (fun t ht ↦ (hΦ_der t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hΦ_der t (Ioo_subset_Icc_self ht))
      (hΦ'_cont.intervalIntegrable_of_Icc hαβ)]
    simp [Φ, hφ_α, hφ_β]
  have hpic : ∀ t ∈ Icc α β, (deriv φ t) ^ 2 - ω ^ 2 * (φ t) ^ 2 - Φ' t =
      (deriv φ t - ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * φ t) ^ 2 := by
    intro t ht; have hs := hsin0 t ht; have hsc := Real.sin_sq_add_cos_sq (ω * (t - a))
    dsimp only [Φ']; field_simp [hs]; linear_combination -ω ^ 2 * (φ t) ^ 2 * hsc
  have hi1 : IntervalIntegrable (fun t ↦ (deriv φ t) ^ 2) volume α β :=
    (hφd_c.pow 2).intervalIntegrable α β
  have hi2 : IntervalIntegrable (fun t ↦ ω ^ 2 * (φ t) ^ 2) volume α β :=
    (continuous_const.mul (hφ_c.pow 2)).intervalIntegrable α β
  have hnn : 0 ≤ ∫ t in α..β, ((deriv φ t) ^ 2 - ω ^ 2 * (φ t) ^ 2 - Φ' t) := by
    rw [intervalIntegral.integral_congr (uIcc_of_le hαβ ▸ hpic)]
    exact intervalIntegral.integral_nonneg hαβ fun _ _ ↦ sq_nonneg _
  rw [intervalIntegral.integral_sub (hi1.sub hi2) (hΦ'_cont.intervalIntegrable_of_Icc hαβ),
    hΦ_int, sub_zero, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul] at hnn
  linarith

private lemma testFunction_poincare_picone (hab : a < b) (phi : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    Sobolev.dirichletPrincipalEigenvalue a b * ∫ t in a..b, (phi t) ^ 2 ≤
      ∫ t in a..b, (deriv (phi : ℝ → ℝ) t) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let m₀ : ℝ := (a + b) / 2
  have hm₀ : m₀ ∈ Ioo a b := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
  obtain ⟨α, β, hsub, hαβ⟩ := IsCompact.exists_Icc_between (phi.hasCompactSupport.insert m₀)
    (insert_nonempty _ _) (insert_subset hm₀ phi.tsupport_subset)
  have hαβ_le : α ≤ β := ((hsub (mem_insert _ _)).1.trans (hsub (mem_insert _ _)).2).le
  have hα_gt : a < α := (hαβ (left_mem_Icc.mpr hαβ_le)).1
  have hβ_lt : β < b := (hαβ (right_mem_Icc.mpr hαβ_le)).2
  have hφ_out : ∀ t ∉ Ioo α β, (phi : ℝ → ℝ) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsub (mem_insert_of_mem _ h))
  have hφ'_out : ∀ t ∉ Ioo α β, deriv (phi : ℝ → ℝ) t = 0 := fun t ht ↦
    Function.notMem_support.mp fun h ↦ ht (hsub (mem_insert_of_mem _ (support_deriv_subset h)))
  have htrim : ∀ g : ℝ → ℝ, (∀ t ∉ Ioo α β, g t = 0) → ∫ t in α..β, g t = ∫ t in a..b, g t := by
    intro g hg
    have hsupp : Function.support g ⊆ Ioo α β := fun t ht ↦ by_contra fun hnot ↦ ht (hg t hnot)
    rw [intervalIntegral.integral_eq_integral_of_support_subset (hsupp.trans Ioo_subset_Ioc_self),
      intervalIntegral.integral_eq_integral_of_support_subset
        (hsupp.trans ((Ioo_subset_Ioo hα_gt.le hβ_lt.le).trans Ioo_subset_Ioc_self))]
  rw [Sobolev.dirichletPrincipalEigenvalue_def,
    ← htrim (fun t ↦ (phi t) ^ 2) (fun t ht ↦ by simp [hφ_out t ht]),
    ← htrim (fun t ↦ (deriv (phi : ℝ → ℝ) t) ^ 2) (fun t ht ↦ by simp [hφ'_out t ht])]
  exact picone_subinterval_le (Real.pi / (b - a)) a hαβ_le (phi.contDiff.of_le (by simp))
    (hφ_out α (by simp)) (hφ_out β (by simp)) fun t ht ↦
      (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (div_pos Real.pi_pos hba) (by linarith [ht.1]))
        ((mul_lt_mul_of_pos_left (by linarith [ht.2] : t - a < b - a)
          (div_pos Real.pi_pos hba)).trans_eq (div_mul_cancel₀ Real.pi hba.ne'))).ne'

namespace TauCeti.D1p0

/-- **Sharp 1D Dirichlet Poincaré–Wirtinger inequality on `D^{1,2}_0(a, b)`**:
for `a < b` and `u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2`, the squared `L²` norm of its continuous
representative is bounded by `(1 / Sobolev.dirichletPrincipalEigenvalue a b) * ‖u‖ ^ 2`. -/
theorem integral_intervalRepresentativeL_sq_le_poincare (hab : a < b)
    (u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ t in a..b, (D1p0.intervalRepresentativeL hab u (Set.projIcc a b hab.le t)) ^ 2 ≤
      (1 / Sobolev.dirichletPrincipalEigenvalue a b) * ‖u‖ ^ 2 := by
  let L₀ : C(Icc a b, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ t in a..b, g (Set.projIcc a b hab.le t)
      map_add' := fun f g ↦ intervalIntegral.integral_add
        ((f.continuous.comp continuous_projIcc).intervalIntegrable a b)
        ((g.continuous.comp continuous_projIcc).intervalIntegrable a b)
      map_smul' := fun c f ↦ intervalIntegral.integral_smul c _ }
  have hL₀ : ∀ g : C(Icc a b, ℝ), ‖L₀ g‖ ≤ (b - a) * ‖g‖ := fun g ↦ by
    dsimp only [L₀]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ g (Set.projIcc a b hab.le t)) (a := a) (b := b) (C := ‖g‖)
      fun t _ ↦ g.norm_coe_le_norm _
    rwa [abs_of_nonneg (sub_nonneg.mpr hab.le), mul_comm] at h
  let J : C(Icc a b, ℝ) → ℝ := fun w ↦ L₀.mkContinuous (b - a) hL₀ (w ^ 2)
  have hclosed : IsClosed {v : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 |
      J (D1p0.intervalRepresentativeL hab v) ≤
        (1 / Sobolev.dirichletPrincipalEigenvalue a b) * ‖v‖ ^ 2} :=
    isClosed_le (((L₀.mkContinuous (b - a) hL₀).continuous.comp (continuous_pow 2)).comp
      (D1p0.intervalRepresentativeL hab).continuous) (continuous_const.mul (continuous_norm.pow 2))
  refine (D1p0.denseRange_ofTestFunctionₗ (mu := volume)
    (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).induction_on u hclosed fun phi ↦ ?_
  change (∫ t in a..b, (D1p0.intervalRepresentativeL hab
      (D1p0.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi)
        (Set.projIcc a b hab.le t)) ^ 2) ≤
    (1 / Sobolev.dirichletPrincipalEigenvalue a b) *
      ‖D1p0.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi‖ ^ 2
  have hrep : ∫ t in a..b, (D1p0.intervalRepresentativeL hab
      (D1p0.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi)
        (Set.projIcc a b hab.le t)) ^ 2 = ∫ t in a..b, (phi t) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    rw [projIcc_of_mem hab.le ht, intervalRepresentativeL_ofTestFunctionₗ_apply hab phi ⟨t, ht⟩]
  have hnorm : ‖D1p0.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 phi‖ ^ 2 =
      ∫ t in a..b, (deriv (phi : ℝ → ℝ) t) ^ 2 := by
    rw [D1p0.norm_sq_eq_intervalIntegral hab.le, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 phi] with t ht
    rw [D1p0.coe_ofTestFunctionₗ, ht, gradient_eq_deriv]; simp
  rw [hrep, hnorm, one_div]
  exact (le_inv_mul_iff₀ (Sobolev.dirichletPrincipalEigenvalue_pos hab)).mpr
    (testFunction_poincare_picone hab phi)

end TauCeti.D1p0

private lemma exists_d1p0_of_hasDerivAt_Icc (hab : a < b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hder : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg_cont : ContinuousOn g (Icc a b)) (hfa : f a = 0) (hfb : f b = 0) :
    ∃ u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ((u : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g ∧
      (∀ t : Icc a b, D1p0.intervalRepresentativeL hab u t = f t.val) ∧
      ‖u‖ ^ 2 = ∫ t in a..b, (g t) ^ 2 := by
  have hg_mem : MemLp g 2 (volume.restrict (Ioo a b)) :=
    hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let G : Lp ℝ 2 (volume.restrict (Ioo a b)) := hg_mem.toLp g
  have hftc : ∀ t ∈ Icc a b, ∫ s in a..t, G s = f t := fun t ht ↦ by
    have hcongr : ∫ s in a..t, G s = ∫ s in a..t, g s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right ht.2) hg_mem.coeFn_toLp)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hder s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1), hfa, sub_zero]
  have hG_mem : G ∈ d1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) hab,
      hftc b (right_mem_Icc.mpr hab.le), hfb]
  refine ⟨⟨G, hG_mem⟩, hg_mem.coeFn_toLp,
    fun t ↦ (D1p0.intervalRepresentativeL_apply hab _ t).trans (hftc t.val t.property), ?_⟩
  rw [D1p0.norm_sq_eq_intervalIntegral hab.le, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (hg_mem.coeFn_toLp.mono fun _ ht ↦ congrArg (· ^ 2) ht)

namespace Sobolev

/-- **Classical `C¹` 1D Dirichlet Poincaré–Wirtinger inequality**: for `u ∈ C¹([a, b])` with
`u a = 0` and `u b = 0`, we have
`∫ t in a..b, u t ^ 2 ≤`
`(1 / Sobolev.dirichletPrincipalEigenvalue a b) * ∫ t in a..b, deriv u t ^ 2`. -/
theorem integral_sq_le_poincare_of_contDiffOn (hab : a < b) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hua : u a = 0) (hub : u b = 0) :
    ∫ t in a..b, u t ^ 2 ≤
      (1 / Sobolev.dirichletPrincipalEigenvalue a b) * ∫ t in a..b, deriv u t ^ 2 := by
  let g : ℝ → ℝ := derivWithin u (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hder : ∀ t ∈ Ioo a b, HasDerivAt u (g t) t := fun t ht ↦ by
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    rw [show g t = deriv u t from derivWithin_of_mem_nhds hnhds]
    exact (((hu t (Ioo_subset_Icc_self ht)).contDiffAt hnhds).differentiableAt
      one_ne_zero).hasDerivAt
  obtain ⟨v, _, hv_rep, hv_norm⟩ :=
    exists_d1p0_of_hasDerivAt_Icc hab hu.continuousOn hder hg_cont hua hub
  have h1 : ∫ t in a..b, (D1p0.intervalRepresentativeL hab v (Set.projIcc a b hab.le t)) ^ 2 =
      ∫ t in a..b, u t ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht; rw [projIcc_of_mem hab.le ht, hv_rep ⟨t, ht⟩]
  have h2 : ∫ t in a..b, (g t) ^ 2 = ∫ t in a..b, deriv u t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [show g t = deriv u t from derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hpoinc := D1p0.integral_intervalRepresentativeL_sq_le_poincare hab v
  rwa [h1, hv_norm, h2] at hpoinc

end Sobolev

private lemma exists_dirichletSineMode (hab : a < b) :
    ∃ u : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ((u : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun t ↦ (Real.pi / (b - a)) * Real.cos (Real.pi * (t - a) / (b - a))) ∧
      (∀ t : Icc a b,
        D1p0.intervalRepresentativeL hab u t = Real.sin (Real.pi * (t.val - a) / (b - a))) ∧
      ‖u‖ ^ 2 = ∫ t in a..b,
        ((Real.pi / (b - a)) * Real.cos (Real.pi * (t - a) / (b - a))) ^ 2 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let f : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * (t - a) / (b - a))
  let g : ℝ → ℝ := fun t ↦ (Real.pi / (b - a)) * Real.cos (Real.pi * (t - a) / (b - a))
  have hf_cont : Continuous f := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hder : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s ↦ Real.pi * (s - a) / (b - a)) (Real.pi / (b - a)) t := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id t).sub_const a).const_mul Real.pi).div_const (b - a)
    exact ((Real.hasDerivAt_sin _).comp t hlin).congr_deriv (by dsimp [g]; ring)
  have hfb : f b = 0 := by dsimp [f]; rw [mul_div_cancel_right₀ Real.pi hba, Real.sin_pi]
  exact exists_d1p0_of_hasDerivAt_Icc hab hf_cont.continuousOn hder hg_cont.continuousOn
    (by simp [f]) hfb

namespace TauCeti.D1p0

/-- **Fundamental Dirichlet sine mode** on `(a, b)` (`a < b`), with continuous representative
`t ↦ sin (π * (t - a) / (b - a))` and weak derivative
`t ↦ (π / (b - a)) * cos (π * (t - a) / (b - a))`. -/
def dirichletSineMode (hab : a < b) : D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (exists_dirichletSineMode hab).choose

/-- Almost-everywhere weak derivative formula for `TauCeti.D1p0.dirichletSineMode`. -/
theorem coe_dirichletSineMode_ae (hab : a < b) :
    ((D1p0.dirichletSineMode hab : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (Real.pi / (b - a)) * Real.cos (Real.pi * (t - a) / (b - a)) :=
  (exists_dirichletSineMode hab).choose_spec.1

/-- Continuous representative of `TauCeti.D1p0.dirichletSineMode` on `[a, b]`. -/
@[simp↓, grind =]
theorem intervalRepresentativeL_dirichletSineMode (hab : a < b) (t : Icc a b) :
    D1p0.intervalRepresentativeL hab (D1p0.dirichletSineMode hab) t =
      Real.sin (Real.pi * (t.val - a) / (b - a)) :=
  (exists_dirichletSineMode hab).choose_spec.2.1 t

/-- The fundamental Dirichlet sine mode is nonzero for `a < b`. -/
theorem dirichletSineMode_ne_zero (hab : a < b) : D1p0.dirichletSineMode hab ≠ 0 := by
  intro h0
  let m : Icc a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  have hval := D1p0.intervalRepresentativeL_dirichletSineMode hab m
  rw [h0, map_zero, zero_apply] at hval
  have harg : Real.pi * (m.val - a) / (b - a) = Real.pi / 2 := by
    dsimp [m]; have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [hba]; ring
  rw [harg, Real.sin_pi_div_two] at hval; norm_num at hval

end TauCeti.D1p0

private lemma integral_half_add_mul_cos_two_freq (hab : a < b) (s : ℝ) :
    ∫ t in a..b, (1 / 2 + s * Real.cos (2 * (Real.pi * (t - a) / (b - a)))) = (b - a) / 2 := by
  let ω₂ : ℝ := 2 * Real.pi / (b - a)
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hω₂ : ω₂ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hba
  have hcos_c : Continuous (fun t ↦ Real.cos (2 * (Real.pi * (t - a) / (b - a)))) := by fun_prop
  have hcos_int : ∫ t in a..b, Real.cos (2 * (Real.pi * (t - a) / (b - a))) = 0 := by
    have hprim : ∀ t, HasDerivAt (fun x ↦ Real.sin (ω₂ * (x - a)) / ω₂)
        (Real.cos (2 * (Real.pi * (t - a) / (b - a)))) t := fun t ↦ by
      have hlin : HasDerivAt (fun x ↦ ω₂ * (x - a)) ω₂ t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul ω₂
      refine (((Real.hasDerivAt_sin _).comp t hlin).div_const ω₂).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hω₂]; congr 1; dsimp [ω₂]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
      (hcos_c.intervalIntegrable a b)]
    simp [show ω₂ * (b - a) = 2 * Real.pi by dsimp [ω₂]; field_simp [hba], Real.sin_two_pi]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hcos_c.const_mul s).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, hcos_int, intervalIntegral.integral_const, smul_eq_mul]
  ring

namespace TauCeti.D1p0

/-- Squared Dirichlet norm `‖D1p0.dirichletSineMode hab‖ ^ 2 = π ^ 2 / (2 * (b - a))`. -/
theorem norm_sq_dirichletSineMode (hab : a < b) :
    ‖D1p0.dirichletSineMode hab‖ ^ 2 = Real.pi ^ 2 / (2 * (b - a)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [D1p0.dirichletSineMode, (exists_dirichletSineMode hab).choose_spec.2.2,
    show (fun t : ℝ ↦ ((Real.pi / (b - a)) * Real.cos (Real.pi * (t - a) / (b - a))) ^ 2) =
      fun t ↦ (Real.pi / (b - a)) ^ 2 *
        (1 / 2 + (1 / 2) * Real.cos (2 * (Real.pi * (t - a) / (b - a)))) by
      ext t; rw [mul_pow, Real.cos_sq]; ring,
    intervalIntegral.integral_const_mul, integral_half_add_mul_cos_two_freq hab (1 / 2)]
  field_simp [hba]

/-- `L²` integral `(b - a) / 2` of the squared continuous representative of
`TauCeti.D1p0.dirichletSineMode hab`. -/
theorem integral_intervalRepresentativeL_dirichletSineMode_sq (hab : a < b) :
    ∫ t in a..b, (D1p0.intervalRepresentativeL hab (D1p0.dirichletSineMode hab)
      (Set.projIcc a b hab.le t)) ^ 2 = (b - a) / 2 := by
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
    (integral_half_add_mul_cos_two_freq hab (-1 / 2))
  rw [uIcc_of_le hab.le] at ht
  rw [projIcc_of_mem hab.le ht, D1p0.intervalRepresentativeL_dirichletSineMode hab ⟨t, ht⟩,
    Real.sin_sq_eq_half_sub]
  ring

/-- **Exact equality attainment** in `D1p0.integral_intervalRepresentativeL_sq_le_poincare` by the
fundamental sine mode `TauCeti.D1p0.dirichletSineMode hab`. -/
theorem integral_intervalRepresentativeL_dirichletSineMode_sq_eq_poincare (hab : a < b) :
    ∫ t in a..b, (D1p0.intervalRepresentativeL hab (D1p0.dirichletSineMode hab)
      (Set.projIcc a b hab.le t)) ^ 2 =
      (1 / Sobolev.dirichletPrincipalEigenvalue a b) * ‖D1p0.dirichletSineMode hab‖ ^ 2 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [D1p0.integral_intervalRepresentativeL_dirichletSineMode_sq hab,
    D1p0.norm_sq_dirichletSineMode hab, Sobolev.dirichletPrincipalEigenvalue_def]
  field_simp [hba, hpi]

end TauCeti.D1p0

end PoincareAndSine

/-! ### 4. Localized Subinterval Unit-Norm Tent Modes -/

section SubintervalModes

variable {a b c d : ℝ}

local instance instIsFiniteMeasureRestrictIooSubinterval :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

private def subintervalStepFn (c d : ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt (d - c))⁻¹ *
    ((Ioo c ((c + d) / 2)).indicator 1 t - (Ioo ((c + d) / 2) d).indicator 1 t)

private lemma setIntegral_indicator_Ioo_one {s : Set ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hsub : Ioo p q ⊆ s) : ∫ t in s, (Ioo p q).indicator (1 : ℝ → ℝ) t = q - p := by
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub, Pi.one_def,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpq)]

private lemma integrableOn_indicator_Ioo_one (p q : ℝ) :
    IntegrableOn ((Ioo p q).indicator (1 : ℝ → ℝ)) (Ioo a b) volume :=
  (integrableOn_const (by simp : volume (Ioo a b) ≠ ⊤)).indicator measurableSet_Ioo

private lemma memLp_subintervalStepFn :
    MemLp (subintervalStepFn c d) 2 (volume.restrict (Ioo a b)) := by
  have hm₁ : AEStronglyMeasurable ((Ioo c ((c + d) / 2)).indicator (1 : ℝ → ℝ))
      (volume.restrict (Ioo a b)) := aestronglyMeasurable_const.indicator measurableSet_Ioo
  have hm₂ : AEStronglyMeasurable ((Ioo ((c + d) / 2) d).indicator (1 : ℝ → ℝ))
      (volume.restrict (Ioo a b)) := aestronglyMeasurable_const.indicator measurableSet_Ioo
  refine MemLp.of_bound ((hm₁.sub hm₂).const_mul _) (|(Real.sqrt (d - c))⁻¹| * 2)
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [subintervalStepFn]; rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |(Ioo c ((c + d) / 2)).indicator (1 : ℝ → ℝ) t| ≤ 1 := by
    by_cases ht : t ∈ Ioo c ((c + d) / 2) <;> simp [ht]
  have h2 : |(Ioo ((c + d) / 2) d).indicator (1 : ℝ → ℝ) t| ≤ 1 := by
    by_cases ht : t ∈ Ioo ((c + d) / 2) d <;> simp [ht]
  linarith [abs_sub ((Ioo c ((c + d) / 2)).indicator (1 : ℝ → ℝ) t)
    ((Ioo ((c + d) / 2) d).indicator (1 : ℝ → ℝ) t)]

namespace TauCeti.D1p0

/-- **Localized subinterval unit-norm tent mode** in `D^{1,2}_0(a, b)` supported on
`[c, d] ⊆ [a, b]` for `a < b` and `a ≤ c < d ≤ b`. -/
def subintervalUnitMode (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  ⟨memLp_subintervalStepFn.toLp (subintervalStepFn c d), by
    let m : ℝ := (c + d) / 2
    have hcm : c < m := by dsimp [m]; linarith
    have hmd : m < d := by dsimp [m]; linarith
    change memLp_subintervalStepFn.toLp (subintervalStepFn c d) ∈
      d1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) hab,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae memLp_subintervalStepFn.coeFn_toLp).trans ?_
    unfold subintervalStepFn
    change ∫ s in Ioo a b, (Real.sqrt (d - c))⁻¹ *
      ((Ioo c m).indicator (1 : ℝ → ℝ) s - (Ioo m d).indicator (1 : ℝ → ℝ) s) = 0
    rw [integral_const_mul,
      integral_sub (integrableOn_indicator_Ioo_one c m) (integrableOn_indicator_Ioo_one m d),
      setIntegral_indicator_Ioo_one hcm.le (Ioo_subset_Ioo hac (hmd.le.trans hdb)),
      setIntegral_indicator_Ioo_one hmd.le (Ioo_subset_Ioo (hac.trans hcm.le) hdb),
      show (m - c) - (d - m) = 0 by dsimp [m]; ring, mul_zero]⟩

/-- Almost-everywhere weak derivative formula for `TauCeti.D1p0.subintervalUnitMode`. -/
theorem coe_subintervalUnitMode_ae (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ((D1p0.subintervalUnitMode hab hac hcd hdb : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (Real.sqrt (d - c))⁻¹ *
          ((Ioo c ((c + d) / 2)).indicator 1 t - (Ioo ((c + d) / 2) d).indicator 1 t) :=
  memLp_subintervalStepFn.coeFn_toLp

private lemma ae_restrict_subintervalStepFn (hab : a < b) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) {s : Set ℝ} (hs : s ⊆ Ioc a b) :
    ((D1p0.subintervalUnitMode hab hac hcd hdb : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ)
      =ᵐ[volume.restrict s] subintervalStepFn c d :=
  ae_restrict_of_ae_restrict_of_subset hs
    (by rw [← restrict_Ioo_eq_restrict_Ioc]; exact D1p0.coe_subintervalUnitMode_ae hab hac hcd hdb)

/-- `TauCeti.D1p0.subintervalUnitMode` has unit norm in `D^{1,2}_0(a, b)`. -/
@[simp↓, grind =]
theorem norm_subintervalUnitMode (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ‖D1p0.subintervalUnitMode hab hac hcd hdb‖ = 1 := by
  let m : ℝ := (c + d) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hsq : ‖D1p0.subintervalUnitMode hab hac hcd hdb‖ ^ 2 = 1 := by
    rw [D1p0.norm_sq_eq_intervalIntegral hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Ioo a b, ((D1p0.subintervalUnitMode hab hac hcd hdb : ℝ → ℝ) t) ^ 2 =
        ∫ t in Ioo a b, (d - c)⁻¹ *
          ((Ioo c m).indicator (1 : ℝ → ℝ) t + (Ioo m d).indicator (1 : ℝ → ℝ) t) := by
      refine integral_congr_ae ?_
      filter_upwards [D1p0.coe_subintervalUnitMode_ae hab hac hcd hdb] with t ht
      rw [ht]
      change ((Real.sqrt (d - c))⁻¹ *
        ((Ioo c m).indicator (1 : ℝ → ℝ) t - (Ioo m d).indicator (1 : ℝ → ℝ) t)) ^ 2 = _
      rw [mul_pow, inv_pow, Real.sq_sqrt hdc.le]; congr 1
      by_cases h1 : t ∈ Ioo c m
      · simp [h1, show t ∉ Ioo m d from fun h ↦ (lt_trans h1.2 h.1).false]
      · by_cases h2 : t ∈ Ioo m d <;> simp [h1, h2]
    rw [hcongr, integral_const_mul,
      integral_add (integrableOn_indicator_Ioo_one c m) (integrableOn_indicator_Ioo_one m d),
      setIntegral_indicator_Ioo_one hcm.le (Ioo_subset_Ioo hac (hmd.le.trans hdb)),
      setIntegral_indicator_Ioo_one hmd.le (Ioo_subset_Ioo (hac.trans hcm.le) hdb),
      show (m - c) + (d - m) = d - c by ring, inv_mul_cancel₀ hdc.ne']
  nlinarith [norm_nonneg (D1p0.subintervalUnitMode hab hac hcd hdb)]

/-- Outside `(c, d)`, the continuous representative of `TauCeti.D1p0.subintervalUnitMode` vanishes
identically on `[a, b]`. -/
theorem intervalRepresentativeL_subintervalUnitMode_eq_zero_of_notMem (hab : a < b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (t : Icc a b) (ht : t.val ∉ Ioo c d) :
    D1p0.intervalRepresentativeL hab (D1p0.subintervalUnitMode hab hac hcd hdb) t = 0 := by
  let w := D1p0.subintervalUnitMode hab hac hcd hdb
  let m : ℝ := (c + d) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  rcases le_or_gt t.val c with htc | hct
  · rw [D1p0.intervalRepresentativeL_apply hab w t, intervalIntegral.integral_of_le t.property.1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_subintervalStepFn hab hac hcd hdb
        (Ioc_subset_Ioc_right t.property.2),
      ae_restrict_mem measurableSet_Ioc] with s hs hsmem
    rw [hs]; simp [subintervalStepFn, m,
      show s ∉ Ioo c m from fun h ↦ (lt_of_le_of_lt (hsmem.2.trans htc) h.1).false,
      show s ∉ Ioo m d from fun h ↦ (lt_of_le_of_lt (hsmem.2.trans (htc.trans hcm.le)) h.1).false]
  · have hdt : d ≤ t.val := le_of_not_gt fun htd ↦ ht ⟨hct, htd⟩
    have hsub_eq := D1p0.intervalRepresentativeL_sub_eq hab w t ⟨b, right_mem_Icc.mpr hab.le⟩
    rw [D1p0.intervalRepresentativeL_right, zero_sub, neg_eq_iff_eq_neg] at hsub_eq
    rw [hsub_eq, intervalIntegral.integral_of_le t.property.2, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_subintervalStepFn hab hac hcd hdb
        (Ioc_subset_Ioc_left t.property.1),
      ae_restrict_mem measurableSet_Ioc] with s hs hsmem
    rw [hs]; simp [subintervalStepFn, m,
      show s ∉ Ioo c m from fun h ↦
        (lt_of_lt_of_le h.2 (hmd.le.trans (hdt.trans hsmem.1.le))).false,
      show s ∉ Ioo m d from fun h ↦ (lt_of_lt_of_le h.2 (hdt.trans hsmem.1.le)).false]

/-- At the subinterval midpoint `(c + d) / 2`, `TauCeti.D1p0.subintervalUnitMode` attains the value
`√(d - c) / 2`. -/
theorem intervalRepresentativeL_subintervalUnitMode_midpoint (hab : a < b) (hac : a ≤ c)
    (hcd : c < d) (hdb : d ≤ b) :
    D1p0.intervalRepresentativeL hab (D1p0.subintervalUnitMode hab hac hcd hdb)
      ⟨(c + d) / 2, ⟨by linarith, by linarith⟩⟩ = Real.sqrt (d - c) / 2 := by
  let m : ℝ := (c + d) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  have hdc : 0 < d - c := sub_pos.mpr hcd
  rw [D1p0.intervalRepresentativeL_apply,
    intervalIntegral.integral_of_le (by linarith : a ≤ (c + d) / 2)]
  have hcongr : ∫ s in Ioc a m, (D1p0.subintervalUnitMode hab hac hcd hdb : ℝ → ℝ) s =
      ∫ s in Ioc a m, (Real.sqrt (d - c))⁻¹ * (Ioo c m).indicator (1 : ℝ → ℝ) s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_subintervalStepFn hab hac hcd hdb
        (Ioc_subset_Ioc_right (hmd.le.trans hdb)),
      ae_restrict_mem measurableSet_Ioc] with s hs hsmem
    rw [hs]; simp [subintervalStepFn, m,
      show s ∉ Ioo m d from fun h ↦ (lt_of_le_of_lt hsmem.2 h.1).false]
  change ∫ s in Ioc a m, (D1p0.subintervalUnitMode hab hac hcd hdb : ℝ → ℝ) s =
    Real.sqrt (d - c) / 2
  rw [hcongr, integral_const_mul, setIntegral_indicator_Ioo_one (s := Ioc a m) hcm.le
    fun _ hs ↦ ⟨lt_of_le_of_lt hac hs.1, hs.2.le⟩]
  have hsqrt0 : Real.sqrt (d - c) ≠ 0 := (Real.sqrt_pos.mpr hdc).ne'
  calc
    (Real.sqrt (d - c))⁻¹ * (m - c)
        = (Real.sqrt (d - c))⁻¹ * (Real.sqrt (d - c) ^ 2 / 2) := by
          rw [show m - c = (d - c) / 2 by dsimp [m]; ring, Real.sq_sqrt hdc.le]
    _ = Real.sqrt (d - c) / 2 := by field_simp [hsqrt0]

/-- Strict interior positivity witness for `TauCeti.D1p0.subintervalUnitMode` inside `(c, d)`. -/
theorem exists_mem_Ioo_pos_intervalRepresentativeL_subintervalUnitMode (hab : a < b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ∃ t : Icc a b, t.val ∈ Ioo c d ∧
      0 < D1p0.intervalRepresentativeL hab (D1p0.subintervalUnitMode hab hac hcd hdb) t := by
  refine ⟨⟨(c + d) / 2, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩, ?_⟩
  rw [D1p0.intervalRepresentativeL_subintervalUnitMode_midpoint hab hac hcd hdb]
  have hdc : 0 < d - c := sub_pos.mpr hcd; positivity

/-- Sharpness of `D1p0.norm_intervalRepresentativeL_le`: the full-interval unit tent mode
`D1p0.subintervalUnitMode hab le_rfl hab le_rfl` attains supremum norm `√(b - a) / 2`. -/
theorem norm_intervalRepresentativeL_subintervalUnitMode_self (hab : a < b) :
    ‖D1p0.intervalRepresentativeL hab (D1p0.subintervalUnitMode hab le_rfl hab le_rfl)‖ =
      Real.sqrt (b - a) / 2 := by
  let u := D1p0.subintervalUnitMode hab le_rfl hab le_rfl
  refine le_antisymm ((D1p0.norm_intervalRepresentativeL_le hab u).trans_eq
    (by rw [D1p0.norm_subintervalUnitMode, mul_one])) ?_
  let m : Icc a b := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  calc
    Real.sqrt (b - a) / 2 = |D1p0.intervalRepresentativeL hab u m| := by
      rw [D1p0.intervalRepresentativeL_subintervalUnitMode_midpoint hab le_rfl hab le_rfl,
        abs_of_nonneg (by positivity)]
    _ = ‖D1p0.intervalRepresentativeL hab u m‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖D1p0.intervalRepresentativeL hab u‖ :=
      (D1p0.intervalRepresentativeL hab u).norm_coe_le_norm m

end TauCeti.D1p0

end SubintervalModes

end
