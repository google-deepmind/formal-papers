/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Dirichlet Spaces $D^p(\mathbb{D})$ on the Open Unit Disc

Constructs the analytic Dirichlet spaces `Complex.DiskDirichletSpace p` ($1 \le p < \infty$) on the
open unit disc `Metric.ball (0 : ℂ) 1` equipped with the exact norm
$\|f\|_{D^p} = (|f(0)|^p + \|f'\|_{A^p}^p)^{1/p}$, establishes completeness via the canonical linear
isometric equivalence with `WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p)`, identifies the
zero-at-origin subspace $D_0^p = \{f \in D^p : f(0) = 0\}$ isometrically with $A^p$, constructs
monomials, bounded point-evaluation and Taylor coefficient functionals, the conjugation involution,
contractive radial dilations with strong continuity as $r \to 1^-$, and proves density of
polynomials.

## Main declarations

* `Complex.DiskDirichletSpace`, `Complex.DiskDirichletSpace.mkOfDifferentiableOn`,
  `Complex.DiskDirichletSpace.ofZeroDeriv`, `Complex.DiskDirichletSpace.toWithLpEquiv`,
  `Complex.DiskDirichletSpace.instCompleteSpace`, `Complex.DiskDirichletSpace.norm_eq`,
  `Complex.DiskDirichletSpace.norm_rpow_eq`, `Complex.DiskDirichletSpace.derivOp`,
  `Complex.DiskDirichletSpace.zeroSubspace`, `Complex.DiskDirichletSpace.zeroSubspaceEquivBergman`:
  Banach space structure, differentiation operator, and isometric identification of $D_0^p$ with
  $A^p$.
* `Complex.DiskDirichletSpace.monomial`, `Complex.DiskDirichletSpace.instNontrivial`,
  `Complex.DiskDirichletSpace.norm_eval_le`, `Complex.DiskDirichletSpace.evalCLM`,
  `Complex.DiskDirichletSpace.taylorCoeffCLM`,
  `Complex.DiskDirichletSpace.taylorCoeffCLM_derivBergman`,
  `Complex.DiskDirichletSpace.hasSum_taylorCoeffCLM_mul_pow`,
  `Complex.DiskDirichletSpace.ext_of_taylorCoeffCLM_eq`,
  `Complex.DiskDirichletSpace.conjInvolution`:
  monomials, bounded point-evaluation and Taylor coefficient functionals, and conjugation
  involution.
* `Complex.DiskDirichletSpace.radDil`, `Complex.DiskDirichletSpace.norm_radDil_le`,
  `Complex.DiskDirichletSpace.tendsto_radDil`,
  `Complex.DiskDirichletSpace.dense_span_monomial`:
  contractive radial dilations, strong continuity as $r \to 1^-$, and polynomial density.

## References

* Christopher Felder, Trieu Le, *Analogues of Finite Blaschke Products as Inner Functions*,
  arXiv:2105.01766 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

/-! ### Radial Calculus on the Open Unit Disc -/

section RadialCalculus

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  calc
    t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := hz'

private lemma hasDerivAt_comp_ofReal_mul {f : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hf : HasDerivAt f (deriv f ((t : ℂ) * z)) ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp := ((hf.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
  have hval : ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv f ((t : ℂ) * z)))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv f ((t : ℂ) * z) := by
    simp
  rw [hval] at hcomp
  exact hcomp

private lemma sub_apply_zero_eq_integral_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_ofReal_mul
      (hf.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv f ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hdf : ContinuousOn (deriv f) (ball (0 : ℂ) 1) :=
      (DifferentiableOn.deriv hf isOpen_ball).continuousOn
    exact continuousOn_const.mul
      (hdf.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ real_mul_mem_ball ht hz)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simpa using hftc.symm

private lemma hasDerivAt_radialPrimitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) (g z) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hz_lt_R : ‖z‖ < R := by dsimp only [R]; linarith
  have hmem_nhds : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_lt_R)
  have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    DifferentiableOn.deriv hg isOpen_ball
  let K : Set ℂ := closedBall (0 : ℂ) R
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hg.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hdg.continuousOn.mono hK_sub)
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * g ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ g ((t : ℂ) * w) + (t : ℂ) * w * deriv g ((t : ℂ) * w)
  have htw_mem : ∀ {w : ℂ} {t : ℝ}, w ∈ ball (0 : ℂ) R → t ∈ Icc (0 : ℝ) 1 →
      (t : ℂ) * w ∈ K := fun {w t} hw ht ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    have hw' : ‖w‖ < R := mem_ball_zero_iff.mp hw
    calc
      t * ‖w‖ ≤ 1 * R := mul_le_mul ht.2 hw'.le (norm_nonneg w) zero_le_one
      _ = R := one_mul R
  have hF_cont : ∀ w ∈ ball (0 : ℂ) 1, ContinuousOn (F w) (Icc (0 : ℝ) 1) := fun w hw ↦
    continuousOn_const.mul (hg.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ real_mul_mem_ball ht hw)
  have hF'_cont : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun t ht ↦ real_mul_mem_ball ht hz
    have hc1 : ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap
    have hc2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z * deriv g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn).mul
        (hdg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap)
    exact hc1.add hc2
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (F w) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ((hF_cont w hw).mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) 1 := by
    rw [← uIcc_of_le zero_le_one] at hF_cont
    exact (hF_cont z hz).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (hF'_cont.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      ‖F' w t‖ ≤ max M₁ 0 + max M₂ 0 := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have htwK : (t : ℂ) * w ∈ K := htw_mem hw ht_icc
    have htw_le : ‖(t : ℂ) * w‖ ≤ 1 := by
      have : ‖(t : ℂ) * w‖ ≤ R := mem_closedBall_zero_iff.mp htwK
      linarith
    have h1 : ‖g ((t : ℂ) * w)‖ ≤ max M₁ 0 := (hM₁ _ htwK).trans (le_max_left _ _)
    have h2 : ‖deriv g ((t : ℂ) * w)‖ ≤ max M₂ 0 := (hM₂ _ htwK).trans (le_max_left _ _)
    calc
      ‖F' w t‖ ≤ ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w * deriv g ((t : ℂ) * w)‖ := norm_add_le _ _
      _ = ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w‖ * ‖deriv g ((t : ℂ) * w)‖ := by rw [norm_mul]
      _ ≤ max M₁ 0 + 1 * max M₂ 0 :=
        add_le_add h1 (mul_le_mul htw_le h2 (norm_nonneg _) zero_le_one)
      _ = max M₁ 0 + max M₂ 0 := by rw [one_mul]
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' w t) w := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htwB : (t : ℂ) * w ∈ ball (0 : ℂ) 1 := hK_sub (htw_mem hw (Ioc_subset_Icc_self ht))
    have hgtw : HasDerivAt g (deriv g ((t : ℂ) * w)) ((t : ℂ) * w) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds htwB)).hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (t : ℂ)
    have hcomp : HasDerivAt (fun u : ℂ ↦ g ((t : ℂ) * u)) (deriv g ((t : ℂ) * w) * (t : ℂ)) w :=
      hgtw.comp w hlin
    have hmul : HasDerivAt (fun u : ℂ ↦ u * g ((t : ℂ) * u))
        (1 * g ((t : ℂ) * w) + w * (deriv g ((t : ℂ) * w) * (t : ℂ))) w :=
      (hasDerivAt_id' w).mul hcomp
    convert hmul using 1
    dsimp only [F']
    ring
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hmem_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' z t = g z := by
    have ht_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z)) (F' z t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htzB : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ht hz
      have hcomp := hasDerivAt_comp_ofReal_mul
        (hg.differentiableAt (isOpen_ball.mem_nhds htzB)).hasDerivAt
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z))
          (1 * g ((t : ℂ) * z) + (t : ℂ) * (z * deriv g ((t : ℂ) * z))) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
      convert hmul using 1
      dsimp only [F']
      ring
    have hint : IntervalIntegrable (F' z) volume (0 : ℝ) 1 := by
      rw [← uIcc_of_le zero_le_one] at hF'_cont
      exact hF'_cont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt ht_deriv hint
    simpa using hftc
  rwa [hval] at hleib

end RadialCalculus

/-! ### The Dirichlet Space `DiskDirichletSpace p` -/

/-- The analytic Dirichlet space $D^p(\mathbb{D})$ ($1 \le p < \infty$) of holomorphic functions
on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) whose derivative
belongs to `DiskBergmanSpace p`, equipped with the norm
$\|f\|_{D^p} = (|f(0)|^p + \|f'\|_{A^p}^p)^{1/p}$. -/
structure DiskDirichletSpace (p : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- The derivative of `toFun` viewed as an element of `DiskBergmanSpace p`. -/
  derivBergman : DiskBergmanSpace p
  /-- Agreement of `deriv toFun` with `derivBergman` on `Metric.ball (0 : ℂ) 1`. -/
  deriv_eq' : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → deriv toFun z = derivBergman z
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskDirichletSpace

section BasicAPI

variable {p : ℝ}

/-- `FunLike` instance viewing an element of `DiskDirichletSpace p` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (DiskDirichletSpace p) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk tf hd1 db1 heq1 h01 =>
      cases g with
      | mk tg hd2 db2 heq2 h02 =>
        dsimp only at h
        subst h
        have hdb : db1 = db2 := DiskBergmanSpace.ext fun z hz ↦ by
          rw [← heq1 hz, ← heq2 hz]
        subst hdb
        rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (g : DiskBergmanSpace p) (hg : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → deriv f z = g z)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, g, hg, h0⟩ : DiskDirichletSpace p) z = f z :=
  rfl

/-- Every element of `DiskDirichletSpace p` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskDirichletSpace p) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `DiskDirichletSpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskDirichletSpace p) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `DiskDirichletSpace p` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskDirichletSpace p) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- On `Metric.ball (0 : ℂ) 1`, the derivative of `f : DiskDirichletSpace p` equals
`f.derivBergman`. -/
@[simp, grind =]
theorem deriv_eq_derivBergman (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv f z = f.derivBergman z :=
  f.deriv_eq' hz

/-- Every element of `DiskDirichletSpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.eq_zero_of_notMem' hz

/-- Two elements of `DiskDirichletSpace p` are equal iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskDirichletSpace p} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Radial fundamental theorem of calculus for `f : DiskDirichletSpace p`:
`f z - f 0 = ∫ t in (0 : ℝ)..1, z * f.derivBergman (t * z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem sub_apply_zero_eq_integral (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z - f 0 = ∫ t in (0 : ℝ)..1, z * f.derivBergman ((t : ℂ) * z) := by
  rw [sub_apply_zero_eq_integral_radial f.differentiableOn hz]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [f.deriv_eq_derivBergman (real_mul_mem_ball ht hz)]

/-- Two elements of `DiskDirichletSpace p` with the same value at `0` and the same derivative in
`DiskBergmanSpace p` are equal. -/
theorem ext_of_eval_zero_derivBergman {f g : DiskDirichletSpace p} (h0 : f 0 = g 0)
    (hd : f.derivBergman = g.derivBergman) : f = g := by
  ext z hz
  have hf := f.sub_apply_zero_eq_integral hz
  have hg := g.sub_apply_zero_eq_integral hz
  rw [h0, hd] at hf
  exact sub_left_inj.mp (hf.trans hg.symm)

private lemma deriv_indicator_ball_eq {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact indicator_of_mem hw f

/-- Construct an element of `DiskDirichletSpace p` from any holomorphic function on
`Metric.ball (0 : ℂ) 1` whose derivative lies in `L^p(diskAreaMeasure)`. -/
def mkOfDifferentiableOn (p : ℝ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) diskAreaMeasure) : DiskDirichletSpace p where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  derivBergman :=
    DiskBergmanSpace.mkOfDifferentiableOn p (deriv f) (DifferentiableOn.deriv hf isOpen_ball) hm
  deriv_eq' _ hz := by rw [deriv_indicator_ball_eq hz,
    DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `DiskDirichletSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) diskAreaMeasure) (z : ℂ) :
    mkOfDifferentiableOn p f hf hm z = (ball (0 : ℂ) 1).indicator f z :=
  rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) diskAreaMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hm z = f z :=
  indicator_of_mem hz f

/-- Outside `ball 0 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) diskAreaMeasure) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hm z = 0 :=
  indicator_of_notMem hz f

@[simp, grind =]
theorem derivBergman_mkOfDifferentiableOn (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp (deriv f) (ENNReal.ofReal p) diskAreaMeasure) :
    (mkOfDifferentiableOn p f hf hm).derivBergman =
      DiskBergmanSpace.mkOfDifferentiableOn p (deriv f) (DifferentiableOn.deriv hf isOpen_ball)
        hm :=
  rfl

/-- Construct the unique element of `DiskDirichletSpace p` with prescribed value `c` at `0`
and prescribed derivative `g : DiskBergmanSpace p`, via the radial primitive
$z \mapsto c + \int_0^1 z g(t z)\,\mathrm{d}t$. -/
def ofZeroDeriv (c : ℂ) (g : DiskBergmanSpace p) : DiskDirichletSpace p where
  toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z))
  differentiableOn' := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z))
        (ball (0 : ℂ) 1) := fun z hz ↦
      ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add
        c).differentiableAt.differentiableWithinAt
    exact hdiff.congr fun _ hz ↦ indicator_of_mem hz _
  derivBergman := g
  deriv_eq' z hz := by
    rw [deriv_indicator_ball_eq hz]
    exact ((hasDerivAt_radialPrimitive g.differentiableOn hz).const_add c).deriv
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

/-- Definitional expansion of `DiskDirichletSpace.ofZeroDeriv`. -/
theorem ofZeroDeriv_def (c : ℂ) (g : DiskBergmanSpace p) (z : ℂ) :
    ofZeroDeriv c g z =
      (ball (0 : ℂ) 1).indicator (fun w ↦ c + ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) z :=
  rfl

@[simp, grind =]
theorem ofZeroDeriv_apply_of_mem (c : ℂ) (g : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ofZeroDeriv c g z = c + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by
  rw [ofZeroDeriv_def, indicator_of_mem hz]

/-- Value of `ofZeroDeriv c g` at the origin equals `c`. -/
@[grind =]
theorem ofZeroDeriv_apply_zero (c : ℂ) (g : DiskBergmanSpace p) :
    ofZeroDeriv c g 0 = c := by
  simp [ofZeroDeriv_apply_of_mem c g (mem_ball_self zero_lt_one)]

@[simp, grind =]
theorem derivBergman_ofZeroDeriv (c : ℂ) (g : DiskBergmanSpace p) :
    (ofZeroDeriv c g).derivBergman = g :=
  rfl

/-- Zero element of `DiskDirichletSpace p`. -/
instance instZero : Zero (DiskDirichletSpace p) where
  zero := ⟨0, differentiableOn_const 0, 0, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- Addition on `DiskDirichletSpace p`. -/
instance instAdd : Add (DiskDirichletSpace p) where
  add f g :=
    ⟨f + g, f.differentiableOn.add g.differentiableOn, f.derivBergman + g.derivBergman,
      fun z hz ↦ by
        have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        have hg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        rw [deriv_add hf hg, f.deriv_eq_derivBergman hz, g.deriv_eq_derivBergman hz]
        rfl,
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Negation on `DiskDirichletSpace p`. -/
instance instNeg : Neg (DiskDirichletSpace p) where
  neg f :=
    ⟨-f, f.differentiableOn.neg, -f.derivBergman,
      fun z hz ↦ by
        rw [deriv.neg, f.deriv_eq_derivBergman hz]
        rfl,
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Subtraction on `DiskDirichletSpace p`. -/
instance instSub : Sub (DiskDirichletSpace p) where
  sub f g :=
    ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.derivBergman - g.derivBergman,
      fun z hz ↦ by
        have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        have hg := g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        rw [deriv_sub hf hg, f.deriv_eq_derivBergman hz, g.deriv_eq_derivBergman hz]
        rfl,
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `DiskDirichletSpace p`. -/
instance instSMulComplex : SMul ℂ (DiskDirichletSpace p) where
  smul c f :=
    ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, c • f.derivBergman,
      fun z hz ↦ by
        have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        change deriv (fun w ↦ c * f w) z = c * f.derivBergman z
        rw [deriv_const_mul c hf, f.deriv_eq_derivBergman hz],
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `DiskDirichletSpace p`. -/
instance instSMulReal : SMul ℝ (DiskDirichletSpace p) where
  smul c f :=
    ⟨c • (f : ℂ → ℂ),
      by simpa [Complex.real_smul] using f.differentiableOn.const_smul (c : ℂ),
      c • f.derivBergman,
      fun z hz ↦ by
        have hf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
        have hfun : (c • (f : ℂ → ℂ)) = fun w ↦ (c : ℂ) * f w := by
          funext w; exact Complex.real_smul
        rw [hfun, deriv_const_mul (c : ℂ) hf, f.deriv_eq_derivBergman hz,
          DiskBergmanSpace.real_smul_apply],
      fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskDirichletSpace p) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : DiskDirichletSpace p) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : DiskDirichletSpace p) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : DiskDirichletSpace p) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskDirichletSpace p) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : DiskDirichletSpace p) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by change c • f z = _; rw [Complex.real_smul]

@[simp, grind =] theorem derivBergman_zero :
    (0 : DiskDirichletSpace p).derivBergman = 0 := rfl

@[simp, grind =] theorem derivBergman_add (f g : DiskDirichletSpace p) :
    (f + g).derivBergman = f.derivBergman + g.derivBergman := rfl

@[simp, grind =] theorem derivBergman_neg (f : DiskDirichletSpace p) :
    (-f).derivBergman = -f.derivBergman := rfl

@[simp, grind =] theorem derivBergman_sub (f g : DiskDirichletSpace p) :
    (f - g).derivBergman = f.derivBergman - g.derivBergman := rfl

@[simp, grind =] theorem derivBergman_smul (c : ℂ) (f : DiskDirichletSpace p) :
    (c • f).derivBergman = c • f.derivBergman := rfl

@[simp, grind =] theorem derivBergman_real_smul (c : ℝ) (f : DiskDirichletSpace p) :
    (c • f).derivBergman = c • f.derivBergman := rfl

/-- `AddCommGroup` structure on `DiskDirichletSpace p`. -/
instance instAddCommGroup : AddCommGroup (DiskDirichletSpace p) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `DiskDirichletSpace p`. -/
instance instModuleComplex : Module ℂ (DiskDirichletSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `DiskDirichletSpace p`. -/
instance instModuleReal : Module ℝ (DiskDirichletSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → DiskDirichletSpace p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskDirichletSpace p) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- The monomial $z \mapsto z^n$ in `DiskDirichletSpace p`. -/
def monomial (p : ℝ) (n : ℕ) : DiskDirichletSpace p where
  toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ z ^ n)
  differentiableOn' := (differentiableOn_pow n).congr fun _ hz ↦ indicator_of_mem hz _
  derivBergman := match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℂ)) • DiskBergmanSpace.monomial p k
  deriv_eq' z hz := by
    rw [deriv_indicator_ball_eq hz]
    cases n with
    | zero => simp
    | succ k =>
      have hd : deriv (fun w : ℂ ↦ w ^ (k + 1)) z = ((k + 1 : ℂ)) * z ^ k := by
        simp
      rw [hd]
      simp [hz]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

/-- Definitional expansion of `DiskDirichletSpace.monomial`. -/
theorem monomial_def (p : ℝ) (n : ℕ) (z : ℂ) :
    monomial p n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z :=
  rfl

@[simp, grind =]
theorem monomial_apply_of_mem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p n z = z ^ n :=
  indicator_of_mem hz _

/-- Outside `ball 0 1`, `monomial p n` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p n z = 0 :=
  indicator_of_notMem hz _

@[simp, grind =]
theorem derivBergman_monomial_zero (p : ℝ) : (monomial p 0).derivBergman = 0 :=
  rfl

@[simp, grind =]
theorem derivBergman_monomial_succ (p : ℝ) (n : ℕ) :
    (monomial p (n + 1)).derivBergman = ((n + 1 : ℂ)) • DiskBergmanSpace.monomial p n :=
  rfl

/-- `DiskDirichletSpace p` is nontrivial (witnessed by `monomial p 0 ≠ 0`). -/
instance instNontrivial : Nontrivial (DiskDirichletSpace p) :=
  ⟨⟨monomial p 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : DiskDirichletSpace p ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- The canonical `ℂ`-linear map `f ↦ (f 0, f.derivBergman)` into
`WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p)`. -/
def toWithLpLinearMap (p : ℝ) :
    DiskDirichletSpace p →ₗ[ℂ] WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p) where
  toFun f := WithLp.toLp (ENNReal.ofReal p) (f 0, f.derivBergman)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `toWithLpLinearMap p` is injective. -/
theorem toWithLpLinearMap_injective (p : ℝ) : Function.Injective (toWithLpLinearMap p) := by
  intro f g hfg
  have hpair := congrArg WithLp.ofLp hfg
  exact ext_of_eval_zero_derivBergman (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

/-- The closed subspace $D_0^p = \{f \in D^p : f(0) = 0\}$ of functions vanishing at the origin. -/
def zeroSubspace (p : ℝ) : Submodule ℂ (DiskDirichletSpace p) where
  carrier := {f | f 0 = 0}
  add_mem' {a b} ha hb := by
    change a 0 = 0 at ha
    change b 0 = 0 at hb
    change (a + b) 0 = 0
    rw [add_apply, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {f} hf := by
    change f 0 = 0 at hf
    change (c • f) 0 = 0
    rw [smul_apply, hf, mul_zero]

@[simp, grind =]
theorem mem_zeroSubspace_iff (f : DiskDirichletSpace p) :
    f ∈ zeroSubspace p ↔ f 0 = 0 :=
  Iff.rfl

end BasicAPI

/-! ### Banach Space Structure and Isometric Identifications -/

section NormedStructure

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma p_pos : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma toReal_ofReal_p_pos : 0 < (ENNReal.ofReal p).toReal := by
  rw [ENNReal.toReal_ofReal p_pos.le]; exact p_pos

/-- `NormedAddCommGroup` structure on `DiskDirichletSpace p` induced by the canonical map
`f ↦ (f 0, f.derivBergman)` into `WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiskDirichletSpace p) :=
  NormedAddCommGroup.induced (DiskDirichletSpace p)
    (WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p))
    (toWithLpLinearMap p).toAddMonoidHom (toWithLpLinearMap_injective p)

/-- Complex `NormedSpace` structure on `DiskDirichletSpace p`. -/
instance instNormedSpace : NormedSpace ℂ (DiskDirichletSpace p) :=
  NormedSpace.induced ℂ (DiskDirichletSpace p)
    (WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p)) (toWithLpLinearMap p)

/-- Real `NormedSpace` structure on `DiskDirichletSpace p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (DiskDirichletSpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskDirichletSpace p)

end NormedStructure

section BanachStructure

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The canonical linear isometric equivalence
`DiskDirichletSpace p ≃ₗᵢ[ℂ] WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p)`,
mapping `f` to `(f 0, f.derivBergman)`. -/
def toWithLpEquiv :
    DiskDirichletSpace p ≃ₗᵢ[ℂ] WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p) where
  toLinearMap := toWithLpLinearMap p
  invFun x := ofZeroDeriv x.fst x.snd
  left_inv f := ext_of_eval_zero_derivBergman (ofZeroDeriv_apply_zero _ _)
    (derivBergman_ofZeroDeriv _ _)
  right_inv x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (ofZeroDeriv_apply_zero _ _) rfl
  norm_map' _ := rfl

/-- `DiskDirichletSpace p` ($1 \le p < \infty$) is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace (DiskDirichletSpace p) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      ((toWithLpEquiv p).isometry.uniformContinuous.comp_cauchySeq hf)
    refine ⟨(toWithLpEquiv p).symm u, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      ((toWithLpEquiv p).symm.continuous.tendsto u).comp hu

end BanachStructure

section NormLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskDirichletSpace.toWithLpEquiv`. -/
theorem toWithLpEquiv_def (f : DiskDirichletSpace p) :
    toWithLpEquiv p f = WithLp.toLp (ENNReal.ofReal p) (f 0, f.derivBergman) :=
  rfl

@[simp, grind =]
theorem toWithLpEquiv_symm_apply (x : WithLp (ENNReal.ofReal p) (ℂ × DiskBergmanSpace p)) :
    (toWithLpEquiv p).symm x = ofZeroDeriv x.fst x.snd :=
  rfl

/-- Exact Dirichlet norm formula:
`‖f‖ = (‖f 0‖ ^ p + ‖f.derivBergman‖ ^ p) ^ (1 / p)`. -/
theorem norm_eq (f : DiskDirichletSpace p) :
    ‖f‖ = (‖f 0‖ ^ p + ‖f.derivBergman‖ ^ p) ^ (1 / p) := by
  change ‖toWithLpLinearMap p f‖ = _
  rw [WithLp.prod_norm_eq_add (toReal_ofReal_p_pos (p := p)), ENNReal.toReal_ofReal p_pos.le]
  rfl

/-- Exact `p`-th power Dirichlet norm formula:
`‖f‖ ^ p = ‖f 0‖ ^ p + ‖f.derivBergman‖ ^ p`. -/
theorem norm_rpow_eq (f : DiskDirichletSpace p) :
    ‖f‖ ^ p = ‖f 0‖ ^ p + ‖f.derivBergman‖ ^ p := by
  rw [norm_eq, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)), one_div_mul_cancel p_pos.ne', Real.rpow_one]

/-- Sharp evaluation bound at the origin: `‖f 0‖ ≤ ‖f‖`. -/
theorem norm_apply_zero_le (f : DiskDirichletSpace p) : ‖f 0‖ ≤ ‖f‖ := by
  have hpow : ‖f 0‖ ^ p ≤ ‖f‖ ^ p := by
    rw [norm_rpow_eq]
    linarith [Real.rpow_nonneg (norm_nonneg f.derivBergman) p]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) p_pos).mp hpow

/-- Sharp derivative bound: `‖f.derivBergman‖ ≤ ‖f‖`. -/
theorem norm_derivBergman_le (f : DiskDirichletSpace p) : ‖f.derivBergman‖ ≤ ‖f‖ := by
  have hpow : ‖f.derivBergman‖ ^ p ≤ ‖f‖ ^ p := by
    rw [norm_rpow_eq]
    linarith [Real.rpow_nonneg (norm_nonneg (f 0)) p]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) p_pos).mp hpow

/-- Triangle-style upper bound `‖f‖ ≤ ‖f 0‖ + ‖f.derivBergman‖`. -/
theorem norm_le_add (f : DiskDirichletSpace p) : ‖f‖ ≤ ‖f 0‖ + ‖f.derivBergman‖ := by
  have h1 : f = ofZeroDeriv (f 0) 0 + ofZeroDeriv 0 f.derivBergman := by
    apply ext_of_eval_zero_derivBergman
    · simp
    · simp
  have hn1 : ‖ofZeroDeriv (f 0) (0 : DiskBergmanSpace p)‖ = ‖f 0‖ := by
    rw [norm_eq, ofZeroDeriv_apply_zero, derivBergman_ofZeroDeriv, norm_zero,
      Real.zero_rpow p_pos.ne', add_zero, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel p_pos.ne', Real.rpow_one]
  have hn2 : ‖ofZeroDeriv (0 : ℂ) f.derivBergman‖ = ‖f.derivBergman‖ := by
    rw [norm_eq, ofZeroDeriv_apply_zero, derivBergman_ofZeroDeriv, norm_zero,
      Real.zero_rpow p_pos.ne', zero_add, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel p_pos.ne', Real.rpow_one]
  conv_lhs => rw [h1]
  exact (norm_add_le _ _).trans_eq (by rw [hn1, hn2])

end NormLemmas

section DerivOpAndZeroSubspace

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The bounded differentiation operator
`derivOp p : DiskDirichletSpace p →L[ℂ] DiskBergmanSpace p`, sending `f` to `f.derivBergman`. -/
def derivOp : DiskDirichletSpace p →L[ℂ] DiskBergmanSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.derivBergman
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_derivBergman_le)

/-- Differentiation is a linear isometric equivalence from the zero-at-origin subspace
`zeroSubspace p` ($D_0^p = \{f \in D^p : f(0) = 0\}$) onto `DiskBergmanSpace p`. -/
def zeroSubspaceEquivBergman : zeroSubspace p ≃ₗᵢ[ℂ] DiskBergmanSpace p where
  toFun f := f.val.derivBergman
  invFun g := ⟨ofZeroDeriv 0 g, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    have hf0 : f.val 0 = 0 := f.property
    exact Subtype.ext <| ext_of_eval_zero_derivBergman
      (by rw [ofZeroDeriv_apply_zero, hf0]) (derivBergman_ofZeroDeriv _ _)
  right_inv _ := rfl
  norm_map' f := by
    change ‖f.val.derivBergman‖ = ‖f.val‖
    have hf0 : f.val 0 = 0 := f.property
    rw [norm_eq, hf0, norm_zero, Real.zero_rpow p_pos.ne', zero_add,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel p_pos.ne', Real.rpow_one]

end DerivOpAndZeroSubspace

section DerivOpLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp, grind =]
theorem derivOp_apply (f : DiskDirichletSpace p) : derivOp p f = f.derivBergman :=
  rfl

/-- Operator norm bound `‖derivOp p‖ ≤ 1`. -/
theorem norm_derivOp_le : ‖derivOp p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =]
theorem zeroSubspaceEquivBergman_apply (f : zeroSubspace p) :
    zeroSubspaceEquivBergman p f = f.val.derivBergman :=
  rfl

@[simp, grind =]
theorem zeroSubspaceEquivBergman_symm_apply (g : DiskBergmanSpace p) :
    (zeroSubspaceEquivBergman p).symm g = ⟨ofZeroDeriv 0 g, by simp⟩ :=
  rfl

end DerivOpLemmas

/-! ### Point-Evaluation and Taylor Coefficient Functionals -/

section PointEvalAndTaylor

variable {p : ℝ} [Fact (1 ≤ p)]

/-- General interior point-evaluation bound valid for every $1 \le p < \infty$:
`‖f z‖ ≤ (1 + (1 - ‖z‖ ^ 2) ^ (-(2 / p))) * ‖f‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_le (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + (1 - ‖z‖ ^ 2) ^ (-(2 / p))) * ‖f‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hftc : f z = f 0 + ∫ t in (0 : ℝ)..1, z * f.derivBergman ((t : ℂ) * z) :=
    eq_add_of_sub_eq' (f.sub_apply_zero_eq_integral hz)
  have hint_le : ‖∫ t in (0 : ℝ)..1, z * f.derivBergman ((t : ℂ) * z)‖ ≤
      (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * ‖f.derivBergman‖ := by
    have hpt : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖z * f.derivBergman ((t : ℂ) * z)‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * ‖f.derivBergman‖ := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have htzB : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ht_icc hz
      have htz_norm : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_of_nonneg ht_icc.1]
        exact mul_le_of_le_one_left (norm_nonneg z) ht_icc.2
      have hpow : (1 - ‖(t : ℂ) * z‖ ^ 2) ^ (-(2 / p)) ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) :=
        Real.rpow_le_rpow_of_nonpos h1z_pos
          (by nlinarith [norm_nonneg ((t : ℂ) * z), norm_nonneg z])
          (neg_nonpos.mpr (div_nonneg zero_le_two (p_pos (p := p)).le))
      rw [norm_mul]
      calc
        ‖z‖ * ‖f.derivBergman ((t : ℂ) * z)‖
            ≤ 1 * ((1 - ‖(t : ℂ) * z‖ ^ 2) ^ (-(2 / p)) * ‖f.derivBergman‖) :=
              mul_le_mul hz_lt.le (f.derivBergman.norm_eval_le htzB) (norm_nonneg _) zero_le_one
        _ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * ‖f.derivBergman‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 - ‖z‖ ^ 2) ^
      (-(2 / p)) * ‖f.derivBergman‖) hpt
    simpa using hnorm_le
  rw [hftc]
  calc
    ‖f 0 + ∫ t in (0 : ℝ)..1, z * f.derivBergman ((t : ℂ) * z)‖
        ≤ ‖f 0‖ + ‖∫ t in (0 : ℝ)..1, z * f.derivBergman ((t : ℂ) * z)‖ := norm_add_le _ _
    _ ≤ ‖f‖ + (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * ‖f‖ :=
          add_le_add f.norm_apply_zero_le
            (hint_le.trans (mul_le_mul_of_nonneg_left f.norm_derivBergman_le
              (Real.rpow_nonneg h1z_pos.le _)))
    _ = (1 + (1 - ‖z‖ ^ 2) ^ (-(2 / p))) * ‖f‖ := by ring

end PointEvalAndTaylor

section Functionals

variable (p : ℝ) [Fact (1 ≤ p)]

/-- Bounded point-evaluation functional `f ↦ f z` on `DiskDirichletSpace p`
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DiskDirichletSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 + (1 - ‖z‖ ^ 2) ^ (-(2 / p))) (fun f ↦ f.norm_eval_le hz)

/-- Bounded `n`-th Taylor coefficient functional `f ↦ (n!)⁻¹ * iteratedDeriv n f 0`
on `DiskDirichletSpace p`. -/
def taylorCoeffCLM (n : ℕ) : DiskDirichletSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        have hfc : ContDiffAt ℂ n f 0 :=
          (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        have hgc : ContDiffAt ℂ n g 0 :=
          (g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n ((f : ℂ → ℂ) + (g : ℂ → ℂ)) 0 = _
        rw [iteratedDeriv_add hfc hgc, mul_add]
      map_smul' := fun c f ↦ by
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z ↦ c * f z) 0 = _
        rw [iteratedDeriv_const_mul_field c, RingHom.id_apply, smul_eq_mul]; ring }
    (2 ^ n * (1 + (3 / 4 : ℝ) ^ (-(2 / p))))
    (fun f ↦ by
      have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) (1 / 2)) :=
        ⟨f.differentiableOn.mono (ball_subset_ball (by norm_num)),
          f.continuousOn.mono (closure_ball_subset_closedBall.trans
            (closedBall_subset_ball (by norm_num)))⟩
      have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
        (R := 1 / 2) (C := (1 + (3 / 4 : ℝ) ^ (-(2 / p))) * ‖f‖) (by norm_num) hdiff
        fun w hw ↦ by
          have hw_norm : ‖w‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hw
          have hev := f.norm_eval_le (by rw [mem_ball_zero_iff, hw_norm]; norm_num)
          rwa [hw_norm, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num] at hev
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc
        (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
            ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * ((1 + (3 / 4 : ℝ) ^ (-(2 / p))) * ‖f‖) /
                (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
        _ = 2 ^ n * (1 + (3 / 4 : ℝ) ^ (-(2 / p))) * ‖f‖ := by
              rw [one_div, inv_pow, div_inv_eq_mul]; field_simp [hfac.ne'])

end Functionals

section FunctionalLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (f : DiskDirichletSpace p) :
    evalCLM p z hz f = f z :=
  rfl

@[simp, grind =]
theorem taylorCoeffCLM_apply (n : ℕ) (f : DiskDirichletSpace p) :
    taylorCoeffCLM p n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  rfl

/-- Relationship between the Taylor coefficients of `f : DiskDirichletSpace p` and those of
its derivative `f.derivBergman`:
`DiskBergmanSpace.taylorCoeffCLM p n f.derivBergman = (n + 1) * taylorCoeffCLM p (n + 1) f`. -/
theorem taylorCoeffCLM_derivBergman (f : DiskDirichletSpace p) (n : ℕ) :
    DiskBergmanSpace.taylorCoeffCLM p n f.derivBergman =
      ((n + 1 : ℂ)) * taylorCoeffCLM p (n + 1) f := by
  have heq : (f.derivBergman : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
    exact (f.deriv_eq_derivBergman hw).symm
  rw [DiskBergmanSpace.taylorCoeffCLM_apply, taylorCoeffCLM_apply, heq.iteratedDeriv_eq,
    ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hne : ((n + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]

/-- Every `f : DiskDirichletSpace p` is represented on `Metric.ball (0 : ℂ) 1` by its Taylor
series with coefficients `taylorCoeffCLM p n f`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM p n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    simp only [taylorCoeffCLM_apply, sub_zero, smul_eq_mul]; ring

/-- Two elements of `DiskDirichletSpace p` with identical Taylor coefficients at `0` are equal. -/
theorem ext_of_taylorCoeffCLM_eq {f g : DiskDirichletSpace p}
    (h : ∀ n : ℕ, taylorCoeffCLM p n f = taylorCoeffCLM p n g) : f = g :=
  ext fun z hz ↦ (f.hasSum_taylorCoeffCLM_mul_pow hz).unique
    (by simpa [h] using g.hasSum_taylorCoeffCLM_mul_pow hz)

end FunctionalLemmas

/-! ### Conjugation Involution -/

section ConjugationInvolution

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ star (f (star w))) (star (deriv f (star z))) z := by
  have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hd : HasDerivAt f (deriv f (star z)) (star z) :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  have hmap : Tendsto (star : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (star z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_star.tendsto z).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw ↦ by
        simpa [mem_compl_iff, mem_singleton_iff] using
          (star_injective.ne (mem_compl_singleton_iff.mp hw)))
  have hlim : Tendsto (fun w : ℂ ↦ star (slope f (star z) (star w))) (𝓝[≠] z)
      (𝓝 (star (deriv f (star z)))) :=
    (continuous_star.tendsto _).comp (hd.comp hmap)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun w _ ↦ ?_)
  simp [slope_def_field]

/-- Conjugate-linear isometric involution `f ↦ (z ↦ star (f (star z)))` on
`DiskDirichletSpace p`. -/
def conjInvolution (p : ℝ) [Fact (1 ≤ p)] :
    DiskDirichletSpace p ≃ₗᵢ⋆[ℂ] DiskDirichletSpace p where
  toFun f :=
    { toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ star (f (star z)))
      differentiableOn' :=
        (DiskBergmanSpace.differentiableOn_conj_comp_conj f.differentiableOn).congr fun _ hz ↦
          indicator_of_mem hz _
      derivBergman := DiskBergmanSpace.conjInvolution p f.derivBergman
      deriv_eq' := fun z hz ↦ by
        have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
        rw [deriv_indicator_ball_eq hz, (hasDerivAt_conj_comp_conj f.differentiableOn hz).deriv,
          f.deriv_eq_derivBergman hsz, DiskBergmanSpace.conjInvolution_apply_of_mem _ hz]
      eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
  invFun f :=
    { toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ star (f (star z)))
      differentiableOn' :=
        (DiskBergmanSpace.differentiableOn_conj_comp_conj f.differentiableOn).congr fun _ hz ↦
          indicator_of_mem hz _
      derivBergman := DiskBergmanSpace.conjInvolution p f.derivBergman
      deriv_eq' := fun z hz ↦ by
        have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
        rw [deriv_indicator_ball_eq hz, (hasDerivAt_conj_comp_conj f.differentiableOn hz).deriv,
          f.deriv_eq_derivBergman hsz, DiskBergmanSpace.conjInvolution_apply_of_mem _ hz]
      eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
  map_add' f g := by
    ext z hz
    change (ball (0 : ℂ) 1).indicator (fun w ↦ star ((f + g) (star w))) z =
      (ball (0 : ℂ) 1).indicator (fun w ↦ star (f (star w))) z +
        (ball (0 : ℂ) 1).indicator (fun w ↦ star (g (star w))) z
    simp [hz]
  map_smul' c f := by
    ext z hz
    change (ball (0 : ℂ) 1).indicator (fun w ↦ star ((c • f) (star w))) z =
      (starRingEnd ℂ) c * (ball (0 : ℂ) 1).indicator (fun w ↦ star (f (star w))) z
    simp [hz]
  left_inv f := by
    ext z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
    change (ball (0 : ℂ) 1).indicator
      (fun w ↦ star ((ball (0 : ℂ) 1).indicator (fun u ↦ star (f (star u))) (star w))) z = f z
    rw [indicator_of_mem hz, indicator_of_mem hsz, star_star, star_star]
  right_inv f := by
    ext z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
    change (ball (0 : ℂ) 1).indicator
      (fun w ↦ star ((ball (0 : ℂ) 1).indicator (fun u ↦ star (f (star u))) (star w))) z = f z
    rw [indicator_of_mem hz, indicator_of_mem hsz, star_star, star_star]
  norm_map' f := by
    let F : DiskDirichletSpace p :=
      { toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ star (f (star z)))
        differentiableOn' :=
          (DiskBergmanSpace.differentiableOn_conj_comp_conj f.differentiableOn).congr fun _ hz ↦
            indicator_of_mem hz _
        derivBergman := DiskBergmanSpace.conjInvolution p f.derivBergman
        deriv_eq' := fun z hz ↦ by
          have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
          rw [deriv_indicator_ball_eq hz, (hasDerivAt_conj_comp_conj f.differentiableOn hz).deriv,
            f.deriv_eq_derivBergman hsz, DiskBergmanSpace.conjInvolution_apply_of_mem _ hz]
        eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
    change ‖F‖ = ‖f‖
    have h0 : F 0 = star (f 0) := by
      change (ball (0 : ℂ) 1).indicator (fun w ↦ star (f (star w))) 0 = _
      rw [indicator_of_mem (mem_ball_self zero_lt_one), star_zero]
    rw [norm_eq, norm_eq, h0, norm_star]
    change (‖f 0‖ ^ p + ‖DiskBergmanSpace.conjInvolution p f.derivBergman‖ ^ p) ^ (1 / p) = _
    rw [(DiskBergmanSpace.conjInvolution p).norm_map]

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskDirichletSpace.conjInvolution`. -/
theorem conjInvolution_def (f : DiskDirichletSpace p) (z : ℂ) :
    conjInvolution p f z = (ball (0 : ℂ) 1).indicator (fun w ↦ star (f (star w))) z :=
  rfl

@[simp, grind =]
theorem conjInvolution_apply_of_mem (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    conjInvolution p f z = star (f (star z)) := by
  rw [conjInvolution_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `conjInvolution p f` vanishes. -/
@[grind =]
theorem conjInvolution_apply_of_notMem (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    conjInvolution p f z = 0 := by
  rw [conjInvolution_def, indicator_of_notMem hz]

@[simp]
theorem conjInvolution_symm : (conjInvolution p).symm = conjInvolution p :=
  rfl

end ConjugationInvolution

/-! ### Radial Dilations and Polynomial Density -/

section RadDilDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- Derivative of the radial dilation of `f : DiskDirichletSpace p` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_radDil_apply (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w))) z =
      ((r : ℂ) • DiskBergmanSpace.radDil p r hr0 hr1 f.derivBergman) z := by
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ⟨hr0, hr1⟩ hz
  rw [deriv_indicator_ball_eq hz]
  have hf' : HasDerivAt f (f.derivBergman ((r : ℂ) * z)) ((r : ℂ) * z) := by
    rw [← f.deriv_eq_derivBergman hrz]
    exact (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hrz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (r : ℂ)
  have hcomp : HasDerivAt (fun w : ℂ ↦ f ((r : ℂ) * w)) (f.derivBergman ((r : ℂ) * z) * (r : ℂ))
      z :=
    hf'.comp z hlin
  rw [hcomp.deriv, DiskBergmanSpace.smul_apply,
    DiskBergmanSpace.radDil_apply_of_mem _ _ _ _ hz, mul_comm]

/-- Contractive radial dilation operator `f ↦ (z ↦ f (r * z))` on `DiskDirichletSpace p`
for `0 ≤ r ≤ 1`. -/
def radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    DiskDirichletSpace p →L[ℂ] DiskDirichletSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ f ((r : ℂ) * z))
          differentiableOn' := by
            have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
              f.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id)
                (fun _ hz ↦ real_mul_mem_ball ⟨hr0, hr1⟩ hz)
            exact hdiff.congr fun _ hz ↦ indicator_of_mem hz _
          derivBergman := (r : ℂ) • DiskBergmanSpace.radDil p r hr0 hr1 f.derivBergman
          deriv_eq' := fun _ hz ↦ deriv_radDil_apply p r hr0 hr1 f hz
          eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
      map_add' := fun f g ↦ by
        ext z hz
        change (ball (0 : ℂ) 1).indicator (fun w ↦ (f + g) ((r : ℂ) * w)) z =
          (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z +
            (ball (0 : ℂ) 1).indicator (fun w ↦ g ((r : ℂ) * w)) z
        simp [hz]
      map_smul' := fun c f ↦ by
        ext z hz
        change (ball (0 : ℂ) 1).indicator (fun w ↦ (c • f) ((r : ℂ) * w)) z =
          c * (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z
        simp [hz] }
    1 (fun f ↦ by
      rw [one_mul]
      let F : DiskDirichletSpace p :=
        { toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ f ((r : ℂ) * z))
          differentiableOn' := by
            have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
              f.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id)
                (fun _ hz ↦ real_mul_mem_ball ⟨hr0, hr1⟩ hz)
            exact hdiff.congr fun _ hz ↦ indicator_of_mem hz _
          derivBergman := (r : ℂ) • DiskBergmanSpace.radDil p r hr0 hr1 f.derivBergman
          deriv_eq' := fun _ hz ↦ deriv_radDil_apply p r hr0 hr1 f hz
          eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
      change ‖F‖ ≤ ‖f‖
      have h0 : F 0 = f 0 := by
        change (ball (0 : ℂ) 1).indicator (fun z ↦ f ((r : ℂ) * z)) 0 = f 0
        rw [indicator_of_mem (mem_ball_self zero_lt_one), mul_zero]
      have hd_le : ‖F.derivBergman‖ ≤ ‖f.derivBergman‖ := by
        change ‖(r : ℂ) • DiskBergmanSpace.radDil p r hr0 hr1 f.derivBergman‖ ≤ ‖f.derivBergman‖
        rw [norm_smul, Complex.norm_of_nonneg hr0]
        calc
          r * ‖DiskBergmanSpace.radDil p r hr0 hr1 f.derivBergman‖
              ≤ 1 * ‖f.derivBergman‖ :=
                mul_le_mul hr1 (DiskBergmanSpace.norm_radDil_le r hr0 hr1 f.derivBergman)
                  (norm_nonneg _) zero_le_one
          _ = ‖f.derivBergman‖ := one_mul _
      have hpow : ‖F‖ ^ p ≤ ‖f‖ ^ p := by
        rw [norm_rpow_eq, norm_rpow_eq, h0]
        gcongr
        exact (p_pos (p := p)).le
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (p_pos (p := p))).mp hpow)

end RadDilDef

section RadialDensity

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskDirichletSpace.radDil`. -/
theorem radDil_def (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskDirichletSpace p) (z : ℂ) :
    radDil p r hr0 hr1 f z = (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z :=
  rfl

@[simp, grind =]
theorem radDil_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskDirichletSpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radDil p r hr0 hr1 f z = f ((r : ℂ) * z) := by
  rw [radDil_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `radDil p r hr0 hr1 f` vanishes. -/
@[grind =]
theorem radDil_apply_of_notMem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskDirichletSpace p)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    radDil p r hr0 hr1 f z = 0 := by
  rw [radDil_def, indicator_of_notMem hz]

@[simp, grind =]
theorem derivBergman_radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskDirichletSpace p) :
    (radDil p r hr0 hr1 f).derivBergman =
      (r : ℂ) • DiskBergmanSpace.radDil p r hr0 hr1 f.derivBergman :=
  rfl

/-- Radial dilations are contractions on `DiskDirichletSpace p`:
`‖radDil p r hr0 hr1 f‖ ≤ ‖f‖`. -/
theorem norm_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskDirichletSpace p) :
    ‖radDil p r hr0 hr1 f‖ ≤ ‖f‖ := by
  have h := (radDil p r hr0 hr1).le_opNorm f
  have hnorm : ‖radDil p r hr0 hr1‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖radDil p r hr0 hr1 f‖ ≤ ‖radDil p r hr0 hr1‖ * ‖f‖ := h
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Strong continuity of radial dilations as `r → 1⁻` in `DiskDirichletSpace p`. -/
theorem tendsto_radDil (f : DiskDirichletSpace p) :
    Tendsto (fun r : ℝ ↦ if h : 0 ≤ r ∧ r ≤ 1 then radDil p r h.1 h.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have hradA : Tendsto (fun r : ℝ ↦
        if h : 0 ≤ r ∧ r ≤ 1 then DiskBergmanSpace.radDil p r h.1 h.2 f.derivBergman
        else f.derivBergman) (𝓝[<] (1 : ℝ)) (𝓝 f.derivBergman) :=
    DiskBergmanSpace.tendsto_radDil f.derivBergman
  have hscal : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hderiv : Tendsto (fun r : ℝ ↦
        (r : ℂ) • (if h : 0 ≤ r ∧ r ≤ 1 then DiskBergmanSpace.radDil p r h.1 h.2 f.derivBergman
          else f.derivBergman)) (𝓝[<] (1 : ℝ)) (𝓝 f.derivBergman) := by
    simpa using hscal.smul hradA
  rw [Metric.tendsto_nhds] at hderiv ⊢
  intro ε hε
  filter_upwards [hderiv ε hε, Ioo_mem_nhdsLT zero_lt_one] with r hr ⟨hr0, hr1⟩
  have hcond : 0 ≤ r ∧ r ≤ 1 := ⟨hr0.le, hr1.le⟩
  split_ifs at hr ⊢
  rw [dist_eq_norm] at hr ⊢
  have hdiff0 : (radDil p r hcond.1 hcond.2 f - f) 0 = 0 := by
    rw [sub_apply, radDil_apply_of_mem _ _ _ _ (mem_ball_self zero_lt_one), mul_zero, sub_self]
  rw [norm_eq, hdiff0, norm_zero, Real.zero_rpow (p_pos (p := p)).ne', zero_add,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (p_pos (p := p)).ne', Real.rpow_one,
    derivBergman_sub, derivBergman_radDil]
  exact hr

/-- Polynomials (the `ℂ`-linear span of `DiskDirichletSpace.monomial p`) are dense in
`DiskDirichletSpace p`. -/
theorem dense_span_monomial :
    Dense (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskDirichletSpace p)) := by
  have hprim : ∀ q ∈ Submodule.span ℂ (Set.range (DiskBergmanSpace.monomial p)),
      ∃ P ∈ Submodule.span ℂ (Set.range (monomial p)), P 0 = 0 ∧ P.derivBergman = q := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨n, rfl⟩
      refine ⟨((n + 1 : ℂ)⁻¹) • monomial p (n + 1),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n + 1, rfl⟩), ?_, ?_⟩
      · simp [mem_ball_self zero_lt_one]
      · rw [derivBergman_smul, derivBergman_monomial_succ, smul_smul,
          inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]
    · exact ⟨0, Submodule.zero_mem _, rfl, rfl⟩
    · rintro _ _ _ _ ⟨P₁, hP₁, hP₁0, hP₁d⟩ ⟨P₂, hP₂, hP₂0, hP₂d⟩
      exact ⟨P₁ + P₂, Submodule.add_mem _ hP₁ hP₂, by simp [hP₁0, hP₂0], by simp [hP₁d, hP₂d]⟩
    · rintro c _ _ ⟨P, hP, hP0, hPd⟩
      exact ⟨c • P, Submodule.smul_mem _ c hP, by simp [hP0], by simp [hPd]⟩
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨q, hq_ball, hq_mem⟩ :=
    Metric.dense_iff.mp (DiskBergmanSpace.dense_span_monomial (p := p)) f.derivBergman ε hε
  obtain ⟨P, hP_mem, hP0, hPd⟩ := hprim q hq_mem
  let Q : DiskDirichletSpace p := f 0 • monomial p 0 + P
  have hQ_mem : Q ∈ Submodule.span ℂ (Set.range (monomial p)) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) hP_mem
  refine ⟨Q, ?_, hQ_mem⟩
  rw [Metric.mem_ball, dist_eq_norm] at hq_ball ⊢
  have h0 : (Q - f) 0 = 0 := by
    simp [Q, hP0, mem_ball_self zero_lt_one]
  rw [norm_eq, h0, norm_zero, Real.zero_rpow (p_pos (p := p)).ne', zero_add,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (p_pos (p := p)).ne', Real.rpow_one]
  simpa [Q, hPd] using hq_ball

end RadialDensity

end DiskDirichletSpace

end Complex
