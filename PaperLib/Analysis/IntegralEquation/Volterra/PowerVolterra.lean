module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Non-Lipschitz Power-Law Volterra Integral Equations

This module develops existence, sharp power-law a priori bounds, uniqueness among strictly
positive solutions, and non-uniqueness witnesses for nonlinear Volterra integral equations with
sublinear power-law left-hand side on `[0, X]`:
$$y(z)^{m + 1} = \int_0^z K(z, s)\,y(s)\,ds \qquad (z \in [0, X],\; m > 0),$$
where the jointly continuous kernel $K$ satisfies two-sided power bounds
$K_- (z - s)^\gamma \le K(z, s) \le K_+ (z - s)^\gamma$ ($0 < K_- \le K_+$, $\gamma \ge 0$).

* **Solution predicate and Beta scaling constant**: `MeasureTheory.IsPowerVolterraSolOn` packages
  continuity, nonnegativity, and the integral identity on `[0, X]`, together with
  `MeasureTheory.powerVolterraBetaConst` and the exact Euler Beta scaling integral
  `MeasureTheory.integral_sub_rpow_mul_rpow_eq_beta`.
* **Existence via logarithmic Banach contraction**: `MeasureTheory.exists_isPowerVolterraSolOn`
  applies Banach's fixed-point theorem (`ContractingWith.exists_fixedPoint'`) in the closed
  order-bounded subset of `BoundedContinuousFunction (Set.Ioc 0 X) ℝ` via $y_w(z) = z^p e^{w(z)}$
  ($p = (\gamma + 1) / m$), yielding contraction factor $(m + 1)^{-1} < 1$ and continuous
  extension to $z = 0$.
* **Automatic power-law bounds**: `MeasureTheory.IsPowerVolterraSolOn.rpow_bounds_of_pos` proves
  that every continuous solution strictly positive on `(0, X]` automatically satisfies
  $c_- z^p \le y(z) \le c_+ z^p$ on `[0, X]` (via shifted sub-solutions for the lower bound and
  an exponent-bootstrap $q_k = p(1 - (m + 1)^{-k}) \uparrow p$ plus constant iteration for the
  upper bound).
* **Uniqueness and sharpness witnesses**: `MeasureTheory.IsPowerVolterraSolOn.eqOn_of_pos` and
  `MeasureTheory.existsUnique_pos_isPowerVolterraSolOn` establish uniqueness on `[0, X]` among
  solutions strictly positive on `(0, X]` via the bounded ratio supremum, while
  `MeasureTheory.isPowerVolterraSolOn_constKernel`,
  `MeasureTheory.isPowerVolterraSolOn_shifted_constKernel`, and
  `MeasureTheory.exists_distinct_isPowerVolterraSolOn_constKernel` provide exact constant-kernel
  solutions and demonstrate that strict positivity on all of `(0, X]` cannot be dropped.

## Main declarations

* `MeasureTheory.IsPowerVolterraSolOn`, `MeasureTheory.isPowerVolterraSolOn_def`,
  `MeasureTheory.isPowerVolterraSolOn_iff`, `MeasureTheory.IsPowerVolterraSolOn.continuousOn`,
  `MeasureTheory.IsPowerVolterraSolOn.nonneg`, `MeasureTheory.IsPowerVolterraSolOn.integral_eq`,
  `MeasureTheory.IsPowerVolterraSolOn.apply_zero`,
  `MeasureTheory.IsPowerVolterraSolOn.mono_right`.
* `MeasureTheory.powerVolterraBetaConst`, `MeasureTheory.powerVolterraBetaConst_def`,
  `MeasureTheory.powerVolterraBetaConst_pos`, `MeasureTheory.integral_sub_rpow_mul_rpow_eq_beta`.
* `MeasureTheory.exists_isPowerVolterraSolOn`.
* `MeasureTheory.IsPowerVolterraSolOn.rpow_bounds_of_pos`.
* `MeasureTheory.IsPowerVolterraSolOn.eqOn_of_pos`,
  `MeasureTheory.existsUnique_pos_isPowerVolterraSolOn`.
* `MeasureTheory.isPowerVolterraSolOn_constKernel`,
  `MeasureTheory.isPowerVolterraSolOn_shifted_constKernel`,
  `MeasureTheory.exists_distinct_isPowerVolterraSolOn_constKernel`.

## References

* Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, *Second order scheme for self-similar
  solutions of a time-fractional porous medium equation on the half-line*, arXiv:2106.05138
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped NNReal Topology

namespace MeasureTheory

/-! ### 1. Power-Law Volterra Solutions and Beta Scaling Constant -/

section DefsAndBeta

/-- A function `y : ℝ → ℝ` is a continuous nonnegative solution on `[0, X]` of the power-law
Volterra integral equation with kernel `K` and exponent `m` if `y` is continuous and nonnegative
on `[0, X]` and satisfies `y z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y s` for all `z ∈ [0, X]`. -/
def IsPowerVolterraSolOn (K : ℝ → ℝ → ℝ) (m X : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc 0 X) ∧ (∀ z ∈ Icc 0 X, 0 ≤ y z) ∧
    ∀ z ∈ Icc 0 X, y z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y s

/-- Definitional equation for `MeasureTheory.IsPowerVolterraSolOn`. -/
theorem isPowerVolterraSolOn_def (K : ℝ → ℝ → ℝ) (m X : ℝ) (y : ℝ → ℝ) :
    IsPowerVolterraSolOn K m X y =
      (ContinuousOn y (Icc 0 X) ∧ (∀ z ∈ Icc 0 X, 0 ≤ y z) ∧
        ∀ z ∈ Icc 0 X, y z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y s) := rfl

/-- Equivalence form of `MeasureTheory.IsPowerVolterraSolOn`. -/
@[simp, grind =]
theorem isPowerVolterraSolOn_iff {K : ℝ → ℝ → ℝ} {m X : ℝ} {y : ℝ → ℝ} :
    IsPowerVolterraSolOn K m X y ↔
      ContinuousOn y (Icc 0 X) ∧ (∀ z ∈ Icc 0 X, 0 ≤ y z) ∧
        ∀ z ∈ Icc 0 X, y z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y s :=
  Iff.rfl

/-- Continuity on `[0, X]` extracted from `MeasureTheory.IsPowerVolterraSolOn`. -/
theorem IsPowerVolterraSolOn.continuousOn {K : ℝ → ℝ → ℝ} {m X : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y) : ContinuousOn y (Icc 0 X) :=
  hy.1

/-- Pointwise nonnegativity on `[0, X]` extracted from `MeasureTheory.IsPowerVolterraSolOn`. -/
theorem IsPowerVolterraSolOn.nonneg {K : ℝ → ℝ → ℝ} {m X : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y) {z : ℝ} (hz : z ∈ Icc 0 X) : 0 ≤ y z :=
  hy.2.1 z hz

/-- Integral identity on `[0, X]` extracted from `MeasureTheory.IsPowerVolterraSolOn`. -/
theorem IsPowerVolterraSolOn.integral_eq {K : ℝ → ℝ → ℝ} {m X : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y) {z : ℝ} (hz : z ∈ Icc 0 X) :
    y z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y s :=
  hy.2.2 z hz

/-- Any continuous nonnegative power-law Volterra solution on `[0, X]` (`0 ≤ X`) vanishes at `0`. -/
theorem IsPowerVolterraSolOn.apply_zero {K : ℝ → ℝ → ℝ} {m X : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y) (hX : 0 ≤ X) : y 0 = 0 := by
  have hz : (0 : ℝ) ∈ Icc 0 X := ⟨le_rfl, hX⟩
  have h0 : y 0 ^ (m + 1) = 0 := by simpa using hy.integral_eq hz
  rcases eq_or_lt_of_le (hy.nonneg hz) with hy0 | hy0
  · exact hy0.symm
  · exact absurd h0 (Real.rpow_pos_of_pos hy0 _).ne'

/-- Restriction of a power-law Volterra solution from `[0, X]` to `[0, X']` for `X' ≤ X`. -/
theorem IsPowerVolterraSolOn.mono_right {K : ℝ → ℝ → ℝ} {m X X' : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y) (hX' : X' ≤ X) : IsPowerVolterraSolOn K m X' y :=
  ⟨hy.1.mono (Icc_subset_Icc_right hX'), fun z hz ↦ hy.2.1 z (Icc_subset_Icc_right hX' hz),
    fun z hz ↦ hy.2.2 z (Icc_subset_Icc_right hX' hz)⟩

/-- The Euler Beta scaling constant `K_val * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1)`
governing the exact leading coefficient of power-law Volterra solutions. -/
noncomputable def powerVolterraBetaConst (K_val γ m : ℝ) : ℝ :=
  K_val * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1)

/-- Definitional equation for `MeasureTheory.powerVolterraBetaConst`. -/
theorem powerVolterraBetaConst_def (K_val γ m : ℝ) :
    powerVolterraBetaConst K_val γ m =
      K_val * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) := rfl

/-- Positivity of `MeasureTheory.powerVolterraBetaConst` for `0 < K_val`, `0 ≤ γ`, and `0 < m`. -/
theorem powerVolterraBetaConst_pos {K_val γ m : ℝ}
    (hK : 0 < K_val) (hγ : 0 ≤ γ) (hm : 0 < m) :
    0 < powerVolterraBetaConst K_val γ m :=
  mul_pos hK (ProbabilityTheory.beta_pos (by linarith) (by positivity))

private lemma intervalIntegrable_sub_rpow_mul_rpow {γ q z : ℝ}
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ (z - s) ^ γ * s ^ q) volume a b := by
  have hcont : Continuous fun s : ℝ ↦ (z - s) ^ γ * s ^ q :=
    ((Real.continuous_rpow_const hγ).comp (continuous_const.sub continuous_id)).mul
      (Real.continuous_rpow_const hq)
  exact hcont.intervalIntegrable a b

private lemma integral_sub_rpow_mul_rpow {γ q z : ℝ}
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hz : 0 ≤ z) :
    ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ q =
      ProbabilityTheory.beta (γ + 1) (q + 1) * z ^ (γ + q + 1) := by
  rcases eq_or_lt_of_le hz with rfl | hz0
  · have hpow : γ + q + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hpow]
  · have hscale : ∫ t in (0 : ℝ)..1, (z - z * t) ^ γ * (z * t) ^ q =
        z⁻¹ * ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ q := by
      simpa [mul_zero, mul_one, smul_eq_mul] using
        (intervalIntegral.integral_comp_mul_left (f := fun s : ℝ ↦ (z - s) ^ γ * s ^ q)
          (a := (0 : ℝ)) (b := 1) hz0.ne')
    have hcongr : ∫ t in (0 : ℝ)..1, (z - z * t) ^ γ * (z * t) ^ q =
        (z ^ γ * z ^ q) * ∫ t in (0 : ℝ)..1, t ^ ((q + 1) - 1) * (1 - t) ^ ((γ + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      have hsub : z - z * t = z * (1 - t) := by ring
      rw [hsub, Real.mul_rpow hz0.le h1t, Real.mul_rpow hz0.le ht.1, add_sub_cancel_right,
        add_sub_cancel_right]
      ring
    have hbeta : ∫ t in (0 : ℝ)..1, t ^ ((q + 1) - 1) * (1 - t) ^ ((γ + 1) - 1) =
        ProbabilityTheory.beta (γ + 1) (q + 1) := by
      rw [TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
        ProbabilityTheory.beta_comm]
    have hmul : z * (z ^ γ * z ^ q) = z ^ (γ + q + 1) := by
      calc z * (z ^ γ * z ^ q)
          = z ^ (1 : ℝ) * z ^ γ * z ^ q := by rw [Real.rpow_one]; ring
        _ = z ^ (1 + γ) * z ^ q := by rw [← Real.rpow_add hz0]
        _ = z ^ (1 + γ + q) := by rw [← Real.rpow_add hz0]
        _ = z ^ (γ + q + 1) := by ring_nf
    calc ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ q
        = z * (z⁻¹ * ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ q) := by
          rw [← mul_assoc, mul_inv_cancel₀ hz0.ne', one_mul]
      _ = z * ∫ t in (0 : ℝ)..1, (z - z * t) ^ γ * (z * t) ^ q := by rw [hscale]
      _ = (z * (z ^ γ * z ^ q)) *
            ∫ t in (0 : ℝ)..1, t ^ ((q + 1) - 1) * (1 - t) ^ ((γ + 1) - 1) := by
          rw [hcongr]; ring
      _ = ProbabilityTheory.beta (γ + 1) (q + 1) * z ^ (γ + q + 1) := by
          rw [hbeta, hmul, mul_comm]

/-- **Exact Euler Beta scaling integral** for power-law Volterra kernels: for `0 < m`, `0 ≤ γ`,
and `0 ≤ z`, `∫ s in 0..z, (z - s) ^ γ * s ^ ((γ + 1) / m)` equals
`beta (γ + 1) ((γ + 1) / m + 1) * z ^ ((m + 1) * ((γ + 1) / m))`. -/
theorem integral_sub_rpow_mul_rpow_eq_beta {m γ z : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hz : 0 ≤ z) :
    ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ ((γ + 1) / m) =
      ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * z ^ ((m + 1) * ((γ + 1) / m)) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hexp : γ + (γ + 1) / m + 1 = (m + 1) * ((γ + 1) / m) := by
    field_simp [hm.ne']
    ring
  simpa only [hexp] using integral_sub_rpow_mul_rpow hγ hp hz

private lemma integral_sub_rpow_mul_sub_rpow {γ q δ z : ℝ}
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hδz : δ ≤ z) :
    ∫ s in δ..z, (z - s) ^ γ * (s - δ) ^ q =
      ProbabilityTheory.beta (γ + 1) (q + 1) * (z - δ) ^ (γ + q + 1) := by
  have hshift : ∫ s in δ..z, (z - s) ^ γ * (s - δ) ^ q =
      ∫ u in (0 : ℝ)..(z - δ), ((z - δ) - u) ^ γ * u ^ q := by
    have h := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ ↦ ((z - δ) - u) ^ γ * u ^ q) (a := δ) (b := z) δ
    simp only [sub_self] at h
    refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans h
    ring_nf
  rw [hshift, integral_sub_rpow_mul_rpow hγ hq (sub_nonneg.2 hδz)]

end DefsAndBeta

/-! ### 2. Continuous Volterra Integrals and Contraction Existence -/

section Existence

private lemma continuousOn_scalarVolterraOp {K : ℝ → ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hK : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 X)) :
    ContinuousOn (fun z ↦ ∫ s in (0 : ℝ)..z, K z s * y s) (Icc 0 X) := by
  let proj := Set.projIcc 0 X hX
  have hmap : Continuous (fun p : ℝ × ℝ ↦ ((proj p.1 : ℝ), (proj p.2 : ℝ))) := by fun_prop
  have hK_proj : Continuous (fun p : ℝ × ℝ ↦ K (proj p.1) (proj p.2)) :=
    hK.comp_continuous hmap fun p ↦ ⟨(proj p.1).property, (proj p.2).property⟩
  have hy_proj : Continuous (fun p : ℝ × ℝ ↦ y (proj p.2)) :=
    hy.comp_continuous (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd))
      fun p ↦ (proj p.2).property
  have hprim : Continuous (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, K (proj z) (proj s) * y (proj s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (hK_proj.mul hy_proj) continuous_id
  refine hprim.continuousOn.congr fun z hz ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Icc 0 X := uIcc_subset_Icc ⟨le_rfl, hX⟩ hz hs
  simp [proj, Set.projIcc_of_mem hX hz, Set.projIcc_of_mem hX hs_mem]

private lemma intervalIntegrable_kernel_mul {K : ℝ → ℝ → ℝ} {X : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 X)) {z a b : ℝ}
    (hz : z ∈ Icc 0 X) (ha : a ∈ Icc 0 z) (hb : b ∈ Icc 0 z) :
    IntervalIntegrable (fun s ↦ K z s * y s) volume a b := by
  have hKz : ContinuousOn (K z) (Icc 0 X) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hz, hs⟩
  have hsub : uIcc a b ⊆ Icc 0 X := uIcc_subset_Icc ⟨ha.1, ha.2.trans hz.2⟩
    ⟨hb.1, hb.2.trans hz.2⟩
  exact ((hKz.mul hy).mono hsub).intervalIntegrable

private noncomputable def powerLift (X p : ℝ)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) (z : ℝ) : ℝ :=
  if hz : z ∈ Ioc (0 : ℝ) X then z ^ p * Real.exp (w ⟨z, hz⟩) else 0

private lemma powerLift_of_mem {X p : ℝ} (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ)
    {z : ℝ} (hz : z ∈ Ioc 0 X) :
    powerLift X p w z = z ^ p * Real.exp (w ⟨z, hz⟩) := by
  simp [powerLift, hz]

private lemma powerLift_zero {X p : ℝ} (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) :
    powerLift X p w 0 = 0 := by
  simp [powerLift]

private lemma powerLift_nonneg {X p : ℝ} (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ)
    (z : ℝ) : 0 ≤ powerLift X p w z := by
  by_cases hz : z ∈ Ioc 0 X
  · rw [powerLift_of_mem w hz]
    exact mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.exp_pos _).le
  · simp [powerLift, hz]

private lemma powerLift_pos {X p : ℝ} (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ)
    {z : ℝ} (hz : z ∈ Ioc 0 X) : 0 < powerLift X p w z := by
  rw [powerLift_of_mem w hz]
  exact mul_pos (Real.rpow_pos_of_pos hz.1 _) (Real.exp_pos _)

private lemma powerLift_le_exp_norm {X p : ℝ} (hp : 0 < p)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) {z : ℝ} (hz : z ∈ Icc 0 X) :
    powerLift X p w z ≤ Real.exp ‖w‖ * z ^ p := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · simp [powerLift_zero, Real.zero_rpow hp.ne']
  · have hz_ioc : z ∈ Ioc 0 X := ⟨hz0, hz.2⟩
    rw [powerLift_of_mem w hz_ioc, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz0.le _)
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm ⟨z, hz_ioc⟩))

private lemma exp_neg_norm_le_powerLift {X p : ℝ} (hp : 0 < p)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) {z : ℝ} (hz : z ∈ Icc 0 X) :
    Real.exp (-‖w‖) * z ^ p ≤ powerLift X p w z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · simp [powerLift_zero, Real.zero_rpow hp.ne']
  · have hz_ioc : z ∈ Ioc 0 X := ⟨hz0, hz.2⟩
    rw [powerLift_of_mem w hz_ioc, mul_comm (z ^ p)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz0.le _)
    refine Real.exp_le_exp.2 ?_
    have hle : |w ⟨z, hz_ioc⟩| ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm ⟨z, hz_ioc⟩
    linarith [(abs_le.1 hle).1]

private lemma continuousOn_powerLift {X p : ℝ} (hp : 0 < p)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) :
    ContinuousOn (powerLift X p w) (Icc 0 X) := by
  have hIoc : ContinuousOn (powerLift X p w) (Ioc 0 X) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hfun : (Ioc 0 X).domRestrict (powerLift X p w) =
        fun x : Ioc (0 : ℝ) X ↦ (x : ℝ) ^ p * Real.exp (w x) := by
      ext x
      exact powerLift_of_mem w x.property
    rw [hfun]
    exact ((Real.continuous_rpow_const hp.le).comp continuous_subtypeVal).mul
      (Real.continuous_exp.comp w.continuous)
  intro z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · have hlim : Tendsto (fun s : ℝ ↦ Real.exp ‖w‖ * s ^ p) (𝓝[Icc 0 X] 0) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ ↦ Real.exp ‖w‖ * s ^ p) :=
        continuous_const.mul (Real.continuous_rpow_const hp.le)
      have h0 : Real.exp ‖w‖ * (0 : ℝ) ^ p = 0 := by simp [Real.zero_rpow hp.ne']
      simpa only [h0] using hcont.continuousWithinAt.tendsto (s := Icc 0 X) (x := 0)
    rw [ContinuousWithinAt, powerLift_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_nhdsWithin_of_forall fun s _ ↦ powerLift_nonneg w s)
      (eventually_nhdsWithin_of_forall fun s hs ↦ powerLift_le_exp_norm hp w hs)
  · have hz_ioc : z ∈ Ioc 0 X := ⟨hz0, hz.2⟩
    have hmem : Ioc 0 X ∈ 𝓝[Icc 0 X] z := by
      have hinter : Icc 0 X ∩ Ioi 0 = Ioc 0 X := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
      rw [← hinter]
      exact inter_mem_nhdsWithin _ (Ioi_mem_nhds hz0)
    exact (hIoc z hz_ioc).mono_of_mem_nhdsWithin hmem

private lemma integral_powerLift_bounds {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) {z : ℝ} (hz : z ∈ Ioc 0 X) :
    powerVolterraBetaConst K_minus γ m * Real.exp (-‖w‖) * z ^ ((m + 1) * ((γ + 1) / m)) ≤
      ∫ s in (0 : ℝ)..z, K z s * powerLift X ((γ + 1) / m) w s ∧
    ∫ s in (0 : ℝ)..z, K z s * powerLift X ((γ + 1) / m) w s ≤
      powerVolterraBetaConst K_plus γ m * Real.exp ‖w‖ * z ^ ((m + 1) * ((γ + 1) / m)) := by
  set p := (γ + 1) / m
  have hp : 0 < p := by positivity
  have hz_icc : z ∈ Icc 0 X := ⟨hz.1.le, hz.2⟩
  have hy_cont := continuousOn_powerLift hp w
  have hint_K : IntervalIntegrable (fun s ↦ K z s * powerLift X p w s) volume 0 z :=
    intervalIntegrable_kernel_mul hK_cont hy_cont hz_icc ⟨le_rfl, hz.1.le⟩ ⟨hz.1.le, le_rfl⟩
  have hint_pow : IntervalIntegrable (fun s ↦ (z - s) ^ γ * s ^ p) volume 0 z :=
    intervalIntegrable_sub_rpow_mul_rpow hγ hp.le 0 z
  have hval := integral_sub_rpow_mul_rpow_eq_beta hm hγ hz.1.le
  have hK_lo_nonneg : ∀ s ∈ Icc 0 z, 0 ≤ K z s := fun s hs ↦
    (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.2 hs.2) _)).trans (hK_lo z hz_icc s hs)
  have hKp : 0 ≤ K_plus := by
    have h0 := hK_lo z hz_icc 0 ⟨le_rfl, hz.1.le⟩
    have h1 := hK_hi z hz_icc 0 ⟨le_rfl, hz.1.le⟩
    have hzγ : 0 < (z - 0) ^ γ := Real.rpow_pos_of_pos (by linarith [hz.1]) _
    nlinarith [mul_le_mul_of_nonneg_right hKm.le hzγ.le]
  have hlo :
      powerVolterraBetaConst K_minus γ m * Real.exp (-‖w‖) * z ^ ((m + 1) * p) ≤
        ∫ s in (0 : ℝ)..z, K z s * powerLift X p w s := by
    have hmono := intervalIntegral.integral_mono_on hz.1.le
      (hint_pow.const_mul (K_minus * Real.exp (-‖w‖))) hint_K fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const_mul, hval] at hmono
      calc powerVolterraBetaConst K_minus γ m * Real.exp (-‖w‖) * z ^ ((m + 1) * p)
          = K_minus * Real.exp (-‖w‖) *
              (ProbabilityTheory.beta (γ + 1) (p + 1) * z ^ ((m + 1) * p)) := by
            rw [powerVolterraBetaConst_def]; ring
        _ ≤ ∫ s in (0 : ℝ)..z, K z s * powerLift X p w s := hmono
    · have hs_icc : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans hz.2⟩
      have h1 : K_minus * Real.exp (-‖w‖) * ((z - s) ^ γ * s ^ p) =
          (K_minus * (z - s) ^ γ) * (Real.exp (-‖w‖) * s ^ p) := by ring
      rw [h1]
      exact mul_le_mul (hK_lo z hz_icc s hs) (exp_neg_norm_le_powerLift hp w hs_icc)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.1 _)) (hK_lo_nonneg s hs)
  have hhi :
      ∫ s in (0 : ℝ)..z, K z s * powerLift X p w s ≤
        powerVolterraBetaConst K_plus γ m * Real.exp ‖w‖ * z ^ ((m + 1) * p) := by
    have hmono := intervalIntegral.integral_mono_on hz.1.le hint_K
      (hint_pow.const_mul (K_plus * Real.exp ‖w‖)) fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const_mul, hval] at hmono
      calc ∫ s in (0 : ℝ)..z, K z s * powerLift X p w s
          ≤ K_plus * Real.exp ‖w‖ *
              (ProbabilityTheory.beta (γ + 1) (p + 1) * z ^ ((m + 1) * p)) := hmono
        _ = powerVolterraBetaConst K_plus γ m * Real.exp ‖w‖ * z ^ ((m + 1) * p) := by
            rw [powerVolterraBetaConst_def]; ring
    · have hs_icc : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans hz.2⟩
      have h1 : K_plus * Real.exp ‖w‖ * ((z - s) ^ γ * s ^ p) =
          (K_plus * (z - s) ^ γ) * (Real.exp ‖w‖ * s ^ p) := by ring
      rw [h1]
      exact mul_le_mul (hK_hi z hz_icc s hs) (powerLift_le_exp_norm hp w hs_icc)
        (powerLift_nonneg w s) (mul_nonneg hKp (Real.rpow_nonneg (sub_nonneg.2 hs.2) _))
  exact ⟨hlo, hhi⟩

private lemma integral_powerLift_pos {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) {z : ℝ} (hz : z ∈ Ioc 0 X) :
    0 < ∫ s in (0 : ℝ)..z, K z s * powerLift X ((γ + 1) / m) w s := by
  have hlo := (integral_powerLift_bounds hm hγ hKm hK_cont hK_lo hK_hi w hz).1
  have hC : 0 < powerVolterraBetaConst K_minus γ m := powerVolterraBetaConst_pos hKm hγ hm
  exact lt_of_lt_of_le (mul_pos (mul_pos hC (Real.exp_pos _)) (Real.rpow_pos_of_pos hz.1 _)) hlo

private noncomputable def logVolterraStep (K : ℝ → ℝ → ℝ) (m X γ : ℝ)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) (x : Ioc (0 : ℝ) X) : ℝ :=
  (1 / (m + 1)) * Real.log
    ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X ((γ + 1) / m) w s) /
      (x : ℝ) ^ ((m + 1) * ((γ + 1) / m)))

private lemma powerVolterra_consts_pos {m γ K_minus : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) :
    0 < (γ + 1) / m ∧ 0 < powerVolterraBetaConst K_minus γ m ∧
      0 < (powerVolterraBetaConst K_minus γ m) ^ (1 / m) :=
  ⟨by positivity, powerVolterraBetaConst_pos hKm hγ hm,
    Real.rpow_pos_of_pos (powerVolterraBetaConst_pos hKm hγ hm) _⟩

private lemma logVolterraStep_continuous_and_bdd {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) :
    Continuous (logVolterraStep K m X γ w) ∧
      ∃ B : ℝ, ∀ x : Ioc (0 : ℝ) X, dist (logVolterraStep K m X γ w x) 0 ≤ B := by
  obtain ⟨hp, hCm, _⟩ := powerVolterra_consts_pos hm hγ hKm
  let p := (γ + 1) / m
  let C_minus := powerVolterraBetaConst K_minus γ m
  let C_plus := powerVolterraBetaConst K_plus γ m
  have hI_cont : ContinuousOn (fun z ↦ ∫ s in (0 : ℝ)..z, K z s * powerLift X p w s) (Icc 0 X) :=
    continuousOn_scalarVolterraOp hX.le hK_cont (continuousOn_powerLift hp w)
  have hcont : Continuous (logVolterraStep K m X γ w) := by
    have hI_ioc : Continuous fun x : Ioc (0 : ℝ) X ↦
        ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s :=
      continuousOn_iff_continuous_domRestrict.1 (hI_cont.mono Ioc_subset_Icc_self)
    have hpow_ioc : Continuous fun x : Ioc (0 : ℝ) X ↦ (x : ℝ) ^ ((m + 1) * p) :=
      (Real.continuous_rpow_const (by positivity)).comp continuous_subtypeVal
    refine continuous_const.mul (Continuous.log (hI_ioc.div hpow_ioc fun x ↦ ?_) fun x ↦ ?_)
    · exact (Real.rpow_pos_of_pos x.property.1 _).ne'
    · exact (div_pos (integral_powerLift_pos hm hγ hKm hK_cont hK_lo hK_hi w x.property)
        (Real.rpow_pos_of_pos x.property.1 _)).ne'
  refine ⟨hcont, ?_⟩
  let L := max |Real.log (C_minus * Real.exp (-‖w‖))| |Real.log (C_plus * Real.exp ‖w‖)|
  refine ⟨(1 / (m + 1)) * L, fun x ↦ ?_⟩
  have hbounds := integral_powerLift_bounds hm hγ hKm hK_cont hK_lo hK_hi w x.property
  have hpos_pow : 0 < (x : ℝ) ^ ((m + 1) * p) := Real.rpow_pos_of_pos x.property.1 _
  have hdiv_lo : C_minus * Real.exp (-‖w‖) ≤
      (∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) / (x : ℝ) ^ ((m + 1) * p) :=
    (le_div_iff₀ hpos_pow).2 hbounds.1
  have hdiv_hi : (∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) / (x : ℝ) ^ ((m + 1) * p) ≤
      C_plus * Real.exp ‖w‖ :=
    (div_le_iff₀ hpos_pow).2 hbounds.2
  have hlog_lo : Real.log (C_minus * Real.exp (-‖w‖)) ≤
      Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) / (x : ℝ) ^ ((m + 1) * p)) :=
    Real.log_le_log (mul_pos hCm (Real.exp_pos _)) hdiv_lo
  have hlog_hi : Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) /
      (x : ℝ) ^ ((m + 1) * p)) ≤ Real.log (C_plus * Real.exp ‖w‖) :=
    Real.log_le_log (div_pos
      (integral_powerLift_pos hm hγ hKm hK_cont hK_lo hK_hi w x.property) hpos_pow)
      hdiv_hi
  have habs : |Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) /
      (x : ℝ) ^ ((m + 1) * p))| ≤ L := by
    have hL1 : |Real.log (C_minus * Real.exp (-‖w‖))| ≤ L := le_max_left _ _
    have hL2 : |Real.log (C_plus * Real.exp ‖w‖)| ≤ L := le_max_right _ _
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (C_minus * Real.exp (-‖w‖)))],
      by linarith [le_abs_self (Real.log (C_plus * Real.exp ‖w‖))]⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  dsimp only [logVolterraStep]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (m + 1))]
  exact mul_le_mul_of_nonneg_left habs (by positivity)

private noncomputable def logVolterraOp {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) :
    BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ :=
  have hcb := logVolterraStep_continuous_and_bdd hX hm hγ hKm hK_cont hK_lo hK_hi w
  BoundedContinuousFunction.ofNormedAddCommGroup (logVolterraStep K m X γ w) hcb.1
    (Classical.choose hcb.2) fun x ↦ by
      simpa only [dist_zero_right] using Classical.choose_spec hcb.2 x

private lemma logVolterraOp_mapsTo {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) :
    let c_minus := (powerVolterraBetaConst K_minus γ m) ^ (1 / m)
    let c_plus := (powerVolterraBetaConst K_plus γ m) ^ (1 / m)
    let S : Set (BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) :=
      {w | ∀ x : Ioc (0 : ℝ) X, Real.log c_minus ≤ w x ∧ w x ≤ Real.log c_plus}
    MapsTo (logVolterraOp hX hm hγ hKm hK_cont hK_lo hK_hi) S S := by
  intro c_minus c_plus S w hw x
  obtain ⟨hp, hCm, hcm⟩ := powerVolterra_consts_pos hm hγ hKm
  obtain ⟨_, hCp, hcp⟩ := powerVolterra_consts_pos hm hγ (hKm.trans_le hKmp)
  let p := (γ + 1) / m
  let C_minus := powerVolterraBetaConst K_minus γ m
  let C_plus := powerVolterraBetaConst K_plus γ m
  change 0 < p at hp; change 0 < c_minus at hcm; change 0 < c_plus at hcp
  have hlo_w : ∀ s ∈ Icc 0 X, c_minus * s ^ p ≤ powerLift X p w s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [powerLift_zero, Real.zero_rpow hp.ne']
    · rw [powerLift_of_mem w ⟨hs0, hs.2⟩, mul_comm (s ^ p)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0.le _)
      simpa only [Real.exp_log hcm] using Real.exp_le_exp.2 (hw ⟨s, hs0, hs.2⟩).1
  have hhi_w : ∀ s ∈ Icc 0 X, powerLift X p w s ≤ c_plus * s ^ p := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [powerLift_zero, Real.zero_rpow hp.ne']
    · rw [powerLift_of_mem w ⟨hs0, hs.2⟩, mul_comm (s ^ p)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0.le _)
      simpa only [Real.exp_log hcp] using Real.exp_le_exp.2 (hw ⟨s, hs0, hs.2⟩).2
  have hx_icc : (x : ℝ) ∈ Icc 0 X := ⟨x.property.1.le, x.property.2⟩
  have hint_K := intervalIntegrable_kernel_mul hK_cont (continuousOn_powerLift hp w)
    hx_icc ⟨le_rfl, x.property.1.le⟩ ⟨x.property.1.le, le_rfl⟩
  have hint_pow : IntervalIntegrable (fun s ↦ ((x : ℝ) - s) ^ γ * s ^ p) volume 0 x :=
    intervalIntegrable_sub_rpow_mul_rpow hγ hp.le 0 x
  have hval := integral_sub_rpow_mul_rpow_eq_beta hm hγ x.property.1.le
  have hK_nonneg : ∀ s ∈ Icc (0 : ℝ) x, 0 ≤ K x s := fun s hs ↦
    (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.2 hs.2) _)).trans (hK_lo x hx_icc s hs)
  have hI_lo : C_minus * c_minus * (x : ℝ) ^ ((m + 1) * p) ≤
      ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s := by
    have hmono := intervalIntegral.integral_mono_on x.property.1.le
      (hint_pow.const_mul (K_minus * c_minus)) hint_K fun s hs ↦ by
        have hs_icc : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans x.property.2⟩
        rw [show K_minus * c_minus * (((x : ℝ) - s) ^ γ * s ^ p) =
            (K_minus * ((x : ℝ) - s) ^ γ) * (c_minus * s ^ p) by ring]
        exact mul_le_mul (hK_lo x hx_icc s hs) (hlo_w s hs_icc)
          (mul_nonneg hcm.le (Real.rpow_nonneg hs.1 _)) (hK_nonneg s hs)
    rw [intervalIntegral.integral_const_mul, hval] at hmono
    calc C_minus * c_minus * (x : ℝ) ^ ((m + 1) * p)
        = K_minus * c_minus *
            (ProbabilityTheory.beta (γ + 1) (p + 1) * (x : ℝ) ^ ((m + 1) * p)) := by
          dsimp only [C_minus]; rw [powerVolterraBetaConst_def]; ring
      _ ≤ ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s := hmono
  have hI_hi : ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s ≤
      C_plus * c_plus * (x : ℝ) ^ ((m + 1) * p) := by
    have hmono := intervalIntegral.integral_mono_on x.property.1.le hint_K
      (hint_pow.const_mul (K_plus * c_plus)) fun s hs ↦ by
        have hs_icc : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans x.property.2⟩
        rw [show K_plus * c_plus * (((x : ℝ) - s) ^ γ * s ^ p) =
            (K_plus * ((x : ℝ) - s) ^ γ) * (c_plus * s ^ p) by ring]
        exact mul_le_mul (hK_hi x hx_icc s hs) (hhi_w s hs_icc) (powerLift_nonneg w s)
          (mul_nonneg (hKm.le.trans hKmp) (Real.rpow_nonneg (sub_nonneg.2 hs.2) _))
    rw [intervalIntegral.integral_const_mul, hval] at hmono
    exact hmono.trans_eq (by dsimp only [C_plus]; rw [powerVolterraBetaConst_def]; ring)
  have hCm_pow : C_minus * c_minus = c_minus ^ (m + 1) := by
    have h1 : c_minus ^ m = C_minus := by
      dsimp [c_minus]; rw [← Real.rpow_mul hCm.le, one_div_mul_cancel hm.ne', Real.rpow_one]
    rw [← h1, Real.rpow_add hcm, Real.rpow_one]
  have hCp_pow : C_plus * c_plus = c_plus ^ (m + 1) := by
    have h1 : c_plus ^ m = C_plus := by
      dsimp [c_plus]; rw [← Real.rpow_mul hCp.le, one_div_mul_cancel hm.ne', Real.rpow_one]
    rw [← h1, Real.rpow_add hcp, Real.rpow_one]
  have hxpow_pos : 0 < (x : ℝ) ^ ((m + 1) * p) := Real.rpow_pos_of_pos x.property.1 _
  have hI_pos := integral_powerLift_pos hm hγ hKm hK_cont hK_lo hK_hi w x.property
  have hlog_lo : (m + 1) * Real.log c_minus ≤ Real.log
      ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) / (x : ℝ) ^ ((m + 1) * p)) := by
    rw [← Real.log_rpow hcm]
    exact Real.log_le_log (Real.rpow_pos_of_pos hcm _) ((le_div_iff₀ hxpow_pos).2 (hCm_pow ▸ hI_lo))
  have hlog_hi : Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) /
      (x : ℝ) ^ ((m + 1) * p)) ≤ (m + 1) * Real.log c_plus := by
    rw [← Real.log_rpow hcp]
    exact Real.log_le_log (div_pos hI_pos hxpow_pos) ((div_le_iff₀ hxpow_pos).2 (hCp_pow ▸ hI_hi))
  change Real.log c_minus ≤ logVolterraStep K m X γ w x ∧
    logVolterraStep K m X γ w x ≤ Real.log c_plus
  have hm1 : (0 : ℝ) < m + 1 := by linarith
  have hstep_mul : (m + 1) * logVolterraStep K m X γ w x = Real.log
      ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w s) / (x : ℝ) ^ ((m + 1) * p)) := by
    dsimp only [logVolterraStep, p]
    rw [← mul_assoc, mul_one_div_cancel hm1.ne', one_mul]
  exact ⟨le_of_mul_le_mul_left (hlog_lo.trans_eq hstep_mul.symm) hm1,
    le_of_mul_le_mul_left (hstep_mul.trans_le hlog_hi) hm1⟩

private lemma logVolterraOp_contractingWith {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) :
    let T := logVolterraOp hX hm hγ hKm hK_cont hK_lo hK_hi
    let c_minus := (powerVolterraBetaConst K_minus γ m) ^ (1 / m)
    let c_plus := (powerVolterraBetaConst K_plus γ m) ^ (1 / m)
    let S : Set (BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) :=
      {w | ∀ x : Ioc (0 : ℝ) X, Real.log c_minus ≤ w x ∧ w x ≤ Real.log c_plus}
    let θ : ℝ≥0 := ⟨1 / (m + 1), by positivity⟩
    ContractingWith θ
      ((logVolterraOp_mapsTo hX hm hγ hKm hKmp hK_cont hK_lo hK_hi).restrict T S S) := by
  intro T c_minus c_plus S θ
  set p := (γ + 1) / m
  have hp : 0 < p := by positivity
  have hθ_lt : θ < 1 := by
    change (1 / (m + 1) : ℝ) < 1; rw [div_lt_one (by linarith)]; linarith
  refine ⟨hθ_lt, LipschitzWith.of_dist_le_mul fun ⟨w₁, _⟩ ⟨w₂, _⟩ ↦ ?_⟩
  refine (BoundedContinuousFunction.dist_le (mul_nonneg θ.val_nonneg dist_nonneg)).2 fun x ↦ ?_
  set d := dist w₁ w₂
  have hexp_le : ∀ s ∈ Icc 0 X, Real.exp (-d) * powerLift X p w₂ s ≤ powerLift X p w₁ s ∧
      powerLift X p w₁ s ≤ Real.exp d * powerLift X p w₂ s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [powerLift_zero]
    · have hs_ioc : s ∈ Ioc 0 X := ⟨hs0, hs.2⟩
      obtain ⟨hd1, hd2⟩ := abs_le.1 (by
        simpa only [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist
          (f := w₁) (g := w₂) ⟨s, hs_ioc⟩ : |w₁ ⟨s, hs_ioc⟩ - w₂ ⟨s, hs_ioc⟩| ≤ d)
      rw [powerLift_of_mem w₁ hs_ioc, powerLift_of_mem w₂ hs_ioc]
      refine ⟨?_, ?_⟩
      · calc Real.exp (-d) * (s ^ p * Real.exp (w₂ ⟨s, hs_ioc⟩))
            = s ^ p * Real.exp (w₂ ⟨s, hs_ioc⟩ - d) := by rw [Real.exp_sub, Real.exp_neg]; ring
          _ ≤ s ^ p * Real.exp (w₁ ⟨s, hs_ioc⟩) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
                (Real.rpow_nonneg hs0.le _)
      · calc s ^ p * Real.exp (w₁ ⟨s, hs_ioc⟩)
            ≤ s ^ p * Real.exp (w₂ ⟨s, hs_ioc⟩ + d) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
                (Real.rpow_nonneg hs0.le _)
          _ = Real.exp d * (s ^ p * Real.exp (w₂ ⟨s, hs_ioc⟩)) := by rw [Real.exp_add]; ring
  have hx_icc : (x : ℝ) ∈ Icc 0 X := ⟨x.property.1.le, x.property.2⟩
  have hint1 := intervalIntegrable_kernel_mul hK_cont (continuousOn_powerLift hp w₁)
    hx_icc ⟨le_rfl, x.property.1.le⟩ ⟨x.property.1.le, le_rfl⟩
  have hint2 := intervalIntegrable_kernel_mul hK_cont (continuousOn_powerLift hp w₂)
    hx_icc ⟨le_rfl, x.property.1.le⟩ ⟨x.property.1.le, le_rfl⟩
  have hK_nonneg : ∀ s ∈ Icc (0 : ℝ) x, 0 ≤ K x s := fun s hs ↦
    (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.2 hs.2) _)).trans (hK_lo x hx_icc s hs)
  have hI_lo : Real.exp (-d) * (∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s) ≤
      ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s := by
    have hmono := intervalIntegral.integral_mono_on x.property.1.le
      (hint2.const_mul (Real.exp (-d))) hint1 fun s hs ↦ by
        rw [show Real.exp (-d) * (K x s * powerLift X p w₂ s) =
            K x s * (Real.exp (-d) * powerLift X p w₂ s) by ring]
        exact mul_le_mul_of_nonneg_left (hexp_le s ⟨hs.1,
          hs.2.trans x.property.2⟩).1 (hK_nonneg s hs)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hI_hi : (∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s) ≤
      Real.exp d * ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s := by
    have hmono := intervalIntegral.integral_mono_on x.property.1.le
      hint1 (hint2.const_mul (Real.exp d)) fun s hs ↦ by
        rw [show Real.exp d * (K x s * powerLift X p w₂ s) =
            K x s * (Real.exp d * powerLift X p w₂ s) by ring]
        exact mul_le_mul_of_nonneg_left (hexp_le s ⟨hs.1,
          hs.2.trans x.property.2⟩).2 (hK_nonneg s hs)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hI1_pos : 0 < ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s :=
    integral_powerLift_pos hm hγ hKm hK_cont hK_lo hK_hi w₁ x.property
  have hI2_pos : 0 < ∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s :=
    integral_powerLift_pos hm hγ hKm hK_cont hK_lo hK_hi w₂ x.property
  have hxpow_pos : 0 < (x : ℝ) ^ ((m + 1) * p) := Real.rpow_pos_of_pos x.property.1 _
  have hlog1 : Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s) /
      (x : ℝ) ^ ((m + 1) * p)) - d ≤ Real.log
      ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s) / (x : ℝ) ^ ((m + 1) * p)) := by
    have hle1 : Real.exp (-d) * ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s) /
        (x : ℝ) ^ ((m + 1) * p)) ≤
        (∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s) / (x : ℝ) ^ ((m + 1) * p) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hI_lo hxpow_pos.le
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (div_pos hI2_pos hxpow_pos)) hle1
    rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hI2_pos hxpow_pos).ne',
      Real.log_exp, neg_add_eq_sub] at h
    exact h
  have hlog2 : Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s) /
      (x : ℝ) ^ ((m + 1) * p)) ≤ Real.log
      ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s) / (x : ℝ) ^ ((m + 1) * p)) + d := by
    have hle2 : (∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s) /
        (x : ℝ) ^ ((m + 1) * p) ≤ Real.exp d *
        ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s) / (x : ℝ) ^ ((m + 1) * p)) :=
      (div_le_div_of_nonneg_right hI_hi hxpow_pos.le).trans_eq (mul_div_assoc _ _ _)
    have h := Real.log_le_log (div_pos hI1_pos hxpow_pos) hle2
    rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hI2_pos hxpow_pos).ne',
      Real.log_exp, add_comm d] at h
    exact h
  change |logVolterraStep K m X γ w₁ x - logVolterraStep K m X γ w₂ x| ≤ (θ : ℝ) * d
  have hdiff : logVolterraStep K m X γ w₁ x - logVolterraStep K m X γ w₂ x = (1 / (m + 1)) *
      (Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₁ s) / (x : ℝ) ^ ((m + 1) * p)) -
        Real.log ((∫ s in (0 : ℝ)..(x : ℝ), K x s * powerLift X p w₂ s) /
          (x : ℝ) ^ ((m + 1) * p))) := by
    dsimp only [logVolterraStep]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / (m + 1))]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

/-- **Existence of a strictly positive power-law Volterra solution** on `[0, X]` via logarithmic
Banach contraction on `BoundedContinuousFunction (Set.Ioc 0 X) ℝ`. -/
theorem exists_isPowerVolterraSolOn {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) :
    ∃ y : ℝ → ℝ, IsPowerVolterraSolOn K m X y ∧ (∀ z ∈ Ioc 0 X, 0 < y z) ∧
      ∀ z ∈ Icc 0 X,
        (powerVolterraBetaConst K_minus γ m) ^ (1 / m) * z ^ ((γ + 1) / m) ≤ y z ∧
        y z ≤ (powerVolterraBetaConst K_plus γ m) ^ (1 / m) * z ^ ((γ + 1) / m) := by
  obtain ⟨hp, hCm, hcm⟩ := powerVolterra_consts_pos hm hγ hKm
  obtain ⟨_, _, hcp⟩ := powerVolterra_consts_pos hm hγ (hKm.trans_le hKmp)
  let p := (γ + 1) / m
  let c_minus := (powerVolterraBetaConst K_minus γ m) ^ (1 / m)
  let c_plus := (powerVolterraBetaConst K_plus γ m) ^ (1 / m)
  change 0 < p at hp; change 0 < c_minus at hcm; change 0 < c_plus at hcp
  have hcmp : c_minus ≤ c_plus := Real.rpow_le_rpow hCm.le
    (mul_le_mul_of_nonneg_right hKmp (ProbabilityTheory.beta_pos (by linarith) (by positivity)).le)
    (by positivity)
  let S : Set (BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ) :=
    {w | ∀ x : Ioc (0 : ℝ) X, Real.log c_minus ≤ w x ∧ w x ≤ Real.log c_plus}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ x : Ioc (0 : ℝ) X, (fun w : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ ↦
        w x) ⁻¹' Icc (Real.log c_minus) (Real.log c_plus) := by ext w; simp [S, mem_iInter]
    rw [hS_eq]
    exact isClosed_iInter fun x ↦ isClosed_Icc.preimage <| continuous_iff_continuousAt.2 fun w ↦
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
        simpa only [NNReal.coe_one, one_mul] using
          BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x).continuous.continuousAt
  let w₀ : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ :=
    BoundedContinuousFunction.const (Ioc 0 X) (Real.log c_minus)
  have hw₀ : w₀ ∈ S := fun _ ↦ ⟨le_rfl, Real.log_le_log hcm hcmp⟩
  obtain ⟨w_star, hw_star_S, hfix, _⟩ :=
    (logVolterraOp_contractingWith hX hm hγ hKm hKmp hK_cont hK_lo hK_hi).exists_fixedPoint'
      hS_closed.isComplete (logVolterraOp_mapsTo hX hm hγ hKm hKmp hK_cont hK_lo hK_hi) hw₀
      (edist_ne_top _ _)
  refine ⟨powerLift X p w_star, ⟨continuousOn_powerLift hp w_star,
    fun z _ ↦ powerLift_nonneg w_star z, fun z hz ↦ ?_⟩,
    fun z hz ↦ powerLift_pos w_star hz, fun z hz ↦ ?_⟩
  · rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · simp [powerLift_zero, Real.zero_rpow (by linarith : m + 1 ≠ 0)]
    · have hz_ioc : z ∈ Ioc 0 X := ⟨hz0, hz.2⟩
      have hfp : logVolterraStep K m X γ w_star ⟨z, hz_ioc⟩ = w_star ⟨z, hz_ioc⟩ :=
        congrArg (fun f : BoundedContinuousFunction (Ioc (0 : ℝ) X) ℝ ↦ f ⟨z, hz_ioc⟩) hfix
      have hm1_ne : m + 1 ≠ 0 := by linarith
      have hlog : Real.log ((∫ s in (0 : ℝ)..z, K z s * powerLift X p w_star s) /
          z ^ ((m + 1) * p)) = (m + 1) * w_star ⟨z, hz_ioc⟩ := by
        dsimp only [logVolterraStep, p] at hfp ⊢
        calc Real.log ((∫ s in (0 : ℝ)..z, K z s * powerLift X ((γ + 1) / m) w_star s) /
              z ^ ((m + 1) * ((γ + 1) / m)))
            = (m + 1) * ((1 / (m + 1)) * Real.log
                ((∫ s in (0 : ℝ)..z, K z s * powerLift X ((γ + 1) / m) w_star s) /
                  z ^ ((m + 1) * ((γ + 1) / m)))) := by
                rw [← mul_assoc, mul_one_div_cancel hm1_ne, one_mul]
          _ = (m + 1) * w_star ⟨z, hz_ioc⟩ := by rw [hfp]
      have hexp := congrArg Real.exp hlog
      have hI_pos := integral_powerLift_pos hm hγ hKm hK_cont hK_lo hK_hi w_star hz_ioc
      have hzpow_pos : 0 < z ^ ((m + 1) * p) := Real.rpow_pos_of_pos hz0 _
      rw [Real.exp_log (div_pos hI_pos hzpow_pos)] at hexp
      have hI_eq := (div_eq_iff hzpow_pos.ne').1 hexp |>.trans (mul_comm _ _)
      have hpow_exp : Real.exp ((m + 1) * w_star ⟨z, hz_ioc⟩) =
          (Real.exp (w_star ⟨z, hz_ioc⟩)) ^ (m + 1) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
      rw [powerLift_of_mem w_star hz_ioc, hI_eq, show z ^ ((m + 1) * p) = (z ^ p) ^ (m + 1) by
          rw [mul_comm, Real.rpow_mul hz0.le],
        hpow_exp, Real.mul_rpow (Real.rpow_nonneg hz0.le _) (Real.exp_pos _).le]
  · rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · simp [powerLift_zero, Real.zero_rpow (by positivity : (γ + 1) / m ≠ 0)]
    · have hz_ioc : z ∈ Ioc 0 X := ⟨hz0, hz.2⟩
      rw [powerLift_of_mem w_star hz_ioc]
      have hmem := hw_star_S ⟨z, hz_ioc⟩
      have h1 : c_minus ≤ Real.exp (w_star ⟨z, hz_ioc⟩) := by
        simpa only [Real.exp_log hcm] using Real.exp_le_exp.2 hmem.1
      have h2 : Real.exp (w_star ⟨z, hz_ioc⟩) ≤ c_plus := by
        simpa only [Real.exp_log hcp] using Real.exp_le_exp.2 hmem.2
      have hzp_nn : 0 ≤ z ^ p := Real.rpow_nonneg hz0.le _
      exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_right h1 hzp_nn,
        by simpa only [mul_comm] using mul_le_mul_of_nonneg_right h2 hzp_nn⟩

end Existence

/-! ### 3. Automatic Power-Law Bounds for Strictly Positive Solutions -/

section AprioriBounds

private lemma tendsto_iter_rpow_const {C a₀ m : ℝ} (hC : 0 < C) (ha : 0 < a₀) (hm : 0 < m) :
    Tendsto (fun k : ℕ ↦ (fun a ↦ (C * a) ^ (1 / (m + 1)))^[k] a₀) atTop
      (𝓝 (C ^ (1 / m))) := by
  set c := C ^ (1 / m)
  have hc : 0 < c := Real.rpow_pos_of_pos hC _
  have hc_pow : c ^ m = C := by
    dsimp [c]; rw [← Real.rpow_mul hC.le, one_div_mul_cancel hm.ne', Real.rpow_one]
  set r := 1 / (m + 1)
  have hformula : ∀ k : ℕ, (fun a ↦ (C * a) ^ r)^[k] a₀ = c * (a₀ / c) ^ (r ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, Real.rpow_one]
      field_simp [hc.ne']
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hC_mul : C * (c * (a₀ / c) ^ (r ^ k)) = c ^ (m + 1) * (a₀ / c) ^ (r ^ k) := by
        rw [← hc_pow, Real.rpow_add hc, Real.rpow_one, mul_assoc]
      rw [hC_mul, Real.mul_rpow (Real.rpow_nonneg hc.le _)
        (Real.rpow_nonneg (div_pos ha hc).le _),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul (div_pos ha hc).le]
      have hm1 : (m + 1) * r = 1 := mul_one_div_cancel (by linarith : m + 1 ≠ 0)
      rw [hm1, Real.rpow_one, pow_succ]
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]; rw [div_lt_one (by linarith)]; linarith
  have hr_lim : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hpow_lim : Tendsto (fun k : ℕ ↦ (a₀ / c) ^ (r ^ k)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (a₀ / c) ^ t) 0 :=
      Real.continuousAt_const_rpow (div_pos ha hc).ne'
    have hcomp : Tendsto (fun k : ℕ ↦ (a₀ / c) ^ (r ^ k)) atTop (𝓝 ((a₀ / c) ^ (0 : ℝ))) :=
      hcont.tendsto.comp hr_lim
    simpa only [Real.rpow_zero] using hcomp
  have hlim : Tendsto (fun k : ℕ ↦ c * (a₀ / c) ^ (r ^ k)) atTop (𝓝 c) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hpow_lim
  exact hlim.congr fun k ↦ (hformula k).symm

private lemma beta_le_inv_left {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    ProbabilityTheory.beta a b ≤ 1 / a := by
  rw [← ProbabilityTheory.beta_one_right ha.le, ProbabilityTheory.beta_comm a b,
    ProbabilityTheory.beta_comm a 1,
    ← TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) ha,
    ← TauCeti.integral_rpow_mul_one_sub_rpow zero_lt_one ha]
  have hI1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (a - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith) ha
  have hI2 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ (a - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one ha
  refine intervalIntegral.integral_mono_on zero_le_one hI1 hI2 fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.2 ht.2) _)
  rw [sub_self, Real.rpow_zero]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rcases eq_or_lt_of_le hb with rfl | hb1
    · simp
    · simp [Real.zero_rpow (by linarith : b - 1 ≠ 0)]
  · exact Real.rpow_le_one ht.1 ht.2 (by linarith)

private lemma rpow_lower_bound_of_pos {K : ℝ → ℝ → ℝ} {m X γ K_minus : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y) (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hKm : 0 < K_minus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hy_pos : ∀ z ∈ Ioc 0 X, 0 < y z) :
    ∀ z ∈ Icc 0 X, (powerVolterraBetaConst K_minus γ m) ^ (1 / m) * z ^ ((γ + 1) / m) ≤ y z := by
  set p := (γ + 1) / m
  have hp : 0 < p := by positivity
  set C_minus := powerVolterraBetaConst K_minus γ m
  have hCm : 0 < C_minus := powerVolterraBetaConst_pos hKm hγ hm
  have hshifted : ∀ δ ∈ Ioo 0 X, ∀ z ∈ Icc 0 X,
      C_minus ^ (1 / m) * (max (z - δ) 0) ^ p ≤ y z := by
    intro δ hδ
    have hsub_δ : Icc δ X ⊆ Icc 0 X := Icc_subset_Icc_left hδ.1.le
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨δ, le_rfl, hδ.2.le⟩ (hy.1.mono hsub_δ)
    have hm_pos : 0 < y z₀ := hy_pos z₀ ⟨hδ.1.trans_le hz₀_mem.1, hz₀_mem.2⟩
    set α₀ := y z₀ / X ^ p
    have hα₀ : 0 < α₀ := div_pos hm_pos (Real.rpow_pos_of_pos hX _)
    let step : ℝ → ℝ := fun a ↦ (C_minus * a) ^ (1 / (m + 1))
    have hiter : ∀ k : ℕ, 0 < step^[k] α₀ ∧
        ∀ z ∈ Icc 0 X, step^[k] α₀ * (max (z - δ) 0) ^ p ≤ y z := by
      intro k
      induction k with
      | zero =>
        refine ⟨hα₀, fun z hz ↦ ?_⟩
        by_cases hzδ : z ≤ δ
        · simp [max_eq_right (sub_nonpos.2 hzδ), Real.zero_rpow hp.ne', hy.nonneg hz]
        · have hzδ' : δ < z := lt_of_not_ge hzδ
          rw [max_eq_left (sub_nonneg.2 hzδ'.le)]
          have hpow : (z - δ) ^ p ≤ X ^ p :=
            Real.rpow_le_rpow (sub_nonneg.2 hzδ'.le) (by linarith [hz.2, hδ.1]) hp.le
          calc α₀ * (z - δ) ^ p ≤ α₀ * X ^ p := mul_le_mul_of_nonneg_left hpow hα₀.le
            _ = y z₀ := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hX _).ne'
            _ ≤ y z := hz₀_min ⟨hzδ'.le, hz.2⟩
      | succ k ih =>
        obtain ⟨hαk, hk⟩ := ih
        have hαk1 : 0 < step^[k + 1] α₀ := by
          rw [Function.iterate_succ_apply']
          exact Real.rpow_pos_of_pos (mul_pos hCm hαk) _
        refine ⟨hαk1, fun z hz ↦ ?_⟩
        by_cases hzδ : z ≤ δ
        · simp [max_eq_right (sub_nonpos.2 hzδ), Real.zero_rpow hp.ne', hy.nonneg hz]
        · have hzδ' : δ < z := lt_of_not_ge hzδ
          rw [Function.iterate_succ_apply', max_eq_left (sub_nonneg.2 hzδ'.le)]
          have hint_all : IntervalIntegrable (fun s ↦ K z s * y s) volume 0 z :=
            intervalIntegrable_kernel_mul hK_cont hy.1 hz ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩
          have hint_0δ : IntervalIntegrable (fun s ↦ K z s * y s) volume 0 δ :=
            hint_all.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hδ.1.le hzδ'.le))
          have hint_δz : IntervalIntegrable (fun s ↦ K z s * y s) volume δ z :=
            hint_all.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hδ.1.le hzδ'.le))
          have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δz
          have h0δ_nonneg : 0 ≤ ∫ s in (0 : ℝ)..δ, K z s * y s := by
            refine intervalIntegral.integral_nonneg hδ.1.le fun s hs ↦ ?_
            have hs_z : s ∈ Icc 0 z := ⟨hs.1, hs.2.trans hzδ'.le⟩
            have hKnn : 0 ≤ K z s :=
              (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.2 hs_z.2) _)).trans
                (hK_lo z hz s hs_z)
            exact mul_nonneg hKnn (hy.nonneg ⟨hs.1, hs.2.trans (hzδ'.le.trans hz.2)⟩)
          have hint_sub : IntervalIntegrable (fun s ↦ (z - s) ^ γ * (s - δ) ^ p) volume δ z :=
            ((Real.continuous_rpow_const hγ).comp (continuous_const.sub continuous_id) |>.mul
              ((Real.continuous_rpow_const hp.le).comp
                (continuous_id.sub continuous_const))).intervalIntegrable δ z
          have hmono := intervalIntegral.integral_mono_on hzδ'.le
            (hint_sub.const_mul (K_minus * step^[k] α₀)) hint_δz fun s hs ↦ ?_
          · have hsub_val := integral_sub_rpow_mul_sub_rpow hγ hp.le hzδ'.le
            rw [intervalIntegral.integral_const_mul, hsub_val] at hmono
            have hexp : γ + p + 1 = (m + 1) * p := by
              dsimp [p]; field_simp [hm.ne']; ring
            have hpow_le : (step (step^[k] α₀) * (z - δ) ^ p) ^ (m + 1) ≤ y z ^ (m + 1) := by
              calc (step (step^[k] α₀) * (z - δ) ^ p) ^ (m + 1)
                  = (step (step^[k] α₀)) ^ (m + 1) * ((z - δ) ^ p) ^ (m + 1) :=
                    Real.mul_rpow (Real.rpow_nonneg (mul_pos hCm hαk).le _)
                      (Real.rpow_nonneg (sub_nonneg.2 hzδ'.le) _)
                _ = C_minus * step^[k] α₀ * (z - δ) ^ ((m + 1) * p) := by
                    dsimp only [step]
                    rw [← Real.rpow_mul (mul_pos hCm hαk).le, one_div_mul_cancel
                        (by linarith : m + 1 ≠ 0), Real.rpow_one,
                      ← Real.rpow_mul (sub_nonneg.2 hzδ'.le), mul_comm p (m + 1)]
                _ = K_minus * step^[k] α₀ *
                      (ProbabilityTheory.beta (γ + 1) (p + 1) * (z - δ) ^ (γ + p + 1)) := by
                    dsimp only [C_minus]; rw [powerVolterraBetaConst_def, hexp]; ring
                _ ≤ ∫ s in δ..z, K z s * y s := hmono
                _ ≤ (∫ s in (0 : ℝ)..δ, K z s * y s) + ∫ s in δ..z, K z s * y s :=
                    le_add_of_nonneg_left h0δ_nonneg
                _ = ∫ s in (0 : ℝ)..z, K z s * y s := hsplit
                _ = y z ^ (m + 1) := (hy.integral_eq hz).symm
            have hr := Real.rpow_le_rpow
              (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos hCm hαk).le _)
                (Real.rpow_nonneg (sub_nonneg.2 hzδ'.le) _)) _)
              hpow_le (by positivity : 0 ≤ 1 / (m + 1))
            rwa [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (mul_pos hCm hαk).le _)
                (Real.rpow_nonneg (sub_nonneg.2 hzδ'.le) _)),
              ← Real.rpow_mul (hy.nonneg hz), mul_one_div_cancel (by linarith : m + 1 ≠ 0),
              Real.rpow_one, Real.rpow_one] at hr
          · have hs_z : s ∈ Icc 0 z := ⟨hδ.1.le.trans hs.1, hs.2⟩
            have hs_X : s ∈ Icc 0 X := ⟨hs_z.1, hs_z.2.trans hz.2⟩
            have hKnn : 0 ≤ K z s :=
              (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.2 hs.2) _)).trans
                (hK_lo z hz s hs_z)
            have hy_lb : step^[k] α₀ * (s - δ) ^ p ≤ y s := by
              simpa [max_eq_left (sub_nonneg.2 hs.1)] using hk s hs_X
            rw [show K_minus * step^[k] α₀ * ((z - s) ^ γ * (s - δ) ^ p) =
                (K_minus * (z - s) ^ γ) * (step^[k] α₀ * (s - δ) ^ p) by ring]
            exact mul_le_mul (hK_lo z hz s hs_z) hy_lb
              (mul_nonneg hαk.le (Real.rpow_nonneg (sub_nonneg.2 hs.1) _)) hKnn
    have hlim : Tendsto (fun k : ℕ ↦ step^[k] α₀) atTop (𝓝 (C_minus ^ (1 / m))) :=
      tendsto_iter_rpow_const hCm hα₀ hm
    intro z hz
    have hlim_z : Tendsto (fun k : ℕ ↦ step^[k] α₀ * (max (z - δ) 0) ^ p) atTop
        (𝓝 (C_minus ^ (1 / m) * (max (z - δ) 0) ^ p)) :=
      hlim.mul tendsto_const_nhds
    exact le_of_tendsto hlim_z (Eventually.of_forall fun k ↦ (hiter k).2 z hz)
  intro z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · simp [Real.zero_rpow hp.ne', hy.nonneg hz]
  · let δ : ℕ → ℝ := fun n ↦ X / ((n : ℝ) + 2)
    have hδ_mem : ∀ n : ℕ, δ n ∈ Ioo 0 X := fun n ↦ by
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
      exact ⟨div_pos hX (by linarith), div_lt_self hX hn⟩
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow_lim : Tendsto (fun n : ℕ ↦ C_minus ^ (1 / m) * (max (z - δ n) 0) ^ p) atTop
        (𝓝 (C_minus ^ (1 / m) * z ^ p)) := by
      have hsub : Tendsto (fun n : ℕ ↦ z - δ n) atTop (𝓝 z) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hδ_lim
      have hmax : Tendsto (fun n : ℕ ↦ max (z - δ n) 0) atTop (𝓝 z) := by
        simpa only [max_eq_left hz0.le] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
      exact tendsto_const_nhds.mul ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        hmax)
    exact le_of_tendsto hpow_lim (Eventually.of_forall fun n ↦ hshifted (δ n) (hδ_mem n) z hz)

private lemma rpow_upper_bound_of_sol {K : ℝ → ℝ → ℝ} {m X γ K_plus : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y) (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hKp : 0 < K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) :
    ∀ z ∈ Icc 0 X, y z ≤ (powerVolterraBetaConst K_plus γ m) ^ (1 / m) * z ^ ((γ + 1) / m) := by
  set p := (γ + 1) / m
  have hp : 0 < p := by positivity
  set C_plus := powerVolterraBetaConst K_plus γ m
  have hCp : 0 < C_plus := powerVolterraBetaConst_pos hKp hγ hm
  obtain ⟨B_y, hB_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.1
  set M := max (max B_y 1) ((K_plus / (γ + 1)) ^ (1 / m))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right B_y 1).trans (le_max_left _ _))
  have hM_y : ∀ z ∈ Icc 0 X, y z ≤ M := fun z hz ↦ by
    have hb : y z ≤ B_y :=
      (le_abs_self (y z)).trans (by simpa only [Real.norm_eq_abs] using hB_y z hz)
    exact hb.trans ((le_max_left B_y 1).trans (le_max_left _ _))
  have hM_pow : K_plus / (γ + 1) ≤ M ^ m := by
    have hKγ : 0 < K_plus / (γ + 1) := div_pos hKp (by linarith)
    have hle : (K_plus / (γ + 1)) ^ (1 / m) ≤ M := le_max_right _ _
    have hp' := Real.rpow_le_rpow (Real.rpow_nonneg hKγ.le _) hle hm.le
    rwa [← Real.rpow_mul hKγ.le, one_div_mul_cancel hm.ne', Real.rpow_one] at hp'
  set r := 1 / (m + 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
  let q : ℕ → ℝ := fun k ↦ p * (1 - r ^ k)
  have hq_nonneg : ∀ k : ℕ, 0 ≤ q k := fun k ↦
    mul_nonneg hp.le (sub_nonneg.2 (pow_le_one₀ hr0 hr1.le))
  have hboot : ∀ k : ℕ, ∀ z ∈ Icc 0 X, y z ≤ M * z ^ (q k) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simpa [q] using hM_y z hz
    | succ k ih =>
      intro z hz
      have hint_K := intervalIntegrable_kernel_mul hK_cont hy.1 hz ⟨le_rfl, hz.1⟩
        ⟨hz.1, le_rfl⟩
      have hint_pow : IntervalIntegrable (fun s ↦ (z - s) ^ γ * s ^ (q k)) volume 0 z :=
        intervalIntegrable_sub_rpow_mul_rpow hγ (hq_nonneg k) 0 z
      have hmono := intervalIntegral.integral_mono_on hz.1 hint_K
        (hint_pow.const_mul (K_plus * M)) fun s hs ↦ ?_
      · have hval := integral_sub_rpow_mul_rpow hγ (hq_nonneg k) hz.1
        rw [intervalIntegral.integral_const_mul, hval] at hmono
        have hbeta_le := beta_le_inv_left (a := γ + 1) (b := q k + 1)
          (by linarith) (by linarith [hq_nonneg k])
        have hK_beta : K_plus * M * ProbabilityTheory.beta (γ + 1) (q k + 1) ≤ M ^ (m + 1) := by
          calc K_plus * M * ProbabilityTheory.beta (γ + 1) (q k + 1)
              = (K_plus * ProbabilityTheory.beta (γ + 1) (q k + 1)) * M := by ring
            _ ≤ (K_plus * (1 / (γ + 1))) * M := by gcongr
            _ = (K_plus / (γ + 1)) * M := by rw [mul_one_div]
            _ ≤ M ^ m * M := by gcongr
            _ = M ^ (m + 1) := by rw [Real.rpow_add hM_pos, Real.rpow_one]
        have hexp : γ + q k + 1 = (m + 1) * q (k + 1) := by
          dsimp only [q]
          have hγp : γ + 1 = m * p := by dsimp [p]; field_simp [hm.ne']
          have hmr : (m + 1) * r = 1 := mul_one_div_cancel (by linarith : m + 1 ≠ 0)
          calc γ + p * (1 - r ^ k) + 1
              = m * p + p - p * r ^ k := by linarith [hγp]
            _ = (m + 1) * p - ((m + 1) * r) * (p * r ^ k) := by rw [hmr]; ring
            _ = (m + 1) * (p * (1 - r ^ (k + 1))) := by rw [pow_succ']; ring
        have hpow_le : y z ^ (m + 1) ≤ (M * z ^ (q (k + 1))) ^ (m + 1) := by
          calc y z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y s := hy.integral_eq hz
            _ ≤ K_plus * M * (ProbabilityTheory.beta (γ + 1) (q k + 1) * z ^ (γ + q k + 1)) :=
                hmono
            _ = (K_plus * M * ProbabilityTheory.beta (γ + 1) (q k + 1)) * z ^ (γ + q k + 1) := by
                ring
            _ ≤ M ^ (m + 1) * z ^ ((m + 1) * q (k + 1)) := by
                rw [hexp]
                exact mul_le_mul_of_nonneg_right hK_beta (Real.rpow_nonneg hz.1 _)
            _ = (M * z ^ (q (k + 1))) ^ (m + 1) := by
                rw [mul_comm (m + 1), Real.rpow_mul hz.1,
                  Real.mul_rpow hM_pos.le (Real.rpow_nonneg hz.1 _)]
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hy.nonneg hz) _) hpow_le
          (by positivity : 0 ≤ 1 / (m + 1))
        rwa [← Real.rpow_mul (hy.nonneg hz), ← Real.rpow_mul
            (mul_nonneg hM_pos.le (Real.rpow_nonneg hz.1 _)),
          mul_one_div_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one, Real.rpow_one] at hr
      · have hs_X : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans hz.2⟩
        rw [show K_plus * M * ((z - s) ^ γ * s ^ (q k)) =
            (K_plus * (z - s) ^ γ) * (M * s ^ (q k)) by ring]
        exact mul_le_mul (hK_hi z hz s hs) (ih s hs_X) (hy.nonneg hs_X)
          (mul_nonneg hKp.le (Real.rpow_nonneg (sub_nonneg.2 hs.2) _))
  have hM_bound : ∀ z ∈ Icc 0 X, y z ≤ M * z ^ p := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · simp [hy.apply_zero hX.le, Real.zero_rpow hp.ne']
    · have hq_lim : Tendsto q atTop (𝓝 p) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 - r ^ k) atTop (𝓝 1) := by
          simpa only [sub_zero] using
            tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
        simpa only [mul_one] using tendsto_const_nhds.mul h1
      have hpow_lim : Tendsto (fun k : ℕ ↦ M * z ^ (q k)) atTop (𝓝 (M * z ^ p)) :=
        tendsto_const_nhds.mul ((Real.continuousAt_const_rpow hz0.ne').tendsto.comp hq_lim)
      exact ge_of_tendsto hpow_lim (Eventually.of_forall fun k ↦ hboot k z hz)
  let step : ℝ → ℝ := fun a ↦ (C_plus * a) ^ (1 / (m + 1))
  have hiter_const : ∀ k : ℕ, 0 < step^[k] M ∧ ∀ z ∈ Icc 0 X, y z ≤ step^[k] M * z ^ p := by
    intro k
    induction k with
    | zero => exact ⟨hM_pos, hM_bound⟩
    | succ k ih =>
      obtain ⟨hMk, hk⟩ := ih
      have hMk1 : 0 < step^[k + 1] M := by
        rw [Function.iterate_succ_apply']
        exact Real.rpow_pos_of_pos (mul_pos hCp hMk) _
      refine ⟨hMk1, fun z hz ↦ ?_⟩
      have hint_K := intervalIntegrable_kernel_mul hK_cont hy.1 hz ⟨le_rfl, hz.1⟩
        ⟨hz.1, le_rfl⟩
      have hint_pow : IntervalIntegrable (fun s ↦ (z - s) ^ γ * s ^ p) volume 0 z :=
        intervalIntegrable_sub_rpow_mul_rpow hγ hp.le 0 z
      have hmono := intervalIntegral.integral_mono_on hz.1 hint_K
        (hint_pow.const_mul (K_plus * step^[k] M)) fun s hs ↦ ?_
      · have hval := integral_sub_rpow_mul_rpow_eq_beta hm hγ hz.1
        rw [intervalIntegral.integral_const_mul, hval] at hmono
        have hpow_le : y z ^ (m + 1) ≤ (step (step^[k] M) * z ^ p) ^ (m + 1) := by
          calc y z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y s := hy.integral_eq hz
            _ ≤ K_plus * step^[k] M *
                  (ProbabilityTheory.beta (γ + 1) (p + 1) * z ^ ((m + 1) * p)) := hmono
            _ = C_plus * step^[k] M * z ^ ((m + 1) * p) := by
                dsimp only [C_plus]; rw [powerVolterraBetaConst_def]; ring
            _ = (step (step^[k] M)) ^ (m + 1) * (z ^ p) ^ (m + 1) := by
                dsimp only [step]
                rw [← Real.rpow_mul (mul_pos hCp hMk).le, one_div_mul_cancel
                    (by linarith : m + 1 ≠ 0), Real.rpow_one,
                  ← Real.rpow_mul hz.1, mul_comm p (m + 1)]
            _ = (step (step^[k] M) * z ^ p) ^ (m + 1) :=
                (Real.mul_rpow (Real.rpow_nonneg (mul_pos hCp hMk).le _)
                  (Real.rpow_nonneg hz.1 _)).symm
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hy.nonneg hz) _) hpow_le
          (by positivity : 0 ≤ 1 / (m + 1))
        rw [← Real.rpow_mul (hy.nonneg hz),
          ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (mul_pos hCp hMk).le _)
            (Real.rpow_nonneg hz.1 _)),
          mul_one_div_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one, Real.rpow_one] at hr
        change y z ≤ step (step^[k] M) * z ^ p at hr
        rwa [← Function.iterate_succ_apply' step k M] at hr
      · have hs_X : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans hz.2⟩
        rw [show K_plus * step^[k] M * ((z - s) ^ γ * s ^ p) =
            (K_plus * (z - s) ^ γ) * (step^[k] M * s ^ p) by ring]
        exact mul_le_mul (hK_hi z hz s hs) (hk s hs_X) (hy.nonneg hs_X)
          (mul_nonneg hKp.le (Real.rpow_nonneg (sub_nonneg.2 hs.2) _))
  have hlim := tendsto_iter_rpow_const hCp hM_pos hm
  intro z hz
  have hlim_z : Tendsto (fun k : ℕ ↦ step^[k] M * z ^ p) atTop (𝓝 (C_plus ^ (1 / m) * z ^ p)) :=
    hlim.mul tendsto_const_nhds
  exact ge_of_tendsto hlim_z (Eventually.of_forall fun k ↦ (hiter_const k).2 z hz)

/-- **Automatic power-law a priori bounds** for every continuous nonnegative solution `y` that is
strictly positive on `(0, X]`: `c_minus * z ^ p ≤ y z ≤ c_plus * z ^ p` throughout `[0, X]`. -/
theorem IsPowerVolterraSolOn.rpow_bounds_of_pos {K : ℝ → ℝ → ℝ} {m X : ℝ} {y : ℝ → ℝ}
    (hy : IsPowerVolterraSolOn K m X y)
    {γ K_minus K_plus : ℝ} (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hy_pos : ∀ z ∈ Ioc 0 X, 0 < y z) :
    ∀ z ∈ Icc 0 X,
      (powerVolterraBetaConst K_minus γ m) ^ (1 / m) * z ^ ((γ + 1) / m) ≤ y z ∧
      y z ≤ (powerVolterraBetaConst K_plus γ m) ^ (1 / m) * z ^ ((γ + 1) / m) :=
  fun z hz ↦ ⟨rpow_lower_bound_of_pos hy hX hm hγ hKm hK_cont hK_lo hy_pos z hz,
    rpow_upper_bound_of_sol hy hX hm hγ (hKm.trans_le hKmp) hK_cont hK_hi z hz⟩

end AprioriBounds

/-! ### 4. Uniqueness Among Strictly Positive Solutions -/

section Uniqueness

/-- **Uniqueness on `[0, X]` among strictly positive solutions**: any two continuous nonnegative
solutions of the power-law Volterra equation that are strictly positive on `(0, X]` agree
throughout `[0, X]`. -/
theorem IsPowerVolterraSolOn.eqOn_of_pos {K : ℝ → ℝ → ℝ} {m X : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsPowerVolterraSolOn K m X y₁) (hy₂ : IsPowerVolterraSolOn K m X y₂)
    {γ K_minus K_plus : ℝ} (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hy₁_pos : ∀ z ∈ Ioc 0 X, 0 < y₁ z) (hy₂_pos : ∀ z ∈ Ioc 0 X, 0 < y₂ z) :
    EqOn y₁ y₂ (Icc 0 X) := by
  have hb₁ := hy₁.rpow_bounds_of_pos hX hm hγ hKm hKmp hK_cont hK_lo hK_hi hy₁_pos
  have hb₂ := hy₂.rpow_bounds_of_pos hX hm hγ hKm hKmp hK_cont hK_lo hK_hi hy₂_pos
  set c_minus := (powerVolterraBetaConst K_minus γ m) ^ (1 / m)
  set c_plus := (powerVolterraBetaConst K_plus γ m) ^ (1 / m)
  have hcm : 0 < c_minus := Real.rpow_pos_of_pos (powerVolterraBetaConst_pos hKm hγ hm) _
  let ratio : ℝ → ℝ := fun z ↦ max (y₁ z / y₂ z) (y₂ z / y₁ z)
  let S_r : Set ℝ := ratio '' Ioc 0 X
  have hS_ne : S_r.Nonempty := ⟨ratio X, X, ⟨hX, le_rfl⟩, rfl⟩
  have hS_bdd : BddAbove S_r := by
    refine ⟨c_plus / c_minus, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_icc : z ∈ Icc 0 X := ⟨hz.1.le, hz.2⟩
    have hzpow : 0 < z ^ ((γ + 1) / m) := Real.rpow_pos_of_pos hz.1 _
    have h12 : y₁ z / y₂ z ≤ c_plus / c_minus :=
      (div_le_div_iff₀ (hy₂_pos z hz) hcm).2 <| by
        calc y₁ z * c_minus ≤ (c_plus * z ^ ((γ + 1) / m)) * c_minus :=
              mul_le_mul_of_nonneg_right (hb₁ z hz_icc).2 hcm.le
          _ = c_plus * (c_minus * z ^ ((γ + 1) / m)) := by ring
          _ ≤ c_plus * y₂ z :=
              mul_le_mul_of_nonneg_left (hb₂ z hz_icc).1
                (Real.rpow_nonneg (powerVolterraBetaConst_pos (hKm.trans_le hKmp) hγ hm).le _)
    have h21 : y₂ z / y₁ z ≤ c_plus / c_minus :=
      (div_le_div_iff₀ (hy₁_pos z hz) hcm).2 <| by
        calc y₂ z * c_minus ≤ (c_plus * z ^ ((γ + 1) / m)) * c_minus :=
              mul_le_mul_of_nonneg_right (hb₂ z hz_icc).2 hcm.le
          _ = c_plus * (c_minus * z ^ ((γ + 1) / m)) := by ring
          _ ≤ c_plus * y₁ z :=
              mul_le_mul_of_nonneg_left (hb₁ z hz_icc).1
                (Real.rpow_nonneg (powerVolterraBetaConst_pos (hKm.trans_le hKmp) hγ hm).le _)
    exact max_le h12 h21
  set R := sSup S_r
  have h1_le_R : 1 ≤ R := by
    have hmem : ratio X ∈ S_r := ⟨X, ⟨hX, le_rfl⟩, rfl⟩
    have hge1 : 1 ≤ ratio X := by
      have h1pos := hy₁_pos X ⟨hX, le_rfl⟩
      have h2pos := hy₂_pos X ⟨hX, le_rfl⟩
      by_cases hle : y₁ X ≤ y₂ X
      · exact le_max_of_le_right ((one_le_div h1pos).2 hle)
      · exact le_max_of_le_left ((one_le_div h2pos).2 (le_of_not_ge hle))
    exact hge1.trans (le_csSup hS_bdd hmem)
  have hR_le : ∀ z ∈ Icc 0 X, y₁ z ≤ R * y₂ z ∧ y₂ z ≤ R * y₁ z := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · simp [hy₁.apply_zero hX.le, hy₂.apply_zero hX.le]
    · have hz_ioc : z ∈ Ioc 0 X := ⟨hz0, hz.2⟩
      have hmem : ratio z ∈ S_r := ⟨z, hz_ioc, rfl⟩
      have hle_R := le_csSup hS_bdd hmem
      exact ⟨(div_le_iff₀ (hy₂_pos z hz_ioc)).1 ((le_max_left _ _).trans hle_R),
        (div_le_iff₀ (hy₁_pos z hz_ioc)).1 ((le_max_right _ _).trans hle_R)⟩
  have hR_contr : R ≤ R ^ (1 / (m + 1)) := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_icc : z ∈ Icc 0 X := ⟨hz.1.le, hz.2⟩
    have hint1 := intervalIntegrable_kernel_mul hK_cont hy₁.1 hz_icc ⟨le_rfl, hz.1.le⟩
      ⟨hz.1.le, le_rfl⟩
    have hint2 := intervalIntegrable_kernel_mul hK_cont hy₂.1 hz_icc ⟨le_rfl, hz.1.le⟩
      ⟨hz.1.le, le_rfl⟩
    have hK_nonneg : ∀ s ∈ Icc 0 z, 0 ≤ K z s := fun s hs ↦
      (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.2 hs.2) _)).trans (hK_lo z hz_icc s hs)
    have hstep12 : y₁ z ^ (m + 1) ≤ R * y₂ z ^ (m + 1) := by
      calc y₁ z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y₁ s := hy₁.integral_eq hz_icc
        _ ≤ ∫ s in (0 : ℝ)..z, R * (K z s * y₂ s) :=
            intervalIntegral.integral_mono_on hz.1.le hint1 (hint2.const_mul R) fun s hs ↦ by
              rw [show R * (K z s * y₂ s) = K z s * (R * y₂ s) by ring]
              exact mul_le_mul_of_nonneg_left
                (hR_le s ⟨hs.1, hs.2.trans hz.2⟩).1 (hK_nonneg s hs)
        _ = R * ∫ s in (0 : ℝ)..z, K z s * y₂ s := intervalIntegral.integral_const_mul _ _
        _ = R * y₂ z ^ (m + 1) := by rw [hy₂.integral_eq hz_icc]
    have hstep21 : y₂ z ^ (m + 1) ≤ R * y₁ z ^ (m + 1) := by
      calc y₂ z ^ (m + 1) = ∫ s in (0 : ℝ)..z, K z s * y₂ s := hy₂.integral_eq hz_icc
        _ ≤ ∫ s in (0 : ℝ)..z, R * (K z s * y₁ s) :=
            intervalIntegral.integral_mono_on hz.1.le hint2 (hint1.const_mul R) fun s hs ↦ by
              rw [show R * (K z s * y₁ s) = K z s * (R * y₁ s) by ring]
              exact mul_le_mul_of_nonneg_left
                (hR_le s ⟨hs.1, hs.2.trans hz.2⟩).2 (hK_nonneg s hs)
        _ = R * ∫ s in (0 : ℝ)..z, K z s * y₁ s := intervalIntegral.integral_const_mul _ _
        _ = R * y₁ z ^ (m + 1) := by rw [hy₁.integral_eq hz_icc]
    have h1pos := hy₁_pos z hz
    have h2pos := hy₂_pos z hz
    have hr12 : y₁ z / y₂ z ≤ R ^ (1 / (m + 1)) := by
      have hdiv : (y₁ z / y₂ z) ^ (m + 1) ≤ R := by
        rw [Real.div_rpow h1pos.le h2pos.le]
        exact (div_le_iff₀ (Real.rpow_pos_of_pos h2pos _)).2 hstep12
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos h1pos h2pos).le _) hdiv
        (by positivity : 0 ≤ 1 / (m + 1))
      rwa [← Real.rpow_mul (div_pos h1pos h2pos).le,
        mul_one_div_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one] at hp
    have hr21 : y₂ z / y₁ z ≤ R ^ (1 / (m + 1)) := by
      have hdiv : (y₂ z / y₁ z) ^ (m + 1) ≤ R := by
        rw [Real.div_rpow h2pos.le h1pos.le]
        exact (div_le_iff₀ (Real.rpow_pos_of_pos h1pos _)).2 hstep21
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos h2pos h1pos).le _) hdiv
        (by positivity : 0 ≤ 1 / (m + 1))
      rwa [← Real.rpow_mul (div_pos h2pos h1pos).le,
        mul_one_div_cancel (by linarith : m + 1 ≠ 0), Real.rpow_one] at hp
    exact max_le hr12 hr21
  have hR_le_one : R ≤ 1 := by
    by_contra hgt
    have hR1 : 1 < R := lt_of_not_ge hgt
    have hexp_lt : 1 / (m + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hR1 hexp_lt
    rw [Real.rpow_one] at hlt
    exact (hR_contr.trans_lt hlt).false
  have hR_eq : R = 1 := le_antisymm hR_le_one h1_le_R
  intro z hz
  obtain ⟨h12, h21⟩ := hR_le z hz
  rw [hR_eq, one_mul] at h12 h21
  exact le_antisymm h12 h21

/-- **Global existence and uniqueness on `[0, X]`** for the power-law Volterra equation among
continuous nonnegative solutions that are strictly positive on `(0, X]`, together with two-sided
power-law bounds. -/
theorem existsUnique_pos_isPowerVolterraSolOn {K : ℝ → ℝ → ℝ} {m X γ K_minus K_plus : ℝ}
    (hX : 0 < X) (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hKmp : K_minus ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 X ×ˢ Icc 0 X))
    (hK_lo : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 X, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) :
    ∃ y : ℝ → ℝ, IsPowerVolterraSolOn K m X y ∧ (∀ z ∈ Ioc 0 X, 0 < y z) ∧
      (∀ z ∈ Icc 0 X,
        (powerVolterraBetaConst K_minus γ m) ^ (1 / m) * z ^ ((γ + 1) / m) ≤ y z ∧
        y z ≤ (powerVolterraBetaConst K_plus γ m) ^ (1 / m) * z ^ ((γ + 1) / m)) ∧
      ∀ y' : ℝ → ℝ, IsPowerVolterraSolOn K m X y' → (∀ z ∈ Ioc 0 X, 0 < y' z) →
        EqOn y' y (Icc 0 X) := by
  obtain ⟨y, hy_sol, hy_pos, hy_bds⟩ :=
    exists_isPowerVolterraSolOn hX hm hγ hKm hKmp hK_cont hK_lo hK_hi
  exact ⟨y, hy_sol, hy_pos, hy_bds, fun y' hy' hy'_pos ↦
    hy'.eqOn_of_pos hy_sol hX hm hγ hKm hKmp hK_cont hK_lo hK_hi hy'_pos hy_pos⟩

end Uniqueness

/-! ### 5. Constant-Kernel Positive and Shifted Non-Uniqueness Witnesses -/

section Witnesses

/-- **Exact power-law solution witness**: for `K z s = K_val * (z - s) ^ γ` (`0 ≤ K_val`, `0 ≤ γ`,
`0 < m`, `X : ℝ`), the explicit power function `(powerVolterraBetaConst K_val γ m) ^ (1 / m) *
z ^ ((γ + 1) / m)` satisfies `MeasureTheory.IsPowerVolterraSolOn`. -/
theorem isPowerVolterraSolOn_constKernel {K_val γ m : ℝ} (X : ℝ)
    (hK : 0 ≤ K_val) (hγ : 0 ≤ γ) (hm : 0 < m) :
    IsPowerVolterraSolOn (fun z s ↦ K_val * (z - s) ^ γ) m X
      (fun z ↦ (powerVolterraBetaConst K_val γ m) ^ (1 / m) * z ^ ((γ + 1) / m)) := by
  set p := (γ + 1) / m
  have hp : 0 < p := by positivity
  set C := powerVolterraBetaConst K_val γ m
  have hC : 0 ≤ C := mul_nonneg hK (ProbabilityTheory.beta_pos (by linarith) (by positivity)).le
  set c := C ^ (1 / m)
  have hc : 0 ≤ c := Real.rpow_nonneg hC _
  have hcm : c ^ m = C := by
    dsimp [c]; rw [← Real.rpow_mul hC, one_div_mul_cancel hm.ne', Real.rpow_one]
  refine ⟨(continuous_const.mul (Real.continuous_rpow_const hp.le)).continuousOn,
    fun z hz ↦ mul_nonneg hc (Real.rpow_nonneg hz.1 _), fun z hz ↦ ?_⟩
  have hint : ∫ s in (0 : ℝ)..z, K_val * (z - s) ^ γ * (c * s ^ p) =
      K_val * c * ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ p := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint, integral_sub_rpow_mul_rpow_eq_beta hm hγ hz.1,
    Real.mul_rpow hc (Real.rpow_nonneg hz.1 _), ← Real.rpow_mul hz.1, mul_comm p (m + 1)]
  calc (c ^ (m + 1)) * z ^ ((m + 1) * p)
      = (c ^ m * c ^ (1 : ℝ)) * z ^ ((m + 1) * p) := by rw [Real.rpow_add' hc (by linarith)]
    _ = K_val * c * (ProbabilityTheory.beta (γ + 1) (p + 1) * z ^ ((m + 1) * p)) := by
        rw [hcm, Real.rpow_one]; dsimp only [C]; rw [powerVolterraBetaConst_def]; ring

/-- **Shifted-solution witness**: for `0 < δ`, the delayed power function
`(powerVolterraBetaConst K_val γ m) ^ (1 / m) * (max (z - δ) 0) ^ ((γ + 1) / m)` also satisfies
`MeasureTheory.IsPowerVolterraSolOn` for `K z s = K_val * (z - s) ^ γ`, demonstrating that
strict positivity on all of `(0, X]` cannot be dropped from uniqueness. -/
theorem isPowerVolterraSolOn_shifted_constKernel {K_val γ m : ℝ} (X : ℝ) {δ : ℝ}
    (hK : 0 ≤ K_val) (hγ : 0 ≤ γ) (hm : 0 < m) (hδ : 0 < δ) :
    IsPowerVolterraSolOn (fun z s ↦ K_val * (z - s) ^ γ) m X
      (fun z ↦ (powerVolterraBetaConst K_val γ m) ^ (1 / m) *
        (max (z - δ) 0) ^ ((γ + 1) / m)) := by
  set p := (γ + 1) / m
  have hp : 0 < p := by positivity
  set C := powerVolterraBetaConst K_val γ m
  have hC : 0 ≤ C := mul_nonneg hK (ProbabilityTheory.beta_pos (by linarith) (by positivity)).le
  set c := C ^ (1 / m)
  have hc : 0 ≤ c := Real.rpow_nonneg hC _
  have hcm : c ^ m = C := by
    dsimp [c]; rw [← Real.rpow_mul hC, one_div_mul_cancel hm.ne', Real.rpow_one]
  let y : ℝ → ℝ := fun z ↦ c * (max (z - δ) 0) ^ p
  have hy_cont : Continuous y :=
    continuous_const.mul ((Real.continuous_rpow_const hp.le).comp
      ((continuous_id.sub continuous_const).max continuous_const))
  refine ⟨hy_cont.continuousOn, fun z _ ↦ mul_nonneg hc (Real.rpow_nonneg (le_max_right _ _) _),
    fun z hz ↦ ?_⟩
  change y z ^ (m + 1) = _
  by_cases hzδ : z ≤ δ
  · have hz_eq : y z = 0 := by simp [y, max_eq_right (sub_nonpos.2 hzδ), Real.zero_rpow hp.ne']
    have hint_zero : ∫ s in (0 : ℝ)..z, K_val * (z - s) ^ γ * y s = 0 := by
      have h0 : ∀ s ∈ uIcc 0 z, K_val * (z - s) ^ γ * y s = 0 := fun s hs ↦ by
        rw [uIcc_of_le hz.1] at hs
        simp [y, max_eq_right (sub_nonpos.2 (hs.2.trans hzδ)), Real.zero_rpow hp.ne']
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    rw [hz_eq, hint_zero, Real.zero_rpow (by linarith : m + 1 ≠ 0)]
  · have hzδ' : δ < z := lt_of_not_ge hzδ
    have hK_cont : ContinuousOn (Function.uncurry (fun z s ↦ K_val * (z - s) ^ γ))
        (Icc 0 X ×ˢ Icc 0 X) :=
      (continuous_const.mul ((Real.continuous_rpow_const hγ).comp
        (continuous_fst.sub continuous_snd))).continuousOn
    have hint_0δ := intervalIntegrable_kernel_mul hK_cont hy_cont.continuousOn
      hz ⟨le_rfl, hδ.le.trans hzδ'.le⟩ ⟨hδ.le, hzδ'.le⟩
    have hint_δz := intervalIntegrable_kernel_mul hK_cont hy_cont.continuousOn
      hz ⟨hδ.le, hzδ'.le⟩ ⟨hz.1, le_rfl⟩
    have h0δ_zero : ∫ s in (0 : ℝ)..δ, K_val * (z - s) ^ γ * y s = 0 := by
      have h0 : ∀ s ∈ uIcc 0 δ, K_val * (z - s) ^ γ * y s = 0 := fun s hs ↦ by
        rw [uIcc_of_le hδ.le] at hs
        simp [y, max_eq_right (sub_nonpos.2 hs.2), Real.zero_rpow hp.ne']
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hδz_eq : ∫ s in δ..z, K_val * (z - s) ^ γ * y s =
        K_val * c * ∫ s in δ..z, (z - s) ^ γ * (s - δ) ^ p := by
      have hcgr : ∀ s ∈ uIcc δ z, K_val * (z - s) ^ γ * y s =
          (K_val * c) * ((z - s) ^ γ * (s - δ) ^ p) := fun s hs ↦ by
        rw [uIcc_of_le hzδ'.le] at hs
        dsimp only [y]
        rw [max_eq_left (sub_nonneg.2 hs.1)]
        ring
      rw [intervalIntegral.integral_congr hcgr, intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δz, h0δ_zero, zero_add,
      hδz_eq, integral_sub_rpow_mul_sub_rpow hγ hp.le hzδ'.le]
    have hexp : γ + p + 1 = (m + 1) * p := by
      dsimp [p]; field_simp [hm.ne']; ring
    dsimp only [y]
    rw [max_eq_left (sub_nonneg.2 hzδ'.le),
      Real.mul_rpow hc (Real.rpow_nonneg (sub_nonneg.2 hzδ'.le) _),
      ← Real.rpow_mul (sub_nonneg.2 hzδ'.le), mul_comm p (m + 1)]
    calc c ^ (m + 1) * (z - δ) ^ ((m + 1) * p)
        = (c ^ m * c ^ (1 : ℝ)) * (z - δ) ^ ((m + 1) * p) := by rw [Real.rpow_add' hc (by linarith)]
      _ = K_val * c * (ProbabilityTheory.beta (γ + 1) (p + 1) * (z - δ) ^ (γ + p + 1)) := by
          rw [hcm, Real.rpow_one]; dsimp only [C]; rw [powerVolterraBetaConst_def, hexp]; ring

/-- **Non-uniqueness sharpness witness**: for `0 < K_val`, `0 ≤ γ`, `0 < m`, and `0 < δ < X`,
there exist two distinct continuous nonnegative solutions on `[0, X]` for `K z s = K_val *
(z - s) ^ γ`: one strictly positive on `(0, X]` and a nontrivial delayed solution vanishing at
`δ ∈ (0, X]`. -/
theorem exists_distinct_isPowerVolterraSolOn_constKernel {K_val γ m X δ : ℝ}
    (hK : 0 < K_val) (hγ : 0 ≤ γ) (hm : 0 < m) (hδ : 0 < δ) (hδX : δ < X) :
    ∃ y₁ y₂ : ℝ → ℝ,
      IsPowerVolterraSolOn (fun z s ↦ K_val * (z - s) ^ γ) m X y₁ ∧
      IsPowerVolterraSolOn (fun z s ↦ K_val * (z - s) ^ γ) m X y₂ ∧
      (∀ z ∈ Ioc 0 X, 0 < y₁ z) ∧ 0 < y₂ X ∧ y₂ δ = 0 ∧ ¬ EqOn y₁ y₂ (Icc 0 X) := by
  set c := (powerVolterraBetaConst K_val γ m) ^ (1 / m)
  have hc : 0 < c := Real.rpow_pos_of_pos (powerVolterraBetaConst_pos hK hγ hm) _
  let y₁ : ℝ → ℝ := fun z ↦ c * z ^ ((γ + 1) / m)
  let y₂ : ℝ → ℝ := fun z ↦ c * (max (z - δ) 0) ^ ((γ + 1) / m)
  refine ⟨y₁, y₂,
    isPowerVolterraSolOn_constKernel X hK.le hγ hm,
    isPowerVolterraSolOn_shifted_constKernel X hK.le hγ hm hδ,
    fun z hz ↦ mul_pos hc (Real.rpow_pos_of_pos hz.1 _),
    ?_, ?_, fun heq ↦ ?_⟩
  · simpa [y₂, max_eq_left (sub_nonneg.2 hδX.le)] using
      mul_pos hc (Real.rpow_pos_of_pos (sub_pos.2 hδX) ((γ + 1) / m))
  · simp [y₂, Real.zero_rpow (by positivity : (γ + 1) / m ≠ 0)]
  · have hmem : δ ∈ Icc 0 X := ⟨hδ.le, hδX.le⟩
    have h1 : 0 < y₁ δ := mul_pos hc (Real.rpow_pos_of_pos hδ _)
    have h2 : y₂ δ = 0 := by simp [y₂, Real.zero_rpow (by positivity : (γ + 1) / m ≠ 0)]
    linarith [heq hmem]

end Witnesses

end MeasureTheory
