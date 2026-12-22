module

public import PaperLib.Optimization.InteriorPoint.LogBarrier
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vector Quadratic-Extended Logarithmic Penalties, $C^2$ Regularity, and Indicator Convergence

This module extends `Optimization.quadLogBarrier`
(`PaperLib.Optimization.InteriorPoint.LogBarrier`) with:

1. **Vector extension (`Optimization.vecQuadLogBarrier`)**:
   coordinatewise sum $\sum_{i=1}^m \phi_{\varepsilon, a}(x_i)$ on `Fin m → ℝ` (and
   `EuclideanSpace ℝ (Fin m)`), preserving scaling, continuity, $C^1$/$C^2$ smoothness, explicit
   Fréchet derivatives and Euclidean gradients, and convexity on `Set.univ`.
2. **Symmetric boundary penalty property**:
   for $\varepsilon \ge 0, a > 0$, $2 \phi_{\varepsilon, a}(0) \le \phi_{\varepsilon, a}(x) +
   \phi_{\varepsilon, a}(-x)$, with equality iff $x = 0$ when $\varepsilon > 0$ (scalar and vector).
3. **$C^2$ regularity (`Optimization.quadLogBarrierSecondDeriv`,
   `Optimization.contDiff_two_quadLogBarrier`)**:
   for $a > 0$, the piecewise second derivative matches across $x = a$, giving global $C^2$
   regularity on $\mathbb{R}$, while failing to be three times differentiable at $x = a$.
4. **Asymptotic indicator convergence**:
   as $\varepsilon_k \to 0$, $a_k \to 0$ ($a_k > 0$), $\varepsilon_k \log a_k \to 0$, and
   (for negative arguments) $a_k^2 / \varepsilon_k \to 0$ with $\varepsilon_k > 0$, the barrier
   converges pointwise (scalar and vector) and in trajectory integrals $\int_0^T$ along continuous
   curves $g \colon [0, T] \to \mathbb{R}^m$ to the indicator of $[0, \infty)^m$, with explicit
   non-vacuity and rate-sharpness witnesses.

## Main declarations

* `Optimization.vecQuadLogBarrier`, `Optimization.vecQuadLogBarrier_def`,
  `Optimization.vecQuadLogBarrier_apply`, `Optimization.vecQuadLogBarrier_zero_eps`,
  `Optimization.vecQuadLogBarrier_mul`, `Optimization.continuous_vecQuadLogBarrier`,
  `Optimization.contDiff_one_vecQuadLogBarrier`, `Optimization.contDiff_two_vecQuadLogBarrier`,
  `Optimization.convexOn_univ_vecQuadLogBarrier`,
  `Optimization.continuous_vecQuadLogBarrier_euclidean`,
  `Optimization.contDiff_one_vecQuadLogBarrier_euclidean`,
  `Optimization.contDiff_two_vecQuadLogBarrier_euclidean`,
  `Optimization.convexOn_univ_vecQuadLogBarrier_euclidean`,
  `Optimization.hasFDerivAt_vecQuadLogBarrier`,
  `Optimization.hasGradientAt_vecQuadLogBarrier_euclidean`,
  `Optimization.gradient_vecQuadLogBarrier_euclidean`.
* `Optimization.two_mul_quadLogBarrier_zero_le_add_neg`,
  `Optimization.two_mul_quadLogBarrier_zero_eq_add_neg_iff`,
  `Optimization.two_mul_vecQuadLogBarrier_zero_le_add_neg`,
  `Optimization.two_mul_vecQuadLogBarrier_zero_eq_add_neg_iff`.
* `Optimization.quadLogBarrierSecondDeriv`, `Optimization.quadLogBarrierSecondDeriv_def`,
  `Optimization.quadLogBarrierSecondDeriv_of_lt`, `Optimization.quadLogBarrierSecondDeriv_of_le`,
  `Optimization.hasDerivAt_quadLogBarrierDeriv`, `Optimization.deriv_quadLogBarrierDeriv`,
  `Optimization.continuous_quadLogBarrierSecondDeriv`,
  `Optimization.contDiff_one_quadLogBarrierDeriv`, `Optimization.contDiff_two_quadLogBarrier`.
* `Optimization.tendsto_quadLogBarrier_zero_of_nonneg`,
  `Optimization.tendsto_quadLogBarrier_atTop_of_neg`,
  `Optimization.tendsto_vecQuadLogBarrier_zero_of_nonneg`,
  `Optimization.tendsto_vecQuadLogBarrier_atTop_of_exists_neg`,
  `Optimization.tendsto_integral_vecQuadLogBarrier_zero_of_nonneg`,
  `Optimization.tendsto_integral_vecQuadLogBarrier_atTop_of_exists_neg`.
* `Optimization.not_differentiableAt_quadLogBarrierSecondDeriv_one`,
  `Optimization.not_contDiffAt_three_quadLogBarrier_one`,
  `Optimization.tendsto_quadLogBarrier_inv_add_two_zero`,
  `Optimization.tendsto_quadLogBarrier_inv_add_two_one`,
  `Optimization.tendsto_quadLogBarrier_inv_add_two_neg_one`,
  `Optimization.tendsto_quadLogBarrier_sq_inv_add_two_neg_one`,
  `Optimization.not_tendsto_quadLogBarrier_sq_inv_add_two_atTop`.

## References

* Tingwei Meng, Zhen Zhang, Jérôme Darbon, George Em Karniadakis, *SympOCnet: Solving Optimal
  Control Problems with Applications to High-Dimensional Multiagent Path Planning Problems*,
  arXiv:2201.05475 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Optimization

/-! ### 1. Second-order regularity of `quadLogBarrier` -/

section SecondOrderSmoothness

/-- Second derivative of `quadLogBarrier ε a`: `ε / x ^ 2` for `a < x` and `ε / a ^ 2` for
`x ≤ a`. -/
def quadLogBarrierSecondDeriv (ε a x : ℝ) : ℝ :=
  if a < x then ε / x ^ 2 else ε / a ^ 2

/-- Definitional formula for `Optimization.quadLogBarrierSecondDeriv`. -/
theorem quadLogBarrierSecondDeriv_def (ε a x : ℝ) :
    quadLogBarrierSecondDeriv ε a x = if a < x then ε / x ^ 2 else ε / a ^ 2 := by rfl

@[simp, grind =]
theorem quadLogBarrierSecondDeriv_of_lt {ε a x : ℝ} (hax : a < x) :
    quadLogBarrierSecondDeriv ε a x = ε / x ^ 2 := by
  simp [quadLogBarrierSecondDeriv_def, hax]

@[simp, grind =]
theorem quadLogBarrierSecondDeriv_of_le {ε a x : ℝ} (hxa : x ≤ a) :
    quadLogBarrierSecondDeriv ε a x = ε / a ^ 2 := by
  simp [quadLogBarrierSecondDeriv_def, not_lt.mpr hxa]

private lemma hasDerivAt_neg_div {ε x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(ε / t)) (ε / x ^ 2) x := by
  have hmul := (hasDerivAt_inv hx).const_mul (-ε)
  convert hmul using 1
  · ext t; ring
  · ring

private lemma hasDerivAt_quadDerivBranch (ε a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ε * (t - 2 * a) / a ^ 2) (ε / a ^ 2) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 2 * a) 1 x := (hasDerivAt_id x).sub_const (2 * a)
  have htot : HasDerivAt (fun t : ℝ ↦ ε * (t - 2 * a) / a ^ 2) ((ε * 1) / a ^ 2) x :=
    (HasDerivAt.const_mul ε hsub).div_const (a ^ 2)
  simpa using htot

/-- For every threshold `a > 0`, `quadLogBarrierDeriv ε a` is differentiable everywhere on `ℝ`
with derivative `quadLogBarrierSecondDeriv ε a x` at `x`. -/
theorem hasDerivAt_quadLogBarrierDeriv {a : ℝ} (ha : 0 < a) (ε x : ℝ) :
    HasDerivAt (quadLogBarrierDeriv ε a) (quadLogBarrierSecondDeriv ε a x) x := by
  rcases lt_trichotomy a x with hax | rfl | hxa
  · rw [quadLogBarrierSecondDeriv_of_lt hax]
    have hEq : quadLogBarrierDeriv ε a =ᶠ[𝓝 x] fun t : ℝ ↦ -(ε / t) := by
      filter_upwards [Ioi_mem_nhds hax] with t ht
      exact quadLogBarrierDeriv_of_lt ht
    exact (hasDerivAt_neg_div (ha.trans hax).ne').congr_of_eventuallyEq hEq
  · rw [quadLogBarrierSecondDeriv_of_le le_rfl]
    have hLeft : HasDerivWithinAt (quadLogBarrierDeriv ε a) (ε / a ^ 2) (Iic a) a :=
      (hasDerivAt_quadDerivBranch ε a a).hasDerivWithinAt.congr
        (fun t ht ↦ quadLogBarrierDeriv_of_le ht) (quadLogBarrierDeriv_of_le le_rfl)
    have hRight : HasDerivWithinAt (quadLogBarrierDeriv ε a) (ε / a ^ 2) (Ici a) a := by
      have hInv : HasDerivWithinAt (quadLogBarrierDeriv ε a) (ε / a ^ 2) (Ioi a) a :=
        (hasDerivAt_neg_div ha.ne').hasDerivWithinAt.congr
          (fun t ht ↦ quadLogBarrierDeriv_of_lt ht) (quadLogBarrierDeriv_at_threshold ha.ne')
      exact hInv.Ici_of_Ioi
    simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hLeft.union hRight
  · rw [quadLogBarrierSecondDeriv_of_le hxa.le]
    have hEq : quadLogBarrierDeriv ε a =ᶠ[𝓝 x] fun t : ℝ ↦ ε * (t - 2 * a) / a ^ 2 := by
      filter_upwards [Iio_mem_nhds hxa] with t ht
      exact quadLogBarrierDeriv_of_le ht.le
    exact (hasDerivAt_quadDerivBranch ε a x).congr_of_eventuallyEq hEq

/-- Explicit formula for `deriv (quadLogBarrierDeriv ε a) x` when `0 < a`. -/
@[simp, grind =]
theorem deriv_quadLogBarrierDeriv {a : ℝ} (ha : 0 < a) (ε x : ℝ) :
    deriv (quadLogBarrierDeriv ε a) x = quadLogBarrierSecondDeriv ε a x :=
  (hasDerivAt_quadLogBarrierDeriv ha ε x).deriv

/-- For every threshold `a > 0`, `quadLogBarrierSecondDeriv ε a` is continuous on `ℝ`. -/
theorem continuous_quadLogBarrierSecondDeriv {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    Continuous (quadLogBarrierSecondDeriv ε a) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy a x with hax | rfl | hxa
  · have hEq : quadLogBarrierSecondDeriv ε a =ᶠ[𝓝 x] fun t : ℝ ↦ ε / t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hax] with t ht
      exact quadLogBarrierSecondDeriv_of_lt ht
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (ha.trans hax).ne')).congr hEq.symm
  · have hLeft : ContinuousWithinAt (quadLogBarrierSecondDeriv ε a) (Iic a) a :=
      continuousWithinAt_const.congr (fun t ht ↦ quadLogBarrierSecondDeriv_of_le ht)
        (quadLogBarrierSecondDeriv_of_le le_rfl)
    have hRight : ContinuousWithinAt (quadLogBarrierSecondDeriv ε a) (Ici a) a := by
      have hInv : ContinuousWithinAt (fun t : ℝ ↦ ε / t ^ 2) (Ici a) a :=
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ha.ne')).continuousWithinAt
      refine hInv.congr (fun t ht ↦ ?_) (quadLogBarrierSecondDeriv_of_le le_rfl)
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact quadLogBarrierSecondDeriv_of_le le_rfl
      · exact quadLogBarrierSecondDeriv_of_lt hlt
    simpa [Iic_union_Ici, continuousWithinAt_univ] using hLeft.union hRight
  · have hEq : quadLogBarrierSecondDeriv ε a =ᶠ[𝓝 x] fun _ : ℝ ↦ ε / a ^ 2 := by
      filter_upwards [Iio_mem_nhds hxa] with t ht
      exact quadLogBarrierSecondDeriv_of_le ht.le
    exact continuousAt_const.congr hEq.symm

/-- For every threshold `a > 0`, `quadLogBarrierDeriv ε a` is globally $C^1$ on `ℝ`. -/
theorem contDiff_one_quadLogBarrierDeriv {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ 1 (quadLogBarrierDeriv ε a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_quadLogBarrierDeriv ha ε x).differentiableAt, ?_⟩
  rw [show deriv (quadLogBarrierDeriv ε a) = quadLogBarrierSecondDeriv ε a from
    funext (deriv_quadLogBarrierDeriv ha ε)]
  exact continuous_quadLogBarrierSecondDeriv ha ε

/-- For every threshold `a > 0`, `quadLogBarrier ε a` is globally $C^2$ on `ℝ`. -/
theorem contDiff_two_quadLogBarrier {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ 2 (quadLogBarrier ε a) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_quadLogBarrier ha ε x).differentiableAt, ?_, ?_⟩
  · intro h1; simp at h1
  · rw [show deriv (quadLogBarrier ε a) = quadLogBarrierDeriv ε a from
      funext (deriv_quadLogBarrier ha ε)]
    exact contDiff_one_quadLogBarrierDeriv ha ε

end SecondOrderSmoothness

/-! ### 2. Vector log-penalty function and EuclideanSpace bridges -/

section VectorBarrier

/-- Vector quadratic-extended logarithmic penalty summing `quadLogBarrier ε a` across all
coordinates `i : Fin m`. -/
def vecQuadLogBarrier {m : ℕ} (ε a : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, quadLogBarrier ε a (x i)

/-- Definitional formula for `Optimization.vecQuadLogBarrier`. -/
theorem vecQuadLogBarrier_def {m : ℕ} (ε a : ℝ) (x : Fin m → ℝ) :
    vecQuadLogBarrier ε a x = ∑ i : Fin m, quadLogBarrier ε a (x i) := by rfl

/-- Coordinatewise evaluation formula for `Optimization.vecQuadLogBarrier`. -/
@[simp, grind =]
theorem vecQuadLogBarrier_apply {m : ℕ} (ε a : ℝ) (x : Fin m → ℝ) :
    vecQuadLogBarrier ε a x = ∑ i : Fin m, quadLogBarrier ε a (x i) := by rfl

/-- At parameter `ε = 0`, `vecQuadLogBarrier 0 a x` vanishes identically. -/
theorem vecQuadLogBarrier_zero_eps {m : ℕ} (a : ℝ) (x : Fin m → ℝ) :
    vecQuadLogBarrier 0 a x = 0 := by
  simp

/-- Homogeneity of `vecQuadLogBarrier` in the barrier parameter `ε`. -/
theorem vecQuadLogBarrier_mul {m : ℕ} (c ε a : ℝ) (x : Fin m → ℝ) :
    vecQuadLogBarrier (c * ε) a x = c * vecQuadLogBarrier ε a x := by
  simp [quadLogBarrier_mul, Finset.mul_sum]

/-- For every threshold `a > 0`, `vecQuadLogBarrier ε a` is globally continuous on
`Fin m → ℝ`. -/
theorem continuous_vecQuadLogBarrier {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    Continuous (vecQuadLogBarrier (m := m) ε a) := by
  rw [show vecQuadLogBarrier (m := m) ε a = fun x ↦ ∑ i : Fin m, quadLogBarrier ε a (x i) from
    funext (vecQuadLogBarrier_def ε a)]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_quadLogBarrier ha ε).comp (continuous_apply i)

/-- For every threshold `a > 0`, `vecQuadLogBarrier ε a` is globally $C^2$ on `Fin m → ℝ`. -/
theorem contDiff_two_vecQuadLogBarrier {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ 2 (vecQuadLogBarrier (m := m) ε a) := by
  rw [show vecQuadLogBarrier (m := m) ε a = fun x ↦ ∑ i : Fin m, quadLogBarrier ε a (x i) from
    funext (vecQuadLogBarrier_def ε a)]
  refine ContDiff.sum fun i _ ↦ ?_
  have hProj : ContDiff ℝ 2
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i) :=
    ContinuousLinearMap.contDiff _
  exact (contDiff_two_quadLogBarrier ha ε).comp hProj

/-- For every threshold `a > 0`, `vecQuadLogBarrier ε a` is globally $C^1$ on `Fin m → ℝ`. -/
theorem contDiff_one_vecQuadLogBarrier {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ 1 (vecQuadLogBarrier (m := m) ε a) :=
  (contDiff_two_vecQuadLogBarrier ha ε).of_le one_le_two

/-- For `0 ≤ ε` and `0 < a`, `vecQuadLogBarrier ε a` is convex on `Set.univ`. -/
theorem convexOn_univ_vecQuadLogBarrier {m : ℕ} {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a) :
    ConvexOn ℝ Set.univ (vecQuadLogBarrier (m := m) ε a) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [vecQuadLogBarrier_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    (convexOn_univ_quadLogBarrier hε ha).2 (mem_univ (x i)) (mem_univ (y i)) hc hd hcd

/-- Continuity of `vecQuadLogBarrier ε a` on `EuclideanSpace ℝ (Fin m)` for `0 < a`. -/
theorem continuous_vecQuadLogBarrier_euclidean {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a x) :=
  (continuous_vecQuadLogBarrier ha ε).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))

/-- Global $C^2$ regularity of `vecQuadLogBarrier ε a` on `EuclideanSpace ℝ (Fin m)` for
`0 < a`. -/
theorem contDiff_two_vecQuadLogBarrier_euclidean {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a x) := by
  have hFun : (fun x : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a x) =
      fun x ↦ ∑ i : Fin m, quadLogBarrier ε a (EuclideanSpace.proj i x) := by
    ext x
    simp [vecQuadLogBarrier_apply]
  rw [hFun]
  exact ContDiff.sum fun i _ ↦
    (contDiff_two_quadLogBarrier ha ε).comp (ContinuousLinearMap.contDiff _)

/-- Global $C^1$ regularity of `vecQuadLogBarrier ε a` on `EuclideanSpace ℝ (Fin m)` for
`0 < a`. -/
theorem contDiff_one_vecQuadLogBarrier_euclidean {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a x) :=
  (contDiff_two_vecQuadLogBarrier_euclidean ha ε).of_le one_le_two

/-- Global convexity of `vecQuadLogBarrier ε a` on `EuclideanSpace ℝ (Fin m)` for `0 ≤ ε` and
`0 < a`. -/
theorem convexOn_univ_vecQuadLogBarrier_euclidean {m : ℕ} {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a x) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  have hconv := (convexOn_univ_vecQuadLogBarrier (m := m) hε ha).2
    (mem_univ (⇑x)) (mem_univ (⇑y)) hc hd hcd
  simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using hconv

/-- Explicit Fréchet derivative of `vecQuadLogBarrier ε a` on `Fin m → ℝ` for `0 < a`. -/
theorem hasFDerivAt_vecQuadLogBarrier {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) (x : Fin m → ℝ) :
    HasFDerivAt (vecQuadLogBarrier (m := m) ε a)
      (∑ i : Fin m, quadLogBarrierDeriv ε a (x i) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i) x := by
  have hFun : vecQuadLogBarrier (m := m) ε a =
      fun y ↦ ∑ i : Fin m, quadLogBarrier ε a (y i) :=
    funext (vecQuadLogBarrier_def ε a)
  rw [hFun]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hProj : HasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i) x :=
    ContinuousLinearMap.hasFDerivAt _
  have hComp := (hasDerivAt_quadLogBarrier ha ε (x i)).hasFDerivAt.comp x hProj
  refine hComp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- Explicit Euclidean gradient of `vecQuadLogBarrier ε a` on `EuclideanSpace ℝ (Fin m)` for
`0 < a`. -/
theorem hasGradientAt_vecQuadLogBarrier_euclidean {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a y)
      (WithLp.toLp 2 fun i : Fin m ↦ quadLogBarrierDeriv ε a (x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hFun : (fun y : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a y) =
      fun y ↦ ∑ i : Fin m, quadLogBarrier ε a (EuclideanSpace.proj (𝕜 := ℝ) i y) := by
    ext y
    simp [vecQuadLogBarrier_apply]
  rw [hFun]
  have hSum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin m) ↦
        ∑ i : Fin m, quadLogBarrier ε a (EuclideanSpace.proj (𝕜 := ℝ) i y))
      (∑ i : Fin m, quadLogBarrierDeriv ε a (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hComp := (hasDerivAt_quadLogBarrier ha ε (x i)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    refine hComp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [EuclideanSpace.proj, mul_comm]
  refine hSum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [EuclideanSpace.proj, PiLp.inner_apply, mul_comm]

/-- Explicit value of `gradient` for `vecQuadLogBarrier ε a` on `EuclideanSpace ℝ (Fin m)`. -/
theorem gradient_vecQuadLogBarrier_euclidean {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y : EuclideanSpace ℝ (Fin m) ↦ vecQuadLogBarrier ε a y) x =
      WithLp.toLp 2 fun i : Fin m ↦ quadLogBarrierDeriv ε a (x i) :=
  (hasGradientAt_vecQuadLogBarrier_euclidean ha ε x).gradient

end VectorBarrier

/-! ### 3. Symmetric boundary penalty property -/

section SymmetricPenalty

/-- Symmetric boundary lower bound for `quadLogBarrier`: for `0 ≤ ε` and `0 < a`,
`2 * quadLogBarrier ε a 0 ≤ quadLogBarrier ε a x + quadLogBarrier ε a (-x)`. -/
theorem two_mul_quadLogBarrier_zero_le_add_neg {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a) (x : ℝ) :
    2 * quadLogBarrier ε a 0 ≤ quadLogBarrier ε a x + quadLogBarrier ε a (-x) := by
  have hmid := (convexOn_univ_quadLogBarrier hε ha).2 (mem_univ x) (mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have harg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    simp only [smul_eq_mul]; ring
  rw [harg] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Strict symmetric boundary equality characterization: for `0 < ε` and `0 < a`,
`2 * quadLogBarrier ε a 0 = quadLogBarrier ε a x + quadLogBarrier ε a (-x)` iff `x = 0`. -/
theorem two_mul_quadLogBarrier_zero_eq_add_neg_iff {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (x : ℝ) :
    2 * quadLogBarrier ε a 0 = quadLogBarrier ε a x + quadLogBarrier ε a (-x) ↔ x = 0 := by
  constructor
  · intro heq
    by_contra hx
    have hne : x ≠ -x := fun hxx ↦ hx (by linarith)
    have hstrict := (strictConvexOn_univ_quadLogBarrier hε ha).2 (mem_univ x) (mem_univ (-x))
      hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have harg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
      simp only [smul_eq_mul]; ring
    rw [harg] at hstrict
    simp only [smul_eq_mul] at hstrict
    linarith
  · rintro rfl
    simp only [neg_zero]
    ring

/-- Symmetric boundary lower bound for `vecQuadLogBarrier`: for `0 ≤ ε` and `0 < a`,
`2 * vecQuadLogBarrier ε a (0 : Fin m → ℝ) ≤ vecQuadLogBarrier ε a x + vecQuadLogBarrier ε a (-x)`.
-/
theorem two_mul_vecQuadLogBarrier_zero_le_add_neg {m : ℕ} {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a)
    (x : Fin m → ℝ) :
    2 * vecQuadLogBarrier ε a (0 : Fin m → ℝ) ≤
      vecQuadLogBarrier ε a x + vecQuadLogBarrier ε a (-x) := by
  simp only [vecQuadLogBarrier_apply, Pi.zero_apply, Pi.neg_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ two_mul_quadLogBarrier_zero_le_add_neg hε ha (x i)

/-- Strict symmetric boundary equality characterization for `vecQuadLogBarrier`: for `0 < ε`
and `0 < a`, equality holds iff `x = 0`. -/
theorem two_mul_vecQuadLogBarrier_zero_eq_add_neg_iff {m : ℕ} {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (x : Fin m → ℝ) :
    2 * vecQuadLogBarrier ε a (0 : Fin m → ℝ) =
      vecQuadLogBarrier ε a x + vecQuadLogBarrier ε a (-x) ↔ x = 0 := by
  constructor
  · intro heq
    simp only [vecQuadLogBarrier_apply, Pi.zero_apply, Pi.neg_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib] at heq
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        2 * quadLogBarrier ε a 0 = quadLogBarrier ε a (x i) + quadLogBarrier ε a (-x i) :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ ↦
        two_mul_quadLogBarrier_zero_le_add_neg hε.le ha (x i))).mp heq
    ext i
    exact (two_mul_quadLogBarrier_zero_eq_add_neg_iff hε ha (x i)).mp
      (hcoord i (Finset.mem_univ i))
  · rintro rfl
    simp only [neg_zero]
    ring

end SymmetricPenalty

/-! ### 4. Asymptotic convergence to the indicator function of `[0, ∞)` -/

section IndicatorConvergence

/-- Scalar nonnegative limit: for `0 ≤ x`, if `a k > 0` eventually, `ε k → 0`, `a k → 0`, and
`ε k * Real.log (a k) → 0`, then `quadLogBarrier (ε k) (a k) x → 0`. -/
theorem tendsto_quadLogBarrier_zero_of_nonneg {α : Type*} {l : Filter α}
    {ε a : α → ℝ} {x : ℝ} (hx : 0 ≤ x) (ha_pos : ∀ᶠ k in l, 0 < a k)
    (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0)) :
    Tendsto (fun k ↦ quadLogBarrier (ε k) (a k) x) l (𝓝 0) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hEq : (fun k ↦ quadLogBarrier (ε k) (a k) 0) =ᶠ[l]
        fun k ↦ -(ε k * Real.log (a k)) + (3 / 2 : ℝ) * ε k := by
      filter_upwards [ha_pos] with k hk
      rw [quadLogBarrier_of_le hk.le]
      have hdiv : (0 - 2 * a k) / a k = -2 := by field_simp [hk.ne']; ring
      rw [hdiv]; ring
    have hLim : Tendsto (fun k ↦ -(ε k * Real.log (a k)) + (3 / 2 : ℝ) * ε k) l (𝓝 0) := by
      simpa using hlog.neg.add (hε.const_mul (3 / 2 : ℝ))
    exact hLim.congr' hEq.symm
  · have ha_lt : ∀ᶠ k in l, a k < x := ha.eventually (gt_mem_nhds hx_pos)
    have hEq : (fun k ↦ quadLogBarrier (ε k) (a k) x) =ᶠ[l]
        fun k ↦ -(ε k * Real.log x) := by
      filter_upwards [ha_lt] with k hk
      exact quadLogBarrier_of_lt hk
    have hLim : Tendsto (fun k ↦ -(ε k * Real.log x)) l (𝓝 0) := by
      simpa using (hε.mul_const (Real.log x)).neg
    exact hLim.congr' hEq.symm

/-- Scalar negative divergence: for `x < 0`, if `0 < ε k` and `0 < a k` eventually, `ε k → 0`,
`ε k * Real.log (a k) → 0`, and `(a k) ^ 2 / ε k → 0`, then
`quadLogBarrier (ε k) (a k) x → +∞`. -/
theorem tendsto_quadLogBarrier_atTop_of_neg {α : Type*} {l : Filter α}
    {ε a : α → ℝ} {x : ℝ} (hx : x < 0) (hpos : ∀ᶠ k in l, 0 < ε k ∧ 0 < a k)
    (hε : Tendsto ε l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0))
    (hdiv : Tendsto (fun k ↦ (a k) ^ 2 / ε k) l (𝓝 0)) :
    Tendsto (fun k ↦ quadLogBarrier (ε k) (a k) x) l atTop := by
  have hInv : Tendsto (fun k ↦ ((a k) ^ 2 / ε k)⁻¹) l atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv ?_
    filter_upwards [hpos] with k hk
    exact div_pos (sq_pos_of_pos hk.2) hk.1
  have hLead : Tendsto (fun k ↦ (x ^ 2 / 2) * ((a k) ^ 2 / ε k)⁻¹) l atTop :=
    hInv.const_mul_atTop (div_pos (sq_pos_of_neg hx) two_pos)
  have hRem : Tendsto (fun k ↦ -(ε k * Real.log (a k)) - ε k / 2) l (𝓝 0) := by
    simpa using hlog.neg.sub (hε.div_const 2)
  refine tendsto_atTop_mono' l ?_ (hLead.atTop_add hRem)
  filter_upwards [hpos] with k hk
  have hxa : x ≤ a k := (hx.trans hk.2).le
  rw [quadLogBarrier_of_le hxa]
  have hsq : x ^ 2 ≤ (x - 2 * a k) ^ 2 := by
    have hdiff : (x - 2 * a k) ^ 2 - x ^ 2 = 4 * a k * (a k - x) := by ring
    have hnn : 0 ≤ 4 * a k * (a k - x) :=
      mul_nonneg (mul_nonneg (by norm_num) hk.2.le) (sub_nonneg.mpr hxa)
    linarith
  have hfrac : x ^ 2 / (a k) ^ 2 - 1 ≤ ((x - 2 * a k) / a k) ^ 2 - 1 := by
    rw [div_pow]
    exact sub_le_sub_right (div_le_div_of_nonneg_right hsq (sq_nonneg (a k))) 1
  have hmul := mul_le_mul_of_nonneg_left hfrac (half_pos hk.1).le
  have hid : (x ^ 2 / 2) * ((a k) ^ 2 / ε k)⁻¹ + (-(ε k * Real.log (a k)) - ε k / 2) =
      -(ε k * Real.log (a k)) + (ε k / 2) * (x ^ 2 / (a k) ^ 2 - 1) := by
    field_simp [hk.1.ne', hk.2.ne']; ring
  linarith

/-- Vector nonnegative limit: if `0 ≤ x i` for all `i`, `a k > 0` eventually, `ε k → 0`,
`a k → 0`, and `ε k * Real.log (a k) → 0`, then `vecQuadLogBarrier (ε k) (a k) x → 0`. -/
theorem tendsto_vecQuadLogBarrier_zero_of_nonneg {α : Type*} {l : Filter α} {m : ℕ}
    {ε a : α → ℝ} {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) (ha_pos : ∀ᶠ k in l, 0 < a k)
    (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0)) :
    Tendsto (fun k ↦ vecQuadLogBarrier (ε k) (a k) x) l (𝓝 0) := by
  have hCoord : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Tendsto (fun k ↦ quadLogBarrier (ε k) (a k) (x i)) l (𝓝 0) :=
    fun i _ ↦ tendsto_quadLogBarrier_zero_of_nonneg (hx i) ha_pos hε ha hlog
  simpa [vecQuadLogBarrier_apply] using tendsto_finsetSum Finset.univ hCoord

/-- Vector negative divergence: if `x i₀ < 0` for some coordinate `i₀`, `0 < ε k` and `0 < a k`
eventually, `ε k → 0`, `a k → 0`, `ε k * Real.log (a k) → 0`, and `(a k) ^ 2 / ε k → 0`, then
`vecQuadLogBarrier (ε k) (a k) x → +∞`. -/
theorem tendsto_vecQuadLogBarrier_atTop_of_exists_neg {α : Type*} {l : Filter α} {m : ℕ}
    {ε a : α → ℝ} {x : Fin m → ℝ} (hx : ∃ i, x i < 0)
    (hpos : ∀ᶠ k in l, 0 < ε k ∧ 0 < a k) (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0))
    (hdiv : Tendsto (fun k ↦ (a k) ^ 2 / ε k) l (𝓝 0)) :
    Tendsto (fun k ↦ vecQuadLogBarrier (ε k) (a k) x) l atTop := by
  rcases hx with ⟨i₀, hi₀⟩
  have hTop : Tendsto (fun k ↦ quadLogBarrier (ε k) (a k) (x i₀)) l atTop :=
    tendsto_quadLogBarrier_atTop_of_neg hi₀ hpos hε hlog hdiv
  have hEachLower : ∀ j : Fin m, ∀ᶠ k in l, (-1 : ℝ) ≤ quadLogBarrier (ε k) (a k) (x j) := by
    intro j
    rcases le_or_gt 0 (x j) with hj_nonneg | hj_neg
    · exact (tendsto_quadLogBarrier_zero_of_nonneg hj_nonneg (hpos.mono fun _ h ↦ h.2)
        hε ha hlog).eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    · exact (tendsto_quadLogBarrier_atTop_of_neg hj_neg hpos hε hlog hdiv).eventually
        (eventually_ge_atTop (-1))
  have hAllLower : ∀ᶠ k in l, ∀ j : Fin m, (-1 : ℝ) ≤ quadLogBarrier (ε k) (a k) (x j) :=
    eventually_all.mpr hEachLower
  refine tendsto_atTop_mono' l ?_ (hTop.atTop_add (tendsto_const_nhds (x := -(m : ℝ))))
  filter_upwards [hAllLower] with k hk
  rw [vecQuadLogBarrier_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hRest : -(m : ℝ) ≤ ∑ j ∈ Finset.univ.erase i₀, quadLogBarrier (ε k) (a k) (x j) := by
    have h1 : ∑ _j ∈ Finset.univ.erase i₀, (-1 : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i₀, quadLogBarrier (ε k) (a k) (x j) :=
      Finset.sum_le_sum fun j _ ↦ hk j
    have hcard : ((Finset.univ.erase i₀ : Finset (Fin m)).card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg_one] at h1
    linarith
  linarith

private lemma abs_quadLogBarrier_le_of_nonneg_le {ε a y M : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1)
    (hM : 1 ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    |quadLogBarrier ε a y| ≤ |ε * Real.log a| + (3 / 2 + Real.log M) * |ε| := by
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM
  by_cases hay : a < y
  · rw [quadLogBarrier_of_lt hay, abs_neg, abs_mul]
    have hlog_le : Real.log y ≤ Real.log M := Real.log_le_log (ha_pos.trans hay) hyM
    have hlog_ge : Real.log a ≤ Real.log y := Real.log_le_log ha_pos hay.le
    have hloga_nonpos : Real.log a ≤ 0 := Real.log_nonpos ha_pos.le ha_le
    have habs_log : |Real.log y| ≤ |Real.log a| + Real.log M := by
      rw [abs_of_nonpos hloga_nonpos, abs_le]
      constructor <;> linarith
    have hmul : |ε| * |Real.log y| ≤ |ε| * (|Real.log a| + Real.log M) :=
      mul_le_mul_of_nonneg_left habs_log (abs_nonneg ε)
    have habs_mul : |ε * Real.log a| = |ε| * |Real.log a| := abs_mul ε (Real.log a)
    have hpos_half : 0 ≤ (3 / 2 : ℝ) * |ε| := mul_nonneg (by norm_num) (abs_nonneg ε)
    linarith
  · have hya : y ≤ a := not_lt.mp hay
    rw [quadLogBarrier_of_le hya]
    have hq_lo : -2 ≤ (y - 2 * a) / a := by rw [le_div_iff₀ ha_pos]; linarith
    have hq_hi : (y - 2 * a) / a ≤ -1 := by rw [div_le_iff₀ ha_pos]; linarith
    have hsq_lo : 1 ≤ ((y - 2 * a) / a) ^ 2 := by nlinarith
    have hsq_hi : ((y - 2 * a) / a) ^ 2 ≤ 4 := by nlinarith
    have habs_quad : |((y - 2 * a) / a) ^ 2 - 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have htri : |-(ε * Real.log a) + ε / 2 * (((y - 2 * a) / a) ^ 2 - 1)| ≤
        |-(ε * Real.log a)| + |ε / 2 * (((y - 2 * a) / a) ^ 2 - 1)| := abs_add_le _ _
    have hterm : |ε / 2 * (((y - 2 * a) / a) ^ 2 - 1)| ≤ (3 / 2 : ℝ) * |ε| := by
      rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 from by norm_num]
      calc |ε| / 2 * |((y - 2 * a) / a) ^ 2 - 1|
          ≤ |ε| / 2 * 3 :=
            mul_le_mul_of_nonneg_left habs_quad (div_nonneg (abs_nonneg ε) two_pos.le)
        _ = (3 / 2 : ℝ) * |ε| := by ring
    have hlog_nonneg : 0 ≤ Real.log M * |ε| := mul_nonneg hlogM_nonneg (abs_nonneg ε)
    rw [abs_neg] at htri
    linarith

private lemma exists_upper_bound_on_Icc {m : ℕ} {T : ℝ} {g : ℝ → Fin m → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s ∈ Set.Icc 0 T, ∀ i : Fin m, g s i ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hg)
  refine ⟨max 1 M₀, le_max_left _ _, fun s hs i ↦ ?_⟩
  have h1 : g s i ≤ |g s i| := le_abs_self (g s i)
  have h2 : |g s i| ≤ ‖g s‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (g s) i
  exact (h1.trans h2).trans ((hM₀ (Set.mem_image_of_mem _ hs)).trans (le_max_right _ _))

/-- Trajectory integral nonnegative convergence: if `0 ≤ T`, `g : ℝ → Fin m → ℝ` is continuous
on `[0, T]` with `0 ≤ g s i` for all `s ∈ [0, T]` and `i : Fin m`, `0 < a k` eventually,
`ε k → 0`, `a k → 0`, and `ε k * Real.log (a k) → 0`, then
`∫ s in (0 : ℝ)..T, vecQuadLogBarrier (ε k) (a k) (g s) → 0`. -/
theorem tendsto_integral_vecQuadLogBarrier_zero_of_nonneg {α : Type*} {l : Filter α} {m : ℕ}
    {T : ℝ} {ε a : α → ℝ} {g : ℝ → Fin m → ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Set.Icc 0 T)) (hg_nonneg : ∀ s ∈ Set.Icc 0 T, ∀ i, 0 ≤ g s i)
    (ha_pos : ∀ᶠ k in l, 0 < a k) (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0)) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, vecQuadLogBarrier (ε k) (a k) (g s)) l (𝓝 0) := by
  obtain ⟨M, hM1, hM⟩ := exists_upper_bound_on_Icc hg
  have ha_le : ∀ᶠ k in l, a k ≤ 1 := ha.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hBound : ∀ᶠ k in l,
      ‖∫ s in (0 : ℝ)..T, vecQuadLogBarrier (ε k) (a k) (g s)‖ ≤
        ((m : ℝ) * (|ε k * Real.log (a k)| + (3 / 2 + Real.log M) * |ε k|)) * T := by
    filter_upwards [ha_pos, ha_le] with k hka_pos hka_le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun s ↦ vecQuadLogBarrier (ε k) (a k) (g s))
      (C := (m : ℝ) * (|ε k * Real.log (a k)| + (3 / 2 + Real.log M) * |ε k|)) ?_
    · rwa [sub_zero, abs_of_nonneg hT] at hnorm
    · intro s hs
      rw [uIoc_of_le hT] at hs
      have hsIcc : s ∈ Set.Icc 0 T := Ioc_subset_Icc_self hs
      rw [Real.norm_eq_abs, vecQuadLogBarrier_apply]
      calc |∑ i : Fin m, quadLogBarrier (ε k) (a k) (g s i)|
          ≤ ∑ i : Fin m, |quadLogBarrier (ε k) (a k) (g s i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (|ε k * Real.log (a k)| + (3 / 2 + Real.log M) * |ε k|) :=
          Finset.sum_le_sum fun i _ ↦ abs_quadLogBarrier_le_of_nonneg_le hka_pos hka_le hM1
            (hg_nonneg s hsIcc i) (hM s hsIcc i)
        _ = (m : ℝ) * (|ε k * Real.log (a k)| + (3 / 2 + Real.log M) * |ε k|) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hLim : Tendsto
      (fun k ↦ ((m : ℝ) * (|ε k * Real.log (a k)| + (3 / 2 + Real.log M) * |ε k|)) * T)
      l (𝓝 0) := by
    have hSum := hlog.abs.add (hε.abs.const_mul (3 / 2 + Real.log M))
    simpa using (hSum.const_mul (m : ℝ)).mul_const T
  exact squeeze_zero_norm' hBound hLim

/-- Trajectory integral negative divergence: if `0 < T`, `g : ℝ → Fin m → ℝ` is continuous on
`[0, T]`, `g s₀ i₀ < 0` at some `s₀ ∈ [0, T]` and `i₀ : Fin m`, `0 < ε k` and `0 < a k`
eventually, `ε k → 0`, `a k → 0`, `ε k * Real.log (a k) → 0`, and `(a k) ^ 2 / ε k → 0`, then
`∫ s in (0 : ℝ)..T, vecQuadLogBarrier (ε k) (a k) (g s) → +∞`. -/
theorem tendsto_integral_vecQuadLogBarrier_atTop_of_exists_neg {α : Type*} {l : Filter α}
    {m : ℕ} {T : ℝ} {ε a : α → ℝ} {g : ℝ → Fin m → ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Set.Icc 0 T)) (hg_neg : ∃ s₀ ∈ Set.Icc 0 T, ∃ i, g s₀ i < 0)
    (hpos : ∀ᶠ k in l, 0 < ε k ∧ 0 < a k) (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0))
    (hdiv : Tendsto (fun k ↦ (a k) ^ 2 / ε k) l (𝓝 0)) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, vecQuadLogBarrier (ε k) (a k) (g s)) l atTop := by
  rcases hg_neg with ⟨s₀, hs₀, i₀, hi₀⟩
  let δ : ℝ := -(g s₀ i₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hCont_i₀ := ((continuous_apply i₀).comp_continuousOn hg).continuousWithinAt hs₀
  rw [Metric.continuousWithinAt_iff] at hCont_i₀
  obtain ⟨r, hr_pos, hr⟩ := hCont_i₀ δ hδ
  let u : ℝ := max 0 (s₀ - r / 2)
  let v : ℝ := min T (s₀ + r / 2)
  have hu_nonneg : 0 ≤ u := le_max_left _ _
  have hv_le : v ≤ T := min_le_left _ _
  have huv : u < v := by
    dsimp [u, v]
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨hT, ?_⟩, ?_, ?_⟩ <;> linarith [hs₀.1, hs₀.2]
  have huv_sub : Set.Icc u v ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hu_nonneg hv_le
  have hneg_uv : ∀ s ∈ Set.Icc u v, g s i₀ ≤ -δ := by
    intro s hs
    have hdist : dist s s₀ < r := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) (s₀ - r / 2),
        min_le_right T (s₀ + r / 2), hs.1, hs.2]
    have hval := hr (huv_sub hs) hdist
    rw [Real.dist_eq, abs_lt] at hval
    dsimp [δ] at hval ⊢; linarith
  obtain ⟨M, hM1, hM⟩ := exists_upper_bound_on_Icc hg
  have hTop : Tendsto (fun k ↦ quadLogBarrier (ε k) (a k) (-δ)) l atTop :=
    tendsto_quadLogBarrier_atTop_of_neg (neg_lt_zero.mpr hδ) hpos hε hlog hdiv
  have hBot : Tendsto (fun k ↦ quadLogBarrier (ε k) (a k) M) l (𝓝 0) :=
    tendsto_quadLogBarrier_zero_of_nonneg (zero_le_one.trans hM1)
      (hpos.mono fun _ h ↦ h.2) hε ha hlog
  have hLowerLim : Tendsto
      (fun k ↦ (v - u) * (quadLogBarrier (ε k) (a k) (-δ) - quadLogBarrier (ε k) (a k) M) +
        T * ((m : ℝ) * quadLogBarrier (ε k) (a k) M))
      l atTop := by
    have h1 : Tendsto (fun k ↦ quadLogBarrier (ε k) (a k) (-δ) - quadLogBarrier (ε k) (a k) M)
        l atTop := by simpa only [sub_eq_add_neg] using hTop.atTop_add hBot.neg
    have h2 : Tendsto
        (fun k ↦ (v - u) * (quadLogBarrier (ε k) (a k) (-δ) - quadLogBarrier (ε k) (a k) M))
        l atTop := h1.const_mul_atTop (sub_pos.mpr huv)
    have h3 : Tendsto (fun k ↦ T * ((m : ℝ) * quadLogBarrier (ε k) (a k) M)) l (𝓝 0) := by
      simpa using (hBot.const_mul (m : ℝ)).const_mul T
    exact h2.atTop_add h3
  refine tendsto_atTop_mono' l ?_ hLowerLim
  filter_upwards [hpos] with k hk
  let f : ℝ → ℝ := fun s ↦ vecQuadLogBarrier (ε k) (a k) (g s)
  let c : ℝ := quadLogBarrier (ε k) (a k) M
  let h : ℝ → ℝ := fun s ↦ f s - (m : ℝ) * c
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    (continuous_vecQuadLogBarrier hk.2 (ε k)).comp_continuousOn hg
  have hh_cont : ContinuousOn h (Set.Icc 0 T) := hf_cont.sub continuousOn_const
  have hh_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ h s := by
    intro s hs
    dsimp only [h, f, c]
    rw [vecQuadLogBarrier_apply]
    have hsum : (m : ℝ) * quadLogBarrier (ε k) (a k) M ≤
        ∑ i : Fin m, quadLogBarrier (ε k) (a k) (g s i) := by
      calc (m : ℝ) * quadLogBarrier (ε k) (a k) M
          = ∑ _i : Fin m, quadLogBarrier (ε k) (a k) M := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin m, quadLogBarrier (ε k) (a k) (g s i) :=
          Finset.sum_le_sum fun i _ ↦ antitone_quadLogBarrier hk.1.le hk.2 (hM s hs i)
    linarith
  have hh_int_0u : IntervalIntegrable h volume 0 u :=
    (hh_cont.mono (Set.Icc_subset_Icc_right (huv.le.trans hv_le))).intervalIntegrable_of_Icc
      hu_nonneg
  have hh_int_uv : IntervalIntegrable h volume u v :=
    (hh_cont.mono huv_sub).intervalIntegrable_of_Icc huv.le
  have hh_int_vT : IntervalIntegrable h volume v T :=
    (hh_cont.mono (Set.Icc_subset_Icc_left (hu_nonneg.trans huv.le))).intervalIntegrable_of_Icc
      hv_le
  have hsplit : ∫ s in (0 : ℝ)..T, h s =
      ((∫ s in (0 : ℝ)..u, h s) + ∫ s in u..v, h s) + ∫ s in v..T, h s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hh_int_0u hh_int_uv]
    exact (intervalIntegral.integral_add_adjacent_intervals (hh_int_0u.trans hh_int_uv)
      hh_int_vT).symm
  have h_0u_nonneg : 0 ≤ ∫ s in (0 : ℝ)..u, h s :=
    intervalIntegral.integral_nonneg hu_nonneg fun s hs ↦
      hh_nonneg s ⟨hs.1, hs.2.trans (huv.le.trans hv_le)⟩
  have h_vT_nonneg : 0 ≤ ∫ s in v..T, h s :=
    intervalIntegral.integral_nonneg hv_le fun s hs ↦
      hh_nonneg s ⟨(hu_nonneg.trans huv.le).trans hs.1, hs.2⟩
  have h_uv_ge : (v - u) * (quadLogBarrier (ε k) (a k) (-δ) - c) ≤ ∫ s in u..v, h s := by
    have hconst : ∫ _s in u..v, (quadLogBarrier (ε k) (a k) (-δ) - c) =
        (v - u) * (quadLogBarrier (ε k) (a k) (-δ) - c) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hh_int_uv ?_
    intro s hs
    dsimp only [h, f, c]
    rw [vecQuadLogBarrier_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hcoord : quadLogBarrier (ε k) (a k) (-δ) ≤ quadLogBarrier (ε k) (a k) (g s i₀) :=
      antitone_quadLogBarrier hk.1.le hk.2 (hneg_uv s hs)
    have hrest : ((m : ℝ) - 1) * quadLogBarrier (ε k) (a k) M ≤
        ∑ j ∈ Finset.univ.erase i₀, quadLogBarrier (ε k) (a k) (g s j) := by
      have hcard : ((Finset.univ.erase i₀ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
        have hm : 1 ≤ m := Nat.succ_le_of_lt i₀.pos
        simp [Finset.card_erase_of_mem, hm]
      calc ((m : ℝ) - 1) * quadLogBarrier (ε k) (a k) M
          = ∑ _j ∈ Finset.univ.erase i₀, quadLogBarrier (ε k) (a k) M := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, quadLogBarrier (ε k) (a k) (g s j) :=
          Finset.sum_le_sum fun j _ ↦
            antitone_quadLogBarrier hk.1.le hk.2 (hM s (huv_sub hs) j)
    linarith
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable_of_Icc hT.le
  have hf_eq : ∫ s in (0 : ℝ)..T, f s =
      (∫ s in (0 : ℝ)..T, h s) + T * ((m : ℝ) * c) := by
    have hsub_int : ∫ s in (0 : ℝ)..T, h s =
        (∫ s in (0 : ℝ)..T, f s) - ∫ _s in (0 : ℝ)..T, (m : ℝ) * c :=
      intervalIntegral.integral_sub hf_int intervalIntegrable_const
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub_int
    linarith
  change (v - u) * (quadLogBarrier (ε k) (a k) (-δ) - c) + T * ((m : ℝ) * c) ≤
    ∫ s in (0 : ℝ)..T, f s
  linarith

end IndicatorConvergence

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- $C^2 \setminus C^3$ sharpness witness: `quadLogBarrierSecondDeriv 1 1` is not differentiable
at the junction `x = 1`. -/
theorem not_differentiableAt_quadLogBarrierSecondDeriv_one :
    ¬ DifferentiableAt ℝ (quadLogBarrierSecondDeriv 1 1) 1 := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hLeft : HasDerivWithinAt (quadLogBarrierSecondDeriv 1 1) 0 (Iic 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
      (fun t ht ↦ by simp [quadLogBarrierSecondDeriv_of_le ht]) (by simp)
  have hRight : HasDerivWithinAt (quadLogBarrierSecondDeriv 1 1) (-2) (Ici 1) 1 := by
    have hinv2 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) (-2) 1 := by
      have hp := (hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)
      convert hp using 1
      · ext t; simp
      · norm_num
    refine hinv2.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp)
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · simp [quadLogBarrierSecondDeriv_of_lt hlt]
  have hd0 : deriv (quadLogBarrierSecondDeriv 1 1) 1 = 0 :=
    ((hd.hasDerivWithinAt (s := Iic 1)).derivWithin (uniqueDiffWithinAt_Iic 1)).symm.trans
      (hLeft.derivWithin (uniqueDiffWithinAt_Iic 1))
  have hd2 : deriv (quadLogBarrierSecondDeriv 1 1) 1 = -2 :=
    ((hd.hasDerivWithinAt (s := Ici 1)).derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
      (hRight.derivWithin (uniqueDiffWithinAt_Ici 1))
  linarith

/-- $C^2 \setminus C^3$ sharpness witness: `quadLogBarrier 1 1` is not $C^3$ at `x = 1`. -/
theorem not_contDiffAt_three_quadLogBarrier_one :
    ¬ ContDiffAt ℝ 3 (quadLogBarrier 1 1) 1 := by
  intro hcd3
  have hcd2 : ContDiffAt ℝ 2 (deriv (quadLogBarrier 1 1)) 1 :=
    hcd3.derivWithin (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
  rw [show deriv (quadLogBarrier 1 1) = quadLogBarrierDeriv 1 1 from
    funext (deriv_quadLogBarrier one_pos 1)] at hcd2
  have hcd1 : ContDiffAt ℝ 1 (deriv (quadLogBarrierDeriv 1 1)) 1 :=
    hcd2.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  rw [show deriv (quadLogBarrierDeriv 1 1) = quadLogBarrierSecondDeriv 1 1 from
    funext (deriv_quadLogBarrierDeriv one_pos 1)] at hcd1
  exact not_differentiableAt_quadLogBarrierSecondDeriv_one (hcd1.differentiableAt one_ne_zero)

private lemma tendsto_inv_add_two :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_inv_add_two_mul_log :
    Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) * Real.log (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
  have hGT : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_add_two
      (Eventually.of_forall fun k ↦ div_pos one_pos (by positivity))
  have hBase := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hGT
  refine hBase.congr' (Eventually.of_forall fun k ↦ ?_)
  simp [Real.rpow_one, mul_comm]

/-- Non-vacuity witness at `x = 0`: `ε k = a k = 1 / (k + 2)` yields limit `0`. -/
theorem tendsto_quadLogBarrier_inv_add_two_zero :
    Tendsto (fun k : ℕ ↦ quadLogBarrier (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 2)) 0)
      atTop (𝓝 0) :=
  tendsto_quadLogBarrier_zero_of_nonneg le_rfl (Eventually.of_forall fun k ↦ by positivity)
    tendsto_inv_add_two tendsto_inv_add_two tendsto_inv_add_two_mul_log

/-- Non-vacuity witness at `x = 1`: `ε k = a k = 1 / (k + 2)` yields limit `0`. -/
theorem tendsto_quadLogBarrier_inv_add_two_one :
    Tendsto (fun k : ℕ ↦ quadLogBarrier (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 2)) 1)
      atTop (𝓝 0) :=
  tendsto_quadLogBarrier_zero_of_nonneg zero_le_one (Eventually.of_forall fun k ↦ by positivity)
    tendsto_inv_add_two tendsto_inv_add_two tendsto_inv_add_two_mul_log

/-- Non-vacuity witness at `x = -1`: `ε k = a k = 1 / (k + 2)` yields divergence to `+∞`. -/
theorem tendsto_quadLogBarrier_inv_add_two_neg_one :
    Tendsto (fun k : ℕ ↦ quadLogBarrier (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 2)) (-1))
      atTop atTop := by
  refine tendsto_quadLogBarrier_atTop_of_neg (by norm_num)
    (Eventually.of_forall fun k ↦ ⟨by positivity, by positivity⟩)
    tendsto_inv_add_two tendsto_inv_add_two_mul_log ?_
  refine tendsto_inv_add_two.congr' (Eventually.of_forall fun k ↦ ?_)
  have hk : (1 / ((k : ℝ) + 2)) ≠ 0 := by positivity
  field_simp [hk]

/-- Rate-sharpness witness: when `a k = 1 / (k + 2)` and `ε k = (a k) ^ 2` (so
`(a k) ^ 2 / ε k = 1` does not tend to `0`), `quadLogBarrier (ε k) (a k) (-1) → 1 / 2`. -/
theorem tendsto_quadLogBarrier_sq_inv_add_two_neg_one :
    Tendsto (fun k : ℕ ↦ quadLogBarrier ((1 / ((k : ℝ) + 2)) ^ 2) (1 / ((k : ℝ) + 2)) (-1))
      atTop (𝓝 (1 / 2)) := by
  have heq : (fun k : ℕ ↦
      quadLogBarrier ((1 / ((k : ℝ) + 2)) ^ 2) (1 / ((k : ℝ) + 2)) (-1)) =
      fun k : ℕ ↦
        -(1 / ((k : ℝ) + 2) * ((1 / ((k : ℝ) + 2)) * Real.log (1 / ((k : ℝ) + 2)))) +
          (1 / 2 + 2 * (1 / ((k : ℝ) + 2)) + 3 / 2 * (1 / ((k : ℝ) + 2)) ^ 2) := by
    ext k
    have ha_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    rw [quadLogBarrier_of_le (by linarith : (-1 : ℝ) ≤ 1 / ((k : ℝ) + 2))]
    field_simp [ha_pos.ne']; ring
  rw [heq]
  have h1 : Tendsto (fun k : ℕ ↦
      -(1 / ((k : ℝ) + 2) * ((1 / ((k : ℝ) + 2)) * Real.log (1 / ((k : ℝ) + 2)))))
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_add_two.mul tendsto_inv_add_two_mul_log).neg
  have h2 : Tendsto (fun k : ℕ ↦
      1 / 2 + 2 * (1 / ((k : ℝ) + 2)) + 3 / 2 * (1 / ((k : ℝ) + 2)) ^ 2)
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds.add (tendsto_inv_add_two.const_mul 2)).add
      ((tendsto_inv_add_two.pow 2).const_mul (3 / 2))
  simpa using h1.add h2

/-- Rate-sharpness corollary: `quadLogBarrier ((1 / (k + 2)) ^ 2) (1 / (k + 2)) (-1)` does not
diverge to `+∞`. -/
theorem not_tendsto_quadLogBarrier_sq_inv_add_two_atTop :
    ¬ Tendsto (fun k : ℕ ↦ quadLogBarrier ((1 / ((k : ℝ) + 2)) ^ 2) (1 / ((k : ℝ) + 2)) (-1))
      atTop atTop :=
  not_tendsto_atTop_of_tendsto_nhds tendsto_quadLogBarrier_sq_inv_add_two_neg_one

end Witnesses

end Optimization
