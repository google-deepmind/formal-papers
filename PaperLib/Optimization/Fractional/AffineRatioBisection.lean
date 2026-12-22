module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Optimization.NonlinearProgramming.Dinkelbach

/-!
# Fractional Programming: Quasiconcavity, Dinkelbach Equivalence, and Derivative-Sign Bisection

Nonlinear fractional programming for concave-over-convex and concave-over-affine ratios,
Dinkelbach's parametric residual reformulation, univariate quotient calculus with strict
unimodality on `[0, ∞)` and `[l, u]`, and derivative-sign bisection under standard Lean axioms.

## Main declarations

- `ConcaveOn.quasiconcaveOn_div`, `ConvexOn.quasiconvexOn_div`,
  `ConcaveOn.quasiconcaveOn_div_affine`: quasiconcavity and quasiconvexity of fractional ratios.
- `Optimization.dinkelbachResidual`, `Optimization.dinkelbachResidual_self`,
  `Optimization.isMaxOn_div_iff_dinkelbach`,
  `Optimization.isMaxOn_div_iff_isMaxOn_dinkelbachResidual`,
  `Optimization.eq_of_isMaxOn_div_of_dinkelbach_lt`: Dinkelbach residual and optimality.
- `Optimization.fractionalDerivNum`, `Optimization.hasDerivWithinAt_div_affine`,
  `Optimization.hasDerivAt_div_affine`, `Optimization.strictAntiOn_fractionalDerivNum`,
  `Optimization.existsUnique_unconstrainedMax_div_affine`,
  `Optimization.strictMonoOn_div_affine_Icc`, `Optimization.strictAntiOn_div_affine_Ici`,
  `Optimization.isMaxOn_div_affine_Ici`, `Optimization.isMaxOn_div_affine_Icc_clamp`: univariate
  concave-over-positive-affine quotient calculus, strict unimodality, and box clamping.
- `Optimization.derivSignBisectStep`, `Optimization.derivSignBisectIter`,
  `Optimization.derivSignBisectIter_width`, `Optimization.derivSignBisectIter_le`,
  `Optimization.derivSignBisectIter_subset`, `Optimization.mem_Icc_derivSignBisectIter`,
  `Optimization.abs_midpoint_derivSignBisectIter_sub_le`,
  `Optimization.tendsto_midpoint_derivSignBisectIter`: derivative-sign bisection and convergence.
- `Optimization.existsUnique_unconstrainedMax_log_div_add_one`,
  `Optimization.isMaxOn_log_div_add_one_exp_sub_one`: closed-form `log` benchmark.

## References

* Mohammad Koolivand, Mohammad Hossein Bahonar, Mohammad Sadegh Fazel, *Improving Energy
  Efficiency of Massive MIMO Relay Systems using Power Bisection Allocation for Cell-Edge
  Users*, arXiv:2112.10496 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### 1. Quasiconcavity and Quasiconvexity of Fractional Objectives -/

section FractionalQuasiconvexity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Dividing a nonnegative concave function `f` by a strictly positive convex function `g` on a
real module produces a quasiconcave function on `s`. -/
theorem ConcaveOn.quasiconcaveOn_div {s : Set E} {f g : E → ℝ}
    (hf : ConcaveOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 < g x) :
    QuasiconcaveOn ℝ s (fun x ↦ f x / g x) := by
  intro r x hx y hy u v hu hv huv
  have hmem : u • x + v • y ∈ s := hf.1 hx.1 hy.1 hu hv huv
  refine ⟨hmem, ?_⟩
  simp only [mem_ofPred_eq] at hx hy ⊢
  by_cases hr : r ≤ 0
  · exact hr.trans (div_nonneg (hf0 _ hmem) (hg0 _ hmem).le)
  · push Not at hr
    rw [le_div_iff₀ (hg0 _ hmem)]
    have hg_c : g (u • x + v • y) ≤ u * g x + v * g y := by
      simpa only [smul_eq_mul] using hg.2 hx.1 hy.1 hu hv huv
    have hf_c : u * f x + v * f y ≤ f (u • x + v • y) := by
      simpa only [smul_eq_mul] using hf.2 hx.1 hy.1 hu hv huv
    calc
      r * g (u • x + v • y) ≤ r * (u * g x + v * g y) := mul_le_mul_of_nonneg_left hg_c hr.le
      _ = u * (r * g x) + v * (r * g y) := by ring
      _ ≤ u * f x + v * f y := add_le_add
          (mul_le_mul_of_nonneg_left ((le_div_iff₀ (hg0 x hx.1)).mp hx.2) hu)
          (mul_le_mul_of_nonneg_left ((le_div_iff₀ (hg0 y hy.1)).mp hy.2) hv)
      _ ≤ f (u • x + v • y) := hf_c

/-- Dividing a nonnegative convex function `f` by a strictly positive concave function `g` on a
real module produces a quasiconvex function on `s`. -/
theorem ConvexOn.quasiconvexOn_div {s : Set E} {f g : E → ℝ}
    (hf : ConvexOn ℝ s f) (hg : ConcaveOn ℝ s g)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 < g x) :
    QuasiconvexOn ℝ s (fun x ↦ f x / g x) := by
  intro r x hx y hy u v hu hv huv
  have hmem : u • x + v • y ∈ s := hf.1 hx.1 hy.1 hu hv huv
  refine ⟨hmem, ?_⟩
  simp only [mem_ofPred_eq] at hx hy ⊢
  have hr : 0 ≤ r := (div_nonneg (hf0 x hx.1) (hg0 x hx.1).le).trans hx.2
  rw [div_le_iff₀ (hg0 _ hmem)]
  have hf_c : f (u • x + v • y) ≤ u * f x + v * f y := by
    simpa only [smul_eq_mul] using hf.2 hx.1 hy.1 hu hv huv
  have hg_c : u * g x + v * g y ≤ g (u • x + v • y) := by
    simpa only [smul_eq_mul] using hg.2 hx.1 hy.1 hu hv huv
  calc
    f (u • x + v • y) ≤ u * f x + v * f y := hf_c
    _ ≤ u * (r * g x) + v * (r * g y) := add_le_add
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ (hg0 x hx.1)).mp hx.2) hu)
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ (hg0 y hy.1)).mp hy.2) hv)
    _ = r * (u * g x + v * g y) := by ring
    _ ≤ r * g (u • x + v • y) := mul_le_mul_of_nonneg_left hg_c hr

/-- Dividing a nonnegative concave function `f` on `[0, ∞)` by a positive affine function
`a * x + b` (`0 ≤ a`, `0 < b`) produces a quasiconcave function on `[0, ∞)`. -/
theorem ConcaveOn.quasiconcaveOn_div_affine {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (Ici (0 : ℝ)) f) (hf0 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f x)
    (ha : 0 ≤ a) (hb : 0 < b) :
    QuasiconcaveOn ℝ (Ici (0 : ℝ)) (fun x ↦ f x / (a * x + b)) := by
  have hg : ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ a * x + b) :=
    ⟨convex_Ici 0, fun x _ y _ u v _ _ huv ↦ by
      simp only [smul_eq_mul]; linarith [show b = (u + v) * b by rw [huv, one_mul]]⟩
  exact hf.quasiconcaveOn_div hg hf0 (fun x hx ↦ by nlinarith [mem_Ici.mp hx])

end FractionalQuasiconvexity

namespace Optimization

/-! ### 2. Dinkelbach Parametric Equivalence -/

section Dinkelbach

variable {X : Type*}

/-- Dinkelbach's parametric residual `F(q, x) = f x - q * g x` for the ratio `f x / g x`. -/
def dinkelbachResidual (f g : X → ℝ) (q : ℝ) (x : X) : ℝ := dinkelbachObj f g q x

theorem dinkelbachResidual_def (f g : X → ℝ) (q : ℝ) :
    dinkelbachResidual f g q = fun x ↦ f x - q * g x := by rfl

@[simp, grind =] theorem dinkelbachResidual_apply (f g : X → ℝ) (q : ℝ) (x : X) :
    dinkelbachResidual f g q x = f x - q * g x := by rfl

/-- At `q = f x / g x` with `g x ≠ 0`, the Dinkelbach residual vanishes at `x`. -/
theorem dinkelbachResidual_self {f g : X → ℝ} {x : X} (hg : g x ≠ 0) :
    dinkelbachResidual f g (f x / g x) x = 0 :=
  dinkelbachObj_div_self f hg

/-- **Dinkelbach's Optimality Criterion**: when `g` is strictly positive on `s`, `xstar` maximizes
`f x / g x` over `s` iff `dinkelbachResidual f g (f xstar / g xstar)` is nonpositive on `s`. -/
theorem isMaxOn_div_iff_dinkelbach {s : Set X} {f g : X → ℝ}
    (hg : ∀ x ∈ s, 0 < g x) {xstar : X} :
    IsMaxOn (fun x ↦ f x / g x) s xstar ↔
      ∀ x ∈ s, dinkelbachResidual f g (f xstar / g xstar) x ≤ 0 :=
  isMaxOn_iff.trans (forall₂_congr fun x hxs ↦ (dinkelbachObj_nonpos_iff (hg x hxs)).symm)

/-- **Dinkelbach Residual Maximization Equivalence**: when `g` is strictly positive on `s` and
`xstar ∈ s`, `xstar` maximizes `f x / g x` over `s` iff `xstar` maximizes
`dinkelbachResidual f g (f xstar / g xstar)` over `s`. -/
theorem isMaxOn_div_iff_isMaxOn_dinkelbachResidual {s : Set X} {f g : X → ℝ}
    (hg : ∀ x ∈ s, 0 < g x) {xstar : X} (hx : xstar ∈ s) :
    IsMaxOn (fun x ↦ f x / g x) s xstar ↔
      IsMaxOn (dinkelbachResidual f g (f xstar / g xstar)) s xstar := by
  rw [isMaxOn_div_iff_dinkelbach hg, isMaxOn_iff, dinkelbachResidual_self (hg xstar hx).ne']

/-- **Dinkelbach Uniqueness**: if `g` is strictly positive on `s`, `xstar ∈ s`, and the Dinkelbach
residual at `f xstar / g xstar` is strictly negative at every `x ∈ s` with `x ≠ xstar`, then any
maximizer `y ∈ s` of `f x / g x` over `s` equals `xstar`. -/
theorem eq_of_isMaxOn_div_of_dinkelbach_lt {s : Set X} {f g : X → ℝ}
    (hg : ∀ x ∈ s, 0 < g x) {xstar y : X} (hx : xstar ∈ s) (hy : y ∈ s)
    (hmax : IsMaxOn (fun x ↦ f x / g x) s y)
    (hlt : ∀ x ∈ s, x ≠ xstar → dinkelbachResidual f g (f xstar / g xstar) x < 0) :
    y = xstar := by
  by_contra hne
  exact not_le_of_gt ((dinkelbachObj_neg_iff (hg y hy)).mp (hlt y hy hne)) (hmax hx)

end Dinkelbach

/-! ### 3. Univariate Concave-Over-Positive-Affine Quotient Calculus and Box Clamping -/

section UnivariateAffineQuotient

/-- Numerator `ψ(x) = f'(x) * (a * x + b) - a * f(x)` of the derivative of `f(x) / (a * x + b)`.
-/
def fractionalDerivNum (f f' : ℝ → ℝ) (a b x : ℝ) : ℝ := f' x * (a * x + b) - a * f x

theorem fractionalDerivNum_def (f f' : ℝ → ℝ) (a b : ℝ) :
    fractionalDerivNum f f' a b = fun x ↦ f' x * (a * x + b) - a * f x := by rfl

@[simp, grind =] theorem fractionalDerivNum_apply (f f' : ℝ → ℝ) (a b x : ℝ) :
    fractionalDerivNum f f' a b x = f' x * (a * x + b) - a * f x := by rfl

private lemma affine_denom_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    0 < a * x + b := by nlinarith

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

/-- Quotient rule within `[0, ∞)` for `t ↦ f t / (a * t + b)` when `0 < a`, `0 < b`, `0 ≤ x`. -/
theorem hasDerivWithinAt_div_affine {f f' : ℝ → ℝ} {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hf : HasDerivWithinAt f (f' x) (Ici 0) x) :
    HasDerivWithinAt (fun t ↦ f t / (a * t + b))
      (fractionalDerivNum f f' a b x / (a * x + b) ^ 2) (Ici 0) x := by
  have hdiv := hf.fun_div (hasDerivAt_affine a b x).hasDerivWithinAt
    (affine_denom_pos ha hb hx).ne'
  rwa [show f' x * (a * x + b) - f x * a = fractionalDerivNum f f' a b x by
    rw [fractionalDerivNum_apply, mul_comm (f x) a]] at hdiv

/-- Quotient rule at `x > 0` for `t ↦ f t / (a * t + b)` when `0 < a` and `0 < b`. -/
theorem hasDerivAt_div_affine {f f' : ℝ → ℝ} {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hf : HasDerivAt f (f' x) x) :
    HasDerivAt (fun t ↦ f t / (a * t + b))
      (fractionalDerivNum f f' a b x / (a * x + b) ^ 2) x := by
  have hdiv := hf.fun_div (hasDerivAt_affine a b x) (affine_denom_pos ha hb hx.le).ne'
  rwa [show f' x * (a * x + b) - f x * a = fractionalDerivNum f f' a b x by
    rw [fractionalDerivNum_apply, mul_comm (f x) a]] at hdiv

/-- If `f` has derivative `f'` within `[0, ∞)` and `f'` is strictly antitone on `[0, ∞)`, then for
`0 < a` and `0 < b`, `fractionalDerivNum f f' a b` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_fractionalDerivNum {f f' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hanti : StrictAntiOn f' (Ici 0)) :
    StrictAntiOn (fractionalDerivNum f f' a b) (Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
    ((HasDerivWithinAt.continuousOn hderiv).mono fun _ hz ↦ le_trans hx hz.1)
    fun z hz ↦ (hderiv z (lt_of_le_of_lt hx hz.1).le).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt hx hz.1))
  have hfg : f' y * (y - x) < f y - f x := by
    rw [((eq_div_iff (sub_pos.mpr hxy).ne').mp hslope).symm]
    exact mul_lt_mul_of_pos_right (hanti (le_trans hx hξ.1.le) hy hξ.2) (sub_pos.mpr hxy)
  simp only [fractionalDerivNum_apply]
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr (hanti hx hy hxy)) (affine_denom_pos ha hb hx),
    mul_pos ha (sub_pos.mpr hfg)]

/-- **Existence and Uniqueness of the Unconstrained Stationary Maximizer**: if `f` has continuous
strictly antitone derivative `f'` on `[0, ∞)`, `fractionalDerivNum f f' a b 0 > 0`, and
`fractionalDerivNum f f' a b M < 0` for some `M ≥ 0`, then there exists a unique `xstar > 0`
satisfying `fractionalDerivNum f f' a b xstar = 0`. -/
theorem existsUnique_unconstrainedMax_div_affine {f f' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hf'_cont : ContinuousOn f' (Ici 0)) (hanti : StrictAntiOn f' (Ici 0))
    (hpos0 : 0 < fractionalDerivNum f f' a b 0)
    (hneg : ∃ M ≥ 0, fractionalDerivNum f f' a b M < 0) :
    ∃! xstar : ℝ, 0 < xstar ∧ fractionalDerivNum f f' a b xstar = 0 := by
  obtain ⟨M, hM0, hMneg⟩ := hneg
  have hψ_anti := strictAntiOn_fractionalDerivNum ha hb hderiv hanti
  have hψ_cont : ContinuousOn (fractionalDerivNum f f' a b) (Ici 0) :=
    (hf'_cont.mul ((continuous_const.mul continuous_id).add continuous_const).continuousOn).sub
      (continuousOn_const.mul (HasDerivWithinAt.continuousOn hderiv))
  obtain ⟨xstar, hxstar_mem, hxstar_zero⟩ :=
    intermediate_value_Icc' hM0 (hψ_cont.mono Icc_subset_Ici_self) ⟨hMneg.le, hpos0.le⟩
  have hxstar_pos : 0 < xstar :=
    lt_of_le_of_ne hxstar_mem.1 fun h0 ↦ hpos0.ne' (h0 ▸ hxstar_zero)
  refine ⟨xstar, ⟨hxstar_pos, hxstar_zero⟩, fun y ⟨hy_pos, hy_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy y xstar with hlt | rfl | hgt
  · linarith [hψ_anti hy_pos.le hxstar_pos.le hlt]
  · rfl
  · linarith [hψ_anti hxstar_pos.le hy_pos.le hgt]

private lemma continuousOn_div_affine {f f' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x) :
    ContinuousOn (fun x ↦ f x / (a * x + b)) (Ici 0) :=
  (HasDerivWithinAt.continuousOn hderiv).div
    (((continuous_const.mul continuous_id).add continuous_const).continuousOn)
    (fun _ hx ↦ (affine_denom_pos ha hb hx).ne')

/-- If `xstar > 0` satisfies `fractionalDerivNum f f' a b xstar = 0`, then `x ↦ f x / (a * x + b)`
is strictly monotone on `[0, xstar]`. -/
theorem strictMonoOn_div_affine_Icc {f f' : ℝ → ℝ} {a b xstar : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hanti : StrictAntiOn f' (Ici 0)) (hxstar : 0 < xstar)
    (hzero : fractionalDerivNum f f' a b xstar = 0) :
    StrictMonoOn (fun x ↦ f x / (a * x + b)) (Icc 0 xstar) := by
  have hψ_anti := strictAntiOn_fractionalDerivNum ha hb hderiv hanti
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 xstar)
    ((continuousOn_div_affine ha hb hderiv).mono Icc_subset_Ici_self) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_div_affine ha hb hx.1
    ((hderiv x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))).deriv]
  exact div_pos (hzero ▸ hψ_anti hx.1.le hxstar.le hx.2)
    (sq_pos_of_pos (affine_denom_pos ha hb hx.1.le))

/-- If `xstar > 0` satisfies `fractionalDerivNum f f' a b xstar = 0`, then `x ↦ f x / (a * x + b)`
is strictly antitone on `[xstar, ∞)`. -/
theorem strictAntiOn_div_affine_Ici {f f' : ℝ → ℝ} {a b xstar : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hanti : StrictAntiOn f' (Ici 0)) (hxstar : 0 < xstar)
    (hzero : fractionalDerivNum f f' a b xstar = 0) :
    StrictAntiOn (fun x ↦ f x / (a * x + b)) (Ici xstar) := by
  have hψ_anti := strictAntiOn_fractionalDerivNum ha hb hderiv hanti
  refine strictAntiOn_of_deriv_neg (convex_Ici xstar)
    ((continuousOn_div_affine ha hb hderiv).mono (Ici_subset_Ici.mpr hxstar.le)) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := lt_trans hxstar hx
  rw [(hasDerivAt_div_affine ha hb hx0 ((hderiv x hx0.le).hasDerivAt (Ici_mem_nhds hx0))).deriv]
  exact div_neg_of_neg_of_pos (hzero ▸ hψ_anti hxstar.le hx0.le hx)
    (sq_pos_of_pos (affine_denom_pos ha hb hx0.le))

/-- **Unconstrained Global Optimality and Uniqueness on `[0, ∞)`**: if `xstar > 0` satisfies
`fractionalDerivNum f f' a b xstar = 0`, then `xstar` uniquely maximizes `f x / (a * x + b)` on
`[0, ∞)`. -/
theorem isMaxOn_div_affine_Ici {f f' : ℝ → ℝ} {a b xstar : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hanti : StrictAntiOn f' (Ici 0)) (hxstar : 0 < xstar)
    (hzero : fractionalDerivNum f f' a b xstar = 0) :
    IsMaxOn (fun x ↦ f x / (a * x + b)) (Ici 0) xstar ∧
      ∀ x ∈ Ici (0 : ℝ), x ≠ xstar → f x / (a * x + b) < f xstar / (a * xstar + b) := by
  have hmono := strictMonoOn_div_affine_Icc ha hb hderiv hanti hxstar hzero
  have hanti_q := strictAntiOn_div_affine_Ici ha hb hderiv hanti hxstar hzero
  have hstrict : ∀ x ∈ Ici (0 : ℝ), x ≠ xstar →
      f x / (a * x + b) < f xstar / (a * xstar + b) := fun x hx hne ↦ by
    rcases lt_trichotomy x xstar with hlt | rfl | hgt
    · exact hmono ⟨hx, hlt.le⟩ ⟨hxstar.le, le_rfl⟩ hlt
    · exact absurd rfl hne
    · exact hanti_q le_rfl hgt.le hgt
  exact ⟨fun x hx ↦ (eq_or_ne x xstar).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hstrict x hx h).le),
    hstrict⟩

/-- **Box-Constrained Optimal Clamping and Endpoint Sign Characterization**: on `[l, u] ⊆ [0, ∞)`
with `l ≤ u`, `xopt = min u (max l xstar)` uniquely maximizes `f x / (a * x + b)` on `[l, u]`, and
its regime is determined by the signs of `fractionalDerivNum f f' a b` at `l` and `u`. -/
theorem isMaxOn_div_affine_Icc_clamp {f f' : ℝ → ℝ} {a b xstar l u : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hanti : StrictAntiOn f' (Ici 0)) (hxstar : 0 < xstar)
    (hzero : fractionalDerivNum f f' a b xstar = 0) (hl0 : 0 ≤ l) (hlu : l ≤ u) :
    let xopt := min u (max l xstar)
    xopt ∈ Icc l u ∧
      IsMaxOn (fun x ↦ f x / (a * x + b)) (Icc l u) xopt ∧
      (∀ x ∈ Icc l u, x ≠ xopt → f x / (a * x + b) < f xopt / (a * xopt + b)) ∧
      (fractionalDerivNum f f' a b l ≤ 0 → xopt = l) ∧
      (0 ≤ fractionalDerivNum f f' a b u → xopt = u) ∧
      (0 < fractionalDerivNum f f' a b l → fractionalDerivNum f f' a b u < 0 →
        xstar ∈ Ioo l u ∧ xopt = xstar) := by
  dsimp only
  set xopt := min u (max l xstar)
  have hu0 : 0 ≤ u := le_trans hl0 hlu
  have hmono := strictMonoOn_div_affine_Icc ha hb hderiv hanti hxstar hzero
  have hanti_q := strictAntiOn_div_affine_Ici ha hb hderiv hanti hxstar hzero
  have hψ_anti := strictAntiOn_fractionalDerivNum ha hb hderiv hanti
  have hstrict : ∀ x ∈ Icc l u, x ≠ xopt →
      f x / (a * x + b) < f xopt / (a * xopt + b) := fun x hx hne ↦ by
    by_cases hxl : xstar ≤ l
    · have h_eq : xopt = l := by simp only [xopt, max_eq_left hxl, min_eq_right hlu]
      rw [h_eq] at hne ⊢
      exact hanti_q hxl (le_trans hxl hx.1) (lt_of_le_of_ne hx.1 hne.symm)
    · push Not at hxl
      by_cases hxu : u ≤ xstar
      · have h_eq : xopt = u := by simp only [xopt, max_eq_right hxl.le, min_eq_left hxu]
        rw [h_eq] at hne ⊢
        exact hmono ⟨le_trans hl0 hx.1, le_trans hx.2 hxu⟩ ⟨hu0, hxu⟩ (lt_of_le_of_ne hx.2 hne)
      · push Not at hxu
        have h_eq : xopt = xstar := by simp only [xopt, max_eq_right hxl.le, min_eq_right hxu.le]
        rw [h_eq] at hne ⊢
        exact (isMaxOn_div_affine_Ici ha hb hderiv hanti hxstar hzero).2 x
          (le_trans hl0 hx.1) hne
  refine ⟨⟨le_min hlu (le_max_left l xstar), min_le_left u (max l xstar)⟩,
    fun x hx ↦ (eq_or_ne x xopt).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hstrict x hx h).le),
    hstrict, fun hψl ↦ ?_, fun hψu ↦ ?_, fun hψl hψu ↦ ?_⟩
  · have hxl : xstar ≤ l := le_of_not_gt fun hlt ↦ by linarith [hψ_anti hl0 hxstar.le hlt]
    simp only [xopt, max_eq_left hxl, min_eq_right hlu]
  · have hxu : u ≤ xstar := le_of_not_gt fun hlt ↦ by linarith [hψ_anti hxstar.le hu0 hlt]
    simp only [xopt, max_eq_right (le_trans hlu hxu), min_eq_left hxu]
  · have hxl : l < xstar := lt_of_not_ge fun hge ↦
      (eq_or_lt_of_le hge).elim (fun h ↦ by linarith [h ▸ hzero])
        (fun hlt ↦ by linarith [hψ_anti hxstar.le hl0 hlt])
    have hxu : xstar < u := lt_of_not_ge fun hge ↦
      (eq_or_lt_of_le hge).elim (fun h ↦ by linarith [h ▸ hzero])
        (fun hlt ↦ by linarith [hψ_anti hu0 hxstar.le hlt])
    exact ⟨⟨hxl, hxu⟩, by simp only [xopt, max_eq_right hxl.le, min_eq_right hxu.le]⟩

end UnivariateAffineQuotient

/-! ### 4. Derivative-Sign Bisection on `[l, u]` -/

section DerivativeSignBisection

/-- Single bracket update of derivative-sign bisection for `ψ : ℝ → ℝ` on `(l, u)`: advances to
`(m, u)` when `0 ≤ ψ m` and to `(l, m)` when `ψ m < 0`, where `m = (l + u) / 2`. -/
noncomputable def derivSignBisectStep (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2; if 0 ≤ ψ m then (m, p.2) else (p.1, m)

theorem derivSignBisectStep_def (ψ : ℝ → ℝ) (p : ℝ × ℝ) :
    derivSignBisectStep ψ p =
      (let m := (p.1 + p.2) / 2; if 0 ≤ ψ m then (m, p.2) else (p.1, m)) := by rfl

/-- `n`-step iterate of derivative-sign bisection starting from `(l, u)`. -/
noncomputable def derivSignBisectIter (ψ : ℝ → ℝ) (n : ℕ) (l u : ℝ) : ℝ × ℝ :=
  (derivSignBisectStep ψ)^[n] (l, u)

theorem derivSignBisectIter_def (ψ : ℝ → ℝ) (n : ℕ) (l u : ℝ) :
    derivSignBisectIter ψ n l u = (derivSignBisectStep ψ)^[n] (l, u) := by rfl

@[simp, grind =] theorem derivSignBisectIter_zero (ψ : ℝ → ℝ) (l u : ℝ) :
    derivSignBisectIter ψ 0 l u = (l, u) := by rfl

@[simp, grind =] theorem derivSignBisectIter_succ (ψ : ℝ → ℝ) (n : ℕ) (l u : ℝ) :
    derivSignBisectIter ψ (n + 1) l u = derivSignBisectStep ψ (derivSignBisectIter ψ n l u) :=
  Function.iterate_succ_apply' _ _ _

private lemma derivSignBisectStep_width (ψ : ℝ → ℝ) (p : ℝ × ℝ) :
    (derivSignBisectStep ψ p).2 - (derivSignBisectStep ψ p).1 = (p.2 - p.1) / 2 := by
  classical rw [derivSignBisectStep_def]; dsimp only; split_ifs <;> ring

private lemma derivSignBisectStep_subset {ψ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    Icc (derivSignBisectStep ψ p).1 (derivSignBisectStep ψ p).2 ⊆ Icc p.1 p.2 := by
  classical rw [derivSignBisectStep_def]; dsimp only
  split_ifs <;> exact Icc_subset_Icc (by linarith) (by linarith)

/-- Exact dyadic bracket width `(u_n - l_n) = (u - l) / 2 ^ n` after `n` bisection steps. -/
theorem derivSignBisectIter_width (ψ : ℝ → ℝ) (n : ℕ) (l u : ℝ) :
    (derivSignBisectIter ψ n l u).2 - (derivSignBisectIter ψ n l u).1 = (u - l) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [derivSignBisectIter_succ, derivSignBisectStep_width, ih, pow_succ, div_div]

/-- Ordering invariant `l_n ≤ u_n` for all `n` whenever `l ≤ u`. -/
theorem derivSignBisectIter_le (ψ : ℝ → ℝ) (n : ℕ) {l u : ℝ} (hlu : l ≤ u) :
    (derivSignBisectIter ψ n l u).1 ≤ (derivSignBisectIter ψ n l u).2 := by
  rw [← sub_nonneg, derivSignBisectIter_width]
  exact div_nonneg (sub_nonneg.mpr hlu) (by positivity)

/-- Nested bracket inclusion `[l_n, u_n] ⊆ [l, u]` for all `n` whenever `l ≤ u`. -/
theorem derivSignBisectIter_subset (ψ : ℝ → ℝ) (n : ℕ) {l u : ℝ} (hlu : l ≤ u) :
    Icc (derivSignBisectIter ψ n l u).1 (derivSignBisectIter ψ n l u).2 ⊆ Icc l u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivSignBisectIter_succ]
    exact (derivSignBisectStep_subset (derivSignBisectIter_le ψ n hlu)).trans ih

/-- **Root-Bracketing Invariant of Derivative-Sign Bisection**: if `xstar ∈ [l, u]`, `ψ > 0` on
`[l, xstar)`, and `ψ < 0` on `(xstar, u]`, then `xstar` remains in `[l_n, u_n]` for every `n`. -/
theorem mem_Icc_derivSignBisectIter {ψ : ℝ → ℝ} {l u xstar : ℝ}
    (hl : l ≤ xstar) (hu : xstar ≤ u)
    (hpos : ∀ x ∈ Icc l u, x < xstar → 0 < ψ x)
    (hneg : ∀ x ∈ Icc l u, xstar < x → ψ x < 0) (n : ℕ) :
    xstar ∈ Icc (derivSignBisectIter ψ n l u).1 (derivSignBisectIter ψ n l u).2 := by
  induction n with
  | zero => exact ⟨hl, hu⟩
  | succ n ih =>
    classical
    rw [derivSignBisectIter_succ, derivSignBisectStep_def]; dsimp only
    have hle_n : (derivSignBisectIter ψ n l u).1 ≤ (derivSignBisectIter ψ n l u).2 :=
      le_trans ih.1 ih.2
    have hm_mem : ((derivSignBisectIter ψ n l u).1 + (derivSignBisectIter ψ n l u).2) / 2 ∈
        Icc l u := derivSignBisectIter_subset ψ n (le_trans hl hu) ⟨by linarith, by linarith⟩
    split_ifs with hsign
    · exact ⟨le_of_not_gt fun hlt ↦ not_lt_of_ge hsign (hneg _ hm_mem hlt), ih.2⟩
    · push Not at hsign
      exact ⟨ih.1, le_of_not_gt fun hgt ↦ not_lt_of_ge hsign.le (hpos _ hm_mem hgt)⟩

/-- **Midpoint Error Bound**: under the sign-splitting hypotheses on `[l, u]`, the `n`-th bracket
midpoint approximates `xstar` within `(u - l) / 2 ^ (n + 1)`. -/
theorem abs_midpoint_derivSignBisectIter_sub_le {ψ : ℝ → ℝ} {l u xstar : ℝ}
    (hl : l ≤ xstar) (hu : xstar ≤ u)
    (hpos : ∀ x ∈ Icc l u, x < xstar → 0 < ψ x)
    (hneg : ∀ x ∈ Icc l u, xstar < x → ψ x < 0) (n : ℕ) :
    |((derivSignBisectIter ψ n l u).1 + (derivSignBisectIter ψ n l u).2) / 2 - xstar| ≤
      (u - l) / 2 ^ (n + 1) := by
  have hmem := mem_Icc_derivSignBisectIter hl hu hpos hneg n
  have hw := derivSignBisectIter_width ψ n l u
  rw [show (u - l) / 2 ^ (n + 1) = ((u - l) / 2 ^ n) / 2 by rw [pow_succ, div_div], ← hw, abs_le]
  exact ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩

/-- **Geometric Convergence of Derivative-Sign Bisection**: under the sign-splitting hypotheses on
`[l, u]`, the bracket midpoints converge to `xstar` as `n → ∞`. -/
theorem tendsto_midpoint_derivSignBisectIter {ψ : ℝ → ℝ} {l u xstar : ℝ}
    (hl : l ≤ xstar) (hu : xstar ≤ u)
    (hpos : ∀ x ∈ Icc l u, x < xstar → 0 < ψ x)
    (hneg : ∀ x ∈ Icc l u, xstar < x → ψ x < 0) :
    Tendsto (fun n ↦ ((derivSignBisectIter ψ n l u).1 + (derivSignBisectIter ψ n l u).2) / 2)
      atTop (𝓝 xstar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n : ℕ ↦ ((u - l) / 2) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((u - l) / 2)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  rw [Real.norm_eq_abs]
  calc
    |((derivSignBisectIter ψ n l u).1 + (derivSignBisectIter ψ n l u).2) / 2 - xstar| ≤
        (u - l) / 2 ^ (n + 1) := abs_midpoint_derivSignBisectIter_sub_le hl hu hpos hneg n
    _ = ((u - l) / 2) * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, pow_succ']; ring

end DerivativeSignBisection

/-! ### 5. Sharpness Counterexample and Closed-Form Benchmarks -/

section Benchmarks

/-- **Sharpness of `0 ≤ f x` in `ConcaveOn.quasiconcaveOn_div`**: `f(x) = -1` is concave on `ℝ`
and `g(x) = (x - 1) ^ 2 + 1` is convex and strictly positive on `ℝ`, yet
`x ↦ -1 / ((x - 1) ^ 2 + 1)` fails quasiconcavity on `ℝ` between `x = 0` and `x = 2`. -/
private theorem not_quasiconcaveOn_div_of_neg_witness :
    ConcaveOn ℝ univ (fun _ : ℝ ↦ (-1 : ℝ)) ∧
      ConvexOn ℝ univ (fun x : ℝ ↦ (x - 1) ^ 2 + 1) ∧
      (∀ x ∈ (univ : Set ℝ), 0 < (x - 1) ^ 2 + 1) ∧
      ¬ QuasiconcaveOn ℝ univ (fun x : ℝ ↦ (-1 : ℝ) / ((x - 1) ^ 2 + 1)) := by
  have hsq : ConvexOn ℝ univ (fun x : ℝ ↦ (x - 1) ^ 2) := by
    simpa [Function.comp_def, sub_eq_neg_add] using
      (Even.convexOn_pow (𝕜 := ℝ) ⟨1, rfl⟩).translate_right (-1)
  refine ⟨concaveOn_const (-1) convex_univ, hsq.add_const 1, fun _ _ ↦ by positivity,
    fun hqc ↦ ?_⟩
  have hmid := (quasiconcaveOn_iff_min_le.mp hqc).2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid; norm_num at hmid

private lemma hasDerivWithinAt_log_add_one {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.log (t + 1)) ((x + 1)⁻¹) (Ici 0) x := by
  have hlog : HasDerivAt (Real.log ∘ fun t : ℝ ↦ t + 1) ((x + 1)⁻¹ * 1) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log (by linarith [mem_Ici.mp hx]))
      ((hasDerivAt_id x).add_const 1)
  rw [mul_one] at hlog; exact hlog.hasDerivWithinAt

private lemma strictAntiOn_inv_add_one : StrictAntiOn (fun x : ℝ ↦ (x + 1)⁻¹) (Ici 0) :=
  fun x hx _ _ hxy ↦ inv_strictAnti₀ (by linarith [mem_Ici.mp hx]) (by linarith)

/-- **Positive Existence-Uniqueness Benchmark**: `x ↦ Real.log (x + 1) / (x + 1)` on `[0, ∞)`
satisfies all hypotheses of `existsUnique_unconstrainedMax_div_affine` and admits a unique
stationary root `xstar > 0` of `fractionalDerivNum`. -/
theorem existsUnique_unconstrainedMax_log_div_add_one :
    ∃! xstar : ℝ, 0 < xstar ∧
      fractionalDerivNum (fun x ↦ Real.log (x + 1)) (fun x ↦ (x + 1)⁻¹) 1 1 xstar = 0 := by
  have hcont_lin : Continuous (fun x : ℝ ↦ x + 1) := continuous_id.add continuous_const
  have hcont : ContinuousOn (fun x : ℝ ↦ (x + 1)⁻¹) (Ici 0) :=
    hcont_lin.continuousOn.inv₀ (fun _ hx ↦ by linarith [mem_Ici.mp hx])
  have hneg3 : ∃ M ≥ 0,
      fractionalDerivNum (fun x ↦ Real.log (x + 1)) (fun x ↦ (x + 1)⁻¹) 1 1 M < 0 := by
    refine ⟨3, by norm_num, ?_⟩
    simp only [fractionalDerivNum_apply]
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    linarith [show ((3 : ℝ) + 1)⁻¹ * (1 * 3 + 1) - 1 * Real.log (3 + 1) = 1 - Real.log 4 by
      norm_num]
  exact existsUnique_unconstrainedMax_div_affine zero_lt_one zero_lt_one
    (fun _ hx ↦ hasDerivWithinAt_log_add_one hx) hcont strictAntiOn_inv_add_one
    (by simp [fractionalDerivNum_apply]) hneg3

/-- **Closed-Form Benchmark Maximizer on `[0, ∞)`**: `xstar = Real.exp 1 - 1 > 0` is the unique
global maximizer of `Real.log (x + 1) / (x + 1)` on `[0, ∞)`, achieving `(Real.exp 1)⁻¹`. -/
theorem isMaxOn_log_div_add_one_exp_sub_one :
    0 < Real.exp 1 - 1 ∧
      Real.log ((Real.exp 1 - 1) + 1) / ((Real.exp 1 - 1) + 1) = (Real.exp 1)⁻¹ ∧
      IsMaxOn (fun x ↦ Real.log (x + 1) / (x + 1)) (Ici 0) (Real.exp 1 - 1) ∧
      ∀ x ∈ Ici (0 : ℝ), x ≠ Real.exp 1 - 1 →
        Real.log (x + 1) / (x + 1) < (Real.exp 1)⁻¹ := by
  have hxstar_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hzero : fractionalDerivNum (fun x ↦ Real.log (x + 1)) (fun x ↦ (x + 1)⁻¹) 1 1
      (Real.exp 1 - 1) = 0 := by
    simp only [fractionalDerivNum_apply, one_mul, sub_add_cancel, Real.log_exp,
      inv_mul_cancel₀ (Real.exp_pos 1).ne', sub_self]
  have hval : Real.log ((Real.exp 1 - 1) + 1) / ((Real.exp 1 - 1) + 1) = (Real.exp 1)⁻¹ := by
    rw [sub_add_cancel, Real.log_exp, one_div]
  have hmax_pair := isMaxOn_div_affine_Ici (a := 1) (b := 1) zero_lt_one zero_lt_one
    (fun _ hx ↦ hasDerivWithinAt_log_add_one hx) strictAntiOn_inv_add_one hxstar_pos hzero
  refine ⟨hxstar_pos, hval, by simpa only [one_mul] using hmax_pair.1, fun x hx hne ↦ ?_⟩
  simpa only [one_mul, hval] using hmax_pair.2 x hx hne

end Benchmarks

end Optimization
